import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1872407 : Store4 := (node (node (node (node (node (lf 548871) (lf 7852171315) (lf 1908965) (lf 10201096216)) (node (lf 792713258540826760) (lf 499769) (lf 132507057660081) (lf 16912859260)) (node (lf 990878240020267148) (lf 1504246261309063238) (lf 3187075) (lf 136354475212896)) (node (lf 12416589993) (lf 66526426882121) (lf 3408231) (lf 12416589993))) (node (node (lf 10134610055) (lf 135801968418983) (lf 66528037642343) (lf 12483526684)) (node (lf 15944596496403) (lf 1630279) (lf 8389566517) (lf 1523802)) (node (lf 53328528777241) (lf 53331750412305) (lf 3178789) (lf 136355548954736)) (node (lf 129205167022219) (lf 1558296054712647754) (lf 3408241) (lf 129205167022219))) (node (node (lf 10403045515) (lf 136901614280857) (lf 1630362445917470794) (lf 1523747)) (node (lf 12282159251) (lf 14564270279) (lf 1693419988130136120) (lf 16643981379)) (node (lf 1859747) (lf 6107619411) (lf 3547567) (lf 1859747)) (node (lf 97318524510351) (lf 139103322218701) (lf 3187075) (lf 97318524510351))) (node (node (lf 96216999387275) (lf 1126003273486450842) (lf 110016382146554406048989228) (lf 16107462768)) (node (lf 972878684850667656) (lf 113263389532298) (lf 2072701) (lf 128657222615126)) (node (lf 127005338443943) (lf 1540279456911474758) (lf 3490135) (lf 127005338443943)) (node (lf 132503030849681) (lf 1585320401054597152) (lf 113259361976336) (lf 132503030849681)))) (node (node (node (lf 1138823) (lf 16443154611) (lf 1612345848116297798) (lf 123155503644696)) (node (lf 1204243) (lf 614467) (lf 132506990543024) (lf 14362787926)) (node (lf 10403111055) (lf 114912858300559) (lf 3293443) (lf 15704342629)) (node (lf 15637881001) (lf 123709622509781) (lf 3539303) (lf 15637881001))) (node (node (lf 13355901063) (lf 1107986675685277846) (lf 136905372803303) (lf 10469720092)) (node (lf 954862087250813074) (lf 56630151012359) (lf 1117027413064843444) (lf 15436562534)) (node (lf 2214797329) (lf 132505178595529) (lf 3309863) (lf 2214797329)) (node (lf 1417261) (lf 1810525) (lf 3506545) (lf 1417261))) (node (node (lf 13624369291) (lf 1116994424494424216) (lf 130307900334251) (lf 13825761358)) (node (lf 14429642887) (lf 15638077641) (lf 136905641238713) (lf 13825253454)) (node (lf 1482915) (lf 1744981) (lf 3342661) (lf 1482915)) (node (lf 96768768688294) (lf 139103053652125) (lf 3416479) (lf 96768768688294))) (node (node (lf 13892722831) (lf 4094074909) (lf 139104127639757) (lf 1523886)) (node (lf 1270030489893355530) (lf 6241787981) (lf 139105067245789) (lf 15033172058)) (node (lf 127005875364007) (lf 119311441649815) (lf 3440987) (lf 127005875364007)) (node (lf 1080961229026328720) (lf 123709958095064) (lf 15369109520) (lf 1080961229026328720)))) (node (node (node (lf 1335435) (lf 12685058197) (lf 128108608643239) (lf 128653061865496)) (node (lf 10403094675) (lf 11953940565911115726914) (lf 203417436569682) (lf 15436529766)) (node (lf 10335993998) (lf 999913480378728590) (lf 3547567) (lf 16913309820)) (node (lf 1342096881098178570) (lf 136904298930377) (lf 3391851) (lf 1342096881098178570))) (node (node (lf 40133852274697) (lf 3825639449) (lf 136904835915945) (lf 126454307012636)) (node (lf 47830433718291) (lf 127008023044231) (lf 16712130743) (lf 16912957564)) (node (lf 1335331) (lf 132506252353741) (lf 3195187) (lf 1335331)) (node (lf 15906218155) (lf 68725718605909) (lf 3473779) (lf 15906218155))) (node (node (lf 95117487743115) (lf 103916399583387) (lf 1126029664986939562) (lf 1335386)) (node (lf 1253401) (lf 1663051) (lf 1121531563521933496) (lf 131955220676686)) (node (lf 1482925) (lf 14832836821) (lf 3440975) (lf 1482925)) (node (lf 1450033) (lf 1843423) (lf 3383707) (lf 1450033))) (node (node (lf 11745222791) (lf 139100906021045) (lf 139104127393965) (lf 1425498)) (node (lf 102814874558611) (lf 14832738507) (lf 1139548161054572732) (lf 15704342618)) (node (lf 3825541159) (lf 9076798002144061571222) (lf 3318163) (lf 3825541159)) (node (lf 1378130076700524562) (lf 7181492323) (lf 136349106503696) (lf 1378130076700524562)))) (node (node (node (lf 1543626759) (lf 135802102669491) (lf 1044962122311188646) (lf 10469269532)) (node (lf 12013756563) (lf 1745101) (lf 8389599349) (lf 16912924796)) (node (lf 14899396750) (lf 53331750412365) (lf 3522833) (lf 138553901154406)) (node (lf 129205167038635) (lf 8265118743802991411352) (lf 3539307) (lf 129205167038635))) (node (node (lf 1138699) (lf 136901614297269) (lf 9150634525732254580904) (lf 138548935098396)) (node (lf 10268893319) (lf 1035945575462789254) (lf 1117028512710705334) (lf 827459)) (node (lf 811043) (lf 132506252353681) (lf 3408193) (lf 811043)) (node (lf 12684992653) (lf 68725718605853) (lf 3375481) (lf 12684992653))) (node (node (lf 1171471) (lf 138001260109979) (lf 68727060930667) (lf 15435874339)) (node (lf 828746454143238280) (lf 50033081278475) (lf 16980599019) (lf 123159664394326)) (node (lf 1368103) (lf 16443416725) (lf 3359063) (lf 1368103)) (node (lf 97318524526737) (lf 1843297) (lf 11678122000) (lf 97318524526737))) (node (node (lf 44533509398541) (lf 139100905971869) (lf 62129722695761) (lf 15436464230)) (node (lf 837755303000948874) (lf 14027432077) (lf 2056415) (lf 15369764960)) (node (lf 11879653543) (lf 53332287348821) (lf 3473761) (lf 11879653543)) (node (lf 102816619585683) (lf 860261) (lf 10939990040) (lf 102816619585683))))) (node (node (node (node (lf 548875) (lf 12416622771) (lf 1941733) (lf 113259898847256)) (node (lf 936828446616682632) (lf 401441) (lf 132506789224625) (lf 1523894)) (node (lf 990895282651873428) (lf 1504246261309063182) (lf 3195139) (lf 138553498501216)) (node (lf 11879653513) (lf 48934106505241) (lf 3424615) (lf 11879653513))) (node (node (lf 11208351879) (lf 135801968418967) (lf 66527500755017) (lf 10469531676)) (node (lf 29139004497941) (lf 47834058006599) (lf 139104933028053) (lf 15033909344)) (node (lf 2214830097) (lf 62127843434513) (lf 3195173) (lf 138554572243056)) (node (lf 6862972516324592599178) (lf 1558296054712647706) (lf 3441009) (lf 6862972516324592599178))) (node (node (lf 11476787339) (lf 833265998702641304) (lf 1630362445917470762) (lf 1523875)) (node (lf 14429642899) (lf 15638012103) (lf 1693419987324829752) (lf 117661569302606)) (node (lf 10773348927599370633250) (lf 6107586579) (lf 3178821) (lf 10773348927599370633250)) (node (lf 97318524477583) (lf 123709890863261) (lf 3219847) (lf 97318524477583))) (node (node (lf 9731956871) (lf 1126003273486385306) (lf 139104396091627) (lf 16644333688)) (node (lf 1269787) (lf 128656552321162) (lf 1711436585663037532) (lf 131955757547606)) (node (lf 100616656707719) (lf 1540279456911474710) (lf 3539287) (lf 100616656707719)) (node (lf 132503030833297) (lf 123710025212113) (lf 117657408552976) (lf 132503030833297)))) (node (node (node (lf 1204359) (lf 12685090997) (lf 1612345848116297766) (lf 10201374744)) (node (lf 1812127763) (lf 680003) (lf 132506722107568) (lf 1491034)) (node (lf 14966546583) (lf 122609439694991) (lf 3350935) (lf 15705350250)) (node (lf 15637749897) (lf 136904298930391) (lf 3309929) (lf 15637749897))) (node (node (lf 13356032135) (lf 1107986675685179542) (lf 132506789404873) (lf 123155772080156)) (node (lf 954862087519248530) (lf 127008023109831) (lf 1135041811574325428) (lf 15704997994)) (node (lf 53328528744465) (lf 132506252353743) (lf 3326247) (lf 53328528744465)) (node (lf 7315234859) (lf 53332555817037) (lf 3359091) (lf 7315234859))) (node (node (lf 13624500363) (lf 103916399648939) (lf 1126029664987136202) (lf 14362001443)) (node (lf 14429905047) (lf 15638143177) (lf 136905641107641) (lf 15369617486)) (node (lf 1417385) (lf 102762974726248130400632852) (lf 3440973) (lf 1417385)) (node (lf 96768768688270) (lf 1135030266232471756) (lf 3441021) (lf 96768768688270))) (node (node (lf 11745222795) (lf 4094009373) (lf 139104127639725) (lf 1425475)) (node (lf 10537361555) (lf 7315529805) (lf 139104664527037) (lf 827482)) (node (lf 127005338427527) (lf 135804250415255) (lf 3473755) (lf 127005338427527)) (node (lf 1080961229026295952) (lf 123709958095056) (lf 126453501706256) (lf 1080961229026295952)))) (node (node (node (lf 1335443) (lf 16443220149) (lf 127008828350631) (lf 131951596797976)) (node (lf 12013707411) (lf 1679561) (lf 203417436438578) (lf 15704965226)) (node (lf 122056126677134) (lf 999913480378695822) (lf 3383707) (lf 128658296356966)) (node (lf 102816082665643) (lf 123709622395033) (lf 3441003) (lf 102816082665643))) (node (node (lf 900812294115631238) (lf 3825541145) (lf 136905372803273) (lf 128653330300956)) (node (lf 47830433718279) (lf 1035945575865450695) (lf 16577781975) (lf 13825065027)) (node (lf 319523) (lf 123709085556881) (lf 3277107) (lf 319523)) (node (lf 12685025453) (lf 51133398294557) (lf 3506547) (lf 12685025453))) (node (node (lf 95118293049483) (lf 138001394393243) (lf 9224435015574619766954) (lf 15033720928)) (node (lf 48929945346069) (lf 50033081294923) (lf 1121531563521802424) (lf 136353267253326)) (node (lf 1876141) (lf 16443449557) (lf 3457359) (lf 1876141)) (node (lf 3288702993) (lf 14967038159) (lf 83572547584016) (lf 3288702993))) (node (node (lf 13892706439) (lf 103916399599773) (lf 8855504637150434525356) (lf 15033811040)) (node (lf 102814874558603) (lf 15906480331) (lf 1139548160517701820) (lf 16107044954)) (node (lf 7046766631) (lf 9076798002144061472918) (lf 3375457) (lf 7046766631)) (node (lf 102816619602099) (lf 126459139874978) (lf 138548129792016) (lf 102816619602099)))) (node (node (node (lf 4764852231) (lf 101717107859607) (lf 1108013067185733798) (lf 10940022812)) (node (lf 14161240211) (lf 1876173) (lf 8121131093) (lf 1523779)) (node (lf 122056126677134) (lf 44535523155985) (lf 3522841) (lf 131957099724906)) (node (lf 102816082649227) (lf 9150593986187843240088) (lf 3309933) (lf 102816082649227))) (node (node (lf 2885804043) (lf 101717107875993) (lf 9150666052578913616040) (lf 1425443)) (node (lf 12282175639) (lf 1646665) (lf 2039929) (lf 15435874371)) (node (lf 1368227) (lf 8265082710607389065360) (lf 3473729) (lf 1368227)) (node (lf 15906349229) (lf 68725987057693) (lf 3424633) (lf 15906349229))) (node (node (lf 43431850270727) (lf 138001260044443) (lf 68726792478797) (lf 15436374118)) (node (lf 972861642219094152) (lf 58829174300683) (lf 16980598971) (lf 14362124374)) (node (lf 1324080283297005574) (lf 1761367) (lf 3408215) (lf 1324080283297005574)) (node (lf 132503030849709) (lf 1585320401323098192) (lf 12214992912) (lf 132503030849709))) (node (node (lf 44533509398537) (lf 139100905906333) (lf 1657386792527921232) (lf 15704899690)) (node (lf 1286173) (lf 15906611405) (lf 2023647) (lf 126458870415456)) (node (lf 12416524455) (lf 53332287348809) (lf 3490145) (lf 12416524455)) (node (lf 819754100241744018) (lf 893029) (lf 11678187544) (lf 819754100241744018))))) (node (node (node (node (lf 548883) (lf 12685058227) (lf 2007269) (lf 117657945423896)) (node (lf 7674638247921714299016) (lf 1441184869865881632) (lf 132506990739664) (lf 1491011)) (node (lf 990895282651873420) (lf 1504246261309030414) (lf 3227907) (lf 15435874405)) (node (lf 15637815465) (lf 66526426882073) (lf 3457383) (lf 15637815465))) (node (node (lf 13355835527) (lf 828762948696850582) (lf 66527500754985) (lf 113260167282716)) (node (lf 46731190542357) (lf 56630687948871) (lf 139104933028021) (lf 1523813)) (node (lf 53328528777233) (lf 62128917192721) (lf 3326245) (lf 138555109113976)) (node (lf 8633859947400709554314) (lf 1558296054712582170) (lf 3457393) (lf 8633859947400709554314))) (node (node (lf 13624270987) (lf 1116994424628740248) (lf 1630362445917274154) (lf 1335363)) (node (lf 118209782145171) (lf 13490512009) (lf 136905775554777) (lf 13825163342)) (node (lf 1384611) (lf 14363033811) (lf 3195205) (lf 1384611)) (node (lf 96218744414351) (lf 139103322218653) (lf 3375485) (lf 96218744414351))) (node (node (lf 96216999387271) (lf 1126002723126591642) (lf 132507057873101) (lf 16912769148)) (node (lf 50029725442067) (lf 5436448843) (lf 1711436585662906428) (lf 136353804124246)) (node (lf 127005875314855) (lf 1540279456911376406) (lf 3359067) (lf 127005875314855)) (node (lf 132503030800529) (lf 123709890961617) (lf 9664413712) (lf 132503030800529)))) (node (node (node (lf 1335431) (lf 12416622741) (lf 1612345848116068390) (lf 15369175064)) (node (lf 3422740499) (lf 811075) (lf 1085497268139327664) (lf 15033876576)) (node (lf 14966546575) (lf 122609439662223) (lf 3449251) (lf 16108003440)) (node (lf 8560118009301034123400) (lf 136904298930389) (lf 3342697) (lf 8560118009301034123400))) (node (node (lf 7305658333200028598407) (lf 1107986125593821334) (lf 132506789404841) (lf 10469810204)) (node (lf 954862087519273109) (lf 118211393151111) (lf 16712130791) (lf 16107651184)) (node (lf 6509830169) (lf 123709085573265) (lf 3162411) (lf 6509830169)) (node (lf 11879686315) (lf 68725987057755) (lf 3391859) (lf 11879686315))) (node (node (lf 7453250302387237781643) (lf 103916399648923) (lf 1126029664987136170) (lf 14362632278)) (node (lf 118209782145159) (lf 14564270217) (lf 136904835801273) (lf 126457662455886)) (node (lf 1482921) (lf 14564368595) (lf 3359055) (lf 1482921)) (node (lf 96768768655502) (lf 1008927826794610844) (lf 3473789) (lf 96768768655502))) (node (node (lf 13892706443) (lf 8389107741) (lf 139104396091597) (lf 13825851470)) (node (lf 10537361547) (lf 100344827939109294114947084) (lf 1139548161054703836) (lf 1876058)) (node (lf 127005875298439) (lf 122609976533143) (lf 3490139) (lf 127005875298439)) (node (lf 1080961228892078224) (lf 123709958062288) (lf 128652524994576) (lf 1080961228892078224)))) (node (node (node (lf 89070240874630) (lf 101717107957927) (lf 1108013067185963206) (lf 136349643374616)) (node (lf 10403111059) (lf 1745097) (lf 203416228479026) (lf 16107618416)) (node (lf 14899429526) (lf 999912930287337614) (lf 3211535) (lf 131956831289446)) (node (lf 129204361732267) (lf 136904298930329) (lf 3457387) (lf 129204361732267))) (node (node (lf 900812294652502150) (lf 8120639513) (lf 136905372803241) (lf 131951865233436)) (node (lf 10268893331) (lf 963883583378350214) (lf 16577781943) (lf 14362001475)) (node (lf 352291) (lf 132506252353737) (lf 3350935) (lf 352291)) (node (lf 11879686285) (lf 68725718605901) (lf 3539315) (lf 11879686285))) (node (node (lf 918828891648401546) (lf 102816351084699) (lf 1126029114627145898) (lf 1335397)) (node (lf 84628054252200188107210772) (lf 58829174317131) (lf 9187586568371679461560) (lf 138552290541646)) (node (lf 1876149) (lf 14564368533) (lf 3490127) (lf 1876149)) (node (lf 3288670225) (lf 1827031) (lf 85771570872336) (lf 3288670225))) (node (node (lf 13892968591) (lf 139100906021037) (lf 9298226494919463764140) (lf 1425509)) (node (lf 12550627475) (lf 14832771277) (lf 1139544861982818492) (lf 16643981402)) (node (lf 7046897705) (lf 9076798001593970114710) (lf 3408225) (lf 7046897705)) (node (lf 100617462112403) (lf 128658163130530) (lf 85772107743256) (lf 100617462112403)))) (node (node (node (lf 9597689991) (lf 135802102669479) (lf 1108012517094375590) (lf 11678220316)) (node (lf 14161436819) (lf 1876181) (lf 8121131061) (lf 13825949774)) (node (lf 18143888220177) (lf 44535523123217) (lf 3244315) (lf 136355146301546)) (node (lf 129205167055019) (lf 9150562459341049888920) (lf 3285391) (lf 129205167055019))) (node (node (lf 9597722763) (lf 136901614297257) (lf 1925227) (lf 1425571)) (node (lf 100615582834823) (lf 7047028745) (lf 66528306077785) (lf 15704342595)) (node (lf 1400995) (lf 8855378520966094717072) (lf 3506497) (lf 1400995)) (node (lf 15906218125) (lf 139103322218709) (lf 3449251) (lf 15906218125))) (node (node (lf 1215980696489771014) (lf 846779546229620890) (lf 68726792478765) (lf 15704342563)) (node (lf 972878684850667668) (lf 129206509461643) (lf 16846250171) (lf 15369683030)) (node (lf 100617059377319) (lf 48934106587159) (lf 3424599) (lf 100617059377319)) (node (lf 97318524493969) (lf 1585320401323098144) (lf 12483428368) (lf 97318524493969))) (node (node (lf 82208726765350394861289480) (lf 851282596235411612) (lf 1657386792527724592) (lf 16107552880)) (node (lf 85837127663781805736280084) (lf 15906480269) (lf 16779231454) (lf 128657893703776)) (node (lf 11342766217) (lf 66526963769431) (lf 3514795) (lf 11342766217)) (node (lf 837768498751226002) (lf 958565) (lf 12215058456) (lf 837768498751226002))))) (node (node (node (node (lf 9518817198302440800262) (lf 12148170901) (lf 1892455) (lf 10201284632)) (node (lf 936845489248256136) (lf 581699) (lf 132506990739632) (lf 13825917006)) (node (lf 8117414155484147122316) (lf 1504245711217672206) (lf 3260675) (lf 15436914790)) (node (lf 12416524425) (lf 66526963769369) (lf 3506535) (lf 12416524425))) (node (node (lf 11208417415) (lf 1107986675685277862) (lf 108807751488355205353373736) (lf 117658213859356)) (node (lf 86321931657363) (lf 47834057990151) (lf 1135043461982748852) (lf 1876154)) (node (lf 6509830173) (lf 132505178595533) (lf 3211559) (lf 6509830173)) (node (lf 8633913990596238000266) (lf 1558295504352788506) (lf 3482023) (lf 8633913990596238000266))) (node (node (lf 11476885643) (lf 1116994424628641944) (lf 1630361895557480490) (lf 13825064995)) (node (lf 12282159239) (lf 14564335817) (lf 136905641238745) (lf 123159127523406)) (node (lf 1417379) (lf 14228807826) (lf 3293509) (lf 1417379)) (node (lf 792729753094504590) (lf 139103053717661) (lf 3391869) (lf 792729753094504590))) (node (node (lf 11745239183) (lf 1548349) (lf 132507057873069) (lf 1491118)) (node (lf 50029725442059) (lf 6241755211) (lf 1711436585126035516) (lf 138552827412566)) (node (lf 100617059360903) (lf 1540278906820018198) (lf 3391835) (lf 100617059360903)) (node (lf 797232803100295312) (lf 1013431976714764496) (lf 123154966773776) (lf 797232803100295312)))) (node (node (node (lf 1204363) (lf 16443187381) (lf 1612345298024710182) (lf 126454038577176)) (node (lf 10134659219) (lf 598083) (lf 7852548179) (lf 1876150)) (node (lf 14966513807) (lf 999913480378728646) (lf 3482023) (lf 16644874360)) (node (lf 1400875) (lf 123709622493337) (lf 3359083) (lf 1400875))) (node (node (lf 13745036271623) (lf 1515577) (lf 136904835915977) (lf 15369207836)) (node (lf 1237015) (lf 127007486173319) (lf 16712130775) (lf 16644522104)) (node (lf 6509830161) (lf 132505178595473) (lf 3162419) (lf 6509830161)) (node (lf 12684992683) (lf 53332555816989) (lf 3424627) (lf 12684992683))) (node (node (lf 24740957888523) (lf 138001394393267) (lf 1062978719843958954) (lf 737315)) (node (lf 7896026202252887867526) (lf 15638012041) (lf 1121531563521933528) (lf 128656685744206)) (node (lf 1876137) (lf 14832804051) (lf 3408207) (lf 1876137)) (node (lf 96218677297294) (lf 15101321423) (lf 3539325) (lf 96218677297294))) (node (node (lf 113811198697611) (lf 103916399665309) (lf 139104396091565) (lf 14362722390)) (node (lf 12550643867) (lf 14027432139) (lf 1139548161054703804) (lf 15435874394)) (node (lf 8486285992611741450374) (lf 9076798002144061571270) (lf 3539291) (lf 8486285992611741450374)) (node (lf 1466419) (lf 1859683) (lf 131951059927056) (lf 1466419)))) (node (node (node (lf 1105927) (lf 101717107957911) (lf 1108013067185963174) (lf 138548666662936)) (node (lf 12013723795) (lf 1876169) (lf 2007157) (lf 16644489336)) (node (lf 14899429518) (lf 1712209) (lf 3326223) (lf 136354877866086)) (node (lf 102815948431499) (lf 9150593986187843240136) (lf 3506539) (lf 102815948431499))) (node (node (lf 900812294652559497) (lf 101717107974297) (lf 8855486620552901755048) (lf 136349911810076)) (node (lf 100615582834835) (lf 1035941177416278150) (lf 16577650871) (lf 15033172035)) (node (lf 417827) (lf 123709085524113) (lf 3375425) (lf 417827)) (node (lf 15906250925) (lf 51133398229021) (lf 3252619) (lf 15906250925))) (node (node (lf 918828892453707914) (lf 138001260109995) (lf 1941613) (lf 1876131)) (node (lf 84628054252200188107210760) (lf 58829979639883) (lf 1121531562716496056) (lf 14362034262)) (node (lf 1026919682631073954) (lf 16443482325) (lf 3424597) (lf 1026919682631073954)) (node (lf 7583703057) (lf 1827023) (lf 10939924496) (lf 7583703057))) (node (node (lf 1187857) (lf 139100906021021) (lf 1974385) (lf 1876142)) (node (lf 12550627467) (lf 15906513101) (lf 2056439) (lf 16912449626)) (node (lf 7046766601) (lf 1777753) (lf 3440993) (lf 7046766601)) (node (lf 102816485367955) (lf 827491) (lf 10200834072) (lf 102816485367955)))) (node (node (node (lf 11208302727) (lf 100617327796375) (lf 1908841) (lf 12215091228)) (node (lf 7748434236364146507923) (lf 125358554317000) (lf 8389566549) (lf 14362820694)) (node (lf 2214830105) (lf 62128917192783) (lf 3522845) (lf 138554169589866)) (node (lf 129204361715851) (lf 9150593986187843141784) (lf 3375473) (lf 129204361715851))) (node (node (lf 10403029131) (lf 136901614297241) (lf 59930565173323) (lf 1491107)) (node (lf 118209782161559) (lf 14027399367) (lf 1693419988130267224) (lf 16107044931)) (node (lf 1466531) (lf 1728595) (lf 3522881) (lf 1466531)) (node (lf 97318524510375) (lf 123709890928797) (lf 3473785) (lf 97318524510375))) (node (node (lf 9731956875) (lf 1126003273486450858) (lf 59930564993069) (lf 15704809578)) (node (lf 7969822186296669536392) (lf 128656686547147) (lf 138555311341754) (lf 126458199326806)) (node (lf 96218610196615) (lf 47834326425623) (lf 3473751) (lf 96218610196615)) (node (lf 132503030849705) (lf 1585320401323032608) (lf 9664225296) (lf 132503030849705))) (node (node (lf 82209907356971112272592904) (lf 1135011022027194524) (lf 1657386792259289136) (lf 16644423800)) (node (lf 846763051944411276) (lf 1695823) (lf 3162371) (lf 131956428636256)) (node (lf 15637749927) (lf 53332287348761) (lf 3359079) (lf 15637749927)) (node (lf 1482805) (lf 1876195) (lf 12483493912) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1022393c1d70bb1 0xa7a394c287051a 0x1c9c23f472b858e 0x1cbe2e8857e8e5b) (w 0x16ea288c5110a7d 0x16f42d1453f8b7a 0x67435145a38b76 0x16f42bb47318ce6)) (q (w 0xf8439ac5bb0e67 0x12fa39cc4c10e6f 0x1cbc2dc44bf8842 0x161628785848e77) (w 0x5ec114473d881e 0x5fc21d473f845a 0x1d0e2e8859e8e83 0x19a23a2c19d039d))) (q (q (w 0x1084396474780ea 0x14be2e0852e8e5b 0x15fa3a4c0cb0235 0x6c4277457f8e86) (w 0xf4408c474b835e 0x1d3e23184848e9b 0x13f23a8c169082d 0x17242ba4753896e)) (q (w 0xcac1f647558b8e 0x9dc26d82608eaf 0x1d6e03a81168eb3 0x1ac3aec64d0029) (w 0x199c03a86868ebf 0x1d8e03580148ec3 0x1a023b2c6670c7e 0x17123b1c6650ec6)))) (q (q (q (w 0x15f42bd47678a26 0x154e2d385528ed3 0x15523b5c33507d9 0x17442b245558afa) (w 0x523b7c5730edb 0x1db42e246518ca2 0x1dce33280148ee3 0x52329c6530029)) (q (w 0x1dd607686438c86 0x1494148850b0a91 0xf041de829e8a17 0x1dde0b481c88a4b) (w 0x8a232bc6570029 0x10142764779896e 0x16f42ae477b8806 0x15662e885588efb))) (q (q (w 0x18fc00a477f8b72 0x1e0e3be85508f03 0x1a5a3c2c1690459 0x1e1e346868906fa) (w 0x171a3c4c5590ae5 0x1b408b45c78b92 0x1b7432681568f17 0x1e362a182908c9b)) (q (w 0x1996388866502ad 0x73a3c7c3d109f9 0x136c27e47918082 0x1e5603581168f27) (w 0x3d43cbc0b50229 0x1a0c31f80150f33 0x19cc0cd86528c7f 0x1b4035866c8f37))))) (q (q (q (q (w 0x4ec09f822c8f3b 0x3dc07a86508f3f 0x1e8e0ce81c88f43 0x3dc3d2c06b0235) (w 0x3dc07a87808f4f 0x13740ce84508f53 0x1d41eb811a8f57 0x1d9e3b3854c8f5b)) (q (w 0x15321e7c3cf09f9 0x1ec62b987af8ba2 0x17242b347b3860a 0xe8c3dac55b0acf) (w 0x1ee62c2855e8f6f 0x106a3ddc5bd0aa1 0x5a40e747bd82d2 0x1f061a086ee8f7f))) (q (q (w 0x1a023e1c19b039d 0x10323e2c61d04da 0x1e4413147c78842 0x523c8c4f90336) (w 0x1e7c00a463d8c7a 0x192400a479f896e 0x1f2610380aa8c93 0x10e20b7c13b02dd)) (q (w 0x10e624484870592 0x1f2e200840509a1 0x1f3605b81f90451 0x1f3e16382cb0915) (w 0x19fa287c50f0b49 0x1ba22d2c66f06fa 0x1c0e31587030772 0x1f460d781bb08a1)))) (q (q (q (w 0x9122c7c5d10b1d 0x16ba122c247029a 0xbbc17142478b7a 0x16aa3e9c3150b5f) (w 0x115c24345d18ba2 0x1f5e27d81168fab 0x3e23ecc49909c9 0x3d408a47db8016)) (q (w 0x1f7e2dc84c28fbb 0x16ec272850d0b95 0x16ee20184748a1b 0x172e101820b04c1) (w 0x170427f47e189ee 0x1f9624d84c08fc7 0x16023f3c5c90b59 0x103c2d6c5ad0b92))) (q (q (w 0xd5405547e9892a 0x1fb616680328fd7 0x13fe28084ff000d 0x1682280c2bf0571) (w 0x140418847ef8b8e 0x6b40d34501862a 0x73a3f8c1cf039a 0x1fc63f8813b027a)) (q (w 0x46a194c329053d 0xffc1f947f3815e 0x1cc08c47f58282 0x1fe627d81148fef) (w 0x1fee023804908a9 0x13ec08c47fd89ee 0x10c02284548fff 0x200e231844c9003)))))) (q (q (q (q (q (w 0x13b22a6c7430a99 0x12d41f9474388c6 0x20161a984a887e7 0x201e1d4849709e1) (w 0x72a404c5a70b29 0x72a405c1af0366 0x11c0e7480d82f2 0x17242c8480f8fe2)) (q (w 0x115c24b84ee8b23 0x204624084728b93 0x452409c2cd0319 0xd5c27948158186) (w 0x206624c86d4902f 0x206e03980750c79 0x19f240ec1d10399 0x1164273481f8e4e))) (q (q (w 0x208e2ac859e9043 0xdc4412c2c1056d 0x116423e482786ea 0x20a62de858288fb) (w 0x20ae013802b06e9 0xa7a416c0750621 0x52c124482f8722 0x144c2d584909063)) (q (w 0x135c10784aa8b57 0x26408a4833899e 0x130241bc22d106b 0x7a241cc499070a) (w 0x10da0f4c1eb0296 0x7ae26784d30312 0x15fe23f857f0819 0xc5241dc19f039d)))) (q (q (q (w 0x1374225483d80ea 0x21060bd816e907f 0x211611688438452 0x139a2fcc5f90029) (w 0x150a289c5130b8a 0x150e14880070fc6 0x2940508031005e 0xbe08e80d501ae)) (q (w 0xa7a018c1450029 0x10144194145866a 0x17c08b4335899e 0xd361a683468fc7) (w 0x21261ba884786e6 0xbd41f4484b804a 0x107c268484d87da 0x142e2858142909f))) (q (q (w 0x21461f582c707d1 0xad2429c35309d9 0xc941f048558582 0x16a62be85a890af) (w 0x1a0242cc3d10f31 0x104c3fa485b89e2 0x7d60fa82288827 0x150a42ec33307d5)) (q (w 0x11d242fc2d305b2 0x144c2b2447585f6 0xd0434445138742 0x11022b2c3d50d16) (w 0x10a4245486188b2 0xd943c483e090c7 0x219e25684d090cb 0x21a61c9838f053d))))) (q (q (q (q (w 0x512417c38d105d 0x6dc23a41458662 0x15aa198c48b090a 0xe8423ac5950b4e) (w 0x1cdc2614595888e 0xdd22d3c421070e 0x73a1e9c3d30556 0x1dbc1ee4737901a)) (q (w 0x16ca435c3a3101b 0x21b62b684910afa 0x4422bdc5a90af5 0x1ec418045a980be) (w 0x118c340486f87c2 0x157439983dc90e3 0x59421684168abb 0x21ce19085d88e67))) (q (q (w 0x56c28485710a51 0x103c204800702e6 0x1a0413b861c8a13 0x216c294c3ad075e) (w 0xa4242dc3a9075a 0x15f42b045498a92 0xdbc01483708ac3 0xc44012830e90eb)) (q (w 0x21e618b83ea90ef 0x21d643a82b706dd 0xc3e18788770571 0x102243bc76f07bd) (w 0x604115487b8842 0x15dc3be836290fb 0x2206168845490ff 0x220e20e80290459)))) (q (q (q (w 0x10c420b817b09ad 0x221e0b28416910b 0x222623d87ef09c5 0x105420b802b0569) (w 0x10543a0841c9117 0x223621484ce8e83 0x10da447c2d108a1 0x151c148489182fe)) (q (w 0x103c0b984268a8f 0xe2c43a48938812 0xc0c3d883de90eb 0x1ece3d983e0912b) (w 0xb822b6c57d0ad9 0x15f6226844b0096 0x160a44bc0cb0ccd 0xd441f645838f76))) (q (q (w 0x226627d83eb0f77 0xdba44dc2a50601 0x10a424242ab8556 0x227e0ac840a913b) (w 0xd82450c0410231 0xa84182477f8efe 0x8a401382269147 0xc5c196872c914b)) (q (w 0x1f2604987c8914f 0x12a20fec13f03f9 0x101425544a9880a 0xfd60a083f48957) (w 0x68a0fdc13f03f5 0x4f40d341a3827a 0x69609e81a4834f 0x11ca253c405094d))))))) (q (q (q (q (q (q (w 0x100421b44738806 0x10ee200843a886f 0x20b23dec4b50f79 0x1b440d482d87ae) (w 0x201620288049037 0x20f21f9c14107e5 0x12b4446483d87ae 0xf4e25983d2911b)) (q (w 0x7c2213c3f9084d 0x4cc0ad4137826e 0x7c61fd846082b7 0x20420c8c1350321) (w 0xf443f144618806 0x20ee035883a9023 0x217a442c4ad1109 0x140c003485f8512))) (q (q (w 0x141628280068a07 0x50a003c507000d 0x148c0a145078a42 0xa462a282908287) (w 0xd2a176c54b05d9 0x14621a5c5bd0aae 0x150428d45198a82 0x147e2a0851e8a37)) (q (w 0x14c2290c5c10a59 0x170c28145238b86 0x50e2e181428a07 0x1412148c5c30521) (w 0x167400345058b6e 0x14b62b88546800f 0x14aa28bc5350a2d 0x4ec00a452b8a6a)))) (q (q (q (w 0x5260a480148277 0x520a0c1410029 0x4f400a41318262 0x4fe09f8014827b) (w 0x520a3c1470029 0x195400a45318c8a 0x150632d80148a6b 0x522a2c6610029)) (q (w 0x198c00a45478c36 0x155e32f80148a97 0x55a00ac5d70029 0x440ab400d801a) (w 0x4e00981568023 0x11820abc3ff07e9 0x1dfc25f43f585ee 0x12fe16b889a88c3))) (q (q (w 0x19b22b8c5670a9d 0x167618b832b097e 0x16de008800d027d 0x108e21184250a15) (w 0xc1a212c8410459 0x1ed41d3450b8f06 0x122c0db85ba8b7b 0x3bc13045bb890a)) (q (w 0x170e15087408b83 0x175e06380c10281 0x41404782110151 0x217230dc1150202) (w 0x15c41d346458786 0x4c006863c8cab 0x10a4198465b8022 0x197e15883748663))))) (q (q (q (q (w 0x1f142d085c709c9 0x19ec22b857d114e 0x19f4210888908b2 0x1a0424c83bf0752) (w 0x19e433b829f077a 0xc12330c3170fea 0xe8202dc05b0552 0xd042ce86638ae2)) (q (w 0x1dfe195866d05ae 0xb4c07283810a85 0xe841d1836105b2 0x12dc3378341054a) (w 0x1db402d866709fa 0x13942e287af0ab2 0xce433685d90f8a 0xc5c1f186610656))) (q (q (w 0xd2431d866b0cea 0x19c41df861d0752 0xef4340867f0932 0x16e33c8677053e) (w 0xf4433b87bb053d 0xe063b883a28673 0xce22a1c3d107d9 0x1d9c180405b80b6)) (q (w 0xce622c82d709c6 0xf8c27e84b50ccd 0x2bc1b3405b80b6 0xfbc3a081150542) (w 0xd041d1849101c6 0x16c2a143e38cee 0x16e33b829f06a2 0x98c12f80f503f5)))) (q (q (q (w 0x1d0625886668cc3 0x1d9e22c82d70a25 0x10241d0856d0b0d 0x1e3a3b8c2d7054a) (w 0x19a202dc05b0e82 0x116433d874189ba 0x126433c84211112 0x170c19c47bb8cfa)) (q (w 0x126433b867b02ae 0xf8a19cc67d0cfe 0x17142ac876d0ba2 0x19ec22c84e307c7) (w 0x13dc27c866909ba 0x170e33e867f0932 0xaac33687410671 0xc5c3dd85c30cde))) (q (q (w 0x19fc27b84f90752 0xd3c1a884f907da 0xef4340805b0ce2 0x139219cc677053e) (w 0xe843b685c504da 0xd04195866d05ae 0x170e1d484990cde 0xe84248843f09c5)) (q (w 0x170c1f6443f8b8e 0xd4433484dd0cf6 0x13e433883bf0c3a 0xef4340867f00b6) (w 0xce619c8677053e 0xd4419c889706e1 0x16c27b84f9069e 0x139a19cc677053e)))))) (q (q (q (q (q (w 0x11ec2d085c704da 0x138e22c83a9062e 0x16862e785110509 0x137433d84e307d9) (w 0x1874340867d0cd2 0xae418944e389f2 0xc3c17180450012 0xfc43bf87710cda)) (q (w 0x19e433484dd0cf6 0x19bc1a084e3111a 0x19c41df83bd0752 0xce4267841f09f2) (w 0xd4402d84f706ae 0xc02171c677053e 0xfb2187c47b0a9a 0x116416b830f062e))) (q (q (w 0x19b433484dd0cf6 0x19dc33e81eb0556 0xdbc15084cf083e 0x21d20f5c4f909ee) (w 0xb8c0f5888d0eae 0x19c41de8681069e 0x13dc1ab833909f2 0x19dc14f835100b6)) (q (w 0x7ae1e883e880b7 0xee413683e309c9 0x18f2155c67f0932 0x1cb2171c0c70182) (w 0x139433c85cd0a1e 0x19f41dc826d0556 0x206a155c67f0932 0x454187c1170182)))) (q (q (q (w 0xce6334866701de 0x7aa1a7c27709e1 0x115c23d41eb80b6 0x157c340850f09da) (w 0xa9423083610932 0x8c09d436f8842 0x16fc28788a687c7 0x10841b784c30cda)) (q (w 0x8d433384b50cf2 0x226418b83410cfa 0xddc33f805b0f1e 0x19bc1c785fb06a6) (w 0x19dc14f81eb0712 0x116628684c086df 0x118624c83b904da 0xa9c271c2a310bd))) (q (q (w 0x1264438857c8a1b 0x16e42ce84c10cf6 0xd842af85590aa6 0xfcc3368679054a) (w 0xfac27e832b096a 0x16c11a866707a2 0xd041c785fb06ee 0x19dc14f83890cde)) (q (w 0xdbe1b7867f03d6 0x13f22cec4630af9 0x14b42cd45bf896a 0x20242af41f183e2) (w 0xfc41b084410b37 0x170e1a082d7054a 0x19c22e7c0630231 0x31c08c436f86de))))) (q (q (q (q (w 0x1d0627c83e88e5b 0x4623abc36f00b6 0xc0c1b18059015e 0x15ac2b485530efa) (w 0x1e3e24c86808eff 0x454071877f074d 0xa8c05780b110be 0x19d41b08363054e)) (q (w 0x19bc1a084f90c76 0x136c3c7477f8cda 0x16e411a86690982 0x19fc1a4877f0ab2) (w 0xc5c1c785fb06ee 0x16c1b784f907d6 0x19dc14f87570712 0x136c15586808eff))) (q (q (w 0x13dc19c86690c3a 0xa7c3ab83890cde 0xcac19683170cee 0xdbc27c83eb0efe) (w 0x7aa02dc67100b6 0x19dc14f805b071a 0x7ae1a0866e80b7 0x13ca155c4291115)) (q (w 0x84c254432b8426 0xce643683a0865b 0xcb6276832d09e5 0x196a1b7c2f10895) (w 0x14a427943898cee 0xf5427e438d8752 0xf1c1e4829e8cb7 0x38c02c8112878f)))) (q (q (q (w 0xf261a888528227 0x13f232dc4b30cb5 0xb5c33d475789ba 0x122416484868eff) (w 0xba417383008f1f 0xba625a822885cf 0xf72066c0cd0cbd 0xe427f465f8eaa)) (q (w 0x1eee16883028eab 0x210620e82c3082d 0x214e13282750349 0xdca42ec87f07b9) (w 0x7ea158c4b30562 0x99413181fb840a 0xb1c165874e8967 0x684079826290db))) (q (q (w 0x21d604c822890e3 0x18f243fc2a506c1 0x664131488980c6 0xa4c21585ba911b) (w 0x16ee13a83888857 0x8b4115820303f9 0x226e063816d1133 0x222a453c37709a5)) (q (w 0x1caa454c4150582 0x20ca395c35105ea 0x1e32455c2950866 0x8e426847558eaa) (w 0x9d4279478d894a 0xb2441948ad88d6 0x14840c84833852a 0x7e411641918a0e)))))))) (q (q (q (q (q (q (q (w 0x9bc0f982608a43 0x10c411e84d6915f 0x60426b48b1895a 0x22ce2318435090e) (w 0x16e14a829900b5 0xe3245ac4f90229 0x7e431e438d89b6 0x22e626c84fc916f)) (q (w 0x22ee1ee876f0749 0x21fa45ec3170915 0xf4408a48bf8682 0x230e163842a9183) (w 0xf7a462c1bb09e1 0x11bc27748c78af6 0x16ee10585ba9193 0xcb2465c49709a1))) (q (q (w 0x11a626c829f08d2 0xf722d5c3ef0b55 0x107c20d47358e6a 0xc9e1938328919b) (w 0xca618a8049022d 0x4da467c0bb0451 0x15ec1f045338a66 0x15842d9447b88f6)) (q (w 0xa64236832c91a3 0x11b614c8472865b 0xc9442b857b08fd 0x215e1a083628af7) (w 0xe82469c34106c1 0x45246ac5670682 0x1ed41b348d78182 0x236e1a088d98742)))) (q (q (q (w 0xfaa46ec3850cfd 0x11a246fc3910a4a 0x129426944698a4a 0x238e1ab829e91c3) (w 0xfa246fc8df07d9 0x198c25f48e58a4a 0x15542cb48e785ae 0x23ae1a984aa91d3)) (q (w 0x12c427e48ed89a2 0x8ac06081fc91df 0x2ec08c48f1844e 0x23d61bf866e91e7) (w 0xdca47bc4b109ad 0x9dc30f42ad855a 0x23e61d683af0d32 0x21aa47dc19b04c5))) (q (q (w 0x8d434b48fd8682 0x24060ce826491ff 0x992481c3ad0d15 0x78434a49058342) (w 0x992483c31f0bb6 0x242e1318909840a 0x99440582050019 0x73c0bc84f704c6)) (q (w 0x443c0490d8396 0x176a487c68f0026 0xebc43549118642 0x2456006890e9227) (w 0x72a032c0650399 0x12040e5491783c2 0x24660ed81ca8903 0x13c218ac06f0629))))) (q (q (q (q (w 0xd043db491b840a 0x7840e647b791a6 0xf440778116923b 0x248603a8312923f) (w 0x15643ef492389f6 0x10641b1841f0fbf 0x248a492c1570682 0x111a3e9c4fb0fa6)) (q (w 0x1a441f888bf0b36 0x166e16b8377095a 0x1a5c11a89250971 0x1f4c34389238b36) (w 0x73c0c7819d0d26 0x2e401380290bfa 0x1f5c07b80950f02 0x1a2c333868306ee))) (q (q (w 0x1a4a3ebc0af0d12 0x63c0e2819d1246 0x18fc04b85fd04ca 0x1c43b2810910aa) (w 0x1f5c03a876100d6 0x13dc27d8377015e 0x1a2434586670d06 0x248e190886e8faf)) (q (w 0x1dbe1ee876f0741 0x13ec08c80710c7d 0x11142e484c0924b 0x1184404853f0d32) (w 0xe9c30f856b0ad2 0xddc07180ef04a2 0x63c345868309ee 0x249e27886988b93)))) (q (q (q (w 0x17f411a85c90229 0x166c34b8341124a 0x1a0c27d818f0336 0xb5c3eb86890cce) (w 0x166e349868b0d0e 0x142e152850b117d 0x172603887dd0ec9 0x1f5c333868309f6)) (q (w 0xd042de88be924b 0x1e040b586910b7b 0x73c07180f701ea 0xb5c2cd89250236) (w 0x1a0c27d83770d0e 0x1f5c344868b0cce 0xee4493459b8d26 0x12e43db84c50752))) (q (q (w 0xabc01581cf04a2 0x1f4c30f87810542 0x38c07b80ef01ea 0xddc2cd80750236) (w 0x199c34184f709f6 0xabe3eb86890d16 0x12e627d80750231 0x1a443fa88810b79)) (q (w 0x24340e780e302d6 0x67427b868f00e2 0x113417982e08b37 0x220627b87d388aa) (w 0x1a1c2cd87a90229 0x1a2c27d83770972 0x199c15787d70d12 0xdac3ff42af8d06)))))) (q (q (q (q (q (w 0x199c1b584fb0b92 0xe7a157c2af0d06 0x24521b5c39b052a 0x3c4081439b8d1e) (w 0x1cec20640f184ee 0xe7e11a84210986 0x97a25cc1610391 0x24422cdc2630132)) (q (w 0x1726333876100ce 0x40408181b900a9 0x230c198839c8373 0xc8c2ed433186a2) (w 0xfac19880670d2a 0xa9418b869107da 0x2d418383030d12 0x1d843b282d70186))) (q (q (w 0x199c34780590042 0xda061c3d10d26 0x16b42484037830e 0x4fa198c40f030f) (w 0x10e22d6c0970042 0x9fa39dc14b03b6 0x4fa3ebc1b3040a 0x16bc18948c3812e)) (q (w 0x66c2594313907a 0x20f60b4822a8b5f 0x243609e813b039d 0x1de2194c06d0651) (w 0xb2c20d4425884a 0x2456150840e9223 0x5340bd81fd0451 0x113a492c89902de)))) (q (q (q (w 0x107c20549278fea 0x111c2c885809253 0x94412492b881e 0x1342412c37506e2) (w 0x9420e49299252 0x1224356492d8046 0x31c060875c925f 0x214e42982609263)) (q (w 0x230a499c9310235 0x24d61158227018e 0x116249bc429082d 0x8a222cc499070e) (w 0x13ca41ac0c1106a 0xb0c15c493988e2 0x39405080fc8573 0x113417984548587))) (q (q (w 0x1156152830485e7 0x11ea49dc32308fd 0x3bc08a447b863e 0x24fe233844c927b) (w 0x21de1d788770749 0x44006813d0391 0x2506008800d0276 0x1a9c008800d0c85)) (q (w 0x4400686509287 0x2e40388118928b 0x15c62b88302928f 0xc8c4974949874a) (w 0x1ac0e5492f862e 0xdf4435494b8336 0x72402083e2929b 0x1ebc45143e38396))))) (q (q (q (q (w 0x253e16b86aa9147 0x166a4a8c0131285 0x1fda4a9c79909f2 0x66c09e47f787ae) (w 0x255e07b826292ab 0x25024acc59b07c5 0x256413149418026 0x11f42a6830292b7)) (q (w 0x20824aec32305ae 0x9b409183b90b42 0x13bc1ab84a88b43 0x1fd4226495f89e6) (w 0x258e0ed83e292c3 0x25960b380bd0459 0x202a4b3c0230231 0xc8443b496980e2))) (q (q (w 0x13dc130496b85ae 0x8b24b6c1f9045a 0xf5408c47f98ff2 0xa941a0833092df) (w 0x25c639a84c08663 0x25ce011807502dd 0x25d613281af04c1 0x225619082d71129)) (q (w 0x10724bbc0bb0229 0x210415a4979896a 0x25f61f9888092f7 0x7224bfc20b04bd) (w 0x231a4c0c18102f6 0xd044a64983875e 0x1cf639e856a929b 0x261602c88950ec1)))) (q (q (q (w 0x153a4c3c2750cc1 0xebc4c248d591aa 0x205e40b84a89313 0x1fc60e781950fe1) (w 0xc1418187e50a19 0x15cc2bb87af0a7e 0x1774097832107c2 0xdf43f8805900ce)) (q (w 0x1a7c351869d0d42 0x4541ea83d107ae 0x190435786690026 0x8bc0fc86a70d4a) (w 0x3c11d823f046e 0x25d2286c7f90112 0x8dc3348389116a 0x1a9628682150476))) (q (q (w 0x1fe613281c50221 0x1fe24aec1d712b9 0x11bc39d47f9916a 0x262e235844c92eb) (w 0x46a4c6c4d9032a 0x1eca3a3c3d70e8e 0x263e1528321025e 0xf4434f86a306fa)) (q (w 0x19c2ee811507aa 0x1d1c34e811100b2 0x5a43fc86af0d52 0x8fc28682150d4a) (w 0x64c40582628a1b 0x107c3de85408d4b 0xc1426182a1054a 0x15cc2bb87af0a7e))))))) (q (q (q (q (q (q (w 0xc84097837d07c2 0xf541e8875d0ca6 0x19242a58015022a 0x1c403580671036) (w 0x8fc117811100b2 0x233426147478a1a 0x16941f085770a7e 0xac633f84b50562)) (q (w 0x19bc2d282a50f65 0x1fe425b83728ff3 0x8c01282b10cf2 0xa541a342b180b2) (w 0x1d8a15bc373056e 0x98c13385bb0fb2 0x18f40cb823f0cfe 0x8ec11b83890cd2))) (q (q (w 0x125c20d885b02da 0x130c26082a1083e 0x1ebc2e3853f060a 0x19e42b985750aee) (w 0x19a411787f907c2 0xdf440d866d00b2 0xd1e11f867f0cde 0xd1a2d4c5a91111)) (q (w 0x16a42ec8321025e 0xf541e886730ce2 0x19b408a84f909f6 0x4443a3850d1036) (w 0x176c0978894868f 0x67402c80670d26 0x6040bd81c9039a 0xf5c34386830cce)))) (q (q (q (w 0x1ebc3dd450d8d16 0xf7c34985730f56 0x6ec2ed812f130a 0x98c02c80670b92) (w 0x14341cd81930d4a 0x1a2c1eb86870cce 0x16a634184f90b96 0xbf4088806700a9)) (q (w 0x64c0cd84f3020a 0xebc13186990c3e 0x16a41d488f9075a 0x1a0c33384f90d16) (w 0x1a3202ac115068e 0x1561a380551182 0x172c35281810021 0x45c0cd84f90396))) (q (q (w 0x1a0c34787650f02 0x2ec05c80b50cce 0x80c4bf405580aa 0x21dc4478692820b) (w 0x1a542ed832312d6 0xe6c4b181b703b2 0x199c07183e3020a 0xf5c34384f901ea)) (q (w 0x187c1d7850d024e 0x154341868b01de 0x203217ec3d10d1a 0xb5c12083a50f0e) (w 0x6740c986930736 0xebc093850d05fa 0xf441eb868d0d0e 0x1a2c33380e307aa))))) (q (q (q (q (w 0x15434180ef0c3e 0xbf619f886a8483 0x1a0c3d48241128d 0x129a120c0550cce) (w 0xc943684347902e 0xebc31c43e38642 0x59c0e744a7875a 0x1a822d4c2410a1b)) (q (w 0x1a742ee862112d6 0x38c07b85c98d56 0x38c07a85c88c73 0x190c4b587a08b93) (w 0x542ab86490a8e 0x172607186390b92 0x1a8c07b80f50ca5 0xebc463847e8c73))) (q (q (w 0x1a842108325025e 0x1ab435485dd0c42 0x1d1e07a80eb0d5e 0x11fc31089830d41) (w 0x1084192812f01da 0x1ab435485dd0c86 0x24323c3c7470d5e 0x18e43a3878701ee)) (q (w 0x76c0ec81690e9a 0x16a40e581cf03a2 0x90405d823f00aa 0x54c23384388b53) (w 0x75c191857e8e8f 0xa943a386ad0842 0x70c35488250d3e 0x25f4116815902d2)))) (q (q (q (w 0x15fe34e86af02a6 0x108435889750d59 0x20a41d2840d0772 0xc1c2a785510ace) (w 0x1aa4412869f054a 0x38c0ac821d02d2 0x43402c81530176 0x90411f86af00aa)) (q (w 0xc1a10ec0750d3a 0x1aa415283410caa 0x8b425b84b50d3e 0x15fc35582d7043a) (w 0x177434e86210d42 0x3d407580990136 0x16411d823f01c6 0x43403a806700d6))) (q (q (w 0x1542d482410176 0x16a4038806b028e 0x136c23884ee828f 0x21a423086810b76) (w 0x2ac25480db06ee 0x19fc0a9822f00b6 0x334412421d8c3a 0x25f41bb82fd019b)) (q (w 0x253433d82b10cde 0x19cc1d7896b0642 0x19b42ec8123043a 0x1cc086801d00c6) (w 0x8ec11b80e3045e 0x8fc33f81530176 0x3dc31e86710482 0x19a4077861d01ea)))))) (q (q (q (q (q (w 0xf7a158c14700aa 0xf542b985cf10e6 0x21ac1d185a50eda 0x11c605d896e85fb) (w 0x7ae120867103d6 0x19b425b83d50559 0x21ac17e83770b4a 0x19cc1d7812703d6)) (q (w 0x18f430e82b10e9a 0x19c407b80f501de 0x15407181470cd2 0x51e12080bb047e) (w 0xab607a86a70025 0x11c4158c0710f3d 0xab44a180f70176 0x253217ec2370476))) (q (q (w 0x1bb42bfc3af024e 0x1d34387862f0df2 0xe2405d8071001a 0x14dc3b683a68b53) (w 0x48c2ab828505ae 0x74400a86491102 0xd04133806700ea 0x13dc12f81cf1282)) (q (w 0x4ec3d08547045a 0x16a432b813f0282 0x3dc07782fd0c9a 0x51c1c482ad1286) (w 0x8dc02a80e3045e 0x90405d823b047e 0x250c07785a8828f 0x38c156864d027a)))) (q (q (q (w 0x169443542ad808e 0x7ac33983af024e 0x19c405d80e30e9a 0xab40c980ef0c3a) (w 0x8dc11f823b028e 0x19ca0f5c0550482 0x1764091896b043a 0x1cc00e80630cda)) (q (w 0x19c430e867b03d6 0x38c07781990326 0x8ec0a382ad0176 0x1541208237047e) (w 0x1c440741eb8016 0x7ac334819502ce 0x8dc11f823b055a 0x7ae0a380550482))) (q (q (w 0x38c3a6857f0c71 0x8fc34f86af0176 0x1a8407586210482 0x51c02381eb0c86) (w 0xee4358421d80aa 0xd1c497874b1292 0x1a7411682d709ee 0x19c03a81c50bba)) (q (w 0x1884350821d00b2 0x65407580990d56 0x2ec07186690c86 0x6c40d681af008e) (w 0x8dc11f823b055a 0x7ac0a380550482 0x3d40c9863c843b 0x8dc15681eb043a))))) (q (q (q (q (w 0x11c120823b047e 0x8b20f5c055028e 0x3d412a813d12ce 0x2ec25b83d5008e) (w 0x2c0fe8964843b 0x11c211bc4b7046e 0x1e7c04c822d038a 0x12dc10e8669046e)) (q (w 0x2ec0a3804703d6 0x25ba0a3c0550482 0xf4c4b941eb8196 0x17fc0908620843b) (w 0x20940b48668846f 0x8b40bd81eb043a 0xf543cf80990136 0xada0f5c4b70196))) (q (q (w 0x22840f5421d869a 0x1eca0f5c3d50196 0xc942d3423f8642 0xf540f58114855b) (w 0x4ac15641eb8196 0x19e4339867d055b 0xade33f85fb0bb2 0x2c33481671131)) (q (w 0x7ae06584b703d6 0x1a1c34688950bb5 0xebc31042fd8d26 0x118c24343258d46) (w 0x11c616b830087a7 0x20520f5c1eb0d05 0x522bfc3d501ea 0x16a6038806700d6)))) (q (q (q (w 0x20ac31cc02b108d 0x1d1e038811a8cab 0x9123a5c3d50192 0x1a52257c4b7095e) (w 0x59c116469592ba 0x1eee03887648f67 0x46408b80c90f51 0x3262bf83d50f76)) (q (w 0xf5406582b10231 0x1fe626e87d28563 0xac4406c0f70229 0xf542bf80c90196) (w 0x452407c1eb0563 0x1e7a40ac3d504a6 0x205412e80f70caa 0x51c25783d50afe))) (q (q (w 0x203c33382150196 0x259c3cf481583d6 0x205413280f701ea 0x32c0f583d5042a) (w 0x33240ac80f0cce 0x1e7c0398025108e 0x14841ea811501ee 0x203c33380cb102a)) (q (w 0x4640f58147095e 0x203c33380cb07aa 0x10c012879e80e7 0x1e7c415822c819b) (w 0x3343a480f704aa 0x15fc1ea80cb06ea 0x205e2bf81ea902b 0xf5408d80cd108d))))))))) (q (q (q (q (q (q (q (q (w 0x12bc03988150196 0x51c0f5880f0cce 0x18e411640cd902e 0x33407b82550f3e) (w 0x32c0398815102e 0xf540a38667095e 0xc1a039c80f03d6 0xeec37b40cd8cc6)) (q (w 0x17ca0f5c4a70c52 0x10c13144a78932 0x2122257c0f7022e 0x16b413045f389ee) (w 0x157442b45ad822e 0x18e61f886908abb 0x244a331c2a50d21 0x12bc2d6480f8682))) (q (q (w 0x3843f580d8895f 0x13f412d81ce8b5b 0xbee17d84728fd7 0x57c06c82110735) (w 0x202c12881cf003e 0x1c405c81110482 0x81c12f415f8cce 0x84600f81bf01b2)) (q (w 0xb5c4b5890710ed 0x7c10885ac88e7 0x11cc349819d039e 0x38c27c82410016) (w 0x1a2c3fb86870222 0x1a3430f8127128e 0x199c03880b90e9a 0xddc2de421182be)))) (q (q (q (w 0x1a4c070869105ae 0x7340ce801f02d6 0x1a240af821112b2 0xf5407186870d16) (w 0x251c08887f709f2 0x1c42fe80b90482 0x2624345415f8cce 0x176c42c81230d1a)) (q (w 0x84633380670eca 0x2d40e5819b0f01 0x16b63d486670222 0x36406e84b90fd9) (w 0x9943fc80930fea 0x2d434984f9033a 0x1d9403a82110c7e 0x1542d6806b00ce))) (q (q (w 0x362108c6670f52 0x814049890f0306 0x2d40d984f904ca 0x1ac3b289530c7e) (w 0x1ea402a86670382 0x5e410285b680ab 0x66c0e7826304ca 0x13e405a86a50f02)) (q (w 0x84402a81170222 0x1a3c30f87a90bfa 0x16ba02ac15f0cce 0x199c07b811709f2) (w 0x3d405a811082bf 0x49609288948307 0x1a42108c2a5047d 0x106c2ed8689131e))))) (q (q (q (q (w 0x1a343b0817d0316 0xb341bb88550066 0x29c27d80d901ba 0x15fc3cc80b510b2) (w 0x15402c85fd0482 0x199c03a806700e2 0x2432019c6670f76 0x60c088815f0172)) (q (w 0x1542fe803301de 0x159442e40338cce 0x81c08183a900ab 0x13e4077826f04c2) (w 0x2192053c03306fe 0x176c1f1841b0cc6 0xe6c0ee81df030a 0x1a24343837f014e))) (q (q (w 0xa401381cd025a 0xf5c05780cf0d4a 0x44434684f909f6 0x3243dd891f022e) (w 0x3bc01980d10cce 0x33e0ce87f8814f 0x1a34344837f00a9 0x1a2c1d7805587a2)) (q (w 0x1a3430f81218242 0x45c08883d1015e 0xcc33380c90f76 0x1594435415f814e) (w 0xf44346837f075e 0xe1442b417d823e 0x1a4425686970307 0xc5c2a9877d097e)))) (q (q (q (w 0xe941f6856b0ad2 0x1a1c23982d70d1a 0x1fac18981cd055e 0xa4057811f01ee) (w 0x46401387450d26 0x324344868b02fa 0x199c3d4803301c6 0xc4e1bb83ec8483)) (q (w 0x136c1f482af09f9 0xee41d786990d1a 0x1a2c0be82410752 0x32407180330d12) (w 0x199c3dd861f0cce 0x73a053c15f014e 0x100444540c980e2 0x1a320afc3ff052e))) (q (q (w 0xcc30f83d10242 0x45c08880af0afe 0x152090c0a701ea 0x1a3434c8903025a) (w 0x25c130812104ee 0x44427c83d1015e 0x15fc07a8033022e 0x23e417e4055814e)) (q (w 0xf44346812b0d16 0xbe41f541218bb6 0x240c08081b90d1a 0x906007817d8752) (w 0xb2c16682450319 0xf0c14f83ed0722 0x53c06883eb077e 0x51434a868a831b)))))) (q (q (q (q (q (w 0x6e2157c14f077e 0x634157810105f2 0x261434541018bb6 0x404346818d8256) (w 0x48408a808f0482 0x7040e2839b0d26 0x994139826f033a 0x3d4007803304c2)) (q (w 0x1d8403a8059014e 0x199c02a80670bb6 0xb5c46a80c28203 0x90634686890d16) (w 0x1d842bf8033031a 0x199c02a80670bb6 0x45426e869309c2 0x5f405380f509f2))) (q (q (w 0x40427c8115011e 0x19c05380f5001e 0x1a62047c66700aa 0x29c07a808f0eb2) (w 0xf24262839c811f 0x111422b810189da 0xc5c181854f0b22 0xfac1f4885109fa)) (q (w 0xebc16b868d07a2 0x4020bec3a90c3e 0x18e2080c3e910a2 0x149415f82c90832) (w 0x111c22b83ef0202 0xc0c2a78591088a 0x13f434582d7062e 0x149416588128203)))) (q (q (q (w 0x237c1f583ed048a 0x49434683d10202 0x1a4c0a7868b02fa 0x6740e081c50736) (w 0x99413a8271031e 0xcc06884db04c2 0x164053857f01ea 0x15403385db0ec2)) (q (w 0x406047861f0cce 0xe84223848f09c9 0x5f62b385910b8e 0x1a340be854f0185) (w 0x1a2c16b83b9024a 0x6743498121022a 0x9841328267031e 0x16405380f50066))) (q (q (w 0x19c2ed876100ea 0x23c30f866700aa 0x902061c1010d32 0x1a4c34583b9024a) (w 0x30c27c84dd022a 0x23c30f81010d32 0x164053857f01ea 0x15403385db0ec2)) (q (w 0x115c3d5408f8cce 0xc0c13382d109ce 0x6743d785c704c6 0xf7c34985730aea) (w 0x16434c83ad031a 0x4ac3b083210d16 0x15ca061c0670bb6 0x6141ef841b1146))))) (q (q (q (q (w 0x187c0b084b9075e 0x1fd413a82770026 0x6743fc826307fe 0x187a080c68b001e) (w 0x26141d483af01e2 0x4ac06181010d26 0xf44346868b0642 0x24c08a84f909f6)) (q (w 0x176c04781f7012e 0x29c07a80330ec2 0x15403a806700b2 0x7ac38140338cce) (w 0x23e17d84f080ab 0xc4a053c20f09de 0x5ac0e640c3862e 0xcdc14f40f1925a))) (q (q (w 0x9c0e641018666 0xf32090c8c30042 0xd5c1e382f50a4a 0x134c1658890824b) (w 0x224426b412b89a2 0x4ac2558353052a 0x63614c833a82fb 0x7ae0d881b70391)) (q (w 0x26040e68043034d 0x69e0c0817b0296 0x7de1b087830601 0x90614a81450855) (w 0x916231832b0e85 0x13ca157c4330919 0x121a092c4ef024a 0x8f447b42f58852)))) (q (q (q (w 0xbee16b83a485f3 0x141a0c3c1870811 0x10bc14f42fd8a5e 0xf1c13d84f48627) (w 0xcce2d286728657 0x17fa06ec14701b9 0x19ba1a9c6af070a 0x12c425b867f070a)) (q (w 0x152a1c8c6670bf6 0xb21e1c5f9070a 0xb603880c702ce 0x18221e3c13b1269) (w 0x1c0220cc37d070a 0x106620c861506fe 0x10ae36c83870c09 0x238a217c0c1106d))) (q (q (w 0xfb442683e90592 0x574478443387a2 0xa6419e4445829a 0x1b9219ec3e7052a) (w 0x89a1f3c4190856 0x1e7c3ae44198412 0x1bf41bf86108857 0x1ac04e879e88e7)) (q (w 0x1d243a583710452 0x722246c0cb07aa 0x89a247c1cd0086 0x131627b88f1049e) (w 0xd0442b88d10929 0x6140bf81cc8a5f 0x3dc07a842a8acb 0x9922bfc0cb0e92))))))) (q (q (q (q (q (q (w 0x13ec27b811b038a 0x169606081f90452 0x16b608d84f90b95 0x66c08d84f904c5) (w 0xa94432461f81ee 0xd9415287c08c73 0x135c1f3463f86c6 0x3dc088466386ee)) (q (w 0x1a3607a813a8d0f 0x1a32343c6870222 0x1cf41d3468d81ee 0x133a348c2d707e2) (w 0x101414e84010732 0x66c4614693852e 0xfca34ac26104c6 0x6dc1fa43f387fe))) (q (q (w 0x1c06258878c87eb 0x1d22381c0cb1261 0x1374438473d87aa 0x1d2626c88ac8e87) (w 0x173a2dbc0130b6d 0x54c4ba474b8172 0x91626c82448eb3 0xca23b0c2971155)) (q (w 0x1cf4499432987ae 0x17ce27c85f28ecb 0x10923c0c00b1135 0x10042194425896e) (w 0x4ae3e5812a8867 0x108a195c1530655 0x12d43c043f987f2 0x1cee0a9873a8847)))) (q (q (q (w 0x12322d7c00f0b5d 0xf542bf448d896e 0x16860eb85a08aff 0x1fca3c0c6a712a1) (w 0x1564469478d80b2 0x46c00487da8f53 0x1f6e190866c8f77 0xb820fac0c103e9)) (q (w 0xb5c28547ed85de 0x1fe61d6894c8fe7 0x1de43cf809d104d 0x121a04ec073096e) (w 0x55a409c4010806 0xa9438c4815832a 0xba40b748178daa 0x235a174c14d040a))) (q (q (w 0x5a4095482b81d6 0xb5c2de412b8962 0x105c420843a906f 0x2106060813c8877) (w 0x1512108c2110be1 0x11c0e3484780e2 0x10843ef83649093 0xc7c31c47df854a)) (q (w 0x21361d488788c73 0x1d320fac1f50025 0xf5404e485180ce 0x216e0b288f0813b) (w 0x1134225804b0345 0x21763ec867e8347 0x219649a81670275 0x462438c3af1175))))) (q (q (q (q (w 0x31c486487380ce 0x31c00a48798182 0x222610984d09103 0x1b1e2f383230d8d) (w 0x215a41ec4b51079 0x2432447c5730ab2 0x31c11248918026 0x31c44c489b82ce)) (q (w 0x22ae4bd841c9147 0x15ca43ac0c110e9 0x126437347a98f52 0x22ee16b8446915b) (w 0x130a460c0730ef1 0x6540e447358e6a 0xd616780349187 0x112a167c7f90ee5))) (q (q (w 0x257a184c4890612 0xd0424847f989b6 0x11bc1a388c8918f 0xe1c1dd89709193) (w 0x22de45b82288777 0x3400880130281 0x7cc2db48cd87fe 0x238e009813a91ab)) (q (w 0x256a43dc3f110f5 0x11f247cc4dd033a 0x97223ec8210fde 0x8aa3f7c26f03e6) (w 0x235411448218052 0x55a013c02702c6 0x136c27747ab8f56 0x241e26e844c9207)))) (q (q (q (w 0x29e27b8151014d 0x240a1a3c3471205 0x12a2047c4db011e 0x23c26d834708da) (w 0x8c010822a811f 0x12ae0f984aa88db 0x123a079c0f30fdd 0xe043ec47ef8366)) (q (w 0x25411443818772 0x7e412f825d09ee 0xe061a08380921f 0x23e04781b7068d) (w 0x1de23b8c3410ee1 0x59446a4779818a 0x24be25a82290456 0x2332498c0cb1079))) (q (q (w 0x982499c239047a 0x17e24a1c4db04e2 0x17e24a4c0c1018e 0x3430680110026) (w 0x13ec078494d8c1a 0x25460c9859a81e3 0x254e009800d0279 0x8b4114820b02f6)) (q (w 0x34324495989f6 0x256e36580130022 0x200a3b8c3f10ee1 0x107c465480389b2) (w 0x1a843f9869e9197 0x19423f9c6ab0d52 0x25762a38653075e 0x44009800d0a81)))))) (q (q (q (q (q (w 0x6644c547078e0e 0x2596060886492c7 0xc0c15282d70e25 0x21d42d24967860a) (w 0x252c43ac93510ca 0x25be033891692d7 0x7aa418c1511061 0xf4408b497382d2)) (q (w 0x25ee076875c92eb 0x25ec08b497f928e 0x12be257811492f7 0x10ea4c1c067123d) (w 0x1e5a4c2c4170aca 0xbf409b479781d6 0x26260ca893285fb 0x22aa4c5c067022d))) (q (q (w 0x3b43f1498f925a 0x233e0a388ce9323 0x1c0c3b281c50459 0x264e0e286868ecb) (w 0x1932433c42910cd 0x4024cac1df03b6 0x21a41f683e9077e 0x75c49d43bf8c8a)) (q (w 0x18143cb86268c8b 0x178c3ae81290246 0x1e5e033807100d6 0x21a605a80eb0221) (w 0x48c302897f0c4d 0x46408b80950252 0x56441d47978f2e 0x265e1e886d892ff)))) (q (q (q (w 0x45408b80b50ebd 0x4bc4cb8796816b 0x21a44a3897a8ebf 0x1ac075875c8f2f) (w 0x2d64a38797016a 0x69e0c483d3034d 0xc9a3cbc3ad09c9 0x118c24443278946)) (q (w 0x201640283e892f7 0x1142265c4cb07d1 0x4824cbc1ad036e 0x5a441e8227091e) (w 0x266610584ee8243 0x26620d3c1df034d 0xfc424a4999841e 0x22f60e888bc9337))) (q (q (w 0x221a05bc0b70eb9 0x1cca443c4b50312 0x82c1134733896a 0x107c44f499d840a) (w 0x267e41783e8913f 0x34008813b0459 0x268627d88d50026 0x98413281af04fd)) (q (w 0x26960d882629347 0xa2c1b349a78376 0x6cc17a49a9850e 0xc7c2f749ab8376) (w 0x12aa1f1c3e30bc2 0xb2c1cc435786ae 0xd4626984d106a2 0x118247fc8ff0bf9))))) (q (q (q (q (w 0x5740e649ad846a 0x21f40e649af83ba 0x22924d8c4fb02ba 0x444a948a589f6) (w 0x240c104834692a7 0x78c0f285b69207 0x13e413a888c83c7 0x13e413a89a483cb)) (q (w 0x13e40a88275068e 0x223649787f4868f 0xa6c14e83cd0ef5 0x22fc33c43cd89f2) (w 0x269a4d2c6710cda 0xf5433749a789f2 0x26d621484d69367 0x1f22457c4f9115d))) (q (q (w 0x36607080d906aa 0xd5600888d51285 0x2294115801f01b1 0x134a00fc4fb017a) (w 0x5ec20b40bd8956 0x18f206cc4fb0312 0x1f3407780f7003e 0x2234400401f89f6)) (q (w 0x14a444a867b0fa2 0x1142ec8263025e 0x11b431e805f0086 0x19c400f811100b2) (w 0xf5c05d87cd0cda 0x19a433b81470cce 0x1b1200fc4fb09f2 0x140c28a488d87ae)))) (q (q (q (w 0x141428e80e88a2b 0x141627d898e81d3 0x175228ec4f90fa5 0x240a3e9c127025e) (w 0x9bc4ad489589f2 0x9e43c048a58c4a 0x4c2a2427984f6 0x1fa213dc011001a)) (q (w 0x11323f4c2a507e2 0x7c33949038376 0x263e0d68952803f 0x24c0fe49b7830a) (w 0x26e61a884f083fb 0x9ea4a2c0131289 0x1bb44a2427b8e1a 0x26ee1c386ae928b))) (q (q (w 0x2a24dec23911c1 0x26ec2ff40a98126 0x26fe1bf860e9377 0x13924e0c0ef04c5) (w 0x270e37386e5115a 0x68a4e2c0ef115d 0x12d43ab41a388c6 0xdd40158826938f)) (q (w 0x12d442d49c98456 0x34471485b829a 0xab42ee48e38022 0x272e35786a90d5a) (w 0x2152192c3250d41 0x1b821b4c02906d2 0x3b43c5447388e6 0x17fc1bf869e90ab)))))))) (q (q (q (q (q (q (q (w 0x17d41bf8626939b 0xf1c0b68934939f 0x173e06385ce93a3 0xeea4e5c9cb0bfd) (w 0x1ac435786210932 0x194211bc2370bfe 0x30405787030aba 0xd60c580348777)) (q (w 0x25220c5c0cb1181 0x9dc13c48c18176 0x90614b824084f3 0x24822bfc35b0afd) (w 0x82c053492187ae 0x187e035861e814f 0x10e20d1c4d90345 0xa5c41944399026))) (q (q (w 0x214e26d88529067 0xba204ec0cb0139 0x54446442e98416 0x64609a81909193) (w 0x7c22d2c0f50b49 0x6bc4ac41f187f6 0x252625b89c887f7 0x23a0bec7cb02f9)) (q (w 0x12d43a8408f89b6 0x48625a81208ea3 0x632163c2c71065 0x31c420418d852a) (w 0x210625a89d09067 0x254a4acc13f04c9 0x23f43ae49c98362 0x38c1ec87a112ba)))) (q (q (q (w 0x10842bd48fd81ee 0x274e25a88b893a3 0x2756310880f0d41 0x209a4ebc3410d41) (w 0x1e7a3ddc8250f76 0x10425b883508da 0x1e7e06581150232 0x10fe2b387e7087d)) (q (w 0x1f603e88bd00fd 0x97a03fc3f10a5d 0x1fda41ac4f70432 0xd4c34f47f7818e) (w 0x1a841dc862086a7 0x8141748224917b 0x26a64d486b485d3 0x44009813b1155))) (q (q (w 0xe1430849d9801a 0x60c33849db8dc2 0x1e8e0ae87a28307 0x10ea4eec1f9027d) (w 0x1a8a4efc4b502d2 0x1ab435485dd13a2 0x1a7c1be86a293a3 0x1e003853293c3)) (q (w 0x14ce35787350d45 0x21940b3806b0afd 0x62c03981f90456 0x1aba0c5c4b70196) (w 0x7e43bc473593c2 0x1e7e039879e8ef3 0x195c4f0c19312a5 0x7e410a848f0392))))) (q (q (q (q (w 0x278e0ae848e8caf 0xada4f2c2350bf1 0xade2fd83d9046a 0x45a4f3c0f511ad) (w 0x185a4f4c06b01ee 0x27ae11a82810fb2 0x89247ec0ef11f9 0x16960fc80c10b4a)) (q (w 0x17e24f6c12f0b51 0x45c07b89ef825a 0x17fa4f8c9e713da 0x31421249f3825a) (w 0x1e6431e40c583f2 0x1512406c0bb101a 0x4624fac5a50f4e 0xcca4f6c0bb13da))) (q (q (w 0x27b24fbc3d9096e 0x2fc21549f98f32 0xeb432f87968857 0x17740eb89d08cbf) (w 0x7e442185208f2f 0x60e05781829087 0x60c08d80f511f9 0x19b4034857f0cde)) (q (w 0x169c2dc831f0ab2 0x4b411a82b70986 0x203433c84210bf6 0x1a43cf833280d3) (w 0x9d41aa406987b2 0x15720c1c4db04c6 0x16a448642b7875e 0x17e44f28541055a)))) (q (q (q (w 0x15ea156c9e913ce 0x150400a842103ae 0x2ec2d287a710e6 0x1d72156c2ad028e) (w 0x51c05d85a50f4e 0x62c1ec837d07ce 0xab44fc89f08aff 0xc92034c0690afe)) (q (w 0x4f441987ad01d6 0xe7c0ac81cf0096 0x1a74490882d0542 0x169c0338317063e) (w 0x17fc11a89cb0a66 0x12e354842107b2 0x12c05d88730f2d 0x12e034866907b2))) (q (q (w 0x21cc2ee81d70f0d 0x1cd40a380bb091a 0xab61ec83771376 0x25dc4f680eb0c41) (w 0xab402589f3024e 0x1512025c0690cd2 0x1512034c0c113d2 0x19f403487a70fba)) (q (w 0xd52025c04b0d5a 0x4f2034c183032e 0x60e131826103f2 0x151a05bc0bf016d) (w 0x3dc05fc0f501de 0x3dc07a8544855b 0xe7e4bb85f886ab 0xdf434f84b706e1)))))) (q (q (q (q (q (w 0x2dc2fc437186ee 0x2ec2fa40b7812a 0x4b4093811901da 0x10ae21585f8891b) (w 0x14ce0ce81f904c9 0xc40a480d10491 0xd6c25b842b078e 0xe7e096839e8b4f)) (q (w 0x1e1e26d82770305 0x26c41580750f75 0x1c0c25b85a70232 0x27b44f747978d3e) (w 0x1f763d884548f77 0x1e54406c04b0cfd 0x1640338210905b 0x1eb408d83e70da6))) (q (q (w 0x169406086e5028e 0x20b42a583d90316 0x846406804b0e2e 0x1eb2406c06b0e79) (w 0x844357482d8182 0x1abc07b82118096 0x3d42a548738096 0x1abc108804b10e6)) (q (w 0x3dc2a542118096 0x26442a5487381ea 0x4bc31b85f11056 0x12e0258211024e) (w 0x19bc1ee87891349 0x8463c583d90666 0x84433883af0c39 0xb5c49142118f2a)))) (q (q (q (w 0x19bc33685d9054a 0xf6433c83330cf6 0x41e1ac81068c6f 0x1212490c8550421) (w 0xa6c20084030676 0x1cdc0ed8011052e 0x66c035894b01e6 0x8444c889210c6e)) (q (w 0x1d5a19dc3d90096 0x2004132811b0446 0x1fd419d84dd0342 0x3cc0ed89448677) (w 0x66c035894b0e6e 0x12c108833b0ce2 0x1b410e882481e7 0x12dc007873d0196))) (q (q (w 0x18448b406d81e6 0x8462e582e881e7 0x19bc29483410edd 0x9fc231883f05a2) (w 0x14a422c868085d3 0x1e1c4bb85fb046a 0x6bc0d2821105d2 0x27dc0c1826504ce)) (q (w 0x304062884309ee 0x1fd4025863d03f2 0x8461a0899a834b 0x4520d2c06d0349) (w 0xc844b342e98776 0x25c44568819094e 0x171c02c806713d6 0x15d408d87ad0f5e))))) (q (q (q (q (w 0xcee1ee83bb0ae6 0xcec1d688d70ee5 0x257219dc57f12ee 0x1e1c1ec82e911ae) (w 0x15fc0d2806d0676 0xba60d2818b034a 0x1374299819d12b1 0x1b40d282e90677)) (q (w 0x19c11f85e4834b 0x1b1408d82a500b2 0x15fc41680c10dae 0x194437786710316) (w 0x19a2036c1a500da 0x32c49241a58f2a 0x209a174c4b7001e 0x1b40d2421d843a))) (q (q (w 0xc44240844e834b 0x1be0cf82dd00de 0x19a216ec1df13c5 0x6bc464431180da) (w 0x68e26c81a31006 0xeb432f828112e1 0x1fca140c6b10932 0x30408d869d00b2)) (q (w 0x1a7c1be8643105a 0xeee03681a50622 0x46c34e80590a15 0x112c168882d0182) (w 0x1aa432184d908c6 0xeec1be87f50502 0x1a7c0d283110096 0xc240e643bb80da)))) (q (q (q (w 0xb84184c1df02ba 0x9143bd832d0026 0xcb626c84630896 0xeec2d3882d0139) (w 0x7220d2c1a50622 0x1a820efc1df02ba 0x60a036c06d034a 0x4fc429418391f6)) (q (w 0xc46104891a834b 0x37e16082c501bd 0x1d72162c0f700d9 0x38c07a8651059e) (w 0xb3c07a85a6859f 0x1a82162c06d058a 0x872140c2c50502 0x1d4c34f42cf8196))) (q (q (w 0xb1426f828106fa 0x2dc04d83708777 0xdf41c3869f0856 0x1bc16740b78502) (w 0xdf4174869e80df 0x1a7c03782c50502 0x3c3fe828106fa 0x12c1dd87f500da)) (q (w 0xb1403680b7058a 0x3dc2d388fc80df 0x2de03680f500da 0x3dc140c5a70eb9) (w 0x3d405b837d00da 0x1cbc48a40b780da 0x17240ac8573062a 0x3cc0e783f107ba))))))) (q (q (q (q (q (q (w 0x19a435486ab064a 0x11c020804907b2 0x2dc025806d01f2 0x3ce05b806d0eea) (w 0x1a7c06588a10501 0x2dc03680f306fa 0x3e64ea869e81e7 0x3c1ad87970849)) (q (w 0x3ac07c80950132 0x25404d837101c6 0x26e05b806d01e6 0x6fc4a289990449) (w 0xc243b68439074a 0xbc41ee857d0ae6 0x254196837d0752 0x12dc09e869f0132))) (q (q (w 0x112c39d88b905a2 0x118c40181a30ff6 0x1b4071809b09b2 0x2dc025806f0fea) (w 0x12402085008097 0x4bc09685d280db 0xe7c05d87e300df 0x26e02588d7022a)) (q (w 0x2de07b8127017d 0x19a205fc0410919 0x2de04d804b016e 0x3ac08c80670fa5) (w 0x26c05f87bb012a 0x2782025c0b70096 0x2560e681cf0302 0x99204dc00b1095)))) (q (q (q (w 0x2ec12440b78336 0x4ec09f83c7045a 0x992018c1490062 0x48c2e940bf8446) (w 0x47c09485d481e7 0x3ce07985f481f3 0x15a0d1c1d708f9 0x15e0418087036a)) (q (w 0x2042043c26d0345 0x83405541a381ee 0x2ae00e80db01c2 0x188206dc0f901e5) (w 0x18a2079c5ff023e 0xf2a0dfc607023e 0x179a106c293052a 0x1be03786090252))) (q (q (w 0x1bca140c43505f1 0x2182162c6c5063e 0xcdc1f642cf85ae 0xbe6231878e85d3) (w 0x192043c323010d 0x26442fc406582d6 0xb5c2b883a082d7 0xc5640c86d28613)) (q (w 0x268446a81050451 0x2604115410589f2 0x73a082c10502ba 0x7e410f813f0042) (w 0xcde010850c865b 0x9921b8c7ef0f21 0x13e4086896b0cae 0x59c0ae81cb09f6))))) (q (q (q (q (w 0xf4447741cb8392 0xae0158820870f 0xe7e16b89670dc1 0xe9637784550dad) (w 0x26a1ddc2d10741 0x136c4c3409b8042 0x20602f8080878f 0xf2e11c841909a5)) (q (w 0x1940e488151155 0x1eac455406583b2 0x1efc19b832d008a 0x89c47881ad036e) (w 0xf660b4883d0242 0x60444387a302ad 0x20f4116883111aa 0x6dc43143ed82d2))) (q (q (w 0x13744824419913a 0x81c0fe442581ee 0x1e9c111842483fb 0x2192103c3f3019e) (w 0x51c05d87cd0f4e 0xfce1e887568447 0x8a40b381f90275 0x864132413b8456)) (q (w 0x1f5c0e3421989ee 0x10e626e89008857 0x66c35287370021 0x156c2b383a088b3) (w 0x2fe27b80be88fb 0xbf2240c78906c9 0xbf624a84910402 0x123622a8783117d)))) (q (q (q (w 0xfb224cc16912f1 0xfb625a883d028e 0x27a253c7eb0235 0x1a1a04fc345015a) (w 0xb5c06640ad82ce 0x6ac1008190868b 0xf543cf803289bf 0x13ec0b688828a03)) (q (w 0x15c62b088d28a1b 0x13c22bac341074d 0xbc4170457f8416 0x44006889085c3) (w 0x165c2b682fa85e3 0x102c3dc88568b4f 0x26741148159015e 0x44c2de4205840a))) (q (q (w 0x4041f541138a16 0x142e1a0836687d7 0x2392174c2e911c9 0x23a422a45c98ed6) (w 0x12b415544558886 0x22cc0ab42ab8bd6 0xe8a2e9c4ad110a 0x1a223ac44308ea)) (q (w 0x101419345d581ee 0x4962318124864f 0x15f231bc00b1145 0x26f2177c44b05de) (w 0xf44174444b8962 0x222c15f841485d3 0x79402482e0857f 0x12627c89970e92)))))) (q (q (q (q (q (w 0x10ec2828565082d 0x9d449c443b89f6 0xe7e1cf83028caf 0xefa32fc157057d) (w 0x1e643ae43bf87a2 0xefc00f874b1322 0x68c3ae43bf8dba 0x1b641e888590e96)) (q (w 0x1a7c08f81270c0a 0x1a7c4c1866e8347 0x116239bc1a30c4e 0x2e43ae869504de) (w 0x19c27c811110d2 0x18141df80ef016a 0x189c39b86d9025a 0x2d636e869f0346))) (q (q (w 0x2d42f1875f0cdd 0x2e6216848a816b 0x7a0d1c20b1111 0xc7c1f043bf87a2) (w 0x1cde03381cc8dbb 0x13cc3fc872b0ba5 0x1d3c0a6846309ba 0x174e0ab87f5085a)) (q (w 0x1cae43388eb1369 0x9be139826f1281 0x152239dc0330d05 0xf821bcc37906f6) (w 0xf6a1bdc37f111e 0x1e1225fc4bf0f62 0xd540c14549896a 0x9ea3a4c16709b6)))) (q (q (q (w 0x5743a4827104ea 0x8a427d89f48e93 0x1c3446a827b0416 0xd523a7c16702ba) (w 0xd041a2475382ce 0x1b4437982a50772 0x46c3d686e300b2 0x241c38d818b0396)) (q (w 0x9cc31a87530fea 0x5440d981bb035e 0x1c8c0b487150e9e 0x8544fa41cb8e92) (w 0x60c27c819304ba 0x46a1a2c1cb02ce 0x235412e8749838a 0x13e40ae870d068a))) (q (q (w 0xd540e581670306 0x13ec3d341cb82ce 0x9ea1a2c1cb0456 0x82c0e489810366) (w 0x66c3a9c1cb0e9f 0x211a1a2c61f068a 0x6bc25881c70a42 0x72c13d82490366)) (q (w 0x44a0d7c20b068a 0x1b44379811385ae 0x94412587ad07f6 0xfb41c287150ea6) (w 0x1e8c11e871b0e42 0x62c37181af0302 0xd1438681470c26 0x3260648544835f))))) (q (q (q (q (w 0x6bc11281f90496 0x8b20d7c3450396 0x3221f6c225106a 0xd140e583ed03f2) (w 0x1c404a40c9835e 0x1484116854503e6 0x72c38684fb0456 0x1d1c2a2461f868a)) (q (w 0x187c1a281f904aa 0x11840538722868b 0x1c431a86f3012a 0x1c841aa80ef070a) (w 0x13dc258861304c2 0x894116822f028e 0x1b8c064819d068a 0x6bc0e5870d0316))) (q (q (w 0x32649687be814f 0x31c2a28355016d 0x151205bc0a70182 0x29c06080c71296) (w 0x7b20d7c27b0302 0x66c24781cf00c2 0x72e06080a680c3 0x5240cd804104b9)) (q (w 0x29c10b80210396 0x53403040218416 0x10441981ce8083 0x29c10d81af0042) (w 0x1d3c084825c8043 0x85c10d870d012a 0x840c98151014e 0x73c035832c8043)))) (q (q (q (w 0x10605380b7043e 0x73c10f835504b9 0x151403580a7066e 0x29c19b8021121e) (w 0x2de010896a80c3 0x6cc0f6881110f1 0x12c37f80b70386 0x94c113816902ba)) (q (w 0x13dc19b8061049e 0x84053804109f2 0x66c41940418e42 0x23da020c0a70082) (w 0x2594053406191da 0x2de02084b10042 0x1a40be82130255 0x1c3410f815d04ba))) (w 0x1042588021014e 0x1ac3df800906aa 0x1ac0e780b70336 0x10c0b70336))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,19949194714727321077628934),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(15,123160269013145),(16,1080966727188471920),(19,609135415000036175628993880199),(21,1107994922089635975),(22,891813343278465159),(23,3122240455364105195389349438561857214248787978),(24,9150693046683383709830),(25,1532086),(26,128103306305670),(27,900821640501395593),(36,76473229064755917941514413),(37,74961887318280646809296993),(42,138553498763357),(43,62871669594184056575180936),(45,15101239470),(48,76171514222283409394688180),(50,609136322690624141375013437585),(52,76472970648196653763477643),(54,69521425946094034700296326),(55,123155504037921),(57,1761465),(62,673512227711312025688995889160),(63,32342566113846465032241174),(64,792713258406600840),(67,37783101309053563033591825),(71,626472622134709627167821955249),(74,68915671633582329186009230),(77,1108007568553402503),(78,8486470661088258113670),(79,4340960596166344098156036932944019),(84,954862089062776981),(85,534854175795797138316220031111),(86,6899906538517656944782),(90,14362001441),(92,1085494517749383337),(94,5111783788616692920817081547940019),(95,9113533846159560491159),(97,123709957021777),(98,69521167570066619963170950),(100,74357461319975880902393991),(102,27808651527896491276943374),(103,8670987641421523443850),(108,1040455773703315625),(109,85772108693537),(110,118757524684948),(111,7416487435122425118868),(116,19948530528354027813552134),(120,8523413698176957669511),(121,102265051611169),(124,85771570913305),(128,1026944424327389329),(130,4990037330560739407750472299528342),(131,74054823978158554413744268),(137,549690716109011543218411200591),(144,1040432681274704047),(146,626473226634517448221164896444),(152,80273610948643),(155,168228769128466),(157,74355837817346210112127114),(158,94018043199622),(159,98416089710726),(160,124804368777350),(161,14499591230488700059682),(162,1085492869623087313),(163,1515673),(171,1917155),(173,161630893957126),(175,1108012517295833294),(181,67101175950878481436426264),(183,1035923583082487942),(193,75564800543959785588080774),(195,4280113056093288677446),(197,118210050842799),(198,1008923428546789520),(200,3689583026114675408906),(209,1121531562716274869),(210,626468388938715869480406302854),(211,9335137971074227364009),(220,66498447057536491931697290),(223,85772108251169),(239,1085468127255675049),(241,8892357563211104788625),(242,9335110969817562456218),(244,131953275027600),(245,130303873360038),(248,277331515939597768003812868140),(250,74357350450360254094180499),(251,26599578134329822517215302),(253,103916064104594),(254,12483715221),(258,334869255794020374519474497595511898046551),(259,74659840330830374552133807),(262,138553499295945),(264,13651072556336153288754),(268,9113533847259944665242),(270,609136020754357692334605484166),(273,9076797986198995198105),(283,76171477058537500743311416),(287,29319698108434585984573454),(288,9298244509318174744777),(290,1139543212648267957),(291,3449203),(311,68915745429563624255717533),(316,139100905865373),(320,1121528812863414441),(328,14499591248083033849922),(341,5050916746720406431396947072696336),(342,102814740168732),(343,9187564045973885362352),(344,14429937839),(347,29319808829440770737152022),(348,1049465171377447046),(351,74357498236005668575912142),(353,703177750965524787600633831443),(354,1080977166776877137),(355,1135044011805515977),(359,109412398870107956041179215),(366,1085468127255666827),(368,121509860958346),(369,100616992120970),(371,1504253408134668358),(372,1139536065151565969),(374,126941195970631135958482956),(375,9224435015574619824334),(376,8412526041763293757582),(377,1126029114627170474),(378,1121528814205984944),(380,1139543212648112304),(381,12765628834750780792858),(382,916105855832602926963176521746),(388,32342160285473544417697806),(391,999912929011908759),(392,1139548159443640499),(393,9187528014429429596364),(394,1135043459364593742),(402,123157785837661),(403,9335174032310597722319),(404,13893157003),(405,9335151509361906786461),(408,35062649239506227334602790),(409,1117015867252916313),(410,9298280544712330510548),(412,4280086028447740739658),(413,71031291808897980798419078),(414,594279229125681134249270952080),(419,9335169516612718272666),(421,127243722573444371188432916),(422,14564352146),(423,9335178535359059812509),(424,616568497505045712391198146712),(425,1117010367815549017),(427,9298262516566905512115),(436,119310837670039),(437,1117015867454570648),(439,9224435015574619922637),(440,8228090126223656927371),(444,123314123386405015691821122),(445,29319808824933322819051542),(448,37783396384898398294351898),(451,137455665422519),(452,98967724851368),(454,76473265796096880548749403),(456,135801364217945),(461,100067639132328),(463,827014676889547573699134742542),(466,100953792403915246131601422),(477,1558357077675171922),(479,14966702233),(481,74959009283906837427200087),(483,9334894774494990540970),(484,1139548160517677269),(485,9187586552975228051622),(486,1139536614840328348),(487,137455464095951),(489,1139543212648366256),(492,4990044755481593006682005224939693),(497,1080977169931051089),(499,1117015867252736089),(501,8412728729588270268561),(502,56826413428427738337034390),(505,135255702642875),(506,130307833077937),(508,2454431560583041301546289728946210),(509,564568062502270437392521543818),(521,15235342503),(524,1121528813870252205),(529,127006076756103),(530,129205167079563),(531,13282196226605859799080),(533,623978908149531051570102501518),(535,1108007566406107283),(537,134705812611288),(539,1080992019110232232),(540,1058448728716075162),(541,5030631862748276263157399928823974),(543,126035128903319905672847442),(546,9076635854963142418601),(549,1139547609419407541),(554,2190765187496243285937433220562958),(556,619038935314301199030422716555),(560,4612231004015984836637),(564,76473708734157127096631496),(566,1107986675684991111),(568,12322906976431257542726),(569,8634085150470546735193),(570,267427390867293050354706759706),(573,34156139369260888915304480),(574,1544785255830536266),(576,1589819052812451862),(582,31133197558862717720846350),(583,96768768655499),(588,1040455772025577647),(595,74357129102937770012360846),(596,136355885252788),(597,9298262511619103187123),(599,1126021965251305626),(601,9224214310052061986962),(604,1040428282691272873),(607,2170472872558667260139255592779855),(610,9261116806499120087206),(613,9187582054326020571321),(623,35365102064323975211974666),(625,16617195862012337906097615151594356742),(639,14351864145614343323654),(640,1761467),(641,14499438098204019736582),(642,69823805015486530030190735),(643,14315123789751604543522),(644,7261357683376656222094747609677830),(645,1540281106178818070),(646,8523413698177427456135),(647,3481969),(648,3547457),(649,37782916774058281973399612),(650,9998432544218889142278),(651,3350799),(652,3547409),(653,3547417),(654,8670987650768647307402),(655,3547421),(656,9076640358011872919699),(657,3219763),(658,1139536065151606984),(660,6973711528656550731867),(661,3350823),(662,14942313105852063088706),(663,3615971714397513334806),(664,80273610948675),(665,75566534537902714285932691),(666,80273610948709),(671,3449209),(672,1035908187906162790),(673,15101264080),(675,702641815480746012),(676,1040432131183337622),(677,1116972981198831736),(678,3023183),(681,3481935),(682,3514703),(683,1053922586415644778),(684,3383639),(686,29319845736440270485192726),(688,3514711),(690,128104850071694),(691,3416411),(694,3514715),(696,1932094273827299398),(698,1558295504688332826),(701,34155991763778151360233489),(702,9224435015574619799756),(703,9335178535359059796149),(705,2941263),(706,3481959),(711,3383659),(712,3416427),(714,32342381650910976496189482),(717,1126003273486385299),(718,76473782548158868056817868),(720,37783101309053011734274065),(721,3088753),(722,842274297670394003),(723,13392818133256905547802),(724,96217066496016),(725,227064385798226),(726,6899915549014574153870),(727,9224214310052397531275),(731,1026919683100868776),(733,9334903784443359903912),(734,31133197558862717653696538),(735,137454457438391),(736,1126003273486450845),(737,32644945196747556865630287),(739,3416445),(740,9335137994166656286936),(741,1126002723596443802),(743,122058072793223),(744,3383667),(745,76473450448214345532268713),(746,9335079424828693086347),(747,124806851911818),(761,1130521717258764434),(764,684627416971264024),(781,67103500510853794400239756),(795,1107987775196807303),(796,279805582297415733729370046486),(798,95667310641286),(799,12618608822715979259926),(801,102264380407942),(802,1657386792259280913),(804,927821796849270862),(806,963869287847886934),(808,80273610948698),(809,1008886590141939808),(810,74357129229034160458449031),(811,9335178522163913646253),(813,16779108567),(815,74357572027488311820558542),(816,9224218816401273946282),(817,74357498204473872100819033),(818,1135006073687965820),(835,842264949606695046),(838,102815545647238),(840,264950301604603215549651271706),(841,9187586560124805365912),(842,75564800543955386132258950),(850,9224214306203972616334),(867,8265069165717538734161),(878,12987016787981637378080),(896,1139547610493149365),(897,100615448510550),(899,1035926881885814886),(915,95667176218673),(916,196819561537603),(917,76171514222288360351137972),(918,122058072768647),(919,3383655),(920,129207650050144),(921,1085494518957400233),(922,1117015867253014617),(923,96768768655505),(924,36574286124865180886564896),(925,182),(926,118209782169742),(927,1107986125593845910),(928,138003810582744),(929,1058449279075721355),(930,1058448728514674830),(932,8191142592681283371158),(933,122056059527303),(934,15100723342),(936,1044962122311065775),(938,2819502548305685706285523610517510),(939,135255702618299),(940,9335169526511208620205),(941,122059683651738),(942,963850593868234838),(944,9298280544712934490313),(945,1134987380043858044),(946,4990022463190677709616557740605526),(947,309519165923766794971811274812),(948,3514721),(950,3383643),(951,29319845736440270149992480),(952,32342603061380007271784527),(953,1134987379708313724),(955,1040432131049119914),(956,968376736571383955),(957,139105000005852),(958,3449175),(959,1053937976423866443),(960,102266662387880),(963,76471457997153916479946886),(964,2892119),(965,122059683479691),(966,122056125636623),(967,132506990485680),(969,139104731513019),(970,122057535996043),(972,122058341294227),(973,8264983612170240573536),(974,9597706318),(975,14899929271),(976,102814740168794),(978,999895334879674507),(979,999901933358727307),(980,1589820702147141702),(983,3383631),(985,9076622340865188348039),(986,2842967),(987,3394610785512998879258),(988,2941271),(990,1044962120432017583),(991,1040432130981970062),(992,126450683011155),(993,842269348726947979),(994,138550143320125),(995,13208413754460270542886),(996,116560246309013),(997,136905708314808),(999,132505715417264),(1000,1126029113016426669),(1001,85771571437601),(1002,132506721845357),(1003,1135011021960126620),(1004,1711436585998450748),(1005,927837187260162065),(1006,13023865234634687766542),(1007,299615645461891783585207615510),(1008,1112491924714332314),(1009,122056126636171),(1010,1693419986251063352),(1011,3416435),(1012,32342566095828767451004966),(1014,114912791191690),(1016,6862977020473640075402),(1017,70730646913602293858951182),(1018,1884387),(1019,13893034119),(1020,9335169523759611076788),(1023,16577118350),(1024,1126029114626662539),(1025,1139543212648317098),(1026,9150688566178601468084),(1027,1139548157295632477),(1028,3481963),(1029,103915594293390),(1030,968374536943911051),(1031,29319808829440770737152026),(1032,123705394077835),(1033,16175112368),(1034,124806315221163),(1035,9298194954321929101383),(1037,13892731023),(1038,96218408665137),(1039,131953073455153),(1041,3023191),(1044,3449191),(1045,122058072891539),(1047,1121521666642092236),(1049,100616790794378),(1051,32342566113846465032478746),(1052,13872514559909296537625),(1053,129204361674891),(1054,1040432681274695830),(1056,1040432681274458250),(1057,609136019462941474394674978950),(1058,74357424232830200660017286),(1060,6494042135150420148363),(1062,123709957054545),(1063,1121531563521540201),(1064,123706803404945),(1066,122059683504267),(1067,1540281106246066198),(1068,123707608735891),(1069,1040433780853498025),(1070,14020642484392748089404),(1071,2028466290842674116885172300431366),(1073,1121528813870252208),(1074,9076626847213594755210),(1077,29319845736440270149648410),(1078,1139543212648243401),(1079,29319698112943136233275424),(1080,29319808829433623911571482),(1081,1116995522328051832),(1082,9076640358562769789066),(1083,29319808793404826892607514),(1084,824254949210833034),(1085,13208413754460539248710),(1086,9076622340315030012054),(1087,12618036865563303231567),(1088,6752188454795442470928),(1093,74357498236005668575887560),(1094,14966014030),(1097,7302553858654636807934968194465862),(1098,76473708738657975461699763),(1099,14429831319),(1100,9076635854412245549202),(1101,828762948696924295),(1102,1121528814205984976),(1103,1612416770911297634),(1106,62266653421680964301078556),(1107,1121531563521540185),(1108,74357498236005668777279694),(1109,74357461319992925412966534),(1111,8228090130622240235674),(1112,1121523315305275561),(1114,16845586582),(1115,609123023399700152688789504134),(1116,139104731619550),(1117,13355924648408021327914),(1118,102265051390045),(1119,12618036867212637823055),(1120,100615448510488),(1121,1058442681200779430),(1122,9335178535360200933549),(1123,1666395640378908759),(1124,9335178537559492362413),(1125,1121531559494459497),(1126,124806650757288),(1127,135252212596889),(1128,3039575),(1129,1540281106246066246),(1130,8412557571359201657000),(1131,122058072866963),(1132,27808651550416138681237526),(1133,3394610784962370650134),(1134,1116988371072901145),(1135,9335174022963675250896),(1136,9335174032858675609781),(1137,1026919682631073959),(1139,264950301641537240492568870991),(1140,2974031),(1143,137455665397943),(1144,9076635854963142459558),(1145,122058072858766),(1146,963865984279191577),(1148,1058449279075877039),(1151,136351656902713),(1153,9224430507024706805930),(1155,1062978719843836074),(1156,9224223320000834125978),(1157,1126002723327918234),(1158,788210208669253766),(1160,9076838535089524097190),(1161,29319808829438021958082586),(1164,1085463729074946190),(1166,1085463728604979342),(1167,123707608768654),(1171,1062978720112394410),(1172,886440332837500351230058971174),(1173,32342566145363964701524006),(1175,69823878640316744065187990),(1176,1040449723772100783),(1177,1121521114201645228),(1178,1107986675685179530),(1179,9187586566722344992934),(1181,13577312602188029493265),(1182,122058341326998),(1183,9224457533572756381866),(1184,8412526042313250930856),(1185,1139513522210095258),(1187,122057535987847),(1188,569519521387309359251695526038),(1190,810742502202212376),(1191,1053944573493633099),(1192,9224218816400804126867),(1193,1026919682631098536),(1194,842269349062525062),(1195,1126003273486385291),(1197,927840490828922958),(1199,9335178537559156818100),(1200,1126029664987168938),(1201,9335178530411660140717),(1204,103915594293383),(1205,9076640358562769797295),(1206,56826413428421140193394835),(1207,132502896590993),(1209,1067480117562171565),(1210,15100756110),(1211,122058072866969),(1212,1040455772025577638),(1213,1139543212648169648),(1214,74659840357851972047814794),(1215,129204361453607),(1216,101716571013289),(1218,614092617278932527195276755086),(1220,75264303263144142135746731),(1221,122057535996049),(1222,1139539913509036205),(1223,1026919682966642856),(1225,6899870507521614725254),(1226,8892294512816187367510),(1227,1126029113016328365),(1228,1139548160517415093),(1230,1107989424464371878),(1231,9187505493132355272908),(1233,76171550850030591093735578),(1234,12618608887593003843671),(1235,1067475719784079514),(1236,188030850195478),(1237,1121528813870096557),(1238,4612231004015984615449),(1239,824254950418817166),(1240,8228072111824878878862),(1241,14966702166),(1242,9187586566722344911032),(1243,1049464069583937707),(1244,42041906585667374903234593635350020248),(1247,8486186877131357364311),(1248,1126003273486385309),(1249,114857251139413282717876284),(1250,1004405533523222685),(1251,1058472920924774583),(1252,1067478468093370536),(1254,963872585040011353),(1255,7895909108658951888924),(1257,1139539913844965559),(1259,12482961491),(1260,4990044759713571380216788923285672),(1261,8634040080387332194393),(1262,842273747645841542),(1263,74962256293718160435437736),(1273,102264782725153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872407,get4 s1872407 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872407 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106469834108f9 0x1ba2053c4ad1369 0x16a40e740b78682 0x13ec11381f90336) (w 0x8ac0fc888102ba 0x4ae27d815d044e 0x540a4c0c10a41 0x260404a819b00e2)) (q (w 0x5342f484fb0256 0x110435e401582ba 0x2702095c289051a 0xe4c234417d84ee) (w 0x9dc2e041af871e 0x7b60d089568397 0x2f2030c4b100c1 0x18421b82950596))) (q (q (w 0x16da05ec1f30962 0x7cc0ef81c903b6 0xd5c19e84aa83bf 0xdc41ec838b09a6) (w 0x77c0f985b7017a 0x66c10b84b10f96 0xa9428540bd843e 0xf0426d8656849f)) (q (w 0x9ee0cc845084a7 0x1212165c0c713b9 0x66c0ef4327864e 0xcde26e893e865b) (w 0x41e1ab81070955 0x19c216fc32f05bd 0x19cc07c866f0aba 0x15427c87e30bf6)))) (q (q (q (w 0x87c19680af04c6 0x3e606580f70176 0xca4040818d0911 0x19e403f86708103) (w 0xddc197c66f0cf6 0x87c19680af03de 0xb2c0cb83370196 0x1f2c03084350b6e)) (q (w 0x85c0f9872b0fea 0x6f4244433d8962 0x23d433941bd836a 0x3e607c83458bf6) (w 0x87c19680bb0fae 0x16dc16581970196 0x7cc3e58061086a 0x3e21aac4b1042e))) (q (q (w 0x87c19680bb098a 0x1f2c21a85b7032e 0x7cc10b80610962 0x20207cc2cb0196) (w 0xd5407c82630376 0x3dc194818d037a 0x2415c80bb006a 0x16dc16581970196)) (q (w 0x1cac3e58061086a 0xcf426984ab03e6 0x41a040c4b1042e 0x132029c27300a6) (w 0x17c028808505be 0x2ec01a80f703c6 0x7cc2db81970012 0xd402d8080806b))))) (q (q (q (q (w 0x134c255829900a6 0x16dc0cb8337067a 0x18439584350fea 0x12c43e5832d03e6) (w 0xb2c07b821f042e 0x1fd4401832e806b 0x13ac19383690836 0x32c05784b104c6)) (q (w 0xcba026c37709b6 0x92c0d085d30e66 0xa042688377009a 0x3dc01a85d5086a) (w 0x12c43e5832d0196 0x87c10b80af03de 0xf5c3c540358596 0xcba026c2cb01ee))) (q (q (w 0x1164028c8ab068a 0x2bc25884f9021e 0x3dc05d80cb0012 0x12c4028405382ae) (w 0x32c00480af02ae 0x87c165804d0176 0x7bc029879503de 0xb2c07b821f03e6)) (q (w 0xe6426a4051809a 0xa5c202829d0802 0x32c10b84b100a2 0x208c32240518176) (w 0x1bbc36685eb10ae 0x10241f885ec80a7 0x157c28785850c8a 0x1b3a040c63f054a)))) (q (q (q (w 0x14c04086c500fe 0xf443c9806080a7 0x175405e40618962 0x87c0cd81c7030a) (w 0x1f2c16580f71022 0x10ca03fc2170962 0x85c0288061098e 0xddc029408183e6)) (q (w 0x18420f808109a6 0xb2c07b881103e6 0x2bc10b804d00a2 0x19f2029c4b103de) (w 0x22ac01a80530042 0x13425881570012 0x14e10f82cb0196 0xc0c02c807f0cdd))) (q (q (w 0x1914191859f0f5e 0x1b0c36b85e305ae 0x107c02986e10dc6 0x134028881100c2) (w 0x32c01a821703e6 0x124a026c2cb01ee 0x143c3f3847f1196 0xa941b3855f0ab6)) (q (w 0x19cc1e889c70cf2 0x1764191812906f6 0x1461a084b10e4e 0xd1409685290ab9) (w 0x14e2fd866f0ce6 0xf3c40880510cd9 0x19bc2fd867100a6 0x13740f680f70962)))))) (q (q (q (q (q (w 0x7bc026883b0cfa 0xd410f8217015e 0xd616580bb0196 0x136455836d12f1) (w 0x1461f186c70dfd 0xf72029c19d120d 0xc8c18240618902 0x3bc407861c80ff)) (q (w 0x462040c66901c6 0x3dc07a82e31036 0x216334866707ae 0x7bc01a88dd0a5d) (w 0xf5c1878666817b 0x19b404283d7022a 0x3e60568744810b 0x1d6c02387bf00d9))) (q (q (w 0xf5c06380cb10f2 0xf5c03a811900ea 0x11d2036c73b010a 0x13c44cc83a908ae) (w 0x1b4c1c284610daa 0x12c4301820f07e2 0x8bc0a380950d9a 0x226c2a4822d0682)) (q (w 0x63c12d825504a2 0x24343128167039e 0x38c07a80ef0d8a 0x1b3c0c586c30d96) (w 0x21439d869d01f2 0x16b44ad410780da 0x13ec4d886a50276 0x214083811b09f2)))) (q (q (q (w 0x41e036869d0e76 0x1f9c14281d505f9 0x102c2c485810a22 0xd043688487083e) (w 0x4740d481bb0b42 0x18944ad86d50d8a 0x9bc10584db07e2 0x71412e826504ce)) (q (w 0x1b240ac815d0386 0x62c36186470d96 0x8bc03385e10e76 0x1a7404284390d9e) (w 0x43e03681470c06 0x8b408ec4fb11ad 0x16942a486cd021e 0x3d40fc8089010a))) (q (q (w 0x192439d806d0d3a 0x214036810700e2 0x13ec1b88104820f 0x1e743d3819b0d0e) (w 0x1cec04281070012 0x41e036869d0d96 0x19243ce87c30d39 0x1cec08380c70182)) (q (w 0x1b4a087c06d010a 0x4a61bb838509a6 0x107c21f81a30629 0x4a442b82050ab6) (w 0x22941a082130772 0x202c1f886c512b6 0x10e412e86d50d9e 0x57410f821b00d2))))) (q (q (q (q (w 0x1efc05f86cd021e 0x180c3ce80f70336 0x31c06080bb0c92 0x62c3618107015e) (w 0x1cec03686cb0d3a 0xd4115406d810a 0x41e0a883c6810b 0x89a087c37d07b9)) (q (w 0x8f4042c4b1010a 0x100c4e4412982c6 0x5f626d817c82c7 0x7b20c2c4db0395) (w 0x14a433441bb89ba 0x70e2dd8668837b 0x3120e3c3d50f3d 0x137429940c58016))) (q (q (w 0x32625a80c88397 0x1b2066c0cd00d9 0x2c42141e3847e 0x81625883ca83db) (w 0x1b211fc38d0cd1 0x1f7c036424b8662 0x9be31c806c84b7 0x412139c4d90b39)) (q (w 0xf441f5410589f6 0x6be1ca81ae8503 0x1b2026c4fb0099 0x3dc22c42998d22) (w 0x121c208844e853b 0x119c48c8045124e 0xae60ed81950392 0x81a025c4bb0095)))) (q (q (q (w 0x1364092420789f6 0xa76035829c824b 0x1a8a165c39f0749 0xc442db42df93e6) (w 0x12243f68450861f 0x119c0ca82b903b6 0x12244db84848573 0xbbe179846505de)) (q (w 0xbce2ff82350d5d 0x21f2188c8c509d9 0xbbc139417982f2 0x22ec474830685df) (w 0x188413686b0862b 0xc142c187c6864f 0x12540f785488653 0x179a196c3ef0fea))) (q (q (w 0xcbe3e9862b0246 0x21fa198c059060d 0x2a219bc6dd0f12 0x2a6081826106b2) (w 0x10da081c4cb09e9 0x13ca164c2c90906 0xcf60d981b70e82 0xf041de81530625)) (q (w 0xb242a14313867a 0x133a164c14b0626 0xe1a189c4ef09ee 0x6dc19e831309d2) (w 0x41a164c2c90366 0x41e1648683035a 0xb820d6c2a510f5 0x18bc29242c9808a))))))) (q (q (q (q (q (q (w 0x13ec39f42e1878a 0x94c0a9899e8627 0x5441e8880507a2 0x1b219ec4db0622) (w 0x54c417435585fe 0x11ac0cc896086af 0xd6626d83d113a6 0x5441e888ef0ff1)) (q (w 0x1dc21b4c27509b6 0x19bc338867f0842 0x19f425b86790cf6 0x13f411081c900da) (w 0x6c412f83a9070e 0x136c1e88369036e 0x6c61ac833d04ea 0x6c426d83d10b7d))) (q (q (w 0x14940a282ae8363 0x11bc1ab8107077a 0x54c19e81b11192 0x51613a825309b6) (w 0x6c627c820f0afd 0x1720dbc3bf12ed 0xc0c238801b0a2a 0x39c07285730f5e)) (q (w 0x6e16b887707be 0x227420f87710bd5 0x239c15540e5890a 0x12c40728317058e) (w 0x115c2e287d90be2 0xd041d085130eda 0x10f427082ff02ae 0x1d9a072c5e305ae)))) (q (q (q (w 0x178c07285ef0682 0x176c2ee85d90316 0x1102072c26d0772 0x102a110c2e505d6) (w 0x218a0b8c17502e2 0x18220bac2f505ee 0x18aa129c5f5024e 0x97e129812d023e)) (q (w 0xaae35583f10d51 0x17cc02184b70965 0x3dc007811b06ea 0xabe2c684268087) (w 0x1364231836f04e5 0xb1e038854084e7 0x1e9c08a811901ea 0xb96354867907a2))) (q (q (w 0xbae38c826d0c61 0xfdc37588c70db5 0x23400342f587fa 0x235217bc201011b) (w 0x1004115822d0312 0xcf623384508607 0x151a1abc5cb1345 0x24221acc0c1018e)) (q (w 0xda634a829d0336 0xdb647188cd126d 0x19fa1b7c9bf0df5 0xdc630e85fb135a) (w 0x1db421485c510b9 0xee43b383a10cfa 0x19ec30e87c505ae 0x129c211437589c2))))) (q (q (q (q (w 0x126445580250052 0x24c2012c4b502d2 0x80c4c7438780e6 0xac06485650717) (w 0x22ac28280f10a1a 0x1d441c380250802 0x1b417f81690932 0x147427e40c9896a)) (q (w 0xa426e83030332 0x105c45583750012 0x12d403682ff083a 0x32433783410cd2) (w 0x9041f383708053 0x22a4445867d0ec2 0xbfc33d83750ece 0x18741dc866f0682))) (q (q (w 0xd5a078c4e10f8a 0x906212863d01ea 0x5b410a80f109ba 0x19a425a81470052) (w 0xa603684e10192 0x23521abc2e3116d 0x10940dd81a11206 0x12d40b2816d06ae)) (q (w 0x22aa1c6c4dd0cee 0x1b417f841d0056 0x1f2406f402b896a 0x105405d88cf052a) (w 0xe341ba80f11116 0x19bc1a080290056 0x19a425a806d05fe 0x140433440298192)))) (q (q (q (w 0x10a014c0c90052 0x21042098373069a 0x32c1ea87790456 0xeea015c4b500e6) (w 0x6ec2d987d10ada 0x5b40f78357092a 0x12d41158229125e 0x854120404389ba)) (q (w 0x37e33484dd02da 0x19fc22b827b1265 0xe8441c84e705a2 0x17442b685b90b8a) (w 0x8b40f784950b66 0x8bc0a385fb01be 0xffc1f784b50086 0x137430e83b90f8a))) (q (q (w 0xac337834102ae 0x10e27080290cd2 0xb8c2fd80bd0849 0x19bc02180af0176) (w 0x55c1f786690056 0x26240e4402b8052 0xa1441c81d10d5e 0x16d42e885110b72)) (q (w 0x3cc2ff8341065a 0x51c11783270d3e 0x13840ab883b0bae 0x2f603881408087) (w 0x175c02187450a42 0x5a41c3883b126a 0x12d401481570056 0x55c06440298e76)))))) (q (q (q (q (q (w 0x1d14038813e8057 0xac21c81cb1076 0xd9a021c16901de 0xb6407482a70166) (w 0x15842b683a10746 0x50419680890b66 0x32421183410bae 0x20ec49a81470bfe)) (q (w 0x190434d869f0056 0x1b40b483870086 0x3a2064c4b501f6 0x21ac05880b305b2) (w 0x37e1a0855d0ede 0xf443398345025a 0x1b44e389b307aa 0x17ec31d866b0cd2))) (q (q (w 0x19cc1a2876e81d3 0xc24061836281e3 0x247c08a8059015e 0x3c2061c0ef07a2) (w 0x1df40618673025a 0x19bc1a083a10ad2 0x1b416b85fb0cd2 0x3ec074867b0a02)) (q (w 0x32433480ef036e 0x19cc1a280de8187 0x3a649e86688193 0x18ec33580c900d9) (w 0xa2064c66f0bf6 0xb8a061c73b0186 0x6dc08a861b007a 0x3bc1e8805b123e)))) (q (q (q (w 0x190a01ec6690ce6 0x3c608b879500e2 0x3b432180710e59 0xf4421780f1027f) (w 0xf40b480430d46 0x12d406183a9075a 0x4fa014c0290e76 0xe2c0e6404381d6)) (q (w 0x26c4432822d039e 0x31c02180c389f6 0x3ac321816700e2 0x46a021c6a701da) (w 0x190c0b380c70186 0x30408840c38d4e 0xf7a061c0430186 0xeb4190812f0fba))) (q (q (w 0xf44415412f80da 0x190c34f812f0d46 0x19c03885dd013a 0x1b417f80c300b2) (w 0x27634180290d52 0x2ec16f89cd00c1 0x1a8c1d68111015e 0x1ac34f82a512ea)) (q (w 0x1a0c021809d101a 0x10e014806d0d52 0x9940e7821f0d0d 0x66c035800909f2) (w 0x3bc04ec79500c3 0x37e1bf80de8187 0x247a09fc93d0085 0x157c32985530662))))) (q (q (q (q (w 0xd0446d8367075a 0x33c152855705ae 0x30406385d70e06 0x1b417f813f015e) (w 0x37a09fc0430186 0x194c06fc3ad025a 0x230438181310a62 0x5b603680c1018e)) (q (w 0x641bc851700b9 0x165418c83210076 0x239c46d80cd0082 0x14d42ab82d707e2) (w 0xd0403682a50a62 0x254349824880bb 0x1c443289b1028e 0x13ec0c5800b02ce))) (q (q (w 0x264c13241cb87a2 0x172120c1f90a42 0x9043ae8653075a 0x5b43fa80cf0396) (w 0x13e427d88af07a2 0xbfc0c580c3027e 0x3bc07d802900da 0xcc021405d8086)) (q (w 0x72c1208540827f 0x13ec45783d102da 0x30c07780fb09f2 0x4fc02e80290086) (w 0x1b406f86fa82db 0xa432c86bb0dbe 0x247c41582c681bf 0x5b44bb860f01be)))) (q (q (q (w 0x4fc0c580c300ba 0xa407d804301de 0x1761bf876e8087 0x150415182a70ea9) (w 0x2bc06080c711b6 0x127c02e86fb05ca 0x147c2e282c309ca 0x47c22d856f0eda)) (q (w 0xb5c30785130742 0x1c4c3e082230772 0x1c1432c82eb0c62 0xa403686df0d76) (w 0x13e4270818b0086 0x2362061c4dd09ee 0xd04066c0cd0f1a 0xee427c80df85ae))) (q (q (w 0x4fe03680c3054a 0x125c38e884f0819 0x13943ec81590436 0x66c2c285c7039e) (w 0x155c2af855b00d6 0x2bc06080c706ce 0x7c20b6c06d054a 0xbc03f84e70706)) (q (w 0x156c28d85530b8e 0x1b41b385630abe 0xe0c18e848c83e3 0x6a40f880b310be) (w 0x82c04f88e30692 0x14840ae81c504ba 0x8bc2ab808903f2 0x4ec02c80710bda)))))))) (q (q (q (q (q (q (q (w 0x5b43d3811b10a2 0xd0406682d305b2 0x197435e87090e16 0x10c03682a5027e) (w 0x137427b84f90316 0x34413683b90186 0x5c40ea82848113 0x91c07282c305fa)) (q (w 0x25bc288851f0b0a 0x6ac2b7856b0ad2 0xe842898021031e 0x9b41dc87670b2a) (w 0x1b416b83f1023e 0x72444f8486813f 0x270c0ac89288167 0x171c4ce820b0426))) (q (q (w 0xa140f9853904ba 0x115c05981d1132a 0xfc42c288090882 0xaa449540b38316) (w 0x141c0c8815909fe 0x75407384a10392 0xa1417d84e503a2 0x2cc29d856b0b9a)) (q (w 0x1ad436d826d09ee 0xb5c06183f10c96 0x1b841dc80870042 0x1b426e84e10316) (w 0x66c12b876481cb 0xa12073c4f709f2 0x2cc072853b03a6 0xb5c13680c309ee)))) (q (q (q (w 0xee4043802101ce 0x1374270818b0dc2 0x11740c840b380da 0x16042c888bb0882) (w 0x9740d1841f0816 0x21401c81f302b2 0x25ac3728865132a 0x8d411882330b4a)) (q (w 0x21c01080b3045e 0xfc408f83b909ee 0x27c1a1806d05ae 0x1b6c32584dd0dc2) (w 0x18140c580e70186 0x13e40c585e30446 0x37c308403989ee 0xee42fa408780da))) (q (q (w 0x1e541ac4087810e 0xb3c44940b3822a 0x15442c585911052 0xe14183852d0a9e) (w 0x46c08980590706 0x3341d883b507e2 0x1b416b82a50682 0x21c04480b281cb)) (q (w 0x1374021806d054a 0x21e27c89770186 0x262c04380390c4d 0x21e27c818b0086) (w 0x25bc00d831f0dc5 0x1b6401c80e700ee 0x2d435a864b0dc2 0x13740c5806d0c4e))))) (q (q (q (q (w 0x10c270808700aa 0xd040b681148073 0x30c26e84f709f2 0x10c270808700aa) (w 0x13e413680df0072 0x10c270808700aa 0x1b40618039054a 0x22406f86328113)) (q (w 0x21c02a8039054a 0x13e402184e100da 0x1eca01cc0c309ba 0x21e07b82ad06b2) (w 0x22611681670d19 0x1c0c059c2a511b5 0x2bc063855705ae 0x96404383b90112))) (q (q (w 0x30c01c80f501ee 0x10c03684f709ba 0x155c1a0809e8073 0x23040988535019e) (w 0xbfc2a085d70e06 0x31c060802900da 0x99410f842a810f 0x1ac0cd80f70306)) (q (w 0x21c1ac409f818e 0xe402184e1013e 0x16cc2b683a0810f 0x155c108834105ae) (w 0x7bc0fc85410eba 0xfec3a48224813f 0x268c13081550b96 0x1fd4067809f04ca)))) (q (q (q (w 0x30e0c5806d05fe 0xe0404484b10a95 0x5043ae80cf013e 0xbfc06180e301ea) (w 0x62c021802900da 0xee4043803909c2 0x1ffc044403984da 0x72c08c409f80e2)) (q (w 0xe4038809f03e6 0x7cc116409f810e 0x27c08d84fb0396 0x21c01c816700e2) (w 0x3dc03087a48073 0x3944bb85f480c3 0x10204fc6230c5a 0x1543158147139e))) (q (q (w 0x27c27d83d10276 0x1fd4067863305ae 0x189c152806105fe 0x1b431884e10316) (w 0xec250808c813f 0x22ec1b38491092a 0x20243be8247060e 0xe9c2b585690aa6)) (q (w 0x18cc1a082d707e2 0xab400b807101f2 0x189c152809f01c6 0xe431886190c46) (w 0x1b40c5808700c2 0xe601980430052 0x21e15287a907b9 0x1a7c02188bd01e6)))))) (q (q (q (q (q (w 0x273403680290d52 0x23601c8683038e 0xd9a04fc8d701e1 0x147c3be80fd01a6) (w 0x1edc1d1856f0ad2 0x34e07180c38682 0x23435183d1013e 0x22f431080f30bfe)) (q (w 0x1a7c1528043064e 0x1aa434184e1038e 0x23603680290072 0x12c406e81fd119d) (w 0xe043db86af06ee 0x37e05d81c70d3e 0x19c351812f0bb9 0x45408883d100b2))) (q (q (w 0x23405d80df01c6 0xc9c0e3869f054a 0x1aa43418621117a 0x138403680430072) (w 0x12c423640398052 0x3dc1c0863d0cfe 0x25dc479866f01c6 0x1f1430e81c70f32)) (q (w 0x51c33384e1077e 0x19ba021c0390cd2 0xbfc19f83411292 0xe441b8408d80da) (w 0x6ec33d40df8962 0x52c337827f0fd2 0x5640b7863d043a 0x7b423681ef03e6)))) (q (q (q (w 0x46c04682290456 0x19e4333806d05fe 0x115c229408d8cd2 0x171c26e81a109ce) (w 0xb4416b855b0cf6 0xa941a080cd06ce 0x2bc44b82e30cde 0x19a433c866700da)) (q (w 0x18741dc84e10f8a 0x39e01487f50072 0x19bc07287570cf5 0x37c073808d00e6) (w 0x19a401486790cce 0x17ec270866b0cea 0x21a046c0390086 0xf541e88673068a))) (q (q (w 0x19e4036808d1366 0x17ec08f83b90052 0x21e01c861d0086 0x23603682a50185) (w 0x38c04681c70cdd 0x10c2fd811f010e 0x138430e87c50772 0xe401486790cce)) (q (w 0x87404d873c8087 0x26cc06584b7018a 0x199c03682ff0cde 0xeb401e40878cd2) (w 0x10c01c86670752 0x99c01a885c807b 0x171c33d8743084a 0xd9c059855b05ae))))) (q (q (q (q (w 0xa9433380af05c6 0x21c1a0806d0cf2 0xe4334804301de 0x32201ac03d0052) (w 0x3a41e88673025a 0x21c1ad803d006a 0x3ec07781b70bf6 0xe433386690086)) (q (w 0x153449d40298052 0x4e445d865c806b 0x13ec2904039826a 0x8d41c2825a807b) (w 0x21e1d485a68087 0x492046c4dd0cc1 0x10a415f409b85f2 0x80c2a440c38832))) (q (q (w 0x37e05d883c818b 0x3960b484b50a41 0x1fa04dc09b12f5 0xa43034035806a) (w 0xf241ce40e78c2e 0x3a626c846310da 0xb7a078c0c10bf9 0x17f207ec25301de)) (q (w 0x2407e81111182 0xb7a07ec06f00ce 0x13e430685f906d2 0x17e2078c0f10216) (w 0x3c408880ed01d6 0x3f4037806704a6 0xc641ed40f18bf6 0x20ac0b540fd8756)))) (q (q (q (w 0x94c07885fd0b9e 0x126c1a540f180de 0x2c41af885f014a 0x1bd2085c2a70546) (w 0xd9c1a08607070a 0xf94081412586ca 0x25a4082811a8207 0x1c3c0fd8071018e)) (q (w 0xa437a400b8016 0x98c097c4db0e4a 0x7e434b400b8016 0xa72005c00b0a96) (w 0x84209ac4dd1216 0xa9437a812511a2 0x18437280af0176 0xd5436985af101a))) (q (q (w 0x4d438e81ef0e2e 0x2e097870f0016 0x2e005812f04c9 0x452097c07110e5) (w 0x7144b6813587f6 0x7e406085490016 0x1ac097854b0d2e 0x1ac2005c70f00e2)) (q (w 0x76c461412f8052 0x11405e844c8273 0x73c0f584f908a2 0x2da05ec169032a) (w 0x17443b4849507be 0x15414285370a7a 0x14407f8327065e 0x24c32d83d10d3e))))))) (q (q (q (q (q (q (w 0xfbc05e89510132 0x7640d981b50616 0x724228844d03a2 0x7ac09c8195039e) (w 0x8bc0f7816909f2 0x8dc39840b7907a 0xad4149820d0372 0xc3427c865b07a2)) (q (w 0x98409a8264817b 0x30437c81f901ea 0x1a8c038806b0ca6 0x8e43f8801281ff) (w 0x12c41158521047a 0x1a62007c0c1001e 0xfe209ac68b0052 0xa438f41398356))) (q (q (w 0xa4338413f8de2 0x4bc350416b8d02 0xdf43d4810e825f 0x158445f410f875e) (w 0xaac248806d0b66 0x3c20b6c3410d52 0xc7c4374171825a 0x1ab435182d70307)) (q (w 0x1cda0c8c06d0d56 0x13020d1c16103ba 0x80400341a9892e 0x6ae1608910800f) (w 0x199a0dac3c505bd 0x18c02f80670f0e 0x1e6a0dbc06f01de 0x31c0194097812e)))) (q (q (q (w 0x5c40db8111012e 0x6d40be80ef030a 0x47c3174097878a 0x19c30e41718c1a) (w 0x20c01f8116836b 0x47c2fd403f80ae 0xf4401f8067036a 0x5c417482cd0202)) (q (w 0x5c429280db04be 0x25c12f83bd0782 0x15e0a385fe807f 0x10a404d865f10c5) (w 0x72440a85048107 0x26ac1b64097839a 0x2502041c8130106 0x55a04dc169012e))) (q (q (w 0x60406c84b9033a 0xea40d8805481b7 0x152412a87be80ab 0xf9c11c80328203) (w 0x38c077805510d6 0xf441ea84f90b96 0x45e06d85fa80ab 0x6ec0cc87ed0679)) (q (w 0x106406189ab02ae 0xf5c1ea84fb09f2 0x9d402488f88187 0x253407385fb0056) (w 0xd0402a81170486 0x3c430486070c0a 0xf5c1ea8057028e 0x2544432405587a2))))) (q (q (q (q (w 0x18342fd85fd053a 0x13e4073827502a2 0x253202bc05509f6 0x198c08bc8e10862) (w 0x45c26b417186ee 0x5842fd411789f6 0x128c4a683990356 0x13e408b89b9094a)) (q (w 0x166c420416189f6 0x55c22481bb011a 0x1fe425482951116 0xf5c1ea84fb09f2) (w 0x38c48985f4811b 0x2320c2c261030a 0x24bc2fe408d8412 0x6ae306855d015e))) (q (q (w 0x107c216847b0c25 0xea4278830f011a 0x61444a84570356 0x182427c816107ce) (w 0x181430383410c1a 0xf5c30180e700ae 0xf541e8805501e2 0x138c47f87e4811b)) (q (w 0x15dc153892f0a7e 0x1dbc08780af0116 0x185415b886b07ba 0x17dc30680f107ce) (w 0xebc30283410c16 0x125c2d5408b8c12 0xf7426888a90ae6 0x22c0b881170862)))) (q (q (q (w 0x9c42fa894d075e 0x15c073808d04ee 0x180c30386050682 0xf5427d80f10c12) (w 0x15e02a83d107ae 0xca045c74502ad 0x15c1e8801f01be 0x67c0ab403380aa)) (q (w 0xa7a02bc90d1156 0x1a0a046c39702ea 0x7c02a803301be 0xcd200fc3d101a2) (w 0x218c11c818d0106 0xce45880a70852 0x1ddc102809712a5 0xf9c458834502d2))) (q (q (w 0x26a02ac4fb02be 0x1dfa041c4fb02be 0xd04040805d03ca 0x18740b58671075e) (w 0xe2433486730bf6 0xf441eb83d50106 0x5aa04dc06d003e 0x26c22582390242)) (q (w 0x20cc11640a79162 0x4843bb848f0406 0x250a068c4fb02d2 0x5ac33881f30102) (w 0x26c06886690ce6 0x42c02e409b87a2 0xebc08783410aee 0x18ec33a83e106f6)))))) (q (q (q (q (q (w 0x17ec30e867f0ce2 0xa840f1405d8ce6 0x62439880590f7a 0x4843bb802b039a) (w 0xc8c04d816500ba 0x26e03683d1003e 0x250409781a70d59 0xac04b819d01a2)) (q (w 0x57c0b481210eee 0x37e27d83d507ae 0x37c339832100b9 0x1b400f83d10136) (w 0x34400a808280bb 0x29c02e85dd0bb2 0x7c39d805500de 0x561ea83d707a2))) (q (q (w 0x1ef413e895f0179 0x11240c480db0126 0x2504189803102ae 0x1c4086850501a2) (w 0x73404b822f1066 0x5a40908777091e 0xf541eb815f09f2 0x19ba018c01f09f6)) (q (w 0x133c26b820f0106 0xcc3718645083e 0x1b0c2f184fb1162 0xcc018866e8067) (w 0xc841ef85790a1e 0x1b642f186c3075e 0x1cec00a86270dae 0x7c03783d707aa)))) (q (q (q (w 0x36c041401587a2 0x1a7c4e2866f0242 0xc600a83d707aa 0xf5c1ea80d10105) (w 0xcc3ed85d88067 0x1761eb83170172 0x9dc11a88070e71 0x5ac338867f0192)) (q (w 0x37c041c6690bf6 0x3ec00f83d509f2 0x1bc23b805d07a2 0x223202ec3d1003e) (w 0xcb41508341060a 0x62441980590f7a 0x123c0e680330876 0xf540b481210eee))) (q (q (w 0x1ebc2e8808307ae 0x17402883e10ae6 0x1bc1eb83d509f2 0x1761e880fb003e) (w 0x19cc0b480ff0399 0x1761e884f900ba 0x5f42258163047d 0x19c433986690192)) (q (w 0x174458803302d6 0xf5c1ea803100aa 0x3ec1e8801f00de 0x14200ac73b002a) (w 0x232018c31710c6 0x1463e78863031a 0xce090823d0065 0x55c0b281e511c5))))) (q (q (q (q (w 0x107c45487010836 0x234c040857b0542 0x5ac33885d90cfa 0x144019881f0cd2) (w 0x156439d84fb02be 0xddc03783e10ae6 0xf5400a836b0062 0x19bc1eb83d1003e)) (q (w 0x5400f836b0066 0x19cc1e8873b07aa 0x541b5873b0066 0x561e8801f07aa) (w 0x67402487030209 0xa401586e71076 0x1b5c34f866f02d2 0xf541eb815f0d12))) (q (q (w 0x132018c01509f6 0xce1eb80c70bae 0x265c05b82c909e5 0x16dc3df89730366) (w 0xcc2a48203131e 0x5a441d89350302 0xf5c0af84f90056 0xce00a84fb07aa)) (q (w 0x5e40f380c3068d 0x204190837b015e 0x19cc0b586710bb2 0x7a41a286690bf6) (w 0x1bc1ea84fb0066 0x1b400a83d1003e 0x276200ac73b0062 0x57c11e82391266)))) (q (q (q (w 0x219400480568063 0x1940af800f0062 0x73c1ea83d709f6 0x54033873b02d2) (w 0x24d443c80c4801f 0x3c4ef8157033e 0x19448e81cf05e2 0x57c0b480670346)) (q (w 0x5427d83d507ae 0x6c064400f8e76 0x19f411f867b063e 0x1dc06189a703ca) (w 0x5ac0368669002a 0x19c4040863b0cd6 0x4b41ea83451366 0x7c00785fb0ce6))) (q (q (w 0x1754171401587a2 0xc4042892f02ca 0xf541eb815f002a 0x5ac39d866909f6) (w 0x2a41a74015801e 0xea40de861d029a 0xb8c2ae82b70baa 0x19c40b584f9015e)) (q (w 0xa842b885b28037 0xfbc20d81ef092a 0x59406c81890626 0x6c49785cb0712) (w 0xd040408015068e 0x19cc096816b0ce2 0xd144d986690bf6 0x57c00f873b001e))))))))) (q (q (q (q (q (q (q (q (w 0x13ec1ea83d707a2 0x136c2df800f89f2 0x261403a88aa802b 0x155c16b86488037) (w 0x38c07a87a10aea 0x5600a873a803f 0x3c455875702ad 0x1cea018c07106aa)) (q (w 0x4d2018c031096a 0xc600a803102d2 0x92019c0150269 0xc401981690116) (w 0x540b5800f06aa 0xce258868e802b 0x55433280290dd9 0xce2024c153029e))) (q (q (w 0xfc416b8041097a 0x1c2c15287710682 0x12dc2be87070c9a 0x1b434782ff096a) (w 0x54c0a783ff02aa 0xcc38784030536 0x124376877b0752 0x1a9c3c9803389ee)) (q (w 0x13ba020c0290e22 0x136c02083cd04f2 0x53c37680290e22 0x1063538403080a) (w 0xea413380d30199 0x1dec170803f09de 0xd0416b871109b6 0x88c30686ed0052)))) (q (q (q (w 0x1c2c152804107a2 0x62c02987070c9a 0xe6c1c486a70ea2 0x101414b83ff00da) (w 0x53c01984030802 0x4c019c15302aa 0x4601980108027 0x11a2006c0330019)) (q (w 0xcc46f403f8066 0x126019897c8083 0x2352026c0331281 0xcc0fa40518066) (w 0x9e019802680a7 0x1a202ac033125d 0xcc04a40578066 0x19601982f080bb))) (q (q (w 0x1722034c0330501 0xcc2ea406f8066 0x1de01981de80eb 0xbba040c033035d) (w 0x9c04240338066 0x20e0a884b10472 0x3ac44c86550a61 0xf5425b80ef01da)) (q (w 0x32c08a86850196 0x2152045c3d50d0a 0x1fdc298408d87ae 0xf5c342882b011a) (w 0x2ec030813a811b 0x1b0430084b1028e 0x19ac34d837d06fe 0x22bc02640938d0a))))) (q (q (q (q (w 0x262c03389af0326 0x1afc2ef896f03c2 0x24c0fb831f0642 0x1acc34d866b01de) (w 0xa1c04586b5011a 0x1a1435b828b0512 0x67422386bc809b 0x177c404896f031e)) (q (w 0x60c190855f0d7e 0x1ad404981f706c2 0x1b434d866b0316 0xa2c1468289050e) (w 0x13431181270d0a 0x184298404d8d6e 0x19ac05d8859128e 0x13434283d10d36))) (q (q (w 0x149c29181368117 0x12540b9815b093a 0x1f9c20787290922 0xd842af855b0b0a) (w 0x1ad40458601070a 0xa1c35d869b0316 0xa2c0028001051a 0x16360866b0d0a)) (q (w 0x13401583f30d35 0x22e34284b50cd6 0x5cc0ad4005800a 0xa34143840f0e52) (w 0x11e415740018002 0x409581730a56 0x16144048301081e 0x61c24885b10aa6)))) (q (q (q (w 0xa2c1468289050e 0x5cc26f4001851e 0x1ca40958447092a 0x161440487e7081e) (w 0xa24143855f0ab6 0xa2c00186b9051a 0x22408d40038d7a 0x125418381ef00b2)) (q (w 0x16142c385b10aaa 0xddc267841f0812 0xc4d48361015e 0x1ad43ab8001092e) (w 0x22c0c583d10d76 0xa2c1468289050e 0x12c425d866b009a 0x1acc002869b0d0a))) (q (q (w 0x4a4006400186aa 0x1601086ac8007 0x12ba010c0630235 0x19f2026c0ef077e) (w 0x4244244005800a 0x10bc31b88990c86 0x1aac1f8840f02b2 0x12c4334809f1172)) (q (w 0x1a0c0e3869f054a 0xb7c137406380da 0x40c08340898d46 0x22e403183f50366) (w 0x161404483d10082 0x51c25883650abe 0x1a0c0e3869f054a 0xb5c059404180da)))))) (q (q (q (q (q (w 0x22e41d486ab0d42 0x273435183d107d2 0x1a7c036804106ee 0x51c34184b1038e) (w 0xd740ac82988083 0x190c3f986a1085e 0x1aac02c807100d6 0x27c45c811901c6)) (q (w 0xa9420384b10cd2 0x1b434181c70d3e 0xb444934063815e 0x644437819508d6) (w 0x1a8c16f831f139a 0x10403183d10d42 0x101c0a3866908ee 0x1a0c0e3869f054a))) (q (q (w 0x273425f404180da 0xae435183250d56 0xbfc27c83d10d42 0x226334869f00da) (w 0x1bc350837b0d45 0xcac079808900c6 0x121c18b84cd0992 0x76c237878f0912)) (q (w 0x1a7c33480410d5a 0x51c2ff8683038e 0x12c445c802a8083 0x3c031c6690d06) (w 0x233c1a883108113 0x1fa412581ef092e 0x5644c686ab0556 0x1a8447887f50682)))) (q (q (q (w 0x19a403684f907a2 0x1aa434184b10d3e 0xd0414c408b8112 0x1aac47886a102b2) (w 0x22c04f88b901c6 0x22435482a50082 0x1a7c334806d0f02 0x10634184b1038e)) (q (w 0x1aac35488370d41 0x27c45c806301c6 0x71c34f866900da 0xaaa031c6830962) (w 0x1614204840d12fe 0x1aa443f82a50abe 0x18c350800f0682 0x14c20f837710ca))) (q (q (w 0x544380844b0472 0x1a7c334806d0082 0x10634184b1038e 0x1bc074894f0b79) (w 0x12c12d86a30d5a 0x190c02387bf0d52 0xd4c05780c1018e 0x1b4479811905e6)) (q (w 0x4bc35081c70d3e 0x1a0c04f80e30d5e 0x3741a940478cd2 0x24408481c706ee) (w 0x11c038806b0c86 0x14e3348683013e 0xa943db884d0919 0x1aa402586a300a6))))) (q (q (q (q (w 0x42432180990a92 0x11c02c807100d6 0x19a4036809f01c6 0x1a8434181c70d3e) (w 0x126c09c40478d5e 0x5b42e184091176 0xa9432086ab0556 0x21fc2af88090b0a)) (q (w 0x4354806d0682 0x18e139824480a7 0x108423f8283066d 0x21fc2af850f063e) (w 0x18c029406f80da 0x1ab43ac878103fe 0x15642b980fd00de 0xd043fa86a910fe))) (q (q (w 0xf443518735001e 0x4bc02086af008e 0xbfc0e3869f0d42 0x106334868300da) (w 0x108426185a30c89 0x14e03686af05e6 0xae334802b0d05 0x1cc031c9d70d3d)) (q (w 0xac41d893500df 0x12d4334804102ba 0x8f4222402b8d06 0x19a434180410962) (w 0xd4c12d80048113 0x32c16e82f30d3e 0x8ac49a80af0176 0x19a4341804102ba)))) (q (q (q (w 0x12dc031408b8d5e 0x1bc35486830116 0x1fa015c02b0112 0xcb415085b10aa6) (w 0x1aa425a801b0836 0x19c41985dd00a6 0x734247805900e2 0x6040c483531302)) (q (w 0x1b411e823b00e6 0x14334804102ba 0x216c020401b8d06 0x13ec02340538d06) (w 0x14c35480890116 0x6e015801b008f 0x6c02381a7025d 0x5aa00dc0410cd2))) (q (q (w 0x5400d402b80ea 0x21040a5802a8083 0x32c158877900aa 0x19fa015c01b0082) (w 0xc8c27584d10652 0x17c02285d908a2 0x68426d806d00b2 0x14088801b0376)) (q (w 0x1fa433d81a11006 0x19bc15286710682 0x1fd40368679038e 0x21140f7801b01ee) (w 0x1060b580090056 0x161c2b0824f0ce1 0x109433d83f1081e 0x5fc02080af043e))))))) (q (q (q (q (q (q (w 0xa9400d800902de 0xac33c81c70cde 0x19ea020c15900da 0x136c1a087e912c6) (w 0x9c0f7816b0ce2 0x104171863d0452 0x19bc00d806d02b2 0xac3fa8679038e)) (q (w 0x1060d08802804f 0x10433d82110ce1 0x1f9c2dc88390d02 0x141b2855b0ab2) (w 0x17ec0218235070a 0x19fc05780bb03de 0x2141158935044e 0xa9400d87f5004e))) (q (q (w 0xac33c81c70cde 0x202445d402780da 0x63c020c55f0ce2 0x1b405780bf06ca) (w 0x19ec00d80f70cde 0x1140898670808b 0x19bc152867b07e2 0x46a022c4fb00da)) (q (w 0x1140d08801017e 0x6c07b89770722 0xac3fa8679038e 0x11601384f709f6) (w 0xcc24683230009 0x8940f9816b0ce2 0x46c2ec80590046 0x19bc00d82ff0042)))) (q (q (q (w 0x1fd40368679038e 0xb8c27b84fb0056 0x9c1c880450c7a 0x16e40d484f08043) (w 0x1edc12885590752 0x5ac3388049134a 0xe4411a802101c6 0xa9400d82ff0bf6)) (q (w 0xac33c81c70cde 0x12c433f84f700da 0x1d32010c045004e 0x19cc02d80810156) (w 0x5ac30e8123021e 0x9dc02640238ce2 0x176400d816b0046 0x19bc15280210e96))) (q (q (w 0x1b40158679038e 0x12c433f84f709f6 0x11431e82e3004e 0x38400e874c8043) (w 0x44c1bb83330722 0x18f4010867b0ce2 0x13ec258804505c6 0x71c337806d004e)) (q (w 0x7b200ec02b0cf2 0x7406080f5023a 0x23a00ec02b0036 0x95412681c900ee) (w 0xa4112877303e6 0x4543d0868d040e 0x169403682ff00e2 0x13ec00d801d00c2))))) (q (q (q (q (w 0x95411240218962 0x46c00e801b039e 0x8405684fb0042 0x18409d801d0036) (w 0x93a010c01b003a 0x72011c40f0f72 0x8a013c01b10ea 0x1b9c40b871907e2)) (q (w 0x8e03682ff0052 0x15841b288a70249 0xfc4152840f0b0e 0x84c01186ef0dae) (w 0x97409f880b00ca 0x9c0cd806b00ea 0xac00d806d0872 0x56405d80af038e))) (q (q (w 0x8410f801d02ba 0x8c07b88648047 0x8e00d801d0b4a 0x150403b80430009) (w 0x95443987031182 0x742d2802b01ee 0x21401080c7015e 0x8e01182270036)) (q (w 0x6c011809d004d 0x255405f4023803a 0x31c00d801d0b4a 0x155a013c0210046) (w 0xf0c10385bd05ae 0x3dc3d087030a82 0x8c258802701c6 0x169401080c70176)))) (q (q (q (w 0x1b417f802b003a 0x1ed400f401d8036 0x4243d08745049e 0xbfc05780c70436) (w 0x6c07b801d00da 0xec05880068043 0xd9c10884910032 0x1df412383071176)) (q (w 0x15ac2b485531012 0x7c1a082d707e2 0x1e8409885f90aae 0x6c07a80f705fe) (w 0x1e000806d054a 0xc1c248803b05ed 0xb5c1f888bb0422 0x41a0806d054a))) (q (q (w 0x1c7422580028033 0x4fc23989db028a 0x740a380730036 0x91c00c401f86ee) (w 0x15ac2b485531012 0xb5c14c85750266 0x661a0806d054a 0x214415980370059)) (q (w 0xecc42f86fd0576 0x47c3db85bd101e 0x1844319801f0162 0x1cc00c87090cba) (w 0x8415280ef01c6 0x1fd40678007002e 0xbfc00d80f7080e 0x6600e814700da)))))) (q (q (q (q (q (w 0xebc2f688510df9 0x1844319801f005e 0xbd416982d705b2 0x1f9c01c83a70746) (w 0x156c28d88090ace 0x6412785630abe 0x38c039822f0682 0x33c003802101de)) (q (w 0x6c07b84070fea 0x740a3806d05fe 0x117c17640198002 0x13c16d82e70442) (w 0x149c28182910286 0x29405082bd02b6 0x103c20481770146 0x161440480d701aa))) (q (q (w 0x157c3be851b0aa6 0xa94203863f0ac6 0x7e00083f100da 0x1ba425883d1094d) (w 0x1c41c2837f0dea 0x740a3860702ce 0x1c440e40238036 0xb541fc402782ce)) (q (w 0x155426187e50602 0x110c2c985970a7e 0x26640c786f508ae 0x14400683ed0106) (w 0x193c00e822f00da 0x400d84db07e2 0x340a6805c801b 0x9b413586f7028a)))) (q (q (q (w 0x9c142826704d2 0x59c038801d045e 0x1422006c6f10036 0x21bc2b982db0e5e) (w 0x1b400686e907c2 0x1bc41f8864f002e 0x24742f2400d8002 0x1b417f8321058a)) (q (w 0x130c3f283f88057 0x115c22185930a7e 0x20c4cc818f0dea 0x1bdc02e81cf09b6) (w 0xa14134826d04d6 0x21442f280270636 0x1b4006802b0dd2 0x59c038801d045e))) (q (q (w 0x1bc41f8864f0036 0xec223400d8002 0x149c28182db060e 0x103c204817302b6) (w 0x14dc3d7872f0b1e 0x8c00f80b1001a 0x181c0df86f107e2 0x6432786eb0c52)) (q (w 0x1fd40678007002e 0x740a3822f05fe 0x101c00d80ef01ee 0x4010806d054a) (w 0xe0418002800f 0x2c442f82bb007e 0x146c03485d9005e 0x19cc2b1805b028a))))) (q (q (q (q (w 0xea41db83b305b2 0x1edc2de880f117e 0x1b4152822f0036 0x47c00b863b0cea) (w 0x400e81470bf6 0x514001867e8003 0x1cc00d8345070a 0xe00e81470bf6)) (q (w 0xc2de80010efd 0x18f40b586710c3a 0x3dc071806d000e 0x600d80ef01ea) (w 0x7403980150cf1 0x1bea003c0010036 0xb9416b811f10e2 0x1c4c30786ef0c62))) (q (q (w 0x31c03880f90202 0x38c00e814700da 0x92006c01b01de 0xbfc0a08541001e) (w 0x3dc00e807300da 0xdba007c01b01ea 0x1c4006810105ca 0x6c003800f018e)) (q (w 0x6000801d028e 0x63c27880871175 0x1740e78271041e 0xfc400d84db00da) (w 0x40437386e10dbe 0x1c40b3802901f2 0x19bc3ae87030dae 0x38c07b80f50002)))) (q (q (q (w 0x600e80730036 0x1c408d85ad0395 0x7400d8009018e 0xf43ae40078002) (w 0x6c030811b0d0e 0x1cc33780070002 0x25540e74009803a 0x6c00480c10436)) (q (w 0x74039866f000e 0x1e403e80048013 0xa1416581d700f6 0x165c28885190aaa) (w 0x1b436b88bb0b32 0x178c02c80b5045e 0x25b413386e100ce 0x9240c48219031e))) (q (q (w 0x1d7429087e10962 0x240358703000e 0x400d80730cde 0x1b841f8801d028e) (w 0x4004806b0676 0x6c3378007080e 0x1b9a006c01d00e6 0x99436b84db0052)) (q (w 0x2403589dd0002 0x1cc33780070036 0x3436f400f803a 0x1c0c00780e5038a) (w 0x1c004806b0eba 0x74039801b0cde 0x1b416b83148013 0xc8c2458004801b)))))))) (q (q (q (w 0x17b44ed848d062e 0x740a3807300da 0xfc4006400f8012 0x1b400482a5001e) (w 0x75c2108034801f 0xc5c22a401780da 0x14243848b08ae 0x1bc42f283f1002e)) (q (w 0x3c0368009054a 0x12c4005806700b2 0x14843f080130312 0x74000801b0182) (w 0x3c17286fa801f 0x13ec258800b0096 0xc409e80c10a42 0x63c00e80730382))) (q (q (w 0x6740cd8193000e 0xa4328400b8036 0x250c0608773001f 0x7400d81f30b5a) (w 0x66c005805d0002 0x2e00e801b000e 0x6c00e80730029 0x16e439781ac8027)) (w 0x8bc03684210986 0x5e0048385003a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1499291),(1,9334876755695413960791),(2,16107626608),(3,12282355847),(4,1499222),(5,100617059393702),(6,3948044634569803382798),(7,80273610948733),(8,98967590600843),(9,1892535),(10,15503900859),(11,6752053328662196183065),(13,186),(14,1507511),(32,12655250119730364276778),(43,9334894775043940892811),(48,842273747377504395),(54,78),(57,1761465),(137,549690716109011543218411200591),(163,1515673),(164,1107988324952621203),(181,2064558),(210,626468388938715869480406302854),(225,1139514621990125736),(268,9113533847259944665242),(369,100616992120970),(385,74357534931311790071791766),(452,98967724851368),(489,1139543212648366256),(656,9076640358011872919699),(684,3383639),(737,32644945196747556865630287),(741,1126002723596443802),(835,842264949606695046),(925,182),(945,1134987380043858044),(1002,132506721845357),(1114,16845586582),(1234,12618608887593003843671),(1262,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872407 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0xbfc4d283f10081 0x4c33c800900da 0x17ec0c78009070a 0x68433d801d028e) (w 0x4200cc00b0036 0x6433f823d0472 0x2c00e801b032e 0x4417181108023)) (q (w 0x130a008c00b0002 0x156400285b90842 0xbfc0b589a507a6 0x2400e822f00da) (w 0x62433f80198cf2 0x6641c4823d0302 0x19c200fc01b003a 0x63c33d83f1001a))) (q (q (w 0xa94005801100b2 0x19fa006c06d0012 0x7c1c48385047a 0x6c33c800d0332) (w 0x740a385fb0012 0x13742e540118016 0x4c33c8011001a 0x400e801b0016)) (q (w 0x19fc1c280188017 0xe24181823d0302 0x240a385fb0432 0x137413282170b96) (w 0x7400d80010016 0x4613a816a801b 0x2c26e8263001a 0x44a006c0010036)))) (q (q (q (w 0x19c402b81a50006 0x400d806d02d6 0x98a001c67b0012 0x400d84f90022) (w 0x170a001c14b0006 0x5c00286710faa 0x8f40c0867f070a 0x7cc00183890606)) (q (w 0x240368521045a 0x6c000800b0432 0x19e400e81470bf6 0x5aa001c00d0cf6) (w 0x1600d826509b6 0x1410b80150005 0x74000800b00e6 0x1844ee40038036))) (q (q (w 0x2c00e8265042e 0xc00380010036 0x5240078762800b 0x1426d81cf00d6) (w 0x2c10c8003000e 0xe000801d0036 0x1a1c0e288b504c9 0xc10d8215000e)) (q (w 0x16000801b003a 0x6c26d81c304c1 0xc10a817b0002 0x140b58005003a) (w 0xe76 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h119 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872407 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1297 18),(R u98 (R u82 Z2583 82) 98),Z3926⟩,⟨(R Z400 u80 80),(R u32 (R u31 Z1607 31) 32),Z2901,(R Z4033 u23 23)⟩,⟨(R Z719 u80 80),(R (R Z1979 u47 47) u55 55),Z3318,Z4139⟩,⟨(R u82 Z1007 82),Z2231,Z3786,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1382,Z2652,(R Z3945 u29 29)⟩,⟨Z460,Z1746,(R u57 Z2972 57),(R (R Z4055 u29 29) u109 109)⟩,⟨Z790,Z2020,Z3488,Z4163⟩,⟨Z1069,(R (R Z2297 u47 47) u61 61),Z3827,Z1069⟩⟩,⟨⟨(R u65 Z231 65),Z1436,(R (R Z2721 u55 55) u61 61),(R Z3985 u29 29)⟩,⟨(R u79 Z550 79),(R u98 Z1827 98),(R (R Z3094 u59 59) u64 64),Z4099⟩,⟨(R u82 (R u65 Z866 65) 82),(R u57 Z2076 57),Z3620,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1158,Z2369,Z3866,Z1158⟩⟩,⟨⟨Z329,(R Z1496 u95 95),Z2776,Z4010⟩,⟨(R Z616 u80 80),(R (R Z1900 u97 97) u109 109),Z3177,Z4119⟩,⟨Z950,(R (R Z2191 u47 47) u59 59),Z3722,Z950⟩,⟨Z1218,(R (R Z2460 u47 47) u64 64),Z3906,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),(R (R Z2615 u55 55) u59 59),Z3931⟩,⟨Z406,(R u34 (R u1 Z1666 1) 34),(R (R Z2909 u119 119) u128 128),(R Z4039 u27 27)⟩,⟨(R u79 Z761 79),Z1988,Z3325,Z4143⟩,⟨(R u82 Z1011 82),Z2250,Z3792,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1390 u95 95),Z2678,(R Z3951 u109 109)⟩,⟨(R Z509 u66 66),Z1765,(R Z3015 u121 121),(R Z4059 u29 29)⟩,⟨(R u32 Z794 32),Z2043,Z3505,(R u32 Z794 32)⟩,⟨Z1076,Z2329,Z3831,Z1076⟩⟩,⟨⟨(R u65 Z238 65),(R Z1446 u96 96),Z2733,Z3994⟩,⟨(R u79 Z556 79),(R u98 Z1837 98),Z3112,Z4106⟩,⟨(R u82 Z903 82),Z2117,Z3641,(R u82 Z903 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2375,Z3875,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1512 32),Z2787,(R (R Z4018 u23 23) u29 29)⟩,⟨(R (R Z639 u15 15) u29 29),(R u34 Z1916 34),Z3209,(R Z4124 u109 109)⟩,⟨Z961,Z2205,Z3737,Z961⟩,⟨(R Z1232 u96 96),(R (R Z2484 u80 80) u128 128),Z3911,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1331 82),Z2624,Z3935⟩,⟨(R u65 Z437 65),(R u34 (R Z1729 u2 2) 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4044 u27 27)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z2008 u119 119),Z3339,Z4152⟩,⟨(R (R Z1044 u23 23) u29 29),Z2266,Z3803,(R (R Z1044 u23 23) u29 29)⟩⟩,⟨⟨Z159,(R u32 Z1406 32),Z2682,Z3955⟩,⟨Z516,Z1792,(R u127 Z3051 127),(R Z4064 u29 29)⟩,⟨Z830,Z2051,Z3555,Z830⟩,⟨(R u82 Z1109 82),Z2335,Z3839,(R u82 Z1109 82)⟩⟩,⟨⟨Z276,Z1481,(R Z2750 u119 119),(R Z3998 u109 109)⟩,⟨Z565,Z1852,(R Z3119 u128 128),Z4110⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),Z3683,(R u82 Z910 82)⟩,⟨Z1182,(R u127 (R u79 Z2418 79) 127),Z3881,Z1182⟩⟩,⟨⟨(R u79 Z343 79),Z1533,Z2799,(R (R Z4024 u23 23) u109 109)⟩,⟨Z650,(R u98 Z1936 98),(R Z3226 u128 128),(R Z4128 u109 109)⟩,⟨(R u18 Z972 18),Z2219,Z3756,(R u18 Z972 18)⟩,⟨(R (R Z1256 u27 27) u29 29),(R u57 Z2499 57),Z3916,(R (R Z1256 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1371,(R Z2643 u119 119),Z3941⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),(R u57 Z2966 57),(R Z4049 u27 27)⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),Z2013,Z3399,Z4157⟩,⟨Z1058,Z2271,Z3809,Z1058⟩⟩,⟨⟨Z194,Z1424,Z2697,Z3960⟩,⟨(R u79 Z543 79),(R Z1796 u97 97),(R Z3068 u121 121),Z4087⟩,⟨(R u18 (R u1 Z840 1) 18),Z2057,Z3615,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1119 82),Z2339,Z3858,(R u82 Z1119 82)⟩⟩,⟨⟨Z300,Z1492,Z2755,Z4005⟩,⟨(R Z612 u80 80),Z1867,(R u127 Z3152 127),Z4115⟩,⟨Z917,(R u98 Z2163 98),Z3716,Z917⟩,⟨Z1211,Z2435,(R Z3900 u23 23),Z1211⟩⟩,⟨⟨Z369,Z1545,Z2871,(R Z4028 u23 23)⟩,⟨(R Z669 u109 109),(R u98 Z1944 98),(R u127 Z3255 127),Z4134⟩,⟨(R u82 Z997 82),Z2224,Z3761,(R u82 Z997 82)⟩,⟨Z1273,(R u34 (R u18 Z2557 18) 34),Z3921,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u82 Z1316 82),(R u98 (R u82 Z2586 82) 98),Z3928⟩,⟨(R Z401 u80 80),(R u32 (R u31 Z1614 31) 32),Z2904,(R (R Z4034 u27 27) u29 29)⟩,⟨(R Z720 u80 80),(R (R Z1982 u47 47) u55 55),Z3319,Z4140⟩,⟨(R u82 Z1008 82),Z2232,Z3787,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1383,Z2655,Z3947⟩,⟨Z471,Z1751,Z3003,(R Z4056 u29 29)⟩,⟨(R u32 Z791 32),Z2021,Z3489,Z4164⟩,⟨Z1070,(R (R Z2299 u47 47) u61 61),Z3828,Z1070⟩⟩,⟨⟨(R u65 Z232 65),(R Z1441 u96 96),(R (R Z2722 u55 55) u61 61),(R Z3986 u29 29)⟩,⟨(R u79 Z551 79),(R u98 Z1828 98),(R (R Z3096 u59 59) u64 64),Z4103⟩,⟨(R u18 (R Z900 u2 2) 18),(R u57 Z2083 57),Z3632,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1161,Z2370,Z3868,Z1161⟩⟩,⟨⟨(R u79 Z331 79),(R Z1497 u95 95),Z2781,Z4014⟩,⟨Z618,(R (R Z1903 u97 97) u109 109),(R (R Z3198 u61 61) u64 64),Z4120⟩,⟨Z951,(R (R Z2193 u47 47) u59 59),Z3724,Z951⟩,⟨Z1224,Z2463,Z3907,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),(R (R Z2616 u55 55) u59 59),Z3932⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1668 1) 34),(R (R Z2910 u119 119) u128 128),(R (R Z4040 u27 27) u109 109)⟩,⟨(R u79 Z763 79),Z1999,Z3328,Z4144⟩,⟨(R u82 Z1012 82),Z2255,Z3799,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1392 u95 95),Z2679,Z3952⟩,⟨(R Z510 u66 66),Z1789,(R Z3016 u121 121),(R Z4060 u29 29)⟩,⟨Z795,Z2045,Z3506,Z795⟩,⟨(R u18 Z1083 18),Z2331,Z3833,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1478,(R Z2747 u119 119),Z3995⟩,⟨(R u79 Z557 79),(R u98 Z1839 98),Z3113,Z4107⟩,⟨(R u82 Z906 82),Z2140,Z3674,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2376 u109 109),Z3876,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1514 32),Z2788,(R Z4020 u23 23)⟩,⟨(R u79 Z645 79),(R u34 Z1917 34),Z3221,(R Z4125 u109 109)⟩,⟨Z962,Z2206,Z3738,Z962⟩,⟨(R Z1233 u96 96),(R (R Z2485 u80 80) u128 128),Z3912,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1332 82),Z2636,Z3936⟩,⟨(R u65 Z440 65),(R u98 Z1735 98),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4045 u27 27)⟩,⟨(R (R u79 Z772 79) u80 80),(R Z2009 u119 119),Z3341,Z4153⟩,⟨Z1051,Z2267,Z3805,Z1051⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1411 32),Z2690,Z3956⟩,⟨Z521,(R Z1793 u97 97),(R u127 Z3061 127),Z4079⟩,⟨(R u18 (R u1 Z833 1) 18),Z2052,Z3559,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1113 82),Z2336,Z3840,(R u82 Z1113 82)⟩⟩,⟨⟨Z281,Z1483,Z2751,Z4000⟩,⟨Z569,Z1854,(R Z3120 u128 128),Z4112⟩,⟨(R u82 Z912 82),(R u98 Z2157 98),Z3684,(R u82 Z912 82)⟩,⟨(R u32 Z1196 32),(R u127 Z2425 127),Z3895,(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z344 79),Z1534,Z2802,(R Z4025 u23 23)⟩,⟨Z652,(R u98 Z1937 98),(R Z3227 u128 128),(R Z4129 u109 109)⟩,⟨(R u18 Z974 18),Z2221,Z3758,(R u18 Z974 18)⟩,⟨Z1262,(R (R Z2538 u97 97) u121 121),Z3917,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1375,(R Z2645 u119 119),Z3942⟩,⟨(R u65 Z450 65),(R u98 Z1740 98),(R u57 Z2968 57),(R Z4051 u29 29)⟩,⟨(R (R u79 Z776 79) u95 95),Z2015,Z3439,Z4158⟩,⟨Z1063,Z2272,Z3816,Z1063⟩⟩,⟨⟨(R u1 Z206 1),Z1428,Z2699,(R Z3981 u23 23)⟩,⟨(R u79 Z544 79),Z1799,Z3071,Z4091⟩,⟨(R u82 (R u65 Z859 65) 82),Z2059,Z3617,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),Z2345,Z3860,(R u82 Z1120 82)⟩⟩,⟨⟨Z307,Z1493,Z2761,Z4006⟩,⟨(R Z613 u80 80),Z1868,(R u127 Z3154 127),Z4116⟩,⟨(R (R Z938 u23 23) u27 27),Z2170,Z3718,(R (R Z938 u23 23) u27 27)⟩,⟨Z1212,(R (R Z2456 u47 47) u64 64),(R Z3901 u27 27),Z1212⟩⟩,⟨⟨Z372,Z1546,(R (R Z2880 u55 55) u64 64),(R Z4029 u23 23)⟩,⟨Z671,(R u98 Z1948 98),(R u127 Z3258 127),Z4135⟩,⟨(R u82 Z998 82),Z2228,Z3762,(R u82 Z998 82)⟩,⟨(R Z1285 u121 121),(R u34 (R u18 Z2560 18) 34),(R Z3922 u23 23),(R Z1285 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u82 Z1319 82),(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z402,(R (R u32 Z1632 32) u64 64),(R (R Z2906 u119 119) u128 128),(R Z4036 u27 27)⟩,⟨(R Z721 u80 80),(R (R Z1983 u47 47) u55 55),Z3321,Z4141⟩,⟨(R u82 Z1009 82),Z2233,Z3789,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1388 u95 95),Z2656,Z3949⟩,⟨Z472,Z1763,Z3004,(R Z4057 u29 29)⟩,⟨Z792,Z2031,Z3496,Z4167⟩,⟨Z1072,(R (R Z2300 u47 47) u61 61),Z3829,Z1072⟩⟩,⟨⟨(R u65 Z233 65),(R Z1443 u96 96),(R (R Z2724 u55 55) u61 61),Z3991⟩,⟨Z554,(R u98 Z1829 98),Z3100,(R Z4104 u109 109)⟩,⟨(R u82 Z901 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3633,(R u82 Z901 82)⟩,⟨Z1167,Z2371,Z3873,Z1167⟩⟩,⟨⟨Z332,(R Z1499 u95 95),Z2782,Z4016⟩,⟨Z625,(R u34 Z1906 34),(R (R Z3200 u61 61) u64 64),Z4122⟩,⟨Z952,(R (R Z2195 u47 47) u59 59),Z3733,Z952⟩,⟨Z1227,Z2472,(R Z3908 u109 109),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1328 82),(R (R Z2619 u55 55) u59 59),Z3933⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1669 1) 34),(R Z2911 u128 128),(R Z4041 u27 27)⟩,⟨(R u79 Z765 79),Z2002,Z3333,Z4146⟩,⟨Z1021,Z2261,Z3800,Z1021⟩⟩,⟨⟨Z139,(R Z1393 u95 95),Z2680,Z3953⟩,⟨(R Z511 u66 66),Z1790,(R u127 Z3049 127),(R Z4061 u29 29)⟩,⟨(R u32 Z796 32),Z2046,Z3517,(R u32 Z796 32)⟩,⟨(R u82 Z1103 82),Z2332,Z3835,(R u82 Z1103 82)⟩⟩,⟨⟨Z244,Z1479,(R Z2748 u119 119),Z3996⟩,⟨Z558,(R u98 Z1840 98),Z3117,Z4108⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3680,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2377 u109 109),Z3877,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z341 79),(R u32 Z1516 32),Z2793,(R Z4022 u23 23)⟩,⟨(R u79 Z646 79),Z1929,(R Z3224 u128 128),(R Z4126 u109 109)⟩,⟨Z963,Z2214,Z3739,Z963⟩,⟨(R Z1234 u96 96),(R (R Z2486 u80 80) u128 128),Z3913,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1369,(R Z2641 u119 119),Z3938⟩,⟨(R u65 Z443 65),(R u98 Z1736 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4046 u27 27)⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R Z2010 u119 119),Z3384,Z4154⟩,⟨Z1053,Z2268,Z3806,Z1053⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1413 32),Z2691,Z3957⟩,⟨(R u79 Z539 79),(R Z1794 u97 97),(R u127 Z3062 127),Z4081⟩,⟨(R u18 (R u1 Z836 1) 18),Z2054,Z3613,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1114 82),Z2337,Z3841,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1490,(R Z2752 u119 119),Z4003⟩,⟨Z588,Z1855,Z3121,Z4113⟩,⟨(R u82 Z914 82),(R u98 Z2158 98),Z3686,(R u82 Z914 82)⟩,⟨(R u32 Z1199 32),(R u127 (R u79 Z2427 79) 127),Z3896,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z346 79),Z1535,Z2804,(R Z4026 u23 23)⟩,⟨(R u79 Z656 79),(R u98 Z1942 98),(R Z3229 u128 128),(R Z4131 u109 109)⟩,⟨(R u18 Z985 18),Z2222,Z3759,(R u18 Z985 18)⟩,⟨Z1264,(R (R Z2539 u97 97) u121 121),Z3918,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1376,(R Z2646 u119 119),(R Z3943 u23 23)⟩,⟨(R u65 Z452 65),(R u98 Z1742 98),(R u57 Z2969 57),(R Z4053 u29 29)⟩,⟨Z788,Z2018,Z3445,Z4160⟩,⟨Z1064,Z2273,Z3823,Z1064⟩⟩,⟨⟨(R u65 Z221 65),Z1429,Z2700,(R Z3982 u23 23)⟩,⟨Z546,(R u34 Z1815 34),Z3085,Z4093⟩,⟨(R u82 (R u65 Z862 65) 82),Z2060,Z3618,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1121 82),Z2367,Z3861,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R Z1494 u95 95),Z2762,Z4007⟩,⟨(R Z614 u80 80),Z1894,(R u127 Z3165 127),Z4117⟩,⟨Z948,Z2174,Z3719,Z948⟩,⟨Z1214,(R (R Z2458 u47 47) u64 64),(R Z3902 u29 29),Z1214⟩⟩,⟨⟨Z374,(R Z1547 u96 96),(R (R Z2883 u55 55) u64 64),(R Z4030 u23 23)⟩,⟨Z694,(R u98 Z1950 98),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128),Z4136⟩,⟨(R u82 Z999 82),Z2229,Z3763,(R u82 Z999 82)⟩,⟨(R Z1286 u121 121),(R u34 (R u18 Z2561 18) 34),(R Z3923 u27 27),(R Z1286 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1322 82),Z2594,(R Z3930 u109 109)⟩,⟨(R Z404 u80 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2907 u119 119) u128 128),(R Z4038 u27 27)⟩,⟨Z722,(R (R Z1984 u47 47) u55 55),Z3323,Z4142⟩,⟨(R u82 Z1010 82),Z2242,Z3791,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1389 u95 95),Z2673,Z3950⟩,⟨Z486,Z1764,(R Z3013 u121 121),(R Z4058 u29 29)⟩,⟨(R u32 Z793 32),Z2040,Z3500,(R u32 Z793 32)⟩,⟨Z1074,(R (R Z2302 u47 47) u61 61),Z3830,Z1074⟩⟩,⟨⟨(R u65 Z237 65),(R Z1445 u96 96),(R (R Z2726 u55 55) u61 61),Z3993⟩,⟨(R u79 Z555 79),(R u98 Z1836 98),Z3111,Z4105⟩,⟨(R u82 Z902 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3639,(R u82 Z902 82)⟩,⟨(R Z1176 u95 95),Z2374,Z3874,(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 Z334 79),Z1500,Z2783,(R (R Z4017 u23 23) u27 27)⟩,⟨Z627,(R u34 Z1910 34),(R (R Z3201 u61 61) u64 64),Z4123⟩,⟨Z960,(R (R Z2196 u47 47) u59 59),Z3735,Z960⟩,⟨(R Z1229 u96 96),(R Z2482 u128 128),Z3909,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R (R Z2620 u55 55) u59 59),Z3934⟩,⟨(R u65 Z434 65),(R u34 Z1714 34),(R u57 Z2920 57),(R Z4043 u27 27)⟩,⟨(R u79 Z768 79),(R Z2005 u119 119),Z3335,Z4150⟩,⟨Z1023,Z2262,Z3801,Z1023⟩⟩,⟨⟨Z146,Z1394,Z2681,Z3954⟩,⟨Z512,Z1791,(R u127 Z3050 127),(R Z4063 u29 29)⟩,⟨(R u32 Z797 32),Z2047,Z3553,(R u32 Z797 32)⟩,⟨(R u82 Z1107 82),Z2333,Z3837,(R u82 Z1107 82)⟩⟩,⟨⟨Z255,Z1480,(R Z2749 u119 119),(R Z3997 u109 109)⟩,⟨Z562,(R u98 Z1841 98),(R Z3118 u128 128),Z4109⟩,⟨(R u82 Z909 82),(R u98 Z2148 98),Z3682,(R u82 Z909 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u127 Z2416 127),Z3879,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z342,Z1532,Z2794,(R Z4023 u23 23)⟩,⟨(R u79 Z647 79),(R u98 Z1932 98),(R Z3225 u128 128),(R Z4127 u109 109)⟩,⟨Z966,Z2217,Z3741,Z966⟩,⟨Z1235,Z2488,Z3914,Z1235⟩⟩⟩,⟨⟨⟨Z88,Z1370,(R Z2642 u119 119),Z3939⟩,⟨(R u65 Z446 65),(R u98 Z1737 98),Z2965,(R Z4048 u27 27)⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z2011,Z3390,Z4156⟩,⟨Z1057,Z2270,Z3808,Z1057⟩⟩,⟨⟨(R Z193 u66 66),Z1423,Z2696,Z3959⟩,⟨Z541,(R Z1795 u97 97),(R u127 Z3063 127),Z4085⟩,⟨(R u18 (R u1 Z838 1) 18),Z2055,Z3614,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2338,Z3854,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1491,Z2753,Z4004⟩,⟨Z590,Z1866,(R Z3122 u128 128),(R Z4114 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2160 98),Z3710,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u32 Z1202 32),(R u127 (R u79 Z2428 79) 127),Z3899,(R u32 Z1202 32)⟩⟩,⟨⟨Z353,Z1536,Z2859,(R Z4027 u23 23)⟩,⟨(R u79 Z658 79),(R u98 Z1943 98),(R u127 Z3253 127),(R Z4132 u109 109)⟩,⟨(R u18 Z986 18),Z2223,Z3760,(R u18 Z986 18)⟩,⟨Z1267,(R u34 (R u18 Z2551 18) 34),Z3920,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1381,Z2647,(R Z3944 u27 27)⟩,⟨Z455,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u57 Z2971 57),(R Z4054 u29 29)⟩,⟨(R u32 Z789 32),Z2019,Z3458,Z4161⟩,⟨Z1065,Z2274,Z3826,Z1065⟩⟩,⟨⟨(R u65 Z225 65),Z1430,Z2706,(R Z3984 u27 27)⟩,⟨Z548,(R u98 Z1826 98),(R (R Z3092 u59 59) u64 64),Z4095⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,Z3619,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1156,Z2368,Z3862,Z1156⟩⟩,⟨⟨(R u79 Z328 79),(R Z1495 u95 95),Z2763,Z4008⟩,⟨Z615,(R (R Z1899 u97 97) u109 109),(R (R Z3175 u109 109) u121 121),Z4118⟩,⟨Z949,Z2185,Z3721,Z949⟩,⟨Z1215,(R (R Z2459 u47 47) u64 64),Z3904,Z1215⟩⟩,⟨⟨Z375,(R Z1552 u96 96),(R (R Z2884 u55 55) u64 64),(R Z4032 u23 23)⟩,⟨(R Z718 u80 80),Z1958,Z3317,Z4137⟩,⟨(R u82 Z1000 82),Z2230,Z3784,(R u82 Z1000 82)⟩,⟨Z1288,(R u98 (R u82 Z2577 82) 98),(R Z3924 u29 29),Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
