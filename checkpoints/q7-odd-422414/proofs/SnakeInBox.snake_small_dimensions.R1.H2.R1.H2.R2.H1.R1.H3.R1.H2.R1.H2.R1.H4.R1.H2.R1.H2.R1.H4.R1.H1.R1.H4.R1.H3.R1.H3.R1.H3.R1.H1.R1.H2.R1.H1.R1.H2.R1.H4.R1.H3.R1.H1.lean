import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2518805 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126455514972206) (lf 90119) (lf 90119)) (lf 129204361732267) (lf 101553310987325458780586000) (lf 25233784920)) (node (lf 1269911) (lf 3691421747) (lf 1777753) (lf 3359035)) (node (lf 14698127515) (lf 4094074909) (lf 123709890977949) (lf 3408231)) (node (lf 88521357631633) (lf 50033081294923) (lf 1044962122311188646) (lf 86871619387416))) (node (node (node (lf 2885902347) (lf 119859250413626) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 132505178546321) (lf 3260675)) (node (lf 1237015) (lf 12685058197) (lf 123709622509781) (lf 3227973)) (node (lf 8117288054694580748428) (lf 175925887369248) (lf 6376054815) (lf 3457393)) (node (lf 1482921) (lf 5436448843) (lf 1080992018976014504) (lf 10469269532))) (node (node (node (lf 25840603750407) (lf 126457662455886) (lf 25840603750407) (lf 25840603750407)) (lf 1360112928808026126) (lf 6241820755) (lf 3408159)) (node (lf 14429708439) (lf 101717107974297) (lf 52232909905995) (lf 3244369)) (node (lf 10551960965571011592206) (lf 56630687948871) (lf 15101304993) (lf 3187075)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 129207784521898) (lf 100066161770526))) (node (node (node (lf 114908697059469) (lf 15033213024) (lf 114908697059469) (lf 114908697059469)) (lf 7583703085) (lf 52232641470535) (lf 3440943)) (node (lf 7969822190145161576596) (lf 103916399583387) (lf 53332555817045) (lf 3490139)) (node (lf 2214846489) (lf 5973286983) (lf 1908965) (lf 85771570872336)) (node (lf 15637815465) (lf 114363102478478) (lf 62129454063665) (lf 14362001443)))) (node (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (lf 128654538801323) (lf 132505178595533) (lf 7315628093)) (node (lf 1728667) (lf 102816619602099) (lf 6510288983) (lf 3506491)) (node (lf 120409073901723) (lf 499741) (lf 123709890863261) (lf 3342697)) (node (lf 123705863954577) (lf 99739700883462732043010058) (lf 7584161895) (lf 102264782405656))) (node (node (node (lf 112710479126669) (lf 126456320278586) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 1728595) (lf 3416479)) (node (lf 47832447000599) (lf 30239992635415) (lf 119311441666201) (lf 3162439)) (node (lf 8117414157133615890572) (lf 811075) (lf 53332690051161) (lf 3359091)) (node (lf 1876149) (lf 7315529805) (lf 59930564976683) (lf 10469531676))) (node (node (node (lf 81605370723237347941498886) (lf 123159664394326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96768768688294) (lf 14295916693) (lf 3178789)) (node (lf 48930482233365) (lf 101717040758936) (lf 12765570287955624935450) (lf 3277139)) (node (lf 87421577519247) (lf 98531217785703672605851654) (lf 15101206689) (lf 3416479)) (node (lf 126455515512999) (lf 44535523106831) (lf 7315742765) (lf 117658348077086))) (node (node (node (lf 114910844559497) (lf 131956428636256) (lf 114910844559497) (lf 114910844559497)) (lf 91882494582086001678942224) (lf 12617996333166656897046) (lf 3162419)) (node (lf 1269787) (lf 103366643826842) (lf 6241869909) (lf 3318163)) (node (lf 6509830175) (lf 14027399367) (lf 57731273482311) (lf 100065222246416)) (node (lf 8560118009301034123400) (lf 53331750412365) (lf 1657386792259289136) (lf 15435874339)))) (node (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 114912858284177) (lf 208914457788476)) (node (lf 10537345173) (lf 102266796671155) (lf 6510288981) (lf 3408193)) (node (lf 85837127663781805736280076) (lf 103916332548252) (lf 6510338139) (lf 3457387)) (node (lf 123705863905425) (lf 129206509478091) (lf 7047274537) (lf 119856968712216))) (node (node (node (lf 1171471) (lf 14630469699) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 12470404365078758056002) (lf 3547567)) (node (lf 47832446984199) (lf 1396146124410372118) (lf 977398781112287384) (lf 3162443)) (node (lf 18144022421519) (lf 1745097) (lf 12986944728738600517712) (lf 3252619)) (node (lf 56628003282983) (lf 15906480331) (lf 1630362445917274154) (lf 123155772080156))) (node (node (node (lf 113811198828687) (lf 128657222615126) (lf 113811198828687) (lf 113811198828687)) (lf 1450033) (lf 14832803989) (lf 3326245)) (node (lf 101715094462601) (lf 33539064487963) (lf 121510733373595) (lf 3408215)) (node (lf 87971601760398) (lf 127008023060679) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 3288670217) (lf 12322848423588720590862) (lf 132507057873101) (lf 15369224222))) (node (node (node (lf 7674638247921714299016) (lf 15705350250) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 119311441649815) (lf 3391797)) (node (lf 32437673615371) (lf 1548349) (lf 53332555767837) (lf 3490145)) (node (lf 2214830097) (lf 14564335817) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 32438747488267) (lf 62128917192783) (lf 16175145137) (lf 102266258800686)))) (node (node (node (node (lf 109962438312073) (lf 128655075131446) (lf 109962438312073) (lf 109962438312073)) (lf 7315365933) (lf 132506252353741) (lf 3162371)) (node (lf 14295474325) (lf 1387141674136125460) (lf 53332287234073) (lf 3522881)) (node (lf 121508719763613) (lf 21475328048) (lf 6376087639) (lf 3285391)) (node (lf 417827) (lf 128656686547147) (lf 132506789404873) (lf 126454038577176))) (node (node (node (lf 43433863553039) (lf 119860592590926) (lf 43433863553039) (lf 43433863553039)) (lf 25841409253391) (lf 14698602707) (lf 3244315)) (node (lf 100615985504407) (lf 101167352135846) (lf 52233044189259) (lf 3359055)) (node (lf 10551681742394114621454) (lf 1876181) (lf 123709890961617) (lf 3449251)) (node (lf 56628003266567) (lf 14027432077) (lf 129758144512202) (lf 128653330300956))) (node (node (node (lf 927837191354318991) (lf 15369715802) (lf 927837191354318991) (lf 927837191354318991)) (lf 3288719377) (lf 48934106587207) (lf 3244331)) (node (lf 119309428072601) (lf 1414163272303001626) (lf 120960977617050) (lf 3342681)) (node (lf 18144022470673) (lf 126458200129735) (lf 827491) (lf 3473791)) (node (lf 11342766217) (lf 114912858267791) (lf 1080994217999302828) (lf 11677319203))) (node (node (node (lf 1237141) (lf 131956831289446) (lf 1237141) (lf 1237141)) (lf 1080961229026328744) (lf 118761685926038) (lf 3424567)) (node (lf 10671595675) (lf 499771) (lf 6241755165) (lf 3228003)) (node (lf 53328528744465) (lf 14564270217) (lf 127008828350631) (lf 126453501706256)) (node (lf 90067113590792198824411146) (lf 62127843418129) (lf 24831082546) (lf 119858445107246))))) (node (node (node (node (node (lf 1161964990027087878) (lf 128654538260526) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 129205167038635) (lf 101553901283135817486237712) (lf 3080296)) (node (lf 1466519) (lf 3959857203) (lf 53332287348821) (lf 3391803)) (node (lf 120409073885339) (lf 499765) (lf 121510733455517) (lf 3424615)) (node (lf 123705863954589) (lf 58829979639883) (lf 127558852591782) (lf 10200834072))) (node (node (node (lf 5033385995) (lf 123157785346106) (lf 5033385995) (lf 5033385995)) (lf 12685025453) (lf 132506252353681) (lf 3293443)) (node (lf 17044108140551) (lf 16443220149) (lf 119311441764505) (lf 3260741)) (node (lf 8117414157133615939732) (lf 581699) (lf 6375989279) (lf 3482023)) (node (lf 1876137) (lf 6241755211) (lf 1925227) (lf 95667980976156))) (node (node (node (lf 43432789794823) (lf 128656685744206) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510375) (lf 6241853525) (lf 3440927)) (node (lf 14429905047) (lf 101717107875993) (lf 50033349713947) (lf 3260753)) (node (lf 88521357615255) (lf 47834057990151) (lf 15101272273) (lf 3219847)) (node (lf 127005875314855) (lf 1695823) (lf 1941613) (lf 102265185058846))) (node (node (node (lf 97316511015049) (lf 15369764960) (lf 97316511015049) (lf 97316511015049)) (lf 3288670225) (lf 52232641470487) (lf 3457327)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 53332555817037) (lf 3244381)) (node (lf 53328528793625) (lf 5973352521) (lf 1941733) (lf 86871082516496)) (node (lf 12416524425) (lf 114363102445710) (lf 1657386792527921232) (lf 14630469667)))) (node (node (node (node (lf 4764852231) (lf 113261912113206) (lf 4764852231) (lf 4764852231)) (lf 128655344107691) (lf 114912858316945) (lf 25502253148)) (node (lf 1728691) (lf 12282405043) (lf 53332287348761) (lf 3522875)) (node (lf 14698373275) (lf 103916399665309) (lf 1008927827197329612) (lf 3359083)) (node (lf 88521223381137) (lf 99740291179273090748661770) (lf 62129454243913) (lf 10201096216))) (node (node (node (lf 112711552868493) (lf 128655343566906) (lf 112711552868493) (lf 112711552868493)) (lf 15906349229) (lf 5839167571) (lf 3449251)) (node (lf 30238650327047) (lf 170427993702438) (lf 123709622493337) (lf 3211591)) (node (lf 1302559) (lf 696397) (lf 53332555800657) (lf 3391859)) (node (lf 125356406571176) (lf 7315628109) (lf 58830516477995) (lf 113260167282716))) (node (node (node (lf 96217938927759) (lf 14362124374) (lf 96217938927759) (lf 96217938927759)) (lf 96768768688270) (lf 14832836821) (lf 3195173)) (node (lf 10330573015638421454868) (lf 101716906541208) (lf 12765570287405265141786) (lf 3293523)) (node (lf 720663361889681550) (lf 98531217821732469624815622) (lf 1013430876934635680) (lf 3441021)) (node (lf 126456052383911) (lf 43435743043599) (lf 7584194637) (lf 119857371365406))) (node (node (node (lf 114910844690577) (lf 15435874405) (lf 114910844690577) (lf 114910844690577)) (lf 97318524526737) (lf 12617996333166656798742) (lf 3277107)) (node (lf 32437673631771) (lf 103366643761306) (lf 6241869901) (lf 3375457)) (node (lf 18143888220177) (lf 14564270279) (lf 57731273482279) (lf 102264245534736)) (node (lf 1400875) (lf 62127843434573) (lf 16175177937) (lf 15704342563)))) (node (node (node (node (lf 92919001391241) (lf 12214640694) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 132506252353743) (lf 3129438)) (node (lf 12147957909) (lf 1482805) (lf 53332287332377) (lf 3440961)) (node (lf 103914386186389) (lf 103916332482716) (lf 6510338135) (lf 3539307)) (node (lf 1008894837687255184) (lf 129207314784459) (lf 7584161865) (lf 123155503644696))) (node (node (node (lf 43431850270727) (lf 1876035) (lf 43431850270727) (lf 43431850270727)) (lf 26941189349415) (lf 120410953392339) (lf 3383707)) (node (lf 10671562903) (lf 101717107957927) (lf 1008925627771322520) (lf 3244363)) (node (lf 52229017165847) (lf 1876169) (lf 12986944728738600517664) (lf 3375481)) (node (lf 56628540153895) (lf 13758980237) (lf 1630361895557480490) (lf 10469810204))) (node (node (node (lf 95668115996815) (lf 131955757547606) (lf 95668115996815) (lf 95668115996815)) (lf 3288719405) (lf 9003002018649834406036) (lf 3162407)) (node (lf 119307817394325) (lf 33539064422427) (lf 120410684874907) (lf 3424599)) (node (lf 87421510402190) (lf 127008023109831) (lf 15436906723) (lf 3383707)) (node (lf 7046832169) (lf 12322848423038629232654) (lf 132507057873069) (lf 126454441230366))) (node (node (node (lf 7674638256168252850316) (lf 16107044965) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 118211661586583) (lf 3522869)) (node (lf 50029859659787) (lf 4094124085) (lf 6510321741) (lf 3514795)) (node (lf 53328528777233) (lf 15638077641) (lf 1612345848116068390) (lf 123154966773776)) (node (lf 58827831894059) (lf 53331750412305) (lf 132506789224625) (lf 11677491246)))) (node (node (node (node (lf 1812062219) (lf 131953610063926) (lf 1812062219) (lf 1812062219)) (lf 7315234829) (lf 123709085556881) (lf 3187075)) (node (lf 99516339658901) (lf 12416622771) (lf 6510288921) (lf 3547567)) (node (lf 121506572181645) (lf 21475328032) (lf 6376087631) (lf 3375473)) (node (lf 811043) (lf 128657491853515) (lf 132506789404841) (lf 128653061865496))) (node (node (node (lf 25840603750411) (lf 123159127523406) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417126) (lf 119861130461395) (lf 3293467)) (node (lf 118208171548823) (lf 101167352135830) (lf 51133398278219) (lf 3457359)) (node (lf 10551960966121102983190) (lf 125358554317000) (lf 15101305049) (lf 3473785)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 129758144512170) (lf 131951865233436))) (node (node (node (lf 113261375897743) (lf 126458467762266) (lf 113261375897743) (lf 113261375897743)) (lf 7583703087) (lf 48934106587159) (lf 3309867)) (node (lf 119309428007049) (lf 1414163272302936090) (lf 120960977551514) (lf 3359067)) (node (lf 2214846493) (lf 126458200178887) (lf 860261) (lf 3506559)) (node (lf 15637749927) (lf 113813078204559) (lf 1974385) (lf 12214255651))) (node (node (node (lf 1269909) (lf 131957099724906) (lf 1269909) (lf 1269909)) (lf 1080961228892078224) (lf 972895731106496662) (lf 3473719)) (node (lf 102815008792731) (lf 4094124085) (lf 105180088500219139439820828) (lf 3309923)) (node (lf 6509830169) (lf 15638012041) (lf 127558852821190) (lf 128652524994576)) (node (lf 90068884478223274941366282) (lf 62128917192777) (lf 24830951474) (lf 123156980039726))))) (node (node (node (node (node (lf 1006706695) (lf 131953073193006) (lf 1006706695) (lf 1006706695)) (lf 129205167055019) (lf 101553901350691461164236816) (lf 3080280)) (node (lf 1728663) (lf 3959873587) (lf 5973401685) (lf 3440955)) (node (lf 12550660251) (lf 4094009373) (lf 121510733389981) (lf 3457383)) (node (lf 88521357598865) (lf 50033081278475) (lf 127008761233574) (lf 95667712540696))) (node (node (node (lf 5033517067) (lf 12483076154) (lf 5033517067) (lf 5033517067)) (lf 11879686285) (lf 8855378520966094717072) (lf 3326211)) (node (lf 30238650343447) (lf 9002857885867424759956) (lf 123709622509769) (lf 3293509)) (node (lf 8117414157133615939724) (lf 614467) (lf 105784551419033653416149022) (lf 3506545)) (node (lf 1482925) (lf 7315497035) (lf 59930565173323) (lf 100066027552796))) (node (node (node (lf 43433863536647) (lf 131955220676686) (lf 43433863536647) (lf 43433863536647)) (lf 97318524510351) (lf 14564368595) (lf 3490079)) (node (lf 118209782210711) (lf 101717040857256) (lf 12765570287955625001034) (lf 3162451)) (node (lf 88521357615247) (lf 56630151012359) (lf 123709622460577) (lf 3375485)) (node (lf 127005875364007) (lf 44535523139599) (lf 7584194667) (lf 10603749406))) (node (node (node (lf 114908697059465) (lf 126458870415456) (lf 114908697059465) (lf 114908697059465)) (lf 7583703081) (lf 47834326425623) (lf 3522863)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 6510321755) (lf 3162463)) (node (lf 2214846481) (lf 7047094345) (lf 2007269) (lf 9663963152)) (node (lf 15637881001) (lf 113813011087502) (lf 1657386792527921200) (lf 15033172003)))) (node (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 123709085573321) (lf 25502253116)) (node (lf 945853788618670228) (lf 12550840499) (lf 5973401673) (lf 3350935)) (node (lf 981886983952629915) (lf 103916399599773) (lf 995415378645057692) (lf 3391851)) (node (lf 123705863938201) (lf 99740291233316286277107722) (lf 62129454243881) (lf 113259898847256))) (node (node (node (lf 112161729937549) (lf 131953878499386) (lf 112161729937549) (lf 112161729937549)) (lf 15906218125) (lf 6107603027) (lf 3482023)) (node (lf 47830836371463) (lf 170427993702422) (lf 123709622395033) (lf 3293511)) (node (lf 18144022454295) (lf 11953940565911115726914) (lf 53332555800609) (lf 3424627)) (node (lf 1368103) (lf 14027432139) (lf 1630362445917470794) (lf 117658213859356))) (node (node (node (lf 113810124972175) (lf 15369683030) (lf 113810124972175) (lf 113810124972175)) (lf 96768768655502) (lf 14564368533) (lf 3227941)) (node (lf 10330573015638421454856) (lf 1531963) (lf 121510733439179) (lf 3342675)) (node (lf 87971601793174) (lf 118211393167559) (lf 1859683) (lf 3473789)) (node (lf 1384489) (lf 12322848423588720623686) (lf 7584194605) (lf 123155906297886))) (node (node (node (lf 6493974569610265067656) (lf 15436914790) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849709) (lf 12617996332616565440534) (lf 3309875)) (node (lf 50029859676187) (lf 846779546229620890) (lf 6241869853) (lf 3408225)) (node (lf 2214830105) (lf 15638012103) (lf 56631493189671) (lf 113259361976336)) (node (lf 32438747504683) (lf 53331750412361) (lf 16175177905) (lf 16107044899)))) (node (node (node (node (lf 110511187435657) (lf 15369420854) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 123709085573265) (lf 1974497)) (node (lf 14295441557) (lf 4094074931) (lf 5973385241) (lf 3473729)) (node (lf 121506572230797) (lf 103915929829532) (lf 6510338127) (lf 3244397)) (node (lf 319523) (lf 129207314800843) (lf 7584161833) (lf 10201374744))) (node (node (node (lf 25840603766799) (lf 16107044931) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349391) (lf 14430150867) (lf 3244303)) (node (lf 12282175639) (lf 101717107957911) (lf 1794139) (lf 3293515)) (node (lf 52229017165839) (lf 1745101) (lf 12986944728738600452128) (lf 3408249)) (node (lf 30239724199943) (lf 14832771277) (lf 130307900137643) (lf 15369207836))) (node (node (node (lf 113260302041231) (lf 123159932829786) (lf 113260302041231) (lf 113260302041231)) (lf 3288719401) (lf 1761367) (lf 3309863)) (node (lf 101715094446217) (lf 32439015923739) (lf 120960977617098) (lf 3490135)) (node (lf 1318945) (lf 117661570236615) (lf 15705342179) (lf 3408255)) (node (lf 11879653543) (lf 114912858300615) (lf 130307900154029) (lf 128653464518686))) (node (node (node (lf 7674638256168252850312) (lf 16108003440) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 118761685926086) (lf 3359031)) (node (lf 50031738740763) (lf 4094124077) (lf 53332555702301) (lf 3539297)) (node (lf 6509830173) (lf 14027399305) (lf 1612345298024710182) (lf 9664503824)) (node (lf 58827026554891) (lf 62127843434513) (lf 1085497268139327664) (lf 113261375242286)))) (node (node (node (node (lf 2885804043) (lf 113262180548666) (lf 2885804043) (lf 2885804043)) (lf 11879686315) (lf 132505178579089) (lf 3195139)) (node (lf 117108525703317) (lf 12685058227) (lf 5973286937) (lf 3178821)) (node (lf 121508719730829) (lf 175925887369248) (lf 6376087583) (lf 3408241)) (node (lf 10773348927599370633250) (lf 128657491869899) (lf 1080992019110461608) (lf 131951596797976))) (node (node (node (lf 43432789794827) (lf 13825253454) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417102) (lf 1744981) (lf 3391773)) (node (lf 118209782161559) (lf 101167352037526) (lf 51133398278171) (lf 3490127)) (node (lf 10551960966121102983182) (lf 1630279) (lf 15101305041) (lf 3506553)) (node (lf 88859811120682653817520134) (lf 14832738445) (lf 1062978719843958954) (lf 10603487262))) (node (node (node (lf 1187857) (lf 128657491050586) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 52232775721031) (lf 3326251)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 120410617757850) (lf 3391835)) (node (lf 53328528793629) (lf 1646665) (lf 893029) (lf 3539327)) (node (lf 12416589993) (lf 114363102478534) (lf 62129722695761) (lf 12482723875))) (node (node (lf 1466517) (lf 1466419) (lf 118761685827734) (lf 3506487)) (node (lf 120407194837147) (lf 4094124077) (lf 123709890978005) (lf 3342691)) (node (lf 6509830161) (lf 8560262142083443769480) (lf 127558852821158) (lf 131951059927056)) (node (lf 90068884532266470469812234) (lf 53331750363153) (lf 203416228479026) (lf 11677769774))))) (node (node (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 102266259734699) (lf 123709085573325) (lf 25233784920)) (node (lf 1466523) (lf 11289668611578937106466) (lf 53332287348809) (lf 3473723)) (node (lf 14698143899) (lf 499757) (lf 123709890928797) (lf 3211625)) (node (lf 123705863954585) (lf 58829979607051) (lf 1908841) (lf 100065759117336))) (node (node (node (lf 95118293082253) (lf 15369453626) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 8855446076609772716176) (lf 3350935)) (node (lf 47830836387863) (lf 1499191) (lf 123709622509721) (lf 3342661)) (node (lf 8117414155484147122316) (lf 680003) (lf 1843297) (lf 3539313)) (node (lf 1876141) (lf 6241787981) (lf 59930565173291) (lf 102265050841116))) (node (node (node (lf 43433863667727) (lf 119861129461846) (lf 43433863667727) (lf 43433863667727)) (lf 96218744414351) (lf 14832804051) (lf 3522847)) (node (lf 48930482233367) (lf 101717040857240) (lf 12765570287955625000986) (lf 3195219)) (node (lf 88521357582479) (lf 98530627489893313900199942) (lf 15101272225) (lf 3391869)) (node (lf 100067236446375) (lf 52232238784583) (lf 7315742797) (lf 113260301500446))) (node (node (node (lf 114908697043081) (lf 128657893703776) (lf 114908697043081) (lf 114908697043081)) (lf 7583703057) (lf 12617996333166656897094) (lf 3211569)) (node (lf 7969822190145161560200) (lf 103366643826858) (lf 53332555816989) (lf 3211615)) (node (lf 53328528793617) (lf 7047159881) (lf 1892455) (lf 95667175669776)) (node (lf 15637749897) (lf 1712209) (lf 1657386792527724592) (lf 1876003)))) (node (node (node (node (lf 4764917767) (lf 119858981978166) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 132505178595529) (lf 25502122044)) (node (lf 29139004497941) (lf 12550856883) (lf 5973401625) (lf 3375425)) (node (lf 1286173) (lf 103916332548268) (lf 1008927826794610844) (lf 3441003)) (node (lf 123705863938193) (lf 120410416455883) (lf 7047274569) (lf 117657945423896))) (node (node (node (lf 112161730035853) (lf 14362001475) (lf 112161730035853) (lf 112161730035853)) (lf 8707709976289488486540) (lf 6107619411) (lf 3514795)) (node (lf 47832447049751) (lf 170427993604118) (lf 1008925627905638600) (lf 3342663)) (node (lf 18144022454287) (lf 1679561) (lf 53332555735073) (lf 3539315)) (node (lf 30239724216359) (lf 14832738507) (lf 1630362445917470762) (lf 119857237147676))) (node (node (node (lf 113811198713999) (lf 126458199326806) (lf 113811198713999) (lf 113811198713999)) (lf 96218677297294) (lf 16443482325) (lf 3309861)) (node (lf 101715094462613) (lf 33539064487979) (lf 121510733439131) (lf 3359063)) (node (lf 87971601793166) (lf 127007486189767) (lf 7181492323) (lf 3539325)) (node (lf 3288670247) (lf 12322848423588720623630) (lf 110016382146554406048989228) (lf 10604027934))) (node (node (node (lf 7674566190327676371080) (lf 15704342629) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 119311441748167) (lf 3326259)) (node (lf 50031738724379) (lf 102816283967642) (lf 6510321749) (lf 3440993)) (node (lf 53328528777241) (lf 13490512009) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 58827026571307) (lf 62127843434569) (lf 16175145169) (lf 100067235512366)))) (node (node (node (node (lf 109962438246537) (lf 126456051843126) (lf 109962438246537) (lf 109962438246537)) (lf 7315267629) (lf 132505178595473) (lf 1966304)) (node (lf 12147990677) (lf 4094074901) (lf 6510288969) (lf 3506497)) (node (lf 103914654638229) (lf 4094042145) (lf 6510338079) (lf 3309933)) (node (lf 352291) (lf 119860593524939) (lf 108807456308923179341512744) (lf 15369175064))) (node (node (node (lf 43432789811215) (lf 117661569302606) (lf 43432789811215) (lf 43432789811215)) (lf 26941189316623) (lf 14698586323) (lf 3490073)) (node (lf 14429659287) (lf 101717107859607) (lf 52233044189267) (lf 3342667)) (node (lf 17044242358287) (lf 1876173) (lf 12986944728738332016672) (lf 3424633)) (node (lf 56628540203047) (lf 15906513101) (lf 129207851638955) (lf 126454307012636))) (node (node (node (lf 113261375783055) (lf 14630559834) (lf 113261375783055) (lf 113261375783055)) (lf 62125695688745) (lf 52232775721043) (lf 3162411)) (node (lf 119307280490633) (lf 1414163272303001642) (lf 990912328639266970) (lf 3539287)) (node (lf 18144022470681) (lf 126457663258823) (lf 1876069) (lf 3441023)) (node (lf 12416524455) (lf 114912858300559) (lf 1067481769849749676) (lf 131951999451166))) (node (node (node (lf 7674638256168252833928) (lf 128658296356966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 972895731106496662) (lf 3408183)) (node (lf 10404369013426366930954) (lf 4094124061) (lf 6510321693) (lf 3162467)) (node (lf 2214797329) (lf 15638143177) (lf 128108608413863) (lf 15369109520)) (node (lf 58827831861259) (lf 53331750395921) (lf 24831082578) (lf 117659421818926)))) (node (node (node (node (lf 5033287691) (lf 117660227125306) (lf 5033287691) (lf 5033287691)) (lf 12684992683) (lf 123709085524113) (lf 3227907)) (node (lf 954862087519273109) (lf 12685090997) (lf 103971162662587912732344344) (lf 3195205)) (node (lf 6936696433977169445004) (lf 21475229728) (lf 6376054863) (lf 3441009)) (node (lf 1417385) (lf 1679437) (lf 1049465172316979368) (lf 86871887822876))) (node (node (node (lf 43433863536651) (lf 15369617486) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899384334) (lf 5973385299) (lf 3359007)) (node (lf 12282224791) (lf 100617260679318) (lf 51133398212635) (lf 3211601)) (node (lf 10551960966121102950414) (lf 47834058006599) (lf 123709890896033) (lf 3539321)) (node (lf 100617059377319) (lf 15906480269) (lf 129758144315562) (lf 95668115193886))) (node (node (node (lf 97316511015053) (lf 131956025983066) (lf 97316511015053) (lf 97316511015053)) (lf 3288702993) (lf 52232775720983) (lf 3359023)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 1810525) (lf 3440987)) (node (lf 18144022437905) (lf 5436416071) (lf 1876195) (lf 83572547584016)) (node (lf 11879653513) (lf 936862535504150670) (lf 62129722695729) (lf 13825064995))) (node (node (lf 1728661) (lf 32439284441139) (lf 118211594469526) (lf 3522871)) (node (lf 12550643867) (lf 4094124061) (lf 123709890977997) (lf 3359079)) (node (lf 88521357631641) (lf 1663051) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 102816082665643) (lf 62128917192721) (lf 16443539636) (lf 15369355310))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f6133825b0ecd 0xf8243fc3710675 0x17a2440c3e506d2 0xd411e488390fa) (w 0x221e3a986fe910b 0x1a3c31fc7530c7d 0x1982445c13b1113 0x1624432488d8e72)) (q (w 0x224624d8798911f 0x1e72449c7530d1d 0x4ea44ac8690936 0x102c1f0489781ea) (w 0x1a6244dc04f1133 0x224443246998c62 0xc7c31786969123 0x3a4174489d8c8a))) (q (q (w 0x228639c8736913f 0x1ce438f48a38d26 0x99c18f48a58e6e 0x22a607a8822914f) (w 0x197a455c4a90675 0x1ce437748ad8ea6 0x22be29b86ef8e6e 0x145c29b48b18c0a)) (q (w 0x162430048b382d2 0x216c07a8828916b 0x22e631f86ea916f 0x22ee31987510c25) (w 0x1baa45ec7530e65 0x1d4c3a848bf8ea6 0x230e30986eb1183 0x15bc462c8870e65)))) (q (q (q (w 0x1a02463c589116a 0x228c18f48c98ea6 0x18b438248cb8c0a 0x1cca467c575119b) (w 0x234630988c19182 0x197a469c7330c05 0x22f433a465f9126 0x23561ca84d4917b)) (q (w 0x21fa46bc1db0b41 0x236e1f188d9875a 0x1d4446ec7530e35 0x102c208833a91bf) (w 0x238e318864691c3 0x93a472c1eb0b75 0x6dc11d48e7840a 0x23ae456871a91d3))) (q (q (w 0x1eea476c25b063d 0x184a477c85f09ce 0x18c43ae48f18eb6 0xf92323c6470c26) (w 0xbdc3dd48f3867a 0x23de040814e91eb 0xbdc3d748f982a2 0x8143e148fb8636)) (q (w 0x14412648fd8f7e 0x1444289884691ff 0x240e08384d89203 0x2404424851910a9) (w 0x241607a813c9203 0xae246dc8db07c9 0x70c2c1890783ca 0x220e2c488829213))))) (q (q (q (q (w 0x242e28885170f95 0x242c42a851d0f99 0x243e0f9823c921b 0x24460b481650ee5) (w 0x216a489c68f063d 0xf8a48ac84706a6 0x6240a84917882a 0x19a63a086689233)) (q (w 0x167a48dc0c502a5 0xc6248ec36d0aee 0x8ec32f891f85f2 0xbec306492184b6) (w 0x95c2ca85e49247 0xda41b8847c84af 0x1bfe46e86fe924b 0x249e30388a50bc9))) (q (q (w 0x24ae2e289298b12 0xda41ab84090675 0x227e178889e925b 0x8fa497c8c90d1d) (w 0x2362498c62d0cc6 0x1cc43504933888a 0x13ec19686e3126b 0x1b8e0e2857c89f7)) (q (w 0x24de18e8889027d 0x1bb63a387490dd9 0x1efc3fb80bb0299 0x2e405d880c9273) (w 0x1440a7493b829a 0x1fbc028880a927b 0x25063198744927f 0x1a5c4a1c6f30de1)))) (q (q (q (w 0x1aee39186ba928b 0x19e235ec6f30d79 0x1d2434849478c56 0x252e18e89498e8e) (w 0x1b6a4a6c5190f95 0x1d2434146db8ea6 0x20824a7c6410d07 0x1d124a8c0ff0202)) (q (w 0x189c35349538db6 0xcea4aac651065a 0xd4c1ee4957881a 0x255e27f895692b3) (w 0x22aa3abc7570c25 0x14441c48ab8946 0x147c423495b8ff2 0x18b4331495d8a36))) (q (q (w 0x24c6498869492bf 0x258628a851f1091 0x258e41d80510ff5 0x1fda4b2c55b0c05) (w 0x258c289883700a2 0x1fdc28987fa92c7 0x25a6203833a92cf 0x25ae3e38521106d)) (q (w 0x25ac291851f0f91 0x203428c880e92d7 0x218c288885892db 0x25c63a9867492df) (w 0x1a3a4b9c8a30c09 0x25de157897592e2 0x190c369c7390da5 0x25ee3a986ce92f3)))))) (q (q (q (q (q (w 0x251c321497d8e66 0x198c391875892ff 0x260611f86638c26 0xafa332c6310cc9) (w 0x12244064983838a 0x25ec37549859022 0x26263a48746930f 0xb62317c62f0c89)) (q (w 0x191634786330d02 0x224c3674681863a 0x262e42681aa8d9f 0x19424c6c69d0659) (w 0x17ea313c19d0c4e 0xb9a328c6290e56 0x7fc4c7c2eb010e 0x264e04284d89323))) (q (q (w 0x4144cac0b30299 0x148428987cc932f 0x266e46185349333 0x54a4cec9450639) (w 0x144c40f499f8212 0x10e423c49a19046 0x269610282489347 0x269e31986b907a1)) (q (w 0x8142df49a98d1e 0x269e4d386ea9357 0x19da4d6c05102a5 0xa1416c49af8d06) (w 0x26ce13e82e89363 0x5324dac9310639 0x26e605f89b7820e 0x1bac4ddc7530d71)))) (q (q (q (w 0x1b763a486dc937b 0x223433c49bf8da2 0x1efc29087f6911b 0x270e02983e29383) (w 0x27163e885211099 0x271e3fa85230f7d 0x211a4a6c94d0f91 0x25364a685210a3a)) (q (w 0x93a4e4c1c50b05 0x10bc42d49cb838a 0xc744498750939b 0x273e18488938c26) (w 0x15ca4e8c3090f45 0x227409f49d38b12 0x212428b87c8913b 0x145c3e949999332))) (q (q (w 0x153c3ea49d590ca 0x27662a7886693af 0x218a4edc9d70a2e 0x21524eec7d10a2e) (w 0x11e24efc7b101da 0x278e25189e1886a 0x4fa3adc6f30eb5 0xa3c15d46478c8e)) (q (w 0x1c824f3c0b513cb 0x12243fb49e98c5a 0x1ec4276885493d7 0x87c11585be93db) (w 0xcc419a842693df 0x1c2e3a9870a884f 0x7cc16d49f18e66 0x68416349f385fe))))) (q (q (q (q (w 0x1ccc30242c78592 0x27d612c831e8593 0x24c612c8931063d 0x1cb2475c8eb0bc9) (w 0x1a16342872d8e72 0x180a4fbc3ad0735 0x1d4c39449f993e2 0x5324fdc68f0ea7)) (q (w 0xb124fec0bb02fe 0xe624ffc19f034a 0x280626c84dd075e 0xa3c1744a0380a2) (w 0x6dc4988770940b 0x144441c895b009a 0xc6a503c0310a2a 0x282e3078a099292))) (q (q (w 0x283e27b8a0d8612 0x284640781b710b5 0x283a509c1b71261 0x1c2c3a24a0f82ea) (w 0x1c6a50bc5ad142b 0x1d2433b4a198ea6 0x25043944a1b8e56 0x53250ec60f1283)) (q (w 0x1ccc3034a1f81f2 0x288e46487329443 0x1cdc307862b0e95 0x175e2b185d68e6f) (w 0x289614d829f05d1 0x182c513c9890e69 0x191418d4a298c06 0x28ae177881e8c8b)))) (q (q (q (w 0x2152446c88d0481 0x1862516c83b0a36 0xc3248a2f8e82 0x7bc0fa8a31833a) (w 0x28d62c386029467 0x20743e1804d0ed5 0x28e624d8604946f 0xab251dc7490e55)) (q (w 0xab251ec5f91436 0x1ccc33b860508be 0x1ca439586330c52 0x18a645e860488bf) (w 0x17ec2318457055a 0x7cc120445f88be 0x1cac3a4870088c7 0xde61bc80168e03))) (q (q (w 0x197e11e865f0639 0xa394c25905f2 0xd6230cc61b0c32 0x262438e461b86d2) (w 0xabc45e86068e57 0xf9430d83e0917b 0x28fe10e820a8c37 0xab2520c4470a1d)) (q (w 0x18cc33a8a43850a 0xb6a319c31b0d1e 0x291618d8675925e 0x291e28a8a0f0f55) (w 0x292640885151015 0x28b428885151071 0x292e207833a945b 0x1a2a526c28505b9))))))) (q (q (q (q (q (q (w 0xe542dc46318c62 0x293e042814c8d17 0x154a528c1b70ae9 0x23243a245538abe) (w 0x19ea52ac2d914a7 0x2954307467b8c5a 0x27b43d882ff14ab 0x414411828501f2)) (q (w 0x117a52bc0e9121a 0x144c41b4a59850a 0x24041ca8a5b9076 0x237435c4a5d92c2) (w 0x18b631686948d73 0x237628a85170f8d 0x237441d85230f99 0x297e486839511bb))) (q (q (w 0x1c82530c2050495 0x26bc155462d8c5a 0x1e0428b87928e43 0x204428b87c094c7) (w 0x296e4b08a5a94cb 0x1372475c8eb0479 0xab2533c10b0872 0x11da534c31b12ea)) (q (w 0x1efa535c8ab016e 0x1362536c7fb0a2e 0x145c3ea4a6f8216 0x26bc16b4a7190ce) (w 0x1c46391871094e7 0x29342d987238d0e 0x92a53ac82303e6 0x92a53bc21f0446)))) (q (q (q (w 0x19ec3824a7983aa 0x1c162ba82ab0cf7 0x29ee2d8872305b5 0x16ba386c7490e19) (w 0x932391c2db0e46 0x18c416b4a7d84de 0x18ac33c82aa94ff 0x1444411462b84fa)) (q (w 0x41c08286799042 0x2194288885a9503 0x219c288885c9507 0x1b163a086c4950b) (w 0xcb42188a878d3a 0x1a743a086b09513 0x255a1c4c32d0712 0xe5426e46b189fa))) (q (q (w 0x201412c877c92af 0x2a3624786069517 0x2a3e118825b1515 0x1842545c87d1515) (w 0x15241f14a918b8a 0xd34250833a9527 0xd5a54ac47f08f2 0x2a5e23f847906d6)) (q (w 0x2a66252834d08f9 0x1c0a54dc5c50bcd 0x151c0a647038e72 0x7240eb82ba8e73) (w 0x2a7e1a983e4953b 0x1352550c4ff0675 0x112c19d4aa389fe 0xed44928479154b))))) (q (q (q (q (w 0x2a9e02883e0924b 0x1362554c34d07b9 0x41c0a94aab875e 0x2abe04084d8955b) (w 0x11f2558c1a504f5 0x129419d49339266 0x67c1654ab38942 0x2ade559847c956b)) (q (w 0x2a8255cc4470675 0x15040a64aa189fa 0x2af624786049577 0x53a55fc3d902a1) (w 0x26bc1564ac18a82 0x2b0e1ea8474935f 0x19ee2b9867b055d 0x1bfe2f486ff0ae5))) (q (q (w 0x16c250bca170c21 0x10344b44ac58e22 0x2b1e02883e492d3 0xafa564c1d70391) (w 0x2b2e0438a9d953a 0x2b3e05f8acd829a 0x2b4641f851b10b1 0x26be5268285135d)) (q (w 0xcb40018a2f0d39 0x28be13f8a308d3b 0x2b4e407851b1015 0x1e42391c1f30e45) (w 0x20da56ac78d0a36 0x2b5e4ae88390a32 0x2b66426851f107d 0x22d24aac9550339)))) (q (q (q (w 0x147c3b64a239446 0x147c3fb4adb8ede 0x147c4224add8fea 0x14644104adf90a6) (w 0x146442d4ae1903e 0x14643fc4ae3909e 0x14643c84ae58fee 0x146442f4ae78f1e)) (q (w 0x14543fd4ae990a6 0x26742994aeb8fea 0x1c963798724933b 0xf72576c187132d) (w 0xd43b44aef872a 0x2aae55584dc95e3 0xaea579c5790aa5 0x23043024af58516))) (q (q (w 0x230c29948c18c26 0x2be636e875495ef 0x139457dc613098a 0xe1434e4afd8a22) (w 0xda42c14aff8702 0xe6426a4b0186e6 0x2c16184831a9607 0xba24b9c9730635)) (q (w 0x10bc4064b078212 0x2c2e2e285ac9613 0x78c586c36f0031 0x11ac4c38536961f) (w 0xcb449a86c0930f 0x12ac19d49358802 0x3b42644b11895a 0x3ac09d4b138706)))))) (q (q (q (q (q (w 0x2c5e0c088f8962b 0x2c663af81590efd 0x11fa58dc01900ed 0x13942644b1d86a6) (w 0x29e653c824e963f 0x5a590c7550c25 0x1ada591c0e103c6 0xc1c586250d1a)) (q (w 0x2c960c281508717 0x2262378c7250de1 0x2fc0a94725871e 0x2ca60608152964f) (w 0xfec2f14b2b820e 0x3ec0a7458b8b16 0xab2596c04d0302 0x166c2be4b2f92fe))) (q (q (w 0xfb429b4b318386 0x2cd624d85329667 0x1e1259bc1d50391 0x1d6c36a4b3982c6) (w 0x2cee235875b8c26 0x2bda59ec4f715ed 0x1d243aa4b3f89ca 0x1d5630987478e8e)) (q (w 0x1a9c1964b418c16 0x2d0e3a2860c8d4f 0x5325a2c6ed0c15 0x22fc2984b4782aa) (w 0x1bcc36a47518ea2 0x184c3a386108dab 0x2cee0578b3a917f 0xb745a4c6310eb9)))) (q (q (q (w 0x22942f142dd8c26 0x5343df48a5916a 0x2d360aa814e9697 0x1d7433fc69b0cfd) (w 0x2a45a7c613055a 0x184c3a3860c96a3 0x178c37885308e8f 0x2d5617387f096a7)) (q (w 0x11d25abc67f0561 0x1343df4b5986ae 0x120423a4b5b8ece 0x2d7e1ac83dc96bb) (w 0x2d52468c8d11169 0x4ea5aac2f105f2 0x237c3094b61815e 0x2d8e0c8878491bf))) (q (q (w 0x1d9a5b2c5890add 0xdfc2e04b678322 0x1a86350832c96d3 0x161c5b5c3550af5) (w 0x15ec46b858496db 0x2dc59c87be91af 0xe4c5514b398182 0x2dbe07a84c89547)) (q (w 0x11d423f80bd0965 0x1a96352832c96e3 0x14ca5b9c16d0635 0x5f45ad4b7582ba) (w 0x2dc3c24b5b82d2 0x120424d847916ef 0x1d463a8861296f3 0x24e43df80f90f45))))) (q (q (q (q (w 0x11540aa816902ea 0x2dee4de85349273 0x14da543ca870659 0x1bcc37049a7934e) (w 0x2d265a486128dc3 0x20125bec0af0559 0x114a5bfc80111a2 0x12845ac4b81813a)) (q (w 0x16e2575caeb15ba 0x13ac3054b59872e 0x2d2416c4b838b96 0x2e16451831a9693) (w 0xf9c1fa8b670a95 0x235427e87fa96cf 0x2e1e3fb8ae50a26 0x2be63098af9098d))) (q (q (w 0x4f25c4c35308e9 0xcf41e84b8b806e 0x660ec8018971b 0x17fa48ec5611239) (w 0x15842ce45658aca 0x16862b085a08b3b 0x167a2ecc5630bb1 0x65c0fd459f8ac2)) (q (w 0x165e2ad859683f7 0xe321a5c3230695 0x65c0fe438d864a 0xa1e0cc828683fb) (w 0x10c22e7c55d0b9d 0x65c0fc4431864e 0x6f60ca81bc83f3 0xd220ddc1950375)))) (q (q (q (w 0xc8c1a343498646 0x15460cd8550868f 0x278a2ffc9631331 0x147444b4963816e) (w 0x278e2888b1e912f 0x242a1c5c3250715 0x65c519490b940e 0x261e2898986940f)) (q (w 0x2cfa192c32515fd 0x188c0014a338a22 0x189631280028c47 0xa30ec61d0005) (w 0x1884001461f8c3e 0x1886324819c8007 0x672324c64b0339 0x193c0ce464b8c9a))) (q (q (w 0x19363388298833b 0xcb214cc6730531 0x1a8c196464f8d3e 0x19c63738524865b) (w 0x184a292c6e50a49 0x1d6430946738eba 0x18f63a4863c8c27 0x18da326c7490c99)) (q (w 0x1a6c14c46378de6 0x1a6e3a086f68533 0x194a34fc7410d51 0x1d0432b46538e82) (w 0x14963a085248caf 0x1872351c7430d8d 0x1d0c324461d8e86 0x193e3a1864e8c93)))))))) (q (q (q (q (q (q (q (w 0x187a354c7310df1 0x1cc4325461f8e62 0x1a8639886a08c97 0xa361c7190d85) (w 0x1c6419640038e32 0x18ee374863a865b 0x1ad2356c6e90d59 0x1ba436546b58dd2)) (q (w 0x188e37486228d8f 0x1972352c6e90d49 0x1a34337465d8d1a 0x189634686248cdf) (w 0x15462ac83290aa1 0x24722aac55f0aa9 0x25842ff468d83b6 0x1b2e2908b608bff))) (q (q (w 0x1a92372c5211675 0x119c373c48d090a 0xf9c20d88828dd3 0x1bde19e83dc8de7) (w 0x132c236813707a5 0x184c36e86d30d76 0x234a37ccb210eae 0xbdc18d47199176)) (q (w 0x163c2c889548e63 0x1d0e0428a9c8e83 0xba43a4c21f0411 0x1d76044875985de) (w 0x131a48ec8bb0d1d 0x1d1436e860f113e 0x179a44fc8bb1642 0x25f4234496191be)))) (q (q (q (w 0xe3c5af497d8c0a 0x2c7e07d812295ff 0xf7259dc13d0f7d 0x2e243fa4b3f8736) (w 0x2c2c388861296c3 0x179a5c7c803100a 0xf9c20a8b9190fa 0x2e5605686249727)) (q (w 0xc725cbc3070c4d 0x235a5ccc87d13a2 0x1af42a683cd067a 0x2e6e3ff88f1171e) (w 0x2e761a1833f0d39 0x2e7e2ca859312a9 0x22fa589c4ed1625 0x22fe3d189d109da))) (q (q (w 0x21f45d0c91d063d 0x55445f8ba3831e 0x2db62a68b6c917f 0x2e960a680790241) (w 0x18325d3c6250df9 0x25643fa472b8e56 0x181a5d4c37f0706 0x160a451c31f1146)) (q (w 0x2eae19e8587035a 0x25825d6ca8b1741 0x40c3f849618b8a 0x2c1418d87a305f2) (w 0x1e8c07e87be975f 0x2ebe5d7816d02c2 0x3a45d8c42909b1 0x23c4317813a9767))))) (q (q (q (q (w 0x146c19284c8976b 0x2ee619e83cc976f 0x27445ddc7550c1d 0xcec28384df177b) (w 0x3043df4bbf8ffe 0x2b9428e8a951783 0x1fe42238bbf15d6 0x2bae3ff833b09fa)) (q (w 0x131a5e1c6990635 0x26fc2344bc592a6 0x10bc24780a7098e 0x2b9428d8b60978f) (w 0x170c5ac4b618ff2 0x25f6054897c9793 0x112c5758b61177d 0x1ffc19d84fd088e))) (q (q (w 0x2d8648e831a95d7 0xbfc0778bc50c1d 0x17dc2d2860a977f 0xf325e2c989098a) (w 0x17ea5e5c5e30d72 0x2c8444f8a3b04fa 0x11a4367831e913f 0x1e143df848f014e)) (q (w 0x63c0c6818310fa 0x2da45e546cf82aa 0x2d642e185d90442 0x20042a985890682) (w 0x1ba25b4c7f5100a 0x154446b86fb067a 0x28ec36a85f70a9a 0x1ba62b38b2111e2)))) (q (q (q (w 0x1efc3c280ed178d 0x5325e3c1890322 0x1d145c14bcb817e 0x1ffc5b488bb0dd2) (w 0x201425a87f30ffa 0x2da61f3842f0b46 0x15345c1c5c30b71 0x13142fb860b06fe)) (q (w 0x1a4436d87531312 0x59418f4bcd8d1e 0x2bb448f87f0979f 0x1efc18f81770f0a) (w 0x152c20a8767179e 0x2da420a887d123a 0x2da64028aeb0a96 0x2f1c5e6887d0639))) (q (q (w 0x1b3c3d189d109da 0x20142178b6902aa 0xc244a5860e96d3 0xc245dd4bc789da) (w 0x12ec5dc8474979b 0x2d543064bb98852 0x2d642e185d90442 0x17ec2fb827d0a9a)) (q (w 0x2e7c3014b55896a 0x182c18183070b96 0x1af45aa8bb90c1e 0x23c439987451476) (w 0x1ff43fa88bb1642 0xcec21e87d90fe6 0x152c1f388050ffe 0x2afc23e4b9f95d6)))))) (q (q (q (q (q (w 0x2f3e0b88bc6957f 0x17045e8c2210bb1 0xf542a98bd38b72 0x1efa5eac4751712) (w 0x59417887f1163e 0x247418f8319123e 0x2f3c3d18bd50892 0x2e7c20a876710fa)) (q (w 0x2bac3ff833b0a96 0x2c7e5b487f7100a 0x2da60aa84ed1419 0x5545b48ba30f45) (w 0x11f258fc805163e 0x2dac4004b698142 0x2e6e1c18b9a973f 0x16245c988010fea))) (q (q (w 0xf9c45d87190e36 0x20142e28aeb0a96 0x171445f8b1f1006 0x22fe4028b1f1006) (w 0x2b2258fc0a908d1 0x1fbc15d82bf11ae 0x2a419e827d0a9a 0x119c2fd85f70142)) (q (w 0x1ccc4bd875308d2 0x12ac3c284810c0a 0x22fc25087f7085e 0x181245fc7ff0676) (w 0xcfc19247378e6e 0x18025eac3431747 0x1c5a5b6c5f716da 0x8645ebc5cf0d4a)))) (q (q (q (w 0x1924383859697b3 0x2e9e5d385508e0f 0x136245fc615117d 0xe5426d4bdb886e) (w 0x22d44f88b0a97bb 0x24745d749f18a9e 0x2f86040847897bf 0x23025d6c1551759)) (q (w 0x235c2a685f708b2 0xf3419e83411002 0x1cb43ff84d506fe 0x10dc47886bd0eae) (w 0xf9c3ff833b0fea 0x235c2a7880097c7 0xf544018555171e 0x1ffc26a88d506fe))) (q (q (w 0x1ffc19d8be3086e 0x22fc3fc8aeb0a96 0x2f96557847897c7 0x6445d64be78866) (w 0x2eb626c8bdf0f0a 0x1d1e40185c50e8d 0x1fdc5f184371759 0x2bac3ff833b17ce)) (q (w 0x38a5d6c8bf0ff2 0x18545d64be3802e 0x1e145ef84d8975b 0x1fe45d684450956) (w 0x2bac3ff833b117e 0x2b940608478917f 0x10d43fc851d0f7e 0x61c2a54bad95ca))))) (q (q (q (q (w 0x27a45d78b930f0a 0x18343a7874d0d32 0x3f440189d10b8a 0x2b744e084d9170e) (w 0x18545f38805086e 0x240c4e04b87975a 0x2e1c250844515ca 0x2bac3ff833b117e)) (q (w 0x2b962768bbe917f 0x2bae2e685cb12a9 0x18325c3c55511ad 0xbe44b94b939312) (w 0x2ebe1848972975b 0x2efe31286af0691 0x2f9e1bf80e909b5 0x11e25e9c39517a5))) (q (q (w 0xbe44494be98852 0x2fb6276860e97d7 0x2fbe18f862d0bd1 0x2fc607684ed098d) (w 0xc7a3a1c08b0e85 0xf325f9c15510fa 0x63c5f949bb9376 0x2fd607489b297e7)) (q (w 0x2db25fbc72d0dbd 0x2dfc3ab872d1142 0x26760ba899c96db 0xd2a57dc38315f5) (w 0x6b42be434b8016 0x2fe61f8875096ff 0x1efa5fdc0bb08f1 0xf3c29a8bfb025e)))) (q (q (q (w 0x1af44a184290992 0x2c844788afb0dba 0x10a42624bfd8706 0x30060bd831a97ff) (w 0x180a601c9890c15 0x17143054c058b2a 0x302649c8784980f 0x2fe429a89eb0936)) (q (w 0x28450f4c0b87e2 0x24e43fb842f08d2 0x22cc0bd87bf0f0a 0xa5418d4c0d8a6e) (w 0x984132819d0bf6 0x14b45dc86a51226 0x303424089eb092e 0x138c27084e70f46))) (q (q (w 0x1af445d83f11816 0x1a6447889430daa 0x1f643ab872d0ce6 0x244a5dcc7fd0fe6) (w 0x1e8c3c2818b10fa 0x14d429b84e70936 0x23c44a18bb902aa 0x11d25dcc3f11176)) (q (w 0x303623e8c0b810a 0x2f62607c7150b9d 0x14d4305860f07d2 0x26243f987fd1272) (w 0x124424b89eb1642 0x189249cc49b0f0a 0xcf407983d30086 0x1fcc5fd84750f7e))))))) (q (q (q (q (q (q (w 0x2ff41f486a70fb2 0xe0c57d84c90852 0x124424d87851272 0x1ff424089eb092e) (w 0x1b8435e8bb90fe6 0x228430288f11286 0x15342fc49398eae 0x2ff60bd8c089773)) (q (w 0x15ea604c5510bf1 0x139449c4c118aaa 0xf3c1a583cc9273 0xe9c1d183cc8697) (w 0x305613e8bb89827 0x136260bca4f09b1 0x306e2148c198202 0x1d4c60ec4310bed))) (q (q (w 0x17441c985b8983f 0xf3400f838c9843 0xe8c2d64c2387a2 0x22843024c258756) (w 0x183c3768532984f 0x30a61428a548ddb 0x30725bcc43916f1 0x2de43fc4c2b950e)) (q (w 0x24e6460893913d6 0x15f20f4c01303d1 0x26725bcc58506da 0x13dc5ba499d85ee) (w 0x40c08487a30f7e 0x30b604484da96eb 0x30be27f83931546 0x1832618c0870575)))) (q (q (q (w 0x1b9c31385cb05fa 0x154414186fb0dfa 0xd0422c85f70bf6 0x1e145b383cd180a) (w 0x1fcc3fe8481091e 0x262435e88c10fb2 0x2c84478872d1142 0xdfc30a88050eae)) (q (w 0x168c3fb84d505fb 0x2eea619c9390ff6 0x137c28087a305fe 0x1fea61ac9390ff6) (w 0x136a61bc9390c2a 0x30d4619808905fa 0x168c3fb89390ff6 0x2004379854a85fb))) (q (q (w 0x27a45b686e90902 0x30dc40286cf0c26 0x1ff43ff88bf073e 0x24e43fd83c30fe6) (w 0x1fdc3fc842f0b46 0x1cb44c48b54873f 0xcbc30a87571642 0x1fe421783c3073e)) (q (w 0x1e8c49c87fb0fee 0x1fe42178ae5073f 0xb4430746cf8fee 0x1b744c485fb098e) (w 0x1ba63ab8b210e5a 0x1fe421786cf09be 0x183217ec7f705fa 0x20142e286cf85f2))))) (q (q (q (q (w 0x200c5908989186e 0x15ea17ec7f105fa 0x99448f4b6d867a 0x30d62ef86029867) (w 0x119a61cc34108cd 0x22c3ae4c3b8852 0x161c2c48b9e987b 0xe7a5cfc5550e32)) (q (w 0x10bc44f84df09da 0x22fc5cf8c2f0ff2 0x201417e87f70786 0xe7e49c87fb186e) (w 0xf325cfc4811181 0x1354460837f08b2 0x15ec2a685f70852 0xdcc1b488831002))) (q (q (w 0x24e43fd83e7083e 0x1af43ab872d0fee 0x30fe30989e911e2 0x6443d1887d139d) (w 0x2302620c155031a 0x30fc2a54c43891e 0x310c3c28c41173e 0x30fe49c87fb0fee)) (q (w 0x137c28089d10c1d 0x20145908989187e 0xe7c49c87fb186e 0x171420f8b90987f) (w 0x137c4018b670a96 0x1fe4217889f16aa 0x310c3c28c41187e 0xf0c1cf832f173e)))) (q (q (q (w 0xbf43fb89390ff6 0x2c844c487570e5a 0x30dc402861313d2 0x1e8c4e88b7285fb) (w 0x1e8c0b88b98873f 0xe7c5b14b558ece 0x227a1cfcbf316aa 0xdcc2a5489f885e)) (q (w 0x25ec61d4b5586ee 0xfac2e585e296c7 0x16e41db854a96cf 0x17dc3c2854d094e) (w 0x2a8c26d842917be 0x2dce3ab872d0726 0x10a42bd854d0bed 0xda444184751002))) (q (q (w 0x2d542a583e7083e 0xe7c5b988bf1566 0x184c34c872d13d2 0x185440286730eae) (w 0x24e43fd82fd0ffe 0x136c1bf834a9107 0x1fc40ce81030d5a 0x16242ca859307ce)) (q (w 0xbe44e883070606 0xe7c30687190a96 0x2e7c30a88050b8a 0x23c434c89890d7a) (w 0x220c40186731642 0xbf422a87d90ffa 0x2ef2356c9390ff6 0x1fec35684df0a02)))))) (q (q (q (q (q (w 0x12ec5db46ad9272 0x17dc019842d0986 0x15341e883cd0b26 0x21f42dc833d0bd2) (w 0xedc1d68c0d0ece 0x1fe43ec87fd0836 0xda4606403387ce 0x20045cd88028977)) (q (w 0x12ec45f86f30066 0x27a41cf854b07ce 0x1a6439686dd0d7a 0x2c844788613173e) (w 0x30dc40286730eae 0x1fe449c87fb05fa 0xd4460640338d5a 0xe7c2a98b58873f))) (q (q (w 0x27442e18509117e 0x301c307860b1006 0x20145908b9f1312 0x1ab401984df186e) (w 0x24e43fd82fd0786 0xbf60508be88067 0x17da356c37f09b5 0x1e407346f38aa2)) (q (w 0x13cc353488381ca 0x1414281833a9273 0x17041dd8bd096ab 0x10e426c4b738b72) (w 0x10a42fb4b9181fa 0x2e6e0e3857c9733 0x54c23e80311719 0x17462e885b8971b)))) (q (q (q (w 0x16e42e085d5040d 0x112c1da887e8bab 0x2ede61684d490ff 0xc725dec2f90635) (w 0xbc0384bd185f2 0x188432b81f897bf 0x1d5c39685f697d3 0x30ee01b889c986f)) (q (w 0xafa5c1c37f1705 0x31060618c3f851e 0x22fa621c01301c9 0xc92622c331066a) (w 0x10bc61c4c47885a 0xed419d475b8eb6 0x1bde1bf86f69873 0x53a5f6c2ff17d9))) (q (q (w 0x1312624c04d0302 0x25ec36d84670dee 0x31365b98bb69897 0x28409680e91695) (w 0x1b543708469098e 0xd4c2bd4b4b82aa 0x13459c8150989f 0x58c0bc87bf0ece)) (q (w 0x1340a74b3982aa 0xe26012838898a3 0x314e1ee836b16bd 0x2bda62ac44511a9) (w 0x2eda5a5c8f11696 0x10bc5a54c57871e 0x3a40838b3a9697 0xc4233842909ba))))) (q (q (q (q (w 0x2cee1ee83e1067a 0x81a62cc0c113c1 0x258c19d4c5b8442 0x9a4324866698bb) (w 0x19262458b1e84d3 0xba2333c3531819 0x2c5c3b34b1f8106 0x5a40be87a30f7e)) (q (w 0x266a58bcb5b02ea 0xe546264c5f87ce 0x31865aa84da989b 0x2f02631c2810bf1) (w 0x10a423f80a1027e 0x1bac47186db098a 0x1e1459c85330dea 0xdfc1c880311156))) (q (q (w 0x1ffc1a9895907c6 0x2ce624080330fea 0x11a4233800f0691 0x31961a68c0c9783) (w 0xf7262ac44b18a9 0x2ce43334c67869e 0x1d4259cc0330fea 0xcc3fa86670902)) (q (w 0x1fe459ccb3907ce 0x2ddc23e4c698ff6 0x1d445bbc4810936 0x31b62c4860298d7) (w 0x22ec39988051002 0xe442e84c6998d2 0x126c632878518ba 0x2ce42a98af70902)))) (q (q (q (w 0x1ffc3fc8c6917fa 0x17463fd80330fea 0xf9c1a98c6b0ff5 0x1fd42e8839512b2) (w 0x10e446a4b398066 0x884533820697fb 0x154c1ca85b90b82 0xcc3fa85d11672)) (q (w 0xe5461688d48ba3 0x2d6c4e886ec9673 0xf841a78b3916aa 0x2d2c3fc839507ba) (w 0x1fdc01987f50ffe 0x2d6c1f3875096b7 0x13745b182c88ea3 0xf74103833d0216))) (q (q (w 0x16e42e082210fee 0x16245a94b5b872a 0x2d6c1f385eb100a 0x1fe41ca85b90b86) (w 0x1d4440085531696 0x1fd42e887f713d6 0x2c722e8c7fb0066 0xcec0e384330186)) (q (w 0x199c4ac8377071e 0x2323a8c1db0ffe 0xf5426a4095812a 0x2dc436d8bfe9697) (w 0xe6c0e382c9066a 0x199c4ac8ba906ee 0x313c0ed8b771006 0x1fe43fd83530b0a))))))))) (q (q (q (q (q (q (q (q (w 0x17bc1b988d696a7 0x2d6c3a88b5296b7 0x1ffc1a98c4f0b0a 0x1fd458b8af696a7) (w 0x1fd45a989eb0066 0x17442aa87fb0066 0x2d6e32786aa96a7 0x10a45b1c0b708f1)) (q (w 0x126c3c285f71753 0x1d5c39688c10902 0x2ffc4f582c897ff 0x2d4c400854f1176) (w 0x17463fd85d11006 0x2d4e13082650c4d 0x2ffe2c881b30ae1 0x312a616c0af027d))) (q (q (w 0x2c1a44c4b885e 0x31ae1d78aa498d3 0x31be47886e10991 0x2262638c03107c1) (w 0xe441ee48998722 0x10262048a4a98e7 0x12ba525c39b12b1 0x225a257c32f066a)) (q (w 0x170c2fa4c75815e 0x2ae61d78ab898ef 0x1ba644f86e90fe1 0x16ca44fc66b050d) (w 0x1bc429b4c7983d6 0x161c3a883e70bc6 0x1bc61a98c4f0b0a 0x27a42d7858b0711)))) (q (q (q (w 0x2c843098b8f0e1a 0xcc3f987fd0a9e 0xe2640188050b8a 0x1b4c2358c690c8d) (w 0x7c09e458b8eae 0x2e3e0fb80f10b62 0x263434f8b950b15 0x13bc29583fb0d4e)) (q (w 0x122429b458b89e6 0x18041f388ae972b 0x2dde1a98b76915f 0x13943fc84df1671) (w 0xcc3fa87fb0ba2 0x1714378880098d3 0x31a440185550712 0x13cc27780330fea))) (q (q (w 0x1fec2e884e50ff2 0x199c40046f1900a 0x1bc42408bfd0712 0x1fe427984ef09be) (w 0x1fd43fd85d109ca 0x2dd45d846f18066 0x1a7c1a487f108ce 0x162c4c68001171e)) (q (w 0x1fcc3fe853707f6 0x13cc27784df0fb2 0x1fec2e884e50ff2 0x22ec37585c50066) (w 0x1c3447886d50c5e 0x200c1c489eb1642 0x201437887f71672 0x13bc26f80330fea))))) (q (q (q (q (w 0x174427287f909e6 0x22bc3a843898ff6 0xd4c62785850b0e 0x30741b28a8687f7) (w 0x1ccc51d85370c02 0x153c45d8b210dd6 0x1fcc3fe83fb1002 0x13943fc84f309de)) (q (w 0x1fdc40187fb0ba2 0x30aa1fdc0330fea 0x153c5908a3b092e 0x1fdc1fd8b771002) (w 0x13cc27787f30ffa 0x1fd43fd85d109ca 0x2f6a1fdc8030066 0xc419d813d01d2))) (q (q (w 0x1ffc2bd83e30b32 0xcf460d84668b17 0xf9c59d838f0b16 0x181439e89430a6e) (w 0x1fe427b87a309be 0x18fc01987f509ca 0x1fec2e882c912f6 0xe24634855507f6)) (q (w 0x18641b2898c8713 0x2b4232801d0ade 0x13640748bb5027a 0xdfc2d985f70852) (w 0x1c0c29b83e71676 0x18bc36a870d1476 0x23c459087570dd6 0xe24400854f1176)))) (q (q (q (w 0x137c3ec87f30ffa 0x13943fc84f309de 0xcc3fa87fb0ba2 0x31a42aa83fb1006) (w 0x15541fd845513d6 0x114a1c4c7fb18d2 0x2e443df43fb8aca 0x137c27b87a30712)) (q (w 0x1fec2e884e50ff2 0x1d745d687f088cb 0xb243a985fb04fa 0x136c1ca84d90852) (w 0x1fd43fc84df01fa 0x1e8c1c487bf0066 0x1fec2e884e509ee 0x1fec23287f70912))) (q (q (w 0x2240408b1c8713 0x162e240866688cb 0x17462bd837711ad 0x14dc30385e1063d) (w 0x22ec4a188a10d1e 0xe22378c8f10eae 0xcc3fa87fb162e 0x1cf621784688713)) (q (w 0x152a3a8c42f08cd 0x26fc236475d973e 0x15523ecc42f098a 0x1ba23f8c3dd0722) (w 0x22fc63287f7085e 0x2e7c2a584df0a12 0xcc3fa8c4512d2 0x1ba63fc83890ffe)))))) (q (q (q (q (q (w 0x2014374891d17e5 0x1d72374c3890c2a 0x25a445d868f17e6 0x1ffc01987f5188a) (w 0x14041c48615100a 0x2eea374c3890dd2 0x27443d187f909da 0x1d1c402475d8dd2)) (q (w 0x1e8e1a785528e8f 0x13fc1ee8b73117e 0x1d743a38b39072a 0x31144b4861513a2) (w 0x1ffc01987f50712 0x19bc35340338dd2 0x18c416d4389850e 0x1d1e33f82ae8dd3))) (q (q (w 0x5423aec0b902a1 0x7842d047f3809a 0xecc01647f586ee 0x1ffe05987868ffb) (w 0x20060b4817b0f82 0x203c26c84df15ed 0x20343c3848b1466 0x292404280c10166)) (q (w 0x20042938149009a 0x22be17588069007 0x2fec58448bf85e2 0x120436d84c70852) (w 0x27ae347831a93a3 0x287a4e8c0ef13a2 0x5a43d287c11002 0x22fa400c15502ea)))) (q (q (q (w 0x265245fc31d17a2 0x2a1e0bf8a1f81f2 0x11f2584c1eb0479 0x2c2445f4b17894e) (w 0x15a45fc6990cca 0x2cee02e82310786 0x5540bb87ff0299 0x5c43478bd08fff)) (q (w 0x1e944b688bb100e 0x2dd607c8107020a 0x136c26e8541149d 0x16242bd881696ef) (w 0x16b42f2854d0b0e 0xe541ed88190b8a 0x19cc4b68b7706fe 0x1ffc45f87130e4e))) (q (q (w 0xc430a881b16ea 0x2cec405825908aa 0x22fe45f86729677 0x200428982590062) (w 0x224a5c7cb3b1022 0x1e944038b9185ee 0x20045c780f9020a 0x96459d88110a26)) (q (w 0x22ec3a28bec9677 0x1e9440788070a3e 0x2e3e07c8107020a 0x6045cfcb3d0f49) (w 0x2004401814d1763 0x115430a8811130a 0x200e026880b0a3e 0x8f417881eb115d))))) (q (q (q (q (w 0x1a643328319123e 0x200c40d825b0ce6 0x134405851f171e 0x200e0188b3b0ed2) (w 0x22be1f988011161 0x99c5ba87ff1741 0x22bc40886151036 0x5341338b748fff)) (q (w 0x2cc30a81871036 0x147c22a87fe915f 0x123c45787868fff 0x24fc3ff8455130a) (w 0x200c3f7804b0ed2 0xbe417488068fff 0x41c45f480385e2 0x9640188a33101e))) (q (q (w 0x53407c87a4915f 0x137259dc15502e6 0x2dd621c847f07b6 0x22bc288880f020e) (w 0x8c402e80571676 0x22be3ff880d0182 0x2ec40a680f9173d 0x1da40268a491002)) (q (w 0x1ffc40680c1115e 0x96445f48af8a4e 0x14440aa80310ed2 0x2240a68439101e) (w 0x2034060848108f2 0x1e1a45fc8af0ffe 0x53445f81850936 0x22bc24084790112)))) (q (q (q (w 0x22be3ff880d0182 0x1e9421c8bcf101d 0x6240c184790ed2 0x22fe060814d0e72) (w 0x129c3c3816d178d 0x2243d2880f08f2 0x96c45f80f9020e 0x22bc40886151036)) (q (w 0x22be3ff880d0182 0x11fc240833d134d 0xbba4d3c51508f2 0x14544614a49840a) (w 0x14d2461c8af127e 0x10e440788c309ca 0x14541f98b3b134e 0x12c3b4893f0062))) (q (q (w 0x203445787ef0182 0x22fc40648c38ffe 0x185440d82670ffe 0x12c3b488c31022) (w 0x26a245fc8af0fde 0x11fc0b88bd1067a 0x2243d28ad3100e 0x22fc07c8107020a)) (q (w 0x185440d826707ea 0x1da406088c31022 0x1fbc49f804b00a2 0xc43ff880d115e) (w 0x22be17f86108fff 0x1fbc16d81eb0495 0xbdc0aa8bc2917f 0x5440c087a5100e))))))) (q (q (q (q (q (q (w 0x230e3b487ff0102 0x41446186f51669 0x41c407851109da 0x1e1c48c881102aa) (w 0x5440c087a5030a 0x230e3b487ff0102 0x24fe2888107101d 0x94412c8631117d)) (q (w 0xbdc299899d0dea 0x201c27682f713a2 0x4143d28193101e 0x3a43ff80f9020e) (w 0x24fc29388c300ba 0x2baa45fc7ff11f2 0x1e9249fc5930b2a 0x206c13380f9179e))) (q (q (w 0x22fc40888c30c2a 0x1e9245fc107101e 0x230c45f80f902e2 0x228455e880c917f) (w 0x61c3c383210d26 0x1da430a881b04ce 0x1e9418481550312 0x1ffc45f814f0306)) (q (w 0x1ffc45f81530182 0x1394481880e8643 0x214190881109be 0x230e3ff88bf02a6) (w 0x2032401c8bf1005 0x2cc06087870916 0x230c4018736933b 0x22fc0a98083133a)))) (q (q (q (w 0xc8619088110ffe 0x2bda316c62d1535 0xc0c18d47378936 0x94c12a86209007) (w 0x19d633a8bd0917f 0xbc430748c385f2 0x269e0798622933b 0x26a628485070675)) (q (w 0x6724e8c2f30635 0x226a59ac25304aa 0xa741774b3b8722 0x20540d54b8f85d6) (w 0x2ec630a8810973f 0x92a5e1c2f90c1d 0x8141754bed84e6 0x41c059815297e7))) (q (q (w 0x29e40e5824e97fb 0x30ae19087c09837 0x93a622cc2116e5 0x932634c24d147e) (w 0x7042be4c7b84e6 0x3ec0c1814e98fb 0x320602883e298ff 0x26fe26589bf08cd)) (q (w 0x17042dd83b1072d 0x321607f81229907 0x1bc03981df1619 0x321604b8c84961b) (w 0x15ca451c5891145 0x23162c48607118a 0x496092807b0251 0x922643c1db0395))))) (q (q (q (q (w 0x8a40164c898382 0xcea645c1210246 0x1d4c2fe4c8d869e 0x30a617f8c28991f) (w 0x22ac1c78bb709be 0x11e446e80e913ba 0x1ec44cc84390102 0x243408588230202)) (q (w 0x18bc63881389923 0xa1446e82d90d12 0xe3c5db887f05fe 0x20423c80e913ba) (w 0x1f344cc88dd0872 0x42c41181010f62 0x6b41274139921a 0xa1438281eb14da))) (q (q (w 0xf6c4ed89af14ea 0x31545db8a7106fe 0x55c09c833b0896 0x208c6488a63014a) (w 0x3a44ee87cd0f62 0x275423c81010216 0x11fc1a6833d08ca 0x237448684390102)) (q (w 0x29b209cca651332 0x1c140d681b718d2 0x20423f833d07b6 0x243426988dd1332) (w 0xb3452f8a710a9e 0x29bc3e14689850a 0x243426984d10d12 0x15542c246898a2e)))) (q (q (q (w 0x1a2423287d28e0b 0x1a2628b88dd1332 0x1e7a4d7c2f10639 0x24945a54c7182e6) (w 0x20426e4b4b88fe 0xcec2198b4b1923 0x27744cc88dd121a 0x11d443f8aae9927)) (q (w 0x23745a58c9307aa 0x26644ee833b0866 0x23742058411121a 0x2d2e04084d6955f) (w 0x266423c8c911219 0x324c22584d49927 0x324e4ee890d0676 0x1c8a64ac4d51219))) (q (q (w 0x42c3e189db05fe 0x17142d180e9121a 0x154c5b9472393aa 0x1e7c26e872314e2) (w 0x226c5368c9516aa 0x256448689dd1926 0x266446e8aaf0fae 0x2abc46e89991552)) (q (w 0x226e26e890c8e47 0x15bc12885870be9 0x257c46689db047a 0x168c0f989f30d0e) (w 0x154c2ea49f393aa 0xcec1dd89f314e2 0x1f0c3cf84d50896 0x204085810108f2)))))) (q (q (q (q (q (w 0x13c536889b01d2 0xf8419e834d0062 0x277421c872307ba 0x2abc46e8959121a) (w 0x283c3cf45d59332 0x1f3444dc1010e47 0x2d5439149f3921a 0xd344f987cd09b2)) (q (w 0x2374557843907c6 0x1c8e4ee890d1332 0xcec4f9c44b09b1 0x28e2554c38f141f) (w 0x6dc15789710e66 0x2aa41bb8c1113aa 0x13c5368a5f0f9a 0x298c23a80810142))) (q (q (w 0x29944ee838f14d6 0x1c8c1ed847f0186 0x24342ea89990872 0x30c4cc45d591ba) (w 0x11fc3448a650e47 0xc243cf46899332 0xbe417487c29473 0x1204344897305e2)) (q (w 0x11d44558a6302f2 0x17543b189dd1332 0x11fc04183dd0f9a 0x2432554c8dd1332) (w 0x1a2426c4aaf9696 0x2434554887f155e 0x266423a847f0f9a 0x21fc557468993ba)))) (q (q (q (w 0x1a241c78aa987ba 0x26644ee847508fe 0x25ca344c90d11ba 0x5cc08587c305fe) (w 0x1a241a68b550f3e 0x2774486899911ba 0x13742ea87630f9a 0x5ce4868481192a)) (q (w 0x5cc557cc9108f1 0x1e7a0b9c999121a 0x5e426f8b55141a 0xe3c19d896314c6) (w 0x24340b989dd069a 0x1d8c46e89990d12 0x13620b9c7cd0baa 0x24343e681731136))) (q (q (w 0x175614285f882e7 0xf72344ca190bc5 0x1c042fb489b881e 0x266421c81728e03) (w 0x21fc23a4173921a 0x22f250cc8d515de 0x15ec2c28587035a 0x12040508a190aaa)) (q (w 0xd4c5c4872314ca 0x266458e89dd121a 0x2aa423f48bd91ba 0x277446e899908ea) (w 0x7ac1248a6c9553 0x1c2c15785b3036e 0x181c39f87330cfe 0xddc2cf81db03c2))))) (q (q (q (q (w 0x167e24089d50b0e 0xab41428a6f1045 0x11fc3918a650142 0x112c0b98517121a) (w 0x18a25a5c99908ea 0x266423a8b4b0902 0x17d44f888689697 0xbbc10f82450bae)) (q (w 0xa14536882305d2 0x18a415782ad036e 0x236c46c80810106 0x27544ed859f1696) (w 0x120450c8a71117a 0x1c8c532837f0142 0x2374554838f08fe 0x27744cc8475121a))) (q (q (w 0x11e22cfc1730a2e 0x18a6041808713e6 0x3ac53a8c1b14d9 0x27544ed8a711046) (w 0xbbc53281730a2e 0xba412889ae91b3 0x3ac52649af849a 0x6dc53689af1046)) (q (w 0x18c43818575035a 0x16cc389870f0d32 0xdfc1ed88d903d6 0x1c8c0ab84dd14ca) (w 0x140c23c87b10102 0x5cc28b833d0896 0x22f44ea89db14e2 0x167c314896314c6)))) (q (q (q (w 0x1c3e4cc890d11ba 0x6b42ba88870591 0x23662408723857e 0x1364040813908f2) (w 0xcf448686290e1e 0x27544ed81730a2e 0x18a64cc859f117a 0x140c30782ff0f61)) (q (w 0x3154557470f89be 0x2664486862914be 0x311446a462991ba 0xcf439149af871e) (w 0x27542a989af13b6 0x120409c8087117a 0xe3c26e808108f2 0x167c1a686290676))) (q (q (w 0x23740b9851713ba 0x243421c8999121a 0x41c26e41399332 0x144516843902e7) (w 0x167e09c82310bfe 0xdac50783af1205 0x41c060847908fe 0x28b411885ff0872)) (q (w 0x167c431813900a2 0x7ac17b86748b3f 0x554126824f04a2 0x19d614e83148c53) (w 0x4e45168b2b14b5 0x9cc43447238b3e 0x4642d881930b8a 0x21426e84d906fe)))))))) (q (q (q (q (q (q (q (w 0x219c15781ad049a 0x29244b8870b03d6 0x9f434782ef05d2 0x2840aa8a690636) (w 0x208c08481530166 0xc8245ec1390b3e 0x4240a988bd017e 0x22f609c88230b3e)) (q (w 0x54a46ec0c10271 0x2404486c8dd1502 0x22f609c859f117a 0x243609c859f1219) (w 0x4244cccb1f02a5 0x22f4178890d1202 0x22f6411859f0272 0x53a486c977063d))) (q (q (w 0x167c45e81391502 0x136c2238c38917b 0x26be1b4897789ba 0x306c21385f31821) (w 0x1ae1f18a3f00d6 0x1ec415882ff14e5 0x7ac26c8b55050a 0x218c198806b0496)) (q (w 0x2040a780850142 0x31a40d680bf1022 0x22f416680c114ba 0x1ae09c859f0e46) (w 0x72c105c19f0415 0x3042213cc691836 0xf8c035833b06e6 0x2974213838f10c6)))) (q (q (q (w 0x22f416680bf0182 0x1ae09c859f0e46 0x262409c870f1205 0xcec14282b10cee) (w 0x6b4213806b069e 0x218c52e838f18d2 0x204404280c10142 0x1c8c45e82cd017e)) (q (w 0x21426e859f0272 0x167c09c8aad0102 0x11e419e88d880d7 0x153c043808908fe) (w 0xb342328a83084e 0x219c09c8153117a 0x167c391806b1202 0x19de4fb83e28be7))) (q (q (w 0x2314434470f958e 0x3640c9827311b3 0x11fc23c833d0902 0x2245418c1b0576) (w 0x1c8c23280f9010e 0x5440a9806b1202 0x167c09c824b035a 0x24ce49983e293ab)) (q (w 0x258c0c9841711b1 0x2366240833d035a 0x1dcc133888f0dfd 0x24b419d88691676) (w 0x17cc0a883e711b2 0x119454180f9035a 0x11fc1a6833d08f2 0x4e40a988630112))))) (q (q (q (q (w 0x1ac48087230b3e 0x6403881928dff 0xf841c888ab005e 0x11fc23c834d0dfe) (w 0x3e404482430402 0x17cc0a8815313aa 0x167c391806b1202 0x1ec22f9c13910c6)) (q (w 0x3a42f980f90c52 0x167c09c815302a2 0x1ac48080c1117a 0x2cac09c406b8272) (w 0x26da2f9ca2d0b3f 0x28b409c86ff8182 0x10e454b472394b6 0x23664508602917b))) (q (q (w 0x20da4dbc2111461 0x1ac28985150b3e 0x2d5426c459f945a 0x145441f8a2d148e) (w 0x10e423f847906d6 0x4e42cf8145028e 0x1ac2898515106e 0x4e22cfc723145a)) (q (w 0x276e51689d5820e 0xaf24eecaab141d 0x14459349f3838a 0x283e09c859f13ef) (w 0xbc417c82e9103d 0x29bc26f860e9433 0xa14348881f1312 0x55450c8a690636)))) (q (q (q (w 0x283c40680a1029e 0x1440a980850106 0x1ac28981390b3e 0x4e42cf80511656) (w 0x217a507c139020e 0x3640c988c504e6 0x21c60d824b0576 0x11fc19e84651506)) (q (w 0x6b404484790902 0x41441081510c52 0x144c42380f90f5e 0x3a40358511141e) (w 0x4e42cf805102a6 0xcd40d28bde947f 0x2c3c25982cb0326 0x291e15d81bf01b2))) (q (q (w 0x17d442f8a231499 0x203c2138c870b6a 0x28fc0f58243148e 0x208407481510c52) (w 0x11945418087020a 0xd341ea80f90f5e 0x22423c848108fe 0x4e42cf805102a6)) (q (w 0x144c2888a0f108e 0x105c42f424380d6 0x2a9c0a88193118a 0x90c5638915067a) (w 0x22423c848101f2 0x4e42cf805102a6 0x1ac2888513108e 0x16242f145b5941e)))))) (q (q (q (q (q (w 0x170c2f589e910be 0x154c52685b90d0e 0xf9c082882101d2 0x414028880f084e) (w 0x1a1e5638353154e 0x1a1c15d80d90b69 0x18a451f81ad03d6 0x21c04487af08f2)) (q (w 0x2084074815101f2 0x211c0288153020a 0x4e41218ac7122a 0x1ac2888a0f0a26) (w 0x283c42380c10b3e 0x4e403585130a22 0x304232814c80d7 0x90e4808a2d0272))) (q (q (w 0x15ec2c281db038d 0x16d614282aa8b3f 0x2ec5fd80890295 0x5ec3b88791009a) (w 0x22423c462982fa 0x242c06081508d0f 0x1dc423887f2918b 0x18a6462817d0c52)) (q (w 0x2ec462817b0f21 0x242e044847e918b 0x4e431488c5029a 0x2a0c42a8901145a) (w 0x31456646298486 0x90c480806b0272 0x2314314880e918b 0x23160f988668c53)))) (q (q (q (w 0x6b40db82bf1021 0xc7434788ad047e 0x1ec412c817105ee 0x2a0407c80870ee6) (w 0x5440a68031009a 0x4e41218a830182 0x14443fd8901145a 0xc72121c06b0c52)) (q (w 0x229a314c2f702e2 0x105c3b9491582ee 0x96c12c8869141f 0x28fe083814e9447) (w 0xbbc1ca88c51045 0x22b411e81eb09ba 0x1e4c0bb831f0d1e 0x5340598083010a))) (q (q (w 0x1dcc12c80310486 0x1ac3fd8139009a 0x4e40838139029e 0x275412148c58486) (w 0x1c8639082d893ab 0x276c523c0c10299 0x231609c88c514b6 0x276e2e08c5b0b71)) (q (w 0x27564ea814d0271 0x1612526c0c10f1d 0x7cc5154a5f86a6 0x1a3c456823d03d6) (w 0x9641ca831f10a2 0x2142ff876f09ba 0x2314289817b0182 0x524041804d0062))))) (q (q (q (q (w 0x52609c87230486 0x144c0a480b31499 0x5264ea8139118a 0x26840f982f71489) (w 0x17fe09c80e90212 0x1c8e1f289af07c1 0x90c09c8149147d 0x90e1a9859e8293)) (q (w 0x16fa462c3950b81 0x6c451849af8bd6 0x295c40849d58372 0x4e40a1806b153a) (w 0x13dc6144a2b8292 0x14443d7880f01d2 0x3e40438a9d1456 0x1ac08384651502))) (q (q (w 0x28ae0a481390286 0x17ea51fc54f0bed 0x154c2de4a45850a 0xc8c5ad834694af) (w 0x298e332823a868f 0x29963b985110ee1 0x1fee3fd85110ff1 0x28ac09c88dd02a5)) (q (w 0x1584627886c91bb 0x1ac3fd4a2b8abe 0x2a7c4998b1c8ff7 0x11bc46d493386a6) (w 0x15645184a69888a 0xd4c2c14a6d8652 0x20fc28a886294e3 0xddc1b6847c94e7)))) (q (q (q (w 0x29d62a989da86db 0x17622f9c8dd0be5 0x51c45e48dd8456 0x28b42f981490272) (w 0x11e41a889dc9503 0x2aa621c89dd88fe 0x5145168a731502 0x52409c85f3028e)) (q (w 0xc40aa8a12945b 0x13453287fb0292 0x284e09c85f3145a 0x5240a3814516e9) (w 0x29ce09c85f3145a 0xf6c4ed4a139426 0xa3c045855308fe 0x2a0c50987ff153a))) (q (q (w 0x28b40a4814700d6 0x2a062f98a730272 0xcec63985ef0c2d 0x199c2c1844506da) (w 0x51c5408353163a 0x25bc51681490272 0x1c121b6ca730be6 0x7cc39445ef86a6)) (q (w 0x1ffc54e828f0cf2 0x2a142f78a831426 0x29cc3fd8a6506da 0x51c018815500d6) (w 0x17cc516804d0292 0x12cc23c436d8272 0x10d422584788967 0x19e612c8bd08bdf))))))) (q (q (q (q (q (q (w 0x6b401881551261 0x29943fd814906da 0x4e42f98a2d009a 0x5140a38a2d16ea) (w 0x51e0a481390be6 0xdb60a3806b12cd 0x17ce083808502a5 0x1c8a394c2f11409)) (q (w 0x24023fdca5b14ba 0x1ffe0a38139020e 0x1fee0a387fb1201 0xae24b3c5db0c2d) (w 0x284e15e896f8106 0xaea513ca270c19 0xbba516c0850116 0x21a23a4c1090e92))) (q (q (w 0x259c0a388530a26 0x24340db886492cf 0x105c5aa819294cb 0x240452d8149081e) (w 0x103e4318967028e 0x2d5412c834f14c9 0x5240aa81930ee6 0xdb40a3890114b6)) (q (w 0x2ebc3d84a6590c6 0x103c1f18a650302 0x1e4c247808509b2 0x54c050814902aa) (w 0x144c40889010272 0x4e2207c14714b6 0x29960a3890117fa 0x54c53280bf081d)))) (q (q (q (w 0x123c465440f8272 0x5240aa879314cb 0x103c026877304b2 0x51c52d85130272) (w 0x117c4084a7386da 0x7ac177827d051e 0x5fc3d883090cbe 0x1dcc12c803114e6)) (q (w 0x144c09c840f009a 0x5541b6814714b6 0xeec5204a818292 0x29742df84db09ba) (w 0x2a044d081f310ce 0x1ec4184865f03d6 0x1dcc12c8a7302fe 0x4e42078031009a))) (q (q (w 0x144c1b6814902aa 0x103e0a38a5b1202 0x259c52e89af07c1 0x17fa4b3c14714b6) (w 0x1ec41b6814902aa 0x4e40a3890101fa 0x7ac51188c28bff 0x219c52e896707c2)) (q (w 0x51408489a10bfe 0x4e4289840f01d2 0x24041b6814902aa 0x25ca207c14714b6) (w 0x5540c2878f0936 0x9f43a482e88bff 0xc7c3478971055a 0x54c59380a1101a))))) (q (q (q (q (w 0xc243d6474982aa 0x1d222ffc1810bfe 0x22b411e80310ff6 0xbac0f5831f0d1e) (w 0x1ac17882f9103e 0x1dbc12c884d02aa 0x240442487ff0bfe 0x51c20781390292)) (q (w 0x14a44b9406b86da 0xc7434889890c1e 0x17fc3b7825900d6 0x55409c840f1092) (w 0x1ae0a3836d0292 0xb5a09cc1ad0475 0x24320a3c27f05f6 0x2b9c12c81498152))) (q (q (w 0x5540c481870ee2 0xbee28c894d00d6 0x3820a4c1770291 0x1ce21b6c0b30122) (w 0x2cc035836d01f2 0x8fc0188150881f 0xc2418e868f115a 0x2cc20787af02e2)) (q (w 0x14644a681490f22 0x23dc4a6414985f6 0x5243b8804d0fe6 0xbec28c8ad7129a) (w 0x96c30a8ae88293 0x5420a4c06b0292 0xf6447c42fb8102 0x1e42294cad7129a)))) (q (q (q (w 0xc2424787af06da 0x22842a183190c0e 0x17a4393871f0d32 0x253429485830b0e) (w 0x10543b8825d07ce 0x1ac2098ae90a32 0x6b40db8ae315ae 0x5dc47641498292)) (q (w 0x18a43d7840f15ce 0x263a1b6c25d129a 0x2b84178840f83d6 0x19941b68319047a) (w 0x96430a8ae90d32 0x1cfc302436d80d6 0xc4240836d0a53 0x2b5c47c804d0ee2))) (q (q (w 0x24fa2ffc519129a 0x183c3028303090a 0x1cfc3a786030c16 0x18541b684df15d2) (w 0x1343b885ff0a96 0x1ac0a488f90062 0x1f8c42b8ad7129a 0x25ca0a4c5191062)) (q (w 0x2b9c1b6c309091e 0x5540c181870f5e 0x14644a6806b0292 0xbdc12c89b48293) (w 0x5540c187710f5e 0x54c0a68031009a 0xaec147808715c2 0x253456b806b017e)))))) (q (q (q (w 0x1d26549806a8bff 0x203c50981ad0bfd 0x25320a4c5190292 0x5c449845ff817e) (w 0x3e43d782bf035a 0xc402680870ee2 0x25342ff8151029a 0x2b822ffc51915ae)) (q (w 0x2cc0a6810514b2 0x25b40a4894d058e 0x96453241498bfe 0x6240c3877115ce) (w 0x2534035814902aa 0x185403541498a32 0x17fe1b58358858f 0x257428c895b11f1))) (w 0xa4c149129a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(12,109962371203209),(25,11677712430),(53,1835103),(74,7859258829188887683222),(146,990895282853224588),(156,1360178899908419626),(163,1414162722278776874),(164,981902377249136727),(185,120410617757855),(206,14905419600110310195234),(221,10847144907794660253702),(222,10847144912192706764806),(244,70124486732194071539032209),(252,10994520702001000833034),(253,10994736874783114616842),(254,10994736881380184383498),(261,128655344099497),(289,8523413693780991590574),(299,1657386792527454249),(308,2271877479334687806636249575604240),(323,1378133375436881971),(332,1950091627557437460),(355,1974367),(356,3375192),(366,423370803921633306),(381,87971601801358),(382,118761684885527),(400,12215115830),(402,247615514018881117783834509318),(406,14794739153262386675778),(419,247614002861602096447494873094),(420,12027736546106405347334),(421,6775131975356348764950071230414920),(438,47830903529497),(444,119308287082633),(452,2028448957264014187374941544284211),(453,32039412254177977467748358),(454,12175328519691929477130),(463,127008090284233),(509,8117540287063797432468),(516,1085492868750647503),(519,12617998379),(531,8634112156677162000526),(536,1522266157846528083),(559,52232641241138),(561,11142315338119445266446),(562,127008023109787),(599,123159866687693),(601,67707778953249512037220502),(605,118761685917897),(637,2028478672963555933725056765018140),(658,117571578160276287869534238),(660,3539032),(680,194620672491619),(681,1884387),(682,1917155),(690,2007220),(709,127008023109721),(715,13282160193960348811304),(718,131957033582760),(719,1040455772025569454),(720,131957033337000),(730,170428262178854),(743,13429734148749316948012),(744,8855477612254001307846),(746,203416228290615),(747,130307833036972),(748,131957301805228),(759,121510465020054),(761,120410684514446),(767,126458401571015),(777,3473502),(780,1751936541212622854),(781,1035945575932575886),(782,1769950939722104838),(783,1787965338231586822),(784,14315123789751604543522),(785,1823994135250550790),(786,1842008533760032774),(787,15089887040847405711394),(788,1441184319573041169),(789,231459210584102),(790,1445717609974202416),(791,3514655),(792,3547451),(793,270248416926498838),(795,3514649),(797,3318043),(798,3416349),(799,3383583),(802,270248416590954522),(803,423355959239426062),(804,103366736668787293322403865),(805,14647165183078376472610),(806,1878034033519509524),(807,14499591248083033849922),(808,27985068082),(809,3186983),(811,3186987),(814,3350827),(815,2213825487468602064910),(817,2482270),(818,3547439),(819,127008090284239),(820,3186995),(823,3350835),(824,118478272524987259750563870),(825,3539038),(826,103915862720668),(827,8634058125027915120782),(828,1441184319505956881),(829,3837386676579804168214),(831,3547447),(832,2213875028714173235226),(833,3416379),(834,3039547),(835,118761685475478),(836,1670897591410032720),(837,1062978719844098255),(838,15637995687),(844,3547457),(845,3187043),(846,247613398103517356855681695750),(847,3187015),(848,14647165200672710262850),(849,3219795),(850,14942313105852063088706),(851,15052993570294320398402),(852,3252579),(854,120960977158219),(856,8412728729038447321295),(858,3318091),(860,3023183),(861,3481935),(862,3514703),(865,3285329),(866,3187027),(867,3318099),(869,10551929453568162258970),(871,25502253115),(873,3449175),(874,3514711),(877,3383643),(878,3416411),(880,3514715),(881,1044962122311065775),(882,396364600662482975),(883,14942313108601580388418),(884,1950091627960025114),(886,3579091739248066789408),(887,3088737),(888,508960090515767328),(889,1666526482799575122),(891,114363101438023),(892,232760233658150531925342208031),(895,120410952958111),(896,24092885074),(897,3449191),(898,128658364219558),(899,2271889873848535090615370251567138),(901,3383659),(902,3416427),(903,70730204160225930347012238),(904,3481963),(908,852062),(912,2213875031463086571546),(913,8412701699742960402574),(914,986402131606118542),(916,102816619380797),(917,24764055612),(918,3449203),(920,175925820129309),(923,436900847075721241),(924,1013429223841546390),(926,12617996334815991488534),(928,2129908054257763068531062230843426),(929,126457998663854),(931,238047958712342),(932,932353985322532959),(936,12617996334815991488582),(937,3383667),(938,3121246),(939,3440734),(940,1053945129088696474),(941,3800452667582825816143),(942,824246703410585742),(977,124808462934215),(1004,28413151371728747976245270),(1016,1022431478515605702),(1017,932333094467453073),(1018,131957033476273),(1022,111611974123661),(1024,100062068129825),(1025,21475270688),(1086,95667176218673),(1087,125359158403281),(1088,113813011112078),(1089,972878685320454280),(1090,11142049619144025038865),(1091,3383655),(1092,2629919),(1093,11843233051280771596310),(1094,1400645325454360590),(1095,1035951067181686880),(1096,1035951069798907993),(1097,51681073430560),(1098,1080987066072694873),(1099,10551947470165694996502),(1100,1058459725644046478),(1101,1085481323207401670),(1102,3468204076233776087054),(1103,1801471740409708595),(1104,3449209),(1105,508963388647669792),(1106,4169450606599632257104),(1107,175929444007953),(1108,8264979067335235330075),(1109,1026940026482163865),(1110,3383599),(1111,1711427238203187229),(1112,436900846807679008),(1113,1585320401054597151),(1114,206715770167384),(1115,8486484160886587252763),(1116,2892063),(1117,3383390),(1118,1035948325248549014),(1119,14315123789751940145186),(1120,770136),(1122,1058470171944542378),(1123,508963389319086150),(1124,3383611),(1125,5905973280),(1126,3481959),(1127,1914086473058533414),(1128,62129319952472),(1129,3375208),(1130,1058466873409683663),(1131,8855477612254001168582),(1132,3448936),(1133,8412692695292820635790),(1134,131957301805245),(1135,3022942),(1136,1026937277300465809),(1137,3547423),(1138,129758144512043),(1139,1058448728514674830),(1140,11142297321521979711530),(1141,34156139369233948128657422),(1142,175929444130848),(1143,8855419025868775497821),(1144,3506270),(1145,113813010628679),(1146,1080949679992578107),(1148,10738720910),(1149,11806898077660827050016),(1150,8670739917045080899614),(1151,932341891634348191),(1153,120960977617055),(1154,86441664500191847218667534),(1155,1049439330438029478),(1156,1040440377856114857),(1157,118210788810902),(1159,11142315338119512449038),(1160,123154966257695),(1161,27649245216),(1162,175929443950609),(1163,1013423728900579470),(1164,1013397337400287374),(1165,968374535870169230),(1166,2629726),(1167,21475319856),(1168,508939196640346150),(1169,208914457518133),(1170,8412710711340798976150),(1171,508966138500808752),(1172,508966138433699888),(1173,508965588677886000),(1174,8892366596800853450951),(1175,2629947),(1177,8523422700980246069390),(1178,2028478670243140771177216585777168),(1179,28411970586423007132172302),(1180,123314123386407214513717314),(1181,5903674260600472125494),(1182,932341340871843994),(1183,279807395981347102397873684514),(1184,3121523),(1185,3514721),(1186,2892097),(1187,3449143),(1188,3121473),(1189,209460992016416),(1190,119861130018911),(1191,2580767),(1192,86322065391674),(1193,3121499),(1194,2028448957264014187371642338213922),(1195,1058466323049865370),(1196,1040449725382910154),(1199,3481903),(1200,508965588073840688),(1201,14430150809),(1202,3080293),(1204,1026944424327389391),(1205,117661569892447),(1207,101167352037527),(1208,3383607),(1209,5906071584),(1210,2629943),(1211,8412701700842472407194),(1212,2810143),(1213,3383639),(1214,3468384250458863493145),(1215,2547999),(1216,423364756406321166),(1217,1040432131183337622),(1218,1008923976489705526),(1219,29319698144468883111936022),(1220,3416445),(1221,963869287847886934),(1222,14315123807345938333762),(1223,12617998506),(1224,103366643802285),(1225,120960977158295),(1226,87971601793177),(1227,102815075917977),(1228,846779544954421390),(1229,436900847076114464),(1230,25502916700),(1231,986391133402873998),(1233,120411020517526),(1234,1058448728581857446),(1235,122407096840658888262115334),(1236,1026944424931295389),(1237,1062978718233223343),(1238,932341340804694166),(1240,1414163272303042586),(1241,103366643630131),(1243,2028404386888390116774549011906566),(1244,120408805474463),(1245,15237433987234829779014),(1246,2892111),(1247,232760233695066539720165605402),(1248,963865988372881454),(1249,7674777888649368551568),(1250,125908443971679),(1251,927837191353917486),(1252,1044962120432017583),(1253,1040432130981970062),(1254,1035947767908458579),(1255,51680267993117),(1256,175925820301344),(1257,1612350795918393382),(1258,2089335797133173826439968243073034),(1259,1053929181136314398),(1260,1053965465020031072),(1261,1058470170803519662),(1262,69823878784448976383066262),(1263,8265123215508995563547),(1264,118761685950614),(1265,1558298803491651610),(1266,102816686727318),(1267,102816686727321),(1268,3481969),(1269,27649343520),(1270,1008926173768187997),(1271,129206173802669),(1272,508965588677886026),(1273,1040432681274695830),(1274,175925014822929),(1275,932345739924988058),(1276,2973800),(1277,3039553),(1278,968361341596418201),(1279,12416630957),(1280,1053962723422486682),(1281,70730241067212231190724751),(1282,103366643867802),(1283,264949393987766175309473579014),(1284,25568968736),(1285,6174507040),(1286,6174277661),(1287,8892339564757392293904),(1288,8486484158686758821927),(1289,12349530278),(1290,3121515),(1291,3984978658963636174908),(1292,963868187127627837),(1293,3039543),(1294,24898142268),(1295,87971601817753),(1296,27649704024),(1298,102816753819802),(1299,25300926524),(1300,7248609372),(1301,125908511481958),(1302,14161477815),(1303,16616688732438838669006218255830958086),(1304,247607957051759260403119505414),(1305,53332421574688),(1306,3080425),(1307,6862832853051513225232),(1308,86871888076830),(1309,3416435),(1310,53879761158166),(1311,203416832630866),(1313,170428262178838),(1314,203415154548791),(1315,118208238706842),(1316,1058448728716075162),(1317,70730683825120790760251596),(1318,716155913769762840),(1319,116009215451290),(1320,13208332681418425950255),(1321,3121467),(1322,414364155026751514),(1323,1062978720112394410),(1324,52232641273911),(1327,1040455773166624934),(1328,1058448728581857422),(1329,1950085030084952102),(1331,120410953302203),(1332,8412692696942356586638),(1333,8412683686993852940441),(1334,29922832695026113985986566),(1335,120960977617083),(1336,1044962121573064870),(1338,1058472369826775214),(1339,103915594293390),(1340,96218677321870),(1341,32644945066126123295129626),(1342,788222854663643278),(1343,1950091627960090666),(1347,10671595673),(1348,247615211861235712817831149634),(1349,131953073455153),(1350,206715166056473),(1351,131951059410991),(1352,1711429987989159996),(1354,68917073721256414755258518),(1355,1035946125889749142),(1356,1013428127551529110),(1357,1657386792460615728),(1358,1035928531555958934),(1359,1040449725315760270),(1360,1026944424931451080),(1361,1058469622188753101),(1362,1026942225639637192),(1363,936862535503962271),(1364,8523422703179806228630),(1365,120410617782426),(1368,1080963428250878096),(1369,1026944424662982860),(1370,101716906582168),(1371,8412728725738905714838),(1372,1026942225236975816),(1373,1013431422864801942),(1374,25233645593),(1375,65289927300507802853957782),(1376,1013431422864801934),(1377,7969961829225159319755),(1378,1914089222441615402),(1380,126456253759655),(1381,1035928531287367830),(1383,1035928531287408799),(1384,125908712800351),(1385,981897980679020598),(1386,981897978665754648),(1387,119861130412127),(1388,125908444364895),(1389,963883579619401744),(1390,963883581632667694),(1391,1080981572138434655),(1394,423388398255300637),(1395,981902376712265752),(1397,2292182186367447838471540521107490),(1398,123707608785049),(1399,1058466322915647686),(1400,6715263390866586460175),(1401,15235342503),(1402,101167352160406),(1403,436900847076180000),(1404,423388948615282714),(1405,3948026620722459328591),(1406,53332421525578),(1407,69521315265630145689002184),(1408,127007620407462),(1409,8634067138824709456076),(1410,21475098653),(1411,986391685037965471),(1412,1360181098931675150),(1413,1630365194696540234),(1414,62871485144761566481203340),(1416,1026944424662892697),(1417,104576031423285595509874717),(1418,86441664356061815668711446),(1419,1013428126947156118),(1420,5756068777307792465944),(1421,515043509127709532471063355532),(1422,1040449725517127830),(1423,103366643630231),(1424,3407966),(1425,534850549165912247018506551433),(1426,716156463458951310),(1427,100615985512590),(1428,118208171557006),(1429,120410952949902),(1430,932347937874485393),(1431,157783609982998),(1432,1085494518957400233),(1433,106389051217824415813804064),(1434,14905419600110645796898),(1435,126455716888743),(1436,129207382008015),(1437,1058459725644292241),(1438,436900846807285789),(1439,8634058125577939419334),(1440,7248527452),(1441,27649736764),(1442,23690313820),(1443,87421510402081),(1444,423371354281492506),(1446,87421510336545),(1447,51680737902614),(1448,423386197420032025),(1449,15089945614031377539106),(1450,1026942225773822109),(1451,1950088878576943126),(1452,8707921672962785788108),(1454,118211594469465),(1455,8486466158589753508040),(1456,6308724768),(1457,118761685926041),(1458,1612350795918622790),(1459,1657386792259280973),(1460,118761685827607),(1461,8560329705974331457736),(1462,127558852821063),(1463,104575551798932479471476767),(1464,67707778953249512037597367),(1465,1080993118353596618),(1467,1013430326238896282),(1468,127008761258150),(1469,12359755430232475697184),(1470,1396163716932059167),(1471,127558852821031),(1472,73752592536779443454320793),(1473,129207783759947),(1474,25300533280),(1475,8855491124702284939462),(1476,1040450275608510671),(1477,86441664446133808216096785),(1478,6774859662702258768415708425093199),(1479,102816485294234),(1480,423370803787333661),(1481,27985281084),(1482,12986944728738264907808),(1483,15089887045795744907298),(1484,24832008290),(1485,8560329705972183711912),(1486,2028456387322359838346025126608906),(1487,819754099772031030),(1488,6308626464),(1489,2028466291749552967052931537059846),(1490,8117288055794293751948),(1491,32040297801471359153422342),(1492,118761685459027),(1493,127000640020519),(1494,5906063392),(1495,5905842205),(1496,132503365746742),(1497,120960976576539),(1498,423355959239458838),(1499,14765744330),(1500,24832139314),(1501,6308986940),(1502,21475319840),(1503,252563344724350999822212349958),(1504,6937391252185562137352696987500616),(1505,25502122043),(1506,1032553831167950338314889551954),(1507,50031000551453),(1508,8670987648019868516461),(1509,100616052662426),(1510,6308986909),(1511,50031000526865),(1513,8855495625552529318092),(1514,247615514129584102423453556770),(1515,2271899778577775247328590166507564),(1516,2271899778577775247328590166507581),(1517,120960977641626),(1518,1058466873409659034),(1520,118761685926043),(1521,534850550051423518200377278608),(1522,990912329042026706),(1523,120960976511003),(1524,2028384577127457100133599765872650),(1525,51681006321696),(1526,1085463728873414798),(1527,508963937866612768),(1528,12765570287405264789533),(1529,1058449279075868826),(1530,103366642786331),(1531,3039579),(1532,4169401061505434845263),(1533,972895731106177177),(1535,1612345298024587305),(1536,175928370495513),(1537,27985281116),(1538,25233858601),(1539,208914793455708),(1540,1666526482799575090),(1541,118761685827735),(1542,14497276102),(1543,14610325769466728251436),(1544,128658431598790),(1545,12322848430735546228806),(1546,24832139443),(1547,990912325283471514),(1548,120960977617053),(1549,1035927981598785678),(1550,13652112885101229686868),(1551,15238532875440251125844),(1552,1085496717980950733),(1553,6775141880085588885621298107613254),(1554,1630361895557636173),(1555,3448920),(1557,12214255646),(1558,86441664482175249685929998),(1559,129207717552333),(1560,101167351947414),(1561,175929444229161),(1562,206715770216497),(1563,6577438802),(1565,28412671562697808095133713),(1566,128657021952174),(1567,102816619479190),(1568,118210050842790),(1569,65288783422205408773849233),(1571,247615513981987629636415406086),(1572,932332544577454225),(1573,1022601344229719503248131031127),(1574,1080993118353580239),(1575,1044962122311327951),(1576,932333094467485841),(1577,8486479672687237652682),(1578,1058466323519676623),(1579,120960977592525),(1580,118761685950623),(1582,1026938926232305817),(1583,941305654743367712),(1584,8412701696994047139994),(1585,203416228257845),(1586,118761685901513),(1587,1040445877025063113),(1588,1053944579131490446),(1589,1026942225639629000),(1590,25233858663),(1591,423388948615217178),(1592,5829873742162616893457),(1593,1058460275534569670),(1594,86441553801713007995387935),(1595,1085495067505197165),(1596,1630397080533745738),(1597,1085463728604979342),(1598,1044962122311000233),(1599,1013412731167154318),(1600,936862535235526815),(1601,1058470171877425322),(1602,8117414171978633576605),(1603,128108541165735),(1604,1040428282691272873),(1605,66498447071048940483936400),(1606,8523422699330979070151),(1607,227055728476210)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518805,get4 s2518805 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518805 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c3d7815506d9 0x5240c38ae70a32 0x228a0a4c94d00d6 0xec42e047fb891e) (w 0x96c47547ff8b76 0xe402387629147 0x1f1c01a876c9187 0x271c01948c39186)) (q (w 0x23de1a083d091d7 0x191a480c3f50bd1 0x2bc234490d808e 0x256e18487b09263) (w 0x1eea4aec0fb0299 0x259e41687d701d6 0xbaa4b6c5d30b75 0x23763ff85bb11ba))) (q (q (w 0xbe44d0ca7f0ce5 0x7e4311865a935f 0x209c57687d083f3 0x42417749b58356) (w 0x290608389949447 0x296e3e889910355 0x2a4252ec7d10355 0xc240b884ed1296)) (q (w 0x289e51386029297 0x2996059810502a5 0x29ce5fd80d902a1 0x29fe0a880510391) (w 0x2f2a540cb7906a9 0xb9a541c2bf010e 0x75c1244a85853e 0xcf42c24a9383ba)))) (q (q (q (w 0x7fc53b82ea955b 0x2a1614d8a84955f 0xffe1f983ff1089 0x542563c1051045) (w 0x2e45394acd830e 0x2b8641381aa94e7 0x1dfa571c1c500ad 0x126c3c84ae98936)) (q (w 0x2d2e1c183cc961f 0x291a5adc0f9148d 0x280c5954a47820a 0x280e10281090872) (w 0xbaa595c4350675 0x1d4c2fd4b758212 0x2f7e02b815297a3 0x2ff627284f70f5d))) (q (q (w 0x205a614c08305c9 0xee40174c398a9e 0x320a036c06d00ea 0x8142e04c45840a) (w 0xccc2b08b6a98b7 0x293c5004c838abe 0xcbc198850c9923 0x27b65fe89ec9927)) (q (w 0x13745fec08b05d1 0x25ec1644c958216 0x325e2e287d48593 0x326620d841f0675) (w 0x179264dc20112d9 0x327e12d8c9d8b12 0x2552650c01501bd 0xe0c3e54ca3874e))))) (q (q (q (q (w 0x329e1c184c8994b 0x1362210c4210675 0x1c042b74ca98206 0x32ae1ab8c0c8e03) (w 0x16ba656c3770b41 0x13943e54caf83e6 0x25f6247897c9963 0xf82659c6690c41)) (q (w 0x13c1f04cb5872a 0x6941894cb7882a 0x5ec5d043118622 0x153c46786128627) (w 0x31be0778c6e919f 0x1e4a65cc48f0f0d 0x1e3a65dc489091e 0x1e0265ec8490936))) (q (q (w 0x2fc5414cbf8936 0x32f665d8cbc9507 0xa624a0c9410c19 0xdd400b42998506) (w 0x104c21188c29983 0x7840ed824c9187 0x786082891a83b7 0x2206197839b1101)) (q (w 0x11a423583411399 0x137c26c89ec9987 0x1d8c0be87cc998b 0x26c07349119222) (w 0x3326023880a998f 0x2dda0a4c4550291 0x14745b74b77820e 0x32161858c8496df)))) (q (q (q (w 0x1cf2498c5211261 0x14745f8473d8a32 0x2e2e2918b8a97e3 0x12ea589c51b1625) (w 0x147448244bb86e2 0x30b62908c2c920b 0x1fca28bc51711e1 0x66c53647f38302)) (q (w 0x1d6e28d875a94db 0x32420fcc19703f1 0xcbc57f4c91820e 0x2bae2ae8aea95ff) (w 0x24fa4dfc519137d 0x6544ea493f8ab6 0x1d062ad874093ab 0x192237cc5230df1))) (q (q (w 0x14643a846498a26 0x2fe628a8bf88ea3 0x1c3a57dc51b15f5 0x99c4a5470f80a2) (w 0x1f6628c87d89297 0x122625c5191895 0xe6a024c61f0c6a 0xb243a8463589a2)) (q (w 0x332e26f84d88593 0x1c8a666c54f0ae1 0x15dc6434ccf872a 0x1d841f987aa8aef) (w 0xc40d6824c99a3 0x33561d6839699a7 0x1c141aa855516f1 0x335e10085548e0b)))))) (q (q (q (q (q (w 0x2f2a66cc29d0575 0x22041ac4cdb81f2 0x26fa387c70f1103 0x33761f0833d06fe) (w 0x337e2be8b790b41 0x338605f8c311795 0x5324a9c9530c1d 0x70c5094ce38172)) (q (w 0x339e10385ba99cb 0x20ea674c69b1811 0x26fa675c77307ea 0x12c48c49bf885e) (w 0x16ec3ff85d89233 0x2a06540858499db 0x2fc4d680bf1861 0x215439e88489863))) (q (q (w 0x33c61c185b299df 0x922679c205131d 0xec42eb4cf58402 0x2fc64a98bf099ef) (w 0xba2038c04f00e1 0x2f415d4cf98102 0x33f621785f699f7 0x6aa67fc5091565)) (q (w 0xa240d54d018abe 0x8461088be89a07 0x34160858bfd14dd 0x136a65cccb91019) (w 0x189c49c4d078206 0x11fc1b58aa49273 0x40c3cf4aa588f2 0x342e247873c9a13)))) (q (q (q (w 0x16ea686c6150f99 0xaea687cced044e 0x71415c4d118186 0x332e2148cca9a27) (w 0xaec15e81c31a05 0x345e1a087c69a2b 0x2bac49f848d0c01 0x2d941e385e29a33)) (q (w 0x1d143a6888713d2 0x17e21e3c5890c1a 0x2a4c68049419282 0xa144a04d1b950a) (w 0x25bc68a494185f2 0x34760e1857d03ca 0x347e47886bd07a5 0x23e40b8804d0ebd))) (q (q (w 0x1ac2a08309063a 0x1d3c34c825b1a43 0x2e22691c4df180e 0x1ac41ee8ab3099a) (w 0x1e3c3c8835309fe 0x1ac3cb85210a3a 0x2a7c3588ae69a4b 0x7ac2d8837f154e)) (q (w 0x14469082510496 0x1d143c286990e16 0x1e5c6038d230e9e 0x34943c0806b09be) (w 0x25a45254a9f8b8a 0x1404284850715ce 0x1e5c3cd8a9f0efe 0x2e245734a9f80d6))))) (q (q (q (q (w 0x25a4358887f088e 0x199a5c4c06b0f2e 0x25641d78d219566 0x348e5c4806b0f2e) (w 0x2bbc30a8a9f0f39 0x13f427f833b069e 0x1e5c5c48d2315ce 0xbc45ba4a9f80d6)) (q (w 0x8f4308878903d6 0x1c743328989121e 0x171412e85e50e4e 0x18543ce4b898b12) (w 0x1343c2875f1712 0x1e64035803100a2 0x1e6c3c785210f02 0x137c26883951582))) (q (q (w 0x14843c0806b153e 0x1e040358b770f1e 0xf7254fc78f0a42 0x2acc5bbc475099a) (w 0x13fc27e833b069a 0x2a7e3cb8a9f00d6 0xebc55c8a4d1549 0x9645e74b898f2e)) (q (w 0x17bc19d85090efe 0xd34026875f149a 0x2a9c1ee83e10f0a 0x14743c081490f2e) (w 0x1ac54f8ae70f22 0x2e245268a988bdf 0x1e0457381490bde 0x1ac54f87910a3a)))) (q (q (q (w 0x1aa2f7c06b0a7a 0x11cc55d4a9f8a7a 0x133c03585230f02 0x1e3428f878f15aa) (w 0x293423e44738bde 0x2b5427f8ab308e6 0x1e043c7806b0f2e 0x17bc3c6851f0a46)) (q (w 0x11cc526847888e7 0x13fc3c787811566 0x1e3456a851f0a46 0x11ce3cb806b0bde) (w 0x6aa2f7c4551499 0x20fc0d54a4d90e2 0x21040db880a9577 0x2e2607587ae95cf))) (q (q (w 0x216a53dc1f314f5 0x3d45c44bcf8a9e 0x6b40f582489713 0x2bc052878e9a47) (w 0x19ee0db867a9a4b 0x1ac41187370f11 0x3bc07a879e8e6f 0x146c28e87c69a4f)) (q (w 0x34ae07687a69a53 0x34943c380a71019 0x57c0b187729a5b 0x34c643181aa9a5f) (w 0x16c2699c86d0355 0x298c3394d3586fe 0xd0402383d294c7 0x34e605782ae9a6f))))))) (q (q (q (q (q (q (w 0x8fc11d801d136d 0x34ee0f5823a936f 0x17d269ec25b0639 0x58418d4d3f882e) (w 0x16ec2f68d0e9a83 0xb6401081fa8bdb 0xefc2ec4d0f85ae 0x3516023883a9a87)) (q (w 0x2272677c6d519dd 0x29126a3c259006a 0xe0c43b4a45885e 0x35261e883cf0682) (w 0x32ba6a5c1dd04f1 0x77c13c4d4d8b8a 0x1f4a6a7c07300de 0x2fc26a8c79902c2))) (q (q (w 0x11e25f8c30909da 0x2ad26a9c08b0106 0xfd44b04ab5834a 0x67c0d68cde9aab) (w 0x355e0f582070476 0x356630a8c9f10a5 0x170c2d285b910a1 0x1c622d2c37f0a9a)) (q (w 0x29045ac4d5b858e 0x357669f85f5083a 0xb1c6ae85c31681 0xf9c5bd83cc9abb) (w 0x169469f85f5106e 0x1f240b48b410b86 0xb1c428854d1aba 0x200a5bdc6151092)))) (q (q (q (w 0x13cc2968741123a 0xf9c4dd4d5d8922 0x34fc2fa868f106e 0x1eb42e185a5160a) (w 0x2dec0aa818b1682 0x1f844178cbd1aba 0x161c30a8849058e 0x356c46085a58ad2)) (q (w 0x1c5c2e749bb858e 0x1a941d48b408e2f 0x1a644018535033a 0x124447889430ce6) (w 0x1d043004b7b892e 0x9644dd876e9abb 0x356a4ddc25104a6 0x33cc40f4d5b8b22))) (q (q (w 0x18326afc2f105f2 0x200c0ce8217842e 0x183c279852d0d4a 0x19cc59086991312) (w 0x20bc6ad84970922 0x212416387e11096 0x21444dd87f71abe 0x1a924ddc8530c2a)) (q (w 0x85c6ae4d6189de 0x26ec16388c0842f 0x14b430749bb90a6 0x1a6418c4d5d863a) (w 0xb1c6af86731ac7 0x35964dd885310a2 0x180a6adcd5b10a5 0x2dec0be876f0b4a))))) (q (q (q (q (w 0xc1c0ce86a509e6 0x26244508d5d0606 0x19cc59087570d32 0xb1c3f0884b105e) (w 0x125c2488d5b1376 0x169642986151092 0x180a5bdc303172d 0x7ac11d8b978ad6)) (q (w 0x21442a685a50bda 0x2284309895f1376 0x1fdc42982c70eae 0x214c16388c11aca) (w 0x26ee46c86928b4b 0x106c57f4d5b8632 0x25ac0b28bd30ede 0x356a6aec7c9129a))) (q (q (w 0x23e26adc5a50b12 0x1f243b78d658096 0x359e0aa816902fa 0x1c626b4c5891375) (w 0x2c7c0a64d6b8b12 0x35746b6c0fb163f 0x159c18f81551ad6 0x207c2ed861705e2)) (q (w 0x35a418487ad05f2 0x21442a68d5b1ad3 0x5546b24d5b8b4a 0x1a6445d831b1aba) (w 0x185c301873f0e66 0x25aa6aec8510a9a 0x1dba6b2c94d189a 0x96c3fb82671aba)))) (q (q (q (w 0x16942b385db0b12 0x1fdc4288d5f1ab6 0x16962d28d5b04b6 0x16ec676822b131d) (w 0x12042a54d5b840a 0x7ac69a4d5d89be 0x35ae027824b07c2 0x5d43e48d6d0f59)) (q (w 0xc7c178815502d2 0x35b648f881f0632 0x170c3048c5f0be9 0x265c3e44609858e) (w 0x16962a785a498bf 0x24726b7c01d03f9 0x13bc3534d7180d6 0x7ac6764d7389e6))) (q (q (w 0x343e68782d7041a 0x7144b7c96f13e5 0x71405f82be9aeb 0x15341428d65101a) (w 0x9f430a85a5109e 0x1a3c4648d0f1176 0x21442a68231123e 0x16942a886fd0cba)) (q (w 0x35de40f82f90c2a 0x355e30a8d570b75 0x26246ab85c30c19 0x355e3478691115a) (w 0xbe46bb87f7123e 0x2144427854d103e 0x28d42be4d778b4a 0x7ac11d8d79835a)))))) (q (q (q (q (q (w 0x1694427854d0b76 0x1a4c450868f115a 0x95c5bd860c9af7 0x1f844258d7b0b86) (w 0x214c2d285510dfa 0x18546bb8d5b0fee 0x1a444c4854d10a2 0x8fa6bdc69513d2)) (q (w 0x19826b7c23b1ade 0x337c0d68d6f11b2 0xc1c31381cd0b2a 0x1fdc6bd83190606) (w 0x212c6bb82cd1ab6 0x2144427854d0fc2 0x16942a886fd0cba 0x2cca330c61510a6))) (q (q (w 0x13cc6b04b33892e 0x139452088469ac3 0x35de45d87450c1e 0x1a3c330806b1175) (w 0x5a462f878e9af7 0x35b262fc15502f6 0x198633088491af6 0x214c5a98c351245)) (q (w 0x1f844258d710c2a 0x19842d285510dfa 0x1a4c45086911312 0x356c12d87f69ae3) (w 0x125c2cb4d7b90a6 0xb1c48e4d7d8c06 0x21443308d7b1aff 0x35c66b8881f0a9a)))) (q (q (q (w 0x15f413e89071019 0x18c40e08d0f028e 0x7ac100873f1316 0x170c2ef85bb0c06) (w 0x1974428884f0a9a 0x1fdc2d285510dfa 0x2032483c29310a6 0x18c43718d0f04fe)) (q (w 0x248c513874f0b0e 0x212c4298b53120e 0x2144427854d0fc2 0x1bf433082f90cba) (w 0x9fe3fb85a50aa2 0x2124483cd670635 0xbe43fb827f0c2a 0x35dc3e4427f9ae2))) (q (q (w 0x212460081690f1e 0x200c30a82c702aa 0x9fc12d88bf10a6 0x1a6c3f0884b05f2) (w 0x35c433085a50aa2 0x1fdc6af831a84ff 0x212462f8803117e 0x9fc40f8d7b0c2a)) (q (w 0x15343f0884b1ae2 0x16942a8869b10a2 0x1714306427f8cc2 0x22ec16388530cc3) (w 0x1a444c482f90d37 0x1a6a491c27f0d1e 0x9fc34786911312 0x25444d985fa8d37))))) (q (q (q (q (w 0xe9c35384e90882 0x164c2ca8627180e 0x26ce2e28a9b0bca 0xe8c22185930d4d) (w 0x301c2d886050c06 0x26cc5a9898f03d6 0x1eb46bf88530b8a 0xbc41818309060e)) (q (w 0x27a4491881f0d36 0x1c2c3a989891142 0x1a3c34886930d2a 0x9fc3f0884b105e) (w 0x922491c91f0d37 0x2032105ccdf0416 0x82c0d681c50b6a 0x1fdc330874f0cfe))) (q (q (w 0x214c491825104b6 0x168c2d2884f0a9a 0x82e40f82f904fe 0x125c45983650c01) (w 0x2cd449d8d610f92 0x212c4178283050a 0x9643b7818b0fc2 0x241c3fb84f70f5a)) (q (w 0x1ccc31882db01d2 0x22ec33989af0dd6 0x9fc306860f0b4e 0x30043c7891f058e) (w 0xbe410586151092 0xb1c3aa869b103e 0x1a6c18c420b8416 0x337c0cf8d1c86cb)))) (q (q (q (w 0x24643e44755838a 0x6b415780a10266 0xc6c51385870afa 0x19fc45d8755101a) (w 0x1fdc3b7874f0e8a 0xd9412d82670cc2 0x213442986170b8a 0x82c2d2884f0a9a)) (q (w 0xc6a099c27f0d36 0x4cc30a884918be 0x127a099c20b0d36 0x203436c82af018e) (w 0x15f43718627035a 0x110c2c385930b2a 0x1f8442586050c06 0x22842d2884f0a9a))) (q (q (w 0x20bc4d9860b0e3e 0x171416687e11096 0xc7c42986170a4e 0xc0c18383090f5a) (w 0x9fc105813305e2 0x31e3a989710d36 0x140419d834f15ad 0x15ec2a585070a12)) (q (w 0x18141f385870902 0x27a44508a9b0bca 0x22ec063874d0e96 0x55442985c50c2e) (w 0x21342a6884f063e 0x9fc09983090f5a 0x3572063c69b0b4a 0x2a6c302860b07ce)))))))) (q (q (q (q (q (q (q (w 0x31c38d87330e8a 0x1a6c30b831f02aa 0x31e13f88530b8a 0x13ac1e181350a49) (w 0x6b43538b6b047e 0x15ec313862106d2 0x164c2ca854b0afa 0x180c24084430b0e)) (q (w 0x149c2a681550c0a 0x137c45d88ad0c2e 0x171406387f70c16 0x214c4d9871f1142) (w 0xc1c18487ad059a 0x82c09982f10606 0x1694427827f0ea6 0xc7c417884b0fc2))) (q (q (w 0x103c11d41358d36 0x17942c3857d035a 0x22b409a874d13d2 0x4cc178884f0a9a) (w 0x214c2e285a50416 0x4d606387f704fe 0x7ac274895105d5 0x6b41d3823b0d4e)) (q (w 0x1cbc2be860b0cca 0x26cc2c385930c4e 0x1d1454d85e504ae 0x31c3fb81350e36) (w 0x212c41788530b8a 0xb34427854d0fc2 0xc0c18383090f5a 0x9fc105813305e2)))) (q (q (q (w 0x35b442440c78b4a 0x1a6c0638615026b 0xd960258c7e818f 0x25341bf85011a0d) (w 0x103e38588bb0b62 0x152c1b4841506a9 0x12042c384df0af6 0x1d143028603180e)) (q (w 0x7ac1b2840f0e66 0x1fdc3b7898f031e 0x185c2e2825b04ce 0x1eb4427854d10a6) (w 0x9fc10582f10612 0x9fe09980c70b4a 0xba21b2c59b18f9 0x127e07f840f851a))) (q (q (w 0x7fc1b285259316 0x1694427854d131e 0x23043848d7c8d37 0x95445d86270e66) (w 0xb1c424869b0fee 0x31c13f85db0c2a 0xc0c18483070f5a 0x212c105813305e2)) (q (w 0x25ba063c5a50fc2 0x1b8c0e28cdf03ca 0x6ea105c54d0267 0x76c66f41bb801a) (w 0x794509427f8afa 0x2fa22d2c57d19be 0x2fc6b2469b804a 0x15c413e81ad057e))))) (q (q (q (q (w 0x232444388bb05ae 0x1b662dd81eb018e 0x1b643aac68f0631 0x357c099884f0b12) (w 0x22ce2ed8d5b103e 0x22cc2e1872b0bc9 0x4cc42785891abe 0x1354423472b8bb6)) (q (w 0x10a4260837f09be 0x262451f8b0b180e 0x1c7438c870b0ea6 0x21442e285e50e36) (w 0x213c2c480c70e56 0x51a260c5db0266 0x110c57585bb03d6 0x18142c985950b86))) (q (q (w 0x2284301860d0c1e 0x1a4434988c91312 0x357c40f83190d1e 0x176c3f0882f1ab6) (w 0x2e4c3484147901a 0x171417c891f0e3b 0x171438e83188e57 0x3ec081894c8e3b)) (q (w 0x22ec2d781eb05d6 0x1a6c2d748b38e16 0xba234dc5c51616 0x19fc155827d01fe) (w 0x15f40d6869b0e26 0x161c2c48595109e 0x1eb4459871b0bca 0xbc41818309060e)))) (q (q (q (w 0x1714395881f0e3a 0x1f84425814710a2 0x13044068231018e 0x1694636884e828f) (w 0x176c18c86931142 0x16ec0f5823b035a 0x355a260c8ad0b86 0x263c40f48c9859a)) (q (w 0x16ec676822b1192 0x16940d6823b03d6 0x1a544f48d59109e 0x130418c87f70bb6) (w 0x13063aa87f7115a 0x14964268d1d0a49 0x80c2928d69109d 0xc243d682f10b76))) (q (q (w 0x149626082f9103e 0x232607d8183163d 0x164c2ca8ca30bcd 0x1c6461b871b0882) (w 0x23246b288bb1682 0x207c3d685250b86 0xc0c17c8309060e 0x212c41784c105e2)) (q (w 0x185c2ed80c70fc2 0x33b2260c1470bb6 0x15f40cf81ad1a76 0x213c51a85259736) (w 0x16ec0f5823b036e 0x20343fb85db0b86 0x1492483c6931142 0x35642f2884f0b0e)))))) (q (q (q (q (q (w 0x176c34a89e9120e 0x40c5ee49078fee 0x248e4a6896b0a02 0x207c3d688c91176) (w 0xc6448f82f10612 0x1492483c8ad120e 0x161c2c4884f0cc6 0x1eb446489230c06)) (q (w 0x247c1788309103e 0x241c34787330632 0x176c42884c10c2e 0x1eb2260c1470fee) (w 0x1c7417883091166 0x31c3858d4d103e 0xa3c50c45258b8a 0xe9c35284e912a2))) (q (q (w 0x67440f87ad0c16 0xc0c17c8309060e 0x179412b85930cc2 0x149438d87451536) (w 0x1fdc3f0884b105e 0x149626085c5028e 0x2e6c0cf8209131d 0x17946ac8587109e)) (q (w 0xc243d688b30e36 0x1cac38e881f05e2 0x1fdc2ed80c70c2e 0x13042e285a3028e) (w 0x358c39341478a4a 0x130608187ac8413 0xc243d688c91245 0xfbc196452585e2)))) (q (q (q (w 0x235436485e9106e 0x11044238431127e 0x183c2e584df096e 0x1a544c489e90c1a) (w 0x1f84425882f0d22 0xa0c1f7c3190852 0x1d4c06385f70bf2 0x2a22330c2f91176)) (q (w 0xa1a25bc4b70882 0x12dc30783031966 0x30142c985cb0b9a 0x1a444c485e90bce) (w 0x1a544f486931142 0x182c1d384b68b9b 0x173430185930bba 0x1a4434989891142))) (q (q (w 0x1496292806a8b9b 0x17dc2fc85cd0631 0x31c3f0884b105e 0x198440f8525054e) (w 0x28622e6c7531176 0xfba260c3090982 0x17e440f82810a4a 0x22ec06385d50bee)) (q (w 0x21442e6880d0ea6 0x17362d1855487df 0x25aa1f7c14707de 0x247a330cbb7072a) (w 0x1c761f786c98d1e 0x149449f843f186d 0x20bc18c86050606 0x179c2f480c70fc2))))) (q (q (q (q (w 0xfbc399871b0d1e 0x2d0221fc71d103e 0x1774240854b09be 0x180c302852502aa) (w 0x10fc1f38319063e 0xfbc399868f026a 0x1734428871d103e 0x177c4694135828e)) (q (w 0x20342ea89410ea6 0x1b643994147818e 0x162451386030b86 0x1fdc0a38133109e) (w 0xbe42ed813504b6 0x10fe025814e87df 0xfbe40f83ef10a1 0xb6c5db80f5108d))) (q (q (w 0x19cc5dd863109be 0x13c02587c912d6 0x92412681eb0b6e 0x1fdc1288553038a) (w 0x4d4133876f04b6 0xfbc40f82f910a2 0x1496025896a87df 0x4d440f83ef028d)) (q (w 0x228461a860c87df 0x25ac59087571312 0x92c178804f0096 0x9441f78205131e) (w 0x99c3b7825b0fee 0xd521f7c851026a 0x9345bc8585009e 0x1c2c20a8d6a86ab)))) (q (q (q (w 0x18341e38745106e 0x171417c86170e32 0x1fdc12885db018e 0x4d4133876f04b6) (w 0x4cc42783ef0b12 0x176c09a825b0fee 0x17362e28a26878f 0x173418189f90d35)) (q (w 0x98406387e11096 0xf1c2e6c26504b6 0x176c099884f0b12 0xfbc09a825b0fee) (w 0x14960278524878f 0x51e1e381470269 0x262434d83030c19 0x17143098b210e22))) (q (q (w 0x2534260860c8bbb 0x1d1415780a11232 0x1c4c385828d0cfe 0x7ac0ff85af1316) (w 0x185c2ee85250496 0x31c3f0884b0b8a 0xfbc13282610bb6 0x51c40f83c7101a)) (q (w 0x1dbc1aa81c1035a 0x96c3fb825104ce 0x173409a4355826a 0x213c2c4814707de) (w 0xfbc2d1855506aa 0x51e38885ae826b 0xb1c45d868f1ad9 0x4d442986151092))))))) (q (q (q (q (q (q (w 0xb1c6b38b6086ab 0x207c17c86151092 0x22fa1e3c13510a6 0x17e460e82830d8a) (w 0x2eec51d84e509de 0xbe41e387f71642 0x31c3f0884b103e 0x214c30a8849058e)) (q (w 0x18221e3c355026a 0xb1c45d8733146a 0x211c65487ac87df 0x137c27284f70852) (w 0xb1c0638c371776 0x214c30a8849078e 0x74c0ce40c7826a 0x1ccc5a08d610c06))) (q (q (w 0x230445d83ef092e 0x317c0638303060e 0x20bc1aa8251078e 0x212416387e11096) (w 0x31e09a88530c2a 0x4d60e280bf187d 0x18621aac28f05dd 0x192c60743c781e2)) (q (w 0x149607587ac8983 0x18322e6c6e90ce5 0x94448f45dd942a 0x25ac1ca894c8c13) (w 0x1a6e13389008c97 0x2bfa362c0310499 0x6b412446d9880e 0x1c4e6b0819c8dd3)))) (q (q (q (w 0x186238cc4ff18ad 0x194c310471d8156 0x1cae1428b488e4f 0x28d23b7c25b17d5) (w 0x6bc15547e19142 0x22ce0f989a08fef 0x3022483c1690f91 0xec31149238df6)) (q (w 0x34b43e4493b8082 0x25be1c18b6e9283 0x1ca210c41d0841 0x153c2fe49a1804e) (w 0x2c8438685b29367 0x6fc5094a158a9e 0xa7414f82b89433 0x2a2649d8b34946b))) (q (q (w 0x2e7a1bac37501bd 0x160a5b5c30b061a 0x12242994b93867a 0x2fa65d7879e97bb) (w 0xba4177821f0629 0x187c31c80f69813 0x26764ce82e88c73 0x6b411b824d0065)) (q (w 0xc7a607c2510062 0x2cbc3654c3584c6 0x13943074b2f815e 0x31fe18487aa98bf) (w 0x18e2071c01301c5 0x261a651c03d0086 0x261e19f848707da 0x2f7427b8cd11729))))) (q (q (q (q (w 0x1db41f8877c972b 0xfcc41c43ff87fe 0x2f76299853709ca 0x92a659c4e51775) (w 0x343e0ff8cd184d6 0x2e4a664ccc90f81 0x2a43c04b93835a 0x4fa68ec4551a5a)) (q (w 0x93269dc0a7008e 0x17a26a6c26f037e 0x6dc4c048df91be 0x355e35583489303) (w 0x197e12c80390cbd 0x1eea6acc4e50ee1 0x3d45da4d5f8612 0x18bc11a89049ac7))) (q (q (w 0xbe44788beb0b9a 0x2bc4074d6581ea 0xea45ec4d67908e 0x26825ecc60b0c1e) (w 0xe8426449a184ea 0x138c590899b0dba 0xc6c4768d5e9ad3 0x35b65bd8d729ad7)) (q (w 0x4826b8c0f5100d 0x2740904d778052 0xb0c6214d7b8a06 0x198e33182409887) (w 0x34c26bec25b1741 0x22341584d7f8586 0x80c2e9822e911b 0x311c263422f804e)))) (q (q (q (w 0x5f43b04c478992 0xd042ba4d8182ea 0xc341858a5c9b07 0x210c2e288449b0b) (w 0x36260ba87aa9b0f 0x362e142842f0bf9 0x25526c6c1751721 0x363e42b87e31062)) (q (w 0x1fb4439883512a9 0x944018807292ab 0xc3c11481209b23 0x1c8614287209b27) (w 0x1a721efc03107bd 0xe1c2654d958856 0x8740d5438781e6 0x36660db8ccc9b2f))) (q (q (w 0x21ea6cdc4891181 0x20b26cec87718da 0x1d826cfc82918da 0x21ea0aec15d02ce) (w 0x1d8a6d0c82d03e6 0x1f0a0aec15d18e2 0x1ec2638c81d008e 0x149440f415982b2)) (q (w 0x368e2a78cae8a4b 0x1e026d2c17b0f39 0x6aa6d3c16902f6 0xd0443c4da990ea) (w 0x36b624d878c9b57 0x6aa6d7c3f11161 0x126c3af4db190b2 0x14d46d683f31b67)))))) (q (q (q (q (q (w 0x1ddc0d54db58a66 0x36e624d87889b6f 0x36d26ddc4f70f55 0x5e43c04dbd89ca) (w 0x58c3af416782ce 0x2bda0b1c1670ec6 0x5bc3d5416793da 0x5bc3dd4dbf8f1a)) (q (w 0x5be6df8bf90f3a 0x2fe62f4893f0bcd 0x2f72672cce50aa5 0x36d46de8d59161e) (w 0x36d62e8847c97bb 0x36d20b3c52702cd 0x235a6dac3531456 0xd4c51585d1073e))) (q (q (w 0x159c6da4dbd8ace 0x1dac2e28da29b6b 0x15ea6d1c77b0efa 0xd4c23e4dbf8ac2) (w 0x288645d8a209b83 0x11c63880f51071 0x2bd26e1c13f0276 0x1f40704af5816a)) (q (w 0x276a67dc0bd19f6 0x162446f4dc5872a 0x7260e48a1291bf 0x371e58a88970f5d) (w 0x6aa6e4c5c51681 0x122c4294dcb8f6a 0x2a4442f4dcd8f3a 0x5be0b78af69b9f)))) (q (q (q (w 0x5340a8846500ad 0xebc31a4dd1818a 0x8b61168d428c6b 0x127a2f7c0bb0bdd) (w 0xa9c68e4d438616 0x23de28f88f69a3b 0xe1a5a5c51b1695 0x20c67c43878a3a)) (q (w 0x34de28f8d3699f3 0x8ba28ac5151665 0xa7c66c422f84ea 0x8460cb82109667) (w 0x13025ebc55d17ad 0xc9c25b44c18aba 0x336628f8d3a896f 0x352269dc1651a8d))) (q (q (w 0x66451745198a32 0x2436291890c945f 0x2e5268fc51b1a3d 0xc3411745138a26) (w 0x2e5628d8ca6845f 0x311a288c5111965 0x2af44294c478a36 0x139c3b04ca78f3a)) (q (w 0x8840d544e78ee2 0x32ce2e288668443 0x2f1636e8a3b1789 0x172421582830e81) (w 0x32bc61b85f90b8e 0x1cb430987110a9e 0x345c3e94caf8eae 0x57e0af87609a2f))))) (q (q (q (q (w 0x1e026a3c9ed1775 0x55c3dd4b199632 0x55c0af4d498fae 0x8ac67641579632) (w 0x26960df89a482bf 0x374e40f84891045 0x1e62001c003113d 0x1f3244fc84f091e)) (q (w 0x5660ae877302b2 0x5764118b3d0f4d 0xd1a59ecd490f39 0x1c7a008c5710022) (w 0x15c6480834791b2 0x1c7e30185891a65 0xcf45b44d499b52 0x375657487b096d3))) (q (q (w 0x375e17f80eb05b1 0x1d8a6ecc4ed1071 0x55c58c879f02d6 0x5ae0f582d682af) (w 0x2c664c584891a61 0x376e429848910d1 0x3442047c08f0c99 0x7fc0d5464d851e)) (q (w 0x377e06189a29bbb 0x2f2a11dc25b0475 0x30c54e4de18302 0x149c30b4de3851e) (w 0x279c5648c3e9bcb 0x6144cb4ac9816a 0x2c960258b249bcf 0x38a6f4c08b057d)))) (q (q (q (w 0x1d0c26c40e38586 0x2440c580dc9bd7 0x122423c80c69bdb 0x225c5874def8902) (w 0x28405e87811b72 0x37ce0c5811e9be3 0x1e7a6fac20506a9 0x1f1a6fbc17502d2)) (q (w 0x5a43e94df982d2 0x37f66f48dee9bf7 0xde6070837901b9 0x1ba6ffc0ff1bed) (w 0x24744fa4e01802a 0x6640cd85fc9c07 0x17e41d483889c0b 0x1cb430783031682))) (q (q (w 0x20bc45d87450eae 0x27b45e643899096 0xe244cd4bcd8f5e 0x213c42884e50a9e) (w 0x28cc2448491092e 0x26ce21789b28713 0x381e2728bd91335 0x1ca648e87290635)) (q (w 0x1f7248ec0c51be1 0x37c60cb819905ba 0x247648e87431bdd 0x2472704c4891465) (w 0x382406388f10c5e 0x24763948a330936 0x17d2705ce09018d 0x20ac570826d0ba6))))))))) (q (q (q (q (q (q (q (q (w 0x36e449688cf0582 0x2b8619e88271052 0x381e45d87451c0d 0x22ec706c68f1779) (w 0x6fc3468ae11c1f 0x22c6f48d11035a 0x12046f7847d086a 0x1ca470580c31466)) (q (w 0x85a48ecde5123a 0x13bc17c8beb1006 0x22ec3a287330d1e 0x85e4588af7074e) (w 0x2b8613881bf0491 0x1ca448e8e0f1041 0x24762c38c768e53 0x94463bc6010c1a))) (q (q (w 0x12246ef80c69c17 0xfcc3b54e0f8902 0x1ca470788c09c23 0x384e20483dc8e53) (w 0x149c1c489511799 0x3fc0b34389859a 0xe225e6c72902cf 0x120439482a717c2)) (q (w 0xe263948089179a 0x1f8c42d82171041 0xe261c48a331062 0x2f3604080891bdd) (w 0x224a1c4c7290712 0x1d141f382f91c16 0x22ec0ae88b10e66 0x383c08581010a4e)))) (q (q (q (w 0xe263948de50712 0x170423f83db0495 0x311404080890bda 0x381a2f6cde3040a) (w 0x125c423882f1096 0x17b40b384890922 0xe246f285a30bb6 0x1ca408587290aa6)) (q (w 0x216c10b895082cf 0x2bdc4f68a331062 0x59c07485271be2 0x85e3948bcd0e52) (w 0x149c45d8e0d02b9 0x59c10b8e0f0202 0x5ec3af415d8e52 0x338c483416782fa))) (q (q (w 0x5542938489197a 0x1f4c3ad87c6842f 0x30da1c4c1690f96 0x1f2c3e989d7085e) (w 0x5545e5890702d2 0x5545e545ed82ba 0x111462181aa8e53 0x234185843b0672)) (q (w 0x2d4117828f140a 0xbe4288482f8122 0x241e0b487cb0f86 0x5546f285ed105e) (w 0x37dc29389111b4e 0x241a2f6c15d0e52 0x57439485ed1bc6 0x17b405f8aca8bdb))))) (q (q (q (q (w 0x20bc6ff8906905f 0x26e22f6c15d0bda 0x2b246d3482f82aa 0x8346734ac9905e) (w 0x13bc27985c317ae 0x32bc5dd860d0faa 0x176c30082f90b1e 0x1d1439987bd0f8a)) (q (w 0x12243e180331176 0x2a5c1c784d69597 0x10e46ef88ab09be 0x2b2c17c80c71776) (w 0x2b240b487d10f86 0x369c6f28553016a 0x5742f6882f1bf6 0x17b44178df70202))) (q (q (w 0x153c67844d782ba 0x275c67887c68bdb 0x30da564c7cb0faa 0x234214816913ae) (w 0x2d46fd8df5051e 0x2b2e6fb8da70122 0x57426b8729120e 0x5440258d808e53)) (q (w 0x241e0aa808101f2 0x24b406d804f00e9 0x11fc23c8a9712c6 0xd62496c2731a22) (w 0x105c1f18075002a 0x5540638389009e 0x149c48882731b4e 0x1a342b18d3e86b3)))) (q (q (q (w 0x11fc54b892d057e 0x13c5f6438984e6 0x37bc1c483588d1b 0x244404380810112) (w 0x149c39489071b4e 0x379426b815d02aa 0xe260b487d086b3 0x135c1ac882f1595)) (q (w 0x105c1f1472982ba 0x105c54b4907809e 0x366c17c80c718ee 0x1d1439980b504e6) (w 0x24440b487c31176 0x379426b8da70a4e 0x5741ac882f0e52 0xd0448387c68e53))) (q (q (w 0x10e40638467067a 0x1d5c36987290852 0x149c4888dfb02d2 0xd644178de509ae) (w 0x377c10b44d782ba 0x5741ac84d70902 0xd644178df70202 0x120423c415d82ba)) (q (w 0xd660c18150842f 0x135e3ea852110a1 0x1ca61ca897715dd 0x34a43e585231071) (w 0x115c22e8700905f 0x1f44291883e88af 0x1f4c291884088bb 0x241e0b0878c8e03)))))) (q (q (q (q (q (w 0x24b63eb85231089 0x93412781dd1bb9 0x1e04291878c92ef 0x2f360a480c69597) (w 0x2f8642d851d0fa5 0x2fb63e8851d10b1 0x31de42d851b1081 0x32be42f851b1089)) (q (w 0x1e9a688c51b0ee1 0xbe45054d29941a 0x14743eb4d299a52 0x14743df4d9b90be) (w 0x221c46947bf8ff2 0x2fbe2c48bee91a7 0x377642785210fa5 0x37c642985210fad))) (q (q (w 0x1ccc2308753147d 0x275c22b88b5118e 0x31c230c5210b12 0x381e26b8df11bba) (w 0x153c2c489f91615 0x154c6268e0693f3 0x135a703c96b129a 0x2cac54a446188c2)) (q (w 0x10a45ae4a959532 0x2d9451f8601067a 0x1d2c44387531142 0x2cae2c4854f0e8a) (w 0x21c2561cac309a9 0x2a54436887513e2 0x2eda5aec37f071e 0x2a5c2408b5d0a76)))) (q (q (q (w 0x1ac06184391bbe 0x27c45f04b5d9c0e 0x153c5b24e0b9b36 0xcf439988871c1b) (w 0x382c1bf83dd116a 0x366c4178be10902 0x385646985729c1f 0x303415f833d035a)) (q (w 0x2a542038e0f1aa6 0x20bc7038bed0186 0x2f846cd858900d6 0x217428e87d49c1f) (w 0x2d765ae8e0f1c2f 0x10e45518bd3152d 0x381c2a9806b0186 0x14743b84e0f96ba))) (q (q (w 0x249c0ab826717d2 0x120425385470242 0xafc23c808700fa 0x1efc59d82471bd2) (w 0xefc1dd85891146 0x16e40f580310b86 0x101c1c887ff07c2 0x366c5f680c3152a)) (q (w 0x2d747078be1105e 0xefe703855300d6 0x21c4451cb2b180d 0x210a493c86d10ea) (w 0x31925aec7d50a46 0x1bdc4634e07894a 0x21c42a789f1118f 0x21c42e288a493e3))))) (q (q (q (q (w 0x1a2451f48a58b12 0x41c5ed46898b8a 0xec61d88bb6947f 0x1e325edc7fb0f19) (w 0x31445e4e0f8a3e 0x41c4fb8dea9c33 0x15044dc4deb877e 0x1ac6f583bf1c37)) (q (w 0x147c5ed88409bd7 0x20dc2c4857097b7 0x2b6c1338bdb109e 0x26e40aa81870312) (w 0x37ac56f83bf00d6 0x15c61df8deb1c32 0x354c54e484f979a 0x2b7e06289f70e72))) (q (q (w 0xafc2a381bf14fd 0x2240438479153a 0xefc062806b15be 0xcf470a484f909e) (w 0x1ac2a3847d0b12 0xafc5e581ad15ae 0x31454b808b0112 0x213c56b8c77195e)) (q (w 0x1ac30a83bf0ae2 0x147c5d787aa877f 0x1ac0aa8183018e 0x123c063457192d6) (w 0x61c0638e0f0ae2 0x22f22b8c06b12d6 0x148c40e484f8186 0x22f64b98be905f2)))) (q (q (q (w 0x29fe40e851b1041 0x1eac40e84ed115d 0xbfc53d48af9072 0x1484292881f0f5a) (w 0xbfc2ee85b08a4b 0x14943e1879f03e6 0x15541a785d08a4b 0x27022eec4450676)) (q (w 0xbe415f8a7b038a 0x1f0c0748081010e 0xdfc1df8a6f09b2 0x25345db864b09ae) (w 0x270c0c7852494f7 0x4cc1a789c1187a 0x17742aa833b0a96 0x135c2e28a7b086e))) (q (q (w 0x2edc1bf864b071e 0x253403580c70a42 0x37c41df896b138a 0x177612d823e8a4b) (w 0x19944e0864b835a 0x15343a7813316f2 0x1e7c1848a170c22 0xc42e280c70a42)) (q (w 0xf741f184d706fe 0x140419d834f15de 0x149426f84ff09fa 0x27144a6806b1be2) (w 0x1ac30a83bf12d6 0x17466df85d08a4b 0x228411f8a8d0f09 0x161c3478693115a))))))) (q (q (q (q (q (q (w 0xafc2bd81ad063e 0x22c01883db0aaa 0x61c0c48a8b072a 0x2edc481815302aa) (w 0x2fc08389b913ee 0xefc292806b018e 0x1aa456c06b0c2a 0x2f3429288ad1c36)) (q (w 0x1e341b687aa915b 0x1ac0aa81870306 0x26e456b436d8a3e 0x22b429280c706da) (w 0x155430a88d68a4b 0x199c2528ab318e6 0x159c0358a2b06a6 0x29ba456c525077e))) (q (q (w 0x11bc5c349c18872 0x207429187c29387 0x14942a38dde942f 0x2c6c0ab4a7b80d6) (w 0x70c0e288bd04f2 0x40415d82bf156a 0x13541d980c3010e 0x2acc4e189c109b2)) (q (w 0x152c24084a7094a 0x117429283bf14f6 0x2eda0abc06b115a 0x29ec2a58ab30726) (w 0x1174292806b02ae 0x96c2f24157915a 0x271c2c389e9117b 0x301c099857b0e9a)))) (q (q (q (w 0xefc5ae85550b8a 0x1ea449f474d925a 0x125418483030f42 0x1814301860b0c1e) (w 0x17dc3a987330e8a 0x2b2c3a68b730a9a 0x11d405e8429099a 0x2acc19d835108fa)) (q (w 0x137c27f84fd0a02 0x1ac22e892d02ae 0x55e4568525077e 0x31403587391bbd) (w 0x55e0ab8525020e 0x1d3628d83f50ee1 0x22ba4e3cd110ed9 0x2b8c15f48af9b0e))) (q (q (w 0x3140448d531236 0x1ac0c4854708f2 0x55c41780c5077e 0x248253dc525115a) (w 0x217441087f903e6 0x81c3ff88af0a36 0x11fc0d681c515e6 0x3e45418a471312)) (q (w 0x181455a87350112 0x53424084a71566 0x32bc53d8ce10a96 0xefc41780c515a2) (w 0x1ac45681570a4a 0x1fe6044814c840f 0x81c29d854108f2 0x1ac0ab882f018a))))) (q (q (q (q (w 0x1eba0abc8ad0a4a 0x55a103c7ab0a36 0x377a0abc06b0c2a 0x25ac22e882f1566) (w 0x55c03584130832 0x14962a4806a8833 0x55c03585431bbd 0x22be417896b115b)) (q (w 0x207e40f85210f85 0x101c2b38a2b1a41 0xefc457806b02ae 0x235c1ea8bb69243) (w 0x253420683bf0aaa 0x10640ab88af138a 0x24844a6866100d6 0x14e433383be8833))) (q (q (w 0x1ac229cc15700d6 0x1ac29c894d138a 0x106620c88af02ae 0x32646e881c51505) (w 0x55c03584a10a8a 0x14e656883bf0832 0x55a2a2c7f90831 0x14e423c85450a92)) (q (w 0x1ac20c80c5115a 0x28ac1a98ab68a73 0x1ac0628539080e 0x10640ab83bf0ace) (w 0x10642a489b8877f 0xefc5e6815700d6 0x1f04291880a82af 0x2943cf43bf82ae)))) (q (q (q (w 0x285c0808a4305fe 0x12944e18aab1382 0x1cfc33f845d1566 0x181439a89890c1a) (w 0x25ac03584a71596 0x2d742e28481077e 0x6b42c04419925a 0x282430645238b0e)) (q (w 0x285c4e0896a8a73 0x14e42c0c2f90a8b 0x1ac20c854b02aa 0x10664968b5d0b8a) (w 0x1c042c48581144d 0x24b45ae85c50832 0x2f4220cc06b0c2a 0x2a8c39985818852))) (q (q (w 0x1ac2408ab30c0a 0x1a3c2c08478915b 0x554319831b0142 0xa1417c88ad0a96) (w 0x27ec2fb458180d6 0x10642c085448c67 0x10661df845d12d6 0x247a2a2c6851361)) (q (w 0x2f944b545818d32 0x25ac03585430872 0xe3c55944198832 0x148452c87c08d0b) (w 0x229443a48ad82ae 0x27c443a48a590da 0x1ac240868510da 0xf72457c5551b7a)))))) (q (q (q (q (q (w 0x22bc26ac4d508de 0x2352457c419058e 0x10644578aef08de 0x22bc21c8be4915f) (w 0x1f04290880c915f 0x22b440f492182ae 0x111453748ad818e 0x174440f834f0676)) (q (w 0x148423087d314b2 0x155430a80c71be2 0x1ac20c87191242 0x22bc33088af138a) (w 0xc2468482e888c3 0x24fc46c466185e2 0x25cc18d84850d26 0x9f414086610a72))) (q (q (w 0x22b43e287bd08be 0x31c0aa8df10a42 0x2484230854b0c2a 0x229222fc06b115e) (w 0x2acc2af8bd31b7a 0x1a22230c06b0902 0x21d4438886d0b12 0x1486214843312d2)) (q (w 0x2f4c219855f12d1 0x1986203841311aa 0x15546de85211585 0x104c1f384610cc2) (w 0x1ac20c845f080e 0x25a421b8a6e88c3 0x1184035845f138a 0x296440f44198832)))) (q (q (q (w 0x11844908419018e 0x1f0428e880e8833 0x231c705445f82ae 0x2f842a78d9b105e) (w 0xd8425c8d8e88c3 0x15bc5ff8b0b184a 0x180c39988870e16 0x110c3068303060e)) (q (w 0x153c23088a31656 0x36f42e28be10b12 0x20bc4a682c71b36 0x155420c8e1708be) (w 0x16241a385e288c3 0x366c6de85c517c2 0x155423083e70826 0x20bc4a6806b1c2e))) (q (q (w 0xe4455943478832 0x1ac4ac866708c3 0x2eb4453876a8a43 0x814494860d062e) (w 0x2cec2dc85c10b86 0x2acc4e981b70f7e 0xcf434c88871312 0xf7439f87330e6a)) (q (w 0x1ac2408461116a 0x20bc22f8bed129a 0x208428e87c28bc7 0xbc417c8cf30cc3) (w 0x1a64476831b0f7e 0x152c0aa86030e7e 0x2f842a985890bc6 0x1ac30a8d9b0a42))))) (q (q (q (q (w 0xd1c5f6882f129a 0x2acc03543478832 0x20ba2f1cbed129a 0x10642f1894d0cce) (w 0x1dc428e87628bc7 0x1cec4f485e904ce 0x178c5f085890c06 0x104c20a84071b36)) (q (w 0x20bc035834707ce 0x34744a043478832 0xabc29186028833 0x1d3c3a5867f1142) (w 0x24b423e8c070142 0x137c035861506a2 0x14765ae83bf068e 0x24b428e88a30e01))) (q (q (w 0x137c2aa8b5d0c2a 0x13f427f833b1566 0x147622e806b068e 0xa143a2899d142d) (w 0x17dc51e875304fa 0x133c0508b730a9a 0x11d423e8429099a 0x117455983bf09be)) (q (w 0x133e1a3806b09fe 0x19ec50b8a4911d5 0x20c33f80a11486 0x1334268873f154a) (w 0x154c2c48b730c06 0x133c19e83510e02 0xcec28e8615125a 0x13f427f845d077e)))) (q (q (q (w 0x249a1dfc06b068e 0xd342a9833b17a6 0x185429d8b770cce 0x1ac27e84ff09be) (w 0xd1a1dfc347077e 0xefe1df806b0a7a 0x135c39a85c51805 0x154c2c48c4d0c06)) (q (w 0xd1c4b584df1bba 0x28a222ec3bf1be2 0x135c2bd85c50b0e 0x11741a78aef0aaa) (w 0x1ac426f82c71be2 0x13fc4e2833b12d6 0xefc035834709fa 0x36f44518be0877f))) (q (q (w 0x385c2aa82c71b36 0xd1c4a6882f09be 0xebc5b9445d877e 0x290c33044cf868e) (w 0x1cfc3df867f1492 0x20c04086030cf6 0x2a9423a80a1067a 0x133c19d8ab3088e)) (q (w 0x14845f085530b12 0x366c1a38bed08be 0x20bc703845d058e 0x14f41df806b129a) (w 0xaaa1a3c34700d6 0x1d346ec43bf836e 0x2c7a22ec5e70c22 0x5c43af445f8212)))))))) (q (q (q (q (q (q (q (w 0x135e0b68bae899f 0x81c01480f91749 0x1a6448a89c709ae 0x12041a386050e7e) (w 0x2b4455984a715aa 0x151c30a8caf00d6 0x1ac2a386fe8a3b 0x1476035851d068e)) (q (w 0x171428dc51b10b9 0x210a290ccaf1b0e 0x14ec28e451b8a36 0xa04155451d80d6) (w 0x178e18485388a47 0x50c26c46618b8a 0x50e21c834708f2 0x1474035867b8a96))) (q (q (w 0x282c0aa86fe8d13 0xcec1a387b50612 0x137c27f84fd0a02 0x23a27fc06b0d12) (w 0x20c43f18aeb0502 0x125424e84ed0b2a 0xc245d7860f0c06 0x1a4c45086911312)) (q (w 0x11740ab8ad3160a 0x1a4434a898913d2 0x271c1848b0504ce 0x624657820715aa) (w 0x18540aa8183030e 0x14741a3806b0a96 0x2ec592408f89fe 0x2ec3fc8bfa88bb)))) (q (q (q (w 0x5540b68ad50d13 0x26a410383091416 0x13fc568808f09be 0x23e1a3806b0a3a) (w 0xd1a27fc2670ff5 0x2b5c1a38c9106da 0x1476047836d818e 0xcea34ac48f0f19)) (q (w 0x14746178701947e 0x23c56c8ad71542 0x1de2047c34700d6 0x5dc3b0451d9296) (w 0x554582473b82da 0x206c1df88788e97 0x17142c48a28877f 0xc246af87b90f6e))) (q (q (w 0x414213474d9416 0x1446408471135a 0x1eda213c34702ae 0x1d3228ec85b0a3a) (w 0x1eec42f874d89da 0x1a6445387608f7f 0x180c513873f0612 0x1efc28e85890b8a)) (q (w 0x217228ec06b0c2a 0x185428e87b90e9a 0x151c333851d80d6 0x23c0aa81830312) (w 0x1ce23a6c06b068e 0x1ac1a380c108ca 0x1efe34483468e73 0xf823e2c73b0a39))))) (q (q (q (q (w 0x1fe61a3814f0c6a 0x11cc3fc804d0f89 0xd1c2a589a90f7e 0x18540478dbd0e9a) (w 0x1dfa3dfc55500d6 0x1f1428e84cf899e 0x1df40bb879c8a3b 0x1e6c49587988f8b)) (q (w 0x1de46d187668ff7 0x23243e287fb122a 0x147418f831905e2 0x1ac30a83471516) (w 0x54423888da8a3b 0x1d9e03584a1068e 0x1ccc34c870b0a39 0x18546de86050e7e))) (q (q (w 0x1d9c026806b0aaa 0x1efc24084a7084e 0x185404785551b7a 0x109e3a6806b068e) (w 0x292c4938d5d13e1 0x109c19b8a2b10ea 0x23c03586150e9a 0x14765068760884f)) (q (w 0x11c458687f3005d 0xd1c0c4804d07c6 0x2a52385c06b094e 0x2a9c1c8874d8182) (w 0x14e23b3c34700d6 0x4140aa82e905e2 0x2dcc2e1854b1aa6 0xd1c1c885b913b6)))) (q (q (q (w 0x199c2a9806b0c2a 0xd1c3a6806a8f7f 0x1d9e3b387bf0e9b 0x1ed442c8a8b178d) (w 0x60c3b389ad0312 0x11e4044814d02aa 0x1ac30a83470182 0x154c52389da8f7f)) (q (w 0x1ce42a38461154e 0xd1c04784270f7e 0x1a6448a473980d6 0x1c2c45a87770e7e) (w 0xcdc3cb8a2b10ea 0x12042538739034e 0x1ac21386150f7e 0x2a8433d4427811e))) (q (q (w 0x307a33dc06b084e 0x27c439984430a9e 0x29346278d491146 0x1584515887517a6) (w 0x157c0d181a7066e 0x12d433886a30352 0x115403585270786 0x1352338c3470256)) (q (w 0x19c4550867b0d0a 0x23c03584270c2a 0x136c0a283e0884f 0x1c643804145868e) (w 0x23c03583471542 0x135621380c70292 0x26b4338cac11325 0x55c5cd810700a2)))))) (q (q (q (q (q (w 0x524047806b068e 0x68c2af8427018e 0x115a33dc4d50ac2 0x21b42c489f10a9e) (w 0x21d45e988710cf6 0x52426a855f066e 0x23c2138615018e 0x12941cf408f80d6)) (q (w 0xcde035808f15ae 0x60c10389bb1609 0x16241a3806b02aa 0x28a45b98520884f) (w 0x152c26f83970aa6 0xcdc63b8589084e 0x12941978615195e 0xcde035808f15ae))) (q (q (w 0x12941a68767167d 0xccc197806b018e 0xcce19b8149011e 0x2fba19bcd5f0c1d) (w 0x15040a1442784ce 0x1ac04784a50666 0x50e19983470dfe 0x115e3d6851f0f55)) (q (w 0xba252c1430ae1 0x1bc03a84d5844a 0x5b452084728a43 0x140422b83091416) (w 0xccc1a3806b09be 0x305a2b8c143094a 0x147c52c881d0212 0x55c2b880c70642)))) (q (q (q (w 0x50c2528333068e 0x15c652c881c894b 0x357c3d684ff0f6d 0xd1c0c181550612) (w 0x60c184876100d6 0x13fe03583470312 0x55c1a78c810b3d 0x19ee252808f068e)) (q (w 0x55424784ff12e5 0x1e74330877e89ff 0x60c0aa84ff0f36 0x19ec0358347030e) (w 0x15040a283950aaa 0x12941998615018e 0x20120a2c06b0286 0x29041a343bf877e))) (q (q (w 0x155227fc1450666 0x23c1a7867b15de 0x14722a0c4a50666 0x13419b873b122a) (w 0x1cd43fc86991312 0x154c3028bd30e7e 0xd1c063848f0a82 0x50c252808f065e)) (q (w 0x140426f82c7028a 0x23e239833300d6 0xd1c0478107182d 0x23e27f81450666) (w 0x55c406851f1015 0x1e3428f878e8287 0xcce54f808e828b 0xcde04783e7084d))))) (q (q (q (q (w 0x109e133862d1229 0x61c0c48ad5138e 0x23c1f3834700d6 0x23c1f3842688e7) (w 0x12960b685e2884f 0x109c4e38c591931 0x2b5c047834700d6 0x23c035854315a2)) (q (w 0x1476253868889ff 0x1ac23984ff15aa 0xb1c6578ad7068e 0x3041a342c78a36) (w 0xcdc43b447395ae 0x27e219bc177084e 0x1dc43bc88a30972 0x36f420a83370ef6))) (q (q (w 0x1ac16384130aaa 0x21d43a64337811e 0xb1c2098407066e 0x2aca19bc08f00d6) (w 0x101c1f38481114a 0x1ac20985551b7a 0x252c3ce4427811e 0x1dfc3c8879b0ebe)) (q (w 0x104c1a38183030e 0x23c03582c7082a 0x23c203874c8973 0x39227fc06b058e) (w 0x1e5c16280170176 0x12e427f81a90346 0xd1c0ab8427066e 0x23c035840d082a)))) (q (q (q (w 0xb1e0a480c7058e 0xd1a19bc525011d 0xcde19b82c70dfe 0xcea213c61510e9) (w 0xcdc1b644b990ea 0xb1c51f834686db 0x103420984b90666 0x1ac047836d080e)) (q (w 0x13fe52c882a8973 0x99c17c82091535 0x25a2104c08f07ce 0x1ac1a3808f147e) (w 0x1ddc10488268a37 0x23c03584150a36 0xdb419982c709fe 0xc8419b80c70972))) (q (q (w 0x53a104c34702ae 0x136c1eb83d50e92 0xb1c1a382090212 0x826047836d0666) (w 0x50c063851f0ae1 0x1d4c25b85fa8287 0x1a3c24e855d09f2 0x2c1426b84a51a52)) (q (w 0xa140a4820702da 0x81e53f815715a6 0x25cc64c8177138d 0x23c03584810942) (w 0x2e92163cad115ae 0x99c1dc868101d2 0x23c4e3842502ee 0x60c30a8caf15aa))))))) (q (w 0x23219bc06b068e 0x10d407c8d530132 0x12ec19b8c9908e6 0x1ac17c8207058e) (w 0x2b4456b808f068e 0x2b4c1998ad5050a 0x4cca7f02ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163425616602537183590800769030),(8,487301631484064890391735115939970007236679),(12,109962371203209),(25,11677712430),(36,193138595101796550231355113478),(53,1835103),(54,53199082463666751791022216),(56,62871780364736984255660168),(71,1704031),(74,7859258829188887683222),(76,981897980947923039),(99,1753174),(113,65288746528713412862705809),(146,990895282853224588),(153,1080990919330029743),(154,1040434330542137503),(156,1360178899908419626),(161,117661570121823),(162,963883580156272664),(163,1914089222441812010),(164,14630510679),(172,1008893188419747873),(174,126456118911070),(175,8855504637700055998634),(177,711652313672720417),(179,83572548182049),(181,1414224295265525810),(183,594273484292761436827440349272),(185,120410617757855),(206,14905419600110310195234),(221,10847144907794660253719),(222,10847144912192706764806),(228,1035929081647317160),(237,128104850071694),(240,968376736504078478),(244,70124486732194071539032209),(252,19949416053143706691256326),(253,10994736874783114616842),(254,10994736881380184383498),(260,1917023),(261,1080990916444282979),(264,247606446115881703097323814922),(267,118211594076249),(272,1067478468093370536),(278,16108069005),(279,8892389092256384262289),(285,1360149213027319846),(289,8523413693780991590574),(299,1657386792527454249),(308,2271877479334687806636249575604240),(319,8855477611151066710158),(323,1378133375436881971),(332,1950091627960115220),(356,50033685356614),(366,423370803921633306),(381,87971601801358),(382,118761684885527),(392,12685099164),(393,53332622573593),(400,12215115830),(402,247615514018881117783834509318),(406,14794739153262386675778),(419,1294431),(420,12027736546106405347334),(421,6775131975356348764950071230414920),(426,102816619511962),(428,1013397337870090382),(434,1085494518957334697),(442,65289705903524282327285908),(444,55616786528941771532173456),(451,12765628834200420605963),(452,125904685375521),(453,32039412254177977467748358),(454,12175328519691929477130),(463,127008090284233),(472,130306893635789),(479,93700606493217123155705906),(483,117570471193471488694116358),(495,936862535504150543),(503,8892123336992314859552),(509,8117540287063797432468),(511,1080977169931051089),(516,1085492868750647503),(519,103366643851418),(524,7896026205551489114135),(528,1085492868750647441),(531,15369773168),(536,1522266157846528083),(543,788217906391629969),(555,963883580424708124),(558,968370137823649937),(559,986391685037818015),(560,71032804631086303169601739),(561,11142315338119445266446),(562,127008023109787),(591,103366643851421),(599,123159866687693),(601,67707778953249512037220502),(608,277331515939561726010775109666),(615,702645114417455128),(618,112162065580173),(627,8043483056850581823504),(637,2028478672963555933725056765018140),(648,6510305340),(649,106393072887286448926679072),(650,1585320400450560032),(651,28723388447),(652,827014676888993628745944915982),(654,1013428124397068441),(656,62871669612204502599975048),(657,170427993727014),(660,3539032),(668,7248248864),(674,1670868451063160858),(680,194620672491619),(681,1884387),(682,1917155),(690,2007220),(699,128106460790951),(704,29058621488),(709,127008023109721),(715,13282160193960348811304),(718,131957033582760),(719,1040455772025569454),(720,131957033337000),(722,1080990919330029734),(730,170428262178854),(742,423371354281426970),(743,13429734148749316948012),(744,1080990919330308294),(746,203416228290615),(747,130307833036972),(748,131957301805228),(750,1360149213027287054),(758,13355924651156800397354),(759,118208171532312),(761,120410684514446),(767,126458401571015),(772,21476286523),(777,3473502),(780,1751936541212622854),(781,1035945575932575886),(782,1769950939722104838),(783,1787965338231586822),(784,14315123789751604543522),(785,1823994135250550790),(786,1842008533760032774),(787,15089887040847405711394),(788,1441184319573041169),(789,231459210584102),(791,3514655),(792,3547451),(793,21542748242),(794,128657693171867),(795,3514649),(796,222849156487367541195838406662),(797,3318043),(798,3416349),(799,3383583),(802,270248416590954522),(803,423355959239426062),(804,12618009843415447429145),(805,1360178904270495758),(806,118210050850999),(807,14499591248083033849922),(808,27985068082),(809,3186983),(811,3186987),(814,3350827),(815,2914855805465093472273),(817,423364206314962958),(818,3547439),(819,127008090284239),(820,3186995),(823,3350835),(824,8302021208909202776206),(825,3539038),(826,103915862720668),(827,8634058125027915120782),(828,1441184319505956881),(831,3547447),(833,3416379),(834,68917073739274662092333259),(835,118761685475478),(837,1062978719844098255),(838,1085481321395208337),(842,927825092095434830),(844,3547457),(845,1657386792259280913),(846,247613398103517356855681695750),(847,3187015),(848,14647165200672710262850),(850,14942313105852063088706),(851,15052993570294320398402),(852,3252579),(854,120960977158219),(856,8412728729038447321295),(858,3318091),(860,3023183),(861,3481935),(862,3514703),(865,3285329),(866,96768768655375),(867,3318099),(868,27649335344),(869,10551929453568162258970),(871,25502253115),(873,3449175),(874,3514711),(876,8486515704233438339277),(877,3383643),(878,3416411),(880,3514715),(881,1044962122311065775),(882,396364600662482975),(883,14942313108601580388418),(884,96768768688167),(886,3579091739248066789408),(887,3088737),(888,508960090515767328),(889,1666526482799575122),(891,114363101438023),(892,27506272499040244306853919),(895,120410952958111),(897,3449191),(898,1053969320760688806),(899,2271889873848535090615370251567138),(902,3416427),(903,579425459663930110099156361358),(904,3481963),(905,2028481148842970340620963707944994),(907,14905473674646081077292),(908,123709756661965),(910,117570471175457090184601610),(911,13872987470311468630129),(912,270248416926547994),(913,8412701699742960402574),(914,986402131606118542),(915,10884029392041627942946),(916,71032804604059206840533146),(917,423371354281533466),(918,3449203),(920,175925820129309),(923,8264979098121628237856),(925,85771570913305),(926,1540281106246066198),(928,259998541189180248672323338274),(929,126457998663854),(931,238047958712342),(933,21476155421),(936,1540281106246066246),(937,3383667),(938,27649343536),(939,3440734),(940,1053945129088696474),(941,463920795304517711),(942,824246703410585742),(951,508958438899179552),(977,124808462934215),(994,1080947483117223969),(1004,3394610784962370650134),(1008,3449065),(1016,1022431478515605702),(1018,131957033476273),(1019,1396146124410445865),(1022,111611974123661),(1023,129207784546474),(1024,100062068129825),(1025,21475270688),(1063,1035948325248549047),(1086,95667176218673),(1087,125359158403281),(1088,70730646931632093518160014),(1089,972878685320454280),(1090,11142049619144025038865),(1092,2629919),(1093,11843233051280771596310),(1094,16624574905800796888285198),(1095,1035951067181686880),(1096,1035951069798907993),(1097,51681073430560),(1098,1080987066072694873),(1099,10551947470165694996502),(1100,1058459725644046478),(1101,1085481323207401670),(1102,3468204076233776087054),(1103,1035945572240769113),(1104,3449209),(1108,8264979067335235330075),(1109,1026940026482163865),(1112,436900846807679008),(1113,3948026603128125538351),(1114,206715770167384),(1115,8486484160886587252763),(1116,2892063),(1117,3383390),(1118,1657386792527921199),(1119,14315123789751940145186),(1120,770136),(1121,8892344068353730928655),(1122,1058470171944542378),(1124,1013413282802032797),(1125,5905973280),(1126,3481959),(1127,481941791286280230),(1128,62129319952472),(1129,2941032),(1131,8855477612254001168582),(1133,8412692695292820635790),(1134,8855495625550381531290),(1135,508963389050585136),(1136,1026937277300465809),(1137,3547423),(1138,129758144512043),(1139,1058448728514674830),(1140,11142297321521979711530),(1142,175929444130848),(1143,8855419025868775497821),(1144,3506270),(1145,113813010628679),(1146,1080949679992578107),(1147,12322888959833724805134),(1148,10738720910),(1149,11806898077660827050016),(1150,8670739917045080899614),(1151,932341891634348191),(1152,13577312602188029493265),(1153,120960977617055),(1154,10551947470165694996494),(1155,927825091356794911),(1156,1040440377856114857),(1157,118210788810902),(1158,355810211233259542),(1159,11142315338119512449038),(1160,123155906691105),(1161,27649245216),(1163,1013423728900579470),(1164,1013406134097330321),(1165,968374535870169230),(1166,1085481871217631337),(1167,21475319856),(1169,1819657666223194162),(1170,8412710711340798976150),(1175,2629947),(1176,12617969311018801094687),(1177,8523422700980246069390),(1178,2028478670243140771177216585777168),(1179,28411970586423007132172302),(1180,16617317571325240029249762260622311458),(1181,14942159963120948469775),(1182,932341340871843994),(1183,34156176267245487659581474),(1185,3514721),(1186,2892097),(1187,3449143),(1188,3121473),(1191,2580767),(1192,86322065391674),(1193,23287529532),(1194,594245071879327059109264850984),(1195,1058466323049865370),(1196,1040449725382910154),(1197,123155772080189),(1198,842261101920100502),(1199,3481903),(1200,508965588073840688),(1201,14430150809),(1202,3080293),(1203,8855274911783164182555),(1204,1026944424327389391),(1206,1085496717980573866),(1207,104576031414278396255363103),(1208,3383607),(1209,5906071584),(1210,2629943),(1211,68915671633582329186009230),(1212,2810143),(1213,3383639),(1214,423386199232012313),(1215,2547999),(1216,3800452647788931833870),(1217,1040432131183337622),(1218,1008923976489705526),(1219,3579060206902842753046),(1220,3416445),(1221,963869287847886934),(1222,14315123807345938333762),(1223,12617998506),(1224,103366643802285),(1225,120960977158295),(1226,87971601793177),(1227,102815075917977),(1228,846779544954421390),(1229,436900847076114464),(1231,986391133402873998),(1232,72845455256526777952116878),(1233,120411020517526),(1234,8670811988390934077609),(1235,122407096840658888262115334),(1236,1026944424931295389),(1237,1062978718233223343),(1238,932341340804694166),(1239,51681006338090),(1240,1414163272303042586),(1241,13651072556336153288754),(1242,68008718955900931668394014),(1243,411077715929231053555777641852316439298054),(1244,120408805474463),(1246,2892111),(1247,3357703786016069435418),(1248,120960977658043),(1252,1044962120432017583),(1253,1040432130981970062),(1254,1035947767908458579),(1255,51680267993117),(1256,175925820301344),(1257,1612350795918393382),(1258,255045873673483133110347685898),(1259,1053929181136314398),(1260,1053965465020031072),(1261,1058470170803519662),(1262,69823878784448976383066262),(1263,8265123215508995563547),(1264,118761685950614),(1265,1558298803491651610),(1266,102816686727318),(1267,102816686727321),(1268,3481969),(1269,27649343520),(1270,123159933321309),(1271,129206173802669),(1273,1040432681274695830),(1274,175925014822929),(1275,932345739924988058),(1278,968361341596418201),(1279,12416630957),(1280,1053962723422486682),(1281,8080642281020750913695),(1282,103366643867802),(1283,264949393987766175309473579014),(1285,6174507040),(1286,6174277661),(1287,8892339564757392293904),(1288,8486484158686758821927),(1289,12349530278),(1290,481941791286313002),(1292,101167352111273),(1293,3039543),(1294,24898142268),(1295,87971601817753),(1296,6980091992),(1297,986391134678106271),(1298,102816753819802),(1299,7248609340),(1301,125908511481958),(1302,14161477815),(1303,2028404386284037923462673126735878),(1304,247607957051759260403119505414),(1305,53332421574688),(1306,103916131229862),(1307,6862832853051513225232),(1308,86871888076830),(1309,3416435),(1312,120407261962393),(1313,170428262178838),(1314,1666381895745101879),(1315,118210050654367),(1316,1058448728716075162),(1319,116009215451290),(1320,13208332681418425950255),(1321,3121467),(1322,414364155026751514),(1323,1062978720112394410),(1325,56826413414915290053197854),(1326,810742502202261534),(1327,1040455773166624934),(1328,1058448728581857422),(1329,423364756406353958),(1330,102815008759950),(1331,120410953302203),(1332,8412692696942356586638),(1333,8412683686993852940441),(1334,3652689537967054733318),(1335,120960977617083),(1336,1044962121573064870),(1337,64987511270063823201181838),(1338,1058472369826775214),(1339,103915594293390),(1340,96218677321870),(1342,788222854663643278),(1344,1040455773099507878),(1345,100616455323807),(1346,102816753819818),(1347,10671595673),(1348,247607957051781782249547227151),(1349,131953073455153),(1351,131951059410991),(1352,1711429987989159996),(1353,101716571013289),(1355,1035946125889749142),(1356,1013428127551529110),(1357,1657386792460615728),(1358,1035928531555958934),(1360,1026944424931451080),(1362,8412710711340798935190),(1364,8523422703179806228630),(1365,120410617782426),(1366,127008760971335),(1367,842269349196808334),(1368,1080963428250878096),(1369,1026944424662982860),(1370,12416557208),(1372,1026942225236975816),(1373,927840490828922958),(1374,25233645593),(1375,65289927300507802853957782),(1378,1914089222441615402),(1379,1008893738108059706),(1380,896339318646771019362620227614),(1382,1013397337601654926),(1383,1035928531287408799),(1387,119861130412127),(1388,125908444364895),(1389,963883579619401744),(1390,963883581632667694),(1392,1085468127255675049),(1394,423388398255300637),(1395,8486430115490425069607),(1396,702645111263797276),(1397,279807395206457740615961870370),(1398,123707608785049),(1399,1058466322915647686),(1400,6715263390866586460175),(1401,15235342503),(1402,101167352160409),(1403,436900847076180000),(1404,423388948615282714),(1405,481935743771099215),(1406,53332421525578),(1407,8486488679886492393677),(1408,127007620407462),(1409,8634067138824709456076),(1410,21475098653),(1411,986391685037965471),(1412,1360181098931675150),(1413,1630365194696540234),(1414,62871485144761566481203340),(1415,981868288160776281),(1416,1026944424662892697),(1417,12765628834200219279389),(1418,86441664356061815668711446),(1419,1013428126947156118),(1420,8265105214309727010905),(1421,515043509127709532471063355532),(1422,1040449725517127830),(1423,846779545021571226),(1424,3407966),(1425,534850549165912247018506551433),(1426,788217356233130129),(1427,100615985512590),(1428,118208171557006),(1430,932347937874485393),(1431,3209981194294905790490),(1432,1085494518957400233),(1433,103916131229846),(1434,14905419600110645796898),(1435,126455716888743),(1436,129207382008015),(1437,1058459725644292241),(1438,8855148809893817745441),(1439,8634058125577939419334),(1440,7248527452),(1441,27649736764),(1442,23690313820),(1443,87421510402081),(1444,423371354281492506),(1445,12322906976431257542726),(1446,87421510336545),(1447,51680737902614),(1448,423386197420032025),(1449,15089945614031377539106),(1450,1026942225773822109),(1451,1950088878576943126),(1452,8707921672962785788108),(1453,118208238706845),(1455,8486466158589753508040),(1456,6308724768),(1457,118761685926041),(1458,1612350795918622790),(1459,1657386792259280973),(1460,118761684787223),(1461,6973711533059362496566),(1462,127558852821063),(1463,12765561280205473407007),(1464,67707778953249512037597367),(1465,1080993118353596618),(1466,986391685037899935),(1468,127008761258150),(1469,1842027227269890082),(1470,1396163716932059167),(1471,127558852821031),(1472,73752592536779443454320793),(1473,129207783759947),(1474,25300533280),(1476,981870484633411611),(1477,10551893412126692425745),(1478,6774859662702258768415708425093199),(1479,102816485294234),(1480,423370803787333661),(1481,127558851551271),(1482,12765628834750780792858),(1483,206715099045927),(1484,24832008290),(1485,8560329705972183711912),(1486,2028456387322359838346025126608906),(1487,819754099772031030),(1488,6308626464),(1489,2028466291749552967052931537059846),(1491,32040297801471359153422342),(1492,118761685459027),(1493,127000640020519),(1494,5906063392),(1496,132503365746742),(1497,120960976576539),(1498,423355959239458838),(1499,14765744330),(1500,24832139314),(1501,6308986940),(1502,21475319840),(1503,252563344724350999822212349958),(1504,6937391252185562137352696987500616),(1505,25502122043),(1506,15385066494317115957330),(1507,50031000551453),(1508,8670987648019868516461),(1511,1035947768244101210),(1513,8855495625552529318092),(1514,247615514129584102423453556770),(1515,277331515939597768003812868140),(1516,7707592979996658669261298575409218),(1518,871575681714819895502048051232),(1519,7600842272125008134288),(1521,534850550051423518200377278608),(1523,120960976511003),(1525,51681006321696),(1528,50033282244637),(1529,1058449279075868826),(1530,103366642786331),(1531,3039579),(1532,911158024167857324240708960290),(1533,972895731106177177),(1534,116011094728858),(1535,1612345298024587305),(1536,175928370495513),(1538,25233858601),(1539,208914793455708),(1540,842272098311438490),(1541,118761685827735),(1542,14497276102),(1543,51680335159311),(1544,128658431598790),(1545,12322848430735546228806),(1546,24832139443),(1548,120960977617053),(1549,1035927981598785678),(1550,13652112885101229686868),(1552,1085496717980950733),(1553,6775141880085588885621298107613254),(1555,3448920),(1556,846779545692618903),(1557,12214255646),(1558,10551929453568162258958),(1559,129207717552333),(1560,932346290217803935),(1561,175929444229161),(1562,175924612169745),(1563,6577438802),(1564,1035927977034801206),(1565,28412671562697808095133713),(1566,128657021952174),(1567,102816619479190),(1568,118210050842790),(1569,65288746528717261354746001),(1570,8670987648019868377263),(1571,7017961338679986557122570189225990),(1572,932332544577454225),(1573,124829265653040831970082903),(1574,1080993118353580239),(1575,1044962122311327951),(1576,932333094467485841),(1577,8486479672687237652682),(1578,1058466323519676623),(1579,120960977592525),(1580,118761685950623),(1581,1058470170803527855),(1582,1026938926232305817),(1583,208913719582780),(1584,8412701696994047139994),(1585,203416228257845),(1586,118761685901513),(1587,1040445877025063113),(1588,1053944579131490446),(1589,1026942225639629000),(1590,25233858663),(1591,3468402267055859392541),(1592,7600896314764337471503),(1593,1058460275534569670),(1594,86441553801713007995387935),(1596,1630397080533745738),(1597,1085463728604979342),(1598,1044962122311000233),(1599,113260167282749),(1601,127008962691278),(1602,990894734506721437),(1603,128108541165735),(1604,1040428282691272873),(1605,66498447071048940483936400),(1606,8523422699330979070151),(1607,227055728476210),(1608,1053962723153674399),(1609,121510666248348),(1610,120410080772283),(1611,1053929181807484958),(1612,1026944424327389329),(1613,1085496717980590253),(1614,1657386792527913008),(1615,1657386792527913007),(1616,65289410570967669760229521),(1617,1825612478804273427332050008104975),(1618,8043492043707663343646),(1619,1693485415649181808),(1620,990912328639144093),(1621,1035946675981107400),(1622,131957033476264),(1624,981871586695684126),(1625,1053965465691201632),(1626,1058466322915647630),(1627,1013423729169260689),(1628,963870386016690230),(1629,123155503587415),(1630,123159664853081),(1631,711652310518538270),(1632,114910240571529),(1633,846820508149031752095234646038),(1634,1008921775722152029),(1635,65288783476248604570755208),(1636,7600878300365559554063),(1637,120406858768467),(1638,1612347497450889254),(1639,8670996655768945770638),(1640,788225053955334286),(1641,96768767614991),(1642,119860794867915),(1643,124806315221163),(1644,86441406191725022686732313),(1645,100616052662429),(1646,4219253764885110406635521900691482),(1647,1080990919329906854),(1648,101167351988383),(1649,824246703410593945),(1650,124806919282857),(1651,8707921672960638042284),(1652,1752103671812636722),(1653,8265069165717538734161),(1654,1080993118353195178),(1655,129665559276916373820473366),(1656,13355924648408021327914),(1657,129205234262191),(1658,1058442681200779430),(1659,130307833028780),(1660,12617998487),(1661,7969961814929762943129),(1662,203416228552791),(1663,8412728729038313152669),(1664,124806650757288),(1665,8412557571359201657000),(1666,120960977436859),(1667,990912328102273181),(1669,1540281106178449430),(1670,132501755133982),(1671,842269349196734606),(1673,1040432681274720431),(1674,69823878640316744065187990),(1675,8486430102296889712670),(1676,7626465818368345271652420231168034),(1677,8375664084311025746090),(1679,409871001766641678),(1681,96768767647783),(1682,963853886832238615),(1683,711654509138894875),(1684,102265051119648),(1685,6862891406993494630427),(1686,963870386016215063),(1687,1008885483583037465),(1688,1008905284121591904),(1689,1035926881885814886),(1690,1630414672786972714),(1691,100949106358957323512569887),(1692,1396163716931960863),(1693,423364205576634385),(1694,1441214007192444960),(1695,8892393620597305114769),(1696,175925887229977),(1697,12550840477),(1698,8265069139324829949967),(1699,1008926173768171580),(1701,1080965627274182828),(1702,824254950418817166),(1703,594274089419844137426158207116),(1704,1035914785915191329),(1705,14497276083),(1706,4169446097500835807249),(1707,14462706763836066160646),(1708,981863890114289680),(1709,1080993118353318063),(1711,131951865233469),(1712,14942313113000029519938),(1713,3468397745861227175958),(1714,3468397745862233817119),(1715,8043744286519219970071),(1716,3579091738697572548634),(1717,1441283832623259680),(1718,247617327739620402908436430882),(1719,747805852612901954708832616486),(1720,6863008500583537827867),(1721,15052993577442286829634),(1722,127005942538415),(1723,66498483964537087903039633),(1724,206723690020903),(1725,66196547657538609962229900),(1726,62128715587616),(1727,67706672017984205716922464),(1728,85771571437601),(1729,13208332681419566997542),(1730,6973711525362110013470),(1731,1080992567254687822),(1732,927827291655487521),(1733,13651032017342168522807),(1734,436900844861259805),(1736,7674566190327541407759),(1737,544750745893543643508466991252),(1738,2028456387020017684960776139390982),(1739,1026919682966642856),(1740,13208350699117684908079),(1742,1693485416991998058),(1743,1693485416723202106),(1744,8855491099955487432747),(1746,1080947480969617441),(1747,86871619936289),(1748,1080962878159519856),(1749,8855473044873370263623),(1750,927825092632322126),(1751,4169401061505166336032),(1752,981883686357368922),(1753,684626314707804176),(1754,8855477611153751400598),(1755,810742502202146832),(1756,837753100084912186),(1757,927827291655610446),(1758,1080990919330291919),(1760,1040450275608486038),(1761,47524322924691855586246767918727815190),(1762,8670987648569691291822),(1763,708167594684214036332414230550),(1764,62129588387932),(1765,810742502202245148),(1766,8855401009271242760281),(1767,114856808282388700995469372),(1769,1008923976758140986),(1770,1008892088639234076),(1771,1414162721943052317),(1773,1080987070233444441),(1775,120411020517559),(1776,824246153520562321),(1777,1035946124346056878),(1778,1966177),(1779,102815008759953),(1780,116010759012502),(1782,6789108968389319205000),(1783,115458788040793),(1785,56825306493165181198278796),(1786,1058448729051619482),(1787,86871888371745),(1788,927828391167115297),(1789,1035914782559707169),(1790,824250001341030489),(1791,842260002139545633),(1792,62871558931738411075223692),(1793,51680200884241),(1794,24830951459),(1796,53332421566496),(1798,1612350796187099206),(1800,6862837367098044964922),(1801,8892357580805170086086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518805 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1c03585490dfd 0x2640a18157811e 0x2b5c2a48a468133 0x2641a3808f00d6) (w 0x326410280568287 0x3040418ad905de 0x14fc27e814d029e 0xd1c084808f00d6)) (q (w 0x197c56e42078412 0x9f417781eb040a 0x123c3a988370bf6 0xc243a589730d1e) (w 0x60c0c4845715b6 0x8241a3806b02aa 0x10a40ab8145149e 0x50c084820709b2))) (q (q (w 0x2afa04cc099068e 0xd1c2a185490182 0x31c0a1c08f00d6 0x2eda0a2c0990292) (w 0xe545e9855f1542 0x104c2038209028a 0x23c0358099081a 0x61c28e8ad68133)) (q (w 0x51604c834700d6 0xd1c0abc1871481 0x2660a2809900d6 0x2eda0a1c0c70286) (w 0xe545e9855f0d62 0x101c20981430292 0x824047806b0132 0x23e1948ba680d7)))) (q (q (q (w 0x22ea04cc73b099d 0x373c42e414380d6 0x5940ad8760828b 0x205405287968293) (w 0x1f1c57d87d4840f 0x3d426342098f96 0x29461d42c780d6 0x63c3c4876b04ce)) (q (w 0xcce0358155031a 0x58c3c98d2f0f99 0xcde6fc883a82c7 0x1f2a1a3c16910cd) (w 0xd1c3ea436d82d2 0x1f2c0ad87ae87ab 0x11ce0b0877e88af 0x16c45ca82d31521))) (q (q (w 0x22ec38886e10e8a 0x1ac2e2861311e2 0x12de0bd879a894b 0x1f5a0a2c2f90289) (w 0x222a25cc85f12de 0x12ee0358d41014a 0x59c3c981770ee5 0x133e0358bba82cf)) (q (w 0x135e03581b70cc5 0x12921b6c36d10a9 0x325c3eb44a58706 0x11ce0ad847289f3) (w 0x21a227ec74518bd 0xfc442f44ff9966 0x12e443d451b9072 0x147e1c18b0a8973))))) (q (q (q (q (w 0x1db2292c5890d35 0x2e6a29fc7c702ca 0x15062af81a30ac2 0x1f3225bc4b710cd) (w 0x15266fb87b102b6 0x15c604880b701bd 0x178e3e383f10fad 0x1eba316c1710ee1)) (q (w 0x96c18c465f82ea 0x198e1f88da48cc3 0x11cc3c0816d0f3d 0x1a062bc83568cf7) (w 0x1da2344c04709ad 0x27f2351c779036e 0xfc443d470181f6 0x1ac1e983d10706))) (q (q (w 0xc6c178898e8e17 0x21e40db881a8e6b 0x206c34487d68e73 0x5c43b1468990f2) (w 0x362441d47498f3e 0x1eec0ba88688e97 0x1aa635487148e9b 0x1c5640881690f81)) (q (w 0x1d223b0c06b15f1 0x33fc1cf41498292 0x1ac57b47499352 0x1efe06182be8ecf) (w 0x71415f827d0c89 0x4ee035813a8c8b 0x119a09fc06b027d 0x1ac29b446780d6)))) (q (q (q (w 0x14ce03585328a6f 0x50209ec06b0279 0x1ac264414180d6 0x131e03584c68993) (w 0x14d2262c06b0989 0x1ac298453580d6 0x11ae035846a8a63 0x11a2236c06b08d9)) (q (w 0x1ac265446980d6 0xf3e03583ce8997 0xf321e8c06b07a1 0x1ac1e943cd80d6) (w 0x1fce035893687a7 0x2272323c06b0c8d 0x1ac4e747f980d6 0x201603588c08ff7))) (q (q (w 0x2d3a406c06b1629 0x1ac5a8481f80d6 0x20c60358ae4905f 0x1d5a339c06b0ce5) (w 0x1ac590475780d6 0x222e03588f0910f 0x308a309c06b0c25 0x1ac1a5489d80d6)) (q (w 0x228e035897c8697 0x2ed216ec06b05b9 0x1ac60948a580d6 0x22b60358b8c914f) (w 0x2f02019c06b0065 0x1ac5f548af80d6 0x22c603588b09177 0x31ba460c06b135d)))))) (q (q (q (q (q (w 0x1ac46748c780d6 0x23560358c36919f 0x2e42189c06b0625 0x1ac4cd48d980d6) (w 0x234603588d091d7 0x2d22478c06b1681 0x1ac5d0491580d6 0x249e0358d549243)) (q (w 0x2582459c06b1165 0x1ac3b7492980d6 0x224e03588928edf 0x298a495c06b1429) (w 0x1ac5b0492d80d6 0x25060358980926f 0x35a24a5c06b181d 0x1ac2e6494d80d6))) (q (q (w 0x25860358d3a8b9b 0x35924b5c06b1b19 0x1ac6be496f80d6 0x1cae035872a92fb) (w 0x351a4c0c06b1b91 0x1ac661499b80d6 0x26be0358dc6933b 0x28824ddc06b17b9)) (q (w 0x1ac6e149c380d6 0x5be035816e938b 0x1bb24e3c06b1789 0x1ac0ae46ed80d6) (w 0x273e0358e0282bb 0x1bc24f8c06b1b5d 0x1ac46f46f180d6 0x1ae0358d6291bf)))) (q (q (q (w 0xca4fcc6e11115 0x1b5423549fb8496 0x34b420c87c09413 0x285612680328833) (w 0x9224bcc97908d9 0x14644284a17990e 0x225c69545198706 0xdc09f48978276)) (q (w 0x28a65b483d09443 0x1a9a45cc8b90a69 0xca51ec4930932 0x335c5404a3f9aea) (w 0x2782520c26b0492 0x11c1e849e18186 0xfa427185349497 0x2966075813c949b))) (q (q (w 0x1a7250cc1dd1431 0x10e458e4a638882 0x166c16181e894f7 0x26f429a41e98386) (w 0x3ec0c0814c8b37 0x29fe34c831e937b 0x188c0ce82f30631 0x6bc0da81ed03e2)) (q (w 0x1a64332823f047a 0x222c4a18530951b 0x21fc0734a958912 0x37c43f8076953f) (w 0x2a9e08e80769547 0x50455bc8e30ce5 0x2b0617c84ce957f 0x1d52561c989110d))))) (q (q (q (q (w 0x1a6433947558286 0x2b460f582e49597 0x93c2dd8af307c5 0x2bba569c205009e) (w 0x22121b8c37106d6 0x60c4ae425d84ba 0x19de33b83e4910b 0x257608580851401)) (q (w 0x306a56acc8f0dd5 0x7142c24ad7840a 0x76c2f88cde95b3 0xdfc26541db8afa) (w 0x16ec2e988dc95b7 0x2b76217876091bb 0x132a56fc6d50ea1 0x8a403b4ae3885e))) (q (q (w 0x15145224ae58446 0x2bde1d783968a8b 0x20b257cc23f0065 0x84c16d4b15850a) (w 0x58466c42db8432 0x2cae217846c9643 0x189a5a0cbf7098d 0x4dc2364b4984be)) (q (w 0x10bc2634b4f8996 0x1f663ec882096a3 0x2d7641187310f61 0x225e4d788971041) (w 0x2d624d7c177139d 0x1d5a5b0c5b9075a 0x9f45be4b698e5a 0x12ee0b084ba96ef)))) (q (q (q (w 0x22ba5c3c2050e69 0xc0c49f48af885e 0x2e4627684ce971b 0x2e8624780a708d1) (w 0xf3a100c20119a1 0x194444345198a32 0x1a725d2c42f0ca3 0x1b7427584e9070e)) (q (w 0x221c57d8343067e 0x235219fc3830df2 0x66c2d94afb8ab2 0xc8c19f4ba7832e) (w 0x2e9c21786f915f6 0xc8e1c188870e1a 0x2a4219fc0470281 0x2b1430946f99586))) (q (q (w 0x2b0e2848d769523 0x4ea562c4e50a65 0x107403b4afb9112 0x244090441d8052) (w 0x2ed63888612975f 0x17145a1c1431685 0x72e0e582489777 0xf841f1838f1919)) (q (w 0x74c3834bc191c2 0x2f1635e888a8e0f 0x23aa5e5c3831521 0xc2c0d54bcd89ca) (w 0xe0c2654bd1861a 0x20645edc42f17a7 0x1f525eec80f1016 0x2f6e3e387cb17b6))))))) (q (q (q (q (q (q (w 0x1b7e36f872d1489 0x120e24184870d4d 0x23aa5f0c0831491 0x5c446c4be589ee) (w 0x2826504888a91b3 0xee40904be98682 0x85414b8a3097d7 0xc7c06581d1000a)) (q (w 0x31aa002c13f019a 0x32e1f083e306d6 0xaea066c54f10f1 0x21d46818da9053e) (w 0xbc449b41d1837e 0x1f5c48c877c852f 0x1eec0ad874d02e2 0x7460e8830d052e))) (q (q (w 0xb9c043836b940a 0x28320e8c1d103fe 0x27943dd82c1167a 0x36a4085885f09da) (w 0x1eec08281bf03a2 0x36a20e8c36b01fe 0xa7c1248a930446 0xb041618da886d7)) (q (w 0x7460e88c3e8e9b 0x1a3c002c0050635 0x229400d86370c5e 0x584323888b0286) (w 0x21cc3f688350fae 0x279605f81d0906b 0x20d424787bf10a5 0x74415a82b70142)))) (q (q (q (w 0x1efe3a6879d13ca 0xb9a4f2cafb0635 0xad43df81ff06d6 0x20d215ac1d1056e) (w 0x19343ce8853091e 0xad405f80a1016a 0x56c3fd41d183a2 0x289456087d8856b)) (q (w 0x37c66380c70142 0x26a42808015069a 0x2b0c588854b09be 0x32dc1bf81ab0136) (w 0x105402783e3067a 0x54017806e86d7 0xa6c04647bf875e 0x20c152483581c2))) (q (q (w 0x2b4c188883501a2 0x6ac017806f0736 0x2ae419d844f08a2 0x32c3df85d91542) (w 0x10540278cb7075e 0x1b5444540cb86d6 0xc461648456854b 0x129c58880c70e4a)) (q (w 0xdac065854b0902 0x13c1f1833d127a 0x2ed42d940cb882a 0x2c4454280e086d7) (w 0x31a227cb3b040a 0x152c24084a7137e 0x6ac03d844f0c6a 0xdfc22b810d0102))))) (q (q (q (q (w 0x13c1f1833d196e 0x542227c41501d2 0x2c442a547258166 0x20d6268838f0f7f) (w 0x1d442358d670f95 0x2bd4518c2a5137f 0x31c014806f01b6 0xcf424084a71622)) (q (w 0x32dc41a804f07c6 0x38044d44a85882a 0x6ac542854b022a 0x32c3928835089e) (w 0x24840278cb7082a 0x944137826b04e6 0x45602688f88197 0xc62227c4811009))) (q (q (w 0x1e9a392c7d905ee 0x20d63cf87af16de 0x23e6410845711f5 0x1c942fe845b0ea2) (w 0x434068808d04fa 0x1a3c3ab872d0daa 0x222c37088350286 0x231c22b889281a3)) (q (w 0x38405087d905ee 0x222c370883501a2 0x88c2dd898f0a9a 0x353c0378227043a) (w 0x11444b180c709aa 0x9444d48ab90676 0xebc1cd84df06fe 0x352a068c33d0a96)))) (q (q (q (w 0x24403780e7044a 0xf6c0688c93002a 0x152c30a81150196 0x27fa068c415089e) (w 0x39c06f8d4b016a 0x1144048850c822b 0x3441f18063022a 0x113c30a854b075e)) (q (w 0x19ca068c0cb082a 0x6b411f821d8cca 0x45403e8225857e 0x352c4ff8033016a) (w 0x5403788830062 0x152c2808aa109aa 0x3441c78b110c2a 0x1be0658251082a))) (q (q (w 0x1d0c15f808709b9 0x352c4ff8b37016a 0x14ec5508883069e 0xf740318bb70c2a) (w 0x1bc065841507c2 0x352c11289fe81a3 0x45403c807d01ca 0xcc30a82510a76)) (q (w 0x129c2408a3081cb 0x352c0ea857d19ca 0x17fc1e0822704f2 0x129c58887f5018e) (w 0x17c19e80e50a96 0xf74018804d00c6 0x32c20a861507c2 0x20b202fc0d100de)))))) (q (q (q (q (q (w 0x133a031c85f01ea 0xc8c42a406f85e2 0x934027883b12ba 0x31c4088d39035a) (w 0x5843c980b5016e 0x1d6443387cd1222 0xc64128831b0cfe 0x20c04082e905e2)) (q (w 0x59a065c6730d32 0x55406580b3087e 0xba417887590636 0x19cc34c80830102) (w 0x34614b82e88197 0x1f340b080830102 0x39605a80bf0f26 0x45630683ab0981))) (q (q (w 0xcc12984cf0502 0x185c2d18a490bb6 0x221c4c487e50196 0x19fc15781cf103e) (w 0xc6407288110142 0xba4339869905e2 0x32e41180830102 0xb72072cb570ce5)) (q (w 0x253c6eb4225850a 0xb761388c88844f 0xebe52189751779 0x18820e3c1c70b05) (w 0x4dc38e82d905e6 0x19cc3188a2f103e 0x42c61e8a0089ab 0x160e0c58ca08a1b)))) (q (q (q (w 0x81412581d511cd 0x1084204805883ab 0x1c9607f811e80b3 0x1f6616182c11b61) (w 0xaea3fac04707a5 0x285241ac2c10512 0x30b2441c25104b6 0x6aa463c0af12f2)) (q (w 0x2b8412488fb84da 0x26cc41b49758512 0x25e641c88431082 0x369c3c981610f99) (w 0x27664ec88649463 0x252618e894918bd 0x1b4c3b38ccb08d1 0x96c54d4a858eae))) (q (q (w 0x1f5c27c85e49537 0x2b4e1a08b2a9573 0x1f5a570c3b3005d 0x37344344afb84b6) (w 0x2cde12d88449657 0x1f4a59dccb10f99 0xe244314b3d808e 0xffc67588688713)) (q (w 0x2d5e10285ba87ff 0xcea482cab71209 0x2dbe20f8415107e 0x6aa5dac3f507a1) (w 0x24f25f6c1d7144a 0x30fa17dc05105f6 0xeb41f14bef8386 0x89c40643ad87ca))))) (q (q (q (q (w 0x241e48387c6844f 0x5325fbc4890a65 0x10cc5814c03830a 0x882581cc99082a) (w 0x96c6d042218ac6 0x304e1f383d0981f 0x2dba4b6c20312d9 0xb0457a4b6f8836)) (q (w 0x305e07c8de095eb 0x2b0a0f4c27703d1 0xeec1d84277831e 0x17e0c8805e8763) (w 0x291a1ddc12b1389 0x156c38349c582aa 0x1c3e028870e8e0f 0x26fa531c32714c5))) (q (q (w 0xc9c6ca49bf88aa 0x237610288dc9587 0x1c1a60fc4890ecd 0x25145fb4c2384a6) (w 0x30de3e68c258636 0x34e2356c6ad079d 0x9443624c3b9296 0x36dc01b8a5c8d8b)) (q (w 0x1f4c68b89d298df 0x17ea63bc7c90fae 0xe43be4c81885e 0x321e12c87728073) (w 0x32360aa81230cf5 0x2072647cd930245 0x325e3e3883901ea 0x24825e9c0f517a5)))) (q (q (q (w 0x223c3014ca184ce 0x31b43e94caf90d2 0x1f5c13387629967 0x331e05b8dec9987) (w 0x4c668c8ab0ae1 0x1f3266bc1551b4e 0x11c4224cd99a8a 0x2dc0464ce58fae)) (q (w 0xbe418487a699d7 0x344627288389a13 0x119a47dc27111f5 0x2d44f94d1d8682) (w 0x34ae01884d69a43 0x8862dc82210b81 0x2bde2a58af70b71 0x1f4a696cdab1089))) (q (q (w 0x14c2697c817015e 0x1e62298c5330cc6 0x347423488170152 0x1ec40b887728cc7) (w 0x2a2c4494d1d9b02 0x14dc1f68d729a77 0x9bc52e4d458a66 0x2a4c06e4d4784d6)) (q (w 0x3526041807d05be 0x15341e98a811a2d 0x91c445836b0d7a 0x7ac3e487c70062) (w 0x29bc59d84ce9a2f 0x4c3e8807510fe 0x329468b4d4b9a8e 0x352c02787c712ba)))))))) (q (q (q (q (q (q (q (w 0x37b466380e7010a 0x1f5417780910026 0x1f2a652c0ff1492 0xe0c03084211af6) (w 0x335c2eb8d170bea 0x185c027841d0f8e 0x32940eb81e512ee 0x352452482ef0faa)) (q (w 0x4c0cf87d101fe 0x5546a385490f9a 0x10bc104441d85e2 0xe643e48c950f96) (w 0x47c26f802919ae 0x13c6ff80910246 0x5542a487cd0fa2 0x2a7c091420999e6))) (q (q (w 0x93407f809103ae 0x351c00980750fa2 0x152420e820912ef 0x25dc036420982aa) (w 0x1b66a38013033e 0x292420ecbbb0fa9 0xbc418a8d4901fe 0x32524bbc013033e)) (q (w 0x221c3e5870d1a6a 0x13c0f587c71796 0x1b44c787d509f2 0x18543eb897719e6) (w 0x3232036c1550412 0xba403e88f109be 0x185427c867b01fe 0x292431587568413)))) (q (q (q (w 0x9243e080ff035a 0xb3411888fd134a 0x18545dd87d68c57 0xeac27d49778faa) (w 0x351c3158976934b 0x28c433d830b1b0a 0x28c4104862b85e2 0x31da104c62b19e6)) (q (w 0x2243098a97119a 0xacc15b81c51812 0x1f2a159c1ad13fe 0x302415bc10b1722) (w 0x1d5c4a382ab04fa 0x6b415989e70f82 0x18546878249009e 0x152452e81ff0f3e))) (q (q (w 0x2a42159c2f10412 0x133c26f84db06fe 0x1f2c08582ef03d6 0xbc43ea84f91722) (w 0xadc524462b8c2a 0x18ae178862b056f 0x18aa4bbcae100e5 0x15243cf82b3053a)) (q (w 0x13c68789768567 0xe62315c415196e 0x34124bbcae10056 0x1dc00a839d1542) (w 0xe621ceccf30fa2 0x18ac4bb839d0836 0x10743eb439999e6 0x18ae30a87d6873b))))) (q (q (q (q (w 0x1f5418484ed0df2 0xe6464a8cf30f96 0x8242a4879f0566 0x68403642b382aa) (w 0xc241ce406d8412 0x221c51d85f88413 0xb9c2a6827d0733 0x8c410488fd19da)) (q (w 0x8261358273059a 0x9cc27c82f11685 0x824178829d056e 0x1b43cf82b31a8e) (w 0x1b46c2849e8413 0x1b46c28a5b0412 0x244392406d8412 0x137c18484ce8413))) (q (q (w 0xace3e889a90f3e 0xf3a15bc9f91729 0xd04706439d8706 0x3b469387a6893f) (w 0xdf237ccb891042 0x7cc421435b86b6 0x25de0f985cc91fb 0x1dc24fcc1650ed1)) (q (w 0x2142294a5b82ca 0x482229c09d01be 0x203a548c08700fa 0x59453f4a9f9ae2) (w 0x20e2570ca8f0efa 0x1eea5a1c837174a 0x21e25c4c7d702b6 0x214c42f887b1366)))) (q (q (q (w 0x2e9612d85e69723 0x2174423849f10b5 0x2b745fa8650893f 0x442b74847885e) (w 0x3bc17b85cc8023 0xe841d485ac97eb 0x584588875e8b5b 0x31de3b187771222)) (q (w 0x32363bf81750f25 0x32340bd816d0f61 0x20ac2a78828994b 0x30e661c881899af) (w 0x23a2676c4891161 0xdc419d4d0583e6 0x2cc5924d1798aa 0x34d635e83d29a4f))) (q (q (w 0x2a3a6a3c65b03f9 0x1f5a6a4c4150826 0x1f026a5c77d02ca 0x10342a549f993f2) (w 0x1b7c163440d895a 0x2d5460c42c7885e 0x3e45274d4f886e 0x355617f84ce949f)) (q (w 0x5e61f981791161 0x4f25b4cb690bf9 0x23cc2364ab7956e 0x357622280de91e7) (w 0x212a6b1c3090f6d 0x212e2ac885719fa 0x1f2a640cc810ee1 0x26cc3bd4a5b94b6)))))) (q (q (q (q (q (w 0x26cc3ea4cfd8ef2 0x1f5a6b2c7d30f96 0x33ba6b4c77d006a 0x340a677c88b1162) (w 0x158415e82bf03ca 0x340e5458920857b 0x35c63eb816910d1 0x35ee0f582511259)) (q (w 0x35f6411876f10d1 0x35726c0c26711b1 0x32f44b94d5d8892 0xd5608583549b0b) (w 0x255a5f7cbef0aa5 0x1ed26c4c0850102 0x31726c6c7d102b6 0x15240a4841f0836))) (q (q (w 0x1d8262ecd8d0cf6 0x2240458c090df2 0x33ec160842909be 0x2f4550845708f2) (w 0x129c62e8d8d0a96 0x33ee2a481550cf6 0xd346498351109d 0x2c5c253854b19f6)) (q (w 0x15240aa8c5d017a 0x16741ad4c5d8cf6 0x1d5a1adc05b038a 0xd6c1ed837d0fc2) (w 0x1fc15f84dd0a42 0x37c649807d00f6 0x12b400a8c430a96 0x15240aa832f0c2a)))) (q (q (q (w 0x1ee62e81490cf6 0xa3c2fd86f91681 0x3a456e435b84fa 0x10bc1ad837d811a) (w 0x137c063844708a2 0x15242a58aa108ae 0x317403d8d8d02aa 0xaec06a837c88a3)) (q (w 0x31c21d842f06b6 0x115c26f867b18ba 0x114419d83bd00ee 0x1ec0aa854b1542) (w 0x19ec2a4814900be 0x279c08640d59b1a 0x35c06d835b011a 0x10ec22b8077085e))) (q (q (w 0x2c442558aa1077a 0x31c0aa80d500f6 0x17c05a841518ba 0x52433d8d8d0a92) (w 0x315c188410d89be 0x722188c33d018e 0x4c06d85a11822 0x31cc1d9804f00ee)) (q (w 0x185418883dd122e 0x1ec08684811622 0x55405a805f01aa 0x105462e8d8d0cf6) (w 0x346203dc1490a92 0x211a06ac60d1866 0x1be16387a700de 0x2a8462687a315dd))))) (q (q (q (q (w 0x26043dc806f08ae 0x1ed40a4841509be 0x176c2a4807b0f4a 0x71a037c7ab0f3e) (w 0x4c02783db195a 0x4361d9807700e6 0x4341ee833d0dc9 0x120458888d10f6e)) (q (w 0x1ed43d5805f082a 0x1bc2a587a50bb6 0x11cc2a4841500f6 0x1eac3cf81550292) (w 0x34244c8803280df 0x43618d8d6b05e2 0x2fca0e3ca8d0ce5 0x191a0e4ca490cea))) (q (q (w 0xa9423642c7815e 0x94412d89fa8623 0xdf6684893686b7 0x34221d9c1a11561) (w 0x231a1dec2f105d6 0x15f2228c33d0062 0x79466f44738be2 0x79c2d041e58afa)) (q (w 0x30ec61641e786f6 0x1a64471867f063e 0x122430a87b086f7 0x1eb463686050f76) (w 0x2014221860a8957 0x1a3c18c8b7b0d4e 0x17942c981430e8a 0x3422256c1430e36)))) (q (q (q (w 0x282c290c2f105d2 0x354c21c808913da 0x31c05b8def0a4e 0x1676240848915d2) (w 0xbc42908cf90d0d 0x14866a9837d126e 0xdf41bd8aed0f3d 0x123c3bf87a50ce6)) (q (w 0x16743d885210f5a 0x2bac30645a18902 0x1e843d38d091866 0x4346e545f18f52) (w 0x17c461f89e703ae 0x50c34787451006 0x1eec2d08af5016a 0x123c3bf8485091a))) (q (q (w 0x1ec430a85210f5a 0x133a086c4810b3a 0x18543d88d090a5a 0x24fc3014521821a) (w 0x133c30682830886 0x11e42148d090bf6 0x12043d487a1016e 0x1cb40a187450e66)) (q (w 0x14843dd87a70eae 0x12ac35289228b3b 0x2eec30682830b96 0x12342428d090be2) (w 0x14843dd859d0f5a 0x1a3c39987450e5a 0x1ea43d981430eae 0xa642f844ab8f4e))))))) (q (q (q (q (q (q (w 0x50c339868f0e8a 0x18543dd8d090f4e 0x375424a80c9093a 0x32608684ab0efe) (w 0x123c06389c50cf5 0x2fb214cc10d0efe 0xbbc17480e1043e 0x161c2be808900fe)) (q (w 0x153463686030f6e 0x10a42fd88d504fa 0x12043da80b708f2 0x18543dd810d02aa) (w 0x1d5c39681430e66 0x382255c0c90532 0x22403f8c09144a 0x2340498c088a43))) (q (q (w 0x177c30640938a42 0xe9c2f345218632 0x2dec57586a711e2 0x16542908303062e) (w 0x1eb424684850c06 0x1c6c39987450956 0x18543dd81430d1e 0x4343d487a10f66)) (q (w 0x12ac4cb85488957 0x32414c810d02aa 0x2af43bf40c9900a 0x57e0af85ba821b) (w 0x235214cc04d1265 0xe0c31186fb0aa2 0x71454044ab870a 0x16860c18cda8b3b)))) (q (q (q (w 0x338a2f8c189087d 0x18544114675830e 0x1ae635c89008dcb 0x65c0cd8cf10fd5) (w 0x219c15b883a8f43 0x2840748b468f47 0x13841f686a68f53 0x293451e87671162)) (q (w 0x24823d5c88b1286 0x166c1e747ad84aa 0x137426c837f09be 0x375c4a78a588b37) (w 0x1f8614d89828f67 0x30fa3f5cb7b126d 0x12443b348c7838a 0xfdc0ce8d610d4a))) (q (q (w 0x200c61a825f07fa 0xf8a1fbc1430d1e 0x226a1fec24d0aee 0x101c6394577869e) (w 0xb9c1118d1a880f 0x1a960e282491a26 0x50235cc6b91769 0xbe45dd489b81ea)) (q (w 0x253e1848bba9203 0x2d2a4c0c27d1a25 0x1ae43c64a3d978a 0x7842c4803100a2) (w 0x1d7c13388c70f32 0x31423e8919067a 0x18543ce844f0f0e 0x24a41fc84ac83c3))))) (q (q (q (q (w 0x15346ad879b0b8a 0x1d7c2b98b650366 0x1e0c23e8919067a 0x234c22787950f16) (w 0x18543ce858903c2 0x249c524879a8367 0x37043c6808b020a 0x1d7c13381b30f32)) (q (w 0x113c2f784791232 0x378a0d9c6150f3a 0x1e620f0c0570cce 0x96c02b86671282) (w 0xc430a879d0f0a 0x4140a981e10f0e 0x113c0d985ef00ba 0x1d7c0c48a468367))) (q (q (w 0x1e0c0e341b38366 0x15a0e3c7950f16 0x1d0c0a686670312 0x113c0e3878708f2) (w 0xc42f781b30f12 0x23643bf41c78462 0x17c40a6875f0306 0x6cc3c481c70066)) (q (w 0x99c0a981b38bde 0x71e2f786150f3a 0x1e140a5825b0365 0x71c3af89190312) (w 0x6ce2f786150f3a 0x6cc22785ef0d0d 0x71e17c89368367 0x1d140f0c5210c05)))) (q (q (q (w 0xbe40a1868f0e66 0x1e2430a879d07f3 0x17be26f84ce8a43 0x311a28fc54f0a3d) (w 0x6c40dc819d134e 0x1e1412d8047047e 0x1c3428f879b1ab6 0x19cc44386e10cca)) (q (w 0x1e642a9878d1116 0x1e441ae874918ca 0xc0c3bf85011352 0x1e0c2f78309060e) (w 0x113c3cb87950f16 0x6cc3c086150f3a 0x30320d8c4df0a42 0x2c0c3c88a3d067a))) (q (q (w 0x1e5c20a841b0f1a 0xd762d1844f0362 0x152c0c7894f0efd 0x6c430a879d06ba) (w 0xc2449b435d889e 0x147e0aa818f0efe 0xc642f38b8d0bd1 0x19cc0a186990e36)) (q (w 0x10f43ce878b0f06 0x9243408c0c8bcf 0x96c0198d5b040a 0x326420f85e704a2) (w 0x1e6c28f854b082a 0x1e74227879706ba 0xd760d885210c2a 0xd741f3851f0a95)))))) (q (q (q (q (q (w 0x1e720d8c44f0362 0x6c43af81651942 0x6c630a81b30f02 0xd7601b8a291441) (w 0x133c39584bd0ca1 0x348c16b44bd850a 0xa1433f86310b6a 0xf3429784c88a3f)) (q (w 0x173418b892c8a43 0x1384271898c8a5f 0xeb40148b0c89c3 0x8cc16b440b8816) (w 0xc5c119c2850b6a 0x1e3c65d880489c7 0x5546d38c8d16b6 0x2ecc32845e78f26))) (q (q (w 0x202a340c285044a 0x206a35cc769006e 0x1e423bfc79d0152 0x11ac236842f091e) (w 0x1e1605281b088d7 0x31a3c5c0471135 0x1e14692478f88fa 0x1e560b288928f0b)) (q (w 0xf4a3ccc04b02a5 0x37bc299479b8706 0x231e66189209137 0x2ada469c5931385) (w 0x25bc40e4927808e 0x1de24a7c9271072 0x247c3e14a2982ca 0x21ec191885e949b)))) (q (q (q (w 0x1b2c5ee4ab18fae 0x1d8c0b0875e956f 0x5dc0b2878095d3 0x6544464ae995d2) (w 0x263a446c1970332 0x10bc46a4aeb8406 0x229c1d288f09607 0x10c31286b7113a)) (q (w 0x1af41e683d1003e 0x172c47846b79116 0xe1426545cb89d6 0x2f541e7438581e6) (w 0x2d061368cf4913b 0x22e61f988b91441 0x894142823901c9 0xe601c8844971b))) (q (q (w 0x20b243ec87d15f1 0x223c34d4af991ea 0x2ece07c8d1c8d37 0x5540a8814d009a) (w 0x2f76028893297ab 0x24da15bc4ed056d 0xbc45238c1182aa 0x1c2c4334c3b931e)) (q (w 0x11e42a38365067a 0x210c0188a9708fe 0x291c4d6888b0d7a 0x155408280c102a6) (w 0xa340d58a0310ba 0x30ec102887103fe 0xa8408b83148e17 0x291c38582e9011a))))) (q (q (q (q (w 0x30ec08280c103fe 0x34604580d08e17 0x41452381550e16 0x45c150809e8e17) (w 0x11e404680d3089a 0x1a3c39a409f85d2 0x6b412382ab12e2 0x27c13e85550afa)) (q (w 0x5544d680d1152e 0x54c38585a3148e 0x34204fc1050182 0x3460828a4702aa) (w 0x11e4069c4811385 0x30404f80d10b0e 0x91c14b82e4813f 0x554190828f187e))) (q (q (w 0x27c0608a4702a6 0x41c554409f820a 0x45e0aa8b5a81a3 0x6cc150c4a70d0d) (w 0x12c08b8d1d0e76 0x554060814d02a2 0xb96142881e8367 0x51e309854f028d)) (q (w 0x16ba226c8411086 0x184c3888bcb179e 0x1c2e24488548b5f 0x1cee16b8a530c19) (w 0x333204bc097024d 0x37a423c41278b12 0x208c4f8881c9407 0xb9440d4a53905a)))) (q (q (q (w 0x2f3e02181409553 0x1832077c0ef15b9 0x1cf24d2c60f134a 0x7c57142a5854a) (w 0x1864079813d1877 0x22c43b3835f09c2 0x1b8431782a5015a 0x56c6154c439116)) (q (w 0x2cc38a4c478f4a 0x1c5407c8b4c98bb 0x319613b8b10969b 0x205405980810e2a) (w 0x55406e80e7188e 0x2e7a646cc470122 0x37a656c1dd053e 0x5540598cdf8122))) (q (q (w 0x152a678cc47089e 0x27408d8cf59932 0x3d44a984c68237 0x31c403842f05f2) (w 0x140440780b719f2 0x32642a584df023a 0x2054623811b01be 0x220c18c44c782aa)) (q (w 0x2e7c0a181d70d1e 0x2e0409182a305e2 0x37c62380850102 0x141c2a5806102aa) (w 0x185440d811b098e 0x9c67887c10e2a 0x32346238155102a 0x2040904061889e))))))))) (q (q (q (q (q (q (q (q (w 0x317462381550a0e 0x75e64680cf00c2 0x37cc4ff8cad00ed 0x2cc38a80811932) (w 0x33c6238155102a 0x337c646806103ae 0x186623844f02aa 0x152a067c8011021)) (q (w 0x33c4d481d7889e 0x311c0aa881500ca 0xb12032c061002a 0x20407040cf853e) (w 0xa8e0aa80730a86 0x33c151806903ad 0x55403280130226 0x311c03080151352))) (q (q (w 0x35c67a4069902a 0x27600a89a9013a 0x26a401480670f7d 0x1a40904067802a) (w 0x26a404e80670252 0x546238155102a 0x2d34623406180c2 0x27e2030c06100ca)) (q (w 0x37a030c0610642 0x1960148b110236 0x1e1c19081610f81 0x2dac5f9406180c2) (w 0x1840e3406983aa 0x370420c409d900e 0x1ccc63640cf8142 0x205c40d80d78286)))) (q (q (q (w 0x1bec37941138c2a 0xf3c00784c3134e 0x28845c58bb5073a 0x20243ed87690d72) (w 0x1af4317880b00c2 0x46e3ab872d1116 0x3c26180030bf5 0x4f41e883cf01e6)) (q (w 0x20243ed8647120a 0x1af4317880f00c2 0x75e3ab872d1116 0x7ac40382f90b99) (w 0x8042ec85bf1356 0xa8e1bf83831032 0xf34571833d0f1d 0xc405081370546))) (q (q (w 0x206413089288547 0x3a44d38069033a 0xa8c03588a5100e 0xc466480430fde) (w 0x106c602880303ae 0x1f6c40983e70236 0x113c3e080611012 0x203c40581130ace)) (q (w 0x1af40a187330d1e 0x206c190888b0dc2 0x211c40340698c2a 0x31c17882f903af) (w 0x152c26f8749099e 0x44c2278815031e 0xfd408d42a3901e 0xa8a08dc80b0ed2))))) (q (q (q (q (w 0x185440d811b00d2 0x159c19087c1101e 0x328440d40698226 0x152c0c786150ed2) (w 0x1a4280844f00c2 0x2e2c5f383ce8237 0x1f0403087690d72 0x18bc280880b0642)) (q (w 0x107c6a742a38d7a 0x205444582a31932 0x1a608d83e700d2 0x10543b480611941) (w 0x46e03484131036 0x2b0440782f103ad 0x103426f8501099e 0xc432380cf031a))) (q (q (w 0x1f04030834f07c6 0x113c33380c70642 0x33e034811b0226 0x152c0c68abd0f0d) (w 0x50c39980cf1352 0x1a408d8667018e 0x1a6089844f102a 0xf841fe8cf70be9)) (q (w 0x17d2067c04f082e 0x208a089c3cd07ce 0x1f0a08dc7a702ea 0x72a0ebcd390b6a) (w 0x180a0e5c19f03fe 0x6ec15542a3970a 0x122446841bb855a 0xe765c68abe858b)))) (q (q (q (w 0x27f21fec42b11a9 0x1f4091441981f2 0x111421d442b85d2 0x131e14e82908987) (w 0x147a283c0a91485 0x50c339868f0c12 0x2874522454385f2 0x10ee223843a8bb3)) (q (w 0x2662304c8e70aa9 0x1ae6082898f048e 0x932379c105171d 0x76e2aa805103b6) (w 0xabc178897113d5 0x76c0d683211332 0x2f8405082fb02aa 0x4d4028810502a6))) (q (q (w 0x76e1028704826b 0x23ec0a681830c2d 0x29245c781c90106 0x320c5408555020a) (w 0x4d40ed8249026a 0x320c37981aa83b7 0x4d40ed81c1048e 0xb84608814e83b7)) (q (w 0x1d52170c2f10496 0xb8617882e104a2 0x173e2a886a90b9d 0x239a354c48d0e0d) (w 0x2ab450446f38d72 0x31c5328cbd0e0b 0x11aa38ac6f30aaa 0x207c13e8b07155a)))))) (q (q (q (q (q (w 0x1d5c36987051972 0x4140a74705818e 0x155438a8705030e 0x55449046f38de6) (w 0x284379470582a2 0x1ae412682510e0a 0x1672170c1db05c2 0x76c17081c50c12)) (q (w 0x51a09ac033026a 0x1644301459d8b8a 0x1ae62a78b028c13 0x1b8c438898b1a66) (w 0x68c0d48b57013e 0x21642b18561034e 0x232406446f38abe 0x1a3c33082f10612))) (q (q (w 0xcc30a88750286 0xa0c06a46f38de6 0x22844c4868f09d2 0x221c0a184cf0ca2) (w 0x10bc41987e70eae 0x21644c5861510ea 0x68c379882705f2 0x198206ac1a70352)) (q (w 0x55466d47059596 0x236444987b50e2b 0xcc48c877704ce 0x1e1e06282f90e0a) (w 0x9642fa84231b6d 0x69c0d181a904a2 0x109a3c7c5630ac2 0x1bcc06a88270f0e)))) (q (q (q (w 0x96c3c7887481ab 0x1e1e35c88708de7 0x1e3e2af856316ae 0x9f42fe85690c0d) (w 0xa940508751153a 0x1b4c450898b085e 0x69c69987570e5a 0x16ea2b4c1a90346)) (q (w 0x158c2af803b1612 0x84e10981fc8f7f 0x97411e80470801 0x197436087bf0426) (w 0x237c1d486a70d42 0x21c430a8875193a 0xb3429388330aae 0x15a4242848d0d72))) (q (q (w 0x257c3c780330de6 0x297442c861313d2 0x69c4c58d3301aa 0x1e1a109c1a30352) (w 0x7ac571837f14ae 0x158c44385cd0dba 0x209c07a82f91a66 0x68c0d481a71316)) (q (w 0x35452e88590426 0x84e0d481a3034e 0x21d412ecbbb10e1 0x17340f586150b76) (w 0x157c41382f901ea 0x35452e88590ac6 0x10060d481a3034e 0x84c2b18b571bc5))))) (q (q (q (q (w 0x181a200c55f0802 0x2d9419e8c0d0902 0x162420088710a9e 0x1d5c38188a10426) (w 0x6a40d181a71a66 0x5944e74213884e 0x2e4c52544018eee 0x10045b78047047e)) (q (w 0xcc379833907ce 0xce62af85610dc6 0x157c0238b7f047d 0x10bc5a744018ac2) (w 0x8fc01883e106fe 0x15ec4c581ad067a 0x100441f8c4f0afa 0x1b744af86bb0672))) (q (q (w 0x1d5c44386130da6 0x84c37180330de6 0x15842af80d514ba 0x21640d381a90346) (w 0x1d5c4a38d3881ab 0x68c627898b102a 0x6b406a81a70352 0x84e2af85610afa)) (q (w 0x129c5ca84df0a95 0xabc10381370322 0x221c1f389470dba 0x21644388b4b0eae) (w 0x4ac0d481a718de 0x1c8219cc8150346 0x2d5c41382f901ea 0x15a642c85630abe)))) (q (q (q (w 0x320c2b48bc50671 0x6b440a8213107e 0x158406a85410afa 0x15842af8b6d0abe) (w 0x28458b82068427 0x19ca103c815055e 0x1e6c41f43398cfe 0x21644368a2b0426)) (q (w 0x21c42b485408427 0x21d44e9886d0426 0x184c38186bb0c2a 0x2134103833d0eae) (w 0x35440a83391a72 0x6a42be871e840f 0x15840d381a30abe 0x21d43ab88a1035a))) (q (q (w 0x2d1a103c2070c2a 0x1ea449b42138142 0x1f4417c872b1486 0x2054339867f040e) (w 0x26d43cb433981aa 0x69c0d181a9157a 0x1d5c4508207059a 0x68c0d481a71316)) (q (w 0x15a452288268ad3 0x6a40d188591316 0x20543ab872d034e 0xce441340d581aa) (w 0x15a62538bfa8673 0xcc37989c51241 0x81c3e88339013e 0x71c41340d581aa))))))) (q (q (q (q (q (q (w 0x21d45ab825c840f 0x224c37986150066 0x9762af82070ac6 0x14040818bfd1951) (w 0x97417883090f6a 0x32a2103c0d5040e 0x35c43a425d8a02 0xb8441343398c2a)) (q (w 0x6b469c85b50fa2 0x21b437188150afa 0x15842af898b0672 0x251c0d381a90346) (w 0x4c460942e18eae 0xcf428082af0a96 0x15ec52e8d8d035a 0x28ac0d9883f0afa))) (q (q (w 0x81c0aa856110da 0x157c4028481102a 0x6a40d381a301aa 0xce663684268367) (w 0x1d5c4a388a10366 0x6ce17086130d76 0x34ca170c3e70a95 0x22840d986e30672)) (q (w 0x68c2b0855f0eae 0xaba0d9c1a70352 0x34cc0db89410262 0x209c22f8a5d0a82) (w 0x1d544a382f105f2 0x81c0aa88150eae 0x6cc01986f301aa 0xce60d381a90346)))) (q (q (q (w 0x55406a89b91b19 0xbc43aa4427840e 0x1e5c08080910246 0x5544dc8a5d02c2) (w 0x68c01986f3040e 0x109c28081a70352 0x3560d980d50672 0x6ce2b1855f0d15)) (q (w 0x20142408ddf1631 0x3540d381a30352 0x1c1c1f78146840f 0x24840f5830704a2) (w 0xe2439a831b1006 0x2c6424b8603013e 0x50c40288a10d1e 0x6a40d187e70eae))) (q (q (w 0x176c06a8863034e 0x158c2af8b5710e2 0xdfc089883e8673 0x16ec11081b31af6) (w 0x11f419e88cf10e2 0x120458c82af0142 0x20140db89470d76 0x2e6c69987570c26)) (q (w 0x15842af83390066 0x81c40a80d50ac6 0x44e0d481a70346 0x1c04383840114b9) (w 0x28ac3da8603107e 0xc1c18188a10f2e 0x126c58c84970612 0x201426787570cca))))) (q (q (q (q (w 0x6a40d187e70ce6 0x35443184e5034e 0x23aa0d9c03310da 0x1c043a083890752) (w 0x22843cb87b50c06 0x124418483070606 0x23c43ab849b1632 0x1f9c0d98805099e)) (q (w 0x216427285db1066 0x68c06a88630226 0x44e19c81a9034e 0x1a040d1c15d1029) (w 0x216426784df0ace 0x35443182f90a22 0x17e414281a28353 0x7ac2dd88710a9e))) (q (q (w 0x157c3ab872d0352 0x209c06a88630ac6 0x24e20d1c5670226 0x133c1418491092e) (w 0x24b412a8253100a 0x20cc3f385571166 0x7cc17c80d510c6 0x158c0198ce710e2)) (q (w 0x6b40d38113104e 0x15840d1886d0afa 0x150c40a41a78abe 0x68c43681a70dc6) (w 0x44c41385610abe 0x68e24486f08227 0x35608980d50c2d 0x44e20a81910a95)))) (q (q (q (w 0x5620c8ca8b0639 0x14d20acc1551916 0x1f5a0d3c7731ab2 0x128c46d41a992fa) (w 0xcea0d9c0d508e2 0x35446d420781aa 0xce606a88aa8443 0x29aa19dc0d51249)) (q (w 0x3544b4438981aa 0x100606a8ab287df 0x2c42213c0d511ad 0x3540d5445f81aa) (w 0x11c606a887e8357 0x24ca288c0d516a9 0x354391454181aa 0x155e06a89dc8a87))) (q (q (w 0x32622afc0d514d1 0x354358456181aa 0x102606a84088ac7 0x2a9232ec0d518d5) (w 0x35468a468181aa 0x1a8606a8c608d17 0x1ca2358c0d51c25 0x35434246bb81aa)) (q (w 0x118606a84608d0b 0x33fa360c0d51541 0x3544d446f381aa 0x108606a84208e03) (w 0x2f4238fc0d51545 0x35402f472181aa 0x1c8e06a8d9680bf 0x25d2394c0d511c1)))))) (q (q (q (q (q (w 0x3545f6473581aa 0x16606a80588eef 0x2f023c3c0d511f5 0x354667478f81aa) (w 0xa6606a82988f2f 0x345a3cdc0d51a9d 0x3543a447a981aa 0x1ed606a8bdc8e93)) (q (w 0x3192068c0d501a1 0x35403347bf81aa 0x19606a806480cf 0xba206ac0d519a1) (w 0xf423e8c2f116ee 0x330c18e47e7913a 0x200603681488fdf 0x202628881010245))) (q (q (w 0x199c1a98c550d61 0xca446a46b1872a 0x101c2004327864e 0x101e0c0843e8653) (w 0x21409d80e912ad 0x11c44ac48158142 0x161c30344718cce 0x7143338a710902)) (q (w 0xc7c362813e904f 0x882362c69911c6 0x8861a986670942 0x37d2230c46112b1) (w 0x3cc09e44a18216 0xc2c2074833807a 0x2c6c1118278881f 0x20fe16081aa84f3)))) (q (q (q (w 0x211e13381651241 0x17f419e842908f5 0x744416484d8ade 0x218e280854a90b3) (w 0x21b612982550c4d 0x1a02438c5610a95 0x2cf45734875899a 0x2abc5c781aa90ff)) (q (w 0x2520eac20503aa 0x111c3404095886a 0x126c3b344478a16 0x142e53184688937) (w 0x22762728b451589 0xdde3338377189d 0x22ae12180c314f5 0x153c1b5837f176d))) (q (q (w 0x3e460b8bde9193 0x5b439848d7817e 0x5de0bb89f48e63 0x211246ccbbd1059) (w 0xfc30c48db92fa 0x20b246fc327008a 0x23860f582cf05ce 0xa5445f88df0482)) (q (w 0x1ce4155892104fa 0x25f443987ed1036 0x257c3ab894711b6 0x236e49b82f10c26) (w 0x237e13e82f111c1 0x62426488ef10d1 0x2be44cf815110be 0x23840c0815091c3))))) (q (q (q (q (w 0x1c30c801f0036 0x21e402688df09ae 0x28444386dd1a06 0xa5445f8739055e) (w 0x24dc3ab8947077e 0x206c118892110e6 0x4f246fc3270fda 0x1c7449d82410042)) (q (w 0x22fc59a88df0352 0x18bc1df82af052a 0x24dc490894712be 0x1ce43ab86131116) (w 0x206c3f688730462 0x1ca43f843bf864e 0x37041a984450672 0x31c58e8db50f3a))) (q (q (w 0x191c61680a1014a 0x1fc6445862f1036 0xaac38e82950c41 0x1fc411b803b055e) (w 0x251c1298a8f04aa 0x21cc3ab89371242 0xc9c1df881b0fda 0x1fc60508540877f)) (q (w 0x2cb43eb48df818e 0x23863ce87c502c2 0x121c00d800b177d 0xa9432388a50622) (w 0x1802243c327085e 0x163e2c7856f06c2 0x1a72473c0bf02a1 0x1314265801b114e)))) (q (q (q (w 0x123424283251a3e 0x2b4a192c327085e 0x360c3f4469d8daa 0x14da453c1950336) (w 0xc9c5ce48fb8916 0x9c42eb85f4924b 0x61c1ff4271833e 0x175e42288f70efe)) (q (w 0x24ce156897f0275 0x38249ccbc51495 0x129c0c6857103c6 0xc3457541e38122) (w 0xe4545823c92a7 0x2c143dd49598066 0x1f5c09e863f0d1e 0x86c311871692d3))) (q (q (w 0x184400383a5003e 0x262409d84c90222 0x1a4431f86db0c7a 0x44619384ed0d1e) (w 0x2e2410dcaf9126d 0x4040858107074b 0x18f60e887588c23 0x1c5e43488950ecd)) (q (w 0x2fdc37a869911b1 0x25d638485968deb 0x20b457c89671229 0x262e6f2886892ff) (w 0x62c64789a98a02 0xa2e308828b00fa 0xbe41458d4b126d 0xa2e416827d12fe)))))))) (q (q (q (q (q (q (q (w 0x166a4bfc2f90bdd 0x614018886907fe 0x26e40a9867502aa 0x22c04186110516) (w 0xffc5f2428b908a 0x1eec0aa818710d2 0x1f5c01b87b28b37 0x211441687bb0b36)) (q (w 0x1c4a2cdc1550efa 0x261c45c825f04c6 0x2bc01b82f90fe6 0x5fc0c687d710d2) (w 0x1df41bc81550b36 0x211441688730fda 0x1eea01bc3271036 0x97e0aa818b044e))) (q (q (w 0x89e3dd8b89044d 0x97c06e80151012 0x1f5c041807d04fa 0x2c9412fc7d7015e) (w 0x20c03e827d006e 0x684263881b105a 0xde148829b0526 0x20c3088c0304bd)) (q (w 0x2a3c31487ba84bf 0x55461687d702fe 0x97c3be803906f2 0x50c445868f0c5e) (w 0x68414d80370066 0xa2c40d84c70522 0x214c416808300fa 0x21a45958530806f)))) (q (q (q (w 0x14046aa87ba8073 0x20b426c84df0072 0x22c30881430dd6 0x213a01bc037108a) (w 0x155c54b425f8aae 0x22c0418611006e 0x2aac34084d8806f 0x22c30880830517)) (q (w 0x21e42a783988523 0x22c4ab887b04fa 0x7140f2429b8c22 0x3684460437993e6) (w 0x255c41683790066 0x20b417c88b28733 0x89c3eb44c790f6 0x21a40b486f4844f))) (q (q (w 0x137c41682270a02 0x206c3eb80af09b2 0xcc4d688530732 0x20c13e829b098e) (w 0x184401b89570aaa 0xe2201bc2910116 0x1c5c3b38ddb069a 0x1eec12e851110d2)) (q (w 0x137c3088aab141a 0x974434429b94de 0xe263eb8b8902d2 0x20c30889ad0536) (w 0x2df214dc08b006e 0x1df21ccc757128e 0x1f5c4cf804d139e 0x5341c443998732))))) (q (q (q (q (w 0x1a0442944c782aa 0xa6c01984c70732 0x2aac537808304fa 0x22c01b828f1036) (w 0xa5c4c7429b8c22 0x1f5c67282c68733 0xdc2638398858f 0xe6630880830116)) (q (w 0x5340c281890071 0x250c4af8959058e 0x814019888b0c26 0x20c263839903d6) (w 0xa3c40d8a6f09be 0x22c14d8a01108a 0xa4442980370c22 0xe660b487d68523))) (q (q (w 0xaa646782a908d9 0xfbc1f1824716f1 0x11b4103833d1bb6 0x2bc21484371262) (w 0x21a2263c38f10a6 0x14c61f383ef0a6a 0x10442988b4700a5 0x166e308834f15de)) (q (w 0x16fc17f863102d5 0x17f43dd83b10e5e 0x166c2a686a1040e 0x10a426f882d1b8a) (w 0x13342a18437010a 0x10a4328416b8c22 0x255c2aa859e85ff 0xec630884dd07b6)))) (q (q (q (w 0x20b42cdc28f0c79 0xec42c281ad08c6 0x1374019803107b6 0x184c4af855510f6) (w 0x183a1d8c61112ae 0x183e26f85031a12 0x1e3c5bc8a8b0271 0x1d144af860f040e)) (q (w 0xec46d081430c26 0x155426c8aab0066 0x4e630889570b36 0xcc4fb89a90749) (w 0x21e42a7836b1b42 0x183e308895710f6 0x2b640e283db18d1 0x13642cd860f0272))) (q (q (w 0x255c2aa84dd06fe 0x144447a41398c22 0xfbc54a88688c1f 0xcc41a783e307ce) (w 0x136426f83b10c1e 0x22ac429882d0c22 0x21ec2aa88b305fe 0xbfe019882d050a)) (q (w 0x10a40b5854d15a9 0xbfc59c89571b8a 0x5ae41682850c22 0x150a17fc57f10f1) (w 0xdcc17f4331899a 0xac41f1854f035a 0x28ec4a3833d0bfa 0x2bc44387570622)))))) (q (q (q (q (q (w 0x1f5c21c88530852 0x155443d8085135a 0x2da217fc6110f2e 0x206c1bc88790a9e) (w 0x21ec042842905fe 0x81c30887970aaa 0x12217fc437071e 0x92c00582510f2a)) (q (w 0x7ac0fb82cf119e 0x21e4634892b035a 0x1fb42cd837910b2 0x26b43eb82310786) (w 0x1e5c2aa887b010a 0xc417f837f0c22 0x376c29b4049864e 0xfbc375886902b2))) (q (q (w 0x131c1f1897b07ce 0x24ac43c878f069e 0xa1441682ef03d6 0x81c17f80491036) (w 0x10dc21c837f071e 0x26b43eb808b00fe 0x155443d8331010a 0x136c30880310f2e)) (q (w 0x12630880310662 0x184419882ff09b5 0x238c0ac8c2c83ef 0x131c1f186d707de) (w 0x24ac43c878f069e 0xbbc1bf820703d6 0xa1441684db18ae 0x214c045807f086e)))) (q (q (q (w 0x2144d687d70872 0x155443d83310092 0x5660fb86110f2e 0xcf46a5872907c5) (w 0xb5431788cf027a 0x31a4464888b035a 0x260c0e8885910f2 0x21ec0fb81591036)) (q (w 0x22c21b87970662 0x21430889ad0fae 0x153c46a41598092 0x313443d41f790f2) (w 0x10a44c1855303ee 0x191a0fbc0850116 0x56402780491a96 0x1f5c0fb881b015e))) (q (q (w 0x214c0428611135a 0x1e5c61e40498872 0x566024861100a6 0x2c1c17880491a75) (w 0x2bba0fbc08b02b2 0x10a461e879708a2 0xbfe026899e8497 0x87c6d48bef16e5)) (q (w 0x2ccc1ca83551672 0x214308863d140a 0x117c08943318116 0x2384434850104ee) (w 0x1f5c12583991712 0x214308872905fe 0x10e4429807f086e 0x92e198881b0092))))) (q (q (q (q (w 0x92c0ac8b4703ed 0x2d1a0acc0850c22 0x250443c41f78c22 0x564024803302d6) (w 0xc42f98d688497 0x243a13bc0490066 0xcc43d821d843a 0x27d44a2853085ff)) (q (w 0x7dc15f857915de 0x14c2a984df1036 0x1e5c6e28b390496 0x2143088a8f05fe) (w 0x124019808b086e 0x9dc3be8159105a 0x7de018846280a7 0xafc3a181ad0f1e))) (q (q (w 0xcc0458437010a 0x118c544892c8497 0x9de193861312be 0x20b443d824b00a5) (w 0x564024861312be 0x5ac06685fc8497 0x28ec125881b050a 0x124214887b110e)) (q (w 0x25a2066c159105a 0xd3c3508b8912ce 0x2bbc018804d0aa6 0x3341ca87971b8a) (w 0x1240ac80530e52 0x4e4024c611086e 0x206c14288c080a7 0x255c0198da100a6)))) (q (q (q (w 0x14e41686110092 0x28463481ad01c9 0x1244ab89ad00a2 0x20b414280530c22) (w 0x284172882c80a7 0x2940b083ae819b 0x234048879d01cb 0x14c3eb882d019a)) (q (w 0xde3088049006e 0xe92066cddb0c09 0x206a01bc053006e 0xde02480370272) (w 0x1240aa82fb0711 0xba41788937006e 0x14e14d80370c22 0x14c01b82910eb1))) (q (q (w 0xde308804912ae 0x126308829105d1 0x14e1f3825100ed 0x1eea09cc2970091) (w 0x36940b6886904ba 0x265c1c441598f3a 0x4e609c815502b2 0x56640d8b891859)) (q (w 0x62c06f87bf0199 0x67c0d08611062a 0x1fc04280cd8026 0x19cc57081430e66) (w 0x1f5c0248b210f3a 0x10e44298a490066 0x2114445862f0272 0x5620b5c611006e))))))) (q (q (q (q (w 0x2140248b330616 0x18bc09c843910a6 0xcc67287d71116 0x80c1774159806e) (w 0x29240b581591b52 0xc3460441598c22 0x2e24582416b834a 0x5ac6d4830b0f76)) (q (w 0x18440a1868f0092 0x1df40e08a7c82d7 0x191c51080330062 0x222c3178845058e) (w 0x1e720d2c7d7015e 0x6946a580cd1a82 0x2bc2368d2d02d6 0x1f5c0ac859b1036))) (q (q (w 0x214214804905e2 0x4e421c885300fe 0x1b540a187330d1e 0x33630880371116) (w 0x1e744348b2b02f1 0x175c18841598efa 0x7440ed88791a5a 0x10e4429842900ae)) (q (w 0x53401b888b0d7a 0x17cc01880850c22 0x334511821f0272 0x3004434416b8092) (w 0x5ac6f381890f3a 0x50c34780cd029a 0xbc43088139010a 0x2fa2024c2910092)))) (q (q (q (w 0x29c4228879091e 0x1b1439f8ca6819b 0x58442980a7038a 0xdc06641398f3a) (w 0x4e43eb879d10a6 0x29c0b0890d0066 0x1f5c01b88450f3a 0xa7c51640cd90a6)) (q (w 0x14040468123191e 0x18441d28091031a 0x4e605a82910092 0x332032c06700c9) (w 0x1ff426d40cd8272 0x48c090822900ca 0x264c048818d0a02 0x20b430882270a02))) (w 0x1398092 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,163425616602537183590800769030),(2,3568508561317665567577733187623580626793447434),(8,59485062437019639940397353020015870024),(12,109962371203209),(25,1425454),(27,131956093870192),(28,871582331471189790192002891855),(36,131956093706352),(41,5903611202507966652465),(44,8892285521559649763471),(47,1013423727491358865),(48,12214255649),(49,8855419042361449373723),(50,68007981018575742337949837),(51,68007981018575742002372745),(52,123707273224246),(53,409860003831472150),(54,6899870500373311791134),(55,47758325767883441664434204),(56,62871780364736984255660168),(61,7637776292119451017247),(71,3911169165216524091398),(73,534846620821112814623561818262),(74,7933059316282608001174),(75,8117414168678488031372),(76,85772108693537),(78,12483739702),(79,118210050777247),(99,1753174),(100,1277980),(101,123155436535866),(102,72543851198116898201124976),(103,596757828733772546724802691217),(104,1040451924875534486),(105,1777768),(106,7933018773990558343304),(107,925799),(113,65288746528713412862705809),(114,32439284260889),(119,414381199336103965),(134,1693439231999533084),(136,436941170468586717118562470338356907819023),(137,8302025743848468324497),(138,7707592979996400270711483896496162),(139,118208171581473),(141,1008908581581832225),(146,990895282853224588),(147,1612350796187099174),(153,1080990919330029743),(154,8523359635189951356974),(156,594279229014721411988721123350),(157,1288047087694594070),(158,1288047087694594062),(159,1288047087694561294),(160,1288046537603203086),(161,413),(162,114856808354507317928738875),(163,59380809392170),(164,86871888756769),(171,123709756268697),(172,72543814282076665167085647),(174,15436537953),(175,1080993118353334442),(177,1008893188151312417),(179,123155504037921),(183,72543149938081230081458264),(185,120410617757855),(187,175925014765585),(188,436897547668365329),(200,11806997166751857737760),(206,14905419600110310195234),(209,62128917241888),(211,106393737249296278226206736),(212,1080950775141892126),(213,12081004712),(216,123709487775768),(217,8006855315719552426126),(221,93702598165046504173453352),(222,10847144912192706764806),(227,483360),(228,8670811983992618975386),(229,8486344547104082747565),(232,1080966727188471920),(234,1058448728514576526),(235,11437819082097870430246),(240,1711574588062572604),(241,8302003200008452776086),(242,1080990919330046118),(243,16108036233),(244,8892371075658583056529),(251,11142477494095115051046),(252,19949416053143706691256326),(253,10994736874783114616842),(254,10994736881380184383498),(256,1058442131310518414),(259,14228750536),(260,6936818032816577257612),(261,1080990916444282979),(264,247606446115881703097323814922),(265,87421509443607),(267,118211594076249),(269,1080966175620202528),(270,481917598943272974),(272,1040455223410811022),(274,32439284351002),(278,16108069005),(279,8892389092256384262289),(281,94912114091322507063074863),(285,1360149213027319846),(289,8523413693780991590574),(299,1657386792527454249),(303,66196621669721826150006934),(308,2271877479334687806636249575604240),(312,72846414752957380297089193),(315,2170465433432160323809056613744671),(316,39881059109978179613914924384286548108),(319,8855477611151066710158),(323,1378133375436881971),(325,986406529988247702),(328,131956093640816),(331,1548320),(332,8523364149783822516369),(336,1013428124061474966),(337,6979813408),(338,50033685356566),(340,846783329437295936797848035379),(345,1013431425616298014),(346,3221479453),(347,481935193209544730),(350,8597025012095827361942),(354,62129319977047),(356,50033685356614),(365,1414190210337841178),(366,1085494515534741673),(368,1013430876934242385),(370,3959873558),(381,113811198836895),(382,118761684885527),(392,47834259308566),(393,6509953049),(400,12215115830),(401,481935193746825247),(402,57495885390120745364395843255892459526),(403,67),(404,8670983143871089336518),(406,14794739153262386675778),(409,4564002723181297032928555589623839),(411,1008919576832491553),(412,119311441690777),(413,995413729243439254),(415,10551893420373029634070),(419,1053965465220816927),(420,12027736546106405347334),(421,827042477460455760500823244872),(426,120409074098346),(428,1013397337870090382),(429,93468018745393),(430,6775032974612055878588697816588305),(434,1085494518957334697),(437,58830449360938),(438,1008926173902356513),(440,1058466323519627465),(442,65289705903524282327285908),(443,1040455773166624969),(445,1950106471098482719),(446,12483526688),(450,12765556771658379026443),(451,12765628834200420605963),(453,32039412254177977467748358),(454,12175328519691929477130),(462,2176963524517836308502),(463,127008090284233),(466,1080966175754780784),(470,113813212414094),(471,32439284269078),(473,131953543487632),(477,708167596529302768272017711126),(478,93468958605373),(479,72543186948640974223704095),(483,117570471193471488694116358),(486,1504246261309063238),(487,1504246261309063182),(488,1504246261309030414),(489,1504245711217672206),(490,1053965468711075873),(495,936862535504150543),(503,123709286916303),(507,247617327296871514193982128145),(508,925755),(509,8117540287063797432468),(510,6577381461),(511,1080987069696835665),(512,123709622509772),(515,788217356501598353),(516,132505379938511),(517,62569475050789542951002254),(518,8302025738900263403673),(519,102816485187738),(524,118208171581593),(526,1053929181807083550),(528,132505379938449),(531,1080990919330169030),(533,8117414171977224265882),(536,1522266157846528083),(541,121510666354899),(543,788217906391629969),(547,8265136760400725508246),(550,8634112167667311427626),(551,217),(553,604181238061297173290005241992),(555,981871590655082529),(558,968370137823649937),(559,123709622419609),(560,71032915311550745426919631),(561,11142315338119445266446),(562,127008023109787),(563,1540279456911474758),(564,1540279456911474710),(565,12618554814704822829078),(566,1540278906820018198),(568,1040453024387555530),(569,1085494518957351078),(577,123314123386405015691821122),(579,2069045967446364228017054028128278),(589,53332488224793),(591,886435798775263908914981978191),(592,1058466321506164911),(594,4169446096402129739835),(597,252567274102235662588190146566),(598,279807093565316661715614892066),(599,123159866687693),(601,67707778953249512037220502),(603,1053965468308422689),(604,7018308004812538888719964559761467),(605,270246216292581401),(606,50031806079031),(608,277331515939561726010775109666),(609,119861331804371),(610,1558296054712647754),(612,1558296054712582170),(613,1558295504352788506),(615,753724),(618,136123914096138964260731154650329780404230),(619,463901001343385614),(624,117269494288334069109948482),(625,94912114086816708009779233),(627,8043483056850581823504),(636,1080992564033462302),(637,2028478672963555933725056765018140),(638,226505905627196),(639,1080992568462647392),(643,1396163717200535577),(645,465522895184273126349768142905643779571718),(646,1053962723153895598),(648,121510733349021),(649,106393072887286448926679072),(650,1585320400450560032),(651,28723388447),(652,827014676889547573699134742542),(653,8855419053355559501905),(654,1013428124397068441),(655,15975673097578183352375),(656,7018540696129529389610611375349786),(657,170427993727014),(658,1657386792192172049),(660,3539032),(663,2176927492972508094490),(665,1585320401323098144),(666,1585320401323032608),(667,1585320401054597152),(668,7248248864),(671,927828394321231905),(672,1040449725315334286),(673,986402131404865678),(674,3357699267572028334106),(676,123155906789409),(680,194620672491619),(681,1884387),(682,1917155),(683,8523382168583801094294),(687,977399330801049742),(688,123709286916241),(689,1013431426891784399),(690,2007220),(692,1013428127752511641),(696,7969961801733878521992),(699,1085494517682487497),(704,29058621488),(705,65289410557456870878118033),(709,127008023109721),(711,1693550279385694281),(715,13282160193960348811304),(718,62129588461610),(719,1040455772025569454),(720,123707340349597),(722,1080990919330029734),(726,1630361895557537869),(727,8486484118005969707050),(730,170428262178854),(741,7584047181),(742,32989308600346),(743,33853944816855327812714540),(744,1080990919330308294),(746,203416228290615),(748,3394610784961431035959),(750,1360149213027287054),(753,8855364983771751915550),(755,123155503128600),(758,13355924651156800397354),(759,1810492),(760,1013406134097363089),(767,126458401571015),(772,25233776681),(776,131956093444208),(777,424),(780,1751936541212622854),(781,1035945575932575886),(782,1769950939722104838),(783,1787965338231586822),(784,14315123789751604543522),(785,1823994135250550790),(786,1842008533760032774),(787,15089887040847405711394),(789,123705662242846),(790,981863889644036125),(791,3514655),(792,3547451),(793,21542748242),(794,128657693171867),(795,3514649),(796,222849156487367541195838406662),(797,3318043),(799,3383583),(802,571983612963129055019895357466),(803,17594266599438),(804,12618009843415447429145),(805,1360178904270495758),(806,118210050850999),(807,14499591248083033849922),(808,671794),(809,3186983),(811,3186987),(814,121510599155912),(815,981870487184031777),(816,175929444237359),(817,846820506821127387566534443087),(818,3547439),(819,127008090284239),(820,3186995),(823,3350835),(824,8302021208909202776206),(825,432),(827,1053962173465280654),(828,1441184319505956881),(829,86871888822305),(831,3547447),(833,3416379),(834,8302021240799134081227),(835,118761685475478),(836,594280738806936846278479700010),(837,8523238036351483216022),(838,1085481321395208337),(842,927825092095434830),(844,3547457),(845,111229661915688235847770129),(846,15827770336038032629782),(847,3187015),(848,986399382491603098),(849,8486322008206566809616),(850,69823841746828046554751146),(851,15052993570294320398402),(852,2271889873848129329799743387566114),(854,100953423491586954449510414),(856,8892389116448727556303),(858,3318091),(859,262470492111276822086472187935),(860,58830785044567),(861,8670956116774760267930),(862,3514703),(864,123709890977992),(865,3285329),(867,3318099),(868,27649335344),(869,10551929453568162258970),(871,25502253115),(873,3449175),(874,3514711),(876,8486515704233438339277),(877,3383643),(878,3416411),(879,1562799104315580471),(880,3514715),(881,1044962122311065775),(882,132503634182202),(883,14942313108601580388418),(884,96768768688167),(886,436899747295887392),(887,3088737),(888,62128917250080),(889,1013431426757615773),(891,114363101438023),(892,8043618172539943247899),(895,120410952958111),(896,123709890822301),(897,3449191),(898,7583793199),(899,277330306866150144393750085666),(901,1008926169338945623),(902,3416427),(903,70730646931632093517963423),(904,3481963),(906,100615985537057),(908,123709756661965),(910,117570471175457090184601610),(911,4482848325663525781442146834940040),(912,103916399558813),(913,98967926169768),(914,6936818032816577216652),(915,10884029392041627942946),(916,116562259992721),(917,32989308706842),(918,3449203),(920,175925820104729),(922,72844680538322124993282214),(923,8264979098121628237856),(924,8855473083357954695207),(925,486421749064679466),(926,1540281106246066198),(928,259998541189180248672323338274),(929,126457998663854),(931,238047958712342),(932,1040455223813529757),(933,1008919576698273825),(934,8855270421928506237040),(936,1540281106246066246),(937,3383667),(938,491568),(939,420),(940,1053945129088696474),(941,463920795304517711),(942,824246703410585742),(944,50583642456090),(947,53332488683552),(951,62126366777376),(955,842274846687944858),(959,8855256894083166822423),(962,1013393482733314071),(963,132503232192687),(965,86441553765684210439544854),(967,8523382166934332252302),(971,1058466322848104590),(972,788217356300238993),(973,120410819068061),(976,1630431714076123171),(977,70730425516595134570651674),(980,1058466323519627468),(981,1010189298781438891347935494169),(982,3154452512),(986,8523364149784896331926),(991,68010083947400695183999121),(994,1080947483117223969),(1000,93698650796019503876988959),(1004,8043613682685285965914),(1008,8523229028602338467990),(1011,6774572423133787505701355407032334),(1013,1842027225860554784),(1015,96722920717973624549802014),(1016,1040449725315268631),(1018,12322780866295170981919),(1019,1396146124410445865),(1020,216190376380383246),(1021,3221487645),(1023,129207784546474),(1024,6899870500374049988638),(1025,21475270688),(1026,88),(1030,10551803340134145040406),(1034,86446867058562757462065183),(1039,3691397142),(1043,13872991993154898419887),(1047,47832447205401),(1048,50033282474013),(1049,10551947481160811274251),(1050,842273747780182166),(1055,833266547921584281),(1059,7583555601),(1061,203424282624101),(1062,7505377983709173423876106913333298),(1073,8302021240248908120221),(1078,15089887040847741313058),(1080,8302025743848803926161),(1082,8154447287109207810198),(1086,11142617126028152455182),(1087,569514684466311547505743290383),(1088,70730646931632093518160014),(1089,91268995489841),(1090,1013412731167154326),(1091,416),(1092,2629919),(1093,428),(1094,247723820377620494),(1095,1035951067181686880),(1096,1035951069798907993),(1097,4026925088),(1098,1080987066072694873),(1099,86446239720617418101612566),(1100,1058459725644046478),(1101,12987453666283154538528),(1102,486442092177588256),(1103,1035945572240769113),(1104,3449209),(1105,47834259185689),(1106,17594266632214),(1107,1612415116274950179),(1108,8264979067335235330075),(1110,827009236169709322316370542671),(1111,846849518089044367295929499720),(1112,53332220182560),(1113,481918149437308975),(1114,206715770167384),(1115,8486484160886587252763),(1117,3959816224),(1118,1657386792527921199),(1119,14315123789751940145186),(1121,8892344068353730928655),(1122,1058470171944542378),(1123,1080950781651451934),(1125,5905973280),(1126,3481959),(1127,58830784872486),(1128,7584145496),(1129,7584022601),(1130,802898),(1131,927842140230508701),(1132,1441283834637058080),(1133,8855473096556791848992),(1134,8670987630975357657242),(1135,1040445322906222615),(1137,3547423),(1138,129758144512043),(1139,100616052662414),(1140,11142297321521979711530),(1141,53332488618016),(1142,175929444130848),(1143,8855419025868775497821),(1144,884828),(1145,103370795438902506085302294),(1147,12322888959833724805134),(1148,11806898094158065664090),(1149,12986944724889504055321),(1150,8634004010904221769771),(1151,932341891634348191),(1152,7584178235),(1153,120960977617055),(1154,409860003831472142),(1155,927828394858102817),(1156,1040440377856114857),(1157,118210788810902),(1158,355810211233259542),(1159,11142315338119512449038),(1160,123155906691105),(1161,27649245216),(1162,32989308665882),(1163,1013423728900579470),(1164,1013406134097330321),(1165,968374535870169230),(1166,1085481871217631337),(1167,21475319856),(1168,393248),(1169,1819657666223194162),(1170,247614305093061503704348508170),(1171,355810211233259546),(1172,62129588273200),(1173,58830784905258),(1174,26391433527334),(1175,2629947),(1176,12617969311018801094687),(1177,2029367045683685834774),(1178,2028478670243140771177216585777168),(1179,491552),(1180,360331405596942367),(1181,14942159963120948469775),(1182,932341340871843994),(1183,34156176267245487659581474),(1184,463901001410535438),(1185,3514721),(1187,3449143),(1188,436899195660927008),(1189,3288653839),(1190,436899196801646618),(1191,65894058065251029718655002),(1192,86322065391674),(1193,129205167038621),(1194,594245071879327059109264850984),(1195,1058466323049865370),(1197,123155772080189),(1198,1053962723153895575),(1199,3481903),(1200,25840603807761),(1201,14430150809),(1202,3080293),(1205,53330273763357),(1206,1085496717980688557),(1207,409860004838113311),(1208,3383607),(1209,5906071584),(1210,15053047625036465766440),(1211,481918149437284378),(1212,916146359718113035518801985586),(1213,3383639),(1214,7583686688),(1215,1810491),(1216,1040432681274695731),(1217,1040432131183337622),(1218,1008923976489705526),(1220,3416445),(1221,16107962480),(1222,14315123807345938333762),(1223,12617998506),(1224,103366643802285),(1226,87971601793177),(1227,102815075917977),(1228,846779544954421390),(1229,123159933321276),(1230,103371644061157803948630038),(1232,72845455256526777952116878),(1233,120411020517526),(1234,7707563266413032300181258773168156),(1235,122407096840658888262115334),(1238,932341340804694166),(1239,3154321425),(1240,1414163272303042586),(1241,13651072556336153288754),(1243,411077715929231053555777641852316439298054),(1244,120408805474463),(1245,106393515834328600525152288),(1246,842260552030011537),(1247,103371201177208931308200006),(1248,120960977658043),(1249,852056),(1251,1878059874660343890),(1252,1044962120432017583),(1253,1040432130981970062),(1254,1035947767908458579),(1255,3154378769),(1256,175925820301344),(1258,255045873673483133110347685898),(1259,1053929181136314398),(1260,1053968771675086944),(1261,1058470170803519662),(1263,8265123215508995563547),(1264,118761685950647),(1265,1558298803491651610),(1266,270233571908861974),(1267,102816686727321),(1268,3481969),(1270,123159933321309),(1271,129206173802669),(1272,508960090113040416),(1273,1040432681274695830),(1274,175925014822929),(1277,96768432914478),(1280,1053962723422486682),(1281,972895729294295190),(1282,103366643867802),(1283,264949393987766175309473579014),(1284,48384350666774),(1285,6174507040),(1286,6174277661),(1287,8892339564757392293904),(1288,8486484158686758821927),(1289,12349530278),(1290,96768164479022),(1291,8597218666330316988586),(1292,100617193644201),(1293,3039543),(1295,87971601817753),(1298,102816753819802),(1299,7248609340),(1300,1035907085977788447),(1302,14161477815),(1303,2028404386284037923462673126735878),(1304,123155906756641),(1305,53332421574688),(1306,103916131229862),(1307,6862832853051513225232),(1308,86871888076830),(1309,3416435),(1310,481935193277063238),(1311,127005942538286),(1312,69823362217046124644319377),(1313,170428262178838),(1314,1666381895745101879),(1315,118210050654367),(1316,1058448728716075162),(1318,1441254145943535646),(1319,116009215451293),(1320,13208332681418425950255),(1321,72543814246066556087255072),(1322,414364155026751514),(1324,10551803340134145040398),(1325,981871589849776161),(1327,1040455773166624934),(1328,1058448728581857422),(1329,247616118444883924500302872582),(1330,102815008759950),(1331,120410953302203),(1334,3652689537967054733318),(1335,120960977617083),(1337,64987511270063823201181838),(1338,1058472369826775214),(1339,103915594293390),(1340,96218677321870),(1343,29058531360),(1344,1040455773099507878),(1345,100616455323807),(1346,66194370657973198062354454),(1347,10671595673),(1350,8782530966338483356790589680271374),(1351,131951059410991),(1352,990890335050899596),(1353,101716571013289),(1355,1035946125889749142),(1356,1013428127551529110),(1357,1657386792460615727),(1358,1035928531555958934),(1359,8043618185727237677083),(1363,547232368480420023590592848008),(1364,1080963973643722774),(1365,120410617782426),(1367,842269349196808334),(1368,72544183234975834254794831),(1370,12416557208),(1371,57494912166266088324436131545224568858),(1372,111230030895630445860749342),(1373,927840490828922958),(1374,25233645593),(1375,17044175241230),(1376,753723),(1377,247614305056154502556540813318),(1378,1585320401255989280),(1379,1008893738108059706),(1380,896339318646771019362620227614),(1382,1013397337601654926),(1383,1035928531287408799),(1384,846779546229489707),(1385,12618036867212570648598),(1387,8671005645374336917646),(1389,1558357077607989274),(1390,50583642497050),(1391,1932094273827299398),(1393,1558295504688332826),(1394,7674696810111240904840),(1395,8486430115490425069607),(1396,86871620321313),(1398,123707608785049),(1399,1058466322915647686),(1400,6715263390866586460175),(1401,15235342503),(1402,12282405017),(1403,4787230566592869173743951543910560),(1404,1080966175620202557),(1405,1080950775276232734),(1406,53332421525578),(1407,8486488679886492393677),(1408,127007620407462),(1409,6577414231),(1410,21475098653),(1413,1630365194696540234),(1414,62871485144761566481203340),(1415,981868288160776281),(1417,12765628834200219279389),(1418,1080966172666945587),(1419,1013428126947156118),(1422,1040449725517127830),(1423,846779545021571226),(1425,534850549165912247018506551433),(1426,788217356233130129),(1427,100615985512590),(1428,118208171557006),(1429,8855446079355061403737),(1431,3209981194294905790490),(1432,1085494518957400233),(1433,103916131229846),(1434,14905419600110645796898),(1435,1080977165501472815),(1436,129207382008015),(1437,1008926173902381086),(1439,8634058125577939419334),(1440,1085496714558021798),(1441,981902380336005170),(1443,87421510402081),(1444,123616354638624696366809105),(1448,1558296054712688666),(1449,15089945614031377539106),(1452,8707921672962785788108),(1453,118208238706845),(1454,11806925115755695177760),(1455,8486466158589753508040),(1456,8707921672962785812686),(1457,118761685926041),(1459,1657386792259280973),(1464,67707778953249512037597367),(1466,986391685037899935),(1468,127008761258150),(1469,1842027227269890082),(1470,1396163716932059167),(1472,73752592536779443454320793),(1473,129207783759947),(1475,1441281085925613600),(1476,1080950782457413665),(1479,102816485294234),(1480,916148173254470455447329308722),(1483,206715099045927),(1484,24832008290),(1488,1540278906819698713),(1489,2028466291749552967052931537059846),(1490,1657386792527724591),(1491,199018785882147),(1492,118761685459027),(1493,127000640020519),(1494,5906063392),(1495,8117288054694580789388),(1496,132503365746742),(1497,1008893738108452897),(1499,14765744330),(1500,24832139314),(1501,7584178236),(1502,21475319840),(1505,25502122043),(1507,50031000551453),(1508,8670987648019868516461),(1509,486447589735653418),(1510,53332421509152),(1511,10551893411576601034759),(1513,104576031409769848825667615),(1514,1008920126656004129),(1515,277331515939597768003812868140),(1516,7707592979996658669261298575409218),(1517,856725237389638850564774412314),(1521,534850550051423518200377278608),(1522,53331682918429),(1524,463919145969901590),(1525,66498631741153310279942292),(1527,1022419932032606358),(1528,50033282244637),(1529,1058449279075868826),(1530,50031738830877),(1531,1585320401323089952),(1532,911158024167857324240708960290),(1533,972895731106177177),(1535,1612345298024587305),(1539,208914793455708),(1541,118761685827735),(1542,14497276102),(1543,8855491099951259574315),(1546,24832139443),(1547,100615985537169),(1548,120960977617053),(1549,1035927981598785678),(1550,13652112885101229686868),(1551,53332488675360),(1552,1085496717980950733),(1553,277330306866150144393750110242),(1554,436899747228778528),(1555,3448920),(1556,846779545692618903),(1557,12214255646),(1558,10551929453568162258958),(1559,129207717552333),(1560,932346290217803935),(1561,175929444229161),(1562,175924612169745),(1563,67705675483925524502544414),(1564,1053968768856514614),(1565,12765556774403601195019),(1566,128657021952174),(1567,102816619479190),(1568,118210050842790),(1569,16617317566374689351352703695534161951),(1570,8670987648019868377263),(1572,932332544577454225),(1573,124829265653040831970082903),(1574,1080993118353580239),(1575,1044962122311327951),(1576,932333094467485841),(1577,8486479672687237652682),(1579,120960977592525),(1580,118761685950623),(1581,1058470170803527855),(1583,208913719582780),(1585,203416228257845),(1587,1040445877025063113),(1588,1053944579131490446),(1590,25233858663),(1592,7600896314764337471503),(1593,1058460275534569670),(1594,86441553801713007995387935),(1595,8006805749185011523600),(1596,1630397080533745738),(1597,1085463728604979342),(1598,1044962122311000233),(1599,113260167282749),(1600,13651572478434511044624),(1602,990894734506721437),(1603,1008885487811043375),(1604,1040428282691272873),(1605,66498447071048940483936400),(1607,66497783078335928956305556),(1608,1053962723153674399),(1609,121510666248348),(1610,120410080772283),(1611,8043708259925788049435),(1613,1085496717980590253),(1614,1657386792527913008),(1615,1657386792527913007),(1616,7583563793),(1617,1825612478804273427332050008104975),(1618,123155772538913),(1621,1035946675981107400),(1623,1693485416723513440),(1624,981871586695684126),(1625,1693479914332626974),(1626,1058466322915647630),(1627,1013423729169260689),(1629,123155503587415),(1630,123159664853081),(1631,711652310518538270),(1632,114910240571529),(1633,1080950781651591198),(1634,1008921775722152029),(1635,7932928700348474990728),(1636,7600878300365559554063),(1637,120406858768467),(1638,1612347497450889254),(1641,96768767614991),(1642,119860794867915),(1643,1053968769124950074),(1644,8265069173412978876431),(1645,100616052662429),(1646,4219253764885110406635521900691482),(1648,101167351988383),(1649,824246703410593945),(1650,8855364983772758269967),(1651,8707921672960638042284),(1652,1752103671812636722),(1653,7933045805483725889684),(1654,53332153073696),(1655,67707889642654075285930006),(1657,129205234262191),(1660,12617998487),(1662,916146359717779701518425276432),(1664,124806650757288),(1666,91277847448039477437923375),(1667,990912328102273181),(1668,12483526717),(1669,1540281106178449430),(1670,132501755133982),(1671,842269349196734606),(1672,981897974974750798),(1673,1040432681274720431),(1676,7626465818368345271652420231168034),(1677,8375664084311025746090),(1678,123155772473377),(1679,409871001766641678),(1680,1040432681274695833),(1683,96217938993297),(1684,102265051119648),(1685,644071375254183978),(1686,8855473096552094556231),(1687,8486322015906839584791),(1688,1008905284121591904),(1689,1035926881885814886),(1690,1932087675817869326),(1691,100949106358957323512569887),(1692,1396163716931960863),(1694,1441214007192444960),(1695,8892393620597305114769),(1697,12550840477),(1698,1010265461218782103974638534688),(1699,14905446625006609326090),(1700,1013424829015400495),(1701,1080950781652107297),(1702,824254950418817166),(1704,1035914785915191329),(1705,14497276083),(1707,14462706763836066160646),(1708,981863890114289680),(1709,1080993118353318063),(1710,7859263322892843270280),(1711,131951865233469),(1712,14942313113000029519938),(1713,126454307012669),(1714,916146359718113004724490223646),(1715,8043744286519219970071),(1718,247617327739620402908436430882),(1719,747805852612901954708832616486),(1720,1080987066475348001),(1721,15052993577442286829634),(1722,127005942538415),(1723,66498483964537087903039633),(1724,206723690020903),(1726,8855446063958139985952),(1727,67706672017984205716922464),(1728,62126366629905),(1730,1008923974476202016),(1731,1080992567254687822),(1732,129207314800791),(1733,13651032017342168522807),(1736,7674566190327541407759),(1740,13208350699117684908079),(1742,1693485416991998058),(1743,1693485416723202106),(1746,1080947480969617441),(1748,1080962878159519856),(1750,927825092632322126),(1753,684626314707804176),(1756,837753100084912186),(1757,927827291655610446),(1758,1080990919330291919),(1762,8670987648569691291822),(1769,1008923976758140986),(1770,1008892088639234076),(1777,1035946124346056878),(1778,1966177),(1779,102815008759953),(1780,116010759012502),(1783,115458788040793),(1786,1058448729051619482),(1789,1035914782559707169),(1790,824250001341030489),(1794,24830951459),(1796,53332421566496),(1800,6862837367098044964922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518805 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e43ce80e51035 0x33440d8285015e 0x214c3eb8049105a 0x30c12f40cd9316) (w 0x39621c80370c22 0x2945544139819a 0x29640d87d70f3a 0x29467580910749)) (q (w 0x12441686110272 0x29606684390522 0x124066c1c71059 0x184405280b3168e) (w 0x94c1f689548273 0x25ac47d84f109ea 0x6243dd88690072 0xcc02b88d70f5a))) (q (q (w 0x54c3758037108a 0x5544e880bf0c22 0x50c34780a51372 0x4e43ce8049105a) (w 0x86a01cc0e510a6 0x2944dc81550092 0x21a41ff88fa82d7 0xe43cc816b0306)) (q (w 0x26e40aa80e510a6 0x29401b8611017e 0x4e43ce81430dd6 0x39624088ac8073) (w 0x2843bf817910a6 0x2aa43be886907fe 0x1af442281810306 0x24820b5c79d1116)))) (q (q (q (w 0x5ac37f4179951e 0x1dfc39888530f76 0x4e43ce80391552 0xdc30881430d1e) (w 0xde0528049105a 0xe619e854d0b3d 0x1260c2804d0295 0x1df4019868f13e9)) (q (w 0x1244ca81550286 0x299457c40498166 0x6140bf819100ae 0x50c347814d02aa) (w 0x23aa024c0b30092 0x61c43483ff11de 0x2c940a6815502fe 0x2cc01b8049135a))) (q (q (w 0x5d46f786ec8093 0x4e657c87bb11de 0x217c2b480ef10a5 0x4e443487bb105a) (w 0x124044810501f2 0x217c27680b3006e 0x12407c87bb006e 0x10bc451881a8093)) (q (w 0x2ccc04b40b3854e 0x1a3c39887ba812f 0x3be024879d0286 0x31240a6815502f1) (w 0x3bc07c89ad0066 0xcc12888fe8273 0x1df43e28177063e 0xabc3dd81ad1892))))) (q (q (q (q (w 0x284024879d0e62 0x19fc0a1868f0102 0x4e405f881b0ce6 0x1b54685879c8273) (w 0xdc42f816b9116 0x1245ad88530efe 0x2d243d54177854e 0x21a41898c3513a2)) (q (w 0x5540c081830efa 0x1fb40a1868f02ee 0x217c024879d10e6 0xc9c09c8845006e) (w 0x305c0c1815882ef 0x4e44228049029a 0x5dc40d80bf01f2 0x21a407288b082b3))) (q (q (w 0x2d6c60b818307fe 0x222c35e871502b2 0x3e40bb881b017e 0x3960778139108a) (w 0xfa4180830512a9 0x1eb449b84930932 0x1eec477816f11d6 0x1e744228057137a)) (q (w 0x4140a980370092 0x55404f80330182 0x3be072882d148e 0x21a4077804d02f1) (w 0xcc060810502a6 0x20b45238155013e 0x2b4412040ef81ca 0x19cc49b866505e2)))) (q (q (q (w 0x217c6d28a328273 0x3bc5958869006e 0x357c49b40ef8092 0x1eec024879d02da) (w 0x5be059885e82b3 0x2fc40d80490f3a 0x56444280c110a6 0xdc072882d01de)) (q (w 0x3960b082968093 0x3be18d88891859 0x17c03a806700e5 0xbe425d4067882a) (w 0x5aa03ac82d00c6 0xdc42f80a1016a 0x23421d812082b3 0x2e843ce809100ca))) (q (q (w 0x273c36a877d031e 0x115421781591116 0xa3c0e8803310be 0x1f5c01b80cd01fe) (w 0xc3409141598092 0x3fc048818d0e9a 0x5de64282ca82d7 0x5dc0c789af0ef9)) (q (w 0x70c3a4816b0f3a 0x30c6208a9d0c9a 0x744019815910a6 0x214a061c0cd051e) (w 0x21145588805042e 0x44c06d8ae4819b 0x33542a54159882a 0x33440285bf0902)))))) (q (q (q (q (q (w 0x8ac10f82bb02b2 0x21c04480ff061e 0x24401b8121024a 0x2bd40aa80b500ca) (w 0x352c3eb81610f3a 0x160a066c0490186 0x352c06687010a76 0x5843ce80b50122)) (q (w 0x30e02487d70186 0x1b444168a3b1489 0x12043df893101fe 0x30c40d80490fae) (w 0xdc42f842f0122 0x56629e8aa6819b 0x5642a584530ac1 0x36a400980e703ba))) (q (q (w 0x1c92073c18d061a 0x6340488cf900ca 0x3fc207856501ce 0x258c43840e78122) (w 0x151452a885309be 0x20b403182f9050a 0x1f5c01b885f01ce 0x634061881b0092)) (q (w 0x129c066885281cf 0x2bc15240cd81ce 0x217c24084a710a6 0x206c02487d7006e) (w 0x2fac2a540e78186 0xb4392416b8a12 0x282c01982f11322 0x1243eb8d4b12c2)))) (q (q (q (w 0x5ac64584df0efa 0x3fc066809101ce 0x30c40d80af031a 0xeba0b5c0490fae) (w 0x2bc0b5882d1a96 0x30c40d80490fae 0xdbc58b416b819a 0x5e2b881e3002e)) (q (w 0x5ac4298177816e 0x3360c680cd01ce 0x1f5c6a980e505d1 0xbc421540e58092) (w 0x39e24086f312e6 0x5ba059c0b310a5 0x1e74061881b006e 0x39c072416b819a))) (q (q (w 0x214c0b0807501fe 0xdc02487d702d6 0x3343ce80c31036 0x1d407f80e481cf) (w 0x3343ce80370a8e 0x1f5c07380c31036 0xa1449940758092 0x2ca072c82d00c6)) (q (w 0x206c066879d00ea 0x1d601b885f0186 0x217c2768b891419 0x12401b80750f76) (w 0x2ce2178bf080eb 0x30e40d80af13c9 0x1b9a066c327140d 0xc9c30f40e7864e))))) (q (q (q (q (w 0x5be193862282d7 0xcb20bcc3270c49 0xc9c4c6418d864e 0x64619386a6831f) (w 0x18620d2c3270c9d 0xc9c30e41d1864e 0x85e19384fa83b7 0x269a10dc327127d)) (q (w 0xc9c0fc421f864e 0x89e19389d483f3 0x2f5a114c3270e81 0xc9c68c422b864e) (w 0x9761938d608497 0x35ca12fc327136d 0xc9c49d4291864e 0xa7e193871c8537))) (q (q (w 0xf1a163c327145d 0xc9c31c42ff864e 0xc161938bd88603 0x2fe2189c3271945) (w 0xc9c546432d864e 0xde619384d48663 0x24d2002c3270009 0xc9c2414389864e)) (q (w 0xe961938d448733 0x12aa1d8c3270959 0xc9c00143c7864e 0xfb619383f68007) (w 0x13821fbc3271ad9 0xc9c35b440f864e 0x10ee19389a48857 0x19ca193c3271885)))) (q (q (q (w 0x206c01987390e8e 0x114e09586f888a3 0x8f203dc12b00f5 0x4f4169c31d05a6) (w 0x19cc31786990cca 0x185448844839116 0x124e07585cc891f 0x357224cc4f71415)) (q (w 0x112622284491646 0x1e7a255cbbd1055 0x2292256c7cd17ca 0x7440c744bb815e) (w 0x133613e808c898f 0x13560e2804f18f5 0x237a270c1d10c41 0x20b414280e5165e))) (q (q (w 0x332c29940e580c6 0x1a5c4bd894308d2 0x149c2f344f18d1e 0x236261808c89eb) (w 0x2b72261c1690f85 0x1afc20244fb89be 0x34d444541a5834a 0x30406844058682)) (q (w 0x14c658a881a81a3 0x27ca29dc56b0bf1 0x24bc18d45478fc2 0x36e43b345699362) (w 0x166e38386028aff 0x23aa2dfc4810ecd 0x1af41f483cf0746 0x10c00145d79116))))))) (q (q (q (q (q (q (w 0x18bc419864700d6 0x74420745f39116 0xf341e7800b06c2 0x23c21e6c833097e) (w 0x73c134460f89ca 0x248415582f305ea 0x249c01942698636 0x186613589108c23)) (q (w 0x17340f681f1058d 0x7b6339863105b2 0x133c163c4ed0191 0x187e14d819c8c3b) (w 0x199a311c1db0d55 0x81a0d9c5410366 0x874411435186a2 0x31a4019421d90ce))) (q (q (w 0x18a66fd88648c4b 0x1f5a261c4c31045 0x77439146399966 0x2eea126c24d049e) (w 0x5406a463d85e2 0x323a282c5050a22 0x33ac2828123053a 0x28c40aa80910872)) (q (w 0x152408089110a92 0x19ec2538b62853b 0x140460c45058872 0xa7421c85050c9f) (w 0x5b60b680c8853b 0xa760aa86ff0539 0x3a4282cd090e55 0xf44029823e8ceb)))) (q (q (q (w 0x222c33986bd0cca 0x36c19e81ab0056 0x2b3c5b881ad0386 0x18457a8a8319c2) (w 0xcc08d81550cea 0x1d2c01880bb164a 0x2fec25483390946 0x329468e8089009a)) (q (w 0x329405d815502a2 0x329405d8155029a 0x55428e402b822e 0x5545ad816c80a7) (w 0xae01580530362 0x5842b089630361 0x36e17c80538f86 0x96c2da86e90065))) (q (q (w 0xb5c0f5831904a2 0x1a3c33f863101b6 0x14c14281430ce6 0x10044f040538056) (w 0x1d206dc41b0ac2 0x108c06d806100a6 0x15c40f18cc080a7 0x36e2538155016e)) (q (w 0x52208bc0a105c9 0xac0298ae901b6 0xed41dc8bae80a7 0x36c4f0820681b7) (w 0x224518854902aa 0x11bc015805306d2 0xdb41f38a3c82db 0x14c19e8337053a))))) (q (q (q (q (w 0x2a4415f41e38056 0x78c1ea8b610af2 0xcec19c83b9076e 0x55405e816d08f2) (w 0x14c14e85491462 0x5b61b483570056 0xdb426182f90979 0x78e0158061053a)) (q (w 0x78a06dc08901b5 0x11fa0b6c05302da 0xce42a4815501b6 0x28c40b680b71462) (w 0x81a0f1c02b00a6 0x11dc00a843501b6 0x5b40f180b70ae2 0x24442a48a3102aa))) (q (q (w 0x28c206dc02b00a6 0xac488872912c6 0x302a029c05301b6 0x1c0406dca99069a) (w 0x524253816d8a96 0x78e0aa8ae91222 0x1c0416bc15b0191 0x5542a580db0566)) (q (w 0xca19dc02b00a6 0x2ea43b043578d1a 0xede0278032876b 0x7ac3aa866106b6) (w 0xd6e0a1868f0b9a 0xea41b184430711 0xc5c2f485e511a2 0x1741e1888f06b6)))) (q (q (q (w 0x17643081430e36 0x944306891d0c05 0x17443482f90eaa 0x78c0b480f5076a) (w 0x50c39988871312 0x32c4560405d8c52 0x130c029805d0f9a 0xac19d829d06da)) (q (w 0xf5417c897680bb 0x29d21adc0f50677 0x5743e6835b0722 0x81c14e836d0986) (w 0x129c01984a90946 0x1ffa1adc02b00ba 0x135c2ba81eb0a9a 0x22646398031067a))) (q (q (w 0xe260db87570e06 0xf546828d9108c5 0xd6c03081b70712 0x55401986730cca) (w 0x81c01486290986 0x14c0f184a90946 0xac02e84a70a92 0x1cc139861686b7)) (q (w 0xa40aa835b009e 0x78c25484a3040e 0x174253854900a6 0x67c187405d8056) (w 0x49402782790342 0xcbc28480290816 0x1cc200816c80e7 0x174518867b0c2a)))))) (q (q (q (q (q (w 0x14c015815503c6 0x51425284b880bb 0x152c6cf8d9d09be 0x262439988050902) (w 0x222c44381430dc2 0x241c14e861502aa 0xac02e8a3100a6 0x137c2e188f080e7)) (q (w 0x2014240854b15ee 0x55451880730aa6 0x174029802b053a 0x30341b780d480e7) (w 0x152c655832f1926 0x14c14e8155094e 0x32aa039c07300ba 0x170c2a98b59065e))) (q (q (w 0x1740a187450d9e 0x1cc01584c3053a 0xa0c1148602824b 0x172446a85f9085a) (w 0xf543d0854f0b8e 0x5164438a3b0e1a 0x17d4139827519cd 0x120430085870c2e)) (q (w 0x24442a98053024a 0x1d1436781450b86 0xcdc31481430e66 0x130c14e836d00ba) (w 0x35da02ec02b00e6 0x258c23c82070112 0x130a039c0b70122 0x137c01587011582)))) (q (q (q (w 0x5162548582824b 0x170c44389890d9d 0x1b842908cd882db 0x67e4458d1f0d7a) (w 0xcc4c1872b00c1 0x5b41e0837f033e 0xdb423f8337067a 0x21c23282f10986)) (q (w 0x4a425380e90112 0x49401480730242 0xa740aa8145040e 0x258c05b80530056) (w 0x5a092c09100ba 0x5540928911094e 0xaca00bc0b70056 0xe7c064854b02b6))) (q (q (w 0x55400b8549094e 0x5e02e80530056 0xe7c3a482d70565 0x14c01581550a96) (w 0x9cc019405380ba 0x28c4227805280bb 0x47a00bc02b002e 0x822015c09b0616)) (q (w 0x5c0aa8027061a 0x9e48885491462 0x4c66381dd0e3d 0x24401581210356) (w 0x5c0aa80ff016e 0x9c48885491462 0x6ac14680948057 0x2442c18013040e))))) (q (q (q (q (w 0xce406a80ff016e 0x2444013802b0052 0x5c0aa8a310a92 0x24c00a87008027) (w 0x22c03f854b01be 0x258c23c85610112 0x129c00b8155016e 0x5dc0a440278026)) (q (w 0x4c0aa84a7004e 0x15842f7854a804f 0x16a015c479086a 0xdbc5868159048a) (w 0x152c380811d01b6 0xac042847505de 0x3fc6a982e905e2 0x2ba40098155002e))) (q (q (w 0x1582029c0270cf6 0x214029853d07f6 0xba4178802b00f2 0x5c07f8d431aa6) (w 0x9c33d8ae902aa 0x5c523844f0026 0x6045ad401382aa 0x11f42af847e802f)) (q (w 0xae269839a804f 0x12dc0ba8a1f0f71 0x14e0aa852707aa 0x1d8202dc2fb0065) (w 0xe3203cc8a505fa 0xd22049c16b0d66 0x233a04ac18f0d3e 0xdaa004c0090016)))) (q (q (q (w 0xca04dc0210046 0x7fc01940b784da 0x37e557803281ab 0x1f0a092c1d50065) (w 0xc9c56f4129970e 0xe9c28541458a2e 0x1b541af800b0036 0x282445286470ece)) (q (w 0x215c67788551116 0xca0acc2a50fc6 0x6b4157416d970e 0x22bc34f840e82eb) (w 0x22c436a875106be 0x1d9a0bbc88b0ece 0x316c019418189be 0x67e1288920831f))) (q (q (w 0x28ca0eac8a910a9 0x78e41081dd9ba6 0x1f5a0ffc4891589 0x2b40bc42458de2) (w 0x5dc243894d0732 0x72e13681ca84f3 0x221c51d85311721 0x275c58187ca84db)) (q (w 0xc8c407429d8f92 0x76c6ab42b39032 0x4b427d854a83b7 0x5543a883110902) (w 0xbee217888b0daa 0xbf60cb81950481 0x1e92187c7010a95 0x2ef4094432780d2)))))))) (q (q (q (q (q (q (q (w 0x9e461d89048253 0x1b844088807153e 0x221c51d8e051116 0x121c0ea435b885e) (w 0x38141ad80af0d96 0x221c3178a3b1096 0xd6e063842f1116 0x20c21afcdd314a5)) (q (w 0x9344f9436f885e 0xe2639381ba849b 0x8fa1c8c27d0555 0x9321ccc241181e) (w 0x1322126c1c50a8e 0x9321dac8eb078a 0x229409e80a10062 0x280a1dcc88b0c5e))) (q (q (w 0x28cc39b8481017a 0x71407a81e309ca 0x20821e0c3b903aa 0x1a641e083c5977a) (w 0xc1c2cd43c18ce6 0x200c490851507a3 0x75407a87dd0636 0x19cc34c888b1286)) (q (w 0xed21fdc1430e66 0x222c317813d09ca 0x10065de8822876b 0x176c2b383fb076a) (w 0x19cc34c88870dba 0xfcc240835c87f7 0xb9413486051ace 0x2154410880f050a)))) (q (q (q (w 0xf041fd87e310ae 0x222c35e862f0bb6 0x1ccc339867f0d32 0x173a134c2310286) (w 0xe043678b0305b6 0x10bc07a8bd30996 0x4c063836d0986 0x1a0c2ed856704d2)) (q (w 0x4ac44389890dba 0x1bf42a88b0284d3 0xe14056835d82f2 0x130c217878b17a6) (w 0x159c1fd8013018e 0x18bc09588870dba 0xcc02382fd1116 0xe06339866504d2))) (q (q (w 0x22fc2cb82f30545 0x340bc81d10e12 0x3c3fa41d184aa 0x248c35a816f071a) (w 0x744231824105aa 0x249c1dd82d301e2 0xdb441085150bae 0xbf41c0885710aa)) (q (w 0x19941348033008e 0x18bc35e89430d32 0x221c44586731476 0xf0c2ed85670256) (w 0x28432241d18c2a 0xb4e229889704d3 0x15a21c0c0550499 0x290441f438d85f2))))) (q (q (q (q (w 0xeee0e281e91aea 0x3d417c826900d5 0xf06587897284d3 0xb4a1fdc7d91ae9) (w 0x18fc4c4843b021e 0x1a3c348849d092a 0x1e441e08bbd12e6 0x7145a082f907f6)) (q (w 0xdb2169c82110ae 0x1fc21fdc12b0c2a 0x283c1f0440b8062 0x2b8c702837f04f2) (w 0x1504063884b085e 0x284018803b006a 0x1ac48286dd1476 0x103e07a8567110e))) (q (q (w 0x325c1dc894f0065 0x374a20dc1d10256 0x3d40ea8a33104e 0x108e0a187330772) (w 0xea424882190455 0x28cc3078c5f06c6 0xcc2078823179a 0x176c44389890846)) (q (w 0x8662d1841b03a2 0xea620984610ccd 0x75210cc6150431 0xee452f80f503ba) (w 0x162c06341dd838a 0x7fc27287670847 0x774019840f1046 0x106c0e8888b1286)))) (q (q (q (w 0x77630a82190aaa 0x24120ffcbbd1039 0x199a035c06b0816 0x18541ad4219889e) (w 0x19cc34c81ff0432 0x7760e8856703ba 0xca0ffccdd07c5 0x1dca205c96f04d2)) (q (w 0x374c562440f89ce 0x2842a3441b9046 0xf8c0d681f6886b 0x1c2c4b941f78b0a) (w 0x297c30a8461818e 0xbe40e282d30aaa 0x16463942d39042 0xf040d983390946))) (q (q (w 0x199c1a983a910aa 0x185441082f908c2 0x3409f40598256 0x22fc13b829b05fe) (w 0x25dc14188e3166a 0x7cc45986731176 0xb4c019805910ba 0x208417c88570fc6)) (q (w 0x1660ee81d11072 0xebc4b9858b1acd 0x20840e8883905f2 0x1660ee8059101e) (w 0x7760958615066d 0x2d4213bc6150985 0x1ccc11586db09d6 0x34fc2c38603144e)))))) (q (q (q (q (q (w 0x6ac10685d304ea 0x123424280e10582 0x2d42d185db0902 0xf7436d8ada81c3) (w 0xb24302833d0e66 0x105c0aa809101c2 0x7a400980c7085e 0x25dc1ea40e19462)) (q (w 0x135401982f901c2 0xfec13b80f50c2a 0x77403d812b091e 0xca070c05903a2) (w 0xbe42a241d18676 0x31c09584c303aa 0xfec30a81690026 0x16602c80e100c2))) (q (q (w 0x13c13989a1019d 0xf341dc40e1882e 0x23ac31786bd0066 0xfc44f8888b12fa) (w 0x1f7440e8823105a 0x1842106c821104a 0xca115c0f504d2 0x25f401942738772)) (q (w 0x8ac422826904eb 0x9a649382728457 0x31c05e81c51bf9 0x25f46768b0f0066) (w 0x217c42a83f113e2 0x164106822b1072 0x20b41f88bcc841b 0x1ca115c81d1046)))) (q (q (q (w 0xed2039c18b073e 0x62e07a888b0dc2 0x3d40c5838d1015 0x62e02c820d0456) (w 0x248401e826506f1 0x24cc17a80ab120a 0x218443482850ad2 0x62c41d88110fca)) (q (w 0x83402c822b01ea 0x1ce26f80728317 0x2c3c47c80c70ee2 0x1a6413388eb0902) (w 0x24841f889f10346 0x20e442f88550ce6 0x62e02c812b0316 0x17cc019820b0bf1))) (q (q (w 0x260a105c2a7121a 0x25f40198133182a 0x28ec401820b0142 0x20b433988870d32) (w 0x102c02c87dd103a 0x23c425f88a48417 0x177c073829f0696 0x188435785930bc2)) (q (w 0x2dec2e58603033a 0x1ccc41988050606 0x18bc35e826104ca 0x222c4908143126e) (w 0x1f7440e8807105a 0x1a430e420d904a 0x83407a82f90e56 0x159c02c818b0416))))) (q (q (q (q (w 0x19cc34c83c48317 0x83634c8bbc8417 0x244a0c5c18b0415 0x36e4002420b84ce) (w 0xc406381b30f12 0xf0c2b38647090e 0x18bc31b87dd104a 0x1633986991116)) (q (w 0x25f4019804f0499 0x1dac07980050142 0x31a002c1430416 0xc401d854104f2) (w 0x229409e80330142 0x222c31780050772 0x1f7441283c30ace 0x12043338dd2800b))) (q (q (w 0x20b400288228367 0x20b4423876a800b 0x9862db89ca8457 0x32dc099804f0aaa) (w 0x20b4115827504e7 0x62c02c8821000a 0x122433380c6800b 0x71c002422b8902)) (q (w 0x3940188904800b 0x62c02c881b105a 0x1bc441140e5800a 0x199c240806b04eb) (w 0x62c1e1856706b6 0x9d2035c0e5000a 0x108c37842758366 0x1ac42f88550346)))) (q (q (q (w 0xca2035c18b00b2 0x1b5a0d1c66706a6 0x10bc057846d06f6 0xf8c110833d018e) (w 0x211c3b58415009e 0x394403897d0066 0x3960c5800500d6 0x8840638c75064d)) (q (w 0x24dc471803105ee 0x62c0728673120a 0x217a072c06b000a 0x359c1d74279908e) (w 0x9e43b8804f0442 0x217c407897d0066 0x1403580e51042 0x2f22002c0590316))) (q (q (w 0x15340f5860d0ffe 0x50c58185cd0e8a 0x217c558806b85f2 0x4ac422882d00c6) (w 0x1400980c700b2 0x5bc1a1875080c7 0xe142a886fb01ce 0x1b841918b030b96)) (q (w 0x1f7440e888b0daa 0x2c0a072c42f104a 0x2520c5c1330a9a 0x5041b0800b090a) (w 0x238c19f8311054a 0x1b8426583a30ce6 0x2e56e842f1116 0x8f4487802506b9))))))) (q (q (q (q (q (q (w 0x96c0058131015a 0x212c702818b0066 0x19943708a3b0996 0x164339888b110e) (w 0x18c07280f5085e 0x159c0028013018e 0x1f644c085f8812b 0x7140998a410a9a)) (q (w 0x88433080328443 0x221c34c8a3b05f2 0x208452d87910ce6 0x58402c812b012a) (w 0x25603180050026 0x31c05782e501c9 0xb9441040e58026 0x25403080af01ca))) (q (q (w 0x4c063856700c6 0x941c54063800a 0x4c4056890f047a 0xe8c019825b0016) (w 0x199437084cb0316 0x159c339888b15ba 0x25600980c7085e 0x1f9409584c30786)) (q (w 0x3960b4886910c2 0xdfc36a804f11e5 0xe74265867d0066 0x18405786df1486) (w 0x24440ea842f01ca 0x16409584c306da 0x140098169018e 0x5421340e580c6)))) (q (q (q (w 0x1534032833d00ee 0x17c58180b505f6 0x5543b58789082a 0x5603d8013018e) (w 0x28ec4258e050129 0x31c21783c3110e 0x1d400a80f50026 0x5940b0806301ca)) (q (w 0xc4200ac059000a 0x19c02788d50072 0x320201cc76b0f12 0x4c0638a431436) (w 0xc3a02fc061050a 0x7fc1f18481069e 0xcc02f8415009e 0x1bc01c80f5073a))) (q (q (w 0x5403080af00ea 0x55402c812b085e 0x5840ad8165018e 0x18c1e180050026) (w 0x1c14019401581ca 0x1e44033804f05f2 0x208442f845714b6 0x58403180e5002a)) (q (w 0x164095800502aa 0x156c2ae85e4800b 0x13c0e28c68802b 0x1e2402780668073) (w 0x13cc29a40598ed6 0xf4418d405f87d2 0x176c2b38803063e 0x207441185150fba))))) (q (q (q (q (w 0x1ccc37586730d32 0x45426740638286 0x83403140659006 0x1a3c03240638ce6) (w 0x196320863f1312 0x1c1c29a86ef0c05 0x22c424b830307ee 0x7ec0b7865a80cf)) (q (w 0x125c18183d0812b 0x50c40289370e66 0x159c41189210fba 0xcc130813281cb) (w 0x185a08ac031008e 0x4cc019406380c6 0x6f401082408317 0x7fe244880483f7))) (q (q (w 0x260c6f4808712ad 0x144459c420d838a 0x12240c08bb68443 0x6061ca86b1018e) (w 0x2eda106cd890419 0x60441182f90bde 0x6060318005072a 0xda130c97d1059)) (q (w 0x834019827992fa 0x60600280630302 0x31a164c0af075d 0xe5426f8471183e) (w 0xb2406342d39672 0x208c4088bb708e2 0x18c1ca818105a6 0x34242674181800a)))) (q (q (q (w 0x602164c4df0a02 0x140469442d38c2a 0x6045db800509be 0x37a426c42ff800a) (w 0xcc05080e9038a 0xb244be864704d2 0xb4c40e882d022a 0x9a617f80050302)) (q (w 0x7142db819f0491 0x96c01b419f8266 0x4540cf80330906 0x9a400282ff05a6) (w 0x1fe421a8aba833f 0x1541288a1904d6 0x16dc4e582490062 0x9ae0958133038a))) (q (q (w 0x2114135876f0065 0xb4c17f8269033e 0x307421e8560833f 0x1bf4366854b0aa2) (w 0x34245a9876b0666 0x211c240872d0606 0x20143ab89371242 0x207441688070592)) (q (w 0x60425a88250fba 0x168c0cf82d3000a 0x272134c4550ace 0x32468480eb0ad2) (w 0xb2625389a284d7 0xc4a134c1c704d1 0xdf44528647021e 0x1f7440e8807015e)))))) (q (q (q (q (q (w 0x2bc17242d3896a 0xb4c135806905ff 0x140cf8269018e 0x158c633419f8302) (w 0x9a61ca8bb70d82 0x6060028181033e 0x24920cfc4df1785 0x10a41888469090a)) (q (w 0xcfc07480f109b2 0x3c644586d50c5e 0xc6430182830d51 0x4b416c82db100a) (w 0x133c30683ab01e2 0x1d14318819f05f2 0x50c339868f0e66 0x159c2ed83bb0066))) (q (q (w 0x130c51880c7000a 0x21843f280131222 0x604095833702d2 0x284c57a8d7e84d7) (w 0x1ab2169c1c51482 0xcfc07880e907d6 0x3c644586bd0c5e 0x17f42ca845b1385)) (q (w 0x19541678551037a 0x2b40b783190df6 0x8f411f81f101e2 0xb4c0198cd904b6) (w 0x1a3c396866512fe 0x21a40a187570ce6 0x168c2b382a704d6 0x130c51880c7000a)))) (q (q (q (w 0x21843f280131222 0x604095833702d2 0x7c617f806081e3 0x4c26180c701e2) (w 0x882078c1810256 0xf72110c3950aee 0x2eda135c34f0822 0xe54167c26b0a22)) (q (w 0x24442a4800501e2 0x21f2078c12b0302 0x27240d68bb7022a 0x10941b983691602) (w 0x31dc309854b12be 0x5940aa853f1a96 0x56c06485010c2a 0x140c08c2f0256))) (q (q (w 0x1e6c2b042d381e2 0xb6622f854b083e 0x92a16dc5010f12 0x1ccc2fc83fd0506) (w 0x92e3ab872d0286 0x4540f5825b0479 0x4cc2dc85bb0066 0x18342e1824b0a9a)) (q (w 0x1a3c3a286651866 0x1e0c17c81430ce6 0x18540b080c70f3a 0x4560c0801301e2) (w 0x241a125c50105b1 0xb4c16d824b022a 0x56c064816102aa 0x140c08c2f0256))))) (q (q (q (q (w 0x2eac215411581e2 0x251c1f381d70c06 0x50c3ab854b0e66 0x1f7440e878908be) (w 0x5840aa85a3096a 0x4c0638061185e 0x3c40648501022a 0x4ac0c0800502b6)) (q (w 0x45403080af05ca 0x2ce40c08013018e 0x3c40ad80c90a02 0x2012078c0050302) (w 0x35e423141159ba6 0x15541dd8033008e 0x19cc33281430e66 0x7c406341818026))) (q (q (w 0x7c6009812b0986 0xcc023825b0439 0x7c40c088690266 0x24441ea833702d2) (w 0x4ac0318a310986 0xe92031c0f10aaa 0x17c28a81910922 0x71c0d9880480bf)) (q (w 0x7fc063418180c6 0x9d441641b38432 0x22cc21b84cc843b 0xd3c1788029040e) (w 0x67c0fb81230242 0x50c33987450cca 0x155401c80b50066 0x2441ea84c302aa)))) (q (q (q (w 0x244420b81011462 0x140f881218a92 0x604078812b00c6 0xbc409789768497) (w 0x40412d8123121e 0x199401c80330122 0x21a433981f112fe 0x24441ea81690496)) (q (w 0x55451884c30a92 0x18c078812b0302 0x2ac09f4063800a 0x22940748a848247) (w 0x65411d87ec8303 0x92e30a806283e3 0x4cc0198bbd04c1 0x15540a1868f0496))) (q (q (w 0x31c42ee427581e2 0x23f42974283905a 0xa0c1cc812f008e 0xa0e33986650256) (w 0xb4e1f582570761 0xcc14181ad0b49 0x3c430a85550266 0x12c2141c27500c6)) (q (w 0x174422f834f0f36 0x14046de8c570a96 0x17143bd42d982aa 0xb641f38415174a) (w 0x185401b807b02ca 0xcc0a1871b0aaa 0x155413a86150266 0xa0c002806301e2))))))))) (q (q (q (q (q (q (q (q (w 0x1f74189881c8267 0x43c1728647114a 0x9d66848bba821f 0x2bc3c282c9018d) (w 0x9d4034810f0142 0x50c34788d90956 0x3c400284b50496 0x1e3a087c13300c6)) (q (w 0x1a41be4275809e 0x20b2141c13300c6 0x19ca164c82b1776 0x43c6de80c706f6) (w 0x3c412582830aaa 0x92e0d68a80821f 0x31c3ab894703ae 0x75e00980610aaa))) (q (q (w 0x1e2440284810225 0x14040eb82e50ed6 0x5940ad81610192 0x4c06380af0256) (w 0x18c087813300c2 0x2152002c00501e2 0x16bc22640638f46 0x4ce17b8492821f)) (q (w 0x1faa0ebc54f1099 0x20a440e805f0c12 0x1ccc37588250fba 0x1a3c5de80050286) (w 0x50c34784010286 0x124424b83048507 0x1d142728bcd1466 0x16441fb42d98286)))) (q (q (q (w 0x125c18d860311e2 0xe542dc88050b86 0x1f7441482d91042 0x1a3c2d18553104a) (w 0x140e381430e66 0x176c0a1868f0802 0x35c41442838506 0xa0c6f242db905a)) (q (w 0x219406b886885ff 0xa0e002828305fe 0x23ac2e383ed0805 0x97402f892111e2) (w 0x19ac336866f0d86 0x8a42d688ea84bb 0x180c18383f70922 0xa1c18d8bff100a))) (q (q (w 0x200c2c785f904ba 0x1ccc381872d0e1a 0x221c2ed86991286 0x19cc44581430eae) (w 0x20ac4148cd705b6 0xa0c0e388250fba 0x71c411425d800a 0x97630a825d0507)) (q (w 0x83c00e80070129 0x203452c8197046a 0x76445862f0266 0x1412e81c705b5) (w 0x4ce1bf83e4812b 0x10ea12ec4ef0451 0x3ac16884cf0882 0xd8c18240eb81ea))))) (q (q (q (q (w 0x2192168c5350a66 0x120403c42ff8c2a 0x248203cc4e51466 0x1a3c401829b166a) (w 0x2cd418e430f8286 0xe8401180928627 0x8e05688f707a6 0xc92049c55d0c19)) (q (w 0x1d6c1a08ad3015a 0x222c37086d50d7a 0x186c02789da8633 0x2c0a027c9110026) (w 0xcdc027832593b2 0x1b84571837f0632 0x1431485531116 0x5a443087e50256))) (q (q (w 0x75404a8013018e 0x2540b4812b06da 0x208417c843a809f 0x123424288b715a6) (w 0x4ac0968c97133a 0x1d140b4815b018e 0x212c44586d50286 0x75600987570e5a)) (q (w 0x27345e9806b10ed 0x1b84063882910b6 0x2540ea80131116 0x31b442f406b800a) (w 0x1ac18c81d58c2a 0x50c39980c7114e 0x1d5c396884b0e06 0x1404a804f0026)))) (q (q (q (w 0x77406b884480d7 0x1404a806b1082 0x8fc2b68b0280d7 0xcc20a825b05f6) (w 0x1643b58821105a 0x4c063815504ee 0x4bc095816102ca 0x3d40ea405988a6)) (q (w 0x1ccc02788b700b2 0x1433986650286 0xbea02cc06b012a 0x216c20a8ae30dee) (w 0x3d600980c71452 0x2ba420a8c530a95 0x9de00981550256 0x2d7c20a8c6d1a95))) (q (q (w 0x4ac13b840d0c2a 0x137c1bf801302aa 0x4c0638add15c6 0x222c37081430e66) (w 0x1ac02c80f503aa 0x50c44587330dc2 0x13e0278095000a 0x4c063848d11a5)) (q (w 0x85c22188b480b3 0x1c6c02c8b671582 0x1662c481430e66 0x123424283a10349) (w 0x1645f488f7080a 0x222c35e8013018e 0x17e42c780ea80d7 0x67c59c89d911aa)))))) (q (q (q (q (q (w 0x1c0c0a187450e66 0x1ac19b87570e5a 0x18a4430812d025e 0x5940ad8169096a) (w 0x1234561406b8256 0x2fa45e7846d007a 0xf5201ec3410282 0x10141bf85a90b7a)) (q (w 0xeac2e1803d0262 0x31c2a984cf0c1a 0x18bc0a187450026 0x4ac314888b0daa) (w 0x5a443087e503d6 0x13fa075c2f90b9a 0x137c59c81d10d1a 0x50c3a284cf0c1a))) (q (q (w 0xbe42e681eb1222 0x208c03580eb066e 0x4ac04a800502d2 0xbe40f0406b809e) (w 0x1a3c414861510f2 0x140a187450e66 0xf9c43140eb80d6 0x5545f488f70902)) (q (w 0x10ea07ac013018e 0x234417c848d090a 0x3d441e8845103a 0x31c096812f01d6) (w 0x50c3a284b502d2 0x1854009888b0d7a 0x254035815b0192 0x239443b40eb809e)))) (q (q (q (w 0x18345dd85cd0b86 0x1d14414887905f2 0x154c03586150286 0x21ea07ac0eb000a) (w 0x4c42dd84050b52 0xeac2e181eb007a 0x133c30685cd00b2 0x229c16d82f90126)) (q (w 0x1d1425a8169018e 0x222c36a862f0286 0x185400987570e06 0x13c04a806b02b6) (w 0x3d407580050aa6 0xf46368844807b 0x18540a1873301ea 0x2bfc22f403d80d6))) (q (q (w 0x28a46a884150226 0x56c06485010026 0x24043bd40598256 0x1e72049cd4b0ed6) (w 0x2bfc240845f116a 0x3134049841510c6 0x50c39981550aa6 0xf402c80c90026)) (q (w 0x14095806b0c2a 0x2540b0815b02ca 0x99418f403d809e 0x10e0218122809f) (w 0x1ae1008d4d0355 0x146a049c52b0609 0xd4204ac537158a 0x3ae23c847d0866))))) (q (q (q (q (w 0x3aa07ac4890301 0x1fc1ba40eb8672 0x9ac4ab8aef02c6 0x1444080834f06e2) (w 0x4066c4839502aa 0x216a029c05310cd 0x334c158407980f2 0x48e3ab89470c8e)) (q (w 0x84107816f1a8d 0x2ac09b84d71282 0x2c40478d8a8257 0x50620d8820811f) (w 0x2520b1cdb914a5 0x124416840958912 0x60621c8b6282cb 0x1e420cfcd1117ed))) (q (q (w 0x199c44841a58a0e 0x198c3c641d18902 0x74465e41d58c92 0x16d429d860283a3) (w 0x275c2ea4201850a 0x2012107c7c30fa6 0x172c2a886fb01ce 0x39e41688211606)) (q (w 0xca0dfc1bf0065 0x8c402b4205840a 0x85e124803280af 0xca124c24f0065) (w 0x12c01941c5838a 0x91e12380328097 0xca028c0510065 0x9bc01941c18382)))) (q (q (q (w 0x99653b8032849f 0x30f2135ca790065 0x8c43a1426f8462 0xac660d803284ef) (w 0x167a168c2311539 0x8c412143058462 0xca664480328487 0xca199ca930065)) (q (w 0x326c0194339988a 0xd2e65b80328677 0xca1a8c9ad0065 0x1c4019435b9862) (w 0xd7648c803280e3 0xca1b1c70f0065 0x346c01943698dc6 0xd961b2803286e3))) (q (q (w 0xca1b9cd4d0065 0x8c46f143759a1e 0xdee1188ace86f3 0xca1c5c2311b89) (w 0x8c43ac438d9bea 0xe7650b80328733 0xca1cfc43f0065 0x2fcc01943a199e6)) (q (w 0xe9652480328747 0xca1d4c8dd0065 0x24f401943af9482 0xee6118850c876b) (w 0xca1ddc45d0065 0x31f401942dd85ba 0xf1653080328783 0xca1e6cd130065))))))) (q (q (q (q (q (q (w 0x2c9401943d18e6a 0x1b6036803287a7 0xca1eacd210065 0x349c01943e98f0e) (w 0xfc66ad803287d7 0xca0e4c1c90065 0x1a9401943f78be2 0x100628f803287fb)) (q (w 0xca201c7990065 0x9fc019440b9682 0x10363da803284ff 0xca0e5c1cb0065) (w 0x27c01940cf819e 0x10464008032813f 0xca20dc4a10065 0x8c446b442395ae))) (q (q (w 0x9c61388032884b 0x1142203c4070065 0x4a401942318462 0x10ae30c80328253) (w 0xca219c5470065 0x48c01943818702 0x1ae03580328247 0xca126c24d0065)) (q (w 0x834019427384e6 0x3860708032841b 0xca13ac2750065 0x4c06340338072) (w 0x100620085288073 0x1cea21ac48b1009 0x17042dc81eb0b86 0x176401c443d872a)))) (q (q (q (w 0xbe43e58b3b1416 0x24dc2968804887f 0x1f343e182f9099e 0xb144164451807a) (w 0x2852162c8231052 0x16d449081ad04a2 0x144229c6730cfe 0x11761dd876a88ab)) (q (w 0x31c1058db912fa 0xb140a188d10072 0x82e41688291046 0x131a162c2f70191) (w 0x71c1054461891a 0x55402d420b88a2 0x11be0ff803888c7 0x50c3998caf0416))) (q (q (w 0x28407c83508417 0x342450a81ad055e 0x19cc49b82510cfe 0x11c622880511242) (w 0x80421e8c5f10b5 0x26244508553050a 0x1a4434989710ea6 0x10f65de82f90d1e)) (q (w 0x342465a80170281 0x50c49b84170dd6 0xf44e7876b146e 0x1144238843d0786) (w 0x5c6e941418416 0x98c2c8876b1386 0x1bac684805f0fd6 0x20744908143126e))))) (q (q (q (q (w 0x71c3ee88251052 0x8020a0c4510282 0x1a4c4b887531142 0x208c4328bbd0d1e) (w 0x34ac0a541418282 0x2c40f680e905aa 0x6dc15582af0142 0x1d5412a86730cfe)) (q (w 0x7b623781408297 0xfac100ca1f1a39 0x3e41cf420b82aa 0x82c0b38263994a) (w 0xbe40a5820b82aa 0x7b4411886110ca 0x11440a081550072 0xe542f585b88283))) (q (q (w 0x32ca0a5c051196a 0x50431581430e66 0x3e41fb41ed807a 0x99c6848bbd0ed6) (w 0x50446c8921126e 0x18540f681430d1e 0x5020f6c97d0282 0x1a3c0f688d90c2a)) (q (w 0x116c2fd41ed8286 0x367c1428a4305ab 0x19fc0a18733100a 0xe43ab872d0ce6) (w 0x5060a0861503da 0x28405483d30f11 0x28543b581ad055e 0x19fc490825104ce)))) (q (q (q (w 0x15642fc40a98ce6 0x99c025876a83db 0x1daa054c9210152 0x1e9c0638267002e) (w 0x1a3c58280a91242 0x3e4203439f8286 0x208c08d817d0ed6 0x1f34244824482fb)) (q (w 0x91612287cc887b 0x120412280c10819 0x12240bb440d8cce 0x31c22a843c82ef) (w 0x10340a080f1043a 0x117210ec14101e2 0x20b40b1835f1942 0x58e07887c31046))) (q (q (w 0x120465f80730f3d 0x91446382f711d6 0x3c43e689370bc6 0x99c6d940738282) (w 0x22c420c8921112a 0x32843b94245802e 0xffc122835f90d2 0x36040644245802e)) (q (w 0xffc47588ef081e 0x103e0258452881b 0x1a3c1228b5d081a 0x58c03980d10286) (w 0xd7a039c141043a 0x103c10e83ff19da 0x8740b180c7087a 0x1ce039814101e2)))))) (q (q (q (q (q (w 0x3c40b1c1c70f85 0x60c5ad421d8282 0x1ce039821d06fa 0x87403980a9018d) (w 0x293c26c4073905a 0x2a60c1850101fa 0xbcc0e781950711 0x24dc49085b505ea)) (q (w 0x1cb40f686730cfe 0x1ca0e7c2850eae 0x40459c4073838e 0x201451d82d48203) (w 0xa1401c8887103e 0x504078821d8f86 0xf4c5d9424580e6 0x207c2f380a10426))) (q (q (w 0x5f41428039105e 0xb56039824502fb 0x168c054c0a901cd 0x209416a80390ace) (w 0xd7e0a08073048a 0x1dac1fb810701cd 0x20941af87a702e2 0x91401c85670b46)) (q (w 0x39e16a814100e6 0xa1440f80f90425 0x3a4162891482e3 0x5c4142881f0426) (w 0x1ce073824500e6 0x2eb42408181197d 0x2eb2073c7cd087e 0x39c06341718912)))) (q (q (q (w 0x1002073c7cd02e2 0x2444244805d05f2 0x18543e680e70072 0x1cc0a080f10f86) (w 0x208459c881c81cf 0x22c426f84e507e6 0x1dac20c8db90afe 0x38420b8c823002e)) (q (w 0x2ce407e881d080e 0x22c426f84e51042 0x5c40638dd3183e 0x12643d341719046) (w 0x71c41181711a12 0xfac652417181ce 0x82c0b841819a3a 0x185403940e781ce))) (q (q (w 0x18b43d7407381ce 0x5bc00d822481cf 0x1fdc198819d0472 0x2c417a82f30b6a) (w 0x207c01c87550cfe 0x25f412d82850ce6 0x1f5c3e187bd0f9e 0x6c4be80488037)) (q (w 0x2c60a080f100e6 0x2c408ac0130229 0xc5c11c833082e3 0x2d1c0748915044a) (w 0x2842da81ed032a 0x1d5c40f867f0e5a 0x5c4105c2850ce6 0x50407880730036))))) (q (q (q (q (w 0x2a468441718162 0x6c2b385a30eaa 0x2c401c814101e2 0x20b412d882502e2) (w 0x8cc48f40a980e6 0xbe434c867f0c62 0x6c10580a882e3 0x2c40a080f100e6)) (q (w 0x502054c6150037 0x6c0e385db01ca 0x137c50540a98152 0x3960ff87cc8163) (w 0x3c408a80390416 0x1ce05480730282 0x1ca054c1710ce5 0x1f0a00dc01b0c2a))) (q (q (w 0x41c1a84073807a 0x3a407e850481e3 0x55408b815081fb 0x24dc1818210822f) (w 0x13c2ce8b0b004a 0x20a466b882b105a 0x1c340a1868f104a 0x5060e3801b110e)) (q (w 0x33f20ffc2f90fdd 0xc4025851907ea 0xf424f8d65022e 0xe4381888b0d7a) (w 0x6c3ab872d0026 0xf4107420b850a 0x8460aa805b0036 0x3f652180fd0425)))) (q (q (q (w 0x19cc33f803d041e 0x50416d87570e5a 0x82c4bc420f8036 0x1d5c3968211050a) (w 0x4c153826d05b6 0x50600d8141041e 0xb6a105c0090199 0x506339814102e2)) (q (w 0x59a0b8c567039d 0x59e02581550402 0x5540d28a1f01cd 0x16ac04741a58072) (w 0x8941728ae3004a 0x38146c5888b0dc2 0x1d5c3968039085e 0x3a4109881e804b))) (q (q (w 0x19cc33f81a5004a 0x5c40394025850a 0x23e416839f0282 0x23e04781710281) (w 0x23c0a080050439 0x137c1708928800b 0x201460383170902 0x50c3a281550592)) (q (w 0x20ac047800502fa 0x920b8c82d0036 0x19fc0a0856701fa 0x1408b804b0ce6) (w 0x7c2002c171011e 0x9840024025832e 0xe9c1d8408f838e 0x2a6c2e28c0704ae)))))))) (q (q (q (q (q (q (w 0x2094415882d04b6 0x940a187450e36 0x1400d86730cca 0x3f40a186c881fb) (w 0x18c404780fd09c6 0x1600286730cfe 0x54405081750c49 0x6e0aa801b02ce)) (q (w 0x12047c18300b5 0x36e440240fd8c2a 0x1a3c18d8d09150e 0x58a08bc8230286) (w 0x71c08b8141807a 0x34320a8c0fd022f 0x5c601e816388de 0x6a0bac151000a))) (q (q (w 0x5d4339867f0c2a 0x25d2002c00502a2 0x4540a8401b96f6 0x1607e80050152) (w 0x2a601e8de50f99 0x208c07c82c5126d 0xc8405f83511bca 0x1f32054c0050152)) (q (w 0x1419040fd82ba 0x54605f824c822b 0x1aa078c0bf01e1 0x244451883b715ea) (w 0x5f60b388e682eb 0x2a4030815502ea 0x10ac0d54175800a 0x24ac0f589fb15ea)))) (q (q (q (w 0x18a41db861b06fe 0xdcc00989111462 0x14c2318911076e 0x14054806102ea) (w 0x1ac16083d482eb 0x5f44888a31076e 0xcc488406b82aa 0xce002806100d6)) (q (w 0x1ac01981670c49 0x2a40308175038a 0x74449406b800a 0x168c002880705ee) (w 0x1403580690f4a 0x18e200ec0051856 0xf40a180a98e66 0x5d61db81fe82cf))) (q (q (w 0x65e4168ca10ed5 0x6960d887310191 0x2b8c3c887310f5d 0x694063861b06fe) (w 0x19cc44586990dc2 0xd44074835901e2 0x2fc566835d032e 0x740b3805100d6)) (q (w 0x65e02888e6803b 0x740aa806102ce 0x5d4312401d800a 0x1a643818ccd035a) (w 0x1f5c33987570b12 0xf43e187d50fa6 0x23c1be4175803a 0x19da047c06b02ea))))) (q (q (q (q (w 0x330c55c41759102 0x152a0d2c7d70b12 0xedc48b85ff12fe 0x50c38d81a5082a) (w 0x118c039803d0fa6 0x7404781550026 0x1404e401d80d6 0x7fc2178632811f)) (q (w 0x1f0c139854d0f96 0x31c01e818b041a 0x74047806b0346 0x5460288150813b) (w 0x276047801d013a 0x7404785550315 0x1cba04ec09d0347 0x330c2a685f70b02))) (q (q (w 0x1f2c139818b085e 0x65c039803d04d2 0x18401c815500d6 0x68c00e8005013a) (w 0x34340ae808e803b 0x1ce00e806b807a 0x1c204ec14b0039 0x64c017805d082e)) (q (w 0x3e415f8019156a 0x65c1ad808712c6 0x9c1a6820706a2 0x208a00cc051017e) (w 0xdbc3d8402f83c6 0x3e40ae807190aa 0xbc06380bf06a2 0x23c2a98073013a)))) (q (q (q (w 0xcd453984b2813b 0x641ad834d0112 0x14400e809d004e 0x23c03980bf06a2) (w 0xdf200cc01d0c2a 0x3c40ba891b01f2 0x1cc028808f0032 0x1ce047820d0033)) (q (w 0x282c04ec6151675 0xf43e1807305f2 0x640478151003a 0x161c17c82a280e7) (w 0x23c039855506d2 0x14401e87c30032 0x640e280730c4a 0x185407e4019811e))) (q (q (w 0x74231806a80e7 0x1854019408f8032 0x55400e808f00b6 0x1dbc40d40198032) (w 0x64002880700c2 0x646f28d7c803b 0x16e4be80748067 0xdea047c0330032)) (q (w 0x7400c80f182aa 0x1ac00ec08f02ce 0x1b9207cc11500d7 0x71c07c801d02ba) (w 0x3f605f8bd481f3 0x3e4030806b0c2a 0x6cc00ec005003a 0x640d48d0d00d7)))))) (q (q (q (q (w 0xfe43e140f9807a 0x312c27e414b807a 0x8ac3e58cb105f2 0x24443e684170442) (w 0x3e401c87c30a92 0xf40a587d7003a 0xf40a587d70c2a 0x1f0c48087d68297)) (q (w 0x54601e814b0faa 0x15543a8833d03ed 0xe43e181210f96 0x19cc332888b0daa) (w 0x1f0400c814b0faa 0x3e44888417000a 0x743e6822b02a2 0x3e60a88615007a))) (q (q (w 0x37a2090c0050642 0x41c35d89570af2 0xe2c1ca80bf0aee 0x52e07c801d0032) (w 0x2ad4165802d012d 0x31cc06c84470326 0x22420481c3029a 0x111414c8de9145a)) (q (w 0xd4c33380c5163a 0xb60a580f9003a 0x52c0168bad005d 0xcc090801d0456) (w 0x3160bf8cda812f 0x25c03882f91b0a 0x3e4016802f018e 0xb609080330296)))) (q (q (w 0x2c9c33c804d0ee5 0x7445d6402f820e 0x21545fa87b1018a 0x19cc0f98699005e) (w 0x64035882310ce 0x3e400e802d0ace 0x1854047401d8242 0x1c1403a401d803a)) (w 0x55466d8d090032 0x7403080f901fa 0x18407e8615000a 0x6607c801d000a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,17531416866987304116371462),(2,1523767),(4,58830784421895),(5,252569994517407202232112463894),(8,59485062437019639940397353020015870024),(9,1761313),(10,202317723639856),(11,118208171581585),(12,1695930),(13,277330306866276256179238010914),(17,3724368744993824620565539639631365104503808014),(18,166042362306595),(19,968387732626915470),(21,1053958324973297819),(27,16107921520),(28,704545),(30,1523743),(33,10551893424771143294983),(36,16107430000),(37,87420906364974),(39,175929444081696),(40,113810124955694),(41,128657893703713),(43,113259362508847),(44,69521536649076471536820255),(45,131956495212576),(46,132503030603822),(47,15054128486197920129056),(48,12214255649),(49,70730425570698803507068954),(50,710611436383737471204996694048),(51,152463450066007834222526869607656032845856),(52,123707273224246),(54,6899793932026177134622),(55,47758325767883441664434204),(56,8265123215508996022331),(57,1085493966315700254),(58,16107970672),(60,569518312461003295929179299866),(61,932345738648887327),(70,65894464019793467095040148),(73,7707592979996658691782045692731464),(74,106394327545140722933620768),(76,85772108693537),(77,58830448975883),(78,1085487367567679518),(79,118210050646062),(82,131956093468784),(84,1855615003308310558),(88,14831550496),(89,50033617788957),(91,132503030833198),(97,594266229114237516245046124570),(99,1753174),(100,1277980),(101,123155436535866),(102,32342455257719094366240774),(103,596757828733772546724601143342),(104,127008291610783),(105,1777768),(106,102815948431406),(107,925799),(109,1013428677844263113),(111,842268248410013742),(112,596757828733772537927501488174),(113,65288746528713412862705809),(114,123155906224158),(115,981870490338148385),(117,8523382168583398432918),(119,3210003715041821712398),(120,1035928530279850017),(122,8080110801279542091798),(128,581901642195339221187758891041),(134,1693439231999533084),(135,70730646931627688827117610),(136,436941170468586717118562470338356907819023),(137,8302025743848468324497),(138,12483739807),(139,15033909280),(141,1008908581581832225),(145,53194765430097064021450774),(146,1058448727105191982),(147,1612350796187099174),(148,11806974639951050965022),(149,2150190451166623591223145204506647),(153,113812742193227),(154,8523359635189951356974),(156,56523849801454338206597134),(157,1288047087694594070),(158,1288047087694594062),(159,1288047087694561294),(160,12483543072),(161,413),(162,247617327665905495750696239135),(163,59380809392170),(164,86871888756769),(171,123709756268697),(172,554663031952622188590629380118),(174,15436537953),(175,1080993118353334442),(177,132501754617886),(178,7708187193029125778180023014596640),(179,131956831895710),(181,218255339896838),(182,1441281085924556832),(183,222653386407942),(184,132503634690081),(185,120410617757855),(186,8634112174271495790734),(187,30831298185886983338442784),(188,224852409663494),(190,8264965591725288833057),(192,1008893738174758945),(197,1080990919330029614),(198,1805998431794724936),(199,1058470170803527726),(200,1837523629186318408),(206,14905419600110310195234),(207,106393515834298360130027552),(210,111230030895630448545554462),(211,106393737249296278226206736),(212,1080950775141892126),(213,12081004712),(221,93702598165046504173453352),(222,10847144912192706764806),(223,100616656707630),(224,127004935774254),(226,127005875298350),(228,8670811982342277775406),(229,8892366574258851520558),(234,56829162284100301369451494536578220087),(235,7505377983709173423877756247924786),(237,30830486416546750760304646),(238,1085480765128712223),(240,1711574588062572604),(242,1080990919330046118),(243,16108036233),(244,8892371075658583056529),(246,24831107122),(252,2140029502325308604422),(253,50184320121860138040179832348880232454),(254,10994736881380184383498),(258,129205167022126),(259,14228750536),(260,6936818032816577257612),(261,264950301936509483293604118543),(267,96768433111086),(268,15503909071),(269,4169455110747740078114),(271,14942272545964605792262),(275,31133529438104465258635274),(276,31738103172507353634668578),(278,16108069005),(279,8892389092256384262289),(280,8855473083357954695190),(285,1360149213027319846),(289,8523413693780991590447),(291,94019452526638),(292,93469629595694),(293,1040455773099507751),(295,97318121644078),(299,1657386792527454249),(302,259998541668872161279995117602),(303,50180385232885341968731617219062284294),(305,67705749572678734206844961),(306,103915459821614),(309,93469830922286),(311,128657021952047),(312,72846414752957380297039918),(314,8523382166934332252206),(315,126457998663727),(316,131956092559392),(319,8855477611150462533678),(321,123157785346080),(323,1378133375436881971),(325,986406529988247702),(328,1837523630058872904),(331,1548320),(333,1823983689890258959),(334,8634058128873185140766),(335,14351814606019314769930),(336,1013428124061474966),(338,50033685356566),(340,846783329437295936797848035379),(344,1035927981263011886),(345,70730204047574910324097055),(346,3221479453),(347,481935193209544730),(350,8597025012095827361942),(355,10469744731),(359,8523382164185217736849),(360,1035928531555762223),(361,7464206541237380055199449050636322),(363,10469253151),(364,4132548109053532528672),(366,1085494515199189038),(368,1013430876934242385),(381,68009751608732953795108895),(382,166029410197518),(383,132506587021408),(384,27202970916779489044283398),(386,1040455772025569327),(391,3689560502618242146319),(392,47834259308566),(393,1000352269497775491762478137376),(396,31133529613766843307409439),(400,12215115830),(401,481935193746825247),(402,8634112177562110877783),(403,123707272380444),(404,1040428282355720238),(406,111225344747052895085920290),(409,101716235460654),(411,1008919576832491553),(412,8670987648019868377134),(413,1085496717980573742),(415,10551893420373029634070),(419,1053965465220816927),(420,12027736546106405347334),(421,1013423729169014830),(424,932332544376094766),(426,120409074098346),(427,1085481321059459118),(430,1013397337400287278),(433,70730646931632093517832238),(434,1085494518957285422),(437,58830449360938),(438,1008926173902356513),(440,8375664084310824402990),(441,824251650273296430),(442,842268247806033966),(443,1040455773166624969),(444,1035946124346056751),(446,12483526688),(448,69823066965548806469451822),(450,12765556771658379026443),(451,12765628834200420605963),(454,1058448729051447342),(456,170436315242534),(460,1053945129088532527),(462,8597218666330316947502),(464,129205234262062),(465,1058449279075696686),(466,1058448728715903022),(468,8670987630975223283758),(470,113813212414094),(471,69823362217045024662757422),(472,34156139351234942849056802),(473,131953543487632),(474,932333094467485742),(475,113809185431598),(476,1053962723153895471),(477,968361341327908910),(478,93468958605373),(479,72543186948640974223704095),(480,1044962122310950958),(482,1058448728581586990),(483,30830966076933064280522758),(486,1040432681274720302),(487,1504246261309063182),(488,72844680538322124657705006),(489,716156463458951214),(495,936862535504150543),(500,132503232192558),(502,30226724523534539154522129),(503,123709286916303),(504,1080993118353317934),(509,1085487363003785247),(510,69823841746828046554710062),(513,716157013214765102),(514,463918595677175822),(517,1085496714423746606),(520,6899793938073491087390),(525,1058466321506164782),(526,1053929181807083550),(528,132505379938449),(529,8671005645374336647214),(530,927842139223859247),(531,1080990919330169030),(536,1522266157846528083),(537,1040432131384459310),(538,6510272537),(541,940864656544559606955720015900),(548,64383085321286005657092240),(550,8634112167667311427626),(551,217),(555,981871590655082529),(559,123709622419609),(560,247614909666674293456846798854),(562,127008023109787),(563,1540279456911474758),(564,1540279456911474710),(565,12618554814704822829078),(566,1540278906820018198),(567,794657),(569,1085494518957351078),(583,132501755527201),(589,53332488224793),(591,886435798775263908914981978191),(598,8264852999530279600158),(599,123159866687693),(605,391843406298734618),(608,277331515939561726010775109666),(610,1558296054712647754),(612,1558296054712582170),(613,1558295504352788506),(615,753724),(619,463901001343385614),(624,30225064149929771279663110),(632,794823699591872109683300106262),(634,83569393541144),(636,1080992564033462302),(648,121510733349021),(649,106393072887286448926679072),(650,1585320400450560032),(657,170427993727014),(658,1657386792192172049),(668,7248248864),(671,927828394321231905),(673,986402131404865678),(676,123155906789409),(680,194620672491619),(681,1884387),(682,1917155),(683,8523382168583801094294),(690,2007220),(705,65289410557456870878118033),(711,1693550279385694281),(718,62129588461610),(720,123707340349597),(735,119303521927200),(741,7584047181),(744,1080990919330308294),(755,123155503128600),(758,13355924651156800397354),(777,424),(782,10469728316),(783,247603725626923168463912689679),(785,179772432924678),(787,15089887040847405711394),(788,1035951070201561121),(791,3514655),(794,128657693171867),(796,1693485416722972702),(797,3318043),(798,12684501099),(799,3383583),(803,17594266599438),(805,1360178904270495758),(806,118210050850999),(807,123709756686493),(808,671794),(809,3186983),(811,3186987),(814,121510599155912),(815,981870487184031777),(816,175929444237359),(818,3547439),(819,127008090284239),(820,3186995),(824,8302021208909202776206),(825,432),(827,1053962173465280654),(829,86871888822305),(831,3547447),(834,8302021240799134081227),(835,118761685475478),(836,594280738806936846278479700010),(837,8523238036351483216022),(842,927825092095434830),(844,3547457),(845,111229661915688235847770129),(846,15827770336038032629782),(848,986399382491603098),(849,8486322008206566809616),(856,8892389116448727556303),(860,58830785044567),(862,3514703),(864,123709890977992),(867,3318099),(869,10551929453568162258970),(873,3449175),(874,3514711),(876,8486515704233438339277),(877,3383643),(878,3416411),(880,3514715),(886,436899747295887392),(896,123709890822301),(897,3449191),(901,1008926169338945623),(902,3416427),(904,3481963),(908,123709756661965),(912,103916399558813),(918,3449203),(920,175925820104729),(924,8855473083357954695207),(926,1540281106246066198),(937,3383667),(938,491568),(939,420),(942,824246703410585742),(947,53332488683552),(955,842274846687944858),(962,1013393482733314071),(971,1058466322848104590),(976,1630431714076123171),(980,1058466323519627468),(1000,93698650796019503876988959),(1004,8043613682685285965914),(1011,6774572423133787505701355407032334),(1018,12322780866295170981919),(1021,3221487645),(1023,129207784546474),(1025,21475270688),(1026,88),(1034,86446867058562757462065183),(1039,3691397142),(1049,10551947481160811274251),(1050,842273747780182166),(1061,203424282624101),(1073,8302021240248908120221),(1078,15089887040847741313058),(1082,8154447287109207810198),(1087,569514684466311547505743290383),(1089,91268995489841),(1091,416),(1093,428),(1094,247723820377620494),(1095,1035951067181686880),(1097,4026925088),(1101,12987453666283154538528),(1102,486442092177588256),(1103,1035945572240769113),(1104,3449209),(1106,17594266632214),(1118,1657386792527921199),(1119,14315123789751940145186),(1121,8892344068353730928655),(1122,1058470171944542378),(1123,1080950781651451934),(1125,5905973280),(1126,3481959),(1127,58830784872486),(1130,802898),(1133,8855473096556791848992),(1135,1040445322906222615),(1137,3547423),(1140,11142297321521979711530),(1141,53332488618016),(1142,175929444130848),(1144,884828),(1153,120960977617055),(1156,1040440377856114857),(1157,118210788810902),(1158,355810211233259542),(1160,123155906691105),(1163,1013423728900579470),(1168,393248),(1170,247614305093061503704348508170),(1171,355810211233259546),(1172,62129588273200),(1173,58830784905258),(1174,26391433527334),(1179,491552),(1180,360331405596942367),(1184,463901001410535438),(1185,3514721),(1187,3449143),(1188,436899195660927008),(1189,3288653839),(1192,86322065391674),(1193,129205167038621),(1195,1058466323049865370),(1197,123155772080189),(1198,1053962723153895575),(1199,3481903),(1202,3080293),(1206,1085496717980688557),(1214,7583686688),(1218,1008923976489705526),(1220,3416445),(1223,12617998506),(1227,102815075917977),(1228,846779544954421390),(1229,123159933321276),(1230,103371644061157803948630038),(1241,13651072556336153288754),(1244,120408805474463),(1245,106393515834328600525152288),(1247,103371201177208931308200006),(1248,120960977658043),(1251,1878059874660343890),(1255,3154378769),(1259,1053929181136314398),(1260,1053968771675086944),(1263,8265123215508995563547),(1265,1558298803491651610),(1266,270233571908861974),(1267,102816686727321),(1268,3481969),(1270,123159933321309),(1271,129206173802669),(1277,96768432914478),(1280,1053962723422486682),(1282,103366643867802),(1285,6174507040),(1288,8486484158686758821927),(1298,102816753819802),(1300,1035907085977788447),(1302,14161477815),(1304,123155906756641),(1306,103916131229862),(1308,86871888076830),(1309,3416435),(1311,127005942538286),(1318,1441254145943535646),(1320,13208332681418425950255),(1325,981871589849776161),(1327,1040455773166624934),(1329,247616118444883924500302872582),(1330,102815008759950),(1331,120410953302203),(1334,3652689537967054733318),(1335,120960977617083),(1343,29058531360),(1344,1040455773099507878),(1345,100616455323807),(1347,10671595673),(1351,131951059410991),(1355,1035946125889749142),(1357,1657386792460615727),(1365,120410617782426),(1371,57494912166266088324436131545224568858),(1373,927840490828922958),(1374,25233645593),(1375,17044175241230),(1378,1585320401255989280),(1379,1008893738108059706),(1380,896339318646771019362620227614),(1385,12618036867212570648598),(1390,50583642497050),(1395,8486430115490425069607),(1396,86871620321313),(1398,123707608785049),(1400,6715263390866586460175),(1401,15235342503),(1402,12282405017),(1405,1080950775276232734),(1406,53332421525578),(1407,8486488679886492393677),(1409,6577414231),(1410,21475098653),(1413,1630365194696540234),(1417,12765628834200219279389),(1422,1040449725517127830),(1423,846779545021571226),(1428,118208171557006),(1432,1085494518957400233),(1433,103916131229846),(1434,14905419600110645796898),(1435,1080977165501472815),(1436,129207382008015),(1437,1008926173902381086),(1439,8634058125577939419334),(1441,981902380336005170),(1448,1558296054712688666),(1466,986391685037899935),(1468,127008761258150),(1469,1842027227269890082),(1470,1396163716932059167),(1472,73752592536779443454320793),(1473,129207783759947),(1479,102816485294234),(1483,206715099045927),(1484,24832008290),(1489,2028466291749552967052931537059846),(1491,199018785882147),(1496,132503365746742),(1500,24832139314),(1501,7584178236),(1507,50031000551453),(1509,486447589735653418),(1517,856725237389638850564774412314),(1521,534850550051423518200377278608),(1527,1022419932032606358),(1535,1612345298024587305),(1539,208914793455708),(1547,100615985537169),(1548,120960977617053),(1551,53332488675360),(1552,1085496717980950733),(1553,277330306866150144393750110242),(1554,436899747228778528),(1555,3448920),(1556,846779545692618903),(1558,10551929453568162258958),(1562,175924612169745),(1563,67705675483925524502544414),(1564,1053968768856514614),(1567,102816619479190),(1568,118210050842790),(1574,1080993118353580239),(1575,1044962122311327951),(1576,932333094467485841),(1580,118761685950623),(1585,203416228257845),(1590,25233858663),(1596,1630397080533745738),(1599,113260167282749),(1600,13651572478434511044624),(1603,1008885487811043375),(1605,66498447071048940483936400),(1608,1053962723153674399),(1610,120410080772283),(1614,1657386792527913008),(1615,1657386792527913007),(1618,123155772538913),(1624,981871586695684126),(1625,1693479914332626974),(1626,1058466322915647630),(1629,123155503587415),(1630,123159664853081),(1634,1008921775722152029),(1636,7600878300365559554063),(1638,1612347497450889254),(1645,100616052662429),(1649,824246703410593945),(1650,8855364983772758269967),(1652,1752103671812636722),(1660,12617998487),(1664,124806650757288),(1667,990912328102273181),(1668,12483526717),(1670,132501755133982),(1672,981897974974750798),(1678,123155772473377),(1686,8855473096552094556231),(1687,8486322015906839584791),(1688,1008905284121591904),(1689,1035926881885814886),(1691,100949106358957323512569887),(1692,1396163716931960863),(1694,1441214007192444960),(1697,12550840477),(1700,1013424829015400495),(1705,14497276083),(1708,981863890114289680),(1713,126454307012669),(1714,916146359718113004724490223646),(1715,8043744286519219970071),(1719,747805852612901954708832616486),(1720,1080987066475348001),(1731,1080992567254687822),(1732,129207314800791),(1740,13208350699117684908079),(1742,1693485416991998058),(1750,927825092632322126),(1757,927827291655610446),(1758,1080990919330291919),(1770,1008892088639234076),(1778,1966177),(1779,102815008759953),(1789,1035914782559707169),(1794,24830951459),(1796,53332421566496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2518805 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0421983af0355 0xf4a00ec1c50032 0x32ec303402d8172 0x1a6c4478773005a) (w 0xce6f28282805f 0xeec3d887310f25 0xbc3b980c7182e 0x27a434c87330d36)) (q (w 0x204430986730286 0x6441d8823000a 0x1ae05f835c805f 0x207441485250ed5) (w 0x1a5439e408f8032 0x227c4ce40979072 0x25e23580970682 0x50408a85a106f9))) (q (q (w 0x1243eb40338066 0x28fc161801c8093 0x140308013016a 0x7455e8780803b) (w 0x50c399803d0072 0x293200ec03302ce 0x50c347801d04b6 0x3c4030401d807a)) (q (w 0x379401780050173 0x182017c033003a 0x74002803300d6 0x2e401940c5805e) (w 0x2e6062801d000a 0x55c2d0861d01cd 0x168404c40c585f2 0x27a404780c501b3)))) (q (q (q (w 0x7405c802f0c26 0xbe002803300c2 0x55400c80570eb9 0x5540168262811f) (w 0xc43258a82805b 0x1403081550eba 0x3294019861312be 0x18400e8c17005a)) (q (w 0x1982016c0050066 0x305c0a1868f1a12 0x18400e802d00d6 0x3472016c0050066) (w 0xcc030815519b6 0x1ae016801d000a 0x23c0aa81c51505 0x14030801d005e))) (q (q (w 0x1aa017c02d0066 0x14030801d01b2 0x124017802d0066 0x1f408f401d807a) (w 0x185400e402d810e 0x5040b8801c805f 0xf60c289b88067 0x45a00cc0190849)) (q (w 0x182024c01d0c2a 0x554019800519b6 0x1ac0c0803280d7 0x76024801d0c2a) (w 0x18400e80190065 0x197a00cc0050092 0xf44f6807115ba 0x338c0748d1d0072))))) (q (q (q (q (w 0x1840aa8033194a 0x64024811b000a 0x9dc26e4005805e 0x7616680048033) (w 0x141ca8553031d 0x50c3998d9c805f 0xbbc0458a008067 0xdfc2a1403d800a)) (q (w 0x30b42e280310b62 0x19cc471859d102e 0x12606386130e22 0x12035c2890009) (w 0xc2c0024071851a 0x23e1018004810f 0x1205cc2050009 0x40c00240c58216))) (q (q (w 0x39e084800481b3 0x12078c2e30009 0x41400240f981f6 0x3f607f800481f7) (w 0x1207fc2e70009 0xbb4002410385d6 0x41e1748004820b 0x7f2084c2ef0009)) (q (w 0x74143410b803a 0x3de00e80f6822b 0x1206ac0d50009 0xb7c0024117851e) (w 0x47e18680048237 0x2542090c9970009 0x279c0024141803a 0x54657680048297)))) (q (q (q (w 0x120abc26f0009 0x263c002416794de 0x5fe00e81f882e3 0x120c0cb750009) (w 0x2c7c0024185987e 0x65e00e8ac6831f 0x120d1ca650009 0xce400241b19852)) (q (w 0x37e06f80048367 0x120e3ca250009 0x325400241cf99f2 0x78e00e8d6e83a3) (w 0x120f8c68b0009 0x350c00241f386e2 0x7e600e830083ef 0x120fec3750009))) (q (q (w 0xde400241ff845e 0x80e32680048403 0x12102ca050009 0x379c002420d871a) (w 0x8461cc8004841f 0x12109cd070009 0xe84002421d9882 0x8961d180048443)) (q (w 0x12115c3a50009 0x2574002422f8752 0x91639080048467 0x12065c01d0195) (w 0x5b4002424d8772 0x9864e0800482db 0x12131c3c50009 0x1ddc002426987a2)))))) (q (q (q (q (q (w 0x9be4cc800484db 0x12139c96d0009 0x1b40024283906a 0xa1615e800480db) (w 0x12143cbef0009 0x74001428986aa 0xa361f880048007 0x120e4c1c90009)) (q (w 0x2e3c002428f87fa 0x72e0e580048533 0x1204fc09f0009 0x1f440024135826a) (w 0xaf620880048547 0x12160c41b0009 0x108c00242c594ce 0x49609280048593))) (q (q (w 0x12165c9530009 0x82400241398272 0x7600e812a800b 0x37c095c26b0355) (w 0x31408440df8532 0x9ae14b81068413 0x9aa166cc390bed 0x137c60f42d5818a)) (q (w 0x31c045816705b7 0x1f34057812285bf 0x21d406382df1022 0x7440b38aab07d2) (w 0x185c041808b00e2 0xb5408d80f104fa 0x47408c807681e3 0x140c0e44077862a)))) (q (q (q (w 0x85c0ec80770842 0x22c1f481ab02ce 0x494112829900aa 0x72c10480c500ef) (w 0x47601780f10c2e 0x2aac1ce83d704e1 0xfa40d5812b09ba 0xf414c81090116)) (q (w 0x3c430b80c50396 0x1dc11540f1823a 0x2e4017854901b2 0x280203bc6170396) (w 0x1d5c39680e11732 0x24442a480d90a9e 0x47602981550c52 0x472067c05d019d))) (q (q (w 0x1de30b80f100ee 0x3c610e826d0405 0x1dc08ec2970409 0x9141db83728247) (w 0x81409185491222 0x10a446a412380ee 0x14c314854f1402 0x1dc1608123023a)) (q (w 0x3fe17880fe80ef 0x205a03bc0c500ed 0x205a091c1270556 0x9f408341278b3a) (w 0x59e17881028257 0x21e442f85ed1089 0x20e424f885e8407 0x154c21781b30413))))) (q (q (q (q (w 0x9c607e8548843b 0x1132160c5530365 0xc409242d59b0e 0xb7e09d813f01d2) (w 0x182c30184f304b9 0xc1c18189891142 0x5b429c86910d26 0x49212ec7e310b6)) (q (w 0x10a4074847b07b6 0x2841bf84c50992 0x31c47186db05be 0x1204244874f0e8a) (w 0x974272889d0c16 0x154c2dd85c10b86 0x4a212ec0770172 0x170c305874f0d32))) (q (q (w 0x32c405c85530b76 0x8a2094c07704ba 0x182c30184eb09d2 0xc1c18189891142) (w 0x5b429c86910d26 0x21942a985bb0b86 0x4a405c88550fca 0xd5c488412980ee)) (q (w 0xb0405c86170252 0x87c09e412980ee 0xaac32a80ab1296 0x19fc47181bb055a) (w 0x163c14888ea82db 0x153c61a83ed16f6 0x21743b889210636 0x1a643f1885710b6)))) (q (q (q (w 0x23340a187330ce6 0x139444d41bb8c26 0x1bac07e81070116 0xc6c17881cf0286) (w 0x322114c6730d32 0x1a6418d82290612 0x33c0dd82298ce6 0x1dc09486170396)) (q (w 0x276409585f88377 0x24dc178895b01fa 0x4a40dd87570e5a 0x185c0e580cf1222) (w 0x2ffc5bd40cf8252 0x217418d854f00be 0x20e43f1885710b6 0x1bac3398699101e))) (q (q (w 0x6ee30988cd0286 0x4a406780770452 0x8540bf85ec8397 0x1c4449080431066) (w 0x24dc339861311c6 0x219442a883b10ce 0x1dc0e588110f9a 0x1a72021c129019e)) (q (w 0xcdc036888b015e 0x184314836d1222 0x1dc06780430072 0x13ac2e388f08087) (w 0x10b408a866b031a 0x200c46a85f90b1e 0x1ccc3398699054e 0x1cb430988cd0286))))))) (q (q (q (q (q (q (w 0x215443088650eae 0xe2067c9d910ce 0x21544ec80cf1606 0x10c03b812902ba) (w 0x1de24481448087 0x240c0a681190391 0x8ac112808b0106 0x1362067c0e7045e)) (q (w 0x31c1a8808505b6 0x4a6021809f01ce 0x144c2448a8703a9 0x1cb43758403059a) (w 0x50c21480850da6 0x31c0948a010eae 0x154c04f80cf01ce 0x7ac49541298086))) (q (q (w 0xbc40e8818106fe 0x4a44328867126e 0x4a60218553019e 0x4a40aa83b51921) (w 0x10c2a980e7019e 0xb0402882c8819f 0x33c0a2c3630253 0x2bf20bfc043013e)) (q (w 0x6ec21782d90706 0x31c0cf80950bb6 0x1cb442581430dd6 0x25604f81290eae) (w 0xd044d9842f0551 0x215443381819076 0x1cb404a881110ca 0x31c0bf87570da6)))) (q (q (q (w 0x10c04f80cf0252 0x5fe04f8362812b 0x31c21a812109e9 0x10c04a809f02aa) (w 0x21940c08854831b 0x1d5c369872d031a 0x254029806102fe 0x27c06380cf0252)) (q (w 0x39c08e40958086 0x219a067c0950086 0x212443288550d72 0x5fc0cb820c82ff) (w 0x10c04f80cf02ba 0x5540be40cf812a 0x10e0218095019e 0x1b0204ac2f10409))) (q (q (w 0xb14130868501b6 0x12405440cf8086 0x185401980370286 0xbc02181eb019e) (w 0xbc14b8170805f 0x41c178831a805f 0x28040a1808b0d1e 0x2a601780b90093)) (q (w 0x8bc18a808b0c9d 0xf414c81710212 0xbc2a980430152 0x154c30a828c805f) (w 0x1f4c2ce87d48153 0x216c2ce885c819f 0xc461682cc81b7 0x18bc0638175085e))))) (q (q (q (q (w 0x5f63ab872d1116 0x5b4240858903ad 0x48c4908195100a 0x6ac0e68033024e) (w 0x9ac13e80710106 0x1d406780db02fa 0x19cc33f80d503d6 0x1d5c3968613119a)) (q (w 0x185401780430152 0x36c42f41238086 0x43c2e2820281b7 0x184c38881eb0066) (w 0x2b243e9410f8152 0x48c30a810e82db 0xc6a017c043005e 0x50c347810f82ce))) (q (q (w 0xc72017c02f0247 0x59e03487a50612 0x1f1c3e584f91795 0x3b4193417d8faa) (w 0x191c09e8c2d1ace 0x606445862f018e 0x20643d28b131015 0x206a034c80f00d2)) (q (w 0x1f5a093c819024e 0x31401740cf819e 0x1e1415080c6831b 0x10c45286cb0142) (w 0x49c445862f01d2 0xbc06781eb0172 0x10c30a80b903d6 0x20645dd881a832b)))) (q (q (q (w 0x2a60548042832f 0x163c58184e90021 0x275c2c48c070b96 0x1f4c3ea87d70f96) (w 0x18bc466813d0f9e 0x222c30987330e8a 0xac401883c30286 0x3a402180a90c2a)) (q (w 0x460c68195005e 0x18bc55b8687018d 0x2294050888b0dc2 0x1e1425380e90582) (w 0x2adc03488a5018e 0x18bc01780e90086 0x44160888b0dc2 0x50c3998639031a))) (q (q (w 0x85a008c0430c2a 0x1e7a017c1df03b2 0x2bc0b3418d960a 0x59e33988a50d32) (w 0x314112861502bd 0x65605c80430aa6 0xdc06782a31775 0x18f403a40378072)) (q (w 0xdc0f58103033f 0x185401986730cfe 0x167451441bb80c2 0xcf433b83b700ea) (w 0x2bc21786d508da 0xcc06780db1116 0x18540f580610072 0x4405481bb0393)))))) (q (q (q (q (q (w 0x2df46b241cb8086 0x9f433f872d03ab 0x72c08486730eae 0x4403080390376) (w 0x44a0ddc0a90086 0x52422f834b09a2 0x10c36c80d90cf6 0x3f40a441138026)) (q (w 0x44c0e482b1076e 0x10c00880a90376 0x185401b80328227 0x184021803d03d6) (w 0x44c339867f0022 0xc8c06d41bb8152 0x5b430a803305aa 0x1c4400880390086))) (q (q (w 0x6ec05481130c26 0x42413e81d482db 0xe40dd816d03d6 0x19cc33f801100c2) (w 0x5b605487570e5a 0x3240a4815b00d9 0xf2442041bb81b2 0xcc44180d71252)) (q (w 0x34b40188d39035a 0x8740578311157e 0x3a430a81bb17b6 0x1b8433f88cd02da) (w 0x10c44586730c26 0x4403080390026 0x692008c0a90226 0x1f4a089c7d300da)))) (q (q (q (w 0xc8c43b416d853a 0x69606d82d515a6 0x39c028867106a1 0x10c07381950092) (w 0x27c0a240498022 0xcc0cf818e80a3 0x10c30a80110252 0x3e41638adc81cf)) (q (w 0x2c1408640f981d2 0x3e407381870306 0x1ccc46680510412 0x18540a186130d1e) (w 0x31c02180490252 0x10a024c011013e 0x25a028c01102a2 0x222c36a80510466))) (q (q (w 0x53405080830456 0x4404f80c7076a 0x4407d804902aa 0x612024c11d0023) (w 0x91432781bf010a 0x7ac02480cf00f6 0x10c10281170212 0x2ba2028c0110152)) (q (w 0x6fc1db82b90586 0x4c08d81ab02ea 0x25e08b8108810b 0x814043811f010a) (w 0x50c38d811300f6 0x4405480510092 0xafa024c0430c2a 0x45c1198a2d04da))))) (q (q (q (q (w 0x2a450080d50022 0x14600880970092 0x1ee00880d501e1 0x2b42658319078d) (w 0xe40d2842f025a 0x1e8444586e10daa 0x36c16a86130e22 0xa5c3ab872d1096)) (q (w 0x1ec0b6810703d6 0x45c054804900a2 0x185400880970022 0x1c45240498086) (w 0x1e445862f027a 0x1872028c0c50091 0x36c07e80c90612 0x2a402481eb00a2))) (q (q (w 0x24da028c0430c2a 0x122028c05101fe 0x44c0ad80c901fa 0x2a40a1871b00a2) (w 0x922024c011022e 0x222c317813d0062 0x10c30a804880a3 0x54c12381848087)) (q (w 0x4240218011017e 0x10c07d8011022e 0x9ac5dd80528023 0x8ac052810705e2) (w 0x10bc05783108087 0x31c4df870b130a 0x19da024c88b0daa 0x1b41db8049067a)))) (q (q (q (w 0x36f4021826b1222 0x10e11585550022 0x10dc03f82751915 0x1ee00885010c9e) (w 0x1be15e815b00dd 0x1d41e1871900f6 0xbec20e407b82aa 0xedc19e83d914b6)) (q (w 0x6ac0e0827f0b0a 0x155406a801103ee 0x41c178806f00ea 0x8ac03d80750786) (w 0x36f4063804304d6 0x10e11585550022 0x4420e824b1a71 0x8ac01c80130aaa))) (q (q (w 0x41c339867f05e2 0x9ac030861700ea 0x1362021c1090086 0x604463406f8d82) (w 0x2de401883b700de 0x2e42aa8dbd04fe 0x6ac0e086170116 0x4402180d500e2)) (q (w 0x31c2538d5280df 0x1a440f8b7d0f0a 0x185c0458a0102fa 0x222c33986e10cfe) (w 0x10c0f5827d00de 0x37457440698172 0x7940f383b700df 0x6ac0e083c104fe)))))))) (q (q (q (q (q (q (q (w 0x4403e80710106 0x55405c855501aa 0x28045be817c80f7 0x1ec339867f0116) (w 0x9f4034803900c2 0x1a602180b903d6 0x203c3b48267178d 0x1a64034810e80f7)) (q (w 0x47c0a440858ce6 0xa6406f81ab076e 0x29603480850206 0x15408f82d700d9) (w 0x40c14c80df0356 0x2960428069014a 0x93c03e808300dd 0x2941948333005e))) (q (q (w 0x10c008808502aa 0x1974130402f80d2 0x10e3338377058a 0x261440884f70dd9) (w 0x91c33b40698f4a 0x1be05c835314be 0x27b461289df13c9 0x18544cd407d815e)) (q (w 0x296159880a810b 0x15541b280710355 0x9ac06a8011005e 0xc8c1fd40718172) (w 0xd940fb81aa8153 0x155403886150a92 0xbc00880b901aa 0x36e0778c3680e3)))) (q (q (q (w 0x15246628069018e 0xcec30a857908fe 0xbc40d582cb0816 0xa64018808b0106) (w 0xb74092822b044a 0x3760388011005e 0x1f6063807d00d1 0x1f2c3cf84ed1415)) (q (w 0x3c6038810881cf 0x137c30a80db00d1 0x10c26c811f018e 0xbc404581ab0062) (w 0xf4081829901be 0x212021c55505ba 0xa6417881ab023e 0x10e02182dd0206))) (q (q (w 0x1f6c06380771021 0x10c07840699026 0x3740388011005e 0x77401e80a88087) (w 0x1524488806d01c2 0x55401c861500a6 0xbc03880dd0086 0xf62768adc805f)) (q (w 0xc240cb40438f96 0x10e06480430976 0x36f406380fd018a 0x3a405c85550022) (w 0x3140174053805e 0x224227847880db 0x2f6a038c02f0102 0x1b403880c7156e))))) (q (q (q (q (w 0x14c445862f0dc2 0x14e05c802f01d2 0x3f4064803d08ad 0xf601c80e9018a) (w 0x1c2a029c02f00a6 0x190c61386dd16a2 0x203a038c6cb0c82 0x31c4f6807100d2)) (q (w 0x1a451c8c3680d3 0x31c07e861513da 0xbc074801100de 0x1b402980b90aaa) (w 0x11e42df806280d3 0x20407e808913da 0x2e401780e90c2a 0x18e034806d00a6))) (q (q (w 0x1f32037c4bb0149 0x18540378b3b183e 0x1b40348063018e 0x14c05c802f01d2) (w 0x18c30a827080c7 0x42029c02f00a6 0xecc18a406388ca 0x92410b83b70446)) (q (w 0x99448b827a80d3 0x3bc03d406f84c6 0x2bcc0378031076e 0x39c06180690382) (w 0x32403180c70c2e 0x3f411082f102be 0xbc0748011018a 0x204485406980a6)))) (q (q (q (w 0x3a40288af300df 0x3f403481b301ce 0x1b4178802f00a6 0x1a6018818080a3) (w 0x1a4131825102cd 0x39c02880c70c2e 0x3f403680e905e2 0x10a028c221005e)) (q (w 0x446de80c701fa 0x1442aa802f01d2 0xad4064404380da 0xc44fd825101fa) (w 0x14c01780e9027a 0x1e7a034c88b0c5e 0x1f2c3e382b701fa 0x10c034c0690faa))) (q (q (w 0xbc074805100da 0x185403e80e68087 0x3f4110805185e2 0xbc062806300e3) (w 0x17402a40638086 0x1bc5798249042e 0x18c03680710366 0x15601780530086)) (q (w 0x10c062805102e1 0x44029846501fa 0x1b40344043805e 0xbc07480550086) (w 0x10c01e802e8087 0x2e408b828e805f 0x44017818b0aaa 0xa1451a81ce807b)))))) (q (q (q (q (q (w 0x1554598857d0356 0xf40e280b901aa 0x11ca021c011005e 0x9a405b83cd03e6) (w 0xf40e28043042e 0x3ec017c011005e 0x10e02581fc807b 0x27c09a80d50245)) (q (w 0x6c408f80988097 0x12c0aa814d0242 0x4d406a803d0086 0x46017809f0022) (w 0x1ce469c402f91b6 0x23a443f403d8fae 0x10e12d823b047a 0x18402186891089))) (q (q (w 0x3134309802f12be 0x8f2017c0110aa6 0xc1c18180150c3e 0x1c6c49b802504b6) (w 0xefc309895f0286 0x2a021c1a911b6 0x28443e98d2f025e 0x96c11d823d11d2)) (q (w 0x18401c861312be 0x221c51d80131096 0x18401e804b8022 0x1d5c4a380430072) (w 0x23c0d581cd005e 0xefa017c1eb0022 0x33c46d804392fa 0xcc01b812680a3)))) (q (q (q (w 0x440288757128e 0xdc0258230806f 0x33c0288039015e 0x7ac008802f024e) (w 0x191c00e813c805f 0xde0178122803b 0x57c116802d0209 0x154c0ad80c90b76)) (q (w 0x13ac1d8402d82aa 0x164603825710b6 0x544438989193a 0x171445e888f04b6) (w 0x5a40a1871b0022 0x35c169884080a3 0xcc2e28a9b00a2 0x9400a8cb3005a))) (q (q (w 0xe4030803d04b6 0x1ccc4af8947006e 0x50c30987570e36 0x1f1a00ac011005e) (w 0xc1c0f1402d87be 0xa6c32c8b351126 0x74020803b02d6 0x21cc3eb87ed0b46)) (q (w 0x422017c61312be 0x72019c27d03d6 0x257c445862f05fa 0x66c187401d8c26) (w 0xcf42b985750ab6 0x184c46680a1004e 0x741578031036e 0x1d5c4a381b70b46))))) (q (q (q (q (w 0xa7c15740278022 0x1f7c2918921117e 0x11c3ab8947107a 0x34e406340378076) (w 0x1d5c4a38037004e 0x442d1801d036e 0x180c1b3801a804f 0xc6c0e68051900a)) (q (w 0x9c3f4886b1a66 0x176c0a1868f0e66 0x9e2a9801504e6 0x1a3c39980510635) (w 0x251c09582aa80a3 0x6dc49b875705e2 0x9e00880270fa6 0x2e5c12080210215))) (q (q (w 0x195c33481150bf2 0x4f453f8253117e 0x19cc40987db0b46 0x50c399888b0c5e) (w 0x1d5c396861312be 0x50c3478803061e 0x1f6c40988170f82 0x9e008802700a7)) (q (w 0x5bc5ff855b0339 0x7d40f7854f1b32 0xbf426b801d0156 0x184c466895f0c8e) (w 0x1d5c4a381b70a46 0x1ccc4b2830e80ab 0xaac0cc80550286 0x1660db8757128e)))) (q (q (q (w 0x176490825500a1 0x176c02c87e910d6 0x1382031c0110286 0xdac00485c9003e) (w 0xaba004c4d7028e 0x24066801f801e 0x6dc5ff8a510a46 0x1f3c3e987d513ae)) (q (w 0x184c46680630f7a 0x260088757128e 0x133c30683ab14c5 0x233a031c003052a) (w 0x26c03181b9001e 0x222c3178647027a 0x1d5c39685f90e8a 0x1ccc30988cd0b1e))) (q (q (w 0xa4426740638286 0xc0bc8811052a 0x18c020803b0c2a 0x30e440c85f90b1e) (w 0x204c40b87c1059a 0x233439680090fb6 0x50c30987570e66 0x9e00a8011004e)) (q (w 0xf9c4618417034d 0xc4008879707c6 0x1b66fd82fe80d3 0x18405781b7055d) (w 0x443ab89470072 0x9c00a806f80da 0x5600a802702c6 0xba013c1eb0531))))))) (q (q (q (q (q (q (w 0x21e4445862f036e 0x4400a829312fa 0x1c647687d6805f 0xbc03bc97d1035) (w 0xefc01b402f8022 0x1560db897d00aa 0x15403dc8ed10f1 0x250202ac1430d1e)) (q (w 0x163412d823b0416 0x1f5c3ea81b71b32 0xa4c02a87cf0fa6 0x1dc30988cd12be) (w 0xbe00a8011005e 0x8f202ac1b71259 0x14203ec61312be 0x4449082550286))) (q (q (w 0x21ac3f4802f0bb6 0xcf403480368103 0x9541298a6d0aea 0x10401d80351242) (w 0xbc00a8293003a 0x222c4a181b70b46 0x440408613119a 0x9e013805480d3)) (q (w 0x63415580870255 0x1a3c0db801500d2 0x2043ab89470286 0x196c0f140698022) (w 0x4403480528103 0x14c004802e80a7 0xdfc63c82988013 0x3324578841707c2)))) (q (q (q (w 0x1f0430987110062 0x18c16640699032 0x1f6c3ab872d00d2 0x30e43e088171026) (w 0xbc02980091032 0x1bc004c0150022 0xbc30a80e4805f 0x322017c0090072)) (q (w 0x243e9815b03ee 0x9c0304053802a 0x14c00880150012 0x18469c8038802b) (w 0x5457d8757128e 0x240308053036e 0x2b12004c011005e 0x19044c484e502ca))) (q (q (w 0xc7a00ac63f0dd6 0x1a3c301805103a6 0x4f4321863f1142 0x3a443587e90bb6) (w 0x44418940278012 0x3f43db8d630536 0x1de420b8cb510b6 0xa4c0138031006a)) (q (w 0x21ac3f485db0b46 0x3a400889271082 0x18fc02840278012 0x21ac3f485db027a) (w 0xbfa029c1cd01d2 0x1b6c42d837f13c6 0x105c0288cb507c2 0x14c01880350ef2))))) (q (q (q (q (w 0x21040138d33039a 0x9cc2ed87e910d6 0x3a400889270aa6 0x1dd418740278012) (w 0xc3a01ac0350eca 0xc3a029c83d0fbe 0xcf4528819b0ab2 0xc401a841707c6)) (q (w 0x184c46685a3003a 0x9c00e80530022 0x240748011124e 0x274264401d8b46) (w 0x2314013c37f0f96 0x154c00480e90b82 0x32d401383e0806b 0x9640188763082e))) (q (q (w 0xd40f5805509ae 0x1f4c00480e90022 0xe5c06c818c804f 0x135c0f587ff0b82) (w 0x50c34785530012 0x1f4c44586e1004e 0x2cd201ac01d0022 0xfc022892102de)) (q (w 0x148c01387c7006a 0x222c3ab86e1128e 0x1ef43e787d3036e 0x2ec200ec011003a) (w 0xf84407837f13c6 0x105c09e8031196a 0x202c3b4862f0dc2 0x1f0449389cf1116)))) (q (q (q (w 0x240748011003a 0x9e4be8878803b 0xa6c183825b0101 0x168c0128937077e) (w 0x18bc09e861312be 0x440db80e91116 0x96c027825e806b 0x20f43ef85231a7a)) (q (w 0x9c0db803519ca 0x3a44938007027a 0x1a3c445862f0012 0x251c309895f0286) (w 0x1c4008801d0eae 0x4400e81430d1e 0x1e008801d00ee 0x1854062807910c9))) (q (q (w 0x440a1868f00f6 0x1b2c063805901d2 0x44074888b0c5e 0x2ffc066401d8012) (w 0x1d5c3968c6309ae 0x12b2013c613119a 0x18d4015839b1832 0x9a015c3e70826)) (q (w 0x1d5c3e78947003e 0xf8a00fc1b7119e 0x9e1f283ad0056 0xf2c2d982351241) (w 0x7c01880270f8e 0xcf430989d70e22 0x1f4c0db87d5119e 0xf2c1f3802c803f)))))) (q (q (q (q (q (w 0x2c2c54d894106fe 0xcf400f87d704b6 0x1f544eb81b7119e 0x1c6c004801d0fa6) (w 0x1c30987110286 0x1f6c18740078022 0x1c3e0813d1026 0x24074867311c6)) (q (w 0x1b2c46f40078022 0x7633988e3114a 0x7e01b82371241 0x42013c237055d) (w 0xb640d802b92fa 0x19cc490867f004d 0xd613c8010804f 0x1bec59a855118c5))) (q (q (w 0x96c439885f043e 0x2ac0128921027a 0x191c33288e30e5a 0x159c01a86730eae) (w 0x14201ac0110b46 0x96c12a802510e6 0x19cc0a189210cca 0x6a401a8006806f)) (q (w 0x259402840358022 0x248417e82550e66 0x4433981430cca 0x2c201fc5db0ace) (w 0xe4c35084db18fe 0x1a022c0eb065e 0x17201ac035007e 0x13e0a187cf0f7a)))) (q (q (q (w 0x13a028c1a90021 0x14e028804f8bb6 0x1c0088567006d 0x1560668240806f) (w 0x1c01b801f007d 0x13c028801f8022 0x7c00880070ace 0x9e0138010803f)) (q (w 0xfe00f80430021 0x11641a48e050c45 0x1cb40ac804906c2 0x9a021c0c70eae) (w 0x1c00f801d026e 0x219a013c0350062 0x8dc3fd403581ea 0x2e9c25a81f9055e))) (q (q (w 0x3a42a1837f006a 0x221c00e867f0e1a 0x10401d80310ce6 0x90c06380af0c8e) (w 0x7630a80110aaa 0x31c05783c30085 0x7430a80410076 0x2bc01f85670c8e)) (q (w 0x9c2aa8243018e 0x14c0088007003e 0x7600385670022 0x1a64490880310d9) (w 0x204c3ed805f0ce6 0x2ec4405888b1286 0x7e00e8011005a 0x1ccc30a89850c09))))) (q (q (q (q (w 0x7c33380370286 0x1e003801d089e 0x6aa00ec0fd0409 0x4240e381c3011e) (w 0x4200fc2bb057e 0x2352013c61700b6 0x6f402a402d80c6 0xd612a88bf0ca6)) (q (w 0x9f42fd84290aad 0x33a445f4037803e 0x7c13e81ed1006 0x1cb405080e905fa) (w 0x249c49086990cca 0x159c3398757121a 0x7ea01dc5a3008e 0x2cd445f816f0ca6))) (q (q (w 0x4201fc2fd04aa 0x308c301403b8076 0x1ccc44589430a2a 0x19cc34c88030286) (w 0x9042d585f88083 0x3c00681150fea 0x3e45f80350cd2 0x200c020886110ce)) (q (w 0x1af42b385db054e 0x1d5c39686991116 0x19cc33282fd121a 0x4401d8921008e) (w 0x90201dc007004e 0x400680418216 0x94c45f803f0cae 0x13e1818a0a8087)))) (q (q (q (w 0x14627284f701ed 0xee01386150075 0x1cb444586bd001d 0x19cc33282fd0eae) (w 0x1244049400f808e 0x22843028067092e 0x190432180651312 0x14c187813e80a7)) (q (w 0x36b202ac25304aa 0x228401b8605017a 0xc7c34786930ea6 0x13c404a831c80b3) (w 0x16e02c88370912 0x16c41c80951291 0x1f7c2d1805501d2 0x442ed8567107a))) (q (q (w 0x20e4062805a80bb 0x15402e813b002a 0x20f42b385db0022 0x9c2d1803b0fbe) (w 0x1146d64015800e 0xdc3a987330c0a 0xef46dd86ec806f 0xa0c55d808f03fe)) (q (w 0x29c244878d03d2 0xb0c3c640458142 0x7fc05181f10356 0x3b459a80c9043e) (w 0x1ac6888839009e 0x114063801f006e 0x2843ef883d01d2 0x7e00882590eda))))))))) (q (q (q (q (q (q (q (w 0x14c00f830f0279 0x176c008825304aa 0x168c3ef883d0ace 0xde0628058803f) (w 0xdc41b84891195 0x324178801c806f 0xdc41c8bc71292 0x9c01d8015003e)) (q (w 0xc3c3234015800e 0x9042d388f0803b 0x400685f900a2 0x1cb409b8035022a) (w 0x19a459a863b0eae 0xa6c09e4001917e 0x248400e8b350002 0x199447188030003))) (q (q (w 0x5442186730d32 0x20f42b382a70022 0x36003803b0fbe 0xec00686151075) (w 0x200c021400d804e 0xbf434c886b14fe 0x80400840158cca 0x8e1a08022803f)) (q (w 0xcac22084c111e1 0x19a408a85fb0862 0x95459a88bf0d8e 0x199417e8a7f04a6) (w 0x259401ac6991006 0x222c35e82a70046 0x1d5c39681430e66 0x19cc332804705fa)))) (q (q (q (w 0x102011c90d124e 0x94c45f82270cae 0xde33282fd14fe 0x7b42b783450005) (w 0x20cc01b855b0ab2 0xbf400a88030046 0xa9c023890d124e 0x1a64445862f0bb6)) (q (w 0x1cb438186730cca 0x562d180110eae 0x17e422d856b0c01 0xd412081150bf6) (w 0x22fc07980210cd2 0x18bc09e8a7f006e 0x50c39986651116 0x1a6440187570e5a))) (q (q (w 0xc3c010c01d0ce6 0x54420883d0fbe 0x442ed82a70b46 0x21dc0078a7e802b) (w 0x3e486867310d6 0xbf4010854f0059 0xa010c6730cca 0x7b4666809b0372)) (q (w 0x842ad855910de 0x249c17e8803001e 0x19cc3328699008e 0xe3ab872d0e06) (w 0x1f7c007c30f0041 0x540018841107a 0x1c1538011001a 0x3432001c0270bb6))))) (q (q (q (q (w 0x94c12a862700be 0x200c49087cf0f7a 0x222c33989430d32 0xc00887c7004e) (w 0x157445e88728007 0x45c108400d8ab6 0x314010c011002b 0x6640cd85f88047)) (q (w 0xafc062826c805b 0xa2408b808f0576 0xfc4904035902a 0x74056830f027a) (w 0x200c332888b0c5e 0xb400ec6730d32 0x86406380351096 0x222c3ab862f0e5a))) (q (q (w 0xd62b382a70022 0x313c2c380d30ccd 0x21440008848806f 0x1994445862f003a) (w 0x212c33986991006 0x18543ab872d005a 0xa9c00882190046 0x9c00380350ace)) (q (w 0x205416840018006 0x219200ec1170022 0xa9c0ae802d001e 0x18543ab872d1096) (w 0x7c445862f003a 0x1c00185db0002 0x7a007c0270022 0x5fa00ec0070002)))) (q (q (q (w 0x74011861502ba 0x1c0138001001e 0x61413682ba8003 0xa2404780c51b12) (w 0x2cec3b3400f822e 0x1f3433386b10902 0x382400787ca803b 0x18543e6801d0f92)) (q (w 0xc0038001004e 0xac03987d6801f 0x1c000800f003b 0x155401b8002801f) (w 0x5dc686401f801e 0x7c3e480230f96 0xc1e18567004e 0x400780070f9e))) (q (q (w 0x60038001003a 0x1d52001c00b1071 0x16dc18240078546 0xc4419e808b0212) (w 0x193c28084290426 0x2bc06480d90c2e 0x56c008803900c2 0x96c003400b8002)) (q (w 0x19fc01c801110be 0x137c17040078ce6 0xd0c1e384c5079e 0x3a4003842f0622) (w 0x18bc0aa8047067e 0x9444586e10d7a 0x120400886730cca 0xe40578757184e)))))) (q (q (q (q (q (w 0x6bc10d83b0801f 0x172c30184850502 0x211441c881f1a72 0x3430b800f166e) (w 0x1c6c3998c27004a 0x50c3ab86650cfe 0x184057800b0ce6 0x442b380010072)) (q (w 0x76008824d0017 0x20e46c385cb0761 0x6bc0078b37108a 0x3400e86171a72) (w 0x199433f871b004a 0x4400586730286 0x159c000803900c2 0x6bc00d843a8017))) (q (q (w 0x180c69c8485091a 0x176c2b38861184e 0x2bc446815b02d2 0x774023803900c2) (w 0x19fc39987450c2a 0x12d433981430eae 0x36008800b0002 0x2e8c3f383a70989)) (q (w 0x1214007c343124a 0x1cb407983111096 0x10bc15286bd0dc2 0xfec4458757157e) (w 0x774023888d001a 0x2bc00980110016 0x2e000803900c2 0x34e2006c0d90191)))) (q (q (q (w 0x2afc33f804715ce 0xe403080af0ce6 0x2407480110002 0x1534213400b8016) (w 0x6e29f841f0bee 0xf9c00d8047079d 0x11a419e848110c6 0x193c21481550622)) (q (w 0x1af4280821306fe 0x1d5c396888b0daa 0x16dc04b401b8072 0xf9c2a585d10aaa) (w 0x5543fa83cf067a 0xcc328401d86fe 0x4c400e8b3700fa 0x84c44586bd0036))) (q (q (w 0x32432785010852 0x40ad800d0c2e 0x2006c0110016 0x2ee4540401b85ae) (w 0x504009810904fa 0x1f411f81eb035a 0x19cc332885f04b6 0x131200ec7570e5a)) (q (w 0xd0c00783c70886 0x1b8435e82a50622 0x132a007c42f1116 0x3c09680ad078e) (w 0x742178385003f 0x9444586e10ace 0x1cb442586730cca 0x6c00980390eae))))) (q (q (q (q (w 0x760008011001a 0x9f42a681e50571 0x10bc5a185f7035a 0x7459b8839047e) (w 0x1cb433986650026 0x4400680390eae 0xa00ec0010016 0x740238131025e)) (q (w 0x343ab872d1096 0x401c80130022 0x91410240038ace 0x152451880d903d2) (w 0xa0c0d5400d8c2a 0x3c1a380a103fe 0x152451881e90646 0x77421783850ace))) (q (q (w 0x212c44586e107f6 0x3401c87570e5a 0xbf430a8013091e 0x77402386730cca) (w 0x2c00080110006 0x10141bf80188007 0x152419b80d9008e 0x193a006c0390c52)) (q (w 0x4006801b04ee 0x2e00880030016 0x18a419b831906d9 0xe43ab872d1096) (w 0x2e0c64f400d8026 0x216c42f849f1a6e 0x3e2a980390026 0x10bc1c28319003d)))) (q (q (q (w 0x1b8435e8047001e 0x1c0c0a1871b1116 0x4c3ab872d1096 0xe43398665004a) (w 0x4400080030016 0x21146368840801f 0xc0a18733001e 0xbf417d800c801f)) (q (w 0x19cc49c866507ce 0xd04023800b07f6 0xc007806d03ba 0xe00080390022) (w 0x144410384371831 0xe540ab400b8a92 0x6c32785010426 0x3630b80030022))) (q (q (w 0x4ca007c1010001 0x1b8455f84cb0062 0x2cc06440199116 0x4006803908ae) (w 0x1e0a080068037 0x16dc03e8d4907b9 0x17f413e810903d6 0x15543ab872d0a9a)) (q (w 0x64074812f060a 0x1c2178311067a 0xe403080af0022 0x6c0008003001a) (w 0x1f640a540078c2e 0x5841028791023e 0x11245c0401d8282 0x120420a83ef15d2))))))) (q (q (q (q (q (q (w 0x119c17d87010142 0x55419e834f0622 0x10bc44586d50006 0x242200fc0010072) (w 0x153468085fd04fa 0x16140e181aa8047 0x21c2b2801f0046 0x1d5c3968205023e)) (q (w 0x6c003801d085e 0x401c800d0c2e 0x62003c01b01fa 0x35c200ec311067a) (w 0x50c399862918da 0x34e200fc001000e 0x2bc0748abf0472 0x184004803d0096))) (q (q (w 0x4400386730cfe 0x1e000800d0072 0x782004c25b00f9 0x1d407e820505e2) (w 0x50c3a287330d32 0x7c00d80070ce6 0x16641a7857a800f 0x3c1c785550016)) (q (w 0x1c001848f059e 0x76a006c0010a92 0x6469c80f3036a 0x1cb419e83611c0a) (w 0x1d5c02482a50cfe 0x10bc1e180130ce6 0x4401c8061015e 0x341fd80030ace)))) (q (q (q (w 0x6aa007c001000e 0x28c42a481ff15ea 0x119c05684608033 0x6e44586d50622) (w 0x2cfc12280290009 0x13a4275801b067a 0x66c2ac8387138e 0x222c4438b030dc2)) (q (w 0x10bc518854902aa 0x7a400c83470072 0x105c00683fb001e 0x28c40038003091e) (w 0x10bc00e40058002 0x2bc07480d907f6 0xc01c8061005e 0x1c00080050a92))) (q (q (w 0x2d40488582801b 0x2bfc010800b0f52 0x28c407e84170026 0x15240028007091e) (w 0xe0008003001a 0x244698808d01c5 0x81408b8087016a 0xc940ae80fd03fe)) (q (w 0x340ae800307f6 0x4c2a48a31000a 0x4003848f0072 0x2001c0070c2a) (w 0x1600187cd08de 0x64419683a711e1 0x12142ca821b0c4e 0x180c1818307091a))))) (q (q (q (q (w 0x1ef412d8661100a 0x1c6c33986990f9e 0xc3eb81430e66 0x185400080390022) (w 0xc403e4001800a 0xe081826f03d6 0x32a002c89305e2 0x53409085e702f6)) (q (w 0x9c003c00102aa 0x68a005c00101f6 0x1a006c20f00ae 0x2c146ea400781f6) (w 0x26ec00b89ed0ece 0x19cc34c888b1286 0x1ec2009c0d1001f 0x19cc34c8013160a))) (q (q (w 0x143c2258c588027 0x3e00782611842 0x3040078157152d 0x15c00b80130aa6) (w 0x256c49b400f801a 0x54c02b8017001e 0x32f4402400f8182 0x4008800d001e)) (q (w 0x2fc000400d8016 0x6840e38be2801f 0x143c18a832f095e 0x5344f781190326) (w 0x13421c843700fe 0x36241ca8b3903a2 0x73a009c79712ae 0x15345cc4017852e)))) (q (q (q (w 0x441a98305163a 0x43ab872d0182 0x9f435182aa8033 0xbc4001810704b2) (w 0x19cc33f86990636 0x204416c880e8037 0x13400c801b1026 0x176c00880c102a6)) (q (w 0x2c00680130b46 0xb643b840198002 0x54c12c804d0ee6 0x1cb44258017000a) (w 0x4400980190eae 0x3400585db0002 0x13459440138b46 0x30414540198002))) (q (q (w 0x76008800102ae 0x1dcc3af8d590935 0x6400e80bb139e 0x3400980110002) (w 0x1a8c1c88138803b 0x19cc33f82590ed2 0xc418d82f10006 0x1a6400c801d02a6)) (q (w 0x400882430ce6 0xe0098555001a 0x4c00880830421 0x7618280108033) (w 0xf6c00e801b0641 0x1554008815702e6 0x640a9804d0026 0x320200dc001001a)))))) (q (q (q (w 0x844002827d04b2 0x54c02687570e5a 0xc06380190036 0x4c00680010022) (w 0x1f40ae8c868007 0x23c0d582871662 0x134599810903d6 0x54c10281170062)) (q (w 0x2c0008011001e 0x340018011002a 0x4003800101f6 0x62400b814c8007) (w 0x54a003c0010006 0x440038057002e 0x62462840078002 0x1430a8a8e8017))) (q (w 0x4001800b0022 0x2403a4005800e 0x4408481eb0c2a 0x53c00180830062) (w 0x40028155029a 0x101f6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h28 h31 h32 h55 h57 h59 h60 h61 h62 h73 h95 h96 h97 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2518805 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4028,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1053,Z2033,(R (R u60 (R (R Z3092 u58 58) u59 59) 60) u64 64)⟩,⟨(R u73 (R u65 Z443 65) 73),(R u57 Z1239 57),Z2223,Z3589⟩,⟨(R u73 Z651 73),(R u32 Z1512 32),Z2359,Z3786⟩,⟨Z805,Z1854,(R Z2644 u123 123),Z3919⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4055,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),Z2056,Z3323⟩,⟨Z512,(R u82 Z1331 82),Z2250,Z3635⟩,⟨Z719,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u63 Z2401 63),Z3829⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R Z2699 u124 124),Z3941⟩⟩,⟨⟨⟨Z317,Z4108,Z317,Z317⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2122 34),Z3462⟩,⟨(R u73 Z551 73),Z1423,Z2287,Z3691⟩,⟨(R Z750 u31 31),Z1763,(R u128 Z2477 128),Z3866⟩,⟨Z950,Z1955,(R (R Z2752 u119 119) u125 125),Z3964⟩⟩,⟨⟨⟨Z383,Z4133,Z383,Z383⟩,(R u32 Z1197 32),Z2181,Z3539⟩,⟨Z614,Z1481,Z2330,Z3739⟩,⟨(R u32 Z783 32),(R u34 Z1801 34),(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),Z2878,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1072 u69 69) u81 81),Z2040,(R u62 Z3197 62)⟩,⟨(R u73 (R u65 Z450 65) 73),Z1262,(R u60 Z2229 60),Z3595⟩,⟨Z660,(R u62 (R u32 Z1516 32) 62),Z2370,Z3800⟩,⟨Z812,Z1874,(R u60 Z2652 60),Z3924⟩⟩,⟨⟨⟨Z288,Z4059,Z288,Z288⟩,(R u82 Z1119 82),Z2064,Z3331⟩,⟨Z522,Z1355,Z2258,Z3642⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),Z2436,Z3833⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),Z2710,Z3947⟩⟩,⟨⟨⟨Z323,Z4115,Z323,Z323⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3488⟩,⟨Z578,(R (R Z1445 u96 96) u124 124),(R Z2300 u61 61),Z3703⟩,⟨Z761,Z1769,(R u128 Z2481 128),Z3875⟩,⟨(R (R Z966 u67 67) u81 81),Z1965,(R u62 Z2762 62),Z3970⟩⟩,⟨⟨⟨Z398,Z4137,Z398,Z398⟩,Z1205,(R Z2193 u59 59),Z3553⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R u62 Z2335 62),Z3756⟩,⟨(R u32 Z787 32),(R u98 Z1826 98),Z2597,Z3901⟩,⟨Z1021,Z2013,(R (R Z2884 u55 55) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),Z2044,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u73 Z486 73),(R (R Z1283 u81 81) u121 121),(R u60 Z2235 60),Z3615⟩,⟨Z695,(R (R Z1549 u96 96) u126 126),(R u63 Z2385 63),Z3806⟩,⟨Z821,Z1881,(R u60 Z2656 60),Z3930⟩⟩,⟨⟨⟨Z300,Z4083,Z300,Z300⟩,Z1129,(R Z2086 u9 9),Z3339⟩,⟨Z532,(R (R Z1367 u31 31) u59 59),(R Z2273 u124 124),Z3661⟩,⟨Z729,(R u98 Z1736 98),(R Z2456 u64 64),Z3854⟩,⟨Z924,(R u98 Z1937 98),(R (R Z2724 u55 55) u61 61),Z3952⟩⟩,⟨⟨⟨Z346,Z4119,Z346,Z346⟩,Z1182,(R u98 Z2161 98),Z3496⟩,⟨Z599,Z1453,Z2311,Z3718⟩,⟨(R (R Z775 u95 95) u111 111),Z1780,Z2511,Z3880⟩,⟨(R u18 Z982 18),(R Z1983 u55 55),Z2782,Z3974⟩⟩,⟨⟨⟨Z402,Z4144,Z402,Z402⟩,Z1215,Z2205,Z3564⟩,⟨Z632,Z1500,Z2342,Z3762⟩,⟨(R u32 Z791 32),(R u98 Z1836 98),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨Z1037,Z2019,(R u128 Z2903 128),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4045,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u18 Z1094 18),Z2051,Z3317⟩,⟨(R u73 Z492 73),(R (R Z1311 u28 28) u58 58),Z2241,Z3619⟩,⟨Z713,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u63 Z2394 63),Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1901 u69 69) u97 97),Z2679,Z3934⟩⟩,⟨⟨⟨Z310,Z4104,Z310,Z310⟩,Z1141,(R u73 Z2103 73),Z3445⟩,⟨Z544,(R (R Z1389 u95 95) u123 123),Z2278,Z3680⟩,⟨(R Z745 u31 31),(R u98 Z1742 98),Z2472,Z3861⟩,⟨Z936,(R u98 Z1944 98),(R (R Z2747 u119 119) u125 125),Z3956⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4126,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u32 Z1190 32),Z2172,Z3521⟩,⟨Z610,(R (R Z1470 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3732⟩,⟨Z779,(R (R Z1796 u67 67) u97 97),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨(R u82 Z999 82),Z1991,(R Z2805 u126 126),Z3981⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4154,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R Z1230 u96 96),(R (R Z2219 u111 111) u123 123),Z3575⟩,⟨(R u73 Z645 73),(R u62 (R u32 Z1504 32) 62),(R u62 Z2349 62),Z3769⟩,⟨Z795,(R u98 Z1840 98),Z2636,Z3912⟩,⟨Z1044,Z2027,(R (R (R (R u57 Z2934 57) u58 58) u59 59) u61 61),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4029,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1058,Z2034,(R (R u60 (R (R (R Z3093 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨(R u73 (R u65 Z446 65) 73),(R u57 Z1242 57),Z2224,Z3591⟩,⟨Z654,(R u62 (R u32 Z1513 32) 62),Z2362,Z3787⟩,⟨Z807,Z1866,(R (R Z2645 u119 119) u123 123),Z3920⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4056,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1113 82),Z2057,Z3325⟩,⟨Z517,(R u82 Z1332 82),Z2253,Z3637⟩,⟨Z720,(R u34 (R u1 Z1663 1) 34),(R u63 Z2402 63),Z3830⟩,⟨(R u82 Z909 82),(R u34 Z1910 34),Z2700,Z3943⟩⟩,⟨⟨⟨Z318,Z4109,Z318,Z318⟩,Z1156,(R u34 Z2128 34),Z3463⟩,⟨(R u73 Z554 73),Z1428,Z2294,Z3692⟩,⟨Z751,Z1764,(R u128 Z2478 128),Z3868⟩,⟨Z952,Z1958,Z2753,Z3965⟩⟩,⟨⟨⟨Z385,Z4134,Z385,Z385⟩,(R u32 Z1199 32),Z2183,Z3540⟩,⟨Z615,Z1490,Z2331,Z3745⟩,⟨Z784,(R u34 Z1810 34),(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨(R u82 Z1010 82),(R (R Z2009 u111 111) u119 119),(R (R Z2880 u55 55) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4038,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1074 u69 69) u81 81),Z2041,(R (R u62 (R (R Z3198 u58 58) u61 61) 62) u64 64)⟩,⟨(R u73 (R u65 Z452 65) 73),(R u73 Z1264 73),Z2230,Z3596⟩,⟨(R u73 Z663 73),Z1532,(R Z2376 u126 126),Z3801⟩,⟨Z814,Z1875,Z2653,Z3926⟩⟩,⟨⟨⟨Z289,Z4060,Z289,Z289⟩,(R u82 Z1120 82),(R u57 Z2067 57),Z3333⟩,⟨Z529,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2262,Z3644⟩,⟨Z724,(R u34 Z1723 34),Z2446,Z3835⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1922 34),Z2719,Z3949⟩⟩,⟨⟨⟨Z334,Z4116,Z334,Z334⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3489⟩,⟨(R Z588 u28 28),(R (R Z1446 u96 96) u124 124),(R Z2302 u61 61),Z3704⟩,⟨(R Z772 u111 111),Z1770,(R Z2483 u111 111),Z3876⟩,⟨(R (R Z967 u67 67) u81 81),Z1971,(R u62 Z2767 62),Z3971⟩⟩,⟨⟨⟨Z399,Z4141,Z399,Z399⟩,Z1211,(R Z2195 u59 59),Z3559⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),(R u62 Z2337 62),Z3758⟩,⟨Z788,(R u98 Z1827 98),Z2598,Z3902⟩,⟨Z1023,Z2014,(R u128 Z2899 128),Z4007⟩⟩⟩,⟨⟨⟨⟨Z184,Z4042,Z184,Z184⟩,(R u18 Z1083 18),Z2045,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u73 Z488 73),Z1288,Z2236,Z3616⟩,⟨Z703,(R (R Z1550 u96 96) u126 126),(R u63 Z2388 63),Z3809⟩,⟨(R Z829 u96 96),Z1886,(R u60 Z2664 60),Z3931⟩⟩,⟨⟨⟨Z307,Z4088,Z307,Z307⟩,Z1130,Z2091,Z3341⟩,⟨(R u73 Z539 73),Z1369,(R Z2275 u124 124),Z3665⟩,⟨Z731,(R u98 Z1737 98),(R Z2458 u64 64),Z3858⟩,⟨Z926,(R u98 Z1938 98),(R (R Z2726 u55 55) u61 61),Z3953⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4120,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u32 Z1184 32),Z2166,Z3498⟩,⟨Z604,Z1455,Z2320,Z3719⟩,⟨(R (R Z776 u95 95) u111 111),Z1789,(R (R (R Z2538 u81 81) u97 97) u121 121),Z3881⟩,⟨(R u18 Z983 18),(R Z1984 u55 55),Z2783,Z3975⟩⟩,⟨⟨⟨Z403,Z4145,Z403,Z403⟩,Z1218,Z2211,Z3570⟩,⟨Z633,(R u32 Z1501 32),(R u62 Z2343 62),Z3763⟩,⟨Z792,(R u98 Z1837 98),(R (R Z2619 u55 55) u59 59),Z3909⟩,⟨Z1038,Z2020,Z2904,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4046,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1095 18),Z2052,Z3318⟩,⟨Z497,(R u82 Z1316 82),(R u60 Z2242 60),Z3620⟩,⟨Z715,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u63 Z2396 63),Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1903 u69 69) u97 97),Z2680,Z3935⟩⟩,⟨⟨⟨Z314,Z4105,Z314,Z314⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2111 u97 97) u121 121),Z3447⟩,⟨Z545,(R (R Z1390 u95 95) u123 123),Z2281,Z3684⟩,⟨(R Z747 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z2473 128),Z3862⟩,⟨Z940,(R u98 Z1948 98),(R (R Z2748 u119 119) u125 125),Z3957⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4127,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u32 Z1191 32),Z2174,Z3524⟩,⟨Z611,(R (R Z1471 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3733⟩,⟨(R u32 Z780 32),(R (R Z1798 u67 67) u97 97),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨(R u82 Z1000 82),Z1997,Z2859,Z3983⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),Z4158,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R Z1234 u96 96),(R Z2220 u123 123),Z3577⟩,⟨Z647,(R u62 Z1507 62),Z2351,Z3773⟩,⟨(R u32 Z796 32),(R u98 Z1841 98),(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨Z1046,Z2028,(R (R (R (R u57 Z2935 57) u58 58) u59 59) u61 61),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4030,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1064,Z2037,(R (R u60 (R (R (R Z3094 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨(R u73 (R u65 Z447 65) 73),(R u57 Z1248 57),(R u60 Z2226 60),Z3593⟩,⟨(R u73 Z656 73),(R u32 Z1514 32),Z2364,Z3789⟩,⟨Z808,Z1867,(R (R Z2646 u119 119) u123 123),Z3922⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4057,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1114 82),Z2060,Z3327⟩,⟨Z518,Z1337,Z2254,Z3639⟩,⟨Z721,(R u34 (R u1 Z1666 1) 34),Z2404,Z3831⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),Z2706,Z3944⟩⟩,⟨⟨⟨Z319,Z4110,Z319,Z319⟩,Z1158,(R u98 Z2145 98),Z3465⟩,⟨Z557,(R (R Z1442 u96 96) u124 124),(R Z2297 u61 61),Z3697⟩,⟨Z752,Z1765,Z2479,Z3873⟩,⟨Z961,Z1962,(R u62 Z2755 62),Z3967⟩⟩,⟨⟨⟨Z386,Z4135,Z386,Z386⟩,(R u32 Z1200 32),Z2185,Z3543⟩,⟨Z616,(R Z1494 u95 95),(R u62 Z2332 62),Z3750⟩,⟨(R u32 Z785 32),(R u34 Z1811 34),(R u98 (R u82 Z2587 82) 98),Z3898⟩,⟨(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),(R (R Z2881 u55 55) u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,Z2042,(R (R u62 (R (R Z3199 u58 58) u61 61) 62) u64 64)⟩,⟨(R u73 Z455 73),(R u73 Z1267 73),(R u60 Z2231 60),Z3613⟩,⟨(R Z668 u69 69),Z1534,(R Z2380 u126 126),Z3803⟩,⟨Z816,Z1877,Z2654,Z3928⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4061,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1121 82),(R u57 Z2070 57),Z3335⟩,⟨Z530,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2267,Z3649⟩,⟨Z725,(R u34 (R Z1729 u2 2) 34),Z2448,Z3837⟩,⟨Z917,(R u98 Z1932 98),(R (R Z2721 u55 55) u61 61),Z3950⟩⟩,⟨⟨⟨Z335,Z4117,Z335,Z335⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3491⟩,⟨(R Z590 u28 28),Z1447,Z2307,Z3706⟩,⟨(R (R Z773 u95 95) u111 111),Z1777,Z2488,Z3877⟩,⟨Z970,(R Z1979 u55 55),(R u62 Z2768 62),Z3972⟩⟩,⟨⟨⟨Z400,Z4142,Z400,Z400⟩,Z1212,(R Z2196 u59 59),Z3560⟩,⟨Z622,(R Z1498 u125 125),(R u62 Z2339 62),Z3759⟩,⟨(R u32 Z789 32),(R u98 Z1828 98),Z2610,Z3906⟩,⟨Z1025,Z2016,(R u128 Z2900 128),Z4009⟩⟩⟩,⟨⟨⟨⟨Z185,Z4043,Z185,Z185⟩,(R u18 Z1087 18),Z2046,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u73 Z489 73),(R u18 Z1293 18),(R u60 Z2239 60),Z3617⟩,⟨Z706,(R (R Z1552 u96 96) u126 126),(R u63 Z2390 63),Z3813⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,(R u60 Z2665 60),Z3932⟩⟩,⟨⟨⟨Z308,Z4095,Z308,Z308⟩,Z1132,(R u73 Z2094 73),Z3385⟩,⟨(R u73 Z541 73),Z1370,Z2276,Z3668⟩,⟨Z733,(R u98 Z1739 98),(R Z2459 u64 64),Z3859⟩,⟨Z934,(R u98 Z1942 98),Z2736,Z3954⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4124,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u32 Z1187 32),Z2170,Z3505⟩,⟨Z605,Z1464,(R (R Z2323 u111 111) u125 125),Z3722⟩,⟨Z777,(R (R Z1794 u67 67) u97 97),(R (R (R Z2539 u81 81) u97 97) u121 121),Z3882⟩,⟨(R u82 Z997 82),Z1985,Z2789,Z3976⟩⟩,⟨⟨⟨Z404,Z4146,Z404,Z404⟩,Z1224,(R (R Z2217 u111 111) u123 123),Z3572⟩,⟨Z634,(R u32 Z1502 32),Z2344,Z3764⟩,⟨(R u32 Z793 32),(R u98 Z1838 98),(R (R Z2620 u55 55) u59 59),Z3910⟩,⟨Z1039,Z2021,(R Z2908 u119 119),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4053,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1103 82),Z2053,Z3319⟩,⟨Z498,(R u82 Z1319 82),(R u60 Z2243 60),Z3632⟩,⟨Z717,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 Z2398 63),Z3827⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1904 u69 69) u97 97),(R Z2695 u124 124),Z3936⟩⟩,⟨⟨⟨Z315,Z4106,Z315,Z315⟩,(R (R Z1153 u31 31) u55 55),Z2117,Z3452⟩,⟨Z548,(R (R Z1392 u95 95) u123 123),Z2283,Z3686⟩,⟨(R Z748 u31 31),Z1746,(R u128 Z2475 128),Z3863⟩,⟨Z941,(R u98 Z1949 98),(R Z2749 u119 119),Z3961⟩⟩,⟨⟨⟨Z353,Z4128,Z353,Z353⟩,Z1192,Z2175,Z3525⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨Z781,Z1799,(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z2871,Z3985⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1235,(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨Z648,(R u62 Z1509 62),Z2356,Z3774⟩,⟨(R u32 Z797 32),Z1850,(R (R Z2642 u119 119) u123 123),Z3914⟩,⟨Z1048,Z2029,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1070 u69 69) u81 81),Z2039,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64)⟩,⟨(R u73 (R u65 Z449 65) 73),(R Z1256 u9 9),Z2228,Z3594⟩,⟨(R u73 Z657 73),(R u62 (R u32 Z1515 32) 62),Z2368,Z3794⟩,⟨Z810,Z1872,Z2647,Z3923⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,(R u82 Z1115 82),Z2063,Z3328⟩,⟨Z519,Z1341,Z2256,Z3641⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),Z2435,Z3832⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),Z2707,Z3945⟩⟩,⟨⟨⟨Z320,Z4114,Z320,Z320⟩,Z1167,(R u98 Z2148 98),Z3467⟩,⟨Z572,(R (R Z1443 u96 96) u124 124),(R Z2299 u61 61),Z3699⟩,⟨Z755,Z1768,(R u128 Z2480 128),Z3874⟩,⟨(R (R Z964 u67 67) u81 81),Z1963,(R u62 Z2761 62),Z3969⟩⟩,⟨⟨⟨Z392,Z4136,Z392,Z392⟩,(R u32 Z1202 32),(R Z2191 u59 59),Z3546⟩,⟨Z617,(R (R Z1495 u95 95) u125 125),Z2333,Z3752⟩,⟨Z786,(R u34 Z1813 34),Z2594,Z3900⟩,⟨(R u82 Z1012 82),Z2011,(R (R Z2883 u55 55) u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),Z2043,(R (R u62 (R (R Z3200 u58 58) u61 61) 62) u64 64)⟩,⟨Z471,(R u73 Z1273 73),(R u60 Z2233 60),Z3614⟩,⟨Z671,(R (R Z1548 u96 96) u126 126),(R Z2381 u126 126),Z3805⟩,⟨Z818,Z1880,(R u60 Z2655 60),Z3929⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4081,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1126,(R u57 Z2076 57),Z3337⟩,⟨Z531,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2270 u124 124),Z3651⟩,⟨Z726,(R u98 Z1735 98),Z2450,Z3841⟩,⟨Z922,(R u98 Z1936 98),(R (R Z2722 u55 55) u61 61),Z3951⟩⟩,⟨⟨⟨Z336,Z4118,Z336,Z336⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3495⟩,⟨Z594,Z1452,Z2309,Z3716⟩,⟨(R (R Z774 u95 95) u111 111),Z1778,(R u57 Z2499 57),Z3879⟩,⟨(R u18 Z971 18),(R Z1982 u55 55),Z2776,Z3973⟩⟩,⟨⟨⟨Z401,Z4143,Z401,Z401⟩,Z1214,Z2198,Z3561⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),(R u62 Z2341 62),Z3760⟩,⟨Z790,(R u98 Z1829 98),(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨Z1027,Z2017,(R u128 Z2902 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4044,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1089 18),Z2047,(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128)⟩,⟨(R u73 Z491 73),(R u18 Z1305 18),(R u60 Z2240 60),Z3618⟩,⟨Z709,(R u32 Z1620 32),(R u63 Z2392 63),Z3816⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1900 u69 69) u97 97),Z2670,Z3933⟩⟩,⟨⟨⟨Z309,Z4103,Z309,Z309⟩,Z1135,(R u73 Z2097 73),Z3437⟩,⟨(R u73 Z542 73),Z1375,Z2277,Z3670⟩,⟨Z735,(R u98 Z1740 98),(R Z2460 u64 64),Z3860⟩,⟨Z935,(R u98 Z1943 98),Z2745,Z3955⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4125,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1189,Z2171,Z3517⟩,⟨Z606,(R (R Z1469 u31 31) u61 61),(R Z2324 u111 111),Z3724⟩,⟨Z778,(R (R Z1795 u67 67) u97 97),Z2541,Z3883⟩,⟨(R u82 Z998 82),Z1988,(R Z2804 u126 126),Z3977⟩⟩,⟨⟨⟨Z405,Z4153,Z405,Z405⟩,Z1227,(R Z2218 u111 111),Z3574⟩,⟨(R Z643 u9 9),(R u32 Z1503 32),(R u62 Z2345 62),Z3765⟩,⟨(R u32 Z794 32),(R u98 Z1839 98),Z2630,Z3911⟩,⟨Z1043,Z2026,(R (R (R (R u57 Z2933 57) u58 58) u59 59) u61 61),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4054,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1107 82),Z2055,Z3321⟩,⟨(R Z511 u66 66),(R u82 Z1325 82),Z2245,Z3633⟩,⟨Z718,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u63 Z2399 63),Z3828⟩,⟨(R u82 Z906 82),Z1905,(R Z2697 u124 124),Z3940⟩⟩,⟨⟨⟨Z316,Z4107,Z316,Z316⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2119 34),Z3460⟩,⟨(R u73 Z550 73),(R (R Z1393 u95 95) u123 123),Z2285,Z3690⟩,⟨(R Z749 u31 31),Z1751,Z2476,Z3864⟩,⟨Z948,(R u98 Z1950 98),(R (R Z2750 u119 119) u125 125),Z3963⟩⟩,⟨⟨⟨Z382,Z4129,Z382,Z382⟩,(R u32 Z1196 32),Z2177,Z3536⟩,⟨Z613,Z1478,Z2329,Z3737⟩,⟨Z782,(R u34 Z1800 34),(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R u82 Z1008 82),(R Z2006 u111 111),Z2872,Z3993⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1236,(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨(R u73 Z650 73),(R u62 Z1510 62),Z2357,Z3784⟩,⟨Z804,Z1852,(R Z2643 u119 119),Z3918⟩,⟨Z1051,Z2031,(R (R (R Z3013 u121 121) u124 124) u126 126),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
