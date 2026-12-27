import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2388961 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362124374) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 132505178579089) (lf 3350935)) (node (lf 5301854223) (lf 7852204085) (lf 121510733439131) (lf 3342667)) (node (lf 84023517438318590189256710) (lf 1499295) (lf 128108608643271) (lf 3342709)) (node (lf 10551960966121102983190) (lf 120410416455883) (lf 1974385) (lf 10603487262))) (node (node (node (lf 13355786375) (lf 15704342629) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123400) (lf 120410819158163) (lf 3408159)) (node (lf 97316511015049) (lf 1396146124410372118) (lf 105181121517887267174711324) (lf 3178845)) (node (lf 118209782145159) (lf 1745097) (lf 108807456308923179341512744) (lf 3473791)) (node (lf 2214846481) (lf 6241755211) (lf 203417436569682) (lf 1335363))) (node (node (node (lf 5033287691) (lf 138554572243056) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 16443482325) (lf 3440943)) (node (lf 5570256915) (lf 101717107974297) (lf 6376087631) (lf 3408231)) (node (lf 6107160603) (lf 118210990497927) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 88521290481808) (lf 1695823) (lf 66528306077753) (lf 16644333688))) (node (node (lf 112709673787531) (lf 131953275011216) (lf 16711868569) (lf 3440961)) (node (lf 954862087250813074) (lf 172626681348122) (lf 128658163130530) (lf 3342701)) (node (lf 121506840682651) (lf 1712329) (lf 68727060930605) (lf 136349643374616)) (node (lf 1482921) (lf 1712209) (lf 139104664527069) (lf 14630469699)))) (node (node (node (node (lf 1204363) (lf 131955757547606) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 1080978823360086160) (lf 3514795)) (node (lf 87420906365063) (lf 16443154611) (lf 990912328639266970) (lf 3539279)) (node (lf 118207768879251) (lf 175925887434784) (lf 127558852821158) (lf 3449251)) (node (lf 10805829787) (lf 120410282221707) (lf 202317723664464) (lf 113260301500446))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 352267) (lf 119860996235410) (lf 3522847)) (node (lf 114910844559501) (lf 1515577) (lf 121510733389981) (lf 3318163)) (node (lf 10268893321) (lf 1876181) (lf 132506789404873) (lf 85771570872336)) (node (lf 2214830097) (lf 7315628109) (lf 2007157) (lf 14362632278))) (node (node (lf 10403029131) (lf 15906349229) (lf 1540282755446358038) (lf 3359031)) (node (lf 14161191059) (lf 136901614297241) (lf 6375989279) (lf 3178857)) (node (lf 87421711769739) (lf 127008023044231) (lf 129758144512170) (lf 10200834072)) (node (lf 352291) (lf 43435743043599) (lf 16712114409) (lf 113261912113206))) (node (node (lf 112711552966797) (lf 434227) (lf 117661972889752) (lf 3547567)) (node (lf 17044108140551) (lf 499741) (lf 958565) (lf 3441009)) (node (lf 121506572230797) (lf 1646729) (lf 139104396091627) (lf 10940022812)) (node (lf 1876149) (lf 7583965263) (lf 139104597278908) (lf 16643981379)))) (node (node (node (node (lf 1105927) (lf 15369715802) (lf 1105927) (lf 1105927)) (lf 12416524455) (lf 6107603027) (lf 3211535)) (node (lf 113810124955783) (lf 16443220149) (lf 1810525) (lf 3342675)) (node (lf 100615582834823) (lf 614467) (lf 1908841) (lf 3375485)) (node (lf 10671579279) (lf 129206509461643) (lf 132506990739632) (lf 15369224222))) (node (node (node (lf 84122371432583) (lf 128658296356966) (lf 84122371432583) (lf 84122371432583)) (lf 128654404575394) (lf 7852499029) (lf 3260709)) (node (lf 7674638256168252850316) (lf 8120639543) (lf 1135028616763703500) (lf 3473761)) (node (lf 6789122479188201341064) (lf 56630687899719) (lf 136905372803273) (lf 113259361976336)) (node (lf 2214797329) (lf 13758980237) (lf 112434676557187076642734132) (lf 1876131))) (node (node (lf 13624270987) (lf 20267221030) (lf 14430134423) (lf 3522871)) (node (lf 14161240211) (lf 1116994424628740264) (lf 193520355475488) (lf 3359083)) (node (lf 120407194820755) (lf 1646665) (lf 129207784521898) (lf 113259898847256)) (node (lf 1400995) (lf 12322848423038629232654) (lf 2072701) (lf 15369420854))) (node (node (lf 2080514063) (lf 100617462112403) (lf 51133398278171) (lf 3260741)) (node (lf 30238650327059) (lf 8389107741) (lf 2007269) (lf 3539313)) (node (lf 8117414157133615939732) (lf 58829174317131) (lf 130307900154029) (lf 117658213859356)) (node (lf 6912548903) (lf 5436416017) (lf 3129438) (lf 13825253454)))) (node (node (node (node (lf 2617434119) (lf 136354072559706) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 6107586579) (lf 3211543)) (node (lf 1187857) (lf 31339772796951) (lf 6241869853) (lf 3490135)) (node (lf 118209782145171) (lf 696393) (lf 66527500755017) (lf 3359103)) (node (lf 2214846493) (lf 1053962173263995018) (lf 7852548179) (lf 136350046027806))) (node (node (node (lf 900812294652502150) (lf 131957099724906) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 14295916693) (lf 3211559)) (node (lf 1812127763) (lf 8120639541) (lf 778327) (lf 3162467)) (node (lf 2080595987) (lf 118211393167559) (lf 9150666052578913616040) (lf 15369109520)) (node (lf 88521357631633) (lf 15906611405) (lf 1135043461982748852) (lf 15704809578))) (node (node (lf 7453250302387237781643) (lf 132503030833297) (lf 16711868629) (lf 3522875)) (node (lf 99516339626131) (lf 3422904347) (lf 1859683) (lf 3539307)) (node (lf 981871590655615114) (lf 14027399367) (lf 62129722712109) (lf 15369175064)) (node (lf 1384611) (lf 936862535504150670) (lf 1711436585663037532) (lf 136351656640566))) (node (node (lf 5301723147) (lf 3825639475) (lf 12765570287955625000986) (lf 3211591)) (node (lf 47830836371463) (lf 139100905971869) (lf 1612345848116297798) (lf 3539315)) (node (lf 1302559) (lf 58829979607051) (lf 139104127393965) (lf 128653330300956)) (node (lf 6912532487) (lf 114912858316945) (lf 3227907) (lf 131955220676686))))) (node (node (node (node (node (lf 1138823) (lf 15369683030) (lf 1138823) (lf 1138823)) (lf 127005875298439) (lf 132505178546321) (lf 3416479)) (node (lf 81605370651179753903570950) (lf 7852236853) (lf 121510733373595) (lf 3359055)) (node (lf 84023517546404981246148614) (lf 1491102) (lf 128108608643239) (lf 3252619)) (node (lf 10551960966121102983182) (lf 129206509478091) (lf 1657386792527921232) (lf 10940039198))) (node (node (node (lf 10134610055) (lf 15705350250) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 120410953375891) (lf 3440927)) (node (lf 114908697059465) (lf 12416639143) (lf 139103053766869) (lf 3195229)) (node (lf 7896026202252887867526) (lf 1876169) (lf 108807751456828358694338600) (lf 3506559)) (node (lf 270367) (lf 7315497035) (lf 203417436569650) (lf 13825064995))) (node (node (node (lf 2885902347) (lf 138555109113976) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 14832803989) (lf 3457327)) (node (lf 5570453523) (lf 136901614297269) (lf 6376087583) (lf 3424615)) (node (lf 6107127827) (lf 127008023109831) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 88521156264080) (lf 44535523139655) (lf 206716307144808) (lf 16912449571))) (node (node (lf 95118293082253) (lf 131953274978448) (lf 16711852185) (lf 3473729)) (node (lf 954862087519248530) (lf 1548349) (lf 827491) (lf 3285391)) (node (lf 86322065875085) (lf 15638077641) (lf 110016382146554406048989228) (lf 138548666662936)) (node (lf 1876137) (lf 5436465229) (lf 139104664527037) (lf 15435874371)))) (node (node (node (node (lf 1335435) (lf 136353804124246) (lf 1335435) (lf 1335435)) (lf 7046766631) (lf 1080978823225868432) (lf 3547567)) (node (lf 113809185431687) (lf 12685090997) (lf 120960977617050) (lf 3178833)) (node (lf 87421443301511) (lf 21475328032) (lf 1044962122311188646) (lf 3539321)) (node (lf 10805829783) (lf 129206375243915) (lf 132507057856689) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 16644874360) (lf 13355901063) (lf 13355901063)) (lf 876587) (lf 1744981) (lf 3178789)) (node (lf 114910844690577) (lf 3825655861) (lf 139103053766813) (lf 3375457)) (node (lf 12416393367) (lf 125358554317000) (lf 132506789404841) (lf 86871082516496)) (node (lf 2214830097) (lf 14027432139) (lf 8389599349) (lf 14630469667))) (node (node (lf 13624254603) (lf 15906218125) (lf 1540282755446259734) (lf 3408183)) (node (lf 10403111059) (lf 136901614280857) (lf 6376005665) (lf 3211625)) (node (lf 120407194837147) (lf 963883583378350214) (lf 1062978719843958954) (lf 10939990040)) (node (lf 417827) (lf 12322848423588720623686) (lf 16712114361) (lf 117659958689846))) (node (node (lf 918828891648401546) (lf 3691405331) (lf 136353670561944) (lf 3178821)) (node (lf 30238650343447) (lf 1024061) (lf 1876195) (lf 3457393)) (node (lf 121508719730843) (lf 15638012041) (lf 132507057873101) (lf 100066027552796)) (node (lf 1026919682631073954) (lf 5436465169) (lf 139104060407996) (lf 16912449603)))) (node (node (node (node (lf 1543626759) (lf 126458467762266) (lf 1543626759) (lf 1543626759)) (lf 11342766217) (lf 6107619411) (lf 3293455)) (node (lf 711647915559436422) (lf 16443154581) (lf 6241869909) (lf 3359063)) (node (lf 118207768879239) (lf 680003) (lf 66528037642343) (lf 3391869)) (node (lf 10671546511) (lf 129207314768011) (lf 132506990543024) (lf 126454441230366))) (node (node (node (lf 92919001325703) (lf 131956831289446) (lf 92919001325703) (lf 92919001325703)) (lf 128654337392778) (lf 1745107) (lf 3309861)) (node (lf 7674638256168252850312) (lf 66524279136297) (lf 995415378645057692) (lf 3490145)) (node (lf 1269787) (lf 56630687948871) (lf 136905372803241) (lf 117657408552976)) (node (lf 270361) (lf 14832771277) (lf 139104933028053) (lf 15435874339))) (node (node (lf 11476885643) (lf 20267221006) (lf 14430036119) (lf 3359035)) (node (lf 14161436819) (lf 4094058539) (lf 1585318752055590944) (lf 3391851)) (node (lf 120407194820747) (lf 5436416071) (lf 1941613) (lf 117657945423896)) (node (lf 1466531) (lf 114912858300615) (lf 68727329366109) (lf 126456051843126))) (node (node (lf 5301739535) (lf 100067639189666) (lf 51133398212635) (lf 3293509)) (node (lf 47830836371475) (lf 8389107765) (lf 1892455) (lf 3359091)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 139104396091597) (lf 119857237147676)) (node (lf 56628540153895) (lf 7583965201) (lf 3162371) (lf 15369617486)))) (node (node (node (node (lf 4764917767) (lf 138553095848026) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 102157552558725185994768402) (lf 3277079)) (node (lf 10035389081661512728588) (lf 1396146674501828646) (lf 8389369941) (lf 3359067)) (node (lf 100615985488007) (lf 696397) (lf 66527500754985) (lf 3383707)) (node (lf 2214846493) (lf 1053962173398212746) (lf 7852548147) (lf 138549069316126))) (node (node (node (lf 1138699) (lf 136355146301546) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 1810645) (lf 3309863)) (node (lf 3422740499) (lf 3825541145) (lf 778319) (lf 3309923)) (node (lf 50029859659795) (lf 127007486189767) (lf 1925227) (lf 126453501706256)) (node (lf 88521357598865) (lf 14832738445) (lf 1117027413064843444) (lf 16107044899))) (node (node (lf 1155085) (lf 132503030800529) (lf 14430150809) (lf 3350935)) (node (lf 117108525670547) (lf 172627352502314) (lf 7181492323) (lf 3178861)) (node (lf 981870491076804746) (lf 1646791) (lf 68726792478797) (lf 126454038577176)) (node (lf 1417379) (lf 114363102478478) (lf 1711436585663037500) (lf 138550679928886))) (node (node (lf 2080497671) (lf 4094074931) (lf 12765570287955624935450) (lf 3342663)) (node (lf 47832447049751) (lf 139100905906333) (lf 1612345848116297766) (lf 3228021)) (node (lf 18144022454295) (lf 99739700883462732043010058) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 56628540137479) (lf 132505178595529) (lf 3260675) (lf 136353267253326))))) (node (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 819747502366670982) (lf 941365585509941392) (lf 3449251)) (node (lf 87420906365067) (lf 12685058227) (lf 120410684874907) (lf 3457359)) (node (lf 87421443301523) (lf 4094107681) (lf 127008828350631) (lf 3375481)) (node (lf 10551960966121102950414) (lf 113813212455051) (lf 202317723697256) (lf 100066161770526))) (node (node (node (lf 11208351879) (lf 16107044965) (lf 11208351879) (lf 11208351879)) (lf 368683) (lf 119861130461395) (lf 3473695)) (node (lf 97317584773263) (lf 12282290327) (lf 121510733455517) (lf 3244381)) (node (lf 1253401) (lf 1745101) (lf 108807751488355205353373736) (lf 3539327)) (node (lf 2214830105) (lf 6241787981) (lf 203417436438578) (lf 13825761358))) (node (node (lf 5033385995) (lf 15906250925) (lf 1761367) (lf 3506479)) (node (lf 10403094675) (lf 101717107875993) (lf 6376054863) (lf 3457383)) (node (lf 6107127819) (lf 118211393151111) (lf 130307900334283) (lf 85772107743256)) (node (lf 1335331) (lf 44535523139599) (lf 206716307144760) (lf 16912769148))) (node (node (lf 112710479126669) (lf 1466419) (lf 16711753881) (lf 3506497)) (node (lf 1237015) (lf 499765) (lf 860261) (lf 3375473)) (node (lf 103914386186389) (lf 14027399305) (lf 110016824868412175078228012) (lf 86871887822876)) (node (lf 1482925) (lf 5436465225) (lf 139104597410012) (lf 15704342595)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 1728595) (lf 3383707)) (node (lf 113810124972175) (lf 16443187381) (lf 120960977551514) (lf 3277139)) (node (lf 100615985504407) (lf 21475295264) (lf 127558852591782) (lf 3187075)) (node (lf 10805829775) (lf 129207314800843) (lf 132507057660081) (lf 119857371365406))) (node (node (node (lf 13356032135) (lf 16912449637) (lf 13356032135) (lf 13356032135)) (lf 7181000715) (lf 6241820755) (lf 3195173)) (node (lf 6493974569610265067656) (lf 3825655849) (lf 139103053717661) (lf 3408225)) (node (lf 10268876937) (lf 1630279) (lf 136904835915977) (lf 10939924496)) (node (lf 270365) (lf 14832738507) (lf 8121131093) (lf 14631067738))) (node (node (lf 10403045515) (lf 8707709976289488486540) (lf 12617996332616565440534) (lf 3424567)) (node (lf 14161207443) (lf 136901614182553) (lf 6241787937) (lf 3309929)) (node (lf 120407060603027) (lf 1035941177416278150) (lf 129758144315562) (lf 100065759117336)) (node (lf 811043) (lf 12322848423588720623630) (lf 16712016057) (lf 119858981978166))) (node (node (lf 918828892453707914) (lf 450611) (lf 1794139) (lf 3195205)) (node (lf 47830836387863) (lf 8389107765) (lf 1908965) (lf 3482023)) (node (lf 6936696433977169445004) (lf 1663051) (lf 139104127639757) (lf 10469531676)) (node (lf 1368103) (lf 7583965261) (lf 1139544861982818492) (lf 117661569302606)))) (node (node (node (node (lf 2617368583) (lf 128657491050586) (lf 2617368583) (lf 2617368583)) (lf 15637749927) (lf 50033618214931) (lf 3490065)) (node (lf 927820697673220230) (lf 1499191) (lf 6241869901) (lf 3408215)) (node (lf 118209782161559) (lf 811075) (lf 62129454243913) (lf 3416479)) (node (lf 720663361889681550) (lf 981897982156300426) (lf 132506722107568) (lf 128653464518686))) (node (node (node (lf 92919001391241) (lf 136354877866086) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 14832804051) (lf 3326245)) (node (lf 7674638256168252833928) (lf 66524279136281) (lf 1135028616360984732) (lf 3514795)) (node (lf 2080612379) (lf 98530627489893313900199942) (lf 8855486620552901755048) (lf 119856431841296)) (node (lf 270353) (lf 15906513101) (lf 139104933028021) (lf 15436374118))) (node (node (lf 13624369291) (lf 20267188238) (lf 118211661586583) (lf 3391803)) (node (lf 7748434236364146507923) (lf 4094058523) (lf 193520355377184) (lf 3441003)) (node (lf 711654513434574986) (lf 7047028807) (lf 68727060930667) (lf 119856968712216)) (node (lf 1859747) (lf 113813078204559) (lf 68727329366077) (lf 128655075131446))) (node (node (lf 2080497675) (lf 98968060313746) (lf 50033349713947) (lf 3342661)) (node (lf 47832446984211) (lf 8389107757) (lf 57731273482279) (lf 3391859)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 139104396091565) (lf 10469810204)) (node (lf 3691307015) (lf 101553901283135817486237712) (lf 3187075) (lf 126457662455886)))) (node (node (node (node (lf 9597689991) (lf 15435874405) (lf 9597689991) (lf 9597689991)) (lf 15637881001) (lf 120410953392339) (lf 3293463)) (node (lf 79724190736521) (lf 1396146674501828630) (lf 8389369933) (lf 3391835)) (node (lf 118208171532423) (lf 11953940565911115726914) (lf 66528037642313) (lf 3408255)) (node (lf 2214846489) (lf 1679437) (lf 7852417075) (lf 12214255651))) (node (node (node (lf 1812062219) (lf 138554169589866) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 2007253) (lf 3359023)) (node (lf 5570224147) (lf 8120639529) (lf 778271) (lf 3342691)) (node (lf 2080595979) (lf 113812943986823) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 88521223381137) (lf 15906480269) (lf 1135041811574325428) (lf 16107462768))) (node (node (lf 86321394720907) (lf 97318323159184) (lf 16711868617) (lf 3375425)) (node (lf 99516339658901) (lf 172627352502298) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 981871590588432522) (lf 15638012103) (lf 68726792478765) (lf 128653061865496)) (node (lf 1482915) (lf 114363102445710) (lf 1711436585662906428) (lf 13825065027))) (node (node (lf 43432789794823) (lf 7852171315) (lf 12765570287405265141786) (lf 3162443)) (node (lf 47832446984199) (lf 103915929829532) (lf 1612345848116068390) (lf 3277173)) (node (lf 18144022421519) (lf 99740291179273090748661770) (lf 9298226494919463764140) (lf 136349911810076)) (node (lf 88859811120682653817520134) (lf 114912858284177) (lf 3293443) (lf 138552290541646))))) (node (node (node (node (node (lf 1335431) (lf 128657222615126) (lf 1335431) (lf 1335431)) (lf 1035920284480454790) (lf 1080978823360118928) (lf 3482023)) (node (lf 113809185431691) (lf 12148170901) (lf 120960977617098) (lf 3490127)) (node (lf 100615582834835) (lf 21475328056) (lf 127558852821190) (lf 3424633)) (node (lf 10551960965571011592206) (lf 129207314784459) (lf 202317723697232) (lf 10603749406))) (node (node (node (lf 13355835527) (lf 16108003440) (lf 13355835527) (lf 13355835527)) (lf 7181017131) (lf 117661972979858) (lf 3490079)) (node (lf 97317584773261) (lf 828762948696850582) (lf 139103053766861) (lf 3277149)) (node (lf 10268893333) (lf 1876173) (lf 136905372803303) (lf 83572547584016)) (node (lf 2214830105) (lf 7315529805) (lf 203416228479026) (lf 14362001443))) (node (node (lf 9597722763) (lf 12684992653) (lf 1540282755446358086) (lf 3522863)) (node (lf 12013707411) (lf 136901614297257) (lf 6376054815) (lf 3539303)) (node (lf 87421711769747) (lf 127007486173319) (lf 129758144512202) (lf 86871619387416)) (node (lf 319523) (lf 44535523106831) (lf 206716307046456) (lf 12214362166))) (node (node (lf 112711552868493) (lf 3691421747) (lf 136353804878024) (lf 3522881)) (node (lf 17044108140563) (lf 499757) (lf 893029) (lf 3408241)) (node (lf 103914386186381) (lf 1908937) (lf 110016824881924623227781164) (lf 10469269532)) (node (lf 1876141) (lf 62127843434569) (lf 139104597409980) (lf 16107044931)))) (node (node (node (node (lf 89070240874630) (lf 14630559834) (lf 89070240874630) (lf 89070240874630)) (lf 11879653543) (lf 5839167571) (lf 3162383)) (node (lf 113810124955787) (lf 12685058197) (lf 120410617757850) (lf 3293523)) (node (lf 118208171548823) (lf 581699) (lf 127008761233574) (lf 3219847)) (node (lf 10671579287) (lf 120410416439435) (lf 132506990739664) (lf 10604027934))) (node (node (node (lf 7305658333200028598407) (lf 16913309820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 94569476931722) (lf 7852433491) (lf 3227941)) (node (lf 7674566190327676371080) (lf 3825655833) (lf 139103053652125) (lf 3440993)) (node (lf 12416393365) (lf 47834058006599) (lf 136904835915945) (lf 100065222246416)) (node (lf 2214797329) (lf 15906480331) (lf 8389566549) (lf 1335397))) (node (node (lf 11476787339) (lf 2886000655) (lf 14430134471) (lf 3473719)) (node (lf 12013756563) (lf 833265998702641304) (lf 193520355475536) (lf 3342697)) (node (lf 120407060603019) (lf 1035945575462789254) (lf 1062978719843958954) (lf 10201096216)) (node (lf 1368227) (lf 12322848423588720590862) (lf 136905574121656) (lf 12214640694))) (node (node (lf 1171471) (lf 417811) (lf 51133398278219) (lf 3227973)) (node (lf 47832447000599) (lf 8389107757) (lf 1941733) (lf 3506545)) (node (lf 8117288054694580748428) (lf 50033081294923) (lf 139104127639725) (lf 113260167282716)) (node (lf 3691323431) (lf 7583965257) (lf 1139544861982818492) (lf 119860592590926)))) (node (node (node (node (lf 4764852231) (lf 131956025983066) (lf 4764852231) (lf 4764852231)) (lf 12416589993) (lf 5839151123) (lf 3162391)) (node (lf 927828394254614662) (lf 31339772796967) (lf 8389369947) (lf 3424599)) (node (lf 118208171532435) (lf 630857) (lf 62129454243881) (lf 3539325)) (node (lf 1318945) (lf 1053955576194228362) (lf 1085497268139327664) (lf 131951999451166))) (node (node (node (lf 110511187435657) (lf 138553901154406) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 16443416787) (lf 3162407)) (node (lf 1204243) (lf 3825639449) (lf 778331) (lf 3539297)) (node (lf 6107144219) (lf 98531217785703672605851654) (lf 9150634525732254580904) (lf 9664503824)) (node (lf 88521357631641) (lf 14027432077) (lf 139104664330421) (lf 15704342563))) (node (node (lf 13624500363) (lf 166029074677774) (lf 118211594469526) (lf 3473723)) (node (lf 86321931657363) (lf 4093992987) (lf 193520221159456) (lf 3457387)) (node (lf 981871590655615122) (lf 7047094345) (lf 62129722712141) (lf 10201374744)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 68727329235005) (lf 131953610063926))) (node (node (lf 43432789794827) (lf 1482805) (lf 12765570287955625001034) (lf 3162439)) (node (lf 30238650327047) (lf 8389107741) (lf 56631493189671) (lf 3424627)) (node (lf 8117414157133615890572) (lf 58829174300683) (lf 132507057627309) (lf 126454307012636)) (node (lf 6912663591) (lf 132505178595533) (lf 3195139) (lf 128656685744206)))) (node (node (node (node (lf 11208302727) (lf 15436914790) (lf 11208302727) (lf 11208302727)) (lf 15637749897) (lf 118211795902611) (lf 3359007)) (node (lf 114908697059469) (lf 1396146674501730326) (lf 8389369885) (lf 3490139)) (node (lf 118209782210711) (lf 1679561) (lf 66528037642281) (lf 3441023)) (node (lf 2214846489) (lf 5436448843) (lf 6644457523) (lf 12215148598))) (node (node (node (lf 2885804043) (lf 136355548954736) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 1745045) (lf 3408175)) (node (lf 3422773267) (lf 8120639513) (lf 6376087639) (lf 3359079)) (node (lf 50029859659787) (lf 127008023060679) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 88521290514584) (lf 8707854109071898132620) (lf 2039929) (lf 16643981347))) (node (node (lf 95117487743115) (lf 131953275011240) (lf 14430052505) (lf 3408193)) (node (lf 117108525703317) (lf 172627352436762) (lf 126459139874978) (lf 3309933)) (node (lf 1286173) (lf 13490512009) (lf 68727060930637) (lf 131951596797976)) (node (lf 1417385) (lf 113813011087502) (lf 1711436585126035516) (lf 14362001475))) (node (node (lf 5301723143) (lf 4094107701) (lf 121510733439179) (lf 3244363)) (node (lf 84022336846697872777953286) (lf 138551150149804) (lf 1612345298024710182) (lf 3309941)) (node (lf 17044242358287) (lf 99740291233316286277107722) (lf 9298240007367613317292) (lf 138548935098396)) (node (lf 100616656707719) (lf 132505178595473) (lf 3326211) (lf 119861129461846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2a422c4e70ac9 0x21261f488478976 0x212e187831509f1 0x21360e381cd09f5) (w 0xf6a427c3610655 0x1afa428c3df06b2 0x1c6c30f48538e36 0x190638486408c3f)) (q (w 0x60242ac71b0cb9 0x12dc0d188578282 0x24a42cc8190f32 0xfe41ed485b809e) (w 0x199e305866690bb 0x1824332485f861a 0x1c1a430c627061a 0x219633088638e12))) (q (q (w 0x1ba638387090dd1 0x18f2433c45f0655 0x1c2435748698e36 0x12f426a46af8e0e) (w 0x144c2e147078346 0x21b630f86aa90d7 0x183630687190be1 0x1c62437c71b0e09)) (q (w 0x17c435588718e36 0x1c1243ac4d510e7 0x144c43584f910a6 0x194e38d865290a7) (w 0x21de41983f30e75 0x21e63cb83f30e55 0x13fc362c6070d89 0x21c6438870490f7)))) (q (q (q (w 0x215431e487d8be2 0x21be43786488c7b 0x14e243fc38d090d 0xeac4274881842a) (w 0x1b92441c3dd109f 0x221e38c88858e36 0x22261fc83fd0655 0x1522445c60b0c51)) (q (w 0x1c0c36e488d8446 0x22462b2862f111f 0xc742b2888f0cdd 0x185635a86148acb) (w 0x1b92447c1f704a1 0x12643bd489390d2 0x1c8c2f84895902e 0x17c43058724912f))) (q (q (w 0x1bb431246298c52 0xba43bd48998c86 0x12dc25c87fe9137 0x227e0a08182913b) (w 0x220c1ef48a18346 0x12dc25e878c9107 0x229611582529147 0xa6a453c6ab09a9)) (q (w 0xbac18348a98562 0x1afe44286be9157 0xd641a683f70655 0x226644c8182915b) (w 0x22be11f82410bcd 0x163a458c6530cb9 0x10cc42748b38ad2 0x1c4c38a86ac916b))))) (q (q (q (q (w 0x22e63d4800e916f 0x1aca45dc2c50261 0x22fe33288bd8d6a 0x1a1a342c6ed0d09) (w 0x181432646878d6a 0x1c4c38a865e8c0b 0x1a6e38d869a9183 0x1c5432a48c38d56)) (q (w 0x1eb63d6800e918b 0x19d2463c7c5001d 0x232631a831d0c02 0x17c2465c34307ad) (w 0xe04246471f8e3e 0x116c43348cd894e 0x22fe45f830a90cf 0x233e3d6808f0fdd))) (q (q (w 0x954468c6070c85 0x23c00748d38cc6 0x12ec25c87a90fda 0x564004815691ab) (w 0x5663d8800e82af 0x19223d8c4b71021 0x21942e246498e36 0x2366324865c91af)) (q (w 0x13c42f248db853e 0x1c2434b48dd89de 0x1a4a46fc6230d2f 0x181431146938e36) (w 0x1e7e3cf800e8c47 0x17c432186ed0e41 0x191a470c2550c87 0xac440546478c16)))) (q (q (q (w 0x129c19548e38f96 0x239e13682a091cb 0x189a474c7150e25 0x1ea40f546098c12) (w 0x19ac18e46279006 0x13bc27885e68f53 0x20bc3e281ea91d7 0x75c30086348f8b)) (q (w 0x180c37a85a48c03 0x23b622a83de8c6b 0x75a477c4b70f59 0x22dc26b48919122) (w 0x23ce13682dc91e3 0x1aac47ac71b0d05 0x1a7638a869c91ef 0x23e641b85271081))) (q (q (w 0x164a312c6850c49 0x190432648fb8ae6 0xf5c02880928c83 0xe3c243464d87ba) (w 0xbac174877e91fb 0xc2c42a871891ff 0x215617b87198be2 0x3a480c2e90eed)) (q (w 0x12f43c547a58f4a 0x12f43c949038972 0x241e26d8794920b 0x12f43c84909897a) (w 0x243625e87829217 0x5d2487c4a902dd 0x81a488c4af05f6 0x8542ca4207839e)))))) (q (q (q (q (q (w 0xa2413a4913841e 0x1c8e35a8722922b 0x173a314c6290309 0x165248bc4ed09e2) (w 0x102a48cc36106ce 0xf741ef83610756 0x246e30386ea8817 0x247602a854d09c1)) (q (w 0x247e11f82490a99 0x248627783b50afd 0x1c14368c71b0da1 0x160c37485c69247) (w 0x24961a383dc8dd3 0x249e178822b05bd 0x1bda469c8d30619 0x1c6c37946f78e12))) (q (q (w 0x123c1d683968de7 0x16ac2ee471b8916 0x180e30187131253 0xba495c21704b9) (w 0x7dc469492d868a 0x17744608308925f 0x204a498c49f05ee 0x24c2499c7cd03ee)) (q (w 0x1bcc3724931835a 0x1bd438a864a926b 0x24e638285c6926f 0x1ba249dc4ef0af9) (w 0xb72374c5550a26 0x234a49ec3091162 0x1c342f948d3836a 0x75c000862b127f)))) (q (q (q (w 0x250e2d685c49283 0x1bd24a2c5ab0f31 0x24dc14e46f58e2a 0x8ac12b49378b46) (w 0x2526158883a928f 0xc2a4a2c9450f35 0xbac4a5c2530c7a 0x17d42f98000929b)) (q (w 0x17d61ac834e8be7 0xf72373c8e90dcd 0x16ac2d2494f8056 0xf7c2fa83da92a3) (w 0x254e458830a8beb 0x18fa4aac4db0a85 0x195632a89578e2a 0x1d824acc26d0539))) (q (q (w 0xb7a4adc2af0562 0xac449848b19162 0x24c62d584bb0ede 0x1fea4aec4bb0f91) (w 0x12ec3fe495f8976 0x12dc25d87ee92c3 0x25961fd832a92c7 0x1d4a305c60b0cb1)) (q (w 0x7dc27f4659855e 0x75427584de92cf 0x14c02a855089bf 0x25ae1c683de92d3) (w 0x25b602780510aa1 0xe344b7c4b90fd9 0xc324b8c4bb113a 0xfcc2c449738562))))) (q (q (q (q (w 0x25de15888d292eb 0x1a0a4bcc5690a91 0x181c3314683910a 0x12ec25e87888c0f) (w 0x25ee451838d110b 0x24f24bec5a90bc9 0x181c375493d85d2 0x1bae17185e88c0f)) (q (w 0x15a42f2497f8b52 0x24f6136893c9303 0x1e124c1c4bd0e8d 0x9b42d34985897a) (w 0x239625188e4930f 0x12ec4b74989890e 0x2436486800e92df 0xa724c5c43d0b75))) (q (q (w 0x25f24c6c30911b2 0x17a24c7c5a10aa6 0x12f43ca49918b52 0x1b5e37686d69327) (w 0xa442f246ed8cae 0xa242dd49958bd6 0x26661158540932f 0x192c4cdc7150da5)) (q (w 0x12ec3d2464b8a86 0xb7c376853e933b 0x267e21b84268ddb 0x17aa4d0c3fb07b9) (w 0x182c16d49a38aa6 0x269e294858e934b 0x94a4d4c91b12e9 0x1b4a449c9751126)))) (q (q (q (w 0x12dc46746d392ae 0x233e4b183c10122 0x204a4abc1f70535 0x11042f549ab896e) (w 0x26be25d87f4935b 0x123a33ec70d0cf9 0x16cc2f449b1871a 0x26d62aa85de9367)) (q (w 0xd3622b835b0699 0x1b0a4dbc5550b0d 0xd0c1ef46c38e12 0x26e602683da8e13) (w 0x26ee014802d08ad 0xd844dec43b0655 0xce41eb49bf8766 0x270e1d6848a9383))) (q (q (w 0x163c2c9821b0a6d 0x271e21e832a938b 0x122a4e4c34508ad 0x9424e5c32b0876) (w 0xcaa320c29f0c82 0x77c13049cd86b6 0x26fc246426184c6 0x273e4c7853c84c7)) (q (w 0x13f24e8c4350851 0x123a35fc5890d7e 0x1b5c2a049d38726 0x275e468825293ab) (w 0x19aa3a5c74b001d 0x19ae18e8001127e 0x24fe133826b1281 0x1bb20ecc1d9001d))))))) (q (q (q (q (q (q (w 0x14442e749d98456 0x232646481d693b7 0x17924eec2e30bd5 0x10cc24349df887a) (w 0x1ffc09b877093c3 0x279625d87f693c7 0x13424f3c35b0695 0xfcc26a49e9917e)) (q (w 0x1bbe35a86ee93d7 0x115a4f6c38d07ad 0x236418649ef86b6 0x123a4f8c29d11b3) (w 0x3b40c049c39386 0x141426f49f3898e 0x17c443885c48a0b 0x13424fac5ab10e3))) (q (q (w 0x1a7438e49f790e6 0x27ee2f8847713f3 0x19aa4fec4b7092e 0x14321b7c36f06ea) (w 0x17924ffc36306b2 0x1541cb4a018492 0xc22501c48b090e 0xee42be48d791ae)) (q (w 0x150c16c85a68afb 0x281e2aa853c940b 0xd7e010835f0071 0xc32504c5270b29) (w 0x9142be4a0b857e 0x13522bec5950b1e 0x10741ca486d90da 0x7401c4a0d8656)))) (q (q (q (w 0x115a00ec0b50162 0x943264a0f8686 0x1544dc4a1187ba 0x11e446184d09373) (w 0x17fc32d86809187 0x151a509c00106fa 0x285e1c18a158ada 0x160a359c6ef0d65)) (q (w 0x16228ac51507de 0x188c14e40a7814e 0x21b643681808ddf 0x142250cc3e90b05) (w 0x135250dc2010a56 0x83c1034a1d87ca 0x17c43918698943f 0x288638e85f08e47))) (q (q (w 0x1c72511c49713ed 0x1c4e2f887130e2a 0x176a33ac6750639 0x13642a847158e22) (w 0x230646085de8e3b 0x289617581b30612 0x1a62513c08f07bd 0x182c39246998d6a)) (q (w 0x28ae2f882e11453 0x1c94328c6690ca1 0xf5a334c5f1053a 0xf7a516c3db004e) (w 0x28be4e483450046 0xd3a518c6510541 0x161a519c3d7145a 0x21f44354a3587d2))))) (q (q (q (q (w 0x28de07d818090fb 0x13e2443c8870be1 0x8042844a398a26 0x19bc18e4a3b8a5e) (w 0x1424016834a8cdf 0xd1c2874a3d8a0e 0x141c440850e947f 0x88c1b6854c9103)) (q (w 0x290e0a082e09483 0x14d2522c3831465 0x50423d4a47842a 0x19ce339831c9493) (w 0x1492357c6af0b85 0x82e27c84ff0416 0x17c234fc6b50d3d 0x3ec14e46b59452))) (q (q (w 0x292e03581749453 0x15242a380570729 0x1ad635a82dc949b 0x27e62f889f908f1) (w 0x163a527c3331091 0xabc1864a518a4e 0x9d60e9827494a7 0x16ea102c1cf0409)) (q (w 0x13c42de45bb89e2 0x13860ea84e08b7b 0x8c2117c1d1045d 0x13c42dc423183a2) (w 0x9ce0e982728b73 0x15ea119c1d10465 0x13b429a457b89de 0x14e627685388a6b)))) (q (q (q (w 0x14da2bfc4ef0afd 0x74c48a453789da 0x233e46788a2922b 0x265a4c5c4f11315) (w 0x1394290499789e2 0xdfe188837e8a43 0xdea1bec31106f9 0x1394291437b8622)) (q (w 0x149627285248a47 0x159a2d8c4e90b61 0x139c2b1456789ce 0x106e189841a8ac7) (w 0xcda0fec1c703f9 0xc3c19a4337861e 0x13760e684dc866b 0x244246ac8d51205))) (q (q (w 0x130c42b491180d2 0x228625e88a090af 0x2472509c3111425 0xc441b7491d83aa) (w 0x288e25b8a2286df 0x230a436c4bd10d9 0x17f400048c3896e 0x17fe2ff80008bfb)) (q (w 0x22fbc5f70001 0x17ec00045f98bf2 0x17ee31581d68003 0x75a315c62d03ad) (w 0x18c40eb462d8c5e 0x75e31981d68c5f 0xc72318c66d0639 0x1c942f8431d8ce2)))))) (q (q (q (q (q (w 0x17c639085f08c67 0x19da336c70d0d71 0x1c3430746718e1a 0x185e38686168c1f) (w 0x1a8a31bc70d0c6d 0x1c3c2fb46778e1e 0x18ae387862a8bef 0x1bea318c70f0c61)) (q (w 0x1c0c2fc46a38e06 0x18b6381862c8bf3 0x2337c7030cdd 0x1b8c31740018dc6) (w 0xc76371831c8c5f 0x1872309c6a90c25 0x1aa4347461d8d52 0x17f635485fc8d1f))) (q (q (w 0x17fa339c6a90ce5 0x73c00745ff8cb6 0x7760ee800e839f 0x3a0eac1d5001d) (w 0x74400741c5838a 0x74e0e9800e83a3 0x3a0edc1db001d 0x1ebc007465b8f42)) (q (w 0x1ae63c1800e8d53 0x3a371c7b5001d 0x1da400746fb8f7a 0x1c363e0800e8e07) (w 0x3a387c7b9001d 0x1c0f5400f8e5a 0x2e00581ea800f 0x1372006c00d03d5)))) (q (q (q (w 0x13820f5c4e3062a 0x10dc4cb44dd89d6 0x1c862638a3689c3 0xf5a392c0531239) (w 0x14dc2ca472d865a 0x14de49d824503be 0x74a00fc01f040d 0xc223b4c00b000e)) (q (w 0xee42c9478385d2 0x146428d88c88f43 0x1ed6306865c8f5f 0x27123dcc3811465) (w 0x18940c147bd8ae6 0x1441cc462587a2 0x24761ee83d70f83 0x163c2ca82451275))) (q (q (w 0x17a4124857a932f 0xbd617a8600946f 0x295617586070615 0x1af2460c8c10615) (w 0x1ed41864a578bfe 0xc3443285c694b3 0x29762c7851114b7 0x149c2c785531181)) (q (w 0x225c30481809183 0xdbe20c836e94bf 0x1772530c7130bb9 0xb8c38c4a638b3a) (w 0x299e120857e94cb 0x2932534c5a90b41 0x19cc36f4a6b8ad2 0x29be11d8a6d8ac6))))) (q (q (q (q (w 0x281a52bca5703d5 0x16ac26d886b1246 0x15842af88c89247 0x28de51b85e4940f) (w 0x16cc2f24a718b66 0x29d614885ea94e7 0x115a53bc2910b75 0x29dc2f54a79804e)) (q (w 0xeb42a34a7b8bca 0x14f411c856694fb 0x2a060d689e894ff 0x14224fdc37313f5) (w 0x8342904a8383da 0x12b4257832a8a43 0x1b82543c5eb150b 0x10ec4ef4a898c02))) (q (q (w 0xc22545ca7b13bf 0x1b742b14a8d8366 0xcfc29485068ac7 0x2a4626c85a2951f) (w 0x29ea549c1eb0b45 0xcfc2834a958642 0xd741ac858e952f 0x164c1b185909533)) (q (w 0x2a76100850c9537 0xf2a54fc33f0a19 0x75a550c3a50742 0xcb42834aa3857a) (w 0x2a9e0a5848c954b 0x14862e185210b89 0x19be33786a50941 0x168c2d080c30835)))) (q (q (q (w 0x15ac1c385468d4b 0xf2c020837e9553 0xec4057437f879e 0x2aae30086ce8797) (w 0x8ba556c8b709a1 0xe4c2464aaf847e 0x88601a82209563 0x1422559c36d0799)) (q (w 0x2a0255ac50f06ba 0xd9c4594a8185d2 0x3442134ab786c2 0xd9c4cb4ab9891a) (w 0x2af617587189577 0x29ea55fc333088d 0xe5c2464ac18ae6 0x109c00480d1072f))) (q (q (w 0x25fc1844ac39406 0x118c195497f90e2 0x2b1e1f48874958b 0xcaa564c22305b5) (w 0x299a565c4a9094a 0x299e2a385510772 0x177415485a90b9d 0x1ab433388e90612)) (q (w 0x23041f084d30d6e 0x21cc2694acd8a4e 0x2b3e13785a490e7 0x177a2e9c5d30a79) (w 0x127c17884d3116e 0x2b4e016820495a3 0x273a56ac5730bc9 0x122c246840d06da)))))))) (q (q (q (q (q (q (q (w 0x14245698506939f 0x2b5e24889f695a7 0x163a56cc2a90b9d 0x113256dc56b0802) (w 0x151a56ec41701e6 0x14c41954adf8ad6 0x117422c832a95c3 0x15c4029822e95c7)) (q (w 0x141a572c5470aa2 0x14b454b4ae78a5a 0x141c1ad8a3c952f 0x2b162328ac495d3) (w 0xb7a436c0ed10d9 0x2ae42434aeb826a 0x15bc48f85ea9573 0x22fe45f84d495db))) (q (q (w 0x122a577c2eb0611 0xbac1854af1829a 0xf0c2e986a495e7 0xa9a2e9c20b0666) (w 0xb0c2e74af584ca 0xe1c50a4af78b6a 0x2be626f854e942b 0x2bee38f86f70b41)) (q (w 0x15bc57ec2fb0bd5 0x2c0626f854695ff 0x153a52aca550b11 0x10441b7454f86da) (w 0x2afe2098abe86df 0x9642cb47238e46 0x2b361758acc9607 0x2c161dc83af090d)))) (q (q (q (w 0x2b2583c3b30655 0x15d42f34b0980c6 0x11dc1b6872c9617 0x1cb6349869b088e) (w 0x28ca586c3430a0d 0x21fa587c3d706b6 0xe0455c4b118866 0x118c1c1832a9627)) (q (w 0xc5c19b4b1588ca 0x2e42ff8a130cf6 0x11dc23c801b008a 0x8ba58bc449088e) (w 0x19f41be4b198482 0x9f42d84b1b8f52 0x21fa13ec5a10b4e 0xcaa58ec441086e))) (q (q (w 0xc945894a7194e2 0x2394539832a9627 0x2c7e565848c94e7 0x1124223801b066d) (w 0x29ee2b68a7a9643 0xf6a58bc413162d 0xe442a88b23809e 0x2adc4ef8466964b)) (q (w 0x10ec5884b278ad2 0x2b7e1c18ade9623 0x219a594c3d3090d 0x7cc27d4b2b8702) (w 0x167414e4b2d8a36 0x2cbe07d81848b3b 0x812396c4130e59 0xeb44de4b31804a))))) (q (q (q (q (w 0x2cd61c883da9667 0x163a42ec38310b9 0xfdc29388cb075e 0x2ce61c183d6966f) (w 0x265a4b2c3f712c9 0x2cee19583fb0a62 0x29124e0c3fb1381 0x277c1954a45863e)) (q (w 0x1ada59ec569156e 0x85c2ca4b3f90be 0x232c3e083dc9683 0xc9423347c18686) (w 0xce448e4b43863e 0x27141d78536968b 0x1a4c34d8b168a6f 0x169a349c4d10d56))) (q (q (w 0x19cc37f4b1784ca 0x1ace35984d4968f 0x13e45a4c511132d 0xf741ed832d0702) (w 0x2d36210848a9697 0x2d3e30686ab13d5 0x28fa5a8c22d0a85 0xd1c2864a3f8406)) (q (w 0x10cc2144b538406 0x2d5e107850c96ab 0x2d6606880cb141d 0x220628383671101) (w 0x1692357c6af09a9 0xc945604b5b8b52 0x2b9e19d8ae69583 0x9f25aec20f0409)))) (q (q (q (w 0xed41954b47968e 0x2d86209844896bf 0x111a5b1c1470329 0x16ac46b4b658826) (w 0xd6c55b891c91af 0xee42f34b67863e 0x2dae4df85e496d3 0xb7a5b6c5c90bc9)) (q (w 0x194414f4b6f8c16 0xcac1dc858e96e3 0x15cc5b6858e96e7 0x134430186ac96db) (w 0x16f621e85bc8c07 0x1ab61b3821b0a71 0x2dd601480cd039d 0x123a5bbc1470f3d))) (q (q (w 0x2de6211845707aa 0x22aa5bdc2bf0fb1 0xfe41cc47b58f6a 0x12141ef4b7d87be) (w 0x220a5bfc9c9068a 0x27241a28b818866 0x147428f8a069707 0x2dde0a48b76940f)) (q (w 0x1f62303c607136d 0x4f42ff4b858b56 0x12645404b878272 0xb9415b83089503) (w 0x23ee20088fa9713 0x1f44006800b0f3d 0x2e3615e86009717 0x2e2a5aec02516b9)))))) (q (q (q (q (q (w 0x137c2a84b8b800e 0x2e461da854c971f 0x284a5c9c2850bd1 0x3442434b958082) (w 0xbe42f44b97891a 0x235e17588d69733 0x2e6e2a483af0729 0x2e2a5cec8f70799)) (q (w 0x8641af4b8b8fa2 0x296a1afc0af0162 0x3140bb4a5b8a26 0xdac00e40c582e6) (w 0x17aa10fc0b5043e 0x1e7a1b5c243048a 0x164a5cfc08b010e 0x2343e44ba18486))) (q (q (w 0x2e8e1f983e90e5e 0x5bc0b8824700d5 0x2e9e19d832a974b 0x1bcc2d34ba9919a) (w 0x4cc0d3893c9757 0x220c2a989de975b 0x193c4a286d70a7a 0x394011829d126e)) (q (w 0x53448683451392 0xdb41368bad0eca 0x1e6415a8485071e 0xe04433898315c6) (w 0x242c48188a3110a 0x25ec4c984db097a 0x26ec26e850e8c9f 0x1e4c5ac8343121a)))) (q (q (q (w 0x25ec1c784850c9e 0x12f445188851206 0x1e5c11188928c9f 0x14441fb83b50a9a) (w 0x1434395832b09ba 0x22c20e83610a1e 0x1344868a2f004a 0x232c1a183df00de)) (q (w 0x2214481890b16b2 0x2d7a449c4bd1146 0x24de4f6854706c2 0x264c1ef806f1149) (w 0x107444984df126e 0x221445183451392 0x1e6a4ddc90b1206 0x1be44db85a112fa))) (q (q (w 0x6ac3b2497d8de2 0x264c484897c975b 0x241426f8647126e 0xed444989bb0f2e) (w 0x26fc195848d07ee 0x107451683e106c2 0x242c1a289c9081a 0x26ee45188851206)) (q (w 0x17ac30582e305bd 0x26fc594497d92fa 0x10ec2434b2988ae 0x240c451832b083a) (w 0x4844c24baf9216 0x122c065864f121a 0x2ca45d7838f137e 0x242c195841d110a))))) (q (q (q (q (w 0xfe41fe88a31206 0x32c4864b29910a 0x25144294baf8912 0x228a429c79909b6) (w 0xbc44ec4bb1890e 0x17a437b8a6893b3 0x14fc3cd82e30daa 0x154c11589d90dda)) (q (w 0x12040a783bf0eca 0xf6a36ac40d0266 0x27665948885010e 0xf661a2808b07b1) (w 0x195a5d9c48f1145 0x195e115892713ae 0x195c4c984df15c9 0x1d94243843b0656))) (q (q (w 0x1e6c5d98133029a 0xf6c19c806f1312 0x228c485842307ae 0x240c59488851196) (w 0x195c4ec890c8caf 0x2ca4442890307b2 0xd1404583dc8caf 0x1b40df835e93af)) (q (w 0x14dc2f489c50492 0x120c0a68ae3087a 0xcac22d897b0686 0x242c1c083dd0672) (w 0x240c59489d7121a 0x22144518657071e 0x120e472848a80db 0xce403683811395)))) (q (q (q (w 0x275c486842307ba 0x221432b838f1652 0x1b648588a31206 0xf5422b81190605) (w 0x275c486842300da 0x195c1c78b291206 0x952036c8851146 0x1e4c434850d03da)) (q (w 0x1bc1868a5b0cba 0x1b43cb8b2907ba 0xe044818ae30f32 0x242c45188850cae) (w 0x122c2558765034e 0x2b8c3cc864f056a 0x221432b83811206 0x24324ecc90b1146))) (q (q (w 0x2ed648181190242 0x260c5da89d91309 0xe3c22b845f06ce 0x221419c88a30cae) (w 0x1bd44e749d99206 0x2b8c3cc4bb79336 0x2ed44c24bb98a26 0x108c4eb890c9777)) (q (w 0xe3c594890313b2 0x276632b88851146 0x240c22b864f1775 0x2ca644288a3071e) (w 0x1b044cd822b0a85 0x264c484851309f2 0x1b041a187928d83 0x2ca419684590f32))))))) (q (q (q (q (q (q (w 0xcac472841d0916 0xdb4481890b13b2 0x228c32b838112f6 0x27660368797110a) (w 0x2414429cae310a5 0x240c485832d0686 0x276444288a30702 0x25ec4c9806d0f2e)) (q (w 0x248c3cc4bbb8cae 0xdb4481890b15c6 0x264c44288a30702 0x1b43cb865712f6) (w 0x2202491c9d90f36 0x240c4858ae309ba 0x2764491890493b3 0x25ec1c0806d1776))) (q (q (w 0x1b645188850cae 0x14da32bc3f30dd1 0x240c57186e99576 0x241644283d71216) (w 0x22144818a2f175d 0x2ca424549239146 0x1e5c48289bf1246 0x2ed44c282b50cae)) (q (w 0x1e6c036872b1146 0x1e6422b84f31326 0x240c433898315c6 0x13424446579216) (w 0xe3c1eb83df137e 0x22144858657120b 0x26fc49146579146 0x195c1c083d7120a)))) (q (q (q (w 0x2214481890b08ae 0x23c44da46579146 0x24c1ed48f187e6 0x1b44858bb1137e) (w 0x22144818657068a 0x2ecc4df89b89247 0x23f449188851216 0x23f645188851246)) (q (w 0x214c3cb8ae30a6d 0xf4c19684f31326 0x23f448583390702 0x221448186571146) (w 0x168449a85828caf 0x160e3cc89450a26 0x2292429c3fb07ad 0x144427c86c70c8e))) (q (q (w 0xf6c246806f0afa 0x22b419583851372 0xcb41a28339121a 0x108c4c984f31216) (w 0x228c32b8909083a 0x1ba22bec8851206 0x242c1eb83811676 0x15f44b288851146)) (q (w 0x107427988851216 0x15f648188a30cae 0x23c2363c0231375 0x53c3b282f1093e) (w 0x26ec4c1890d0362 0xecc246845108c2 0x22144858ae30702 0x108c3cd806d0e56))))) (q (q (q (q (w 0x1ba63cb89031146 0x228c442838107ad 0x160c48586e915c6 0x1554036872b07e6) (w 0x15f43cb89930f36 0x195c20689031212 0x15f64818657089e 0x243419583b51649)) (q (w 0x240c48583450672 0x160e4bd88850a8e 0xed449089c10655 0x1544120858313da) (w 0x108c20e84df0a8e 0x228c44289031216 0x26fc4f6465792f6 0x2c1458046e990fe))) (q (q (w 0x1ba419c843b0656 0x15f44bd865710fe 0x228c44289031216 0xce44c4457d89e6) (w 0x160c49b46578dd2 0x195c211841d09be 0x2214481890b12f6 0x13413145839146)) (q (w 0xf5c1ef86c7121a 0x228c21188851216 0x18b433f46579206 0x23f62a9858691e3) (w 0x22b41da897d0f2d 0x4cc20686d507c2 0x264c246822b0092 0x243427985831212)))) (q (q (q (w 0x15f44728423068a 0x221432b83390656 0x242c4518903083a 0x1b561b083dc8caf) (w 0x197c22e8a0b0f31 0x219c4c181b1176e 0xe04242847f0656 0x242c20e89090cae)) (q (w 0x1b439588851206 0x15f42c189931146 0x193c245465789e6 0x1932327c8a3090e) (w 0xfec4f783dd0046 0xba4376464d8672 0x277c11587650aa6 0xd144868909029a))) (q (q (w 0xe3c0998b290656 0x19344c484830702 0x1b444289031216 0x15f42c189931146) (w 0x1e62326c65709e6 0xcb419c8a710d82 0x122c1b683811652 0x2214481890b090e)) (q (w 0x13cc2be85831146 0x1ac22c1c7970cae 0x6ac26b8bb91352 0x124425384ab0eca) (w 0x19343cb83f30b06 0x1cac45189031216 0x2c32036c57d00da 0x193c472836709ba)))))) (q (q (q (q (q (w 0x1ba44828bb5130a 0x1e4c1a1890b141e 0x228c481888500da 0xcac547888089af) (w 0x25ec1c084dd15c6 0x1b43c983431216 0x228c481841d110a 0x232c44982628afb)) (q (w 0x2214481890b0afa 0x135c451806d0f26 0x153437288fc89af 0x2c3412a84dd10d2) (w 0xad45b845838f2e 0x2ed42e189850e16 0x1e644a2898301ca 0x15f45718867141e))) (q (q (w 0x141c287851103da 0x1e4c1a1890b09ba 0x25ec26b890300da 0x2214451838f0702) (w 0x24342118488856b 0x228c4858025137e 0x240c1a183df1196 0x1e4c15a8893110a)) (q (w 0x108c486457d80da 0x143c26e86e90d8e 0xd0c1ef890b0afa 0xad40368793110a) (w 0x12d22bec9031146 0x123420e83b91596 0x143c26e86e90a9a 0x232c26b890b13fe)))) (q (q (q (w 0x15f402788a31126 0x240c1a182b507be 0x135e442806d0f26 0xcac4e083630b05) (w 0x232c1f0848d0766 0x242c1a183df00de 0x15f402788a31126 0x240c1a182b507be)) (q (w 0x7b4442806d0f26 0x107448242b589ae 0x1e4c1a1857d056a 0x2214481890b00da) (w 0x94a036c4bd1146 0x22c418542b58c8e 0x135e157898c86c7 0xabc4f8457d85d2))) (q (q (w 0x123421a8b068b07 0x24542e7464d891e 0x195e45a83dc8c9f 0xc2232fc55d0bb5) (w 0x1ac617482af11b6 0x258211bc2371281 0x270c4e546c18aaa 0x181e3038af28d8f)) (q (w 0x1ba608e81170f59 0x141c28782150409 0x8a40fa89408ddb 0x95413f82ad05ce) (w 0x191c186830b04a6 0x13642d386f90cce 0x1cd40da826d0dda 0x233c0468091016e))))) (q (q (q (q (w 0x1034219888300de 0x203c3d8806d141e 0x258c1a187e10f56 0x1b62385c7cd113a) (w 0x2054115854310be 0x6cc157836d0722 0x1bb43aa83df09b2 0x47408786e90326)) (q (w 0xd0c18087cd0e16 0x1b6644e896300da 0xa7c0728b8108ad 0xabc186865d0c92) (w 0xeac43387550366 0x1d52385c3df07ba 0x25dc157881908c2 0x23439a81b5125e))) (q (q (w 0x1f340fb870b00de 0x25dc39a470b8602 0xf6a42fc06f011a 0x221645689c5075e) (w 0x144c52d84cb0d7d 0xac442f8885102e 0x219c22d84611032 0xce41a2832d03ee)) (q (w 0x132e136829a868b 0x1afe186865d0c92 0xd143aa81b3055e 0x1c2c18087cd03ee) (w 0x1afe0fb86be868b 0x258c3d8834500d9 0xd1636c89ab113a 0x94236cc1b30ea9)))) (q (q (q (w 0x195416f470b8456 0xba40d4830a8cab 0x217e21989c88f63 0x6be15781af0d7d) (w 0x150a1a2c4b70689 0x9b426b488589b2 0x1b1e4f786c69127 0xd2428748a38846)) (q (w 0x22c61dc857e915b 0x233e2a88b190a8d 0x252a369c6d30a81 0x1b246dc22b05d2) (w 0xd9c28648fd8322 0xee426f832b1207 0x2416246854d0aa2 0x256c286892f135d))) (q (q (w 0x219c5068ae306ce 0x8ac4f28905070e 0x2642484c41d0446 0x1bd43b785a50956) (w 0x18fc3fe82e305d2 0x2424129894d1296 0x115c0da840d04da 0x22401280270e62)) (q (w 0x1fcc03783450006 0xc044ae84b90fda 0x242625d806d11fa 0x1ff417484ab0edd) (w 0x2412485c94d1296 0xee426f832b067e 0x8ac4f2854d0aa2 0x1cc424681b51216))))))))) (q (q (q (q (q (q (q (q (w 0x1e940428051009e 0x1bc1a2841d0846 0x23f425c87ed0fe6 0x241648484bb00da) (w 0x242e4af84610ea1 0x7b44698977055e 0x257425d84b90fda 0x1e940428731120a)) (q (w 0xc0448486c70846 0x1fcc037834500da 0x23f425c84bb0fda 0x1d2a47ec06d0326) (w 0x143a482c753022e 0x24bc37189098686 0x1bc46a81d5039e 0x24360368091011e))) (q (q (w 0x1c320c9c19300d9 0x2434158891588c2 0x2354046800f036a 0x1e7c036808f0122) (w 0x1b447e8091011e 0x244047874b0602 0x203246ac06d11fa 0x19745d486f312a2)) (q (w 0x238c497830d100a 0x24863e588031016 0x1bcc403871d0b4d 0x253432e82230456) (w 0x2334562471d95e6 0x9b4490871d101a 0x2e5c2478435081a 0x1f2c401806f07aa)))) (q (q (q (w 0x2e5c4df83d68e3b 0x201c46d87709243 0x248423f838d174a 0xf5a46dc0c91006) (w 0x248618f83810c9a 0x203417484ab0ee1 0x201c115894d1296 0x248e247848b071a)) (q (w 0x1d4c38e892111b5 0x200c39981b51246 0x23540a8830116f2 0x23c03784b9068a) (w 0x64c03688fd011a 0x8ac1148a568e3b 0x1bcc13682530b4e 0x10340fa865d10d2))) (q (q (w 0x248c469892f061a 0x1ccc3e581b10cb2 0xc045bc87a70fbe 0x12e41a280b702a2) (w 0x1b447e808d00de 0x64e38e81250326 0xc043cf82af1219 0x6c40368091011e)) (q (w 0x24438e8193001e 0x1b447e808f011a 0x6c648a874a8327 0x24f238ec2af0562) (w 0x1e7c381871d035a 0x234e49e895c8e3b 0x235615782b11215 0x25743b781ad11a6))))) (q (q (q (q (w 0xc0425d871d16fe 0x6540a9814b0266 0x1c760368193068a 0xa4c1fb85350b9d) (w 0x2b1407187b903c2 0x8419e813108c6 0xeac5624021868e 0x196401083dd07be)) (q (w 0x25bc0a582a911c6 0x6540a988b91006 0xc0425c87cb068a 0x1dc40d6893d00da) (w 0x4cc0a5871d0f96 0xd1403681950602 0x2212010c1930972 0x201432e850f0da2))) (q (q (w 0x1ac417481f70612 0x201c1b681a70456 0x25bc1a283df071a 0x1962071c1930972) (w 0x7dc32041a78972 0x224a320c9ff100a 0x122c21c817105c6 0x8ac3208acb0656)) (q (w 0x24841c681b3100e 0x1dc40a583dd07be 0xac3a981a701c6 0xd14036810b0052) (w 0x200c4b780e50326 0xd6432640e38972 0x54c0d3c3df07b6 0x38c3e54641871e)))) (q (q (q (w 0x200c32088b90236 0x12e41a2806d12de 0x192a071c0210326 0xabc115829f09b6) (w 0x1b8c387879f03ee 0xf7c287836d071a 0x46e32081cf03aa 0x6cc3588acb0e05)) (q (w 0x1b8c0fb818f0916 0x46c1a1833908aa 0x12e4087890501ca 0x474320811f0f3e) (w 0x54c476848e8237 0x56408d418f871e 0x160a08dc11d031e 0x1d440acc1b304da))) (q (q (w 0x47c087811b12ba 0x1b401080e501c6 0x860c984bb068a 0x1dc417584ab1019) (w 0x6cc136857d09ae 0x3343e587530916 0x6540728117020a 0x64c01081510602)) (q (w 0x8625c834500da 0x169a071c3430dd9 0x2d5422b411b881a 0x7e40f88940831f) (w 0x840c4806c8327 0x179c1dc84b2868b 0x1421444558bd2 0x153226bc9c910be)))))) (q (q (q (q (q (w 0x62c010457d8aa6 0x1afa320c06d0b07 0x69a325c021032e 0x108c5c1874b071e) (w 0x19663aa87590d8e 0x20aa358cb2b034d 0x118440c46bf922e 0xac432c86bf0d62)) (q (w 0x62c32582a9055e 0x12dc1a2802100da 0x108c1c7879e8c97 0x19043638b83034e) (w 0x12dc32587d10f9a 0x190603683450602 0x2ad2325c64704a1 0x137419586e3039e))) (q (q (w 0x108c1c68381071e 0x2e0c36381a7083a 0x13b4586881e8cb3 0x62c32c46b189d6) (w 0x1b41a280210d62 0xe4426e418b8c82 0x474376811711de 0x1c241a1806d0602)) (q (w 0xd16320818b1356 0xf741a288b5141d 0x62c4d583430e12 0x283a0c5c6410d62) (w 0xd161a187090cae 0x250231ec63d04a1 0x150a320c31509c6 0x163c413465786da)))) (q (q (q (w 0x1b1c1e984ed09de 0x1fca32cc48f08ae 0x230458046bf8976 0x1644af823d0462) (w 0xee41dd89310b26 0x2b2c195896111fe 0x1afc4b1819711ca 0xc044ae80210312)) (q (w 0x163a38ec06d0922 0x29c0e1489386ce 0x1ff455b84ab0462 0x2b8c3a8895b144a) (w 0x1244180895d10ce 0x9142a9831f0976 0x1c7444983670b2a 0x98c246848f083a))) (q (q (w 0x1afc03680210312 0xa6a053c18b12c6 0xc340f6865d0c92 0x1d441b482af005e) (w 0x70e18f834110ce 0x2aa4434870b13c9 0x26bc26f865d03ee 0x24c44af88c115e6)) (q (w 0x2b2c195896111fe 0x29c4ce81c311ca 0x65c25d87f904da 0x1234248830112ba) (w 0x624131848f083a 0x258c35f806d0042 0xe243d240a78316 0x143c54783490656))))) (q (q (q (q (w 0x258c0f681f7135e 0x235414d41c38d7e 0x1bcc2d384d90386 0x6dc3b741c38c92) (w 0xc2c15782e90ea2 0x70c32e8231861a 0x29c25d87f904da 0x1034180895d032e)) (q (w 0x62435f86c7083a 0x62c4b1806d0042 0x70e0cb8230814f 0x8ac2a9854913c9) (w 0xfcc16d85870446 0x6ec3b7873105d2 0x12ec010806d036e 0x239436089e48463))) (q (q (w 0xe242a9848d0a8e 0xd2419585850f4a 0x14242878ab50a22 0xa6c0f681f7135e) (w 0x13641188751055e 0x194c379891b0b4e 0x70c32e86630c92 0xc044ae84bb04da)) (q (w 0x1afc363841d081a 0x29c4b180210312 0x228a053c18b00da 0x258c03680a702a2) (w 0x1b42c1818b0d7e 0x94013850e814f 0x70e1b3832a8317 0x8c618f83611689)))) (q (q (q (w 0x29a131c6f50b4d 0x29e010806d031a 0x25c41a0c57d0b0d 0x198c11188071236) (w 0x65c579894d0c0e 0xfcc25c80a70042 0x32414980e08afb 0x248c2f68175086e)) (q (w 0x6dc255855300b6 0x1dc42a0809b0296 0xb8c174899b0c2a 0x94c4a5863f0c8a) (w 0xdb41c688070456 0x12ac246405b832e 0xd04403409b8296 0x198c111822b1236))) (q (q (w 0x1dc417487b11296 0x15f4406805b0136 0x25bc010819700da 0xfcc25c80a7113a) (w 0x123421a842680b7 0x154c1f085868683 0x25c42a683db0afb 0x88c115891b100e)) (q (w 0xba4185894b0cc6 0x29c4b78021032e 0x1ccc04681b90ee2 0x25bc010806d00b6) (w 0x48a02dc4b9014e 0x28b2091c0030012 0x201c4b8854d0afa 0x246c16f82230456))))))) (q (q (q (q (q (q (w 0xc2c32e86630ca6 0x5443b888b905d2 0x65c099814b02a6 0x8425c889d12de) (w 0x69a2bec0a700da 0x29c44e896f12e2 0x144428588048b07 0x16240f684d909ea)) (q (w 0x1b4448d82510a86 0x142e32e866310d2 0xba43b881b90815 0xf841e9850b0616) (w 0x201c1158581032e 0x16c037857d0b06 0x1b401084b91006 0x102e053896f06da))) (q (q (w 0x24945d484211171 0x1ccc24581af100a 0x6dc0dc84ab0ea6 0xba41758771101a) (w 0x6be18087cb1006 0x2fc13385590c81 0x150c00a81ef007a 0x94416f82db0a82)) (q (w 0x197443486530da2 0xc043e581af0616 0xdb41c7840b07ba 0x22744b78197034e) (w 0x160c403822b0f4e 0x200c02d806f0afa 0x29c03680210972 0x2fe1a0848e80b7)))) (q (q (q (w 0x16c05384b91011 0x65c4a982da80b7 0x32452541af84da 0x122c2f5899f0aea) (w 0x1dc40dc84ab0bd2 0xb8c17582e9101a 0xcf44d041af835e 0x201c11581ae84cf)) (q (w 0x69c2c18381071e 0x25bc02d88030f96 0x840c4818d0602 0x12e4053889d00da) (w 0x16e29385088043 0x1eb2036c1ed04a1 0x240a053c1050216 0x136c40a41898676))) (q (q (w 0x17dc31c81fc831b 0xd061ad834e835f 0x163a1a7c4db0b45 0xebc2a8440b8a62) (w 0x20439544b98a92 0x1c4398450b80e6 0x18a2285c50b0f12 0x2e7426a457d8102)) (q (w 0x4d43b7458387d2 0x4d43bd46078f12 0xfa41e646158f2e 0x19264d286328c7f) (w 0x12044e846bf85d6 0x1c00586b88903 0x1b063c8800d0f22 0x16442ca83b51275))))) (q (q (q (q (w 0x1bce55a834a8da3 0x16e62dc89ad0b75 0x1c761f583f30ff1 0x1dfe24b84990efd) (w 0x16423d8c4dd0a11 0xdcc1e648938ad2 0x228e013818e913b 0x1dfc3b9849f1035)) (q (w 0x22d626d87d28eff 0x1e522bdc3b90af5 0x15ec2f448c18aaa 0x15343ca457b8bce) (w 0x94c1e6822306e6 0x239425948d380e6 0x11062208a850766 0x16f42e78367148d))) (q (q (w 0x23560a7848c8967 0xbec2f348db8726 0x101c18f840891db 0x10262898584880f) (w 0x23be12c825b0d81 0x16542ba820f0d81 0x29d44c048fd8b1e 0x11042f549038ad2)) (q (w 0x149c2c844418bce 0x23d455988d29217 0x134c35b86ab0c8e 0x841f0850b036a) (w 0x100c39583fb0f12 0x234e2ba85eb0922 0x12ac3b281ab10e5 0x17ac24888d30f1a)))) (q (q (q (w 0x1cac01083e10aea 0x90c54d41ab8806 0x21d20d5c5750356 0x23d61f088d38042) (w 0xbec3b2872b0352 0x1e442ba81ab0882 0x243624c89f68353 0x1aba48ac05502a9)) (q (w 0x16a43cc85910a22 0x1e3453984a30bca 0x8419581ad1502 0x90c3b281a90802) (w 0xf840d5844105f6 0x169a0d4c5750f22 0x2cfc26841ab8dee 0x2b1415487470366))) (q (q (w 0x16d43c880210b9e 0x14cc5a049218922 0x163a491c791137e 0x26fc49185cf0bc2) (w 0x29622f0c5330f22 0x179a491c2af0366 0xcc4464492f8ad2 0xc2427c82270576)) (q (w 0x266c32e86c50a7e 0x18342f889f7074a 0x1d940d288751442 0x17a417182f9120e) (w 0xcac3c587470856 0x154c2b98ae3158a 0x1e1c3c087910bca 0x8413b85110f1e)))))) (q (q (q (q (q (w 0x17244c087950a62 0x1d92498c5270f26 0x2394542878d1502 0x14c436080211262) (w 0x2482498c7910a66 0x1e444df858f0ae6 0x24842f086c09243 0x266c29f45e19262)) (q (w 0x84483822b1442 0x23f428485530f26 0x22cc3ca84dd0b1e 0x840da88be91fb) (w 0xf843c8844105c6 0x23bc2c6872b06c2 0x2b64184458d91fa 0x6cc26a86b70cce))) (q (q (w 0x842d985e905c6 0x15cc562832b0e8e 0xf843c8858d0b22 0x178449888fd06c2) (w 0x17a414585ce8b1b 0x24c42f0858d0b6a 0x1786201832a8b1b 0x14e245fc4a70bc9)) (q (w 0x23f62e6821d06ce 0x1e32490c22b0a7d 0x12442f54931892e 0x24de1c683da926b) (w 0x24ee54282fb0bdd 0x21ee26d887b0be1 0x1e2a49ec3731079 0x14cc368495d822a)))) (q (q (q (w 0xc8c19484688da3 0x68c0da872a92bf 0x258e2b685ea92c3 0xcaa4b7c3ab1721) (w 0xed44e345b78b6e 0xd844df84410bd2 0x414085879e92e3 0x19417e85ea92ef)) (q (w 0x344240497b877a 0x43608689768903 0x1da24bbc4c31491 0xfec2054769801a) (w 0x260e25f8b6092fb 0x227a392c4eb0e49 0x130455f489f8986 0x26362638adc930b))) (q (q (w 0x2cba4c9c36116cd 0x12f444b44c7898e 0x19060e68640897b 0x1c8a4cec3111635) (w 0x79c49d47238982 0x1b460ef86d09277 0x281a3dcc31f0f71 0x71c0c949a189ca)) (q (w 0x1ebe27287ae8327 0x1a4a4bdc06712f5 0x12fc5b24693896e 0x18fe25d863e934b) (w 0x160a4d4c4b71501 0x13044fd45838976 0xeee1dd897a9357 0x1c62396c4bf0e59))))) (q (q (q (q (w 0x8c53c497b85d2 0xc0028154935b 0x26be15d85fa82ab 0x122a4ddc5ab0fb5) (w 0x8ec46449cb8922 0x276628987d693a3 0x69a4f2c4db09f5 0xccc27e49f1871a)) (q (w 0x27fe1d5839493f7 0x281e27684ef0b21 0x28963fe8333106d 0x14e62848ab50a71) (w 0x210a517c59909f1 0x8ba523c8370a26 0x29262a4854700ae 0x292e2fd866d1525))) (q (q (w 0x99a291caab0a45 0xa442e74a578122 0x152425c857e8523 0x1bce379850e94eb) (w 0x29e600183910be9 0x265a540c3730a85 0x1d1a549c58f077a 0x104c2d0495d92ba)) (q (w 0x15d42dc8b0a9557 0x2c00681d49567 0x73a55dc4eb000e 0x16ac4204abf801a) (w 0x2b761b6847a95b3 0x2c062fb861901fd 0x1b9e4da86e7136d 0x138627084810bd1)))) (q (q (q (w 0x26d622b835b1379 0x24a24dbc40d1395 0xccc3c447138e26 0x2c1e2de85ce9397) (w 0x2aea4d0c9a10b85 0x2412585c2c3058e 0x1d2a58cc445023a 0x1c3ac800b001a)) (q (w 0x28042f44b1b8eb2 0x2c003870e9403 0x742594c823001a 0x1e92595c00d000e) (w 0x1fcc006800b000e 0x1fd40fb87c88fe7 0x2d0609a8772965f 0x1b4e11586d31149))) (q (q (w 0x204a5a2c52715a5 0x5045a04b6189b6 0x2d9611587d49683 0x5dc0b8804900d5) (w 0x1f5444e87c880d7 0x2d9e0fb84ca913b 0x2dc62a9836d0a81 0x20d25bcc64b0c65)) (q (w 0x16525bfc7d903ee 0x13243124b8187fe 0xccc04083d08c4b 0x94401f82369723) (w 0x21142c24b9d84aa 0x2ebe13582a0974b 0xef42bf4bb18172 0x82414081d6877b)))))))) (q (q (q (q (q (q (q (w 0x194258428189d2 0x1afa5d9c17102da 0x12ac2f44bb584da 0x2ede40687ff0ee2) (w 0x22943ea81f71061 0x85c12f4bb984aa 0x2bc10c825e9777 0xac452c4bbd8162)) (q (w 0x2f0619983ce977f 0x2f0e0a080710305 0x2a325e2c49b0ce5 0xbcc17a4bc7857e) (w 0xbd62d5887c85e7 0x2f2624e849b0ce9 0x7f25e2c49d1789 0x2f2e1288253002a))) (q (q (w 0xc3417382e51719 0x18dc5e54b8d8616 0x10c44354bcd8bf6 0x191c31b89f71796) (w 0xb9c31986750bf6 0xae4185822b171a 0x1fb231bc30d057a 0x2f2e1f083e913da)) (q (w 0x1592492c08b1249 0x1b5c29f45658752 0x2f461c68b96979f 0xf6a5e9c38d1459) (w 0x17ca5eac087071e 0x149c2e74bd7827a 0x158e316856297b3 0x17ca5b7cb6f0c65)))) (q (q (q (w 0x2a6c5424bdb81ee 0x24d25eec5750bd6 0x22f42c384d30aa6 0x24d633186651236) (w 0x26025efc42f0b61 0x5145154be18b52 0x2f9613686b497c7 0x2f9e01089f51019)) (q (w 0x2ed6403822b1769 0x2f9e40588e317cd 0x1ffc3b8838d154d 0x2a9e2488497093e) (w 0x9441118b150a99 0x154c4fb81b30ea6 0xbac4018aa70bbe 0x183438886330c8e))) (q (q (w 0x13fc1aa8524954f 0x2ec435a452589f6 0x2c56319865104d6 0x8a4112807f1281) (w 0x94412a82ad0556 0x2c5431986470f6a 0x2a9c3f682eb03ee 0x7dc3d388010fbe)) (q (w 0x1c2c4034aa7900a 0x7dc3198647154e 0x2af44064aa7900a 0x23442e8ac49763) (w 0x1ccc0d987531006 0x10045284be9836a 0x200c4048ac50ad6 0x133c24b837e97d7))))) (q (q (q (q (w 0x1804291868106aa 0x16242c385610abe 0xab41558beb07d2 0x16fc3d388010f6a) (w 0x225c45e868709e6 0x1fb429d860d0dca 0x1ccc0d9875317d2 0x20345538bb1036a)) (q (w 0x845f3880d176a 0xcaa1aac3030f96 0xdfe2c989190772 0xace15981ef0535) (w 0x157e12b817f0541 0x17ec2b0c13917ad 0x2a9e0788bda8f6b 0x2d9a324c22b0c91))) (q (q (w 0x9525d8c6330ca2 0x8940eb85fd0026 0x9b416d82a10452 0x19445b382ad0556) (w 0x18cc58a88c50c8e 0x1e9c40087df1442 0x2c563e581f70042 0x843198667060d)) (q (w 0x2f5e0d1878a976b 0x25925edc8e31769 0x2f7c2d34be78b66 0x1c040f58bdf8b46) (w 0x2fa62fd86010cda 0x2fb61568beb8556 0x199c16d8225060e 0x288431988c50dea)))) (q (q (q (w 0x1e9c400826d0c92 0x841aa85d10f96 0x2c5658a8bdb0b7e 0x106c2fe822917c5) (w 0x168c2d385ad017a 0x1a3e3478a210dea 0x2e408081b314a5 0x7ac1158a2b0ac2)) (q (w 0x17ec30e866d0d1e 0x132c15981f503ae 0x18cc33486670ca2 0x20043ef8bb104da) (w 0xb9c01087cb0f4e 0x238c4058b1505ca 0x2edc21888c28c3b 0x2f42d285a90b62))) (q (q (w 0x8a416b80130bfa 0x180412882550e02 0xa84156830503ae 0x191c328826d0996) (w 0x7dc51086330dea 0x17443d388010fbe 0xb9417382e30042 0x2fb2347c5bf05d2)) (q (w 0x9b4173829b0e16 0x150425589a28537 0x1c2e0a280450ffe 0x50c0608b5b176d) (w 0x8ac515870b0bfa 0x19b43808bdf03d6 0x7bc0eb85fb0c02 0x191c328829b03ea)))))) (q (q (q (q (q (w 0x2884319899b0dea 0x20043ef868f04da 0xb8c01085d10f4e 0xba43b882e505ce) (w 0x1f2c58a861d0b7e 0x1d42fe429b86aa 0x894128435580f6 0x1a3e2b485928c3b)) (q (w 0x69a1bfc43b06fd 0x1c2e2a8896d00a6 0x1f2e01081a31579 0x1f2c471c3010f15) (w 0x189a3e5c80d0536 0x1532161c2c3058e 0x2b82163c23d048a 0x15de2c985950aee))) (q (q (w 0x15dc2f0c4010bc1 0x203611582da8aef 0x1ccc12d82590c4d 0x2c24a5c94b00e6) (w 0x8438c49a380c6 0x238a58ac2eb15c3 0xaf444848e38346 0xc3420483ed16b7)) (q (w 0x1b9445382e705ca 0x2ec630687190cba 0x1a6c16f8a4108f5 0xba4185865d0ca6) (w 0x2a143ff89e30ee2 0x194e248880311ca 0x2b824f1c403134d 0x2c9c3e54a4185c6)))) (q (q (q (w 0x174429d8bb0964f 0x202c40288010f4e 0x843e58b271012 0x2bec21684d09763) (w 0x1af433a81eb0b5a 0x229c5c683ed07de 0x13cc306865d0d56 0x14ec59388091762)) (q (w 0x843d388010fbe 0x2a242b34b279016 0xb9c17282bd1513 0x183432e8719061a) (w 0x136c49085430746 0x17443d388010b02 0x266c402822b1016 0x18da5c6c0211442))) (q (q (w 0x202445383ed07de 0x183432e8705171a 0xa543d388010fbe 0x201c40580210536) (w 0x2e361d185668c6f 0xb9418682bd1799 0x1c6432e864705ce 0x1e9c400860d0c66)) (q (w 0x202c010829b052a 0x18dc40384f30456 0x2f7231bc7cb164e 0xba41178771047a) (w 0x151c38c805705c6 0x15a440184df12f2 0xe8c0f88a88964f 0x2344490854304a2))))) (q (q (q (q (w 0x136c51085f11336 0x200438c82e705ca 0x8ac2c085d10f4e 0x2c9e4028b27100e) (w 0x252c111884f0a99 0x200c4b287ed05c6 0x252c1b084409297 0x22cc4498b6b0b66)) (q (w 0x149c57b88030ad2 0x1ec2449c29b164e 0x1974434825103da 0x201c293822b0616) (w 0x28f45f3893a8f63 0x189c2ba8a511532 0x1dc426e8a3b0a0e 0x2bdc44987b105d2))) (q (q (w 0x844018b270a4e 0x2f2c3ff47b18536 0x11a44fb849306b6 0x18042d98ac50cea) (w 0x144428b83ed0b9e 0x15b42c285150b0e 0x18343728a490aa6 0x1c6417382e509be)) (q (w 0x200c40087df0586 0x201414d80210f4e 0x15bc56b85ea9127 0x1ec440480211126) (w 0x17ac24884d09127 0x8040c484689277 0x173c31385b3158a 0x15b42c2851115ee)))) (q (q (q (w 0xfa43f6893b0aa6 0x199449a891b117a 0xb0c01088030cc6 0x198e1ad850c8313) (w 0x194c313852d0402 0xa6c2f385eb0b6a 0x80433184688fdb 0x173c31385b3158a)) (q (w 0xb0e161880315ee 0x24d61958a851365 0x1fb42b682c30a5a 0x62418582e90ee2) (w 0x626010829b1006 0x88c16b8add0a99 0x7b4323869b04a2 0x134428686b70d56))) (q (q (w 0x1dc425587ff06b6 0x194c29689e905d2 0x6242b785eb0922 0x20240108a411126) (w 0x6263e586370f62 0xb0e137870117bd 0x82402081930c02 0xc342a188a504a2)) (q (w 0x19744cd86f511a2 0x136c3068a210be2 0x8ac3d388010fbe 0x201438c82e705ca) (w 0x194e40385bf0ba2 0x189c2bdc5b50af5 0x299432984dd1476 0x189e010829b0f62))))))) (q (q (q (q (q (q (w 0x6f41c280c51171 0x1a439983e1077e 0xcac4f584d5150a 0x16cc1ad8ae908d2) (w 0x197418682a90b9e 0x9443228869117a 0x142428381ed0406 0x202414d80211006)) (q (w 0x14b454346458f62 0x24d2322c8030c8a 0x190c12881ed156a 0x1dc426e86450af2) (w 0x194c313871905d2 0x624403822b14ca 0x1f2c01088030c6e 0x189e4f18a868313))) (q (q (w 0x136c510899b0a85 0xa6c47181888c6f 0xa6e040889e8313 0x29c2322c3731331) (w 0x2292329c4dd15ce 0x94a32ac22b0caa 0xac43b5469b80e6 0x210c24b88188e67)) (q (w 0x1e9e196850c8ee3 0x18ca3d8c52b1701 0x1bbc39042b5856a 0x125c2ee46ef81f6) (w 0x15c62b8854c8f97 0x242a3f6c2ab0bf5 0x1cfa401c2490486 0x1c7638e873107d2)))) (q (q (q (w 0x173c21d836708d1 0x201e24b8a60900b 0xffc299825b0b29 0x256c5bd874c9127) (w 0x1e9e0f687a69173 0x1622471c00b1655 0xe845094887910e 0x23860fb88e0926b)) (q (w 0x1da249dc20f15a5 0x26924a5c25904b6 0x11c42244999865a 0x225c4fb8a5f0d32) (w 0x1d0c24b87349367 0x2a661d9840494c3 0x2102498c9310f35 0x1b6a17bc77b05ee))) (q (q (w 0x50452f4add8be6 0x2cae30484bc964f 0x2cac0c182d70569 0x13a427285c2856b) (w 0xaf417381d69657 0x1f325bdc6730572 0x19aa3ffc7ff01f6 0xe9c5374b818276)) (q (w 0x268a537c5d90bba 0xe7c23d49a384b2 0x125451088730d3a 0x2ec60318172873f) (w 0x5725dbc2f31791 0x268a5e5c003000a 0x1940b749a387fe 0x2ec617d8bb097b7))))) (q (q (q (q (w 0x2b25eec0df02dd 0x3740984be380de 0x37417c817097db 0x53c0a687a497df) (w 0x2fce115883a97e3 0x143215ac1a30569 0x18640814bf58692 0xad604082b48c33)) (q (w 0x94a3d8c25b0f61 0xdbc23c4bf7844a 0x6d4394436f88f6 0x7dc4fd4bf9835a) (w 0x2fee15885c693f7 0x1df25fec9bf02dd 0xac43fd47338e66 0x14bc2e74bff8f92))) (q (q (w 0x12ac2f54c01859a 0x1c00686fa9807 0x6b43b74c058016 0x9b420985a6980f) (w 0x25ee0d6897a9813 0x203c3d587e11191 0x302e24986749193 0x205200fc213003d)) (q (w 0x5ba109c83d092e 0x17f2606c2ff048e 0x19aa607c143028a 0xe7c33a4c11881e) (w 0x1ec0be817f0bfe 0x2f45804c1380ea 0x290a580c44b088e 0x15cc5284a438456)))) (q (q (q (w 0x260c0bd8478982b 0xde423e417b8826 0x8f44714c17827e 0x26144184c198436) (w 0x6843944c1b8fee 0x8ac41c47298336 0x307e44f879a983b 0x1ca63948bad0e55)) (q (w 0x17a25d6c4ef1491 0x6cc3af4805900a 0x68c0d987469843 0x1d5414d87469847) (w 0x3b44d94c258ea2 0x2c00387ac9367 0x209c6024c27801a 0x147c0e381ae980b))) (q (q (w 0x205a0d7c58904aa 0x20446134c298536 0x1dbc24f87fc984f 0x30b61c688ce9857) (w 0x215a617c5691491 0x29e2618c98311be 0x307c40d4c3392da 0x30d60a0881a983f)) (q (w 0x75261bc32508d5 0x122261cc1190242 0x27d44204c3b829e 0x160e0408582987b) (w 0x30fe1a186b11101 0x30fa620c22b1079 0x13b42834c3f89e6 0x2fcc575877c9887)))))) (q (q (q (q (q (w 0x2c0038abe95d7 0x24e63068938957f 0x1fba54aca951389 0x6040408c458282) (w 0xd6c2354c47830a 0x144c49c446b88ae 0x312e1a188829893 0x6ba626c3e90ea1)) (q (w 0x144c4ba41af8032 0x221e289888692eb 0x95409e8139035d 0x1c41f986290306) (w 0x25d444b86090342 0x183431986e50c8e 0x6be0c98b788343 0x14224bac4db139d))) (q (q (w 0x15424e7c2010436 0x22641294c4f83a2 0xe1c5338ab89133 0xd9401c4c51864a) (w 0xef21b2c0ad0162 0x43c58c424b8496 0xa060e38280877b 0x305a58cc4c51781)) (q (w 0x13145c84bc18986 0x12ee25d8a1c898b 0x2aca291c4e50a45 0x139c5364a1d83ca) (w 0x158e273856294db 0x2a222b2c4e70ac9 0x72c49f4a8989ce 0x15de0f38576927f)))) (q (q (q (w 0x12ca264c4c90af9 0x12fc0bd44b3922e 0x12fe49b8b4a82f7 0x2f0a2bec4b71219) (w 0x281c1bf44c38986 0x15de12c857686ff 0x314225bc4b7100d 0x13041b748079552)) (q (w 0x66e0cd857c86df 0x109c21a8325072d 0x26943ef43978e36 0x102440b44c1861e) (w 0x90612088e28afb 0x23942f48ac10b6d 0x4dc3bc471b83d2 0x103c13487ae8fbf))) (q (q (w 0x2bec2d1855b0aba 0x1b5c2d584db1242 0x156e38f86f70be2 0x150a471c9cb0f25) (w 0x27d4523459f8b3e 0x92453a490d9272 0x1ddc09b8812926f 0x24364868c3c9397)) (q (w 0xb7227ac4f516f1 0x20432a4ab3826a 0x204c2be88188cab 0x1e6443e87928afb) (w 0x22943ca4b4b8f2e 0x29d60e88a749723 0xbd63c982f50f35 0x27dc5e482f30e31))))) (q (q (q (q (w 0x21f42d6867285e7 0xfb41f782e703ae 0x1c643e187eb106e 0xbd25e1cabd10ea) (w 0xbd65e181a30602 0x68c5e1c3010f2d 0x170c28c82f3182f 0x1f9c420883315b2)) (q (w 0xaf415c82f50f76 0x1834382890d1656 0x243615482a685eb 0x2ab624b8aad0f95) (w 0x2c7a56cc08714f1 0x1ec5c04c3d829e 0x297c2d6849507de 0x21f44fb88750c52))) (q (q (w 0x1d543a787490eae 0x31462a985ec9703 0x66c4094c538812 0xcaa62ac7930eee) (w 0x314a62bc339119a 0x27dc37285a90922 0x314e171860d10fa 0x1d1a31ec63d0615)) (q (w 0x296e52d82bf1702 0x2e063c98b271025 0x314c38c4a5b94b6 0x17fc1f78c0a98a7) (w 0x39c605c4d509a2 0x1745d88bbc98b3 0xfb462c4c5b837a 0xc3433288bd0e0e)))) (q (q (q (w 0x1e4c40982bf01d2 0x1ecc3f1881d0eb6 0x296e01d8a5b18a6 0x2cd2359c6b30b11) (w 0x139c4e84b35810e 0x212c42682bd0572 0x1b0c186840907da 0x1c6432e86e5114e)) (q (w 0x212e289860d0e3e 0xf843fa808718b5 0x21d4563873b0922 0x6863f181a113ee) (w 0x2ef401b8a851761 0x6843bb49d1815e 0x314c3c988131352 0xbd4180829514b6))) (q (q (w 0x12ac48089e88343 0x160c3fa49a98922 0x26a4246836d071e 0xc040d08c530f26) (w 0x2f7419541a185ea 0x27441fe83f9150a 0x1e4a2c1c05d010e 0x160c3c483e9110e)) (q (w 0x308c4b087650f22 0x65c0d681a30602 0x302a0d0c2f50342 0x182444f807b00ea) (w 0x183444b839f0d56 0x9d18282 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,515043509127709532471063355532),(15,15436406921),(16,95),(45,1121528813870399654),(53,544755279439118145865691332752),(54,20268245034),(77,1139531115805270173),(83,8043496572600890507354),(95,986405979695562898),(98,8117414157133615882380),(113,8523413693780991590534),(134,716156463526002742),(141,203423811911730),(145,963870386017198219),(170,86871888846983),(171,119857371906203),(172,3691192342),(189,104584701383993040281280543),(196,1753174),(197,127008760782983),(198,1053962166485147738),(199,981902929555538066),(201,255045873673483131460744527882),(205,6107160605),(208,5030631862444458077473791934341214),(211,8412701699742960402574),(212,9335137983717805637662),(213,231453774987314),(215,2089335805596171095094434671509514),(216,7932757553115999174680),(225,128108407193804),(226,80273610948643),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,194620672491619),(254,10847144912192706764806),(258,100066833784966),(259,126455112851590),(261,7302553858654636807934968194465862),(265,1135035763588415581),(271,70427603630808318149271692),(272,70124486732194071539032209),(279,11544125578),(280,1053962174002225353),(281,15704875146),(283,16616688737389691836617105506075492358),(288,1067478468093370536),(293,138554573168781),(304,16107577488),(305,229254751731762),(307,1085481323139809415),(313,12215287987),(314,12081062034),(318,112443752373287389384835154),(320,1819518574713471015),(328,1121523863249158325),(333,1288079526508888095),(345,1396182408629731369),(346,51682348605471),(353,123324084749819051956928531),(355,129206173704365),(377,309515236435147615771283439648),(378,76171477301772564632117342),(379,1135039057962598461),(398,14794739153262386675778),(410,12027664488512367419398),(411,12027736546106405347334),(416,126458200121478),(418,8523422700980246069390),(422,8486470663288824971398),(423,1666395640982986802),(426,14942159955973921456143),(431,62871485144761566481203340),(433,32988167667738),(434,435805674616520401644369838214),(437,139102986313901),(439,7017961338679986557122570189225990),(445,12175256455500821782538),(446,12175328513094859710474),(447,132505983910064),(459,70730241085243671794827402),(463,423388397919535130),(477,1139523417747366029),(478,968361341193633816),(485,62871706699349633019265160),(492,7933036814230610911367),(515,131955422773392),(516,1657391190910009447),(517,1121528814205796553),(525,12470404365078758055954),(544,9335115476167445512380),(554,9335151499467107565724),(565,9150553451042148909206),(576,14832787611),(577,9335079442422691332250),(601,76171514195260712118812839),(603,68727262109756),(604,129207784546474),(605,193519348686880),(606,3506207),(607,7261726632732959085979889155498082),(608,188030850392131),(609,1288079523354763281),(610,12322888959833657655327),(611,10551929453568162258958),(612,43432857034774),(613,170428060852262),(619,981902930159517831),(622,1917155),(623,1884387),(624,9335169510015715664027),(634,472934592367280170),(642,15235342503),(645,113260302041103),(650,1657386792527913033),(656,113652309244507547402813512),(657,297137347494716228791800496162),(658,891425031574052344718489354278),(666,1080992019110232232),(667,5111781311226121239412233716981960),(668,9150666051479267508390),(679,1062978719843696715),(685,2535600814288605819889185932722210),(687,767614100285683726121861111835),(688,14351864145615215878150),(689,277331515939561726010775109666),(690,307042076882487431396084695084),(691,13429788193594314162220),(696,1058458625931321514),(699,1121528812594897041),(701,76473745650166568704188588),(702,111230326070596813047300186),(703,1135039063399170220),(705,42041703709566066610448361436684099723),(710,9335174030106943537182),(718,11437508292489815449622),(719,13355924640160543039530),(728,13724936103172250435636),(731,9335156008563756302517),(732,1117027413601517748),(733,136355885252788),(734,16913440948),(745,1247046469598402444111371694853481335094474440399318722874562088394824),(752,1085492868750647441),(760,3473502),(761,14351864145614343323654),(762,8486466158039661658246),(763,14499438098204019736582),(764,14647012050793696149510),(765,14315123789751604543522),(766,14942159955973048975366),(767,15089733908562725388294),(768,15089887040847405711394),(769,4612231005665520746528),(770,3449143),(771,927828395126538267),(772,3514655),(773,3547451),(774,3383390),(775,3186959),(777,3318031),(778,1080950782457413659),(779,3186967),(780,118477903405421912725274630),(782,20267245606),(783,3383583),(785,2547999),(786,23879015370781403396653070),(787,626470506366937860168507170961),(788,423355959239426062),(789,14499591230488700059682),(790,14647165183078376472610),(791,14794739135668052885538),(792,14499591248083033849922),(793,3539038),(794,229255959691314),(795,481941791286313002),(798,32988167716896),(799,1504264403250921486),(800,29922832695026112912244742),(801,2482270),(802,1630362445917413455),(803,3547439),(804,58830180810802),(805,29058482214),(806,8412701700842472407194),(807,1121523862913573010),(808,3547447),(809,5132066196407620030196673905549516),(810,481928594864726042),(811,1630414672719790122),(812,66196621669722373959630960),(813,80273610948675),(815,14020088509751536091181),(817,127558852616358),(819,3547457),(820,423369154989801494),(821,2028448957264014187361744988487686),(822,3187043),(823,2515266406971510306941989988876316),(824,3187015),(825,14942313105852063088706),(826,15052993570294320398402),(827,3219805),(830,3187019),(833,3023183),(834,3481935),(835,3514703),(839,1139543212648169648),(841,2150187985563742832928427178475552),(843,3449175),(844,3514711),(845,166031557738513),(846,3416411),(847,3514715),(849,3252597),(850,111838108835818465202454612),(852,80273610948709),(854,136355549880497),(855,4464634540575400001568),(856,125908511481958),(857,508963938806399008),(858,51681073446938),(860,711649014735487006),(863,68725785378858),(864,810742502202261534),(865,3449191),(866,3481959),(867,8412701704141543784598),(872,9298280541963685331113),(873,59380809154574),(874,113812943978638),(875,3481963),(876,119856968712225),(881,1035908187906162790),(883,4612194984015327526972),(884,8043748777478558138458),(885,139104597278781),(886,1040455772025569414),(887,26296202859679909463449626),(889,8523413693231168536710),(890,3416435),(891,3449203),(893,1080944184179867760),(897,702641815480746012),(899,23622975519),(900,1040449725315760270),(901,71032804635591001771688075),(902,1116972981198831736),(903,1053922586415644778),(905,563016480183779388),(906,1855551773738893372),(908,6308724768),(909,76473708761173775380611253),(910,131955220938833),(911,3440734),(912,10551929453568162258970),(913,56630956449871),(914,129757607059595),(916,86871888756769),(918,15237947467412210933847),(921,1116992773615460380),(933,684627416971264024),(948,1026919683100868776),(952,1135043460169924701),(959,138553096110173),(961,175925618802717),(975,819735405792378934),(976,1085489020191482032),(978,927821796849270862),(979,127558851551271),(980,14315123807345938333762),(982,981864992377716826),(983,2454431560583041301546289728946210),(984,1085494517682217105),(986,2028404384168011861222356397809670),(988,8486488679886492393677),(990,626472622171585122908373622984),(992,70730683825120790760251596),(994,1135006073687965820),(997,1711436585662898236),(1007,1053928081825947675),(1014,117269494108169190139822114),(1017,927840490828922958),(1023,8043744286519219970071),(1025,1121528813870096557),(1026,76473745668169972097417368),(1027,9298217483321558614221),(1030,172630506700850),(1058,13429788191944845393964),(1059,1504246261309063238),(1060,1504264403250921542),(1061,36574175471425635196928032),(1062,196819561537571),(1063,125358554357963),(1064,113813011112078),(1065,1085481323207401670),(1066,68725785231389),(1067,1288079523354763286),(1068,10552654622726823018518),(1069,770202407363797126),(1070,1058459725644046478),(1071,968391031765778567),(1072,19260702752),(1073,3449209),(1074,3088705),(1075,125358755643545),(1076,3383599),(1077,1693419988130340967),(1078,3210093774389918253081),(1079,3088695),(1080,66528238878776),(1081,51683221176352),(1082,6308888608),(1083,1080990364070625361),(1084,1080950781651853342),(1085,481941791286280230),(1086,544999334170386526),(1087,1058466873409683663),(1088,9150666051479402201286),(1089,1026937277166174350),(1090,1630427866859126826),(1091,544997684231782480),(1092,1026937277300465809),(1093,3547423),(1094,129758144512043),(1095,166033168457770),(1096,2515288693821595256373964144181282),(1097,1121528812259319953),(1098,1080983767806247005),(1099,3506270),(1100,3468177054636011896846),(1101,131951865233469),(1102,6774904225824438227951665614864398),(1103,1288079523354763278),(1104,157236269932558),(1105,8043748772530420310151),(1106,20267753486),(1107,226505704210464),(1108,1396182408629731366),(1109,21475860536),(1110,1040455773166289031),(1111,139104596893867),(1112,1135039063399309484),(1113,1139543212648366288),(1114,1035927977034801206),(1115,3121505),(1116,136351656902713),(1117,55314591967526261657600136),(1118,3514721),(1119,1139544861982810317),(1120,8633787863964255625246),(1121,414381199000338458),(1122,3416379),(1123,1134987379708313724),(1124,539769061058762446553242501160),(1125,1040449725382910154),(1126,1139531116141191322),(1127,129207784521866),(1128,3481903),(1129,655392),(1130,990912328102027403),(1131,68727597367328),(1132,20871315488),(1133,1058466873409249419),(1134,16980418780),(1135,2810143),(1136,56631157514254),(1137,8486430102296889712670),(1138,1139536064883155144),(1139,170427993604118),(1140,3416445),(1141,16980418748),(1142,1139544861982433437),(1143,8892141388778314014750),(1144,12212194965348715659298),(1145,172627352543258),(1146,1712160),(1147,2892111),(1148,9298280537558256320614),(1149,1139543210634641553),(1150,16108036281),(1151,16912711741),(1152,126454307012669),(1153,1139543212648267957),(1154,48060409819999336426815512),(1155,1053929181136314398),(1156,1040455773166624934),(1157,1121528814205984944),(1158,824256599484973113),(1159,66196252509633430609363084),(1160,9334975834338937225364),(1161,132505111175335),(1162,914317596245057682),(1163,16711983288),(1164,16174882992),(1165,3481969),(1166,8634058125577939419334),(1167,129206173802669),(1168,199018853261410),(1169,6308683801),(1170,1040445877024596103),(1171,1414199009651957786),(1172,1711436585998450748),(1173,101716705247376),(1174,64987400504012844940984455),(1175,1139544862318485692),(1176,1135026963468754974),(1177,1035947773277192231),(1178,262471398731836522570574807046),(1179,76171182140359338062487722),(1180,66527433572408),(1181,8560329705972183736487),(1182,9298212923638247186507),(1183,247607957162471252242194317318),(1184,2028404384168011861222355525255174),(1185,206716306890808),(1186,1135043456143368222),(1187,166033436753934),(1188,1117021357562339383),(1189,8892357563211104788625),(1190,68722295570446),(1191,936862532081139847),(1192,1666400589724663858),(1193,21139783712),(1194,1630361895893024810),(1195,1396172513092231218),(1196,170428060852246),(1197,136349642858551),(1198,6752219982737719935000),(1199,15369683096),(1200,10604380193),(1201,1139539913106628796),(1202,1085492868750647503),(1203,1612345298024710199),(1204,129207784136843),(1205,1058466322848465038),(1206,129207784038539),(1207,129206643695786),(1208,139103523446972),(1209,175929981067296),(1210,916185046192899940987576344679),(1211,1558296054712582175),(1212,1139543212648317098),(1213,770077),(1214,1121528814205788361),(1215,96723400612530075793293344),(1216,1139544862318485724),(1217,188022595969046),(1218,1540287703517159503),(1219,203416228479031),(1220,9335079442422691348680),(1221,16645005492),(1222,1540278906014392339),(1223,13651730146204387655762),(1224,139102986403957),(1225,1139543211507310793),(1226,139104060407989),(1227,9298244509318241714380),(1228,188029843759191),(1229,3416427),(1230,262473514573395310948597170186),(1231,134704537428114),(1232,62476251402708055010567875212901515298),(1233,72845418363038630533013646),(1234,188022595969094),(1235,1085497268072218825),(1236,76473044588315122711904288),(1237,481935743771099215),(1238,118211594018951),(1239,117269494108167540872331289),(1240,1058466323049865370),(1241,3468397761254389964825),(1242,8412710711340798935190),(1243,120406858768467),(1244,114363102093451),(1245,1135007169776623670),(1246,125359158296776),(1247,15302631633),(1248,1085485721589465289),(1249,120410617782426),(1250,74962293209726508034818248),(1251,134705476894920),(1252,968389382498336903),(1253,1035947771532460059),(1254,125358554316999),(1255,1040455771018895529),(1256,2292159901633610199582489216016402),(1257,1058466323049431179),(1258,1914089222441615402),(1259,968388282986668167),(1260,8855256877040266960950),(1261,136905573728361),(1262,139104060407869),(1263,16980476117),(1264,120960977641674),(1265,1085497268072161425),(1266,1612347497450889254),(1267,117661570228358),(1268,51683221012512),(1269,1585329197549879313),(1270,1058466322915647686),(1271,118211594494102),(1272,8670996655768945770638),(1273,10551929440923711389721),(1274,68727597678648),(1275,6308986912),(1276,423388948615282714),(1277,13208337187767973437495),(1278,68725584314442),(1279,981899631557959818),(1280,139104597278893),(1281,8634067138824709456076),(1282,111838994239001606077628443),(1283,16175112368),(1284,1121528813870252208),(1285,175929980878873),(1286,564565645462391544464620978314),(1287,1040449725517127830),(1288,7674777888648898789520),(1289,262466865186225991416331452422),(1290,1139539913509396685),(1291,1139539913509298381),(1292,1657386792527921231),(1293,1085494518957400233),(1294,1139547061341356205),(1295,126455716831366),(1296,3407966),(1297,8389353504),(1298,9298194954321929101383),(1299,932356186828955787),(1300,11437373169657520209951),(1301,51680402292762),(1302,114363102478471),(1303,13208395735113958842438),(1304,1950088878576943126),(1305,8486466158589753508040),(1306,202317723697231),(1307,9335151511563212128460),(1308,13208413754460270772294),(1309,1121523315976364201),(1310,8560329705974331457736),(1311,1040455772629557383),(1312,1548320),(1313,1414189112973738015),(1314,8671005660219488985293),(1315,9298276032309361516649),(1316,129758144512172),(1317,61479147827040502342054075154961858594),(1318,8707921672962785788108),(1319,12322934004626561294410),(1320,1121528814205984976),(1321,175925551693849),(1322,563012082808258592),(1323,1085481323139948679),(1324,6308692000),(1326,8892393607397393236000),(1327,423355959239458838),(1328,1135026962529230864),(1329,14020088496555785945139),(1330,12684345376),(1331,9298240006267967611082),(1332,203426093613138),(1333,76473450479738995181469900),(1334,277331515939597768003812868140),(1335,517249969260297448407461202620828797698114),(1336,626472924366164552817562976456),(1337,76473745632148873740386504),(1338,623994324019996159026714984582),(1339,136355885252797),(1340,8671005660219421343883),(1341,9335169523212002951373),(1342,1062978719844114637),(1343,7383693401798483610300883088785451),(1344,13355924648408021327914),(1345,127558852821031),(1346,1139536064882999453),(1347,9335115476166841434269),(1348,307042983687456028022492430370),(1349,139104865845468),(1350,175925887434777),(1351,1085494518957662409),(1352,203424885801010),(1353,9298244509318241714317),(1354,626472622171612145606991773904),(1355,1121523315976626377),(1356,995410430440046736),(1357,132506990485680),(1358,1044962120432017577),(1359,1044962121573015718),(1360,12322848430735546228806),(1361,122105972343534686665277474),(1362,127558852821063),(1363,117570471175457090184601610),(1364,1085496717980950733),(1365,1666395640378908759),(1366,4612208487667316785184),(1367,12684976266),(1368,1058466873409224843),(1369,1414163271698866205),(1370,127008761258150),(1371,139104396075209),(1372,990912328907784394),(1373,124806650757288),(1374,8389378080),(1375,1026919682631073959),(1376,1139547061341618381),(1377,70730278001254219290099916),(1378,136904500150425),(1379,62128715849760),(1380,172634801668146),(1381,1026942225773822109),(1382,75264524642054433837645856),(1383,203417436438547),(1384,4612172458869559394333),(1385,1044962122311057576),(1386,1139544862318362829),(1387,14831829024),(1388,8671005660219421368459),(1389,1085496718383489169),(1390,13466420430076284846086),(1391,1085496717980852429),(1392,491552),(1393,136904500240588),(1394,1058470171004977307),(1395,1121523315976560841),(1396,1044962122311319758),(1397,94909827478737032917254175),(1398,1139539913106604205),(1399,175930249510944),(1400,990912328638898323),(1401,21475860512),(1402,828762947891413043),(1403,1139547610493149365),(1404,1062978720112394410),(1405,63778251849810),(1406,1139540462862180509),(1407,1139539913106366621),(1408,465521898141537257851866787961737576529926),(1409,8892393620597372199057),(1410,130306826453197),(1411,1135044010865787060),(1412,53199119357155448965939336),(1413,1121521114201645228),(1414,1044962122311327951),(1415,1035945575999725770),(1416,129207314849999),(1417,990912328907743437),(1418,1024032),(1419,203421664428114),(1420,12322888959833724805134),(1421,810742502202212376),(1422,1103511116020621519),(1423,8412701696994047139994),(1424,846849518089057877544720253000),(1425,936862535503929483),(1426,1058470171206344843),(1427,423388394899628054),(1428,1053941280395296874),(1429,25233924197),(1430,13208413748962376736809),(1431,1035941176207327271),(1432,100066833784975),(1433,125359158288584),(1434,1058460275534078091),(1435,9187564043225576104141),(1436,1058460275534569670),(1437,623997044324487280414646984908),(1438,1139543212648333516),(1439,23689887776),(1440,119857236664347),(1441,16644751565),(1442,9187564043226314096808),(1443,61479310120979048118855463603131711554),(1444,9298244509316631068777),(1445,74962256289177172915765278),(1446,990912328840200339),(1447,62128715464721),(1448,1630361895557480459),(1449,1044962121035997319),(1450,14631461010),(1451,1044962120431968425),(1452,1040449725315375251),(1453,20605488376131206670254114306051637282),(1454,100067437764751),(1455,1067478470241165512),(1456,1035947768244101210),(1457,5903674262249538740366),(1458,128655074705451),(1459,170431214977079),(1460,1139544860976062652),(1461,1139544861982884049),(1462,9335174030110165172429),(1463,51681073381402),(1464,1630433370859986986),(1465,72846340947973834312122568),(1466,116009685147786),(1467,6715331001493094449206),(1468,6308577318),(1469,2454419175439955638654474899628066),(1470,579421832554398342737652990090),(1471,1117019163639873575),(1472,69521278119882137436160022),(1473,8412683685340961161351),(1474,1116992771535577142),(1475,15089733908563597942790),(1476,175925417476121),(1477,819754099772031030),(1478,13429788193594314154028),(1479,129208052957354),(1480,1360215740929785870),(1481,1139544860908757171),(1482,262466865186225991416331493382),(1483,120960977551507),(1484,1139544860908757149),(1485,71032730812578762820239498),(1486,50180385245267462592221979176201240582),(1487,7637771781922016583734),(1488,1085497266528559277),(1489,6715330993793694048310),(1490,911233885738926308899611574316),(1491,8523422699330979070151),(1492,626467483757186866425871523994),(1493,227055728476210),(1494,129207986045100),(1495,1396146123604934675),(1496,76472675437228434505547921),(1497,5111707026057354508643886771110033),(1498,491576),(1499,309515236398254127625273671714),(1500,1360215745762869262),(1501,131953811923116),(1502,72543223797119520225738892),(1503,66526762164256),(1504,12765628834200420605963),(1505,131953677172766),(1506,14942425704639981224002),(1507,175929981108249),(1508,15053106169082238533698),(1509,119857371897991),(1510,6125540270295956658545212006924322),(1511,1914089222441812010),(1512,1058466873409659027),(1513,1058466322915647623),(1514,986402681496150155),(1515,117658348077089),(1516,1121530463808970936),(1517,66498483964537087903039633),(1519,112443752373287389384572978),(1520,1139543212648267893),(1521,6493974569610130817039),(1522,51681073487898),(1523,76473745672688417816322255),(1524,503638508511075218679651362702857299361826),(1525,4125806661722728191423704147751769030407815202),(1526,55617266144289887205113992),(1527,76472675473257231524511897),(1528,8080601732130087682126),(1529,136355146301483),(1530,1044962121572728967),(1531,20267245582),(1532,10470162465),(1533,206716307046455),(1534,68916483177718935928864908),(1535,1117005969499996217),(1536,1121530463137374361),(1537,1139540462795194525),(1538,1080962878159519856),(1539,113260167282721),(1540,1666385744304463927),(1542,623988277693590458920372224148),(1543,14942272563556993163270),(1544,16617114722467984875198678134427828230),(1545,136128567043233127768858291591534608531471),(1546,9335174030110903369933),(1547,131953677172769),(1548,1049464069583937707),(1549,103371791689218461614694487),(1550,131957099724843),(1551,86447494243330724112629774),(1552,131951596797985),(1553,10604445729),(1554,86446239810690518213722136),(1555,981883686357368922),(1556,86447051521447663296053279),(1557,1135020366264770638),(1558,1058470171944542346),(1559,1139543212648317100),(1560,409875396994261014),(1561,8671005666816961405067),(1562,1135026961186545691),(1563,136353200799896),(1564,1022435325195247754),(1565,8117553796212875042955),(1566,8412701696994047139979),(1567,9150666051479267893455),(1568,138554169589803),(1569,127008962789574),(1570,981897973699174427),(1571,86446239810655325788561430),(1572,544997684231782456),(1573,8523422700980582080654),(1574,927825093705998360),(1575,8670987639219748421766),(1576,1139544860908814445),(1578,1035947771667120230),(1579,626466576730762747728709083290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2388961,get4 s2388961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2388961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbc42585ad10f9 0x6f4098484b910e 0x27443c94a5b81ae 0x20743f187b30602) (w 0x1c625eec813016e 0x6f43ad4c0b9202 0x21dc1868171057e 0x21d432e82e31202)) (q (w 0x122c064860d0e32 0x212c3718bdd1352 0x1ae243bc1a105ea 0xbe400649a98602) (w 0xdc5428bb102e2 0x41c52d80d7006a 0x308c4b087910eca 0x24e415489a90602))) (q (q (w 0xc043c98513032e 0x68443b81ad0346 0x2a142f6400d85ea 0x2bc5de8243006e) (w 0x10241f085530162 0x68630686e5110e 0xfbc3398aa30619 0x197417382e50926)) (q (w 0x1c644fb8875073e 0x26e43fa45ed8c1a 0x212c43a83e107d2 0x1ecc2f64877801a) (w 0x17b6425881d0fc6 0x17b4409814d1815 0x34099884b0dc6 0x16a40d045ed90ee)))) (q (q (q (w 0x55c3c987911696 0x65c1808c2312c2 0x12417a85ed0346 0x1d920abc00d009a) (w 0x6b40ab8301029e 0x55e00685ed0346 0x11ec23c842f1339 0x1d940a6878c8343)) (q (w 0x8a411581a10d72 0xfb41f7869f16de 0x225c18284cd07d2 0x1e3c5a58c49110e) (w 0x4cc0ab83010f26 0x342f681a3035a 0x55e2248188801b 0x9ec05d82e7035d))) (q (q (w 0x307452182df0343 0x182c41287e71072 0x160a0d7c1410c66 0xf84383427b837a) (w 0x1fe439f81af166a 0x205c6148b270986 0x182430686ab0076 0x13dc1e84583912e)) (q (w 0x1fe42a1808104ae 0xe4c1c78839183a 0x25ec3bd45ed86da 0x17b424684ab0fc7) (w 0x266c18087970b06 0x18cc51086870c8e 0x3441982f5112e 0x297c5c781ae85eb))))) (q (q (q (q (w 0xec40b83010f2e 0x20cc02980550266 0x160c0a787e28b07 0x28ba17ac00d05ea) (w 0x146443a85c306a6 0x25dc23e84931826 0xe7c0d7853b1426 0x22840a0807b00ea)) (q (w 0xc043cb8c29164e 0x20943f387bb102e 0x18243068705016e 0x1c7c36188970d3e) (w 0x20e460e8636835f 0x131419687f913da 0x10342118189088e 0x1244246848b06da))) (q (q (w 0x1a1c43a89f707c2 0xc043cb88970d32 0x22520d7c6fb035e 0x40a262c151028e) (w 0x13e415f8599088e 0x14641a989390b86 0x4345861b07ea 0x20403d80750be6)) (q (w 0x1e5c52f818300e2 0x1a6436183a5098a 0x21d44fb87050c12 0x1eec30688970e3e) (w 0x6bc09980b70fce 0x20cc14a82f50df6 0x360068c17001a 0x40e0728a5f12b9)))) (q (q (q (w 0x1d920d7c1bd02d9 0x1e2217ac1ad0346 0x12ac24543f58346 0x160e0d18792898b) (w 0x1eba2ccc1a30d71 0x2f1c5c4893905ce 0x17b6306865d057e 0xfc438c8b7b0619)) (q (w 0x210a345c60d0cba 0x64c5ce47e3957a 0x9ec3b080e70576 0x227c040807b0ff6) (w 0x1fa43df879910b2 0xb9c01d882b1052 0x1d04180881905ca 0x191c44b8609169e))) (q (q (w 0x25ec3be87190c66 0x20fc306865d061a 0x150c27b8b7884f7 0x1fec41d8bf31092) (w 0x12341b6838f0726 0x266c3be827b0956 0x225c510897b0d0e 0x3441a87e3107e)) (q (w 0x145c1158ba484f7 0x64c36f81d704a2 0x227c1cf807506aa 0x1efc18087990282) (w 0x2af405b88290fd2 0x225c304860d0dca 0xb9417386330c8e 0x2fcc31b44f78e32)))))) (q (q (q (q (q (w 0x293c3fd838d1076 0x122c1b684231016 0x13dc40c84ab172e 0x2af4343877d1086) (w 0x9ec386889712f6 0x9ee0068835107e 0x1df227bc2e70c01 0x68452146df8956)) (q (w 0x20a43f48bf30e32 0x20ec319860b164e 0xec41a84df0aa2 0x5243cc805300aa) (w 0x20644fb84990efa 0x2baa0d0c00d04f6 0x1e643be82e912a6 0x6840a9814f171e))) (q (q (w 0x9ec006805500a6 0x1fa43df89d08343 0xc043cc80b71052 0x6843868819107e) (w 0x25ec3be4499801a 0x6843868499029a 0x1e620d0c27b001a 0x340d081a30602)) (q (w 0x72c0e685a6801b 0xcc433a85ff0343 0x260c4d280f901e6 0x15c591427b8826) (w 0xaf428c82f280af 0x218c2d589f50b86 0x289c3cd42f38e3e 0x9ec1968a2506da)))) (q (q (q (w 0x84c41b89a50c6e 0x1c7c37b803b1882 0x124c44b86990982 0x9ec3c44499892a) (w 0xa6c3c9427b930a 0x247413d87e38fea 0xc0456089a5065a 0x124c24a83e10932)) (q (w 0x21d42608b2b0922 0xec0c48a2313ee 0x218c44b86990c12 0x1266006871f0dee) (w 0x2a2411d847316dd 0xaf426d89210a86 0x84c3e188370572 0x28844cd8c4114b2))) (q (q (w 0x84e4fb84951446 0x282c08181410e8d 0x183432e811f022a 0x219c3a347e7888a) (w 0x195c1ed47e991ba 0x1d7461284db0456 0x1fa444f806f10ce 0x2b0446e83011416)) (q (w 0x183432e88970c12 0x27dc2488a211336 0x1604109887507c2 0x47c5c04657801a) (w 0x219c3ad411f81ca 0x195c40f8ac11416 0x16044fb84910426 0x1264306865d001a))))) (q (q (q (q (w 0x315457f8c2e8933 0x2c944d2827b144a 0xf842608b2b0602 0x1bdc2488493092a) (w 0x27dc43a869910c6 0xec44b871f1446 0xd3232bc18909be 0x2c943f387e996aa)) (q (w 0x137c004887507c2 0x126600684990cae 0x1e043c385ed0e8d 0x39408a811f164e) (w 0x47e4fb84950926 0x1d0c24984950d15 0x21d441687c30fd6 0x28aa32bca2313ee))) (q (q (w 0xcaa345c1c90396 0x2f043c447bd8f7a 0x104c4c28c1b04f6 0x1f9e4cc891c84f7) (w 0x1e443a3845b0f79 0x1f9c13d87e29017 0x202a13dc1890982 0xf6c0378a0b113e)) (q (w 0xaa418644c18462 0xd9c2ca8a1f054e 0xd34069841f0f7a 0x9ec08f84c10fd2) (w 0xc0446e8ac10732 0x1244249849507c2 0x84c26884d51656 0x1aac32e800d0b02)))) (q (q (q (w 0x1a64304860d0e0a 0x1c7c37b88970d3e 0x1bc5fb411f8932 0xaf41ee86750c02) (w 0xcb41a98a250572 0x1f0c3f589a514b2 0x124c24a83e1105a 0x21d451186990c8e)) (q (w 0x9ee44b863313ee 0x30bc4bc823f1439 0x5bc1d888668983 0x35c4678657037a) (w 0x1f0c3f585ed0ec6 0x1dfc4638837105e 0x288c2488493092a 0x9ec0c484df13ee))) (q (q (w 0x16ac1758aac84f7 0x137c260827a8bdb 0x9ee006811f0932 0xc7c19383af1389) (w 0x231a193c91d07ae 0xfdc3de44998bda 0xf8454a45ed864a 0x20444fb88750922)) (q (w 0x266c115853f0aa6 0x130440a84db1442 0x203c3d582f31036 0x204c00684df0fc2) (w 0x248213dc27b0caf 0x16a42a985c309ea 0x1c1417185e90bd6 0x8ac510899b0c1a))))))) (q (q (q (q (q (q (w 0x183432e897e89eb 0x25e411f8c2e8fc7 0x71432d82f28fcf 0x14da0e2c6a90dc6) (w 0xf8421383210652 0x13b40e1453790ea 0xe2429b841d132e 0xf84006827b0012)) (q (w 0x72c17941c390ea 0x18dc41e453792a2 0x20da32dc5371882 0xc3c32d86a995e6) (w 0x1a6432e8189088e 0x2cac38f86f7112e 0x231a32dc60d0e0a 0x196c21181c5838a))) (q (q (w 0x1234206836d0386 0x9ec4fb84910916 0xc3c29b86a88387 0x10341c68447144a) (w 0x1244595848b091a 0x197438286990dee 0x183444b871f13ee 0xe4c0e245378312)) (q (w 0x2b5c245848d0846 0x70e13d81c30a6e 0x7163ad89750eb9 0x456072811502ad) (w 0x2e4a0abc913040d 0x14de13a82078512 0x4540ab82a701a6 0x103415482bf038a)))) (q (q (q (w 0x12441f0848b0fc6 0x1a6413d89f710ea 0x266c38f86f7112e 0x70c26f84c11442) (w 0x25941eb4115801a 0x204c179881a8387 0x1c141098b2b0fc2 0x342c0868b0c1a)) (q (w 0x1eb20e2c1150266 0x21543bc42138932 0x23fc5b7822b1882 0xbce099814f04f7) (w 0x9ea24ccabd118d 0x4cc1798499029a 0x4520e2c115038a 0x9ee0e284df12d2))) (q (q (w 0xbce1548157054d 0x33c43a83e114b2 0x9ec109800d0196 0x23fc38c4213822a) (w 0x137c4b48499029a 0x71608a81c50426 0x1aa08fc11f0cad 0x130408f406b8382)) (q (w 0x47e00681c509be 0x1b8c11584f516dd 0x29942f442138e1e 0x84c02a8487133e) (w 0x4544fb84910266 0x1f8a109c1c5023e 0xf8406580cf05e6 0x84c4fb88750922))))) (q (q (q (q (w 0x84e0e2800d022a 0x1f8c50581031219 0x26e418081d3039e 0x183432e84450266) (w 0x40c15f87e284f7 0xb8c27082a68207 0x55c3f187190552 0x280c22281330206)) (q (w 0x40e560830104f6 0x10f42f4828b05f9 0x55c2ba846b054e 0x3440a68a8b10ce) (w 0x237408180cf0196 0x21d424883e11582 0x47c109811513ee 0x714260800d038a))) (q (q (w 0x1c9a065c00d09be 0x1e22081c1b50366 0x4563c687930e46 0xd04193411f8346) (w 0x25845eb811f07fe 0x47e065800d0602 0x1e6c4a282eb096d 0x13040abc1a30f1a)) (q (w 0xc0426f800d023e 0xffc4e2411f8196 0x150c1b987890462 0x1e54490822b0aa6) (w 0x266c3c68791120e 0x55c26081a31442 0xc044b08583023e 0x47e26f80cb001a)))) (q (q (q (w 0x2c7a0abc1ad0e05 0x71622f88670712 0x1e241ff838f07ad 0x952109c32d0666) (w 0x2c04009823183f2 0x1e1c01d82130896 0x622109c1a30f02 0x1a5c3238213038a)) (q (w 0x68c3c8871f0c66 0x258400682950b32 0x160c611812505ea 0x716065811f0602) (w 0x154c53682351491 0x176c3ca849b093a 0xbac28c855b0e26 0x16044a2879b0b86))) (q (q (w 0x1c4438287810f0e 0x25d43ca42138c1a 0x122213dc4ab0982 0x219c248834d0702) (w 0xbac0c487130846 0x266c13d879b0426 0x1e4438f8a210dee 0x137c0e281070346)) (q (w 0x160c17a8c23001a 0x716065811f0602 0x84e0a7814d0b31 0x47c18082f5038a) (w 0x68c3c840cb8196 0x210c2608bf2823f 0x30420e2caf304a6 0xdb44aa427b882e)))))) (q (q (q (q (q (w 0xffc1ed883b17e6 0x1bc3a087fb0982 0x2284261829b1086 0x2884304899b157a) (w 0x68c0068819112e 0x137c41a83010f32 0xffc5ea42f38196 0x71603881c4864f)) (q (w 0xad63fd82b50e31 0x191c0e28741064e 0x3430686330cba 0x1c3418087990346) (w 0x71617980cb09be 0xdb42fa806f04a5 0x20d441d8bf30c6e 0x46421186588933))) (q (q (w 0x242c08c2d0932 0xad4319864709be 0xc043cc81a3001a 0x71617980cb038a) (w 0xad61c6864d13d9 0xbce2a682c7045d 0x1445144998b26 0x13ac0f38bac8987)) (q (w 0x13d647f880c89c3 0x2ae228cc1511699 0x163a2adc325075e 0x2b0a32bc4ed09de) (w 0x310c44046598866 0x1a2e0fb88a88cb7 0x29d2381c08f0329 0xc1cc471983b6)))) (q (q (q (w 0x1c660ea87188e4f 0x1daa3c8c1531561 0x2ba2405c7d5124e 0x195c59d48118a4e) (w 0x142410786d0903f 0xcaa368cb450a4e 0x8ac3ae4827904e 0x1e244d587949057)) (q (w 0x50423c482f8f1a 0x6d439844798042 0x21260da87348e63 0x1e32425c1b50e79) (w 0x68c3ca48558346 0x21de0d9875c90eb 0x12c23d3c7a704a9 0x27da440c31f0642))) (q (q (w 0x190c12b48958042 0x309a321c02103ee 0x1e82451c25b04b2 0xb1e1d682c70766) (w 0x1f2a3d0c8c10f2d 0xfa440b47cb8e22 0x15a454d48c18fde 0x1e241f4879691bb)) (q (w 0x1dce0d68772921b 0x3082493c8b90619 0x7dc397495187d2 0xfa441c49538e76) (w 0x841e883cf06e6 0x20cc0fb87d692ab 0x25d60d6877a92bb 0x1e124bbc1a30f31))))) (q (q (q (q (w 0x844fc497f8346 0x15a422089c4932f 0x14cc2c7499991d6 0x60601081809353) (w 0x111a0c2c0210309 0x8426a44478042 0x134601084d089ab 0x61a0c1c0210305)) (q (w 0x8423d41878042 0x11de010847688f7 0x133a269c02109a5 0x8422544cf8042) (w 0x1136010844c8897 0x11f2224c0210891 0x84453447d8042 0xf3601083cc914f))) (q (q (w 0xf421e7c021079d 0x8431443d18042 0x274601089e88c53 0x27d24f4c02113d5) (w 0x8433449eb8042 0x1836010860c8cd3 0x18ca438c02110e1 0x8438f46338042)) (q (w 0x27d60108a208e3f 0x17c244bc021112d 0x8451545f18042 0x27e60108a5e93ef) (w 0x2b32509c0211541 0x845684a218042 0x289e0108b20944b 0x21ea35fc0210d7d)))) (q (q (q (w 0x8457d487b8042 0x1abe01086ae9457 0x21ca491c0211245 0x8443e48738042) (w 0x2276010889c90fb 0x1ad2389c0210e25 0x845df46b58042 0x19260108648945f)) (q (w 0x2de231bc0210c6d 0x844704a5f8042 0xe7e010839e91c3 0x25ea532c02116dd) (w 0x844d9497b8042 0x29b60108be49367 0x312244cc0211131 0x8449c4a758042))) (q (q (w 0x2a560108c469273 0x180a359c0210d65 0x8406546038042 0x29660108a588197) (w 0x2b1a006c0210019 0x844434aa18042 0x2a8e0108b26910f 0x7123f1c0210fc5)) (q (w 0x1a6422540218042 0x2ab646f844c838b 0x2b8a558c22b1029 0x130a55ec8cb07f2) (w 0x1740b744c38046 0x134c1d48586958f 0x2b361f686ab0dca 0x134a568c081079d)))))))) (q (q (q (q (q (q (q (w 0x19aa1f1c3e3092a 0x942335c42d0182 0x82411b4ad78412 0x94c05c80430032) (w 0x191c0c2818304aa 0x283a00cc27f1116 0x15d45d040b98846 0x14ac1628220846f)) (q (w 0x23dc26942218402 0x29441228a08858b 0x8ac5798844941f 0x148e106852295d7) (w 0x18b257dcad71799 0x64185462d8576 0xc1a00cc667061a 0x17f40eb82ab05ca))) (q (q (w 0x7bc0fa82250452 0x199c323825504a6 0x225c45e84ce9603 0x5a60b480ae9643) (w 0x18ca054c0a902ed 0x2c960c38b239116 0x2d2593c8e913e9 0x2cee032816f025a)) (q (w 0x2d2e02e814902dd 0xe25a6c56d0a99 0x8ac4fb4b4f86d2 0x2d361c18b4c96df) (w 0x2de61b0835b13d9 0x11da5bdcbab0d55 0x265a34ac6950d3a 0x104c23b4b818826)))) (q (q (q (w 0x2e4e34c89a4971f 0x2d25d5c41308f9 0x159a123c243048e 0xeb41ca456795ba) (w 0x1a24445818295bb 0xcac5288a44975b 0x1122522c97d12ca 0x20343ef48df91be)) (q (w 0x1c9c58747df902a 0x1c9e48e8ae30682 0x159e11682270acd 0x247611d823905bd) (w 0x11325dfc3010fad 0x2540ca4bc18826 0x2eb65d683cc812b 0x2bf25e3c5310b29))) (q (q (w 0x1c40c14afd8aea 0x2f5e1d68a2c97ab 0x19725eec8e50bd1 0x2f9a5f2c3090c1a) (w 0x15a422044f189e2 0x151c1d58a4c97cf 0xb1c11f85ea97ef 0x134a163c57512f2)) (q (w 0xd642834c0b8922 0x246c2f84359947a 0x13e619884f8947b 0x19c4608c413144d) (w 0x6760ce89f29827 0x27d260bc6990899 0x7342a146358c6a 0xf242264c1b8392))))) (q (q (q (q (w 0x164a1e4c47d030e 0x27542f84c2587fe 0xcc08888ba93ab 0x22ee24b84d08067) (w 0xa362e5828d05a1 0x1652168c09f17f9 0x199c18545cb8a56 0x309e35b82e317fb)) (q (w 0xa42614c0d702dd 0x1b5c2f842918516 0x155430687149887 0xf741c08ba68e2b) (w 0x13525d3c88907b6 0x7942bd4c4787d2 0x149614b85248af7 0x2962624c2b117c9))) (q (q (w 0x2341ee4c538552 0x27561b989d498ab 0x177a62cc37308f9 0x88c57c45df964e) (w 0x4c113894095f3 0x27e40c182df007e 0x27d446288970c12 0x282e32e8a0a9283)) (q (w 0x2b8224fc49f10e5 0xdb457c4c5b85d2 0x7160e2889695f3 0xbac2ef4c5d8666) (w 0xf741ad8b328bbf 0x136c419435b87b6 0x121c48a848a98bf 0x31860cc8782922b)))) (q (q (q (w 0x318e08c81210df5 0x1a564d284130d29 0x1e32621cc430a85 0x1ffe4d2844b0ffe) (w 0x31960ed81d904bd 0x1c4a633c141102d 0x28c43194c6985c6 0x31ae13689f69463)) (q (w 0x1522522c56b1489 0x60a636c5eb047e 0xaac15682e70f6a 0x2964570888b01ee) (w 0x17ea07bc6330c52 0x5fc55382dd05ca 0x19a42b087ec98df 0x182c49f8c6f13f2))) (q (q (w 0x1dc03e87ed8c66 0xc3407b82e7055a 0x3de306865d0616 0x25944728b1d1301) (w 0xe343854b1d87f6 0xf2e1d583ca8e17 0x31be347821b1165 0x219a638c38d10a1)) (q (w 0xda44de4c73863e 0x5840b449bd8262 0x2a605580a882c3 0x2ae2e785b31399) (w 0xdfa0b4c08107a1 0x102c130437f937e 0x26dc2244261848a 0x26de38f8697112a)))))) (q (q (q (q (q (w 0x1e5c3cd87a10b09 0x27361998bc08f43 0x31321a7c34f0ef1 0xbdc1854bc18366) (w 0x31d61c5854c989b 0x31de0cb80ad12c1 0x257e48b82c912bd 0x148a591cb23113d)) (q (w 0x2464234452386ae 0xf7221ecbd9087a 0x111a48cc3df0756 0x129c5894c79881a) (w 0xc842d98bdc98f7 0xc8420e848297bb 0x31e61998c7898fb 0x90263fc08b04cd))) (q (q (w 0x131417a424189de 0x320e2538ac09903 0x2d2a110c25b0441 0xca45ee4b4b8372) (w 0x156e1dc855a97bb 0x31f21bfca0706fd 0x195c4e243298652 0x11064758440938b)) (q (w 0x26ca403ca15100d 0xc4c335419f833e 0x281e0de8b3a8cd7 0x9ea3ffc4450ffd) (w 0x7242b3427b8626 0x8e611c8aea8acf 0x31ca065c5bf0195 0xac43c243238646)))) (q (q (q (w 0x38c0c58c4a95d7 0x21445af83da8317 0xbbe177865e9677 0x193602680510c99) (w 0x2fdc2c98c190b1d 0x5c232fc4b90ad6 0x31143c44b5f981a 0x30360a08c5897ef)) (q (w 0x206a0aec04d02b9 0x5cc17a493d927a 0x2bac3cc4c19832e 0x1f5c158883e988b) (w 0x197e32f8a6a9897 0x60a62ccaa1107d 0x142c44c4c738c12 0x31f61588aee9133))) (q (q (w 0x32163cb80810ff1 0x111a643c10901a9 0x19c43644c898666 0x9042a84c8b944e) (w 0xe3c61e42418a8e 0x32361808960987b 0xf741b6832d0d29 0x3ec3c9469587b6)) (q (w 0x2abc2a64c8f8fa6 0x10ec4df8b72955f 0x13444a884ce96e7 0x1f4c077875a92a3) (w 0x26a2648cc890892 0xf945e449a98ad6 0x1e62649c4d109aa 0x1c5264ac747057e))))) (q (q (q (q (w 0x149c5b947158b56 0x32662488712992f 0x144c58c86830b11 0x2c661218a1c8d07) (w 0x326e3ea89731075 0x1dba64ec3730799 0x8ac5324c9f85d2 0x328e15787549943)) (q (w 0x9d406780c702dd 0x329e0a087cc994b 0x6663cb81990ef5 0x134262ccc590ff5) (w 0x1d02654c61f0d56 0x18742fd4cab836a 0x190a30ec2ab055a 0x2eba656c22900f2))) (q (q (w 0x82427d4baf81ea 0x15bc6364209841a 0x29161928a4498db 0x2f1e1958965178d) (w 0x2a363b0895b1519 0x297c32e82971155 0xbac115860d0c92 0x1afc14b8a5e995f)) (q (w 0x32c6306865d1156 0x6cc3a2c1ad0e89 0x22d645a87d49967 0x2cf265ac22b111d) (w 0x2de41954cb79906 0x1a1c1e84cb99622 0x1a3c637825c9977 0x15a453e8a6a98df)))) (q (q (q (w 0x242c1078b4494d7 0x2f9c459420f80b6 0x224085819494fb 0x3841478172997b) (w 0x11f2070c00900ba 0x33062098cbf8282 0xdea51eca3d0b11 0x139c1d1823b11e2)) (q (w 0x330e038801891e3 0x138c4078aab1001 0x1c43cb480189d2 0x221c2c14aab8e7e) (w 0x1e5a663c977198b 0x331e6638cc98346 0xa141038b691589 0x245c00282750512))) (q (q (w 0x1e6c0a089f6840f 0x2da658a8c411036 0x18ca123c24705fd 0x30645b44ccb9986) (w 0x14d41fb8a2d0762 0x2f2c18f84dd147e 0xe0c4b78a2c96d3 0xa1411785cf16d2)) (q (w 0x2c4c0f081e50512 0xc180800504ea 0x444153820704ca 0xb2448b8ac50592) (w 0x2b141d98bd6840f 0x81e1648917040e 0x9448c895f1589 0x1d7a103c207005a))))))) (q (q (q (q (q (q (w 0x6763cb8c67033a 0xb4144c537054d 0x22541f0849107ba 0xf844a7800511a6) (w 0x94144402d91a6 0x2254248802d0046 0x15844d7402d800a 0x1e6c3b187eb13e6)) (q (w 0xbac016882d0f86 0xc0457082e704fe 0x81c0c4801114b2 0xb662988970c12) (w 0x1d7a144c52716a5 0x32e229bc79710da 0xad40aa8acb1626 0x14b41a3896b0122))) (q (q (w 0x28fc26e8b5309da 0x8bc0f28ca48fd7 0x7044b783b7054e 0x107419588fd08c2) (w 0x554565887f0fd6 0x27b404580910046 0xc26e896b056a 0x14b451f83470406)) (q (w 0x5565a984ed0512 0x28fc0018c3909ad 0x1e5c63385368383 0x14de1808c22856b) (w 0xad651e82b50311 0x6045ef80e515e9 0x2a1c61a47eb8b7e 0x18b23f5c7eb1682)))) (q (q (q (w 0x1a8c3f587470f02 0x154c1d388450dba 0x2bcc2c2880105ce 0x182433386e50dea) (w 0x296462982e304fe 0x225c319860d13ea 0x1364276852d15c2 0xad451f84dd0a76)) (q (w 0x80c18082071846 0x2d4c28881550382 0x3b446f42b58512 0x1e5c3af819d0826) (w 0xc0410382b5102e 0xa240aa81c10312 0x24ac32782a682ab 0x31fc1308a110046))) (q (q (w 0x2f1c19e853104ce 0x1ee432b80050656 0x14cc003419d82aa 0x314c48a85cf05f2) (w 0x23942d982370866 0x14dc32b800517ba 0x6760ce8321040e 0x20dc62086371079)) (q (w 0x8e011894e8383 0x702130c66715e5 0xdb41038537162a 0x6740aa8a2d071a) (w 0x26cc3b1419d8602 0x1c9a0e0c81b0f36 0x264c2348325167a 0x2c540e042898cae))))) (q (q (q (q (w 0x14dc0ce83010512 0x5560aa8189040e 0x28b4571838116a9 0x195c0aa81211392) (w 0xaa459f4155800a 0x118448b853709aa 0x5541fb83e115c6 0x14dc47a8154833b)) (q (w 0x1ce20aac19d040e 0xe04195882707e6 0x217c1f08a2d09ae 0x554016845d0242) (w 0x4845c1415591a6 0x245a016c02d0116 0xb60aa802d18a6 0xb429b8461040d))) (q (q (w 0x22241e583d8805b 0x47c018808b10ce 0x44442f81970602 0x6761608bec82ab) (w 0x222406f843b0151 0x2c240318243015e 0x70619e846680c7 0x7fc019802f01be)) (q (w 0x47c0ce8063000e 0xc40aa830105ea 0xb40cb8c8d0116 0xee40b940638222) (w 0x14da034c069049a 0x15c02c406380c6 0x21c4dc838500c2 0x55649b854880af)))) (q (q (q (w 0x81e0a480850329 0x16a144c08d0689 0x2e0a15acabf1576 0x24240718b310052) (w 0xcf648c832a8583 0x231a103c1b9040d 0x1ac40c54385962a 0xd0c358833c8797)) (q (w 0x73454087b6867b 0x30fc0c441cd8392 0x119e5c487b487b3 0x19d2276c70b1859) (w 0x2254469849307ca 0x14ce44b88bd07c6 0x11f229bc2bb14b1 0x1a7c09d89f9017a))) (q (q (w 0xb141e6462d912e 0x123c245836d0922 0x1aac6058486858b 0x60c5d6861f06da) (w 0x2872162c2c50266 0x2242327cc6f046e 0x23745f34657874e 0x1ac623788468d47)) (q (w 0xf2620a80f30791 0x1a3a20ac4910fc5 0xcec42946a38d46 0x86e10d8b568dbb) (w 0x27e45f282d50cd1 0xc7c2b989c48e73 0x61e0a081868f6b 0x1034246836d1409)))))) (q (q (q (q (q (w 0x1ee609984c50956 0x1d7232dc4d90cb5 0x1bfc13e47eb8a8e 0x209e21b8a3684fb) (w 0x1622422c2f10d69 0x1d84293875f1782 0x1d6c286851117f6 0x317437287050ec3)) (q (w 0x133423d48538c1a 0x12543d4485f908e 0x1ac4267486d8926 0xf94266836e8d63) (w 0x4cc22b832d0d62 0x1d2408e8089032a 0xdbe20681970eae 0xa8430e80c30be5))) (q (q (w 0x3940fb8cad053e 0x1d24180834d0e9a 0xf0420687570e9e 0x18cc328864709e6) (w 0x104c3a9836f1846 0x225c45e869f0d0e 0x8c2061c1031846 0x18cc32380c300fe)) (q (w 0x7bc173893e8187 0x88c52f8a6513ee 0xdb423a807f00b2 0x225c3438847079e) (w 0x3845a542318076 0xd7c1f0823086df 0x1d343ab874f065a 0x2140a481970602)))) (q (q (q (w 0x1d14081805d1846 0x2d2c21f80e08463 0x86c5a740e18292 0x3844df80af0162) (w 0xc042805d0462 0x1d14061875b0eb2 0x86e61181970206 0x1bc118cb010c65)) (q (w 0x51c423c19508eb 0x115c1a4874b016e 0xc043a6821b077a 0x1d143ab874f0e92) (w 0x1d6c20681971846 0x48c10340c38186 0x86e03c8b008247 0x30e06184130ea5))) (q (q (w 0x21b423b83c3099d 0x111c00d832f0be6 0x1aac34c869f0892 0x18cc30688970436) (w 0x1d3c3a482308437 0x24140ca806f0eae 0x1d243a580b70436 0x308c0cb87570e9e)) (q (w 0xa442987528463 0x65407283bd0056 0xc043a682310112 0xa661181970782) (w 0x1174136895b0cd1 0x48c0728173150a 0x1d64014820700ba 0x65c61183010e9a))))) (q (q (q (q (w 0x15a451a875e8053 0xdcc3ae85eb0aa6 0x1b9434f849108fa 0x4cc3068897132e) (w 0x9b431a40298052 0x154c2f285a90057 0x8c630686e5146a 0xcbe54d89c70bc9)) (q (w 0x154c2b486450eb9 0x1d7c12d88fb065e 0x1b5c3a687590462 0x256c18342318be2) (w 0x1d641188a8508ba 0xbe458d82e30e9a 0x8c6319866705f6 0x86c13581430d69))) (q (q (w 0x1d3c3a482310ea6 0x308c180874d0eae 0x1d14061802905c6 0x50c4cb40298206) (w 0x88c65842318436 0xdb43ae85530a9a 0x125c4fe89ab0bbe 0x1d3406180290ec6)) (q (w 0xd7a014cc230602 0xfe448c80c380ca 0xd0c4b3875a84d7 0xce462a432f865a) (w 0x1d2a1e1c8890656 0xd7c02e83bd16c6 0xd7e0468c5513ae 0x1d6c26f84db0fd5)))) (q (q (q (w 0xcbe1a1832f07a6 0x32d4447888d0eb9 0xd1223bcb0d0eb6 0x137426f8391077a) (w 0x154c19783df08ee 0x1d7c51e85870a22 0x1d641af83e107fe 0x1b9431986470e9a)) (q (w 0xc042f886c50c1a 0x1364604432f811a 0xe4638f86f706bf 0x161c1f084cd0d29) (w 0x88c3ae85490aa6 0x308c0468251196a 0x177a23bc74d03ee 0x15243b18553092e))) (q (q (w 0xf6c117839912f2 0x9ac23683ff1346 0x654072844a8d2b 0x2494196874b028e) (w 0x65c611808d18aa 0x9442a3882a8fd7 0x142428381ed07a6 0x28f42c385110aa6)) (q (w 0x11dc3ad87eb07c2 0x48c1c886950ebe 0x2343a6832f0ea6 0x183437286330c8e) (w 0xa43a888970d32 0x40c61187450602 0x209c5d34029832e 0x1d8c3ad84ab098a))))))))) (q (q (q (q (q (q (q (q (w 0x1d742c08555196a 0x1462197c75913e2 0xd743a5832b1596 0xffc2c78c550046) (w 0x15042a9832f0ebe 0x18cc2f886470dae 0x69c135822b06da 0x2344f881950eba)) (q (w 0xa43aa814b0eb2 0x1d14180874d0246 0x8e0cb81031846 0x113419683330ec1) (w 0x3943a8840d16ea 0x102c4ad88aa84d7 0x2b2c2ef84030aa6 0x131424587630922))) (q (q (w 0x1b94382869904d6 0x18cc30688970cce 0xc043a6814b0eb2 0x2dc580426b9846) (w 0x65403780890e96 0x1d3c3a4863304d6 0xc043a6814b0eae 0x1d8a135c1971846)) (q (w 0xc1c45582e31806 0x122c206802a865f 0x173c4a885a90922 0x154c19782a91172) (w 0x1aac3728511146a 0x18cc3068a3d0cce 0x1d7c5e0875f0e9a 0xa43aa814b04d6)))) (q (q (q (w 0x1d1418087530246 0x8c3a881031846 0x108c044874a8047 0x1d641de86c7032a) (w 0x88c65887628247 0x236c1c980590956 0x1d74657876280b3 0x12ac194836e84d7)) (q (w 0x21402e805904d6 0x1d540a580230246 0x1d14180874d0052 0x8e0cb81031846) (w 0x1663af80ef0fad 0x1422077c4db1501 0x1bdc5f441239276 0x61e040818684d7))) (q (q (w 0x225a197c52d0cc5 0x664570436f98e6 0x1c4453143919136 0xf4e30686b5132e) (w 0x1b9428e83e70b11 0x2041b743e78c1a 0x102e58a87fc86df 0x6d4007444d86de)) (q (w 0x104c2d58a2a88ef 0x4fc1ba847c8a33 0x4ee09d83c886eb 0xf261c78acb1875) (w 0x31ac136824f1461 0x198e173830a88fb 0x199c15682ab0bf6 0x1d160de890e8d2b))))) (q (q (q (q (w 0x29623a4c2af17c9 0x15cc2db474b9172 0x16de0f485eb0bd2 0x1d3e2f884db179d) (w 0x14fa3a9c7f50fee 0x17c436b89d516c2 0x1d6617585da8eaf 0x1e4c3ca89071241)) (q (w 0x203414186348ec3 0x1fae319860b04d2 0x1612406c51313c9 0xa2291c5870a46) (w 0x9b433440298366 0x1d7c0ac87d6904f 0x214e1368b6e9057 0x1f2243fc4911129))) (q (q (w 0x2e7c1ee488d9542 0xfcc3e4872f0686 0x1daa448c3e11542 0xc7c61b48dd92f6) (w 0x23ee55087d691bf 0x280a47ec9e11571 0x29042f546598cb2 0xc941c38ab8920b)) (q (w 0xe1c2538ab8921f 0x22e44f54917864a 0x1a5c38f49198fb2 0x1045d5492b9306) (w 0x21b42f9813f0306 0x3e4469889506a6 0x1a7c304892b01e6 0x4b40574937912e)))) (q (q (q (w 0x253e0d1887e9277 0x13641ec49518f0a 0x19d42168a2b144e 0xb9c31586010cf2) (w 0x311c3e987c90616 0x1e743e787d710fa 0x1834355865d0f8e 0x22541d288970d32)) (q (w 0x170415e82b906ae 0x13dc18543d98fb2 0x1f324afc3ef0cea 0xb6c0a0859b0f72) (w 0x1ee611382e714ca 0x6241a287b510cd 0x1f243ff806f01ca 0xd4c23688a11546))) (q (q (w 0x1a9c33a84a107ca 0x1f543dc862f0c02 0x1f6c4af87d71302 0xaf42d485ad0b56) (w 0x171c2e188b90572 0x1f443e3879d0f9e 0x19743ec88dd02be 0x225c34c86090e0a)) (q (w 0x18cc305871f0dee 0xe941f085f10dae 0x18343558707112a 0x2962353c7850346) (w 0x22cc45a47b58b82 0x10b43ed84f31456 0x1b2c33a8bc90a42 0x1e743e7862b0c02)))))) (q (q (q (q (q (w 0x160430687050f8e 0xae415e83d90cc6 0x14441ab87b510e2 0x22541f083a50d4e) (w 0x197435581a30e0e 0x25443c287d90c1a 0x2a842c987d68c57 0x1d32331c8d307c2)) (q (w 0x2240b046a78366 0x17408646cb997a 0x1f523dcc195015e 0x2e8c3eb8b3d114a) (w 0x1b2c5bb87b900de 0x26fc59086330c8e 0x2a1401b84af0922 0x1cbc4bf86cb8fa2))) (q (q (w 0x1a9c0d6876b036a 0x30a43cf48a1832e 0x27c042808916ee 0x27c0938194813f) (w 0x49c0b28970824f 0x85c09841278fa2 0xbe417d810d1716 0x2b409381771696)) (q (w 0x59c4b84127813e 0x49c02e810d032a 0xa3204fc7d1013e 0x43409885e9042e) (w 0x1ee402e816302ce 0x49e04f80b3015e 0x1f5c3e983e90d05 0x16543ec81890a1a)))) (q (q (q (w 0x874032886713ce 0x5bc10b82cd0422 0x2fbc06b8a5b1716 0x4345bb879f1762) (w 0x23404280890f92 0x1f4404f812700de 0x2ec45f78b8a813f 0x27c018803516ee)) (q (w 0x22840cb897f024f 0x59e0d6876a82cb 0x1cba0b2c6a702ca 0x5960b28217836a) (w 0x87619284431379 0xa36098810d12fd 0x1ee44bf42cd832e 0x2bc02e82cd02c6))) (q (q (w 0x25fa221c167032e 0x58c06b879f197a 0xa340b3805d032e 0x58e0b3805d032e) (w 0x26fc4bf8b4b0219 0x59c0cb87d10262 0x4c612182fe821b 0x65c3e889bf02e5)) (q (w 0xed4179428d82ce 0xd84373832b0faa 0x52c3e689ff092e 0x4c4175828d0292) (w 0x22242f087d712fe 0x2b408680df01ba 0x1f4422183e102c6 0x59c0b287db032e))))) (q (q (q (q (w 0x214044879e821b 0x1344a8816e82c7 0x65c166808500ba 0x25fa146c10d02ce) (w 0x43414680d702c6 0x17845dd410d82ce 0x91a146c0ad015e 0x6540d782d10516)) (q (w 0x25fc097812b028e 0x59c0b281970fa2 0x90c054412b821a 0x2b4057828d137e) (w 0xc94095897f02c6 0x4bc0b381970fa2 0x27ac3ec412b821a 0x1f6c3e8812b158a))) (q (q (w 0x4ae08682a902ca 0x1f6443881651375 0x1f440958065158a 0x43608682a902ce) (w 0xcac3cf8389077d 0x1f3406f80d70492 0x124424b816f02e6 0x5943ed81970fa2)) (q (w 0x31a43ed412b82ce 0x13c034412f82ca 0x37c06b832b0f3e 0x59c0cb87d102da) (w 0x13e3ec812b025e 0x6bc0b78491025d 0x65c0278b8b01ba 0x25fa027c7d902ce)))) (q (q (q (w 0xdc0b3804f16ee 0x28405180350062 0x1b4a027c10d013a 0x1f543eb855506e6) (w 0x1a6124891f0b26 0x874230842501a9 0x1a45c582cb050a 0x5bc5658add0f9a)) (q (w 0x41406b87c9035e 0x58c042808d16ee 0x65c3e8804f12fe 0xdc0b381650fb6) (w 0x28c03780350062 0x13e086809d0142 0x25fc5bb81290329 0x4340188167032e))) (q (q (w 0x13e3538217009e 0x2c82034cbf305b5 0x100c581409d87c2 0x2845fc887e8143) (w 0x15d40f388e50a62 0x172450040a38956 0x17ac12185910146 0xc1a051c5750146)) (q (w 0xb6c3338bf30562 0xb8c319826d0c16 0x28c65b80a3143a 0x6b43be40a383ce) (w 0x4a617d8a1c821b 0xcac1b38b190b2d 0x79c4df843b1686 0x7944c58a010aea))))))) (q (q (q (q (q (q (w 0x4be03788e08257 0x2e8420088671965 0xbec2ba81e717f2 0x1102095c12b143a) (w 0x17c05680b1006e 0x17e2ba8259010a 0x1dd43b684130461 0x2b63b981ad0ece)) (q (w 0x29b43f386490fbd 0x18cc30584df04da 0xbec40182e30146 0x219c0c441638256) (w 0x17ac6038491015a 0x17c119824d00ce 0x309465982f5032e 0x79c5fc82590d46))) (q (q (w 0x17e2ba80a302c6 0x2bf2033c5310141 0x15d40f38067150a 0x2bf42578ac480cf) (w 0x79c02f80670206 0x77c5a2405f8256 0x17c43f8afc8143 0x1b3c2928bde815b)) (q (w 0xab431786010dfa 0xb1c59e412b8556 0x11840c4416383ce 0x59e1748a6c82cb) (w 0x4aa10bc9cb0eee 0x88c4078979031a 0xb6c15881370392 0x1604174878311e6)))) (q (q (q (w 0x137c02f82350ba2 0x18cc305866704da 0x85c38f86f70d86 0x1de20c6c0a3015a) (w 0x58c1a7423189b6 0x58e2ba85e70b52 0x25e415882310255 0x58c171823f17ca)) (q (w 0x85c0c687670eea 0x9b438f86c30dee 0x8d42e8858109be 0x28e05180ad00be) (w 0x28742d48a910141 0x21ca050c5750bce 0x168c2d485e50922 0xf8438f86f709b2))) (q (q (w 0x25e46248bf2815b 0x8fc11b82db015a 0x9b405082e31006 0x28c02f8575052a) (w 0x1c7c37b86330c16 0x1f34591878480bf 0x1a6434f817a8143 0xcac22f8189112e)) (q (w 0x12b42488c2310aa 0x28e17a84af0956 0x1e344c98413105d 0x308c22f8189156e) (w 0x12bc19584ab0922 0x47c05182f5095a 0x2b623e8b248147 0x13a0b1c6510c65))))) (q (q (q (q (w 0xda4057417b8602 0x85e0d98022831b 0xa82118c2e311d5 0x6b43bb423383ea) (w 0x2dcc4598880846f 0x2e5c3cf423f937e 0x91e51687d1187a 0xe0446e84a9063e)) (q (w 0xe041fb8246849b 0x91e46e831f0952 0x1f645c28b490b85 0x218c2e887d115c6) (w 0x2d9431b428b8e3e 0x1f4c1458b0f06da 0x1f441238cb90faa 0xa3636685208517))) (q (q (w 0x218c2e183570ce6 0x1c7c46983a50936 0x1b443ec8b85112a 0x13c3e387cf09e6) (w 0xb1e26e87d70ba2 0x32e416388f50515 0x1f4402787d7048e 0xa2e02788f4848f)) (q (w 0xa2c4928af10f3d 0xf2446983f30e5e 0x23743e8832b0866 0xb2e02788950922) (w 0x1d3c29e822d06f5 0xb2c166c7d3116a 0x32e43ea855508da 0x19f44fa899b0fa2)))) (q (q (q (w 0xe9424d83ef0f52 0xf0402788d3112a 0x1f52165c7c70f9e 0x1f5c33e8555059a) (w 0xd44573881f0f52 0x17443e387cf0642 0xb3626e87d50f92 0x32e416682cb048d)) (q (w 0x234c1d2828b0f92 0x126c3e889f51336 0x13c51187cd112a 0xc2c29b8bb68597) (w 0x13c3e3879d0f9e 0xb2c1f2860d0cba 0x1d3402788d3112a 0x19ba165c7d1158a))) (q (q (w 0x1f4c6488985081e 0x137440887c70f9e 0xfa41f287d7167a 0xe9446e815f0782) (w 0x1f445718189158a 0x137409142cd8fb6 0x1f4459e8a090a4e 0xb4616587db0516)) (q (w 0x26943c2832d18a9 0x67e65c87cd033e 0x1f5c1f9872f0ca6 0x624248828b05a2) (w 0x1f44562874d15c6 0xb2c16687c90fb6 0x2254469871f0d2e 0xa2c0cf42d1809e)))))) (q (q (q (q (q (w 0x2b143a68ae30312 0xb2c16687c90fa2 0x2254469871f0d2e 0x11b4393419f809e) (w 0x10c451542f38fa2 0x104c13e434f881e 0x22d41a7866f0ce6 0xfbc1f9872f033e)) (q (w 0x23740af87c70f9e 0x13c4698895074a 0x6242df871f0dee 0xb4416587d115c6) (w 0x9f61ab84f8833f 0xbcc45a834f0cde 0x1f4c0cf87d7167a 0x1f6c16687c905a2))) (q (q (w 0x1f3c57181890596 0x23740af87d10f8e 0x234c44a83a50516 0x1c7c3618697009e) (w 0x9e417787ae833f 0x2e144f585a30b86 0x22d41a7827d0cde 0x1f1c3ce87cf0fa6)) (q (w 0x22541d288dd02be 0x1b0c431804f11a6 0x27d4474871f0dee 0x1c52165c7d50fb2) (w 0x19cc3668521176e 0x27ac2e18357041a 0x1e743e7849b170a 0x8363ec83a50f8e)))) (q (q (q (w 0x1f243e08c110311 0x622166c46d09e6 0x1f443e48c110316 0x2b020c5c32509e6) (w 0xfa43eb857314a2 0x21b43ed86710316 0x13743e387cf092e 0xf8438f86970922)) (q (w 0x62e027889511a6 0x1f6a168cb6d1905 0x225424882d1058e 0x2a843eb88d307c2) (w 0x2e1414642ef809e 0x1f643e387cf178a 0xbce5478658851b 0xa34337842b0656))) (q (q (w 0x13cc26e82ef033e 0x1f443e387cf0782 0x124446e815f0f9a 0x22541d2871f10c6) (w 0x13c4698aa10fae 0x242410a82c08793 0x322c2904215961a 0xb32200c431085a)) (q (w 0x100433787a90ce2 0x1a5c1d282150312 0x1c7c469828b10c6 0x174459e84dd112a) (w 0x13c3e387cf09e6 0x1f2446e815f0fa2 0x218c14642cd8b02 0xb343ed88950e3e))))) (q (q (q (q (w 0x1f6402784f30b02 0x32e410687d4859b 0x1f442798a230f9a 0x13c46988950f92) (w 0x10060cf871f10c6 0x19bc21883d90b85 0x218c0af87c70f9e 0x29641f783a50e3e)) (q (w 0x1f6444a88dd11a6 0x21b21ecc04f0fae 0x1f3c0c483d91826 0x1c7c34b88950f8e) (w 0x1f5c02788d307de 0x4fc2f9886c87b3 0x18a40c187cd01d2 0x2dc03787851972))) (q (q (w 0xf7462a874d09ba 0xd0c4338c3f1122 0xfbc397840107b2 0xa2c0cf860907e6) (w 0x13cc44a889711a6 0x13c3e3879d0f9e 0x3a63eb87c90fa2 0x269417c871b0f99)) (q (w 0x8543d881891716 0xd4c26e81290e5e 0xb3459e835107e2 0x100407486970fb6) (w 0x1f2438f88d3033e 0x3a646e87d1009e 0x13c1e483e511a5 0xa343ed412981d2)))) (q (q (q (w 0x4a443183e5167a 0x225438f88d3033e 0x1f4402784f308da 0xb82094c58101d2) (w 0x3fc113826f0286 0x21b4339861703ae 0x2cf400d83530faa 0x6243eb892b134a)) (q (w 0xaf415c886712be 0x1e743e788b9057e 0x124c46987d10f8e 0x231438f8697092a) (w 0x1f64306865d13ea 0x67c51187db02f2 0x8563e6804f112a 0x85449c87b510e1))) (q (q (w 0x856027819f0fb2 0x249a145c9370ffd 0x1e14145818910ce 0x67c34b865d042a) (w 0x1f3c3e6871f0c1a 0x1f4402787c70f3a 0x24e41ab866e842b 0x1f3c48c88b91286)) (q (w 0x218c46e815f0f8e 0x225446983a50e3e 0x18aa145c7d9009e 0x32e4165428d833e) (w 0x11b43e883c101d2 0x122a074c19f042a 0x1f5c09487d318f2 0x62407487c91542)))))))) (q (q (q (q (q (q (q (w 0x225424887d110ce 0x52c38f8697009e 0xa2c10a828d11ba 0x3a610a846d033e) (w 0x169435a82830b61 0x227a094c26f0286 0x4a407f85f300ea 0x19cc3d486ff0c2e)) (q (w 0x2694249801b06a6 0x234c44a892b0826 0x182438f86f70d2e 0xbbc3e94129912e) (w 0x1f545b2836d0c6e 0x31ec48b8ab90f92 0x16fc09281290f9a 0x1f3c0c48b4308d2))) (q (q (w 0xc7c02787c70f3a 0x1f6c257839d064a 0x1f22094c0e911ba 0x22d426d83c90796) (w 0x11b407483250faa 0x168426c8a1509b2 0x1f3c3378431085a 0x23741ce815f0f8e)) (q (w 0x1f6c094846d01d2 0x1c7c37b804f112a 0xfbc16887d68287 0x13c46983e10286) (w 0x3a446e87db095e 0x6f4093862a8287 0x3a446f88dd095e 0xfcc56087d6824f)))) (q (q (q (w 0x13c46981270e5e 0x49e07488dd095e 0x124c37b846f168d 0x225438f8c4307e2) (w 0x1f1c3e788b511a6 0x22720afc7d5009e 0xfac03984d511ee 0x57c27983cb0f92)) (q (w 0x1ce02784dd16ca 0x27a41f089a90fad 0xc2c33288bd09aa 0x26542f58b8b05c6) (w 0x12bc027856d15fe 0x1f6c1ce832500e6 0x96c33140738b7e 0x15cc2f582f91716))) (q (q (w 0x13c1f487d715fa 0x57e07488dd095e 0x17ac44982f91715 0x67e2578afd0ae6) (w 0x2d940c588b51885 0x3a41b683830faa 0x1f545b2874e8317 0xefc3e985530ada)) (q (w 0x1f5c1f7818b1196 0xf840af87c9033e 0x49c039872f00ca 0x12bc09481430f9a) (w 0x234c07487db11ba 0x136c1064073809e 0xd5c18e868d0d4a 0x234c3ec88630b86))))) (q (q (q (q (w 0x1bdc3e3839d0f9e 0x2e1444a849b0e3e 0x2d0c222804f1446 0x2aa44ec412781d2) (w 0x136409387d503d6 0xc7435d868d0d4a 0x1bdc2e18357178a 0x234c3e6849b10c6)) (q (w 0x111451188950e3e 0x1f3c3ec8b43170a 0x3a41ce804f0f8e 0x934446412780e6) (w 0x1cc51187cd01d2 0x4a602788d307c2 0x136455482c71169 0x1cc51187cd01d2))) (q (q (w 0x50e09487d7009e 0x1f5416385d30fa5 0x1bdc36181270b7e 0x50c4fa899b0e3e) (w 0xc743468bc50d9a 0x4a412387c907ca 0x1f3c4698a230f9a 0x1cc02788950936)) (q (w 0x49e3e380e9073a 0x49c1c3856b077d 0x1f241f5872f00ca 0xf8409487d7048e) (w 0x225446987cd0922 0x3a446e804f1446 0x1e9c1e7407380e6 0x49e0a28c6a81d3)))) (q (q (q (w 0x9ca094c1b514c1 0x23ec3e44143850a 0x1bdc38f415f809e 0x67e1738be88317) (w 0x18d2106c2b10611 0x104c5368b810bae 0x1a142f8421584da 0x93618087d0848f)) (q (w 0x47a139c2e31769 0x1924570826d049a 0x135a126c823023f 0x8c408f42838242) (w 0x13bc2758a491046 0x1384126411f83ce 0x78c08f87c505d6 0x161a08fc1e703d2))) (q (q (w 0x21c2cc41e387e6 0x1a5c224408792c2 0x103407281890e3e 0x1540b741e788a2) (w 0x305c44b404b8096 0x7a60de8ac680ab 0x12e0cb804b05e9 0x6ae38f826d0355)) (q (w 0x8c638786e309b6 0x9360ea879f0dda 0x220a145c22b0c85 0xa3608f845308b6) (w 0xb1e19284a90851 0x213a165c11f0655 0x47c43342cd823e 0xb8608f89be85a3)))))) (q (q (q (q (q (w 0x2832177c11f11c9 0x47c0054309823e 0x1e08f80068017 0x2b8a18ec11f14e5) (w 0x47c538432b823e 0xe7608f8b3c86a3 0x2daa1e4c11f1595 0x47c56243cb823e)) (q (w 0xfc608f86c687b3 0x2e0a200c11f1509 0x47c1a24403823e 0x69e08f81a6868b) (w 0x2622212c11f0ed1 0x47c2414429823e 0x10c608f8ba8885b 0x2cca219c11f12c9))) (q (q (w 0x47c4b84443823e 0x114e08f89b488a3 0x2c7a234c11f0c4d 0x47c3de446f823e) (w 0x70e08f81c288fb 0x315a241c11f0bd9 0x47c4a54495823e 0x12a608f85e08937)) (q (w 0x2f9a256c11f1579 0x47c39344d7823e 0xd6e08f835a89c3 0x2c72275c11f1111) (w 0x47c38544ef823e 0x148608f8abe89f3 0x1932055c11f0155 0x47c59d4525823e)))) (q (q (q (w 0x155608f8b728a63 0x29122c8c11f1879 0x47c4f845b1823e 0x175e08f865e8ba7) (w 0xb022f0c11f192d 0x47c53e42c1823e 0xad608f82b48bdb 0x13b2144c11f0511)) (q (w 0x47c65c44ed823e 0x189e08f8cb68c2f 0xf0a315c11f0d45 0x47c10e43c3823e) (w 0x47e08f823e843b 0x310a11fc44f0681 0x18be18a83110456 0x70a326cb370655))) (q (q (w 0x70e1a1838d1622 0x194e1898315130d 0x32fa0b4c24702d1 0x194a123c3130622) (w 0xc3c0b446538316 0x2a2a0b4c7dd0622 0xc3e2b4839d166e 0xd42167c3d9059d)) (q (w 0x98c4fa43118946 0x194c18087c684c7 0xc4c18a82628cbf 0xc4e1748ab284c7) (w 0x1e1c123869d13e9 0x314c15342478cbe 0x1bc4b58505062b 0x1f1c32f87870346))))) (q (q (q (q (w 0xb5418545058ca6 0x99433385050306 0x12f413186330c12 0x1f8432f87870346) (w 0x4cc4fc4263848e 0x98c07281e71362 0x1f8432f87870346 0x91c3f084ed048e)) (q (w 0xe1c184848a83cf 0x1e1c0f38168848f 0xb8446541698cbe 0x5a431787e483cf) (w 0xcec1c182ca82d3 0x1dc09f818284c7 0xc262548592827f 0x7600e824304bd))) (q (q (w 0xfc2282c8610305 0x1074165462f8846 0xb2c20e84288ca7 0x198e1ff89d68cbf) (w 0x10d6258843508a5 0x1762229c66b0891 0x12c624b88bb116e 0x38c05cc1190171)) (q (w 0x6943c14119800a 0x17665ff8a58834b 0x1f643e983e9110d 0x1a0c5178c588d07) (w 0x1e42f946838bb2 0x20fa346c16900fe 0x1a963eb86a3945e 0x6e45b146838d06)))) (q (q (q (w 0x14cc29b86008d4f 0x276c50c453382d2 0x240a2f1c5530bc6 0x2a9c43646bb94d6) (w 0x225430483e5027e 0x1b1e0b4889711a6 0x6022ebc6bb0bad 0x2a7a0c0c29d0c46)) (q (w 0x118461f429d86ce 0x187c32e8c4c8c47 0x1b363cb86bb8306 0x1b3e0a681510721) (w 0x18a40e283c711a5 0x20243af80ed078f 0x307431b46d38346 0x1b9e4d888391066))) (q (q (w 0x1cfa269c3e109a5 0x27b41fe84d3036a 0x182c56444d38676 0x210437c854d05e2) (w 0xbbc2d3877b0ab6 0x134c26c846f0596 0x10342488009185a 0x134e367847f0842)) (q (w 0x20e42f888d11149 0x69c03784d30dfb 0x11fe13686cf08fe 0xf5428781ed128d) (w 0x137441c848f00de 0x1b3c4d885f111a2 0x13d42cd85dc87ab 0x128c252884111fe))))))) (q (w 0x1b455a44a38922 0x234446284a30596 0x17c44fa8c430e22 0x122c4e18c1d0c1a) (w 0x137441c848f06da 0x1b9a251c6cf1362 0x123c1b684a30d9e 0x4a38d9e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,1117024664419754118),(7,657604719695413264),(12,130869909619354619324129294),(14,4868293348386008226625727820341388),(15,15436406921),(16,1117019163707261062),(17,10200817688),(20,10201292833),(21,7785300023),(22,136903090692231),(25,6752269527285920596103),(37,8117481710027910766625),(39,12214255649),(42,47834259308566),(43,936862535705043083),(44,8855256894083166822423),(45,1121528813870399654),(47,139104395567159),(49,113811735502881),(51,9335174030107010637969),(52,11585672299648100302898),(53,4462635249165255841924544411631760),(54,20268245034),(57,1490998),(67,7637663695530825400353),(74,510079659085119510680716787846),(77,1139531115805270173),(78,1712220),(79,42041297947469305047510936610424291382),(80,8043600158134588669966),(81,1139543211708235809),(83,8043496572600890507354),(84,66498631664601462463430801),(85,9335174025161289031864),(86,30238650351638),(92,8523382168583600005267),(95,986405979695562898),(97,515045021133498247701884706958),(98,8117414157133615882380),(101,126456119214201),(112,66496823753066854281781387),(113,8523413693780991590534),(116,100956448816204169169461262),(119,13355924651156800397354),(123,30226060373197189734989855),(129,10201727009),(134,136349911810081),(138,8486484171885462085662),(140,8523413695980551921811),(141,203423811911730),(143,1085496718383620314),(145,1044962122311057585),(147,50031470395403),(148,1135026962529230881),(149,4126125166683064166212123992908129399002726434),(151,9597411383),(152,138551150149809),(157,856757880895007686586643243027),(159,10551947481160811274251),(161,12685066419),(170,9298240006267967348906),(171,702641815480746017),(172,3691192342),(174,981871590588432527),(175,131955221250102),(176,66800826086393288456257672),(177,311),(178,16711360598),(179,3691225114),(180,67),(189,10670751777),(192,16926990841650492131721238),(193,1288047087694594062),(194,1288047087694561294),(195,1288079526508879894),(196,1753174),(197,371),(198,7674750846158937112716),(199,981902929555538066),(201,255045873673483131460744527882),(204,1080950782457413665),(205,6107160605),(206,55315034689386229911437448),(207,503638508511075218679651403236353859977250),(208,24830951459),(210,175925618778137),(211,986402131404865678),(212,9335137983717805637662),(213,6577340471),(215,56825306493165181198278796),(216,7932757553115999174680),(224,9150548947442320597127),(225,8892389116448727556303),(226,5839044630),(230,1630431714076123171),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(241,202317723697169),(243,1040453024387555530),(244,66496713050082214595928203),(245,194620672491619),(254,10847144912192706764806),(258,100066833784966),(259,716158662482206859),(260,1612345298024603689),(261,7302553858654636807934968194465862),(262,1441218405239021600),(263,9187564045975429071030),(265,8080385559347973898273),(266,562999987039297562),(267,1245217),(269,2028466291749479180071687822786578),(270,8154420248466060157078),(271,70427603630808318149271692),(272,8892371075658583056529),(279,11544125578),(280,70730646607331134005723191),(281,1396146124410241031),(283,126454307012641),(284,13430670897469796474912),(287,126457998794886),(288,1058470170803470504),(291,4766911016672049768654339180806282),(293,138554573168781),(294,70729466177844401495130194),(304,29059162144),(305,8671010162719537586375),(307,1085481323139809415),(309,573056111362946665226179782618938014498850),(313,1548344),(314,12081062034),(317,247614305056154502556540813318),(318,13208332681419567013961),(320,1819518574713471015),(321,981902930159788167),(324,8523364149783822516369),(325,58830784749582),(326,968387729607024782),(328,136904768463029),(333,1288079526508888095),(334,127008023060646),(345,1396182408629731369),(346,9187564043223227007144),(352,8523413693780991590568),(353,123324084749819051956928531),(354,66196436616743308373516302),(355,995411529884213394),(357,14228750536),(358,14228791499),(359,9187397384748381143208),(360,14430077081),(368,1810641),(375,139103053766856),(377,4888640140242243132118420277526729),(378,10604478497),(379,1135039057962598461),(388,1085497266796888209),(391,76473450479741744094830799),(392,626472924366164547869290889416),(393,172626681258013),(394,824256599484973088),(398,9335174027361318961352),(401,14430052505),(403,1085487920612253835),(404,1139531116678127770),(405,16711868620),(407,136904701452454),(410,12027664488512367419398),(411,12027736546106405347334),(414,69823399137573463825432678),(416,126458200121478),(418,1040449725315334286),(422,8486470663288824971398),(423,53882311598165),(424,76473745650166570851860680),(426,14942159955973921456143),(428,8560329705974331482318),(429,121509995208846),(431,1666456662804455479),(433,32988167667738),(434,435805674616520401644369838214),(437,139102986313901),(439,43432857034778),(442,12765556771658379026443),(445,12175256455500821782538),(446,12175328513094859710474),(447,16175046832),(450,1134987379708313632),(456,131951999811696),(459,70730241085243671794827402),(462,139104396075212),(463,50032946708506),(477,1139523417747366029),(478,968361341193633816),(481,7933054828629254725777),(483,391856600438267926),(484,121510733349021),(485,139104597410001),(486,1504246261309063182),(487,1504246261309030414),(488,1504245711217672206),(489,563000537063587866),(490,594281042403685050802269970544),(492,16711778457),(497,1585317101915709472),(499,66528037429321),(504,986406529988247702),(506,113260301500449),(512,139103053611165),(513,968387729405624455),(515,131955422773392),(516,1657391190910009447),(517,138552290164768),(522,1139477232419799072),(525,12470404365078758055954),(530,98968060395688),(532,1139531116342493384),(534,1139531116342476954),(536,76473081472792229632860314),(537,132505379938511),(538,9298154428528460398742),(542,75264524642103368145567896),(544,1139540462124204220),(545,14832722120),(547,188022327492678),(548,188022327492630),(549,188022327394326),(550,1135020357942763546),(552,16980254908),(553,465522895184270647144995823111639943692294),(554,9335151499467107565724),(563,435578046347496529336510875421162837581830),(564,76473450484245341574242449),(565,9150553451042148909206),(567,986399382491603098),(570,5276219201331243794450),(571,657604719695413281),(572,1558296054712647711),(573,1558296054712582170),(574,76473708761179823500034248),(575,479157454150338758170103348226884209868855),(576,14832787611),(577,76473708761179823164465352),(586,76472638732920062094139546),(588,8892393622246639878282),(589,1085466478256726161),(591,68724845707293),(593,8855423559161592569968),(596,132505379938449),(598,9187518998432672465041),(600,563013732344225824),(601,76171514195260712118812839),(603,68727262109756),(604,129207784546474),(605,193519348686880),(606,3506207),(607,7261726632732959085979889155498082),(608,1139547061341741282),(609,119861197004935),(610,1139531116342124698),(611,10551929453568162258958),(612,43432857034774),(613,170428060852262),(615,23623073872),(616,23623073824),(617,3925257865064391933871252506945329664428474418),(618,23622975520),(619,9335137998013873062076),(622,1917155),(623,1884387),(624,75264266383184937218597068),(629,116562259992721),(630,129207784661199),(631,9335137998014544224463),(632,9335174032310597722319),(634,1414268831929294898),(635,15089887045795744907298),(636,1058470171944542347),(642,252219173399379982),(645,113260302041103),(650,1657386792527913033),(652,563016480452206679),(656,98967590600871),(657,7464223873909382567510261274869794),(658,986403230782185611),(664,1067469673812541582),(665,247615513834292062811819606041),(666,1080992019110232232),(667,2751725593),(668,9150666051479267508390),(679,1062978719843696715),(682,132506722214088),(685,130306826485965),(687,767614100285683726121861111835),(688,14351864145615215878150),(689,277331515939561726010775109666),(690,307042076882487431396084695084),(691,2515296122368783587791313867784198),(696,1058458625931321514),(699,1121528812594897041),(701,9335174029561348718773),(702,111230326070596813047300186),(703,1135039063399170220),(705,126454441230369),(710,9335174030106943537182),(712,986402131270672523),(716,711649014735487009),(718,11437508292489815449622),(719,13355924640160543039530),(728,9187564045424532250829),(731,9335137989766931775669),(732,1117027413601517748),(733,136355885252788),(734,16913440948),(741,1085494517749383337),(745,1058466322848104590),(747,9335137998015014060238),(748,1117005969499996192),(751,8389492828),(752,1121528813870358728),(753,911200342659676513356296888399),(758,9335137998015416565948),(760,424),(761,14351864145614343323654),(762,8486466158039661658246),(763,14499438098204019736582),(764,14647012050793696149510),(765,14315123789751604543522),(766,14942159955973048975366),(767,15089733908562725388294),(768,15089887040847405711394),(769,563016480049299488),(770,3449143),(771,927828395126538267),(772,3514655),(773,3547451),(774,413),(775,3186959),(777,3318031),(778,1080950782457413659),(779,129207314800844),(780,118477903405421912725274630),(782,117276946786430853025415202),(783,3383583),(785,8855477611153751400601),(786,23879015370781403396653070),(787,1139547061341741275),(788,17594266599438),(789,1139543212648005808),(790,409868250168680467),(791,986406526230118547),(792,14499591248083033849922),(793,432),(794,7785300018),(795,58830784905258),(798,32988167716896),(799,1504264403250921486),(800,29922832695026112912244742),(801,56628540162062),(802,1630362445917413455),(803,3547439),(804,7181140018),(805,29058482214),(806,1121528813870309583),(807,9335169526511544434832),(808,3547447),(809,986406530055766216),(810,481928594864726042),(811,2515288693821595278891962281033762),(812,8634067138824977891532),(813,1117024664486985827),(815,9335038907826619105480),(817,1085485721588998279),(819,3547457),(820,30790016974870),(821,2028471242300489109506482273075206),(822,3187043),(823,2515266406971510306941989988876316),(824,3187015),(825,14942313105852063088706),(826,15052993570294320398402),(827,3219805),(830,3187019),(833,9150666050928169631776),(834,3481935),(835,3514703),(837,1396182411850997810),(838,1751943688038268943),(839,1139543212648169648),(841,2150187985563742832928427178475552),(842,130880535097076109283704864),(843,3449175),(844,3514711),(845,166031557738513),(846,3416411),(847,3514715),(849,1117024656499859488),(850,1117024661197946912),(851,5866771763054372855950),(852,1441290434659532832),(854,136355549880497),(855,544999333566218272),(856,106397794961001806547247174),(857,62129386946592),(858,4026941466),(860,711649014735487006),(861,623994321104897108049553211406),(863,8389017642),(864,810742502202261534),(865,3449191),(866,3481959),(867,247615513834305568113009352727),(869,5131996854233265222068037177450550),(870,623994321178882286708527939598),(871,1080984317495238768),(872,76171514199766513923932342),(873,8855401009271242612767),(874,113812943978638),(875,3481963),(876,119856968712225),(878,1085494517682487497),(879,9335169515515353694236),(881,1035908187906162790),(884,8043748777478558138458),(885,139104597278781),(886,1040455772025569414),(887,26296202859679909463449626),(889,8523413693231168536710),(890,3416435),(891,3449203),(893,1080944184179867760),(894,131957099724814),(897,7637672709877644050571),(899,23622975519),(900,1040449725315760270),(902,1116972981198831736),(903,1053922586415644778),(905,68727597662268),(908,9298240006262598221958),(910,131955220938833),(911,420),(912,10551929453568162258970),(913,56630956449871),(914,129757607059595),(916,86871888756769),(918,15237947467412210933847),(920,113259361976353),(921,1116992773615460380),(924,252231817850249238),(930,542279700448223087761007190156),(932,32989040082969),(933,136351656902688),(935,59380809392170),(937,8634112167667311427626),(939,8486484118005969707050),(940,208915598835820),(944,13356496678132961345566),(952,1135043460169924701),(953,119857237147681),(959,138553096110173),(961,175925618802717),(968,1058466873409265803),(975,819735405792378934),(976,111230473644551597720403998),(978,927821796849270862),(980,14315123807345938333762),(982,981864992377716826),(997,1855551773738754108),(1009,1139531660124422176),(1011,1139543212648317117),(1012,69521278376644494559953030),(1013,7181320245),(1014,136123914014982089956113005037780050460678),(1017,927840490828922958),(1024,203424282624101),(1025,1121528813870096557),(1026,76473745668169972097417368),(1027,1058470171944599757),(1029,94909310735715788762038298),(1030,13208413754460539248678),(1032,9187564043226314358990),(1043,3758546966),(1045,1080963976328511510),(1058,68722832416794),(1059,3245579248065938547540564530970642),(1060,119856431841313),(1061,128652524994593),(1062,196819561537571),(1064,113813011112078),(1065,7181099034),(1066,119857371365409),(1067,1288079523354763286),(1068,10552654622726823018518),(1069,770202407363797126),(1070,1058459725644046478),(1071,856755455849084218238610710554),(1073,3449209),(1074,3088705),(1076,3383599),(1077,1693419988130340967),(1078,14315123812294747291714),(1079,3088695),(1080,8121122872),(1081,6174670880),(1082,128653464518689),(1083,128653061865505),(1084,1080950781651853342),(1085,58830784872486),(1086,66528239034471),(1087,1810464),(1090,1630427866859126826),(1091,66528037625936),(1093,3547423),(1095,166033168457770),(1097,1121528812259319953),(1098,753696),(1099,428),(1100,62265509529822132948951066),(1101,131951865233469),(1105,8892312527214696603738),(1106,20267753486),(1107,27649507360),(1108,1396182408629731366),(1109,21475860536),(1110,1040455773166289031),(1111,139104596893867),(1112,1135039063399309484),(1113,1139543212648366288),(1114,1053968768856514614),(1117,193522435842080),(1118,3514721),(1119,1139544861982810317),(1120,1080983771161509969),(1121,414381199000338458),(1122,3416379),(1123,1134987379708313724),(1124,539769061058762446553242501160),(1125,1040449725382910154),(1126,1139531116141191322),(1127,129207784521866),(1128,3481903),(1129,655392),(1130,990912328102027403),(1131,68727597367328),(1132,20871315488),(1133,1058466873409249419),(1136,6912663566),(1137,8486430102296889712670),(1139,170427993604118),(1140,3416445),(1142,1139544861982433437),(1143,8892141388778314014750),(1144,2211005499581924213504224828604426),(1146,1712160),(1148,9298280537558256320614),(1150,120960977649866),(1151,16912711741),(1152,126454307012669),(1153,1139543212648267957),(1154,139104060407840),(1155,1053929181136314398),(1156,1040455773166624934),(1157,1121528814205984944),(1158,1080977170870444062),(1159,1058466873409716429),(1160,9334975834338937225364),(1161,132505111175335),(1162,8117553796209922244754),(1163,1139539913039593677),(1165,3481969),(1166,172630640795674),(1167,129206173802669),(1168,199018853261410),(1169,450585),(1170,1040445877024596103),(1171,1441288232415461408),(1172,1711436585998450748),(1173,6107619350),(1174,64987400504012844940984455),(1175,1139544862318485692),(1176,1135026963468754974),(1177,1035947773277192231),(1178,262471398731836522570574807046),(1179,247615514129525548478720376863),(1180,8121024568),(1181,62870046267196970477142156),(1182,9298212975317508284491),(1183,247607957162471252242194317318),(1184,145657469730896576173971670838614411132946),(1186,1135043456143368222),(1187,166033436753934),(1188,1117021357562339383),(1190,68722295570446),(1191,1810463),(1193,1035927979517337616),(1194,100954161428869262558674958),(1195,1396172513092231218),(1196,170428060852246),(1197,136349642858551),(1198,1080990366620844071),(1200,10604380193),(1201,1139539913106628796),(1204,129207784136843),(1206,129207784038539),(1207,129206643695786),(1209,175929981067296),(1210,131951865233441),(1211,136350046027809),(1212,1139543212648317098),(1213,29),(1214,1121528814205788361),(1216,1139544862318485724),(1217,188022595969046),(1221,16645005492),(1222,1540278906014392339),(1223,13651730146204387655762),(1224,139102986403957),(1225,1139543211507310793),(1226,139104060407989),(1228,76473708761182573486997692),(1229,3416427),(1230,262473514573395310948597170186),(1231,134704537428114),(1232,62476251402708055010567875212901515298),(1234,188022595969094),(1235,1085497268072218825),(1238,118211594018951),(1240,1058466323049865370),(1243,986372986628210710),(1244,114363102093451),(1248,1085485721589465289),(1250,9150670557827942711496),(1254,12618036867212570648598),(1255,1040455771018895529),(1256,6174507040),(1257,1058466323049431179),(1258,486447589735653418),(1262,139104060407869),(1263,16980476117),(1265,1085497268072161425),(1269,8389599288),(1270,1058466322915647686),(1271,118211594494102),(1274,416),(1275,3355787290),(1276,17594266632214),(1277,13208337187767973437495),(1278,68725584314442),(1279,981899631557959818),(1281,8634067138824709456076),(1283,544756488992145071750031548561),(1284,1121528813870252208),(1285,226507515756569),(1287,1121528813870252205),(1289,1504253408134668358),(1291,1139539913509298381),(1293,1085494518957400233),(1294,1139547061341356205),(1295,126455716831366),(1296,9187564043219535364128),(1297,8389353504),(1298,563009332418183197),(1300,11437373169657520209951),(1301,7785431122),(1302,114363102478471),(1303,8120623136),(1305,8486466158589753508040),(1306,202317723697231),(1307,9335151511563212128460),(1308,13208413754460270772294),(1309,1121523315976364201),(1310,7584153680),(1311,1040455772629557383),(1312,1548320),(1313,1414189112973738015),(1315,9298276032309361516649),(1316,129758144512172),(1317,61479147827040502342054075154961858594),(1318,8707921672962785788108),(1319,12322934004626561294410),(1320,1121528814205984976),(1321,175925551693849),(1322,563012082808258592),(1323,1085481323139948679),(1324,458784),(1325,55616380669045303061651592),(1326,8892393607397393236000),(1327,344102),(1330,4026875930),(1331,9298240006267967611082),(1332,203426093613138),(1334,4026982426),(1335,517249969260297448407461202620828797698114),(1338,66528037625912),(1339,136355885252797),(1340,8671005660219421343883),(1341,9335169523212002951373),(1343,7383693401798483610300883088785451),(1344,13355924648408021327914),(1345,127558852821031),(1348,307042983687456028022492430370),(1349,139104865845468),(1350,11807033183452638183479),(1351,1085494518957662409),(1353,9298244509318241714317),(1354,10552519508132475691030),(1355,1121523315976626377),(1356,995410430440046736),(1358,1044962120432017577),(1360,7583948832),(1361,50029926801430),(1362,127558852821063),(1363,117570471175457090184601610),(1364,1085496717980950733),(1365,1080950781652107279),(1366,1292580927314640918),(1367,1062978718233239690),(1368,128657490919467),(1370,127008761258150),(1371,139104396075209),(1372,990912328907784394),(1373,124806650757288),(1377,70730278001254219290099916),(1382,226506979254304),(1383,203417436438547),(1384,1504246261309030431),(1385,1044962122311057576),(1386,1139544862318362829),(1387,166030081343529),(1388,8671005660219421368459),(1389,1085496718383489169),(1390,995415378242396298),(1391,1085496717980852429),(1392,491552),(1394,1058470171004977307),(1395,1121523315976560841),(1396,1044962122311319758),(1397,819742001720664094),(1398,1139539913106604205),(1399,175930249510944),(1401,21475860512),(1402,828762947891413043),(1403,1139547610493149365),(1404,1062978720111353899),(1405,6125540270296067348021251699720226),(1406,1139543211641249949),(1407,1139539913106366621),(1408,130869909619366164330332174),(1410,130306826453197),(1411,1135044010865787060),(1413,1121521114201645228),(1414,1044962122311327951),(1415,1035945575999725770),(1417,990912328907743437),(1418,1024032),(1419,203421664428114),(1424,753744),(1425,50029926801422),(1427,381),(1428,1053941280395296874),(1429,25233924197),(1430,13208413748962376736809),(1431,1035941176207327271),(1434,1058460275534078091),(1436,1058460275534569670),(1442,9187564043226314096808),(1446,1139539912234213546),(1448,1630361895557480459),(1449,1044962121035997319),(1450,14631461010),(1452,1040449725315375251),(1453,20605488376131206670254114306051637282),(1454,100067437764751),(1455,76170444013849974603464852),(1458,128655074705451),(1459,170431214977079),(1462,9335174030110165172429),(1463,7181058074),(1464,1630433370859986986),(1467,6715331001493094449206),(1468,129207314800841),(1469,194070379642930),(1470,579421832554398342737652990090),(1471,1117019163639873575),(1472,50583642497050),(1475,15089733908563597942790),(1476,175925417476121),(1478,13429788193594314154028),(1479,1558296054712688714),(1480,1360215740929785870),(1481,235851351777350),(1482,262466865186225991416331493382),(1483,120960977551507),(1484,1139544860908757149),(1485,71032730812578762820239498),(1486,50180385245267462592221979176201240582),(1490,911233885738926308899611574316),(1493,1558295504688332826),(1495,1396163716931960851),(1497,5111707026057354508643886771110033),(1498,491576),(1500,1360215745762869262),(1502,72543223797119520225738892),(1503,131952066560054),(1505,131953677172766),(1510,6125540270295956658545212006924322),(1512,1058466873409659027),(1513,1058466322915647623),(1514,1288047087694594065),(1516,1121530463808970936),(1517,66498483964537087903039633),(1518,1139547609620979900),(1519,112443752373287389384572978),(1520,1139543212648267893),(1521,6493974569610130817039),(1522,4026990624),(1524,503638508511075218679651362702857299361826),(1525,4125806661722728191423704147751769030407815202),(1528,8080601732130087682126),(1529,136355146301483),(1530,1044962121572728967),(1531,981897979068268571),(1532,10470162465),(1533,206716307046455),(1534,29058629664),(1535,1117005969499996217),(1536,1121530463137374361),(1537,1139540462795194525),(1538,1080962878159519856),(1542,12765628834200420999199),(1543,14942272563556993163270),(1544,103375185313604048674996296),(1545,117580653989886300183445576),(1546,9335174030110903369933),(1548,8117414156033902870561),(1549,199018785882147),(1550,131957099724843),(1551,86447494243330724112629774),(1552,131951596797985),(1553,10604445729),(1555,23690977312),(1556,66496823744058005826723980),(1557,1135020366264770638),(1558,1058470171944542346),(1559,1139543212648317100),(1560,409875396994261014),(1561,8671005666816961405067),(1562,1135026961186545691),(1567,9150666051479267893455),(1568,138554169589803),(1569,58830449360938),(1570,1116992773749678110),(1571,193521630437408),(1573,1117024661197946937),(1575,8670987639219748421766),(1576,1139544860908814445),(1577,1515552),(1581,262173),(1582,56630687948822),(1583,1080990361923182691),(1584,175925618794525),(1585,8855405529915917942896),(1586,1080961227147001990),(1587,1080983764852793371),(1589,3691331610),(1590,1139539913509404845),(1592,1058466322848489614),(1594,1062978718434410635),(1595,6493965560761608634401),(1597,1139531116610969805),(1598,1441220608355917856),(1599,1085481323139833991),(1600,9335038905074752634913),(1601,1139547061341610189),(1602,1080977170870697999),(1603,64987511238522682488291475),(1604,1540287703248683087),(1607,8486322015906839584791),(1609,123323420671525001649209376),(1610,1116979579207491614),(1612,121504424468540),(1613,11807033228536776048672),(1614,12322906976431257542670),(1615,113260167282749),(1616,7181139994),(1617,981868287690743863),(1619,981884777949028379),(1620,19260997664),(1621,136349106503713),(1623,8389484599),(1625,10470228001),(1626,166033437286455),(1629,1932087675817869326),(1630,5903674260600472608903),(1632,1558295504688332831),(1633,130869909619354619324129297),(1634,8486213909175555719201),(1635,9150666050924947570721),(1636,131951999451169),(1637,3689646071011162185745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2388961 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbde21683c905ed 0xbdc19d809d07b9 0x1b3c245849107aa 0x17542f78840813b) (w 0x16a41b685410aa6 0x103423f8635091a 0xb8c35586d7013a 0x192408c860d0be2)) (q (w 0x1b3c41c84dd183a 0x13645bd409d84da 0x30b40f3840d09a6 0x2745e8838d1362) (w 0x27613686cf0012 0x25746168c1d14bd 0xc043eb809d09be 0xbde55581198012))) (q (q (w 0x1bf42e981190125 0xbdc3678009000a 0x297c0f683148233 0x33418087970346) (w 0x169a066cc1d01a6 0x1f5c136809d18be 0x20e44fa86f5019a 0x1854366409d881a)) (q (w 0xcec2378199019b 0x1bc04684df0862 0xe342e98c2d13da 0x108408c84eb013a) (w 0x27625186cf0012 0x1fe2069c4db1071 0xb2a08cc7970da6 0xf24245890f0842)))) (q (q (q (w 0x1eec64280188333 0x18cc0b48797104a 0xbde3cb809d0346 0x65c0ca806f1601) (w 0x5a4423431582d2 0x6ec38e88d287ab 0xc5441287bb07aa 0x27441287bb016e)) (q (w 0x1b3c17b81050c66 0xbda04ec2f7177e 0xabc52c42f78602 0x16431788088863) (w 0x27417b882b01ca 0x2340ca409d8d9e 0x226c18541bb8376 0x19741ea8197036e))) (q (q (w 0x20943dd80b70c1a 0xbde18087d7020a 0xc043eb889b14d9 0xbde17b8133028e) (w 0xc0417b80591055 0x65c21843d59012 0x51c1ea8117032a 0xc043eb82f70ebe)) (q (w 0x226c09b8a6c85ef 0x1f5c04e88170ef6 0x2e2429941378602 0x4dc23a82f687ab) (w 0x1eec05b83010fae 0x332a09bc169104a 0x9b40c042f782d2 0x29fc540418198ce))))) (q (q (q (q (w 0x5a42fc443186e6 0x60b4800088eb 0x17fa23fc1690bf9 0x5a433744a382d2) (w 0x134e0b48672894b 0x19d2299c1690f51 0x5a4318459b82d2 0x17560b485f28ba7)) (q (w 0x1a4a2eec1690bed 0x5a45c345f382d2 0x64e0b481928bef 0x2e722fcc1691341) (w 0x5a41aa45fd82d2 0x17fe0b48aa686ab 0x1582318c169127d 0x5a42b2456182d2))) (q (q (w 0x19be0b48a6e8acb 0x62339c169181d 0x5a42b3401982d2 0x19d60b48b008acf) (w 0x1fb2349c1691281 0x5a407b46cd82d2 0x1b3e0b48c9281ef 0x119a369c1691985)) (q (w 0x5a410d446782d2 0x1b9e0b4886c8437 0x22620b4c169126d 0x53c05f46fd82f2) (w 0xc2c16b82528dff 0x191c38ac1830e17 0x225c31986090cce 0x199445e84d48e37)))) (q (q (q (w 0x2b82393c3e115e6 0xc0417a472f91fe 0xe3c0d347698e5e 0x1db61b083d6834f) (w 0x2fc1c785910672 0x1da40a7838f0012 0xbbc24a876c8b23 0x2405f848d0652)) (q (w 0x1b523b4c591071e 0x110219cc2ef0672 0x26e442885311482 0xce4243841d05ea) (w 0x53c2c88301071e 0xe3c47e8769009a 0x110442882ee8883 0x16441c78769009a))) (q (q (w 0x3ec55687208883 0x1f5463e883a8a63 0xd842924591907a 0x8fc0d3838f07ae) (w 0xe3c001848d03ce 0x2405f838f091e 0x137c27c41a7871e 0x1d9424f879a847f)) (q (w 0x254c43d873a893f 0x182424f8bd50e7a 0x10cc20e8429112e 0xf6c2fa832d07c2) (w 0xc9c1ef872910a2 0x4cc220838f0006 0x69c0a9804d029e 0x155c1bd4327847e)))))) (q (q (q (q (q (w 0x128c4908c430d02 0x22d43ea87d716ca 0x266c07d80f30f3a 0xce42f5449f93ea) (w 0xb7c3ed855305c6 0x1f545b2880b1242 0x1340a78133116a 0x27d44cd86330c16)) (q (w 0xce611f8441034e 0xce442981670ef1 0x60c009849f0312 0xf0444b89f90c12) (w 0x53c099803b08da 0x11040d3823f064e 0x1e1442987948077 0x2b40be8bb882cf))) (q (q (w 0xec02786330c8e 0x4cc220823f02ce 0x2b201dc1a702a6 0x62402780fb0266) (w 0x1341c7803b0e12 0x10a2056c441034e 0x13e43cd84d90236 0x1c7c3ca88450dee)) (q (w 0x2b43b2885304da 0x54c0a78133009e 0x69c026838f10a2 0x28943cd40ad8882) (w 0x62c2d3840d0852 0x13e42a684d90aa6 0x4cc429826d0f2a 0xf6c1f0885100a6)))) (q (q (q (w 0xe3c2208785015a 0x54c0a78765009a 0x1bac532411b834e 0x10344cf853116ca) (w 0x4cc004842905de 0x2b41ef832d10a2 0xec38481890236 0x69c220804d071e)) (q (w 0x1f6c1788a6482cf 0x27e20becb650ed6 0x4cc0b3817d01f6 0x62408d80ad029e) (w 0x1341c7803b0e12 0x185a01dc441034e 0x1341ed803b12de 0xee1c781a700a6))) (q (q (w 0x75401d8bd1189d 0x1e6a029cb970076 0x99406a40ad8346 0x24f461a86248237) (w 0xd4c1d2866a82cf 0xac42ce85c482fb 0x69e1708b388317 0x100a11fc2e314d9)) (q (w 0xddc5a841218242 0xb6c02182dc85e3 0x1ad414c89f88087 0x1b1437b812a8533) (w 0x1c7c52c84db05ce 0x28bc58a8ae10be2 0x4ae3dd88251072 0x3ae15780eb0301))))) (q (q (q (q (w 0x1fe2095c12b1065 0x2094095862301ee 0x3ac3af84dd0f76 0x9b463386ef0312) (w 0x3de2ea85fa81d7 0x2f4c095c38d00a5 0xc9e08286a68303 0x182c4ac830505b5)) (q (w 0x9b438f86330c0a 0xccc65d88968673 0x12442f5893086ef 0x11063558c46871f) (w 0x127e17c84010b6d 0x11fa27cc25b0b95 0x23041e7452581ce 0x1754373453192aa))) (q (q (w 0x16de2ee86188b3b 0x132a2e5c2031159 0x13a42fd416382c6 0x89411485a30baa) (w 0x18c230cc1c904da 0xb7453282250452 0x75a312c6330c16 0x5041e9463186aa)) (q (w 0x58e0fb81628cd7 0xd12340c2b31495 0xe24237428d851a 0x1bae0da87428dab) (w 0x18fc4f585931895 0x1a1c37580dd0262 0x225c545816f02e6 0xdb41d783b1059a)))) (q (q (q (w 0x32ac16384c308de 0x26b422d873117f2 0xc040c8832305a2 0x1bc044809108c2) (w 0x17a2048c197000a 0x16a4375840104e6 0x32ac158887113d6 0xc8c180804f08c2)) (q (w 0x6d439d427397f2 0x17944558a46858f 0xed41d985a91066 0x2bc2e289390952) (w 0x20d411b80650562 0x1834382865d032e 0x430d8100859b 0x11144ab829f0176))) (q (q (w 0x20a4312410183ee 0x4041588305055a 0x238444781c9007e 0x13c31986510c8e) (w 0xb440278011059a 0x4940bc846108b6 0xc40ca81330602 0x65c08e809104e6)) (q (w 0xb8c4c888fe8203 0x52c1368a6d0c6a 0x115c206818f0902 0x13c09981010692) (w 0x65c0488301032a 0x32ca048c11d000a 0x4060cb81950296 0x404139c0890205))))))) (q (q (q (q (q (q (w 0x4741a4818f0122 0x2441394101800a 0x244429887684e7 0x6540998301009e) (w 0xb360cb811d04e6 0xe52240c0910205 0x52c0c789ff0186 0xb3446784811966)) (q (w 0x137c13981950806 0x4740028003032e 0xf22048c1010122 0x308c17a80c38646) (w 0x154c51a41018122 0x9ce4d68485077e 0x96c5dc819d000d 0x9cc26f8cc9119e))) (q (q (w 0x9408980030a1a 0x91430686e5004e 0x191c4d68485077e 0x1bc04583f50c66) (w 0x19405a8101015e 0xc40cb82f505a2 0x9e04889611846 0xefc013858b0d59)) (q (w 0x118408089ad090a 0xb4403280af016a 0x308c018819705ea 0x3322013c09112c2) (w 0x1a1c237836d0c7e 0x90c003825b112e 0x9c3a2817301ba 0x2d4037808b07ea)))) (q (q (q (w 0x117c1688065015e 0xc417a8101032e 0x130c0488c2312c2 0x1940cb8031015e) (w 0x2444b082f505a2 0x3312013c0911846 0x11844bb83e10692 0x308c22d84a91992)) (q (w 0x2d6048802712c2 0x244611811308ad 0x25dc1f088868203 0x116c2548cc908c2) (w 0x24401389611846 0x16ac32d8a2a8227 0x179405681130b06 0xb8405a8101081a))) (q (q (w 0xb441da846112ee 0x2584611845b0952 0x118453b8091004e 0x2d60488c2308b6) (w 0x80c206802b009d 0x14441a4850d0202 0x16ac44385c30b06 0x17bc30680ad0e0a)) (q (w 0x2d40bb80dd1316 0x12a41db83b51992 0x118422d82d112ee 0x308c17a896105c2) (w 0x65c048802707c2 0x108c0a68488804f 0xac46a85988057 0x308a015c2f5004e))))) (q (q (q (q (w 0xae17a802b0186 0x108c0a68c810159 0xe24168409185ea 0x9c0488599016b) (w 0x4c2048c02b1846 0x1740f4817301ba 0x2d605a8c228203 0x30c0b8828516bd)) (q (w 0x166406b8423190e 0x308c0138197016a 0x24410985d105ea 0xae01382f50056) (w 0x24608b81510c5d 0x1bec1688aa90499 0x7541e8863f065a 0x2ad411840b58602))) (q (q (w 0x2d41b6846f119e 0x10340e788970d0e 0x6541f887a500de 0x3c01183bd0376) (w 0xc040da81b3009e 0x65c048802703aa 0x117c23740b58056 0x65c087819500a2)) (q (w 0x81c07281588187 0xc0402780230206 0x2d601580b50186 0x43c0ca808502ad) (w 0x9c05a8cb317f2 0x2d601581970122 0x2d40a9814b02ad 0xae013802b0122)))) (q (q (q (w 0x16a42dd82770d01 0x23fc08684551656 0x29b40e4822505c6 0x1bdc635826d10a6) (w 0x18cc38f87050ca2 0x9c1a684f30c1a 0x116c02781330056 0x29b205ac0d11966)) (q (w 0xd6c1d78a8b11fe 0x118405a84eb07b6 0x13c4f7845b0596 0x43c5fc81910602) (w 0x56c06881331966 0x1dd418a40b58056 0x2dc31981ad0ece 0x2d4180804f02ae))) (q (q (w 0x2d6659810f004e 0x136430c84190b4d 0x132c4b481ef03ea 0x6b417283050ef2) (w 0x18cc38f86510dee 0x214c1368a6d18d6 0x13ac1ed40c38266 0xac06187728227)) (q (w 0x2140ca8301009e 0x32cc0878bf9016a 0xa436c40b5832e 0x4c6015845b0187) (w 0x54608780290dd1 0x1c3a0abc14302e1 0x297c1e1822b10ba 0xa2435386e303ee)))))) (q (q (q (q (q (w 0xc040278027040e 0x15c1e14159811a 0xac0ac815109d6 0x2c410c803882a3) (w 0x43c10b4039815e 0x30e01580c282b3 0x8fa0adc1471851 0x65c0b781770266)) (q (w 0x27520c8c301009e 0x1c3c1df822b0aa6 0x7443d284b90736 0x65c0ad87ad03aa) (w 0x81c0a8802b004e 0x1924387421380ca 0x231c2a5826d05d6 0x18ca10cc1d503a2))) (q (q (w 0x1edc4108231862a 0xb8c557826d0c92 0x51c06b81af047f 0x12bc1dc8219016e) (w 0x9c061821315ba 0x5641038301009e 0x194015813102a2 0x8fc06241af816a)) (q (w 0x3160cb80b7028e 0x1a1c6328be31939 0x6445948897025a 0x76c0ec80290a96) (w 0x7540e887a503ba 0x9c0cb80c50f5a 0x544180804f0056 0xeac25483b5040e)))) (q (q (q (w 0x1940d783e10766 0xa605a813102b2 0x85a062c9ef0595 0x1c0a014c02905a2) (w 0x69c16841318292 0xb1c071834309ba 0x40c013829511c2 0x11dc0a3819500de)) (q (w 0x65c0988301009e 0x38e081810f004e 0x9c0cb81470129 0x40c087802708ee) (w 0x54615889ea812b 0xee438e8a511956 0x1a1c3758435079e 0xcfc44b8a990802))) (q (q (w 0x1bc3f4818f065a 0x5241808195009e 0x38c39880950012 0x40c0878027032e) (w 0x225c343853081c7 0x15b42b9818f065a 0x1cc4004824905fe 0x5bc0b9828f00de)) (q (w 0x40c0878195008e 0x2540a4802b01c6 0x56605a81970052 0x18343558129099d) (w 0x1440ac83bf07c2 0x65c0a48195008e 0x38c04a8103021e 0x4a6014802b016a))))) (q (q (q (q (w 0x4a456a84611315 0x1440ac83bf080e 0x11c0b78173051e 0x38c081810f032a) (w 0xa404a81490056 0x40c16880b5032e 0x4bc1ed40478052 0xec41db88cb058e)) (q (w 0x13c168847702b6 0x38c02381310602 0x2d40148103021e 0xa60158027032e) (w 0x209a023c2eb0e25 0x2a04aca6d060a 0x12da005c2fb05f2 0x2a2c05682eb0b56))) (q (q (w 0xb4423083b512ee 0xac42a8c2305c2 0x9c06540b58052 0x12e2071c02912ee) (w 0x190c27f822309b2 0x217459c806f065a 0x40e0fb871f0d86 0x13c0818cb510e9)) (q (w 0x160c319864701c6 0x258422f845b0596 0xa46118029016a 0x40e2d5875881c7) (w 0x4a643a822b01dd 0x2922097c9f51336 0x1444664859704b2 0x137c05a85c310fa)))) (q (q (q (w 0x4bc2a985ab12c2 0x2b44bb87110206 0xfd42c1860d0e0a 0xa4015885501c6) (w 0xfd40948854825f 0x117c168840114f6 0x27d44cd812f08b6 0xa401582f50b06)) (q (w 0x308a061c0c301c6 0x30e01480c308c2 0x2b4230804712ed 0x38e24880290802) (w 0x25c05685731779 0x9244fa88e90206 0x4a601381970aa6 0x225c343869f10bd))) (q (q (w 0xcb409483bf06da 0x21544bb845707ea 0x118409980d116b2 0x38c032816f02ee) (w 0xac0cb845f0596 0x42400480b50052 0x258406b80c308b6 0x38e01482f50052)) (q (w 0x30640bb815d1275 0x4264b082f5032e 0x10040568491008d 0xac22f80b50212) (w 0x166402e846112ee 0x258417a802701c6 0x24a405640478052 0x42617a84910802)))))))) (q (q (q (q (q (q (q (w 0x154c2b6864510e9 0x4241df8a070202 0x65c4fa899b11d2 0x4064b082f500ba) (w 0x21c028815d07ea 0xb2c0158855016a 0x11844bb845b08be 0xa401380e30b32)) (q (w 0x40a028c04705c6 0xefa043c553164e 0x258417a805d0096 0x110c0b581008097) (w 0x2c05680870096 0x2bc1fa8035025a 0x11c1718051067a 0x1664165897700ba))) (q (q (w 0x118417a896110aa 0x65c071845b08be 0x2d4014802b004e 0xa461180c309e6) (w 0x183432e83d48017 0x28bc49181b0804f 0xa6180879f0016 0x13ec1ca851115b5)) (q (w 0x15a411784d90a9a 0xae0fb805f185e 0x11843a88aa10ebd 0x2c34180478016) (w 0x13f4196818e8097 0x326c230875c80a3 0x2c025802b196a 0x183432e82af09e6)))) (q (q (q (w 0x1c7c36186330c8e 0x52c180840302c6 0x2240dc811d032a 0x1184421402b8052) (w 0x139431282eb0ec6 0x1c7c361802b00a2 0x58c15782b1055a 0x52c099801103ee)) (q (w 0x2240dc811d032a 0x125c1e9402b8052 0x2c570404b85d6 0xc4365809e80a3) (w 0x14417380270e9a 0x1e743e7804b0fb6 0x2c01587cd0f92 0x52c09984030602))) (q (q (w 0x2240dc811d032a 0xd240c740278052 0x4740ca814b0057 0x20c2028c0890372) (w 0x654099805110a6 0x21e08e80890372 0x137c1118b9b119d 0x9c043802b18d6)) (q (w 0x6e40ca81330296 0xa408e80890806 0xac02887d28057 0x9e01480270602) (w 0xa61ca8add17b5 0xb2c03283b902dd 0x12a4184859506ce 0xa44678bb88057))))) (q (q (q (q (w 0x137c06486330c8e 0x2440028301069a 0x23403781470372 0x1002014c1170d4e) (w 0x7b40b88bb3053a 0x191c570825505c6 0x6e4048800b0c66 0x45c353806f028e)) (q (w 0x9c01480c9083e 0x21e142816c80a3 0x31401580650936 0x15dc12d82b48057) (w 0x36c23584a91412 0x55a048c0d701b2 0x354015809f8876 0x51c18081b90122))) (q (q (w 0x50c0b6402b822e 0x35404f80c500ca 0x294c55087508123 0x35c0af860d0cba) (w 0x14401581370122 0x6e4180800b0052 0x45c353808d028e 0x63401c4027804e)) (q (w 0x6e417080e08053 0x21400181b90052 0x9c103810f00ba 0x10940678910804f) (w 0xa60e980c704e2 0x297c385803d0325 0x18cc323860d0cba 0xe600c86328057)))) (q (q (q (w 0xc492834716f9 0x194418284ca80a3 0x20c40fb863314da 0x25407a821a811b) (w 0x104c04680510fee 0x32f4099814b102a 0x1f5441087b70112 0x212c0d687790602)) (q (w 0x65c005818910ee 0xa5c16d405190ea 0x1a342fd861d044a 0xab415583050cea) (w 0x24ac40a40898c8e 0x144387820701ca 0x1de443a800b0312 0x1122046c84b035a))) (q (q (w 0x81c072848b081a 0x23444b86990292 0x6b43bc80510e1e 0x2c43a81891096) (w 0xdc1b080ae8123 0x21404680910792 0x1de4028870f00ba 0x65c43b884b035a)) (q (w 0x19d4319405190ea 0x14405b832700de 0x6b43bc83010faa 0x1edc43a88771096) (w 0x1b1c55140519042 0x2361128564810b 0x24600a801710f5 0x206204ac31706f5)))))) (q (q (q (q (q (w 0x105444a409f9306 0x2d61738afa815f 0x181434b818b0891 0x5a45c940c390c6) (w 0x8b42ea40c5897a 0xf41d28452818f 0x225434c8353002e 0x225c0e289f90c52)) (q (w 0x24ac3d5880f11a6 0x1fc43d1817c8193 0x5c1e3889511a6 0x11244fc8629007a) (w 0x5e0e288970d32 0xd4c60886710dcd 0x22544698699134a 0x4543c540d5912e))) (q (q (w 0x60c022837681b3 0xf94644827b00ee 0x222c34b86851426 0x17c444a88d301f2) (w 0xccc62e86330e3e 0x2eac5ca8182808b 0x225c34f8609073e 0x1a5c061809e80ef)) (q (w 0x20643308972813f 0x62407d8c31013e 0x171c43784ca813f 0x3ec47340db8a22) (w 0x38e04e86fa81c3 0x40645d87c30189 0x40e3fa8aa11065 0x312084c0d51025)))) (q (q (q (w 0x205a08ac8150f6e 0x2032062c7bb018a 0x31453a887d0502 0x136c1a7827d09a6) (w 0xe9438f86c3022a 0x234a08bc89511a6 0x71c12b411d87de 0x200406a41298392)) (q (w 0x4be58a879a825b 0xfa464483330d61 0x1fec40c883f106a 0x50e59588288263) (w 0x51e43983c508f5 0x9720a4c2bf0349 0x24bc23485b903c2 0x55e2b48a1d0c56))) (q (q (w 0x56657e89951575 0x1b6c27184311041 0x5760408b2282b7 0x14645158be10159) (w 0x21d425186bd03d6 0x30341ba80f90922 0x104c09d818708f2 0x574005818912ee)) (q (w 0x5e44fa869d09e6 0x4a444b86990c12 0x4ee31986470102 0x4ec42a870b06dd) (w 0x18cc33386470102 0x18b42ea413b82f2 0x1f3c3ea853306e6 0x57e44b8609027e))))) (q (q (q (q (w 0x57c04285ff02b5 0xf8c0a384930976 0x27e409f81cd117a 0x225c304818300fa) (w 0x10044c5898080fb 0x278c0cd876f093e 0x15a40bc8b230a16 0x2eac0d08934827f)) (q (w 0x6242098b8101e6 0x1bc03a807b068a 0x2c8c34f86f501ca 0x50444b89f51546) (w 0x4ec09f853b028f 0x56e15e8a58827f 0x9a4173835503ae 0x182c5218ca104de))) (q (q (w 0x1fec3fb86331646 0x5e43f887a317ee 0x4b40c4415f8276 0x1bd4072806f068a) (w 0x13cc4fa8aa31646 0x57c0b1c13b025b 0x110c0f3413f827e 0x102a0afc30f156e)) (q (w 0x4fe09f81630276 0x1fec3e48c7d0ff9 0x16845fe86f882c7 0x13520b4c5a905c6) (w 0xf84228816b984e 0x18cc115864a82db 0x137440a890903da 0x41c10e417382be)))) (q (q (q (w 0x240c3aa82cb014a 0xaa415f8b3907ba 0x140445189250f5a 0x193c59a89a714ba) (w 0x15a440c88b30d1e 0xfec0b584d6814b 0x1304052c0a507c2 0x7b4037894682d7)) (q (w 0x12820bec50f07ba 0x18e413286770626 0x297c0f681fd054e 0x8ac14a82a9057a) (w 0x111c2078a59030f 0x39407c817d065a 0x225446980c9074a 0x182c39a869907fe))) (q (q (w 0x18cc17b88970c8e 0x6240b584dd102a 0x203c3d584f302e6 0x4ec09f87ef1032) (w 0x21942e1416b8ba2 0x16ac2c7851115e6 0x176c130871682e7 0x16ac17581730aa6)) (q (w 0x5ac40d87271032 0x57c04f416b827e 0x5ac3e6813b0fde 0x7b406d409f827e) (w 0x28a206dc909161a 0x137406d818911b2 0xac409d87ef013e 0x5ac3e6826d1032))))))) (q (q (q (q (q (q (w 0x235c40d409f827e 0x5ac3e682b1013e 0xfd204fc13f1032 0x564260413b82f2) (w 0x68c04f413f8ad2 0x8ac1be862c813f 0x17ec57d85b70cfa 0xaf4173864701aa)) (q (w 0x1d403d82bf0572 0x2b845518633073e 0x1e8c3fd803914b2 0xa54279815d0fe2) (w 0x2a8440b41598282 0x27c0ac816b8fde 0x1eec412808482b3 0x1764550809f0fae))) (q (q (w 0x21604f816b02b2 0xdbc264817f0071 0x5ae1f988a682b3 0x1bc1a280d50311) (w 0x13cc5918aa301ca 0x62e41481738782 0x2dbc11581cb15f5 0x51c15c82e71002)) (q (w 0x394186830b068a 0x199c32386f500de 0x18cc4fa8b231546 0x50414a83c109e6) (w 0x98a0a3c0850316 0xf6c46488150856 0xf841f7822b07ba 0x1bc15e8afb159a)))) (q (q (q (w 0xb9401c8a5911a6 0x199c323830b05ce 0x21427986330c1a 0x206440787ab052a) (w 0x27e0a3809f102e 0x21604283c10259 0x21440c8a2f0f99 0xa32042c1a3013e)) (q (w 0x124c269409f80de 0x139c2c2414783ae 0x8ac57d418b89ca 0x166c27b8692831b) (w 0xe7c24983ef01e6 0x1f5444a88d31546 0xae415e87cf0f3a 0x7a20c7c1410562))) (q (q (w 0x142c38d419181ba 0x20438d419b82f2 0x278c1778904834b 0x199c38541a78ad2) (w 0x102a0d7c6330c8e 0x11340d781b18102 0x2140cd81a7035f 0x69e0bc83028337)) (q (w 0x2c540dcca2f0fb5 0x236c123846e839b 0x2f42d68ace83a3 0x15842ea859b13f2) (w 0xb9c37a85fb0c02 0xfb41f7807b00ea 0x2b844fa82b9057a 0x74e52c88d30072))))) (q (q (q (q (w 0x1fe43f887a30ff6 0x66e0cd81d9834a 0x12620edcb151085 0xec1c6856909de) (w 0x2d4c28886ae83bb 0xe340c0805307c2 0xf2447f860283c3 0x7862d581e10922)) (q (w 0x602061c0fb0185 0x2140cd887f11ea 0x79e1b787fc8337 0x28c05682eb1251) (w 0x68c0cd41e98922 0x1b741e481808337 0xf5a0c0c38d07fe 0x14a103c33b07fa))) (q (q (w 0x9a42fc42138792 0x1c142d585a3069e 0x86638f86f70c1a 0x183459087110cdd) (w 0xc5c18d849d0b56 0x10dc52085e88437 0x2b0c54782ca843b 0x2146418a03043a)) (q (w 0x253c397819b09ba 0x1c20e86f2843b 0xbcc24f82cb0a42 0x13746418afd1406) (w 0x122c36a8652800f 0x1c0d7423f829e 0x253c10e84dd1436 0xc4a003c0850336)))) (q (q (q (w 0x8763ec877d04da 0x2a3c64186531405 0x32bc421424589ba 0x183432e85910fb2) (w 0x9140e680070336 0x66c003894f010a 0x91e6418658848b 0x91412381a502c5)) (q (w 0x214003860d0cba 0x94a003c94f0336 0x2fcc040844110d2 0x1fe20b1c7fb107e) (w 0x74e3f887a303a6 0x66c0b18245834a 0x3282003c1a3000e 0x1504099855313ba))) (q (q (w 0x2e5c210836d085a 0x5f419d82ef0596 0x2fcc369874107fe 0x20ec3df882918f6) (w 0x1c3405c86330c8e 0x76c01d84dd147e 0x66c04289f51336 0x2c3429582c082c7)) (q (w 0xb9c11382da83b7 0x4f400a82ad0d9a 0x38439084c71452 0x181430581db0312) (w 0x1c7c319826d0c12 0x20ec0b187d9112e 0x66c26e88290f7e 0x17f431d81fc82c7)))))) (q (q (q (q (q (w 0x73a0edc07b06aa 0x28fc01d89090172 0x1c6c0ed8ae08173 0x1edc38780b7039f) (w 0xa54319864709e6 0xae415e84dd147e 0x3e4207818683b7 0xcb40e2844701ca)) (q (w 0x17443f181db02fa 0xec26e846d09e6 0x1a64319860b0c8e 0x20f20c3c491112e) (w 0xae40e741c5962a 0xd5c25241cf857a 0xe9457787830b8e 0x72c35f87c283b7))) (q (q (w 0x111c20781db039e 0x5f4115832d131a 0xf841d28187038a 0x13cc46984d10286) (w 0x18cc323866708da 0x1a6430687050d56 0x6240b18295112e 0x66c26e80070172)) (q (w 0xac406d40b9810a 0x30c03940db80e6 0x1c7c26e80db0312 0x1c0cd81630172) (w 0xcb420784468173 0xfbc0a183dd094a 0x234c2688acd07c2 0x1a6430687050d56)))) (q (q (q (w 0xba403780db912e 0x38c5708b150e36 0x21401d846d147e 0x1c05c8c3f0312) (w 0x26da0b1c19b09ba 0x3ec39081878266 0x3ee44b86090fb2 0x11b4579897b01b5)) (q (w 0xe206dc60d0cba 0x1e743eb80db00de 0x1c1438f81430186 0x6240b180fb0c1a) (w 0x137404280b9187e 0x46a003c0070336 0x19416586490842 0x5c40b7833b05c6))) (q (q (w 0x1c4432381e902fa 0x1374083860d0c66 0x308c06b8875032e 0xffc4928599029a) (w 0x21617a803b12c2 0x2dba003c1a3000d 0x10a4099836d0b3e 0x2e6206822b085a)) (q (w 0x4d4174829918c1 0x27e2061c60d0cba 0x71c12840db830e 0x1efc0ac87fa81f7) (w 0x327c650411b9052 0xa6c3fb414d86de 0x58e44b8609102a 0xd3401080d10fd1))))) (q (q (q (q (w 0x154c3ab87528043 0x2d544f7822b138a 0x234c1f08021000a 0x18240b18a9501ca) (w 0x8626f85d7112e 0x1d41a981a10b39 0x1a6459189a50826 0x225438f86f7112e)) (q (w 0x1143f740d191a6 0x200406887ab1026 0x3cc07c871f0dee 0x840038189002e) (w 0x329c03e4021800e 0x266c01087cd0f92 0x175c44b89f50d3e 0x16042e8800709be))) (q (q (w 0x11626f84c08043 0x181c0a64163800e 0x58c0d281790fee 0x136c4c7874e829b) (w 0x6943fb87f50456 0x280c206871f0dee 0x320c0b1814d0956 0x175a010c0070042)) (q (w 0x53600384df0c4e 0x225c34f814100f9 0x2054040828a80fb 0x176414a807d1026) (w 0x1c4fa899b052a 0xbc407880f680fb 0xb9417381f303f6 0x83445484db0e72)))) (q (q (q (w 0x1de43b387750e66 0x197414a821d0eee 0x182c38f86050c1a 0x58e061826d0c66) (w 0x8344a484db1069 0x16a42f482e317ca 0x280c20685a70b4a 0x1c7c37b860d0cba)) (q (w 0x12ac0b1876e82df 0x320c13680c302de 0x5344fa899b00fa 0x16042e880070042) (w 0x1f656f839c8043 0x30e010800709be 0x159a0a6c9c10cbd 0x4c621853d0c5a))) (q (q (w 0xf6a0b1caa31646 0x58c1b6816f91ea 0x27d41cf806f1336 0x50459184db02c7) (w 0x1c40c88351076 0xe640b741878b02 0xe00182670906 0xc0b7c06f0e35)) (q (w 0x174400381870196 0x282001c0c30042 0x329c3ea88b502c6 0x1c0bc80030f9a) (w 0x30c01085810ba2 0x182c1368a428007 0x28bc0c341638c66 0xc06180210ba2))))))))) (q (q (q (q (q (q (q (q (w 0x20ec5f98c428007 0x4d436f848c830f 0x25410541cb8266 0xf7c364867f065a) (w 0x1bc02085d508ea 0x27e40c180f901e6 0xdb40a681890396 0x20a423683c10b02)) (q (w 0x1b0c44b86090f7e 0x20ec26d81870e3e 0x2566418007106a 0x6f406f80331651) (w 0x1d742068915093e 0xcb45058575088e 0x11f40c482ef138a 0x198c0458c7f07ba))) (q (q (w 0x1417b873d07fe 0x1f5441087b70196 0x225c34c860d02f2 0x4450585b68067) (w 0x61403984450196 0x10cc24a83dd00de 0x4cc09e81390652 0x306c44b86090c1a)) (q (w 0x53609080ca81bf 0x5240c2c26f0b6d 0x12ac54541498626 0x8b42a981490ed6) (w 0x53445a8c430a7a 0x27e40c1801300de 0x183432e844501be 0x18cc30588970c12)))) (q (q (q (w 0x18dc19b40df9836 0x128411384470632 0x1a842fd867b081a 0x4d42b085f70916) (w 0x4d6248846d0266 0x2a242fd80c70a81 0x3cc09a869305ce 0x36c15c82bd01f2)) (q (w 0x13441d28143015e 0x306c06f818911a6 0x1aac1e085810ba2 0x225c34c860d0e0a) (w 0x32c3cf40338066 0xf842488a2d172e 0xcc1b688d309a2 0xce30686ab0076))) (q (q (w 0x266c01982b1015d 0xc04a800713ea 0x319a001c0210186 0x860bc8bf71542) (w 0x46c010836f03a5 0xa5434140218006 0x25607980768067 0xc32057c1210019)) (q (w 0x3c401f85d50d2a 0x62405787d918d6 0x2c8c009806f012a 0x1efc40c88590282) (w 0x197431981791052 0xf0444b86090c1a 0x33044bd84a4812b 0x28b41f785ad06da))))) (q (q (q (q (w 0xe94062810910d6 0x200446984d107c2 0x1aac06582830312 0x225c34f860d0e0a) (w 0x2be1e0871f0dee 0x102417282e716b5 0x1f5c1cf8ae114b2 0x1f3c3ce87cd194e)) (q (w 0x1c30686e50fa6 0x1c04a80af145e 0x3cc1d08b94812b 0x2be0098b811982) (w 0xc2e880950041 0x13b408d40958a76 0xc04a824509be 0x137c27640c3800e))) (q (q (w 0x137c27680c2818b 0x45a04ac007012a 0x248440c88170ab2 0x45407984db01a2) (w 0x62440081090192 0x1bdc00680110506 0x2544fa899b0e3e 0x841e080070006)) (q (w 0x20ec0b187d88043 0x3ac3eb40c39032 0xafc0c240c79896 0x29645218075031e) (w 0x1f340508aa30122 0x5e43ea87d30f3a 0x30c06386330c16 0xc00380950042)))) (q (q (q (w 0x25401080c3145e 0x24613781928043 0x23c2050c00303b1 0x14fc03a82e50412) (w 0x136c5708a591886 0x20d441d8bf30072 0x1c7c36188290f7e 0x24740ad8a888187)) (q (w 0x123420681330fd6 0x14fc1b683a3090e 0x307426d84ab1886 0x1eec41988390722) (w 0x266c319860b0ba2 0x1ecc0c640c793ea 0x27da06fc831103a 0x15842ea823904de))) (q (q (w 0x139c30085fb0dc2 0x37c2898409109a 0x1c6c56682bd00ea 0x2b8452c82e505ce) (w 0x3400880c3018e 0x1834372865d052a 0x18cc323871f0d86 0x1c0bc89f51336)) (q (w 0x28da061c3c108da 0x16a420684870702 0x9b425585a30b4e 0x20ec3ec821d09b6) (w 0x182c38f86f7106a 0x28bc3e940c78c66 0xb9403a88f081d7 0xe420481f11886)))))) (q (q (q (q (q (w 0x22d44068b6515c2 0xf0437287d50f9e 0x3ac289884d0c1a 0x28bc003871f0d86) (w 0x28406180c70d4a 0x11b40038003012a 0x860d780038042 0x210c40c87710cd5)) (q (w 0x25642182eb09da 0x1bc0c4814d0399 0x206c4168c1f0202 0x182430686ab02f2) (w 0x2542768b15112e 0x84001800709be 0x1ff41ff8a2c8043 0x310c3a1836d034a))) (q (q (w 0x20b40658c4105ee 0x20dc41e84db0f86 0x58c348841a812b 0xb9c078842f0c02) (w 0x28a42d385a305ca 0xac41068b2d0cd2 0x1bdc04a87db04da 0x1c7c33386510d86)) (q (w 0x1f0c41e863309b6 0x8441b8843105a 0x14fa04ac0070006 0x297a050c2270aba) (w 0x2c5404a40c38326 0xc4088802e812b 0xafc3fe87630116 0x210c06585c71542)))) (q (q (q (w 0x7b419681b9148e 0x5ac4068a390e86 0x210c41e884109b6 0x1b0c3068705106e) (w 0x1c04a8b150e3e 0x310a001c0210006 0x2f7c169853f171a 0xb9c30086e10e02)) (q (w 0x1e38f86f705ca 0x310c009804108fd 0xb5416989f90306 0x75c3808bdf04de) (w 0x182417282e70c02 0x8638f86f7112e 0x10242c4823b0cad 0x22e28982b9057a))) (q (q (w 0x1ad405d82690d25 0x3264245409593f2 0x28ac2d1840d05aa 0x4cc38f86f70b56) (w 0x31e65481828177 0x17b2001c1a30005 0x22cc57082e306c2 0x16f4149806a81e3)) (q (w 0x23fc5ec811f07b2 0x296457082a905c6 0x23d45078a510ad6 0xc293817901e2) (w 0xf2c2d984a880d7 0x30d2080c5691166 0x149c080844d162a 0xc22c84a88213))))) (q (q (q (q (w 0xc084806a822b 0x2824489825c80d7 0x137402d88f5141e 0x2d12084c00300d6) (w 0x283c27c82b515ee 0x11641ac41178a4e 0x45e29381170952 0x46e3bf88ff13a1)) (q (w 0x47e3fe808102cd 0x1fbc40a82eb0ca9 0x5d4099811f0962 0x2f642d482930236) (w 0x154c14886d10546 0x294454984f9056a 0x141c196805b141e 0x204454b85e10a4e))) (q (q (w 0x1ac26e8109022e 0x42440881150006 0x1ae001806b09ba 0x62084c5b30595) (w 0x1fe200cc6470252 0xdaa08acc6706de 0x344460411b8802 0x1bdc07c80f31002)) (q (w 0x3260c4871f0192 0x39c2ea86e709a1 0x1ec30f88bd10ae 0x141432e866500ea) (w 0x1fc43d18bf70ea2 0x5e41f483ef061a 0x47e57a82dc81a3 0xd8c4e88225028d)))) (q (q (q (w 0x104424988c28243 0x48417386010b36 0x1d4406882bb056e 0xfbc3f887a317ee) (w 0x4540bc83e907da 0xc230806b1182 0x1ae469806b0192 0x252064c2ad0619)) (q (w 0x266c52c8209000e 0x1c7c4fa84db0d86 0x1fd43f887a30fee 0xdbc04ac0030b7e) (w 0x16042e885d70282 0x5040f340d189be 0x1ac06881410096 0x8240038ae08097))) (q (q (w 0x175c40a84db14b2 0x1eac2c085bf1036 0x1c7c36184df101e 0x27d44cd8b151026) (w 0x12e025806b0006 0x39c29b82e70c61 0x11843a8830b1712 0x18345518b230cba)) (q (w 0xc0ae87f10f46 0x40c19889a481a3 0x4c07984a30b36 0x2c8c1cf84930082) (w 0x50444a8cc11546 0x1a7c37b88010342 0x104c44b871f0d32 0x12c03580d10312))))))) (q (q (q (q (q (q (w 0x203c0ac87ee8097 0x1782025c04b0f56 0xe1c195406b88ba 0x1ae035848d01a3) (w 0x1c1a081c20317e9 0x137440841158d6e 0x3052090c52701e2 0x2fc2094c32b02da)) (q (w 0x1ae293806b0206 0x16c0f6822b0c79 0x30ac03584dd0fee 0x4a43fe82eb1442) (w 0x197457987fc80d7 0x694035860d0242 0x97a035c0030096 0x15b445f412186d6))) (q (q (w 0xefa094c32b0b92 0xbbc2b683870776 0xf8438e845d0656 0x222c38a413595ee) (w 0x4d408a86670c8e 0x4a4001804b0102 0x87a09ac0030096 0x1bec11f8061037e)) (q (w 0x27417785cb0242 0x11841f0871d07d2 0xbbc1a884dd1476 0x18600181790a5a) (w 0x13402483650df9 0x8fc2468615037e 0x5e460e86fb0712 0x28ec2e581210d66)))) (q (q (q (w 0x108c00182ef06a2 0x14b403082c50096 0x12c04084610a22 0xc035813509ba) (w 0x18630a80c68093 0x17ac17d81bf0039 0x30141a883bb0af2 0x761f0871d07d2)) (q (w 0x74162844f0a0d 0x12457b845d05de 0x20409a84dd1476 0xc025817908c2) (w 0xf24066401d80d6 0x23142e6811e8093 0x318c09981830c42 0x124066823f03a2))) (q (q (w 0x23e4175852d02f2 0x126281808109e6 0x25a4063ca670919 0x1242e587190726) (w 0x643784049813a 0x20452a8589105a 0x124090c3e9023f 0xf22024c0030a22)) (q (w 0x20406688db08ba 0xfa4066c09d0df6 0x33209ac10302f2 0x336001810302f2) (w 0x47c27280190229 0x12409a80cd0102 0x12c00e806b0006 0x12441e480608093))))) (q (q (q (q (w 0x185435d406182f2 0x172c07140cd82f2 0x137403080cd047e 0x12404080030a5a) (w 0x484025806b003a 0x2102030c01d0a22 0x3360408c1d129a 0x643448aa515a1)) (q (w 0x3341f4811f09ca 0x12403084dd0102 0xf6200cc06b003a 0x27408c80bf070e) (w 0xc1b7813302f2 0x1834035804b0882 0xe241a8401d8032 0x2fc1cb84650956))) (q (q (w 0x4cc04e81190c2a 0x1261b781791542 0xf1c07c85f70d9d 0x2a843dd88251082) (w 0xdbc30686ab0092 0xc00c801d0312 0x2a7200cc06b0096 0x1fcc585856d0156)) (q (w 0xe4c2468aed0e4a 0x3445cb401d95ee 0x7451d82408093 0x2bdc02487a50726) (w 0xbba00ec1290206 0x76205801d08ba 0x15ec2f585790fe5 0x28ec17783511482)))) (q (q (q (w 0x74205845d09ba 0x151451d87f2803b 0x16d42ad8ac315fe 0x2f742f485eb1572) (w 0xbac64f87fd0956 0x183432e830b05c6 0xc0358019003a 0x53c36a40198096)) (q (w 0x30bc11e862a803b 0x29a2024c7e712f2 0xbbc56a84db0172 0x12422e832b0fee) (w 0x1bdc3fa84df0816 0xc4fa899b0e3e 0x2540bf801680c3 0x160426f85d10092))) (q (q (w 0x1840c4871b0816 0x14944fc40178096 0xb94173846703ae 0x1d4403d80750576) (w 0x118401c8a5915c2 0x19743d187f10006 0x9bc32040618c1a 0x9ec28b85a10c6a)) (q (w 0x154c2d485150b0a 0x327c25585eb0bd2 0x2b3417182e505ce 0x2b840d8807b00ea) (w 0x1fe403081890072 0x1c7c37286f7002e 0x1fd43f887a30c1a 0x5e00c804b034a)))))) (q (q (q (q (q (w 0x149c08084dd022d 0x12e00b81a68033 0xcf2030c6bf106d 0x185a035c4f308b2) (w 0x14204ac1c30b62 0x2de41e4409d914a 0x3462d48634819b 0x192207cc36d0c6d)) (q (w 0x1842080c26905da 0x4c081c0830bba 0x1e4c0fb8a5e822b 0x16a462841178456) (w 0x11c423986350a82 0x4664fa899b0922 0x240a98393017d 0x1e245508796823f))) (q (q (w 0x1ae22e806a8243 0x153a094c1eb0b4d 0x2c0c441358aa6 0x51e0478a788287) (w 0x1e5a0a4c61905b5 0x31143c9879914ea 0x75a0a6c2950006 0x1140a6414f8ce6)) (q (w 0x5364f5879a808b 0x1e6414a8c45008a 0x194434540458006 0x9b414a863301d6) (w 0xdb45d5857c82a7 0x88c2a485510aa6 0x71c18a813318d6 0x39407a88a91002)))) (q (q (q (w 0x1b9434f86510dee 0x225c319871f0cd2 0x2c15884df0c1a 0x54c0acc26d0286) (w 0x78a062c045018a 0x183c2a480830aa6 0x1874009803f0446 0x7dc470888f0542)) (q (w 0x197413683c1061a 0x1944323860d0dca 0xfc08a41538c66 0x238444782a1175e) (w 0x54c0a181b503ee 0x9b431986470ca2 0x1efc414883f106a 0x137c00183c1018a))) (q (q (w 0x8dc0a58230818b 0x50c07a81f7103a 0xac433480e50066 0x18cc32888a9038e) (w 0x564019411584da 0x4560628045022a 0x293c1b6809b0261 0x1a640198143021a)) (q (w 0x183444b86ab0d0e 0x4543fd883f106a 0x137c2608045018a 0x260417088b28067) (w 0x21c449c85a90a22 0x65403786428137 0x1892062c13305b2 0x3f40628a5f05a6))))) (q (q (q (q (w 0x146c454829f01ca 0x7dc31989390ca2 0x50c0cb882d106e 0x28bc01981510562) (w 0x4438640c5808a 0x8a40a383270206 0x238452f87fb00de 0x2ebc3be8bb50112)) (q (w 0x50c65581ad036a 0x182c5468b150016 0x1834319865d0ca2 0x210c41a82eb16fe) (w 0xcc06287bf1052 0xce0018295008a 0xcaa022c4df0091 0x3f42fe40c5942e))) (q (q (w 0x223c1508baf0392 0x436169810383ee 0x2fa208ac2950605 0x9b417381030f66) (w 0x2b840648a5904fe 0x1944323860d0cba 0x40e38f86f70c66 0x285c19581891002)) (q (w 0x16fc29d84df09da 0xcc38f86f70ba2 0x13a427185a28263 0x20744fd87f08297) (w 0x11c0c4810309ca 0x19742e885bf14a6 0x11e38f86c30c1a 0x11a0a8c0fd0ba9)))) (q (q (q (w 0x11e019853b0262 0x2fa2098cb670b05 0xb9c26582e503de 0xc1c5b387b304da) (w 0xb6c1128be882a7 0xa840a885fa82b3 0x9b45d782250296 0x7245b382ad0556)) (q (w 0x7dc470888f007e 0xab41558158807f 0x20741368153060a 0x16fc29d803f0f66) (w 0x19740a185d10066 0x182c32886470c1a 0x11c38f86f70c66 0xa8400985d4807f))) (q (q (w 0x17ec0fb88e1175e 0xb6c0e4822517d2 0xc1415682ab0086 0x9b40a5814302a6) (w 0x11e1c682128027 0x294c08181650ec5 0x183432e85bf162a 0x9b438f86f70296)) (q (w 0x54e09981ba82a3 0xcc29d803f02a1 0xcc29d815082b3 0x177c111813482b7) (w 0x50449886bf13fa 0x50c42a8413042a 0x306209ac26d015a 0x154c12585df0922)))))))) (q (q (q (q (q (w 0x88c099854902aa 0x2b417586bf14da 0x56426f803f04da 0x183432e8012807f) (w 0x1bdc319860b0ca2 0x3d418a41418e3e 0x4a20aac14301ca 0x17ec2ea86bd082e)) (q (w 0x7dc0fa81298c02 0x19a415082ad0556 0x724112813302aa 0xbac35f8a6d0086) (w 0xfc136814b0282 0x1c7c328860b0dee 0x14ec0ac81430c66 0x175201fc0330b7e))) (q (q (w 0xa845d780fd0086 0x154c57c41418c3a 0x1754114812682b3 0x11840c48baf01fa) (w 0xa8430e82af0ec6 0x20dc40d81f70996 0x18cc32886470f86 0x1c7c37b826d0296)) (q (w 0x1f42768b15024f 0x576019803f09be 0x223c13f82ad0219 0x19443238ae114b2) (w 0x137c09a410d8c66 0x29c0a98a6c82c7 0x29e36c884905d6 0x1afc4fe81590bbd)))) (q (q (q (w 0x125c0a1841304da 0x49c0058147014e 0x137c03e84ed02c6 0x29e019803f02ba) (w 0x51e58a89230ec5 0x18720a9ca230f19 0xddc2658baf0d1a 0x1ff43e1883703ee)) (q (w 0x137c024815a82b3 0x7dc5d7415b807e 0x160c1fa87810112 0x18cc30586510262) (w 0x1bdc136814b0286 0xf3459740898e3e 0x177c15084cd049e 0x1524099855302aa))) (q (q (w 0xbac0e4822314da 0x233c1b681590d7e 0x9b40a58089023e 0x18cc3288647052a) (w 0x1c7c37b88970d0e 0x1240d181430016 0x56c01f80a709be 0x7d40a789328113)) (q (w 0x256415082ad0556 0x894536813302aa 0x49c35f82eb0392 0x2240b1880104da) (w 0x1bdc3198651052a 0x1240ad800b0e3e 0xce019803f09be 0x1b0201fc0cd17a1))))) (q (w 0x26c0a6408985f2 0x11fc01e8c6a8137 0xacc33a81d7049e 0x3d417382e50996) (w 0x50c5da865101fa 0x296413686330cd2 0x1e6457587810f1e 0xa7852a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,2031647),(3,60150082125197759355523960146271469602),(5,1761313),(6,1117024664419754118),(7,657604719695413264),(9,61483285953645572564636472294066544673),(11,113261978845215),(12,9335174030110903353489),(14,986401031759044747),(15,15436406921),(16,20605468088768029398858207679136137247),(17,10200817688),(19,118208171581585),(20,626459624078972236524669714566),(21,255045873156938267499876802578),(22,136903090692231),(25,15772467255),(28,450378656582459406),(29,14698537099),(31,1058466322848129171),(33,172627352502283),(34,139104396075238),(35,8670956116774759932038),(36,139104396075234),(37,13824688159),(39,12214255649),(40,15704342561),(41,8670960626971927199878),(42,47834259308566),(43,936862535705043083),(44,8855256894083166822423),(45,1121528813870399654),(47,139104395567159),(48,1135033556780073002),(49,113811735502881),(51,9335174030107010637969),(52,11585672299648100302898),(53,1121523315238363278),(54,20268245034),(57,1490998),(59,17614116858849209761645405094436552710),(62,1139543212648317135),(66,4888640140241984819134798756782113),(67,54710497992602620552970380),(68,76471531734596662999621662),(69,61147003124512628533347503399548428322),(70,37480722275694266527842347),(72,31133529438106664281890826),(74,9187564045425673199823),(77,8892389076309975171102),(78,166041959538702),(79,1040449725315358735),(80,1630371791766306861),(81,1139543211708235809),(82,344406966280501673539353708093137746608160),(83,136350045495326),(84,66498631664601462463430801),(85,9335174025161289031864),(86,138549069316129),(87,57491260978446982744515636912147587087),(90,6125540270296214935485740306743330),(92,13356582240481385996371),(93,986357045991850011),(95,986405979695562898),(97,31133529438102815856803850),(98,9335174026812032999631),(99,76171182131347190535766170),(100,175925551767584),(101,126456119214201),(104,16442343474),(105,1080992560946405475),(106,3763586201033103753248),(108,8486484176286730403870),(109,986336149297684502),(111,747786514374778814253882572844),(112,1396163716931960863),(113,1080984316354281584),(116,100956448816204169169461262),(117,1035927977974349856),(119,13355924651156800397354),(120,1139543212648366112),(123,247603725516224686323537100806),(124,111607611711530),(125,20267221027),(128,8389484597),(129,569489899199378994190227005472),(132,1139547611365736648),(134,463925743039471648),(137,954876934013198478),(138,1294391),(139,1035914782894907422),(140,626454483339946423240492400667),(141,1139520668767199389),(142,7583899680),(144,1080977170870042654),(145,1044962122311057585),(148,4125782158401425161727943614023178450823626758),(149,1058466873409659014),(150,69823509795456128083296287),(151,138549068562462),(154,76170997623369654652559393),(155,131952066846832),(157,113254932422687),(159,76473708761182572815646877),(160,427446166563070690207085516187384831852578),(161,704545),(163,138548666097696),(164,61483163724322289362919012071867826182),(165,24831107122),(168,9298280535907780452384),(169,981871588574232606),(170,1072104134504516564476466831383),(171,76473708761182573554008221),(175,9335137998015349579983),(176,66800826086393288456257672),(178,16711360598),(180,1103485819131936800),(181,226506978885649),(183,9596829727),(185,8523328062158367096863),(189,10670751777),(190,91282422794594435391340651),(192,72846451641947975603953809),(196,1753174),(197,24696987749),(200,66497598507309101627875467),(201,31133529438102815655477258),(204,71032472540144030755012755),(205,136355214319647),(206,55315034689386229911437448),(207,503638508511075218679651403236353859977250),(212,9335137983717805637662),(213,6577340471),(224,9150548947442320597127),(225,8892389116448727556303),(226,138554169442336),(234,124804368777350),(235,14905419600110310195234),(238,1139543212648259791),(240,41875448805476202615342005008525631520),(245,194620672491619),(258,100066833784966),(259,1040445326933696657),(260,1612345298024603689),(262,1441218405239021600),(263,9187564045975429071030),(267,1245217),(268,309521583996843518157369565218),(269,4612231015562065248333),(272,8892371075658583056529),(279,11544125578),(281,1396146124410241031),(284,13430670897469796474912),(288,1058470170803470504),(309,573056111362946665226179782618938014498850),(314,12081062034),(317,247614305056154502556540813318),(328,136904768463029),(346,9187564043223227007144),(353,123324084749819051956928531),(357,14228750536),(359,9187397384748381143208),(368,1810641),(375,139103053766856),(376,1630361895557521419),(378,10604478497),(379,450378656582459409),(388,1085497266796888209),(392,626472924366164547869290889416),(394,8782677069862844573272115408805906),(398,9335174027361318961352),(405,16711868620),(407,136904701452454),(410,12027664488512367419398),(412,30239388606486),(416,126458200121478),(423,53882311598165),(424,76473745650166570851860680),(426,1823976542863245327),(431,1666456662804455479),(447,16175046832),(450,1134987379708313632),(455,8707845090874372104222),(462,139104396075212),(485,139104597410001),(492,16711778457),(499,66528037429321),(506,113260301500449),(512,139103053611165),(517,138552290164768),(532,1139531116342493384),(542,75264524642103368145567896),(544,226506979270688),(545,14832722120),(547,188022327492678),(549,188022327394326),(575,1823976541990764550),(591,1139543210299138205),(598,9187518998432672465041),(601,76171514195260712118812839),(603,68727262109756),(604,129207784546474),(607,7261726632732959085979889155498082),(610,1139531116342124698),(613,170428060852262),(615,23623073872),(622,1917155),(623,1884387),(624,75264266383184937218597068),(629,116562259992721),(630,129207784661199),(632,9335174032310597722319),(634,1414268831929294898),(656,98967590600871),(657,7464223873909382567510261274869794),(665,1747451636638908488),(666,1080992019110232232),(667,2751725593),(668,9150666051479267508390),(682,132506722214088),(687,767614100285683726121861111835),(689,277331515939561726010775109666),(696,1058458625931321514),(703,1135039063399170220),(705,126454441230369),(710,9335174030106943537182),(712,96723363845204846253522976),(716,711649014735487009),(717,1837523629186318408),(728,9187564045424532250829),(734,16913440948),(745,1769969634775760968),(746,1751918947952836614),(748,1117005969499996192),(750,1769933346462318598),(751,8389492828),(752,1121528813870358728),(753,911200342659676513356296888399),(760,424),(761,262474119331511576285208133664),(762,8486466158039661658246),(765,14315123789751604543522),(768,15089887040847405711394),(769,563016480049299488),(772,3514655),(773,3547451),(774,413),(777,3318031),(779,129207314800844),(785,8855477611153751400601),(793,432),(795,58830784905258),(800,29922832695026112912244742),(803,3547439),(804,7181140018),(806,1121528813870309583),(808,3547447),(819,3547457),(820,30790016974870),(822,3187043),(825,1824007879146037254),(826,15975330758034060361742),(834,3481935),(844,3514711),(845,166031557738513),(846,3416411),(847,3514715),(849,1117024656499859488),(852,1441290434659532832),(858,4026941466),(860,711649014735487006),(863,8389017642),(864,810742502202261534),(865,3449191),(866,3481959),(872,76171514199766513923932342),(875,3481963),(886,1040455772025569414),(889,8523413693231168536710),(890,3416435),(891,3449203),(895,8080637785666252587147),(905,68727597662268),(909,2147737614),(911,420),(913,56630956449871),(918,15237947467412210933847),(921,1116992773615460380),(932,32989040082969),(933,136351656902688),(935,59380809392170),(944,13356496678132961345566),(953,119857237147681),(968,1058466873409265803),(975,819735405792378934),(976,111230473644551597720403998),(982,981864992377716826),(997,1855551773738754108),(1024,203424282624101),(1025,1121528813870096557),(1026,76473745668169972097417368),(1027,1058470171944599757),(1032,9187564043226314358990),(1065,7181099034),(1066,119857371365409),(1069,770202407363797126),(1070,1058459725644046478),(1082,128653464518689),(1084,1080950781651853342),(1085,58830784872486),(1087,1810464),(1090,1630427866859126826),(1091,66528037625936),(1097,1121528812259319953),(1098,753696),(1099,428),(1106,20267753486),(1109,21475860536),(1111,139104596893867),(1112,1135039063399309484),(1113,1139543212648366288),(1118,3514721),(1122,3416379),(1125,1040449725382910154),(1126,1139531116141191322),(1127,129207784521866),(1128,3481903),(1129,655392),(1137,8486430102296889712670),(1142,1139544861982433437),(1143,8892141388778314014750),(1146,1712160),(1150,120960977649866),(1151,16912711741),(1152,126454307012669),(1155,1053929181136314398),(1156,1040455773166624934),(1157,1121528814205984944),(1158,1080977170870444062),(1161,132505111175335),(1163,1139539913039593677),(1165,3481969),(1166,172630640795674),(1167,129206173802669),(1168,199018853261410),(1171,1441288232415461408),(1173,6107619350),(1174,64987400504012844940984455),(1176,1135026963468754974),(1177,1035947773277192231),(1180,8121024568),(1186,1135043456143368222),(1197,136349642858551),(1200,10604380193),(1201,1139539913106628796),(1204,129207784136843),(1206,129207784038539),(1207,129206643695786),(1209,175929981067296),(1210,131951865233441),(1214,1121528814205788361),(1216,1139544862318485724),(1225,1139543211507310793),(1226,139104060407989),(1228,76473708761182573486997692),(1229,3416427),(1230,262473514573395310948597170186),(1234,188022595969094),(1250,9150670557827942711496),(1254,12618036867212570648598),(1255,1040455771018895529),(1257,1058466323049431179),(1263,16980476117),(1274,416),(1276,17594266632214),(1278,68725584314442),(1285,226507515756569),(1287,1121528813870252205),(1291,1139539913509298381),(1294,1139547061341356205),(1295,126455716831366),(1297,8389353504),(1300,11437373169657520209951),(1302,114363102478471),(1303,8120623136),(1305,8486466158589753508040),(1306,202317723697231),(1309,1121523315976364201),(1310,7584153680),(1316,129758144512172),(1318,8707921672962785788108),(1320,1121528814205984976),(1321,175925551693849),(1323,1085481323139948679),(1324,458784),(1325,55616380669045303061651592),(1327,344102),(1345,127558852821031),(1348,307042983687456028022492430370),(1351,1085494518957662409),(1361,50029926801430),(1364,1085496717980950733),(1367,1062978718233239690),(1368,128657490919467),(1373,124806650757288),(1382,226506979254304),(1385,1044962122311057576),(1387,166030081343529),(1388,8671005660219421368459),(1392,491552),(1394,1058470171004977307),(1395,1121523315976560841),(1396,1044962122311319758),(1401,21475860512),(1403,1139547610493149365),(1407,1139539913106366621),(1410,130306826453197),(1411,1135044010865787060),(1415,1035945575999725770),(1417,990912328907743437),(1418,1024032),(1419,203421664428114),(1424,753744),(1425,50029926801422),(1434,1058460275534078091),(1436,1058460275534569670),(1442,9187564043226314096808),(1446,1139539912234213546),(1449,1044962121035997319),(1454,100067437764751),(1458,128655074705451),(1459,170431214977079),(1462,9335174030110165172429),(1463,7181058074),(1464,1630433370859986986),(1467,6715331001493094449206),(1472,50583642497050),(1479,1558296054712688714),(1480,1360215740929785870),(1484,1139544860908757149),(1490,911233885738926308899611574316),(1493,1558295504688332826),(1498,491576),(1502,72543223797119520225738892),(1505,131953677172766),(1510,6125540270295956658545212006924322),(1516,1121530463808970936),(1518,1139547609620979900),(1524,503638508511075218679651362702857299361826),(1525,4125806661722728191423704147751769030407815202),(1529,136355146301483),(1533,206716307046455),(1535,1117005969499996217),(1536,1121530463137374361),(1537,1139540462795194525),(1538,1080962878159519856),(1545,117580653989886300183445576),(1550,131957099724843),(1551,86447494243330724112629774),(1552,131951596797985),(1553,10604445729),(1561,8671005666816961405067),(1562,1135026961186545691),(1568,138554169589803),(1569,58830449360938),(1570,1116992773749678110),(1571,193521630437408),(1577,1515552),(1581,262173),(1582,56630687948822),(1587,1080983764852793371),(1589,3691331610),(1590,1139539913509404845),(1592,1058466322848489614),(1594,1062978718434410635),(1595,6493965560761608634401),(1597,1139531116610969805),(1604,1540287703248683087),(1607,8486322015906839584791),(1610,1116979579207491614),(1613,11807033228536776048672),(1616,7181139994),(1617,981868287690743863),(1625,10470228001),(1626,166033437286455),(1632,1558295504688332831),(1635,9150666050924947570721),(1636,131951999451169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2388961 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xab415582e704d5 0x296458a8ae10e3e 0x14ec51787bf1052 0x336136803309e6) (w 0x4cc635824f0ce9 0x132c0a581c7062a 0x194437b80e501ea 0x50c319871f0cd2)) (q (w 0x66c053811f84da 0x49e15880cd0066 0x169a098c6671155 0x7d40f5847f082e) (w 0x75c2fd82a10cda 0x10c099822502aa 0x182c37b86b505b6 0xc1415682ab0ca2))) (q (q (w 0x9b408f86330e3e 0x50c09387bf1052 0x13cc29d80a7019a 0x8ca053c0330336) (w 0x89409440cd81fa 0x47c098879a81fb 0xcb437641278c66 0x42e072810b0896)) (q (w 0x2e620a6c32b014d 0x15b42f3414f895e 0x5662da82f907b2 0xe1c2f58791155d) (w 0x1d7a0adc56d094e 0x2f741ec82e30e92 0x144429685850596 0x1834372829515a6)))) (q (q (q (w 0x58e2978ae882bb 0x14b418e855302b9 0xa54276816315a6 0x26520aec033014e) (w 0x20143a8875f0bc6 0x1b9415482af0922 0x185c3068a59112a 0x57455d85b507b2)) (q (w 0x29c08a815b029a 0x16a462985ce82c7 0x1bdc0b3c26d0b46 0xcc053852f0e3e) (w 0x16a416785ce82db 0x9b418e85a30a5a 0x1bdc0b181e50ade 0x57426c871f02da))) (q (q (w 0x45414a815b029a 0xcaa0a6c0a70066 0xeb4636415b8ada 0x56c5248547149a) (w 0x16449540c5818a 0x14442c2881707b2 0x1834372829515a6 0x141c10880aa80b3)) (q (w 0x1620adc52f0a12 0x29242b6815b0aa6 0x62401980a700b3 0x14b408488ae82bb) (w 0x9045698549075a 0x7940ef856f18da 0xa54062815d0213 0x3160a680a70066))))) (q (q (q (q (w 0xcac2b6887f0bc9 0x100417e415d8b6a 0x168c2d485e50bce 0xcac18f856d04da) (w 0x29c38f86f702ba 0x110c48f415d89b2 0x168c2d485e50bce 0x15bc195831f04da)) (q (w 0x29c38f815d0dee 0x328c52c415d89b2 0x5740c4835f07b2 0x1c7c37b814d018a) (w 0x21fc4ca4163814e 0x2aec297816682db 0x1bdc0b1856d02da 0x29c01984d90e3e))) (q (q (w 0x3245f54163818a 0x9b41af87ab14b2 0x1bdc40084f30a76 0xcc306871f0cba) (w 0x6242e880a70b7e 0x3140ae8163046a 0x149c07840c5829a 0x31601980a7018a)) (q (w 0x25d461081591809 0x1b9463685530b0a 0x14b430682ef063a 0x201c0ad8ad30a22) (w 0x1640a140f18016 0x3c408480a70066 0x31401980a7052a 0x3c61ec821680b3)))) (q (q (q (w 0x3140058917014e 0x50c1af87728213 0x16d40a780f0829b 0x1bdc13685a281e3) (w 0x15bc476414f8e3e 0x53c2d48c011576 0x53407881b30046 0x136438f86f70212)) (q (w 0x31401980a700b2 0x204426c814e8047 0x22cc1e585a909e2 0x2c01185270ad2) (w 0x8e01980a7018a 0x292202cc32b0311 0x2042062c0230afe 0x29c06280950656))) (q (q (w 0x2b9406340c58066 0x8c0628aa9070e 0x4cc206848e818b 0x1bdc1368c6b0b4e) (w 0x8bc2a640c78e3e 0x2102078c03b071a 0x19742058c4715e6 0x522084c60d0d56)) (q (w 0x47c18282ab055a 0x1c7c37b86330c16 0x3342d3841704da 0xc0c078826d0212) (w 0x18cc38f86510dee 0xcac0c4857f09b2 0xa540538023018a 0x23fc6598ae081e3)))))) (q (q (q (q (q (w 0xa441ec843f0152 0x96c2f082cb1576 0x29444858361080a 0x31407880950a4e) (w 0x2a601980a70046 0x8140b08005017d 0x244c12e8b5d096a 0xdfc21d832f06d2)) (q (w 0x151447e855505c2 0x3c4293832b0152 0xcc01180a7052a 0x88c06340a9818a) (w 0xe1c06284d90a9a 0x10340d540bf8152 0x31426c80bf160a 0xd7c42a40a98152))) (q (q (w 0x1c7c37b8143026a 0x31658a881a817f 0x2b8406482ab033d 0x52c3e180c794b2) (w 0x31451180f184da 0x183438f865d0dee 0xcc2df84f30a76 0x2fa084c023014e)) (q (w 0x72407e40bf8046 0xaac15682db0086 0x3340a58127060a 0x1c7c328860b0dee) (w 0x5e413681430c66 0x13cc29d8109017e 0x3c205fc0230066 0xcc279853b162a)))) (q (q (q (w 0x183432e80230b7e 0x29e053871f0dee 0x4a2054c0a9017d 0x10c0a582db0392) (w 0xc1415582ad019a 0x49c328860b0dee 0x14ec0d186330e3e 0x8c279826d0286)) (q (w 0xcc05380a9046a 0xce19083108047 0x2512021c0d31065 0x83403440a78006) (w 0x18cc305860d0cba 0x592034c26d0046 0x9b40a5875d0206 0x16fc011871f0dee))) (q (q (w 0x19745178a531076 0x24ca054c0230c1a 0x7d42a986731806 0x324128852303ae) (w 0x20cc075890114b2 0xb8c17282e7196a 0x8ac429864901f6 0xa54136814b0152)) (q (w 0x191c30686e50cba 0x174438f86f70c66 0x4c1588b668153 0x1944306865d1062) (w 0x1c7c37b86330c16 0x4e05485d10046 0x3ec0998155191d 0x8ac4298cb50672))))) (q (q (q (q (w 0x50c136814b0026 0x18cc32382950152 0x1642009c71f0dee 0x183432e829502a2) (w 0x182054c0130046 0x186136822b196a 0xbac0fb81410285 0x20f441880a90262)) (q (w 0x9b40a580610f6e 0x194430586f70026 0x8c319871f0c8e 0x31ec17783508027) (w 0x2fe0e480fa8153 0x34e17788cd06a1 0x3ae0ca810b0311 0x1bc0db85d91212))) (q (q (w 0x249c399844103da 0x19741868251114a 0x191c44b86990c1a 0xa5457082e90c66) (w 0x214c09986a30456 0x197426e82951936 0x197406340f18c1a 0x1bdc136814b0c1a)) (q (w 0x18cc32380bf0e3e 0x30406885e6818f 0x7d401e85530baa 0x94445285fb0a46) (w 0x1b9432e80c9061a 0x1c7c37b814b0c1a 0x8ac3198647017e 0xb9c17282e310a6)))) (q (q (q (w 0x2252060c26d0c92 0x2b9c06988170232 0x1312064c13309ba 0x2e3a068cbdd084e) (w 0x34440b83730232 0x1a6c39f80270312 0x1dec09b80c90ff2 0x4cc17182e90182)) (q (w 0x31c11588530c92 0x191c27980f10b7e 0x9b444b869f0c66 0x45401180130ba2) (w 0x6dc31180ea8183 0xa5422081470ffa 0x225c34c801309ba 0x4cc30584f5022a))) (q (q (w 0x1bc306884110a6 0x9b411586bf114a 0x18cc32380c1038a 0x35c21340138046) (w 0x12ac26281710872 0x3d40f780f68183 0xce412882e505ce 0x8ac4298649007a)) (q (w 0x52c3238051013a 0x9b4066871f0dee 0x50c01186330ca2 0x18cc32380bf0026) (w 0x45c54184ca8027 0x1e54319865109ba 0xa546228bfb0a22 0xc30687050f32))))))) (q (q (q (q (q (q (w 0x32d441a403d8046 0x28bc31986471076 0x27c5ff40c78046 0x296434d874b114a) (w 0x18cc32380270e82 0x75c3398818804f 0x256c15681b70182 0x9c0c480cd14b2)) (q (w 0xb8c17382e50266 0xa54034826d10a6 0x1efc41d8829007a 0x28bc319865117e6) (w 0x1a2013c0c70046 0x28bc013877d05d2 0xf4158811e804f 0x3061828648813f))) (q (q (w 0x144064c11f04da 0x9e01e8023004e 0x8441ec832b0879 0x83c5a281230ae6) (w 0xf626e85270a12 0x384066c1650eb9 0x194432381f7196a 0x190400340d38c66)) (q (w 0x157c17381f50f66 0x2dbc3248139027a 0x16fc06988310456 0x266c31986510c8e) (w 0x1bdc136814b13ea 0x4340c440d38e3e 0x191c65a875d08c2 0x1bdc136814b0c66)))) (q (q (q (w 0x204a06bc2af0e3e 0x19cc087810501a2 0x6dc0378015032a 0x24040eb88a514be) (w 0x192409982e305ce 0x1ecc3ad822b16de 0x34c2c680d71062 0x296415582af055a)) (q (w 0x1604011826d0296 0x18cc323805f0ba2 0x9c009871f0dee 0x4c0118295007a) (w 0x47c2c6403d804e 0x1944009805f1452 0xf40a180270c66 0x14413680c104da))) (q (q (w 0x4c2013c03d0046 0x18441e883101ae 0x9c3198647018e 0x191c030403d8046) (w 0xf402880270c66 0x288c40a403d8046 0xbac4b9884280bf 0x9c306865d00d2)) (q (w 0x1e62034c09f00c3 0xc02880690192 0x1b42028c0610046 0xf4013801309ba) (w 0x4e0118051052a 0xc94019402380e6 0xce03180ca804f 0x2b8452c86e50115))))) (q (q (q (q (w 0x1f3c3ce803d8c1a 0x13c3eb8b150fb2 0x14ec00987d30026 0x1e4c58a803c80a3) (w 0x1e5c3cc87810f1e 0x14429d83010006 0x1861808050807b 0xc019c0330f31)) (q (w 0x184028803d00d3 0x20c0208636807b 0x75c452861302d6 0x7c417282e70c8e) (w 0x297c306863303f2 0x2d943e987d515c2 0x1e743e7804f0fae 0xf400183c10026))) (q (q (w 0xbc21581c080a3 0xc4088892d0b36 0x1bc0068879023a 0x18040f688a50aae) (w 0x297c37286470b0a 0xb941738c95057a 0x18343198513110e 0x1e4c5708a590456)) (q (w 0x1e643c0878f0f2a 0x14401e80030f2e 0xca006c0510602 0xc028800d0602) (w 0x2bcc022879a801b 0xc006860d0cba 0xf8407c8a2c805f 0x1e643c980cb11a6)))) (q (q (q (w 0x1e5411580130f0a 0x1d2a017c003005e 0x4c5bb8195036e 0x1dac174830a8067) (w 0x183432e80130066 0x112c08781888067 0xf74505832d0e9a 0x18343ec88d307c2)) (q (w 0xcc07288970d32 0x64a019c013005e 0x2dc12982550452 0xc2c3cf82e505ce) (w 0x191c019806f011e 0xbc30686330cba 0xce00987d30f9e 0x2bcc17189990fb5))) (q (q (w 0x295c306865d0616 0x28b45b889c4807b 0xf45b287d511ea 0x27d4019899b14ae) (w 0x36017800d0026 0x360068301005d 0x13a017c0f90be9 0xce009800d00d2)) (q (w 0xcc01ec01302f5 0xe9c11c400d801a 0x168c2e08585147a 0xb4c35e86e103d6) (w 0x191c37b8bcd0c02 0xb9c15e865d0dca 0x1834319871f05ca 0x180a019cae114b2)))))) (q (q (q (q (q (w 0x70c3cd893105d6 0x5a44c0404582be 0x104c2f98491071e 0x15a40ee84d9014a) (w 0x1140c483c10092 0x1e1429d80330f2e 0x4c27987810f1e 0x116001800d0f32)) (q (w 0x180c3c684910255 0x1143cd82eb1446 0x24c2028c0030f32 0xbac301852903c2) (w 0x114028879b16a6 0x13cc29d80330f2e 0x1e3c3c08799001a 0xce00180130f0a))) (q (q (w 0x296432382e50169 0x2212022c63315c2 0xd0c465817d06da 0x2e422340518456) (w 0x5f43c6832d0676 0x13cc1e084dd01aa 0x191c44b86990f1e 0x1e544fa899b0c66)) (q (w 0x62409788d307c2 0x191c4cd83e100a2 0x1e5431989f511a6 0xce001800d0066) (w 0x14743c68c130a65 0x28f4023842b0752 0xff427585871642 0x1a643c783c107c2)))) (q (q (q (w 0x11e30686e5112e 0x186c12982290001 0x6c1ee80ff00de 0x1e3449589a5065a) (w 0x2cd435c80b7007e 0x18c4b08125008e 0x1e642798c2305ea 0x1a6400681430f02)) (q (w 0xcc3198647112e 0x6e00180130f0a 0x11e17a80a3027d 0x29c175872d0f95) (w 0x1e34023879b1262 0x25841ff82210302 0x4c3c28c2305ea 0x1e5c00680330286))) (q (q (w 0x28f200dc0030036 0xd428880b307c2 0x14629c8509139e 0x184451e851d0ba5) (w 0x44c04183e10856 0xdb402083a307b6 0x14426c8c431242 0xf0461189610132)) (q (w 0x266c0cb878f0f32 0x5403781ed13ea 0x191c115879704a2 0x191c0068b910c66) (w 0xcc00d87950c66 0x5600180130f0a 0x13744d2832d02f9 0x50c042878d0083))))) (q (q (q (q (w 0x18cc32388970d32 0x4c3c2801b0f2a 0x54019896107fe 0xc040018799001a) (w 0xc04011400d8046 0x6e1158044802b 0x17ec36d85171749 0xb9c03d80750baa)) (q (w 0xe405b8acd05ca 0x204c40b87ad15c2 0x2fc30686e51982 0xaa019c6330c8e) (w 0x2dc17282e705ae 0x1e3435c8ae11756 0xdb440080330f26 0x27d4467869d0dea))) (q (q (w 0x285c19581891866 0x34181802d0ba2 0xae26f84ed0a76 0xce057885d00b1) (w 0x1bc03889f90e86 0x307c3e18c351036 0x225c58a869d0c12 0x14ec00683c113ea)) (q (w 0x4bc26f84ed0073 0x81c049402b8056 0xe3402982ef18e2 0x12b442d40518076) (w 0xcac0358383169a 0x1d1c660875480b3 0x15341ec853706da 0xb4c2a98b4d17d2)))) (q (q (q (w 0x2fc02285230446 0x1bd437286471002 0x18cc17282e70d3a 0x2b8452c89f50c1a) (w 0x13cc29d85bf0026 0x1640c480510ba2 0x1660068303005a 0x1e5c030c173102d)) (q (w 0xb40288059104a 0xae015800d0606 0xb41c6887f00a5 0xe2028c00d0606) (w 0xac09780510056 0x13ac59c82ca8057 0x296c23180370682 0xb456c8599020e))) (q (q (w 0xb244b082f50016 0xfc0ea40379846 0xbd401684ed0076 0x8ba01cc00d0606) (w 0x2d341fc805715fe 0xfe00683d9095e 0x133a028c1a30055 0x22f40a2899d07de)) (q (w 0x225c5c085af0746 0x24c425b89fd0bbe 0xbac028878f0f2e 0xf04209803f015a) (w 0xbd461181430a76 0xac01c885512c2 0xb2c1ae80aa8057 0x13ac08983dd0702)))))))) (q (q (q (q (q (q (q (w 0x8ac05b80c28073 0xe439e800f0e6e 0x1bc038807501be 0x191c17282e70552) (w 0x18cc5708a590e36 0xc0c01d802d0026 0x3e006802b004e 0xba42a98c030ec9)) (q (w 0x3c4cd82e30ec2 0x3e01589f515c2 0x1d44168c410185 0xb9c58a80df016e) (w 0x191c13f83850e36 0x4c3198ae114b2 0xb4015800f025e 0x3e01d8303001a))) (q (q (w 0x205403b83530669 0x8ac16b84fd147a 0x64c0eb8a5f0a2e 0x177433c871f0d86) (w 0x62c03a807b06aa 0x332013c60d0dca 0x2dbc4fc80f301ce 0xe6006826f0272)) (q (w 0x9fc173802701bd 0x4c5708a590e36 0x9e31986470782 0x296456b802105bd) (w 0x307441c804318ce 0x2fc01c8027104a 0x27d431988c50c8e 0x3c015800d0b7e)))) (q (q (q (w 0x64a01cc5d1004f 0x1bd41bc86010586 0x310c13f82e703e2 0x29645708a5f13ea) (w 0x241c3c687950456 0xe43c0878f0f26 0xac00685bf0ba2 0x2c54013400f801e)) (q (w 0x3102007c00f025e 0x1bc022806b0152 0x38c58a871b0316 0x13cc01680130076) (w 0x191c05f860d0dca 0x3426e8ae70c66 0x5cc5588044804f 0x1b9427980130316))) (q (q (w 0x209403040398c1a 0x191c05f80270072 0xc0c015800f0c66 0x1e3c00d8794804f) (w 0x3c27980270f02 0x82007c02b0026 0x191c11584db15ae 0x68c007401b8c66)) (q (w 0xb401785828043 0x1bc3ca822b0606 0x2c31986471722 0x84015800d001e) (w 0xf840208854804f 0x14443d08a3d0152 0x7b40138ae70a12 0x297c37286990c8e))))) (q (q (q (q (w 0x137430688970c66 0x3c0a1800b001a 0xac3ca822b0f2e 0x1bc019400f8042) (w 0xbdc591869d0e86 0x30d440d8aa313ea 0x14ec1e087c3105a 0x137c007807d09da)) (q (w 0x36a010cb15001a 0xf640c4875d01da 0xf842488b6d0656 0x1d6a013c8d3112a) (w 0x36c1b680ed0c6e 0xcac1ec8189161e 0x234c24883e116da 0x8ac006800f112a))) (q (q (w 0x340078021004e 0xf845b684e0804f 0x3c44a88d30922 0x6c650402b801a) (w 0x84015401b94b2 0xcac2fa4027804e 0xb41ff83f70126 0xdb431b86a8805f)) (q (w 0x12fa017c22b005e 0x1c7c36184db02de 0xcc58a88368067 0x183432e81c5005e) (w 0x84006800f0606 0x20f2017c03b004e 0x6c41b403380be 0x16fc3e1882d186a)))) (q (q (q (w 0xbc0198b15001a 0x2aa00dc0270042 0x137402d85070546 0x193429381dd18f6) (w 0x9e2d8839c8043 0x283c40184f10bdd 0x16c51d85210aea 0x264c2aa802709ba)) (q (w 0x19342938af70042 0x2c546208a5e8043 0x3426e805b03da 0x3c00d8021012a) (w 0x312013c00d0606 0x8401383c1025a 0x34007801b0606 0x13b40a9879a8037))) (q (q (w 0x6c00784df0092 0xc742118b12804f 0x1ae4097842905de 0xb64be802d0076) (w 0x1e340158a230f35 0x310c2a9836d005a 0x3c18189070e9e 0x1e541158793001a)) (q (w 0x4ba013c01b004e 0x3400d80270042 0x28ca00dc00f0606 0x18dc2a9836d12fa) (w 0xdc43a822b0e9e 0x25841ff800b0b06 0x19414881768043 0x15541ec82b50526)))))) (q (q (q (q (q (w 0x149c507846517b2 0xb241ff88930042 0xc0c61182f512c2 0x6c0cb800d001e) (w 0x297a006c0230602 0x12c3c2400f83da 0x48200dc00d0026 0x5400d800d002e)) (q (w 0x5c4868cc6802f 0x23200dc003001a 0x136452f834f0432 0xcb4286850703da) (w 0x1e403f827b088e 0x28f41d4851101d2 0x23443428699146a 0x225c1f38b210dca))) (q (q (w 0x1e0429d860d0be2 0x3448687890f1e 0x2ed2010c0170286 0x147c5e682b905ca) (w 0x28d41158a3d0ab2 0x21d42f8891b11a2 0x1e64009890d0042 0x1e243c78781002e)) (q (w 0x6c279800d0006 0x2f0a00dc017007a 0x4c00b804f0006 0x287c63b401b8036) (w 0x10344e94021803e 0xccc4e6805510aa 0x8e0a188970d32 0xa9c13a8287010d)))) (q (q (q (w 0x25b4010802301ca 0x341fa819712d2 0x308c164858305ea 0x166426f8013009e) (w 0x21541b686fe8043 0x21d411580ef0c6e 0x2c2cc805d0042 0x1b5c17a800d07ea)) (q (w 0x31da010c5830be2 0x7fc25985210236 0xf641538065004a 0xc40ce827508ca) (w 0xbd40cb80210222 0x5c0278c230592 0x2c1a010c01b0026 0xa9c29a802904e2))) (q (q (w 0x119400f80350596 0x24083846314b6 0xb2417a8021000a 0x4c00b804f1846) (w 0x258400b401f8036 0xa9c26c8b168043 0x1340c840238de6 0x15b44588bbd0a42)) (q (w 0x88c63a896f0ae2 0x8c0f6820104a2 0xe2c00e88550826 0x2c0cb84630596) (w 0x1bdc2f888d10592 0x119400681430e3e 0x6c00f8013009e 0x5c17a805d1846))))) (q (q (q (q (w 0xfa451e401d8042 0x74152850d0a22 0x11941a583f50b32 0x332400f8013009e) (w 0x3461180210036 0x215200ec0170016 0x8c06784130332 0xbd4005800d054e)) (q (w 0x13c08381430592 0x258a011cc230026 0x15c412185bd0886 0x2ef405885cf03ca) (w 0x88c25c896f0a06 0x19401181ed04a2 0x2404b84630596 0xb2417a8197003a))) (q (q (w 0x1c7c37b85f111a2 0x4c0278465001a 0x308c010801b003e 0x67413a4009802e) (w 0x80c0888031054e 0x4c0278197000a 0x8ac036850e800b 0xd2c004887509ba)) (q (w 0x17c44688465000a 0xbd4010801f0016 0x13c61182c9001a 0xf400d8013002e) (w 0x277c1844009802e 0x1e6c02487610aa6 0x67447784df162a 0x1e1406580310222)))) (q (q (q (w 0x244fa899b0026 0x2ba200bc0030f32 0x1b0424f8529151e 0x340ab8a1d09ba) (w 0x2400987850442 0xbec044401b8006 0x88458a879b0036 0x4c0018785002e)) (q (w 0x325452c40178012 0x5e00b80030037 0xc00b81bd0035 0x1e241f588d2802f) (w 0xc00b872b001a 0xc62d8764802f 0x1e41294017802e 0x3fc30d80010452))) (q (q (w 0x1a643238c89017a 0x4c44b863318ba 0x1e6406580110286 0x1e243c080130f0a) (w 0xc3c98017001a 0x600b8c23024a 0x1374115800f0de5 0x3e005800d10ea)) (q (w 0x247452484d90175 0x24c42b18553046a 0x29c389821b0bb6 0x3c29d8047015a) (w 0xaa415c82bd000a 0x1e043cc8581176a 0x182c30687110f1e 0x258411082f50c66))))))) (q (q (q (q (w 0x2400980030f0a 0x3c1018508800b 0x24e404d851109ba 0x1e140048005060a) (w 0x5c00187990026 0x600b8c230002 0x2a22001c00d0095 0x1c1b8864904f2)) (q (w 0x8ac52c82090a86 0x8d43ca89070ec2 0x16042e8858d0092 0x1e3c3c085bf0012) (w 0x27d44cd87930f12 0x137c00685f10d8a 0x40018b150f36 0x1e1788090800b))) (q (q (w 0x242c681a9141d 0xc0008005025e 0x455483d88007 0x1c8c42a40058012) (w 0x308c2c1809d000a 0x50c319864709be 0x34001813b0102 0x46033858c801f)) (q (w 0xc61184df0009 0x3400580d8800b 0x28400386488017 0x21d4483887b0202) (w 0x1e6c175800b000a 0x2417a89610022 0x238c3c987890f1e 0x3400789f51336)))) (q (w 0x1600080030286 0xa4406e806502ed 0x119458385e107b2 0x65c61182f50592) (w 0x149c0098003009e 0x24002800d0032 0x5400189610002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h24 h29 h32 h48 h55 h57 h59 h61 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2388961 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4116,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,Z2053,Z3328⟩,⟨(R u23 Z320 23),(R u18 Z1303 18),Z2309,Z3670⟩,⟨Z534,(R u127 (R u95 Z1598 95) 127),Z2623,Z3849⟩,⟨(R Z747 u31 31),Z1880,Z2859,Z3961⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,Z2097,Z3462⟩,⟨Z385,(R (R Z1367 u31 31) u59 59),Z2354,Z3742⟩,⟨Z558,(R u98 Z1736 98),Z2670,Z3884⟩,⟨(R u48 Z786 48),(R u34 Z1910 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4164,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),(R u98 Z2160 98),Z3539⟩,⟨(R u1 Z424 1),Z1423,(R u63 Z2396 63),Z3786⟩,⟨(R u29 Z634 29),Z1781,(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R (R Z828 u96 96) u112 112),Z1958,Z3086,Z4014⟩⟩,⟨⟨Z277,(R (R Z1232 u87 87) u96 96),(R u108 Z2259 108),Z3616⟩,⟨(R Z509 u66 66),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2539 u97 97) u121 121),Z3817⟩,⟨Z701,(R u108 (R u98 Z1836 98) 108),Z2768,Z3938⟩,⟨(R u82 Z907 82),Z2011,Z3220,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),(R Z2062 u112 112),Z3337⟩,⟨Z331,(R u82 Z1323 82),(R Z2324 u111 111),Z3688⟩,⟨Z542,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨(R u95 Z753 95),Z1887,(R (R (R Z2884 u24 24) u55 55) u64 64),Z3969⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 (R u23 Z1037 23) 29),(R (R Z2115 u97 97) u121 121),Z3467⟩,⟨Z395,Z1394,Z2364,Z3756⟩,⟨(R u108 Z600 108),(R u98 Z1742 98),Z2679,Z3896⟩,⟨(R u32 Z791 32),(R u34 Z1922 34),Z2965,Z3996⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1120 82),(R (R Z2193 u44 44) u59 59),Z3572⟩,⟨(R u65 Z441 65),Z1430,(R u63 Z2402 63),Z3793⟩,⟨Z646,Z1792,(R (R Z2748 u119 119) u125 125),Z3920⟩,⟨(R u18 (R u1 Z836 1) 18),Z1971,(R u108 Z3111 108),Z4038⟩⟩,⟨⟨Z293,(R u57 (R u29 Z1242 29) 57),(R (R u108 Z2271 108) u112 112),Z3620⟩,⟨Z517,(R u32 (R u29 Z1503 29) 32),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨Z706,(R u108 (R u98 Z1840 98) 108),Z2781,Z3942⟩,⟨(R u82 Z914 82),(R u48 Z2019 48),(R (R Z3226 u125 125) u128 128),Z4099⟩⟩⟩,⟨⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u82 Z998 82),(R u57 Z2070 57),Z3384⟩,⟨Z344,(R u82 Z1332 82),Z2329,Z3706⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),Z2647,Z3873⟩,⟨(R u95 Z764 95),Z1894,(R (R Z2907 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨Z172,Z4153,Z172,Z172⟩,(R (R Z1071 u87 87) u93 93),(R u34 Z2134 34),Z3493⟩,⟨Z403,(R u32 Z1401 32),(R Z2376 u112 112),Z3761⟩,⟨Z612,Z1754,Z2690,Z3906⟩,⟨(R u48 Z795 48),(R u98 Z1938 98),Z2991,Z4004⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R u108 Z2200 108),Z3579⟩,⟨(R u65 Z450 65),(R Z1442 u96 96),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3801⟩,⟨Z657,Z1799,(R (R Z2752 u119 119) u125 125),Z3928⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1984 u55 55),Z3177,Z4043⟩⟩,⟨⟨(R u23 Z308 23),Z1264,Z2283,Z3637⟩,⟨Z524,(R u29 Z1510 29),(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨Z720,Z1855,Z2789,Z3950⟩,⟨(R u23 Z924 23),(R u48 Z2029 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),(R u57 Z2083 57),Z3424⟩,⟨Z353,Z1344,(R u48 Z2333 48),Z3722⟩,⟨Z554,(R u34 Z1720 34),Z2655,Z3880⟩,⟨(R u32 Z780 32),(R Z1903 u97 97),(R u57 Z2920 57),Z3979⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4158,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),(R u98 Z2152 98),Z3500⟩,⟨(R u1 Z417 1),(R u32 Z1407 32),(R u63 (R u48 Z2388 48) 63),Z3765⟩,⟨(R u29 Z630 29),Z1777,Z2699,Z3911⟩,⟨Z805,(R u98 Z1948 98),(R Z3013 u121 121),Z4008⟩⟩,⟨⟨Z244,Z1224,(R u108 Z2252 108),Z3596⟩,⟨Z491,(R u29 Z1464 29),Z2488,Z3809⟩,⟨(R Z668 u93 93),(R u98 Z1826 98),Z2757,Z3933⟩,⟨(R u82 Z901 82),(R Z2006 u111 111),(R (R Z3198 u61 61) u64 64),Z4048⟩⟩,⟨⟨(R u23 Z316 23),(R u18 Z1290 18),(R Z2299 u61 61),Z3644⟩,⟨Z530,Z1545,(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨Z724,Z1872,Z2799,Z3956⟩,⟨(R u23 Z936 23),Z2041,Z3321,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4117,(R u65 Z24 65),(R u65 Z24 65)⟩,Z963,Z2056,Z3331⟩,⟨Z322,(R u18 Z1306 18),Z2311,Z3680⟩,⟨Z536,(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),Z2624,Z3854⟩,⟨(R Z748 u31 31),Z1881,(R (R Z2880 u55 55) u64 64),Z3962⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4144,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,Z2103,Z3463⟩,⟨Z386,(R u95 Z1372 95),Z2361,Z3743⟩,⟨Z562,(R u98 Z1737 98),Z2671,Z3885⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1911 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4167,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),(R u98 Z2161 98),Z3540⟩,⟨(R u1 Z426 1),Z1424,(R u63 Z2398 63),Z3787⟩,⟨(R u29 Z637 29),Z1789,(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨(R (R Z829 u96 96) u112 112),Z1959,(R (R (R Z3092 u44 44) u59 59) u64 64),Z4015⟩⟩,⟨⟨Z287,(R (R Z1233 u87 87) u96 96),(R u108 Z2265 108),Z3617⟩,⟨(R Z510 u66 66),Z1500,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z702,(R u98 Z1837 98),Z2776,Z3939⟩,⟨(R u82 Z909 82),(R u48 Z2013 48),Z3221,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4122,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z974 18),(R Z2063 u112 112),Z3339⟩,⟨Z333,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3689⟩,⟨Z543,(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R Z2644 u123 123),Z3864⟩,⟨(R u95 Z756 95),Z1888,Z2898,Z3970⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 (R u23 Z1038 23) 29),Z2117,Z3488⟩,⟨Z399,(R u32 Z1395 32),Z2365,Z3758⟩,⟨(R u108 Z601 108),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2680,Z3897⟩,⟨(R u48 Z792 48),(R u98 Z1932 98),(R u57 Z2966 57),Z3997⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1121 82),(R (R Z2195 u44 44) u59 59),Z3574⟩,⟨(R u65 Z443 65),Z1436,(R u48 Z2444 48),Z3794⟩,⟨Z648,(R Z1794 u97 97),(R Z2749 u119 119),Z3921⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1979 u55 55),(R u108 Z3113 108),Z4039⟩⟩,⟨⟨(R Z296 u66 66),(R u29 Z1247 29),(R (R u108 Z2275 108) u112 112),Z3632⟩,⟨Z518,(R u32 (R u29 Z1504 29) 32),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z707,(R u98 Z1841 98),Z2782,Z3944⟩,⟨(R u82 (R Z916 u66 66) 82),(R u48 Z2020 48),(R (R Z3227 u125 125) u128 128),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4127,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z999 82),(R u57 Z2076 57),Z3388⟩,⟨(R Z347 u87 87),(R u82 Z1334 82),(R u48 Z2330 48),Z3716⟩,⟨Z547,(R u34 (R u1 Z1668 1) 34),Z2652,Z3874⟩,⟨(R u95 Z767 95),Z1898,(R (R Z2909 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨Z175,Z4154,Z175,Z175⟩,(R (R Z1075 u87 87) u93 93),(R u108 (R u98 Z2145 98) 108),Z3495⟩,⟨Z404,Z1403,(R Z2377 u112 112),Z3762⟩,⟨Z618,Z1763,Z2691,Z3907⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1942 98),Z3003,Z4005⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R u108 Z2205 108),Z3589⟩,⟨(R u65 Z452 65),(R u29 Z1452 29),(R (R u48 Z2459 48) u64 64),Z3803⟩,⟨Z659,(R u34 Z1800 34),Z2753,Z3929⟩,⟨(R u82 (R u65 Z864 65) 82),Z1985,Z3194,Z4044⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z1283 u93 93) u121 121),Z2285,Z3639⟩,⟨Z525,(R u32 Z1513 32),Z2594,Z3833⟩,⟨Z721,Z1866,Z2793,Z3951⟩,⟨Z926,(R u48 Z2031 48),Z3317,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4132,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),Z2086,Z3427⟩,⟨(R Z377 u24 24),(R (R Z1363 u31 31) u59 59),(R u48 Z2341 48),Z3733⟩,⟨Z555,(R u34 Z1723 34),Z2656,Z3881⟩,⟨(R u48 Z781 48),(R Z1904 u97 97),(R u57 Z2921 57),Z3980⟩⟩,⟨⟨⟨Z194,Z4160,Z194,Z194⟩,(R u18 Z1094 18),(R u108 (R u98 Z2154 98) 108),Z3505⟩,⟨(R u1 Z420 1),(R u32 Z1411 32),(R u63 (R u48 Z2390 48) 63),Z3773⟩,⟨Z631,Z1778,Z2700,Z3912⟩,⟨Z808,(R u98 Z1949 98),(R Z3015 u121 121),Z4009⟩⟩,⟨⟨Z247,Z1227,(R u108 Z2253 108),Z3613⟩,⟨Z492,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u57 Z2499 57),Z3810⟩,⟨(R Z669 u93 93),(R u108 (R u98 Z1827 98) 108),Z2761,Z3934⟩,⟨(R u82 Z902 82),(R (R Z2008 u111 111) u119 119),(R (R Z3199 u61 61) u64 64),Z4049⟩⟩,⟨⟨(R u23 Z317 23),(R u18 Z1293 18),(R Z2300 u61 61),Z3651⟩,⟨Z531,Z1546,(R (R Z2616 u55 55) u59 59),Z3845⟩,⟨Z725,Z1874,Z2802,Z3957⟩,⟨Z937,Z2043,Z3323,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z964 u87 87),(R Z2059 u112 112),Z3333⟩,⟨Z328,(R u82 Z1319 82),Z2320,Z3684⟩,⟨Z539,(R u32 Z1618 32),Z2636,Z3858⟩,⟨(R Z749 u31 31),Z1882,(R (R (R Z2881 u24 24) u55 55) u64 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4145,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 (R u23 Z1025 23) 29),(R (R Z2111 u97 97) u121 121),Z3464⟩,⟨Z387,(R u95 Z1384 95),Z2362,Z3745⟩,⟨Z565,(R u98 Z1739 98),Z2673,Z3886⟩,⟨(R u32 Z789 32),(R u34 Z1916 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3994⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1115 82),Z2170,Z3542⟩,⟨(R u65 Z437 65),Z1428,(R u63 Z2399 63),Z3789⟩,⟨(R u29 Z638 29),Z1790,Z2732,Z3918⟩,⟨Z830,Z1962,(R (R (R Z3094 u44 44) u59 59) u64 64),Z4016⟩⟩,⟨⟨Z288,Z1235,(R u108 Z2269 108),Z3618⟩,⟨Z512,(R u32 (R u29 Z1501 29) 32),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨Z703,(R u98 Z1838 98),Z2778,Z3940⟩,⟨(R u82 Z910 82),(R u48 Z2016 48),(R (R Z3224 u125 125) u128 128),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),Z2064,Z3341⟩,⟨Z335,(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3703⟩,⟨Z544,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨(R u95 Z758 95),Z1892,Z2901,Z3971⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1043 29),(R u34 Z2122 34),Z3489⟩,⟨Z400,(R u32 Z1399 32),Z2374,Z3759⟩,⟨(R u108 Z606 108),Z1746,Z2681,Z3899⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1936 98),(R u57 Z2968 57),Z3998⟩⟩,⟨⟨(R u65 Z231 65),Z1126,(R Z2196 u59 59),Z3575⟩,⟨(R u65 Z447 65),Z1440,(R u48 Z2450 48),Z3799⟩,⟨Z651,(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1982 u55 55),(R u108 Z3117 108),Z4040⟩⟩,⟨⟨(R Z298 u66 66),(R u57 (R u29 Z1248 29) 57),Z2276,Z3633⟩,⟨Z519,(R u29 Z1507 29),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z718,Z1852,Z2787,Z3947⟩,⟨Z917,(R u48 Z2025 48),(R Z3228 u125 125),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4128,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1000 82),Z2077,Z3397⟩,⟨(R Z349 u87 87),Z1341,(R u48 Z2331 48),Z3718⟩,⟨Z548,(R u34 (R u1 Z1669 1) 34),Z2653,Z3875⟩,⟨(R Z772 u111 111),(R Z1900 u97 97),(R (R Z2910 u119 119) u128 128),Z3976⟩⟩,⟨⟨⟨Z184,Z4156,Z184,Z184⟩,Z1076,(R u98 Z2148 98),Z3496⟩,⟨Z405,Z1404,(R Z2381 u112 112),Z3763⟩,⟨(R u29 Z621 29),Z1768,Z2696,Z3908⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1943 98),Z3004,Z4006⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),Z2211,Z3591⟩,⟨Z455,(R u29 Z1453 29),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3805⟩,⟨(R Z665 u93 93),(R u34 Z1802 34),Z2755,Z3930⟩,⟨(R u82 (R u65 Z866 65) 82),Z1997,Z3195,Z4045⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z1286 u93 93) u121 121),Z2294,Z3641⟩,⟨Z528,(R u32 Z1515 32),Z2598,Z3835⟩,⟨Z722,Z1867,Z2794,Z3953⟩,⟨(R u23 Z934 23),Z2034,Z3318,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4141,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1011 82),Z2091,Z3428⟩,⟨Z380,(R (R Z1364 u31 31) u59 59),(R u48 Z2343 48),Z3735⟩,⟨Z556,(R u34 (R Z1729 u2 2) 34),Z2664,Z3882⟩,⟨(R u32 Z783 32),Z1905,(R u57 Z2922 57),Z3983⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4161,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),(R u108 (R u98 Z2157 98) 108),Z3536⟩,⟨(R u1 Z421 1),(R u32 Z1412 32),(R u63 (R u48 Z2392 48) 63),Z3774⟩,⟨(R u29 Z632 29),Z1779,(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨Z814,(R u98 Z1950 98),(R Z3016 u121 121),Z4010⟩⟩,⟨⟨Z275,(R (R Z1229 u87 87) u96 96),(R u108 Z2257 108),Z3614⟩,⟨Z497,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2511,Z3813⟩,⟨(R Z670 u93 93),(R u98 Z1828 98),Z2762,Z3935⟩,⟨(R u82 Z903 82),(R (R Z2009 u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4079⟩⟩,⟨⟨Z318,(R u18 Z1297 18),(R Z2302 u61 61),Z3661⟩,⟨Z532,(R (R Z1547 u93 93) u96 96),(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨Z729,Z1875,Z2804,Z3959⟩,⟨Z941,Z2044,Z3325,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z966 u87 87),(R Z2061 u112 112),Z3335⟩,⟨Z330,(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3686⟩,⟨Z541,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨(R Z750 u31 31),Z1886,(R (R (R Z2883 u24 24) u55 55) u64 64),Z3967⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4146,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1032 29),(R (R Z2114 u97 97) u121 121),Z3465⟩,⟨Z393,(R Z1391 u123 123),Z2363,Z3746⟩,⟨(R u108 Z595 108),(R u98 Z1740 98),Z2678,Z3895⟩,⟨(R u48 Z790 48),(R u34 Z1917 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3995⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1119 82),(R (R Z2191 u44 44) u59 59),Z3543⟩,⟨(R u65 Z440 65),Z1429,(R u63 Z2401 63),Z3792⟩,⟨Z645,Z1791,(R (R Z2747 u119 119) u125 125),Z3919⟩,⟨(R u18 (R u1 Z833 1) 18),Z1965,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4036⟩⟩,⟨⟨Z289,(R u29 Z1236 29),(R (R u108 Z2270 108) u112 112),Z3619⟩,⟨Z513,(R u32 (R u29 Z1502 29) 32),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨Z705,(R u108 (R u98 Z1839 98) 108),Z2779,Z3941⟩,⟨(R u82 Z912 82),Z2017,(R (R Z3225 u125 125) u128 128),Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4125,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z997 82),(R u57 Z2067 57),Z3382⟩,⟨Z341,(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3704⟩,⟨Z545,(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨(R u95 Z762 95),Z1893,(R (R Z2906 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,(R (R Z1070 u87 87) u93 93),(R u34 Z2125 34),Z3491⟩,⟨Z401,(R u32 Z1400 32),Z2375,Z3760⟩,⟨(R u108 Z607 108),Z1751,Z2682,Z3901⟩,⟨(R u32 Z794 32),(R u98 Z1937 98),(R u57 Z2971 57),Z4003⟩⟩,⟨⟨(R u65 Z232 65),(R u23 Z1141 23),(R u108 Z2198 108),Z3577⟩,⟨(R u65 Z449 65),(R Z1441 u96 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3800⟩,⟨Z653,(R Z1796 u97 97),(R Z2751 u125 125),Z3926⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1983 u55 55),(R (R Z3119 u123 123) u128 128),Z4042⟩⟩,⟨⟨Z300,(R u57 (R u29 Z1254 29) 57),Z2281,Z3635⟩,⟨Z522,(R u29 Z1509 29),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨Z719,Z1854,Z2788,Z3949⟩,⟨(R u23 Z922 23),(R u48 Z2028 48),(R Z3229 u128 128),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4129,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1007 82),(R u57 Z2080 57),Z3422⟩,⟨(R Z352 u87 87),Z1343,(R u48 Z2332 48),Z3719⟩,⟨Z551,(R u34 Z1719 34),Z2654,Z3879⟩,⟨Z777,(R Z1901 u97 97),(R Z2911 u128 128),Z3977⟩⟩,⟨⟨⟨Z185,Z4157,Z185,Z185⟩,(R u18 Z1081 18),(R u98 Z2151 98),Z3498⟩,⟨Z406,(R u32 Z1406 32),(R u63 (R u48 Z2385 48) 63),Z3764⟩,⟨(R u29 Z628 29),Z1769,Z2697,Z3910⟩,⟨Z804,(R u98 Z1944 98),Z3010,Z4007⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3594⟩,⟨Z486,(R u29 Z1455 29),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3806⟩,⟨(R Z667 u93 93),(R u34 Z1811 34),Z2756,Z3932⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),Z3196,Z4046⟩⟩,⟨⟨Z315,Z1288,(R Z2297 u61 61),Z3642⟩,⟨Z529,(R u32 Z1516 32),Z2610,Z3837⟩,⟨Z723,Z1868,Z2795,Z3955⟩,⟨(R u23 Z935 23),Z2040,Z3319,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1012 82),Z2094,Z3460⟩,⟨Z383,(R (R Z1366 u31 31) u59 59),(R u48 Z2345 48),Z3739⟩,⟨Z557,(R u98 Z1735 98),Z2665,Z3883⟩,⟨(R u48 Z784 48),(R u34 Z1906 34),(R u57 Z2932 57),Z3984⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4163,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),(R u108 (R u98 Z2158 98) 108),Z3538⟩,⟨(R u1 Z423 1),(R u32 Z1413 32),(R u63 Z2394 63),Z3784⟩,⟨Z633,Z1780,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R (R Z826 u96 96) u112 112),Z1955,Z3071,Z4013⟩⟩,⟨⟨Z276,(R (R Z1230 u87 87) u96 96),(R u108 Z2258 108),Z3615⟩,⟨Z498,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2538 u97 97) u121 121),Z3816⟩,⟨Z671,(R u98 Z1829 98),Z2767,Z3936⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),(R (R Z3201 u61 61) u64 64),Z4081⟩⟩,⟨⟨(R u23 Z319 23),(R u18 Z1299 18),Z2307,Z3665⟩,⟨Z533,(R (R Z1548 u93 93) u96 96),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z735,Z1877,Z2805,Z3960⟩,⟨Z951,Z2047,Z3327,Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
