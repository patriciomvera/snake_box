import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1876035) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 680003) (lf 1062978719843958954)) (node (lf 3154239495) (lf 12684992683) (lf 15906611405) (lf 136905573990584)) (node (lf 118209782145159) (lf 4094107701) (lf 972895731106496662) (lf 3211609)) (node (lf 121506840682645) (lf 136901614182553) (lf 753752) (lf 12215148598))) (node (node (node (lf 10134560903) (lf 133055537627226) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 6912794631) (lf 7315726385)) (node (lf 936845490254889100) (lf 97318524510375) (lf 63227757748243) (lf 3326211)) (node (lf 101715094446217) (lf 31339772796951) (lf 66526426767385) (lf 10939990040)) (node (lf 17044242358287) (lf 102816351084699) (lf 893029) (lf 16241279011))) (node (node (lf 1812062219) (lf 15637749897) (lf 14564335817) (lf 133605898215603)) (node (lf 14161207443) (lf 106114751783081) (lf 1089990970819895442) (lf 3162411)) (node (lf 50031738724379) (lf 35737953558581) (lf 50583642456138) (lf 10940022812)) (node (lf 10805813401) (lf 4094124061) (lf 128108608413863) (lf 102266795671606))) (node (node (lf 7453250302387237781643) (lf 129205167038635) (lf 120410282221707) (lf 1117027414004498612)) (node (lf 47830836387863) (lf 102816619602099) (lf 16443416725) (lf 3178821)) (node (lf 120409073868939) (lf 94300641436780481642561560) (lf 6241869853) (lf 11677319198)) (node (lf 1417379) (lf 1581121) (lf 136904835915945) (lf 15369453626)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 1679561) (lf 7315742765)) (node (lf 95667109314694) (lf 15906250925) (lf 5033746447) (lf 7852630077)) (node (lf 963870386017198214) (lf 12685058227) (lf 5973401685) (lf 3342691)) (node (lf 121506572181645) (lf 1531963) (lf 1859683) (lf 12886237248))) (node (node (node (lf 11208351879) (lf 15704342629) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 118210990497927) (lf 852016)) (node (lf 1812127763) (lf 792729753094504590) (lf 102158438020455122562727954) (lf 3277083)) (node (lf 6789122479188201341064) (lf 30790016974870) (lf 136903762043081) (lf 105563317338136)) (node (lf 17044175241230) (lf 103366643761306) (lf 1941733) (lf 100067235512366))) (node (node (lf 5033385995) (lf 58827026571307) (lf 14564270217) (lf 133605831098546)) (node (lf 7748434236364146507923) (lf 12953460905) (lf 6241853525) (lf 3178801)) (node (lf 50029859659787) (lf 66524816023607) (lf 121510733439131) (lf 105563585773596)) (node (lf 105563922071704) (lf 4094074909) (lf 15503777959) (lf 119858981978166))) (node (node (lf 95118293049483) (lf 129205167022219) (lf 119860459298954) (lf 66528306077785)) (node (lf 47832446984211) (lf 133603213615283) (lf 48934106587159) (lf 3293509)) (node (lf 981886983818403978) (lf 106115288719529) (lf 761941) (lf 548894)) (node (lf 1876137) (lf 35737953509409) (lf 1117020815994978472) (lf 136351925076026)))) (node (node (node (node (lf 89070240874630) (lf 126458199326806) (lf 89070240874630) (lf 89070240874630)) (lf 127004935774343) (lf 1876173) (lf 130307900154029)) (node (lf 14027202703) (lf 8707709976289488486540) (lf 4966629390) (lf 7785381948)) (node (lf 84122774184073) (lf 12416622741) (lf 66526426882121) (lf 3309941)) (node (lf 8117288054694580748428) (lf 32439015923739) (lf 106994141370980030466244642) (lf 14631067738))) (node (node (node (lf 13356032135) (lf 16643981413) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 1646665) (lf 63228563054643)) (node (lf 5570256915) (lf 35737416622121) (lf 133605361361107) (lf 3227941)) (node (lf 7969822190145161576584) (lf 101717107957911) (lf 136903761928345) (lf 10201374744)) (node (lf 2214846493) (lf 35738222026805) (lf 57181517660230) (lf 117659421818926))) (node (node (lf 11476770955) (lf 58827026554891) (lf 6107537483) (lf 7852679253)) (node (lf 99516339658901) (lf 63225610018867) (lf 14832804051) (lf 3277107)) (node (lf 85232590831888008332066826) (lf 66524816023605) (lf 120960977617050) (lf 10469810204)) (node (lf 417827) (lf 106115557187741) (lf 7047274569) (lf 128655075131446))) (node (node (lf 112711552966797) (lf 1417261) (lf 6241755211) (lf 66528238960728)) (node (lf 47832446984199) (lf 133603213598867) (lf 48384350666774) (lf 3162443)) (node (lf 51131384569883) (lf 136901614297257) (lf 761885) (lf 1875998)) (node (lf 1026919682631073954) (lf 35737886392352) (lf 59380809351210) (lf 12885729344)))) (node (node (node (node (lf 4764852231) (lf 14630559834) (lf 4764852231) (lf 4764852231)) (lf 8486322024707362447522) (lf 5839069255) (lf 1925351)) (node (lf 14027202721) (lf 26391433527334) (lf 63227757764691) (lf 3195139)) (node (lf 101715094462601) (lf 16443154581) (lf 66526426865689) (lf 3219847)) (node (lf 8117414157133615890572) (lf 32438948806682) (lf 1089999767986790562) (lf 15435874339))) (node (node (node (lf 11342651529) (lf 136354877866086) (lf 11342651529) (lf 11342651529)) (lf 11879653513) (lf 14027399367) (lf 63228495937586)) (node (lf 12013707411) (lf 4362477609) (lf 133605361344659) (lf 3162407)) (node (lf 17044376608779) (lf 101167352135830) (lf 1794139) (lf 133051108442136)) (node (lf 2214830105) (lf 33539064504349) (lf 15638257891) (lf 126455514972206))) (node (node (lf 13624270987) (lf 90068884532266470469812234) (lf 7181262859) (lf 112434528969722038816768052)) (node (lf 1237015) (lf 63225610002451) (lf 16443449557) (lf 3277113)) (node (lf 102814874558603) (lf 66524816023577) (lf 1810525) (lf 133051376877596)) (node (lf 1466531) (lf 106115557073053) (lf 8121032777) (lf 12482797626))) (node (node (lf 2080497675) (lf 4094042157) (lf 13758980237) (lf 136905641238745)) (node (lf 100615582834823) (lf 8929061901273685835922) (lf 118211661586583) (lf 3162451)) (node (lf 103914386186389) (lf 136901614280857) (lf 121510666338460) (lf 16643981342)) (node (lf 56628540153895) (lf 106115489988768) (lf 15906726059) (lf 133053792796736))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874371) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88858040197222780681601030) (lf 811075) (lf 1941613)) (node (lf 3154370575) (lf 11611234445) (lf 14832738445) (lf 1121530463204868280)) (node (lf 819738705199775878) (lf 7852204085) (lf 118761685827734) (lf 3318163)) (node (lf 103914654638221) (lf 7084382990303170461848) (lf 6174736416) (lf 12482723875))) (node (node (node (lf 11208302727) (lf 136354072559706) (lf 11208302727) (lf 11208302727)) (lf 3288670247) (lf 56630687883271) (lf 884840)) (node (lf 936845490254889096) (lf 96218744414351) (lf 63228026183699) (lf 3350935)) (node (lf 119307280490633) (lf 31339772698647) (lf 103972048106303450790821912) (lf 95667712540696)) (node (lf 17594266632214) (lf 846779546229620890) (lf 958565) (lf 16241680498))) (node (node (lf 2885804043) (lf 8560118009301034123400) (lf 15638077641) (lf 134156727894226)) (node (lf 12013756563) (lf 11879702697) (lf 5973385299) (lf 3244331)) (node (lf 32437673615379) (lf 66524279136309) (lf 50583642456090) (lf 95667980976156)) (node (lf 106113677893785) (lf 4362575925) (lf 15504007367) (lf 105565330604086))) (node (node (lf 10537246859) (lf 129204227498123) (lf 129206375243915) (lf 1103514964915290292)) (node (lf 47832447000599) (lf 100617462112403) (lf 9003002018649834406036) (lf 3195205)) (node (lf 837755303000948874) (lf 106115288719541) (lf 6241869909) (lf 12214255646)) (node (lf 1482915) (lf 35738222010417) (lf 136904835670185) (lf 126456320278586)))) (node (node (node (node (lf 1204363) (lf 119861129461846) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 1745097) (lf 893005)) (node (lf 9597722761) (lf 12684992653) (lf 606278) (lf 7315628093)) (node (lf 963870385950048390) (lf 12148170901) (lf 5973401673) (lf 3309929)) (node (lf 121508719730837) (lf 33539064487979) (lf 63229100089443) (lf 14362001443))) (node (node (node (lf 13355835527) (lf 15705350250) (lf 13355835527) (lf 13355835527)) (lf 7046832169) (lf 127008023044231) (lf 1990771)) (node (lf 3422740499) (lf 1450033) (lf 120410953392339) (lf 3293473)) (node (lf 7969714099905612644488) (lf 30790016876566) (lf 119311441666201) (lf 10201096216)) (node (lf 1318945) (lf 846779546229620890) (lf 2007269) (lf 102266258800686))) (node (node (lf 5033517067) (lf 58827831877675) (lf 15638012041) (lf 2007157)) (node (lf 86321931657363) (lf 864788446912544936) (lf 7852466261) (lf 3211569)) (node (lf 50031738740763) (lf 66524279136297) (lf 120410684874907) (lf 10469531676)) (node (lf 1335331) (lf 95507501207548606221221916) (lf 1044962122311188646) (lf 12214640694))) (node (node (lf 112710479093899) (lf 8633913991695816810658) (lf 128656552321162) (lf 66528306077753)) (node (lf 30238650327047) (lf 102816619585683) (lf 48934106488855) (lf 3342661)) (node (lf 981886983751221386) (lf 106115288719513) (lf 6241820701) (lf 14362001438)) (node (lf 1482925) (lf 35738154893360) (lf 1925227) (lf 12885450816)))) (node (node (node (node (lf 1105927) (lf 128657222615126) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 1876181) (lf 130307833233612)) (node (lf 11879424137) (lf 1433647) (lf 14027423944) (lf 7248511036)) (node (lf 101715094462613) (lf 16443187381) (lf 66526426882073) (lf 3342709)) (node (lf 8117414157133615939732) (lf 32989308665898) (lf 133606435250403) (lf 1876003))) (node (node (node (lf 7305658333200028598407) (lf 16644874360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766217) (lf 5973286983) (lf 63779392733266)) (node (lf 5570453523) (lf 3288719401) (lf 133605361377491) (lf 3260709)) (node (lf 7969822190145161560200) (lf 100617327796375) (lf 1117012018962530504) (lf 15369175064)) (node (lf 35736342749209) (lf 35738222026797) (lf 57181517660198) (lf 119858445107246))) (node (node (lf 13624254603) (lf 58827831861259) (lf 7181279307) (lf 7852679221)) (node (lf 117108525703317) (lf 63225878454323) (lf 16443416787) (lf 3309875)) (node (lf 85232590957988797898440714) (lf 66524279119897) (lf 120960977551514) (lf 15369207836)) (node (lf 811043) (lf 103916399665309) (lf 7047274537) (lf 133053121708086))) (node (node (lf 918828892453707914) (lf 3288703019) (lf 7315628109) (lf 66528238960696)) (node (lf 84023517546404981246148614) (lf 6863008549520194945170) (lf 47834259308566) (lf 3195211)) (node (lf 103914654638235) (lf 136901614297241) (lf 121510733455517) (lf 15435874334)) (node (lf 1368103) (lf 869298094524989600) (lf 59380809154602) (lf 15369502784)))) (node (node (node (node (lf 2617434119) (lf 15369715802) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 6912811079) (lf 1925295)) (node (lf 792721504878035080) (lf 26391433527310) (lf 63228026200147) (lf 3227907)) (node (lf 119307280507017) (lf 9002857885867424759956) (lf 8120901705) (lf 85772107743256)) (node (lf 18144022454295) (lf 103916399648939) (lf 1876069) (lf 15436374118))) (node (node (node (lf 13490135177) (lf 133056611369066) (lf 13490135177) (lf 13490135177)) (lf 15637815465) (lf 14564270279) (lf 134706483716307)) (node (lf 14161191059) (lf 11215908654132681343016) (lf 1089990970954121427) (lf 3211559)) (node (lf 32437673631771) (lf 101167352037526) (lf 51133398278219) (lf 136349643374616)) (node (lf 4362346525) (lf 4094124085) (lf 128108608643271) (lf 128654538260526))) (node (node (lf 11476885643) (lf 102816082665643) (lf 58829979607051) (lf 136905641320661)) (node (lf 17044108140563) (lf 92484965266054652776169490) (lf 14564368533) (lf 3244349)) (node (lf 120407060603019) (lf 66524279021593) (lf 6241869909) (lf 136349911810076)) (node (lf 1859747) (lf 864795044787683500) (lf 8121032745) (lf 117660227125306))) (node (node (lf 3154239499) (lf 7315267629) (lf 14832771277) (lf 136904835801273)) (node (lf 118207768879239) (lf 1482805) (lf 118761685926086) (lf 3277139)) (node (lf 121506572230805) (lf 106115288604825) (lf 121510666272924) (lf 11677319203)) (node (lf 30239724199943) (lf 106115221553312) (lf 15772442827) (lf 136352327729216))))) (node (node (node (node (node (lf 1138823) (lf 15704342595) (lf 1138823) (lf 1138823)) (lf 88859811084653856798556166) (lf 630857) (lf 893035)) (node (lf 11745222795) (lf 12685025453) (lf 15906480269) (lf 136904768684216)) (node (lf 963853893275631750) (lf 7852236853) (lf 118211594469526) (lf 3162467)) (node (lf 121508719763613) (lf 9150418326558640242840) (lf 753696) (lf 12483584058))) (node (node (node (lf 13355786375) (lf 15435874405) (lf 13355786375) (lf 13355786375)) (lf 3825541159) (lf 98531217821732469624815622) (lf 7248609328)) (node (lf 936845490254872712) (lf 11745452199) (lf 102157552558725185994768402) (lf 3211543)) (node (lf 119309428007061) (lf 30239992635415) (lf 136903762043093) (lf 100065759117336)) (node (lf 17594266632206) (lf 103366643826858) (lf 1876195) (lf 16643981347))) (node (node (lf 5033287691) (lf 1400875) (lf 14027399305) (lf 134156727894194)) (node (lf 14161240211) (lf 12953460911) (lf 6241820755) (lf 3309867)) (node (lf 50029859659795) (lf 35737953558569) (lf 50583642390554) (lf 100066027552796)) (node (lf 12953329821) (lf 4362575917) (lf 15504007335) (lf 12214362166))) (node (node (lf 11610988683) (lf 102816082649227) (lf 129207314768011) (lf 1117027413064843444)) (node (lf 30238650327059) (lf 133602945179827) (lf 1761367) (lf 3227973)) (node (lf 981870491076804746) (lf 101717107974297) (lf 6241869901) (lf 12482723870)) (node (lf 1417385) (lf 35738222010401) (lf 1117020816129425608) (lf 128655343566906)))) (node (node (node (node (lf 1335435) (lf 14362124374) (lf 1335435) (lf 1335435)) (lf 100616656707719) (lf 1876169) (lf 892973)) (node (lf 11879440525) (lf 15906349229) (lf 606222) (lf 7785513052)) (node (lf 1253401) (lf 16443154611) (lf 8120901719) (lf 3342697)) (node (lf 121508719730829) (lf 33539064487963) (lf 106993846205060452603936802) (lf 14362632278))) (node (node (node (lf 11208417415) (lf 16241279077) (lf 11208417415) (lf 11208417415)) (lf 7046897705) (lf 126458200129735) (lf 64329148555315)) (node (lf 5570224147) (lf 35737416622125) (lf 133605092925651) (lf 3178789)) (node (lf 7969822190145161576596) (lf 30239925518358) (lf 136903762043033) (lf 117657945423896)) (node (lf 18144022470681) (lf 102816283967642) (lf 1892455) (lf 105564793733166))) (node (node (lf 9597722763) (lf 32438747488267) (lf 8560262142083443769480) (lf 8121131123)) (node (lf 117108257235091) (lf 1466419) (lf 7852499029) (lf 3244337)) (node (lf 50031738707987) (lf 66524279136281) (lf 120960977617098) (lf 117658213859356)) (node (lf 319523) (lf 106115557187765) (lf 1908841) (lf 15369420854))) (node (node (lf 11611119757) (lf 8633859947400709554314) (lf 128657491845258) (lf 66528305946681)) (node (lf 47830836371463) (lf 133603213631667) (lf 48384350765126) (lf 3162439)) (node (lf 1286173) (lf 136902151184567) (lf 761933) (lf 14630469662)) (node (lf 1876141) (lf 35738154893344) (lf 58830516477995) (lf 117660629778496)))) (node (node (node (node (lf 1543626759) (lf 133055269191766) (lf 1543626759) (lf 1543626759)) (lf 127005875364007) (lf 125358554317000) (lf 130307833233580)) (node (lf 14027202701) (lf 26941189349415) (lf 1728595) (lf 3162371)) (node (lf 119307280507029) (lf 12685058197) (lf 8120901717) (lf 3252619)) (node (lf 8117414157133615939724) (lf 32989308665882) (lf 1053968771944571042) (lf 1335397))) (node (node (node (lf 10268778631) (lf 128658296356966) (lf 10268778631) (lf 10268778631)) (lf 15637749927) (lf 7047028807) (lf 63779392733234)) (node (lf 10134659219) (lf 4362477615) (lf 120410953375891) (lf 3309861)) (node (lf 1269787) (lf 828762948696850582) (lf 977398781112287384) (lf 126454038577176)) (node (lf 2214846489) (lf 35738222026781) (lf 57181517430822) (lf 11677769774))) (node (node (lf 10403045515) (lf 90067113590792198824411146) (lf 7181393995) (lf 8121131093)) (node (lf 954862087250813074) (lf 32439284424723) (lf 14295916693) (lf 3326259)) (node (lf 102814874558611) (lf 35737953443865) (lf 990912328639266970) (lf 126454307012636)) (node (lf 1368227) (lf 103916399599773) (lf 66527500755017) (lf 136351656640566))) (node (node (lf 1171471) (lf 4094009387) (lf 14027432139) (lf 66528238829624)) (node (lf 100615582834835) (lf 8929043885775664726162) (lf 119311441748119) (lf 3244363)) (node (lf 121506840682651) (lf 106115288703129) (lf 121510733389981) (lf 15704342558)) (node (lf 30239724216359) (lf 106115490054320) (lf 58830449360938) (lf 126456722931776)))) (node (node (node (node (lf 4764917767) (lf 126458467762266) (lf 4764917767) (lf 4764917767)) (lf 8486322021408760414342) (lf 6912925767) (lf 1892527)) (node (lf 936836692953890952) (lf 26391433494542) (lf 63228026216531) (lf 3260675)) (node (lf 119309428007063) (lf 1499191) (lf 5973286937) (lf 10200793112)) (node (lf 18144022454287) (lf 103916399648923) (lf 827491) (lf 15704342563))) (node (node (node (lf 900812294652502150) (lf 136355146301546) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 15638012103) (lf 134706483716275)) (node (lf 10403111059) (lf 106114751783085) (lf 981902380739747986) (lf 3309863)) (node (lf 50029859676187) (lf 100617260679318) (lf 51133398212635) (lf 10469228572)) (node (lf 4362346521) (lf 33539064438813) (lf 15638257863) (lf 133052584837166))) (node (node (lf 13624369291) (lf 96218878664843) (lf 99740291233316286277107722) (lf 136905641320629)) (node (lf 17044108140551) (lf 92487031301390908245950482) (lf 16443482325) (lf 3326269)) (node (lf 120409073885339) (lf 94298575369917379513745432) (lf 6241869901) (lf 286750)) (node (lf 10773348927599370633250) (lf 851282596235411612) (lf 108807751456828358694338600) (lf 119859250413626))) (node (node (lf 25840603750407) (lf 7315365933) (lf 15906513101) (lf 136905574121688)) (node (lf 118209782161559) (lf 3825639475) (lf 972895731106496662) (lf 3293523)) (node (lf 103914386186381) (lf 136902151184553) (lf 121510263619740) (lf 11678277678)) (node (lf 56628540203047) (lf 581699) (lf 15772442795) (lf 14362001475))))) (node (node (node (node (node (lf 1204359) (lf 16241279043) (lf 1204359) (lf 1204359)) (lf 88859811120682653817520134) (lf 11953940565911115726914) (lf 7315742765)) (node (lf 11745222791) (lf 11879686285) (lf 8707854109071898132620) (lf 7852630109)) (node (lf 963870386017198226) (lf 12416622771) (lf 1777753) (lf 3309923)) (node (lf 103914386137229) (lf 9150449853405299277976) (lf 720928) (lf 12885426211))) (node (node (node (lf 10134610055) (lf 15436914790) (lf 10134610055) (lf 10134610055)) (lf 7046766631) (lf 127008023060679) (lf 884784)) (node (lf 1204243) (lf 11745452175) (lf 102158438002440724053245970) (lf 3244315)) (node (lf 119309428007049) (lf 30790016974886) (lf 119311441764505) (lf 102264782405656)) (node (lf 17594266599438) (lf 103366643826842) (lf 1908965) (lf 16644333688))) (node (node (lf 2885902347) (lf 32438747504683) (lf 15638143177) (lf 134156727763122)) (node (lf 14161436819) (lf 12953460909) (lf 7852433491) (lf 3326251)) (node (lf 32437673615371) (lf 35737953558553) (lf 50033282596890) (lf 102265050841116)) (node (lf 12953329817) (lf 4362575901) (lf 127008828350631) (lf 117659958689846))) (node (node (lf 13758472331) (lf 129205167055019) (lf 128657491853515) (lf 2039929)) (node (lf 47830836371475) (lf 102816485367955) (lf 48934106587207) (lf 3260741)) (node (lf 981886983818403986) (lf 136901614297269) (lf 6241869853) (lf 12885426206)) (node (lf 1482921) (lf 35738221944865) (lf 1049465172316979368) (lf 133053390143546)))) (node (node (node (node (lf 1335443) (lf 15369683030) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 1745101) (lf 7315497005)) (node (lf 11879440521) (lf 15906218125) (lf 573454) (lf 7785513020)) (node (lf 48932092846103) (lf 12685090997) (lf 5973401625) (lf 3285391)) (node (lf 6936696433977169445004) (lf 33539064422427) (lf 106994141352965631956762658) (lf 14630469667))) (node (node (node (lf 13355901063) (lf 16242221170) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 126457260597382) (lf 64329148424243)) (node (lf 3422773267) (lf 3288719405) (lf 118211795902611) (lf 3195173)) (node (lf 7969822186296669536392) (lf 101717107957927) (lf 136903762026649) (lf 119856968712216)) (node (lf 35736342749213) (lf 1548349) (lf 57731273482279) (lf 11677491246))) (node (node (lf 10403029131) (lf 58827831894059) (lf 1663051) (lf 66528306159669)) (node (lf 99516339626131) (lf 32439284441139) (lf 14564368595) (lf 3162419)) (node (lf 85231410240267290920763402) (lf 35737953542169) (lf 990912328639266970) (lf 119857237147676)) (node (lf 352291) (lf 106115557187757) (lf 8121032807) (lf 126456051843126))) (node (node (lf 13758603405) (lf 8633913990596238000266) (lf 1679437) (lf 66527500640313)) (node (lf 47832447049751) (lf 133602945163411) (lf 48384350765078) (lf 3211591)) (node (lf 33537319477275) (lf 101717107875993) (lf 6241755165) (lf 827422)) (node (lf 1876149) (lf 35738154827808) (lf 59380809351242) (lf 119859653066816)))) (node (node (node (node (lf 2617368583) (lf 136353804124246) (lf 2617368583) (lf 2617368583)) (lf 127005875298439) (lf 1630279) (lf 130307430383788)) (node (lf 14027202697) (lf 25841409253391) (lf 50033618231379) (lf 3187075)) (node (lf 119307817394327) (lf 16443220149) (lf 5973385241) (lf 3187075)) (node (lf 8117414155484147122316) (lf 32989308600346) (lf 1089997568963535010) (lf 1876131))) (node (node (node (lf 92919001325703) (lf 133056342933606) (lf 92919001325703) (lf 92919001325703)) (lf 12416589993) (lf 7047159881) (lf 63779392602162)) (node (lf 10403094675) (lf 4362477613) (lf 133605092909203) (lf 3326245)) (node (lf 17044376608787) (lf 101167352135846) (lf 1117012018828214424) (lf 128653061865496)) (node (lf 4362346527) (lf 4362575931) (lf 56631426072614) (lf 15369355310))) (node (node (lf 11476787339) (lf 90068884478223274941366282) (lf 6107521035) (lf 8121131061)) (node (lf 954862087519248530) (lf 63225878470707) (lf 14832836821) (lf 3211577)) (node (lf 120407060603027) (lf 66524816023593) (lf 120410617757850) (lf 128653330300956)) (node (lf 1400995) (lf 106115557138589) (lf 66527500754985) (lf 105565599039546))) (node (node (lf 25840603750411) (lf 7315234859) (lf 14832738507) (lf 66527433523256)) (node (lf 118207768879251) (lf 8929061900174174208146) (lf 119311441649815) (lf 3342667)) (node (lf 86322065875085) (lf 136902151184565) (lf 121510666338508) (lf 16241279006)) (node (lf 56628003282983) (lf 106115490054304) (lf 15906726115) (lf 128655746220096)))) (node (node (node (node (lf 9597689991) (lf 128657491050586) (lf 9597689991) (lf 9597689991)) (lf 8486322024707295297670) (lf 5839052807) (lf 15705358510)) (node (lf 936845489046913160) (lf 25841342136334) (lf 50033618214931) (lf 3293443)) (node (lf 119307817394325) (lf 31339772796967) (lf 8120901657) (lf 10200834072)) (node (lf 18144022421519) (lf 103916399583387) (lf 860261) (lf 15704809578))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 13490512009) (lf 134706483585203)) (node (lf 12013723795) (lf 11879702701) (lf 1089988771796639890) (lf 3326247)) (node (lf 32437539397651) (lf 1515577) (lf 50033349713947) (lf 10469269532)) (node (lf 10625612834976808796184) (lf 4094124077) (lf 15638257831) (lf 136351119769646))) (node (node (lf 13624500363) (lf 102815948431499) (lf 129207314784459) (lf 1117027414004498644)) (node (lf 30238650343447) (lf 92487031319405306755432466) (lf 14832803989) (lf 3350935)) (node (lf 120409073868947) (lf 94300641405253634983526424) (lf 761947) (lf 1335326)) (node (lf 1384611) (lf 864795044384964764) (lf 136904835915977) (lf 12483076154))) (node (node (lf 2080497671) (lf 11879686315) (lf 14027432077) (lf 136905574121656)) (node (lf 118209782145171) (lf 4094074931) (lf 118761685926038) (lf 3342675)) (node (lf 121508719730843) (lf 136902151184537) (lf 6241853473) (lf 12214255651)) (node (lf 56628003266567) (lf 614467) (lf 15772246187) (lf 14630469699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21061fe84030b61 0x210e0e681d30b65 0x1cd2422c4410829 0x21262e788478a3e) (w 0x6dc425c14b0345 0x213641187790fd2 0xe9a423c8471071 0x110429b484f826a)) (q (w 0x214e295841490a3 0x19c242ac1b70b0d 0x52c3f148578b9e 0xcfc19c4859903a) (w 0x217623a884490b7 0x217e07a82ef0671 0xce2430c1fd0531 0xad41f8486385da))) (q (q (w 0x219e06c833890cb 0x692434c0fb0a05 0x93c14d486b8296 0x21be286858690db) (w 0xfc42c3866f0c51 0x764178801090e3 0x1ab438b86ce90e7 0xc9a367c1dd05ba)) (q (w 0xedc1f548758692 0x21e6189866490ef 0x21ee32b83bb0d1d 0x21f615985db0c49) (w 0x21fe21c84410a05 0x220601884270435 0x140a441c5cf0ced 0xebc42748858b92)))) (q (q (q (w 0x221e06f81a6909f 0xc1c1794889836a 0x22361db83ec9117 0x14b4342488f836e) (w 0x224e3c680109123 0x4244ac3910659 0x1e2400847918f22 0x1e163c280108f13)) (q (w 0xfdc1fd828507b9 0x101c35186ea912f 0x149c42948998d6e 0x226e25984fa90a7) (w 0x59e0b4800b02cd 0x5a620a87970021 0x423cbc2cd0729 0xaf41fc47818f02))) (q (q (w 0x1f1c1a48816913b 0x14343ea489f8fda 0x14b434048a18f8e 0x229611a81f09147) (w 0x77436b87190d5d 0x203c3c681f0914f 0x22a637084068f1b 0x1a8e0ee86a30d6d)) (q (w 0xf3c1fa827f0749 0x16ac32e88a48d6f 0x22960ea86810d0a 0x1694455c5ab0c89) (w 0xe9c02d83a4915b 0x7540ec833c915f 0xc5c11d81f09163 0x22ce14286810d0a))))) (q (q (q (q (w 0xc5426f818b01ad 0x18245ac0b5062b 0x127440e48b782ce 0xf1c1f748b9906e) (w 0x22f62e785b49177 0x22fe41888a706bd 0x42460c77d0021 0x162c3ba48b19162)) (q (w 0x35a462c7771187 0x15d40c848c78616 0x16942d586429193 0x149c25784fe9197) (w 0x86e0ea821a919b 0x1f8c3b9813b0ea9 0xf3417083a4919f 0x169c2d5867e91a3))) (q (q (w 0x3d4175833891a7 0x1ec428687be91ab 0x16a423e861691af 0x236612783968c2f) (w 0x7ac1c248db8782 0x15c04d48dd83ca 0x8c410c48df80a2 0x1f240fe881c8433)) (q (w 0x238e11f844c91c3 0x2396183830f074d 0x1ab4473c7170d29 0x944474c1dd0006) (w 0x19343bc48eb8492 0x23be127829e91db 0x1fda478c4db01ad 0xa479c83d0692)))) (q (q (q (w 0x18da34ac6970d2a 0x13442be46978c9a 0xd1c1a4873a91eb 0x13f620b84fc91ef) (w 0xa7a47cc34d0e39 0x7f42db48fb83fa 0x76c2d2859691fb 0x23fe2b8868c8b2f)) (q (w 0x1d9a480c2390261 0x173422649038692 0x241e0af8550920b 0x17ca484c2d70729) (w 0xb2404d490b849e 0x243e0fe8326921b 0x1b8437cc7170df1 0x1bc638b86f09223))) (q (q (w 0x1a4a489c2ab0c4d 0xd343fd49158c0a 0x24662598556922f 0x141248dc6050c4d) (w 0x105248ec02d0062 0xc4c331491f89ae 0x1fda490c67d0d0a 0xe0a491c7f50b16)) (q (w 0x8fc2f34925860e 0x1a12493c67d0d02 0x8c410d49298476 0xcf4496c3391257) (w 0x1c863908010925f 0xfe2498c2ab07f5 0x1b82499c3fb061e 0x1b86203800311ce)))))) (q (q (q (q (q (w 0xbcc473c30907ed 0x186c2ca49359116 0xb5447449378c3a 0xc5c3324939859e) (w 0x1a41ec818e9277 0x77e0ef8010927b 0xfe41fb82370709 0x19f42d58920927f)) (q (w 0x250e22184149283 0xeb24a2c2ed0679 0xf3c1d4494785da 0x226644c81dc9293) (w 0x252e1fd828507ed 0x15ea2cac5a50b29 0x13fa2bcc579081e 0x214c434457b8966))) (q (q (w 0x253e26e8642929b 0x1a024a8c4b10aa2 0x13fa11fc67d047e 0x27a4a9c5050876) (w 0x68a4aac47b0906 0x11dc2a84957826a 0xbb432449598aae 0x2576171833892b7)) (q (w 0x15024afc64d0ce9 0x12742a149618abe 0x114422b86e092c7 0x153402e846a92cb) (w 0x13dc27149678aa2 0x18142f744e389f2 0x9421f803c89f3 0x25ae0e183f692d3)))) (q (q (q (w 0x1b824b6c14b0a89 0x80a24bc49f092e 0x25be2db85b10ba6 0xe924b8c4550be9) (w 0x68a4b9c30d062e 0x147c33b49758276 0x12ac23449778b9e 0x7c01e4979882a)) (q (w 0x69200fc0a50142 0xbb4322497b8106 0x25fe18183ec92fb 0x188a4c0c68f0786) (w 0xc3433249838ba2 0x1a324c2c6430c92 0x3bc27849878abe 0x262e07184f09313))) (q (q (w 0x1824c6c0ef0345 0x9a44a3498f80c6 0x264e28f85829323 0x160a4cac2c907f5) (w 0x15642c149978abe 0x266e117821a9333 0x13c24cec1b50e45 0x15c42c1499f883a)) (q (w 0x140621785009343 0x268e106836f0675 0x101a4d2c3d112d5 0xd409446eb8dd6) (w 0x26a62e785b0934f 0x16124d5c075034d 0x173c31149ad8abe 0x26c61348872935f))))) (q (q (q (q (w 0xe524d9c42f09f5 0x71c1fd49b58782 0x13ec01784fe936f 0x26ee0de85829373) (w 0x26ca4dec1b707d9 0x141c2c049b39372 0x2706016821a937f 0x27024e1c3370672)) (q (w 0x270619b833903ce 0x13b24e2c3b70725 0x12544b049c7883a 0x272e1b483369393) (w 0x19124e6c0c10671 0x101a4e7c65d05ca 0x157c2c046e58dca 0x274e231860093a3))) (q (q (w 0x157c4eac9bf1365 0x26764ce876093af 0x27663be801101ee 0x117c2a6855913a9) (w 0x1edc20a89d70f66 0x25ac45983fa93ab 0x1c8c3a187ad06fe 0x6ac0da81b1036e)) (q (w 0x157c2c085850a0e 0x13ca3bec7b70efa 0x80424b896501d2 0x1c0c38385910b6e) (w 0x142422b84070dd2 0x10742c0848b0a16 0x17ac3da877b0f5e 0x1ee43db841508de)))) (q (q (q (w 0x22ce2af87b10f52 0x1d824ebc0350139 0x15d43a185850362 0x1ecc22f854d0ab2) (w 0x18ac3db84151166 0x5c2db48b393aa 0x1c1c35e859112de 0x142420386e90e06)) (q (w 0x1ebc2c0848f0a16 0x25be20e87b50ef6 0x25ba4edc2350bcd 0x1ee423785eb0c56) (w 0x27762af87b1063a 0x117c2a6855912dd 0x17ac31589dd0f66 0x1ec43db841508de))) (q (q (w 0x22cc18e87b913aa 0x25be32586909167 0x1532374c6e9080d 0x162432149d588be) (w 0x247648e833a93bb 0x101a4efc41d0b61 0x14944d949119222 0x278e28389d093c3)) (q (w 0x279632d87b7124e 0x22ca4f3c52f0d01 0x135c2a649e593ca 0x27ae2fd892713d3) (w 0x1d824f6c1610aad 0x107424549ef81c2 0x27944f587b293e3 0x22cc32d86430f6e))))))) (q (q (q (q (q (q (w 0x27ae077832893cb 0x27944d988d713a1 0x1ee24f9c8b309b2 0x27c43d849f59352) (w 0x1ecc2a6844f1366 0x137426c87b913e6 0x182c31149f39166 0x15344e887b293ef)) (q (w 0x135c28386430bf6 0x277a459c9f31166 0x1ee44d987b10b9e 0x190c2c489e50f7e) (w 0x26ca459c8b313e6 0x1a1c42b49df89b2 0xe9a4d7c581135e 0x186445949e587a2))) (q (q (w 0x140c20b848e9167 0xfc24fcc0d913e7 0x17423449fb868e 0x27fe1b6868093fb) (w 0x1652463c0b9118d 0x76417b459583b6 0x87e0ea821e85ef 0x198a32fc5ab0cbd)) (q (w 0x76c2cc46638b56 0xbd60ec82f48b33 0x9ba135c1d704d5 0x75c136426f83ae) (w 0x8760ea821c84db 0x198217cc1d905f1 0x76417946618b56 0x21e62d5887885e7)))) (q (q (q (w 0x1792332c5ab0cc9 0x169c2f345e58b4e 0x17a62d385e88bcf 0x1852309c5a90c25) (w 0x76444545a98b52 0x8660ea82188c2b 0x24ea445c1db126d 0x73c12b493789ba)) (q (w 0x22060ea888084af 0x1172212c3fd0849 0x73c12c445d87fe 0x17762cf85dc84b3) (w 0xb7a32cc5a30cb1 0x74416e42df83a2 0xb6e0e882da85bb 0x12a2101c1cd0405))) (q (q (w 0x100425244a98802 0x129e20084a6894b 0x81a12ac1cf04a9 0x7341024207839a) (w 0x163e0e9858e840b 0x16422c6c1d30b19 0x3dc466459183a6 0x24ee07c89a2919b)) (q (w 0x1b3a49ac1d91269 0x1e9445f46cf83a2 0x23ae0e788ea917f 0x125a4b2c3ff12c9) (w 0x143c4c544978802 0x1a7e34f80029317 0xa350c6a10005 0x1a6c00146998d32))))) (q (q (q (q (w 0xe34e80028d37 0x77234ec6ad03b9 0x1ac40ee46ad8d5e 0x1ac635981dc8d5f) (w 0x101a0eec6b503b9 0x1b9c20346b38dc6 0x1ad638b8704880f 0x1ae2371c7170dd9)) (q (w 0x1c5c36046b98e2e 0x1b9e38c86f28d83 0x1ab234cc7190d31 0x1c6435946ad8e32) (w 0x1a6e38a869a8d67 0x1b92357c7150d5d 0x1c3c00146e58e2a 0x1ac638786b08007))) (q (q (w 0x1aaa203c70f080d 0x1c0c37e46ab8e06 0x1a7e381869e8ddb 0x1afa374c7030dd1) (w 0x1b7c36346bf8dbe 0x1b5636f86d48d8f 0x1a8236ec6df0db9 0x75400846a18dbe)) (q (w 0x78e0f1801083ab 0x420edc1db0021 0x75c00841cb8396 0x7660ec801083af) (w 0x420f0c1e10021 0x1d7c00846df8f2a 0x1bf63cd80108de7 0x42381c7a30021)))) (q (q (q (w 0x1e9c00847058e82 0x463cf80108e1f 0x7c2004c00903e1 0x3c0f8400d801a) (w 0x7c6201858e801f 0x16422c6c4030b19 0x16740f8458f8806 0x16362ce858c83e3)) (q (w 0x16622c7c59d0b1d 0x169444545918b4a 0x1c562d589368b33 0x124238bc6870c45) (w 0x1c662a384f30342 0x31c0ec842b0979 0x1d7e22a89f08e83 0x19ca3cac3310c29))) (q (q (w 0x1e6e312868f07c6 0x7623cfc0230435 0xfb23d1c00d0012 0x175c44c47a7876a) (w 0x16c136488b8baa 0x1c060892e926f 0xe9c140826c9347 0x314501c3ad1403)) (q (w 0x213c2a14a058016 0x1a7c369484f8d22 0x253e268894e8da7 0x281e32284d30c91) (w 0x1a8a504c4f90f75 0x10643704a0b878a 0xf641fc4a0d883e 0x277624a89dc941f)))))) (q (q (q (q (q (w 0x12f2508c0c10979 0x1a8437f4a13818e 0x285e24a8646942b 0x1eaa42dc2cd10b5) (w 0x12542a847ab82ba 0x251a50cc4ef026a 0x1412500c2ed1402 0x10ac2824a1b896e)) (q (w 0xaac1d783f8943b 0x128e2518964943f 0x1502510c33f07ed 0x18bc3484a2388aa) (w 0x289e07184ee944b 0x17642ed82791131 0x188c313868f10f6 0x219e16688669453))) (q (q (w 0x2592515c34d0ce9 0x1c2a516c41f0832 0x39c4b2470b8dd2 0x26e405e88c0945f) (w 0x1744604a3189fe 0x26e42a68551017a 0x28d62558a3389fe 0x226251bc6050d1d)) (q (w 0x18a251cc60d0c16 0xcfc33583fb0556 0x188a335c6710cee 0x113c2a64a3b8c0a) (w 0x28f6279848b092a 0x150a51fc49509fd 0x268a520c13d0ace 0xaac1fc49a3818e)))) (q (q (q (w 0x291620b85049487 0x129a523c02b0a09 0x6421249119222 0x16140ce8760884b) (w 0x292622a8545091a 0x123424586ef0849 0x1a32377c51b0d66 0x8a43394a4b8c9a)) (q (w 0x1632526c5db0c52 0xc0431a86730b9e 0x1c1c52681dd05fe 0x1a44306860b0dd2) (w 0x160428d85150d1a 0x18143464a4f8c9a 0x157c3268a4f14a3 0x1efc3bd87af0f6a))) (q (q (w 0x13ec06084c094a7 0x12542a14a558a06 0x29662c6863494af 0x173c52dc6190f71) (w 0x297652487bb0c46 0x77432b83430ce5 0x16cc31482230406 0x1ee44fa85cf0842)) (q (w 0x163c30c877b0f6a 0x1acc37486bb0e0e 0x1eec52e860d0c16 0x146c3d787b51492) (w 0x80e3df8a530a2a 0x7c425386ed0e0d 0x1234212848a93eb 0x21a62158868884b))))) (q (q (q (q (w 0x140a101c2030b01 0x157c1014a4981fa 0x27be4f787228407 0x1a82529c4710915) (w 0x123c2458045002a 0x13c405684a894bb 0x297437f4a5f89da 0x13b427880ad0952)) (q (w 0x101a531c41914c3 0x125437d88b30862 0x1ebc3da84ed14be 0x9e43474a5f8f7a) (w 0x7743068a658c4e 0x1c1c2c6863505fa 0x293433885d90dd2 0x19c2533c64d12be))) (q (q (w 0xf2a534c6230d0e 0x28a41f4830104f2 0x28a6326895f0d1e 0x774535c87b04a9) (w 0x28242f8845904e6 0x18143138a2903e2 0x1ebc3da8a5b0f76 0x1b6c2e787070ef6)) (q (w 0x176437286e90d86 0x15b42b48a690bb6 0x161c3d787b50ae2 0x1292534c7bf11ae) (w 0x29b631a86330166 0x119422f88531461 0x28c63db854d0aa2 0x154c25a815b1181)))) (q (q (q (w 0xf5c0064a6f8a9a 0x29ce07d850494e3 0x123c245804508b9 0x29de23c809c94eb) (w 0x6d420b8a730e45 0x1d8446085870916 0x1544227805d02ae 0x1d0c2ac84b30a9a)) (q (w 0x28a43134a798ae2 0x299c37286050db6 0x19c42c388570bb2 0x15a453c87bd0c9a) (w 0x1ebc3da85710ada 0x80c3d987bf0ef6 0x3ec4ce4a2994d2 0x40450e499d93b2))) (q (q (w 0x113c4348a6e93b3 0x1ebc3da87b90dde 0x147c391851509ca 0x2302377c5590a0e) (w 0x1edc518894d096a 0x29ba50ec46508be 0x105c2818a1d01f6 0x1bbc2c587bb14ea)) (q (w 0x1ebc3da86e50dea 0x147c391851b0a2a 0x15b43d985590a0e 0x1be453685710e86) (w 0x1ed42b6864d1152 0x145428d84e50f5e 0x28c620b85028ddf 0x299e23984710bdd)))))))) (q (q (q (q (q (q (q (w 0x28a410186ef14d1 0x12cc51946ef8f7e 0x28cc37787bc9467 0x15645348a290a0e) (w 0x1c32377c2030f66 0x1bbc2c0470d8d46 0x24640ad857c9453 0x22cc23284090816)) (q (w 0x17ac5274a698966 0x1efc3bd87af0f6a 0x2942527c7bd0dde 0x293c3dd8a6f8c9a) (w 0x293e37787bf0f7a 0x1d0c53dc15b1231 0x1d8424581b1089e 0x13fc27d899d082e))) (q (q (w 0x1bbc2c28a4f0966 0x80c3d988d70a0e 0x102c33242039452 0x199443c89c08ddf) (w 0x270618b866491af 0xbd2514c42b0a05 0x293e1d683a90612 0x9a453ec1590751)) (q (w 0x191c09a879694ff 0xd5c43b4a818aa2 0xedc1f748778572 0x19b633686909507) (w 0xfaa502c0c71409 0x195451c83570572 0x2a1634986910cae 0xfdc09888b50265)))) (q (q (q (w 0xf3c13083a8916b 0x2a2606c8a3e950f 0x1544545c4950c6d 0x2a3e1668a8a951b) (w 0x154a548c44f0aa5 0xbb419b4a9388d6 0x15d42b98414952b 0x1abc3618256952f)) (q (w 0x29d437888a89533 0x142c20e84711537 0x177254ec4c913e2 0x15a42b6870b8e16) (w 0x16142c3822b086e 0xfd254fc6230c4e 0x15c42c24aa186da 0xcec18382f69547))) (q (q (w 0x141c3404aa5867a 0xfb42c1833f154f 0x2aae19f83f09553 0x2ab625080e709e5) (w 0x149629485250829 0x67c2c38a9d0b09 0x17ac20e8a3d091e 0x18dc16c8694947b)) (q (w 0x145c34387a91152 0x23042c385850202 0x1c8c24a84b5133a 0x1e450e84fb0a06) (w 0x1a1e20b84210836 0x1c8c460c1b50b0d 0x160250ec52d0a0e 0x1052557c5690a12))))) (q (q (q (q (w 0x28f2558c5310a5e 0x28f63d987af0f6a 0x119424686870915 0x1dec3d787b5089e) (w 0x1d0c1cb87aa8d0f 0x1eae09a85710d16 0x1eb4559c37f07f5 0x6ac0da81b70e46)) (q (w 0x180412287ab0b0a 0x180c15586870aa6 0x1734311862913ee 0x28d43de87b71242) (w 0x28f43d88a1d0406 0x165c3d987610406 0x1612343c6190f72 0x141c2c147ab8ada))) (q (q (w 0x28d626e8920943b 0x211626b847b1089 0x22d251ec6630d01 0x1eb454b803b06fe) (w 0x6d40db87430e46 0x141c2c281ab0362 0x156410187b70b02 0x1a1e3d987610d0e)) (q (w 0xfda3a1c37f0d09 0x8ac38547b7838a 0x2ad60ab8550916b 0x1eb41bf89310c4d) (w 0x6ac0da81b70e46 0x16b43028a9f0406 0x80c33387af0f6a 0xb4c31a4a9f8f76)))) (q (q (q (w 0x1b1c35182550ca6 0x1a3255bc77b0f6a 0x2adc37585690ca2 0x188c31382730ba6) (w 0x116422989830be2 0x1ebc3da8a090c0a 0x2a7c3dc87bb0b16 0x1a1e34387610f7a)) (q (w 0x141c504c5590b01 0xea406182f4953f 0x18642cb4ab7874a 0x1fc35086f68b2f) (w 0x2ab42478a7500f2 0x1df43b04ab9883a 0x1a1e10186870ec3 0x198a3bec2eb0679))) (q (q (w 0x37c4ab4abb862e 0x17841b88684957b 0x2b0601c8130957f 0x2b0e2f381e70cc5) (w 0x1734562ca3b0f75 0x19f43258a50958f 0x126c2514ac98406 0x128e24e89c68937)) (q (w 0x2b2e459843d09f5 0x2b3617682610749 0x1922565c4b31595 0x37c0d14acf8972) (w 0x2b4e23d841495a3 0x160256ac2ed074d 0x278c3d9850714f2 0x15a45304a798d0e)))))) (q (q (q (q (q (w 0x27ba530c41d0b02 0x13c424a88b30a62 0x191a459c50709da 0x22ca4f7c65d05d2) (w 0x80c30c87b9083a 0x22ce53c87b10d0e 0x189c2b68a631169 0x28ec5308581155e)) (q (w 0x22cc3dd88b58c0a 0x1ed44f18a790f62 0x18ac333877b0f5e 0x22ce28382030d0e) (w 0x80a531c4330915 0x19f410147618ec2 0x174c51c4a799166 0x163c3d685b10786))) (q (q (w 0x1ba4391870706fe 0x182c557850b0a1e 0x1ebc3da86850b02 0x22cc101862b0ef6) (w 0x1ee420e85eb0d22 0x192c34686870c32 0x18143dd4a7994f2 0x2b1e5658ac695af)) (q (w 0x28cc534899d0b09 0x1d843d984b309fe 0x1a3456b86871166 0x80c563867d0c96) (w 0x1a1c3b087b31166 0x296e20e8a5a933b 0x142c37286f514ea 0x17ac2c089f7155e)))) (q (q (q (w 0x1ec43b087af0f6a 0x173456285cd133a 0x26743d88a7914d3 0x29a44598ac8933b) (w 0x29824cec99d0f76 0x1eec30c87b9153a 0x1dec3d787b51476 0x156451987b10c56)) (q (w 0x1a1c3b087b3133a 0x1b923dcc5cd1166 0x29d452f86f50a16 0x1ebc3da85eb14b6) (w 0xf0c35146e58c56 0xdfc34787ad04f2 0x1c8c33e86850c96 0x189c28786eb0456))) (q (q (w 0x28ec30288b5086e 0x1ebc3da86e50f76 0x15a431586670ef6 0x156451987b10ada) (w 0x1d843d98203133a 0x80e3dc88b30d0e 0x1912343c06d0135 0x1802372c6431426)) (q (w 0xf3c1fa46f58b12 0x1dee17689c28ec3 0x1a0a3d7c50f144d 0xe9a3dac64b067e) (w 0x2a5c2a947b9862e 0x194c16886348f77 0x33606680c89167 0x1a8a45ac64d0d21))))) (q (q (q (q (w 0x16ca4cec2b70572 0x69a0fcc5d703f2 0xdb41fb45d781de 0x1ba438886589427) (w 0x28ce23b891e944f 0x296e18284cb144d 0x13fa52fc1611321 0x190a530c4b701fe)) (q (w 0x296c3464a698cb6 0x57c2ab4a5b8d26 0x103c2994a798972 0x111c2994a9d8812) (w 0x2b1e18482f2958b 0x17d2564c2f10759 0x12e455a4acb84a6 0x2b5e26784c0956b))) (q (q (w 0x2b662f083810d09 0x18a256dc49d09dd 0x12dc27d4add8b9e 0x2b8643983a695bf) (w 0xcda571c3d7031d 0xdf43424ae5859a 0x2aee26e8aba95cf 0x1ab4365c6cb0575)) (q (w 0x2bae26c866295d3 0xb1c1fc4aed8cfe 0x195c32a8a3895df 0xb406081d495e3) (w 0x1a74360825895e7 0x2bde0db876295eb 0x1f5257cc6470fa5 0x141c2c34afb86b2)))) (q (q (q (w 0x2bfe02d81d695fb 0x1f52580c3c10d25 0x176c51c4b038a3e 0x193457c4b058bb2) (w 0x51c3504af98c96 0xf0c1f64b078286 0xc0c3484b0986a2 0x2c361e183ed1617)) (q (w 0x2c3e15682b10d39 0xec4588c34f07d9 0xab415881dc9627 0xea418483ac962b) (w 0x3c0068780962f 0x190a58cc0090f9a 0x164c58dc4d9099e 0x28462678a10963b))) (q (q (w 0x2c6258fc2e90749 0x6d43b14b198f9a 0x2c8e1ba83f69643 0xfda592c2f1074d) (w 0xf5c58c4b2787ae 0x2dc0cc4b2987b2 0x21cc56740b7832a 0x19743224b2b8f02)) (q (w 0x19a43464b2d85d2 0x27764ee84f8965f 0x2cc61d480c30749 0x2cce1ba837b1631) (w 0xa7259ac13d0349 0x28d433e4b3783e6 0x2ce616b8634946b 0x24864908ac3124d))))))) (q (q (q (q (q (q (w 0x2b0e27d8af30a05 0x76259dcad70a05 0x13445694b3d817e 0xbca569c5570aa6) (w 0x2cfe3248643061a 0x10ba5a0c6090d1d 0x141427f8b438876 0x19225a3c4b5168b)) (q (w 0xc343244b498966 0x23a25a5c4b30c86 0xbcc3244b4d84ea 0x293a5a7c4b31696) (w 0xf3417a4b5184ca 0x10525a9c3a9075a 0xbdc19c4b55884e 0x2a9410d81e70462))) (q (q (w 0x2d6616b863696af 0x1a725adc8d31065 0xb5c1934b5d8d82 0x100c2ce88e896bf) (w 0x111c21e850296c3 0x13fc0158b4296c7 0x12043004b438a0a 0x19ca5b2c45f0aa6)) (q (w 0x13442a94b678c9a 0x2b925b4c9ed097e 0x2b9614c839303e6 0xa625b5c4d1097d) (w 0xeec1c94b6d83e6 0x162c31a4b6f859e 0x2dce15a829a96e3 0x1bc372852d0391)))) (q (q (q (w 0x255404f80a30aa6 0x161a5bac0751636 0x1ca43a48b778372 0x26625b9c50716e6) (w 0x1bc0c784870356 0x141c29680d516e6 0x2de620e848e96e7 0x2945bdc1ab0b05)) (q (w 0x1b942a985590906 0x141c32280c716e6 0x90411d8b7503ce 0x2c6c22384150bce) (w 0x17e410185a70c86 0xe841cd83f50bfe 0x8ec33d824504ce 0x111c2f381e705e6))) (q (q (w 0x17e63228643018e 0xf7a5b9c083034d 0x188a5bac19107f6 0x6ac2c34b7d8c06) (w 0x11dc23c8b7516ff 0x14b406a8b7d0c02 0x141c5b283a90dca 0x8ec0f2867b0b9a)) (q (w 0x31c2f381e705e6 0x2c6c22384150c8a 0x13ba33dc5a70c86 0x2df43004b6581de) (w 0x180424280a496eb 0x1bc052448588be 0x6ac02a816516fb 0x191432180c70146))))) (q (q (q (q (w 0x2bf40d584850356 0x179c11d867b0482 0x2c6c22384150bf2 0x98430044858b4e) (w 0x14d41c087a30c22 0xc1c204841108be 0x184650485528bf3 0x107433dc083091d)) (q (w 0x203c30d82030ee2 0x18542fc8415104e 0x141c4e345f9818e 0x1f1c48787b09703) (w 0x1ebc39a4b819702 0x80a3d7c8110f9e 0x6d43b54b83921e 0x186c5c087ae970b))) (q (q (w 0xb3425985f90a62 0x19fc19f8b1b092a 0x12163228643090a 0x1ebe39781b50ed9) (w 0x2e062c085870abe 0xc1c543837d0f45 0x1b942968b80970f 0x121658d8507090a)) (q (w 0x18040f383a105e5 0x117c23e85e715a6 0x17e4249867f11a6 0x190c2598441018e) (w 0x18642428b1b0c8a 0x14b42838b80890b 0x121658d84850dca 0x27a2fcc9fd0751)))) (q (q (q (w 0x27a4fec1e100aa 0xea44fe8b81804e 0x27a4fec615051a 0x27f4300846900b2) (w 0x12cc221844b0812 0x98430c892716c6 0x1a0418387a30c2a 0x191432180c7047e)) (q (w 0x27f6242867d0b4e 0xa2414285f90c01 0x14c23445f984c2 0x17e44fe828f0c02) (w 0x186449384090966 0xc1c3d1861504c2 0x190c063823f0d02 0x121433e85a70c8a))) (q (q (w 0x18042a583a88bf3 0x27f6130828f0516 0x2e263b589f10ee5 0x69c3e180ef0fd9) (w 0x1d40d58b8907da 0x231c5c080330256 0xe0c1d783d5050a 0x11945c383a903b2)) (q (w 0x98419f844f0a96 0x18542d383070f46 0x1fb210cc219018e 0x8645ba438390ca) (w 0x110c2fc86e513fa 0x249c205843d0896 0x1e8c130861b0c32 0x185418385cd0b4e)))))) (q (q (q (q (q (w 0x1214340823f0cfa 0x8663228643018e 0x1b12242c0830ecd 0x1fe22fcc2550d3e) (w 0x2438146e5858a 0x224fec82f001a 0x1e8a5bac2c1057a 0x9ba5c0c2c1057a)) (q (w 0x243c24b878502 0x325c4c7e1001a 0x1dc40044b8b8ee2 0x2e345c586f2971b) (w 0x2e260078b889717 0x2e362a484d10981 0x2e2e3b8800f1715 0x24006800f0f11))) (q (q (w 0x3e419e4b8f8fe6 0x281c43c4b918426 0x10743f64b938c8a 0xc3c1d24b958fea) (w 0x2e6626884bc972f 0x19125cbc307172d 0x147c38d4b9b8b32 0x1c240f84b9d8eb6)) (q (w 0x122a5d0c6a3173f 0x11542464ba388aa 0x2e9e25b8b44974b 0x2ea62ab895908d5) (w 0x150a5d5c2130679 0x15c43a74bad8abe 0x193441d4baf8abe 0x2ece2c587ce9763)))) (q (q (q (w 0x26c051847f00e5 0x2ede1e683f6976b 0x125e22b8451092d 0x285a5dcc0390251) (w 0xdf41fd4a178c96 0x2ef630287749777 0x2efe27f89b90205 0x2f0604380850de5)) (q (w 0x82c5e1c0870551 0x110c2494bc58586 0x111c4ed4bc788fa 0x1a125e4c67f0d02) (w 0x198c26c840b13b6 0x56c2a94bcb9792 0xe9a5e7c465179b 0x173c3124bd180b6))) (q (q (w 0x4aa5eac2b517a7 0x2f660e38bd78076 0x15125edc4550ed9 0x5742a84bdd88aa) (w 0x2954003842e97bf 0x93c2f84be18982 0x2f962af876c97c7 0x2f9e11d8241013d)) (q (w 0x5aa5f4c43f013d 0xdb43b04beb80ba 0x27ee0de89fa97db 0x1c3a5f7c58b0b6d) (w 0x1a125f8c7210a26 0x143c39d4bf386da 0x147c3964bf58a1a 0x2fe628f871c97ef))))) (q (q (q (q (w 0xbda5fdc36907f5 0xc3431f8bfd818e 0x300622185e697ff 0x2fde5fa8bf7102d) (w 0x26ca601c30d066d 0x1cda602c4fb087a 0xb141fa4c078a1e 0xcdc05f82f69813)) (q (w 0xb141fd4c0b8676 0xf641eb8b8a981b 0xdc07d8130981f 0xdf41bb8b8a9823) (w 0x2b460d68ad09827 0x305627d843d0d09 0x305e283868517ed 0x30662ac8551175d))) (q (q (w 0x1bc422e804b0535 0x2abc2c088a90abe 0x189c2cf860b07fe 0x123424784190c52) (w 0xff420c870a8de3 0xf441fb470b8b3e 0x1bc260ec37f1837 0x14c0394c1f9236)) (q (w 0xb1c1648b1880e7 0x308e06881329843 0x30961da81bb07dd 0x309e55883791845) (w 0x2e32508c4f51421 0x169c4ed4b8d818a 0x2cce1b58b3293b7 0x1e8a60ec1c31839)))) (q (q (q (w 0x4045d547a3801e 0x2d860e98b609757 0x261260ac5291829 0x100448849859196) (w 0x289e2d18a269223 0x2f222fcc1cf0bf1 0x6ec4d04bc991a6 0x30ae30d89669853)) (q (w 0x309a385c41d0e15 0x168451c4c2783de 0x2c162cf8b049473 0x222a578c5a115e1) (w 0x1c084488b8b3e 0x2c5a84107820e 0x41e0e381068213 0x19125a8c7e11711))) (q (q (w 0x291a5c4ca070cca 0x84c5524a47804e 0x140038162985b 0x2e1e5c382a882c7) (w 0x16ca617c5590aa1 0x10742da4c318b16 0x30d6551874c9867 0x30de17b80070435)) (q (w 0xcea61cc42f0a05 0x18142f84c3b804e 0x1ab436b835c987b 0x177638685dc987f) (w 0x1c3633f830d0671 0x310641b85cf107d 0x310e41a85cf1079 0x2dd4006800f0df9))))))))) (q (q (q (q (q (q (q (q (w 0xd8c622c2c1057a 0x1c3a623c8270fea 0x20cc004800d001e 0xaf41b1836d1893) (w 0x11542a34c4b846e 0x313e3268814989b 0xe9a225c44b0079 0x24dc1d34c51817a)) (q (w 0xf340f588d1126f 0xd6e1ad889898a7 0x2e4a62ac0fd0671 0x83c2ca4c5785da) (w 0xbb454a8c599712 0x317624e863298b7 0x2a5262fc8450aa1 0x20ba630c77b045e))) (q (q (w 0x27f2631c8330c9a 0x34007870f0c9a 0xe92632cc630012 0x76a633c2a9065e) (w 0x1694004800d001e 0x31ae17087a298d3 0x34636c00f03a9 0x31c615e876098df)) (q (w 0x208a639c4d30cc5 0xfd263ac75b0ace 0x31de1e688d10542 0x1b6e35786db0795) (w 0xfd263cc64d0fa9 0x19ca63dc37d0582 0x12cc3214c7d8b9e 0x320625989b898ff)))) (q (q (q (w 0x4e609c81370d41 0x154a641c0dd0d41 0xb245c54c8582ba 0xfdc1fd83cf079a) (w 0x6ac0dd8767190f 0x322e0e383f69913 0x31aa646c46513d9 0x323e1d683a907aa)) (q (w 0x31aa2cbc5970c01 0xfe2648c2c70592 0xbb41d24c93838a 0x2a540168338992b) (w 0x31ac19c4c9785da 0xfd264cc02d041a 0x21c3794c9b8592 0x327e4ce86ea993b))) (q (q (w 0x13fc282843b123d 0x328e21d85369943 0x329627f850509ae 0x30ea653c6571131) (w 0x11043424c3b8052 0xb843314ca98886 0x2141544cab85da 0x32be07e871c995b)) (q (w 0xce2658c44f0aad 0x12546174cb381fe 0xcec1078c6a985f 0x13d44ad4cb58672) (w 0x150c50b8690996f 0x23142e785b2942f 0x2bb65768bf2918b 0x6e4644837b0e39))))) (q (q (q (q (w 0xf345c583d10e7a 0x1cf42b88585079e 0x18643ba4c8987a2 0x19fc57586849973) (w 0x32ee1be85e115d7 0x28e458285110ce1 0x32f616b83288a23 0x32fe1b3837118d1)) (q (w 0x1c823dcc7b912f9 0x24399800d001e 0x240084cc18e66 0x330e415800f001a) (w 0x75a598c25b1661 0x2e22662c00f0012 0x331e1b6836918d2 0x1d3a171c2e3066d))) (q (q (w 0x33260d2886b0276 0x25b2665c58b1039 0x37c3964ccd88aa 0x93c3e84ccf81de) (w 0x36427f4cd18f82 0x335609e874699a7 0x333c39280e10f8d 0x7f406f8734999f)) (q (w 0x3c00486fc99af 0x336e4138cd9801a 0x20e24fec00f13f9 0x154266ec7d503fa) (w 0x337e25989591942 0x338621e84471135 0x338e21c84411135 0x253c44d85bb1809)))) (q (q (q (w 0x246467084151466 0x28ce259855112b2 0xcaa670c0830921 0xcfc1f94ce581de) (w 0x33a615a83ee99cf 0x2a4675c2d50659 0xe54023825699db 0xc0c0ee4cef8726)) (q (w 0xcda678c5a3044a 0x3ec0eb4cf386da 0x17845734cf581ee 0xde41b3810295cf) (w 0x75267bc00b000a 0x20c14e4cf998a2 0x33f626c865e99f7 0x64c0c7806f0aed))) (q (q (w 0x34060fa829c99ff 0x2d7a681c49d16b1 0x2a9a682c6730b5e 0x169c33e4aa78c96) (w 0x8dc1654d078b56 0x342e3028be29a13 0x28404e82390595 0x34361a483f08473)) (q (w 0x13fa687c2c507f1 0x17f41364d11817e 0xa240504d138b32 0x15640ca4d15851e) (w 0x34660db876a9a2f 0x15a43744d1b8fda 0x183e30786929a3b 0x2442505c3c31415)))))) (q (q (q (q (q (w 0x26743894d1f8caa 0xedc68c83ec9a43 0x349602182589a47 0x15b42b48303144d) (w 0x181448a868f07da 0x15b42b486ea944f 0xf0c4ce85851a4f 0x34a63028983144e)) (q (w 0x15a41818d210cb1 0xa64692829c9a43 0x2bcc13489729a4b 0x256c4318a951712) (w 0x218e62b897d05da 0x3472695c51b0b0d 0x3e419d4d1d8ada 0xad43d84d2d842e))) (q (q (w 0x34c63158c0a9a5f 0x1052699c70703e1 0x17643754d3592a2 0x28ec21b85869a6f) (w 0xa6c00b82069a73 0xb9c1d34d3b8532 0x34ca69fc1551a7b 0x6c1024d419a3a)) (q (w 0x2cbe59785809a87 0x35161a583430d45 0x63a6a3c1551125 0x5541d34d4980c6) (w 0x1a7435c8d3a9a97 0x20546278b389a77 0x35361ab8a389673 0x241a6a7c43314e9)))) (q (q (q (w 0x27343244d518972 0x146c51c4d5385de 0x35143754d558a2a 0x24542b8874c9aaf) (w 0x160a6acc3af07a2 0x1a8c6938d5b8cda 0x357658483ed1a56 0x1a526afc5150b05)) (q (w 0x9144e24d61828e 0x359630d88129ac7 0x359e3b5888f0fd9 0x1ff40db8d291505) (w 0xd24408878b101a 0x18ac3f687c71a46 0x348e6b2861d0ed6 0x1ac432886fb0949))) (q (q (w 0x50c0a586350c72 0xedc4e283950496 0xcb400b81a69a53 0x92c0a18b6101d6) (w 0xe5469481b704a6 0xedc3c5880d138a 0x359c1a2834105ae 0x1f1c6b28d23102a)) (q (w 0x348e3b587db0fda 0xc861ca83210345 0x1dac405814b0729 0x359e3258a369a53) (w 0x35a63248a070979 0x204a6b5c3d90f19 0x359e30d8b9b1ace 0xf646b6c37b0f19))))) (q (q (q (q (w 0x25aa6b7c3f907f6 0x35bc6b8c3d706ea 0x34740ee4d6f8386 0x28ec4c185d31ae7) (w 0xb146494d758c0a 0xebc3a68d231aef 0x359e6b387db0782 0x1e326bcc31707b9)) (q (w 0x35bc6b882c1057a 0x35f60f982a89af7 0x22246bfc32d00ea 0x35ec122872d199e) (w 0xe5409d874d0726 0xb143e3881505ae 0xca26c0c7db0ed6 0xb141fa8d83867e))) (q (q (w 0xf043a68d7b199e 0xb5c3b58d81075e 0x36063ed87c7102a 0x36026b5c3d71ad5) (w 0x1a026b3cd231ace 0x1a526c0c65d06ee 0x4ec1ca4d8581d6 0x360c1fd4d878782)) (q (w 0x1f1c1628d89838a 0x361c3a68d7b199e 0x348c3ed8d67059a 0x1ae434e4d238ed6) (w 0xe5409a8a8c8d73 0x2fdc33a4a8d9a52 0x359e2b085849a53 0x1f46c5c0eb034d)))) (q (q (q (w 0x2c3c0a181470d2a 0x6dc4de83ef0642 0x36341a089bc9b1b 0x363e15a8a829b1b) (w 0x1e2c40687fd1b19 0x1fb41db87b10f8e 0x363669187db0ed6 0x33b616a8ced0729)) (q (w 0x1a74383858f03f1 0x18d26c8c6950d3e 0x1c240ee858d0ca6 0x7d405486a10d3e) (w 0xb5c5af8cbd03f6 0x1d3409d83969b27 0xd2c4744d958386 0x2e2418b83f291d3))) (q (q (w 0x20442c986451726 0x365416682ab03fa 0x36561c9829b053e 0xe440d480eb1b21) (w 0xd0c4744d91859e 0x3644196832701d6 0x91c12681fd19da 0x23a430c881091d3)) (q (w 0x20c444872d1b2a 0x1f1c3c5880d0ffa 0x17ac31588170f62 0x35be1558d6e91d3) (w 0x363469187b10536 0xd2c0fa83269b23 0x3ac34a869d1b2b 0xe3c1c581a901ca))))))) (q (q (q (q (q (q (w 0x22243968d91049a 0xefc1dd874d0106 0x20343fe88e90782 0x348c3d887c70f16) (w 0x23a63ed88171b1a 0x36460e2833f07f5 0xa7c15581a10656 0x365e40881fd0532)) (q (w 0x1a740f8827b17c5 0x7d458386950e12 0x20c436829f03f6 0x51c3a68d970b5a) (w 0x1ff41cb81430276 0x2dbc315878b101a 0x324a6cbc813049e 0x20440fe82990556))) (q (q (w 0x1c240f88d0a9b33 0x203414f81f50d46 0xefc1278b6f0f16 0x93c52182989b37) (w 0xb541cc4a43875e 0x7d45214d9d8286 0x1f434a869d038a 0x16b46ce8d9b00ee)) (q (w 0xf041df874d1b32 0x93c5b78d97075e 0x1ff431588e91026 0x1ec43e3878b101a) (w 0x23a63ed8d8d1a46 0x290e14f81a10659 0x290c0fd81f516c1 0xe641c98147077e)))) (q (q (q (w 0x2a326cbcb6f1b3a 0x2d82546c8b50ab2 0xcb41a580e501d6 0x341616b81fd1a0a) (w 0x351435181f516bd 0xeec682858d0e12 0x1e2c40685eb151a 0xb5c6cb8247049a)) (q (w 0x93c4094a8d8ed6 0x2ce416b8d97151a 0x205c4748815189e 0x1f6c69187b10f8e) (w 0xabc34e48e98ed6 0xa7c0fd81f50d2a 0x1ff40a380830536 0x6a2546c78b101a))) (q (q (w 0xe64041829f064a 0x367469187b1151a 0x2a363ed87c716de 0x358259cc1c507e5) (w 0x8846b54d058286 0x6c449c83f30e9a 0x6a40d280eb0356 0x1e2c40687fd0722)) (q (w 0x1a3c31085b29ac3 0x1a7438383030b1e 0x3ac11486950d3e 0xdfc6b0832d064e) (w 0x222414e872d0556 0x93c3c5880d0ffa 0x7f46768247049a 0x1f1c30c88110106))))) (q (q (q (q (w 0x33b612788130c56 0xfcc34e82ab1a01 0x3ac0d5837f0d2a 0x6a40d2872d01ca) (w 0x1e2c40687fd1112 0xebc1dd838f0106 0x36343e38ced1a03 0x1f6c5468247049a)) (q (w 0x1a72546cd230f62 0x7ec0fa8ced9a0a 0xe4c5b78a43077e 0x35bc14e4d618732) (w 0x1dac484813b0e9a 0x1c246788a589adf 0x7ec6c98b070d3e 0x22243968d6f03fa))) (q (q (w 0x93448481430106 0xb5c6b0824f048e 0x1ff4406878b0ed6 0x358412682471a02) (w 0x23a4546881505ae 0x1f1c3c5880d0ffa 0x36343ed8d230f62 0x3946c248e98ed6)) (q (w 0x2a3628d858094b3 0x1a42680c37707ed 0x93c1c94d238abe 0x36161598af09adf) (w 0x363634e86b50b19 0x18d26c9c2cd1add 0x1c1c0ee858d0c9e 0x1f403b869e9b2f)))) (q (q (q (w 0x366e12382989b33 0x1daa6cec0c705e5 0x16442e54d9f999e 0x52c50b4da18c32) (w 0x223c3ed4da38abe 0xadc6ba488f8ed6 0x1874408861b1026 0x20343fe8a831ab6)) (q (w 0x1f6c1a883b70f16 0x356e3b581b7102e 0xedc54182ad1ab9 0xd5c3c5880d0ffa) (w 0x1dac0db8d5b0f62 0x223e44787db102e 0x356e0a587971b45 0x181431185d1144d))) (q (q (w 0x187430d88111026 0x199c3ed83b70ffa 0x289e0db862b111e 0x357635987010a45) (w 0x26f2513ca270ed5 0x33a43d84da3867e 0xedc3b581b7144e 0xcfc1f64a278fb6)) (q (w 0x369e17289c29b4b 0x122a554c96f1551 0x1bdc375845d0836 0x36ae2c58c3c9b53) (w 0x1a3a554c3b71551 0x2a0c15b8d750ca6 0x204440986051552 0x20343fe861d0c36)))))) (q (q (q (q (q (w 0x2aa640a83b70f16 0x1f6c5548d8f0f61 0x223e3f68a27111e 0x289e5e4830d1795) (w 0x223e3f68d19111d 0xdcc2ef85310d09 0x34662c585f49553 0x35d6184830f066d)) (q (w 0x242a6d6c08310d5 0x8246054daf88aa 0x35ac577878c9b63 0x23a4447836306d2) (w 0xfec1648d6a9b67 0x36ce4478db307ee 0x1d126dac64d0eb1 0x1b4c16f4db78692))) (q (q (w 0x1b4e2af882285bf 0x54a53ec26514f9 0x175a0a9c69b0d4e 0x3640d34db98106) (w 0x36f609a897a9b77 0xb7e0e880af05bd 0x23f26dfc0d90345 0x28743404dc1883a)) (q (w 0x37161a0869c9b87 0x371e03c807f02a5 0x13c26e4c5710e79 0x69a6e5c4190a16) (w 0x37363b38203090a 0x373e3b0827f1291 0x29026e8c4eb091d 0x2dcc1014a41893a)))) (q (q (q (w 0x6140ba83a69ba7 0x375e26e8caa9bab 0x19fc26b84470a69 0x333c5b94dd98d02) (w 0x377604187629bb7 0x1c926efc50f0b0d 0x1ca257dc8f715f6 0x1c7247bc8f7122e)) (q (w 0x245e2728ccf01c6 0x150a662c00d1989 0x340b244e989d2 0x7f414e4165801e) (w 0x160c27481a29bc3 0x378e465882e89d3 0x37960fe841d17dd 0x27f249bc9370749))) (q (q (w 0xad431349fd905e 0x37a60ea83369bcf 0x1fba6f5c009001a 0xad42424ded935a) (w 0x2cd60418b349bdf 0x30a26f8c4e1118d 0x5941d64df38a0e 0x15ac3754165998a)) (q (w 0x288c402456b8ade 0xa7a2b7c4010ffe 0xcea6fac1cf039a 0x52c2744b37966e) (w 0x37e609d81a49bef 0x2cde0d380d9166d 0xa6a6fdc20f1815 0x37e43a44dfd871e))))) (q (q (q (q (w 0x1f7459a87469bff 0x380e1a483ec9c03 0x381640580ef0f91 0xfc2703c1450dc1) (w 0x15742c24e09836e 0x383612f83a89c17 0x6526a3c1591a8d 0xe404d4e0f80da)) (q (w 0x5963d181649c23 0x349a709c10b0259 0x4d40d24e159416 0x14003816a9c2f) (w 0x386e0a587c09c33 0x64270ec0270215 0xad43144e1f80de 0x121c05b8bea9c43))) (q (q (w 0x15cc06981909c47 0x389e06881289c4b 0x37a26f5c7a31bd5 0x157c6fb4de983b2) (w 0x38a65838d269bef 0x3ca560c36f1581 0x296458740f38d4a 0xd941728c548d4b)) (q (w 0x38b617e88be9c57 0x2cde0418aab166d 0x272717c2b51a19 0x32ac3404e3180c6) (w 0x388e71181949c67 0x53a71ac1bb1175 0x2720a7c69b0d4e 0x3d43794e378906)))) (q (q (q (w 0x126c2a14e3981f2 0x1974340449b8a8a 0x7f46194e3b86f2 0x38f620e85b69867) (w 0x2e2a71fc2e9074d 0x1e32720c3d507a6 0x36dc3ad4e4387a6 0x2400787049b6f)) (q (w 0x142c2c34e45801a 0xb5c24e86389c8f 0x1e3c3ff88989c93 0x8cc3cf4e4b9032) (w 0x1e7e2af881e8467 0x39361ed828b0321 0x46c55880670135 0x393e144809a80cf))) (q (q (w 0x1552453c8a706c1 0x19fa728c44f0ab2 0x12542aa4e538cba 0x126624c86e08aab) (w 0x180c4c3c64d130d 0x395e31e867e9cab 0x1c2a72cc1b10e91 0x66c2a14e5b88a6)) (q (w 0x151a72ec49d15b6 0x257a22dc14908b6 0x5643c44e5f867e 0x398e13f8cc49cc3) (w 0x30c2732c1b10e8d 0xebc6454e6783fa 0x20c0d88cc89917 0x33263ee876d0e9e)))))))) (q (q (q (q (q (q (q (w 0x39a641a8c7d1079 0x288a735c7a31ad1 0x4ec46d4e6d892a 0x39c61e78aee9cdf) (w 0x2b926f5c00f1bd5 0x20c3b24e73849e 0x39de07e8c349ceb 0x77a73cc1b112e9)) (q (w 0x303c1fb4e7b88ca 0x6dc0da87289cfb 0x6dc0de871c9cff 0xb241b18c48837b) (w 0x3a061fc83f7058e 0x39ae0078c691cd5 0x3c00680090f21 0x6d41638cc09d07))) (q (q (w 0x6d40d8871a9d0b 0x1c740dc873c9d0f 0x52c3f44e899d0e 0x206c7414e8b9046) (w 0x3a3628f87e89d07 0x160a700ce010ec9 0x3a343934e8f975e 0x3a462b8875a9d1b)) (q (w 0x1c6a6e4cdc90b09 0x15c44c94e939546 0xb240e28bba9d2b 0x3a660e283fa9d2f) (w 0x2a545764e9b8592 0xda40f3822f0476 0x3a7606c8b72845f 0x302a74fc95f13f9)))) (q (q (q (w 0x137c06a4ea19aea 0x3732751c18f032a 0x85c0824dcd8526 0x3a964e183370672) (w 0x324e16383d91925 0x27f2753c2c707e5 0x28640d14ea987ae 0xf5c7414a1981c2)) (q (w 0x273c0074eab87b2 0x1dec35b8ea50b8a 0xdb446982ed152a 0x256c2fe8a009d4b) (w 0x2c4d180bd1592 0x325c19c820f020a 0x2862500c2ed152a 0x143c0da85830ab2))) (q (q (w 0x218e2c988629433 0x2512756c3cf1599 0x6d45b94eaf804e 0x270a759c0e11d63) (w 0x2f42ab4eb59922 0xce410681051346 0x41275bc3691396 0xce4324820d0972)) (q (w 0x1d3275cc3691396 0x1f6c4a58d87038a 0x2d1275dc2cd0f1a 0x4d40ba81631b7e) (w 0x247275ec5570a9a 0x3af423281e10202 0x12cc46587a31296 0x270c17282ef1d76))))) (q (q (q (q (w 0xc45a2491d8c32 0xfd275dc33b0a0a 0x246c61a82ab1ad6 0x17143244d6b9026) (w 0x395a75fccf31d7b 0x16f444d4e578b72 0x17242824ec197e6 0x13dc2e545c98676)) (q (w 0x3b0433c83331d87 0x12cc75f8e5718fe 0x3af675e83369d83 0x15f2762c9570aad) (w 0x34d2763c1c509ae 0x3b1c44d84270b86 0x3b14230805d12ce 0xb943d18b3d1296))) (q (q (w 0x232c2e480d91d7a 0x187c6b584b313b2 0x15642c24d358526 0x3b1e58d89849ad7) (w 0x15324efc40b13bd 0x191c2fd887909ba 0x17ec2a64ec99726 0x10a429b8a971636)) (q (w 0x141427f8b4502c6 0x1864764833119be 0x14da764c4b31196 0x13fc21385c31636) (w 0x21e2765c3310a0a 0x13744b349df93be 0x34d2766c879081e 0xa4c0da8eb3123a)))) (q (q (q (w 0x34d65fb8586923b 0x14da764c36d1d91 0x22c4213805d13d2 0x276466f850509fe) (w 0x191c2ca82ef0662 0x232c7648ecd0c86 0x24741b68d350966 0x3ada48ec1b5021a)) (q (w 0x34d22fdceb90bf6 0xb346c3874d1d2e 0x6d414986190bf6 0x3acc086891d0fb6) (w 0x30d41558e988bf7 0x6d42fd88131236 0x17ee759891d06d2 0x40407f8e7b1d89))) (q (q (w 0x12cc30c8ebb01b2 0x35ac2a849e986d2 0x3647628b3d00ba 0x187c4ec85c91d7a) (w 0x27a425983690526 0x17ee0da891d0bf6 0x326a48ec1c51b65 0x36ce0f281e707ba)) (q (w 0x39ee4058dad0fb5 0x27fc33f85290bcd 0x7147474eb786da 0x30542f38bf30a0e) (w 0x1e8c4a58eb717fe 0xdb446989c305ca 0xfd260ac6190526 0x98c300828d0512)))))) (q (q (q (q (q (w 0x3adc4d68e829d6f 0x3ade14989c303b2 0xf641fa8287032d 0x27c14583f4850f) (w 0x10343d18eb9858e 0x8c281853710a2 0x40461d833b0062 0x2d442af896c8047)) (q (w 0x2ebc2c248519d06 0x15dc42882871d8b 0x3adc231844f17d6 0x190406a802303b2) (w 0x186414989c305ca 0x8e25684b7182a 0xf6403482c70521 0x33fa143c1db1d8a))) (q (q (w 0xf641438e19038a 0x2e4c66385fd0bee 0x209a143c36301aa 0x17de3d18c4912ee) (w 0x274a428c1c50331 0x98c42885770902 0x1802131c3d900d2 0xa0c038828f08d2)) (q (w 0xa0c0e2818e8507 0x17dc1ec826302d6 0x35476282870c82 0x12b4011833f06c6) (w 0x305430c810d096e 0x6d42fd8eb31cf6 0x98e0e28ec48047 0xa0e17287a31296)))) (q (q (q (w 0x3b12143c2931386 0x124c163809f00da 0x10a44b48537081e 0x2d145a1850509fe) (w 0x190c3238c690662 0x232c143836313be 0x43430c8c150046 0x6d475985fb1cf6)) (q (w 0x28442df8bf28047 0xa1e1b6833919e6 0x19fc27a85bf0675 0x187c1438bff13fe) (w 0x16f427d428f86da 0x19e4761446997e6 0xccc72b864308d2 0xa3c30f85c91d7a))) (q (q (w 0x157c511428f86da 0x17260a5854288d3 0x6d45d78e011992 0x191418b87b68bef) (w 0x190e19b85c51712 0x3a0c5a8855f0b91 0x274e0e2894a8cf3 0x17dc32182e50cf2)) (q (w 0x3acc73d828f092a 0x17ec0118293036a 0x1a46b588508c87 0xf6419e810103c2) (w 0x3545c98cc70b8a 0x2d8c2e549df86c6 0x1c403484150e82 0x71400f474183da))))) (q (q (q (q (w 0x15dc23d8409058e 0x19e41ec874110a2 0x277c320832f0662 0x434321836301aa) (w 0x12542fb84ad096e 0x6d47598e7b051e 0x187c2fd80230526 0x3af200fc2930046)) (q (w 0x232c2fd81b50506 0x136427d4283803e 0x2e4c32385c30cca 0x43414183631d96) (w 0x3acc73d8023051e 0x7c14985fb036a 0x102c58d89b28507 0x7c1418595130a))) (q (q (w 0x39ec1498023051e 0x7e0da8eb30bf6 0x36ca011c5c70a09 0xa3e1b482839d36) (w 0x157c3ee401f803e 0x79c62c89ca865f 0x17de1b18cc68b8f 0x27a41fa83d11d89)) (q (w 0x18643bd8c611402 0x17de1768ead0bee 0x270c76082871d7d 0xa1e176836d1d4a) (w 0x31a41e78957074d 0x314c06c82871712 0x1652143c2ed0bee 0x25141b68c570b8a)))) (q (q (q (w 0x17dc14382ed0672 0x3fc08081da850f 0x28042598a108bf7 0xce42ca8bf312b6) (w 0x272c107823518b6 0x17dc629828706d2 0x434149801f05da 0xaac67d401f836a)) (q (w 0x19e64ab89588c87 0x3ac23a0ce9f1891 0xf64538485181b2 0xdb43868aec9397) (w 0x1c342df8a268e1b 0xdb446983390676 0x2fdc4af88148e1b 0x147c3a049df902e))) (q (q (w 0x361c3ad47419892 0x2d144ef49e98fd2 0x1c063833f0c32 0x1c34552833b067a) (w 0x434759801f10a2 0x1e8c2498eb893bf 0x220429b8413081e 0x22428284ff12d2)) (q (w 0xce417b800b018e 0x204462788569103 0xfd24b4c81717ee 0xd8c19c83090c86) (w 0x284657e85028c87 0x186410d803112d2 0x2144386829313be 0x4340da8eb3003e))))))) (q (q (q (q (q (q (w 0x85c321888092d3 0xa4c69a833b03e6 0x6d400f88510e1a 0x147c7484643821a) (w 0x1d0464985850b0e 0x1c34321833f06c6 0x190e00f81b510a2 0x160c2b8891d0e99)) (q (w 0x15c46da488197ee 0x215c3aa49df8cea 0x27a42c185711b6a 0xc2428383f7038a) (w 0x1c01882f70a06 0xce419d82cd0436 0x3a4210dc293036a 0x20f24efc58313be))) (q (q (w 0x147c5ce813b11b6 0x1d0464989df1d1a 0x190c10d833f06c6 0x214438689691102) (w 0x7c75981b5021a 0x190e20b867a8437 0x86a386c1e71bf5 0xb84629421b851e)) (q (w 0x31ac6488bec851f 0xa3c2df8aec8e83 0x1d04679861906da 0x16fe1b688d30526) (w 0x1d066358c910ec1 0x23441e68bd103c5 0x111c51e476185c2 0xb8457685e70816)))) (q (q (q (w 0x2ce2428c36d1386 0x20c4fc488187a2 0x141c0da88d196e6 0x202a4b4c10d17ee) (w 0x23445fb49df935a 0x7c0da810d0b7e 0x234646085070436 0xa4c468885112d1)) (q (w 0x2346460821b003e 0x7a40f28e9d1969 0x30144ef49e986d2 0xe7426985510a0e) (w 0xfd43318cf31576 0x8bc5f986811796 0xda40f481e70a0e 0x230446889e912d2))) (q (q (w 0x3acc0da801f0436 0x340048c6c803f 0x208c59a875a8437 0x13fc65185049183) (w 0x25a618682f691a3 0x3ad24efc1c50325 0x3a5c60749e98592 0x17646a049f99426)) (q (w 0x93c51d8581187a 0x1da42d686190eea 0x18ac4fc87790ede 0x27e43bc89af0ee6) (w 0xfca51ec01f0eca 0x19c46078b051226 0xcfc1a985690e1a 0x1ddc476895f0b02))))) (q (q (q (q (w 0x1de44d78773147a 0x161c0d58e8913f2 0x7c3ae8769021a 0x244e0e289f88e1b) (w 0x1de42c285710e7a 0x27e600f870d0a3e 0x1de44fc89131d11 0x7c086870d0a3e)) (q (w 0x244e15781dc8e1b 0xe9419c80bd15fd 0xbb464b8c89074e 0xa3c255866293f3) (w 0x15645f2873d17be 0x1814325868d11fe 0x147c3b587790d02 0x1dd42c385070a1e))) (q (q (w 0x1c344fc82930c32 0x85c0eb4663803e 0xcdc1d288af1a7e 0xb1c1648c911716) (w 0x6ac74483d107e6 0x7c3b8810d0cc6 0x32243db46638e1a 0x28f62c185710e7a)) (q (w 0x214411d8c891541 0x141c28f877917e6 0x6ac60d8e8895db 0x27e43318aed147a) (w 0x7c386810d0526 0x1de428f85868cc7 0x1c3600f866306da 0x4343868c931d11)))) (q (q (q (w 0x198c1b483631716 0x165462b401f803e 0xf646614663959a 0x754679470d9ae2) (w 0x343d18009001e 0x2aca4fccd7107b2 0xf5c7444a3d838e 0xfec14282831982)) (q (w 0x2d42576c1ab07ee 0x35c43868aff9ce6 0xfec14282ab075e 0x2db2386c1ab07ee) (w 0x1d5c3a38d75049e 0xb243864b1b87ba 0xaac1428aed1636 0x6ac0d883f707f6))) (q (q (w 0x1c3630c801f0b0e 0x2bb641e8e6f0eb5 0xfca58dcb6d066d 0x2c9c6604b3587ba) (w 0x1c6c4e981c5164f 0x2ce639387371cde 0x2d0e46989f912d5 0x6624aec0f512b9)) (q (w 0xa146bc4a099412 0x2db60e38ab31426 0x13fc09684d5118d 0x2db226ac0fd18aa) (w 0x2b9c3408b391686 0x18643868507003e 0x18641418b38918f 0x2bfc6614b39803e)))))) (q (q (q (q (q (w 0xfec1d782ab0592 0x274c0e38d7112d6 0x2bb657687e895ff 0x204c3a68e6f0fb5) (w 0x2bfc26a8aed0a1a 0x1c342838b39038e 0x302a26ac8c70c32 0x284a386c8d31796)) (q (w 0x274c0e28cc107ae 0x270c1668d870e36 0x270a463c7270506 0xb1c4fc83dd0612) (w 0x71c5598a130592 0x7c14988d3118e 0x18344c148c789aa 0xd7436c86b1080e))) (q (q (w 0x215c33b86550cae 0x39e21aec5cf13ee 0x1ac638d8d8710ce 0x7144e98283164d) (w 0xa0e00f87270d62 0x31243d18add104d 0xfec15582c91386 0xa4c0e389d31ae2)) (q (w 0xb246d383dc8d63 0x219e1fb83fb1296 0x79c0f282c91669 0xa4c358886693f3) (w 0xa0c0e388c709aa 0x270c61b8c0a8d63 0x71c6b88995118f 0x270c47388c695db)))) (q (q (q (w 0x71c3588aed13f2 0xa0e26a82930506 0x28da26ac6051761 0x20dc41a86b18c9a) (w 0xfec1648c0e918f 0x7c38e81c312d6 0xf0448a48e78506 0x239c39e896b8ae2)) (q (w 0xa0c3b286190eea 0x239c0e3886695db 0x2bb400f871d0526 0x27e42f348678506) (w 0x141c29885830356 0x1de432589ff0cfe 0x15c41e088b50d22 0x219c3bb88e70e7a))) (q (q (w 0xa0c38e876515da 0x324c6604283803e 0xdac433c36906c6 0x1cba473c01f0506) (w 0x160c50b8bf71d92 0x236c39b88b50e72 0xf046c3813b059a 0x239c743871b0ae2)) (q (w 0xdb438e87270e76 0xa0e00f828306d6 0x1d3a46dc2c91c89 0x1eda473c9751096) (w 0xa0c1b687b787a2 0x160c553868c93f3 0x18144fc871b0ae2 0xdb400f86190e6e))))) (q (q (q (q (w 0x165465b88a493f3 0x17dc35b83391402 0xdb41768a950ef6 0x2a841e88e929403) (w 0x27e45008851045e 0xa0c00f82930e76 0x3af40068af293f3 0x18645ad86b7051e)) (q (w 0x2a5410782ed0672 0x2b9c2df82828d6f 0x24522dfc5870a0e 0x20f44d28e911916) (w 0xdac35b86190b7e 0x16fe149828313f2 0x230235bce910b09 0x171c387899102c2))) (q (q (w 0x8d41fd811717e6 0x1dec63088d50672 0xa4c1768a95192e 0x27e41b589a50b7e) (w 0x8bc4db42358506 0xa0c1b5829310a2 0xa0c4d282350d6e 0x8d62df89f906d6)) (q (w 0x3a1c39d83d11425 0x8bc72245bf8356 0x284c55983cd079e 0x8be1b58c1d11a6) (w 0x34b464888af0e1d 0x20cc3ad83d11102 0x1ade1b588d5045e 0x1d6c3bdc9e91101)))) (q (q (q (w 0xdac35b822f1066 0x8d40d581b10b7e 0x8be141801f0526 0xbb443185c7050d) (w 0x8bc33382830526 0x3a4c3db8282846b 0xa4c3bd4287803e 0x16fe00f87330506)) (q (w 0x15c411a8a6f0e71 0x186439b8c930e36 0xd8c1b48cc1045e 0x165211ac01f050e) (w 0x1cda2e3cc570bee 0x125454386330b16 0x3640d284ff026a 0x34a42838083034e))) (q (q (w 0x171c39c864d12be 0xa0c14982350e6a 0x330419f822f0cce 0x7c143836306d2) (w 0xa1e1e488b4846b 0xf263318b670e71 0xcdc457802d19f1 0xfcc4e98c91196a)) (q (w 0x6ac399886707a2 0xf2466045c79d0e 0x16fc19f836306d2 0xf442e387350b9e) (w 0xa0c00f82351d0e 0x252a11ac22f0cce 0x22143c683c9838e 0x143473b833b041e)))))))))) (q (q (q (q (w 0x269414785870a0e 0xa4c117823506d6 0x2522117c2830c32 0x29ba147c25f02b2) (w 0x1c1400885bf8ae2 0x2a8c3a945c78e06 0x7b43a045f78f46 0x270c17089a50bee)) (q (w 0x8d41b5822f0526 0x71c4ca422f8506 0x8d41b5822f0bef 0x198e3a98e44845f) (w 0x1ade1e881c307e5 0x26923a0c3cf1d4d 0xf3c46d477b86d6 0x1d4c1fb83fb079a))) (q (q (w 0x6ac0d8877b0f6f 0xa0c11a836b045e 0x8d64d287b6845f 0x2e2c4e18d2d0ec1) (w 0x23541f982c91922 0x1dc40e387411912 0xa0c117871d06d6 0x204a00fc293003e)) (q (w 0x143c3a6422f980e 0x11f468a42838e36 0x215a309c5a90c26 0x111401e471b8c9a) (w 0x1c3a222c09b0142 0x112a37ec6fd1106 0x169c519444b8482 0x1d060e68cf08b4f)))) (q (q (q (w 0x245a3b0c3d31a7d 0x2474447477b863a 0x21464138c448f6f 0x32ea431c0bf18a1) (w 0xb843dc486783ce 0x22167428e7e8f73 0x8d22eec59f0bb9 0x74449c4235838e)) (q (w 0x236e4698bca9183 0x289a48bc1e718b5 0xd8c63b491d91a6 0x19e08b80669273) (w 0x3194331860511fd 0x103c54941179986 0x26565d484bf09a2 0x26de523802b1675))) (q (w 0x2fea4e1c27f04d9 0x2ff475d49e98592 0x10743b949f98672 0x38607089749403) (w 0x3122513cbf10df9 0x519c3d707b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(15,12953509935),(17,8523418197380820164758),(51,616563056342517056409858850955),(57,918845935957803149),(91,8117414157133615882380),(102,64383048328715367900954771),(112,3209999198797743497241),(121,118477903405421912725274630),(131,963876435344498839),(132,8929066404873044705419),(139,74962330094179964650061980),(156,123615100178952994481725446),(167,1338782645162543749576811622776838),(169,1825580289944514897476308764278790),(177,102265051635847),(178,68916815340722098231640220),(179,119859250954395),(180,7822338331537795268742),(222,10201079841),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(248,194621209362531),(252,544992186337779753),(257,1425454),(258,10847144907794660253702),(259,10847144912192706764806),(268,9187577560622870315190),(269,1026919682631073959),(270,1035927981128999046),(271,1035927981531652230),(279,1053959970750283865),(281,126455515504777),(282,869297544768987164),(284,62871226953405925453578380),(287,136905573990569),(298,10994520702001000833034),(299,10994736874783114616842),(300,10994736881380184383498),(305,119859720757280),(309,1053944579064430763),(310,1053937981860438154),(311,1053944578930204810),(321,963856092365529116),(323,544998783004876829),(327,869297544030822539),(365,11289668611578937106450),(366,11289920813158069854226),(367,282270278373146871828672757766),(369,828762948898177171),(377,837769598330101906),(378,1089971177462849682),(379,1089973376486105234),(380,1089973376620322962),(394,121508719665298),(400,18136064266755552825303066),(407,119859250438202),(429,164713282643592123120496281013406914592793),(430,20106662772050635360089802970602160152),(449,7896071201958901702688),(484,106115221528729),(515,14794739153262386675778),(530,1468229559387766856),(546,53198934889711962890010758),(549,128103306305670),(557,481935193410887691),(558,12175328519691929477130),(564,7181394002),(578,105557411618831),(587,247615514129579596624601300998),(588,156546505898354161178027518096747805097990),(589,284756435575738605669514952710),(593,517970588104065111),(594,12470404365078758055954),(595,12470512451469814947858),(596,12470512453668838203410),(618,1089999760805240941),(625,73752592532275843088703636),(628,3394610784959551758362),(636,7181451338),(638,972895731106103367),(640,69521204589670402100478086),(648,2454458797077405025827520547979298),(658,1121521666105204940),(682,990912328102002771),(693,15052993575241854238749),(695,128657490935875),(700,14832844956),(701,1094495120471548054),(710,194620672491619),(711,194621209395299),(712,16242262243),(714,15705358563),(715,1090000867967975594),(716,1859759),(723,1094502817254269082),(724,15906717868),(735,66528171876381),(739,73148645865553376620626041),(740,414381199000559647),(747,391843406298734606),(750,297137347494716228791800496162),(754,136355080093896),(755,128108541313192),(756,136355079848104),(763,106115221495961),(764,163425616307353245215308726278),(765,1022435325195247754),(775,50582702751789),(776,120410080493656),(777,130307832676494),(778,837771247731761298),(779,15906513068),(801,13355048991),(812,13724918087124272185396),(815,136355885498580),(816,136355885498548),(817,810742502202245148),(818,136355885252788),(821,869282697133752408),(822,544986138419888185),(828,8080619772908620996630),(829,4698005535),(835,6494033124652764741768),(842,14351864145614343323654),(843,66528171671602),(844,14499438098204019736582),(845,14647012050793696149510),(846,14315123789751604543522),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,136123914217833424300824916365043906568202),(853,3318049),(854,14499591230488700059682),(855,14647165183078376472610),(856,66528171876412),(857,14499591248083033849922),(858,3187043),(859,7121285486749087408281),(860,10884029392041627942946),(863,3350823),(864,3186987),(867,3350827),(869,14462535611105562427432),(871,282280554095039643588122443794),(873,136354072559709),(874,3350835),(877,2028399435128454376716930002468892),(878,3350845),(879,80273610948709),(880,2028448957264014187361744988487686),(881,3187015),(882,1089968428347703360),(883,3219787),(884,14942313105852063088706),(885,15052993570294320398402),(886,3318099),(887,136355885162676),(888,3911106108225610965006),(889,80273610948638),(890,1062978718233084003),(892,3187027),(894,74961886975982336117243960),(897,1089951383434608754),(898,702641815480746012),(901,36271648796553706417479720),(902,75264561531072522774569140),(903,1116972981198831736),(906,136355885326525),(907,7852589149),(908,3357699279667662995487),(909,66528171843672),(912,684627416971264024),(928,1819518574713471015),(929,1121523865061171353),(943,58830785044567),(944,102816485187731),(957,83568722632727),(958,842273746773524627),(960,819735405792378934),(962,837749804301860922),(964,864771402066083904),(966,963869287847886934),(968,981864992377716826),(970,837771247530205330),(971,98410317701146),(973,544999333834850369),(975,128657491050589),(977,1026919683100868776),(979,292766415130460189),(981,630816),(983,119856968712225),(986,1121523865060548665),(987,117660227706966),(988,8966135536155247419546),(989,8412701696994047139994),(1056,6980165699),(1057,6980165667),(1058,125359158403281),(1059,1117019161626460249),(1060,1035911485299957849),(1061,409860003831472150),(1062,9150566947541339349014),(1063,6899883988078893424722),(1064,8486371567602402451558),(1065,1026940026482163865),(1066,5906112543),(1067,66528238952536),(1068,8486484160886587252763),(1069,100615380738099),(1070,1026940026280878283),(1071,1094475876802961555),(1072,463901001410535466),(1073,103366643605651),(1074,35737886384160),(1075,1121529363625943209),(1076,1040450275608043655),(1077,409860003831472142),(1078,481917598943272974),(1079,8120885280),(1080,66524815949856),(1081,1094477525801844870),(1082,544971292731129894),(1083,66524816039977),(1084,136355885252793),(1085,66527701721141),(1086,66527701622825),(1087,118211527385238),(1088,869297544769175709),(1089,66527366414392),(1090,6641625096038660710431),(1091,247715573772001294),(1092,30238650343438),(1093,2454431560583041301546289728946210),(1094,35738087784480),(1095,117660630597718),(1096,1121523864993988761),(1097,963850593868234838),(1098,2176963522319282823190),(1099,7121280983149728497820),(1100,2028448957264014187371642338213922),(1101,1094495120471548102),(1102,869298093920985248),(1103,9150548936445525671993),(1104,1117010367546597430),(1105,1121530462063755417),(1106,9187573042176412975271),(1107,2434136759790973803798492227059736),(1108,14315123807345938333762),(1109,133606032556210),(1110,16309330098),(1111,103366643826827),(1112,824241204979908742),(1113,63228495716405),(1114,66528171753532),(1115,539802914745270831757384581259),(1116,8929260079443331440723),(1117,35737349390365),(1118,66527366266918),(1119,614054529363309102598229131288),(1120,2028404386284037923462673126735878),(1121,1053905541636317214),(1122,8929278040515593682974),(1123,8929278100440185880636),(1124,66196252509633430609363084),(1125,16309330130),(1126,118211795427475),(1127,1035930179346415643),(1128,9150553451042148909206),(1129,16711983288),(1130,842274297670213779),(1131,74962440756647601322213550),(1132,481918149437284378),(1133,9187568546273367064743),(1134,1116994424628682904),(1135,792727553399939208),(1136,8486484158686758821927),(1137,65289669010057027776749704),(1138,102816753819802),(1139,8043483010116975058966),(1140,117660227911766),(1141,2170465435547780508135207559380998),(1142,136347294523422),(1143,481917598876090382),(1144,977380085656101010),(1145,9150639008432972570679),(1146,121510196510876),(1147,1116998270905163831),(1148,684613667639451678),(1149,463901001343385614),(1150,463924642386993199),(1151,7785512989),(1152,65288783458239154064924822),(1153,864757652734271518),(1154,7969930299079226622057),(1155,990912328639144083),(1156,517946946456313882),(1157,486447588594638895),(1158,7121204408759373365384),(1159,463901551636135983),(1160,282280555275775397087943393298),(1161,122105197364106410368237602),(1162,7181402172),(1163,74962366987671961165291689),(1164,1094495120404332698),(1165,876592),(1166,9187568546273367056551),(1167,1026942225639637192),(1168,75264561531095614666473672),(1169,8634112159971199967296),(1170,7084382990303103352984),(1171,9187577553475574890696),(1172,1121515066820534441),(1173,1035929630799093894),(1174,69519986937908557633470598),(1175,8486326530506415587462),(1176,106115221422129),(1177,106115020226720),(1178,7121280982050149761170),(1179,8633923006042299809964),(1180,7121285486199667286183),(1181,100616656593031),(1182,58337054090517623562469515),(1183,74960522106096258303393944),(1184,1121529363693240532),(1185,1049464071731683532),(1186,1094477526070509718),(1187,1094477526070542490),(1188,869297544030929050),(1189,106115221528736),(1190,8412683683694915035271),(1191,133605831188693),(1192,1094498968963555482),(1193,118211594494102),(1194,995408229403050120),(1195,85214298890262),(1196,120410617782426),(1197,1094498968359362743),(1198,828762948898070675),(1199,66528171720760),(1200,6107578442),(1201,517964540790104090),(1202,247615514018863101733507317766),(1203,1053963273782313164),(1204,1103514962096447634),(1205,7181131805),(1206,414381198463688735),(1207,16442425404),(1208,58830449500202),(1209,134702725243050),(1210,265729972281516054),(1211,66527366152217),(1212,68916704768357243251392650),(1213,25840670990362),(1214,1099011914909311159),(1215,526956894557216800),(1216,486424497910882336),(1217,7248601161),(1218,1117026313418997970),(1219,66528171884635),(1220,396364600662482975),(1221,47833453879321),(1222,391843406298734618),(1223,7453250304037310546059),(1224,8966176068551893532811),(1225,66526627758105),(1226,73148646149317537614151818),(1227,6107627552),(1228,14831779872),(1229,1035925232752582790),(1230,15089887047994768236578),(1231,56630755123222),(1232,5905842205),(1233,1035943925054292115),(1234,869297544769020057),(1235,6789122479188201341063),(1236,66527366496326),(1237,78617229123606),(1238,745504),(1239,8121016408),(1240,8966176068551625236614),(1241,1035946675981140168),(1242,32438948700186),(1243,73148055835457595490033799),(1244,118761685926023),(1245,50583440990233),(1246,35738154893343),(1247,1777756),(1248,136355885252797),(1249,1053939631262097546),(1250,35738087735338),(1251,56630755123282),(1252,14160715850),(1253,8412584596254762442891),(1254,950360688727310483),(1255,1121529913046130869),(1256,745560),(1257,106115221528733),(1258,1058466873409683661),(1259,7674566194725722882183),(1260,1040449725516931207),(1261,128108541313191),(1262,1099011906922504266),(1263,8117436690524915581076),(1264,9187514494833447813320),(1265,1777755),(1266,869297544366366874),(1267,1121530461929537689),(1268,106115154387104),(1269,391843957598208031),(1270,986403780672577675),(1271,1121529911972421813),(1272,6912925770),(1273,118761685434382),(1274,34458149440711615975153682),(1275,852045),(1276,599232500181689616621871988886),(1277,35737819283481),(1278,1089970077414260850),(1279,1121530462130938039),(1280,126449676247070),(1281,8633918497494601515146),(1282,1053958323832209555),(1283,133605831123122),(1284,6936696433976766726232),(1285,15089887047995372142626),(1286,2028456387322249135360833805762570),(1287,869291496716894365),(1288,118210788769824),(1289,1121502422705299616),(1290,12507189738243388162054),(1291,8965919311140156309530),(1292,120402361966617),(1293,1094492920239800467),(1294,14563377184),(1295,106113609998385),(1296,106115489857593),(1297,58830046847058),(1298,517964540253012019),(1299,614087778328644257356106620984),(1300,1040450275608019079),(1301,544999332492271641),(1302,247615514129584100224161562642),(1303,16617195862012337758510131421869432838),(1304,118761685434439),(1305,9150454359203144507512),(1306,9187568547375831818456),(1307,7785504828),(1308,32946327961798488759795746),(1309,876648),(1310,136902151110809),(1311,118761685434451),(1312,517963990765395997),(1313,16624574905800796888358939),(1314,118211594076231),(1315,118211594018951),(1316,972895730301067417),(1317,66528171884636),(1318,8121122857),(1319,8929066404872709161106),(1320,7785504860),(1321,6241755206),(1322,8929206035155875692742),(1323,116004651491354),(1324,117570471175457090184601610),(1325,2434171435411844410366175868420162),(1326,15089751940554494763026),(1327,8966176086144348250251),(1328,1094493471136735379),(1329,5973295177),(1330,7785513005),(1331,58830449516621),(1332,1121529913046376658),(1333,737848837404865422365647265802),(1334,102158511920029105136517204),(1335,66528171876444),(1336,68915893012521213693763723),(1337,968389381894381703),(1338,1486246157188956230),(1339,7674768884197953224840),(1340,1094495119531794579),(1341,8966104026352293486731),(1342,846779546028187787),(1343,1058449279075721355),(1344,73753441105024531137265723),(1345,35738087718944),(1346,299611716047077597278930173986),(1347,1058452027854921882),(1348,118761684885527),(1349,116006262300722),(1350,8120926281),(1351,116010490167411),(1352,120960977158219),(1354,1094477526137757862),(1355,1026942225773822109),(1356,2150183021712667094620374800023562),(1357,262473514794783261430674669634),(1358,136354006221005),(1359,1810649),(1360,1121502422705299632),(1361,262173),(1362,8929061901822569136274),(1364,1121523314298642585),(1365,101709188038688),(1366,517961790601289747),(1367,712789),(1368,1121521666105114777),(1369,1121502421899804825),(1370,1094495670428213395),(1371,8929070911221921120426),(1372,2332739578841431260237134932754463),(1373,134706416558269),(1374,698088180959928345),(1375,1121523315305275561),(1376,7969817691493806317718),(1377,972895730300936330),(1378,1117020815256895700),(1379,851282596369686674),(1380,1094477525197996179),(1381,481939041164943371),(1382,8966176069101918019757),(1383,1094498968963268755),(1384,247715023881977881),(1385,8412701700842472407194),(1386,1094478076094898330),(1387,1089990971155439762),(1388,1121523315305160857),(1389,517963990832963606),(1390,8121016368),(1391,1094493471136858259),(1392,8965964399367460831366),(1393,58337349238422802915295372),(1394,55617339480852336189235242),(1395,1121523315305357481),(1396,247607352588871974385875222562),(1397,1121529363692978356),(1399,106115489964192),(1400,36574323072387726801436706),(1402,2150183023526277184971203076702218),(1403,100059920646177),(1404,7748452263954849112118),(1405,1116992773347090489),(1406,1777696),(1408,59379802398749),(1409,1116992769119141913),(1410,36574027906474746008993826),(1411,123615100291544634567647238),(1412,66524815990816),(1413,50581561876533),(1414,50581897388064),(1415,117269494144196338226946082),(1416,292766964684947481),(1417,292766414929133593),(1418,122105197422654854925770786),(1419,102816485294234),(1420,819754099772031030),(1421,6789226075716680278058),(1422,1094503917571219669),(1423,1094478076094881962),(1424,100059182276633),(1425,869298094323531929),(1426,1094478076094660755),(1428,7121294492848293650486),(1429,601707171482019217629267410998),(1430,1121529913046163637),(1431,66527702098012),(1432,846779546028318867),(1433,869296444452053046),(1435,6751801091344908419103),(1438,98416425255046),(1439,8966135548799832473746),(1440,63778855551021),(1442,1035946125889290374),(1443,8486488680432355401862),(1444,1094498968963571890),(1445,1094498968963571893),(1446,16616688737389691836617105506075492358),(1447,73450582456316567458594962),(1448,837768498281513018),(1449,73147133372170714242826386),(1450,8523422700980582056135),(1451,599232499111764944048062873734),(1452,522480784196984887),(1453,15369437304),(1454,11031603344631304355874),(1455,517946396499173414),(1456,29922832695026112912244742),(1457,128107534688406),(1458,396364601467789343),(1459,66528171851832),(1460,599229175598864247485581377675),(1461,1089992620221554834),(1463,32439284441130),(1464,522480785875066930),(1465,25840670990358),(1466,8412584591307564245127),(1467,5905817625),(1468,6912925710),(1469,10805280856),(1470,7674768869354546372744),(1471,1319000),(1472,68915892971992665942253714),(1473,783682963769843762),(1474,117653515804697),(1475,579413066993516285054074077322),(1476,1117026313418735794),(1477,98967590600734),(1478,133055739748507),(1479,864790096045736000),(1480,824256600088977543),(1481,1117026313418776754),(1482,1035945574924869696),(1483,102816753819818),(1484,995415378779332754),(1485,134156727500975),(1487,224308023312483),(1488,282281160255261575416230772770),(1489,7181393990),(1490,7181393934),(1491,8966153565944704819334),(1492,1053962723422060682),(1493,968374537145409671),(1494,6107578394),(1495,14631010397),(1497,8486321992267675230262),(1498,53199082463666751589662856),(1499,869297544769216672),(1500,6789163015433339715732),(1501,1121502421899878560),(1502,15704367134),(1503,7969961829223346929810),(1504,96217066496030),(1505,792729753094504583),(1506,96218677321863),(1507,15906709713),(1508,1121530463070388391),(1510,990912328102027403),(1511,1058466873409249419),(1513,66527702081584),(1514,544994935452475439),(1515,7969898751338826875028),(1516,7969898769480768733332),(1517,119853948690462),(1518,58830046847002),(1519,990912328639144093),(1520,599232500292505206097327055048),(1521,486447590205251631),(1522,14630494238),(1523,1049453073729175692),(1524,7674750867601494229132),(1527,517972787932479526),(1529,1121523865061171383),(1530,136349643120727),(1531,136353804386393),(1532,83571004612638),(1536,128108541386920),(1537,1103483076057931942),(1538,1049465171511795922),(1540,106115490054319),(1541,8929061902373466046630),(1542,106115221545120),(1543,869298643206905886),(1544,65289927187896921448718471),(1545,1121502422503882782),(1547,1044952773643403353),(1548,115459191160925),(1550,1121502422637977753),(1551,396364599186022414),(1552,869294795721678902),(1553,65288783476248604570755208),(1554,35738087718941),(1555,75263159357832243644145800),(1556,5906112541),(1557,990912328639283375),(1558,73146875099735434166681735),(1559,120406858768467),(1560,517972787999858726),(1561,468430991934283823),(1562,117658213859360),(1564,8486475169636828758150),(1565,101167351849095),(1566,7181451306),(1567,2028399433919380983149711151349784),(1568,1117025763930816617),(1569,1117021365884239977),(1571,69520060747404500412448832),(1572,1116991675178483832),(1573,7121276479000144109688),(1574,58829979664410),(1578,968375087236792473),(1579,9150679559526753444023),(1582,522480785270988887),(1583,8412701705241055862938),(1585,136355684065397),(1586,9150675030637351862389),(1587,465521978879489530049099808910),(1588,124806650757288),(1589,8412557571359201657000),(1591,8412526040113757872262),(1592,869297544769167533),(1593,134706416476340),(1594,1117012564825276509),(1596,1116992770998689846),(1597,1121502422705234089),(1598,66528238952504),(1599,1099011914909573335),(1600,1094495120471548039),(1601,1012654900665982928595003260938),(1602,990912328102273181),(1603,869297544769044510),(1604,106115557187614),(1605,106115221364797),(1606,1058466323049701515),(1607,68915671624569631903293594),(1608,8412584595156257628337),(1609,12953428125),(1610,1094478076094898346),(1611,1094477526137757831),(1612,68915671629080378624761991),(1613,106115490054313),(1614,788210208736362526),(1615,2028448957264014187378789700739106),(1616,8412710711340798935190),(1618,9150580474289180573846),(1619,20106946725783877926627040471493705762),(1620,136903225057464),(1621,1103498469489172659),(1622,792729753094504587),(1623,968374535332282392),(1624,120410617364555),(1625,968375087236792467),(1626,69823878640316744065187990),(1628,15503015966),(1630,517946396499173398),(1631,1121521114201645228),(1632,810742502202212376),(1633,1053941280395296874),(1634,1026919682631098536),(1637,8486484121854260568154),(1638,481935743770910751),(1639,963870386016215063),(1640,8633913996085943459883),(1641,118761685925911),(1642,6862891406993494630427),(1643,69518842685763405895426071),(1644,8486529193589024817254),(1645,1035926881885814886),(1646,9150620988537844391975),(1647,8966144560948835467414),(1648,40686628233247),(1649,1094495120404390089),(1650,391843957598109727),(1651,869298093987987513),(1652,35738154819616),(1653,265742617134940179),(1654,16616688732437931716369072554770653190),(1655,90068884541281916531621932),(1657,1121502422369714342),(1658,968367938397724810),(1659,1121498024188764299),(1661,26391433494559),(1662,136355885498585),(1663,65894279435249244284600468),(1664,1121502422705283232),(1665,4280162589091381600311),(1666,117570471193471488694116358),(1667,16711983320),(1668,864792845160399020),(1669,58830449238063),(1670,544971292731113504),(1671,106115489980576),(1672,972895731106341011),(1673,124806113878154),(1675,6936696433977169379421),(1676,517972787932512298),(1677,117660629778465),(1678,1824012830908153922),(1679,2454461274469120495468819977404434),(1680,2434178864865468856560173237805090),(1681,7785373756),(1682,90068884532268669761585190),(1683,1837523629790265410),(1685,8120770592),(1686,1040432681274515591),(1687,963865983540797489),(1688,6863017558368784269427),(1689,222109000056931),(1690,136353804386336),(1691,123314898185690955624579138),(1692,7181246496),(1693,16949685320931284596141119062757670946),(1694,846779546430816403),(1697,10847144907794660253719),(1698,123617129618052973334986786),(1699,7896048723000072126550),(1700,6936696433977169445003),(1701,846779546229514387),(1702,2454441458360515174524685618937890),(1703,12175328519692801900617),(1704,1094495670428459155),(1705,1094498966614499475),(1706,36574027834407255426793506),(1707,20106601885204116591857456178595725346),(1708,7896075762192169656406),(1709,1094424741257109535),(1710,2434136767347830231678982132613144),(1711,66526628192288),(1712,2028404386284037918960722901221407),(1713,94012606734386),(1714,117659489091670),(1715,6107168797),(1716,8966135553199758000274),(1717,1810464),(1718,64684652625860011387723862),(1719,481918149437308975),(1720,106115020071065),(1721,247616118039010507887974088738),(1722,103916131229862),(1723,106115489980573),(1725,7896075754493575372886),(1726,792729753094307879),(1727,53199193189111658608508943),(1728,1121529912375124149),(1729,101708516966422),(1730,299616854609000257957973581858),(1732,7121235932301658308630),(1733,247715573771911175),(1734,262474119626695491017844785186),(1735,35738087710752),(1736,106114684526649),(1737,806203161198420015),(1738,544965794837422121),(1739,67128468243458542767206983551720685602),(1740,122406174417886809864421391),(1741,265738769448411174),(1742,950361788171845811),(1743,963870386016665623),(1744,1089998668676251814),(1745,101709188136991),(1746,101709188136992),(1748,8275485592711739642850351350562826),(1749,63229100089386),(1750,409860004838113311),(1751,486447589735489583),(1752,73146875104243433854066857),(1755,9150404801458388541468),(1756,391843407305375775),(1757,83015275634702),(1758,85215305531423),(1759,83015275634714),(1760,463924643527843887),(1761,1121530459982626848),(1762,960671696029278924051612762146),(1763,1825580289944514910987658006249487),(1764,10469244958),(1765,5839069206),(1766,864726315981602838),(1767,869297544769151130),(1768,48934106095630),(1769,95659659354134),(1770,995398333932773533),(1771,1103503417291497651),(1772,9187577548526832779416),(1773,7896026202245907611679),(1774,100059182391311),(1775,5838733337),(1776,463901001410535438),(1777,15369650290),(1778,4243233078744013266991),(1779,7248289839),(1780,828762946549137542),(1781,8412544060560386654376),(1782,119859652853792),(1783,105556404985871),(1784,134702188167317),(1785,14563155997),(1786,3154403342),(1787,409875398806208543),(1788,265729972281516046),(1790,2250768515762013560846),(1791,58034195013916011658469390),(1793,544971293066715168),(1794,8043744286519219970071),(1795,136128068440738034159215693611858126782470),(1796,35737886392351),(1797,6107537440),(1798,846779545893945483),(1799,8117414164280642871450),(1800,6494015110253986824332),(1801,4381530368342877992106098368331910),(1802,247616118039010515035940519970),(1803,85214298890254),(1805,6863008500583537827867),(1806,963870385950048399),(1807,8117490718327281238164),(1808,6979854383),(1809,39216688545572550453213186462837874828),(1810,66196547657538609962229900),(1811,55617266144289887205113992),(1812,2028471238975574112137982964359174),(1813,1094492919233421465),(1814,614054529363309102048473317400),(1815,544971292731105312),(1816,7674566196924746129544),(1817,75263602219316446341030067),(1818,4362469405),(1819,8154397742012795306120),(1820,824242854582894622),(1821,1121529912375025817),(1822,56631426211878),(1823,1094478076094881946),(1824,851283145185796126),(1825,64684505060910222651138134),(1827,5839069216),(1828,4243192539750297198647),(1829,539769061058762446553242501160),(1830,4462605538907061055616509398958228),(1831,8744535901644323389576),(1832,986403777450582091),(1833,1121529913448792245),(1834,130300249006171),(1836,864776894657339423),(1837,297137952068374072137322389544),(1838,34760011924706101771378719),(1839,101712946683992),(1840,58035339130936131205513280),(1841,1026919682966642856),(1842,837755296490463263),(1843,4243233079294842822703),(1844,9150639029324364988472),(1845,73450656238788712510881960),(1846,116005658132571),(1848,106115422855328),(1849,55617339692522069169668143),(1850,102258474082319),(1851,6752210976642339356704),(1852,32437673631766),(1854,7121271967153038532638),(1855,105563317084191),(1856,9150454358654395351160),(1857,981883686357368922),(1860,10470228001),(1861,9150566947541339070491),(1862,1116994972370542650),(1863,119857237131296),(1864,136349911810141),(1865,85772107776024),(1866,66522601201689),(1867,136902151053469),(1868,106115221553309),(1870,83016282275871),(1872,8929075414271926919334),(1873,465519862336850895076083253388),(1876,73147133381172415805235314),(1877,8043649714780571410522),(1879,8965959893569615552647),(1881,47831910178841),(1890,14631010336),(1891,1117026313419038930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a4e1e783cd1891 0x2a9e1e783cd13f9 0x2bb61e8815d0751 0xfca579c3d71891) (w 0xb241f94aff87ae 0x2cd63028bd2964f 0x21f443d859d1741 0x289a43ec6051a16)) (q (w 0x1e34004800d001e 0x2ce61608202944f 0x1f6a59dc2eb03b1 0x257c62047db8a1a) (w 0x143442b4b438cee 0x2e2449c8a9496db 0x2e861628202973b 0x2ec64d081c50ea9))) (q (q (w 0x1fa43ad80e10ef1 0x2dfa070c8170e76 0x6ac5d84b7f97ee 0x2dfe0e38b7e9763) (w 0x209c6238a0f144d 0xcfc1b183691106 0x283e5fb83e1181a 0x283c74089e91465)) (q (w 0x2dfc00f82031d12 0xaf457949e99a6a 0x283e1fd83f70582 0x303244ec3d91139) (w 0x2dfc30e89e906d6 0x80a4f4c01f0406 0x82408b4a27803e 0x31c419c833b05c2)))) (q (q (q (w 0x214459a8cc29467 0x1dca579c2c10556 0x6ac0d148c5918a 0xf341d183f7026a) (w 0x3640f982a1118a 0x2bcc1708339066e 0x9946564b3598e2 0x40407f82090b8e)) (q (w 0xf346388a33022e 0x45e59a83f507a2 0x31d419b839d0aa5 0x2a4c48a82090ab2) (w 0xb141fa83af07a2 0x20f42c584f9089e 0x27a408b883f1072 0xaf45794117944e))) (q (q (w 0x19cc2e78cda8b8f 0x7147494a3398ca 0xfe40d58b430a3e 0xcfc1b48a33079e) (w 0x289c08b83630b8e 0x2a406e869a9467 0x1d436181a5034e 0x319c0d5804b04aa)) (q (w 0x96c1fc84f90be2 0x2a4c2c5860504e2 0x20f462587791892 0x1e9440488390e76) (w 0xd8c1b48a33107e 0x289c1498389022e 0x315c1768b9c81bb 0x289c30d859501ba))))) (q (q (q (q (w 0x45e2e78c3081bb 0x330c4fe8c6b104e 0x289c63882091892 0x3f419d81f305c2) (w 0x3741b58c5505da 0x186c51340dd93d2 0x2ec206ec0dd1467 0xb145134af3908e)) (q (w 0x31c52285b4966b 0x302c17b81f30666 0xf643ab42f78612 0x29163f28cc312ea) (w 0x29144ba83d70ead 0x8244628a3b0fca 0xce419b80d903e6 0xebc46385cf05ee))) (q (q (w 0x174c2e8889885ef 0x3a840f985b3118b 0x194c3288a670496 0x162c34786930be2) (w 0x20e43f4883d0c0a 0x20fc3d288091062 0xfd40d583af05ee 0x27a406e8a2707f6)) (q (w 0x147c39c42f7966a 0x173c3398b430c9a 0x211c17b833f06d6 0xbdc1b5833f1686) (w 0x13343298898918f 0xf04580868f14ce 0x2264649875a9133 0x20243d285d30ba2)))) (q (q (q (w 0x9c42c586051062 0x1fa441e8c491476 0xda4463883f1072 0xbde06e82f706c6) (w 0x7141d78baf1229 0xebc347864b18fe 0x2f4c15583fb07ea 0x3a5244cc9e90c0a)) (q (w 0x71c39b48c78356 0x7143ab48c7918e 0x226416283fb118e 0xbdc2ca801f0406) (w 0x21f41df8ae49133 0x18ac1558ba1049e 0x157c40e48c78f32 0x2454347864b18fe))) (q (q (w 0x181446383f5075e 0x27a444c87e3106a 0x226617b80dd0b2a 0x2074463c64b18fd) (w 0xf0458085670d1e 0x2b967398202948b 0x22641b185c7144d 0x2cd62e78a3a8b8f)) (q (w 0xcfc59a89770e6d 0x33624bbc89906d6 0x1d5457983f907b2 0x1f8c41a8605148a) (w 0x16544f48977104e 0xdac1b182f701ba 0xdae2e3889906d2 0x2c0434788c718e9)))))) (q (q (q (q (q (w 0x2b922e3c75b0782 0xfec50783af0556 0x22663f481c507ee 0xd8c1b48c931891) (w 0x1fa44f485c71132 0xbdc1b5883d0c0a 0x37651980dd0b2a 0x19cc3148d850c45)) (q (w 0xbde2e788411086 0x36c21b1c5591169 0xaf41fa436b83ce 0x28e431142bd87b2) (w 0x2266259854c8b8f 0x374463c61d144d 0x25de2838a3e81bb 0x81a4f4c94f1309))) (q (q (w 0x1ab436786bb0002 0xda41b5400183a2 0x1e342868c4886d3 0x1ab63ed87e886d7) (w 0x32ca3edc2c107f5 0xbbc6594a0f85d6 0x1ce42e78b66947f 0x29165a1851f108e)) (q (w 0x3fc32384d911a1 0x2b9625b8a6105de 0x1e24390835910c9 0x39fc0de876695e7) (w 0x2dfe38d87f89687 0x60e0518183013d 0x2e7614c8def053d 0x1ce25bfcb7f0fe9)))) (q (q (q (w 0x2dfc1ac87350e36 0x2a5415289729743 0x16645cd8c571712 0x1ee45c4497385da) (w 0x1ee617689910b2a 0x24b6176892d1289 0x2ec606e8b431a69 0x35325d0cba11489)) (q (w 0x33a4522879b0602 0x1cac39c87290c9a 0x145428d88490e3e 0x3741018ba10a3e) (w 0x2f4651d87369797 0x29145d0866f0a3e 0x186c5a18bca948b 0x3a3a522c0dd148a))) (q (q (w 0x2e863dc816102b2 0x255c3dc4af395e6 0x2bcc28f87210e3a 0x2b9449780d90406) (w 0x29141768b4312e6 0x161a522cbb101ba 0x2672572c0dd1686 0x1bac2bf8a831612)) (q (w 0x1ca41db89f7150a 0x2124398871f0e56 0x147c28a851b1d1a 0x212606e8a4515ca) (w 0x3d446a892b0ef9 0x1dcc38d87768efb 0x3745bf8587036e 0x13fc547892e8e37))))) (q (q (q (q (w 0x1fe43f6864d01fa 0x21c615a88709257 0x80c28685071256 0x200c50586ea925f) (w 0x176c30588b50f32 0x189c2cf8c410b9e 0x24aa401c2b50c52 0x200a495c50d0a0e)) (q (w 0x146c28a892f0afe 0x212406e892b0406 0x2cd43fb48038e36 0x327c5e9492b8fea) (w 0x27dc3d08807106e 0x168c334864d09aa 0x1e6a26ac51b0a2a 0x204c2e7879b8c0a))) (q (q (w 0x1e6c41d48379022 0x349c537479b9882 0xcfc1f88e69133a 0x100c2ce82cd18aa) (w 0x1e6c319863703a6 0x20dc07e84ff092a 0x14342838b0909aa 0x37430d892b0a36)) (q (w 0x135632b84d48807 0x20143cdc3011471 0x29343488e690f3a 0x145426a8a510d1a) (w 0x186c2bf892b0a36 0x1c6c40180dd0806 0x5643a444039092 0x1d9c3c481b10f72)))) (q (q (q (w 0x1cf40ac87b889ab 0x13540dd81b70de6 0x76c62b8de889ab 0x39dc2868ba10e37) (w 0x135438d87b902b2 0x100c4b9892d0efa 0x28e226ac84901ba 0x18941db87d90f06)) (q (w 0x33a4337835706a2 0xad428d851510ca 0x1ee61d983ee8efb 0x1f8a401c9af0fe9) (w 0x160c6c7868b17aa 0x201606e880319d2 0x20de0db8add0ee5 0x37440182b5100a))) (q (q (w 0x2f4a401c4d50406 0xd7444186050452 0x1fc43c387f50fee 0xfa456e435d8fd6) (w 0x161c0db87731106 0xc74401861b06ba 0xd7606e8849021a 0x22a40ff814d0d29)) (q (w 0x157c4fb88bd0a86 0x1e243f785cf007e 0x1fc43c387f50fae 0xad441b41ff8fd6) (w 0x145410181ff0efa 0x105c24a8a610a36 0x3f427f84b30a06 0xd74283850d111e))))))) (q (q (q (q (q (q (w 0x37442484d50806 0x1fbc23487f683ff 0xcec4ce8aaa8efb 0x27dc2ce81f30dd6) (w 0x210442185b1117a 0x2452401cb090b9e 0x20d41db88058abe 0x1dd241bc7e3103a)) (q (w 0x200c0db88419476 0x146c28a88370b9e 0x3f42838503082e 0x1df406e850d111e) (w 0x12cc24a81ff0c36 0x143444780fd09fe 0x1354201835d0a0e 0x39820ffc0dd1092))) (q (q (w 0x1d9c0d8874902aa 0xe9c17581d686bb 0x56439e44038752 0x32c0e0812889ab) (w 0x200e72c87668efb 0x1cf241bc1c1031d 0x200e40181bb036e 0x21263fa81b70ee5)) (q (w 0x1e24495c1b70de5 0xd740aa892a925f 0x246c41e435d9006 0x38d41d7875b14fe) (w 0x24ae3df82b519d2 0xe8c19f82451635 0xbac67483af10ca 0x1efc15a892b0e1e)))) (q (q (q (w 0x1fa46c787be8747 0x7fc06e87fb0746 0x8246478e908747 0xaac04285850552) (w 0x20cc1d483af07de 0x9940ff80dd0ff6 0x82400747bf8746 0x22fc07a82fb066a)) (q (w 0x1de440b8a190e76 0xadc15c833f141e 0xebc12d83ef07da 0x26b44118403075a) (w 0x3743fd8833063a 0x7fc3df870f05d6 0x156c46243358746 0xec42c286290aba))) (q (q (w 0x20243d283ef0766 0x20e406e87fb1062 0x7fc41183350fd2 0x391c51789f08807) (w 0x2fa23dfc5850ab6 0x223c281842f10fe 0x542c385070f7e 0x1de4426886b01b2)) (q (w 0x100c155808500c6 0x1e944118d670eb6 0xe8c06e87fb1062 0x7fc41c83350fd2) (w 0x18144c0899c8807 0x1bac54d8a83076e 0x1324723841d14a6 0x38a23dfc5870b0a))))) (q (q (q (q (w 0x68c39d807f0a3a 0x1e9406c80fd034e 0x65a426c8311012 0xce44fc83090616) (w 0xfb419f884d19be 0x3743fd8833076e 0x18c3bc85590fd2 0x161474887bf111e)) (q (w 0x1e9420185390b0e 0x3743fd88311012 0x7fc19a87e91072 0x259400a84f28807) (w 0x27c42c285090a76 0x161c723841d16f2 0x29c41887a51046 0x20e440b84030e1e))) (q (q (w 0xbbc567484d83fe 0x213429c87be917f 0x20c440487a5102e 0x1fa441c80dd0ff6) (w 0x150a19ac1ff066a 0xe1a3dfc58312ee 0x3241048311024a 0x12dc51f8a61067a)) (q (w 0x2592177c0ff05de 0x123c245843100fe 0x295420b842f0ef2 0x12bc28384c91046) (w 0x2d142c38585096a 0x29c19a80ff05de 0x3741d184030e1e 0xbbe0ff88310f4a)))) (q (q (q (w 0xcd60d180d90f7d 0x5843ad8d671045 0xe1e17781ff02b2 0xe8e15b82b91c59) (w 0x100e0ff89ad1045 0x26f41ca80d910b5 0xed43bc87bf8346 0x3743fd87e90eb6)) (q (w 0x7fc1c3840302b6 0x205a1c3c2ef026a 0x37cc27f44e989d2 0x1d6c411856109d2) (w 0x1fec0aa815f0ef2 0x31405e813501ba 0xbbc0ff83870e1e 0xe5408683a289d3))) (q (q (w 0x1de40708c25137a 0x2d143f4875b076a 0x314274840302ae 0xc741c3870f017a) (w 0x4d406e81ff0ff6 0x6dc3bc40e185de 0x7fc3fd80e105df 0x13840cb40e181ba)) (q (w 0x102c2678c3883ff 0x74c31c43878982 0xe1c5a243a383a2 0x100e5118774870f) (w 0x13a632683b71a45 0x76c0f181d91711 0x213606389cc8ac3 0x160a42dc5710e91)))))) (q (q (q (q (q (w 0x31432448c58a1a 0x135c4d9492b8186 0x27365ee877492ef 0xd76401815906b9) (w 0x27e60ad8157125d 0x1fca507c58b12e1 0x12623f9c771036e 0xedc6ad44998942)) (q (w 0x28be07f8cde9433 0x28fe1db83c70e8d 0xeb24dbc007136d 0x5845b44a4584ca) (w 0x11842a64a618016 0x2a3e07f8b46950b 0x2b3e23081610aa5 0x286a572c43d085d))) (q (q (w 0x16462c881db0bf6 0x367a2fdca8512cd 0x12c44b3477b8ef6 0xf1c48a4a1b881e) (w 0x2bce5aa889a950b 0x1a0411f89250c89 0x2c6e30285f2924b 0x2cd63a68a851025)) (q (w 0x1f0a5a3c0bb01a9 0x245440f48f791ee 0x9c2814b558a86 0x37c3994b698056) (w 0x100c3b64b7f8f9a 0x20d40418de08807 0x1fda5d0c7750fa2 0x6dc3f74bb1836e)))) (q (q (q (w 0x2ec43ba4bcb8eda 0x2f561eb8d0097a7 0x245250fca1f1229 0x18142f98bdd071e) (w 0x2fae283899897d3 0x285a50fca1f1235 0x102c2bb47978f2e 0x17242014bed8812)) (q (w 0x160c33689bc97e3 0x26f62c489e88cdb 0x185400380bf0a01 0x137432389ff0d02) (w 0xedc3fb450189a2 0x2fa24f4c79717ba 0x5043cb4be988aa 0x20c12b41418782))) (q (q (w 0x2b436383990352 0xefc48886eb0166 0x356c28a845708a2 0x2a340a5896d0b92) (w 0x20a441e87750b02 0x18ac272856f17d2 0x19a451d44518ab2 0x207c22bc58114a2)) (q (w 0x1564228896d9046 0x2fee5468af088a3 0x2fea5fec2011179 0x2fee0a587690eba) (w 0x52c5fd88770ecd 0x1e5e3cb86930d22 0x145451c86891499 0x173c2c08a8d0c46))))) (q (q (q (q (w 0xeec3c387eb0fea 0x1de2344c797076e 0x186434487fb1432 0x2ff2344c4510ab2) (w 0x2a3428a89650842 0x1dcc3ae8763135e 0x150c2a0814d0ede 0x3744d984950b92)) (q (w 0x18645f686890ab2 0x17243bc414d88a2 0x15640a689b3092a 0x536228861917da) (w 0x28e434883010ce5 0x163c2d9822315e2 0x18a428a88a90d6a 0x27dc4d78623151a))) (q (q (w 0x1ffc2f5862b0ab2 0x20742e7878f1032 0x53441184510c32 0x11465f48774829b) (w 0x18642ac89e90296 0x348c32589268d13 0x17243b38771076e 0x26cc5f68559092a)) (q (w 0x1a260a6868917da 0x31523cac0bf0f29 0x341c493479786e6 0x24d42dc86448fd7) (w 0x2b7a2dcc9ff0cfa 0x25bc33e85b90b7a 0xe242bc8559038a 0x6d406f884a8b73)))) (q (q (q (w 0x114466687370fa2 0x274a2dec68106fe 0x6d42c2487786fe 0x249c43b8736924f) (w 0x19742288ccd1986 0xebc0e28a130b7a 0x15e457385590b72 0x11460a686890c32)) (q (w 0x12242da86210531 0x1a344b081fd11f6 0x17243b9801f0ec6 0x1804122861b0406) (w 0x26cc24a863b17e2 0x2eea2dcc7eb0c96 0x16e22dec37d1252 0x140420a848108ee))) (q (q (w 0xe242ac845117da 0x11460a686891a0e 0x14062ac8bcb0b09 0xdfc44245b988a2) (w 0xfe41fb876d06ee 0x2b9c75585850356 0x15e40a685b90ab2 0x249c397462188a2)) (q (w 0x7142de85e70e86 0x15e45f686210eda 0x15640a684510b72 0x11460db8584829b) (w 0x21220a6ca9f0299 0x2d0c2c145b9935e 0xb045dd45bd8a5a 0x18ee3028dae8c43)))))))) (q (q (q (q (q (q (q (w 0x13e2344c37b0fb5 0x10a44a6487788aa 0x20f44c987369253 0x2fc324494d9446) (w 0x4aa4b2c4ff167e 0xfaa4b7c0cb01ee 0x6ac6874993856a 0x232c736882a93d3)) (q (w 0x27fe1648bba9197 0x235e4be82ed11ad 0x2772509c9150fed 0x11545288a230c96) (w 0x1f5409e8ad093bb 0x286639d875b0ef2 0x12143fa88fb0f85 0xba412d87a295bf))) (q (q (w 0x6146ea83a917e3 0x34445df4bfb82ea 0x2b8653e8ae097fb 0x1d925ffc0df16e5) (w 0x2fc41d34c07836e 0x21cc5014bf18752 0x305624a84fc9817 0x9b2488c5151221)) (q (w 0x251260dc06300da 0x75a612c2170202 0x325456a805b02aa 0x30e611e809a986f) (w 0x53a603cc070fad 0xcac01f8491002e 0x36407b892f082e 0x2d0c27f89b909f6)))) (q (q (q (w 0x347a620c75d0ed2 0x141c429867508de 0x2f7454680b11882 0x11541a48a23092a) (w 0x1dd43bc876f0ec6 0x31065a184e5036e 0x1f9211ec23d11bd 0x1a92622c5591446)) (q (w 0x20a43e88ba10092 0x25842a18b730f3a 0x2c3424a84031446 0x160c2b785071366) (w 0x1a965fd83f88adf 0x288c24a89bd10ed 0x30da4b0c5590fca 0x26f6612897d0e2a))) (q (q (w 0x1fda586c15503b5 0x31042c24ba193ba 0x18ac2ac8bfb9742 0x5342bc85a502da) (w 0x31a4684823c9883 0x6142c88a95128e 0x17140bf83d307aa 0x31046128c370b86)) (q (w 0x5342bc89610c3a 0x5b43158bfa847b 0x253c2bb8411137a 0x5342ac8961047a) (w 0xe4099423d8af2 0x150a4b0c3810b23 0x75c1d249bd826a 0x2b845fdc87302aa))))) (q (q (q (q (w 0x21dc3f24ae194fa 0xea40ac88729883 0xe045df4c47874a 0x9b4457863d0d06) (w 0x13fc4f78c6910c6 0x21cc6a581d68c7b 0x30dc623863d04be 0x310427d85bb1372)) (q (w 0x5342bc861d0b12 0x2dec751463d847a 0x2c360ac8b0c96f7 0x2552623c50716f5) (w 0x9b413f81e5007a 0x2c17880890756 0x27bc2ac8b0d188e 0x169429284830a5a))) (q (q (w 0x311e0ba809c92ab 0x291c282802116f6 0x120c4aa80070856 0x141c2968525108a) (w 0x16945f689ef0c7a 0x8f430e85891882 0x18f62ac814d0af2 0x1dd44aac9270e6d)) (q (w 0x22bc0ed49ef92e2 0x8462383a696f7 0x27ba625ca2916d2 0x14b44de83ab048a) (w 0x11ec2418b7b1896 0x12dc26886410aee 0x1624620863d092a 0x15640a68579047a)))) (q (q (q (w 0x18f623d8e368757 0x25565ee89551399 0x2efc5fe800b1405 0x27be02b8238939b) (w 0x76c2bb83ad08f6 0x273425b84d10c82 0x25842c4814d1882 0x32fc107833696f7)) (q (w 0x16246208b7b05da 0x141c2de4b7b829a 0x62c0c6817f16f6 0xf541e98c69030a) (w 0x15e42c48c410756 0x187411e8559029a 0x291c42282388b7b 0x1450186411372))) (q (q (w 0x6341ea81850b7a 0x169462083ab02fe 0x18742bc814d0b12 0xeae15a891a8473) (w 0x16f63f287d70406 0x2fea501cc25186d 0x18fc4924b7b82b2 0x2b645fdcbbf124b)) (q (w 0xea4439825f198a 0x10445bd8b25074e 0xe9a56cc5bd165a 0x3ec0108c47124a) (w 0x2b644dc8a2916d2 0x280c2de848308f6 0x25845fd49258b7a 0x344f7800b075a)))))) (q (q (q (q (q (w 0x25861ea8b2d1816 0x25846058abf0019 0x172a4b0c3d5165a 0x10ac0048ac30bc2) (w 0xf540c28961000a 0x1044492817f0316 0x16f4596848308f6 0x24965bd8c0a8b7b)) (q (w 0x253c2bb8a9f0b79 0x53411e861d0472 0x379c3d942398af2 0x1fbc40f86050c3a) (w 0x27743f242398472 0x97c465800c847b 0x2dec60583a911ca 0xf441fc83f7046e))) (q (q (w 0xdec16486b68b7b 0x14da4b0c9cd0f67 0x19044b084d70f66 0x25324b0c3d1074e) (w 0x12542de81ab0386 0x15644b0894f130a 0x16f61e88c3716f6 0x15642de88cb1989)) (q (w 0xba449283a904be 0x8f41e88b7b074e 0x15640a68bed0c3a 0x14da2dec5790472) (w 0x26e428284d701f6 0x12542ac89bc9197 0x25865f6842b1196 0xfe46e781c30709)))) (q (q (q (w 0x9b417481e504fe 0xf444b083a9074e 0x53411e8c25000a 0x8e42bc861d0ab2) (w 0x8f62ac896d0b7a 0x9fe48a83af1aed 0x9fc1018e750919 0x3a8a13fc7e508aa)) (q (w 0xe9c02882e9038a 0x2dec49283a9164a 0xea2028cc1d07a2 0xfe44aa81351386) (w 0x15640288005038a 0x1874028cc1d07a2 0x1db213fc55904fe 0x1f7460e872f124e))) (q (q (w 0x156411c823d04fe 0x275a11cc579029a 0x253211ec1c1010e 0x284a11ec23d1686) (w 0x2b841d7840308a2 0x12546228559047a 0x11ec0a68579130a 0x16544a785770906)) (q (w 0x6dc2b7423d8472 0x235c10184031742 0x12546228559047a 0x8e42ca894f130a) (w 0x1ada11ecbed029a 0x6ac4a6427f86f6 0xba45c0827f1d46 0x150c09a83a717e2))))) (q (q (q (q (w 0x23ec3e8438587a2 0x9145118083106a 0x80c2a181350752 0xf441c288d70806) (w 0x15dc2088483047a 0x15e40a68559188a 0x253c4c284b7092a 0x15644b682390b2a)) (q (w 0x1f942ac89dc847b 0x15be13281d6870b 0x16f64d9863f0fd5 0x100c5118bb11359) (w 0x2fb44df89b3092a 0x1a92201c5590472 0xf445708c7b16ea 0x15dc208840300a2))) (q (q (w 0x15e40a68385165a 0x8f411c8595129e 0x28ec2e88a5a80a3 0x181440c87ff0b02) (w 0x18ac2ac857708de 0x207440f8667129e 0x8e42ca823d00a2 0x1f5c228876480a3)) (q (w 0x8f630d80508473 0x18643f182b515b9 0x80c3f480510fae 0x25da1c2c14d047a) (w 0xabc6ab440389a2 0x160456e82f70a2a 0x2a34201857708de 0x18643f1801f0f82)))) (q (q (q (w 0x8f4101838517da 0x1e0c3ef87d90fd2 0xe16028814d0ab2 0xc9c0fe8cd70ee5) (w 0x2c0c4dd463f8652 0x18fe57d863f0e4a 0x1fd43e188f7121d 0x17f45c4463f8c7e)) (q (w 0x1a961d383ad07a6 0x6c05481cd029d 0x26120a7c329064e 0x150c1d284950bfa) (w 0x1564352813502fe 0x33740cd8e2e8fb3 0x5b41948327029e 0x30440c0812e829f))) (q (q (w 0x33d401b814f067e 0x9a413089b1198a 0x150c30083ff0092 0x26cc24a86410a82) (w 0x26fc17482cd0ab2 0x156410182cd0c7e 0x53e2288762825f 0x100c0a7812f0fb1)) (q (w 0x1bd42d9412f8ab2 0x2b7c2e781fd048a 0x4bc3fa87fb0f86 0x15dc24084770406) (w 0xe142bc814d0806 0x8f4028861917da 0x9427b8128825f 0x191c465853710f2))))))) (q (q (q (q (q (q (w 0x2dec2a184951366 0xe9c09a817502f6 0x9620183d10ab2 0x220a7c1c5127d) (w 0x26941fc837b058e 0xba4439814f0386 0x2fb41e88a7f004a 0xe1409780510c32)) (q (w 0x104c2bb40258af2 0x5fc64a412f8822 0x100c46b86a50bfa 0x14430c8bed0af2) (w 0x8f4097802505da 0x156411c4025870a 0x192c427412f829a 0x26cc3f585bd092a))) (q (q (w 0x4bc0128559137e 0x4be0288bed0c32 0xebc1fb837f1d45 0x19742a18691026a) (w 0x1fac24a84b70c96 0x161428381ab1366 0x120c2bc85590b02 0x2fb430c84030aee)) (q (w 0x96028812f004a 0x1402028c61b0405 0x35c4741412f804a 0x1cbc649823506f6) (w 0x4bc3b6816d124e 0x5343ee85790ab2 0x44c0c74025804a 0x5365ed8774825f)))) (q (q (q (w 0x53e56a805b1929 0x944d9840317c1 0x333c3bd876282eb 0x60620e84f282f7) (w 0x8d63aa83c10fc5 0x8e60d1884b19a9 0x26da11ec25b0f19 0x96c1484385804e)) (q (w 0x104e03181908823 0x114628b851d0dd5 0x33a4241c61d0405 0xd9c601868089ef) (w 0x161423986268a03 0x145e041877688e7 0xce427f830d18e5 0x15de23a84928a6f))) (q (q (w 0x179a2dec5591229 0x36c35045fd96c6 0x349c02486a08c7f 0x323a352c585091a) (w 0x6dc3bb46f582ba 0x131405886e08ef7 0x1f6611282988dc3 0x11c00d82251699)) (q (w 0x69414e829b0152 0x26023ffc301034e 0x213e69386a31416 0x232e00389a31689) (w 0xfba46bc22d0bb9 0x1a0a3ffc3f10ffe 0xec41f545378a6e 0x1a7c0ee8341121f))))) (q (q (q (q (w 0x7d40fd8247049a 0x1602492c29d0536 0x24344fe49278a1a 0x24361ec83d702fa) (w 0x3644a6c0830351 0xfea4aac1350eee 0x1fe4372809b0232 0x274c16489fc8dcb)) (q (w 0x44408980d10136 0x1b944aa87bc92c3 0x1b9639c806300aa 0x4cc4aac37513f9) (w 0x66442282c70592 0x20bc4b0809d0136 0xbe467e831a92db 0x141c4e8882102ba))) (q (q (w 0x27f41ba8c270266 0x1bc036890d0592 0x25524bbc75902ee 0x25dc1f9895586f6) (w 0x84486896d00da 0x1b94381802701f2 0x1d6439c87f9017a 0x24364e888208dcb)) (q (w 0x14cc267896d8aa2 0x4cc2838ab10882 0x20bc01080fb0146 0x304283896c92ef) (w 0x25dc01c87030266 0xf5c0c3818d13fa 0x2554037806307e6 0x20c378496d80da)))) (q (q (q (w 0xbe45a98c1b0bd6 0x205432f831b017e 0x277c28384d710a6 0xf5c6138c23003e) (w 0x24c3de89fd01a2 0x25b415582c50592 0x20bc036806f12aa 0x384226bc7590eee)) (q (w 0xf641eb89fd0592 0x1d6426b8961031e 0x644422813289af 0x20ec31d88208cbf) (w 0x185c3de85970aa6 0x1c0c042805700b2 0x29432f80b5062a 0x6a205ac027105e))) (q (q (w 0x154441086178296 0x1340c687030182 0xf5c4fe8039016a 0x36444083f30fce) (w 0x1364aa802700ea 0xb244fe80d115c5 0x274a026c04d011a 0x13403683d9025e)) (q (w 0x1ce43ac86e509ae 0x6ac3bb81b50362 0x2052026c77b0ff2 0x11ec20a887f124e) (w 0x137c090883f014a 0x6540c7837f0ab2 0xb1c03683d913a6 0x2b4c48640b5905e)))))) (q (q (q (q (q (w 0x294283844110ba 0x27f416480390262 0x255441780d301a2 0xe4754412f816a) (w 0x25540978129031e 0x2c9c4fe412f816a 0x2554068818709af 0x24c57f89fc8dcb)) (q (w 0x4bc37281290072 0x6c43ac80b512aa 0x1dec3fc81ab0eee 0x24c09440b5809a) (w 0x4be0be817707e6 0x141c4fe83d71411 0x2554094812d0072 0x5e406884d68dcb))) (q (q (w 0x4be4aa812f0dca 0x135e09588450149 0x6c43ac8c93025d 0x1343bd87f90356) (w 0x1dda026c777016a 0x13405ac739036a 0x4be04a8198809b 0x165a372c5d9194d)) (q (w 0x48c05246f188fa 0x1d6603787038322 0xe6201ec4490079 0x9e4351477b849e) (w 0x243656d87ee905f 0x258617580bd0759 0xce22dec3af0b79 0x162c41e496d86ca)))) (q (q (q (w 0xe041bc8cc492ef 0x26065cb8ab686f3 0x17e136805f14c1 0x19f247bcafb11ed) (w 0x2f8425d49a3980a 0x17e02f826a8977 0x1f72135c49d09e5 0x50211cc8e70472)) (q (w 0x116c70341418ace 0x10642b285630a8e 0x115438c8a23083e 0x168c2ce863291cf) (w 0x73c0e985f49363 0x26c41fe88e6936f 0x11544db849d0e32 0x6a424484f291cf))) (q (q (w 0xf446bb49b18a8e 0x224c6a38d3c9377 0xdec0dc872c939b 0x6c43a641b98e9a) (w 0x1cb23dbc7b70ed6 0xf341fb8375170a 0x6e24ebc7b70356 0xb241fc83fb07a2)) (q (w 0x1edc73889d70f1a 0x1ec20dccd1b0356 0x223c4748d7b003e 0x6e46d281288f6f) (w 0x1fb43c680371b7e 0xf441ea83d302f2 0x4d43b581b9075e 0x141c4cb49d79a8e))))) (q (q (q (q (w 0x1dac0dc8dbe93bb 0x6e44ee49ef826a 0x1a7403c8a5893bb 0x20341f68b09078a) (w 0x205c0dc87fd0f16 0x8843e3833f0702 0x4d43b581a50346 0x277409849fd8372)) (q (w 0x351c01b87ed13fa 0x1edc0ae880b13de 0x1e3201bc7b70f66 0x27be06881771c9e) (w 0x1edc0ae89dd1015 0x3644f7812a93fb 0x6e40d281a300ea 0xdc3b589fd026a))) (q (q (w 0x27be3db8d47006a 0x6e46df8aab0261 0x27746a38035026a 0x1edc0ae880b0ed6) (w 0x104469749dd8fda 0xaac06881770f1a 0x27f46df812a82ef 0x1fb44f789dd02ee)) (q (w 0x275c09a876b0372 0x1edc6a38035006e 0x324c6b8878c82ef 0x390a01bc03702ee) (w 0x70401b417787aa 0x6e46dd812a8823 0x205a3dbc0750ed6 0xe043d889d79c5e)))) (q (q (q (w 0x42c0ef8131010a 0x1ecc3f687c70372 0xe43db80cb11d2 0xe044eb47b78382) (w 0x21c01387b10262 0x7043e381b90f6e 0x23a43d987ed0072 0x275e0dc85868f6f)) (q (w 0x6423dbc7b70a0e 0x1a1444f49dd8196 0x227e3f681b910ca 0xfb41d78d6b0325) (w 0x7040dc8133067e 0x23a43d987ed0072 0x10464eb85070822 0x77c20a84390065))) (q (q (w 0x8c404d806300de 0xe40e08113046e 0x250a4f7c0cb01a6 0x250e04d824300de) (w 0xb0c11d889f0f61 0x4c4085802d1286 0x1ecc0e0880f13de 0x141c3db803911d2)) (q (w 0x104406580d313ae 0x1054017844c805b 0x18c037813103be 0x28c04e82370476) (w 0x104406980cb005a 0x203c3db89d70a0e 0x308a016c0390382 0x6e4472819317d6))))))))) (q (q (q (q (q (q (q (q (w 0xbd406888e902ee 0x70440783a717e2 0x1c474802d02ee 0xbe0e08037006a) (w 0x29f41d489cd0479 0x5dc0e08037005e 0x224a017c8e9005a 0x1b40c780cb1c1a)) (q (w 0xdc474802d02ee 0x18c4e6423d8382 0xdc3c680d1031e 0x23a401681770382) (w 0x6e45b9423d847a 0xbc06c87b10ed6 0x1b46b58194805f 0x7040dc80d10f1a))) (q (q (w 0x64c5f5812a8823 0x8f401a802f0822 0x23a401681770372 0xea2016c1c1006e) (w 0xb4396402f87a2 0x79c0f582ca806f 0x8f61bb8e5282ef 0xb2e1e683cf0f19)) (q (w 0x1d32208c37d1935 0xfc41e38347006e 0xde3e381b907de 0x87a226c17b0651) (w 0xb2c1fb421f8052 0x30d2165c3fb0592 0x6e447482cb038a 0x1fb415a80368597)))) (q (q (q (w 0xbd201bc7b10596 0x71c73840c7818e 0x1ece1ba8d6c8597 0x1ede0dc8ddb0ed5) (w 0xdc3d982cb11d1 0xcfc1c187b10f6e 0xde0dc87b1006e 0x71c68742cb8c36)) (q (w 0x6e40d1817b1ab2 0xb2c40988e9006e 0x11321c1c1350ed6 0xb041fa833f0f66) (w 0xb3440787c717e2 0xe0c1d4825b074e 0x2042226c8e9006e 0x18142f8858b0c3a))) (q (q (w 0xea4122844d102a 0x204c47480370706 0x356440943838596 0xb2e47483830596) (w 0xe0e3a685711669 0x1614427851d0b0d 0x1cb44fd82b9056e 0x20341c18605005a)) (q (w 0x1f1c0dc87fd0f16 0x35942f582cb0fda 0x113c246402d806e 0xb2e22a85f2806f) (w 0x6940d380eb0271 0x152406284bc8707 0x141c4d0444d89a2 0x152622f8c84897b))))) (q (q (q (q (w 0x1baa396c9a90fe9 0xbd23a6c5090a16 0x1a4a3c5c4b50966 0x6bc3d34693876e) (w 0x1ec61558bc28f4f 0x1ece3f483490fad 0x6be3fd81af0eb5 0xe623dbc7150aa1)) (q (w 0xad414c439985ae 0x1ff622385e68f8f 0x13c427984c30951 0x1a3c2668658901f) (w 0x692408c3b70d26 0xd041a283b319da 0x69c1f883ef01d6 0xe541d8869c902b))) (q (q (w 0x3712427c1a114b2 0x213c0d183291a0a 0x1e403f884f9182 0xfc440a83b3068a) (w 0x11d453b481587de 0x57c5028ba89127 0x7045eb489f8016 0x4b4224891e91d3)) (q (w 0x5540c7491f8252 0x26604c812e939b 0x155a097c1c70149 0x27a47ac55311ea) (w 0x38ca225c44b1802 0x2bac2f3840b088e 0x1cd24ebc2e105da 0xfea4f7c773036a)))) (q (q (q (w 0x27f60d58b431922 0x1a02501cdd71bb1 0x282663984bf099e 0x1dac39e850f1341) (w 0x27f406c81a30e3a 0x154409a8bdf11a6 0xbb417582e11412 0x2cec07c81011406)) (q (w 0x30bc27749a18662 0x377c3f64a038b06 0x173431482b50e52 0x234c4fe8587182e) (w 0xcc459d810101f2 0x173451d879e9413 0x186c2c28587182e 0x234c4fe8a090406))) (q (q (w 0x2cec08080f90662 0xe6c1fa49a19342 0x234c5138b810552 0xccc59d8c3b1342) (w 0x268617582e10662 0x1ca135c41d04d5 0x24343f6407388f2 0x1bc623a86f0921b)) (q (w 0x4162928ab10209 0x32aa504c159191d 0x13ba0ffcdd703fe 0x275a45cc99f1172) (w 0xccc30e82a90586 0x2144d082650662 0x134c26043339342 0xcce19982029427)))))) (q (q (q (q (q (w 0x63c06981151c65 0x27f4401815900c6 0x234c4d081ab07ee 0x13d44f649fd8662) (w 0x15646eb8dc289eb 0x352514c33113fa 0x654340811f09b6 0xb8417581ff032e)) (q (w 0xa4c2f0861e823f 0xb841988aeb0666 0x584762419785da 0x47a0ffc25f0752) (w 0x1e8c0ff815900d2 0x26841708a29032e 0x1a64fe833111a6 0x2f1c30c8be713ad))) (q (q (w 0x15402e804f0b2e 0x2bac03482690752 0xcc44d082e105da 0x15e427a8a6080d3) (w 0x165c30f85e11412 0x19fc08284770902 0x234c0028abb0d02 0x4146398680823f)) (q (w 0x234c0028acf0aa2 0x2b5c5098680820b 0x200c4d58060832f 0x2afc3d183cf0516) (w 0x36423388410c3e 0x41434285cd11a6 0x1a41ce839b023e 0xb844d083330526)))) (q (q (q (w 0x32ac20782ed05d6 0xf7a0ffc3310d02 0x18644eb81e5003e 0xb84199806903fe) (w 0x118c2cb41ff8662 0x141c40185828517 0x47c0828baf03fe 0xa4c034839d0736)) (q (w 0xbb417589a10666 0xccc00f82e10662 0x7fe5f28584803f 0x1bc424944db96e6) (w 0x6ac03180a50c3e 0x1784120823b09b6 0x7c6478aeb0bc6 0x234c06c82e1020a))) (q (q (w 0x1a41cd839d023e 0xcc44d083330526 0x104a00fc2ed05d6 0x1a60d5880302b2) (w 0x15da082c0830ee5 0x6ac04d411f8886 0xcec65a891c8477 0xb8417687a306e2)) (q (w 0xb944b642eb803e 0xcce286899e8663 0x199c1b68b5b1bd5 0xdc41078a94873b) (w 0x8c44728cc4841f 0x13d621a862289b7 0x276a2bbc1350321 0x360411e8cf3088e))))) (q (q (q (q (w 0x24e4637457985ca 0xbac19b82090426 0xdb44698a2718e2 0x17044ed42eb81ba) (w 0x7e00f833a8bc3 0x3aba49cc36d19e6 0xa04431496d8052 0x31a445549a192c2)) (q (w 0xbb44a3828109b6 0x75a26dc30f0462 0x256a455cc9510c6 0x258406089a11a26) (w 0x136c56a49618016 0x136e1768339067a 0x24ac2cc85c51259 0x1c4b0833d09b6))) (q (q (w 0x2dc43fc433d85da 0xcda2e2c7f70fea 0x8341b8801f803e 0x23c64788130841b) (w 0x2d2425980230b29 0xb241bd83f28047 0xd944ae492d838e 0x25860038a8e92bb)) (q (w 0x24a2455c14f1155 0x341c51a49298812 0x100e20584029343 0x1b824d5c1cf1531) (w 0x7043ac46e18802 0x100620084988eb3 0x38224ccd071241 0x103449449218cce)))) (q (q (q (w 0x232e07f88ca881b 0x22494c52d1901 0x29124ebc37b06ea 0x240c3b149db82c2) (w 0x60607781809207 0x2d024fec20b03a9 0x4d468b4a09877e 0x3722a0c5470a82)) (q (w 0x10f42f0439d873a 0x14043fe867e887b 0xdb43868369061a 0x24e46798a270c3a) (w 0x2e1c550436981ba 0x2d6c61d8a3316ea 0x15e449c836d0cce 0x374513861d06d2))) (q (q (w 0x33cc19d80bf1bd2 0x354a1b4c0dd06da 0x1c12280c0dd06da 0x225c0d585011546) (w 0x15e41ce82bd18e2 0x84c10480dd06da 0x289c30e859506d2 0x236c18b8c08857b)) (q (w 0x18741b68bc9057a 0x186c513836901ba 0x226445b42bd944e 0x1104422885d0a6a) (w 0x112c5f9803d013e 0xe7432d82a500ca 0x2f2410483170e1a 0xbac002866716b6))))))) (q (q (q (q (q (q (w 0x71455082bd010a 0xdb416283fb038e 0x9741ee403d81ba 0x71401e8d750552) (w 0xb140428aa107f6 0xbac15e80dd06da 0x119a01ec8c7144e 0x1e54323406588ea)) (q (w 0x9761a383ec81bb 0xaf639780df0f91 0x5ac0b3804f0331 0x59e7268192809f) (w 0x2272175c1c70259 0x52c62643478386 0x6ac5dd8b4286d3 0x12dc178864886db))) (q (q (w 0x112e02a816a873b 0xb7a233c19d0919 0x654401450185fa 0xbbc3fd45358356) (w 0x178648187788af3 0x1de233fc7b30f81 0x1992382c77318fa 0xd044ce470d89b2)) (q (w 0x1ece1a4888c8f2b 0x3dc3be47fd9046 0x22de429896e912f 0x64a064c0f70191) (w 0xd541f8404f809e 0x154c5b5855686ab 0x14841a9835a918f 0x1e6c69143538a32)))) (q (q (q (w 0x1dca1adc5150a36 0xb228cc7cf01de 0x29ea290c88f007a 0x273c10c479b88ca) (w 0x76c32442198cba 0x13fc2a88b3d017a 0x226425989b908ca 0x11c41ff8a9a911f)) (q (w 0x107428c48db8916 0x349a276c4ef09da 0x9cc4d54903886e 0xe541c980471273) (w 0x53c1368c949357 0x289e2e787729427 0x28a615f82c31715 0x19da519cc891259))) (q (q (w 0x15b42bf899d1a6e 0x195c32a891507d6 0x1d743b48775146e 0x1de430d87670ede) (w 0x1dca32ac33f0702 0x1dac283899f0c3a 0x1df444b813301b2 0x200c06580390caa)) (q (w 0x4ca32bc1ab1466 0x11fc24981870882 0x195c5e080a30136 0x200c01c83af0caa) (w 0x195e0d58a291466 0x21c1ae82a70751 0xf9c48d435d9466 0x27f21f3c7670caa))))) (q (q (q (q (w 0xf9c09989430196 0x18c249840b0882 0xd74051809b08fe 0x200c32b861b0eea) (w 0x28a451980390ee2 0xfe45a1435d8356 0xf4474443e78356 0x2d0a1f3c3e71686)) (q (w 0x2e2a1f3c3e7058a 0x28cc1fc83cd079e 0x79c1ae440b858a 0x102c401435d87ce) (w 0x246a249c1ab07ce 0x4a406c832907d2 0xc1c3b186f3006a 0x6ac16682e105ce))) (q (q (w 0x1dd2170c0d10ece 0x9140ae876d0596 0x2ef417083a5074e 0x186c3ba81ab0816) (w 0x124c1ae8e4114fa 0x327430942e187ce 0x96c03682911662 0x29f41708a291716)) (q (w 0xd74720861b0356 0x32c4e642e18926 0xf9e01a868686bb 0x2fc17c440b810e) (w 0x140c2e0833a8927 0x1fea2e0c0fd06e6 0x26a232ac7f515ba 0x4aa32bc41d0b16)))) (q (q (q (w 0x121a4a1c1310622 0x386c3e449a980b2 0x202c32b881c939b 0x34b2405c823103e) (w 0x142c2b549fd86e6 0x92519c58510aa 0x1c5d34a359232 0x2c3c6cd869c948b)) (q (w 0x23ea52dc341068a 0x33aa530c24d00f6 0x164c4954a7781d2 0x12b429384fe94f7) (w 0x1f942c587e294fb 0x2a3e5d987d094ff 0x96254cc24f10c1 0x12cc5234a9b8d8a))) (q (q (w 0x2aae1e68e3e9543 0x249a55fc3cd163d 0x15c45424ac38abe 0x20b462e880c950b) (w 0x20362d1859d1032 0x1de2382c8ed0e09 0x212256ac73b0366 0xbbe17782b515ba)) (q (w 0x389a56cc0071859 0x12040ca4adf86ca 0x136a038c0710522 0x256c6b480c50182) (w 0xb3434b429185da 0x119e233854495c3 0x2b8e04182b50ffd 0x2bae2b485150b01)))))) (q (q (q (q (q (w 0x18345788d450ce9 0xebc0a78a3e95e3 0x2bfe76389b895f7 0x365a581c507135d) (w 0x19bc2e34b0f8dd2 0x19be1a883570b8f 0x351258fc4950d2d 0x2bac6938b0514ca)) (q (w 0x19c42ec83430b02 0x189c180882e94cb 0xbf46cb482f8d1e 0x20bc302860d160a) (w 0x8b42ec8d271a3a 0x1cfc3a888570ce2 0x2c9e2b4864d0e96 0x2cd601e8d450e89))) (q (q (w 0x293441787490c1a 0x2c9c28d8d270cde 0x19343a5873f0ea2 0x2cd43a4482f8ad2) (w 0x1d443a38a3f077e 0x257c3ad4a3f8e7e 0xca405684a4964f 0xf417f87450d2e)) (q (w 0x282c13c87490d46 0x29b42c68a371236 0x1be43398c7d0bb6 0x349c68e88a90e0e) (w 0x20bc593850d0a36 0x1d442af85690ada 0x1d6c326874b0e7e 0x2c1417f8d968df3)))) (q (q (q (w 0x19343398c7d0bb6 0xe241e5482f8c1a 0x20bc3378301147e 0x182c37586e90dba) (w 0x1d4445a8a4b0c1a 0x1934528874b0e7e 0x1be43ad85150a36 0x34ca1e5c6f90b02)) (q (w 0x93c43688611b32 0x366447d81f08dbb 0xacc34e81dd0d6a 0x93c68586dd055e) (w 0x2b1c38a86468dbb 0x37606e86828df3 0x1cfe1eb83d9001d 0x73c0e989710f39))) (q (q (w 0x204638988108e97 0x17c44e2899d0c5a 0xedc51b860516de 0x20464ce88108c5b) (w 0x22341ca819b0651 0x20be1db8341059e 0x13c22f6c5ed0915 0x129434f848f002a)) (q (w 0x18e427c853b0162 0x1bac21a84370bda 0x133441888090f4a 0x181434983b7146e) (w 0x133637f87e904a6 0x1014533858b0bb9 0x20444ce8693099a 0xadc0ee87e90c0a))))) (q (q (q (q (w 0x28ec41882b90f4a 0x18b440882d71212 0xedc41887a51236 0x10163f4883d0c0a) (w 0x1fa4202882f0ef1 0x12c53586ae880b 0x7c42f885ef039e 0x1b2436686b50d82)) (q (w 0x8ac2cf85cf0576 0x181448d8a3b04f2 0xaee6aa85868097 0x13363518a0b1621) (w 0x25541fb85f7154d 0x1f4a29dc1c71ce2 0x1ddc39c803d110e 0x145c29d80b50a76))) (q (q (w 0x5744f240b58f7a 0xca41d78a208a2f 0x11c421988a88a77 0x12342c2867b0992) (w 0x69468280830b0e 0x20c02681a701d6 0x20b440387a10eee 0x2d43f3803d0fa6)) (q (w 0x1a2c6f340b58f7a 0x382c22885868bdb 0xd5615883548c5b 0x1a2e2ac8a910919) (w 0x1ad60d180ad0a8d 0x20b440387a115c5 0x2d43fc804d0f7a 0x1ad60a286b4816b)))) (q (q (q (w 0x154a364c1c10e05 0x155a366c44f1ad6 0x1dda01bce17006e 0x11d404f40b5816a) (w 0xce204fc46b08f2 0x39c4d8446b86e6 0x37442c3449f893e 0x1ce602689ac8e07)) (q (w 0x28da31fc63f08a1 0x1dde4ce8a0b12fe 0x250420784d31855 0x156428380b50cfa) (w 0x161c2e687391042 0x13441d8a3b0b0a 0x19a40258a3689a7 0x349c3bb84d3107e))) (q (q (w 0x28ec48d84370456 0x20b440387a11076 0x16142c380b50526 0x186c05a404b809a) (w 0x854490404b8096 0x18743d6404d8426 0x16f41d440b5807a 0x17c422782450aa6)) (q (w 0x2a0210ac60509f2 0x12c32584d38966 0x19f61e088b48b7b 0x1cba39cc58b10ed) (w 0x125c245413d827a 0x10744cf84f30a16 0x1e860578638892f 0x1eb62ad855d1151)))))))) (q (q (q (q (q (q (q (w 0x35823dec55d0b01 0xb5436e47d3849e 0xb563e982d7059e 0x221236ecb490095) (w 0xfdc1fc83130592 0x13645df47e78356 0x1c7226cc4b3156a 0x1fe60de87290fce)) (q (w 0x3a5c4e084d90cc1 0x1fe41ec83d71982 0x13660de8729007a 0xf5c330ce971981) (w 0x13643f383d90e2a 0x13660de87290e3a 0x12cc32389bf17f9 0x23423f3c559007a))) (q (q (w 0x124e24982f9096a 0x328418d80d91b05 0x15d439984b5019e 0x33c5458bbe819f) (w 0x15cc39382d70926 0x1c942ac89bf0096 0xb345458bfc819f 0x26fc067815d074e)) (q (w 0x1cec3f3804b0c9a 0x2cba067c559007a 0x19cc2bf8515160a 0x2884249c64d12be) (w 0x12c0d5872b0e3e 0x24d2395c1bd0e52 0x12cc55a864717be 0xf439d80cf0e56)))) (q (q (q (w 0x6f439481ab09b2 0x1ca40d58d0105f6 0x22141fc40cf837a 0x33c49f81ab1d2e) (w 0x1ca40d5871d007a 0x2fc65040cf837a 0x134c32386f90aea 0x30ba269c3af0966)) (q (w 0x242445a8637026a 0x134c025864d05ae 0x1c9c6608e970e76 0xebc1e883d907ae) (w 0x1c9439984d9019e 0x3a240de8729007a 0x36427e867a819f 0x16040d484950a0e))) (q (q (w 0x52c38e80830a86 0x134e38e80cf0e5e 0x242426ccd5b0095 0x1c740a589e9075e) (w 0xf439280cf0e5e 0x6f639181bd0e52 0x1cbc0de855f09a5 0x192402541bd819e)) (q (w 0x12542c4863109a7 0xee4169839489fb 0x185e04186168773 0x208a318c03d1841) (w 0x1eda324c83d174a 0x13ea37ccc7f0f16 0x1eb4511472395fa 0x106c34a8723092a))))) (q (q (q (q (w 0x19245d1807f082e 0x20e43d288311012 0x208c41e84550d6a 0x19262cc86f90c36) (w 0x1be641e875f1045 0x2614391c49509e5 0x3bc20e86f912a2 0xeb441c8649102e)) (q (w 0xea44a387d5162e 0x1de430d8599007e 0x15e43448a928c93 0xf443ad46f98356) (w 0x1cec56a81ad0ff6 0xea432487790df2 0x19265e28a92835b 0x284237ccd7f034d))) (q (q (w 0x3bc40b87b10062 0xfbc15586f901b2 0xb343ea8779075e 0xc64a383a9075a) (w 0x6bc1ea8bc51891 0xea458b87fb0062 0x21cc1d486490ef2 0x20f2018c3ad035a)) (q (w 0x12c41187390c36 0x13e20d6c0311072 0x18e424a89151ca2 0x6b430d883d0b16) (w 0x20e416683a9075e 0xc61d680310096 0x12a0d6cac90095 0x1ac43fb41af948a)))) (q (q (q (w 0xe5451285428c93 0x119e22a84668df3 0x6ac73f889d1d11 0x1e2e1628ab28e57) (w 0xcb23d8c91b0fc9 0x1a323dbc1d1039a 0x127a2b2c5650c16 0x28b4246449f828a)) (q (w 0x1f9e041867b0d1b 0x26aa3fcc3d318d1 0x201e11482d70682 0xcb2404c085131d) (w 0x205e1cc82d7052e 0x862410c0831715 0xddc5db42198b26 0x377416b89b4905b))) (q (q (w 0x20b4041873d1cea 0x18a2417cbd5007a 0x91c5af81dd045a 0x1a7c1e08393052e) (w 0x1d7439e882f027e 0x204041876f0ed2 0x39d416b8bd500f6 0xf46ee82fb105a)) (q (w 0x7140d58dc8827f 0x4fe155813f0106 0x12a14bcbf90ef1 0xb9402544b38966) (w 0xba6174804a85cb 0x12a32ec65d0095 0x191c02546458c8a 0x164e2c9804a8c8f)))))) (q (q (q (q (q (w 0x12a3b4c8730095 0x18ac17a46418c82 0x130631584c085eb 0x12a256c4ad0095) (w 0x18ac25f44b18962 0x12e625c804a897f 0xbe225bc4b70095 0xbb402542f98c56)) (q (w 0x196e32d804a85db 0x12a178c2f10095 0x2464025482f914a 0x20fe4ad804a9077) (w 0x12a439c9850095 0x251402548779322 0x22763158a54910f 0x12a452c94f0095))) (q (q (w 0x226c0254919940e 0x24d653c804a9137 0x12a49fcb1d0095 0x2d3c0254941956a) (w 0x253e3158b56928b 0x2a924a8cb4b0095 0x18ac24c49558c56 0x256e596804a8933)) (q (w 0x12a084c62b0211 0x18ac4d0497f9656 0x263e3158aba930b 0x12a4c8c62b1719) (w 0x2e4c02549a1964a 0x26d65cd804a9363 0x12a4f4cb890095 0x31fc0254a079902)))) (q (q (q (w 0x28863158c629423 0x3192512cc970095 0x25f40254a2d8c56 0x28fe64a804a92fb) (w 0x12a522ca950095 0x18ac4334917922e 0x295659f804a90cf 0x12a50bca170095)) (q (w 0x169c0254a6b959a 0x29b6671804a8b4f 0x165a53cccdf0095 0x273c02545978c56) (w 0x2a066b4804a939f 0x12a48ec62b1239 0x217c0254a919aa2 0x2a4e715804a90bf))) (q (q (w 0x12a54ac62b1d41 0x18ac1c248bf917e 0x15862b0804a870b 0x12a1c3c62b070d) (w 0x28bc025471b8e36 0x24ae495804a945f 0x12a012c0250095 0x286c025496592ca)) (q (w 0x226644c804a9437 0x12a0a7c14f0095 0x2fc40254aa5986e 0x2ad6579804a954f) (w 0x36820a0c1410095 0x251c0254abb8c56 0x17e315805e928f 0x14da4cac62b1329))))) (q (q (q (q (w 0x39ac02545378c56 0x260631589809593 0x12ea55bc62b156d 0x360402544bb8c56) (w 0x2b563158c72959b 0x22e211ec23d0095 0x83c02548b98c56 0x2b8e3158cfc841f)) (q (w 0x17120cbc62b032d 0x136c02545c58c56 0x22ae455804a89b7 0xa2a378c62b0de1) (w 0x18ac527428b8c56 0x2b5e3158ad6949f 0x12a011c0230095 0xcf402549299252))) (q (q (w 0x25b64b6804a867b 0x12a456c8ad0095 0x18ac4634a6994d2 0x223e447804a918f) (w 0x12a51aca350095 0x1e6c0254a139426 0xe761ce804a8f37 0x12a579cafb0095)) (q (w 0x2afc0254aab9556 0x29ee53d804a957f 0x2b62406c62b1019 0x3740254ad98c56) (w 0x297e52f804a81bb 0x12a2bdc57b0095 0x18ac4b44a7d94fa 0x31e31580c692d3)))) (q (q (q (w 0x12a315caff0095 0x2a8402542918522 0x25ce4b9804a9543 0x12a57dce3b0095) (w 0x86402543318662 0x8660e088c88097 0x1a0a464c4b31751 0xafc00646838a0e)) (q (w 0x162c2f84aff8586 0xb2c66585f09623 0x1f945f787e28597 0x35bc1828636963b) (w 0x5ac0ca430585a6 0x399c3e04b25816e 0x1f0a593c7e50fc6 0x2cae3fa87f71cce))) (q (q (w 0x2cb63ab81b10ee9 0x126a597c2d70ef5 0x12f43a2449b951a 0x2cd60d88762897b) (w 0x19f225ec745097a 0x23dc4af467d8ae2 0xc2c3ea8517167b 0x2ec25f80d50a4a)) (q (w 0x1f340ca819308f2 0x133c25e815d0a0e 0x141c59e87d481ab 0xb46678a02967b) (w 0x2cf423c8524967f 0xf441e98b470322 0x32145ef84cf01aa 0x266425e815d0f9a))))))) (q (q (q (q (w 0x141c39281b5167e 0x1ac206ac4bd02ba 0x11e43e88195075e 0x15d43dd87d508be) (w 0x1f34429852b0a5a 0x266606a84bd02ba 0x32c2248e5f0251 0x2f7c26784bf0a66)) (q (w 0x160c501855901b2 0xb425e815d0a0e 0x15645ef44498faa 0xb3434b84950b02) (w 0x11240db87c30a2e 0x35425e85070faa 0x11e44ee44499332 0x25642ba87bb097e))) (q (q (w 0x112455885310a5e 0x1f340ae80d51332 0x48c04e40d5897a 0x3544f187c88893) (w 0xdfc1fb40d58ec6 0x6dc39287c308f3 0xe409744bf836a 0x6341eb8b291842)) (q (w 0x6dc25f87250f86 0x1d8c25e8beb036a 0x30fa25ec7cd108a 0x19c411683bf0776) (w 0x1f2c63c895f116a 0x14be3ea85070efe 0x12f42c181b5036e 0x1f043b185070ab2)))) (q (q (w 0x6d429744bd81aa 0x2c3a297c5070b06 0x1ac42ec860d05a6 0xebc3478b0510ae) (w 0x1f143bf87cb07ee 0x15a4338833f045a 0x14bc63c895f0ada 0x21543ea85070f86)) (w 0x3543e087630a0e 0x1ab 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(15,1121499123901980838),(17,70730241089731879131857010),(18,121510666362994),(22,14362787926),(23,869297543829495962),(24,74961887160650264221007992),(27,986403769262792718),(30,1581239),(37,1121525515335147634),(38,100617059360889),(39,544759510679549847462585991314),(40,1925166),(47,70730241085226080816947315),(50,128657491894475),(51,616563056342517056409858850955),(52,8117432186374928293921),(56,507612242114560930430376452250),(57,111611974221965),(76,8117508748120295710868),(79,8633990553986980200584),(90,127005874454574),(91,8117414157133615882380),(99,950359589014364275),(100,64987511238522682488291475),(102,64383048328715367900954771),(103,986406526094942232),(106,9150562441745373487158),(110,616567892599378012461369319538),(112,136354878382214),(121,118477903405421912725274630),(130,126450682683407),(131,963876435344498839),(132,6899902034917157068915),(139,544998784011919398),(143,15638077643),(151,7674714826158548025480),(156,123615100178952994481725446),(158,8043464980325101428760),(159,75262753529471965063405583),(160,62678270173213),(166,128657490796574),(167,846779546564911218),(169,1825580289944514897476308764278790),(177,102265051635847),(178,68916815340722098231640220),(179,544751652587908354480348020884),(180,7822338331537795268742),(186,8486497689285307326664),(187,105565264421038),(189,117659959230487),(192,463918595878346783),(193,7674696811760306995336),(203,9187460449436949430387),(214,842266599142613106),(215,1035946121862733938),(220,14362001441),(222,968357486728060952),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(248,194621209362531),(252,544992186337779753),(255,14629994526),(257,1425454),(258,10847144907794660253702),(259,10847144912192706764806),(262,1121499123834757255),(263,9187518983037898793074),(266,986391133066977378),(268,66196252496120982392701068),(269,1026919682631073959),(270,1035927981128999046),(271,1035927981531652239),(279,1053959970750283865),(281,126455515504777),(282,1035930179346415677),(284,8043618171432110120982),(285,792711609139134497),(286,1121523863517569138),(287,136905573990569),(298,10994520702001000833034),(299,10994736874783114616842),(300,10994736881380184383498),(302,292766964819165209),(305,119859720757280),(309,517970588104056854),(310,1053937981860438154),(311,1053944578930204810),(319,7121285482350571135129),(321,963856092365529116),(323,544998783004876829),(325,8707921661414691922035),(327,869297544030822539),(328,8338910223695779127410),(331,136349643120670),(349,36574027730816766610522144),(350,8043600154838469697559),(357,8486484121854327742506),(362,264949393987797704905180069919),(365,11289668611578937106450),(366,11289920813158069854226),(367,282270278373146871828672757766),(368,102816081518622),(369,828762948898177171),(370,100617462112370),(372,102816485367922),(373,7969862735735947444372),(374,102816619585650),(375,9150620994031711543329),(376,102816350888050),(377,837769598330101906),(378,819754100241612915),(379,544992184592957487),(380,837769598262722675),(386,4243233067197262110767),(394,121508719665298),(400,18136064266755552825303066),(407,119859250438202),(408,824258247879999602),(409,66527366406166),(410,7932514332890752081946),(414,102816619323506),(419,869290946961055897),(425,2454419176951112886146214660423705),(426,292759817054060569),(429,2454458797077552622298108696789026),(430,56826413324833400894414988),(433,121504155983932),(436,481935193411117087),(437,9150548929847785488473),(438,1121493075581141025),(444,9187505471138766872729),(449,1012654901440759694338514198542),(450,981902925864427635),(451,69521278376613707965841523),(460,517946396431958042),(462,1017931725836279922),(465,7718191139),(469,7181180975),(476,517946396297633818),(484,106115221528729),(485,136349911769116),(499,53199119357155449502810247),(512,2332724718724998253256490438705158),(513,126458670014677),(514,9150639005135377276983),(515,14794739153262386675778),(517,53199193202680189032800391),(518,118210990121095),(520,136902151209129),(521,8117288054694580748427),(530,1468229559387766856),(542,15637995687),(546,53198934889711962890010758),(548,65591900280288358920470668),(549,981886983751221391),(550,121510397894811),(552,15052993573043099418649),(555,8121049180),(557,481935193410887691),(558,12175328519691929477130),(563,481935743770697759),(564,7181394002),(565,1121496924475826326),(569,5167775776),(572,1121502422705111193),(577,1892398),(578,105557411618831),(585,36574249091747850953703457),(587,31133529613766840287412230),(588,9187514495383136436339),(589,299616249814139143052050251782),(591,50033617788947),(593,517970588104065111),(594,12470404365078758055954),(595,12470512451469814947858),(596,12470512453668838203410),(598,118211795902578),(600,120410819158130),(601,120410953375858),(603,118211661160562),(604,120410684416114),(605,69521278381151396816289907),(606,8154438261765057699894),(607,75262569066525477652668447),(608,981901281160478835),(614,1012665177679206340555211800601),(617,124258908258418),(618,842258351797813276),(619,4624936612328584705021965742735496),(620,513460389326315551),(621,842273745968218226),(625,73752592532275843088703636),(628,544998782937866299),(630,1035927975759634514),(634,7248355399),(635,126997955575840),(636,7181451338),(638,97863179329587),(640,282270278373169389826809610246),(648,2454458797077405025827520547979298),(651,986394433817034909),(652,1035927976699158551),(656,14362820694),(658,1121521666105204940),(666,8117432186925086769185),(667,616564265231618840321659682931),(669,7121163821931062247446),(672,56825417187133271686398026),(676,8670960626971792859293),(682,990912328102002771),(688,1116972981198831730),(690,7785373773),(693,15052993575241854238749),(695,842269349062525062),(699,8117288054694178029595),(700,136352327729185),(701,986407080079573106),(710,194620672491619),(711,194621209395299),(712,7969822195093433688212),(713,129208120270962),(714,15705358563),(715,1062978718233084019),(716,1859759),(723,1049459124130234482),(724,15906717868),(732,1035933475532374049),(734,66499000721047138358231099),(735,66528171876381),(736,75264229494199290384801945),(738,70730646814484620961644594),(739,2454391940758943759309291271815202),(740,414381199000559647),(747,391843406298734606),(750,297137347494716228791800496162),(752,1116998272918429726),(754,136355080093896),(755,128108541313192),(756,136355079848104),(758,51131653267503),(763,106115221495961),(764,163425616307353245215308726278),(765,1053963273782313099),(766,1049465171444301974),(775,50582702751789),(776,120410080493656),(777,130307832676494),(778,837771247731761298),(779,409860004838105110),(784,1121502421832769696),(789,9150602992287317287026),(790,15052993574141939679257),(792,106114953125942),(797,58829979476015),(798,995408228329308296),(799,16617155269953007911884985071055224838),(800,124808731189362),(801,13355048991),(802,134155586650226),(803,134154512908402),(804,8633940984152696815676),(810,1117019164310503472),(811,544998784011919447),(812,13724918087124272185396),(813,136905641074802),(814,136905640812658),(815,37887237359087562859652910133361606792),(816,75262753524965619476398104),(817,810742502202245148),(818,136355885252788),(821,869282697133752408),(822,4464526432741584273439),(823,299608391205925751869346881570),(828,8080619772908620996630),(829,4698005535),(830,66528171483165),(831,9150449853955188408377),(833,1121530463204606041),(835,6494033124652764741768),(836,869290946692645017),(837,120406858768398),(838,247615514129584098022655148046),(841,59379802447931),(842,14351864145614343323654),(843,66528171671602),(844,14499438098204019736582),(845,14647012050793696149510),(846,14315123789751604543522),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,2028419243679354683522736925556742),(853,3318049),(854,1117010367815032890),(855,14647165183078376472610),(856,66528171876412),(857,14499591248083033849922),(858,409868250168680467),(859,7121285486749087408281),(860,10884029392041627942946),(863,3350823),(864,3186987),(867,3350827),(868,544759209185919669107931947148),(869,14462535611105562427432),(870,120406858620960),(871,282280554095039643588122443794),(873,136354072559709),(874,3350835),(877,2028399435128454376716930002468892),(878,1017933926738837618),(879,80273610948709),(880,2028471242300489109506482273075206),(881,3187015),(882,20106946738168114317925221315046080546),(883,3219787),(884,14942313105852063088706),(885,15052993570294320398402),(886,3318099),(887,136355885162676),(888,1058460825155879027),(889,80273610948638),(890,68916852234211894783967389),(892,4243165518150721036314),(894,74961886975982336117243960),(897,47830903480334),(898,1117019159143055390),(901,36271648796553706417479720),(902,136355885293748),(903,1116972981198831736),(906,136355885326525),(907,7852589149),(908,3357699279667662995487),(909,74960300722629581623836786),(912,684627416971264024),(913,116004315774998),(917,788225052746457119),(918,8486367031561879601216),(924,63229100089435),(927,8412584596254762442899),(928,1819518574713471015),(929,1121523865061171353),(933,15704219683),(934,15052993573043837698114),(940,544759209186050283942687490201),(943,58830785044567),(944,102816485187731),(948,842271545871089778),(955,1012667294590757331856315924512),(957,481917599077490714),(958,6789108968389319221384),(960,819735405792378934),(962,837749804301860922),(964,864771402066083904),(965,1121502421832695961),(966,963869287847886934),(968,981864992377716826),(970,123616354697175890575892514),(971,1121514516997619865),(973,8670956121169920614514),(975,128657491050589),(976,517967838720516115),(977,1026919683100868776),(979,292766415130451997),(981,630816),(982,14315123812294747291714),(983,119856968712225),(984,128655343173680),(985,544971292999606304),(986,1121523865060548665),(987,3691274262),(988,292766414593695776),(989,8412701696994047139994),(990,6107627597),(991,55310754594347282367504410),(995,35737282363430),(1001,2170465435548038798584885272657951),(1004,256731570193645609),(1005,869295894897696928),(1011,247615514129584084828515721234),(1013,1121530463070650568),(1017,15369502753),(1020,8375673092609590755485),(1022,74961444001882850747408416),(1023,2028404388097168380447688350752782),(1025,12886179873),(1026,7181393980),(1027,19109802622433807865576990167013924910),(1028,7453272829182474403979),(1029,74962034928281280326819930),(1030,119861129666661),(1031,102158438020456770957393938),(1032,2434171435411844288752491644198946),(1034,2028404388097574244853803695472671),(1035,34758794277445106273533967),(1040,810742502201352207),(1046,1121502422638174368),(1047,9187451427393482580082),(1051,6936682921528952782988),(1053,986406529451376754),(1055,1017928977057505394),(1056,15704326174),(1057,6980165667),(1058,125359158403281),(1059,1117019161626460249),(1060,126456722931745),(1061,409860003831472150),(1062,116010826260627),(1063,9135121246392914320891094153031535434934031302662),(1064,8486371567602402451558),(1065,1026940026482163865),(1067,66528238952536),(1068,8486484160886587252763),(1069,105563586011200),(1070,1026940026280878283),(1071,828762947018973298),(1072,463901001410535466),(1073,103366643605651),(1074,35737886384160),(1075,1121523313761656947),(1076,1040450275608043655),(1077,409860003831472142),(1078,481917598943272974),(1079,8120885280),(1080,66524815941664),(1081,1117016966630621298),(1082,544971292731129894),(1083,8670811988389457387634),(1084,136355885252793),(1085,66527701721141),(1086,299615947840983674831650521122),(1087,118211527385238),(1088,869297544769175709),(1089,66527366414392),(1090,6641625096038660710431),(1091,842273746773524594),(1092,30238650343438),(1093,2454431560583041301546289728946210),(1094,35738087784480),(1095,8670960626972531286130),(1096,1121523864993988761),(1097,923349534779752584),(1098,2176963522319282823190),(1099,7932928700348475007112),(1100,990912328974811250),(1101,986407080079966322),(1102,8043753311868605218931),(1103,1053962721878720659),(1104,1117010367546597430),(1105,1121530462063755417),(1106,124259646742642),(1107,2434136759790973803798492227059736),(1108,14315123807345938333762),(1109,6936818045460558168178),(1110,15369388146),(1111,103366643826827),(1112,824241204979908742),(1113,63228495716405),(1114,66528171753532),(1115,564565645203929936007949082760),(1116,8486484121852985401366),(1117,35737349390365),(1118,66527366266918),(1119,1017933924591100018),(1120,2028404386284037923462673126735878),(1121,1053905541636317214),(1122,66526628208672),(1123,8080637785666051260531),(1124,8634062633022300176498),(1125,1035946124077547667),(1126,118211795427475),(1127,1035930179346415643),(1128,9150553451042148909206),(1129,16711983288),(1130,842274297670213779),(1131,297137347494716231541116469282),(1132,481918149437284378),(1133,32040223987486664046477382),(1134,1116994424628682904),(1135,792727553399939208),(1136,8486484158686758821927),(1137,65289669010057027776749704),(1138,102816753819802),(1139,517972787127312415),(1140,7969898749689559433364),(1141,2170465435547780508135207559380998),(1142,136347294523422),(1143,481917598876090382),(1144,3732409073848838952774638649884808),(1145,9150639008432972570679),(1146,986400482137440410),(1147,1116998272919207993),(1148,684613667639451678),(1149,463901001343385614),(1150,463924642386993199),(1151,7785512989),(1152,65288783458239154064924822),(1153,15053016097089691263042),(1154,7969930299079226622057),(1155,990912328639144083),(1156,517946946456313882),(1157,486447588594638895),(1158,65894353240215193989414934),(1159,292766415130632240),(1160,2454453842597238586166346861051922),(1161,122105197364106410368237602),(1162,7181402172),(1163,74962034734607802572284018),(1164,124259109585010),(1165,876592),(1166,9187514477788735529075),(1167,564567458592767445992035500180),(1168,126456119214201),(1169,8634112159971199967296),(1170,16616688747295328213842367020271812622),(1171,8120926295),(1172,9187464955233519591538),(1173,124255217016946),(1174,106115489931417),(1175,864771402066083873),(1176,106115221422129),(1177,106115020226720),(1178,986399381619105906),(1179,8633923006042299809964),(1180,262473513392673069347169959946),(1181,100616656593031),(1182,58337054090517623562469515),(1183,1058472920589443186),(1184,990912325082046578),(1185,7969808679346279465096),(1186,68312389450507019835555954),(1187,842273747041992818),(1188,869297544030929050),(1189,106115221528736),(1190,25840603840534),(1191,569508639874179046496250413171),(1192,1017933926738862194),(1193,118211594494102),(1194,6863013045421294633075),(1195,85214298890262),(1196,120410617782426),(1197,1121520564580032626),(1198,100617461899411),(1199,66528171720760),(1200,1035948325248360595),(1201,517964540790104090),(1202,68312278770055771986509938),(1203,1053963273782313164),(1204,1103484175300837491),(1205,7181131805),(1206,842273745229897842),(1207,65289927079803932852248712),(1208,58830449500202),(1209,1116995524207435890),(1210,265729972281516054),(1211,9150638968851158327395),(1212,68916704768357243251392650),(1213,25840670990362),(1214,1099002566443196530),(1215,559615093345517799776568885302),(1216,6936818046562150465651),(1217,7248601161),(1218,1121523865396904051),(1219,66528171884635),(1220,396364600662482975),(1221,47833453879321),(1222,391843406298734618),(1223,134705007009907),(1224,121510196109427),(1225,35738154893359),(1226,70730241085215083955568755),(1227,6107627552),(1229,1035925232752582790),(1230,15089887047994768236578),(1231,56630755123222),(1232,846779544618819698),(1233,9187577553474769576146),(1234,869297544769020057),(1235,6789122479188201341063),(1236,71334740861516985543000203),(1237,2150183024130998385228195511517224),(1238,745504),(1239,8121016408),(1240,1117016964818419826),(1241,1035946675981140168),(1242,134152365400178),(1243,7181254691),(1244,118761685926023),(1245,106115422871709),(1246,85218325913682),(1247,1777756),(1248,136355885252797),(1249,1053939631262097546),(1250,35738087735338),(1251,56630755123282),(1252,14160715850),(1253,8412584596254762442891),(1254,8043618185727237677083),(1255,1121520564311597170),(1256,745560),(1257,106115221528733),(1258,1058466873409683661),(1259,8412584594056007590023),(1260,1040449725516931207),(1261,986391134678147211),(1263,8117436690524915581076),(1264,9187514494833447813320),(1266,869297544366366874),(1267,1121530461929537689),(1268,1117016964482875506),(1269,391843957598208031),(1270,986403780672577675),(1271,126454038577185),(1272,6912925770),(1273,118761685434382),(1274,34458149440711615975153682),(1275,852045),(1276,8080538681735304495137),(1277,35737819283481),(1278,1121523313090437255),(1279,136902151053472),(1280,126449676247070),(1281,8080367507011749019670),(1282,1053958323832209555),(1283,986407080079450226),(1284,63778855542829),(1285,15089887047995372142626),(1286,2028456387322249135360833805762570),(1287,517972787932651562),(1288,1099002568590942322),(1289,70729097265501268822294642),(1290,12507189738243388162054),(1291,6567554351181762887706),(1292,9150404801464227528795),(1293,1053963273782337650),(1294,14563377184),(1295,106113610375260),(1296,136354810732659),(1297,58830046847058),(1298,842274297670066290),(1299,126451958226974),(1300,98967926202398),(1301,544999332492271641),(1302,9150395803062139527283),(1303,68916852360312683276427378),(1304,118761685434439),(1305,1010189298412391412184197095453),(1306,995413728706117746),(1307,7785504828),(1308,32946327961798488759795746),(1309,876648),(1310,136902151110809),(1311,846779546565165170),(1312,517963990765395997),(1313,16624574905800796888358939),(1314,842274297670320242),(1315,118211594018951),(1316,972895730301067417),(1317,66528171884636),(1318,8121122857),(1319,6899902032168378056819),(1320,7785504860),(1321,6241755206),(1322,8338874179505261527154),(1323,116004651491354),(1324,117570471175457090184601610),(1325,7869822533871926741820353624195106),(1326,15089751940554494763026),(1327,8670956105778502656114),(1328,463903200903553035),(1329,5973295177),(1330,299616552045576018568482840610),(1331,58830449516621),(1332,1121520566325100658),(1333,8670816494190054449266),(1334,986406529921523826),(1335,66528171876444),(1336,68915893012521213693763723),(1337,968389381894381703),(1338,1486246157188956230),(1339,391845606865551379),(1340,8412701704137785655410),(1341,1058472916428152946),(1342,968391028141899890),(1343,8634112156672665083962),(1344,8338910223695174844530),(1345,35738087718944),(1346,7181180957),(1347,1058452027854921882),(1348,118761684885527),(1349,116006262300722),(1350,8120926281),(1351,8634112154473641828406),(1352,990912327095312498),(1353,968374537346556018),(1354,6973707030560253460595),(1355,1026942225773822109),(1356,3948067134974747607087),(1357,14905446625006609326090),(1358,136354006221005),(1359,1810649),(1360,986406525491798130),(1361,262173),(1362,6936818045460960821362),(1363,68915708536074926610923634),(1364,1121523314298642585),(1365,869297544567668850),(1366,517961790601289747),(1367,712789),(1368,1121521666105114777),(1369,1121502421899804825),(1370,571997215002210520882378014834),(1371,6936818044912748806259),(1372,2332739578841431260237134932754463),(1373,1044962120431878259),(1374,698088180959928345),(1375,869297544567799922),(1376,7969817691493806317718),(1377,8120918103),(1378,1117020815256895700),(1379,851282596369686674),(1380,68916815462319288170643570),(1381,481939041164943371),(1382,1121515067424546930),(1383,990912328303599755),(1384,247715023881977881),(1385,8412701700842472407194),(1386,134704335847539),(1387,981904029939548275),(1388,6863013050369096867955),(1389,517963990832963606),(1390,8121016368),(1391,55315034689386229911437448),(1392,98414411800658),(1393,136355885293683),(1394,128108541304966),(1395,1121523315305357481),(1396,247607352588871974385875222562),(1397,991317),(1398,986394433816969373),(1399,106115489964192),(1400,67959235725967020810982951665241751586),(1401,6752210968943274762301),(1402,2150183023526277184971203076702218),(1403,100059920646177),(1404,7748452263954849112118),(1405,1121515066619011186),(1406,1777696),(1407,1026919682966675595),(1408,59379802398749),(1409,14563614823),(1411,123615100291544634567647238),(1412,66524815990816),(1413,50581561876533),(1414,1022419930287661190),(1416,517973337956999210),(1417,292766414929133593),(1418,122105197422654854925770786),(1419,102816485294234),(1420,819754099772031030),(1421,7181254698),(1422,70730646787462470421659686),(1423,116006597845042),(1424,100059182276633),(1425,869298094323531929),(1426,544759510679549847462585925770),(1427,579425458483194323611368767535),(1428,7121294492848293650486),(1429,579425458704555252495883436079),(1430,128653330300961),(1431,4243233054552609906714),(1432,846779546028318867),(1433,869296444452053046),(1434,100059182276637),(1435,6751801091344908419103),(1436,106114751733806),(1437,842273747645841542),(1441,12886147105),(1442,1035946125889290374),(1443,954879131560116373),(1448,837768498281513018),(1450,8634058061797875220506),(1452,522480784196984887),(1453,15369437304),(1454,11031603344631304355874),(1455,517946396499173414),(1456,29922832695026112912244742),(1458,396364601467789343),(1459,66528171851832),(1460,118761685377159),(1462,66528238952535),(1463,32439284441130),(1465,25840670990358),(1466,8412584591307564245127),(1467,5905817625),(1468,6912925710),(1470,7674768869354546372744),(1471,1031424380426772503),(1472,68915892971992665942253714),(1473,783682963769843762),(1477,98967590600734),(1479,864790096045736000),(1480,824256600088977543),(1482,1035945574924869696),(1484,995415378779332754),(1486,105556270727206),(1487,224308023312483),(1489,7181393990),(1490,7181393934),(1492,1053962723422060682),(1493,968374537145409671),(1494,6107578394),(1495,14631010397),(1498,53199082463666751589662856),(1499,869297544769216672),(1500,6789163015433339715732),(1502,15704367134),(1503,7969961829223346929810),(1504,96217066496030),(1505,792729753094504583),(1506,96218677321863),(1508,1121530463070388391),(1509,119859653066785),(1510,990912328102027403),(1511,1058466873409249419),(1512,128653061849112),(1513,128655746220065),(1516,7969898769480768733332),(1518,58830046847002),(1519,990912328639144093),(1521,486447590205251631),(1522,14630494238),(1524,58830046847035),(1527,517972787932479526),(1530,136349643120727),(1531,136353804386393),(1534,7969961829223347151000),(1535,247723820176367641),(1538,1049465171511795922),(1539,105565598990369),(1542,106115221545120),(1543,869298643206905886),(1545,1121502422503882782),(1546,972895727079022663),(1548,115459191160925),(1549,1053937981793214605),(1550,1121502422637977753),(1551,396364599186022414),(1552,869294795721678902),(1553,65288783476248604570755208),(1556,5906112541),(1560,517972787999858726),(1561,468430991934283823),(1564,6826088033726422433932),(1566,7181451306),(1567,2028399433919380983149711151349784),(1569,1117021365884239977),(1572,1116991675178483832),(1578,968375087236792473),(1583,8412701705241055862938),(1588,124806650757288),(1589,8412557571359201657000),(1596,1116992770998689846),(1597,1121502422705234089),(1598,66528238952504),(1601,1012654900665982928595003260938),(1602,990912328102273181),(1603,869297544769044510),(1604,106115557187614),(1605,106115221364797),(1606,1058466323049701515),(1609,12953428125),(1612,68915671629080378624761991),(1616,8412710711340798935190),(1618,9150580474289180573846),(1620,136903225057464),(1623,968374535332282392),(1624,120410617364555),(1628,15503015966),(1630,517946396499173398),(1632,810742502202212376),(1633,1053941280395296874),(1634,1026919682631098536),(1640,8633913996085943459883),(1641,118761685925911),(1645,1035926881885814886),(1646,9150620988537844391975),(1648,40686628233247),(1650,391843957598109727),(1651,869298093987987513),(1652,35738154819616),(1655,90068884541281916531621932),(1659,1121498024188764299),(1661,26391433494559),(1663,65894279435249244284600468),(1665,4280162589091381600311),(1666,117570471193471488694116358),(1667,16711983320),(1670,544971292731113504),(1671,106115489980576),(1676,517972787932512298),(1678,1824012830908153922),(1680,2434178864865468856560173237805090),(1681,7785373756),(1682,90068884532268669761585190),(1683,1837523629790265410),(1685,8120770592),(1688,6863017558368784269427),(1690,136353804386336),(1692,7181246496),(1693,16949685320931284596141119062757670946),(1697,10847144907794660253719),(1698,123617129618052973334986786),(1700,6936696433977169445003),(1703,12175328519692801900617),(1710,2434136767347830231678982132613144),(1711,66526628192288),(1712,2028404386284037918960722901221407),(1713,94012606734386),(1717,1810464),(1719,481918149437308975),(1720,106115020071065),(1721,247616118039010507887974088738),(1723,106115489980573),(1726,792729753094307879),(1732,7121235932301658308630),(1733,247715573771911175),(1734,262474119626695491017844785186),(1735,35738087710752),(1736,106114684526649),(1737,806203161198420015),(1738,544965794837422121),(1739,67128468243458542767206983551720685602),(1740,122406174417886809864421391),(1742,950361788171845811),(1745,101709188136991),(1748,8275485592711739642850351350562826),(1749,63229100089386),(1750,409860004838113311),(1755,9150404801458388541468),(1756,391843407305375775),(1758,85215305531423),(1760,463924643527843887),(1763,1825580289944514910987658006249487),(1764,10469244958),(1765,5839069206),(1766,864726315981602838),(1769,95659659354134),(1772,9187577548526832779416),(1774,100059182391311),(1775,5838733337),(1776,463901001410535438),(1777,15369650290),(1778,4243233078744013266991),(1779,7248289839),(1780,828762946549137542),(1782,119859652853792),(1784,134702188167317),(1786,3154403342),(1787,409875398806208543),(1788,265729972281516046),(1790,2250768515762013560846),(1791,58034195013916011658469390),(1793,544971293066715168),(1794,8043744286519219970071),(1796,35737886392351),(1797,6107537440),(1798,846779545893945483),(1799,8117414164280642871450),(1801,4381530368342877992106098368331910),(1802,247616118039010515035940519970),(1806,963870385950048399),(1807,8117490718327281238164),(1808,6979854383),(1809,39216688545572550453213186462837874828),(1810,66196547657538609962229900),(1815,544971292731105312),(1816,7674566196924746129544),(1820,824242854582894622),(1822,56631426211878),(1824,851283145185796126),(1828,4243192539750297198647),(1829,539769061058762446553242501160),(1834,130300249006171),(1837,297137952068374072137322389544),(1838,34760011924706101771378719),(1841,1026919682966642856),(1842,837755296490463263),(1843,4243233079294842822703),(1848,106115422855328),(1850,102258474082319),(1852,32437673631766),(1854,7121271967153038532638),(1857,981883686357368922),(1860,10470228001),(1861,9150566947541339070491),(1867,136902151053469),(1868,106115221553309),(1870,83016282275871),(1877,8043649714780571410522),(1881,47831910178841),(1890,14631010336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d12116c1ab1565 0x137c48f452f966a 0x377460f44df881e 0x2bdc3e182c50f52) (w 0x4cc2838853005a 0x14c615581ab0f9a 0x308442acaf70f85 0x14c44eec0d11333)) (q (w 0x6ac04e80a300de 0xfcc42a45318a5e 0x278e29781ab030e 0x1f241f9817d18bd) (w 0x2bdc56184cf0f86 0x110401687d5082a 0x278c09988531562 0x14bc23f81ab0f9a))) (q (q (w 0xf5c6104095812a 0x211404c8855160b 0x14bc0d587cd0266 0x14c404a809b13ba) (w 0x1f4204cc52f0356 0x18643e4849508d2 0x3542f288990a0a 0x4c4221811f158a)) (q (w 0xa401580270486 0x1f0c1f9852f1652 0x285a08fc1ab15ee 0x1f242af814b116a) (w 0x47c3c080590aa6 0x5e43e08ac70faa 0x220411683af0316 0x1d8c57b87c307e6)))) (q (q (q (w 0x26404880d30196 0x1e02048c1ab0a5e 0x47e02a80bd004e 0x254048865f0252) (w 0x26429781ab0f9a 0x29458288368123 0x136204ac52f0356 0x8b43b181ab01aa)) (q (w 0x6343e085510f92 0x2341f98881075e 0x2f457b87c3012a 0x24429787810182) (w 0x6ac09480270266 0x12f451a408d8132 0x16402a810b0322 0x9c046800b00c6))) (q (q (w 0x14bc0d581330252 0x278c052408d8132 0x266404680910356 0x236297808d01a2) (w 0x308459484d70331 0x6ac3e6837506f6 0x246092811d0a5e 0x24204ac0c30c8d)) (q (w 0x14bc42a8b3300da 0x2ccc42a4091811a 0x266046852f00da 0x63a06ac28507b5) (w 0x3084594809b023e 0x14bc0d5837506f6 0x23404c88550226 0xacc2b686e4823f))))) (q (q (q (q (w 0x2bac49386770cea 0x1f143bf87cb183e 0x2da43d4802d1142 0xdfc3ea833f0816) (w 0x1d40468b3304e2 0x2bdc3e18c210136 0x6ac08f80991286 0xb20c5c52f0122)) (q (w 0x10542ac887f124e 0x15c02a8071032a 0x29404d818b0f02 0x2ccc61087d51652) (w 0x2bdc3e1837f06f6 0x4ac4a180d30196 0x2340488099023e 0x23629781ab0f9a))) (q (q (w 0x10543c0805700e1 0x1f340c780d30196 0x2152038c52f0356 0x14bc03880919652) (w 0x20dc1eb885480e3 0x14bc0388b1901a2 0x191c26e866480e3 0x2be445086748133)) (q (w 0xfcc19f812709fe 0x2f406280c31652 0x15457b87810f86 0x14bc0d587d500e2) (w 0x23c01c80350076 0x2152038c08d0116 0x2340478071045a 0xe4048852e80e3)))) (q (q (q (w 0x37740d4408b811a 0xb140c787a9026a 0x46408883f30126 0x1d8c57b87c301b2) (w 0x234297808b0356 0x13fc4508580811f 0x1d8c25f84bd1322 0x14bc0c7808f0ab2)) (q (w 0x1852048c1ab0116 0x22943238b0d0186 0x28423d841509ba 0x6ac3e68b33058e) (w 0x137c299411f8a5e 0x1f34226811f05d6 0x940d5852f031e 0x12fc03880350122))) (q (q (w 0x1f0c04581ab0ec6 0x1f342978a9715ee 0x1c6047808d0076 0x1bc0368b33123d) (w 0x14bc0d587cd00e2 0x1c60478af70f86 0x3440908c2107e5 0xfca047c52f0356)) (q (w 0x66403680931666 0x2bdc3e1808f00e2 0x14bc0d5808d0116 0x22e166864680e3) (w 0x1c60388b210e49 0xa72046c7c1111a 0x2422047c2b303ee 0x2d7c3b24091826a)))))) (q (q (q (q (q (w 0x350c193411f99ca 0x6c43a9418b8652 0xd409941f78ee2 0xdec006422d93ae) (w 0x1434441427186ea 0x11a640b81a88887 0x1d3a25ec135031d 0xacc14e44bf8362)) (q (w 0x67c52c869d03ea 0x35c05d84d289bb 0x35e27083191be2 0x1b7449580bf14f1) (w 0x1c42c24319928a 0x137e25985510ab2 0x5844bf8a1d140d 0x1f3418c807109be))) (q (q (w 0x2bf450344df8ab2 0x15440b0897f09c3 0x1f34038831909be 0x1c40d144df8966) (w 0x10ac28280d90ec6 0x226426f845f0b2a 0x14be2598551026a 0x1ea2298c59312cd)) (q (w 0x14c42ca861b16e6 0x1d8c26f807101b2 0x1242298c52f0966 0x259c30d87a91bba) (w 0x14bc2988505082e 0x12462598899089e 0x15ec21d85c3085d 0x12443c080bd0a0a)))) (q (q (q (w 0x12cc44c855100ba 0x192c045443b89be 0x1c46b5843a8117 0x124603885868877) (w 0x2e417a44df8a0e 0x14be1d381930616 0x14c601e898107e5 0x208a299c6490ff5)) (q (w 0x113c245464988aa 0x1b9613b82588cef 0x378a3c0c14b1211 0x1ea60f788ad1b3a) (w 0x3843e2c10115b1 0xae43bb8902902f 0x246c2c385851476 0x2e3c40087930b36))) (q (q (w 0x1fcc0f681ef03d2 0x161242ac61b1056 0x17b467448ad8fe6 0x7b40f781e9171e) (w 0x22b442a82030fe6 0x1fce5bf87708bdb 0x20ac413c619104d 0x6ac2f68a1f15ba)) (q (w 0xfe460e82ab1066 0x7dc0da83d10e66 0x16140d585ed1716 0x7bc0f681e90abe) (w 0x1bac6a282f683ef 0x182c306820319b6 0x20ac525861b0c32 0x145428d8a1f1422))))) (q (q (q (q (w 0x166c2d585a506d6 0xf43e688010f26 0x7bc0f681e90bda 0x206c2c088330356) (w 0x6d43b842f783ee 0x234a3b8c73306d7 0x189a42ac5ed06fe 0xfe469382ab15e2)) (q (w 0x19ac1e885db0bb2 0xbdc2b8857f0ea6 0x6ac3b888551066 0x1f3440087930b36) (w 0x1e3217bc5ed007a 0x14bc19f8a1113d6 0x16ac2d281c3134a 0xb340ae803d0f9a))) (q (q (w 0x17b41e88b8b0a2e 0x16960f781ed03d2 0xca419f834d16b5 0x2e2c2d2873316fe) (w 0x15c43a98517059a 0x206c17b85850ab2 0x17b401e87cd03ee 0x7a60f781ed03d2)) (q (w 0x21ec2ec8a091ae5 0x166c4198a2108ae 0x246c11588010f26 0x7a43d487e10c46) (w 0x7b630285ed007a 0x215419f87f31979 0x1f843e681ed11a6 0x17b401e81e90f52)))) (q (q (q (w 0x1ccc1b5858683db 0x7be683850710aa 0x1e4c2cd8a6512bd 0x288441987cd1002) (w 0xf40f487a903de 0xd0c2e341f78bda 0x2bac3e688010f26 0x7a43d48a21149a)) (q (w 0x7dc28d85ed007a 0x209a0fbc1ef1066 0x20cc51081f718fa 0x1ea40f6882b03de) (w 0x7a62f6803d03d2 0x1f5a0f6c3d107f1 0x1740c841ef90ca 0x704209405380a6))) (q (q (w 0x1d940da872680bb 0x6ac029880283ef 0xbde19f833680a7 0x7a46498d710019) (w 0xb24538804e86d7 0x274c04e809b08f6 0x5640ad805500d6 0x7a442981c303d2)) (q (w 0x34164812e8827 0x63c32f83d707b2 0x46c429806b0826 0x70c0858115023a) (w 0x7a401e80050206 0x1401c810280d7 0x7a44e54115807a 0x104e2608024825f))))))) (q (q (q (q (q (q (w 0x70c08a812f1a91 0x45601e80050206 0x454099893d04e1 0xf400281030386) (w 0x3208ac1e900d6 0x34408989d3125a 0xf40028103022a 0x17dc097447b83d2)) (q (w 0x40c08a811308f6 0x164208ac03d000a 0xf64097817904e2 0xdaa23dc1e90386) (w 0x1ac08a847b125a 0x1ae01e80050206 0x45620785750825 0x21721b5c1e90829))) (q (q (w 0x7a4429440f83d2 0x11ee0f48978882b 0x32007c1e9001d 0x7a4004400d83d2) (w 0x14960f485248013 0x2a5a2c8c1e91089 0x7a4558459b83d2 0x16ae0f48ad28b4b)) (q (w 0x2e022e3c1e90f45 0x7a45ba45ed83d2 0x1cce0f48c6a8cd7 0x32823a9c1e91931) (w 0x7a453c477183d2 0x1e4e0f48cc48f1b 0x1eea033c1e900cd 0x7a451747a383d2)))) (q (q (q (w 0x1eee0f48aa68f53 0xde23e6c1e91569 0x7a426b437983d2 0x1f860f48ac889af) (w 0x197a0b2c1e902c9 0x7a437a465f83d2 0x1fce0f48e628deb 0x86a400c1e9123d)) (q (w 0x7a44eb421b83d2 0x1cfe0f4873e9037 0x22da413c1e915fd 0x7a4116482b83d2) (w 0x9c60f48270845b 0x12a20f4c1e90631 0x13cc26180b1142a 0x10403f841d133e))) (q (q (w 0xfba058c1a70346 0x28dc48a83ed1a42 0x12a6346848e8633 0xb3415481f3064d) (w 0x96c59883a51782 0xb141fa833f1826 0x1d94644803d0ec6 0x210430e8a268d1b)) (q (w 0x1d4c00f48338c36 0xfc2422c1eb06ce 0x1c5432343238646 0x166c0ab81928e2b) (w 0x22344038a8290a7 0x9d457a4855876e 0xffc1fe848a90bb 0x117c23d855087fb))))) (q (q (q (q (w 0x2114106879287ff 0x22b62be896688f7 0x22de03c81490349 0x36e1fe80db1905) (w 0x17d23fcc7f90f75 0x22469c5eb1246 0x8dc61c420d841a 0x240e004896d144a)) (q (w 0x7540d982f707d9 0x1c6c54087970e42 0x55458686f30f12 0xbb401e815902ba) (w 0x5f41e983d51206 0x5ce51f83af02e6 0x18e20d9c2bf1785 0x75a0eac5b1182a))) (q (q (w 0xafe13482610ea6 0xbde25584030aa1 0x1402066c4af0199 0x175c1968ce50082) (w 0x1ffa257c3fd131a 0xa740e683230f96 0xc8e1fe8b730106 0xff4040807b0d29)) (q (w 0x16c421986708a03 0x211410645d58baa 0x74c71e8798841b 0x21bc3bc471b839a) (w 0x1d4e0e3878a8e43 0xff43d684331745 0x1e5e1fe8a0c8f17 0x1a7a422c2e31a61)))) (q (q (q (w 0x27ac19687410402 0x1dc2481c3fd01de 0xebc1c9477181ee 0x24ae07b84fe923f) (w 0x23aa49ec4b70191 0xff434d48eb87fa 0xe1fe80028d37 0x1a8234fc3fd0d3d)) (q (w 0xff420346a187fa 0x1ba61fe86e8880f 0x1baa454c3fd1151 0xff435946eb87fa) (w 0x1a561fe86948d67 0x297234cc3fd0d31 0xff455c494587fa 0x25e61fe8a3892cf))) (q (q (w 0x17e24bfc3fd160d 0xff444545f987fa 0x4e61fe81389117 0x3472288c3fd0a21) (w 0xff4693498187fa 0x26661fe8da89323 0x36624d2c3fd1ac1 0xff452c49cb87fa)) (q (w 0x23061fe88c093af 0x15aa4eec3fd1a09 0xff40a9456b87fa 0xb7e1fe82de82a7) (w 0x1ffa4f1c3fd1b8d 0xff422847ff87fa 0x1a961fe86a488a3 0x213a492c3fd1249)))))) (q (q (q (q (q (w 0xff41c1484f87fa 0x20561fe88148707 0x1d32506c3fd1ab9 0xff41a9474d87fa) (w 0xd6e1fe835a86a7 0x19ba50ac3fd1465 0xff4316466f87fa 0xaee1fe82ba8c5b)) (q (w 0x385216ac3fd05a9 0xff43d64a1d87fa 0x18fe1fe863e8f5b 0x1f4a249c3fd0925) (w 0xff426e47d387fa 0x2c61fe80b089bb 0xca20b9c173128d 0x41a045c6750116))) (q (q (w 0x2c0354107807a 0xff62098b9880d7 0xfba209c07d0d41 0x154250fc1a51bfa) (w 0x1a544544a218966 0x28be1ce81e8944f 0x22f2519c0351125 0x17e251cc89b082e)) (q (w 0x11544b885ef04ee 0x2894455833892e3 0x294c3a648ab85da 0xca431784ee949b) (w 0x38e1a680e31456 0xd2433a862f0651 0xa642d786248c5f 0x107455689e28b5f)))) (q (q (q (w 0x11645654a5984d6 0xe4c023839494bb 0x209c068883694cb 0x27464e8872e94e3) (w 0x4ca499c9331981 0xcb253cc3810b4a 0x15fc4b14a8181b2 0x67c0ce8adb152f)) (q (w 0x2ac621b8a0c954f 0x161c180843711ad 0x1f7246bc3ef07e2 0x11c42c24ab5876e) (w 0x9f446b4ab9891a 0x1f5a13ec6290c4e 0x1eb2562c7ef0296 0x123400c84330d2a))) (q (q (w 0x22dc0a2853d0916 0x3ce34c80f28a7b 0x3ca564c9ad0f91 0x22dc435884b00fe) (w 0x21ae6af88a881e7 0x275c2c385151151 0xd44a14acb916e 0x22d42bc494381f6)) (q (w 0x2b66732876495a7 0x2bae39d81b50ef1 0xebc1e887810e4d 0xa5c4768a2a8f03) (w 0x1c41a6895e95e3 0x24fc50d4af5807a 0x2e0c4688ca513de 0x22c1668bfd01b2))))) (q (q (q (q (w 0x20cc03884b30c8e 0x28ac2c0864b17ca 0x1c4575834d052e 0x2bac14b8af5036a) (w 0x39f2045c03d036a 0x14ec484434d9d2e 0x304c1a6453b85ae 0x22c744834d9926)) (q (w 0x1372045c1ab036a 0x24241cc83bb049a 0x137601e807108d2 0x1c426e83bf1211) (w 0xdb449944dd807a 0xfca1b6c1ab058a 0x1372419c2c906fa 0x20b439388d18296))) (q (q (w 0x80c3c088331982 0x1c40d58c9306da 0x1cbc38f8731007a 0x12c5e8436d8e3a) (w 0x2b342e685290bce 0x3a241b681e7047a 0x1c9a025c08b019e 0x198211ec3af09b2)) (q (w 0x324c0458e890096 0x23744e9404b9d12 0x8f41f9436d807a 0x8f639782c91102) (w 0x20c5d286190e6d 0xaac3978add0e6a 0xf5c1f982c50406 0x1c7439d823d1982)))) (q (q (q (w 0x12c1b681ab019e 0x191a11ec08b1d12 0x26f2183c313060e 0xc441838193092a) (w 0x150c09a8cfe860f 0xc4624a84ad168e 0x2ff44d986ef0c8d 0x1cdc18386190622)) (q (w 0x944e8850708ce 0x12c01e871d0356 0x1cbc2af823d1d12 0x1c9a11ec08b019e) (w 0x22c11e83d1037a 0x1ba46cb41bd9d12 0xb4428d851518fa 0x124c2b2895f0c1a))) (q (q (w 0x157c3268a51130e 0x6f438f8731067e 0x1c4067872f0e76 0xdb46608221007a) (w 0xfcc0458e890096 0xdb40d58cc10592 0x1c7402581bd0f02 0x22c067872f1d12)) (q (w 0x1b6a11ec03d00e2 0x22d44c3834b0c1a 0x1cc41f0855f0926 0x1c4744816d0e3e) (w 0xb1410188d1007a 0x1c7c39881ab07e6 0x1c4744871d0f02 0x1c7c2494307807a)))))))) (q (q (q (q (q (q (q (w 0x6f417d8307067e 0x33c397804b0e76 0x1a72025c08b047a 0x93431a86950b46) (w 0x22e0e782d7048e 0x199c45a85670795 0x63c18588ae819f 0x6a20dec3d700c6)) (q (w 0x77a11ec4691cea 0x2f92126c0fb00d6 0x21410188b50cf6 0xe1428281df082e) (w 0x29423a85ab15ae 0x14ac20a806f0136 0x1b4c2c041df8072 0x14b428381df060f))) (q (q (w 0x21ec27a8e4a83bf 0x246c3028c3d04e6 0x26bc40e86190f3e 0x123c197855f0ad2) (w 0x19142c483070b02 0x11bc03a81df0e1a 0x105404d84750b56 0x1b24283852d0a56)) (q (w 0x5e40988315030e 0x225c179824d0252 0xe41bd827f075e 0x79c11082c9125a) (w 0x77e0d5803d0096 0x206c037887f02d1 0x1a1c04d80a304e2 0x13c06981210226)))) (q (q (q (w 0x2dc02a816987e6 0x3a0c0368195164a 0x157c75583f306ea 0x15640ef81ab0096) (w 0x6640928b6880ab 0x2220f3c06d03c2 0x206c19f86fd0c3a 0x55c1f9837f03ce)) (q (w 0x1374101408982b6 0x7a436f81cb0552 0x206c5a887930436 0xdd401e8b8b18d2) (w 0x56c0ab81350096 0x9341f381e0849b 0x55c0ad857f0112 0xfcc02a855903be))) (q (q (w 0x1bf2044c04b0356 0xdac281857f084e 0x49406581131036 0x1bc036806301a6) (w 0xdfc044819513be 0x6ac02583f3067e 0x257c62440898ab2 0x18da089c33f06fe)) (q (w 0x2b5445182d7145a 0x2442a8424d892a 0x7a42bf8113049a 0xf5c1ec8c6916a2) (w 0x156402a8089075e 0x77c025803d00e2 0x28f445a8c4880ab 0xf5c1ec8c6903d2))))) (q (q (q (q (w 0x77c01e804b075e 0x141c544408980aa 0x193433a83290c6e 0x31240f48b5105ae) (w 0x77c01e807118d2 0xfcc1ba837f067e 0x24602581ab0112 0x1034343859b03cd)) (q (w 0x292089c1e1006a 0x63c2cd812110fe 0x44c035815b032a 0xfcc025809100da) (w 0x2f62048c1ab0112 0x3dc06588530a56 0x6ac02580890122 0x31409384fe8113))) (q (q (w 0x1b4592883709ae 0x2c07b80cb001e 0x13fc26883fc8123 0x16445be4121809e) (w 0x13c0908415024e 0x112c7078c688243 0x13041fe816913d2 0x484069812509fe)) (q (w 0xdd4048861506fe 0x2592090c03d07e6 0x52c10184dd14ae 0x76c36f81cb1a1e) (w 0x4743c887850de6 0x24409080fb00d6 0xf402583f306ea 0x22402a81df0356)))) (q (q (q (w 0x285c0a586f88123 0x2d4208ecb510296 0x2b1c08e41218b92 0xf64607873f1d56) (w 0x22404883af07ae 0x1560ef803d00aa 0x1e4c2e385311361 0xe14343408998d2)) (q (w 0x14c412f81d7006a 0x940f3409187a2 0x2440f080350d0e 0x44c1e8828f0d6e) (w 0x224036828f06ba 0x1adc60e83d106ea 0x77c0d5804b00aa 0x1fcc2e383a480ab))) (q (q (w 0x3ec4d34089858e 0x78c0ac81bc8123 0x2241ba80d10122 0x12c02a81df0356) (w 0x2243b0800e8113 0x22602a82c703be 0x30c18d8ae30049 0x14b442980b7031e)) (q (w 0x225c096803b0126 0xc6a089c0d101ee 0x56c01282f915c6 0x4b40c781990a5a) (w 0x44c0f1806b00c6 0xf41ba80d10122 0x378430c8cda8123 0xb5426e8011033a)))))) (q (q (q (q (q (w 0xaac01e807103d2 0x72c36f8c6916a2 0x44e004800f001a 0x171c634847913d1) (w 0x44c741814b09ba 0x2400786df0396 0x2445a88b8b001a 0x77c0d5804b0112)) (q (w 0x1541628203058e 0x48424a84d28113 0x3a0c0a5855f09ba 0x2408986df0396) (w 0x1cfc5638b5118d2 0xf441eb8c0f025e 0xb1416382030112 0x15601e81df00aa))) (q (q (w 0x22633181b11715 0x220c3b685071471 0xa1c24940918282 0x7f404841138ae2) (w 0xf0448a8cb90ee6 0x2463ae85710226 0x6ac4968aef0111 0x80a089c0550096)) (q (w 0x1db40f485990122 0x1cf456c80710282 0x1de47388ad90cfa 0xcfc1bd837f0112) (w 0x1cf4025803d0356 0x3dc3c6409180aa 0x192c3238ac70186 0x5043b686910966)))) (q (q (q (w 0x6ac4a5411d875e 0x32241ee40918122 0x24608980550122 0x4861648a3d0095) (w 0x484092c1b10795 0x48602a80910112 0x12c0d88a3d0795 0x484163809100aa)) (q (w 0x1d6c29684fa8243 0x16cc2db85cf082e 0x12fc0f484b30b12 0x1d5410181fd09b2) (w 0xf403886190c36 0x2eba093c1b10096 0x245451b85590b7a 0x2b641d78127165a))) (q (q (w 0x484048811300aa 0x4861bd85f68123 0x2441e780890096 0x12fa048c11300aa) (w 0xf2c32384b309b2 0x472089c1b115b2 0x1d943bc85710cfa 0x12c01e81130e7a)) (q (w 0xc5c18488a3075e 0x154025809106ea 0x12c048837507ee 0x363431a40558356) (w 0x2edc02a41139b2a 0x12c0d5809106ea 0x15623087a28097 0x27a2048c4b70129))))) (q (q (q (q (w 0x26a04ac1db03b2 0x21ca051c0a308fe 0x28cc20a411d8b2a 0x12c0d588991686) (w 0x2d0a093caa1140e 0x281c093859b0a56 0x166a093c04b1006 0x12c5a18803081a)) (q (w 0x121c3018626825f 0x2741558a470a96 0x105403780a5025e 0x2d0c01a81ab1006) (w 0x1ac45e941418096 0xebc02588030a92 0x8640ca80d101aa 0x15e403780a50282))) (q (q (w 0x49c0d5852d082a 0x2d0c01a8803025e 0x10a447141278096 0x1bc036836b0012) (w 0x5065b4809c825f 0x4ac09880d3025e 0x3ec01a81271286 0x12c0d58b431006)) (q (w 0x6ac01a8140824f 0x2d0a0a0c04b1686 0x34c09741698096 0xd44a181310256) (w 0x6ac0a0816901f6 0x2c92097c04b1006 0x5dc002896d01aa 0x6ac04e8087014a)))) (q (q (q (w 0x37820a0c80300de 0xa242d4417780ea 0x212430c846d090e 0x4540a0807102ee) (w 0x1c0028a47070a 0x80c05282ab024e 0x6ac01a809d010e 0x12c401841500de)) (q (w 0x49e0258b43025e 0x4be02580351685 0x281c32083a51649 0x246c5e986f10c02) (w 0x11fc44989b9000a 0xa143f982ab08fa 0x250c09882370012 0x2da4206836b0146))) (q (q (w 0x4bc07d812b01a6 0x12c09388031686 0x26e41b581150356 0x4ac0698007081a) (w 0x2d0c09781ab01f6 0x2b7208ac04b1006 0x10ac05188490556 0x15e409781ab0056)) (q (w 0x2d0c08a84150a5a 0x29cc5a1402b8096 0x2c0c2bc412b8096 0x2d0c08a852d0283) (w 0x11545e541778096 0x17a42e585890bde 0xf6c05181e50052 0x2f4c068860501aa))))))) (q (q (q (q (q (q (w 0x6ac0b586190322 0x14b42208803025e 0x5dc424800508fe 0xac00381270b22) (w 0x12c5a18115082a 0xae30c8bd28053 0x212401488990d62 0x14b42bc859102ee)) (q (w 0x2d0c08a8527081e 0xa61d7804b024e 0x246c15a8ba50fdd 0x2f4c019820300ea) (w 0x10ac30c82110c3a 0x141c09789af1092 0x1644642852d0af2 0x49c08a8527081e))) (q (q (w 0xf540048b4301f6 0x12c401802907a6 0x2f4c22a85408053 0x10ac28284950c32) (w 0x32145e589af1092 0x14b42bc850701f6 0x16440148527081e 0x49c20a847f0356)) (q (w 0x12c5a181151006 0x1c45ac867e8147 0x2aec0958217092a 0x19c442485cd0856) (w 0x22644af864d135e 0x11fc01480a3164a 0x149c20a8579081e 0x45428385910a5a)))) (q (q (q (w 0x140938b431006 0x153a014c04b0356 0x24ba051c4b502ae 0x200c01480a3179a) (w 0xac42440a38096 0x18a420b8904822b 0x29403a82ab091e 0x246c08a4127813a)) (q (w 0x2a0208ac04b1bc2 0x1fc44d28503052a 0x4ae15a87670f0e 0x1d42428d6300c1) (w 0x200c031812b022a 0xebc53841158096 0x202412288df0726 0x49c21c81150406))) (q (q (w 0x18c60381ab05ae 0xec4018029125e 0x38208ac04b1686 0x140c098842706e6) (w 0x6ac08a807101fa 0x166c01d8575082a 0x56c0518a351686 0x12c4018029125e)) (q (w 0x166c20a88e8822b 0x15d408a80f70196 0x12c4018b430146 0x65406880d48147) (w 0x246a08ac06300ba 0xec04d812b8556 0x11847128bd306d6 0x6ac031846500b2))))) (q (q (q (q (w 0x4be02588031686 0x15d42cd803b1055 0x64c184816682d7 0x32c25a80c902d6) (w 0xa40d5812f125e 0x27e402588031686 0xa402588030146 0x24241f28cbc8147)) (q (w 0x2f2c5d1802a8193 0xa421784170146 0x120a097c04b0872 0x2f4c22a86051216) (w 0x21240258bcb0c32 0x14b42bc8507135e 0x301c051804b1686 0x12b427d41678096))) (q (q (w 0x13442bb80c882d7 0x6ac28184fb01b2 0x80a0bbc0d302d6 0x264c15581bd8552) (w 0xebc225805b07d6 0x23020e5c04f0322 0x167c11383b303f6 0x209c31483eb0406)) (q (w 0xbba0efc03f0556 0x2e941018bd30c32 0x77c04d8075010a 0x6ac0e580d10222) (w 0x18c5e58c071686 0xcac0f983291006 0x1c406c85790692 0x25c67b8c228397)))) (q (q (q (w 0xac10e4097904e 0x16c2a382a908aa 0xe40888191026a 0x6ac04280970136) (w 0xae40180631686 0x160430584cb1561 0x379c69182b50c52 0x80c30b876f17ca)) (q (w 0x72c33383b70056 0x29240868bcb09ca 0x301c014892f1686 0xff424a850301b2) (w 0x4bc025816709f6 0x24bc03181770146 0x1c460388030052 0x2d0c09781671492))) (q (q (w 0x3dc281402b8096 0x2d0c09781670056 0x2eb45e5402b8096 0xac3b380a3158a) (w 0x59c27d84950096 0x23c1ad402b825e 0x232c4a7405b890a 0x16c1a4807101fa)) (q (w 0x2124014861b0406 0x210c4c3864d0096 0x5a442b85cf18fa 0x193442480a31796) (w 0x348a02dc04b0af2 0x162c50786350716 0x12c2bc864d17a6 0x28c5e5884900b6)))))) (q (q (q (q (q (w 0x6ba02dc04b180e 0x504424408f81ee 0x112c08a40978096 0x10fc097c0a5013a) (w 0x25c0a0c503085e 0x28c012802b0356 0x5a4047892f00c6 0x12c02d88030052)) (q (w 0x1d46f08202812f 0x29404e82ab104e 0x59e03180d10222 0x12c5e584951759) (w 0x5dc08d89b282ef 0x4d4225809d0076 0x3f403881670322 0x21244978063012e))) (q (q (w 0x200c01580290356 0x23c05180250096 0x1c202dc16900b6 0x36407e833f197a) (w 0x20ac57283870d0a 0x100c204803b113a 0x200c014802502ea 0x12c0d58b430a5a)) (q (w 0x65c6028890812f 0x3f40388cbd067e 0x14b4014838701b2 0x2d1447484ba8237) (w 0x46c07b80cb119a 0x2d0c29688030052 0x31470f411b8096 0x32c46684ff06d6)))) (q (q (q (w 0x46c603416981ee 0x46e051805b0096 0x17406a844b0141 0x1c202ec063009e) (w 0x5040d580fd02ce 0x23c497806300ba 0xa404b811b15f6 0x212460388030146)) (q (w 0x6ac0158b430a5a 0x4ba02dc05b0096 0x165c5e9409780c6 0xc3c00782811446) (w 0xe424a80c5031e 0x6ac4b784ff025a 0x28c5e580cb01ee 0x11dc0128a9f0096))) (q (q (w 0x28c1b5806f0902 0x23a208dc559119a 0x13144fa412f8a56 0x180c2a285470bde) (w 0x2f4c2368455090e 0x29c00585ad14f6 0x121a0a0cbcb026a 0x105c0a08e550cee)) (q (w 0x3145e585790a0a 0x1bc0b481910a5a 0x1394097836b0236 0xac051804b0356) (w 0x32c02d88cd01ee 0x2552062c04b1006 0x29241b98537087a 0x4be038811b81fa))))) (q (q (q (q (w 0x3146038ad31212 0x12c05180250ab2 0x301c1db8bcb0296 0x298a0a0c04b0146) (w 0x19442cb8a0d089e 0x160412286030c16 0xb5c4e286931a46 0x2f4c09783b7116a)) (q (w 0x1dbc45a8579100a 0x301c08683b70282 0x942ac80c51796 0x4be02584e50146) (w 0x1fc24a8cd30351 0x1d9c2bc849b0a86 0x50602587f10f0e 0x113c30185bb0c01))) (q (q (w 0x2f4c2a2862309f6 0x150c5f48245092a 0x17342e080710732 0x1d9c5628141130a) (w 0x301c2ac8025025e 0x16c02580a31796 0x25c08884fe825f 0x1720a0c0d30982)) (q (w 0x34c096804f061e 0x6ac07e84ff0982 0x24bc401802b0146 0x4bc0258029018a) (w 0x4d41d7890880bb 0x6ac0a08191009e 0x18c603802b0146 0x200c01480c5125e)))) (q (q (q (w 0x174038812f0096 0x25e088809680bb 0x121a088c4e302d5 0x4b4088836b0c26) (w 0xa140068317061e 0x28430c80390076 0x14c027844b013a 0x28c01581ab0322)) (q (w 0x314497806300b6 0x4bc02588030052 0x6ac04b404f80ba 0x31449780a30056) (w 0x200c027812f0052 0x8dc098405d8096 0x28204bc039014a 0x3406a828d1352))) (q (q (w 0x140c213836b012e 0x16c01581ab00ba 0xa4062892f00c6 0x13c06980d1025e) (w 0x388a02ec04b1006 0xec006836b0512 0x112c04e80a10072 0x344069805d0a6a)) (q (w 0x24bc031812f009e 0xa402581ab1006 0x13e062802b0146 0x14d40cc844b0891) (w 0x1d9a02ec8030356 0x2a7c02e40978cf6 0x24bc03180a30056 0x13c4018029018a))))))))) (q (q (q (q (q (q (q (q (w 0x4543ac405d8096 0x35640181ab06c6 0x1d645e982ab10d9 0x80c06a80250c32) (w 0xac03a80850896 0xdac0518c0700b6 0x14b42bc85270a56 0x200c01480c5125e)) (q (w 0x1741d7804b009e 0x14c2d484868223 0x200c03180250c32 0x14c24341158096) (w 0x352029c80300c6 0x45472a805302fe 0x2740508123050a 0x18c02e83af0222))) (q (q (w 0x2f2c497836b0af2 0x149c295852d1006 0x12c0d580c5009e 0x16c01580a30052) (w 0x38c2015c04b1686 0x24bc01d8a6d00b2 0x20ec4ac87710b36 0x6ac0ae84b31442)) (q (w 0x12c4018b430052 0x940ca404f8056 0x6ac0ac806300a7 0x32c49e405b8056) (w 0xa4497876902aa 0x12c4018b430056 0x56413483ac80bb 0x12c015880300ba)))) (q (q (q (w 0xfa407281be8143 0xc9c196869b0d56 0x96421086c30d8a 0x23ec2478273039e) (w 0x1d442481fd1bc2 0x202403086190406 0xfc0b68b43021a 0x28e2f5880300c6)) (q (w 0x27421c89c909f5 0x118c02c841506d6 0x28416680a3089e 0xf541e9800d0072) (w 0x2d0c1c481ab00b6 0x9a4031804f1796 0x1740ac887700e2 0x16e015804b1006))) (q (q (w 0x16c069802500d1 0x174015804f1686 0x2f2a02dc04b1006 0x1d402d8bd3174a) (w 0x18c0ac804f00c2 0x12c401802b00ba 0x3441e9818e80c3 0xebc5f2891480d3)) (q (w 0x9414d85350106 0x3401c88df0556 0x91412f82650406 0x1a402d8bd3009e) (w 0x200c02e815900c6 0x6ac015804b1686 0xe4032809c804b 0x341ea805280cb))))) (q (q (q (q (w 0x94030805900ca 0x564031805b00d2 0xac0d5804f00ba 0x9602588031686) (w 0xd7449781591c19 0xa40d5806d07aa 0x12c4018b430056 0x14e1d4802a809f)) (q (w 0x1541458e551795 0x10542bc86b117a6 0x564012852b0a5a 0x200c01583af1686) (w 0x293c01240598096 0x12c40181590016 0x3f4560400b8056 0x2d0c027800d0016))) (q (q (w 0x14c02c81ab0096 0x2d0c401815900d2 0x2e02581ab0056 0x9a446f812b17a5) (w 0x1a400680390016 0x2d0c01581ab02b2 0x2e027804b1006 0xe444b823709ad)) (q (w 0x32c0348191001e 0x2c497815501ee 0x2d0c01580290356 0x2e027804b1006) (w 0xdac00782e70199 0x3dc06588e90072 0x24bc20a882b02aa 0x13c005806300de)))) (q (q (q (w 0x12c0d58b431006 0x1ffa005c02b0052 0x1c5c4934025856a 0x1dd2014c50d0ce2) (w 0xe4a015c737036a 0x1a7452d8247063e 0xd041f289250a02 0x197a025c3e9068a)) (q (w 0x13e065877d017a 0x103c2a9879f0b01 0x141c2c880d302f2 0x13c70e81310252) (w 0x2c01e809b014a 0x330c1bd82c90072 0x6ac5e983d907ae 0x191c56d881e809f))) (q (q (w 0xdac26780538aa2 0x2b1c70e81830882 0xf4401e800b0372 0xf641eb8cc30592) (w 0x16606c850717a6 0x16405f80c100a5 0x29e428380d90e1a 0x5f403781330252)) (q (w 0xe4027818d030e 0xf5c1ec8cc306f6 0x2f4c00581b90356 0x14e09a894c809f) (w 0x3643ba8a9f0326 0x24c1018c230252 0xdd406883f3058a 0x24b40d5806d1986)))))) (q (q (q (q (q (w 0x384a02ccbd3009e 0x26fc4e9803d045a 0x330c06881990ab2 0x24b400581ab13a6) (w 0x16e02c8bd3009e 0x16c1ba8aef1985 0x2f4c027892d0356 0xdd44b1809880b7)) (q (w 0x4d4226855906fe 0x2b6c32e405d906e 0x330c2838a9d0636 0x1744e98801025a) (w 0x2f43ba881f01de 0x2dc41b81570186 0x24b402c805b0196 0x2c0dc81ab009e))) (q (q (w 0xac5e9803d0fa2 0xf24661402b965a 0x14b41bf8afb15ce 0x28bc0b08010809f) (w 0x16649485a703d2 0x16e40f802b1359 0xf4027859500b2 0x1a42027c52d0e86)) (q (w 0x1d5c32585711916 0x1661bf88a3183a 0x25d4008806b0ead 0x13fc4dc80d901ee) (w 0x1f9416b8637092a 0x228c325804f00b2 0x1f44015852d06fe 0x42027c775007a)))) (q (q (q (w 0x13fc4dc80f700d6 0x1f9416b8b1f00b3 0x95a02ec03d0fa2 0x1a7c34e86c51b2a) (w 0xee402183bd13ae 0x3ac07283991212 0xb5c73c8df90276 0x18402e875680c3)) (q (w 0xac414879d0fca 0x20f43ba803d0fa2 0x26b440f405d809e 0x2c7c166851700c3) (w 0x13c41e802b00b2 0xd2c339405980ba 0x1d5c0158aa280bb 0xac2c3405980b2))) (q (q (w 0x16602c850700cb 0x1ac034caa30ead 0xac07d80f70022 0x4457e857a8023) (w 0x68a008c0590056 0x16142ae853d1596 0x20a43ce85870a36 0x1ae40f80598056)) (q (w 0x1f44027883d0022 0x101a008c775007a 0x229c36c83bf0c1e 0xc04585404f86c2) (w 0x1d4c101404f809e 0x1be3a6858680db 0xb041f940938ada 0xd1c661409986f6))))) (q (q (q (q (w 0x3446e981c30132 0x204c077802b0326 0x1dd401e87d10022 0x15642b887570386) (w 0x3bc0158dd28137 0x330c1bd87db1026 0x1f4404d83d907ae 0x70c0088775007a)) (q (w 0xac4ab85710eae 0x1f44008881301de 0x1612008c775007a 0x1d32008c0110056) (w 0x8404f409b8d42 0x105c2818103000a 0x154422784b50916 0x1d409a82c50aa6))) (q (q (w 0x1dd406f88890346 0x1f4401585850ab2 0x1cdc1178507007a 0x1fc4bf40218022) (w 0x860108064813b 0x16a032c4b30c55 0x2ffc3ba40218042 0x1cdc01e87d10056)) (q (w 0x4601082030022 0x2fba010c1450345 0xcb202dc0170032 0x8a43ec409f85ae) (w 0x39c27589448143 0x29612d82028147 0x2de3c780b11039 0x370419682cd09f9)))) (q (q (q (w 0x2b6c41140bd83fa 0x1fe41ea87ba8187 0x32e31784ee818b 0x972066c4b114d1) (w 0x128c3b640d3943a 0x1af206ac76b0ee6 0x45610281118d3e 0x6a2091c3e3100d)) (q (w 0x1aec34c8079028e 0x32f4196834b040a 0x32c061412985ae 0x3bc04f40c3921a) (w 0x10745298966813f 0x143441c80cb8b0a 0x265a095c71b0b0e 0x1552097c7dd0d5a))) (q (q (w 0x26744c841418ab2 0x28c526858482ab 0x1a542cf88a882af 0x2de42c5807f0b62) (w 0x32c5298aad08b2 0x1c6c2c2841d13e2 0x59e34f8b1482b3 0x12420b4cd8f10a9)) (q (w 0xedc18c416b9142 0x5de2e7802882eb 0x208c41c875f1079 0x5f6551874482f3) (w 0x1e940bfc0b11071 0x1ae40c5418390de 0x163c3508708830f 0x63e16a881e831b))))))) (q (q (q (q (q (q (w 0x1fa43e08d2b1595 0x288a0c8ce0b0fbe 0x1f944628a8d1222 0x157c4cb87df0fd2) (w 0x64e0a581451c16 0x42a0ccc7cb1271 0x4cc09680350182 0x4b643884828183)) (q (w 0x120a099c97b0905 0x2b1409941cb9b5a 0x2a9c2ad84a883bf 0x18a20f2c00b0372) (w 0xedc27b41e791ae 0x84629e8584840b 0x1f7c3c181330b0e 0x4b441141cb8396))) (q (q (w 0x1684312412d8396 0x4b40ef41cb8b3e 0x13c20efc1b7025b 0x12a40cf80790f2e) (w 0x14343de85810ab6 0x1e1c00581b9093e 0x77c3fd87ef0fe2 0x11442c3412d825a)) (q (w 0x1eac1a786a303bf 0x87634f86c48433 0x8b65e783ff0f45 0xecc1d882b9030d) (w 0x8be73a8024830f 0x1fc4bf87ab0e99 0x8de0d385870346 0xae403c807f109d)))) (q (q (q (w 0x93640a81a7056e 0x920f3c7b903cd 0x21bc29042578106 0x97646287e884b7) (w 0x6c088c111040d 0xad40f3401b8446 0x79e10187a50fd2 0xa1e04182b5143d)) (q (w 0x1874101887103cd 0x168431142898b5a 0x61c701428b8b3e 0xa260db8288830f) (w 0x50c436801b11dd 0x4cc2428b73028e 0x1e1c2d6831d016a 0x1bac28a85868037))) (q (q (w 0x62a099c7ab1a56 0x35143398b5f044e 0x28243e981330d7e 0x6c3e182d70c9a) (w 0x1fc43eb87fb0fee 0xa242d686190f0e 0x107c3e981288037 0x3bc5b289890942)) (q (w 0x62e00581b905ae 0x100410383050d71 0x114c22c8419083e 0x23bc33d82b3055e) (w 0x2d4242886d091a 0x6e4286818b00e2 0x1fec3fb801b0016 0xa243c387f10fae))))) (q (q (q (q (w 0x271200dc6190b5a 0x18740f3418b83a2 0x1e9a0f3c5790b5a 0x81e09d83b50642) (w 0x25042fd81db10e5 0x3a744a942279436 0x12cc4ec82270b36 0xa260418036844f)) (q (w 0x76e0ec81db0db9 0x21bc29084b30511 0x6c096861d0406 0x14820f3c1b703ce) (w 0x1624322428d8f1a 0x2824304864b0be2 0x4d4501428f8496 0x7343e342c18346))) (q (q (w 0x6c1138dfe85e7 0x121430c87d7025a 0x1fec12d81e7016a 0x107c088422783ce) (w 0x253427881470286 0x9e417f80008223 0x4440cd88d90ef6 0x143414d829f0446)) (q (w 0x1214113800b0372 0x1fc43c3801b0b5a 0x2d4127831d0ff6 0x18640f387f70fae) (w 0x69c04e81a28003 0x3ac07286a0813b 0x29740998111813a 0x1fc43c381e90b12)))) (q (q (q (w 0x96c3e187f70fae 0x113c2c484f88337 0x15644a0854d14aa 0x14345b284950b02) (w 0x66c00581b91006 0x1fdc3fd812d0036 0x79c00087c30c32 0x20c43d282568003)) (q (w 0x1f7c3c1822e8037 0x66e5108520825b 0xaa20f3c3490809 0x80a111c203048a) (w 0x1f1449042279afa 0x277440c869c845f 0x1e40d2425b8296 0x1a744eb89dd04f3))) (q (q (w 0xae407583ed0762 0x20541268123056e 0x80c29088170faa 0x1e94418801b0196) (w 0x148200dc7e91072 0x38bc0c341238256 0x1f3c16b8d0d0692 0x19ca095c8250f32)) (q (w 0x215c28a851b0cde 0x1fa43f185cf0c9a 0x157c00d41878f06 0x215c40e401b8b0a) (w 0x21c410142a99a46 0x1f2217cc001102e 0xbe4274881902d2 0xedc154850d0a42)))))) (q (q (q (q (q (w 0xaa6000801b0c9a 0x363c101822f0245 0x61c15485390036 0x19ba091c5eb0002) (w 0xd2442b877f0a36 0x19b41f6812b0ad2 0x6c091864d076e 0x6e2f58001030e)) (q (w 0x1612091c6d50265 0xb6c70181f9143a 0x175431a80b30246 0x29fc32686331612) (w 0x1f7c3c187e90fc6 0x92c30485f08167 0x4ae4c189908247 0x20f448a87770c0a))) (q (q (w 0x61e41887a51072 0x1a3c358879d0575 0x8a40c3864d1612 0x2cc1db8a83111a) (w 0x154200dc01b0002 0x1a3c2ac838d163e 0x2ce09a864d1496 0x1f0c2da84171491)) (q (w 0x1ca40ee8d45044a 0x147c29089811322 0x19c4283850d0a36 0x15a41df888b0ce6) (w 0x292c347887b0ada 0x19343eb87f10f0e 0x80c4ee897a830f 0x1f0c49088170026)))) (q (q (q (w 0x183445486eb1a8a 0x27dc28a851b0a42 0x1fc43c38b6d030e 0x215c63e85cf0fae) (w 0x1fec32680010fea 0x13419d401b8036 0x8be0808920830f 0x3bc14642a98f1a)) (q (w 0xadc427428d81b2 0xaee40a80790572 0xb6e25386a10dfd 0xbe626985fb03b1) (w 0x16142838559111d 0x136441142ff8b0e 0xc0600d87e9076e 0x248409980130d41))) (q (q (w 0x1f740a48145060b 0xc12183c7df0f06 0x51c0a1878f1032 0xc1e18383098296) (w 0x80a185c97b00a1 0xc1c1854087810e 0x1f72183c0010602 0x27343d9830b935a)) (q (w 0x1e0c0c887dc861f 0xe5c1ab81988623 0xedc541888d0f66 0x17ac4bd80790622) (w 0xc3c0d281a31612 0xfba0ccc3070602 0x80416f4301878a 0x263467289eb0292))))) (q (q (q (q (w 0x1f8c3ee87c10cfe 0x1f720a4c01b0002 0x158c16d43078326 0x11545ee86b50a8e) (w 0x68c0d2801500f2 0x1e0c3ee87e5060e 0x666272801b0332 0x61c00981670405)) (q (w 0xd6439780fd1242 0x2a0c1f6833f06a2 0x50c411878f1032 0x1efc1db814b028e) (w 0x59e0008199076e 0x1efc0a583091045 0x40b3812f076e 0x59e2af8334825f))) (q (q (w 0xb6e4e6814b0ff9 0x74405580f30f91 0xb6c0d183950642 0xedc44688f7021a) (w 0x3ce09784e50332 0x5263f48b090291 0xb6c4c68df70f91 0x4bc07985210292)) (q (w 0x4be15487e881e7 0x15642a88495138d 0x4d43f186ad04ba 0x3cc09a812f0a42) (w 0x1652097c0010036 0x39d431582030c36 0x12cc4a98505085e 0x1f7c03c83048293)))) (q (q (q (w 0x52429080e70f06 0x4bc0d181a501b2 0x43f480f30036 0x15cc232811c825f) (w 0x404154875b0e1e 0x1ea43c6883b1442 0x2de208ec1350966 0x14e441c81830342)) (q (w 0x52609d811d0a42 0x27141398d8f19dd 0xc36186d105ba 0x1c6c0c180ed0d36) (w 0xedc1f683511506 0x61c1014199863a 0xc36882dd1ade 0x1c6c0c180d901da))) (q (q (w 0xfb41a8833f063a 0x51c29c8199076e 0x4740a485210286 0x1684347411d8276) (w 0x408e413b8b46 0x47609780f30036 0x186c2278ce10405 0x166c20b85951132)) (q (w 0x254c282862b02c6 0x68c06c878d168a 0x4ec36741498966 0x8a407382fd04e6) (w 0xfb40d18395072e 0x4740a485211506 0x418e812f076e 0x278a08ec0f30036)))))))) (q (q (q (q (q (q (w 0x2be19481a7015e 0x1f043c1857d02da 0x28844ac82f701b2 0x14e400084b30f1a) (w 0x47433f801b01e6 0x1ab4160412f826a 0x4bc0a4c52101de 0x68c08e87c101e6)) (q (w 0x22642ba8746825f 0x141c20a845f1852 0x36406f857b0e4e 0x40f48595025e) (w 0x4743e080f30036 0x47407987c10292 0x3ec07b870e825f 0x36dc09a879b0f1a))) (q (q (w 0x81c3d983210b2a 0xedc1f6843b03d2 0x1f5407780b081ef 0x148429c87a51072) (w 0xedc1f688f701ee 0x3cc000811d025e 0x3dc290886f0036 0x4bc1db83ed11ee)) (q (w 0x400d80f3023a 0x1f0a07bcded01e7 0x50c09983050222 0x1f5c3f88787028e) (w 0x21bc17f8520823b 0x3cc07b87fb0036 0x3840328520825f 0x44435087c301ce)))) (q (q (q (w 0x69403f80790266 0x1fc43c3811d0346 0x6c07b87fb0fae 0x4079812f0b2a) (w 0x2de2032c1b70037 0x14343fa899f033e 0x3ce00581b90ff6 0x600d80650002)) (q (w 0xfc200dcdf50ffd 0x26b455a40658572 0x28ec53a40f789ee 0x1b9c3598433086e) (w 0x1961a28064823b 0x6ba097c07f1b15 0x28c37540ff81fe 0x52628585090f56))) (q (q (w 0x52c0b341638b0e 0x1ad445b86948307 0x161422a878b0842 0x1f8c3f285871746) (w 0x2720c3c7df0f06 0x148c4cc8433128a 0x1c040a381430432 0x4743df82b9056e)) (q (w 0xedc541888d0f56 0x132440c878f0cce 0x32c2f585870b0a 0x1ed20ccc78f0bd6) (w 0x28ec51b888d0b9a 0x142c0ac41af876e 0x6bc40f42078a42 0x20742c385070332))))) (q (q (q (q (w 0x407b89ad0fba 0x6666fb852081ef 0x1e3c40c825700a1 0x1f74333817484bb) (w 0x97440f878f1032 0x3de07b89ad0002 0x66618581830331 0x36470282bb13e5)) (q (w 0x161c12680eb0a0e 0x6643c788190f92 0x148207bc0f70616 0x4b4241419982ce) (w 0x38842cf801a849b 0x18741018083056a 0x1560ad80548037 0x1efa0adc4ab13c1))) (q (q (w 0x20941db82370342 0x1e84350425d8e36 0x69c0d1807f0dc2 0x29fc533845101b6) (w 0xfc30d851d0fca 0x1f1408d87850e4e 0x16143c187df12c2 0x132410385870a0e)) (q (w 0x4b42c285870406 0xfe29c80010fc6 0x2c4c28e81551505 0x46c0d7879d0e6e) (w 0x16142c3828b0a0e 0x6c01f89610c36 0x80a08dc00101ee 0x6c01f811b050e)))) (q (q (q (w 0x1c0c0d3411b81ee 0x1ba0aac25d025b 0x1a841db87ab0276 0x2ab4096807f00f2) (w 0x148438d8155083a 0x6c07b803f0236 0x165450382f8807f 0x161417f85070ab2)) (q (w 0x3fc037c4b30b0e 0x46e07b803f0036 0x294c07389450e99 0x2c40ab858681cf) (w 0x1c6c3ef87e3083a 0x107407380b082ab 0x161c2c2828b04ba 0x148438d8155025a))) (q (q (w 0xfc00d85390236 0x12cc01b401b81ee 0x2be05781a2807f 0x1e452c86a11429) (w 0x175c4c6812f155a 0x1f8c3e0841d01de 0x2152073c7df0f06 0x93c4e2411b9052)) (q (w 0xedc09d823682af 0x9e4350420781de 0x1d3455680ed12fe 0x161c20e87ab046e) (w 0x1c6c10387cf0f96 0xfba073c52101ce 0x36c04e40ed84fa 0x8143e040db941a)))))) (w 0x6bc08d42058036 0x1e7208dc28b04ae 0x81e0e781d3187a 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,1805962143481282566),(4,98967590600839),(5,1761313),(6,98967590600843),(7,98967590600851),(8,15705055338),(13,7084387494444835012639),(15,1121499123901980838),(16,409845160357314579),(17,70730241089731879131857010),(18,30225543778783187941187598),(20,8121024599),(21,15704342561),(22,14362787926),(23,869297543829495962),(24,74961887160650264221007992),(27,986403769262792718),(30,1581239),(31,8080642240878978785294),(37,2028401910404033157694465541152786),(38,100617059360889),(39,163352153338187453136410934093309165191192),(40,1925166),(41,85215305523222),(42,986401031759044747),(44,8633621220331205615647),(45,517972787932028935),(46,544999333566013481),(47,70730241085226080816947315),(48,128657491050528),(50,35737819226144),(51,75263638950656313262194827),(52,128653330300960),(53,8634058077742404395039),(54,136902150922286),(55,8486488680432086695968),(56,12214255649),(57,111611974221965),(67,9597673518),(68,810742502202245153),(69,19109640261642872821061423401869131782),(70,837769590611574838),(71,1035946122064060530),(72,1098996516981465202),(73,1837523629790388256),(74,9150395788766475239538),(75,105557814411311),(76,7121289985400442716313),(77,247614909666638241569009909766),(78,15089702383366273490966),(79,4243142982560062423071),(80,31339235852329),(81,15089837520492286959639),(82,102815948431406),(87,1825560482300198211860039007961110),(88,282281462117727544507394940950),(89,8080218903068862275611),(90,127005874454574),(91,569518308734706944346763288598),(94,3800421137985172791318),(96,534854782287988422920432197780),(97,5030577388247358108008081149845526),(98,68613440133636077340803186),(99,950359589014364275),(100,34759015656392787813941270),(101,284758249370291901881597034527),(102,1121520566727778418),(103,702628070041542716),(105,2028471238975537200638735772024857),(106,8486484176280622923806),(107,1103506163989913714),(109,37360973785110853858293901066733011319185056456714),(110,616567892599378012461369319538),(112,136354878382214),(113,4464630028179209642009),(115,569517102465632822892859490335),(118,4427677980589633585184),(121,9150620994031644319775),(123,8043645209524763361311),(127,1035946124077326450),(130,126450682683407),(131,117660697501847),(132,6899902034917157068915),(136,123614842019113204191584266),(137,1349352994639156642906103900454243700136312866),(138,252553672137058329290067755014),(139,544998784011919398),(141,41376967987477617021950869952329416735),(142,14499591251382441246796),(143,6862706757209615163430),(144,12953395353),(145,58830449238061),(146,1116978477212639263),(147,7969930299076676518024),(148,164715775311125497603479633633888740458502),(149,1837528028508094557),(150,47830903545870),(151,30238717501447),(153,224308493058080),(156,15089589791726120427526),(157,827452),(158,8043464980325101428760),(159,75262753529471965063405583),(160,986399379404070995),(164,30226429402642711094485015),(166,128657490796574),(167,846779546564911218),(169,222846737750257574251306500102),(170,569508637328150027315110477855),(171,481920898216378415),(172,4665238966182080495840415464030239),(173,9187514497032605311176),(177,3689740646603336966167),(178,8043622688235273388188),(179,968323949811458074),(180,34760528474059916022571040),(181,136353804632118),(185,842273747042017394),(186,297140067762403910381937639456),(187,8121016407),(188,9150639029331210207319),(189,117659959230487),(190,100066027552800),(191,41210733120681299079371574772901339158),(192,463918595878346783),(193,968323951623405599),(195,70730646787449275476607007),(197,35738087669795),(198,34458297014635613919461382),(199,4746623619338085475045127645052959),(200,5030498150409710787715695613566999),(201,614088988508698327964086165531),(203,9187460449436949430387),(204,6862598670267191648282),(205,8117553783015513931862),(214,842266599142613106),(215,9187451385055103377440),(217,788225053955506311),(220,14362001441),(222,792727004046802990),(229,827440),(234,534855082268629758326092873778),(235,94018043199622),(236,98416089710726),(237,8080642258478279213170),(238,14905419600110310195234),(239,1837523628649087001),(240,95117554827398),(241,99515601338502),(242,284756435612632072926146060306),(243,9150639005131686223927),(244,8338914727845095194738),(246,869297544232173725),(247,7084387425724754419744),(248,194621209362531),(251,102264782405665),(252,544992186337779753),(255,14629994526),(257,1425454),(258,69822550470174407750058015),(259,1916963),(262,1121499123834781831),(263,9187518983037898793074),(264,30226503198626205187432475),(266,986391133066977378),(268,247607655004771797482921525273),(269,98967590600871),(270,1346594981489491974),(271,1035927981531652239),(273,792724803412148267),(275,792727002435403815),(278,71032509456158425533882522),(279,1035946124077359225),(281,126455515504777),(282,1035930179346415677),(283,30226355489565626689904662),(284,8043618171432110120982),(285,792711609139134497),(286,56219293610941029929926678),(287,136905573990569),(294,8523233467322524237855),(298,10994520702001000833034),(299,3689641574558494621727),(300,10994736881380184383498),(301,4421711386238358975924283461820422),(305,119859720757280),(309,517970588104056854),(310,1053937981860438154),(311,1053944578930204810),(312,869296444452053131),(316,17594266632203),(319,7121285482350571135129),(321,963856092365529116),(324,986403770269433887),(325,101),(326,66195551506313385737445399),(327,801703413015863341),(328,8338910223695779127410),(331,136349643120670),(349,2028401910403959276134331989483526),(350,8043600154838469697559),(351,71031291813405979613388946),(352,8080070268882895757334),(357,8486484121854327742506),(362,32342455289248690072731679),(367,34456525915544701768908806),(368,102816081518622),(369,828762948898177171),(370,100617462112370),(372,102816485367922),(373,7969862735735947444372),(374,102816619585650),(375,9150620994031711543329),(376,102816350888050),(377,35737282363427),(378,819754100241612915),(380,579424250811919991410277793906),(383,1058466323384647712),(384,35737349496864),(389,119859250151456),(392,614084152805726096080106676247),(394,121508719665298),(396,297140067762403910382004748320),(401,6714907603197489315871),(408,824258247879999602),(409,66527366406166),(414,102816619323506),(419,869290946961055897),(422,1121502420826038302),(425,299611715936415142285970522137),(426,292759817054060569),(436,481935193411117087),(437,14228750536),(438,1116998822071083160),(444,1121498023584948377),(449,123614694350583922761637902),(460,517946396431958042),(462,1017931725836279922),(465,7718191139),(469,7181180975),(485,136349911769116),(499,53199119357155449502810247),(512,2332724718724998253256490438705158),(517,53199193202680189032800391),(520,136902151209129),(521,123614399202678192780468234),(522,119311441690777),(530,1468229559387766856),(541,986406528108871734),(545,66527366406200),(546,53198934889711962890010758),(552,1837523629521862681),(555,8121049180),(557,481935193410887691),(558,12175328519691929477130),(565,1121496924475826326),(569,5167775776),(573,9187320822454533054599),(577,1892398),(578,105557411618831),(584,12214534198),(587,31133529613766840287412230),(588,9187514495383136436339),(591,50033617788947),(594,12470404365078758055954),(596,30226503189646493857497102),(598,118211795902578),(599,2312410113914579781912430284816390),(601,120410953375858),(604,120410684416114),(606,6936696433976766726171),(607,981870486713802783),(614,1012665177679206340555211800601),(617,124258908258418),(618,842258351797813276),(621,842273745968218226),(623,14564114486),(624,986406524954755104),(630,1035927975759634514),(634,7248355399),(636,7181451338),(648,299616552377612918190896381986),(651,986394433817034909),(652,1035927976699158551),(656,14362820694),(658,136903762043084),(663,544750443698991235197847158899),(665,9150639008433576607804),(669,58336574272455841167917078),(670,247616118740090355583956541467),(688,1116972981198831730),(693,1837523629790265373),(695,842269349062525062),(700,136352327729185),(701,986407080079573106),(710,194620672491619),(711,194621209395299),(713,129208120270962),(714,15705358563),(722,136903761952921),(727,3984960645111929495594),(732,1035933475532374049),(735,66528171876381),(738,70730646814484620961644594),(739,98968060395688),(747,391843406298734606),(750,297137347494716228791800496162),(752,1116998272918429726),(754,136355080093896),(758,7121253958802984001682),(764,17531121683048928624328710),(765,1053963273782313099),(766,1049465171444301974),(776,120410080493656),(784,1121502421832769696),(789,9150602992287317287026),(790,1837523629655719961),(792,106114953125942),(797,58829979476015),(798,995408228329308296),(799,2028461336663004930983957629059078),(801,13355048991),(802,134155586650226),(804,1117012562409250891),(810,1117019164310503472),(811,544998784011919447),(812,13724918087124272185396),(813,136905641074802),(818,136355885252788),(821,869293696008708231),(827,1663046),(828,8080619772908620996630),(829,4698005535),(833,1121530463204606041),(836,869290946692645017),(837,120406858768398),(838,1121502421831860254),(842,1751918947952836614),(843,66528171671602),(846,14315123789751604543522),(847,1823976541990764550),(848,1841990940500246534),(849,15089887040847405711394),(850,247609769776351845349909970950),(853,3318049),(854,1117010367815032890),(855,14647165183078376472610),(856,66528171876412),(858,409868250168680467),(864,3186987),(867,3350827),(869,14462535611105562427432),(870,120406858620960),(873,136354072559709),(878,1017933926738837618),(880,2028471242300489109506482273075206),(881,3187015),(882,10994750418568285085706),(885,1837523629186318408),(886,3318099),(889,80273610948638),(890,8080516178031825715357),(898,1117019159143055390),(901,36271648796553706417479720),(903,1116972981198831736),(906,9150580471538992431218),(908,3357699279667662995487),(909,15435751459),(912,136345280577566),(913,116004315774998),(917,788225052746457119),(918,8486367031561879601216),(921,842273747646120104),(924,63229100089435),(928,1819518574713471015),(929,1121523865061171353),(933,15704219683),(934,1837523629521952844),(937,136902151102617),(944,102816485187731),(948,842271545871089778),(955,1012667294590757331856315924512),(957,481917599077490714),(964,864771402066083904),(965,14315155341340563955801),(966,986406526230118514),(969,98967590625448),(970,123616354697175890575892514),(977,986399382491603098),(981,630816),(982,1747451637243011144),(983,119856968712225),(984,128655343173680),(987,3691274262),(995,35737282363430),(998,69823546729544850863652978),(1001,264949393729525270725957795871),(1008,8043744285425212391538),(1011,247615514129584084828515721234),(1013,1121530463070650568),(1025,12886179873),(1029,74962034928281280326819930),(1030,119861129666661),(1031,102158438020456770957393938),(1032,2434171435411844288752491644198946),(1037,869296444452053127),(1040,810742502201352207),(1043,98967926202507),(1046,1121502422638174368),(1047,9187451427393482580082),(1055,1017928977057505394),(1056,15704326174),(1057,6980165667),(1058,6863017558367844589683),(1059,1117019161626460249),(1060,126456722931745),(1061,409860003831472150),(1062,116010826260627),(1064,8486371567602402451558),(1066,284758249259498832056902074400),(1067,66528238952536),(1068,8486484160886587252763),(1069,105563586011200),(1070,2150183024433192946639856491315210),(1071,828762947018973298),(1072,463901001410535466),(1073,103366643605651),(1074,35737886384160),(1075,1121523313761656947),(1076,1040450275608043655),(1077,117270269065095413030780960),(1078,481917598943272974),(1079,8120885280),(1082,544971292731129894),(1084,136355885252793),(1085,66527701721141),(1086,299615947840983674831650521122),(1090,6641625096038660710431),(1091,842273746773524594),(1092,30238650343438),(1094,35738087784480),(1095,8670960626972531286130),(1098,2176963522319282823190),(1101,986407080079966322),(1103,1053962721878720659),(1104,1117010367546597430),(1105,1121530462063755417),(1106,124259646742642),(1107,2434136759790973803798492227059736),(1108,1747451636638908488),(1109,846779546632380530),(1110,8634062631376791371932),(1112,824241204979908742),(1113,63228495716405),(1115,50029926801419),(1116,8486484121852985401366),(1117,35737349390365),(1118,66527366266918),(1119,1017933924591100018),(1120,247605841542286926641138581510),(1121,1053905541636317214),(1123,8080637785666051260531),(1124,8634062633022300176498),(1127,1035930179346415643),(1129,69520318695538267999698986),(1130,842274297670213779),(1132,481918149437284378),(1133,32040223987486664046477382),(1135,792727553399939208),(1136,8486484158686758821927),(1138,102816753819802),(1139,517972787127312415),(1141,264949393471234821048244518918),(1142,136347294523422),(1143,481917598876090382),(1144,3732409073848838952774638649884808),(1145,9150639008432972570679),(1146,986400482137440410),(1148,684613667639451678),(1149,463901001343385614),(1150,463924642386993199),(1151,7785512989),(1152,65288783458239154064924822),(1153,19442048741961762173820298255419981834),(1155,990912328639144083),(1156,517946946456313882),(1159,292766415130632240),(1161,122105197364106410368237602),(1162,7181402172),(1163,74962034734607802572284018),(1164,124259109585010),(1165,876592),(1166,9187514477788735529075),(1167,103907808657450),(1168,126456119214201),(1169,8634112159971199967296),(1171,8120926295),(1172,9187464955233519591538),(1173,972895731106128019),(1174,106115489931417),(1175,864771402066083873),(1176,106115221422129),(1178,986399381619105906),(1179,8633923006042299809964),(1181,100616656593031),(1187,842273747041992818),(1188,869297544030929050),(1189,106115221528736),(1190,25840603840534),(1192,1017933926738862194),(1196,120410617782426),(1197,1121520564580032626),(1198,100617461899411),(1199,66528171720760),(1204,1103484175300837491),(1205,7181131805),(1206,842273745229897842),(1208,264948790447220592726694248454),(1209,1116995524207435890),(1211,9150638968851158327395),(1212,4021768550023289962530),(1213,25840670990362),(1214,1099002566443196530),(1215,15089702383366206349318),(1216,222657816272968),(1217,7248601161),(1220,396364600662482975),(1221,47833453879321),(1222,391843406298734618),(1223,134705007009907),(1224,224307083714632),(1225,35738154893359),(1226,70730241085215083955568755),(1227,6107627552),(1228,1010191112391569780621380780042),(1229,1035925232752582790),(1230,15089887047994768236578),(1231,56630755123222),(1232,846779544618819698),(1233,9187577553474769576146),(1237,2150183024130998385228195511517224),(1238,745504),(1240,1117016964818419826),(1242,134152365400178),(1243,7181254691),(1245,106115422871709),(1247,1777756),(1248,136355885252797),(1249,1053939631262097546),(1250,35738087735338),(1253,14942074387581001416719),(1254,8043618185727237677083),(1255,1121520564311597170),(1257,106115221528733),(1258,1058466873409683661),(1261,986391134678147211),(1262,14351832620417824284678),(1266,869297544366366874),(1267,1121530461929537689),(1268,1117016964482875506),(1269,391843957598208031),(1270,986403780672577675),(1271,126454038577185),(1272,6912925770),(1277,35737819283481),(1278,1121523313090437255),(1279,136902151053472),(1280,126449676247070),(1281,8080367507011749019670),(1282,1053958323832209555),(1284,63778855542829),(1285,15089887047995372142626),(1286,297135835857889432578000748568),(1287,517972787932651562),(1288,1099002568590942322),(1289,70729097265501268822294642),(1292,9150404801464227528795),(1294,30226576909058350736801826),(1296,990912328974418034),(1298,842274297670066290),(1299,247613398103517339262421909510),(1300,98967926202398),(1303,8338914727844826472562),(1304,118761685434439),(1307,7785504828),(1309,876648),(1310,136902151110809),(1311,846779546565165170),(1312,517963990765395997),(1313,16624574905800796888358939),(1314,842274297670320242),(1316,972895730301067417),(1317,66528171884636),(1319,6899902032168378056819),(1320,7785504860),(1326,58830449238027),(1327,8670956105778502656114),(1328,463903200903553035),(1330,32989308665867),(1331,58830449516621),(1333,8670816494190054449266),(1335,66528171876444),(1339,391845606865551379),(1340,75263159303789047847223432),(1342,968391028141899890),(1343,8634112156672665083962),(1345,35738087718944),(1346,7181180957),(1347,1058452027854921882),(1349,116006262300722),(1351,8634112154473641828406),(1352,990912327095312498),(1353,968374537346556018),(1354,6973707030560253460595),(1355,4243161013453393764378),(1356,3948067134974747607087),(1357,14905446625006609326090),(1360,986406525491798130),(1361,262173),(1362,6936818045460960821362),(1364,1121523314298642585),(1365,869297544567668850),(1367,712789),(1369,1121502421899804825),(1371,6936818044912748806259),(1372,5167644686),(1374,698088180959928345),(1375,869297544567799922),(1377,8120918103),(1380,119858981683232),(1382,1121515067424546930),(1383,990912328303599755),(1384,247715023881977881),(1386,134704335847539),(1388,102265050841121),(1389,517963990832963606),(1391,55315034689386229911437448),(1392,98414411800658),(1395,1121523315305357481),(1396,247607352588871974385875222562),(1398,986394433816969373),(1400,74959009171304197057134617),(1401,6752210968943274762301),(1405,1121515066619011186),(1406,1777696),(1408,59379802398749),(1414,1022419930287661190),(1416,517973337956999210),(1419,102816485294234),(1421,7181254698),(1422,70730646787462470421659686),(1423,116006597845042),(1425,869298094323531929),(1427,579425458483194323611368767535),(1429,579425458704555252495883436079),(1431,4243233054552609906714),(1435,6751801091344908419103),(1436,106114751733806),(1437,842273747645841542),(1441,12886147105),(1442,1035946125889290374),(1450,8634058061797875220506),(1454,11031603344631304355874),(1455,517946396499173414),(1456,29922832695026112912244742),(1458,396364601467789343),(1459,66528171851832),(1463,32439284441130),(1465,25840670990358),(1467,5905817625),(1468,6912925710),(1480,824256600088977543),(1482,1035945574924869696),(1486,105556270727206),(1487,224308023312483),(1489,7181393990),(1492,1053962723422060682),(1493,968374537145409671),(1495,14631010397),(1498,53199082463666751589662856),(1500,6789163015433339715732),(1502,15704367134),(1503,7969961829223346929810),(1504,96217066496030),(1506,96218677321863),(1508,1121530463070388391),(1509,119859653066785),(1513,128655746220065),(1519,990912328639144093),(1521,486447590205251631),(1522,14630494238),(1527,517972787932479526),(1530,136349643120727),(1531,136353804386393),(1535,247723820176367641),(1538,1049465171511795922),(1539,105565598990369),(1542,106115221545120),(1543,869298643206905886),(1545,1121502422503882782),(1548,115459191160925),(1549,1053937981793214605),(1550,1121502422637977753),(1560,517972787999858726),(1561,468430991934283823),(1566,7181451306),(1567,2028399433919380983149711151349784),(1569,1117021365884239977),(1578,968375087236792473),(1588,124806650757288),(1596,1116992770998689846),(1597,1121502422705234089),(1598,66528238952504),(1602,990912328102273181),(1603,869297544769044510),(1604,106115557187614),(1606,1058466323049701515),(1620,136903225057464),(1623,968374535332282392),(1624,120410617364555),(1628,15503015966),(1630,517946396499173398),(1632,810742502202212376),(1640,8633913996085943459883),(1645,1035926881885814886),(1646,9150620988537844391975),(1650,391843957598109727),(1651,869298093987987513),(1652,35738154819616),(1661,26391433494559),(1665,4280162589091381600311),(1671,106115489980576),(1676,517972787932512298),(1682,90068884532268669761585190),(1685,8120770592),(1688,6863017558368784269427),(1690,136353804386336),(1692,7181246496),(1693,16949685320931284596141119062757670946),(1703,12175328519692801900617),(1717,1810464),(1719,481918149437308975),(1720,106115020071065),(1723,106115489980573),(1732,7121235932301658308630),(1735,35738087710752),(1736,106114684526649),(1737,806203161198420015),(1738,544965794837422121),(1745,101709188136991),(1749,63229100089386),(1756,391843407305375775),(1758,85215305531423),(1760,463924643527843887),(1764,10469244958),(1765,5839069206),(1766,864726315981602838),(1769,95659659354134),(1772,9187577548526832779416),(1774,100059182391311),(1775,5838733337),(1776,463901001410535438),(1778,4243233078744013266991),(1779,7248289839),(1780,828762946549137542),(1782,119859652853792),(1786,3154403342),(1787,409875398806208543),(1793,544971293066715168),(1794,8043744286519219970071),(1796,35737886392351),(1797,6107537440),(1820,824242854582894622),(1824,851283145185796126),(1828,4243192539750297198647),(1837,297137952068374072137322389544),(1838,34760011924706101771378719),(1843,4243233079294842822703),(1848,106115422855328),(1850,102258474082319),(1857,981883686357368922),(1860,10470228001),(1861,9150566947541339070491),(1867,136902151053469),(1868,106115221553309),(1877,8043649714780571410522),(1881,47831910178841),(1890,14631010336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c10385070235 0x4102824d0c32 0x12440a482368237 0x5263e587c10efe) (w 0x3b405787950e99 0x1f7c3c18aa30f56 0x4d411640af81de 0x148c1698431072a)) (q (w 0x1c0410c87d106be 0x1d142ac82b70dae 0x15a408e8229035e 0x2a8c2c28a830f56) (w 0x137c248808d076e 0x199c3e587c10efe 0x2832046c4e50a72 0x1262069c4c901a6))) (q (q (w 0x1614069843102b6 0x161c3d5850700ca 0x139433387df0f06 0x6bc0b440ed811a) (w 0xa2c0adc5870a0e 0x46c073808d01da 0x23600d80f70002 0x37432d86790f99)) (q (w 0x15ec44d80d90b76 0x256206ec1e90966 0x14b42928727157a 0x37621d84b301ba) (w 0xdc103828b0575 0x3742c984b3025e 0x6c07b843b03d2 0x148206ec001011a)))) (q (q (q (w 0x73c0c540e78292 0x1fc057828b0576 0x3bc16080ef034e 0x16b406e852101ce) (w 0x6c07b85390cce 0x1f2c0b140af8002 0x2c421d85210efe 0x1f3c3bf843b0a42)) (q (w 0x73408a40b18a72 0x3a5c75540dd844a 0x3b642582391aee 0x35a08acb730406) (w 0xbac45189d30b76 0xaf4741837f0e86 0x13fc281849506d2 0x36401e8acd15ce))) (q (q (w 0x14b44cb82bc81af 0x4406b811b8a0e 0xf418581150c32 0x84705809a81af) (w 0x1e0c3ee8587025e 0x68c08a80410fbe 0x35c29080ef034e 0x1e3c04e81328137)) (q (w 0x212c411884b1032 0x64c0d140d78136 0x26c06b87dd0c32 0x4444bf827881af) (w 0x208c3c788190266 0x26c0a4c0eb135a 0xf406b831101ae 0x26e01e8ac90136))))) (q (q (q (q (w 0x1a041bf81830579 0x13fc24a86370c96 0x148406c803d0236 0x26c16b811501de) (w 0x18b43a9872681af 0x2dcc01082030d42 0x45645b87830fbe 0x13fc17580bb032d)) (q (w 0x1484393850706fe 0x36407780df0b0e 0x35c3ee812f022a 0x5c09440bb8136) (w 0xcb474581430f1e 0x69c0d1884b16e6 0x26c2d6814905ae 0x1eb4435409b8176))) (q (q (w 0x22dc0c880210d2a 0x1f746958e0b025e 0x26c3ef87830fd2 0x2b22010c03d0176) (w 0xb52010c021007a 0x1bdc246845d0516 0x25ec55c897f028e 0x14e424180831bea)) (q (w 0x69205dc0eb0137 0x4cc35080790d4a 0x39469587830fbe 0x8405d87e901d6) (w 0x35e5b984828177 0x143416040bb8176 0x26e097809a822b 0x1d4c28186430405)))) (q (q (q (w 0x148404d87270a5a 0x8406c80ef01be 0x37419640218176 0x26e16b8cbd0286) (w 0x80a010c02101ad 0x140c20b861d0cf6 0x2ec0b185208177 0x137c3bf87cb01b2)) (q (w 0x8606b8021007a 0x2e7a05dc65b13cd 0x93c4db85f50d42 0x376296874281af) (w 0x22a08dc1ab1819 0x22e14d886d0b1a 0xaac14a891f07e5 0x163418186348253))) (q (q (w 0x1c24094886d0116 0x27c0fd81f512fe 0x6740a1833f0f6e 0x16b416b823d0652) (w 0xf403880ef0356 0x22e010800b0372 0x107c5b284710dc1 0x1244c485810832)) (q (w 0xb6432586368253 0x107c1bf81530d02 0x19ec28386ad09ce 0x8f424680490252) (w 0x1e0c73a81b103ee 0x1c4077808b0fbe 0x8400581b9007a 0x51428484a8825f)))))) (q (q (q (q (q (w 0x1f7c3c18e7515b6 0x3bc045812f047a 0x2c0dc803d00e2 0x63a045c4830042) (w 0x3bc0a587b71032 0x27aa097c00b0372 0x14244544149867e 0x10645b284530b42)) (q (w 0x7c4407849517c6 0x113c38486ff0aae 0x7ec06b89dd12fe 0x51c0a187b711de) (w 0xac0778135033a 0x253429c800b0372 0x16b400581b901de 0x8403882030116))) (q (q (w 0x4bc4a6408b807a 0x22c00581b901de 0x80c010803d00e2 0x1d0a045c61d0c32) (w 0x1e8c28386ad0bbe 0x6e4246844f0252 0x1f7c01e80710016 0x22c0fb8ad90f06)) (q (w 0x3bc0d481350042 0x2c0dc803d00e2 0x80c0458e750042 0x1f9c284812881af) (w 0x3bc0d48145091a 0x1c406b87dd1cea 0x1f7c00581b9007a 0x80c010808b0f06)))) (q (q (q (w 0x334461e40218c3a 0x1f4a045ca8f0fa2 0x290c0e681fd104a 0x93c04582d7165e) (w 0x22e0088021007a 0x22c06bc1e901cd 0xf401085950406 0x4be41282d481cf)) (q (w 0xcb41c6813b1181 0x2a640fe82b3055e 0x440a38207025e 0x175c03e898d01de) (w 0xabc46041458406 0x51407341638566 0x80c04581e90a42 0x39e010803d0b2a))) (q (q (w 0x93c47d87b7025d 0xaac673832a828b 0xebc0978a9903fa 0x6743bd88d903a2) (w 0xf403881ab028a 0x39c0a2c07101de 0x165401e81e90a42 0x80c04580110042)) (q (w 0x1f246fb81988117 0xf404580e7939a 0x1e3c40c82d482d3 0x16742d941838296) (w 0x74409781630b3e 0xc9403b824f0532 0x68c3bd81a501d6 0x4401081690306))))) (q (q (q (q (w 0x6e2045c08b0406 0x80c045800b028a 0x22e0088021007a 0x113c31c81411229) (w 0x36ac27c8391071e 0x35c09a87cf151e 0xf401085950022 0x1c9455987d4825f)) (q (w 0x18fc16281c50b9e 0x12440be8a3b0f56 0x22c0088dab04a6 0xf43bf87cb0f9e) (w 0x69406b80150042 0xf42ca812f0346 0x35e01e80e70042 0x181405987531071))) (q (q (w 0x1292059c0210e6a 0x39e31c8635098e 0x25fc37f80b30b16 0x52c07780eb01be) (w 0x2ce10382d70286 0x1d04303824b1621 0x1a7c04d858b0c6a 0x69c65e832d002e)) (q (w 0x51c14982070166 0x2aca00bc2d70286 0x20e40e18afb10a2 0x26e01088cf0e6a) (w 0x2ce30286cd0be5 0xe3c1258903146d 0x50c0a380b30722 0x26c0088207026a)))) (q (q (q (w 0x45450185070a1e 0x5c0f4852101de 0x22c0088595007a 0x5e09a802101ae) (w 0x206404dc9910b09 0x3b445e8e8a8167 0x3ac10081a70032 0x18144c180b312fe)) (q (w 0x52c00b88590f1e 0x8406b808b0022 0x20e42fe80dc802f 0x19342ed805c8033) (w 0x70c34e80990032 0x209411a87350776 0x39c2c583af0a42 0x94c34a80030df6))) (q (q (w 0xb5c1cc8275039e 0xf429c81e91212 0x59c40e40198a42 0x266350809a80bb) (w 0x26402280430be5 0x18140b389831032 0x44103809b834a 0x1740d180eb01ca)) (q (w 0x39407580df0032 0x26340d1852101b2 0x22c0088595002e 0x336a00bc02101ae) (w 0x35c41a381c30d12 0x5c04589ef119e 0x113c68c40198042 0x125448185570496))))))) (q (q (q (q (q (q (w 0x27c31c8635039a 0x2c0dc82d70b16 0x51c09a803d00e2 0x10740dc40b38286) (w 0xeec32c40d78016 0x14343888a51122a 0x2624376857f0a12 0x6e407780d7101e)) (q (w 0x2cc0a1814b00e2 0x5c008803d0016 0x5dc74540b38032 0x6405987af0ea6) (w 0x5c005808b0372 0x3bc29d40198296 0xddc3958cc08167 0x35e08d837f06fa))) (q (q (w 0xcfc4f582cd1362 0x1c400581b90236 0x2cc2ca81b5007a 0x6e401e80710032) (w 0x22c00b81ab0016 0x6630d80178042 0x2d841818a8b006d 0x37845af82470452)) (q (w 0x39c2c681fd11f6 0x37d44bf87090dfe 0x17ac0a381430342 0x2dcc07780eb0a72) (w 0x6410182d7002e 0xde00c820312f6 0xcfc0e389311bc1 0xcb45af81a1057a)))) (q (q (q (w 0xf40a5885911c2 0x25ec16b80210406 0xde00c8203006e 0x22e1c8816310c1) (w 0x25ec09a828d16e5 0x3a2c2e680dc8167 0x96c2c783430b66 0x91c1598709064e)) (q (w 0x23ec6f0897f0722 0x6840758e05057a 0xf401088e110b2 0x22a076c14b0f1e) (w 0x3b40d3832d00fa 0x51c42c88e11032 0x22e010803d0296 0x25ea076c1d30319))) (q (q (w 0x17ac01b80b30116 0xde00c8203002e 0x27346ee868b0b09 0x80c4bd8203026a) (w 0xde01b8019007a 0x20e428681290919 0x6e2045c8250f32 0x62409340b382ee)) (q (w 0x141c060803b1952 0x4a42ab85530f46 0x233c1bf848d089e 0x6e40d5882513de) (w 0x8401e800b00e2 0x23ea01dc19d026a 0x22a060c1fd112a 0x2c03881b90076))))) (q (q (q (q (w 0x3040ce8021007a 0x6e4077819d0f6e 0x2c00c820300e2 0x253201dc03d006e) (w 0x80c01d808b81de 0x1c400581b90032 0x208a00cc03d006e 0x1ebc101875302ee)) (q (w 0x6740a588590182 0x6403881b901de 0x8401e80370016 0xee00580b28033) (w 0x6430d808b0405 0x1c400581b9002e 0x35ba00bc037007a 0x160a00cc2d30776))) (q (q (w 0x18dc25284c3098a 0x91c11481dd0606 0x7f447d8de116be 0x1bfc073859d0b1a) (w 0x37d44bf869f0e12 0x52c16b80eb0342 0x374c0778143028e 0x6e201bc2030bd6)) (q (w 0x22e038800b0116 0x47413985d30d95 0x1f7c3d88dab1476 0x16142648a670fca) (w 0x29fc1f081870b0e 0x8400b87e30fca 0x5540cd40b38526 0x161410885590fba)))) (q (q (q (w 0x4d43c187df0b0e 0x5c01080b30183 0x49e0f4830a823b 0x4744c685210166) (w 0x8401e85950f82 0xb4447540b3802e 0xcb403e811d85b2 0x3743934129834e)) (q (w 0x4a407780df0a42 0x17342e987e91b56 0x1f943ef8b27022e 0x1f8c01e87c103fa) (w 0x49c29040dd8042 0x1f04010859501de 0x2cc10180dd007a 0xbf416f4127802e))) (q (q (w 0xcac03e8077025f 0x49c0d181a7065a 0x2cc10181fd01ba 0x8401e87c10fc6) (w 0x15fc52840b3802e 0x191424a864b16ca 0x165419682cd09a6 0x6e407780210fca)) (q (w 0x2cc01e87c10016 0xec3f440dd802e 0x7f4093c2030ea6 0xf43e087e301ba) (w 0x5c05981f70042 0x36ac21188ea81bb 0x2c742e982d905a2 0x1f7c0fe8b27065a)))))) (q (q (q (q (q (w 0x49c3f287c10fc6 0x6e40fb80ef01ba 0x1f043f180b30016 0x2ce0108017007a) (w 0x1f4196812f0655 0x2a6a03ec04103fa 0x378402382730d3e 0x39407581a111f6)) (q (w 0x11c73a81a4808f 0x2cc2f587e30f06 0x5c01e87c10042 0x124350899881bb) (w 0x123455c82110992 0x1f7c0d085870b0a 0x2cc2f587e30f06 0x1f0407280eb0042))) (q (q (w 0x1fa2093c03d002e 0x1e435087530266 0x1e0c3ef8127034a 0x37c39380e501d6) (w 0x80c00b803d0f82 0x12424640dd81ba 0x14203cc079034a 0x2cc06e81a71cea)) (q (w 0x39d403640b3802e 0x3bc4cf8b790d5a 0x2cc00581b903ee 0xf43e080210fc6) (w 0x1f40d34017802e 0x240460740218346 0x43c1fb83fb0e3a 0xcb45af80d9067e)))) (q (q (q (w 0xb5c30d820303fa 0x372428380170eca 0x1b600b87730b0e 0x161420e828b11b5) (w 0x1cf203ec50b0a12 0x186403640b3869a 0x161443786d280db 0x43e25a892a81bb)) (q (w 0x1bac32786070d45 0x299c31a84c90c46 0x16142e78d2b03f2 0x1de416b88c30b0e) (w 0x1dbc3ae87650ee6 0x49e0368011002e 0x2de4285805b0801 0x192c24a89a30a42))) (q (q (w 0x297453386350c72 0x161c2c288c30a0e 0x1d743b2877305ae 0x4400b81270ede) (w 0x5c3b2412780da 0x1e2c3718424825f 0x1dbc3b6814d0267 0x1bcc58f85fa8287)) (q (w 0x15644348143021e 0x16146958507052e 0xb5c2d687790b0e 0x49c097801709ca) (w 0x14820a1c06d0022 0x50e00b81430e42 0xfe41fb82c71825 0x18741018d6f075e))))) (q (q (q (q (w 0x5c09782d70022 0x1b6093806d0286 0x26b417f807d0a41 0x32e43b9858703fe) (w 0x1b600b806d0bd6 0x3c405ec0bd09e5 0x37045308a7701da 0x49e2f581fd083a)) (q (w 0x260443d8a0903b9 0x161430285db0cd2 0x1de442085871a56 0x5c3b7875d0eca) (w 0x2ca036c06d0022 0x1d8c03680171546 0x2c02036c017007a 0x7146e4412f8ae2))) (q (q (w 0x226a036c01700da 0x2bc43bc41438b86 0x32c42fa41458e3a 0x7520a5c639092a) (w 0x230c16b8cbd01b2 0x38e28980e2829b 0x80a0aac2090405 0x84c101416384ce)) (q (w 0x5a6105820282cf 0x80a0bbc29304d9 0xa9c101418384ca 0x6261518202830f) (w 0x80a042c0850405 0xa4c30f418b8586 0x63e1528202831b 0x28120c8c2a10405)))) (q (q (q (w 0x42410141938526 0x65e2f682028213 0x80a0ccc66b0405 0x2e44101419b978a) (w 0x6864da8202833b 0x80a0d7cbab0405 0xa4c4cd41c398f6 0x7a6149823283a7)) (q (w 0x306a0facd0f0405 0xa4c02f41f78526 0x7e64dd820280bf 0x87a0fdc6890405) (w 0xa4c44f42018526 0x82614989c2840b 0x80a105c9db0405 0xa4c509421185c2))) (q (q (w 0x87e5e082028427 0x80a116c40b0405 0xc410142339452 0x8d64b982028063) (w 0x80a11bc293126d 0x15bc101404d809a 0x8f641382028473 0x80a123c68d0405)) (q (w 0x6cc10140c5818a 0xde14980368367 0x80a06bc0d70405 0x1884101411b8236) (w 0x6e600581b88407 0x92e3bc803b0ee5 0x340a126c06d002e 0x2644027425391da)))))))) (q (q (q (q (q (q (q (w 0x29dc2e985d10d42 0x7f4619808116be 0x11438e837f0236 0x2de44f8898b155e) (w 0x1dbc3ae83e11402 0x13e0dc86670ee6 0x1d94027812700a1 0x1b40dc80170ee6)) (q (w 0x24c454c404f849a 0x262c38e837f0236 0x13c3ba824d1402 0x6ac00b87650ee6) (w 0x1cea027c06d0372 0x6e420e898b117a 0x93630c804e8237 0x21b212dc483009d))) (q (q (w 0xfcc0a882ab0082 0x1abc250833f0d4e 0x64504869712be 0x1dbc3ae853911da) (w 0x666b783af0ef2 0x5bc00c82530ed9 0xb5c5978d6f1b2a 0x1de428680110356)) (q (w 0x364c14740198372 0x1d742d6887d077e 0x93400c87790022 0x5c036825b0eca) (w 0x4bc0594019809e 0x9343b281ab177a 0x6600c806d002e 0x48c50488ed03e1)))) (q (q (q (w 0x32e4302887b03ba 0x17642ed89810e0e 0x1d742d685810052 0x6e43bc850d0ede) (w 0xf400c8762809f 0xec1f64017802e 0x5c3b38765076e 0xc743bc87730bc2)) (q (w 0x217200cc0170002 0x1f8c6f088610086 0x167431a406d8f06 0x7f408f40b38b46) (w 0x47e0dc80171092 0x9d412c80ab0439 0xcac0218015039e 0x37844308b5f064e))) (q (q (w 0x12145bc412f83fa 0x87600b87f502df 0x4be15a812f1325 0x33a4032834100d9) (w 0x1f7c3eb81ef056a 0x2343b2406d802e 0x26620f7c0170fae 0x1e44d685690222)) (q (w 0x1fd43b387ab0b0a 0x17ac00b8787049b 0x21540f782d70166 0x7bc16b85eb0166) (w 0x1d9c01b897a84a7 0x94c0368d8f002e 0x1d7402540378bd6 0x27c53b80b3043a))))) (q (q (q (q (w 0x301c08f81fd05ae 0xdc0dc80171092 0xbfc016403780a2 0x1d94060830b131a) (w 0x932025c037063a 0x17ac00b87870fe2 0xbfc049802c80db 0x26ac0e8899d0b0a)) (q (w 0x223409d82290682 0x17ac18e83b71506 0x24c07b81fe8127 0x12c0368037002e) (w 0x12c6c7806c8127 0x1fc24b404b8126 0x1fc43b38b7901de 0x49c603406d8372))) (q (q (w 0x6e401b80171092 0x1aa201bc0510096 0x3a407881510006 0xe194839514ca) (w 0xda025c017180d 0x8c410d40378c32 0x5c60381ee80ff 0x1bdc6a786ea8127)) (q (w 0x47e03c81108183 0xb428385cf0299 0x1d942f087210b0e 0x5c00087790ee6) (w 0x43a093c037063a 0x4ac2c2410f8a5a 0x1d9c3fb8605023e 0x2cc0ad87870fea)))) (q (q (q (w 0xdc00b809305ae 0x51c064411f824e 0x7341128903114e 0x6e4077809f13d6) (w 0xa04fc2d70166 0x1d741db891b07d2 0x48c329809f0ece 0x128431a8e490c9a)) (q (w 0x6e416b858b0c72 0x200c5a1816d021a 0x47c5e988490096 0x50204fc037002e) (w 0x13e42c28639089e 0x28c2064c7f71246 0x10dc4c8410d8a0e 0x44603c8111023f))) (q (q (w 0x1d9a04fc483013d 0x1e1c3f887f705aa 0xdc04f80170fae 0x48c1d587e48247) (w 0x363c093c09f006e 0xbca095c123013e 0x1aac0df4141839e 0x55c01541479316)) (q (w 0x27c01b81230256 0x1d9204fc12705ae 0x1962091c0170002 0x49e52885830996) (w 0x1c4c0938d391439 0x199c18c83c31416 0x1f5c3ef87830246 0x1f5c04f8065002e)))))) (q (q (q (q (q (w 0x12c01b87e5002e 0x48e2f084428097 0x12c3b381e71119 0x49e00b8001006e) (w 0x4025804f0031 0x28ea00cc127002e 0x12c2c385850222 0xdc3fb87f10f0e)) (q (w 0x13e00b8767002e 0x174c1dd83bf15d1 0x15fc51d891b122a 0x4445ca89888223) (w 0x1fdc3f887870096 0xdc027800b0372 0x5c3b380170fea 0xeec1df85dc824f))) (q (q (w 0x6e42bf850b122a 0x16042b6870a8257 0x2abc115812b1312 0x199c025891b1476) (w 0x6e43fb87870032 0x16b400b8037009e 0x49e00b8767024e 0x2d840ee8423028d)) (q (w 0x29dc02282b3055e 0x6e40fe88fb0b5e 0x13d44c08580808b 0x1aac0df850f1316) (w 0x17cc02281f10e0e 0xb5461e896b16de 0x49c127804f0372 0x1e1c3f887f70c0a)))) (q (q (q (w 0xdc025809f002e 0x15b40608586808b 0x26740ba85690abe 0x2a0c33382070b0a) (w 0xfb41a083b70276 0xedc00c8037013e 0xa027c0450096 0x246c1f48811059e)) (q (w 0x81c30289150abe 0xedc09d81bb036e 0x64333802b0372 0x11401b809f0096) (w 0x1dbc0ba4003809e 0x171200cc7750eba 0x37b201bc7fb0c9a 0x2343b14045802e))) (q (q (w 0x12e00180170f86 0x1d8c07b80af0161 0x13e00180170f86 0x141c20b85030a41) (w 0x161c33d812d01b2 0x5c24287671b9a 0x363c04fc051011b 0x1d92049c0510126)) (q (w 0x13c04f801b1b1e 0x24e00b80510126 0x260c0ac80db1321 0x132403c8605135a) (w 0x248c2c3858514ce 0x1fc43c380b50fea 0x1d9c00086670fee 0x7bc025808d002e))))) (q (q (q (q (w 0x1ddc08f409f8126 0x1dbc3ae85871476 0xedc2c283ef0572 0x27c00d877503de) (w 0x12e02580170126 0x264429080a30139 0x28ec45f843700de 0x1f5c2c38585008a)) (q (w 0x16543fb87f10f0e 0x13c00b80930036 0x5c00d80b50096 0x1db2022c04b009e) (w 0x29242bd84171746 0x141c28f8297195e 0x21bc29087790b0e 0x1dd4025804f0ef2))) (q (q (w 0x62037c0450126 0x1d943b3806f0cce 0x12c0498017008a 0x5c00d808c8033) (w 0x6e00c804b009e 0x6c3b28d8f0ecd 0x6f200cc0170032 0x134116805104de)) (q (w 0x1c002821f0466 0x1c407c803515be 0x38417781ab0006 0xc0388b431006) (w 0x43bc87670032 0xd44487401b802e 0x18a430385db1a76 0x120c15a8de7049e)))) (q (q (q (w 0x1de4001861917a6 0x1dbc3ae87650032 0x16b400b80010ece 0x1443fb40018036) (w 0x2de40cf899f0222 0x1c6c60387f10ece 0x6e0dc80171092 0x3644b48683133d)) (q (w 0xcec19b88450b9a 0x2fbc2c581f30b62 0x2d0c1b9805117a6 0x6e400b8849083a) (w 0xc00c80710002 0x3e40b3833a808b 0x271411e82228097 0x21419b82cd05ca))) (q (q (w 0xedc51b864b1792 0xdcc0258c07125e 0x1c40288bd31686 0x217c00b80190006) (w 0x2d0c1b9801b008a 0xc00c8071002e 0x74c11d401b8002 0x1d4247404583d2)) (q (w 0x6e4424841d008a 0x13600b8096808b 0x4d429f85571795 0x13cc24a83b7072a) (w 0xcec19b80d9059a 0x6e420e8b4306e6 0x180c6f3404f889e 0x93c2c48bd30c02))))))) (q (q (q (q (q (q (w 0x301c5ce85b7048a 0x1be0dc8017083a 0x113c03781f3009d 0x107400d804d13e2) (w 0x6e400b8c071092 0x4001801900e2 0x6a026c4830037 0x12f43bd404f8c32)) (q (w 0x3440f182cd00c6 0x2a546988337108a 0x2f4c1278b9d03e6 0x6c0d589fd009e) (w 0x2d0c1b98c071006 0x64026800300e2 0x2f2a031c001002e 0x2ec1b580550c76))) (q (q (w 0xcdc07a81d91552 0x1341b98c070676 0x18c0278bd313fa 0x1c45a1801b1006) (w 0x6400b80010006 0x40f98b9c8003 0x301c0278bd3049e 0x600c8017009a)) (q (w 0x2001c7ab03bd 0x216c2c240178712 0x12241c1856a8033 0x1d243968d2b0b0a) (w 0x1fc43b3892311a6 0x6e3fd87c30f0e 0x15ac13d86c704a9 0x173c2c286550c46)))) (q (q (q (w 0x6c3a480791a56 0x1fec3f887670fea 0x321200dc0171006 0x292c2f98559089e) (w 0x52c2c588390c0a 0x40ae8517059a 0x13e6d58838809b 0x20f462188f316cd)) (q (w 0x6c410840558fa2 0x1341e58aa300c7 0x13600082450022 0x1fd441280651439) (w 0x36ac53786b10f9e 0x2ea424a83a31a56 0x13c55183cb02ba 0x2122037c00100aa))) (q (q (w 0x13c03781b90cae 0x9140c1804d00aa 0x2bb4000404d8002 0x18e031800080df) (w 0x13403783cb1546 0xf1c00d408580a2 0xebc1d4815d0796 0x402a804d0d62)) (q (w 0x57455183ca8037 0x13400d80310af2 0x6e02880850002 0x2026c1b501ad) (w 0x2a8c3aa408583f2 0x914049cdab011b 0x1440268011010a 0x25e00b801b048e))))) (q (q (q (q (w 0xeb408480c71751 0x26204ec001162e 0x543a2875101ca 0x260c046409f9546) (w 0x73c0218605013e 0x4d40d281a30126 0x13404b806f013a 0x6c02882470022)) (q (w 0xb9c000408d802e 0x27e1748000812f 0x2051c3cd0001 0x9a400040af84c2) (w 0x2d60b180008163 0x205dc7690001 0x57c00040c182c2 0x35e0ae800081a3))) (q (q (w 0x206dc3a10001 0xe9400040f787a2 0x4461d480008213 0x208fc3a70001) (w 0x5c12c4127875a 0x4ee00b82548257 0x20a3c2ed0001 0x60c00040a5814a)) (q (w 0x53617880008297 0x20a8c39b0001 0xf54000415784be 0x56e1cf800082b3) (w 0x20aec8d50001 0x221c000415f907e 0x58e0c9800082c3 0x20bac9350001)))) (q (q (q (w 0x241c0004183950e 0x67e0d680008327 0x20d6c9ed0001 0x5c2fc41b192b6) (w 0x6ee4d08000836b 0x20dfc9490001 0x239400041d197be 0x78e399800083a7)) (q (w 0x20f3cc8d0001 0x307400041e992fa 0x7c651f800083df 0x20fcca450001) (w 0x5c6924207922e 0x87664480008437 0x210fca6b0001 0x2a4400042238ec2))) (q (q (w 0x54e00b8152844b 0x2114ce410001 0x321c000422d9ce2 0x8ce56780008463) (w 0x211dc4d50001 0x53c000423d961a 0x9365528000829f 0x2127c27f0001)) (q (w 0x251c0004253990a 0x5960b2800084ab 0x212ccab70001 0xbc000425b8dea) (w 0x9764f28000805f 0x2102c2050001 0x82c000425f90c6 0x83e10780008417)))))) (q (q (q (q (q (w 0x200fc01f0001 0x293c000426189b6 0x99e4b6800084cb 0x2108c2110001) (w 0xe7400042138426 0x9b6555800084d3 0x2137cabf0001 0x145c000427994be)) (q (w 0x9f6148800084f7 0x210ac2150001 0xc4000427f905a 0xa1e58b80008063) (w 0x211ac2350001 0x8dc000428d944a 0x8e611c8000846f 0x1b92147c52f0001))) (q (q (w 0x7b40004291802e 0x91e00b824683db 0x2149cb3b0001 0x314000429588f6) (w 0x8361068000818b 0x20b9c1730001 0x5c2574297857e 0xa8e19e80008543)) (q (w 0x2152c01712e1 0x5c02340019156 0x5e00b8020808f 0x34c129841b0ced) (w 0x156455187ab0eae 0x19406585870b0a 0x1e743ba88351052 0x14429c87f70fa2)))) (q (q (q (w 0x6e046801b0cce 0x1614227855904a5 0x8604986050be6 0x212200dc2450036) (w 0x91400d802b1b56 0x189a00dc08d00a2 0x18e2049c60704e6 0x39405580ad151e)) (q (w 0x24e04981b48157 0x35c03480210086 0x68c05581a5002a 0x35c6e4809d026a) (w 0x56028801b013a 0x212406b858b0429 0x23400a802b1006 0x2c6c41e401580a2))) (q (q (w 0x1b7406d88c88037 0x4540e6817e8043 0x1c8429c80ef0542 0x156411281d70026) (w 0x84016816b0b0a 0x14400a85950296 0x10b40838032811b 0x141c34285e30482)) (q (w 0x125425c84ed03ae 0x61c0c7815109a6 0xb41be81c30406 0x8405281b10f26) (w 0x20d2019c5950296 0x12242f9407d80fa 0x1254279807d0c0a 0x175c2c381351752))))) (q (q (q (q (w 0x1f629c80ef131a 0xc642c2850b1439 0x1dfc3e587d10922 0x174450e409d8f86) (w 0x21043b383190b0a 0x1d743b787730eea 0x914019809d00fa 0x199c0a58021005a)) (q (w 0x2940d887930442 0x54028808d0b2a 0x254431580948067 0x1de203ec4b3145e) (w 0x89a046c7730246 0x22942fd409580ea 0x2844259807d0cca 0x10fc53c409d92a2))) (q (q (w 0x5640c2889b0b8e 0xc54456852506d6 0x28844ac80050206 0x12cc08888c90f1a) (w 0x30427080ba8197 0x254404e80cd0196 0x1442ca8a2f0dba 0xc2065c033002a)) (q (w 0x26346e440db90de 0x36c09a80d70207 0xcb206dc02d02d6 0x25607785d7012a) (w 0x91c037819702fa 0x246c3fb4107859a 0x4561d782ab07de 0x1dbc3ba83190ecd)))) (q (q (q (w 0xc643e141238eba 0x2543bf87cb0fa2 0xb3408381150246 0x444093819f075e) (w 0x40c0be40958cce 0xb404a813501ae 0xcc06580db0362 0xce00a80510b2a)) (q (w 0x2fd4286824f0eb5 0x12543c984ed1672 0x52c0528ba904da 0x2540ad81f4812b) (w 0x14403181b90356 0x1c8a04ac0150066 0x84420e8ba901de 0x254401884901ae))) (q (q (w 0x14403881b90296 0xec3aa40958066 0x18e03780630eb6 0xb3407983490651) (w 0x35c108812701de 0x25403185791006 0x18e01980710372 0x75c2f181690485)) (q (w 0x17cc22781750f46 0xde40c580390c0a 0x80c4018b4301ae 0x914052814b0f26) (w 0x2560d8802b0356 0x4c2065c04d048d 0x2ec08582330b4a 0xe0401c819b0ab2))))))))) (q (q (q (q (q (q (q (q (w 0xebc0ac85c7122a 0x35c0888127033e 0x25406588031686 0x2c01580630362) (w 0x165400a80330356 0x211c2c3401580a2 0x78c31c836f0b16 0x40424a833b059a)) (q (w 0x2944ca8ba9035e 0x3840b380070296 0x1254570883c8067 0x26545d48033035e) (w 0xce07080070296 0xf2c03485bf009d 0xce122803301ae 0x84027c19d1a69))) (q (q (w 0x16540708033028e 0x8600a80510296 0x14cc1e58a8500d1 0x42409383af01ae) (w 0xfb44914033807a 0x125419d8639067e 0x26545d483af045e 0x18e01e80310222)) (q (w 0xaac1e588bb006d 0x18c06b8087037a 0x1c0b38033059a 0xce01e80e1000a) (w 0x51c36e804f01c1 0x542ca80210066 0x55400f402180a2 0x1cc222403386e2)))) (q (q (q (w 0x7240c881890aae 0x88c4ae82e3109a 0x8e4068879306ce 0xcc01e80a5052a) (w 0x37a201bc0150042 0xf437987891b46 0x18e0b381b2809f 0x3441d7804f041a)) (q (w 0xdc08481270416 0x7a027c0150042 0xfb419f8069923a 0xf408883af0192) (w 0x18c1494073859a 0xdc02880730182 0x84019804f03c6 0x99c0de404f802a))) (q (q (w 0xf7c0f0828502ce 0x22fc0f889cf0416 0xdc12d804f028e 0x1442ca80210066) (w 0x8d2010c015007a 0x35c08f83af0d62 0xde01e85791006 0x15e401b8657028d)) (q (w 0x8442481b90056 0xde0288015007a 0x96c0ae804b0471 0x200c01b803306e6) (w 0x5401e80211686 0x1de40c08838802b 0xb427688a10a1a 0xde4bb88388043))))) (q (q (q (q (w 0x1f3a025c9210e1d 0x1814165404f9b56 0x35470288b880c7 0x6e4010850d093a) (w 0x18c00840218016 0x18c02a407380a2 0x54028824500e6 0x2a8c01783ca80c7)) (q (w 0x442010c0310042 0x15401886b1075e 0x54031802100a2 0x54413183f88043) (w 0x1654136819913d2 0x27040d04055816a 0x1e404c406382a2 0x11bc51340739032))) (q (q (w 0x1cc1b5805908b6 0x36407285030852 0xca40e685070a2a 0x4c1a488750b0e) (w 0x20f202ccd2b0516 0x2b2402c801b0c92 0x37b4031811f059a 0x18ac24a84ad00aa)) (q (w 0x7fc01682690472 0x1654122802101ba 0xcca00dc015016a 0x6e400589ef02f6) (w 0x9b40fd879280ab 0x143402a85b9014a 0x6c0d581b902f2 0x6e0108015016a)))) (q (q (q (w 0x6c00a802f1d89 0x847018dec8043 0xebc01880151592 0x222010c01b0222) (w 0xbc0df8e890242 0x14342dc8055850e 0x6c01880210372 0x173c421809a8037)) (q (w 0x860d180eb01ca 0x39401087a50135 0x20f2010c1a301d6 0xb402e802100d6) (w 0x1440ff8ac901ba 0x6e00d8135002a 0x6e401d8ac31039 0x6c0dc805102f2))) (q (q (w 0x1d2c29e401b802a 0x8614585870b0a 0x4ea018c6b50549 0x260c13988a90d82) (w 0x36ac302891b0ad2 0x207c3d5858500f2 0xee4d68819103a 0x37b202cc1ff00a2)) (q (w 0x260c2e980d3010a 0x1eac3028a3b0e9e 0x207c2c38aa30b0a 0x1394333878f103a) (w 0x2da02ec9ad0516 0xb44c680ef0042 0x7fc0288ac900ba 0x16600d801500b2)))))) (q (q (q (q (q (w 0x21245e5878700d9 0x6c00a804d036e 0x164108805900e2 0x141c16681d48037) (w 0x162c2e7822f035e 0x208c40e880b0b0e 0x1ad4049404d81c2 0x4c22a8a0f00f2)) (q (w 0x1434099405981c2 0x1642c384550b0a 0xc202cc28b1a56 0x16401b845500f2) (w 0x18402680e10026 0x195c2bc403183fe 0xc40dc802b1092 0x14400d8015007a))) (q (q (w 0x12c4e0814e8063 0x7a448c81af01fe 0x1654018814704fa 0xc600d801500a2) (w 0xde05282950471 0x14400a803b03fd 0x127422a87188077 0x21245e58211083a)) (q (w 0x14401d81b90056 0xae00d803d002a 0xee05a81731d89 0x4d41d78baf16a9) (w 0xdc12a81f102e6 0x9f40af80ff092a 0xac00a803b0b2a 0x31201bc01b0062)))) (q (q (q (w 0x200c13e819d047a 0x51c01b800b1686 0xf401880330056 0x1dd200ac0150036) (w 0x207a00dc7731b56 0x1f42015c81d1b56 0x239c41a4031809e 0x1fba015c02b04d6)) (q (w 0xce3b387f711ce 0xde25c87150449 0x5201dc37707e9 0x286441140158906) (w 0x13e4bc8622809b 0x15645a28bf70b01 0x97412f828f018e 0x1c07b81c5049e))) (q (q (w 0x3e057800f0592 0x1461e58e891545 0x1e4c09082f504ba 0x3c0284059815e) (w 0x2bc3c9812100b2 0x4f2007c015031a 0x161c0d182830a1e 0x5ec1fa81ab043a)) (q (w 0x3a5c09082c913fe 0x1faa028c02d06fa 0x2b542048559137e 0x1662ab88f50aa6) (w 0x8fc3428ad51809 0x1640288baf137e 0x1e4c1be8e970bfe 0x540c6800f015e))))) (q (q (q (q (w 0x2fdc7448586801f 0x2fc5a28121005e 0x31c1328007024e 0x3c0c181270b8e) (w 0xdec0e38bb880b3 0x1ac4067881e80bb 0x2e405f805d009a 0x49c2e383af040a)) (q (w 0xbc0df825904ca 0x136007801500b2 0x1440c9898f1bb1 0x2fc5a2837d00ba) (w 0x171c00380c70172 0x60c12c8265024e 0x4460c8914800f 0x9641328163075e))) (q (q (w 0x3c0268007005e 0x175c3e14007802a 0x3e01684850ece 0x1f0c28680ef0185) (w 0x412017c02d0ff6 0x13615a829b10c2 0x11e0d380470349 0x9140884051890a)) (q (w 0x9d45ae821a80b3 0x9dc5ae829080c3 0x1fd43c3805080c7 0x16402640518bd6) (w 0x1ae0288ce9075e 0x963e18ddd0049 0x1ac036c77f0f96 0x1ce360812a80d7)))) (q (q (q (w 0xf141e1869d0086 0x33a403287c7053a 0x1d8c3b381fd056a 0x1ac3ae876f0ee6) (w 0x1bfc07340658bd6 0x23ac350873905a2 0x4a405580eb01de 0x7f46d585d304a2)) (q (w 0x1fc43fb8b2b1246 0x20d2035c7f50f0e 0x16443040859236 0xad467483af010a) (w 0x1d9a036c06d00d6 0x1b43ba80878756 0xd04193406580ca 0x19400a406d85a2))) (q (q (w 0x272c4894065800e 0x7f447d82990142 0x24c12281268127 0xcb416682d905a2) (w 0x1e1c3f881fd19ca 0x6e40db80ef0fea 0x379a049c01500e2 0xa741a2804300c6)) (q (w 0x4bc15a806d0f8e 0x1dbc3b9876703fa 0x1c42f580930eba 0x108c08e4063802a) (w 0x36ac5f785d3065a 0x1fc43fb8b2b03fa 0x5407781b70fea 0x2fba049c0710372))))))) (q (q (q (q (q (q (w 0x1dcc3ba81fd1402 0x6e400a80630126 0x1e003806500e2 0xac4618859f11d5) (w 0x378402380ab01d6 0x1960e7806d034e 0x11e0418df5008d 0x189a04acde50ee9)) (q (w 0x193408982af0c1a 0x4e422840998166 0x1d545688b7708e6 0x71c0e282ab0e6a) (w 0x26441c827f0076 0x28c17d80470f32 0xfd2009c0130166 0x4c3b988610556))) (q (q (w 0x2c4166809703b2 0xa1c0e9811f048a 0x17ac00a80070146 0x91402680508027) (w 0x4c00a8007050e 0x146039869c809b 0x21941a280610f8d 0x7f4030c2b519d2)) (q (w 0x1d743b787730ece 0x1c17d8013009a 0x30fa009c5eb002a 0x188c305860d06a6) (w 0x173c63e88570142 0x1f2c3bf87d518f2 0x47c122830d0d02 0xf84051828703a6)))) (q (q (q (w 0x1d8c01284df05f6 0x4c3bf87cb0f9e 0x42009c015000e 0x914143404d9b56) (w 0xb2a026c04d00e7 0x18142f9844f0aa6 0x1cc41a8a6f0ab2 0x3782026c04d1072)) (q (w 0x28c01d82ab027e 0x4dc209845080e7 0x2ddc23988890082 0x209439a875515a2) (w 0x71c0e280730f32 0x13413f803b0556 0x95c035403b8146 0x106733859f039e))) (q (q (w 0x9d4020807700a1 0xd143e380650396 0xad467488650282 0x10617d81fd00d6) (w 0x1043fa82b50109 0x2b431c403b8076 0x16c47582d9065a 0x1d9c15a87c71bc2)) (q (w 0x45c2e9877900e6 0x1dd446181fd1cce 0xbec01d876f0ee6 0x28c02c80308077) (w 0x1dfc3e58763004a 0x1c00a80130076 0x1e6404c88388027 0xfcc16682ab10c2))))) (q (q (q (q (w 0x28c13f81d3023e 0xa1c12285eb05f6 0x1c40d5800700c6 0x442018c0150026) (w 0x3bc015403b8146 0xec122805f0036 0xc4424802b83d6 0x4c00581b900e2)) (q (w 0x24a01dc015000e 0x1c00581b90056 0x54018801300e2 0xc401d81b9012a) (w 0x1e0098071002a 0x1a009c97b0ec5 0x13a015c0151b7a 0xd2c42b84330a2a))) (q (q (w 0x23b438285cf117a 0x1d8c0fe80730ef2 0x54015875d0ee6 0x23e4382403185f6) (w 0x1e4c208892d0ef2 0x96201dc15b015e 0xac3b1803b043a 0x182018c0070062)) (q (w 0x1dcc3b381fd00da 0x17ac015875d0ede 0x1d8a01dc0150062 0x963bf87cb004a) (w 0xc601880150076 0x10d401dc9810b09 0x9240ee81fd17de 0x230c459876f0036)))) (q (q (q (w 0x1dd473385d30eba 0x5401587730062 0x73c17987868037 0x4d400d80128057) (w 0x1864009c015000e 0x6540fb81108037 0x15640b883cb0382 0x1ca42998a6f075e)) (q (w 0xc609a87fb0fee 0x2a8c010807902a5 0x3ac0728df50043 0x20c00a81a5034e) (w 0xa3a020c0150036 0x3dc0e2804d81ae 0x16140ff8dc90ab2 0x6c5de8de70ece))) (q (q (w 0x1cf200dc0150082 0x51447f81c7009a 0x7433d4041843a 0x2dcc0d280a90042) (w 0x377430c80150efe 0x6c3b18013002a 0x19ec06c810c8027 0x5400dcb730b0e)) (q (w 0x8650581de803b 0x1fb2026c2b5166d 0x134027c485025a 0x740098015007a) (w 0x174c21b8a1c80a3 0x33a42c386290b0a 0x18643b9876f0eba 0xf40288767056a)))))) (q (q (q (q (q (w 0x13a02cc0150026 0x6e01e804d0036 0x1dd400a803d010d 0x4e009805900a2) (w 0x1eac10c802107d9 0xab415884cc8043 0x29c0a940038006 0x113c024841f118e)) (q (w 0x200c0b6848d0cf6 0x14e43c381b90016 0x12624281a9026a 0xf2a017c00b005d) (w 0x1360dc84bf1482 0xa6c19482ab1b21 0x15412e8245059a 0x3bc041894d026a))) (q (q (w 0x1c4017804d0372 0x540248012805f 0x6ac1168088809b 0x81417a827b009f) (w 0x54026827f10ce 0x6e403880ef0356 0xc2026c6190026 0x3bc3fd894d01c6)) (q (w 0x5400981b900e2 0x26540ab805e8063 0x49410280d700de 0x1864005804d0062) (w 0x6e2018c0150026 0x22140f640338066 0x6ac13f804f03de 0x18640198867009b)))) (q (q (q (w 0xc401780310026 0x4c0db80150026 0x540458012805f 0xbe0178007026a) (w 0x19ec22784eb0c21 0x12440180d7091a 0x5400981b9090a 0x4c0db802f007a)) (q (w 0x12a42848e5c8063 0x1fbc24f81b903ca 0xbc01e802b090a 0xc40dc8015101a) (w 0x7a015c0130016 0x6dc015401f86e6 0x27fc026402b8026 0x18645de402f8356))) (q (q (w 0xac3b380151bce 0x1db454b80d48063 0x6e4005813501ae 0xa5c03481268067) (w 0x5740f98bef0eea 0xac3b98373003e 0x280401982ef000e 0x2d0c40187670372)) (q (w 0xc400a802b0026 0x9fc4ff804e800f 0xc60d5834d0356 0x2f942b485110081) (w 0x16042ed83430ab2 0x1c43ae802912be 0x1de428688ed007a 0xac00381b90062))))) (q (q (q (q (w 0x143c27840078026 0xa620e80bc8027 0x1ca43b38bff0f85 0x6e00d80148057) (w 0xc8a019cb730029 0x3b2020c015056a 0xac00a404980f6 0x2d0c020402b9686)) (q (w 0xc4fd40418056 0x2d0c00a876f0eba 0x10438e802b0ec6 0xc18080208057) (w 0x1dbc38e876706aa 0xac00a801b0eba 0xa243b940039686 0x1c17f4021802a))) (q (q (w 0x10606f80328057 0x1cd2026c02b03fe 0xac0ff804d008e 0xae00a86190bd6) (w 0xac023c43b1591 0xae0038003007a 0xcc38e8a010025 0xf4015817b005a)) (q (w 0x52009c6190006 0xfc39740298052 0x540418007135a 0xac096802c8057) (w 0x540418003007a 0x2bf45df402b8082 0xc01e82050966 0x7fc0098007002a)))) (q (q (q (w 0x4c6ef802c8027 0x4e38e8003007a 0x5475980470059 0x4c0158725000e) (w 0x22009c003007a 0x5c00a402b84de 0x55c0df4017800e 0xbe0178030807f)) (q (w 0x18644f781fd0235 0xbc01e8071002a 0x3622018c0030026 0xb3404f85c70592) (w 0x1c00a8031046e 0xf4005817b00e2 0x3a24017836d01ee 0x8da001c0030026))) (q (q (w 0x223a009c09f0146 0xc29680319ad6 0x3c00a4041800e 0x163c01d8706801f) (w 0x1dbc3b98dcb1b82 0x5400385eb0066 0xee30c8041005a 0x3c45bc80491b81)) (q (w 0x1c01d851901d2 0xb430c80150bd6 0x9600a80250082 0x9e415180f91bd1) (w 0xc0a3846b06e6 0x79c0ed403b800e 0xc49484b3021e 0xec0124041800e)))))))) (q (q (q (q (q (w 0xc60038030804b 0x3ec282841711f9 0x8403e85610b12 0x1c259808f03ce) (w 0x186400a80250006 0xd2466e8cfa8043 0x5400782b51c12 0x1864010802d011a)) (q (w 0x2de4016400f804a 0x3c21d87cf1bba 0x3e30c8007002a 0xb4010c0ef0065) (w 0xebc1f680188067 0x98400480d7043e 0x3e449d833f06ca 0x9e4151804b051a))) (q (q (w 0x1c30c8025001e 0x740ff400f8006 0x640198ac88033 0x96007801983fe) (w 0xb200bc0ef002d 0x6c0ff40339b72 0x6e2007c00f004a 0x52012cbcb1586)) (q (w 0x186442481b902de 0xee00781b7001e 0x370404080e901d9 0x10c00380150052) (w 0x6e415a87c71bc2 0x1c42f5801503fa 0x18643b98767001e 0x3e40eb40298076)))) (q (q (q (w 0x1fa01dc00301ea 0xec0b083390662 0x51c0b980b1015e 0x200c0148003000e) (w 0x11dc2be400f801e 0x1b7405d82f9035a 0xc49484b3021e 0x1f42014c007019a)) (q (w 0x10e3e180150756 0x7600a801d0065 0x7600e800f0085 0x1dd43b383ab0029) (w 0x58200ec00f003a 0x51c00180fd0046 0x2bcc4584023800e 0x85c11e809107da))) (q (q (w 0x29f419f88790b2a 0x31544f4816104c2 0x51c0018a9301fa 0x6c00e4033800e) (w 0xaac033882e8037 0x1c02b828107de 0x8ea021c3af0006 0x402182551546)) (q (w 0x11ac1b9801f1c72 0x1d9c00381470006 0x8c437876a8003 0xcc3b5401f8ef2) (w 0x1db43bc89970a1a 0x6c3b38001003e 0x396a000c00f003a 0x123433d8aaf0456))))) (q (q (q (q (w 0x6e424286231236 0x43338bd30c0a 0x40db800f002a 0x40078bd3010e) (w 0x1564493401b802a 0x14345b2849503a2 0x6e4038801b0af2 0x15e401280011006)) (q (w 0x2f4a00dc0010036 0x3c00a801b010e 0x237c01d401b8002 0xaac0b081f90232) (w 0x5414f829b03e6 0x761228003000e 0x1c107836f040d 0x8241f3401f8006))) (q (q (w 0x540a78213049a 0x8e00381730006 0xdbc00f804503f1 0x5cc0fb80031276) (w 0x200c00780150036 0x8a00fc001000e 0x7403a80830452 0x200c00d8173003e)) (q (w 0x1c00a80010356 0x50c0144001801e 0xc00381ef0a5a 0x4c634400f8002) (w 0x1c00a8121045a 0x2740018001038e 0x4003803d001e 0x18c441085d6801f)))) (q (q (q (w 0x2acc4ff822d0462 0x54017837f04fe 0x4e0018001038e 0x1c060826d0019) (w 0x5dc015400d8002 0x484116800d0ac2 0x40e38007002a 0x3dc478401b8006)) (q (w 0x9c4496803900ba 0x304136803f001a 0xf4003810b0ac2 0x360018001038e) (w 0x3c01680130035 0x5430c8205007a 0x5c66d400f8002 0x8b4118802d0c62))) (q (w 0x10451e89ff04fe 0x3c01e802f06fe 0x4e0018001038e 0xd420a863d13a9) (w 0x79c2b080311542 0x1c00584b3011e 0xc00081c7001e 0x178026)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,192),(1,152),(3,115),(4,98967590600839),(5,1761313),(6,1117013118473617542),(7,1892571),(8,15705055338),(9,16712032475),(10,46),(11,15772377303),(12,14631223328),(16,47832447057951),(22,14362787926),(27,9150571452794127147122),(30,1581239),(39,869293695404572705),(41,85215305523222),(56,12214255649),(81,12953559221),(107,14698127515),(123,12953559197),(143,12617924762),(144,12953395353),(164,833213763510747167),(166,12013690994),(178,981883686357368988),(181,136353804632118),(193,129205569691802),(198,15705358383),(220,704545),(221,103364428980338),(247,136902150955161),(256,1035927981061693487),(278,12953428128),(293,136354877153310),(310,106115020046450),(319,136902151151776),(555,8121049180),(754,136355080093896),(1008,8043744285425212391538),(1037,869296444452053127),(1118,66527366266918),(1174,106115489931417),(1189,106115221528736),(1279,136902151053472),(1280,126449676247070),(1425,869298094323531929),(1468,6912925710),(1498,53199082463666751589662856),(1522,14630494238),(1645,1035926881885814886),(1868,106115221553309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570493 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1c0a680370375 0x4c422385e48037 0x5410080270486 0x76000803d0006) (w 0xb2400e8e991769 0x1401a881b0012 0x160018001038e 0x9b4002801b0019)) (q (w 0x1600080070306 0x1de450081fd1179 0x3c00a87630ee6 0x5aa004c001007a) (w 0xb400980090042 0x26000803d002e 0x13c006c0a31645 0xc00081c70242))) (q (q (w 0x4c00280d70037 0x160048017001e 0x3c002818d0029 0x9fc1168164800b) (w 0x40e381ef13fe 0x340b240098006 0x40e38121045a 0x1400c400d8006)) (q (w 0x336a007c001007a 0x4d45bc818304da 0x3bc00080070352 0x1c40dc80150106) (w 0x24b41258001007a 0xc007801b01ee 0x430c80050012 0x36002800c8027)))) (q (q (w 0x1f8416681491295 0x71c003826d023e 0x14c0018001125a 0x2c03881b901de) (w 0x1400a803d001e 0xe000800d01ee 0xc3bc8be508ad 0x4c00080110012)) (w 0xa 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h39 h48 h55 h56 h59 h61 h62 h72 h79 h95 h97 h103 h112 h119 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,Z937,(R u34 (R u1 Z1668 1) 34),(R Z2751 u125 125)⟩,⟨(R u39 Z319 39),(R u82 Z1107 82),(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z558,(R u18 Z1299 18),(R Z2220 u123 123),Z3726⟩,⟨Z710,Z1440,(R (R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64) u176 176),Z3984⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4130,(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R u39 Z1765 39),(R u56 Z2872 56)⟩,⟨(R u72 Z403 72),Z1156,Z2080,Z3327⟩,⟨Z605,Z1344,Z2243,Z3921⟩,⟨Z735,Z1490,(R u34 (R u18 Z2560 18) 34),Z4011⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1012 82),(R u98 Z1836 98),Z2958⟩,⟨(R u65 Z447 65),Z1213,(R Z2115 u97 97),Z3517⟩,⟨Z628,Z1395,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3942⟩,⟨(R u72 Z814 72),(R u62 Z1510 62),Z2630,Z4034⟩⟩,⟨⟨Z244,Z1058,Z1887,(R Z3013 u126 126)⟩,⟨Z519,Z1262,(R u98 Z2163 98),Z3632⟩,⟨Z664,Z1420,(R u48 Z2333 48),(R Z3963 u79 79)⟩,⟨(R u82 Z902 82),Z1606,Z2682,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u98 Z1735 98),(R u62 Z2762 62)⟩,⟨(R (R Z352 u79 79) u103 103),(R u82 Z1115 82),(R u39 Z1971 39),(R u62 Z3195 62)⟩,⟨(R Z563 u79 79),(R u82 Z1319 82),(R u48 Z2224 48),Z3774⟩,⟨Z715,Z1447,Z2488,Z3988⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4143,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),Z1781,(R (R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64) u184 184)⟩,⟨(R u1 Z417 1),(R Z1176 u95 95),Z2089,Z3446⟩,⟨Z612,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2257,Z3925⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z4017⟩⟩,⟨⟨(R u1 Z212 1),Z1027,(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z455,(R u72 Z1225 72),(R u34 Z2128 34),Z3545⟩,⟨Z633,Z1401,Z2309,Z3946⟩,⟨(R (R Z826 u79 79) u112 112),(R u62 Z1519 62),(R u119 Z2639 119),Z4040⟩⟩,⟨⟨Z281,Z1069,(R (R Z1900 u97 97) u103 103),Z3085⟩,⟨Z528,Z1268,Z2174,Z3639⟩,⟨(R Z668 u79 79),Z1425,(R u62 (R u48 Z2341 48) 62),(R Z3967 u79 79)⟩,⟨(R u82 Z909 82),Z1623,(R Z2699 u120 120),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4118,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z953,(R u98 Z1740 98),Z2789⟩,⟨(R u72 Z389 72),Z1126,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨Z593,(R u82 Z1328 82),Z2231,Z3848⟩,⟨Z719,Z1464,Z2513,Z3998⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),Z1799,Z2932⟩,⟨(R u1 Z424 1),Z1187,Z2096,Z3491⟩,⟨Z616,Z1370,Z2269,Z3932⟩,⟨(R u48 Z781 48),Z1501,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4023⟩⟩,⟨⟨(R u65 Z226 65),Z1039,(R u39 Z1854 39),(R u62 Z2971 62)⟩,⟨Z497,Z1239,(R u98 Z2148 98),Z3559⟩,⟨Z640,Z1407,(R (R Z2325 u111 111) u125 125),Z3953⟩,⟨(R u18 (R u1 Z838 1) 18),Z1529,(R u56 Z2653 56),Z4045⟩⟩,⟨⟨Z293,Z1076,(R u34 Z1910 34),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z532,Z1280,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3661⟩,⟨Z681,Z1429,(R u62 (R u48 Z2345 48) 62),(R Z3974 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4125,(R u1 Z101 1),(R u1 Z101 1)⟩,Z965,(R u39 Z1751 39),(R u127 (R u119 Z2843 119) 127)⟩,⟨(R u72 Z399 72),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2067,Z3319⟩,⟨Z599,(R u82 Z1334 82),Z2239,Z3868⟩,⟨Z723,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2539 u97 97),Z4005⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4156,(R u72 Z184 72),(R u72 Z184 72)⟩,(R u82 Z1008 82),(R u98 Z1826 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z440 65),(R u56 Z1200 56),Z2109,Z3498⟩,⟨Z620,(R (R Z1390 u95 95) u123 123),Z2276,Z3937⟩,⟨(R u48 Z790 48),Z1506,(R u119 Z2621 119),Z4028⟩⟩,⟨⟨(R u65 Z233 65),Z1048,(R u39 Z1868 39),Z2989⟩,⟨Z512,Z1251,(R u98 Z2157 98),Z3585⟩,⟨Z652,Z1413,Z2329,Z3958⟩,⟨(R u82 (R u65 Z864 65) 82),Z1540,(R u56 Z2664 56),Z4051⟩⟩,⟨⟨(R u39 Z315 39),(R u18 Z1087 18),(R u98 Z1938 98),Z3111⟩,⟨Z546,Z1287,Z2211,Z3697⟩,⟨Z703,Z1436,(R (R Z2378 u112 112) u126 126),(R Z3979 u79 79)⟩,⟨Z926,(R (R Z1656 u95 95) u128 128),(R u119 Z2730 119),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4091,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z938,(R u34 (R u1 Z1669 1) 34),Z2753⟩,⟨(R u39 Z320 39),(R u82 Z1108 82),(R u98 Z1949 98),(R Z3121 u123 123)⟩,⟨(R Z559 u79 79),(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3756⟩,⟨Z711,Z1441,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3985⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z971 18),Z1766,(R (R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64) u184 184)⟩,⟨(R u72 Z404 72),Z1167,Z2083,Z3328⟩,⟨Z606,Z1349,Z2247,Z3922⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z4012⟩⟩,⟨⟨(R u1 Z206 1),Z1021,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u65 Z449 65),(R u72 Z1214 72),(R u34 Z2119 34),Z3521⟩,⟨Z630,Z1398,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3943⟩,⟨Z815,(R u62 Z1513 62),(R u119 Z2632 119),Z4035⟩⟩,⟨⟨(R u72 Z275 72),Z1059,Z1888,(R Z3016 u126 126)⟩,⟨Z522,Z1264,Z2166,Z3633⟩,⟨(R Z665 u79 79),Z1421,(R u62 Z2335 62),(R Z3964 u79 79)⟩,⟨(R u82 Z903 82),Z1617,Z2693,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,(R u98 Z1736 98),(R u62 (R u56 Z2767 56) 62)⟩,⟨(R u72 Z380 72),(R u82 Z1119 82),(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),(R u62 Z3197 62)⟩,⟨(R Z564 u79 79),(R u82 Z1322 82),(R u48 Z2228 48),Z3799⟩,⟨Z716,Z1452,Z2499,Z3995⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4144,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z983 18),Z1792,Z2912⟩,⟨(R u1 Z420 1),Z1182,Z2091,Z3473⟩,⟨Z613,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2258,Z3926⟩,⟨Z777,(R Z1498 u125 125),(R u98 (R u82 Z2587 82) 98),Z4018⟩⟩,⟨⟨(R u1 Z213 1),Z1032,(R u98 Z1841 98),Z2965⟩,⟨Z486,(R Z1230 u120 120),(R u34 Z2131 34),Z3546⟩,⟨Z634,Z1403,Z2320,Z3947⟩,⟨Z830,Z1521,(R Z2644 u123 123),Z4042⟩⟩,⟨⟨Z282,Z1071,(R (R Z1901 u97 97) u103 103),Z3086⟩,⟨Z529,Z1273,Z2179,Z3641⟩,⟨(R Z670 u79 79),Z1426,(R u48 Z2342 48),(R Z3970 u79 79)⟩,⟨(R u82 Z910 82),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2700,Z4065⟩⟩⟩,⟨⟨⟨⟨Z88,Z4119,Z88,Z88⟩,Z960,(R u98 Z1742 98),(R (R Z2800 u120 120) u126 126)⟩,⟨(R u72 Z391 72),Z1129,(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z594,(R u82 Z1329 82),Z2233,Z3849⟩,⟨Z720,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2525,Z4002⟩⟩,⟨⟨⟨Z139,Z4150,Z139,Z139⟩,(R u82 Z999 82),(R u34 Z1801 34),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z426 1),(R u56 Z1189 56),Z2102,Z3493⟩,⟨Z617,Z1381,(R Z2270 u112 112),Z3933⟩,⟨Z783,Z1502,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4024⟩⟩,⟨⟨(R u65 Z227 65),Z1043,(R u39 Z1855 39),(R u62 Z2972 62)⟩,⟨Z498,Z1242,(R u98 Z2151 98),Z3560⟩,⟨Z643,Z1410,(R (R Z2326 u111 111) u125 125),Z3954⟩,⟨(R u18 (R u1 Z840 1) 18),Z1532,(R u56 Z2654 56),Z4047⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1077 18),(R u34 Z1922 34),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z536,Z1282,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3663⟩,⟨Z700,Z1430,Z2362,(R Z3975 u79 79)⟩,⟨Z917,(R Z1653 u95 95),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,Z966,(R u39 Z1752 39),(R u127 (R u119 Z2847 119) 127)⟩,⟨(R u72 Z400 72),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2070,Z3321⟩,⟨Z600,Z1337,(R u48 Z2240 48),Z3918⟩,⟨Z725,Z1478,Z2541,Z4006⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4159,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u82 Z1009 82),(R u98 Z1827 98),Z2946⟩,⟨(R u65 Z441 65),(R Z1203 u8 8),(R Z2111 u97 97),Z3500⟩,⟨Z621,(R (R Z1392 u95 95) u123 123),Z2281,Z3938⟩,⟨(R u48 Z793 48),(R u62 Z1507 62),Z2623,Z4029⟩⟩,⟨⟨(R u65 Z237 65),Z1051,Z1872,Z2994⟩,⟨Z513,Z1256,(R u98 Z2158 98),Z3601⟩,⟨Z653,Z1414,(R u48 Z2330 48),Z3959⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1548 u126 126),(R u56 Z2665 56),Z4054⟩⟩,⟨⟨(R u39 Z316 39),(R u18 Z1089 18),(R u98 Z1942 98),Z3117⟩,⟨Z547,Z1288,(R (R Z2217 u111 111) u123 123),Z3703⟩,⟨Z704,Z1437,(R (R Z2379 u112 112) u126 126),Z3981⟩,⟨Z934,(R (R Z1657 u95 95) u128 128),(R u119 Z2738 119),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4093,(R u65 Z24 65),(R u65 Z24 65)⟩,Z940,(R u34 Z1719 34),(R u62 (R u56 Z2755 56) 62)⟩,⟨(R u72 Z329 72),(R u82 Z1113 82),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z560 u79 79),(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3765⟩,⟨Z713,Z1444,(R (R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64) u176 176),Z3986⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4141,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z972 18),Z1770,(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184)⟩,⟨(R u72 Z405 72),(R u119 Z1168 119),Z2086,Z3424⟩,⟨Z607,Z1355,Z2252,Z3923⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z4013⟩⟩,⟨⟨(R u1 Z207 1),Z1023,(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u65 Z450 65),(R u72 Z1216 72),(R u34 Z2122 34),Z3524⟩,⟨Z631,Z1399,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3944⟩,⟨(R u72 Z817 72),(R u62 Z1515 62),(R u119 Z2633 119),Z4036⟩⟩,⟨⟨(R u72 Z276 72),Z1063,Z1898,(R Z3017 u126 126)⟩,⟨Z524,Z1265,Z2170,Z3635⟩,⟨(R Z666 u79 79),Z1423,(R u62 Z2337 62),(R Z3965 u79 79)⟩,⟨(R u82 Z906 82),Z1618,(R Z2694 u120 120),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,Z951,(R u98 Z1737 98),(R u62 (R u56 Z2768 56) 62)⟩,⟨(R u72 Z382 72),(R u82 Z1120 82),(R (R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55) u167 167),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z565,(R u82 Z1323 82),(R u48 Z2229 48),Z3800⟩,⟨Z717,Z1453,Z2511,Z3996⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4147,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z985 18),(R (R Z1793 u97 97) u103 103),Z2921⟩,⟨(R u1 Z421 1),Z1184,Z2093,Z3488⟩,⟨Z614,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2259,Z3929⟩,⟨Z778,(R (R Z1499 u95 95) u125 125),Z2594,Z4019⟩⟩,⟨⟨(R u65 Z221 65),Z1037,Z1850,(R u62 Z2966 62)⟩,⟨Z489,Z1235,(R u34 Z2134 34),Z3547⟩,⟨Z637,Z1404,(R (R Z2323 u111 111) u125 125),Z3950⟩,⟨(R u18 (R u1 Z833 1) 18),Z1527,Z2647,Z4043⟩⟩,⟨⟨(R u72 Z287 72),Z1072,(R (R Z1904 u97 97) u103 103),Z3087⟩,⟨Z530,Z1274,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3642⟩,⟨Z671,Z1427,(R u62 (R u48 Z2343 48) 62),(R Z3971 u79 79)⟩,⟨(R u82 Z912 82),(R (R (R Z1629 u31 31) u64 64) u160 160),Z2719,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4121,(R u1 Z99 1),(R u1 Z99 1)⟩,Z961,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2801 u120 120) u126 126)⟩,⟨(R u72 Z395 72),Z1130,Z2064,Z3317⟩,⟨Z595,(R u82 Z1331 82),(R u48 Z2235 48),Z3854⟩,⟨Z721,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2537 u97 97),Z4003⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4153,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u82 Z1000 82),(R u34 Z1802 34),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z434 65),(R u56 Z1191 56),Z2103,Z3495⟩,⟨Z618,(R Z1388 u95 95),(R Z2271 u112 112),Z3934⟩,⟨(R u48 Z784 48),Z1503,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4026⟩⟩,⟨⟨(R u65 Z231 65),Z1044,(R u39 Z1866 39),(R u62 Z2977 62)⟩,⟨(R Z509 u66 66),Z1247,(R u98 Z2152 98),Z3561⟩,⟨Z650,Z1411,(R Z2327 u125 125),Z3955⟩,⟨(R u82 (R u65 Z859 65) 82),Z1534,Z2655,Z4048⟩⟩,⟨⟨Z300,(R u18 Z1081 18),(R u98 Z1932 98),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z541,Z1285,Z2200,Z3665⟩,⟨Z701,Z1432,Z2364,(R Z3976 u79 79)⟩,⟨Z922,(R (R Z1654 u95 95) u128 128),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,(R u39 Z1763 39),(R u127 (R u119 Z2850 119) 127)⟩,⟨(R u72 Z401 72),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2076,Z3323⟩,⟨Z601,Z1341,(R u48 Z2241 48),(R Z3919 u79 79)⟩,⟨Z726,Z1479,(R u34 (R u18 Z2551 18) 34),Z4007⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4160,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),(R u98 Z1828 98),Z2947⟩,⟨(R u65 Z443 65),Z1210,(R Z2112 u97 97),Z3505⟩,⟨Z622,(R (R Z1393 u95 95) u123 123),Z2285,(R Z3940 u79 79)⟩,⟨(R u48 Z796 48),Z1508,(R u119 Z2626 119),Z4031⟩⟩,⟨⟨(R u65 Z238 65),Z1052,Z1877,Z2995⟩,⟨Z517,Z1259,(R u98 Z2160 98),Z3604⟩,⟨Z654,Z1415,(R u48 Z2331 48),(R Z3961 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1551 u126 126),Z2671,Z4055⟩⟩,⟨⟨Z317,(R u18 Z1094 18),(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z548,(R u18 Z1290 18),(R Z2218 u111 111),Z3704⟩,⟨Z705,Z1438,(R (R Z2381 u112 112) u126 126),Z3982⟩,⟨Z935,(R u34 (R u1 Z1663 1) 34),(R u119 Z2739 119),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,(R u34 (R Z1729 u2 2) 34),(R u56 Z2757 56)⟩,⟨(R u72 Z332 72),(R u82 Z1114 82),Z1955,(R u62 Z3194 62)⟩,⟨(R Z561 u79 79),(R u82 Z1316 82),Z2223,Z3773⟩,⟨Z714,Z1446,(R (R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64) u176 176),Z3987⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4142,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z974 18),Z1780,(R (R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64) u184 184)⟩,⟨Z406,(R u119 Z1171 119),Z2088,Z3445⟩,⟨Z611,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2253,Z3924⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z4014⟩⟩,⟨⟨(R u1 Z211 1),Z1025,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z452 65),(R u72 Z1222 72),(R u34 Z2125 34),Z3525⟩,⟨Z632,Z1400,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3945⟩,⟨(R u72 Z820 72),(R u62 Z1516 62),Z2636,Z4039⟩⟩,⟨⟨(R u72 Z277 72),Z1064,(R (R Z1899 u97 97) u103 103),Z3071⟩,⟨Z525,Z1267,Z2172,Z3637⟩,⟨(R Z667 u79 79),Z1424,(R u62 Z2339 62),(R Z3966 u79 79)⟩,⟨(R u82 Z907 82),Z1620,(R Z2696 u120 120),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u98 Z1739 98),(R u62 Z2773 62)⟩,⟨(R u72 Z385 72),(R u82 Z1121 82),(R (R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55) u167 167),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨Z575,(R u82 Z1325 82),(R u48 Z2230 48),Z3823⟩,⟨Z718,Z1455,Z2512,Z3997⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),(R (R Z1795 u97 97) u103 103),Z2922⟩,⟨(R u1 Z423 1),(R u56 Z1186 56),Z2094,Z3489⟩,⟨Z615,Z1369,Z2265,Z3930⟩,⟨Z780,Z1500,Z2598,Z4020⟩⟩,⟨⟨(R u65 Z225 65),Z1038,Z1852,Z2969⟩,⟨Z491,Z1236,(R u98 Z2145 98),Z3553⟩,⟨Z639,Z1406,(R Z2324 u111 111),Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),Z1528,(R u56 Z2652 56),Z4044⟩⟩,⟨⟨(R u72 Z288 72),Z1074,Z1905,Z3091⟩,⟨Z531,Z1277,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3644⟩,⟨Z674,Z1428,(R u48 Z2344 48),(R Z3973 u79 79)⟩,⟨(R u82 Z914 82),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4122,(R u1 Z100 1),(R u1 Z100 1)⟩,Z963,Z1746,(R (R Z2805 u120 120) u126 126)⟩,⟨(R u72 Z398 72),Z1141,Z2065,Z3318⟩,⟨Z598,(R u82 Z1332 82),(R u48 Z2236 48),Z3866⟩,⟨Z722,(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2538 u97 97),Z4004⟩⟩,⟨⟨⟨Z175,Z4155,Z175,Z175⟩,(R u82 Z1007 82),(R u34 Z1813 34),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u65 Z437 65),(R u56 Z1197 56),Z2106,Z3496⟩,⟨Z619,(R (R Z1389 u95 95) u123 123),(R Z2275 u112 112),Z3935⟩,⟨(R u48 Z787 48),(R u62 Z1504 62),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4027⟩⟩,⟨⟨(R u65 Z232 65),Z1046,(R u39 Z1867 39),(R u62 Z2978 62)⟩,⟨(R Z510 u66 66),Z1248,(R u98 Z2154 98),Z3582⟩,⟨Z651,Z1412,(R (R Z2328 u111 111) u125 125),Z3956⟩,⟨(R u82 (R u65 Z862 65) 82),Z1538,Z2656,Z4050⟩⟩,⟨⟨Z314,(R u18 Z1083 18),(R u98 Z1936 98),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z542,Z1286,Z2205,Z3670⟩,⟨Z702,Z1433,(R (R Z2376 u112 112) u126 126),(R Z3978 u79 79)⟩,⟨Z924,(R (R Z1655 u95 95) u128 128),(R u119 Z2727 119),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4128,(R u65 Z115 65),(R u65 Z115 65)⟩,Z969,(R u39 Z1764 39),(R (R u119 (R Z2855 u103 103) 119) u120 120)⟩,⟨(R u72 Z402 72),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2077,Z3325⟩,⟨Z604,Z1343,(R u48 Z2242 48),Z3920⟩,⟨Z729,Z1481,(R u34 (R u18 Z2557 18) 34),Z4008⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,(R u82 Z1011 82),(R u98 Z1829 98),Z2948⟩,⟨(R u65 Z446 65),(R u72 Z1211 72),(R Z2114 u97 97),Z3506⟩,⟨Z624,Z1394,Z2294,Z3941⟩,⟨(R Z798 u8 8),(R u62 Z1509 62),(R u119 Z2627 119),Z4032⟩⟩,⟨⟨(R u65 Z239 65),Z1057,Z1886,(R Z3012 u126 126)⟩,⟨Z518,Z1260,(R u98 Z2161 98),Z3613⟩,⟨Z663,Z1418,(R u62 (R u48 Z2332 48) 62),(R Z3962 u79 79)⟩,⟨(R u82 Z901 82),(R Z1552 u126 126),Z2681,Z4057⟩⟩,⟨⟨(R u39 Z318 39),(R u82 Z1103 82),(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z554,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3706⟩,⟨Z707,Z1439,(R u48 Z2448 48),Z3983⟩,⟨Z936,(R u34 (R u1 Z1666 1) 34),(R u119 Z2742 119),Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
