import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155659) (lf 12685090997) (lf 66526426767385) (lf 3539291)) (node (lf 47832447000599) (lf 8389107757) (lf 1876069) (lf 117657408552976)) (node (lf 319523) (lf 15638012103) (lf 1666395641519816786) (lf 126455514972206)) (node (lf 11879686315) (lf 114912858316945) (lf 3309863) (lf 128657491050586))) (node (node (lf 900812294652559497) (lf 828762948696850582) (lf 50033349713947) (lf 3391851)) (node (lf 7969822190145161576596) (lf 4094042145) (lf 127558852821158) (lf 117657945423896)) (node (lf 56628540203047) (lf 120410416455883) (lf 68727597867061) (lf 133053121708086)) (node (lf 11142112669538808283150) (lf 133605092925651) (lf 3424567) (lf 1876092))) (node (node (lf 11745239183) (lf 101717107974297) (lf 68725718605853) (lf 3506547)) (node (lf 33537319477275) (lf 1745097) (lf 1630362445917470794) (lf 117658213859356)) (node (lf 11879653543) (lf 13758980237) (lf 68727329366109) (lf 14362001475)) (node (lf 7583703057) (lf 16443416787) (lf 3178821) (lf 7583703057))) (node (node (lf 7674638256168252850312) (lf 103916399648939) (lf 14832771233) (lf 3473789)) (node (lf 10738647182) (lf 127008023060679) (lf 68727060930605) (lf 14630469667)) (node (lf 90068884478223274941366282) (lf 12322848423038629232654) (lf 3350935) (lf 13825343566)) (node (lf 133603213631667) (lf 12617996333166656897046) (lf 3244369) (lf 133603213631667)))) (node (node (node (lf 1237129) (lf 16443154581) (lf 14564384969) (lf 3514795)) (node (lf 14429659287) (lf 103915929829532) (lf 958565) (lf 128652524994576)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 134706483585203) (lf 11677925422)) (node (lf 12685025453) (lf 14027399313) (lf 3326251) (lf 14630748250))) (node (node (lf 5033385995) (lf 3825655861) (lf 12765570287405265141786) (lf 3539307)) (node (lf 32437539397651) (lf 1441185969645944864) (lf 1908841) (lf 126454038577176)) (node (lf 127005338443943) (lf 119860593524939) (lf 112434676543674628493180980) (lf 113262180548666)) (node (lf 96768768655502) (lf 133055269994707) (lf 3391803) (lf 15436021862))) (node (node (lf 113811198713999) (lf 101717040857240) (lf 14832853205) (lf 3375481)) (node (lf 85837127663781805736280076) (lf 1876181) (lf 130307900334283) (lf 126454307012636)) (node (lf 11879653513) (lf 15906611405) (lf 1711436585663037500) (lf 15435874371)) (node (lf 63225610018867) (lf 16443482325) (lf 3293509) (lf 63225610018867))) (node (node (lf 5570224147) (lf 103366643826842) (lf 1777825) (lf 3408255)) (node (lf 2214830105) (lf 14430101703) (lf 130307430383788) (lf 917539)) (node (lf 129205167038635) (lf 114363102478534) (lf 3547567) (lf 119861129461846)) (node (lf 1482805) (lf 119311441748119) (lf 3277139) (lf 1482805)))) (node (node (node (lf 1368207) (lf 11437260579666835947558) (lf 14564270233) (lf 3359079)) (node (lf 1761431) (lf 4228341815) (lf 2007269) (lf 9664692240)) (node (lf 1482925) (lf 1663051) (lf 134156727763122) (lf 113261912113206)) (node (lf 15906349229) (lf 63227757764691) (lf 3457327) (lf 15705350250))) (node (node (lf 112710479126669) (lf 8120639543) (lf 120410684874907) (lf 3408241)) (node (lf 50031738707987) (lf 614467) (lf 66527500754985) (lf 10201530392)) (node (lf 127005875364007) (lf 5436448843) (lf 66528306077785) (lf 15369453626)) (node (lf 3288719401) (lf 5973385299) (lf 3350935) (lf 15704457322))) (node (node (lf 13892968591) (lf 33539064487979) (lf 14832738461) (lf 3473785)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 129758144512170) (lf 10469965852)) (node (lf 1400875) (lf 44535523139655) (lf 778303) (lf 983107)) (node (lf 63225878470707) (lf 52232775721043) (lf 3162443) (lf 63225878470707))) (node (node (lf 15944596496403) (lf 4094124085) (lf 63229100089443) (lf 3539327)) (node (lf 10805813393) (lf 5436416071) (lf 62129454063665) (lf 100067235512366)) (node (lf 128655344107691) (lf 1712209) (lf 3178789) (lf 128657222615126)) (node (lf 3825639445) (lf 118761685926038) (lf 3473751) (lf 3825639445)))) (node (node (node (lf 1630375) (lf 101717107957927) (lf 52233044189259) (lf 3506535)) (node (lf 48929945346069) (lf 4228358193) (lf 1612345848116068390) (lf 100065759117336)) (node (lf 1368103) (lf 50033081278475) (lf 66528306159701) (lf 15369420854)) (node (lf 25841409253391) (lf 63227757748243) (lf 3277107) (lf 16242221170))) (node (node (lf 1171471) (lf 8120639541) (lf 120410617757850) (lf 3539313)) (node (lf 120409073885339) (lf 630851) (lf 128108407095464) (lf 100066027552796)) (node (lf 3288670247) (lf 7315628109) (lf 1693419988130267224) (lf 133053390143546)) (node (lf 62125695688721) (lf 7852466261) (lf 3473729) (lf 1015920))) (node (node (lf 114910844690577) (lf 11584834534455804051498) (lf 6376054863) (lf 3375485)) (node (lf 10403111055) (lf 12027736550504451858498) (lf 68727060930667) (lf 12482723875)) (node (lf 32438747488267) (lf 12322848423588720623686) (lf 3195139) (lf 13825253454)) (node (lf 92487031319405306755432466) (lf 52232775720983) (lf 3408207) (lf 92487031319405306755432466))) (node (node (lf 116560313385109) (lf 68723570860085) (lf 133606435250403) (lf 100065222246416)) (node (lf 1319057) (lf 7047094345) (lf 1657386792259289136) (lf 117659421818926)) (node (lf 4094009387) (lf 62127843418129) (lf 3309861) (lf 14362312790)) (node (lf 12416622771) (lf 66526426882133) (lf 3391835) (lf 12416622771))))) (node (node (node (node (lf 548875) (lf 16443187381) (lf 12691760790363645214744) (lf 3244381)) (node (lf 47832446984211) (lf 8389107741) (lf 827491) (lf 119856431841296)) (node (lf 352291) (lf 13490512009) (lf 1666395641519816754) (lf 128654538260526)) (node (lf 12684992683) (lf 14027448521) (lf 3424553) (lf 14630649946))) (node (node (lf 2885804043) (lf 101167352037526) (lf 12765570287955625001034) (lf 3441003)) (node (lf 7969822186296669536392) (lf 3825606689) (lf 1044962122311188646) (lf 119856968712216)) (node (lf 10846928735012546469922) (lf 129206509478091) (lf 66528305913909) (lf 12214796342)) (node (lf 792729753094504590) (lf 133605361361107) (lf 3473719) (lf 128658296356966))) (node (node (lf 13892722831) (lf 101717107875993) (lf 68725718556701) (lf 3309941)) (node (lf 51129505521691) (lf 1876169) (lf 1630362445917470762) (lf 119857237147676)) (node (lf 12416524455) (lf 14832771277) (lf 68727329366077) (lf 14630469699)) (node (lf 97318323159184) (lf 14295916693) (lf 3195205) (lf 97318323159184))) (node (node (lf 5570207763) (lf 103916399648923) (lf 1810593) (lf 3539325)) (node (lf 10335993998) (lf 14430052551) (lf 110016824868412175078228012) (lf 1876003)) (node (lf 90068884532266470469812234) (lf 114912858300615) (lf 3416479) (lf 133054732320846)) (node (lf 102266796671155) (lf 12617996333166656798742) (lf 3293521) (lf 102266796671155)))) (node (node (node (lf 1368201) (lf 1499191) (lf 14564384921) (lf 3162467)) (node (lf 12282175639) (lf 516155) (lf 1876195) (lf 9664593936)) (node (lf 1417385) (lf 15638143177) (lf 133605898215603) (lf 11677958190)) (node (lf 11879686285) (lf 941365585509941392) (lf 3359023) (lf 15435874405))) (node (node (lf 5033517067) (lf 66524279136309) (lf 121510733439179) (lf 3244397)) (node (lf 50029725442067) (lf 1441185969377509408) (lf 66528037642343) (lf 128653061865496)) (node (lf 12282306727) (lf 128656686547147) (lf 112434676557187076642734132) (lf 117660227125306)) (node (lf 96218677297294) (lf 133055538430163) (lf 3440955) (lf 15436054630))) (node (node (lf 1433743) (lf 101717040758936) (lf 14832853197) (lf 3408249)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 130307900137643) (lf 128653330300956)) (node (lf 15637815465) (lf 15906480269) (lf 1711436585662906428) (lf 15704342595)) (node (lf 32439150206995) (lf 14832803989) (lf 3342661) (lf 32439150206995))) (node (node (lf 3422773267) (lf 103366643761306) (lf 1712289) (lf 3441023)) (node (lf 2214830097) (lf 15503843527) (lf 62129722695761) (lf 16241279011)) (node (lf 129205167055019) (lf 114363102478478) (lf 3383707) (lf 14362124374)) (node (lf 3825639475) (lf 119311441649815) (lf 3359063) (lf 3825639475)))) (node (node (node (lf 1630351) (lf 11437260579666835947542) (lf 977398781112287384) (lf 3408231)) (node (lf 14429905047) (lf 4228341807) (lf 1892455) (lf 85772107743256)) (node (lf 1876141) (lf 50033081294923) (lf 133605831098546) (lf 117659958689846)) (node (lf 15906218125) (lf 63228026200147) (lf 3506479) (lf 917605))) (node (node (lf 94568470151309) (lf 66524279136297) (lf 120960977617098) (lf 3441009)) (node (lf 50031738707979) (lf 680003) (lf 66528037642313) (lf 10201563160)) (node (lf 15503581351) (lf 6241755211) (lf 66528306077753) (lf 126456320278586)) (node (lf 62125695688745) (lf 6241820755) (lf 3375425) (lf 15704490090))) (node (node (lf 1187857) (lf 33539064487963) (lf 995415378645057692) (lf 3539321)) (node (lf 10805797015) (lf 56630687899719) (lf 129758144315562) (lf 10469998620)) (node (lf 32438747504683) (lf 52232238784587) (lf 25636356158) (lf 1015875)) (node (lf 63225878437907) (lf 48934106587207) (lf 3244363) (lf 63225878437907))) (node (node (lf 46732801122323) (lf 4094124077) (lf 106993846205060452603936802) (lf 83572547584016)) (node (lf 1319069) (lf 5973286983) (lf 1657386792527921232) (lf 102266258800686)) (node (lf 128655344124075) (lf 62127843434573) (lf 3195173) (lf 14362214486)) (node (lf 7852204085) (lf 118761685827734) (lf 3490135) (lf 7852204085)))) (node (node (node (lf 891803995751956616) (lf 828762948696850582) (lf 51133398278219) (lf 3539303)) (node (lf 48930482233367) (lf 4228325425) (lf 1612345298024710182) (lf 102264782405656)) (node (lf 30239724216359) (lf 58829174300683) (lf 66528306159669) (lf 126456051843126)) (node (lf 11142112670088899674150) (lf 63228026183699) (lf 3391797) (lf 983141))) (node (node (lf 43433863553039) (lf 3825541145) (lf 1810525) (lf 3359091)) (node (lf 14698373275) (lf 630857) (lf 1925227) (lf 102265050841116)) (node (lf 3825606697) (lf 14027432139) (lf 1693419988130267192) (lf 12483231802)) (node (lf 7583703085) (lf 7852499029) (lf 3506497) (lf 16241328242))) (node (node (lf 6493974569610265067656) (lf 11584834534455804051482) (lf 1576312102422495310) (lf 3391869)) (node (lf 87971266216078) (lf 118211393167559) (lf 62129722712141) (lf 548899)) (node (lf 58827831894059) (lf 12322785372643846045710) (lf 3285391) (lf 15369617486)) (node (lf 102816619602099) (lf 48934106488855) (lf 3457359) (lf 102816619602099))) (node (node (lf 116560313417877) (lf 68723570860077) (lf 128658297356515) (lf 102264245534736)) (node (lf 10805813401) (lf 7047159881) (lf 1990771) (lf 119858445107246)) (node (lf 7315234859) (lf 62127843385361) (lf 3326245) (lf 14630559834)) (node (lf 12685058227) (lf 66526426882121) (lf 3440987) (lf 12685058227))))) (node (node (node (node (lf 1161964990027153418) (lf 12685058197) (lf 14564384981) (lf 3211615)) (node (lf 1253527) (lf 103916399599773) (lf 860261) (lf 15369109520)) (node (lf 417827) (lf 14564335817) (lf 1666395641519685682) (lf 11677859886)) (node (lf 11611234445) (lf 14027448465) (lf 3162411) (lf 133055537627226))) (node (node (lf 5033287691) (lf 100617260679318) (lf 12765570287955625000986) (lf 3457387)) (node (lf 7969822190145161576584) (lf 1441185969646010416) (lf 127558852591782) (lf 10201374744)) (node (lf 10847144907794660253730) (lf 129207314784459) (lf 68727329169461) (lf 12214829110)) (node (lf 96768768688294) (lf 133605361377491) (lf 3522871) (lf 15435956326))) (node (node (lf 11745239183) (lf 833265998702641304) (lf 68725718491165) (lf 3342709)) (node (lf 51131384602653) (lf 1745101) (lf 1630362445917274154) (lf 10469810204)) (node (lf 15637749927) (lf 15906513101) (lf 68727329235005) (lf 827459)) (node (lf 1466419) (lf 14832836821) (lf 3227973) (lf 1466419))) (node (node (lf 1812127763) (lf 102816351084699) (lf 1777873) (lf 3359103)) (node (lf 1318945) (lf 15503794375) (lf 130307900154029) (lf 15435874339)) (node (lf 102816082665643) (lf 114912858300559) (lf 3449251) (lf 13825409102)) (node (lf 133053122248883) (lf 12617996332616565440534) (lf 3162451) (lf 133053122248883)))) (node (node (node (lf 1630345) (lf 31339772796967) (lf 119311441666201) (lf 3309923)) (node (lf 118209782161559) (lf 516151) (lf 1908965) (lf 133050571571216)) (node (lf 1482921) (lf 14564270217) (lf 134156727894226) (lf 102266795671606)) (node (lf 15906250925) (lf 1728595) (lf 3408175) (lf 15436914790))) (node (node (lf 15944059559947) (lf 3825655849) (lf 121510733439131) (lf 3285391)) (node (lf 50029725442059) (lf 1441184869865881632) (lf 62129454243913) (lf 10201464856)) (node (lf 127005875314855) (lf 128657491853515) (lf 134706483601589) (lf 119859250413626)) (node (lf 1450033) (lf 133055538446547) (lf 3473723) (lf 15704391786))) (node (node (lf 1695887) (lf 101716906541208) (lf 14832853149) (lf 3424633)) (node (lf 8117414157133615939732) (lf 1630279) (lf 129207851638955) (lf 10469900316)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 1711436585126035516) (lf 917571)) (node (lf 63225878454323) (lf 16443416725) (lf 3211591) (lf 63225878454323))) (node (node (lf 5570256915) (lf 102816283967642) (lf 120960776274080) (lf 3473791)) (node (lf 2214797329) (lf 15503909063) (lf 62129722695729) (lf 983075)) (node (lf 102266259734699) (lf 114363102445710) (lf 3490077) (lf 15369683030)) (node (lf 4094074931) (lf 118211661586583) (lf 3408215) (lf 4094074931)))) (node (node (node (lf 1368215) (lf 11437260579666835849238) (lf 1794139) (lf 3424615)) (node (lf 14429905047) (lf 4228309039) (lf 1612345848116297798) (lf 10200834072)) (node (lf 1876149) (lf 58829979623499) (lf 2007157) (lf 119858981978166)) (node (lf 1433647) (lf 63228026216531) (lf 3522863) (lf 1876080))) (node (node (lf 112161729937549) (lf 66524279136281) (lf 120960977617050) (lf 3457393)) (node (lf 12550643867) (lf 811075) (lf 66528037642281) (lf 10469269532)) (node (lf 15503646887) (lf 6241787981) (lf 66528305946681) (lf 128655343566906)) (node (lf 3288719377) (lf 7852433491) (lf 3408193) (lf 16241279088))) (node (node (lf 44532435656719) (lf 33539064422427) (lf 6376087639) (lf 3187075)) (node (lf 10805797007) (lf 56630687948871) (lf 129207784521898) (lf 11677319203)) (node (lf 58827026571307) (lf 52232238784583) (lf 3162371) (lf 117661569302606)) (node (lf 92484965266054652776169490) (lf 48934106587159) (lf 3342667) (lf 92484965266054652776169490))) (node (node (lf 29139004497941) (lf 4094124061) (lf 106994141352965631956762658) (lf 85771570872336)) (node (lf 10805780625) (lf 7047028807) (lf 1657386792527921200) (lf 11677491246)) (node (lf 1417261) (lf 62127843434569) (lf 3227941) (lf 133055269191766)) (node (lf 7852236853) (lf 118211594469526) (lf 3342681) (lf 7852236853)))) (node (node (node (lf 22541666230281) (lf 101167352135846) (lf 51133398278171) (lf 3342697)) (node (lf 6789122479188201341064) (lf 4094107697) (lf 127008828350631) (lf 10201096216)) (node (lf 56628003282983) (lf 58829979607051) (lf 68727329415221) (lf 128655075131446)) (node (lf 11142112670088899674126) (lf 102157552558725185994768402) (lf 3359031) (lf 1876088))) (node (node (lf 43433863536651) (lf 8120639529) (lf 68725718605909) (lf 3391859)) (node (lf 119859250954395) (lf 11953940565911115726914) (lf 59930564976683) (lf 10469531676)) (node (lf 7046897705) (lf 14832738507) (lf 1693419988130136120) (lf 12483264570)) (node (lf 3288670225) (lf 14564368595) (lf 3522881) (lf 16241361010))) (node (node (lf 7674566190327676371080) (lf 11584834534455803985946) (lf 1810649) (lf 3416479)) (node (lf 10738679958) (lf 127007486189767) (lf 62129722712109) (lf 13825064995)) (node (lf 58827831861259) (lf 12322848423588720623630) (lf 3293443) (lf 126457662455886)) (node (lf 133602945179827) (lf 52232641470487) (lf 3490127) (lf 133602945179827))) (node (node (lf 1237015) (lf 68723570860061) (lf 133056343867619) (lf 9664225296)) (node (lf 10805813393) (lf 14027399367) (lf 64329148555347) (lf 11677769774)) (node (lf 4094042157) (lf 12396576851988690042896) (lf 3162407) (lf 15369715802)) (node (lf 12148170901) (lf 66526426882073) (lf 3473755) (lf 12148170901))))) (node (node (node (node (lf 1171593) (lf 16443220149) (lf 119311441764505) (lf 3318163)) (node (lf 12282175639) (lf 103916332548268) (lf 893029) (lf 126453501706256)) (node (lf 811043) (lf 15638077641) (lf 1666395090623021106) (lf 133052584837166)) (node (lf 15906218155) (lf 14027432081) (lf 3244331) (lf 14630715482))) (node (node (lf 2885902347) (lf 1515577) (lf 12765570287955624935450) (lf 3506539)) (node (lf 1269787) (lf 1441185969646010400) (lf 127008761233574) (lf 15369175064)) (node (lf 100617059377319) (lf 129207314800843) (lf 112434528969722038816768052) (lf 12482797626)) (node (lf 96768768688270) (lf 119861130461395) (lf 3359035) (lf 133056342933606))) (node (node (lf 13892722831) (lf 101717040857256) (lf 12839352759550854397980) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 1876173) (lf 1630361895557480490) (lf 15369207836)) (node (lf 12416589993) (lf 14027432077) (lf 1711436585663037532) (lf 1876035)) (node (lf 32439284441139) (lf 16443449557) (lf 3260741) (lf 32439284441139))) (node (node (lf 3422740499) (lf 103366643826858) (lf 14564335777) (lf 3383707)) (node (lf 18143888220177) (lf 127008023109831) (lf 130307833233612) (lf 15704342563)) (node (lf 129204361732267) (lf 114912858267791) (lf 3482023) (lf 13825441870)) (node (lf 133053390684339) (lf 119311441748167) (lf 3195219) (lf 133053390684339)))) (node (node (node (lf 1237135) (lf 31339772796951) (lf 14564368537) (lf 3342691)) (node (lf 1499287) (lf 516143) (lf 1941733) (lf 9664659472)) (node (lf 1876137) (lf 15638012041) (lf 134156727894194) (lf 12214362166)) (node (lf 12684992653) (lf 50033618231379) (lf 3440943) (lf 15704342629))) (node (node (lf 24740957921293) (lf 3825655833) (lf 121510733373595) (lf 3375473)) (node (lf 50031738724379) (lf 581699) (lf 62129454243881) (lf 133051108442136)) (node (lf 12282355879) (lf 1679437) (lf 134705476960436) (lf 12483076154)) (node (lf 3288719405) (lf 1744981) (lf 3522875) (lf 133056611369066))) (node (node (lf 13892968591) (lf 1531963) (lf 14832803997) (lf 3449251)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 129758144512202) (lf 133051376877596)) (node (lf 15637749897) (lf 1695823) (lf 14020088509751603462204) (lf 16241279043)) (node (lf 32439284424723) (lf 1761367) (lf 3293511) (lf 32439284424723))) (node (node (lf 5570453523) (lf 1548349) (lf 1859683) (lf 3506559)) (node (lf 10805813401) (lf 1646665) (lf 62129722499121) (lf 1015843)) (node (lf 128654538801323) (lf 113813011087502) (lf 3522845) (lf 126458199326806)) (node (lf 4094107701) (lf 118761685926086) (lf 3424599) (lf 4094107701)))) (node (node (node (lf 1630359) (lf 11437260579116744491030) (lf 52233044189267) (lf 3457383)) (node (lf 1253401) (lf 4228358201) (lf 1612345848116297766) (lf 95667712540696)) (node (lf 125356406571176) (lf 58829979639883) (lf 68727597867123) (lf 12214640694)) (node (lf 26941189349415) (lf 50033618214931) (lf 3162419) (lf 16241279077))) (node (node (lf 112161730035853) (lf 3825639449) (lf 120960977551514) (lf 3482023)) (node (lf 14698127515) (lf 598083) (lf 108807751456828358694338600) (lf 95667980976156)) (node (lf 1384489) (lf 7315529805) (lf 66527500640313) (lf 12483166266)) (node (lf 7583703087) (lf 6241853525) (lf 3440961) (lf 983152))) (node (node (lf 114909770817673) (lf 32439015923739) (lf 6376087631) (lf 3219847)) (node (lf 10805764239) (lf 12027664488512367419458) (lf 1941613) (lf 12214255651)) (node (lf 58827831877675) (lf 52232104534031) (lf 3187075) (lf 119860592590926)) (node (lf 92487031301390908245950482) (lf 52232775721031) (lf 3359055) (lf 92487031301390908245950482))) (node (node (lf 117108525703317) (lf 8389107771) (lf 106994141370980030466244642) (lf 95667175669776)) (node (lf 1319065) (lf 5973352521) (lf 1657386792527724592) (lf 113261375242286)) (node (lf 3288703019) (lf 62127843434513) (lf 3260709) (lf 14362280022)) (node (lf 93091568025198314593337364) (lf 1777753) (lf 3359067) (lf 93091568025198314593337364)))) (node (node (node (lf 10268844169) (lf 101167352135830) (lf 52232909905995) (lf 3359083)) (node (lf 7969714099905612644488) (lf 4094107681) (lf 127558852821190) (lf 113259898847256)) (node (lf 56628540153895) (lf 99739700883462732043010058) (lf 68727597867093) (lf 12214730806)) (node (lf 11142112670088899641358) (lf 120410953392339) (lf 3408183) (lf 1015909))) (node (node (lf 1187983) (lf 8120639513) (lf 68725718605901) (lf 3424627)) (node (lf 1286173) (lf 1679561) (lf 58830516477995) (lf 113260167282716)) (node (lf 89464347826477860678582280) (lf 15906480331) (lf 1693419987324829752) (lf 13825065027)) (node (lf 7583703081) (lf 14832804051) (lf 3547567) (lf 1015928))) (node (node (lf 7674638256168252850316) (lf 11584834533905444192282) (lf 1810641) (lf 3441021)) (node (lf 10738679950) (lf 13893181639) (lf 68727060930637) (lf 14362001443)) (node (lf 90067113590792198824411146) (lf 12322848423588720590862) (lf 3326211) (lf 128656685744206)) (node (lf 133603213615283) (lf 12617996333166656897094) (lf 3539279) (lf 133603213615283))) (node (node (lf 30238247673875) (lf 8389107765) (lf 133056612303075) (lf 113259361976336)) (node (lf 10805780625) (lf 14564270279) (lf 64329148555315) (lf 15369355310)) (node (lf 7315365933) (lf 14027448525) (lf 3211559) (lf 126458467762266)) (node (lf 16443154611) (lf 66526426865689) (lf 3490139) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19da3e0c3a507dd 0xfc23e1c1c1036e 0x125a284c21f0a12 0xb2a3e2c101020e) (w 0xb3424a47c7860a 0x1f2e3e184f88f93 0x16cc3e6c6670c21 0x1854327858e8f9f)) (q (w 0x1f4e04483f08fa3 0xdaa3eac6670b65 0x15a42de43818702 0x1f5e05382688b7b) (w 0x16dc3ecc64f0c99 0x193432786328fb7 0x1f7e0e082aa8fbb 0xb2a3f0c479093d))) (q (q (w 0x199c2c5440d881a 0xa3c14686f08fc7 0x1f9e25585388fcb 0x154a3f4c09107e5) (w 0x19942a947eb8cde 0x19243f7c56b0fdb 0x1fce33386488fe3 0x1fd62b2864d0a79)) (q (w 0x19223fbc6670cc9 0x1f9c24a87f98f9a 0x199c2d347fb8956 0x172430385788ffb) (w 0x14f23ffc2bd0212 0x1f6c15548018fe2 0x159c30b48038a7a 0x1922403c49b100b)))) (q (q (q (w 0x1fc43f347f78fee 0x202e324853a9013 0x16722c5c7d50b15 0x21c10f47f38fe6) (w 0x10ca407c6a1101b 0x51425c4811864e 0x20561d284329027 0x1f1a40bc00f06d9)) (q (w 0x206e1b688198676 0x199440ec6670c5d 0x12ac2a984f9103f 0x208e147819e9043) (w 0x1fb62b5828b0fd9 0xc261b283090035 0x138c2ba86470c55 0x5ac0d544e38212))) (q (q (w 0x2096090819a8c57 0x18ba413c1e1043d 0x78413348298fc6 0x20b60db82aa9057) (w 0x20be2a985690ce1 0xf7a418c2750d99 0x4641124833859a 0x20de02881a8906b)) (q (w 0x20e6145828d0e19 0x87240dc81b06dd 0x12ac3e5483b829a 0x20f60ad819c8f97) (w 0x20fe147828b0de5 0x1292420c53709f1 0xe141b648438266 0x211e07c80e0908b))))) (q (q (q (q (w 0x15c42cbc6550b2d 0x38a0ebc10903ae 0x8c410848498126 0xfc41e3850c9097) (w 0x9dc152484d8742 0x2146101852e909f 0x214e29082790a91 0x6ce0d984b509e9)) (q (w 0x215617e830507e5 0x13cc42bc81d0c21 0x14fc3ee84f490b3 0x217626c84ab10b7) (w 0x16ca3ebc26f0fad 0xef440c485f8ffa 0x218e32385c490c3 0x111e22382bd0c06))) (q (q (w 0x382301c1310941 0x22438948658112 0x37a433c0dd010e 0x15ac32c486980a2) (w 0x21b614582a890d7 0x1772437c6370bb5 0x164e2c985dd8c12 0x16d22d0c5650b41)) (q (w 0xaa4438c65b0cba 0x21d633385f690e7 0x196243bc65d0b51 0xe0c165487990ea) (w 0x21f6173836890f7 0x154a43dc44b10f5 0x20bc2d2487f8cd6 0x101e203840c905f)))) (q (q (q (w 0x103637d80510ead 0x220622b84590ed1 0x67c441c5670b21 0xdfc16548858b72) (w 0x1c4c22a8714910f 0x1db422a877c9113 0x1676333859c9117 0x16ca446c7db0a79)) (q (w 0x224610a888f8b3a 0x17aa2f7c64f0bdd 0x18dc33648938cce 0x16462a98591112b) (w 0x15a42ca4897833e 0x1c4c11887768b2b 0x226e09882249133 0x69a44ec65d0cb5))) (q (q (w 0x156c2cc489f80a2 0x45a0ecc57703b2 0x170415e455b8eda 0x16663d081168aef) (w 0x158608485610af5 0x122c2bdc4910a1d 0x228e05d80e29143 0x38a452c16b09a5)) (q (w 0x11e426848a780a2 0x22ae44282a89153 0x17e2456c6670bad 0x10942f688af8cba) (w 0x22c6173836c8bdb 0x22ce2b286150931 0x1b4a45ac1310355 0x199245bc27704ea)))))) (q (q (q (q (q (w 0x1f562a982a90faa 0x9d436448b98506 0xa0c38548bb8e66 0xa0c3d948bd8d6e) (w 0x12ac24c48bf8d96 0x215e42b84f89183 0x1432461c1fd00f5 0x19ba462c48b0922)) (q (w 0x159c31a48c78c12 0x232e333861e9193 0xbac1b648cd8c92 0x9f40ad825c919f) (w 0x92c086824891a3 0x92e0da82aa8493 0x15440da88850555 0x234e41484f4910b))) (q (q (w 0xcb231fc64f0c7d 0x207430f48d58676 0x2366466853a91af 0x16cc46dc6670c75) (w 0x10e419e832a91bb 0x21c415348df886a 0x1dfa471c54b11c3 0x2212472c7150242)) (q (w 0x232c32c48858242 0x23a61cf82ca91cf 0x18ea475c1c504cd 0x192429f486b90d6) (w 0x152c2b2865e91db 0x80413445658c9a 0x227432548ef83f2 0x23ce29d854711e3)))) (q (q (q (w 0x96a47ac0bb01bd 0x23e615388f790be 0x15c447dc6550aa9 0x14f247ec109000a) (w 0x197431e45198a32 0x14f41ec821291ff 0x15ac2b186490b3e 0x158e2a8863b0c7a)) (q (w 0xf4410987f30a79 0x15442b1850507ba 0x18f432e861287bb 0x167e11887b08ac7) (w 0x18ee0ce858b0551 0x18f608c81c50435 0x15562ab85550009 0x155e2b5861f0985))) (q (q (w 0xdb230fc89d0c61 0x145c2824901802e 0x8543f9853e9207 0x24160c081708fe7) (w 0x241e2d4865d0b19 0x242611782310d61 0xa9c485c85f04b9 0x1c22486c55104ee)) (q (w 0x1bc2487c73b02b6 0x2ec21a49118462 0x15440e8825e9227 0x15a62b485ae922b) (w 0x145c2a54915922a 0x2466090849a922f 0x196223ec48b08f9 0x134070491b8ffa))))) (q (q (q (q (w 0x247e2b385a2923b 0x6ac2d3815104b9 0xc9c1b745a78ad6 0xf7628b83dc9243) (w 0x8c4155492383a2 0x249e25588ec924b 0x175a494c4ab0a7d 0x159c2dc481d903a)) (q (w 0x24ae0a881aa8acf 0x23e2496c0190351 0x18d247cc55104ea 0x24be15585678ace) (w 0x74447c493189ee 0x24d60e885069267 0x84a469c8d30339 0x189249bc2a7111e))) (q (q (w 0x24ee2d689398c6e 0x24f60c18189034d 0x96a48fc91f0c2d 0x24ec12e493f83a2) (w 0x18824a0c15b098a 0x24ec26146218cba 0x15a412c493b84ba 0x20a6414819c9287)) (q (w 0x17042f2c6550bc9 0x17424a2c2bd073a 0xaf418f85c10caa 0x251e28b87668ba3) (w 0x14fa43dc44910f5 0x15443ef49498952 0x1c140da868a8fbf 0x25360ca81b71297)))) (q (q (q (w 0x15324a5c7c31295 0x1f0c27a494f89b2 0x254e235836c92a3 0xfc416d84050595) (w 0x136427b495587ea 0x2566327861492af 0x10da4adc2e706dd 0x112c165495d8896)) (q (w 0x2586225843292bf 0x544b1c01907e9 0x259e028836a92cb 0xfca4b4c46b01c1) (w 0xcf421a496b8032 0x25be08881c292db 0xb2a430c86107e5 0xfd24b8c4050812))) (q (q (w 0x11a406e497385d2 0x25de085824c92eb 0xb2a4bcc04d06dd 0x11244af497b877e) (w 0x145c1fe853c92fb 0x24ee2a8893a92ff 0x37a1b3c36701c1 0xd8c1f7498188c6)) (q (w 0x126448f82149307 0x221e1c18886923f 0x1df24c2c05106dd 0x15324c3c75b08ae) (w 0x17022b5c56b0cb2 0x23ee15e800511f6 0x26260e381cf11f9 0x12ac0908857092d))))))) (q (q (q (q (q (q (w 0x262e103852e90af 0x26363b284570f0d 0x263e38a84570e21 0x264634f84570d45) (w 0x8924c9c46f0a1d 0x11543aa499583c2 0x1d6a4cbc8810eae 0x9b24ccc76d08b2)) (q (w 0x147c3ff499b83c2 0x11643b8499d8a42 0x116433f499f8ebe 0x116437c49a18d02) (w 0x11643b049a38dee 0x115439649a58ee6 0x11543bf49a78e56 0x115437d49a98ede))) (q (q (w 0x115435149ab8df2 0x8bc34b49ad8d42 0x48435449af8de2 0x84c10b89af045e) (w 0x11543c149af8aa2 0x3e406f49b18ee6 0x11ee245847a9367 0x14324dac3a507e1)) (q (w 0xe8c21a89b78792 0x23de47b886c9373 0x1bdc443832706d1 0x1bfc23c870105aa) (w 0x76408449bb859a 0x6b40d3894a83b3 0x25b64b68438937b 0x11f24dfc1e10a25)))) (q (q (q (w 0x145c40049c1893a 0x271645786689387 0x23ea4e3c5530846 0x14324e4c3130632) (w 0xcac21949cb88f2 0x273e14182a6939b 0x9a2446c88d054d 0x1f942a949d18176)) (q (w 0x131c12b850693a7 0x108c2b585f693ab 0x10e4266826c8ad7 0x136426049d78176) (w 0xaf443185e093b3 0x178617b83b106fa 0xe3e1cb838f11f5 0xe5e208840f0595))) (q (q (w 0x19bc27a82990aa5 0x17fc33386090c5e 0x17de211856b0bee 0x189631286370bf9) (w 0x19be0ff820704cd 0x154a431c2e707e9 0x8fc29f48fb8cd2 0x3d407049db8d2e)) (q (w 0xe06190838093bb 0x12bc4efc1bf09e9 0x172430385790212 0xee40fa8281057a) (w 0x18bc32c85470a9a 0x278e0f0850e93c3 0xa9c38387e5107e 0x9fc28a81f30a3a))))) (q (q (q (q (w 0x37a28ec27f0a92 0x279602380f1016a 0x84a4efc4b513bd 0x19b42a9482f905e) (w 0x27a6146821293cf 0x231e2a988c70be5 0x196c4f5c65d11f5 0x88a4f7c54713db)) (q (w 0x19a24f8c12b0486 0xaf232dc65b0cba 0x28434b45cb8b96 0x27d600c84a093e7) (w 0x42c25c89f7893e 0x11e44fdc4e913f3 0x225430b49fd858a 0x1c1425584950aa6))) (q (q (w 0x27fe0468696912b 0x12ac24a87f90a7d 0x15323fcc7010e0a 0x216424a4a0190e2) (w 0x99c13b86f290b3 0xa5c2a94a0384de 0x145429d870b0a92 0x281607280dc852f)) (q (w 0x1532503c6090be5 0x1ada504c5530cb6 0xa6c2a94a0b8882 0x18bc33684f50537) (w 0x184430b86670c6e 0x1c143fc84ab092a 0x19b414b4a0d8e02 0x199c31b86490cb2)))) (q (q (q (w 0x11bc24a86110c2e 0x13a4255818709aa 0xb1426b86ff0e0a 0x283e37b8457052f) (w 0x11b421d89e10e15 0xddc1b9867701fe 0x199c31784f306e2 0x1bd425584950c22)) (q (w 0x28461fb86fd0daa 0x15a43384a138e0a 0x11b212fc55304be 0x1f742794a1581ee) (w 0x1c142558a178fce 0x16fc2d24a198e02 0x287607280e09437 0x287e1f7801707e1))) (q (q (w 0xb1437f8a2192e2 0xb341b883689447 0x1c0426b82971432 0x1c2250cc7090a2a) (w 0x286437b82d5052e 0xb344bc4a198e02 0x1bda4bcc709141a 0x25e43848a0d05aa)) (q (w 0x135c50c850d08de 0x1c0451186f91356 0xdac009836892f3 0x1f2c40f89d2941b) (w 0xe143828a198e12 0x283a512ca0d06e2 0x2894507c6f705aa 0x284c34b4a278e12)))))) (q (q (q (q (q (w 0xb5438483fd07f6 0x14342378a250dee 0x288c37c84d7144e 0x89c29d4a138e02) (w 0x1c31b80a30ca2 0xb34279836f0c6a 0xdc438282970956 0xf3428a84d7141a)) (q (w 0x1a5c0458a0f0e12 0xa5e1fb870907fa 0x252c21d80ff08d9 0x13cc27a854d06e2) (w 0x1994333862f0cb2 0x20fc13b86970aa6 0x1c2438283fd0956 0xa5c28881e10de6))) (q (q (w 0x26ac4bc83f71426 0x1c0426b8a230df2 0x152214bc70b0df6 0x197c2a984f50532) (w 0x1934327866b0c66 0x1c0438284ab0fce 0xa6638587090a2a 0x24444e987f70a75)) (q (w 0x154c32d8548879b 0x1bcc41f82770cb7 0x1c1425583cd03c2 0x1c2438589ab0fef) (w 0x144c28a83c7143e 0x135c14b84c90a1a 0x112421942978e02 0x268c3fb4979852e)))) (q (q (q (w 0xf1c50f87090e16 0xc9c28685130a2a 0x135c14b89790992 0x5c07142978e02) (w 0x1fde07b80dc8993 0x5b24bcc0f70d2d 0x1bfc4fe4a0f84ca 0xfdc1f74297852e)) (q (w 0x110407986b693fb 0x288e0ff852e9427 0xfc437c4a258dfe 0x14fc24a83f705aa) (w 0x199c32786490c2a 0x20bc332866b00fa 0x1bc448887e513a6 0x3c40674a278956))) (q (q (w 0x1f0c22080a70d6e 0x16bc27a854d04b6 0x199c2df862f0cb2 0x9dc2a986650ce2) (w 0x78437982870516 0x1c242558a2703ba 0x714512850d08de 0x1c2c38087050696)) (q (w 0x139450686f708ae 0xb2c19f8349068a 0xa1e26b82970dfe 0xd2e25585150799) (w 0x8741e6c015043d 0x1c24428834b144b 0x1bdc22b82870a22 0x1c141a2833f141a))))) (q (q (q (q (w 0x1bfc14b82cb0e02 0xa1c21986fa850f 0xa5c1658349067e 0x288c28942878dfe) (w 0x288e23c834b8a1a 0xa1e37f8297050e 0x1ada14bc1e1107d 0x231c1ef4a27816e)) (q (w 0x193c33589d2918f 0x1bc411a853f0c9a 0x207e40f85529453 0x1f0c515c03f01c1) (w 0x1934327863309ea 0x1a5c234823f0a7e 0x19361fb83e90816 0x8fc516c0ff0d2d))) (q (q (w 0x13d429f8a2f8f86 0x892518c62f0c92 0x20fc0f0809312d6 0x282a519c55313a6) (w 0xbdc3e189e101fa 0x18bc51884f309ea 0x11b451986650cce 0x283437b84570c9a)) (q (w 0x1b5437a83a50df6 0x1c0438284ab0dfa 0x19542e0464d865e 0x11dc505c2bd0c16) (w 0x1f9c24a83750a3e 0x18bc324861909e6 0x17ac2f986670c12 0x17ce16a84ab07be)))) (q (q (q (w 0xddc306847710b1 0x3fc2e486770c0e 0xff423682bd0d2e 0x17cc1fb83fb07f2) (w 0x283437b89a305aa 0xd14385864d0df2 0x1bd4197833f0692 0x12ec27d86fd0daa)) (q (w 0x12ac143838d09ae 0x17ce38087090e0a 0x28341888a130bed 0xe844d587050956) (w 0x135c1c687010e12 0xe8c37d870b08da 0xa1c16583bd077e 0x28c22fbc6ff0be6))) (q (q (w 0x15aa326c3df1126 0x22f426a84410622 0x284407d846f0d6e 0x19341fd83fd0d2e) (w 0x61c2fb86f705aa 0x12ac236870b09d2 0xe844d586f90e0a 0xef41df83a30df6)) (q (w 0x1c242f986ff0596 0x135c143838d0e02 0x2864415883e8bef 0x13a42a981870322) (w 0x19b41c287050dfe 0xdc427986350c6e 0x64626b87050956 0xc4c23b83fb1415)))))))) (q (q (q (q (q (q (q (w 0xb541ac885907be 0x17c42eb81910dee 0x18d431786370cce 0x1be42fb837109e6) (w 0xe8c1d086fb1356 0x12ac2f982cb075e 0x1bf436a86f50e0a 0x135c25d84fb0dfe)) (q (w 0x1c043848287071a 0x17c625584948323 0x13522f9c0ff0ced 0x4b425045f78622) (w 0x135450784368c6b 0xb2c19f834909ca 0xaf2326c4790746 0x12a44fb45c58b8a))) (q (q (w 0x216617584a69057 0x204e24f8813094d 0x9742d4c9eb0b51 0x10541d3828693d7) (w 0x1bfc23c881305da 0xb144fd4a0f8322 0x64437f8479141e 0x43425c89f493f7)) (q (w 0xe8c326850f0a5e 0x1bfc40989fb0df6 0x6460c88479050e 0x221c143c3231419) (w 0x152a4fac2cb0c9b 0xc944b049fb917a 0x20fa507c6fb12c3 0x172415e4a118176)))) (q (q (q (w 0x1fe411f86969427 0x2441f883f70816 0x133c1b4846f059a 0x1fe250cc32306fe) (w 0xd2c2378709047e 0x24c51447f98dfe 0x115c3fc82cd07ea 0x1c0438287090956)) (q (w 0xfdc2058697141e 0x64450c86f7143e 0x1fe638486ff0596 0x78428888511449) (w 0x19b42a987e5107e 0xb5424a86170c6e 0x12ac22a89f50dee 0x11bc38087050e12))) (q (q (w 0x1fe437c86ff0696 0x185e37f82cb141e 0x1fe611f80e9054d 0x17fa507c911054d) (w 0xa5c3f245ff8c12 0x28664048704852f 0x1c0244ac8950e01 0x11bc44a4a199432)) (q (w 0x16a62d4825a9453 0x268c519c405143d 0x28de14b8894946b 0x244410983db0a7d) (w 0x23c06e4a398de2 0x2bc35b80f31477 0x1bcc13b825b014e 0x16942d78a3903c2))))) (q (q (q (q (w 0x19c433385bf0c92 0x12ac14b85530cca 0x7143808a370e0a 0x144437c87090b4b) (w 0x16be385850d08de 0x151a51cc329099d 0xaf451ec4df087e 0x199c32a86590b82)) (q (w 0x11dc1fd86650c16 0xa5c2d28a190aa6 0x13ec37e86d50dea 0x3822d2c7050976) (w 0x28fe11285c18022 0x29063f280f7010e 0x89c48881190439 0x192430a853b092e))) (q (q (w 0x199433586670c9e 0x87409b824c9487 0x125c2c081190246 0x199c2e486110c0e) (w 0x137c32482d3057a 0xff414c85390ff6 0x274c1468a410d2e 0x144c2378a430aa6)) (q (w 0x1bd438284ab0b4a 0x1c241d786fd0daa 0x1c2c29685150e02 0xa6637c85af0c2e) (w 0x1434288846f146d 0x14b604987e485a7 0x27fa2c0ca330c2d 0xa622d7c911047e)))) (q (q (q (w 0xb5416942998b02 0x1c0422488110dee 0x1bec384861705a7 0x11b22c0c6f90532) (w 0x17261b883770be6 0x19b427c829b0a75 0x199c31b862f0c92 0x12ac1ac85d70bb6)) (q (w 0x19da14dc7010e0a 0xddc23685d781f2 0xb54382829b06e2 0x204418886f70e02) (w 0x160428a83c90866 0xa6437d87090c2e 0xf1c169429b8df2 0x1c2430b86f90536))) (q (q (w 0x185c51982990df6 0xa6e22488108533 0x28d451982d39356 0x109214cc6170532) (w 0x1c222c0c553138a 0xb5444a45db912a 0x185e1c287ca8be7 0x5b231bc2d506b1)) (q (w 0xca421a826513f2 0xb141e4881305d6 0x5b2336c5130a1a 0x19b2130c2610306) (w 0x133c37f834b0dfe 0x64414c88a908f2 0x19b617383ee8533 0x22324e2c0a701b9)))))) (q (q (q (q (q (w 0x1f441a49d3847e 0x17ac30883e1092e 0x8fc29f86490cce 0x1f94520869707fa) (w 0x11bc38487050956 0x1c041c682970a1e 0xa6437f82cb0782 0x33407e89508bd7)) (q (w 0x29c2d286b70a82 0x17e421184290882 0x19a4333865d0c5e 0x1c2c25585530cca) (w 0xc4413087050e12 0x64428584d1099e 0xebc37d8701071a 0x1bfc16583bf0786))) (q (q (w 0x176a2d2c5eb0532 0x185a2fcc70105aa 0x894507461186e2 0x1334072800f1406) (w 0x1844506846d06da 0x18bc30a84970232 0x199c32782cd0b66 0x199433584ab112a)) (q (w 0x1bdc38285530e12 0x26ac38086f90bf2 0x1bfc16583bf077a 0x1694287870b08de) (w 0x1bfc16583c10bd6 0x16964d586f90532 0x14ba2f5c49110a1 0x123425c452f8922)))) (q (q (q (w 0x13a624784e88973 0x262a273c48f09cd 0x40c0b045f98792 0x14a6244852882c3) (w 0xc7a16cc2af05b1 0x40c0b1431f8562 0x12de24284b682c7 0x149a295c4890a55)) (q (w 0x4140ea45278912 0x48e080812283ab 0x57a1cec2b30739 0x404092415f8206) (w 0xb5e15782d6824b 0x11ca23ac10708e9 0x41c23b4473820e 0x184604589f088ef))) (q (q (w 0x213a184c2df0611 0xa3442546158516 0x75e08281d68c2f 0x27222f0c2b30bc1) (w 0xacc1c746658562 0x15762ae8004871f 0x122afc55f0009 0x15c408440058ab2)) (q (w 0x15c62b981088ab3 0x4222b9c5750211 0x160c09f41098af2 0x7de2cd81f6827f) (w 0xaf22bac5c30579 0x181422d42bd8b8e 0x154e338855288b7 0x4fa0fbc65d03ed))))) (q (q (q (q (w 0x18242b6413f8c9e 0x15be2df856e8adb 0x15f22bcc6550c15 0x19542c2457d8caa) (w 0x161632b85e68b07 0x15c2002c6570009 0x195c2ba45718cae 0x15ce32385728aeb)) (q (w 0xaf22cdc6470b89 0x181c2e742bd8c5a 0x170e30385e28b7f 0x284a2aec6070ab9) (w 0x16c42c445c58c0e 0x157e2d8855e8b13 0x11ca23ac2b508e9 0xad423b4473856a))) (q (q (w 0x11d6241847488ef 0x11da239c48308e5 0x122c23f44778906 0x16c624885f888ff) (w 0x16922e3c29311a1 0xa6416583a10746 0x11a407045a58dfe 0x6400883f30b9f)) (q (w 0xe9c29685e3844a 0x10da2f3c2970fca 0x179c22583251422 0xfe42e245f9858a) (w 0x181e1ef860587f6 0x21fc23b85ef0c1a 0x1bd437e8709112a 0xcbc1c684bb09f6)))) (q (q (q (w 0xb5414c85a50bf2 0x26ac37c89f50dee 0x169416287010dfe 0x1bdc1bf82868c13) (w 0xe1c3e5460b88ae 0x7f403c462d86e2 0x29c35b80fb01a2 0x10a4130846d0882)) (q (w 0xc441a0833d0846 0xe3428584cf09a2 0x1992068c60b058a 0x108c21286b70156) (w 0x1b5437e843b08a2 0x150c2a289e083fb 0x7f423680e5054e 0x16bc29f853b0772))) (q (q (w 0x225416682d107e6 0x1bf4068850f08de 0xcbc1c686d50dea 0x23ec45787ef0956) (w 0x21fc3ec85530b7a 0x17e44f388c90c5a 0x7f638087050c16 0x9861fb840b13b5)) (q (w 0x22541a0c2cd06d1 0x143c37b846f0646 0x1f6413080d103fa 0x232431684ab10fe) (w 0x23ec457870513ce 0x34630585f90e02 0x14ec2d785091221 0x98406885150bd6))))))) (q (q (q (q (q (q (w 0x1c24255887f0fb2 0xb14380870b0e0a 0xa6430581910bf2 0x34637d86090b4a) (w 0xc94267846f0bb5 0x27d426789bb1346 0x3441d283250df2 0xa640c886ff0bf2)) (q (w 0x204a068c5a5058a 0xb2c1d1832905d6 0x98617683a683fb 0x7f416283251026) (w 0x11e426782990dfe 0x18da068c0d10322 0x136438541fd862e 0x34438184ab09e6))) (q (q (w 0x14ea284c7050e12 0x192427a8549053a 0x23ec3f788c9113a 0x286c4d745a593ce) (w 0x22429d86f10ca6 0x213403e85af0126 0x12ac26c85a51356 0x1c240e28515052e)) (q (w 0x144c286870b0e0a 0x1bfc165870108f6 0x14222edc0d10e06 0xdc438089e71192) (w 0xff451687c28a13 0x11b44648a3109ea 0x12ac28489e70fde 0x1c14384829709b2)))) (q (q (q (w 0x1be44d5850f0e16 0xefc1d083bd0782 0x1c0c380847b0bb6 0x142637f82cb01a2) (w 0x22dc12d891b0a91 0xa5c05d80b70de6 0x1454385870509b2 0x144c28680a7038a)) (q (w 0xb2c28483a31372 0x344381847b0dfe 0x176e00882248a13 0x273a2fcc275054d) (w 0xbdc3ff4609847e 0x18de11f82aa8c17 0x14bc133811102dd 0x60c0b745b18b62))) (q (q (w 0x16ca323c26d04d2 0x1f5c212464f8fde 0x23ec32c88af0a96 0x207c27b46558fde) (w 0x95612a84c48caf 0x88a32ec04d06d9 0x89c48885af0232 0xbdc178853f0932)) (q (w 0x6fc2b083a70b96 0x147c27984f50376 0x18bc32488050a42 0x1bf43f789e70b4a) (w 0x199e25586d50dea 0xdfc02682e906d9 0x199c22b89ab0dee 0x1c241a584d90bce))))) (q (q (q (q (w 0x1bfc37d870b0e0a 0x344381870108f6 0x179e284832f058a 0x268c3178a110fdd) (w 0xcec1bf862d086e 0x191c41f46678896 0x422334ca11052e 0x13d430281bb037e)) (q (w 0x16943178a310a42 0x1b5437a86fd0fde 0x19c61908a0c8cd7 0x281c23683f707bd) (w 0x268c16a87eb0cd6 0x199c33486710dee 0xe341d284ab0df2 0xd2c382870909b2))) (q (q (w 0xcbc2f3844b0e16 0x11ec37f8509058a 0x142606887030e02 0x26da2f3c0b50199) (w 0xf042894667877e 0x70427b43c18a1e 0x20d619683688faf 0x115c4d5866d0ded)) (q (w 0x276449c89e69097 0x1bea426c7030e0a 0x268c22b83a1139a 0xe844d5484f8dee) (w 0x239c4ec48518746 0x22f423783170a9a 0x112422786670df6 0x234638584d90876)))) (q (q (q (w 0x9bc45e80b504d1 0x198428885150a92 0x213449c8297107e 0x1c0c38584d913b2) (w 0x12a42d248e78e0a 0x14344fb82970a2a 0x1c24473846f0782 0x1c14381870b09b2)) (q (w 0x23444e686fb062e 0x1bfc16587050dee 0x246e06887030a12 0x9b435b828502dd) (w 0x108c053844104d2 0x189c41f85ff0852 0x11bc28589d9109a 0xa161c687030e0a))) (q (q (w 0x5bc27a88471379 0x12e43f7810b0c5e 0xa5c00980170952 0xa141e0881313ee) (w 0x1bfc1d186fb062e 0x1c1437b870b09b2 0x246c06887030a12 0x27b2313c6ff0596)) (q (w 0x22f4288854d052e 0x1c2c21d844f0792 0x15240a88a028793 0x18c4465889d0986) (w 0x1f0c27b491b8c5e 0x262e1b8838512a3 0xdac24e80d70449 0x246c4c5846d06d2)))))) (q (q (q (q (q (w 0x11bc28a88e70622 0xa5c3f285130a22 0x1c14381870b09b2 0x12761888a0c81af) (w 0x13643f7862f1316 0x158248dc7050e16 0x152425a89af8502 0x147430785150b4a)) (q (w 0x1bf423784750a1a 0x19642d984fb0daa 0x246c473451d8fde 0x262c23680e50a3a) (w 0x124c06b87ef0c5e 0x1c1426c83c90e12 0x239a1e4c7030e16 0xf1c286846f093a))) (q (q (w 0xdba1e4c3c908ca 0x134142831105d6 0x1bec38582970782 0xa9a24ec3c90746) (w 0x19ac50185490a66 0xa14261831502a2 0x1c1426c846f0a16 0x24e43f786590b66)) (q (w 0xa16072870313ce 0xc563e188bd0551 0xff434b80ff01f6 0xa1440982cd07be) (w 0x17bc4c5846d01ca 0x1fbc43f85b30c5e 0xef437d86f9093a 0xe341d183bf0742)))) (q (q (q (w 0xb2c28486270792 0x1c2c26c87090dfe 0xa1638280d10e06 0x1c0c37b88d1109d) (w 0x112433689aa8793 0x235c4ec449d878a 0x204c1b6846f1316 0x10cc026831105d6)) (q (w 0x136428486ff1356 0x1c1406887030e16 0x1474202866c8a3b 0xa1442883c9093a) (w 0xb2c28480d10e0a 0x5c07042858dfe 0xd6416688128793 0x1fac42685dd08de))) (q (q (w 0x159c436449d8dfe 0x12cc3ff451d84ee 0x207c2794627896a 0x213e46484f68cd7) (w 0x22f4288838d0ad5 0x34421d84510b62 0x204a2d8c285058a 0xd6426082cd08de)) (q (w 0x13dc31788ad1196 0x21461b883870f86 0xddc27b85670559 0x19dc3e188bd047e) (w 0x3dc07c80f30d2e 0x16c4428846d01ca 0x1c2414b86ff062e 0xa1438284d9107e))))) (q (q (q (q (w 0x16c606887030a12 0x22b61bf833d1419 0xe9c458c04d1161 0x1bdc1bf88ad01ae) (w 0xb1428480d10b62 0x153206bc415050a 0x11bc26045b18506 0xe3432c834b1196)) (q (w 0x114445e856b0a9a 0x22b616286ff0876 0x1f0c11f83771261 0x3ec07e86970cee) (w 0x1f0c15448d181ca 0x153433180f90b7a 0x234435b88bd0882 0x2144456846d01ca))) (q (q (w 0xc5c382870909b2 0x1c0c14285090dfe 0x2822428c0d701a2 0x22b621d8451117a) (w 0x1adc45e84411411 0x235e32782aa91a3 0x3f434b87c3047e 0x1c2446888e781f6)) (q (w 0x1364456846d01ca 0x214437b837f0e0a 0x344381828501ae 0x2146237882a81af) (w 0x32c067820500f1 0x14b409a822480f3 0x19ba102c7e5074e 0x1444297811102de)))) (q (q (q (w 0x34441f8297040a 0x105414282c50a12 0x19be30f8548840b 0xc4418b8a0d0ded) (w 0x204c1c68832915b 0x2764468c46f0696 0x1fac3108a07115a 0x1c1437f86f911f6)) (q (w 0xc5c43e86f6915b 0x2444ba491b8622 0x276431284289263 0x204c1fa846f071a) (w 0x24c405382ed0122 0x119448d87050dfe 0x22b406887030a12 0xa14162850908ca))) (q (q (w 0x34438180d707ee 0x1f6c29f40d7840a 0xe3428842058556 0x22b608c84a48c4b) (w 0x35c385491b8952 0x24c60ab87fe81af 0x28224c9c1c51325 0x26de381870509b2)) (q (w 0x19a24e4c6210981 0x136432b466981a2 0x1c143e1870b0caf 0x3443818371070e) (w 0xa1406b86fb0cd2 0x130c015831e93b7 0x11d41ba84c1063f 0x158430785d50b96))))))))) (q (q (q (q (q (q (q (q (w 0x110c29981bb09e6 0x1524154823d0472 0x1adc45e89cf0a9a 0x136436a86f50dfa) (w 0x26742a445d58e16 0x13dc50181bf0376 0x1304261835102a2 0x1bdc237850b059e)) (q (w 0xf7c16683691026 0x1bf437f8433071a 0x136438486d50dea 0x234442642cf8e0a) (w 0x1be437f82cf0622 0x18bc47d889d0c42 0x1c2c3f58a070fde 0x3ec2ea42cf8e06))) (q (q (w 0xff4236869701ca 0x16cc31782cf07ee 0x23ec3f78621113a 0x142424984fb0df2) (w 0x19a4225832f058a 0x1c2414280d70df6 0x344381870513b6 0x9dc05c86f2859f)) (q (w 0xd464e782a70d6e 0x8fc1a880e9144d 0x1756237884c86a3 0xe94219834b0622) (w 0x34437f870b059e 0x1bec334844b058a 0x10ca068c28501ae 0xdfc45840d78676)))) (q (q (q (w 0x1bec4d584570dee 0x10cc1d289a2859f 0x19a6225833b06fe 0xfd2458c6711345) (w 0xe9404888d185da 0x34416786691162 0x1992068c509050a 0x115c21284270736)) (q (w 0xb3e1668358850b 0x1a5c1cdc0870141 0x1f9429d8227047e 0x196432f87ef0fb2) (w 0x10ec23188bd0a96 0x113c1e583c50e16 0xb2c38587070a2e 0x1c1425580d10dfe))) (q (q (w 0x287c4d545098e02 0x11241df83c50a12 0x1092284c6ff0596 0x1424384466590f2) (w 0x19a629687ee8a13 0xf9243cc9ed0a95 0x37416688b180fa 0x1404053846f1026)) (q (w 0x267637f8395084a 0x267437c866907e1 0x1964449887511b6 0x10ec23188bd0a96) (w 0x34438387090a2e 0x113c1df83c50e16 0x1bfc16584490df6 0x212c37d46698a12))))) (q (q (q (q (w 0x11bc26b8a389097 0x18fc32c85010a8e 0x276e21285fb10ea 0xf14284884b0cd1) (w 0x1bfc1658449077e 0xc5c4e485d88a13 0x1c0c23884d903fa 0x7f637d86f71472)) (q (w 0x15ae26c83170ad5 0xa9a2ecc5ff0c31 0x19942a546698c9e 0x2672332c27d015e) (w 0x1964449887511b6 0x26762de82ac9097 0x20741ac49c98cc6 0x71428249f189e6))) (q (q (w 0x195647d865511fe 0x13a40c385f713e1 0x12ac16a8a3909ae 0x1bdc382870108fa) (w 0x183416686068bef 0x140423784731026 0x23ec3f588ff140e 0x212c2a546078926)) (q (w 0x1c2428b84410506 0x1f9405a8a3a9097 0x196451e49f1907e 0x1adc4f887ef0c0e) (w 0x1bf437f85f71096 0x12ec38284150dea 0x1c1c3858517072a 0x17de1b8870901a2)))) (q (q (q (w 0x1c0433088c90f95 0x1104141884b0a96 0x27e638485170e0a 0x27fe05a804d01bd) (w 0x1dc0664a09907e 0xaa411f826f0d2e 0x135c2674a0f8556 0x14042a3831108de)) (q (w 0x21d446d889d0846 0x1bca509c5b30b6a 0xaa45078277016a 0x89c1cd8910941f) (w 0x1dc4ff86f30c2a 0x1c2c50780ed0d2e 0x282423683850cee 0x27e435b8a090c9e))) (q (q (w 0xdc42fb83850f86 0x142437f82cb08da 0x344383870b0e0a 0x8fc4bc45f78e12) (w 0x3e450987c3055a 0x3cc35b88bd0882 0x1c2c28b85f701ca 0x3443838709072a)) (q (w 0x21cc2a545f78e0a 0x21ce28b84410506 0x3741c680a713b5 0x19643f7852d07e2) (w 0x105422082830a96 0x106c16783ee92f3 0x280c2a442cf871a 0x28e426b84e9030e)))))) (q (q (q (q (q (w 0x141428081c508de 0x14ea4edc70b082a 0x9fc14084df0c4e 0xfc42a585470b5e) (w 0x17744ed838d059e 0x1fac324865911fe 0x1adc4f887ef11f6 0x1bd437e86f712f2)) (q (w 0x1bfc16583af0daa 0x1c1c38585170e0a 0x1424236837101a2 0x14b41b383f2859f) (w 0xebe075887286cf 0x13544bcc18709d1 0x11f4501c4cf13ff 0x283e1f7866d06c6))) (q (q (w 0x89c2d7823f13e5 0x9bc2f386f293e7 0x27cc32782a50c2a 0xebc35b8a0f0786) (w 0xe1433b87c306ce 0x1bfc165846d059e 0x17dc37c87050a12 0x1c2406887070e16)) (q (w 0x110450982ac859f 0x22f43e1823f071a 0x3e434b83f10d6e 0x145c07b852d01e6) (w 0x1a5a2f3c0e50e16 0x198c07f85bd0c12 0xa0c439854b0f86 0x182607285170882)))) (q (q (q (w 0x179c30488e70d6d 0x1be438582cf01ca 0x34438387090bee 0x204c38042cf8e0a) (w 0x1c0442586b68bcf 0x34438381fd13e2 0xdc43858705082a 0x28244fc86b683fb)) (q (w 0x34438381fd070a 0x1c020fec3710e16 0x169425484ab13ee 0x1c1437c81fd0bef) (w 0x344383870b0a2e 0xfc1c541fd8e12 0xd9e296836701c2 0x1bdc24ec3170939))) (q (q (w 0x18bc255898b0e02 0x7f41b387ef0b4a 0x11fc284846d06e2 0x344383851709ce) (w 0x1c1438584d90e12 0x153a0fec2cf0e06 0x1f0c156844110e2 0x3e411f86b7117a)) (q (w 0x1c2c07b869701e6 0x145c26c81fd01ca 0x1c2416787030e16 0x7f638280d10e0e) (w 0x1bc2167c23f1385 0x1f404081c5147e 0x224c46d83e10a0a 0x8fc28b853d0c92))))) (q (q (q (q (w 0x1a5c1fb87090e16 0x101437c8395081e 0x1c1c37f82cb03fa 0x159429e436781a2) (w 0x139e28b84410506 0x7f60fe846906cd 0xd9e28088510a71 0x14b63f28a111475)) (q (w 0x1be42db83fd0fe9 0x10d445e839f055a 0x284411f80f30a2e 0x1a5c07287c30e16) (w 0x1c1c29680f901ee 0x142437f82cb01a2 0x23344ec452d8e0a 0x153e28b84710fce))) (q (q (w 0x7f437d852d0e11 0x159632783508a5b 0x24423fac39f143d 0x7144e18227101a) (w 0x11bc280850307a6 0xb3416a87011026 0xc442b283590d2e 0x145c37f8433086a)) (q (w 0x1fac2ee887f0c7e 0x22c04f484b8e12 0x1bcc0e8801f0de2 0x133c381401f8172) (w 0x22f42a484d709b2 0x7e3858431003e 0x1bfc16682d50bcd 0x10dc00f86968bcf)))) (q (q (q (w 0xd641ef831107fa 0x1414280846f0bce 0x1774425838d0786 0x1fac32c85ef0c7e) (w 0x1bdc1c587ef10fe 0x145c38286ff0596 0x7e1b887090e16 0x213440984710e01)) (q (w 0x179e1b1870308fe 0x1bfc21988110622 0x5c1b7484b8e0e 0x10c4026896910a3) (w 0xc4419385e690e3 0x10da2f3c7070dfe 0x7c42585e710e2 0x344383852d0e16))) (q (q (w 0x7f437d850908da 0x273c51788b8803f 0x1fbc2d980f30d6e 0x179e07287050e12) (w 0x196a425c4311419 0x7a32dc70309b2 0x1c2c3fa86f90bce 0x7f437d86ff0596)) (q (w 0x1594385401f8a5a 0xef42078697086a 0x7f437d852d003e 0x1c2428486ff0596) (w 0x7f607b8864803f 0x134296c09101c1 0x3cc30486b68bcf 0x1bdc382870b0bce))))))) (q (q (q (q (q (q (w 0x154437d89ab08ae 0x262c50a86968bcf 0x19842de88c906a2 0x22f426c85490cc6) (w 0x10d416980b70e06 0xb4e4d1870b0aa2 0x134236887101bd 0xdb442584c88c13)) (q (w 0xb4c026860908d6 0x1c2c38289a30a2e 0xb4e38385e70fea 0x3822f3c08f01c1) (w 0x119423486099202 0xb4c20289a3009a 0x1bfc16580d1003e 0x199200fc7090a12))) (q (q (w 0x137c3ff42d38882 0x3b446b450989c2 0x9dc4464665847e 0xa0c4e947f5847e) (w 0x21c61ca86f890cb 0x1f52439c3271405 0x159c27c48cd84ee 0xaa24c5c2ab11cf)) (q (w 0x18dc34b48e791ce 0x3f407280fb0f86 0x274e44e89fa8c6f 0x1a5a4f8c01307e9) (w 0x27e620589f3859e 0x21fc31f87d906cd 0xc5c4e343679432 0x280e37f8116938f)))) (q (q (q (w 0x22a2504c38d0845 0x4ec29d4a0f82a2 0x151a509c4b509f2 0xeac1f74a1589b2) (w 0x28be04483f2944f 0xd62518c4791471 0x11e426742d985b2 0x28d604683f29467)) (q (w 0x28de19a833306b1 0x10d251dc2cd093d 0x5f42a44a3d816e 0x7ac08484e109ee) (w 0x171430684730a06 0x270c50985390966 0x21fc3ec863f0a2e 0x279c46488fb113a))) (q (q (w 0x1404037839c947f 0x290e46d8a418a06 0x1522468c09511a1 0xb341f94a4584ee) (w 0xce419984c0948f 0x18762b0861c9493 0x1bfc51182c10531 0x285628b8a148533)) (q (w 0x13a2525c0bb01b9 0x13540c88187057e 0x12820c8c4791466 0xfca180c4a70602) (w 0xb8c1654a4d85da 0x29462d982aa949f 0x294e16283a912c1 0x12a425281351221))))) (q (q (q (q (w 0x145c50c88010a72 0x2446384887f0fb2 0x158426f827b0a91 0x734306860f0c0a) (w 0xf4c280850508e6 0x17241ac8a1305aa 0x1bf41fb83fd0d2e 0x9ee28b86d50dea)) (q (w 0x9ec50c82e51221 0x1f6444e85dd1192 0x23ec3f589e70c7e 0x10cc188870510fe) (w 0x12ec38485170df2 0x9f443c427b803e 0x145c21d844d0d6e 0x10444f942e58e12))) (q (q (w 0xea413d491187ee 0x294c00f82c105ca 0x11b213dc70b0e0e 0x181c1fb87010c5a) (w 0x3cc4f388c906ce 0x1bfc00f832f0e0a 0x1c2428b86f50dfa 0x1be437d83950976)) (q (w 0x18fc44e89da85cb 0xb9415f887f11f6 0xe543858517069e 0x1adc38486f90df6) (w 0x1c2c28b82d305cb 0x1c2437c86fb072a 0x1094129854a85a7 0x18fc457889d0a0a)))) (q (q (q (w 0x10ec129c87f11f6 0x9ec37d839505a6 0x1c2c38385170df2 0x1364522427b8e12) (w 0x1c2438385170e0a 0x9ec38188fb113a 0x28ea13dc6f30e16 0x14e41ef84790952)) (q (w 0x111c1fc83b31432 0x1bf42a4854b09be 0x1c1406882ef0dea 0x12a424f870085a7) (w 0xb344dd836785aa 0x111c1b98a3709e6 0xb0437a86fd0a82 0x181e20a80d105de))) (q (q (w 0x27ce0df823d0c29 0xa9451dc4ed0a75 0x110c2e585610472 0x152c16984e109be) (w 0x1b5437a86fd0a92 0xb4e38280d105de 0x6ec30a853309e9 0x181c22285cb0ac2)) (q (w 0x148428f85090a9a 0x232413b89f305a6 0x17bc3ec889d0bba 0x23ec3f589e70b7a) (w 0x1bf4382855310fe 0x1be438486d50dea 0xb4e20a80d105de 0x13cc23782cd06cd)))))) (q (q (q (q (q (w 0xd9e1b98a49146e 0x6ec12e80c310d9 0x111c2e5856102ae 0x26dc2a483bb06ce) (w 0x1364429827713e6 0x22742ee88c90e0a 0x279c2de85690c42 0x1c0c2a988fb0fd6)) (q (w 0x1b5437a86fd05a6 0x34417786f90e12 0x17cc38042d3882a 0x1bcc169870a86cf) (w 0xe341a542d384f6 0xa641888a088be7 0xc4c30242998322 0xd2c1c683df0846))) (q (q (w 0xb5423784770c1a 0x12ec14c870106ce 0x1c2437a86fd0dfe 0x34416084fb0df2) (w 0x17bc16986fb04f6 0xc4e47d88af10fe 0xc5c26c8255084d 0x1c2c1898703136e)) (q (w 0x22bc16986fb0de6 0x95638288fb0c42 0x11dc1b383290321 0x1be4384834f0976) (w 0x171430682bf09f6 0x10fc37a86fd087a 0xb4c37d870b04aa 0xc4e13d80d105de)))) (q (q (q (w 0x214c26281570211 0xc4c381831709b2 0x1bcc38486d513e6 0x227431085530b7a) (w 0x10f42e2870511f6 0x95421f86f50dfa 0xbbc16986fb0e16 0x17ca12ac27b01a2)) (q (w 0x274c47d427b88de 0x27ea169c43b089a 0x17da189c43b089a 0x145c381847f09b2) (w 0x110417245f38e0e 0x1bec1ca86550876 0x1be400f85f314a6 0x1c1c28b870504aa))) (q (q (w 0xd62172c7090e16 0x10cc51f831107a6 0x11bc280838d0722 0x13dc24f84d909be) (w 0xbf43e587c30e02 0x1bf41b88389060e 0x18fc37c86d50dea 0x23243f585dd10fe)) (q (w 0xe46384851713ce 0x3fc35b87c31171 0xb3a07fc0e501f6 0xe4423642cf87fa) (w 0xb3c34b80ff1222 0x227418987090df2 0x1c1c28b870511f6 0xc4e17287090e16))))) (q (q (q (q (w 0x11b426c838912a1 0x276c21d87030b92 0xc4c37d83950caa 0x2444167869701fe) (w 0x1c1c28b82e5057e 0x1be43858709069e 0x227443f863f04aa 0x1c144f388c911f6)) (q (w 0x1adc45e87f881ff 0x1adc0758314859f 0xb3c51642e58cee 0x15e423a42e585ca) (w 0xa0418b8559109a 0x142414c854d0e06 0x12d4290851f0e02 0x8fc29f88010956))) (q (q (w 0x1bf41fb84110d2e 0x1c2c38486d50dea 0x2274457887f0fb2 0xbbc27d870511f6) (w 0x1364381431381a2 0x1f842ea849e862b 0x10dc25583110e02 0x1a5c11f83510a7e)) (q (w 0xfdc20882ff0616 0xc521a8c0d10e0a 0x1f0c38084f70fc2 0xe2418382fd0f96) (w 0x42218ac0d106e2 0x14842e282a50376 0x10fc21e8545096a 0x8fc189853f1002)))) (q (q (q (w 0x10441a886970df6 0x1bd437e846d07ee 0x16f438587090daa 0x1c1443f87d90aa6) (w 0xa92189c0d105de 0x142411e8351837e 0x15342a585210a3e 0x271c13d89d88723)) (q (w 0x9ee47d8621062e 0x135451c816909d1 0xa641b3832908de 0x113437d827b0e06) (w 0x1bfc21d8391117a 0xd3c36a86f50dfa 0x16f437c870b0e12 0x23ec44e88af0aa6))) (q (q (w 0xb0415f82550e0a 0x95607f80d105de 0xc4c172c63705c9 0x1c2407f831504aa) (w 0x23242a985bd0e16 0x195207fc70513ce 0x288a12ac517072a 0x64637f81910856)) (q (w 0xc4e185830708d9 0xd9e1b984df09e5 0x102c267834508d9 0x1594280869708de) (w 0xc944b08437071a 0xf4e43f863f0a2e 0xe3424f846f0a01 0xbf43e583ef0e02)))))))) (q (q (q (q (q (q (q (w 0xc4c23683710712 0xb941e9801f12e2 0x279c2de863f1192 0x1bfc382855310fe) (w 0x1c2c383851701fe 0xfdc4fc43d38e12 0x10dc18882d887df 0x1bcc08480b90b7e)) (q (w 0x12ac25a84b306e2 0x9dc45e828104fe 0xb942a485a508da 0x17741f7870509b2) (w 0x23ec3f585bd113a 0x1bf41e987030aa6 0x145c07f83cf0daa 0xb4c384870b0e0e))) (q (q (w 0x1c2438587070a2e 0x108420d828485a7 0xd6425985010726 0x133c16684f908de) (w 0xd1419d8a270f86 0x1b5437e82c5070e 0xa161b886fb0e0e 0xb6616082fd144d)) (q (w 0xa14380849d0e05 0xdc416c801f0c5a 0x177446482e508da 0xfbc2de863f115e) (w 0x21fc47d87eb13ce 0x145c07f87050aa6 0x1bec384870b0e0e 0xb84513428585a6)))) (q (q (q (w 0x11f451c43d38582 0x135c228801f07a6 0x152c2a38703117a 0x23ec1f7889d142a) (w 0xb4c142843b0e0a 0x1c241a787070a2e 0xc52142c0ff0e16 0x193c17242d3903e)) (q (w 0x1c14169831588da 0x344204870b0e12 0x28a2169c0ff050a 0x1f041a582cd05c2) (w 0xb0438486ff074a 0xfca1e9c0d10812 0x150c4f042e385c6 0xb8c2d7853f0a76))) (q (q (w 0xa6438084ab06ce 0x227446487030722 0x9ec2de87d9115e 0x21fc47d89e70fde) (w 0x1bd437e86ff0aa6 0xb0421d82ef0daa 0x1c2438283d30df6 0xa1416980d10812)) (q (w 0x140207fc70b01fe 0x78410e427b88e6 0x3741c688b0850b 0x54412c4299886a) (w 0x13541a4897885a7 0x161c0b042e3899e 0x24452643d38ae6 0x88c0fc81e68837))))) (q (q (q (q (w 0x23c09a8421844a 0x1354272816c8857 0x254526449d899e 0xf141a187c689cb) (w 0x159613b82a68a8b 0x57a2d7c27710d9 0x14020afc5590b06 0x9722dfc87f0c7e)) (q (w 0xb1400f45c982c2 0x147427c45d58582 0x17ce46589d88a3b 0x17de0f0816904cd) (w 0xb2a303ca0b08e9 0x784134462d8686 0x1f1e40284948cab 0x14323fcca0b08ed))) (q (q (w 0x15e42ac484d874e 0xc441a048b188ee 0x21d41ef84230683 0xb9c24f49119126) (w 0x61e0c3816c92a3 0x205e174881707e5 0x25e616082db144d 0xc9c408884b086d)) (q (w 0x17362ba85cc9097 0x271e0dd81bf0ac1 0x274e258811f092d 0x149a488c3951221) (w 0x231a321c5c50c86 0xc7c4ec48c7859a 0x276e1918368863f 0x14424f0c32d10f9)))) (q (q (q (w 0xcf44bd49f98a2a 0x1fc63f8853e92f7 0x145c12a82530de5 0x71428742538e12) (w 0x27ee0e8893684ab 0x1292504c15d098d 0xef41d54a0b85d6 0x127c1858812944f)) (q (w 0x28b616f836c9453 0x10a21f0c39507c1 0xdb418882e710e2 0xe54463487186d6) (w 0x10741ef86f8918f 0xdb443882cd05ce 0x28ba20ec5ff140e 0xe541ef4407880e))) (q (q (w 0x196450a870290e3 0x1be400f89110646 0x21141b582e705fe 0x1c1437f85d5110e) (w 0x1faa488c70907ee 0x1c1c28b8a19083a 0x221c42282ff01a2 0x1bfc07f86f70baa)) (q (w 0x223220ec3f70e12 0xbfc00f4a2f8a2e 0x28621c0c8450702 0x34438385171222) (w 0x1bdc422841d05fe 0x11c1fb870901fe 0x1bfc2ea888708da 0x107607f86f701fa)))))) (q (q (q (q (q (w 0x107437d80430701 0x1bdc2ea888708da 0x3f438586ff01fe 0x150c2f08a188703) (w 0x13d41c8842309be 0x18bc32c85ff09f2 0x1fbc3f581ad0b66 0xc4438080610956)) (q (w 0x21141b582dd0606 0x221c36a86f50dfa 0x1bfc07f86f70baa 0xbbc384870500a6) (w 0x113400f86fb008e 0x3f41c0843b08a2 0xc0e38580ff0dee 0x1c221c0c7ef124d))) (q (q (w 0xc8c23f43ef87de 0x231c15f881306d2 0x8fc401441d89f6 0x10741cb869701da) (w 0xfdc50c83ef0df2 0x3fc37b85d5110e 0x107638485170dfe 0x25e437c839504a5)) (q (w 0x11b421d8451003e 0x175444384fb083a 0x19dc37f80ff0dee 0x1a5a129c6fb1296) (w 0x107638484110cca 0x1972211c2db0cb9 0x1bdc37f85d5110e 0x1c1c06882df01fe)))) (q (q (q (w 0xc0c07f86f704a6 0x193c31b42538e16 0x1c2438282530bc3 0xecc41986f884a7) (w 0x111c1f7849f07ee 0x2854380846d066a 0x12ac259863709ee 0x18bc32c8a070952)) (q (w 0x1fbc3f585a50b66 0x1bf427d851708fe 0x1bdc2ea88870dea 0x1c2405f86ff01fe) (w 0xfbe382870309b2 0x34420e85e108d9 0x113442583ef0e0e 0x252c3848253082a))) (q (q (w 0x221c18186770e0a 0x1bfc07f86f70baa 0x110443c42538e16 0x94c45e86b70df6) (w 0xc0e38587090a2e 0x11f21f7c65b0e09 0xda4171801f05ba 0xfbc42583270896)) (q (w 0x1c2445e85170606 0x1bdc2ea888709f6 0x94c38586ff01fe 0x1a5c32782ce803f) (w 0x34412984110e12 0x2252167c01f0e0e 0x644439846f1376 0x221c22983148323))))) (q (q (q (q (w 0x1bfc07f86f70baa 0x7c38380d1057e 0xb3c12987090e0a 0xb6e16d87c08607) (w 0x175444381911095 0x1be438482bf0dfe 0x344167830305b6 0x3fc37b801f0e0e)) (q (w 0x16f4172846c803f 0x7c4db85530876 0x1bdc2ea8887059e 0x1c1438586ff01fe) (w 0x7e12988bd0e12 0x38207fc1c50439 0x11c0704191810e 0x148428f850884a7))) (q (q (w 0xb6e23c8812859f 0x5ac0d4813308f5 0x6dc0d486f085cb 0x129438d4303835a) (w 0x1364269871c862b 0xd7418883ef89ae 0x1076464886f09ee 0x220c20e81510339)) (q (w 0x102c1f9441d93ce 0x1c4c22c841c888f 0x1f0c33c8377088e 0x4c38886f10fca) (w 0xe4026804b007e 0x114e38f808501c2 0x25343f283770839 0x19e437887250e3e)))) (q (q (q (w 0x12c01f871108b2 0x1c8a20ec039009a 0x12a418a45e1847e 0x16e446484f90f96) (w 0x8fc1bb80ed0556 0x4c34c87110cf2 0x114c026803f0022 0x1c8c392819501aa)) (q (w 0xc5638f81b7051e 0x3c009897507e5 0x1074389831508a7 0x10760b5826c862b) (w 0x1bc22efc99d0bbd 0x185218ac3150096 0x1c4411f84590c9e 0xc5442287250e46))) (q (q (w 0x1a6404880170e26 0x1c9231bc679010a 0x1ae444480e91172 0x18dc38680b50176) (w 0x18de04286990122 0xc4418b836f0e21 0x196e22087248c9f 0x24e426284d90e49)) (q (w 0x193c32d84270bfa 0x1ae438a871f0e3a 0x2d405d815102d6 0x15443f288390356) (w 0xc5400a80170c6e 0x541814637814e 0xc0e31b83150e3e 0xba41f983bd1035))))))) (q (w 0xc0c423463792e6 0x1422181c3150cf2 0x18da327c4b3096a 0xfbc27b465d8122) (w 0x1c4450f83770862 0x244070863708d2 0x70439283150e32 0x31bc3030e3e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950939722170378),(15,95663820357678),(60,66498742218954119836795020),(104,133604085973038),(107,990912328639324365),(127,101167352037427),(132,14905419600110310195234),(145,1324087980348211239),(146,1324114368627277863),(159,127243279689435022388150280),(175,2028384577127457100133599765872650),(176,10994736874783114616842),(177,10994736881380184383498),(195,130304611565739),(200,100616052613262),(217,13577348635934796931113),(234,11289668611578937106450),(235,282280554095039643588122443794),(236,2312442300355490579888528234397714),(251,126034796609696959604080660),(254,14429659278),(258,36573843362460719949152288),(292,12416630936),(293,11806195461140489961489),(297,113810192122001),(298,134156727894067),(303,3468267141473241481242),(304,1040451374918820039),(317,111838699131638170830815314),(322,1094477526137757862),(323,129206576603341),(331,133602676686911),(332,846817485871673477529476980806),(333,1058466323251216591),(350,14794739153262386675778),(359,20771641895413477735266988153133924386),(361,11585325427914766245938),(363,1468220762757857351),(364,8929206035155875668169),(365,8966176092744169619654),(369,129207784677578),(370,8375664079363223412878),(384,127008761258150),(385,100065960443920),(388,7711671379547378729110),(393,128107870232736),(394,12214984758),(399,60154260313955814260865013033078472780),(416,114363101438023),(421,1094500068944937170),(424,11806425148020893351977),(435,13577366650333038239821),(448,36574175471425635465281592),(455,247615514129579597174357114890),(456,4237577169922119083631047376055497164075794466),(459,125358889861273),(461,7969822202790015082644),(462,12470404365078758055954),(471,309521584070549409864685428753),(480,133605831123122),(484,13355974798),(486,101167352135847),(489,2150183021712667094620374800023562),(494,309521584070567438007627341874),(496,103367400751576146292432918),(503,61057469271062267313365046),(515,1026938926232289433),(518,981863339888590894),(525,15503917271),(526,1058448728716075162),(528,1089973376687325334),(529,118211460325577),(533,133056410632375),(547,118210788794518),(553,14429667471),(557,1765463286772056142),(569,194620672491619),(570,194621209362531),(571,194621209395299),(573,15705358563),(574,16242229475),(575,16242262243),(590,8670987640872774353070),(603,13282196222757367775272),(604,15638003880),(612,13355925646),(625,2515288693821595256373964144181282),(626,127008090284215),(627,37783396492986990253768733),(628,15906472108),(644,20771479616325677961960456857401491490),(652,13872496542212319518776),(654,37783101295536165739692064),(659,13724918087124272185396),(660,13724936101522781667380),(661,13724936103172250435636),(662,14429716622),(663,16443408564),(674,125359158403281),(679,309521584070648513799190675530),(681,28991799358),(682,1751936541212688394),(683,1860046026913366058),(684,14315123789751604543522),(685,963869287847886934),(686,1823994135250616330),(687,1842008533760098314),(688,15089887040847405711394),(689,3039591),(690,11806479191216354689056),(691,3023169),(692,3547451),(693,2535581007247571375893920432644156),(694,3514653),(695,3547421),(696,14499591230488700059682),(697,14647165183078376472610),(698,14499591248083033849922),(699,14315123807345938333762),(700,3187043),(701,133606032556210),(702,3186983),(704,3468402267056396288026),(705,3186987),(706,3219795),(708,3350827),(709,2629935),(712,20334755902),(713,2744623),(714,3547439),(715,3186995),(716,98967590600828),(717,14647165200672710262850),(718,3383607),(719,128649974456375),(720,3449143),(722,309521584107542002496432750654),(723,1022591369079290824800615227418),(724,3468267142023601340442),(727,1441220604195110944),(728,1711436585126035485),(734,3547457),(735,4280162592940142247998),(736,11208491158),(737,3318097),(738,14942313105852063088706),(739,94905289007684416478355482),(740,52178243255081865101840434942590533642),(741,15052993570294320398402),(742,12064621030353373036610),(743,14563852430),(744,2028463814962558657141726528421898),(746,14295613486),(747,95668316520464),(748,2941275),(749,100617260548239),(750,3514703),(751,1508738864276439072),(752,100059383775257),(753,118209782366358),(754,3187027),(755,12282232974),(757,16443408569),(758,12654889823513367691290),(759,3449175),(760,13208413754460270772294),(761,15237573616967099367498),(763,8966176069101918019757),(764,11806195462790361382941),(767,3514715),(769,1044962122311065775),(770,122408203798455938494070850),(771,282281160255261593010564563010),(772,114363102134414),(773,16617155289764583561958767352223170594),(776,12282306713),(778,1441220604195176496),(779,1396182408629731366),(782,13318999609771288756258),(783,3121521),(784,3416427),(786,134156727500883),(787,20106865608529699711243525526577840162),(789,1058448728514674830),(790,1026942225304133832),(794,1044962122311065769),(795,111229256046824155709136950),(797,18740564029514220810010638),(798,828762946816860199),(799,3449203),(801,2434178864865468816033824912195636),(803,1053945129088696474),(806,1058471270986408141),(807,20771641885508748347590385332159676450),(810,1094478076094898330),(811,37783101309054662612598832),(813,819706265579470877),(814,125358755668110),(819,133605831188693),(820,423372453860278304),(821,4169450606599028211774),(822,1040450275608510671),(823,1661896989761962044),(824,120410483581133),(992,1094495120471548102),(993,95667176218673),(994,196819561537571),(995,1914087023150121030),(996,1612398074985767010),(998,3383655),(999,2941249),(1000,2941231),(1001,118761685926041),(1002,423372453860212768),(1003,1657386792527724561),(1004,3449209),(1005,3088705),(1006,3088753),(1007,11806425166162566578193),(1008,1094503917638443206),(1009,3383599),(1010,12215238719),(1011,13872496542763753201752),(1012,14497276102),(1013,28723363902),(1014,27716730939),(1015,27716730942),(1016,4464580491881910616120),(1017,299612924825278217823925354518),(1018,309521584107429387213960642585),(1019,10336018582),(1020,282282369181081207639739269186),(1021,36574286196931022469922886),(1022,3383611),(1023,2028448957264014187371642338213922),(1024,4464634535077439062072),(1026,3481959),(1027,1914086473058533414),(1028,36574286196931022201487422),(1029,1855549574715605048),(1030,101167352135833),(1031,7896035226496384286744),(1032,1058466873409683663),(1033,1040456873416392902),(1034,1094495670428688586),(1035,118761685909711),(1036,1026940026280878283),(1037,8412692695292820635790),(1038,3023183),(1039,24763940926),(1040,36574175471425634928410672),(1041,1360113478899384334),(1042,91277699689437103546294314),(1043,1094477526137757846),(1044,13613976375965979590670),(1045,15503999081),(1046,11806425148020624842784),(1047,3468267139824309649430),(1048,85769423659067),(1050,8634058125577939419334),(1051,113811266068646),(1052,12483739711),(1053,1049439330438029478),(1054,91277847263391892245962766),(1055,12483674175),(1056,111225640025567413313937456),(1057,127558852591791),(1058,113812742217870),(1059,10067517582),(1060,118209782169742),(1062,9003105606939157643476),(1063,1914091971287842864),(1064,113813010702478),(1065,14020088512500382261301),(1066,118211527385238),(1067,299615645461936815731579945007),(1068,127008761307302),(1069,36574175493949131160223792),(1070,309521583996834513706558095408),(1071,2629947),(1072,68916704768359992030445718),(1073,1040449725517127830),(1074,309521584107429387212148678681),(1075,720660613042978870),(1076,113811198836890),(1077,3121523),(1078,1441184870067208224),(1079,3481935),(1080,103367400751576146292432966),(1081,1058470171944542412),(1082,3383643),(1083,3416379),(1085,1026942225773895887),(1086,1040449725382910154),(1087,28186492990),(1088,119861129502799),(1089,3481903),(1090,255044362147287244147764895758),(1091,125358554357967),(1092,981902378725531702),(1093,125908712865887),(1094,36574286084318489246892064),(1095,2629943),(1096,11843088949288445984790),(1097,3383639),(1099,3468267135425726169102),(1100,117659958689849),(1101,1040432131183337622),(1102,3416445),(1103,113811266068650),(1104,16309330098),(1105,120409073827982),(1106,1062978718233223343),(1107,113811198787734),(1108,1094504467595583658),(1109,18740564029514220541575182),(1110,127558852591655),(1111,3416411),(1112,282282369181081190045405478946),(1113,1896072624640409638),(1114,1040432130981970062),(1115,10469482555),(1116,4612109390880442679325),(1117,1035930179346415677),(1118,95667981099054),(1119,128653330300989),(1120,13208413754460270542886),(1121,116560246309013),(1122,16309330130),(1124,3481969),(1125,3383659),(1126,4612109390881181007904),(1127,127007553347726),(1128,127008023134391),(1129,279807093712827554014836375566),(1130,128657491894475),(1131,423372453591777312),(1132,1634873192974450744),(1133,3383667),(1134,3039553),(1135,1053962723422486682),(1136,1715905546915610656),(1137,37783211921947516931080224),(1138,8486484158686758821927),(1139,34155991687202664849211424),(1140,8412701704141611303112),(1141,103366643761203),(1142,1855549573910167608),(1143,102816753819802),(1144,3121529),(1145,37783396497499936804012088),(1146,120409073909902),(1147,18740564079055466381180954),(1148,28714165183877209697525786),(1149,27918057534),(1150,247607957051759260403119570954),(1151,3416435),(1152,114363102060686),(1153,13651153631026661179442),(1154,128655344148651),(1155,2580783),(1156,10201014327),(1157,11843088951487737708570),(1158,37782437010074333683646490),(1159,837765196256469035),(1161,120960977617083),(1162,130870463152294965243363354),(1163,14020088512500852293692),(1164,13208332681418425950255),(1165,127006881423399),(1166,13892845718),(1167,257522660594037598166517596182),(1168,1058466322848465038),(1169,309521584070567438007828676663),(1170,11806461176817576706080),(1172,13872496541113814548536),(1173,96218408665131),(1174,109413219557518),(1175,1661862351118663712),(1176,145657470096019569166547312004427082432546),(1177,284754923200821343185275166746),(1178,13651108582383788974135),(1179,18740564065547416412356630),(1180,3481963),(1181,267427390867306544109615136794),(1182,103915594293390),(1183,94904919870141509616984090),(1184,267427389981714209783853473818),(1185,15975159623998677336106),(1186,2028463815567242959403672777801746),(1187,927808051544481870),(1188,1693481561116835896),(1189,11678122033),(1190,9664077871),(1191,14020088508102268911676),(1192,1044962122311327951),(1193,113812742348942),(1194,8412683686994054316182),(1195,13577366650333239574576),(1196,3449191),(1197,1040449725315760270),(1198,120410282213530),(1199,1026942225773920456),(1200,129207314825421),(1201,118211594215574),(1202,14430126247),(1203,114363102478511),(1204,14026981518),(1205,118761685573782),(1206,120410617782426),(1207,99517681959056),(1208,125358889951436),(1209,118211594543254),(1211,101716906582168),(1213,1026942225236975816),(1214,125359158419656),(1215,113643639274792352479641625),(1216,14832320654),(1217,7969961829225159319755),(1218,113813011087535),(1219,125908712800351),(1220,2028404386284037923462673126932490),(1221,34155991687202664580775968),(1222,119860592836703),(1223,981897980679020598),(1224,981897978665754648),(1225,134156726853683),(1226,1094477526070509718),(1227,119861130412127),(1228,125908444364895),(1229,1094477526070542490),(1231,1053959974374162527),(1232,963883579619401744),(1233,963883581632667694),(1234,117661569515615),(1235,981902378993967162),(1236,1035947775424774239),(1237,981902378188660782),(1238,981902376712265752),(1239,123617277192007761833295906),(1240,119861129642079),(1241,10335953038),(1242,1094495120471548054),(1244,1094498968963555482),(1246,93468153200689),(1247,1094498968359362743),(1248,133056142303399),(1249,37783396492988639521259576),(1250,10738647067),(1251,15089945614031377539106),(1252,1715904447135481888),(1253,1099011915513651410),(1254,8634067138824709456076),(1255,11806479191216153165853),(1256,120409141239986),(1257,13208413748962376736809),(1258,7505387856700126030729720984199195),(1259,8670992152169519997106),(1260,13356005721448725102666),(1261,1058460275534569670),(1262,84122707042446),(1263,1657391190910009385),(1264,70730683825120790760251596),(1265,1099011914909311159),(1266,113812004118673),(1267,28454928446),(1268,1396146674501828630),(1269,3468267142023601274906),(1270,25569247294),(1271,4612208495364099768382),(1272,118211594076303),(1273,11806479223655571611689),(1274,1058471270986408136),(1275,15571149026),(1276,133604757094517),(1277,284744949599716521992184397846),(1278,118211594469465),(1279,1067482319471345866),(1280,1445724207111176252),(1281,810743601982406702),(1282,10335993889),(1283,3514711),(1284,13355924648406880313355),(1285,127558852665510),(1286,13960339658),(1287,1094504467595583531),(1288,120408201453631),(1289,113652604392412726822567977),(1290,114852565094406983399596124),(1291,299616552525281457371286798416),(1293,3547447),(1294,10067492897),(1295,14497276114),(1296,125358755692748),(1297,8966176092744169717970),(1298,12349530290),(1299,133055538471123),(1300,1040456873416532166),(1301,10738647185),(1302,114363102470286),(1303,309521584070535899066608844832),(1304,73450951463264433928257740),(1305,1094504467595583690),(1306,972895730301067417),(1308,8707921672962785788108),(1309,113643491678320666631143473),(1310,120960977617053),(1312,916177787583101432530488442964),(1313,1022640630961644136171813126228),(1315,118761685434439),(1316,1630361895557636173),(1317,120409073909910),(1318,127008090284182),(1319,1026938926769209543),(1320,1855517135095595040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac332c9290e35 0x1a641b6823f07fa 0xc5407080f708d6 0x1164388871f0e46) (w 0xc9c2e3871c8dab 0x5c0d5836f0de2 0x116438886d5002a 0x1f6418a86370e26)) (q (w 0x5442dc88c90b6e 0x16bc2d987fd04ba 0x20e4181871f0382 0x2ec3868275014e) (w 0x154c39280b70d72 0x1c3441c85af0b7a 0x1c7c0e087250176 0x99428845c78606))) (q (q (w 0xc441c6851507de 0x109c212854b0a9a 0x16d43908875113a 0x29c15483af0b66) (w 0xebe141865b0382 0xb4017806311f9 0x31c21281f1047a 0x15bc43a82ad0192)) (q (w 0x18e33186590b7a 0x11bc21385d9092d 0x134418881190e36 0x5ac1f781ab1152) (w 0x1364390864f0e3a 0x147c28b852109ae 0x1f94031854b0a9a 0x196c14180bd075e)))) (q (q (q (w 0x1c5c36b870f017e 0x1c9439180a7062a 0x1c54181871f0382 0x20e446640638b8e) (w 0x18c35c80b50e1a 0xc0c38f81c10e4a 0x263c32e888880c7 0xc5438c85c700c6)) (q (w 0x3b4042869880c7 0xc0c03180e501c2 0x14843274063862a 0x14f429f84f70a3e) (w 0x16dc2dc87d91192 0x70438882ad06ee 0x1ae414183fd047e 0x1c8c38f867906da))) (q (q (w 0x3e423580f30e4a 0x21400b87130d32 0x1c5c36b870f0122 0x18c06f80e501c6) (w 0x159c4ab4063862a 0x8e413f82a683e3 0x6bc0d885588607 0x9dc48585ae862b)) (q (w 0x129c26681aa875f 0x113c16543ef8266 0x7ec13645c788a2 0x145c280463784d6) (w 0xf1c1de850c8cb7 0x1b5602081a88cbb 0x17b236bc16b04d5 0x75a2f6c871072a))))) (q (q (q (q (w 0x24140d546fd80de 0x3cc06f47178352 0xdb2401c0b50f97 0xef41d3483380a2) (w 0x21c644988ec9097 0x1354268833f0651 0x1f3e3e7849690f3 0x172444c719022d)) (q (w 0x1240d44893801a 0x8162558204912b 0x11e44ff48c7836e 0x4c1f948ed9466) (w 0x63c01a490581c2 0x10d201ac0cb019a 0x67a065c2cb078a 0x74428140cd8232))) (q (q (w 0xf162b18500831f 0xfca2b1c4d709ed 0x56c414490b802a 0x8bc49b482992ae) (w 0x7ec14449118aa2 0x249e13a891083f7 0xfca49bc8910555 0xefc3164975944e)) (q (w 0x18b617e8439086e 0x78a4bcc10b02e1 0x2676289850d03fe 0x23564c288d506d9) (w 0xa9a430c86106d9 0x9d411788919122 0x7fc28949b78aa2 0x144a0ffc3a50a1a)))) (q (q (q (w 0x26ee1d281ff03c6 0x16ba065c96d0195 0x88a4ffc1c103e2 0x24244484a198262) (w 0x144c3c248918aa2 0x28fe1178936946f 0x66a51bc471146d 0x241c12e4a4582b6)) (q (w 0x26de07489b694a7 0x295613a80eb10d9 0xba44b983bd07e5 0x296607687de94af) (w 0x182252dc04d0bcd 0x2044db4609809a 0x6744838258936f 0x13540c384ce920f))) (q (q (w 0x133e17384a6830f 0x18b61b7862d06d5 0x66a52ec97507e9 0x47447e4a5f836e) (w 0x298e238850094c3 0x1412532c1b90cf5 0x154449b4a6783a2 0xabc2e682d6926f)) (q (w 0x173647f850485af 0x66a42bc1b910ad 0x7441084a698b2a 0x12344a8878c94d7) (w 0x21844314a6d8916 0x66a430c2e712b6 0x120c47e458b8b16 0x15c0104863856a)))))) (q (q (q (q (q (w 0x15e00884208043 0x129a4adc3f7148d 0x241a523c0110026 0xfdc1f949078aa2) (w 0x29c600b84a694df 0x3fa539c08f01c5 0x15a40cd82590232 0x23c11140ff8b2a)) (q (w 0x23c6478854894eb 0xa440e3827904b1 0x15440408a3e84f3 0x1a0c4d681b50523) (w 0x115407280f901ee 0xa460768290947f 0x221c026800d06d9 0x21405280a100ee))) (q (q (w 0x29de042891c80ef 0x11544cb82910d46 0x24044cb4a79947e 0x11c1c2825314f7) (w 0x11544cb8a790d06 0x6dc4d84a3f947e 0xbac4cb4a3f947e 0x1b0c03b86a294f3)) (q (w 0xa9429f828307fa 0x11943c487870462 0x18e431985bd0fb2 0x29e425284a909f2) (w 0x6e41b8888b0aa2 0x26c422a83850d06 0x46409089a9132e 0x1344674077947e)))) (q (q (q (w 0x26a44cb80771117 0x222a03bca3f0242 0x26a403b88cf88d6 0x1de4cb8a3f0242) (w 0x5400c895301c1 0x1dc38a8a75009a 0x130a03bc455132e 0x1e2251fc15b08e2)) (q (w 0x265a53cc7850a2e 0x29dc1244a7d94b6 0x29f653e8077132e 0x265a53fc1d1124d) (w 0x231c4d481351416 0xff429f84a91362 0x16dc3ec87870492 0x1a0c4d681b50556))) (q (q (w 0x29f407280f901ee 0x11542a88077044e 0x29f626c854880ef 0x26a2540c3fd0f0d) (w 0x23543ec83ef1252 0xaac00b85b7130a 0x26b4076823f07fa 0x10344d580e10aa2)) (q (w 0x7043c3888100ee 0x26c422a83850d06 0x10340708085132e 0x240403b888108aa) (w 0x220422a840d01c2 0x29ea1f7c99700ee 0x11544408077081a 0x4642d385b29363))))) (q (q (q (q (w 0x154413a89b7054e 0x28dc26345a7845e 0xb142d983a71196 0x1e04196847b0556) (w 0x544132816b035a 0x644d481ab0352 0x8bc2d389a71116 0x3cc36180e50aa2)) (q (w 0xdb41f780f7135a 0x29c4cb836b0622 0x115420689b101c6 0x169e03b89ab1102) (w 0x6ac4d3c2650449 0x38c1b680191353 0x38c2d38715017a 0x26ac1f780f31362))) (q (q (w 0x115403b840d132e 0xff410240779102 0x1da102c551047e 0x23f203bc3ef08d6) (w 0x31a016c02d005e 0x140a017c0ab00e2 0xcfc26a40ab88e2 0x6dc469433f89a2)) (q (w 0x103616a835e87df 0x68226ac37709f1 0xc944ae45918b22 0x372440c0bb0b4f) (w 0x2ec13548d3816a 0x250e4a1855291fb 0x1e6408b495d84ee 0x26c605d826c9357)))) (q (q (q (w 0x2144dbc04b01c1 0x69c00881a4946f 0x10b41df83aa94f7 0x11044e4894e9507) (w 0x14ea4e4c28301d6 0x136425588f191e2 0x143c1e085ea950b 0x7e410c82468bd7)) (q (w 0x11e425342198286 0x2a2623c84a0950f 0x692545c20104cd 0x28aa546c1470286) (w 0xb3425340f581ea 0x6ac0b38716951f 0x2a4e02580e29523 0x2a560b2893d04d5))) (q (q (w 0x2a2a3fbc0850fed 0x50c0d14a8b83f2 0x3dc51b4a97828e 0x3dc0704a998fca) (w 0x2a6454ec0871537 0x139c3854a9f8096 0x175403d809f07ee 0x1c1c35b8709044e)) (q (w 0x3540038011132a 0x1bec54c80870482 0x1fdc41f80b51422 0x21c54d8a9f051e) (w 0xe9405e409f9532 0x139e0fc82248483 0x27c41f824d025e 0x2a6602581a89423))))))) (q (q (q (q (q (q (w 0x2a7e0a38143107e 0x284654f80931421 0x2a7e2b0860f08e9 0x20e2550c31706b1) (w 0x644ba4a119422 0x4bc4d44aa392ca 0x2a4e0488a92954b 0x892124c09f0491)) (q (w 0x34c1248aa7825e 0x9265088a9304ca 0x14b2549c28d00c5 0x9261248aa98096) (w 0x12c54b8a8b0489 0x91604f8a110492 0x914025812f0355 0xa3c50142458492))) (q (q (w 0x50c545824c8493 0xa22501c09f1422 0x7e4126810b01e6 0x894508826301ba) (w 0x9143f28093013e 0x2aae23483f084c7 0x25d6009897513e1 0x280c13180d504d5)) (q (w 0x2ec4ba42639422 0x280c4ca826301ba 0x284412287e50126 0xeac14785d484c7) (w 0x1f9404989950176 0x98c07088491556 0x9143f280931422 0x259411242639406)))) (q (q (q (w 0xfd4009884904ca 0x27c12645d58126 0x141646d85049407 0x43c0b785a712e1) (w 0xeac0fc8a030216 0x441de8995044a 0x24c071801307e6 0x9143f282630baa)) (q (w 0x9942f143bd9422 0x1f940498263077a 0x1d8a122c2451422 0x145c3d74263928e) (w 0x1a4428b868c877b 0x1841a380368bab 0x5ac43c45e380b6 0x280e146888890f3))) (q (q (w 0x18aa508c28d0d71 0x14543124aab802a 0x2ab609981a88c4b 0xe1e1c383890595) (w 0xe2600780150351 0x4ec0f783350c15 0x15242a384f302fa 0x5c4546417d89ea)) (q (w 0x12ac27a460b8216 0x109a557c1b7151b 0x2e421a4ab1862e 0xf161e284949567) (w 0x12e2335c4d90cd5 0x130a185c14d0616 0x164c0cf4ab582b6 0x165e2cb85588b27))))) (q (q (q (q (w 0xdaa55bc32706d5 0x279a55cc3850092 0x1a6a403c471100e 0x1a6255dc73b07fa) (w 0x12e255ec72307fa 0x4bc00d4abf860e 0xe2a560c04b011e 0x1522561c2c1058a)) (q (w 0x79c10e486b90d6 0x52c0a281a883cf 0x2b1e1468712958b 0x212a03bc3cf00ed) (w 0x11541f0484b87d2 0x3d604280f487c3 0xb62553c095154d 0x3c412942d9860a))) (q (q (w 0x94e083886281e3 0x190a1a5c8c50695 0xa2c1d746438912 0x218e0748a7e875f) (w 0xfba493c0e9124d 0x121c28443ef851e 0x193e242864e8a13 0x18ea167c487059d)) (q (w 0xa2c466463b851e 0x2576145895c919b 0x231a530c10114c1 0xa4c07f48c7851e) (w 0xa4e22a85ec81ff 0x27222f6c05111a9 0x10bc19649c98382 0xf04297850e94ff)))) (q (q (q (w 0x2b2e00789f09593 0x2ae2566c12f0841 0xa0c4714acf864e 0x382569c73d15a3) (w 0x11c424b4ad5802a 0x137426d87fe95af 0x2b6616a84988fff 0x2b6e3b382d50f55)) (q (w 0x2b7625083010971 0xb54255887107c5 0x12ac3df4adf8aa2 0x21c06e4ae18f56) (w 0x2b960b684d095c7 0x29d225bc61d096d 0x114423461d825e 0x134419f84e895cf))) (q (q (w 0x1e9c25587ba95d3 0x1e8c25587b095d7 0x4bc047821a95db 0x2bc63ce811695df) (w 0x1de22b1c8c90ac5 0x131a579c7750a2e 0x91410f4af5862e 0x2be60f085ea95ef)) (q (w 0xb5a57dc3950a01 0x145c3d04afd87fe 0x45c57fc79d0f32 0x2c0e24581169603) (w 0x1d8a582c1db022d 0x1ed2583c68d06ee 0x57a584c7b90a2e 0x2af43894b0b82f2)))))) (q (q (q (q (q (w 0x2c36255853a957b 0xb2587c16b14f5 0x324063807100ea 0x1c61d2850c805b) (w 0x255a064c3a5143d 0x289230fc94f0c3e 0x5c1114b11960a 0x7841e682849627)) (q (w 0x4ac582821e879b 0x271c2e54b15802a 0x440078222962f 0x2c6e26b84f49633) (w 0x2c76574818d09a1 0x2c1221cc3110871 0x2c7e10f8223025a 0x152a4f6c9ed122d))) (q (q (w 0x88a312c4250c4a 0xc9c5064b21812a 0x2c9629081089647 0x142432783fb0a71) (w 0x17c41aa84f2964f 0x196433087cd1192 0x2ca628b84ab0a92 0x8d41fe80810fe5)) (q (w 0x2cae0498a188fe7 0x140a596c1d10425 0x9dc0e8886b90d6 0x53400b8b1e965f) (w 0x2cc609684a1094e 0x26b22d8c4d90b61 0x21ec2a283bf0cda 0x151644586a7110e)))) (q (q (q (w 0x1a6c0a8826f11f9 0x227441e819d0a9a 0x13d431c86310b2a 0x154425584d90372) (w 0x1a5c33986b10d5a 0x1aa401c8051008e 0xc9c4c086ab0d66 0x28342a2843b085e)) (q (w 0x117440b89ac885f 0x704473442f885e 0x19b62a880eb0506 0x1acc34986b10956) (w 0xe14356844f0ce6 0x1aa42178371110e 0x372217c6a70a8a 0x264421683ed08c6))) (q (q (w 0x10bc34f84590d42 0x264422589710fd2 0x1a7c22c86a10d4e 0x1a844b88a1f085e) (w 0x1a7c4c884590896 0x45a217c6a7085e 0x1d6c08b45458f22 0x1d74090871091cf)) (q (w 0x1f463e88496935b 0x2502599c83f003d 0x5440d249418516 0x2cde01d8762966b) (w 0x29aa48fc121123d 0x1e3408b4a6b8516 0x2cee18884c49673 0x1ea2534ca690aa5))))) (q (q (q (q (w 0x1f0259ec7230242 0x279a182c2fd060a 0xa2c2d447c18516 0x6dc4978aae8b53) (w 0x2cfe02581aa925f 0x264a3e7c7cf0549 0x14ec30b84970a2a 0x264e3ec85a112b2)) (q (w 0x37258dc1ad1635 0xaa25a0c0df001e 0x2c541114b43836e 0x73e0e78216962b) (w 0x14542b084e10a91 0x11bc23b850f0c1e 0x96c0138160968b 0x299a5a3c28b04b2))) (q (q (w 0xc5c3d14a67872a 0x2d261af835d05aa 0x18525a5c6150f65 0x136455a4a019402) (w 0x235e11888d6956b 0x195a4bbc11112ed 0x46456e4b4d86ee 0x5440b6819b0216)) (q (w 0x15402f8680969f 0x1dca02fc0e506e2 0x11ac1e44b51955e 0xd5c3aa836f06d6) (w 0xfbc14780390fde 0xd5e18887730956 0x2d421f7c5eb1449 0xd5e25f83570c5e)))) (q (q (q (w 0x1cac1f7c1e107dd 0x145c29088b0944b 0x26be13f89ae9163 0x147c17b84df0ff1) (w 0x14ec27c84f50a2e 0x16dc2dc87d91192 0xbdc28447f9854a 0x152c2a484f9076e)) (q (w 0x16d42dc889d1192 0xaa40728a3696a7 0x8e43508b5316ab 0x1fe411e823f0a6a) (w 0x1ddc36f876b0e82 0x14fc3ed82a48a6b 0x13d427088b08fb7 0x16e43ec88c90fce))) (q (q (w 0x2d545abc4ab0b6e 0x1f6c11e823f0d42 0x12ac36f876b0a6a 0x29ea29ac7730eee) (w 0x1cac5aac16b163a 0x11bc29a8b5984ee 0x2d4a29ac7790ee2 0x2d5c45887f90472)) (q (w 0x13840a8819b023a 0x2abc26b877909a2 0x16cc2dc87e31192 0x11bc36f876b0e82) (w 0x1ddc3b984ab0ee2 0x2a6a5a9c5350df2 0x8fc35080871632 0xa94113889916af)))))))) (q (q (q (q (q (q (q (w 0x88a5a9c77716a6 0x1a8408c8b5b8116 0x89c44c823f0336 0x150c268853b02a2) (w 0x1f644648aaf09ae 0x16cc2db85b90fc6 0x2d025aec7770956 0xaac0728b5f816a)) (q (w 0xa0c36082770e56 0xe5a5aecb5d16c3 0x2c0b480a5067e 0x3ec0458223162a) (w 0x89c44c823f0d42 0xa0c39586c116ba 0x1db45a9877904ee 0x1ddc3b9877108de))) (q (q (w 0x1f6a29ac5350df2 0x170411147db8ff2 0x2c423fcc0870b83 0x1db426881690c22) (w 0x2c561c48ae69623 0x22645a9c2270c39 0x70458a868096bb 0x1dcc0d681b70df2)) (q (w 0x278c57945358a6a 0xa3c37c4b638a2a 0xa2c3958b5516cb 0x14d623787710a6a) (w 0x1de45b0cb610549 0x219e053886696cf 0x145428781c504b6 0x9dc2d7854901ca)))) (q (q (q (w 0x1cac043882696d3 0x8fc3508b6916d7 0x2d9c11382311132 0x18c42de8569113a) (w 0x1de43bb84f50c72 0x10ec1fb846c96db 0x153429f80e516df 0x16f444e87d9054e)) (q (w 0x2dc62a988fb10fe 0xb4e0d3856905a5 0x1d544a780430cc6 0xb4a5b9c373066a) (w 0x24a43aa86530086 0x2dcc2e282f706ea 0x147c2878109038a 0x1dac3a085150a42))) (q (q (w 0x1cac13b88f10dbe 0xdb2169c4d90956 0x23d2021c043125a 0x10c4cb80f9008a) (w 0xbdc2e2404396e2 0x147c262853f0662 0x21fc2d289390fb2 0x2d02496c4d913ce)) (q (w 0x2dc653d850f04ca 0xc441a98ab90ea9 0x14ec32488cb098a 0x3f44968b710a2a) (w 0x29ec08486c102a2 0xb4c021827f0506 0x1b7c3b5874106e2 0x69a021c4d90956))))) (q (q (q (q (w 0xb4e0a880fd808a 0x1b52496c27704b2 0x1c4c30b8ab98232 0x714496872b16c6) (w 0x1f6429d85150a1e 0x18e43198a1b0ad2 0x1364255804309e6 0x6fc3408b5d0ef2)) (q (w 0x2db40d681c10376 0x1de426c87770956 0x22640ad8a248087 0x16f44658b67098a) (w 0x2abc1ab86390c5e 0x11bc02186f9036e 0x13643bb84710eea 0x2cea1abc5350ef2))) (q (q (w 0x1240d3836b02a2 0x2cee04386a0944b 0x2d76113823f0446 0x1dca5b3c9c70c89) (w 0x2ec1d3435786ae 0x81c5644b7184d2 0x7844df83c116e2 0xa2c3958ac713c6)) (q (w 0x11c43ba8357040f 0x58a1abc46f0a6a 0x8f429d45358046 0x2dce28a825496e3) (w 0x9640ba815115d1 0x2cec50c4b75968e 0x18541138899047e 0x2dde3bb83570ede)))) (q (q (q (w 0x4c45bcc08f0449 0xd5c3b781d10e26 0x12d45b84b7b838a 0x2b2428a81e9168a) (w 0x7145bd87750a1e 0x1ff444e87d916ea 0x2ddc2d985b50b6e 0x11bc36f876b032a)) (q (w 0x11cc30785890ee2 0x9dc3bb877306ae 0x2d3c2684b458e56 0x12cc19a85c4969f) (w 0x153427a84f70a3e 0x23245a784d70a92 0x16d42dc87e3113a 0x5b45744b4f8b66))) (q (q (w 0x8e42b0817502db 0x1be45a7861513e6 0x1d043958277168a 0x1dbc23786df0ed6) (w 0x11cc307860d0ee2 0x2d163bb877306ae 0x12a459888990a75 0x66c08c84a115ba)) (q (w 0x1db4268815102d2 0x1ddc1ab876f08de 0x16dc3ec85b30fc6 0x6cc4d7854882d3) (w 0x1b7c3b5816909ae 0x1dcc1ab84730c1e 0x2d145aa86f90eee 0x16d444e846f0ee2)))))) (q (q (q (q (q (w 0x1f6a0b4c5b91192 0x22c425082810952 0x714108811b0232 0x2d8c28787131132) (w 0x1dac3a0851515e6 0x1ddc1ab876f0dbe 0x1dc45a28b550df2 0x5a43edc77308de)) (q (w 0x2c7a0b4c5b30b3a 0x1a842b081750116 0x8f444c823f0472 0x1b7c3b6876b044e) (w 0xd5c239860f0ede 0x14d40cf4b4f8eee 0x1f6c29d45358336 0x14d42c787d90b42))) (q (q (w 0x4dc25a8add0232 0xa9413f82810ac2 0x2d5437c8169169e 0x1b7c3b58b45049e) (w 0x16243b8876f08de 0x1dcc1ab84730c1e 0x44457441698eee 0x71412c81e302a2)) (q (w 0x46c30b41118a1e 0x14d62878713038a 0x214a3edc13516b5 0x271c45882391476) (w 0x1dcc3bb81bb037e 0x11cc30786df0ed6 0x16d444e816906ae 0x1be251dc5b70fb2)))) (q (q (q (w 0x2d163b98b55036e 0x1cac237877102d2 0x20ec3894a3b9476 0x2dd413c84a1038a) (w 0x194c2ad85690252 0x134429d815102ce 0x1dbc23784d709da 0x11cc30785890ee2)) (q (w 0x7a43b986f906ae 0x2dd40e387128253 0x198c25485690c06 0x8e4094885311e2) (w 0x27cc0dd89c71162 0x11bc36f876b0ee6 0x9dc2c487710ede 0x183c0b48a3b0eee))) (q (q (w 0x4a637c835708e6 0x5a409481b70ee5 0x4a45a2872a8253 0x4a60b4877108de) (w 0x181a0b3c4fb03cd 0xbe419a83bb0a2e 0x255c4a7854909ea 0x1d043b9816989b2)) (q (w 0x16d444e83570ed6 0x4a43bb85b91192 0x145c2908a9e83cf 0x6ec0df85490b13) (w 0x79c3b9860789b2 0x22741ab86df0ed6 0x79e09487770b6a 0x136441dc82b09e9))))) (q (q (q (q (w 0x4cc42c48b188de 0xedc25985ca90b3 0x131429e853b0666 0x11d40a88a150a2e) (w 0x271c37c860f14f6 0x22c40d6829d036e 0x79c13f877309b2 0x22743ec88c90eee)) (q (w 0x16d42db85b91196 0x1b7c3b587410b66 0x79e09483570ede 0x2bcc31c856916d1) (w 0x1dac3a0854902d2 0x136413b835708de 0x1ddc11f86a10462 0x5a60f386150252))) (q (q (w 0x180c08c8a450df1 0x232427a84a90942 0x5a433186610b2a 0x1dbc23786151132) (w 0x4a426c81e706ae 0x2b744bc81a482d3 0x71c4e3860e92f3 0x2264535861708ea)) (q (w 0x25e408c81310e26 0x1ddc30386631436 0x5a40d681b70df2 0x11bc36f876b0ee6) (w 0x4a425d83570ede 0x12820b4c72b04ee 0x13d42548979826a 0x2d8c2a486611192)))) (q (q (q (w 0x1dbc23782a51132 0x79c0b4877706ae 0x2cc251dc12909b2 0x29160988add0216) (w 0x2a7e10a807d15cd 0x23c425484a10232 0x286c52287131132 0x1be434085890cc6)) (q (w 0x7040df81bb0c0e 0x1dcc26c8a3b036e 0x11bc36f876d0ed6 0x5a43bb83570ede) (w 0x12d45b646078252 0x1b7c3b58af30b12 0x181c140877708de 0x28ee09484d906ae))) (q (q (w 0x17d410a809b0805 0x180c2b081190e26 0x12a425984b50942 0xa7c29e853b076e) (w 0x1dbc23786df0ed6 0x151c31987d906ae 0x28ec26c87771162 0x291444c82ab0ee6)) (q (w 0xa043b6846f0ede 0x4a40b4860704fe 0x100e2ce81e706ae 0x113416582dd132d) (w 0x127c236844f08a2 0x14f41b884a907ee 0x23243ec895709ea 0x1fbc20186610cbe))))))) (q (q (q (q (q (q (w 0x1dcc51d84d90eee 0x291444c82ab01ca 0x1b043b6846f0ede 0x4a40b486070506) (w 0x2dba16ec1e706ae 0x14f42a3840386e2 0x18bc324865912ae 0x226415580e505ba)) (q (w 0x11bc3b68a3b148a 0x79c0b487770ede 0x4a43b984d906ae 0x2d8c29a858885bb) (w 0x1b7c3b5851515e6 0x14ea227c35708de 0x11bc14f84519056 0xb7437c859d089e))) (q (q (w 0x1dcc45886330fb2 0x5a430382810eee 0xb761ab876f0252 0x8fc35080fb0ff1) (w 0xb7415582271132 0x79c14186c10eee 0x18bc45841e78c0e 0x4a43b7877303ce)) (q (w 0x114401412986ae 0x70437c868103cf 0xa0c3608773036e 0x1de4303812902d2) (w 0x5a62be81248253 0x2b1456e42dd8c2e 0x8ac2b0444f8942 0x2c4c25345358466)))) (q (q (q (w 0x128456e814d0b13 0xa3c52286f88beb 0x1dbc237876d158e 0x4a4145872b06ae) (w 0xd5e49584c28253 0x2b12303c02b02bd 0x4c42538add0026 0x4645bc48b18c06)) (q (w 0x1f3412c8497038a 0x13440a881290ffa 0xa941138b569257 0x1dbc255892b0b66) (w 0x1cac5ac87771162 0x2bcc3374a3b96aa 0x28ec26b8b6d09ea 0x22c43b784ab16b2))) (q (q (w 0x10cc3b4466f8eee 0xe3420f83110876 0x227453189d9142a 0x18c42d288cb11b6) (w 0x13d43ba8af30c5e 0x19bc3b884d90086 0x22c43b784ab0252 0x2bca20fc7790eee)) (q (w 0x44639585150222 0x1424268815104f1 0x12cc25a84d7076e 0x14ec2a4854b0a7a) (w 0x1ff444e87d90222 0xa942d985b50b6e 0x1d045aa8b590e56 0x18c63bb87130dbe))))) (q (q (q (q (w 0x13d40ab851f0c4d 0x130c524854910a6 0x16e4465889d1192 0x185450085b30b6a) (w 0x1742313c4d904ee 0xccc28f83530966 0x255c27a802b0832 0x2764261894f0a92)) (q (w 0x232c3f7889d1192 0xa942d985b50b72 0x2d4135433389b2 0x106646584c302a2) (w 0x13644ec86070985 0x1dbc09984a08ba3 0x18bc27a84a90956 0x9bc14186c10832))) (q (q (w 0x1364313872b0666 0x1dac3a086310ee2 0x1de43bb81290dbe 0xb3a20fc41f1132) (w 0x47429d853f05e6 0x17d43b784ab0be2 0x1d0415285b70fb2 0x4643bb81290dbe)) (q (w 0x5440cd811916ba 0x1f8c3bb84d709a2 0x4d42fa46078f9a 0x16e44648b510ede) (w 0x17a318c7770df2 0x17d408c819f0072 0x1ddc5a884f70ede 0x15245b48af280bf)))) (q (q (q (w 0x17d6152823f0d42 0x1344574819300bd 0x3fc4648151163a 0x82c2fa86630cc2) (w 0x181c3fe87e30eee 0x17e15282270552 0x1dd428181c51019 0x17c3958b6307de)) (q (w 0xa94113823f0d42 0x4a446d86070c62 0x29d202fc7770df2 0x54437c819b0232) (w 0x219c12e419389a2 0x1cac0c9858d10ee 0x82c2688b1102a2 0x14cc2a4419381ca))) (q (q (w 0x135c2c6c4f50a67 0x89c11f86a10326 0x18bc32c82a9054a 0x17e3bb805f0b66) (w 0x2d40c9c0f31681 0x1cac303c6c10beb 0x19be13b86318506 0xb3a02fc41f00be)) (q (w 0x14ec29f84f905ee 0x46c3b789f70952 0x13440a8819b0242 0x1be436f874109ae) (w 0x23242db87d90e26 0x20ac3b7480d8b72 0x23244068b5109ea 0x1f8c5b086f90b72)))))) (q (q (q (q (q (w 0x14ec2a184f4901b 0x20342d98b609057 0x1dc402f87771132 0x154066405f883e) (w 0x12cc3b7837d0942 0x2d4419883530952 0x170c154895709ea 0x198408485bd1192)) (q (w 0x152411c823d0cc6 0x1b7c3b587410666 0x1b02066c4d90252 0xd4e13782830832) (w 0x1cac0aa8b63019a 0x1fbc4ec8ab50986 0x1ddc09487e31196 0x14cc19940cd89b2))) (q (q (w 0x25e43b7415589b2 0x18bc27a8b510952 0x107c37c8777019a 0x181a066c05f09b2) (w 0x18c4199437d8506 0x1d043bb88990c4e 0x17c09486df0ed6 0x48424b405f819a)) (q (w 0x1de2066c76f0956 0x13c315405f80be 0x14ec1d9864e8833 0x1f6448b841f8a92) (w 0xa942da85b7113a 0x7140e6821d044e 0x1dd457985010a06 0x1b7c3a084790262)))) (q (q (q (w 0x8763bc82770252 0xdc41aa88330ea9 0x2d741524533859a 0x13e431c85bd0b87) (w 0x17c424b81190a66 0x1fbc10e876f0956 0x236c3e6812904ee 0x275a10ec7790eee)) (q (w 0x140c4cb838d038a 0x1dd457984190a02 0x106609484790262 0x4644ca80d90c55) (w 0x12ac0f08497083a 0x1fbc20c876f08fa 0x1ddc46d87cd0252 0x1be43b8821d0e56))) (q (q (w 0x1dd4579818e843b 0x17c429984f8831f 0x63c23c876f0956 0x226430a85b91192) (w 0x17c09487ef0eee 0x1de438988db0f9a 0x1f6420f854a8833 0xa942da85b7113a)) (q (w 0x7140e4826704de 0x1dd457985010a06 0x1de409486df0e82 0x181e1be82a4883f) (w 0x14cc27c86390b7a 0x11e43b784ab0be2 0x1f3409487ef083e 0x1de43bb816b11b6))))) (q (q (q (q (w 0x17c20c872b1132 0x17c37c821d0e26 0xdd415e421d8ee2 0x20442f484f90eaa) (w 0xecc3b4839d0c9e 0x152c26f843b082e 0x16e444e88c90a92 0x1b7c3b587410b6a)) (q (w 0x8fc40742bd871a 0xaf4152839d844e 0x140c03781c5039a 0x4a43ba8af30a02) (w 0x9dc3f7877711b6 0xedc2a544198ef2 0xd5416782d70a72 0x2d4427c84df05e2))) (q (q (w 0x16e444e87d91192 0x1dac3a085b50b6e 0xb5e3bb84ab0dbe 0x125c08c811d0b86) (w 0x11e43b784ab0be2 0x1f3409482770832 0xd563f787770ef2 0xece20b83b31289)) (q (w 0x245c13f859703a9 0x12cc26f84e10766 0x1bc27c84f71426 0x16dc3ec85b5113a) (w 0x14220eac5b91192 0xec417b8239047a 0xec629c853b09ea 0x13ac2a383350765)))) (q (q (q (w 0x23240ea83b10966 0x16dc2dc889d0fb2 0x1dda0eac06f0b6a 0x7140ea82a5073a) (w 0x1dd457985010a06 0x4a436f876b0e82 0x1cac1be87770416 0x89c15241d58ef2)) (q (w 0x46408e828505ae 0x1dbc25585f1092e 0x1cac1be81d508f2 0x4a43f7877706aa) (w 0x4763bc88db0f9a 0x7241be82bd0549 0x1404281872b00de 0x4a43ba8af3031e))) (q (q (w 0x332037c7770ef2 0x1ddc44c806f08f2 0x236c3e681290fde 0x87402f811d0e26) (w 0x89c1e6406f8ee2 0xd4c39540cd8556 0x1dac3a086270666 0x1ddc26c81290dbe)) (q (w 0x7560438a18823b 0x75437c8ab516d5 0x89c44c823f0d42 0x232c0948777023a) (w 0x1bc25d847b08fe 0xe6a037c77900be 0xe4417789f50796 0xa1c1cb846d0876))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c3b6876b0e82 0xedc3f3411d8eee 0xdd41c882cf0a12 0x13d41b8811d0eaa) (w 0x1f6c3b784ab09f2 0x27cc11f82390d42 0x1dac3a087771132 0x1964324862f0dbe)) (q (w 0x89c2d780e504ee 0x1de403785b30c2a 0x1a8411387da823b 0x1ddc3038899047e) (w 0x1cac3bc806f0b66 0x209a0eac771023a 0x89c44c823f1676 0x16cc23e8777054a))) (q (q (w 0x20aa10ec06f00be 0x12ac324821d053e 0x1dbc037862f0eee 0xaac0668898843b) (w 0x1cac0ea847d043a 0x16cc02f8779023a 0x55202fc77100de 0x1de426c84f50cde)) (q (w 0x18bc094876b0e82 0x17c3bb806f0cb2 0x1be0b580fc80bf 0x2cbc46d84ed1015) (w 0x4a43898899031e 0x1ddc57987750ef2 0x135c4958648819b 0x1de43bb88f10a76)))) (q (q (q (w 0x1dbc25580fd96a6 0x1be457980cd1162 0x9dc3bb805f036e 0x11406f411d8ef2) (w 0x63e07280a702ab 0x143c2ac81c505b9 0x168429d85150a42 0x135c50741d58fb2)) (q (w 0x4440c7854904ba 0x16dc2d5865f054e 0x1be436f876b03aa 0x124c3bc872b04ee) (w 0x168430b41d58e26 0x44428785ab038a 0x1de439582770a2a 0x286c54f41118e26))) (q (q (w 0x4442a48663043b 0x12a427684a10232 0x22c4389889903aa 0x6dc37c81bf0376) (w 0x1ddc02f81c10d02 0x1cac08e877904ee 0xa16091849683ab 0x15f45a385ad100a)) (q (w 0x15cc2ac81c50b0e 0x12ac28a85210a1e 0xa162558284850f 0x1dac105828701f9) (w 0x6fc0dd81290dbe 0x9dc02f81b70df2 0x12ac3b8811d0ef2 0x2ae408840fd8eee))))) (q (q (q (q (w 0xa9c0c7825c8223 0x13442de856902a2 0x23c429d84d70ca6 0x12ac07e88990222) (w 0x6b408e81d50ede 0x70434081b70df2 0x9dc3bb877100be 0x1b5207ec7790e56)) (q (w 0x42e441118262 0x15a449681d700d6 0x161c2be82850c36 0x1be40d685730ab2) (w 0x1ddc13b81c10d02 0x17c0dd81b7037e 0x63b586df0252 0x63c08c8b3504b9))) (q (q (w 0x15a43e682a7092e 0x14ec32986490b7a 0x6b409480010a42 0x70434081b70df2) (w 0x1ddc255827700be 0x1dbc23e84fb16a6 0x1be40d6820b0222 0x17c0e08681036e)) (q (w 0x607e87790e56 0xe442e5833509e5 0x147c17989c7059e 0x17c429d853f0a42) (w 0x20142de889d0fb2 0x154c47d887f1192 0x12ac13b81bf0f82 0xbcc16784f280d7)))) (q (q (q (w 0x23242f889290a66 0x16dc2dc87cd0fb2 0x4a436f87410b66 0x22543aa41118956) (w 0x17c424b82d10232 0x1d5208ec4ab0252 0xac011804906b6 0x5440b082f3034e)) (q (w 0x1774324825d1252 0x186c30c87cd0ad2 0x6b427782cf023a 0x6ec29085730b0e) (w 0x6fc08882a7031e 0x4a43bb806b04ee 0x1a043a0876b0dbe 0x17c0db86f90382))) (q (q (w 0x4a455c84968047 0x100c494411d8956 0x18bc324854d09e6 0x47430987cd113a) (w 0x44415380e50046 0x6dc37c81bf035a 0x12ac13b81c10d02 0x33423c876f00d6)) (q (w 0x444c80fd0ee2 0x17c3bb87790e56 0x1d043b586df0252 0x19243e6811c8047) (w 0x1dbc25580230a76 0x444c80cd08f2 0x1be40d6872b01fa 0x17c0e08681036e)))))) (q (q (q (q (q (w 0x6b403787770ee2 0x70434081b70df2 0x6a2000c77100be 0xe145124023948e) (w 0x2ca432c87551196 0x1dd457985a50a92 0x4a426c82770086 0x1a040db86f9035a)) (q (w 0x1ddc255805f0382 0x22c43b787790002 0x1ae02f81b70df2 0x196411c88cb0ba1) (w 0x1be26c854911e2 0x9fc14e88d90ba1 0x1b7c3b58b6300de 0x6fc0db81bb0252))) (q (q (w 0x12ac03587790e56 0x6dc37c88b10ede 0x1ae3bb800100be 0x544261821d0c51) (w 0x4a426c8045034e 0x1ac44c87130002 0x70434080230232 0x17c0db86f9035a)) (q (w 0x155c32440238ef2 0x2bcc0d3853b02a2 0x4a426c8043008a 0x1a040db86f9035a) (w 0x2264000805f0382 0x8c3b784ab00d6 0x130a011c7790eee 0x4a43e0893905a6)))) (q (q (q (w 0x1a040db86f9035a 0x426c805f0382 0x24ec05389b28087 0x10c02281a702a2) (w 0x6b409484d904ee 0x70434081b70df2 0x63bc800100be 0x6b402282e5034d)) (q (w 0x70434081b70df2 0x4395802300be 0x8e49c84c28003 0x2b1a000c0010ee5) (w 0x2652021c001073a 0xa2c395808f025e 0x414786f9158e 0x2b1c02588b480bf))) (q (q (w 0x1be4145872b02d6 0x2d52035c001051e 0x1cac02f806b08fa 0x414786f90516) (w 0x1ae047899480bf 0x1cac103847b0262 0xa3c37c8ac70516 0x10c542406f8002)) (q (w 0x22c4435876f038a 0x13643ba847f15e6 0x1dc43b9877700de 0xa3c56386f900be) (w 0x29ca021c0010252 0x27c4bb405f8096 0x336563800080df 0xa0c36080b500bd))))) (q (q (q (q (w 0x10c000828b0e56 0x45b280cd0ef2 0x136401187c08003 0x6ac00c85ec8087) (w 0x3f60e084d4819b 0x44628983c1074d 0x4762a684bd084d 0x4a644e88af0c49)) (q (w 0xc020b0c37f0ce1 0xa2c3ea418f88f2 0x75e1da852a83ab 0x752103c57d0ab1) (w 0xa2c49f41d584ea 0xa160e885a8843b 0x1852143c1b71199 0x46c4c442bd836e))) (q (q (w 0x250a168c15302b2 0x141a169c28b02b6 0x1914239850303ae 0x75e2ac85610af2) (w 0x424239851b0a05 0x54c0cd42d78c1a 0xcce03e8a0485bb 0x17ac10f4353814e)) (q (w 0xd6e0ad825886ab 0x141a1bec3891431 0x53431a439788e2 0x88608c82208737) (w 0x14ec29f83b90a51 0x56c529883c873b 0x1b3c28b86d28763 0xf0611886b8876b)))) (q (q (q (w 0xf92201c1b51249 0x2ab220bc2af0566 0x6f41554419809e 0x13be14186be883f) (w 0x9b2294c2d51231 0x14ae0b5826b03f6 0x92a299c04f0355 0x1a622abc7ef0b66)) (q (w 0x1a5a2b9c9090bc2 0x8ec0844587851e 0x16ae0db87d48b2f 0x99a2e1c121112d) (w 0xec31d45c982de 0x8c433c45d1836a 0xa9c0da85e18d1e 0xa0c3dc45e98552))) (q (q (w 0x164c20646078d9a 0x89c11145938242 0x18660cf82ab0232 0x181a312c07b0141) (w 0x1ec2313c2a7105a 0xbe43214629921e 0x18d60db88d68c63 0x126a321c12115b1)) (q (w 0x13643b0466f85aa 0xf0436846718ebe 0x1c4411887648783 0x22241188af08dab) (w 0x1db614788aa8dbf 0x1de60e883950a0d 0x202e05880b30ab9 0x1cea0c0c181022d))))))) (q (q (q (q (q (q (w 0x20363998737161a 0x203e39d815b0f61 0x204639b815b0f59 0x45a413ca650e6d) (w 0xb543d248538f2a 0x21ae342811690cf 0x1532444c949093d 0x61a44ac7670ce2)) (q (w 0x3c4ca4897864e 0x22ae4b182229133 0x1ed245aca2907e5 0x22d246cc7b91386) (w 0x1eca45ac2e714da 0xdb2487c73d02b6 0x5456e492b957e 0x22d624988b4925b))) (q (q (w 0x28fa49dc0190841 0x1a34348867b09b2 0x127a49fc6890d16 0x23643db4943891a) (w 0x2516173881a91b3 0x17de2fb847b15f1 0x207e0dc881f09a9 0x1a2c4b1c4d91519)) (q (w 0x2aa4bcc6910d12 0x275e3da87ad1612 0x29f21dec4d90779 0x1eac3d387a30a2e) (w 0x1b1c08b49f78f4a 0x283e09a8a749403 0x128a509c08f1455 0xec3b24a3b8a16)))) (q (q (q (w 0x2cdc3464a3f8d1e 0xcf619e8a7e948b 0x96a529c09315ed 0xa2c12e425b8516) (w 0x966145825884bb 0x103241ec28b1079 0x115c550440d88b2 0xec614583b094cb)) (q (w 0x12da125c28f0495 0x40c0af44b7890a 0x29f60818b0a82bf 0xeca414c28b1051) (w 0x41416843b38566 0x100e147840285a3 0x18d22e1c2950b85 0xa2c12f4635852a))) (q (q (w 0x247e14a891e84bf 0x235a22ac4551691 0x4144c448d7851a 0x262614589ea820b) (w 0x2cb2016c0e70059 0xa3c41640e78516 0x27ae22b8ab0905b 0x24ba1adc28b06b5)) (q (w 0xa542c9492f851e 0x1edc4eb87a48b27 0x24c05d8aa293af 0x170604985c094ff) (w 0x1aea395cabb0e55 0x2b82542c72d0882 0x1dfa54fc7f11386 0xf8c1f08aa185aa))))) (q (q (q (q (w 0x10361bb840c9547 0x1a3c3d48a3f0eca 0x20a61bb88289563 0x2baa20bc4170e81) (w 0x1ab255acae10a2e 0x2a7c5754ab987fa 0xff43544a9f8fe2 0x145c3594abf8ede)) (q (w 0x1eac13e89f6958b 0x236654f88d893ef 0x187254fc37b0b89 0x12ac59c4ac7848a) (w 0x214e4298b010a76 0x27de39989f70d91 0x2a7a07fc15b01fd 0x25845104a9f86f2))) (q (q (w 0x14240be4a21874a 0x2b6605e80dc82fb 0x133c45a81451259 0x6e4414414592a2) (w 0x9061208aca899f 0xc2e1858a3b0449 0x7da414c4410ead 0x9142e048b580ea)) (q (w 0x28ee0b28116925b 0x2b8a578c28f0e09 0x26bc2e54af3816a 0x2c2e58b8a8c95ef) (w 0x1f224eec04513b9 0x9bc31d47c98f9a 0x162c1544b1182a2 0x2c765b3839c8b17)))) (q (q (q (w 0x155a594c2d50ec5 0xe541cb4557851e 0xf8c59487a6872f 0x8f420f4b2987c2) (w 0x8861138220883f 0x284a47bc55111ed 0x3cc0704b2d81f2 0xd6a598c0bd165f)) (q (w 0x16cc11287fd038a 0x15442c582a90232 0x176c54d435b82b6 0x81447b869f038a) (w 0x1ca43ae827501d6 0x11640e087650d7e 0x26840478001134a 0x3ac47c458b965a))) (q (q (w 0x422c86bf0e52 0x89411381c5166b 0x2dc2c58135141e 0x2cb44d0808f014e) (w 0x157459287668b17 0x9c0548153026e 0x223459a8907049a 0x9d40e281dd036a)) (q (w 0x89421089a307fa 0x12c34f86bf044e 0x3cc01c8b190022 0x37407180e501ee) (w 0x1cfc39486dd0b16 0x422c87650eb2 0x2cb44d0808f0aa2 0x54414488fc8153)))))) (q (q (q (q (q (w 0x6d42d987e3033a 0x23bc4bb89a30496 0xe458c804b044e 0x38c07280f701e6) (w 0x154405480bb01ba 0x2a659689a1011e 0x8f429f83d70931 0x157453081090962)) (q (w 0x1f6412e815902a6 0x7340e987fd0f9a 0x295447b85b30b6e 0x74e0758275036a) (w 0x92e52a885f04b9 0x1eb2144c46b156d 0x1ec43d186ab040a 0x1b3410286928963))) (q (q (w 0xd6c45d82750da2 0x162e102869a86b7 0xd6c39d87370e66 0x454d89bd0962) (w 0x1c121adc0e30176 0x1a5c4a587fd840a 0x5cc1ad87090e02 0x39454d8b2d0512)) (q (w 0x2ec000891d01e6 0x23c054804d01c6 0xa2600c895282e7 0x6a454881470385) (w 0x2ec596812f0c3a 0xd6e047804d01c6 0x24741ad88cf02e5 0x1aca054c08f0152)))) (q (q (q (w 0xebc0b9c7bf040a 0x74c3da435b82b6 0x1e4c3db86cd0d16 0x74e1ad86e90e9a) (w 0x74c39d858b0e6d 0x22ec0ad824a83a7 0x74c39986870d92 0x1c043fe869683a7)) (q (w 0x252c25881d30e12 0x92e193862c83a7 0xd6e1e883d70789 0x7fc03884050a5d) (w 0x1c5a0ffc0a90192 0x293a1d7c12f009e 0x25c450f83f3073e 0x6ac0a38a3a878b))) (q (q (w 0x15c2e743d18352 0x38a258c0a9012a 0x25aa229c0bb08a6 0x12c622984210962) (w 0x11ec0ff80a9012a 0x162e1418a2e83ff 0x173e39e88f90da5 0xbb41d2847f094d)) (q (w 0x2a40ff813511a2 0x258446283c483ff 0x221c506462d874a 0x217e45b88f68ffb) (w 0x2540ff862d0961 0x2bf429f40a98152 0x16dc3e687d9092a 0x1f7c1bc837b0b66))))) (q (q (q (q (w 0x154425581c11316 0x1dc00041ff847e 0x293a316c0a90963 0x25c450f83f30742) (w 0x21241f78b30919f 0x254054804d11f3 0x2cc442448fd8c5a 0x18b404a80a9120f)) (q (w 0x1e0442e878892d7 0x21743b049bd8f06 0x26f422b875f0ece 0x1dfc22b875c937b) (w 0xfdc11f89bc949f 0x4c22383f31322 0x254068894d11f2 0x2634596847b0c5a))) (q (q (w 0x241a47cc0a9149e 0x23e4097804b132a 0x2a446782bf11fa 0x23e623d862d012a) (w 0x23f652b83ab12e5 0x18b404a805712d5 0x3f4131853a80af 0x23244eb89790956)) (q (w 0x16dc2dc88db0fb2 0x8fc15581c50b66 0x29fc4c880e5044a 0x15444248a9b01c2) (w 0x25447e8a4f131a 0x2cb44a580a90c5a 0x2a5c08b405780ae 0x2a9c4bb81db04ca)))) (q (q (q (w 0x2a6c4b580570c3a 0x2a447c89751092 0x25aa02bc62d012a 0x261c02688fd13c6) (w 0x2a423d80570922 0x193202bc62d012a 0x115c3b0464d858a 0x6453748f98f06)) (q (w 0x3944ca823f118e 0x2a6c070896b1322 0x2a44c6862d012a 0x142c4bb816c920f) (w 0x2b2c4ca8225088e 0x241c58c80110026 0x193447c82bf01a2 0x2a43168095119e))) (q (q (w 0x12c4ca896a82db 0x1934527816d025e 0x18b404a80a9119e 0x12c4b5416d80ae) (w 0x44c24789e315ca 0x15c0b6848b0922 0x2a3426b84d082db 0x99415585b91192)) (q (w 0x29d4112894b044e 0x25ac53f80e510f2 0x23e442480e1165a 0x23f44ba898d149e) (w 0x154402b816d08fa 0x15e31680950152 0x29e20b6c4570d05 0x240a326c26308ae)))))))) (q (q (q (q (q (q (w 0xc2c50748dd91ba 0xeac1768135012a 0x234405484e5080a 0x1aea02bc62d00ae) (w 0x1d92054c55115a6 0x11643ae869f040a 0x2a445b88e28617 0x1014425834a8153)) (q (w 0x192441582a489cb 0x186c3e685bd0c5e 0x12ac11f898a8c5b 0xe844aa484b8aa2) (w 0x24ba483c37f110e 0xe344fe492f89b2 0x17c45318539059a 0x197c3e688db0fb2))) (q (q (w 0x197e25584710cb2 0x25561cf89830865 0x2bfc3ce865f1429 0x1e543cc87910f42) (w 0x197c2a3496b8f1a 0x13643cc8aff0f3a 0x8fc054465f8f42 0x3b42ea40a98aa2)) (q (w 0x12ac11f884b0a76 0x14ec0e085d492e7 0x25ce255823f12e6 0x11c42a783410ff5) (w 0xd063cc879115fe 0x1e8457f84d9142d 0x1a7a2a7c4ab0f22 0x11643b247fb88b2)))) (q (q (q (w 0x24a24bcc77712eb 0x1f34255849912b6 0x256e2db87d90b66 0x22324c1c3e70865) (w 0x145c43249d78506 0x1d9c3b2869f0d7e 0x3cc00084590ec6 0x21962a880e501ee)) (q (w 0x219400083fd12e9 0x1fee07b80010ff6 0x219639484570e59 0x25d63c484570ecd) (w 0xc7a4a1c9431451 0x166c30685d308ea 0x22544ab8445153e 0x147c465889d1192))) (q (q (w 0x16cc2da85b90966 0x1f7c517885b111a 0x8fc1fe82830382 0x3e434f86bf1342) (w 0x154407280f701e6 0x1d644d28997082a 0x1d9c338899f0e7e 0x11fc409431f88b2)) (q (w 0xddc341459b87ce 0x115c37d45d388ae 0x5b433f485b8dee 0x1afc22b86c282db) (w 0x1fd62a887f4912b 0x128a4fdc55113f5 0x23842a444a38232 0xe3428248e18aa2))))) (q (q (q (q (w 0x25c429e89610c92 0xe34481450587ee 0x1f42d983f111b6 0x11b407289fb054e) (w 0x15440e882770a0a 0x2732282c2310a2e 0x237430a40d781ae 0x25c246ec23103a2)) (q (w 0x153c3ca49fb8642 0x48449b454f8f1a 0x70446e49fd8462 0x28a61918970942f) (w 0x295e204879d0595 0x199c1a5897b05c5 0x6dc31684968ccf 0x8c425585510242))) (q (q (w 0x1b242c587aa94c3 0xddc4ff458b8f4e 0x1c4438e86790e1a 0x2232531c71f0e4a) (w 0x3942a88b090c0e 0xec2674a6f81e6 0x1a3c384873b0f6e 0x133e3b287bf0f62)) (q (w 0x15444ba864d13ad 0x15342e9882893af 0x3a4517482989ee 0x1ed435687b90c0e) (w 0x2a9e05d8b4094f3 0x2b4e45b82830e7a 0x16e41bb81c1109d 0x223415382630baa)))) (q (q (q (w 0x3ac339484f8aa2 0x213c57ec0e915cb 0x2c962a88a7915a6 0x114c07689ff0d75) (w 0x1a4c36583770122 0x1b3436986bf0cea 0x2cd6176849e9663 0x114c4fb8b378952)) (q (w 0x1f644c589730122 0xddc0e086b3113a 0x17541de85b50b6e 0x11fc44682a704c6) (w 0xfdc2058b3114f2 0x2b4c5928afd0aa2 0x25ce20583f71662 0x2dc06e83e912d9))) (q (q (w 0x250c2a743e992e6 0x1d6c34283e706ee 0xfa44b889cd0f2a 0x162a1f4c47f07ee) (w 0x1f64494853f166e 0x25b62a882a70b6e 0xfa44b9c0911455 0x38402584ce87d3)) (q (w 0x133e048845312e6 0x2ec05b82410a59 0xfa41d288c50196 0x3a44eb4241899e) (w 0x133e4b9816c87d3 0x27de32985bd14b2 0x26441fb864d0a7a 0x442524a2b8816)))))) (q (q (q (q (q (w 0x2bf604882ed01c2 0x2cc63ec853f0952 0x29644de85b7149e 0x11a41fb816d0382) (w 0x25cc47c840b1322 0x11a44848241131a 0x906205805700c6 0x134c1a681850065)) (q (w 0x1a4c3fa86ba8067 0x11f21a6c6d3076a 0xa9c4b685b71662 0x15441a68ad314f2) (w 0x1a4a1a6c40b07ee 0x135c592867501da 0x169c05b83250066 0x2ec05b834d12e6))) (q (q (w 0xfdc4b085a7074a 0x2454398434d8816 0x2442298653014e 0x26ac0a8853d1682) (w 0x44c0388ae91602 0x454245810f0922 0x15cc1fb834d12e2 0x11a402b80630816)) (q (w 0x1b440748932869b 0x2ec05b87bb0e76 0x25842d383a5014e 0x18c1a68a570d62) (w 0x101420580570ae6 0x2bf452742418482 0xfdc29f89290952 0x263c2058991046a)))) (q (q (q (w 0x23e44fb898d00ae 0x26344c8823508d2 0x102c02b8241131e 0xd3622b87808483) (w 0x114e47c867109b2 0x1d7a120c45d0481 0x8c4031434d869a 0xef442744d380ae)) (q (w 0x3942a88283111a 0x146c3ff491581f2 0x12cc29e851909ee 0x262c3ec88c9096a) (w 0x29641bb85b70b72 0x1e7c34887670382 0x1ef43d986ef0ea6 0x3942a88a6f122a))) (q (q (w 0xbb4409451981f2 0x179452084710f4a 0x245c47083390aee 0x1d343c987ad1612) (w 0x10541e787950f6a 0x29043d7433988fe 0x15e42f284d908e6 0x14c4255857711c2)) (q (w 0x2c1c2794577890a 0xef629d83bd0a2e 0x137c2bbc74b0aed 0xef429888e109b2) (w 0x22743ec88c90672 0x16d42db85b911b6 0x15444e782830b66 0x185a19cc415079e))))) (q (q (q (q (w 0x4642e281090392 0x13dc25084db09ba 0x23242548ae1096a 0x16cc2dc898b0b3a) (w 0x1d9c0e08a5906ee 0x1d4c3cf87b90d22 0xce43de87b30dde 0x154428c83ff0802)) (q (w 0xce623f80f901ca 0x1364141851711c1 0x1acc35686af09bb 0x3dc07283390d56) (w 0x14661bb81f08673 0x1a4c36581c114b2 0x1b3436986bf0cea 0x34e06984348b3b))) (q (q (w 0x167419c83a5136a 0x18c07980f701f2 0x904269805708da 0x1f4c21680dc8673) (w 0x39407486a70112 0x1c41418aff11c6 0x122c24887a10d8e 0x112c224844d0596)) (q (w 0x134c2a883390876 0xf2c4af43398482 0x22407b80a108da 0x1e7402b82270ae6) (w 0x273c0e085188143 0x3e43db86d10d1e 0x154423680e501e6 0x1ec43df80a112fa)))) (w 0x90419c87650f3a 0x169c47484348673 0x1ed428287370176 0x3cb8f2a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(2,1769950939722170378),(15,95663820357678),(16,7711639835105849180297),(17,1914089222441812010),(22,386577386038278515699307387713842374189073),(23,703177750965524787600633831443),(25,584378731052106103084595511440),(26,66498447071048940483936400),(33,37783101309056862575353898),(43,1499231),(47,12282355866),(49,1490998),(53,133603213631654),(55,12416557119),(56,1099011914909573335),(59,14630510679),(60,66498742218954119836795020),(79,12416393279),(80,542283027134292560758067421241),(84,3772914461354864234992746438590489),(85,13651113095330943262770),(100,133605361385687),(101,8412701705241055789210),(102,8634058125026035843214),(104,133604085973038),(105,990912328638931095),(107,8634067138824709480654),(115,11437499272096421175318),(120,113809990795409),(122,1253521),(126,1657386792259280913),(127,1072111691360831840131811246127),(130,247607957310063223078939590666),(132,14905419600110310195234),(136,1094498968896454834),(142,63145347823023719496319548222385512474),(145,1324087980348211239),(146,1324114368627277863),(148,8458366497383650343857979038072858),(159,127243279689435022388150280),(162,127008761372879),(170,96218006110353),(175,247605539200129040543652315146),(176,14698537165),(177,10994736881380184383498),(179,6863017558368784269427),(180,1751956333227474983),(182,981897978128883728),(185,376371252812591740726368665632),(190,2329668603827925542803029412029136331589442111276283396130),(192,1026919682966642856),(195,1058470170803519662),(199,1094503917571088550),(200,100616052613262),(201,1286298),(217,13577348635934796931113),(231,93694038682141518159069203),(233,2698708711536721236380521573042390238463524890),(234,423370803787333661),(235,4125806661722910743014263376384913609589063714),(236,2312442300355490579888528234397714),(243,102816082534545),(248,11843372707404541722672),(251,126034796609696959604080660),(253,103915862720668),(254,14429659278),(255,164715443024510485059145055278119631659025),(258,299615645461923308780518637593),(259,10884029392041627942946),(268,12416606375),(270,11585073225236054728730),(272,824256598410469415),(288,8006855316272865411167),(290,14429921343),(292,810743601982406719),(293,8670996655768945770638),(297,3652689537967054798858),(298,134156727894067),(300,1414163272303001642),(301,1414163272303001626),(302,1414163272302936090),(303,423370803921633306),(304,1040451374918820039),(305,1089984367642452046),(316,11585118260682304167978),(317,111838699131638170830815314),(322,4243174508307478405146),(323,4612194976866287083552),(324,113810661974158),(328,28715198197040638696038417),(329,34760011924706101771681818),(331,133602676686911),(332,846817485871673477529476980806),(333,1058466323251216591),(350,11806479219253901197359),(359,2535600817311215543840439949131810),(360,247607957310063223079140941863),(361,3948026603128125538351),(363,549957784193497929607120731413282958934050),(364,1089990971021205705),(365,8966176092744169619654),(366,91276187042908412123127846),(369,129207784677578),(370,8375664079363223412878),(384,127008761258150),(385,11806479223652149010464),(386,1094495120404390089),(388,7711671379547378729110),(389,569514683359304237254332252192),(393,128107870232736),(394,14315123789751940145186),(399,579420623517691055749278195799),(409,10335035415),(412,70730241089748374423928927),(414,128657693171867),(415,129207784546474),(416,40213893523380369419058556848378273880),(421,133605831114962),(422,1053962173397418079),(424,11806425148020893351977),(425,2214813719),(426,1094498966547349654),(427,109414243783225349371682914),(429,287236849568908836341021352023),(435,13577366650333038239821),(446,1040432681274704047),(448,36574175471425635465281592),(451,125358554357905),(452,11812593815),(455,247615514129579597174357114890),(456,4237577169922119083631047376055497164075794466),(459,111829881547431942942285874),(461,1040455771153162409),(462,931043344219167655751412285492),(471,1053956124741918895),(472,32340979549718945017839630),(473,247616723276773655335487995922),(474,1089956879851757596),(478,511845829245820097466151720729152194412600),(480,100066027577372),(482,1026941125993791638),(484,13355974798),(485,2698710071005323346446952118393101099004059703),(486,133603213639863),(488,68915671633582329186009230),(489,2150183021712667094620374800023562),(494,309521584070567438007627341874),(496,12618090910408166268950),(500,4908882928204976918504677908389913),(503,133605830910135),(513,11806461172968749006865),(515,1026938926232289433),(518,100949475365900790123339790),(523,1540348726613663766),(524,127007485984943),(525,15503917271),(526,1058448728716075162),(527,11806461176816637050897),(528,1089973376687325334),(529,118211460325577),(533,133056410632375),(535,121506236194840),(540,120410617364555),(547,118210788794518),(551,1040455770481934478),(552,13872991999196440461368),(553,8634058124472924086367),(554,827014676888993628745944915982),(557,1765463286772056142),(569,194620672491619),(570,194621209362531),(571,194621209395299),(573,15705358563),(574,16242229475),(575,16242262243),(590,8670987640872774353070),(593,1044962122311188519),(600,14631485535),(603,297137347494716228791800496162),(604,15638003880),(612,13355925646),(615,8043748803317685018640),(617,8120950841),(618,13577312602188029493265),(622,2535600816706752625038569819602973),(625,2515288693821595256373964144181282),(626,8966135553199959629975),(627,833266548525547670),(628,15906472108),(631,927827293534535741),(642,2620647934904192379174597362920194989604954167),(644,2535581007851665260734022372622370),(654,37783101295536165739692064),(659,13724918087124272185396),(660,108202661326189092844003375),(661,8670811983992618975386),(662,14429716622),(663,16443408564),(665,113811198918822),(666,123617129618052973334986786),(674,1053941280395296874),(679,73148646198865377637367888),(681,28991799358),(682,1751936541212688394),(683,423369154452783121),(684,14315123789751604543522),(685,963869287847886934),(686,1823994135250616330),(687,1842008533760098314),(688,15089887040847405711394),(689,1914160141344309296),(690,11806479191216354689056),(691,3023169),(692,3547451),(693,2535581007247571375893920432644156),(694,3514653),(695,3547421),(696,14499591230488700059682),(697,12215058489),(698,14499591248083033849922),(699,1246997098132935810436471631060156605172000196742339624050788441456672),(700,3187043),(701,133606032556210),(702,3186983),(704,3468402267056396288026),(705,3186987),(706,3219795),(707,95667712679960),(708,1040455771086053542),(709,4908912623654347053973608598011936),(710,7708226811039945284971416212938800),(712,3468267134875634810894),(713,2089320948200596116642836349575182),(714,3547439),(715,122105197386626057571155993),(716,98967590600828),(717,599233709697994210938191503560),(718,579418203821336899367240925212),(719,128649974456375),(720,3449143),(722,309521584107542002496432750654),(723,129207314784410),(724,423371354281492506),(725,4169387533112218869792),(727,1441220604195110944),(728,14020088508102268911645),(734,3547457),(735,4280162592940142247998),(736,118209849516192),(737,3800452647788931833870),(738,14942313105852063088706),(739,125359158263965),(740,8633923006042299809964),(741,15052993570294320398402),(742,1878064824006098994),(743,460560847296346835834538033178),(744,2914855805465093472273),(745,8043428996612488831055),(746,1089950282781990928),(747,95668316520464),(748,2941275),(749,100617260548239),(750,3514703),(751,1508738864276439072),(752,100065222270992),(753,53199082463666751791022216),(755,12282232974),(756,96720780832565599482011680),(757,133605830893746),(758,1053962173465280687),(759,3449175),(760,13208413754460270772294),(761,15237573616967099367498),(762,1532061),(763,73450729890642175456633005),(764,11806195462790361382941),(767,3514715),(769,1044962122311065775),(770,122408203798455938494070850),(771,10469900349),(772,13960339616),(773,1053944579802652841),(776,12282306713),(778,1441220604195176496),(779,1396182408629731366),(780,6491118844266153455190125421264910),(782,12349530287),(783,37783101309053563100954672),(784,3416427),(786,534854176828936409132123234454),(787,11806618802804601774112),(788,1053944579064004651),(789,1058448728514674830),(790,888878731603387024313650970672),(792,2434178864865653283477311055216692),(794,4464621024276342235168),(795,102816485294234),(797,2213825487468602064910),(798,828762946816860199),(799,3449203),(801,108202698242195238399959087),(803,1053945129088696474),(806,8929206029652008542303),(807,2535600816102142132265419658395682),(810,1094478076094898330),(811,37783101309054662612598832),(813,13651153631026661310546),(814,133605831155925),(815,73148461663806873517482076),(818,931000429492393648415188647990),(819,8966176091094768132296),(820,423372453860278304),(821,37783101309060161110409278),(822,37783101295544413486030865),(823,13208332681419566997542),(824,1053955570891857998),(874,113261912113209),(875,1058449279075868826),(879,819754099772031033),(894,282280555164959807612756787240),(907,1053944579131490446),(917,963872585039945786),(950,2213825487468333629454),(956,111829881506892948957519927),(992,28454928443),(993,95667176218673),(994,196819561537571),(995,1914087023150121030),(996,1860096054491144290),(997,10537353358),(998,3383655),(999,257522661627055268493342933030),(1000,1364647868610920486),(1001,118761685926041),(1002,423372453860212768),(1003,1657386792527724561),(1004,3449209),(1005,127005942538393),(1006,3088753),(1007,11806425166162566578193),(1008,1094503917638443206),(1009,3383599),(1010,12215238719),(1011,13872496542763753201752),(1012,14497276102),(1013,28723363902),(1014,27716730939),(1015,27716730942),(1016,4464580491881910616120),(1017,36573843357957120254591001),(1018,309521584107460926705003397145),(1019,1261721),(1020,101167351988377),(1021,1089988771393577055),(1022,125358554341578),(1024,4464634535077439062072),(1025,12550643854),(1026,3481959),(1027,34760565381074805980643366),(1028,36574286196931022201487422),(1029,14942272563558670942235),(1030,13872987473606244515896),(1031,1053944575439527979),(1032,1053944574902657067),(1033,1040456873416392902),(1034,1094495670428688586),(1035,118761685909711),(1036,1026940026280878283),(1037,8412692695292820635790),(1038,3023183),(1039,34155991750262405615443985),(1040,36574175471425634928410672),(1041,1360113478899384334),(1042,91277699689437103546294314),(1043,837748699420827695),(1044,4237642519590567436391828755464481756949119005),(1045,7627097172625338603273428251639856),(1046,1441214006924009504),(1047,3468267139824309649430),(1048,85769423659067),(1049,114363102445743),(1050,8634058125577939419334),(1051,113811266068646),(1052,12483739711),(1053,13577844094016550699056),(1054,11142315338119512449038),(1055,12483674175),(1056,111225640025567413313937456),(1057,127558852591791),(1058,113812742217870),(1059,10067517582),(1060,118209782169742),(1061,299615645461923304932227940377),(1062,9003105606939157643476),(1063,329427561721326492787760824824226208219168),(1064,113813010702478),(1065,931004058041005668197806841912),(1066,118211527385238),(1067,299615645461936815731579936785),(1068,127008761307311),(1069,981897980142149678),(1070,309521583996834513706558095408),(1071,47151612112084411655389210),(1072,8523422700980246069390),(1073,34760122461037210118594582),(1074,981897980947456058),(1075,1035889492785487943),(1076,113811198836890),(1077,810742502202146832),(1078,1441184870067208224),(1079,3481935),(1080,1544801199621603384),(1081,1058470171944542412),(1082,3383643),(1083,3416379),(1084,8670987648019868377263),(1085,1026942225773895887),(1086,1040449725382910154),(1087,28186492990),(1088,129207314784443),(1089,3481903),(1090,255044362147287244147764895758),(1091,125358554357967),(1092,113647550457459571793002552),(1093,15503851727),(1094,36574286084318489246892064),(1095,2629943),(1096,45942686296976130216034326),(1097,7674741838959682371724),(1098,981897978934190108),(1099,8670987648569691291822),(1100,1094477526070509711),(1101,1040432131183337622),(1102,3416445),(1103,113811266068650),(1104,16309330098),(1105,120409073827982),(1106,1062978718233223343),(1107,113811198787734),(1108,1094504467595583658),(1109,968389380955103382),(1110,127558852591655),(1111,3416411),(1112,127008761110703),(1113,1896072624640409638),(1114,1032477053826637493076628840473),(1115,10469482555),(1116,4612109390880442679325),(1117,1035930179346415677),(1118,95667981099054),(1119,128653330300989),(1120,13208413754460270542886),(1121,116560246309013),(1122,16309330130),(1123,36574175471422334782791712),(1124,3481969),(1125,3383659),(1126,563001634427633696),(1127,1094500068206674070),(1128,127008023134391),(1129,102815075901590),(1130,8634058125027579388046),(1131,544987235649716256),(1132,73148498133946209327890488),(1133,3383667),(1134,37783396492982040505278512),(1135,1053962723422486682),(1136,37783211994023252910866464),(1137,37783211921947516931080224),(1138,8486484158686758821927),(1139,927840490828922958),(1141,103366643761203),(1142,1094503917571113162),(1143,102816753819802),(1144,37783396497499936803749944),(1145,37783396497499936804012088),(1146,120409073909902),(1147,28714202090876157072506906),(1148,119860592771167),(1149,27918057534),(1150,1089990971021189270),(1151,3416435),(1152,114363102060686),(1153,13651153631026661179442),(1154,118761685516438),(1155,8966144558749409992854),(1156,10201014327),(1157,118761685827751),(1158,37782437010074333683646490),(1159,1053944575707963435),(1160,28714202072861757489225750),(1161,120960977617083),(1162,329432215276920174250119540114106133970973),(1163,14020088512500852293692),(1164,13208332681418425950255),(1165,127006881423399),(1166,13892845718),(1167,31435871654542306642878486),(1168,1058466322848465038),(1169,309521584070567438007828676663),(1170,11806461176817576706080),(1171,28714165179373609868795926),(1172,13872496541113814548536),(1173,1049452525919731854),(1174,118209782218815),(1175,309521583996834513704410538016),(1176,145657470096019569166547312004427082432546),(1177,284754923200821343185275166746),(1178,13651108582383788974135),(1179,28714054498908068703895574),(1180,3481963),(1181,1089980523714371734),(1182,103915594293390),(1183,896341737088615979290546528272),(1184,32644945066126123295170586),(1185,127008761389254),(1186,69823878775441777262977166),(1187,927808051544481870),(1188,1693481561116835896),(1189,11678122033),(1190,9664077871),(1191,14020088508102268911676),(1192,1044962122311327951),(1193,113812742348942),(1194,66499000725604620700360911),(1195,13577366650333239574576),(1196,3449191),(1197,794822490518586642600475164710),(1198,563001634427650090),(1200,129207314825421),(1201,111225787635561995961163824),(1202,14430126247),(1203,114363102478511),(1204,14026981518),(1205,8929278100447434563676),(1207,99517681959056),(1208,125358889951436),(1209,14429716625),(1210,119860592869471),(1211,12416557208),(1212,117661569581151),(1213,1026942225236975816),(1214,125359158419656),(1215,113643639274792352479641625),(1216,14832320654),(1217,8117553800062038524103),(1218,113813011087535),(1219,125908712800351),(1220,423371354281426970),(1221,34155991687202664580775968),(1222,119860592836703),(1223,981897980679020598),(1224,981897978665754648),(1225,1042418959786412277014991396902),(1226,1094477526070509718),(1227,119861130412127),(1228,125908444364895),(1229,1094477526070542490),(1230,1094498968359354550),(1231,1053959974374162527),(1232,963883579619401744),(1233,963883581632667694),(1234,117661569515615),(1235,6899906536318566621334),(1236,56524034363536096271450254),(1237,1089970077414260850),(1238,8486430115490425069607),(1239,15089999657227509891106),(1240,120409074057386),(1241,10335953038),(1242,1094495120471548054),(1243,11745362070),(1244,1094498968963555482),(1245,8966135553749580988598),(1247,1094498968359362743),(1248,133056142303399),(1249,37783396492988639521259576),(1250,10738647067),(1251,15089945614031377539106),(1252,37783101309053011734274065),(1253,1099011915513651410),(1254,8634067138824709456076),(1255,11806479191216153165853),(1256,120409141239986),(1257,13208413748962376736809),(1258,7505387856700126030729720984199195),(1259,4908882928204976918504677908414493),(1260,13356005721448725102666),(1261,1058460275534569670),(1262,96217536315537),(1263,1657391190910009385),(1264,70730683825120790760251596),(1265,1099011914909311159),(1266,113812004118673),(1267,28454928446),(1268,1396146674501828630),(1269,12765628834750780792858),(1270,37783396492988639789695036),(1271,4612208495364099768382),(1272,118211594076303),(1273,11806479223655571611689),(1274,1058471270986408136),(1276,133604757094517),(1277,8412701705241391390923),(1278,299612622852046201602590375958),(1279,37783101309046964621672465),(1280,810742502202245148),(1281,819754099772031039),(1282,10335993889),(1283,3514711),(1284,13355924648406880313355),(1285,127558852665510),(1286,13960339658),(1287,15503655095),(1288,100066027626524),(1289,12282232977),(1290,114852565094406983399596124),(1291,309521584070648500052342267921),(1292,1040432681274695830),(1293,3547447),(1294,10067492897),(1295,14497276114),(1296,1094503917369909463),(1297,8966176092744169717970),(1298,896331460222980056011221336171),(1299,133055538471123),(1300,8670996654669971448011),(1301,40213568975118265632931110535373250616),(1302,114363102470286),(1303,309521584070535899066608844832),(1304,73450951463264433928257740),(1305,1094504467595583690),(1306,972895730301067417),(1307,11745362073),(1308,8707921672962785788108),(1309,8412557569709665771688),(1310,120960977617053),(1311,927820696128970767),(1313,1022640630961644136171813126228),(1314,8929151952371149299727),(1315,15503999119),(1316,1630361895557636173),(1317,120409073909910),(1318,127008090284182),(1319,1035947774887903327),(1320,1855517135095595040),(1321,118209782366271),(1322,1441184319573041169),(1323,977399330868134008),(1324,11806425166162566520849),(1325,13893034144),(1326,1089990971021115542),(1327,11142342361366476963878),(1328,309521583996816496559739297839),(1329,70729761343783770968735776),(1330,12322906976431257542726),(1331,111829918476942290041921591),(1332,3468267135425726201894),(1333,11437499272096421175334),(1334,125908511481958),(1335,73145952483273933484392504),(1336,127008760971415),(1337,12282183822),(1338,12349530278),(1339,13892845721),(1341,11812593834),(1342,247606446115881703097323814922),(1343,8929192508411927126171),(1344,981834202763419673),(1345,133055739748507),(1346,8043618171438351753274),(1347,1094503917571063974),(1348,1094503917638443174),(1349,102816753819818),(1350,13577348635934797389872),(1351,127008760971335),(1352,837765749569536142),(1353,1491007),(1354,842269349196808334),(1355,833262149740863630),(1356,11812593830),(1357,10268885134),(1358,12282175630),(1359,122407908650548009959440401),(1360,8486484108109022879815),(1361,6937153602757642903437406078885910),(1362,6899906538516851638414),(1363,14698373280),(1364,14429839520),(1365,1058448728514551950),(1366,127005405601934),(1367,13577348635934797389871),(1368,827013467077969007503118884911),(1369,990912328639144093),(1370,8929260026118024339561),(1371,1058466322915647630),(1372,684613671330717783),(1373,837753099548024890),(1374,963870386016690230),(1375,8486466127797655748697),(1376,108863933505672),(1377,117112015798416),(1378,684613671666475032),(1379,118209782341695),(1380,133605830852786),(1381,14430126223),(1382,1089973376687399062),(1383,1058466322848276625),(1384,37783211921947516662448157),(1385,986376289793843229),(1386,11208491150),(1387,13208386729564038815782),(1388,981886984086847638),(1389,1035941172315086919),(1390,127008760987814),(1391,2454451367623817491130021256298518),(1392,126452159619177),(1393,100616052621465),(1394,684626310412345368),(1395,11745280145),(1397,1089997561312190569),(1398,1053968764226060393),(1399,101167352135855),(1400,11677859903),(1401,842273746370928793),(1402,13355924648408021327914),(1403,2535548813854562320350263904632866),(1404,1094498966815842487),(1405,13651113095330339184727),(1407,16242221173),(1408,1089970077414260853),(1409,124806650757288),(1410,8412557571359201657000),(1412,133049028092016),(1413,4103501831972760588003893858323376422833782818),(1414,13872496542763753201720),(1415,129205167063215),(1416,6973639401789924311054),(1417,109413756493990),(1418,11812593809),(1419,2292159898610742275262896285294626),(1420,12349530255),(1421,1657454966879428712),(1422,511805285337479961771746383858466466177058),(1423,69823878640316744065187990),(1424,118209849516198),(1425,129207314809039),(1427,4192710258614144095408718211193115768867061794),(1428,6937183316948720518830955654995990),(1429,1040449723772100783),(1430,1499281),(1431,10537320590),(1433,102266259095598),(1434,127558852821207),(1436,1035926881885814886),(1438,1035927977906790439),(1439,11745444006),(1440,1310874),(1441,11806425148020893278240),(1443,777516413555760094553181634604),(1445,11806970107764993884208),(1446,309519165923775795572653817873),(1449,12282355769),(1450,129207784399023),(1455,12550668445),(1463,114359947468889),(1465,133605830336563),(1468,12282380454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c413180fd0ba9 0x3e4072884f11c2 0xce1928032885b 0x214a069c0d307e1) (w 0x43c089848d166a 0xcc16581150916 0x1f64464842d09ae 0xa0c4e785b70b72)) (q (w 0x3cc07284d30aa2 0x11b4069839f01f2 0xce402b80630796 0x2ec35d43cb8482) (w 0x1b3c16585050b4e 0x15c03183cb0d8e 0x11b4069839f01e6 0x1cf21e5c2410672))) (q (q (w 0x169c05380bb1266 0x1e843de86d30596 0x15c03184d30796 0x34c1cf80f301ca) (w 0xe94120833908da 0xf2e120846d01a6 0x3ac35380f50d09 0x2bfc14188e301d2)) (q (w 0xb2c2a887a10d8e 0x112c224844d0192 0x90426983cb0876 0x16e42b180328797) (w 0x273c0e083770596 0x1edc368868f073e 0x39407980f901a6 0x2843ce855108da)))) (q (q (q (w 0x1d943ce897d0f7e 0xce12083390796 0x1e1428481c91169 0x110425a87430dc2) (w 0x152c29d83ff0802 0x2274141864d13ae 0x273c2db87d90b6a 0x15c4c782310aa2)) (q (w 0x11e412a40a192ea 0x293c29781f701a7 0x193c25581e900ea 0x15043a186e10a76) (w 0x25d44c684410886 0x4645448a4e80eb 0x11dc25c813f13a6 0x14243068137003a))) (q (q (w 0x14fc3368401153e 0x8c439f86dd0c9e 0x1f640e08057131e 0x114c47c84d9090e) (w 0x2634290851f09f6 0x1d0c370864e826f 0x148409b845701fa 0x4de47c898d0a3e)) (q (w 0x12ac1628a31149d 0x4dc2a5853b00ea 0x20a426b84530142 0x1f3444e87d91192) (w 0x16cc2da85b70b72 0x5b414189cf0382 0x3e447c88951322 0x11b407280f301ee))))) (q (q (q (q (w 0x15c4c782310aa2 0xcc1208975131a 0x34404489dc80eb 0x3ac0db899102da) (w 0x16f44e782a501d2 0x1544141894f0cc6 0x2244ee885a8143 0xa944c8816d036e)) (q (w 0x238c2de80e901d6 0x2844a7864d0cc6 0x8c42a8834d11f2 0x10ec4c68057131e) (w 0x1d42e388950506 0x286019898712ea 0x229409bc0bd1681 0x298416580d10692))) (q (q (w 0x287c52783a112f6 0x199c47c846f08f2 0x263402b898f08c6 0x1d42e3824112ea) (w 0x2860508033130e 0x2243e98a8301b9 0x39407489910393 0xa0c050864d11c6)) (q (w 0x1d421d85c7112a 0x261c4c6823112ea 0x15441208033131e 0xe8c4e6403380ae) (w 0x7041024075858a 0xc7c34f89a10143 0x269407280f701f2 0x22dc1d841e988b2)))) (q (q (q (w 0x268c4a587290072 0x29c05d80b701c2 0x2d0407a8085146e 0x267c0f4846d0826) (w 0x11644cb899912fa 0x25f403a80330002 0x81601989971332 0x2444185851501a5)) (q (w 0x2041fe81c1111a 0x1afc34f89a10506 0x39407980f701f2 0x34e11884590aa2) (w 0x3ac46384790eb9 0x28dc4d089a3093a 0x169c19280bb01ea 0x265c4cc82cb0826))) (q (q (w 0x249c394424187ee 0x1a7c05d81c50102 0x103c1e384350a22 0x26644be82410746) (w 0x9061188459132e 0x1afc12ac0b71681 0x1164069846d0482 0x8140008063134a)) (q (w 0x265c4cc897d00ae 0x11643b342058066 0x25e410282418002 0xff434f42058066) (w 0x39407b888d063f 0x2ec134826f1682 0x248c1ee8729038a 0x8c43b182630ece)))))) (q (q (q (q (q (w 0x814000806308b2 0x1544019899712f2 0x2724343403380ae 0x3a40768674840b) (w 0x27f403e895a84c7 0x3dc2b989ce8673 0xd2602b855101ca 0x2c243d789c90f09)) (q (w 0xf1e1da85170baa 0x1b2426c84ab11e5 0x238c14186070d96 0x20ca1e5c551078e) (w 0x7fc34243dd85d2 0x39407b80f90d4e 0x81436441ff8902 0x20b2102c77f0f56))) (q (q (w 0x18c090894d0672 0x11041e5433980ae 0x1b343dc87830797 0x16f43ef867487ff) (w 0x14ec47886530506 0x16ca1e3c4d9078e 0x11c452c88330f92 0x1ef435986910e16)) (q (w 0x8142558339078e 0xf2c3c0420587fe 0x81610286cb0f66 0x1b4434789c90f6d) (w 0xce63c387bf0f62 0xf1e0198469102d 0x222c23d84e51239 0xf2e1e38033102e)))) (q (q (q (w 0x18c11882630409 0xcf41b543ff80ae 0xffc19c433d81be 0x10bc19e8909008e) (w 0x18c23685c70392 0xcc0a283c700ae 0x1a4a0e4c3cb08fe 0xffc102833995ca)) (q (w 0x14fc55a8b08840b 0x3b435643ff8a7a 0x217435444138d16 0x19da225c6ab0d66) (w 0x112c52c8687127e 0x81415585f50826 0x206a102c5511296 0x112e20280e107d6))) (q (q (w 0x19242de88cb0409 0x11fc0a283ff0ca6 0x81602b80631212 0x1ea438480ed1109) (w 0x11c10286b10d1e 0xf74484844b0072 0x5140e483f70816 0x18c01983cb08fe)) (q (w 0x23120e4c3c700ae 0xd02102c81707ce 0x20d4102896b16de 0x1e84536879513c2) (w 0xf1c0e482c70f3a 0x2b4433a41c98066 0x8162a885d50d22 0xfac44980f1006d))))) (q (q (q (q (w 0x3c607c804706da 0x205c2028a290ff9 0x29620e4c0330392 0x24a434286530b7a) (w 0x1a9c536879501e2 0x72408982c70f3a 0x205c1fb840b1212 0x3c6019805700c6)) (q (w 0x290a0e4c8170065 0x2bfc32483b708e2 0x214c32f83410f32 0x1b7c038854512a2) (w 0x29b43d0879510e6 0x44c163848d0f3a 0x454245810f0922 0x105422d858500ae))) (q (q (w 0xda21e3c3cf069e 0x25f40e489fb1306 0x3c601980f1078e 0x7600e811f027d) (w 0x35621b80d506d5 0x267209fc88b08f5 0x15c1d189b90176 0x2ec38b81d28393)) (q (w 0x5c00c80e3014e 0x724445804d06da 0xc9c19082cb027e 0x3cc07b80f901aa) (w 0x403b897d01ca 0xcc304803301e2 0xc86445803283a7 0x10c402684c906d9)))) (q (q (q (w 0x11c41ad436b918a 0xdac3cc8aff0682 0xc843c68a0d0956 0x1e843ca88730f22) (w 0x74c24582c70f3a 0xcc078800100ee 0x1d8c22b87848067 0x102417087e881e3)) (q (w 0x233a0e9c033132e 0xb8616182bf0122 0x14ec414801d059d 0x1f64464873f0dba) (w 0x16dc2dc85d3113a 0xa0c33681c10b6a 0x22544c8816d139e 0x39407980f701f2))) (q (q (w 0x12ac02b898f0aa2 0x23cc1718452803b 0xca4170864d08fa 0x12ac00e846d0876) (w 0x25d447c81d3149e 0x263426982ef057e 0x7601989970812 0x1dc01984230001)) (q (w 0x2cf449b401d803a 0x74e02b87230e12 0x1a3a170c1c10c3d 0x7044254205840a) (w 0xafc04883c485c7 0xc86019801d0586 0x26920f4c1e90001 0x15c000806301a6))))))) (q (q (q (q (q (q (w 0x116435f40d392f2 0x34c0f443298d82 0x1fec190824112f2 0x28dc4d140d38642) (w 0xa9407481b7085e 0x253c33185bd054e 0x2b4c03189a50462 0x154421d844d0652)) (q (w 0x267c120897900ae 0x7a6069801d0642 0x70449b88ad0615 0x116434f808101da) (w 0x1840c580368683 0x2d0401f80b700ba 0xbfc11883411342 0x18c4d28411061a))) (q (q (w 0xde23683130002 0xcc15f805703d2 0x34c1908979003a 0x1534327853e80bb) (w 0x16d42db889d0fb2 0x22344e7851f0a42 0x62e2a883fd01d2 0x24dc3ae8119031d)) (q (w 0xf5c1ec84770be2 0x17140df853f0c1a 0x153426f82cf0c9e 0x14843e6889d0fb2) (w 0x16cc2da85b70a3e 0xbbc2a889cf11c6 0x1d6411884bb09f6 0x63e22c86dd0e7e)))) (q (q (q (w 0x3ac0f4c0f51341 0x1b740c5842f031e 0x269422c82310e7e 0xca4569800100c6) (w 0xcc02b843b089a 0xc8412080d312f2 0x15c01b801d00ba 0x25e400e8033057e)) (q (w 0x1d8a01bc0d30642 0x10ba02ec77508b2 0x238c07480eb03d2 0x1134194828309a6) (w 0x145c00e85510876 0x10d2069c32112f2 0x248c39480bb0752 0x403184590462))) (q (q (w 0x15c01b805d01a6 0x25e400e80330582 0x1dba01bc3210482 0x28436440d38616) (w 0x39414186070d82 0x3cc141867501e6 0x7040b9418b81f2 0x5ce34887ab0f72)) (q (w 0x62c4888b731119 0x3942a8808107fa 0x63e02b80630002 0x24bc16f88330d2d) (w 0x63c35586ad0d52 0x3dc2b980e50642 0x354193813f00ae 0xcc00e84631116))))) (q (q (q (q (w 0x3940b9413f806e 0x74a0b9c0f901ee 0x2040e082df1066 0x4fc358868f0f6e) (w 0x394019888b02e6 0x407b857301f2 0xdc02b80630642 0x63e4458036827f)) (q (w 0x162c53780a10ba9 0x15441fe818b111a 0x28607c80f301ca 0x1a4a0c5c28311c1) (w 0x1aac35786ad09ba 0x3dc07980e50142 0x11c42f985b28143 0x1ea43d887b70692))) (q (q (w 0x5cc05087bb0da2 0xc44193813f031e 0x74000846301aa 0x15cc0798321006e) (w 0xcf2050c05701ee 0x2c8c0508037009a 0x206a00ec037003a 0xb0423682ff009a)) (q (w 0x28401b80330586 0x1164388401d803a 0x1a82019c0570e26 0x1fa201bc69f08b2) (w 0x3f434440a185d2 0x4fe2a88ad081ab 0x5ce00e837105c5 0x29620c7c45f0039)))) (q (q (q (w 0x24240e9c1c103e2 0x3dc07c899102da 0x15c4c7801d06e2 0x741b881d283d3) (w 0x5b44b9899683a7 0x15c4c7823503a6 0xd3447c81e9131a 0x111c00981fc83d3)) (q (w 0x7a44c881f18112 0x62a0f4c975132e 0x2444cb418b81d2 0x1ec40b987a2857f) (w 0x7044c58ae103a6 0x15cc00e83710aa2 0x7204bc057012e 0x25c405042cf88d6))) (q (q (w 0xb7e0f4801d06fe 0x1e54342823503a5 0x1e7438c87910f42 0x7a41c2805705be) (w 0x24448342df803a 0x102c05042e3803a 0x7a416f82e30d4e 0x25e076809685bf)) (q (w 0x10144b8854f14ad 0x5141bf837107ee 0xb7c050801d08fe 0x215a0f4c4b103d2) (w 0x1a4a16fc01d06e2 0x1f7c154822f0506 0x15444ab86390b7a 0xb8e0e0801d06e2)))))) (q (q (q (q (q (w 0xc141d2897d01ad 0x4fa177c1e9003a 0xe1c366868b01d6 0x7421d8449089a) (w 0xc16048890485ff 0x9bc30380b7019d 0xe1c1a38413145e 0xfdc205840512e2)) (q (w 0x8c458482ff060a 0x154438f87b70f6a 0x7a4177801d00ae 0x2a9c39840cf859e) (w 0x1ee43ca80ce85ff 0x1ebc4ff8738819f 0x110c2bb430b8d1a 0x245c25984df09b2))) (q (q (w 0x10541de8915085a 0x167414180e503d2 0xc3607c80f701e6 0xc343d882e30d1d) (w 0x741b88a630616 0x22742d988db01ca 0x23242db87d90b6a 0x15cc2ce83490b72)) (q (w 0x3e407b80f300ae 0x10dc19d832a8617 0x118418580bb061b 0x33c1e781e9003a) (w 0x1ebc0e986ae8617 0x70433d43138d1a 0x23242a4895704ee 0x14f43258651113a)))) (q (q (q (w 0x136400e83710a2e 0x1a3c0e986b08643 0xc8602b85730642 0x4fc0e985170f61) (w 0x98c2ce8313040a 0xbf4203842f0ae6 0x1124226897d070e 0x7402b843b0686)) (q (w 0x4fe17780cf03d2 0x1eec11881f10625 0x1a6a102c0570e42 0xc9e0e081d311ba) (w 0x62c5a080b70ce9 0x136428b83270ce6 0xc9e0f8805700c6 0x1c743448a170e69))) (q (q (w 0x134c0f4832700ae 0x7a4186801c864f 0xcee07589fe861b 0x1ec4347873b0da2) (w 0xc3405d80b7064e 0xe341cf8387040a 0x741b8813f01ae 0x33c177830b03d2)) (q (w 0x22442518096827f 0x2b4c203807d085e 0xbf442a869101d6 0x25f41c386d3060e) (w 0x11841a18449089a 0x15c39281e9003a 0x3ac1c38690840b 0x29c05b86d30b9e))))) (q (q (q (q (w 0x74406b830d073e 0x1ef40f4801d0e7a 0x81402b87250462 0xbbc09f87bf08fe) (w 0x2ec18640d7819e 0x33c0f4820501ae 0x33e09f82ef08fe 0xe2c06bc0f912e5)) (q (w 0x7406782c3058e 0x4fe43d801c819f 0xdfc165897112a9 0x7a409f801d0706) (w 0x144296413f819e 0x11c40ff82df0dfe 0x1c44d589510f1a 0x1c643c887950d0a))) (q (q (w 0x1244089848d0f3a 0x4fc08a848b021e 0x15c067834f070a 0x1c61e781e9003a) (w 0x2684067c28305c1 0x26641208387134a 0x1c41b88329133e 0x1134224801d0876)) (q (w 0x1e54165413f83d2 0x1e8406786c683ff 0xdc443d87910d0a 0x7fc1c2844d0876) (w 0x7a4224813f0706 0x1ca2067c01d0686 0xcec4d0413f9246 0x248c02e8075070e)))) (q (q (q (w 0x7a400e83710462 0x1c44cc899f0066 0x419484590e52 0x7a418680bb016e) (w 0x1c44d28979019e 0x27e203ac0710482 0x29bc44681c50746 0x2041fe82831222)) (q (w 0x3dc36686ad1212 0x7a42a880e501e6 0x1c7c3db80710ee6 0xdfc1c181ff00ae) (w 0x81603a801d0f72 0x34429980151239 0x741c1815102b6 0x131c23781c881a3))) (q (q (w 0x34412e85ad1272 0x2dc39b86cd04fa 0x10d418880a70176 0x8143d683a30866) (w 0xdfc1c181ff0f72 0x7403a81e9019e 0x15c118871e8393 0x248c47a873683ff)) (q (w 0x1340e487b503fe 0x1dcc0f487b9040a 0x15c38f87b700e2 0x248c39a41c980ea) (w 0x1d41c283130642 0x1c400081c9003a 0x3ac17141ff8462 0x2432102c6730d26)))))))) (q (q (q (q (q (q (q (w 0x74c131867b01a2 0x10d405380b7040a 0x34600e83850746 0xb2c34281d30d4d) (w 0xe0c1c2837f01a2 0x46450540d1803a 0x3b428e82910952 0x1cd435581c1012e)) (q (w 0x8c416780d10d12 0x72400e838506e2 0x406781e900ea 0x74c34c40d180e2) (w 0x15cc068871d0cf2 0x7403a838500ae 0x21454d40d18392 0x221c1d1843306ca))) (q (q (w 0x159c1524205803a 0x8c40e0827712ae 0x1c6400e83710aa2 0x8143c886850e62) (w 0x33c0f4805701a2 0x72400e8075070a 0x1ac448481d281a3 0x1ec4347820503a7)) (q (w 0x15c06887230f3a 0x1d41c280cf03d2 0xc4a068c1c9003a 0x7fc2b98abb1246) (w 0x72400e8075070a 0x7fe02b80710002 0xc4c55e83210e39 0x1c402b857303fe)))) (q (q (q (w 0x72400e8075070a 0x3dc53b40d181a2 0x346068807503ff 0x15c39181d30391) (w 0xe14068868f0f62 0x1d40ff801d00ea 0xbac48d898a81a3 0x70404b80ed0522)) (q (w 0x1a440e483710aa2 0x8d403a801d070a 0x1c9403880010f7e 0x344359805701a2) (w 0x37a038c07503fe 0x10dc1b2836312a6 0x33c0f480710176 0x293a038c01d00ea))) (q (q (w 0x4fa03ac0ed02e6 0x25e402e8459046a 0x25e01982410002 0x33e0b9841b149d) (w 0x265c074898d02da 0x34647c801d08ca 0x3441c383a1143d 0x261c00e889508ca)) (q (w 0x28cc03a40d1932e 0x20641c3834502da 0x1c400e840512e2 0x33a03ac997130e) (w 0x263403a899701da 0x3cc03ac8f9099e 0x240a067c99701a2 0x121c22288db0766))))) (q (q (q (q (w 0x2a42d9807f0802 0x273c43183e90316 0x1dc2a8889501d2 0x744326823512ea) (w 0x219402b898f01e2 0x23dc053807880ff 0xe2c07681c1068e 0x264400e816d1586)) (q (w 0xb644b980f311f2 0x7413b807f01e6 0x7444c6899712ea 0x63c4c880cf01e2) (w 0x1e64328057131e 0xc9446289710191 0x1fe0388815074a 0x269423c89290eb9))) (q (q (w 0x71428a87d90a1e 0x273c49387f50b6e 0x1164038855101d2 0xff401982350102) (w 0x2dc0c940a992f2 0x32405483288193 0x422c87290482 0xdc0c7807900fe)) (q (w 0x1e603c818f00fe 0x74232846b0609 0x1e603c80970153 0x1e603c80a9006d) (w 0x26444cb846b00e9 0x5cc0694075803a 0xbf407681c10fc2 0xb2c4d289a1060e)))) (q (q (q (w 0xdc4bc83a3070e 0x63c03f84351332 0x7403a80bb0b4e 0x23e203ac07100f2) (w 0x265c00e84671456 0xeac15f83f080ff 0x25cc5614097932e 0x8d403f846b012e)) (q (w 0x26444cb898f131a 0x15e03a801d00ae 0x1fe00e8461154d 0x5440b585d11345) (w 0x1d5448181c504da 0x22342d983fd11b6 0xca44d082830692 0x154407280f301f2))) (q (q (w 0x145c019823500e2 0x90402e8aa712f2 0x10d41c680a9006e 0x1d402b80bb00fe) (w 0x1194050403780f2 0x17601b8057803a 0x122c4fa83a30535 0x174000807710e6)) (q (w 0xdc1c1837f00e2 0x134071405d803a 0x1dc02b800080eb 0xbac4904057806e) (w 0x15c439847d009a 0xdc1bf807100ba 0x7c44cb401d803a 0xb443b64037803a)))))) (q (q (q (q (q (w 0xca4075885f0c76 0x268c01c80a7016e 0x1f0c4d08a9b01ba 0x3dc07a8085146e) (w 0x1cfc3ac8033003a 0x1164394824104ee 0xdc05489a50002 0x2ec04280dc8067)) (q (w 0x7407b80370066 0x7600e80f714ee 0x1aea019c2630671 0x1fba01bc69b01d2) (w 0x3c1f94057803a 0xa2c2b2405d8026 0x1de00e88cc80e3 0x1b0a03cc0a713d5))) (q (q (w 0x164203fc6a301d2 0x1a2204bc01d0242 0x3945a040a18382 0x33e00e856a8153) (w 0x346119811f0429 0x3f2069c31713b1 0x743f640f18956 0x5b60758682827f)) (q (w 0xaaa0b9c1b70549 0x743ea418b8ae6 0x64e23780d2831f 0x19a20e4c8cb0696) (w 0x15cc33441d3803a 0xfc01941e9803a 0x1d9a0f8c09101c2 0x1740fe41ff89de)))) (q (q (q (w 0x9061478b42840b 0x98e34381210cf1 0x9ac13481df1475 0x1d7c33884c283bf) (w 0x6b453d42918ece 0xafe11889928537 0x1c7a161c46f0fa1 0x21fa167c7a50242)) (q (w 0x7446b42d9803a 0xa6e14d82aa85bf 0xf7a170c01d0b01 0x7421342e3803a) (w 0xbf600e842485df 0xf92182c01d07c5 0x742144307803a 0xc3600e835c8617))) (q (q (w 0xd62189c01d06bd 0x741b04321803a 0xca600e88b8864f 0x20ba19cc01d1385) (w 0x74400433b803a 0xd0600e85a4867b 0x23ea1a1c01d0aa5 0x743f54345803a)) (q (w 0xd2600e89e6868f 0xa6212fc01d04bd 0x7400f4299803a 0xd3600e895c803f) (w 0x201a1acc01d0cd5 0x742df435b803a 0x75600e81d486bb 0x27ba1afc01d1011))))) (q (q (q (q (w 0x745994361803a 0xd9600e89ec86c7 0x2d321b5c01d0b51 0x743e04383803a) (w 0x10e00e8042870f 0xb4a08ec01d0239 0x7432b42d3803a 0xa1e00e82868717)) (q (w 0x29a2094c01d0251 0x742e1439f803a 0xece00e85928757 0x18d21dec01d1311) (w 0x742d543c5803a 0xa1600e8284878f 0xe021e5c01d11b1 0x7440f4381803a))) (q (q (w 0xf5e00e8aa2879f 0x105a1ecc01d0fe1 0x742ab43dd803a 0xf8e00e8b2887bf) (w 0xc2a00ec01d1041 0x69c00f43e5814e 0xfae503830487d3 0x7a1ffc0191625)) (q (w 0x11543b844018352 0xdf400f4407862e 0x9041538227035a 0x8dc2cb437d8552) (w 0x105e09e84b68823 0x108e2de85950c31 0x42411482710549 0x46c0a981590aba)))) (q (q (q (w 0x16f42ca819f033a 0x2b41774425851a 0x1654168819e884f 0x29141a1836b077a) (w 0x16ca168c74f0f2e 0x10b6152842980ae 0x1c84217c227141d 0xd12219c7bb0462)) (q (w 0xb443904443913a 0x1ef400882770842 0x1c1c0da80e114ee 0x21439c8a370516) (w 0x1b3c05480a7016a 0x39407a868d01d6 0x18542fa873885a3 0x1c1a222c4290f7a))) (q (q (w 0xa2c147873903ce 0x6dc58a801e83cf 0x1ed411f8445035a 0x3a436781e70f76) (w 0xb4435780ed0d1a 0xb4614783c683cf 0x9021e3c15b04bd 0x27c30e44458506)) (q (w 0x114e07988d28897 0x18aa22ac3cd14fd 0x4bc1114457825e 0x116e09884a688b3) (w 0x115604884550445 0xb8222fc92d1525 0xe5418542e1872a 0x118e133873688c3))))))) (q (q (q (q (q (q (w 0x191a233c1d10e6d 0x15c528449d8176 0x12c61ca82fc8947 0x7a264c395060d) (w 0x15c31744cf8fca 0x128c464884089a7 0x70416f44dd8692 0x13be47f834489cb)) (q (w 0xc1a094c4410251 0x110c2a44505940e 0x147650383468a33 0xc32296c1b70945) (w 0x17341a24407880e 0x14c643783488a5f 0x146229ec9390691 0x20141a4451989b2))) (q (q (w 0x9fc03381d88a83 0x286c1538211042a 0xd0c0df81bb0b7a 0x5ac14d41d98946) (w 0x151609985328537 0xc2a1d5c03b0755 0x1c4438e8395062e 0x110c2a6454f8e2a)) (q (w 0x154e33287228aa3 0x155e1ba83730b95 0x158e05782750779 0xb22b2c1c1031d) (w 0x110414182ad0476 0x3ac13a818e8477 0xfae1f583468acf 0x70403b456b85aa)))) (q (q (q (w 0x154613b85508aef 0xb8a2c0c51706c1 0x12c1e8438f871e 0x1e5422c81db025e) (w 0x76e047812f044a 0x1cea1e8c53d098d 0x56c1e844598462 0x14f60a8834c898f)) (q (w 0x97a2c2c3db1181 0x13043a5458b83a2 0x149a2c8c2b1056a 0x9dc2a885490776) (w 0x18aa293c0570cb2 0x164e0b581a70282 0x10022cbc4ab123d 0x1d52200c1ad036e))) (q (q (w 0x1d8c3af875d072e 0x6dc4ab459d8eae 0x132616a84c88b4b 0x19d22d4c28f068d) (w 0x5ac26845ab8506 0x16d61bb83128b5b 0x45a20bc2f9082d 0xc122dcc14311de)) (q (w 0xa244ca45bf8102 0x25fc384428981c2 0x89c04f86970b87 0x171e38586f1043e) (w 0x134426b88bd0a99 0x99428384710e06 0x18fc32c85c7038a 0xbf42fd88750fb2))))) (q (q (q (q (w 0x110447e86f9072a 0x11f438087070e16 0x13405a86b70512 0x29c05d86fb011e) (w 0xa2614586f30de2 0x27c184814d0041 0x4d4252801b06de 0x38444582eb141e)) (q (w 0x1bc4047804d0512 0x1d404786f08037 0xa3c14686f70036 0x4bc4d385328037) (w 0x4bc38b4021914e 0x8604780510042 0x115c39642898976 0x1441458021156e))) (q (q (w 0x229c22b80bc8043 0x105405f8051011e 0xb40de823a817f 0xbbc30085bd0ade) (w 0x229c54d80a70d56 0x1e3c373874b011e 0xa0c02880eb017e 0xa2401089670622)) (q (w 0x1a2422b867a817f 0x1441458289017e 0x1440478968817f 0x70c0a38aee8513) (w 0x6a438b816504ca 0x23c453812f0a66 0xa2405f42ef80a2 0x8205fc01b1526)))) (q (q (q (w 0x2fc220808f12d2 0x8600d80511526 0xbba05fc08f1525 0x3cc35d828988ae) (w 0xa2c01080bf01c2 0x8600d8a9300a2 0xa2c39e80510511 0x8600d8a930042)) (q (w 0x6c010808f15cd 0x2a9439440219526 0x8400d8a930516 0x23c00d804b01c6) (w 0x5c4ca401b9526 0x11ac52d40218032 0x226205fc02106da 0xb0c52f42898022))) (q (q (w 0x2a2c101815113c6 0x9bc23787ce8587 0xb0c47385f715f2 0x89c00d87650956) (w 0x1d841e681b70eba 0x4bc00f812b0232 0xa2405f806b026a 0x2c0c2bd40bf8036)) (q (w 0x7844cd81830b72 0x89432a82010286 0x1ed2095c1e1043e 0x2ec02f41438a5a) (w 0x60e14a882480bf 0x297a100c28b0bf1 0x2b7c00d42c3851e 0x7c607281f085df)))))) (q (q (q (q (q (w 0x159a184c10307a5 0xa2c2a8436d8516 0x115e14785e887a7 0x108a299c28f0c4d) (w 0x3a411d4423851e 0x69e0b581a68477 0x24aa04bc295012d 0x210c20c814b009e)) (q (w 0x2a843b4441985d6 0x1dfa189c4070626 0x1da43418783081a 0x154601d868a880f) (w 0x74a206c5310819 0x8fc39d4567845e 0x70426e457b8d36 0x116622c870c89bb))) (q (q (w 0x16e638f82310f6d 0x1cf22e3c23100e1 0x173645b86bb0506 0xb8a2e7c2df0f7d) (w 0x71444d45d185aa 0x13ec237847d0a0e 0x175600c862a8ba7 0xc9a2f2c8670ec1)) (q (w 0x252c0c745e98072 0x9c0bb83088be7 0xcea184c25b04b2 0x1f1c1a445f780fa) (w 0x2af42a945f988de 0xec0dc83b28aa7 0x1c7449287b08373 0xb5423885f08767)))) (q (q (q (w 0x186613a86be8c13 0x16e230fc15b0779 0x1302120c2a70482 0x1f5a313c3491272) (w 0xe5c3d2463586ee 0x1dcc3da87830f5a 0x1da4304877e8c77 0x1aea323c7870f02)) (q (w 0x192e1458245079a 0x1562326c23f0d25 0x8a4116831505ba 0x73e04181ce85bb) (w 0xcc619883370981 0x1852260c39b15b9 0xb4c1cf85b3041a 0x83613b815b00ae))) (q (q (w 0x195639a84710e65 0x60a066c0510199 0xe94565465782b6 0x134e2698a8c8cbf) (w 0x14d41ec83db0429 0x201424b84770c1e 0xf6e1a18a1b0692 0xb229ac3851299)) (q (w 0x1104141823b037a 0x6f60728a5a805b 0x1dec3cb8afb0ed5 0x1b0a11dc4890906) (w 0x199623087890652 0x1eec3de89630f5d 0xe5c34446678f4e 0x53458243978d0e))))) (q (q (q (q (w 0x25dc2468223044a 0x252c25146698446 0x3e00789008cd7 0x2302336c1e10221) (w 0x27cc593467185aa 0x6b40db83e88cf3 0x1b76086896e87d3 0xe1a370c64b1421)) (q (w 0x11dc24b86f1900a 0xb4c0ba85590af2 0x7140ee801f1402 0x464097828b0956) (w 0x88c35d86c9043e 0xf343ed808b0c22 0x193411c823d0782 0x1b4435a86c5044e))) (q (q (w 0x129a0bac6cd09f6 0xf3652682ed002a 0x1a4a308c01514e1 0xf3436083fd1536) (w 0x184452386d107ee 0x1b4400c8888879b 0x1bcc4a484a08de7 0x1b442db87d9079a)) (q (w 0x16c0c285e2879b 0x6b40e083e90cea 0x10a415382a501ca 0x1b340ba80110016) (w 0x19d402086b680b7 0xa9420081c1036e 0x5d4366805b0852 0x1adc02f866c80b7)))) (q (q (q (w 0xa3c508864b0d76 0xfbc2e641758516 0xb620c2c17500b6 0x4cc227464b857e) (w 0x1364269444f948e 0x1b44200862b0d96 0xafc08c804b09a7 0x113c36484ab05b2)) (q (w 0x61435c86d30b9a 0x5d402d86cd0da2 0x1ae4090864a830b 0x7c02d85cd07de) (w 0x1b342558175030a 0x1304111405b8da2 0x53456e42bf826a 0x8642f543ef8942))) (q (q (w 0x824287421987de 0x1a4c051807b1186 0x293425486c10fe6 0x204c4a1849f0582) (w 0x1b1c08c800b0032 0x86435c81750da2 0x16c3648611057e 0x3942f1867480f7)) (q (w 0x16f4464882d01fa 0x20b2051c6530ca2 0x1a4c1e680a501ca 0x28c29f83f707fa) (w 0x42c0a586bf0d82 0x3417582ed0952 0x1ec25384a115ba 0x184415f83c10432))))))))) (q (q (q (q (q (q (q (q (w 0x7c02d86c9148e 0x1b343688175030a 0xc3c0a784b880b7 0xfdc326838080f7) (w 0x12941f984470d92 0x1ec006800b0012 0x28e36886e10d9a 0x6a442281490385)) (q (w 0x1adc35f84d31522 0x125c2f8812105aa 0xf0450884010c5a 0x12ac36980070d72) (w 0x2c03d84a50d92 0x52636886cd001a 0xdac0e980a71409 0x1aec2e681c50516))) (q (q (w 0x88c4ca8225044e 0x1b0402d846f0292 0x2e004800b0146 0x28e11382230781) (w 0x19d2024c0490d7d 0x1adc0e083e9008a 0x5260a885a50716 0x147c19e83b70a8d)) (q (w 0x16cc15289af0b96 0xf020a7c0570cb2 0x1b44113864d0fb6 0x13d4259814e82eb) (w 0x2c5a0a7c0570c5e 0xf6428f852105ee 0xcc40a784f10682 0x1af435a86c50292)))) (q (q (q (w 0x130c02b862f0da2 0x277c26c83491272 0x11ec02b862f02ea 0x11bc36884bb09b2) (w 0x155c024414980b6 0x10044e386b70cea 0x13d455784f30382 0x12ac35e86b50d8a)) (q (w 0x150c1a840498da2 0xbcc29080490a12 0x1ad41c08b0d0772 0x18bc2d986d10d7a) (w 0x28a024c0570c92 0x12432683c10116 0x25642f884970232 0x11e436484ab05b2))) (q (q (w 0x11bc36881490d96 0x2b02024c6d300b6 0x284414786b70042 0x124005828b0d76) (w 0x1004251400b8d9a 0xfcc00c80a30093 0x12202dc05d0d9a 0x16c04a80150782)) (q (w 0x1fa2024c05d0d9a 0x124508824507fe 0xa3c22586b68093 0xddc26e405b9422) (w 0x3d448e86750d7e 0x16c366808501ee 0x12436083fd0d26 0x2024c6d107ee))))) (q (q (q (q (w 0x1b4434983fd03e2 0xfdc102408b8092 0x13b42a441498116 0x14dc0be4175854a) (w 0x13da0c2c239047a 0x14242e58581066a 0x5d413f82a1135e 0xfe40c2853b096a)) (q (w 0x19640a486c107f6 0x15c2d9862f0c92 0x1b1436983b50d9a 0x2c36786bd0d6a) (w 0x22a024c0490da2 0x38a024c04900b6 0x16e025812f1352 0xa3c35b808b811e))) (q (q (w 0x52614586bb1422 0x2a6a0c2c3390da5 0x1b4432680a30022 0x1b3c3688185011e) (w 0x28e0a480490016 0x1b3c05183c10309 0x52402486d10016 0x1260f582d68017)) (q (w 0x28e326897f0d25 0x34408f858507b1 0xd0c50d84ab0466 0x122c026894481a3) (w 0x5c02d842a8293 0x15ec156418588b6 0x182c0ee824c83d7 0x286444d8995013e)))) (q (q (q (w 0x776098847f011e 0x1ce4102c04b0c55 0xa2c09881dd08f2 0x1ac41f41dd9526) (w 0xa3c0ee8707026a 0x294c336406b9526 0xa3c41f870703c2 0x8261228b2a83bb)) (q (w 0x2a4c03588b103b9 0x5c334406b882a 0x61441f84a70942 0x4d404f806b09f6) (w 0x86409a85888433 0x8ce09a82228433 0x24c11189c114b9 0x19242e142bf848a))) (q (q (w 0x8940e2850711b6 0x89c04f8697026a 0x1be41ca846f0466 0x105427d8219057e) (w 0x8ce047806b051e 0x236c324897f0e75 0x434d83950ba6 0x23c04f82270516)) (q (w 0x4c41048a75040a 0x13ec10c847f0466 0x20fa035ca9300d6 0x179a102c08f08a6) (w 0x20e407982098096 0x86402588028433 0x55607c81548433 0x2a4a119c0f715c5)))))) (q (q (q (q (q (w 0x3e433d42bf8116 0x424056855c85af 0x12bc270802d046e 0x135431a802f055a) (w 0x3dc33d869b0382 0x16f42b788c901f2 0x1b6400d86630cc2 0x39414587270e5e)) (q (w 0x172c2928108805b 0xab2056c4ad095e 0x3f431c85bd0822 0x6c2ae855f015a) (w 0xc6421340ad8382 0x15b42ff802f015a 0x16ec0f5402f8036 0x19ec34d81c1005e))) (q (q (w 0x1cbc36c80f901ee 0x137c072828b0e4e 0xb42a5854d09c2 0x2a1435d806b0e66) (w 0xafc10c85cd082a 0xa2c15f87370516 0xbe07b872a805b 0x1cdc177807d15b1)) (q (w 0x105439d872b0af6 0xb449680010432 0xa2c03587331072 0x26418340ad857e) (w 0x17ec2b785ef018e 0xe5414982fd0c02 0x20e40438ad88133 0x86415f802d015a)))) (q (q (q (w 0x1fe4267402d882a 0x3dc016828f013e 0x133c58c80e2815b 0x23c26740c7851e) (w 0x16d20f5c02d051e 0x19dc382894b0bbe 0x91437c82d5007e 0x38c0638039044e)) (q (w 0x1ac380801b03d6 0x2b434b80e9117a 0x31e016828f0d6e 0x46437c86130cdd) (w 0x26542378a530252 0x105438381dd052e 0x1adc03587010036 0x31c04780a7117a))) (q (q (w 0xa3c01684cf107e 0x6c16a80988253 0x1be412284548133 0x31c05381290132) (w 0x1104056869701d2 0x1c0426786b7117a 0xb441f806b051e 0xb410284ce80d7)) (q (w 0x1352016c06b051e 0x1914293406b903a 0xd344e384ff0133 0x24e426c82790986) (w 0x14641a18569070e 0x262056c28b04ee 0x13d204cc28b138e 0xd3405684ff0c62))))) (q (q (q (q (w 0x24e446482790986 0xeec1a18569070e 0xcd414582770a32 0x24c2063c4d907a6) (w 0x8b419a80c705f2 0x232430a838b09ea 0xeec1a185bd070e 0xf4c14582770a32)) (q (w 0x51400040c789b2 0x13f419082e30eca 0x4a650385dd097e 0x4a4283806d0ab9) (w 0xbd417d84ad0f52 0x1e6c3a886ed0b96 0xeec1a288ff068e 0xf4c14582770a32))) (q (q (w 0x1b639d815d09b2 0xaec5248471096d 0xe1c49c84f100da 0x136404c89c707a6) (w 0x1bb40dd81090e76 0x1d92036c79b037e 0x1b41ac8557113e 0x13ec0e8821d08fe)) (q (w 0x271c04c801f02a2 0x31c0d681b7015a 0x15a43cd87510dda 0x9dc28c83bb0686) (w 0x1ec426c83d30516 0xd4c1b5406d8e76 0x8a40e380710426 0xd0c50d85bd00da)))) (q (q (q (w 0x1b639d82770516 0x18a405381550d1d 0xdb43e586d08133 0x7043db40ad8096) (w 0x29c3148099015a 0x1c40ec40998e76 0x128439081190462 0x12a457587070c06)) (q (w 0x1bac1c58359036e 0x1eec25d847f0f2e 0x1d8a056c3430b7a 0xd04512851f0aae) (w 0x13c44e387070d1a 0x1bac0d681b70382 0xdc426c87970e9e 0x4a60998b3e818f))) (q (q (w 0xff4177415d82d6 0x22c39041c7847e 0x1ce4147828d0e0e 0x3b41ef41d98516) (w 0x7ae11f87ba83bb 0x79c38381d90285 0x7ae35781eb0287 0x81638381b70f69)) (q (w 0x1ce436780fb15e5 0x63c3de85af0506 0x1eec1188721040a 0x76402b85b303d6) (w 0x2c7207dc1e70286 0x50e3cb86eb053a 0x8f40f5c33709c5 0x50c15584f509f2))))))) (q (q (q (q (q (q (w 0x1e5c375827304e2 0x2c6c2d6414383b2 0x12ac0a18739161e 0x2aaa0a1c4bb01f6) (w 0x6b41c442058096 0x76407d822f0946 0x21456086af0e42 0x79c004801701f6)) (q (w 0x86611a82148013 0x226a11bc3fd0b7d 0x1c439c429383f2 0x79c07d81d90536) (w 0x14c453242978462 0x2acc2d3859a8537 0x3ea05cc4090172 0xab607d8a990266))) (q (q (w 0x79c0ec84330945 0x1ed2156c2ad035a 0xaee0f381d9015a 0xb7c5868521018d) (w 0x192449c80ad0462 0xd243da87bd0f76 0x1e9c0f381d900ae 0x74a056c7af055a)) (q (w 0x18bc32482970286 0x79c0ec80570b66 0x2b4156847d0f4e 0x2b63dd82310f6a) (w 0x2d1c063c0c70575 0x156410f8583038a 0x1c44f981bb044e 0x1e5c375827700ee)))) (q (q (q (w 0xd0c2b480fb032a 0xc0c00483491272 0x16cc0f387bd0f76 0x2b439087b500ae) (w 0x31c333400983b2 0x2439c8b550f5e 0x79c07d87bb0606 0x18bc2d987bd08fa)) (q (w 0x1ed41a4893900ae 0x16d2004c1d9055a 0x30448b406b80d6 0x2b141af40ad8186) (w 0xd2a061c6b10183 0x12ac06180090bf2 0x21f416683e70d52 0x25c41fb832313b6))) (q (q (w 0x6c35884050d4e 0xebc00f40c38d3e 0x23042b98197017e 0x5dc08485c505e2) (w 0x13140f9851f0276 0xd7c1c0835909ea 0x1a7434a84ab09b2 0x18bc19783f70d4a)) (q (w 0xd2449c880500ae 0xc44358801b0d56 0x1ab435389710d3e 0x15ca063c6b30d52) (w 0x5c46081190446 0x89c35486b1059a 0x31c356838106d2 0x6c1fb8349100a))))) (q (q (q (q (w 0x1014353869f110e 0x302063c6b10d52 0x24358801b07ee 0x30635480c70d5a) (w 0x30417381491285 0x1ab2060c69f080a 0x1a7c44380c10186 0x1a8a060c4050d4e)) (q (w 0xa2c016869b1102 0x24359851706be 0x17042b940c38d62 0x1acc0168381044e) (w 0x30c51086a308d2 0x1aa4353897107ee 0x9ea061c6ad0d62 0x193c2ac83930af2))) (q (q (w 0x2bda063c51702fe 0x7bc0638581087a 0x18fc352869d0d2a 0x31e259813d05b2) (w 0x138432785c50091 0x31c2a58549087a 0x145c352869d0d2a 0xb6431f80570cb2)) (q (w 0x250a024c4b3027a 0xe341f3850108de 0x14e402486a312c2 0x15c16c86490c7e) (w 0xfdc00485170672 0x12ec3538971065e 0x1ab435880c30926 0xb6c1f38a228093)))) (q (q (q (w 0x101420486a70092 0x117a024c6b30186 0x12602480c388d2 0xd24166886f14c9) (w 0x64a063c3771026 0x31e1a480c71272 0x250c16685e91125 0x21bc49c80d308de)) (q (w 0x1ab40188349062e 0x72400440318d66 0x33c2c08659071a 0x136422082830b62) (w 0xc40638672819f 0x25c420480cf0d26 0x30435884050d4e 0x1ab423484650186))) (q (q (w 0xc602486ab0d66 0x2e655983a50171 0x197c4a08717003d 0xc4406580a712ca) (w 0x1aac3538815074a 0x145c28c40c78d36 0x9dc06380090197 0x25c420480b90d36)) (q (w 0x117406186b10d4e 0x1aac35986ad09b2 0x2e601886a30092 0xc441a5846f0c4d) (w 0x32c0048815074a 0x1a8c05c800b0506 0x1acc35684d90062 0x1ac420280c308ba)))))) (q (q (q (q (q (w 0x2c2a018c0490d56 0xdd431781f30a3e 0xd6402b83d906be 0x1a9434e869509b2) (w 0x1a9c4b8832f07ee 0x12ac02480c10d56 0x1acc01886a90d62 0x1a4a018c0c30d5a)) (q (w 0x2b1c2c3404981e6 0x16a05cc28d0d32 0x30e34c80c18126 0x13641c58379029d) (w 0x47c2378b550d56 0xb3433984990be2 0x1a7434a83f315ce 0x2e431680310d4a))) (q (q (w 0x1ac425580c31212 0x1aa2061c6ad0d66 0x19cc0e080c30836 0x1ab4018809115ce) (w 0xba41d5869e8187 0x1ab434c83f3036e 0x31e018841b0d52 0x31c22a82270a59)) (q (w 0x30c34b80b90d5a 0x2e604880b503e2 0xc405c805d01c5 0x35c33940b98122) (w 0x12407040b98172 0x2e4048869b06da 0x1ab406b86730382 0x19ca018c03100ba)))) (q (q (q (w 0x139433940498382 0x30e54380088173 0x31e1de82a1073d 0x962067c0e512e5) (w 0x34e0e88a6b032e 0x35e35680810e3d 0xc1c1ca8a810d45 0x144c00440fb860a)) (q (w 0x4f631f81d6823f 0xd0a0a1c3770371 0xa8c1ec41499436 0x18bc259837509f2) (w 0x14242c6419380ae 0x271c1528239047a 0x2bb43d641978b96 0x72628b835c8373))) (q (q (w 0x137c1b041d9872a 0x8a418441e7887e 0x1d820f7c13b03a2 0x22a400441f38aa2) (w 0xa5e1d2800884f7 0x22156c50f0011 0x144400442bb8a1a 0xb9e23c8008857f)) (q (w 0x22174c4fb08fd 0xe8400442f18a16 0xbd61d1800885e7 0xeb217bc4fb0751) (w 0x78400442f989f6 0xbee27d847c83c3 0x2217ec9bf0011 0x265400443058696))))) (q (q (q (q (w 0xc3e51180088613 0x2218cc4fb0855 0xb6c0044323909a 0xcbe32e800885b7) (w 0x108219bc9bb0011 0x23b4004433d89f6 0xd4656480088697 0x2c021b0c4fb15fd)) (q (w 0x278c004436989f6 0xde64ce800886eb 0x22088c1110011 0x13ec1e5435586aa) (w 0xe864e580088727 0x221d1c4fb1275 0x13ec1f143a59442 0x77e0ef80088753))) (q (q (w 0x221d5ca890011 0x13ec2ce40bf817e 0x4ae0958008875b 0x221dac4fb144d) (w 0x228400442898512 0x860108008876f 0x8ea1dcc4fb0c75 0x13ec566423b89f6)) (q (w 0x61627d81848777 0x792004c9b50011 0x20c439b41e589f6 0x64234890a8797) (w 0xf36025809101c2 0x15c2d981fd0315 0xa341e681a9035a 0x24407080e500c6)))) (q (q (q (w 0x14ea060c0c10096 0x47412e43cd8a2e 0x476057844104fa 0x128a12ec0e51551) (w 0x11c4011427d8ae6 0x4641cf40238692 0x7c01686fa873f 0x12ac56b43e38e16)) (q (w 0x13dc20b84f487cf 0xffe0e883c687d3 0xaea204c0f70ae5 0xb9c5aa42bb871a) (w 0x4cc23783568823 0x962020c041089e 0xe5429740998132 0x1056146833a86af))) (q (q (w 0x494108441783a2 0x109e15080d28843 0x10ae35380e90d8d 0x10ce43580eb1401) (w 0x112e34780eb0da1 0x37405a823101ea 0xa5c182445581ca 0x5ac174432f865e)) (q (w 0x117631582e888b7 0xf7a0ebc27303ad 0x8c4153445f847e 0x11a6282834688cb) (w 0x116e2a2845b10b1 0x115223cc2310859 0x63c2b98063010a 0x115655681ad085a)))))))) (q (q (q (q (q (q (w 0x115223eca9304de 0x2a3c1f544559526 0x274454780fa87d7 0xfac55e833b038a) (w 0x416c85ef0ae6 0x5741748a93010a 0x7fc18b878685d3 0x153c1d982df0cca)) (q (w 0x29c05d80b501ca 0xd1445780e301c2 0xba21f5c3430b7a 0x2a4c00083eb00fa) (w 0x4cc0d481ad02ba 0x12c22d847d08aa 0x4c422e81848267 0x12920aec04b0266))) (q (q (w 0x924096814d0026 0x23c58f80e311de 0x2ec26786ff003e 0x12c2096c15d07c6) (w 0x110c4a7414d8882 0xfec115817c82bb 0x12041af8b0d07f2 0x1f6425587470dc6)) (q (w 0xd244648345113a 0x34616c895901a2 0x5f639880c1003d 0x1cc2011c4d90045) (w 0x280c124828b00be 0x17e0898115021e 0x17c3be802d0f41 0xe541b0835c80bf)))) (q (q (q (w 0x1e442ad8b3908e2 0x4542d680c10c06 0x123c2468113021e 0x122c24883750efa) (w 0x5441cf8224830b 0x123c24584d1011e 0x172413780ca8457 0x14bc0e2822b0f22)) (q (w 0x1e741b48795036e 0xdd43be855b072a 0x61400f848b0922 0x44c087859900be) (w 0x17d4005422b822a 0x89c2e042498506 0xba60c7817301ca 0x6dc02b85b30492))) (q (q (w 0xba2124c05f0f2a 0x92411542e9836e 0x44c08a810f0b32 0x61602f8185003e) (w 0xc8a115c2770f41 0x92616484910916 0x10f40e686790a91 0x14bc3ec889d0b66)) (q (w 0xb641a2805706ca 0xe5402f87470dc6 0x9242cc83690f2a 0x8ac3be855b0f3a) (w 0x45408781850e62 0x10a417441cd8226 0x7045a9842c85d3 0xba400f8ae70d0a))))) (q (q (q (q (w 0x1e54049822b00be 0x6140e682e98e62 0x7360db8794830b 0x44c08781150dbd) (w 0x21422986248647 0x25fc1fb86a701ee 0x1e8416481150672 0xb643ec82470646)) (q (w 0x92402f81850f3a 0x43c08a81130ab6 0x146c0bb825286bb 0x2c4059813904b2) (w 0x7445338779085a 0x1cc4115828514d6 0x1df42ad824906ba 0x44c08a810f0646))) (q (q (w 0x18fc1a185691436 0x61438c879d05b2 0x102c3e940b180be 0x3cc4b980b08167) (w 0x111c00680a482ef 0x1e52006c40b0112 0x1a9c07684a30382 0x3cc0bb8685001a)) (q (w 0x43c123832300be 0x360588185022a 0x10cc201820102f9 0x44c08a810f0d0a) (w 0x1e820bbc6c700be 0xd0c2de8323139e 0x34363805f030a 0x102c044862482fb)))) (q (q (q (w 0x5dc07c817d0856 0xd0c2de80b1001a 0x91c191805f0592 0x1c643ce8115021e) (w 0x8ac0e9400d830a 0x1e74118805f0e62 0x7c0e682de8113 0x1e7402f80890182)) (q (w 0x8cc1268b188163 0x43c08a80bb1092 0x2c438c82e9001a 0x5de02f81d28163) (w 0x5dc14185f50d8d 0x82c19180890b32 0x22608781150226 0x2aca0bbc2c905ed))) (q (q (w 0x5dc489417d889a 0x616245849106ea 0x166402f81cd0651 0x1b1c08a8113021e) (w 0x12441ba817702fa 0x2c404487190916 0x5743ca4247801a 0x91c00f85ad0f22)) (q (w 0x1b1c14181850876 0xdd42cc817702fa 0x17c24784910916 0x45408980b1001a) (w 0x5760448719021e 0x1e4416a8acf0eb5 0x21ac3ce83e71182 0x59c3ca81190382)))))) (q (q (q (q (w 0xb640c7822712b2 0x122c3018b3903a6 0x1c64006805f091a 0x156c398822b0112) (w 0x43c08a81130162 0x7340c7408982ba 0x8ac02f8089003e 0x63a044c15d0e62)) (q (w 0x574398822b00be 0xdac05381548163 0x7c3ca81c110d6 0xedc0e280b1039a) (w 0x574398822b0112 0x17c0898115021e 0x10dc1d7832a8113 0xdac05382c70876))) (q (q (w 0x1cc40e2822b07a6 0x12442458375076e 0x43c2cc879109b2 0x343ca81150226) (w 0x8e41fc8b268163 0x14ec1af8341047a 0xb643ec87470dc6 0x13420aec4ab00be)) (q (w 0x2c439881c50a7a 0x5741b08375076e 0x122c2cc87950f3a 0x44c2ad848f0922) (w 0x292a058c10f022a 0x7140f1833b00fa 0x57638c8115076e 0x5741b480d10f29)))) (q (q (w 0x2c438c83230f3a 0x166404480e500be 0x454089855b001a 0x4cc39840b1821e) (w 0x12840ae811914d6 0x1e3430187190646 0x34246848b0162 0xb642d0808901ca)) (q (w 0x97404440b180be 0xdc423640b18162 0x10b411582fe81a3 0x3404480e50646) (w 0x17c058801f039a 0xbf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1753174),(2,1769950939722170378),(4,986407080079573106),(5,1277980),(6,1876186),(7,13960339607),(13,639039),(14,4464621029225822404656),(15,11677450286),(16,109413957820530),(17,37783175123059703584112682),(22,8389353535),(23,963872585643925562),(24,14429650968),(25,85772108693537),(26,66498447071048940483936400),(27,837755302798901281),(32,13356483137096637055083),(33,4612194984015730008106),(36,684626315781218328),(43,3383358),(45,102816619552918),(46,14497276047),(47,1876150),(49,1490998),(53,34155991682703462462791694),(54,8633913964754291793975),(55,12416557119),(56,1441220604195176480),(58,13892796566),(59,68723436552224),(60,12765845015779298992207),(61,1908873),(63,981870490875019297),(68,1876000),(69,12550856879),(75,463901001343385614),(76,777497073694395528807916650523),(79,12416393279),(80,1053921485226065969),(81,930978063257944152151251673116),(84,1261601),(85,13651113095330943262770),(86,114852565094406978030247963),(89,14430126233),(92,45944494352646817999749144),(95,102816619053134),(96,14429937839),(97,1058472919313989746),(99,18740527131519724716040218),(100,1794205),(101,37783396492999086156791868),(102,1053962173465092266),(103,14429593633),(104,120960775880785),(105,6369444173129812637842476311650351),(106,111229809129352856005836879),(107,819738702582046743),(115,11437499272096421175318),(120,13577348635934461648913),(122,1253521),(125,103371201042077302919839766),(126,1657386792259280913),(127,1072111691360831840131811246127),(130,247607957310063223078939590666),(132,14905419600110310195234),(136,1017933376915914866),(142,940939013525403961419945697309),(143,124258908258418),(145,1324087980348211239),(146,1324114368627277863),(148,15503581354),(149,842273745968218226),(150,8523359635189950996526),(153,8523359635190622576755),(155,119859250987164),(158,4694475664285441633123424192337446827991564322),(159,3383355),(161,34155954825249060334985233),(162,127008761372879),(164,2547774),(166,104576695600647841765367834),(167,1393961290351289868872409633420785229786054690),(170,11745312913),(175,247605539200129040543652315146),(176,14698537165),(177,10994736881380184383498),(180,1751956333227474983),(182,981863889644036125),(185,11806425148020893351983),(186,7708107968795989421022639668297784),(192,1026919682966642856),(193,11142297321521979711530),(195,1058470170803519662),(197,11806735945873339318304),(199,34088887386144),(200,100616052613262),(201,36574175403863393710882849),(203,2329668621640077112017333238393589183991879522461111713826),(211,1058448728581857422),(217,13577348635934796931113),(220,128658296356969),(222,13893034017),(227,36574175471421785496559638),(228,4612231017210795671614),(231,93694961032858202682998803),(233,34088887451680),(234,32438814507037),(235,33798608172834084806772845579677294219875745857570),(236,37783396492990838746046526),(237,102816619552880),(238,30789479899153),(239,68915708536074926610923634),(240,102816619585650),(242,100067639189619),(243,4612208498112677388350),(244,819738699226382368),(245,2515288693821595278891962281033762),(247,52174531574135881641439197620817240110),(248,118207970213921),(249,927820695592099855),(251,126034796609696959604080660),(253,103915862720668),(254,14429659278),(255,113260167282749),(256,1441184320109936669),(258,129205167054999),(259,10884029392041627942946),(260,12282355872),(262,37782879745444551734984751),(268,93696215411453014768295958),(270,11585073225236054728730),(272,824256598410469415),(281,12282183833),(283,12618117929805699014681),(285,1666451723256750181),(288,11806735896395181842464),(290,14429921343),(293,8670996655768945770638),(298,14698152093),(300,1414163272303001642),(301,1414163272303001626),(303,32438948806682),(304,1040451374918820039),(305,8486322008206566809616),(316,11585118260682304167978),(317,1062978720179241074),(318,819738699226284064),(322,517946946456313882),(323,563012079788089376),(324,102816619290738),(328,13356496664934795034666),(329,8523229028602338467990),(331,120410953375858),(332,103371275130819516299927622),(333,3948013103325702045758),(342,134155586650226),(349,134155586125907),(350,11806479219253901197359),(351,134154512908402),(353,1360149213027319846),(359,1035927977369919527),(360,62126433886240),(361,481918149437308975),(363,102265386385424),(364,3440702),(365,8671010171515160805490),(366,64473683330875471024555292341729280034),(367,66524144861216),(368,4243165518152533000218),(369,1540279456911474758),(370,8375664079363223412878),(371,129208120270962),(375,299615645461891783584133873686),(376,124808731189362),(377,118211795902578),(378,120410819158130),(380,119861130453107),(381,15436898419),(382,1017928977057505394),(384,127008761258150),(385,11806479223652149010464),(386,124259042738290),(387,1540278906820018198),(388,842273746773524594),(389,1558295504352788506),(390,1504246261309063182),(391,8671010171515966210162),(393,827014676889565655717609332750),(394,14315123789751940145186),(396,127006076756083),(399,7600743172038122463310),(400,1504246261309063238),(403,1504245711217672206),(404,562984041503260701),(407,1017933926873358450),(408,1630361895557537869),(409,10335035415),(411,8338914727845095194738),(412,4612231017210124419128),(414,837770147146154099),(415,129207784546474),(416,37783396497502685851615294),(417,3539006),(418,3407934),(419,3506238),(420,3473470),(421,1058472919716937842),(422,68723436568618),(424,124256894992498),(425,2214813719),(426,1017914133046280306),(427,4280162589091381624882),(428,4612194984016132833342),(429,4243233078742872473638),(431,4464634545523806371902),(433,12483674158),(435,13577366650333038239821),(437,32989308665882),(438,32438814482449),(444,1017928976990388338),(446,96722588789153246166351904),(448,4464621029226359275576),(449,37783101309046415067316241),(451,3473467),(452,11812593815),(453,4612194984014522073136),(455,56826525286097205461726660409856114698),(456,4237577169922119083631047376055497164075794466),(457,8486047272689130258488),(459,7505070978808051422927532427984912),(461,1040455771153162409),(462,931043344219167655751412285492),(464,1099007517198532722),(465,896318592710262899),(466,1058471271456235634),(468,846820507706404471567714803734),(469,1058473471284396146),(470,7505070978810781986970028349177906),(471,1053956124741918895),(472,32340979549718945017839630),(473,96722699465110240505495584),(474,119861331779699),(476,916146359718113035512695357490),(477,837770147750133875),(478,32989308600346),(480,100066027577372),(482,544997681010171936),(483,481917599077490714),(484,13355974798),(485,102265051283517),(486,13872514559911175979064),(487,4169432578454475628561),(488,481939041164967978),(491,846820508149126327687409426454),(492,544992735422562360),(493,11053877419088275192193349978912437587221630205986),(494,188030850195478),(495,30789479956497),(496,12618090910408166268950),(497,14631157806),(498,1558330689328922698),(499,108203325485551235583762470),(500,61146921975065661993044060364001869858),(503,127008761127078),(511,4243233054552609906714),(512,747675611052884017),(515,827013467521006130438660022286),(516,12215132217),(518,34155954825249060804501518),(520,1058472918575865970),(521,83572548304929),(522,30790016974870),(523,517946396499173398),(524,15503843503),(525,15503917271),(526,1058448728716075162),(527,11806461176816637050897),(528,6288274916705013683695291581448232),(529,130872972157180921396854798),(530,71946493676244855658828510660783128590),(531,6369444173129775730842979851952161),(534,34088887451696),(535,15503646777),(537,6641602578040793202721),(540,120410617364555),(546,11806479219253095694365),(547,118210788794518),(549,85771571626017),(551,15503999151),(552,13872991999196440461368),(553,12550643862),(555,11806735941475158581280),(556,102266795671609),(559,544961395582771217),(560,12765664862997775466522),(561,846774597889949754),(562,11806461176817912307744),(563,837732760126152755),(564,391858252256100374),(569,194620672491619),(570,194621209362531),(571,194621209395299),(572,544969643799273520),(573,15705358563),(590,1053962721878753454),(593,34088618950688),(611,3948044625223417815087),(612,103367400792108542871592982),(627,833266548525547670),(628,15906472108),(631,3039294),(654,2809918),(660,108202661326189092844003375),(661,8670811983992618975386),(662,508940846511808544),(664,2744382),(665,1441237646424006688),(666,114912857038895),(670,94016633266226),(672,2940990),(674,127007485976746),(681,931000430673260010152024014902),(682,1751936541212688394),(684,14315123789751604543522),(686,1823994135250616330),(687,1842008533760098314),(688,15089887040847405711394),(689,50031738830877),(690,508940846780121105),(691,279256165937053721),(692,3547451),(693,3800425643785434152982),(696,14499591230488700059682),(697,12215058489),(698,14499591248083033849922),(699,563012079787966481),(700,3187043),(701,102264782405689),(702,3186983),(705,3186987),(709,517946396431958042),(710,7708226811039945284971416212938800),(712,199027308986435),(713,1058448728514699406),(714,3547439),(715,299615645461810701747874029590),(719,128649974456375),(720,3449143),(722,13577366650333239574575),(723,129207314784410),(724,3506223),(725,702640715096104976),(726,1062978719843836079),(727,1441220604195110944),(732,12214730809),(734,3547457),(738,14942313105852063088706),(739,11806479223651947700256),(742,12483526717),(743,68173412302880),(744,12618036865563303231567),(746,1058455326389821582),(747,95668316520464),(748,2941275),(749,100617260548239),(750,3514703),(752,100065222270992),(754,1035941171509780551),(758,1053962173465280687),(759,3449175),(760,13208413754460270772294),(761,783705504160907296),(762,1532061),(763,680077632351952946),(767,3514715),(770,122408203798455938494070850),(771,10469900349),(772,886401642377635721902182555727),(773,1053944579802652841),(776,15503999127),(778,1441220604195176496),(779,1396182408629731366),(780,927827290380279867),(782,12349530287),(783,481918149437284378),(784,3416427),(789,1058448728514674830),(794,1657386792527716369),(795,102816485294234),(798,828762946816860199),(799,3449203),(801,108202698242195238399959087),(803,7261682063566961941832633420562511),(806,702645112874147868),(810,8634112156672665083962),(811,91277847448039477437923375),(813,13651153631026661310546),(821,783705504160874528),(823,13208332681419566997542),(824,108203325476538537428508710),(874,113261912113209),(875,1058449279075868826),(878,12148154512),(888,2940987),(894,282280555164959807612756787240),(907,1053944579131490446),(917,963872585039945786),(956,111829881506892948957519927),(994,196819561537571),(997,10537353358),(998,3383655),(1004,3449209),(1006,3088753),(1009,3383599),(1011,13872496542763753201752),(1019,1261721),(1025,12550643854),(1026,3481959),(1029,14942272563558670942235),(1030,13872987473606244515896),(1031,1053944575439527979),(1032,1053944574902657067),(1041,1360113478899384334),(1043,837748699420827695),(1045,7627097172625338603273428251639856),(1046,1441214006924009504),(1049,114363102445743),(1051,113811266068646),(1053,13577844094016550699056),(1054,11142315338119512449038),(1055,12483674175),(1058,113812742217870),(1059,10067517582),(1060,118209782169742),(1064,113813010702478),(1068,127008761307311),(1072,8523422700980246069390),(1076,113811198836890),(1078,1441184870067208224),(1079,3481935),(1080,1544801199621603384),(1083,3416379),(1084,8670987648019868377263),(1089,3481903),(1091,125358554357967),(1093,15503851727),(1095,2629943),(1099,8670987648569691291822),(1101,1040432131183337622),(1103,113811266068650),(1105,120409073827982),(1107,113811198787734),(1109,968389380955103382),(1111,3416411),(1112,127008761110703),(1113,1896072624640409638),(1117,1035930179346415677),(1119,128653330300989),(1120,13208413754460270542886),(1121,116560246309013),(1124,3481969),(1128,127008023134391),(1130,8634058125027579388046),(1135,1053962723422486682),(1138,8486484158686758821927),(1141,103366643761203),(1151,3416435),(1153,13651153631026661179442),(1156,10201014327),(1157,118761685827751),(1159,1053944575707963435),(1164,13208332681418425950255),(1172,13872496541113814548536),(1178,13651108582383788974135),(1180,3481963),(1182,103915594293390),(1185,127008761389254),(1187,927808051544481870),(1190,9664077871),(1196,3449191),(1208,125358889951436),(1209,14429716625),(1211,12416557208),(1216,14832320654),(1218,113813011087535),(1221,34155991687202664580775968),(1238,8486430115490425069607),(1240,120409074057386),(1241,10335953038),(1243,11745362070),(1250,10738647067),(1255,11806479191216153165853),(1258,7505387856700126030729720984199195),(1260,13356005721448725102666),(1262,96217536315537),(1266,113812004118673),(1268,1396146674501828630),(1272,118211594076303),(1273,11806479223655571611689),(1282,10335993889),(1283,3514711),(1284,13355924648406880313355),(1287,15503655095),(1289,12282232977),(1290,114852565094406983399596124),(1292,1040432681274695830),(1293,3547447),(1294,10067492897),(1302,114363102470286),(1306,972895730301067417),(1307,11745362073),(1308,8707921672962785788108),(1310,120960977617053),(1311,927820696128970767),(1315,15503999119),(1322,1441184319573041169),(1333,11437499272096421175334),(1337,12282183822),(1338,12349530278),(1339,13892845721),(1341,11812593834),(1342,247606446115881703097323814922),(1350,13577348635934797389872),(1352,837765749569536142),(1353,1491007),(1354,842269349196808334),(1355,833262149740863630),(1357,10268885134),(1358,12282175630),(1363,14698373280),(1364,14429839520),(1367,13577348635934797389871),(1368,827013467077969007503118884911),(1371,1058466322915647630),(1372,684613671330717783),(1375,8486466127797655748697),(1379,118209782341695),(1383,1058466322848276625),(1386,11208491150),(1389,1035941172315086919),(1390,127008760987814),(1392,126452159619177),(1395,11745280145),(1400,11677859903),(1402,13355924648408021327914),(1414,13872496542763753201720),(1416,6973639401789924311054),(1420,12349530255),(1424,118209849516198),(1430,1499281),(1431,10537320590),(1438,1035927977906790439),(1440,1310874),(1445,11806970107764993884208),(1450,129207784399023),(1455,12550668445),(1468,12282380454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c08a8a130865 0x2c604480e50226 0x2c404480e504a9 0xeea006c00d00be) (w 0xefc01a405f812a 0x10c44284035858a 0x24417c846b10d2 0x78c1a8408980a2)) (q (w 0x235436e84cd02d6 0x5c41b81ab130a 0xbd41c28051002a 0x22600688870112) (w 0x286c18588e50429 0x15cc1a383430bfe 0xc4419680c314ee 0xd405380d906de))) (q (q (w 0xe3403e8063026e 0x7c1e1837f070a 0xbd41a7801b0112 0x17ca01ac00d110e) (w 0xe1407280f30b9a 0xd204ac34f0036 0xd60448095002a 0x6c01a82cd08d1)) (q (w 0x41c6807d069e 0xd6006888705e6 0x17fc185807f0315 0xc4402b83470b66) (w 0x5c401836f014e 0x11ac53b804d1682 0x14d41c682f5006a 0x6c044801f110e)))) (q (q (q (w 0xbe201ac00d069e 0xd45a080910176 0x77434d409588d6 0x29dc48480e70cf6) (w 0x7c03e83431436 0x11ac031834f0036 0xe140448035012a 0x201ac08f001e)) (q (w 0x1f416683ed060e 0x341654089871a 0x2c60068886812b 0xc3a06cc00d12e1) (w 0x3416d410f801a 0x45600688608227 0xe9208bc00d022d 0x340ef4137801a))) (q (q (w 0x59e006818082bb 0x862006c00d0495 0xad432d41778102 0x131c1b1417d8566) (w 0x1c9c14582b50562 0x38407b869c8303 0x11920c2c07d0102 0x7bc2d741cd84ee)) (q (w 0x24d20eec27700e2 0x77e27782b3056a 0x72615982b50391 0xabc09085410935) (w 0x24620f1c749056a 0x185a10cc2b5055e 0x27643a9422b91d6 0x9261a48939048f))))) (q (q (q (q (w 0x1d3414a82b50562 0x1d440e487528497 0x95637a829504a7 0x60c13781510455) (w 0x16f42ca8a1b02e6 0xabc09085f10c36 0x1d340db8295056a 0x1f7429d425d8462)) (q (w 0x156425481f509ea 0x1d1408c811b0756 0x20ea0fac74d0db6 0x6dc11585a31192) (w 0x9ec26b82e70e9a 0x7d437a825d0e92 0x9ec0b184d70b06 0x93c001815102f2))) (q (q (w 0x1d24118874d036e 0x9bc37a874b04ba 0xab428a845082c7 0x1bd414a8211038a) (w 0x5e62d087d905ce 0xeac254882b0ea5 0x1f6431781790232 0x7d63a6858f0fc6)) (q (w 0x294109809b0d39 0xe841568089038a 0x14ec29f851507ee 0xb9c3ec85a10bde) (w 0x18433e408981ca 0x18cc27c837100aa 0x12a403d814b0112 0x30c1d58add07de)))) (q (q (q (w 0x66c0ce81190072 0x6dc14a816303ea 0x1d2417382310e9a 0x1d2c37a875104ba) (w 0x1ec044405581ca 0x30c1d583ef0952 0xa942db81790232 0x1d340db829500aa)) (q (w 0x9743a482e70462 0xf143a586f50ea2 0x9543a886f50e9a 0x1d4202ac6f50496) (w 0x26cc33e406188f2 0xc2c01c803b014e 0xd1c43785ff064e 0xac415787430692))) (q (q (w 0x1bc410c407b8566 0x1ec19b82e70e92 0x1c9c37a82950416 0x77c02a81810e96) (w 0x15439386f5052a 0xec423867c80f7 0x21bc03e83270072 0xac4157834908d2)) (q (w 0x1d0437a82950566 0xa541a3407b80f6 0x512044ca070dea 0x1bd414a81e305ce) (w 0x1d2c12a807b0e7e 0xc2a04dc0550302 0xb9c44b8743138a 0x20142ff82190e92)))))) (q (q (q (q (q (w 0x1a7407b8387068e 0x1d041ee807d0102 0x954044874b0136 0xa5415982b10302) (w 0x1cfc02a87270dea 0x17c43a8405580f6 0xad415782d912b2 0xd3c00d874d00f7)) (q (w 0xa2c0ef40898e92 0x1d24145807a8137 0x164203dc7270e9a 0x46401c84eb0c56) (w 0x125424d83270642 0xd244ac886f1272 0xad415882af05b2 0x1cfc3a6874900aa))) (q (q (w 0x1ee146807b0112 0x1512044c28d068d 0x9243a5414582d6 0xad4158814502c7) (w 0x15403d828d0e9a 0x51404d8726828b 0xad4123874a828b 0x1d3414683491272)) (q (w 0x9bc03041798562 0x5ac0d38267035a 0x1c9c28381c502f2 0xb6404d80390c7e) (w 0xabc0a2873f064e 0xa3415982b50562 0x18604485dd00aa 0x29c05787cb0d79)))) (q (q (q (w 0x26e15982b10616 0xcdc3a0818507b9 0x17fc503809b0e86 0x104439382e70112) (w 0x82c02a807b00c2 0xb9c42c80548137 0x26a02ac07b00c2 0x15439f83270072)) (q (w 0x2242ee82b1055e 0x1d3415a82b102c6 0xa5c4684055851a 0xdaa030c0550e1e) (w 0x714053875304ee 0xbf408f84350e4e 0x1ee02a870f05ce 0x8404a8325030d))) (q (q (w 0xb9c09a80c30602 0xbd4010c0550e1e 0x1124010407b80f6 0x93c0c0402180f6) (w 0x1c9c0f0849c80f7 0x1d2c02a870f00f6 0x1f418440218042 0x17bc1c383dd0e4e)) (q (w 0x1d2c4ec86231272 0x1d343a988b105ce 0xac403080210262 0x8602a870f056a) (w 0x17c43098621048d 0x1d3415a82b1055e 0x843a4874b0ea2 0x5ac0f089b080c3))))) (q (q (q (q (w 0x17c440283870e4e 0xabc3a680610ea2 0x1d2402a870f056a 0x15042f840618042) (w 0x1d2414782b5055e 0x8403087510dea 0xf9409540218e9a 0x11a41a2807d115e)) (q (w 0x1c3c15982b1055e 0x843a1802d00aa 0x1d24173874a80c3 0x201449c85f113b2) (w 0xd54053830b0bfa 0xad415882af0256 0x1c3c0f0874d0566 0x1d0c3a9875100aa))) (q (q (w 0x1843a080930042 0x18602a870f0ea6 0xae4157851d071d 0xadc00186db0e8a) (w 0x1d0c03087270516 0xf9411940038042 0xff434e8345115e 0x1c3c15982b10006)) (q (w 0x184393828b00aa 0x1d043a880210e86 0x1ee026873e8007 0x1d2418585d90be1) (w 0x24c4248115014e 0xacc15a82b1055e 0x1d0c3a680550e1e 0x1d44001873f0042)))) (q (q (q (w 0x16f452a400380f6 0x1af433e86010382 0x29c07980f90616 0xac4049884901c2) (w 0x184393874d0566 0x15438780210e86 0x22bc1f280e280f7 0x1d04234834500fa)) (q (w 0xacc15882af00f6 0x1d0c03087270516 0xa2c29840218042 0xc0108039064e) (w 0x18439382b1055e 0xc14782528007 0xff434e40218dea 0x2ec503823305c6))) (q (q (w 0xb40be87430c82 0x1d0400182b3055e 0x841458727158e 0x1d4c0e480550e1e) (w 0x43a001c0030ea2 0x44c48582c1074e 0x8606182e71286 0x13a4085801915b9)) (q (w 0x8419f827b05ce 0x984087402d85ce 0xbac51c40558042 0x841738055058a) (w 0x132c162834a8043 0x8602a802d0042 0x45a016c1db0e6d 0x5ac2c98a950c6e))))))) (q (q (q (q (q (q (w 0x186074820080ab 0xbb41fa82970041 0x1edc0e6873680f7 0x902044c7b90e3e) (w 0x26e14780570b66 0x42e3b086d50a59 0x67c59e82df00c5 0x44e0db83491106)) (q (w 0x111439d88030781 0x18c1e287bf050e 0x16cc29681130072 0xf42aa411380ae) (w 0x944231403d8006 0xc5401e81a102a2 0xb7c0e2806703da 0x1edc2dc82150422))) (q (q (w 0x1e4c374871f059e 0xb642d0810b0226 0x26c13783491106 0x11e0238846807b) (w 0xb6145802d15e1 0xa3414582090e19 0x7e41264067907e 0x1f7407e409f813e)) (q (w 0x1cec2bd84ab0a7e 0xba089c01b0516 0x44c39b402f8516 0x19ec3998245005e) (w 0xa2c03380f701f2 0x40e38736822b 0x454111807d0126 0x1a6c146870d0e66)))) (q (q (q (w 0xa2c39d806701ee 0xfcc16688c0822b 0xbc31780930f9a 0x12ac08980fd07ee) (w 0x6c39d81150232 0x3e433d80f70e66 0xa2c386802d00ce 0x27c44d402f851a)) (q (w 0xbc098808f14ea 0x20fc146828b0e1a 0x49c3058a74805f 0xbc41f828d0e1a) (w 0xc64173409f8516 0x49c04f8a750736 0xa2c386883f005e 0xbbc016409f851a))) (q (q (w 0x24c2bd80010e56 0x49c111807d010e 0x20fc146870d005e 0xa2c399828b0e76) (w 0xa2c08982d6822b 0x914395802d00ce 0x27c39981150486 0xa34145870d005e)) (q (w 0x2c641f188a3005f 0x19e30e828f011e 0x16e047805b005d 0xbc05d828f07c6) (w 0xa3c02d86f8813f 0x1aa089c067048a 0x1ae00d81c10956 0x175a08ac09f14e5))))) (q (q (q (q (w 0x374016828f00d6 0x1c0416a809f0e12 0xe400d8113051e 0x6e02d8115011e) (w 0x19c122806f0259 0xbc147808f0256 0x6e549801b013e 0x19bc372402d8292)) (q (w 0xd1a017c101020e 0x6c1a1405b8036 0x15e00d805680cf 0x1ae00d83cb03a5) (w 0x159a037c01b0689 0xa8c213409f8036 0x45600d82e08227 0x66a08fc01b0339))) (q (q (w 0x6c15541278036 0x4b600d82a88257 0x8520a2c01b0549 0x6c15341498036) (w 0x5e600d821082c7 0xca20bec01b042d 0x6c4e741818036 0x66e00d8338830b)) (q (w 0xb620cec01b0681 0x6c1a4419f8036 0x69e00186048343 0x157a0e3c0030ab9) (w 0xc2e241c98006 0x76e0018574839b 0x120efc0030aa9 0xc1c840058006)))) (q (q (q (w 0x6c00f41e38036 0x7b600d8302803f 0xd6a0fac01b06b1 0x6c1af42018036) (w 0x84600d83828413 0x63a109c01b0715 0xc082418f8036 0x856001880a820b)) (q (w 0xe0210bc01b0725 0x6c1e742198036 0x90600d83d88457 0x72121c01b1315) (w 0x6c0c5401d8036 0x91600d837c8317 0x1092123c01b0945 0x6c20f42498006))) (q (q (w 0x93e00d856a8497 0x1032129c01b07a1 0x6c2f942558036 0x98600d856484bb) (w 0x73a0e9c01b03a5 0x6c1d941cf8036 0xa2e00d82dc84f7 0x19aa146c01b0a59)) (q (w 0x6c0ba428f8036 0xc00d814e82eb 0x83600d820c829f 0xf6a14ac01b0801) (w 0x6c0f342a38036 0x31e00d80c683cf 0xe001801b032d 0x17da0cbc01b03d1)))))) (q (q (q (q (q (w 0x6c14d41e98036 0x76600d81d88537 0x5ca065c01b0195 0x6c0c941738036) (w 0x9f600d827c8327 0x8a152c01b08c9 0x6c23440238036 0xaa600d842c854f)) (q (w 0x5da155c01b0841 0x6c04441778036 0x42e00d810a8113 0xd5a01ec01b0079) (w 0x286c0a4401b8036 0x1c7c00f82cf00ce 0xbb409b847a855b 0x24400483f5065e))) (q (q (w 0x15c2d942af852e 0x7c0d681a88563 0xad6060801e8567 0x1b42060c0c10265) (w 0x7042f041338c9a 0x19c2de818f02c6 0x1cd42e387b082c7 0x47a15bc7b30e3a)) (q (w 0x68208fc1b50076 0xc5c3b342b9900a 0x88c0a381168583 0x4bc54884e70352) (w 0x4bc025862b0446 0x1acc11f87be858b 0xb1604782c4858f 0x38c2358ab70179)))) (q (q (q (w 0x2f6026808f01c2 0x1f9c2e885150575 0xb2618d8a088577 0x148c03981cb03ed) (w 0x76c2b882710472 0x16091857f000a 0x1ce12c802704b5 0xde2091c1df0ab1)) (q (w 0xa7c12c41cb85ce 0x19c2d0856901ce 0x8da0edc1d1033e 0x1c7a0fbc6ad0bca) (w 0x89c12342cb88ce 0xa4e1498a18859f 0x7e610181f9057d 0x862101c419003d))) (q (q (w 0x5640824235846a 0x15a412d83bd02a6 0x4640be425b80ce 0x4c048844682fb) (w 0xfcc1da83f4857f 0x39415f80e085af 0x3b434742bf8122 0xc425485730482)) (q (w 0x287401f8011094a 0xbb420d83f7057e 0x2a9c18c42418122 0x24407282d70482) (w 0x2d40f8424185da 0xafc04880e501ba 0xec413b869083e3 0x2534076867b0d12))))) (q (q (q (q (w 0xe40258031003e 0x244072897301c2 0x1ec05381f1057e 0x39406e82410122) (w 0x8fc10c407b8122 0x3b420986870d1e 0x1ec070805d07ee 0xafc06780910062)) (q (w 0x11ec182403181ca 0x1c5c00f407b880a 0x6ac0a381668123 0x173414240cf8352) (w 0x1b603687be81bb 0x51e142829f082d 0x14ea0b3c1a3003d 0x8bc0a4417582ea))) (q (q (w 0xa8c459819e8347 0x5040a584a48357 0x9c01482528283 0xa60b2801e804f) (w 0x7a0a5c593003d 0x15400f4165889e 0x7c608c814880ab 0x4b20f7c29d03dd)) (q (w 0xb2c1dc412d83ae 0x7720ebc06f11fe 0x1bc43b80570b66 0x532117c28703bb) (w 0x33c50c40ad815a 0x53610382aa819f 0x72623b81c90c1d 0x33e0988293019d)))) (q (q (q (w 0x872030c23f00c1 0x4c639187bf04ee 0x1cec22c819b0e79 0x121424384f4840f) (w 0x1edc11787be843b 0x532120c79b0e46 0xa4e1398271037e 0xa920e5c2f50395)) (q (w 0x5cc09242938526 0x6ec0df85590afa 0x49602b85b30552 0xa8e08082c30dd1) (w 0x1632155c2870ecd 0x6cc1b9814f053e 0x1cf426c81b70b4a 0x1ca439d87350e6e))) (q (q (w 0x15c32c862f0e5e 0x1cdc065873c857f 0x1b2165c73b0e6a 0x88a16cc5b90462) (w 0xf1414942cf859e 0x1c6c0e882df0462 0x16cc3d2878b0dca 0xa4e0cf85a100ae)) (q (w 0x2a3427c817f03d5 0x12ac11c823d053a 0xf2c35a86c503d7 0xcc426d84f285b7) (w 0x230431e890285bb 0x28d41f882cd071a 0x4240d38001011a 0x15ec11e84df09c2)))))))) (q (q (q (q (q (q (q (w 0x6740f6822708b2 0x19244ac863f0a76 0x67c25583f70b66 0x1ccc39b820900ae) (w 0x23628b872f0db2 0x6762b086450739 0x7b6356823f00d5 0x1e1a104c3af003d)) (q (w 0x64a11ec7a90992 0x64e018800107f6 0x5d611c852102e9 0x912095c1bf0255) (w 0x8b409542458562 0x1e3c0ee87b28257 0xb361a687aa8563 0x41c37380430ddd))) (q (q (w 0xc7c3b240438206 0x41e08381c885c3 0x1d9448482e11251 0x1cea0e4c7610eba) (w 0x1ccc39b869b046a 0x14456a8716846b 0x60c0bd81aa80a3 0x251c055417b951a)) (q (w 0x382055c75d0eca 0x1b420c1c611148e 0x10e412940a38146 0x67c31f8507071a) (w 0x19d408e86828357 0x1cac11a411d8d22 0x1ca42558642846b 0xb8e39b87330e76)))) (q (q (q (w 0x1cec41384ab02f5 0x165439786d90e6e 0x48402b862f00ce 0xba625581f682f7) (w 0x1ca433d837703e9 0xddc14d41f58e7a 0x1a443b38adb0f12 0x83c1f0429b8f72)) (q (w 0x11cc30681a70336 0x145c0ec81e70036 0x1cdc39e873b0e5a 0x7a00dc05b140e) (w 0x4bc00f416b82d6 0x13e027801e825f 0x7a025c04b003d 0x6a400f419b834a))) (q (q (w 0x5be0ca816e834b 0x7a022c045003d 0xb9400f41a7927a 0x61e0ca81868353) (w 0x7a0ecc5ed003d 0x29ec00f41e7946e 0xb9643c801e841f 0x7a175c62b003d)) (q (w 0x229c00f42ed952e 0xbce30e801e85df 0x7a17bc389003d 0x2b9c00f42f99066) (w 0xbfe567801e85fb 0x7a0aec15d003d 0x107400f43038dae 0xc3e46a801e860f))))) (q (q (q (q (w 0x7a188c89f003d 0x277400f431b8b5a 0x9760ca825c863f 0xa3a190c5d5003d) (w 0x33400f428f832a 0xc8e5aa801e819b 0x7a193c52b003d 0x20dc00f408b8116)) (q (w 0x816102801e8653 0x7a0aac155003d 0x4a400f40418082 0x306060801e8253) (w 0x7a0cac1950559 0xb1400f42ad936e 0xcae554801e858b 0x7a067c0cf003d))) (q (q (w 0x17c00f405180a2 0x17e0188000803f 0x29ac12381190565 0x672159c0671436) (w 0x19240df81bb04e2 0x8c402b82df03a6 0x73c0838528833b 0x19c0cf8a1b12b2)) (q (w 0xe2908002820f 0x3602780b70019 0x95c06d8039012d 0x1f412d8097814e) (w 0x286c09086170292 0x8c415481b100ce 0x6fe1bb824281b7 0xbf2121c0f703cd)))) (q (q (q (w 0x96e33d825785ee 0x1a440ce80450565 0x1c4377879f15c2 0xb7c0d681c104b6) (w 0x16cc10580890462 0x16cc04483c500ae 0x21c2159c20b00ae 0x6fa11bc23707fa)) (q (w 0x1ca433d84ab0382 0x8da0dfc7330e6e 0xbfc019423785aa 0xd9c001400d801a) (w 0xfe424486b304ee 0xba410c8b0d046e 0x192431785b30462 0x281c0fb80570cb2))) (q (q (w 0x67c4ac802f00b6 0x5dc0ba81248007 0x1e2c3d586a904ee 0x7dc0c9802f0006) (w 0x286c50389590392 0x67c2d986490cb2 0x3402b806700b6 0xc407281e7046a)) (q (w 0x3611882b300be 0x104c30a8ae109f1 0xdc40d685b30c5e 0xbdc11a8057108a) (w 0x38453b8017001e 0xacc01880e5009e 0x64c001402f8462 0x79c11a81c903ee)))))) (q (q (q (q (q (w 0xacc02f803101ca 0x16c50380570c92 0x10fc0e64003805e 0x6ec0f18109087a) (w 0x27cc30a81750326 0x1eac3bf875d04ee 0x1ccc372878b0f4a 0x16cc32486590006)) (q (w 0xacc006802f00ae 0x145c40640038462 0x240c3d5400d8e7a 0x744073812107aa) (w 0x192410b800d14d6 0x18fc0338a1b00ae 0x944093402f833e 0x16544a6817b0552))) (q (q (w 0x19c50d812102f2 0x41c0b98760824b 0x25c063815904a2 0x1f4092804705c6) (w 0x39409081790292 0x19c50d80570b66 0x8c4017819f12b2 0xacc02f80030976)) (q (w 0x1e9415e87aa805f 0x16cc118802f0e66 0x79a001c00300ae 0x82c03881970812) (w 0xbe13b80570b66 0x6b40e082570d1d 0x18540f38908812f 0x1edc01780e5012e)))) (q (q (q (w 0x77a017c0570b66 0x56402f828b039e 0x2cf4161828702e6 0x286c3df8277005e) (w 0x15c03385b30b2a 0x1e6c376873b0416 0x1a6a001c0030f6e 0x52403e8081063e)) (q (w 0x7040d2867b0232 0x19c50d8247035a 0x12242418502805f 0x704022867a818f) (w 0x77a017c247005e 0x41e14581cf00e6 0x27a077c0ef03cd 0x3dc07986b30b9a))) (q (q (w 0x4960e08246813f 0xb7c0d681c104b5 0xcaa093c73b0e6e 0x8c4120415981e6) (w 0x5642e6820b03a6 0x20bac4bb024e 0x82c22c8175005e 0x4040a6402f8e6e)) (q (w 0x29ac13982710272 0x19c50d81d3048e 0x7440cf863f018e 0x7bc376812c8273) (w 0x4e4118822d0452 0x15a431f80c703ba 0x4fc033819f0b66 0x124c25d802f03a2))))) (q (q (q (q (w 0x32400d402f8006 0x17c24984bb0037 0x4b6001802f0e5e 0x39409681e7006d) (w 0x1f41564037805e 0x7441188415025b 0x394096414d81ca 0x5d410a814682eb)) (q (w 0x1e1c3bc84730c1a 0x12ec064814d0dda 0x67c31f805f0926 0x29c2e6836a829b) (w 0x74411884150666 0x4c4053815482eb 0x15a40a681750896 0xbc001820b00ce))) (q (q (w 0x3ac348402f806e 0x5b436140378da6 0x1cec1e287368263 0x9cc09e414d805e) (w 0xb440cf822d0452 0x1e6c3db828d050e 0x113451e413d8dda 0x4fc2d9808882db)) (q (w 0x534017820b078a 0x12ec0a681d1027a 0x4f601780030926 0x162c15081990491) (w 0x40450280a706d6 0x1f40418a6b018e 0x67c20a8a1b0c7e 0x20e0e8805f00ce)))) (q (q (q (w 0x12ec154801b0b99 0x4f402f80030926 0x1cdc0db872f0462 0x34c30a401b805e) (w 0x9dc2de8a1b0ad2 0x8c4041801a81a7 0x141a00dc13d005e 0x15e423981c70732)) (q (w 0x1cc0a981090ab2 0x8a42b4863f04b2 0x19c0cf829f045a 0x1bb43cd81d10106) (w 0x4f402f801b0e76 0xbc00184930976 0xbe17381648037 0x254180801501c5))) (q (q (w 0x61c2188325148e 0xbc01081cb021e 0x6c105800305ce 0x6e15587608007) (w 0x48a039c2930f51 0x40403481bb04e2 0x29ac073824703a6 0x74406380671436)) (q (w 0x16cc095819f0c7e 0x372034c2c900ae 0x5f2041c0a7016e 0x13c177809100fa) (w 0x1f40a340dd8006 0x39407080df014e 0x42613f8a7c8203 0x63c11481bb02bd))))))) (q (q (q (q (q (q (w 0x2764015810903a6 0x1cdc095873d0046 0x1cbc39986550e6a 0x1bc31080570b66) (w 0x20c06e402b8006 0xac0e880671436 0x1eac2bb868681bb 0x2ac16c80688213)) (q (w 0x141c03786210416 0xc0cf863f08e2 0xac4084806983a2 0xc06e808302aa) (w 0x16cc10580890056 0x14f404f40ab80ae 0x2ac0018051019a 0xa1204fc02b03a2))) (q (q (w 0x15c2d982a50132 0x74400180670ad2 0x82c03480728133 0xac001809f0562) (w 0x15c2d9820b0112 0x101c1bb83968057 0x40401c80450626 0x11640064069875a)) (q (w 0x15c324820b0e76 0x3940018050801b 0x39c041833280e7 0x19c50d820b05b2) (w 0x20e001802b001a 0x1cc041806903ad 0xc402f800d03a2 0x16c2ee820b0056)))) (q (q (q (w 0xae001819f0c7e 0x48432b829d14d5 0x76a018c1d105a6 0x1a60ad83ff06a6) (w 0x15c2d9820b056d 0xc416640738006 0x17a018c1d102b6 0x34c13b8121020e)) (q (w 0x1b9c3d987a300e6 0x340e880c70062 0x286c2b4863f0056 0xc033819f0b2a) (w 0x9d407786d0801b 0x4e411880991212 0xae00681270926 0xfdc21d80d10425))) (q (q (w 0xb2c1038a150542 0x1964072820b0e76 0xc39a802b00ae 0x402018c73d0e6e) (w 0xae018802b0096 0xfa2018c1030545 0x8a439e84d90502 0x6dc41682d1078a)) (q (w 0x124c36c87350e6e 0x15c31785b3001a 0x9ea006c0030056 0x1eca039c7ad036e) (w 0x74406387ad045e 0x20b2041c19f0c7e 0x56c1a687b905b2 0x82c00681d10106))))) (q (q (q (q (w 0xc01580570b66 0x6cc19a814e801b 0x136439d8459142a 0x1cdc39e81b70b4a) (w 0x18bc105872f0e6a 0x165401880570cb2 0x20e015800300ce 0x16cc10582d91695)) (q (w 0x1a4041800300ae 0x44c0158083001a 0x286c2b4800d0106 0x1cea006c02b00ce) (w 0xae39b8127078a 0x11403e81f10121 0x18d433d804585fa 0x82c22c80510e52))) (q (q (w 0xc39a873d09b2 0x15c033862f1436 0x14601580e50e6e 0x13643178aaf0e75) (w 0x1cd4399873d00ae 0x1a639b80510006 0xec1bb84bd0619 0xafa041c11f0c6a)) (q (w 0x1cf410983711116 0xac02881b700d2 0xc36c87350e6e 0x1e7c570819c8057) (w 0x3416c806d00e2 0x15c2d980890086 0x10e01580030416 0x16cc04482d90519)))) (q (q (q (w 0x5a40bb405180ae 0x4ac35980010ab2 0x1e7c07787bf02b2 0x9cc2e680890dde) (w 0x16cc50d827704e2 0x124c02b806703a6 0xac10582d90086 0x82c02840438006)) (q (w 0x1a42021c0030086 0x1b2a028c7b30106 0x112034c68901d6 0x11600180671436) (w 0x1b602180e503cd 0x1c634880ed0d65 0x1c430a804b0529 0x11409681490232))) (q (q (w 0x82c16c80e500da 0x286c02b85b30056 0x1b6001804300ce 0x22607281e70825) (w 0x82c16c806d008a 0x1b32022c0430006 0x97a036c6ad01d2 0x4140ef841500ca)) (q (w 0x183c23a8253004a 0xb0c08d85610ab2 0x1e7c4878657107a 0x18545a5827104e6) (w 0xac00681b702e6 0x165401880570b66 0x96022800300ce 0x15e423a80270209)))))) (q (q (q (q (q (w 0x187c0d781b1062a 0x83413c834d01b6 0x1eb440887b704ee 0xb6401287930f72) (w 0x394015800d0416 0x19c2ca80310ad2 0xe02280030086 0x2754230400d80c6)) (q (w 0x67c31f805b0bfe 0x961ca806f0c42 0x9e3d980a100ed 0x1cdc33d857b0249) (w 0x10e162800c8057 0x10e02182090019 0x340478b2f0179 0x7543264045809a))) (q (q (w 0x3e4015894d051e 0xae0708b2f1536 0x19614682210585 0x23c026802b0085) (w 0x714032402b801a 0x1edc40787b1078e 0x1d4053802b0e76 0x10c0338595011e)) (q (w 0x108a015c00d008a 0x6f40154043810e 0x21c18f402b801a 0xfc4a68422808b) (w 0xbb2026c0930072 0x1964bb824d02e2 0x1cf203ac04b019d 0x1b42046c73b011a)))) (q (q (q (w 0x24604b868f06da 0x2c0c780610091 0x4fc2d982430b9a 0x12604680c90122) (w 0x1a3c36881c103a9 0x24604782fc80c3 0x32024c00d0092 0x3c433d4097803e)) (q (w 0xac39d87290e66 0xdec18e80048133 0x13e401282dd02fe 0x11c41f38a8d031e) (w 0x1d7c3ab81c10496 0x1bc01580030cfe 0x19c2de89391192 0x68440284ab0f8a))) (q (q (w 0x1430480d4800b 0x201446484ab058a 0x2cbc36840058342 0x70412a836d0072) (w 0xac00287650d1e 0x3bc354400585fa 0x91c0c7823f1176 0x143d486870382)) (q (w 0x68446482fd0132 0x1d5c17083a8800b 0x8f455f83d6804b 0x9607d802505aa) (w 0x8ec002807d010e 0x281c31f80970002 0xac024805b033e 0x6b41674005801a))))) (q (q (q (q (w 0x21c55c824e8073 0x80408c833d00fa 0x42f282c50f5a 0xac3b0800d003e) (w 0x1600287b70f4a 0x7e0e088bb031d 0xac33f861904c1 0x4dc0fc80648093)) (q (w 0x24c05988ab13e2 0x1960018063052e 0x1cec39a84ab03e9 0x3416280910056) (w 0x12c54e867280df 0x12ac15d80fd07fa 0x23243248a0700c2 0x68402b805b0092))) (q (q (w 0x244000806f08f6 0x19400682c50192 0x7c3434049800a 0x3404880c90092) (w 0x1ac11382f2803f 0xc00f871f0192 0x12604782ac803f 0x15ec29f406181e6)) (q (w 0xbf402280930e56 0x1cec39980990956 0x1960e28110808b 0x9c43681c10239) (w 0x19c2b485bd0b9a 0x16c2ff80570cb2 0x68446480450122 0x7c16280570c92)))) (q (q (q (w 0x1bf2013c00d00c2 0x8e4185836b02ae 0x4ec18b80af0ac6 0x1e0c3db87ad10da) (w 0x1ac3c987370ec2 0x18401383cb0d9a 0x17fc03385bd0006 0x3401582c500b6)) (q (w 0x32002c005003e 0x193451f401f965a 0x108c1d18447165e 0x340158093009a) (w 0x12013c005129a 0x116046802b0036 0x3cc22680b70531 0x1b4430482da80d7))) (q (q (w 0x11408482d500d6 0x201409f862f00ee 0x402d8a070342 0x91c12e8275004e) (w 0x2340338005129a 0x179403583ca808b 0x9d40138001008a 0x19c123825d140e)) (q (w 0x7c4a6808d00b6 0x10a013c0050056 0x19ec31c857b0076 0x1cec3948099037e) (w 0x2534006802b0e6e 0xac00d4043800a 0x140068b2d0086 0x2409b807a8037))))))))) (q (q (q (q (q (q (q (w 0x72004c2970126 0x1ac368867506ee 0x16c12e8a0704ea 0x424002894d05aa) (w 0x2400080430036 0x1ee40068027165a 0x2cb44a6804300ee 0x4ca004c00d000a)) (q (w 0x6e168828d04ea 0x2324084829b03d5 0x2cbc00d401d8342 0x24c033804d03fa) (w 0x6e0068043000a 0x874018801d1561 0xa34464888310de 0x253401581a105a2))) (q (q (w 0x40028043050e 0x1dc3dc401b8036 0x253400d8737003b 0x160048005003e) (w 0x1403085cd0489 0x21c0f64009801a 0x18400487b700ea 0x842004c005001a)) (q (w 0x19ec39e87350382 0xa3200dc02b0e52 0x240068005085e 0x1cdc4a6801c800b) (w 0x340048005165a 0x1aac11f8b4a800b 0x39402440098f62 0x36002800300c6)))) (q (q (q (w 0x19cc34f84ab0455 0x1a4200ec23f0d52 0x185457087670456 0x15c46485b30132) (w 0x89c013c02b0342 0x18c07281911632 0x7455840318006 0xc40d0802710de)) (q (w 0x2534002802b00be 0x22006c00d003e 0xaa42d9822701fe 0x1d2004c05700ce) (w 0x760308033010e 0x6c13b83c70f65 0x89406181c50552 0x89c18c81350026))) (q (q (w 0x8cc0c88a0f014e 0x744a680e5010e 0x140018063001a 0xc640064027803e) (w 0x82015c00300c6 0x9dc00440318192 0xcc03880310036 0x744a680270056)) (q (w 0x14031800d003e 0x18543dc40098006 0x15c11185b3044e 0x253404381910022) (w 0x39400f80890826 0xc00280630e6e 0x6b413e40038012 0x1ea401187be800b))))) (q (q (q (q (w 0x6e42cf83cc8013 0x192438e87b10f66 0x243db400d80ae 0x32c15287248013) (w 0x18dc0f2826c8037 0x11c43d5401d8006 0x8e0b58002803f 0xa013c0bb0005)) (q (w 0x2d4001402b84ca 0x10e13380028063 0xa022c26b0005 0x784001404d84d2) (w 0xa6014800280c3 0xa035c3090005 0xb94001406f8352 0x1d6175800280e3))) (q (q (w 0xa03bc5f50005 0x2d7c001407b82ba 0x23618180028113 0xa048c3070005) (w 0xc6c0014093954e 0x2660a58002812f 0xa04fc0bf0005 0xc8400140a18512)) (q (w 0x2be19180028157 0xa059c3270005 0x814001408b8116 0x2de4d88002816b) (w 0xa05dc9e50005 0x30400140bd856a 0x3062298002817f 0xa061c8a30005)))) (q (q (q (w 0x64187400380aa 0x1c7a00cc04f0652 0x1e0a00dc01b054a 0x1c202ac7570c8e) (w 0x164070407185f6 0x26417c80b50386 0xc44027818d0156 0xbec011809700e2)) (q (w 0x13c1e481d880b3 0x1c602780e1016a 0x25e047804b01c5 0x7140d58903003d) (w 0x2400d826f009a 0x18fc02b85b3001a 0x28b404a4009833e 0xbd421a401b8162))) (q (q (w 0x13c00d401f8892 0x5b200dc01f02c2 0x62405980af05e2 0x24404680110336) (w 0x2ba001c0230006 0xd421a408d85f6 0x9c02782ef1302 0x5441c68008806b)) (q (w 0x23401a801d11be 0x1400c4009804e 0x1602c807101ee 0x118400584410581) (w 0x660538031022a 0x3cc20481850145 0x5545a0829b01ee 0x201400280550032)))))) (q (q (q (q (q (w 0x6842d986490bfe 0x164006805700b6 0x1605e80010012 0x9c004c04b01bd) (w 0x20405c86b0801b 0x12c061401981ae 0x61456d401d80fa 0x2c03382a70b7a)) (q (w 0x3cc204838d003a 0x7c23d800d060a 0x4013801b0006 0x5e2001c005017a) (w 0x69c02181c5005a 0x46404c80230386 0xbf454d857300ea 0x18c107804b016a))) (q (q (w 0x154c38f400d8046 0x7603281e88037 0x19242b9801b055a 0x27a2011c0bd00ae) (w 0x286c000801900ca 0x19242b9801b00ce 0x3e4011401980ae 0x1405e82430032)) (q (w 0xe006847b0006 0xc002c0e50011 0x3605a82ac8013 0x9423d85730039) (w 0x281c03182ad00fa 0x394038800d00b6 0x90c00480270006 0x25c001c0bd0002)))) (q (q (q (w 0x4bc0158b788013 0xe2004c0030012 0x12c024816701ca 0xc0978009011e) (w 0x1c7c15287b68007 0x1e0c26c80408013 0x363c087890d06 0x38c03780170281)) (q (w 0xa408b804b02ca 0x58c00440198006 0xc00c81288013 0x16cc00280088033) (w 0x1ec137815500ae 0xc00c810d017e 0xc0148128800b 0x39454d818a8013))) (q (q (w 0x45c0a08017055a 0x594025806f035a 0x2409480570b66 0x2bd435540098006) (w 0xa44006824701d2 0x1b7402980f50ae6 0x6b40d089390012 0x5940a8806f08de)) (q (w 0x2c094804b0406 0x9c01880bf005e 0xe0458003000a 0x1605b8b110099) (w 0x264d681a30d3d 0x37a006c16f0089 0x16ac3484017807e 0x15cc00cc3df03a6))))) (q (q (q (q (w 0x1a0422f86a08037 0x1443dc401d8eee 0x8fc34740238ece 0x640c081b50ce6) (w 0xb1c02b86490146 0x5a014c019004b 0x3cc00d401781f2 0x6e00b80031682)) (q (w 0x5c5a080f30031 0xb5c2d380d88057 0x72016c0e300ba 0x30400b802d0052) (w 0x6c04780e30026 0x7ec00640138006 0x304590822512ee 0x3604780e30022))) (q (q (w 0x3400e80250055 0x6c04780c10026 0x363fb8003002e 0x32009c0830b71) (w 0x181c04d400d8152 0x284c2b9828d0037 0x3e400680310006 0x16f40628144803b)) (q (w 0x2c0338115036e 0x15cc03f805f00da 0xc07c801d1426 0x340138031014e) (w 0x640c082c6803b 0xc4019894d0016 0x760068003003a 0xa7414185cf00c5)))) (q (q (q (w 0x16f400c84570782 0x2b4005402580ce 0x17c22580370262 0x942ff86590053) (w 0x230a012c5a900ae 0x29404e821b081e 0x89c01480188057 0x15c2ff86590056)) (q (w 0x1c00880250b52 0xc04280f51536 0x3dc00680270062 0x4c2f04007803a) (w 0x2534039810b048e 0x16542de85a90bba 0x3602b862f00ce 0x3e1c2800f008d))) (q (q (w 0x12009c03d0005 0x5240e282630076 0x9c00189e90012 0x1aa40a18672800b) (w 0x2606b80810d3e 0xc0400a80110185 0x7c2d3809505ce 0x12008c007004e)) (q (w 0x2534004818b111e 0x9c00b80030ae6 0x4400382af0002 0xc010803c8003) (w 0x24a000c001000e 0xb542cb400581ca 0x3a404086c90d7e 0x52459e807700be))))))) (q (q (q (q (w 0x20403381951436 0x190a004c00300be 0x1aa40cf84ab12b2 0x2434f86b10d5a) (w 0x84001805f0ae6 0x18c0038001000a 0x5c054800c8003 0x160018001004e)) (q (w 0x7fc45f80791681 0x6c01880168013 0x4001828d001a 0xc405440118ae6) (w 0x314004401580da 0x5cc03b807f0016 0x16c2d985ff002a 0x400880e500ae))) (q (q (w 0x62b980050006 0x1f8c411828d03e5 0x14cc07c85b3129a 0x176c08c822701c2) (w 0x23c03580c1043e 0x4003800300c2 0x23c05080e0800b 0x400280e5000e)) (q (w 0xa3405d86068003 0x27c2b9809b051e 0x40018007069e 0x2240078032800b) (w 0x6000800501ca 0x1600382e70305 0x12004c0f50001 0x4c002c00101ee)))) (q (q (q (w 0xc004800c8017 0x407b8a770016 0x19fc33886868017 0x1afa006c68b04c6) (w 0x3ac36686c90286 0x20c33a400f80be 0xaa430381ff0506 0x8c22580690462)) (q (w 0x684464886f1106 0x14004894d00ee 0x16001800b00c6 0x112c00782b90019) (w 0x1403b806300be 0x29dc00580090006 0x2a6a001c00101ee 0x1c00180870142))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h67 h69 h79 h95 h96 h97 h111 h112 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1325 82),Z2243,Z3741⟩,⟨Z522,(R u32 Z1515 32),Z2541,Z3907⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z4028⟩,⟨(R u82 Z1103 82),Z2041,Z3505,Z4128⟩⟩,⟨⟨(R Z193 u66 66),(R Z1391 u123 123),Z2294,Z3803⟩,⟨Z614,(R u32 Z1620 32),(R (R Z2642 u119 119) u123 123),Z3929⟩,⟨Z935,Z1880,Z2978,Z4047⟩,⟨(R Z1155 u55 55),Z2093,Z3575,(R Z4152 u126 126)⟩⟩,⟨⟨(R u67 Z332 67),Z1423,Z2339,Z3840⟩,⟨Z674,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3950⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),Z3194,Z4081⟩,⟨(R u32 Z1202 32),(R u98 Z2151 98),Z3632,(R u32 Z1202 32)⟩⟩,⟨⟨Z404,Z1478,(R u112 Z2476 112),Z3877⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1780,Z2768,Z3997⟩,⟨Z1046,(R Z1984 u55 55),Z3328,(R Z4110 u120 120)⟩,⟨Z1274,(R Z2193 u59 59),Z3691,Z1274⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u82 Z1334 82),(R u112 Z2254 112),Z3763⟩,⟨(R u79 Z545 79),(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2561 18) 34),Z3913⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),Z2948,(R Z4032 u124 124)⟩,⟨(R u82 Z1113 82),(R u112 Z2055 112),Z3525,(R Z4132 u126 126)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1395 32),(R Z2302 u61 61),Z3809⟩,⟨Z624,(R (R u32 Z1630 32) u64 64),Z2647,Z3934⟩,⟨Z950,(R (R Z1900 u69 69) u97 97),Z2990,Z4053⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2114 u73 73) u97 97),Z3591,(R Z4156 u124 124)⟩⟩,⟨⟨Z336,(R (R Z1443 u96 96) u124 124),(R u112 Z2356 112),Z3858⟩,⟨Z695,(R u98 Z1742 98),Z2732,Z3955⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),Z4091⟩,⟨Z1239,(R u98 Z2160 98),Z3639,Z1239⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),(R u128 (R u112 Z2480 112) 128),Z3882⟩,⟨(R u32 Z789 32),(R u67 Z1790 67),(R (R Z2805 u120 120) u126 126),(R Z4009 u120 120)⟩,⟨Z1058,(R (R Z2005 u111 111) u119 119),Z3339,Z4114⟩,⟨Z1288,Z2200,Z3703,Z1288⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z1363 u59 59),(R u112 Z2267 112),Z3784⟩,⟨(R u79 (R u67 Z556 67) 79),(R u63 Z1566 63),(R u98 (R u82 Z2587 82) 98),(R Z3917 u126 126)⟩,⟨(R u82 Z910 82),Z1852,(R (R Z2961 u123 123) u125 125),Z4038⟩,⟨(R u82 Z1120 82),Z2067,Z3540,Z4144⟩⟩,⟨⟨Z288,(R u32 Z1401 32),Z2320,Z3827⟩,⟨Z637,(R u34 (R u1 Z1666 1) 34),Z2656,(R Z3938 u124 124)⟩,⟨Z961,(R u34 Z1906 34),Z3085,Z4058⟩,⟨(R u32 Z1187 32),(R u34 Z2119 34),Z3613,(R Z4160 u124 124)⟩⟩,⟨⟨(R u79 Z346 79),Z1452,(R u112 Z2370 112),Z3862⟩,⟨Z722,Z1752,(R (R Z2748 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨Z1023,Z1959,(R u63 Z3246 63),(R Z4099 u124 124)⟩,⟨Z1248,Z2171,Z3661,Z1248⟩⟩,⟨⟨Z460,(R u32 Z1501 32),Z2499,Z3886⟩,⟨(R u79 Z805 79),(R u34 Z1800 34),Z2878,Z4017⟩,⟨(R (R Z1074 u69 69) u81 81),Z2011,Z3488,Z4119⟩,⟨(R u18 Z1302 18),(R (R Z2219 u111 111) u123 123),Z3721,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1369,Z2278,Z3791⟩,⟨Z569,(R u32 Z1608 32),(R (R Z2619 u55 55) u59 59),Z3923⟩,⟨Z917,Z1867,Z2968,Z4043⟩,⟨Z1141,Z2080,Z3559,Z4148⟩⟩,⟨⟨Z300,(R u32 Z1407 32),(R (R Z2328 u111 111) u125 125),Z3832⟩,⟨Z654,(R u34 Z1715 34),(R (R Z2699 u120 120) u124 124),Z3944⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64),Z4062⟩,⟨Z1192,(R u34 Z2131 34),Z3617,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨Z399,(R Z1469 u61 61),(R u63 Z2399 63),Z3873⟩,⟨(R u79 Z761 79),(R Z1770 u3 3),Z2755,Z3985⟩,⟨Z1037,(R Z1979 u55 55),Z3319,Z4106⟩,⟨Z1260,Z2177,Z3682,Z1260⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1507,Z2525,Z3901⟩,⟨(R u112 (R u79 Z812 79) 112),(R u34 Z1811 34),(R (R Z2884 u55 55) u64 64),Z4023⟩,⟨(R u18 Z1081 18),Z2027,Z3495,(R Z4123 u126 126)⟩,⟨(R u82 Z1316 82),Z2226,Z3735,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u82 Z1329 82),(R Z2245 u48 48),Z3745⟩,⟨Z528,(R u32 Z1516 32),(R u34 (R u18 Z2551 18) 34),Z3908⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z4029⟩,⟨(R u82 Z1107 82),(R u112 Z2042 112),Z3510,(R Z4129 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1392 u95 95) u123 123),(R Z2297 u61 61),Z3805⟩,⟨Z615,(R u32 Z1623 32),(R Z2644 u123 123),Z3930⟩,⟨(R Z938 u3 3),Z1881,Z2981,(R Z4048 u124 124)⟩,⟨(R Z1176 u95 95),Z2096,Z3577,Z4153⟩⟩,⟨⟨(R u67 Z333 67),Z1428,Z2348,Z3848⟩,⟨Z675,(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61),Z3951⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z3195,Z4083⟩,⟨(R (R Z1234 u96 96) u120 120),(R u98 Z2152 98),Z3633,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z1479,(R u128 (R u112 Z2477 112) 128),Z3879⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u67 Z1781 67),Z2778,Z4002⟩,⟨Z1048,Z1985,Z3331,Z4111⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2195 u59 59),Z3694,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1341,(R u112 Z2256 112),Z3765⟩,⟨(R u67 Z546 67),(R u63 (R u32 Z1557 32) 63),(R u98 (R u82 Z2577 82) 98),(R Z3914 u120 120)⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z2958,(R Z4033 u126 126)⟩,⟨(R u82 Z1114 82),(R Z2060 u120 120),Z3536,Z4141⟩⟩,⟨⟨(R u1 Z213 1),Z1398,Z2307,Z3813⟩,⟨Z625,(R (R u32 Z1631 32) u64 64),Z2652,Z3935⟩,⟨(R u67 Z951 67),(R (R Z1901 u69 69) u97 97),Z2991,Z4054⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),Z3593,(R Z4157 u126 126)⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R (R Z1445 u96 96) u124 124),(R u112 Z2357 112),Z3859⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736,Z3956⟩,⟨(R u82 Z1009 82),(R u98 Z1950 98),(R (R Z3200 u61 61) u64 64),Z4093⟩,⟨Z1241,(R u98 Z2161 98),Z3641,Z1241⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),(R u128 (R u112 Z2481 112) 128),Z3883⟩,⟨(R u32 Z791 32),(R u67 Z1791 67),Z2871,Z4011⟩,⟨Z1064,(R (R Z2008 u111 111) u119 119),Z3341,Z4116⟩,⟨(R u18 Z1290 18),Z2205,Z3716,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z1364 u59 59),(R Z2273 u124 124),Z3786⟩,⟨(R u79 Z557 79),(R u63 Z1568 63),Z2594,Z3918⟩,⟨(R u82 Z912 82),Z1854,(R (R Z2964 u123 123) u125 125),Z4039⟩,⟨(R u82 Z1121 82),Z2070,Z3542,(R Z4145 u120 120)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1403,(R (R Z2323 u111 111) u125 125),Z3828⟩,⟨Z638,(R u34 (R u1 Z1668 1) 34),Z2664,(R Z3939 u126 126)⟩,⟨(R u67 Z962 67),(R u34 Z1910 34),Z3086,Z4059⟩,⟨Z1189,(R u34 Z2122 34),Z3614,(R Z4161 u126 126)⟩⟩,⟨⟨Z353,Z1453,(R Z2380 u126 126),Z3864⟩,⟨(R u79 Z751 79),Z1754,(R (R Z2750 u119 119) u125 125),(R Z3960 u126 126)⟩,⟨Z1025,Z1960,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z4101 u126 126)⟩,⟨Z1254,Z2172,Z3665,Z1254⟩⟩,⟨⟨Z469,(R u32 Z1502 32),Z2511,Z3895⟩,⟨(R u112 (R u79 Z807 79) 112),(R u34 Z1801 34),(R (R Z2880 u55 55) u64 64),Z4018⟩,⟨(R (R Z1075 u69 69) u81 81),Z2014,Z3489,(R Z4120 u120 120)⟩,⟨(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3722,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z1388 u95 95),Z2281,Z3792⟩,⟨Z572,(R u32 Z1611 32),(R (R Z2620 u55 55) u59 59),Z3924⟩,⟨Z922,Z1868,Z2969,Z4044⟩,⟨(R Z1151 u55 55),Z2083,Z3564,(R Z4149 u124 124)⟩⟩,⟨⟨Z310,(R u32 Z1411 32),Z2329,Z3833⟩,⟨(R u79 Z660 79),(R u34 Z1719 34),Z2700,Z3945⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R (R Z3093 u59 59) u64 64),(R Z4063 u124 124)⟩,⟨(R u32 Z1197 32),(R u34 Z2134 34),Z3618,(R Z4165 u124 124)⟩⟩,⟨⟨Z400,(R Z1470 u61 61),(R (R Z2404 u15 15) u48 48),Z3874⟩,⟨(R (R u79 Z772 79) u111 111),Z1777,Z2756,Z3989⟩,⟨Z1038,(R Z1981 u55 55),Z3324,Z4107⟩,⟨Z1262,Z2179,Z3684,Z1262⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1509,(R (R Z2537 u81 81) u97 97),Z3902⟩,⟨(R u112 Z816 112),(R u34 Z1813 34),Z2912,Z4024⟩,⟨(R u18 Z1083 18),Z2030,Z3496,Z4125⟩,⟨(R u82 Z1319 82),Z2231,Z3737,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u82 Z1331 82),(R u112 Z2250 112),Z3752⟩,⟨(R u79 (R u67 Z543 67) 79),Z1534,(R u34 (R u18 Z2557 18) 34),Z3911⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),(R Z4030 u120 120)⟩,⟨(R u82 Z1108 82),(R u112 Z2046 112),Z3517,Z4130⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),(R Z2299 u61 61),Z3806⟩,⟨Z616,(R (R u32 Z1628 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3932⟩,⟨(R Z940 u3 3),Z1886,Z2984,(R Z4049 u126 126)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2102,Z3579,(R Z4154 u120 120)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1441 u96 96),Z2349,Z3849⟩,⟨Z687,(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3953⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),Z3196,Z4087⟩,⟨Z1235,(R u98 Z2154 98),Z3635,Z1235⟩⟩,⟨⟨(R u1 Z417 1),Z1490,(R u128 (R u112 Z2478 112) 128),Z3880⟩,⟨Z777,(R u67 Z1782 67),Z2789,Z4005⟩,⟨Z1051,Z1988,Z3333,(R Z4112 u124 124)⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2196 u59 59),Z3697,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1343,Z2258,Z3773⟩,⟨Z548,(R u63 (R u32 Z1560 32) 63),(R u98 (R u82 Z2583 82) 98),Z3915⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨(R u82 Z1115 82),Z2064,Z3538,Z4142⟩⟩,⟨⟨Z249,(R u32 Z1399 32),Z2309,Z3823⟩,⟨Z627,(R (R u32 Z1632 32) u64 64),Z2653,(R Z3936 u120 120)⟩,⟨Z952,(R (R Z1903 u69 69) u97 97),Z3001,Z4055⟩,⟨Z1182,(R (R Z2116 u73 73) u97 97),Z3594,(R Z4158 u120 120)⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),(R (R Z1446 u96 96) u124 124),(R u112 Z2359 112),Z3860⟩,⟨Z720,Z1746,Z2745,(R Z3957 u120 120)⟩,⟨(R u82 Z1011 82),Z1955,(R (R Z3201 u61 61) u64 64),(R Z4095 u120 120)⟩,⟨Z1242,(R u98 Z2163 98),Z3644,Z1242⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1499 u95 95) u125 125),(R u112 (R Z2483 u111 111) 112),Z3884⟩,⟨(R u32 Z794 32),(R u67 Z1792 67),Z2872,(R Z4013 u124 124)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2009 u111 111) u119 119),Z3456,Z4117⟩,⟨(R u18 Z1293 18),Z2211,Z3718,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z1366 u59 59),Z2276,Z3787⟩,⟨(R u67 Z558 67),(R u63 Z1571 63),(R (R Z2615 u55 55) u59 59),Z3920⟩,⟨(R u82 Z914 82),Z1860,Z2965,Z4040⟩,⟨Z1129,Z2076,Z3543,(R Z4146 u120 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1404,(R (R Z2325 u111 111) u125 125),Z3829⟩,⟨(R u79 Z647 79),(R u34 (R u1 Z1669 1) 34),Z2665,Z3941⟩,⟨(R u67 Z963 67),(R u34 Z1916 34),Z3087,Z4060⟩,⟨(R u32 Z1190 32),(R u34 Z2125 34),Z3615,(R Z4162 u120 120)⟩⟩,⟨⟨Z362,Z1455,(R u63 Z2394 63),Z3866⟩,⟨(R u79 Z752 79),Z1763,(R (R Z2752 u119 119) u125 125),Z3981⟩,⟨Z1027,Z1963,Z3317,Z4103⟩,⟨Z1256,Z2174,Z3670,Z1256⟩⟩,⟨⟨Z471,(R u32 Z1503 32),Z2512,Z3896⟩,⟨(R u79 Z808 79),(R u34 Z1802 34),(R (R Z2881 u55 55) u64 64),Z4020⟩,⟨Z1076,Z2017,Z3491,Z4121⟩,⟨(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3732,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1389 u95 95) u123 123),Z2283,Z3800⟩,⟨Z612,(R u32 Z1617 32),Z2636,Z3926⟩,⟨Z924,Z1872,Z2972,Z4045⟩,⟨(R Z1153 u55 55),Z2086,Z3572,(R Z4150 u124 124)⟩⟩,⟨⟨Z316,(R u32 Z1412 32),Z2335,Z3835⟩,⟨(R (R Z669 u69 69) u73 73),(R u34 (R Z1729 u2 2) 34),Z2710,Z3947⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R (R Z3094 u59 59) u64 64),(R Z4064 u126 126)⟩,⟨(R u32 Z1199 32),(R u98 Z2145 98),Z3619,(R Z4166 u126 126)⟩⟩,⟨⟨Z401,(R Z1471 u61 61),(R u128 (R u112 Z2473 112) 128),Z3875⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1778,Z2757,Z3993⟩,⟨Z1043,(R Z1982 u55 55),Z3325,Z4108⟩,⟨Z1265,Z2183,Z3686,Z1265⟩⟩,⟨⟨Z512,Z1510,(R (R Z2538 u81 81) u97 97),Z3904⟩,⟨(R u112 Z818 112),(R u98 Z1826 98),Z2920,Z4026⟩,⟨(R u18 Z1087 18),(R Z2033 u48 48),Z3498,Z4126⟩,⟨(R u82 Z1322 82),Z2233,Z3738,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u82 Z1332 82),Z2253,Z3756⟩,⟨(R u79 Z544 79),(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2560 18) 34),Z3912⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z4031⟩,⟨(R u82 Z1109 82),(R u112 Z2052 112),Z3521,(R Z4131 u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z1394,(R Z2300 u61 61),Z3808⟩,⟨Z618,(R (R u32 Z1629 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3933⟩,⟨Z948,Z1892,Z2989,Z4051⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2112 u73 73) u97 97),Z3589,Z4155⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1442 u96 96) u124 124),(R Z2351 u48 48),Z3854⟩,⟨Z694,(R u98 Z1740 98),(R (R Z2726 u55 55) u61 61),Z3954⟩,⟨(R u82 Z1007 82),(R u98 Z1944 98),(R (R Z3198 u61 61) u64 64),Z4088⟩,⟨Z1236,(R u98 Z2157 98),Z3637,Z1236⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1495 u95 95) u125 125),(R u112 Z2479 112),Z3881⟩,⟨Z788,Z1789,(R (R Z2800 u120 120) u126 126),Z4007⟩,⟨Z1053,Z1991,Z3335,(R Z4113 u126 126)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2198,Z3699,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1344,(R u112 Z2262 112),Z3774⟩,⟨(R u79 (R u67 Z555 67) 79),(R u63 (R u32 Z1562 32) 63),(R u98 (R u82 Z2586 82) 98),(R Z3916 u124 124)⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4036⟩,⟨(R u82 Z1119 82),Z2065,Z3539,Z4143⟩⟩,⟨⟨Z261,(R u32 Z1400 32),Z2311,Z3826⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2654,Z3937⟩,⟨(R u67 Z960 67),Z1905,(R (R Z3017 u124 124) u126 126),Z4057⟩,⟨(R u32 Z1184 32),Z2117,Z3596,Z4159⟩⟩,⟨⟨(R u67 Z345 67),Z1447,(R u112 Z2368 112),Z3861⟩,⟨Z721,Z1751,(R (R Z2747 u119 119) u125 125),Z3958⟩,⟨(R u82 Z1012 82),Z1958,(R Z3203 u64 64),Z4097⟩,⟨Z1247,Z2170,Z3649,Z1247⟩⟩,⟨⟨(R u1 Z426 1),Z1500,Z2488,Z3885⟩,⟨(R u79 Z804 79),Z1799,Z2875,(R Z4015 u126 126)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2010 u111 111) u119 119),Z3458,Z4118⟩,⟨(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3719,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z1367 u59 59),Z2277,Z3789⟩,⟨Z565,(R u32 Z1607 32),(R (R Z2616 u55 55) u59 59),Z3922⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1866,Z2966,Z4042⟩,⟨Z1130,Z2077,Z3553,Z4147⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u32 Z1406 32),(R (R Z2326 u111 111) u125 125),Z3830⟩,⟨(R u79 Z648 79),(R u34 Z1714 34),Z2671,Z3943⟩,⟨Z970,(R u34 Z1917 34),Z3091,(R Z4061 u120 120)⟩,⟨(R u32 Z1191 32),(R u34 Z2128 34),Z3616,(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨Z397,Z1464,(R u63 Z2396 63),Z3868⟩,⟨(R u79 Z755 79),(R Z1768 u3 3),Z2753,Z3983⟩,⟨Z1032,Z1973,Z3318,Z4104⟩,⟨Z1259,Z2175,Z3680,Z1259⟩⟩,⟨⟨Z498,(R u32 Z1504 32),Z2513,Z3900⟩,⟨(R u112 (R u79 Z810 79) 112),(R u34 Z1810 34),(R (R Z2883 u55 55) u64 64),Z4022⟩,⟨(R u18 Z1077 18),Z2021,Z3493,(R Z4122 u124 124)⟩,⟨Z1311,Z2223,Z3733,Z1311⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z1390 u95 95) u123 123),Z2287,Z3801⟩,⟨Z613,(R u32 Z1618 32),(R (R Z2641 u119 119) u123 123),Z3928⟩,⟨Z926,Z1874,Z2977,(R Z4046 u120 120)⟩,⟨(R Z1154 u55 55),Z2091,Z3574,(R Z4151 u126 126)⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),(R u32 Z1413 32),Z2337,Z3837⟩,⟨Z671,(R u98 Z1735 98),Z2719,Z3949⟩,⟨Z995,(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64),Z4079⟩,⟨(R u32 Z1200 32),(R u98 Z2148 98),Z3620,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨Z403,(R Z1473 u61 61),(R u128 (R u112 Z2475 112) 128),Z3876⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u67 Z1779 67),Z2767,Z3995⟩,⟨Z1044,(R Z1983 u55 55),Z3327,Z4109⟩,⟨Z1268,(R Z2191 u59 59),Z3688,Z1268⟩⟩,⟨⟨Z515,(R u32 Z1513 32),(R (R Z2539 u81 81) u97 97),Z3906⟩,⟨(R u112 Z821 112),(R u98 Z1827 98),Z2921,Z4027⟩,⟨(R u18 Z1094 18),(R u112 Z2039 112),Z3500,Z4127⟩,⟨(R u82 Z1323 82),Z2239,Z3739,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
