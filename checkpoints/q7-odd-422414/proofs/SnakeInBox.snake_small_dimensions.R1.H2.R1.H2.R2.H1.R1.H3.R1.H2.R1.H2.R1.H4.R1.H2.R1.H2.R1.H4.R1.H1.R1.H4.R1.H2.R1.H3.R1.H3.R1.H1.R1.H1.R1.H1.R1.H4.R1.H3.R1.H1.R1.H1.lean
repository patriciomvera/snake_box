import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 797232803100295312) (lf 14698569883) (lf 3162467)) (node (lf 13892968591) (lf 136901614280857) (lf 15906726091) (lf 1245208)) (node (lf 8117414157133615890572) (lf 7047159881) (lf 139104933028053) (lf 131956831289446)) (node (lf 58827831861259) (lf 941365585509941392) (lf 3482023) (lf 58827831861259))) (node (node (lf 891803995215036551) (lf 102816619585683) (lf 194620672491619) (lf 3506539)) (node (lf 10403094675) (lf 4094124077) (lf 132507057873101) (lf 131953073193006)) (node (lf 434217) (lf 113813212455051) (lf 136905641238713) (lf 434217)) (node (lf 3288703019) (lf 1089990970819895442) (lf 3309867) (lf 3288703019))) (node (node (lf 13624270987) (lf 16443187381) (lf 127558852821190) (lf 3342709)) (node (lf 30238247673863) (lf 4094042145) (lf 132507057856721) (lf 128655343566906)) (node (lf 100617059377319) (lf 13758980237) (lf 1925307) (lf 100617059377319)) (node (lf 25841409253391) (lf 48934106587159) (lf 3473723) (lf 25841409253391))) (node (node (lf 43433863536647) (lf 1515577) (lf 136904835915977) (lf 3441023)) (node (lf 10537361547) (lf 56630687883271) (lf 16443662515) (lf 128657222615126)) (node (lf 7046897705) (lf 936862535504150670) (lf 1056863) (lf 7046897705)) (node (lf 3288719401) (lf 136903762043093) (lf 3408207) (lf 3288719401)))) (node (node (node (lf 9799024774) (lf 63225610018867) (lf 68725718605853) (lf 3408231)) (node (lf 97317584773263) (lf 1531963) (lf 1062978719843958954) (lf 138548666662936)) (node (lf 1310874) (lf 13490512009) (lf 1135041812513849524) (lf 131957099724906)) (node (lf 102816082665643) (lf 63228026200147) (lf 3277083) (lf 102816082665643))) (node (node (lf 1138699) (lf 1482805) (lf 15705358563) (lf 3342701)) (node (lf 14161240211) (lf 68723570860061) (lf 132507057627309) (lf 119858981978166)) (node (lf 1482925) (lf 981897982156300426) (lf 136905574121656) (lf 1482925)) (node (lf 7315365933) (lf 7852499029) (lf 3457327) (lf 7315365933))) (node (node (lf 7453250302387237781643) (lf 31339772796967) (lf 1908841) (lf 3449251)) (node (lf 31337759301653) (lf 1441222253529727008) (lf 132506990739664) (lf 138550948364346)) (node (lf 100617059360903) (lf 8707854109071898132620) (lf 68727329366109) (lf 100617059360903)) (node (lf 1360112928808026126) (lf 12617996333166656897094) (lf 3375425) (lf 1360112928808026126))) (node (node (lf 9731956871) (lf 3825655833) (lf 1117024664621465800) (lf 100065222246416)) (node (lf 12550627475) (lf 113812943986823) (lf 1099011914909499570) (lf 128657491050586)) (node (lf 15637749927) (lf 1712209) (lf 1056893) (lf 15637749927)) (node (lf 3288702993) (lf 136903762043033) (lf 3408215) (lf 3288702993)))) (node (node (node (lf 2617434119) (lf 63225878470707) (lf 139103053717661) (lf 3539303)) (node (lf 6493974569610265067656) (lf 1414163272303001626) (lf 68726792478797) (lf 119857237147676)) (node (lf 1318945) (lf 15638143177) (lf 66528306077753) (lf 136355548954736)) (node (lf 129205167055019) (lf 63228026183699) (lf 3227941) (lf 129205167055019))) (node (node (lf 2885902347) (lf 4094107701) (lf 57731273482279) (lf 3482023)) (node (lf 29139004497941) (lf 103916399665309) (lf 1135039063399170220) (lf 131953610063926)) (node (lf 56628003282983) (lf 6241755211) (lf 2072819) (lf 56628003282983)) (node (lf 15906218155) (lf 14295916693) (lf 3309875) (lf 15906218155))) (node (node (lf 918820095555379338) (lf 1396146674501730326) (lf 66527500754985) (lf 3375485)) (node (lf 972878684850651272) (lf 1679561) (lf 1085497268139327664) (lf 126457662455886)) (node (lf 819750800968704134) (lf 12322785372643846045710) (lf 14020102025498824900668) (lf 819750800968704134)) (node (lf 96218744414351) (lf 119311441748167) (lf 3522881) (lf 96218744414351))) (node (node (lf 13892722831) (lf 8120639541) (lf 1925227) (lf 1179664)) (node (lf 14698373275) (lf 127007486173319) (lf 68727329415221) (lf 138553095848026)) (node (lf 15637881001) (lf 62127843434513) (lf 3162371) (lf 15637881001)) (node (lf 7583703057) (lf 1117012018828214424) (lf 3539287) (lf 7583703057)))) (node (node (node (lf 13355786375) (lf 102816619602099) (lf 6376087631) (lf 3359083)) (node (lf 1812127763) (lf 12550758555) (lf 13429734148749316948012) (lf 131951865233436)) (node (lf 10805813401) (lf 58829174300683) (lf 13872528070710125199416) (lf 10805813401)) (node (lf 1053937981860438154) (lf 120410953375891) (lf 3162407) (lf 1053937981860438154))) (node (node (lf 11476770955) (lf 12685058227) (lf 1612345298024710182) (lf 3506547)) (node (lf 117110136348821) (lf 1135011022429913260) (lf 13577380161132188991568) (lf 113262180548666)) (node (lf 56628540137479) (lf 7315628109) (lf 1990891) (lf 56628540137479)) (node (lf 15906349229) (lf 16443482325) (lf 3522871) (lf 15906349229))) (node (node (lf 25839664226315) (lf 12349530290) (lf 13282196226605859799080) (lf 3539325)) (node (lf 50031738707987) (lf 1630279) (lf 1666395641519816786) (lf 136353267253326)) (node (lf 3288670247) (lf 114912858300615) (lf 16980549853) (lf 3288670247)) (node (lf 96218677297294) (lf 1777753) (lf 3293509) (lf 96218677297294))) (node (node (lf 113811198697611) (lf 136901614297269) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 121506572230805) (lf 1035945575462789254) (lf 13724936103172250435636) (lf 1982578)) (node (lf 58827831877675) (lf 114912858284177) (lf 3326211) (lf 58827831877675)) (node (lf 132503030849705) (lf 12765570287955625001034) (lf 3473755) (lf 132503030849705))))) (node (node (node (node (lf 1138823) (lf 1080961228892078224) (lf 14698504347) (lf 3309923)) (node (lf 7600842263877932630150) (lf 833265998702641304) (lf 15906726059) (lf 126454038577176)) (node (lf 10805797007) (lf 14027399367) (lf 139104933028021) (lf 133056342933606)) (node (lf 10994520702001000833034) (lf 1080978823225868432) (lf 3514795) (lf 10994520702001000833034))) (node (node (lf 84122371432583) (lf 133603213631667) (lf 194621209362531) (lf 3539307)) (node (lf 12013707411) (lf 4094124061) (lf 132507057873069) (lf 136351119769646)) (node (lf 160532187676712) (lf 129207314784459) (lf 136905641107641) (lf 160532187676712)) (node (lf 4094009387) (lf 1744981) (lf 3359023) (lf 4094009387))) (node (node (lf 11476885643) (lf 12685058197) (lf 127558852821158) (lf 3252619)) (node (lf 47832447000599) (lf 3825606689) (lf 132507057856689) (lf 131953878499386)) (node (lf 127005338443943) (lf 14832771277) (lf 1794235) (lf 127005338443943)) (node (lf 1360113478899417126) (lf 48934106488855) (lf 3506491) (lf 1360113478899417126))) (node (node (lf 9731956875) (lf 3825655861) (lf 136904835915945) (lf 3473791)) (node (lf 12550643867) (lf 12027664488512367419398) (lf 134706483585203) (lf 131955757547606)) (node (lf 11879653543) (lf 114363102478478) (lf 25636634718) (lf 11879653543)) (node (lf 3288719377) (lf 119311441764505) (lf 3440975) (lf 3288719377)))) (node (node (node (lf 1543626759) (lf 63225878454323) (lf 68725718491165) (lf 3424615)) (node (lf 114909770817679) (lf 33539064487979) (lf 1941613) (lf 100066027552796)) (node (lf 10738679950) (lf 14564335817) (lf 1135043461982617780) (lf 136355146301546)) (node (lf 96218878664843) (lf 63227623530515) (lf 3490077) (lf 96218878664843))) (node (node (lf 1812062219) (lf 3825639475) (lf 16242229475) (lf 3285391)) (node (lf 14161436819) (lf 8389107765) (lf 1135039063399415980) (lf 1490998)) (node (lf 12081004712) (lf 1053955576194228362) (lf 136905573990584) (lf 12081004712)) (node (lf 11879686315) (lf 14564368595) (lf 3506479) (lf 11879686315))) (node (node (lf 95117487743115) (lf 30239992635415) (lf 66528037642343) (lf 3539321)) (node (lf 119309428072601) (lf 1441222253529661472) (lf 132506990739632) (lf 117661569302606)) (node (lf 127005875364007) (lf 1695823) (lf 68727329366077) (lf 127005875364007)) (node (lf 97318524510375) (lf 12617996333166656897046) (lf 3408193) (lf 97318524510375))) (node (node (lf 96216999387271) (lf 8120639543) (lf 1080992019110232232) (lf 102264245534736)) (node (lf 14698111123) (lf 127008023060679) (lf 2007157) (lf 131956025983066)) (node (lf 12416589993) (lf 62127843434573) (lf 8658034801) (lf 12416589993)) (node (lf 7583703085) (lf 136903762026649) (lf 3424599) (lf 7583703085)))) (node (node (node (lf 4764917767) (lf 63225610002451) (lf 139103053652125) (lf 3211625)) (node (lf 7674638247921714299016) (lf 1414163272302936090) (lf 68726792478765) (lf 1277980)) (node (lf 2214830105) (lf 1663051) (lf 66528305946681) (lf 138554572243056)) (node (lf 129204361715851) (lf 133605092925651) (lf 3260709) (lf 129204361715851))) (node (node (lf 5033385995) (lf 7852204085) (lf 1612345848116297798) (lf 3359091)) (node (lf 99516339626131) (lf 103916399599773) (lf 1974385) (lf 133053121708086)) (node (lf 30239724199943) (lf 7315497035) (lf 2072811) (lf 30239724199943)) (node (lf 12685025453) (lf 14832836821) (lf 3408183) (lf 12685025453))) (node (node (lf 918828891648401546) (lf 1396146124410372118) (lf 66528037642313) (lf 3391869)) (node (lf 972878685320454280) (lf 1745097) (lf 1990771) (lf 128656685744206)) (node (lf 1035923583082487942) (lf 12322848423588720623630) (lf 14020102025498824769596) (lf 1035923583082487942)) (node (lf 96768768688294) (lf 14497276114) (lf 3547567) (lf 96768768688294))) (node (node (lf 113811198713999) (lf 8120639529) (lf 58830516477995) (lf 126453501706256)) (node (lf 8043618171440365453450) (lf 127008023044231) (lf 68727597867093) (lf 1884262)) (node (lf 1400875) (lf 132505178595533) (lf 3187075) (lf 1400875)) (node (lf 97318524526737) (lf 1794139) (lf 3359067) (lf 97318524526737)))) (node (node (node (lf 11208351879) (lf 100617462112403) (lf 6376054863) (lf 3391851)) (node (lf 3422740499) (lf 846779546229620890) (lf 13429788191944845393964) (lf 136349911810076)) (node (lf 10805813393) (lf 58829979607051) (lf 13872528070710125068344) (lf 10805813393)) (node (lf 1053944578930204810) (lf 133605092909203) (lf 3309863) (lf 1053944578930204810))) (node (node (lf 13624254603) (lf 16443154611) (lf 128108608643239) (lf 3228021)) (node (lf 954862087250813074) (lf 4094107697) (lf 13577380161132188991536) (lf 119859250413626)) (node (lf 10846928735012546469894) (lf 14027432139) (lf 1990875) (lf 10846928735012546469894)) (node (lf 8707709976289488486540) (lf 16443416725) (lf 3359035) (lf 8707709976289488486540))) (node (node (lf 25839664226311) (lf 101167352135846) (lf 136905372803303) (lf 3359103)) (node (lf 50031738707979) (lf 56630151028807) (lf 1666395641519816754) (lf 138552290541646)) (node (lf 3825541159) (lf 114912858267791) (lf 16980484317) (lf 3825541159)) (node (lf 1450033) (lf 66526426882133) (lf 3342661) (lf 1450033))) (node (node (lf 11745222791) (lf 101717107875993) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 6936696433977169445004) (lf 5973286983) (lf 139104933028083) (lf 2031736)) (node (lf 32438747488267) (lf 132505178595473) (lf 3350935) (lf 32438747488267)) (node (lf 132503030849681) (lf 12765570287955625000986) (lf 3490139) (lf 132503030849681))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 990912328639266970) (lf 3342691)) (node (lf 97316511015053) (lf 1116994424628740264) (lf 130307900137643) (lf 128653061865496)) (node (lf 10738679950) (lf 14564270279) (lf 136905641074869) (lf 136354877866086)) (node (lf 10994736874783114616842) (lf 1728595) (lf 3547567) (lf 10994736874783114616842))) (node (node (lf 900812294115631238) (lf 133602945163411) (lf 194621209395299) (lf 3178861)) (node (lf 14161191059) (lf 8389107771) (lf 139104396091597) (lf 102266795671606)) (node (lf 1417385) (lf 120410416439435) (lf 136904835801273) (lf 1417385)) (node (lf 7315234859) (lf 6241820755) (lf 3408175) (lf 7315234859))) (node (node (lf 13624369291) (lf 16443220149) (lf 127558852591782) (lf 3375481)) (node (lf 47832446984211) (lf 1441184869865881632) (lf 132507057660081) (lf 133053390143546)) (node (lf 100616656707719) (lf 15906513101) (lf 1135040162709586106) (lf 100616656707719)) (node (lf 1360113478899417102) (lf 52232641470535) (lf 3522875) (lf 1360113478899417102))) (node (node (lf 96216999387275) (lf 66524279136309) (lf 136905372803273) (lf 3506559)) (node (lf 14698127515) (lf 118211393167559) (lf 16309313747) (lf 1785946)) (node (lf 12416524455) (lf 114363102445710) (lf 8658067577) (lf 12416524455)) (node (lf 7583703087) (lf 136903762043081) (lf 3457359) (lf 7583703087)))) (node (node (node (lf 2617368583) (lf 63225475784723) (lf 121510733455517) (lf 3457383)) (node (lf 114910844559497) (lf 32439015923739) (lf 68727060930667) (lf 102265050841116)) (node (lf 1310862) (lf 15638077641) (lf 2039929) (lf 138554169589866)) (node (lf 129204361732267) (lf 63228026216531) (lf 3178789) (lf 129204361732267))) (node (node (lf 2885804043) (lf 4094074931) (lf 16242262243) (lf 3375473)) (node (lf 945853788618653843) (lf 8389107757) (lf 1080994218401956012) (lf 126456051843126)) (node (lf 1368103) (lf 1053962173263995018) (lf 1121530463204868280) (lf 1368103)) (node (lf 12684992683) (lf 14832804051) (lf 3522863) (lf 12684992683))) (node (node (lf 112711552868493) (lf 1396146674501828646) (lf 62129454243881) (lf 3187075)) (node (lf 972865490711117960) (lf 1441222253261226016) (lf 132506990543024) (lf 119860592590926)) (node (lf 127005338427527) (lf 43435743043599) (lf 68727329235005) (lf 127005338427527)) (node (lf 97318524510351) (lf 12617996333166656798742) (lf 3440961) (lf 97318524510351))) (node (node (lf 113809185431687) (lf 66524279136297) (lf 1117020816129196200) (lf 113259361976336)) (node (lf 12550627467) (lf 127008023109831) (lf 68727597867123) (lf 133055537627226)) (node (lf 15637815465) (lf 62127843434569) (lf 1056889) (lf 15637815465)) (node (lf 3288670225) (lf 136903761928345) (lf 3473751) (lf 3288670225)))) (node (node (node (lf 4765048839) (lf 63225878437907) (lf 1135028616763703500) (lf 3309929)) (node (lf 7674638256168252850316) (lf 1414162721943142426) (lf 68727060930637) (lf 126454307012636)) (node (lf 2214830097) (lf 58829174317131) (lf 66527500640313) (lf 138555109113976)) (node (lf 837765199746654346) (lf 118211795902611) (lf 3309861) (lf 837765199746654346))) (node (node (lf 5033517067) (lf 7852236853) (lf 1612345848116297766) (lf 3391859)) (node (lf 117108525670547) (lf 139100906021037) (lf 62129722695729) (lf 136351656640566)) (node (lf 56628540203047) (lf 6241787981) (lf 2072795) (lf 56628540203047)) (node (lf 11879686285) (lf 16443449557) (lf 3424567) (lf 11879686285))) (node (node (lf 918828892453707914) (lf 101717107957927) (lf 13282160193960348811304) (lf 3416479)) (node (lf 1269787) (lf 1745101) (lf 64329148555315) (lf 131955220676686)) (node (lf 1035927981128999046) (lf 12322848423588720590862) (lf 14020102025498287898684) (lf 1035927981128999046)) (node (lf 96768768688270) (lf 14497276102) (lf 3178821) (lf 96768768688270))) (node (node (lf 11745222795) (lf 8120639513) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 1286173) (lf 963883583378350214) (lf 68727597867061) (lf 1917034)) (node (lf 32438747504683) (lf 114912858316945) (lf 3260675) (lf 32438747504683)) (node (lf 132503030849709) (lf 51133398278171) (lf 3391835) (lf 132503030849709)))) (node (node (node (lf 13355835527) (lf 133602945179827) (lf 1859683) (lf 3441003)) (node (lf 5570224147) (lf 1548349) (lf 13429788193594314162220) (lf 138548935098396)) (node (lf 10805780625) (lf 120410416455883) (lf 13872528070709319761976) (lf 10805780625)) (node (lf 1053944579064422538) (lf 1089990970954121427) (lf 3162411) (lf 1053944579064422538))) (node (node (lf 10403045515) (lf 12685090997) (lf 128108608413863) (lf 3277173)) (node (lf 954862087519248530) (lf 4094107681) (lf 13577380161132188794928) (lf 1523770)) (node (lf 10847144907794660253702) (lf 14832738507) (lf 1990843) (lf 10847144907794660253702)) (node (lf 1433647) (lf 9003002018649834406036) (lf 3391803) (lf 1433647))) (node (node (lf 43433863553039) (lf 12349530278) (lf 132506789404873) (lf 3383707)) (node (lf 10404368996933625331722) (lf 56630687948871) (lf 1666395641519685682) (lf 119861129461846)) (node (lf 3825606697) (lf 113813078204559) (lf 16980484285) (lf 3825606697)) (node (lf 3288719405) (lf 66526426882121) (lf 3162439) (lf 3288719405))) (node (node (lf 13892706439) (lf 136901614297257) (lf 15906726115) (lf 100065759117336)) (node (lf 8117414157133615939724) (lf 7047028807) (lf 136905641320661) (lf 2064508)) (node (lf 58827831894059) (lf 132505178579089) (lf 3416479) (lf 58827831894059)) (node (lf 132503030833297) (lf 12765570287955624935450) (lf 3318163) (lf 132503030833297))))) (node (node (node (node (lf 1204363) (lf 32439284441139) (lf 1810525) (lf 3359079)) (node (lf 114908697059465) (lf 1116994424494424216) (lf 15772246187) (lf 136349643374616)) (node (lf 10738679950) (lf 15638012103) (lf 1117027414004367540) (lf 138553901154406)) (node (lf 10994736881380184383498) (lf 63227757764691) (lf 3383707) (lf 10994736881380184383498))) (node (node (lf 900812294652502150) (lf 1089973376486105234) (lf 133606435250403) (lf 3244397)) (node (lf 12013756563) (lf 68723570860085) (lf 139104396091565) (lf 113261912113206)) (node (lf 1482921) (lf 129206509461643) (lf 136905574121688) (lf 1482921)) (node (lf 7315267629) (lf 7852433491) (lf 3440943) (lf 7315267629))) (node (node (lf 13624500363) (lf 1499191) (lf 127008761233574) (lf 3424633)) (node (lf 47832446984199) (lf 1441222253529727024) (lf 132506789224625) (lf 136351925076026)) (node (lf 127005875314855) (lf 15906611405) (lf 2072701) (lf 127005875314855)) (node (lf 1360113478899384334) (lf 47834326425623) (lf 3350935) (lf 1360113478899384334))) (node (node (lf 113809185431691) (lf 3825655849) (lf 136905372803241) (lf 3539327)) (node (lf 102814874558611) (lf 127007486189767) (lf 133605898215603) (lf 126458467762266)) (node (lf 11342766217) (lf 113813011087502) (lf 8658067569) (lf 11342766217)) (node (lf 62125695688721) (lf 119311441666201) (lf 3490127) (lf 62125695688721)))) (node (node (node (lf 4764852231) (lf 32439284424723) (lf 121510733389981) (lf 3506535)) (node (lf 114910844690577) (lf 1414163272303001642) (lf 62129722712109) (lf 113260167282716)) (node (lf 1261710) (lf 14027399305) (lf 66528306077785) (lf 133057014022256)) (node (lf 102816082649227) (lf 63227757748243) (lf 3195173) (lf 102816082649227))) (node (node (lf 5033287691) (lf 7852171315) (lf 1892455) (lf 3457393)) (node (lf 15944596496403) (lf 8389107741) (lf 1135037413930401964) (lf 128655075131446)) (node (lf 30239724216359) (lf 1679437) (lf 136904768684216) (lf 30239724216359)) (node (lf 11611234445) (lf 16443416787) (lf 3162419) (lf 11611234445))) (node (node (lf 112711552966797) (lf 1396146674501828630) (lf 66527500755017) (lf 3219847)) (node (lf 972878685320454292) (lf 178126521466952) (lf 132506722107568) (lf 1687630)) (node (lf 127005875298439) (lf 12322848423588720623686) (lf 14020102025498824900700) (lf 127005875298439)) (node (lf 97318524477583) (lf 12617996332616565440534) (lf 3473729) (lf 97318524477583))) (node (node (lf 11745239183) (lf 66524279136281) (lf 1117024664621220008) (lf 119856431841296)) (node (lf 14698111115) (lf 118211393151111) (lf 68727329415253) (lf 136354072559706)) (node (lf 12416524425) (lf 44535523123217) (lf 1056881) (lf 12416524425)) (node (lf 7583703081) (lf 977398781112287384) (lf 3490135) (lf 7583703081)))) (node (node (node (lf 11208302727) (lf 11289920813158069854226) (lf 6376087639) (lf 3342697)) (node (lf 1204243) (lf 12550824107) (lf 68727060930605) (lf 128653330300956)) (node (lf 2214797329) (lf 58829979639883) (lf 13872528070710125199448) (lf 2214797329)) (node (lf 1053944579064430763) (lf 133605361377491) (lf 3326245) (lf 1053944579064430763))) (node (node (lf 9597722763) (lf 12416622771) (lf 1612345848116068390) (lf 3424627)) (node (lf 117110136316053) (lf 139100905906333) (lf 62129454063665) (lf 138550679928886)) (node (lf 56628003266567) (lf 7315529805) (lf 2072763) (lf 56628003266567)) (node (lf 15906250925) (lf 14564368533) (lf 3473719) (lf 15906250925))) (node (node (lf 1171471) (lf 101167352135846) (lf 13282196222757367775272) (lf 3473789)) (node (lf 50031738724379) (lf 14228750536) (lf 64329148424243) (lf 133054732320846)) (node (lf 1035927981531652230) (lf 12322848423038629232654) (lf 16980549869) (lf 1035927981531652230)) (node (lf 96768768655502) (lf 14430126278) (lf 3227973) (lf 96768768655502))) (node (node (lf 13892706443) (lf 101717107974297) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 85837127663781805736280084) (lf 1035941177416278150) (lf 13724918087124272185396) (lf 1966192)) (node (lf 58827026571307) (lf 132505178595529) (lf 3293443) (lf 58827026571307)) (node (lf 97318524493969) (lf 50033349713947) (lf 3440987) (lf 97318524493969)))) (node (node (node (lf 13356032135) (lf 102816485367955) (lf 63229100089443) (lf 3457387)) (node (lf 3422773267) (lf 4094124085) (lf 139104396091627) (lf 1425454)) (node (lf 88521156264080) (lf 129206509478091) (lf 136905641238745) (lf 88521156264080)) (node (lf 1417261) (lf 981902380739747986) (lf 3244331) (lf 1417261))) (node (node (lf 11476787339) (lf 12416622741) (lf 127008828350631) (lf 3309941)) (node (lf 47830433718291) (lf 8657543225) (lf 13577380161131920359472) (lf 126456320278586)) (node (lf 10847144912192706764806) (lf 15906480331) (lf 1925339) (lf 10847144912192706764806)) (node (lf 26941189349415) (lf 1761367) (lf 3440955) (lf 26941189349415))) (node (node (lf 43433863536651) (lf 12282380454) (lf 132506789404841) (lf 3408255)) (node (lf 10537361555) (lf 56630151012359) (lf 1666395090623021106) (lf 1753174)) (node (lf 7046832169) (lf 114363102478534) (lf 1139544861982818492) (lf 7046832169)) (node (lf 62125695688749) (lf 66526426882073) (lf 3359055) (lf 62125695688749))) (node (node (lf 113811198697607) (lf 136901614297241) (lf 130307900334251) (lf 113259898847256)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 136905641320629) (lf 128658296356966)) (node (lf 58827026554891) (lf 132505178546321) (lf 3449251) (lf 58827026554891)) (node (lf 132503030800529) (lf 12765570287405265141786) (lf 3514795) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5e33881e70d3d 0xd8a38cc30b05ad 0x181a38dc3670606 0x19242d3471d8cba) (w 0x1bea390c60b0e3f 0x1722391c6f30896 0xdd41b147258cba 0x1742394c0730e4f)) (q (w 0x192432345d18b0a 0x109c22045cd8b9a 0xf9e1f382d68c8f 0x158a395c65d0b45) (w 0x1cbe2c1872d8cca 0x1cc62c3865b0ac5 0x1c7432247338c8a 0x1cde32e85ba8e6b))) (q (q (w 0x48c2ec85fd0b29 0x1ccc28d4739859e 0x18362c0860c8e77 0x59412c473d8872) (w 0x168e39285a28e7f 0x1c623a0c26104b1 0x1d161b287438676 0x196c3a3c65d0c59)) (q (w 0x112c2b184bf0e93 0x1d36168832c8e97 0xdd61ba837905ad 0x189a1bcc22504b1) (w 0x48c24d85910c86 0x6460c881d88e9f 0xb323a8c1350385 0x1614333475383ca)))) (q (q (q (w 0xa8c34c47558ac6 0x1b7c20b86e48d33 0x1d163a283668eaf 0x1b9a3acc17d0389) (w 0x16ba3adc6dd05da 0x48c10b858d0c9a 0x1d76135824c8b5f 0x142a3afc2a5058d)) (q (w 0xd14265450b8482 0x5c0134761899e 0xc0c18583d4802f 0x181e3a386068ec7) (w 0xc0c17b837305ad 0x1d9e39b85c88ecb 0x1d0a3b4c49f0991 0x52c221476b8756))) (q (q (w 0x1dbe1f4852e8edb 0x179a3b8c6310bc9 0x16ae2d585e78bfe 0x17ca3b9c57f0b69) (w 0x160c2e145f38cba 0x1dd632a85bc8b07 0x1bf22c1c5830bf5 0x17cc32847778ad2)) (q (w 0x1dee176835e8ef3 0x16e2330c6610ac5 0xf8c1f347558eaa 0x1df62c085a887cf) (w 0x1b3a3bfc5cf038e 0x1b7a3c0c00900ee 0x1e163c087838836 0x1b3c3c3c0810d3d))))) (q (q (q (q (w 0x1e2e2e6851a8f13 0x198a2f5c6490bd5 0x16a62b185a90c62 0x16142d6478d838e) (w 0x1e3e2f585e28b5b 0x194a3c8c14b04bd 0xfa429547938caa 0x1e5e13586fa8f2b)) (q (w 0x9fc12c47998d56 0x1e7603b810a8f37 0xb3a3cfc08103a9 0x15ec2cb45d58baa) (w 0x1d4085457b8246 0x1e8607481088b2f 0xf4a3d1c4fb0a55 0x3a400447a58732))) (q (q (w 0x1d408747a781da 0x43a3d5c0ed0f53 0x1dd42d947ad8102 0x1ec612982910f5f) (w 0x177a3d9c0eb0211 0x19542fa47b58cba 0x10da2f4c5e90beb 0x13ec29347b78c16)) (q (w 0x1ede2bf87b68f73 0x1bea3ddc56b0df5 0x117c22247bd8ada 0x1c7c2da47bf8286) (w 0x1c7e32485e28b6b 0x1b9a3e0c14b03b1 0x1c0e38187c3871a 0x1f1615282a30d39)))) (q (q (q (w 0x158c16587250cb5 0x1a523e3c2af0cb7 0x1c323e4c6bf0546 0x10da3e5c697055e) (w 0x107c37a47cd8896 0x1f460c781d48f9f 0x1f4e20982b701fd 0xf8c3eac39507a5)) (q (w 0x132c186846c8faf 0x138411347d9899a 0x17fc33244e18476 0x1eee3dd86f68ccb) (w 0x133a3edc22104b1 0xe0a3eec30b0622 0xd941b3830b0676 0x1f7e2c0862e8707))) (q (q (w 0x1a4c37e84090dc9 0x1f8e1a284b08fc3 0xa4a3f2c2f106c9 0xb323f3c2a902fa) (w 0x1dfc16647e983c6 0x18da3bfc56103c6 0xcec19647eb8c92 0x1fbe1b283670fdb)) (q (w 0x422319c65d0c65 0x1c9430c465d8232 0x1c960b582008c33 0x18b23f8c07d0011) (w 0x37c08446338c66 0x1fd6322851c8fe7 0xa423fbc5c90591 0xf1421c47f98ece)))))) (q (q (q (q (q (w 0x106437243c589be 0x19342b847fb8d9e 0x1ff609180010b1a 0x19aa3ffc17702fe) (w 0x18d2400c6b900e2 0x5f40e448038caa 0x7142d182ca900b 0x15840f182a50b47)) (q (w 0x15cc2b88000900f 0x15ce18182f88ae3 0x1372404c7750c11 0x3ac004480b89da) (w 0xd9c2b98362901b 0x203e0d5819a8ae7 0x16f4408c6550b49 0x9a413586869027))) (q (q (w 0x20563b382928d0f 0x158415288178592 0x1b1c0be86a29033 0x206e1bb82d68d47) (w 0x72240ec2110529 0x16142e2481f826a 0x171627685528b0b 0x1942410c1350871)) (q (w 0x209614888238e6e 0x154a413c07d0219 0x1f8434982a9104a 0x1af4108800901be) (w 0x35437e85610f4e 0x13341868380904b 0x9ac16648298996 0x1fd622587f49057)))) (q (q (q (w 0x177a416c44b0a39 0x173a2efc4bf0e8e 0x9322e7c62f0b02 0x18cc26f462f8f5e) (w 0x1d1e3c186ce8c67 0x18d23d7c3b50a0d 0x18c430f48119022 0x6b40d981d4905f)) (q (w 0x20ce0b181d49063 0x5f421c88091039 0xa42404c41f026a 0x5f423c48358422) (w 0x186e32a861a906f 0xdec08f48398b66 0x20f61bb83649077 0x187241fc4c50959))) (q (q (w 0x11d431bc6370c92 0x1614147484189b2 0x211622e84c89087 0x1fec3f8c0770fe1) (w 0x212607486bc908f 0x15fc31a860b0789 0x7242d285a70afa 0x15fe27686da878b)) (q (w 0x19da31ac1db03ad 0x79433bc6a103c6 0x1c5c33b46a1837a 0x20b62b0882c8cef) (w 0x149a425c48d0aa9 0x81412c484d8892 0x214603e810e909f 0xf4c429c30505ed))))) (q (q (q (q (w 0x123425e485587ae 0x1926324860a90af 0x54a390c7210871 0xbb41b3473f8e7e) (w 0x216e01e836290b3 0xf5a42ec0430215 0xecc16b485f803e 0xd0c3b183d310c3)) (q (w 0x2196040836290c7 0x219e00d801f06c1 0x43a408c81109bd 0x4a4101486981d6) (w 0x1dae3b583d490d7 0x1324266816d08d9 0x21be17783d690db 0xa1a438c20504bd))) (q (q (w 0xeb416b4873824a 0x14bc120850890eb 0x10c423b48778a4e 0x169430f84bb0386) (w 0x161c2be85810c5a 0xa4c2dd85bd0b82 0x5f42b082a9091a 0x15f627585268863)) (q (w 0x194425d854f0892 0x11aa2a7c5610c5a 0x1606293852b02e2 0x158425f8607086d) (w 0x16ee0c981d88b0f 0xd9a303c82f08f1 0x1cfc12f48798102 0x21ee08480a70e7f)))) (q (q (q (w 0x21f6103820f0ff9 0x155243fc0630215 0x22062b0848d0812 0x1fe615187f90595) (w 0x220e29381710a55 0x96221fc43f0855 0x13b439d48858436 0x22262fa865e910f)) (q (w 0x1112445c56307f2 0xb22446c30d0606 0x12ba3c5c56d0f16 0xa3426f488f868e) (w 0x123423a489188f6 0x6418480269127 0xc2622d84ce8033 0x14740ed8449099d))) (q (q (w 0x223a44ac275059a 0x225e26784c9036e 0xfe430f86310bf1 0x4aa2fcc31708f6) (w 0x5340a180090316 0x132c25482d68c3f 0xbb41eb48998fba 0x20ce41981d89137)) (q (w 0x158a42dc04510b5 0x17fc31c465f8cbe 0x17ea31cc5fb09b2 0x474086472f8e5e) (w 0x1d563aa824e913b 0x18c4331c6630ac5 0x110a2f2c3570bca 0x54a318c14708be))))))) (q (q (q (q (q (q (w 0x19942f7489f82c6 0x195432f46658ac6 0xb3a329c6530cab 0x1dc08745db8bb6) (w 0x228e26085269143 0x17ba452c1110211 0x161433345ef8bfe 0x1552453c563052a)) (q (w 0x44408548a99046 0x16e62e985b89157 0x9be061826f0ea9 0x174e1b1801d06bd) (w 0xbe2456c2a90521 0x158a457c35f0ba6 0x112c21947498e92 0x22ce0b5825c9163))) (q (q (w 0x118c22181650a5d 0x22de0a38442916b 0xbd22ebc5d7059d 0x110445cc443003e) (w 0x22f617884469177 0xa4c2dec6550b79 0x22fe22d85268cab 0xb3a460c16908d5)) (q (w 0xfac29542cf8bb2 0x17ee2ff85fa8bb3 0x182a2dec5bd0521 0x22241fd460b8e3e) (w 0xb741a7471f8ac6 0x208e41185529113 0x1e2a461c45b0991 0xb641aa48c584ea)))) (q (q (q (w 0x232613482cc918f 0x1f4a00bc167002d 0x1d42dd4167809e 0x1f1e2b487c68b77) (w 0x22bbc5770001 0x15d400045798af2 0x15d62c681228003 0x48a2c6c58f0245)) (q (w 0x164c091458f8b22 0x48e2ca81228b23 0x162a2b1c6670ac5 0x1934300458b8bfe) (w 0x165632685dc8b27 0x16722ccc64d0b31 0x193c2c6459d8c9a 0x1776321863a8b1b))) (q (q (w 0x175a2c7c6430b1d 0x18ac00045d78c86 0x164631585908003 0xb3a2bbc5fd0aed) (w 0x171c2bc42cf8bfa 0x171e3c187888af3 0x1d7a2fec345107d 0xf6c16745ff8ad2)) (q (w 0xc5c44443db87ba 0x18ae06b88ac8c03 0x133231dc2a30591 0x114439c4643868e) (w 0x1439f4451889e 0x193e39885c88c9b 0x21b2333c7490979 0x104196475f894a))))) (q (q (q (q (w 0x12ba3c1c36506be 0x1f4e26484cf036e 0x12e241fc4fd117d 0x193c16647498e92) (w 0x22262bc86048c9f 0x173616685cd0a39 0x133426481db0892 0x232e00280f2915b)) (q (w 0x225a466c1790e71 0x8143a048cf88b6 0x234630d84748e83 0xfea333c48d0ccd) (w 0x17ec30747798ef2 0xc5c16e843307f2 0x35c3bc855291a7 0xbe41b247798552))) (q (q (w 0xcb446ac0410006 0x135c1fd48d7915e 0x2226bc5530c56 0xb3c30a48d98036) (w 0x163430984548c2b 0x1636444842088ab 0xf2423a882f0bd9 0xe3418b82dd083e)) (q (w 0x2226034810c8c27 0x1ce23bcc4090ef1 0x203224bc497092a 0x116c45d473981de) (w 0x236e25184ca901b 0x135a46ec2a50cb5 0x12fa26bc40901ae 0x19322e7c2cd0b9e)))) (q (q (q (w 0x237e1d0864d8156 0xfe22fbc7eb0bed 0x741eb46398c72 0x238e22484c891c3) (w 0xb5a445c3171115 0x18a2208c4110826 0x35408448e58af6 0x1266313849891cf)) (q (w 0xf52474c45d0881 0xc0c26448eb860e 0xc3426548ed860e 0x180c21048ef899a) (w 0x23ce16c83d491e3 0xcc619c833108e9 0x110a47ac57b0c2d 0x10ca47bc447060e))) (q (q (w 0xbcc1ea48e391c6 0xc2c188876891f3 0x23f6053825891f7 0x12e247fc2dd0791) (w 0xf521b5c36b092a 0x11743e9449585d6 0xe1426e44b985a2 0x103c20682d69203)) (q (w 0x163c2cf8184881b 0x103e08d8108830b 0x110c220801f02a1 0x97411b82268b3f) (w 0x24160a7890384be 0x241e17583e507a9 0x43c1ea8057118d 0x24261308528918f)))))) (q (q (q (q (q (w 0xb5a485c46505ad 0x1102486c3e507c2 0xc1445d490f88c2 0xfac16b49118882) (w 0x8ec28443ed87da 0xee443b491384b2 0x1c621dcc45b117e 0x21da38cc3b30686)) (q (w 0xb2248ac2d308ca 0xa941654917854a 0x140c13c85289233 0xb4c18688769237) (w 0x19843f584d8923b 0x2486110825e923f 0x14ba491c27d0a5d 0x127c23384cb02d6))) (q (q (w 0x249e0d58200924b 0x199447fc38d11fd 0x24a60fe84d08ccb 0xc2c25c492b8952) (w 0x135e15484d68973 0x24b6038811b0215 0x22ba497c4a105ad 0x14aa498c35f060a)) (q (w 0xbbc1ea45058a0a 0xb4c28085809267 0x24d61d782d68b03 0x54a49bc2ed07a9) (w 0x13e249cc46708b6 0x24ee26c84df045e 0xf5249ec1ef0af5 0xfc1b1493f85ca)))) (q (q (q (w 0x24f60f5893c9283 0x542115c22b0b5d 0x18fc27b45af8036 0xcf44304943859e) (w 0x251e088810c928b 0xd7a4a4c05706c5 0xc9c1b1494b860e 0x253e1cd83d2929b)) (q (w 0x1322393c31f0e4d 0x116c3bd8951867e 0xc7c1af477b86e6 0x206e1b9881a92a7) (w 0xb5c1bb84650fa5 0x255e06a88a492ab 0x1e0a4acc16b099d 0x25443e9495b85ca))) (q (q (w 0x21d619e887492bb 0x1f4a399c7330a39 0xb6418e84330892 0x10123e9c36506c6) (w 0x11ea4afc3d706ba 0x53c45e49618302 0x53c178844492c7 0x259e038836492cb)) (q (w 0x226a4b4c3ab0741 0x14cc196496b8152 0x25be038836292db 0x243a05ac0b501fd) (w 0xd1416b42e785ce 0x25c619f835e921f 0xf221e5c38d0795 0x13b43c54973871a))))) (q (q (q (q (w 0x1fd639887f48f17 0x1e0a2c1c5830525 0x23ee168830511f6 0x18824bac5030a55) (w 0xd1c26449778bce 0x116c220497985ae 0x25f62bb863e92f7 0x14a44bfc3b50a11)) (q (w 0x260e038810c9303 0xfea4c2c34100a5 0x1e6428c43fb81ae 0x15d42ce8186930f) (w 0x262606f80088b3b 0x15524c5c2750d69 0xeac3a2498d8552 0x263e43782ef07aa))) (q (q (w 0xb224c4c0e11311 0x15d24c8c2710556 0x24624c9c1dd03c2 0x48a4cac2a5102a) (w 0x1ca24cbc1dd03c2 0x1ac0eb4999863e 0x266e0fa81d480d7 0x2676419815503b1)) (q (w 0x203e0eb880f03b1 0xf224cfc08106c9 0x17322f4c3ff0bd2 0x10da2e6c1e50896) (w 0x9d4225851d0e6a 0x3f405081008e6b 0x268e0b481549343 0x13324d2c01d07a9)))) (q (q (q (w 0x35c3f349a78366 0x1e641f486808fcf 0x1b41b049a984d2 0x183447149ab85de) (w 0x1874324843491c7 0x26be1bb835e935b 0x10b2296c4eb0a59 0x150c35e49b18a7e)) (q (w 0x26d629a86fc9367 0x26de09281f50fb1 0x26b24dcc4c703a9 0x224c37e49ad825a) (w 0x26f60f888569377 0xdc442586570fbe 0x1bc33887890ac2 0xaa429f86f5080e))) (q (q (w 0x14d437e85430d7a 0x3ac202840d0d26 0xe641e983d7060a 0x171c03d80750012) (w 0x195e04087fb037a 0x32c456825d0f31 0x233c21e86fb07e2 0xd1c32b86f70992)) (q (w 0x14fc43183b305ae 0x4441ec8561080a 0xbdc07585350212 0xe641eb83d3060a) (w 0x2043fd80750012 0x195e03d81bd0b8e 0xb24456c2a51365 0x147432585d10ac2)))))))) (q (q (q (q (q (q (q (w 0x112422d86fb0f2e 0x42408883d90ac2 0xc1429a86fd05ee 0xe6407583d307ae) (w 0x171c03d80750012 0x192e04087fb037a 0xcaa467c33b0701 0x32c12e432b8a7e)) (q (w 0x10f432583f10d56 0xbdc08489511186 0xcfc16a806f119e 0xf4c1eb83050656) (w 0x1ec004839901d6 0x2043fd81bd0b8e 0x26f2325c65700ea 0xdc41a887b50c5a))) (q (q (w 0xc8c37a864b0dee 0x1bf432b83130656 0xe641eb82d90a6a 0x171c00486710ff6) (w 0x1e24037807b0102 0x6f42b0805700ea 0x76c0b989948647 0x217c37e81d703b2)) (q (w 0x1af406a85610a6a 0x24086811101e2 0x1d1c3fd886901de 0x205416543518646) (w 0x7640ed81730546 0x171e088856103ae 0x4442b081db0ff1 0xfa413486808c97)))) (q (q (q (w 0x16fc3b9824d0f2e 0x192c0ea8173103a 0x5241ea86ab0422 0x1be42e3812d003e) (w 0x240868351072e 0x39407786bd0d26 0x1d1c43480d501e2 0xc8c08783230ff6)) (q (w 0x192e4b483d486a3 0x2432bc2ef10de 0x1d5c087884901da 0xd4419185430a7a) (w 0x4940cd47b58d7a 0x1fe6407899d02aa 0x171c00f840310f1 0x3bc07586930012))) (q (q (w 0x43c08680d501ca 0x233e3da83510646 0x1fe64ce80430ff1 0x1fb643c87ed06c9) (w 0x1ca60658729023d 0x1914416883b0ded 0x1be420f84390e3a 0x24341da86fb09d2)) (q (w 0x4b41ac872905ae 0xbb437982e505b2 0x984467875706a2 0x24a1acc3d90196) (w 0x9e408f812b03e6 0xcb416a834107e2 0x32c00c835906c6 0x2a40a0825907a6))))) (q (q (q (q (w 0x10a43fc80df014e 0xbbc17682e50012 0x1ed414483510fda 0x43408788cf0eae) (w 0x47a00cc6f50646 0x1384294434184fe 0x161c391834104b2 0xd060ed86f708d6)) (q (w 0x2de05b827701a1 0x7d408f812b07c6 0x1bcc01283410eca 0xb64176808f02aa) (w 0x1d8c43c81d51066 0x216c022804306d2 0x64001800701c2 0x1ed41448351025a))) (q (q (w 0x43408788cf0eae 0x10c40740198646 0xa2400c835983b2 0x66191810f0f6a) (w 0xd0421f84c50911 0xb6409683690a72 0xbb40aa86f3011e 0x1d8c43c81d51066)) (q (w 0x216c02280430b76 0xd44001800701c2 0x233c3ab87b50512 0x64191810d021e) (w 0x243439a86fa8683 0x47c0fd89990dee 0xb641ec80cb0d02 0x267412c83d707a6)))) (q (q (q (w 0x37c05380a90de6 0xd442b0800912d6 0x43408788cf0eae 0x75409683410032) (w 0x1dac1b244e18646 0xbbc43788790e3b 0xdec39a86f68e53 0x1a0437d811f0ac2)) (q (w 0xb6409687d707c2 0x1c8c2c3473587b2 0x19c408f81f107d2 0x1d9416b86f71332) (w 0x6408683690e6a 0x25ac37980df025a 0xf5c17282d907a6 0xd0439480090152))) (q (q (w 0x1d5c1a88323021e 0x24c08f4735919e 0xc7c1f38055002e 0xf4c172873506c6) (w 0x2a40e5818d07ae 0x43c00484e101be 0x1ca41a08019021a 0xc8c1a888cf0eae)) (q (w 0x37c2e386928033 0xd0439480190012 0xc8c087810d01aa 0x233c3ab87b506a2) (w 0xc8e1cc88548033 0x43a1a0c1a30ff9 0x1ce43fd43518086 0x171e0a5825c89c3)))))) (q (q (q (q (q (w 0x2672394c0810e51 0xd941b182ed008e 0x4244b588468e6b 0x1dae3ab87fb021a) (w 0x1104223816902a1 0x20b640982928f6b 0x1bd241dc17d0de9 0x5f4467c6f90a72)) (q (w 0x1a7c14882930422 0x211c08649518032 0x266612f86aa932b 0x1cac0e3812d026a) (w 0x45415182cb0b92 0x29c338869303c6 0x15c038884901be 0x1bcc4ca810d0212))) (q (q (w 0x1a7c3fd85610ed6 0x454165476b8032 0x26a435549958546 0x21bc1d583d49353) (w 0xdec33849bd85de 0x26fe0f281e30dee 0x1a4c15188151329 0x35407880e50d7a)) (q (w 0x20ec35e49958ac2 0x1f9241dc5430a7e 0x18bc14847e580fa 0x81410889988c5f) (w 0x204e409828e9333 0x42a4e0c2ed088d 0x1ecc3c249c381de 0x1dac3a3810d00fa)))) (q (q (q (w 0x271617687b48f0b 0x271e3b587b30fe1 0x1dac270840111c1 0x43408489c70f0a) (w 0x59411382588ed7 0x1e164818153024e 0x22024e3c64b07ad 0x14c437e48818552)) (q (w 0x1cdc32888811393 0x1e1439f8205052a 0x38434986e501aa 0x1a7c0be842f0dee) (w 0x1ce400480ed0d7a 0x79434f48818032 0x10c44e449cb8032 0x16943ba881d0df2))) (q (q (w 0x220435581350386 0x1a4c34f80d502fa 0x2407686bd01c2 0x10c637b89cb0032) (w 0xd1439b890d0a9d 0x844244862b0916 0x1c8c29c86f90856 0x6434f81350b0e)) (q (w 0x153e1b4842f1396 0x153c35585390f09 0x10c00c86fd0fc2 0x38434986e5008a) (w 0x216c21780ed0d7a 0xd9c16c85330012 0x2402284310dea 0x2542218c6f70e72))))) (q (q (q (q (w 0x1224355848b1152 0xaa429c842b0f0a 0x158429986fd0fc2 0x11402180d50032) (w 0x3b435e80e10d26 0xaa4454454f8012 0x161e2b087e70812 0x1be43c288090d55)) (q (w 0x1af400c869f01aa 0x4dc09887fc903b 0x2bc22884371103 0x18342c580f70162) (w 0x124c24886fb0d02 0xf841f185c10b86 0xf4c3f382a90b0e 0x14c41c986fd0fc2))) (q (q (w 0xe8c2a786f5103a 0x216c1b3876505b2 0x1af442c86f30862 0x3b434f86e50d26) (w 0x2401480e1008a 0x1dac39c80d50222 0xaa441140af8032 0x1bf43f084eb0fce)) (q (w 0x10a437c853109d2 0x1bcc2b084711012 0x1a4c37280190d3e 0x3dc064824c8163) (w 0xfa42c587730d02 0x1ec437d85c30b7e 0x209410884ed0c56 0x102415485390df2)))) (q (q (q (w 0xf4c06a81110a8e 0x1a7c09a86e50ed6 0x14cc37e40c98032 0x2c437a80c901ef) (w 0x1bcc06a86930d56 0xf5c16c80190e7e 0x212406f80a70152 0x1ce4057800712d6)) (q (w 0x79c33540af931e 0x32610884dc8163 0x13721c9c5350d51 0x16b40e143e39006) (w 0x1246108824c8863 0x1a7a2a7c1e51191 0x1c7444d45878032 0x1d122c5c2ed10b2))) (q (q (w 0x43a1e8c3ab07a2 0xc4447540af815e 0x1cdc41d82928b87 0x158415182cb0b92) (w 0x6434f876b0222 0x1a4c07886bd01aa 0x1a7a315c7fb01ca 0x205a38ec01903c6)) (q (w 0x47434082a304d2 0x1584315871d0ce2 0x1af406a876b0222 0x1fec072869301e2) (w 0x43c00c869f1076 0x240a315c0af0ff6 0x1d9629d840110be 0x1aaa3d8c05d038d))))))) (q (q (q (q (q (q (w 0x3c4270862b0eca 0x21a405787fb021e 0x1342057c0af0ff6 0xf4c37d852510c6) (w 0x13b412e84050dee 0xc4c245848d070a 0x137c26d81db025a 0x7140e4847b08ee)) (q (w 0x16fc3be882f0fd6 0x40c02b828f0b82 0x5f43fd876b015e 0x138615280190d3e) (w 0x8144cc801b0e7d 0x107c057801909c2 0x84440944e18de6 0xa9427086ab103e))) (q (q (w 0x1a7c057805702fa 0x214a270c6f30032 0x18ae1eb83d3003a 0x1fec37c84e11365) (w 0x14fc37a44e18dfa 0x2bc315839709c2 0x6c48144e18ff6 0xf6447947658f0a)) (q (w 0x1fec29a84e08fcf 0x158413a85cc89c3 0x6c00e84469013 0x158448c89b29027) (w 0x78c3fd876b0222 0x6434f80630ce2 0x7140be89b2902f 0x78c40b85c90e56)))) (q (q (q (w 0x1a7c02b80630ce2 0x1fec29a86fd0032 0x10b240bc6f5015e 0x7440983d7072e) (w 0x1bec13a878a872f 0x133c35e845b054a 0xf6429d85430df2 0x1a04004839907a6)) (q (w 0x20c045811d0112 0x44400c8817072e 0x1fec27085350dfa 0x1fec29f876b015e) (w 0x5f40f285a2872f 0x1af437a86fd054a 0x15842a1853f0a6a 0x1dac05780570222))) (q (q (w 0x1bdc00c869f0ff6 0xf644044397872e 0xe543eb83d30d02 0x211c2c3876b0222) (w 0x1fc41cb44e1815e 0x107c37c478b815e 0x169c32484390fe3 0x2bc02b817d103e)) (q (w 0x1fee29d86f5026a 0x76c0f384cd0d85 0x10e430885ad038e 0x1b1416b841f068e) (w 0x4d43fd86c11002 0xe5c1a580af00ae 0x6434f853b0a86 0x40c4af83b30de6))))) (q (q (q (q (w 0xf5c1ad82e505b2 0x1e2c1cc83d3072e 0x1b16355876b015e 0x974065840d023d) (w 0xf5c1e982e50d8a 0x1dac081839912be 0x1e2c057839700e2 0x4d4390881e881b)) (q (w 0xb443b1895a8d8b 0x1aac112873e8e43 0xe6c1eb82d90d8a 0xe5c03e80570032) (w 0x1fee3798587015e 0x1bdc0b58171099d 0xb5c37d84e1050e 0x86c1ad8721121a))) (q (q (w 0x1cfc05583d30196 0x1e2c00c839700fa 0xb6436286ab04ba 0x103402b85870de6) (w 0x4aa270c76b015e 0xfc408f827d02ce 0xf4c06584e105aa 0x97410d80a30156)) (q (w 0xb6436286ab0e7e 0x1c408180570032 0x1bcc2c3878b00fa 0x2bc1cb840d0e42) (w 0x84440840a38ed6 0x2ac39f86ab103e 0x151405183d7070a 0x15c00c87fb0df2)))) (q (q (q (w 0x1e2c057839700fa 0x161c0be82890de6 0x1bf2051c40d0dea 0x107c37c8531100e) (w 0x15c088817d0146 0x1c433885870ed6 0x1bd437980af072e 0x13860f181c68147)) (q (w 0xb6421c86110b5a 0x1aac1eb81350d8b 0x161c02b82210156 0x2bc1cb80710ce2) (w 0x19c402b86c48ff7 0x4d4057839700e2 0x25c426646c58b0e 0x76c0f386f706e6))) (q (q (w 0x30412848018b0e 0x1654340826105c6 0x1bec2ea83e90a52 0x13b4277844905fa) (w 0x136421c843509d6 0x169c40187730c92 0xcbc40081c70b4a 0xf541c283ab05ae)) (q (w 0x1aac09a86c507ae 0x1bf420f87fb0e7e 0x1af429e85370df2 0x1bcc37a87210146) (w 0x6420685870ce2 0x1c41a58057077e 0x1e2c057839700fa 0x1bdc3ee82d68147)))))) (q (q (q (q (q (w 0x161c0ed81e71002 0xeac1cb80710ce2 0x30605783d507ae 0x71c39585c91231) (w 0x1cfc35581350182 0x642b083d70156 0x1f43b580570222 0x2bc1cb85870f16)) (q (w 0x1af429986fd0de6 0x78c48c42e38a82 0x158439585c9081b 0x19c42c3876b0222) (w 0x1af429986fd00e2 0xe5c05780a30a82 0x154427887fc89df 0x4c424487930916))) (q (q (w 0x5ec0ba85cb026e 0xa9420681c702e6 0xd7427781e3100e 0x10ac37c86bd05c6) (w 0x161c33886f30dfa 0x28c29985390a82 0x4442b0878b012e 0xe5c038876b00ae)) (q (w 0x18cc25f40a3815e 0x1af435586f70422 0x30437c836906e6 0x2ac4a9854104be) (w 0x11242e182d7085a 0xeac272841d0012 0x111c22283d5070a 0x158405182ed1136)))) (q (q (q (w 0x2bc1cb807d00ee 0x1c438e86708147 0x1af2060c397015e 0x10b426f82110a82) (w 0x6412387b5083a 0xe6c37c838505da 0x1f403b80091136 0x71c2d28803072e)) (q (w 0x161c051812d0182 0x1dfa060c0af00ae 0x304355825904c2 0x15c088889b0156) (w 0x1dc0518009025a 0x19c42c3876b00fa 0x306057839700e2 0xb5437d85090a51))) (q (q (w 0x133c37b84b10896 0x107c37a84890a66 0x1bcc0968439086e 0x58c0b481650436) (w 0x54c0928221032a 0xb6411286f90856 0x2ac1eb835d06b6 0x6406081570e7e)) (q (w 0x1f403b80a30012 0x71a00cc0af072e 0x6430885ad0e3a 0x1c402b85870ce2) (w 0x2bc1cb80a3025a 0x28e3e286bc8033 0x26d2057c1c70d3d 0x30600c8757054a))))) (q (q (q (q (w 0xa4c02b80d5021d 0x1cdc3958587038a 0x4444e582cb0b92 0x20ec2b080c10ed6) (w 0x26cc2c380190eae 0x30637b80190eae 0x20f20abc1350de5 0x22b437e419585d2)) (q (w 0x86e00c87570a6a 0x1bcc171c45b0885 0x93c09681350f2e 0x1b7c06080c304a6) (w 0x1dcc29d853f085a 0x1af410d828f0b7e 0x1d5c2c3883b0a86 0xed41f743978032))) (q (q (w 0x116c17385290a5e 0x12c606080190e8e 0x14a429783eb1225 0x14ec060845b0962) (w 0x12c600c87570a6a 0x201c4ca8057021d 0x44408e867103c6 0x20ec2a186bd0ed6)) (q (w 0x1d5c29a86fd0b0e 0x26fc3e944e58032 0x15c3be860d0386 0x4b414783c50b82) (w 0x30412c825d040a 0x150c35e85350e8e 0x86c2c3883b0dbe 0x1be429f86f5083e)))) (q (q (q (w 0x1bcc00c87570a76 0x14ec29f842d0962 0x19c2060c0190eae 0x1a042e4811d081a) (w 0x84414783970e6e 0x1af43b581110ac2 0x1be42c3883b0a86 0x1d5c29a86fd0a76)) (q (w 0x3721cbc21b0032 0x16c07a80010b12 0x19c408f880700b2 0x1bf440c84e507e6) (w 0x1cdc14782150a6a 0x1dac08882c90b92 0x161c41d821b0ac2 0x14ec37c85430d7a))) (q (q (w 0x43a000c0190eae 0x354000805b80e2 0x1d1c3b581111032 0x161c41d85430d7a) (w 0x643ab85350dfa 0x9d406086fa8003 0x1394340800104c2 0x14a2000c3970d56)) (q (w 0xa9c1474019876a 0x14cc21640c1840e 0x86e3ee892e81bb 0xbe21cbc33d0659) (w 0xc1417c4307860e 0xfce20f84da878b 0xd52258c4650991 0xdc425f44e585ba))))))))) (q (q (q (q (q (q (q (q (w 0x13c62d481c889df 0x1c4a0abc1570d55 0x210c2b145618ade 0x16822c4c2a50b0f) (w 0x60e0c185958aee 0x23622d0c07b0219 0x16960ea81d3007a 0x133c2d3c345095d)) (q (w 0x3a408745a98996 0xa6614c81d88b7f 0x1d42e0c07b0011 0x75c0c585c08b87) (w 0x4322e0c1f503a6 0xbd2308c3d30196 0x29c084463391ee 0x109c22346c584be))) (q (q (w 0x5ac0b281d28e3b 0x1d5e08e88888e8f 0x203a1cfc3d5073d 0x26da3b5c1d9031a) (w 0x1ec087477f894e 0x1f163d386bc8f17 0x20a3e9c11f0219 0x132a3fdc62b0296)) (q (w 0xc5c1a74801893e 0x20261cd8854900f 0x204642f801f0c95 0x205e03180690011) (w 0x43a40cc01d021d 0x15fc36b481d8106 0x207e29e89c68aff 0x75a411c41f0d59)))) (q (q (q (w 0x110a412c813029a 0x150429e883b885a 0x122429c842a907b 0x14ac18888c09087) (w 0x230429748478a52 0x211c28483b505a6 0x214e16a83809093 0x66a431c1cb04ad)) (q (w 0x4943a381d7007e 0x12ea3a3c16b02ca 0x1e3c1a748698896 0x116c265434f8792) (w 0x22a623389588793 0x140c2af823d0a51 0x232618b83fc915b 0xbda46cc37f05ad))) (q (q (w 0x23ae1d083d5000a 0x1d262b3848d0e91 0x14940b8831108dd 0x4fc090821691e7) (w 0x27c2bb859b0b62 0x7141478293001a 0x172439587370386 0xa4a090c17d058e)) (q (w 0x1cac39b81c50056 0x5f416381210b92 0x85e0be84768243 0x1e0a2cdc4630885) (w 0x16c645782f9067a 0x1cae20882b70abd 0x1cf620f873d0cc5 0x1bec1efc3df0d01))))) (q (q (q (q (w 0x138c05582269227 0x26e423544e38476 0x244c36f492f861a 0x256618b870c92a3) (w 0x74a12bc23b04ad 0x1e439a495b807e 0x256e4ad81d68e6b 0x16a429483b50435)) (q (w 0x1e9c087421b8a5e 0xc1c497836492bf 0xb44196871a925f 0x265623385a892e3) (w 0x17f23e8c0750fa1 0xec4c245fd836e 0xf7e1ef86de8077 0x24aa48cc5691231))) (q (q (w 0x159c42b492b86fa 0x26161bb84b090af 0x212a2e2c5650b89 0x105c1e5484b8ace) (w 0x26660c6899a8797 0x23fa300c4190c01 0xc2c47d48ff8832 0x26462b2899091f7)) (q (w 0x1992482c0051209 0xc39a46658832 0x265609289948e6b 0x17e2443c565110d) (w 0x105c2f445f98832 0xd3e20d834e8bd3 0x234a3fdc01b0ff5 0x15b444a48d38836)))) (q (q (q (w 0xdae2b3836a912b 0x24fa4b9c41712e5 0x150c40f493f87ca 0x10362b4840c903f) (w 0x222a2a7c56f0a9d 0x2043f6488b8832 0x23762b488dc8fdb 0x184a2c4c5690b11)) (q (w 0x15bc2e646138836 0xca619583288b9b 0x12b2195c833125d 0x52448144ad8362) (w 0x191c21388b89067 0x191e20f8434884f 0x268a45cc0031195 0x66a465c01f087a))) (q (q (w 0x1214023892f8362 0x74c4ad892e890b 0x26ce16884ae925f 0x236a4dac2dd086d) (w 0x8e412c48db8892 0x271e05382269373 0x54e113800502a5 0x1f624e4c2f707a9)) (q (w 0x11b24e5c14b0282 0x89412f49b39366 0x96411d89c6939b 0x25c417c49c7821e) (w 0x15ca4e8c7ed139f 0x10c2d249d3808e 0x110c47b846e8b4b 0x23de442812a88df)))))) (q (q (q (q (q (w 0x115a4eac8fd0211 0x1f40ca445791ea 0x9740a48008832b 0x19c41b886ce91eb) (w 0x14a411d825893af 0x18ce319844693b3 0x276e00183270ae5 0x277647a88fd0f59)) (q (w 0x1be437283cb0dbd 0x278618b847a93bf 0x74a4f1c3af07a5 0x1cc04949e5831a) (w 0x14602881ba80e7 0x1422049c2190255 0xc344a54509875e 0xabc425494b88d6))) (q (q (w 0x27a60fd81d493cf 0x962073c0e70535 0x24c12c49eb8446 0x15042164093828a) (w 0xc1443049ed888e 0x972430c3d307ae 0x26cc2d449ef8036 0x159432985c49367)) (q (w 0x25fe4bf852e8ca7 0x4aa4f8c211049d 0x136a4f9c27904fa 0x84420f82170c6e) (w 0x27d622d859e8c6f 0x1b924fbc41f0dcd 0x9324fcc6cf062e 0x107c09a82171072)))) (q (q (q (w 0xe9c30a48398422 0xbf40af84590666 0x10e423d84df09b6 0x5f441c81c3086a) (w 0x20bc306877d083e 0x9342d988030b6e 0x1422d9c1350422 0x5f43574051833a)) (q (w 0x16d4248419d8d4a 0x1bcc0be81350386 0x1be435586bd0dea 0x7142d583528b6b) (w 0x10c621885628b57 0x198a2dbc37b099d 0xb41a046158ace 0x142a1a0c1c70386))) (q (q (w 0x794165450b876a 0x27ee10782529073 0x27f63bb85030f79 0x92064c38d0191) (w 0x284066830f010e 0x1bfa043c10d0212 0xd541a982dd062e 0x1abc09a86fe8143)) (q (w 0x1c324ffc1c70eb2 0x9ac3274a018bfe 0x280e03789e88c9f 0xff2439c12910e5) (w 0x15a42aa43fd8b06 0x281e0008730940b 0x8cc27b893d0c81 0x22f60a688bc8467))))) (q (q (q (q (w 0x70c0e2800d027d 0x4f6008813c827f 0x99613682650af5 0x9b625d85110aa1) (w 0x4fe2ba8599027d 0x752504c06f0215 0x20bc23b4a0b8326 0x283e03c81d4941b)) (q (w 0x75a508c8130c65 0x21fa509c07f0292 0x116c2944a1581c2 0x166e0a1859a942f) (w 0x16a224cc58f0931 0x18522c7c3c90362 0x4aa50cc48d141a 0x28760fc8a1b83ea))) (q (q (w 0x1eb250fc5b90921 0x7c3f64a2181aa 0x288e0ec899d0006 0x1722277c1f109dd) (w 0x289e1648a25940e 0x268a514c2a50ad2 0xe9c27c4a2b8036 0x28b62cc8574874f)) (q (w 0x158a480c4eb1201 0x289416645638002 0x16f2518c1db145f 0x8442de4a338002) (w 0x5c440087468b7b 0x28d60f288dc9003 0x10d421c82fd08b1 0x1f741a382d688b3)))) (q (q (q (w 0x5f42c34347899a 0x28de25282d68b0f 0x137a51cc5011035 0x10841d3c4db074e) (w 0x15d42bd85930c82 0x211644688449477 0x133251ec1750385 0xecc1a34a3f893e)) (q (w 0x2906072865c868f 0x133426784a91215 0x23661be88d89487 0x87412c4a459486) (w 0x29260be828e948f 0x8aa46ec00111b9 0x8ae149828f013e 0x2126423823b1091))) (q (q (w 0x137a400c1f91001 0x66c0e94a4b883e 0xa742af4a4d92b6 0x14c42164a4f880e) (w 0x11ac188852a94a3 0x22da529c91b0a06 0x4b412d48b782e2 0x2396472849c94ab)) (q (w 0x133a52bc3330939 0xd8222ec45d06fe 0x21c414a4a598626 0x15c096810501aa) (w 0x16140be87590386 0x186c23d41058b5a 0x1162438c41f0cbe 0x20da52dc57b0c2e))))))) (q (q (q (q (q (q (w 0x50412e4837862e 0x5f4416875894bb 0x86e10d84ca905b 0x202a345c26b0d15) (w 0x78c415480b871a 0x29860eb869e94bf 0x1a3a531c03901fd 0x6cc1e44a65855e)) (q (w 0x1fc0ec41b98372 0x26064c0852e94cf 0x1cc639885c90fd1 0xdec23381ff099d) (w 0x29ae0f981d494d3 0x19f6343898b0cf9 0x7de0fb814103ad 0x1e324c5c1e50cb5))) (q (q (w 0x58c2cf478d826a 0x7f40ff812a94db 0x4d416e873c94df 0x19e4135866894e3) (w 0x29ce16582c903c6 0x189253ac3430701 0x9842974a778ae2 0x29ee0a3825c94f3)) (q (w 0x4b453ec26104b9 0x14ba53fc1c7059a 0x1a8c3854a8188b6 0x2a0e00182f68d47) (w 0x250a542c277148d 0x794327494385fe 0x15bc4c54a878ada 0x26d609a89b49317)))) (q (q (q (w 0x1a6a544c2dd0871 0x9ac36c468b8d16 0x5f44f04a8b8d4e 0x8441c684de951b) (w 0x36406d8576951f 0x2a4e0d5812a9523 0x1c2a54ac1350c8d 0x1c2254bc6c702fa)) (q (w 0x1b0a54cc6c302fa 0x9e44ba40b18162 0x2a6e16a83f092eb 0x2a76364817d0e19) (w 0x1934481801f0f09 0xf5c18283f0953f 0x278c283430587a6 0x54c12e49e38f5e))) (q (q (w 0x3843ce415384b2 0x2a864f780088f3b 0xde4084810d01c2 0x270e03189c29547) (w 0x24552c14f04b9 0x2aa640b810c954f 0x22555c0770b15 0x25ae01e808312d6)) (q (w 0x24404a830f004d 0x4244b5810c8123 0xc3e20d84e4812b 0x13ba272c419100d) (w 0x46c50a44ef8ade 0x25ae13c89d8900f 0x21a23a9c56f0ea5 0x8f44dc48698ad6))))) (q (q (q (q (w 0x21e00280869373 0x29c2050c4170141 0x10642f244178836 0x106620c88c88837) (w 0x297a2f2c30b1239 0x15b432748c98ada 0x199e2b386668c9f 0x214a48ec1fd1489)) (q (w 0x20444af485385a6 0x192a081c10301e2 0x4aa325c8e1003a 0x6ac0cc48118362) (w 0x276606b869691c3 0x43401e89d51541 0x123437a4a158212 0x2a640f38674948b))) (q (q (w 0x275455341e782fa 0x1bf43f086528ceb 0x1b9a52fc6fb0df2 0xdc41874a7185ba) (w 0x1a5406b86e686e3 0x2ab611080089543 0x1f62237c14b08dd 0x5a452649b39366)) (q (w 0xd8a557c5a91366 0x256a0e6c843039a 0x1945054ab18282 0x2460d7809080cb) (w 0x70a0d7c2750b99 0x88439f45cd83ca 0xd8c0db87e29417 0xc9c03c81d51086)))) (q (q (q (w 0x4743d043278326 0x2276037889c9567 0x2ad612f80ab1205 0x43a55bc06f023d) (w 0x134c3c24ab980c6 0x19e033894c9577 0x142a4a6c3d30dbd 0x2722285c4e90a62)) (q (w 0x27261d082d30756 0x292a4a0c0471281 0x1c3c24a4b871a 0x27264e488548f0b) (w 0x2ac23afc75f05ad 0xcfc4364ab183f2 0xd7e3c1835f05a2 0x1d7e16a83730ebd))) (q (q (w 0x89c11d82390abd 0x7e40a081d290db 0x2ae0558258957b 0x2afe022803d0ae5) (w 0x19a285c50b04b1 0x107c4f0406786f6 0x29561308a549583 0x80a561c7410521)) (q (w 0x1fc407420382d6 0x10040874ac58292 0xabc346440190be 0x1432b485f854a) (w 0x192e002864a8caf 0x139c22288f304b5 0x3bc450425b9382 0x2ee05d80fe888b)))))) (q (q (q (q (q (w 0x29ea273c5590a4d 0x2aa404a48b7916e 0x23ce001832c812b 0x24424e0c5410f05) (w 0x58c4ca4ac788b6 0x27d422d84431593 0x2b36451855e9597 0xd9a567c18f1339)) (q (w 0x13343504ad1865a 0x269417b4ad383b6 0xf4a17bc10f07aa 0x38408449a5875a) (w 0x1064000872e95ab 0x2b5e3f980088e5f 0x2b6634081170ce1 0x13c6000813509e1))) (q (q (w 0x248a1a1c3430c85 0x291437b464388ce 0x29163f98aa89247 0xbdc0798a8307a9) (w 0x35c15183fc85ef 0x1bd434989f902fa 0xa8c3fb43fd8002 0x2a0e0fd81d68fef)) (q (w 0x15d222ec1fb08b9 0x4543374aa984e2 0x2b760f282c695b7 0x196a56fc67d0599) (w 0x299436d465b8002 0x19cc09a866894cb 0x1ae0a6806a8ce7 0x1bf2570c0e30cb9)))) (q (q (q (w 0x15a42b049239246 0x63e0c780088ac3 0x193a330c0010cc1 0x438f464f8002) (w 0x42455b810e8e3f 0x2b8e23384c8956f 0xfe22bfc57f0db1 0x41e643f98002)) (q (w 0xf3e00083ce879b 0xd4a1ffc00107fd 0x41aa43538002 0xd5e000835686ab) (w 0x221a3e3c0010f8d 0x43aa48878002 0x9be000826e8eab 0x1cea3bcc0010ef1))) (q (q (w 0x432f473b8002 0x1cb6000872c8cbf 0x18e2331c0010cc5 0x445346398002) (w 0x135e00084d6914f 0x1622463c001118d 0x41fd45898002 0x1d26000874887f7)) (q (w 0x247a39ec0010e79 0x42d5491f8002 0x194e00086528b57 0x286230ac0010c29) (w 0x42c34a198002 0x199e00086668b0f 0x21c251ac0011469 0x421848718002))))) (q (q (q (q (w 0x1e36000878c8863 0x2a1a32ac0010ca9 0x44c54a878002 0x16f600085bc9317) (w 0x297a3fac0010fe9 0x43994a5f8002 0x1cc600087308e67 0x25fa000c0010e95)) (q (w 0xf2450b845b094e 0x25fe0ea869e8e97 0x9721e6c5ef0799 0xc1cb4ae5803e) (w 0x5521cbc5b1115e 0x28ac0ea45b18036 0x2843704a2b83a6 0x26d435440a1862e))) (q (q (w 0x16aa370c6e70dba 0x20f22d5c31702fa 0x20f622d85411592 0x21d41d6886511bd) (w 0x171c34f487587a6 0x20e4164826111bf 0x53c17889ec936b 0x14ac232893493db)) (q (w 0x88407349358a5e 0x9e412b8a1681cf 0x56e0ad81c284af 0x22fa564c4a7134d) (w 0x6dc1844ae78a02 0x193442a4ae99186 0x128c1e44aeb800a 0x5f448c849a95db)))) (q (q (q (w 0x5860b084568937 0x29fa0adc15b027d 0xb1a22bc5d10b5a 0x15dc0918263053e) (w 0x4bc099817502f6 0x17442d681c7038a 0x2bbe03a899a94ff 0x197a512ca25058d)) (q (w 0x1c2d24af18f26 0x2bce0b9829a8b4b 0xb5a57ac17d114d 0x110c17381650032) (w 0x27ac081401988c6 0xb9e0a481908207 0x17de26f85f707fd 0x962073c2b301cd))) (q (q (w 0x7443194af784fa 0xc3c3c788fe95f3 0x111e0a584468f1f 0x43a4afc14d12bd) (w 0x40c12e4afb8532 0xe3438f410381d2 0x2bf61c683fe8e3f 0x127257fc41f11a5)) (q (w 0x26640954a7794ee 0xb7c44081829333 0xc40d2809f045e 0x137c21984351122) (w 0xffc4f0847509b2 0x17d430d88030c92 0xc5c20f85e10bc6 0x34405280bc813f)))))))) (q (q (q (q (q (q (q (w 0xf4a05ec11f07a6 0x37c0958167014a 0x14d41d083d281a3 0x27f43bb80bd01a2) (w 0x216c1908048817b 0x1aac13485b48093 0x122068c9d50f42 0x1a0406880090f02)) (q (w 0x2f40da853301a6 0x4ac0fa81ab0d3e 0x27f449982d7004a 0x14ac40d846508ce) (w 0x1ddc3d1852f1502 0x4aa024c1db0696 0x2f6253852713fa 0x3463bb898508ca))) (q (q (w 0x34e16282a30d25 0x59e39a8081101d 0x14dc13c853302aa 0x1dec49987250256) (w 0x1ddc0b580d105ae 0x60e3de80491036 0x14cc29a88750b69 0x7d42af85370d3e)) (q (w 0x9840ed81831592 0x129426485210ef6 0x1ddc0b580d105ae 0x14c43de80491036) (w 0x119451b40498eee 0x206c02484cf099a 0x1bda024c7770f7a 0x12602481838ade)))) (q (q (q (w 0x16d2162c5330eed 0x75434f8a9f137e 0x6b41e983d506b6 0x4ac56482b50366) (w 0x14ac1308883047a 0x2b9c16285310a02 0x1ddc02481830f7a 0x1be42d986aa8b6b)) (q (w 0x1a7c2d9c6f30dea 0x240aa895b0bc7 0x4ac49986bd04f2 0x157c25384c30a6e) (w 0x14342598395075a 0x14ac13088830a4e 0x2b9c16285310a02 0x1cd63bb81830f7a))) (q (q (w 0xf4a43ac5370d79 0x12602485b50e6a 0x1ddc2af8ac911ed 0x2b2410045b58306) (w 0x104c2da886c946f 0x119c50a8259023e 0x206c264851f0a4a 0x14c41f483e1121a)) (q (w 0x43a2dac1830eee 0x1ca639480810ff2 0x13340ed82bf1059 0x1bd43bb8183094a) (w 0xd8c02b810901aa 0x14c42af85b3067a 0x8043958ac9023e 0x119c2da87290d3e))))) (q (q (q (q (w 0x1dec26684c90a3e 0x1ddc486881b094a 0xf941f483e10a1a 0xa2402481830966) (w 0xafe29b87768093 0xafc35e85330091 0x149a024c7bd0eee 0xcf6263881b0a02)) (q (w 0x16d64a085370335 0x1dda0d5c1ab0eee 0x1ef40d58183067a 0x35c2c183fa8357) (w 0x1be4349838d0546 0xafc29886bd067b 0xfee203877702e6 0x66c001807913a5))) (q (q (w 0x10441fd4583832e 0x1b9402486df06ee 0x157a1fdc1830eee 0x160a394c4a7035a) (w 0x2b9c1fd87290a6e 0x1ddc0c1881b0a02 0x22ba1fdc7bd0092 0x25042528465065a)) (q (w 0x60c18484cd099e 0x1243bb81ab07f6 0x149a0d5c2c50f7a 0x1d9c06943fb898e) (w 0x1a7c0be89bf0526 0x1a4c08a80d70f3e 0x8f4095872b0ce2 0x119c35e852b04c2)))) (q (q (q (w 0x1b940d584cb057e 0xdcc16b850107f6 0x1bd43de83770eee 0xb5c28088a3053a) (w 0x1ddc3de837706e6 0x10440be833c81a7 0x14c42af86bd080e 0xb5c28088a3057e)) (q (w 0x1bd41bb877706e6 0xfec069879f0d3e 0x1b9402486df0356 0xddc1b982d70a02) (w 0x1ddc29987770f7a 0x129423288d681a7 0x28fc2668309099e 0x2b2411e812a8357))) (q (q (w 0x14cc1cb433d8eee 0x116c26185210abe 0x13221cbc1ab08ca 0x12419e8397017a) (w 0x1ef406988a90eee 0x1bcc3f88476817b 0xfee35e86f502fa 0x18da3b3c4c30a5d)) (q (w 0x1aac133826311ca 0x1a7c0a985b30df2 0x140c095819f03ea 0x14dc29586bd09d6) (w 0xcb419786f50de6 0x22bc23388d50a66 0x1d9c4c288c30992 0x34c0d580bd0f46)))))) (q (q (q (q (q (w 0x1243bb85470966 0x2f60c187bd0a1a 0x178a069c5350eed 0x178e13086bd0e8e) (w 0xcf205ec0d30179 0x23ea31bc7bd1152 0x2f43bb818301a6 0x14c40e7883a8ecf)) (q (w 0xb5c1da8a170e4a 0x14cc4618ae9094a 0x22bc1b181ab08b6 0x2f43b387bd01a6) (w 0x11023d1c7770092 0x1dda3f8c45b14a2 0x124435547f98a62 0x1ddc29b82790d7a))) (q (q (w 0x6e42af483b84c2 0x16e441d812b094e 0x110c4b9812d0be2 0x1fe421686f90032) (w 0x116c50b87f105b2 0x1b9402486df07b2 0xdcc299871901a6 0x2f440d83b50eee)) (q (w 0x16cc13486aa8033 0x1e7c34f81530fe3 0x1af426585250d02 0x1ca42af82bf0366) (w 0x1ddc0948125094e 0x2f41da850d0966 0x4e009897c9077 0x1e7c34f82590fe1)))) (q (q (q (w 0x8e435e85830d02 0x131c095855f057e 0x1ddc29484670982 0x132a3f8c50d0966) (w 0x8f4095816b0aba 0x9e40aa486d8eee 0x24bc0ea812b0036 0x16ca400c7771002)) (q (w 0x160c400869f13e6 0x157c26285370d7a 0x1fc4130852510da 0x1c6428684b31076) (w 0xed41b983ed0a66 0x2f43d180191036 0x14c43de87770092 0x157a2c1c1830eee))) (q (q (w 0x132428f8467146e 0x1ddc1b984a50356 0x1e8e06980bd0092 0x267c16c8a210bd1) (w 0x4a2f4c38d07b2 0xf2c4b9893b017e 0x4e1c685eb0fd6 0x157c3f8852510d9)) (q (w 0x4c30e84750916 0x14c437c883b083e 0xfac19686810052 0x1d0c1b983a3076a) (w 0xc4c1ec87770a8e 0x1b7c0c187bd0ada 0x1bcc06986e50092 0x1d9c05e8583128a))))) (q (q (q (q (w 0x1be2009c2c50dea 0xcb43d185310bd2 0x2514162801311aa 0x1ef40c186df0dca) (w 0x1d9c05e80490eee 0x4e2c1831301a6 0x18dc07f811f0215 0x1141da83b7142e)) (q (w 0xcb416b83ed0082 0x2ba44a284a50076 0x60c00c85331186 0x1d9c05e87770f7a) (w 0x4e009858301a6 0x663748a4913b1 0x60a014ca490522 0x16ca01dc01306f6))) (q (q (w 0x230c295827904c2 0x1ef435e812b0a1a 0x5b40fe81fb0d3e 0x156c2ac84cd0992) (w 0x14c429985370026 0x60c259803b0eee 0x14ac31b855e8083 0x13340fe812b13fa)) (q (w 0x1043de8a690eee 0x1260c180130076 0xe5c11f87350779 0x4ac16b85270a56) (w 0x129c252855d0aae 0x1ef453480d10092 0x1ddc29a80130082 0xfea020c1830076)))) (q (q (q (w 0x1a7c48d859f105e 0x25cc0fd84c30bda 0x243416c86df0356 0x129c252812b0f06) (w 0x10b401d85370916 0x1b9402083d90a66 0x1ddc29886f90a6a 0x60c00987bd14d2)) (q (w 0xf1447989308093 0x1d1205ec783121a 0x27fc219805705b2 0x188c30e85ad0c92) (w 0xd240428362817f 0xb5405f847b0626 0x5f411c8259017a 0x4ac34f855f083e))) (q (q (w 0x112428f85250de6 0x230c0ed81fd03f6 0x29a402484cd0992 0x1ef435e86f50df2) (w 0x14d429985370026 0x60c01d87770a62 0x25144b740498082 0x60c02088fb0092)) (q (w 0x1ddc009803b0a6a 0x17b201dc6cf0027 0x184c47f848b11c6 0x19c2020c41f05ba) (w 0xffc1d285d706de 0x8a41d3828d0832 0x7ec0fa85dd0256 0x5f424e869f0c4e))))))) (q (q (q (q (q (q (w 0x200c27289e102f2 0x18242f385fb0c36 0x1ddc2a384330c1e 0x60c25987bd0a1a) (w 0x12620f803b062e 0x2161c882150bed 0x2fe0c0817914ed 0x3461498a4f0831)) (q (w 0x188c31085850bf6 0x151c04280bf13c2 0xea426c416d862e 0xe2430e85f90fd6) (w 0x15c405f85d513c2 0xb7c0b680db01b2 0x1ddc2a3804905b6 0x107c01d81830966))) (q (q (w 0x24ec1d48840817f 0x11d430e87eb07ea 0x36c0c080d082db 0x21606c808481a3) (w 0xe241ff816d07f1 0x2142bc86410bb6 0x10cc00a82db01a2 0x161432485fb086a)) (q (w 0x11d4311861d0c42 0x112428f8467017e 0xcbc25284cd0992 0x107c02086df121a) (w 0x60c1ec87770a8e 0xec18b87bd0a1a 0x10629886f8802b 0x14d43bb86e5002a)))) (q (q (q (w 0x14cc3bb86f30dea 0x563bb88750eee 0x12944868a511221 0x5422d88c30ed2) (w 0x60c3de80130eee 0xec02e8670802b 0x1bd42d586e4810b 0xec3bb85330a6a)) (q (w 0xda415f86bd017f 0x1b92068c01503b6 0x14d437986f90f1e 0x1ef43bb83c90a62) (w 0x3661b4803b0306 0x178430d883710e9 0xec372831706a6 0x1ddc29986f506d2))) (q (q (w 0xf8436f80d90916 0xf6406887bd11b2 0x1ddc29a80150306 0x157c28f876081b3) (w 0xd4c4bb847a82db 0x1bd420f831702fa 0xec3bb86bd0a66 0x1bcc06986e50a6e)) (q (w 0x14c41a286f90792 0x1ddc06880d90702 0xda40c187bd0026 0x1bca068c0150616) (w 0xd3c16c82dd12f6 0xf6429886f9071a 0x1ef41f086df06d2 0x236429a86e5062e))))) (q (q (q (q (w 0x1ddc00a85330dea 0x10b206cc03b0306 0x36629980d90ff2 0x3463bb80d1010a) (w 0x286a06cc0d90eed 0x116c1e4859b115a 0x6060c187bd0eee 0x7d40fc88ad0255)) (q (w 0x60c3de8777098e 0xd4c30584348527 0xb6e0e98057025a 0x7521a7c7291062) (w 0x26b44ad42db85b6 0xb6c0b9819b13c2 0x107c3728317069e 0x14cc15f86f50a6a))) (q (q (w 0x5b426584490a3e 0x3740c086f30526 0xe0429883450df2 0xc2c068869f01b2) (w 0xec00a83690e32 0x4c3bb87bd0306 0x34616c8356802b 0x149a06cc2110c5d)) (q (w 0x544a640dd8aae 0x1dda0b6c38d070a 0x541e9418190ea 0xb6e0208776857f) (w 0x34c372416d82da 0x54273416d82da 0x2121b7c7770f7a 0x1bd428085ab11b2)))) (q (q (q (w 0x14dc29985270d7a 0xda40ed82930d3e 0x1ddc1b784c90996 0x1b943de8183002a) (w 0x23ac1ce436f81a6 0x1b7c1ca82f68713 0xda40958601056e 0x24d42af833d047a)) (q (w 0x27c1c482d50a02 0x4c29b85330dea 0x34c372816d002a 0x1bcc23384650892) (w 0x1be40c1836f08b6 0xbde3bb87bd0a62 0xbdc1d685310711 0x1ddc1b7846508b6))) (q (q (w 0x1ef40c180150026 0xb7c548401381a6 0x17ec31f843307fe 0x187431084f90c92) (w 0x1be420f84751082 0x8a429b86bd0ff2 0xb5c09586f30746 0x1124232846708b6)) (q (w 0x14340c187770a8e 0x8a637a83170f7a 0xc5c20f857d1081 0x1ef400a87b90df2) (w 0xbac1ce42df8eee 0x1bcc573844105ae 0x8a43dc842d05be 0x129c252849f0dea)))))) (q (q (q (q (q (w 0x543bb80130916 0x1b943de816d0306 0x155c45f401381a6 0x1bd42d581808453) (w 0x2140ed83690dca 0x5ac09581f50d3e 0x22fc281845b0a5e 0x8a446188d90792)) (q (w 0x1ddc3de8ae701a6 0x1ddc2998183002a 0x12446886088303 0xb7446983350866) (w 0xf4c04f86df0c02 0x132426686bd0892 0x5b400a87770a6e 0x1bd420f86e5062e))) (q (q (w 0xb6c0c086f3058a 0x1260c180d30026 0xf4c04f86010dbd 0x27e37980150892) (w 0x1a7c48e8085017d 0x76c149812b0a02 0x27c26588ad0a4e 0x543bb85370d7a)) (q (w 0x1241b487bd0306 0xb1437a86e502da 0x34c00982db0302 0x14dc2f1852e8093) (w 0x1ef428680150eee 0x5402484670c86 0x134c0c082c50966 0x1260c187bd05b6)))) (q (q (q (w 0x1b7c275884d15fd 0x12420382bf0c72 0xb1437a8317083e 0x1bcc372816d002a) (w 0x1ef400982db0302 0xb744a6404981a6 0x112430e86490866 0xc5c20f82df08ea)) (q (w 0x124245849f0dea 0x4c16d81810de6 0x543bb80d30dca 0x133a009c16d0306) (w 0x2494216401588ca 0x12623387b9116a 0x1cac042c5011239 0x4c01d409f894e))) (q (q (w 0x206c574812a8027 0x2b9c02485030d9e 0x374264403b917e 0x119c253812a817f) (w 0x119c09540d3817e 0x26942af40dd817e 0x235419082d70a02 0x2b24004807706c6)) (q (w 0x2fc23280d301ba 0x19341e9839682db 0x133444f853504ba 0x3340888a2e8303) (w 0xa0c1cb83d3014a 0x13340ed846704c2 0x43a052c5350026 0xf541e9835d0152))))) (q (q (w 0x1afc3c686a4819b 0x334183418393fe 0x156416b834906ca 0x6d4052852b0a02) (w 0x15c2328467004a 0x1a7c331877d0306 0x7f40fa816d0302 0x3745648533017e)) (w 0x4c06984cd03b6 0xa58a6e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4722911480553876881456),(9,129),(10,1121528812326690992),(11,109962371203209),(12,52176945458194211648724393209652174875),(20,777497074875149279111913291823),(29,9335174030110903435342),(32,2072690),(36,9335174030110903435433),(40,321265438430319699119964784956359499186314),(45,13892796561),(50,1058442681200550027),(51,1085496716705276043),(53,1040428282691068039),(57,62871780364736984255660168),(66,9335174032310597427345),(67,7969934784534362136723),(72,3570132469184064351383507946291334),(73,6899911046515666509959),(74,8523364131641947734150),(79,76473745654651475627057297),(80,6774904233079173723743311811403790),(81,138550948626493),(82,5132066196709703843582751123341446),(85,116010826260627),(87,1360182748199043086),(88,8855274904080005603375),(90,66498779238543056822231180),(91,7969952807180618113160),(93,4462655056206179551408873255616652),(94,616564870211051010642616639692),(95,9335174030110970544336),(96,11585118260682304167978),(100,111829918476942290041921591),(104,1504311682250915854),(105,76473745654671819478270132),(108,34758831188952601950732314),(110,76473745654660274069078188),(115,6899906537418346700947),(123,1925244),(129,7932942225992777474203),(130,130872972202249354069016623),(144,21269960392203468486235826836610613295),(145,222104838832168),(158,10847144907794660253719),(159,6125540256393235927987932551790632),(169,599232499111769452597506064552),(171,126456051392551),(173,6125540257300004097690147737665578),(176,36271648864101102483046444),(179,579420925823140137023766388902),(193,6125867125761287662362824324538382),(194,32038452888361113923944458),(199,842269349062525062),(200,1058448728514674830),(202,132505044328583),(206,8633913996085943459883),(213,626472924402985975673557475504),(215,36574175471422334178689049),(220,1121528813870096557),(230,584378731421040985658298343599),(243,594281947880267333963476230187),(251,824254950418817166),(257,1080965627274166416),(267,13355929156955920621615),(269,76171514199765411257778348),(277,6368958884011645846577117779017768),(281,36272091640024608841080881),(299,9187564043223428407462),(301,40380168722265586348964992461672210598),(306,1842038771873669164),(310,63145794043468081231188187460934246448),(311,4722911466257004249113),(332,842269348727054478),(359,222656742391880),(369,1121528813870399654),(371,8670811988390866698375),(386,1117010919316668568),(388,1121528813870252208),(391,12322888959833724805134),(401,8486488680436113498246),(403,76171182131349388753494155),(404,113263389532298),(405,576949579437753854169768378502),(408,1630361895557636173),(416,6125438744705404038538038238920710),(417,132505983885488),(419,1085489020795486384),(423,189339366680804412994347176927521002374045564848955466),(424,11476779147),(425,1504246261309063182),(426,1504246261309030414),(427,1504245711217672206),(428,8633913992245169840270),(431,614091105900292572028834799814),(437,13577366650333038239821),(440,100949475365900790123339790),(442,116562259992721),(444,133603012305043),(449,8855414550312466382990),(452,599232500292505204447992463560),(457,139100435464246),(459,42041886283446800654808606618464780473),(463,8043753310219270668434),(467,921139219441970303187357696050),(476,76171514204273961841959128),(484,1121528814205984944),(486,1932092624492609558),(487,1540278906820018198),(488,977399330801049742),(493,1824024375511933004),(495,117657945710681),(497,1878064824006098994),(499,119311441690777),(502,136903761952921),(505,13651113095330943262770),(510,579421832443488136436658954287),(511,1558295504352788506),(512,986406527102468231),(518,11806479189566281744401),(519,10537353361),(520,139103053611165),(523,316947410622438421332469669935),(525,4722776353871411855374),(531,73450914556265487358607560),(536,576487143736950822),(543,133056142303399),(546,14698537099),(547,1040455772025577647),(552,36573880323514957748928556),(554,33853797224871843798024232),(555,130872972058101729594703886),(556,891425031574052344718489354278),(558,1085494517279613073),(567,74962256293718160435437736),(578,130305752514731),(584,11437499272096421175334),(586,127008090284233),(587,37783101318056363772248104),(588,33853944816841031007174696),(589,60486364449180741083376461566812971040),(598,1080994218401956011),(600,1121528814205796553),(604,9298244509318174679241),(619,7708172398800220013494626989596701),(624,1360112928539418638),(625,134704335896755),(626,12322906976431257542726),(631,1657386792259280913),(632,4722830383870988599310),(642,1121515068766748853),(644,1135041812513841332),(645,74962366951659658565574834),(662,1121523865061097589),(679,11806425144171730042905),(688,16913399937),(689,3539072),(696,213856219643910),(697,8486466158039661658246),(698,213308745809960),(699,222652312666118),(701,224853617901608),(703,9298276038911934242894),(704,9335174029561080512725),(706,3547451),(707,4722848401019082522671),(708,68723436568618),(709,127008023109774),(710,3911169165215450349574),(711,623997044324487282614945054891),(712,220455571390504),(713,3187043),(714,164378196393990),(715,96218006110347),(716,3186983),(717,1121523315976298665),(718,32038674276311596202786826),(719,8560329705972183711912),(720,11745362055),(721,38687840053155602192662542),(722,96768768565387),(723,1135037413930442924),(724,9298244509318241452204),(726,3547439),(727,819750800968704143),(728,1035927981128999055),(730,9335106457972940046507),(731,1085495067438088337),(732,3547447),(733,129204361674891),(734,4722884429816101527578),(735,12550561934),(736,1085463729074913426),(737,11745247375),(738,14020088512500852293692),(739,127005942538415),(742,1360149213027319846),(743,38689795660247137419395104),(744,3547457),(745,114363102478471),(747,218258695880776),(748,1121530461929537689),(749,224306009833544),(751,12359895052267089952816),(754,1135044011537080521),(755,3514703),(757,3449175),(759,3514711),(761,3383643),(762,3416411),(765,3514715),(766,130307833077937),(767,1441220604195176496),(768,100949254004974105169363023),(771,1914089222441615402),(774,3481959),(776,968389381021966478),(778,28455182449),(780,2974017),(781,3416427),(783,8523206506205483950226),(789,1035946125889749135),(792,1085494518957400233),(793,8523413693231168536710),(794,96218408665137),(797,11806492700365767835677),(801,1121528812863414441),(803,13208386729564038815782),(804,3449191),(805,1089990971020664967),(807,66524144861216),(809,563016481593065532),(810,576493741612023834),(811,1089990971021189255),(813,70372771102752),(814,10537353369),(815,3408000),(816,3440768),(817,3473536),(818,38689869442725882091987023),(819,563012083009585200),(825,8486322008206566809616),(826,1040432681274572938),(827,131953073455153),(830,136351656902713),(835,136349642858551),(837,1116992773615460380),(844,1080949679992578107),(848,131951059410991),(849,9150639005139001606187),(866,100616455323795),(880,7261672156419722481872720093634607),(897,8929260079443331440723),(907,95667176218673),(908,14832836817),(909,113813011112078),(910,1094503917571063974),(911,4722884447410435317786),(912,1053962174002225353),(913,136354877808745),(914,833263249520951440),(915,1058459725644046478),(916,9335151512112028033195),(917,9335151509361906786461),(918,3506304),(919,4722848418613416288282),(920,576491541783379985),(921,576527279736946744),(923,3383611),(924,14698111110),(925,576527280542253112),(926,4722884455657577693222),(927,1035928531555958918),(928,12281389107),(931,1053944579802652841),(932,563012083009781840),(933,616567288468577138173910843565),(934,1053962173196869770),(935,37480722275684918531293224),(936,11142297321521979711530),(937,1441214006924009504),(938,576491542320398358),(939,10268844167),(940,11142315338119512449038),(941,8043712770668483002454),(942,1396182408629731366),(943,76473708761179823164465352),(944,132506722082992),(945,14430118089),(946,73148498426729119146459279),(949,6862977020473640075402),(950,1044962122311065775),(951,1121523864993988761),(952,3481935),(953,3449143),(954,3416379),(956,38690238436154151035953181),(957,9187564043225576104141),(958,3481903),(959,9335169526511208620205),(960,80273946493006),(961,8634058125577939419334),(962,73148498426729119146401926),(963,13892706350),(964,9597206574),(965,11745312903),(966,4722830383871055749134),(968,127005875388591),(969,3416445),(970,1121530462063755417),(971,16643465271),(972,16644489273),(973,136901480038553),(974,113810192179339),(975,113811266068650),(976,12550668435),(978,120411020517523),(979,12550627462),(980,11745312907),(981,12550791307),(982,13892968602),(983,1117027414004408500),(984,11142189231282564939793),(985,14698152083),(986,8523413684433464967302),(987,1896072624640409638),(989,16644964481),(991,1085494517078286505),(992,1040432130981970062),(993,8486484121853924925523),(994,10402971706),(995,68722698223645),(996,1035930179346415677),(997,1135035759427665981),(998,13208413754460270542886),(999,128650578813027),(1000,102816149790859),(1001,85772108693646),(1002,118761685950611),(1003,118211795427475),(1004,9150670557827942449320),(1005,102816686727315),(1006,132505715417264),(1007,3481969),(1008,138553096110173),(1009,1135039063399211180),(1010,127007553347719),(1011,14429134919),(1012,11806492698715896414225),(1013,3449203),(1014,8634058125027579388042),(1015,8634058125027579117706),(1017,10738704531),(1018,4722911480553876947000),(1019,15200693609928325333021),(1021,532377693099126095157325324426),(1022,1918659564040838266886),(1023,32340684347767820887670790),(1025,3416435),(1026,11142315338119445266446),(1027,10537279627),(1028,8966153565948462915718),(1029,111830250545370408986271794),(1030,75264524642109967228846280),(1031,8633913992245169733770),(1032,130304208887976),(1033,127008760782983),(1034,1445688469694529562),(1035,9799082127),(1036,13355925639),(1037,132505379938511),(1038,7600842269375557877894),(1039,118210789073042),(1040,13208332681418425950255),(1041,8486321992267675230262),(1042,1040455770549117063),(1043,13892845703),(1044,8892393606303452627088),(1045,11806492734450561318944),(1046,32340979549718945017839630),(1047,3481963),(1049,8929061901823173083271),(1050,11585073225236054728730),(1052,11806492730052850343968),(1054,9298280541963484094633),(1055,9187573055923462799573),(1057,1062978720112394410),(1058,1085497268072161446),(1059,9187577558973266985127),(1060,623997044361407791257462661287),(1061,14020088508102268911676),(1063,12349530163),(1064,13892796551),(1065,117112015798416),(1066,1035946125889749126),(1067,13577366650333239574576),(1068,1040449725315760270),(1069,114363102093451),(1070,94018982756491),(1071,102265051390013),(1072,121510464995532),(1073,6789226075725338370219),(1074,114363102478511),(1075,936862535503896711),(1076,13577348635934797389872),(1077,1080963428250878096),(1079,118211594543239),(1080,4722884455657577725994),(1081,136351858401432),(1083,9298280542513307254996),(1084,113813011087535),(1085,8486326528306452783238),(1086,17833685210871661313736710),(1087,87971266175115),(1088,31131758528153741401669642),(1089,136905573990569),(1090,101167352160403),(1091,563016481593032760),(1092,10738606215),(1093,4722848418613416312911),(1094,127007620407462),(1095,1135037413930541228),(1096,7505387856700126030729720984199195),(1097,13356005721448725102666),(1098,931027632500442595834974175257),(1099,9298244509318241820880),(1100,8892375597952793968813),(1101,127008023134415),(1102,11745304721),(1104,13892796555),(1105,9187577559523492823249),(1106,1261601),(1107,576493191252230170),(1109,10335928353),(1111,8486466158589753508040),(1112,13208413754460270772294),(1113,100617193595046),(1114,1121523315976634537),(1115,127008761110697),(1116,981886983818403975),(1117,8560329705974331457736),(1118,1040455772629491847),(1119,1121530463808970968),(1120,1080992019110232231),(1121,1121528814205984976),(1122,4464634531777024884761),(1123,12323397936965327913039),(1124,11806461172968749006865),(1125,128106460790951),(1126,264944558653512676857186967592),(1127,933994),(1132,132505379938449),(1133,1085496714625130601),(1134,68723436552224),(1135,127005942538286),(1136,1053939631262097546),(1138,37480832969660159670714408),(1139,1310747),(1140,1085494518957547718),(1142,132506990485703),(1143,132506990485680),(1144,222108463186019),(1146,828762948495360138),(1147,828762948294213779),(1148,127008090284167),(1150,101167351947411),(1152,1666466566462398514),(1153,1089973376687325330),(1154,1089998115900416135),(1155,136904701567177),(1156,136905574121529),(1157,1121528814004502732),(1158,136903762043084),(1159,130306356682952),(1160,8560329705974532849870),(1161,136349643120727),(1162,9298280542513911234761),(1163,11806492736649853075488),(1164,1441220604195110944),(1165,1139547610493149365),(1166,1121528812594897041),(1167,576524531696156754),(1168,102816619479187),(1169,138554573144173),(1171,797232803033186448),(1172,8892393620597372199057),(1173,1085495067303846033),(1174,113809990828177),(1175,8744810635517526139046),(1177,118761685901447),(1179,127008090284239),(1180,9187564044322335940742),(1182,224857711607857),(1183,136903627759817),(1184,114363102224523),(1185,297140974715045566830726447156),(1187,1163297),(1188,114363102478351),(1189,8855486620551492485288),(1190,14497235030),(1191,133605160050835),(1192,136353804386393),(1193,1058460275534569670),(1194,76171514199766512648708300),(1195,270363),(1196,9298212923638247186507),(1197,96768768655499),(1198,9298244509318241714379),(1199,1040434330005201038),(1200,13355924648406880313355),(1201,1040455772629557383),(1202,1044962121035997319),(1203,114363102445713),(1204,1089990971155439762),(1205,136904768413877),(1206,1139530566184034442),(1208,8634058125027780444298),(1209,12618090910408166268998),(1210,1139547609419407541),(1212,8892375600151817486536),(1215,96768432914478),(1216,9298280542513306992820),(1217,13892845713),(1218,1121528814205788361),(1219,113648177448561211406712936),(1220,10537361542),(1221,62126433886240),(1222,114852675792881974466011165),(1223,118211392684167),(1224,1441220608355901472),(1225,213308745850927),(1226,9298280541963685331113),(1227,222104838873135),(1228,8892389088408227872910),(1229,1085463729074946190),(1230,8486322025257252274310),(1232,8117414157133615882380),(1233,1049465169229701254),(1234,121510532145365),(1235,1085497266528559277),(1236,119311441510457),(1237,7933036814230610911367),(1239,1085481323207401670),(1240,16242204891),(1241,623996742093032377854448730280),(1242,96722588789161495926112288),(1243,9150670557827942441133),(1244,12685074613),(1245,13356577678601401155658),(1246,118211795869831),(1247,114912857038895),(1248,8043717278673002873019),(1249,120407261847691),(1250,69823804979453883109982342),(1251,9039994569494434865294),(1252,73148498570861901555843206),(1253,74962293209700666021634215),(1254,133602945056915),(1255,4746653365566915461945481910894726),(1256,4746653365566915461932287771361414),(1258,101167351988371),(1259,113259362263121),(1261,8671005660219421343883),(1262,932346290217803914),(1263,12618662937388286410774),(1264,13355924648408021327914),(1265,1117027414004392116),(1266,1058442681200779430),(1267,14020088508102268911645),(1268,1085463728873414798),(1269,133603213639863),(1270,8929264577001349898375),(1271,101167351849095),(1272,11437499272096421175318),(1274,75264524642109965081100456),(1275,8486484121854260568154),(1276,119860592730187),(1277,11437247068317056942099),(1280,96723363782084074471358512),(1281,132502896590993),(1282,1711436585126035516),(1283,3383424),(1284,96218006110353),(1285,8486344547653704114310),(1286,1914089222441812010),(1287,932341891634380939),(1288,8523413693231168536719),(1289,932345739992227975),(1290,12349530272),(1291,1121530463808970936),(1292,563012083009732650),(1294,132503232192687),(1295,15975398314228970872870),(1297,579425459663898571157869510798),(1298,70372771168304),(1299,70372771168288),(1300,68723436617760),(1301,8597218666330316988586),(1302,162181455118376),(1303,70372502667296),(1304,97315369451552),(1305,576493741612089370),(1306,563012079788089376),(1308,9335174032310597722319),(1309,61479310120983581885907971940762877992),(1310,11142099159290017587238),(1312,14698127513),(1313,9187564032779745624237),(1314,10738704529),(1315,133603012305077),(1316,11585037196439035723823),(1317,111829881547431942942285874),(1318,8633913992795529773222),(1320,16980459747),(1321,626472924366146514227314466984),(1322,100617259786279),(1323,13429788193594314154028),(1324,936862535235256395),(1325,7261399777570449922909246547361830),(1326,101167352111273),(1327,9298276038912739868732),(1328,96768164479022),(1329,66497856824778177679360139),(1330,1135020366264647741),(1331,932341341542989959),(1333,788225053955334286),(1334,70126220951324129169359015),(1335,132503232192657),(1336,8486484108109022879815),(1337,792356585258722914493660520480),(1338,995410430440046736),(1340,136904768684089),(1341,127005942538409),(1342,12282282041),(1343,1072094761824330511264897974286),(1344,1121528813870317752),(1345,1085463728604979342),(1346,133602945179801),(1347,544997681010171936),(1348,13208332681419566997542),(1349,1117005969499996217),(1350,109411734719758510718410799),(1351,111829881506892948957519927),(1352,1824007880823758854),(1353,98967926169768),(1354,108203104088588605979025455),(1355,9150639005135377129515),(1356,8855491099955487432747),(1357,1117012018358452376),(1358,9298212957725321977899),(1360,8486484144393913065499),(1361,1094475876803018909),(1362,127005942538375),(1363,1040432681274458250),(1364,1747463179698798632),(1365,127008023109771),(1366,842273747645841542),(1367,5111781311226121239389141825085612),(1368,1085468127255666827),(1369,102814606057617),(1370,1089987120784138406),(1371,96217737674904),(1372,10335953035),(1373,69520097640890996618215539),(1374,1085468127255675049),(1375,8486466158036507517062),(1376,109412029908202684592807978),(1377,11585379470010715938842),(1378,70729798237272470224715911),(1379,75264524642109967430238414),(1380,1139543210836074669),(1381,623997044324487282064853745838),(1382,626472924513770026206316077244),(1383,69520134529876093897367686),(1384,70730204160229230425260170),(1385,1062963870932803631),(1386,10738704523),(1387,87971467444358),(1388,10201727009),(1389,981863889644036125),(1390,11806492730052850417711),(1391,96723215973969597569564704),(1392,12550643865),(1393,1121528814205796521),(1394,109413756493959),(1395,9335174030110903435477),(1396,1121528813870252205),(1397,8486470661088258408595),(1398,9187564045425672847533),(1399,1085463729074946187),(1400,3121280),(1401,846779546229489707),(1402,4722848400468722704410),(1403,136901480038569),(1404,571996610354788214841436921990),(1405,102816082608270),(1406,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc09a841f0d65 0x10dc09a86af086e 0xd9416c86f3019b 0x19243be818300ae) (w 0x1a7c29b86610cc6 0x76c05f84490026 0x14c4266853303ea 0x962069c0d301ba)) (q (w 0x24cc5648535072e 0x5b429b822682db 0x14c4052800501a6 0x2282052c0bf01ba) (w 0xef41ca800910b6 0x8fc29a855b0356 0x119425282d70986 0x2fc05285030a56))) (q (q (w 0x3760098a2e81a7 0x1bcc16c86490199 0x1a7c03883650cc2 0x133429981670402) (w 0xe5c499815501a6 0x4a423384490026 0x14ac11e853504f2 0x14dc05f80a50a06)) (q (w 0x1a4a052c03b0a62 0x2fe00986bd0c76 0x2b32066c013140d 0xddc40d84110a02) (w 0x59e0098a2681a7 0x4c164416d853a 0x21c08881668303 0x1dc0864087853a)))) (q (q (q (w 0x44441380090307 0x8f4141808702da 0x60c028408784c2 0x4ac1408ad880a3) (w 0x34c05f811100a2 0x220c2638261010e 0x172445185270a56 0x4c0de8a071472)) (q (w 0x14dc299837306f6 0x232c00187ee80a3 0x149c26381d71346 0x14434f80811472) (w 0x1f4a028c5350a66 0x21e040812b0e56 0x24e400f800315a1 0x60e002890281a7))) (q (q (w 0xcb42b987d50011 0x149c06981830f0a 0x21ec395811e8357 0x6ac03e87650256) (w 0xddc1bd881b010e 0x14d4299853706e6 0x9e445186430a62 0x28e4028852b04fe)) (q (w 0x1b2a028c03b014a 0xe141c6808787a6 0x1ae450387f6814b 0x19fc34781130a6e) (w 0x1194130827f0e56 0x4ac25385270a56 0x247a0d5c64312ea 0x1b4c366841f014a))))) (q (q (q (q (w 0x13ec36b85330a6a 0x1b4400981ab09d6 0x21a052c03b00a2 0x1fac26f8a8f070a) (w 0x1b5c108841f0cc2 0x14c435c86d30d9a 0x1b4429b85330a6a 0xec02880a50d4e)) (q (w 0x281c316403b8026 0xc0c2204087897e 0x4c32f40a59176 0x89e009872c8357) (w 0x844114c0130ea9 0x6360c68a6a8503 0x247a149caf10aa1 0x79451742bf8026))) (q (q (w 0x2860508352858b 0x196a16dc3e30cbd 0x1dc433142df8026 0xbde1bd84cc85d7) (w 0x133a181c6070cc5 0x20bc331430788be 0x12342b38292867b 0x7542d881d28527)) (q (w 0x10d430686628693 0xdbe009878c86bb 0x1152162c56f0589 0x92422c439182be) (w 0xc0e18b8302872f 0x4aa1d1c0130ac5 0xffa158c2b30562 0x1a9c357838d062e)))) (q (q (q (w 0x2bc42aa42b38d52 0x7240f380b0877b 0xbac30040b1838e 0x1724322889483cf) (w 0x35c1518654878b 0x45415182de8797 0xfd6276877887c7 0xf3616e83cd0e59)) (q (w 0xef21fcc0130cc1 0x7b455443bd854a 0x7b616582c903d2 0xfee38684090d2d) (w 0x126219ec33d08f5 0x4c19e43398672 0x1066009858687ff 0x1f6222ac2af0d25))) (q (q (w 0x205224fc125094e 0x229a263c0bf0546 0x14d44b644e78422 0x13ee009843089f3) (w 0xef42a883a909ed 0x13de5038651054a 0x7621a3c719068d 0x292c3654297852e)) (q (w 0x1b3436b86d30da2 0xf3600983cc8a4b 0x215a2aac7cf0de5 0xfcc374456783ca) (w 0xfce26e838d0dda 0x25a429583af0741 0x13764eb86f68743 0x1be4372871f0dbd)))))) (q (q (q (q (q (w 0x285c1f582828adb 0x4a448e84fd107e 0xbfc0b04283824a 0xfae13c8a4682c3) (w 0x2a041da87dd07dd 0x2040864579942e 0x160e433825c8afb 0x216a2d5c003157d)) (q (w 0x2932047c5a5011e 0xd922d2c12b0282 0x252a19dc3670676 0xf5a2d8c8c10e9a) (w 0x19c22d9c2ed0736 0x4c51245d58e62 0x178623384ce8bbb 0x178e0a2827d04b9))) (q (q (w 0x1461a5890d00a1 0x282a2f4c1e51531 0x37c20745ed800a 0xc8e0028322881f) (w 0x20e22fbc569122d 0x62c57745f98ade 0x182629b883c8c0f 0x21ea1fac56507e9)) (q (w 0x2044e84565800a 0x173e2b785ce8c17 0x26d2000c56b0001 0x96c44d456f8ade) (w 0xff61fe86e484b7 0xb2a0d2c1a50935 0x15ac3fa42cb8026 0x15ae094874a8937)))) (q (q (q (w 0xef2081c1031429 0x9e452943bd8ad2 0x96e176825a8ad3 0xf2418482830b4d) (w 0x76c3cf869e8507 0x1c6c48783628b4f 0x184e06b86928c1f 0x2841aa8a710db9)) (q (w 0x19c438b87b08143 0x1876271884686ab 0x19c21b8c2eb06e1 0x15541ae462183c6) (w 0x1c0a1aec6f30df2 0xfce16d880307e6 0x1bc2311c1631165 0x248c181462f92b2))) (q (q (w 0x158437286cf0dea 0x1bec39189868ac3 0x1c4231bc7bb0dee 0x17da31cc6b104d6) (w 0x46c444463f84d6 0x139e00984e68c9b 0x10ac26f82050f21 0x25e2215c4d3083a)) (q (w 0x19c21d9c3b30e32 0x1782330c693022a 0x128457145e183f2 0x1ace33b865a8cff) (w 0xa3c01881a10309 0x5340ec41858522 0x13242ad88968343 0xde429184e88d97))))) (q (q (q (q (w 0x10a4285894f044a 0x253c112839b0b66 0x116c1d983b8844b 0x112c2ef830e8737) (w 0xece0098ade861f 0xee6357882b0e15 0x1c7a214c0131115 0x4c331450b8026)) (q (w 0xd4a2d9c60d0a47 0x5f432a4353862e 0xb242fc86388bbf 0x292c38042c98026) (w 0x1b8c38786eb0e12 0x1b3600288088c73 0x1b5e34d811b0cf1 0x15d236ec4d31229))) (q (q (w 0x98c1338993147a 0x1bb606289fa8dc7 0x1c0e1e483450611 0x5616b881b0029) (w 0x10c42e482490bfd 0xa940be8a070b0e 0x1a0408986928b0f 0x1b0420f86be8e37)) (q (w 0x1cd641186ae8e3f 0x1d423a1c0811445 0x4c175474582fa 0xf240b189f485d7) (w 0xf0c128416385c6 0x109430282650e66 0x16e4331860d086a 0x9fc12e42658ac6)))) (q (q (q (w 0x10964e581d68787 0xb9a21ac111104d 0x86414342e780fe 0x97c12e802302de) (w 0x15544dd40238042 0x1a520b7c6f70dea 0x27b23a5c707055e 0xc343c1474d8a7a)) (q (w 0x11ae23582d105d2 0x26bc3aac5410659 0x1d9e00182d105d2 0x174c26684a90659) (w 0x26fc517432d8006 0x1da6509869e8953 0x4ac518832d0952 0x1d9c23682790a82))) (q (q (w 0x5c413085430026 0x11aa3b3c74d086a 0x5c42a187670a82 0x15042d841718e9a) (w 0x11ae00185e304ba 0xb44174830d1381 0x34a174c46b08d2 0x27bc0a4801f0676)) (q (w 0x972069c25d0a82 0x34c4b8846d02d2 0x5c4001874d05d2 0x34e0b889ef0a86) (w 0x19bc33c880b0cf5 0x1bc43e3869082d3 0x1504069417195fa 0x1a8421a8a2e81a7))))))) (q (q (q (q (q (q (w 0x80a174c2610026 0x52453381d70312 0x80e174869f00fe 0x1fba174c3f30cbd) (w 0xc03f82e715ca 0x1c52173c2030a86 0x12f4000854b0a52 0x1d2c189858306d2)) (q (w 0x44406a898b02e2 0x14dc413885101c6 0x34c36f82e909d6 0x17ec33b869f0406) (w 0x18e4503862d0e5a 0x4c173865f1006 0x1be429e85430e9a 0x1504101884f0a7a))) (q (q (w 0x1f43aa83668407 0x1b9437c897305b2 0x1cb42f783730006 0x150c29e80130406) (w 0x98442782da85cf 0x1bec398838d0a26 0x4c33886e50df2 0x150c29e843505ce)) (q (w 0x98425442e78dbe 0xb9c4b585371302 0x34c29e8013086a 0x132419f875485cf) (w 0xc34f82e70ba6 0x34e10180d30a86 0x1fc0a4829704bd 0x19dc51740d381a6)))) (q (q (q (w 0x1bec0d786808407 0x10d44a886f70de6 0x1a7c069837b035f 0x6be0d7869e852f) (w 0x10d44a88a070789 0x6bc37d86810026 0x6be0698757052e 0xbc4036814f0045)) (q (w 0x23d2011c0d3035e 0x1421a8a2f04c2 0x6be0eb81db0006 0x1b401181490026) (w 0xdd41b2402381a6 0x1404423429780da 0x29bc19642e79092 0xb9c178c37b0a82))) (q (q (w 0x2b940498219052e 0x150c4f5825d04b2 0x18e210cc02301a6 0x174410287530a82) (w 0x4c32f88030ac6 0x150c178869f0446 0x4ac13080d3086a 0x8c2f1821904f2)) (q (w 0xbdc251832c8447 0x97a14bc37b03fa 0x15ec30b8459025a 0x18e4384822d083e) (w 0x784331860d144e 0x1c3c380865f1006 0x15040098a2f03ca 0x67c11182970a7a))))) (q (q (q (q (w 0x86413082790256 0x1a7c2f1850d0a86 0x1d340698023086a 0x8c0a481ae8047) (w 0x8e00980d300da 0xc011876b0255 0x23d2069c07f0292 0xc00280d302d6)) (q (w 0x34e03f814903ae 0x34c13c800511e9 0x28d437e40d38006 0x1a620d7c6bd0dee) (w 0x28bc0f286c30c9a 0x1a7c0098203144e 0x88e2c487128433 0x1f40c189c7108d))) (q (q (w 0x34c34f81af0a62 0x98410c422d8046 0x86601180d3045a 0x26c2116c45b12c9) (w 0x195a14bc9630a76 0x96e0a788f904b6 0x173a173c22d0ded 0x25942248aa504c2)) (q (w 0x34c34f81e5086a 0x8b6116829704b6 0xb9c11683690fc9 0x96e0028832845b) (w 0xa5e2e9840310a1 0x14e40958a310659 0x60c130827904fa 0x1f41b2801f15ca)))) (q (q (q (w 0xa5c21a80230026 0xa5e03e898e8307 0x243449941838306 0x1752173c18306e6) (w 0x60c1bd82f18026 0xb9c21a80d30d3e 0x157c2608528861b 0xa7437e84111472)) (q (w 0xf8c32d88dd0d26 0xdec35e8671137e 0x10d4186826106ee 0xb9c01180d30d3e) (w 0x9620c1c0130306 0x8b4437825d0c3a 0x2341b242e78306 0x24cc17783830042))) (q (q (w 0x1fc0a481d701a6 0x186423c40218306 0x248c130817d0bee 0x14c417386bd0dfa) (w 0xc4c18e89690a7a 0xdd439389ab0dea 0x21bc0c1800500da 0x1a7c499890d137a)) (q (w 0x60c1c140218042 0x1f4010893305de 0x10d411681830432 0x1b640d835e8043) (w 0x231203fc0031589 0x1e4567408d87be 0x49c43540798006 0x60e038858a81a7)))))) (q (q (q (q (q (w 0x241210cc0e11141 0x111c319801d15f6 0x8dc549422d8296 0x72c47a825f0c46) (w 0x6b40dc8a2a85cf 0x1bd439786ce85df 0xc7632084f6861b 0x11dc2c4893d09aa)) (q (w 0x1854417848d0182 0xa9414985630b0a 0xc7649e831c865b 0xcb426a89430975) (w 0x1f7c06084770b12 0x158c2c28615105e 0xcd415282930752 0x2332196c48d077a))) (q (q (w 0x99c19a832d05fe 0x1f7c2ff86670976 0xea42b185d10c2a 0x12341de82a50526) (w 0xcb62e883a285ff 0x1d3a19ac0130e61 0x46c086433b866e 0xd96070859686bf)) (q (w 0x17da1bbc1cb0b51 0x4c32a438384ea 0x2ba422d80a4878b 0x8de11b879087c7) (w 0xfce1b380470fdd 0x1f8a201c45b0b1d 0x14cc24481b7098a 0x6de43c8865087e)))) (q (q (q (w 0xc2422d835b0881 0xbae17584e4886b 0xae221fc0130e65 0x1a843ac42b98372) (w 0x8341c584de8883 0x189431385710bae 0x57c25a849d11ca 0xbf4017800f034e)) (q (w 0x16b432381c90862 0x200c331860d0ac6 0x107c19e83330cbe 0x83629c86f8805f) (w 0x194a17ec53b0df1 0x14f437c43338552 0xe2e0fd85b6867b 0xa3a218c71d0df1))) (q (q (w 0x111e1088491037e 0x116634080c313bd 0x43a234c38d0dbd 0xb6452c446b8c56) (w 0x11e627183d288db 0x110a244c87d051d 0x3a43d6449d94da 0x222c2a4891e8947)) (q (w 0xc5c331882f08ea 0x1b3437c44a98026 0x12fc1618732896b 0x281c316845306da) (w 0x125c136436d8026 0x4c163827104e6 0x1a02136c5db127a 0x4c56e44538186))))) (q (q (q (q (w 0x21e0098086892f 0x57410882630309 0x13060fa89e4830b 0x1316299842d0b3d) (w 0x1be210ec21d0df1 0x13a437c44e389fe 0x13a6269850689cb 0xb32216c4d30859)) (q (w 0x4c16342cd8026 0x13de009851a858f 0x145a27fc0130a39 0x4c28c45078026) (w 0xe76269839c8a27 0x12ea25ec0130979 0x4c2a844bb8026 0x146600985528a2f))) (q (q (w 0x1be228dc4d30a89 0x4c25f44fd89fa 0x147626987ae897f 0x9ba298c4d310ed) (w 0x4c39d426f8026 0xde61bc86f88a73 0x241226bc01309ad 0x134c2f2453b89a6)) (q (w 0x151600986648a7b 0x240a2a4c0130b45 0x134c3b2454b89a6 0x154e009873c8aa3) (w 0x1be2090c0130241 0x134c4e34427884e 0x160e0098a328ac7 0x21c220dc0130835)))) (q (q (q (w 0x2a1437c458f8026 0x167e00987e88b2f 0x16f220bc013082d 0x134c0a945a38026) (w 0x16c626989e282a7 0x1be22dec4d314bd 0x4c4c645cf9546 0x175e269864a8bab)) (q (w 0x195a2edc4d31569 0x134c4e445e589a6 0x13c600984f08bdf 0x15aa2bfc4d30afd) (w 0x4c22b456b89a6 0x18560098a7e88af 0x14221c4c4d30711 0x4c31d450989a6))) (q (q (w 0x18760098a728c33 0xc0a0f6c01303d9 0x4c0f343038026 0xa0e14186f883cf) (w 0xe82311c4d31301 0x134c29243a189a6 0x189626989688a4b 0xd7600984d306b9)) (q (w 0x15b626980130ad9 0xdc216dc01305b5 0xfac37c43718026 0x189e00986b287d7) (w 0xc3a1e5c0130795 0x4c57a430f8026 0x89611286f88c57 0x28c21dcc0130771)))))))) (q (q (q (q (q (q (q (w 0x134c1cd46398026 0x177e00985de8737 0x80a186c0130619 0x4c17f42038026) (w 0x134c00982e885ff 0x96e269825a85d3 0x161a116c4d30459 0x4c18e45878026)) (q (w 0x18ee4e686f8863b 0x6da132c01304c9 0x4c01741b789a6 0xbe26984588027) (w 0x2ba22cc4d30989 0xe3437240af8e2e 0x1e6c1f48478898b 0x157a23cc27f0f2a))) (q (q (w 0x11242908343069e 0x1bcc2aa83690702 0xf2426688ef0996 0x27e402081f5094e) (w 0xd0e29a85330dea 0x1bd21a7c72309dd 0x1bdc2a9843711b6 0x148c1b882dd0c1a)) (q (w 0x73c47b87fb0dbe 0x297405586f3025a 0x19c42e3837904ba 0x6f43c4808100ae) (w 0x73e03d80750012 0x984086811101b9 0x1a4a1b8c10f11fa 0x37c0b98261098e)))) (q (q (q (w 0x35407488fd0f8a 0x43408781d50222 0x756002837103b6 0x1f140c480e7156d) (w 0x1bf2073c0050d7a 0x7c415286f70686 0x98433880dd02ce 0x9e456c812b01ce)) (q (w 0x1e240e7827f04fa 0x6f40ea806f0102 0x73e06f866081cf 0x444086810900e2) (w 0x2bec00f881e83ab 0x5ba1a1c07b000a 0xd0c004437193f2 0x131e07480ed0703))) (q (q (w 0x1baa269c5410de9 0x1bf43a486d506a6 0x9a40b3452189ba 0x43c02b85208c97) (w 0x89c2f385370a86 0x1b942aa84a88a43 0xe1437e878908e2 0x43c290845b08d6)) (q (w 0x112429b833d0a86 0x2a2c2bf851288d7 0x18bc06883d48a43 0x144c21f84ed07b2) (w 0x89c2f380cd0c8a 0x33432240d188e2 0x9ac06885210c5f 0x6f4224846b0df6))))) (q (q (q (q (w 0x43c03780570f5a 0x91c29b833d0a86 0x107c1c8446b898e 0xafc0f481f10556) (w 0xf4c1c2864f02ce 0x148427b83d90602 0x19b436d857f0c5e 0x1bc3d081110f5a)) (q (w 0x91c29b833d021e 0x1baa180c50d098e 0x12dc1ab84cf062e 0xf5446382d906d2) (w 0xe460ed810f00ae 0xe441ec88870df9 0x344113864f0bce 0x15c3d081110602))) (q (q (w 0x14dc19e8543021e 0x1b92068c46b098e 0x24343b084dd06a6 0x14c2180c2270bce) (w 0x1b521a9c3d3072a 0xc043b0866d03e2 0xd4c48680dd03b6 0x4443d680d10df6)) (q (w 0x43c03780570f42 0x131c29b833d0a86 0x1dbc34040d188d6 0x98413582690df6) (w 0x59a068c46b01a2 0x344269430184d6 0x5b414d40d18702 0x884490826103a2)))) (q (q (q (w 0x43c08886ab0fb6 0xd0c06880090f42 0x2672068c7ab098e 0x5b600180750326) (w 0x221a1c0e10f51 0x298a1a9c78b0f52 0xc0c35343818086 0x148c20f8a0c8723)) (q (w 0x11ae36886d3072b 0x20bc18189f708ed 0x12de0b9848b0a46 0x162415284d50a2d) (w 0x11dc20f871f0e0e 0x3342918651105e 0x122c25b85430a6a 0x120c235848302e6))) (q (q (w 0xf4a235c48b02e6 0x11ac37a43898712 0xa9428b446b8906 0x16b41d144b789da) (w 0x2ce05980fe898f 0x72e17181cb0805 0x110a1bbc3770885 0x3fa269c92f0986)) (q (w 0xc0c35d40b98172 0x98406e44d58d72 0xd4601f835089ef 0x240688af90b7d) (w 0x6641bb84c3104a 0x14dc255846b085a 0x6c424183510336 0x11ae26a86c086a3)))))) (q (q (q (q (q (w 0x10241fd83030d1d 0x1744455818087f7 0x28c1fd8a050cb2 0x8f4447823f0702) (w 0x65c02087471022 0x6c40cd8043007e 0x5cc2418351067a 0xc0c36d43fb8916)) (q (w 0x5cc24583fb0e1a 0xfee1a884830082 0x33432887e11409 0x1bc435d86910552) (w 0x8f411f838107f6 0x65c24587471022 0x6c4241819b111e 0xd4419e82fd0082))) (q (q (w 0x26cc10e8862847f 0x66c55885c71022 0x104255833d032e 0x2aba10ec1b10906) (w 0x1bc42ff82a983b6 0xf5436f43818d76 0x13fc1ed83d907f7 0x108c22488cb0c06)) (q (w 0xe04217837709a6 0x19144178477083a 0x1ba406685230b92 0x12ac0cb81730916) (w 0x120c0d884af065e 0x87419e82fd0082 0x1aba197c351047e 0xe7c27243778722)))) (q (q (q (w 0xf641bb824d040a 0x144c27f85b909d6 0x10ec00382fd0746 0x130c4ad812d1196) (w 0x65c0b9848b0892 0xb5419e819b0956 0x120c0d88041095e 0xcbc1a8823f043a)) (q (w 0x17fc36d423f8c8a 0xe062358a010606 0x172411f85a903b6 0xcf417e81730916) (w 0x6c424180410956 0x8fe066832f06a2 0xe8c2e882a90701 0x5cc245832f047e))) (q (q (w 0x6c424184ab032e 0xd4419e82fd0082 0x122c1358376847f 0x98410e848302e6) (w 0x1aa2154c351047e 0x98410e82a904d6 0x8761a882fd047e 0x1b6438583030ddd)) (q (w 0x120c0b9848b043a 0xe0210ec35105fa 0x285c0ed8261065a 0x178440884e30806) (w 0x8742578345032e 0xbf402081b10956 0x5cc2418351067a 0x24241c0423f8916))))) (q (q (q (q (w 0x24bc2e881db0986 0x122c11f81550746 0x138c0cd800302e6 0x65c2f0881107d6) (w 0x8742578345067a 0xbf40d880410956 0xb1a11fc48306a2 0xa940ed84c31212)) (q (w 0x10740e58155125e 0x148c2e8882f08ee 0x1ba437886bb0746 0x204427183eb047e) (w 0xc1a2821d0bc2 0x66c0cb84af0956 0xd4419e82fd0082 0x6c424181730916))) (q (q (w 0xd8c0408198843b 0x12bc1b9833f1282 0x20610e81b10906 0x1aac06b82a301b1) (w 0x36634986bd0f32 0x1aac2f88a1f0d79 0x285c1ec826112e6 0x2e437280d90076)) (q (w 0x21640a5861f0dbe 0x157429a80410696 0x10c00385570ab6 0xd9c16c860f0072) (w 0x256c0968485007e 0x66c10e89410bfa 0x6c40408537032e 0xf2c34940b98906)))) (q (q (q (w 0x154c34a40d98d7a 0x154c35f423f8d2e 0xec41e942a98d82 0x3fe07f83b70607) (w 0x36437485530eb5 0x2e42b983bf01fe 0x17f416c895b025a 0xfc4a083670c1e)) (q (w 0x121400180430072 0x15742ad819b032e 0x20429b80410a6a 0x8740d8848302e6) (w 0x12ac1a285b48073 0x6c410e8039095a 0x8d416d40398906 0xe8c2c2820b1492))) (q (q (w 0x20622586468087 0x12ea05cc2d907f5 0x1b9206cc4bd02c2 0x49c2b440ff8a6a) (w 0x58638c855e824f 0x1b0435f8a950d49 0x6c631e83a6832f 0x2a6a10ec2110c55)) (q (w 0xeec274423585a2 0xcbe02086b6865b 0x129c2688a790c71 0x1741b7434588ca) (w 0xd460ed81f50d3e 0xb1a1b3c37f1251 0x1a7c351826b088e 0x161414785b90ba2))))))) (q (q (q (q (q (q (w 0x84435e42c78422 0x3542b643778452 0x19842af80fb080e 0x23bc0fe81b3036a) (w 0x133207dc111094e 0x1cac330837d03fa 0x129c09484e905ae 0xe0610882da86ff)) (q (w 0x14e41bb86bd0782 0x1af21bbc6df0df6 0xa7450183a3058e 0xb1e253855f0e52) (w 0x2421c8c3fd0d79 0x2274501806b00de 0x101c1c8869f136e 0x19840fe82f7058e))) (q (q (w 0x14d425381250e56 0x2461bb84eb0222 0x1f0c03684290da1 0xdbc42286ff0dce) (w 0x3e408580570b5e 0x198434f855f080e 0x76c0fe81f50366 0xb4c47788ed01f6)) (q (w 0x4941bb84eb0122 0x14d412386df094e 0x1b2c2af406d8222 0x1cac15b83110616) (w 0x246094851d094e 0x10429b853300d9 0xf9c18180ce80db 0xdf438d88d90222)))) (q (q (q (w 0xadc2538661134e 0x91c0928129050a 0x104447683d4819f 0x157c196810081f3) (w 0x1984299809101f2 0x44409481fd036a 0x157a07cc4a70082 0x269207dc1290b62)) (q (w 0x23bc1bf80fb068e 0x33c253804101f2 0x6ea036c79700da 0x7f4031804b10ba) (w 0x106400c404b894e 0x10410885a30a66 0x1a7c1d185850d7a 0xa7429a86611406))) (q (q (w 0x6615a81ad056e 0x33e3d087570011 0x157a07cc40707f9 0x33c35e80f9010a) (w 0x44444e804b0d3e 0x7f429982f70e36 0x14d403680190cc2 0x11941b3404b894e)) (q (w 0x1a7a042c4a7013e 0x18ac004809f8b42 0x268407e80d501c2 0x13c00a8828819f) (w 0x140437a80cf036a 0x444253855f0a66 0x1d8c36f4015810a 0xf2429984d105d2))))) (q (q (q (q (w 0x13e27584650082 0x1bcc16d849508d1 0x149c275804f06a2 0x10441f684650076) (w 0x2b6410880150826 0x14dc33886e50d7a 0x64020804b010a 0x5629a806d094e)) (q (w 0x1af437a87450de5 0x1a7c22c83a30b5a 0x147c44c81db03ea 0x157c2808125048e) (w 0x6625380410a6e 0x1afa025c7630711 0x84436086bb03ce 0xd2c02586df05d2))) (q (q (w 0x7d44fa404b86d2 0x65a027c1250792 0x1b7c34f86e10192 0x1fac1c481f50892) (w 0x12c426684c90c92 0xd2c027804b07f2 0x140421680190076 0x14dc2af853309d6)) (q (w 0xadc2538041048e 0xd1420840198a6a 0x2e2025c019002a 0x1bd437982eb0c02) (w 0x14cc29187710dca 0x156445f406d8076 0x14d4025836900da 0x17ac017404b8032)))) (q (q (q (w 0x24341f686df07f2 0x64209804b07b2 0x24200cc5350082 0x23a2017c0190a66) (w 0x14cc216841111da 0xe0435e404b894e 0x157c2758537071a 0x1b9425382b70096)) (q (w 0xebc017894d0a6a 0x157c00c812909d2 0xbe25382b70096 0x1c12025c38d05b5) (w 0x193c036c6c70e8a 0xe8c2e885ad0772 0x1dfc24f869f03b6 0x91c29b8533005e))) (q (q (w 0x660208019002a 0x541d185d1017d 0x91c3cc85370032 0xbe0c58a0e802b) (w 0x1b0406b82a30b45 0x6429a86e90d2e 0x21629980410a6e 0x107c15189e10d21)) (q (w 0x16144178aa1051e 0x8441d1852309ce 0xec28f81608123 0xd2417781730122) (w 0x13c00c8535024a 0x14cc020842d002a 0x132c2668085048e 0x192454a4091894e)))))) (q (q (q (q (q (w 0x1a7c10e83f91542 0x14d426584490122 0x10b400a804f0032 0x91c25385330082) (w 0x4d427d4091810a 0x1a7c10e817d1542 0x14d404881db03ea 0x10b400a804f0032)) (q (w 0x91c25385330082 0xe5c1d34015810a 0x16442bd863d0c2e 0x1af200cc26304ce) (w 0x296a00ac537002a 0x76c1e4404f83c2 0x2463cc80be810b 0x1bba05cc6130dc9))) (q (q (w 0x932067c69b01ae 0x1f1206bc24f027a 0x42407186610eae 0xea415f40f98222) (w 0x36c27340fb870e 0x3f61d5839c81b7 0x1aac35e80c313e1 0x4960c8842c8203)) (q (w 0x68209ec2a11475 0x904095416180f6 0x7e40fa8a81117e 0x64613581808317) (w 0x22f425187ab0011 0x10b20d0c541085a 0x1ec0d086330a82 0xa6c10f8008835b)))) (q (q (q (w 0x74403a807b0f4e 0x3f405680088377 0x150c12187a70a56 0x2b611e82450472) (w 0x64207ec7e10ca5 0x1adc34e867b022a 0x1bec1d185d101fa 0xa741588543015a)) (q (w 0x50c0a5812b0376 0x1ec03a806f035a 0x16fc00440ad8a6e 0xb7c07c867c81fb) (w 0xb7a07cc2890bba 0x53407e414383b6 0x3e40ed81d70fa2 0x299418b86ee81f3))) (q (q (w 0xacc1dc864f02e2 0x35407880e30222 0x6ac2fa810f021a 0x150436f83a30ba2) (w 0x3e44af81d703b6 0x3e629b80ad0342 0x5cc08780f10ac1 0x10b40d081d905c6)) (q (w 0x203456386dc81fb 0x15044af80fc829b 0x3e6056853701f2 0x3e40a581250459) (w 0x2b634f81a1015a 0x168c285854d05b5 0x6aa07cc211071a 0xe5207ec84b0f26))))) (q (q (q (q (w 0x9fc3b74125891a 0x68616286c282e3 0xd920d6c3f303b1 0xea411941bb8232) (w 0xa4c07e816705be 0x9e4049825c81fb 0x243449b40938252 0x61448c41e78ef6)) (q (w 0x16720fcc2a50bee 0x46c50441fd8346 0x24c2f1812a8467 0x118c13e86228127) (w 0x8f6034810e8473 0x2182120c11b1489 0x8a2121c415075a 0x2072061c6810186))) (q (q (w 0x37c0038005081e 0x44e0898618848b 0xb2208bc1170b3d 0xb12127c0cd0b92) (w 0x17c2b842858f32 0xa1437b405f80c2 0x10cc17d850680c3 0x34434f4285889e)) (q (w 0x6040ae822a81a3 0x5762e885850596 0x8ae2a9824b079d 0x18ea125c4c70eb1) (w 0x9a408b42938296 0xace08887f2822f 0x72215ac7410b05 0x59c2d6829d15e6)))) (q (q (q (w 0x18d434f42b78746 0x24dc312889a858f 0xb4e10a862a8593 0x2372174c14f0a95) (w 0x18fc38542eb83c6 0xbbe38686af0d82 0x1bf434985d50d79 0x55c1ae42f79246)) (q (w 0x126c3f387cc85f7 0x78c02e81c48607 0x95e0a582568617 0x59a188c5b30c8d) (w 0x76c0e3432d84c2 0x9740b5812a868b 0xc644b0434783ae 0xa3c01882908633))) (q (q (w 0x18343f5801886a3 0xfe406e841f0542 0x193c46e82df0a46 0xaf4147435d8e12) (w 0xe8c3b9858513e2 0xe521b3c21107f2 0x243445f40138026 0x15ac10d43778e06)) (q (w 0x8dc2e3421b88b6 0x7fe0ff8306846f 0x1f14183c87f0011 0xa2644482890f42) (w 0xf140ba817b10f9 0xa461d185850522 0x1af21bec5df0de9 0x233a125c6f50496))))))))) (q (q (q (q (q (q (q (q (w 0x19c415281e3105a 0x15c2eb86fd0d7a 0x168434f810901aa 0x19845708a410222) (w 0x14cc125437f80d2 0x1a7c33881e300ae 0x16843308ae106fe 0xf5a1bfc11100d2)) (q (w 0x4321c0c3d50c4a 0x2b621bfc11106fe 0x1a61bf894700d2 0x2a4a1bfc80f0d3d) (w 0x5ae0eb81d902d6 0x4443d980690011 0x4444e18ad883af 0x19820ebc1d71482))) (q (q (w 0x1ecc03481d7060e 0x75e03487390222 0xdf20ecc0a30b45 0x1bd2183c0d5041a) (w 0x16f42ef83878a66 0xa8c1e983e9060e 0x35407980a90d26 0x227434f86bd03ae)) (q (w 0x444084871b0cc2 0x75e031810c81e7 0x3ce088866101e6 0x2b5403482b30011) (w 0x1a7a034c0f30222 0x7942c340f39406 0x168c15e82808567 0xc1e0fd869e8503)))) (q (q (q (w 0x1a408882890cc1 0x2b845228ad88513 0x1a608880690512 0xa2613089a90a5d) (w 0xe261ea83d107ad 0x99613287b707f1 0x1b8c0ba8249051d 0xaf430a805f0aea)) (q (w 0x16b4161826704c6 0x3400785528723 0xc401983fe801f 0xce0fa869e8063) (w 0x192a0c4c1890d3d 0x151437941f5854a 0x56e150815a872f 0x1a7a1cec99b0d3d))) (q (q (w 0xaec0c2439f8bc2 0xea645b846e830b 0x1b921c5c45b0715 0xe342544397872e) (w 0x3342e481f8875b 0xfd20fcc1ab0eea 0x1f8417b43af871a 0x5ae0b585c685ef)) (q (w 0x1bd407ec2a501f9 0xbfa1d8c6f70dfa 0x28b406b42ff863a 0x5760ee815c81af) (w 0x71a18ec2050499 0x177a0e4c1c90bd2 0x8dc0b543b7854a 0x9d4089416b8296))))) (q (q (q (q (w 0x1c5415288348227 0x15c2c543bb8d6a 0x5ae0b5869e877f 0x35a1d4c3a90d3d) (w 0x644150829f03de 0xf3e0bc828e8783 0x71a1e8c4250d3d 0xa940ae43d783ca)) (q (w 0x1c4c54c815d91ba 0x1b921edc3a30d86 0x27e457e430d861a 0x98418143f38dca) (w 0x17bc2ed80ab025a 0x2202181c25b10aa 0x6b434f4215842a 0x9ac54383c0835b))) (q (q (w 0x1c0435682110c9e 0xfe43b980cd0b92 0x5e424984768783 0x11dc52b83fe87eb) (w 0x18a432083a70516 0x1fac14f82a10af6 0x69c23b43a787f2 0x564188417982f2)) (q (w 0x59c06e83a702be 0x441e6415f883e 0x154c219813b0a2a 0xcea008c41f05ba) (w 0xaec43484bf0352 0x4ee225827104e6 0x1a7a0d3c98b058a 0xf741b6407f80fe)))) (q (q (q (w 0x1c920d4c0690dbe 0x2b1c1848a810316 0x62e22d80a507c6 0x4ac0fd891b13e9) (w 0x116c574830903fe 0x2941f08ae683ff 0x29622d81ff11b2 0xb320ffc50105ad)) (q (w 0x22120f7c26703de 0x7dc09542cd84f2 0xe4266418d831a 0x243428483d283ef) (w 0x62a188c70306ee 0x101c202433b814a 0x14cc216833a86db 0x76c130821a8677))) (q (q (w 0x1b7210dc9190bee 0x9f452e437787ca 0x14cc21680a487bb 0x57c0bc8018814b) (w 0x7e43864179883e 0xf962c4870687c7 0xd721fdc4eb0f29 0x109c141417982f2)) (q (w 0x7ee22d81fb08ba 0x1ada141c4fd0bb1 0x1abc358819d1432 0xe141b6435d8e6a) (w 0x82c153841886db 0x4e0928012854f 0x82400982e10ffd 0x94c154844d0426)))))) (q (q (q (q (q (w 0x1a9435f8135032e 0xfe432487730d82 0x31c2c68a8e8027 0x8260bd84e6824b) (w 0xaa65478a9111e1 0x82c02183f70529 0xb4a021c3a30b0a 0x10c09188811522)) (q (w 0xe5423d848f0636 0x4c40d5861b0e6a 0x1bca021c6ad026e 0x137a098c3d9126e) (w 0x4c44a841378842 0x5060a0869e8263 0x1a7a0a8c1bd02a1 0x52434f41938326))) (q (q (w 0x1ee03d869e8293 0x1a7a041c1bd0105 0x6f40cc41d383a6 0x8060de82008333) (w 0x1a7a0a5c14b0d3d 0x1bc34f407580ea 0x7460e8869e80df 0x1a7a0f9c1f30d3d)) (q (w 0x16ec34f420b90f2 0xb4e3df869e852b 0x1cfa170c1bd1575 0x1fb434f431b837a) (w 0xfde0de87b4872b 0x27121fec1bd0aa1 0x1dfc34f43ff837a 0xa6614c869e8807)))) (q (q (q (w 0x1a7a203c76b0d3d 0x1eb434f44098b82 0x104e47a869e8823 0x1a7a20ac9dd0d3d) (w 0x27a434f44259396 0x10a62e1869e884f 0x1a7a039c0730d3d 0x182c34f443b8f82)) (q (w 0xcae195869e889f 0x27d222cc76d0d3d 0x299c34f445d837a 0x54e0de815288cb) (w 0x17b20e6c1cd0d3d 0x6f42b24469837a 0x11be55e869e88d7 0x252193c3270d3d))) (q (q (w 0x1ea434f4095837a 0x120e558869e88ef 0x1a7a032c0650d3d 0x6f456544858f56) (w 0x124e55b869e891f 0x1a7a24ac59b0d3d 0x6f4493406b80d6 0x127e4cc869e8937)) (q (w 0x2baa251ca090d3d 0x181c34f44a7837a 0xd261a4869e8953 0x2382255c89d0d3d) (w 0x23c34f44ad837a 0x12be507869e811f 0xd52258c5a50d3d 0x1e2c34f4355837a))))) (q (q (q (q (w 0x130e0de8626897f 0x1a7a215c42b0d3d 0x6f40b144c7943a 0x80e0de820282c7) (w 0x1a7a264c7430d3d 0x8b434f42e785ce 0x96e12d869e845b 0x1a7a265ca830d3d)) (q (w 0xd9434f407980f2 0x12760de849c86cb 0x1a7a0dbc1b70d3d 0x6f405744c18982) (w 0x63e0c7869e815f 0x1a7a0ddc1bb0d3d 0xbc34f435386a6 0x72e0e5869e805f))) (q (q (w 0x1a7a0b6c16d0d3d 0x39c34f416182c2 0xd0e1a1869e81cf 0x1a7a1acc3590d3d) (w 0x6f412244d3949a 0x916149869e837b 0x1a7a119c2330d3d 0xe2c34f425784ae)) (q (w 0xd1e1a3869e8527 0x1a7a11bc2370d3d 0x63434f438b8afa 0xf761ee869e831b) (w 0x1a7a181c3030d3d 0x1a436f41fb83f6 0x139603b89da89ab 0x7fe23081ff0a55)))) (q (q (q (w 0x4242bb80d50411 0x4b41634209818a 0xe8c2dc849101ba 0x118608c838a858f) (w 0x70a274c0d50821 0x9942d6817503be 0x70e09a844b0746 0x1bf20efc1730b4d)) (q (w 0x9ac35e82659452 0xa9437e45018a66 0x1426088838a8a0f 0x1bdc0ab84910385) (w 0xe8c2dc85090de6 0x9ac26a8471048e 0x9b20e1c5010d7a 0xdac15284f309ea))) (q (q (w 0x1c8c37e86370352 0x191432886f70d9e 0x1af406685c90c5a 0x70c2998501048e) (w 0x70e37683908353 0x13c20d4c1a90df5 0x354146810700ae 0x94406381078522)) (q (w 0xe8c2dc81350eba 0x9b613585dd03c2 0x24146c7f30cc1 0xa46088809f0956) (w 0x26241bd801f12cd 0x1bc25186cf14c2 0x1c6c1ef83cd060e 0x5b4148845315b2))))))) (q (q (q (q (q (q (w 0x13540348111048e 0x1bf4152826d0de6 0x44426a86bd0de6 0x6a60d485330a02) (w 0x93406381e1020d 0xe8c2dc82510bba 0x6a60d486fa820f 0x9b6295890107a5)) (q (w 0x94c37680c70681 0xdae1458341826a 0x24fc486858105ad 0x1d4401681fc8723) (w 0x28ea0fec6bf06de 0x7f410882a10682 0x262c0f782c50462 0x16b406685c903ca))) (q (q (w 0xfe43f583a30b72 0x9b61f4826c83fb 0x68c0c3809b0b29 0x934128802d0016) (w 0x4d41b787510922 0xa7c0978a3a805b 0x1afc10882a10922 0x26e0f28497005a)) (q (w 0xb60f2802d092d 0x15c20c3c1c30921 0xdbc37682530016 0x5d451d8575026a) (w 0x99c1318351051e 0x13540f2809b057a 0x1124296400b8422 0xb641c2843705b6)))) (q (q (q (w 0xfe432483d507a6 0xb7c23080a28387 0x7e40c282690d12 0x1bf20c2c787058e) (w 0x1af4299847103f2 0x9361f481c283f3 0x1a2409a828f8dbe 0x153c130870703fa)) (q (w 0x172428682c5146a 0x7e2163c211019a 0x168a16dc533035e 0x1af437e82a511ce) (w 0xb6e16d81110a66 0x15c4302838f026d 0x168a09bc57b0aea 0x15c21a0c2a512ae))) (q (q (w 0x94c37680c706a2 0x16140c2436f8dc6 0x5ec06d41858746 0x1b7c37680c70ae2) (w 0x9841348689049a 0x4d424882530dc6 0x16e42d687070de2 0x70a06dc2110746)) (q (w 0x31c36f86f31352 0x15d412980990ae2 0x98c2d18351037e 0x16240ee81e104c2) (w 0x36c46e85f7054a 0x1af410881850a7e 0x172423882470a66 0xe8c2c285b9019a))))) (q (q (q (q (w 0xdaa04cc20d0352 0x3743a8823104ce 0xe8c2dc85ad05be 0xc7c0e684cc82f7) (w 0x14ba0c2c4a106e6 0x70e1f682831216 0x14fc35e834101b5 0x6a404c85090a66)) (q (w 0x27c56b4099841a 0x1a04134810081b7 0x91c1d185b90522 0x91c0b681f909aa) (w 0x31c36f4101841a 0x168c4cb826d1522 0x94c340826104c6 0x7d42fb82a511ba))) (q (q (w 0x1bf437281570422 0x1724123853f0d7a 0x1fac1d185b9019a 0x40429981a907f2) (w 0x1b3c0ab818682db 0x91c0b684d50d7a 0x4041d185850b72 0x37204cc20d0132)) (q (w 0x1bdc080c67103e2 0x91c120816d8f32 0x91c06685c90122 0x5b6123816c830f) (w 0x91c06685c90121 0x5b4037835e8123 0x56406b40918122 0x37424882a1053e)))) (q (q (q (w 0x8441d185b902ce 0x12ac0e7800881af 0x4b4452809f052a 0x444137875d0d02) (w 0x8441d185b909aa 0x6dc25741598df6 0x1160228193052a 0x24604881590d79)) (q (w 0x36e08c81bb01b5 0xc1c251806b1311 0x4441b2829115b2 0x1984255871a80d7) (w 0x24404c81f900d6 0x24656d869080d7 0x139c16081c10c29 0x124445280d50b06))) (q (q (w 0xe8c11485b9018a 0x17fa0acc21109aa 0x17442dc8585088e 0x14fc067416d854a) (w 0xeec20686790482 0x161428085330e2a 0x1af406683a30b92 0x94a067c06b048e)) (q (w 0x5620d4c0c70266 0x5d409b41b784d6 0x1624133826306a2 0x6dc38a8159054a) (w 0x16e42c287eb0352 0x135423883a307f2 0x10bc35e85330422 0x1ae067806b0132)))))) (q (q (q (q (q (w 0x33e13582c50ded 0x14ba035c06b0419 0x22d209bc3ed03fe 0x12ea0bac4631222) (w 0x3ac20841b783ca 0x70606a858281d7 0x1b9437e895701f1 0x7bc131813c81f3)) (q (w 0x86a09ec2c51316 0x1af40e6c0cd0b92 0x14cc035809901ee 0x3e435e406b85b6) (w 0x14fc03584d50a66 0x13a4273406b841a 0x14d404cc4c902e6 0x1c1207cc06b048e))) (q (q (w 0xa7c3fe41cf8782 0x59c09c809d03d6 0x16e424889f101ba 0x3342e481ef0746) (w 0x1bdc3678319013b 0x73c20f84df0f32 0xfe43f582470dea 0x4e610881ab0c36)) (q (w 0x186c32481790e01 0x5e61fc87eb0356 0x2740e7c9a907a5 0x137c18c86df070a) (w 0x1b3c37285551496 0x143437a81790de6 0x151c07c85350272 0x186c1fc87eb048e)))) (q (q (q (w 0x1af4108806b0356 0x35407281d8813b 0x137c189836c81cb 0x1bf42aa816f077a) (w 0xfe43f580e51246 0x84403581ab0c36 0x26207cc09d0d7a 0x3e435e806b048e)) (q (w 0x2641b883e28133 0x186c35e809d01f2 0x28204cc06b0356 0x251c02b806f09ba) (w 0x1fac11385e70a4a 0x276108806907f2 0x27429a80e50211 0x26408886bd0716))) (q (q (w 0x64437d409980d6 0x6c204ec0cd0b92 0x3c3ff85910426 0x98c0e485cd0346) (w 0x4d4225844d0bf2 0x65c36086c30342 0x172412386bf0e3e 0x19241d185ad019a)) (q (w 0x26403583f90fd6 0x4d4130828e801f 0x1bfc04d868503fa 0x16e406685c90e12) (w 0x26400787eb0422 0x1ac1d185ad07f2 0x2a1c2a7870b0a1a 0x26406685c90e12))))) (q (q (q (q (w 0xaec248409b80d6 0x84420c81350e8a 0x3e654880fe81cb 0x7bc2e681230266) (w 0xa8407287010273 0x5f410e8419053e 0x172400782110136 0xe8c2dc85ad019a)) (q (w 0xafa007c5470132 0xf1c3ff84df045e 0x113406380c50b9a 0x1b0c00981351042) (w 0x1afc38f81970d82 0x19241d185ad048e 0x26403583f90fd6 0x2c135802c8027))) (q (q (w 0x3342e487090dfe 0xe8c2c285b90b5a 0x26403583f90fd6 0x3c26a80130a8e) (w 0xb64ab821c8017 0x3c26a80130016 0xd8435c400b8132 0xc4c1a6836900ae)) (q (w 0x224c2b381c905b2 0x1b0c36481351042 0x18b435f871f0d82 0x19241d185ad019a) (w 0x1ac0d5861b07f2 0xbba007c00b0132 0x17241238709058e 0x2c04c806b019a)))) (q (q (q (w 0x3941f24013801e 0x135204dc21102fa 0x5b4152813506de 0x26c38686ff0026) (w 0x264005800f0422 0xe8c2d685b90b0a 0x36c34d400b80d6 0x9ac04e86870546)) (q (w 0x24da007c42f01ae 0x11cc37a40139352 0x104406a84e715fa 0x91c00986df151e) (w 0xfe43f582270bf6 0x19c2009c42f01ae 0x13bc34080998956 0x33431686cf02df))) (q (q (w 0x1bdc22480d704d2 0x10bc06b82470512 0x5bc37b41798026 0x13ac29484490d9e) (w 0x4c0bc86df0192 0x1fac066862d01fe 0x9a4130806b07f2 0x1af4007842f01ae)) (q (w 0xa3421440138016 0x242064c06f0222 0x492048c11115ae 0x2bf401a80c508e6) (w 0x89c2fd84e70502 0xfe43f584d5151e 0x14d40488957006b 0x251c03d807500de)))))))) (q (q (q (q (q (q (q (w 0x4c005842f0d7a 0x25fc03786708027 0x16240ed81f102e6 0x1bdc10886fd11ba) (w 0x251a009c6bd0026 0x4e00980918192 0x36624682ad01b1 0x3fe38481e50771)) (q (w 0x1a2c02b81190215 0x7943a987590766 0xe8c2d680cd0b92 0x496123824f0546) (w 0x35409280cf0e21 0x172412380ff043a 0x4f438440cf819a 0x1fac10880cd0b92))) (q (q (w 0x172409c40ff87f2 0x5f41d185ad019a 0x1064150829f043a 0x143407f86f70422) (w 0x2c2a3842f019e 0x6bc35e806b0026 0x4bc3fe40cf8026 0x173414f82a1018a)) (q (w 0x1064015c02b06ce 0x1bd4125817d043a 0x16e410881a90b5a 0x79426a806b0746) (w 0x1ba41548034818b 0xd626a83f90fd6 0x87420c802b0eb1 0x79429a803502fa)))) (q (q (q (w 0x16e410881a90b5a 0xae26a806b0746 0x1af4015802d0e11 0x1ac009800b085e) (w 0x5f4111400b819e 0x2c06786f5018a 0x1af4108801300d6 0x61a009c0410017)) (q (w 0xacc37e402b8122 0x1bd401580358dee 0xae03580130d7a 0x4c35e800b0761) (w 0x316015850d00d6 0x17fc06181f10131 0x1bf417f8263040e 0x3342e486f71246))) (q (q (w 0x94204cc4d50dea 0xd404c40c38266 0xac28680c50dea 0x1af4005806b0026) (w 0x1c2451a870c8017 0xae06380c28027 0xd63c383590821 0x26609681db09a5)) (q (w 0x30e035875d0c9e 0x1c1420f801902bd 0x27415080c30e16 0x16e400a85470966) (w 0x6ac30d86490746 0x1af410883f90fd6 0x244007800b00d6 0x139a007c0410d7a))))) (q (q (q (q (w 0x4cc0df812301f2 0x16e435e829f0922 0x193c0f081dd0746 0x30e1358167001e) (w 0x10202fc05f1009 0x90433c40c38186 0xbf437740c583c6 0x394062869b0796)) (q (w 0x1c2c363806d0e0a 0x16e42d6800f152e 0x1b603580c30746 0xc2c3ac83bf1515) (w 0x90433c81e3066a 0x265a062c3a30b5a 0x3744f886d70412 0x16e436f81a9066a))) (q (q (w 0x1bba067c2110746 0x99c29a81231522 0x31436f81a9019e 0x84410e82a1053e) (w 0x1c2c3638247013a 0xe8c2dc800f152e 0x3d4036806b0186 0x83c124805e80db)) (q (w 0x16b416f84191326 0x10202fc2630746 0xa8c04e406d80da 0x30c363806d0d36) (w 0x30e0ac86bc80db 0x9ac35e81590081 0x102062c00f00da 0x1bd406286c7005a)))) (q (q (q (w 0x3e007806b00da 0x1b60bb81dd0ea1 0x59409b890d0af1 0x117424e84a50092) (w 0x12622d844302c6 0x37200cc3cf0031 0x5403584910132 0x26600583a30b72)) (q (w 0x62062c06b0de9 0xe8c2c2841f074e 0x8440d5861b0c92 0x6613383f90fd6) (w 0x1f2441a85351541 0x12cc00c868301b6 0xe8c2c2850d0a8e 0x264134800b001e))) (q (q (w 0x26602086bd018a 0x140c2488261142d 0x1254221812b025a 0x10422d8015085a) (w 0xe8c2dc806b0132 0x56007800b0d7a 0x26654885350dcd 0xa7c0df899709ce)) (q (w 0x59c06e81350266 0x541d185b90922 0xaec1a840c58d7a 0x31c376817b0ae2) (w 0x1a14371824d0dbe 0x16b409a80e504a6 0x8441d185850b72 0x262063c26904c2)))))) (q (q (q (q (q (w 0x48c3ac84fb001a 0x18ac20c82a10576 0x99c06386ff02fa 0x1ac10880c504c6) (w 0x3c35e83a30b5a 0x122006c041002a 0x91c00a800d14a2 0x36007800b00d6)) (q (w 0x3e00680c30121 0x3c15e84190121 0x1ac37a86bd0422 0x272006c041001a) (w 0x3e00686bd0a0e 0xd2200ac0190e0d 0x16240ed8173132a 0x35a00ac01511ba))) (q (q (w 0x3342e485f702be 0xf8c00a81ab0c36 0x12cc12386bd0422 0x1434035800d0016) (w 0xaac0274015801e 0x3342e4818101ba 0x296a00cc3f90c92 0x1b400c826304ce)) (q (w 0x1c7c35f86c9026a 0x16b400584b30d82 0x341fc86490746 0x31c0b6401980d6) (w 0x6404d870d0dfe 0x16e4007850d002a 0x1ac00683a30b5a 0x16e435e809b0122)))) (q (q (q (w 0x1bd400683a30b5a 0xcc521401580d6 0xe7c0fb83488033 0x145c1fd88ae809f) (w 0xdcc266848b067e 0xbf2036c1c305a2 0x3437e4099802a 0x27631f86fa8137)) (q (w 0x15c25a80a10d9d 0x5542698a610812 0x89c2f3806d097e 0x17dc130865105fa) (w 0x13c1b480cd0b92 0x5cc1e280d5002a 0x2c00789950692 0x3412388dd03b6))) (q (q (w 0x1af404d82a500d6 0x1af404d81f50d02 0x19ec1af80a2809f 0x13c4464819100ae) (w 0xbbc0be87070e2a 0x1ac00680cd0b92 0x27402786bd048e 0x27635e80cd0b92)) (q (w 0x1bc41e582410d39 0x1d140f1867b0132 0x16b43868a9d0e0e 0x1af4035800d0746) (w 0x1b43404099809e 0x76c0fa8651054a 0x17242fb826111ba 0x17c367406d819a))))) (q (q (q (q (w 0xa942fb806d0dea 0x54005809d0132 0x1af403580cd0b92 0x13e0488015809e) (w 0x13540888135020d 0xa942c382c30de6 0x1bd435e804f0136 0x3a00ac01500d6)) (q (w 0xac244404f8122 0x1814015c4230062 0x7740f085df0af6 0x1bf42c382a50182) (w 0x9ac35e817d02b2 0x16142dc8015085e 0x13c26a800d0746 0xc6007806b0dea))) (q (q (w 0x7842ef85930055 0xb44c982c303ba 0x2a5c2c382a50182 0x1bd401886c70e2a) (w 0x16142dc8015085e 0x1354035800d0746 0x7ea007c04f001e 0x73437e402b8526)) (q (w 0x54005800d0d7a 0x992016c091001e 0x1c0a018c6bd001a 0x13f427182d7098e) (w 0x9845408a170972 0x3c006806b0062 0xc601680150016 0x2b6433081bb0521)))) (q (q (q (w 0xb401880690056 0x2c00a800d048e 0x161c37e402b801e 0x85c24583c903b6) (w 0x1bd40d5861b0d7a 0x91c015848f083a 0x54035800d0016 0x36355800b801e)) (q (w 0x1da420380d3068d 0x46c06f80090292 0x3e2088787021a 0x3c00ac0a30b79) (w 0x14cc29f8327001a 0x82c19281ac8057 0x10cc09682d906fe 0x155437a87230102))) (q (q (w 0x1e1c37b86f30df6 0xae01583f90c92 0x5243b482e708c9 0x3a016c003000a) (w 0xac106400f8686 0x10417e82f68063 0x340668651001e 0x32015c02b0062)) (q (w 0xac018c78702d6 0x9e40c6811e8057 0x3c193841504fe 0x1e1c0068533021a) (w 0x224457e404f8056 0xfe43f582270bf6 0x17e1c681ab0c36 0x7cc1ba804d00e5))))))) (q (q (q (q (w 0x3c16a8027023e 0xe4423c893f021a 0x1e1c093812b0042 0x16ac208402787ba) (w 0x8429a8027089e 0xb7c0ef83c4804f 0x43c00780d50146 0x3ac004400f8f0e)) (q (w 0x3c35e404d888a 0x34015804f004e 0x9e01784b0801f 0x2984549827911bd) (w 0x340a583dd0876 0x244015800f0f0e 0xae4e787ee801f 0xddc486850505ad))) (q (q (w 0x24343ea82d6805f 0xed416b404f86ee 0xcac4c285290a5e 0xbc2b984870902) (w 0x14cc010849f04f2 0x246c095402f830a 0xac023839d0656 0x3c29a807f0ae6)) (q (w 0xc841668008808f 0xdcc00c83630256 0x3c023805107c2 0xf9c05b401980fe) (w 0x23c0708025023e 0xb5c3c3810d021e 0x37c213811e804b 0x1054004819b04ee)))) (q (q (w 0xd40a0812b004a 0x3c0878721021a 0x9603f804d0f0e 0x1554372805f0de9) (w 0x1b7c2b983130d7a 0x1d7c012403580fe 0x100c3c380350e42 0x14cc03f804d001e)) (w 0x25801a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544997684231667760),(5,1523767),(6,1523894),(7,131955288391726),(8,3992233582707386744269500476126972255016435752),(9,76171182126777609472040992),(10,9298276025716452851827),(11,109962371203209),(12,344407132292011895795904891756106816274478),(16,136903090692231),(17,963884132261617799),(18,76473708711627581469646894),(19,579418507159736078832201981998),(20,777497074875149279111913291823),(21,579425459663930110096941596806),(22,113811735502894),(23,41377110011421325933236034034989948974),(24,127007486066734),(25,132503030833198),(28,1941675),(29,1139547611097399374),(32,2072690),(33,2609500278247919831964112394942857018977108007),(34,8670902044987835179054),(36,76473745654668521614262319),(37,522480784801194034),(38,120410415874094),(39,76171514199756066750881907),(45,13892796561),(48,1117024661197414432),(50,1058442679187234862),(51,1085496716705276043),(52,1761313),(55,9731956782),(57,62871780364720491245666350),(58,9597706286),(60,8486434621845811585070),(61,9597673518),(63,8634008573885799260206),(65,7600707155339020124207),(66,1121528814205984817),(67,62129386946608),(70,64683139704580399163506713),(71,7637677211277644095534),(72,376865),(73,1121499123834781831),(74,8523364123944426717231),(79,10738524206),(81,138550948626493),(82,76473745654668520271782003),(85,116010826260627),(86,8523359635189950996526),(87,11142482000992471924750),(88,747788327911460538984306098190),(89,66497856869814173953056908),(90,66498779238543056822231180),(92,119857236893723),(93,4462655056206179551408873255616652),(94,616564870211051010642616639692),(95,1441254145809383456),(100,9596944417),(102,413),(104,14429937710),(108,61147023404446352143336129904047980592),(109,10537345070),(110,3758489632),(115,136901479784494),(121,132502560841774),(123,1925244),(125,517967839459205205),(126,37783359595007339110293536),(128,79172420960288),(129,968376736571383963),(130,130872972202249354069016623),(137,1441218405171699737),(139,1441182120482643985),(144,2312459644814519774913872125100079),(147,9335174029561080242357),(152,1117006517242740825),(157,911161350079068966706804662329),(159,6125540256393235927987932551790632),(161,11878760480),(165,127005875298350),(166,623997044324473768516387455091),(168,819747502366441519),(169,569508639911113083534466506799),(171,126456051392551),(173,50180425797706665224329715836525076522),(174,1072093857159125666098112184352),(175,60150082125198666234387639801284591648),(176,127005002620974),(179,4026990624),(180,7505115550092362133623752429551632),(181,127005875093550),(184,1121523864993980569),(186,9187519004480456212649),(193,127008023109777),(196,102815948431406),(197,75264524642109967228846224),(199,842267148361449518),(201,129204093018158),(202,132505044328583),(204,1053936882281431087),(206,8633913996085943459883),(210,7383589410300383433029353218596896),(211,911161350079068966706804547616),(215,1135039059975331872),(219,1657386792527921199),(220,1121528813870096557),(222,113260234956847),(224,85216178167858),(228,91282754872004453815599118),(229,623997044324487282064853655598),(231,118211594338361),(232,94019452526638),(233,96768433111086),(234,13892739105),(235,10738606219),(243,1121528813870309583),(246,14316114619603850887185),(256,797231703320035375),(257,1080943079164600352),(262,1925234),(266,2332732137901609417499431710023690),(268,13892821131),(274,8634044614227690414194),(275,428),(277,6936868843000473018281953585455155),(278,69823804974949733793423406),(281,86321998733358),(282,136354006147224),(283,127005875413038),(284,76171514154702476680700019),(286,10335953031),(287,70730646652354481600380956),(288,1286289),(289,1135028616763728076),(290,1040432129102463022),(293,1053944570607689742),(299,9187564043223428407342),(301,837770145065492526),(322,113652235457531251960594505),(331,14430101639),(332,842264400186425390),(339,4612203991212367454255),(344,103916399558813),(346,824191721117523994),(347,463043377573554475933295181838),(348,76171514199764861837590708),(351,63779392733266),(354,62126165450784),(356,8523377664983972331635),(357,175925887369248),(358,136901480063123),(359,222656742391880),(361,1085494517078237230),(367,4026925088),(368,69520097640875602649964591),(369,1121528813870399654),(372,8523233532199616700531),(373,562982392168710161),(376,79168595681312),(381,8634112154473641869359),(382,1794162),(384,66524480462880),(385,3992146486540372919012540509454868265164398638),(386,1117010919316668568),(387,132503030603822),(388,1121528813870252208),(390,1053962173397303322),(391,299615645461887276137289482254),(392,623997044324473762466791555187),(397,1035928531555631151),(398,1396214294534086694),(401,1035948325248549011),(404,113263389532298),(406,12415631392),(407,100063880560694),(408,1630361895557636173),(409,4612231017210392829981),(410,30789479956497),(412,33853944816850376856010792),(413,76473745654668520809152627),(414,1532018),(417,10537230382),(418,1360184397399375886),(423,13577920657409239015441),(425,10335961134),(426,11142482000994619482150),(427,1504245711217672206),(430,5111761502069724716865965984759855),(444,101167351881842),(446,1053875302113337370),(448,981902929555505267),(449,11806479223651947511833),(451,2072682),(452,118211393142926),(453,13892845614),(457,139100435464246),(458,8634058125027579084846),(459,8486484121852985401423),(461,76171514199764863985188979),(462,1085462629361762350),(464,9187460449436949430387),(465,432),(468,9150666051479267631150),(470,37783175096033157212463183),(471,37783396492986990186684445),(475,563008781253206042),(481,136901479940249),(485,50031738830877),(488,74962293209700666021363758),(491,1360149213027287054),(493,5111761502068101079089819372871712),(494,136901479964718),(501,136901480063090),(505,104580127104886313314869274),(506,13356005718149585920045),(507,8523413684433464639535),(508,420),(510,69520097640875603253944367),(511,69823804979453883109654575),(512,986406527102468231),(518,11806479189566281744401),(519,10537296017),(520,13892796462),(521,828762946549137454),(522,932346290217500718),(523,34760565381070958293868591),(525,409871001766641678),(530,74962293209700666021568558),(532,9799065646),(533,13651613032273513431086),(534,15705333875),(536,1058472919313989746),(538,75264524642109966758838415),(541,1040432130646196270),(543,66527433523256),(544,91282754466637057448337422),(552,36573880323514957748928556),(554,10470006845),(555,15975704552955713945614),(556,1044962122311065646),(564,1035930730914537519),(565,1035928530347778095),(566,936862531476611143),(567,1085468126920122414),(571,10335903790),(572,1121514517198987417),(577,1085468126852767790),(578,12550496302),(583,623997044324487282064853745711),(585,85772242976814),(588,33853944816841031007174696),(589,797231153564221487),(593,87971266175022),(595,8486470661088258187311),(596,132502762119214),(597,10268844078),(598,1053939631060500527),(600,70729023460508926341382190),(603,14020088512500852424763),(606,1657386792527724592),(607,10335871022),(608,1085496714423746606),(609,1080943079433035808),(610,119854485659731),(611,132503232192558),(613,1085458779393343534),(618,704545),(619,940939013525403965817992208413),(622,131955220938833),(624,1360112928539418638),(626,1058472370632253579),(635,12415533088),(636,139101912785034),(637,26391433527334),(638,136905641074802),(639,1693419987324829752),(645,517964540790104090),(651,1711436585663037500),(652,1711436585662906428),(653,1135035763589070963),(657,424),(658,7505070978810781986970028349177906),(664,9298280537014675341427),(669,1040433780785995891),(670,1135044009322422387),(674,4243215057748501389391),(676,2213825487468602064910),(677,837770147146121331),(681,517972787932479526),(682,128658296430691),(689,9039742366815723044979),(695,11806956639300933353504),(701,224853617901608),(706,3547451),(711,517972787932512298),(715,100617461899378),(716,3186983),(725,1035945575932190859),(726,3547439),(731,1085495067438088337),(732,3547447),(734,9298276025714439249980),(735,12550561934),(738,14020088512500852293692),(742,1360149213027319846),(743,828762947488817266),(744,3547457),(745,114363102478471),(749,950361788238839923),(754,981902930159394931),(755,3514703),(757,3449175),(759,69521278376644494291419251),(761,3383643),(763,1441220604195176480),(764,1441214007192444960),(765,3514715),(772,1121528813870080169),(774,3481959),(776,968389381021966478),(780,1441184320109936669),(782,96723215973965194959642656),(784,9664077871),(785,9298280537012527595635),(789,481917599077490714),(792,1085494518957400233),(793,8523413693231168536710),(801,1121528812863414441),(804,3449191),(806,10537279623),(809,563016481593065532),(814,10537353369),(816,10470162465),(825,8486322008206566809616),(826,1040432681274572938),(830,136351656902713),(831,9187564045424129581225),(848,131951059410991),(866,100616455323795),(878,9298280541962477576307),(897,1121528813870227632),(909,10470228001),(913,136354877808745),(923,3383611),(924,14698111110),(933,1135033560404377661),(939,10268844167),(940,11142315338119512449038),(942,1396182408629731366),(943,76473708761179823164465352),(958,3481903),(960,80273946493006),(961,8634058125577939419334),(963,13892706350),(969,3416445),(972,16644489273),(973,136901480038553),(974,113810192179339),(976,12550668435),(978,120411020517523),(979,12550627462),(985,14698152083),(997,1135035759427665981),(1003,118211795427475),(1005,102816686727315),(1007,3481969),(1008,138553096110173),(1013,3449203),(1017,10738704531),(1026,11142315338119445266446),(1027,10537279627),(1030,75264524642109967228846280),(1033,127008760782983),(1035,9799082127),(1036,13355925639),(1037,132505379938511),(1039,118210789073042),(1043,13892845703),(1047,3481963),(1057,1062978720112394410),(1059,9187577558973266985127),(1064,13892796551),(1065,117112015798416),(1066,1035946125889749126),(1071,102265051390013),(1072,121510464995532),(1081,136351858401432),(1088,31131758528153741401669642),(1092,10738606215),(1094,127007620407462),(1101,127008023134415),(1104,13892796555),(1106,1261601),(1111,8486466158589753508040),(1112,13208413754460270772294),(1116,981886983818403975),(1121,1121528814205984976),(1124,11806461172968749006865),(1134,68723436552224),(1135,127005942538286),(1150,101167351947411),(1155,136904701567177),(1161,136349643120727),(1164,1441220604195110944),(1169,138554573144173),(1173,1085495067303846033),(1174,113809990828177),(1179,127008090284239),(1187,1163297),(1188,114363102478351),(1193,1058460275534569670),(1194,76171514199766512648708300),(1198,9298244509318241714379),(1205,136904768413877),(1215,96768432914478),(1217,13892845713),(1220,10537361542),(1221,62126433886240),(1224,1441220608355901472),(1227,222104838873135),(1244,12685074613),(1247,114912857038895),(1258,101167351988371),(1267,14020088508102268911645),(1276,119860592730187),(1288,8523413693231168536719),(1291,1121530463808970936),(1306,563012079788089376),(1312,14698127513),(1317,111829881547431942942285874),(1322,100617259786279),(1330,1135020366264647741),(1338,995410430440046736),(1341,127005942538409),(1342,12282282041),(1348,13208332681419566997542),(1350,109411734719758510718410799),(1355,9150639005135377129515),(1363,1040432681274458250),(1365,127008023109771),(1366,842273747645841542),(1369,102814606057617),(1372,10335953035),(1376,109412029908202684592807978),(1377,11585379470010715938842),(1385,1062963870932803631),(1388,10201727009),(1396,1121528813870252205),(1398,9187564045425672847533),(1403,136901480038569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x154183837b00e5 0x97c00b8873023e 0x2405387d701be 0xb5c208838b082a) (w 0x17943c3838905ca 0x1a4a00bc411008a 0x1bec37e86e5075e 0x11400480df006b)) (q (w 0x14fc35e86df0822 0x11e006802d004a 0xb5430883f107a5 0x5c20a82e50152) (w 0x11c2f283890012 0x11429f8787001e 0x146a00bc00d0822 0x9400b807f009a))) (q (q (w 0x6401d4017801a 0xf74026802f0a36 0xd2c3c380170042 0x9a00bc00d001e) (w 0x3c241812b0066 0xac1128008801f 0xd0c047811e8033 0x1e1c0878597021a)) (q (w 0x1fc0268019001e 0x3400b8787041a 0x193445c400f8062 0x28d40d34017847a) (w 0x1af437b86f30033 0x3c23880cd0c5a 0x29c17040258df6 0x2202013c10f0636)))) (q (q (q (w 0x209c004402f812e 0x44403484e508d6 0x96007800d004a 0x5f42c7836908d9) (w 0x1bd40f280011162 0x1bdc37d86f30aaa 0xfe432480250d7a 0x6437f4001801e)) (q (w 0x33431686c10e12 0x1afc01780088033 0x8c40d1875902fe 0x2a5c10184c30032) (w 0x1dc05886a1038a 0x94000805700e2 0xbe00783a30b5a 0xc61628a550b99))) (q (q (w 0x6017807d0001 0xc6c06a82050c55 0x1c4220402f821e 0x64385403b80ae) (w 0x11602083da8033 0x9400c802f0d79 0x115a023c00d001e 0x11c02b80710d42)) (q (w 0x11e007800d0746 0x18ac10280310089 0xe8c2d686bd02fa 0x214406a80190016) (w 0x940078001008e 0x201c3494001801a 0x200ccad90012 0x1fcc3464031928e))))) (q (q (q (q (w 0xec3358009022a 0x1bd4018807100ee 0x41d185ad0222 0x444413800f004a) (w 0x77419c40018002 0x264425b865304e6 0x1bf415285f71232 0x1bec23884b30a66)) (q (w 0x1724007820d004b 0x1af400080cd0ca2 0xee0f184568063 0x1af4022c02f0de9) (w 0x11e007800d0062 0x1c4026c6210495 0xc4023805180ae 0x237407b4047801e))) (q (q (w 0xa8410a84fa80ab 0x5f4315805904e2 0x19c402682f105be 0xdec4df86f30dea) (w 0x11c000885101aa 0x16635e800f0062 0x1d7c02c84f90ba5 0xc00081950082)) (q (w 0xedc37a4001808e 0x437d40038dfa 0x214406a86bd0006 0x6023800f0062) (w 0x44441381d50011 0x1dc2d5810a8007 0x408880690006 0x21c19b81a48003)))) (q (q (q (w 0x108426d8511036e 0x15ec14586050c52 0x18b42d687eb027e 0xa7c15082730b92) (w 0xb1406683a307f2 0x56a001c1e51316 0x262c16285ad053e 0x1bda018c1e50746)) (q (w 0x10bc007800b0006 0x1bec35e84710002 0x26e40594047841a 0x47c439828700a6) (w 0x4244a980cb0486 0x2ac054881b028e 0x2aac0c182c90bb6 0xbb449b889b0756))) (q (q (w 0x14e29f80010a66 0x46408687f30f01 0x164046868080b3 0xd437e82a509da) (w 0x14c35e86df0a76 0x11c29f80010a66 0x83437d834b001a 0x10340388670808f)) (q (w 0x1ce429a86fd021e 0x76c22485b680a7 0xcd406e843f0ce2 0x164098868104ea) (w 0x14c37283cb0d26 0x5f42e880310dee 0x1af437d86f50746 0x10bc007834b0016)))))) (q (q (q (q (q (w 0x34000853b008e 0x1bdc0be80308003 0x1bf2018c00b0dea 0xe8c0be804102ba) (w 0x14e00586bd0dea 0x60008047001e 0x11e08889830cc1 0x11c3f9879d0011)) (q (w 0x4023c111104e 0x16611880d88003 0x76c4ae89490a91 0x17e22d870306e6) (w 0x1a629981af001d 0x79427d80430725 0x1ac41ae819d0d5e 0x158a021c00f0016))) (q (q (w 0x4b442381c900ae 0x1bdc162826104ba 0x3c1d185ad0086 0x10e35e80690002) (w 0x28d4197406b841a 0x3c00586a50d62 0x1dc017406d8086 0x8435e80090026)) (q (w 0x1b4020800f0002 0x9841bc804300d6 0x3c00583db058a 0x10c035806d0082) (w 0x15c47e810e8027 0x794162845704c2 0xc435e402f8746 0x4c217800f0087)))) (q (q (q (w 0x126c421401380d2 0x12841b9867f099a 0xb84038804f063e 0x8400781e7004e) (w 0x9e000820d0a66 0x29c338892d0d25 0xc6c2fd81e309ae 0x89c46e86510b0a)) (q (w 0x139400480cd0746 0x1a629986fd0042 0x1e4c26b82190d25 0x17242e587370be6) (w 0x240338671081a 0x1a4c06f80b480cf 0x1cdc2f9879309ae 0x6d42e485cb0736))) (q (q (w 0x2bb42fb853d1036 0x188c095826115d2 0x19c4b582b90472 0x1bf4372806908b6) (w 0x14cc10680270d7a 0x84009800f0a7e 0x112013c001001a 0x4006802100a2)) (q (w 0x116013800f0d7a 0x1460ed89bf0611 0x10b4171812d09f5 0x98427e8a1680cf) (w 0xa9402f812112aa 0x14403380410dfa 0x1bd40be8045085e 0x2c00980270d7a))))) (q (q (q (q (w 0x60238001001e 0x17bc191873906a5 0x412d854b0296 0x154c096854a801f) (w 0x1bcc19183028027 0x9e00586ab0002 0x5ac130806f0201 0xfe4324802711be)) (q (w 0x1aac00780e70df6 0x9d427f40278016 0x19c425589130d02 0x11637d834f0e46) (w 0x1bf421585350989 0x1141d4856f054a 0x1b3c35e800b0d56 0x334322862d0b92))) (q (q (w 0x9c36f83f90fd6 0x104a022c0010dee 0x7c4130867100ca 0x1bf446e85f703b6) (w 0x4a023c0e70a66 0x436786f305ba 0x4e37a800b0d56 0x11c009842d0459)) (q (w 0x3342e4804501ce 0x1af437b80270dbe 0x4e000800b0d56 0x464082813b0005) (w 0x79435582750d02 0x18b416283a3146a 0x262c1518693019a 0x4b440383548007)))) (q (q (q (w 0x54c12e81450012 0x6f436786f7024e 0x9e00586ab0002 0x9c21785330061) (w 0xa8c34980030df6 0xb144c585ad04c2 0x1af437b81af0746 0x5aa001c00b0026)) (q (w 0x9e12280138852 0x1a02018c0ef1571 0x90425586930226 0x1f7c2e8834f0ce2) (w 0x1af437d85230746 0x1bd2022c0010d9e 0xe8c07e85d1008e 0x143435e80410dfa))) (q (q (w 0x2c3558003008a 0x1040d740478dee 0x1aaa023c0470006 0x11c001800b004e) (w 0x11c2178042804f 0xe001820d004e 0x9e0008323001d 0xe042f7801f0a95)) (q (w 0x22021c001094e 0x2224022846b03ae 0x2c00186ab0222 0x3240f2830e808b) (w 0x1bcc26e810d00ae 0x44400086cf0df6 0x116022800309aa 0x12ac25189890e35))))))) (q (q (q (q (q (q (w 0xf5a023c1111112 0xf400486c5025a 0x444084810d00ae 0x148c3be800b0d56) (w 0x201c00440518006 0x11a032c40f00bf 0xc088888900a2 0x1a84218824a808f)) (q (w 0x15c29d814f003a 0x38408680090026 0x198456c87f30cba 0x2c00186ab0222) (w 0x4e37b8047008a 0x4344ea803d0011 0x6200ec27f0212 0x7438d80f5081e))) (q (q (w 0xff200cc1111112 0x43420985cf0cea 0x1fcc32e80e104fe 0x44400c866115b2) (w 0x4c022c00b0d56 0x130409540038006 0x95c0a583dd085a 0xc22d800d08b2)) (q (w 0xc01c83d08027 0xc079806f060e 0x126428b4047801a 0x13b44c8827303d2) (w 0x19c416583330816 0x1bec34986fd017e 0x3342e486510d7a 0x290405180030966)))) (q (q (q (w 0x5606d801480a3 0x13b4046405180a2 0x1bec37e8681054a 0xe0c34040678d7a) (w 0x172435e86fb0dfa 0x14cc02880cd00d3 0x42028c04708e2 0xa8c13981ed0b32)) (q (w 0x1bcc05f86f50ce2 0x1af436786fb0d26 0x172400580270dbe 0x4291860d019a) (w 0x2b0a008c00d01b6 0x1a4c05f80b90546 0x3406d80110d7a 0xe8c2c280cd0b92))) (q (q (w 0x74c24584248023 0x3740b9847503b6 0x1bd413a8ac1062e 0x1bcc2aa86810dca) (w 0x4429a86cf0df6 0x20bc023800d0006 0x4602880010a46 0xcc407d84510865)) (q (w 0x264416e85c507ea 0x1bf42aa86f5054a 0x1af436786fb0de6 0x172400680270dbe) (w 0x20bc30680cd0ca2 0x1a2013c0010a46 0x3340088027002a 0xe94167401180a2))))) (q (q (q (q (w 0x146426c8285132e 0xa9c27688dd054a 0x11ec18a85350dfa 0x1bcc2aa86f502fa) (w 0x191435e86cf0df6 0x20bc30680cd0ca2 0x41fc87eb0a46 0x1bd200ac0110a7e)) (q (w 0x1b940128555151a 0x172400186bd0d9e 0x148c41780cd0ca2 0xff408640258002) (w 0x4400a8024804f 0x5606582868023 0x1bc265814b0d55 0xbd2012c0030016))) (q (q (w 0x1344429888d060a 0x117c13d863108fe 0x4ac263846f05a6 0x130446f82370bb6) (w 0x52c29d80030002 0x8dc00a86c4808f 0x3c46f85db07a6 0x11c2168631045a)) (q (w 0x4012800d0296 0x2200ac0030022 0x9608e80310f66 0x8d443083290809) (w 0xc400487a50732 0x19c01280010e72 0x3429d8535004a 0xbac37e40318022)))) (q (q (q (w 0xc429a86bd0ce2 0xe1c2de4031802a 0x1a4c1e582a302fa 0x5403286bd0dca) (w 0x44006853b0062 0x78c02a804c8023 0x1af4367867100ba 0x4600080150022)) (q (w 0xb841fe84010a95 0xc602e803a802b 0x9a01dc0910021 0x1aac00081bd0222) (w 0x222402f40278016 0x22023c11115b2 0x14600586ab05d2 0x11c32e80e1004e))) (q (q (w 0x4401d8001037a 0x22242358008804f 0x424086803d0cc2 0x11e00586ab0222) (w 0x201437a85330069 0x14401286c5025a 0x15c330888909aa 0x1c6c084810d007a)) (q (w 0x16b400586ab0222 0x4435e803b0746 0xec0088047004e 0x46400e400b804e) (w 0x96c07380088023 0x9600683430016 0x6e44298a750175 0x25ac01b812b15d2)))))) (q (q (q (q (q (w 0x116c4838147021e 0x24170854b01c2 0x40de80030482 0x40de82e0804f) (w 0x214c1f78530806b 0x11f429988c30a7a 0x24403818b085a 0x44013803508b6)) (q (w 0x340de800b0006 0x19c2008c0250002 0xe8c36780278062 0x9400680110c9a) (w 0x460058001008a 0x2415181c108ed 0x81407386bd0d26 0x44006825b0f36))) (q (q (w 0x2a424940258016 0x96c000800f10aa 0x64c2aa8438801f 0x98412e897f025a) (w 0xb7c0b3860d03b6 0xa8c16e852300ea 0x1a4c37986df0012 0x3c07386bd0d9e)) (q (w 0x3412d8001008a 0x3e012800b0022 0x3a012c15f0d2d 0x1b3a007c00b0026) (w 0x8ec0a940138002 0xc321852b04b2 0xc41ec83968063 0x1b7c0b382610026)))) (q (q (q (w 0x14cc29f80a30086 0x3425380148063 0x1a5200ac001001e 0x3342e48619004a) (w 0x2a22012c523105e 0x8fa01ac6f30aaa 0xd201bc69505ba 0x59c3678a7d025a)) (q (w 0x5436f85350146 0xc400085230c1a 0x2c008800f001a 0x98401286bc802b) (w 0x9628680030966 0xa8c12c82050051 0x97409686bd006e 0x59a014c3a30b0a))) (q (q (w 0xa4130802510be 0x5402186df0026 0x2c00780110062 0x4e0058045001a) (w 0x43c18880570689 0x4b439c896b0b5a 0x10b4171814d0746 0x3c000853f0a6a)) (q (w 0x4c005853b08b6 0x1c04140158006 0x408f8095021a 0x28c0a18310804b) (w 0x11e44b58025014a 0xc29d845b0002 0x440078013001a 0x11f4042400f8016))))) (q (q (q (q (w 0x28c28d814d05be 0x3c00180010676 0x44009800d002a 0x2e00580450016) (w 0xa8c15a400f85fa 0x4634980bf0172 0x1a2009c01700c9 0x5600580db0082)) (q (w 0x17420680f70099 0x3c0098671002a 0x1b3c35e80cd0b92 0x172435e80110002) (w 0x6007800d019a 0x43402b820d0099 0x2c00781110026 0xdf2007c0010122))) (q (q (w 0x354020820d0146 0x24400786bd0212 0x6000800b0222 0x12c41bc84a90825) (w 0x23742fb81db04c2 0x2c10683eb008a 0x3342e48003001a 0x2c02086fd0002)) (q (w 0x83402940038d7a 0xc0058001008a 0x2001c5410003 0x87c000400b8a86) (w 0x3e0788000801b 0x2008c0ed0001 0x3a4000401381c6 0x5e29b8000802b)))) (q (q (q (w 0x2012c29b0001 0x6240004029867a 0xd611080008063 0x201bc7a10001) (w 0xa64000403b8f4e 0x10640f8000807b 0x2021c5bf0001 0x1f6c000404588d2)) (q (w 0x1365598000808f 0x2028c4850001 0x40c00040538c12 0x176158800080ab) (w 0x202fc0790001 0x63c00040238046 0x19e068800080cb 0x2034c0ad0001))) (q (q (w 0x24c000406b955a 0x615b800080db 0x972037c4550df9 0xc40e8812b04f2) (w 0x1b4032407387ba 0xf420840658062 0x1e1c0158395003e 0x19c005800300be)) (q (w 0x292c1c6822a803f 0x1b9437a86cf05ba 0x17ac3f586ab0de6 0xc36f801f07f2) (w 0x7e01480670016 0xae016803b0821 0x1514219850f057d 0xa420f860d071a)))))))) (q (q (q (q (q (q (w 0xb7437286f50a46 0xc016c6df0de6 0x2c01586fb0d9e 0x43a015c01f00ce) (w 0x11c209403d80e6 0x9414e832d00bf 0x14425f803d00d6 0x2201ec02b003e)) (q (w 0x3740ed897f00f6 0x19413080150022 0xf4008801500be 0x2b6201ec02b003e) (w 0x44400c809f003a 0x66015801f007a 0x14f421a83111019 0x4ac5748033073a))) (q (q (w 0xa421681cb00a6 0x7600c8003002e 0x7e37e84550b79 0x6401881610011) (w 0x12f2015c0150022 0x1bdc33881f11246 0x334316823309ba 0x1bdc4f38692807b)) (q (w 0xf43f086f50dfa 0xc06686510016 0x1a40158411002e 0xf6014801900ce) (w 0x14614e83010d55 0x814025875d0d51 0x1bf42768051004a 0x1b7c1d185b9002e)))) (q (q (q (w 0x74c09686fb0016 0x19c03480310066 0x4a4015801d114a 0xf4033801900d2) (w 0x10b4508401d8052 0xc421d80030f0e 0x740a5806700d2 0x71200cc0290032)) (q (w 0x29ea00ec5230efa 0x18b402c402b84fa 0xc606682c51316 0xfa40b8843d07a9) (w 0xf612a80248067 0x1bcc37b81a70df5 0x43a025c0cd0c5a 0xd5a028c0190106))) (q (q (w 0x15c53287cb13f2 0xb6437b810f0bf2 0x10b400c800b07ee 0xe8c2e882270bce) (w 0xc11e8241002e 0x18cc0ba815080a7 0x9841d081ce80b3 0x1c00586a101ba)) (q (w 0x146029801900a2 0x14400282f30081 0x10421680588083 0x43a020c0190006) (w 0x10b402080519026 0x55c0e340418006 0x1bdc0f2810f00ae 0x6402083a30b5a))))) (q (q (q (q (w 0x1bdc037898a8083 0x10402cc01300a7 0x1bda020c0170032 0x43c02b845703ca) (w 0x64020805f8746 0xce01983c28083 0x6400b80590081 0x16645080088083)) (q (w 0xc37e80310de9 0x143400c86f703ca 0x2ba018c017085e 0x1c41d185ad02ae) (w 0x6437b810f00ae 0x1a42018c0310082 0x142c4c586f1055e 0x1b7c00b87e10dee))) (q (q (w 0x4c06a80410bca 0x64018803b001e 0x6401780588063 0xc402086f70042) (w 0x10401880210076 0x1c6c3ab803a8043 0x44408480130cc2 0x184010c021005f)) (q (w 0x20c02140318032 0x62020c007009a 0x152021c03100be 0xfcc025404d89ee) (w 0x9842a38aa70dbe 0x89c06e80530bf6 0x35400c81e5009a 0x4c0188011002a)))) (q (q (q (w 0x1bdc0108043001e 0x842f280228043 0x4400780150012 0x4601780310086) (w 0x5600c8049091d 0x44001842d0bde 0xeb437a40218016 0x1bf436786e50aaa)) (q (w 0x2ae4216818b002e 0x8436f80090006 0xbea010c0110016 0xc2400184cf0892) (w 0x43c04180890116 0x640108007006e 0x2ae433840218022 0x1bec35580091192))) (q (q (w 0x841d185d10032 0x1bf422a81668047 0x43c0418241002e 0x8c020867d000e) (w 0xe02010c0190042 0x1600580051032 0x1b7c20b80510de5 0xc21686f5000a)) (q (w 0x6401086cf0d56 0x1b3c01686fa800b 0x17401e86228043 0x116c01f811f12d6) (w 0x205c015803305c6 0x42408785ef0012 0x116c495812a8047 0xb34027808315ee)))))) (q (q (q (q (q (w 0x8c0038035008a 0x8e08780110032 0x1bd437289f90835 0x15c1c082d90d9e) (w 0x4ac4dc80248057 0x11c43986310332 0x1c01a8041008a 0x6408780230056)) (q (w 0xc0058017085a 0x1492003c011000a 0x8140358063004e 0xfe43f5831b021e) (w 0x10b400c814d0746 0x14001800b002e 0x71a011c0070022 0x10b4319812d0c42))) (q (q (w 0x8601083a30b5a 0x15c0108241003d 0x640038023021e 0x1e001800b002e) (w 0x6c12e826105e1 0x14003823d021e 0x45c34040058032 0x55c27040078d56)) (q (w 0xffc1d185ad0ce2 0x6e0878057085a 0x19a4339831d0001 0xe8c2dc81e30576) (w 0x7c3cc80dc803f 0x16c00d401f8c3a 0x6e00180050032 0x12b410081b30049)))) (q (q (q (w 0x257419f8467099a 0x19c2010c783115e 0xbe40104007800e 0xb4405e86dc8043) (w 0x62010c0210047 0x26fc0e34007800e 0x5fc440402782ae 0x67c11887cb0e96)) (q (w 0x37416f801d038e 0xcfc2338ad30256 0x22bc006878312ba 0x9c011802105f2) (w 0x6400a80070232 0x16b42e8842d0022 0x15c08480170746 0x1c400480970016))) (q (q (w 0xc00d88a1021e 0x12b42664007800a 0x1e6419a40098072 0x24012820502d2) (w 0x187414e83f706b6 0x1fac1d185d1085a 0x43c03888a107f2 0x1c40058007003e)) (q (w 0x174400b810f00ae 0x6400d86df0746 0x214400180050022 0x9840004007800a) (w 0x15c12f8259025a 0x64450810f00d6 0x144288005000e 0x1f8428586e48003))))) (q (q (w 0x5c3f0830c800b 0xc06a800f0026 0xec00040038002 0x12001c003052e) (w 0x4c06a86df002e 0xbc0018001001e 0x52 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h48 h55 h59 h61 h75 h79 h95 h96 h97 h112 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1229 u96 96),(R u125 Z2321 125),Z3765⟩,⟨(R u79 Z346 79),Z1436,(R u125 Z2734 125),(R (R Z3931 u48 48) u112 112)⟩,⟨Z723,(R u34 Z1813 34),Z3003,Z4154⟩,⟨Z1043,(R Z2059 u112 112),Z3335,Z1043⟩⟩,⟨⟨(R Z139 u75 75),Z1273,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3808⟩,⟨(R u65 Z437 65),(R u32 Z1502 32),Z2782,Z4030⟩,⟨(R u18 Z891 18),Z1882,Z3112,(R u18 Z891 18)⟩,⟨(R u18 Z1077 18),(R Z2115 u97 97),Z3524,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨Z520,(R u32 Z1620 32),Z2897,Z4060⟩,⟨Z948,(R u98 Z1938 98),(R u127 (R u125 Z3165 125) 127),Z948⟩,⟨Z1141,Z2174,Z3594,Z1141⟩⟩,⟨⟨Z319,Z1394,Z2681,Z3883⟩,⟨(R u79 Z646 79),Z1766,(R u125 Z2945 125),Z4119⟩,⟨(R u18 Z985 18),(R Z2006 u111 111),(R u63 Z3235 63),(R u18 Z985 18)⟩,⟨(R u32 Z1187 32),Z2252,Z3682,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1239,Z2339,Z3786⟩,⟨Z387,Z1447,(R Z2749 u119 119),Z3939⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R u98 Z1829 98),(R Z3016 u114 114),Z4158⟩,⟨Z1051,Z2070,Z3446,Z1051⟩⟩,⟨⟨Z194,Z1288,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3817⟩,⟨(R u65 Z450 65),Z1510,Z2795,Z4040⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),(R (R Z3119 u123 123) u128 128),(R u82 Z910 82)⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3540,(R u18 Z1094 18)⟩⟩,⟨⟨Z244,Z1343,Z2647,Z3861⟩,⟨Z568,(R u32 (R Z1629 u31 31) 32),(R (R Z2906 u119 119) u128 128),Z4064⟩,⟨Z960,Z1955,Z3194,Z960⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2191 u59 59),Z3614,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1400 32),(R Z2694 u114 114),Z3901⟩,⟨(R u79 Z656 79),Z1779,(R Z2962 u123 123),Z4128⟩,⟨(R u82 Z1000 82),Z2011,(R u63 (R u32 Z3268 32) 63),(R u82 Z1000 82)⟩,⟨(R u32 Z1196 32),Z2259,Z3718,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1248,Z2374,Z3792⟩,⟨Z400,(R (R Z1470 u31 31) u61 61),Z2761,Z3951⟩,⟨Z777,(R u98 Z1839 98),Z3086,Z4163⟩,⟨Z1064,Z2083,Z3491,Z1064⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),Z2598,Z3830⟩,⟨Z471,Z1532,(R Z2805 u114 114),Z4046⟩,⟨Z924,(R u34 Z1910 34),(R u127 (R u125 Z3151 125) 127),Z924⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3560,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1366 u31 31) u59 59),Z2656,Z3873⟩,⟨(R Z615 u75 75),(R u98 Z1735 98),(R Z2911 u128 128),Z4108⟩,⟨(R Z964 u81 81),(R Z1981 u55 55),(R Z3199 u61 61),(R Z964 u81 81)⟩,⟨Z1167,Z2198,Z3619,Z1167⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1407 32),Z2700,(R (R Z3909 u48 48) u112 112)⟩,⟨(R u79 Z660 79),Z1791,Z2972,Z4132⟩,⟨(R u82 Z1011 82),Z2021,Z3317,(R u82 Z1011 82)⟩,⟨(R u32 Z1202 32),(R Z2275 u112 112),Z3724,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1262,(R u63 Z2396 63),Z3801⟩,⟨(R u1 Z417 1),(R u125 Z1493 125),(R Z2776 u50 50),Z3957⟩,⟨(R u79 Z804 79),Z1868,(R Z3093 u59 59),(R u79 Z804 79)⟩,⟨(R Z1072 u81 81),Z2103,Z3498,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1319 82),(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨Z504,(R Z1548 u96 96),(R Z2880 u55 55),Z4053⟩,⟨Z937,(R u34 Z1922 34),(R u127 (R u125 Z3161 125) 127),Z937⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3579,(R u82 Z1120 82)⟩⟩,⟨⟨Z303,(R (R (R Z1390 u75 75) u95 95) u123 123),(R Z2673 u50 50),Z3879⟩,⟨Z637,Z1746,(R (R Z2933 u59 59) u61 61),Z4112⟩,⟨(R u18 Z971 18),Z1985,(R u125 Z3209 125),(R u18 Z971 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2223,Z3639,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z342,Z1424,(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨Z704,(R Z1796 u97 97),(R Z2991 u50 50),(R (R Z4138 u48 48) u112 112)⟩,⟨Z1032,Z2044,Z3327,Z1032⟩,⟨Z1215,(R Z2297 u61 61),Z3738,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1234 u96 96),(R u125 Z2322 125),Z3773⟩,⟨Z349,(R Z1441 u96 96),(R u125 Z2735 125),Z3934⟩,⟨(R u79 Z752 79),(R u98 Z1826 98),Z3004,Z4155⟩,⟨(R Z1044 u17 17),(R Z2063 u112 112),Z3337,(R Z1044 u17 17)⟩⟩,⟨⟨Z172,Z1274,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3809⟩,⟨(R u65 Z440 65),(R u32 Z1503 32),Z2783,Z4032⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1886,Z3113,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1081 18),Z2117,Z3536,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨Z522,(R u32 Z1623 32),Z2898,Z4061⟩,⟨Z950,(R u98 Z1942 98),(R u127 (R u125 Z3166 125) 127),Z950⟩,⟨(R (R Z1151 u31 31) u55 55),Z2179,Z3595,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1395 32),Z2682,Z3884⟩,⟨(R u79 Z647 79),(R Z1768 u33 33),Z2948,Z4120⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z997 82)⟩,⟨(R u32 Z1190 32),Z2253,Z3683,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1242,Z2349,Z3787⟩,⟨Z388,Z1452,Z2753,Z3944⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1836 98),(R Z3017 u114 114),Z4160⟩,⟨Z1052,Z2074,Z3456,Z1052⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1290 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3823⟩,⟨(R u65 Z452 65),(R u32 Z1513 32),(R Z2801 u114 114),(R (R Z4041 u48 48) u112 112)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1901 u97 97),(R (R Z3120 u123 123) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3542,(R u82 Z1103 82)⟩⟩,⟨⟨Z276,Z1355,Z2652,Z3864⟩,⟨Z610,(R u32 (R Z1630 u31 31) 32),(R (R Z2907 u119 119) u128 128),Z4103⟩,⟨Z961,Z1958,Z3195,Z961⟩,⟨Z1156,(R Z2193 u59 59),Z3615,Z1156⟩⟩,⟨⟨Z332,(R u32 Z1401 32),(R Z2696 u114 114),Z3902⟩,⟨(R u79 Z657 79),Z1780,Z2965,Z4129⟩,⟨(R u82 Z1007 82),Z2014,(R u63 Z3269 63),(R u82 Z1007 82)⟩,⟨(R u32 Z1197 32),Z2265,Z3719,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1251,Z2375,Z3794⟩,⟨Z402,(R (R Z1471 u31 31) u61 61),Z2762,(R (R Z3952 u48 48) u112 112)⟩,⟨(R u32 Z789 32),Z1852,Z3087,Z4164⟩,⟨Z1065,Z2093,Z3493,Z1065⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1303 18),(R (R Z2615 u55 55) u59 59),Z3833⟩,⟨Z491,Z1534,Z2859,Z4047⟩,⟨Z934,(R u34 Z1911 34),(R u127 (R u125 Z3152 125) 127),Z934⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3574,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1367 u31 31) u59 59),Z2664,Z3874⟩,⟨(R Z616 u75 75),(R u98 Z1736 98),Z2912,Z4109⟩,⟨(R Z966 u81 81),(R Z1982 u55 55),(R Z3200 u61 61),(R Z966 u81 81)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3620,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R u32 Z1412 32),Z2719,Z3912⟩,⟨Z669,Z1792,Z2977,(R (R Z4135 u48 48) u112 112)⟩,⟨Z1023,Z2040,Z3318,Z1023⟩,⟨Z1211,Z2276,Z3733,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1264,(R u63 Z2399 63),Z3803⟩,⟨(R u1 Z420 1),(R Z1494 u95 95),(R Z2778 u50 50),Z3959⟩,⟨(R u79 Z805 79),Z1872,(R Z3094 u59 59),(R u79 Z805 79)⟩,⟨(R Z1074 u81 81),Z2106,Z3505,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),Z2624,Z3845⟩,⟨(R Z509 u66 66),(R u32 Z1617 32),(R Z2881 u55 55),Z4055⟩,⟨(R Z938 u17 17),(R u98 Z1932 98),(R u127 (R u125 Z3162 125) 127),(R Z938 u17 17)⟩,⟨Z1126,(R u98 Z2163 98),Z3589,Z1126⟩⟩,⟨⟨Z306,(R (R Z1391 u75 75) u123 123),Z2678,Z3880⟩,⟨Z638,Z1752,(R (R Z2934 u59 59) u61 61),Z4113⟩,⟨(R u18 Z972 18),Z1991,(R u125 Z3211 125),(R u18 Z972 18)⟩,⟨Z1182,Z2226,Z3641,Z1182⟩⟩,⟨⟨(R u79 Z343 79),Z1428,(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨Z718,(R u34 Z1801 34),Z2992,(R (R Z4139 u48 48) u112 112)⟩,⟨Z1037,Z2047,Z3328,Z1037⟩,⟨Z1218,(R Z2299 u61 61),Z3739,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,(R Z2324 u111 111),Z3774⟩,⟨Z382,(R Z1442 u96 96),Z2736,Z3935⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u98 Z1827 98),Z3007,Z4156⟩,⟨(R Z1046 u17 17),Z2064,Z3339,(R Z1046 u17 17)⟩⟩,⟨⟨(R Z190 u66 66),Z1277,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3810⟩,⟨(R u65 Z441 65),(R u32 Z1504 32),Z2793,Z4034⟩,⟨(R u82 Z906 82),Z1893,Z3117,(R u82 Z906 82)⟩,⟨(R u18 Z1083 18),(R u34 Z2122 34),Z3538,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨Z528,(R u32 (R Z1627 u31 31) 32),Z2901,Z4062⟩,⟨Z951,(R u98 Z1943 98),(R u125 Z3175 125),Z951⟩,⟨(R (R Z1153 u31 31) u55 55),Z2181,Z3596,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z329,Z1398,Z2690,Z3885⟩,⟨(R u79 Z648 79),Z1777,(R u125 Z2955 125),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3265 63),(R u82 Z998 82)⟩,⟨(R u32 Z1191 32),Z2257,Z3684,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1245,Z2362,Z3789⟩,⟨Z398,Z1464,Z2755,Z3945⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R u98 Z1837 98),Z3071,Z4161⟩,⟨Z1053,Z2076,Z3488,Z1053⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1293 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3826⟩,⟨(R Z455 u75 75),(R u32 Z1515 32),(R Z2802 u114 114),Z4044⟩,⟨Z917,(R Z1903 u97 97),(R Z3121 u123 123),Z917⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3543,(R u82 Z1107 82)⟩⟩,⟨⟨Z289,(R (R Z1363 u31 31) u59 59),Z2654,Z3866⟩,⟨(R Z613 u75 75),(R u32 (R Z1631 u31 31) 32),(R (R Z2909 u119 119) u128 128),Z4104⟩,⟨Z962,Z1971,Z3196,Z962⟩,⟨Z1158,(R Z2195 u59 59),Z3616,Z1158⟩⟩,⟨⟨Z333,Z1403,(R Z2697 u114 114),Z3906⟩,⟨(R u79 Z658 79),Z1789,Z2966,Z4130⟩,⟨(R u82 Z1009 82),Z2017,(R u63 (R u32 Z3271 32) 63),(R u82 Z1009 82)⟩,⟨(R u32 Z1199 32),Z2269,Z3721,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1254,(R Z2376 u112 112),Z3799⟩,⟨Z403,(R (R Z1473 u31 31) u61 61),Z2767,Z3955⟩,⟨(R u32 Z791 32),Z1855,Z3091,Z4167⟩,⟨(R Z1070 u81 81),Z2094,Z3495,(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1306 18),(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨Z492,Z1535,Z2872,Z4048⟩,⟨Z935,(R u34 Z1916 34),(R u127 (R u125 Z3153 125) 127),Z935⟩,⟨(R u82 Z1114 82),(R u98 Z2157 98),Z3575,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1369,(R Z2670 u50 50),Z3875⟩,⟨Z618,(R u98 Z1739 98),Z2921,Z4110⟩,⟨(R Z967 u81 81),(R Z1983 u55 55),(R Z3201 u61 61),(R Z967 u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3632,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1413 32),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨Z671,(R Z1794 u97 97),Z2978,(R (R Z4136 u48 48) u112 112)⟩,⟨Z1025,Z2041,Z3323,Z1025⟩,⟨Z1212,Z2283,Z3735,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1265,Z2488,Z3805⟩,⟨(R u1 Z421 1),Z1500,(R Z2779 u50 50),Z3960⟩,⟨(R u79 Z808 79),Z1880,(R Z3096 u59 59),(R u79 Z808 79)⟩,⟨(R Z1075 u81 81),(R Z2111 u97 97),Z3517,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1325 82),Z2630,Z3847⟩,⟨(R Z510 u66 66),(R u32 Z1618 32),(R Z2883 u55 55),(R (R Z4056 u48 48) u112 112)⟩,⟨(R Z940 u17 17),(R u98 Z1936 98),(R u127 (R u125 Z3163 125) 127),(R Z940 u17 17)⟩,⟨Z1129,Z2166,Z3591,Z1129⟩⟩,⟨⟨Z310,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2679,Z3881⟩,⟨(R Z640 u15 15),Z1763,(R (R Z2935 u59 59) u61 61),Z4114⟩,⟨(R u18 Z981 18),Z1997,(R u125 Z3212 125),(R u18 Z981 18)⟩,⟨(R u32 Z1184 32),Z2231,Z3642,(R u32 Z1184 32)⟩⟩,⟨⟨(R u79 Z344 79),Z1429,(R u125 Z2731 125),Z3923⟩,⟨Z721,(R u34 Z1802 34),Z2994,(R (R Z4140 u48 48) u112 112)⟩,⟨Z1038,Z2053,Z3331,Z1038⟩,⟨Z1224,(R Z2300 u61 61),Z3756,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1236,Z2329,Z3784⟩,⟨Z386,(R Z1446 u96 96),(R u125 Z2746 125),Z3938⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R u98 Z1828 98),(R Z3015 u114 114),Z4157⟩,⟨(R Z1048 u17 17),Z2067,Z3341,(R Z1048 u17 17)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1286 u81 81),Z2525,Z3813⟩,⟨(R u65 Z449 65),Z1507,Z2794,Z4038⟩,⟨(R u82 Z907 82),Z1894,(R (R Z3118 u123 123) u128 128),(R u82 Z907 82)⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3539,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1341,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨Z532,(R u32 (R Z1628 u31 31) 32),Z2904,Z4063⟩,⟨Z952,(R u98 Z1948 98),Z3177,Z952⟩,⟨(R (R Z1154 u31 31) u55 55),Z2185,Z3613,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z330,(R u32 Z1399 32),Z2691,Z3886⟩,⟨Z650,Z1778,Z2958,Z4127⟩,⟨(R u82 Z999 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3266 63),(R u82 Z999 82)⟩,⟨Z1192,Z2258,Z3686,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1247,Z2364,Z3791⟩,⟨Z399,(R (R Z1469 u31 31) u61 61),Z2757,Z3949⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u98 Z1838 98),Z3085,Z4162⟩,⟨Z1063,Z2080,Z3489,Z1063⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1297 18),Z2594,Z3829⟩,⟨Z460,(R u32 Z1516 32),(R Z2804 u114 114),Z4045⟩,⟨Z922,Z1905,(R (R Z3122 u123 123) u128 128),Z922⟩,⟨(R u82 Z1108 82),(R u98 Z2151 98),Z3553,(R u82 Z1108 82)⟩⟩,⟨⟨Z293,(R (R Z1364 u31 31) u59 59),Z2655,Z3868⟩,⟨(R Z614 u75 75),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2910 u119 119) u128 128),(R (R Z4105 u48 48) u112 112)⟩,⟨Z963,(R Z1979 u55 55),(R Z3198 u61 61),Z963⟩,⟨Z1161,(R Z2196 u59 59),Z3617,Z1161⟩⟩,⟨⟨(R u79 Z334 79),Z1404,(R Z2699 u114 114),Z3908⟩,⟨(R u79 Z659 79),Z1790,Z2971,Z4131⟩,⟨(R u82 Z1010 82),Z2018,(R u63 (R u32 Z3273 32) 63),(R u82 Z1010 82)⟩,⟨(R u32 Z1200 32),(R Z2271 u112 112),Z3722,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1259 u17 17),(R u63 Z2394 63),Z3800⟩,⟨Z406,(R u125 Z1491 125),Z2768,Z3956⟩,⟨(R u32 Z794 32),Z1866,(R Z3092 u59 59),(R u32 Z794 32)⟩,⟨(R Z1071 u81 81),Z2102,Z3496,(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1316 82),(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨Z501,Z1546,Z2878,Z4049⟩,⟨Z936,(R u34 Z1917 34),(R u127 (R u125 Z3154 125) 127),Z936⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3577,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,(R (R Z1389 u95 95) u123 123),(R Z2671 u50 50),Z3877⟩,⟨Z628,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2922,Z4111⟩,⟨(R Z969 u81 81),(R Z1984 u55 55),(R u125 Z3208 125),(R Z969 u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3635,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z341 79),Z1423,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨Z694,(R Z1795 u97 97),(R Z2989 u50 50),(R (R Z4137 u48 48) u112 112)⟩,⟨Z1027,Z2043,Z3325,Z1027⟩,⟨Z1214,Z2294,Z3737,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1267,Z2499,Z3806⟩,⟨(R u1 Z423 1),(R u32 Z1501 32),Z2781,(R (R Z4025 u48 48) u112 112)⟩,⟨(R (R Z829 u96 96) u112 112),Z1881,Z3111,(R (R Z829 u96 96) u112 112)⟩,⟨Z1076,(R Z2112 u97 97),Z3521,Z1076⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1328 82),Z2636,Z3848⟩,⟨Z516,(R u32 Z1619 32),(R Z2884 u55 55),Z4059⟩,⟨(R Z941 u17 17),(R u98 Z1937 98),(R u127 (R u125 Z3164 125) 127),(R Z941 u17 17)⟩,⟨Z1130,Z2170,Z3593,Z1130⟩⟩,⟨⟨Z316,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2680,Z3882⟩,⟨(R u79 Z645 79),Z1765,(R (R Z2938 u59 59) u61 61),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),(R Z3229 u128 128),(R u18 Z983 18)⟩,⟨Z1186,Z2233,Z3680,Z1186⟩⟩,⟨⟨Z345,Z1430,Z2733,Z3928⟩,⟨Z722,(R u34 Z1811 34),Z2995,Z4153⟩,⟨Z1039,Z2056,Z3333,Z1039⟩,⟨Z1227,(R Z2302 u61 61),Z3763,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
