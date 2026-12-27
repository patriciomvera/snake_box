import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1876003) (lf 90119) (lf 90119)) (lf 102816082665643) (lf 14027432077) (lf 1666395641519816754)) (node (node (lf 11745239183) (lf 15369617486) (lf 11745239183) (lf 11745239183)) (lf 132503030800529) (lf 7852499029) (lf 3547567)) (node (lf 10330573028833030774804) (lf 136901614297257) (lf 12839352759550854397980) (lf 3162443)) (node (lf 368681) (lf 56630687883271) (lf 108807751488355205353373736) (lf 3473791))) (node (node (node (lf 11208351879) (lf 102266258800686) (lf 11208351879) (lf 11208351879)) (lf 3288702989) (lf 114363102445710) (lf 139104933028053)) (node (node (lf 6493974569610265067656) (lf 14630559834) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945179827) (lf 1540282755513507910) (lf 3227941)) (node (lf 102814874558603) (lf 103916399583387) (lf 6241853521) (lf 3318163)) (node (lf 30239724199943) (lf 5973286983) (lf 1630362445917470762) (lf 133050571571216))) (node (node (node (lf 11476770955) (lf 117659958689846) (lf 11476770955) (lf 11476770955)) (lf 26941189316623) (lf 114912858284177) (lf 136905641238713)) (node (node (lf 1728659) (lf 16644874360) (lf 1728659) (lf 1728659)) (lf 12685058227) (lf 5973286937) (lf 3359031)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 1089997568963535010) (lf 3441003)) (node (lf 8486285992611741450374) (lf 58829174317131) (lf 132507057873101) (lf 128653061865496))) (node (node (node (lf 918820095555379338) (lf 126456320278586) (lf 918820095555379338) (lf 918820095555379338)) (lf 3288719401) (lf 120410953392339) (lf 16980549869)) (node (node (lf 1499289) (lf 16913416306) (lf 1499289) (lf 1499289)) (lf 12282388647) (lf 51133398212635) (lf 3350935)) (node (lf 270361) (lf 696393) (lf 1612345298024710182) (lf 3539315)) (node (lf 15637815465) (lf 1053962173263995018) (lf 1657386792527921200) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 102816082649227) (lf 44535523139655) (lf 16309313747)) (node (node (lf 13892706443) (lf 133054732320846) (lf 13892706443) (lf 13892706443)) (lf 32439284441139) (lf 14295916693) (lf 3326223)) (node (lf 14563942553) (lf 833265998702641304) (lf 139103053717661) (lf 3490127)) (node (lf 1482915) (lf 127007486189767) (lf 136904835915977) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 119858445107246) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 5436465225) (lf 9150688575524852891828)) (node (node (lf 7674638256168252850312) (lf 131956025983066) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8929043885775664726162) (lf 14564384967) (lf 3162407)) (node (lf 12550627467) (lf 1548349) (lf 1585318752055656528) (lf 3514795)) (node (lf 88858040197222780681601030) (lf 7047159881) (lf 15906726091) (lf 10200834072))) (node (node (node (lf 13624270987) (lf 126456051843126) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 941365585509941392) (lf 136904768684216)) (node (node (lf 86321931657363) (lf 131956831289446) (lf 86321931657363) (lf 86321931657363)) (lf 12416622741) (lf 119311441764505) (lf 3506487)) (node (lf 1319067) (lf 4094107697) (lf 860261) (lf 3244397)) (node (lf 3288670247) (lf 58829174300683) (lf 139104396091565) (lf 16912678936))) (node (node (node (lf 25839664226311) (lf 136351925076026) (lf 25839664226311) (lf 25839664226311)) (lf 3288702993) (lf 1089990970954121427) (lf 139104664527069)) (node (lf 14429905049) (lf 3825655849) (lf 12765570287955624935450) (lf 3506497)) (node (lf 10805780625) (lf 1876169) (lf 1044962122311188646) (lf 3342709)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 132507057856689) (lf 11677319203)))) (node (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (lf 8633859947400709554314) (lf 12322848423588720623630) (lf 66528306159701)) (node (node (lf 113811198697607) (lf 14362124374) (lf 113811198697607) (lf 113811198697607)) (lf 32439284424723) (lf 16443482325) (lf 3490073)) (node (lf 50031738724379) (lf 1531963) (lf 1135028616763637916) (lf 3424599)) (node (lf 1482925) (lf 118211393151111) (lf 8855486620552901755048) (lf 102264245534736))) (node (node (node (lf 1138699) (lf 128654538260526) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 7583965261) (lf 66528306077753)) (node (node (lf 5570256915) (lf 15435874405) (lf 5570256915) (lf 5570256915)) (lf 3825639475) (lf 5973401685) (lf 3359023)) (node (lf 1286173) (lf 4094074909) (lf 1585317652275527712) (lf 3342691)) (node (lf 127005338443943) (lf 13490512009) (lf 15772246187) (lf 102264782405656))) (node (node (node (lf 7453250302387237781643) (lf 136351656640566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96218744414351) (lf 63227757764691) (lf 2072763)) (node (node (lf 117110136316053) (lf 131957099724906) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 136903762026649) (lf 3326265)) (node (lf 1318945) (lf 175925887434800) (lf 1908965) (lf 3375473)) (node (lf 7046832169) (lf 120410416455883) (lf 8855504637150434525356) (lf 102265050841116))) (node (node (node (lf 9961448974183116652550) (lf 1876035) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 7583703057) (lf 1089990970954113170) (lf 3187075)) (node (lf 1499271) (lf 66524279136281) (lf 14698504347) (lf 3195205)) (node (lf 319523) (lf 125358554317000) (lf 1908841) (lf 3449251)) (node (lf 58827831877675) (lf 7315628109) (lf 132506990739632) (lf 12482723875)))) (node (node (node (node (lf 4764852231) (lf 16644333688) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 114912858267791) (lf 139104933028083)) (node (node (lf 82209907429036952849072136) (lf 131955757547606) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 92484965266054652776169490) (lf 1761367) (lf 3490077)) (node (lf 10537361555) (lf 1414163272303001642) (lf 778319) (lf 3359067)) (node (lf 1368103) (lf 1035941177416278150) (lf 59930565173323) (lf 15369109520))) (node (node (node (lf 2885902347) (lf 16912859182) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 7583965201) (lf 1693419988130267192)) (node (node (lf 12013707411) (lf 16108003440) (lf 12013707411) (lf 12013707411)) (lf 3825639445) (lf 66526426882073) (lf 3522863)) (node (lf 121506572230805) (lf 103916399599773) (lf 106994141352965631956762658) (lf 3211625)) (node (lf 127005875364007) (lf 15638143177) (lf 62129722712109) (lf 119856968712216))) (node (node (node (lf 95118293049483) (lf 117660227125306) (lf 95118293049483) (lf 95118293049483)) (lf 96768768655502) (lf 50033618214931) (lf 1925339)) (node (node (lf 1253523) (lf 133057014022256) (lf 1253523) (lf 1253523)) (lf 170428060852262) (lf 1117012018828214424) (lf 3473723)) (node (lf 2214830097) (lf 581699) (lf 57731273482311) (lf 3539313)) (node (lf 11342766217) (lf 120410416439435) (lf 62129722695729) (lf 10469810204))) (node (node (node (lf 113809185431691) (lf 2064451) (lf 113809185431691) (lf 113809185431691)) (lf 97318524493969) (lf 7852433491) (lf 3350935)) (node (lf 963870386017157254) (lf 8120639529) (lf 6241869901) (lf 3342661)) (node (lf 1368227) (lf 56630687899719) (lf 66527500755017) (lf 3359103)) (node (lf 58827831861259) (lf 15906480331) (lf 1990771) (lf 14362001443))))) (node (node (node (node (node (lf 155655) (lf 1335397) (lf 155655) (lf 155655)) (lf 96218878664843) (lf 15906611405) (lf 1666395641519685682)) (node (node (lf 13892722831) (lf 126457662455886) (lf 13892722831) (lf 13892722831)) (lf 797232803100295312) (lf 14564368595) (lf 3383707)) (node (lf 10330573028833030774792) (lf 136901614297241) (lf 121510733455517) (lf 3293515)) (node (lf 10773348927599370633250) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3506559))) (node (node (node (lf 13355835527) (lf 11677491246) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 113813011087502) (lf 139104933028021)) (node (node (lf 7674566190327676371080) (lf 15369715802) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102816485367955) (lf 1540282755446358086) (lf 3260709)) (node (lf 120407060603019) (lf 12685107371) (lf 6241853473) (lf 3375457)) (node (lf 56628540203047) (lf 7047028807) (lf 1630362445917274154) (lf 136349106503696))) (node (node (node (lf 13624254603) (lf 119858981978166) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 132505178595473) (lf 136905574121688)) (node (node (lf 12013756563) (lf 2064485) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 8120901657) (lf 3408183)) (node (lf 8117414157133615939724) (lf 1135011022429913260) (lf 1089999767986790562) (lf 3457387)) (node (lf 8486322021408760414342) (lf 58829979623499) (lf 132507057873069) (lf 131951596797976))) (node (node (node (lf 918828891648401546) (lf 128655343566906) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288719377) (lf 133605092925651) (lf 16980549853)) (node (node (lf 1761433) (lf 16913465464) (lf 1761433) (lf 1761433)) (lf 101167352135846) (lf 50033349713947) (lf 3375425)) (node (lf 270353) (lf 11953940565911115726914) (lf 128108608413863) (lf 3178869)) (node (lf 12416524425) (lf 1679437) (lf 1657386792527724592) (lf 133051376877596)))) (node (node (node (node (lf 1335431) (lf 15704342563) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 44535523139599) (lf 16309313715)) (node (node (lf 113811198697611) (lf 136353267253326) (lf 113811198697611) (lf 113811198697611)) (lf 63225610018867) (lf 14832836821) (lf 3490065)) (node (lf 7969822190145161560200) (lf 1116994424628740248) (lf 139103053652125) (lf 3162451)) (node (lf 1417385) (lf 113812943986823) (lf 136904835915945) (lf 10939924496))) (node (node (node (lf 92918464454791) (lf 11677769774) (lf 92918464454791) (lf 92918464454791)) (lf 15906218155) (lf 7583965263) (lf 9298262528114529304756)) (node (node (lf 1204243) (lf 133055537627226) (lf 1204243) (lf 1204243)) (lf 8929061900174174208146) (lf 14430134471) (lf 3211559)) (node (lf 14698111115) (lf 4094124085) (lf 1585318752055656480) (lf 3539297)) (node (lf 88859811084653856798556166) (lf 14027399367) (lf 15906726059) (lf 10939990040))) (node (node (node (lf 11476885643) (lf 128655075131446) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 1080978823225868432) (lf 2072819)) (node (node (lf 117108525670547) (lf 133056342933606) (lf 117108525670547) (lf 117108525670547)) (lf 16443187381) (lf 136903762043081) (lf 3522871)) (node (lf 1319055) (lf 4094107681) (lf 893029) (lf 3309933)) (node (lf 3825541159) (lf 58829979607051) (lf 132507057627309) (lf 10940022812))) (node (node (node (lf 43433863553039) (lf 16912957498) (lf 43433863553039) (lf 43433863553039)) (lf 7583703085) (lf 981902380739747986) (lf 1139544861982818492)) (node (lf 1499283) (lf 3825655833) (lf 12765570287405265141786) (lf 3522881)) (node (lf 88521223381137) (lf 1745101) (lf 1044962122311188646) (lf 3252619)) (node (lf 1400875) (lf 6241787981) (lf 132507057660081) (lf 11678277678)))) (node (node (node (node (lf 89070240874630) (lf 16241279011) (lf 89070240874630) (lf 89070240874630)) (lf 8633913990596238000266) (lf 12322848423588720590862) (lf 66528306159669)) (node (node (lf 13892968591) (lf 15369683030) (lf 13892968591) (lf 13892968591)) (lf 63225878470707) (lf 14832803989) (lf 3522841)) (node (lf 50031738707987) (lf 33539064487979) (lf 1135028616360984732) (lf 3490135)) (node (lf 1876141) (lf 127007486173319) (lf 9150634525732254580904) (lf 113259361976336))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 5436448785) (lf 66528305946681)) (node (node (lf 5570453523) (lf 15436914790) (lf 5570453523) (lf 5570453523)) (lf 4094074931) (lf 5973401673) (lf 3440943)) (node (lf 51131384569877) (lf 4094009373) (lf 1859683) (lf 3424615)) (node (lf 100616656707719) (lf 14564335817) (lf 1062978719843958954) (lf 10201096216))) (node (node (node (lf 86321394720907) (lf 16912924726) (lf 86321394720907) (lf 86321394720907)) (lf 96768768688294) (lf 63228026200147) (lf 1990891)) (node (node (lf 117110136348821) (lf 133056611369066) (lf 117110136348821) (lf 117110136348821)) (lf 31339772796967) (lf 136903761928345) (lf 3359035)) (node (lf 2214830105) (lf 175925887434784) (lf 1941733) (lf 3457393)) (node (lf 7046897705) (lf 129206509478091) (lf 9298226494919463764140) (lf 113260167282716))) (node (node (node (lf 9961593089371192508422) (lf 16107044931) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 91882494582086001678942224) (lf 1744981) (lf 3195139)) (node (lf 1761415) (lf 3825639449) (lf 990912328639266970) (lf 3227973)) (node (lf 352291) (lf 1630279) (lf 66528037642343) (lf 3187075)) (node (lf 32438747488267) (lf 6241755149) (lf 132506990543024) (lf 12483584058)))) (node (node (node (node (lf 4765048839) (lf 2064419) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 113813078204559) (lf 136905641320661)) (node (node (lf 82209907429036952849055752) (lf 133055269191766) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 92487031301390908245950482) (lf 48934106587207) (lf 3522845)) (node (lf 10537361547) (lf 1414163272303001626) (lf 6376087639) (lf 3391835)) (node (lf 30239724216359) (lf 1035945575462789254) (lf 59930565173291) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 132505178595533) (lf 1693419988130136120)) (node (node (lf 14161191059) (lf 16241279077) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 8120901717) (lf 3211569)) (node (lf 121506840682637) (lf 139100906021037) (lf 106994141370980030466244642) (lf 3309929)) (node (lf 127005338427527) (lf 15638012041) (lf 13429720636300764741676) (lf 10201374744))) (node (node (node (lf 95118293082253) (lf 119859250413626) (lf 95118293082253) (lf 95118293082253)) (lf 96218677297294) (lf 63227757748243) (lf 1925307)) (node (node (lf 12282175635) (lf 136355548954736) (lf 12282175635) (lf 12282175635)) (lf 170427993702438) (lf 1794139) (lf 3506491)) (node (lf 270365) (lf 614467) (lf 1612345848116297798) (lf 3391859)) (node (lf 15637749927) (lf 129206509461643) (lf 62129722499121) (lf 15369207836))) (node (node (node (lf 9731956871) (lf 117661569302606) (lf 9731956871) (lf 9731956871)) (lf 132503030849705) (lf 6241853525) (lf 3449251)) (node (lf 1253401) (lf 8120639513) (lf 6241869853) (lf 3162439)) (node (lf 1400995) (lf 56630687948871) (lf 66527500754985) (lf 3383707)) (node (lf 90067113590792198824411146) (lf 13758980237) (lf 64329148555347) (lf 14362632278))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1876131) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361732267) (lf 8707854109071898132620) (lf 1666395090623021106)) (node (node (lf 113811198713999) (lf 128656685744206) (lf 113811198713999) (lf 113811198713999)) (lf 1080961228892078224) (lf 14832804051) (lf 3211535)) (node (lf 10805780629) (lf 136901614280857) (lf 121510733389981) (lf 3359055)) (node (lf 1384611) (lf 98531217821732469624815622) (lf 132506789404873) (lf 3539327))) (node (node (node (lf 1368199) (lf 113261375242286) (lf 1368199) (lf 1368199)) (lf 7315365933) (lf 1712209) (lf 136905641074869)) (node (node (lf 7674638247921714299016) (lf 126458467762266) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816619585683) (lf 119311441748167) (lf 3309861)) (node (lf 12550627475) (lf 12550824107) (lf 6241787937) (lf 3440993)) (node (lf 56628003266567) (lf 5973352521) (lf 1630361895557480490) (lf 16912613392))) (node (node (node (lf 10403045515) (lf 12214640694) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 1220629) (lf 2064613) (lf 1220629) (lf 1220629)) (lf 16443154611) (lf 103972048106303450790821912) (lf 3424567)) (node (lf 8117414155484147122316) (lf 1135011022429913244) (lf 1876069) (lf 3539307)) (node (lf 8486322024707295297670) (lf 58829979639883) (lf 139104127639757) (lf 133051108442136))) (node (node (node (lf 918828892453732493) (lf 131953878499386) (lf 918828892453732493) (lf 918828892453732493)) (lf 7583703087) (lf 133605361361107) (lf 16980484317)) (node (lf 12282175623) (lf 1515577) (lf 12765570287955625001034) (lf 3440961)) (node (lf 10805813401) (lf 1679561) (lf 127558852821190) (lf 3277173)) (node (lf 15637881001) (lf 5436448843) (lf 1657386792259289136) (lf 136349911810076)))) (node (node (node (node (lf 1204363) (lf 15704809578) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 44535523106831) (lf 1099011914909499570)) (node (node (lf 11745222791) (lf 16913121358) (lf 11745222791) (lf 11745222791)) (lf 63225878454323) (lf 16443449557) (lf 3277077)) (node (lf 1269787) (lf 1116994424628641944) (lf 1135028616763703500) (lf 3359063)) (node (lf 1482921) (lf 127008023060679) (lf 136905372803273) (lf 95667175669776))) (node (node (node (lf 92919001391241) (lf 15369355310) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 5436465169) (lf 2039929)) (node (node (lf 5570207763) (lf 136354072559706) (lf 5570207763) (lf 5570207763)) (lf 8929061901273685835922) (lf 118761685926086) (lf 3162411)) (node (lf 14698373275) (lf 4094124077) (lf 1585318752055590944) (lf 3162467)) (node (lf 88859811120682653817520134) (lf 14564270279) (lf 130307900137643) (lf 95667712540696))) (node (node (node (lf 13624369291) (lf 131953610063926) (lf 13624369291) (lf 13624369291)) (lf 97318524510351) (lf 1728595) (lf 2072811)) (node (node (lf 99516339658901) (lf 136354877866086) (lf 99516339658901) (lf 99516339658901)) (lf 16443220149) (lf 119311441666201) (lf 3211577)) (node (lf 1269903) (lf 4094042145) (lf 958565) (lf 3342701)) (node (lf 7046766631) (lf 99739700883462732043010058) (lf 139104127393965) (lf 95667980976156))) (node (node (node (lf 43433863536651) (lf 14362001475) (lf 43433863536651) (lf 43433863536651)) (lf 3288670225) (lf 1089988771796639890) (lf 3129438)) (node (lf 1761427) (lf 8120639543) (lf 14698569931) (lf 3547567)) (node (lf 88521156264080) (lf 1876173) (lf 127558852591782) (lf 3375481)) (node (lf 32438747504683) (lf 7315529805) (lf 132506789224625) (lf 12214255651)))) (node (node (node (node (lf 1105927) (lf 16241680498) (lf 1105927) (lf 1105927)) (lf 8633913991695749628042) (lf 12322848423038629232654) (lf 13724904574675183108148)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 16443416725) (lf 3162395)) (node (lf 50031738707979) (lf 33539064422427) (lf 778331) (lf 3539287)) (node (lf 1876149) (lf 127008023044231) (lf 9150666052578913616040) (lf 117657408552976))) (node (node (node (lf 2885804043) (lf 133052584837166) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 7583965257) (lf 66527500640313)) (node (node (lf 1220755) (lf 15705350250) (lf 1220755) (lf 1220755)) (lf 7852171315) (lf 8120901719) (lf 3457327)) (node (lf 85837127663781805736280084) (lf 11658617006051033448476) (lf 63229100089443) (lf 3457383)) (node (lf 127005875314855) (lf 15638077641) (lf 1941613) (lf 113259898847256))) (node (node (node (lf 95117487743115) (lf 12482797626) (lf 95117487743115) (lf 95117487743115)) (lf 792729753094504590) (lf 63227623530515) (lf 1990875)) (node (node (lf 954848893111279762) (lf 136355146301546) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146674501828646) (lf 1117012018962530504) (lf 3391803)) (node (lf 2214830105) (lf 175925887369248) (lf 2007269) (lf 3482023)) (node (lf 11879653543) (lf 113813212455051) (lf 1974385) (lf 117658213859356))) (node (node (node (lf 9731956875) (lf 16241279043) (lf 9731956875) (lf 9731956875)) (lf 97318524526737) (lf 5973385299) (lf 3293443)) (node (lf 1761463) (lf 8120639541) (lf 1810525) (lf 3260741)) (node (lf 417827) (lf 47834058006599) (lf 62129454243913) (lf 3219847)) (node (lf 58827831894059) (lf 14027432139) (lf 132506722107568) (lf 13825064995)))) (node (node (node (node (lf 13355786375) (lf 2064547) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 114363102478534) (lf 136905641320629)) (node (node (lf 114910844559501) (lf 136353804124246) (lf 114910844559501) (lf 114910844559501)) (lf 102816619602099) (lf 12617996333166656897094) (lf 3178789)) (node (lf 12550643867) (lf 1414163272302936090) (lf 6376087631) (lf 3490139)) (node (lf 56628003282983) (lf 1646665) (lf 58830516477995) (lf 128652524994576))) (node (node (node (lf 9597722763) (lf 12214362166) (lf 9597722763) (lf 9597722763)) (lf 26941189349415) (lf 114912858316945) (lf 1693419987324829752)) (node (node (lf 1269907) (lf 16242221170) (lf 1269907) (lf 1269907)) (lf 7852236853) (lf 5973385241) (lf 3162419)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 133606435250403) (lf 3342697)) (node (lf 127005875298439) (lf 1663051) (lf 13429734148748914294828) (lf 15369175064))) (node (node (node (lf 112710479126669) (lf 12483076154) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 63228026183699) (lf 1794235)) (node (node (lf 14429659283) (lf 16913399920) (lf 14429659283) (lf 14429659283)) (lf 12416639155) (lf 51133398278219) (lf 3522875)) (node (lf 2214797329) (lf 680003) (lf 1612345848116297766) (lf 3424627)) (node (lf 12416589993) (lf 1053962173398221003) (lf 62129454063665) (lf 126454307012636))) (node (node (node (lf 96216999387271) (lf 119860592590926) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849681) (lf 7852466261) (lf 3482023)) (node (lf 48932092846101) (lf 94300641405253634983526424) (lf 6241820701) (lf 3211591)) (node (lf 1466531) (lf 47834057990151) (lf 108807456308923179341512744) (lf 3408255)) (node (lf 90068884478223274941366282) (lf 14832771277) (lf 64329148424243) (lf 14630469667))))) (node (node (node (node (node (lf 1138823) (lf 15435874339) (lf 1138823) (lf 1138823)) (lf 102815948431499) (lf 1695823) (lf 134706483716307)) (node (node (lf 11745222795) (lf 131955220676686) (lf 11745222795) (lf 11745222795)) (lf 1466419) (lf 16443416787) (lf 3293455)) (node (lf 12416458905) (lf 136901614182553) (lf 139103053766813) (lf 3457359)) (node (lf 1417379) (lf 118211393167559) (lf 132506789404841) (lf 83572547584016))) (node (node (node (lf 1630343) (lf 117659421818926) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 5436465229) (lf 9298276040563618513108)) (node (node (lf 7674638256168252850316) (lf 128657491050586) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213631667) (lf 14564384979) (lf 3326245)) (node (lf 14698111123) (lf 846779546229620890) (lf 5973352481) (lf 3490145)) (node (lf 56628540137479) (lf 7047094345) (lf 15906726115) (lf 85772107743256))) (node (node (node (lf 11476787339) (lf 15369420854) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 132505178546321) (lf 136905573990584)) (node (node (lf 10182981059645284720658) (lf 128658296356966) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12685090997) (lf 136903762043093) (lf 3473719)) (node (lf 8117414157133615890572) (lf 1135011022429847708) (lf 827491) (lf 3178861)) (node (lf 1384489) (lf 50033081278475) (lf 139104396091597) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 133053390143546) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 120410953375891) (lf 16980484285)) (node (lf 14429659271) (lf 3825655861) (lf 12765570287955625000986) (lf 3473729)) (node (lf 10805813393) (lf 1745097) (lf 127558852821158) (lf 3309941)) (node (lf 15637749897) (lf 6241755211) (lf 132507057856721) (lf 16912711708)))) (node (node (node (node (lf 1335435) (lf 16107044899) (lf 1335435) (lf 1335435)) (lf 8633913991695816810658) (lf 12322848423588720623686) (lf 2007157)) (node (node (lf 13892706439) (lf 119861129461846) (lf 13892706439) (lf 13892706439)) (lf 63225475784723) (lf 14564368533) (lf 3375385)) (node (lf 32437539397651) (lf 1116994424494424216) (lf 1135028616763703452) (lf 3408215)) (node (lf 1876137) (lf 127008023109831) (lf 136905372803241) (lf 100065222246416))) (node (node (node (lf 900812294652502150) (lf 126455514972206) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 62127843434513) (lf 66528306077785)) (node (node (lf 3422773267) (lf 16913219674) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 1777753) (lf 3244331)) (node (lf 8043618171440365453450) (lf 4094124061) (lf 1585318751787155488) (lf 3309923)) (node (lf 100617059377319) (lf 15638012103) (lf 15772442795) (lf 100065759117336))) (node (node (node (lf 13624500363) (lf 133053121708086) (lf 13624500363) (lf 13624500363)) (lf 97318524477583) (lf 50033618231379) (lf 2072795)) (node (node (lf 117108525703317) (lf 16913317990) (lf 117108525703317) (lf 117108525703317)) (lf 9002857885867424759956) (lf 136903762043033) (lf 3277113)) (node (lf 10738679950) (lf 3825606689) (lf 1876195) (lf 3285391)) (node (lf 3825606697) (lf 99740291233316286277107722) (lf 9298240007368016167084) (lf 100066027552796))) (node (node (node (lf 43433863536647) (lf 14630469699) (lf 43433863536647) (lf 43433863536647)) (lf 7583703081) (lf 1089990970819895442) (lf 3162371)) (node (lf 14429905043) (lf 66524279136297) (lf 120410684874907) (lf 3178821)) (node (lf 1335331) (lf 1876181) (lf 127008761233574) (lf 3424633)) (node (lf 58827026571307) (lf 5436448781) (lf 132506990739664) (lf 12215148598)))) (node (node (node (node (lf 2617368583) (lf 16643981347) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 114912858300615) (lf 13724918087123332661300)) (node (node (lf 26939175854089) (lf 128657222615126) (lf 26939175854089) (lf 26939175854089)) (lf 63225878437907) (lf 9003002018649834406036) (lf 3375389)) (node (lf 10404368996933625331722) (lf 32439015923739) (lf 778327) (lf 3211609)) (node (lf 1026919682631073954) (lf 963883583378350214) (lf 1925227) (lf 119856431841296))) (node (node (node (lf 5033287691) (lf 136351119769646) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 5436416017) (lf 1693419988130267224)) (node (node (lf 10403094675) (lf 16107044965) (lf 10403094675) (lf 10403094675)) (lf 4094107701) (lf 5973401625) (lf 3506479)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 100617059360903) (lf 14027399305) (lf 62129722712141) (lf 117657945423896))) (node (node (node (lf 112709673787531) (lf 113262180548666) (lf 112709673787531) (lf 112709673787531)) (lf 96768768688270) (lf 63228026216531) (lf 1990843)) (node (node (lf 954862087250813074) (lf 16913350762) (lf 954862087250813074) (lf 954862087250813074)) (lf 170428060852274) (lf 977398781112287384) (lf 3440955)) (node (lf 2214830097) (lf 175925618933792) (lf 1892455) (lf 3506545)) (node (lf 12416524455) (lf 129207314800843) (lf 62129722695761) (lf 119857237147676))) (node (node (node (lf 96216999387275) (lf 16643981379) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849709) (lf 6241820755) (lf 3326211)) (node (lf 14429905031) (lf 3825541145) (lf 6241869909) (lf 3293509)) (node (lf 811043) (lf 56630151028807) (lf 62129454243881) (lf 3416479)) (node (lf 58827026554891) (lf 14832738507) (lf 1085497268139327664) (lf 13825761358)))) (node (node (node (node (lf 1171591) (lf 100067235512366) (lf 1171591) (lf 1171591)) (lf 4094042157) (lf 114363102478478) (lf 134706483601589)) (node (node (lf 114910844690577) (lf 16913186902) (lf 114910844690577) (lf 114910844690577)) (lf 100617462112403) (lf 1540282755513507922) (lf 3195173)) (node (lf 14698127515) (lf 1414162721943142426) (lf 6376054863) (lf 3244381)) (node (lf 56628540153895) (lf 5436416071) (lf 1630362445917470794) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 113261912113206) (lf 10403029131) (lf 10403029131)) (lf 26941189349391) (lf 132505178595529) (lf 136905641238745)) (node (node (lf 1466515) (lf 16643981413) (lf 1466515) (lf 1466515)) (lf 12416622771) (lf 8120901705) (lf 3326259)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 1053968771944571042) (lf 3391851)) (node (lf 6715398561535624495238) (lf 50033081294923) (lf 139104396091627) (lf 126454038577176))) (node (node (node (lf 112711552966797) (lf 15369453626) (lf 112711552966797) (lf 112711552966797)) (lf 3288719405) (lf 102157552558725185994768402) (lf 1135040162709586106)) (node (node (lf 1253511) (lf 136355683172466) (lf 1253511) (lf 1253511)) (lf 12416639143) (lf 51133398278171) (lf 3277117)) (node (lf 2214797329) (lf 811075) (lf 1612345848116068390) (lf 3506547)) (node (lf 11879653513) (lf 1053955576194228362) (lf 1657386792527921232) (lf 128653330300956))) (node (node (node (lf 113809185431687) (lf 13825253454) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 5973385237) (lf 3514795)) (node (lf 48932092846089) (lf 136901614297269) (lf 6241755165) (lf 3342663)) (node (lf 1859747) (lf 56630151012359) (lf 108807751456828358694338600) (lf 3441023)) (node (lf 90068884532266470469812234) (lf 15906513101) (lf 1666395641519816786) (lf 14631067738))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e32472c54b0b75 0x103a473c27104ca 0x23ae21588e98a32 0x23b61ac835f0ab5) (w 0x23be0b881770ab9 0x107a478c3b306e1 0x1aca479c4230756 0x130c3df46b38ee2)) (q (w 0x23de3bd86e291eb 0x23e646d84c30f85 0x23ee042843d083d 0x2332375c6810dd5) (w 0x1dc43b748f591ea 0x18e4372c6e511fb 0x14f42b248ff86ae 0x133626683709203))) (q (q (w 0x1c92358c77b0d61 0x18ec297876f0ee2 0x240e2b986368edf 0x19b2482c7830cd9) (w 0x1db4483c6830ef2 0x242e3bd87229213 0x19b4391877b0ef1 0x1b4a487c52f121b)) (q (w 0x10e43cd46d38ef6 0x1c8435249119192 0xd8c489c1830dee 0x245e484863a922b) (w 0x158448cc67d0e69 0x247648489029237 0x108248fc1db0b29 0xfd44784921803e)))) (q (q (q (w 0x1dec3a849238842 0x15cc33685e50ef2 0x10f42208370924b 0x24a63b58748924f) (w 0x24ae0c185bb0d42 0xd8c2dd89290de5 0x1a2e394868a8b77 0x90a494c20b04b5)) (q (w 0x1ac43a8492d8346 0x24c61328356925f 0x24ce45484fb0fc1 0x24d633686810f09) (w 0x108249bc32f0fc1 0x57c297493986e6 0x24c12c493b8872 0x145428b888e927b))) (q (q (w 0x248e4918422927f 0x17924a0c1f50489 0xd5c29786358c6a 0x250e37187230ea2) (w 0x25163ca838f0f35 0x251e447838f1149 0xa6c34e87730d79 0xbb416a429b8306)) (q (w 0xebc2b185928d7b 0x10ec1ea841c9293 0x17d41ff85f09297 0xe6421d8370929b) (w 0x16fc2f7494f8756 0x254e0dc856692a3 0x209a4aac4cf0c91 0x38c420495781c6))))) (q (q (q (q (w 0x24c0a7495981c2 0x25763fd801292b7 0x1fbc4afc0870025 0x257c41c4961903e) (w 0x1ca4393495f903a 0x14b44b2c6e912c7 0x25a63aa870692cf 0x1adc384c7290e11)) (q (w 0x19ee33d86c492d7 0x1c8c38cc77b0e31 0x1b6e33f86da92db 0x1c724b7c7770da9) (w 0x1ffc00946db8db6 0x259e4b383548fff 0x4a4b8c81d0025 0x46408d87f38fe6))) (q (q (w 0x1a343a786a292e7 0x1072063c0c70306 0x1dfc336468d871e 0x24d649a86ca8eff) (w 0x21f2266c4c90999 0x1ad24bac8290126 0x1b9c12389778cfa 0x21ec044801292f3)) (q (w 0x25ee28c85170ff6 0xdc4402c8050025 0x25fe28a88a292fb 0x1b024c0c515115d) (w 0x261637189838ef6 0x19fc364498785b2 0x1c463b887108cff 0x4a4c4c77b0e19)))) (q (q (q (w 0x1d543c0498b8fde 0x1ad633686b5131b 0x1a0435c498f848e 0x2104176889c8d73) (w 0x210425a88509323 0x26564c487229327 0x1a7a386c8f70e19 0x1b360c186cd0eea)) (q (w 0x4a44cbc089029d 0x266e04982569333 0x65a4cec1290025 0xd8a4cfc8930ff6) (w 0x20740cb49a18dde 0x19e4353481d918a 0xae448946798306 0x21c0a746a786c6))) (q (q (w 0x268e30c86469227 0x108a3fdc7fb1339 0x14543ff499d8956 0x269e3588722934b) (w 0x26a63f780d90025 0x1ffa4d5c96506a9 0x26b60968129024a 0x1c16391877b0e09)) (q (w 0x1c3c38dc7770e35 0x1dee30c86428e1f 0x191a359c6b30d89 0x6e42b646c585ca) (w 0x26c60dc825a935f 0x108420f839b009e 0x115c45249b38116 0x1f9a4dbc8cb136b)))))) (q (q (q (q (q (w 0x23dc3bc49b9865e 0x1f7247bc66d06aa 0x219a4ddc861065e 0x96a4dec7e3065e) (w 0x1b3417e49bf8412 0x1fac00946cd917e 0x1fde3fb80129383 0x5124e1c20904ad)) (q (w 0x7024e2c50b0682 0xed42c941c182f2 0x1e0a4e3c5f30be2 0x155432247838e52) (w 0xee42fa49c98aa2 0xfd422549cb8766 0x273621084230766 0x20da33ec67d0ea5))) (q (q (w 0x112a3a9c827096a 0x10824e7c36706d6 0x7d418e49d18726 0xc340c6830a93a7) (w 0xc3613183568617 0x25e6131897906ad 0x1d72497c92f0bc1 0xfd41f0475d8ee2)) (q (w 0x275e210842313ab 0x1e5a4ecc1dd0505 0x25d404181a312f2 0x19c28c851510fa) (w 0x25e6047801292eb 0x4a4edc76d0c79 0x174a4eec0f301da 0x1b8c1a949df8aa6)))) (q (q (q (w 0x278e3b9866e93c3 0x27960c180050d3a 0x18ea4f3c1ef03ee 0x130c31d49e98c22) (w 0x1d6e3bb875a93d7 0x23524f6c1f50491 0x19bc00249ef85da 0xeac1cd466f8ce2)) (q (w 0x14c626185308ce3 0x107a4f8c0270841 0x84a338c4230ce2 0xbb43e349f3844e) (w 0x7d441b49f585d6 0xbb440f49f790d2 0x27ee28c888893f3 0x21f24fec519107d))) (q (q (w 0xdc24ffc5150a32 0x68c1244a01887e 0x1a0634086dc9407 0x158236ec2f113d5) (w 0x153c2a049eb8346 0xed4224454182fe 0x21ea502c5f10be6 0x24fc1eb8a078a2e)) (q (w 0xbb41ab4a098a32 0x276e2b989da9417 0x281a506c2930c09 0x24bc1224a078a32) (w 0x283e2468628925f 0x28461a9898505ad 0x1b643a1c7550e85 0x8b412b46d98b4a))))) (q (q (q (q (w 0x75412b4a138452 0x285e149831a942b 0x1cfa50cc1f50b45 0x1b0e361873f8eee) (w 0x5b250dc5190fed 0x121c2364a1d8886 0x288621f8420943f 0x16922f5c5eb0ba1)) (q (w 0x1a0418c4a238a6a 0x289e2c285ee944b 0x1fbc4fe808912f1 0x25e628a885a8fdf) (w 0x229a4fec5151149 0x1dcc3854a298a2a 0x28ae2b8855a8e17 0x2702380c7730e01))) (q (q (w 0x962516c08f0126 0x98c3cf4a2f84ba 0x8ec1328a319066 0x28c64738a309467) (w 0x1cca51ac19905b1 0xe3c21147338ee2 0x28de022841e8ee3 0x107a51cc04b029d)) (q (w 0x6441424a3b8126 0x17cc0f08592947b 0x62c1874a3f8bde 0x290e04784229483) (w 0x18aa522c48506e1 0x291e32186490596 0x19224cec99d09e5 0x292e1728a498ae2)))) (q (q (q (w 0x190c32381e50b21 0x7740f08648949b 0x96412d8203050a 0x2946106825a949f) (w 0x108a529c7430b45 0x1eac0094a558126 0x144f186ee8f57 0xa444f246ef86c6)) (q (w 0x61400949e38512 0x190c2aa8a46830b 0x296603a814e94af 0x296e44781110fa9) (w 0xa4c46581a31069 0x1a0c36082d705b2 0x14fa341c3570dc6 0xeb41cb453f8a9e))) (q (q (w 0x26ae4d5852a8d83 0x143e287836b0a21 0x1d5a288c4390a5d 0x79432347578e52) (w 0x26141ab4a5d8c86 0x2434295498585ae 0x298638d877c94bf 0x1bba531c66d09ca)) (q (w 0x15b2532c3bf078e 0x174a533c3b50756 0xc5c30245d38806 0x12a424b4a698b4a) (w 0xec40174a6b8956 0x78e0f183b1803a 0x14ba536c5830be9 0x1bba537c4a1132a))))))) (q (q (q (q (q (q (w 0x17d2538c459089e 0xd5c31e825d0ae2 0x8c42e94a7385f6 0x65a53ac5f50bde) (w 0x6ec0d880130406 0x17c42e5837094ef 0x285412d4a799396 0x28de0268a36942b)) (q (w 0x14aa3bec77d0cd9 0x1c9a4b6c4e712da 0x47c0a747278eae 0x24d649a82d68eaf) (w 0x19b233fc67f0e25 0x1c1c3aa87818f02 0x1d5621585de8e0f 0x29ee0da85870acd))) (q (q (w 0x70253ec4290a5d 0x1e0c3894a7f83aa 0xcf43e647838cda 0x1df219ec4fb1072) (w 0x1be41b147778eee 0x19b44c687348df3 0x1cd641985730ab6 0x108a4c6c0e90f59)) (q (w 0x179c3214a818112 0x2a160b08a6e9507 0x1de63bc890b0a51 0x1e12389c7290e25) (w 0x242e336831f0d02 0x1b2a543c151029d 0x9c25646cb8dda 0x2a2e0b08a5e9513)))) (q (q (q (w 0x2a3620f80230839 0x12b2547c6cb05b5 0x1e32548ca890732 0x2a341cd4a938106) (w 0x10ac2f14a8d883a 0xb8c01281c0952b 0x2a660a087cc952f 0x192254dc5730ab5)) (q (w 0x2a762c5856703ae 0x162c54fc1b50acd 0x1bce37983629543 0x2a8e2b38029072d) (w 0xe4c2b74aa58aca 0x159448f856e954f 0x1b563bb86d4923f 0x160c3214777863a))) (q (q (w 0x1fae3f589dc9553 0x2a324eec64b1071 0x76c2c84aab87a6 0x12b407484d8955b) (w 0x1bde37b8362955f 0x1eb2558c2230b75 0x1602559c4cf1516 0x2ad62ad8561039a)) (q (w 0x19b2549c1631525 0x12644ab47798ef2 0x1c76394871c956f 0x20ba55cc91d1065) (w 0x2ae441747358e6a 0x2aee06784969573 0x263236ac6d50635 0x14b24c6c9f905f6))))) (q (q (q (q (w 0x298427349f9921a 0xdec2074a618cda 0x2afe1bd88ea957b 0x17ba560c38f0959) (w 0xbac1ab4ac38b06 0x14fe0bf853e958b 0x6fa155c17d0555 0x5e40e241bf82f2)) (q (w 0x189e2aa8626838b 0x18aa314c5550c51 0x5fc2a1462b8aaa 0xaa60be82a88a87) (w 0x84a107c17b041d 0x5ec108421382f6 0x70e0bc81c28423 0x2522156c17d0559))) (q (q (w 0x5ec10a49498aa2 0x17462a985d0842b 0x16522c8c5510b21 0x154c2e745958aa2) (w 0x164e2a885928b9f 0x283a516c0891459 0x5ec4f94a0f8aaa 0x7f60b981fc93e7)) (q (w 0x18522bec5490af9 0xd641c246158a9a 0xf3e1ad83ce870b 0x7fa1e6c35b0799) (w 0x15242bf41ff82e6 0x16062a485808aff 0xa6230bc54d0c2d 0x5c40d4429982ea)))) (q (q (q (w 0x16f62a585bc8353 0x7ea22fc35d08bd 0x5c40d641fb82e6 0x6ae0b881aa835b) (w 0x14e21c1c3590705 0x5dc29b453982ee 0x14ee0bb853a8a6f 0x17aa4e2c05f1389)) (q (w 0x21c52845eb8aa6 0xa6e0ba829a94a3 0x29da366c8170d99 0x5cc4f34a7782f6) (w 0x29be28b8a6e93cf 0x29c21adc35b14c9 0x14544b64a6586ba 0x29c625b8a8492db))) (q (q (w 0x12527c087149d 0x19dc00246758cea 0x1633980048cef 0x60a339c69d0305) (w 0x1a840c1469d8d3e 0x1a8635181828d3f 0xd8a0c1c6a50305 0x1bd41b146a38de2)) (q (w 0x19b63c2866c86c7 0x1a62348c7290d21 0x1bb434946998e52 0x1a6e376869a8d27) (w 0x1bea352c7730e59 0x1dcc34a46ed8ee6 0x1aa63b986a88d2b 0x12356c7730d59)))))) (q (q (q (q (q (w 0x1dd434e40058eea 0x1a8e3ba86a28d3b 0x1bca34fc76b0d3d 0x1d3c35046f18ed6) (w 0xd8e3a783628d43 0x1c0a343c7210d0d 0x1c8433a46f38e42 0x1bd639086f68ceb)) (q (w 0x1afa344c6e10d11 0x1b8436846bf8dc2 0x19de37086768da3 0x4a0bcc1790025) (w 0x5fc00941898312 0x5be0b7801282ff 0x4a0bdc17b0025 0x61c009417d82fa))) (q (q (w 0x1b864018012830f 0x4a37bc8090025 0x204400946fb902a 0x1c863e580128e07) (w 0x4a394c8190025 0x1e2c009472d901a 0x2e00581968027 0x65a007c00f032d)) (q (w 0xd7c29c40118022 0x14de1af8536832f 0x65a29cc35f0a75 0x151c29b41978a8e) (w 0x14e62a385388a6f 0x252229dc54f0a85 0xffc2f5454383b6 0x1d3e00389b28bd7)))) (q (q (q (w 0x2af23b5c3730839 0x164c2fa4773878a 0x28fc4ef82310316 0x3c005817c8eeb) (w 0x1e2e19783528f0b 0x15e62bc857b1229 0x28fa3e5c9070dc5 0x1241f048038b8e)) (q (w 0x2036210841d1013 0x17bc2fa823113bd 0x205630d8aa89023 0x20661be83750ddd) (w 0x11aa4a4c7cb06ad 0x1c1c20849b38182 0x2a160e886788e0f 0x1b961ab86e50c79))) (q (q (w 0x3c008800b1381 0x2b1e0ea82e2957b 0xd4a564c373081d 0xe6c21047cb8f96) (w 0xf84565c049000e 0xca447b4acd951a 0x137456484ac959f 0x840bc4ad1889a)) (q (w 0x2b5630785fe95a7 0x15f256bc6f50e75 0x270256cc69d0e72 0xbec48b4adb8092) (w 0x2b7e086814095bb 0x298a570c5831549 0xef45314ae3878a 0x167c10e85bc94c7))))) (q (q (q (q (w 0x20b455e4ae58b4a 0x2b9e0ad89aa957b 0x2ba63bf8711093d 0x23ac575c0190709) (w 0x1de2576c42b0822 0x74c2be47798856 0x14d42fd89170c6e 0x1d24572877f11fa)) (q (w 0x114c35186f10e72 0x1df439f83c515c6 0x2bc607187ac95df 0x2bd62958af382c2) (w 0x20c41e285350b3d 0x1bfa57bc5b50b7e 0x117401980190cee 0x13a4475841115da))) (q (q (w 0x2bc237fc42b09ca 0x142c1b84af18986 0x15642ef4af98a12 0x1d442cf8aed11d6) (w 0x2414483873f0e12 0x19e43a645598efa 0x2ba622b8ae895f7 0x1bba534ca6909d5)) (q (w 0x7e4534845308ba 0xddc2ef85a50b6e 0x247c41785730a6a 0x23ac20883730032) (w 0x20ac41688330856 0xf1441b87e91046 0x50c01e89c095fb 0x1f340658a89029e)))) (q (q (q (w 0x4340888497104e 0x2b8c274844d08ae 0x2a263be871b078a 0x104420786fd15d5) (w 0x2bfe25f85210d46 0x10942b381d50be9 0xdcc55e840f0b0e 0x2c0624b84ad01a6)) (q (w 0x11342448adf09d5 0x209c3a98ae895bf 0x13ec3e68adf1602 0x2bdc1b8882f1512) (w 0x199c33285c70b92 0x2bf41e2882d0cc2 0x241438487810cfa 0x1d743be871b0e7e))) (q (q (w 0x14ec32888210efe 0x192c41a864d1062 0x2bd426187ac9513 0x2b8c22b882712ae) (w 0x29a257ac90512c6 0x148457f8ad10a6a 0x126427b84f9078a 0x2bde4c6863c95a3)) (q (w 0x103c21285ef0ae2 0x1eb2580c4ad06e6 0x255c581c35302c2 0x126456f8329131a) (w 0x2636060846e92af 0x20ac5688b0112ae 0x19b437583c51046 0x1c6c3bf88fd0eba)))))))) (q (q (q (q (q (q (q (w 0x2414384877d0e7e 0x2bd427d87cd09ea 0x127a4abc829106a 0x209c3a98adf88ae) (w 0x2bf4544895695eb 0x241438487810cfa 0x2bd429d875d0e7e 0x1dfc388877d0e36)) (q (w 0x20843268831106e 0x20a432588350ca2 0x4340888a9892af 0x13ac2fd8adc9513) (w 0x133424787ad1512 0x19942e3859f06e2 0x20c441685b50cce 0x1c6c32888210c9a))) (q (q (w 0x192c41a877d0e7e 0x109c57745fb895e 0xd4a544c5290852 0x2b7617d8a9982c2) (w 0x132433587ad0652 0x2adc26c44c9891a 0x17ec54484f50992 0x175457a8957095e)) (q (w 0x1c244b1867d15fa 0x1c443ae871b0e7e 0x1df448287810dd6 0x20841e2866d0efe) (w 0x194441a88310a76 0x20ac41c864b0c9a 0x20a441288371046 0x17ee26d84070993)))) (q (q (q (w 0x1eb40b588e71285 0x14bc27d84c30f9a 0x12b24abc1510a5a 0x2bd61b98aef889a) (w 0x1d4a57ec8eb09ca 0x20dc3bc8b0195e2 0x2c1e3268830960b 0x11745344b099072)) (q (w 0x169401a81fb0cee 0x2bfc2dc837f0a6a 0xf142ac88eb0822 0x1c243f484b51612) (w 0x1cfc3bf875d0e3a 0x1a8c37e86f90efa 0x20ac27c86f10d5e 0x255c2fd839d1046))) (q (q (w 0x10ac483890512c6 0x7ee58284f7106e 0x179430981c90305 0x15cc29a89030aba) (w 0x10ac2ac8aed0b72 0x19f43bf88fd0e66 0x2c241e28adf0f02 0x1a8c37a86fd03f6)) (q (w 0xe7458284f909ee 0x1c4c4b189570bf6 0x10ac48289070e12 0x20dc3f488231056) (w 0x15664c684ac83f7 0x15922fdcb01106d 0x26361c689578b0a 0x20c2576c64d1071))))) (q (q (q (q (w 0x258c2fd8aed1512 0x20dc411882b120a 0x3a40df45fb83f6 0x20c456888209513) (w 0x1d7439f864d0ca2 0x1dfc3be87090e3a 0x20dc411882b120a 0x1d4c25785fb1072)) (q (w 0x5ac53987ac95a3 0x14bc212842d0f1a 0x29ca264c4c902a2 0x1eb40b0852f084a) (w 0x20dc4828963156e 0x193429d8564956f 0xdcc41784c90b0a 0x209c22b849d06f6))) (q (q (w 0x258c37588fd156e 0x2414336877f0e26 0x20dc2fc84db080e 0x17ec41c84fb0f9a) (w 0x7ee56881fb1066 0x17ba264c38d0ac9 0x17c22fdc3af0756 0x103a55bc5f3076a)) (q (w 0x1282568c41115d6 0x277441a4aeb86fa 0xaec30a41fb83f6 0x103a15dc6370c7a) (w 0x20a257fc3eb07ce 0xfe41ef4b018c9e 0x2c1621486f487bf 0x1402585c64f1071)))) (q (q (q (w 0x117a280c6f10e3e 0x117e30085ff0166 0xf3a38fc72f0a6d 0xf3e209840f006e) (w 0x177c2f283f11561 0xf9c2cf472f8ae6 0x19e439e4ab187e2 0x2c3e5858828961b)) (q (w 0xebc2b341fb83f6 0xcbc5734b118ade 0xecc1dc895095cf 0x39c06e89c092a3) (w 0x39e1bd849c81bb 0x2c4e1b383ab0ab1 0xe361b3838d0ab1 0x2c561b285851021))) (q (q (w 0x208258bc44d0c05 0xb941a94b198ca2 0x141428183709637 0x1a7c35781fc8a0b) (w 0xf3c38089a083fb 0x1a7e56b857e879f 0x6fa357c067029d 0x1c062b385650052)) (q (w 0x2b5e17284af0c8d 0xdc258ec2e506ad 0x131c1b84b1f8b1a 0x16242b24b218996) (w 0x13262c484c89647 0x2c962b283ad1549 0xdc258ec6eb1639 0x291a269c4d309a2)))))) (q (q (q (q (q (w 0xff44784b278922 0x163452348f18916 0x74434f4b2986ce 0x177c2f183a90d3f) (w 0x188c17f86449657 0x2cbe23b86f8965b 0x2cc61b383b5148d 0x2cce3bf875d0bfd)) (q (w 0x157a59ac5710ac9 0xbfc3234b378ae2 0x2cee54e8abc9673 0x192259ec3010c91) (w 0x16fc2c785f103ba 0x16440c6862a967f 0xcc08986769683 0x115c1ba84eb0df2))) (q (q (w 0xd0455e4b438032 0x18842ac4b45867e 0x2d0c4138b450cd6 0x13ec3e686511042) (w 0x208c41584f509ee 0xdcc26d88350fd2 0x115c1d086fe9687 0x16dc5a18ae30ef2)) (q (w 0x23ac2ef84110b6a 0x160c2c588330856 0x7ec3f488230aae 0x1d442b88839078a) (w 0x241438e8709120e 0x20d45878aed1062 0x7e422e86768dff 0x194437c882114d2)))) (q (q (q (w 0x208c41584f909ee 0x2b8a5a3c5a50fd2 0xddc4138b4715de 0x156c1b9837b06fe) (w 0x1cfc37f882f0a6a 0x1df438e87330eba 0xf1441a89050efe 0x20e45878aed1062)) (q (w 0x172459d46ff8ae2 0x177c1d1869e9677 0x20cc21588eb0bc6 0x208c41585b51676) (w 0x2b2234fc5570c5a 0x2b262f78565084a 0xdcc5a181d70ad5 0x20cc21588eb0822))) (q (q (w 0x1924311869f1592 0x15ae27b84f90c86 0xa4c40f83031605 0x183c17286010626) (w 0x194441086430c92 0x15ac41785350b4a 0x1c2438e875d0e7e 0x1dfc3be86e30ea2)) (q (w 0x14ec41a8907120a 0x2c3c5768831078a 0x15ae37f81fb1072 0x2bf4564cac91065) (w 0xe341b883e30d3e 0x1c7422b8453104e 0x241457187510e12 0x20d426d882d120e))))) (q (q (q (q (w 0x2bb441883c50a76 0x188c310856b161e 0x20e40fd86ff0c86 0x180418b8b188d3f) (w 0x13a42d286430c1e 0x1df438e875d0e7e 0x20bc29a89050efe 0x20e437f856b0d3e)) (q (w 0x20c41e2883503f6 0x19aa2b5cb0f15da 0x16d43e6869f968a 0x1de42ef84f509f6) (w 0x241c41987510856 0x15c431f85830b16 0x20e42b584af161e 0x173456446ff83f6))) (q (q (w 0x2a841b98abd11d6 0x20b45908b2d0aca 0x1bfc41c856b03f6 0x2c922e6c9050e12) (w 0x14ec37f856b080e 0x10942fa477995da 0x23ac20788331593 0x159c380837303aa)) (q (w 0x1c243bc85cd0aca 0x1bfc576853b120a 0x17341e28b068b9b 0x39a2e6c839161e) (w 0x2acc41340e788ae 0x20bc482871301ce 0x20d458784af0b9a 0x2d1a0fdc1fb0ad6)))) (q (q (q (w 0x14d41e2837f06ee 0x10a400b8b4686ff 0xdfc20784150ac2 0xf1429a883903f6) (w 0x1d7439f8aed1062 0x1df4384871d0e66 0x173441789050efe 0x39a0fdc835161e)) (q (w 0x187459c437f8f06 0x173654e87008ad7 0x2c5237fc27f0bed 0x27740fd47798766) (w 0x132629e84c883f7 0x53a3b5c3bd0ed5 0x1f343c1c08302ce 0x107a475c10d0222))) (q (q (w 0x2ba44134ab39526 0x2c0e2e0837095fb 0x2a32583c38f0ac9 0x2a2a58ac41d075a) (w 0x2bf426787ad095e 0x20e458084af106a 0x20bc29a855a95fb 0x10743468b0186e6)) (q (w 0x2b0458084ac9633 0x18943234b01889a 0x9cc34e86ba9673 0x1aee1c8892084e7) (w 0x1392490c6211499 0x2c0658c83bd1602 0x1be455e82170cf1 0x20cc40f85750602))))))) (q (q (q (q (q (q (w 0x20842f7828d0526 0x208c41586510cc2 0xf8c31185710fd2 0x18041b881cd08a6) (w 0xdcc1c385610bfe 0x188441785590a6a 0x190c3248b070c1e 0x20c429d8b010ae2)) (q (w 0x7ec412882d0c9a 0x241438e883909b6 0x20d43bf875d0e66 0x24861b38920839b) (w 0xdc20d3c1a7103d 0x2bcc2964b01890e 0x241c0e684250e46 0x160c0e041cd95fa))) (q (q (w 0xdcc2514b198b1e 0x2cee0fd8825083a 0x19bc2b883810ab5 0x181430780af0c86) (w 0x185a5a1c5350bfe 0xad62ff8605056a 0x2aa421f862106e1 0x166459588330876)) (q (w 0x2d0c4178839056a 0xd8c3b28b3b084a 0x2bb441883c31342 0x1fa4411882b105a) (w 0x12cc31681fb104a 0x1c4c48387510962 0x2ba43bf875d0e66 0x1394273803b077a)))) (q (q (q (w 0x20d422b89050e3a 0x2ace1de8ab28077 0x209a549ca930841 0xee57e81cd0076) (w 0x17320e6c4b7093d 0x19e22e6c6490606 0xec5874afd84de 0x1aec56d84208077)) (q (w 0x30456dc38f0d1a 0xe1c2ac4b0f9582 0x11c20f4b2b86ce 0x130c06e87ac9677) (w 0x2abc2268a6281bb 0x841f081bf06d6 0x1a3421083b90092 0x15bc0ed803b161e))) (q (q (w 0x2bb429d8b07071e 0x298e41481fb104a 0x14a439288fd15ed 0xec2128571106e) (w 0x2bb429d8b0714c6 0x2a22392c1fb104a 0x130c06e87ad000e 0x374585872481bb)) (q (w 0xe3c583856f03b6 0x2bb429d803b106e 0x20a2392c1fb104a 0x209c5858a6395d2) (w 0xec3928753106a 0x6c37e83828e4b 0x10c4308855d0d46 0x1cd455c8573086a))))) (q (q (q (q (w 0x7ec411882b1066 0x2a263bf8733105e 0x107421080490fd5 0x16d4559859e8fd7) (w 0x20b43f58387147e 0x209452f85291512 0x241c391853503f6 0x20dc417877d0e7e)) (q (w 0x20d441b8af10932 0x109457885288fd7 0x20dc48387230fd6 0x178410c85a08fd7) (w 0x1bd40e581830b72 0x1844309863d0aba 0x2ae42b984350862 0x1fa4411882b1066))) (q (q (w 0x241c3b687510a6a 0x1df439f877f0e66 0x10945494a89905e 0xdcc2504a938a52) (w 0x209c3a98a5f1526 0x1c8c0fd88250fd6 0x20c44828713120e 0x1bf635186fc8fd7)) (q (w 0xec57687250fd5 0x1c961358afc8077 0x15ee2bd819f0ab9 0x107a14dc2b10535) (w 0x840df47eb877a 0xee4ee803a9527 0x17ba559c3db083d 0x160c3468ab987f2)))) (q (q (q (w 0x10ec5004af78876 0x2aae1b28aaa95fb 0x1082585c1dd0be9 0x20261c7868d1012) (w 0x13561b2836b09a9 0x2c3e211804d029d 0x204255ccab91021 0x1954329880d075e)) (q (w 0x29125a1c43f06ca 0x242431e4a4587ee 0x1c8c4c48ade9213 0x1bd43b34b498a56) (w 0x177c393852e9697 0x2d3e25a852e969b 0x3725a8c583160d 0xe3c583856f0b0e))) (q (q (w 0x108206ecb51106e 0x10943c68b538106 0x241c391852f0a22 0x1e3641981fb104a) (w 0x2b025aac48308dd 0xe3c3c64b578182 0x1e3641381fb104a 0x5140df80bb155d)) (q (w 0x2b6c1fd802106d6 0x76c34684211012 0xe3c29d85650ade 0x121c2468ac08177) (w 0x10ec2f383710cd6 0x26340ed8b450176 0x14ec2b7856516a2 0x13d4416878d0c9a)))))) (q (q (q (q (q (w 0x20a427d87cd1072 0x7ec412838f0076 0x19341f040bb904e 0x28b4211804d07ea) (w 0xe3c05d80bd15b6 0x7ec41288271072 0x157400d855a8177 0x13742cf8b470bae)) (q (w 0x20bc29a8a89056a 0x1d6c39f89050e3a 0x1d9c3bf87330efa 0x20ac41984350dea) (w 0xec27c84f71046 0x241c391852f1612 0x6c33b43fb9072 0x15742ad874d08ba))) (q (q (w 0x15c42de8a6903f2 0x19442f7821d1042 0xef42e3859f0b4a 0x1fa4411841d101a) (w 0x14d42ea882909f2 0x183c53541f99062 0x107c51685ff0196 0x167c1b883bd09ba)) (q (w 0x15c42f785b50b8e 0x7e41b983870ab6 0x1d6c399852f084a 0x1dfc391871d0e7e) (w 0x14d448389050efa 0x20bc1fd864d1062 0x209c41a882d0176 0x20e441484fb0f9a)))) (q (q (q (w 0x7ec412803b09ea 0x6fc16f86468177 0x121c48f81db004a 0x15bc2b280dd0ab2) (w 0x20b41c78ac1071a 0x3d40d340cb895e 0x183c2ff84dd168e 0x20dc2b883a90c86)) (q (w 0xec39a855b0ac2 0x1c7429a84af1072 0x1df43ad873f120a 0x376417877f0e66) (w 0x15742b98aef0569 0x1bb43b383830036 0xdcc1d089a10dea 0x208c415883301ba))) (q (q (w 0x209c01d84f709f2 0x1d6c29a84af03f6 0x20bc3bf87330efa 0x2974541869e81bb) (w 0x2bc441b41a78c42 0x10ec21f8371034e 0x1f3427a882d03f2 0x69e257882909f6)) (q (w 0x18bc2ff84dd15c9 0x1bd439d874b156a 0x69c1b9855b0752 0x1d6c39980dd0baa) (w 0x1df43bf871d0e7e 0x32c4178535120a 0x2ec32688310a76 0x2094411882b104e))))) (q (q (q (q (w 0x13dc27c883903f6 0x2ee01d8829106a 0x32e2b283b9123d 0x1d7a06ec8eb11cd) (w 0x298c41a41a78e26 0xc1c32441f98176 0x37441043fb8b16 0xad42cc865109d6)) (q (w 0x1c743ad85df0bca 0x241c482877d0ea2 0x13dc0fd88251066 0x160c2b888310076) (w 0x20d4326853b0b9a 0x1df43ad82b481bb 0x20bc57688310a6a 0x1bd43d6876701ba))) (q (q (w 0x12d43a984b3096e 0x115c0fc84af0a42 0x13e427b80bb0932 0xec411882b1052) (w 0x2c8a05dc8351072 0x109448740dd8712 0x7ee0ea81be83f3 0xdc22cccb4b0569)) (q (w 0x193c05d45cd87fe 0x17741ab40bb9072 0x23f4371852f0c7a 0x24143bf890712c6) (w 0x144439385e48c5f 0x192c05d469f8872 0x2b7c41340bb9072 0x1cd622b849c8e4f)))) (q (q (q (w 0x2ec2918af30e4d 0x20d401d89050e26 0x20e432789dd1052 0x2ee48389da8077) (w 0x1c3e272870f0945 0xb8a393c6db0639 0x25444064753850e 0x1be23afc365075a)) (q (w 0x191a14cc2990d7e 0x100c2f746bf8c46 0x160c2b2440386e2 0x1f3631f85ee8f1b) (w 0x19143f4c48d0c55 0x208e08884e69043 0x20ae01280c102f1 0x7fe33986ad03fd))) (q (q (w 0x11fc15c80ad018d 0x139c0e7822101fa 0xd4c1aa8137026a 0x1c8c375869b0e32) (w 0x1a9a056c32f0e56 0x73c11083ef08fe 0x262a063c137026a 0xcbc47b40fd8232)) (q (w 0x4de17d8850826b 0x5ea110c0e30f5d 0x130c11042b98096 0xfbe42889930443) (w 0x11fe211843d07c1 0x248a34dc1eb04ad 0x46c07e46a78906 0x1ab62618a5e81fb))))))))) (q (q (q (q (q (q (q (q (w 0x2b9a38cc3ed0b79 0xbcc1a9482d89f6 0x9840c148338656 0x79c32448e784be) (w 0x262a0f1c3b103c6 0x23ae4238011001e 0x7ea4a8c2f90cf1 0x25b20fdc021049e)) (q (w 0x2c475496d89f6 0x1f603e825891d7 0x108a4edc27704ad 0x70c12d49dd8116) (w 0x27cc12d4a63942a 0x6c42b349f384b2 0x2a26049842094d3 0x262a4d9c4831365))) (q (q (w 0xaea557c129024a 0x211c47542bb9696 0x29c0ef83b091d7 0x21412c41df8146) (w 0x9942b986e4956b 0x50c05b81468dcb 0x2b6e0ed81c2816f 0x17ca572c1b104a5)) (q (w 0x8cc0314ae7845a 0xdc2119c13f0282 0x97412a4aed8712 0x2bbe593864284ab) (w 0x291e5238b411499 0x12b2578c2c50551 0x9dc4e34af39056 0x17b412b4b098316)))) (q (q (q (w 0x2c9e35c82449647 0x286e09580f31435 0xcbc508c2eb1421 0x261617589849683) (w 0x5f25a2c98706ad 0x28244f94b47817e 0x3cc013802514aa 0x27542104a09800e)) (q (w 0x12c4f949d594aa 0x261c1a94b4b84b6 0x2d4619782eb130f 0x12c52a838f14c5) (w 0x53a5acc14f009a 0x281c4ff80ed1436 0x223432789fe940f 0xff42794a1b8a32))) (q (q (w 0x17b44e7844b08da 0x96429d809f0ace 0xe6c0dc86590caa 0xf6452a8a3b0756) (w 0x3d407580f112ba 0x286c049814f0a2e 0x2d76327889e96b7 0xa4c4c24b5f8a2e)) (q (w 0x22f43de884710be 0x12ac279816d0a0a 0x8245af80e30caa 0x96412d825d013e) (w 0x2d6c049814f02a2 0xf6452a8a3b0756 0x27d44c34b619436 0x26e64dc886a930f))))) (q (q (q (q (w 0x14145778853130e 0x1974279818f0c9e 0x12ac2548adb0386 0x5440718655071e) (w 0x28ec1d58093029e 0x2d740cc83d914aa 0x2d6c50d851716c2 0x5ec0bc825a930f)) (q (w 0x2d7c5adc0ed15df 0x261e50d8093130e 0x24c4c3865d1411 0x282457749879436) (w 0x261c096812b024e 0x298a4c3ca1b0126 0x108420f838f009e 0x22ac32589809413))) (q (q (w 0x1ee44c2829316bb 0x82442d884301c6 0x1ffc04980f514c6 0x223c50d80f301da) (w 0x54428b8515130e 0xbac5a24b6184ba 0x13c12d8199168b 0x9745b0838f14aa)) (q (w 0x210c07187b90126 0x3cc07687ff01ea 0x14544c38517111e 0x2d725b0c1511436) (w 0x1b1c48c85610a6a 0x38c3dc82eb05b2 0xdcc45381991086 0x13c52a820d128e)))) (q (q (q (w 0x2d84049825904ae 0x3b450d80f30ffe 0x14544c3888f01ea 0x3b43ff8b590a2e) (w 0x261c44780f301ea 0x145c28a8a1b0126 0x2c3e0448b0e930f 0x2d6607980ed0ffd)) (q (w 0x24fc4ff838f161e 0x15bc0ed81be93ff 0x38c3dc4b5d8aca 0x2d825b1c16116c3) (w 0x1f5a5b0c93f05d6 0x1ee408d885b16a2 0x53c0718b59135a 0x1ee24bacb6312ea))) (q (q (w 0x3cc4ba4b5982c2 0x20a449f81a316c2 0x25d64ff89fd130e 0x90a4ffc0f5127d) (w 0x25d44214b6183ea 0xd524bac51513fe 0x16924ffc32f02ae 0x23c4e84b638a66)) (q (w 0x280c35982da96cb 0x98c4c246b38346 0x2d9e07687aa930b 0x3ac4bd4b698f6e) (w 0xe3c2b7497b81ea 0x2db6095814e96d7 0x1c843f9815516a1 0x68c0a78757025a)))))) (q (q (q (q (q (w 0x50a5b7c38f0dee 0x1e4c029888d0a0e 0x28444c287d30652 0x2d7c4ba45079682) (w 0x28461c78b5c930b 0x1fbc14986b30dee 0x5fc033898712f6 0x1cb40fa86550df6)) (q (w 0x2243f98a2d0cb2 0x2614076865d011e 0x57c28346b392ea 0x1ed403a82930f26) (w 0x25ec07187f70fde 0x215c4fd814d003e 0x14644c386b3104a 0x261407686550cba))) (q (q (w 0x2dbc5b4450792ea 0x3cc4e084231316 0x4ac27880f501c6 0x3b42838a07029e) (w 0x261c4ba8517130a 0x6940ce89e489e3 0x1ace14986028a0f 0xe0a0a4c14909e1)) (q (w 0x2d121c1c3590dfa 0x1fbe0d186fd84ca 0x1f224bac3fd0895 0x5444c388390fde) (w 0x3d442980e309e2 0x2616327884292f7 0x27964bd80f50a2a 0x1bf24fdc75b0c05)))) (q (q (q (w 0x193c4bd46fd82a2 0x281e35c824292f7 0x13c2516c5150f2d 0x1bf64f281a30dfa) (w 0x20a24f2c5150f71 0x279437e8b418a2a 0x1bf6071898712f6 0x22ca4bdc29305a9)) (q (w 0x2d162a78551160e 0x1dc45ae83d902fd 0xbac3414b6f871e 0x54432e886104ca) (w 0x38c3df882f1092 0x261c07a8b6f0caa 0x13c437e80ed01e6 0x2b161328ac48d07))) (q (q (w 0x7d42d287450dd6 0xef40a8865712f2 0x14cc27880e313ca 0x26941ed853b1452) (w 0x3d40798b5d01da 0x27f43b88987071e 0x210a37ec6fd0d06 0x261c5a04b718a2a)) (q (w 0x1a0c5b886fd1683 0x1294491468381ea 0x145445444a58906 0x2dce28a88aa8dfb) (w 0x28025bac5151159 0x107a500c4211296 0xe1c4a7837107aa 0xb62500ca01071e))))) (q (q (q (q (w 0x1cdc3658b7785d6 0x27f40d1855f0e6f 0x3d45b88373071e 0x15c407189e51682) (w 0xc6429a86d896f3 0x19ac14989fd0652 0x197c5b981f516ba 0x121c2428a290a76)) (q (w 0xef41ed85e708c6 0x2de42118421095a 0x3d45b889870622 0x3b44d28a011682) (w 0x25fc34186fd01e6 0x14d439b855c8bcf 0x2dcc50889fd0346 0x196c32b8a290a76))) (q (q (w 0x261c2b885e712f2 0x27945a080f516e2 0x2dd22f3c0f301c6 0x1b6617282f10c92) (w 0x7d451682630485 0x195c40889790886 0x28a429a8b730c96 0x19344c047379682)) (q (w 0x108c1de85a496f3 0x15844bc837303ea 0x27f44c085350ca2 0x2d0429d8b73160e) (w 0xe3c2b649819452 0x2d040cc81a313fa 0xf6c231853a96e7 0x2dee3b88ac11422)))) (q (q (q (w 0xdcc25684631301 0x25dc1b587370ac2 0xb6436387431232 0x27942f386d916e6) (w 0x2dec4fe8b7101c6 0x3b44d2897f1402 0x3d434186fd01e6 0x90a231cb79130e)) (q (w 0x25e40fa8a03012e 0x18f42b889810cae 0x1d0c348876d0206 0x1b244c189771232) (w 0x5440d182d90d8e 0x2dd417884af1682 0x25fc2788a01098e 0x3d45b880e313ca))) (q (q (w 0x269421183db1452 0x110c51680f301da 0x1bf423184a90842 0x15c45b940978d06) (w 0x1b2c47e82d90c7a 0x7d42d287450e82 0x14cc29d865712f2 0x28a404b89fd1422)) (q (w 0x108c17883bd07b6 0x131c25784a916ea 0x25fc4c38a0108c6 0x1bf45a080f516e2) (w 0x269407189e50d06 0x1f8204bc0f301da 0x1f0c432850516a2 0x1a0c27881511172))))))) (q (q (q (q (q (q (w 0x25c4ce865d01c6 0x40e21183870292 0xb6436489630a61 0x13d4278815105e2) (w 0x24642af88ce85e3 0xb942b882d90d8e 0xbc447186470c86 0x10941b9894f0922)) (q (w 0x144c09d805085e3 0x261c0c9836f041e 0xbc43e4413b89e2 0x3cc5b780e30206) (w 0x193c4c380f501da 0x2674211841f0952 0x214c081c149012e 0x107c1fe813b01ea))) (q (q (w 0x267432c865d0c9e 0x20e209dc0970292 0x214c4c388cf0346 0x3b40798b6f0276) (w 0x25c327898701ea 0x1bdc0d181028277 0x4ec4e0898b100a 0x25c07680f316de)) (q (w 0xb6a081c98701ea 0x14d414985a50d86 0x1fcc37d81f50346 0x27044c5872d0dee) (w 0x195408183bd07b2 0x3cc5b786590cba 0x261c04b80f501da 0x29741638308812f)))) (q (q (q (w 0x25c50d41038c8e 0x84011856e812f 0x13c40a580968047 0x3c4075895c812f) (w 0x526013856e8277 0xbc6003800d01f1 0x90c18c81990ea5 0x2d1a231c6b90d02)) (q (w 0x2882278c2e301e2 0xebc210438b8716 0x159a289c43f1022 0x66412145318b06) (w 0x1a0e21f839a8bcf 0x25e04b8b5f127d 0xf82348c9cb1605 0xebc1cd46c387ee))) (q (q (w 0x1b2611c800e8d8f 0x53a36cc3ad0735 0x14d430046fd8236 0x1d062c685ee8e6f) (w 0x104a3a9c265125d 0x10bc2f2480586f6 0x24be35a82489073 0x104249fc42b1699)) (q (w 0x2894336494f8856 0x3c00586fa92f3 0x2c3f9497f917a 0x94a4c0c85f001e) (w 0x3c005817b02f2 0x94c0228ad2930f 0x444c0499d84ae 0xc9c32b82a89303))))) (q (q (q (q (w 0x261e00889868553 0x17d44d2c3ff13bd 0x2340bd49c18be2 0x9dc12982590406) (w 0x27f6588839693cb 0x94a500c53d0add 0x15ba501c1dd03ae 0x12142354a1b86e6)) (q (w 0x28962e48b089443 0x28a62168439110d 0x1e9a516c4fb0fcd 0x1ee2569c7e50986) (w 0x1f42581c8ad0986 0x16fc2f84b0989f6 0x103e1e2840e9683 0x4a5a6c3c50821))) (q (q (w 0x2d460468081010e 0x22ba5afc14502d9 0x15e44674b6f945a 0x2dc62a486131036) (w 0x2dce19380bf0551 0x29925bac5351091 0x2a921dfc3c7077e 0x9625bcc3690aa2)) (q (w 0x9625bdc0230376 0x15025bec01f004a 0x2ab22a0c5b30ca6 0x16ce32286470772) (w 0x12341b38aad0c91 0x11225bfc5b30c56 0x10ac2964b8186d6 0x96402382129707)))) (q (q (q (w 0x7740eb818b1406 0x2e162b985e09407 0x160c2f84b8784ca 0x14741e287069713) (w 0x2e2e3ae86048e0f 0x188c33582c70c89 0x2e3e1e284e8971b 0xe625c8c44706e1)) (q (w 0xe6623785590012 0x159a5c9c1f50b41 0x78412c4b958b16 0x91a5cbc1b10ace) (w 0x1da430a4b9992d6 0xd140c883469737 0xe6c1fb880c868b 0xd043354347951a))) (q (q (w 0xbac4a443f795f2 0x246c3c04b9d82c2 0x115c387491b8a6a 0x2e7e1da85948e1f) (w 0x2e863d584b90e51 0x2e8e25a84b70f8d 0x16425d2c4c30f6d 0x2272591c3b51646)) (q (w 0x235a5d2cba3174a 0x12dc43d4ba7878a 0xb141714ba98f6a 0x12b41d78a909757) (w 0x2ebe25b87c0975b 0x94a5d8c4b70f89 0x2fc1554bb3808e 0x22c5044bb585c6)))))) (q (q (q (q (q (w 0x2ece5d982589413 0x2704322848d0d21 0x69c30246918c92 0x9620d3c45715be) (w 0x10825dbc1e103b6 0x144a591c6c71646 0xf84479451386ca 0x163c4e04bb986ca)) (q (w 0x12b41d786489777 0x270e04389c2977b 0x2efe25786491749 0xdbc2a884d70c85) (w 0x20fa5e0c3690aaa 0x259a5e1c84d0856 0x262a4b3c32f02b6 0x135a5e2c0d901be))) (q (q (w 0x17aa5e3c36506d6 0x129c4d945eb8462 0x174e2a985d29367 0x4ea556c5511559) (w 0x3845e2413b81ea 0x1e1600887849793 0x2b7a5e5c43f0e81 0x64c5124adf8a36)) (q (w 0x2f3610289da944b 0x2c4a3b9c51d0ee5 0x14740734b138766 0x2ca61b48b2881cf) (w 0x24fa3afc3b30ebd 0x132c5de493f8a32 0x29c628b8a70977b 0xdfa490c36f1241)))) (q (q (q (w 0x1c504437f8a3a 0x16ce4e485b29413 0x2eea1fbc19307ed 0x64c53c4bbb8316) (w 0x2bae28f8aea94f3 0x15e2283c1710a0d 0x18445b845798a92 0x2d2628a8b4896e3)) (q (w 0x1cd20e6c5170399 0x132c59547358a36 0x253e28c894e9657 0x20b25c1c5191705) (w 0x1474571482d8a2a 0x275604989d495c7 0x2c8a387c51b0e1d 0x4440564b23942a))) (q (q (w 0x2f3e11585d0815b 0xdec216806b0825 0x217c4c04bd18a2e 0x240429e8aa29303) (w 0x2a8e11289149203 0x2b6a5e9c5350ab9 0x6a25eac0290ac6 0x10b43d24bd78036)) (q (w 0x10b43e94bd9911a 0x8ac1094bdb8f12 0x2f7e2d6804f17bb 0x2f761298bb317b9) (w 0x157a5f0c36513bd 0x1a0c52a4be386f6 0x240e046839476 0x154c2f84be58556))))) (q (q (q (q (w 0xdec4674be78aa2 0x6bc4e34be9911a 0x2f842c94beb8372 0x2f860dc85b28b27) (w 0x27545f6cbb90735 0x2fc6027867097df 0x14ea4cec04b1339 0x2c442ca4bf38b5e)) (q (w 0x15cc47145958ace 0x1aac0d44bf5919e 0x2fde586857e8353 0x13c25fcc37914c9) (w 0x6dc0bc4bfb82f2 0x3c45774bfd89e2 0xb343224bff81d6 0x300e5a382e29803))) (q (q (w 0xb8a602c0cd028d 0x2f86150861d17c2 0x1ca2603c01115dd 0x2304005800f0022) (w 0x27f64fe856e9813 0x302e00383db0ce1 0x14ea606c09317fd 0xf142d2460b8c16)) (q (w 0x187e30f860c981f 0xba608c20504a5 0x115c2ff43bb8776 0x18603082389827) (w 0x2c007801102fd 0x440bc4c158a9e 0x1e842178888982f 0x1b7e35086de885f)))) (q (q (q (w 0x30662448487059d 0x95a60dc5730c71 0xa741934c1d84fa 0x3ec1874c1f866e) (w 0x308e39286f89843 0x18aa612c65b0a75 0x307a613c2a7053a 0x1a740d441218242)) (q (w 0x307e0f085948353 0xb8a2c9c5931381 0x1fa43244c298372 0x30b614982d69857) (w 0x30be17f83011829 0x2da624c80f316d1 0x30c607580f10f55 0x1ef400780110f55))) (q (q (w 0x1cb2619c7bd0016 0x22d4008800f0016 0x44005817a986b 0x3c00587f6986f) (w 0x20fa61cc8810022 0xb8a61dc8830346 0x160c380429f853e 0x30fe30c8644987b)) (q (w 0x182620c5351149 0x7d44254061842a 0x1ab43e242159076 0x13ec3ff46ad812e) (w 0x5640094c438e42 0x3c008800b0e42 0x5640aa8786988b 0x50401f806282b3)))))))) (q (q (q (q (q (q (q (w 0x84c12b403f828e 0x20fa031c0070042 0x4a5a6c84b169a 0x2c37b4c47801e) (w 0x22ce459800f0022 0x10424bfc01112fd 0x19b24b5c24512d6 0x2c43024a07940e)) (q (w 0x312e22185f49893 0xb6a626c26506a9 0x115c3594c4f8522 0x3146327888e8d67) (w 0x15443214c53913e 0xf43644c558aaa 0xf1446346c9808e 0x315e209841106f6))) (q (q (w 0x250442581a3118d 0xbb44a44c59848e 0x316e5d984f09293 0x290262ec0811839) (w 0x1c9c2744a418322 0x1f5427a81428e4f 0x109404b813513f2 0x1f5457c889e98bf)) (q (w 0x259e44984f512ce 0x1af2630c097120d 0x46c4ae4c638d96 0x10c45514c65829e) (w 0x1bd2633c5e50bc2 0x1da2634c4bb097e 0xaf430a8c6b8e4a 0xd4c31e86390976)))) (q (q (q (w 0x243c2db8c6898db 0x177e3c0867d0bbe 0x31a613a8279133d 0x2ed253ec4bf14f9) (w 0x6ec5534c6f8bf2 0x254c0dc8c1e954f 0x91400b81ac983f 0x184431b41ad8486)) (q (w 0x2542633cc670976 0xd54498832d0656 0x2edc2ca495184ca 0x4743c14c718ace) (w 0x19cc35481ac98e7 0x6b4240890298eb 0x1ae425d86a914be 0xcb433686f90ce6))) (q (q (w 0xbd41aa81f512a2 0x2742481c93105f2 0x2040a7407f80fe 0x2a6c5eb855c92a3) (w 0xfc42dd49d18ae6 0x2f5e10682568b77 0x31de18985d90b41 0x95a63cc7430b41)) (q (w 0x8c4fe4c7b8116 0x31fe08d8a5898fb 0x107a640c3d91055 0x321603c8c8387b2) (w 0x2e52643c5830c89 0x8ac4e04b958362 0x9dc4cf4c899712 0x1b2c4bd4c8b84f6))))) (q (q (q (q (w 0x1c01489d4991b 0x20e2014c25b14c6 0x3644ae483984e2 0x1b8a648c087191f) (w 0x32561a98c9398c2 0x308a64bc64b113d 0x8456d4c998862 0x208e27d88229937)) (q (w 0x97464ec09711ed 0x185e23c8616993f 0x267a650c6a90ce5 0x183c58b4ca38b92) (w 0x3296325889a962f 0x19b2648cc91029d 0x37c6324ca7812e 0x4644ae4c6581b2))) (q (q (w 0x37c6328c91010e 0x324c1ab4c6582ca 0x24d2654c25d1923 0xa4c1758cab812e) (w 0x1b543278a5a995b 0x25c64b889b0526 0x1f54197889f1082 0x32be04b86d494b7)) (q (w 0x226a658c2930da9 0x31943db864b195a 0x296c44f884110b2 0x1b4c50b4a5b90b2) (w 0x25d420f46d38dc6 0x2d04501497591e6 0x27e2632cca303ca 0x123453c4ca389f6)))) (q (q (q (w 0x32ce0d182d894f3 0x226c65ac29305b5 0x15841d18580996f 0x11145614cb98aba) (w 0x66c4f14cbb8b82 0x32f60f681f30342 0x32da4bcc1f512f1 0x25c33686cb0c96)) (q (w 0x21644208cb78346 0x32fe44f8a5b104e 0x19b4660c6cb05b1 0x3142661c0971082) (w 0xc744f18cc5822a 0xd4412f823d0632 0x1df4336896f0dd6 0x21643fc889110da))) (q (q (w 0x66c0d08097113e 0x331e52d88271082 0x330a664c23d06a1 0x2bf2661c991198e) (w 0x185c3024cc78c42 0x1da429b86178c02 0x332e33986790d4a 0xb52666c2e905ce)) (q (w 0xc640f68ccd1992 0x25bc3ad86eb0d96 0xa4c4bc877d0cda 0x1fe44488c971136) (w 0x296c413884110b2 0x32fc661862d012e 0x226c149893492df 0x216404b8841192e)))))) (q (q (q (q (q (w 0x2d8466649359322 0xa4c19682d50692 0x19d40898c529323 0x14dc0fa890b198a) (w 0x19e435287690c2e 0x6840cd81830ce6 0x1d6c35c86cb1322 0x226c149877d0cda)) (q (w 0x22444368cb70c96 0xcac19680970ff2 0x21644b789350c5a 0x227c52d88271082) (w 0x24d65338a269083 0x178c2f083a70afd 0x17ca4b7c21f044a 0x3843db49918b7e))) (q (q (w 0xbfc180899e944f 0x1a8c38b84c494b7 0x17d42e58b1e898b 0x11145c845cb8be6) (w 0x18322e5c5cb0e2f 0x7d418c4b1f9366 0xc64057829a96c3 0x58451340af863a)) (q (w 0x25c17287ca8537 0x289e2b889528f97 0x29ca5c8c1b918b5 0x22743db8ba503f2) (w 0x25c483876d0dc6 0x314e29a860483f3 0x325e5d9821304a5 0x7e642080e103f1)))) (q (q (q (w 0x13ec6284cb79132 0xd4c37489630a5a 0x10941fb87d5065e 0x17c42f98ab70c82) (w 0xbfc52d8c8b18ca 0x3146420885905ca 0x23dc27a83290cd5 0x17a432384af14be)) (q (w 0x9746458b2d0c46 0x267a632c8411132 0x2cb4324864514f2 0x1dfc399855d0ae2) (w 0x6640d7889b0a6a 0x2e4462d88950c96 0x3144326889718ca 0x25c4208899196e))) (q (q (w 0x31b41ab4a79913e 0x2572628c6e30eda 0x192c29d4c5b81b6 0x280c0dc859518cb) (w 0x32844e84c6d9082 0x14d4137826b0656 0x3144399835706a6 0x15cc483877f0dc6)) (q (w 0xb443fc8891112a 0x314642c889d1082 0xb94326889718da 0x29e42ea889f012e) (w 0x319c6524c6d904e 0x319e47b8943086a 0x1fe4448886d04ba 0x322e483876d0ea2))))) (q (q (q (q (w 0x14d4042869b015d 0x1aac21589d110f6 0x60c34e87950bbe 0x21b413582710692) (w 0x209c16887f91122 0xbd417c85731082 0x1dfc399866d0d02 0x322c6338859012e)) (q (w 0xbe417a87510eda 0x22546288573120e 0x25c3fc889110da 0x319460f40af913a) (w 0x2bc42085d51722 0x227c636864d112e 0x19d2057c82714f2 0xf2c2ae855b0036))) (q (q (w 0xc4c2d085a50bb2 0x60c3b48617052e 0xd4c419826f0e4a 0x1cfc3ad873306ae) (w 0x241c3be877f0dc6 0x193c44d888f0a6a 0x224443688950c96 0x225c42c862d0ff2)) (q (w 0x85c18187b705ca 0x17922efc84114b6 0x10e429d867d144e 0xd5c3ca864b0dce) (w 0x1a6e420825d18d2 0x1e54138843912cd 0x19044fe866b010a 0x14ec4a98b110046)))) (q (q (q (w 0x94c5ee82290c96 0x177c0dc869b04b2 0x216417282ff14b6 0xee432345df9082) (w 0x1a6e59686230b22 0x243c52f8431165d 0x192414684af0cf2 0x15dc10b86011666)) (q (w 0x267c30785710aea 0x6640d785b30aba 0x1fe4448886d176a 0x1d6c44d88410baa) (w 0x22543bf87330efa 0x63434d469d90b2 0x192c44d85350d3a 0x175404b8841112a))) (q (q (w 0x15c434f87948d3b 0x268c61f8c69095e 0x1aae12e85d517c2 0x1043a7809f18bd) (w 0x2d1c04289b10096 0xb040138397050a 0x2a84588856f0322 0x974355853b176a)) (q (w 0x1a740dc8b9105c6 0x2bc32688970bbe 0x21644138a790baa 0x2be44f80971082) (w 0x227a160c1e5153d 0x11f430a45df8c9a 0x16f223ec6390c7a 0x10d4481469d95f6))))))) (q (q (q (q (q (q (w 0x16f2355c9430862 0x2e4c2d286e787d2 0x1bac58d49038e7e 0x2e4c015874503d2) (w 0x16d453383970a66 0x17d462585670ada 0xae2c381b50be2 0x7a62c284470be9)) (q (w 0x241c371876d0d55 0x225c0fc889904ca 0x2244436889d0bbe 0x210416888590ff2) (w 0x1a720fcc0af012e 0x169412183e9033a 0x1e0439f89771726 0x192c44d85350efa))) (q (q (w 0x224447b832d0656 0x21640fa85d50ff2 0x1aae3a685bc8b0b 0x2e4c2d2867907d2) (w 0x1df44bc873f051a 0x2244325889b0a6a 0x21640fa85d50ff2 0x1d162c2825f04c2)) (q (w 0x226c29a89030ef9 0xcac33c864b0e9a 0x1614130825f0e8a 0x2254326889703ea) (w 0x175442c87f91122 0x1724015899e8b0b 0x9741318b890f2a 0x160c596885911ee)))) (q (q (q (w 0xfda015c8971082 0x2b0c2fd8aa5198e 0x2a842b2899f0b92 0xcbc3ea864b0a76) (w 0x160c596864d0056 0x25c42c88930b0a 0x994567402b9082 0x1d163b486168b0b)) (q (w 0xdc2838679052e 0x16944a082430396 0x1cfc3ad897706ae 0x241c3be87810dc6) (w 0x2244436889b0a6a 0xcac32581f50ff2 0x18b444a88f7065a 0x1fe644b889904ca))) (q (q (w 0x21ea481c26511ed 0xffc1fc8067083e 0x16d42e88753127e 0x191c57c84af0cd6) (w 0x2cb431185710b12 0x192c29d8aa1133e 0x296c481832f0faa 0x1fe444b81f51126)) (q (w 0x210401588990b0a 0x25722e8c859012e 0x10140b583d5016e 0x2be402f8795084a) (w 0x135c1b885110a5e 0x188425783ad164a 0xd5c17286450c92 0x1adc35889630dc6))))) (q (q (q (q (w 0x15940cc81bd0486 0x210404b88930ace 0x1ade015889904ca 0x10e443d8b530f29) (w 0x1d442f284250856 0x6642b182430d62 0x16241fb8641176a 0x99442086b70ae2)) (q (w 0x192c0c8802b1132 0x1d6458e8bb48d6f 0x6642b385710bc2 0x1adc2da86b50486) (w 0xcbc3ea864b0a76 0x1fe42e881911206 0x177c44b81f50b0a 0x7e4015889904ca))) (q (q (w 0x25c4208859015e 0x1cfc2d2402b913e 0xaa057c5350efa 0x32e2015c8410536) (w 0x95a0fcc6790e7a 0x286214dc1eb0102 0x6bc5da4585878a 0x7d42f385668ba3)) (q (w 0x179e34885f08bbf 0x282a348c2ed0f9d 0x2b7c37d46b584c6 0x1d4e13b88d88d6f) (w 0x1d66475858f1099 0x1fe61ac835d0945 0x66412082590075 0xd5a120c25d00ce)))) (q (q (q (w 0xcd249fc2e904da 0x22c50a43358dbe 0x259e1bd89ea8dbf 0x8d611a822d1711) (w 0xdd4259842914dd 0x2866048825a93a3 0x289e4718bd9169d 0x296e42485831099)) (q (w 0x28a43c9842b0f3d 0x10e425a88da9453 0x192253cc52d0a56 0x124461348219042) (w 0x241c371830c953f 0x2bee216887c959f 0x191424583b909ad 0xa042fa4b1b8c8e))) (q (q (w 0x95a597c4430b1e 0x1eba5a7c20104ea 0x30da09bc9f5026e 0xc143234be1801e) (w 0x263a61bc623183f 0x754380498f8346 0x9fc140878498a3 0x319e1b9873498bf)) (q (w 0x31a63c784391099 0x31b60d1837b1235 0x243a4bfc8bd12fd 0xbb43c74c8b8856) (w 0xd4c1318ca18f46 0x15c45644ca586aa 0x13c2d683de9593 0x16b61328a9487bf)))))) (q (q (q (q (q (w 0x1be254ac3fd0891 0x19ba65bc4ff09fa 0x102c27484e50162 0x1922205c06f00da) (w 0x2e644024cbf85ca 0x6d45da4b998346 0x15342a48636836b 0xbe419681829987)) (q (w 0xc3447b86f505ea 0x160c3244cc5886e 0x1c6c1f284e89993 0x333627c877d13f2) (w 0x2372667c05b0285 0x446234cd19262 0xd046674c478016 0x33419f8140999f))) (q (q (w 0x334e27c89148283 0x25224fbc9f711a9 0x7b41224cd584ca 0x56c0b1878899af) (w 0x336e06f818899b3 0x18f266ec1a317c5 0x158266fc2ed096a 0x28ac3244ce186f6)) (q (w 0x1a4634887e49457 0x338e41f82ed1115 0x302647582ed1811 0x1c82672c2e70cf1) (w 0x339e007800b0022 0x2b0a09ac15b0269 0xc1c40e4ce98b82 0x115c3024307860a)))) (q (q (q (w 0x21bc48a4ceb8526 0x2452676c8a10ffa 0x33be40788b710e6 0x33c608981150ce9) (w 0x2cd61b98b350ea9 0x1282377c4510ddd 0x33a25fcc49f17f2 0x192426884d315fa)) (q (w 0x2f82674c3030b06 0x68c5e94cf3844e 0x21a40fa88d499eb 0x21940fa88d099ef) (w 0x33ee0b087c299f3 0x44007800b0ffd 0x1ed4261888a99fb 0x228e4518cfc99ff))) (q (q (w 0x1afa67ec4c310d1 0x1e646234d0185fe 0x1e9c0af8788988f 0x554673415982b2) (w 0x130c47147899866 0x33f43d84ce78f92 0x340e5ec852e99fb 0x34163e484b7113d)) (q (w 0x23e2683cce71a05 0x14ac2968cff0856 0x342e25b87be9a13 0x343643e806b0f2d) (w 0x343e3e181550fc1 0x1e2461981550fb5 0x1e2631284d682ab 0x29215dc4810575))))) (q (q (q (q (w 0xdac26c4d1180aa 0x344e1d880a489b3 0x1e82091c12309e5 0x235a68ac889085a) (w 0x1a3268bc86b03ea 0x2e7c560838d1902 0x2d1458380cb123e 0xe362ca8557071e)) (q (w 0x15920dac18d0369 0x121c2ac491f8aa2 0x305a640c38f1582 0x248a60bc00f0016) (w 0x2c2442d4923871e 0x34662c389c09613 0x1db421884350575 0x241c4878a5f123a))) (q (q (w 0x12a436042bb8ae6 0x2f945da46c1804e 0x99c34f4be5952e 0x1f0c25b889884cf) (w 0x346e5d788968d3f 0x21624cbc11b132d 0x2db268ec7b1096e 0x6f42784b6d80ea)) (q (w 0xedc01741bd97f6 0x1c0a1dbc0a1014e 0x347e37b87290176 0x34863d1806b1115) (w 0x2d0a0f3c1e70775 0x38c5b443bb8c96 0x2da60708c309687 0x103a402c51f1009)))) (q (q (q (w 0x1454411440f8a3a 0x208e0b38c7e8a2b 0x271a28cc51914f9 0xda459849c797ce) (w 0x2cc62a48bf694fb 0x32f22ddc54b0b75 0x152c34e4bf782ea 0x30c628d8c568d3b)) (q (w 0x278a0c0c18112dd 0x64c2e5417582ea 0x25be28b8a788b97 0x2dfa28fc51f18d9) (w 0x145c51349e39392 0x179e5f385e68a2f 0x2fe2205c51d0815 0x14745c74a278a36))) (q (q (w 0x29e61d98a7c8a3b 0x172a0d3c51b034d 0x10b4208451b84fe 0x29f621688048b97) (w 0x5ea5bfc3671701 0x2e3e0788b8181d6 0xd6443a873510d9 0x315e5c288a897f3)) (q (w 0x25b2636c22b17c1 0x17242f9496d8222 0x1abe357894098ff 0x1f7a113c2270421) (w 0xa1c1934cbd8222 0x349608887e69a47 0x13ca5d0cba11a3d 0x2fd44844d1f8906)))))))))) (q (q (q (w 0x34a61bd88a49a4f 0x21b2695c4a115be 0x5e44fe47f98ff2 0x34b6005800f0022) (w 0x34be3ee81111149 0x1652152c2a502f9 0x12d442c4d318372 0x164e2c989c690b3)) (q (w 0x2372699c08b1815 0x12d444f4d279a4e 0x34de0ed8c969a6b 0xe0a2c9c9c10b26) (w 0x245269cc55d0036 0x1e9269dc5770aea 0x7ac18e4d3d8872 0x93420f4d3f84ae))) (q (q (w 0x6342e8424d8a82 0x2dac0ed838c8a83 0x315c456438d960e 0x2b1c54b45d1914a) (w 0x236c25a8898958f 0x350642c886898af 0x2eca6a1c4fb1159 0x1dc5eb4d45835e)) (w 0x351e6738d2697af 0x1b926a4c42b1009 0xbec3d54d4b85f6 0x353e13282429a9b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(17,127008760782983),(20,579425459663898571157869510798),(21,14362820694),(29,11677712430),(31,544755279439118145865691332752),(48,321265438430319699119964784956359499186314),(49,70729023428980979902242951),(62,792729752825897095),(63,1040445877024596103),(75,95),(86,58654213787730314096133783631901753373),(87,4243233078744483184682),(91,8117414157133615882380),(93,4464621029226762141752),(99,212523165492200682788326650029407069528578917757329434),(101,74962256293719262833090758),(110,1121523315976560841),(115,103367400792108542938767439),(126,819741454247182390),(129,9187577545776375971992),(144,6899906541816393212043),(145,8117553796212875042955),(154,51681006321693),(155,136351656902713),(157,12282052694),(160,76472675473257231524511897),(164,127008760971399),(170,6641602578040793268257),(172,85772108693537),(183,80273610948643),(186,2028404386284037923462673126735878),(188,91819019944070),(189,94018043199622),(190,98416089710726),(191,124804368777350),(192,111234457600773039487164461),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,194621209362531),(211,4243192539750364536882),(212,2028374673607142817089751238328326),(213,10847144907794660253702),(214,747804643539490373091471999016),(218,8929264565456276480169),(222,1040432681274458250),(223,819750800968704134),(224,1035923583082487942),(225,1035927981128999046),(226,1035927981531652230),(230,188022327492633),(239,62871485144761566481203340),(241,1121515067826962569),(243,128103306305670),(244,1085494517279621265),(252,487304290122605574901487157182466651111458),(253,100067437764751),(254,2150183021712667094620374800023562),(255,2150183023526277184971203076702218),(263,1053944579064430763),(264,1053937981860438154),(265,1053944578930204810),(266,8633913996085943459883),(272,968373983563685942),(275,1053939631262097546),(281,544755278406032920444406988938),(282,1121528813870096557),(288,51680335159311),(294,584378731421040985658298343599),(298,788223404419432497),(307,34155991750267352411013137),(313,2271877479334687806636249575604240),(332,16617053857906804222975521130776256530),(333,96768768483371),(335,828762948898177171),(338,842273747645841542),(340,56826413423925238221193362),(341,1089973376486105234),(342,1089973376620322962),(346,112443752355270242096283730),(348,94018647244934),(349,2454453846526764071804398448689184),(352,1040455771153162409),(376,117659959230603),(387,1135044007711572121),(389,136351858475160),(390,1441182670238515217),(410,247606446115881701997610811420),(414,6973711528656282279982),(418,138551150198940),(419,4746653366473757432139193024839814),(429,2028466290842674116885172300431366),(433,14794739153262386675778),(447,4243215057748501389391),(449,247614002861602096447494873094),(450,12027736550504451858438),(453,1085481323139809415),(454,74962330121229603585056975),(460,4908912642396202648349303235002568),(472,109412682498185),(475,435805674616520401644369838214),(477,133606837706953),(479,2028466291749516073564784185065478),(486,12175256455500821782538),(487,3724368744495445259213762556098501381221564482),(495,130305953980587),(503,136351656386614),(507,9335151509361906786461),(509,1121523315305160857),(513,72846340947973834312122568),(517,64640729236572871077548868048787881999),(519,12322906976431257542726),(535,8929151952371149840465),(559,916177787583101432530488442964),(561,1072111691360620170398830813226),(574,113652751966364216383176756),(575,579421832554398342737652990090),(594,8412692696942356586638),(610,2434136767347830231678982132613144),(612,9187573052624927908041),(614,1026940026482163865),(617,1121521666105114777),(618,136354006221005),(620,1117012018358452376),(632,101167352037514),(640,247616118703174372530829410332),(642,1026942225773822109),(643,2089335797133173826439968242941962),(647,138553297944732),(648,12987016786332369551377),(649,9298244509316563935374),(650,1558295504352665629),(651,106394770402106483938091040),(652,1585333594590093344),(653,1121528812594897041),(654,12765628834750780792858),(655,34760565381070958293868591),(664,1121528813870399654),(667,194620672491619),(668,194621209395299),(669,16242262243),(671,15705358563),(672,8929061902373466005673),(673,136355079839911),(684,8929206035155875692742),(693,1121529912375042229),(700,2454431560583041301546289728946210),(701,13208413748962376736809),(702,13282160193960348811304),(703,13282196222757367775272),(704,13282196226605859799080),(706,109411771653779054783848495),(712,1080992019110232232),(713,5111781311226121239389141825085612),(714,9150666051479267508390),(716,61479228978961233119319965065135325250),(726,1657386792527716399),(729,9187577558973266985127),(733,32947139713123221101887532),(734,1639371844329504812),(741,12322848423038628798478),(742,1067478470241165512),(743,1135039063399415980),(744,911198831170329092483483123760),(745,1135037413930541228),(751,747785909949320968928634470447),(755,76171514199765411257778348),(757,130307833077937),(765,132506990485703),(773,15705333939),(778,1675403390463148084),(779,112443752355270242096021554),(783,8966135550450710519986),(787,1135043461982863572),(788,1117027414004367540),(789,1135041812513849524),(791,4464621024278556901408),(794,111225640025567413313937456),(822,3539038),(823,14351864145614343323654),(824,8486466158039661658246),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,3449143),(830,3481969),(831,2810167),(832,3547451),(833,72846267097939447437975686),(835,3318031),(836,3350799),(837,3514641),(838,1040449725382910154),(840,1116992773615460380),(841,3547417),(842,3186971),(844,3514653),(845,626472924366146514227314466984),(846,33853944681719847509622818),(847,1080981568514555993),(848,14794739135668052885538),(849,14499591248083033849922),(850,3187043),(851,8412692694743064821902),(852,3186983),(853,1837530227933806636),(854,8928908745346887942176),(855,91279803032621260193792047),(856,3383599),(857,111829918476942290041921591),(858,11806461172968749006865),(859,846824132270357633041223581783),(860,3547439),(861,118211460325511),(862,1396182408629731366),(863,1139547609419415733),(864,14564311239),(865,1053963823470960778),(866,136905573990457),(867,1049465171377447046),(868,584376614251204040031361687691),(869,3547447),(870,614054529363309102598229131288),(872,3350841),(873,11843327642267988451354),(874,423371354281492506),(876,1035947225669755014),(877,2842939),(878,1693419988129865753),(879,932341341543014539),(880,80273610948709),(882,36574175471422334782791712),(883,1639371844329496620),(885,3547457),(886,3187015),(887,156546505898354161178027518096747805097990),(888,14647165200672710262850),(889,3318091),(890,14942313105852063088706),(891,1035908187906162790),(892,15052993570294320398402),(893,1089951383434608754),(894,87971467477131),(895,8892393620597372199057),(896,8560329705972183711912),(897,1080944184179867760),(898,2892111),(899,481935193277063182),(900,3514703),(901,3187027),(902,2810177),(903,4243165518152533098566),(904,3449175),(905,3514711),(907,1085492868750647441),(908,1639371844329545772),(909,3416411),(910,3514715),(911,222108463186019),(912,702641815480746012),(914,15089945614031377539106),(915,232760536037143348928926007322),(916,1116972981198831736),(918,1053922586415644778),(919,500915750973232424705161973518060919259202),(921,3449191),(922,12618090910408166268998),(923,13651113095330943262770),(927,3416427),(928,1121528814205796553),(929,3481963),(930,123324084731801904668377138),(935,64685206127272410331078795),(937,8929021365028345757808),(938,1657386792527921231),(939,120407261945998),(940,75264229273503114548084790),(941,3416435),(942,3449203),(943,9335137988668561154249),(949,114363101438023),(951,36574286111354382004453408),(952,1040449725315760270),(953,100949254004974105169363023),(954,5111781311226121239412233716990152),(955,423371354281426970),(956,9298244509318174679241),(957,1139547611231748312),(958,3407966),(959,3440734),(960,3473502),(961,113809990828177),(962,1026919683100868776),(964,75264672153005564112576664),(965,1441184320109936669),(966,1121528813870399686),(981,684627416971264024),(997,12415631392),(998,9187582063123053093072),(1012,1135041812513890484),(1013,114363101986891),(1015,4169428061659701968921),(1017,837749804301860922),(1019,927821796849270862),(1020,188030850416707),(1021,7896048721899956518998),(1023,981864992377716826),(1025,626472622171585122908373622984),(1026,12322888959833724805134),(1028,70730683825120790760251596),(1030,8634058125577939419334),(1032,9298244509318241714380),(1034,9187573055923462799573),(1036,16617114724944771795730637837180223498),(1038,138550546104488),(1040,9298280542513306992820),(1041,10537279627),(1045,14161338506),(1046,409875948562153501),(1049,1441184319908610073),(1052,1657386792259280913),(1056,117660227911766),(1068,963872582959571002),(1105,981883686357368922),(1113,1035926881885814886),(1138,1639370194860736556),(1139,14905419600110645796898),(1140,1504246261309063238),(1141,819754099772031030),(1142,196819561537603),(1143,196819561537571),(1144,125359158403281),(1145,113813011112078),(1146,1117019161626460249),(1147,51681073430560),(1148,1117024659184681049),(1149,932357836364963985),(1150,3449209),(1151,4464634540572849602592),(1152,73450914556265487358607560),(1153,508958438966288416),(1154,3506270),(1155,3383390),(1156,544992735825428536),(1157,423370803921633306),(1158,2891870),(1159,51682952740896),(1160,1080990364070625361),(1161,96218006110347),(1162,2028448957264014187371642338213922),(1163,544999332895195192),(1164,3481959),(1165,4243233078744483151910),(1166,4464634545523806421080),(1167,127008962789574),(1168,9335174029561080512725),(1169,69823878775441777262977166),(1170,4464621029226762076208),(1171,1026937277300465809),(1172,1058448728514674830),(1173,269902968788123804504984715298),(1174,11142297321521979711530),(1175,423364206314962958),(1176,1441214006924009504),(1177,1080983767806247005),(1178,1085497268072161446),(1179,1080949679992578107),(1180,114363101986887),(1181,12987016786332369494033),(1182,113811266068646),(1183,1441182120080048145),(1184,11142315338119512449038),(1185,124523824041331083014701088),(1186,7637848342013284106256),(1187,8043712770668483002454),(1188,544987235649716256),(1189,1085481323408703627),(1190,132506722082992),(1191,1504264403250921486),(1192,96218006110353),(1193,1044962122311065775),(1194,1121523864993988761),(1195,1085494518957547718),(1196,10268360758),(1197,113811198836890),(1198,963850593868234838),(1199,1134987380043857966),(1200,6715272446999947296814),(1201,3514721),(1202,2892097),(1203,108202661326189092844003375),(1204,3481935),(1205,232756908816962640674497576974),(1206,3357703783266283421725),(1207,106394622792062421254275089),(1208,138548264124550),(1209,837755852756664378),(1210,8855432564711244300430),(1211,3481903),(1212,3948026603128125538351),(1213,11437499272096421175334),(1214,7822338331537795268742),(1215,1089970077414260850),(1216,837768498281513018),(1217,3383607),(1218,139100435464246),(1219,8412526042313250930856),(1220,3383639),(1221,819735405792378934),(1222,1085494518957662409),(1223,3800452647788931833870),(1224,1139543212648169648),(1225,1117010367546597430),(1226,2892119),(1227,113810192179339),(1228,113812004143243),(1229,113811266068650),(1230,792729752087707787),(1231,963869287847886934),(1232,14315123807345938333762),(1233,1139547611231617208),(1234,1135037413930442924),(1235,2892079),(1236,819739254083076150),(1237,3468402265405652336672),(1238,102814740168794),(1239,1044962120432017583),(1240,1040432130981970062),(1241,14631510227),(1242,8486484121853924925523),(1243,8929260079443331440723),(1244,138550948626493),(1245,1035930179346415677),(1246,1089973374874959933),(1247,842269348726947979),(1248,9298244509318241452204),(1249,102816149790859),(1250,9334975834338937225364),(1251,9150670557827942449320),(1252,16711983288),(1253,132505715417264),(1254,8855414550312466382990),(1255,131955691233424),(1256,47834058006560),(1257,11585037196439035699226),(1258,8634058125027579388042),(1259,8634058125027579117706),(1260,833263249520951440),(1261,1085463729074946190),(1262,932356186829086859),(1263,1135037413930401964),(1264,226503422312480),(1265,623997044361407791257462669479),(1266,1085463729074913426),(1267,2170465435547780508135207559380998),(1268,13872496542212319518776),(1269,13208332681418425950255),(1270,11142315338119445266446),(1271,1117021357562339383),(1272,114363101986951),(1273,8633913992245169733770),(1274,136349642858551),(1275,9150639005139001606187),(1276,51683221176352),(1277,1878064824006098994),(1278,8523413693231168536710),(1279,1441184319573041169),(1280,1094503917571063974),(1281,1053944579802652841),(1282,8892393606303452627088),(1283,423364756406353958),(1284,7933036814229268979851),(1285,1441218404903419936),(1286,13651108582383788974135),(1287,1117027414004408500),(1288,69823804979453883109982342),(1289,103915594293390),(1290,96218677321870),(1291,11585073225236054728730),(1292,932341341542989959),(1293,127008760971335),(1294,8892272009660383592600),(1295,1103514963975757970),(1296,995415378779332754),(1297,13355960682153647882282),(1298,9335169526511208620205),(1299,56826586155609843855182518111602556934),(1300,131955220938833),(1301,108208048306936699987705926),(1302,138548934844507),(1303,96218408665137),(1304,131953073455153),(1305,131951059410991),(1306,170435509944375),(1307,114363102093451),(1308,94018982756491),(1309,114363102478511),(1310,1080963428250878096),(1311,74962293209726508034818248),(1312,136351858401432),(1313,113813011087495),(1314,1026942225236975816),(1315,5111783787408652626005325860470984),(1316,136903694680169),(1317,136903694032953),(1318,75264635363109006095352008),(1319,75264487681039784630943883),(1320,129204361674891),(1321,1914089222441615402),(1322,113813011087535),(1323,9298280542513307254996),(1324,87971266175115),(1325,9187527987483609186358),(1326,136905573990569),(1327,51683221241888),(1328,423388948615282714),(1329,8486322025257252274310),(1330,2028466291749516060052333485178886),(1331,127007620407462),(1332,1044962122311000233),(1333,9003002018100078502036),(1334,1121528813870252208),(1335,396364601333694496),(1336,47834125090841),(1337,931027632500442595834974175257),(1338,76171219020335037466517712),(1339,69823878608786598065922194),(1340,1135044011537080521),(1341,1085494518957400233),(1342,12322888959833657188366),(1343,1035925232752582790),(1344,113813011087499),(1345,9187577559523492823249),(1346,123616539322239865447612450),(1347,10335928353),(1348,114363102445743),(1349,51683221241881),(1350,8486466158589753508040),(1351,238047958810662),(1352,8486475169637500305608),(1353,819750800968704143),(1354,995410430440046736),(1355,8486331036855090659496),(1356,175925887434777),(1357,13208413754460270772294),(1358,1121523315976634537),(1359,9298262516566905512115),(1360,1121523315976364201),(1361,18112759891526742782501747786997104674),(1362,8560329705974331457736),(1363,1040455772629491847),(1364,1121530463808970968),(1365,8671005660219488985293),(1366,1080992019110232231),(1367,842273196279382070),(1368,1630361895557636173),(1369,1058460275534053515),(1370,932341891634348177),(1371,132506990485680),(1372,9298244509318241714379),(1373,73752592536779443454320793),(1374,810743601982406702),(1375,12322934004626561294410),(1376,1040450275608510671),(1377,1121528814205984976),(1378,11806425144171730042905),(1379,8486331036855090684078),(1380,132502963167313),(1381,69521130771167260804972683),(1382,579425459663930110651060027592),(1383,423369154452783121),(1384,6775131975356348764950071230414920),(1385,1116978479696125980),(1386,1666466560019808338),(1387,136905572950073),(1388,2271889873848535090615370251567138),(1389,1049465169229701254),(1390,175929981108249),(1391,1540294300586934359),(1392,75264524642109967228846280),(1393,481935743771099215),(1394,1040428282691272873),(1395,1085497266528559277),(1396,517965640301740119),(1397,1540279456911450119),(1398,8523422699330979070151),(1399,788210208669253766),(1400,1103514961828012178),(1401,972895730300936330),(1402,118761684885575),(1403,9187564043225576104141),(1404,1139536064882999453),(1405,981897974504890385),(1406,1085492868750647503),(1407,12322848430735546228806),(1408,1103507267192979656),(1409,1117012564556595289),(1410,122407428963142850071593026),(1411,1044962122311327951),(1412,981886983817895994),(1413,1085495067505270953),(1414,13318999609771288756258),(1415,113812742340747),(1416,127008761258150),(1417,1089990971021205705),(1418,8486479672687237652682),(1419,1666466566462398514),(1420,9187564044322335940742),(1421,9187577548526832779416),(1422,238056682946592),(1423,9003105606939157668018),(1424,1121521666105204940),(1425,576949579437753854169768378502),(1426,8560329705974532849870),(1427,1950085030084952078),(1428,9298280542513911234761),(1429,9187568539678377894089),(1430,1139547610493149365),(1431,1121528812259319953),(1432,297137347494716228791800496162),(1433,522480785271013458),(1434,111229698818183583326920775),(1435,1612416766616059942),(1436,1121515068766748853),(1437,936862535503929483),(1438,1121523865061089449),(1439,9335174030111171870889),(1440,1139543212648366256),(1441,14429536280),(1442,125908511481958),(1443,12013617286),(1444,4243165518152600313888),(1445,8633913992245169840270),(1446,6774904225824438227951665614864398),(1447,842269349196734606),(1448,96217066496016),(1449,114363102445713),(1450,1089990971155439762),(1451,1040450275608486035),(1452,119856968712225),(1453,968370136682676358),(1454,8523413684433464967302),(1455,544750442739634438176733528204),(1456,11585037196439035723823),(1457,1630427866859126826),(1458,127007553347719),(1459,968357492030488600),(1460,12282052632),(1461,1040455773166624934),(1462,120407261847691),(1463,138553096110173),(1464,5111736709112615321188628100038700),(1465,6936818044912748806298),(1466,8486321992267675230262),(1467,170427993604121),(1468,1040457423172321486),(1469,1040455770549117063),(1470,11812593799),(1471,117112015798416),(1472,100616790687878),(1473,1585329197416046624),(1474,13577348635934797389872),(1475,13577348635934797389871),(1476,1121528814205984944),(1477,1896078671618916402),(1478,9335174027362191507637),(1479,12282323082),(1480,1040432681274704047),(1481,13355929156955920621615),(1482,1121523315976298665),(1483,1040455770481959054),(1484,2089320948200596116642836349575182),(1485,1837532977048485940),(1486,51680737886233),(1487,1117024664621293736),(1488,41210936217135631100410888516589510712),(1489,136349643120727),(1490,136353804386393),(1491,1135035755065368651),(1492,963883580156223566),(1493,1103483076057931942),(1494,8597218685024632193230),(1495,1053925882802675799),(1496,1089954680358510679),(1497,96768768655499),(1498,8929061902373466046630),(1499,128104850071694),(1500,8634058125027780444298),(1501,9298280541963685331113),(1502,1121514518809747640),(1503,1044952773643403353),(1504,136904567341208),(1505,1080977172481056822),(1506,100065826914358),(1507,119311374590104),(1508,10268786742),(1509,1121528814205788361),(1510,1085496714558021774),(1511,1080994218401956011),(1512,12322888959833657434129),(1513,13208386729564038815782),(1514,128106460790951),(1515,1058442681200550027),(1516,138552290705489),(1517,927827294809628700),(1518,8744810635517526139046),(1519,130305752514731),(1520,1026919682631098536),(1521,13208337187767973437478),(1522,599232499111769452597506064552),(1523,16175112368),(1524,1135033563759697991),(1525,614091105974070521880817033383),(1526,4746653365566915461945481910894726),(1527,4746653365566915461932287771361414),(1528,69521130766643865874161798),(1529,16242204843),(1530,1135043460975173737),(1531,247607957310063223079140941863),(1532,12618662935181008764995),(1533,828762946549137542),(1534,828762948495360138),(1535,100617059156106),(1536,1121523863249158325),(1537,828762947891314822),(1538,66497856869815823421874316),(1539,564555066033151200969620537478),(1540,9150404814659709632569),(1541,8671005660219421343883),(1542,113811735830666),(1543,13355924648408021327914),(1544,1058442681200779430),(1545,13651113095330339184727),(1546,124806650757288),(1547,1026919682631073959),(1548,7859263338288086687922),(1549,13872496542763753201720),(1550,1085463728873414798),(1551,1121530462130839705),(1552,1116994424494424089),(1553,2292159898610742275262896285294626),(1554,16242204859),(1555,9298262511619103187123),(1556,1040432681274720431),(1557,76171514217785310546690228),(1558,1396179110363332663),(1559,1121521114201645228),(1560,827014676888993628745944915982),(1561,810742502202212376),(1562,1053941280395296874),(1563,1139547609419391129),(1564,927840490828922958),(1565,8486430115490425069607),(1566,75264524642109965081100456),(1567,1139547611231748280),(1568,8486484121854260568154),(1569,8043483057952845250653),(1570,68915413320611903751454753),(1571,810742502202146832),(1572,13651108582381641228307),(1573,1085495067438088337),(1574,1441214007192444960),(1575,1396148323769171987),(1576,70126220951324129169359015),(1577,13651108587333000773682),(1578,16711983320),(1579,1117024663345430617),(1580,747786514375139103323181146126),(1581,7896030706401398538326),(1582,132502896590993),(1583,8892357563211104788625),(1584,413),(1585,1950125162796302374),(1586,16980459747),(1587,12618469225971206258775),(1588,1080963975791386678),(1589,13761780040724289822754),(1590,1067478468093370536),(1591,6863017558368784269427),(1592,74962256293718159898493070),(1593,113812004118673),(1594,411078048925814595148352666896638757109794),(1595,7342512083313423121744144143638577),(1596,1914089222441812010),(1597,932341891634380939),(1598,8523413693231168536719),(1599,1139543210835968173),(1600,74055635715979087561023695),(1601,986402681496125579),(1602,986402681496150155),(1603,1121530463808970936),(1604,623997044324487282614945054891),(1605,508958440845598752),(1606,15975398314228970872870),(1607,963854442158932054),(1608,3758489632),(1609,321),(1610,4026990624),(1611,8633913992795529773222),(1612,2292159898610926742703633380810786),(1613,1049465169229701263),(1614,4026925088),(1615,11878760480),(1616,1116992772810154000),(1617,423388398120861725),(1618,96723215973965194959642656),(1619,432),(1620,11878727712),(1621,3758546994),(1622,63225878470681),(1623,32989308665882),(1624,4243174508307478405146),(1625,1396172513092231215),(1626,1396179110363324454),(1627,15052993575241854238749),(1628,891425031574052344718489354278),(1629,9187564045425673085073),(1630,8633778846318163615771),(1631,136904768684089),(1632,238048025960486),(1633,206716307021912),(1634,239463481981592669126841087404179244443332902970982417),(1635,76473745672688417816322255),(1636,1121528813870317752),(1637,503637843795665278203456558679590902759458),(1638,423388397919535130),(1639,76472675437228434505547921),(1640,11807051246225364213792),(1641,16617236436735065265426545372020670498),(1642,4464621024276342235168),(1643,11142099159290017587214),(1644,10470162465),(1645,99516071166090),(1646,108202698242195238399959087),(1647,1693419987324821559),(1648,13208332681419566997542),(1649,1117005969499996217),(1650,123616354661145993307029538),(1651,138555109343321),(1652,616566986015761329823170355353),(1653,111829881506892948957519927),(1654,539769061058762446553242501160),(1655,594245071879327059109264850984),(1656,122407096840672632358789126),(1657,1026919682966642856),(1658,108203104088588605979025455),(1659,9150639005135377129515),(1660,8855491099955487432747),(1661,131951596797985),(1662,1116994972370542650),(1663,1117005967486820430),(1664,1139547609419407541),(1665,106394770212921211372634144),(1666,138552827641945),(1667,871585959134056320822714023968),(1668,871584749913088801010831032352),(1669,1035911484024758359),(1670,8043708236831480209423),(1671,1080949682677350433),(1672,62870636653077122505597064),(1673,515043206896254624415253381260),(1674,1089984369185931345),(1675,1135035761440448555),(1676,76171219020334484220641449),(1677,1053959970750283865),(1678,963872585039945786),(1679,8117553800061904306330),(1680,9150512881256066572303),(1681,846779545692618803),(1682,1134992874111721499),(1683,623996742056120815379632816184),(1684,8486484108109022879815),(1685,846820508149126330986011484239),(1686,571997215260455925765106925736),(1687,8486484144393913065499),(1688,74962256293718160435437736),(1689,8671005660219421614219),(1690,138552827387993),(1691,70730757467960454830981289),(1692,487301631484064890391735115939970007236679),(1693,18777475348516194467834805788690710562),(1694,138548129701969),(1695,94907170881870340119027738),(1696,1117010367815032890),(1697,1117012562409136157),(1698,824255500577480843),(1699,623996742056120832423875035192),(1700,12322934004626561294350),(1701,36574175471422334178689049),(1702,5608467799828595679289),(1703,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14bc39586eb1261 0x354e0b18b509aa3 0x351e6a382fb0f91 0x2e826aac1610f61) (w 0xbec05d4ba19a9a 0x351a6a6c8a50f72 0x208c3814d4781c2 0x58c3f0879f01d6)) (q (w 0x19446a34d5782b6 0x356e32888649ab3 0x1b9413382fb0f0d 0xbec6a842678ae6) (w 0x99e13387bf1222 0x1e843ca8ae90f2d 0x316e0748c5a9223 0x3546092811d0e41))) (q (q (w 0x35343898adf1379 0xaea6aec9051206 0x1b9417d87bb0f66 0x229441687dc8dcb) (w 0x35742fc86e510c2 0x99c411864f04ca 0x351c07a802b174a 0x99e0708d590076)) (q (w 0xbe417a854b1545 0x2e1c21888ed11de 0x1d444a187331262 0x241c3bf89030dc6) (w 0x1e1a372c57304ca 0x58c0b080e114b2 0x23be133882d82a2 0x12ec15d86111239)))) (q (q (q (w 0x2e1c47686e50a96 0x24943a88733086a 0x15cc13289070efe 0x3ac37b46e58076) (w 0x23b647786e58dca 0x3ac48ec0e10f55 0x23b647788ed02c2 0x1eaa133c2670dc9)) (q (w 0x1e9a372c0bd18b6 0x56c477c11b01c2 0x23b41338aa382c2 0x58405e891c970f) (w 0x23b41338b8718b7 0x1e7c5198cc484cf 0xfac49984f71046 0x21cc407890f14be))) (q (q (w 0x22a448386e3116e 0x12d44ac88f890e7 0x193c43948ed85a2 0x351c432803b11da) (w 0x1c0a439c2671ab2 0x355c133887301d6 0x2a24441426784ce 0x128456f83730576)) (q (w 0x1c4c2128cc30ff2 0x24144878c8b0eda 0x193c6a64873920e 0x2e94328802b10e6) (w 0x99c6a380f501c2 0x23b6635847c90e7 0x12d44acc0f50055 0x31ae07487aa970f))))) (q (q (q (q (w 0x2fec0c281891841 0x130c3724c2198d6 0x54448946e5896a 0x24760b0891c98d7) (w 0x21cc13380eb18d6 0x2f40708ba098d7 0x4ec4398c6b1546 0x21ce4398c6b1546)) (q (w 0xdec2128a89110d 0x315c250890f06e6 0x241407a87131132 0x99e43982671192) (w 0x15e25d0c6811a7d 0x2b744198909065a 0x2b7648386e305f6 0x21cc13380e119f5))) (q (q (w 0x21ce32888e284cf 0x11ec2bb857519a5 0x10e428885e513f2 0x31ae48387510e46) (w 0x31ac3d1816714b1 0x22fc43b8817115a 0x1f94481832b065a 0x236c1328869026a)) (q (w 0x2334471864f106e 0x1ca241bc26710e6 0x99c41b8c6b81d6 0x33161338872906f) (w 0x10d423a82b11845 0xd4c52f8ccd0daa 0x4d40888ca30a2a 0x241c371832f09f6)))) (q (q (q (w 0x1442158c9050e3a 0x1e0c0b287a3174a 0x1f9448387231226 0x22fc43488ad0562) (w 0x20dc07a881710ee 0x11d61338cc511b6 0x179427c84f71a75 0x11d4445842b1706)) (q (w 0x205c47b832d0656 0x1d4439188bf10ee 0x21a446d88cd120e 0x11d613388ad198a) (w 0x11d413888230f45 0x205c45682b10fca 0x331443488bf10ee 0x238a23ac26711b6))) (q (q (w 0x31ac13384750c9e 0x1b56094847584ce 0x22b4158811b0fc9 0x21a445f8877102e) (w 0x236c23a86d50256 0x49439446d584ce 0x20de23a82670daa 0x205c15881190fc9)) (q (w 0x22b443488bf10ee 0x11d436a872911b6 0x1ca40938267106e 0x11d623a82670daa) (w 0x1b5609281290e51 0x1e8c07588230e51 0x11d40ad81630fca 0x3845d2426784ce)))))) (q (q (q (q (q (w 0x24e241bca5f08eb 0x10943e987350112 0x2414487837f0e26 0x1f743ea87e3096a) (w 0x19445b748f789f6 0x348a41bc8371273 0x14d45a481a7067a 0x20bc41a8831104e)) (q (w 0x1f1439a87b6834f 0xc3421082fb06e6 0x24443758711084a 0x69c336877f121e) (w 0x1bf40278165174a 0x69e41180890ce2 0x340a19ec4950289 0x209e48387230ca2))) (q (q (w 0x9dc09086511039 0x69c4e1804f0dbe 0x195c41b80890ce2 0x2e94411882704ce) (w 0x22220d3c83701c2 0x196c0d346df86f6 0x48413b88a2834f 0x82404389c3142a)) (q (w 0x48456788288243 0x69c3dc879705f6 0x99c41b882301c2 0x1944470412181ea) (w 0x209e328889e834f 0x192414c651115d 0x13c59d40658876 0x20c603b8c1c905f)))) (q (q (q (w 0xa6241bc0ef1841 0x2ccc302839f0c26 0x14d422b849d0156 0x227c47088cf12e2) (w 0x330c27b84f911ae 0x1c4c52f890f17f2 0x1dfc3ae88fd120a 0x244616882999a6a)) (q (w 0x244259dc45718a5 0x48441b83110ca2 0x87c1a941218cb6 0x238443c8b7106ae) (w 0x242448b86e309f2 0x482488c90714be 0x232a090c8290cae 0x1b7e56f84a10dbe))) (q (q (w 0x204c1c0839f14c9 0x232c56f84a1093e 0x23f427c8cc315be 0x1dfc52f890f0e26) (w 0xac25a8031120a 0x340a414c12101ea 0x3843e44b49921a 0x206c43c8add17f3)) (q (w 0x13e427b84b510d6 0xac25a8a5f0c96 0x2b7432588ce95bb 0x48441480f515bb) (w 0x200e40183709053 0x1ada60ec27b1a89 0xac482871301d6 0x20a441b81211052))))) (q (q (q (q (w 0x48456e8121170e 0x335a35bc829106e 0x1bd4473867900ce 0xbd417c84210df2) (w 0x24441b9839f17d2 0x21ac40d88790e6a 0x13e421288e11186 0x243c38986b909ee)) (q (w 0x12d4482866d14be 0xdb41fc8a3e8cdb 0x20a6406841d06ca 0x2dc433c82f90c79) (w 0x10ec40148378c26 0x3843dc480386d6 0x1db42128a731223 0x12d4483890f0dc6))) (q (q (w 0x1adc51fc2670056 0x227a090c0f50242 0x197409046b7893e 0x345c51188d695bb) (w 0x1ada511c8cf11c2 0x1c4c279844d01ea 0x1ade52f84f5120a 0x1cfc35b83bd1445)) (q (w 0xec09086590efa 0x3a467346b795ba 0x1adc25a802b1447 0x118457e46b795ba) (w 0xaa5b8c671083e 0xdcc4b8849d08ce 0x23145b8841d0116 0x85c41b4467889a)))) (q (q (q (w 0x10a413e86f90b26 0x1204233888d17b2 0x230c279844d1666 0x235c29a88791036) (w 0x1c4c483876d119e 0xfac21284f5120a 0x18dc41b86aa88cf 0x167c2d28571043a)) (q (w 0xfac23383bd1572 0x14d43b6873f084a 0x241c3be8a5f121e 0x206c43c88e111ae) (w 0x175432c88c3119e 0x99c0908add0d6e 0x119c56e8b8688cf 0x119c327812088cf))) (q (q (w 0x1072090c1210caa 0x4a4090446795fa 0xc4414c88ae8b27 0xa640928c208533) (w 0x197c09082d10b26 0x4ac09389708533 0x196c093c1210532 0xec4188b488533)) (q (w 0xac51f8c0b0cda 0x49c133804b008a 0x2e1c07a82990242 0x4645b742998532) (w 0x48414c897114be 0x196409082990dca 0x30844ae4127824e 0x164e32881268533))))))) (q (q (q (q (q (q (w 0x164c09788f7147d 0x4be52f80f50242 0x109424e83731051 0x243c22b87f70e26) (w 0x1bdc14c837f120a 0x4bc08d87ff0df6 0x164c5c382670242 0xa6657d8796825f)) (q (w 0x193409080bd025d 0x114338412f824e 0x193c0974593809a 0x4be32b8127824e) (w 0x192c4b8811b16dd 0x2f401584b514be 0x3d409781270242 0x1e1a090c1270caa))) (q (q (w 0x2472093c16302c2 0x484097c0eb105a 0x4a40ad8d508cdb 0x4845518c5a8d57) (w 0x14d460741218cda 0x237c32588e28cdb 0x3845d28ae90d6f 0x48445680f5113a)) (q (w 0x1bbe22d86ee8dcb 0x128424f838106f2 0x243c52f871307d6 0x21dc40b88df120a) (w 0x227401888cd117e 0x195407a80e1174a 0x1b9409781210e52 0x110c642412f81d6)))) (q (q (q (w 0x6dc04889f28dcb 0x20b60498aee8123 0x51230fc2a10c3d 0x384187483181ae) (w 0xc3e0c4818517f6 0x1dd640885510ee9 0x17ba41bc27f1a21 0x32a44ec5510aa6)) (q (w 0x22455940cb923e 0x2bcc0bf8b6a918b 0x6d247bc38f16ae 0xbac61641b58582) (w 0x241e2dc89148583 0x1f0a48ac28b0d79 0xf8248ec79f02ba 0x6142ca491f800e))) (q (q (w 0x20e44264a3f82f2 0x2c9241cc83f0f1e 0x7545dd4aa38b06 0x2ace61e85830ace) (w 0x1c0a56eca830cd5 0x298a574c1250252 0x14744574afb8412 0x22ba5a4c8d7111a)) (q (w 0x2f742f94b579a4a 0x2e1e071830896e3 0x3cc5ddc0ed12e1 0x30860b1879297d3) (w 0x1e72611c1630f2d 0x5843e04c5382c6 0x321607187c898b7 0x24be04b81a3125d))))) (q (q (q (q (w 0x2932662c58f1679 0xcbc4f04a4d98aa 0x334e13e825893c3 0xd420f4c27d03d1) (w 0x4dc1ab4cd784ca 0x34462158cfa9a07 0x348e3cd81a30f1d 0x1f268cc18b1a31)) (q (w 0xa044c0407d8376 0x1bb41c24d2584fe 0x34ee41187aa870b 0x34fe1ca81bb0add) (w 0x21326a2c20902f5 0x1dfa6a3c8c90346 0x25c4a4477f812e 0x25c4868d089293))) (q (q (w 0x298604b8a60921b 0x342607b80ef02f5 0x14ba24ec0970939 0x25c295452f812e) (w 0x24ee04b893a8a57 0x139a274c09709d1 0x25c27244e7812e 0x14b604b852c89cb)) (q (w 0x1282294c0970a51 0x25c25144a1812e 0x127e04b849e8947 0x250a275c09709d5) (w 0x25c2084943812e 0x104e04b84128823 0x297a20ac0970829 0x25c4d54a5f812e)))) (q (q (q (w 0x144604b85109357 0x1df248bc097122d 0x25c482477d812e 0x1e0604b8780920b) (w 0x242a568c09715a1 0x25c57f490b812e 0xf3e04b83ce95ff 0xea056c0970159)) (q (w 0x25c487403b812e 0x246e04b891a921f 0x1dba599c0971665 0x25c545476f812e) (w 0x2e7604b8b9c9517 0x2d324fcc09713f1 0x25c4b54b4d812e 0x1c9e04b872692d7))) (q (q (w 0x328a4bcc09712f1 0x25c0574ca3812e 0x281e04b8a06815f 0x2e624c7c097131d) (w 0x25c1204b99812e 0x333604b8ccc8483 0x4d23bbc0970eed 0x25c66a4135812e)) (q (w 0x240e04b890299ab 0xaea658c0971961 0x25c69342bb812e 0x2ee04b80ba9a4f) (w 0x172a695c0971a55 0x25c68345cb812e 0x242604b89089a0f 0x4823fcc0970ff1)))))) (q (q (q (q (q (w 0x25c5674121812e 0x1b7e04b86de959f 0x322a133c09704cd 0x25c3174c8b812e) (w 0x249604b89248c5f 0x4ba158c0970561 0x17246154097812e 0x4be5c48c870b06)) (q (w 0x1282615c2570075 0x1c3614d4d8e26 0x1c9a1a3c347151a 0xdec45946c38222) (w 0x8601081c28e4f 0x95a6abc0671009 0x225a64dc2531936 0x210a618c3c51862))) (q (q (w 0x3376452888f19ba 0x356625e84c10df1 0x25aa6aec2cb0611 0x14ba4b5c3c503ea) (w 0x2eac3234d5f92ca 0xfc42f14d6185fe 0x10c439187510a5a 0x191c2c68b009ac7)) (q (w 0x13e42964b018c92 0x2741424d65884e 0x359e0ee8540813b 0x2eae17f8bab190d) (w 0x25fa6b4c1cb0485 0x17245734d6b8b92 0x35b63108aa895cf 0x8c6561823114d9)))) (q (q (q (w 0x2e226b7cd5f0619 0x9fc4bf4d718b86 0x35d60fa88e49ae7 0x31d2598c1d31661) (w 0xcac1a84d779ad2 0x7cc33a818305ce 0x9140cd81a103da 0x19d637586b9048e)) (q (w 0x35e603d80750df5 0x14a46bdcc610e45 0x37c41186fa9afb 0x1f8c3d08d7f81b2) (w 0x5840ad81630f8a 0x35f625a8d7c9b03 0x37c6c1c0d90df5 0x4fc478810a9b0b))) (q (q (w 0x361e20e88888217 0x276a6c4c3730941 0x324c1a84d8b810e 0x2676006899c9b1b) (w 0x4fa6c7c5b50cd5 0x242a029c0530236 0x56c1584d9183ea 0x107c03280508563)) (q (w 0x364e4c484a080cb 0x112a6cac1b90add 0x66412a4d97813e 0x366622b8a6084ab) (w 0x301a6cdc45709d5 0x2f34603c00f0016 0x282404989f2979b 0x367e2548a889b3b))))) (q (q (q (q (w 0x368641786510425 0x84c003808b17e1 0x8a43354bf1841e 0x2b0c5554da38b92) (w 0x2aae5e58afd06e2 0x17d42e3858d1599 0x2b364c885f314da 0x1904335864d068d)) (q (w 0x2b342c685830bd2 0x36960b6814e868f 0x32f64538b611979 0x2c8436c891f1629) (w 0x18fc4a6491f901a 0x1984321494d8cd6 0x369e5d68642962b 0xe642344da99552))) (q (q (w 0x19e2234c6210733 0x16342fa4dab84d2 0x2a7459f853a9b5b 0x146a59fc58f0ef6) (w 0x36be2e483f70c42 0x215c29d85df1109 0x1b8c35886510c9a 0x97413b8825061a)) (q (w 0x146c5c487931842 0x160c6b68c390b92 0x2aa430c8623167e 0x25f22efccc905ca) (w 0x3c00585c701ba 0x8c45618c150022 0x155431185df15fa 0x177e5548d6d167e)))) (q (q (q (w 0x167a412cb150bdd 0x1ccc39f855b0ed6 0x25fc29a877f0efa 0x16fc61a88b30c96) (w 0x163c2b885b50b92 0x584619459f904a 0x2fec172830306ae 0x1ccc2ae81a30eb2)) (q (w 0x2af4630877f0dc6 0x2c00780110ae2 0x1d66325897f0a6a 0x1ccc2ad83731511) (w 0x25fc29a85710efe 0x2c39687590c96 0x163c00780110c9a 0x163c45985d5113a))) (q (q (w 0x167c2f9825d104a 0x18845c386468eb3 0x2b2c1ea80f506e2 0x1d640c38089083e) (w 0x2274412858d0b1e 0x2ed407783468ed7 0x29fc32586510c9e 0x263c41d4abd8be6)) (q (w 0x1b1a58acc5910c2 0x2c54033842101da 0x2af401d878112ee 0x193441282770ed6) (w 0x17cc12e875915ce 0x213a3b5c6510b3e 0x157c2ad81a30a6a 0x21245ce87be957b)))))))) (q (q (q (q (q (q (q (w 0x68c55e884a970f 0x19c4f84abd8abe 0x19443c08977162a 0x193413b825d0076) (w 0x167c3ac876b0be6 0x193c1a38ac6962b 0x17cc35d827715ce 0x2b1c32882aa958f)) (q (w 0x192c3b58009162a 0x167e412859f0eb2 0x2032273c45709cd 0x193c3328acd14d6) (w 0x171c1b885e90592 0x191c2df889d0b1a 0x1d66412859f0c46 0x2e1c1b987331579))) (q (q (w 0xec04184210efe 0x193412e8d9d0506 0x1aec0e187590be6 0x6442c78571068e) (w 0xb1c32782ff186e 0x20942cf86230c8e 0x128a1a3c64b0ca2 0x224641459f88ae)) (q (w 0xd1e2ef83468eb3 0x2bf457c862115b9 0x1554663476b887e 0x29ae1948c94904b) (w 0x2af657c8c4513f1 0xbc2563c42513f1 0x1c2c9814f020e 0x4c0b18ace95cf)))) (q (q (q (w 0x2b9a005c0110016 0x2a008c08901c6 0x37c008800b830e 0xb94163830901b2) (w 0x184008830895cf 0xc1409340118322 0x27e427a8011157a 0x2b9c56e876b09ea)) (q (w 0x190c3238a5d0bda 0x109411d88251506 0x193421d843f0886 0x275a008c65118aa) (w 0x96456d8bd5000e 0x24c41286430bda 0x193c32680110076 0x24c16f82588023))) (q (q (w 0xf8407a867080c3 0x5b42c9814e8ed7 0x1dac00783f701ea 0xc0c17f8cc501e2) (w 0x3ac005476b8c8e 0xec3b58089011e 0x10ec21f844300c2 0x331462a864f0c9a)) (q (w 0xb9432185ed1506 0x2094008864705fe 0x274a005c5df068e 0x3d443d40118222) (w 0x31844f0406188ae 0x54c328834790ae 0xc0c1fb87b50fa6 0x190c323858d05ca))))) (q (q (q (q (w 0x33146808c390b92 0x14d40308b32887f 0x1934327888510fa 0x10fc30786191112) (w 0x1862ef800b1106 0x183c2268da910f5 0x1d74300860519d6 0x222414985350efe)) (q (w 0x192c42b888510fa 0x220c328864d0c9e 0x177c0058061107e 0x17946308750887f) (w 0x1dae17d87b48bbf 0x274e55283ab0ac9 0x18d21bcc3790ab5 0x18d63c08c910cfa))) (q (q (w 0x1df24f0c71b0ef9 0xa4c6554a838eb6 0x2b6e38984a2957b 0x3242573c7131209) (w 0x30c42084b1584ca 0x27ee4fd877c970f 0x1e02618c8270055 0x110c2f94c3392d2)) (q (w 0x320e1318c9c98b3 0x1edc06f8823191d 0x294c3c04c8f82c2 0x56c64787d494a7) (w 0x323c0b18794991f 0x331e3718930991f 0x4fa6cec5870be9 0x12bc52f40c98192)))) (q (q (q (w 0x30061638c009b53 0x35763218d5d0c91 0x94a6d8c7430f01 0x53a010c2570042) (w 0x3640b480df0ff6 0x268e26989a28ff7 0x107c21083d115d9 0x10e42964aed924e)) (q (w 0x36d6215852e9b67 0x2862413c8271081 0x330465348418376 0x17d420c85689433) (w 0x74456c456984b2 0x27542a1825895b3 0xb4c65c45438126 0x9742b888fe9973))) (q (q (w 0x332247fc5f30bde 0x243a3f4cc870fd2 0xf145294cc1884a 0xce419b898694a7) (w 0x115c1e284ea866f 0x210c41f884b1b6f 0x36ee0a88c9c9b73 0x1be21e6c3e50799)) (q (w 0x1dca1f2c4b10966 0x1db45394dbd9866 0x265456f4dbf8dc6 0x1dda6e0c4b70a5e) (w 0x32726e1c111065e 0x371e0ab8dc5865e 0xdec6a6cd4d1209 0x372e532849c9b93)))))) (q (q (q (q (q (w 0x373629c81a50ac1 0x2ecc12d80770509 0x1ccc2578a2a80ef 0xdec29a877f1b92) (w 0x36c66d885a49457 0x329a6e7c2ed10d1 0x17244e34a8f951e 0xa4c48549c78316)) (q (w 0x2b9613d8ae49ba3 0x374e250867f1859 0x216c3d88dc110cd 0x112e1d9844a9b83) (w 0x2aaa6eac3b90b21 0x2b3c3d04aab8b82 0x234c0fa8a069baf 0x134c6644dd990ce))) (q (q (w 0xbac17687c511be 0x127a6edc8bd05ca 0x253c4464ddd932a 0x377e13b8784929f) (w 0x22144418b3b10f5 0x2c6a59dc87d1112 0x12dc3c34b1b953e 0x22bc6828ade9bc3)) (q (w 0x379607882a49bc7 0x229a2cfc37b0b3d 0x379e45587378e6e 0xcf654f833d184d) (w 0x135c58d848f0289 0x38407a833900b2 0x1e142c68de50252 0x272415388210b1e)))) (q (q (q (w 0xf72247c29d05ba 0x14462f80a50886 0x297a54fc14b02da 0x2dbc54f8a5902b2) (w 0x4a4070829d0cba 0x3840f3836b02b3 0x3794103865b000e 0x2724410858f0f0a)) (q (w 0x12bc15382dd053a 0x37243ca4a9f891e 0x26dc24f47958f36 0x1546d24b1b9b92) (w 0x123c26b8a9f007a 0x3d42c6812901c2 0x20842c787851bca 0xa9c16e829d1392))) (q (q (w 0xf601e814e891f 0x2ec451589b70c05 0x1d7459d8c31175e 0x79c14381590efe) (w 0xdac32e860f01c2 0x196c2478647184e 0x163c3c2803d040e 0x1b1c58781291392)) (q (w 0xa9c41080070fd2 0x379407a829d05ba 0xcf201ec0e102da 0xf720acc33900b2) (w 0x29402884430cba 0x4a462f807500aa 0x81c00380e103ce 0x56401e829d0f0a))))) (q (q (q (q (w 0x123c3238c2706d6 0x20842c787850cb6 0xb744e4829d054e 0xf63288de50252) (w 0x544411893914bd 0x27340948089029e 0x1b6401e84af0112 0x56607a8de5000e)) (q (w 0x19220f3c089137d 0x3304210429d8d8e 0x54400382dd053a 0x5640948089029e) (w 0x34120accde501ea 0x3d4070829d8ca2 0x353444f415982b2 0x15bc1b986511a0a))) (q (q (w 0x38407a82e102b2 0x22620acc2a70a76 0x2cec58d8c8f1916 0x24143bf87130eba) (w 0x1c29d89fd053a 0xf40ac80e101ea 0xa1c15382e11bca 0x180c22b8de6807b)) (q (w 0xa76695887c82b3 0xf632e865b0079 0x2372153c48708dd 0xa9c32342dd84ca) (w 0xf6c29d433d96aa 0xeda247cb6b0ee2 0x2f021dbc00700aa 0xc22301c9c90606)))) (q (q (q (w 0x186c40a8c8709a2 0x146e0c581910a36 0xa8430e8b1f0ad5 0x1e1610b89808ad7) (w 0x332424689cb09ad 0x12dc25047e9990e 0x26fe05e895a9273 0x2ffc699820d1361)) (q (w 0x164a4e5c09301ea 0x26c42c949cd800e 0x12a436c45938096 0x261c0d78c969457) (w 0x108c1fa8420835f 0x2c6e0428420953f 0x1272556c5631559 0x12d42954b1f889a))) (q (q (w 0x2ebe01e82e296ab 0x2eba5e0c58f0be9 0x2a613c1b30602 0x31b2005c4071642) (w 0x99467c4c318aa6 0x31b60948d5098bf 0x362a477c8ef16d1 0x59c0294d2b8406)) (q (w 0x1fee07187fa80a7 0x29d21dbc18b076d 0x2b2c546489d913a 0x7f60b981fc94eb) (w 0x164a565c54915b1 0x24c5f74045808a 0x25362e3894c8b27 0x291a377c35d0ddd))))))) (q (q (q (q (q (q (w 0x8746ba4a4798aa 0x11a631f846895b3 0x482515c0271455 0x64409741218c5a) (w 0x1160038044825f 0x11a234dc2ff0d35 0x18b469344698c32 0x29b428d89a48c33)) (q (w 0x97c565451b9712 0x1c4918af2934b 0x28445b58023071e 0x23cc2e6841e8047) (w 0x181e30384ac8b9b 0x2e1c2098d29111d 0x2bce0cc8bae9247 0x1e7a1d7c3af1559))) (q (q (w 0x37543224aad80d6 0x2fbe682890e970f 0x243a1eec3f507b9 0x5644db43f597b2) (w 0x14ba0acc9fb0eb6 0x214a4dbc4991a0a 0x1b7647187c90dba 0x349e3d882fb10d1)) (q (w 0xe561ca80250add 0x34660df81d51a31 0x2cf2102c2050041 0x2e9c4574d299642) (w 0x223446e894f1a67 0x35466e7883a929f 0x35d642682ed11b5 0x362e4458c8b11b5)))) (q (q (q (w 0x1ed44458cff1a95 0x2b2a6a5c883110e 0x9ec6ef4da58af2 0x1c9417b83569b9f) (w 0x131437a86f90306 0x377e215888c9bab 0x5ac1d84de58bca 0x243a053c0a7014a)) (q (w 0x4244ad416b82be 0x122c47884029bcf 0x14ac68885288807 0x344621588648917) (w 0x1da5e0c27b1781 0x5943ab4077841a 0x37ae5188c9c9bd3 0xc6401c821903f9))) (q (q (w 0xe9406341fd8636 0x7b41968462818f 0xc8c12b421984be 0x37b60dd825a874b) (w 0x19aa6f7cae715bd 0x199444e47cd8f9a 0x1b6c50b489d8bde 0x212c50588d48db7)) (q (w 0x37c632888669417 0x10426f9c9190f01 0x14d454d4df5878a 0x37e619787d29bef) (w 0x1ee26fdc1f51109 0x31346ba4dfd85d6 0x9942f14dff86a6 0x108402488f69c03))))) (q (q (q (q (w 0x156a35dc6bb0d1a 0x2fcc2b74d399a72 0x38160b187a29c07 0x243c5ed84fb0531) (w 0x17e4594429994be 0x74c0e5855c9653 0x2e241ff8a6c97b7 0x2aae1b58aaa9c0f)) (q (w 0x36b61b88afd1b59 0x584704c15b0f4d 0x218c29a88609c17 0x2dd65ba884a9c1b) (w 0xa2707c4b5121d 0x7d449640298126 0x37c06c82b89c23 0x259a15cc95118ba))) (q (q (w 0x24bc3bf859d0e66 0x16761bd8c33082a 0x14c45c481d51879 0x5443ab8cd883ab) (w 0x32bc5fb87769c27 0x2fae5f5825897ef 0x1d5a0b5c42d02d5 0x115c4574caf803e)) (q (w 0x22ec60988909c2b 0x22462a685471142 0x32420acc1590ef9 0x945d74a319462) (w 0x309632b8c249827 0x20a24f8c01f13e1 0x1c048482995fa 0x1c0458afa8123)))) (q (q (q (w 0x121c1ea846695f7 0x119e4e484ad1602 0xf5402b882f00a1 0x23ba02bc079146e) (w 0x63451e48ef82c2 0x99431a890e947b 0x159c0f285948c6b 0x385e25a80ba83cb)) (q (w 0x386607580f10e41 0x386e08d81190e51 0x3cc5a1815f0025 0x181c4c6415f81da) (w 0x132440883710756 0x2054554877b06e2 0x160c5f38e071642 0x305c60a85308757))) (q (q (w 0x181e54f83708993 0x26362c78b0b0c91 0x8a585c2710f49 0x208c5ad4e1d968a) (w 0x2d143034b5b8102 0x9c4fe4607871e 0x2fce5f98e031c3f 0x380e0dc8e1f1b29)) (q (w 0x387e11482351935 0x95c0db808718d5 0x27dc0f5825d04a6 0x388e0cc82da9c43) (w 0x1b2c428825d04a6 0x36ec4a84e25994e 0x4343d1829b04ba 0xa6e4fb8869062a)))))) (q (q (q (q (q (w 0x3892713c1631939 0x7ac14d8e271c42 0x21a418a831713ee 0xc5609486fa8537) (w 0x3cc41180ed0df5 0x23404386fa862f 0x37c18a814e9c43 0x168a18ac0d91af2)) (q (w 0x109c6d247eb8fd6 0xaf410f8481074e 0x324448b8909121e 0x21d44098c950d5a) (w 0x1f1426182fb02c2 0x369632788e09af3 0x35ae5978d6b18b1 0x243a712c64d11c1))) (q (q (w 0x19e437a8d590852 0x97c130832b11ce 0xbac0b08b9d192a 0x1d0c04187ea9c53) (w 0x16d446981f50f02 0x23642218c591322 0x1fae41a82eb162a 0x22243f5825d1739)) (q (w 0x23840d388671c52 0x21d440984f709f2 0x1fae0b088351176 0x19e40d182b305a9) (w 0x98453686f91196 0x1094213825d04be 0x237c25e84c10cf6 0x1dfc4fc8b9d192a)))) (q (q (q (w 0x21d44098d7914be 0xbac58a88d91176 0x31663e28161106a 0x237c257843f11c1) (w 0x2c5446c86ad14be 0x31640b0883505d6 0x36943e288ab0fd6 0x8c4596897e8fd7)) (q (w 0x238453988df0b06 0x29ec375877f11fa 0x584712853b194e 0x2cbc6b98d6a98b3) (w 0x1bec16180529ad7 0x35ac17f829f152e 0x237c59780f10382 0x1b8c47087e314e6))) (q (q (w 0x318427a84fb11fa 0x110c62c8a5f0efe 0x353a029c8ab02c2 0xcb410d886715e6) (w 0x237c37c86790587 0x13dc27c8977086a 0xb9417b82fb05e6 0x240c52f8781121e)) (q (w 0x204c02988d9162a 0x58441a88bb10ea 0xb0c6ea40539156 0xbcc4bb86e31ac6) (w 0x240c3c08c6105ca 0x21d44098265162a 0x12f40b088351176 0xb0e26188df0982))))) (q (q (q (q (w 0x2fc1628baf0555 0x332454b86470382 0x236403088e0897b 0x2ec426188df0586) (w 0x1f142038053095e 0x14e3f5884f1b4a 0x188427a84af15b9 0x109438b89f9121e)) (q (w 0x97419488e118fe 0xc041ab8a9912fe 0x58445e82e505fe 0x2f9256ecc610dc6) (w 0x2b744bf812f0ca2 0x22242ea8d7911be 0x1f143f5884f00a6 0x160411e8be298b3))) (q (q (w 0x34a439c8a531136 0x17dc4a686a30b6a 0x13d427b84291196 0x297c4878a7b0e2e) (w 0x12bc29d88d30c42 0x163c6628b410c8a 0x1ccc45e88bb10ea 0x24144b18d650efe)) (q (w 0x98412e88df0baa 0x161419a46a3906a 0x193452f88d309f6 0xabc680869d095e) (w 0x204c19486a318b2 0x2b743c087431176 0x35942ea8d7911be 0x22240b0890512c6)))) (q (q (q (w 0x22ac3f5884f00a6 0x97447087c51b4a 0x1a8e41a826104be 0x297c48784f71609) (w 0xbcc47386791ab2 0x97c13086a306a6 0x1b8c45d88751026 0x24144b18d6518c2)) (q (w 0x22ac3e28161106a 0x1a8e02988891b4a 0x86c4338af30485 0x1be2121c835065a) (w 0x297c48784f70852 0x24144b18d651ab2 0x97c1218c9c8e73 0x90e3c08977106a))) (q (q (w 0x19e417986a306ad 0x1ce463086e31026 0x2b7412188751176 0x17546bc88df1156) (w 0x1fac42780531112 0x1a8e3e281611b4a 0x253613082f71921 0x23646458bb10585)) (q (w 0x14c444894d0d46 0x58441a87eb109e 0xfcc04d40538f8a 0x27e448780ff1ab2) (w 0x22aa04dc9050d16 0x297c27b82c39b4a 0x10cc21b8d590dea 0x90c33c81830136))))))))) (q (q (q (q (q (q (q (q (w 0xbec179884f11be 0x204c5678b9d05ca 0x98c0b088bb10ea 0x35ba121c8350f42) (w 0xbce0b082fb0986 0x90e02982430f89 0x90c17b81611bad 0x14e41a87c500a6)) (q (w 0x3272121c15d159d 0x74c48343f39b02 0x19f42ef8e010752 0x72c6ec44338f02) (w 0x204c11286510d3a 0x1a8e47082b7106a 0x14c17480e1109d 0x12fc0d182fc8fd7))) (q (q (w 0x1be43678dd9032e 0x1a841888b930e62 0x21d440983350cf2 0x234c02980fb1176) (w 0x3ee3f582b7106a 0x1a8c07d832d1be1 0x11ec27c84fb0866 0x27e44878743056e)) (q (w 0x19344698781159e 0x21d4409826307e6 0x10946c088351176 0x35fc02940fb91c2) (w 0xfcc65187e287e7 0x10946c080fb0f42 0x37c5b68d8281f7 0xb0a219c05302d2)))) (q (q (q (w 0x320c3d040fb81f6 0x4443342c38866 0xfcc34083150fc6 0x1e844698ca702d2) (w 0x14c12e82631322 0x236445588e101f6 0x327441a8d811206 0x360441a82c31b02)) (q (w 0x36437e86fa8023 0xfcc18a89bc81f7 0xb0e008805302d2 0x59403380df01f5) (w 0x14c43389bd1282 0xb0c3d082630022 0x234c41a8ca70d72 0x238432688e10ca2))) (q (q (w 0x204c1a488ec8023 0xfb449540539176 0x9c4ea86de81f7 0x361445586fb1762) (w 0xc5c3ab81191136 0x204411816712a2 0x10bc04d42c38022 0x4445d8875181a)) (q (w 0x51204dc7a11b02 0x46c02c80d70cc6 0x16cc310809b001a 0x150434d897f176a) (w 0xbac17b884f0cf2 0x4445d88130f8a 0x1e8413883570baa 0x26e6c08c610dc6))))) (q (q (q (q (w 0x361418ac11b1225 0x15a218bc01102ca 0xfce2c381b104f6 0x1f12217c24b1381) (w 0xbb417d884f01ca 0x15a604980108867 0xcac33981d108f9 0x252464a88fd043e)) (q (w 0x1d8c45d88130efe 0x1a8e18282ce8cc7 0x446ed8c29109d 0x59401f46fb85ca) (w 0x1f1406682cf0cd2 0x213c59688df05f6 0x1a8a01fc2e5050e 0x237c3e28623019a))) (q (q (w 0xfa334c2ed05d6 0x19a413e85e90b8e 0x4413d827712fe 0x12d431b403f850e) (w 0x226c307862311be 0x15c406680e9059e 0x163457c866a8c6f 0x1f1417d88df0c46)) (q (w 0x213c17288bd0c6e 0xc5c3e246378cd2 0x1d8e46f82fb0dfb 0x213c01f8637165a) (w 0x25fc4de8c910cd2 0xc4412e827704f6 0x1dfc47e83290022 0x1ce421f403f850e)))) (q (q (q (w 0xbdc46f86790c7e 0x204c18b87c505f6 0x226a17bc8bb10ea 0x10fc4658bad0ee6) (w 0x160c412863f08d2 0x22ac17b863911be 0x234c335864f0c1e 0x15c43268af9084a)) (q (w 0x22f42f88ab70be6 0x1dfc47e89050e12 0x19e46ac87c485ef 0x514297826d019e) (w 0x110c4ce80410f42 0x95c20f8213084a 0xf0c44485690b9a 0x193c33288ab14a6))) (q (q (w 0x22f445d88751026 0x234c2e485b50022 0x24144b183bd0b7e 0x16d42df88d30b46) (w 0xcb418889bd05ee 0x1ddc19482b3007e 0x1e043a188e11216 0x2c17d88de8787)) (q (w 0x222418b86830f8a 0x1bec32788ab14a6 0x168c1de83c31922 0x171c5ee88d300c6) (w 0xbdc2da85bf0b92 0xc4445e832d137a 0x1e043a183290022 0x242c01f82b3050e)))))) (q (q (q (q (q (w 0x65a01fc8e10eee 0x168403181c30aae 0x442da85c917ba 0x62c69b42f791a6) (w 0x11a632788aa8787 0x23a224bc625092d 0x160c4e945bf89ba 0x56c65146258462)) (q (w 0x108c02789d68c6f 0x19c40278bb88cd3 0x3b444d46838736 0x95c18b8e211762) (w 0x24842ac46fb8022 0x103c56883730aae 0x70a3b9c4db078a 0xe3c3248a0301ea))) (q (q (w 0x24c3348259075e 0x1bec3b9888901e6 0x237c4d086ed0ca2 0x2ec426184c11136) (w 0x389446983170f8a 0x13e427d88e10fc6 0x4445d887509b6 0x11ec257878112d2)) (q (w 0x17546c0890f13f2 0x1af21d7c8e108d2 0xc5c3f144698626 0x1f1432788ab09f6) (w 0x27e448788df0986 0x45433b46ed9b02 0x1be40f5803f0226 0x1f8c1d080190df6)))) (q (q (q (w 0x13ec6fa840f10ce 0x193c455865109f2 0x360445d88751026 0x25a4376843f08f6) (w 0x27e448784af0f02 0x234c1d788d91b02 0x160c644403f9c4a 0xfe01f88e0875f)) (q (w 0x9744a480e9109d 0x1f1425a889b007e 0x237c6c0890f0986 0x17943a9897e8cef) (w 0x1afc324857103c2 0xb94470825d0022 0xfc12e86771922 0x1d446c0890f095e))) (q (q (w 0x15a420f403f98c2 0x294c2d18889077a 0x23622b4c7810e86 0x345431085111b5a) (w 0x8dc02d866b0f42 0x2e44e28145045e 0x22f40c882ab0186 0x3ac710405b9b02)) (q (w 0x23640f585e904ae 0x16d445585e10ad2 0x2cb4335864f0ae2 0x31843a8897f0c46) (w 0x4432688d309ea 0x2fec69588d88173 0xc5c16180eb0136 0x6445da81b70c9a))))) (q (q (q (q (w 0x16c614809b8022 0x1c4400885410172 0x109463087230efe 0xb9415b8329007e) (w 0x26f452f84f51922 0x32740d38867065a 0x1bf202dc8e11b02 0x16c05cc84f173a)) (q (w 0x360464e81a7137a 0x32740d389bd0ec6 0x226a02dcd811922 0x360435684b501d2) (w 0x26a061c03f0a42 0x15045da897f0372 0x4406188df1a02 0xadc194877f0e22))) (q (q (w 0x12bc4708c9105ca 0x219c19689bd00b6 0x26f405c8d81193a 0x16e0d38d81193a) (w 0x236204dc3a71595 0x18bc2b880b98bea 0x23f46c080c30c7a 0x97401f84250efe)) (q (w 0x10cc09040c380b6 0x4406182e51722 0x30e46f805b04ba 0xbda029c5dd00a5) (w 0x2dc41e1819908d2 0x236432685f30bea 0x198c19586a500a6 0x19ec47e801110ce)))) (q (q (q (w 0x10943c087430efe 0x213c176835304ba 0x194463086e31b02 0x237c02d803f0186) (w 0xdcc2048d8680a7 0x1e82061c3bd084a 0x10ac21c8889156a 0x10940088b7111b2)) (q (w 0x222458d87a0834f 0x1094008842b0872 0x2c841bd889a846f 0x6bc4068d011112) (w 0x193c2f985c90b8e 0x157c1b9823711b2 0x69c0cc81b91196 0x4445e86510c9a))) (q (q (w 0xfc212877f0e66 0x6643288b70834f 0x7ac2d180c30abe 0x16d446988cb0042) (w 0x2f042f9899114da 0x1d0c3bf87330022 0x69c01f84250f02 0x193446940c384ba)) (q (w 0x107c0f583bd0b46 0x22243d0808504ae 0x236421584390bb6 0x1e043a180110186) (w 0x4612e803f084a 0x442b885dd0171 0x97401f842500a6 0x6e4090401180b6))))))) (q (q (q (q (q (q (w 0xbb416c403f836e 0x4600888e080a7 0x17d412c8bd50841 0x2e604f8a3c80b7) (w 0x3252061cc33081d 0x36c52041a78c62 0x373a06dc213030e 0x8de6148b910542)) (q (w 0x181212bca331281 0x19bc378828f08aa 0x16f434e87470e92 0x6411181d10bb2) (w 0x92450383a3006e 0x246465386b917a6 0xfa43be875b0f02 0x42147c5351b62))) (q (q (w 0x195400842a18ca6 0xb0e32b80108557 0x1f0217bc38f0d75 0x9f462543178ca6) (w 0x10ce50080108813 0x115608d811902f5 0x12cc29383bf11d1 0x1c241bd8dc90946)) (q (w 0x104a234c9050e26 0x13941ad806f06fa 0x12cc29384b10a46 0x13dc27c89a086b7) (w 0x201403784688abf 0x15a648287090a4e 0xefa2dfc5bf0a51 0x102c20a83c51b9a)))) (q (q (q (w 0x109c29289a10d4a 0x258c48c85bf0852 0x115c48287810e3a 0x11a21dfc37b089e) (w 0x254408c87ab002a 0x38243dd87a9062a 0xefa00ac151024e 0x543d689050e12)) (q (w 0xefe3dd87b30f52 0x102e079882316cd 0x38241df85bf8f6e 0x2d0c3db43bf824e) (w 0x38240a88315002a 0x1eb42b485be802b 0x1eec3d483bf002a 0x382200ac1271c12))) (q (q (w 0x1dda1dfc1270816 0x7cc08a8675069a 0x109c294434d80da 0x195c6aa452989f2) (w 0x1eec3d987a9069a 0x9450089f2869b 0x20408e81190f56 0x29941a687ad12a2)) (q (w 0xdd41be849b0a52 0x5443dd87a906e6 0xd3622b801108b2 0x1054292803309d1) (w 0x372a1e3c3c711d2 0x10a4213852715d6 0xf1418b445991d2 0xbc41a683c708b2))))) (q (q (q (q (w 0x1c8c38487130e3a 0x1ebc6538c61120a 0x49c70487bb0f52 0x115c00880150f7e) (w 0x34ea00ac3bf0f6e 0x127a18bc0f101d6 0x1c24389871d06b6 0x1ec3d589050156)) (q (w 0x1ea4205814f0f6e 0x5444a887ad0f76 0x127c3db407b9046 0x298438985230816) (w 0x5403d810d120a 0x560938e09062e 0x10f454f805d03bd 0xdc41c38b5280f7))) (q (q (w 0x192c00841df924e 0xf846cd82a0862f 0x54403d8423077a 0x1edc3d5802709b6) (w 0x1e0c205810d0232 0x20c482871d1046 0x49c70480150f6a 0x25ec11e8318802b)) (q (w 0x193c3e4407b8526 0x29ba1a6c0150f72 0x22b21adc37b085a 0x128c22b87b90972) (w 0x260c34743bf8942 0x10f622b84e4878f 0xc6222cc65110bd 0x31442b344b982ea)))) (q (q (q (w 0x148e3658ca689d3 0x159421085ed173d 0x235438388ac8a4b 0x222c033865d085a) (w 0x2043d1865b0126 0x16602c81428ad3 0x73c14982e703f9 0x16fe13b8c1083fb)) (q (w 0x48e1ec85050245 0x176e691806b1875 0x422eecaad110d 0x183400845f58c3a) (w 0x14f629e80108c1b 0x18a230ec5f90c4d 0x17e431546278bf2 0x14ee2fc853a8c53))) (q (q (w 0x11ba304c6090021 0x1194008446f8bf2 0x11b62fc846c88cb 0x197a238c5f908e1) (w 0x17e4156462b8bf2 0x186e30d8010855b 0x283a325c5f9143d 0x17e452b46538bf2)) (q (w 0x15662fc85588cab 0x29e232bc8150021 0x17e4589465f8bf2 0x19d62fc8b2a8cc7) (w 0x291a1ddc3bb0021 0x17e44f146778bf2 0x1ab648080108d1f 0xe3235dcc3f0021)))))) (q (q (q (q (q (w 0x17e45f2438d8bf2 0x1bb62fc8c808d7f 0x1b7a2a0c5f90a81 0x17e40da46df8bf2) (w 0x187e30f8010836b 0x359a097c5f9025d 0x17e41cc46f18bf2 0x1bee3bd80108733)) (q (w 0x4237ec5f915e1 0x17e46e047499346 0x146e28d80108ea7 0xcf23b1c5f91041) (w 0x17e459d433d8bf2 0x123e2fc848e8ee7 0x42153c5f9054d 0x17e40ac456b8ad6))) (q (q (w 0x1dee2fc889082b3 0x4225ec5f90979 0x17e45f943ab8756 0x4611b80108bf3) (w 0x60c2bf821d1259 0xfc41d486f50e76 0x19f44bb8e010bca 0x99445f8877102e)) (q (w 0x8de49b8864843b 0x22a445381f51a9d 0x544648457f90b6 0x3cc32889708f43) (w 0x2d423d6c1250252 0x20b43fb80670b96 0x1c240798aef01e6 0x20b43fb83c5120a)))) (q (q (q (w 0x19743ff47b781e6 0x1cb23dbc0f30f6e 0x3b407987b70cb6 0x1f161758c948f6f) (w 0x223469985cb0f49 0x1f8e07a898a8b97 0x36ec48947eb81da 0x1edc4e1825d0f5a)) (q (w 0x3d432888529027 0xca41938287151e 0x21c12d81991026 0x1eb63d687b70412) (w 0x9d613c8275001d 0x1c043820d14c5 0x1ede212852c84f3 0x14ac12e8ba10e55))) (q (q (w 0x148c4bd48139356 0x20b4027899a902b 0x2862410c0930ee2 0x1e8448948358332) (w 0x2ecc12d825d0096 0x32423d0c087106a 0x2d6c3e74835826e 0x1eb441d88391b8a)) (q (w 0x244c0a880f5000e 0x1f0c21585de909f 0x32443a8884f05d6 0x38c489815118c2) (w 0x15c43d082eb0f6a 0xa4c547484f81c6 0x66407187b110cf 0x1eb43d0856705d6))))) (q (q (q (q (w 0x974025884e90eb 0x6645d9825b16d6 0xa4c2c1852305b6 0x1eac3d8808710ea) (w 0x3b469f82eb026e 0x148e3d680f501c6 0x148c3d08abd0fe5 0x148e3d680ed1a7e)) (q (w 0x1dc43d0ca53107d 0x20fc2f58a08909f 0x213c0e18a5304b2 0x212c00385b5031a) (w 0x209c27d8d98909f 0x210c3e78111109e 0x6e42fc484f9076 0x1e0429a8c788bf3))) (q (q (w 0x21de441888510eb 0x1d0c5298c410b41 0x12d445648898f02 0x7ac2da88889123) (w 0x168429a88ce9113 0x222432787810e86 0x16ac43b81eb0b6a 0x2a42444c5b503d6)) (q (w 0x194446b43998732 0x22ae2d588891137 0x11b245dc59f114d 0x174c4ef84f306d6) (w 0x3411585ab0c9e 0xac45d88bd8096 0x2414389822b0426 0xb043e048bb8b56)))) (q (q (q (w 0x22ec07a80e31096 0x22ac4318ca70d96 0x16d443b8889118e 0xb061ef85ab03d6) (w 0x14ec07a85231095 0x17a46b08d3090ef 0x6d412c84a91862 0x14ec0dc89531b2a)) (q (w 0x16ac115820f008e 0x83c43b82c09113 0x21de2d586510456 0xbc40828107059d) (w 0x27f41568a771226 0x14ec2a988770bf2 0x12c00680070582 0x194410786610cce))) (q (q (w 0x329a082c5ab0456 0x41446b48778d72 0x34242fc41058b56 0x41444d82128bf3) (w 0xeba082c5ab0456 0x159a1d7c5310496 0x318c653442f885e 0x21ac42988e30526)) (q (w 0x10bc2f48bb30332 0x173c45e8889075e 0xb0429d83df0c56 0xf7e2d5822b041e) (w 0x22265ee85e90acd 0x210c36582ed12f5 0x226e5298ca7115a 0x2052069c0d30289)))))))) (q (q (q (q (q (q (q (w 0x205644d883f19c6 0x226e42b8a5310b5 0x7ac2da8815902a 0x6641ef864f020a) (w 0x83c29d88890372 0x22ae16085ab0456 0x29b45548b2113a5 0x222412588ab0b06)) (q (w 0xb0429d85530b8e 0x19842d5822b041e 0x1e84421488987be 0x226c65386cb196a) (w 0x7ac2da81990372 0x8ac10781050582 0x1e862d583df0c9e 0x191c44dc2e51921))) (q (q (w 0x97448981510952 0x1e845ee856f13fa 0x12c00382c10a76 0x16ac330822b041e) (w 0x6e440a47a187be 0x22243d08c710332 0xb0429d81eb0b6a 0x8ac1078047020a)) (q (w 0x4161ef864f0b56 0x33405381511a0d 0x5b2053c143028a 0x29c0a780e31a26) (w 0x30c448289630ca2 0x159c4fe85870bd2 0x14ec5598d1916ba 0x10402580070582)))) (q (q (q (w 0x174c1048323008e 0x19442e789df07fe 0x29e11585ab020a 0xb7c4fe43df81c2) (w 0x187416780f50a76 0x1b0425e47a18ca2 0x12f653d878d05fe 0xc8c1ef80d50f41)) (q (w 0x12f4006836b064a 0x277c0538a7b1862 0x82411586510b9e 0x14ec1608007020a) (w 0x29468340d58b56 0x24144b18a0704ba 0xb8c328803b0332 0x3340a882c9005e))) (q (q (w 0x12f406a8143028a 0xffc0538a7b1862 0x174c4ef85cf06ca 0x194419183250412) (w 0x12c0208047020a 0x14ec11581eb000e 0xb3a017c2c10b56 0xc8c192830b016a)) (q (w 0xebc1b5861d01b2 0x17a45bd817b0bf2 0x84421785871862 0x277c2e782c10a76) (w 0x16ac01782130ca2 0x294c446402f8456 0xc5c0f585b511ae 0xc5c457802f0b56))))) (q (q (q (q (w 0x842017c02f0556 0xfe4417841f0126 0x8ac2d589df0876 0x1af445640a5805e) (w 0x1b5c068867b0d46 0xa4c53883190f72 0x216c3eb8843065e 0x25b4056852c814f)) (q (w 0x22fc40b87e509f6 0x265439a40ad90d2 0x33627d84b516aa 0x12d435e867f0e69) (w 0x3343e887cf0526 0x1d4a056c457015a 0x1cd44278715191a 0x321c25784d305ca))) (q (q (w 0x336405380ad087e 0x29dc01582ad01a6 0x101c0f587710372 0x1994333864f062e) (w 0x12c00685c70cc2 0x10942a985cd0082 0x11c21183730886 0x17ac5d9819917be)) (q (w 0x83c109802f105e 0x16ac11580a50ca2 0x1f7c48d87dc814f 0x246c43040ad8c6e) (w 0xf1c08040cd90c6 0x1f0416c84c301a3 0xb6206ac8d51096 0x21243df88f501a2)))) (q (q (q (w 0x54409b80d51236 0x50c0d780c5019e 0x251a062c0d3028a 0x31405688a71236) (w 0x29c33884990016 0x17ac1b98bb30332 0x20bc21185cd084a 0x1c0258041008e)) (q (w 0x171c109820f17be 0xc5c32786670cca 0x16ac2a980a50ca2 0x3682023c02f0456) (w 0x11c5e785cf07fe 0x11e2d5822b005e 0xa345b082bd13f5 0x32aa052cca70d02))) (q (q (w 0x210c053c29305da 0x194442d8317115a 0x12b401540ad8c9e 0xbe431e84af0936) (w 0x1814308844d19da 0xb8c15782870e6e 0xc5c29a865118de 0xdcc327864d114e)) (q (w 0x18f42938c90818b 0xe7c0cc80c505ca 0x16dc54d8bd30bca 0x174429a85730b72) (w 0x9743788d31114a 0x19f445488a70a76 0x1df43ad87811232 0xc5c456877f11fa)))))) (q (q (q (q (q (w 0x316326864f0ca2 0xb7c5d980db04a5 0x3465be864d0ca2 0x2f4c0cc8bb31805) (w 0x3445c888a50ae6 0x22a445380c516fa 0xc5c45687811232 0x316056864f0c9a)) (q (w 0xcc29a8c490a0d 0xa1c2ca8d91114a 0x31bc171832b031a 0x21bc29d821908c6) (w 0x6643be875b1142 0x2b413282450afe 0x31401d81f51152 0xc5c65386b9114e))) (q (q (w 0x1934327865110b6 0xe7c3088cec815b 0x67460d85b71536 0xcb41958535124a) (w 0x79466b88a50ba2 0x9940cc80ad05ca 0x14ec062803b0afe 0x1ae437588a9114e)) (q (w 0x1e0448c867d194e 0xc5c456877f11fa 0x1934327865110b6 0x3162b98bd2815b) (w 0x6640dc857f0075 0x34e55e831681a3 0x356327865110b6 0x53c0b389471a19)))) (q (q (q (w 0x43c05887d70946 0x17842dc86730cde 0x21bc03382410066 0x241438988a10ffa) (w 0x4341b987810cfa 0x2c413289408163 0x6846c88b61056e 0xb6c0e586810d72)) (q (w 0xc62058cca70d96 0x97412981eb0692 0x36e327865110b6 0xc6419781171ba1) (w 0x185c00180010b36 0x1a5435487690356 0x17842dc86730cf2 0x2c401d82e701b6))) (q (q (w 0x72c2b3856f0ae2 0x155c06a82db0332 0x229c45087fd0a76 0xa4c056862d1152) (w 0x19f465386810d96 0xc5c3be875b0f02 0x193c328885b0c9a 0xec0f083c28003)) (q (w 0x15c41dc8cf50b22 0x2b445386450c8e 0x1cdc30787811232 0x1d6c1498001114a) (w 0x194442d864d0efa 0xb5a000c3170c9e 0x329c365800105ca 0x194442d83170526))))) (q (q (q (q (w 0x1c943a240018c9e 0x1ee45ac83571066 0x183c32282e50606 0x216c45087fd0e6e) (w 0xc5c29a862d0ca2 0xe327864d114e 0x1d0c1ab8c771929 0x3845ac40b18f02)) (q (w 0x32dc28040d58c9e 0x2a2c48783eb08ee 0x1a8433c86cf05fa 0xec2a088a3042e) (w 0x183c0cc8b330afe 0x19243228c6f095e 0xa3406a80b105ca 0x15dc2ba8b2d0006))) (q (q (w 0x22843fe886f0ae2 0x210c056862d1152 0x1b8c45385350002 0x1d6c65386b918c2) (w 0x216c32683170efa 0x1a6a001c64f0ca2 0x7240d440b1831a 0x85c4198357162a)) (q (w 0xc0c45187b916b2 0x2c463782e50602 0x2f4c2ad81990036 0x1e0437189190006) (w 0xc5c2ab8c610a6a 0x22a445388a10ffa 0x2b4328885b0c9a 0xe32780011086)))) (q (q (q (w 0xec5ee83f70fad 0x325458a825d065e 0x194442d864d1922 0x159c58886410c9e) (w 0xbfc45182e51152 0x194400188a5036a 0x2d6432683170a76 0x2b400088430606)) (q (w 0x331c01d40d58c9e 0x35406881b90d62 0x1944172830316b2 0x210c05688a90c9a) (w 0x193c00188a50002 0x193443b80d081ab 0x229400088430ca2 0xaa06dc64f0006))) (q (q (w 0x358425784a91a9a 0x36c2b78c6f06e6 0x210c00188a501aa 0x193c32880ad0002) (w 0x632683170a76 0x20ea001c8f10cd5 0x2b6431886119ea 0x5206ac4351931)) (q (w 0x2c2452f401582c2 0x4163b2861681b7 0x45e4328c8b10ad 0x6a63e18cad1099) (w 0x2f220d5c2931b21 0x4446cc41e59046 0x8664c288528423 0x56c3e78da909f6))))))) (q (w 0xd9426c422b8f9e 0xa1e645884c84a7 0x3242157c64f10a5 0x18c437c832d150a) (w 0x69e3088613034e 0x109464585f31099 0x160c4af121e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980508762),(1,76473561164708136510693564),(2,14499438098204019736582),(5,76473745654666871608828108),(7,1026919682631073931),(8,72846304054465343981478002),(9,657604719695413264),(10,10201292833),(16,8486322025807343861928),(17,571997215260460432665081200814),(20,70730646931628243549544618),(21,14362820694),(23,15906488491),(29,1425454),(30,136901748514995),(31,100617059360889),(34,7896138809287613046923),(35,1941675),(41,170432422928422),(43,936862535705043083),(44,66497856833787026402918539),(45,72845455409661261185933454),(48,9335174030109896532046),(49,70729023428980979902242951),(50,40047192331988312521137636160897663115),(59,72544219934816898037104779),(61,6369444173129812637842476311650351),(62,1040428282691068039),(63,1040445877024596103),(72,8634008573885799587975),(75,1117019163707261062),(77,277330306866190676790396420130),(78,8855378505021028368525),(82,4243233067197262110767),(83,66528171483191),(86,7261682063565781206096727329161263),(87,517972787932512298),(88,9335174029561080242357),(91,8117414157133615882380),(92,1080978821682176161),(93,544997684231733304),(97,481935193277063238),(98,108203325485551235583762470),(99,25942769225122153660669548427196984680334556897306),(100,66496823744058005826723980),(101,9150666051479267909830),(102,70730646787462470421659686),(104,6125881982252345275668867631603802),(105,139092180795447),(106,279804675123404140096965189666),(109,8043618171435868438560),(110,1121523315976560841),(115,103367400792108542938767439),(125,269902968788146322503121567778),(126,819741454247182390),(129,9187577545776375971992),(130,120906233092572646318964786),(133,37887237359087562859652910133361606792),(139,8855364999164310536224),(144,126456119214201),(145,68916852337807882366197899),(147,10201727009),(151,75264524642086874934255731),(154,3959816221),(155,136351656902713),(157,12282052694),(160,76472675473257231524511897),(164,127008760971399),(170,6641602578040793268257),(172,70730646931578211273465906),(175,118207164792865),(181,48383813427217),(183,80273610948643),(186,2028404386284037923462673126735878),(188,91819019944070),(189,94018043199622),(190,98416089710726),(191,124804368777350),(192,111234457600773039487164461),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,194621209362531),(211,164716107881909672765056276547289361956896),(212,8855256894083368353851),(213,4243233054552609906714),(214,747804643539490373091471999016),(215,579424854020289055635369484460),(218,8523413677836462268531),(222,1040432681274458250),(223,819750800968704134),(224,1035923583082487942),(225,1035927981128999046),(226,1035927981531652230),(230,188022327492633),(234,75264524664630714949877934),(239,8412683688093565943953),(241,1121515067826962569),(242,86321931624502),(243,932347938948300939),(244,1085494517279613073),(252,487304290122605574901487157182466651111458),(253,100067437764751),(254,52174531574135881641439197620817240110),(255,2150183023526277184971203076702218),(258,71032878224385271357874344),(263,1053944579064430763),(264,4243165518152532975645),(265,1053944578930204810),(266,8633913996085943459883),(268,12214550582),(270,4739245934736455067874795538843840301515530280),(272,968373983563685942),(275,1053939631262097546),(277,119309226704950),(280,1121528813870252205),(281,544755278406032920444406988938),(282,1121528813870096557),(283,1080966175620202557),(288,3288653839),(289,30789479899153),(294,584378731421040985658298343599),(297,136354006147224),(298,788223402808057895),(299,91282754466637057448337422),(307,1117024664419754118),(313,2271877479334687806636249575604240),(314,8412526042863006523531),(316,1058472368484507787),(323,8855256858896579870752),(327,156548001685547136136507382776407676731426),(332,8043708243432174190624),(333,9150639005135377096731),(334,846820508149536170097108516951),(335,828762948898177171),(336,1925234),(338,842273747645841542),(339,1103501769634365555),(340,56826413423925238221193362),(341,1794162),(342,837769598262722675),(343,14698332214),(344,34155844162791870029905949),(346,112443752355270242096283730),(348,1085463728202391697),(349,299615948062349129858532524064),(352,71334630063943005759782944),(353,1532018),(366,138554571628591),(376,117659959230603),(377,544979538531262481),(379,1040450275608494287),(387,1135044007711572121),(389,136351858475160),(390,1441182670238515217),(391,1116993322700849286),(394,96218006134923),(395,2072690),(410,247606446115881701997610811420),(411,68915745429563624255717533),(414,9187460449436949430387),(418,138551150198940),(419,7600896270783738019869),(422,10200817688),(429,3800425643785433907217),(433,14794739153262386675778),(444,13208337187768711700553),(447,4243215057748501389391),(449,247614002861602096447494873094),(450,14352026303791855362054),(453,1085481323139809415),(454,74962256293718162583183475),(458,127008761372807),(460,569518312498405754068088193139),(466,851283145722814606),(469,9187564043225575850098),(472,109412682498185),(475,53199119357152700186869899),(477,132505044328562),(479,103372308143979643743690822),(486,12175256457150223441930),(487,454634856505781752285016908601761049657410),(494,1053962173599563979),(498,15052993573043837698114),(503,136351656386614),(505,8892371099300633370793),(506,1135020365459423264),(507,9335151509361906786461),(509,1121523315305160857),(513,8892375604000712237256),(516,1085495067438080145),(517,968360241749172248),(519,12322906976431257542726),(520,1504246261309063182),(521,1504246261309030414),(522,1504245711217672206),(535,5111763977949877277288987136196779),(537,1058472919313989746),(542,12765664863547799822410),(543,1139547611097399374),(549,1080983221607956624),(554,94018781536390),(556,16980418618),(559,916177787583101432530488442964),(561,1072111691360620170398830813226),(562,120410819158130),(563,5050926654774266365506549070626955),(564,255045874595977980374298140678),(566,963886882650996851),(567,981901281160478835),(568,981902380672106611),(570,136353804640345),(574,113652751966364216383176756),(575,579421832554398342737652990090),(581,12987588775371151704143),(583,69823399115032921807872115),(587,75263749811297729922900116),(590,1540279456911474758),(591,188022394642514),(592,188022394642502),(593,188022327492678),(594,8412692696942356586638),(604,427411269541433626037819477481425268195334),(610,2434136767347830231678982132613144),(612,75264524642111064458494120),(614,1026940026482163865),(617,1121521666105114777),(618,136354006221005),(626,1558296054712647754),(627,12765664863547799822362),(628,8560329705972183736494),(629,1558295504352788506),(632,101167352037514),(640,247616118703174372530829410332),(642,1026942225773822109),(643,2089335797133173826439968242941962),(647,138553297944732),(648,1585329197147226129),(649,9298244509316563935374),(650,1558295504352665629),(651,106394770402106483938091040),(652,1585333594590093344),(653,5111783787106199814651092227203186),(654,12765628834750780792858),(655,34760565381070958293868591),(657,8523413693778843557943),(658,614088083290492036487918715022),(660,1585317102519705677),(661,193520221224992),(662,193520221159456),(663,193519952724000),(664,1121528813870399654),(667,194620672491619),(668,194621209395299),(669,15705333875),(670,129208120270962),(671,15705358563),(672,6863017558368448749683),(673,614088990243160709035369816202),(684,8043753311868605218931),(687,14315123812294747291714),(692,1116995523670302840),(693,9187496482082192269426),(700,2454431560583041301546289728946210),(701,13208413748962376736809),(702,13282160193960348811304),(704,13282196226605859799080),(706,109411771653779054783848495),(713,579425459663930110099156189318),(714,9150666051479267508390),(716,61479228978961233119319965065135325250),(718,32342566095827116572925966),(719,12618090917005437362255),(726,1657386792527716399),(729,9187577558973266985127),(733,32947139713123221101887532),(734,1639371844329504812),(735,1085496714558021798),(741,100954604150796859099709454),(749,69520835506133846053937167),(750,8855364976076176875535),(751,62129386946608),(755,76171514199765411257778348),(762,136905640812658),(765,132506990485703),(769,136904567341239),(771,69823399137573463825432678),(772,15235440754),(773,15705333939),(774,1099002567986659442),(778,1675403390463148084),(779,112443752355270242096021554),(780,9298240003512141021240),(781,136905641074802),(782,1135043461982617715),(783,8338887703498350567538),(786,75264524642109967228846253),(787,1117027411990839411),(788,1135041810500321395),(789,1135035763589070963),(791,544997683224838176),(794,544997682687893536),(795,6107562013),(805,1103499570611110003),(809,1117027412326383731),(810,9298280537014675341427),(811,9187564043225643262066),(815,1135044009322422387),(817,981902930294153331),(820,8634058125027579355278),(822,109412029908202684592807978),(823,14351864145614343323654),(824,8486466158039661658246),(825,14315123789751604543522),(826,9187460451637516640371),(827,623997044287575771271648575603),(828,15089887040847405711394),(829,3449143),(830,3481969),(831,2810167),(832,3547451),(833,4746653365566915461945483857084550),(835,3318031),(836,3350799),(837,3514641),(838,1040449725382910154),(839,623997044287575753677314777203),(840,1116992773615460380),(841,3547417),(844,3514653),(846,33853944681719847509622818),(847,1080981568514555993),(848,14794739135668052885538),(850,3187043),(851,8412692694743064821902),(852,3186983),(853,102814740168737),(854,71032952232058840738758770),(855,91279803032621260193792047),(857,111829918476942290041921591),(858,11806461172968749006865),(859,16643981426),(860,3547439),(861,1139547610493157490),(862,1396182408629731366),(863,569508639911113083534869594227),(864,14564311239),(865,27808651491857247890653213),(866,136905573990457),(867,1049465171377447046),(868,584376614251204040031361687691),(869,3547447),(870,614054529363309102598229131288),(872,3350841),(873,11843327642267988451354),(874,1116995522328051832),(876,1035947225669755014),(877,12802558334100885135386),(878,13873086586887337082996),(879,103371644007129452095668311),(880,80273610948709),(882,1085487920612253835),(883,1639371844329496620),(885,3547457),(886,74055229829061571216269427),(887,2332724718724998253256490438705158),(888,6863013051470286495859),(889,3318091),(890,14942313105852063088706),(891,1035908187906162790),(892,15052993570294320398402),(893,1139547610493419634),(894,1103481976277581939),(895,8892393620597372199057),(896,8560329705972183711912),(897,1080944184179867760),(898,2892111),(899,481935193277063182),(900,3514703),(901,3187027),(902,2810177),(903,4243165518152533098566),(904,3449175),(905,3514711),(907,1085492868750647441),(908,1639371844329545772),(909,3416411),(910,3514715),(911,222108463186019),(912,702641815480746012),(914,15089945614031377539106),(915,69519876230419213707763783),(916,1116972981198831736),(918,1053922586415644778),(919,500915750973232424705161973518060919259202),(921,3449191),(922,12618090910408166268998),(924,123314123359377918959812633),(927,3416427),(928,1121528814205796553),(929,3481963),(932,76473745596106880232661106),(935,64685206127272410331078795),(938,1657386792527921231),(939,120407261945998),(940,120410483581067),(942,3449203),(943,9335137988668561154249),(945,9298280537012527595635),(949,927825094242844729),(951,4464634531778367258656),(952,1040449725315760270),(953,7505070978810781986970028349177906),(954,623996742093032377856596476104),(955,32989308600346),(956,9298244509318174679241),(957,1666451723256750181),(958,416),(959,420),(960,424),(961,113809990828177),(962,837768498012176429),(964,75264672153005564112576664),(965,1441184320109936669),(970,8486466123397394456592),(981,684627416971264024),(982,14429937839),(987,193528072994848),(994,32989040082969),(997,12415631392),(998,626472924403067043765989015740),(1009,968354193495605302),(1012,75264524642103368145567896),(1013,118206762106934),(1015,4169428061659701968921),(1017,837749804301860922),(1019,927821796849270862),(1020,22952984643),(1021,842257252689756246),(1023,981864992377716826),(1025,626472622171585122908306514120),(1026,12322888959833724805134),(1028,70730683825120790760251596),(1030,8634058125577939419334),(1032,9298244509318241714380),(1033,433321934011076674869470167066),(1036,16617114724944771795730637837180223498),(1038,138550546104488),(1040,69823399115038421580660870),(1041,10537279627),(1042,9335174032310597722319),(1043,14362787926),(1044,5030634339535196795101708847538374),(1045,14161338506),(1046,932341339932147846),(1047,114363102224523),(1048,4462655056206179551408873255616652),(1049,1441184319908610073),(1050,1116992773346951200),(1051,72845455256518530608226440),(1052,111230030769542853118722102),(1056,1040445325121503367),(1068,963872582959571002),(1075,63225878470694),(1081,16644530296),(1082,517973337956999210),(1096,1117012560395837527),(1101,12415533088),(1102,1085496168627806416),(1113,1035926881885814886),(1122,129206576603275),(1138,1639370194860736556),(1139,14905419600110645796898),(1140,1504246261309063238),(1141,819754099772031030),(1143,100615716085788),(1144,125359158403281),(1145,113813011112078),(1146,1117019161626460249),(1147,8523368657784717525126),(1148,1117024659184681049),(1149,932357836364963985),(1150,3449209),(1151,72846488431799449416040480),(1153,62126433886240),(1154,428),(1156,66527433523256),(1157,32438948806682),(1158,9150666037730405482528),(1159,5906235424),(1160,119859049087000),(1161,96218006110347),(1162,11437526324480443850790),(1163,66528238829624),(1164,3481959),(1165,517972787932479526),(1166,1080947483117223969),(1167,5050899416769298818574337200218316),(1169,827014676889565655717609332750),(1170,544997684231667760),(1171,1026937277300465809),(1172,1058448728514674830),(1174,11142297321521979711530),(1175,463901001343385614),(1176,1441214006924009504),(1177,1080983767806247005),(1178,1085497268072161446),(1179,1080949679992578107),(1180,188022327394329),(1181,1585329197147168785),(1182,113811266068646),(1183,1441182120080048145),(1184,11142315338119512449038),(1185,15200662114419358433312),(1186,7637848342013284106256),(1188,66524144861216),(1189,1085481323408703627),(1190,25841274978329),(1191,100954604177827253762768910),(1192,96218006110353),(1193,1044962122311065775),(1194,1121523864993988761),(1195,1085494518957547718),(1196,12483747926),(1197,113811198836890),(1198,963850593868234838),(1199,1134987380043857966),(1200,6715272446999947296814),(1201,3514721),(1202,2892097),(1203,108202661326189092844003375),(1204,3481935),(1205,264946674421302480245042307086),(1206,3357703783266283421725),(1207,106394622792062421254275089),(1208,138548264124550),(1209,837755852756664378),(1210,8855432564711244300430),(1211,3481903),(1212,481918149437308975),(1213,11437499272096421175334),(1214,7822338331537795268742),(1216,837768498281513018),(1218,139100435464246),(1219,8412526042313250930856),(1220,3383639),(1221,819735405792378934),(1222,1121528812863619241),(1223,463901001410535438),(1225,1117010367546597430),(1226,2892119),(1227,113810192179339),(1228,113812004143243),(1229,113811266068650),(1230,96768768565387),(1231,963869287847886934),(1232,14315123807345938333762),(1234,277330306866150144393750110242),(1235,2892079),(1236,819739254083076150),(1238,102814740168794),(1239,1044962120432017583),(1240,1040432130981970062),(1241,14631510227),(1242,8486484121853924925523),(1243,12987642818566344540192),(1244,138550948626493),(1245,1035930179346415677),(1247,113811198836883),(1248,9298244509318241452204),(1249,102816149790859),(1251,9335169526511208628397),(1252,16711983288),(1253,129206509297839),(1254,1035945575932190859),(1255,131955691233424),(1256,47834058006560),(1257,8560329705974331482318),(1258,8634058125027579388042),(1259,8634058125027579117706),(1260,833263249520951440),(1261,1085463729074946190),(1262,932356186829086859),(1264,347),(1266,1085463729074913426),(1267,2170465435547780508135207559380998),(1268,13872496542212319518776),(1269,13208332681418425950255),(1270,11142315338119445266446),(1271,1117021357562339383),(1272,13960339591),(1273,8633913992245169733770),(1274,136349642858551),(1275,9150639005139001606187),(1276,6174670880),(1277,63779392602162),(1278,8523413693231168536710),(1279,1441184319573041169),(1282,8892393606303452627088),(1283,26391433527334),(1284,7933036814229268979851),(1285,96723216208173269390852128),(1286,13651108582383788974135),(1288,69823804979453883109982342),(1289,103915594293390),(1290,96218677321870),(1291,11585073225236054728730),(1292,3758546982),(1293,127008760971335),(1294,8892272009660383592600),(1296,995415378779332754),(1297,1135043459969114201),(1298,9335169526511208620205),(1299,56826586155609843855182518111602556934),(1300,131955220938833),(1301,15436816583),(1302,138548934844507),(1303,96218408665137),(1304,1080959577744670752),(1305,131951059410991),(1306,170435509944375),(1307,114363102093451),(1308,94018982756491),(1309,114363102478511),(1310,131953543487632),(1311,74962256293718157952106630),(1313,113813011087495),(1314,1026942225236975816),(1316,136903694680169),(1317,136903694032953),(1318,9187577558973267247304),(1319,75264487681039784630943883),(1320,129204361674891),(1322,113813011087535),(1324,87971266175115),(1325,9187527987483609186358),(1326,136905573990569),(1327,6174736416),(1328,50583642456090),(1329,8486322025257252274310),(1331,127007620407462),(1332,1044962122311000233),(1333,12684034080),(1334,1121528813870252208),(1335,396364601333694496),(1337,931027632500442595834974175257),(1338,8486466158589753491595),(1342,12322888959833657188366),(1343,1035925232752582790),(1344,113813011087499),(1345,371),(1347,10335928353),(1348,114363102445743),(1349,6174736409),(1350,8486466158589753508040),(1351,3691397158),(1352,8486475169637500305608),(1353,819750800968704143),(1354,995410430440046736),(1355,8486331036855090659496),(1356,175925887434777),(1358,1121523315976634537),(1359,113813212414094),(1360,1121523315976364201),(1361,75264524642109967430238414),(1362,8560329705974331457736),(1363,1040455772629491847),(1364,1121530463808970968),(1365,75264524660125465249964237),(1367,842273196279382070),(1368,1630361895557636173),(1369,623997044324487282064853745838),(1371,132506990485680),(1372,9298244509318241714379),(1373,73752592536779443454320793),(1374,63225878478903),(1375,12322934004626561294410),(1376,1040450275608510671),(1377,1121528814205984976),(1378,11806425144171730042905),(1379,14026506272),(1380,132502963167313),(1381,277330306866150144393750085666),(1382,626472924402985975673557475504),(1383,30789479956497),(1385,1116978479696125980),(1386,1666466560019808338),(1387,136905572950073),(1388,13429720619805338624043),(1389,235851083300934),(1391,1540294300586934359),(1392,75264524642109967228846280),(1393,481935743771099215),(1394,1085494515534741673),(1395,343),(1396,1080966725309087856),(1398,69823878784447326914224270),(1399,788210208669253766),(1402,118761684885575),(1403,9187564043225576104141),(1404,1139536064882999453),(1405,8486434621845811880075),(1406,1085492868750647503),(1407,1504253408134668358),(1408,75264524628593670587252920),(1409,1117012564556595289),(1411,1044962122311327951),(1412,981886983817895994),(1413,138548129701937),(1414,13318999609771288756258),(1415,113812742340747),(1416,127008761258150),(1418,62126165450784),(1419,1666466566462398514),(1420,9187564044322335940742),(1422,238056682946592),(1423,1540347076943732806),(1424,1121521666105204940),(1425,576949579437753854169768378502),(1426,8560329705974532849870),(1427,1950085030084952078),(1428,9298280541962477576307),(1430,1139547610493149365),(1431,1121528812259319953),(1432,297137347494716231541116469282),(1433,63779392733266),(1434,111229698818183583326920775),(1435,1612416766616059942),(1436,1121515068766748853),(1438,1121523865061089449),(1439,9335174030110903435433),(1441,14429536280),(1442,125908511481958),(1443,12013617286),(1444,104581381609640746623402010),(1445,8633913992245169840270),(1446,827014676003959742973000204302),(1447,842269349196734606),(1449,114363102445713),(1450,1585333595462623264),(1451,1135026963334258715),(1454,8523413684433464967302),(1455,544750442739634438176733528204),(1457,1630427866859126826),(1458,127007553347719),(1460,12282052632),(1461,1040455773166624934),(1462,120407261847691),(1463,138553096110173),(1465,6936818044912748806298),(1466,8634112154473641828406),(1467,170427993604121),(1468,1040457423172321486),(1470,11812593799),(1471,117112015798416),(1472,100616790687878),(1473,1585329197416046624),(1474,13577348635934797389872),(1475,75264635363109005356892328),(1476,1121528814205984944),(1477,1896078671618916402),(1478,9335174027362191507637),(1479,12282323082),(1481,13355929156955920621615),(1482,1121523315976298665),(1483,1040455770481959054),(1484,255041945181199821217651351566),(1485,1837532977048485940),(1486,3691380761),(1487,1117024664621293736),(1489,136349643120727),(1490,136353804386393),(1491,1135035755065368651),(1492,963883580156223566),(1493,9187564043223428407462),(1494,8597218685024632193230),(1495,1121499123901980838),(1497,96768768655499),(1499,128104850071694),(1501,138552894636166),(1502,1121514518809747640),(1503,1044952773643403353),(1504,1121528812326477993),(1505,1080977172481056822),(1506,100065826914358),(1507,119311374590104),(1508,10268786742),(1509,1121528814205788361),(1510,72846451628415734097707150),(1512,12322888959833657434129),(1513,13208386729564038815782),(1514,128106460790951),(1515,1058442681200550027),(1516,138552290705489),(1517,1612345298024603689),(1520,1026919682631098536),(1523,16175112368),(1524,16913195146),(1525,614091105974070521880817033358),(1526,4746653365566915461945481910894726),(1527,1135024764042739744),(1528,70730646913613845308473515),(1530,1135043460975173737),(1531,247607957346974727824092749850),(1532,16912932888),(1533,828762946549137542),(1534,828762948495360138),(1535,100617059156106),(1536,136904768463029),(1538,66497856869815823421874316),(1539,8412526041763293757582),(1540,9150404814659709632569),(1541,8671005660219421343883),(1543,13355924648408021327914),(1545,1121499123901980807),(1546,124806650757288),(1547,1026919682631073959),(1548,7859263338288086687922),(1550,1085468127255666827),(1551,1121530462130839705),(1552,113259361976353),(1553,119856431841313),(1554,1859771),(1555,1121499123834757255),(1556,1040432681274720431),(1557,96768432914478),(1558,1396179110363332663),(1559,1121521114201645228),(1561,335),(1562,1053941280395296874),(1563,1139547609419391129),(1564,927840490828922958),(1565,8486430115490425069607),(1566,75264524642109965081100456),(1569,8043483057952845250653),(1570,68915413320611903751454753),(1571,810742502202146832),(1573,1085495067438088337),(1574,1441214007192444960),(1575,1396148323769171987),(1577,128652524994593),(1578,16711983320),(1579,1117024663345430617),(1581,128653061865505),(1582,132502896590993),(1583,8855491099951259574315),(1584,413),(1586,16980459747),(1587,12618469225971206258775),(1588,1080963975791386678),(1589,1116993322163945592),(1590,102814740168732),(1591,6863017558368784269427),(1592,74962256293718159898493070),(1593,113812004118673),(1594,411078048925814595148352666896638757109794),(1597,932341891634380939),(1598,8523413693231168536719),(1599,1139543210835968173),(1602,16913195032),(1603,1121530463808970936),(1605,62128313196576),(1607,14362001441),(1608,3758489632),(1609,321),(1610,4026990624),(1611,8633913992795529773222),(1613,8597218666330316988586),(1614,4026925088),(1615,11878760480),(1616,1116992772810154000),(1617,50033148035101),(1618,96723215973965194959642656),(1619,432),(1620,11878727712),(1621,3758546994),(1623,120407261945991),(1624,517946946456313882),(1625,1396172513092231215),(1627,15052993575241854238749),(1628,59822521210098784730594229708680224808),(1629,9187564045425673085073),(1630,52176945458194211648724393209652174875),(1631,136904768684089),(1632,14026473504),(1633,206716307021912),(1634,1121528812863414441),(1636,1121528813870317752),(1637,503637843795665278203456558679590902759458),(1638,50032946708506),(1639,76472675437228434505547921),(1640,11807051246225364213792),(1641,1085463728604979342),(1642,544997681010171936),(1643,1441214007192518703),(1644,10470162465),(1645,99516071166090),(1646,7261672156419722481872720093634607),(1647,1693419987324821559),(1648,13208332681419566997542),(1649,1117005969499996217),(1650,123616354661145993307029538),(1651,138555109343321),(1652,616566986015761329823170355353),(1653,111829881506892948957519927),(1655,594245071879327059109264850984),(1656,122407096840672632358789126),(1657,1026919682966642856),(1658,108203104088588605979025455),(1659,9150639005135377129515),(1660,8855491099955487432747),(1661,131951596797985),(1662,1116994972370542650),(1663,1117005967486820430),(1665,11807033199947459985440),(1666,138552827641945),(1667,106394770402106484475428896),(1669,1035911484024758359),(1671,1080949682677350433),(1672,1080966170586767418),(1675,1135035761440448555),(1676,623994626214580098034163835014),(1677,1053959970750283865),(1678,963872585039945786),(1679,8117553800061904306330),(1680,9150512881256066572303),(1681,8486322008206566809616),(1682,8892168412026620747834),(1683,1116994972370288697),(1685,132502896615563),(1686,571997215260455925765106925736),(1687,8486484144393913065499),(1688,74962256293718160435437736),(1689,1135035763588194379),(1690,138552827387993),(1692,59485062437019639940397353020015870024),(1694,138548129701969),(1696,1117010367815032890),(1697,1117012562409136157),(1698,842269349062525062),(1699,8855473083357954695207),(1700,12322934004626561294350),(1701,614090803521155593098198638624),(1702,5906292806),(1703,1360149213027319846),(1704,1116994974383554617),(1705,96217066496033),(1706,102264782405665),(1707,12323069112615382417487),(1708,15052993573043099418649),(1709,139104327958586),(1710,9187523502580377649304),(1711,176477522493472),(1713,1855545174051389472),(1714,1585317101915709472),(1716,11142090152090762821673),(1718,9335174030110903435477),(1720,9187564045425672847533),(1722,1117024661197946937),(1723,411078048925822023393198867443441444667426),(1725,353),(1726,66526628208720),(1732,188029843734615),(1733,9150666037728257966112),(1734,4026990640),(1735,1139544860908814445),(1736,481917599077490714),(1737,227055057428550),(1738,1040455772025577647),(1739,8855378519866314465441),(1740,517964540790104090),(1741,12765664862997775466522),(1742,1085494517749383337),(1743,977399330599723183),(1745,9335151512112028033195),(1747,75264635318065312367788238),(1748,14563377184),(1749,123616354638624696366809105),(1750,75264524628591471295561904),(1751,76473745654651475627057297),(1752,58830449360938),(1753,1585329197415661585),(1754,1585329197147611168),(1755,104576326629737570555781146),(1756,7018293144695921571928420030791706),(1758,3948067152569081397327),(1759,124528251687765581851000857),(1761,50031738830877),(1762,32438814507037),(1763,32438814482449),(1764,56630755123279),(1768,517946396431958042),(1769,34759864332729216101974071),(1774,194069708595282),(1775,138552290451537),(1776,684626314170916880),(1777,103372455717966320763822167),(1778,13577938658613609168944),(1779,977394930338185369),(1780,120407060586638),(1781,1080959577744703520),(1782,1040427732599685255),(1783,63228026224727),(1785,359),(1786,12322906976431257542670),(1787,108203325485551235583762502),(1788,927827290380279867),(1789,8634004010904221769771),(1790,981868287690743863),(1791,96723216235194864068059168),(1793,8523413693231168676015),(1794,136349106503713),(1795,1121528813870227632),(1797,10470228001),(1798,8634112156672665083962),(1799,66526292607008),(1800,91277847448039477437923375),(1801,120406188081185),(1802,1135026960583024723),(1803,544997684231725112),(1804,100615784054812),(1805,1116979029653635192),(1806,571996610391708742179544744038),(1807,616566985941785177053134708909),(1809,170435509936178),(1811,4026925073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189a191c7230a5d 0x56c3e74325892a 0x5843d743af83ca 0x58c3c743af875e) (w 0x8b41a143af875e 0xf0e035896a8687 0xf1e2b885831071 0x27e21efc31710a5)) (q (w 0xa6c18c43ff9612 0x12561318b988537 0x17242fb8cbf1951 0xb94186449b8b1a) (w 0x111e22386fe8953 0x27dc176807b06a1 0xc6436586eb0076 0x245a03dc2930d02))) (q (q (w 0x32ac149886910b2 0x4346cc8c2286a3 0x3364335813d09ea 0x2adc13f822d045e) (w 0x4f60a888270b92 0x3364222827f0be5 0x644313837107ee 0x1f9225ec5c90326)) (q (w 0x1ec42c44d982b6 0x17c42b88ca71212 0x19ac6d1832918ba 0x35f203dc5c904fe) (w 0x17cc212807b09ea 0xfdc66c84d904fe 0x183c16888270b92 0x2b8c441407b86a2)))) (q (q (q (w 0x231c45289b51052 0x19c549898f126a 0x19ac27a8139029e 0x9dc1168cd90076) (w 0x17ec09e825d04fe 0x183c03d8367156e 0x17240c9818b06a2 0x54432782d1104e)) (q (w 0xecc44e866a80f7 0x17241fb83410772 0x1ea09cc1910ca6 0x1ee18b86510c9a) (w 0xd0409ec0e31c15 0x2be42fd855886a3 0xc940a343b38a12 0x193409c83b30cd6))) (q (q (w 0x64413f822f19b2 0x172418b81510326 0x61c36483b6828f 0x62c0c880e301da) (w 0xe545bf83258326 0x64433586530dda 0xe5419243b382a2 0x12f41d9850919b2)) (q (w 0x193455b89c70a76 0x172418b814718fe 0x1ec1a8814782a2 0xbb426c407b8c9e) (w 0x15451c8238864b 0x1562e4827f00ea 0x308c25a8def062d 0x3640c380551c0a))))) (q (q (q (q (w 0x51c41389f501be 0xb440a8807b0c9e 0x1ec1a08324828f 0x56c3e8407b828e) (w 0x19344bc8cbc828f 0x51c18b82931962 0x317401d8ca70d02 0xd04194864f19b2)) (q (w 0x61a114c33b0452 0x15406c823981be 0x8a466c8e0b02a2 0x36bc2c6844680ab) (w 0x46c11c43258b92 0x281205bc0b70286 0x2dc117805f1b5a 0x17240c9866b0c42))) (q (q (w 0x209a02fc32502a2 0x27ec22b80b781c6 0x134c2c686430c1e 0xa4c02f850b15f2) (w 0x58c0b0834d0f22 0x194418b819305a2 0x15411483251846 0x1f3202ac07b0c9e)) (q (w 0x172402a84af1982 0x1ee331839880bf 0x218c42d8dbd10c1 0x1ec41381590526) (w 0x1ee212840705a2 0x62c5c482771879 0x337435980ac8287 0x9dc2b888270076)))) (q (q (q (w 0x17bc399875d0732 0x1ec3bf87410be6 0x17c21f84070286 0x193430786210a76) (w 0xc5c16886510cd6 0x17e32783410b92 0x1540c9849b15f1 0x13d44fc407b80be)) (q (w 0x17c02a807b084a 0x15402f84f51b52 0x17c326813880bf 0x4e62fd895680f7) (w 0x14ec09c819315f1 0x27d209cc5c90c9a 0xa4c114ccab01c6 0x23fc21280c28473))) (q (q (w 0x8e46a8886310ae 0x216a11ccac105a2 0x1dba11cc239014e 0xbb447f8425096a) (w 0x4e4335860f00aa 0x8e2192c5c90682 0xc9441384ad06e6 0x194402a864f05a2)) (q (w 0x121c307807b0c9a 0x19ac02f81910c4e 0x1ee2e483410272 0x209c11cc45713f5) (w 0x22b443482930452 0x4e4335860f00f6 0x1724328864f05a2 0x233203dc05f0682)))))) (q (q (q (q (q (w 0x252409cc8691c22 0x329c37586b91416 0x28944e3803b04ba 0xb44328864d00f6) (w 0xcd202fc05f00aa 0x37cc2ae407b85ce 0x17e02f83168453 0xc96434885901b5)) (q (w 0x193c65386cb185a 0xc5c328805f00aa 0x98c122433b81c6 0x1f5a1a8c1f50683) (w 0x60c3378cf1021e 0xb6c0b881cb0ce6 0xd4401980690ff2 0x1c443ae8ca10ef6))) (q (q (w 0xadc0b486b90d96 0x36444bc8ca70efe 0x1f92034c29305a2 0x43e4fc8e0f1a86) (w 0xec13b85f3084a 0x27bc071882700d2 0x85c168833b1aa2 0x17c02a864f0b92)) (q (w 0x1a632683170ca2 0x20d20e5c3470fa5 0x20d219dc2d104ba 0x15bc1b984130482) (w 0xd1e3c089690332 0x14ec1a3897b07fd 0x329c36582d1026e 0x28740e54347884a)))) (q (q (q (w 0xcec4e385f3068e 0x17c02a864f0b92 0x4dc32683170ca2 0x1b4a034c2d100d2) (w 0x218c088878b065e 0x34a1a3c8a70fbe 0xffa1a8c2d1026e 0xcec1cac5f3084a)) (q (w 0x193c02a805f0b92 0xe5219dc65106a2 0x17241688d511952 0x194402f80550c9e) (w 0x1f5c120870686a3 0x72c365832f12f6 0x9066538c951922 0xbb434886371159))) (q (q (w 0x15432782d10482 0xd4418b865100be 0x43435c86ae8483 0x9dc01d81ab194e) (w 0x10645ae439584ba 0x4340a7895b01be 0xece1018c7a8733 0xe640d5803b0a86)) (q (w 0x17cc2f884250482 0xb441a88395138e 0xc5c29d864f0b92 0x1a619d80690c9a) (w 0x193c03489ef068d 0xc5c328805f00aa 0xcbc65840698c9a 0x229c3ef88630222))))) (q (q (q (q (w 0xc5c328805f0c9e 0x303c3eb42418c9a 0x34bc18c8535065e 0x1e046e886810e86) (w 0xa19dc293194e 0x7ac19d843f0c7e 0x64c0c580211c3e 0x1a40a1805f0c9e)) (q (w 0xb4432683170a76 0x17242f885f30482 0x34bc3998cf48007 0xc01d81ab0efe) (w 0x17c32785f10ae2 0xc5c29d80690286 0x90416885c90c9a 0x34bc0d18a068007))) (q (q (w 0x9dc01d81ab03ea 0x17c327800304ba 0xc5c29d80690286 0x90416885c90c9a) (w 0x1cf465c86168007 0xba435086790eca 0x109431b424185ce 0x1d741208ca90be6)) (q (w 0x2184706877f0e66 0x1f4442e87f110b6 0x1a431681430006 0x194418b864d0a76) (w 0x172410b82d10baa 0xe02f80550c9e 0x2e2202ac26103f1 0x258c296405f84ba)))) (q (q (q (w 0x1e5a034c3570dd2 0x1c4c4b18adf1276 0xcee0b0834c83f3 0xd1e25783af1981) (w 0x127c07384510a01 0x2a8c41e88451092 0x10a4426864d0a76 0x4c425784070856)) (q (w 0x2c8441383eb0456 0x321a073c853108e 0xd5c47582e50c46 0x14ec12e84e914d2) (w 0x193453682310b06 0x214c63086e3068e 0x319c4064351875e 0x2d4a1cac64f0002))) (q (q (w 0x1964421873506e6 0x213421c878f072a 0x2c84413834706a2 0x39c41f8853108e) (w 0x297c487877f0e22 0x247a1a8c3af095e 0x2cca1cac84709b6 0xde21ccc4510902)) (q (w 0x2dd41cc8501074e 0x2124326839506f3 0x214c073883f06a2 0x20f44228b21104e) (w 0xd1c1158131108e 0xebc4878a5f07d6 0x1dfc3998711095e 0x21141bc884881cf))))))) (q (q (q (q (q (q (w 0xfac1158131107a 0x12bc1d7890f14be 0x209a1a8c77f0e66 0x136c41f880915be) (w 0x7440e98c9086f3 0x155c1d7842b0afa 0x2142f98c68872b 0x181c1fc8023049e)) (q (w 0x2b7c413868d16d6 0x10942ab8847107e 0x6b21dbc36b06ca 0x242432882f9042a) (w 0x97413e8851103e 0x1e3c2e385f31586 0x10ac2168395109a 0x1bd4354873b076e))) (q (q (w 0x211427b855f10a6 0x1c442ab853b107a 0x243c1f584250efe 0x1ae41d784af14be) (w 0x193c40441ad994e 0xede23b849e872b 0x209c1db83790a01 0xd1c38883eb072a)) (q (w 0x193452f877f121e 0xebc41e8845095e 0x214c41f822b0262 0x209c39a898486f3) (w 0xde4326839f072a 0x243c1a3871110a6 0xebc257883f0efe 0x13346f78826868f)))) (q (q (q (w 0x12bc0738847026e 0xe9c0d343799086 0x21141bc8909122e 0x13e4487883d0fda) (w 0x214c328883b10a2 0xebc2578a5f01ce 0xe9c28041a79086 0x211409b89e91212)) (q (w 0x23f41158131107a 0x297c48783eb0efe 0xde642883af095e 0x101c1a3865906a1) (w 0x1e3a1a3c1a709b6 0x20fc216835183ca 0x211c2668827068e 0x8ac1d784af121e))) (q (q (w 0x69c26d80e706f2 0x209c6f7898481cf 0x8aa0d3c853095e 0x796073825303ca) (w 0x20fc401864d0359 0x10e42168437109a 0x12bc48781e50f1e 0x39c1b28847075e)) (q (w 0x1d7426e859883cb 0x1dfc6d8843709ee 0x21145ba890f14be 0xd1e42583af107a) (w 0x1ac29787051699 0x155c70e883f085a 0xebc29d8215068e 0xf8c1b5864d103e))))) (q (q (q (q (w 0xb021a3c62d10a6 0x1f3419f88eb0502 0x10ac4268daf0b8e 0x8ac2858365075e) (w 0x23aa160c42501ce 0x171c3e68b2f067e 0xcfe28583651b5e 0x8540d68b751b61)) (q (w 0x39c1de83d31096 0x85443a41ad903e 0x21242da85c51096 0x10d40d6868d080a) (w 0xb0441f833f109a 0xd1c3c7805d084a 0xabc42181e5095e 0x214c115850b034e))) (q (q (w 0x12bc48780e7103e 0x69e4298651075e 0x94a0d6c27d1c0d 0x20fa0f2c4d501c6) (w 0x243c0b584251b3e 0xebc25781670f1e 0x69c0f284cf0f5e 0x1faa0f2c22b01ce)) (q (w 0x8ac07981e5062a 0xc545e241e5834e 0x8ac0f284d702ca 0x69c073836b06ca) (w 0x69e5db8c0681cf 0x7961d78287107d 0x842115cdef115d 0x1e9c3dc87b109f6)))) (q (q (q (w 0x82e105853a8423 0x4a129c9290a75 0xcb4665428782c6 0x21944b687e08583) (w 0xd1e2a78b78867f 0x14521bcc08d1bd9 0xbec56743958db6 0xede386830c873f)) (q (w 0x332455482cb0991 0x7321dcc27b04ee 0x30bc69643f788ae 0xffe1a3830105fe) (w 0x366c39683c50fed 0x27840868125135a 0x104e1768352880b 0x36438a86eb1a05))) (q (q (w 0xe4c22b8d450946 0x10a64ea88ad06e6 0x27541b98ae7077d 0x1c3c6fe8852877f) (w 0xef432e8b6f1922 0xa143c1809f1476 0x10a2223c15104ba 0x54422385830cba)) (q (w 0xdcc09280d9137e 0x15bc577825d03c2 0x79c12d82590ace 0x78629d8aa70126) (w 0x6c46ae84af1a99 0x111e56d89048853 0x158c1b980d90851 0x379c08386488853)))))) (q (q (q (q (q (w 0x20b409482f11226 0x2a9c2b188730852 0x2e20f0c1e10a76 0x2a244e18b0f0bda) (w 0x2e432e89d68173 0x7842b28551034e 0x2e632d80930a76 0x6e44d881e7171d)) (q (w 0x19741df41a78126 0x3432d862d01b2 0x7860d388270172 0x82e420820b154d) (w 0xf5420b85631021 0x14ec14280650a4a 0x196c489816902ca 0x270c0948a1505e2))) (q (q (w 0x82c4168d4503ce 0x24c05c862d03c2 0x14ea05cc1a7104e 0x23405c89fd0cb6) (w 0xa8c0bc41a78ca2 0x23432d8405064e 0x6e44138251010e 0xb646f78dfc83c3)) (q (w 0xf1c257817901b2 0x19ec33e8c010c8e 0x209c0cc877f0f02 0x79e16382cd0cba) (w 0x1f9c3d281570825 0x15a465386eb10a6 0x784194833703ce 0x6e41278347182e)))) (q (q (q (w 0x21c04081a70362 0x55e32880b9011a 0x69e09b80d90311 0x37c0a781290311) (w 0x327409b815101b2 0xde457741e19b1a 0x79e09281290642 0xca41d2825d03c1)) (q (w 0x6c464f825883c3 0x53c0a881e1103a 0x21420d8c32903ce 0x23f433d863905b2) (w 0xd9c55285710efe 0xc2c167860f0c3a 0x5e406c82a3016a 0x66432d853b034e))) (q (q (w 0x1c8c28b40b58376 0xbc40a8816918c2 0x209c05a81291226 0x69e06c8cda816b) (w 0x69c5d28a1b1a99 0x82432d853b104e 0x207205ac0b504b6 0x196c29d80b5172e)) (q (w 0x19440ab80b90362 0x2e40a489fc816b 0x2ddc3e441a78a76 0x332414241b190a6) (w 0xbc418281690212 0x7864e181291226 0x79e5708aa31651 0x19ec0bc80d90361))))) (q (q (q (q (w 0x6ec0f081990efe 0x14ec5ca8c07034e 0x2d432d80b9068e 0x380a05ac1570ca2) (w 0x55c05a81b904a6 0x2d601d86510172 0xd5a05cc7270185 0x63c40e415792ca)) (q (w 0x256a0d3c1950326 0x1ef20ddc7bd02ca 0xa4c0b0884701c2 0x78601d8979193a) (w 0x193445a8be704ba 0x389c3cc420b834e 0x82c5f3825d04fa 0x37c06c897c8417))) (q (q (w 0x58c19d8c471046 0x13d444e842513f2 0xcbc335864d0fb6 0x15541b4820b0652) (w 0x154c2a8836f06da 0x69c0c98195031e 0x69c22c81a7062e 0xbb425a862e834f)) (q (w 0x254c07b82668417 0x3de0d385510a9e 0x37da127c0e30029 0x15645a288c106e6) (w 0x2e0c257888118aa 0x1ccc1b7824f14be 0x9460d388b90efe 0xef4049878312e9)))) (q (q (q (w 0x43457184e51102 0x9444cf8d9908ae 0x1c6c630872309ea 0x200415887db0efa) (w 0x64c0ca818f10e2 0x9462a281a71172 0x254c301809104cd 0x19340d385510a9e)) (q (w 0x73408681ba84a7 0x1c4412988471962 0x200415887db0efe 0xca42a288b910e2) (w 0x193445a82510cd6 0x15542a9885f0c9e 0x418b84570932 0x10ac05c41bb834e))) (q (q (w 0x12640dd8881068e 0x22e40c9818f032a 0x193445a81a70002 0x272407b8c088173) (w 0x224c127835305ca 0x94433583290172 0x154c2aa8c610dc6 0x217c0c98195031e)) (q (w 0x22d4000864f062e 0x298205cc1a70c9a 0xf2c3378cf108ba 0x6746d886730306) (w 0x13d400b88b30a6a 0x66433589410ace 0xca4195832d0d72 0x7d40f08ca7140e)))))))) (q (q (q (q (q (q (q (w 0x22d405c803b04ca 0x153c18b864d0002 0x154c2a885450aaa 0x6540c788711002) (w 0x217c0d388b90326 0x64c0ca818f103a 0x9c42f140b98ca2 0x2e440e40f78872)) (q (w 0x2e60c781950326 0x63e161865d08e1 0x2c520c9cb1510c9 0x13409f419585ca) (w 0x1134223413f8086 0x3040c7802b06e6 0x34d447141a78956 0x31843718ca48377))) (q (q (w 0x121411941e18076 0xc5c4b8424f86d6 0x94e334825a84a3 0x14d43bf82931715) (w 0x262c39686f70fe6 0xb361b984468547 0xaa185c46d0555 0xc8607a80c1031e)) (q (w 0x9641d981b917e1 0x11aa1a3c0931336 0x365c3a7430b8616 0xd1c185836706d6) (w 0x272c0c78045029e 0x3c4060809315de 0xcfc454436981ea 0x26e46498c4d0d3e)))) (q (q (q (w 0xec2268465062e 0x249c06080f5031e 0xda407088231c16 0x45f7433f8172) (w 0x109419f847109b6 0x208c70580c101ea 0x2624191433f81c2 0xcfc4e7830a8647)) (q (w 0x243a19fc0f50182 0xc845b484b702c2 0x127219fc425067e 0x10821b6c52f132a) (w 0x224190844d059a 0x6545fd433f867e 0xcfc5b4870302c2 0x3c406083690076))) (q (q (w 0xb8e17282e2867f 0x4cc05481671c31 0xc34080825d0026 0x1c8c29583571532) (w 0x1c544c486eb0d26 0xdcc1d8841b093a 0xec0c280e1089a 0x58419084b7105a)) (q (w 0x20ac5b48b4705c6 0x4a080c0c101e2 0xec0808b530486 0x2da45a382e3105a) (w 0x40606080f11056 0xdcc00983b70939 0x40420f841d0106 0x12dc416803b089a))))) (q (q (q (q (w 0x2d1c17181610642 0x304078882b16d2 0x1cac375830c8203 0x1094221852f0026) (w 0x12dc0b082e30202 0x20ac5b48b470076 0xc8407880c1105a 0x1846824101867e)) (q (w 0x2bf42978483174a 0x2e40b18407084a 0xc5c682849c80c3 0x1d64210847106e6) (w 0x1ba44c4896300c2 0x4ce044844d0dc6 0x53c021848916bd 0x28dc20f846b1442))) (q (q (w 0x182121c0890eb2 0xd5419482431af6 0x2540b182630266 0x37846ee852e80c3) (w 0x11342128443024e 0x2dbc3c187a48267 0x12744c487230a56 0x54453a8aa91746)) (q (w 0xdcc18b8367090e 0x26cc238846b029e 0x4cc3ac8a370842 0x3d407080c1089a) (w 0x404044833f0642 0x25c238856a8267 0x108c4d783d90a7e 0x2aa45d24045808a)))) (q (q (q (w 0x1141b9839b06da 0x121c3a784250bda 0x301c18583670906 0x272c60e8d2b068e) (w 0x11340b180610076 0xcfc19080f101c2 0x3d4080818f0112 0x11605c81330182)) (q (w 0x27c424f84250645 0x113441380f9174a 0x2b4a030c0450182 0xca458184fb028a) (w 0x1c8c1a9852f0a5a 0x1340218c610dc6 0x1224242846107c2 0x2e42128afd0876))) (q (q (w 0x12456780128203 0x2a242108b530076 0x3cc06081010093 0x27e2080c0610956) (w 0xb1c0a2813396de 0xf84184804d0086 0x12142308b0114ba 0x2bf421d8489090e)) (q (w 0x12ac21f8049084a 0x30420380f3094e 0x12605c8101008a 0x2a7c080c4ed07c1) (w 0x3e4178808f004e 0x1140608049031f 0x114060818e8093 0x262c17587aa831f)))))) (q (q (q (q (q (w 0x129c255864708ce 0xb9409b818f01e6 0x12602280c10092 0x3040c7c4710541) (w 0xb1e024824387ae 0x3cc190c64d12e1 0x30402483db058e 0x1bdc3f7803a8093)) (q (w 0x23dc5a1882d1316 0x3cc02280c10e06 0xcf418b42c7894e 0x4dc0d883238182) (w 0x1efa0d8c2d905ca 0x6c40d18d47158a 0x4dc19188528363 0x6c44268b1505ca))) (q (q (w 0x3184371877f0cf6 0xc8e531803a8363 0x22407980450362 0x365c48941b1858e) (w 0x2c1c50883b51042 0xcfc29d8608867f 0x11406081b105ee 0x13c16384a701e6)) (q (w 0xf641ed804d07aa 0x1a9a0d8c049058e 0xbc408042c78172 0x11aa080c0450362) (w 0x18217bc36b07a2 0x10cc1b38487149a 0xf5c163847108d6 0x23c01382f70202)))) (q (q (q (w 0x1240d880f9004a 0x36ca024c0450182 0x1e3c42187cf09f6 0x38c1214061909a) (w 0x1d2408741018092 0x2b1c05c8b6f0a42 0x1c4c1b9849f101a 0x41c2268905088e)) (q (w 0x114413814f02ca 0xf84026808908e2 0x30402480e305ee 0x98c009404d8202) (w 0x19c04187f31282 0x20b401d814f0cba 0x4c1318dc4821f 0x197408787f302d2))) (q (q (w 0x329c35c84ef0076 0xf64080882d0e5a 0x12406080df009a 0x1c840b2810e8363) (w 0x1cb465386b90362 0x40402683d909de 0x126060804901be 0x114211801f16b9)) (q (w 0x209c29d844d059a 0xfcc604404d808a 0x1bac1a98c191a56 0x26e41a289cf0c8e) (w 0x37a40b481070e2a 0xdcc07c8aef0946 0x108c4ad8aa71476 0x192c241804d0126))))) (q (q (q (q (w 0x124226882708da 0xab432c853b0c9e 0x304022865d0556 0x12ac52a8a10809b) (w 0x124022804d01e6 0x13632c82ab0a76 0xdcc25584a3104d 0x2241514101889a)) (q (w 0x1c4c0808423003e 0x304226804d120a 0xaac32e8049008a 0x124211404d8cb2) (w 0x209a026c04d029a 0x1341b984ab088e 0xc52026c045089a 0x304128410f82ca))) (q (q (w 0x1240d38a808363 0x90c52181b08487 0x27e20d8c1a70092 0x52c21282331886) (w 0x1074041814d0112 0xdac24484850846 0x6c4238846f01e6 0x304024804d034e)) (q (w 0x11b4244824e8093 0x20c0a6815f188a 0x6140c3804902a2 0x13605c80c10312) (w 0x5520a5c8670fe5 0x53c238811d01c6 0x544026814b0cba 0x68c0c48185030e)))) (q (q (q (w 0xec0228049075e 0x1ffa026c0c1105a 0x108c1de84ef09d6 0x304226810d029a) (w 0x27b4150872c8297 0x4040a5814f00ce 0x329c389871d0d72 0x54416187f3120a)) (q (w 0x11402483af0346 0x134060882d0076 0x11341668b5c809b 0x13437b8a11104e) (w 0x114060817f105a 0x304079818e809b 0x13bc0a740c187c2 0x9c2118a9f0182))) (q (q (w 0x1240a8804d011e 0x2914244813e809b 0x49c705844103be 0x12ac2118421153e) (w 0x1240a8804505e2 0x30605c804d0112 0x11341668151161d 0x3040718827009a)) (q (w 0x246a022c0450092 0x262c37b872d0346 0xa8429f860c8093 0x329c2ed8b26809b) (w 0x2e41b840c1940e 0x3e05c800e8203 0x23c209fc0b91641 0x2e4282414b8172))))))) (q (q (q (q (q (q (w 0x55605c84d2829b 0x12920afc0b915f1 0x2e457e418f8172 0x6c605c8986834f) (w 0x33a20efc0b917c1 0x2e440142338172 0x93e05c8bcc8487 0x42a128c0b90e2d)) (q (w 0x2e448f410b8172 0xb1e05c83368547 0x249a166c0b919e5 0x2e40d742f78172) (w 0xcde05c8c16835f 0x2a011c0b90045 0x2e4201400b8172 0xd1e05c8aec867f))) (q (q (w 0x13221b3c0b91555 0x2e45f543698172 0x4605c801086db 0x9d2091c0b90245) (w 0x2e41dc42758172 0xdbe17f8c128173 0x4fc1b8c0451581 0x21e21d8caf7074b)) (q (w 0xd7c50643b58ca2 0x12721afca8306ba 0xd7c42a43b795ce 0x7fe10d81fe86bf) (w 0x21e21afc3b506bd 0xeda1afc35f062e 0x20f21acc35d06b2 0x21b21aec35f01ea)))) (q (q (q (w 0x1eca1acc35d06b2 0x20f41ac84b701c2 0xd661ae886d06be 0x77a1aec16712a1) (w 0x2b5a1afc36f184e 0x27ec6558def0c1e 0x18ec3098aca86df 0x109c29643b58c7a)) (q (w 0x8160c58204876f 0x1c8c2978d3d11b9 0x10e46f043b998c2 0x1c8c1dc89b70d3e) (w 0x98434e43bf98c2 0x19e21ebc22304ca 0x32544a6825f0566 0xbac5ce87391956))) (q (q (w 0x1e2a1f9c35902c2 0x574186415382a6 0x3c4411897082bb 0x31843718dfe8807) (w 0x221c6718b14880b 0x21242158924882f 0x87220dc26510a2 0x362c2158b8308f6)) (q (w 0xadc20d8cd505d2 0x24144b18781162a 0x19ba10ec417080a 0x106e1ac806f00da) (w 0x21346a38d7505b1 0x8763bf867b043a 0xd6439c894d0cf1 0x1f0c40788b70853))))) (q (q (q (q (w 0x356c46e443399f6 0xb0a22cc32d0883 0xacc15e88650472 0x226422c84330656) (w 0xace3d6803a8473 0x5c40bb8ce1100d 0xaf6685889482ef 0x2fbc1fa842d1bc1)) (q (w 0x10ce25a852e87eb 0x11665368b7f0ca9 0x30a22ec4b70a5d 0xd64290855f0742) (w 0x11ae1ac881888cf 0x112a14fc29f18dd 0x108c20e84ad00f2 0x32e1c780ca80f3))) (q (q (w 0x112e1b884cf0719 0x243a11bc2371929 0x122a206cd4d081a 0x3ac426446d8d3e) (w 0x1f0c34f816a88df 0x120e29a88d088e3 0x219406c80eb0351 0x14aa0d4c2ab0cba)) (q (w 0x572242c9331a1e 0xbac0a9415d85d6 0x3643e187e102a7 0x24f2243cc610dc6) (w 0x5741ab803b04ba 0x6643c1879f123a 0xbac0a982d90fc2 0x1a7c24241538f86)))) (q (q (q (w 0x2f406c815282bb 0x329c3658c610dc6 0x10a205ec0eb109a 0x8942de41539066) (w 0x4542c2874b0eee 0x11ac4688cf90dea 0x14a4150844f06ea 0x1a7c0e6893915be)) (q (w 0xc443e188b7101e 0x1c4c6308723110e 0x22643c08743120a 0x2ac4a8803b06b2) (w 0x6a44548119017a 0x1e7a188c0d901da 0x364076831108e2 0x1ce2188c0bd110e))) (q (q (w 0x2e7449f88331b56 0xc440a881670f3e 0x22dc4078c610dc6 0x6a445480d90f86) (w 0x11bc1ac80bd110e 0x1104075884d090e 0xc461ac89e6817b 0x14021bac3590e5d)) (q (w 0xd641b1442986b2 0x11061ac86f486c7 0x1be2227c3591341 0xd64337446b86b2) (w 0x161ac800488df 0x141a1e7c359079d 0xd642bc447186b2 0x5d61ac8174890f)))))) (q (q (q (q (q (w 0x32da244c3590b75 0xd64678448b86b2 0xaee1ac82ba8937 0x3562158c3590561) (w 0xd64262449d86b2 0xf961ac83e4894b 0x31a06ac35901a9 0xd645fb40c786b2)) (q (w 0x12f61ac8738894f 0x12e2147c359051d 0x351c50c435986b2 0xea25cc84d0076) (w 0x18c64b44c5945e 0x71668c81c480c7 0x117214bc2971b21 0x10940a787c302a2))) (q (q (w 0x1d64095808901c2 0x132644c8c610e46 0x107a266c0450245 0x22c4a98bb30bda) (w 0x2c7c09144d38372 0x14c401581bb06e6 0x19c247856f1622 0x281c4a087e70332)) (q (w 0x1c4c35c82631b8e 0xaac0fa8905194e 0x235c1ec84d30076 0x1e9443582ab0a76) (w 0x19c2247c65d0dca 0xf6400384990112 0x196432e848f12b2 0x134e0448a86891f)))) (q (q (q (w 0x132226ac6f10509 0x134c1ec87711206 0x224247803b1372 0x1c33844c98256) (w 0x137607a84d987b2 0x2eca264c0890992 0x132426e81b9193e 0x26e409584d30112)) (q (w 0xd941c380788993 0x1e602283d90246 0x1e603c808909b1 0x37420e8b9f0ac9) (w 0x14ec0da84cd0712 0x1e415583d90cb2 0x193c32e848f0992 0xe260c581c280f3))) (q (q (w 0x1dc4003804b14c5 0x107603c808b07b2 0x124c16782e500d1 0x13cc1a284f50922) (w 0x384c23081df0246 0x23cc37281a704f6 0x34156841f084a 0x80c3278afb0556)) (q (w 0x1dc403c841d14c6 0x974045800707b2 0x48e04f814e80d3 0x22c1ec841f12ea) (w 0xb3e02284f2855b 0xf6420e8069055a 0x13d40a889f880d3 0x11844e784f30142))))) (q (q (q (q (w 0x764020841f084a 0x2ecc5ea89c10386 0x298c101864f13ba 0x107432c8069000e) (w 0x1e404583d90ee2 0x4041fe82ce80d3 0x107c479841d00d2 0x13ca034c08b07b2)) (q (w 0x344e789750616 0xf6404581d9883e 0x2702156c12b00d2 0x192185cbb317aa) (w 0xc2c2f6842f099a 0x14ec327807913ba 0x19c420f86590556 0x1b9400388f300d2))) (q (q (w 0x19604583d90256 0x19603282770765 0x8be101822f00a1 0x8bc0288a150139) (w 0x52c68f409d8116 0x162c09182848297 0x274125856718e2 0x1c338841f045e)) (q (w 0xf64155853b00d2 0x194045812b0cb2 0x4dc0b4891280d3 0x26e464a82e50c92) (w 0xbdc0a58a871046 0x2f5432e864f083e 0x1a45d989dd00f2 0xab404583d90256)))) (q (q (q (w 0xf640ec406580ca 0x36cc3c740698932 0x4e4505409d909a 0x214c0c789490cee) (w 0x25d44e7865d09e6 0x1bac35c88f3083e 0x209c3b882ab194e 0x384c03c83d900d2)) (q (w 0x19401d8a330cb2 0x33240f040698c9e 0x5b4071810709b2 0x384c0328079029e) (w 0x26e420f81a70296 0x193c32e88f3029a 0xf6416783d900d2 0x13d4563841e80cb))) (q (q (w 0x2db4022815109e6 0x196044806507b2 0x1e74691891b0f35 0x196095806480d3) (w 0x253a03ccd050819 0x1ac12241079866 0x6e45d5412384c6 0x52e6f98bd28273)) (q (w 0x53644f8d0506b5 0x34ca0c7c06b0929 0x3644b882790256 0x63c01d80df029e) (w 0x19c1688557085a 0x10b4619880511d2 0x4ae0a6889f06f6 0x5943f38637115d))))))))) (q (q (q (q (q (q (q (q (w 0x33941f2418f885a 0x3254487826904da 0x230c46b8dc50782 0x766435842d1036) (w 0xf3c0f0c3e713f1 0x23a446184b30962 0x165c487889f06f6 0x136c32e89b903b2)) (q (w 0x1f9c1bd88e9031e 0x10b40a6812b02ca 0x532095cc33113e 0x4ae095885301c2) (w 0xbb431d85fd05ad 0xec046895e829b 0x4a409a886a831f 0x267412e811b0fce))) (q (q (w 0x58c0ab852e8237 0x116204ac09517b2 0xc6a0abc5830172 0x90201cc3190072) (w 0x14d419689190eba 0x32743c0877f1922 0x203c45b88d11292 0x8be012882c83b3)) (q (w 0x265c06f89bf1059 0x30b41a583188497 0x1dfc653867b0d02 0xa3c43a426d8526) (w 0x84c1c489f2851f 0xadc1d48b30855b 0x1c8c1aa83571b6a 0x4fc55442cf8dc6)))) (q (q (q (w 0x4bc2f3430b9c0e 0x4fc664412f8b06 0xb2c185431b9c0e 0x784208430b8636) (w 0x7864828709084e 0xb3a140c2811b39 0xc6e2f285e3044a 0x296c6ae8b3f10a5)) (q (w 0x26bc01d4345909a 0xcb40e4827286b7 0x104c4a486bd0656 0xe260b187a484e7) (w 0xea1d4c1630f35 0x77416643c193e6 0x2d0a1e7c25904b6 0x26e465843e782c2))) (q (q (w 0x1036257837087fb 0x4f609e882307cd 0x1fcc6aa81190191 0x38c09340c982a2) (w 0x317401d4119827a 0xf9e05e8702827b 0x1046658834b1579 0xea20ec67908d5)) (q (w 0x33c085442784fa 0x2841ee81dd05ee 0x1ffa016c02d0146 0x1eb401d80a187e6) (w 0x102c076816f0dc2 0x1fdc07a898b01c6 0x3cc076865d18e6 0xbac50c40a39046))))) (q (q (q (q (w 0x33e37b8b430346 0x262c4168a110076 0x2d0a085c0f302fe 0x5bc37087570142) (w 0xc8439640a181da 0x1bdc49781f503bb 0xc8403380a08643 0xc8607687f70fe6)) (q (w 0x262c08580a10fed 0x3cc41180ed01ea 0x193439640a182ce 0x3b43ff8bbb078a) (w 0xf74327897087bb 0x1c245ae8373082a 0xc840508067120a 0x1fdc0bf898b0076))) (q (q (w 0x3cc07688230216 0xb62050c0f502ce 0xbac5ce86cb04aa 0x38c040840b194e) (w 0x208c4c5817b0142 0x28c07a80f301da 0x318437181528143 0x364411872c8147)) (q (w 0xe4c23f410b81be 0xb5a03fc00700fe 0x313c14884a70696 0x1f7a0a9cca70d96) (w 0x316c629815b0216 0x243c56489088217 0xa4636582d684ab 0xc8600b80191235)))) (q (q (q (w 0xea1eec1cf1ad1 0x80401d427784ee 0x210c1bf88488403 0xcb46bb437f907e) (w 0x105619683548817 0x29bc4c484251b7d 0x1c440a6849e885f 0x32aa0a6c8fd0cf6)) (q (w 0x1e246644459826e 0x2b941b44461990e 0x109412e8a6c88ff 0x1c446f7829c891f) (w 0x276c01d429d8efe 0x124e5e0803a8923 0x34c20fec34903f9 0x160c2044495836a))) (q (q (w 0x6a60d487028813 0x129e4418c8b1191 0x792264c435121d 0x1bbc22344cd9326) (w 0x211415d885089a7 0x2d5c5a442bb9092 0x23542158dbc89b3 0x222c45688db119a)) (q (w 0x2e0c5aa888a89bb 0x92462f824689d7 0x13b666188be8493 0xaa139c29304e5) (w 0x3a467f440d881a 0x13be375835481d3 0x26c2279c17916d5 0x36540bf808b0cd2)))))) (q (q (q (q (q (w 0x19c4f6408b8122 0x14062b784210332 0x22e1c780ef0115 0x337c21983a70769) (w 0x22b417687fd1122 0x9c421c8942876b 0x12d41b8802a8a0b 0xb3c2f24507895e)) (q (w 0x13dc22042cf8856 0x2bd420745098306 0x32e0658370881f 0x14562a4854b0bc1) (w 0x214a28bc9930c5d 0x1d4416745219292 0x2fec07287b48a4b 0x149e17282fb053e))) (q (q (w 0x222c25a80e90055 0x15040c8807681d3 0x18bc172852718de 0x222c44381b901d2) (w 0x3a624a803a80ef 0x105637184150a49 0x12565aa84eb11b5 0x13ae4d8804f13e5)) (q (w 0x214c40d88c304e5 0xfc459a8afe84e7 0x15242a5875487e3 0x149e0f883188a4b) (w 0xa7e0dc829f17f5 0x203a294cacb1211 0xea296c1711a9e 0xbb4471436d86da)))) (q (q (q (w 0x22b46db888a8a5f 0x150e04b8121021a 0x19e4220848b076d 0x1b0a1dbc3310306) (w 0xaa2a2c4fb065e 0x108c21283911c1e 0xe2c12183e1083e 0x12ec1ba4243800e)) (q (w 0x10ac6458b830a32 0x94c01d43758a4a 0xa4c17682d684a7 0xb5e3bf867b1092) (w 0x11cc25f8ab10705 0xbdc4878e0f13f2 0x1e9217bc407084a 0x288c0dd43838256))) (q (q (w 0xbec07287c88717 0x238c090838b0c7a 0x29c42940e597ea 0x1db447188dd01ca) (w 0x1b9c6d840e598c2 0x1da430b83130b42 0xcac19686790e9a 0x16821c5c77f0eba)) (q (w 0x52a0f8c1f10446 0x32441c581d10392 0x3ea0a5c535192a 0xd245c285e5044a) (w 0x3ee2b982f505f2 0x1d2a0e4c3a108d5 0x96c01d42238882 0x96e0d38420844b))))) (q (q (q (q (w 0xbd633c876908f9 0x2762048c0910075 0x2a8c5368cc90172 0xe462c189d30c4a) (w 0xda413e8b2d1879 0x160c1188a6d0502 0x274c2638d6c8503 0x9462c1828104a2)) (q (w 0x254a140c6210201 0xd5a1f0c64d0a76 0x344442b442384de 0x108e174842288e7) (w 0xe42292c0470be5 0x1526326853b04a2 0x1502265c4cb1651 0x14ec12845418602))) (q (q (w 0x172447542518c9a 0x2e46ae83051712 0x160c0738b3f1992 0x52c0f882408a97) (w 0xc6c64e454f8a6a 0x2b5218dcc610ea2 0x15465488a4d089a 0x146a2a7c54f03b1)) (q (w 0x160c13e81e90d5a 0x9f60bf84f283d3 0x155c1b884c70c0d 0x13ce4a0810a898f) (w 0x13222a9c6790939 0x21402d44c9897e 0xe04188405b8886 0x15dc14a828b051e)))) (q (q (q (w 0x68c05682db019a 0x20ec43087f110ba 0x1dfc399867b10c6 0x1cc0028684810b) (w 0x297c5aa840c800b 0x2d2a1c0c90512c6 0x256c04989bf045e 0x168c3078d8e845f)) (q (w 0x13d426f84e113f6 0x1c7a206c77d0e7e 0x8ba26fcceb0936 0x12e4ad80290096) (w 0x13864df82791059 0xa3405284e3063d 0xa5a052cca70d02 0x2940c184710936))) (q (q (w 0x21d42d285b90796 0x1cfc3f6884516ea 0x21240d2819d0efa 0xc7e071890c852f) (w 0x13e427b84c91a71 0x221c44585350ae6 0x1ccc441887f10fa 0x113415a43cb8efe)) (q (w 0x117a271c62d1b4e 0x138c3078b33081e 0x113c1b1870b0eca 0x11ec5588551073a) (w 0x45c2398b83095e 0x1c2442e88651c1a 0x1dfc3ae890512c6 0x103e24c877d0e7e))))))) (q (q (q (q (q (q (w 0x2bfc1e4832109a5 0x2afc6a48b830966 0x2184432811706f6 0x24144b1870910ba) (w 0xdee3bf873302ee 0x258c5b78b8311b9 0xdc447a43c9920a 0x19d4263444f895e)) (q (w 0x2c246d9879088bf 0x14dc30244c790ca 0x1f241fb88ae89a7 0x215c67e816a87ef) (w 0x2e92271c7b10f22 0x5fc51f444f889e 0x6fe11d81be8aab 0xea106c20d0075))) (q (q (w 0x23401d41b7836e 0x96612c803a811b 0x83a13dc27b0075 0x8ec141420f8476) (w 0x826104803a8507 0xea0dcc1b90075 0x20401d4087810e 0x24e049803a8103)) (q (w 0x702101c2030075 0x1d3c01d41c18476 0x157652a803a8ab3 0xea2afca130075) (w 0x294401d456391f6 0x15e6527803a8ad3 0xea2bfc23b0e01 0x275401d45879412)))) (q (q (q (w 0x1646577803a8b1b 0x28422ccc23b16b9 0x289401d45a18476 0x16ae4f2803a8b47) (w 0xea0d8c1b10075 0x2ff401d45bb9766 0x17165ff803a8b7b 0xea2e6c23b1631)) (q (w 0x2a2401d45cf96fa 0x174e4e1803a8ba3 0xea2edc9b10075 0x2c8c01d45938b26) (w 0x179e4a9803a8bcb 0x2a5a031c0630075 0x8ec61e45e98476 0x17be5a7803a8bd7))) (q (q (w 0xea2f8c23b0d7d 0x244c01d424d849a 0x17e660e803a8bef 0x29fa2fdcbd70075) (w 0x8ec55945fd8476 0x181e5ca803a8c07 0xea03ec07d0075 0x326c01d424f849e)) (q (w 0x18364a8803a8c13 0xea163c2c70075 0x8401d461192b6 0x89e11d82268043) (w 0xea30eca690075 0x30a401d41af835e 0x8e11d80228c43 0x37aa312c9cb0075))))) (q (q (q (q (w 0x8ec0e246278476 0x75611d81d4838b 0xea31cc23b1461 0x380c01d40298052) (w 0xae615c803a8c7b 0xea31fccd30075 0xc5401d464195f6 0x13a611d84e8862b)) (q (w 0xea008c0110075 0xfc01d45bf8b7e 0x190e6a2803a807f 0xea087c10f0075) (w 0x2e401d464b9026 0x194e553803a8173 0xea291c5230075 0x6b401d427584ea))) (q (q (w 0xece1d9803a835b 0xea13cc2790075 0x20b401d437986f2 0x198e6a9803a8cc3) (w 0xea332cb4b0075 0x81401d4667992e 0xd761ae803a840b 0xea26ac4d50075)) (q (w 0x8ec25c411b8236 0x55e0ab803a8477 0xea09cc1390075 0xf3c01d44098812) (w 0xab6156803a879f 0xea125c24b0075 0xf8401d447f88fe 0x16e02d803a87c3)))) (q (q (q (w 0xea25cc5410075 0xa7c01d44eb89d6 0x8be117803a853f 0xea270c4e10075) (w 0x12c01d41e983d2 0x22e045803a8097 0xea03bc0770075 0x464647403b8a96)) (q (w 0x2a400e86c68a83 0x2a60448c0a803b 0x8ba1b7c45706dd 0x191a025c04b00ca) (w 0x14f2140c5890502 0x209a29ec53319d6 0x152e25784b706e2 0x1626308811b045d))) (q (q (w 0x1b8c1ab825d0b9d 0x218470b88648b9f 0x32440cc84c48cdf 0x131665386cb12f6) (w 0x27d4125c1650495 0x122233ac093098a 0x177c2f1832d0aea 0x33f2244c1fd193a)) (q (w 0x2ec41385e381c6 0x21a443288610cde 0x1982337c2d11aa2 0x82c41380ed01e6) (w 0x173c330467785a2 0xbb46308677017a 0x9ac19582f48cef 0x252464a876d04de)))))) (q (q (q (q (q (w 0x127a137c2ed18c2 0x1a843b2861508f2 0x173e63085ce85eb 0x49a33dc6630b21) (w 0x19ea270c4e101be 0xd3433dc0df01b2 0xca464e467d82c2 0xb4413c86768d0b)) (q (w 0x19dc66a88dc8cef 0xdd446746778c9a 0x1c8c3a888dd111a 0x19342cb867718c2) (w 0x150425a86188cef 0x238c33b864d05da 0x28d412c46198c9a 0x329c12e86cb0cef))) (q (q (w 0x1a4e04982ed1292 0xdcc398853913d5 0xcac210867912f6 0x97c13086cb0e66) (w 0x1dfc64a84430106 0x68c3d28949194e 0x206c46188cf159e 0x165c34982ed10d6)) (q (w 0x350229cc6190c9a 0x3b409546938142 0xb442628273031e 0x1b2c63086e305da) (w 0x233c150812b994e 0x21ac30c85d5111a 0x233a0c7c64d0a72 0x9ce65386cb1966)))) (q (q (q (w 0x63e176864d031e 0x9ca29cc2790cf9 0x63c29c864d05da 0x63e32688e305a2) (w 0x19243238b171759 0x324412e867684e7 0xb6a29ccca70d96 0xd40ff46198346)) (q (w 0x1fc4430898f125a 0x15342a38600806b 0x9ce267827283ff 0x25ec195819b1995) (w 0x21844038293065a 0x8a22a3ccd71966 0x2043c842298346 0x14e6648853904e2))) (q (q (w 0x240c21182e70069 0x2174432819304ca 0x329c35c8c610dc6 0x7b430c8cca806b) (w 0xba4173831902e6 0xa4c0ff85470696 0x1536326886a8a8f 0x1f2464e824b1371)) (q (w 0x24c26281fd05d6 0x1a0432685970cef 0x1dfc3ae81ff194e 0x1e9234ac54d0526) (w 0x324426282710102 0x322c5c1847b0912 0x233c46e888d0856 0x1a043ae81ff0d2a))))) (q (q (q (q (w 0x329c3bf87230ea2 0xa4c326859718c2 0x68c54744898a9a 0x1a5614988cf098b) (w 0x19342cb8489006a 0x1e444b9835c806b 0x35540a3816301be 0x37c06c89708913)) (q (w 0x198e06c86628d37 0x1a8e0b0869b0699 0x53c331c663024d 0x9e435146a78c1a) (w 0x1a8e01a864d05a2 0x3184371854711b9 0x1d7465386810d96 0x116c26946a98efe))) (q (q (w 0x19e4339846f0e62 0x1a8c354854c88b7 0x63c3168597006a 0x5201ac2a10c9a) (w 0x19da00ac8af0d36 0xa4c0ff8ca70d02 0x153434a877f0eba 0x11be15085970c9a)) (q (w 0x10ec1e9824d0be5 0x9dc102424d8b82 0x1c541758290840b 0xe52148c3f70f92) (w 0x92c4dc87e716ae 0xa4c45784570522 0x544270439590d6 0xf4c213805a87a7)))) (q (q (q (w 0x193434a886a80b7 0xd4237805b07a7 0xae202dc2a105a2 0xc1c13942b982d2) (w 0xcb40cf8678860f 0xbac3e2883312f6 0x1b2c63086e3097a 0x1dfc3ae81ff194e)) (q (w 0xc1c1c1419f8526 0x22bc0cf87c90572 0x22343ae881b119e 0x1bda183c2930efe) (w 0x1532237c0df01b2 0x63c32c864d060e 0xb4401a820500b6 0xa8416882790cfa))) (q (q (w 0x16e5ce87c8806b 0x263a01ac3d30069 0x259c42b418f84c6 0xd4150420590c2) (w 0xc1e4dc87c4806b 0x15521e9c4b51bdd 0x12f6079810f01da 0x1a6a269c0df12e5)) (q (w 0x36439444e1821e 0x23722aac10f01be 0x110c5a945c18c9a 0x19f60d082da8cef) (w 0x238a22dc1ed08b5 0x153432680a7814e 0x1a6e0b482f08d2b 0x37c25083730b31)))))))) (q (q (q (q (q (q (w 0x97c19585288d47 0x252464a880f18ae 0x2422294c2ed162a 0x14a462b8e0f074e) (w 0xbb41688827162a 0x14a633f82d8874f 0x30da33fc6950541 0xa04324469582aa)) (q (w 0x2c9454e428182aa 0x9942f0458b8b16 0x11cc132831a8bc3 0x1aa63f8886510ae) (w 0x2e2432f84270891 0x55460f44499586 0x117c1ca88268d5b 0x193433f82d10126))) (q (q (w 0x23721cac0350cb2 0x7fc0fe881b082a 0x223455e86810eba 0xa4c6308ca70efe) (w 0xd42ab859710d6 0x117e326867f0c5a 0xe2400a811b0c19 0xdbc457401582a2)) (q (w 0x117c24482930a82 0x1964326867f072a 0x183606c87f28237 0x240c21182e70581) (w 0x206c46e82c1962a 0x1b8c3ae829303fe 0x155c2cb8c610efe 0x19fc01a854d0c5a)))) (q (q (q (w 0x5cc22d46af8c9a 0xb9c17483190072 0x19f40ff8abd0696 0x1dfc36586810eba) (w 0xe61498541194e 0x1ac6357845b90d6 0x193401a85570b2e 0x165c358811a8d67)) (q (w 0x46e32680350aae 0x2e40ab85fb17d1 0x97404a87a48173 0x1f2470381ad05d6) (w 0x2e425784cf027e 0x26e412e84ee812b 0x14f42708b890ec2 0x209c0f382910b4e))) (q (q (w 0xa4c16888af012a 0x196408d83950a9a 0x25601a867f0c9a 0x49c66c8c011809) (w 0x11fc32f8a950802 0x16bc5618449027a 0x54408c81e70b4e 0x160c3268395012a)) (q (w 0x25633f80350236 0x33241fd830506d1 0xa4c14880b982aa 0xec41b3854d104e) (w 0x46c32c864d05a2 0x28a0abc0350cfe 0x206c3e4805b04be 0x14f40f340a39186))))) (q (q (q (q (w 0x1d7405180e3104e 0x21ac44688af0efe 0x193433f803505a2 0x55c04a811b0cb2) (w 0x2e465d87908147 0xe20abcd5502c6 0x28c0ab85570b2e 0x19fc01a811b012a)) (q (w 0x25635983948073 0x5543b08b1d1991 0xa4c45782910a7a 0x50c12e88270a9a) (w 0x170c6b883b106ce 0x19fc16880950cb2 0x25601c864d006a 0x28e04a86af08bd))) (q (q (w 0x2dfc314889b190d 0x8c46b8825d04fe 0xd433f80950146 0xe601c81910c9a) (w 0x196401c864d0029 0xd42ab859708b6 0x104200ac0390c9a 0x541504035821a)) (q (w 0xdec2078826802b 0x5443182d110ae 0x324431b807a8073 0x156c2ec85d7193a) (w 0x19a443a83730b72 0x193c42d802903d6 0x1ccc16880390126 0x218442e87f10efe)))) (q (q (q (w 0x108c33788631c1a 0x5463086e310ca 0x27c2bc403990d6 0x38c2c385bb026e) (w 0xb6c34182ad0332 0x19a45158027185a 0x24c025864f0052 0x5465386cb05a2)) (q (w 0xdd4463407b8526 0x1c8c46888d5110a 0x209a04acc610ea2 0x2332051c31f092a) (w 0xddc061411b85ae 0x18cc17588ad094a 0xf2c6da842b157a 0x11e40ff8c610e46))) (q (q (w 0x1dfc3ae86010c0a 0x1df439f8ab10526 0x50e168811b0a6a 0x50e0a1820b09b9) (w 0x184c28c81f119dd 0x236c0ec88870af6 0x1c8c0518ab10286 0x1df439f873318c2)) (q (w 0x14d4300860508f2 0x1dfc3ae82d10236 0x1cb204ac0950526 0x1f7c08780df01b2) (w 0x229c0cf82b10f82 0x202c4688885118e 0x1dfc3ae829303fe 0x243c0508a288147)))))) (q (q (q (q (q (w 0x369c15884af0fa6 0x7fc3b987f510fa 0x1d9a08dc77f0eba 0x209c30b84b30882) (w 0x2ac455e8da705ce 0x46c6da8b83095e 0x180422684790c1e 0x1c8c16885350c0a)) (q (w 0x7fc3be873f18c2 0x18b43bf875d0526 0x30c27b81c88237 0x10ac5c187251aca) (w 0x220c20a88a505ce 0x46c4038abd094e 0xa4c0ff8c610e46 0x28c316877f0eba))) (q (q (w 0x203c2a788c88237 0x7fc3be873f0e66 0x46c3bf875d0526 0x193c04a862d0146) (w 0x1ee01c801500f6 0x256086811f07f9 0x24c0328e230781 0x1b1455e40a3802a)) (q (w 0x31843918db5095e 0x1d7429a86010c1e 0x233c44682930efe 0x28c07288dd11ae) (w 0x1ec1498ca70d96 0x35a072c039002a 0x273c4ba8145147a 0x161c027804104b2)))) (q (q (q (w 0x1a0c156819901da 0x92c1ae802705b6 0xc6408683291372 0xa40f586691ba2) (w 0x1a0436582d10126 0xe41498015194e 0x1f2208dc0e500f6 0x22bc1e4819f09c2)) (q (w 0x46c40d88cf111a 0xe601c807b01ca 0xd60a88035029d 0x19c0408a291245) (w 0x24143848773006a 0xa4c08c877f0eba 0x193c04a86a680f7 0x544244804b00f6))) (q (q (w 0xe600a82d10072 0x28a03dc4831191 0x2561498ca70d96 0x1b8c209829b1961) (w 0x54653868118c2 0xa5408240a38526 0xc84072c3110d42 0xb9c1248d4f0436)) (q (w 0x68c2b98577189a 0x2b443188650326 0x1fc442e88611c1a 0x1ae463086e305a2) (w 0x1dfc3ae8733194e 0x231a056c039002a 0xe40568293098a 0xd244bd4105802a))))) (q (q (q (q (w 0xa4c4bc81a31c22 0x68424d80008237 0x47e2118d4f0306 0xcac196811b1192) (w 0x7d40d589790a5a 0x2b414981ff020a 0x1b2c35c8c610dc6 0xe43bf875d194e)) (q (w 0xb440428864815b 0x32ca042c039002a 0x231c2a3810585da 0x1b2c63086e311a2) (w 0x1dfc3ae8ca70d02 0x15040428039002a 0x7d41364143815a 0x1504042814302af))) (q (q (w 0x21ac042c039015a 0x46e08d88ce815b 0xa4c08d8619118d 0x1b2c01c8085015a) (w 0xe600a8ca70d72 0x21941688d510a71 0x2b629d8522810b 0x158a0a1c039002a)) (q (w 0x2c2426384e5077a 0x1c9418d419f8496 0x45c42b847307ca 0x115c14083e3033e) (w 0xbac000864f0f62 0x209c29c82e505ce 0xe42ab82d10286 0x241438e8c610e46)))) (w 0x18b4432885d0fe2 0x85810a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980508762),(1,139104395567159),(2,23575307942155871548686342),(5,9335174030109829619916),(7,98967590600843),(8,8892371076209278074926),(9,657604719695413264),(10,15772106807),(14,4726370954754116574936580775616654),(16,8486322025807008301102),(17,69823804979456633566838831),(20,70730646931628243549503534),(21,14362820694),(22,318540521018631162396648571755512374345868),(23,15906488491),(26,639574372965081121),(28,1080990366889304119),(29,626472924403044504870284869678),(30,136901748514995),(31,100616522113070),(34,1728719),(35,1941675),(36,4746653354684074017435684610555951),(37,70730646882077102776254510),(38,1099004767009914994),(41,170432422928422),(42,3991996744684384869592982791661288652735299618),(43,936862535705043083),(44,66497856833787026402918539),(45,138548666097712),(47,1121528814205984817),(48,871582331249684748320582844448),(49,8633913992795328143406),(50,14698537099),(52,579425458335449234233570484240),(59,337599989592382750654689843269511336542240),(60,76170222526780163112566799),(61,8855491124144945102947),(62,1040428280677720110),(63,70730683825116388485349511),(64,9731956782),(66,626470202290286038116068605984),(67,9597706286),(69,579425761895389517356815802414),(70,9597673518),(72,8634008573885799260206),(73,13892706350),(74,66196326413680219638915118),(75,1117019163707261062),(77,277330306866190676790396420130),(78,106394327382977051152007200),(80,14429692049),(81,74960263522849375241297952),(82,284758551158957378383563317290),(83,1135043453257211959),(84,1058472370632253579),(86,8634116676215210696750),(87,517972787932512298),(88,9335174029561080242357),(90,8523359635189950996526),(91,12215066710),(92,9187564043224837619865),(93,544997684231733304),(94,16107331696),(96,69520835506133846121111594),(97,481935193277063238),(98,108203325485551235583762470),(99,3166841946426044148029137236295895989476368410),(100,544749838129087620180164952097),(101,9150666051479267893455),(102,70730646787462470421659686),(103,69521167385394293544247343),(104,6125881982252345275668867631603802),(105,139092180795447),(106,34155844131274918505881634),(109,8043618171435868438560),(110,1121523315976560841),(114,276877832720684736982283334288412518613609320615788550),(115,119309226369078),(116,614090803558139171936909811758),(123,202317723697169),(125,7464226349789387355821755966365730),(126,819741454247182390),(128,14228750536),(129,9187577545776375971992),(130,1396182411850997807),(131,9298240005717674803214),(133,15704342561),(135,86321931575342),(140,1761313),(141,6288294769086558857078016349495343),(143,1961820298650179275774480985198573052492974512121751797787),(144,126456119214201),(145,1360130521329647633),(147,10201727009),(149,41873136323546954607562988853941092384),(151,76171514199764861501964403),(153,1135026963334430752),(154,3959816221),(155,136351656902713),(156,9187564043223428407342),(157,12282052694),(158,132502560841774),(159,136903762043084),(160,76472675473257231524511897),(163,102265050841121),(164,127008760971399),(165,492748808054210104164368166965532556541984),(166,15532703508846179180599),(169,30225322453890247338180627),(170,136903761952921),(171,4243233054552609906721),(172,70730646931578211273465906),(174,106394327545145124940087408),(175,139103053611165),(181,48383813427217),(183,80273610948643),(186,247605841542286926641138581510),(187,1612415116274950179),(188,91819019944070),(189,94018043199622),(190,98416089710726),(191,124804368777350),(192,111234457600773039487164461),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(199,463901001343180814),(201,8855274856800871374880),(202,101712409255968),(203,194621209362531),(211,132505379938511),(212,1080984316354281584),(213,4243233054552609906714),(215,70729023460508926341382190),(216,810744701494034478),(218,8523413677836462268531),(219,100616522227758),(220,127005875298350),(221,138555109851225),(222,1040432681274458250),(223,819747502366441519),(224,1035920284480225327),(225,1035927981128999046),(226,76171219020307545581469743),(229,7600896313666168094752),(230,188022327492633),(234,75264524664630714949877807),(238,80273610948714),(239,98967590625448),(240,43435876941838),(241,1121515067826962569),(242,1080977172481114166),(243,623997044324473768516387455091),(244,41875732783973081560175827736834490414),(252,1062218445477205542467281805337),(253,100067437764751),(254,6368961373795883984928796530057262),(255,203417369485362),(256,102815948431406),(257,95119232557102),(258,7261672152791911627048988138987567),(260,102815813951534),(261,544997683157721120),(262,129204093018158),(263,1053944578930204719),(264,65893320060437822446428184),(265,1053944578930204810),(266,8633913996085943459883),(268,12214550582),(270,74962256289203565623631904),(272,968373983563685942),(273,1643868845209387080),(274,93469629595694),(275,1053939631060500527),(276,468430992672481327),(277,1135026960583032919),(279,8634008573884255780910),(280,1121528813870252205),(281,75264524660127114047447193),(282,1121528813870096557),(283,8855274910680699306016),(284,594275901996646566211476758575),(285,8855473083357954768943),(288,4126125166018348756271647798104106132606124066),(289,2821381867769849424746181357440699256768765984),(292,91282754872004453815599118),(293,113809990819886),(294,8892389115898166353966),(295,8892389088407757897774),(296,76473745654668520271782003),(297,70730204160225929742893102),(298,8892123343588780605472),(299,91282754466637057448337422),(300,96768164479022),(301,1085484072321990798),(307,1117024664419754118),(311,2454453846526800965273302199451680),(313,7505108117011849831872943969165362),(314,810745249437671470),(315,132503030833198),(316,1058472368484212782),(317,132503030800430),(318,8523364149782950002822),(320,9335174024611533095065),(321,797231703320035375),(323,657604719695413281),(327,2332742054721878693805620354924578),(331,2609500278247919831964112394942857018977108007),(332,8043708243432174190624),(334,8486484171882576412759),(335,571984519989683820992238870574),(336,1925234),(337,616564870211051010642616639692),(338,842273747645841542),(339,1103501769634365555),(340,56826413423925238221193362),(341,1794162),(342,4746653355894328151246808166744110),(343,14698332214),(344,4169414570652834480157),(345,14429937710),(346,112443752355270242096283730),(348,132501419991086),(349,614087779435304772843621236768),(350,1035945572240769113),(352,276896101546914127460986777041680348085014395391066144),(353,1532018),(355,6973711529760827613230),(358,98967926169768),(359,68462706006797076615649057241429196832),(366,138554571628591),(369,100617260679225),(376,117659959230603),(377,544979538531262481),(378,56826870144009336161653220792470929442),(379,492763597581726603163388678545601907130374),(387,9297996768445903142937),(389,9187564043225575891120),(390,1441182670238515217),(391,1116993322700849286),(394,87971467452462),(395,2072690),(397,297139765346391501690844233760),(400,517972787932028935),(401,8486322022506594091054),(402,74961444560395731504414752),(410,247606446115881701997610811420),(411,98967590600871),(413,1245217),(414,9187460449436949430387),(415,1085495068377948360),(416,1360112928807854094),(417,1135011022429913265),(418,616563963000015300279711612982),(419,8523382166934332252302),(422,10200817688),(424,819741454112309264),(428,52174227224088951577941800193437548550),(429,1044962120432017454),(430,86321998733358),(431,9187320822454533054599),(433,1805998431794724936),(436,9187564043223227007144),(438,74962293209700666021363758),(439,9186996512698122297394),(440,127008090284239),(444,127005002620974),(447,569518312129322200471960215606),(448,8523328109439380848672),(449,9298122862641621360672),(450,14352026303791855362054),(452,16912613409),(453,492748808054210104164257477494990757494818),(454,74962256293718162583183475),(456,75264524642109967228846224),(460,517967839459205205),(463,544961395582771217),(466,1121523315238363340),(467,5030631857606467168518969733013536),(468,126453501706273),(469,9187564043225575850098),(471,12214255649),(472,1121528813870309583),(473,932341891499909166),(474,34349213746027491748670032388124106273476588175392),(475,479134189678546691000705604567880144519197),(476,1135039057157095456),(477,132505044328562),(479,76171182036730911396651040),(480,8633913987295756763182),(481,264946674421302480245042307089),(483,911199133143534076116367179830),(484,9298239996917419991072),(486,12175256457150223441930),(487,833264898251276334),(489,66528171745367),(491,4021732510230953451554),(494,1360118426701742121),(495,12214747190),(496,9335097463416457945134),(498,1837523629521952844),(499,131950657454192),(503,136351656386614),(504,911224822743391341560090714189),(505,30226503153601754792476697),(506,623986464931924225892377288736),(507,12618707973380399587415),(509,1121523315305160857),(511,75264155630656302309892268),(513,1135007721948594321),(514,9150666024530091565088),(516,9187564043225038725166),(517,3367551376800415157656411500290138221190660130),(518,5131915129939209256279175743225883),(520,517946396431884314),(521,1441218405239021600),(522,8356649896469834601653363630424096),(523,74962256181103973447884832),(525,14351922699557398528015),(526,247613398103517349159771635746),(529,1441214006856851488),(531,132503030603822),(532,30226576990133590396829724),(535,849299709194911080426949050393),(537,1585333595127021600),(542,12765664863547799822410),(543,1139547611097399374),(544,1824012830304206920),(547,5839142982),(549,72544072590571531473723507),(551,1117006517242740825),(554,94018781536390),(556,1116992773347008562),(558,1585314902959194137),(560,616566985868110800645122334872),(561,1072111691360620170398830813226),(562,120410819158130),(563,117269752556261899925921871),(564,255045874595977980374298140678),(565,1837523629186318408),(566,106394327527096638616862799),(567,126454105981030),(568,255045873156951779398740230154),(570,136353804640345),(574,113652751966364216383176756),(578,106394327545113238834118744),(579,299613227610234533879222730786),(580,102258474074145),(581,1837523629790265373),(583,1121528813869211697),(584,1085462629361762350),(585,1121528812326428718),(587,75263749811297729922900116),(589,14942272559708702466054),(590,1837523629521862681),(591,188022394642514),(592,188022394642502),(593,188022327492678),(594,297135835857889432578000748568),(596,1441253588738506769),(604,9187316318854703898670),(606,74962256293712111376474158),(610,56628540227631),(612,66528037380128),(613,9298280541962410467443),(614,9150666042132076609590),(617,837755852756820026),(618,594267440659900174887608541230),(620,856730678146176996343204773947),(623,503637012845616319352831089184252593659910),(624,138549002444846),(625,9150512904347959033914),(627,12765664863547799822362),(628,8560329705972183736367),(629,579425761341856577560853463086),(630,206724829847640),(632,101167352037514),(633,91282532722869768208785422),(640,6125859696912937899834266526113839),(642,1855549574513688593),(643,1040445325859299417),(644,2028471244718340748745637368234018),(647,138553297944732),(648,1585329197147226129),(649,9298244509316563935374),(650,202317723639856),(651,614082943732057839522166521888),(652,1585333594590093344),(653,5111783787106199814651092227203186),(654,12765628834750780792858),(655,34760565381070958293868591),(656,1135007169776058400),(658,132505111232683),(659,11585037196439035723821),(660,188570002710566),(661,193520221224992),(662,1360219032015683619),(663,138555108565047),(664,1121528813870399654),(667,194620672491619),(669,15705333875),(671,15705358563),(672,704545),(673,57494141424797629246681508794203988055),(674,409868251980709917),(676,76473745654668520809152627),(677,1040445325590601753),(678,15772106810),(680,61481845719324408449308839558192717922),(681,247614909260701791055377612825),(682,1116979029519302702),(684,64685206127272410330783790),(686,113813011087406),(687,103915459821614),(692,129203757473838),(693,9187496482082192269426),(702,13282160193960348811304),(703,8560329705972183662639),(704,13282196226605859799080),(706,109411771653779054783848495),(707,7933036814229268684846),(708,9298212969274355744814),(709,9187519004480456212649),(710,8634058125027579084846),(712,657603620183785518),(713,579425459663930110096673128494),(714,9150666051479267508390),(716,8523413684433464639535),(718,32342566095827116572925966),(719,12618090917005437362255),(720,69823804979453883109654575),(721,9335169526511208603694),(725,1085462629093359662),(726,1657386792527716399),(729,9187577558973266985127),(733,96768164454446),(734,828762946549137454),(735,1085496714423746606),(736,16108052592),(738,100614844530734),(741,100954604150796859099709454),(742,9187564044321865908271),(743,74220793348128),(744,114363102445614),(745,102816149495854),(749,1040432130646196270),(750,8855364976076176875535),(751,62129386946608),(752,1657386792527921199),(753,1117010917570846778),(754,576949579437753851419110195246),(755,1044962122311065646),(756,8486331036855090610223),(757,75264524642109965081051183),(759,842268247806033966),(760,569508639911113083534466506799),(762,136905640812658),(763,87971266125870),(764,1085468126852767790),(766,1035925232282550319),(769,623997044324487282064853745711),(771,1121523315976249390),(772,8597218666330316947502),(773,15705333939),(774,837753652592558138),(776,113810192154670),(778,1675403390463148084),(781,136905641074802),(782,1044962122310950958),(783,8338887703498350567538),(784,1040432681274720302),(786,129206509297710),(787,1080943079433035808),(789,1135035763589070963),(791,544997683224838176),(794,544997682687893536),(795,6107562013),(796,1080943079164600352),(798,8523413693231168675886),(799,1085458779393343534),(800,8486434621845811585070),(801,842267148361449518),(805,351602779697796339931573125146),(809,1040455772629164078),(810,9298280537014675341427),(811,9187564043225643262066),(815,1135044009322422387),(816,932325396476641326),(817,79174434144289),(818,8633913987296629211182),(819,8633913992795328397358),(820,8634058125027579355278),(822,109412029908202684592807978),(824,8486466158039661658246),(825,14315123789751604543522),(826,614080827189509258950987857952),(827,132505044304017),(828,15089887040847405711394),(829,84121900924961),(830,1396146124410445831),(832,3547451),(834,12683968544),(835,3318031),(836,3350799),(837,3514641),(838,1040449725382910154),(839,623997044287575753677314777203),(840,1116992773615460380),(841,9150422816412022808634),(842,1139547608614084761),(844,3514653),(845,963870386621128843),(846,33853944681719847509622818),(847,1080981568514555993),(849,846820810676030913433284829231),(850,3187043),(851,87971265364001),(852,594273485399421968808300372000),(853,102814740168737),(854,1121530461325533337),(858,11806461172968749006865),(859,16643981426),(860,3547439),(861,1139547610493157490),(864,14564311239),(869,3547447),(870,614054529363309102598229131288),(872,3350841),(874,1116995522328051832),(876,1035947225669755014),(878,13873086586887337082996),(879,103371644007129452095668311),(880,80273610948709),(885,3547457),(889,3318091),(891,1035908187906162790),(893,1139547610493419634),(894,1103481976277581939),(897,1080944184179867760),(900,3514703),(904,3449175),(905,3514711),(908,1639371844329545772),(910,3514715),(914,15089945614031377539106),(916,1116972981198831736),(918,1053922586415644778),(921,3449191),(927,3416427),(929,3481963),(942,3449203),(943,9335137988668561154249),(945,9298280537012527595635),(949,927825094242844729),(952,1040449725315760270),(954,623996742093032377856596476104),(956,9298244509318174679241),(957,1666451723256750181),(958,416),(959,420),(960,424),(961,113809990828177),(962,837768498012176429),(965,1441184320109936669),(970,8486466123397394456592),(981,684627416971264024),(987,193528072994848),(997,12415631392),(1009,968354193495605302),(1012,75264524642103368145567896),(1019,927821796849270862),(1021,842257252689756246),(1023,981864992377716826),(1030,8634058125577939419334),(1038,138550546104488),(1041,10537279627),(1042,9335174032310597722319),(1043,14362787926),(1047,114363102224523),(1048,4462655056206179551408873255616652),(1049,1441184319908610073),(1050,1116992773346951200),(1051,72845455256518530608226440),(1082,517973337956999210),(1113,1035926881885814886),(1122,129206576603275),(1138,1639370194860736556),(1139,14905419600110645796898),(1143,100615716085788),(1148,1117024659184681049),(1153,62126433886240),(1154,428),(1156,66527433523256),(1157,32438948806682),(1159,5906235424),(1160,119859049087000),(1162,11437526324480443850790),(1163,66528238829624),(1164,3481959),(1165,517972787932479526),(1174,11142297321521979711530),(1175,463901001343385614),(1176,1441214006924009504),(1177,1080983767806247005),(1179,1080949679992578107),(1180,188022327394329),(1183,1441182120080048145),(1184,11142315338119512449038),(1186,7637848342013284106256),(1188,66524144861216),(1189,1085481323408703627),(1190,25841274978329),(1194,1121523864993988761),(1196,12483747926),(1198,963850593868234838),(1200,6715272446999947296814),(1201,3514721),(1204,3481935),(1206,3357703783266283421725),(1207,106394622792062421254275089),(1208,138548264124550),(1210,8855432564711244300430),(1211,3481903),(1212,481918149437308975),(1213,11437499272096421175334),(1216,837768498281513018),(1218,139100435464246),(1221,819735405792378934),(1222,1121528812863619241),(1223,463901001410535438),(1225,1117010367546597430),(1227,113810192179339),(1228,113812004143243),(1234,277330306866150144393750110242),(1235,2892079),(1236,819739254083076150),(1238,102814740168794),(1243,12987642818566344540192),(1244,138550948626493),(1245,1035930179346415677),(1254,1035945575932190859),(1255,131955691233424),(1256,47834058006560),(1259,8634058125027579117706),(1269,13208332681418425950255),(1274,136349642858551),(1276,6174670880),(1278,8523413693231168536710),(1279,1441184319573041169),(1283,26391433527334),(1285,96723216208173269390852128),(1291,11585073225236054728730),(1292,3758546982),(1299,56826586155609843855182518111602556934),(1300,131955220938833),(1301,15436816583),(1302,138548934844507),(1305,131951059410991),(1306,170435509944375),(1310,131953543487632),(1316,136903694680169),(1317,136903694032953),(1324,87971266175115),(1327,6174736416),(1328,50583642456090),(1331,127007620407462),(1333,12684034080),(1337,931027632500442595834974175257),(1338,8486466158589753491595),(1342,12322888959833657188366),(1349,6174736409),(1350,8486466158589753508040),(1352,8486475169637500305608),(1358,1121523315976634537),(1359,113813212414094),(1360,1121523315976364201),(1364,1121530463808970968),(1367,842273196279382070),(1368,1630361895557636173),(1372,9298244509318241714379),(1373,73752592536779443454320793),(1374,63225878478903),(1375,12322934004626561294410),(1377,1121528814205984976),(1378,11806425144171730042905),(1382,626472924402985975673557475504),(1383,30789479956497),(1385,1116978479696125980),(1388,13429720619805338624043),(1391,1540294300586934359),(1393,481935743771099215),(1396,1080966725309087856),(1409,1117012564556595289),(1413,138548129701937),(1414,13318999609771288756258),(1416,127008761258150),(1418,62126165450784),(1428,9298280541962477576307),(1430,1139547610493149365),(1431,1121528812259319953),(1432,297137347494716231541116469282),(1435,1612416766616059942),(1436,1121515068766748853),(1438,1121523865061089449),(1439,9335174030110903435433),(1443,12013617286),(1446,827014676003959742973000204302),(1449,114363102445713),(1451,1135026963334258715),(1457,1630427866859126826),(1458,127007553347719),(1461,1040455773166624934),(1462,120407261847691),(1463,138553096110173),(1465,6936818044912748806298),(1466,8634112154473641828406),(1467,170427993604121),(1471,117112015798416),(1472,100616790687878),(1473,1585329197416046624),(1475,75264635363109005356892328),(1476,1121528814205984944),(1478,9335174027362191507637),(1479,12282323082),(1481,13355929156955920621615),(1485,1837532977048485940),(1486,3691380761),(1490,136353804386393),(1491,1135035755065368651),(1492,963883580156223566),(1495,1121499123901980838),(1501,138552894636166),(1502,1121514518809747640),(1503,1044952773643403353),(1505,1080977172481056822),(1507,119311374590104),(1508,10268786742),(1509,1121528814205788361),(1512,12322888959833657434129),(1513,13208386729564038815782),(1516,138552290705489),(1517,1612345298024603689),(1524,16913195146),(1526,4746653365566915461945481910894726),(1527,1135024764042739744),(1530,1135043460975173737),(1532,16912932888),(1543,13355924648408021327914),(1546,124806650757288),(1552,113259361976353),(1554,1859771),(1557,96768432914478),(1558,1396179110363332663),(1559,1121521114201645228),(1562,1053941280395296874),(1563,1139547609419391129),(1564,927840490828922958),(1565,8486430115490425069607),(1569,8043483057952845250653),(1573,1085495067438088337),(1574,1441214007192444960),(1575,1396148323769171987),(1579,1117024663345430617),(1584,413),(1586,16980459747),(1589,1116993322163945592),(1590,102814740168732),(1591,6863017558368784269427),(1593,113812004118673),(1594,411078048925814595148352666896638757109794),(1598,8523413693231168536719),(1602,16913195032),(1603,1121530463808970936),(1605,62128313196576),(1608,3758489632),(1610,4026990624),(1614,4026925088),(1616,1116992772810154000),(1617,50033148035101),(1618,96723215973965194959642656),(1619,432),(1620,11878727712),(1621,3758546994),(1623,120407261945991),(1625,1396172513092231215),(1633,206716307021912),(1634,1121528812863414441),(1636,1121528813870317752),(1637,503637843795665278203456558679590902759458),(1638,50032946708506),(1639,76472675437228434505547921),(1640,11807051246225364213792),(1642,544997681010171936),(1643,1441214007192518703),(1644,10470162465),(1647,1693419987324821559),(1651,138555109343321),(1655,594245071879327059109264850984),(1658,108203104088588605979025455),(1659,9150639005135377129515),(1660,8855491099955487432747),(1665,11807033199947459985440),(1666,138552827641945),(1667,106394770402106484475428896),(1675,1135035761440448555),(1677,1053959970750283865),(1678,963872585039945786),(1680,9150512881256066572303),(1682,8892168412026620747834),(1683,1116994972370288697),(1687,8486484144393913065499),(1689,1135035763588194379),(1696,1117010367815032890),(1697,1117012562409136157),(1701,614090803521155593098198638624),(1702,5906292806),(1703,1360149213027319846),(1704,1116994974383554617),(1706,102264782405665),(1707,12323069112615382417487),(1711,176477522493472),(1713,1855545174051389472),(1722,1117024661197946937),(1723,411078048925822023393198867443441444667426),(1732,188029843734615),(1734,4026990640),(1736,481917599077490714),(1737,227055057428550),(1740,517964540790104090),(1741,12765664862997775466522),(1748,14563377184),(1752,58830449360938),(1753,1585329197415661585),(1754,1585329197147611168),(1756,7018293144695921571928420030791706),(1758,3948067152569081397327),(1759,124528251687765581851000857),(1761,50031738830877),(1764,56630755123279),(1768,517946396431958042),(1769,34759864332729216101974071),(1775,138552290451537),(1776,684626314170916880),(1777,103372455717966320763822167),(1778,13577938658613609168944),(1780,120407060586638),(1783,63228026224727),(1786,12322906976431257542670),(1788,927827290380279867),(1789,8634004010904221769771),(1790,981868287690743863),(1794,136349106503713),(1795,1121528813870227632),(1797,10470228001),(1798,8634112156672665083962),(1799,66526292607008),(1800,91277847448039477437923375),(1802,1135026960583024723),(1805,1116979029653635192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27d419785550fc9 0x45e55e82ed0146 0x4056836f104d 0x45c00a829305a2) (w 0xbc2042c039010a 0x20433141438496 0x32ac1768728833f 0xb4422c829301b2)) (q (w 0xdbc00041ad8526 0xd40468087035a 0x2142a084890526 0x18aa0d6c86b010b) (w 0x1f9a04ac015012a 0x138425987250916 0x1f246da8b83082a 0x2540e4c723111a))) (q (q (w 0xa4c0ff8c611036 0xb9c176877f0eba 0x209c46e8abd05d6 0xe42ab82d1015a) (w 0x2160d68015010a 0x122401ac19f0069 0x14b2042c085012b 0x1e1433c40ad82e6)) (q (w 0x12bc1f28c3707f6 0x209c327885b1bde 0x1fc42ab86a90046 0xa041f1836b10ba) (w 0x21944988d5105ca 0x1ec44358c610dc6 0x24c466a8ac505ce 0x14ec16888650846)))) (q (q (q (w 0x21463086e30072 0x9945054023802a 0xf94351417391a2 0x19c0b2814e835b) (w 0x24c44a08d030d22 0x1ae463086e304ca 0xb44202832f194e 0xe9c0508a3283b3)) (q (w 0x7643f088db1292 0xcbc0b981ab021a 0x1b8c2ab82d1080a 0xb04468417398c2) (w 0xa4c0ff8c610dc6 0x1ae4056877f0eba 0x1b8c08f41d9994e 0x1dfc3ae81ff18c2))) (q (q (w 0x7d465386b9015a 0x25e4196832b0356 0x164007411f8526 0x1f0c38181650282) (w 0x12bc2a58b65153a 0x10344fc8a5f084a 0x374327815f1152 0x16605e810d0a76)) (q (w 0x22a41e2840d0879 0x1e7c05088270c9e 0x1f8402c88870246 0x25e4194832f023e) (w 0x18b40ec81f50356 0x1ae42ab82d102e6 0xa4c482871d194e 0x8c00a80850072))))) (q (q (q (q (w 0x112c0d6882680b3 0xb3c6b1805b111a 0x14ec16881730c5a 0x1c4c3a880390aae) (w 0x23742118679120a 0x1d740ff8c610dc6 0x25e4196832b0efe 0x235c14982dd015a)) (q (w 0x329c35c802300b2 0x532011c085002a 0x1663bf88691a82 0x1d4028864f0059) (w 0x333c0648981041e 0x51c285805d0282 0xb60a88d5501be 0x115c57180dd10ad))) (q (q (w 0x333c42d84f502be 0x5541fd89810c9e 0x164269802d0d2a 0x35540a381630f22) (w 0x150408c81510a76 0x8c01c801510c6 0x55c085402d810a 0x137c2084051802a)) (q (w 0x15043bf875d114e 0xa4c33e864f02ae 0xb400a8ca70d96 0x1ae401c8557015a) (w 0x21ac0118085194e 0x2140288022805b 0x178c6a04023805a 0xe60118316805b)))) (q (q (q (w 0x2a7c1d2405190d6 0x1760498059871e 0x21aa042ca350cc9 0x120424340c9862e) (w 0x130c317411f87d6 0x50625e80a10f0e 0x9743818a350b75 0x329c4a485cf0d96)) (q (w 0x2f41688d7511b6 0x13b417a891682bf 0x1c4c630876d096a 0x353c0cd82ed120a) (w 0xcac65386b903ea 0x1b8c1768cd7065a 0x133c1b8417398c2 0x230c5fa826e835b))) (q (q (w 0x237440d802311c6 0x209a0ecc03900a2 0x9c44dc81410416 0x14bc4718c91192a) (w 0xe416881d902be 0x23742978b148283 0x53a0a0c0390282 0x14bc042c19f010a)) (q (w 0x50465386cb02a2 0x2120afc0150072 0x238a042c151002a 0x1ae4056854102e6) (w 0x54085815f194e 0x50401180510072 0x2aea0a0c03911ba 0x186c28184d108ca)))))) (q (q (q (q (q (w 0x20cc260841c82bf 0x1f2423d84f904d6 0x38c4fc890f00b6 0xaac2c388af084a) (w 0x14401182d117d2 0x237421188c31036 0x5ce01c8c610dc6 0x26e43d2827106a9)) (q (w 0x3520ecc16502d2 0x20cc0e6845d08ee 0x16c3e48d051516 0x16240b9882703b2) (w 0x1c8c371805105a2 0x54482871318c2 0xe446e88c31036 0x284585805a82e7))) (q (q (w 0x8c15583c909c2 0xe40b9888d11ba 0x2afc1558d32839b 0x5cc44681cd104e) (w 0x8c16888cf11ba 0x5401c89050e12 0x32140508306839b 0x72417382d883b3)) (q (w 0x6640ec8827096e 0x9c43d2808104b2 0x2234645841504ba 0x318465386cb02e6) (w 0xb4440d88c311ba 0x504316803900a2 0x233a0b9c1cd0aae 0x237413288d71c22)))) (q (q (q (w 0xe40288ca70d72 0x243a0e4c01502e6 0x1694019849b079a 0x209c0cb890b07ca) (w 0x1bcc35281a105a6 0x19cc33c8d4f035a 0x345c4a0888d0306 0xcb417488d71186)) (q (w 0x1ae439f84150656 0x240c58a805b1ac6 0x3184653877d1036 0xe4028802305a2) (w 0x155c00a81410c5a 0x23740b982650392 0x13843f340338072 0x16e0b0815b069a))) (q (q (w 0x54a0afc15f068d 0x25c401880050226 0x101c0af88af00fe 0x1fe03380d91186) (w 0xd640ba834b1955 0x22342d6806d0b72 0x66c0d088cf00fe 0x1f9c6a784f31c22)) (q (w 0x230c46e82dd0712 0x31843a8810b03ea 0x329c35c80ad0d02 0x14401c814100b6) (w 0x56c0b180150046 0x8e0198161069a 0x312c221801d16a5 0x9740168254803b))))) (q (q (q (q (w 0x354443480231292 0xce244802d85a2 0x19406c86530cc1 0x66412e86668073) (w 0xcc01a811680a3 0x68c48a4033862e 0x1fc442e8861066a 0x1b2c1768c95185a)) (q (w 0x2524130825f194e 0x95202dc1310066 0xed2036c7910d26 0x1e5a03fc8270c9e) (w 0x126c03f80a10c9e 0x68411e81831ba2 0xa4c4bd81ff02e2 0x16c2ab806d0656))) (q (q (w 0x258c56785d505a2 0x1b2c630876d120a 0x9743bf875d194e 0xcc4a4826104be) (w 0x16e1768023192a 0xbb464a8cb31375 0x1f42036cca70d96 0x30b43f8885d076e)) (q (w 0x12ec25f85070396 0x325402d806d04aa 0x1b2c482896305da 0x97c12e8023194e) (w 0x16e019894904c2 0xc5a00ec0830039 0x126c456405b80b6 0x2af4174864f0306)))) (q (q (q (w 0x6ac196832b0cfa 0x22fc43480a30526 0x1b2c019881711aa 0xc5c00a805b194e) (w 0x1e441b9867680b7 0x38340b189eb040a 0x8c55e806d90c2 0xc5a03fc0150a82)) (q (w 0x150408c8d41029a 0xbb4069805b0efe 0x21a40ab831681a7 0x5402d810b01a6) (w 0xa2c19a40338066 0x70c16a81c700b7 0x87c33380630332 0xb4464a8c9104ba))) (q (q (w 0x21743f88003002a 0x34e65386cb0046 0x44e08780df0c19 0x1ec417580d3062d) (w 0x209a069c1310226 0x26041b9830b1272 0x181c2b2825d0e26 0x1ec429d8b9d120a)) (q (w 0x34c2c18113062e 0xcc001801505a2 0x2c342c040d38046 0x2f4c0e383a30227) (w 0x18c0cc81c3019a 0xccc198825d0cce 0xc2ea8c951922 0x218c42e87f10c5a))))))) (q (q (q (q (q (q (w 0xc5c3bf873310c2 0xb440118033002a 0x3274134879080c7 0x9043d883330572) (w 0xc5c706806305d6 0x21843bf87330eba 0xcc31685d5002a 0x1f44011885d0fe2)) (q (w 0x188c554406381a6 0x36c30384af1302 0x18c18b864f0a76 0x8c001801501a6) (w 0x98402d40638066 0x325464882d5043e 0x24b202dcca70d96 0x152066c1ef04be))) (q (q (w 0x3254648805b0662 0x8c2ea8e0d0482 0x68c42e87f10c5a 0x3343bf875d0e66) (w 0x21840198ca70d72 0x15618b801510c6 0x75c140813f0fd1 0x17ac27485c7167e)) (q (w 0x16e2c1856703aa 0x34e487848f1921 0x1bec35d84af05ca 0x1542c1805b0a76) (w 0x8c00a82d100c6 0x149c12040558066 0x25ec0288c9080c7 0x329c3658003002a)))) (q (q (q (w 0x355c19140518046 0x37c109842d104e 0x92c087888504e6 0x4d415c87df0f3a) (w 0xb4446381fd0f82 0x329c3408003002a 0xa4c0ff89050e12 0x8c019877f0eba)) (q (w 0x18a08bc2eb05ca 0x329c34085350716 0x7fc3be873f0e66 0xba43bf875d0526) (w 0x506087846e80c7 0x26ec50b864f1a5d 0x175403187bf0282 0xcc65386810c5a))) (q (q (w 0x50602882eb0046 0x45c0a0817105b5 0x329c365829300a2 0x321a028c31700aa) (w 0x664311897b05ca 0x14ec303856706d2 0x14418b85830006 0x15465386cb002a)) (q (w 0x2292028c0330046 0x374408bc49b0c9e 0x684195823d11ce 0x325464881710346) (w 0x7fc65386cb12f6 0x1443bf875d0526 0xa4c262414180aa 0x281c00b811682a7))))) (q (q (q (q (w 0xcb41a481831282 0x201c0fa8d9112f2 0xb9c1748153118e 0x5414981ff0282) (w 0x1dfc3ae8ca70d72 0x5e18b805100aa 0x14400b8c6500b5 0xcc011801505a2)) (q (w 0x1ec42948938802f 0x171c09f88271ba6 0xb94182833f171a 0x2aa464384af075a) (w 0x6641b983690c46 0x159c02d85650c3a 0xc00a82d10a76 0xe01180330b06))) (q (q (w 0x218403f80cd0481 0x1fc442e84891c1a 0x42c31680230baa 0x1ccc65386b9002a) (w 0x5c019877f0eba 0x1ccc03f80348067 0x14601980170efe 0x1441a589790069)) (q (w 0x5408580330526 0xc5c0018317002e 0x223200bc86b0007 0x233c471812b0cea) (w 0x175400b80a31372 0x5a019c0030046 0x1ae446b80330236 0x540018ca70d96)))) (q (q (q (w 0x206c03188ce8067 0x175400b88d7157a 0x18b400a80030046 0x1b424440338066) (w 0x1ccc01985410046 0xca01ac0150efe 0x1b2c01a811b012a 0x42c0018ca70d72)) (q (w 0x82019c0150066 0x2ae2010c4930a4a 0x96c20f8373166e 0xcc1554035834e) (w 0x243c08f8a5e80a3 0x138467386dd1212 0x104c19689b90656 0x206c46788e305da))) (q (q (w 0x31843b686e305a2 0x1e9202ac0170006 0x12740508679127e 0x27e448784f91a0a) (w 0x138401087c9084a 0xcb44dc832b04ba 0x1b8c16883531922 0x230c40d801718c2)) (q (w 0xcc02a82ab115e 0x297a010c0030046 0x2d5c64e8ca3018e 0x13844dc87e7145a) (w 0x22bc01082eb0f92 0x318434b881b1186 0xcc15580170006 0x233c08288e28043)))))) (q (q (q (q (q (w 0x1560018ca70d96 0x36f420d87470e31 0x209c4468c4f0b0a 0x1f9c0b380a1003a) (w 0x1e9402888af1b86 0x334497825d04c6 0x345c4678e110346 0x175416888d71036)) (q (w 0x1cfc65386cb0d72 0x5c00a80030efa 0x3812010c0230042 0x21417689f50572) (w 0x14665386cb0046 0x1ab202ac0550042 0x349401a85f506d6 0x1dfc399801d0106))) (q (q (w 0x4640a880150006 0x218401980230042 0x37a4234885a803b 0x215c2ce806f00ce) (w 0x68c0b18791003a 0x12244308d55028e 0x42c2a087f110ba 0x7602a8021002a)) (q (w 0x9418e81eb0645 0x53c1a5810d0cca 0x1b2c168819f010a 0x540a88ca70d02) (w 0x2862019c01d0042 0x233c70881a3069e 0x1ae4085801d0066 0x8400a8003194e)))) (q (q (q (w 0x243c04d8908803b 0x26e419584e119ce 0xbb42098521065a 0x1754168881b11c6) (w 0x3184371801d0aae 0x8600b80030046 0xce0168003014d 0x209c23e809b0865)) (q (w 0x1e9433c80a10ed2 0xcb44dc832b04c2 0x148435a881b1186 0x175416882ed0826) (w 0x1b8c00e85570046 0xc630876d0e46 0xc016803311c6 0xb602880218042))) (q (q (w 0x66c48481d1140d 0xd845cd403385de 0xa2412f89a50cf2 0x185201ac9791b1a) (w 0x1cf43b4857d06c2 0xd4196832b0cf2 0x6ec66f863b0066 0x31843b6881b1186)) (q (w 0x5c55e81f505da 0x742ab85d505da 0x150408c80030046 0x8400a810b005a) (w 0x7a2010c00311c6 0xf4420f402d8812 0x243c0f384250c56 0x12bc0fd895502aa))))) (q (q (q (q (w 0xbac664812f0f92 0xb4400b8abd05ca 0x14ec29885830006 0x8400e8023002a) (w 0x13846824033812a 0x26e412e80d30756 0x740118c951922 0xd600180330042)) (q (w 0x381c13b827b1039 0x1de430d85f50202 0xd41728cc9190e 0x8c0108003002a) (w 0x19ea01ac033003a 0xb40938cd9021e 0xb4401980350232 0x84011801d0006))) (q (q (w 0x97428d87a4805b 0x180c29d8c91061a 0x2e4a019cc610dc6 0x235c40d832d0d3a) (w 0xf8c703825d193a 0x321c3bc861b0202 0xb9417382e91992 0x1df439f80170066)) (q (w 0x180c29d85330baa 0x740018023005a 0xce00a802105a2 0x9fc22280b90699) (w 0x2b0c5c4838902c2 0x1cfc00b8b930b6a 0x14cc019810b0efa 0x8c168802d0c06)))) (q (q (q (w 0x8400e80150006 0x26dc26886568007 0x14c200ac425034e 0x214a00bc17f02f2) (w 0x1934312801d8006 0xdcc17b85d08043 0x15cc2ad878f0036 0x212c5ba8505018a)) (q (w 0x211442688511092 0x1dfc3998c610006 0x6e010877d0e7e 0xf042ae83d904a5) (w 0xb604882668047 0xa8400dc0210036 0xd618b801c8067 0x6e00d8033005a))) (q (q (w 0xb6001864d10a5 0x37bc09b80391085 0x214441389930a2e 0x14ec074838d109a) (w 0xce00d80030042 0xd5201cc00307be 0x35c0a283291abe 0x5b44ba8a3d139e)) (q (w 0x9745d28425013e 0x384020882f0c22 0x1994275825901ea 0x6e407585db0782) (w 0xcc15080930072 0xab4191401b8036 0x14442bb85528067 0x16dc2dc855b1066)))))))) (q (q (q (q (q (q (q (w 0x21d41b987af0f1e 0x7ac334824b02ce 0x193c15880290f9e 0x213442287ed0002) (w 0x24144b18b751096 0x1ccc4248c610dc6 0x12c42980930efe 0xe601080031076)) (q (w 0x38416f8bbf1bdd 0x19c402782250bca 0x193c07a802b0b26 0x12e04980f10002) (w 0x14604980650b89 0x3d401580e11bc5 0x8402589050e26 0xc5c010c03900a2))) (q (q (w 0x6ba01cc00310a6 0x1434418404b8766 0xb84026816d0c36 0x9d4112804501c2) (w 0x13c02183d50686 0x344e685f70096 0x15ac07a86710b26 0xc5c02882a10a7e)) (q (w 0x84049803901e2 0xbfc14f40218036 0x176c12c820d059a 0x1eba01cc1b90972) (w 0x37bc3e7854b0496 0x10e42287ed0562 0x2134021800110a5 0x17401580031076)))) (q (q (q (w 0x1352021c0210036 0x80c308882f013e 0xe433282590782 0x10c07881b90bb6) (w 0x6e00d80210126 0xe60018853062e 0x5b406b83430289 0x27c4e78a3d12ea)) (q (w 0x13ac308882f0082 0x199411282590782 0xa8404980e101d6 0x6c01c81b9062e) (w 0x18941d7401b8042 0x17da010c0030036 0x4640a8822f139a 0x8600d80210073))) (q (q (w 0x67c020c6650c21 0xebc01081b90c4a 0x6e001801b02a2 0x102010cbed13ad) (w 0xfbc48740418126 0xcc41784250087 0x6c32782430052 0xc4288093005a)) (q (w 0x214a014c00310a6 0x39c0148033887e 0xf7c001801b080e 0x39c01940298006) (w 0xdcc21784a28067 0x92c0a187af0b1a 0x210c22b896d0f9e 0xdc40158993055e))))) (q (q (q (q (w 0x20ec019885101ce 0xa400184070036 0xa600183df005a 0x132c09f8b390201) (w 0x192424681008067 0x16a42f28bcb0c8a 0xbfc01986710b62 0x93432680f1049e)) (q (w 0x17945968336809b 0x1b6402780230922 0x193c04886710042 0x28ac54f40558036) (w 0x2e00d80550016 0x24401089cd012d 0x1934028809301ea 0x189401440558052))) (q (q (w 0x174028862a80bb 0x10fa02ac02900aa 0x144026862b0016 0x101c04980550972) (w 0x12a005c0290036 0x6c2fc800f04ee 0x8407785908097 0x11430f8100809b)) (q (w 0x3d433883d50776 0x14fc028804d0096 0x24c00d82a10122 0x1562005c0290016) (w 0xf02025c5bb0bda 0x2dac588804b0126 0x6c02e853b0bce 0x136014800b0372)))) (q (q (q (w 0x2e941ab8d930dc5 0x8c070825d06e6 0x22c015809304b2 0xb940dc82a10556) (w 0x6c005804d0022 0x106411840238052 0x14c4617835b079e 0x4401185830272)) (q (w 0xa400581b9009a 0x189401c400b8036 0x8e001800b075e 0x179c588804b045d) (w 0x8c0dc86250a76 0xebc08c81510036 0x10200dc0030016 0x54401182a10372))) (q (q (w 0x6c001800b075e 0x31843a880fa8017 0x21444248405162a 0x1fb442283af109a) (w 0x6e2cb800b0006 0x6c011c0f104cd 0xa6078830e8037 0x2bc15d403981d6)) (q (w 0x11ac03984bb006e 0x16dc34384c90a0a 0x178433c81831282 0xcac19687510d72) (w 0x329c2b981a5033a 0x10141328a0718c2 0x85442888491096 0x1fb442283af109a)))))) (q (q (q (q (q (w 0x2c20380031076 0x20c12b401b8036 0x99c00d403780ce 0x14aa00dc01b01e2) (w 0x13ec0888637018e 0x1a6419781350f16 0x3184371890512c6 0x1ebc25080b68083)) (q (w 0x10942108dbf06e6 0x318442883ef121e 0x6c025c9050e26 0x7cc238404d8006) (w 0xcb40558245048e 0x32944c582630656 0x19c04180890f1e 0x329c37186b9009a))) (q (q (w 0x2124422883b18c2 0x12a026c00b0006 0x6c001804d011e 0x6c09088688037) (w 0x13602087e48097 0x22fc40b88ad1c36 0x31aa028c121012e 0x156090805100ca)) (q (w 0x17667b83410f45 0x12e00d80550095 0x6e02580f10035 0x53a025c12118d5) (w 0x3c40258089139a 0x6c0a88119075e 0xfb456c401b8006 0x180431885e10bbe)))) (q (q (q (w 0xc4c398874d0a6e 0x1ae43ae8c750cf2 0xcac19682f90ea2 0x2c546308ca70efe) (w 0x102a025c2651206 0x240c58a86b90656 0x2d8a02ac265194e 0xe3c3468501077a)) (q (w 0xfac284406383ea 0xe040f6832b05f2 0x240c58a84c90c6a 0x155c32c884300aa) (w 0xc42287ed1076 0xc42688510016 0x384693406d8036 0x1be0058865162a))) (q (q (w 0x2b4462804b07cd 0x1db435c842509da 0x165c6308ca7121e 0x155c00580030a0e) (w 0x1b403780f10036 0x3844a687c680e7 0xcb43ae83131996 0x240c3bf80550656)) (q (w 0x1cc45f88db102e 0x155c005800300de 0x1b400d82a10b2e 0x1e941798bf880db) (w 0x1be00584250886 0x2314039c0eb061d 0xb4078864d00de 0x1b632688e300da))))) (q (q (q (q (w 0xdc40158def0431 0x214400d850701ce 0xe4037c0350006 0x37bc068403980ca) (w 0x1654653802b0d72 0x1b429d81b50196 0x6c283803900de 0xac6f7891080ff)) (q (w 0xe403f80f514e6 0x243c2128ca70dd6 0x141c0378c610eda 0x37bc4ac407f8036) (w 0x1fc45680e1089e 0x1bc00d85570072 0x2246c484208073 0x18c015807300ff))) (q (q (w 0x1ae439f842516ca 0x1df4435890f0e26 0xc5c46b8905194e 0x6c036800b0a0e) (w 0xe435b803900de 0xe60708e0a8037 0xe40758997061d 0x6c1d7815101e2)) (q (w 0x2094335401b8006 0xcdc2e48231046a 0x1b655c841e80c7 0x180428880b30009) (w 0x12bc0fb80190bfe 0x353c12485610c1e 0x6640ed85b3167a 0x101c0588c6f0be2)))) (q (q (q (w 0x329c35c890512c6 0x6c3bf875d0e66 0x218c706886b0016 0x21840c982e50a9a) (w 0xc3f8883b10ca 0x3ac4b840058016 0x88a042c82300df 0x177c47284f70aea)) (q (w 0x1e9421c80f71b66 0x358c19689b9010a 0xb7445788cf189a 0x258c07888c311ba) (w 0x31843a886e3120a 0x19642cb80050016 0x2612042c02d0c9a 0x212c1328a07052e))) (q (q (w 0xc4268853042a 0x3ac396408b8016 0x31bc0cc8d4f03ea 0x1940d48b1505ca) (w 0x1ae404580b101e2 0x24600d800b194e 0x183c189815912b1 0x31bc0cc85b31a9e)) (q (w 0x2c458a890305ca 0x2c65386b90116 0x118a04ac0910036 0x294172838b07ae) (w 0x36c40a58bdb07d2 0x33e4468807b10ea 0x25445b88c91152 0x1ccc39f80ad0122))))))) (q (q (q (q (q (q (w 0x329c3bf877d0d72 0x214045800b0c5a 0x289a03dc01b000a 0x10c44578d05034a) (w 0x1ae43898d4f00aa 0x24144b189b7194e 0xc4032877b11ba 0xac07580e112e2)) (q (w 0x2b446b81f501ea 0x329c3bf86b90eba 0x22c078800b0006 0x1603d8005010a) (w 0x34141dc4031806a 0x25c441180f501c2 0x237448189b901e2 0x1401883170016))) (q (q (w 0x1c0a002c03101d6 0x2cc2018c1bd032a 0xadc196881b0966 0x2c54481890f0bbe) (w 0x109401588dd04ca 0xf6c46280890ee2 0x155c316886b0062 0xb4326800b01e2)) (q (w 0xb407580050036 0x213410a805480f7 0xc41d87ed108a 0x2c03d80050aae) (w 0xf742cd88e4810b 0xbf42f085ff0302 0x15c4307873b0e96 0x192432384410da2)))) (q (q (q (w 0x12cc25884b707ca 0xac22b8def095e 0x145417282b701ea 0x99458a89031ac6) (w 0x155c316800b0006 0x329c35c8c610ea2 0x22e00d877f0eba 0x384015869f1bdd)) (q (w 0x2194468803700b2 0x21400083170116 0x1ec65386b9000a 0xefa01bc01b0016) (w 0x240c4dc882301c2 0x25c404480590056 0x2c00d800501e2 0xdc46e8085006e))) (q (q (w 0x140758084800b 0x10fc0738316800b 0x214c001801b080e 0x1ba01bc0050006) (w 0x193407a80a901e2 0x34146f7406f806e 0x19640378233115e 0xa8407a802b0c9a)) (q (w 0x1be00d8005006e 0x17f45e3830309e1 0x109456682a314ea 0x3c400580f5121e) (w 0x10fc3af84af00de 0x6c01b864f080e 0xcfc031407b800a 0x160c2988aa1165a))))) (q (q (q (q (w 0x193c3af853b00f6 0x14203843f062e 0x18e037801b006e 0x18ac03280f112e1) (w 0xdc075803700de 0x3844db407b80c6 0x25c453a8425010b 0x1ec1dd80f50056)) (q (w 0x1401b80f100c6 0xdc075890512c6 0x321c37584a88117 0x543d2861b0e56) (w 0x2240368443034e 0x1bc078800b002e 0x160c01b807b00c6 0x1404583b10056))) (q (q (w 0x1601b80eb0036 0x265c14388ef0f05 0x3c401c813101d6 0xc00283af02a2) (w 0x2e23d8428800b 0x2144266822103c9 0x1daa00ac0050006 0x220c13380bb01be)) (q (w 0x144458077096a 0x6e00a80f50056 0x3d400d84751915 0x18f4011401b802a) (w 0x1f0a011c0050a76 0x1c0c2e782fb01be 0x236c05e803f0ad2 0x5407a80230036)))) (q (q (q (w 0x11341728bbc802b 0x1d9439282b51922 0x129423583631066 0x2dd45588551073a) (w 0x213442287ed0c5a 0x11ec24c884b01ce 0x1d7441d8c610dc6 0xc3be873f0efe)) (q (w 0xe841c2401b800a 0x37d406184670032 0x214c00d85570002 0x79448289f90e12) (w 0x212c41f8845002a 0xc0028bc3005a 0x36f44c240198932 0x454038401b9092))) (q (q (w 0x37d46dc868906fa 0x193c1f282710186 0x155c1f8831b0002 0x1c2438e88530036) (w 0x79448289f90ea2 0x212c00c802b18c2 0x20fc5e1802d0a76 0x20ec3f68845109a)) (q (w 0x5431680050006 0x2ea200cc0f50003 0x1c8c042401b81c2 0x146ef402398c2) (w 0xde0158023005b 0xfe000864d0032 0x6e002801b121d 0x11046488bdb0305)))))) (q (q (q (q (q (w 0x297c419839901aa 0x85c0708ba90f6a 0x10c401680b11872 0x220c29a801b086a) (w 0x215c44287f510fe 0x14ec000863d0972 0x1dfc3998c610dc6 0x1401f80190056)) (q (w 0x193c3dc4015802a 0x38468d82bd1b7a 0x14015853b0c7a 0x322c22e80230856) (w 0x318439180150856 0x401f80190056 0x38434f8dc8802b 0x1444388c90033))) (q (q (w 0x400a80f50056 0x1c0c2b4853a8037 0x6c0dc80f10c7a 0x400a80bd01ea) (w 0x292c2ef4001800a 0x21440738265162a 0x140008bc30c6a 0x3d400ac003109a)) (q (w 0x146fd88568037 0x406f8d4a8047 0xb600a8267000a 0x350425b832d0d99) (w 0x18d42ef81d3056e 0x10ac58a89031916 0x6c0158003005a 0x12a016c00104ca)))) (q (q (q (w 0x1fd443f805503ea 0x1400188571116 0x18d440b831a807f 0xfc025c42b04ca) (w 0xb6000802d0aae 0x2efc3da864f03f1 0x6cc0bc80e11046 0x3ac2f88c6f03b6)) (q (w 0x215c4468df90162 0x2c541728005120a 0xfe01580011206 0xf942bb86d105f9) (w 0x322c2ef845d0636 0x240c15b8d630856 0x31843a88515162a 0x8c6bb405584ca))) (q (q (w 0x223419685570c9a 0x2b402a8857007e 0x1d4435c82b70a2a 0x329c58a890312c6) (w 0xb4316890518c2 0xc00d802b04ca 0x8e00a80050002 0xa3427f84fd19dd)) (q (w 0x73c23689d104be 0x8dc0b48c9d12f2 0x208c5b689370fc2 0x234467c81230f3e) (w 0x318439188870cb2 0xac65386b910ca 0x6c0788703000a 0x8c05e80150002))))) (q (q (q (q (w 0x38411c8626805b 0x22a402087e11046 0x6c0788703005a 0x22dc43280bd110e) (w 0x400a8023101e 0x5601a8001800a 0xc5c01b401b81ea 0x5600a80010036)) (q (w 0x1c0c17d8823046d 0x28a407080f10f86 0x236c07a802b1c1e 0x5442680bd000a) (w 0x542e0401b8006 0x3d400c802a8047 0xc42688871192 0x188200cc015000a))) (q (q (w 0x176c10183ff0c16 0x3d438189fd010e 0x8c00c81b901e2 0x213405e80050036) (w 0x213200cc003002a 0xaaa00dc00301ea 0x269c09140238002 0x221c514879f08ba)) (q (w 0x22a41e28544805b 0xb441187e10046 0x1f0c15088d119f2 0xac07880e10e06) (w 0x2f444380190036 0xc00a884d10ca 0x1fda000c001000a 0x49a00ac7ff0b3e)))) (q (q (q (w 0x208c187401981c2 0x38419d401b81d6 0xc016c3af0047 0x3052000c001006b) (w 0xf8401d40378b7e 0xee00085830006 0x6e425c80370a75 0x7201bc5e70272)) (q (w 0x42c180370076 0x1ebc2618254803b 0x40018851026e 0x4023836c806f) (w 0xfe22a835c8077 0x4f404084270075 0xae421380370002 0x10b402140378002))) (q (q (w 0x14001883f0f1e 0x341a021c0e10077 0x3184023c0050e46 0xdc32680558086) (w 0x234109822480c7 0x138a036c007036e 0x193c036800500a2 0xec00085a30086)) (q (w 0xdc02a8063006e 0x8543368984806f 0x1d0c429864d1096 0xc41f88490f02) (w 0x3c40904043800a 0x17202ac64f11c6 0x10a02ec0051a42 0x14202ac03700aa))))))))) (q (q (q (q (q (q (q (q (w 0x2352028c86b01e2 0x14432681210a86 0x241438e80f50056 0x10e02180f1000a) (w 0x1463da839f0f25 0xde01b80550085 0x18f2021c003055d 0x196402ac53b01ea)) (q (w 0x18e01b80050086 0xcbc27d81110c95 0x210c3d787cf0986 0x18fc0dc883b10a2) (w 0xae4213807d007e 0x4001813d0102 0x3c42b4807280db 0x1b401d80550372))) (q (q (w 0xde01b800500c6 0x238c64a82fb17f1 0x3c4327801b1372 0x1464005403b8086) (w 0x7844ff890f13f2 0x98c21686e30e46 0x21443c78c6100d6 0xc41d8845107e)) (q (w 0x2f64707400b800a 0x2c00280f50056 0xec32788e309b6 0x264c6f7400b806e) (w 0x2d3201dc0030056 0x1e3c035842d0c9a 0x1f3c429803b0142 0x210c3c0804112d2)))) (q (q (q (w 0x20ec3f68845107e 0x2c01b80050006 0x10e07a83248077 0x2b4c3d487bb0081) (w 0x1e9a02ac4c31606 0x36fc3d487b90082 0x1544878cc3084a 0x31843b6800101c2)) (q (w 0xec078801b0086 0x13445640638016 0x10c03188bf102e 0x2c01d80f10036) (w 0x10b46df87868017 0xac5d28e0f084a 0x193402e80f500a2 0x400280e1008e))) (q (q (w 0x3184005803b006e 0x152005cca70d72 0xb4005403781c2 0x43c5e4400b8006) (w 0x2ac46078428805b 0xc8c5ba884b03d6 0x3b44c5896104f2 0x1ebc22e84c10056)) (q (w 0x243c4fc847b005a 0x3f41ae878f085a 0x1441f88450262 0x1d0c0018c610e46) (w 0x12dc1bf402d8f02 0x140798caf0056 0xee00180df0f5e 0x1174026c0f30055))))) (q (q (q (q (w 0xec0b3878f085a 0x1c8c01680df0f5e 0x14001883f18c2 0xb8c654402d803a) (w 0x5e40be81890362 0x12e40758315030e 0x2c01a802d01e2 0x1e1c53e87be8077)) (q (w 0x2f6422e40518f6a 0x2fe46308723000a 0xb432780f50056 0xec0b3800b006a) (w 0xd407a802c8077 0x167c3df40558016 0xa7202ec7b50f72 0x1c4c02ec05d096e))) (q (q (w 0x1540158063920a 0x1401680e10076 0xb60058035003a 0xd4201dc0e30055) (w 0x25a4424803b17a2 0xc002883f0f02 0xf5c64e403b805a 0x2e4c1c585a507d2)) (q (w 0x19345ba884b042a 0x1ebc4a6883310a6 0x1e0437187430076 0xd431685d518c2) (w 0x2c42287ed1076 0xee01680030002 0x15b453380e3072d 0xfec1b481bf0462)))) (q (q (q (w 0x2aa41658583000a 0x400180e71992 0x175401d8557068a 0x39c000800b005a) (w 0x15606f803b8006 0x214c128864f0539 0x13425b816b0f1e 0x20fc01d80550f5e)) (q (w 0x2c00080050006 0x1bdc25b8dc88077 0x10a2026c7f70f56 0x127c21b83eb08a2) (w 0x1e4c52f890f0dbe 0x2414389887f1752 0x1e5202ac02b000a 0x1174028406d9bc2))) (q (q (w 0x154036806b085a 0x1c8c098804d1046 0x143c0896918c2 0x13607a80eb0056) (w 0x197c5bf84d70ca9 0x14ec2d3864d1586 0x160c00b88230722 0xd407080f5009a)) (q (w 0xec075800b0002 0xec078802d000a 0x7ac6e18218805b 0x97417286490c12) (w 0x741978c9d192a 0x20ec1d780e70f9e 0x193c43e401d8006 0x1fd442b8041111a)))))) (q (q (q (q (q (w 0x7201dc00510fe 0x136005802d01c2 0xee002803b0fa5 0x4f4213802f0be5) (w 0x117414c802f884a 0x40028211096e 0xfd2028cc610e46 0x1443278bef005e)) (q (w 0xec0158001000a 0xb400e803501ea 0x1f7a00ec04d0016 0x10410c402f8296) (w 0xb43e788450fda 0xee00183af1076 0x1fd43e9804110f9 0x17c2020c00510ae))) (q (q (w 0x331432385e9058a 0xb946d4804d8002 0x19645b789b9192a 0x3d401d40518c9a) (w 0x1f6401787dc80ab 0x1d0c63086e30f16 0x3724467402f8f02 0xb9402684af111a)) (q (w 0xac32789b9192a 0x7401d800500aa 0xa7202ac00b005a 0x136002804d095e) (w 0xc0c0178d1d01b5 0x18b400085d505ca 0x1d743bd804102ee 0xac3c089190efe)))) (q (q (q (w 0x15407a802b009a 0x2c00e802d00a2 0x332200ec0350076 0x39c3e7832f0f96) (w 0xae00080031076 0x193c29d80f503cd 0x7400580050cb2 0x3d4015402f8002)) (q (w 0xee005802d003a 0x79c64e85a700bd 0x142a489b90c56 0xac017803b0002) (w 0xd4005802d003a 0x7600183df0017 0x72015c00b0555 0x3c400d402d81ea))) (q (q (w 0x38418b80468037 0x318400e801b0016 0xee13183c2805f 0x238c52f80370085) (w 0x2c18b802f16de 0xea017c02b003a 0x22bc46b87a517b2 0xebc00d8018806f)) (q (w 0xebc01c802f0006 0x233a001c003005e 0x2c06440198706 0x6401f813c8037) (w 0x14446831701e2 0x2c0008317006a 0xffa017c02d003a 0x4407581b90b56))))) (q (q (q (q (w 0x4002802d005e 0x600e80030016 0x2c1508403006d 0x7400280eb0056) (w 0x2c00d8317111a 0x1362000c0050002 0xa8400289050e3a 0x21ac015800116de)) (q (w 0x196c000c00b062e 0x1632e80008007 0x2005c12d0001 0x47400040118252) (w 0x7609280008037 0x2015c6510001 0xb0c000402d864e 0xd61008000805f))) (q (q (w 0x201bc2090001 0xce40004039840e 0xfe4d680008077 0x2020caaf0001) (w 0xaa4000404396e6 0x1362e98000808f 0x2028cc250001 0x1b5400040558bde)) (q (w 0x1b6636800080bf 0x2037cae90001 0x1fec0004071858e 0x1de5d7800080e7) (w 0x201ec03d0001 0x1aac000407b8c82 0x216321800080fb 0x2043cc730001)))) (q (q (q (w 0x2664000408b8566 0x25605a80008123 0x204dc2a50001 0x322c446400186be) (w 0x6600c888c813f 0x20fa051c1210e51 0x29642488430cda 0x601a80010109)) (q (w 0x24c01080270b19 0x22c002800300f6 0x2dbc27083f68043 0x22bc22b88d715c6) (w 0x1c44413802b111a 0x8404580030efe 0x1472010c02f000a 0x2e9452f407b89f6))) (q (q (w 0x29e0a886a6810b 0x1f5204bc0f1012d 0x225c447887b00f6 0x7407880a280f7) (w 0x25e01080970022 0x139a00ac0150ded 0x6c086803f1886 0x172051c01d0022)) (q (w 0x37c3dc405d81be 0xde01b8b8e8153 0x1f2c055c0eb0b79 0xdc04d802d0652) (w 0x974342802c815b 0x2b2026c04d007a 0x8401b804d01e2 0x28c4ae4037812e))))))) (q (q (q (q (q (q (w 0x974615808d009b 0x22c4828c910e3a 0xbc172801d0022 0x4400e80ab0002) (w 0x25c0108005006e 0x212a000c0210046 0x2e9c6cd4021814a 0x241438e888d115e)) (q (w 0x1c401d8284806f 0x3c400a813a80e3 0x24c2af8042811b 0xd41bc8186812f) (w 0x29600e80110002 0x10e1ae80710085 0x4ca02ac08100a9 0xac00280431452))) (q (q (w 0xd405280970316 0x22c04a80550322 0x25405280a70002 0x10e017808b0002) (w 0x2414384802b0b95 0x25c02a8003000a 0xd424880670322 0x254052808b012a)) (q (w 0xbc021808b0002 0x24c29d8c7c8087 0x25401a85db0006 0x402181b90116) (w 0xb9c16a4001805e 0x7bc08940358516 0x10e4c7892f03a2 0x1563c089770489)))) (q (q (q (w 0x392038c28f1235 0x8fc4a48c9103a6 0x1ccc67a875d0642 0xd403881ef0efe) (w 0x1c665386cb0346 0x91c13280530085 0x1b2c35c803500e2 0x1ccc67a83a3194e)) (q (w 0xd60d1891b0efe 0x10e0dd814d11c5 0x14e45781bb15bd 0x1d8a038c443106d) (w 0x1dc2e681c1031a 0xfc31b806c8103 0x2414389805c80db 0xbac21587c280bb))) (q (q (w 0x334442989f9111a 0x1d4039800516de 0x465386eb1776 0x209c07980a10056) (w 0x27f42c581be80e7 0x1d434d814e8117 0x14ec04580008127 0x1ce03984990006)) (q (w 0x14ec03980250291 0xc6c44640738006 0x15450385dd02e2 0xb202aca291466) (w 0x15432381eb0dfa 0xca4172862d0d82 0x166451986271922 0x155c0158be9001a))))) (q (q (q (q (w 0xc29d80730002 0x14ec045405581e6 0x22e000800300aa 0xbac06f8de50f85) (w 0x15fc6488571078e 0x31843a8808b0b16 0x28cc001853b00aa 0x156015800100e6)) (q (w 0x2a44257809f0909 0x3b419e80e3177a 0x258c0508cd105ca 0x1ce65386eb120a) (w 0x364413871307ed 0x14039809312e2 0x402a89050056 0x209c002805c80e7))) (q (q (w 0x1ce02a807301e6 0x1bf40c68b870c8d 0x2d1c0068047808e 0x7ac19482e5005a) (w 0x15406086270c72 0x22e00080731466 0xca417280470059 0x304313863903d6)) (q (w 0x1cc519808b0012 0x2232004c00100aa 0x241446e89631706 0x11e005801b16de) (w 0x2004c02b0012 0x1e444f40318062 0x5741328247111a 0x44118a5902d2)))) (q (q (q (w 0x329c35c890512c6 0x91c035888c80ab 0x66402a8a330f4a 0xc4002805113fa) (w 0xac07a8ca70d72 0x3ac07880010012 0x6342f440318012 0xb9401e80770d1e)) (q (w 0xc465386eb19a2 0x11c000802b0012 0x22413e40098056 0x36cc3cb403180b2) (w 0xdcc46e844708ae 0x5942cc896316de 0x24c178853b120a 0x25c4001809100ca))) (q (q (w 0xac0008031104e 0x1442d040318012 0x34146a640478002 0x364028859906e6) (w 0x40188047104e 0x15ba018c0090056 0xc41c9802500a2 0xbac3e440258012)) (q (w 0x38c018c85319a2 0x5ec0be802c808f 0x329c375804680a3 0x25c2023c02b0002) (w 0x292411440558126 0x235c5b78535013a 0xbc40848165119e 0x144001809100ca)))))) (q (q (q (q (q (w 0x189c31c832905ca 0x11c482896300aa 0x9400480010056 0x1bac06c8030804b) (w 0x94000802b194e 0xc00289d6804b 0x1e003808f004e 0x1292004c009004a)) (q (w 0x366452f8453173a 0x29846668265086a 0x1bc03686e11886 0x440868041007e) (w 0x96005801d0036 0xac5b78d99115d 0x4340798027904e 0x24012800b0036))) (q (q (w 0x22a2004c0010c5a 0xb2012c9331b32 0x6641708d4f03d6 0x2c5419482e500ee) (w 0x329c35c80011206 0xc6004802b11ba 0x3d4023cd9912b9 0x6c00e803f1886)) (q (w 0xc408680110016 0x41a004c00901e2 0x5440a780670006 0xc6004802b000a) (w 0x20c09380d9050d 0x7c018809100ab 0xc60048151029e 0x241406f871d0145)))) (q (q (q (w 0x1504005801b1c16 0x26004803100b3 0x8742ab804b082d 0xc401588dc8063) (w 0x8ea018c0010012 0x14ec09b85a1162a 0x24000800301c6 0x350c4b7406d8062)) (q (w 0x1a446ba8ca119aa 0x28cc0b28c9100c2 0x209c048809305e2 0x20d2030c90512c6) (w 0x14405e826501b2 0x14202832900c2 0xc4004800100da 0x1ba018c031000e))) (q (q (w 0x14602f804119aa 0x17e13280df1069 0x209c52f80e311f1 0x14402f80251266) (w 0xc4086800b0036 0xb2012c0090002 0x21ea018c09b1702 0x12c445887d07a6)) (q (w 0x407a82670aae 0x12e00280250012 0x3d444c8c5715bd 0x14645489050e26) (w 0x9400480050096 0x240c19480308097 0xac51640318002 0x1fc4a2888f010e))))) (q (q (q (q (w 0x99c21285570842 0x2e944878a5f0a22 0x3d4018808901c2 0x24482871312c6) (w 0x144012804b000a 0x3c40128009000a 0x740144031804a 0x2401280310022)) (q (w 0x1504021877e804b 0xac1d780090232 0x260128023004a 0x9600b80cf0fc5) (w 0xa6000805b0c05 0x201c45283f30f7d 0x2ddc3da40319162 0x19b43e040439876))) (q (q (w 0x68c16c8dfd05d6 0x1b2c01080430062 0x863be873f194e 0x40c18482bf0059) (w 0x2a444c682a7067a 0x297c4fc84af084a 0x1ee2018c02b0996 0x2644878df501fe)) (q (w 0x98c216806b159e 0x2dbc46b88230f4a 0x2414384868b111a 0x840f5802b0062) (w 0x14ec01480e30006 0x2400080250006 0x147c61a4021800a 0x1fdc4c586f70006)))) (q (q (q (w 0x5c0c48185030e 0xac00c40178002 0x24c001853b0722 0x240108827002e) (w 0x14ec0148062802f 0x3b441380050006 0x5e004801701b2 0x2845b78ce714bd)) (q (w 0x38c48289631a0e 0x5e00b80050056 0x6601581c513f9 0x235c429851f119d) (w 0x209c0158019111a 0x4001853b002e 0x2e9411540178012 0x172010c0df104e))) (q (q (w 0x1429d80090052 0x5c00180f3104e 0xac00280f30042 0x2dbc0424017802e) (w 0x864118a5902d2 0xb2012c0f5002d 0x234007803914d6 0x241438980eb007a)) (q (w 0x20417282ff0602 0xac29d800103ce 0x2400b8003000a 0x846834031804a) (w 0x258c07080eb061e 0xac0128031120a 0x5c0788017000a 0xcc1648496802f)))))))) (q (q (q (w 0x2cbc0f18071001e 0x15c28781010eea 0x12ac076804900ca 0x19dc1b983871456) (w 0x21c04180e30886 0x86000853b0b42 0x20bc0ef843b0065 0x1bf42c7802d0072)) (q (w 0xb9419486470c92 0x1a41318acf193a 0x16841b98a2b0092 0x9607680010a76) (w 0x12b409f894b17d1 0x240158021004a 0x9600b80450006 0x9409b8acf0f49))) (q (q (w 0x4015802101c6 0x8600b80030012 0xdcc22380051c29 0x1082012c8270cee) (w 0x5941cd8b6f0f6e 0x24144b1814f0a26 0x4c0c786f68063 0xc403380891352)) (w 0x1381f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,235),(2,219),(3,1695879),(4,1966195),(5,1794203),(7,98967590600843),(8,1269899),(9,188590803732894999074971679161570897173912092932431904),(10,6937153602761000445073492785651799),(11,113260033368096),(12,4888640140242243105089674076536879),(13,1286299),(14,1269907),(16,7932919691498677493792),(17,1499169),(18,76171218930249297936130163),(19,8043744286523649843226),(20,9187564044875917443254),(21,253),(22,103366039781530),(23,114),(26,2332742054721878815407208675950624),(27,76170960693846110259306522),(29,12684992669),(30,16711606451),(31,10402971738),(32,100065961099318),(35,529882467698463601543699193882),(38,856720401538556749283756916851),(41,103372455853076512768942167),(42,932323747209199649),(44,10402816033),(61,856725237389674905754703413274),(62,10402971681),(63,12618509808948608696407),(64,5111783787106052029029867001372719),(72,13892845707),(73,963870386151366795),(84,119855827861528),(110,1121523315976560841),(133,15704342561),(140,1761313),(147,10201727009),(183,80273610948643),(194,92918531571846),(195,95117554827398),(196,99515601338502),(238,80273610948714),(243,623997044324473768516387455091),(275,1053939631060500527),(318,8523364149782950002822),(321,797231703320035375),(334,8486484171882576412759),(337,616564870211051010642616639692),(350,1035945572240769113),(391,1116993322700849286),(468,126453501706273),(471,12214255649),(560,616566985868110800645122334872),(649,9298244509316563935374),(654,12765628834750780792858),(655,34760565381070958293868591),(661,193520221224992),(664,1121528813870399654),(669,15705333875),(672,704545),(718,32342566095827116572925966),(824,8486466158039661658246),(880,80273610948709),(905,3514711),(910,3514715),(918,1053922586415644778),(945,9298280537012527595635),(1019,927821796849270862),(1030,8634058125577939419334),(1043,14362787926),(1113,1035926881885814886),(1154,428),(1159,5906235424),(1201,3514721),(1208,138548264124550),(1243,12987642818566344540192),(1338,8486466158589753491595),(1350,8486466158589753508040),(1372,9298244509318241714379),(1428,9298280541962477576307),(1463,138553096110173),(1490,136353804386393),(1492,963883580156223566),(1552,113259361976353),(1569,8043483057952845250653),(1740,517964540790104090),(1797,10470228001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x89c141822d0059 0x2ae41fc858f0be6 0xc61cd880d151a 0xc41b282a31651) (w 0x36405f89b7084a 0x40148013001a 0x209c48289630a76 0x24010802b004a)) (q (w 0x14c00b8003000a 0x209c4828713000a 0x5c003802b0042 0x3ac0158970800f) (w 0xb7c2308762801b 0x4e29880dd0b06 0x243c212807f113d 0x865d289050e26))) (q (q (w 0xb4007803b02d9 0x13c17f83010886 0x144c338808114ea 0xac010803d0026) (w 0x38400680910112 0x14ec004800101ea 0x3c400380170006 0x14743964007800e)) (q (w 0x24144b8871d0c9a 0x43401f87f71886 0x2c00e801b0022 0x209c0158036801b) (w 0x34005810d01e6 0xd2006c003000e 0x3d4006400f8a6a 0x74008804c801b)))) (q (q (q (w 0x12dc05440138016 0x1c74295807b1b32 0x2dba00bc90512c6 0x1c7400980170056) (w 0x434001800d120a 0x36003800b0036 0x9f4459800f03b9 0x6140c4818702de)) (q (w 0x4400080410dc2 0x3cc0068007003a 0x434013400d81ea 0x34003800b0036) (w 0xfc6218046801f 0x74006800f01e2 0x434008800b0036 0x1d40934007800e))) (q (q (w 0x64004400b861e 0x53c001853b003e 0x4003811902a2 0x3840f3800a801b) (w 0x24006802b01d6 0x5440a7801f0232 0x26001853b000e 0x1504610859d0751)) (q (w 0xaf428f8ba88017 0x2c049801501b2 0x19c2a08119075e 0x8c0a8814f003e) (w 0x1c4c0028009053a 0x4001810b120a 0x1c02c80070a82 0x53c00f80548003))))) (w 0x1f2001c1510122 0xc00d8e0b01be 0x1780070002 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h31 h32 h48 h55 h59 h61 h62 h75 h79 h95 h96 h97 h112 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4002,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1051,(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u79 Z334 79),Z4107,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1227,(R u34 Z2134 34),Z3339⟩,⟨(R Z588 u11 11),Z1429,(R Z2354 u62 62),Z3661⟩,⟨(R u18 Z890 18),Z1766,Z2673,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1088 18),(R (R Z2009 u111 111) u119 119),Z3003⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,Z1265,(R (R Z2195 u11 11) u59 59),Z3491⟩,⟨Z652,Z1481,(R u48 Z2446 48),Z3756⟩,⟨Z934,(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4039,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1135,Z2044,Z3112⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4150,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u82 Z1319 82),(R u48 Z2241 48),Z3572⟩,⟨Z720,Z1546,(R Z2538 u97 97),Z3805⟩,⟨Z966,Z1855,Z2782,Z3935⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4059,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1187 32),Z2091,(R u125 Z3208 125)⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R Z4166 u62 62),(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,(R u75 Z1381 75),Z2285,Z3613⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1720 34),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨(R u82 Z1009 82),(R Z1903 u97 97),(R (R Z2881 u55 55) u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1063,Z1959,(R u125 Z2955 125)⟩,⟨⟨(R u79 Z341 79),Z4111,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1236,(R u98 Z2152 98),Z3390⟩,⟨(R u75 Z598 75),(R Z1441 u96 96),Z2374,Z3686⟩,⟨(R u82 Z903 82),Z1778,Z2681,Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),(R u48 Z2016 48),Z3015⟩,⟨⟨Z404,Z4129,Z404,Z404⟩,Z1285,(R u75 Z2205 75),Z3498⟩,⟨(R u79 Z658 79),Z1500,(R (R u48 Z2456 48) u64 64),Z3763⟩,⟨Z938,(R u34 Z1813 34),(R u125 Z2734 125),Z3920⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4044,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2059 u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,(R u82 Z1328 82),Z2253,Z3578⟩,⟨(R u79 (R u75 Z751 75) 79),(R u32 Z1617 32),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u18 Z971 18),Z1868,Z2794,(R Z3939 u62 62)⟩⟩,⟨⟨⟨Z306,Z4063,Z306,Z306⟩,(R u32 Z1196 32),(R Z2111 u97 97),Z3220⟩,⟨(R u75 Z548 75),(R u32 Z1399 32),(R Z2300 u61 61),Z3618⟩,⟨(R u79 Z808 79),(R u98 Z1737 98),(R Z2643 u119 119),Z3849⟩,⟨Z1021,(R u34 Z1911 34),Z2898,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1072,(R Z1982 u55 55),Z2968⟩,⟨⟨Z345,Z4116,Z345,Z345⟩,Z1247,(R u98 Z2160 98),Z3437⟩,⟨Z628,Z1447,(R Z2379 u112 112),Z3719⟩,⟨(R u82 Z910 82),Z1790,Z2696,Z3902⟩⟩,⟨⟨⟨Z194,Z4029,Z194,Z194⟩,(R u82 Z1115 82),(R u48 Z2025 48),Z3086⟩,⟨⟨(R u1 Z424 1),Z4141,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1290 18),(R u48 Z2224 48),Z3536⟩,⟨Z671,(R u32 Z1512 32),(R (R u48 Z2461 48) u64 64),Z3774⟩,⟨Z950,(R u98 Z1829 98),(R u125 Z2746 125),Z3924⟩⟩,⟨⟨⟨Z244,Z4048,Z244,Z244⟩,Z1167,Z2067,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z501,Z4158,Z501,Z501⟩,Z1341,Z2265,Z3587⟩,⟨Z777,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨(R u18 Z983 18),Z1880,Z2802,Z3945⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4088,(R Z321 u15 15),(R Z321 u15 15)⟩,(R u32 Z1202 32),(R Z2116 u97 97),Z3318⟩,⟨(R u79 (R u75 Z555 75) 79),Z1404,(R u125 Z2322 125),Z3633⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3861⟩,⟨Z1032,(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4014,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),Z1991,Z2992⟩,⟨⟨Z378,Z4120,Z378,Z378⟩,Z1256,Z2170,Z3456⟩,⟨(R u79 Z645 79),(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3733⟩,⟨Z917,(R Z1795 u97 97),Z2706,Z3911⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4033 u62 62),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R u48 Z2031 48),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1302 18),Z2233,Z3543⟩,⟨Z704,Z1534,Z2512,Z3794⟩,⟨Z961,(R u98 Z1839 98),Z2757,Z3930⟩⟩,⟨⟨⟨Z281,Z4054,Z281,Z281⟩,(R (R Z1180 u95 95) u119 119),Z2077,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z4162,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),(R Z2275 u112 112),Z3594⟩,⟨(R u48 Z792 48),(R u34 (R u1 Z1663 1) 34),Z2597,Z3832⟩,⟨(R u82 Z999 82),Z1893,Z2872,Z3953⟩⟩,⟨⟨⟨Z330,(R Z4101 u62 62),Z330,Z330⟩,Z1214,(R u34 Z2125 34),Z3328⟩,⟨(R u75 Z562 75),(R u32 Z1412 32),(R u48 Z2331 48),Z3641⟩,⟨(R u82 (R u65 Z859 65) 82),Z1754,Z2655,Z3880⟩,⟨Z1043,(R u98 Z1937 98),Z2912,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4003,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1052,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u79 Z335 79),Z4108,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1229 u96 96),(R u98 Z2145 98),Z3341⟩,⟨(R Z590 u11 11),Z1430,Z2362,Z3668⟩,⟨(R u18 (R Z900 u2 2) 18),Z1768,Z2678,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),Z3004⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,Z1267,(R (R Z2196 u11 11) u59 59),Z3493⟩,⟨Z653,(R u125 Z1482 125),(R u48 Z2448 48),Z3758⟩,⟨Z935,(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4040,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),Z2047,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4151 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1322 82),(R u48 Z2242 48),Z3574⟩,⟨Z721,(R Z1548 u96 96),(R Z2539 u97 97),Z3806⟩,⟨Z967,Z1860,Z2783,Z3936⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4060,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1190 32),Z2093,(R u125 Z3209 125)⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R Z4167 u62 62),(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,(R (R Z1389 u95 95) u123 123),Z2294,Z3614⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 (R Z1729 u2 2) 34),Z2630,Z3842⟩,⟨(R u82 Z1010 82),Z1905,(R (R Z2883 u55 55) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,Z1962,(R u125 Z2956 125)⟩,⟨⟨Z342,Z4112,Z342,Z342⟩,Z1239,(R u98 Z2154 98),Z3397⟩,⟨Z617,(R Z1443 u96 96),Z2375,Z3697⟩,⟨(R u82 Z906 82),Z1779,Z2682,Z3899⟩⟩,⟨⟨⟨Z173,Z4026,Z173,Z173⟩,(R u82 Z1109 82),(R u48 Z2019 48),Z3016⟩,⟨⟨Z406,Z4130,Z406,Z406⟩,Z1286,(R u75 Z2211 75),Z3500⟩,⟨(R u79 Z659 79),(R u32 Z1501 32),(R (R u48 Z2458 48) u64 64),Z3764⟩,⟨Z940,(R u98 Z1826 98),(R u125 Z2735 125),Z3921⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4045,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,(R Z2063 u112 112),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z492,Z4155,Z492,Z492⟩,(R u82 Z1329 82),Z2257,Z3579⟩,⟨(R u79 (R u75 Z755 75) 79),(R u32 Z1618 32),(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R u18 Z972 18),Z1872,Z2795,Z3942⟩⟩,⟨⟨⟨Z310,(R Z4064 u62 62),Z310,Z310⟩,(R u32 Z1197 32),(R Z2112 u97 97),(R Z3229 u128 128)⟩,⟨(R u79 (R u75 Z550 75) 79),(R u32 Z1400 32),(R Z2302 u61 61),Z3619⟩,⟨Z814,(R u98 Z1739 98),(R Z2644 u123 123),Z3854⟩,⟨Z1023,(R u34 Z1916 34),Z2901,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4011,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1074,(R Z1983 u55 55),Z2969⟩,⟨⟨(R u79 Z346 79),Z4117,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1248,(R u98 Z2161 98),Z3439⟩,⟨Z637,Z1452,(R Z2381 u112 112),Z3722⟩,⟨(R u82 Z912 82),Z1791,Z2697,Z3906⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),(R u48 Z2026 48),Z3087⟩,⟨⟨(R u1 Z426 1),Z4142,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1293 18),(R u48 Z2228 48),Z3539⟩,⟨Z690,(R u32 Z1514 32),Z2488,Z3787⟩,⟨Z951,(R u98 Z1836 98),(R Z2749 u119 119),Z3926⟩⟩,⟨⟨⟨Z275,(R Z4049 u62 62),Z275,Z275⟩,(R (R Z1177 u95 95) u119 119),Z2070,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z504,Z4159,Z504,Z504⟩,Z1343,Z2269,Z3589⟩,⟨(R u32 Z789 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R u18 Z985 18),Z1881,Z2804,Z3949⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4095,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1205,Z2117,Z3319⟩,⟨(R u79 (R u75 Z556 75) 79),(R u32 Z1406 32),(R Z2324 u111 111),Z3635⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,Z2652,Z3866⟩,⟨Z1037,(R u34 Z1923 34),(R (R Z2909 u119 119) u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4015 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),Z1997,Z2994⟩,⟨⟨Z379,Z4121,Z379,Z379⟩,Z1259,Z2172,Z3458⟩,⟨(R u79 Z646 79),(R (R Z1470 u31 31) u61 61),(R u63 Z2394 63),Z3735⟩,⟨Z922,(R Z1796 u97 97),Z2707,Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,Z2040,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4147,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),(R u48 Z2235 48),Z3546⟩,⟨Z712,Z1535,Z2513,Z3799⟩,⟨Z962,(R u98 Z1841 98),(R Z2778 u62 62),Z3932⟩⟩,⟨⟨⟨Z287,Z4055,Z287,Z287⟩,(R (R Z1181 u95 95) u119 119),Z2080,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u75 Z541 75),Z4163,(R u75 Z541 75),(R u75 Z541 75)⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2276,Z3595⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R u82 Z1000 82),Z1894,Z2875,Z3954⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4103,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1215,(R u34 Z2128 34),Z3333⟩,⟨Z565,(R u32 Z1413 32),(R u48 Z2333 48),Z3642⟩,⟨(R u82 (R u65 Z862 65) 82),Z1763,Z2656,Z3881⟩,⟨Z1044,(R u98 Z1938 98),Z2920,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4004,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1053,Z1955,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z336,Z4109,Z336,Z336⟩,(R Z1234 u96 96),(R u98 Z2148 98),Z3384⟩,⟨(R u75 Z592 75),Z1436,Z2364,Z3680⟩,⟨(R u82 Z901 82),Z1770,Z2679,Z3886⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4022,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u18 Z1094 18),Z2011,Z3007⟩,⟨⟨Z402,Z4127,Z402,Z402⟩,Z1273,Z2198,Z3495⟩,⟨(R u79 Z656 79),(R u125 Z1491 125),(R u48 Z2450 48),Z3760⟩,⟨Z936,(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),(R Z3917 u62 62)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4042,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),Z2053,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z459,(R Z4152 u62 62),Z459,Z459⟩,(R u82 Z1323 82),Z2247,Z3575⟩,⟨Z722,(R Z1549 u96 96),Z2541,Z3809⟩,⟨Z969,Z1866,Z2787,Z3937⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4061,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1191 32),Z2096,(R u125 Z3211 125)⟩,⟨(R u75 Z546 75),Z1394,(R Z2297 u61 61),Z3616⟩,⟨(R u79 Z804 79),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3847⟩,⟨(R u82 Z1011 82),(R u34 Z1906 34),(R (R Z2884 u55 55) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,Z1965,(R Z2962 u123 123)⟩,⟨⟨(R u79 Z343 79),(R Z4113 u62 62),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1242,(R u98 Z2157 98),Z3417⟩,⟨Z618,(R Z1445 u96 96),(R Z2376 u112 112),Z3716⟩,⟨(R u82 Z907 82),Z1780,Z2690,Z3900⟩⟩,⟨⟨⟨Z184,Z4027,Z184,Z184⟩,(R u82 Z1113 82),(R u48 Z2020 48),Z3071⟩,⟨⟨(R u1 Z415 1),Z4131,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1287,(R (R Z2217 u111 111) u123 123),Z3517⟩,⟨(R u79 Z660 79),(R u32 Z1502 32),(R (R u48 Z2459 48) u64 64),Z3765⟩,⟨Z941,(R u98 Z1827 98),Z2736,Z3922⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4046,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1158,Z2064,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,(R u82 Z1332 82),Z2258,Z3582⟩,⟨(R u79 (R u75 Z761 75) 79),(R u32 Z1620 32),(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u18 Z974 18),Z1874,Z2799,Z3943⟩⟩,⟨⟨⟨Z316,Z4081,Z316,Z316⟩,(R u32 Z1199 32),(R Z2114 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u79 (R u75 Z551 75) 79),(R u32 Z1401 32),(R u125 Z2319 125),Z3620⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨Z1025,(R u34 Z1917 34),Z2904,Z3983⟩⟩⟩,⟨⟨⟨⟨Z88,Z4012,Z88,Z88⟩,Z1075,(R Z1984 u55 55),(R Z2990 u62 62)⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,Z1251,(R u98 Z2163 98),Z3441⟩,⟨Z638,Z1455,(R u63 (R u48 Z2385 48) 63),Z3724⟩,⟨(R u82 Z914 82),Z1792,Z2699,Z3907⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4031,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R u48 Z2028 48),Z3091⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4144,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u18 Z1297 18),(R u48 Z2229 48),Z3540⟩,⟨Z694,(R Z1525 u62 62),Z2499,Z3789⟩,⟨Z952,(R u98 Z1837 98),Z2753,Z3928⟩⟩,⟨⟨⟨Z276,Z4051,Z276,Z276⟩,(R Z1178 u119 119),Z2074,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R Z507 u66 66),Z4160,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1363 u31 31) u59 59),(R Z2270 u112 112),Z3591⟩,⟨(R u48 Z790 48),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u82 Z997 82),Z1882,Z2859,Z3950⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4097,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1211,(R u34 Z2119 34),Z3325⟩,⟨(R u79 (R u75 Z557 75) 79),(R u32 Z1407 32),Z2329,Z3637⟩,⟨(R u18 (R u1 Z838 1) 18),Z1751,Z2653,Z3868⟩,⟨Z1038,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4016 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),Z2995⟩,⟨⟨Z395,Z4122,Z395,Z395⟩,Z1262,(R Z2191 u59 59),Z3488⟩,⟨(R u79 Z647 79),(R (R Z1471 u31 31) u61 61),(R u63 Z2396 63),Z3739⟩,⟨Z924,Z1799,Z2719,Z3913⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4036,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1130,Z2041,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4148,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u18 Z1306 18),(R u48 Z2236 48),Z3553⟩,⟨Z718,Z1536,Z2525,Z3800⟩,⟨Z963,Z1852,(R Z2779 u62 62),Z3933⟩⟩,⟨⟨⟨Z288,Z4057,Z288,Z288⟩,Z1182,Z2083,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u75 Z542 75),(R Z4164 u62 62),(R u75 Z542 75),(R u75 Z542 75)⟩,(R u75 Z1370 75),Z2281,Z3596⟩,⟨(R u32 Z794 32),(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u82 Z1007 82),(R Z1899 u97 97),Z2878,Z3955⟩⟩,⟨⟨⟨Z332,Z4104,Z332,Z332⟩,Z1218,(R u34 Z2131 34),Z3335⟩,⟨Z581,Z1418,(R u48 Z2342 48),Z3644⟩,⟨(R u82 (R u65 Z864 65) 82),Z1764,Z2670,Z3882⟩,⟨Z1046,(R u98 Z1942 98),Z2922,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4005,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1057,Z1958,Z2946⟩,⟨⟨(R u79 Z340 79),Z4110,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1235,(R u98 Z2151 98),Z3388⟩,⟨(R u75 Z597 75),Z1440,Z2365,Z3684⟩,⟨(R u82 Z902 82),Z1777,Z2680,Z3895⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4023,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u82 Z1103 82),(R u48 Z2013 48),Z3012⟩,⟨⟨Z403,Z4128,Z403,Z403⟩,Z1274,(R u75 Z2200 75),Z3496⟩,⟨(R u79 Z657 79),(R Z1494 u95 95),(R u48 Z2453 48),Z3762⟩,⟨Z937,(R u34 Z1811 34),(R u125 Z2731 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4043,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),Z2056,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4153,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1325 82),Z2252,Z3577⟩,⟨Z723,(R Z1550 u96 96),(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨Z970,Z1867,Z2793,Z3938⟩⟩,⟨⟨⟨Z300,Z4062,Z300,Z300⟩,Z1192,Z2103,(R u125 Z3212 125)⟩,⟨(R u75 Z547 75),(R u32 Z1395 32),(R Z2299 u61 61),Z3617⟩,⟨(R u79 Z805 79),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨(R u82 Z1012 82),(R u34 Z1910 34),Z2897,(R Z3960 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4009,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1071,(R Z1979 u55 55),Z2965⟩,⟨⟨(R u79 Z344 79),Z4114,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1245,(R u98 Z2158 98),Z3432⟩,⟨Z624,(R Z1446 u96 96),(R Z2378 u112 112),Z3718⟩,⟨(R u82 Z909 82),Z1789,Z2691,Z3901⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4028,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),Z2021,Z3085⟩,⟨⟨(R u1 Z423 1),(R Z4132 u62 62),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,Z2223,Z3521⟩,⟨Z669,(R u32 Z1503 32),(R (R u48 Z2460 48) u64 64),Z3773⟩,⟨Z948,(R u98 Z1828 98),(R u125 Z2744 125),Z3923⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4047,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1161,Z2065,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z498,(R Z4157 u62 62),Z498,Z498⟩,Z1337,Z2259,Z3585⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u32 Z1623 32),(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨(R u18 Z981 18),Z1877,Z2801,Z3944⟩⟩,⟨⟨⟨Z319,Z4083,Z319,Z319⟩,(R u32 Z1200 32),(R Z2115 u97 97),Z3317⟩,⟨(R u75 Z554 75),Z1403,Z2320,Z3632⟩,⟨Z830,(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨Z1027,(R u34 Z1918 34),(R (R Z2906 u119 119) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4013,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,Z1985,(R Z2991 u62 62)⟩,⟨⟨Z359,Z4119,Z359,Z359⟩,Z1254,Z2166,Z3451⟩,⟨(R Z640 u15 15),Z1464,(R u63 (R u48 Z2388 48) 63),Z3726⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1794 u97 97),Z2700,Z3908⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4032,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),(R u48 Z2029 48),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4145,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1299 18),(R u48 Z2230 48),Z3542⟩,⟨Z695,Z1532,Z2511,Z3792⟩,⟨Z960,(R u98 Z1838 98),Z2756,Z3929⟩⟩,⟨⟨⟨Z277,Z4053,Z277,Z277⟩,(R (R Z1179 u95 95) u119 119),Z2076,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R Z509 u66 66),(R Z4161 u62 62),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),(R Z2271 u112 112),Z3593⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2594,Z3831⟩,⟨(R u82 Z998 82),Z1892,Z2871,Z3951⟩⟩,⟨⟨⟨Z329,Z4099,Z329,Z329⟩,Z1212,(R u34 Z2122 34),Z3327⟩,⟨(R u75 Z558 75),(R u32 Z1411 32),(R u48 Z2330 48),Z3639⟩,⟨(R u18 (R u1 Z840 1) 18),Z1752,Z2654,Z3875⟩,⟨Z1039,(R u98 Z1936 98),(R Z2911 u128 128),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4017,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),Z3001⟩,⟨⟨Z399,(R Z4123 u62 62),Z399,Z399⟩,Z1264,(R (R Z2193 u11 11) u59 59),Z3489⟩,⟨(R u79 Z648 79),(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3745⟩,⟨Z926,(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4038,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1132,Z2043,Z3111⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4149,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u82 Z1316 82),(R u48 Z2240 48),Z3561⟩,⟨Z719,Z1545,(R Z2537 u97 97),Z3803⟩,⟨Z964,Z1854,Z2781,Z3934⟩⟩,⟨⟨⟨Z293,Z4058,Z293,Z293⟩,(R u32 Z1184 32),Z2086,(R u125 Z3175 125)⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z4165,(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,(R u75 Z1375 75),Z2283,Z3602⟩,⟨(R u48 Z795 48),(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨(R u82 Z1008 82),(R Z1901 u97 97),(R (R Z2880 u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨Z333,Z4106,Z333,Z333⟩,Z1224,(R u34 Z2132 34),Z3337⟩,⟨Z585,Z1424,(R u48 Z2344 48),Z3651⟩,⟨(R u82 (R u65 Z866 65) 82),Z1765,Z2671,Z3883⟩,⟨Z1048,(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
