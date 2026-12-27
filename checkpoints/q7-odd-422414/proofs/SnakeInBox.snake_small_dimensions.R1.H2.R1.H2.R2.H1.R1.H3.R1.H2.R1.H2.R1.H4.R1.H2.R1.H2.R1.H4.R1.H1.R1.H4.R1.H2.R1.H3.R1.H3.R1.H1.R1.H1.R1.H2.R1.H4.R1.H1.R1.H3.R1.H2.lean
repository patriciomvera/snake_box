import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117658213859356) (lf 90119) (lf 90119)) (lf 11879653543) (lf 15906513101) (lf 64329148555347)) (node (node (lf 927828394321723526) (lf 133052584837166) (lf 927828394321723526) (lf 927828394321723526)) (lf 7583703057) (lf 14832804051) (lf 1056889)) (node (node (lf 118209782210711) (lf 15436914790) (lf 118209782210711) (lf 118209782210711)) (lf 33539064487979) (lf 14832853205) (lf 3440961)) (node (lf 990895282651824268) (lf 47834057990151) (lf 66528037642313) (lf 3252619))) (node (node (node (lf 1237127) (lf 113260301500446) (lf 1237127) (lf 1237127)) (lf 90068884532266470469812234) (lf 62127843434513) (lf 2007157)) (node (node (lf 5570224147) (lf 113262180548666) (lf 5570224147) (lf 5570224147)) (lf 63225610002451) (lf 12617996333166656897094) (lf 3293449)) (node (node (lf 32437673631771) (lf 131957099724906) (lf 32437673631771) (lf 32437673631771)) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3490127)) (node (lf 2214830105) (lf 7047028807) (lf 1630362445917470762) (lf 3408255))) (node (node (node (lf 1155211) (lf 12483584058) (lf 1155211) (lf 1155211)) (lf 4094042157) (lf 14027399313) (lf 1990871)) (node (node (lf 99516071190675) (lf 15704342595) (lf 99516071190675) (lf 99516071190675)) (lf 4094074931) (lf 14564384921) (lf 3326241)) (node (lf 87421711769739) (lf 103916399665309) (lf 106994141370980030466244642) (lf 3162467)) (node (lf 1417385) (lf 50033081294923) (lf 68727060930605) (lf 126453501706256))) (node (node (node (lf 11745239179) (lf 16241680498) (lf 11745239179) (lf 11745239179)) (lf 166029477404710) (lf 120410819158163) (lf 14020102025498824769596)) (node (node (lf 47832447049751) (lf 15369683030) (lf 47832447049751) (lf 47832447049751)) (lf 1396146124410372118) (lf 121510733373595) (lf 3506479)) (node (lf 8043492070650799079562) (lf 680003) (lf 57731273482279) (lf 3342701)) (node (lf 88859811120682653817520134) (lf 1053955576194228362) (lf 62129722695729) (lf 10201374744)))) (node (node (node (node (lf 1335431) (lf 126454307012636) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 12322848423588720623686) (lf 1666395641519816754)) (node (node (lf 10035389090458612408332) (lf 12214362166) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 132503030849705) (lf 16443449557) (lf 3195139)) (node (node (lf 1253401) (lf 16108003440) (lf 1253401) (lf 1253401)) (lf 1414163272303001642) (lf 139103053766869) (lf 3178821)) (node (lf 1288081172622204954) (lf 98531217821732469624815622) (lf 108807751488355205353373736) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 15369224222) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 132505178595533) (lf 68727329415253)) (node (node (lf 10134659219) (lf 15369453626) (lf 10134659219) (lf 10134659219)) (lf 92487031319405306755432466) (lf 14564384979) (lf 3211543)) (node (node (lf 32437539397643) (lf 133057014022256) (lf 32437539397643) (lf 32437539397643)) (lf 4094124077) (lf 6376054863) (lf 3293523)) (node (lf 319523) (lf 5973286921) (lf 130307900137643) (lf 3539327))) (node (node (node (lf 1663115) (lf 14362632278) (lf 1663115) (lf 1663115)) (lf 7315234829) (lf 1728595) (lf 1761463)) (node (node (lf 954862087519248530) (lf 117661569302606) (lf 954862087519248530) (lf 954862087519248530)) (lf 958517) (lf 977398781112287384) (lf 3260709)) (node (lf 120407060603027) (lf 139100906021021) (lf 1089999767986790562) (lf 3359079)) (node (lf 1876141) (lf 58829979607051) (lf 139104396091627) (lf 9664659472))) (node (node (node (lf 13892722823) (lf 16912769148) (lf 13892722823) (lf 13892722823)) (lf 11745452199) (lf 1089990970954121427) (lf 139104127525053)) (node (node (lf 87421443301523) (lf 133055269191766) (lf 87421443301523) (lf 87421443301523)) (lf 100617260679318) (lf 120960977551514) (lf 3309875)) (node (lf 51129505521691) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 3441009)) (node (lf 100617059360903) (lf 5436448843) (lf 13577380161132188991536) (lf 131951596797976)))) (node (node (node (node (lf 89070240874630) (lf 10469965852) (lf 89070240874630) (lf 89070240874630)) (lf 58827026571307) (lf 14027448523) (lf 16443662547)) (node (node (lf 14026940553) (lf 12214640694) (lf 14026940553) (lf 14026940553)) (lf 1080961229026328744) (lf 16443416725) (lf 3326211)) (node (node (lf 972861642219094152) (lf 1876088) (lf 972861642219094152) (lf 972861642219094152)) (lf 103916399648939) (lf 139103053766813) (lf 3342661)) (node (lf 10671571094) (lf 127007083520135) (lf 132506789159081) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 133051511095326) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 114912858284177) (lf 112434528969722038816768052)) (node (node (lf 10403111059) (lf 133053390143546) (lf 10403111059) (lf 10403111059)) (lf 102816619585683) (lf 1777753) (lf 3359007)) (node (node (lf 50029859659795) (lf 138554706460786) (lf 50029859659795) (lf 50029859659795)) (lf 68723570860085) (lf 14765719760) (lf 3490135)) (node (lf 1368227) (lf 13490512009) (lf 129758144315562) (lf 10939924496))) (node (node (node (lf 9887797121271134789642) (lf 1876131) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12685025453) (lf 63228026216531) (lf 8121032793)) (node (node (lf 30238650343447) (lf 126457662455886) (lf 30238650343447) (lf 30238650343447)) (lf 16443154611) (lf 51133398278171) (lf 3211559)) (node (lf 102815008776339) (lf 1135011022027194524) (lf 893029) (lf 3178857)) (node (lf 30239724216359) (lf 129206509478091) (lf 139104127639725) (lf 10200834072))) (node (node (node (lf 11745353867) (lf 113261375242286) (lf 11745353867) (lf 11745353867)) (lf 3288719401) (lf 1089990970954113170) (lf 139104060407996)) (node (node (lf 100615985504407) (lf 15369715802) (lf 100615985504407) (lf 100615985504407)) (lf 991287) (lf 68725718605909) (lf 3211577)) (node (lf 121506572230805) (lf 1745101) (lf 15638257831) (lf 3359091)) (node (lf 8486322021408760414342) (lf 6241787981) (lf 132507057856689) (lf 86871887822876)))) (node (node (node (node (lf 4764917767) (lf 95668115193886) (lf 4764917767) (lf 4764917767)) (lf 58827026554891) (lf 62127843434573) (lf 16309313715)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (lf 63225610018867) (lf 48934106587159) (lf 3514795)) (node (node (lf 118757524668552) (lf 131956831289446) (lf 118757524668552) (lf 118757524668552)) (lf 846779546229620890) (lf 14832738461) (lf 3342667)) (node (lf 18144022437905) (lf 1035945575462789254) (lf 1925227) (lf 3473789))) (node (node (node (lf 1138699) (lf 11678277678) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 16174948557) (lf 1135041812513980596)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 8929043885775664726162) (lf 66526426865689) (lf 3490079)) (node (lf 50031738707987) (lf 8389107765) (lf 1769680) (lf 3244381)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 62129722712141) (lf 113259361976336))) (node (node (node (lf 112711552868493) (lf 15704809578) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 102157552558725185994768402) (lf 68727329366077)) (node (node (lf 47830836371475) (lf 13825409102) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 12765570287955624935450) (lf 3359023)) (node (lf 120409073901723) (lf 401441) (lf 1941733) (lf 3391851)) (node (lf 56628540203047) (lf 129206509461643) (lf 8855504637150434525356) (lf 102264782405656))) (node (node (node (lf 13892837511) (lf 15369355310) (lf 13892837511) (lf 13892837511)) (lf 3288702993) (lf 7852433491) (lf 8658067577)) (node (node (lf 100615985488019) (lf 133055537627226) (lf 100615985488019) (lf 100615985488019)) (lf 991273) (lf 68725718605853) (lf 3522875)) (node (lf 846763051944411276) (lf 1630279) (lf 66528037642343) (lf 3539315)) (node (lf 401449) (lf 14832738507) (lf 132506990543024) (lf 100066027552796))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119857237147676) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 14027432077) (lf 64329148555315)) (node (node (lf 927837190414745734) (lf 11677925422) (lf 927837190414745734) (lf 927837190414745734)) (lf 97318524526737) (lf 16443416787) (lf 1056881)) (node (node (lf 7895918115861830975622) (lf 15704342629) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33539064487963) (lf 14832853197) (lf 3473729)) (node (lf 1302559) (lf 56630151012359) (lf 66528037642281) (lf 3375481))) (node (node (node (lf 1368199) (lf 117658348077086) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 12396576851988690042896) (lf 68727597867123)) (node (node (lf 3422773267) (lf 117660227125306) (lf 3422773267) (lf 3422773267)) (lf 63225878437907) (lf 12617996333166656897046) (lf 3293453)) (node (node (lf 50029859676187) (lf 133056611369066) (lf 50029859676187) (lf 50029859676187)) (lf 102816283967642) (lf 6376087639) (lf 3539279)) (node (lf 2214830097) (lf 5973352521) (lf 1630362445917274154) (lf 3441023))) (node (node (node (lf 13624254603) (lf 13825064995) (lf 13624254603) (lf 13624254603)) (lf 7315267629) (lf 132505178546321) (lf 1990839)) (node (node (lf 99516339658901) (lf 16107044931) (lf 99516339658901) (lf 99516339658901)) (lf 3557187605) (lf 119311441666201) (lf 3178789)) (node (lf 102815008792731) (lf 139100906021045) (lf 133606435250403) (lf 3260771)) (node (lf 1482921) (lf 58829979639883) (lf 110016382146554406048989228) (lf 128652524994576))) (node (node (node (lf 13892722827) (lf 983075) (lf 13892722827) (lf 13892722827)) (lf 166029410254886) (lf 133605361377491) (lf 14020102025498287898684)) (node (node (lf 47832446984199) (lf 126458199326806) (lf 47832446984199) (lf 47832446984199)) (lf 100617327796375) (lf 120960977617098) (lf 3522863)) (node (lf 8043618171440365453450) (lf 811075) (lf 57731273252903) (lf 3285391)) (node (lf 100617059377319) (lf 1053962173263995018) (lf 62129722499121) (lf 15369175064)))) (node (node (node (node (lf 1204363) (lf 128653330300956) (lf 1204363) (lf 1204363)) (lf 1044931881915957384) (lf 1504253957957607498) (lf 1666395641519685682)) (node (node (lf 10035389090458612408328) (lf 113261912113206) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 132503030849681) (lf 14564368533) (lf 3227907)) (node (node (lf 119307280507029) (lf 16241279077) (lf 119307280507029) (lf 119307280507029)) (lf 1414163272303001626) (lf 121510733455517) (lf 3227973)) (node (lf 1288081172622204950) (lf 118211393167559) (lf 132506789404873) (lf 3473785))) (node (node (node (lf 92919001325703) (lf 126454441230366) (lf 92919001325703) (lf 92919001325703)) (lf 129205167055019) (lf 114912858316945) (lf 68727329415221)) (node (node (lf 10403094675) (lf 126456320278586) (lf 10403094675) (lf 10403094675)) (lf 102816619602099) (lf 14564384967) (lf 3277079)) (node (node (lf 50029725442059) (lf 16107110512) (lf 50029725442059) (lf 50029725442059)) (lf 4094124061) (lf 6376054815) (lf 3408215)) (node (lf 352291) (lf 14027399367) (lf 129758144512202) (lf 83572547584016))) (node (node (node (lf 11476885643) (lf 14630469667) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 50033618231379) (lf 133056343752886)) (node (node (lf 954862087519273109) (lf 119860592590926) (lf 954862087519273109) (lf 954862087519273109)) (lf 7852236853) (lf 1794139) (lf 3309861)) (node (lf 102814874558603) (lf 139100905971869) (lf 1876069) (lf 3408231)) (node (lf 1876149) (lf 99739700883462732043010058) (lf 132507057873101) (lf 138548129792016))) (node (node (node (lf 11745353873) (lf 100067235512366) (lf 11745353873) (lf 11745353873)) (lf 96768768688294) (lf 981902380739747986) (lf 139104597410012)) (node (node (lf 100615582834835) (lf 14362280022) (lf 100615582834835) (lf 100615582834835)) (lf 450613) (lf 990912328639266970) (lf 3424567)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 1612345848116068390) (lf 3457393)) (node (lf 127005875364007) (lf 6241755211) (lf 13577380161132188794928) (lf 133051108442136)))) (node (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 14027448519) (lf 16443662515)) (node (node (lf 97316510998665) (lf 15369420854) (lf 97316510998665) (lf 97316510998665)) (lf 1080961228892078224) (lf 1761367) (lf 3350935)) (node (node (lf 118757524684948) (lf 16912449637) (lf 118757524684948) (lf 118757524684948)) (lf 103916399648923) (lf 16980353237) (lf 3211591)) (node (lf 18144022470681) (lf 127008023109831) (lf 1080992019110461640) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 10604183582) (lf 110512261243017) (lf 110512261243017)) (lf 8633859947400709554314) (lf 16174948559) (lf 112434676557187076642734132)) (node (node (lf 12013723795) (lf 12483231802) (lf 12013723795) (lf 12013723795)) (lf 133603213631667) (lf 66526426882133) (lf 3408159)) (node (node (lf 32437673615371) (lf 16912449656) (lf 32437673615371) (lf 32437673615371)) (lf 33539064438813) (lf 14765719760) (lf 3359067)) (node (lf 1400995) (lf 14564335817) (lf 129207784521898) (lf 95667175669776))) (node (node (node (lf 95117487743115) (lf 15435874339) (lf 95117487743115) (lf 95117487743115)) (lf 15906250925) (lf 50033618214931) (lf 13872528070710125199448)) (node (node (lf 47830836387863) (lf 128656685744206) (lf 47830836387863) (lf 47830836387863)) (lf 12685058197) (lf 50033349713947) (lf 3162411)) (node (lf 120407194820755) (lf 499761) (lf 958565) (lf 3260777)) (node (lf 56628003282983) (lf 129207314784459) (lf 139104396091597) (lf 10939990040))) (node (node (node (lf 13892837515) (lf 117659421818926) (lf 13892837515) (lf 13892837515)) (lf 3288719377) (lf 1744981) (lf 1139544861982818492)) (node (node (lf 118208171548823) (lf 126458467762266) (lf 118208171548823) (lf 118208171548823)) (lf 8120623129) (lf 51133398294557) (lf 3359035)) (node (lf 121508719730843) (lf 1876173) (lf 15504007335) (lf 3391859)) (node (lf 1384489) (lf 7315529805) (lf 132507057660081) (lf 10469269532)))) (node (node (node (node (lf 4765048839) (lf 100066161770526) (lf 4765048839) (lf 4765048839)) (lf 58827831861259) (lf 44535523155985) (lf 16309182643)) (node (node (lf 3422724115) (lf 133053121708086) (lf 3422724115) (lf 3422724115)) (lf 63225878454323) (lf 52232775721031) (lf 3547567)) (node (node (lf 1269787) (lf 133056342933606) (lf 1269787) (lf 1269787)) (lf 103366643826858) (lf 16980353181) (lf 3359055)) (node (lf 2214846489) (lf 1646665) (lf 59930564976683) (lf 3539325))) (node (node (node (lf 2885902347) (lf 12214255651) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 14027432081) (lf 1103514964915290292)) (node (node (lf 14161436819) (lf 14630469699) (lf 14161436819) (lf 14161436819)) (lf 8929061900174174208146) (lf 14564384981) (lf 3522847)) (node (lf 50031738707979) (lf 8389107757) (lf 1859683) (lf 3342685)) (node (lf 1384611) (lf 14564270217) (lf 62129722712109) (lf 117657408552976))) (node (node (node (lf 918828891648401546) (lf 16107044899) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189349415) (lf 120410953392339) (lf 68726792364093)) (node (node (lf 47832446984211) (lf 138552290541646) (lf 47832446984211) (lf 47832446984211)) (lf 3691405351) (lf 12765570287405265141786) (lf 3408175)) (node (lf 120409073868947) (lf 1441222253529661472) (lf 2007269) (lf 3457387)) (node (lf 56628003266567) (lf 129207314768011) (lf 9298226494919463764140) (lf 113259898847256))) (node (node (node (lf 13892968583) (lf 126455514972206) (lf 13892968583) (lf 13892968583)) (lf 7583703085) (lf 6241853525) (lf 8658067569)) (node (node (lf 118208171532435) (lf 14630715482) (lf 118208171532435) (lf 118208171532435)) (lf 991257) (lf 68725718556701) (lf 3350935)) (node (lf 990878240020267148) (lf 47834058006599) (lf 62129454243913) (lf 3277173)) (node (lf 7046832169) (lf 15906480331) (lf 132506722107568) (lf 102265050841116))))) (node (node (node (node (node (lf 1138823) (lf 10469810204) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 15906611405) (lf 64329148424243)) (node (node (lf 1187857) (lf 138550143057966) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 14295916693) (lf 3162371)) (node (node (lf 7896026202252887867526) (lf 15705350250) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 33539064422427) (lf 16980353243) (lf 3522881)) (node (lf 18144022454295) (lf 56630687883271) (lf 108807456308923179341512744) (lf 3408249))) (node (node (node (lf 1630343) (lf 119857371365406) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 12396716465226405969936) (lf 66528306159701)) (node (node (lf 5570256915) (lf 119859250413626) (lf 5570256915) (lf 5570256915)) (lf 92484965266054652776169490) (lf 12617996333166656798742) (lf 3490065)) (node (node (lf 32437539397651) (lf 15704457322) (lf 32437539397651) (lf 32437539397651)) (lf 1548349) (lf 6376087631) (lf 3244369)) (node (lf 2214797329) (lf 7047094345) (lf 1630361895557480490) (lf 3473791))) (node (node (node (lf 1269899) (lf 13825761358) (lf 1269899) (lf 1269899)) (lf 4094009357) (lf 16174948497) (lf 1892567)) (node (node (lf 117108525703317) (lf 16241279043) (lf 117108525703317) (lf 117108525703317)) (lf 7852171315) (lf 14564368537) (lf 3195173)) (node (lf 120407194837147) (lf 103916399599773) (lf 1053968771944571042) (lf 3309923)) (node (lf 1876137) (lf 50033081278475) (lf 110016824868412175078228012) (lf 131951059927056))) (node (node (node (lf 10671497351) (lf 1335416) (lf 10671497351) (lf 10671497351)) (lf 97318524510375) (lf 120410953375891) (lf 139104664527069)) (node (node (lf 84022336846697872777953286) (lf 128657222615126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388647) (lf 990912328639266970) (lf 3162419)) (node (lf 1286173) (lf 630857) (lf 56631493189671) (lf 3375473)) (node (lf 127005338443943) (lf 1053962173398212746) (lf 62129454063665) (lf 126454038577176)))) (node (node (node (node (lf 1335435) (lf 131951865233436) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 1504253957957607494) (lf 1666395090623021106)) (node (node (lf 82209907429036952849055752) (lf 117659958689846) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030800529) (lf 16443482325) (lf 3260675)) (node (node (lf 119307280507017) (lf 16242221170) (lf 119307280507017) (lf 119307280507017)) (lf 1414163272302936090) (lf 139103053766861) (lf 3260741)) (node (lf 1288081172555055126) (lf 127007486189767) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 128653464518686) (lf 110511187370119) (lf 110511187370119)) (lf 129204361715851) (lf 14027448521) (lf 68727597867093)) (node (node (lf 12013707411) (lf 128655343566906) (lf 12013707411) (lf 12013707411)) (lf 102816485367955) (lf 14430134423) (lf 3244315)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 8389107771) (lf 6375989279) (lf 3424599)) (node (lf 417827) (lf 14564270279) (lf 129758144512170) (lf 85771570872336))) (node (node (node (lf 13624369291) (lf 14631067738) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 63227757764691) (lf 66528306077785)) (node (node (lf 1237015) (lf 13825253454) (lf 1237015) (lf 1237015)) (lf 12685058227) (lf 52233044189267) (lf 3326245)) (node (lf 120407060603019) (lf 139100905906333) (lf 827491) (lf 3424615)) (node (lf 1026919682631073954) (lf 99740291233316286277107722) (lf 132507057873069) (lf 85772107743256))) (node (node (node (lf 13892837521) (lf 102266258800686) (lf 13892837521) (lf 13892837521)) (lf 1450033) (lf 1089988771796639890) (lf 139104597409980)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 450601) (lf 120410617757850) (lf 3506487)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 1612345298024710182) (lf 3482023)) (node (lf 127005338427527) (lf 7315497035) (lf 13577380161131920359472) (lf 10201530392)))) (node (node (node (node (lf 2617319431) (lf 10603487262) (lf 2617319431) (lf 2617319431)) (lf 32438747488267) (lf 114363102478534) (lf 134706483716307)) (node (node (lf 114908697043081) (lf 126456051843126) (lf 114908697043081) (lf 114908697043081)) (lf 1466419) (lf 52232775721043) (lf 3449251)) (node (node (lf 972861642219094152) (lf 16913309820) (lf 972861642219094152) (lf 972861642219094152)) (lf 103916399583387) (lf 14832803997) (lf 3342663)) (node (lf 18144022470673) (lf 963883583378350214) (lf 1049465172316979368) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 138549069316126) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913990596238000266) (lf 14027448465) (lf 139104664576213)) (node (node (lf 14161207443) (lf 138550948364346) (lf 14161207443) (lf 14161207443)) (lf 133603213598867) (lf 66526426882121) (lf 3440927)) (node (lf 50029859659787) (lf 68723570860077) (lf 1802456) (lf 3391835)) (node (lf 1466531) (lf 15638077641) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 95118293082253) (lf 15436374118) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 63227757748243) (lf 2072701)) (node (node (lf 47832447000599) (lf 131955220676686) (lf 47832447000599) (lf 47832447000599)) (lf 16443220149) (lf 12765570287955625001034) (lf 3244331)) (node (lf 102815008776331) (lf 499745) (lf 1876195) (lf 3342697)) (node (lf 56628540153895) (lf 129207314800843) (lf 139104396091565) (lf 95667712540696))) (node (node (node (lf 13892968587) (lf 119858445107246) (lf 13892968587) (lf 13892968587)) (lf 7583703087) (lf 5973385299) (lf 1056863)) (node (node (lf 100615582834823) (lf 128657491050586) (lf 100615582834823) (lf 100615582834823)) (lf 434201) (lf 68725718605901) (lf 3391803)) (node (lf 121506572181645) (lf 1876181) (lf 1044962122311188646) (lf 3424627)) (node (lf 335911) (lf 7315628109) (lf 132506990739664) (lf 10940022812)))) (node (node (node (node (lf 9666409167489918369799) (lf 102265185058846) (lf 9666409167489918369799) (lf 9666409167489918369799)) (lf 90067113590792198824411146) (lf 62127843434569) (lf 133605898215603)) (node (node (lf 1812127763) (lf 12214796342) (lf 1812127763) (lf 1812127763)) (lf 32439284424723) (lf 52232641470535) (lf 3383707)) (node (node (lf 17044376608787) (lf 15436021862) (lf 17044376608787) (lf 17044376608787)) (lf 103366643826842) (lf 139103053717661) (lf 3440975)) (node (lf 2214846481) (lf 5436416071) (lf 58830516477995) (lf 3359103))) (node (node (node (lf 5033385995) (lf 12215148598) (lf 5033385995) (lf 5033385995)) (lf 3020251149) (lf 132505178579089) (lf 1135041811574325428)) (node (node (lf 7748434236364146507923) (lf 1876035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 119311441764505) (lf 3178785)) (node (lf 85232590957988797898440714) (lf 8389107741) (lf 63229100089443) (lf 3318163)) (node (lf 1417379) (lf 15638012041) (lf 68726792478765) (lf 119856431841296))) (node (node (node (lf 918828892453707914) (lf 16107462768) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899417126) (lf 118211795902611) (lf 14020102025498824900700)) (node (node (lf 30238650327047) (lf 119861129461846) (lf 30238650327047) (lf 30238650327047)) (lf 3691405335) (lf 121510733439179) (lf 3440943)) (node (lf 120409073868939) (lf 581699) (lf 1892455) (lf 3178861)) (node (lf 56628540137479) (lf 1053962173398221003) (lf 9298240007367613317292) (lf 117657945423896))) (node (node (node (lf 13892968607) (lf 128654538260526) (lf 13892968607) (lf 13892968607)) (lf 3288670225) (lf 7852499029) (lf 1056893)) (node (node (lf 100615985488007) (lf 138553095848026) (lf 100615985488007) (lf 100615985488007)) (lf 11511308763640348606488) (lf 68725718491165) (lf 3375425)) (node (lf 990895282651873428) (lf 56630151028807) (lf 66527500755017) (lf 3309941)) (node (lf 335881) (lf 13758980237) (lf 1085497268139327664) (lf 10469531676))))) (node (node (node (node (node (lf 1204359) (lf 15369207836) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 1695823) (lf 1666395641519816786)) (node (node (lf 44533509398537) (lf 102266795671606) (lf 44533509398537) (lf 44533509398537)) (lf 97318524493969) (lf 14832836821) (lf 3187075)) (node (node (lf 7896026205551422750854) (lf 16107044965) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 32439015923739) (lf 14832853149) (lf 3547567)) (node (lf 10551960966121102983190) (lf 98530627489893313900199942) (lf 108807751456828358694338600) (lf 3424633))) (node (node (node (lf 9740205152083657170950) (lf 10604027934) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167038635) (lf 14027448525) (lf 66528306159669)) (node (node (lf 5570453523) (lf 12483076154) (lf 5570453523) (lf 5570453523)) (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 3522833)) (node (node (lf 50029725442067) (lf 138554169589866) (lf 50029725442067) (lf 50029725442067)) (lf 4094124085) (lf 6376087583) (lf 3162451)) (node (lf 10625473221738958618640) (lf 7047159881) (lf 130307900334283) (lf 3506559))) (node (node (node (lf 1400971) (lf 14362001443) (lf 1400971) (lf 1400971)) (lf 7315365933) (lf 8855378520966094717072) (lf 1892535)) (node (node (lf 954862087250813074) (lf 983107) (lf 954862087250813074) (lf 954862087250813074)) (lf 499765) (lf 14564270233) (lf 3227941)) (node (lf 102814874558611) (lf 139100906021037) (lf 1089997568963535010) (lf 3342691)) (node (lf 1482925) (lf 58829174300683) (lf 110016824881924623227781164) (lf 133050571571216))) (node (node (node (lf 11745239175) (lf 16912449571) (lf 11745239175) (lf 11745239175)) (lf 11879702699) (lf 133605361344659) (lf 139104664395965)) (node (node (lf 84023517546404981246148614) (lf 131955757547606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12282388631) (lf 120960977617050) (lf 3277107)) (node (lf 33537319477275) (lf 696397) (lf 1612345848116297798) (lf 3408241)) (node (lf 100616656707719) (lf 1679437) (lf 13577380161132188991568) (lf 128653061865496)))) (node (node (node (node (lf 1335443) (lf 133051376877596) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 1504253957890457670) (lf 16443662563)) (node (node (lf 9731940489) (lf 119858981978166) (lf 9731940489) (lf 9731940489)) (lf 797232803100295312) (lf 14832803989) (lf 3293443)) (node (node (lf 84122707067016) (lf 983141) (lf 84122707067016) (lf 84122707067016)) (lf 1414162721943142426) (lf 121510733389981) (lf 3293509)) (node (lf 10671579287) (lf 113812943986823) (lf 128108608430249) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 131951999451166) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 132505178595529) (lf 68727597867061)) (node (node (lf 14161191059) (lf 131953878499386) (lf 14161191059) (lf 14161191059)) (lf 133603213615283) (lf 972895731106496662) (lf 3522845)) (node (node (lf 32437673615379) (lf 16241328242) (lf 32437673615379) (lf 32437673615379)) (lf 33539064504349) (lf 14832836817) (lf 3473751)) (node (lf 811043) (lf 15638012103) (lf 1062978719843958954) (lf 86871082516496))) (node (node (node (lf 13624500363) (lf 1876003) (lf 13624500363) (lf 13624500363)) (lf 15906218155) (lf 63228026200147) (lf 8121131113)) (node (node (lf 17044108140551) (lf 15369617486) (lf 17044108140551) (lf 17044108140551)) (lf 12148170901) (lf 51133398278219) (lf 3162407)) (node (lf 120409073885339) (lf 851282596235411612) (lf 860261) (lf 3457383)) (node (lf 1368103) (lf 120410416455883) (lf 139104127639757) (lf 86871619387416))) (node (node (node (lf 13892968593) (lf 11677491246) (lf 13892968593) (lf 13892968593)) (lf 3288719405) (lf 1089990970819895442) (lf 139104597278908)) (node (node (lf 87421443301511) (lf 14630559834) (lf 87421443301511) (lf 87421443301511)) (lf 450585) (lf 1810525) (lf 3522871)) (node (lf 103914386186389) (lf 1876169) (lf 15638257863) (lf 3539313)) (node (lf 8486285992611741450374) (lf 5167996941) (lf 132507057856721) (lf 138548666662936)))) (node (node (node (node (lf 2617434119) (lf 10940039198) (lf 2617434119) (lf 2617434119)) (lf 58827831894059) (lf 1712209) (lf 16309313747)) (node (node (lf 936845489248239752) (lf 128655075131446) (lf 936845489248239752) (lf 936845489248239752)) (lf 32439284441139) (lf 48934106587207) (lf 3482023)) (node (node (lf 118757524684936) (lf 128658296356966) (lf 118757524684936) (lf 118757524684936)) (lf 102816351084699) (lf 16980353229) (lf 3244363)) (node (lf 2214846493) (lf 1035941177416278150) (lf 1080992018976014504) (lf 3441021))) (node (node (node (lf 900812294652502150) (lf 11677319203) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 132505178595473) (lf 139104664330421)) (node (node (lf 12013756563) (lf 13825065027) (lf 12013756563) (lf 12013756563)) (lf 6863008549520194945170) (lf 66526426882073) (lf 3473695)) (node (lf 50031738740763) (lf 68723570860061) (lf 1802448) (lf 3490139)) (node (lf 1859747) (lf 14027399305) (lf 68727060930667) (lf 102264245534736))) (node (node (node (lf 112710479126669) (lf 15704342563) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 63228026183699) (lf 68727329366109)) (node (node (lf 30238650327059) (lf 133054732320846) (lf 30238650327059) (lf 30238650327059)) (lf 1098981675319574676) (lf 12765570287955625000986) (lf 3309867)) (node (lf 120407194820747) (lf 4094042145) (lf 1908965) (lf 3359083)) (node (lf 30239724199943) (lf 120410416439435) (lf 139104127393965) (lf 100065759117336))) (node (node (node (lf 11745353863) (lf 11677769774) (lf 11745353863) (lf 11745353863)) (lf 62125695688721) (lf 6241820755) (lf 25636634718)) (node (node (lf 118207768879239) (lf 131956025983066) (lf 118207768879239) (lf 118207768879239)) (lf 991285) (lf 51133398229021) (lf 3506491)) (node (lf 121508719730837) (lf 125358554317000) (lf 1908841) (lf 3473779)) (node (lf 7046766631) (lf 14027432139) (lf 132506990739632) (lf 95667980976156)))) (node (node (node (node (lf 1122439) (lf 10603749406) (lf 1122439) (lf 1122439)) (lf 90068884478223274941366282) (lf 44535523123217) (lf 1099011914909499570)) (node (node (lf 3422740499) (lf 138550679928886) (lf 3422740499) (lf 3422740499)) (lf 63225878470707) (lf 47834326425623) (lf 3522823)) (node (node (lf 17044376608779) (lf 138553901154406) (lf 17044376608779) (lf 17044376608779)) (lf 103366643761306) (lf 139103053652125) (lf 3457359)) (node (lf 18143888220177) (lf 5973286983) (lf 1630362445917470794) (lf 3383707))) (node (node (node (lf 5033517067) (lf 12482723875) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 16174948553) (lf 1990887)) (node (node (lf 86321931657363) (lf 15435874371) (lf 86321931657363) (lf 86321931657363)) (lf 434227) (lf 14564384969) (lf 3244321)) (node (lf 87421711769747) (lf 68723570810909) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 1482915) (lf 1663051) (lf 68727060930637) (lf 15369109520))) (node (node (node (lf 10671497355) (lf 16241279011) (lf 10671497355) (lf 10671497355)) (lf 166029477404714) (lf 133605361361107) (lf 14020102025498824900668)) (node (node (lf 47830836371463) (lf 14362124374) (lf 47830836371463) (lf 47830836371463)) (lf 30239992635415) (lf 121510733439131) (lf 3457327)) (node (lf 6862900449933387776138) (lf 614467) (lf 57731273482311) (lf 3244397)) (node (lf 88858040197222780681601030) (lf 981897982156300426) (lf 1974385) (lf 119856968712216))) (node (node (node (lf 783713206245867654) (lf 131953073193006) (lf 783713206245867654) (lf 783713206245867654)) (lf 7583703081) (lf 14564368595) (lf 8658034801)) (node (node (lf 118208171532423) (lf 15435874405) (lf 118208171532423) (lf 118208171532423)) (lf 1531963) (lf 12839352759550854397980) (lf 3408193)) (node (lf 990895282651873420) (lf 56630687948871) (lf 66527500754985) (lf 3342709)) (node (lf 860201) (lf 14832771277) (lf 1990771) (lf 113260167282716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eca49ac5510b89 0x159a49bc28104ea 0x15a249cc35d06c6 0xdda49dc1a9035e) (w 0x24dc2f6493d8766 0x25063cf8748927f 0x1ac637e879f0d61 0x1bf236ec7890db9)) (q (w 0x11c03f49438f3e 0x1c1634d8704928b 0x1e1a4a3c11b0639 0x252e38089498f12) (w 0x1da63c387890ed1 0x1b62261c4c306ed 0xa042f647878f3e 0x253e2bc8652929b))) (q (q (w 0x254647981371155 0x1a644a9c7a70ced 0x62c4abc6b912ab 0x1a743ce867692b3) (w 0x1e0a4aec78312b7 0x15e44a785671282 0x1bce3cf86f292bf 0x6e4387873d0d95)) (q (w 0x1a5c3a7496186d2 0x253a4b1c56d0e9f 0x250c36c496592ba 0x259e1ea84e28db3) (w 0x1d924b4c3f71279 0x17b43ce896b8f3e 0xdda4b6c5790cee 0x1aea215c42b0862)))) (q (q (q (w 0x1e043af44318d36 0x17160dc85c50d8e 0x972352c73f0d49 0x1e1c3b246bb83b2) (w 0x25c6195881092df 0x20724b9c32b1019 0x194a4bac8190456 0x4dc0c4495d92ba)) (q (w 0x24fe2bc893e92ef 0x424bcc21704bd 0x1b924bdc1b5056a 0xa9c36186e58f1a) (w 0x25ac3a442a78372 0x25f602485b08e93 0x1bf24a3c325128d 0x17242fa497f8de6))) (q (q (w 0x14dc23f89689303 0x260e27484e70a6a 0x1ce44c2c7810e15 0x16aa39cc4ff06d2) (w 0x1ac40c549878b92 0x131c29c498986b6 0x263621985389317 0x6424c7c3490639)) (q (w 0x3cc446499181e6 0x424c9c19101e2 0x265e03889959092 0x266626080f30221) (w 0x1c7a4cdc69d0f21 0x10fc29c499d8eda 0x1c8639f8720933f 0x1a5437549a18dc2))))) (q (q (q (q (w 0x1e4c3ca86fe8d2b 0x148c41249a386b6 0x5240a68010934b 0x1cce3cf8732934f) (w 0x1bd237bc6990ded 0x26ae35989a98f2a 0x229237bc6f70e6d 0x424d3c841134e)) (q (w 0x51c0a5884d909a 0x1e424d3c9a7029e 0x21a400847338e66 0x21064208010935b) (w 0xdda4d7c13f0282 0x145c28989b1885a 0x10524d9c5350a72 0x140c4d849b58726))) (q (q (w 0x1e8e3d186769363 0xddc28b84270a6d 0x26de4d984c7098a 0x26e628b851306ed) (w 0x232a25ec4bd0985 0x2372261c87500fa 0x23224ddc5250a52 0x148c29288e1136e)) (q (w 0x213403988ca937b 0x27062828982937f 0x1e424e1c6970dbd 0x109c1bb49c58f0e) (w 0x20d429588ec938f 0x208429588c89393 0x14b429488229397 0x148c44749cb9396)))) (q (q (q (w 0x148c47849cd911a 0x214400849cf91c2 0x15342a8859e90a3 0x274e34c86ec93a3) (w 0x27562ac855b0cd5 0x141429b84e312d2 0x1cb63c4872c93af 0x1a6c3b749d98d6a)) (q (w 0x274c17049db8bda 0x20f400849d38d72 0x1b7c3b687a4907b 0x277613086df8cee) (w 0x9844efc69b0dc5 0x278e396871c93c3 0x279644682f111d5 0x1e4a4f3c50d06ed))) (q (q (w 0x1a6435c49e98f2a 0x1bc43c786c48d33 0x26dc44f46b98372 0x732378c8931116) (w 0xda2424c8e11092 0x156c33649eb8e12 0x21a40e649ed8ab2 0x1a4c3664869922a)) (q (w 0xf5c27446938372 0x27be07481908d9b 0x54442649f182a2 0x9aa4f9c15902aa) (w 0x54400849f58456 0x8ac2d849f782aa 0x27ee0a9819093f3 0x1cd24fec43f1371)))))) (q (q (q (q (q (w 0x280639589ff8f2a 0x20ca501c6791069 0x1a044754a058d02 0x227c4fe8898940f) (w 0x267435b49fd9126 0x1b7636e86ea9413 0xb4c24781770191 0x206429588728dd7)) (q (w 0x1054024807e9417 0x20a429588e0941b 0x10541fc8376941f 0x284e2138a118a6e) (w 0x23724d2c9a51045 0x26964d2852b0a4e 0x285648d845111e5 0x285e196832b1025))) (q (q (w 0x19dc1ad89430f39 0x20224a1c33d0f3b 0x22c250cc8ab0656 0x221250dc80f0656) (w 0x249a50ec7f7067a 0x23ea50fc80b067a 0x15aa510c8330a4e 0x14b446c4a238af2)) (q (w 0x14ac4754a259066 0x1d242f64a279066 0x243c35c82fc8e93 0x1ae641c801085fb) (w 0x2ac24781710191 0x211642280109073 0x20c4514c53d1059 0x28b616780c89457)))) (q (q (q (w 0x16520f7c1b103dd 0x28be2fc85f7076a 0x22ac41581211011 0x1e9e39f87a69463) (w 0x28ce1d983b90bf5 0x177251ac6970ed5 0x1d5a51bc5590802 0x28ee3c18a398f3e)) (q (w 0x28f619b82170619 0x1d5a3bac7890ee9 0x1dc23abc5e912d6 0xfe41f0479f8f3e) (w 0x23ca51fc4e709da 0x1e42520c88f03b2 0x29162cf8a439472 0x1824330899b0ee1))) (q (q (w 0x266e33a829f066e 0x291e47386411251 0x1e12524c5590bb5 0x25fc185478593d2) (w 0x1b7636e826292ff 0xc74191824d0465 0x1cc03c89f71497 0x29363c6868493ef)) (q (w 0x293e0dc80030d86 0x1eda528c2110432 0x294e450881d00da 0x5644f980650f79) (w 0x295e311883294ab 0x28fa52cc7950ee5 0x9b42fc4a5b88ca 0x297e10b826294bb))))) (q (q (q (q (w 0x1d2a4fbc2b113ed 0xd23a5c7730f2a 0x191447547738776 0xbc44924a61923a) (w 0x295e52b883494c7 0x2996497864111d5 0x2234533c64311d1 0x1924320889a94d3)) (q (w 0x1b641ad4a6994d2 0x1a1400146d984be 0x27a43b346858d0e 0x29ae311860a8d0f) (w 0x1bd436dc7950db5 0xbbc17887ec94db 0x22cc10b888294df 0x29ce178886a94e3))) (q (q (w 0x169253ac15909cd 0x10bc1bb4a439486 0x1a6e34d86f894ef 0x1f7237cc6230cc1) (w 0xbc446c4a7985de 0x29f60ec856c94f7 0x29fe0db85550a8d 0x16ca540c32d0cbd)) (q (w 0x16ca541c04b009a 0x16b2542c0470092 0x25ac38d4a878b92 0x1c0a4b5c5ed0e37) (w 0x188433546978d2e 0x1a5e34b876a8e07 0x16aa544c5c90cd5 0x191c2a34a8b8cd2)))) (q (q (q (w 0x14244f34a8d8c86 0x56c23284ec93cf 0x2a4605a8190951f 0x12ba549c4890c75) (w 0x1c0a25ec4bd01da 0x139a381c6070b6a 0x1db43ad4a9582b6 0x19c416a866a8eb7)) (q (w 0x2a6614f830a952f 0x138a54dc7950eb1 0x11b254ec50908be 0x1a6c1844a9f8906) (w 0x2a8e2c585f49543 0x1d624b7c96f04bd 0x1b6e2d2825f0db6 0x19c23acc1590645))) (q (q (w 0x1e343934aa5891a 0x1c9e1b484590e12 0x26c2553c62311b5 0x14d429c89b18a02) (w 0x2aae21985309553 0x1f435c4aad8a0a 0x1dc42246b980f2 0x130c0a986b910e2)) (q (w 0x13b2557c191008a 0x6cc5254ab187aa 0xeec04b4a4b8646 0x138c0ad846c9567) (w 0x9cc3e24ab589d2 0x96413a8ab790fe 0x2ade49b8ab69573 0x17aa55dc5b70cc5))))))) (q (q (q (q (q (q (w 0x1e243a64abd8b6e 0x1e2628184e88e9b 0xdda55fc50306ed 0x140c2714ac1890e) (w 0x2b161c584149587 0x1652563c1c70525 0x2b262fa85f90412 0xdda565c48906ed)) (q (w 0xd3a566c4bb097e 0x10cc2fc4acf84a2 0x2b4e56684ae95a3 0x181a56ac3f909ba) (w 0x1a7629e869d0ee2 0x167a3b8c501157d 0xf6c27647038e06 0x19d4522866295af))) (q (q (w 0x2b663ad85a2948b 0x17aa4e3c42d138d 0x27143314adb92de 0x19d410b85b704be) (w 0x2b764e1825e938b 0x1b8a56fc4330829 0x148c4ca46e393b6 0x1f4c00849db909a)) (q (w 0x233c29288f08fa7 0xc526870895c3 0xa74527470986d2 0x1d242b44a4d852e) (w 0x18f23a4c57903b2 0x23ea31ec66705aa 0x1d22333c8d90a4a 0x120429a47498cea)))) (q (q (q (w 0x6ee0dd801095c7 0x222a572c43f06ed 0x1f7a573c88f0a4a 0x14d2574c7db0a4a) (w 0x1324575c53907fe 0x2322576c36b06e2 0x2bbe4dd88cb0a46 0x2bc64708529119d)) (q (w 0x2bce42285291329 0x14d257ac2b30645 0x19aa57bc5370766 0x14a43dc4af98912) (w 0x14a44394afb8f76 0x14a446a4afd90e2 0x148c4524aff91ce 0x148c43a4b019146))) (q (q (w 0x148c3ef4b0390e6 0x15542a24b058fba 0x25fe4bf835a8a8b 0x19ba583c3d50829) (w 0xfe42734b098a0a 0x34c0c34b0b89da 0x1e543594b0d8a56 0x2c464ff87a0961f)) (q (w 0x151a589c67709aa 0x1c222a3c6410c8a 0x19aa58ac3c1078a 0x1341f04b1784ae) (w 0x176a58cc4e709c6 0xc1c30645db880a 0x16dc2cf4b1b8b4a 0x1cd65878734963b))))) (q (q (q (q (w 0x108c1b489850e49 0x114c22587088847 0x131c262837688a7 0x9b42bb85fa930b) (w 0x2b9621c8ae4961f 0x2c7e1e1812309b1 0x17ec2fa82530bb5 0x2c8e09081869643)) (q (w 0x2c963d581950f99 0xde04b801f006d 0x1cda3d0c7a10ced 0x173c2d5495592aa) (w 0x1e963d28676964f 0x103c38f876d8eda 0x2ca64ab81868e3f 0x1e9e33b87a70e61))) (q (q (w 0x1e543d04b2b894a 0x19743c9c7930f2b 0x1c463888368965b 0x179c3b5c76d0ed5) (w 0x1cc639f87308edb 0x220a595c0e11655 0x1ea2539c64314e6 0xc3e33b830f0d36)) (q (w 0x2cbe4a787690bcd 0x1fda377c7070ddd 0x105c2f34b31866e 0x2cd620b85389667) (w 0x14d259bc9b90a69 0x9420a4b398962 0x2cf619b830a9677 0x64259fc4331675)))) (q (q (q (w 0x105c29b4b41819a 0x105459d83989687 0x2d1e0708186968b 0x2d2620284010a61) (w 0xda25a5c5790acd 0x1a1c32e470b8e16 0x1e5437a4b4d8bce 0x2b8a3cac30d0deb)) (q (w 0xf445a24ae388fe 0x2d4650e8660969f 0xda2561c3d31585 0x1cf41be870f8e1e) (w 0x7dc2c4437d8ace 0x1cda0fbc5670ada 0x57427647378e7e 0x21ec4b2887e8e7f))) (q (q (w 0x1bd637a830a96a7 0x16b42d5804f07bd 0x2d5e20b853296ab 0x18d45acc5130cd5) (w 0x19dc58884d696b7 0x14dc24385389623 0x2d7e2bb85f696bb 0x24fa5b0c9b90cd5)) (q (w 0xdfc2044b63886a 0xc44126823096cb 0x2d8e20b8b6296cf 0x1512516c0ad1459) (w 0x6d415d4545836e 0x18ee2ad863a8577 0xae22a4c1b70a91 0x6cc11842b9836a)))))) (q (q (q (q (q (w 0x8d60d982348463 0x7c2119c1b30465 0x156c31c41f18362 0xade0da82b68c73) (w 0x164a2ecc5590bb1 0x155c2cb45938aae 0x17762ac85dc8b2f 0x1ae22cac5570b29)) (q (w 0x156c54946b980e6 0x2a360db8a8c9527 0x151a31ec48d0c79 0x6d45b34547836e) (w 0x87e0d5821e96cf 0x16124a7c67f129d 0xd741c445858a9e 0xf361af83cc8713))) (q (q (w 0x8821e5c35f0795 0x153c2c342218356 0x16262a785888b0f 0x18c2319c5530c65) (w 0x6b415446318aa6 0xa960d682a48553 0x171a0efc1a903bd 0x15442e145c78aa2)) (q (w 0x11661b084588b87 0x78210ec1ab0439 0xd741c341e18352 0x14fe0d7853e870f) (w 0x257a2a0c1af0a81 0x6b4153495f8cfe 0xbf643182fc854f 0x2c52528c1ab14a1)))) (q (q (q (w 0xd842294b1586be 0x284e1b58a1288a7 0x27da4a1c67d1285 0x1a3c00149f7801e) (w 0x1a4634880028d1f 0xa344c6890005 0x1a34001468b8d16 0x7634f801c8007)) (q (w 0x6e2346c6c30371 0x1b1c0dc469f8d8a 0x1b1636481b88d87 0xda20dcc6cb0371) (w 0x1ea433b43698e1a 0x1a9e38386a68cef 0x72357c7070d5d 0x1e343a0401d8e0e))) (q (q (w 0x1b263c686ce8d8f 0x1a22365c78d0da5 0x1e3c34f46898f1e 0x1a2e3c0868a8d3f) (w 0x1c2a361c7810d85 0x1d8c3a146cf8f02 0x1c1e3b187528da7 0x1b12001c7630005)) (q (w 0x1d8c1b446c58ec6 0x1a8639e86a086d3 0x1ca2351c73d0d45 0x1cf4347470b8e7a) (w 0x1c3639e870e8d1f 0x1a42360c6fb0d81 0x6c400846918df6 0x6fe0df80108363))))) (q (q (q (q (w 0x420dbc1b70021 0x6d400841b38366 0x6f60de8010836b 0x4237dc8170021) (w 0x2184008470f90aa 0x1cf642e80108e53 0x423a0c7f50021 0x2164008474390ca)) (q (w 0x463d880108ea7 0x732004c0090399 0x3c0e6400d801a 0x7361b1853e801f) (w 0x73229fc3630a81 0x153429f41cd8a9a 0x15062aa85488a7f 0x2d1a2a4c55b0c79))) (q (q (w 0x19fc49f463d8a56 0x1e062958b2a8ec7 0x27da3c6c3731425 0x12cc386478f80fa) (w 0x10ec3b147a9896a 0xde420a47b1882e 0x205e34088828feb 0x17ea42ac3c316c9)) (q (w 0x292412981c10b2a 0x2cf242ecac910b3 0xd4c32f4861825a 0x28d44f485e910cb) (w 0x6d249fc7a50f42 0x25824fbc00d0012 0x9b41ad4a138746 0x1e163c2894e9657)))) (q (q (q (w 0x2cf62be857f12c1 0x1ba25a3c0210209 0x2cc43304b658e16 0x2da602582329663) (w 0x292a5b5c24d06a1 0x1bf25b6c00b0172 0x251c26b4b6f92b6 0x1e444ff89478cc2)) (q (w 0x17aa5b8c95b0f42 0x1a3c3744b738ed6 0x2dde1e78b4496eb 0x2b225bcc1230c79) (w 0x28240c44b7b8ba6 0x102a5bec40f1413 0x2dfe1e187a5133a 0x10545c0c04907c5))) (q (q (w 0x17ec1298a489707 0x95c2ec4b858bea 0x2d665ac866f170f 0x1a4a49bc9370bd5) (w 0xdec3844b898676 0x1040bd4b8b8702 0x105c2054b8d8282 0x13e458f4b8f8a6e)) (q (w 0x2a416980c69723 0x5fe0c8817b02fe 0x2e4e28c843b0a6d 0xa9a5cac0470465) (w 0xdec2294b9783f2 0x2826504840a9733 0x28225cdc00702c5 0x84c4b04a098842)))))))) (q (q (q (q (q (q (q (w 0x2e7e4aa84d8973b 0x138a5b9c5b716e5 0x10cc29b4ba187ee 0x1d9c4f486609747) (w 0x16d45aa8b63143a 0x15e45a685b710fa 0x140428a84ef10fe 0x144c44288810c46)) (q (w 0x29fc43d887906ee 0x10323b3c41714e6 0x115c58a4b638706 0x2e9e3c98660974b) (w 0x21c42928ba9943a 0x145427787670866 0x220c311850110ea 0x144c4428a731102))) (q (q (w 0xdda3b3c87906ee 0x135a5d5c87916ba 0x1d9c5d54bad8e66 0x14542778ba88ecf) (w 0x29cc44088830c46 0x21e41bb8513110a 0x2eac3228b029757 0x21e41bb85010ece)) (q (w 0x2c0e2da85f88ecf 0xcdc0968bad0cc1 0x218430284d69757 0xa543054bad8cc2) (w 0x2dc63d08b7114b2 0x19825d7c4830cdd 0x188c27c833d1346 0x2ec61a4866e9347)))) (q (q (q (w 0x16cc5d9c24f0bb9 0x14d25dbc5ab176b 0x16d42f347678ece 0x2eee01181b09773) (w 0x220a5dec64710d5 0x1d9c26287d505f6 0x2c523b3c87906ee 0x2f061c08bbf86f6)) (q (w 0x2d525e1c2fb0fa9 0x1d6c3974bc58b92 0xdfc29e84a10b3e 0x2c72397c4510786) (w 0x188c29e894f1476 0x2f1e01a81149477 0x2eaa4abc9570311 0x16fc4b04bab89f2))) (q (q (w 0x34c4ac4bc98b82 0xefc08d84e89797 0x2ede1ea8bb6979b 0x2eb25e7c32d0f39) (w 0x17b25d6c4f9025a 0x135a34bc35b0d2e 0x19c25e8c12309f2 0xb5431d4bd385aa)) (q (w 0x2f56575876685ab 0x2f5e08d82950639 0x2f660c8810b02f5 0x172c2fa857712b9) (w 0xb74305495d8c46 0x21ac39687750946 0x188c5a986470f46 0x2f761e18b1297b7))))) (q (q (q (q (w 0x257429b887d09de 0x1d9c2288bdb0872 0x2f6e4418a731102 0x1f545efc2f310d5) (w 0x21cc5f0c4c10c92 0x21c444184b117b6 0x19ac16a867097b7 0x145c29b840105ab)) (q (w 0xdc45398bdb110a 0x2f6e5ea88750ece 0x16125f1c3f90b55 0x14f42cf458583fe) (w 0x147c1bb4be58786 0x147e338851d8a3a 0x2be25f3c6930ec1 0x2fa616a8af9890e))) (q (q (w 0x2fae2c181f90bd9 0x170a5f6c5b70cb9 0xed42fb45c38ebe 0xe042074bef8bf2) (w 0x2fce2a185aa97e3 0x2ef25fac63f1101 0x2ef630584a305ba 0x194a5fbc3fb07c1)) (q (w 0xb7415245858b0a 0x17ac120865e97f3 0x182415f81b90b82 0x16043868745039a) (w 0x1dd43118beb0ca6 0x1e844f487a31292 0x16645fa87a5146a 0x21ec41b886f10ee)))) (q (q (q (w 0x181c053845897eb 0xf4c2d54bfb8c12 0xfac2cf4bfd8b96 0x1a4c3aa43eb87ea) (w 0x2fb63118bec97ff 0x8ca600c1590321 0x77a601c323068e 0xb3415c4c058d92)) (q (w 0xc8c604c31f180f 0xecc1dc89809817 0x303e0a5831e981b 0x2e42364c11845e) (w 0xf4c5618c1389d2 0x2f0a60ac3710a06 0x2b945e1c531098e 0x30661b68c1790f2))) (q (q (w 0x2fd422085bf126d 0x1f544c28b570a62 0x1e9451a887905f6 0x1e8c4a48623129e) (w 0x220c3b38c1910fe 0x188c5a98bbd089a 0x30643d187750e5a 0x24de44188730ece)) (q (w 0x1a4c2df83350cbd 0xa6c3a287470f52 0x125c303860b039a 0x2d5c2048beb06fe) (w 0x20dc43788770962 0x28d449b83358c46 0x1e943ba89e90e42 0x21fc3d187a112a6)))))) (q (q (q (q (q (w 0x21cc27183bf1832 0x125e3b385991106 0x141c3fb8337174d 0x24de441862309de) (w 0x2e9e1b68c171105 0xcd45decbbd16a5 0x1dd44f48721146a 0x1e844a987a50e5a)) (q (w 0xefc5d3887f0f46 0x112423680b909d2 0x1d9c1b68937092e 0x22043118873182a) (w 0xcd62cc8883110a 0x10e45ea84b112b9 0x2f6a24bc7671106 0x2b9429b4937880e))) (q (q (w 0x24de57b893692bb 0x182c26b83030cc1 0x1e843ba89ff13d2 0x114449b84ef0f46) (w 0x188c439833510ea 0xcd644188851102 0x24de43c837112b9 0x2f5649b8ba70ecd)) (q (w 0x2f5443f85b71501 0x27a444188810c46 0x2cc2540c87d0f42 0x188c54084ef0a0e) (w 0x1e844f488831102 0x2f742778b8e9503 0x2a0443a84510786 0xcd443e89530e42)))) (q (q (q (w 0xcd6442888110e6 0x21b2540c3b91709 0x2f2219aca73066a 0x1984317862d05f2) (w 0x125c440486d8cc6 0x24de49b8766892f 0x140c43a845117b9 0x125c43e893709de)) (q (w 0x125e44088730ece 0x24de27785071751 0x220c4408623174e 0x2dc2598c885092e) (w 0x21d42288ba709de 0x220431188731662 0x221419a84971106 0x13bc2838b50892f))) (q (q (w 0x2d461bf84a09663 0x2ad224bca73092d 0xdc4281853707ee 0xcd42038bdb0ece) (w 0x27a45988bc2956b 0x2cc644286230f42 0x2ef25b6c0bb16d9 0x6e45e487a9089a)) (q (w 0x1fdc123833f0b7e 0x13bc28386610cba 0x2cc420b8beb15ee 0x21cc41b886f10ee) (w 0x1e8c3ba872d10fe 0x1e9451a87a113d2 0xe6c44288810c46 0x2bdc2778946867f))))) (q (q (q (q (w 0x21d4228860b052a 0xcd44398ab5067e 0x27a44ff87a30eea 0x220431184970f42) (w 0xcd65398883110a 0xcfe20c85bf0bcd 0x125e4ae84bb0a69 0x220c19a8be10a69)) (q (w 0x2204311893710df 0x267a49bc883110a 0x101c4a3cbdb097e 0x29fc5aa4ab5866a) (w 0x28742da85190c8a 0x2fb4330865d10fa 0x2ad443f87a113d2 0x188c49b886f09de))) (q (q (w 0x221444184071102 0xcd619a8641066a 0x21be1b5858b1709 0x1d9c200837105a9) (w 0x2c5249bcaf70a6e 0x128c25384b30702 0x49c40c8191019a 0x135c26a811b0246)) (q (w 0x1e8c3d0872d13fe 0x220c41b887708a2 0x2ee45aa41278736 0x1e945bf8a3510fa) (w 0x21ec53f84170af2 0x251c322853910fe 0x21d40938873097e 0x145c28d85050fee)))) (q (q (q (w 0x21e449b84ef1372 0x220c4408335080e 0xcd61f084e8824f 0x2c64236800b0172) (w 0x20de1928b088fef 0x49a43bc4211299 0x2a4064412794e6 0xdda064c1170232)) (q (w 0x2eca285c50f0a16 0x143e2d585b3080a 0x87e36186d5043d 0x13a422483bf0e05) (w 0x172c2d5470389ce 0x121c1ff893c90f7 0x21fe60984e290fb 0xd6a49bc14909cd))) (q (q (w 0xf4c593493d865a 0x17441a38670928f 0xc7c05b82b8929b 0x1b2c10e4a1d8636) (w 0x1dd43034ab58d1a 0x25a429b4b718f46 0xdc43b34b8f90fe 0x2b944c04ba786da)) (q (w 0x2e962278ba49753 0x1e9c5a8c45116a1 0x10141fd84e29767 0x2ef61ff83769773) (w 0x1fd25e1c5d50cd9 0xcdc5d647f5877e 0x143c1b8887e975b 0x11fc43f4bd5976e))))))) (q (q (q (q (q (q (w 0x172c1bb4bdb92ce 0x10541d68b4497c3 0x304e23f896697eb 0x8c260bc3cf10fd) (w 0x120c4b34c19849e 0xf545ea4967891a 0x306e28584e897ab 0x30761bb85cf05a9)) (q (w 0x307e1ec80470b65 0x1052609c4871825 0xf4443d4c21871a 0x9ec13f869290f7) (w 0x3096070818a9847 0x1df6386877d0c61 0x13b2613c3f91581 0x17d2614c46702b6))) (q (q (w 0xf4420a4c2b87f6 0x29de2148a76985b 0xdda5a7c36b169d 0x30be2e48c0d15f2) (w 0x21625c0cb811369 0xb3415b485987f6 0x30ae6158b849863 0xc8a42cc8591591)) (q (w 0xc4c2734c33856a 0x30de37382a4986b 0x159a61cc2950c19 0x174c16a4c3b874a) (w 0x10045c34c3d86e2 0x17625c3c66f0cd6 0x11442514c3f86e2 0x310e22884a09883)))) (q (q (q (w 0x2f2e4398bcb1031 0x2f2a5a9c62316a5 0x1f5403688190336 0x14e45c98985159a) (w 0x49c4388ba7138e 0x271c29b481990f2 0x21e40938871174e 0x311e07c8190988b)) (q (w 0x2f2c35c813f17be 0x2b344c287d51106 0x271c62285190a72 0x21e40938871174e) (w 0x14e44c287d5034a 0x49c4388ba7138e 0x146440c87b310f2 0x1e9c62146b9988a))) (q (q (w 0x220c5648b528f4f 0x21c45d389c70726 0xe4e2588879024e 0xde41c987a710e5) (w 0x14841b5878d080a 0x271c29c85370962 0x21e40938871174e 0xe4e35c888510ea)) (q (w 0x1ae62ff8a7f0b55 0x220a3c6c6f70619 0x271c28187671662 0x21e40938871174e) (w 0x2e9c4e385370726 0xe4e43c812710e2 0x22023b3c503182d 0x14da1c9c39314e6))))) (q (q (q (q (w 0x271c1c987a79372 0x49c4388879174e 0x20664dc8c1c8f67 0xefc62284ef1625) (w 0xeb4439841508a2 0x2e9c4e38819097e 0xe4c43c812710e2 0xeb45c148839102)) (q (w 0x220c3d9836b110b 0x49c4388ba7138e 0x2e0a3d9c87510f2 0x21d61b583ad181a) (w 0x2e9c4e387b30a71 0x29cc43c812710e2 0x220e28285368f67 0x2e9c4e383930f66))) (q (q (w 0x205c093887110f2 0xe4e129866c824f 0x18b6317862d1791 0xc7a317c12d09ad) (w 0x4fc41e47b38452 0x21c6195879c902f 0xc8a539c2fb1139 0x150c2d94b138456)) (q (w 0x2d4e19e889e9663 0x2f225d3c3370cc5 0x205a2c1c5810b06 0x68c3fc48178282) (w 0x2f7e11783229797 0x305e19c82c90cc1 0x307613782710d19 0x311609881350d1d)))) (q (q (q (w 0x312628c851506ed 0x6e2625c3f30b8d 0x13b2626c26f04e2 0xb341914c4f82b2) (w 0x3441e4c51863e 0x1fe2629c893001e 0x315628c851716a6 0x9aa629c00918a5)) (q (w 0x8ac18f45718ae2 0x316623f846a98af 0x2f6a62dc2cd0cdd 0x121c55f4bdb87aa) (w 0x13a405c84e2957f 0x13b411583e098bb 0x192a62fc3231616 0x20f2630c5450c3e))) (q (q (w 0xf7a631c15502a2 0x31962d985ad07f6 0x14da629c89318a5 0xad418e4c67886a) (w 0x31ae5c9898498d3 0x31b61a4814702f9 0x2ed2102c20503e1 0x9aa5dacbf30a86)) (q (w 0x2dc18d4c6f83ca 0x9442fc4c71863e 0x5f412a805a98e7 0x149c0c4425582f6) (w 0x120c31d4c758246 0x279c2734c778c22 0x31ee217841498f3 0xae23a5c74b0c0d)))))) (q (q (q (q (q (w 0x16d42f54c7d85a2 0x320601081b498ff 0xa145174c838166 0x96c2d04c858382) (w 0x1d3c3ad85e90ad2 0x97a643c675146a 0x1b8c1304c8993be 0x2af410b896e8dc7)) (q (w 0x322e643879892df 0x6d2646c2cd06a1 0x12045de4c8f8166 0x27ea5dec4ed09d2) (w 0x8ec52749fb81f6 0x324e1148c0a9923 0xd6a536ca6d0619 0x177264ac32b0346))) (q (q (w 0x30642d54c97880a 0x3ec0c84c198b66 0x1f7407d87d29933 0x32761ea85b29937) (w 0x327e0ed81d3149d 0x1eda650c53d0c0d 0x16d42d84ca384ee 0x182a653c3bf194b)) (q (w 0x9dc3a44ca994b2 0x32ae4ef825c8e93 0x32b61b1854d149d 0x24f2657c2570bb9) (w 0x3e44ca4cb184e6 0x300c18e4cb381fa 0x32d620b85ea9807 0x32de236848109d1)))) (q (q (q (w 0x2c0824cb98e7e 0xbec3ee4cbb800a 0x14245d78c78997b 0xcc4184450986da) (w 0x14544e34297852e 0x642198c5350a72 0xbc447d4baf8156 0x27364e68523197f)) (q (w 0x9843c386fd1929 0x27cc1748b01039e 0x26fc62380f9016e 0x26ec4d2867500f2) (w 0x3e44ed4b0195de 0x2c02660c9a501fa 0x26fc09f880304e6 0x2734660819100f2))) (q (q (w 0x26ec4d2806d0f7a 0x23f24dfc52315de 0xe344dc49cd8c46 0x330619e86629603) (w 0x2f862fc8a3317c1 0xaea661c3af0731 0xeb41cc4cc5859a 0x269403989be998f)) (q (w 0x148c26149bf95de 0x130e4df89a51376 0x16ca4dfc53d0c11 0x1032664c5ad07f6) (w 0x10842f64ccb86fe 0x1b7e36f8262999b 0x1e22667c0e10945 0x50c0c8478987a6))))) (q (q (q (q (w 0x334e2e685ac99a3 0x103a66ac67b0bcd 0x235448c8cd786fe 0x16b4657831e99b3) (w 0x2a8433b4caf9992 0x1b5a66dc32d1543 0x1ca266ec21d0d1e 0x337e486800d0012)) (q (w 0x2262670c15313dd 0x338e20b84210bf2 0x240d981b104d5 0x1145dd4ce5801a) (w 0x55418f4bbb84d6 0x33a66388bba99cf 0xc7a672c00f19c9 0x12042374ce999d2))) (q (q (w 0x3437d4ceb89be 0x20a400788290012 0x19b4246863a99db 0x2922677c671091b) (w 0x33c62fb85fb0802 0x11b2679c0bb09d9 0x2a346324cf58c86 0x1744246894c99ef)) (q (w 0xd1c50e448d868e 0x11ae240846a929b 0x3212552caa50c75 0x17442d64c858baa) (w 0x2a9431c45d1844a 0x7242e68a2e8c73 0x33e657285fa954b 0x102267dc5c90bed)))) (q (q (q (w 0xf0c2054cfd8786 0x340609f8c9899ff 0x4264cc1511931 0x340e03b806b00e2) (w 0x1f1a682caa711ad 0xc7a683c7cb0c46 0x1482684c155008e 0xc72685c53515d6)) (q (w 0xdfc4454c839906 0x343e29e88949a1b 0x114a641cd091905 0x1762229c3c50782) (w 0xd0c18d4d09880a 0x344e1158c649a23 0x318268ac22b0b65 0x100c29b4c618c7e))) (q (q (w 0x28fa68bc17b04aa 0x148268cc00b1522 0x2bdc68dc36b06da 0x347e2db882c9a3b) (w 0x34263368d090cdd 0x33c259cc4ef1671 0x6ca690c26b0456 0x6c2691c22900ce)) (q (w 0x348c135806700c2 0x13e44c188249a47 0x1bea692c82909de 0x34a60338d2780c2) (w 0x34ae21d844106ed 0x284a696c22519a5 0x9040fc82c707e2 0x17a432f865d0bce))))))))) (q (q (q (q (q (q (q (q (w 0x540134a138cf6 0x1a840dc40158752 0x224045823d002a 0x18c03486fa802b) (w 0xea62bc85e8804f 0xc408846a184ea 0x12844f184089a5f 0xafc04f8bf893c7)) (q (w 0xdb4572886e97f3 0x17245e98a889a63 0x34ce4dc867097a7 0x57a5bfc52516fd) (w 0x2b942984d35809a 0x34e62e4866c9a6f 0x20aa69dc3c31049 0xf0c26c4d3d9456))) (q (q (w 0x350622183769a7f 0x159a6a1c14f09cd 0x16dc3b6474b8e96 0xee42cb476d8cf6) (w 0x351e10b85a09a8b 0x1e926a4c9a104c1 0x2e7a4b1c53d12c6 0x19243ee4b9f825a)) (q (w 0x12dc3eb4d4b8fae 0x1ac2234d4d913a 0xed42cb4d4f80fa 0x1f4c25b87428b2f) (w 0x72412b8a2e9aa3 0xdb41b884469aa7 0x355e1e189269aab 0x19ca6acc04704d5)))) (q (q (q (w 0x356e1b885130bb2 0x267a6aec22d12f9 0xc8a6afc36b130a 0x1726b0c2b104d2) (w 0x141c4c140438086 0x359656685389ac7 0xdda6b3c0c30231 0x12fc55f4d698c6e)) (q (w 0x3a4077883c9ad7 0x2a362aa8a8c9adb 0x130a2a3c5550a8d 0x2e467544c38926) (w 0x176e2ac85da99d7 0x9a659c1011965 0x3c46b6402780da 0x24f633e893c9adb))) (q (q (w 0x27da55ec67b1579 0x19e437c49f7801e 0x2aee33d8aba8df3 0x3102667c52b199d) (w 0x7246424c418a46 0x2c7e2928b1e990b 0x2f4242ac52510a9 0x14b40c44bd18a4e)) (q (w 0x2e462928b909adf 0x2d424bbc52712ed 0xecc43a4b518a4a 0x30962958c2490eb) (w 0x1232656c1af1959 0x19fc350448d838e 0x1df62a9877c8d43 0x33725d9c5251765))))) (q (q (q (q (w 0xdd42844cdd8356 0x2a960e08aa48a13 0x259268cc1531a31 0x19ec5a649658cfe) (w 0x2fc62948bf0969b 0x268a5bbc36b16ed 0x14b450449a38cf2 0x2fae33f8bea9413)) (q (w 0x160a5e4c5511791 0x19f460b45838a9e 0x18b62a8862c982f 0x2cf264fc1a9193d) (w 0x14a44f14b3d8a9e 0x35c6296871e93c7 0xcfa49fc679127d 0x148c621433f8cf6))) (q (q (w 0x2fb633f8bec9887 0x324a658c67d1961 0x14945ee4c938016 0x2f3e33e8bce97bb) (w 0x1cba66dc67d19b5 0x19ec4b7472f8a52 0x35ce12785d892df 0x35d62b9861914fd)) (q (w 0x35de02684e107c5 0x35e6002800702bd 0x2e6a6bdc53d0ad1 0x6c0ef4b9b800a) (w 0x35fe1b58a489afb 0xf7a2b5c37f0ad5 0x15642fb4d8187ee 0xdfc48f4d838aae)))) (q (q (q (w 0x191c0f74d8591b6 0x78c5174d878386 0x190c6624d8983d6 0x3316003802105d2) (w 0x311a6bfcd7f0b29 0x111c2984d8b827e 0x36361b683710902 0x8c26c7c0f10321)) (q (w 0x8c62d685ab009e 0x161a6c8c6d103bd 0x1d437d458797fe 0xcdc37c4bff80f6) (w 0x16b466485dc9b27 0x246c2bc892e9b2b 0x245c2bc89249b2f 0x3400787429b33))) (q (q (w 0x23b26cdc9110012 0x16926cec8e90c46 0xdb41cb4d9f8786 0x368e1158ce89b43) (w 0x9aa6d2c0b102c1 0x1ccc3304da7844a 0x2c418e4da997a2 0x36b622886069b57)) (q (w 0x2f0e2ea86391785 0x2b326d7c5050ce1 0x188c48a4db18a32 0x337a6d9c911121a) (w 0x3c3a189ad0c46 0x36d66d98009001a 0x24006800f036d 0xaac4fb4db78aaa)))))) (q (q (q (q (q (w 0x36ee00781b09b73 0x36f649686231251 0x36fe40884f911f5 0x27e26e0c23b1569) (w 0x188c44e4c7f98fe 0x371652b88309b87 0x56c54a80bb0639 0xc7c02681609b8f)) (q (w 0x34c6204dc998e2 0x35366a6888c9b97 0x33ce0ad8cf30639 0x47608f811d0d21) (w 0x371208fc33d1575 0xf6c39f4dc58c86 0x2aec3438abc8e7f 0xc7c1a28db88d0f))) (q (q (w 0xacc18d4dcd8646 0xc660a383189b9f 0x1bea6e8c64714fd 0x11437d4dd380ce) (w 0x375e01086fa9bab 0x18ea6ecc4b71881 0x30fe6848cef187e 0x33ba6eac0211ba9)) (q (w 0x1eba6edcc3f04a6 0x1a7c6c84ddd84ee 0x35fe6bf8cf09bbf 0x1be26f0c3bf09d9) (w 0x2eea3c9c6790f26 0xdfc4104de382b6 0x160c25a86529bcb 0x197a6f3c6791792)))) (q (q (q (w 0x19ec31185791916 0xd0c18e4c8b8b6e 0x834536825e9bd3 0x4b44e287e70b62) (w 0x326413b87d9066e 0x1b43f487d30f56 0x1f8c59d8ac900e6 0x1f3c03e87d5136a)) (q (w 0x101428c87cd0a4e 0x2c1425f8acd184e 0x13bc3f187df15d2 0x7644f049b58a5e) (w 0x9dc2f487d70ede 0x1eac2bc85b7188e 0x1b43ea87e90fa6 0x2c8427083d700f2))) (q (q (w 0x1f8c3f28bf500fa 0x14ac3e786790caa 0x14a43ed8b070fce 0x19e466049c58fba) (w 0x1b43d549e18b6e 0x19e419e835b0346 0x27843cd870504ea 0x19143ee49e189de)) (q (w 0x1f43ea4a6d8a56 0x1f5653687cf13c2 0x145458289c71701 0x1f543e685070a32) (w 0x2c123eac7e30fce 0x27863f189b10c8a 0x34c43f487d50fd9 0xddc3f7838d160e))))) (q (q (q (q (w 0x2c1428085030a0a 0x1f563f189e10c8a 0xeb41dc89c50fd9 0x14041bb87d50a72) (w 0x14143f785030fc6 0x83452186f8938b 0x1f6418e8323064a 0x352c3f686231336)) (q (w 0x13841eb8021191e 0x13bc20a83bf15aa 0x14143f785070f9a 0x19043f5853d0926) (w 0x2c1c3f387d50fca 0x14041bb89c50716 0x14e24cdc5030fc6 0x26ca4dac99b136a))) (q (q (w 0x26d43f789b9097e 0x266e3f1899b160a 0x68c19e82810d2d 0x1f343f685790cea) (w 0x1fa428a87ab0fde 0x10cc4e384351372 0x1f944cd8417085a 0x13b234bc7e30faa)) (q (w 0x266e0ab87d58092 0x1f8c56980ff1936 0x12b40c849b58fba 0x14b43e789b509be) (w 0x140c28083770756 0x14a43ee8ae90fc6 0x2b3429c86970fb6 0x2ba429485030fba)))) (q (q (q (w 0x1a5e3f186970fb6 0x26d624980ff1935 0x271607c80fd0fa5 0x1f8c006800f0fa5) (w 0x19ba4f0c7e30012 0x243a94a43962e 0x29b6482800f001a 0x6ca569c22318e1)) (q (w 0x211256ac00f0012 0x233c007800d0012 0x23440ec888a960b 0x2e060908802962f) (w 0x23ca64dc18912ee 0x4dc5c04d4b8a7a 0x38406887dc9703 0x4b409b87f09bd7))) (q (q (w 0x1f5c069888c9bdb 0x33fc4454def9bd6 0x340084cff912e 0x3c004870e9be3) (w 0x337a6f9c901001a 0x26842054cdf801e 0x32ac33b49a184be 0x22740ec891c9957)) (q (w 0x37de21b85fa9beb 0x1e925bec52d16f9 0xdfc5be4df98cf6 0x37ee13a835a96fb) (w 0x6e214ec29d05c1 0x37f62a981f50592 0x37fe07680f70365 0x2461db80910069))))))) (q (q (q (q (q (q (w 0x102c1bf83c3122d 0x76448b4e01881a 0x380e1308979112e 0x381634186811255) (w 0x2612703c5b71a8d 0x23844008e098a32 0x66c4154e0b8982 0x19f46d44e0d8fca)) (q (w 0x13626d4c33d09f2 0x19f4331478d8f1a 0xddc1d685389c1f 0x38464708ae515be) (w 0x2e22709ccb30321 0x320c0c84b898672 0x272a70ac1431907 0x14ca70bc9a517aa))) (q (q (w 0xf6c2d94e198962 0x3876156831c9c37 0x197a70fc1471329 0x27ba327c5e90c9e) (w 0x11dc3934e21827e 0x35f42b444cd899a 0x250436485791696 0x1d6c2d047278d1a)) (q (w 0x388e1ea8c5c9afb 0x1a12712c0771329 0x1b0c2e14e278266 0x38a64c285388b87) (w 0x3842715c4450bf1 0x38462198b4506da 0x38b64e583d51349 0x31ac717c4350a71)))) (q (q (q (w 0x14d428a8d2a98d7 0x2614719c5391c63 0x1eec4008e359726 0x1f74470819d032e) (w 0x38844004e378336 0x26540d281a30fba 0x1ac03b80710f76 0x1c467089949c73)) (q (w 0x166c26c4e3b80ee 0x109c5bb4e3d8cc6 0x1d9e1b887669c7f 0x1a124ddce3b1375) (w 0x109c4c24e3b81ba 0x33ee2c68cfa9c83 0x17ea721cd6f1191 0x2b921dec3bd076e))) (q (q (w 0x261429a4e458c6a 0x39265f789e69c8f 0x2612102c0230409 0x271c2984e4b8802) (w 0x393e23c86329c9b 0x265a728c5051349 0x6424cbc19101d2 0x1ac3dd4e538236)) (q (w 0x1c409f89949cab 0x38924cbc077132e 0x5f272bc191027e 0x265472b813f0152) (w 0x60272bc07700e2 0x13146954e598916 0x1bd272dc5350a6e 0xccc3464e5d853e))))) (q (q (q (q (w 0x397e13a8bce8667 0x15a42b683a10b11 0x2d745f085389cc3 0x9cc47387bb088a) (w 0x2f86470826d04ea 0x28cc731c40506ed 0x257429c8e658bf2 0x1eec733c44516ba)) (q (w 0x2b942808aee9cd3 0x14d429c88e1131a 0x389e0978e269cd7 0x2b444734e6d8d1a) (w 0x38ea568c5b50b6e 0x85c5504e3b81ae 0x39be29f856c9543 0x393e3048e4f0c19))) (q (q (w 0x1a4c363877f039a 0x17242fc4e718d1a 0x239c3dd84451ce7 0x39d6136827504e6) (w 0x2bba73bc4450a6d 0x37bc4114ba39746 0x39962438e649cf3 0x14dc29a8e4b17d1)) (q (w 0x10cc2fd4e4b8a0a 0x237428d89829cf7 0x46c09081371002 0x357c59b4e7d91c2) (w 0x3a0632189e49cff 0xc226a0c43d1a81 0x14f43064e83842e 0x356411a826a9d0b)))) (q (q (q (w 0x2a8a743c1e3046b 0x191c4f244438886 0x2f9e5f385c69d13 0x171a745c3ed0b8d) (w 0x169434983ed0ec2 0x25b44714d479a8e 0x110c28f4e8d91d6 0x147e4ef89788887)) (q (w 0x14f43d08a9b0b49 0x3a463aa8e609d1f 0x197c1fa82430b85 0x190c4748d9d0f26) (w 0x256c3c882f705f2 0x211c46f85df179e 0x228c476832d0cfa 0x2592749c59913ca))) (q (q (w 0x23a46ce87931672 0xcb474988e70c86 0x238c4f288a311da 0x6e459e837c9d27) (w 0x2b442de84771192 0x14f432f83eb0c0e 0x3a044748d9d0f26 0x29643a682f705f2)) (q (w 0x1e8c13687911536 0x23945e7895b0f42 0x237c45c88e31d26 0x23b4196867d108e) (w 0x279432388eb1146 0x269403e8aee86fb 0x30544c28e6a9d27 0x238417d87dd1d26)))))) (q (q (q (q (q (w 0x39ae4f2864311d6 0x252437c8b39129d 0x2ce637f870113d2 0x24f472ac2811ca9) (w 0x39ac4738e171672 0x190c4748d9d14fe 0x23ac45188ed065a 0x385e471837d13ca)) (q (w 0x13342b3839f0ca5 0xa6c1f585bd167a 0x1be432f8477014e 0x27a44a48ca1137e) (w 0x1c044a08a390f3e 0x133629e86fd0dfe 0x2aac1df84ef1489 0x38fc56889851c22))) (q (q (w 0x26ec4e5470191c2 0x1f7474987011192 0x133449e826d05f6 0x190c4748d9d0a7a) (w 0x19f442388df1172 0x23ac45188ed065a 0x2394471837d13ca 0x9ec39347019c2e)) (q (w 0xbdc49e82f90f22 0x367429e84cd0cbe 0x239c2db864311d2 0x238c70b88e50e02) (w 0xb6442388df1172 0x228c476832d0cfa 0x21cc1be89e511d6 0x14da380c9e50c8e)))) (q (q (q (w 0x92c55247278a0e 0x24f24ddc2310b5a 0x197c3cd870517c2 0xcb433e89bb0b6a) (w 0x26ee53f82591146 0x239c13a8b391279 0x23b419688e31376 0x367447487011146)) (q (w 0x279432388eb1d02 0x239c1368e689377 0x1334645893d1962 0x238446f88b90a7a) (w 0x1336196867d108e 0x1334522c64711c5 0x23a46ce89bb11ca 0x23ac380837d1d02))) (q (q (w 0xdf64f288a311da 0x384a266c9850a61 0x1c064f2811b00e2 0x26ee2e485cf088d) (w 0x26dc29b8af71c6a 0x20043ee851b0ce2 0xd6c192832b05f6 0x255a552c68111c2)) (q (w 0x237409b88eb0d02 0x26dc7214ad19146 0x2ce647082fb0fba 0x3574219843907bd) (w 0x2cf62e485f90b56 0x2cf45f0ce5511cd 0x256c37e8aa504da 0x23ac3408ad11046))))) (q (q (q (q (w 0x27941be8a8d1146 0x1a0473e8956967b 0x322e47588a306fa 0x208c5f08c2f0a69) (w 0x256c37e8aa51916 0x2a3459e8505128e 0xdf4475868111c2 0x1f7259ec8a313ca)) (q (w 0x21c417d8801132e 0x146c72b48718d02 0x265e192832b1002 0x73c464838312c5) (w 0x1a34135868500fa 0x83410d82130546 0xc3418582f905ee 0x26a4438826d132e))) (q (q (w 0x211c46f88b90f42 0x1c0452288718d02 0x23a44758ad11046 0x190c59e88e51146) (w 0x208a380c9e506fa 0x1c0c08d88711672 0x1e8434c8a9b14b2 0x191c471853d12a6)) (q (w 0x2cf447287010a0a 0x2794451864311d2 0x1c06475868106fa 0xdf473a8b6f1549) (w 0x1c0443988eb0d02 0x16441bb47039146 0x265e4bc88a290e3 0x9d41398e6911cd)))) (q (q (q (w 0x19dc4ef899704da 0x1a04470870311ca 0x1c06380887311d6 0x1c0e34083530751) (w 0x14d24cbc4831631 0x32f2522c50517d2 0x1c041be88dd137a 0x261465e470191d6)) (q (w 0xbec72587dc954b 0x238447587010c86 0x1f721bec37d13ca 0x1eec2628701834a) (w 0x238473b853512ba 0xcb43c98a6695a3 0x13bc47589e51146 0x23b41be8ad11147))) (q (q (w 0x6844c587dc94cf 0x146c4dc8801087e 0xdf453388e115a2 0x38dc71c882294cf) (w 0x1a0c7448e8c95a3 0x299c4738537082e 0xdf4568887304ea 0x262a533ca6711ce)) (q (w 0x68c3ee87bb1a56 0x140c40083770342 0x2b4647085070a02 0x228e47688a314cd) (w 0x1eec59cc4411315 0x20040d081a30fba 0x228c533851b1372 0x2002451c37d11c2)))))))) (q (q (q (q (q (q (q (w 0x109c0d18aef028a 0x396c4c989850f76 0x14dc71b882311c2 0x5140c84a678a6a) (w 0x2e3421a8cb315de 0x68424587bb1002 0x299c3ee84c9034a 0xb6429b8af70a6a)) (q (w 0x2002533ce371046 0x1eec6c58b3d8346 0x1e4022806d132a 0x38dc41182d91326) (w 0x2dbe5338ad115de 0x1f740d2806d0f75 0x299c5688aef16de 0x27944518e371046))) (q (q (w 0xbc43fc437d86fa 0x299e2288a6a9147 0x303a154cb750551 0x2dac1914ad18452) (w 0x2c0c4954b6b863a 0x1a2c356813c96df 0x6b405182a8827b 0x1ab61bf8a7c8553)) (q (w 0x2f4253ec2eb0d19 0x29cc3eb4b7588a2 0x3543e74a7394de 0x62a5f0c4931bde) (w 0x9d43ce4c0f81a6 0x2b560068ad49917 0x3576007800d02c1 0x24924eec1d913b9)))) (q (q (q (w 0x337a708c92b0b92 0xbc43da4cdf921a 0xd6c1398e138f92 0x13c2d48bf69c2f) (w 0x2fde0228160809f 0x390e406812311ed 0x39564fb8ad50645 0x206c72bc2f11065)) (q (w 0x7646a48cca9cd3 0x2374070888e9cd7 0x39f609887089ceb 0x387a740c69918e9) (w 0x3c6f84e1f8296 0x4dc4434df18012 0x3a3602b817a9d13 0x2492749c0c3021d))) (q (q (w 0x1aa40734a7194e2 0x1aa61d2877c81cf 0x164614685911bed 0x322a36ec6dd05c1) (w 0x3ac37d477d8d06 0x15ae0ec856a9917 0x33b274ac37f0ad9 0x235274bc3450682)) (q (w 0x212274cc8d30b6e 0x228c4084e9b8682 0x29ee53d888a9147 0x314e62982f11b35) (w 0x34004800f0e81 0x3a7e28886709d3b 0x34004800f0e79 0xa7c228860c9d43))))) (q (q (q (q (w 0x241c46189609d47 0x95c678496190b6 0x4ec3474ea58bee 0x13bc27541398272) (w 0x16dc5a6413b877e 0x31040c284d689d7 0xf2426d4ea788a2 0x92c56a43c9826a)) (q (w 0x7646bd4ea98412 0x22cc10b89249d57 0x37766ee882e9d5b 0x3abe45782171241) (w 0x3ac645a89771069 0x1ee2651cca3115d 0x2b6a759c8d504ee 0x213256dc20d0b6a))) (q (q (w 0x3ad6007800d0012 0x3a8275bc0d30fd9 0xdfc48c4ea19212 0x23ec09b88b29d73) (w 0x3ad64788eb49d77 0x31a6f8c7bf1be1 0x3a6446d40c7815a 0x23ac6ce86609d7b)) (q (w 0xf5460c4ebf91da 0x8c62e482309d83 0x23f2758ceb111f9 0x23aa761c8b5026e) (w 0x246dd4ec58c92 0xe4c684400d801a 0x18ec2eb89968727 0xaea2ebc66f0ce2)))) (q (q (q (w 0x1634678499785a2 0x1fec09188a499e3 0x9dc3b58ccc9b77 0x24846de89be8ed7) (w 0x16dc5964ec79252 0x3a764038e9c9d93 0xdc41e9850f10fd 0x3b360a98c469d97)) (q (w 0x2426bbc3f91aed 0x1f45ff4091803e 0x63e0c78dd497ff 0x27124dac0f31369) (w 0x6a46fe49c581e2 0x2f8616c8be09bab 0x332a698c36f1a61 0x149467e4ccb8a52))) (q (q (w 0x21de341887699fb 0x33121e4c5270791 0x2cc6d54cc58046 0x335e2948cd69b57) (w 0x28ba1d4c67f0751 0x144c5ac4a2f9b06 0x161e2a7858696b3 0x36325e1c1c71785)) (q (w 0x6ac55a4d8d88fe 0x37060d58dc0956b 0x170a6b0c1511ac1 0x14a460745c38aa2) (w 0x2f9e2a88be6981f 0x29326fec5231c01 0x14b44ac4a4d835a 0x1c7e292871e9c03)))))) (q (q (q (q (q (w 0x3a9a4abc52d12ad 0x6ac00a45238a46 0x21b6341886c802b 0x357a0c7c0b1031d) (w 0x149469f4d5f86de 0x2d6631a8b588a4b 0x39925b9c67b16e5 0x2ff47654d3f9b06)) (q (w 0x39960248cb897fb 0x3a9e07e80f90365 0x3b1e4958ec71231 0x11b424083710669) (w 0x6d41914335947e 0x847328ea71d97 0x3b3e0ac8191188e 0x2b52768c3a911ed))) (q (q (w 0x73c1744ed3849e 0x39960058e649dab 0x35526f2cde51055 0x2a4c31d853112ce) (w 0x2c8a31dc5051612 0x26746654ed781a6 0x3abc13b87c29db3 0x2d742644edb842e)) (q (w 0x2bb42238edd8a72 0xb346c382e89dbf 0x55c02484e49b0f 0x145472c85349dc3) (w 0x3b8e0cc87ac9cb3 0x396a0cac19518e9 0x2c943e74ee589de 0x140c6958e28964b)))) (q (q (q (w 0x3b8a714ce5b0a02 0x2572771cb250326 0x23ca773c535098a 0x12946208ee986fe) (w 0x14e44428edc9dd7 0x3bb62db83a8910b 0x2364777c4211995 0x2212778c7c9123a)) (q (w 0x2acc01b488595da 0x95c6ca40378a72 0xea43b4894e9567 0x3bce15881b48ed3) (w 0x1fa261bc003186d 0x12dc3f24ef5896e 0x35fc5174ef791c6 0xd61de80349aff))) (q (q (w 0x2ad21decd531afd 0x2f245094d53807e 0x3be6090830a9427 0x13e46c94efb866e) (w 0x23cc76888fa9b27 0x1fc40cf87ae9da3 0xc22592cee3164a 0x16d43b44ee3841a)) (q (w 0x37b45c088249dfb 0x3c060f18d589dff 0x1f4a781c1b31b29 0x9d412e4f0585f6) (w 0x3e46b082e884bb 0x1c439e4d618562 0x50c6c74f079ac2 0x3c2e324837c9e13))))) (q (q (q (q (w 0xc7c18e82b10365 0x322e0788c8a9e1b 0x3c3e0a881430e81 0xc8a70dc22d1c35) (w 0xc8a788c22b0562 0x139a789c1b50366 0x1dcc0874f158a22 0x144440847738226)) (q (w 0x5440aa87429e2f 0x3c6e02f87429e33 0x3a1278ec37f11ad 0x8ac7654e8588a2) (w 0x3ac1744ecb9e22 0x129478e891a9e23 0x9cc4bc4f1d9882 0x2dee5bd83769e3f))) (q (q (w 0x1eaa780c2891e01 0x2b2278fc7e71e3e 0x10541b5837307f6 0x10a45bd4f219706) (w 0x86c1864b7b86e2 0xa240f1826a9e47 0x2a1c12682309e4b 0x1ece3d98f0c9e4f)) (q (w 0x360c724c6691c91 0x316e1688c5a9e53 0xa9a795ca770829 0x10441ef4f2d8472) (w 0x3cc629e8d9e9e5f 0x23924bfc67512fd 0x1d5a799c82d0a56 0x1d5e33a8e070b6e)))) (q (q (q (w 0x83c34782f90371 0xa8c379830d042a 0x32544bf86fd0536 0x68c195867504e6) (w 0x1bcc03b8afc8de7 0x228442188d70ffe 0x14a446c88cd116e 0x19457d801306fa)) (q (w 0x644321811b028a 0x1e43218ecf01fa 0x22de17d87ce8de7 0x19bc33886211df9) (w 0x12c42ec825712ff 0x20d47288aa9148a 0x20bc13a85790eae 0x272c3b38a27141e))) (q (q (w 0x14ac418853d103a 0xefc36d47579e66 0x14f43ab8273167e 0x20c441587af042e) (w 0x3ccc1be852b103a 0x1450580691d82 0x190c54686f31396 0x1bcc4e5807b0c8e)) (q (w 0x125424d874a8db7 0x126e1a3897e892b 0x1d2e2db84950ed1 0x2914258849b0bb1) (w 0x272c5078e511552 0x282c4178275144e 0x1d2c4e4449b8a56 0x15e4515849b1b8a))))))) (q (q (q (q (q (q (w 0x20bc415883104ea 0x3ccc36d8a270a56 0x272c3238e3f0c86 0x25fa24dc6f31416) (w 0x9841ad8015064a 0x1c144ef86a704be 0x1dbc17d82f905ee 0x105c21a87630f76)) (q (w 0x38dc13a8aa50a62 0x38fc50786751ca2 0x208c46f8a0b1396 0x1bcc513864711c6) (w 0xa9200ac49b11ce 0x11dc0538bfb16ca 0x181c4df8bed057e 0x16dc64387770f32))) (q (q (w 0x15e400a89c91b3a 0x29a447188e70a7a 0x289c26582d90936 0x190c79986db05fe) (w 0x563798a0b0c8e 0x272c2198e510a6d 0x30ac1dc8aa88937 0x2cfc219849b10ba)) (q (w 0x191c71f8a0f002a 0x31e200ac6f31396 0xc541a18c7706da 0x3944338866b05aa) (w 0x1ec00a449b941e 0x2c2200ac6f31396 0xf542d98bb7062a 0x271c5de8967151a)))) (q (q (q (w 0x2cfc59d842d084e 0x272c36d801507aa 0x233a00ac6f3141e 0x234236dc8290a5a) (w 0x1f6a379c82b0a5a 0x14b446a474b8336 0x14b43ed4757905e 0x192400a47638f9e)) (q (w 0x269403c8aee802b 0x173c5b04015802a 0x192400a45cf86d6 0x20d429688da802b) (w 0x265429586fa8ed3 0x238c295882a8eef 0x239c295882e8f33 0x1e0c24e869c90bb))) (q (q (w 0x127624a894f12be 0x14c234ec2b11805 0xbec3e789850822 0x289c4e58767141e) (w 0x14ac4d28e5118ba 0x25fe00a87770c86 0xac41918d730935 0x26944e5876702b6)) (q (w 0x126c4bf837c8937 0x126e00a87770c86 0x20c45158dc50939 0x2d2a24ec5790a56) (w 0x10543c883791282 0x317427789b117da 0x21941d449418a7a 0x2c7451c87650f22))))) (q (q (q (q (w 0x367429e8941077e 0x27242db849d11d2 0x19d47998a270936 0x269432189cb141e) (w 0x543bb885d0f32 0x2f547288c5c8937 0x543bb849b07aa 0x272c4d2864314fe)) (q (w 0x2c0ae8cb88937 0x1dde65b84ec893b 0x269400583d7008a 0x126e4e5849b0c86) (w 0x175a3ccc5050bb9 0xb542ec81c704ae 0x175e2828b1908b6 0x14f442ec52d11ad))) (q (q (w 0x1d9451c8b1d1456 0x219633a85b70bce 0x23a6416852d11a5 0x328242ec85d1061) (w 0x1d94271879f0892 0x188c43285e7077e 0x23a42db86750af2 0x192424d479f90ba)) (q (w 0x2fd451a8b328937 0x28ec4a783bf0f16 0x15e42db86750962 0x28ec3fa895e8f17) (w 0x24344828db30a7a 0x36cc2db8b2e8feb 0x15e433a8905122a 0x95c5498b0890cb)))) (q (q (q (w 0x25062828be9038e 0x2fa44a08bdb0bb1 0x190c55487670a0a 0x1b324afc50513aa) (w 0x19244af497f82ae 0xdc41fd887e92bf 0x1ddc0ab8af29393 0xbec3ed4a0b98ba)) (q (w 0xf6c7668af29473 0x2fa44a089c90bb2 0x126c282895f1416 0x141429a80150c86) (w 0x23ac29488d89283 0x2506324894092bf 0x1c3c39486230f15 0x26b439e87430ea6))) (q (q (w 0x25045ea80151d9a 0x126c4bf864314fe 0x12543c2478b8a6a 0x16dc32e85790a7a) (w 0x1d4c38787290c46 0x26b439e89950e86 0x3b3424d44958cea 0x55c1eb87768cbb)) (q (w 0x126c00a865d092a 0x190c53f894117aa 0x1256324878b09de 0x1dda3c2ca3911b1) (w 0x197457981570092 0x125424d8643002a 0x1cc24d44958c92 0x311c0a8837c8cbb)))))) (q (q (q (q (q (w 0x19742618015132a 0x126e32484950936 0x125424d864915dd 0x12542198882892b) (w 0x2a0232ec9a50937 0x14dc5fa8abf1c5a 0x10cc5bb8a0f131a 0x197624a865d134a)) (q (w 0x1e2e42c85571855 0x30aa32ec6490cb9 0x2fd41ea878b0772 0x126c24a8433131a) (w 0x2dec6178f208937 0xa3a3c5c875198e 0x1e2c4c648598456 0x273c24a8433002a))) (q (q (w 0xdac5c2478b8936 0x25067908cc30732 0x2e8c2438d8b0a41 0x2d3c60f89db131a) (w 0x125421980151282 0x1e2c3218a7f0cba 0x15642fa44878936 0x1924243449b8aae)) (q (w 0x2bcc236899a890f 0x5429b85011d9a 0x121c4e58aef0c86 0x1e2e17383228cbb) (w 0x11fc7668ee115e5 0x2bbc28089cb002a 0x197457285010a6a 0x121c24a8aef15e2)))) (q (q (q (w 0x119454a40158c92 0x2b342008be8890f 0x5232ec535092b 0x14b444540158c8e) (w 0x1d8a296c0151036 0x289429884c105e6 0x2c623b1c52d1396 0x2d242eb49419742)) (q (w 0x2b943ab45d785aa 0x105c4a0879f08b6 0x1bcc51286db0ec6 0x2ee23b1c9cb0c8a) (w 0x1e7e5668be90952 0x250422d8ae50bad 0x1d8c3b4879f0a62 0x2b0a2ebc9cb0db6))) (q (q (w 0x175c29a8acd0952 0x2b322ebc9cb0db6 0xbc440d4763879e 0x240443289088f3f) (w 0x24543fa891090cb 0x12c43b189011212 0x14ac44647f58c8a 0x21924cdc0151036)) (q (w 0x15544888bb70c8a 0x109c29a84b1159a 0x175c29b84170866 0x175c4ea865c8baf) (w 0xbcc3e745d78a6e 0x12761eb849c8cbb 0x289c4d2c2f11335 0x149c44745d78bae))))) (q (q (q (q (w 0x2b32293c0151036 0xbc451043d187a2 0x19042eb85278a4e 0x1f3c29587dc8baf) (w 0x14dc213898505e6 0x289c4cd8a0f1396 0x39e2295c5350bae 0x1b6c6b245d797c2)) (q (w 0x35aa4cdc52b0a06 0x24441bb49cb8936 0x1fd420a49cf897e 0x191453f8bb70956) (w 0x266c28185051396 0x1fd632085390a56 0x12bc6ff82f30d2d 0x143c2d684dd07b6))) (q (q (w 0x2d342da85b711d2 0x289437986230af2 0x1d5c1d585470c8a 0x14b43b48ae506ee) (w 0x141427786db10ba 0x14bc20b85010a06 0x13aa296c52b0fea 0x36cc48089050af2)) (q (w 0x13ae48489151222 0x151c3228bb71362 0x1414277852d0866 0x1fd420b852b0a06) (w 0x289c4d2852b8c82 0x1eaa293c5270a56 0x194293452b8346 0x1b6e4fd88508a5b)))) (q (q (q (w 0x14da379cceb0321 0x12dc3ed47578ee2 0x6840d287ac8ed3 0x12ae2558f208feb) (w 0x1304428c01514e5 0x14ac3e6485d8a72 0x1f140d287e88a57 0x24560de8f0291d3)) (q (w 0x266e261801513c9 0x64242ec75710ba 0xbc448849a5991e 0x544edc8931397) (w 0x6dc48a485d90ba 0x2a1430b84ec922b 0x262c5394a0b87b6 0x4242ec85d002a))) (q (q (w 0x14a44454a0f834a 0x221a510c015111a 0x289644b87f9147a 0x2262513c8770f85) (w 0x28ee44587b510ee 0x216251ec5b70b45 0x16b42fa82090496 0x3cc08948598bf2)) (q (w 0x291642e852f0a4e 0x2914540c2f315d1 0x2b9c5708377091e 0x199c42e83ff002a) (w 0x1bcc2574aa595de 0x1bce42e852f0a4e 0xeac37980f31501 0x149c3338641154a)))))))))) (q (q (q (q (q (q (w 0x217400a8ae715de 0x2a9626085349503 0x199c00a82f315cd 0x2a045778aa515d2) (w 0x2a0608488508ccf 0x12ec5668865139d 0x191421384170962 0x1cf2432c85d0866)) (q (w 0x14d24e7c15102aa 0xbc44954ac39892 0x1a5a574c89915cf 0x271c2478a81148a) (w 0x219429a84ef09d6 0x21743338433082e 0x26ca275c6450c82 0x2b3234bc01513b6))) (q (q (w 0x109c34b852f13aa 0x13ae33384eb10ba 0x1a5e42e84170e91 0x125a275c4eb1335) (w 0x1d2642e843f0ee2 0x219629a84a91281 0x13ac00a874915d1 0x1eda3a4c01513b6)) (q (w 0xfdc1f049418502 0x1bcc0798a729337 0x149c00a87710756 0x217443284eb10ba) (w 0x1b6a379c64109d6 0x111c293805f0a5a 0x177c379836f06e6 0x14b6275885d0e92)))) (q (q (q (w 0x214236dc9b110b9 0x14b436d86f3954a 0x1f443c46db89d6 0x1914480853d0d2e) (w 0x24243df864119be 0x7244888893120a 0x10d436d81cb038a 0x149c00a852d0866)) (q (w 0x24241bb452d90ba 0x14b41788a208d2f 0x2262296c52d12be 0x261455446db85e2) (w 0x224a3a4c85d084e 0x21443a4886585e2 0x21e629684eb002a 0x2274488874914dd))) (q (q (w 0x14b4275801510f2 0x125c2478a4489d7 0x143a296c85d15ca 0x151c5528aeb07be) (w 0x13042758191008a 0x2b84296852701e6 0x6fa296c85115de 0x29142578839004a)) (q (w 0x33840c8804509be 0x1bcc260852701e6 0x1dc472344df90a2 0x10fe42e843f0872) (w 0x13ac29381571415 0x3acc58b86e28de7 0x211403280ef155e 0x257c46885790de6))))) (q (q (q (q (w 0x105c00a86750c7e 0x149c67084cb10ba 0x10fe578843f15fe 0x13ac293815715ad) (w 0x211407781168ceb 0x1dc423683b70cea 0x30544c285350a02 0x13ac42e8ce1087e)) (q (w 0x14a4578852710a2 0x5429684df13ca 0x19046758aa4887f 0x3cc0c88413095e) (w 0x149c428885d0982 0x544f2843f09bf 0x317403c89148a53 0x2edc2aa89b112fe))) (q (q (w 0x10cc29484c307aa 0x2174293843f084e 0x3914544443f89d6 0x13ac28289d510ba) (w 0x30c430f4529887e 0x117c54e85a71612 0x54c2648b5b0c6a 0x2bdc29a898302b2)) (q (w 0x275429380150c82 0x10fc27586670a0a 0x173c30a8b268a4f 0x355422389d712d2) (w 0x149c72d8af70a6a 0x14144ea885d0a52 0x149e21f84eb0cce 0x27542938e4b10a1)))) (q (q (q (w 0x149e21f86670a0a 0x26f453c44df89be 0x130c26f888d11ba 0x14d200ac43f002a) (w 0x14144ea89c71826 0x13ac21f8527002a 0x1fd4295401590ba 0x1f640d087fa887f)) (q (w 0x137e00a895a8987 0x13ae33f86791259 0x24aa293c3f907b9 0x1eb2294c6790cf6) (w 0x135a295c19d032e 0x1f3a296c015026e 0x545e745a7834a 0x185600a89548b9f))) (q (q (w 0x18d63ef81a11005 0x199e41281971005 0x312233ac19b0f99 0x76436f46e3933e) (w 0x101456446df802a 0x1ccc29243ff87fe 0x347c41746f39576 0x1d2629287c28e67)) (q (w 0x19d2275c4eb1265 0xf0c58e4675832e 0x217600a8cda90a3 0x14e243cc57910ed) (w 0x6743dc488d8882 0x1a0446c49559042 0x257e34088fa92b7 0x1a324bfc5c917dd)))))) (q (q (q (q (q (w 0x68c3de49bd85ee 0x282e5a5882a93af 0x1e72510cded0615 0x1a04499479d802a) (w 0x17c3d54a458cfa 0x29e60d081a30fa6 0x1f343a0805f0fe9 0x6843f847f594f2)) (q (w 0x19421f4a798f9e 0x29e23facc990fea 0x65c4094a798cea 0x13ae29484ea9503) (w 0x2a763ff8bd11041 0xf0c4058bd11059 0x2a7600a84d5153a 0x2a963e081d90f69))) (q (q (w 0x2eea554c1c119e1 0x2abe0a581470366 0x14e256bc97b1495 0x51c0db4ae18982) (w 0x51c4224aef8296 0x8a40d94af18296 0x10141fc89f895e7 0x5ce0b9831a95f7)) (q (w 0x226257ec19d1add 0x1e8a57fc9190dbe 0x68c3d747a3802a 0x545884b178fe2) (w 0x2c9e69d882c9623 0x2cbe4f685c91a65 0x111458bc52b162d 0x341446c4b338a72)))) (q (q (q (w 0x61e00a8186969b 0x12820c5c0150315 0x540c444a1802a 0x63600a818c8313) (w 0x135a26cc01509b1 0x5426a44d7802a 0x129600a84a489ab 0x128a253c015094d)) (q (w 0x5426d44a3802a 0x102e00a840a89b7 0x1022206c0150819 0x542074409802a) (w 0x262600a8988881f 0x250a4acc01512b1 0x545914943802a 0x2d9600a8baa9647))) (q (q (w 0x19da49fc015127d 0x543d04677802a 0x254e00a89528f43 0xc3a3d2c0150f49) (w 0x54594430f802a 0x2dde00a8bac9653 0x49a5b1c01516c5 0x5466c4127802a)) (q (w 0x2e7e00a8b9e96f7 0x1db2317c0150c5d 0x544b1476d802a 0x2dc600a8b7092c7) (w 0x33fa4b2c01512c9 0x544d04ba1802a 0x2cb600a8b2c9343 0x1e4a5d1c0151935))))) (q (w 0x5437a4793802a 0x1e3600a878c8deb 0x38f25d5c0151bf1 0x545504bad802a) (w 0x2dce00a8b729543 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073959),(7,1026919682631073939),(8,657604719695413264),(10,95),(14,15975195640698585022471),(19,113809252556830),(26,8892123369431062618246),(27,7674638260566769148044),(33,918845935957803149),(39,130305953980587),(72,14027128969),(99,954862089062776981),(100,7969948301930045579400),(115,118477903405421912725274630),(142,123615100178952994481725446),(143,14020088508102268911645),(147,1425454),(156,122407096840672632358789126),(157,986403777450582091),(158,1825580289944514897476308764278790),(185,8154303151577884762267),(191,66498742214450520209424524),(195,1288047087694594070),(196,157232310509594),(197,157232310509590),(198,157232243359766),(199,10403110942),(202,1288079523287638033),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(230,194620672491619),(239,10846928735012546469894),(240,10847144912192706764806),(247,1035923583082487942),(248,1035927981128999046),(251,7302553858654636807934968194465862),(258,128108541165735),(270,10994520702001000833034),(271,2150183021712667094620374800023562),(272,10994736881380184383498),(280,76473450479738993033724076),(281,1053937981860438154),(282,8633913992795529773222),(298,66498447057536491931697290),(302,1360149213027319846),(331,11585118260682304167978),(334,11437247068317056942099),(338,11289668611578937106450),(339,282280554095039643588122443794),(340,282270278373146871828672757766),(347,837769598330101906),(348,1089971177462849682),(349,1089973376486105234),(362,1139543762471190740),(382,4427461800660425834520),(391,576493191252230170),(396,6936818042713054355603),(408,125358822776989),(409,960671695881713977011655163933),(410,599233709255209296722970951818),(415,13577366650333038239821),(436,14794739153262386675778),(446,14362820694),(451,12027664488512367419398),(452,12027736550504451858438),(457,9335151511563211866289),(468,13577348635934797389872),(478,76171219020333935337275560),(484,12765628834200420605963),(485,12175256455500821782538),(486,12175328519691929477130),(488,8670996654669971448011),(501,1630361895557636173),(511,8892366596801457397960),(516,1504246261309063238),(517,183623811194954),(518,183623811194950),(519,183623744045126),(529,247613398288011824690650169360),(533,1026937277300465809),(536,3547423),(543,85772108693537),(545,626470506366937860168507170961),(553,2028466291749516073564784185065478),(556,12470404365078758055954),(565,995415378779332754),(579,990912328974688403),(582,1139543762403811501),(586,76473487341698646607061201),(587,132506453770455),(589,16175112400),(590,8929210537655454359691),(592,1540279456911474758),(593,1540279456911474710),(594,1540279456911376406),(595,1540278906820018198),(597,596757829582484926244700422351),(606,68916704763853643288092819),(609,837755302798901281),(614,1026941675279843481),(618,1558296054712647754),(619,1558296054712647706),(620,1558296054712582170),(621,1558295504352788506),(623,3383424),(629,16913399937),(644,1139531116543705242),(645,1026942225773822109),(647,9298240006267967611082),(654,1139536064882999453),(655,1950117466483327023),(657,7018560508610361091499881717309471),(658,12765628834750780792858),(659,1053963823470985419),(660,16107184253),(661,85771570913311),(662,12765561280206010277919),(671,194621209395299),(672,16242262243),(674,15705358563),(675,1859799),(676,16443482301),(693,108202698242195238399959087),(696,1049465718582927530),(705,2535600816102142132265419658395682),(706,7627077366491404415415201427030088),(707,297137347494716228791800496162),(708,13282196226605859799080),(712,1085481323140030609),(713,131957033582792),(714,128108541313192),(715,131957033410728),(723,711652306223087633),(737,277331515939561726010775109666),(738,2515288693821595256373964144181282),(739,13429788193594314162220),(743,68723436552224),(744,1139539913509036205),(747,7896026205551489114135),(748,1080994218401956012),(749,1135037413930541228),(750,1135039063399170220),(778,2842752),(790,2535600817311215543840439949131810),(791,12765561280206010277917),(792,13724918087124272185396),(793,13724936103172250435636),(794,981870490875019297),(796,1103514965451964596),(797,626470808745984725866184605840),(798,10551929453568162258970),(807,7708226811946787259666526789664816),(814,711652312128872478),(819,981871590655082529),(826,85772107784223),(827,3539072),(834,14351864145614343323654),(835,37783101309053563100954672),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(842,3449143),(843,1080980472493310064),(844,3514655),(845,3547451),(846,626468388938756412872705859722),(847,14499591230488700059682),(848,13577348635934797389871),(849,3318029),(850,3514641),(851,3547409),(852,2434178864865653283477311055216692),(854,108202661326189092844003375),(855,3547421),(856,2629919),(860,1062978720112394355),(861,11142297321521979711530),(864,3350817),(865,14647165183078376472610),(866,14794739135668052885538),(867,3187043),(868,3186983),(869,3186987),(870,990912328437547147),(871,14647165200672710262850),(873,3285347),(876,4722636725238720970784),(877,131953610137712),(878,2029367053930761338902),(879,576517380843626538),(881,1085492869354684573),(882,3186995),(885,121508719665298),(887,3547447),(888,819739253143093302),(889,309519165923766794971609792538),(890,576493741612089370),(891,2842939),(892,14020088512500852293692),(893,711649014735487006),(896,963853888912629777),(897,13577348635934797389885),(898,3547457),(899,3285353),(900,2028448957264014187361744988487686),(901,3318099),(902,14942313105852063088706),(903,1035908187906162790),(904,15052993570294320398402),(909,3023183),(911,576510785384693830),(912,3514703),(915,14698545309),(916,1089951383434608754),(918,3449175),(919,284758853980834210783664201807),(920,3514711),(921,8855491084563197567006),(922,2842911),(923,3514715),(924,247616118703174372530829410332),(926,1080944184179867760),(927,1058466323049701515),(928,702641815480746012),(929,80273610948728),(932,856725234659007280464064102416),(933,927825091356794911),(934,3449191),(935,3481959),(937,1053922586415644778),(939,125359024111816),(940,986391134678106271),(941,3481963),(945,8412701705241391390923),(947,1089991520709894349),(948,7600743172038122463310),(949,38689795660254835544285201),(950,563012083009781840),(952,125359158419656),(953,6198795141982702403718),(954,3449203),(955,8929210537655118545042),(958,508958438966288416),(960,4722762847470307696671),(962,13825671246),(963,3383599),(964,129207314784410),(965,842273747041992855),(966,27808651491857247890653210),(967,8634008574435555270803),(969,563016481593065532),(970,4722789854223926640666),(972,8855504630003004965036),(974,70372771102752),(975,100066162319390),(976,3408000),(977,3440768),(978,3473536),(979,139103523438792),(980,122408203798455938494070850),(984,111228887066902283909210215),(985,6936818045462168944774),(1001,684627416971264024),(1002,120410617364619),(1018,7932942212247070113825),(1019,599233709292125307270466224332),(1035,6715331001493094449206),(1036,9335142501614775599304),(1051,139104597270589),(1052,121508115734677),(1054,819735405792378934),(1056,837749804301860922),(1058,927821796849270862),(1060,963869287847886934),(1062,981864992377716826),(1064,109412398870107956041179215),(1066,100949254004974105169363023),(1068,72846488553454369890590864),(1070,68723436568618),(1072,11585118278274758623261),(1074,15369420921),(1076,1135006073687965820),(1078,63140865400599605772963154063977316386),(1079,9298244509318174605513),(1080,8892380107599735521449),(1082,9335137988668561154249),(1083,1657386792259280913),(1084,13577348635934461648913),(1085,1085496717980852429),(1086,125359158403281),(1087,8929215044004330766538),(1089,16980336848),(1090,8634058128876541436056),(1094,14497161361),(1105,12215091228),(1115,86871620132894),(1140,1080947483117223969),(1162,9298240006262598221958),(1178,13429788191944845393964),(1179,990912328638898323),(1180,196819561537603),(1181,196819561537571),(1182,1441220604195110944),(1183,4612231017761558331496),(1184,837748703111888945),(1185,68722698223645),(1186,783720354011021446),(1187,1139539913509396685),(1188,3449209),(1189,3088705),(1190,76473487157030168680571050),(1191,13872496542763753201752),(1192,8486484160886587252763),(1193,3506304),(1194,927828394321231905),(1195,576504185160458266),(1196,70370891915286),(1197,13825482830),(1198,132506453770452),(1199,14630789210),(1200,594245071879327059109264850984),(1201,4722884455657577693222),(1202,544999334170386520),(1203,1103511116020621519),(1204,1026940026280878283),(1205,12359895052267089952816),(1206,38690090848697360352673840),(1207,37783101309046964621803567),(1208,85769960529979),(1209,1080949679992578107),(1210,8670739917045080899614),(1211,1288079525166710815),(1212,1360145915297792047),(1213,1094477525801844870),(1214,129758144053387),(1215,1139543212648112304),(1216,1139543212648366288),(1217,125359091310746),(1218,125358889861273),(1219,1139543212648317130),(1220,4722636725237714247702),(1221,13960290457),(1222,16175005903),(1223,1139513522008596634),(1224,118208171557017),(1225,716157013415608374),(1226,963850593868234838),(1227,1103514962096447634),(1228,968361341327933576),(1229,1053957225595887754),(1230,3481935),(1231,16175005897),(1232,2951834876849242365994),(1233,37783396492986987569217565),(1234,806231754809622662),(1235,707150362641645626),(1236,3416379),(1237,2580767),(1238,1134987379708313724),(1239,6862904954082770862138),(1240,1026942225773895887),(1241,139103523504335),(1242,968361341193633816),(1243,139103523430553),(1244,139103523545288),(1245,76473302905777058850865296),(1246,14315218391732058390562),(1247,13651113095330943262770),(1248,139103523528858),(1249,3481903),(1250,824246153117777944),(1251,125358554357967),(1252,8929291605748087439565),(1253,1876023),(1254,9298140864396686942298),(1255,8855279415932480438384),(1256,199018786103370),(1257,1292563332980850710),(1258,16980418780),(1259,981863889644036125),(1260,2810143),(1261,1876150),(1262,4722830405312002261039),(1263,3547439),(1264,810742502202212376),(1265,26599578134329822517215302),(1266,14362787926),(1267,1139536064883155144),(1268,3416445),(1269,14315123807345938333762),(1270,16980418748),(1271,87421510426771),(1272,102815008759955),(1273,842260551895662682),(1274,1058448728581857446),(1275,1026919683100868776),(1276,1062978718233223343),(1277,120410952949907),(1278,8154402232965622792246),(1279,3416411),(1280,2842967),(1281,1134993976173994014),(1282,10604257310),(1283,14362353750),(1284,34155069322960886986653713),(1285,886434587192676242981432901662),(1286,62871780463815627174445190),(1287,5387097863744825597977),(1288,8412670175095660544198),(1289,284383374490713567236697926273087931102226819888513058),(1290,8929260079443331440723),(1291,138548934582331),(1292,1035930179346415677),(1293,1089973374874959933),(1294,8929070911221921120426),(1295,1135035759427665981),(1296,94906506713487256108621874),(1297,13208413754460270542886),(1298,6369256027706776000641441565368346),(1299,111229809129352856005836879),(1300,8633787858466026315806),(1301,8929278060856559296542),(1302,116560246309013),(1303,1085497268004847784),(1304,8486340030308973068315),(1305,132505715417264),(1306,3481969),(1307,1135039063399211180),(1308,113259899199566),(1309,111230030769542853118722102),(1310,13356005721448724906026),(1311,8634062630277010899082),(1312,8486484158686758821927),(1313,139104597278893),(1314,2064513),(1315,131949046661206),(1316,1135037413930401964),(1317,8633918497494601515146),(1318,2028404386284037923462673126735878),(1319,2028404384168011861222355525255174),(1320,2170465435547780508135207559380998),(1321,837712415536955408),(1322,842260551895302160),(1323,1134993975368638494),(1324,3416435),(1325,70730241089747271422206090),(1326,132506990542897),(1327,1360145915297783846),(1328,8053899350),(1329,15704342583),(1330,8053997654),(1331,111830250545370408986271794),(1332,7651115062),(1333,13651153631026661179442),(1334,1053941280395296874),(1335,1245239),(1336,1053944579064004651),(1337,1491096),(1338,990912328639144095),(1339,1085492868750647503),(1340,86871888822305),(1341,13825917006),(1342,14315123791400871985186),(1343,16242229475),(1344,1134992876326101023),(1345,129207784136843),(1346,15772434571),(1347,1139543212648317098),(1348,1139544862318485724),(1349,9335110971469111836861),(1350,1859767),(1351,986406529451647123),(1352,116009148301459),(1353,134706416525492),(1354,990912328639144083),(1355,139104060407989),(1356,11585073225236054728730),(1357,3416427),(1358,7018293141067373108565363972071506),(1359,1103514963975757970),(1360,4722848401019082522671),(1361,1085497268072218825),(1362,8486322008206566809616),(1363,9298086821201158496334),(1364,9298244509318174343337),(1365,132505916866767),(1366,1139543211574493391),(1367,6899875013319594303622),(1368,1058466323049865370),(1369,76171182140359338062487722),(1370,247605539200129040543652315146),(1371,131953073455153),(1372,131951059410991),(1373,14020088508102268911676),(1374,13577366650333239574576),(1375,1026942225773961416),(1376,1026942225639637192),(1377,125358822719645),(1378,968388282987135177),(1379,1080963428250878096),(1380,8892393619499203035336),(1381,1103507267595632840),(1382,125358889951436),(1383,851282596235452572),(1384,846779546028187787),(1385,846779546028318867),(1386,1026919682631098536),(1387,73450877460084016599351430),(1388,1914089222441615402),(1389,71635164175162867347488815),(1390,233649442512938),(1391,132505044336838),(1392,14430109849),(1393,1745107),(1394,132506453704913),(1395,16107044919),(1396,16107618416),(1397,1769677),(1398,14362976408),(1399,1022419930287661190),(1400,7600900817820719300686),(1401,842269349062525062),(1402,1094477526070542490),(1403,1802441),(1404,139104060383445),(1405,1058467422225785007),(1406,1288072926217846801),(1407,72544035498877165318299690),(1408,9335092958170114023623),(1409,132505111232621),(1410,927840490828922958),(1411,1058466322915647686),(1412,139104597270716),(1413,120410617782426),(1414,10551929440923711389721),(1415,132505110650929),(1416,576511335945879578),(1417,1058448728716075162),(1418,2028466290842674116885172300431366),(1419,86871888756769),(1420,8634067138824709456076),(1421,7505387856700126030729720984199195),(1422,13356005721448725102666),(1423,104576031414278396255133725),(1424,76171219020335037466517712),(1425,10551803340134145040406),(1426,711654513233231905),(1427,8634058098081557733406),(1428,576478346570055702),(1429,1441249196128043040),(1430,576529479565672540),(1431,1139543212648104124),(1432,1094503917571096746),(1433,1085486268056567841),(1434,1769553),(1435,139103523504328),(1436,13490135185),(1437,114363102478471),(1438,963856087935885329),(1439,132505044336775),(1440,10671570967),(1441,1802321),(1442,8486466158589753508040),(1443,963870386017198226),(1444,15906570445),(1445,13208413754460270772294),(1446,1135040160829710414),(1447,8671005660219488985293),(1448,103367400792108542938767439),(1449,1135007165749575709),(1450,8707921672962785788108),(1451,14765719633),(1452,9335147007963584700620),(1453,139104530301141),(1454,1745104),(1455,132506990280809),(1456,1139544861982884040),(1457,1504258905759932423),(1458,38690238436154151035953181),(1459,851278747542053002),(1460,1053937981860438171),(1461,9298001285247925452954),(1462,1053958323832209555),(1463,936845487570288749),(1464,576524531696156754),(1465,563012083009585200),(1466,104576695600647841765384221),(1467,7708172398800220013494626989596701),(1468,86441553801710807428620317),(1469,100954161410918088182521930),(1470,31133049944370581350899738),(1471,576519582283071567),(1472,981870484633411611),(1473,8634058125577939419334),(1474,9298244509318241714380),(1475,9335151511563212128465),(1476,15089999657227509891106),(1477,16617114724944771795730637837180223498),(1478,990879339733221515),(1479,73148424792895005734387924),(1480,104576695564619044209549341),(1481,13758603409),(1482,128654538801323),(1483,282280554095039643588458020882),(1484,16617195862012035674647215093927985158),(1485,981886983818403975),(1486,145657470096019569166547312004427082432546),(1487,4722780864068108902429),(1488,100953939941889617062133814),(1489,10552519480646496944159),(1490,2332724719933924086383570313297926),(1491,114852675792881974466011165),(1492,9335137998015416795348),(1493,28455182449),(1494,63145347830456800377835441619514777626),(1495,87421241958547),(1496,1139544860908806301),(1497,38689869442725882091987023),(1498,76171292834334579537576138),(1501,792729753094414482),(1503,16617195862012337906097615151594356742),(1504,2028466291749552967052931537059858),(1505,1139543762806472877),(1506,76473450479738995181469900),(1507,534850549461060152197859377286),(1508,2535581007851665260734022372622370),(1509,819740897712545809),(1510,120960976511003),(1512,12765709898993713274909),(1513,1139543212648267957),(1515,103366642786331),(1516,66498926681891257304948876),(1518,4722848418613416312911),(1519,1058448728715903115),(1521,1062978719844114637),(1522,109412029912708484048838735),(1523,307042983687456028022492430370),(1524,1139543762471190745),(1525,1657391190909780009),(1527,132506990485680),(1528,1504250109599760391),(1529,1094504467595583690),(1530,8486479672687237652682),(1531,981871590655615122),(1532,168229171781655),(1534,76171255918323485374070989),(1535,113811198722078),(1536,120409073901718),(1538,14351810109017361276934),(1539,1089975025887764626),(1540,73146911988722182323912850),(1541,8929066404872709161106),(1542,1139543212648243401),(1543,10551929466762301792281),(1544,1058449279075721355),(1545,1058466323519676623),(1546,1090000317138518221),(1547,208915598639157),(1548,8670987639222433071242),(1549,8412701696994047139994),(1550,14315123789751940145186),(1551,129207784562827),(1552,1040445877025063113),(1553,15089945614031377539106),(1554,1288077325875019807),(1555,1026942225639629000),(1556,1094495119531794579),(1558,1058460275534569670),(1559,9335137998015148269772),(1561,1094477525197996179),(1562,8117553796212002873523),(1563,1338782651207984607975840436797446),(1564,1666430276136091730),(1565,13208332681419164295238),(1566,1139543762806735053),(1567,76473487395749536770457772),(1568,12618090910408166268950),(1569,12618090910408166268998),(1570,122407096840658888262115334),(1571,100615985512595),(1572,125359158263965),(1573,13429788193594314203180),(1574,14905419600110645796898),(1575,986403780672577695),(1576,102816485294234),(1577,100067639132328),(1578,995408229805039670),(1579,1058449279075868826),(1580,981904030141407378),(1581,139102986346675),(1582,120960977551507),(1583,542281213413427157804422217866),(1584,73753441168072177142382770),(1585,6899902026121131114550),(1586,8670987648019868237962),(1587,14765645969),(1588,1094478076094660755),(1589,1026934525031293073),(1590,9335043396029929128083),(1591,1040428282691272873),(1592,103366643761299),(1593,1085497266528559277),(1594,1288079523354763293),(1596,9335079442422691332250),(1597,1085481323207401670),(1598,1103514961828012178),(1599,7464508627019932605764442874576944),(1600,98416425320586),(1601,103366643671194),(1602,1139543212312354989),(1604,238047489024042),(1605,6752197464743073595422),(1606,1135011021960085660),(1607,98416425255046),(1608,16616688737389691836617105506075492358),(1609,8929066404873044705419),(1610,11806492700365230940177),(1611,1135039063399309484),(1612,118210050646163),(1614,1058470171944542378),(1615,2089335797133173826439968242941962),(1617,8855274904080005603375),(1618,129206173646957),(1619,129204025663563),(1620,1878064824006098994),(1621,4722789847626051567654),(1622,29922832695026112912244742),(1623,76171182131347188388020378),(1624,11806479189566281744401),(1625,824246153117778006),(1626,13577744960948678787120),(1629,963870386017198219),(1630,117657945710678),(1631,14630469687),(1632,14020102025498287898653),(1633,1049465171377447046),(1634,103916332572807),(1635,1035947225669755014),(1636,129207784546474),(1637,1504258906229702735),(1638,111225898279992691517685777),(1639,12617969311018801094687),(1640,102815008792726),(1641,1085496717980573866),(1642,13577366650333306880080),(1643,1504258906229694538),(1646,163425616307353245215308726278),(1648,120407194804371),(1649,71333338764784021524627473),(1650,8412526042313250930856),(1651,846779545692659851),(1652,846779546095444138),(1653,133055739748507),(1654,810742502202261534),(1655,1139543762470928564),(1657,986399381686542483),(1658,963886882651299986),(1659,71032804599555056316268682),(1660,1085495068847669424),(1661,9335137998015349260457),(1662,12322906976431257542726),(1664,118208171581587),(1665,96217938935824),(1667,9298248963432396005392),(1668,9335151511563211866284),(1669,1135026967362044060),(1670,7600878270131204579382),(1671,8486321992267675230262),(1672,1139513522210095274),(1673,71032730812578761746538634),(1674,1058470170803527855),(1675,8117274542246028509322),(1676,1053962723153666195),(1677,1135028616763613340),(1678,138553096478876),(1680,623994626140594960057253593254),(1681,842269899086774417),(1682,5829864750360551473181),(1683,6457072074813548314654),(1684,788216806007513118),(1685,125358554357905),(1686,1085496717980590253),(1687,7969898747490334834833),(1688,1135039612953878729),(1689,1139540463399272636),(1690,7490215850328657715346),(1691,1085492869287575764),(1692,1139544862318485692),(1694,8929278100442668883998),(1695,1085489020795486384),(1696,1085492868750647441),(1697,990912328639144093),(1698,131957033476264),(1699,33067857343278268256500813882572209388418291269666),(1700,184171419263014),(1701,8486484121854260568154),(1702,963870386016690230),(1703,8855378519866314449055),(1704,5608467799828595417175),(1705,247610677356250354299502420008),(1706,1080981022584717456),(1707,9298212923638247186507),(1708,96768768655499),(1709,76473561182725833286451372),(1710,564566551012904980684949651611),(1711,16174882969),(1712,842273747377578131),(1713,125359023693978),(1714,125358755676364),(1715,972877035851686024),(1716,9335156008563756302517),(1717,1026942225773961431),(1718,716156463526002742),(1719,1288072926284996634),(1720,576504187979350047),(1721,1080994218401956011),(1722,15235178663),(1723,128657693171867),(1724,837756402579759239),(1725,13208386729564038815782),(1726,1914089222441812010),(1727,76171219020333934464827560),(1728,981899631557959818),(1729,16175112368),(1730,9298194954321929101383),(1731,6973693518111499796614),(1732,72846488521905530851418279),(1733,100615985537171),(1734,1080981022718935184),(1735,100615985512601),(1736,14462490573459618586630),(1737,114852565094406981922807837),(1738,9298240006267967209642),(1739,1089997561312190569),(1740,1053968764226060393),(1741,98967590600824),(1743,13355924648408021327914),(1744,1035945026109628550),(1745,1058449279075877039),(1746,8043492070650799120522),(1747,1058442681200779430),(1748,4612208486017445126173),(1749,103366643605651),(1750,13651113095330339184727),(1751,139104060399804),(1752,1026942225639727261),(1754,9298248983227028275317),(1755,124806650757288),(1756,8412557571359201657000),(1757,8043618171433854951451),(1758,9298249016208954138736),(1759,981870489063325789),(1760,247606446115881703097323814922),(1761,819723859510845494),(1762,1135007722015465502),(1763,990912327162749075),(1764,65893947393870761792094364),(1765,103367400738063698075312153),(1766,68915671624569631903293594),(1767,1094478076094898346),(1768,16242204855),(1769,6457072074813548347422),(1770,222109200908327),(1771,711651764051460126),(1772,103367622207080622914215958),(1773,76473487395749536770457777),(1774,8855148803289835233310),(1775,2028374673607142817089751238328326),(1776,120410617364555),(1777,8080516174183870578843),(1778,8486430102296889712670),(1779,4192710258614144095408718211193115768867061794),(1780,1139513522210095258),(1781,963853886832238615),(1782,711654509138894875),(1783,963870386016215063),(1784,810742502202146832),(1785,1035926881885814886),(1786,1035927977906790439),(1787,1085495067438088337),(1789,11806492730052850343968),(1790,100953940049925980071526479),(1792,576504185160458262),(1793,91282533493058972573630511),(1794,1966209),(1796,1026942225639252121),(1797,995414824928854044),(1798,1035914785915191329),(1799,1711436585126035516),(1800,1139541005906608234),(1801,12214992912),(1802,103366643671197),(1803,96720780832601883365728288),(1804,14765654105),(1805,1058470171944280203),(1806,846779546430816403),(1807,7896048723000072126550),(1808,87421711753363),(1809,1058466873409659027),(1810,7895994680903451361366),(1811,117570471193471488694116358),(1812,125359023661201),(1813,132506990280849),(1815,14497210513),(1816,1026939476323311761),(1817,125358822367377),(1818,125354862911633),(1819,117653515804703),(1820,963866538195730465),(1821,117570471175457090184601610),(1823,1035948325181448397),(1824,1026940026079535257),(1825,8855419025868774957083),(1828,76473450448211049077776560),(1829,1139543761934311577),(1830,1026941675816779983),(1831,921139219441970303187357696050),(1833,10671538203),(1834,8412557569709464420506),(1835,10603651102),(1836,117110606110860),(1837,125359090770065),(1838,38689869402176441069002778),(1839,4612194976866287083552),(1840,891425031574052344718489354278),(1841,1067478470845169864),(1842,8929210537654111912075),(1843,132506453409937),(1844,12215107614),(1845,255044061059643080644877484079),(1846,16616688732437931716369072554770653190),(1847,108211921663782136048042022),(1848,4125806661722910743014263376384913609589063714),(1849,1139543212648169648),(1850,8043744286519219970071),(1851,16175038609),(1853,132506722099376),(1854,136128068440738034159215693611858126782470),(1855,1139543212178473113),(1856,1932094270068744221),(1857,11585037196439035723823),(1858,111829881547431942942285874),(1859,70729023460506727251017897),(1860,6863008500583537827867),(1861,13429788193594314154028),(1862,8117490716677812420753),(1863,38689869460746878073782314),(1864,1010267275345448851108805279782),(1865,815237854485725320),(1866,13208332681419566997542),(1867,6973711525362110013470),(1868,8855491110951476633678),(1869,64684505060910222651138134),(1870,810742502202245148),(1871,1139540462795194525),(1872,1080962878159519856),(1873,111829881506892948957519927),(1874,9298244509318241558704),(1875,824252750724522122),(1876,1049464069583937707),(1877,108203104088588605979025455),(1878,1053944575439527979),(1879,8855491099955487432747),(1880,86447494243346119557873696),(1881,8855364976073895190575),(1882,981883686357368922),(1883,684613119896707095),(1884,8855473044873370263623),(1885,981886981401468955),(1886,9298240005716868702286),(1887,940910601112712702931940065340),(1888,71032730817082911062605962),(1889,9298140900131283918875),(1890,12281905238),(1891,916151800327122249307646722098),(1892,38690238436166247341867100),(1893,71031291808897980798419078),(1894,120408805466259),(1896,111230030877649032968880176),(1897,1067478468093370536),(1898,100617260548135),(1899,708130115437997659825648148505),(1900,1914086472320417871),(1901,594281947880267333963476230187),(1902,117661704454296),(1903,8855401038963962740880),(1905,1414224295265525810),(1906,125354594410589),(1907,132506453770393),(1908,8486484108109022879815),(1909,6937153602757642903437406078885910),(1910,111225787635561995961163824),(1911,12322934004626561294353),(1912,100953792367916138611220567),(1913,842273747645841542),(1914,8855121769051915493463),(1915,8486466127797655748697),(1916,11584825526706189361181),(1917,11585118260681968443421),(1919,981871590654828571),(1920,1085468127255666827),(1922,684627416971264121),(1923,72542449083416267602313328),(1924,842273746303819929),(1925,12483747926),(1926,6936818045460759527558),(1927,6899798441129537486876),(1928,824256599484997779),(1929,842257802512646278),(1930,1139531116342124698),(1931,1139532216457429020),(1932,842260551895662712),(1933,716152614832619640),(1934,6937183316948720518830955654995990),(1935,91282533141757310917795864),(1936,72846414743955678869184710),(1937,11585037196439035527179),(1938,1085468127255675049),(1939,76473450479738993235148974),(1940,9335137990317962666160),(1941,8892357580805170086086),(1942,2312442299146564760276648040136722),(1943,981899631423742090),(1944,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a3a5dbc0151cbd 0x546554bb9802a 0x277600a89dc977b 0x1e525e7c0151cd5) (w 0x543be4795802a 0x2f5600a8e5c8efb 0x1daa5edc0151d91 0x54775476b802a)) (q (w 0x2fb600a8ed697c3 0x25b25fdc0151e39 0xac46404015802a 0x300e740895292db) (w 0x30ae33e86151721 0x206a618c7310949 0x1e322ebcdef0bae 0x2764253478d825a))) (q (q (w 0x32061bf84a698ef 0x18ba643c02303e1 0x81413546f78dee 0xf0c6fe88e4840b) (w 0x32866ae8e549937 0x32ae1158dc90b65 0x48464a86b10311 0x325669f85388d63)) (q (w 0x203a65bc51d0301 0x62265cc931067a 0x53c6e64cd98242 0x14005810299b7) (w 0x11dc052870899bf 0x5c0fa8c90814b 0x98412f809d0076 0x10c44ef818b0312)))) (q (q (q (w 0x17546394c91858e 0x33c60ff858698e7 0x33fe3828c9106b5 0x85434782eb0371) (w 0x97c0e881d7041e 0x1ca2682c9df04c2 0x63268fc0ef01d2 0x10c433b4d3b8236)) (q (w 0x16c26d9c18d1b3b 0x37361df8dc9841a 0x1f1c13b840b04be 0x20e40884df991ae) (w 0x5545ef48398a6a 0x37f620085b097bf 0x131c0d1888d0f8d 0x243428d89b9101e))) (q (q (w 0x137c3c8886c9bff 0x226a703c67d065a 0x22c40a18d8f05e2 0x217c462890b1c0e) (w 0x674418893109de 0x357c4948dff0736 0x24340d1880f1892 0x17c716c7c7125e)) (q (w 0x98476a889a9c7b 0x9d433b89df1a0a 0x54405b88811162 0x1ca40c8806b0132) (w 0x23144858e3d1a3e 0x38b4032867d10be 0x203a68fcdff1262 0x347c41881971c6a))))) (q (q (q (q (w 0x2b2268fce2d121a 0x357c178889b0c8e 0x14e44978985080a 0x243468f8929088a) (w 0x27a43d04d1f9c5a 0x347c4868e5a9bff 0x20c42018bd89c5b 0x1f1c0d1880f033a)) (q (w 0x14d448689851c5a 0x2f6668f85371a3e 0x26744bc8df91245 0x1a0449487a51386) (w 0x24bc21c8401084e 0x14dc29a8417130a 0x50c4588d1f121a 0x1ca403b888104e6))) (q (q (w 0x203c5ec813f0282 0x1f1c0ce88310346 0xbec49747299c5a 0x1ca63948bd98fd6) (w 0xc3a6fcc4310315 0x19141cb430f842e 0xc943ce4e2d895e 0x391619e8dfa9c7b)) (q (w 0x2c1a723c3f71e5d 0x6d2728c3b3075a 0xc8a72ac07b00ea 0x28fa72ec2b10162) (w 0x102a72fc15b016a 0x32ba55ecabd0e36 0x2c422e6c5ad0b9a 0x25fc6994e6b88a2)))) (q (q (q (w 0x114426d4e798b92 0x3a3e29e89249d03 0x14d2764c3f907bd 0x1a044974ecf8ee2) (w 0x3b8634186969daf 0x2912580cb011705 0x109c77083751366 0x126a213c539085a)) (q (w 0x321c1354ee18866 0x3bae3328530990f 0x22ba77ec07d156d 0xefc7404f03853e) (w 0x109e4c684269e3b 0x14da797c5050a69 0x109c52285050766 0x3cce34089248767))) (q (q (w 0x21d279ac6811b35 0x109c5228e050766 0xecc3d38a448767 0xece70284331dc2) (w 0x267a213ca971e69 0x141477089b910ea 0x1d742e347a78a6e 0x1d761d9895a8b8f)) (q (w 0x257243ac6811239 0x360c2978a4515f2 0x14bc2138a44952f 0x109e54b82850512) (w 0x95254bc64714e5 0xadc05b834f0016 0x2a5e4c28a96856f 0x3cde21c84270ab2)))))) (q (q (q (q (q (w 0x28142eb8b251bf1 0x6c420580710e46 0xad4188826b0046 0x316c32182b70692) (w 0x111420b861f0cde 0x261456685f30baa 0x257c1e1848b0912 0x14bc4ae847f1632)) (q (w 0x1564799875d0766 0x172479b85450872 0x281a15aca45084e 0x21d415a8ed70e5e) (w 0x11fc58c895f1e6e 0x1d74799895d159a 0x109c2ac85b50b92 0x14bc25883b3148a))) (q (q (w 0x352420542b58872 0x73c34087c904e6 0x17bc39788750aea 0xad409384450b6a) (w 0x281c22889e306f2 0x3ccc3ae83c3082e 0x12c421c8a45185e 0x150458c895f17d2)) (q (w 0x29141ba84bb185e 0x3b5c21c852f0766 0x109e4ea8a44856b 0x109c572847f0569) (w 0x2a3463042b58a5e 0x6442eb45f38c3e 0x1c7439684a5019a 0xadc1bf88550626)))) (q (q (q (w 0x12c431f864310ea 0x17cc5228c5b0eba 0x2c6433785d512be 0x122c5ad8a071e66) (w 0x2614617848908fe 0x109c15a895d159a 0x105c2978439088a 0x2d7415ac3b3148a)) (q (w 0x109e17887c8856f 0x8fe123823f0619 0x1352245c5050fed 0x16d44ff8be909de) (w 0x2d4439784510e56 0x281c245895f0786 0x12c45228acd10ea 0xece79983b312b6))) (q (q (w 0x72c0e281c91e69 0x1a0628b8c3c8be7 0x1a046178a970765 0x3b5c15b8a450be6) (w 0xad615a8536856f 0x26e4263864314e5 0x291415b85f3056a 0xade3238898856b)) (q (w 0x303a1d9cd2b0a6d 0xad4702471d8336 0x1c8e28d8534856b 0x2262395c88d166d) (w 0x267c59b472f85de 0xad470285f30ebb 0xefc20742b5948a 0x21d62288a608be7))))) (q (q (q (q (w 0x223629884170815 0x380c45589dd110d 0x257e22884d692b7 0x129a4f1c2b512b1) (w 0xad426f4a0588a2 0x16ac1fb8b54940f 0x17b426f8764948b 0x2a5e140835a94c3)) (q (w 0x2c9625b80d30945 0x1e8259bc2810bd5 0x31864ff8b51856a 0x254a6a4ca5916a1) (w 0x66c5864df9856a 0x381639884a69c07 0x2dc276bcdff0cbd 0x1cc46fc4f33856a))) (q (q (w 0x3cde0cb87fe9e6b 0x1e8264dcc9b0815 0xf2473e4ca99952 0x27fc27a84f109b6) (w 0x1e845ee838106f6 0x2dc21bdc3c31ae2 0x16921e4c5530a9a 0xdea73ec1ab035e)) (q (w 0x11446b883c906ba 0xf0c3d08a9b1cfa 0xf2615a879c86f7 0x239255ec3c31579) (w 0xefc1e18a3518fe 0x6740c48a090d6e 0x1ade210837d056a 0x102c504c99d0f49)))) (q (q (q (w 0x5440aa8e2498ff 0x1adc4114d7186fa 0x315c08d88e71ae2 0x1b2c110825f024e) (w 0xb1c12281fd0d1a 0xd6c044808b064a 0x237c38289df0d4e 0x177c17f82b5108e)) (q (w 0x23941e2837d0842 0x391449a408b8786 0x1b0c351875f00a2 0x14612482c70372) (w 0x222122cdc904bd 0xd6c35281ff00a2 0x91437087870dfa 0x17ac2da89f910e6))) (q (q (w 0x237c045876f199a 0xdf421082b5108e 0x23941e283c1077e 0x2cc447140518786) (w 0x2f7c11789dd180e 0x6444c980ef132a 0x27c44398e151b1e 0x20043ee8e390286)) (q (w 0x6740d181a51046 0xefc1e188e500a2 0x31fa028c37d056a 0x10dc2fc40898842) (w 0x9160c488228117 0x9262228c951ced 0x2652351ce371045 0x208c4f8806500be))))))) (q (q (q (q (q (q (w 0x6843ee837d032e 0x33446598a728d4f 0xdf44708e3500be 0x1e92353c6a71002) (w 0x146474646b795b2 0x1a8e35386a28d87 0x3bc0c8814306f9 0x1a9c0ce88228d4f)) (q (w 0x1eec59e86a30f76 0x1a8c3dd87010d46 0x1b866aa817e8d4f 0x1c066af8c491dcd) (w 0x1d7e705810b1719 0x141c46e80510111 0x1c04473875f0a6a 0x1cc43988c904e6))) (q (q (w 0x27c471c8191132a 0x1f7440088231c3e 0xdf40d281a3033a 0x1a8c3dd86a7056a) (w 0x3d4087405191c2 0x1a646fc402b8056 0xd1474d4089830e 0x1a9e2c685fa8d47)) (q (w 0xa423afc0bf02f5 0xe52148c1c3038e 0x1d6c3d24395804a 0x16dc33d8ed68edf) (w 0x95c1298da28f0f 0x21ce15a89dc8fbb 0xae249ac1591381 0x2ce44dc49c18176)))) (q (q (q (w 0x16d438149dd9cb6 0x2b6619283c88e07 0x2cc62fd84130ae9 0x1a9c2ba83ab0729) (w 0x39821cac58d03ca 0xf0c35b46a785b6 0xddc5198d368d6f 0x62c06e811c9467)) (q (w 0x2da418d411d8312 0x36740c44b3d863a 0x2e3615a867696d3 0x3392501ca031065) (w 0x136a63fc3450682 0x225c659c4510786 0x355644d888f1116 0x20944168cb31061))) (q (q (w 0x37fc3314d719042 0x12ae32284aa9c17 0x328a70ac3f90829 0x328e13082631db6) (w 0x62270fc3e90795 0xfec16a4e258d32 0x28fc274845b07c2 0x282442a4e378a0a)) (q (w 0x107420c871090ab 0x3a365668aaa9c73 0x3a6e31f85410ae9 0x3b5e096832b0f29) (w 0x3b6e15a82810f39 0x68c79cc32b0791 0x1ed43fc826d1e77 0x20f40a8888700d6))))) (q (q (q (q (w 0x1fe279ec07700e2 0x221c03587b51e76 0x1dc038883d02a2 0x1d743408acc9e7f) (w 0x3d0414088989e83 0x14da7a0c8930c96 0x226420b875d1a7e 0x17fc5348eef1996)) (q (w 0x254c39088931e82 0x225a7a0c88b112a 0x13643ca85b51b9a 0x13e419b86630a4a) (w 0x1cdc3c88f41113e 0x46c445895309be 0x188c5b24dcd911e 0x2bdc4dd8be89e83))) (q (q (w 0x18bc27785350a6e 0x223c44d84511aaa 0x3d0444f86150c5f 0x226c44e89e508a2) (w 0x3cfc6e6863f0c8a 0x221c4478f3d056a 0x1f408d815102a6 0x1dc038883d0ff2)) (q (w 0x376230ac06b0f6a 0x227444d862f1402 0x254a317c12d0996 0x227a4ddc37f1862) (w 0x226c31784511e82 0x222c4dd88950c7e 0x226a317c2b5113a 0x26ec44a863f0f26)))) (q (q (q (w 0x13bc282889f066e 0x224c317888f1306 0x22740c880cd1116 0x1c845d0462f856a) (w 0x1adc2da895319c6 0x99c44b8d19111e 0x221c1918b13041a 0x222c15a8d4d0c5e)) (q (w 0x1ac3da87f900fa 0x27946b687d7191e 0x20f430a819101f6 0x9aa30ac07700e2) (w 0x1e4c44e462f9aea 0x280614085ce9307 0x227c277832d1305 0x26ea4c1c6150a36))) (q (q (w 0x18fc44a82b51a9a 0x345c4c1889b1863 0x35b407d80a913ca 0x64403b883d019a) (w 0x1f4445807100d6 0x2792054c8870c2a 0x376444e49839862 0x338e15a87a29863)) (q (w 0x18540548077102d 0x226c3968c308153 0x1f5c4f289830f46 0x3346b680fb111e) (w 0x358c03b82b5107a 0x2a40a180710322 0x1f444588930c2a 0xc40498cb68153)))))) (q (q (q (q (q (w 0x18561968e0a8127 0x26f240bc6231659 0x260e1ad827904fa 0x26f62718d3509cd) (w 0x1824310839319d1 0x24843d1853d0eea 0x29fc02685b3056a 0x373c39e82951252)) (q (w 0x7ac48c8c710636 0x2dc2026c1e90f66 0x23dc22883938a7a 0xad40ad88e71252) (w 0x1cf432486430c42 0x88c11489211a12 0x7ac48c804d0456 0x3a82026c1e90f66))) (q (q (w 0x134618c343068e 0x11245b8404d83c6 0x248439e853d017a 0x24641918b130452) (w 0x2ca424f8b70996f 0x3654490853d12c6 0x65c65b811b062a 0x24a46de8f07105e)) (q (w 0x190c54688e71256 0xb4c324880d056a 0x24246dc8ea10682 0x1340f481e3039e) (w 0x23da65bc1eb1232 0x9341288de31806 0xd144068197056a 0x32dc0f489cf105e)))) (q (q (q (w 0x345c17283229a2f 0x1eca126ccb7049a 0x1cf265bc24d03d2 0xc6a68bc1470296) (w 0x3466126822305ca 0x24a2025c04b0635 0x190c47384eb1cd6 0x56c47b84f90c92)) (q (w 0x34646dc804b0e7a 0x13449681e31212 0x345c406811b049a 0x38f2025c1e9196e) (w 0x1f143d982b5033a 0x184022826d105e 0x14025826b00e2 0x1dd4763404d8452))) (q (q (w 0xc443d18c3f049b 0x13ae14a89f504d6 0x9366ed824d0f45 0x20bc46a819d16f9) (w 0x1dc03d811b077e 0x9341158c570b66 0x1e724faca7f1232 0x1dc4178b7d833a)) (q (w 0xa1c3e289f5064a 0xa540e084eb04da 0x94c2d6824c89d7 0x3a84111826b04a2) (w 0x29fc32488e709d6 0xa5402586430c8e 0x134158873d0556 0x12e02582e9056a))))) (q (q (q (q (w 0x2562026c64911cd 0x11439e424d8336 0x3974191804b0042 0x6744c444eb8096) (w 0x1c43e282b5105e 0x9ac4b6806104da 0x33419284eb05c6 0xb9c18d42e38096)) (q (w 0x932171c04b05c6 0x1cf407587e9056a 0x3a9c41780cd0042 0x12e171804b0452) (w 0x202a126cd490c11 0x1692171c92709f2 0x39d441242e78ede 0x22ca275cc43094a))) (q (q (w 0xcf43ce45a585e2 0x1dbe15a86f10ff2 0x1dbc15a87811cad 0x309c633476f8962) (w 0x2afa3c0ce2f098e 0x25b67178e5b1672 0x1dbc39884eb0e51 0x130425882b512a6)) (q (w 0x26260cb89a28edf 0xde4323876f13c9 0x101c5a78bf3185a 0x31ac4b6878104da) (w 0x261420284c1086a 0x1dbe0368e5b1c5e 0x249440589891245 0x1e0647a8927105a)))) (q (q (q (w 0x1ff44028c910fe1 0x26264ef82610352 0xcf447e8c751069 0x19dc218879d1312) (w 0x166c40b4989856a 0x148c26a8833106a 0x199c68f805108a2 0x27fc398825f1312)) (q (w 0x19dc3d0895313be 0x1e0627782b50f02 0xbc44fac6431035 0x190c4514abf9066) (w 0x65c4084c2d832e 0x2afc61689889923 0x26dc3b78781024e 0x12c4635896d04da))) (q (q (w 0x49c72d8e2f0982 0x22ba3b7c06f00da 0x170a3c0c8f7026e 0x8bc604496d87ea) (w 0x1524273498997be 0x15263098611063a 0x184e12b86690bb5 0x1e1a55fc2b505cd)) (q (w 0xad45504c09865a 0x7042ea8a2e9543 0xe461c885748bab 0x254a2bac9ab1df5) (w 0xa246374c2d8cf6 0x345e17d87c8996f 0x18c25dec2b51779 0xcb430a865f08fa)))))))) (q (q (q (q (q (q (q (w 0x25da318c4df0f22 0x39b40c44d199b3a 0x37417582ed0652 0x19dc4ac879d0862) (w 0xbc44974d1f856a 0xf6411685b29a6b 0x279c4b38a88845b 0x28fa1ecc42f14ee)) (q (w 0x10be005815b16da 0x26024b3c02d0229 0x32d24c0ce730412 0x146c29b4cb58502) (w 0x353604c86909a93 0x2b025fbc0b717ed 0xeee08781130776 0x33ea560c0491c8d))) (q (q (w 0x131c40c4d5584da 0x8bc6734819898a 0x35d60ce818a99cf 0x39cc21e808b16a9) (w 0x31dc612408b8b92 0x21f469f443d81c2 0x34fe14289f698ef 0x36761558f2504d6)) (q (w 0x1eba6e6cab904bd 0x23226e7c82f199a 0x235c46988d11d0a 0xad44dd4ddb9196) (w 0x380615a8e009377 0x20bc41a87330bd1 0x39761bf8a049c8f 0x37f2021c3fd0085)))) (q (q (q (w 0x8a46ce43fd87ee 0x23e44df88f49bfb 0x1e72305c60b08a2 0x37fc55d49bf956e) (w 0x20ac515824c9bff 0x8ac2d6424d9062 0x39d64a487a29457 0x20d2763c48508d9)) (q (w 0x3c1e45a881319b2 0x110421a88cf06ed 0x3cfe210840c9e7b 0x179a678c3a519e1) (w 0x232a7a0c39d0742 0x33927a1c8a1189e 0x15d45914e879d0e 0x2c8e08d817a8aeb))) (q (q (w 0x1e9a0f7c02303dd 0x112425047a78866 0x1d2e3a588209e8b 0x33e24a6c1c71299) (w 0x2b3469b487190e2 0xac47884f478a0a 0x3d161bf8f449e23 0x3d2607a81e705d1)) (q (w 0x220c2448495171d 0x156476944898a6a 0x28360318a0c892b 0x322a5c7c2751d5d) (w 0x5547874c8b81ea 0x334e1138cd29da7 0x2d62787c43b1e79 0x64c5f64b5986e2))))) (q (q (q (q (w 0x14362868c3c8327 0x27225f6c6831bf5 0x1a0c72249c9880a 0x30f60058e5e8d07) (w 0x28aa34ec00b0d39 0x360c63b47dd8fba 0x2c8624d8b2098ef 0x34ca6c1c49b1591)) (q (w 0x251c5fe49ed93da 0xffe1b583fe928f 0x1ac210fc1ab043d 0x14412246b1832e) (w 0x28360028a0c848b 0x525edc67b17b5 0x3cc71640158cfe 0x2961b080a497fb))) (q (q (w 0xe52275c49309d5 0x2c4c443958512 0x34ce15a835a9313 0x205a1ffc37307fd) (w 0x19f430a46798cf2 0x19f60ae8e648c2b 0x29222e6c22b0b99 0x152430f481784ae)) (q (w 0xd1c1a18db68a93 0x391622d8f469bf7 0x10e423f8c2f1631 0x397e44189d512ba) (w 0x13de27b84f30e19 0x326c2068ee911b9 0x20ac6f28a229ccb 0x3ba64118833105e)))) (q (q (q (w 0x3cf64128a671065 0x1ef447b8eef11e5 0x12c42524f4791ba 0x3d365048eee9e97) (w 0x17ca76cced90f49 0xfdc1ee45f386fe 0x29643058a1487bb 0x316c4fb460b9952)) (q (w 0x316e5428d12942b 0x135e26b87350311 0x29142fc8ea90be9 0x22ca2e5ccc90b96) (w 0x228239ac7d905f6 0x3aa641088cb026e 0x2e8e5d18dbb0311 0x2021f2c04907c9))) (q (q (w 0x23f26ddc0070016 0xafc1544d579aae 0x169444342a985c2 0x3d3e6f68794857f) (w 0x1eba2e5c5cb1789 0x22d27a8c82f0502 0x285e50b87fb067a 0x34fa7a9c2f11265)) (q (w 0xdfc2504d3f8512 0x16ac24a85b29eab 0x37462ff8dd0892b 0x23527abc49b0e01) (w 0x3844154eb99d72 0xb408b4f59912a 0x333c6868f58805b 0x12846f284a30942)))))) (q (q (q (q (q (w 0x305c121868c9a1b 0x3d661ad81f90cc6 0xc2401d8239043d 0xbec419421f8616) (w 0xcac5104f5b8f9e 0xa1c6764f5d8fe2 0xd2453c4f5f8506 0x3d8e0a78d629ec3)) (q (w 0x5f418e8491018d 0x12460a38d22818f 0x29e428d8bb1018e 0x2772063cf5f1ec2) (w 0x20ca063c0c71052 0x396c2778bb18f26 0x3d9641a88291062 0x31a46d580ab021d))) (q (q (w 0x38d43f8833d1eca 0x348c01788351052 0x38d41a84c699ebe 0x31c0e0882918d2) (w 0x31a61fa8738818f 0x1bcc4168afb1cb5 0x209408984f9130a 0x46c0ad80b10156)) (q (w 0x208469188351052 0x20c27b2c06f105e 0x3d946928c331762 0x33b469188350446) (w 0xd1c12b83251c56 0x2ec67ad87f119da 0x16d471589f90e65 0x3b243d089e90cc6)))) (q (q (q (w 0x396c59c84ef0ee2 0x20d419280611052 0x2ec41a182b500de 0x14c1f049f99eb6) (w 0x1bea021c04300b2 0x1841f287711b8e 0x20a403380970062 0x131429a40539b46)) (q (w 0x110469583dd0ee2 0x1bc414804300a6 0x110476740439b46 0x13e46ff40539052) (w 0x38ac2da8e0a80b3 0xcf427c8dff105e 0x25e6d18825105a 0x20a404b89dd1069))) (q (q (w 0x33cc6934097856a 0x27e40218067012e 0x31a021cf5b0fe2 0x1d5a04bcf5b0386) (w 0xf7641480c79672 0xf7469584c500a5 0x20a44168059104a 0x20d419e882f056a)) (q (w 0x296452b860880a7 0xa5415788310f42 0x25d46ca831b0a76 0xad417f825900a6) (w 0x3d7c141828b13ba 0x34946ff40539052 0x20d415a8315064a 0x20a477240598686))))) (q (q (q (q (w 0x105c0638824855f 0x46c15786870de6 0x20bc13680590646 0xc94414876f1042) (w 0xd0c41a882d059a 0x39a202cc28b1ebe 0x1644ba8d95151a 0xa0c7af80530686)) (q (w 0x9643f880430516 0x10e04b8f5b05fe 0x25d46088c711ba5 0x39a2029c2ff04b2) (w 0x1bc41040598556 0x1ccc41682b50d6e 0x25c74b8053106a 0x8340a788250086))) (q (q (w 0x3a5c02c831b063a 0x1242029c043012e 0x375c1dd42cd8516 0xc740be8057055a) (w 0x30c02982cd02f2 0x3a5c5688f5b1052 0x374a029c0970086 0x14c0bccced15a6)) (q (w 0x10c04b8e9715a2 0x43c07a8e6880a7 0x2b440a386fb02fb 0x37a2166ce970186) (w 0x20a404982cd00b2 0x5f202cc0c31d2e 0xb446f48aaf0052 0x368c0e38d090186)))) (q (q (q (w 0x31dc0188d668127 0x374a0bec8290a3a 0x164049817d18da 0x5e474b8ad10186) (w 0x10c74b805315a2 0x2b2a021cf5b012e 0x14e28d872315ee 0x2e4c6b28acd1c61)) (q (w 0x24e79a8c4080b3 0x1e4a04bcf510f39 0x1e4408f40c3867a 0x1fc4277882d09be) (w 0x20d4417867b1892 0x20ca0bcc8291372 0x20d441884ef0186 0x31243f8863f1372))) (q (q (w 0x13bc061417d9052 0x20cc62487f1106a 0x20c4166c8291372 0xf7620b8cca85a3) (w 0x1fc456485b51981 0x1e443d2899d07ba 0x2084320882309be 0x5f441582d11406)) (q (w 0x20a462489b9106a 0x398c6c143e589de 0x20a41f2843316ba 0x190416843e582fa) (w 0x25d46198bfe8923 0x20ca28ec81d024e 0x127c15446879446 0x14740ec8687070a))))))) (q (q (q (q (q (q (w 0x37b409586431036 0xefc26a84d90236 0x2094277881f168a 0x17fc62487f10ee2) (w 0x5f44158c2d0e6e 0x1e943a786770dde 0x26e441a882f0cf6 0x208c16883e51052)) (q (w 0x764343412b8922 0x1d3c0be882b13ea 0x20d4417867b0f4a 0xb441f288291372) (w 0xf146a68d288553 0x103420787af1c72 0x2bec1bb84731e9a 0x209c40a881f1052))) (q (q (w 0x136401f8a4c8a3b 0x3d3c5108ba7047e 0x147440e83371bda 0x206c34381d503ba) (w 0x379415481270c86 0x1244411812b1042 0x20942778827103e 0x1c8462487f10ee2)) (q (w 0x5f44158c2d0e6e 0x19dc34d84df0f22 0x20bc33d87a50e9e 0xf9441489b9106a) (w 0x4ae1f2817905a2 0x137c3b28f510bd9 0x20820bcc82f0cf6 0x208c0bc8e2f1996)))) (q (q (q (w 0x20cc2bc8c2d0e42 0x21f4320882f1056 0xb441f2812b082e 0x20a44dc883502fa) (w 0x1ebc43b882e8257 0x15e44b58cca82f3 0xefc29d850e82fb 0x26743a784090ace)) (q (w 0x20a40cb880683ab 0x9de13b8bce847f 0x2f72154ca63112d 0x318426a42d1856a) (w 0x147615a8e6a8923 0x2e7a33dc2b50f49 0x1d3c33d4687856a 0x1d5e1e1840a8de7))) (q (q (w 0x25ae1bf853d1695 0x255a4bac5b719a9 0x2fdc18d4957856a 0x126c14949f5863e) (w 0x1fea24dc1c50392 0x26e24fcc1231bda 0x65c501c51b100e 0x27e44524a218256)) (q (w 0x276459249f99702 0x2b2e19587fe93b3 0x38434c8d6f1115 0x3cea568cb2912a6) (w 0x85c3ca4afb84e6 0x2e7e0e68b709703 0x1ed25d8ca091cc9 0x6743de4bcf833a))))) (q (q (q (q (w 0x3046744888e97ef 0x31b649488770f8d 0x105c20085e70d2d 0x379450246978b6a) (w 0x33ea502c8251062 0x67467f4cc18512 0x230c15a8ab90f8a 0x25a461c85b120e)) (q (w 0xbec3ef4097856a 0x2fb45744cd591f6 0x20444b2880897db 0x253c4154cfb901a) (w 0x33ec0cb8833105e 0x282a691c7a31292 0x282e41788331bca 0x349641781971019))) (q (q (w 0x349e45181971cd1 0x2cda57fc2b515fd 0x2a4c29a4b378842 0x2462521c1c71486) (w 0x24a447b89211d0a 0x9d42f54d2991ce 0x105c5fa85389a9b 0x34a40368efd0bd6)) (q (w 0x1143ba8a3502c2 0xad432487a30f4a 0xc7c18d82951aee 0x16d4127834718e2) (w 0x290c28d85050c8e 0x12341a381c719de 0xd1c0e38cee9acf 0x345e68b87aa9aef)))) (q (q (q (w 0x3d0c4648e6b11ad 0x245c0ed8ba49b47 0x984491890310ae 0x9d4588852509b2) (w 0x277c210841d14aa 0x19dc0938bb10e6e 0x192408d82b512a6 0x24a473588f694ab)) (q (w 0x9ac6d18a5511ce 0xad40b0864905ca 0x31c429384ef05fe 0x149e18f811b0636) (w 0x11bc2938045063d 0x94c127851318e2 0x14142468d671aee 0x93e1a38a430a36))) (q (q (w 0x23d446e896b11e5 0x2f5c654446f91f6 0x93a246c4511cd6 0x190c1a38bc30c8e) (w 0x35142cb8538849f 0x20cc25b87ce8a4f 0x1fb44ee87c88b2f 0x290e48881a10346)) (q (w 0x8f404d82c3172d 0x1c140b6816b06b6 0xbec3e6409b8d5e 0x5b610a86de82d7) (w 0x3cba06dc0db0539 0xfcc2cf423d930a 0x7d42b4429d87d2 0x26143d542c383fe)))))) (q (q (q (q (q (w 0xd6e3d787bf0336 0x1abe456853d1155 0x1aea52acd0f112d 0x9ac09346bb842e) (w 0x304c7288376972f 0x304e624853697af 0x28222c4c7550b11 0x26041474d0f856a)) (q (w 0x1d343564d459ce6 0x103c36f87a30b3a 0x8826b3c37f1412 0x25ec58946d78dae) (w 0x17245f18bc49aef 0xec1c18708978b 0xe7422b844f1b3e 0x14f4292840f053a))) (q (q (w 0x26741e1875717ba 0x254c39b87a50eb6 0x16ac56d85b2853b 0x1f140ce882e8e13) (w 0x2f3e5e7881a95b7 0x2f8e3d587bf0e01 0x384a6d1c19b033a 0x16dc48f4dc7833a)) (q (w 0x375e17d87e49ba7 0x2326ffcc890ced 0x387c1e587c107de 0x294438c82c303fa) (w 0x18342a984550d22 0x86418d82950c12 0x37fc0d5820d0b3a 0x1e8452c87a50e9e)))) (q (q (q (w 0xd7c3ce8325058e 0x7f667f8830811b 0xd7c046890b10be 0x7f2046cb170cee) (w 0x115461c41fd918a 0xb0c1068a510636 0x1e943a7853d1772 0x20aa1afc7a114b2)) (q (w 0xb1c33b835f19fe 0x1d6c73e879d064a 0x62440f435f8f4a 0x91433b81fd06be) (w 0x27443d2875b1cfa 0x5641228b17011a 0x1d6c265811b029e 0x83412f408d8f4a))) (q (q (w 0x1e74192831f06bf 0xad433b89df024e 0x139c763825487df 0xf3c1f78b170a0e) (w 0xad4046877700f2 0x37e434c86a50026 0x190c03d81270c8e 0x2d7c2b4408d880e)) (q (w 0x2ee42cf825b0b6a 0x1f0429e8b3f077e 0x9b455c82730f8e 0x1e943ad874f011a) (w 0xad403d81270c8e 0x9cc67f408d8c86 0x1f0c416819d079f 0x234460890310ae))))) (q (q (q (q (w 0x49c03c82b50cee 0x38946fc408d80f6 0x2c5c352c11b07df 0x23161ea8777029e) (w 0x20d41ec8709105d 0x1ebc3f882731286 0x29fc2d58559118a 0x53c20b8b170c8e)) (q (w 0x2341ea87771676 0x190c15a807b024e 0x2022046c06900f2 0x2321ecc91f067a) (w 0x2852046c005000e 0x11444e6470993aa 0x20ba462c60d0c12 0x16b42da85e91186))) (q (q (w 0x277c3b2825f041a 0x2e0c33b84df00f2 0xe3c1da8127156e 0xad42c9807b06d6) (w 0xe3e2bb864314fe 0x22fc42988ff079d 0x36b446f43b58f82 0x154c2a688ef1216)) (q (w 0x942198f208b27 0x23be0468647071e 0x1ef43e48a670f95 0x274679e8834939b) (w 0xba46dc8b5d10e1 0x216401080230be2 0x334c43d85570866 0x191c53f808d071e)))) (q (q (q (w 0x20921c7c8ef0c86 0x182c3d045f197ee 0x24c477689228c17 0x208a42cc91b125e) (w 0x22e442383cf00f2 0x19dc09387bb00a2 0x1ec3d08a590b26 0x21ee321808d056a)) (q (w 0x23be3e08e850f85 0x1834477819d1a79 0x20b250ac5f108a2 0x299e41588251d0a) (w 0x3a14460885719fd 0xf3c3de43b5876a 0x299c1da884b1176 0x21ec03c82b5142a))) (q (q (w 0x164c33b8ab7024e 0xad403d87a114b2 0xed6321808d0c8e 0x217c394807903f9) (w 0x19dc55b8127076a 0x1ec3d08a590b26 0xed60468643056a 0xa54010802305d1)) (q (w 0x79c0f743b5876a 0x26dc7b041ef85d2 0x16b465780790ab2 0xc945b383130f3a) (w 0x21ee55b8005056a 0xc7c1df811b1d01 0x17c41af88bb8b66 0x2adc09380510e52))))))))) (q (q (q (q (q (q (q (q (w 0x19dc4ef89530e6e 0x1ec1da887b056a 0x234321864714fe 0x19dc4ef835e9183) (w 0x22ec42f81fc86bf 0x16d408d82451da2 0x23041af85ad063e 0x1a6433b8ab7024e)) (q (w 0x137c3b289530e6e 0xad43d08a590b26 0x29fc03d83b510f6 0x1e404686430c8e) (w 0xd7c01081ee86bf 0x10cc0f7c64700f6 0x6244e8883086bf 0xc9418f811b048a))) (q (q (w 0x1e843ce869914b2 0x91632182b512a6 0x1c046d185a706b5 0x1e41228b17131a) (w 0x26042d482e9052a 0xfec14783e30402 0x126c2fa826d04a6 0x841af8b3b0bf6)) (q (w 0x7bc1c7808d000a 0x23bc3de408d80f6 0x1fb46e5883283df 0x806475892f11f6) (w 0x9163f6819b1065 0x19da046c0690119 0xa0479d435b879e 0xaee32182ba86bf)))) (q (q (q (w 0xba21c7ca771e41 0x331c50842bb8576 0x191c5ae8b390a72 0x8fc53c8007086a) (w 0x1d021dacb170c92 0x1a4031849b832e 0x18b2034cb17076a 0x288c350841d03a6)) (q (w 0x348c406837f1996 0x1fcc5f98ac91012 0x1e943a78a350ffa 0x103c5f88b98876b) (w 0x2a7429283c3026a 0x148c39483b51016 0x37e439087310e6e 0x1fcc402823f056a))) (q (q (w 0x12c458b8b390ffe 0xed653c85391922 0x3b3a2d3c37f1445 0xdfc0ea462d9672) (w 0x202c31f88090af2 0x1e944ce840b0786 0x8fc4ee82b51922 0x20343f88b1714f2)) (q (w 0x396c29c87ff082e 0x2c5c53c823f1c5e 0x349a0eacb330cce 0x21ee3ff87f100d2) (w 0x22ee5898c8d18ad 0x10f2460c1c3158d 0x1944509443d86f2 0x1d02508c2f705f2))))) (q (q (q (q (w 0x2842509c0f901fa 0x201426f87650f22 0x188c33f87fd0fe6 0x11343228800942b) (w 0x1a4c3a381cd16e2 0x19e416385c10b06 0x1ff43f988050f26 0x7fc3118bdb0cfe)) (q (w 0x188c4b2867f0ca6 0x19fc2ef8cfb1cea 0x17b2400c8110c46 0x19fc2c083a306a6) (w 0x1b1c43c81cc8747 0x1eb45f587ff0d1a 0x342c3168417138e 0x1fcc40288070a72))) (q (q (w 0x1f346548b710582 0x285423984b908ea 0x19e43b285c10746 0x200425884df0f26) (w 0x188c32a867f17b6 0x32d43d643a39022 0x196c4038e5b0a6e 0x19fc26f876509de)) (q (w 0x200c278858288eb 0x13043298c1505ee 0x202c29a84b1130a 0x201c23a87870cbe) (w 0x13bc2ff87fd0fe6 0x19fc26f87910f06 0x5ac40886230746 0x2acc2d643a39022)))) (q (q (q (w 0x12e63ee8d9488eb 0x160e29b8e410a69 0x196e1e1812d1d01 0x19fe07f80fb0e85) (w 0x1f760a0813f0e85 0x2e7a400c2810f85 0x1a3c58a87450c52 0x333250ac3c50786)) (q (w 0x367c42b471b8e36 0x18c253bc1ab035e 0x308c30186318efe 0x16dc14b85a110ba) (w 0x19dc34d8bab0eb6 0x18c254ec32d0f0e 0x4dc27f46319846 0x1cec14f8a991df6))) (q (q (w 0x19dc34d8c230c62 0xbac30a83f1065a 0x180c35485e889ff 0xa5c2d0885d153a) (w 0x1a6c5d5875b146a 0xcb43c3847d0cee 0xa5e2db861507e2 0xfc414b83a51739)) (q (w 0x28d45b985e905da 0xcb43c3847d1756 0xdf214bc5b70c2a 0x1cc430084a10c8a) (w 0x133c20683ca874b 0x24741d2860d163a 0x1c441d083a70af6 0x254c390890f118e)))))) (q (q (q (q (q (w 0x1e8452c8bab0eb6 0x1e1c23e85df0a52 0x86c2db8615065a 0x161a10dc7191166) (w 0x86c1b283eb0a7a 0x18545d5875b0bca 0x14a42db86311846 0x218c13d88b30bbe)) (q (w 0x236210dc90f04fe 0x13fc71c883300fa 0x49c14f821b0eda 0x9d454e8c230c62) (w 0x243c4638863052e 0x1e1c23e85df0a52 0x24942db8615065a 0xdf210dc2eb1166))) (q (q (w 0x24bc324896306fe 0x73c0f5891d0c86 0x236449282b504d6 0x20cc106826d00fa) (w 0x2d0417041eb94e2 0x9b408d826b039e 0x9fe33b86ef113a 0x29c4419806b0f91)) (q (w 0x69407487ec852f 0x1c43a1879d0322 0x7ac13f436580ee 0x20cc15a829706ca) (w 0xc1c08d8a71041a 0x1d0a0f5c8b3060a 0x1546ad427f80ea 0x2e4c69580531cb2)))) (q (q (q (w 0x39b2029c51b0a6e 0x8ac25c405585ea 0x357c3b88ee6852f 0xd965428ec0860f) (w 0x9b41d2cc950a6d 0x9261368248874f 0x9cc4948e670f8d 0x2204486826d04ea)) (q (w 0x1a044c28e7e8797 0x1c04407833d1262 0x365a25ccbd9121a 0x26dc46b8c6d0c8e) (w 0x24a45ec890d13ba 0x203c78481fc89ff 0x24c449e833d1162 0xf2c3ce84b909fe))) (q (q (w 0x217c49782f11136 0x19dc5ec88811216 0x137c37e87a5146a 0x31da0fec729056a) (w 0xf2e72d8e2f0ede 0x4c459480a109b5 0x5ea25cc9530e6e 0x444697808f0a16)) (q (w 0x31cc5e1408f817e 0x191c44d44ff9a8a 0xbec3f5450b9a6a 0xfce1f985c48a53) (w 0x16340f282891661 0x163628284e68b0f 0x33622e2c5731a59 0x2a222f2cefb1356))))) (q (q (q (q (w 0x2fbc4f646019c92 0x18c60e782348c2b 0x1e52354cd970bd9 0x3640c64719856a) (w 0x2e2416487868e77 0xe3463d47959846 0x217e6878cfc8f43 0x1d72440cc6f18fd)) (q (w 0x32e244dc681185e 0x26ae48689b91892 0x105c2858d9712e9 0x198c5958b0292eb) (w 0x29c628d8af693db 0x2a2629a848f0225 0x14a648689850a51 0xea4140806f0f8d))) (q (q (w 0x137c3b281fd125e 0x142c48d87a71252 0x2f6254ec5b5056a 0x2ade4868ab3930a) (w 0x2adc1b88a9d05a9 0x26c1854a9d8a62 0x22c450d812d1dae 0x19dc34d87291216)) (q (w 0x26e4078d35056a 0x7f403e8c751061 0x141440788f90e52 0x19dc2188a9d0a36) (w 0xa043544677856a 0x19dc20b84350f8e 0x1e9c49484df0eca 0x3b6233bc2b50a16)))) (q (q (q (w 0x19dc46b86a9856a 0x29a420b850b1236 0x27743f5490b9a6a 0x24342bc82fb18da) (w 0x19dc46b850b1236 0x1d943f5c92f0bbe 0x360a50dc2b509be 0x335a54ec36b0ba6)) (q (w 0x2f144918a690786 0x19dc46b8d3514fe 0x23e4390850b1236 0x1fac49446778a0a) (w 0x254c48585310cee 0x19de15a84df0eca 0x242c4978a9d0a51 0x286c49486770a16))) (q (q (w 0x14a41b589aa8cef 0xad4394892f0f3a 0x14a629b8c7704da 0x2aec04d8a2b1245) (w 0x10143c889ab11f2 0x137c1b585190a06 0x13bc2948929156e 0x142c53f81fd0a6e)) (q (w 0x26e33b8931056a 0x248c2e782971161 0x1d943e389750502 0x24a455b84df0876) (w 0x142c53f872903fa 0x26c33b8931056a 0x14a421c8ab28a53 0x29a204dc90d0136))))))) (q (q (q (q (q (q (w 0x105c21988d71996 0x254c390850b1236 0x27b2294cd35056a 0x1bf433b89310e52) (w 0x13bc15a84df0f22 0x14a604d85290a62 0xcf4407870117b1 0x19dc498890d0a52)) (q (w 0x22c414b88588a53 0x29fc39481fd0b9e 0x137c3b286771262 0xad428585291252) (w 0x365c59a876c8fd7 0x29fc0fe82971246 0x142c04d86771262 0x14d2285c5291252))) (q (q (w 0x203c47c876d8a0e 0x1ac4188cd912ee 0xa043e3850b1162 0x26c39481fd0fd6) (w 0x19dc4988c2d0d32 0x3cfa04dc5291252 0x2ae44bc41fd8e36 0x13a41df8b1a8a17)) (q (w 0x46c78a85110892 0x5a40b386f88a53 0x5a619b879282cf 0x29ca33bc6230f0d) (w 0x190404d471b8c92 0x1f1e13987aa8e53 0x33f23f5c4331489 0x19243eb480f9412)))) (q (q (q (w 0x21664da81909063 0x173a418ca6f1061 0x17b2458c281033a 0xa043d548d786b2) (w 0x214629e885091f3 0x17246068af90991 0x243663085249217 0x13bc28d87cd025a)) (q (w 0x220c3f387df0a6e 0x1fa43ed88311216 0x248e31f809a9237 0x2c02494c13f0fa5) (w 0x12dc47d492f8a0a 0x129425384510fbe 0x1e9c72f875c894b 0x34441849318a0a))) (q (q (w 0xdb41d7838e92eb 0x1dd4738438f8b2a 0xcbc14d830a8b2b 0x25d64ba8dea92ef) (w 0x2b7a307c60f0135 0x108413b49ab87f6 0x20cc6488c0284ef 0x51c4088f1913db)) (q (w 0x1d43a1815b11f6 0x46c5b44a09856a 0x324415a81511066 0x286e0a381511066) (w 0x20ca13fc07b04fd 0x20ca522c07d0316 0x2ace15a807d12b2 0x6741368e3d18e1))))) (q (q (q (q (w 0x1d403d874304d6 0x1bc3e4807d1066 0x130408a4ab7856a 0x38406888eb0fda) (w 0x43c3f64ac7815a 0x1bb434c8a450332 0x323c0568ac705c2 0x1f44198323052a)) (q (w 0x80c0e7806f0f92 0x1d403d87431436 0x66655b81e3113a 0x191455980e111d5) (w 0xd144198c871922 0x366c44e807d04a2 0x31c41918c510562 0x66613f81991436))) (q (q (w 0x9b413fcb7d0f91 0xc7c192826b00c2 0x1bb615a80711066 0x38ec3ce827914f9) (w 0xe4431890f118e 0x7ce15a819d03e6 0x6740f989d30315 0xc7c1928323052a)) (q (w 0x73c44e80711066 0x140f880610f92 0x23ea0f8c6ed15ea 0x7ce15a892516fe) (w 0x2992376c26d04d5 0x20cc2ff89e301c2 0x1f224e9caf5113a 0x20cc4e9819d00ce)))) (q (q (q (w 0xc8c0f8897b00ee 0x20cc033827e83e3 0x301c0f486ed00ee 0xad400381f1064a) (w 0x31c43a1427f863e 0x195c14e46ed84fe 0x1824431890f118e 0x167c14a87a30eea)) (q (w 0x1e943ad853d0786 0x13bc14e49d3856a 0x16d44e989330cd6 0x243c46383c30b3e) (w 0x1e943ad88d910c6 0x247429e86090c42 0x1e8c3ba81f10136 0x286e15a82950332))) (q (q (w 0x249450d8a3f11f5 0x66413f87430176 0x19a433189329437 0xdfc475848709de) (w 0x28ac1df85b5081e 0x1e4450d8d151a26 0x23644a984df0e42 0x7c453f8199123a)) (q (w 0x1bb4192827f0e86 0x2a14492427f856a 0x66446c893313a6 0x1c44f6466391f6) (w 0x23ec33183491022 0x247404d831f14fe 0x198e15a827f03e2 0x4ee55d813b1639)))))) (q (q (q (q (q (w 0x6405081fb149d 0x258c6bd82370f3a 0x3394419819d12b2 0x3c0403887c9039e) (w 0x24ac0308dfd1a7e 0x1634499862b0276 0x1d6c30686090892 0x1e943a687750f22)) (q (w 0x249429e87a309be 0x324c19286631c36 0x9fc01c8c51063e 0x218c48788c7052a) (w 0x29fc04d891d1222 0x2dc201cc2b503e2 0x1d6c2cf8bdd0cae 0x4ee15a83c30f4a))) (q (q (w 0xe0c3678c3b101d 0xb9c10e8cdd0daa 0xad43d1874d0786 0xe601c832283e3) (w 0x314418f83471b35 0x157443a88fa843b 0x21d430642378072 0x157447d87a30eea)) (q (w 0x8ac19182950072 0x323213fc2b50136 0xc8c48881c11ac6 0x18ba331c22b063e) (w 0xc8c18f8d9b04a2 0x9fc331822b18a2 0x14ec11580390a86 0x314410e8d9b0b9a)))) (q (q (q (w 0x191c603427f8456 0x1dc4d245439b76 0x18fc18f83230a86 0x9fc01c8c6f050e) (w 0x324a13fc22b0332 0xe431f827f0c8e 0x6745b4427f8456 0x20cc13f811b056a)) (q (w 0x1dc78c45438f92 0x1a6464881888c5f 0x19c3a1814712a6 0x20cc022811b0a86) (w 0x150e15a827f0c5e 0x1adc20b842116dd 0xad449288fb03e6 0x18fc61e81908c7f))) (q (q (w 0x2364317820d04ce 0x1dc3a1854300fa 0x18fe03587c900e2 0x198e51f80bb0eb1) (w 0x24cc4378c131b7d 0x10844958cb7043a 0x8dc0f98bdd082e 0x30cc04d866311f6)) (q (w 0x2494488863f0072 0x150c03e88d90c5e 0x1f2403880770e86 0x227210ec2b500d6) (w 0x23a11bcc2505d2 0x324412286c3130a 0x254c1348699046e 0x2ec05788eb0646))))) (q (q (q (q (w 0x36ec51f8c3d08ca 0x20cc488800b02b6 0x23e15a8543043a 0x8de03380610e85) (w 0x18be3e4819d1065 0x1a14277833d1eb1 0xf1c49984e9027a 0xb9c71b8013077e)) (q (w 0x14f410682290366 0x274322891d0072 0x1e4434c8d6f0236 0x137c4a989590dfa) (w 0x231c17f86410136 0x20cc4928863121e 0x18bc265854311b2 0xad410e808f046e))) (q (q (w 0x46c33e8334827b 0x20cc4a986991ade 0x8dc317854311b2 0xad409e821d011e) (w 0x384321889c8c7f 0x4f4475863f12b2 0x20cc04782370c5e 0x25d2047c2b5043a)) (q (w 0xe4a09ec9110e02 0x191c5ee891d08fa 0x2274321809b089e 0x4d434289eb027a) (w 0x6546b780191022 0x267434c892b081e 0x12e4210841f0836 0x7cc3d2895312b2)))) (q (q (q (w 0xf0c431890f118e 0x67415a892511f6 0x150c46c821d1066 0x30cc04d413d811e) (w 0x113e14583a48727 0x83401c888119d1 0x277449985b70d6e 0x24446488245028e)) (q (w 0xc6225cc2b51066 0x366c64882ad0682 0x20cc1338283050e 0x24aa18cc237043a) (w 0x7cc20b844f0972 0x23ec46c821d124a 0xc6411b8543011e 0x1ca218cc13d0f92))) (q (q (w 0x127c4758389053a 0x218c48788c717ba 0x1e944ce840f0032 0xe2615a88d90786) (w 0x13c4499834900a5 0xfc421289eb0bbe 0x1a4439287150712 0x4d4408868b0d0a)) (q (w 0x62463a839d0032 0x25644ce8699081e 0x231c0f987a512a6 0xf0c4888863121e) (w 0x1f2446c892511f6 0x8dc18c82b50132 0x150c047813d0f92 0x2562047c21d1066)))))))) (q (q (q (q (q (q (q (w 0x38415a813d833a 0x23ac4198643113a 0x1bc3e4821d0c82 0xac41744237811e) (w 0xc6606680e1113a 0x1c444088c910239 0x24ac05e857b017e 0x18242fe844908f2)) (q (w 0x159c16f85770c1a 0x231c1bc84130ada 0x1ec3a18863121e 0x3443f680cd00ea) (w 0xc940ce8a96823b 0x12f21c4c2b5063a 0x24ac795842908ba 0x244408e84150712))) (q (q (w 0x282403787c904ce 0x192444e80d10fda 0x1bf43d187750e9a 0xefc4a9869909be) (w 0x1d6c2d083ed0b6a 0x26c29e82e70f4a 0xc644758645123a 0x20cc03a807b0e86)) (q (w 0x249411b8269043a 0x23c0cc820d0a86 0x6740c440d1856a 0x183427688fb09a6) (w 0xefc06882950176 0x254c17387750d32 0x191448e853d0f46 0x249418c88eb1412)))) (q (q (q (w 0x9a4106821d1066 0x1d0c03787c90332 0x26c047807500f6 0x4f415a8543046e) (w 0x20cc047806f0f92 0x24ba068c2b5043a 0x8fc714411d8a2e 0x75209eca79162e)) (q (w 0x18b43208051032e 0x75658b823f14f2 0x8762c0841d11ad 0x137c3b2879110da) (w 0x277441a82af067a 0x205441788211066 0x7543f88827103e 0x29e458b823f1c5e))) (q (q (w 0x4ac72d41d5856a 0x131c58b823f046f 0x872157ca7903aa 0x87615a84df0eca) (w 0xbdc17c8bc90c9d 0x13c41ac82e7856a 0x1e4410e835510da 0x201443d84df0eca)) (q (w 0x65c69287f30ffa 0x2a040638667056a 0xabc64889dd1a56 0x2c5c11f81d5098a) (w 0x357c11b40c794f2 0x8de58b823f03ab 0x49a157c0c714f2 0x17e43b7828b076a))))) (q (q (q (q (w 0x309c4c283e7080a 0x357c72d8b3309de 0x1904409866700a2 0xabc0cb89dd060e) (w 0x31c2228a79047e 0x6743e040c7962e 0xabe15a8a60847f 0x1eaa18cc2430b85)) (q (w 0x1f3a1c4c7af0336 0xe261c481a5033a 0x1a645688c251821 0x1b721cec2b512a6) (w 0xed60d581ad0352 0x2dc2212cd991241 0x10a615a84510c46 0xad427a85bf1659))) (q (q (w 0x4d41e284da889f 0x137e098873a8973 0x13d64578b4b1155 0x87a2a1cbc10815) (w 0x18b60fc829f05d6 0x26a317c2851b4d 0x190c04d446388c6 0x187e30f809a8c7f)) (q (w 0x1502320c97b0135 0x187404d45418bfe 0x185e30b809a8c3b 0xae230cc6190135) (w 0xad432942b98bfe 0x117e22f809a8c87 0x11b2234c5ff08d1 0x17fc238446d8bfe)))) (q (q (q (w 0x119e233809a88e3 0x17aa30dc61b0135 0xad42f345eb856a 0x17a615a85e88bcf) (w 0x1982327c2b50cbd 0x17fc3254653856a 0x1846308809a8c97 0x17b2159c2b30135)) (q (w 0x17fc54f45ed856a 0x19862ff8a7e8cbf 0x26a331c5ff1525 0x2d6404d467d96b6) (w 0xb562ff82d48dab 0x161236ec2b516c9 0xad45bb4585856a 0x1c565f9809a8ddb))) (q (q (w 0x21fa392c5ff0fed 0x30a404d473b8bfe 0x1e762ff8c148edf 0x2fa23d1c2b51765) (w 0xad436c47a58bfe 0x1fde5da809a8db3 0x18e23fec5ff1925 0x17fc67546398bfe)) (q (w 0x207e15a8962901f 0x2f0a436c5ff1a0d 0x17fc6de486f8bfe 0x22062ff8db490ff) (w 0x30fa497c5ff19dd 0xad437a49538bfe 0x1c7e15a871e8deb 0x2eb24acc5ff1c95)))))) (q (q (q (q (q (w 0x17fc3b34963856a 0x17fc15a8ebe8ecf 0x25ee15a8bd492eb 0x18ea3b5c2b50ed5) (w 0xad45d3463b8bfe 0x251e2ff8946934b 0x27224e9c5ff17f5 0x17fc28649c98bfe)) (q (w 0x12762ff849c8a1b 0x301a36fc2b50dbd 0xad458849ed8bfe 0x286e56b809a9413) (w 0x1a02522c5ff1699 0xad467f46818bfe 0x298657a809a949f 0x122a19ac5ff0669))) (q (q (w 0x17fc50e448b8bfe 0x256e15a895a943b 0x1ac253ec5ff18f9 0xad470b46b1856a) (w 0x260e15a898294ff 0x300a1bdc2b506f5 0xad435b4a93856a 0x2a5e2ff8d708d6f)) (q (w 0x21524c4c5ff1311 0xad46d94855856a 0x2ace2ff8dda953f 0x373a55bc2b51e81) (w 0xad47234ac7856a 0x2b5e2ff8c0a9593 0x2062244c5ff0911 0x17fc12648198bfe)))) (q (q (q (w 0x2bd615a8ca8849b 0x3d322a4c5490135 0x17fc4a64b01856a 0x1dde2ff8776929b) (w 0x2ec2581c5ff1a51 0xad45684b11856a 0x26fe15a89be95a3 0x5f2594c2b51dad)) (q (w 0xad459b417d856a 0xc3e15a830e9657 0x2812596c2b51a31 0xad42464a058bfe) (w 0x1a5e15a8696891b 0xd6a0b6c2b502d9 0xad45c0435b856a 0xa7615a829c9663))) (q (q (w 0x13fa59ac2b51acd 0xad430544ff8bfe 0x17fc2c9460b8bfe 0x8062ff82008b27) (w 0xf3a59bcd770135 0xad46a643cf856a 0x285615a8a149677 0x27024cbc5ff132d)) (q (w 0x17fc44d49c18bfe 0x7f615a81fc8bff 0x26a15ac2b511ad 0x25cc457409b818e) (w 0x226e27c890c818f 0x192463182f11e31 0x326403b8f1300ee 0x258c18648d780e2))))) (q (q (q (q (w 0x243609684f9066e 0x35a237bc6f710c1 0x72c338866f0ba6 0x19ec29e8d7c90c3) (w 0x25ce46888d312c7 0x1d6c35b8d4b0b41 0x277c5c64b3f8cf6 0x22b440f88aa969b)) (q (w 0x3a0c1658af496b3 0xb2e5c6869b0536 0x17a25adc5791af5 0x1fa25afc5eb19e2) (w 0xa7c1874b658e5e 0x2c3422889d8861f 0x12bc407872893b3 0x2da6096851c96cf))) (q (q (w 0x1ed25b7c4c114e5 0x10544454b7193ba 0x16d420083fb1656 0x1ed434087a51132) (w 0x131c4c289dd1372 0xde450387651126 0x12c46fc87311886 0x29cc5b7888f13ca)) (q (w 0x27244c287d687f7 0x224c44e87a505f6 0xfee1fd850516de 0x22625bbce530a39) (w 0x13bc27d895d1bce 0xcf417b86f90c9e 0x222441d8a73098a 0x7fc3c887f91126)))) (q (q (q (w 0x370c50387830c86 0x227c44e8b6f13ca 0x7321fdc4b107f6 0x1b1c3428e271e46) (w 0x1a342e0858496df 0xcb43278b6f0ea2 0x161419d86768ea3 0x1b4c38386c5039a)) (q (w 0x157c3a882a50dce 0x127c1d08a6b1e66 0x1e44444883b1122 0x2e3434d8ce30eea) (w 0x281c3c1864303fe 0x37c25882f70c46 0x3024443449f81b2 0x1c046a188971132))) (q (q (w 0x13ac250879d0892 0x1e4a275c9e51126 0x113438887391712 0xe8424f8c410946) (w 0x279462483e709d6 0x224426084c7130a 0x59444988891076 0x37e4398881b07f6)) (q (w 0x281c3c1864303fe 0x193a0ffc4b10c46 0x127e31186f918d2 0x7fe44e81ff14e5) (w 0x105c3908757111d 0x37e43788959112e 0x227c53988191a92 0x7fe1fd889303fe))))))) (q (q (q (q (w 0x261460984010f49 0xfec44984c71892 0x1354278836889d7 0x27c0728a150d56) (w 0x31046218a6b0032 0x222441d889108a2 0x13044f281090306 0x1cdc398898507ce)) (q (w 0x222c67187751bf2 0x25942638c490b06 0x227c6e186430b02 0x12c4503878309d6) (w 0x7fc1fd87011132 0x11b2072c89d1126 0x514272817b015e 0xfdc20180e5111e))) (q (q (w 0x26142628c491826 0x7fc44984c1098e 0x100c0bf40e587f6 0x151c2d541ff86ee) (w 0x3960728a7286d3 0x124c1d58b671325 0xeae079889310fa 0x1f5c28d81a10ff1)) (q (w 0x224c0d18b7087cf 0x146c3fc43e787ce 0x224c4ee43e787ce 0x248c44a43fb94e6) (w 0xa04157857909cb 0x105c0728899113a 0x1f5c29b87230e02 0x1ed41f38893034a)))) (w 0xfec3da8bcb07f6 0x7cf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073959),(7,1026919682631073939),(8,657604719695413264),(10,544997684231667760),(14,15975195640698585022471),(19,113809252556830),(21,824251650810216583),(22,972888030699503751),(26,8892123369431062618246),(27,7674638260566769148044),(28,8486344543255389225080),(33,6899870500373311791134),(37,1080966727188471920),(38,131953677172822),(39,130305953980587),(40,14362001441),(41,76473413581748345632956561),(42,16616688732435513717128867459444711430),(44,125358755258513),(52,7637776292119451017247),(68,17594266632214),(69,76473450479738995181224081),(70,963884132261617799),(71,113262248452216),(72,14027128969),(73,517963990832963606),(75,8855148803290573307934),(77,86871888511009),(82,2028471242300489109506482273075206),(84,100067303481398),(97,563016481593065501),(99,1080966175620202557),(100,7969948301930045579400),(104,12550791288),(109,11437373171306787553299),(114,119309226369078),(115,118477903405421912725274630),(142,76473192207308664451236047),(143,14020088508102268911645),(147,1425454),(149,121509457936414),(156,122407096840672632358789126),(157,37783175096033157212422223),(158,120407127719969),(179,114852565094406978030247963),(180,4612231017210392829981),(181,85772108505116),(182,463903200903553035),(185,8154303151577884762267),(188,111230030553349177599451166),(190,36574175471421786637852720),(191,66498742214450520209424524),(195,1288047087694594070),(196,157232310509594),(197,157232310509590),(198,157232243359766),(199,10403110942),(201,10551929455767118389273),(202,1288079523287638033),(204,932347938948333688),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(230,194620672491619),(234,8892357551114731790366),(239,10846928735012546469894),(240,10847144912192706764806),(245,8633913962000344662043),(247,7505070978810781671668024774901776),(248,80076315231497168894443141128726043989931039884722186),(249,1053962167625842767),(251,7302553858654636807934968194465862),(254,4169432578455012507665),(255,4624934147330646503386432945733784),(256,846816881224287221180772802648),(258,8597218666330316988586),(269,8633913964754291793975),(270,544997682620997665),(271,52174349017582079009859655311515041832),(272,10994736881380184383498),(278,1058470171138973835),(280,76473450479738993033724076),(281,1053937981860438154),(282,8633913992795529773222),(283,8892042298041303310366),(286,1139536064748814489),(287,1035907085977788447),(290,86871620124705),(292,16174424113),(294,70730646661362233630933022),(295,139100771770541),(298,66498447057536491931697290),(302,1360149213027319846),(315,34155954825249060334985233),(319,1058448728514576504),(328,131953543487662),(331,9298240006267967332527),(334,2332742054721878788405404268773410),(338,11289668611578937106450),(339,282280554095039643588122443794),(340,15704965226),(343,62129386946608),(345,102816619585650),(346,1657386792259289121),(347,131956898398262),(348,819754100241612915),(349,6863013053118949802130),(351,12483739706),(353,196819494387753),(357,4243233067197262110767),(358,995405479415799838),(360,481935743771099215),(362,1139540462862499955),(369,9298212941231439978587),(371,517290344743233386695702624854111047516194),(382,4427461800660425834520),(387,132506453762201),(391,4243233054552609906714),(396,277331515939561726011110653986),(408,125358822776989),(409,960671695881713977011655163933),(410,579422134970316159343226077299),(415,13577366650333038239821),(429,30225580672271335360290833),(431,62126366629905),(434,8670987648569691291822),(436,129758144422090),(445,37783175096029308653264927),(446,14362820694),(451,12027664488512367419398),(452,86871620321313),(455,596757829693219439930001449128),(456,8560329705973458714759),(457,842266599142613106),(458,72846304045474638944657577),(462,65894058065325250444525599),(465,702630269064978460),(466,16174940336),(467,16174940209),(468,13577348635934797389872),(469,547234484838586714225477099574),(473,125359091253393),(474,30239724167190),(477,8412710705289659334804),(478,76171219020333935337275560),(484,4026925088),(485,1085492868414644369),(486,12175328519691929477130),(487,1072086299601811589398001868817),(488,8670996654669971448011),(492,1135033560404377661),(494,1504317181419774031),(498,1085489019654225950),(499,139100435169313),(501,1630361895557636173),(503,2147737626),(505,2515288693821595278891962281033762),(510,129206643695786),(511,132506587996365),(516,1504246261309063238),(517,183623811194954),(518,183623811194950),(519,183623744045126),(529,247613398288011824690650169360),(530,1080992568865276009),(531,9664126992),(532,4612231017210795745367),(533,1026937277300465809),(535,8634062628076712738963),(536,3547423),(542,7342195999587650764831),(543,85772108693537),(545,626470506366937860168507170961),(551,563013732679770189),(553,2028466291749516073564784185065478),(556,12470404365078758055954),(559,120410819158130),(561,120410953375858),(563,120410684416114),(564,981902380739747955),(565,995415378779332754),(566,963886882650996851),(567,7261682063566961941832633420562511),(568,981902380672106611),(570,9298240006267967348906),(579,990912328974688403),(580,9335156008564830199923),(581,626468390119487666072776704115),(582,56826413126651923451830359),(584,50583642456138),(586,1058470170803470504),(587,132506453770455),(589,5756041752418271371295),(590,8080637788417044865139),(591,517249969361716922252197566683401400320028),(592,1540279456911474758),(593,1540279456911474710),(594,103371201042077302919839766),(595,1540278906820018198),(597,72846414689911934054695119),(604,12765556771658379026443),(606,68916704763853643288092819),(609,837755302798901281),(614,1026941675279843481),(618,1558296054712647754),(619,3394610782210772688922),(620,1558296054712582170),(621,1558295504352788506),(623,1288079527045750803),(626,100063209373750),(634,886437612163849164542370693178),(635,122407429003680743806222365),(639,76473450479729096623521907),(644,1139531116543705242),(645,11142914363603156426799),(646,1139543211574403187),(647,9298240006267967611082),(654,517964540790104090),(655,1950117466483327023),(657,7018560508610361091499881717309471),(658,12765628834750780792858),(659,16108036264),(660,61484137663792735386316477421599547419),(661,85771570913311),(662,12765561280206010277919),(671,194621209395299),(672,15705333875),(673,55497297290311987246705503496892071954),(674,15705358563),(676,68312389427989571186147442),(693,108202698242195238399959087),(696,1049465718582927530),(698,37781108803955435071840278),(705,125359091212441),(707,8892371099300633370793),(708,15053083657681976754216),(710,139102919475354),(712,1085481323140030609),(713,1666451723256750181),(714,4694475664285441633123424192337446827991564322),(715,711652309981650974),(722,12482723895),(723,108203325476538537428508710),(737,277331515939561726010775109666),(738,8892389116445774422183),(739,14315231909132372639788),(741,626470506330030860124707995828),(742,76170997623352613364146330),(743,68723436552224),(744,1139539913509036205),(746,1139543212312363181),(747,963870386419859479),(748,1080994218401956012),(749,1135037413930541228),(750,1135039063399170220),(754,4611951758295341195293),(755,1657386792527921232),(756,1657386792527921200),(757,1657386792527724592),(758,1657386792259289136),(760,981871589849776161),(761,1504313882884890703),(767,1139543212648333427),(768,626471413245788026278073835696),(773,70730646931578211273465906),(775,16443531378),(776,16443400306),(777,130307833176253),(778,1139543212715114672),(779,15235440754),(780,15235178610),(781,14161436786),(782,124808731189362),(783,1099002567986659442),(790,6368961373795883989433495669055534),(791,1085496714558021798),(792,8633913992795529773095),(793,13724936103172250435636),(794,981870490875019297),(796,1103511663695790195),(797,626470204098535403177496412275),(798,10551929453568162258970),(799,1499250),(800,842271545871089778),(801,1693419988130267224),(805,126458199982195),(807,1711436585663037500),(809,1711436585662906428),(813,856689267750810177992959418397),(814,711652312128872478),(815,1103499570611110003),(816,15436898419),(817,134704738500723),(819,981871590655082529),(826,85772107784223),(827,4612231017211802509372),(828,563016481593196636),(829,424),(830,139104060350578),(831,968361341193633912),(832,139104395829363),(833,11806479219253095694365),(834,14351864145614343323654),(835,414381198463688733),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(842,3449143),(843,111230030909170938604486760),(844,3514655),(845,3547451),(846,76473192009125538680750227),(847,14499591230488700059682),(848,13577348635934797389871),(849,7896057746692873887830),(850,10402136095),(851,7302553858654636807933865796984872),(852,56630687957071),(854,108202661326189092844003375),(855,8634112156672665083962),(856,265738768374538257),(859,486447589735653418),(860,1062978720112394355),(861,91277847448039477437923375),(864,3350817),(865,923324245609709713),(866,14794739135668052885538),(867,3187043),(868,3186983),(869,3186987),(870,990912328437547147),(871,14647165200672710262850),(874,1139542662825287794),(875,14905446625006609326090),(876,270242369075757088),(877,131953610137712),(878,4612208486017445355549),(879,56628540203050),(880,39881302521181481522378353767756202124),(881,1085492869354684573),(882,3186995),(885,121508719665298),(886,940939013525403965817992208413),(887,3547447),(889,359),(890,32989308665882),(891,37782326473739374294351901),(892,14020088512500852293692),(893,711649014735487006),(896,132506453254297),(897,13577871057889954422845),(898,3547457),(900,1139531664017686696),(901,3318099),(902,14942313105852063088706),(903,1035908187906162790),(904,15052993570294320398402),(906,1062978720179503218),(908,32989308600346),(909,1761432),(910,1288077327485624345),(911,50033081270342),(912,3514703),(913,16980312221),(914,579422437386274564424498511987),(915,14698545309),(916,1761394),(917,139103523504273),(918,3449175),(919,131953610063897),(920,3514711),(921,8855491084563197567006),(922,12483493946),(923,3514715),(924,247616118703174372530829410332),(925,8117553798412569755763),(926,1080944184179867760),(927,1058466323049701515),(928,702641815480746012),(929,80273610948728),(932,856725234659007280464064102416),(933,927828394858102817),(934,3449191),(935,3481959),(937,1053922586415644778),(939,1504261105521393743),(940,986391134678106271),(941,3481963),(942,139104396017880),(943,8117274542246364078220),(945,8412701705241391390923),(947,986405980031524979),(948,7600743172038122463310),(949,508963937799495697),(950,14698610845),(951,986399381619105906),(952,125359158419656),(953,6198795141982702403718),(954,3449203),(955,8080637785666051260531),(958,62126433886240),(960,8855419042361449373723),(962,13825671246),(963,563013732679901244),(964,129207314784410),(965,842273747041992855),(966,27808651491857247890653213),(967,8634008574435555270803),(969,563016481593065532),(970,1012672735236750122826550542370),(972,8855504630003004965036),(974,1058466323318284403),(975,100066162319390),(976,1085494517682487497),(977,4243215057748501389391),(978,1139540462862540915),(979,16980517071),(980,122408203798455938494070850),(984,111228887066902283909210215),(985,6936818045462168944774),(995,684626311486234648),(1001,684627416971264024),(1002,120410617364619),(1006,716158662817661048),(1013,8892393622247847968977),(1018,7932942212247070113825),(1019,76171182131349938308202610),(1022,6899902034917157068915),(1024,1053921485226065969),(1031,121510196109427),(1035,1135037413930401981),(1036,9335110972568354627699),(1039,517972787932479526),(1048,14429650968),(1051,139104597270589),(1052,7969804172997873025160),(1054,819735405792378934),(1056,837749804301860922),(1058,927821796849270862),(1060,963869287847886934),(1062,981864992377716826),(1064,896306371617738378730550288463),(1066,3948067152569081397327),(1068,968361341394960408),(1070,68723436568618),(1071,481935193277063238),(1072,9335137989766931775669),(1074,15369420921),(1076,1135006073687965820),(1078,9297807598024261525520),(1079,1139543209493766259),(1080,8892357580804968546473),(1081,56628540211247),(1082,540495184048906323),(1083,1657386792259280913),(1084,13577348635934461648913),(1085,711654508266266652),(1087,9298239943588489093232),(1088,9297969755651815940211),(1089,16980336848),(1090,8634058128876541436056),(1094,1504323236316962890),(1101,4612167953620597448730),(1105,12215091228),(1112,563012079787958289),(1115,86871620132894),(1117,76170997447705630625464474),(1120,131953543487632),(1121,15975961310915394396191),(1122,916151799441142539984130727986),(1131,118210050777247),(1140,1080947483117223969),(1143,7505070978808051422927532427984912),(1148,684626315781218328),(1157,9335137998014410047640),(1158,940939013525403961419945697309),(1162,9298240006262598221958),(1165,626463251778889872488496848920),(1169,1892466),(1172,48060594305462168882036760),(1175,1139540460714754163),(1176,139104396017883),(1178,1139536064748675231),(1179,990912328638898323),(1180,196819561537603),(1181,196819561537571),(1182,1441220604195110944),(1183,4612231017761558331496),(1184,837748703111888945),(1185,68722698223645),(1186,783720354011021446),(1187,8670987648570161209459),(1188,3449209),(1189,3088705),(1190,9334894774494520754291),(1191,13872496542763753201752),(1192,8486484160886587252763),(1193,76473413581726354863652979),(1194,927828394321231905),(1195,43432857034778),(1196,1139536064748396659),(1197,91282533493061179851276335),(1198,132506453770452),(1199,12765664863547799822362),(1200,594245071879327059109264850984),(1201,517973337956999210),(1202,544999334170386520),(1203,7969898747490334834823),(1204,1026940026280878283),(1205,886401642377635721902182555727),(1206,277331515939638287204440408098),(1207,37783101309046964621803567),(1208,85769960529979),(1209,70730646877534465519370282),(1210,114857250986236469561704508),(1211,11585073224685896048666),(1212,1360145915297792047),(1213,517946946456313882),(1214,129758144053387),(1215,1139543212648112304),(1216,1139543212648169641),(1217,960738189015586722443776229393),(1218,125358889861273),(1219,1139543212648317130),(1220,71031291804385585078034547),(1221,13960290457),(1222,16175005903),(1223,1139513522008596634),(1224,118208171557017),(1226,963850593868234838),(1227,1103484175300837491),(1228,968361341327933576),(1229,1053957225595887754),(1230,3481935),(1231,16175005897),(1232,2951834876849242365994),(1233,37783396492986987569217565),(1234,14020088505352482938909),(1235,707150362641645626),(1236,3416379),(1237,1085497816217395398),(1238,1134987379708313724),(1239,6862904954082770862138),(1240,1026942225773895887),(1241,139103523504335),(1242,968361341193633816),(1243,139103523430553),(1244,139103523545288),(1245,463919145969901590),(1246,66499000698567076326113426),(1247,1080959577744703520),(1248,950359589014364275),(1249,3481903),(1250,824246153117777944),(1251,125358554357967),(1252,1067473522573025395),(1253,1876023),(1254,916151799441246122774821748752),(1255,8855279415932480438384),(1256,916151799441309173169604935710),(1257,846820507706404471567714803734),(1258,16980418780),(1259,981863889644036125),(1260,299616249482075199291347124249),(1261,1876150),(1262,139103522988177),(1263,3547439),(1264,810742502202212376),(1265,2147737622),(1266,14362787926),(1267,1139536064883155144),(1268,3416445),(1269,14315123807345938333762),(1270,851280397144834163),(1271,87421510426771),(1272,102815008759955),(1273,842260551895662682),(1274,8043627195683057156252),(1275,1026919683100868776),(1276,8043618172539943247899),(1277,120410952949907),(1278,8154402232965622792246),(1279,3416411),(1280,563012079787966481),(1281,139103053611036),(1282,6937153602761000499104040775565334),(1283,413),(1284,50583642456090),(1285,886437612163939256875883356190),(1286,7674777888649368551563),(1287,5387097863744825597977),(1288,4237642504136567911247601883830629527078846498),(1289,6752224489090489335836),(1290,11419263973348417458889450578661860031988794277894),(1291,138550948626493),(1292,1035930179346415677),(1293,70729060313450380912541810),(1294,6936818044912748806259),(1295,1135035759427665981),(1296,1139532215182671905),(1297,13208413754460270542886),(1298,6369256027706776000641441565368346),(1299,111229809129352856005836879),(1300,8633787858466026315806),(1301,1062978719843836079),(1302,116560246309013),(1303,1085497268004847784),(1304,8486340030308973068315),(1305,8892357585203552157872),(1306,3481969),(1307,1135039063399211180),(1308,113259899199566),(1309,111230030769542853118722102),(1310,13356005721448724906026),(1311,8634062630277010899082),(1312,8486484158686758821927),(1313,139096274247709),(1314,1135020363647705166),(1315,131949046661206),(1316,1135037413930401964),(1317,8633918497494601515146),(1318,2028404386284037923462673126735878),(1319,1072086299601816100144589045791),(1320,2170465435547780508135207559380998),(1321,837712415536955408),(1322,8634112154473641828406),(1323,1134993975368638494),(1324,3416435),(1325,70730241089747271422206090),(1326,132506990542897),(1327,1360145915297783846),(1328,842273747041992818),(1329,15704342583),(1330,8053997654),(1331,7505070978810781734718419558088734),(1332,7651115062),(1333,13651153631026661179442),(1334,1053941280395296874),(1335,1245239),(1336,16980189341),(1337,1491096),(1338,990912328639144095),(1339,1630431714076123171),(1340,86871888822305),(1341,13825917006),(1342,1103481976277581939),(1343,11806735941475158581280),(1344,1134992876326101023),(1345,129207784136843),(1346,15772434571),(1347,1139543212648317098),(1348,118761551241366),(1349,9335110971469111836861),(1350,1859767),(1351,986406529451647123),(1352,116009148301459),(1353,50029926801437),(1354,990912328639144083),(1355,7018293144695921463842028973703194),(1356,11585073225236054728730),(1357,3416427),(1358,1139543212312625357),(1359,2080587798),(1360,481918149437308975),(1361,1085497268072218825),(1362,8486322008206566809616),(1363,9298086821201158496334),(1364,9298244509318174343337),(1365,132505916866767),(1366,1139543211574493391),(1367,6899875013319594303622),(1368,1058466323049865370),(1369,7505070978810781986970028349177906),(1370,247605539200129040543652315146),(1371,1657386792527667271),(1372,131951059410991),(1373,14020088508102268911676),(1374,37783101309053013345296432),(1375,58830449360938),(1376,14631444683),(1377,125358822719645),(1378,968388282987135177),(1379,911196410293036462894704099358),(1380,911200040096166688525549699102),(1381,927827290380279867),(1382,125358889951436),(1383,851282596235452572),(1384,7600878261331420241946),(1385,846779546028318867),(1386,1026919682631098536),(1387,6899902032168378056819),(1388,12683968544),(1389,1080950781652107297),(1390,233649442512938),(1391,132505044336838),(1392,14430109849),(1393,1745107),(1394,132506453704913),(1395,16107044919),(1396,16107618416),(1397,1769677),(1398,14362976408),(1399,1022419930287661190),(1400,7600900817820719300686),(1401,842269349062525062),(1402,63779392602162),(1403,1802441),(1404,139104060383445),(1405,32438747373585),(1406,1288072926217846801),(1407,8855473083357954695210),(1408,508963388580814865),(1409,7505085835300621971024521898885170),(1410,927840490828922958),(1411,1058466322915647686),(1412,139104597270716),(1413,120410617782426),(1414,10551929440923711389721),(1415,132505110650929),(1416,8634112174271494750287),(1417,1058448728716075162),(1418,2028466290842674116885172300431366),(1419,86871888756769),(1420,8634067138824709456076),(1421,7505387856700126030729720984199195),(1422,13356005721448725102666),(1423,104576031414278396255133725),(1424,9298244509318241820880),(1425,990878239617548315),(1426,12618117929806504124441),(1427,8634058098081557733406),(1428,50031738830877),(1429,1657386792527716369),(1430,50031738748959),(1431,1139543212648104124),(1432,481918149437284378),(1433,1085486268056567841),(1434,3948067150369521066031),(1435,71031291772857637833588850),(1436,13490135185),(1437,1657386792527724591),(1438,8633923006042299809964),(1439,69521277926230652866912298),(1440,10671570967),(1441,1802321),(1442,8486466158589753508040),(1443,963870386017198226),(1444,15906570445),(1445,13208413754460270772294),(1446,303),(1447,8671005660219488985293),(1448,416),(1449,1135007165749575709),(1450,8707921672962785788108),(1451,14765719633),(1452,70730646787462470421659686),(1453,108203325485551235583762470),(1454,1745104),(1455,7464223873909382567507512227364898),(1456,1139544861982884040),(1457,1504258905759932423),(1458,131953610391664),(1460,4243165518152532975645),(1461,9298001285247925452954),(1462,1053958323832209555),(1465,563012083009585200),(1466,104576695600647841765384221),(1467,5866740218611836346455),(1468,86441553801710807428620317),(1469,100954161410918088182521930),(1473,8634058125577939419334),(1474,9298244509318241714380),(1475,9335151511563212128465),(1477,16617114724944771795730637837180223498),(1478,432),(1479,8855491099951259574315),(1480,104576695564619044209549341),(1482,128654538801323),(1483,96768433111086),(1485,981886983818403975),(1488,100953939941889617062133814),(1489,10552519497145680920607),(1490,2332724719933924086383570313297926),(1492,9335137998015416795348),(1493,28455182449),(1495,87421241958547),(1499,563012079788089376),(1501,792729753094414482),(1502,26391433527334),(1503,16617195862012337906097615151594356742),(1506,76473450479738995382894798),(1507,534850549461060152197859377286),(1508,2535581007851665260734022372622370),(1510,120960976511003),(1511,819742003264143393),(1512,12765709898993713274909),(1513,1139543212648267957),(1515,8670996655769617293516),(1519,1058448728715944075),(1520,846820508149126327687409426454),(1521,1085453831522942992),(1522,109412029912708484048838735),(1523,307042983687456028022492430370),(1526,11806997171144266997792),(1527,132506990485680),(1530,8486479672687237652682),(1531,981863889644036127),(1532,168229171781655),(1534,534855084482648927517646463110),(1535,113811198722078),(1536,120409073901718),(1538,14351810109017361276934),(1542,1139543212648243401),(1543,10551929466762301792281),(1544,8043618185727237677083),(1545,125358285848733),(1547,208915598639157),(1548,8670987639222433071242),(1549,8412701696994047139994),(1550,14315123789751940145186),(1551,129207784562827),(1552,1040445877025063113),(1553,15089945614031377539106),(1554,1288077325875019807),(1555,1026942225639629000),(1557,4612167953620597465117),(1559,9335137998015148269772),(1560,9335133469124001595504),(1562,8117553796212002873523),(1563,1338782651207984607975840436797446),(1566,8634062628076712550547),(1568,12618090910408166268950),(1569,12618090910408166268998),(1570,122407096840658888262115334),(1571,100615985512595),(1572,125359158263965),(1573,13429788193594314203180),(1574,14905419600110645796898),(1575,986403780672577695),(1576,102816485294234),(1577,100067639132328),(1578,995408229805039670),(1579,1058449279075868826),(1580,981904030141407378),(1581,8670987648019868377263),(1582,120960977551507),(1583,542281213413427157804422217866),(1584,347),(1585,6899902026121131114550),(1586,8670987648019868237962),(1587,14765645969),(1589,1026934525031293073),(1591,1040428282691272873),(1594,1288079523354763293),(1596,9335079442422691332250),(1597,1085481323207401670),(1599,68915745429563624255717533),(1600,12618036865013211848726),(1601,103366643671194),(1602,1139543212312354989),(1603,8486322025807343861928),(1604,238047489024042),(1605,824242854582894622),(1606,1135011021960085660),(1607,98416425255046),(1608,85769960300575),(1611,1135039063399309484),(1612,118210050646163),(1613,100953940049993600305070159),(1614,1058470171944542378),(1615,2089335797133173826439968242941962),(1616,564566551271195428713596698780),(1617,91282754872004460325232678),(1618,129206173646957),(1619,129204025663563),(1621,581900130816564151434351984796),(1622,29922832695026112912244742),(1624,11806479189566281744401),(1625,104576326629737570555781146),(1627,1085494515534741673),(1629,963870386017198219),(1630,117657945710678),(1631,14630469687),(1632,9335137998015349252265),(1633,1049465171377447046),(1634,103916332572807),(1635,1035947225669755014),(1636,129207784546474),(1637,1504258906229702735),(1639,12617969311018801094687),(1640,102815008792726),(1641,1085496717980688557),(1642,14630977626),(1643,1504258906229694538),(1644,1288061931168718877),(1645,68916852234211894783967389),(1647,963857191877664907),(1648,120407194804371),(1649,420),(1650,8412526042313250930856),(1651,1058449279075737739),(1654,810742502202261534),(1657,986399381686542483),(1658,963886882651299986),(1659,71032804599555056316268682),(1660,1085495068847669424),(1664,118208171581587),(1665,96217938935824),(1666,8782530966338483356790589680271378),(1668,9335151511563211866284),(1669,1135026967362044060),(1670,846820507706706249576388157522),(1671,335),(1672,1139513522210095274),(1673,71032730812578761746538634),(1674,1058470170803527855),(1675,10201726992),(1677,1135028616763613340),(1678,138553096478876),(1679,247607957310063221429000994847),(1680,623994626140594960057253593254),(1682,1080950782457413665),(1685,125358554357905),(1688,1135039612953878729),(1689,175925887369248),(1691,1085492869287575764),(1692,1139544862318485692),(1693,157240564899862),(1695,8892357563211104788655),(1696,1085492868750647441),(1697,990912328639144093),(1699,33067857343278268256500813882572209388418291269666),(1700,16980246685),(1703,8855378519866314449055),(1704,5608467799828595417175),(1705,247610677356250354299502420008),(1706,9335137998015349202993),(1707,9298212975317508284491),(1708,96768768655499),(1710,564566551012904980684949651611),(1711,16174882969),(1712,842273747377578131),(1713,125359023693978),(1714,125358755676364),(1717,1026942225773961431),(1718,716156463526002742),(1719,1288072926284996634),(1721,1080994218401956011),(1722,157232243326993),(1724,837756402579759239),(1725,13208386729564038815782),(1727,76171219020333934464827560),(1728,981899631557959818),(1730,9298194954321929101383),(1731,6973693518111499796614),(1732,72846488521905530851418279),(1733,100615985537171),(1734,1080981022718935184),(1735,100615985512601),(1736,14462490573459618586630),(1737,114852565094406981922807837),(1738,9298240006267967209642),(1741,98967590600824),(1742,596756014607177867081553363110),(1743,13355924648408021327914),(1744,1035945026109628550),(1745,1085453831523016735),(1746,8043492070650799120522),(1748,4612208486017445126173),(1749,103366643605651),(1751,139104060399804),(1752,1026942225639727261),(1755,124806650757288),(1756,8412557571359201657000),(1757,113260302065808),(1759,981870489063325789),(1760,247606446115881703097323814922),(1761,819723859510845494),(1762,1135007722015465502),(1763,100065222074399),(1764,129758144315435),(1766,1360219038525284394),(1768,15235211379),(1769,9298194903193631940710),(1770,222109200908327),(1771,126454038732902),(1772,103367622207080622914215958),(1774,8855148803289835233310),(1775,2028374673607142817089751238328326),(1776,120410617364555),(1777,8080516174183870578843),(1778,8486430102296889712670),(1779,4192710258614144095408718211193115768867061794),(1780,1139513522210095258),(1782,711654509138894875),(1783,963870386016215063),(1784,810742502202146832),(1785,1035926881885814886),(1786,1035927977906790439),(1787,1085495067438088337),(1788,428),(1789,1139535512979595432),(1792,43432857034774),(1793,1288077324264357913),(1794,1932092074401251350),(1795,2535600816101810032318700660940834),(1796,1026942225639252121),(1798,1035914785915191329),(1799,1711436585126035516),(1800,1139541005906608234),(1801,12214992912),(1802,995409880751382726),(1804,14765654105),(1805,1058470171944280203),(1806,846779546430816403),(1808,87421711753363),(1809,1058466873409659027),(1811,117570471193471488694116358),(1812,125359023661201),(1814,65289927305010855409795206),(1817,125358822367377),(1818,125354862911633),(1820,123314603015258981840576578),(1823,1035948325181448397),(1825,8855419025868774957083),(1826,76473450448209949297893580),(1830,1026941675816779983),(1831,921139219441970303187357696050),(1834,113811467395218),(1835,10603651102),(1837,125359090770065),(1838,103367400792108542871592982),(1840,891425031574052344718489354278),(1842,100953940049995807582715983),(1844,12215107614),(1847,108211921663782136048042022),(1848,4125806661722910743014263376384913609589063714),(1849,1139543212648169648),(1851,16175038609),(1852,9335137998015148032176),(1853,132506722099376),(1856,12765664862997775466522),(1858,111829881547431942942285874),(1859,579424854020289055635369484460),(1861,13429788193594314154028),(1862,8892357585203753509068),(1863,1053908291220725859),(1864,1010267275345448851108805279782),(1865,815237854485725320),(1866,13208332681419566997542),(1867,6973711525362110013470),(1868,8855491110951476633678),(1869,1053969871657287846),(1870,810742502202245148),(1871,1139540462795194525),(1872,1080962878159519856),(1873,111829881506892948957519927),(1874,9298244509318241558704),(1875,824252750724522122),(1876,8043708259925788049435),(1877,108203104088588605979025455),(1878,1053944575439527979),(1879,8855491099955487432747),(1880,86447494243346119557873696),(1881,8855364976073895190575),(1882,981883686357368922),(1883,684613119896707095),(1884,8855473096552094556231),(1885,981886981401468955),(1886,9298240005716868702286),(1888,71032730817082911062605962),(1889,9298140900131283918875),(1890,12281905238),(1893,71031291808897980798419078),(1894,120408805466259),(1897,842260551895662620),(1898,100617260548135),(1901,62126433763345),(1902,117661704454296),(1903,8855401038963962740880),(1904,16175112399),(1905,1414224295265525810),(1908,886437612163975312065207517214),(1909,1139545411805708496),(1911,12322934004626561294353),(1912,100953792367916138611220567),(1913,842273747645841542),(1914,8855121769051915493463),(1915,8486466127797655748697),(1916,11584825526706189361181),(1919,981871590654828571),(1921,8855274888140710928435),(1922,684627416971264121),(1923,86447494099215538185011232),(1925,12483747926),(1926,6936818045460759527558),(1927,116562259484750),(1928,842273746773549203),(1931,1139532216457429020),(1932,842260551895662712),(1933,716152614832619640),(1934,12766061192959392145434),(1935,91282533141757310917795864),(1936,72846414743955678869184710),(1938,1085468127255675049),(1939,76473450479738993235148974),(1940,9335137990317962666160),(1942,2312442299146564760276648040136722),(1944,109412029908202684592807978),(1945,63779392733266),(1946,343),(1947,927827290380050463),(1948,32438814507037),(1949,32438814482449),(1951,1504264403250888721),(1954,12618523262569463603279),(1955,827016490278295077665666449487),(1956,824256599686324359),(1957,1540350375411367958),(1960,1080950781651591198),(1961,16912449591),(1962,12618036865563303231567),(1963,132505111077017),(1965,10604445726),(1966,94906506713487256041439262),(1968,9334903784441547784225),(1969,125359023939741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c621fdc7151129 0x227c4438a251b92 0xdc424783ba89d7 0xbc0488b5c8a8f) (w 0x6843eb81a30f6a 0x318c275455f8ff2 0x64434d886b0236 0x10140868b8d00d6)) (q (w 0x157c2908d0b07f2 0x38a472d833d0052 0x1f5c44981a30f6a 0x1fe40cb881b0342) (w 0x43a086c3e7113e 0x1946b6883d175e 0x1ed40d087d700be 0x1fe40cb881b0346))) (q (q (w 0x1b0c4c2410d821a 0x5d4695853287f3 0x38d40864175818a 0x25426644eb9126) (w 0xc60188c4900ae 0xabc44b857907f5 0xa04200889d16e6 0x26142628969082e)) (q (w 0x14d429b889901ca 0xf9c44f88930e02 0x25627587b5021a 0x131c4c583b70231) (w 0x25408688931892 0x22740be88948233 0x130420b892313ca 0x14d429b889901ca)))) (q (q (q (w 0x6440b882730e02 0x1dc4358d6d1126 0x20f444584eb0f6a 0x5c60868119017e) (w 0x281c2da87651655 0x225c02380490b62 0x141c20b888f157a 0x1c0429a85391132)) (q (w 0xf9c44f889304e6 0x1c443584eb0f6a 0x50408c81910216 0x2f3c4458171021a) (w 0x262c624410b89d6 0x31444989c7012a 0x256085810d0232 0x15c4c281750221))) (q (q (w 0x3164498c1280af 0x358a04ac09514e5 0x38d4539410b828a 0x19142eb410d9126) (w 0x21ac054881a8233 0x222c58084e482e3 0x29ac0518a1482eb 0x5d41c084510a3a)) (q (w 0x2794205840d1602 0x29cc39087750756 0x22644458df919c6 0x2b941cd842d111e) (w 0x31242838515082e 0x14d429c889f09de 0x222441d88910e46 0x227408687b51126))))) (q (q (q (q (w 0x225438a8ba08147 0x37e4580872102eb 0x1004445810b111e 0x27942c1841707ee) (w 0x130428c80c51132 0x29cc4c284c70e02 0x1ed444980a301ca 0x2c040ba40a3821a)) (q (w 0x16dc5158896818b 0x24fc43588870b6a 0x20ec448835b1162 0x15e440d80951112) (w 0x1ed20bac8990146 0x22746e18175021a 0x1c8c44f88950cc2 0x1b8c29a417581ca))) (q (q (w 0x5d6072889302ea 0x224c0c587010231 0x1a640ba881b012a 0x30da0bec0a31bf2) (w 0x734303860d058a 0x642698c450e8a 0x1d5c205809d026a 0x62c6b78f3f165a)) (q (w 0x254444883b0f6a 0x37e439086991116 0x1ed42108ce30eea 0x5f444c810d1116) (w 0x1574051881b111e 0x394298417582ea 0x102a0bec1750a0e 0x206c04a8d6f179a)))) (q (q (q (w 0x1a64283888b0146 0x105c0ba8df90e42 0x10b4561417582fa 0x5d60ba80e51126) (w 0x5d60ba80e50a71 0x29cc2c18e090661 0x5d4534417d9126 0xe7408d8d62855f)) (q (w 0x222c04a889312ae 0xabc051881b02fa 0xabe20086708147 0x312162c3491a92) (w 0x226420b89690802 0x13143da87010a6e 0x5f444584c113ca 0x223c4c2867b133a))) (q (q (w 0x5d405188931ec6 0x1c02062c10d0a6a 0xefc3fb439d9126 0x267444a8ba10816) (w 0x10844f2867b0d52 0x22640be888b0e52 0x31428d8519073a 0x3d8c447810d0f6a)) (q (w 0x29cc0ba80a31126 0x3160f583088147 0x2042086c1c91261 0x145c1bb417d9486) (w 0xe760d1801083d7 0x15a21d5c45115e9 0x38404443f78de6 0x10b6195897a87f7)))))) (q (q (q (q (q (w 0x1dec3aa86a71c9d 0xbac17686c50d26 0x7041118c86899b 0x204409688fa89cb) (w 0x14560cb8a9289d7 0xa6415082ed14a1 0xbb422b8a508543 0xe0c150860d05d6)) (q (w 0x367c2b6854f06ba 0x1d3429e8eab03b2 0x19ec3ad8ce30eea 0x157e178891c8543) (w 0x2522c0ca630542 0x68440345858c92 0x46c28e45d78fc6 0x17c5098b768d4f))) (q (q (w 0x1f4c3538c468d53 0x19402f86a90342 0x29e40288a6f012a 0x18d43958acd087e) (w 0x141428b843f0bae 0x3a722ebc51b09de 0x32231acdf10346 0x7140f584c70066)) (q (w 0xce28985d70c6a 0xf9e1f382f102f9 0x262c1db811701e2 0x144c0e581eb098e) (w 0x322019c5d70066 0x7ac263898b076e 0x175c01981c70392 0x2882019cb170a26)))) (q (q (q (w 0x32601985d71672 0x7ae3e481a31021 0x18d6226847d1e65 0x2a62353c64513c9) (w 0x1aa65a889a906aa 0x11a2355c45105a1 0xca473844698902 0x19c0db8d128da7)) (q (w 0x1d4c1e188448dc7 0xbc404746f19d02 0x49c32380a900fa 0x1c1e7028df8811f) (w 0x23ea38ac2f103d5 0x55c42047518786 0x13e44af47d782a6 0x2aec4f48b508fc7))) (q (q (w 0x24604888388fef 0x201a41cc50513a9 0x24443c98507067a 0xc0c454480789de) (w 0x114428e848d14d6 0xc943ba880711e2 0x2444440879319c6 0x72c0e481c510d2)) (q (w 0x18fc4ed448d89de 0x2192246c48d100f 0x244424688e10c92 0x12cc25a8a10891b) (w 0x19ec4b289e9146a 0x22046f9884916a2 0x224c31f86470c92 0x22f4427854b1396))))) (q (q (q (q (w 0x7240e288691222 0xf742fa454b8396 0x267446785590aae 0xefc20543dd8cf6) (w 0x105c1ba873b109f 0x2412432c923119e 0x21944788b550eae 0x19ec4ce83dd1202)) (q (w 0x105c24683730aaa 0x233c2ac85570bea 0x124c2a589091dc2 0x219646b812687bb) (w 0x233c2aa884f0929 0x19ec4ce81cb038a 0x2c643ab88f0909f 0x241429e8f330892))) (q (q (w 0x220433d899d109e 0x238432287291be6 0x3b8420b88cf07ba 0x12342a589090bea) (w 0xdcc0e481c50396 0x49a1eec5590aae 0x224c45488d70b02 0x19243228829025a)) (q (w 0x27fc4708b1f0a4a 0x280c1688b5108a2 0x23c44ea84ef06de 0xb4648283dd1072) (w 0x3c3c2f682810f7d 0x2d2c1bc8b83082e 0x19146f9853d0af2 0xdcc0e481c50396)))) (q (q (q (w 0x338c3a6891106ea 0x3b84484867b146a 0x20e448282d1119e 0xa04699437587ba) (w 0x20a403687bf0066 0xdd4424851d0246 0x3b844848b8d0e0a 0x7140e582d1119e)) (q (w 0x146c1b78a030392 0x15642ad866d064a 0x20e447889d509de 0x363c62942d187ba) (w 0x49c3be85d70192 0x24244548a2b062a 0xefc1068ee10f1a 0xb4424a85ad16aa))) (q (q (w 0x7240e285550396 0x146c1b78a0306e6 0x15642ad866d064a 0x20e447889d509de) (w 0x258a0e2c80707ba 0x105c2f341c98b6e 0xb462838d428397 0x21721b7c4b10c85)) (q (w 0x7144ee4373852a 0x33469d818e86eb 0x19ec1398adc831f 0x17a21eec0270f5e) (w 0x20bc2d885630b6a 0x1c0441684a704c2 0x85c3b2872d1386 0x281c671867b0fe2))))))) (q (q (q (q (q (q (w 0x1241398f3b07ba 0x40c3d78127128a 0x840138bff0df6 0x20ac05a8449019a) (w 0x165a081c1c51046 0x127423843dd9916 0x40c40e44718c7e 0x40e05a8c8b08e2)) (q (w 0x337c1ee8f350945 0x208c22480cd0206 0x2e32081c4ad0c8e 0x3344f143dd9186) (w 0x3162246c10308e3 0xe2471984350e4e 0x12560e280b514f2 0x3d424d8c6b0021))) (q (q (w 0x2d4246819d092a 0x3d60e284ad0206 0x12360e285070b05 0x11ac29a449580d2) (w 0x337c238849518b2 0x3d425680b50206 0x40e21a853281eb 0x3d405a8021020d)) (q (w 0x41e6ba8e1281eb 0x21ca07ac4ad01e9 0x1d401381271bba 0x11ae57189c6804f) (w 0x1dc462c4471838a 0x4144c585390a6e 0x12b403c81c5016a 0x33d2082c47101ea)))) (q (q (q (w 0x40405a85310902 0x33d2238c0f5020a 0x40405a847108fe 0x71423580f5020a) (w 0x4166448b8c81eb 0xf4e1b883d30e75 0x26da1bbc1c506ed 0x7144d9446b838a)) (q (w 0x12060e289b888e3 0x12f224ac1c513cd 0x7144e344ad838a 0x152e0e28acc897b) (w 0x26122aac1c515c9 0x7140074557838a 0x260e28008801f 0x30ba2acc1c516c1))) (q (q (w 0x71424b455b838a 0x158e0e28ba8892f 0x27da2c0c1c512b9 0x71463c45e7838a) (w 0x1e360e28d2a8e77 0x26c23dfc1c51a6d 0x71467b4807838a 0x20e60e28c269053)) (q (w 0x3392424c1c519f1 0x7146dc484f838a 0x21f60e28d8890d7 0x110a440c1c512b1) (w 0x71472d4443838a 0x22a60e28e349127 0x2b5245ec1c51ab9 0x71460d48cf838a))))) (q (q (q (q (w 0x1d8e0e2876291c3 0x1dc21e8c1c507a1 0x7146d84771838a 0x24060e28c4891e3) (w 0x3282482c1c51a81 0x71473c4909838a 0x1cae0e2872a9223 0xeca4a2c1c51c65)) (q (w 0x7143ae43b3838a 0x255e0e28cda8ebb 0x1c024acc1c518fd 0x7146b24701838a) (w 0x25a60e28d6292bb 0xeea49ac1c51269 0x71421543bb838a 0x21c60e288708857))) (q (q (w 0x324c2c1c51d0d 0x7146ce400d838a 0x12260e284889327 0x391240cc1c51031) (w 0x71411e49b1838a 0x26ce0e28f62847b 0x1624dbc1c51a7d 0x7142e54059838a)) (q (w 0x26e60e28e4c8b97 0xf2a4e3c1c51825 0x7142c143cb838a 0xc1e0e283068b07) (w 0x1802029c1c500a5 0x7145eb4601838a 0x27560e28e289397 0xe3a4edc1c51465)))) (q (q (q (w 0x7140ea438f838a 0x24c60e2893083ab 0x4722ffc1c50bfd 0x7140ff411d838a) (w 0x151e0e2854683ff 0xc21fcc1c507f1 0x71402b4031838a 0x42e0e2810a80af)) (q (w 0x3a32198c1c50661 0x7146b549dd838a 0xdac4808580838b 0xcbc19949e786e2) (w 0x4a40928aa10d0a 0x7440eb830f053e 0x4a62a1840c824b 0x2c5a197cf511a65))) (q (q (w 0xbc446343338086 0xcb4316893c8a87 0x280e687840e93ef 0x284e282861b09cd) (w 0x28862a1863f1111 0xdb42828c0d0f7d 0x28ce08e8530944b 0x290e2a186491111)) (q (w 0x150e2a186471111 0x2ac2444c32b1df1 0x33407a81870236 0x61e3b88aaa81eb) (w 0x1d34250864d1271 0x37e47998ce30e62 0x22fc52188b9118e 0xd841b1835d0a86)))))) (q (q (q (q (q (w 0x56c0d8435d9442 0xd860f48e1b1d96 0xb1429b8701088d 0x146c57b837508d6) (w 0xd8e09a8188858b 0x2322250c3411c39 0x1f022a1c7db1c06 0x22ba326c8d115fa)) (q (w 0x141c29948b98096 0x13a462e815e917f 0x231e270867082bf 0x24e653c80590711) (w 0x90c13a827117cd 0x281c37e8bec9443 0x224c62a83769487 0x38e451d84731672))) (q (q (w 0x225434980150af2 0x37d411d82f11122 0x98412f81a903ea 0xb1c33d89c3146a) (w 0x29cc53d82751486 0x20ba0facae906ba 0x1fa4474819b00da 0x159c1cf864294d3)) (q (w 0x2f145e9457d8afa 0x2aee02782d49533 0x12d42598b150e3d 0x6bc74a88528e3f) (w 0x2a642e54abd8352 0x2a661ae8b8a8b97 0x3442561c2890bf5 0x1032566c00910d6)))) (q (q (q (w 0x1304089440d9a1e 0x1a6466c4ad5817e 0x22bc4178add9bf2 0x54c571cd25101a) (w 0x1bd20a4c14902b6 0x292a0a9c08905ba 0x18fc5744ae58096 0x24b40b4892a95fb)) (q (w 0x13bc283858d101a 0x2ec0a488af09ce 0x19245744b1595fa 0xbbc1dd87e8963f) (w 0xb4440643bb9132 0x2d861688d2496ab 0xac454a80ad0775 0x2c64781491616))) (q (q (w 0xeee05d8b15000e 0x20bc585c0e113c5 0xde425e8414962b 0x13b42248461094e) (w 0x20bc07087310292 0x333c25889b886f3 0x239c224846109ba 0x2d9e6928c249373)) (q (w 0x2dbe34c882f05a2 0x2dba5b8c38d0ee1 0x23c41783791372 0x1cc444c88e704b2) (w 0x12f45b8841486f3 0x52427684e908c2 0xde41dd8a4a882b 0x524005841507aa))))) (q (q (q (q (w 0xe3425e8b0686f3 0xcdc34d8ee2882b 0x272449687790b62 0xddc24a860d101a) (w 0x3b0420a853b11c2 0x112457e88af0016 0x10560a484dd08c2 0x14442d186591259)) (q (w 0x494656880d007a 0x183412081d103ae 0x1d6c52c897914be 0x2d4457a82cb1386) (w 0x3abc1878aa10cf6 0x26422484151242 0x22bc14f890710b6 0x7461ae812715fa))) (q (q (w 0x297c09285071019 0x216c44c8379115e 0x19144908127120e 0x2bf4558867b1386) (w 0x2b92092c35d0292 0x191c09242418562 0x9060058240824b 0x49c03e850715c5)) (q (w 0x246429e8abf1d5e 0x2bf40a48ab11242 0xefc27382410c8e 0xb2e0a48ab109da) (w 0x37e40a4812509cd 0x1964339892c824b 0x18841df85a30b6a 0x11240e88af509d2)))) (q (q (q (w 0x19ec192875b024a 0x24847578aa10c8a 0x2bf4457829f0292 0x191420a4125824e) (w 0x5240928e231562 0x49657e88af053e 0x14a40e8c87f1255 0x1a643ad8a590312)) (q (w 0x19ec5a88f3315c6 0x2464417853d1bf2 0xf54282850e86f3 0x19841bc89211c46) (w 0x191c02588b915b6 0x1bc03e844915fa 0x105656d89e286f3 0xde444c80e100de))) (q (q (w 0x1194473807d105e 0x49c1ee882e86f3 0x10f458343dd86f2 0x143a21ec44916da) (w 0xf547118a8d1516 0x2c0038ae51e1a 0x40a24ac0bb0292 0x29a428386c30aae)) (q (w 0x1b4417843d1a4a 0x2bc23081490856 0x22641bc846511ce 0x6441ee4103892a) (w 0x40e05a81490206 0x49c09288731231 0x25e2092c10306f2 0x49c1eec921169a)))))))) (q (q (q (q (q (q (q (w 0x49415b8660887b 0x2c55c843d1d82 0x40c4578379024e 0x270c52f412595fa) (w 0x1c9c57142b78cf6 0x1184092842b00da 0xbbc3f441038206 0x2b9c1658898824b)) (q (w 0xeec18e41038206 0x83457f42cb8292 0x52432286490646 0x2dac2828a9486f3) (w 0x239c60787e9017e 0x33405e82d306f2 0x1a64165882f1c02 0x52408188d51bf2))) (q (q (w 0x5dc4f880ca86f3 0x29d405e82d3091e 0x3a9c0748b648197 0x2c1bc87590196) (w 0x2d52065c1490596 0x2d820bbc7e90342 0x32e065817713e2 0x2c0658c5f024d)) (q (w 0x2262065c1490206 0xfe4088417796ce 0x7040e1814906a2 0x2d41ba802f805e) (w 0x1fa45c688c3015e 0x49c41782cb0e3a 0x32c23288e71626 0x40c46a8df90d32)))) (q (q (q (w 0xd040bb41038292 0x2d416580071b0e 0x1a64065846511ce 0xc8a088c82f1bf2) (w 0x40c0888ea1044e 0x2daa081c1491626 0x278a088c1c7068a 0x44475083411a4a)) (q (w 0x226407082cb1862 0x239c41781030482 0x4460a480cb08ca 0x2b6c1a4802f0249) (w 0x22640888b151a4a 0x2d416581030482 0x32c23288e7015e 0x32c05a81910292))) (q (q (w 0x2482017c3bb0292 0x25a457140cb8a7a 0x15a017c02f0292 0x27bc01740318062) (w 0xbec49540578292 0x2d94766802e8207 0xdd4041402f80ae 0x15e005800708d6)) (q (w 0x239a088c4c71201 0x23dc31f86490a3a 0x4964f7811b005e 0x10045948dc91621) (w 0x353c26084171582 0x235432385350a6e 0x24b4235805715ee 0x23dc09284ef09f2))))) (q (q (q (q (w 0xbc00389cf115e 0x15e4f7813f101a 0x1cc420484cf1ea9 0x246475c8df90e42) (w 0x1c84094412591aa 0x105c47381499bf2 0x235429a85370982 0x13e4279892d08d6)) (q (w 0x241c42d809909de 0x4fc406802f11ee 0xec4257417793de 0x906260899917fa) (w 0x194c29d86210c3d 0x49c49686ad066e 0x39ba165c06b06ea 0x27ac22986c703ba))) (q (q (w 0xb2c3e28ccb083e 0xf0454c89231232 0x1d3c26c8525078a 0x112c3c887210e6e) (w 0x28245038df90cf6 0x235412088e716d2 0x23dc483885b0132 0x2ac05b811b01d2)) (q (w 0x1c4e788af0172 0x27bc09f880d005e 0xd740bb80571132 0xefc65289a480af) (w 0x1a1c1068eaf0f22 0x46c47b8719140e 0x49c4578337005e 0x15c03e846b125a)))) (q (q (q (w 0x4fc4068007139e 0x1fa202bc17713de 0x226202bc0570206 0x105c0a441038c7e) (w 0x20bc070841482ef 0x1fa44548057148e 0x4442c141dd85de 0x40e0ee81028223)) (q (w 0x20ba088c1110661 0xbc47b8057165a 0x12dc49541dd915e 0x3ac3f488f70126) (w 0xb2e081802f019a 0xc405e846902f5 0x24ac59287e9017e 0x37e41ad87310f8a))) (q (q (w 0x216c24984510596 0x12c09388f7120e 0xbc0ee81470562 0xd7402b882f0206) (w 0xd6c09340bd809a 0x22a456d410386ba 0x2f40bdc19b0fd2 0x105205ec057105e)) (q (w 0x2f444c80e11152 0x2b520eec057105e 0x77447382cb81da 0x1fa405e872e83bb) (w 0x7446d440bd83ba 0x24b458f88e708a2 0xbc417880d11ee 0x2b8a0e8c057017a)))))) (q (q (q (q (q (w 0x40a0eec057017a 0xdd43e281dd0096 0x241c42d80d30fd2 0x2b9c44c8d25105e) (w 0x2240e88057017a 0x3494017882f1c86 0x14da05ec057017a 0x1320e8c95d0a2e)) (q (w 0x1365738899017a 0x294205ecae90c7e 0xd743d441dd86ba 0xde61ae868a866f) (w 0x1a3a001c35d0005 0xd7434843b186ba 0xf061ae86ce8777 0x1c421e2c35d0e19))) (q (q (w 0xd7434243f986ba 0x10261ae86888803 0x2f2220ac35d0e71 0xd74622442b86ba) (w 0x112e1ae8c9e887b 0x2932229c35d1bcd 0xd74713446986ba 0x4e61ae8138891f)) (q (w 0x381a24ac35d149d 0xd7468244b786ba 0x13761ae8d1e899f 0x38e2211c35d0845) (w 0xd7427b44f386ba 0xd6e1ae835a89ef 0x284214ec35d0539 0xd741e7450f86ba)))) (q (q (q (w 0x1561ae8054879f 0x30da288c35d1429 0xd740f8451786ba 0xb9e1ae82e683e3) (w 0x1bf21aec35d093d 0x1a8c1be449f940e 0x168e0c189f88a53 0x8d2034c18300d1)) (q (w 0x17442e645b18046 0x17162e2862e8b9b 0x624699830504bd 0x2e3434c870513be) (w 0xe3450643059bf2 0x124c02287768ba3 0x124e31f83d70016 0x3c2a30fcda3162d))) (q (q (w 0x192424e44938926 0x1c62249c63f0926 0x9b41e4449d8242 0x19660378b168c5f) (w 0x1a161e482811c25 0x20ec44881030f69 0x1a1e3c989248207 0x1cc031848d0711)) (q (w 0x12360398063162e 0x1d43b888070ba1 0x278c07081028ba3 0x9c415410393ca) (w 0x2c56f81031036 0x18c03a849307ae 0x1cc36685d1091a 0x3774439882a804f))))) (q (q (q (q (w 0x174403181031036 0x1d40938073091a 0x2a12031c6cd0926 0xebc0318b850c2e) (w 0x201c3b8846d004e 0x1b3428285030a02 0x2b141eb84ed0016 0xf5c3668771100e)) (q (w 0x6743e54027808a 0x20d44a28a8080c7 0x18e41a80630aae 0x20d4031819b0fdd) (w 0x40e139825e80c7 0x2e321d7c6f31af5 0x83438c43d7892a 0xcec17c868c891b))) (q (q (w 0x208a19dc2f70792 0x2a346894493940a 0x2092281c07b000a 0x3245d1881d1eba) (w 0x10c414a87090a36 0x17461748b8d0d36 0x22844558eef1171 0x2e342188eb110ba)) (q (w 0x1dd44e68df90e42 0x3a4c58b468999c6 0xa54344868b8712 0x7c00485d105d2) (w 0x19241be807700ce 0x144148225041a 0x840f4807b0c8e 0x70c15d45d18a06)))) (q (q (q (w 0x840f485d10d13 0xba22e8c503000e 0x193a1b9c73506e6 0x1c0450b8ba31b8a) (w 0x281c3c88eb106e6 0x16d43458b8d0862 0x172c3448009145e 0x83411282670ba2)) (q (w 0x1c00286611052 0x1dc033801f03d2 0x84281864700f6 0x363423640098c7e) (w 0x1c0c089bc86e7 0xc244a0418180ee 0x141c58b8a170792 0x16ac1df8b7b0302))) (q (q (w 0x365402d85dd041a 0x265c0e382cf1612 0x331417482bb052a 0x243308947000a) (w 0x1c845c6869b06fa 0xdcc32380771bf2 0x18fc01081e90c92 0x16e003806700f6)) (q (w 0x1f943ed85f30eed 0x278c0c480d30236 0x37e43908b8d0862 0x1c38083891eb6) (w 0xdfc51881888303 0x1ffa167c40f1bca 0xb3c450882119b2 0x2c5c6bc8777077e))))))) (q (q (q (q (q (q (w 0x37e421887210302 0x241be8007171a 0x18fc323864900b6 0x16e033807700f6) (w 0x6060f4899305d1 0xdcc2828c350c75 0xba43308649052e 0x9ac0c088c10c8e)) (q (w 0x2402d822b0c7e 0x1c010806700f6 0x14145e9400983d2 0x1fbc17d893280b7) (w 0x1b4417b869e8303 0xec185426b83be 0x5ec69242cf8612 0x1004346417b905e))) (q (q (w 0x1a6c1aa830886e7 0x1472236c29f171a 0x73c40f450389de 0x177608d81888ba3) (w 0x22622f9c37f1405 0xbd4152463b9e06 0x18ce17a86328d13 0x5fa073c40901cd)) (q (w 0x11a20bfc4bb11e2 0xc2c38c820f042a 0x204a185cb8d0d36 0x1f22234c7cb033e) (w 0x1c4a0cfc811033e 0xe8c40644098812 0x130408b468b9026 0x1a4600f80ff0d1f)))) (q (q (q (w 0xd54176890f0615 0x203c0c8430b85e2 0x1a8e07f84af0a6a 0x12fc41c840506d1) (w 0xff429b43698a96 0x125c55c825f041a 0x152c5c689df06d2 0x49c324895a86d3)) (q (w 0x125c55c8c0100ee 0x277c25f80ff0ee2 0x1dc0938369171a 0x191403280250d46) (w 0x1f0c15087c081ff 0x69404a87b90f7a 0x1a8c1b480ff0c92 0x9403c81271062))) (q (q (w 0x1914348806500ee 0x2b8449c40ff8e52 0x240429a42a181fe 0x3fc1c48b170982) (w 0x29e2150c2a1076e 0xa84014836980b2 0x3fc49c402981fe 0x3fc07b868e81ff)) (q (w 0x13043b640298052 0xa437d819b1062 0x3dc0a6896881ef 0x141c49b40f7827a) (w 0x3de07b8465027a 0x67a07fc50709cd 0x1ca43c684690f26 0x14d429c84ef0a02))))) (q (q (q (q (w 0xecc21f414d9062 0x16340a684bb038a 0x285c0c880f301fe 0x1ca207fc58d01fe) (w 0x1f5c3a08095085a 0x46c0ab81450c92 0x3fe4fd802901fe 0x1f5c3a0842d0129)) (q (w 0x46c0ab81450c92 0x3fc23189fb0052 0x1d040d08858829b 0x10fa0cfc9fb0052) (w 0x67e0cf899100be 0x141c57b81ff138d 0x116c0a6819f1322 0x25ea07bc0f701fe))) (q (q (w 0x6cc63240ff942e 0x4fc3af414d836e 0x7160d287b6833f 0x1f2c19687930e51) (w 0x71427781a50f92 0x14cc260871a8543 0x130421f43b38a32 0x2572216c53907fb)) (q (w 0x26421d9c42d0766 0x20c44da84c10122 0x440df81bb034a 0x1b82048cd010052) (w 0x1c8c1508991092e 0x2644020883102fe 0xecc048814100e6 0x12bc20982408083)))) (q (q (q (w 0x1140b180b90156 0xff421f80f30322 0x3dc01483b30082 0x2ff424281128083) (w 0xa421a84410f1a 0x130429c80f30982 0x20443c988128123 0x13bc4788a170342)) (q (w 0x14e439481d10a6e 0x38b205cc0911062 0x29b2079c0fb08ba 0x9d451b896f0b5e) (w 0x6f40dd89ad0e7a 0x6dc0d98841037e 0x1cac035812701e6 0x10d420b80290f1a))) (q (q (w 0x36042a58441088a 0x3dc05c84350876 0x106020805f0082 0x2a0441a40b986d2) (w 0x3ee77f897a81e7 0x3ec3fd81971039 0x26c50b8649012a 0x3dc05c837500b2)) (q (w 0x24ca07dc0410173 0x67400841418436 0x1aa4394417f8df6 0x17c40ce87b7026e) (w 0x3de02080fb01ee 0xe6c41a84b71065 0x14d422384ef0a36 0x209c40a881d15d6)))))) (q (q (q (q (q (w 0x1c0456d84c101ee 0x10407d8389162e 0x44458b40f78b0a 0x3dc21a80fb8712) (w 0x2b841c440f78082 0x9060cb868a8437 0x86a150c06f024d 0x10607b80410172)) (q (w 0x152a05cc28b024d 0x30408940f78876 0x130401481bf01da 0x2b5c0b9849a8183) (w 0x1e32089c1b30572 0xb3408980ed0a8e 0x1ca459c85350a72 0x130402080290c92))) (q (q (w 0xb2c0bf40c18182 0x24e401480c1162e 0xb141ba8b168183 0xb32076c0411272) (w 0x2c5c5998b390482 0x24e426085350e52 0x373409340ed81da 0x2b5c3fe89df041a)) (q (w 0x1c0402c8649171a 0x24e439480ed0296 0x306060800b0082 0x3b6709819d1cd1) (w 0x10406088d70105 0x24406041138052 0x19240898a730123 0x40456b87288227)))) (q (q (q (w 0x44c0aa8191008e 0x40602080c11932 0x33440368a0f1369 0x30464c810100e6) (w 0xe72089c0290082 0x44c3fa87410122 0x3264014810100e6 0xf5a014c0410182)) (q (w 0xd64267404184ea 0xde438b83cc8123 0xec01e8abe8183 0x44e14281268203) (w 0x23ea0b9c223024d 0x26ec706421b9882 0xdec46c42238e96 0x23ec49288331266))) (q (q (w 0x20843d188248517 0x49a165c8231056 0xd4c31642cd9a2a 0x1cb4178821a86d3) (w 0xde63698d328437 0x1cf21cec1470941 0xa1427243b3805e 0x296431d8b02850b)) (q (w 0x307419d43cd96a2 0x49c55c84948677 0x114409d43fd971a 0x28a44128835105a) (w 0x1bf44fb413b9046 0x104e5a889a9140e 0x10b644b837b111d 0x28c4478b750ff1))))) (q (q (q (q (w 0x61428185328877 0x1cc462187070962 0x98a231c4511bf2 0x1f8a234c1ab0352) (w 0x114436e416782ce 0x14fc1dd8746890b 0x98c5c782608937 0x18e40e1828e8943)) (q (w 0x21bc4888d390886 0x35546cd428f8b92 0xc941a5834d1a66 0xbc4443428f851e) (w 0x2cb41a6c8b30c8e 0x13bc25885228887 0x14dc29c89ff0e62 0x187c2228b511bf2))) (q (q (w 0x60c221802900a2 0xdd453944bb9246 0x66c38087de897f 0x223a267c1830cce) (w 0x23ec32384e585e2 0x1eda25dc4bb0a07 0x38545c1451986ea 0x14fe38087ee8a67)) (q (w 0x15dc49e894b0c85 0x188c2fc85f504da 0x24f458786428a8f 0x1e6c3cb87051292) (w 0xcb42a385b50c9e 0x1c0479b45478c46 0x1f622c2c1830e96 0x191c57445af8e02)))) (q (q (q (w 0xbc444f44bb8976 0x18e61ba87bc8c5b 0x319a221c4430a05 0x44453945038a36) (w 0x1a3e2778c668c77 0xcdc1d883811885 0x137c25c81cd0e8a 0x188c1bd8429089e)) (q (w 0x22d421887310e6e 0x1f641ba8b8d1bf2 0x20fc45088b30f6e 0x1aa2348c451114e) (w 0x66c0ce8691026e 0x25465f802900a2 0x110c2ae84bb0c8e 0x1edc45487d88977))) (q (q (w 0x1a4409b8a9e8d23 0x191c04a80e110f6 0x65c0ce80510306 0x101c22180290336) (w 0x22a43ef44bb8976 0x12ec33386918be2 0x248c0c184430336 0x153c2a885e88887)) (q (w 0x91445487c88977 0x12d425984228d47 0x1be03787b68847 0xddc30084830e75) (w 0xdde286891112fe 0x193c32982f712d9 0x1f22241c6b313d2 0x1806487886306b6))))))))) (q (q (q (q (q (q (q (q (w 0xda2359ccc11b35 0x13745c682750d36 0x243c431889d1256 0x78401d826289bb) (w 0x38044ea8eb68d87 0x18061be88d90c02 0x141440885e51265 0x1be431645e58a0e)) (q (w 0x9b469986ff13d2 0x14142c58a171092 0x13bc3b885010a0e 0x4345e986b28c5b) (w 0x1fb43808810821b 0x43449982ef0aea 0x38414f81270bca 0xdf4459889d0c02))) (q (q (w 0x9e413e8482821b 0x11143da81890d62 0x39444f85310c46 0x228c09082f11076) (w 0x29ca241c5df142e 0x24c424185758e02 0x1914086862d069a 0x43632384430b32)) (q (w 0x29ca1a6c4dd1165 0x226419586851126 0xdd43d644838ff2 0x141456e868a89bb) (w 0x5d424145e58a0e 0xafc2f282f10907 0x1664323810d069a 0x61a086c9230886)))) (q (q (q (w 0x201c61041878f42 0x38454f434d8ee2 0x248c32381750bcb 0xd34274815f0236) (w 0xf54013864506fa 0x4360c18443021a 0x57e0c18e770c3d 0x224a1a6c29b08a5)) (q (w 0x191c0768a730a0e 0x110c0868183027a 0x180679a8cce821b 0x2274408829f1111) (w 0x191c04a462d9166 0x1ace06e818a8d63 0x6a60d4825d10b5 0x220a366cbb711b5))) (q (q (w 0x14144988489170e 0x57c69887708913 0x22d41aa86768d9f 0x1b4e45988ad115e) (w 0x1a6415f8cd91145 0x191c2ba86471bf2 0x43424484428dbb 0xbc433b889e8dc3)) (q (w 0x18b650b862d0dff 0x5d40a0c2f10281 0x1b8457482a90c5a 0x43436e8b8d0d36) (w 0x228a0bac9230c8e 0x221c051862d95ba 0x5060a08ae88dbb 0x1b3c3238489012a))))) (q (q (q (q (w 0x110c08681750912 0x444633838882eb 0x5d60ba89228887 0x1272367cb3f12e5) (w 0xc94317449d8656 0x48478b84e88c5f 0xdfc38f46e18236 0x1c3606c84511eaa)) (q (w 0x2252388c979122d 0x3a541be471385e2 0x1c5e1748649039e 0x87c30183190c9d) (w 0x114e2298f0a8c07 0x4bc14d844b056d 0x49c5988aa10266 0x15f2097c925121e))) (q (q (w 0x1c8c40842b78a7a 0x1a04106855b093a 0x2afa24ec661150e 0x393c18085a11d16) (w 0xca434987610efe 0xc066718775064e 0x46c09b858d11f5 0x1c6e799844907de)) (q (w 0x84e10982430b41 0x1d5464286311cc1 0xb241098693025e 0xc041e4826d0e36) (w 0x177c431890f0586 0x1d3448e89250a7a 0x22cc499849d19c6 0x4be0ba8b511536)))) (q (q (q (w 0x19c42da8b430bd5 0xcac1a988110a36 0x23ea180c8b3064a 0x46c09b881112d2) (w 0x3b143f68b0d0326 0xda43e4889d06ea 0xc041e4877d0502 0x281c3b288b3121e)) (q (w 0x2e3434d8df90d32 0xc0c0c441938b32 0xca4349877f1c9e 0x1dd46fc8699064e) (w 0x1b8447d430199c6 0xfbc58d852d077e 0x393c319860508fa 0x308c1ba877f0fda))) (q (q (w 0x1c6c14082c90f92 0x243c16183010792 0x37e439b893310c6 0x14f467187750e9a) (w 0x2d4454d8193124a 0x22cc499812f1256 0x1f92097c175123a 0x1faa0c9c8090e02)) (q (w 0x9b408d8e7306ee 0x8342e483c90e32 0x1540c442c3950e 0x251202ac18b019e) (w 0x1c0478340cf8962 0x37e434c82fb0fde 0x155c08a42c98306 0x4bc2ff82c8822b)))))) (q (q (q (q (q (w 0x14242ab87be8603 0x2e8c08d850d0a0a 0xdf2181c7011ade 0x22942d1895f0716) (w 0x2ab427784810a66 0x10cc54e85571556 0x1a6438083031142 0x167a23ecdf90e6e)) (q (w 0x16d42bf89631aa6 0x8d40e7887d1af6 0xaf412c88ad114e 0x26c458c449d930a) (w 0x1cd2284c50d0a0a 0x127223ec32508fa 0xd6c13c8127190a 0x1cd413683750f6e))) (q (q (w 0x1abc23e83c9057e 0x4bc453883f1156 0x2a6c671874d0602 0x26ea23ec17516a2) (w 0x159c0ef8651002e 0x127629e837f103e 0x1b4424e87a70fb5 0x1f44418869f06fa)) (q (w 0x338c3a687e70fc2 0xdf2296c2590326 0x200c2d1838b0a3a 0x2ab427784810a66) (w 0x10cc54e85571556 0x1c04181c3030ffe 0x5d46fc86990a5a 0x14b418281268a5b)))) (q (q (q (w 0xbc417d82f906a6 0xca4193832b064a 0x276c1b68860860b 0x14b643e85d30a36) (w 0x201429e82171a8d 0x168640588090fe6 0x11f41808305025d 0x181656e816a860b)) (q (w 0xd406685d30229 0x70c169818b10fa 0xdd44c285b1046a 0x37e434c88a30606) (w 0x1a6466c8c8504da 0x33642d040359bf2 0x181401a812704de 0xf246fc86990bbe))) (q (q (w 0x14b201ac2f905ee 0x32144c282350696 0x456051826d02ea 0x454093827317c5) (w 0xbec01a851b1cee 0x11f418283c905e2 0x4bc0ba8b511536 0xd609782c90602)) (q (w 0xea42f6824707e5 0x15e417b82f906a6 0xb265038765022b 0xd4457883f114e) (w 0x16640ba88ab025e 0x1cd4140851885a7 0xd6c6ef43018792 0xdd41d487b70b76))))) (q (q (q (q (w 0xbc417b82f906a6 0x229c50387650e6a 0x13d400d8301107e 0xb4c45686af16b6) (w 0x4bc45588af0602 0x5d4671874d006a 0x1f4408a87e485a7 0xc0e17d87e90fc2)) (q (w 0x2024182c8190e45 0x1fcc40281148697 0xd2c18283f3818e 0xcac1a5c5990606) (w 0x72a23eca070eca 0x1c8c3d285370b6a 0x15e456e816b0a36 0x281c3b287e90fca))) (q (q (w 0xa0426e41cb85f6 0x2b7418284dd901a 0x4bc23e83c90396 0x72e1698175006a) (w 0x19cc19b862112c9 0x6e428d85b50b72 0x1f940b583a906fa 0x1fa441887e10fa2)) (q (w 0xd6c0ef447d8fce 0x2d2c00d87ad0da2 0x14f45ad83750d3e 0x286440587f3100a) (w 0xbc4671874d018e 0xbec17c835308fa 0x77e5038765064a 0xdd408881370c99)))) (q (q (q (w 0x17b449044f591e6 0x49428e4425884a 0x4963c088f70222 0x13d409285790bd9) (w 0x105c25884c106fa 0x146c6a484890a6a 0xbe41a9847d03be 0x1a64503876505f6)) (q (w 0xc9c19583251bf2 0x6c6c841df8652 0x84c13a869f1696 0x1f443f2853d16b6) (w 0x11f63f387e90fc2 0x37e434c8cd909b9 0x1a5c3d244dd8792 0x13141be81250af2))) (q (q (w 0x105c27a84b10982 0x29c46a484890a6a 0xbe423e84dd0a36 0xf2417882f705f6) (w 0x4bc16981cb03be 0x1a645038765006a 0x2a6c671874d1bf2 0x247a092c17516a2)) (q (w 0x24b443389130592 0x22a434541cb8b32 0xa0456e87ef0f96 0x4bc0e583c905f6) (w 0x49449688b502ea 0x123c1f741cb806a 0x219c48982f90d1a 0x22d419483270036))))))) (q (q (q (q (q (q (w 0x249c29e8b4b16b6 0x24b4671874d123e 0xbe413d8dde83bf 0xf24178877d05ee) (w 0x2d6c5a5801b03be 0x24b40e589270a7a 0x49448f891310ce 0x4bc0ba8ce30e9a)) (q (w 0x17541a74035806a 0x289402d8b2f159e 0xc3411c805480b7 0x1a6c6fc8699026e) (w 0x173c0fc832d171a 0x1f2413c8054824b 0x49447d85071cee 0x2b7440887010fda))) (q (q (w 0x218c45985cf03f2 0x4966fc8699121e 0x193c17c84fd0631 0x285c3fd83c90f26) (w 0x195441f87350e02 0xbdc31187910bbe 0xd45038599024a 0x170c2bb893a825f)) (q (w 0x90c1fa81930bee 0x7e456e82fb0b6a 0x173c3c9864f04da 0x188c17b812f065a) (w 0x338c3c8874d024a 0x177c01a8175140e 0x38642a341258b32 0x1560fc8054825f)))) (q (q (q (w 0xb64090897705f9 0x1fb4380862d1022 0x1a6c54d821300aa 0x2e345a881f90d32) (w 0x24942e78df90a7a 0x243c431891d1166 0x156092803502ea 0x1b9c32785bd0d89)) (q (w 0xbe438082a5142e 0x229c32a873505e2 0xbdc30480a7107e 0x338c79987910eea) (w 0x188c45686af140e 0x15f431a83f88397 0x20c429e869306fa 0x1e0c3f387d10fca))) (q (q (w 0x77e671874d140e 0x17f4298857706dd 0x332c5b180e68427 0x64c3f987ff0266) (w 0x278c66c8189013a 0x37e4390869902ea 0x84c3808433082e 0x15441fa824303be)) (q (w 0xbec277864f0b6a 0x9b40fc82f105ee 0x173c3c987830f22 0x72c1968623140e) (w 0xd40ba812500aa 0xdf406989e280ab 0x13bc59141258c92 0xa6c60b80310dea))))) (q (q (q (q (w 0x1fb417e80eb017e 0x240308743024a 0x2b74209868b113a 0x49c48786550b32) (w 0x1e4445887c9176e 0x9ec19681f9140e 0xc649588b30b9e 0xfe42bd8ab70acd)) (q (w 0x1e1c3ca83eb0c52 0x24942db853d0fee 0x1d3c3ad81f90062 0xcb45d585cf146a) (w 0x218c48e88b31256 0xcdc7854031921e 0x16fc2e081b9017f 0x24fc17b82bf05f2))) (q (q (w 0x22ac45789650af2 0x3ae31188a7107e 0x17840dc80bf0c85 0x90c2a8891910a6) (w 0x49642d85c2817f 0x253c49d847b08a5 0x28c05f81250af2 0x1e0c32a8add0d16)) (q (w 0xbc40fc8ce30e9a 0x90c3c983f505ee 0xcb450387910c9e 0x2fe2e780310c46) (w 0x3ccc2be847712c1 0x2fc2db89190a7a 0xbdc32783f50486 0x1e0c3c8874d03f2)))) (q (q (q (w 0x281c67185cf0f26 0xc4075832d0c46 0xc601a817500aa 0x19c201ac7010e69) (w 0x15618083250e06 0x1d9428d80350f02 0x5d445988ab140e 0x1df201acec30b46)) (q (w 0x2bdc76e40bf822a 0x146c1ba80590f1a 0xbc431f8c1080b3 0xc401a813711f6) (w 0x22bc2828054806b 0x22ac50387651262 0x1560ba88b3116a 0x48408d89691021))) (q (q (w 0x4ce018863e824b 0x228c0e5c2f10145 0x15409281210266 0xdd43e04035806a) (w 0xd41f740558fca 0x4960a9889c806b 0x302033c067024d 0x332c20783e9007a)) (q (w 0x193a0efc0df0183 0xafa109c5530aa2 0x309444e42438266 0x1ca41be8df90d32) (w 0x228c0e580310266 0xa6e09982430242 0x22417b809f1e59 0x4940a986f50e32)))))) (q (q (q (q (q (w 0x7e43c882130536 0x90c19685cf140e 0xc601880350266 0x137c72e80df0e3d) (w 0x1cc434c87a306fe 0x397447d40359bf2 0xcb41ae4125923a 0x12cc4a88e5d114a)) (q (w 0x1c8c7618125096a 0x168c7548be10962 0x65c0288183030a 0x37e43988a070f22) (w 0xa467187750b26 0x118c23d81768267 0xdfc28e84df0f46 0x218c48e88fb11b2))) (q (q (w 0x164c6fc869900a2 0x54e0148ce30eea 0x20240bbc8a91c19 0x90e0c18197047e) (w 0x143a14dc1750062 0x259425a82bf8966 0xdd447e862305a7 0x133c2f887df11ee)) (q (w 0x14455e829b006a 0x281c3c887650336 0x338c3ba85930e9a 0x60c09981530052) (w 0xd32180c1750062 0x13c42bc893f05f2 0x235455388db14d6 0x16141ba84510a3a)))) (q (q (q (w 0x228446588d11086 0x54c180874b12aa 0x281c3c180510266 0xa40c18ce30eea) (w 0x10a2099c1750062 0x3b0c23182610aca 0x49c1ba843504ea 0x1edc3ec88a5115e)) (q (w 0xa402885af00de 0xc062d1819b033a 0x259415a85bf0845 0xc3619686230c9e) (w 0x23dc1ba85791d86 0x4dc26785f10fbe 0x1444a88ebb0602 0x1e443b2819b033a))) (q (q (w 0x164c5c689df140e 0x5d40c18ce30eea 0x4cc20380310052 0x324408882448603) (w 0x110c33a43198306 0x147427785830306 0x23f21a6c02900a2 0x23dc1ba8579061a)) (q (w 0x229426785f10fbe 0xc0418c8243069a 0x1dd42c98133080e 0x281c67187650f22) (w 0x6740ba802900a2 0x4ce01881830336 0x90e0c183cb0c3d 0x383a180c3c30be5))))) (q (q (q (q (w 0x252186c4d9194e 0xd641d443198c7e 0x8fa1a6c94f0cae 0x4cc04d817502ee) (w 0x1a8a0bbc0310306 0x4cc04d834f833a 0x129a1aec0310306 0xdbe1bf85f309a6)) (q (w 0x9842e082f70895 0x1bc09382750d42 0xdd4761836f1d52 0x16bc3db87d9115e) (w 0x4dc09a8131114e 0x66c0ce8051030a 0x5dc0c181330136 0x37e43988a070eca))) (q (q (w 0xc40148b8d13be 0xdd445a406f86ba 0xad209bc7b70fb2 0x15e428d8537082e) (w 0x2554454854282ef 0x6340708318856b 0xa46fc869900a2 0x1be018813300de)) (q (w 0x12dc20a847b0699 0x1e0c3b2821d067e 0x1a420c6c579140e 0x4cc04d819b00de) (w 0x24ca037c0310306 0x4f2099c2451102 0x5dc0bd433f92d2 0x15602a8931027a)))) (q (q (q (w 0x25ac49383d300c5 0x2a04183850702f6 0x15448f87ef11b6 0x67402881830266) (w 0x281c3b2806f0336 0xc40148ce30e9a 0x154351406382ea 0x15604d8a070eca)) (q (w 0x1543e588a90fdd 0x6740c180630136 0x5d4018806f0336 0xc41a7813c80ab) (w 0x22fa031c06f0306 0x26ec66584b1082e 0x2592099c02900a2 0x229c457821d057e))) (q (q (w 0x2af450387910eca 0xa40288ce30e9a 0x84c0c6817a857f 0x14455e82bf065a) (w 0x1d3450387910996 0x141c0af802919c6 0xc40c18197027a 0x154311817500de)) (q (w 0x10aa0c6c29b00c6 0x24fc17b84b50966 0x210c17c857912ca 0x188c14d818d11aa) (w 0x141c0af802900a2 0x1bc0188183027a 0x22fa02ac06300aa 0x117c251878d0962)))))))) (q (q (q (q (q (q (w 0x46c0c284e70892 0x18e283802900a2 0x614031813312a9 0x12c47a240638306) (w 0x105c1df88bf09c6 0xa40288ccb0be6 0x141c6fc87310e42 0x15414d8063056a)) (q (w 0x37e439887210d32 0xc40c1813d0052 0x4f4283844300de 0xc603780310306) (w 0x125202ac1110711 0x302031c9df08d2 0x92c488406f8e42 0x3067938a870462))) (q (q (w 0x4ce4818413124d 0x23620afc85d123d 0x13e437b418d8ed2 0x14dc57b84468427) (w 0x92e0d7849a8463 0x37406b8409070d 0xec436b429b81c2 0x1b7c439803b0472)) (q (w 0x228215ac0d701ba 0x3cd445588a51cba 0x1f6417988b2857f 0xd361dc8b2085e7) (w 0x1dda1a7c0770e85 0x55e005815707b6 0x1f7a1a7c071069d 0x20421aec7cd0dda)))) (q (q (q (w 0x378455f436f82d6 0x338c3ba860d0892 0x338403b8914870f 0x85408243d380e2) (w 0xfdc1c28eb30496 0x1d342bc8a230ad6 0x1bbc0ec80db19c6 0x38c00e43db971a)) (q (w 0x332c439824b010e 0x3ae43e2816d0d5a 0x1bbc0ec80db11aa 0x236413b87c8803b) (w 0x1c845c6801d07b6 0x76671874d1bf2 0x22cc49986ed11f5 0x23f4210885e810f))) (q (q (w 0x24b43e588db1b0a 0x23c44cf890082db 0x3bc016424b892e 0xcdc16e8c40805b) (w 0x113c1d581cd0e8a 0x22cc45286230852 0x37e439888af116a 0x78e0f1812685bb)) (q (w 0x49a112c225024d 0x7a4093422b8456 0x1ee03d812683d3 0x49a0f6c1ed024d) (w 0x964041407780ee 0x1fe12c807e8107 0x8ca144c289024d 0x8a4093423384b2))))) (q (q (q (q (w 0x1c603881268453 0x49a035c06b024d 0x1f4093426984d2 0x99e133812680fb) (w 0x49a0f2c1e5024d 0xa0c0934287850e 0x99613281268507 0x1ec203ac075024d)) (q (w 0x15c4093433784b2 0xf6e12c8c188757 0x49a1f4c7fd024d 0x321409343eb98de) (w 0x1026690812687ef 0x49a20acbbb024d 0x213c09344239a26 0x10d668181268857))) (q (q (w 0x49a227cd59024d 0x378c093445395a6 0x11ee6a7812688bf 0x49a1b2c25906c9) (w 0x1ecc093447d9e4a 0x30612c80c0891f 0x49a24bc2591b0d 0x3b2c093449b9c36)) (q (w 0x12de6b08126894f 0x292a265caaf024d 0x96450d44d384b2 0x816102812689bb) (w 0x49a271c2591729 0x315c09344f59956 0x14b658981268a33 0x1a722a1c5cd024d)))) (q (q (q (w 0x2564093454784b2 0x15c612c8b3c8ad7 0x49a054c0a9024d 0x28ac093404b8096) (w 0xe561ca81268af7 0x10ba116c22d024d 0x964148442f84b2 0x160e65b81268523)) (q (w 0x49a2d0c993024d 0x10c093406180c2 0x168e62d81268087 0x26fa2d7ce55024d) (w 0x26dc09345b184b2 0x161e2c381268b6f 0x13fa2dec5c5024d 0x2cdc09344ff84b2))) (q (q (w 0xa5e14b81268b83 0x49a2e2c8bb024d 0xe4093427f84fe 0x34606881268073) (w 0x49a0ccc199024d 0xa1409345cd95e6 0x174e3718126850b 0x49a11ac235024d)) (q (w 0xd8409343338666 0x1756561812686c3 0xff22f0c659024d 0x2409343fd84b2) (w 0x96612c828e8013 0x49a147c34f024d 0xa4028412787a6 0xa45a3819080a3)))))) (q (q (q (q (q (w 0x17c0328914869f 0xd743f743d399c2 0x17b6210875686bb 0x17de16c80311cd1) (w 0x1c8c29a80c90135 0x92c380890a8bfb 0x123418646058e46 0xffc4e58520861b)) (q (w 0x10cc4c6853716ba 0x45c1db847a87ff 0x19fc26081d115d6 0xede16c864b14de) (w 0x11ee46c8b010f91 0x2994537846b06ea 0x1c4495891d076e 0xede17880311066))) (q (q (w 0x7d4246c46b14e5 0x12f402c801c8c53 0x2cec2da8af90f4a 0x1c8c6a4851b082e) (w 0xedc314805102fa 0x2474459859905b2 0xbc450387651256 0xede0358684803b)) (q (w 0x18a6196892b05b2 0x18b6140806b0f91 0x1ac0c8813f03d5 0x18a4537828f01d2) (w 0xa3e13a8260827f 0x74499813f1bea 0x22cc16c8b8d13be 0xbc449580311066)))) (q (q (q (w 0x183c6af8558803b 0xcac2e5897b14e6 0x1f4408805b09d6 0x166416c8e110c0a) (w 0x20cc00e85df1166 0x23ea09fc03105e2 0xc1c2758dbf061a 0x29cc3c887370e02)) (q (w 0xcb416c8a071bf2 0xbc4459813f1266 0x15dc2b1413f803a 0x14ec33085690cfa) (w 0x177c2cc8e110182 0x92453f430d923a 0x24229dc32d0b9e 0x24cc29d805101b6))) (q (q (w 0x1bf4377874d061a 0x37d45038b8d19c6 0x218c45982d9027e 0x7600e82f1121e) (w 0x2462a9854d0c11 0x36e4178bb71069 0x4fe1e48111142d 0xc3603b8e210e1d)) (q (w 0xbac1b4886306f1 0x24420982f105da 0x338c37e869b0eea 0x169414f8a07171a) (w 0xda600e855d0b32 0xde600e810d1cad 0x42c179830505b9 0x229c028855d0b32))))) (q (q (q (q (w 0xb7600e836906f2 0x1fec0d1806b0f6d 0xb761b4837905ba 0x104e5a080770fb9) (w 0xb84383801b0271 0x7343a284130d52 0x218c47d84511d46 0x15742cc810b05e2)) (q (w 0x1dd45c686ef00a2 0x7aa00dc29f19c6 0x7400d82f100d6 0x6e16e837906d2) (w 0x20641ba80330a69 0xda6035843e85bb 0x26b211bc701046d 0xde603880771c42))) (q (q (w 0x1dc3ee89ef0e85 0xb642ba441380e2 0x23ec43a82128aa7 0x17fc4998a6f060e) (w 0xa7c2a982f11022 0x6c00e855d0b4a 0x64403b89288037 0x35603880cd01aa)) (q (w 0x84e40981a30f95 0x16522acc9d71005 0x338c17682eb0652 0x243c4958bb70efa) (w 0x169414f82f110c6 0x6c00e855d0b32 0xb7618282dc8ac7 0x7341d884550c19)))) (q (q (w 0x1a3417086c703ae 0x46c1078b410372 0x1dd437a8309059e 0xbb417586ef0d36) (w 0xa7c5c68ce306aa 0xbc44598863121e 0x166472b856300a2 0x6c00e810d0aba)) (w 0x21b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,129204898291758),(6,98967590600871),(7,98967590600851),(8,657604719695413264),(10,544997684231667760),(13,1058448174731419694),(14,129208052826167),(19,14698537099),(20,1761313),(21,824251650810216583),(22,972888031102181511),(23,131956093378672),(24,1523743),(25,9335047882586253582369),(26,2454456319384417372527687511588895),(27,7674638260566769148044),(28,8486344540505536135214),(32,4169414546461900931103),(33,6899793932026177134622),(37,1080966727187955758),(38,131951261278320),(39,130305953980587),(40,704545),(41,9335133493863080239249),(42,932331994821558305),(43,131952066846832),(44,139102449279121),(45,76473450479741194271670428),(48,9731924014),(49,15975330754186642194463),(51,9731891246),(52,932345738648887327),(53,10671497262),(55,583942155996585598118711701365009774952454),(56,10671448110),(58,13892673582),(59,10671415342),(61,13892640814),(62,13892837422),(63,711647915223859247),(65,927820697337643055),(67,7708172398804795224898706913255453),(68,17594266632214),(69,76473450479738995181224081),(70,963884132261617799),(71,127006143668270),(72,203417369485362),(73,517963990832963606),(74,12214255649),(75,8855148803290573307934),(77,86871888511009),(81,12215099446),(82,2028471242300489109506482273075206),(84,100066228879406),(92,132503030603822),(94,16107331696),(95,61147003124512628533347503398608715808),(96,9335137998015013797935),(97,563016481593065501),(98,6369256027704488171994453201109019),(99,1080966175620202557),(100,9335047883686570516513),(101,8855491060922825105507),(103,10537279577),(104,12550340654),(106,48060594291915630301265943),(109,76171181784478198463201310),(114,119309226369078),(115,212942008510136900825406062598),(117,72544035516889915164876858),(118,100066162507809),(121,1134993977985957921),(122,86446867058562757462065183),(123,119311441731729),(125,113810057855009),(127,76169189527141825707958298),(128,58830448975883),(129,166029410254865),(130,3221610538),(131,1288129558650019862),(133,14698143901),(134,1080993115668373559),(136,13892821145),(137,132503030833198),(138,7464233779847732975262146411077666),(140,1040431580085157911),(142,9335106470618263584975),(143,14020088508102268911645),(146,846820508149148860528953253910),(147,76171182131343338218135598),(148,6774572423133787505701355407032338),(149,121509457936414),(151,596753597530040648250752983072),(153,623992506203507665308861448224),(155,837737704304345104),(156,14942272559708702466054),(157,5111746641952959591896167779786782),(158,120407127719969),(159,9298091360537329139744),(160,9298240005715527122999),(164,247615514129584102973477502994),(166,8670951612621752713350),(169,569518312129042977291371798554),(171,8670956120620299018355),(175,9298194897142962077738),(179,7708172341678216737237175869120541),(180,4612231017210392829981),(181,85772108505116),(182,5111761500860356265444670211711063),(184,100059182383134),(185,102815948431406),(186,15503671327),(187,111230510164178850640879649),(188,111230030553349177599451166),(189,131951999451169),(190,139098690879521),(191,5829828732011913723937),(192,16912679036),(195,8892371095452946915530),(196,157232310509594),(197,157232310509590),(198,927825092095434830),(199,19194405015),(201,1085493960878817304),(202,1288079523287638033),(204,932347938612379694),(207,8117283551094886260876),(212,1360219032015683619),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(226,837748699420696601),(228,4612203994514123972650),(229,12215099513),(232,16980304080),(234,1085454381883727902),(238,264949393471234821048244518918),(239,3724368744993824620565539639631365104503808018),(240,10847144912192706764806),(241,100616656707630),(242,127004935774254),(244,100616522227758),(245,85771571626017),(246,127004801294382),(247,7505070978810781671668024774901776),(248,9774940824157369249809953751065154881345405730826),(249,1053962167625842767),(250,8855473096556791848992),(251,7302553858654636807934968194465862),(254,4169432578455012507665),(255,544757698065646726459652522136),(256,846816881224287221180772802648),(258,8597218666330316947502),(265,1134992877669023777),(269,127247485812818199500480534),(270,544997682620997665),(271,52174349017582079009859655311515041832),(272,10994736881380184383498),(273,569514683580840802676023500822),(274,129204227498030),(276,102815813951534),(277,129205167022126),(278,1058470171138678830),(280,1080984870674071696),(281,1053936882281431087),(282,8633913992795328397358),(283,1085454381882810398),(286,139102919426201),(287,1035907085977788447),(288,9298239962829807689759),(289,1085481319917690911),(290,86871620124705),(292,16174424113),(293,16174997661),(294,70730646661362233630933022),(295,139100771770541),(298,66498447057536491931697290),(300,53174251877784490639328086204906594336),(302,1360149213027319846),(306,97318256042030),(307,11879669806),(308,11476983854),(309,2454419166371905060785248822116358),(315,34155954825249060334985233),(319,1058448727105011758),(321,97318390079534),(322,8892366574258851520558),(323,97318121644078),(324,132503030800430),(325,623992510003987358885954347095),(327,166033839480870),(328,131953543487535),(331,9298240006267967332398),(333,193140409412957761349448032266),(334,284758551601791844287769075746),(336,13892722734),(338,11289668611578937106450),(339,282280554095039643588122443794),(340,15704965226),(343,1139531666031222972),(345,102816619585650),(346,2150190451166623591223145204506647),(347,931039112868096022658864177225),(348,819754100241612915),(349,6863013053118949802130),(351,569518312129340214870402351126),(353,626470506330021791891953508384),(354,139100771557529),(356,307045703918259249557937823778),(357,569518312424578215683681878046),(358,1058470170803527726),(360,120410617634973),(361,63145794036039231885188847699174809634),(362,1139540462862499955),(366,1139539908609597473),(369,9298212941231439978587),(371,63145794036039231774377761822608850978),(377,102264782405687),(382,4427461800660425834520),(384,481941791085092943),(385,911196412949403649303833821245),(387,16175030425),(389,2176963524517970526214),(390,69519101399605880581570606),(391,4243233054552609906714),(396,7650852897),(407,96722920717973624549802014),(408,14497210525),(409,6899793938073491087390),(410,579422134970316159343226077299),(411,111228887066873146314121263),(413,960679253881880504874335223840),(415,120407127703585),(421,500937685811348322397530410663866534436892),(422,76171219020328989414260937),(423,6715330999843625779233),(429,3689560502618242146321),(430,63145348291008882482235116636753846296),(431,62126366629905),(432,71032730817071915744944174),(433,1288079523354763275),(434,8670987648569691291695),(436,716158112859799585),(439,10470227996),(441,247603725516224686323537100806),(442,16979796113),(443,76473450479735144071774323),(444,9297875171812297375790),(445,37783175096029308653264927),(446,14362820694),(451,66194370739048437453832234),(452,86871620321313),(455,72846414757473075492151464),(456,8560329705973458714759),(457,842266599142613106),(458,72846304045474638944608302),(462,102816485187731),(465,702630269064978460),(466,16174940336),(467,16174940209),(468,13577348635934797389872),(469,1049465718582886446),(471,517972787999858726),(472,1823976541990764550),(473,1080984316354281584),(474,30239724167190),(475,6715330977297462575136),(477,1841990940500246534),(478,76171219020333935337275560),(480,1787984033285242952),(482,1824012830304206920),(484,4026925088),(485,132505043935377),(486,4868357730336064831845895062315120),(487,130869909533786226404089873),(488,1058465223873781963),(489,76171182131343338218135697),(491,3689565013364829323295),(492,1135033560404377661),(493,8670987639222432776239),(494,8855491059270000443439),(498,1085489019654225950),(499,139100436004897),(500,6899902023371278147630),(501,1040428282355720238),(503,2147737626),(505,61149356044971853850940829029401862172),(507,1139543212312338478),(508,1837523629186318408),(509,391843406298734618),(510,72540862289556782375501855),(511,9298244509867863302300),(512,1751918947952836614),(516,623994626140594960057052217390),(517,183623811194954),(518,5369356358),(519,183623744045126),(521,716158662683328558),(522,792727003308638254),(529,71032730812578761746235438),(530,111230030895670028413829168),(531,9664126992),(532,4612231017210795745367),(533,810744701494034478),(534,4746623644122356301449358861582367),(535,8634062628076712517679),(536,3547423),(538,87420972679184),(541,856720400357830003531671060511),(542,14942272545964605792262),(543,85772108693537),(545,990905728079470625),(549,255045873156951779398740230154),(551,96768164454446),(553,846779545893888046),(556,12470404365078758055954),(559,8080516174183534911534),(561,62868385780973069826007071),(563,120410684416114),(564,20267261987),(565,16980238489),(566,517946396431958049),(567,7261682063566961941832633420562511),(568,16980312271),(570,9298240006267967348906),(573,7600707142692958429271),(574,1085468126920122414),(576,16980353224),(577,72543666563988540744974368),(578,37783212025546253091168285),(579,990912328974688403),(580,139103926182003),(581,626468390119487666072776704115),(582,16980238518),(583,6936818045460759494702),(584,50583642456138),(585,6937153602761295863205643621220374),(586,130869909538296972991266847),(587,6973693518109889052719),(589,1058470171943985198),(590,487333201014085295931335507339718091456552),(591,321),(592,11142914413086481178662),(593,1540279456911474710),(594,103371201042077302919839766),(595,71031291808886434852552750),(597,72846414689911934054695119),(598,7933045819780329840787),(603,842273746303737902),(604,12765556771658379026443),(605,202317723639856),(606,14228791503),(607,16980033681),(609,837755302798901281),(613,6899875003423855263790),(614,4126125166683064173642484422404038145540980770),(615,1085487363003785247),(617,8633918497493259206703),(618,1558296054712647754),(619,3394610782210772688922),(620,1558296054712582170),(621,1558295504352788506),(622,70729060223369592003510319),(623,1288079527045750803),(625,128654404575279),(626,119858982232154),(629,981870488727281691),(633,15053052125886106181711),(634,581900130816564151433211117614),(635,14942313110800872046621),(639,76473450479729094610018351),(641,139102113734801),(644,76473450475231547062075507),(645,11142914363603156426799),(646,1139543211574403187),(647,517290344743233387603467026834793643442210),(648,1393953121746632990587091135090559083788517382),(650,6107160605),(651,143617366974359995321851920390),(652,1058449279075696686),(654,517964540790104090),(655,1950117466483327023),(657,7018560508610361091499881717309471),(658,12765628834750780792858),(659,16108036264),(660,963874235381686358),(661,85771570913311),(662,1058448728715903022),(665,8634071641874446803142),(669,96722957719537717598347296),(671,1135039607785619480),(672,15705333875),(673,8670987630975223283758),(674,15705358563),(675,76473192009125537338515503),(676,68312389427989571186147442),(677,14564384972),(681,16174522423),(682,16174973137),(683,14564294809),(684,981870490338148385),(685,1139543212648243404),(687,15435874359),(693,6973711529760827613230),(696,8633923006042299793455),(698,16174727325),(701,1062978719843835950),(702,113652235457531251960594505),(704,16175038676),(705,1085494515199189038),(706,1085480765128712223),(707,8892371099300633321518),(708,15053083657681976754216),(710,139102919475354),(712,1085481323140030609),(713,1666451723256750181),(715,711652309981650974),(720,72844680538322124657705006),(721,8670987648019868377134),(722,12482723895),(723,108203325476538537428508710),(727,113811467157550),(728,1080943079433035808),(731,1085466478256726062),(734,1085496718316118062),(736,71031291678273249297186862),(737,277331515939561726010775109666),(738,76170997447703980284264494),(739,14315231909132372639788),(741,9335137998015014060238),(742,842267148361449518),(743,68723436552224),(744,752164366870962246),(745,581897712522198538265344163886),(746,1085495067505139758),(747,1139532211961094177),(748,1080994218401956012),(749,1135037413930541228),(750,157240564908063),(752,932331994753646625),(754,47832447049754),(755,98968060395688),(756,1657386792527921200),(757,1657386792527724592),(758,12322934006825852985361),(760,981871589849776161),(761,56630687948874),(763,12483543095),(766,139102717722657),(767,139104396075123),(768,396364601467789343),(769,19084314183521447659649028018825292853603703623145974487384098),(770,139104396075165),(773,70730646931578211273465906),(776,16443400306),(777,130307833176253),(778,1139543212715114672),(779,15235440754),(780,15235178610),(781,14161436786),(782,124808731189362),(783,1085454381278830623),(790,716138319033278510),(791,12685025312),(796,1139530562760556560),(797,13893025949),(798,10551929453568162258970),(799,1499250),(800,842271545871089778),(801,1693419988130267224),(805,126458199982195),(807,1711436585663037500),(809,1711436585662906428),(813,856689267750810177992959418397),(814,711652312128872478),(815,1103499570611110003),(816,15436898419),(817,134704738500723),(819,981871590655082529),(827,4612231017211802509372),(828,563016481593196636),(829,424),(832,139104395829363),(833,11806479219253095694365),(834,819734304602423328),(835,8633639239678524358716),(836,11289668611578869784594),(837,1135039057962623004),(839,13892722781),(841,15089887040847405711394),(842,3449143),(844,3514655),(845,3547451),(848,13577348635934797389871),(850,10402136095),(851,15503638614),(853,4243233072696968011855),(855,8634112156672665083962),(856,15502589985),(857,1288059732145463303),(859,486447589735653418),(860,1062978720112394355),(861,91277847448039477437923375),(864,3350817),(865,6126015639875505131857889691000838),(866,14794739135668052885538),(868,3186983),(869,3186987),(870,76169927203229649147912224),(871,579425459663894030720105799722),(873,76171182126821593695338529),(874,1139542662825287794),(876,270242369075757088),(877,131953610137712),(878,837769589873180703),(879,56628540203050),(882,3186995),(885,121508719665298),(887,3547447),(888,57493857411620293063866376159171895322),(889,359),(890,32989308665882),(892,14020088512500852293692),(893,711649014735487006),(895,76169041795563252697882684),(896,16174522521),(898,3547457),(899,47834259308566),(900,1139531664017686696),(901,3318099),(902,3813592144724068066631780022540319535101304838),(903,1035908187906162790),(904,91282533493014992108519471),(905,126456051998822),(906,85771571093537),(907,886421289931254411266049720399),(908,32989308600346),(911,20106601902539206704227403723859705862),(912,3514703),(913,16980312221),(914,579422437386274564424498511987),(915,14698545309),(916,1761394),(917,16980312209),(920,3514711),(921,8855491084563197567006),(922,12483493946),(923,3514715),(926,1080944184179867760),(927,1058466323049701515),(928,702641815480746012),(929,80273610948728),(932,856725234659007280464064102416),(933,927828394858102817),(934,3449191),(935,3481959),(936,981850696645730379),(937,1053922586415644778),(941,3481963),(942,16980517080),(945,986407629835854027),(947,986405980031524979),(949,508963937799495697),(951,986399381619105906),(952,14832853192),(953,6198795141982702403718),(954,3449203),(955,8080637785666051260531),(958,62126433886240),(962,13825671246),(964,129207314784410),(965,842273747041992855),(966,14228791441),(967,8634008574435555270803),(969,563016481593065532),(972,8855504630003004965036),(974,1058466323318284403),(975,100066162319390),(976,1085494517682487497),(977,4243215057748501389391),(978,1139540462862540915),(979,16980517071),(991,132505916866772),(995,684626311486234648),(1001,684627416971264024),(1002,120410617364619),(1006,716158662817661048),(1024,1053921485226065969),(1035,1135037413930401981),(1036,1139539912904876147),(1039,517972787932479526),(1048,14429650968),(1051,139104597270589),(1052,121510599155912),(1054,819735405792378934),(1056,837749804301860922),(1058,927821796849270862),(1062,981864992377716826),(1064,896306371617738378730550288463),(1066,3948067152569081397327),(1072,9335137989766931775669),(1074,118210050646062),(1076,1135006073687965820),(1077,842273747646120104),(1078,9297807598024261525520),(1080,1085484072120484009),(1081,56628540211247),(1083,1657386792259280913),(1084,13577348635934461648913),(1085,711654508266266652),(1087,9298239943588489093232),(1088,139102919008371),(1090,8634058128876541436056),(1094,1504323236316962890),(1097,14765203601),(1101,4612167953620597448730),(1105,12215091228),(1108,10537345169),(1115,86871620132894),(1118,65893098771575330949005467),(1120,131953543487632),(1122,916151799441142539984130727986),(1123,9335115471219240435867),(1127,98967590625448),(1140,1080947483117223969),(1143,7505070978808051422927532427984912),(1148,684626315781218328),(1154,132505379938449),(1156,65893357062023359596052636),(1158,940939013525403961419945697309),(1160,1139543212648005808),(1162,9298240006262598221958),(1165,626463251778889872488496848920),(1169,1892466),(1175,1139540460714754163),(1176,16980517083),(1178,139102919286943),(1181,196819561537571),(1183,4612231017761558331496),(1185,68722698223645),(1186,14496800913),(1188,3449209),(1190,9334894774494520754291),(1191,13872496542763753201752),(1193,76473413581726354863652979),(1194,927828394321231905),(1195,8080516178031825715357),(1198,14430109900),(1199,12765664863547799822362),(1201,517973337956999210),(1202,544999334170386520),(1203,7969898747490334834823),(1204,14698127514),(1205,886401642377635721902182555727),(1208,85769960529979),(1209,70730646877534465519370282),(1210,114857250986236469561704508),(1211,11585073224685896048666),(1212,1360145915297792047),(1213,517946946456313882),(1214,129758144053387),(1216,1139543212648169641),(1217,960738189015586722443776229393),(1219,1139543212648317130),(1220,71031291804385585078034547),(1221,13960290457),(1222,16175005903),(1223,1139513522008596634),(1226,963850593868234838),(1229,1053957225595887754),(1230,3481935),(1232,2951834876849242365994),(1233,37783396492986987569217565),(1235,707150362641645626),(1237,1085497816217395398),(1238,1134987379708313724),(1239,6862904954082770862138),(1241,14698373277),(1245,463919145969901590),(1248,950359589014364275),(1249,3481903),(1250,824246153117777944),(1252,1067473522573025395),(1253,1058466323519627468),(1254,916151799441246122774821748752),(1256,916151799441309173169604935710),(1257,846820507706404471567714803734),(1258,14698094737),(1260,299616249482075199291347124249),(1261,1085488470704095408),(1262,1085488470905446604),(1263,3547439),(1264,810742502202212376),(1265,2147737622),(1266,14362787926),(1267,16174915741),(1268,3416445),(1270,851280397144834163),(1272,102815008759955),(1273,842260551895662682),(1274,8043627195683057156252),(1278,8154402232965622792246),(1280,563012079787966481),(1283,413),(1284,50583642456090),(1285,886437612163939256875883356190),(1289,1139531114261725298),(1291,138550948626493),(1292,1035930179346415677),(1294,6936818044912748806259),(1295,1135035759427665981),(1296,37480722140563735369343010),(1297,13208413754460270542886),(1299,111229809129352856005836879),(1300,8633787858466026315806),(1302,116560246309013),(1305,9335106470617928040655),(1306,3481969),(1308,113259899199566),(1309,111230030769542853118722102),(1310,13356005721448724906026),(1311,8634062630277010899082),(1312,8486484158686758821927),(1313,1080963970153963552),(1314,1135020363647705166),(1316,1135037413930401964),(1321,837712415536955408),(1322,8634112154473641828406),(1323,1134993975368638494),(1324,3416435),(1325,70730241089747271422206090),(1326,132506990542897),(1327,1360145915297783846),(1328,842273747041992818),(1329,15704342583),(1331,7505070978810781734718419558088734),(1333,13651153631026661179442),(1334,1053941280395296874),(1335,1245239),(1336,16980189341),(1337,1491096),(1339,1630431714076123171),(1340,86871888822305),(1341,13825917006),(1342,1103481976277581939),(1343,11806735941475158581280),(1345,129207784136843),(1346,15772434571),(1347,1139543212648317098),(1348,118761551241366),(1350,1859767),(1351,986406529451647123),(1352,116009148301459),(1353,50029926801437),(1355,7018293144695921463842028973703194),(1356,2028456387322359838346022978994186),(1357,3416427),(1359,2080587798),(1360,481918149437308975),(1361,1085497268072218825),(1362,8486322008206566809616),(1364,9298244509318174343337),(1365,132505916866767),(1368,1058466323049865370),(1369,7505070978810781986970028349177906),(1370,247605539200129040543652315146),(1372,131951059410991),(1373,76472675612894111827583091),(1375,58830449360938),(1376,14631444683),(1379,911196410293036462894704099358),(1380,911200040096166688525549699102),(1381,927827290380279867),(1382,76471457997162163891142791),(1384,7600878261331420241946),(1387,6899902032168378056819),(1388,12683968544),(1391,132505044336838),(1395,16107044919),(1396,16107618416),(1397,1769677),(1398,14362976408),(1399,1022419930287661190),(1400,7600900817820719300686),(1402,63779392602162),(1403,1802441),(1405,32438747373585),(1408,508963388580814865),(1410,927840490828922958),(1412,139104597270716),(1413,47832447057951),(1416,8634112174271494750287),(1419,86871888756769),(1420,8634067138824709456076),(1422,13356005721448725102666),(1424,9298244509318241820880),(1427,8634058098081557733406),(1428,50031738830877),(1429,1657386792527716369),(1432,481918149437284378),(1434,3948067150369521066031),(1436,13490135185),(1437,1657386792527724591),(1441,1802321),(1442,8486466158589753508040),(1444,15906570445),(1445,13208413754460270772294),(1447,8671005660219488985293),(1448,416),(1449,1135007165749575709),(1451,14765719633),(1452,70730646787462470421659686),(1453,108203325485551235583762470),(1454,1745104),(1455,7464223873909382567507512227364898),(1461,9298001285247925452954),(1468,86441553801710807428620317),(1473,8634058125577939419334),(1474,9298244509318241714380),(1478,432),(1480,104576695564619044209549341),(1483,96768433111086),(1485,981886983818403975),(1490,2332724719933924086383570313297926),(1499,563012079788089376),(1502,26391433527334),(1503,16617195862012337906097615151594356742),(1507,534850549461060152197859377286),(1512,12765709898993713274909),(1519,1058448728715944075),(1520,846820508149126327687409426454),(1522,109412029912708484048838735),(1527,132506990485680),(1530,8486479672687237652682),(1531,981863889644036127),(1532,168229171781655),(1538,14351810109017361276934),(1543,10551929466762301792281),(1550,14315123789751940145186),(1551,129207784562827),(1554,1288077325875019807),(1557,4612167953620597465117),(1566,8634062628076712550547),(1571,100615985512595),(1573,13429788193594314203180),(1574,14905419600110645796898),(1575,986403780672577695),(1576,102816485294234),(1582,120960977551507),(1584,347),(1586,8670987648019868237962),(1594,1288079523354763293),(1597,1085481323207401670),(1600,12618036865013211848726),(1601,103366643671194),(1606,1135011021960085660),(1607,98416425255046),(1608,85769960300575),(1611,1135039063399309484),(1612,118210050646163),(1613,100953940049993600305070159),(1614,1058470171944542378),(1617,91282754872004460325232678),(1624,11806479189566281744401),(1625,104576326629737570555781146),(1629,963870386017198219),(1630,117657945710678),(1631,14630469687),(1633,1049465171377447046),(1635,1035947225669755014),(1636,129207784546474),(1637,1504258906229702735),(1640,102815008792726),(1641,1085496717980688557),(1642,14630977626),(1643,1504258906229694538),(1648,120407194804371),(1649,420),(1651,1058449279075737739),(1654,810742502202261534),(1657,986399381686542483),(1668,9335151511563211866284),(1670,846820507706706249576388157522),(1675,10201726992),(1677,1135028616763613340),(1678,138553096478876),(1688,1135039612953878729),(1689,175925887369248),(1700,16980246685),(1704,5608467799828595417175),(1707,9298212975317508284491),(1711,16174882969),(1721,1080994218401956011),(1725,13208386729564038815782),(1727,76171219020333934464827560),(1730,9298194954321929101383),(1733,100615985537171),(1735,100615985512601),(1737,114852565094406981922807837),(1741,98967590600824),(1744,1035945026109628550),(1746,8043492070650799120522),(1749,103366643605651),(1751,139104060399804),(1755,124806650757288),(1757,113260302065808),(1760,247606446115881703097323814922),(1761,819723859510845494),(1763,100065222074399),(1768,15235211379),(1769,9298194903193631940710),(1770,222109200908327),(1771,126454038732902),(1772,103367622207080622914215958),(1778,8486430102296889712670),(1780,1139513522210095258),(1782,711654509138894875),(1783,963870386016215063),(1785,1035926881885814886),(1786,1035927977906790439),(1787,1085495067438088337),(1788,428),(1789,1139535512979595432),(1792,43432857034774),(1798,1035914785915191329),(1801,12214992912),(1823,1035948325181448397),(1831,921139219441970303187357696050),(1838,103367400792108542871592982),(1842,100953940049995807582715983),(1844,12215107614),(1851,16175038609),(1853,132506722099376),(1856,12765664862997775466522),(1858,111829881547431942942285874),(1863,1053908291220725859),(1864,1010267275345448851108805279782),(1865,815237854485725320),(1867,6973711525362110013470),(1868,8855491110951476633678),(1869,1053969871657287846),(1871,1139540462795194525),(1872,1080962878159519856),(1874,9298244509318241558704),(1875,824252750724522122),(1877,108203104088588605979025455),(1878,1053944575439527979),(1882,981883686357368922),(1884,8855473096552094556231),(1886,9298240005716868702286),(1890,12281905238),(1894,120408805466259),(1897,842260551895662620),(1898,100617260548135),(1901,62126433763345),(1902,117661704454296),(1903,8855401038963962740880),(1908,886437612163975312065207517214),(1909,1139545411805708496),(1912,100953792367916138611220567),(1913,842273747645841542),(1914,8855121769051915493463),(1915,8486466127797655748697),(1922,684627416971264121),(1925,12483747926),(1926,6936818045460759527558),(1928,842273746773549203),(1932,842260551895662712),(1933,716152614832619640),(1934,12766061192959392145434),(1935,91282533141757310917795864),(1936,72846414743955678869184710),(1940,9335137990317962666160),(1944,109412029908202684592807978),(1945,63779392733266),(1947,927827290380050463),(1948,32438814507037),(1949,32438814482449),(1955,827016490278295077665666449487),(1956,824256599686324359),(1957,1540350375411367958),(1960,1080950781651591198),(1961,16912449591),(1962,12618036865563303231567),(1963,132505111077017),(1965,10604445726),(1968,9334903784441547784225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e741ea89cb030d 0x1cac53f41878c8a 0x1a04408855b0656 0xbc429d893304b2) (w 0xb642d28a070dfa 0x736086801b003a 0x38e07181d705c1 0x22943fd81671169)) (q (w 0x1c0416e87910e6e 0xbcc5038df9060e 0x7344598051021a 0xc1c38084ea84b3) (w 0x38c53782f10616 0x43400d8b8d0dde 0x96414f81cd00a2 0x17a200dc01d1246))) (q (q (w 0x1b3446a401d84ea 0x436389891c81c7 0x3fe08d814501fd 0x37020e6c01b0911) (w 0x9ec55a42598672 0xfc12c83c905d6 0x73445a81c9163a 0x1abc45688af05da)) (q (w 0x2d4454d88a71156 0x32c48c42cf8036 0x20c461289e48197 0x10c416c82ef0f9e) (w 0x285c3424305971a 0xc2e16c811113aa 0xc1219cc03114ad 0x1f40e68ae70616)))) (q (q (q (w 0xb6429e810c860b 0x20d4196832e8617 0xc2c19c860886ab 0x6c67187750266) (w 0xc2e0e682cf053e 0x10c648f8a010f81 0x6c22ac2d90281 0x11240388a3e8a77)) (q (w 0x4cc218853d0c1a 0xc1418580ff00d6 0x7346718775053e 0xb6457482cf0036) (w 0xc403e881c81ff 0x178c56c86728267 0x404292840b09de 0x11e422b862103e2))) (q (q (w 0x1cdc390860d0c12 0x16d467187751bf2 0xf0c2cf85b90b76 0x13ca0e6cb511536) (w 0x149426d840b08ee 0xa6455a86930202 0xf0c2cf85bb039a 0x1c8409988a11e62)) (q (w 0x2d4454d8df90e6e 0x1abc45588a7107e 0xbb407f88a5115a 0x1eda099c01b115e) (w 0x228415082591db6 0x72458e8851007e 0x22941768133116a 0x22ac35788ad115e))))) (q (q (q (q (w 0x6c5a88a9b114e 0x1f42fb403f81fe 0x73600d8a628267 0x3de39580f703a1) (w 0x1b143bd82f11c9d 0x1dd429e82ed0122 0xca4193829f19c6 0x212c798884283a3)) (q (w 0x3144bd41f18356 0x6c5c6869b05e2 0x7c40e880c5853e 0x2d4454d82d9021a) (w 0xfc0998655039a 0x14ec2fb818301fe 0x3fe23582f2807f 0xa7c03e803114cd))) (q (q (w 0x1dd4244805101fe 0x2d6207fc01b19c6 0x22841bf8e8505be 0x22ac45688a5057e) (w 0x1084477410d8036 0x11bc533806b1936 0x1d346fc87210062 0x338c3ba802900a2)) (q (w 0xa7c559829f0036 0x12241e680ff021a 0x6c671877505b2 0x115401f80510052) (w 0x2c043e1403f8036 0x128207fc8d3122e 0x2e344ef88ab03b2 0x1aea086c03f0036)))) (q (q (q (w 0x4ce14f8aa106a6 0x16d409c8e9f1481 0x9745af81b903ae 0x1c4c50c827505da) (w 0xc9c19481331232 0xc3c55081a9064a 0xa7c04881cd042e 0x281c3b282d9021a)) (q (w 0x338c3ba8b8d13be 0x85c2364139807e 0x85c099815e8307 0x4e408681cd053e) (w 0xfe5c689df007e 0x39a419584131021 0xb640ba80c514de 0x21dc3d5410d85e2))) (q (q (w 0xfc08685a48267 0x4e61788742807f 0x25e20afc1ab0351 0x2e344ef817584ea) (w 0xfc16c82a915ce 0x102a01fc5a50036 0x40c59584210b36 0x1cf41af87408353)) (q (w 0xdd467080710022 0x1d0a0e6c0770216 0xbc4201819f833e 0x1c8c6a4851b0aae) (w 0xc4734807700e2 0x25c434241d185b2 0xdd457482d905e2 0x29cc16c85a503a2)))))) (q (q (q (q (q (w 0x74600d845505b2 0x277c1ba8103084d 0xaa410b8a73171a 0x6c0e885a505b2) (w 0x50600d82d90282 0x7461ba805906d1 0xc342018177033d 0x146c6a480710462)) (q (w 0x68c405419f80ee 0x21543dc41d78f86 0x215440441f18f82 0x1440f881a30ffe) (w 0x966240853683e3 0x75c0f884171316 0x1d940e6819f0ab2 0x3b7a0e6c923140e))) (q (q (w 0xa66014843f14e2 0x74414c81cd15d1 0xfc03e86d50b4a 0xb642fb81410036) (w 0x1f2c0d287ee839b 0x7360e6853a83a3 0x12fa15fc3790425 0xabc11842cf85b2)) (q (w 0x298a157c51b1a92 0x2e344ef85a502ea 0x20320bac1cd0036 0xdd402c87e90342) (w 0x16455c83dc80b3 0xfc00d86d502ea 0x11540e681410b4a 0x10e42ab403f8036)))) (q (q (q (w 0x133202cc75d074a 0x2494431891d0a7a 0x177c062832905e2 0x2443a680310caa) (w 0x169414f8ce30eea 0x1694086803f0036 0x1c8c06a8f4a818b 0x16453740d58e02)) (q (w 0x3544088f3904da 0xbc448e88d906fe 0x27946fc87310b4a 0x17dc491807d0e52) (w 0x16601f82d9018a 0x20cc04d87010cb9 0x7c420b8258821b 0xdd42ac8d5f03ae))) (q (q (w 0xfc498801b06d2 0x23641bf80d48283 0x1cc40a082f1123a 0x434491807d1bf2) (w 0xc4062805900a2 0x146c73b4059807e 0x3560c18922818b 0x277c4598df514bd)) (q (w 0x6c02c8925171a 0xb3c53f410d85b2 0x1bf42a988110656 0x16417888b3140e) (w 0x1f620a0c03f05b2 0x1c0473b8175838a 0x68c09b41838a36 0x19540c187fb0342))))) (q (q (q (q (w 0x249406a810c8307 0x1640a0818305e2 0xc3202cc03f0036 0xafc0e840d580e2) (w 0x16602c8f52821b 0xc1c408890d11f5 0xb6415487ed0e02 0xbc4177803f0036)) (q (w 0x1a6c503879100b2 0x16946fc8737171a 0x111405c83a48037 0x1660f88558807f) (w 0x1f9a05cc701162d 0x2a20a0c7c3034a 0x206a0c1c63f0036 0x716018801b0c8e))) (q (q (w 0x73649388010b9d 0x1b720e8c01b0d61 0x7c600d81710036 0xcbc2e78f3b0695) (w 0xa847a887af06aa 0x2e3450387050eca 0x18fc0188833103a 0x143a0f8c07d03e2)) (q (w 0x20d44a784f1096a 0x13546f681770672 0xf5441284511d02 0x20544198051077e) (w 0x1e443c18765104e 0x1cdc018882b140e 0xa8407d42599bf2 0x5c207dc07d03e2)))) (q (q (q (w 0x1fc20b8c01b0062 0x25c1958f5b0222 0x1f4018881d0542 0x3d440bb8ac883e3) (w 0xa7e4178579162e 0x20ac50387650542 0x7c403e80311066 0x191c0b840fb81f6)) (q (w 0x7c63d380fb81f6 0xcb43c984ef025d 0x207421981f1106a 0x1f407d80311066) (w 0xf92097c1710c7e 0x263429b8389098e 0x3ec03e8433007e 0x290a07dc031025e))) (q (q (w 0x227444a8bb70592 0x20ec44880951132 0x166407d801b110e 0x2edc164877c825f) (w 0x207440a88271056 0x5c6018882f1066 0x1f9205fcbb7017d 0x13405b86a11b1e)) (q (w 0xba42d681b50b6a 0x73c33082fb138a 0x277c12f820d04c2 0x7c604c844a816f) (w 0x243c48e8743042a 0xb1c11d80b71166 0x2ae42d8826104be 0x277c03c806d00e6))))))) (q (q (q (q (q (q (w 0x5c45038b8d0eca 0x18fc07d8599025e 0x96435c40b7825e 0x16d431f8031103a) (w 0x20cc41582750752 0x281c3b28031105e 0x5c609780fb016e 0x27144268dd90e85)) (q (w 0x96606680fd01f2 0x1c3c0b181771229 0x3c741ed42bf8e7a 0x19840288d8b0ab2) (w 0xb2415f87428593 0x1b403c81910236 0x144330836504b2 0x1d946fc87370e62))) (q (q (w 0x1cc09780fb140e 0x4bc31f80b702e2 0x2edc246889e816f 0x6c44380951132) (w 0x35243f8412f81f6 0x36c00a8f39082e 0x20cc40e882b04ea 0x3ec00ac031105e)) (q (w 0x248405f891681b7 0x281c3b28903115a 0x2fe5c689df02be 0x229c45581f11081) (w 0xb1c11d89790432 0x97c75685b1017e 0x1b40398ca31572 0x2e344ef80db016e)))) (q (q (q (w 0x3b5412e40bf81f6 0x36c03c80be82e3 0x36e036850a817f 0x2b240bb846b14f1) (w 0x20cc41582750af2 0x5de5038765105e 0x1cc0eb8d8b0ea5 0x26bc26141f180da)) (q (w 0x68c6c587fa84b3 0x1cc06d87b71082 0x2e344ef81f100da 0x2dc09780bf02ee) (w 0x5dc03c80fb0062 0xc407d80b7017e 0x2fe3808f5a816f 0xf2c3d740db8062))) (q (q (w 0xbec69987cf04e6 0x3ec06d87f10656 0x281c37e881d1066 0x112a06dc0b70062) (w 0x26412f8261042a 0x20f413983270652 0x1b403987b514fe 0x281c5c686fd13be)) (q (w 0x2254448888701b6 0x36c03c80fb0036 0x9cc09f8734825f 0x3ec20387a714a6) (w 0x3c1209fc0b70062 0xffc0bbc7011b16 0x4bc05b80730f4e 0x32c449941f181b6))))) (q (q (q (q (w 0x1b43d381f10f92 0x3ec50386fd027e 0x285a09fc0db016e 0x9cc39a83c908d6) (w 0x22cc0398a5302ee 0x36c05b8031080e 0x1f22097c12f01f6 0x331a0bbcead0206)) (q (w 0xc1c4c68f210982 0x10cc0bb82fb1e3e 0x2e344ef812f00da 0x3ec09f80db016e) (w 0x4fe3318eea825f 0x36e097807901b5 0x26345a785571eb5 0xa405b80310866))) (q (q (w 0x3c143a1412f81b6 0x155c1ff8d8b03e3 0x10cc4c687a7169e 0x2dc097807300f2) (w 0x6c06d80950052 0x2fd41a68838825f 0x10cc4c687a70a6e 0x2dc06d8029025e)) (q (w 0xe242818a78816f 0x10cc1d340db88d6 0xcac3be88991e72 0x6c44380a30ff2) (w 0x3ee05b864701f6 0x3ea097c3a70791 0x2de00d80b70d62 0x28c3fc832b0ef9)))) (q (q (q (w 0xafe01383b281f7 0x26b2163c3250db1 0x17c6c582c9976e 0xb26164873c859f) (w 0x6c44380fb1131 0x1be4395889e81f7 0x1e44277832b1476 0x120c3fc85790eca)) (q (w 0x39444a889d140e 0x6c44388990146 0x1e6462e42df816e 0x17cc11283bf0b56) (w 0x8960e7826d172e 0xbbe2e781150791 0xdf4774879d044a 0x2424d86fb0c92))) (q (q (w 0x205441986610b32 0x1d944178821104e 0xc440e882b140e 0x2dc16f867b0e9e) (w 0x20b44b58f0a844b 0x20ac4198821044a 0x19ec3a78031105e 0x2742112c0b705be)) (q (w 0x165c38f83750546 0x3ba4165801706fe 0x2094324849306fa 0x29644138815044a) (w 0x1cc433d874f16a2 0x21dc3d782df1bf2 0x1d9441088330af2 0x2dc40e882b140e)))))) (q (q (q (q (q (w 0x1cd2112c031105e 0x22cc07588b51102 0x15e417d81328547 0xbce79d88108267) (w 0x1e12182c62d0f92 0x23e2099c23d0266 0x49c50b83c905f6 0x8f40998dd68617)) (q (w 0x1e7408583050616 0x19241518a070eca 0x4ce05b822505be 0x291446d8e99127d) (w 0x19ec3a7857912d6 0x1f245008932847b 0x122421881cd047a 0xdf405b82a30266))) (q (q (w 0x89403582df0c92 0x73632482de8267 0x228445588790f6d 0xbba11ec0b71166) (w 0x1d3c2bc893b146a 0x26400842ef8cf6 0x288c00b871f00e2 0x1ef41bf8e5d0f46)) (q (w 0x2417782810f72 0x24ec6fc87310b32 0xbbe33d874f0af2 0x2d2c123838504d5) (w 0x14f45ad83a90792 0x1ee4469828105f2 0x24ec51a80b70036 0x91e33d874f0af2)))) (q (q (q (w 0xbbc123896b144d 0x1d3c51a80b70af2 0x1ac05b847b0cf6 0x286406a87e4848f) (w 0x1f0414083c905f6 0x1ac11e8247123a 0x274a06ac67b146a 0x2f820c6c8cb031a)) (q (w 0x6341bf81251dee 0x164c06a4125894a 0x338c3ba81cd06fa 0x35611282df0266) (w 0x15c0ab80090e79 0x113c03b873c8267 0x230415d41cd80ae 0x73602b806b039a))) (q (q (w 0x3340788ef51375 0x248440f81cf039a 0x19241be8eb90266 0x2dc46a822505be) (w 0x4ce06a892b1232 0x7340f480710361 0x19241be8e5d019a 0x37e4398813311ee)) (q (w 0x35402b88d51232 0x35605b82df044a 0xa042e7848911b5 0x7fa099c0b70f72) (w 0x2bdc29b8d8f06e2 0x51628381450462 0x2dc3dc8acb1db5 0xdf40908ad0839b))))) (q (q (q (q (w 0x206c05187290ff2 0x18fc05b801b110e 0x4ac449412181aa 0x7fe7ad812b9672) (w 0x35606a81830241 0x5406a412181f6 0x60e1ba8f04802b 0x1943a188410592)) (q (w 0x48400a8ecd00be 0x1924090422581aa 0x38c1a58132848f 0x1d9455c85cf11b2) (w 0x3542d8832b140e 0xfca099c2a3016e 0x514408826b92d6 0xd2c38842c9816e))) (q (q (w 0x4cc164891d0862 0x281c3b285cf0242 0xdf433d874f1386 0x2ae42d8832b048e) (w 0x4ce00a82a301aa 0x16c40998145018d 0x48400a80b7044a 0x31e090863f01aa)) (q (w 0x2edc195834b00a5 0x228446c80e31596 0xc9405b867b146a 0x4da071c0d50efa) (w 0x3ae45980eb05f6 0x17c16781830e85 0x2862099c0651b16 0xcac099881104d6)))) (q (q (q (w 0xdf407180eb176e 0x354090877d0c92 0x1d3c51a8015010a 0x17c39e40858cf6) (w 0x194042805701c7 0x56090863f002a 0x28d4218816d0229 0xcdc38840858cf6)) (q (w 0x146c6a4834b0462 0x2ae451a84bb010a 0x2dc33d89c302be 0xdf43be832b176e) (w 0x21606a81210c92 0xfcc0e685ed1005 0x3bc404287ad1432 0x2edc195864906fa))) (q (q (w 0x1df451a899d047a 0x48406a80b70cf6 0xaba042c1210c7e 0x24b451a83f3064a) (w 0x19ec2d88f3b0b32 0x24ac3e283dd0b9e 0x2ae404288af1232 0x31c06a80b7002a)) (q (w 0x6c40d8647002b 0xcac1db40858062 0x221c44c80a30ff2 0x5404286470036) (w 0x5600a864701f6 0x2163db81a91159 0x2282063c1fd0f5d 0x7fa042c0b7010a)))))))) (q (q (q (q (q (q (q (w 0x6c18c40d58062 0x3543b2817881d7 0x15e405b8821140e 0x35601888331056) (w 0x52063c0c71041 0x63206ac0d503a2 0x1cac24484b117c2 0x1ac06a40fb80a2)) (q (w 0x16d420b8b3a80d7 0xdd42eb87a50a6e 0xf4c63241158e56 0x363c022825f041a) (w 0x245476683de8243 0x2dc5768a8507b6 0x6c00a80950052 0x28d44e181150242))) (q (q (w 0x19405b86610cf6 0x9d400d8015012a 0x25431f806b01aa 0x96208ac01b002a) (w 0x105c0c884250a3e 0x175c07d8537019a 0x28d45c6806506ea 0x2dc6fc87310cf6)) (q (w 0x2641b940fb802a 0x76c17b820f042a 0x128412f875303a6 0x147c0228917124a) (w 0x6c00a80951b1e 0xbec3f3412182be 0x48428f89250267 0x270c25d80fb0da6)))) (q (q (q (w 0x19433d8b8d146a 0x1ac06a8275002a 0x6c04a863f022a 0xb7414c406b802a) (w 0x1c641068c6481f7 0x363c093811b00e2 0x45607d810d065a 0x10fc6c580711229)) (q (w 0x28d411e80fb022a 0x1ac05b86610cf6 0x5404a80d500ee 0x6c04a863f0036) (w 0xcc5a140fb802a 0xa640cf81d700b2 0xce33d8a350912 0x3fc33b87dd03d5))) (q (q (w 0x1d0a02cc0511b1e 0x10fc33b8d8b00e2 0x43419680590282 0x19ec51a823d0066) (w 0x5404a8077016e 0x25407d863f0036 0x1ac00a80d50036 0x332427082308067)) (q (w 0x97c1068c6507b6 0x25405b8d8f008a 0x16655c801b002a 0x1eac3ed85790ed5) (w 0x3bc402c82fb0fca 0x198433d89c3133a 0x1ac00a80b700a2 0x5407580d50066))))) (q (q (q (q (w 0x21428f80fe80b3 0x2e3451a89c3133a 0x5405b80510cf6 0x1ac01980591572) (w 0x6c00a80950c8e 0x15c03280e28067 0xaea02cc031105e 0x1cf4011801f1d26)) (q (w 0x363c0d18045101a 0x16447487c501e2 0x254018882f00ae 0x56019801b002a) (w 0xce0188f5b0e02 0xb0c416849d1e15 0x1d3c4158821103a 0x260c36482f90cf6))) (q (q (w 0x6c40d81d50f5e 0x1bf44138833002a 0x2dc7ad8815140e 0xfe202bc6610062) (w 0x13f427d85c3056e 0x20d419c81690c9e 0x27a441585df00ae 0x252433d874f16a2)) (q (w 0x1ebc13c869319c6 0xf2400a8f5b03aa 0xbe4413881505ee 0xc4419881d0656) (w 0xc400d881b0c7e 0x206c01987f10c8e 0x1eba02bc01b0062 0x541e4827303aa)))) (q (q (q (w 0x3d6c018881d0656 0xc402b80330fe2 0xc411b80148067 0xb2c31f40578066) (w 0x29e42cb8e770a0e 0x206c00a80570712 0xcc01480510036 0xc60e280b70062)) (q (w 0x2882019c2950e2d 0x2bec405405785ee 0x2bec3ff40598f86 0xcc184406b8f72) (w 0x1f043d6853d0656 0x16410b806b0206 0x1d3c5c6869b13be 0x4ba019c0b70cf6))) (q (q (w 0x11144988727142e 0x17c0f8406b802a 0x19400a87011b16 0x1aac09940858062) (w 0x3dc2ff837506fa 0x35600a8e7709de 0x35450b86f91169 0x13bc05b88a1114a)) (q (w 0x246a06ac0151cee 0x177c05b837505f6 0x1e4406a84450a72 0xf2206ac015140e) (w 0x148450b840514ba 0x1ac0428b5d01aa 0x111429c80e51cee 0xdf206ac01b002a)))))) (q (q (q (q (q (w 0x20444af808701ee 0x35445988fb09d6 0x1e4434d8737010a 0x13bc5038b8d1bf2) (w 0x111429c80e500d6 0x1ae00a8e770036 0x2c62042c10b0061 0x5405b805b0a1a)) (q (w 0x3d54328856681ab 0x1e143f2837f0a7a 0xdf4099844905f6 0x191c324805b01aa) (w 0x29cc08580b70a0a 0x1d3c0188015060e 0x3566fc87310cf6 0x193c27e849d0b85))) (q (q (w 0x9e431181690d92 0x1eac3f7837d1306 0x1f843f287d10fb6 0xbec39a816b0c92) (w 0xf2432382f705f2 0x1e443a780d5142e 0x6c503867b0dfa 0x42c03585df016e)) (q (w 0xc400a830714e6 0xf2417d87c681c7 0x21403580d5142e 0x35600a830701c6) (w 0xfdc49285d10469 0x16e48e801500b6 0x1c5c301841b1995 0x87c3a1829501f2)))) (q (q (q (w 0x177c2cc800902ae 0x2364431890f002a 0x22cc5038791016e 0x1d3c4ce8b8d0d36) (w 0x332a071c37d0cf6 0x249429e81f7083e 0x1d5402d893301c6 0x2474349837d06fe)) (q (w 0x9f413c82f50c92 0x191c4ce874f04da 0x243c2ef867b1e76 0x1f2405b88d910c6) (w 0x204419587ed00d6 0x541838a730216 0x16e06a88b30062 0x16c042827305e5))) (q (q (w 0x1ac06a88b30f92 0x364c4fe853880b7 0x281c3fc85350f22 0x28c44e80e5111e) (w 0x542ef801b110e 0x1c3c6a887a281ab 0x1c41be884d108a 0x1c041258d8b00ee)) (q (w 0x16c0188015016e 0x15542628a8881c7 0x1cd2075c0f1074a 0x9b417d80eb06ba) (w 0x2dc2e58a170792 0x38c3308b8d0d36 0x281c3c88df90e6e 0xc400a805b01aa))))) (q (q (q (q (w 0xa24055877281f7 0x3ae03880eb02c6 0xc40788d8f00ee 0x2dc51c40ff802a) (w 0x5ac32d87de821b 0x1cd4324837d05f6 0x3fc08680fb0266 0x38c6fc873700d6)) (q (w 0x354323805b01aa 0x107c27b40fb80b6 0x6e449281f3053a 0x21c11c81f90b96) (w 0x1cdc4bb8b291e76 0x13ac40887910d36 0x38c5038b8d1bf2 0x5406a8661123a))) (q (q (w 0x2364431890f1166 0x1f2402d88fb016e 0x354323806b01f6 0x32c43d540e380b6) (w 0x281c37e82fb0a7e 0x352420b8b1081f7 0x28e439a80fb0c0a 0x1ac00a80b70e02)) (q (w 0x16c07180d50c92 0x1eb424287ca81f7 0x9cc3db87bd10da 0x22b207fca170792) (w 0x228445288ab0602 0x40c3d5410d816e 0xbec019821701e2 0x3fc060810d00b2)))) (q (q (q (w 0x1984324837d01f6 0x354071806b002a 0x16c5c689df0062 0xce02d80d50c8e) (w 0x277c499860502ed 0x22cc00a8b8d0b9e 0xcc03587c904e6 0x1f2413982f301c6)) (q (w 0x1ac07180331166 0x1c040d287d28067 0x546c58071086a 0xc400d809500ee) (w 0x1d040d1843480b3 0x16e03b80711d9a 0x10fc07880eb1b1d 0x1dc02c805b007e))) (q (q (w 0xcc04a8031002a 0x17c78240598036 0xcc04a80311b16 0x16e00a87010036) (w 0x12945f0837f1ded 0x16c041406b831a 0x1ac0668191008a 0x1640428df90e62)) (q (w 0xa402880150e02 0x16e0188033016e 0x5044bc83571661 0xf6c02d806502ea) (w 0x644022811b07be 0x1cc44ef806b019a 0x1443308df9171a 0x1c0401880b70052))))))) (q (q (q (q (q (q (w 0xcc042801513ce 0xcc04a864700b2 0x19478d405b8036 0x16c3f681a50f92) (w 0x25400a8d8b0e02 0x16e018801b0066 0x285c28e879311f9 0x20c73b837509de)) (q (w 0xc1c6c7811b008a 0x1440188015016e 0x16400d8033012a 0x17c4d6405980b6) (w 0x285c68e87931d9a 0x111427785d71dba 0x6c04a80291cee 0xc402c843f002a))) (q (q (w 0x10fa02cc05b0066 0x1940c88b9b060e 0x6c04a801501fa 0xc1c04340318062) (w 0x1e4439b869b0fda 0x281c6fc8b8d0342 0xc402c817d1022 0xc600a803300b6)) (q (w 0x247c4938d85103d 0x541838a728067 0x29c640837c802b 0xbdc1538729013e) (w 0x1bd4398823903f2 0x2ca40968df90792 0x1fe41958015111e 0x222c44e88950146)))) (q (q (q (w 0x2dc00d88871122 0xc431f40158062 0xc640188923002a 0xbfc00ac0310036) (w 0xb3403d81b68037 0x5403a83d50ede 0x541ea82cd0cc2 0x24740e489328063)) (q (w 0x16e014864a80b3 0x28fa02cc0591255 0x314419183e91382 0x72441a406b802a) (w 0x21e29e891e810b 0x5205bc2ab0029 0xd0c00a40c1855a 0x38e1a0801481ab))) (q (q (w 0x52075c2270029 0x8ac00a40fb845e 0x436320801481ff 0x5208ac15d0029) (w 0x53c00a412182b6 0x4b60ac8014824f 0x52097c1550029 0xc4c00a4133862e)) (q (w 0x5060a58014826f 0x520a1c1430029 0x51c00a414582a2 0x52e18d8014828f) (w 0x520a7c31f0029 0xc7400a41518642 0x5661a4801482ab 0x8820adc3230029))))) (q (q (q (q (w 0x6c152415d8036 0x5a6159801482c7 0x520b5c1730029 0xac400a416d8452) (w 0x5d6188801482e7 0x520bbc3470029 0xc5400a4179868a 0x6364f8801482fb)) (q (w 0x520cfc01b134d 0x1e3c00a41a193e6 0x6e61c98014834b 0x520e2c3e90029) (w 0x102400a41cd9906 0x74e211801483a3 0x520ebc01b17f1 0x21ac00a41f39932))) (q (q (w 0x7f639f801483ef 0x520ffccf30029 0x114c00a420f9bd2 0x85e22f8014842b) (w 0x5210fce970029 0x129c00a4221891e 0x89e7868014844b 0x52114c4b70029)) (q (w 0x3b4c00a422b9e32 0x8c65788014845f 0x5211acaef0029 0x2dac00a42378996) (w 0x8f626980148473 0x52123c4dd0029 0x242400a424b94c2 0x9ae50e801484b3)))) (q (q (q (w 0x5213cc4f50029 0x2f7c00a427d8a32 0xa8e29680148533 0x52152c5430029) (w 0x1e2c00a42a7987a 0xab64ab80148557 0x52157c5470029 0x24d400a42b18ad6)) (q (w 0xade2b880148567 0x52025c04b0029 0x10bc00a42bb8af6 0xb266d580148587) (w 0x52165c9890029 0x121c00a42cf99ce 0xbbe627801485bf 0x52179cdfb0029))) (q (q (w 0x2b5c00a42f58b42 0xb36166801485ff 0x52180ccd30029 0x3c4400a43058a92) (w 0xc2e4a680148613 0x52021c0430029 0x168c00a424f849e 0xc3e4d98014861b)) (q (w 0x52188c9f50029 0x170400a43139ec2 0xc5e00d8516862b 0x5214bc2970029) (w 0x23400a43198b8a 0x9fe13f8014811b 0x5201cc0390029 0x34400a431b98a2)))))) (q (q (q (q (q (w 0x6660cc801481a3 0x5218ec5cd0029 0x174c00a4285850a 0xb461688014863f) (w 0x52190c8650029 0x334400a408f811e 0xc9e19980148647 0x52194c3610029)) (q (w 0xb1400a432b9de6 0xcb61ce8014858b 0x52197ca8f0029 0x263c00a4333959a) (w 0xcde00d8688802b 0x1ed200dc01b0569 0x183215ac8991db6 0x35c04f80a114aa))) (q (q (w 0x434233830481af 0x28f44994305863a 0x19240464339924a 0xd0e32488228683) (w 0xf841448f2909d1 0x3fc06a850d119e 0x370c303434582da 0x39a21a3ca55113e)) (q (w 0x3a3c48e43498312 0xbce1798a868697 0x13b410284110ba9 0x56c05d85b7001e) (w 0xa1417f806b0636 0xd363178216850b 0x92c17a86610651 0xba217ac0ff0546)))) (q (q (q (w 0xd440df802103d2 0x44c0fb814b05e6 0xbd408a8121042e 0x85e07f847d055a) (w 0x35fc179c1e305d1 0xca6192814a85eb 0x2ba41aac2a10d09 0x254a1abc155064a)) (q (w 0xd7e0ba835d8182 0x1b6a1b0ca7d1a11 0x72444f43658dfe 0xc940a74369912a) (w 0x56c03d81b486e3 0x1d4449243798372 0x23521bec33911b2 0xe1648c88f71e62))) (q (q (w 0x23da1c9ca8303a5 0xe4c1cec8cb08de 0xad21d3c66108a2 0x74a15ac9e301c2) (w 0x8d20e9c393038a 0x25ca11acda50042 0x19840e943a99d7a 0x3c0bb821483a7)) (q (w 0x68444d884482ef 0x514097811b045e 0x38c0bc88ce842b 0x278c41a42ad855a) (w 0x33416483250f26 0x1dc41c584af01a2 0xb7c2c6876309de 0xc743258465065e))))) (q (q (q (q (w 0xbc1928354865f 0xa1417f831b04d6 0xbe03d8031065e 0xa1607f8a5b0639) (w 0x140464b828710e1 0xb7c00780810b1a 0x332415d82a508ca 0xa1403582ff0636)) (q (w 0xbc330864b038a 0x141455d84e880d7 0xe1c5358086850b 0xd941928155052a) (w 0xa1410682a900b2 0x338c3ba844908b6 0xbfc07f8335147e 0x1ac003802f038a))) (q (q (w 0x176c1338bee810f 0x12a404387bf0ee2 0x28fc22d828502d6 0xbfc0e280ff066a) (w 0xbe017806b000e 0xde42a2807b0609 0x126a035c0270062 0xb42043c1fd0c2e)) (q (w 0x16dc18c82970c3a 0xc540118b9704a2 0x9f418d8a13010e 0xc12043c0ff0546) (w 0xad473441fd82da 0x7f430d815a850b 0x1f5401780870a8a 0x7f40dc815b036a)))) (q (q (q (w 0x6e601780870a8a 0xa96274899b0a61 0x12c4010896714e5 0x27946fc87311a1a) (w 0x12c415287710dd6 0x5546fc87311a1a 0x1451f8449000e 0x1ac39489e5010e)) (q (w 0x28fc30d802f0372 0x1ac04381b9000a 0xf44325402f805e 0x39ea0dcc6690a62) (w 0x6e414b85b7040a 0x16cc15d831b1582 0x3fc0e982a304fa 0x5d44a942058cc2))) (q (q (w 0x8141af8356856b 0x120216fc16b005e 0x1a044ee8b830716 0x1ec18e43058866) (w 0x192c18282df062b 0x1a1216fc02f040a 0x5541928305897e 0x12b2197c0bd06be)) (q (w 0xdb422e8a73072e 0x83c467828910e2 0xc74197864b0d02 0x21c21aac20502d6) (w 0x233c2db84af1b42 0xd5406080bb191e 0xcbc340864b0a96 0x5b40b58205063a))))))))) (q (q (q (q (q (q (q (q (w 0x228c0ca84e4865f 0x19c7348e1301a2 0x6566fc8699002a 0x19b42da86cf0551) (w 0x1c0ca89ed14fa 0xbc10282df065e 0x2144164195841a 0x72447a40859056)) (q (w 0x1620e4c8f311fa 0x2f4154836905e2 0x8140ca820d063a 0xb7e03d8059805e) (w 0x330c52484ab1691 0x9a413381d10bf2 0xb7c2198f2100f6 0x6540b5802f040a))) (q (q (w 0xb7e7988dd283a3 0xc7402c803f1b75 0x72447b405983a2 0x1b3c16f83848393) (w 0x8341d481c90552 0xb7e102867b0eb6 0x20b44108f311049 0x3cc447e432f9056)) (q (w 0x29ec45183d91286 0x29cc1e482a90e02 0x8e21aac67b0eb6 0x70c06882b90396) (w 0xb7c1aa826d1afe 0x6540e88059000e 0xbc102820d02d6 0x65617880e480b3)))) (q (q (q (w 0x223c0518a930ff1 0xe43cf82f103a3 0xa1201cc02f00b2 0x8164f280598542) (w 0x1fe444f833d1a65 0x1ccc35b42df8146 0x20b441a8821104a 0x28c63a87f886ab)) (q (w 0x37e434c8c25111e 0x39a4394835793ca 0xde2017c039005e 0x56c30c830d150a) (w 0x227c5c8888a8073 0x223c05188970ff2 0x20ba1afc2f1061b 0x46c1a44085810a))) (q (q (w 0xbe6fc8699005e 0x39a21a4c3c706e5 0x22621b2c11b07de 0x227444b889f0cee) (w 0x14c428d827886d3 0x192c1e88ac10372 0x198415d85b3052e 0x10cc4ae864a8373)) (q (w 0x6e63308cc90372 0x80e1038203172d 0xb7a103c8c106a1 0x2b444f24279893e) (w 0x39a21b9c11b05bf 0x49c04d42df85be 0xbc014864b010e 0x3fc0dc81d2810f))))) (q (q (q (q (w 0x3fc01c41b9810e 0xe2201cc1b9010e 0x46c54f4087850e 0x43c04341b981c2) (w 0x38c0b781791b6e 0x2540dc8050810f 0xe601780391cd2 0x5fa0dcc05b005d)) (q (w 0x14bc442417f828e 0xa422183310222 0xe4035809b03a7 0x74a035c1b9005e) (w 0x6e4035809b024e 0x247a035c039005e 0x2e41c4437986f6 0x49c09e403f807e))) (q (q (w 0x56402983888173 0x12c41114053858a 0x371c02889451152 0x26c04a805101c2) (w 0x20cc021829e8447 0x19c18e429f9056 0x1d94111829e870b 0x1ac017803f140e)) (q (w 0x2082017c1b90072 0x245a01cc82b0276 0x7241d48e5d06f2 0x1dc038813880d7) (w 0xbc0548a73031a 0x2c144288868805f 0x3ad46f98a6d1d42 0x3a041e182e28153)))) (q (q (q (w 0xbcc12c41398a3a 0x52c0ac80d51b4a 0x346c5e3413b81fe 0x36940b085310156) (w 0x10cc08885570796 0x14a44ec89e082c3 0x46c071819f043e 0xfc324816107fe)) (q (w 0x95c09d829708fa 0x66419582250296 0x198415d8cc9045a 0xbc00480310c7e) (w 0x1984542403181fe 0x24151824b0656 0x366a09dc0ff005e 0x6ec48a80810306))) (q (q (w 0x48408a81bd037e 0x4ec018802f0012 0x58654683928013 0x4ec018802f0012) (w 0x2410b81608013 0x2601780310276 0x14142c6846105a9 0x4ee13482e88063)) (q (w 0xd04013832b02b6 0x3340c54161805e 0x834018808502c2 0x37e434c8e3f1ae6) (w 0xcac0ad831d0c92 0xbc31f8341004e 0x25a403441618012 0x35cc0188161010a)))))) (q (q (q (q (q (w 0x83418e86491c7e 0x24013832b02b6 0xc6017863f0682 0x6ec18482a11a2d) (w 0xa04215807503c6 0x38c0bc83c904da 0x8840258341064a 0xba20b0c02f0682)) (q (w 0x62e0c58183819a 0x1a640ba82a1012e 0xcaa0ccc3251bf2 0x78c0cc815b00ea) (w 0xc412780d504b2 0xbc1a0822102c2 0x72454980848333 0x1d4195815b041a))) (q (q (w 0x241a081990d16 0x584017863f0062 0xac40bc829280eb 0xa7c0e9806882c3) (w 0xc403a8a070eca 0x21c2018c02f0012 0x3540bb84610512 0x99c2fc40758b1a)) (q (w 0x38fc18e8075102e 0x884195864902b6 0x10cc0178341004e 0x666324802e80eb) (w 0x66466182670bf5 0x10cc790802f0682 0x85e0fb815a8373 0x11f41c785fb0226)))) (q (q (q (w 0x10cc01780750372 0x1842018c0090062 0xa94027866b0f4a 0x5b451f850509d2) (w 0x1f2c33b87c2809f 0x1d608489d505fa 0x44e3b884c90549 0x25d4019811f0d0d)) (q (w 0x44c1b5872509de 0x233c34582bd00ea 0xba40e781e3055a 0xf240fc827b0502) (w 0x281c3c8804b05b2 0xa9c195816b0332 0x5b451f831d08c2 0x13c0178221064a))) (q (q (w 0x4f203ac54503fa 0x240188075061e 0x1c19a863e80eb 0x664017816d00ea) (w 0xcd203ac0090062 0x5cc024c7770092 0x66403a824b02b6 0x1d601780090062)) (q (w 0x44e05b82b502d1 0x47e6fc86990315 0x5a618983750a55 0x19ec3ad832f023e) (w 0x5446781e30c7e 0xbc0898155041e 0x83403a80090062 0x2a4c345411382d6))))) (q (q (q (q (w 0x47c0f182650562 0x14420c5c20d0392 0x54c20e8d57006a 0x61406f8b1109b6) (w 0x1cc4028806b08a2 0x1d6c53b8df90e6e 0x164c0e483a90cf6 0x62c035cce30eea)) (q (w 0x61631f820d0096 0xc7402881e9023d 0x5540c2809909be 0x8346fc86990392) (w 0x1eea0c2c02f0c7e 0x1084588418b939a 0x14426f806a839f 0x1ae6fc86990392))) (q (q (w 0x66431f81850071 0xbc01880750226 0x19c0c541858012 0x73c0c282950656) (w 0x18fc1d48ce30eea 0x8340b681130332 0xbc02580090062 0x5a414f411380ea)) (q (w 0x2e5a0b4c1590012 0x78c0b483c904da 0x53c0ad832503ee 0x44c5038765049e) (w 0xa0c0fb4169805e 0x7a41954185850e 0x62c0c28061172e 0x56c14a8ab3039e)))) (q (q (q (w 0x338c3ba81690c92 0xc403a81130496 0x186017804b0012 0x47a03ac24f042d) (w 0x5ac10788cf03c6 0x19bc2f7813e8227 0x21c400f85130416 0x7dc19582e50c2a)) (q (w 0x44c05b85b702ea 0xfc340804f065e 0x18431f867b0eb6 0x8340048031005e) (w 0xba2027c16d02d6 0x2d40b982f504ca 0x18fc0cc8a3f066a 0x44e0b6816b005e))) (q (q (w 0x5ac0f182651afd 0x23d401a88e4827f 0x16d43678857122e 0x2acc58884170bf2) (w 0x16dc048864901a2 0x4fc08f8295016e 0x8340278113065e 0x1dd433d875b007e)) (q (w 0xbc030863f19c6 0xef2018c0090062 0x13e19283c904da 0xc423e8075029e) (w 0xbc030803f0012 0x19244e4863e8063 0x240178daf0bb2 0x186018817d02d6))))))) (q (q (q (q (q (q (w 0xd0418e80b10275 0x1d60188133005e 0x3346d280530111 0x211c5d240538236) (w 0x1364504839b1192 0x1cdc277848112be 0x12c44b240b19bf2 0x1b3c5a48925122e)) (q (w 0x322089c5b50bb2 0x44c33883ef046e 0x14c17481e904ca 0x19ec3ad8075065e) (w 0x4cc0b6820d0236 0x3424310802f0096 0xc40be816b0012 0x14e017863f00c2))) (q (q (w 0x2e4030c1830111 0x46c090831d03d2 0x14c04280310266 0x1d6004802f041a) (w 0xa840a38b170311 0x46c0178341063a 0x1ac1f741138062 0x1a6403a81990226)) (q (w 0x83408d80851bf2 0x24017804b0062 0x12e017863f00a6 0xc7432f83411631) (w 0xbc09085051612 0x14e018817d0012 0xb5c31b866513b5 0x3418e86150156)))) (q (q (q (w 0xba40f181e904ca 0x1d6c1978089019a 0x1a0402981b90cf6 0x5ac106811b0012) (w 0x18fc01f817d0266 0xbc018804b0c92 0xbe4602898280a7 0x20b43d7833d103e)) (q (w 0x1fc441188351bca 0x2054413882b1066 0x19c5c6870500c2 0x48418e80130682) (w 0x4cc08d82d9024e 0xc4324863f007e 0x240258053027e 0x18401c406b805e))) (q (q (w 0x14c09f806b0372 0x12c01f863f0c92 0x46c01780090266 0xd340a5404b8062) (w 0x254a029c0310096 0x1222030c0b7026e 0x63c174406b8012 0x56403588bd03c6)) (q (w 0x1a64030814b01aa 0x2402580311bf2 0xbc31f802f049e 0xc405c805280c3) (w 0xa840c4809680a7 0x46c1948df90d32 0x5fa035c04b0062 0xa7c02280690542))))) (q (q (q (q (w 0x1d94018834100d6 0x1a6004802f140e 0x1a640c486490071 0x1a4018811b1bf2) (w 0xbc004806100a6 0x19c01583888073 0x38c0bc80a90376 0x51c004802f02de)) (q (w 0x1a2c0a580310282 0x1a401c829f032e 0x1d94030804b00a6 0x2433d875b140e) (w 0xac0b985ae8057 0x295c1264039805e 0x14c352803080a7 0x24030802b052a))) (q (q (w 0x54c5358d5680cf 0xe7455983a71d02 0x19c01480510172 0xac14a803900a6) (w 0x338c39b874f0eea 0xc408d8df90cf6 0xbc31f80610012 0x33b4006811e8057)) (q (w 0x36127814b01aa 0x340a5847d009d 0x12c015803f08fa 0x1052004c02f0012) (w 0x2405b81730b6e 0xc4017804b0056 0x1dc114831c8013 0x360ad8009005e)))) (q (q (q (w 0x1dc00680710655 0xe4a006c009005e 0x2652015c12d00fa 0x1dc018c1a10de2) (w 0xac03e8df90e6e 0x3408d812f028a 0xc84017863f0cc2 0x191410240098012)) (q (w 0x360aa83250012 0x32fa015c32500b1 0x23f2017c36916f2 0xbc19e889f16f2) (w 0x1782017c68b1cd2 0xa8412a4039861e 0x12e28382d1015e 0x13e193819710f5))) (q (q (w 0x191420387670096 0x74c027404b8012 0xa8c025804f880e 0x248c18a800d02da) (w 0xe14142400d8012 0x554192864513ca 0xe1458b404b8012 0xdec3e14059802a)) (q (w 0xe144aa8bf70f96 0x12c02c8355033a 0x2432289e5066a 0xa8c006816d041a) (w 0x1661e383b08097 0x218c19c86b30691 0x298c175827b121e 0xbb41e482f114f6)))))) (q (q (q (q (q (w 0xc94734830506d2 0x1d6c6fc8699041a 0x264151800d0cf6 0x1860aa804b017a) (w 0x32453c8893162d 0xbc41be4015802a 0x1d6c106833f00cf 0x2f400a82a30cf6)) (q (w 0x340258061012a 0x360ad80091246 0xc5406080ff0569 0x3a6a00ac16b001a) (w 0x139a025c38d0b1e 0x18ec01740618ee2 0x19144f2804b00c2 0x2ec07f8df90d32))) (q (q (w 0x30446781e5002a 0x24006831502d6 0x5d40b58360802b 0x5d40b5835d01fe) (w 0x2c2c186402f81fe 0x19144f2833506aa 0x540178df90e6e 0x3410680ff02da)) (q (w 0xd7c1aa404b8012 0x2ec05e8a3f06fa 0x1cdc3ad802f0096 0x83400a8df90cf6) (w 0x5607f800d02da 0x13a017c02f0019 0x43c1c440398072 0x13e07f80388097)))) (q (q (q (w 0x83419a806702f5 0x19ec3ad802902da 0x28fc033406981fe 0x1d6c03480bb017a) (w 0x254017804f0cf6 0x5b407f820d002a 0x560048923001a 0xa1c6dd819508e1)) (q (w 0x9fc004817707d6 0xbe00a82ff0636 0x268a027c21b0d69 0x227c44787b50502) (w 0x19e0b0868b05e2 0x19c0e081cb0631 0x9fc1508ab1017a 0xbfc18d89c104fa))) (q (q (w 0x9442b98b9680cf 0xbfc18d827d001e 0x2400a802f052e 0x1a414383ea80d3) (w 0x1c01780670102 0x3400481c505fe 0xac0a7402f802a 0x54004864513ca)) (q (w 0xc2c18d85e68057 0x344178836880cf 0x34033814f064a 0x36ea017c02f002a) (w 0x70c1f582b9050e 0x34004802b005e 0x5e458b402b802a 0xc6c17f800f0542))))) (q (q (q (q (w 0xbe00a802b029e 0x36ec0bc82410085 0x53c18d82ff001e 0x540068067005e) (w 0x2cc025402f8056 0x80c15c8287015a 0xac01781c307d6 0x248c00a800d0012)) (q (w 0x26ac40b400d8012 0x10cc73d85f90ade 0x233c107815504ce 0x3fc2a080090b0e) (w 0xc74060816b001a 0x242c388cf00f6 0x3fc2a0816b001a 0xae1448aa8802b))) (q (q (w 0x5b400486450669 0x1804072402f81fe 0x34c43b887bf0962 0xbc230846513ca) (w 0x2451f83450892 0x39a40b6816b001a 0x233a025c0ff002a 0x5ac1078645072a)) (q (w 0x227c216888a80d3 0x23641bd88fa80d7 0x1ac1788933124a 0x39a4025864513ca) (w 0x150400a806902aa 0x12e004800d01fe 0x222c4478c2b0ff1 0x1a640d8897113e)))) (q (q (q (w 0x7b4240858b0721 0x233c38480c1063a 0x340048645072a 0x5407f854102d6) (w 0x15d4006406b8096 0x1c4178806880e3 0xbc32289e50516 0x1ac01588cf0182)) (q (w 0x3400480150096 0x56a00ac0ff02d6 0x16f42f3402b80ce 0x342c182a30636) (w 0x56a017c0150012 0xeac752404b802a 0xac0a7831b0b6e 0x24006804b0b06))) (q (q (w 0x24491802f002a 0x384027863c801b 0x12f451984b101ca 0x19144f28d090c6e) (w 0x5f40b5811b1cd2 0x3fc03d831d0242 0x147200ac009001a 0x209441a802b89f2)) (q (w 0xfec5a98368805f 0x54017c68b005e 0x1ec18e81470242 0x3fc004864513ca) (w 0xba00ac00d0236 0x4840a3801512a6 0x19144f2807b063a 0x5f40b5811b0012)))))))) (q (q (q (q (q (w 0xb7a00ac0ff001a 0x5408d80090c8a 0xac0794015801a 0x51c06d868b0cce) (w 0x46c03d831d0242 0x12c42fe402b80a2 0x122454b80e10436 0x17c2017c0510236)) (q (w 0x251427789550e92 0x65c258868b0a6a 0x2a5c070821b033a 0x338c39b802f0172) (w 0x14404a802b1bf2 0x3fc006811b002a 0x191403d82de802b 0x46c0048121063a))) (q (q (w 0x1e84430402b801a 0x1a0421983e3023a 0x161c467817d02da 0x3fc2a0802b02d6) (w 0xbe0068009002a 0x14dc299856f1641 0x3fc004802f0866 0xdca017c02b002a)) (q (w 0x34004802f0c8a 0x12c6308a968097 0x46c004864513ca 0xbc01580ff001a) (w 0x244918015007e 0x4540db82cc802b 0x9aa015c3d50242 0x5040df891502b2)))) (q (q (q (w 0x944103402f828e 0x11d42b98b970542 0x13e1b2800c8097 0xc42033cd1d1db9) (w 0xac01780db0096 0x3401c800900f6 0x9aa015c04f002a 0x8d400f88c1010e)) (q (w 0xbc1c98415063e 0xbe09381470282 0xe658b85e50085 0x54006811b005e) (w 0xac027809500a2 0x8c46598752805f 0x46c0a38141033e 0x1cdc028811b0072))) (q (q (w 0x82429340399bf2 0x7b420a80251d36 0xac0178039000e 0x25400a800d0012) (w 0x248c027803f009e 0x1e00486470012 0x1e003808f0011 0x9d412f400983ea)) (q (w 0x19ec4e1820d001b 0x3200acae9000e 0x622006c67b1386 0x290a00dc9e30036) (w 0x5600a800706e2 0x96539837501d9 0x9d42af8873000d 0x5404a8ae9000e))))) (q (q (q (q (w 0x9d425d8040802b 0x57c015ca070eca 0x6a017c67b1386 0xe6417885b0b32) (w 0x9b453f83770115 0x1c50383c90dfa 0x172449783250cc2 0xbc46fa403f802a)) (q (w 0x772025c0070087 0x37413883af0a9e 0x278c439801b01ae 0xbac3ba8df90d32) (w 0x157c36f81ab19c6 0xf22025c0070096 0xfb4497832500ae 0x19544b18abf0b6a))) (q (q (w 0x15e12d8062809f 0x189c37383370c11 0xe0ee800301ce 0x222c06b801906fe) (w 0x1dd41368df713c6 0x20ec1e787b519c6 0x15dc2b688970432 0x224402b85690afe)) (q (w 0x19ec3a78a55171a 0x225c0278495112a 0x224444a8a55113a 0x1c5c6804b1076) (w 0xfe00a803f1cd2 0x76c1f684010b8d 0x270c1318963157e 0x11a400d404b8cf6)))) (q (q (q (w 0x19ec4e18df90d32 0x39a42af8599000e 0x103c5588a7a8037 0x159421e803d111e) (w 0x224441d81db0896 0x98c01d815c807b 0x2bd43048449007a 0x307436586e502c6)) (q (w 0x18c04e826f189a 0x20ec2cc89e30312 0x1c8434c8b8d1122 0x1dd433d89c31bf2) (w 0x22746e182f719c6 0x6c44a881b113e 0xf601f801b800e 0x7ec10c83bb1d21))) (q (w 0x21cc36f80d701ba 0x15a4671877513c6 0x249433d874f03b2 0x177c17888630696) (w 0x13e73480070abe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,18580962950649345464575261274414769574228879601998348054249478),(3,46),(4,1080990368232030240),(6,7583686698),(7,98967590600851),(8,657604719695413264),(10,131956831862938),(13,623992812678056033923502071840),(14,1657386792527921199),(18,139100436021281),(19,14698537099),(20,1761313),(21,508932598698082335),(22,972888031102181511),(23,1080926036130267167),(24,470989680078401276760756418385831166631962),(25,623992510446709197962950139942),(26,2454456319384417372527687511588895),(27,7674638260566769148044),(28,5801363428893456301727408485425184),(30,581901338414182148015091769376),(31,626467179828455837911460241440),(32,4169414546461900931103),(33,1035927973544714279),(36,70730241085243671794827379),(37,1382802750809044680330089144173297674888560650),(38,131951261278320),(39,596757829582322764215809925152),(40,704545),(41,76170960747862917508382750),(42,932331994821558305),(44,122407687195038582313205766),(45,126456051949601),(48,120410617741466),(51,9298140915530084876440),(55,583942155996585598118711701365009774952454),(63,711647915223859247),(65,927820697337643055),(68,17594266632214),(70,117661637206151),(72,203417369485362),(73,517963990832963606),(74,12214255649),(77,86871888511009),(81,12215099446),(82,2028471242300489109506482273075206),(88,5131996863906368681250128006430726),(91,12282405043),(95,132501755633694),(97,563016481593065501),(98,139104395436177),(99,510079054068622708276386463774),(101,8855491124144945102947),(103,10537279577),(106,16980091061),(107,916146359717950851494646571027),(109,139102113742881),(114,119309226369078),(117,15772000427),(122,86446867058562757462065183),(123,16980304017),(125,15771984011),(128,58830448975883),(129,166029410254865),(130,3221610538),(131,1288129558650019862),(133,14698143901),(134,98415552807026),(136,13892821145),(140,1040431580085157911),(144,14698111123),(146,6937153602761295863202345086803990),(148,6774572423133787505701355407032338),(149,86871687438366),(150,14698143899),(151,10671579275),(155,12685041819),(156,7018337715371194147915092969775130),(158,120407127719969),(161,10671595675),(162,10671579283),(164,247615514129584102973477502994),(165,12617924778),(166,8670951612621752713350),(167,12617859226),(168,103366039781530),(170,12617924762),(171,8670956120620299018355),(173,11946770586),(174,1342130966025822218),(175,166042362306595),(177,1378131176279400466),(179,7708172341678216737237175869120541),(184,91280651690958685013925930),(189,131951999451169),(190,12684976283),(192,16912679036),(193,100617260679191),(195,8892389116448727490675),(196,157232310509594),(198,10671562899),(201,1085493960878817304),(208,87421577379930),(210,1053956124540395667),(212,911224825362320089969479507985),(216,91819019944070),(217,94018043199622),(218,98416089710726),(222,95117554827398),(223,99515601338502),(230,12617769114),(232,981884777949036575),(234,1085454381883727902),(235,20535730199),(238,264949393471234821048244518918),(239,3724368744993824620565539639631365104503808018),(240,10847144912192706764806),(245,85771571626017),(247,7505070978810781671668024774901776),(248,83572682735750),(249,14429708435),(250,8855473096556791848992),(251,100617327837352),(255,120410080772243),(256,846816881224287221180772802648),(263,139100369076378),(265,1134992877669023777),(266,7600774715930231939179),(269,127247485812818199500480534),(270,544997682620997665),(273,69520835506141547131576351),(275,846777345595490438),(277,87421577379960),(279,87421577379868),(281,1053936882281431087),(284,1135006074090520730),(286,1053940179675463727),(287,1035907085977788447),(289,1085481319917690911),(290,86871620124705),(291,8633769856713981050927),(292,16174424113),(295,16980041901),(302,1360149213027319846),(315,34155954825249060334985233),(316,1135007165279764512),(327,166033839480870),(328,131953543487535),(332,129204562944139),(333,193140409412957761349448032266),(334,284758551601791844287769075746),(340,15704965226),(341,100616723710103),(343,9335106444225487724591),(345,16980336799),(347,1053945678844493871),(348,819754100241612915),(351,1080984320984793200),(353,1053962723153567791),(354,16979828889),(355,851206721006551072),(356,12617703571),(357,8670789457197181001843),(359,129205234032779),(361,63145794036039231885188847699174809634),(366,1139539908609597473),(371,63145794036039231774377761822608850978),(375,120410617757855),(383,819748601005752435),(384,132506923581613),(385,911196412949403649303833821245),(387,16175030425),(391,1794205),(392,981888084269580444),(395,16322417255883433553510406),(397,12148097178),(401,10671595670),(405,100617327558790),(406,12147990675),(408,14497210525),(409,9334876754598251790471),(413,960679253881880504874335223840),(415,120407127703585),(416,13893034119),(417,100615917846558),(419,916151800031929279537000103990),(421,1053968764695896163),(423,6715330999843625779233),(427,981902378725015583),(429,3689560502618242146321),(433,1288079523354763275),(439,10470227996),(442,16979796113),(443,76473450479735144071774323),(465,702630269064978460),(466,16174940336),(471,517972787999858726),(472,1823976541990764550),(474,30239724167190),(477,1841990940500246534),(480,1787984033285242952),(482,1824012830304206920),(484,4026925088),(485,132505043935377),(487,130869909533786226404089873),(491,3689565013364829323295),(492,1135033560404377661),(499,139100436004897),(503,2147737626),(510,72540862289556782375501855),(517,183623811194954),(518,5369356358),(519,183623744045126),(532,4612231017210795745367),(541,856720400357830003531671060511),(543,85772108693537),(549,255045873156951779398740230154),(556,12470404365078758055954),(561,62868385780973069826007071),(564,20267261987),(565,16980238489),(576,16980353224),(581,626468390119487666072776704115),(584,50583642456138),(586,130869909538296972991266847),(587,6973693518109889052719),(593,1540279456911474710),(604,12765556771658379026443),(615,1085487363003785247),(618,1558296054712647754),(619,3394610782210772688922),(623,1288079527045750803),(625,128654404575279),(633,15053052125886106181711),(639,76473450479729094610018351),(644,76473450475231547062075507),(646,1139543211574403187),(648,1393953121746632990587091135090559083788517382),(650,6107160605),(657,7018560508610361091499881717309471),(661,85771570913311),(683,14564294809),(684,981870490338148385),(687,15435874359),(702,113652235457531251960594505),(704,16175038676),(706,1085480765128712223),(708,15053083657681976754216),(710,139102919475354),(712,1085481323140030609),(713,1666451723256750181),(723,108203325476538537428508710),(728,1080943079433035808),(737,277331515939561726010775109666),(741,9335137998015014060238),(750,157240564908063),(754,47832447049754),(757,1657386792527724592),(761,56630687948874),(766,139102717722657),(767,139104396075123),(773,70730646931578211273465906),(777,130307833176253),(783,1085454381278830623),(796,1139530562760556560),(799,1499250),(801,1693419988130267224),(805,126458199982195),(807,1711436585663037500),(809,1711436585662906428),(816,15436898419),(828,563016481593196636),(829,424),(832,139104395829363),(833,11806479219253095694365),(837,1135039057962623004),(839,13892722781),(841,15089887040847405711394),(842,3449143),(844,3514655),(851,15503638614),(864,3350817),(865,6126015639875505131857889691000838),(868,3186983),(869,3186987),(876,270242369075757088),(882,3186995),(889,359),(893,711649014735487006),(896,16174522521),(898,3547457),(899,47834259308566),(901,3318099),(902,3813592144724068066631780022540319535101304838),(906,85771571093537),(912,3514703),(916,1761394),(917,16980312209),(920,3514711),(923,3514715),(926,1080944184179867760),(933,927828394858102817),(934,3449191),(935,3481959),(937,1053922586415644778),(942,16980517080),(949,508963937799495697),(952,14832853192),(954,3449203),(955,8080637785666051260531),(958,62126433886240),(964,129207314784410),(966,14228791441),(969,563016481593065532),(979,16980517071),(1036,1139539912904876147),(1039,517972787932479526),(1051,139104597270589),(1081,56628540211247),(1087,9298239943588489093232),(1088,139102919008371),(1094,1504323236316962890),(1105,12215091228),(1108,10537345169),(1115,86871620132894),(1122,916151799441142539984130727986),(1123,9335115471219240435867),(1154,132505379938449),(1160,1139543212648005808),(1169,1892466),(1175,1139540460714754163),(1185,68722698223645),(1193,76473413581726354863652979),(1214,129758144053387),(1216,1139543212648169641),(1219,1139543212648317130),(1222,16175005903),(1232,2951834876849242365994),(1238,1134987379708313724),(1249,3481903),(1258,14698094737),(1263,3547439),(1265,2147737622),(1266,14362787926),(1283,413),(1285,886437612163939256875883356190),(1295,1135035759427665981),(1300,8633787858466026315806),(1302,116560246309013),(1314,1135020363647705166),(1322,8634112154473641828406),(1323,1134993975368638494),(1331,7505070978810781734718419558088734),(1333,13651153631026661179442),(1337,1491096),(1340,86871888822305),(1341,13825917006),(1343,11806735941475158581280),(1347,1139543212648317098),(1350,1859767),(1352,116009148301459),(1356,2028456387322359838346022978994186),(1357,3416427),(1359,2080587798),(1361,1085497268072218825),(1362,8486322008206566809616),(1365,132505916866767),(1369,7505070978810781986970028349177906),(1372,131951059410991),(1379,911196410293036462894704099358),(1388,12683968544),(1391,132505044336838),(1396,16107618416),(1397,1769677),(1402,63779392602162),(1410,927840490828922958),(1419,86871888756769),(1420,8634067138824709456076),(1427,8634058098081557733406),(1434,3948067150369521066031),(1442,8486466158589753508040),(1448,416),(1451,14765719633),(1474,9298244509318241714380),(1478,432),(1502,26391433527334),(1503,16617195862012337906097615151594356742),(1512,12765709898993713274909),(1522,109412029912708484048838735),(1543,10551929466762301792281),(1550,14315123789751940145186),(1551,129207784562827),(1571,100615985512595),(1573,13429788193594314203180),(1574,14905419600110645796898),(1597,1085481323207401670),(1606,1135011021960085660),(1607,98416425255046),(1608,85769960300575),(1614,1058470171944542378),(1629,963870386017198219),(1630,117657945710678),(1631,14630469687),(1633,1049465171377447046),(1635,1035947225669755014),(1642,14630977626),(1643,1504258906229694538),(1649,420),(1675,10201726992),(1688,1135039612953878729),(1689,175925887369248),(1711,16174882969),(1725,13208386729564038815782),(1733,100615985537171),(1735,100615985512601),(1761,819723859510845494),(1768,15235211379),(1770,222109200908327),(1778,8486430102296889712670),(1783,963870386016215063),(1788,428),(1792,43432857034774),(1798,1035914785915191329),(1801,12214992912),(1842,100953940049995807582715983),(1844,12215107614),(1853,132506722099376),(1875,824252750724522122),(1877,108203104088588605979025455),(1884,8855473096552094556231),(1890,12281905238),(1902,117661704454296),(1912,100953792367916138611220567),(1936,72846414743955678869184710),(1945,63779392733266),(1947,927827290380050463),(1955,827016490278295077665666449487),(1956,824256599686324359),(1961,16912449591),(1963,132505111077017),(1965,10604445726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e4c32783f50149 0x15e05383170582 0x15c0ed8019103d 0x1a644f181890202) (w 0x1dd430487911bf2 0x19ec3a7857d19c6 0x225c02bca070f06 0x227c52a889d1b86)) (q (w 0x224444a881b068e 0x338c3ba804f1076 0xfc00a8007007a 0xf60eb8608802b) (w 0xe840fd83bb0b11 0x207c1d782610032 0x65c0cd8192807f 0x5602d801480c7))) (q (q (w 0xe202dc20d0635 0xbc48c8df90d32 0x7641474039800e 0x270c01c882b105e) (w 0x226201cc0070cf6 0x20ec448881b0082 0xe6003803900d3 0x207c10c83a10535)) (q (w 0x97420389e31d56 0x7d4574815f0552 0x76433d874f1386 0x9d4439406b8abe) (w 0x1a4035882b105e 0x2ef201cc0070072 0x97a02dc05b03b2 0x2a1c488820d04da)))) (q (q (q (w 0x19ec4e1801b01aa 0xe400a8661000e 0x6c02780388037 0x84406b844a8073) (w 0x41413089e30432 0x338c3ba867b1386 0x206c44a8891057a 0x642b6404f912e)) (q (w 0x35c08083b10896 0x37e434c89e30312 0x338c3ba867b0e9e 0x225c027826f189a) (w 0x224444a881b14aa 0x1c00d80391076 0x20aa00dc015057a 0x16c031403980b6))) (q (q (w 0x2540038039000e 0x6a01cc0150036 0xe8a01cc03906b2 0x24640cb8e0d1152) (w 0xe4415891f047e 0x16c04a40398036 0xe400380150036 0x6c012801b06b2)) (q (w 0x37e434c85dd002b 0x261c0be88c68037 0x962e58a870b92 0x1a9a00dc01b1cd1) (w 0x39a400d89e301c2 0x1ed41ba81188073 0x206c00d89e306b6 0x1c01c88911076))))) (q (q (q (q (w 0x224441d8040809f 0x98a02dc899000e 0xc1c6f7406983ba 0x7444458e010c8a) (w 0xe440d801b00b6 0x28c34187f880b7 0x1c44c8b8d0e0a 0x1ae01c804f113e)) (q (w 0x13bc091845109ad 0x61c55587f9111e 0x39432289e50146 0x2aac3b8843a80e3) (w 0x1c46fc87371a62 0x16c32289e500d6 0xe4072881b113e 0x191c00dc01b009e))) (q (q (w 0x13e324801a8073 0xd475c80d903bd 0x239c48c89e30312 0xac48388d51256) (w 0x1a6439089df02be 0x16640038df9171a 0x31a015c039009e 0xbec6f287cf0256)) (q (w 0x20cc32485791046 0x20bc13a80391056 0xae01580070036 0x239a017c02f000d) (w 0xdd43f48649181e 0x15e02b8f3280b7 0x24ac02d887f125a 0x24646fc83fd0d32)))) (q (q (q (w 0x235449086470196 0xb64017890710b6 0xbe01580070036 0x338c3a68a0b0685) (w 0x20b401c882b0a7a 0xae00d802b005e 0x404025825b007d 0x277c234809d0a7a)) (q (w 0x784034402f971a 0x16e1388c1d0d92 0x30741d886c90d85 0x1a62348271189a) (w 0x103c131859d0c11 0x1b9400c801702c6 0x98a02dcc1d00b6 0x400b806b82ba))) (q (q (w 0x27460e80690d96 0x1c8402d400184de 0x11a467187751bf2 0x2bd200bcb8d13be) (w 0x17ca02dc09f0142 0x24744c38ec5077e 0x552038c6611266 0x105c192898103ee)) (q (w 0x83413689a10db2 0x2a1c0128377077e 0x172c1808007130e 0x37c06c806e80eb) (w 0x38041f78df9006a 0x219c32488ed06fe 0x1c403a891f1226 0x83a037c5990cc2)))))) (q (q (q (q (q (w 0x24ba038cb0503ee 0x9b403881c3058e 0x17242e58377041a 0x1bc46d8a87004a) (w 0x1984015801b0602 0xba012c0070072 0x249448e849504de 0x11a41f78e01121e)) (q (w 0x2232017cb8d13be 0x122c3bb847f077e 0x1a04284858d0a0a 0x1f04062880880df) (w 0x23fc479835b0a2a 0x1c65c689df08d2 0x14f414e84d11e65 0x335203bc8e511ba))) (q (q (w 0x11a403b80350c72 0x1de5c689df000e 0x1ee4728be511b9 0x335c06f805911e9) (w 0x1d84625807b006a 0x1dc3138c4d0d26 0xd6c24a826f04e2 0x2d4454d8df90e42)) (q (w 0x2745c689df08d2 0x164c0038e0107de 0x1bc03886491cca 0x1dd46fc8721055e) (w 0xbc1f7811b19c6 0xa02cc0070bbe 0x96c40f80330706 0x9bc13881010096)))) (q (q (q (w 0x244c49384950a7a 0x2740178059123e 0xb6470083ef08d2 0x1dd45c689df0bbe) (w 0x772001c00719c6 0xa5400c86090c4e 0x83412d815b103e 0x40413782710096)) (q (w 0x62424a811b013a 0x37e434c8b8d13c6 0x6629e8ce30eea 0x233442188d911a6) (w 0x6c012800311a2 0xe4003802b0bbe 0x125417b80008007 0x277c23488ff123a))) (q (q (w 0x2741bf81de8003 0x125412487c8804b 0x277c234890f06b6 0x19e2017c007171a) (w 0x11641b384770b86 0x1c2c372816314d6 0x9bc1388c4d183a 0xbdc4ef8469092a)) (q (w 0xcc32488de8067 0x37e439082d9004a 0x277c2348ce30eea 0x38041f7809d171a) (w 0x112c365806a804b 0x11a424a826f183a 0xe0c18b404b93be 0x153c2a680910ace))))) (q (q (q (q (w 0xbdc01283630096 0x11a404e8001005e 0x177c16c8e0107de 0x2e344ef8df90d32) (w 0x1c67187750e9a 0x158432140018b32 0x58c53586090932 0xec372803304c6)) (q (w 0x12540258c1d026a 0x277c6fc86990312 0x338c3ba8a070f06 0x278c02d8b8d05ee) (w 0x210c46c8a45004b 0x166400088d1119a 0x195400385df05b2 0x18ac374803c8003))) (q (q (w 0xfc0ed844b0762 0xd2c24a810104de 0x1dd44878925123a 0x2e344ef846919c6) (w 0xbe70083ef013a 0x23fc48b80170929 0x2745c689df08d2 0x15a00bce0107de)) (q (w 0x277c23480250a7a 0xc5a012c623171a 0x2446bd810103b6 0x942a7854d1206) (w 0xbc31182f7002e 0x38041f78469013a 0x1dd43a68b8d13be 0x9446c401799c6)))) (q (q (q (w 0x400b88d1119a 0xb6400380390006 0x601585df0036 0x441080750035) (w 0xe01580390cc2 0x9cc3d781d5116d 0x250c05f87f0802f 0xac0018835002e)) (q (w 0xe0008833000e 0x3ccc22485051631 0x22da00bc82b1452 0x20cc13987af06ea) (w 0xf22017c0070002 0x5c310802f106e 0xc00080390a1a 0x17cc1a140178056))) (q (q (w 0xc00d8017164e 0x401c882b1042 0xcea00bc001106a 0x3ccc05381630dca) (w 0x195431182f700a6 0x20cc0018a29002e 0x205441380391056 0x6c16c80070002)) (q (w 0x154400e89068003 0xcac11e40038a9e 0x1cf200bc007004e 0xb240b8401d809a) (w 0xc940a5820d0366 0xae19580070efa 0x307c5c689df003a 0xafa017c3410cc2))))))) (q (q (q (q (q (q (w 0x254a019c0270056 0xee12782b7016e 0x246449080191255 0x195401d83250efa) (w 0x665c689df02be 0x19242c9815f0081 0x277c0198ce30eea 0x24b201ec007171a)) (q (w 0x239c47b80cb0852 0x164c00c803d1256 0x338c3ba80330c92 0xbc0038b8d13be) (w 0xd0400d80010072 0xf5a00cc01b0002 0x36406f818900d2 0x277c6fc869913c6))) (q (q (w 0x211a017cb8d05ee 0xce0d681af118a 0x1f2c17d83cb0fdd 0x2d142c8800e807b) (w 0x1fc0ff8437092e 0xf5407a8c9d0366 0x307c0468301000e 0x20440678200807f)) (q (w 0x11443e48bd10796 0x23ac49988fb06b6 0x1dd42c9873110c6 0xfc39b85ff19c6) (w 0x19843248df90d32 0x1c00d80010072 0x9447140418032 0x12c012802e8097)))) (q (q (q (w 0x104019835b007a 0x192401f85930bfe 0x642ef82d9000e 0x1dd46fc86990cc2) (w 0x6c000803919c6 0x2240d88182804b 0x5c195811b0242 0x138c188402f804e)) (q (w 0x94c5c286130a36 0x39ec2fa836b1556 0x3c846618399198e 0x13c046802f0866) (w 0x1c00c8039004a 0xaa00cc0010036 0x250c41a40258682 0x1ebc27f87f104e6))) (q (q (w 0xbec3e783cb0e02 0x9441788330866 0x198460f8b8d13be 0x6400080070072) (w 0x48437d40258036 0x295a00bc027002e 0x209422886070076 0x1924411808d002e)) (q (w 0x28a4417877d064a 0xe44158ce30eea 0x40038019004a 0x11403f40278036) (w 0x138c3e7815b0796 0x20cc52b824f05f6 0x299c22882950c0e 0x208c0468017104a))))) (q (q (q (q (w 0x338c3ba80270c92 0x9401c882b1452 0x1c00d80010032 0x5e1878a788003) (w 0x52200cc0011102 0x12e42598a990832 0x114404984df0e0e 0x24b449988db10ce)) (q (w 0x37e439b869911fa 0x64187868a8037 0x2d5a00cc001032e 0x144426a840b09de) (w 0x137c383839f0702 0x1c8434c8cbf08a2 0x277c0af8df90e6e 0x281c3b28003171a))) (q (q (w 0x338c10d84b1000e 0x6c53d805101c2 0x86c00184b10bfa 0x645038ce30eca) (w 0x4028809501c2 0xcfa001c0070aba 0x2540708a9f0236 0x135200cc00100a2)) (q (w 0x2a645df812907e2 0x3d5c648401b8702 0x11cc2598905048a 0x4d438385930036) (w 0x1c8439b87750262 0x338c54f84510126 0xed400c84cf1bf2 0x1c001861f0b0a)))) (q (q (q (w 0x14404a80e10052 0x179404a40038002 0x5408d800100a2 0x1a2a001c6470006) (w 0x65c2958a7906ea 0x4f400040158002 0x1c343ef4019861e 0x49406980df0fca)) (q (w 0x164c6fc8731048a 0xa40288ce30eea 0x3bc401a8f468037 0x164c0bd88a9047e) (w 0x6c0148ce30eea 0x57c6fc8721002a 0x640288b8d13be 0x6e0008003000e))) (q (q (w 0x291446c82d311b5 0x23543a588d1058a 0x57c2c9801b1e6e 0x277c3b287910eea) (w 0x645c68a0719c6 0xc00080510052 0xc1c00b401b800e 0x118a00bc0010036)) (q (w 0x5c267840d082e 0x6c031858506fe 0xe00080510006 0x5e0cd81110fbd) (w 0xcc4258868f0a45 0x1446fc87370e62 0xc00a801700aa 0x124200ac0190002)))))) (q (q (q (q (q (w 0x133c56f8451077e 0x3b742778507075a 0x90c4c6853714f2 0x144014861f086e) (w 0xe00180150002 0x5653c812b162d 0xcf432984fb05cd 0x1fc41ba883514ae)) (q (w 0x9d440a8a79162e 0x1c50387910eca 0x5e00188330002 0x17aa00cc0031cd1) (w 0x1afc1e084f30b7e 0x75c251401b8d82 0x6c259844d15ea 0x37e439886bd0dca))) (q (q (w 0x6200dca070eca 0x6c0d340198c8e 0xdd40b2883514ae 0x424563876b002e) (w 0x20cc7ad8579043a 0x1d9413a88271042 0x144003882f140e 0xc00c882b0002)) (q (w 0x295c1698832802f 0x20ac00b80db106a 0x281c3b287910032 0x20540008051105e) (w 0x5200bc003104e 0xc0008017017e 0xe0d982fe8003 0x560c880210105)))) (q (q (q (w 0x8ca00bc02b0e79 0x8f417f82b9038e 0x6cc0da81508033 0x416580028037) (w 0x9654685ca8007 0x8f2013c0e914e5 0x9cc56c402b991e 0x1c008801b005f)) (q (w 0xce13981ee8037 0xbfa01ac2c30091 0xa00cc019008e 0xe6324800103e6) (w 0x70c5518291006d 0x16a402e80378c96 0x323c0ad823901d6 0x16343c4878d0322))) (q (q (w 0x2a44177806106da 0x1c01c81570006 0x55c00380150002 0x64201ec0010072) (w 0xfe195815b1d4e 0x401c8157007a 0x39410d8ce28073 0x3344f2872b0962)) (q (w 0x64201ec0010322 0x1060008003004e 0xfe000805f007d 0x277c00b8ad9059d) (w 0x1c0128ab9171a 0x6cc0ad40178002 0x25f2024c32b008b 0xa641678c8d04ae))))) (q (q (q (q (w 0x400b804901f6 0x2c0414017807e 0xe4020803f002e 0x9c0014017800e) (w 0x9e00b80010646 0x12401cc0fb0555 0x5c19180271b16 0x374460f40178002)) (q (w 0x10655c8104804f 0x83424b82390f4e 0x1240ad8d8b01f2 0x29cc013832b044e) (w 0x4003801700da 0x9e65e88ea802f 0xc9414a80330791 0x9c023814f02b6))) (q (q (w 0x338c3ba8647006a 0xce000805f000e 0xdbc4a182731a2d 0xcc0f840358302) (w 0x311c00b8a730c92 0x6a019c00114e6 0x4019806d00e6 0x5c0198a73034a)) (q (w 0x1400a40178002 0x1c00b807900ca 0xc00c40058002 0x363c0c6819101de) (w 0x14001c0070002 0x560d48ae8800b 0xfc01482b30079 0x400281910042)))) (q (q (q (w 0x16a42208036802f 0x13b4030805d06a2 0xa400387890216 0x323c0ad80eb039a) (w 0xfc1a780b500be 0x400281910042 0x7200dc0170006 0xcb4033400d801a)) (q (w 0x11141d2828d001e 0x3ac00b801b001a 0xfc0ad834f041a 0x323c0018029000e) (w 0x140c8802100be 0x17c647823d0002 0x40c88021000e 0x20c01c82ca8007))) (q (q (w 0xc0c88021000e 0x16a42fa400d8002 0x3b741d683b918f6 0x6340208433131a) (w 0x323c0ad820d0366 0xa4003800d00e6 0x400281910042 0xaac65d400d8006)) (q (w 0x8404180470052 0x1c00080030322 0x363c00c4005800a 0x1c041800b000a) (w 0xc00081910042 0x1cc0154003801a 0x644010800d0006 0x52a001c001000e)))))))) (q (q (q (q (q (q (w 0x6f40d981bf06a2 0x5140a1812f036a 0x532002c0010006 0xc0968145025e) (w 0x2e00080650002 0x6cc008802f0295 0x5140978007036a 0x24aa006c0010006)) (q (w 0x192418180271de2 0x281c39087650b62 0x29cc32380251bf2 0x166409680070caa) (w 0x40018143087e 0x2c21f80350016 0x40018143000e 0x1d4c10a89ac8017))) (q (q (w 0xc2007c145025e 0x3dc6fc873700ca 0xc0a2812f0236 0x12008c0010016) (w 0x46000801100ca 0xc0a2812f03e1 0x189447d40178002 0x107c20d80b1078a)) (q (w 0x399411d866f1baa 0x182c081862104c2 0xc9417482951566 0x164c68b82731a66) (w 0x277c3ba8649004e 0x2e3467187210e0a 0xccc0f386471bf2 0x8cc00b801301fa)))) (q (q (q (w 0x4bc08d8a73049e 0x10fc003800b025a 0x400181430022 0x50c21f80348017) (w 0xc00380110016 0xb4223400b8002 0x1d745758539001a 0x2c1ba881905ba)) (q (w 0x3d4c13c400d8002 0x29fc4518353067a 0x252008cb8d0e0a 0x6600880138e2a) (w 0x43c17484c51459 0x8c00c801b822e 0x140778065003e 0xc0a18007001a))) (q (q (w 0x384a002c0010016 0x1c841548a7b002a 0x1d945c689df1bf2 0x1a042ab400d940e) (w 0x1400640158eba 0x2c00a8375000e 0x20c7a48332801b 0xec127813702fa)) (q (w 0x1c1ba8015001a 0x40058003025e 0x4e43ff400d800a 0x7ac109855902ce) (w 0x3c032801100a2 0x37e450387370f22 0x4609681430236 0x6a00ac065001d))))) (q (q (q (q (w 0x54041801f0046 0x14006801101e2 0x50c09780070016 0x5a002c0010006) (w 0x2e0028a730682 0x5144d684f90185 0x684117812f08d6 0x1400580790456)) (q (w 0x18fc000c0010006 0x1600087288007 0x29ca005c0011245 0xf3c3da40038006) (w 0x461628002801b 0x37e434c80e1020d 0x20ec448800c802b 0x2e3400389e5002a))) (q (q (w 0x344ea8002801b 0x141ab400d800a 0xb82002ce69001a 0x3667186950086) (w 0x26c00581110445 0x39a40018001000a 0x91a002c0010c7e 0x1c032800f00be)) (q (w 0x4b40a6400f8002 0x2c0044015825e 0x17c08680448013 0x1940008015802a) (w 0x160200bc003031a 0x357c3ae8481098a 0x1c235800b03ea 0x21cc48e40198006)))) (q (q (q (w 0x384c139827905e2 0x14003800b002e 0x2cd413c40178032 0x29ec13983d9143e) (w 0x1c140078e1314fe 0x1c0439489e5171a 0x1c00b800b0012 0x6400180050002)) (q (w 0x52c0a183508013 0x6cc0de81bf02b6 0x5e03c8073021a 0x63400080190012) (w 0x1f02004c003000a 0x1f1455287b90b4e 0x202413b87fe8033 0x6e02881a3101a))) (q (q (w 0x46004801107cd 0x40328015001d 0x62007c003031a 0x1440f5801b0de6) (w 0xb6c0064015812a 0xc8c4e180cd04c2 0x2c55c80150cf6 0x440078095000e)) (q (w 0x4a003c0050012 0x1c040048011001e 0x1e00280070006 0x634003846b002d) (w 0x18fc00280030002 0x2 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  intro h28 h31 h32 h55 h59 h61 h71 h80 h95 h96 h97 h112 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3950,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z997 82),(R u98 Z1943 98),Z2920⟩,⟨⟨(R u71 Z348 71),Z4031,(R u71 Z348 71),(R u71 Z348 71)⟩,(R u32 Z1202 32),(R u98 Z2148 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z557,Z4142,Z557,Z557⟩,Z1452,(R u112 Z2356 112),Z3616⟩,⟨(R Z723 u80 80),Z1764,Z2664,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3969,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1048,Z2021,Z2965⟩,⟨⟨(R u1 Z421 1),Z4053,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1251,(R Z2191 u59 59),Z3357⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,(R Z1498 u125 125),Z2380,Z3686⟩,⟨(R u32 Z789 32),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3986,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u18 Z1087 18),(R u112 Z2055 112),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z488,Z4093,Z488,Z488⟩,(R u18 Z1293 18),(R u112 Z2256 112),Z3475⟩,⟨Z646,Z1532,Z2513,Z3765⟩,⟨(R u82 Z906 82),Z1854,Z2768,Z3912⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4012,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R Z1154 u7 7) u31 31) u55 55),Z2097,(R Z3200 u61 61)⟩,⟨⟨Z531,Z4117,Z531,Z531⟩,(R (R Z1367 u31 31) u59 59),Z2311,Z3542⟩,⟨Z666,(R u34 (R u1 Z1668 1) 34),Z2598,Z3817⟩,⟨Z941,(R Z1901 u97 97),Z2872,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z377 u7 7),Z4036,(R Z377 u7 7),(R Z377 u7 7)⟩,Z1215,(R u98 Z2157 98),Z3319⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,(R (R Z1469 u31 31) u61 61),Z2361,Z3632⟩,⟨(R (R Z748 u7 7) u31 31),Z1770,Z2673,Z3861⟩⟩,⟨⟨⟨Z172,Z3974,Z172,Z172⟩,Z1063,Z2040,Z2971⟩,⟨⟨(R u65 Z434 65),Z4058,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1260,(R u123 Z2199 123),Z3424⟩,⟨⟨Z626,Z4162,Z626,Z626⟩,(R u32 Z1502 32),(R u63 Z2399 63),Z3704⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1814 34),Z2736,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3996,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u18 Z1095 18),Z2064,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R Z510 u66 66),Z4103,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u28 (R u18 Z1303 18) 28),(R Z2273 u124 124),Z3493⟩,⟨Z651,Z1536,(R Z2539 u97 97),Z3784⟩,⟨(R u82 Z912 82),Z1872,Z2781,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u71 Z333 71),Z4016,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u71 Z1167 71),(R Z2111 u97 97),Z3223⟩,⟨⟨Z539,Z4121,Z539,Z539⟩,(R (R Z1388 u92 92) u95 95),(R (R Z2326 u111 111) u125 125),Z3560⟩,⟨Z675,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨Z960,(R u34 Z1906 34),(R Z2881 u55 55),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3959 u124 124),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1027,(R u71 Z1988 71),(R u123 Z2941 123)⟩,⟨⟨(R u71 Z386 71),Z4042,(R u71 Z386 71),(R u71 Z386 71)⟩,(R Z1230 u96 96),(R u98 Z2163 98),Z3327⟩,⟨⟨(R Z613 u80 80),(R Z4150 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1478,Z2365,Z3641⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1782,Z2692,Z3873⟩⟩,⟨⟨⟨Z185,Z3978,Z185,Z185⟩,Z1070,Z2044,Z2989⟩,⟨⟨(R u65 Z443 65),Z4062,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1273,Z2223,Z3460⟩,⟨⟨Z631,Z4166,Z631,Z631⟩,Z1507,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3722⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R (R Z2750 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4004,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1113 82),Z2076,(R u28 Z3091 28)⟩,⟨⟨Z518,Z4108,Z518,Z518⟩,(R u82 Z1323 82),Z2283,Z3500⟩,⟨Z656,(R Z1552 u96 96),(R u34 (R u18 Z2560 18) 34),Z3793⟩,⟨Z922,Z1881,Z2788,Z3920⟩⟩,⟨⟨⟨(R u71 Z340 71),Z4022,(R u71 Z340 71),(R u71 Z340 71)⟩,(R u32 Z1187 32),(R Z2116 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z544,Z4126,Z544,Z544⟩,(R u32 (R u28 Z1401 28) 32),Z2335,Z3582⟩,⟨Z704,(R u98 Z1739 98),(R u123 Z2629 123),Z3833⟩,⟨Z967,(R u34 Z1916 34),Z2898,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3963,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1039,Z2014,(R u123 Z2953 123)⟩,⟨⟨Z406,Z4046,Z406,Z406⟩,Z1239,Z2174,Z3337⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4154,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R Z1494 u95 95),(R u112 Z2370 112),Z3670⟩,⟨Z782,(R Z1796 u97 97),Z2700,Z3877⟩⟩,⟨⟨⟨Z194,Z3982,Z194,Z194⟩,(R u18 Z1077 18),(R u112 Z2051 112),(R Z3013 u124 124)⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1285,Z2239,Z3465⟩,⟨Z637,(R u32 Z1513 32),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3745⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2756,Z3906⟩⟩,⟨⟨⟨Z289,Z4008,Z289,Z289⟩,Z1129,Z2086,Z3195⟩,⟨⟨Z525,(R Z4112 u124 124),Z525,Z525⟩,Z1341,(R Z2300 u61 61),Z3536⟩,⟨Z660,(R u32 (R u28 Z1623 28) 32),(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨Z935,Z1894,Z2802,Z3924⟩⟩,⟨⟨⟨(R u71 Z344 71),Z4027,(R u71 Z344 71),(R u71 Z344 71)⟩,(R u32 Z1196 32),(R u34 Z2125 34),(R u63 Z3265 63)⟩,⟨⟨Z550,Z4130,Z550,Z550⟩,(R u32 (R u28 Z1412 28) 32),Z2339,Z3596⟩,⟨(R Z718 u80 80),Z1746,Z2652,Z3841⟩,⟨(R u28 (R u18 Z981 18) 28),(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3951,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),(R u98 Z1944 98),Z2921⟩,⟨⟨(R u71 Z349 71),(R Z4032 u124 124),(R u71 Z349 71),(R u71 Z349 71)⟩,Z1211,(R u98 Z2151 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z560,Z4143,Z560,Z560⟩,Z1453,(R u112 Z2357 112),Z3617⟩,⟨Z724,Z1765,Z2665,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3970,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1051,(R Z2033 u48 48),Z2966⟩,⟨⟨(R u1 Z423 1),Z4054,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1254,(R Z2193 u59 59),Z3378⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2394 63),Z3688⟩,⟨(R u32 Z791 32),(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3993,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1089 18),Z2056,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z497,Z4095,Z497,Z497⟩,(R u18 Z1296 18),Z2258,Z3488⟩,⟨Z647,Z1533,Z2525,Z3771⟩,⟨(R u82 Z907 82),Z1866,Z2776,Z3913⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4013 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),Z2102,(R Z3201 u61 61)⟩,⟨⟨Z532,Z4118,Z532,Z532⟩,Z1381,(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨Z669,(R u34 (R u1 Z1669 1) 34),Z2604,Z3823⟩,⟨Z948,(R Z1903 u97 97),Z2875,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3956,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1021 u92 92),(R (R Z1982 u7 7) u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z378 u7 7),Z4038,(R Z378 u7 7),(R Z378 u7 7)⟩,Z1218,(R u98 Z2158 98),Z3321⟩,⟨⟨Z595,Z4147,Z595,Z595⟩,(R (R Z1470 u31 31) u61 61),Z2362,Z3635⟩,⟨(R (R Z749 u7 7) u31 31),Z1777,Z2679,Z3862⟩⟩,⟨⟨⟨Z175,Z3975,Z175,Z175⟩,Z1064,Z2041,Z2972⟩,⟨⟨(R u65 Z437 65),Z4059,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1262,(R u123 Z2204 123),Z3427⟩,⟨⟨Z627,(R Z4163 u124 124),Z627,Z627⟩,(R u32 Z1503 32),(R u63 Z2401 63),Z3718⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3895⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3997,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),Z2065,(R (R u123 Z3068 123) u124 124)⟩,⟨⟨(R Z511 u66 66),Z4104,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1306 18),Z2276,Z3495⟩,⟨Z652,Z1545,Z2541,Z3786⟩,⟨(R u82 Z914 82),Z1874,Z2782,Z3917⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4017,(R u71 Z334 71),(R u71 Z334 71)⟩,(R (R Z1177 u95 95) u119 119),(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z541,(R Z4122 u124 124),Z541,Z541⟩,(R u32 (R u28 Z1395 28) 32),(R Z2327 u125 125),Z3575⟩,⟨Z694,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨Z961,(R u34 Z1910 34),(R Z2883 u55 55),Z3937⟩⟩⟩,⟨⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z1032,(R u71 Z1991 71),(R u123 Z2942 123)⟩,⟨⟨Z391,Z4043,Z391,Z391⟩,(R Z1234 u96 96),Z2170,Z3328⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4151,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1479,(R u112 Z2367 112),Z3644⟩,⟨Z778,Z1789,(R Z2694 u124 124),Z3874⟩⟩,⟨⟨⟨Z187,(R Z3979 u124 124),Z187,Z187⟩,Z1072,(R u112 Z2045 112),Z2991⟩,⟨⟨(R u65 Z446 65),(R Z4063 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1274,Z2226,Z3462⟩,⟨⟨Z632,(R Z4167 u124 124),Z632,Z632⟩,Z1508,(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3733⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨Z276,Z4005,Z276,Z276⟩,(R u82 Z1115 82),Z2077,(R Z3092 u59 59)⟩,⟨⟨Z519,Z4109,Z519,Z519⟩,(R u82 Z1331 82),Z2294,Z3517⟩,⟨Z657,(R u32 (R u28 Z1617 28) 32),(R u34 (R u18 Z2561 18) 34),Z3797⟩,⟨Z924,Z1886,Z2793,Z3921⟩⟩,⟨⟨⟨(R u71 Z341 71),Z4023,(R u71 Z341 71),(R u71 Z341 71)⟩,(R u32 Z1190 32),Z2117,(R Z3229 u128 128)⟩,⟨⟨Z545,Z4127,Z545,Z545⟩,(R u28 Z1404 28),Z2336,Z3589⟩,⟨Z707,(R u98 Z1740 98),(R u123 Z2635 123),Z3835⟩,⟨Z970,(R u34 Z1917 34),Z2901,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3964,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1043,Z2015,(R u123 Z2954 123)⟩,⟨⟨(R u1 Z414 1),Z4047,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1242,Z2175,Z3339⟩,⟨⟨Z618,Z4155,Z618,Z618⟩,(R (R Z1495 u95 95) u125 125),(R u112 Z2371 112),Z3680⟩,⟨(R u32 Z783 32),Z1799,Z2710,Z3879⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3983,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),(R u112 Z2052 112),(R Z3015 u124 124)⟩,⟨⟨(R u65 Z452 65),Z4083,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1286,(R u112 Z2250 112),Z3467⟩,⟨Z638,(R u32 Z1515 32),Z2488,Z3749⟩,⟨(R u82 Z901 82),(R u98 Z1840 98),Z2757,Z3907⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4009,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1130,Z2091,Z3197⟩,⟨⟨Z528,Z4113,Z528,Z528⟩,(R u28 Z1343 28),(R Z2302 u61 61),Z3538⟩,⟨Z663,(R u32 (R Z1630 u31 31) 32),(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨Z936,Z1898,Z2804,Z3928⟩⟩,⟨⟨⟨(R u71 Z345 71),Z4028,(R u71 Z345 71),(R u71 Z345 71)⟩,(R u32 Z1197 32),(R u34 Z2128 34),(R u63 Z3266 63)⟩,⟨⟨Z551,(R Z4131 u124 124),Z551,Z551⟩,(R u32 (R u28 Z1413 28) 32),Z2348,Z3613⟩,⟨(R Z719 u80 80),Z1751,Z2653,Z3847⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3953,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),(R u98 Z1948 98),Z2922⟩,⟨⟨Z353,Z4033,Z353,Z353⟩,Z1212,(R u98 Z2152 98),Z3317⟩,⟨⟨Z562,Z4144,Z562,Z562⟩,Z1455,(R u112 Z2358 112),Z3619⟩,⟨Z725,Z1766,Z2670,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3971,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1053,(R Z2037 u48 48),Z2968⟩,⟨⟨(R u1 Z424 1),Z4055,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1256,(R Z2195 u59 59),Z3397⟩,⟨⟨Z624,(R Z4160 u124 124),Z624,Z624⟩,Z1500,(R u63 Z2396 63),Z3691⟩,⟨(R u32 Z794 32),(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3994,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u18 Z1093 18),(R u112 Z2057 112),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z498,Z4097,Z498,Z498⟩,(R u18 Z1297 18),(R u112 Z2262 112),Z3489⟩,⟨Z648,Z1534,(R Z2537 u97 97),Z3773⟩,⟨(R u82 Z909 82),Z1867,Z2778,Z3914⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4014 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1156,Z2103,Z3220⟩,⟨⟨Z533,Z4119,Z533,Z533⟩,(R u123 Z1382 123),(R Z2324 u111 111),Z3553⟩,⟨Z671,(R u34 Z1719 34),Z2610,Z3826⟩,⟨Z950,(R Z1904 u97 97),Z2878,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3957,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R (R Z1983 u7 7) u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z379,Z4039,Z379,Z379⟩,Z1227,(R u98 Z2160 98),Z3323⟩,⟨⟨Z600,Z4148,Z600,Z600⟩,(R (R Z1471 u31 31) u61 61),Z2363,Z3637⟩,⟨(R (R Z750 u7 7) u31 31),Z1778,Z2680,Z3866⟩⟩,⟨⟨⟨Z176,Z3976,Z176,Z176⟩,Z1065,(R u112 Z2042 112),Z2977⟩,⟨⟨(R u65 Z440 65),Z4060,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1267,(R u123 Z2212 123),Z3445⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,(R u32 Z1504 32),(R u63 Z2402 63),Z3719⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3998,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),Z2067,Z3085⟩,⟨⟨Z512,Z4106,Z512,Z512⟩,(R u82 Z1319 82),Z2277,Z3496⟩,⟨Z653,Z1546,(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨(R u82 (R Z916 u66 66) 82),Z1877,Z2783,Z3918⟩⟩,⟨⟨⟨(R u71 Z335 71),Z4018,(R u71 Z335 71),(R u71 Z335 71)⟩,Z1182,(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z542,Z4123,Z542,Z542⟩,(R u32 (R u28 Z1399 28) 32),(R (R Z2328 u111 111) u125 125),Z3578⟩,⟨Z695,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨Z962,(R u34 Z1911 34),(R Z2884 u55 55),(R Z3938 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3961,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1037,(R (R Z2005 u111 111) u119 119),Z2946⟩,⟨⟨Z392,Z4044,Z392,Z392⟩,Z1235,Z2171,Z3333⟩,⟨⟨(R Z615 u92 92),Z4152,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1481,(R u112 Z2368 112),Z3651⟩,⟨Z779,(R Z1794 u97 97),(R Z2697 u124 124),Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3980,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1074,(R u112 Z2046 112),Z2997⟩,⟨⟨(R u65 Z447 65),Z4064,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1280,Z2231,Z3463⟩,⟨Z633,Z1509,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3735⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),Z2753,Z3901⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,(R u82 Z1119 82),Z2080,Z3177⟩,⟨⟨Z522,Z4110,Z522,Z522⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3521⟩,⟨Z658,(R u32 (R u28 Z1618 28) 32),(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨Z926,Z1892,Z2794,Z3922⟩⟩,⟨⟨⟨(R u71 Z342 71),Z4024,(R u71 Z342 71),(R u71 Z342 71)⟩,(R u32 Z1191 32),(R u34 Z2119 34),(R u63 Z3235 63)⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,(R u32 (R u28 Z1406 28) 32),Z2337,Z3591⟩,⟨Z715,(R u98 Z1742 98),(R Z2643 u119 119),Z3837⟩,⟨(R u28 (R u18 Z972 18) 28),(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128),Z3942⟩⟩⟩,⟨⟨⟨⟨(R Z113 u7 7),Z3965,(R Z113 u7 7),(R Z113 u7 7)⟩,Z1044,Z2017,Z2958⟩,⟨⟨(R u1 Z417 1),(R Z4048 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1247,Z2181,Z3341⟩,⟨⟨Z619,(R Z4156 u124 124),Z619,Z619⟩,(R (R Z1496 u95 95) u125 125),Z2374,Z3683⟩,⟨(R u32 Z785 32),(R u34 Z1800 34),Z2719,Z3880⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3984,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1082 18),Z2053,(R Z3017 u124 124)⟩,⟨⟨Z455,Z4088,Z455,Z455⟩,Z1288,Z2253,Z3469⟩,⟨Z643,(R u32 Z1516 32),Z2499,Z3756⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),Z2762,Z3908⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4010,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2094,(R Z3198 u61 61)⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,(R u28 Z1344 28),Z2307,Z3539⟩,⟨Z664,(R u34 (R u1 Z1663 1) 34),Z2594,Z3810⟩,⟨Z937,(R Z1899 u97 97),Z2805,Z3929⟩⟩,⟨⟨⟨(R u71 Z346 71),Z4029,(R u71 Z346 71),(R u71 Z346 71)⟩,(R u32 Z1199 32),(R u34 Z2134 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z555,Z4132,Z555,Z555⟩,(R u28 Z1418 28),Z2349,Z3614⟩,⟨(R Z720 u80 80),Z1752,Z2655,Z3848⟩,⟨(R u28 (R u18 Z984 18) 28),(R u98 Z1938 98),(R Z2911 u128 128),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),Z1958,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z372,Z4034,Z372,Z372⟩,Z1214,(R u98 Z2154 98),Z3318⟩,⟨⟨Z564,Z4145,Z564,Z564⟩,Z1464,(R u112 Z2359 112),Z3620⟩,⟨(R Z747 u31 31),Z1768,Z2671,Z3860⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3973,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1058,(R u112 Z2039 112),Z2969⟩,⟨⟨(R u1 Z426 1),Z4057,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1259,(R Z2196 u59 59),Z3399⟩,⟨⟨Z625,Z4161,Z625,Z625⟩,(R u32 Z1501 32),(R u63 Z2398 63),Z3697⟩,⟨(R Z799 u48 48),(R u34 Z1813 34),Z2732,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3995,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u18 Z1094 18),Z2060,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R Z509 u66 66),(R Z4099 u124 124),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u28 (R u18 Z1299 18) 28),(R u112 Z2267 112),Z3491⟩,⟨Z650,Z1535,(R Z2538 u97 97),Z3774⟩,⟨(R u82 Z910 82),Z1868,Z2779,Z3915⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4015,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1158 71),Z2109,Z3222⟩,⟨⟨Z536,Z4120,Z536,Z536⟩,(R u123 Z1383 123),(R (R Z2325 u111 111) u125 125),Z3559⟩,⟨Z674,(R u34 Z1723 34),(R (R Z2615 u55 55) u59 59),Z3827⟩,⟨Z951,Z1905,(R Z2880 u55 55),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R (R Z1984 u7 7) u55 55),(R u123 Z2940 123)⟩,⟨⟨(R u71 Z380 71),Z4040,(R u71 Z380 71),(R u71 Z380 71)⟩,(R Z1229 u96 96),(R u98 Z2161 98),Z3325⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4149 u124 124),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R (R Z1473 u31 31) u61 61),Z2364,Z3639⟩,⟨(R u71 Z761 71),Z1779,Z2683,Z3868⟩⟩,⟨⟨⟨Z184,Z3977,Z184,Z184⟩,Z1069,Z2043,Z2978⟩,⟨⟨(R u65 Z441 65),Z4061,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1268,(R Z2218 u111 111),Z3458⟩,⟨⟨Z630,(R Z4165 u124 124),Z630,Z630⟩,Z1506,(R u112 Z2472 112),Z3721⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R Z2749 u119 119),Z3897⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4002,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1109 82),Z2070,(R u28 Z3086 28)⟩,⟨⟨Z517,Z4107,Z517,Z517⟩,(R u82 Z1322 82),Z2281,Z3498⟩,⟨Z654,(R Z1547 u96 96),(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨Z917,Z1880,Z2787,Z3919⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4020,(R u71 Z336 71),(R u71 Z336 71)⟩,(R u32 Z1184 32),(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z543,Z4125,Z543,Z543⟩,(R u32 (R u28 Z1400 28) 32),Z2329,Z3579⟩,⟨Z703,(R u98 Z1737 98),(R u123 Z2628 123),Z3832⟩,⟨Z966,(R u34 Z1912 34),Z2897,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3962,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,Z2011,(R u123 Z2952 123)⟩,⟨⟨(R Z405 u80 80),Z4045,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1236,Z2172,Z3335⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4153,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1490,(R u112 Z2369 112),Z3665⟩,⟨(R u32 Z780 32),(R Z1795 u97 97),(R Z2699 u124 124),Z3876⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3981,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,Z2047,Z3010⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1282,Z2233,Z3464⟩,⟨Z634,Z1510,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3739⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),Z2755,Z3902⟩⟩,⟨⟨⟨Z288,Z4007,Z288,Z288⟩,(R u82 Z1120 82),Z2083,Z3194⟩,⟨⟨Z524,Z4111,Z524,Z524⟩,(R Z1337 u92 92),(R Z2299 u61 61),Z3524⟩,⟨Z659,(R u32 Z1620 32),(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨Z934,Z1893,Z2799,Z3923⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4026,(R u71 Z343 71),(R u71 Z343 71)⟩,Z1192,(R u34 Z2122 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z547,Z4129,Z547,Z547⟩,(R u32 (R u28 Z1407 28) 32),Z2338,Z3595⟩,⟨Z716,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3839⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3967,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1046,Z2018,(R Z2963 u125 125)⟩,⟨⟨(R u1 Z420 1),Z4049,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1248,Z2185,Z3349⟩,⟨⟨Z620,Z4157,Z620,Z620⟩,(R (R Z1497 u95 95) u125 125),Z2375,Z3684⟩,⟨Z788,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3985,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),(R u112 Z2054 112),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z486,Z4091,Z486,Z486⟩,(R u28 (R u18 Z1290 18) 28),(R u112 Z2254 112),Z3471⟩,⟨Z645,Z1519,Z2511,Z3763⟩,⟨(R u82 Z903 82),Z1852,Z2767,Z3911⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4011,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1153 u7 7) u31 31) u55 55),Z2096,(R Z3199 u61 61)⟩,⟨⟨Z530,Z4116,Z530,Z530⟩,Z1355,Z2309,Z3540⟩,⟨Z665,(R u34 (R u1 Z1666 1) 34),Z2597,Z3813⟩,⟨Z938,(R Z1900 u97 97),Z2859,Z3930⟩⟩,⟨⟨⟨(R u71 Z347 71),Z4030,(R u71 Z347 71),(R u71 Z347 71)⟩,(R u32 Z1200 32),(R u98 Z2145 98),(R u63 Z3269 63)⟩,⟨⟨Z556,Z4141,Z556,Z556⟩,Z1447,(R Z2351 u48 48),Z3615⟩,⟨(R Z721 u80 80),Z1763,Z2656,Z3849⟩,⟨(R u28 (R u18 Z985 18) 28),(R u98 Z1942 98),Z2912,Z3949⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
