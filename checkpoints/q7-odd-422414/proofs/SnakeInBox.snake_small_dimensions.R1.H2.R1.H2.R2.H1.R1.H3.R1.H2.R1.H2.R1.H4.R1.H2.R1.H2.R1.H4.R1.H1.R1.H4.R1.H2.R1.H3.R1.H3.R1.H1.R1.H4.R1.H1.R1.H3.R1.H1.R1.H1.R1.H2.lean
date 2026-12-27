import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2082062 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133602945179827) (lf 62129454063665) (lf 16644333688)) (node (lf 10035389090457605750792) (lf 3959775259) (lf 3482023) (lf 15435874390)) (node (lf 1286173) (lf 1679437) (lf 3457359) (lf 1286173)) (node (lf 15637749927) (lf 66526963769417) (lf 9664544784) (lf 15637749927))) (node (node (lf 9597689991) (lf 12416622771) (lf 7718199347) (lf 12214362166)) (node (lf 12013723795) (lf 11658617006051033448476) (lf 3391773) (lf 131956831289446)) (node (lf 157232243326990) (lf 53331750412361) (lf 3440993) (lf 157232243326990)) (node (lf 4094009387) (lf 1859683) (lf 10940022812) (lf 4094009387))) (node (node (lf 2885787659) (lf 101717107859607) (lf 16712114389) (lf 126456320278586)) (node (lf 47832447049751) (lf 11953940565911115726914) (lf 3506479) (lf 47832447049751)) (node (lf 1417379) (lf 47834460741651) (lf 3482023) (lf 1417379)) (node (lf 1360112928808026126) (lf 1044962122311188646) (lf 524318) (lf 1360112928808026126))) (node (node (lf 1171471) (lf 94300641405253634983526424) (lf 876603) (lf 704579)) (node (lf 119309428072601) (lf 5973286921) (lf 3473729) (lf 119309428072601)) (node (lf 127005875364007) (lf 14564368533) (lf 3383707) (lf 127005875364007)) (node (lf 62126769446953) (lf 132506789159081) (lf 524323) (lf 62126769446953)))) (node (node (node (lf 1204363) (lf 133602945163411) (lf 1657386792259289136) (lf 11677491246)) (node (lf 7674638256168252850316) (lf 103916399583387) (lf 3211529) (lf 16643981398)) (node (lf 51129237069837) (lf 14027432139) (lf 3277139) (lf 51129237069837)) (node (lf 15637881001) (lf 136903761928345) (lf 10200793112) (lf 15637881001))) (node (node (lf 13355835527) (lf 12685090997) (lf 133605898215603) (lf 12214640694)) (node (lf 86321931657363) (lf 12685058205) (lf 3473695) (lf 16241279082)) (node (lf 1335331) (lf 62128917192781) (lf 3539297) (lf 1335331)) (node (lf 12684992683) (lf 827491) (lf 10469621788) (lf 12684992683))) (node (node (lf 2885902347) (lf 101167352037526) (lf 66527500640313) (lf 136351925076026)) (node (lf 100065692762246) (lf 14228750536) (lf 3359031) (lf 100065692762246)) (node (lf 98967590600866) (lf 16309182611) (lf 3277173) (lf 98967590600866)) (node (lf 96768768688270) (lf 66528037642343) (lf 786462) (lf 96768768688270))) (node (node (lf 43432789811215) (lf 136901614297257) (lf 1999036) (lf 16107044931)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 3178821) (lf 7969822190145161576584)) (node (lf 8486285992611741450374) (lf 1540279456911474710) (lf 9663963152) (lf 8486285992611741450374)) (node (lf 97318524493969) (lf 1117024664621220008) (lf 704547) (lf 97318524493969)))) (node (node (node (lf 1105927) (lf 8929061900174174208146) (lf 132506990739632) (lf 11677769774)) (node (lf 1812111379) (lf 103366643761306) (lf 3490065) (lf 16107044960)) (node (lf 88521223397525) (lf 1062963875027697804) (lf 3473751) (lf 88521223397525)) (node (lf 58827026571307) (lf 1663131) (lf 10201071640) (lf 58827026571307))) (node (node (lf 9740205152083657170950) (lf 1499191) (lf 133605831098546) (lf 133053121708086)) (node (lf 17044108140563) (lf 175926223011896) (lf 3195173) (lf 136355683172466)) (node (lf 811043) (lf 132505178579089) (lf 3457383) (lf 811043)) (node (lf 15906349229) (lf 57731273482311) (lf 131951865233436) (lf 15906349229))) (node (node (lf 11476787339) (lf 35737953558569) (lf 1693419987324829752) (lf 786496)) (node (lf 88520954929301) (lf 47834057990151) (lf 3178809) (lf 88520954929301)) (node (lf 88859811084653856798556166) (lf 6241820755) (lf 3375481) (lf 88859811084653856798556166)) (node (lf 35737416622125) (lf 136905372803303) (lf 16107044894) (lf 35737416622125))) (node (node (lf 25840603750407) (lf 833265998702641304) (lf 3187075) (lf 827470)) (node (lf 17044376608779) (lf 14564270217) (lf 3293509) (lf 17044376608779)) (node (lf 3288670247) (lf 53332287348821) (lf 102264245534736) (lf 3288670247)) (node (lf 132503030800529) (lf 13355929156955920744490) (lf 1335397) (lf 132503030800529)))) (node (node (node (lf 2617368583) (lf 4094107701) (lf 1990771) (lf 133052584837166)) (node (lf 5570256915) (lf 35738222026805) (lf 3490073) (lf 16107044965)) (node (lf 846764701413179532) (lf 1504246261309030414) (lf 3244381) (lf 846764701413179532)) (node (lf 102815948431499) (lf 1567303803253391388) (lf 10201415704) (lf 102815948431499))) (node (node (lf 110512261177481) (lf 1396146674501730326) (lf 136905641320661) (lf 12482887738)) (node (lf 30238650327059) (lf 614467) (lf 3211559) (lf 30238650327059)) (node (lf 1859747) (lf 131955422757008) (lf 3391851) (lf 1859747)) (node (lf 11142049619144025096206) (lf 1612345298024710182) (lf 1335326) (lf 11142049619144025096206))) (node (node (lf 112710479093899) (lf 66524279136281) (lf 136905573990584) (lf 16107044928)) (node (lf 119307817394327) (lf 5436416071) (lf 3277117) (lf 119307817394327)) (node (lf 100616656707719) (lf 7852433429) (lf 3539321) (lf 100616656707719)) (node (lf 62125695688721) (lf 136904835915945) (lf 12214255651) (lf 62125695688721))) (node (node (lf 96216999387271) (lf 4094124083) (lf 3293443) (lf 16241279054)) (node (lf 10537361547) (lf 58829174300683) (lf 3162443) (lf 10537361547)) (node (lf 7046897705) (lf 53332287348761) (lf 9664380944) (lf 7046897705)) (node (lf 63225878470707) (lf 132507057627309) (lf 16107462768) (lf 63225878470707))))) (node (node (node (node (lf 1138823) (lf 133603213615283) (lf 1657386792527921232) (lf 100067235512366)) (node (lf 6493974569610265067656) (lf 11584825526706189451290) (lf 3514795) (lf 868438)) (node (lf 33537051025429) (lf 6241787981) (lf 3490127) (lf 33537051025429)) (node (lf 12416589993) (lf 66526963769369) (lf 131951059927056) (lf 12416589993))) (node (node (lf 11208302727) (lf 12685058227) (lf 134706483716307) (lf 12214452278)) (node (lf 14161207443) (lf 12685107381) (lf 3359007) (lf 133056342933606)) (node (lf 88521223381137) (lf 62128917192783) (lf 3473761) (lf 88521223381137)) (node (lf 4094042157) (lf 106994141352965631956762658) (lf 100066027552796) (lf 4094042157))) (node (node (lf 1812062219) (lf 100617327796375) (lf 16712114357) (lf 12483117114)) (node (lf 100615582834835) (lf 1679561) (lf 3522863) (lf 100615582834835)) (node (lf 1417385) (lf 63227757748243) (lf 3506545) (lf 1417385)) (node (lf 97318524510375) (lf 127558852591782) (lf 548894) (lf 97318524510375))) (node (node (lf 17043571204107) (lf 101717107974297) (lf 16443613373) (lf 786499)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 3506497) (lf 6789122479188201341064)) (node (lf 127005338427527) (lf 16443416725) (lf 83572547584016) (lf 127005338427527)) (node (lf 62126769446929) (lf 136904835670185) (lf 1335360) (lf 62126769446929)))) (node (node (node (lf 1335435) (lf 133603213598867) (lf 132507057856721) (lf 11677581358)) (node (lf 7674638256168252850312) (lf 102816351084699) (lf 3260681) (lf 827488)) (node (lf 51131384569883) (lf 15906480331) (lf 3342675) (lf 51131384569883)) (node (lf 15637749897) (lf 119311240331416) (lf 95667712540696) (lf 15637749897))) (node (node (lf 11208417415) (lf 16443187381) (lf 134156727894226) (lf 126456051843126)) (node (lf 99516339658901) (lf 12684992669) (lf 3490079) (lf 16643981418)) (node (lf 319523) (lf 53331750395921) (lf 3162467) (lf 319523)) (node (lf 15906218155) (lf 860261) (lf 10469687324) (lf 15906218155))) (node (node (lf 9597722763) (lf 100617260679318) (lf 1693419988130267224) (lf 548928)) (node (lf 1253401) (lf 1630279) (lf 3424567) (lf 1253401)) (node (lf 1368103) (lf 133055135768722) (lf 3309941) (lf 1368103)) (node (lf 96768768655502) (lf 66528037642313) (lf 827422) (lf 96768768655502))) (node (node (lf 43433863553039) (lf 136901614297241) (lf 1933500) (lf 16241279043)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 3195205) (lf 7969822190145161560200)) (node (lf 8486322021408760414342) (lf 1540279456911376406) (lf 10939924496) (lf 8486322021408760414342)) (node (lf 132503030849705) (lf 7315742795) (lf 1335382) (lf 132503030849705)))) (node (node (node (lf 1006706695) (lf 1482805) (lf 132506990543024) (lf 126455514972206)) (node (lf 1812127763) (lf 846779546229620890) (lf 3522833) (lf 16241279072)) (node (lf 720662262378037388) (lf 44535523106831) (lf 3490135) (lf 720662262378037388)) (node (lf 58827026554891) (lf 14094516378) (lf 10201186328) (lf 58827026554891))) (node (node (lf 84122371432583) (lf 31339772698647) (lf 2007157) (lf 136351656640566)) (node (lf 30238650343447) (lf 175926223011888) (lf 3260709) (lf 30238650343447)) (node (lf 1368227) (lf 132505178546321) (lf 3506535) (lf 1368227)) (node (lf 15906218125) (lf 1612345848116297798) (lf 133051376877596) (lf 15906218125))) (node (node (lf 13624270987) (lf 35737953558553) (lf 136905641238745) (lf 827456)) (node (lf 119307280507029) (lf 98531217821732469624815622) (lf 3211577) (lf 119307280507029)) (node (lf 100617059377319) (lf 6241853525) (lf 3424633) (lf 100617059377319)) (node (lf 35737416622121) (lf 132506789404873) (lf 16241279006) (lf 35737416622121))) (node (node (lf 43432789794823) (lf 1116994424628740264) (lf 3195139) (lf 15435874382)) (node (lf 32437673631771) (lf 15638012041) (lf 3342661) (lf 32437673631771)) (node (lf 3825541159) (lf 66526426882133) (lf 9664200720) (lf 3825541159)) (node (lf 1080961229026328744) (lf 1941613) (lf 868387) (lf 1080961229026328744)))) (node (node (node (lf 4764852231) (lf 7852204085) (lf 7852679251) (lf 136351119769646)) (node (lf 5570453523) (lf 35738222026781) (lf 3522841) (lf 16241279077)) (node (lf 17044242358287) (lf 1504245711217672206) (lf 3293533) (lf 17044242358287)) (node (lf 102816082649227) (lf 193520556802136) (lf 133051108442136) (lf 102816082649227))) (node (node (lf 900803498022609030) (lf 1396146124410372118) (lf 136905641320629) (lf 12482953274)) (node (lf 47830836371475) (lf 680003) (lf 3309863) (lf 47830836371475)) (node (lf 434217) (lf 131955422724240) (lf 3285391) (lf 434217)) (node (lf 1360113478899417126) (lf 128108608643239) (lf 11677319198) (lf 1360113478899417126))) (node (node (lf 95118293082253) (lf 66524816023605) (lf 136904768684216) (lf 16241279040)) (node (lf 119307280507017) (lf 5973286983) (lf 3350935) (lf 119307280507017)) (node (lf 127005875314855) (lf 14564368595) (lf 3187075) (lf 127005875314855)) (node (lf 35737416605713) (lf 128108608430249) (lf 12215148598) (lf 35737416605713))) (node (node (lf 79174434898054) (lf 4094124075) (lf 3326211) (lf 16643981390)) (node (lf 12550643867) (lf 12175328511995280900106) (lf 3342667) (lf 12550643867)) (node (lf 11879653543) (lf 66526426882121) (lf 9664462864) (lf 11879653543)) (node (lf 63225610002451) (lf 15906480301) (lf 16241279011) (lf 63225610002451))))) (node (node (node (node (lf 1204359) (lf 102816619585683) (lf 1657386792527921200) (lf 102266258800686)) (node (lf 7674566190327676371080) (lf 103916399648939) (lf 3547567) (lf 16107044950)) (node (lf 51129237069845) (lf 7315628109) (lf 3539279) (lf 51129237069845)) (node (lf 11879653513) (lf 103972048106303450790821912) (lf 133050571571216) (lf 11879653513))) (node (node (lf 10134610055) (lf 12148170901) (lf 134706483716275) (lf 12214517814)) (node (lf 12013756563) (lf 12685107373) (lf 3408159) (lf 136354877866086)) (node (lf 10805805208) (lf 53331750412305) (lf 3490145) (lf 10805805208)) (node (lf 4094009357) (lf 15436898466) (lf 102265050841116) (lf 4094009357))) (node (node (lf 2885804043) (lf 101167352135846) (lf 1117027414004367540) (lf 131953878499386)) (node (lf 100615582834823) (lf 1745097) (lf 3277107) (lf 100615582834823)) (node (lf 1482921) (lf 12470512450370236071954) (lf 3539313) (lf 1482921)) (node (lf 97318524510351) (lf 127008761233574) (lf 639006) (lf 97318524510351))) (node (node (lf 17043571204103) (lf 136901614297269) (lf 1999084) (lf 15435874371)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 3522881) (lf 7969714099905612644488)) (node (lf 127005875298439) (lf 48934106488855) (lf 85771570872336) (lf 127005875298439)) (node (lf 97318524526737) (lf 1080992019110232232) (lf 639011) (lf 97318524526737)))) (node (node (node (lf 1335443) (lf 6863008549520194945170) (lf 132507057856689) (lf 11677646894)) (node (lf 7674638256168252833928) (lf 103366643826858) (lf 3326217) (lf 15435874400)) (node (lf 51131384569869) (lf 15906513101) (lf 3359063) (lf 51131384569869)) (node (lf 8560118009301034123400) (lf 1728715) (lf 100065759117336) (lf 8560118009301034123400))) (node (node (lf 13355901063) (lf 16443220149) (lf 134156727894194) (lf 12214681654)) (node (lf 954862087519248530) (lf 851282596235411612) (lf 3522847) (lf 133057014022256)) (node (lf 352291) (lf 53331750363153) (lf 3359079) (lf 352291)) (node (lf 12685025453) (lf 958565) (lf 126454307012636) (lf 12685025453))) (node (node (lf 11476770955) (lf 1515577) (lf 1693419988130267192) (lf 639040)) (node (lf 10330573028832560988180) (lf 47834058006599) (lf 3506487) (lf 10330573028832560988180)) (node (lf 30239724216359) (lf 1744981) (lf 3342709) (lf 30239724216359)) (node (lf 96218677297294) (lf 108807456308923179341512744) (lf 15435874334) (lf 96218677297294))) (node (node (lf 25840603750411) (lf 136901614280857) (lf 16376496316) (lf 704590)) (node (lf 1269787) (lf 14027399305) (lf 3227973) (lf 1269787)) (node (lf 8486322024707295297670) (lf 1540278906820018198) (lf 95667175669776) (lf 8486322024707295297670)) (node (lf 132503030849681) (lf 7181459531) (lf 786467) (lf 132503030849681)))) (node (node (node (lf 4764803079) (lf 4094074931) (lf 132506722107568) (lf 11677810734)) (node (lf 5570224147) (lf 102816283967642) (lf 3375385) (lf 16643981408)) (node (lf 846764701413228692) (lf 1504246261309063238) (lf 3539287) (lf 846764701413228692)) (node (lf 102816082665643) (lf 53332555767837) (lf 10201251864) (lf 102816082665643))) (node (node (lf 92919001391241) (lf 1396146674501828646) (lf 13724904574675183108148) (lf 12482773050)) (node (lf 47830836387863) (lf 175926222979120) (lf 3309861) (lf 47830836387863)) (node (lf 1400995) (lf 131955422757064) (lf 3211625) (lf 1400995)) (node (lf 1433647) (lf 1612345848116297766) (lf 136349911810076) (lf 1433647))) (node (node (lf 11476885643) (lf 66524816023607) (lf 136905574121688) (lf 15435874368)) (node (lf 88520954929289) (lf 127007083520135) (lf 3277113) (lf 88520954929289)) (node (lf 96218610196615) (lf 7852466261) (lf 3449251) (lf 96218610196615)) (node (lf 35737416622097) (lf 132506789404841) (lf 16643981342) (lf 35737416622097))) (node (node (lf 43433863667727) (lf 1116994424494424216) (lf 3227907) (lf 868430)) (node (lf 10404224881745549475850) (lf 8560262142083443769480) (lf 3162439) (lf 10404224881745549475850)) (node (lf 7046832169) (lf 53332287348809) (lf 9664225296) (lf 7046832169)) (node (lf 1080961228892078224) (lf 16175177933) (lf 1335402) (lf 1080961228892078224)))) (node (node (node (lf 2617434119) (lf 7852236853) (lf 7852679219) (lf 102266795671606)) (node (lf 12013707411) (lf 35738221977629) (lf 3244315) (lf 16643981413)) (node (lf 157232243359766) (lf 1712209) (lf 3318163) (lf 157232243359766)) (node (lf 783720904639398026) (lf 193520556802128) (lf 136349643374616) (lf 783720904639398026))) (node (node (lf 1138699) (lf 101717107957927) (lf 16443662549) (lf 12483035194)) (node (lf 30238650327047) (lf 811075) (lf 3359023) (lf 30238650327047)) (node (lf 10773348927599370633250) (lf 1728595) (lf 3375473) (lf 10773348927599370633250)) (node (lf 1360113478899417102) (lf 127558852821190) (lf 12214255646) (lf 1360113478899417102))) (node (node (lf 112710479126669) (lf 66524816023593) (lf 942187) (lf 16643981376)) (node (lf 119307280490633) (lf 7047094345) (lf 3375425) (lf 119307280490633)) (node (lf 127004935774343) (lf 16443416787) (lf 3219847) (lf 127004935774343)) (node (lf 62126769446957) (lf 136905372803273) (lf 12482723875) (lf 62126769446957))) (node (node (lf 10035244958226898321416) (lf 4094124059) (lf 3350935) (lf 786518)) (node (lf 12550627475) (lf 13758980235) (lf 3359055) (lf 12550627475)) (node (lf 12416524455) (lf 66526426882073) (lf 9664503824) (lf 12416524455)) (node (lf 92487031319405306755432466) (lf 131957301805228) (lf 16241680498) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1335431) (lf 133603213631667) (lf 1657386792527724592) (lf 11677466670)) (node (lf 7674638247921714299016) (lf 103916399648923) (lf 3383707) (lf 16241279062)) (node (lf 33537051025421) (lf 6241755149) (lf 3162451) (lf 33537051025421)) (node (lf 15637815465) (lf 136903762026649) (lf 136349106503696) (lf 15637815465))) (node (node (lf 11208351879) (lf 16443154611) (lf 134706483585203) (lf 12214599734)) (node (lf 14161436819) (lf 12685107357) (lf 3440927) (lf 16107044970)) (node (lf 10805805200) (lf 62127843434513) (lf 3514795) (lf 10805805200)) (node (lf 11879686315) (lf 16242204834) (lf 10469507100) (lf 11879686315))) (node (node (lf 5033287691) (lf 101167352135830) (lf 2039929) (lf 133053390143546)) (node (lf 83573018345606) (lf 1745101) (lf 3309875) (lf 83573018345606)) (node (lf 1482925) (lf 16309199059) (lf 3195253) (lf 1482925)) (node (lf 96768768688294) (lf 1908841) (lf 704542) (lf 96768768688294))) (node (node (lf 25840603766799) (lf 101717107875993) (lf 16376496316) (lf 868419)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 3547567) (lf 7969822186296669536392)) (node (lf 6715398561535624495238) (lf 1540279456911474758) (lf 9663922192) (lf 6715398561535624495238)) (node (lf 132503030849709) (lf 1117020816129196200) (lf 1335374) (lf 132503030849709)))) (node (node (node (lf 89070240874630) (lf 8929043885775664726162) (lf 132506990739664) (lf 11677728814)) (node (lf 1204243) (lf 103366643826842) (lf 3457297) (lf 868448)) (node (lf 10478164998020038606860) (lf 15906480269) (lf 3424599) (lf 10478164998020038606860)) (node (lf 1400875) (lf 1728667) (lf 102264782405656) (lf 1400875))) (node (node (lf 13356032135) (lf 9002857885867424759956) (lf 134156727763122) (lf 131953610063926)) (node (lf 1237015) (lf 35738222010417) (lf 3178789) (lf 136355548954736)) (node (lf 417827) (lf 62128917192721) (lf 3424615) (lf 417827)) (node (lf 15906250925) (lf 1892455) (lf 10469851164) (lf 15906250925))) (node (node (lf 10403045515) (lf 35737953558581) (lf 1693419988130136120) (lf 704576)) (node (lf 10330573028832560988168) (lf 56630687948871) (lf 3522871) (lf 10330573028832560988168)) (node (lf 56628540203047) (lf 5973385299) (lf 3252619) (lf 56628540203047)) (node (lf 1450033) (lf 108807751456828358694338600) (lf 868382) (lf 1450033))) (node (node (lf 43432789794827) (lf 136901614182553) (lf 3162371) (lf 786510)) (node (lf 17044376608787) (lf 15638143177) (lf 3260741) (lf 17044376608787)) (node (lf 1384489) (lf 1777753) (lf 100065222246416) (lf 1384489)) (node (lf 132503030833297) (lf 7181262891) (lf 1335392) (lf 132503030833297)))) (node (node (node (lf 1543626759) (lf 7852171315) (lf 1085497268139327664) (lf 131953073193006)) (node (lf 3422773267) (lf 1548349) (lf 3424537) (lf 868453)) (node (lf 846764701413228684) (lf 1504246261309063182) (lf 3211609) (lf 846764701413228684)) (node (lf 96218878664843) (lf 53332555702301) (lf 10201333784) (lf 96218878664843))) (node (node (lf 110511187435657) (lf 1396146674501828630) (lf 16712114419) (lf 12482797626)) (node (lf 47832447000599) (lf 581699) (lf 3326245) (lf 47832447000599)) (node (lf 1466531) (lf 114912656949392) (lf 3309929) (lf 1466531)) (node (lf 26941189316623) (lf 1612345848116068390) (lf 286750) (lf 26941189316623))) (node (node (lf 13624500363) (lf 66524279136297) (lf 136905574121656) (lf 868416)) (node (lf 101715631349911) (lf 13423403142) (lf 3391803) (lf 101715631349911)) (node (lf 127005338443943) (lf 7852499029) (lf 3506553) (lf 127005338443943)) (node (lf 62126769446959) (lf 136904835915977) (lf 11678277678) (lf 62126769446959))) (node (node (lf 96216999387275) (lf 1531963) (lf 3285391) (lf 16107044942)) (node (lf 10537361555) (lf 1663051) (lf 3342663) (lf 10537361555)) (node (lf 3825541129) (lf 66526963769431) (lf 9664315408) (lf 3825541129)) (node (lf 1466419) (lf 16175177901) (lf 16107044899) (lf 1466419)))) (node (node (node (lf 4765048839) (lf 7852171285) (lf 7718330451) (lf 12214337590)) (node (lf 10403111059) (lf 35738221912093) (lf 3326235) (lf 15435907174)) (node (lf 157232243359758) (lf 53331750412365) (lf 3375457) (lf 157232243359758)) (node (lf 837764100167843978) (lf 193520556769360) (lf 10469228572) (lf 837764100167843978))) (node (node (lf 1812045835) (lf 101717107957911) (lf 16443662517) (lf 12483076154)) (node (lf 47830836371463) (lf 696397) (lf 3457327) (lf 47830836371463)) (node (lf 1384611) (lf 63227757764691) (lf 3457393) (lf 1384611)) (node (lf 1360113478899384334) (lf 127558852821158) (lf 12482723870) (lf 1360113478899384334))) (node (node (lf 918828892453707914) (lf 66524816023577) (lf 942139) (lf 639043)) (node (lf 119307817394313) (lf 7047159881) (lf 3440961) (lf 119307817394313)) (node (lf 100617059360903) (lf 16443449557) (lf 3416479) (lf 100617059360903)) (node (lf 35737416572945) (lf 136905372803241) (lf 12483584058) (lf 35737416572945))) (node (node (lf 10035389090457605750796) (lf 3959840795) (lf 3449251) (lf 827478)) (node (lf 12550627467) (lf 13691871370) (lf 3440975) (lf 12550627467)) (node (lf 11342766217) (lf 66526963769429) (lf 126453501706256) (lf 11342766217)) (node (lf 102816619602099) (lf 1974385) (lf 16643981347) (lf 102816619602099))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7660ec81e30c0d 0x7642b681d70ae5 0x15b6191831483b3 0x14b2359c2e90591) (w 0x1584251452d8ac2 0x47435bc4dd0d6b 0x1a341e486948d73 0x1af62b084dc8d77)) (q (w 0x139235fc09f051d 0x120c27144e5890a 0xa3a360c4ab056a 0x15542a946c381da) (w 0x1134363c4df0d8b 0x12142ac46c9856a 0x12f2365c4ad089e 0x155429046cd8ac2))) (q (q (w 0x113c1cf85538aa6 0x1b4635a851e8d9f 0x15842a846d38242 0x13c428e84b48dab) (w 0x14c236bc2c1027a 0x1af425e45318902 0x1b5636a84c88d7b 0x1aca36cc18107d1)) (q (w 0x120c2ab46b38612 0x12b624284ac8db7 0xa42248c5270921 0x6f407686dd831e) (w 0x121c25184bd023e 0x3140af82488947 0x1b7e0eb82b4897b 0x1b8625f85410951)))) (q (q (q (w 0xad41cf84490811 0x112626e851f0a7a 0x14f609b820b001d 0x1b0a371c2550469) (w 0x2cc09046c3852e 0x1b9e21b842e8dcb 0xacc374c6b70241 0x1bb615386348dd7)) (q (w 0x1492377c5eb001d 0x1bce27186f18a4e 0x140a37ac5410a01 0x11fc26545038a4e) (w 0x132e368839c88ff 0x3a26bc55f09ad 0x17bc00745e38bc6 0x177e2ef800e8bdf))) (q (q (w 0x12fa37bc161038d 0x158426444bf8902 0x1bee36a82388df3 0x113a36dc6db089d) (w 0x1be426e46fd8d8e 0x1332380c2390dff 0x12ac11c87038906 0x143e2aa850e8e0b)) (q (w 0x1c261b58707894e 0x129a286c5610a19 0x1c0c11d470b88fe 0x176c00747038956) (w 0x121624284c28bb7 0x13fa261c6db0a25 0x95434444ff8a1e 0x92a36dc64f0c4a))))) (q (q (q (q (w 0xddc319470d82c2 0x147a387c6270c4a 0x120c25547118a1a 0x194412a86948907) (w 0x157425844ab8c4e 0x1312269c13d09a6 0x11de25981fd08ee 0xb02262c5eb0291)) (q (w 0x11f425b45eb89d2 0x10dc22c447d827a 0xa3c02a828c896f 0x1bce37982b28e27) (w 0x13f238ac4370859 0x158628f84fd8ac2 0x10dc22a47178632 0x1c6e37a84a88e33))) (q (q (w 0xf0a38ec3f50825 0x48238fc15707aa 0x5841e147218e12 0x1c960b081cc8e47) (w 0x1c9e2d9829b0c8d 0x982360c6c10241 0x175c00744d389a6 0x179e2f3800e8baf)) (q (w 0x722112c2250159 0x1b8409047298336 0x4cc0b4472b837e 0x1cb60c0841482d3) (w 0x104c20882eb07cd 0x173407985ac8e5f 0x81412345ad8c82 0xbbc20a47318186)))) (q (q (q (w 0x120429f473385d2 0x18341bb861a8e6b 0x1ce60ea82b48e6f 0x20e02680510105) (w 0x1cee1108229051d 0x11ba39ec4dd0561 0x4257873f8ab6 0x6440c98741827a)) (q (w 0x64e1e3844c8323 0xaca3a1c383089d 0x23a2c1bd0d7a 0x8da237c47108de) (w 0x1142238c4870992 0x67a243c2390daa 0xa5c15844c9834e 0x94c12a859c8dab))) (q (q (w 0x180c12a86068e8f 0x1b7614b86dc8e93 0x1d0a3a5c259089d 0x95415a474384b2) (w 0x1d3e14d864c8e9b 0x13823a8c1e30c99 0xad4240c53f0902 0x1d4e14b84688a7f)) (q (w 0x9542e047558866 0xac437f82368eaf 0x1d6e21984688eb3 0x1d760d481ad0391) (w 0x11ac232822d0889 0x14e62af85388ebf 0x72a1a5c35d0695 0xfcc235476183d2)))))) (q (q (q (q (q (w 0x141a3b2c2970ec7 0x156c27c45078ab6 0x1d9e1e3845089f3 0x196236ac6d5051d) (w 0x7542c14769882a 0x19720ecc1d90c2e 0x1554297476b84b2 0x1bee37d844c8a5f)) (q (w 0x103c209818707cd 0xd7c17882c887cf 0x1dbe0a182748edb 0xa523b8c37d089d) (w 0xf1c22d477383ee 0x1dde11082708eeb 0x8da3bcc4bf0379 0x1cfc274477b88fe))) (q (q (w 0x19e2274c2c10002 0x4fc007473f885e 0x1df61d0842c827f 0xa523bfc2070495) (w 0xa5c2354781840e 0xe601c82c88f07 0xe6a3c2c2e505ad 0xcbc1cf46f38de6)) (q (w 0x1e2629385428f0f 0x1e2e22a818908b1 0x1d2411b86ff0569 0x1bfe30186070c36) (w 0x107423bc4770279 0x1c1c1b4478d842e 0x6c41fe478f823a 0x11a4232830b0f23)))) (q (q (q (w 0x1e5605a811c8f27 0xf0a3cbc2070861 0x4823ccc2eb05c6 0x11123cdc2370e16) (w 0xac23cec227084e 0xf4420a46fd8dfa 0x1e86388839e8f3f 0xf1c20a47a386d6)) (q (w 0x97c15a8451039e 0x1e9e02b82fe8f4b 0x1ea6113822d0519 0x47c368c6d1073d) (w 0x1eb603483250f57 0x1c223d7c0f30239 0x1ec63ca80b506f2 0xc52292c7890a49))) (q (q (w 0x4823c4c39f0ac2 0x7dc11b47b38e36 0x1c2e38582368f6b 0x1b4408e47b7823a) (w 0x1eee19184028f73 0x304384c7090239 0x56c1ea83be8f7b 0x1f06190839e8f7f)) (q (w 0x9223e1c3230c2d 0xb023e2c15904ce 0x1f1e18f84f389e6 0x1e8a3e4c0ed0239) (w 0x149c28947cb816e 0x133e27384ce8a27 0xe6a3e6c323080d 0xac0b447cf86de))))) (q (q (q (q (w 0x4723e8c245048e 0xd1c16447d38182 0x13c428e854a8fab 0x9223ebc2c1086a) (w 0x143c1b447d98306 0x5f422d47db8a42 0xb023eec3d9077e 0xbc16b44ed89da)) (q (w 0xf123efc3bd077e 0x115236cc3bd0db2 0x10dc232445587a2 0x1f8e0c083e48fc3) (w 0x112a278c4f10581 0x12a408f47e58aa6 0xc64280c5010a82 0x2d43d147e780d2))) (q (q (w 0x1fae06082368fd3 0x47a3f6c31d073d 0xac12247ef80d2 0x27411247f1848e) (w 0x89609c83a4813b 0x59a108c1370421 0x4cc0b641678266 0xe9609c83a682db)) (q (w 0x67a107c137041d 0x4d40ce419f826a 0x5ae099816a833b 0x1322106c1370419) (w 0xeac1e643a7826a 0x10d61d68434879b 0xbea169c2b705a5 0xeac1e742fb8572)))) (q (q (q (w 0x7f609781fc879f 0x5421a2c2bb0689 0x4c41d141518256 0xe8e06287c48263) (w 0x642264c3ad0f19 0xde43e54191825a 0x11e623c80008f1b 0x223dc47b0001)) (q (w 0x11d4000447388e6 0x11d6257813c8003 0x4f2257c4b10279 0x12d409e44b18966) (w 0x12ce27582c0827b 0x1282160c4ef0581 0x155424b44a18abe 0x123e2a0848e892f))) (q (q (w 0x124a24cc5270931 0x139c24d449389ce 0x12d62ad852a8937 0x151a273c55b09e9) (w 0x157423944eb8aba 0x12be2ae84ae88e7 0x2259c55d0965 0x153c27640018a9e)) (q (w 0x122e29d848a89db 0xb02258c53b0961 0x147428d42c18a76 0x11e628e847889df) (w 0x1232278c51d09e1 0x136c24f448d89b6 0x11ee26d847a893f 0x3a099c133001d))))))) (q (q (q (q (q (q (w 0x4a400741398272 0x4d609a800e8253 0x3a09bc137001d 0x17c400741418282) (w 0x13d62dc800e89b7 0x3a28dc5fd001d 0x1684007451d8bf2 0x14ae300800e8a4f)) (q (w 0x3a29dc5f5001d 0x1c0a4400f8ad6 0x2e0058148800f 0x4c2006c00d0291) (w 0x1e72098c3a9057a 0x4bc264414986ba 0xdec1b984f08753 0x2c00381368993))) (q (q (w 0xa3c0d4819c8a83 0x11e42634547852a 0x1326264813c898f 0x153e216835d0861) (w 0x11a2280c5010635 0x11ea2aac4650f22 0x156e09080bf0176 0x101a21cc43908a9)) (q (w 0x73c159455d8e6a 0xad436384508abf 0x104c20781cf078e 0x3400385d68ad7) (w 0xcf421745a18016 0x52c1e145b983ee 0x7dc3be45f1878e 0xeee1dd82448beb)))) (q (q (q (w 0x3fc12281650bad 0x139415845f9840e 0x180635b82b08bfb 0x184a363c2a708d1) (w 0x2dc1b446d98db2 0x11941f984028efb 0x1e7601381328f23 0x113a29bc4f10a6d)) (q (w 0x15443e2c2b10eaa 0x145428684e50f97 0x12bc29a83cc8fe7 0x1fde22e86148feb) (w 0x1b623fcc7f306d1 0x1e9236cc2cb059e 0x129c35a86c509ba 0x1ff622085548ff7))) (q (q (w 0x1f4a3fbc7f70c31 0x120420447ff81da 0x6c1694481856a 0x5e60bc83cc9003) (w 0x200618b88010629 0x112c228821b0869 0x200e21f842c8437 0xc54023801708f5)) (q (w 0x2541a240178632 0x142a402c36706d6 0xdac04a8345002e 0xc2c17f409586ce) (w 0x112c0bc844e900f 0x2026259853502f3 0x13b627685190731 0xc6418a804705f5))))) (q (q (q (q (w 0xbee2fe8528808f 0xe7a28cc03d08dd 0x5c27d45fd8de2 0x106c1b44017808e) (w 0xf1417383be9017 0xa54152819c85cf 0xbfc185839108d6 0x2bc256811c8723)) (q (w 0x594227877f0ab2 0x3f42fc85d7049a 0x10cc1c8839301da 0x175e2dd8207085e) (w 0x7dc20981cf0dfd 0xbfc18583910612 0x10bc14384688bf3 0xc7c1a888090866))) (q (q (w 0x1e3c3dc839b0642 0x129c35a86c50a3e 0x17e41c980ed0f92 0x18442eb86030182) (w 0x118430283af0c12 0x1cdc3fb85bb0c2a 0x17e61ff861b0c1a 0x181c3a480c10eb1)) (q (w 0x7dc10382970c06 0xe4c02b82950522 0x118430285f901fe 0x18343fb85bb0c2a) (w 0x1b643c445f98c36 0xe443c982c3084a 0x1cdc30682f705fe 0x1ee21c8c6170646)))) (q (q (q (w 0x3041c8839301da 0x118430285d70c06 0x1cdc3fb85bb0c2a 0x185c191861b0c1a) (w 0x1d2437e43918bf2 0x10cc10382970c0e 0x15c3c982950522 0x17e41c880ff0726)) (q (w 0x18143fb87370c36 0x1fca1c8c61508c2 0xda42ebc6070e92 0x99c06345f98182) (w 0xc0ad877f048a 0xa94151819d0b42 0x1846103828f052a 0x109e2348427051d))) (q (q (w 0x16ec30885f90c05 0xe4419e8349071e 0x1fdc39b860d0c36 0xe4630a84610c0a) (w 0x17e630284610c29 0xe442fc82250f2d 0x175c1b545f98fee 0x16ec2fc86030182)) (q (w 0x184c16787370c36 0x1bca2fcc60d0722 0xf8420746118536 0x118c18e85a107ce) (w 0x10b41cf82a50546 0xe7c3e18207051e 0x89423086050bae 0x1fdc30d838f0c2a)))))) (q (q (q (q (q (w 0xcf41b3850f0a42 0x184c16787370bf2 0x83a1c8c60d0722 0xf9e14a82910446) (w 0x10b22ebc4cb0239 0xd9a2fcc43f0406 0xcf41b3461b859e 0x1bfe10382448db3)) (q (w 0xac21c8c3910c1d 0x1e9c14a47378eaa 0x11c27c85ea8e93 0xf3e29b83ce89f3) (w 0xdb229bc3f508c9 0xb223aac3430176 0xb943ef479387ba 0xe1c16447a7877a))) (q (q (w 0x8a42d047c38712 0xf1c22987908f93 0x2026152846a8fbf 0x203622182a308d1) (w 0x203e14880a5041d 0x11ec27d4811851a 0xc64023806f00e6 0x92a023c2cf0eaa)) (q (w 0xc743cf44fb840a 0x204e155846a8eab 0x180a40ac26908b5 0x9a4137858b016e) (w 0x205e18e84148b17 0x11a240cc3490861 0xbfc1c9481b8362 0x17f62fe8542903b)))) (q (q (q (w 0xf4430b83230fbe 0x81c14747df86de 0x8dc06085ba903f 0x9340fb82070c06) (w 0x8dc2dc83688b77 0xac426e86f90a1a 0x181c2c582690c06 0x115c12682290b42)) (q (w 0x11a414b81b10fbe 0x10dc1b7860f0fc2 0x162e1c887f70c1a 0x1f841fa856d0c2d) (w 0xbbc1d982c907da 0x18142dd8457078e 0x133c37a853108c2 0xd6c1b385150a22))) (q (q (w 0xb3c215842d067a 0x18342c58613044a 0x1fdc1b784370c2a 0x119a1f6c60f0722) (w 0xfd43f0458b87ee 0xd1c2dcc2c90b43 0x11a40d887c88b77 0x10dc3c584590fc2)) (q (w 0xe461c887f707da 0xb221f2c18707c9 0xde43be43ed8882 0x18163fe82c88c07) (w 0x156e08f80f10ab5 0xe6a307c0af0241 0x78423e45538aa6 0x304090461383ba))))) (q (q (q (q (w 0x115c0c184148c2b 0x1df6165836a8c2f 0x100a2a5c4f10a95 0xddc1cf45fd8bfa) (w 0x1f7e3f2839e8f93 0x1d7e16383f50ebd 0xf643f2c26f08b5 0x1ff60a183fc8fef)) (q (w 0x1022163c2c707f9 0x149619787870a4a 0x182a3c8c4330f21 0x110c22c43918722) (w 0x2086059879a8c17 0xfd42328453081d 0xe861d083b49047 0x209601580a30265))) (q (q (w 0x209e0e581630449 0x6f2414c19b0521 0x97c319482b831e 0x20be294839c905b) (w 0x11d235ec6bd0379 0x1c72418c1d103a6 0x74c09e471d8662 0x2c2ed483383a2)) (q (w 0x3ec1484835801a 0x20d60038834906f 0xd7e1af835b0855 0xf0a41cc0790395) (w 0x88c234483b82ae 0x72c1d381cc907b 0x1c8605a8720874f 0x86a2b0c561062d)))) (q (q (q (w 0x82c147421b8a96 0x20fe0c0816a8a97 0x176c40cc53d1031 0x210e0ab81c69083) (w 0x29614880a50519 0x6fa422c1ad0825 0x212624288478296 0xf141e3814b090d)) (q (w 0x79c3974487877a 0x1c0415a472f8286 0x212e05081368e03 0xf9a426c1a10e81) (w 0x58412443e78336 0x4d409981cc909f 0x1c06129870090a3 0xef41e2818102cd))) (q (q (w 0x8ec0c7877282cf 0x9c01483c48ee7 0x21561fd846a90a7 0x215e03580750acd) (w 0x215c2e280670aed 0x2166167831890af 0x17f242dc3270811 0x15841cf45fd8646)) (q (w 0x217616787208ac3 0x16a242fc0c106d1 0x218631c85c501e6 0x19142e880f30b61) (w 0x2196060879a90c7 0x1932433c323062d 0x100c202832303ae 0x193403a85c090d3)))))))) (q (q (q (q (q (q (q (w 0xd9c20f83b290d7 0x2c003851a883f 0x2c00385de90db 0x4d409981c68bbf) (w 0x1e72437c00b000e 0x1e760e481c7009e 0x1e722efc00d0bbd 0x344374871814a)) (q (w 0x21c6438829090df 0x2c27a4873832a 0x178a43ac00d000e 0x66c0038877801a) (w 0x2c43b4879832a 0x3141254877800e 0x154c227487b82be 0xa540d4828e8aa7))) (q (q (w 0x21fe17382d690fb 0x220632a82cf0c9d 0x71a441c2290519 0xf12442c18302fa) (w 0x83c14648878596 0x222e15288109113 0x1cba40dc81b08c9 0x1d74148472f87ee)) (q (w 0x884441475d832a 0xc9419786768443 0x223621b84669107 0xa32447c2cf0c45) (w 0x58c0e548918546 0x55441c489390a6 0xbac2058334912b 0xac0e5440b861a)))) (q (q (q (w 0x22664258897804a 0x1f8a44dc249048a 0x1f8e22b845905de 0xce619c82c30675) (w 0xa3a19dc3770d9d 0x89c11687a900aa 0x6ac0d781c6913b 0x2286191839c913f)) (q (w 0x228e0e58051033d 0x60c0be8143110a 0x75c1e48404914b 0x7bc0f88874914f) (w 0x20de15388369153 0x1cd41598765080d 0xe7c294852309ca 0xb8400a80309157))) (q (q (w 0xc94040839f0632 0x22be1e88410915b 0x174a458c3f708d5 0x11842e748b388be) (w 0xa9445bc5bf116b 0x119a45cc3f708d6 0x174a233c4430546 0x173c21b88bb88ba)) (q (w 0x173a45fc78b117b 0x205c1cf48c188ba 0x170415884e30de2 0x11a41268183052e) (w 0x230e1b783df08ae 0x230a460c8c10ba5 0x21d445f85c9117a 0xb2245ec8b7101a))))) (q (q (q (q (w 0xaa423448bf8666 0x23161ec83be9187 0xfa2463c2011005 0x116c2ea48c98586) (w 0x163a465c36f06ee 0x165a466c64906fa 0x1a522cbc37706fa 0x165e2cb859d06f2)) (q (w 0x1a2433e83830b29 0xbcc04345978b2e 0x1a3c1bc8598919f 0x166c1bc869291a3) (w 0x235602881c691a7 0x92412280a10421 0x235646a81ca91af 0x23660c381810395))) (q (q (w 0x21ba46dc2cf0f45 0x212a46ec22502ae 0x212e14782910336 0xeac15b82cd079d) (w 0x1d8e3b18406879f 0x119246fc323073d 0x342a048e1887a 0x238e1bc87e88a83)) (q (w 0xf9a1e7c2cf079d 0x6ac1fe43e78012 0x239e17c846e91cb 0x23a62b283250b51) (w 0x72a1dbc2cf076d 0xb9c1f448eb8296 0xc9c33742e7877e 0x3442843e98af6)))) (q (q (q (w 0x2c006852a91db 0x21fc1e248ef800e 0x17e187805e90ff 0x4e2478c1ab0519) (w 0x23ce003800b001a 0x4ca47ac1ff0a81 0x23e600588f7801a 0x23ee2c283270cf1)) (q (w 0x11ea258c4b109b1 0xdb226cc0f101de 0x7b40e448fd8a26 0x2406103828c91ff) (w 0x81c37f802b048d 0x56447a82469207 0xb1c22249058056 0x922163c46908d6))) (q (q (w 0x116a483c027004a 0x732175c2eb05d2 0x6bc235490982be 0x912486c2c71217) (w 0x56c47a490f82c2 0x21fa488c2470492 0xc7418c491382b6 0x245e07e879c922b)) (q (w 0x25248cc2cf0b89 0x1f3c22d4095859e 0x99413488f28f9f 0x2476151828e9237) (w 0xc1c0d281770dad 0x20415982b5073a 0x123c26e851f00fe 0x12a435a837506e2)))))) (q (q (q (q (q (w 0x1a419287ef0f5a 0xb841b886d6923f 0xe7418381a502ee 0x20415982b5073e) (w 0x123c26e851f00fe 0x14ea040c4a90d6a 0x696006800b000e 0xb8613381530491)) (q (w 0xc1e00680070269 0x3400580070bcd 0x10541fa83369243 0xfd423543378822) (w 0x115a491c4410592 0x11743214925886e 0x1652494c45f124f 0x17ba495c0c10166))) (q (q (w 0x24b6005800d000e 0x24ac2c680b50c49 0x24be005800e9257 0x1a92498c00d10d9) (w 0x1b4a499c633029e 0xc6a49ac8a100ea 0x24e6167893780ea 0x213249dc0c10471)) (q (w 0x1160df81bb008a 0x14fe0eb853f114d 0x1b8c1da84330be9 0x1b1423f852f089a) (w 0x14142568614876b 0xaca297c0751272 0x94c15845f583ae 0x229e48282488dc7)))) (q (q (q (w 0x24e622f843f0d25 0x8b444e86bf0265 0x8ac12282470056 0x1d4395402b844e) (w 0x24fe22f8692927b 0x51c44e819d0f51 0x1b0244ec9390c7a 0x19f249cc1d500ce)) (q (w 0x7ca4a0c5c90182 0x2160448085030a 0x226136826f1241 0x1dba0c2c207085d) (w 0x58444f41f3828e 0x227e0aa81ca8edf 0x1312453c0c5114d 0x1f024a1c1e503d2))) (q (q (w 0x31412447c18702 0x1174343494582ca 0x2c1528712928f 0x252e03c86ee9293) (w 0x1ca24a6c45f0d0d 0x214c43f472980ee 0x1f040a783cc929f 0x1b143788235089a)) (q (w 0x137426f84e30df2 0x254e1e8845692a3 0x1312462c1571189 0x216a4aac1eb03ce) (w 0x1840e5485b83c6 0x2566451884292af 0x11ba4adc14b038d 0x10e4164495d817a))))) (q (q (q (q (w 0x1e7c19883330f86 0x138439a87628873 0x257e21b84688f3f 0x258631d84610d05) (w 0x20fa4b1c37f09e5 0x1ad408f483f804e 0x1ad413f811c92cb 0x129c13c877a84ff)) (q (w 0x13723bdc27d023a 0x1f0c22d496784fe 0x9bc1fa83df12d3 0x25b6054811492d7) (w 0x64a4b7c3d91249 0x8cc09049718d8a 0x95c0a6823492e7 0x95e05c895c846b))) (q (q (w 0x171a4aec1cf037d 0x1b840de49759256 0x12cc28b838492ef 0x10541fc8792870b) (w 0xcc445f43f98826 0x9221fcc3f90a2f 0x137405786cd108e 0x1bba3c9c2b30dd6)) (q (w 0x235444c4847912e 0x213e0b0884f048a 0x131244cc8d51135 0xf9244dc26304ce) (w 0xf9625b892505de 0x10d23bac36f0ee9 0xd56226845106aa 0x22fe1e983330829)))) (q (q (q (w 0x10144bcc3f30fc1 0x116a4bdc925078e 0xf5e13583d70712 0x9124bec36f096d) (w 0xac24bfc2230452 0x754379498184aa 0x7f626381fc8de7 0x6f2263c1d50e99)) (q (w 0x171236ec2b30dba 0x1bc430a839f064a 0x1d3626e84e30d6a 0x9240c7814b0371) (w 0xa5c07680af0522 0x12b4159811f0242 0x22620dcc4e5090a 0x4cc125498382be))) (q (q (w 0x23d400680070016 0xddc192867a930b 0x176a4c3c39b073a 0x42c158498980ee) (w 0x1bc426e87d30736 0x262e26686f90906 0x2fc05d80f108f1 0x3d24c6c121023e)) (q (w 0x19ea000c001093a 0xa5224ec61500ea 0x1b840e0498f81fe 0x2bc0c786e18242) (w 0x91412382950296 0x61619e81849323 0x264e0d881ab0521 0xb343e083210e2d))))))) (q (q (q (q (q (q (w 0x265622e86aa8e2f 0x18ba35bc6b7023d 0x142a4cbc83507be 0x2641a280f5093e) (w 0x15bc192862281eb 0xadc15d836c893f 0x6dc0e583909333 0x6de0e780610296)) (q (w 0x7f6097809703f9 0xe4a4cdc1df0569 0x147c17b850d0db2 0x1f4a36cc39f0f12) (w 0xa82385c0c10e16 0x19c37542a18962 0x1e2625687d28963 0x11d24cec03501cd))) (q (q (w 0xabc3bc499f849e 0x1cc00049a18952 0x1f0c22c49a380de 0x6c40d688ae934b) (w 0x1e6c4d08614934f 0x22524d0c0c100ea 0xc843d149a983d2 0x702166c2cd06ea)) (q (w 0x12c24d5c14b0092 0xddc1cd44b183aa 0xe6c1bb8586935b 0x23a43e449af930e) (w 0xc8c2c145b58b6a 0xc62441c8830aee 0xf6449648e986ca 0x26ce1ec83c29363)))) (q (q (q (w 0x1d624dac1b70c29 0x7224dbc253016e 0x233a4dcc19503ca 0x14bc31742eb85d6) (w 0x2192297c6770d42 0x20b42c648cf80ea 0x1dac2c8482d8e8e 0x2dc2c4476b8e8e)) (q (w 0x1d409049bb9256 0x72a4dfc0b5137b 0x72a4e0c1e902a6 0xc1a3ecc1530fb2) (w 0x9b422c43078016 0x240ce49c38886 0x257c235820f0356 0x27405080e6938b))) (q (q (w 0x1e2c25b8441041e 0x271e4e1803504de 0x23ca4e4c9c30a82 0x272e21b87150f16) (w 0x4d24e6c1d70c5d 0x273e3f8828d0e26 0x274615282a31259 0x113a4e9c1a10379)) (q (w 0x1d6e26f86c50eb6 0x15024eac29f0279 0x1ce24ebc1ef03e2 0x75427281b9049a) (w 0x276e1d1800693b3 0xad210bc21703f9 0x26d627284ad136a 0x277613382631309))))) (q (q (q (q (w 0x91a478c2a511e1 0x75c34849dd93ba 0x20344e2828e93bf 0x49c41b82a701f6) (w 0xacc14b895e938b 0xf1c202854509ca 0x75c21b83f308ae 0x27863838614880b)) (q (w 0x184202862f10be 0x10ac187833d010e 0xf7c0c3822507fa 0x38422b840b07b2) (w 0x27242a0836f01be 0x48c21b82031036 0x16bc22e85b293c7 0x51c0d5880e8b67))) (q (q (w 0x240ce80a4901f 0x203c2348443041e 0x279e053839293cb 0xa1c1fe820f0616) (w 0x27964f282a50546 0xfd41fb87c31391 0xe4409189e313ca 0x19d422e867893c7)) (q (w 0x14bc455832313d3 0x59c0b6818d039e 0x103c0028391074a 0xe4c22982f70d66) (w 0x3843c2854108ca 0x27241b7838701be 0x1407e80a71012 0x278c23387e1041e)))) (q (q (q (w 0x89206fc9c50246 0x272c47980e112de 0x1c54217838f123a 0x6720b6c8f1086e) (w 0x115a297c28d0e26 0x21a419183c70112 0xacc2708735080e 0x117435646b383ae)) (q (w 0x117428d47858d4e 0x25240068007034a 0x1e141fa89a504de 0xa5c15184630d66) (w 0x23c41f983910a5e 0x37e06f816d0d67 0x219c20383eb0c59 0x27a403a83230c2a))) (q (q (w 0x138435a84fd0e6a 0x20260eb82b309ba 0x25261ef81f10821 0x25be0d2845d1261) (w 0x202640487851292 0xf641e1836f0ef9 0x52c0a786730fee 0x3b414a818f0376)) (q (w 0x188c49080c10fa6 0xc641b2839e8377 0x6ec03a83230242 0x1b3427e850d0de2) (w 0xacc26e84e30d6a 0x252433b41bb83ae 0x1f84404477d9242 0x119c2358297054a)))))) (q (q (q (q (q (w 0x37e1c889c501be 0x249440d83d910ed 0x195a4e5c4370406 0x272c4f1c65b08ba) (w 0x8ec126814f0caa 0x11fc06081f710ca 0x27ae30f8615094e 0x21ac4f5816d13c5)) (q (w 0x27ac3f089e293d7 0x26c206fc39101be 0x10dc10189251036 0x1a4c22e868e9363) (w 0x53c34689b113d7 0x7dc432823b049a 0x1854253847f1282 0x26c633780750c4e))) (q (q (w 0x5b64d8816d13d5 0x2744159894913bd 0x13740b6846b052e 0x189c03a86150d6a) (w 0x271406f86510cde 0x10142e840df8722 0x206c4e488bd01c2 0x203a070c123086e)) (q (w 0x22f44f2416d854a 0x22aa070c0e102da 0x23020b6c1d70646 0x3861c880e10fc2) (w 0xdd41b883970dad 0x22841278251053e 0x1bc436f82b3073e 0x101c2a2854309ca)))) (q (q (q (w 0x22f42e881d70646 0x170c2db83f311e2 0xf1c46545438b96 0x1bc42e5c409073e) (w 0xacc27084e30e6a 0x174413781d70646 0xa5c15288bd10ea 0x3842a1846708d6)) (q (w 0x17042de85c50b3e 0x271409180df0b92 0x264c23540df8722 0x150e15288b081c3) (w 0x1bca2cfc96b1291 0x9542b746d7852e 0x15c0ce46f38b0e 0x11ac0a489930726))) (q (q (w 0x3ec455c469051e 0x1cfa465c837054e 0x113c19e84210866 0x7dc28a855910be) (w 0x262c11c8237136a 0x16a4060825506ee 0x1cfe2e286230cf6 0x1276319849d0ba9)) (q (w 0xc8c2aec55d0951 0x262e357849d03ae 0x18bc3e982550d95 0x26c61bb816d0ba2) (w 0x1ad43e9816d0ba1 0xddc12a82b109ba 0x277e0b6862e936b 0x10cc2348297136a))))) (q (q (q (q (w 0x26c61bb80ed1362 0x75c191879f0dbd 0x26d446785d0936b 0x1b340de48cf84aa) (w 0x1d40eb83230892 0x7dc46785bd0c5e 0x1126148828f031e 0x1744467c0750c29)) (q (w 0xac426e86b502da 0x277c0b6c37704aa 0xddc4d88449052e 0x262e1f9898b0893) (w 0xd40f883d50319 0x23bc126814b1266 0x7dc10182370476 0x22fc16449338c66))) (q (q (w 0x10b40e78347044a 0xa5c23186eb085e 0x117435889330a5e 0x1d406084a708fe) (w 0x18cc2ea86ab093a 0x24ce1fa83f70722 0xc7416483e10829 0x22a410786cf087a)) (q (w 0x11a43d488750866 0x3b407e828b0e16 0xe4a4efc1f706ee 0x52602b84690292) (w 0x277c4f2c291033a 0x205a4efc52f04aa 0x7c440bc39f078e 0x1c362851f0896)))) (q (q (q (w 0x1ea425386b50866 0xa2c08f84690bb6 0x16f407680ff01fa 0x277c2de807513ca) (w 0x277e1bb83910a5e 0xc7420a88cf1151 0x1bc4228839f078e 0x137c27186b50d8a)) (q (w 0xddc12a82b109ba 0x233e22e86309153 0x27b61c78287085e 0xf5411287d50855) (w 0x3bc23c47d587c2 0x47c12d883301e2 0x139425682b10566 0xe7c36c852905a2))) (q (q (w 0x18c43ea8415063a 0x1d40f889ed08ba 0x16f42d1862d106a 0x22a431485d90c42) (w 0x277c14b82a308c6 0xfdc1fa893306ee 0x232c1c8873f1316 0x75c3c186ea8fab)) (q (w 0x175435780750182 0x112639f84490c66 0xc741ea88590d49 0x23bc0e784130822) (w 0xa5c15282a30dd6 0x30425486f508d6 0x18cc2ea849d00ea 0xa5c15188a8893b))))))))) (q (q (q (q (q (q (q (q (w 0x13f442c478388d6 0xf541cf862b0a3e 0x24ce2098411063a 0xa94151883503e2) (w 0x1e0c2de807508d6 0x112439f849d06ee 0x27b646583910faa 0x10d410d813b0799)) (q (w 0x152429a81790836 0xc8c18f82c10966 0xe7c1cd8351059e 0x143c28f885f06d6) (w 0xddc25386b50d8a 0x187c06086150e2e 0x1704326886b0cba 0xe444f686530c96))) (q (q (w 0x1c4c478819c886b 0xa5c2a4c46b051a 0x7dc35a84dd0562 0x1d4060879b0c2a) (w 0x194433786270956 0x232c09384350b92 0x201a06fc39101be 0x11ac1a5839300ae)) (q (w 0xa9c07d846912be 0x10144f44435906e 0x23d4297480784d6 0x19dc41bc59f0a86) (w 0x1e12403c391100e 0x47c254873510d2 0xf1c4b4486980ea 0x3b448088c110d2)))) (q (q (q (w 0x9ac4c981ab07f6 0x75c3e6486987e6 0x25a44ed851c92d3 0x47c40684a90e6a) (w 0x9ac39880ed01fe 0x6e42a249db80ea 0x27b603a81d712d2 0x15c234834b0725)) (q (w 0x15041d189ed0a3a 0xa44147820703fe 0xfcc135873113b6 0x174420288c08697) (w 0xd2e13588690696 0x21a60ff859f0a81 0xe4440388370695 0x9240c08984900f))) (q (q (w 0x118c22c845701b2 0x9ac40382a50546 0x1cd44bd89e8900f 0x1df40eb82b309c2) (w 0xe7a3bec46704d6 0x1cd437884090eea 0xc8c15984e109c6 0x1fc428e477583ae)) (q (w 0x1e1228ec0ff050e 0x1d428e8991040e 0x147613587310ba2 0x2c41bc1330489) (w 0x252447a89db800e 0xa943be87750a3a 0x201c233846b052e 0x119e1c8826b0e62))))) (q (q (q (q (w 0x195c480845d0cb5 0x81c4f1477d8356 0x229a4f7c713100f 0x27bc2f148a784d6) (w 0x9ac398877d114e 0xf1c2fe865893e3 0x116422b859f06de 0xa94151846310ee)) (q (w 0x27c613583f313e2 0x178c07f88071321 0x27c423582a5114e 0x119c2e0864d10d6) (w 0x119e1c8826b0e62 0x17bc22d890705d5 0x6bc07f87c30c0a 0x264c1fb81b307f6))) (q (q (w 0x27aa175c26b0e62 0x17bc3898605840e 0x201e1358731114e 0xbae40382eb08d5) (w 0x167c34881d70f25 0x1d4175829713a2 0x119c2e486510cde 0x9ac3988435024e)) (q (w 0x1042175c39101be 0x3842a0446792d6 0x201e15280e1851e 0x4dc0198907010d) (w 0x240422282c5066a 0x23c40d983fb035e 0x1cc40a381ab0a86 0x4fa19ac46b08d2)))) (q (q (q (w 0x9240ff8541120a 0x117429d48a7848e 0x4e43cb853b8a36 0xcd445380c5120b) (w 0x229e398838f01fe 0x229e45388ab0521 0x3fc14387f11209 0xcf43ed48ab871e)) (q (w 0x89418e8797073e 0x56c0268051010e 0x24842f3837702f6 0x1d44c847db8cf6) (w 0x173418e88da93d7 0x1440bd815b010e 0x13d443a8377009a 0x3543ed89eb0baa))) (q (q (w 0x240c1238295015e 0x13639882070dfe 0x1a7a028c9950d61 0xb3c043c6a308ba) (w 0x1e1420a831d0db2 0xfcc4f6805106ee 0x14a41cf46d99182 0x1e140eb83230372)) (q (w 0x1b64208805106ee 0x56c0c088c100ea 0xa94124898502f6 0x106c35146d98546) (w 0x112c1b58369059e 0x6341e3805106ee 0x129c0e786c50a1e 0x230403a81210dd6)))))) (q (q (q (q (q (w 0x23d4028c3a51226 0x2bc06a80c50486 0xa9414b89e90db2 0x230206ac7311156) (w 0x13406a89e913d6 0x229c15282a31156 0x11aa06ac7310722 0xe8c3f888f50efa)) (q (w 0x106e39889ef0bc6 0xa8c455804d13c5 0xe4406a841b054a 0x1cc417588cb024e) (w 0x3fc19a404d81be 0x3560a3814301c2 0x1c4c07f81490521 0x52649683a30bde))) (q (q (w 0x227412380d1045d 0x1cc406a814903fe 0x22ac30289ea81a3 0x172433780d101ab) (w 0x37c1c88731009a 0x13617588cb024e 0x19ec33b853f0ce5 0xcec32e40d18c9a)) (q (w 0x5263c28323136a 0x1a54348853f0d19 0xb9c06881490ca2 0x23c4480823d074a) (w 0x150c21983f30356 0x9344c2846908d6 0x344152898481a3 0x13406b826704c6)))) (q (q (q (w 0x1361c880df05d6 0x27206bc143100d 0xc1c14a40df86c6 0x25cc0df41498a82) (w 0x139424284ad0e72 0xb6c1c2422f83aa 0xc94117882e847b 0x96c0d082a085b7)) (q (w 0x1ce415981bd04ba 0x49a0d0c4e5090a 0xcd64e282eb9196 0xcee4b583f71259) (w 0x13121b1c4a309b9 0xe16406859f0a86 0x2f411984850089 0xe7449a85290172))) (q (q (w 0xfcc2ae40458646 0x114085846b023e 0x1e7c12782510566 0x75c1918075136a) (w 0xf1c1e18680808b 0x10240a5814f0596 0x13f439a81bf0632 0xacc26e84e10d9a)) (q (w 0xc8c0eb8045052e 0x16ac03a83850d0a 0x193c33686250b8e 0x8ce330867f0bd2) (w 0xad220dc67d0246 0xec4098436386c6 0x1b1420c83f106aa 0x1294253820f0a72))))) (q (q (q (q (w 0x67408f8501014a 0x153401e80f105f2 0x11d423e84b504ae 0x1e6c05e80b90322) (w 0xe4403a852f03ee 0x29618f8962807b 0x1f041ce839b09b2 0x138c35a86f1023e)) (q (w 0xa7415880b989ba 0x7dc3cd80bd007a 0x18941f986830a5e 0x74433f86610bd2) (w 0x5bc1c8807506c6 0xe042594131898a 0xac44a886fd0a6a 0x7dc234829d0866))) (q (q (w 0x14bc1cb8395007a 0x11ac1f981310d06 0x1a142a184c502de 0x19842f48625008a) (w 0x1d41b181d10cfe 0x89c234403d8722 0x1a142a1803d0a5e 0x17a433f8661008a)) (q (w 0x13ca01ec3910c4a 0xe6a098c397072a 0x4c4052c39d014a 0x47c3e080bd09b2) (w 0x138c35a86f10242 0xf414b82b109ba 0x1b6c2e385ab00ea 0x193c33686250d12)))) (q (q (q (w 0x198433f85e90cfa 0x48c20d803d8722 0x6460268391066a 0x9ac3988435024d) (w 0x1d944f643358322 0xe141d8c6850eea 0x19f4327866d0b8e 0x644135804d0722)) (q (w 0x21241244335866a 0xcd417543858a52 0x14a43e080a485d7 0x93412e81b908fa) (w 0xa5c14e829f06c6 0x740df40a580ea 0x1bac26e80b90d9a 0x29603a80a50566))) (q (q (w 0x1a0c2978207128d 0x1a1c22e86828173 0x264420dc20707e3 0xe8c39886ef01fe) (w 0x2e415184c504ce 0x2e60eb86850a86 0x17a433f8661014a 0x171c03a81230b56)) (q (w 0x1f0409844a38722 0x97435a847d0a3e 0xa7c0858363023e 0x12d603a8297053a) (w 0x3c400e847b0261 0x47c0df87c10126 0x138c35a86cd0de2 0x12d415986eb09ba))))))) (q (q (q (q (q (q (w 0x147c3e044b580ea 0x20cc08f84f10d6a 0xe5c03a829d0216 0x2e425a4501872a) (w 0x16ac2e380750946 0x19b434482eb0246 0x19fc2f4867d0c9e 0x1341c881910cc2)) (q (w 0x7540d0404d866a 0x7c439682488173 0x23d44ee419184ce 0xbae06084b08343) (w 0x1de219ac24f0101 0x24e2251c4a904f6 0x185419281d5066a 0x18dc31f85710182))) (q (q (w 0x187431e86390bba 0x9ec0de433590ae 0x12fc2c081d50962 0x30430a84a908c2) (w 0x1184316453990ae 0xcd42a6c5390a7f 0xe4445b8961066b 0xf443e745ef809a)) (q (w 0x93423e86410262 0x1cac360814d029e 0x1cae31f86370bba 0x53c1ce87550c81) (w 0xabc23e893b0262 0x191439581cf03a6 0xa5c14e829f008a 0xb3431f86370bba)))) (q (q (q (w 0x147c253847f0182 0x11603a86150d6a 0xe6c1ce83710f8d 0x74c127847d0262) (w 0x11437582b103a2 0xb3435a84dd0a3e 0x169403a80c10c2a 0x16fc2ee86370c7e)) (q (w 0x19d2022c61d0c72 0x9e44d0472b88c2 0x25f4354427b84f6 0x1a7a396c2cf0f7a) (w 0x1cb435386a90872 0x75c12685af01e6 0x9ec37582b1039e 0x118422f86b509ba))) (q (q (w 0x30439580750c2a 0x174445c88bc8873 0x10e445a472d83ae 0x11439cc53f0873) (w 0x18f23aac1230722 0xe443aa86270872 0x1344b085ef0246 0xddc3a684c68eab)) (q (w 0x215c2ea85670b92 0x217c04d83a88e9b 0x74c362850f089e 0x1b0443284a703a2) (w 0x1d41bb82550c2a 0x1de606086390c92 0x137415882550d55 0x185413d84610d6a))))) (q (q (q (q (w 0x9ee3bc873f00ea 0x21943bd827f0e79 0x19bc255863d00ea 0x4c213dc0c104f6) (w 0x96c0e8827f88fa 0xac4159839b04ba 0x47c35a84dd0a3e 0x1d414d80f30e2e)) (q (w 0x1874319870f0b46 0x176431086270c46 0x22dc4b0827b0c52 0xe443aa85ef0246) (w 0x118432b427b809a 0x13413d85ef8c6a 0x3641c2839e84f7 0x249c323438586de))) (q (q (w 0xe1422c84370e7b 0x1ac19281d504d6 0xe442b8827b0c72 0x156c3e34385809a) (w 0xd9424185030632 0x1d40df893d0982 0x19123aac37106ea 0x1d540e781d707f2)) (q (w 0x235c0a581810bbe 0x116425b89c30882 0x9ac1c8836f08b6 0xfe631f86370bba) (w 0xe7c1cd83210261 0x1d5624186f10ab6 0xa7414f817309a5 0x138c15982b5037e)))) (q (q (q (w 0x52c1db44d38982 0xf1c1e888d70c82 0x9ac22d84b71386 0x10ac1d08640876f) (w 0x24942dd8953078e 0x9240a5873d086e 0x19141db80d90712 0x1d5429984d303ae)) (q (w 0x111c11880cb07f2 0x18fc31b85dd04d6 0x16fc03a81230b4a 0x25841c286390722) (w 0x15021c2c27b009a 0xf443e889230556 0x11644e183dd07be 0x247a1d0c26b08b6))) (q (q (w 0x17ec335869b04fa 0xa644af86790b0a 0x215c3c9845f052e 0x206c15485408533) (w 0xcdc1ef845308d2 0xe8406c8389048e 0x49c14c81cf03b2 0x9ec1c2839104d6)) (q (w 0x19da14cc04d12c2 0x12dc4bd87c30b42 0x138439a845f0cf2 0x9ac2d4829b0566) (w 0xa5c4af87268743 0xe8403a879308be 0x1d439543a184d6 0x80440d8540876f)))))) (q (q (q (q (q (w 0x36412482470302 0x1ab425b8437124a 0x208c4d240d984d6 0x10dc1b7839f063a) (w 0x147c354826b096e 0x3cc2d743d18d6a 0x3641e883dd823e 0x75c1db845f08c2)) (q (w 0xe4414c81230742 0x22d41c2827b009a 0x118434740d9870a 0x3641c2c63d0533) (w 0xa044b240d9809a 0xa06159874509ba 0x142c09882d91009 0x12b44c643d188f6))) (q (q (w 0xe7c05c852888a7 0x15c409383250202 0x2e603a863f0bba 0x4c405786d30735) (w 0x9740a5847d0492 0x6fc14e829f049a 0x2452285c2b3056a 0x147c20a82cf09fa)) (q (w 0xe6c29a83c7079a 0xabc28084af08a2 0x1d542ab8717053a 0x75c0e7837700ea) (w 0x14a2280c1d303a2 0x11f4098839b08a6 0x1404158825b1066 0x75c0e881d30c8a)))) (q (q (q (w 0x1d5427184c10a16 0x1c5c05c81230b4a 0x18fc31c837700ea 0x258432485dd0c6e) (w 0x128c13e811e8173 0x215c140885708a7 0x155e23085808947 0x36405c84a303aa)) (q (w 0x128e026839104f6 0xa6c2d4807508a5 0x2ec22f83d08b43 0x18443d7839f072a) (w 0x179433885a906ee 0x1d4036867b0cbe 0x1434378828100e2 0xacc26e84e30d6a))) (q (q (w 0x11842d7406d8b42 0x118435540718536 0x13c415b880487a3 0x168641888330a0e) (w 0x16ee1d683ab0895 0x4b409780f30505 0x16bc1ca85bb0b42 0x96c18186750e2e)) (q (w 0x147c158839b073e 0x135c362850f09ba 0xddc25284a70d6a 0xf4422f846107ba) (w 0x48c0368071076e 0x25841c880b90946 0xe1406c827b009a 0x17bc02688b7009a))))) (q (q (q (q (w 0x934124404d809a 0x13740df82b50296 0x1b625486b5097e 0x1c603381d50f25) (w 0xa5c25f882b0521 0x30430a84b10952 0x15dc0ea88570c46 0x9ac39884348173)) (q (w 0x19b407d80b91196 0xdc41cd40b98722 0xcac196813109e2 0x944040847d027a) (w 0x24e4294829d053e 0x754060822f0962 0x15dc2d486230c2a 0x197c2f2867110ae))) (q (q (w 0x2e41c880818cda 0xcb40bb803081b3 0x11cc03f807d0912 0x3bc08380f1017e) (w 0xa5c08f812106c6 0x134c03884910906 0x12fc26e850a8063 0x4c42ad84a90d6a)) (q (w 0x261c1bb839f065a 0x111c135803080fb 0x197c33682310196 0xe440ea86710bca) (w 0xc403e867a8063 0x16a40ea89d90a52 0x179433888570aee 0x2e406c866d0cbe)))) (q (q (q (w 0x23c418340318722 0x203c2a0407d851a 0x2e64af846b00fa 0x11d206cc9d30541) (w 0x25b421a40f1853e 0x27a20bbc0fb054e 0x1374159829712be 0x188c07687d30d6a)) (q (w 0xfd4186808484a3 0x1f0c3f083fb061e 0x1844f48085896e 0x27a213dc04d0062) (w 0x75c12889930fc2 0x9ec04485430cee 0x248213dc66d0722 0xa0e40685430b3e))) (q (q (w 0x19dc0eb82510db9 0x1ad425f84dd0506 0x19b413d86150952 0x9461c880310c46) (w 0x19b412888cb0e7d 0xa940cc829084a3 0xc3e02d811684f7 0x3a407183610139)) (q (w 0xcc06287f1065b 0x2c47a891c8067 0xa3c102843486c3 0xf7607d82a71196) (w 0x9ac13182a501a1 0x3141d180330342 0x3fc07e85e68067 0x27a420287e0886b)))))))) (q (q (q (q (q (q (q (w 0xe4401882830cee 0xa540bd80828507 0x27a4041c2070dfe 0x9ec1518921006a) (w 0x1cc42f38283114e 0x19b41ee8033086a 0x1341c8803104a2 0x98c06b89208507)) (q (w 0xcc21a828304ce 0xc4128866d07ba 0xe7a018c391009a 0x161a019c319047a) (w 0x219211ec63305d6 0xf7c350425184aa 0x52c0a7818d07b2 0xa0c3b981c08507))) (q (q (w 0x137436e81cf03ae 0x12a435a847f097e 0xbae0608615094e 0x1ad408f80490001) (w 0xacc05f80bb09ba 0x232a1eec7450dd6 0x3a0bbc04d02ee 0x2fc2ba85690a32)) (q (w 0x47c09088ad0126 0x135424884830916 0x86413084c109a2 0x1d140de85050a52) (w 0x8c403a81b906c6 0x98603a87928373 0x3a05cc80d0171 0xa94159800703aa)))) (q (q (q (w 0x137440680b9052e 0x3fc07e811f0d6a 0xe72202c07501da 0x15bc24f807f021a) (w 0x268424886f10b46 0x1d40de87450982 0x88c1528834821b 0x1bac0c780c1052a)) (q (w 0x24ba111c2970e8a 0xa8c1528007001a 0x101405c822303aa 0x1aca202c39100ea) (w 0x10d64af846b041e 0xf7c49286b30821 0xa1c15981cf03b2 0x1ad426e8435052e))) (q (q (w 0x1d407680fd023e 0xcda239c1450722 0xf7c175845b05e2 0x73c0ea81d90ade) (w 0x7dc0c7810c866f 0x1d52086c28f0522 0x18842d1849f11d2 0x4b406084fd0c52)) (q (w 0x1d1437584dd09c6 0xcdc08682970566 0xe4403a840508e6 0xac414b80b8866f) (w 0x3b408f86b509ba 0x15ba239c075080b 0xd8c0fb81d510ca 0x1ad430a4489851e))))) (q (q (q (q (w 0xac40ea84dd0ade 0x11cc24482970446 0x1d419b824d04de 0xe5401942238722) (w 0xb6c2828529072e 0x18942d58325045e 0x88c330867f0af2 0xc41c880750196)) (q (w 0x2022019c44702ee 0xa9447987150d66 0xa1c14b83910546 0x3f421a42238172) (w 0x43a117c223028a 0x7ec23c81310082 0x1a64356813d08fa 0x4b40b780110b3e))) (q (q (w 0x167c33482cd0476 0x30412782830382 0x16cc09f859f0c5e 0x73c0eb81d10dce) (w 0xa5c14382b30562 0x13741118035045e 0x1ad4250847f097e 0x47c25284a70952)) (q (w 0x3b41c780ff01fa 0x5dc018839100ea 0x233c31640118066 0x10641a8993111a) (w 0x75c0a589970319 0x130426981c1039e 0x168c4e3836f0eaa 0xbac31485d90c42)))) (q (q (q (w 0x32c0a28143006a 0x63c147844700ea 0x52205cc0b90522 0x83a087c2a3054a) (w 0x75c0508997124a 0x1d5404e84d301c6 0x32c4e4836f070e 0x1764314844700ea)) (q (w 0x1aca04ec5a30c42 0x18bc4cb8949124a 0xd4175809d0376 0xa5c15182a5021e) (w 0x1d402680110172 0xcc0bb80310722 0x7dc43280408023 0x10140878075051e))) (q (q (w 0x44126826d04de 0x8cc018839100ea 0x460bb83910066 0x150c29782270a81) (w 0xe4423584691316 0x1064c0823c8067 0x94434e85ff04fd 0x50c0b7852f03ee)) (q (w 0xa5c14e829f0066 0x30416689990082 0x26bc26e84a70a1e 0x47c35a851f0b6a) (w 0xce1c8807501da 0xcc2b7870f0f59 0x1e0c24e403381da 0x2761c887d50892)))))) (q (q (q (q (q (w 0xc743ea81cf0825 0xe6c1cf89b1096a 0x18842d1870f0c66 0xcc04e86290bb2) (w 0x3b408f86b50a3e 0x5dc018839100ea 0x14042c340338022 0x7540ec85690afa)) (q (w 0x266436e80410b6a 0x143c25f84dd0a3e 0x185425384a90d6a 0x1061c880750182) (w 0x75408684b50dad 0x168c2b7870f0c66 0x10431485d90c42 0x24cc08740418722))) (q (q (w 0x1b74224846b039e 0x1d5427184c10faa 0x176431085a30e1e 0xcc020809d0c52) (w 0x5dc018839100ea 0x5dc008803d0022 0x136c0ea84d28023 0xce293800f0252)) (q (w 0x1fc412480230659 0x120c019403d818a 0xce07680ff023e 0x119a020c27b0a75) (w 0x2760e781d907be 0xe44065816f0372 0x2e61358731088e 0x2e2020c7310081)))) (q (q (q (w 0x10447a8291031e 0x9ac1c889eb040e 0xa5c04e82608173 0x81c02088f50172) (w 0x1d4065803313d6 0x111c11880310722 0x44135803d0e62 0x2412019c04d02ee)) (q (w 0x106398838f01fe 0x11ac1a5899310d1 0x2761c8826b13d6 0x43c3ba859f0a39) (w 0xcc020809d052e 0xe44026826b007a 0xce00881770062 0x229c1bb87ad001d))) (q (q (w 0x3b401e88ab0a56 0x1f2020c0fd01fe 0xa5c23580d1047e 0x93413382630562) (w 0x47c35a84dd0082 0xe4403a804d01da 0x7fc06b89e48083 0x160204ec39113d6)) (q (w 0x1c405cc58508ba 0x27ac103809d052e 0xd4028409d8722 0x1b64057824311ea) (w 0x35c04e88a7052e 0xf44f5820703fe 0x1d5427140518722 0x98c08780e0813b))))) (q (q (q (q (w 0xcc020805104ce 0x440bb8031009a 0x1fc084811e8067 0x14a42488483073a) (w 0x75419289d909a6 0xec2020c23100ea 0x131402085790b3e 0x3fc4f581ff04f6)) (q (w 0x9ac398803d0dde 0x17a433f80cb088e 0x150c34240418b56 0xe8c03681a103ae) (w 0x3f408f86ef018a 0x292028c0ed01fe 0x106c4f5406d896a 0x226a028c07500a2))) (q (q (w 0x75c34280510a86 0x16ac020868900da 0xcc330867f0bd2 0x13401881770022) (w 0x110c46140118722 0x3a400380c88063 0x1104164803707c6 0xce3e1845b08b2)) (q (w 0x834373845f0cf1 0xde31c80f7071e 0x19e2020c2ab061d 0x1bac22f8061010a) (w 0x2a402e803280a3 0x14414b8115022e 0x24842cf867703ae 0x30401b80410112)))) (q (q (q (w 0x18e4311854d0062 0x444b08391009a 0x1461ef845a806f 0x12b415986151399) (w 0x25a43c2406d89ca 0x11ac1f983f7010b 0xfcc04240a58556 0x32614b8808810b)) (q (w 0xfd404240d188d6 0x177c22f886c810b 0x344042803304de 0x1cd410686e7014a) (w 0x3dc1c7811f0952 0xc41c8807501da 0x23cc0c3808c814b 0x1c543f0840b01ba))) (q (q (w 0x2022068c925096e 0x1b42a280d1010a 0x1740898117052e 0xc403a820d0066) (w 0x1f0c075406d8082 0x34089803500ba 0x1f8406440858152 0x1b402e83f5022e)) (q (w 0x10401880850066 0x1c540fc851a8067 0x2c00380c10f36 0x20d4479800d0a82) (w 0xcc126826f0bbe 0xcd401880a50082 0xe44026803700ea 0x1f42019c01112c2))))))) (q (q (q (q (q (w 0x9ac1eb83e30a82 0x10605580e2806f 0xbcc3e8824301d1 0x116422082c907ae) (w 0x17613587c308b6 0x235a036c2ab10a9 0xaac036895f00ba 0x17613581470286)) (q (w 0x116c22c803707d9 0xde13587c31386 0x116c25b818111ad 0x2c003813280db) (w 0x1b625b806d11ae 0x2492042c54113b5 0x91c12482110302 0x4fc02c811301a6))) (q (q (w 0x9ac03680850746 0x9240bf80e280b3 0x16405480c3001a 0x1c011804080b3) (w 0x10606283a30492 0x3dc036c137106d 0x9ac02c408581f2 0xdc02080850062)) (q (w 0x134019826b00ba 0x10e404040318022 0x1f9a019c6390c46 0x3cc25887ad06ca) (w 0x168c2b7849f0536 0xcc02287390a72 0xc400889610722 0x247c085839c8067)))) (q (q (q (w 0x1c4269829d0de2 0x15c42d281d5064a 0x177431b863f0c72 0x235a020c8570462) (w 0xfdc45787e102d2 0xab2022c1470286 0xfd42358465045a 0xde1358045006e)) (q (w 0x1041d081cf03b2 0x9ac22383910196 0x75c01b86448083 0xfe43aa84d3039e) (w 0x18fc31c85a500ea 0x111c06585dd0c6e 0x1061c880410462 0x11a440d82130559))) (q (q (w 0xc7c19083950b42 0x143c28f839f0736 0x12dc25386b506de 0x1a642fb811f086e) (w 0x75c43185b10d5a 0x117c2308675006e 0x1041d081cf076e 0xc4019826b007a)) (q (w 0x444b08391009a 0xce3bc861c8063 0x1dec15889670eb1 0x30423086ab04aa) (w 0x25841c880330a7e 0xde3ad82b48067 0x1394242850b01b1 0x7c421f85de807b))))) (q (q (q (w 0xf1c22e84150c8e 0xfdc219844b0c86 0x11ac23485710c8a 0xe7c18e83250646) (w 0x97401e85290ab2 0x177414b803704b6 0xf603a863f0c6e 0xf41ee809d0565)) (q (w 0x18fc03a871706ee 0x64201ec5dd0c6e 0xc742ef84ad0c1e 0x113c36783f70ab2) (w 0xa84109821d08d6 0x177414b8501055e 0xddc03a863f0c6e 0x75c32281d303a2))) (q (q (w 0x11e2020c1d50ae2 0x2fc05d82491356 0x12b408f8121015e 0xd5c2254045890a) (w 0xc7c20a84f1078e 0x15641cd839f063a 0x96c41980450a52 0x1d438b8377049a)) (q (w 0x205c2284059839e 0x137c27186c50de2 0x191402080590562 0xddc01e81cf03ae) (w 0x18dc31f86390c92 0xe441e8803d8bba 0x83 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,6899865994021684387871),(11,55497418957532510145617503549334413330),(21,134702725259445),(24,9187262259161668788255),(25,74960263824653224988123167),(27,6936520755652577394736),(28,954875282531164297),(30,41209840850650970640826512441696706591),(32,41209840850657319567563461882169270303),(34,71952680103365296570738298463738650638),(35,3813882065300745560857892824355396323750723615),(38,11678261401),(40,1121528812863422633),(47,1067447680156934282),(54,828762946549137542),(62,8744603470484691370152),(65,40379093638179951550809885565961461896),(67,16242229350),(68,1121498023584800846),(74,465561775529117575319551556915063255744546),(92,16241524752),(106,3833838460282198310531089954103327),(107,102816418209946),(111,134702188167317),(120,960671696029296936800586317853),(122,34457485285851971472023562),(135,103916399558810),(152,123314123386407213708361757),(153,91819019944070),(154,94018043199622),(155,98416089710726),(156,124804368777350),(158,14905419600110310195234),(159,92918531571846),(160,95117554827398),(168,10847144907794660253702),(179,8523413684433464967302),(181,1035927981128999046),(182,4868077915685569178717557562466351),(188,931039717331005828323848421448),(194,1099011912292032595),(201,1693481561117065272),(206,95669055742090),(207,102266125508746),(210,98967590600810),(219,3288653839),(249,136351858401432),(254,282270278373146871828672757766),(262,837769598330101906),(263,1089971177462849682),(267,289712426013869455805281026054),(269,62476170255734852596722090179832643650),(272,102816753819818),(274,1884387),(282,11437526291494759424041),(296,36573216069575573701386254),(299,117570471175457090184601610),(320,19647258443765338683465742),(332,786491),(352,14794739153262386675778),(355,9150675063623774535852),(358,436896997912944662),(361,12027736550504451858438),(368,824254950418882710),(371,9150666051479267508390),(381,194068164870200),(387,98967590625448),(412,16107839632),(413,9187564046521761734752),(418,1522279351851835410),(426,113652751966364216383176756),(431,133605831155925),(432,6899906536868456644747),(433,465521974451698924828796117006),(450,1523808),(456,1425454),(465,100616656593031),(466,1982691),(467,837765749099577482),(468,4316799350066922192914),(474,8539496118570289373311757392994342),(477,8597223194669492920498),(486,13282160193960348811304),(487,297137346941367964621597106216),(488,16643981371),(498,9187573055373639614641),(499,8929066404873044705419),(500,79172421288017),(504,1982550),(527,886468435529128895567408848966),(531,1094490720545759386),(553,2250768515762013593614),(554,1121530463808970968),(567,14351864145614343323654),(568,1860017436120989718),(570,14315123789751604543522),(571,2312442300355490579888528234397714),(572,14942159955973048975366),(573,15089733908562725388294),(574,15089887040847405711394),(575,3449143),(576,4169432579004432842800),(577,3514655),(578,3547439),(579,571996609764109550677930729494),(582,3350793),(583,3481873),(585,3547409),(587,3449113),(588,3514649),(589,3547417),(597,136351656443961),(598,3547423),(599,14499591230488700059682),(600,2398346971400487747601),(601,14499591248083033849922),(603,136905506881720),(606,828762948495417479),(607,3481903),(609,1544801200426909752),(610,98967590600790),(611,11806461178466844139537),(612,20106601897586841678289148997976522786),(613,157786428899408),(615,3547447),(620,123615100178952994481725446),(626,3547457),(627,3187015),(628,2028448957264014187361744988487686),(629,3219829),(630,30226576963107594317611036),(631,3318109),(632,14942313105852063088706),(633,15052993570294320398402),(634,80273610948638),(636,55497419007051623021921723318199173186),(637,842273746773524627),(638,3383631),(639,2810191),(641,3514703),(643,3187027),(646,3383639),(647,3449175),(649,3514711),(651,132505379938449),(653,1089951383434608754),(658,4169432588351825117201),(661,1116972981198831736),(662,3383655),(663,846779546229653676),(664,3481959),(667,16376537293),(670,1094477525801844870),(671,12214296630),(672,98968060395688),(673,16174768301),(675,842270998531358858),(676,103366643826862),(677,1094478076094660755),(679,133605831123122),(681,4464634536726975152184),(682,16376529100),(683,9664159760),(685,1012721393541574235948121825294),(686,1292595222710714416),(687,175933739245628),(688,3579064711052628934670),(693,72846488431799447537066040),(694,12322934001327489499206),(709,134156593365165),(715,16644243545),(719,1121528809709052049),(726,1035930179346415643),(732,1121529914053001416),(733,206716307021912),(741,7464798299546228727056715831705630),(747,3579082725447916797974),(749,819735405792378934),(751,837768498281513018),(753,80273610948672),(757,14315123807345938333762),(759,1523776),(760,127006881423399),(762,1441214007528095791),(764,133605830910133),(766,4169450606599229603919),(768,157784281153592),(769,12618009843415447429145),(770,102816619585632),(773,136903694680245),(777,123616834470152191827386402),(778,1288077325875011598),(779,9187577559523157213353),(781,12618036865563303231567),(858,3383583),(859,176473696845838),(860,176473696845846),(861,1117019159009239136),(862,1445681871819456526),(863,846779546229465235),(864,2398328957551734079502),(865,102816283074587),(866,3449209),(867,16376094877),(868,4464634540573453647920),(869,1292599621294161976),(870,3383599),(871,4464634536726706651192),(872,157786428866640),(874,11806758478171301486648),(877,136351656362041),(878,792372905941800154085466693646),(879,1441214007528063023),(880,1734183115005848895502),(881,1441187618913443865),(882,1288059732078305294),(883,136905506832562),(884,176473696813070),(885,2398346971950243561486),(886,103914385440826),(887,80273610948694),(888,3514721),(889,9150404794861318774800),(890,3481935),(891,1040432131049119914),(892,3383607),(893,36574286156372784414244886),(894,4464634531777360658488),(895,1094477526137757862),(896,2398324453952576495638),(897,1292563332980850710),(898,1292563883072208918),(899,2810143),(900,3247018808625449877526),(901,3209985700644520189978),(902,1040432131183337622),(903,136351656386614),(904,2892119),(905,103366643826827),(906,136905506963634),(907,4464548962835624435726),(908,136905507012824),(909,2744607),(910,132504909906065),(911,1085494517078286505),(912,3247018808625449869326),(913,1044962120432017583),(914,1040432130981970062),(916,842269899086766219),(917,639035),(918,1121432044631875614),(919,1117025214175502509),(920,842274297670213779),(921,132505715417264),(922,3481969),(923,175929712713784),(925,102816753819802),(928,2028404384168011861222355525255174),(929,13872496542762679066649),(931,1116976274834137143),(932,918845936964616346),(933,13872496542762075086873),(934,74958713870249142583156766),(935,42885047607325),(936,62127641862161),(937,1998909),(938,583941158953889350049739841430533219524622),(939,66524279136286),(940,2398346976349900914710),(942,842269349196808334),(943,136355684163789),(944,788222854663643278),(945,1657428024549310512),(946,892989),(947,1693481561116835896),(948,1044949474571321408),(949,136349642858551),(950,134704738697353),(951,1067480117562171565),(952,13872496542762007986201),(954,616549754321222703099085815855),(955,833265998635532440),(959,1094477526070509718),(960,1094477526070542490),(963,1585329197751664657),(964,1950106471098474522),(965,136905573990569),(966,3579060207452397428761),(967,3247018815222519644182),(968,1657388991886721104),(970,1288077324264357913),(971,1094498968359362743),(972,127007620407462),(973,2066283061724846407694),(974,792729753094414482),(975,1445758842062897200),(976,188572754444368),(977,3579064714900986707990),(978,931027632500442595834974445593),(979,127558852821209),(980,134702725243050),(981,3579064711049407315982),(982,3579064710499651502097),(984,3579060201952221806617),(985,184170278207502),(986,1396214294534086678),(987,2066283061724846440470),(988,3579064711049407315990),(989,13577312604388730871887),(990,3247018808627060531226),(991,1085494518957400233),(992,1585333595798102089),(993,136903761952921),(994,13873392761836700966968),(996,1585333595798167632),(997,15201558335143788683320),(998,13577312604388260962352),(1000,8486331036855090659496),(1001,1288077325875011610),(1003,289712427268365160154757873716),(1004,824254950418858126),(1006,1121523315976634537),(1007,4464634540575601393744),(1008,16712098028),(1009,9187577558973266985127),(1010,1121523865060974745),(1012,29319698144468883111927833),(1013,11437373169657520209951),(1014,193528073035864),(1015,1288072926217846801),(1016,101167352135815),(1017,1544801198547673144),(1018,2271889873848535090615370251567138),(1019,1121523315305160857),(1020,36573253062157757336453142),(1021,86749319824808420141703193),(1022,131957301805225),(1023,1288114711418036255),(1024,827042477460455760500823244872),(1025,133605830860978),(1029,12618099930801560543254),(1030,16711639221),(1032,8929070911221921120426),(1033,15839109277),(1034,1121523865061089449),(1036,8966135536152831148166),(1037,1999021),(1038,115462412386442),(1039,1094478076094898330),(1040,2066283061724846432270),(1042,116009685147786),(1043,1022413884181561479),(1044,846779546028163211),(1046,1116992773347090489),(1049,122105197422654854925770786),(1050,819754099772031030),(1052,792729752825897095),(1053,1044962120431952041),(1054,16376045747),(1055,1049465169229701263),(1056,73450582312183234219262006),(1057,1040428282691272873),(1058,1085497266528559277),(1059,6494042126903478927446),(1061,6936818041062713122950),(1062,16616688737389691836617105506075492358),(1063,1040432681274704047),(1064,788210208669253766),(1065,127008760782983),(1068,12322888959833724805134),(1069,13577312602188029632529),(1070,31133086873890274500878350),(1071,12617969311018801094687),(1072,102265051004955),(1073,1080966175620202523),(1074,3209985700644520189966),(1075,12322934001327489499150),(1077,4295352335),(1079,810744701695393960),(1080,846779546095444138),(1081,846779546095444141),(1082,98967590600734),(1083,98967590600768),(1084,6899893027719043416128),(1085,824256600088977543),(1086,102816283992218),(1087,127008760971398),(1088,126449139376192),(1089,131951059804241),(1090,101716571013289),(1091,127008760971335),(1092,73146948904729977818529938),(1093,8929066404873380405418),(1094,136905507045564),(1095,819711762869313590),(1096,102816485359786),(1097,1040455770549117063),(1098,792729753027223687),(1099,96768768532615),(1100,828762948562706598),(1103,792729753027199111),(1104,1585329197751697487),(1105,6862981525173181964454),(1106,102266997956777),(1108,328062112282938842724493945665649553891375),(1109,6973711534159880741010),(1110,479173073410974450647488144720672986374158),(1111,1121528814205984944),(1112,16174776493),(1113,16240828446),(1114,483358),(1115,1523742),(1116,16174653470),(1117,16241221662),(1118,136905372303390),(1119,1085494517279621265),(1120,1982494),(1121,16376045725),(1122,1121523315976298665),(1123,133605830877365),(1124,1117024664621260968),(1125,136351992627357),(1126,9150422813659485626426),(1128,83569997979735),(1129,1089954680358510679),(1130,96768768655499),(1132,128104850071694),(1134,8375632554165831827623),(1135,1585329197751664719),(1136,16309387477),(1137,3579060207452397232153),(1138,131957301805227),(1139,963149692244623915106269544454),(1141,96768768458791),(1142,54408119017795615619891334),(1143,1116991675178483832),(1144,130304678707373),(1145,124806650757288),(1146,842273747646120104),(1147,6641602578041531351174),(1148,810742502202335366),(1149,1089950282312196177),(1150,1932092074401251350),(1151,1085463728873414798),(1152,1094478076094898346),(1153,1094477526137757831),(1155,101167351849095),(1156,824254950485901447),(1157,12617916589),(1158,9150675063623774535857),(1159,1040432681274720431),(1160,8523238036351483216022),(1161,1040455771018829958),(1163,842269899086971035),(1164,56630687883294),(1165,1121521114201645228),(1166,102816485359770),(1168,98967590600782),(1170,136905507012792),(1172,1523827),(1173,100065758928919),(1174,98967590600800),(1176,1089970077414260850),(1179,12322780866295170981919),(1181,11437373169657520111647),(1182,2914801762269296582678),(1183,16241131579),(1184,6442901527),(1185,810745251450986582),(1186,1040432681274515591),(1189,6457018031068129869910),(1190,16241049659),(1191,127008760971407),(1193,1121530463808970936),(1194,1085466478122491990),(1195,96768768655375),(1196,69822329064270008021229734),(1197,96768768688167),(1198,1360184397399375886),(1199,16712097980),(1200,1523798),(1204,111225344855148633803726895),(1207,133052987965608),(1208,1896143544348737592),(1210,100065759379479),(1211,1292559484488859662),(1212,16712097901),(1215,103916131229862),(1216,1441218405574606903),(1217,828762948562706567),(1218,6899906541266771706006),(1220,55012581810496695578968118),(1223,102816283967627),(1224,463045192032744552131226492942),(1228,188022327369750),(1229,1441187618644893713),(1230,65288783422201560281809041),(1231,960671696029278924051612762146),(1233,1602473784304346536324238242103311),(1235,1121528813870096557),(1236,96218610016391),(1238,1585333595798208599),(1241,1121523314097201318),(1243,3210026235790281293849),(1244,842269349196734606),(1245,819738700904062999),(1246,1288072927291629590),(1247,10551929466763308425241),(1248,824254950418817166),(1249,136903694655641),(1253,75264598429064819576823872),(1255,6936818046012461826194),(1256,103916399558752),(1258,1000285777286429105597358293021),(1259,1085466478256726161),(1263,185597648045072959331480865358339228031920237395435585),(1264,1544782504635129870),(1265,1982528),(1267,111062688153747),(1268,1982542),(1271,846779546564911168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082062,get4 s2082062 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082062 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac03a84530501 0xd5c27640598722 0x1b2c08f405d863e 0xabc234827d0866) (w 0x1c603a8377052e 0xd5c1b382cf02f1 0xc7c098839906a2 0x14a42ac839f0736)) (q (w 0x13bc02285350a2a 0x96c41984af08fa 0x7440eb8377049a 0x11603a871703a6) (w 0x1d541cf805d0735 0xac437e84e30de2 0x1d438b8377008a 0x11842f986670d2e))) (q (q (w 0x10402c872b00e2 0x25840188033007a 0xb4a008c3910022 0x98c3e8403185b2) (w 0x2642019c14503fe 0x257c444403d84ce 0x1b740de80fd031e 0x1a4419d846a8083)) (q (w 0x106406804103ae 0x1c4c14685430339 0x94436f81f70d22 0xe4402086950956) (w 0x1ad426e84a9097e 0x1d400886270c2a 0x18144e740418722 0x150c34840458e62)))) (q (q (q (w 0x98c1b1892d03ae 0x104022824d04ce 0x1061c880750022 0xac4255859f13a1) (w 0x15ec0eb84dd0d22 0x185425886eb0d6a 0xa5c03a86270182 0x99c39880d4808b)) (q (w 0x19bc020804513a2 0xe14008867d0722 0x5f41df40118022 0x95401b40418312) (w 0x22ea01bc5d506ee 0x171c01b85cf12be 0x22ea01bc0110b7a 0x23c42354045840e))) (q (q (w 0x22ec103854880b3 0x59409c405d8b9e 0x4402e4071844a 0xde00880370b7e) (w 0x1c742ea89df0b89 0x17440e7872d1172 0x171c0ea856703ae 0x146137805080bb)) (q (w 0x20627e850d0129 0xe4401b805d0b7d 0x114297405d8022 0x16fc2e888b90b9e) (w 0xe4401b805d03ae 0x95433d40378022 0x9bc2e540458c46 0x138c2ea87350de2))))) (q (q (q (q (w 0xc8c159816d09c2 0x16f443a85d10b8a 0xa9415182970b8e 0x21615288bc80bb) (w 0x17142ea88a90e99 0x21404ac5c70b7a 0xa5c008839100ba 0x75c2e8405d8546)) (q (w 0x22c025805e810b 0x25202fc413011a 0xa8c02e80850e5a 0x16fc14b80110722) (w 0x115a02ec0370022 0x1dd42e2408587b2 0x21d413388bd0ba2 0x7c401a805e811b))) (q (q (w 0xc9419185670ba2 0x1bc42e2839f063a 0x230204ac2b309c6 0x159c01a88ab0106) (w 0x17541bb809503aa 0xe8c39884f5011a 0xa5c2e3887504ce 0xe4415282a70546)) (q (w 0x17401b804d0022 0x22d201ac0110b7e 0x172201ac0350022 0x1332008c0350022) (w 0x10ac11d833d11fa 0xd638a843703ee 0x19741bb89e106d5 0x21ac0608881006a)))) (q (q (q (w 0x117432d864f0c9a 0x53c2e08657044a 0x187c32886070caa 0x7bc2b940358022) (w 0xde18e83250826 0x109c08780411395 0x10dc38a842b071e 0x118422e86350cb6)) (q (w 0x21da02ec011006a 0x20344a9854304de 0x23630a864e8107 0xb2c0e085f10f75) (w 0x219c18c83ef07d6 0x12a439a84bf0dea 0x20c32c8323011a 0xe9421b84610c6a))) (q (q (w 0x170430f865100ba 0x21ac3268657006a 0x22a02ec0110c0e 0x214c011814b12ba) (w 0xc942b98167078a 0xdac1cf82cb063a 0x1ad428784bf0a3e 0x193430a84a70952)) (q (w 0x1704060860710d6 0x197432783770c3e 0x26c11a40838ca2 0x142429a8345079a) (w 0xe5416084b30436 0xe7c1cd8323063e 0x11fc287851f06d2 0x185425386b50d8a)))))) (q (q (q (q (q (w 0x18d446585a7059a 0x20c1d2841908c2 0x197432780c106ee 0x192c329804d00ba) (w 0xebc2e0861f0ca2 0x21ac3268657006a 0xe4a01ac0110c0e 0x52c443404d85ee)) (q (w 0x20e435860680bb 0x21da045c33f09d1 0x1e5c1c780d7007a 0x118431a8033040e) (w 0x117432d80830b82 0x181c32b8035044a 0x444f140338022 0x3fc0ad810e807b))) (q (q (w 0x118431a86ff13de 0x20e4a280c30bc6 0x91c10384610c69 0xcc01a803d0106) (w 0x162019c0110cae 0x118431a8207054a 0x99c131887713c6 0x4432b80350066)) (q (w 0x19641fb80368023 0x69c18340338646 0x177c23081a4806b 0x191c23086a8806f) (w 0x1cac31c403d9252 0x20e1e8864880b3 0x187203ec07d08d5 0x1234456408d8a7e)))) (q (q (q (w 0x30c09940958262 0x26e12382450fe2 0x21204ec43f08d1 0xc8c368408584d2) (w 0x2ae4df864e814b 0x34629480c9895a 0x34e18e83230ed1 0x278a06ac22b08d1)) (q (w 0xe0c234865d086e 0xcc15580d1073e 0x442e085910c9a 0xac01e40d7836a) (w 0xaa4015c469087e 0xb241a684ec81b3 0x7c4069871d07c2 0xc9419086590ae6))) (q (q (w 0xe7c1cd831f0646 0x376329864b0c9a 0x374070c3790c9d 0x36443b80c90a52) (w 0x1644326810101ae 0x3260da80110b82 0x34406bc0e1073d 0x6d400885910066)) (q (w 0xac15185ee8067 0x346132860a8057 0x7c4069818b00bd 0xc8c19286590ae6) (w 0xac43b80d7063a 0xcc05586b50a3e 0x19342c880c9024a 0xae0da80110b82))))) (q (q (q (q (w 0xe2a019c5410e29 0x249425b835f07c6 0x1a9c230864480bf 0x326012877e8157) (w 0x1a7a069c07510b9 0x161206bc64108c2 0x23da06cc679064a 0x1f8a06ec00b000e)) (q (w 0x61c1df40e1886e 0x234434140e382b6 0x3de11889ba81d7 0xc5a050c0a10d7d) (w 0xc9442c4101864a 0x42e0d583068213 0x15c2086c9190b99 0x11842c7411388be))) (q (q (w 0x1bd442c41158b32 0x4a6466863a824b 0x1662096c9990cc1 0x4da0a4c68306fa) (w 0x5841734137840a 0x18ec1bb863c82cb 0x5b645181c682d3 0x18f20bbc8b30b7d)) (q (w 0xddc3484179927e 0x19220bfc6af0d0a 0x5a20c5c6b108be 0x5e40c58377129a) (w 0x5a60b4864882f3 0x4a404184610291 0x1b60cd806c8253 0x62e063809f1095)))) (q (q (q (w 0x23520c8c195060d 0xa941b041a182a6 0x247443c41ab8522 0x66c4c741b9852a) (w 0x81404f85468377 0x81407e85468383 0x99c4ce41d38012 0x6ac0cc836083b3)) (q (w 0x166c22e85988333 0xa3c10281348357 0xc8c02c41ef8522 0x54c18341f9873e) (w 0x7ee3cb80a309f6 0x266a108c45f0c71 0x7ac0d0421384ba 0x7ac0a981c68343))) (q (q (w 0x7be41481ee8437 0x1932111c2271079 0x11742c242279102 0xf8401c82f48457) (w 0x22e1a1808a8073 0x72c0e681830321 0x3de07b89748323 0x11643c587770859)) (q (w 0x8be3b5861e845b 0x8ce37180b30d71 0x8d619284cb0fdd 0x72a11ec3df1029) (w 0x7b445f425183da 0x171419185d084bb 0x96e12d847484c3 0x10b2136c1c70021))))))) (q (q (q (q (q (q (w 0x6542a0427b850a 0x9fe148828f0406 0x26ca140c1631071 0x66c09a428382ae) (w 0x73c14b88708537 0x9541da429f8562 0xaa638289bc8543 0xab603481e30d81)) (q (w 0xad2157c49709bd 0x23cc019429f853e 0x207c02a89008067 0xb061e385fc80ab) (w 0x261447a8221048d 0x54c442824885a7 0x9448442d385a6 0xb6e0c1893085b3))) (q (q (w 0x16f2175c1910721 0x1c8207bc92b01ee 0x1c1c1b642f380ea 0x5ae013816a85eb) (w 0x722187c06110b1 0x2162190c1c7107e 0x1a8c47d80690f66 0x161434386ad0cf2)) (q (w 0x1a4090432d8ba6 0x1a40f186ea866b 0xcee03086c0866f 0x219a19fc0ff0331) (w 0x1e7c15a43438e36 0xb6e0d382da8697 0x31a1a6c9770241 0x26f21a8c0030012)))) (q (q (q (w 0xabc06640a5814a 0x5cc42642af8dbe 0x6f40498049003a 0x1214090811f037e) (w 0x11ea0b9c219095a 0x6f4049801d0092 0x1b344de811f037e 0x211200ec0750d6a)) (q (w 0x5cc159404987ee 0x4720b9c4e5056a 0x24605880cd0122 0x1b1426e87370ee1) (w 0x2c612f84a70d6a 0x1ad436284dd0f89 0x13743e541bd894e 0x87c19487d6837f))) (q (q (w 0xe7c1cd83cb06ae 0x1b143788451089e 0x1b7c15784df09c6 0x270c358421f84be) (w 0x1a4c1b788d306ee 0x24c447a8890855f 0x22640f4832c86bf 0x54c442821b1226)) (q (w 0xb4c1af80af05b2 0x242c438421b874a 0x91210dc21b054a 0xb4e4bf828505b6) (w 0xb4c12280d505b5 0x38c057832c85a7 0x23d43ec81eb03d2 0xe940e281c305a6))))) (q (q (q (q (w 0x1fa20e1c21b032a 0x166c46980d9059e 0x224c1d180790d46 0x8140a981350396) (w 0x19e40ca819b11ea 0x1c8206cc6930ba6 0x30c167859b11a6 0x944a7851b0d46)) (q (w 0x19e40e5824b00c2 0x2472169c5d30d0e 0x57c498851b01fa 0x70c06c82d302a6) (w 0xe940cd81950d0e 0x14ba06cc03d0436 0x23d408581c38546 0x1a8c1d287bf06be))) (q (q (w 0x1c8435682cf07ee 0x166c46980b5014a 0x174c349801100ea 0x36430c86790d0e) (w 0x1dc4dc40a5807a 0x81404f82948437 0x57c1028132813f 0x6120afc249048e)) (q (w 0xb4e1b481858866 0x91a015c02b0ca1 0x1d417542db84c6 0xf7c30b42eb80c2) (w 0x1463e18050865b 0x103c209818711dd 0x2034262435f8092 0x1c476436192c2)))) (q (q (q (w 0x20b411743638016 0xd9605680e4845f 0xf7c38c83a50fb9 0xfdc4d3846a8733) (w 0x115422183991242 0x6ac137896e8733 0x138c378839f06f2 0x9344f183f10562)) (q (w 0x24841fb84648743 0x27a2068c23d01a2 0x832068c0d1086e 0x224053858b054a) (w 0x8b4215842d1386 0x27a406884b7086e 0x1c02044c399044a 0x54c44c40a78166))) (q (q (w 0x1132116c26901a3 0x11432643998f22 0xdf405a83688763 0x253c46c83be876b) (w 0x1b0c3ca42e785ce 0xede27284ad0562 0xefe15982970521 0xe7a1e5c3d50829)) (q (w 0x147c22882b50802 0x129c35a86c509ba 0xb141748364879b 0xcb41b787ec85d3) (w 0x150c21b83610e32 0xd8601482d6865b 0x26e414f80610dd1 0x10ec2344365832a)))))) (q (q (q (q (q (w 0x13121e8c9610546 0xd840c843d7854a 0x1c6449283dd85ca 0xf5c1ec81570506) (w 0x19f21e8c3d112c2 0x1cd4336897912d2 0x183432785f509c2 0xf464af829707a2)) (q (w 0x15e21ebc1af1119 0x3f40f186ef0502 0x1094191828f0696 0x66c0ab82e70cfa) (w 0x1af21f1c66d07fe 0xfb60eb86df00ea 0xc8c1f181cf0695 0x11a433e809d098a))) (q (q (w 0x63c1f68391032a 0x1ad43f7409d8cda 0xa7c4a184dd0af2 0x1d435b434b90e2) (w 0x80c1a5860d0dbe 0x274148828d01da 0xc418b409d8cda 0xfbc27b80bd0636)) (q (w 0x1d41f6801d137a 0x7627e86b503ae 0x95c20381b70471 0xb2c17c83eb0632) (w 0xf1c27383c31002 0xe5c1ca83990bd6 0x19f419188a10f82 0x1bc400e839102ae)))) (q (q (q (w 0x1be427e86c50e6a 0x137426f84e109c6 0xa9c15884c50b56 0x27414b82a3054a) (w 0x19842f4867f0cda 0x1a241d789610c4a 0xf4436d864f0d06 0x24744a1401d8b8e)) (q (w 0x3b40fb814b0396 0x47411b823900c2 0xc635a86f90242 0xf24240832f0cf9) (w 0x27632786890db6 0x250c0c1857907ca 0xcbe34083ff039e 0x252a1a5c89f10a1))) (q (q (w 0x78c07685790a96 0x139425682b5023e 0x10cc0cd844d0ab2 0xe66030846910e2) (w 0x52c219827b038d 0x137c36282a1089a 0xf241cc82970562 0x193c31286890db6)) (q (w 0x1a044b085f9065e 0x3840e3427b803a 0x1c542348285110a 0x78c04e40e1886e) (w 0x2064428409d8c9e 0x9ec0e4889f0336 0x17e419780e10b8e 0x3864b083ff003a))))) (q (q (q (q (w 0x137c4a1895b0541 0x2741e4829f0af2 0x1a0431286890db6 0x13143278195003a) (w 0x2764b085f901c2 0x5ae0e4816b038d 0x2740b581ad07ad 0x17e407084c5032a)) (q (w 0x74112801d12c2 0x193c0eb80a6813b 0x53c2e380110b2a 0xfc2053c60d0c4a) (w 0x760538681003a 0x1394158821508ed 0x7741d4844d0ab2 0xf1c42d40a783c2))) (q (q (w 0x5ae221846881c3 0x7600e809d07e1 0xd8204ec1750fe9 0x72c1e0817585c6) (w 0x71e1ea81570796 0x103c0e783c70d91 0xfc000427b8826 0xa7e4b884de807f)) (q (w 0xa86176812705d1 0xa82171c4270725 0xb8c07d80fd108e 0x145c36782ff0b2e) (w 0xf8420a867d063a 0x10cc34483f50592 0x2554438819b087a 0x10fc262846b087e)))) (q (q (q (w 0x25841f886db08d2 0xfc44af801d0d0a 0x19f417d832c8543 0x193c1ef8925049a) (w 0x48405e84d885d3 0x95c01840bd823e 0x2f4034806f0af2 0x13cc2f585c70cda)) (q (w 0xe7c1cb83950702 0x19842f4867f073a 0xa142a740318d6a 0xf8419082250592) (w 0x19f212bc4150796 0x189412b831d0062 0x255415385ab07e2 0x7434289610546))) (q (q (w 0x138c37884dd0d12 0x193c14b86db0562 0x1a141f882e90a6e 0xc614b8961003a) (w 0x1b6c208829f0561 0x10cc21b84630d12 0xa8c26289550062 0x1a144b082a1052e)) (q (w 0xc632783f1003a 0x7541ce87430129 0x15e433e806b0f82 0x1b1424786f10cda) (w 0x138c18e851709fa 0x9ec26e84df09c2 0xa9c23182b10b56 0x10cc330867f052e)))))))) (q (q (q (q (q (q (q (w 0x113c008859680d7 0x1a2421984df0d8a 0x145c20a4095886e 0x131c15a8579039e) (w 0xfd416483e1012a 0x1a2436d806b08d6 0x1a143128437087a 0x193c4b083f1003a)) (q (w 0x1ae0b780310c1a 0x4403a86e50b29 0x1ad4306866d0b8e 0x11a414b82b109ba) (w 0x249204ac64f0c4a 0x25412686db07be 0x7434284c500d6 0x70a035c03107e2))) (q (q (w 0x25841f8806b0406 0x7434285430062 0x1e641b0401d92c2 0x21bc46e871f0396) (w 0xdc41ba84f28063 0x13742a887a480d7 0x70e22f861c812b 0xd9c15f8341002d)) (q (w 0x118427e850d0102 0x5e167839f0a3e 0xac40ed81df04b5 0xa5c30040818566) (w 0x1ae415841d58242 0x174c3de863083b7 0x54c37f80b883bf 0x225c3bf822a84b7)))) (q (q (q (w 0x7542b3422b8b02 0x3c27d80af0316 0x6440cd80610456 0x93413388850306) (w 0x54c0a2825b0ae6 0xdb41a78344801f 0x1e841b4418b86d6 0x11a43d4881083ab)) (q (w 0x96e28686028457 0x9ee05982530471 0xa7e06082f50c29 0x2172150c1e70a81) (w 0xfc44f481ab00d2 0x116c1b788c1010e 0x38c4e08187001e 0x260c16c83a5006a))) (q (q (w 0x31448381ff040e 0x34a007c23f026e 0x166c343861911a6 0x34a01ac6a30ba6) (w 0x21c1f881ab11a2 0xd41c8845d1182 0x81c09b80c5001e 0x3c10389e8801f)) (q (w 0x3c1d283c4801f 0x4dc0168243040e 0xd60a1833e801f 0xefa071c00f117a) (w 0x278c0c784dd01fe 0x4de090834d0d6a 0x7c409b80670171 0xcc420b4067839e))))) (q (q (q (q (w 0x36c3b6803b07ea 0xe4201dc18d05e2 0x115c01d81eb00ce 0xd42a083df047a) (w 0x90c05781ff040e 0x38c11f800f0006 0xee3e180c6806b 0x3c00180ff03dd)) (q (w 0x66c0e640678722 0xc4205cc243001e 0x118c05c80530096 0x116c22b83390076) (w 0xc102818703d2 0x8fc1438199006a 0x8b41c88067001e 0x3c03382870332))) (q (q (w 0x4406340358722 0x3c00182050077 0x1a42007c035036a 0xb6a01ac88307d2) (w 0xc9c18c404b8402 0x5f439d830680a7 0x21bc0a9816c80cf 0x31e00782488173)) (q (w 0xb6017802d0efd 0x19a013c0270191 0x4d2017c7810352 0x1642033c9010142) (w 0x1374158865d0ee2 0x28625386b50d8a 0x91c125802f103d 0x42c235402f840e)))) (q (q (q (w 0x6141da40c99202 0x6ac46982f281b7 0x27a400882cf1182 0x9ec32d40e38722) (w 0x4de09084a708fe 0x6aa0c6c289122d 0xc3416780510f1a 0x10542088087063a)) (q (w 0x24c40f588c507be 0x150c1f886930c62 0xe9440689e901b2 0xf9c40e4199807a) (w 0x21c16781df01da 0x24c41bb81eb038e 0x150c1ae83f10d26 0xe9422289e901b2))) (q (q (w 0x6643af86b1007a 0xb3c3f9836a83bf 0xddc04380c104aa 0xfc40e388c10c62) (w 0x1ac41d289e901b2 0xa9449881eb0332 0xf40ef89e308d2 0x6f43e941df8d26)) (q (w 0x278c102c37704aa 0x3641f886930c62 0x88c48e80ed1182 0x664358803d03be) (w 0x278c05889be8333 0x441f888c10356 0x2c60cc839113d2 0xfc445780e3010d)))))) (q (q (q (q (q (w 0x1ac2052c199014a 0x222a052c0a50162 0x17439040b1828e 0x38c03a8137010e) (w 0x230446981ab01ee 0x18c44f4801107e2 0x6641c883a5014a 0x1c8402e893c814b)) (q (w 0x38c03a80b5010e 0xfc446088d30356 0xe441d289e90022 0x66405281cf01c7) (w 0x239405883fc814b 0xe440eb80e28163 0x38e4f180a50d5a 0x264237899f1275))) (q (q (w 0x185442f806f036e 0xb4425684cf0a1a 0x1e8c3dc85290a3e 0x1a6c33585fb073e) (w 0x93c0fe41378182 0x1cc0db893b0476 0x12b4267861500de 0xc1420141998182)) (q (w 0x116c30983c700d6 0x6de1b7824d049e 0x116c043830f11b1 0xd94498826f118a) (w 0x14a42a2839d036e 0x17ec01e83a50a0a 0x1614060869b0cd6 0x234c157836f03c6)))) (q (q (q (w 0x77409b83770d62 0x38c06c863103c2 0x294356832313c6 0x1a4c1f889e91182) (w 0x12b40cc87d2826f 0x19ac01e8277026e 0x23044f183f113d2 0x4de07180d90c62)) (q (w 0x24c411d81e911d5 0x1ac43ae81fd02d6 0x1bc03980ed0b0a 0x954127829700c2) (w 0xacc30a87d3066a 0x139425684cf056a 0x27a4335803d04ee 0x36431880c113c6))) (q (q (w 0x4dc1f888c101c6 0x1d9415283a081b3 0xfcc358845b08d6 0xdbc1578377078e) (w 0x15141cf8409080e 0xc8c09b80d90a52 0x1ab44f483f10d26 0x13e2052c03d014a)) (q (w 0xd4c1cb8375079e 0xc8c450839f0812 0x1a3c2a285290a0a 0x1a5c01e82a70b5e) (w 0x111c052845d0cce 0x1a3c191876281b3 0x29422e86a701b2 0xef404340d98a8a))))) (q (q (q (q (w 0x2d41b582cb059e 0xfd402881ab01d6 0x29422e83a508d6 0x1f94075405187be) (w 0x1052071c3df06de 0xc74192858103e2 0x29422e80e3073e 0x36434783df0a52)) (q (w 0x29422e81a502de 0x38e220846881b3 0xfcc1fb87cd0d4d 0xf4152868f08d6) (w 0x4de2a280a508ba 0xf409b880d01b1 0x4de0f6841481b3 0x1a9c2c085990022))) (q (q (w 0xc8c192825f078e 0xe7c227844b063a 0x1aac2ac852906ee 0x1a3c21980a508ba) (w 0x666052845d08d2 0x1cc189808b06cd 0xc7c098855b00de 0x1f041bb839f0736)) (q (w 0x16bc26e86b50d1e 0xf414b82a70566 0x145433385f30d2e 0x117406c86ab0a52) (w 0x22e06c8199014a 0x21a06cc07502e5 0x48442c80af1222 0x23d404d4173807a)))) (q (q (q (w 0x160447f89c10336 0x22c40b9806100d2 0x93425687630d4e 0x199c06c8391052e) (w 0x97c2cc86970be6 0x1aac12a862d007a 0xacc15a80a508ba 0x147c27e808b09ca)) (q (w 0x107a0b9c5230e6a 0x105404383c7059e 0x1a9c2c081ed109e 0x5cc18e8323064a) (w 0x93428f850d0a5a 0x17cc33380d90722 0x95431683770d2e 0xad4052845d0d56))) (q (q (w 0x1b20b9c08b09ca 0x7b425e88710e62 0xc8c19286a70b02 0x9341bb8173073e) (w 0x3641c882b3052e 0x166434b85f30cce 0x1aac12a862d04be 0x117404584e5056a)) (q (w 0x1174347803d014a 0x41c01f406d814a 0xcd403f8093017e 0x57a01fc7ef00d2) (w 0x2bc31682910336 0x47c090861501da 0x1fe01e80a508ba 0x23c4d1846f01e1))))))) (q (q (q (q (q (q (w 0x6940b789c1041e 0x3b4148828f032a 0x199c2f9869704ee 0xf414b80a508ba) (w 0x24e039806f00c2 0x9240af8153067d 0x47431680af01e3 0x160403f80930fa6)) (q (w 0xa5c10c816b007e 0xad41598391049a 0x1394256849301b2 0x1a5c01e82770116) (w 0x29422e86670be6 0xfe052845d0cae 0x21c1b787f701d5 0x1bd428f8859073e))) (q (q (w 0x1a3c30a84a90d6a 0x11a03fc0a508ba 0x11ac04380b10602 0xe7c1b780eb0fee) (w 0x1ad428786f50a3e 0x199c2f984a70952 0x20440ca81a50d1e 0x5ac052845d007a)) (q (w 0x93c14e8758808f 0x23c4d1846f08ea 0x3b414781f7041e 0x1bc03980470fa6) (w 0x7840ee81a500fe 0x9dc40889e3032a 0x199c2f98697007a 0x3040b5803f0d4e)))) (q (q (q (w 0x11e052845d0c5a 0x11c1c881d70cad 0x29422e803f0d4e 0x117443981a4808f) (w 0x912037c03d014a 0x1bc0a981d9001e 0x3e135803d02d6 0x2b407d84bd03dd)) (q (w 0xb3c3d1836f001e 0x9ac4278731010e 0x1174347816b01c6 0x7ba007c03d014a) (w 0xb3c07680870502 0x6ac07588e30f72 0xe4401e868f001e 0x278c0f1858103ae))) (q (q (w 0xfc35381cf008e 0x3c2007c0a508ba 0x2bc05a859904d6 0x278c0eb8391001e) (w 0x1174353803d008e 0x912007c03f014a 0x34c0d5403f818e 0x27a400883f11182)) (q (w 0xe44043845b06de 0xfc0a9815b0302 0x117415281a504d2 0x11e01e82a3014a) (w 0x6ac0a480d3010d 0x441f889131182 0xa8c15281a5074a 0x117402386ab007a))))) (q (q (q (q (w 0xc4f48391014a 0x1bf4286880a80df 0xac41f8814909ba 0x6ac124825f015e) (w 0x1bc09f83a302b2 0xa940d289e3052e 0x117402386ab0546 0x1be01e81d3014a)) (q (w 0x27a41f889bf1181 0x6ac15884dd0d6a 0xe44037824d04ce 0xa940d289e3052e) (w 0x29422e803d0546 0x6ac42e808680df 0x2264133804105d6 0x1a3c0368377039e))) (q (q (w 0x54c4f483f11182 0xe9402386ab00de 0x117415281a513c6 0x10601e82a3014a) (w 0x2dc21080eb06d1 0x143406583f1136e 0x18b412982b109ba 0xa5c052845d0082)) (q (w 0x30400e404793c6 0xa5c37e841d0eb2 0x1174020862d04aa 0x1aac46089e3014a) (w 0x1602037c0a508ba 0xc8c19286a70b3e 0x21c06082cf0f46 0xfc44f488c51182)))) (q (q (q (w 0xa8c15281a5074a 0x11c2cc80410c5a 0xf4052845d00de 0x117402385990022) (w 0x29422e868f014a 0x13cc195839c80df 0x1ad437880bd0262 0xdfc15884dd09c6)) (q (w 0x1fa045c2550702 0x1aac1f889e9064a 0x1a5c2c0868f0116 0x278c14b86670be6) (w 0x16bc15182a5034a 0x104316803d054e 0x22e03780a508ba 0x1aa049c3df0829))) (q (q (w 0x24c35386130652 0x199c2f98697063a 0x22430986a680d7 0x1ac1ce807f0262) (w 0x137428f82b1049e 0x30430a86eb0d6a 0x17cc34b83f106ea 0x6944f182970cce)) (q (w 0xa9c2d782a3054a 0xdbc020862d007a 0x29422e868f00de 0x1aac1bb801c80d7) (w 0x104347806b00ff 0xa940d281e900de 0xf415180a508ba 0x23643f2406b8116)))))) (q (q (q (q (q (w 0x166415182a5034a 0xf4037836f008e 0x29422e806b00c2 0x1174037804100fe) (w 0x29422e868f014a 0x11c2cc80111182 0x26f2020c0a508ba 0x9a401f4047815e)) (q (w 0x15743f7406b82b2 0xa2c4f3406f83c6 0x1aaa03fc223041e 0x3b400787b906ee) (w 0xc2c115807f051e 0xf435380b10646 0x30434789e90082 0x2304052845d0c5a))) (q (q (w 0x2417f408987e2 0x8ac111820f00fe 0x2241fa8041007a 0x203402881a480ff) (w 0x81425386ab0a1e 0x1fc14780ed0fa6 0x10401e808907ee 0x18b434783f113d2)) (q (w 0x2304052845d13c6 0x11aa028c04108d6 0x21cc1c8407f8082 0xb1c036890d03ae) (w 0x1043538323001e 0x278c34783f113d2 0x2304052845d007a 0x2bc1708010801f)))) (q (q (q (w 0x1a3c47187a30b32 0x1efc04382cf1182 0x117403f83f7034a 0x3c1d28051014a) (w 0xe42043c3f113d2 0x62444c8249008e 0x21c18e84150302 0x1b41bb84ad039e)) (q (w 0x27a402086ab0332 0x1444f1868f07e2 0x3c1fb81a51182 0x11e052845d00fe) (w 0xb2401f817b0e65 0x11c0718269047a 0x3c1fa83f7034a 0x104052845d007a))) (q (q (w 0x273a007c07f00a2 0x7fc14780fd01aa 0xf40208051001e 0xf602a8066801f) (w 0x89409c81610381 0xfe00788250f2e 0xfc004819b0075 0x3c48186ff048e)) (q (w 0xec07f87808077 0x240c37f8247007e 0x76c2f1403b801e 0x3b414b80ff09ea) (w 0x28406d865c807f 0x21dc2c8864f04d2 0x1ad428784dd0562 0x106126811d094e))))) (q (q (q (q (w 0x143436282d3089d 0x175426e84df06fa 0x171c2e082690562 0xa94020858910ea) (w 0xec0078297049a 0x27c076803f018a 0x3c48087810442 0xfe057803b049a)) (q (w 0x11b420688c907f9 0x67411288270e46 0x51c21f880304ca 0xb4001803b028a) (w 0x672016c00f004e 0xc01d82410322 0xa24016800f004e 0x31401d81f3007e))) (q (q (w 0x1ac085888c8083 0x3c144802d0082 0x6442a3402d807e 0xc013802d0e76) (w 0xb601d8241001e 0x1c8c16b82c31039 0x28c11288f30312 0x8a40cd813503f6)) (q (w 0xf40d482890076 0x10601f800f005a 0xa2402083510a8d 0x3c016803d007e) (w 0x8a40d4830704ce 0x3c01f802d007a 0xa94064402d8076 0x1c42fc8133000e)))) (q (q (q (w 0x5f401780ff01fa 0xec007802d0efe 0xddc14c8168805b 0x2017c44712c2) (w 0x4c08185dd0c6e 0x33c066827d0086 0x126c15881210122 0xda428a84e5095a)) (q (w 0x201dc0b50f1e 0x10c00981030bba 0x24406780cd04fa 0x12b424d811d0242) (w 0x20c22786fd0ab2 0xaec2178433086e 0x3c05a803b067a 0x2584009c02d116e))) (q (q (w 0x93401681150bde 0x10dc40d891a807b 0x3c01e81290e2a 0xeec112403d805a) (w 0x3c01fc9250e2a 0x97c009403d807a 0x20c08a89610252 0x4e016803d0bde)) (q (w 0x4c007826b007d 0xfe4878010807b 0x15c2020c2250026 0xcec0e640478aae) (w 0x50446a8197039e 0x1c3443d80af0186 0x17bc01b801102c2 0x104126826704c6))))))))) (q (q (q (q (q (q (q (q (w 0xb400988b7044a 0x23e40f384148083 0xc7405583c70342 0x237c225809b048a) (w 0x147c2a8824d073e 0x10b4219850d0fe6 0xf4041802f070a 0x164009801110f6)) (q (w 0x3c02088c70bde 0x1c3406b4051805a 0xda41b380af059e 0x44017805900a2) (w 0xcf401e80830026 0x3c02089610862 0xbc0ea4013805a 0x10aa016c961070a))) (q (q (w 0xeac04e403d886e 0xe616280388083 0x1ba028c1eb038d 0xe0c10f4055864e) (w 0xe6199803880cf 0x1fac2278019042d 0x185200cc0431276 0xe42035c0010086)) (q (w 0x73c0f486eb00ea 0xb3c034829e80db 0x1c640d88f280df 0xb7409e863709e1) (w 0x9e410a830306ae 0x113c228812b02e2 0x8e411b839b0b76 0x1434267851f0aa2)))) (q (q (q (w 0xddc01683690a2a 0x118431f402d8346 0xb415a407f8d2e 0xda428a84e50562) (w 0x18da016c37704aa 0x226333808788c2 0xea045c3770aa5 0xb41c2403b86fa)) (q (w 0x23445b80c1067a 0x1d02016c5ef0026 0x10c00d812b042a 0xdac0d181710132) (w 0x185411c823710be 0x133c28682b50fa6 0x15642a884e5095a 0x10cc01786fd089e))) (q (q (w 0x3c12a802d085e 0x3042f7808900fe 0xb6009808d116e 0x254c1c281f90155) (w 0x11a414b82b1049a 0x145428684e50a3e 0x3c21b80c106d2 0x8a40d880368127)) (q (w 0x12dc3c584690fc2 0x89419e809306de 0x20c38a8437085e 0x23445b85ef005a) (w 0x23ca016c013001e 0x11a4049c2a50546 0x1c5421b878b0133 0x95a04dc02d001e))))) (q (q (q (q (w 0x165c00881eb0062 0xa8c1528555044a 0xc4c33d40318126 0x143439a836d080e) (w 0xacc37584dd09c2 0x1e409a409d8182 0x55c421819b0396 0x75c0f183910b0e)) (q (w 0x14dc357809d039e 0x18cc19e83f30062 0x24c14b82250692 0x3c216846908ca) (w 0x26c2ea865d005a 0x1d82018c01306de 0x1bc14f858700c2 0x144173406f859e))) (q (q (w 0x43c0aa806f0d4a 0xcf41c6838f05c6 0x19ec1a481bb0a56 0x444056406f8846) (w 0xa9407380e90526 0x3741398747031e 0x209401182a90dc2 0xc03a814b02ba)) (q (w 0xb3c35283c502ce 0xcf403a829f0596 0xe4431980c10cba 0x10fc211806f0cf6) (w 0x18cc1a483470062 0x3c1b7809b0baa 0x19ea011c02d0026 0x157c44f4031937a)))) (q (q (q (w 0xa3c29588ef052e 0xe440dd875d123a 0x12b430a80610062 0x1e3c28a80ed09ca) (w 0x1974060885f0692 0x4c00785d50c66 0x8e011833d005a 0x1e3c27280ed0da9)) (q (w 0xc642f80c10a2a 0x1be27287530561 0xf6404c409d8a2a 0x257c007409f886e) (w 0xf0c172838a8143 0x284049817d04de 0x8941ad809f124a 0x3c01187150136))) (q (q (w 0x55c0ce4023805a 0x1f4389828d0286 0x3c21882250786 0x63204dc2e505de) (w 0x137400882b3039e 0x1f4c11986b50b3a 0x48204fc29701da 0x23744ab40a18686)) (q (w 0x1b405082fd033a 0xd7c35783370b0e 0xe4c14a82f70612 0xa940498463013e) (w 0x30432e802d052e 0x10fc2ea80130c66 0x1b9c33d8695085e 0xa02036c00f0046)))))) (q (q (q (q (q (w 0x1542c380a183d2 0x3b407e86af0272 0xfcc1fd83f5033a 0x1f4389828d051e) (w 0xb2433d806d08d6 0x10fc32e85d5005a 0x894373842f087a 0x15600780230862)) (q (w 0x1b603e87fd08d5 0x27c051c7490725 0x18cc2ea802d00da 0x10bc21f865d0026) (w 0xb0c00780230dce 0xb5438f40a580aa 0x3f404f81390a5e 0x150c47780a301fe))) (q (q (w 0x18cc32e802d014a 0x10bc21f85d50026 0x8c21882250dce 0x8e02a82c3001e) (w 0x3f41e1887d11b9 0x15bc14085db05ae 0xf1c15981cf03c6 0xc8c29487df09ca)) (q (w 0x10fc219801311be 0x3c2188225085e 0xb40dd802306ee 0xf540f5841080ab) (w 0x27e1fa854311e6 0x95400880550c5e 0x12ac11782c9044a 0x10bc21f843d0862)))) (q (q (q (w 0x111c009800f005a 0x20ec0dc40558046 0x1e8c1e380ed0596 0x196419187df0f72) (w 0x44052c377013e 0x15430f80c1015b 0x8bc16482250866 0x10fc21e84310956)) (q (w 0x4c007802d085e 0x16f202ac023088e 0x2842b740b18eae 0x3f447987ad0272) (w 0xa34147819501da 0x2b2050c0110376 0xa5c05080c104aa 0x12ac1bb80b100aa))) (q (q (w 0x8942198013045e 0x10f4164802d087e 0x10c40118447085e 0x12b44de4055801e) (w 0x29422783910ab2 0x187c32880c106ee 0xb7c10a80408143 0x1374226844f0562)) (q (w 0x4ac0e881d70d8a 0x1b0443284a70d6a 0x30403a89bd0552 0x23c1e380a68083) (w 0x4e436088650786 0x72c140806105ae 0xd94479815703d2 0x17b434582ad0af6))))) (q (q (q (q (w 0x111c13b837702fe 0x12b43ff408f8182 0x113c14b8559051e 0x6ec04f808f0dfa) (w 0xebc20c80410722 0x27e1fa856a811f 0x1b3c18e83230c5e 0x284047870f0c4e)) (q (w 0x27c130408f888e 0x17241bb86cf063a 0xb2402a808f0b82 0x10c411284330026) (w 0x8c217843f087a 0x14ba02ac00f005a 0xa5c2a1856704ba 0x1b3c37e8261064a))) (q (q (w 0xb42e085c906ee 0xe42b7408f8046 0x1fbc04d806d00fa 0x1bf40de82970fa6) (w 0x4e416a80ed0026 0x23c05180ff01fa 0xb421f80550586 0x10bc2198431044a)) (q (w 0xf0a01cc023001e 0x129c0b186c50326 0x1c3c2cb87d30022 0x1e2430f406d888e) (w 0x1b422780390ab2 0x10bc2198013011e 0x4e416a80ed0046 0xb0c05180ff01fa)))) (q (q (q (w 0x3c2188225005a 0x24c03e403980aa 0x440b183c307b6 0x4e416a8039045e) (w 0xb0c05180ff01fa 0x10fc016801300aa 0x8940118447085e 0xa3a01cc00f0862)) (q (w 0x8742644055852e 0x10415881a3075a 0x53409580750d82 0x26f435a84dd0552) (w 0xddc32840418182 0x154400c861480db 0x145428684ad099e 0x192c03683690f1e))) (q (q (w 0x30413b800f0832 0x12ec167815080db 0x11e409d893b06da 0x25c0fe86f90a1a) (w 0xac43ac84dd025e 0x1cc076828f052e 0x26f430a87d30086 0xd5203ec0c104ee)) (q (w 0x12e427584b30756 0xb24180804102a2 0x7c1678171042a 0x1fac1b682b50562) (w 0x11fc28784dd1276 0x1f425386b50d8a 0xc41bd83730182 0x1b401883770cc6))))))) (q (q (q (q (q (q (w 0xcf4011802d0832 0x7e0078039068e 0x14a436784e50e6d 0x1b3a020c8df0646) (w 0xfd42b58433063a 0x187c020862f0a6e 0xb24223870f0c4e 0xd1c0118013003e)) (q (w 0x18ba00fc00f0072 0x189c08780410e3e 0xe341c7801105c6 0xd9c16582cf0c56) (w 0x3c3fc87f31256 0xe419e8023005a 0x4c38780130c3e 0x5fa036c023088e))) (q (q (w 0x11340a582e70d76 0xe4426785511276 0xdb403a85150a1a 0xe419e8447053e) (w 0x8c1bb806d0182 0x5fc1de86ba811f 0xb2c1e38377088e 0xf1403e88808127)) (q (w 0x1bec2ac814b095a 0xadc1658093089a 0x15542198423011e 0x8c016800f0832) (w 0x7c1618039067a 0xe42047c06d0182 0x11a415489d10e3e 0xef41e184230296)))) (q (q (q (w 0xb2c167868d07a6 0x12b403e40938182 0x24c331836d0a2a 0xb420c808f0ca2) (w 0x7c0078039067a 0x8c1bb806d0182 0x64018864a803f 0x12b426785510c2a)) (q (w 0x217c3c785150a1a 0x106403680c1003e 0x8c0168277001e 0x172200cc039067a) (w 0x7e2e085d10082 0xef40f884230131 0xfd416483d3117e 0x14a2018c5170ad6))) (q (q (w 0x1b3c1cf843300de 0x17240188567064a 0xd9c165810d003e 0xd1c19e81bf0a1a) (w 0xddc2e4401f8b82 0x8c0168019003e 0x1c3a00cc00f0072 0x239a00fc44704aa)) (q (w 0x20418b80bf0176 0x12b402a84fd066a 0x3b4294851f09ca 0x1a419287ad073e) (w 0x111c379801f0c4e 0x95431485d90c42 0x43c4d48134803f 0x4417182950376))))) (q (q (q (q (w 0x7c1a4838d071e 0x3c01680b10c5a 0x95401c8447045e 0x7e00980230032) (w 0x6ec0dc81ed0695 0x237c03083910cb2 0x12b428f8615137a 0x1e3c28a850d01da)) (q (w 0x304328837710be 0x217c1bb84aa8063 0x15cc19a84a70a1e 0x7c30f80c10062) (w 0xcf41a480190162 0xb4009800f0072 0x193400cc023088e 0x8c1bb866e803f))) (q (q (w 0x85437e40318032 0x10bc021843303fa 0xcf430a87eb0036 0x1fe40de86f906d6) (w 0x106410281bf0fe6 0x8c0168277001e 0x197c022866f0182 0x8c22380130c46)) (q (w 0x1714018801f0032 0x73c4ab40198032 0x4c00c801c8037 0x66112805e8027) (w 0x7e002800900f5 0x257c3f081b10a81 0x2c42ea40238e2a 0x16444358820805b)))) (q (q (q (w 0x1f82018c5c10c3e 0x256201cc95f0362 0x1060a1822511ba 0x230a022c3350af5) (w 0x7ac1504055887e 0x1be37c81be80db 0x1f631580c10b99 0x23e32c83230c99)) (q (w 0x17ba049c2230025 0x257c14b808d136e 0x4c0fb800f12c2 0x9a40428018812f) (w 0xcc21b8115012e 0x6600780390126 0x16e449282c10155 0x641c4838704de))) (q (q (w 0x1e2c1b78059070a 0x10dc01c80930066 0x6600787e107e6 0xd9c42f888f00f9) (w 0x1f61b3810d06d2 0x21646f87110c35 0x3a04bc1eb01a1 0x10dc3c5409984fe)) (q (w 0x27e0fb80128137 0xe42050c74f0b51 0x187c43585731382 0xb440c540a380c2) (w 0x3c1018012814b 0x26c1148032814f 0x12a2019c95f096e 0xcd41928069024a)))))) (q (q (q (q (q (w 0xdbc25b865c8137 0x93428f839b135a 0x2b630a88650d6a 0x14f2019c0390065) (w 0x3c05380dd112a 0x1ca44dc81cb0026 0x2de019865c8163 0xdaa05ec2090025)) (q (w 0x7ca062c2cf06ee 0x30e0cf81410186 0x79c005826306a1 0x31e012807b11aa) (w 0x624063877f0bdd 0x31e3038161001e 0x80413183510e19 0x68446a81e70016))) (q (q (w 0x31c391802900f6 0x2e3038161001e 0x243c427820100d9 0x3c303800b0053) (w 0x178c01385ee8017 0x3c303816111aa 0x6b448085ee804f 0x3c0e2818303ea)) (q (w 0x7c013800b0c0e 0x9e37f85ee8017 0x3c30381610016 0x7d40c180268017) (w 0x72c39281a7001e 0x9e30381610016 0x1ee43b82010025 0x1c940d3802703d6)))) (q (q (q (w 0x3c0b0800b0396 0x7a403d400b8c0e 0x2c007860703ca 0xa0405e85e2804f) (w 0x3c005802711aa 0x472005c60702c2 0x1a4311402780d6 0x1a433d406b8ade)) (q (w 0xc943d1407b8b0e 0x1be424a40bd859e 0x3263818334818f 0x3a065c54b001d) (w 0x1400980d18a7a 0x1dc29540058012 0x10a4026400980f2 0x52c37a894f0202))) (q (q (w 0x26c06484a90d4a 0x81c31980c10c2a 0x1a24030801303ee 0x392026c67b0d2a) (w 0x165c012802101be 0x14ac093846906de 0x13c07d82870f56 0xc94026801301da)) (q (w 0x19ec2ea80610d2a 0x14004800f0b0e 0xe444eb80b0800b 0x175c030886b011e) (w 0x81c30f80c1015a 0x17bc053801303ee 0x19342e082350ae6 0x2c40f488768013))))) (q (q (q (q (w 0x1a41c885731372 0x187c056806110d6 0x29c00981f7040e 0x3cc31a864d0b82) (w 0x4c2004c5c10012 0x1cc08d84d9059a 0x3bc05284d88043 0xdbc1bb80b6804b)) (q (w 0x275c1e58540809b 0x15cc18e82270a86 0x1eb41cf87090cb2 0x143c28f802511be) (w 0x192c2f084a70d6a 0x1852012c64d0c9e 0x13401287d30042 0xb3409885eb0a0e))) (q (q (w 0x4c103861f0182 0xe541cb85ef014e 0x170420c864d0012 0x194c32585e10b4e) (w 0x1e9a004c6510c9e 0x29c019802307b2 0x2741b540218032 0x5f401883c30596)) (q (w 0xe4400880f704e2 0x115c126836f003a 0x55c1ee8282804b 0x29c22b802500e2) (w 0x109400c820703ee 0x1c2012c0130042 0x64053802507b2 0x960098021084a)))) (q (q (q (w 0x1c2018c10501e9 0x6405380250f16 0x860098021084a 0x249402f818104d9) (w 0xac4159824d039e 0x2403e851509ca 0x1b1c14b828506de 0xcf423480330046)) (q (w 0x81c00e8437007a 0x640538021044a 0x7941b140218026 0x6143b8402383d2) (w 0xedc28a8559076a 0x25a012c00f040e 0x804007403384ce 0x136215800e807b))) (q (q (w 0x3a027c42f001d 0x108c007405f884a 0x1ce103800e80e3 0x3a03ec20b001d) (w 0x2384007408f8412 0x276420800e812f 0x5da052c8c7001d 0x10640bc40ad8832)) (q (w 0x34e2fc800e816f 0x3a06ac419001d 0x15400740398072 0xa6014800e80ab) (w 0x3a025c04b001d 0x8400740098012 0x32c14d8290801f 0x31e06380cc8043)))))))) (q (q (q (q (q (w 0x32e4df83790da1 0x1f7a06cc33d0099 0x36e0418385005e 0x124208831d078e) (w 0x150c40d81ad0866 0xe601c83f708d6 0x832024c02b0015 0x4b206fc0130446)) (q (w 0x72a071c6610182 0x55c38f83cb02ea 0x29c036803910de 0x1e6a01cc0890026) (w 0x170c11780f700ea 0x4c0fb800f0022 0x8c432f80390722 0xf1c09b85748073))) (q (q (w 0xc541d98069063a 0x144437a85310636 0xae415b80c1025a 0xe43328661057a) (w 0xae449b85c28113 0x53c1dc85330a06 0x199415b82bd0c12 0x2242e140398072)) (q (w 0xe432f40898cbe 0x38c2e140398112 0x22427f856c8113 0x19a415c82b70cc6) (w 0x4a01cc65f0072 0x1884043808980e6 0x48201cc6670072 0x139425682b50036)))) (q (q (q (w 0x21e28b84128037 0x27e23f809f046d 0x1a942d683770f55 0x147c3e4808281c7) (w 0x216407140e589fa 0x3cc00b870881c7 0x15a42b28377059e 0x1a403d857f0ae2)) (q (w 0x149203dc03901c6 0x19dc1bb83c90ea2 0x1ec33985770cf6 0x1ee01a896101ca) (w 0x159c1bb80170179 0x17142df85d50b6e 0xd44b0807b0b9a 0x1a408940178072))) (q (q (w 0x1ee056821101c6 0x2f643187ad0b05 0x38639180e10015 0x14c30a82cb0386) (w 0x1cd405e811300d2 0xe7c2948523095a 0x1ec05680b7036a 0x20205bc961006a)) (q (w 0x11bc311800b0142 0x18c06080bb09ca 0x1eac3dc852900ca 0x19ec33b83770f0e) (w 0x179431c88610aee 0x39403d80b70ce2 0x440da8961015a 0x2e01c8035070a))))) (q (q (q (w 0x185416580e10119 0x394256873500a6 0x2ac294852300d2 0xddc1cf8047116e) (w 0x16400b8011036a 0x25841c280350016 0x9343b3400b8106 0xb2c04680290e46)) (q (w 0x12b430a80e30632 0x1b1428f84fd0a52 0x5e1bb839f0a42 0x22dc00b8069008d) (w 0x20c1c2800b0022 0xc94023400b92c2 0x6402c83850016 0x4c03980aa8017))) (q (q (w 0xd614b8980802f 0x11ba023c03908f1 0xe400040538072 0x18e01c80668003) (w 0x102013c039004d 0x58400d4039828a 0x19603c82508083 0x9a033c43301b1)) (w 0x33c048836b002a 0x133424c84830a26 0xac0b30fd6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17530678889124769464139782),(2,1116995523670302840),(3,98967590600839),(4,1278016),(5,102265051619472),(6,98967590600851),(7,249),(8,1425561),(9,178),(10,14623272666887563845214524553887449113),(11,16107626608),(12,2039994),(13,130872677081342682534764566),(14,1491030),(15,9866182799),(16,846779546028163206),(17,810745251450986638),(18,463044887513483506840194244633),(20,1085494516138827951),(21,12281446447),(22,136351656124446),(23,12483240025),(24,282278439581799577845237981194),(25,1085468127255666841),(26,1441255792728088631),(27,102266662387880),(28,1022419381807079593),(29,460550267830307604527801688089),(30,12282405043),(31,1040432681274720409),(32,1072125896239518559547852840982),(34,10552186181290064863254),(35,1823976541990764550),(36,15503646784),(37,100617461899414),(38,16376414418),(39,16376283314),(40,1085494518957334697),(41,1751918947952836614),(42,1482909),(44,1523790),(46,127008760193063),(47,16443531443),(49,2454453846526653377813211638865942),(50,1085463728604979335),(51,15167561811),(53,819734300642762767),(54,1085466478256726191),(55,1400686010471817272),(56,16443531475),(57,12550856883),(62,12550824083),(63,1523813),(64,960738189015586725194300145681),(65,16644522104),(66,34155954870290006558785615),(67,1085497266796888209),(68,1532087),(69,4464634536726975143992),(70,12483739702),(71,12282388627),(73,181),(74,124528251687765581851271193),(75,1933525),(76,846779546028277914),(77,31133418915283601272782865),(78,8338770594511855861814),(79,231450956193814),(81,761143525021712399),(82,15168102581),(83,1532085),(85,16107651184),(88,842269899086766222),(92,6863013053119621095596),(97,614074481362280256629311094918),(98,103367622153040725921095702),(99,11474271161402553188372),(100,23878314304437908421132305),(101,29319661219454987001913369),(104,102816350814342),(105,15168135349),(106,115),(107,15436562534),(109,1116994969954746448),(110,98967590600871),(111,12483739794),(123,12215058455),(132,100949106403997718168084494),(133,130304208887976),(138,12483493912),(160,95117554827398),(178,74962256293718160435437736),(182,837766299459616934),(223,1855549572836237368),(265,1441218405574451217),(269,842269349196734603),(274,1884387),(275,15435620416),(279,136351656902713),(301,15237447501882203758617),(320,1040428282691068039),(342,34155069282441684479819793),(368,824254950418882710),(371,9150666051479267565734),(387,98967590625448),(410,1288072926217814033),(450,1523808),(456,1425454),(465,100616656593031),(467,837765749099577482),(472,136351656296505),(486,86744892178375571109584952),(568,1860017436120989718),(579,571996609764109550677930729494),(588,3514649),(597,136351656443961),(609,1544801200426909752),(615,3547447),(626,3547457),(638,3383631),(646,3383639),(649,3514711),(682,16376529100),(688,3579064711052628934670),(715,16644243545),(759,1523776),(769,12618009843415447429145),(778,1288077325875011598),(871,4464634536726706651192),(872,157786428866640),(886,103914385440826),(889,9150404794861318774800),(891,1040432131049119914),(892,3383607),(901,3209985700644520189978),(902,1040432131183337622),(903,136351656386614),(911,1085494517078286505),(912,3247018808625449869326),(916,842269899086766219),(919,1117025214175502509),(933,13872496542762075086873),(937,1998909),(940,2398346976349900914710),(951,1067480117562171565),(973,2066283061724846407694),(974,792729753094414482),(977,3579064714900986707990),(982,3579064710499651502097),(984,3579060201952221806617),(986,1396214294534086678),(987,2066283061724846440470),(996,1585333595798167632),(1021,86749319824808420141703193),(1033,15839109277),(1046,1116992773347090489),(1050,819754099772031030),(1063,1040432681274704047),(1079,810744701695393960),(1081,846779546095444141),(1086,102816283992218),(1087,127008760971398),(1100,828762948562706598),(1106,102266997956777),(1115,1523742),(1130,96768768655499),(1135,1585329197751664719),(1145,124806650757288),(1161,1040455771018829958),(1163,842269899086971035),(1184,6442901527),(1200,1523798),(1220,55012581810496695578968118),(1236,96218610016391),(1243,3210026235790281293849),(1244,842269349196734606),(1246,1288072927291629590),(1247,10551929466763308425241),(1258,1000285777286429105597358293021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082062 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x9e02d82ab0231 0x1eda02dc3770da1 0x1fea03dc2590166 0x9c0064091863a) (w 0x61c1e1400d8152 0x1ed4027402782f6 0x22c2948433099e 0xd4234404f8736)) (q (w 0x1b3c294843309ca 0x3c2cb4035873e 0x9612f80248117 0x2582050c0890105) (w 0x229413a40a98112 0xf6039803d0052 0x2464df80910195 0xf6045803d0722))) (q (q (w 0x18c29480410721 0x22c01e80ab11be 0x4c039807f04be 0x10cc261403d816a) (w 0x89406b804d018a 0x2d401d833d007a 0x4c03988b700b2 0x26201dc08b04be)) (q (w 0x28c07685ef0dda 0x1c843d8809b08c2 0x195432b8391016a 0x1242e082270c9a) (w 0x2a401d802b0012 0x8c406a808b0142 0x172401283848057 0xac32886950cfa)))) (q (q (q (w 0xae04f8520804b 0x13c28f833d04b5 0xc7404a403b8736 0xb3c06287a30a1a) (w 0x10623881be807b 0x232024c01303ee 0x20b4024404d804a 0x94026808301ee)) (q (w 0x21ca024c5ef0116 0x1b438f8835054a 0x184058806a809b 0x1b402682cb0e42) (w 0x188c00e80910722 0x8c058404d8c3e 0x15bc1c880610047 0xf3415680630242))) (q (q (w 0x134315404f8c52 0x8bc027862f007a 0x188c05380130c3e 0x35404586330b7a) (w 0x12401280f7003a 0x5408180c6807b 0x19744db870b046e 0x17fc00981f7045e)) (q (w 0xc200ac277003a 0x334301874b06b2 0x1be424c85130aa2 0x1e6c11b8043099a) (w 0xec00981f700f6 0x354045801504b2 0x9dc01280f7003a 0x170200ac03d0092))))) (q (q (q (q (w 0x4c0fb823700de 0xf400a85d504b2 0x5601280f70116 0x8a018c259013d) (w 0x1841c88385014e 0x129c0228615137a 0x1a542e4866f0062 0x7407b80150c4e)) (q (w 0x26a40104015804a 0xa5c1c885630132 0x1d64076807500d2 0x8bc07b870b0f36) (w 0x4c0fb80730b1a 0x16442ca8589022a 0x3c00a8593002a 0x6c0a58238802b))) (q (q (w 0x15bc03581088037 0x1c06e887e8043 0x960198014800f 0x6a018c76f1025) (w 0xe4028401b899e 0x7b4043403383d6 0x30c047870c8073 0x235437b803b8282)) (q (w 0xa40f680650172 0xa0401d402982c2 0x79446a88990dee 0x584014816511e6) (w 0xfdc04b80388053 0x7b443780150022 0x1a01cc0150022 0xac46f400791e6)))) (q (q (q (w 0xbc04680c104aa 0x22dc04180590156 0x258400880290072 0x24c00480150016) (w 0x7a40b640098032 0x54008814302ae 0xa400483848053 0x154004c0150016)) (q (w 0x5401880108017 0xae004800b000e 0x45a00fc01f01bd 0x54091800d0f3a) (w 0x72400f846b0216 0x11ac08581af0366 0xac00a80110556 0x1e004800b000e))) (q (q (w 0xb5c16183fd08c9 0xfc427805f004e 0x99c1d180251226 0x2e00a80110286) (w 0xe4c16180710aa9 0xc07c805705ae 0x2c00f83a7039a 0xcc17380090052)) (q (w 0x55c0a1816d004e 0x6400380150022 0x1e04d85868007 0x16f401683770069) (w 0xda004c5c10baa 0xc8c00b80250e5e 0xddc16780a50f46 0x44041805901ae)))))) (q (q (q (q (q (w 0x2e1128961002a 0xf24042806701b5 0xddc39780ab0646 0x20c02c80d7006e) (w 0x2c05782e10096 0x8944b080150022 0x312005c3850006 0x304006c01b0a2a)) (q (w 0x16406b808d04aa 0x5400885ef0106 0x22dc005800312c2 0x732001c019070a) (w 0x3240a58469050a 0x7ac183400b83ee 0x7340e582e7032a 0x324005814b00be))) (q (q (w 0xddc00280230b0e 0x7400a80110e1e 0x4c0fb80a70112 0xc9402d8334802f) (w 0x7e319856f0033 0x32402f805d0f45 0x142c3800b064a 0x1d62002c01303ee)) (q (w 0x7dc2b986f30ea6 0x121a005c01300be 0x1454005836b0596 0x642b986f30036) (w 0x54008801f000a 0xc00b8089003a 0x8c03c8988800b 0x1e403b80d08017)))) (q (q (q (w 0x4400280178046 0xc00980a7002a 0xec41bb8040800b 0x14326867b0c46) (w 0x4c0fb8089003a 0xa744ea40058006 0x402382130102 0x14a417c84e500a6)) (q (w 0xc943d687c90ac2 0x18b4005856f00d6 0x18a42ec870f0c66 0x30405f861f0c46) (w 0x4c03e80050176 0x9dc00a8011014e 0x60018089003a 0x5c2b383250011))) (q (q (w 0x162e280a70026 0x7400a80110002 0x112000c0030112 0x29c00984a7002e) (w 0x189c2558941013e 0x4004c5c90cde 0xc04480150022 0x245c068887c8003)) (q (w 0x86c4dc81e500f2 0x2e00a8011032a 0x1f22000c00f0001 0x15bc27e83250a3e) (w 0x1ca404e401f8042 0x34c41a81e91352 0x18ac00f800b044a 0x7400a80110c66))))) (q (q (w 0x2e00080030112 0x32003c0070d49 0x642bf85730de6 0x5c00e80c1000e) (w 0x2c11280d30026 0x22400080150022 0x19c22740078006 0x89428a855906d2)) (q (w 0xec41bb80c10036 0x1c326867b0c46 0x400e80150022 0x4400280030112) (w 0xc044801d002a 0x22400a80110012 0xf0006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h59 h61 h95 h96 h97 h109 h110 h111 h114 h117 h123 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082062 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1265,Z2878,Z4014⟩,⟨(R Z378 u16 16),(R u61 Z1467 61),Z3335,(R Z4118 u107 107)⟩,⟨Z671,Z1905,Z3684,Z671⟩,⟨(R u82 Z1000 82),Z2240,(R Z3913 u117 117),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1316 82),(R u61 Z2931 61),Z4036⟩,⟨(R u65 Z446 65),(R Z1525 u62 62),Z3452,Z4154⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2016,Z3760,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),Z2488,Z3942,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1375,(R u126 Z3003 126),Z4059⟩,⟨Z531,(R u34 (R Z1729 u2 2) 34),Z3542,Z531⟩,⟨(R u82 Z902 82),Z2068,Z3830,(R u82 Z902 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2643 u119 119),(R (R Z3966 u79 79) u96 96),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1418,(R u63 (R u61 Z3139 61) 63),(R Z4081 u107 107)⟩,⟨Z610,(R u34 Z1814 34),Z3617,Z610⟩,⟨Z961,(R u98 Z2158 98),Z3881,Z961⟩,⟨Z1200,Z2692,(R Z3987 u96 96),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1277,(R (R Z2884 u55 55) u64 64),Z4020⟩,⟨Z403,Z1481,Z3352,(R Z4122 u107 107)⟩,⟨Z680,(R u98 Z1932 98),Z3703,Z680⟩,⟨(R u82 Z1011 82),Z2269,(R Z3919 u79 79),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1325 82),Z2958,Z4042⟩,⟨Z486,(R u126 Z1545 126),Z3464,(R Z4159 u117 117)⟩,⟨Z830,Z2025,Z3764,Z830⟩,⟨(R u82 Z1107 82),(R u34 (R u18 Z2551 18) 34),(R Z3949 u103 103),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1392 u95 95) u123 123),Z3091,Z4063⟩,⟨(R (R Z564 u79 79) u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3572,(R (R Z564 u79 79) u107 107)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u109 Z2109 109),Z3847,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2652,(R (R Z3972 u79 79) u112 112),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z309,Z1429,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4095⟩,⟨Z616,(R u98 Z1836 98),Z3632,Z616⟩,⟨Z966,(R (R Z2193 u47 47) u59 59),Z3898,Z966⟩,⟨Z1214,(R Z2699 u114 114),(R Z3995 u107 107),Z1214⟩⟩⟩,⟨⟨⟨Z88,Z1286,(R (R Z2907 u119 119) u128 128),Z4026⟩,⟨(R u1 Z411 1),(R (R Z1497 u95 95) u125 125),Z3397,(R Z4137 u112 112)⟩,⟨Z698,(R Z1955 u110 110),Z3721,Z698⟩,⟨Z1027,(R u111 (R u109 Z2317 109) 111),(R Z3925 u96 96),Z1027⟩⟩,⟨⟨(R Z165 u2 2),Z1341,(R (R Z2964 u123 123) u125 125),Z4047⟩,⟨Z513,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3489,Z4165⟩,⟨(R u18 (R u1 Z840 1) 18),Z2053,Z3789,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1120 82),Z2597,Z3957,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1399,(R (R Z3096 u59 59) u64 64),(R (R Z4070 u96 96) u112 112)⟩,⟨Z592,Z1764,Z3581,Z592⟩,⟨Z940,(R u34 Z2122 34),Z3858,Z940⟩,⟨Z1184,Z2678,(R Z3977 u79 79),Z1184⟩⟩,⟨⟨Z317,(R Z1441 u96 96),Z3318,(R Z4106 u103 103)⟩,⟨Z620,(R u98 Z1840 98),Z3639,Z620⟩,⟨(R u18 Z971 18),Z2224,Z3902,(R u18 Z971 18)⟩,⟨Z1227,(R Z2723 u55 55),Z4003,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1299 18),Z2912,Z4031⟩,⟨(R u1 Z424 1),Z1501,Z3437,Z4145⟩,⟨(R Z723 u110 110),(R (R Z1983 u47 47) u55 55),Z3745,(R Z723 u110 110)⟩,⟨Z1057,(R (R Z2354 u45 45) u62 62),(R Z3935 u117 117),Z1057⟩⟩,⟨⟨Z186,(R (R Z1366 u31 31) u59 59),Z2994,(R Z4053 u103 103)⟩,⟨Z524,(R u34 (R u1 Z1666 1) 34),Z3500,Z524⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2061 u103 103) u112 112),Z3803,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1150 u31 31),(R (R Z2620 u55 55) u59 59),(R Z3962 u79 79),(R Z1150 u31 31)⟩⟩,⟨⟨Z282,Z1404,(R (R Z3120 u123 123) u128 128),(R Z4075 u96 96)⟩,⟨Z598,(R u34 Z1800 34),Z3602,Z598⟩,⟨Z951,(R u34 Z2137 34),Z3864,Z951⟩,⟨Z1192,Z2682,Z3983,Z1192⟩⟩,⟨⟨Z332,(R u61 Z1454 61),Z3325,(R Z4111 u103 103)⟩,⟨(R u109 Z653 109),Z1868,Z3661,(R u109 Z653 109)⟩,⟨(R u18 Z985 18),Z2230,(R Z3907 u107 107),(R u18 Z985 18)⟩,⟨Z1248,Z2795,Z4010,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1268,(R (R Z2880 u55 55) u64 64),Z4017⟩,⟨Z400,(R Z1468 u31 31),Z3337,(R (R Z4119 u107 107) u117 117)⟩,⟨Z677,(R u34 Z1916 34),Z3686,Z677⟩,⟨(R u82 Z1007 82),Z2242,Z3914,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1319 82),Z2946,(R Z4038 u103 103)⟩,⟨(R u65 Z447 65),(R u126 Z1533 126),Z3460,Z4155⟩,⟨Z814,Z2019,Z3761,Z814⟩,⟨(R u18 Z1087 18),Z2512,Z3944,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1381,(R u126 Z3004 126),(R Z4060 u117 117)⟩,⟨Z541,(R u98 Z1735 98),Z3543,Z541⟩,⟨(R u82 Z906 82),Z2080,Z3831,(R u82 Z906 82)⟩,⟨Z1156,(R (R Z2645 u119 119) u123 123),(R Z3967 u79 79),Z1156⟩⟩,⟨⟨Z302,Z1423,(R u126 Z3221 126),(R Z4085 u112 112)⟩,⟨Z612,(R u98 Z1826 98),Z3618,Z612⟩,⟨Z962,(R u98 Z2163 98),Z3895,Z962⟩,⟨Z1202,Z2693,(R Z3988 u96 96),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1280,Z2897,(R Z4022 u103 103)⟩,⟨Z404,Z1490,Z3355,(R Z4133 u112 112)⟩,⟨Z681,(R u98 Z1937 98),Z3706,Z681⟩,⟨(R u82 Z1012 82),(R (R Z2271 u107 107) u112 112),Z3922,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1329 82),(R (R Z2959 u123 123) u125 125),Z4044⟩,⟨Z497,(R u126 Z1546 126),Z3465,(R Z4160 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2026,Z3765,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1109 82),(R u34 (R u18 Z2557 18) 34),(R Z3950 u107 107),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1393 u95 95) u123 123),(R (R Z3092 u59 59) u64 64),(R Z4065 u96 96)⟩,⟨Z565,Z1746,Z3575,Z565⟩,⟨Z917,(R (R Z2114 u97 97) u107 107),Z3848,Z917⟩,⟨(R (R Z1180 u95 95) u119 119),Z2664,(R Z3973 u79 79),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z310,Z1430,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4097⟩,⟨Z617,(R u98 Z1837 98),Z3633,Z617⟩,⟨Z967,(R (R Z2195 u47 47) u59 59),Z3899,Z967⟩,⟨Z1215,(R u61 Z2708 61),(R Z3996 u107 107),Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1288,(R (R Z2909 u119 119) u128 128),Z4028⟩,⟨(R u1 Z417 1),(R Z1498 u125 125),Z3399,(R Z4138 u112 112)⟩,⟨(R Z719 u110 110),Z1965,Z3722,(R Z719 u110 110)⟩,⟨Z1039,(R (R (R u109 Z2327 109) u110 110) u125 125),(R Z3928 u103 103),Z1039⟩⟩,⟨⟨Z172,Z1349,Z2965,Z4048⟩,⟨Z518,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3493,Z518⟩,⟨(R u82 (R u65 Z859 65) 82),Z2056,Z3791,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1121 82),(R (R Z2615 u55 55) u59 59),Z3958,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1400,Z3111,(R Z4071 u96 96)⟩,⟨Z595,Z1770,Z3582,Z595⟩,⟨Z948,(R u34 Z2128 34),Z3860,Z948⟩,⟨Z1187,Z2679,(R Z3978 u79 79),Z1187⟩⟩,⟨⟨Z318,(R Z1442 u96 96),Z3319,(R Z4108 u103 103)⟩,⟨Z621,(R u98 Z1841 98),Z3641,Z621⟩,⟨(R u18 Z972 18),Z2226,(R Z3903 u96 96),(R u18 Z972 18)⟩,⟨(R Z1230 u96 96),Z2753,(R Z4007 u117 117),(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1303 18),(R u61 Z2918 61),Z4032⟩,⟨(R u1 Z426 1),Z1503,Z3439,Z4147⟩,⟨Z735,(R (R Z1984 u47 47) u55 55),Z3747,Z735⟩,⟨Z1063,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3937,Z1063⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1367 u31 31) u59 59),Z2995,(R Z4054 u107 107)⟩,⟨Z525,(R u34 (R u1 Z1668 1) 34),Z3505,Z525⟩,⟨(R u18 Z891 18),(R (R Z2062 u103 103) u112 112),Z3823,(R u18 Z891 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2624,(R Z3963 u79 79),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z287,Z1407,(R (R Z3122 u123 123) u128 128),(R Z4076 u96 96)⟩,⟨Z600,(R u34 Z1801 34),Z3613,Z600⟩,⟨Z952,(R u98 Z2145 98),Z3866,Z952⟩,⟨Z1196,Z2683,Z3984,Z1196⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u61 Z1456 61),Z3327,(R Z4112 u103 103)⟩,⟨(R u109 Z654 109),(R Z1877 u45 45),Z3670,(R u109 Z654 109)⟩,⟨(R u82 Z997 82),Z2231,(R Z3909 u112 112),(R u82 Z997 82)⟩,⟨Z1251,(R u126 Z2799 126),Z4011,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1273,(R (R Z2881 u55 55) u64 64),Z4018⟩,⟨Z401,Z1478,Z3339,(R Z4120 u107 107)⟩,⟨Z678,(R u34 Z1922 34),Z3688,Z678⟩,⟨(R u82 Z1008 82),Z2247,Z3915,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1322 82),Z2947,(R Z4039 u107 107)⟩,⟨(R u65 Z449 65),(R u126 Z1535 126),Z3462,Z4156⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z2020,Z3762,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u18 Z1093 18),(R (R (R Z2537 u97 97) u114 114) u117 117),Z3945,(R u18 Z1093 18)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1389 u95 95) u123 123),(R Z3015 u114 114),Z4061⟩,⟨Z546,(R u98 Z1736 98),Z3559,Z546⟩,⟨(R u82 Z907 82),(R Z2089 u45 45),Z3832,(R u82 Z907 82)⟩,⟨Z1158,(R (R Z2646 u119 119) u123 123),(R (R Z3969 u79 79) u103 103),Z1158⟩⟩,⟨⟨Z305,Z1424,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4091⟩,⟨Z613,(R u98 Z1827 98),Z3619,Z613⟩,⟨Z963,Z2179,Z3896,Z963⟩,⟨Z1211,(R Z2696 u114 114),(R Z3993 u103 103),Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1282,Z2898,(R Z4023 u107 107)⟩,⟨Z405,(R (R Z1495 u95 95) u125 125),Z3359,(R Z4135 u112 112)⟩,⟨Z691,(R u98 Z1943 98),Z3716,Z691⟩,⟨Z1021,(R u111 (R u109 Z2313 109) 111),Z3923,Z1021⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1332 82),(R (R Z2960 u123 123) u125 125),(R Z4045 u117 117)⟩,⟨(R Z510 u66 66),(R Z1547 u96 96),Z3467,Z4162⟩,⟨(R u18 (R u1 Z836 1) 18),Z2029,Z3784,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2561 18) 34),Z3955,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1394,(R (R Z3093 u59 59) u64 64),(R (R Z4067 u96 96) u103 103)⟩,⟨(R Z588 u16 16),Z1751,Z3578,(R Z588 u16 16)⟩,⟨Z922,Z2117,Z3849,Z922⟩,⟨(R (R Z1181 u95 95) u119 119),Z2670,(R Z3975 u79 79),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z314,Z1436,(R u126 (R (R Z3228 u110 110) u125 125) 126),(R (R Z4103 u103 103) u107 107)⟩,⟨Z618,(R u98 Z1838 98),Z3635,Z618⟩,⟨Z969,(R (R Z2196 u47 47) u59 59),Z3900,Z969⟩,⟨Z1218,(R u61 Z2717 61),(R Z3999 u112 112),Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1293 18),(R (R Z2910 u119 119) u128 128),(R Z4029 u117 117)⟩,⟨(R u1 Z421 1),(R (R Z1499 u95 95) u125 125),Z3432,(R Z4139 u112 112)⟩,⟨(R Z720 u110 110),(R (R Z1979 u47 47) u55 55),Z3724,(R Z720 u110 110)⟩,⟨Z1051,Z2342,(R Z3929 u107 107),Z1051⟩⟩,⟨⟨Z184,(R (R Z1363 u31 31) u59 59),(R Z2990 u62 62),(R Z4050 u96 96)⟩,⟨Z519,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3495,Z519⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2058 u103 103) u112 112),Z3794,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R (R Z2616 u55 55) u59 59),Z3959,Z1129⟩⟩,⟨⟨(R u65 Z237 65),Z1401,(R (R Z3118 u123 123) u128 128),(R Z4073 u96 96)⟩,⟨Z596,Z1782,Z3585,Z596⟩,⟨Z949,(R u34 Z2131 34),Z3861,Z949⟩,⟨Z1190,Z2680,(R Z3979 u79 79),Z1190⟩⟩,⟨⟨Z320,(R Z1446 u96 96),Z3321,(R (R Z4109 u103 103) u117 117)⟩,⟨(R Z643 u45 45),Z1850,Z3642,(R Z643 u45 45)⟩,⟨(R u18 Z983 18),Z2228,Z3904,(R u18 Z983 18)⟩,⟨(R Z1234 u96 96),(R u126 Z2793 126),(R Z4008 u117 117),(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1306 18),(R u61 Z2919 61),Z4034⟩,⟨(R u65 Z440 65),Z1512,Z3445,Z4149⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2011,Z3756,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R Z1072 u117 117),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3938,(R Z1072 u117 117)⟩⟩,⟨⟨Z194,Z1369,(R u126 Z2997 126),(R Z4056 u112 112)⟩,⟨Z529,(R u34 (R u1 Z1669 1) 34),Z3536,Z529⟩,⟨(R u18 (R Z900 u2 2) 18),Z2064,Z3826,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2641 u119 119) u123 123),(R Z3964 u79 79),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z288,Z1412,(R u63 (R u61 Z3135 61) 63),(R Z4077 u96 96)⟩,⟨Z606,(R u34 Z1811 34),Z3614,Z606⟩,⟨Z953,(R u98 Z2151 98),Z3868,Z953⟩,⟨Z1197,Z2690,Z3985,Z1197⟩⟩,⟨⟨(R Z374 u16 16),(R u61 Z1457 61),Z3328,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u109 Z663 109),(R u109 Z1887 109),Z3680,(R u109 Z663 109)⟩,⟨(R u82 Z998 82),Z2233,Z3910,(R u82 Z998 82)⟩,⟨Z1260,(R (R Z2802 u114 114) u117 117),Z4012,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1274,(R (R Z2883 u55 55) u64 64),(R Z4019 u96 96)⟩,⟨Z402,Z1479,Z3341,(R Z4121 u107 107)⟩,⟨Z679,(R u34 Z1923 34),Z3697,Z679⟩,⟨(R u82 Z1009 82),Z2265,Z3916,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1323 82),Z2948,(R Z4041 u112 112)⟩,⟨(R u65 Z452 65),(R u126 Z1536 126),Z3463,(R Z4158 u117 117)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z2021,Z3763,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1103 82),(R (R (R Z2539 u97 97) u114 114) u117 117),(R Z3946 u96 96),(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1390 u95 95) u123 123),Z3071,Z4062⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1739 98),Z3560,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z910 82),(R u109 Z2096 109),Z3843,(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2647,(R (R Z3970 u79 79) u107 107),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z308,Z1428,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z4093 u117 117)⟩,⟨Z615,(R u98 Z1828 98),Z3620,Z615⟩,⟨Z964,(R (R Z2191 u47 47) u59 59),(R Z3897 u79 79),Z964⟩,⟨Z1212,(R Z2697 u114 114),(R Z3994 u103 103),Z1212⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1285,(R (R Z2906 u119 119) u128 128),(R Z4025 u112 112)⟩,⟨Z406,(R (R Z1496 u95 95) u125 125),Z3395,(R (R Z4136 u112 112) u117 117)⟩,⟨(R Z695 u16 16),(R u98 Z1950 98),Z3719,(R Z695 u16 16)⟩,⟨Z1023,(R u111 (R u109 Z2315 109) 111),Z3924,Z1023⟩⟩,⟨⟨(R u65 Z130 65),Z1337,(R (R Z2961 u123 123) u125 125),Z4046⟩,⟨Z512,Z1617,Z3488,Z4163⟩,⟨(R u18 (R u1 Z838 1) 18),Z2031,Z3787,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2594,(R Z3956 u117 117),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1395,(R (R Z3094 u59 59) u64 64),(R (R Z4068 u96 96) u107 107)⟩,⟨(R Z590 u16 16),Z1763,Z3579,(R Z590 u16 16)⟩,⟨Z935,(R u34 Z2119 34),Z3854,Z935⟩,⟨Z1182,Z2671,(R (R Z3976 u79 79) u117 117),Z1182⟩⟩,⟨⟨Z315,Z1440,Z3317,(R (R Z4105 u103 103) u112 112)⟩,⟨Z619,(R u98 Z1839 98),Z3637,Z619⟩,⟨Z970,Z2223,Z3901,Z970⟩,⟨Z1224,(R u61 Z2720 61),(R Z4000 u112 112),Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1297 18),(R Z2911 u128 128),Z4030⟩,⟨(R u1 Z423 1),Z1500,Z3434,(R Z4143 u117 117)⟩,⟨(R Z721 u110 110),(R (R Z1982 u47 47) u55 55),Z3726,(R Z721 u110 110)⟩,⟨Z1052,Z2344,(R Z3931 u112 112),Z1052⟩⟩,⟨⟨Z185,(R (R Z1364 u31 31) u59 59),(R u126 Z2992 126),Z4051⟩,⟨Z522,(R u34 (R u1 Z1663 1) 34),Z3496,Z522⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2059 u103 103) u112 112),Z3799,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1135,(R (R Z2619 u55 55) u59 59),(R Z3961 u79 79),Z1135⟩⟩,⟨⟨(R u65 Z239 65),Z1403,(R (R Z3119 u123 123) u128 128),(R (R Z4074 u96 96) u117 117)⟩,⟨Z597,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3591,Z597⟩,⟨Z950,(R u34 Z2134 34),Z3863,Z950⟩,⟨Z1191,Z2681,Z3982,Z1191⟩⟩,⟨⟨Z329,Z1447,Z3324,(R Z4110 u103 103)⟩,⟨(R u109 Z651 109),Z1852,Z3651,(R u109 Z651 109)⟩,⟨(R u18 Z984 18),Z2229,(R Z3906 u103 103),(R u18 Z984 18)⟩,⟨Z1235,(R u126 Z2794 126),Z4009,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1308 18),(R u61 Z2929 61),(R Z4035 u96 96)⟩,⟨(R u65 Z443 65),Z1514,Z3449,(R Z4153 u117 117)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2013,Z3758,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R Z1074 u117 117),(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3940 u79 79),(R Z1074 u117 117)⟩⟩,⟨⟨(R u1 Z199 1),Z1370,(R u126 Z2998 126),Z4057⟩,⟨Z530,(R u34 Z1723 34),Z3540,Z530⟩,⟨(R u82 Z901 82),Z2067,Z3829,(R u82 Z901 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2642 u119 119) u123 123),(R Z3965 u79 79),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),Z1413,(R u63 (R u61 Z3137 61) 63),(R Z4079 u103 103)⟩,⟨Z609,(R u34 Z1813 34),Z3616,Z609⟩,⟨Z960,(R u98 Z2157 98),Z3875,Z960⟩,⟨Z1199,Z2691,Z3986,Z1199⟩⟩,⟨⟨(R Z377 u16 16),(R u61 Z1466 61),Z3333,(R Z4116 u107 107)⟩,⟨(R u109 Z664 109),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3683,(R u109 Z664 109)⟩,⟨(R u82 Z999 82),Z2235,Z3912,(R u82 Z999 82)⟩,⟨Z1262,Z2859,Z4013,Z1262⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
