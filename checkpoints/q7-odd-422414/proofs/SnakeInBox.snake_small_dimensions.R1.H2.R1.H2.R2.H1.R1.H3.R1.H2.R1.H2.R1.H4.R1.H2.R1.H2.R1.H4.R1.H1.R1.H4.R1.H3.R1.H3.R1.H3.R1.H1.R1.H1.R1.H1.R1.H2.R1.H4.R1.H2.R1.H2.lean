import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2514689 : Store4 := (node (node (node (node (node (lf 90119) (lf 102816619602099) (lf 68725718605853) (lf 3539279)) (node (lf 10035244958226898321416) (lf 11584834534455803985946) (lf 59930564976683) (lf 3424633)) (node (lf 10478164998020038557708) (lf 1646665) (lf 68727597867061) (lf 16643981340)) (node (lf 58827831861259) (lf 50033618231379) (lf 3522833) (lf 737347))) (node (node (lf 4764917767) (lf 93091568025198314593337364) (lf 1585337443887579216) (lf 3490139)) (node (lf 14161436819) (lf 68723570810909) (lf 110016824868412175078228012) (lf 3539327)) (node (lf 1384611) (lf 58829174317131) (lf 136905641107641) (lf 1335397)) (node (lf 3288703019) (lf 102762974726248130400632852) (lf 3309867) (lf 14362034262))) (node (node (lf 2885804043) (lf 101717107957927) (lf 1892455) (lf 3539303)) (node (lf 14429642899) (lf 1515697) (lf 1925327) (lf 16107044880)) (node (lf 100617059377319) (lf 100344827939109294114947084) (lf 139104597278908) (lf 11677769774)) (node (lf 11142112670088899674150) (lf 119311441748119) (lf 3473719) (lf 15704342629))) (node (node (lf 1171471) (lf 11511025036863824265240) (lf 66527500754985) (lf 3457393)) (node (lf 50029725442067) (lf 47834058006599) (lf 16175145137) (lf 16107044888)) (node (lf 7046766601) (lf 936862535504150670) (lf 3227907) (lf 131953610063926)) (node (lf 62125695639569) (lf 136903762043093) (lf 3195205) (lf 138554572243056)))) (node (node (node (lf 1138823) (lf 6863008549520194945170) (lf 14832795852) (lf 3391829)) (node (lf 1204243) (lf 103916399648923) (lf 1630361895557480490) (lf 3187075)) (node (lf 10403111055) (lf 4899528713) (lf 139104933028021) (lf 12214255651)) (node (lf 96218878664843) (lf 6107619411) (lf 3391773) (lf 16107044931))) (node (node (lf 11208417415) (lf 12685090997) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 46731190542357) (lf 16980091067) (lf 130307900154029) (lf 1335312)) (node (lf 1482921) (lf 50033081278475) (lf 136905573990584) (lf 16107044899)) (node (lf 7315267629) (lf 14832836821) (lf 3440943) (lf 128657222615126))) (node (node (lf 80396297311661228071944203) (lf 101167352135846) (lf 1612345848116297798) (lf 3359083)) (node (lf 118209782145159) (lf 680003) (lf 1695919) (lf 286744)) (node (lf 127005875364007) (lf 15906513101) (lf 1056831) (lf 131953073193006)) (node (lf 11142112669538808283150) (lf 118761685926038) (lf 3277113) (lf 16643981413))) (node (node (lf 43431850270727) (lf 12416639145) (lf 108807751456828358694338600) (lf 3391859)) (node (lf 50031738707979) (lf 47834057990151) (lf 203417436569682) (lf 1335324)) (node (lf 12416589993) (lf 7583965263) (lf 3350935) (lf 113262180548666)) (node (lf 16174686383) (lf 136354006221000) (lf 3342661) (lf 16174686383)))) (node (node (node (lf 1335435) (lf 1482805) (lf 6376087639) (lf 3424599)) (node (lf 5570256915) (lf 103366643826858) (lf 68727060930667) (lf 3416479)) (node (lf 417827) (lf 14564270279) (lf 2039929) (lf 1335363)) (node (lf 129205167055019) (lf 102157552558725185994768402) (lf 3195173) (lf 13825163342))) (node (node (lf 1122313) (lf 9002857885867424759956) (lf 827491) (lf 3539297)) (node (lf 30238247673875) (lf 16980091053) (lf 8855504637150434525356) (lf 548880)) (node (lf 1876149) (lf 113263389532298) (lf 2072701) (lf 16912449571)) (node (lf 15906218155) (lf 14832803989) (lf 3211569) (lf 827482))) (node (node (lf 11476885643) (lf 1515577) (lf 15638257831) (lf 3178861)) (node (lf 48929945346057) (lf 1679561) (lf 62129722695729) (lf 12482723864)) (node (lf 8486322021408760414342) (lf 44535523139655) (lf 8658067569) (lf 12214362166)) (node (lf 11745452199) (lf 5973401685) (lf 3506491) (lf 128658296356966))) (node (node (lf 13892706443) (lf 16711622825) (lf 136905372803273) (lf 3539315)) (node (lf 102264984453258) (lf 98531217821732469624815622) (lf 2007157) (lf 548892)) (node (lf 8560118009301034123400) (lf 5436448785) (lf 3514795) (lf 15369453626)) (node (lf 1466419) (lf 12765570287955625000986) (lf 3457353) (lf 1466419)))) (node (node (node (lf 4764803079) (lf 4094107701) (lf 8657805393) (lf 3359067)) (node (lf 12013723795) (lf 1548349) (lf 68726792478765) (lf 3408255)) (node (lf 1466531) (lf 15638143177) (lf 13872528070710125199416) (lf 14362632278)) (node (lf 8633859947400709554314) (lf 6241820755) (lf 3326245) (lf 128656685744206))) (node (node (lf 13422895238) (lf 11437260579666835947542) (lf 1876195) (lf 3359079)) (node (lf 47832447000599) (lf 4228309039) (lf 1974503) (lf 827408)) (node (lf 30239724199943) (lf 6241755211) (lf 14020102025498287898684) (lf 11677491246)) (node (lf 8707709976289488486540) (lf 12617996333166656897046) (lf 3506485) (lf 16107044954))) (node (node (lf 15944059559947) (lf 66524279136297) (lf 66528037642343) (lf 3285391)) (node (lf 10330573028832560988168) (lf 1876173) (lf 13577380161132188794928) (lf 737304)) (node (lf 7046766631) (lf 12322848423588720623630) (lf 1056881) (lf 12214640694)) (node (lf 1450033) (lf 66526426882073) (lf 3309887) (lf 131957099724906))) (node (node (lf 927837190347636870) (lf 34638710399003) (lf 9150634525732254580904) (lf 3342709)) (node (lf 51131384569869) (lf 127008023044231) (lf 8389566549) (lf 1875996)) (node (lf 58827831877675) (lf 132505178595529) (lf 3326223) (lf 136351925076026)) (node (lf 32439284424723) (lf 6241869909) (lf 3408207) (lf 32439284424723))))) (node (node (node (node (lf 286727) (lf 100617462112403) (lf 6241820701) (lf 3162451)) (node (lf 10035389090457605750796) (lf 11584825526706189451290) (lf 1630362445917470794) (lf 3449251)) (node (lf 1269911) (lf 5436416071) (lf 68727329169461) (lf 16912449564)) (node (lf 90067113590792198824411146) (lf 6107603027) (lf 3424537) (lf 1876035))) (node (node (lf 10134610055) (lf 12416622771) (lf 1585337443887546448) (lf 3318163)) (node (lf 7748434236364146507923) (lf 68723570745373) (lf 139104396091627) (lf 196624)) (node (lf 1417379) (lf 43435877294091) (lf 136904835801273) (lf 15436374118)) (node (lf 4094009387) (lf 14564368595) (lf 3326251) (lf 14362124374))) (node (node (lf 5033287691) (lf 101717107957911) (lf 57731273482311) (lf 3211625)) (node (lf 12282159239) (lf 12617973936) (lf 1925295) (lf 16643981328)) (node (lf 100616656707719) (lf 14027432139) (lf 139104060407996) (lf 15369355310)) (node (lf 11142049619144025096206) (lf 119311441649815) (lf 3506487) (lf 15705350250))) (node (node (lf 25839664226315) (lf 11511308765289616048152) (lf 66528037642313) (lf 3482023)) (node (lf 32437539397643) (lf 56630151028807) (lf 1085497268139327664) (lf 16643981336)) (node (lf 11879653543) (lf 1712209) (lf 3260675) (lf 136351656640566)) (node (lf 11215841098488869093392) (lf 136903762043081) (lf 3227973) (lf 138555109113976)))) (node (node (node (lf 1204359) (lf 837769598330101922) (lf 778331) (lf 3424597)) (node (lf 1812127763) (lf 103916399583387) (lf 15906726059) (lf 3219847)) (node (lf 10335993998) (lf 7047028745) (lf 1135043461982748852) (lf 12215148598)) (node (lf 102815948431499) (lf 50033618214931) (lf 3490077) (lf 16643981379))) (node (node (lf 13355901063) (lf 12416622741) (lf 126459139874978) (lf 3473761)) (node (lf 14228299922) (lf 139100906021045) (lf 139104396091565) (lf 11677319184)) (node (lf 1876137) (lf 58829174300683) (lf 1121530463204868280) (lf 16107462768)) (node (lf 7315365933) (lf 16443449557) (lf 3457327) (lf 131955757547606))) (node (node (lf 9597722763) (lf 101167352135830) (lf 1612345848116297766) (lf 3391851)) (node (lf 963870385950048390) (lf 811075) (lf 1080992568866095278) (lf 1335320)) (node (lf 127005875298439) (lf 14027432077) (lf 778303) (lf 136351119769646)) (node (lf 97318524510375) (lf 118761685827734) (lf 3391803) (lf 16644874360))) (node (node (lf 43433863553039) (lf 16711622839) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 10404224881745549475850) (lf 56630151012359) (lf 203417436569650) (lf 11677319196)) (node (lf 15637815465) (lf 5436465169) (lf 3416479) (lf 117660227125306)) (node (lf 16174686381) (lf 136354006204616) (lf 3162439) (lf 16174686381)))) (node (node (node (lf 1335443) (lf 3825639475) (lf 6376087631) (lf 3473751)) (node (lf 5570453523) (lf 103366643826842) (lf 62129722712141) (lf 3506557)) (node (lf 811043) (lf 15638012103) (lf 66528306077785) (lf 13825064995)) (node (lf 129205167022219) (lf 14228807826) (lf 3227941) (lf 13825253454))) (node (node (lf 13745036271623) (lf 1499191) (lf 860261) (lf 3162467)) (node (lf 47830433718291) (lf 1135011022429913260) (lf 9298226494919463764140) (lf 13825064976)) (node (lf 1026919682631073954) (lf 128656552321162) (lf 14020102025498824900700) (lf 16912769148)) (node (lf 12685025453) (lf 1761367) (lf 3162419) (lf 1876058))) (node (node (lf 13624369291) (lf 31339772813337) (lf 15503777959) (lf 3244397)) (node (lf 48932092846103) (lf 1745097) (lf 62129454063665) (lf 548888)) (node (lf 8486322024707295297670) (lf 44535523106831) (lf 1056893) (lf 113261912113206)) (node (lf 11745452175) (lf 5973401673) (lf 3522875) (lf 131956831289446))) (node (node (lf 11745222791) (lf 1116994424628740264) (lf 136905372803241) (lf 3178869)) (node (lf 33537051025429) (lf 118211393167559) (lf 8389599349) (lf 13825064988)) (node (lf 1400875) (lf 7583965257) (lf 3547567) (lf 126456320278586)) (node (lf 32439284441139) (lf 12765570287955624935450) (lf 3391821) (lf 32439284441139)))) (node (node (node (lf 1543626759) (lf 3825639445) (lf 12987084340327049003088) (lf 3391835)) (node (lf 14161207443) (lf 33539064504349) (lf 68727060930637) (lf 3441023)) (node (lf 1859747) (lf 14564270217) (lf 13872528070710125068344) (lf 737315)) (node (lf 8633913990596238000266) (lf 7852433491) (lf 3162407) (lf 131955220676686))) (node (node (lf 13423149193) (lf 11437233557518980268054) (lf 1908965) (lf 3408231)) (node (lf 47832446984211) (lf 1432179320012849198) (lf 1974479) (lf 1875984)) (node (lf 56628540203047) (lf 7315497035) (lf 139104664527037) (lf 113261375242286)) (node (lf 1433647) (lf 12617996333166656798742) (lf 3359031) (lf 16643981402))) (node (node (lf 24740957921293) (lf 66524279136281) (lf 62129454243913) (lf 3375473)) (node (lf 10330573028832560971784) (lf 1876181) (lf 13577380161131920359472) (lf 1875992)) (node (lf 3825606697) (lf 12322848423588720590862) (lf 3162371) (lf 15369420854)) (node (lf 26941189333009) (lf 5973385241) (lf 3350935) (lf 136355146301546))) (node (node (lf 26939175854089) (lf 32439015923739) (lf 9150666052578913616040) (lf 3252619)) (node (lf 10478020865789331144716) (lf 963883583378350214) (lf 8389566517) (lf 15435874332)) (node (lf 32438747488267) (lf 114912791199944) (lf 3375377) (lf 138550948364346)) (node (lf 3959873587) (lf 6241869901) (lf 3440975) (lf 3959873587))))) (node (node (node (node (lf 548871) (lf 102816485367955) (lf 6241755165) (lf 3277139)) (node (lf 10035389090457605750792) (lf 11584834533905444192282) (lf 1630362445917470762) (lf 3473785)) (node (lf 1269903) (lf 5973286983) (lf 112434676557187076642734132) (lf 11677319203)) (node (lf 90068884532267570048622626) (lf 50033483997203) (lf 3522841) (lf 15435874371))) (node (node (lf 11208351879) (lf 12685058227) (lf 1585337443753328720) (lf 3375457)) (node (lf 15944596496403) (lf 12685107381) (lf 139104127639757) (lf 229392)) (node (lf 1482915) (lf 58829979623499) (lf 136905574121688) (lf 15704342563)) (node (lf 7315234859) (lf 14832804051) (lf 3359023) (lf 15369683030))) (node (node (lf 5033385995) (lf 100617327796375) (lf 57731273482279) (lf 3309929)) (node (lf 14429642887) (lf 581699) (lf 1892559) (lf 16912449552)) (node (lf 127005875314855) (lf 14832738507) (lf 1139544861982818492) (lf 126455514972206)) (node (lf 11142112670088899674126) (lf 118211661586583) (lf 3522871) (lf 16107044965))) (node (node (lf 43431850270731) (lf 12416639157) (lf 66528037642281) (lf 3506545)) (node (lf 50029725442059) (lf 56630687899719) (lf 7852548179) (lf 16912449560)) (node (lf 12416524455) (lf 5436465229) (lf 3293443) (lf 138550679928886)) (node (lf 11879702701) (lf 119311374647496) (lf 3260741) (lf 11879702701)))) (node (node (node (lf 1335431) (lf 819754100241744018) (lf 778327) (lf 3359063)) (node (lf 5570224147) (lf 102816351084699) (lf 1062978719843958954) (lf 3375485)) (node (lf 319523) (lf 99135754527527676485877768) (lf 1117027413064843444) (lf 12482723875)) (node (lf 129205167038635) (lf 5839151123) (lf 3522845) (lf 16912449603))) (node (node (lf 13356032135) (lf 16443187381) (lf 128658163130530) (lf 3490145)) (node (lf 14228553877) (lf 139100906021037) (lf 139104127393965) (lf 12214255632)) (node (lf 1482925) (lf 58829979607051) (lf 136904768684216) (lf 16643981347)) (node (lf 11879686315) (lf 14564368533) (lf 3506479) (lf 136353804124246))) (node (node (lf 11476787339) (lf 101167352037526) (lf 1612345848116068390) (lf 3457387)) (node (lf 31337759301653) (lf 630857) (lf 1974385) (lf 11677319192)) (node (lf 8486322024707362447522) (lf 15906611405) (lf 210015311609918) (lf 138550143057966)) (node (lf 11879702699) (lf 118211594469526) (lf 3440955) (lf 16912449637))) (node (node (lf 9961593089371192508422) (lf 136901614297257) (lf 136905372803303) (lf 3473779)) (node (lf 12550627475) (lf 56630687883271) (lf 203417436438578) (lf 12214255644)) (node (lf 12416524425) (lf 62127843434513) (lf 3449251) (lf 12482986042)) (node (lf 16174686377) (lf 50033349713947) (lf 3211591) (lf 16174686377)))) (node (node (node (lf 89070240874630) (lf 4094074931) (lf 6376054863) (lf 3490135)) (node (lf 10403094675) (lf 103366643761306) (lf 62129722712109) (lf 3359103)) (node (lf 1368227) (lf 14564335817) (lf 66528306077753) (lf 13825761358)) (node (lf 6862972516324592599178) (lf 14363025554) (lf 3260709) (lf 15369617486))) (node (node (lf 22541666230281) (lf 34638441930803) (lf 893029) (lf 3309923)) (node (lf 30238247673863) (lf 4228341815) (lf 9298240007367613317292) (lf 14362001424)) (node (lf 1368103) (lf 1679437) (lf 14020102025498824900668) (lf 100067235512366)) (node (lf 15906250925) (lf 47834326425623) (lf 3309875) (lf 15435874394))) (node (node (lf 13624500363) (lf 66524279136309) (lf 1044962122311188646) (lf 3309933)) (node (lf 10330573011789929414664) (lf 1876169) (lf 13577380161132188991568) (lf 13825064984)) (node (lf 1384489) (lf 43435743043599) (lf 8658034801) (lf 117659958689846)) (node (lf 11745419407) (lf 8120901719) (lf 3162431) (lf 136354877866086))) (node (node (lf 13892706439) (lf 1531963) (lf 136904835670185) (lf 3277173)) (node (lf 33537051025421) (lf 127008023109831) (lf 8121131093) (lf 14362001436)) (node (lf 32438747504683) (lf 7583965201) (lf 3383707) (lf 128655343566906)) (node (lf 3691421747) (lf 12765570287405265141786) (lf 3457357) (lf 3691421747)))) (node (node (node (lf 2617368583) (lf 7852204085) (lf 1585318752055656528) (lf 3440987)) (node (lf 12013756563) (lf 33539064438813) (lf 68727060930605) (lf 3473791)) (node (lf 335907) (lf 1663051) (lf 13872528070709319761976) (lf 1335386)) (node (lf 8633913991695749628042) (lf 6241853525) (lf 3162411) (lf 136353267253326))) (node (node (lf 1138699) (lf 11437260579666835849238) (lf 1941733) (lf 3424615)) (node (lf 47832446984199) (lf 1548473) (lf 1974447) (lf 15435874320)) (node (lf 56628540137479) (lf 7315628109) (lf 139104597410012) (lf 117659421818926)) (node (lf 26941189349391) (lf 12617996332616565440534) (lf 3408183) (lf 16912449626))) (node (node (lf 42333143965709) (lf 66524279119897) (lf 62129454243881) (lf 3408241)) (node (lf 1269787) (lf 125358554317000) (lf 16175177961) (lf 15435874328)) (node (lf 7046832169) (lf 12322848423038629232654) (lf 3187075) (lf 126456051843126)) (node (lf 62125695688721) (lf 5973286937) (lf 3547567) (lf 138554169589866))) (node (node (lf 44533509398543) (lf 11584834534455804051498) (lf 1925227) (lf 3375481)) (node (lf 10478164980977407000588) (lf 1035941177416278150) (lf 7852433461) (lf 15704342556)) (node (lf 58827831894059) (lf 131955422757064) (lf 3457297) (lf 13825065027)) (node (lf 3691405331) (lf 8389369947) (lf 3457359) (lf 3691405331))))) (node (node (node (node (lf 9518817198302440800262) (lf 102816619585683) (lf 8389369885) (lf 3293523)) (node (lf 10035389090457605734408) (lf 103916399648939) (lf 1630362445917274154) (lf 3506553)) (node (lf 1237135) (lf 7047028807) (lf 139104933028053) (lf 11678277678)) (node (lf 102816082665643) (lf 5704933395) (lf 3244315) (lf 15704342595))) (node (node (lf 13355835527) (lf 16443154611) (lf 7181492323) (lf 3408225)) (node (lf 29139004497941) (lf 12685107373) (lf 139104127639725) (lf 286736)) (node (lf 1417385) (lf 58829979639883) (lf 136905574121656) (lf 15704809578)) (node (lf 4094042157) (lf 16443416787) (lf 3408175) (lf 126458199326806))) (node (node (lf 5033517067) (lf 828762948696850582) (lf 57731273252903) (lf 3342697)) (node (lf 14429905047) (lf 614467) (lf 1892527) (lf 229400)) (node (lf 100617059360903) (lf 14832771277) (lf 1056863) (lf 128654538260526)) (node (lf 11142112670088899641358) (lf 118761685926086) (lf 3211577) (lf 16108003440))) (node (node (lf 25839664226311) (lf 136901614297269) (lf 62129453998121) (lf 3359091)) (node (lf 50031738724379) (lf 56630687948871) (lf 7852417075) (lf 286748)) (node (lf 15637749927) (lf 5436465225) (lf 3326211) (lf 12482797626)) (node (lf 11879702697) (lf 136354006221012) (lf 3293509) (lf 11879702697)))) (node (node (node (lf 1204363) (lf 837768498751226002) (lf 778319) (lf 3408215)) (node (lf 3422773267) (lf 846779546229620890) (lf 1941613) (lf 3391869)) (node (lf 352291) (lf 14027399367) (lf 1135041811574325428) (lf 12483584058)) (node (lf 102816082649227) (lf 6107586579) (lf 3178789) (lf 117661569302606))) (node (node (lf 7305658333200028598407) (lf 16443220149) (lf 1876069) (lf 3514795)) (node (lf 1237015) (lf 16980091061) (lf 9298240007368016167116) (lf 12482723856)) (node (lf 1876141) (lf 113813212455051) (lf 1121530463204868280) (lf 16644333688)) (node (lf 12684992683) (lf 16443482325) (lf 3522863) (lf 138552827412566))) (node (node (lf 13624270987) (lf 100617260679318) (lf 1612345298024710182) (lf 3539307)) (node (lf 31337759301641) (lf 11953940565911115726914) (lf 62129722695761) (lf 12214255640)) (node (lf 8486285992611741450374) (lf 1695823) (lf 8658067577) (lf 102266795671606)) (node (lf 11879702695) (lf 1777753) (lf 3473723) (lf 16913309820))) (node (node (lf 11745222795) (lf 16711622837) (lf 136904835915945) (lf 3506547)) (node (lf 12550627467) (lf 98530627489893313900199942) (lf 203416228479026) (lf 12482723868)) (node (lf 15637881001) (lf 7583965261) (lf 3482023) (lf 12483076154)) (node (lf 1080961229026328744) (lf 12765570287955625001034) (lf 3342663) (lf 1080961229026328744)))) (node (node (node (lf 1105927) (lf 7852171315) (lf 6241853521) (lf 3539287)) (node (lf 10403111059) (lf 102816283967642) (lf 68726792478797) (lf 3383707)) (node (lf 1400995) (lf 15638077641) (lf 13872528070710125199448) (lf 14362001443)) (node (lf 8633913991695816810658) (lf 1744981) (lf 3309861) (lf 126457662455886))) (node (node (lf 40133852274697) (lf 11437260579666835947558) (lf 958565) (lf 3342691)) (node (lf 47830433718279) (lf 4228341807) (lf 1974507) (lf 737296)) (node (lf 30239724216359) (lf 5436448843) (lf 14020102025498824769596) (lf 102266258800686)) (node (lf 15906349229) (lf 12617996333166656897094) (lf 3424565) (lf 15704342618))) (node (node (lf 7453250302387237781643) (lf 31339772715033) (lf 1908841) (lf 3342701)) (node (lf 10330573028832560988180) (lf 1745101) (lf 13577380161132188991536) (lf 14362001432)) (node (lf 3288670247) (lf 12322848423588720623686) (lf 1056889) (lf 12214550582)) (node (lf 792729753094504590) (lf 5973401625) (lf 3277119) (lf 138553901154406))) (node (node (lf 13892968591) (lf 34638710399027) (lf 8855486620552901755048) (lf 3309941)) (node (lf 51131384569883) (lf 118211393151111) (lf 8121131061) (lf 737308)) (node (lf 58827026571307) (lf 132505178595533) (lf 3358987) (lf 131953878499386)) (node (lf 3959857203) (lf 1810525) (lf 3359055) (lf 3959857203)))) (node (node (node (lf 4764852231) (lf 7852236853) (lf 1585337443887579224) (lf 3473755)) (node (lf 14161240211) (lf 68723570860061) (lf 110016382146554406048989228) (lf 3506559)) (node (lf 10773348927599370633250) (lf 50033081294923) (lf 136905641238713) (lf 1876003)) (node (lf 1417261) (lf 7852499029) (lf 3244331) (lf 138552290541646))) (node (node (lf 1812062219) (lf 11437260579116744491030) (lf 2007269) (lf 3457383)) (node (lf 12282159251) (lf 1548465) (lf 1925351) (lf 15704342544)) (node (lf 88858040197222780681601030) (lf 7315496973) (lf 139104597409980) (lf 11677679662)) (node (lf 34637770711055) (lf 119311441748167) (lf 3424567) (lf 15436914790))) (node (node (lf 13691363466) (lf 66524279021593) (lf 66527500755017) (lf 3441009)) (node (lf 32437539397651) (lf 1630279) (lf 16175177905) (lf 15704342552)) (node (lf 7046897705) (lf 13893165199) (lf 3195139) (lf 128655075131446)) (node (lf 62125695672337) (lf 8120901657) (lf 3178821) (lf 136355548954736))) (node (node (lf 26939175837705) (lf 11584834534455804051482) (lf 59930565173291) (lf 3408249)) (node (lf 10478164998020038606868) (lf 1035945575462789254) (lf 68727597867093) (lf 16107044892)) (node (lf 58827026554891) (lf 1728595) (lf 3490065) (lf 14362001475)) (node (lf 92484965266054652776169490) (lf 6241869853) (lf 3490127) (lf 92484965266054652776169490))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5a3f2c4350941 0x1fa61b487e7881e 0x1fae16282cb0891 0x1fb608681130895) (w 0xf1a3f7c31505b9 0x1a5c31c47f185be 0x1fd634185a88fe7 0xf7c36e47f78c7a)) (q (w 0x1b823fdc4590ff3 0x1f523fec7df07be 0x1a0c34047f98ff2 0x1a04341865e8fff) (w 0x200618a83ea8cbf 0x18a22d2c6970b49 0x201634088038d06 0x202628d88078846))) (q (q (w 0x1532405c4590a2d 0x1892406c5750d2a 0x1a5c34a480f8d2e 0x204e2a686251023) (w 0xdd435e48158846 0x15bc31f48178fa6 0x19f240dc44f1033 0x20762a688119022)) (q (w 0x1a5440fc6970cb5 0x178c33d86529043 0x15fa250c2cf0942 0x4ec0e0457f8c5e) (w 0x1ee41ff86fe8bc7 0x209634f854c9047 0x1e82413c3750845 0x1d82414c40b081a)))) (q (q (q (w 0x712415c7d3028a 0x1a242d9482d82fa 0x20be063810a8b67 0x135a31cc81f0c71) (w 0xf2a32fc51d0cbe 0x6c429f481f88a6 0x1a443134831835e 0x1c6400a48338d1e)) (q (w 0x1cd403b8752906b 0x20e62ba868c906f 0x17f241dc62f0c59 0x18bc2ff45fd8cc6) (w 0x16fa41ec5ad0bff 0x1a5c30c483f8ada 0x1742420c6250c33 0x1a442e548438ae2))) (q (q (w 0x210e4218620908b 0x5238ec71d0029 0x1c3c00a48478e66 0xb3c2b485e88e1f) (w 0x1a6c2a648498b32 0x1c7403887908d37 0x21362b785aa9097 0x16ea427c40b0f65)) (q (w 0x15c42e148518d2e 0x10f421f853c8ae3 0x2156341861090a7 0x52306c6970c19) (w 0x198c34e470b8e16 0x71c2d5c54d0b56 0x16be2b985ae90af 0x1a3a42cc60d0c49))))) (q (q (q (q (w 0x79c099485b8d22 0x1e9438c873d054a 0x4ca42ec1b30ed6 0x1f3c399874d03ca) (w 0x217c0f3874c90bf 0x1e9438c813290bf 0x1e962ef82ce8e33 0x218621e843f0a7d)) (q (w 0x1cce3e787330265 0x15a608f85690b31 0x16662b5866909d9 0xa9c16181ad0521) (w 0x2196154829290c7 0xa52433c40b0e39 0x1bc39d48698552 0x464127486b80e2))) (q (q (w 0x3b438e486d822a 0x1bc085486f81de 0x7a4161487181de 0x21d642285bc90e7) (w 0x109243bc23f04fe 0x7ec13f48799066 0x17de34b85f690f7 0x21fe1ad887d8c4a)) (q (w 0x183c30dc6910c35 0x1f82441c3f11103 0x1d8a442c74d03d2 0x1fd42df48878aae) (w 0x22261c487b48feb 0x1e3a445c4590899 0x52446c3bb06b6 0x21b400a47078e0e)))) (q (q (q (w 0x1c5638a801490db 0x53a447c5570fa9 0x89c107414f822a 0x1a7e317869e9123) (w 0x224e2ac85570fbd 0x225615282010521 0x225e21d843f0a4d 0x1d2a330c56f0cc1)) (q (w 0xdf244cc73d07aa 0x146a1bec2d305ae 0x1a062b6868109e6 0x9ca324c6970c91) (w 0x19aa139c127025a 0x13ac2e6866b8d06 0x227634b86669137 0x1a3c44fc4f30a6d))) (q (q (w 0x5940a6456b8ad6 0x1d5c09d87b4829b 0x228e44e865a9143 0x229633486910b79) (w 0x109241cc8390ccd 0x102c42548a7900a 0x22a633e851c9097 0x22ae207840b0f21)) (q (w 0xa4a259c43d0965 0x19fa456c2230452 0x1fd411b467f90b6 0x1fd40e448af8392) (w 0x22ce344855a9163 0x22d608f80070b1e 0x146a0bfc17702fe 0x102c3b648b789ea)))))) (q (q (q (q (q (w 0x22ee1ef851a9173 0x19a245ec40b0f6d 0x227433e48bf8d22 0x229411f48c189d6) (w 0x18ea452c54b09d6 0x1a461c6690d22 0xb0a2adc55d0ab6 0x6740cc82a7035a)) (q (w 0x1576422863a833b 0x169a32ec85b0cb9 0x172e2e588c58d22 0xb0a463c1fb0471) (w 0x4a40f688c98566 0x5f43a548cb824e 0xde416e48cd8ef2 0x152c0fd828486f3))) (q (q (w 0x15ce2b985d2919f 0x229c2e9c25b1175 0x2bc08548a787be 0x46c21c842a9177) (w 0x234620385328857 0x234e21288050a39 0x23561ba81dd09b5 0x150246bc4590a39)) (q (w 0x8da46cc4f10532 0xeac28648db90ea 0x19a6462866891bb 0x1432326c6630c99) (w 0x8bc28648df844e 0x233a470c5430a7a 0x4ec0be844f0aba 0x1a4432548cf884e)))) (q (q (q (w 0x1b5a472c5bd11c7 0x109c22748e784b6 0x23ae13482c291d3 0x192a476c57304f9) (w 0x102c3da464b918a 0xd3c03a884a918b 0x3b445c484b9156 0x23c61d7854291df)) (q (w 0x234a301c6890c05 0x1e7a469c37508b2 0x1dc38348f389e6 0xaa42a048f580ea) (w 0x23e6248853891ef 0x28c11583ad0159 0x2b618882fc8147 0xe4a115c3cd0792))) (q (q (w 0x23ee1d183ad8016 0x18f247ec49109b1 0x594125463d8d06 0xb41e648ff829e) (w 0xea416e49018052 0x9401683609207 0xa401683ca920b 0x242633484ee920f)) (q (w 0x704225847f09ad 0x14e02983329217 0x702199c2f70799 0x199c274490d8fea) (w 0x12fc21546678aea 0x8b4287490f891a 0x1492488c5250a5a 0x14b2489c45709e2))))) (q (q (q (q (w 0x18fc485491588ae 0x15b42b7865b0b52 0x16ec2df85c10aea 0x151c12d8459047a) (w 0xe4a2b6c13b0a96 0x5bc23b456f874a 0x11322bac5250a52 0x16ee2a384db0c72)) (q (w 0x522dfc8ff049d 0x22cc2ef46398d96 0xcc2efc2cf000e 0x36405480a5006e) (w 0x7e445a463f81ae 0x48400a41f383e6 0x1b2e04f83928243 0xf2c459c3a30725))) (q (q (w 0xa52485c3cd11ff 0x212408f4917854e 0x24661d5853c9093 0x1ee43db856d0f75) (w 0x15b639f86d90f6a 0x246e3d080e70de9 0xbea486c90d047d 0x18bc33242fb8622)) (q (w 0x247e101824a923b 0x13cc2a688110a35 0x2486409841e9023 0xfbc491c61b0d31) (w 0x97c06c49258a9a 0xca42ef4927806a 0x9ec2774929863e 0x21f420d492b8912)))) (q (q (q (w 0x120a496c36906b2 0x2164211492f8922 0xe042ef48598776 0x8bc148438b8716) (w 0x201c28e4931844e 0xf32403c45907be 0x210420f493385ea 0x18bc337493587e2)) (q (w 0x18b249bc62109d2 0xdcc26a462d923a 0x21f41ab491d88b6 0x15c430a49398846) (w 0x1844401841e8ae3 0x200e1b484d48c23 0x53a49dc3df083d 0x1a7c30a493d82c6))) (q (q (w 0x1a642a6469f8a9a 0x25062038920927f 0x1a624a1c3ff0dd5 0x1534347c68f0d22) (w 0x17a62f482ce8d33 0x1a5634a880f0835 0x14e230ac62f0c29 0x1a82347c54d0d1e)) (q (w 0x1534142880f8ae6 0x17162ee85c4928b 0x251e2a682390d42 0xae1e3802b0791) (w 0xb0a4a4c29f04fd 0xbf41e3494b83da 0x2074405494d8056 0x92c014814e929f))))))) (q (q (q (q (q (q (w 0x210421049518492 0x15324aac3f112a7 0x116422448219042 0x18a442a83b892af) (w 0x135432e853292b3 0x2576135824c92b7 0x11da4afc0c70799 0x13c429b496182ce)) (q (w 0x179c16749638aea 0x259640285168bcf 0x1124227815908d5 0x1a5634a854c82b3) (w 0x259e1ac887d0841 0x188243fc87f0845 0x203c2a646218c5e 0x25a615a8736901f))) (q (q (w 0xb0a407c80f04fd 0x248c1f8496b8532 0xb9c1ab49238a9a 0x25be17a83c692db) (w 0xd6a4b8c1350895 0x9ac294497385be 0x83e08c820e92eb 0x14320a9c11502a5)) (q (w 0x10fc287450d887e 0x46e08d842c8a1f 0x652106c1190419 0x45c0cb4195822e) (w 0x66e08b819a832f 0x5420ccc1170331 0x10fc2854151822a 0x82e08c820a885b)))) (q (q (q (w 0x12c2104c1190411 0x10ec23b44b1887a 0x11ee21d847a88ef 0x12ba25ac43d0969) (w 0x10ec23c44af887a 0x142e08c889088f3 0x532448c07111e9 0x10fc46e414d822a)) (q (w 0x237e21f88de91bb 0x202a0c2c10f0309 0xb14178480b8aaa 0x11a6219846885e3) (w 0x1412235c43308d5 0x4440ff4505886e 0x4fe086813e83ff 0xe4224fc435093d))) (q (q (w 0x43c0c143918592 0xbbe16282ee8307 0x174a214c1130851 0x156441345d38aae) (w 0x23d647387ac904f 0x24b20cec1170339 0xad443b492d8ab2 0x229e2ab88a690ef)) (q (w 0x21620bfc10f02fd 0xb1c4944859881a 0x24e620789389253 0x24d21c5c2c90715) (w 0x155c40349358816 0x234e2ac88d2900f 0x1a2b2c565000d 0x157c00345678ace))))) (q (q (q (q (w 0x15862b080068abf 0x122003c563000d 0x163c08f40498aee 0x15de2c8811e8ac7) (w 0x47a2c7c593023d 0x165c08f45918b2a 0x164e2db8220823f 0xaea110c5b90441)) (q (w 0x176415d45958bae 0xaee2ea82ba8b2f 0xb3a2dbc5e1059d 0x17c418642cf8bca) (w 0x16e62fa8340861b 0xe821a0c5f30681 0x182c1d045d58c12 0x175e350854c8743))) (q (q (w 0x16222a6c69d0a99 0x1a441a045898d22 0x175634885d48683 0x164a2c1c6830b05) (w 0x1a0c1d045938d06 0x15f6331857c8743 0x16e2186c6630619 0x1a5c02445b98cc6)) (q (w 0x162e317858a8093 0x16122c0c5dd0b01 0x17742c645858bba 0x176634486328b1b) (w 0x166a2eec6890bd5 0x1a242ce459b8d12 0xaee34482ba8b3b 0x15da2afc68b0abd)))) (q (q (q (w 0x1a2c2db45778d16 0x158633d85608b6f 0x1a2c7c67b0b1d 0x19642c840078cb2) (w 0xb3e32c82ce8b23 0x15922f0c6230c0d 0x188c2f345658c46 0x15e62ed85788bcb)) (q (w 0x159a2d1c5db0b45 0x45400a45678bb6 0x4960928014822b 0x5208bc1170029) (w 0x48c00a41198232 0x176e38880148247 0x522f3c7210029 0x1cac00a45eb8e46))) (q (q (w 0x17ce37480148be3 0x522fac72f0029 0x1aa400a46078e4e 0x360068132802b) (w 0x4ca008c0110265 0xb2c21440138026 0x10e408d41338862 0x10a61d388de8237)) (q (w 0x25b221cc40f1259 0x186c2fc4609864e 0xad413587348c17 0x18be07389488c47) (w 0x18ce008800d0231 0x118622f84611091 0x66232cc51f0585 0x26c2df466380a2)))))) (q (q (q (q (q (w 0x6bc0cc467b8016 0x27c341c2970526 0x208426c4689801e 0x16d62b285b48d17) (w 0x1d24497864d0a99 0x6dc25846918e8e 0xdfc49941b78a82 0x1a762b386368d2f)) (q (w 0x1c1a350c04d0331 0x1aa60088013001a 0x1a3a374c0c70795 0x1a3e3a387490922) (w 0x150a388c4910e91 0x124434547218552 0x1c8e0b182488d17 0xd6a393c2f90799))) (q (q (w 0x24a2395c06905d6 0x182c1f7472f871e 0x18ee42d863a91bf 0x832496c4bf0e8d) (w 0x24be14a829101da 0x1aa24a4c6210cc9 0x25b63a1826f04e2 0x1c1a311c6230e6d)) (q (w 0xee24bbc0c3017e 0x13c427449798172 0x19162f2864492f7 0xb9c4bec4b90e89) (w 0xb7c374497f876e 0x127c2f286548dd3 0x195634e8132893f 0xedc241864d0c25)))) (q (q (q (w 0xe2419382e7084e 0x127424d88488d3b 0x260e0f884ea9303 0x1352410c82109a9) (w 0x6dc29e49858922 0x261e1bf83c8836f 0x19ea4c4c4f10a51 0x7c4149467b8142)) (q (w 0x24dc1f7498b81ba 0x263616f83cc926f 0x1aa2492c3271249 0x7c17846a98e86) (w 0xda41ac87e9131f 0x1a561b486949323 0x1d1c19384270905 0x17ba4c9c48f0946))) (q (q (w 0xe3c01f801f0ace 0xfcc3f483591322 0x24624c8c36907de 0x124429949198752) (w 0x265e4a18420932b 0xb7c4ccc37f078d 0x209441d89969337 0x26c1c9499786d2)) (q (w 0x267e1e583c7133b 0x26863a583df0d99 0x4cc27549a39242 0x1d344c9897c934b) (w 0x24641d3894c92fb 0x12e4470853d05a6 0x1d341a7874312fa 0x1cf41c4897e91c3))))) (q (q (q (q (w 0x24fc30a88e311c2 0x268c1fe83f7104a 0x23864d089970e92 0x25f61ac898f06ad) (w 0xd5c021801b0acd 0x24c1c8404386b6 0x1cfa049c4eb09d2 0x32439348e191c2)) (q (w 0xcf419c84828193 0x1c9e2b486468673 0x14dc4bfc833083d 0x264e2798994931f) (w 0x265614b82ad0331 0xf2a4acc959083d 0x894106499785f2 0xa5c4d4c295134f))) (q (q (w 0x26b617383b69357 0x198a4d7c0a10d11 0xa524d8c293035a 0x267a4d9c2a7031a) (w 0x1082187c2d3061e 0x191423448139026 0x26de13582c2936b 0x1084419c8330a71)) (q (w 0x83a4dcc407053e 0x26ee127824d0446 0x25ca4dec0c30296 0x25ce08583cb00c2) (w 0x26fe1f183e105b9 0x1fbe1d483470fdd 0x11c616984711221 0x149a488c50f0a51)))) (q (q (q (w 0x150a4e0c50904ce 0x15024e1c4a7055a 0x24ba4e2c5090556 0x60a4e3c48b0a76) (w 0x13a22cec5630b3a 0x10824e4c69b0cd6 0x12dc3a489cb86d2 0xf1c16f87e8939b)) (q (w 0x93a1f6c37f07da 0x115c22649cf840e 0x14cc48984d493a3 0x189c42d862b0cc2) (w 0x274e117850e9227 0x11bc4eac26d0a59 0x27664a1873e93af 0x27364068625139a))) (q (q (w 0x276e36680b90e69 0x26424eec31d0919 0x249434a8389060a 0x11b43a487e91286) (w 0x238438287390882 0x209431085ff064e 0x1a5639f89cd0e8e 0x1cf44a189991249)) (q (w 0x109c22482df05ce 0x1a6c31e86950e8a 0x115c39f89cd0e8e 0xfcc1f683ee8d2b) (w 0xfb425c874887db 0x17fc31083890e7a 0x1d1c1938825124a 0xfb64ec873f139a)))))))) (q (q (q (q (q (q (q (w 0x7c413d82970e6d 0x5cc29284f109d6 0x238c1f9848901ba 0x1a6c49f86210cd6) (w 0xfb43a28427104a 0xc9c470869513b2 0x9ee39f89cd0e8e 0x108a1f6c3830e5d)) (q (w 0xe244d6469586d2 0x23861e789208e5f 0x9ee39f894304f6 0x261234fc69f0e5d) (w 0x12ac29f492586d2 0x264615382c2930b 0x11224ccc4f10a4d 0x21224d6c2df084e))) (q (q (w 0x68c27c84fb02ae 0x135c48e84d5066e 0x1a4422584850a66 0x1d2434784270922) (w 0x131425d87470e8a 0x1a3431e88e30982 0x203434d893f0cb6 0x1cec38287390e82)) (q (w 0xcde3a6845704f6 0x130425d87110e8d 0x1cec406868d0a66 0x1494278874d04f6) (w 0x141c2ba4337866e 0x4f439a468f85a6 0x120c196826b0ace 0xe3c2f48421099e)))) (q (q (q (w 0x13c429684e90706 0x15d422b845b066a 0xbcc224844f05ba 0x109c347899f05be) (w 0x12ec3a387450e92 0x19ac47184c1098a 0x1a6c49f86250c7a 0x1ce43a08743101a)) (q (w 0xcdc13d873b0e0a 0xbb4224433791c2 0x23c292855b08ae 0x109c27484ef09e2) (w 0x13bc10b8504899f 0x133c3d2469189d2 0x13143a38745064a 0xfbc1f880450982))) (q (q (w 0xf44310863d0cd6 0x2484412869b07a6 0x1cec38287390e82 0x14fa13dc38904f6) (w 0x9ec39e43d1894e 0x25e213dc8e1066e 0xdd4210433787ae 0x9ee13d873e87a7)) (q (w 0x267a267c62d09b1 0x107a179c2d305e6 0x16dc2f64711900a 0x9ee13d89a28bdb) (w 0x201615882af0d51 0x240a470c2d30811 0xddc1bc4979868a 0x826112820886ef))))) (q (q (q (q (w 0x13541bcc62d0845 0x27361ea84229347 0x24ca4efc3fd0e7d 0x9ea4f0c09f012e) (w 0x108a13dc73f1286 0xdcc231894392ca 0x278e30a866e92cb 0x12c24f2c03301a9)) (q (w 0x18b426d49e785ae 0x27ae1ba882713d3 0xeda4f6c3890771 0x210c14049ef8712) (w 0x27c60f882489087 0xb0a4f9c5090a51 0x196429f49f58a76 0x11cc26e84e1100a))) (q (q (w 0x1aa4284852689bb 0x19660f581ed12da 0x12ac4b689f50a4d 0x1fbc29249f58cb2) (w 0x210420e453d8a7a 0x1cdc07383ff07e6 0x1fbc2a182a90dd6 0x154c3a68743079e)) (q (w 0xc3c39e49f786c6 0xd1c49b82dd0712 0x9c4402854307ee 0x141c21389f70a5a) (w 0x27d4271853d09e2 0x1d1c19384dd0cb2 0x1d3425c84b70e8a 0x15642a9874b0e92)))) (q (q (q (w 0x1cec39f87430aae 0x13762b98280861f 0x1d22187c30f04f5 0xc3c13d85590976) (w 0xc3e138852c84f7 0xb0a49bc1b50a7d 0x27de14c89f583b2 0xd6c186807b03c5)) (q (w 0x26042bb82e30b62 0x1ce43a084f909f6 0x135426d81a90e0a 0x14dc13d85490cc2) (w 0xa640aa86eb080e 0x12fc161874508ee 0x249426d874703b2 0x189c2fb866110b6))) (q (q (w 0xda421186250c56 0x115c1e787490a92 0x1ee13d85230632 0xc362038833083d) (w 0x124416182990dd6 0x130423b874702d6 0x1d2413d8549098a 0x27e403d873a93f3)) (q (w 0x148c18c83cf0e9a 0x107c2b5862680f7 0xa6437584070ad7 0x11ec0b5816f0586) (w 0x1d3413d85490e96 0x1ee03d8319079e 0x26041c180a90ba9 0x149c28784f10422)))))) (q (q (q (q (q (w 0x1cbc39e83e10d9a 0x1d3438287390e82 0x117422d873f079e 0x12443a384bf0e8a) (w 0x27e63a684070e9a 0x149c4fdc3ab0a1d 0x189c4fc86ea93fb 0x136426d86250c1a)) (q (w 0xf3c211862b0cc2 0xda416181d90a92 0x27e639d874904f6 0x1d1c24889990a65) (w 0x107c313885b0982 0x1d242a486eb080e 0x27fe13d83cf0e9a 0x209a500c4c10e8d))) (q (q (w 0x27e2267c375099e 0x14da4fcc07b13fe 0x149a4ffc85b1332 0x2fc1074a03845e) (w 0x189a502c249049a 0x1bac203841f13fe 0xa643a6827b0a92 0x101c4c749ff879e)) (q (w 0x9ec2a486eb131f 0x27fc4fc4a078532 0x634497407b80f6 0x25b4153826f13f3) (w 0x15924ffc26b0c46 0x24e405280b50656 0xc2c18380db01b2 0x1741a04a098a92)))) (q (q (q (w 0x17650485e90642 0xcd43a2891d0bd1 0x1d043a189bf098a 0x11a21a0c5490e72) (w 0x139c184823b088e 0x2e419b80d910b2 0x17439d83410e7a 0x1c1439c874109f2)) (q (w 0x18c42e285850a22 0x14cc26a86250c1a 0x784203862710b6 0x15243a3849109b2) (w 0xf3c413862b0cc2 0x47c323827b06ea 0x14e40f082a10ad2 0x27fc3a3849109b2))) (q (q (w 0x18ac313866110b6 0x1bac1ba8827080e 0x152438287410d56 0x25b40cf8251079e) (w 0x9ec13587350d9a 0x1763a6874900f6 0x1ee094812d03dd 0x9ec2a484cf0d55)) (q (w 0x13cc503423b83b2 0xe1c11a81fe8683 0x16cc09984e909d6 0x26042b485630c6e) (w 0xa8414f8465070f 0x14dc28b880b0a36 0x18a444e885b0ffe 0x101c20f86250c4e))))) (q (q (q (q (w 0x1d0427989650dd6 0x9ec2a487050e72 0x8ec2d9c49d0922 0xd041e787490586) (w 0x18a211dc74b079e 0x191e20f83418d02 0x9ec2a486eb080e 0x1d2c11d8251079e)) (q (w 0x260202ec74d00ba 0xe1a11dc50109fe 0xa8414f846508c6 0x146c28b880b0546) (w 0x13cc29b89930a66 0x216c312889d0a92 0xe1e31487ff0c4e 0x152427985b30a65))) (q (q (w 0x97c28e44ff84f6 0xd022d9c54908ca 0x1d2a1a0c27b0a92 0x245426d44ff89fe) (w 0x18ac33086ab06ea 0xb0c0ec8549083e 0x216c3a484ff04f6 0x9ec2a4841f0c4e)) (q (w 0xfc2340c74d00ba 0x14a427f491581ce 0x216c3408a0709e2 0x9ec2a4841f0c4e) (w 0x13fe3a6805d0e92 0x136a340c3d70e79 0x18ac296866108ae 0x152435583750842)))) (q (q (q (w 0xb0c4d081d904f6 0x15244c48536923b 0x26261ba86aa92cb 0x2594349883b0842) (w 0x247414c827b0a92 0x1743a484ff1342 0x13fe3a689df0e9a 0xaf424889f90e8d)) (q (w 0x9ac137896d0c46 0x1aac1ba84211226 0x107a48ec27b0a92 0x1d3413d85490682) (w 0x1d2448e874b04a2 0x277c3a6805d09fe 0x277c48e43418e9a 0x1b341a083df0e96))) (q (q (w 0x1743a6874909fe 0xa404d811480bb 0x13fe0c782948683 0x1b3a48ec3891269) (w 0x14e24b2c76307be 0x64c14b49a1853e 0x27e6193875693bf 0x27fe14a8225052d)) (q (w 0x1d6c00980110e15 0x28261b586ac940f 0x281a505c3ff1269 0xe244414a07801a) (w 0x1834454488393de 0x107c42083ee941b 0x3bc076870a941f 0x284e43e83589423))))))) (q (q (q (q (q (q (w 0xf9e1f382d307d1 0x1bb21f4c75b140d 0xd62503c421080e 0x1d4c03589f993f2) (w 0x1d7425f84c50ebe 0x17dc33084db08b2 0xdd40ee86250c56 0x28563568763104e)) (q (w 0x108c31285f713f1 0x1d4c3af836b00d6 0x28543b084bb096e 0xa941f449f98d5a) (w 0x2741484a15854e 0x282441b4a17852a 0x189430689ec9413 0x5b401d4a19883a))) (q (q (w 0xdd443c88f88077 0x21e646184e882db 0xf2a461c2270419 0x7121a0c3c70682) (w 0xd0c1bd4a1b8b5e 0x287612282968687 0x287e17b88ff0665 0x22d2510c0990231)) (q (w 0x13244554a238346 0x289e0c789aa944b 0x932514c3df11a5 0x30438e4a2b8292) (w 0x7ec11b4a2d818a 0xccc1d183ca945f 0x236c13f4a3185ee 0x172e2e5827c91b7)))) (q (q (q (w 0x4a40b2820f0495 0x242a519c9bb029e 0x28cc3ab88cf05be 0x130426287b7118a) (w 0x102c3b6873f01ba 0x2894081886701de 0x28de0ee86b6946b 0x102c51cc4c10f6d)) (q (w 0x1cfc3ab88cf1477 0x16fc1e682df0816 0x23bc04e809f118a 0x3745128a3513c2) (w 0x18b421248cf8206 0xd34204442591fa 0xeb2477c5410a7e 0x233c1d6c3331462))) (q (q (w 0x77435748cf8206 0x28c60fd84ec93c3 0x7040e3806702fd 0x225c3e54a358a96) (w 0xf3c2128a38947b 0x130424887b6947f 0x14b4278845712b6 0x101c1ba8a3f0a52)) (q (w 0x102c2a386f70d6e 0x198447e8a3892b7 0x256c128823d0b82 0x2bc51b86b706ea) (w 0x151e20585470a96 0x1eea4adc25b1451 0x1adc203895b0a8e 0x1ef436c813b0dee))))) (q (q (q (q (w 0x42c2058a250e7e 0x17b41774547919e 0x102c3ab45ed858a 0x233c417854712b7) (w 0x233c417895a8a8f 0x102c51b856c9453 0x11f422084cd144a 0xf0434783928adb)) (q (w 0x7f42d78a34946f 0x229422e864103ea 0xb7c27885bb089e 0x133417983c70aea) (w 0x16ee213813b0882 0x15c15482b1032d 0x1fbc1a4834b0a86 0xf0c4df832f06c2))) (q (q (w 0x133451b85ba865f 0x1e043d880af0882 0xd2642780c10816 0xd221e1c5af0381) (w 0xd262a38a2906ea 0xd222ddc40b0d6d 0x289423e856d065e 0x7742a3884f119e)) (q (w 0x28ec51480af0b76 0xd26205873e865f 0x3144338a25065e 0xcbe467810b0182) (w 0xd222a3c2270a7d 0x13144624349944a 0x102c3dc432f865e 0xb2c21888b48adb)))) (q (q (q (w 0x19060f589908863 0xcbe19784bb0ad9 0x1fbe18c83130795 0x2b2197c32f1155) (w 0x2b61e683c9004e 0x213e51980251375 0x14fa2e5c5cb0391 0xa54149848b0852)) (q (w 0x229627b884890cf 0x24240e348cf89ea 0x256c45c813b03f6 0x7742df8689084e) (w 0x16ec45e88c50142 0x152c1a4856d1096 0x12ec03a8061144a 0xd7c1e6837f098a))) (q (q (w 0x130419781071156 0xfac1e4432f9156 0x15b61af83cc8693 0x20d22ddc5bf0142) (w 0xa4a344c0c3017e 0x3c065484b932a 0x30c51040cb8012 0x14d2455c24d0492)) (q (w 0x58c464467f8cfe 0x30c0a78129024e 0x20a245cc24b0492 0x109c242432f865e) (w 0x22f63db882982fa 0xbfa462c20d0521 0x89410742ff8626 0x16402d88b49193)))))) (q (q (q (q (q (w 0x38405280fe80b7 0x256e21384ea9213 0x1aca4cac2e706b5 0xda44d14a2586d2) (w 0x284c21149a38ab2 0x1a52509c55906d2 0x101c20f46958ab2 0x28d61b483589453)) (q (w 0x1e6c3e982e706b9 0x200e2ac8802946f 0xfca476c8ed0bad 0x152c2a483ff12a6) (w 0x60c2b285a09473 0x123c1fb87208307 0x79c0f2800c8b43 0x79c0f286329477))) (q (q (w 0x66e0d7819a947f 0x1dc4008800d0e1d 0x44006871c9483 0x1c2c15a870e9487) (w 0x1db415a8756948b 0x25a615c8968948f 0x75c0a8c4c702a1 0x292e41d866e9493)) (q (w 0x2902526c3d51269 0x8341494a4f8026 0x294e106828e94a3 0x143252ac0ef0529) (w 0x150c52bc53f075e 0x2306460851894b3 0x11642a4867f0a31 0x3b4085467f8922)))) (q (q (q (w 0xc9c1b58a3894b7 0x146a52fc0e714bb 0xc9c4b34a618e22 0x259e2a5854906d6) (w 0x270a531c2290521 0x270e15684a714ae 0x295e2f281e1023d 0x29362a483891499)) (q (w 0x1432532c2ad125d 0x20c40d888f191e2 0xd3425e84b094cf 0x20c42a0853f0332) (w 0x29ae263877294d3 0x21fa536c3ff12cd 0x1cc085487f86d6 0x115425f811a94df))) (q (q (w 0xbf4169839294e3 0x1cfa53ac3cb14e7 0x259c3564a7787fe 0x298e1118a6294f3) (w 0x75a53dc4c90ea5 0x10b20b2c16902ca 0xdd43cd442d91e2 0xffc38148f186d6)) (q (w 0x12f43bb4a7d87fa 0x52426482fc94ff 0xf24188809d049e 0x31c436809f079a) (w 0x209c51284229503 0x133a512c54b0a92 0x2a0e2a5854903ba 0x2a04229c4530b7d))))) (q (q (q (q (w 0x27c1e6809d049e 0x282a540c0c710da 0x22cc53a4a0b8a92 0x2a1622c89a294eb) (w 0x1c0437d86ff0de6 0x1ee454287b4950f 0x2a1c50587bb0f22 0x3c4594a858a96)) (q (w 0x2a2e1ef8a0a9513 0x2a3606384530795 0x108422c83690f39 0x186440c8625089a) (w 0x152c2a483f10c3e 0x1c041ef86c6951f 0x2a3e1ff8a8e9523 0x2a4e3dd83df0db1))) (q (q (w 0x29ca547ca91151e 0xf2c54681490992 0x2a04120800f1512 0x13241154a73818e) (w 0x2a3606381491513 0x90453983cd08a6 0x29743a34453818e 0x1bac54586cc94e7)) (q (w 0x26ea545c74b0e7e 0x31c540800f08a6 0x11e63f7847888a7 0x2b405081d5049d) (w 0x31c037886d00ee 0x21fa056c453105e 0x2b243fc54b0a92 0x39c50540ad898e)))) (q (q (q (w 0x1cfc37586cd07be 0x21fa540c2b70e96 0x1abc3bc8a9587be 0x83a54bc6d10ed2) (w 0x2a544354a998142 0xadc3a586cd0d56 0x16fc17a8079152e 0xf241e582df1532)) (q (w 0x2a0254dc061018e 0x229254ec93306fe 0x1d1c2d98321116e 0x12ac25383070e92) (w 0x1d341ac851d0a36 0x18a44dc85f70ffe 0x6e4211848f0c4a 0x12c026836b10fe))) (q (q (w 0x152c2a480790e76 0x1ce43a0806104a2 0x1b34375874b0e0a 0x12e0cf82b70d56) (w 0x1d24452c375100d 0x224454e85ba916f 0x31c15b86a90096 0x12e134826504d6)) (q (w 0x12ec03c800f109d 0x152c3b988a50eee 0x16ee3bc86af018e 0xf3449982df152d) (w 0x1dec2048544909f 0x146c2d984f10476 0x2a0c314848f0ffe 0xc0425c8777104e))))))))) (q (q (q (q (q (q (q (q (w 0x213c1d183eb05a2 0x1cdc35787790b76 0x1d9c3b7870d0da2 0xaf454d83cf0096) (w 0x2b413582650582 0x1524229882f00c2 0x12e06382510a96 0x1892056c00b1379)) (q (w 0x1dec21184f30cce 0x1dd4255836b084e 0x12ec25b84e30ed2 0xd041bf83a31002) (w 0x152c2a4802d1202 0x1b443bc83df0012 0x1516035887e88a7 0x22943bb84531375))) (q (q (w 0x9941608a410d5e 0x31c128854b08f2 0x1dcc3bc86d10016 0x1d12229c04b015a) (w 0x1d2c36686ab116e 0x12c00589ba88f3 0x2a0422945bb818e 0x16ec0a3890106fe)) (q (w 0x12e135804b04d2 0x114e039806f1489 0xb040eb805101e1 0x16ee02584530216) (w 0x199e52082b507d1 0x62452280c50b75 0x114c33381e503ae 0x16ee025826f04e2)))) (q (q (q (w 0x27c400c4c71511 0x213e060800b0216 0x22de3af8a790ea5 0x1da43ba89670d5d) (w 0x1bba4dcc8b7056a 0xffc37649bd87fe 0x26e64dc89bd056a 0x4c1f482b50ee1)) (q (w 0x130c4dc8a469483 0x16ec427806100ee 0xb7c43f40778096 0x16ee1e483cd079e) (w 0x291c07383ff12a9 0x1bb450485bb06fe 0x184060854b0a92 0x292435682b5106e))) (q (q (w 0x20de15a81bb0016 0xa4427c0f10215 0x2c0a849b9822e 0x26e60c489b882a3) (w 0x26e45248009109d 0x9c413781510cce 0xa402582c100ee 0x54433389b91492)) (q (w 0xb0403b826f04e2 0x1de03b81d50096 0x25a431182b70e9d 0xd6203bc04b00ee) (w 0x22943b041518bee 0x1ab426384bd0eba 0xadc36787630e6a 0x12c128854b056a))))) (q (q (q (q (w 0x2d431f484f80ee 0x282619383569373 0x1dda522c32706b1 0x131c25e8773114a) (w 0x1de436882510a96 0x213c3a7896900ee 0x1de42786af0096 0x213e039806f0029)) (q (w 0x5960b282c11491 0x3140638015031e 0x23fa4b4c84f00ee 0x28e253cc901005a) (w 0x12f419386c106d2 0x130c35f84c90d66 0x42c06e86b70d4a 0xf224b4c84f12d2))) (q (q (w 0x74c14a40a38146 0x3b4060810b057a 0x29ba4b4c07712d2 0x74c0854a6f818a) (w 0x63c53781170182 0x22943ec4a8180ee 0x2a263e887db0dbe 0x1d5c3b28407116d)) (q (w 0xf7c32348b78dda 0x259c36a879d0c8f 0x9442a5854907fa 0x229e27988a6952f) (w 0x2a6e13782710019 0xf2c017831b0075 0xac1e789388077 0x17e430d83f506fe)))) (q (q (q (w 0x152c2a4832706ae 0x2a6c45287ba86af 0x1ecc36c87b50f72 0x23c41ab4a9d84a2) (w 0x2a6c452879c86af 0x1e5436a87970f36 0x2a6c5444a9f84a2 0x2a7454f83570f86)) (q (w 0x13240e8803b05be 0x9442a584c7097a 0x1d4a0e8c191030e 0x1bb43ab875f14ba) (w 0x1dc0e8896886af 0x41408180ed022e 0x1dc0c78a8101ba 0x1bc417816483a3))) (q (q (w 0x75a0b2c00901de 0x31c4368073028e 0xaf453188c492d3 0x1dc0b282c112d2) (w 0xaf450b416583a2 0x5960b2807703a2 0x7460778a7910d9 0x25a6026802710d9)) (q (w 0xa344368901049d 0xf344b4882f01de 0x81c0514969818e 0x28e063896901da) (w 0x9ac1f482b912d9 0x4624b4c27104de 0xa4407781050076 0x5340c689b3142e)))))) (q (q (q (q (q (w 0xee15e826b097e 0x294a0a6c06b116d 0xe4a45bc28f0142 0xf041df803b135e) (w 0x5944b480770746 0x25b6013810a8077 0x26bc08b80c50796 0x22de45b818d0316)) (q (w 0xae4356814d0ea5 0x1cec53986ea829b 0x5344d7c6ab0e7e 0x6340d8856f0e42) (w 0x53606e896904d6 0x26bc15c83570d59 0xbdc0a688c486af 0x3bc07683cb0246))) (q (q (w 0x1dc01d88b70206 0x5944b4826f04d6 0x2884085403b857a 0x42a0a6c2f706be) (w 0x25b217bca2100f2 0x53417b835f818a 0xf34060820c829b 0xa54149818b029a)) (q (w 0x25a4137826b00ee 0x53601d82bd02ca 0x1ab43a9806b0b75 0x12a429f805d0572) (w 0x26fc1998357096e 0x3b41e481230a42 0x53406e810301de 0x1dc2a582bd0076)))) (q (q (q (w 0x5944b4812f04d6 0x5361c983488077 0xd721a4c2d105ae 0x1f6a1abc54b11be) (w 0xc9c35f86df152a 0x2a5c3cf435786ae 0x29f41ab86b30f32 0x3bc0c5829486af)) (q (w 0x1dc13980c710da 0x2942254c2bd0076 0xae43ab45bb915a 0xb6c0a648ad8e7e) (w 0x994436801105aa 0x16ec0a6c0c704d2 0x3bc15e84a90076 0xae438548b780ee))) (q (q (w 0x12a40a688b70e0e 0x6620a6c1650076 0xa4c10382730982 0x191a254c00f052a) (w 0x1d8c3b28647880e 0x152415c86cf0dda 0x1e245bc2510a96 0x3b4060810b0952)) (q (w 0x59403b814d001e 0x1d2a0a6c2bd0076 0x1b34375874d0c8e 0x594128854b0a92) (w 0x29e412744a98076 0xfc2323c0c50016 0x1b6436a88031292 0x1fee2a583df0ff6))))) (q (q (q (q (w 0x1eec361836b12a9 0x152c2a487fb0f3a 0x231620387bc8ff7 0x2a443fe87fb07fe) (w 0x231437b47fb950a 0xf7c2a248c594fa 0x1b6435b87bb0f22 0x144e28984ec91bf)) (q (w 0x144c3ce836b0d85 0x19ac312844d0842 0x187430c81bf1032 0xfc41ab87f90c3e) (w 0x12dc46288df126a 0xa340dc848f0ff6 0xf2c16f835f01ba 0xb6c1d1800d132e))) (q (q (w 0x15241a4839300be 0x2c00482c10a96 0x191c0f8826504d2 0xec25488b7018a) (w 0xdfc03b82bd029a 0x1f6c52e86c2837f 0x1afa1abc79d0e02 0x146c47983270a8a)) (q (w 0x1e6a289c54906ae 0x1e4c3ce879f070e 0x11843eb45458e26 0x10cc27984f70e62) (w 0x9442a4851d0a36 0x1f7c54186c28c3b 0x2a1c2a2831f0c3a 0x123c1f98513096e)))) (q (q (q (w 0x67c0dc86190ffe 0x3431286290592 0xe5c02f841f126a 0x231406e88df05b6) (w 0xa5416f83eb0692 0xf3406483cf0622 0x15240df802b0146 0x2416082510a96)) (q (w 0x22dc13282690016 0xaf40a680c50952 0x1b12051c0770076 0x152453040c989e6) (w 0xf7c27981bf8a96 0x2c50f80a2872f 0x1502051c14d018a 0xc4446e83eb0752))) (q (q (w 0x1502254c02b079a 0xb4127856f0852 0x99425488fb0796 0x27e2214c0c50016) (w 0x152c2a482b912ca 0xa5443381988953 0x144e1bf8a8b01ba 0xac1a683a90811)) (q (w 0x13c4289853f0a82 0x1d2c1ef83ff037e 0x22b425486cd0dd6 0x594128842904e6) (w 0x53400482bd0076 0x14fa01dc0770146 0xae43a440a389be 0xae439e414d8ec2))))))) (q (q (q (q (q (q (w 0x2642dd44298eaa 0x18444f644a98526 0x152436683d70a27 0x40c25445458a96) (w 0x2e42a288ac8953 0xae4366803b0852 0x18461ff88ac8a8b 0x151615c86eb0a8a)) (q (w 0x1d8a30ec4c50eb9 0x1d7c28e89b312d2 0x13bc30e84270886 0x2c17b838913de) (w 0x189444e860d04a2 0x184420f86290ffe 0x1b3c1eb85490dda 0xa4c0f8854b0a8a))) (q (q (w 0xec2148295009a 0x16ec45684a90216 0x12a61c48a0a8887 0x15162a5854912b1) (w 0x19941ad830709b5 0x2142bd857f0bee 0xdb42a58549006e 0x184603586ac8af7)) (q (w 0x187635582b90d59 0xa3a30fc34d0961 0xb9c43f4647840a 0x1bfc52e879a8ff7) (w 0x14fc30f854090cf 0x22de1a384088c3f 0xc644b048df875e 0x14b247dc5270a52)))) (q (q (q (w 0x143c1d582d312c2 0xb5c1bd494991f6 0x256622c84d692ab 0x150a4b0c2a90585) (w 0x14fa46fc53f11be 0x13ba4b2c5090556 0x9c44b049698cd6 0x27e619383f292db)) (q (w 0xbf243cc8790891 0xbf61c9899f0016 0x20862a884911041 0x148c0b7831908f5) (w 0x11ee0be848482df 0x148e01b80351091 0x1f8a50fc26b1321 0x922528c5530aae))) (q (q (w 0x206c2a64a5d84d6 0xf64367481b884e 0x20ec5034a618ec6 0x142426d87650cca) (w 0x7943b083e906ea 0x1ab40ec81e703d2 0x206409f844a940f 0x24c43c866d05d6)) (q (w 0x166c1bf842714be 0x1d4c4a6875f0c0a 0x132426182cf0f4a 0x1a3c3ae82dd066a) (w 0x554239846f08ea 0x1d443ad83e90566 0x1bb415b87350eb2 0x8bc296845709e2))))) (q (q (q (q (w 0x9d43aa80770a52 0x241c0eb413f856a 0x6bc41b84531492 0x281c161813f024e) (w 0x1dc294852d08ae 0xf5c1ee83db0eaa 0x152c2a483cf0d5a 0xad413a82b70e6a)) (q (w 0x1dc1ef876280ef 0x14b203bc2b50d9e 0x454455413f84d6 0xf541eb86e2835f) (w 0x114e1ef86d685d7 0x2a622cdc1291409 0x5045024605844e 0x114c3d648378252))) (q (q (w 0x241e135887985d6 0xffc1ba89531229 0x254e2a585490e02 0xb7c1bf8135151d) (w 0x12c1e583c9049a 0x1fe43fe835708a6 0x1f72025c3cf05d6 0xfcc29b82eb864e)) (q (w 0x1894313861910b6 0xd5e2a585491396 0x114e36a83d70f1d 0xd5c36088670fb1) (w 0xa6415888c508a6 0x89c1e482c30c66 0x18140a081cf013a 0x25d4126824b09e2)))) (q (q (q (w 0x40c025826b112e 0x130c26480dd079e 0x922025c4c7097a 0x9d40254357844e) (w 0x1814125404b80ee 0x9ac4ba86058792 0xf7c1eb87bb0f42 0xf3c02586d90206)) (q (w 0x142a025c07704ea 0x14d2433c24b013a 0xc4c4a648399072 0x18ec2254a07878e) (w 0x29261eb86de8c77 0x21b20b2c165120d 0xf24125806f0142 0x241e063882f14de))) (q (q (w 0x29ce08581d50499 0x29e644b84bd1291 0x29e411781cf0585 0x9d428582490292) (w 0x21e44ba8a73017e 0x1dc0b2804b120e 0x4408a4a7d879e 0x73c1618a818562)) (q (w 0x9240a08a7d0a12 0x29cc05f80c30a16 0x21e44ba889704ea 0x1dc0258165120e) (w 0xac4161404b879e 0xe9c1c9416583ca 0x25d406386048a17 0xf5c3a5873d0c46)))))) (q (q (q (q (q (w 0x1dc02586cd07be 0x12e15b8275079e 0xe244f689e309dd 0x3bc076886c80ef) (w 0x181a302c0c7105e 0x1f0c54d80110026 0x14b2483c27104de 0x42a539c3c70626)) (q (w 0x296e52d811501de 0x222253ec2e710b1 0x2a161dc83bb05ce 0x2a1e1e7852d10f1) (w 0xb6c21d83e50a49 0x26d2544c2d5087e 0x26d621982c505c2 0x2a2e0f681eb07d1))) (q (q (w 0x2a3e3b083690ea5 0x1a2204fc09f0add 0x154447e456f818e 0x18ce00986328d13) (w 0x23e247ec54f113d 0x10444f648f98aa2 0x199e520866693db 0x1cba304c4130c11)) (q (w 0xb54238472f8826 0x176197805c88e3 0x10c24d1c40f1345 0x15644e544318226) (w 0x270e09689c29397 0x1a3a520c3e314e5 0x1564492468f85b6 0x1a7e209869e924b)))) (q (q (q (w 0x23ea0c1c10f0305 0xb9c4da48fb912e 0x253e2aa894e936b 0x2602408c54f1021) (w 0x15642674981886a 0x29ce2a9898e899f 0x5b211dc4350475 0x10cc230416d8ab2)) (q (w 0x10962a8842488c3 0x250a23cc32f08f1 0x154448949438aae 0x1a5620786949227) (w 0x27ba19bc40d066d 0xf8c17949ef8822 0x28d62078a3485e7 0x264a4e5c40f1395))) (q (q (w 0x103c50949938aaa 0x284e0078a26881f 0x1962441c4111105 0x105434e465983d2) (w 0x12c60d884b08d3b 0xb9c1b5806b06b5 0x1142da4a27881a 0x22c05b821703fe)) (q (w 0x13bc27483f107de 0x152c213838913da 0x2de11682c2808b 0x293a0ffc2731321) (w 0x66c0eb42178ee2 0x9ce07384a88337 0x16d61ff80e71239 0x22ea139c04b04e5))))) (q (q (q (q (w 0x21fc42c891d80c2 0x6ac4244a4f8a92 0x3f407d8403080a 0x291a07dc0df014a) (w 0x1cd4261875f14be 0x9d437686ad056e 0xadc39a8a7b056a 0x109c2254403856a)) (q (w 0x2a5e1ba86ac952b 0x12ec355836b0e75 0x15241864a9b897a 0xabc161430d8a96) (w 0xdac3624a9d84ca 0xdac3794a9f8f3e 0xadc54d4aa18d4a 0x2a8e13282c29537))) (q (q (w 0x1ed248fc0bf123d 0x1f4435e86fb14be 0x1cfc13986ea954b 0x20bc553c2b70e7a) (w 0x8aa554c4bd0806 0xec125886d0142 0x1d1c17388e89557 0x1cec25c84b70e8a)) (q (w 0x12c21186250fe6 0xadc2a58a9b0a92 0x99435448e9826a 0x2741074aad84d2) (w 0xe6c2f44aaf844a 0x117c19080b30086 0x21641db88090a3a 0x9ac173874b1272)))) (q (q (q (w 0x9343a2874704a2 0x1ffc25c84b711d2 0x189431485f70c1a 0x152408184230d9a) (w 0x2a6c201804b0a96 0x1cec39c87410e0a 0xb0a021c2b70e7a 0x10c01d824b155e)) (q (w 0x12f420182750206 0x13cc53940439552 0x83c005814e88bf 0x10e25d804291d3) (w 0x89403c800f041d 0x41c126824b004a 0x12ec02182750586 0x1cfa554c4bd0806))) (q (q (w 0xd6c2fd88550e5e 0x2aa401d873d05ce 0x12f425d87450e76 0x152c02180610972) (w 0x10e54d804b056e 0x263e2a58549131d 0x293a54dc14911f5 0x219c0854a4f85ce)) (q (w 0x92404c88c890cf 0x9d40ea8aa9849a 0x2802557c40304d6 0x3c27582f7084e) (w 0x23ec44e84f1041e 0x7c40a286250e8a 0x20141578827004a 0x174355824d0496)))))))) (q (q (q (q (q (q (q (w 0x2abc3a48105020e 0x12c15b82750a96 0x29e2500c40304d6 0x2a9c26381411502) (w 0x219c06180c7017e 0x9ac51e8275140a 0x29e611785110806 0x108c51288f10d81)) (q (w 0x29e2540c54b0a92 0x166c23b4a019402 0x149c18c84c71536 0x123c48c83e494f3) (w 0x198412684d5018e 0xdd4402862b02ce 0x1d24355805d104e 0x149c22b831914f2))) (q (q (w 0x152c2a48a0112ea 0x9ac02582b704ea 0x9ac50249198806 0x10c48c89b692eb) (w 0x2a6c12649198806 0x29e655287969403 0x1bec557c2730f69 0x1fec3614ab18f4e)) (q (w 0x1ffc46b879d0f5a 0x12c2a48a810c52 0x2ac403089190086 0x31c52787aa8ff7) (w 0xdac201804b0206 0x1b0452f87b8949f 0x1f64264879b0dfe 0xeea52fc0430986)))) (q (q (q (w 0x15241738459141a 0x1c542fa85eb0a96 0x12c05780c30ade 0x20ec5124a0d8806) (w 0x152422c851d0d0e 0x100c13a89ba944b 0x2743fd810a9563 0x132452f824f1562)) (q (w 0xec263840304a2 0x1fec05f8a0c8ff7 0x131c48c840304a2 0x66a3fdca5f0992) (w 0x1fec12682c3020e 0x66e261840304ea 0x158a3fdc54914f9 0x1fec3d64a0d892a))) (q (q (w 0x1e72512ca2506d2 0x18a43ff8a2511ae 0xb0a46bc5491502 0x235c12882491192) (w 0x42c41780af14f2 0x3c03781d700a2 0x12c13a8a5f0336 0x131c48c80430806)) (q (w 0x4a0cdc4c90986 0x11643f148c9923e 0x26543d548d78fae 0x1ada512c54b0f36) (w 0x13243594a7d87fe 0x23c2540c36906ea 0x10c54086c10992 0x2fc0078aaa9563))))) (q (q (q (q (w 0xedc44588889557 0x108c31287f30c1a 0x1e421dbc54b0a92 0xedc55782e704e6) (w 0x1cbc3dd43b78096 0x18341db87d50f3a 0x297c26484230c4a 0x66c09a84030292)) (q (w 0x152c2a4804b1232 0xc8c3f243b79562 0x19432b842706b2 0x6a411d84310ad2) (w 0x112c26d84d504ba 0x222c40382e30e56 0x1ad42d9880b08b2 0x1b5c3d3878f0f5a))) (q (q (w 0xedc38b877f0f46 0x17dc3f986610ffe 0x108c312862b0c52 0x152c2a480891556) (w 0x51c09a89190096 0x2ac4201819b0292 0x3ea044c4c914be 0x13d42b285e9067e)) (q (w 0x8ee21b8835007a 0x51c06388ff0455 0x1cac11d43238292 0x984191878f05c6) (w 0x15dc2d885c703c6 0x56c10e811f0ad2 0x135428e82df0352 0x222c3f587ed09b6)))) (q (q (q (w 0x17dc3f986610ffe 0x18ac31484370b1a 0x108c4a186310c4a 0x12c15b854b0a92) (w 0x100c0a38135056a 0x130c55241e388b2 0x100c0cd81490f2e 0x254c3dd423b8992)) (q (w 0x1b0c063822b06fe 0x246411d81e30f5a 0x100c0cd8149028e 0x2242648a5f1562) (w 0x8ee13987ba83c7 0xf42b280b30771 0x1b5438a811f09ca 0x10dc0d4815b043a))) (q (q (w 0x1fac3f682e705da 0x112c26d84d50a3a 0x152422c888b1016 0x18943f9860d0a96) (w 0x18a43ff862b0cc2 0x152c2a48423155e 0x5240a381350096 0x24640f1823b0806)) (q (w 0x132452f8ab10336 0x1fc06a40898112 0x159405280fb0166 0x147410e81a9023e) (w 0x16144a184db09aa 0x18ac33086310b1a 0x108c31487ff0b66 0x78e2a585490096)))))) (q (q (q (q (q (w 0xb9c37a8aab0645 0x18943f9888b05be 0x1c0437d86f30846 0x2ac452f84c90112) (w 0x2464025854b0a92 0x66c0a48147026a 0x10c02e40898806 0x66e04482b70a62)) (q (w 0x1fe06d807f0201 0x362080c089154d 0x5c41268031015e 0xc61618805028a) (w 0x11e4018803b0201 0x16143ff851d08ae 0x1aac41386310c52 0x15240cd874d0d9a))) (q (q (w 0x1d24201804b0a96 0x2464044874b0086 0x5145024031856e 0xb0c40282af0203) (w 0x9d4201803104a2 0x78a0cdc089056e 0x216401e82ed05ca 0x12c2a480af12ee)) (q (w 0x1bac39c87410e0a 0x100c35583750d9a 0x1d2448c874b08b2 0x87615b80430112) (w 0x11fc0f180e30505 0x222c22582ed05ca 0x934125813503e2 0x1ce43a08705043a)))) (q (q (q (w 0x94416182990dd6 0x1fcc31885730062 0x1d2c22c84d50c4a 0x19842a483751232) (w 0x12c35588270c56 0x10c3a4854b0d9a 0x78e04482b70806 0x31c12681351529)) (q (w 0xc412881e30e7a 0x1aac41386250fe6 0x1164201854b0096 0x2243a489190e96) (w 0x15920f1c2b70086 0x3ec395821d80ca 0xcec19f873b081e 0x1d1c3f284c1059a))) (q (q (w 0x163c08f865303c6 0x116426a84db0352 0x1c142a4819b0e8a 0x1bac29887390e82) (w 0x944161880502aa 0x24643a5803104ba 0x17dc318858d06ea 0x209c31586610c4a)) (q (w 0x152c366804b0d56 0x22415b80430e92 0xadc021808900ba 0x158c2ec89a48063) (w 0x127429b82770432 0xadc3a087050d12 0xc40ec84d90882 0xfcc39f40438a92))))) (q (q (q (q (w 0x2262a587e50676 0x2a42ea83830e7d 0x1b3404484930bd2 0x163c2b486530dd6) (w 0x12c13c81ab0432 0xadc39c87410e0a 0x97405488488113 0x1c1437586cd01fe)) (q (w 0x21207dc7390e82 0x39c39f415580d2 0x125407d82b70dd6 0xadc318858d0926) (w 0x227442d80430112 0x136423284630a2a 0xc40ec862b0cc2 0x106c31386250c32))) (q (q (w 0x24b402585490a96 0x6941414043856e 0x13dc2738569053a 0xfcc1cd833b0bd2) (w 0x1d04382854b122a 0x1cfc07382b70e72 0x186431885730dd6 0x18a43ff851b0c4a)) (q (w 0x106c315866109b2 0xc40ec804b0a96 0x118c02182b70a92 0x29c110404388ca) (w 0x11a207dc1f70536 0x6c2ef419b8e4e 0x2a4052833f00b2 0x36c06c8087010a)))) (q (q (q (w 0x16607d819b02c2 0xcc042801b01a9 0x3fc04880e30abe 0x190c0fb821b09da) (w 0x57c04484690336 0x1c140ec804b00b2 0x13c422087390e82 0x1aac0cf86eb0a62)) (q (w 0x51436680310d52 0x115c4e08527140a 0x188c266805d0806 0x16615b82750e96) (w 0x214063806110cd 0x164180830b07ca 0x4fc29383ab0d56 0x1364021874b0c46))) (q (q (w 0x163430c889d0cc2 0x189c41d85810b0a 0x106c31886250c56 0x764025854b0a92) (w 0x100c15b82750062 0x58c502404388ae 0x26244ec804280b3 0x13144d74043856e)) (q (w 0x1d2425b873f01ce 0x10e15b86eb0086 0x7642a4898909b5 0xde402182b70062) (w 0x152c2a487491312 0x26ba021c2b70096 0x39c49a80c70d2e 0x152425b873f154e))))))) (q (q (q (q (q (q (w 0x1bac0218a770096 0x149a021c2b70806 0x12ec4d7408988da 0x1bac25b873f01ce) (w 0x1ec02c40fb856e 0x100c01880fb02c3 0xb44af419b84ea 0xdfc5028aa7029e)) (q (w 0x39c0cd83ff126a 0x1cfc02585490dd6 0xc402180fb00f6 0xb0413a82b70806) (w 0x51c08a40438062 0x2a0402140fb9156 0x6a646480fa8337 0x6ae312860d13d9))) (q (q (w 0x17aa0f1c25d1149 0x79451d80110026 0x4c2fa421b83ce 0x8863e5800d0022) (w 0x5a40f2826504d6 0x9760e789ba8477 0x10c018823b0805 0x98624884ce8477)) (q (w 0x932139c7cb0351 0x225c0d442778206 0x79411d840304e6 0x6a6018804303ce) (w 0x149c11381cf0491 0x18ac33084db08ae 0x12c2a585490846 0x44201819b03b2)))) (q (q (q (w 0x8ec0f381a9112e 0x9ce018804303ca 0x136c3ce815f1369 0x161433084c90c7e) (w 0x28e4318862b0676 0x209c42c84cf01ce 0x1eb44a987010702 0x1f2436187bb0dc6)) (q (w 0x31c139872d0f16 0x12c2a58549015e 0xc40cd81d90806 0x9ce0d4803d0086) (w 0xdfc1c48a8d0f59 0x1b0c126800912a6 0x9cc02181a90f76 0x4213cc23b0806))) (q (q (w 0x9e444b8a9b044e 0x6a4139824d0496 0x100c11d81e503ce 0x6a626680430062) (w 0x108a11dc4f30f5d 0x199441d804b0a96 0x66c01881d909b6 0x132453c404b8a92)) (q (w 0x116402184c70986 0x1222025c1a90096 0xec125419b864e 0x131c52787d28353) (w 0x12c36084c90f36 0x932025c043097a 0x100c0e7804b0582 0x6fa018c0430062))))) (q (q (q (q (w 0x1c4428e404387be 0x9ce1d383c88097 0x4fa13cc1eb143d 0x25c149428393fa) (w 0x22543318292812f 0x1c8215ac2a5025a 0x7b447542b78946 0x12ac2168984859b)) (q (w 0xf7c20381be85cb 0x109c31d85348647 0x47a19fc5490922 0x13cc3e743818546) (w 0x13cc42343b78f96 0x3400880130bea 0x17c0dc43b7876e 0x904148405f895e))) (q (q (w 0x80431941b983ae 0x103e00981148807 0x7944c844798022 0x125627987e088ff) (w 0xa9444a81cb0585 0x13ac45184d6895f 0x13962a4842708b2 0xb0a0d1c1a30b39)) (q (w 0x1462273c27103ce 0x13ec2b4451588b2 0x15241e945b18bd2 0x197434443d38a96) (w 0x100c12545b391f2 0x2302014c0290286 0xe3c2ad45c78a92 0x152c2a4893a8c47)))) (q (q (q (w 0xf3418889028c77 0x298c49746538792 0x29644f3850c8caf 0xdd4404465d8c3e) (w 0x8b432e469787be 0x152434b47118c3e 0xea4294454b8a96 0x8c12646978a0e)) (q (w 0xc542964023804a 0x81c1484025862e 0x13cc22c833e862b 0x19740da8a58862f) (w 0x1c9e4cc84ea867f 0x92c12681450805 0x1f3e14382c28e5f 0x153e2a7869911f9))) (q (q (w 0x14b234cc4730505 0x11bc3f5c52713f6 0x20e427547ed84e2 0x143c1d3802a900b) (w 0xaac149450f93f6 0x440098638906b 0x1b6e36d800d0db6 0x4c008800d0c0d)) (q (w 0x3408b48398f86 0x3438a488b8026 0x22563ca80130022 0x228e3cb813b0ea5) (w 0x230613d80310e6d 0x23ae51980c707c9 0x70247ec2491515 0x20b2334c4eb0cd2)))))) (q (q (q (w 0x1c3c15c86310b5e 0xdac14888fd083a 0x45c00a811500d6 0x440068839112a) (w 0xf3c19786330026 0x196429683f70a12 0x137c2a18a3d0a4e 0x7ac25b84e10976)) (q (w 0x14444a582c303b2 0x113c1aa84888cb3 0x213440c864d0392 0x4ec0be827d0b9e) (w 0x17ac41c8895084e 0x12e425b84bb0d52 0xa640fd8031097a 0x4400682a9042e))) (q (q (w 0xac42888a3d0026 0xfa21aac659055e 0x3408a83550492 0x28f400886330026) (w 0x196415782b10a22 0x5c4433815286ab 0x2c1f280390182 0xddc25e802500f2)) (q (w 0x14ec28384b909c6 0x2c00785270a5a 0x1964239812b0552 0x8aa01cc35503da) (w 0x15e0048057020e 0x484062835f0799 0x8aa02bc39300ae 0x3c61c980f10012))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80273610948624),(17,101167351849095),(18,136903225057464),(20,68915671629080378624761991),(21,118761685926023),(24,516155),(28,1139547611097137299),(29,14429921343),(33,4464634533976249663513),(34,2268352339660362682511913623595129562200166366323748913177),(36,124824321182498850242396171),(37,38690090808160015769862200),(41,128656552321179),(43,38219666121829960245087302236192784524),(44,6863017558368784359593),(45,16616688715103144019930474951534026758),(46,138554572652590),(47,5111761502068765495178037701197962),(59,29622150978320222617223190),(61,131953543487662),(63,386607293668238145668766643469147292467217),(68,1121530463808970936),(73,111838108835818465202454612),(75,846779546229465235),(79,14832787611),(81,1139544862318100657),(86,127006076756103),(91,134702792351920),(100,138546586230800),(101,117659959222411),(120,569517405656426543812810293394),(125,828762948495360138),(128,8523233532751855911081),(138,91819019944070),(139,94018043199622),(140,98416089710726),(141,1917155),(143,14905419600110310195234),(144,92918531571846),(145,95117554827398),(146,99515601338502),(153,194620672491619),(159,136904768684215),(166,1080963977804906559),(167,1035923583082487942),(168,15237433987234829778958),(170,82209907568657337390530567),(172,7302553858654636807934968194465862),(176,72542412194436119065378985),(178,139100570378413),(182,37783101309053563637825553),(183,131957033476281),(191,2170465435547780508135207559380998),(193,163425616307353245215308726278),(194,10994736881380318609451),(202,837765199746654346),(203,1053944579064430763),(204,1053937981860438154),(205,13355924648408021327914),(206,1053943479552794762),(209,2028392006581302911773276692037642),(212,968374537145204799),(213,1589820702147141654),(215,828762946549137542),(219,9335151511563212128460),(220,465521978879489530049099808910),(223,4464634533977927442488),(232,64986662710820436945584274),(241,36574175471425633116168209),(249,16616688732438838669006218255830958086),(255,1116995524140335277),(260,851282596369686674),(261,102266796671155),(262,100067639189650),(263,102266662445202),(267,837768498281513018),(269,8486529193589360418918),(270,1002755310541218761608228102150),(272,1116991675178483832),(277,8486470663288824971398),(285,1135024761962668118),(302,6863013051470286340242),(304,37783101309054663149355025),(313,1103500670391722134),(315,101167352037531),(316,1121528810917257389),(317,95663820357678),(321,9298280537012527620276),(346,8633918500243850543278),(347,1139543212648267963),(349,1751934893556154414),(358,132503769112745),(359,14794739153262386675778),(370,9335169526508390088877),(373,9298212923638247186507),(375,12027664488512367419398),(376,12027736550504451858438),(377,136903627759817),(379,7600864798369482096774),(381,977398780709625990),(382,69521204589671502350762184),(383,1049465171377447046),(390,4612172455569883889693),(391,136904768684201),(394,846779546565165203),(395,309521583996834513704880406566),(401,37783396497475194570645529),(407,95),(409,968389382498336903),(411,1540278906819895321),(412,1630361895557636173),(415,76473708756678421285077169),(416,972895730300936330),(417,114912791191752),(420,1117010918846414994),(426,1139547611097137320),(427,1103483076057931942),(431,118210855911559),(444,1661898637552844880),(446,16107872465),(448,1000293334364073782189368819741),(451,480499473734250616438069772547065448251421),(453,2028466291749516060052333485178886),(456,12470404365078758055954),(459,4612231004564062928921),(464,127243722573444371188432916),(470,118211392749703),(475,9298276004824792498293),(481,15975159617400802197542),(488,1139544861915447469),(489,1585329197415915537),(499,16644776150),(500,819754099772031030),(502,247615513981987629636415406086),(513,8412557571359201657000),(519,68915413320611904489603206),(530,37783101309053563637989424),(532,963870387493060671),(533,1884387),(534,1117027413601517748),(536,29922832695026112912244742),(540,4169378540207890579470),(545,56826413437437136883367999),(553,117661569327182),(559,4612231005665252311069),(560,2454431560583041301546289728946210),(564,13282196222757367775272),(565,13282196226605859799080),(568,1135044011470029001),(571,1080992019110232232),(572,8412526040113757872262),(573,13355929156955920621615),(575,102816686661805),(586,1135039055613829232),(591,2271899778577775247328590166507564),(592,2515288693821595292415957181939756),(596,3357703786015330902042),(599,6899911046516270555303),(600,1080994218401956011),(601,1135037413930401964),(602,1135039063399170220),(615,4169450601101067157521),(622,15975159623998677270554),(626,2454458798287105712296378656768048),(627,136901815558313),(639,846779546028163211),(642,13724936103172250435636),(645,16443400338),(646,136355885252788),(647,1135041810701648007),(649,38689094629935190389743638),(650,113643749955257346237980728),(657,16617053857904990317674203731435069449),(670,76473745668182069678473425),(674,3394597274164025352214),(675,1139540460714762419),(677,36574286196909029418278929),(678,233105055793214),(679,4612231005665520762940),(685,14351864145614343323654),(686,2941243),(687,14499438098204019736582),(688,14647012050793696149510),(689,14315123789751604543522),(690,14942159955973048975366),(691,15089733908562725388294),(692,15089887040847405711394),(693,38690238458673799111573564),(694,968389382498336911),(695,100615448510550),(696,2810167),(697,3547451),(698,75264635363109006095352008),(699,14499591230488700059682),(700,3350799),(701,279798327856941718981478326286),(702,3481873),(703,3514641),(704,3547409),(705,3449113),(706,3547417),(708,3416349),(709,3514653),(710,3547421),(711,14647165183078376472610),(712,14794739135668052885538),(713,127243722429311588778786836),(714,1801474489457229870),(715,1819488887966711854),(716,229255959691314),(717,837770698042974374),(718,2028384577127457100133599765872650),(720,139100771164253),(721,3350827),(722,3383599),(725,166584602312766),(727,3547439),(728,20771560723676335863078944001633878050),(729,37783101309053563100954672),(730,4722776358820086505501),(731,14499591248083033849922),(732,128452353245149422426865676),(733,6936818046562150334610),(735,8486326530506415587462),(738,3547447),(739,36574286156395874695446578),(741,153522700935622380045549748238),(745,1693419988129865753),(746,126034796753829742013726740),(747,237503102304318),(748,3187043),(749,80273610948675),(750,3187015),(751,2028448957264014187361744988487686),(752,3318099),(753,91277699689437103546294314),(754,14942313105852063088706),(755,80273610948709),(756,15052993570294320398402),(757,1035908187906162790),(758,247614002861602096447494873094),(760,1080944184179867760),(761,80273610948636),(762,1116972981198831736),(763,3383631),(766,3481935),(767,3514703),(769,3187027),(770,968376736503939206),(771,1053922586415644778),(772,100949254004974105169363023),(773,2842959),(774,3383639),(776,819698566514991119),(778,3514711),(780,3383643),(781,3416411),(782,100067235586064),(783,9335151511563211866284),(784,3514715),(785,117571393638779157615820806),(790,3023201),(791,94905288935628472513347613),(793,1026919683100868776),(796,80273610948632),(797,1585333595462426649),(798,3449191),(799,3122240455364105195389349438561857214248787978),(800,132503702012077),(802,13318999627365622546498),(803,6936818044362321772691),(804,3383659),(805,2973999),(806,3481963),(809,8412710711340798935190),(810,262474119589653374185372729350),(811,846779546699481258),(812,1139547611097170104),(814,76473708756678421285077164),(815,316949224232551299505336025136),(816,3481969),(817,1053937981860438171),(819,6863008549519725232191),(820,287231710084410253704163573798),(821,3449203),(829,1035943925054292115),(831,2535600817008984079946625629782072),(832,963865983741968409),(833,8633918497494601515146),(836,13577366650333239574576),(837,316950433158366405036788400176),(839,9335174029561080512725),(840,112443752373287389384835154),(842,193521630511183),(843,1139547609755197624),(844,76171514199739022911635625),(845,230906032537662),(846,32644945196747556865630287),(847,38689426666823268199686206),(848,1053937981860438159),(852,810743601982406702),(869,14228807835),(877,98967590600728),(884,118761685704775),(899,783706608773414958),(901,819735405792378934),(903,837749804301860922),(904,76473708756678421285118124),(906,927821796849270862),(908,963869287847886934),(910,80273610948698),(912,139104060407995),(913,828762948696940713),(915,13651712138407981105202),(917,100949106390483070995275783),(919,69823878640316744065187990),(921,1135006073687965820),(978,14315123807345938333762),(999,842274297401966763),(1010,13429788191944845393964),(1011,1504246261309063238),(1012,1504264403250921542),(1013,1135044010865787060),(1014,1135044010798645417),(1015,128107534688406),(1016,118761685925959),(1017,3383655),(1018,2548015),(1019,2941231),(1020,136354877718617),(1021,31133086873890827478229014),(1022,136355548889177),(1023,3449209),(1024,968389380350853254),(1025,1657386792527921231),(1026,38690238436163497958539314),(1027,36574175471425634928361497),(1028,38690090862203211029807160),(1029,13872496542763753201752),(1030,227057741840446),(1031,38689094494810157191938074),(1032,4612231005665252327480),(1033,576512435524599870),(1034,576512435256164414),(1035,131956831207505),(1036,3481959),(1037,38689574294822350798438438),(1038,207266532540478),(1039,1040450275608158358),(1040,37783101309060161110409278),(1041,16107044957),(1042,235304079048766),(1043,1585329197550338065),(1044,13355929156956256165935),(1045,8855198355534348337206),(1046,91277847263391892245962766),(1047,118209782169742),(1048,139104596893867),(1049,13023977845517972111420),(1050,1139513522210095258),(1051,837770698043023529),(1052,1053941280395296874),(1053,3514721),(1054,2744623),(1055,3449143),(1056,2892123),(1057,12802319643320634392602),(1058,3416379),(1059,1134987379708313724),(1060,2028448957264014187371642338213922),(1061,76473192009122789901680778),(1062,3481903),(1063,96217066496016),(1064,3383607),(1065,16980418780),(1066,3449175),(1067,38689094494803559316766734),(1068,4722762847470978908182),(1069,3416445),(1070,7896057741189812011054),(1071,1135006074023149614),(1072,16980418748),(1073,102816686686381),(1074,139100771729562),(1076,139100771664026),(1077,78624410157102),(1078,824241204979908742),(1079,102814740168794),(1080,102816082477195),(1081,132503769120943),(1082,2580791),(1083,18136064257745605194104854),(1084,16644751449),(1085,11584834534455804092442),(1086,2892111),(1087,3246982779830578323470),(1088,2842967),(1089,3394610785512998879258),(1090,1135004421198839854),(1091,136351656714294),(1092,126450683011155),(1093,8412526040113959207050),(1094,56831271674513373186796507878004015118),(1095,136354877939814),(1096,113809252540462),(1097,16644964481),(1098,927840490828922958),(1099,16711983288),(1100,1117010367009726510),(1101,173180866805810),(1102,3383667),(1103,14020102025499160313916),(1104,1035927975893524519),(1105,8486430115490425069607),(1106,36574175471425633317494801),(1107,4612231004565203771417),(1108,15200693644016407478328),(1109,101167352037514),(1110,100067235807295),(1111,153521491862228812826698629134),(1112,11474154062865580212238),(1113,14564352146),(1114,2028404384168011861222355525255174),(1115,14832795857),(1116,76170812975766242443280558),(1117,10335928343),(1118,109416420237795827026190383),(1119,3416435),(1120,102266259095598),(1121,134702389682322),(1122,2064477),(1123,11437260581316170539030),(1124,8412544060559849750675),(1125,1135039609732268201),(1126,9150422825756194070571),(1127,2454461270236994620042337027686434),(1128,14020102025498824900637),(1129,36574175471424535953604625),(1130,13577380161131920089105),(1131,9298276032309361516649),(1132,139102985822269),(1133,153522700935649406041897353242),(1134,136355885293748),(1135,139104060317884),(1136,14832730313),(1137,3416427),(1138,2974007),(1139,963836846482595895),(1140,69520097627382948394500263),(1141,4665491538897382027522151778762886),(1142,38689094494810157191938090),(1143,139104597213372),(1144,131955220422673),(1145,1135020363916157006),(1146,1117010361103884343),(1147,139104597278907),(1148,14020088508102268911676),(1149,9187577558973266985127),(1152,118211594215559),(1154,936862535503896711),(1155,1121524962492252266),(1156,85837127803408787347546131),(1157,118210788769938),(1158,153521189446297461233054695446),(1159,129758144315562),(1160,9298280528218313654452),(1161,874060931337305936670510252112),(1162,104575551798932480008347677),(1163,102815948423322),(1165,117653516017691),(1166,10334953487),(1167,101167352160403),(1168,576512435524665406),(1169,38689094629935189986885658),(1170,13577366650333239771215),(1171,84629271881429188815798289),(1172,2028466290842674116885172300431366),(1173,916185040805901156987932467227),(1175,846779546498138282),(1176,134702725243050),(1177,1040449725517127830),(1178,4722780864069048614938),(1179,1139544858761240749),(1180,4722762843622621134918),(1182,1035925232752582790),(1183,228707009282110),(1184,4722929484506019119133),(1186,38689094494809606832078874),(1187,38689094494807957900247062),(1188,623997044287575777866839130279),(1190,8486475169637500305608),(1191,36574286196931022201487422),(1192,8486331036855090659496),(1194,117112015798472),(1195,13208413754460270772294),(1196,111225898316026438285582384),(1197,1666395640982986802),(1198,136901479940246),(1200,139100771778736),(1201,517270574809543096182087323228840905113660),(1202,1139547610761617589),(1203,32342160285471894008897550),(1204,231453774987314),(1205,12349472829),(1206,1139547607473193129),(1207,1040450275608510671),(1208,1612380482799722594),(1209,827009236169686802115452338255),(1210,1121498574079033510),(1212,1026942225639629000),(1213,203426093613138),(1214,6775131975356348764950071230414920),(1215,1715941833081323608),(1216,2535581007851665260734022372622370),(1217,203421664575586),(1219,118761685434451),(1221,103366642786331),(1222,118211594076231),(1223,4612208484366902853661),(1224,102816686669997),(1225,14020088512500718198876),(1226,100949106390486919353589774),(1227,1040450275608019079),(1229,118761684885575),(1230,14228807831),(1231,118761685942470),(1232,114852675792881974466011165),(1233,508966138500808783),(1235,103916064104594),(1236,6899902037117254189202),(1237,842273197286178962),(1238,1612398075187101799),(1240,70729097265498520244568235),(1241,129205167038618),(1243,136901815623856),(1244,25577393810342749760629556947743772732714110763015),(1245,837770147146154130),(1246,102260823253050),(1247,1121521666105204940),(1248,1139547610493149365),(1249,1139547060938694829),(1250,1139547609687875765),(1251,76473598062703729834377396),(1252,4722888954308798857278),(1253,193521630543951),(1254,12987084355170590187600),(1255,842273746773524627),(1256,1612416766616059942),(1257,138554908508349),(1258,1121523865061089449),(1259,1121523315305275561),(1261,819750795531894807),(1262,1062978719843696715),(1263,1058448728715903115),(1264,837731656990597167),(1265,3039575),(1266,84628054112583101765001223),(1268,13023977838920633810992),(1269,38689795660254836148273169),(1270,1540281106246066198),(1271,1540281106246066246),(1272,101167352037427),(1273,1139547609419415733),(1274,12617973809),(1275,12348530737),(1276,104576031423286146071388186),(1277,138554908549300),(1278,9298280537014742220980),(1279,102816485294234),(1280,75264635363083714307678358),(1281,1121523863249158325),(1282,837770698043064486),(1283,8597218685024632193230),(1284,100949253964441708053258310),(1285,3357703783266551832602),(1286,960675626661731354803788120098),(1287,38689094629935190389702730),(1288,842273196279382070),(1289,842273197621723275),(1290,851283146125410358),(1291,103366643761299),(1292,28413151371729298604556310),(1293,15975159617400802197518),(1294,6899906535768877908119),(1295,1121499123834814637),(1296,98416425255046),(1297,16616688737389691836617105506075492358),(1298,6774919083523646816531151174754318),(1299,12322888959833657434129),(1300,12987084357369613451293),(1301,1040432681274695830),(1302,118207634554970),(1303,11437260581316170539046),(1304,1666395639304904759),(1305,69520097640890996886749318),(1306,1504264403250921486),(1307,6774919088359350094984720541106190),(1308,3357667750071486357530),(1309,1026919682966675591),(1310,15369437304),(1311,8412526043962652614802),(1312,1121514518809747640),(1313,8412526040113757700186),(1314,100949253964441708053258254),(1315,102266795933759),(1316,128649974718551),(1317,3039585),(1318,4464526447037047627802),(1320,16913465473),(1321,56826413423925238221193362),(1322,103366643761291),(1323,153824246902122092289668271055942927532049),(1324,1139547061005811892),(1325,842264949606695046),(1326,136901480038566),(1328,1116992769119412278),(1329,102816753819818),(1330,9334894774494990540970),(1331,9335169497370795024555),(1332,9335151508261589835914),(1333,102266326270010),(1334,32342123337931752686624782),(1335,118209245298823),(1336,127558852591782),(1337,4612208487667115458589),(1338,69521167678165653793161350),(1341,100067302817846),(1342,6241361936),(1343,102266326351930),(1345,4169450597800854544401),(1346,103371643502711450154688534),(1347,127557711626329),(1348,16711983318),(1349,1085467577835462710),(1351,1080977172481056822),(1352,16643727388),(1353,16643735641),(1354,1612347497450889254),(1355,100063142092854),(1356,116010960453811),(1357,75264635363083714307678375),(1358,139100503318704),(1359,138552290541649),(1360,13825089564),(1361,103366375415984),(1364,851282596503937190),(1366,833266548055834670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514689,get4 s2514689 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514689 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54e01882b90e9d 0xd2c02b810301e1 0x14b40cb837b07ca 0x138c25e80250686) (w 0x149c29d85070972 0x12dc15882a90976 0x11cc01c81ed0cb2 0x239411b403986aa)) (q (w 0x1aa202bc13b08f6 0x9bc25580f1897a 0x15a0b8c03904e2 0x15e0fd82b9084e) (w 0x85c0cbc2a90521 0x5c425c85eb00ae 0x4c0068839022e 0x12ac1f480110c66))) (q (q (w 0x94421e848f0946 0xe4138826b04de 0xcec1cd864482e3 0x13ac183815d08d6) (w 0x112c227848909de 0x109c0be80570382 0x17043268819109a 0x7ec11b85bd117e)) (q (w 0x241a02bc2b90276 0x85c19dc057096e 0x176c2f581970687 0x133408c81170bce) (w 0x9ac1f482510a22 0xd2e01c826f04e2 0x94428884cd0675 0x9c419dc26b07d2)))) (q (q (q (w 0x14fa1aac03904de 0xd543b883778552 0x10fc21787830f7e 0x9c4137834b001a) (w 0xd0a1a5c1710072 0x10bc3c187bf06ee 0x13341a58011087e 0xfa40b882510a22)) (q (w 0xe4137827104d6 0x1e0c217833a8687 0x10fc1bb82170f7e 0x9c40b883430026) (w 0x3c425c803904de 0x3c601c827104de 0xcee05c83d71431 0x138c1a385070811))) (q (q (w 0xe4158853f0a3e 0xe60b880f103d6 0xd0e3a7817d0ebd 0x3c415880390a85) (w 0x155c409403982e2 0x17cc1ff871c81e3 0xd2e2ab881482e3 0x1d4a1aac031145d)) (q (w 0x17aa1f4c75f148a 0x1efc0088013001a 0x71441e835888f7 0xf0e1e185d68947) (w 0x147e01885510a99 0x71c0e080411445 0x179e018880e8bb7 0xc404581f9047d))))) (q (q (q (q (w 0x191605f80fa8117 0x149232cc3891461 0x1f42354c43f0876 0xd6c1ac82e7064e) (w 0x15441b6868a8ee3 0x203e42183f28d17 0x146241ec1fb0ea9 0x13cc29a4519903a)) (q (w 0x6943f2481d8922 0xdbe26d84d706de 0x1e823f2c4030491 0xcf42504843864e) (w 0x3c61ff80f0867b 0x1082250c64d0909 0x292c275486787fa 0x159c2f782f091cb))) (q (q (w 0x23e420386f485e3 0x128428f45ef8532 0x13742eb44a18922 0x1186230844a89bb) (w 0x1bd4203836b1025 0x23fe330851e91fb 0x219e2a8837510cd 0xcbc1ba84071025)) (q (w 0x246c2f349038aa2 0x246625e87aa920f 0xc435a86f51206 0xc4406492d8ed6) (w 0x250e1ff89149277 0x25124a5c39b0a09 0xc443d40e981d2 0x3c607887a090f7)))) (q (q (q (w 0x3c214ec29d0ac5 0x1bd425e87ab06ea 0x1dac018832f0d6a 0x14242a040f18f5a) (w 0x79c0f28719055e 0x257e1ba881292a7 0x25de01883ff1025 0x2d43d3813d047d)) (q (w 0x38c06f8567098e 0x10142f481fb10f6 0x211441f83dd07b6 0x24fc34d88151026) (w 0xc438b87a30efe 0x1bd436b86b506ea 0xe43d585590532 0xa6c52b8086930b))) (q (q (w 0xf741ed840501f2 0x204c48380d10afa 0x1dfc4a3854d102a 0x156401887170f46) (w 0xe43d583750dea 0x1c6436b819f03f6 0x139c128826f0d6a 0x1d5419789850586)) (q (w 0x24b43d780f112a6 0x115c29340d18ed6 0x15644af86b481f3 0xe43d58031065e) (w 0x1ebc07880d107ee 0x11aa068c76b125a 0x3c6225844f060e 0x17140fc808b0bcd)))))) (q (q (q (q (q (w 0x8da045c0310bae 0x16ca0fcc259026e 0xff429b425983ba 0x9f40ba849e88d7) (w 0xf741ed83710a72 0x2484409868d108a 0x11f4406893f1206 0xcbc01887a30efe)) (q (w 0x23b224fc4070aa6 0x1b5a2bec03102fa 0x1ea435a86f5093e 0x7ec19785530afa) (w 0x127c14f86f4893f 0x34439e87550ed6 0xc446d449f8f5e 0x179e25b87aa8b67))) (q (q (w 0x236e275894b09dd 0x176433cc6790266 0x3a2476c5630ad2 0x2341c8856502f6) (w 0x22fc27584ef09ea 0x3a62f08031127e 0x8422684590bcd 0x5f448d82808043)) (q (w 0x8445a42818062 0x8fc0bd817504aa 0x1dfc13e81f9046e 0x4ec01887170f46) (w 0x18f414087a903f6 0x1a6c04588450b8a 0xc409d893f0bae 0x22e47383548043)))) (q (q (q (w 0x47c09984f709d5 0x37c37a42558c6a 0x22c09c82550aca 0x9f40fc817b02ea) (w 0x17140fd887b0afa 0x24fc2eb8845117e 0x1c5c3d1877f0042 0x1cf43aa876b0062)) (q (w 0x1eb42ab832f01a2 0x7ec2ac89068043 0x1eac19787550ed6 0x8624f80210072) (w 0xc40d381750381 0x69e48d89448117 0x23d41aa41f98062 0x1eb42ab85d70b8a))) (q (q (w 0x177417742818062 0xdbc1b483730ca2 0xbbe2ac844d09b6 0x176c2e480b104c5) (w 0x6c177845d0b22 0x27d410c813b038e 0x8fc12881f902fa 0x18f432d808b06aa)) (q (w 0x1a6c40685af0b8a 0xe43d585590bae 0x4ec0fd82810a22 0xc438b87a30efe) (w 0x34439e87550ed6 0xa64197849f0a62 0xcbc14042638042 0x69a140c76b0eaa))))) (q (q (q (q (w 0xbbe2ab803103f6 0x13b431b84f70ad1 0x954074808d0266 0x3a6018893f117e) (w 0x159407488f5128d 0x5f40bd817504aa 0x4e409b81fb05de 0x155c49f88bf0502)) (q (w 0x1c5c3d1877f0f5a 0x1cf43aa876b0062 0x3a6131832f01a2 0x1b212ac6370cf1) (w 0x136c1b483750036 0x15a40ad815f038e 0x5f40bd82550af2 0x8dc11f821903f2))) (q (q (w 0x22fc38b87a30116 0x175c2e285af127e 0x1564018880d0cb6 0xc441e81a68037) (w 0x86404688c680db 0x13b409986370ace 0x5d4476821f09d6 0x4dc036817d02f6)) (q (w 0x171441e801b0272 0x1dfc49f85d7117e 0x1dac01887170f46 0x8419785310eaa) (w 0x34439e82630a22 0x3a401c87ab0ab2 0x1ac3c7401b893e 0x1b60be827c8043)))) (q (q (q (w 0x2522045c4270941 0x14fa046c8fb044e 0x13ba068c22d0452 0xffc3d040e9884e) (w 0x11dc18c852882b7 0x1eea0bdc9c10a12 0x13b20d3c7e307fa 0xdac3ce41f98712)) (q (w 0x87e20f842107aa 0x95616282c90779 0x14b2131c3750fc1 0x1b0a140c2dd08ea) (w 0x87e10f841f07aa 0xbbe3808aa11399 0x101c3f18a9f1399 0x1b0210fc21f05de))) (q (q (w 0xbbe47886b306d2 0xdbe203838707a5 0xff41b9c36b0f21 0x144a1c8c41f0846) (w 0x44445449f87fa 0x15e621e853e8943 0x285a2c8c13b10ad 0x20522e4c00f0332)) (q (w 0x18b440145db86d2 0x27a44e545e19396 0x4b410645e786d2 0x1b141fe86b68c6b) (w 0x19462fb8a268c6f 0x14b21a5c3750695 0x100c4a8446d88da 0x4420188348cf3))))))) (q (q (q (q (q (q (w 0x1e8e11386328e2f 0x1f6a41ec1671409 0x16ac0e44857919a 0x222e458823e8b57) (w 0x3ae2b0858701d5 0xfb41f845618122 0x289c3ea458787e6 0x1e64248879a9163)) (q (w 0x3400985f2919b 0x4c2f848e78022 0x1eda476c011001a 0xa02478c7dd07fa) (w 0x10242a142818d1e 0x246e0d684a0920f 0x4ec54a492d82d6 0x19740f68632928f))) (q (q (w 0xb924a5c2a910c2 0x23f43d749538562 0xe43ed48fd8d6a 0x1afa4c2c7dd0fb2) (w 0x1aba4c4c7d1144e 0x1de24ccc773144e 0x14563b987770a2a 0x269609682af0c3d)) (q (w 0x26be2ac85530fc1 0x26d63bb817d0fb1 0x172a47ec8fd0f1d 0x27843bb45cb82fa) (w 0x1e6c0ee86b29383 0x1ebc48186b4939b 0x1bea481c7ab0dea 0xdd440a49d99052)))) (q (q (q (w 0x279e0b5896093c3 0xb0a4f4c16b0505 0x4c52149f583d6 0x23b63e388ec8027) (w 0x1e7250cc2e70fa5 0x4a511c6d507be 0xf7c3bc40138f66 0x1b0c1ef86a2945f)) (q (w 0x107c2108a2306d6 0x290e25081969463 0x1f8a522c8610806 0x1b42525c6e507be) (w 0x101c3cf4a2f945e 0xff454f4a4f8de6 0x1bfa52bc423083e 0x292a52fc7e1080e))) (q (q (w 0x1eba53bca3107fa 0x295a53cc6e507ae 0x4a44f44a5794ee 0x1cbc04649e984d2) (w 0x288c1b487fc94ef 0x1f6a540c41f0842 0x2a3636187df02da 0x10963ef84250fb5)) (q (w 0x2a963c8806b0d6d 0x1adc55281dd038d 0x20441104aa78f72 0x12a43c84aab8e66) (w 0x1ee2557c78f0de6 0x1bdc3de871b070e 0x1e5a3c0c7810f76 0x1e74359879b114a))))) (q (q (q (q (w 0x22c43d648a58daa 0x233429c48b18d86 0x8ec29b48cd8f3e 0xbba558c7af0f5a) (w 0x28f43194ab383d6 0x1ee40ee8260956b 0x14c41fe863711e2 0x23c6096895284c3)) (q (w 0x127e3f0849f0f71 0x9341e6802d0455 0x1ef4549839092a7 0xe465188a570c6e) (w 0x107c31b826104c5 0x5f41e142618846 0x8841ef8aaa84c7 0x295e40887e08c6f))) (q (q (w 0x2ade3bd817d0fb9 0x1f6c42b808b0fbd 0x22e3bc87e30faa 0x19ec4dd802d1465) (w 0xf3c1e483cb0cf7 0x40609481009377 0x1b1435784911051 0x19e2414c6bf0d82)) (q (w 0x19e6135889704f2 0x2401683eb0681 0x1c640a782d505b6 0x190412682010806) (w 0xad255cc67912a2 0x114414142b58402 0x2aee25f826b056a 0xbe44cb816f08a9)))) (q (q (q (w 0x81c120818b10da 0x24420b7c293052a 0xa0c23b82d30632 0x9ac4a889118402) (w 0xedc40587be932f 0x80447682210806 0x1b04064880a957b 0x1efa405c6c3102e)) (q (w 0x88420183b7129e 0x1a624a7c20111da 0x54234cc2690252 0xf2a0a8c62506d6) (w 0xac44fa4abf85ea 0x18cc00685be93eb 0x44006840e8b7f 0x103e40688a8801b))) (q (q (w 0xf42454c9370c3d 0xc441f543d18562 0xf4249bc3c9079a 0x10b615884a7085a) (w 0x53c4a8800b041d 0x14a42848a0502ce 0x26f43b64ac1827e 0x2374139850c9587)) (q (w 0x9340b1840284e7 0xaa443089610496 0x2b1613485be8a1b 0x19e241ec83d09c5) (w 0x6d40f74ac78d32 0x1ec11789b69593 0x69c4af86c29597 0x252450241a78fbe)))))) (q (q (q (q (q (w 0x116446a495f912e 0x2b36016814e91ab 0x23a64a888e91409 0x2b3e3ec849512b5) (w 0x1f4c3eb881d0fa1 0x2b460ee89ea903b 0x23f228cc4f30a31 0x23f64068625043e)) (q (w 0x297a37cc6f911cd 0x248440a880b06ea 0x240a473c80d0cfa 0x240e28888e707aa) (w 0x1e9c27983d514e5 0x189252fc7d70df6 0x1b1410f879f0ca2 0x1efa328c7d7043f))) (q (q (w 0x2b4e1db883912b6 0x2b5654f84071541 0x149a56bc921102a 0xb0c270c22709c2) (w 0x22e446588e9044a 0x101c54848cb8376 0x189456b8a311496 0x2b5e25d8a4b901a)) (q (w 0x101c27988e50c75 0x1dcc3778779084e 0xc4368877b0eea 0x22e40f888cb15ae) (w 0x232e25c84b70376 0x239637083d70f55 0x2b6635283750dfd 0x1ea256dc8f90f71)))) (q (q (q (w 0x26643b44a499492 0xf5c3b549998ed6 0x27843f04add8da2 0xf5c37a49e18d8a) (w 0x8941614adf8d8e 0x22e64af88b900f6 0x19841ef88d50d45 0x15340d387f90ffa)) (q (w 0x12fc45c81a791ce 0x149a570c8cb0376 0xdba141c2831596 0x1dbc3868779145e) (w 0x115c14180310ece 0xf4c315866109b6 0x1ddc203837503ba 0xc43bd86af0dde))) (q (q (w 0x2b4437f4ae38376 0x2b443f04ae58d4a 0x2b944a08ae78d8a 0x2b2c2288a0495d3) (w 0x115c57483cf0a52 0x232c57181bb0506 0x20542038ad888a3 0x13cc5464ae99242)) (q (w 0xd2c3f04a8d8a6e 0xd2e57486c50fc6 0x21e4063881f0499 0x2b8c228834b079e) (w 0x2354414434b9196 0x1fe43fe86610c9a 0x22e4473808b0a9a 0x232c5718ae10696))))) (q (q (q (q (w 0x235c573434b8376 0x2ba44f044518fc2 0x6bc0a588aa903f 0x1c0440386fa835f) (w 0xc8a414c6c70dfe 0x1dec3bc86ef09e6 0x207a45cc0310da2 0x18941c848cb90f2)) (q (w 0xdfc48a82f50c32 0x28bc54983c90796 0x231440f83cf1522 0x22e425c88cb018e) (w 0x232e1a5825104d6 0x9ac12888b915ad 0x22e446581a70696 0x69e1a5826b04a2))) (q (q (w 0x1c721a5c4b9158d 0x2fc057856f0a26 0x1b0c035879c8adf 0x144c01086b49173) (w 0xedc0214021954a 0x211a465c6db0442 0xe5e31c85f5072e 0x1e4231cc0710215)) (q (w 0x1e6436a8713008a 0xeec12a888905ce 0x29b43c742558a8a 0x1ad437a87a90f42) (w 0x1864306802104aa 0x95620f8625113a 0x6a2029c34500a5 0xc413f41a9818e)))) (q (q (q (w 0xa16018828484ff 0x165a13ec03104f9 0xc42ca45978062 0xaee01882ba8b2b) (w 0x20b2317c0310c5d 0x1efc10d47138062 0x105620a89948437 0x250a416c4131411)) (q (w 0xe447849438816 0x10b6096842c91e3 0x1fb204bc099012d 0x154c46847ed8252) (w 0x25662aa895891a3 0x1a62433c40b10cd 0x155446a46998072 0xb9609682e48aab))) (q (q (w 0x68a2cec10f0b39 0xc440741a3821e 0xcf621a833c901f 0x25122c8c2b90b21) (w 0x155c40448d58062 0x25162ac89ea9013 0xcea3b8c4110ee1 0x4440f9433b881a)) (q (w 0x103601884dc83e7 0x222a205c40b0a25 0x225c4a444dd8572 0x23644b808c8a27) (w 0x1e02445c5531241 0xc402247818f62 0x1ec601888c6808b 0x27e2235c55308d5)))))))) (q (q (q (q (q (q (q (w 0xc403648c78826 0x179e2ac85e680db 0x1da257c265095d 0x104c2c340778822) (w 0x2b5c46282548823 0x9d411984b70976 0x69c1a588790972 0x211a12ac0af0376)) (q (w 0x104e2f985f508be 0x70c28b84450f7d 0x8841db84a109d6 0x7b40f8820102e6) (w 0xb0c149829503b2 0x227431885af0c82 0x111631487ff0c4a 0x117e55885390ca1))) (q (q (w 0xd6228bc8b10f39 0x2b5420f458786d6 0xdac20a46518846 0x297c44f821e882b) (w 0x2ac431285f70a2e 0x231420f862710b6 0x1d40388412843f 0x1a8414b8207043e)) (q (w 0x1842228299096e 0x190412a84b90216 0xd2c43c88c5083e 0x18ca10fc1bb034e) (w 0xa440f681f115a6 0x92a222c6410586 0xad40cc84450512 0x227410f80ef096e)))) (q (q (q (w 0x1904462841f0c4a 0x69c1a588790972 0x255210fc2550376 0x289c3da444585a6) (w 0xd8c47987710f7f 0x8ec064845709c6 0x1ffc28b851b0a3a 0x6c431286290bee)) (q (w 0x12dc25d86a10ca2 0x12e4085829500c2 0x6ec0d3834b10f2 0xaf4160825104aa) (w 0x259c3df4255843e 0x8ec064898900d6 0x23145578517037e 0x17dc25b89210976))) (q (q (w 0x374462841f0c4a 0x12e410f825104aa 0x6ec0d3834b10f2 0x12cc22284e2837f) (w 0x7b40b383490726 0x19041268ab912a6 0x2b5c0d4803b040e 0x31c1a584b90976)) (q (w 0x6fc25b81bb0766 0x6b448b41bf834e 0x2aec3f2421f9322 0x251435942558fda) (w 0xc741ac879b139a 0x84186848f091a 0x18942fb8ae515ce 0xd2e17788c50842))))) (q (q (q (q (w 0xd2c1e7896314f1 0x1084409862710b6 0x2a2426082ef118a 0x2b4435f44458856) (w 0x127c3d544b391f2 0x984313885b0966 0x7e435b449f95ce 0x203441d83d30d6a)) (q (w 0x14dc3468693113a 0x29e4472857509e2 0x1114462849f079e 0xa6414380af03e2) (w 0x11d44db824d0492 0x9544cb89e902ce 0x2a241418457043e 0x7e60dd81a7037e))) (q (q (w 0xedc37c849111a1 0x95641c88ed0e66 0x115c0b5896b093d 0x8444682df08aa) (w 0xbbc08d80af118a 0x514312860d0bee 0x1944313885b04aa 0x87c15a8879098a)) (q (w 0x6ec0d381f9097e 0x954095872f037e 0xad4328862710b6 0x6fc25f84c5043e) (w 0x7e443c81bb034e 0x64c462856e8507 0x2892222c0c3052a 0x23141a5802108b2)))) (q (q (q (w 0x104c0c9881f14be 0x30c05f84450532 0x6fc177842b015e 0x194431285f70a2e) (w 0xa0c0d384c110f2 0x123c22f402183f2 0xb0c462890f0532 0x1e40b18193009e)) (q (w 0x42c1268abd0046 0x216c3ff80210496 0x130432886270c52 0x6fc14181f910f2) (w 0x860d389b30376 0xd2e3ef8acf0fa5 0x104e36183750849 0x1f42222c3751015))) (q (q (w 0x111434484db08b2 0x117e1a584138826 0xb0c14981d903e2 0x216c3ff8a8d0532) (w 0x189c314889d0cc2 0x231413086250c56 0x1c408c447588a2 0x92c01184cb040e)) (q (w 0x6fc0108474893f 0xa0c0fc8879034e 0x19843ff845e8043 0x18943158629113a) (w 0x21e40ec841f08a2 0x7c4144808d0586 0x2314081824b049a 0x6bc01081bf034e)))))) (q (q (q (q (q (w 0x69c01080ed01de 0x2b244ee83f283f3 0x18943c081630c32 0xe4447e82c310f2) (w 0x1304144828d011a 0x231406e824b049a 0x40c0fc84bf0856 0x6ec0d381bf0042)) (q (w 0x1f4c02287d88043 0x10920fcc7290f56 0x2b9c36187df03ba 0x132c22a84570a3a) (w 0x1d401387ff05de 0x231413083970c52 0x1340dd881f0236 0x81c12082430216))) (q (q (w 0xaf41288293052a 0x69c0df826b10f2 0x1a9c1c340278042 0x77441486b90d86) (w 0x18ac33084450826 0xa0e22886290ffe 0x207c14181f90dc1 0x227430c860d10f2)) (q (w 0xdbc3ee41f98c4a 0x1f6c37e87250f82 0x2abc46386bf0fb2 0x24d416481f9098a) (w 0x98431287810c32 0x207c11980dd118a 0x9440df802710f2 0x1aea013c02104d6)))) (q (q (q (w 0x10bc38f878306de 0x88447686f9129e 0x7e614989b30806 0x125406488d31111) (w 0xbbc28b88090476 0x1e042fb89350982 0x231440f841f0c4a 0x12fc22881f901ba)) (q (w 0x9941348251004e 0x841358879057a 0x1dfa010c1a7037e 0x6ba013c2c513de) (w 0x51424f40c98022 0x216c126891704aa 0x45402682010c4e 0x93412582070046))) (q (q (w 0x1c41c8882f018e 0x9344178023022a 0x7e6063824b040e 0x12d20e8c0c703a1) (w 0x7e44d9890f0692 0x8c08a804d009e 0x92c10381d1105e 0x144a027c0c7049a)) (q (w 0x934100804f1576 0x132a027c0c70496 0x81c0b7886d00ea 0xa5414986a1009a) (w 0x46c026c82f018e 0x18dc36d416f8376 0xd24127828d00be 0x5bc07780ed03a2))))) (q (q (q (q (w 0x9941348251018e 0xaf4135803b0582 0x17c2608a4a80bf 0x6ec027803b04d6) (w 0x8601081bf034e 0x8044a5848b14b1 0xaa44348293035a 0x252c148404f8042)) (q (w 0xad452c81b50332 0xffc352405f8552 0x270c286416f8d6e 0x13c08180ef00be) (w 0x13e01089610376 0x22ac0c984b1120d 0x14b428383e505a2 0x12840b1816b0a4e))) (q (q (w 0xaa44308869043e 0x132a02fc03912c2 0x4640d7890f120a 0x1a5c2048345068e) (w 0x92c0da81ad0a86 0x3bc076850d049a 0xe403d805f0206 0xaa40dd8961009e)) (q (w 0x6c4250404f8042 0x1adc52686c280bf 0x12a437f41a78d6a 0x69a0d7c7b90f56) (w 0x2a0c35b86a507fe 0xdd453e41a7835e 0x248440a882315b2 0x37425581a7035f)))) (q (q (q (w 0x17c14882950806 0x9ac52c8879091e 0x2184027826904ca 0x290a027c0210552) (w 0x1ec19f41a78c66 0x1be42da8216837f 0x2542009c0130e32 0x1bf20fcc53f044e)) (q (w 0x22f43da423b93b2 0x7e211dc23b07fe 0x6fc25c801309be 0x6fc4fa81ed0376) (w 0x8416188790376 0x133c35741f9809e 0xc40d742618eee 0x12dc0b081ee8507))) (q (q (w 0x6ec16181f9085a 0x25120b0c04f0042 0x1abc0ee81f988b2 0xd263bb87730ef2) (w 0x6bc00980310202 0x186444e8044870f 0x2b0c31d86250c1a 0x1c343bc86d10eda)) (q (w 0x1dd43b587670ee6 0x8ea022c8790062 0x238c1b1883d091e 0x248449f88151586) (w 0x12e443c8233008a 0xabc1588387057e 0x84027887902c2 0xabc43c804f0026))))))) (q (q (q (q (q (q (w 0x58601081610562 0x12fc11dc2830691 0x11944674349896e 0x152c0cf849308c6) (w 0x85c0ee8a83128a 0x1dbc3bc86af0da2 0x1dd43bb87670e1a 0x4a1c3c1af0062)) (q (w 0x99415e838705ca 0xd240b0825104d2 0x4e43c804f0042 0x227427483890ed9) (w 0x1dcc41384270c4a 0x1dd43b587770d5e 0x2b0427883cf0506 0x4a40808a0511f6))) (q (q (w 0x3220b0c03904d6 0x12040e140c99192 0x13143b4806b06b2 0x18c431285af0bee) (w 0x1abc130882706ea 0xe414187750eee 0xb0c0ec8a05026a 0x58447480c90562)) (q (w 0x9ac44b81bb009e 0x2922130c0210026 0x98456e803104c6 0x32415882c303b2) (w 0x225c50288e9026a 0x13c009816104d6 0x2a8a064c1bb0042 0x26620b0c2af00f6)))) (q (q (q (w 0x108c31285f71276 0x130456082ef079e 0x6ec0b080c9097e 0x4c01c826b009e) (w 0x6b40cc40138042 0x13404f8652809f 0x46c2a082c3069a 0x31c13981bf14b2)) (q (w 0x136154886102c2 0x6ec01080130476 0x28449982f68193 0x8ee107800f013a) (w 0x2b411d81a9035d 0x1340b080c70192 0x2b60dd80210026 0xffc4a188411501))) (q (q (w 0xdfc33d82f51526 0x2a4451783cb0792 0x13406380ad079e 0x2b60dd80210026) (w 0x270c064cac50a19 0xd2411dc2a910c2 0x12fc0dd80c702c2 0x26ec0108013015a)) (q (w 0x58405684bf0476 0x6ec0108013018e 0x1eec2aa87b8815b 0x32211dc7b50d6e) (w 0x12e417282a910c2 0x32625b82a9056a 0x9861258a9912a5 0x9a415e85790b7d))))) (q (q (q (q (w 0x151a131c27304c2 0xabc551824b09be 0x12ec478826304ca 0x4c06380ad0192) (w 0x2b425c81bb0042 0x81c0e8821e815b 0x31c126824b0a1a 0x20bc2b682f68193)) (q (w 0x2c007809d0142 0x9ac12580c9041e 0x2b401c8161018e 0x4e00980210376) (w 0x122c28681030529 0x29644b081bf036a 0x2582010c1610552 0x17c0d8894b04d2))) (q (q (w 0x296443088690526 0x77435f40ad8552 0x1da0dfc17d136a 0x130419841d1884e) (w 0x10043774263921e 0x204446b42738eda 0xf6438c42f5881e 0x9941108aab0db6)) (q (w 0x12444ac434984a2 0xe5e0f3805c870f 0x934143810703ad 0x1740a08a050492) (w 0x4c1cb82c30252 0x27c4402428784d2 0x13cc2488427026a 0x1d343a28317862e)))) (q (q (q (w 0x1d2413d874b0e8e 0x103e122828e872f 0x103a13bc2770529 0x9dc0a38a5b0206) (w 0x181c030896684ef 0x213c039871d0e2a 0x73418a827700de 0x8cc02282c10992)) (q (w 0x9de43c88c511ce 0xa3c18ac2070231 0x6e4037810500e6 0x232c1a4440f830e) (w 0x114473434984a2 0x2a8c1618349081e 0x174143823304ee 0x11643c88c50026))) (q (q (w 0x11213bc2f514ad 0x116009805d098e 0x1ddc3b981f90d5d 0xf543b541f98062) (w 0x11217ac03103f2 0x116009805d0986 0xedc399898f1205 0xa6415282a70df2)) (q (w 0xdbc377434990f2 0x1dbc3b3870d0d5e 0x240c018877b0eee 0xc321a4c8790692) (w 0x1f6c38088e70922 0x21e41a487e30fbe 0x17426384c30532 0x11602282870026)))))) (q (q (q (q (q (w 0x13cc2b1825f0645 0xa8415187410e0a 0x29cc13d82bb04bf 0x1d3436686eb09e6) (w 0x12f43a58233097a 0x116009804510f2 0x922025c04b0ef1 0x7c43f9828792e2)) (q (w 0x124426b84e50cb6 0x1d1c22c84f3084e 0x9ec3a5874d0e8a 0x76416080130e92) (w 0xd264b583968647 0xc8c009827b0076 0x4c02e436f808a 0x1f4c0ee86bc872f))) (q (q (w 0x51c0378604876f 0xec103824d01f6 0x95207dc0c70352 0x92c12682010282) (w 0x103c12a41a988fe 0x99413482c1057a 0x203434680c70352 0x3ee1cb804501f6)) (q (w 0x86c41c838711d9 0x6a60f281e703b2 0x3ee1cb84c301f5 0x86e19180130691) (w 0x217c47688ff0351 0x7940f381bb042e 0x80c063825c8353 0x6a607d81a9008a)))) (q (q (q (w 0x6a4101c0c70495 0x1e720d4c0450436 0xc434582558992 0x1f7c3bc87db0d86) (w 0x86c0ec81a90fc6 0xc5c3b941a981f6 0x86e01887770eea 0x914050898d0899)) (q (w 0x894502820f026a 0x18f422c8203041f 0x80e14c821b0d36 0x9241cc813508c1) (w 0x109c0f881f71392 0x153c29a84970932 0x12543ec834b0eee 0x207410187290f12))) (q (q (w 0x1a6c34688bf0c7a 0xa6410d880d127e 0x18f4107828683ef 0x1dec21380310d36) (w 0x1f843ee87d711ae 0x117422d88488407 0x5e455481350896 0x121427d84f90672)) (q (w 0x206432685350a72 0x147c24884270d1a 0x1f543bc87db1276 0x1cb43c587c90fbe) (w 0xb0c14c820303ee 0x5e60d4804501f6 0x11e0ab80470b39 0x112c241848512b2))))) (q (q (q (q (w 0x8543f986490cc2 0x14542e3867d0d0a 0x1244213867f033e 0x1dcc10b84f308b2) (w 0x1dec3bb876f0eea 0x1ba44ab41578062 0x116428c87dd084e 0xf3c34d863d008a)) (q (w 0xdbc0dd815704ee 0x94407d826504d2 0x9dc3fc87fd02f2 0x3ec1b781bb02ae) (w 0x5e4134826504a2 0xce41cf85b0808b 0x1c0414f89a10a6a 0x1e2c396845d08b6))) (q (q (w 0x67c21384910f92 0x147c326893b0d1a 0x11241a8825482af 0x193424181571042) (w 0x147c24884271032 0x1f6c04582210062 0x1f8c3ef87d50ef2 0x5e41328269008a)) (q (w 0x130c460404581f6 0x11607d80450026 0xe5a045c0130e99 0x2302022c045098e) (w 0x9a408040fb8026 0x55e009874a8203 0x29ca0bcc3cf130d 0xaec27983df04be)))) (q (q (q (w 0x4c13d86eb0d9a 0x22e0ab808b0466 0x22a0abc269106d 0x1212022c045097a) (w 0x19242258483008e 0x197c27b867d0fe6 0x7c41ec85c70a3a 0x17c12881970d9a)) (q (w 0x49c0cf8991091e 0x197452c833f084e 0x218413a82b50e8e 0x1d2422c87410552) (w 0x2ab401040478e96 0x1cf413d8047085a 0x4c3a280450026 0x8416080c88043))) (q (q (w 0x9a45224047808a 0x10b402389611546 0x1141548021009a 0x11e25b82b48043) (w 0xaa416682e5148a 0x6e2010c0450042 0x2964056805f020a 0x21844b08aa304d2)) (q (w 0x40c123405f8552 0xcfc2018835095e 0x17c16081e503ce 0x8402282a910c2) (w 0x8425e80210986 0x254202fc0fb0043 0xbd43bc408b8e46 0x78c2b140ad8062))))))))) (q (q (q (q (q (q (q (q (w 0x1b4435781df03c2 0x1ddc3b7870d0ee6 0xc415d80ad0ef2 0x2b443c81ae815b) (w 0x8cc010805f0376 0x3260ec81f8815b 0x5941288ac30095 0x1de43b98459042e)) (q (w 0xc43bc80c9153a 0x17c0108157008a 0xa0c3bb404b835e 0x1b7a025c0210096) (w 0x116406383cb135a 0x1a6c31e83df079e 0xf7c36887f90062 0x17c05684c30096))) (q (q (w 0x101416740c98042 0xf7434888130cea 0x1b8c1bf837507b6 0x31c1e486c30e02) (w 0x22fc3e4878b079e 0x1de42138031127e 0x14c406487d50fb6 0x17c05684c30042)) (q (w 0x231a010c04b008a 0x39c1ff89cb1082 0x12c01087fc815b 0x8425e805e8043) (w 0xb7c19089388043 0x13d422a85690bd2 0x115c232846309ee 0xda44d188090482)))) (q (q (q (w 0x226439d8251032e 0x1c1439c87490e8e 0x67c0d8874b0e82 0x1974009848f12c2) (w 0x46c0268a59067e 0x131425f82b50552 0x131c07d8021008a 0x8601084b90042)) (q (w 0x2602022c1870941 0x11aa025c7250f0e 0x1c5a026c3fd12fe 0x102a02fc295055a) (w 0x62c38b40c987fe 0x81c08b405f80be 0x17ca07dc2950526 0x17c20d4c0ef01da))) (q (q (w 0x136a0d7c0ef01da 0x1bc41741df86f2 0x3b407785f483c7 0x3a61c480e883ef) (w 0x3ea0fcca750455 0xdcc35b40fb89fe 0x83e0c782968407 0x128210acaa90585)) (q (w 0x2a42f4421783d6 0x1244025421b81b6 0x600089b88097 0x148a115c0a701ad) (w 0x90606b80d9014e 0x42a123c1f51169 0x203203ac0c500ea 0x231c3de4255865e))))) (q (q (q (q (w 0x1eda12ec7dd0f3e 0x544210425f95b6 0x546197836b00d6 0x9de197813b0b55) (w 0x52141c6a90ae9 0xda43dc428780d6 0x2a4c49042bb8f22 0xb4447042f5865e)) (q (w 0xc8e2ab879c862f 0x215a1a4c5570441 0xcbc490434b8aae 0x1af409d86ac86a3) (w 0xde6193815086df 0x231c01f80690ac1 0x17dc30c835907de 0xc9c1b584210c4a))) (q (q (w 0x154c3cf4387865e 0xc9c1b487d8872f 0xe66197835d06b6 0xe7e1d283a91299) (w 0xf2e3e9813b0ec1 0x7fa1eac32f1149 0x7fe154861f1152 0x1d72202c32f1245)) (q (w 0x7b410b440f888e 0x25341cf82fc842f 0x104e197842285fb 0x209a20fc32f083d) (w 0xcbc1f94423865e 0xfc619783f087e7 0x10821f7c32f07dd 0xcbc20e4421865e)))) (q (q (q (w 0x106e197841a883b 0xef21ddc32f0775 0xcbc1dc43bd865e 0xfd619783f48773) (w 0xd6a1acc32f06b1 0xcbc1ae435b865e 0x1096197880686bb 0x1a6a216c32f0bad)) (q (w 0xcbc49f442f865e 0x111e1978824888b 0x25f2225c32f0a99 0xcbc46a4451865e) (w 0x117e197872a88b3 0x9ea230c32f12e5 0xcbc267427b865e 0x11961978a3688c7))) (q (q (w 0x245223ac32f1029 0xcbc4104481865e 0x1256197881a8927 0x204a24fc32f1391) (w 0xcbc1f444ab865e 0x128e19784a287d3 0x203a257c32f1181 0xcbc2be44b1865e)) (q (w 0x12d619789768967 0xf0a267c32f1115 0xcbc2c843c3865e 0x1036197840c89af) (w 0x2a02272c32f1461 0xcbc00944e9865e 0x13ce1978a848027 0x28a227bc32f0b0d)))))) (q (q (q (q (q (w 0xcbc1c844fb865e 0x13fe19789408723 0x77a010c32f0041 0xcbc2b541df865e) (w 0x136197804c8a2b 0x283a28bc32f0bb5 0x1884223432f865e 0x27f4239830e8a33)) (q (w 0xe4094847304e2 0x137609d84dc861f 0x23a2258c0e70961 0x147e33c8951044a) (w 0x2584154826f125d 0x9bc0c387188a47 0x1ebc4b0896d0a46 0x9bc43080448a6b))) (q (q (w 0x2584154896d0a46 0xf6c1ee85e8808b 0xc9c0be84a28a83 0x99c1ab85288a8f) (w 0x275c17d84548a9b 0x1fbc23b42fb88de 0x99c1ab808888ab 0x153e07789de86af)) (q (w 0xd622aac17d08b1 0x81c08a45618c16 0x15ae126824b028e 0x14a17dc14505f5) (w 0x1012029c3610982 0xd14198456d8712 0x15be06e88ba8663 0xfd22bac621118d)))) (q (q (q (w 0x7ec3344579871e 0x60a2bec5490276 0x24ac0d2801d011e 0x113c01f80770912) (w 0x119421382e70d3a 0x20642fe87890fa6 0xfd445f86130c9a 0xe241dc860f0c36)) (q (w 0x130c13d401d864e 0xee61c483bc811f 0x17a1faca070a49 0xe241f8446581de) (w 0x16462cc84448b0f 0x166608781130911 0x112a2cec2df14e1 0x246c49745ab8bfa))) (q (q (w 0x16d61fe841e8b63 0x280a2dfc32709ed 0xf3c48945c78452 0x176e13782c28baf) (w 0x1bd22f9c3ff0955 0xdd42ac842107fe 0x182e12a86248c0b 0x1e8435a85590c0a)) (q (w 0x28410646058852 0x18ee1ba84208c6f 0x1812328ca670cad 0xffc1f946538986) (w 0x56c31d86b48cbf 0x18ec2d084d88cd3 0x23d402145a186ea 0x13c4284815b0f5a))))) (q (q (q (q (w 0x10e36b86f50c3e 0x101c344862d0c75 0x79438c80430f5e 0x9d40ec81e710ba) (w 0x1bd43d481bb099a 0x195a021c6b506ea 0x139c1378719030e 0x189c42d89930f5a)) (q (w 0xb0c2ac84070c76 0x152a0adc01b0c0a 0x14d43d681ff09e2 0xb0c128815b0f5e) (w 0x1b5c37a87a9099a 0x18142ac80430d6a 0x18ea021c01b0eaa 0x17bc20386931076))) (q (q (w 0x19a20adc2a90f5e 0x156402184471076 0x1282021c6530dea 0x187c113865d09ce) (w 0x56c35a4535830e 0xaa43d785510dea 0x194c3d4801b0086 0x4b4284861e8037)) (q (w 0xaac498853e8087 0xaae00d891882b7 0x152e04489fb08d9 0x1ac26b84b90f4d) (w 0x1eac3aa81d90d6a 0x1546155873d0036 0x1ea44a3863d085d 0x123c42184828bdf)))) (q (q (q (w 0x1ea421384bb0f1e 0x112c32684b90f4e 0x10a400d87ab096e 0x154427146058556) (w 0x115c25d878f0c0a 0x1cf425c87a70bde 0x6c3d584b70eaa 0xd622a8c2ab0852)) (q (w 0xd8c35a806b1086 0x1e3c22385ff0aa2 0x1eac25b84bb0f52 0xaac39e84290036) (w 0xe42ab87ac8557 0x6c3d585530f5e 0x198c148401b8556 0x101c28a42918526))) (q (q (w 0x7240df89c08557 0xe43b241bf838e 0xf5c0d584128a2b 0x154c20384aa8357) (w 0x17be073865e8aa3 0x1816304887d0835 0x182615082a30ac5 0x566321842702b1)) (q (w 0x100c47682290495 0x8a615381410f8e 0x6bc114814701f5 0x224c0104229828e) (w 0x8a6114895d0ca7 0x30c2f881af041d 0x8a41218229017e 0xf6400e87b8841f))))))) (q (q (q (q (q (q (w 0x1f6406386e10f56 0x132426384c30f36 0x8a43ef80af0376 0x83c3228228803b) (w 0x144c1178a9a8be3 0x9140a0828f00be 0x7410782290f8e 0x63c2638009035e)) (q (w 0x1dc3dc405f8be2 0x23b40b5852d079e 0x1f6421382950366 0x130c0eb81f10402) (w 0x131c3e9805f0492 0x31c0d7806f0f56 0x741078229015e 0x762f8818f0012))) (q (q (w 0x26a202fc8830f71 0x116203bc54f0326 0x96c36141b383f6 0x15c43d8420f8d46) (w 0x2e40d542298776 0x1e1a117c76d0da2 0xb2e16382cb0906 0x83222cc31908ed)) (q (w 0x64c52a448380f6 0x10961b484248a9f 0x1c9a2b8ca350f3d 0x1a6433c45f18cd6) (w 0x197e1eb84fe8c8b 0x75a331c3d70d45 0xee2334ca3f0f9e 0x30c18a43b985ce)))) (q (q (q (w 0x19e64ad87b6862b 0x1d1c3a281d10e7d 0x12f4322467b8e7a 0xe412182010a96) (w 0x1ee40e887d28a97 0x4c2ac87ab0fb2 0xf3c2a580af03e2 0x26bc00941d1818e)) (q (w 0xb0c1be89d28c8b 0x9423b816b12c2 0x19fe434864486fb 0x1c41be836100aa) (w 0xbfc294854b01de 0x132433d81d10a5a 0x2412181f1015e 0x11920e8c0c7062a))) (q (q (w 0x4fc44b864513ce 0xf3c2a583150486 0x1a04366413f83a2 0x132406381d1027e) (w 0x87c319413f898a 0xc5407782430402 0x41c33484ca83a3 0x9141218201040e)) (q (w 0x240e882fb0a96 0x4fc063811b062a 0x10ec1f2852a8237 0x46c16a843f05b6) (w 0x19e208dc0c70486 0x1e4209fc4ed0712 0x1720e8c9ed09e6 0x64c26188690cfe))))) (q (q (q (q (w 0xc54077854b0236 0x75c0b589108237 0x8043f5806f098e 0x63c2a582450486) (w 0x142c294406f862a 0x11cc3f541939166 0x29dc126424384da 0x804319826d0486)) (q (w 0x102c3dc42438236 0x9b63168420848b 0xbee1918039072d 0xbfe181830709a9) (w 0xc0e1eb80b90775 0x293c136c26d0d11 0xafc44a80430f3e 0x1e6c0ec81e703ca))) (q (q (w 0x8cc02243158f32 0x6c19d879086fb 0x233414c82c30076 0x293c210862710b6) (w 0x1da42a4831506fa 0x8cc17786d50062 0x131c1ea43158986 0x1b5418a879d04b6)) (q (w 0x17218ac4c9097a 0xae439d837d8976 0x14b4496892e87ab 0x1d2c01d82c313e6) (w 0xf3c1eb83df0852 0x1cdc15486cd0e86 0x260c148440b8062 0x18940d68427113a)))) (q (q (q (w 0x108c278892f0e8a 0x1d244548043098a 0x1cdc15487470072 0x85c19f44298062) (w 0x1ea10bc2a9125e 0x1d0c21482170976 0xec161840b0d56 0x85e01887370552)) (q (w 0x6c05c80c91159 0x13041ea840b042e 0xc5439d86cd0dd6 0x3262a482330572) (w 0xb42a188b700a5 0x93408581b5127a 0x46c28388910a1a 0x22c26088a9040e))) (q (q (w 0x13141358039136e 0x1cdc2a480210552 0x12a437542078062 0x81c39d421781ba) (w 0x32439a873b06fa 0xc562a48012840f 0x2a5c462826d0ec9 0x2a2c027876110d2)) (q (w 0x9b63af82c303b2 0x12441e98a970bad 0x1d94462876102da 0xa6450a82a9061e) (w 0x1d3c2a4820504da 0x1d7c00786ad0062 0x96654b825882db 0xa6450a830f0ec2)))))) (q (q (q (q (q (w 0xdf637684070d5a 0xdf4147804f0585 0x1d3c0b6884b0eca 0x5b63af800f0062) (w 0x5b21bec2bd0885 0xc43a7837d0982 0x9b4027864682db 0xc43a785490586)) (q (w 0xaac3b2426d801e 0x130413682990552 0x15240b6876307be 0x1d4c1be86ed0d9e) (w 0xc5406480310e9e 0x964356416d840e 0x53212cc6ed080e 0xaa43b282590976))) (q (q (w 0x1d3c260875f0532 0x120c14942598062 0xdf412c82c30976 0x1d4c0b680310e9e) (w 0x5b60648207062a 0x116c199838b0ea9 0x19841f884db06fe 0x18ac19683250c32)) (q (w 0x7741e98a390c4a 0x13143b0875d152e 0x1524260875f0976 0x5c35687090eb2) (w 0x40c3ab86ed07fe 0x1d4c0b680dd1422 0xc410383150e9e 0x32453d40178192)))) (q (q (q (w 0x132400b40c9802e 0x7544e7871482db 0x28ec0dc41d580e6 0x93c14682010512) (w 0x42c0768715028e 0x1da43ca856b03aa 0x5b406480170062 0x5b43b4801710e2)) (q (w 0xafc07d41b98062 0x1da40c780ef03ae 0x2fc38a886b0062 0x6ec06481b90186) (w 0x63c50e816d002e 0x30c05f871501de 0x3240b687690372 0x100a00bc031002e))) (q (q (w 0x934125847f0282 0x2ad40b2808c8193 0x28045158141044e 0x9ac288824d0496) (w 0x131c4af408d8042 0x84135812d02ca 0x1b5432f86f281f7 0x14243cf80c70f1e)) (q (w 0x5c0a08a9b112a 0x3ec046802104d6 0xc64263847681f7 0x28fc2a682270a4e) (w 0x264135889703ce 0x3ec10a802114ba 0x1324046802104d6 0x3ee009827a811b))))) (q (q (q (q (w 0x1564046c017011a 0x6e6134859a82db 0x208c1b0831d0961 0x41c01283110f72) (w 0x2fc37f877711d6 0x7c444d806c804b 0x141c21380250496 0x27544da829909e2)) (q (w 0x20ac13d82c311f6 0x50c0b1814502ce 0x13043ec81b90282 0x5c0b6879b0eee) (w 0x232012c2690466 0x2344498025135e 0x1b6449808c804b 0x1eaa05fc4c902c1))) (q (q (w 0x7c41c4824b018e 0x186c07382851286 0x7042d386ff108a 0x26dc13d81d9136a) (w 0x28141588165026a 0x13043dc80bf11da 0x1e6c4d7877704d6 0x1b4012808d002e)) (q (w 0x2692012c08d0ab2 0x59444a806d8a12 0x12ec012408d84d6 0x41e5288020817f) (w 0x4a0a2c5570d85 0x5c13d80bf05f6 0x9601284bd004a 0x99415a84bf0115)))) (q (q (q (w 0x23205fca9d0402 0x13242ac802109ce 0x94154801d0986 0x58600b80fb011b) (w 0x8c39088df00a5 0x2b340a781b5043e 0x46c126850d02c6 0x15643cd84c50116)) (q (w 0x584449826b136e 0x8e01282a9011a 0x8c4d7801701f5 0x72c081828e8117) (w 0x51c23c82a51546 0x32412182490282 0x9ac44b808b08fe 0x8e0128023020e))) (q (q (w 0x22e52e811b0499 0x21cc15a408d84d6 0x1a6423c82a5096e 0x225c04682790052) (w 0x8c012802984d6 0x21cc260819c8193 0xa4c250805104ca 0xb344308403032e)) (q (w 0xbec08382a911e2 0x3240108023004a 0x960968a648047 0x42a028c6350331) (w 0x81c13d40c9812e 0x53e2a984fa81f7 0x18ea0b0c2b90bc5 0x154c2da416d8ab2)))))))) (q (q (q (q (q (q (w 0x6e643f8016833b 0x1320e5c0310b95 0x15ec00b404d8aa6 0x8063fd801683ab) (w 0xe7a0efc55903bd 0xc42a3420785a6 0x90e05083c8842b 0x1da125c55309fd)) (q (w 0xab43284077801e 0x60018000849f 0x14d2001c6990a3d 0x102c13d42598322) (w 0x9a615c827684cb 0x5ea04cc0990485 0x156428b417b84ce 0x93e096824e8487))) (q (q (w 0xa000c0050001 0x13c447b400384d6 0x99e2ab8020800b 0x17e430d85ef0e01) (w 0x155c27b86c284db 0xd3c13688b9064e 0x1f6c3dd83270aae 0x1de425e874b096e)) (q (w 0xb92010c0230042 0x11c110426d8552 0x8415482cd04da 0x99c3298107097a) (w 0x76438988848043 0x41e2b083f2808f 0x69e1548861034d 0x4a4010826b00b1)))) (q (q (q (w 0x8864ba802080b3 0x28f455a800d0491 0x36010826b0a22 0x1ac360424982ae) (w 0x99e011801d04f6 0x130c0ab806d11d9 0x8c035827b02ca 0x1b04133802104d6)) (q (w 0x59412442678a92 0x1b02124c02104d6 0xeec30985fd144e 0x2bc06387ab05ce) (w 0x98a136c3cf0046 0xf9400782d1032a 0x132c13682611466 0x59c283853b13aa))) (q (q (w 0xd3c11088fb0286 0x92413d826b0046 0x26dc08087d30a92 0x1564010800d00b2) (w 0x261410a87b88203 0xbbc0ec88e9097e 0x40409382b10586 0x8c1a7824904f6)) (q (w 0x1524010826b0a22 0x15643bb82670a62 0xc9c17781068203 0x26143dc882301ce) (w 0x404094817b097e 0x842888023069e 0x15643bb82670a62 0x10741e688e48203))))) (q (q (q (q (w 0x46c1fb809f05be 0x2acc431872106b6 0x2fc0d3821f036a 0x71c2d685ff1076) (w 0x4d413d81d902c6 0x404045801d12c2 0x9ac011834f04ce 0x26bc2ac85490042)) (q (w 0x4062ac86fe803b 0x131c0bd401d803a 0x3208dc0210252 0x8450f89b7054a) (w 0x50e00984ae824f 0x841358961003a 0x2584158800d106e 0x8413589b7153a))) (q (q (w 0x59408d800c82cf 0x59c02c802104d6 0x119202cc01d0286 0x22c0b18511147a) (w 0x164010816704d6 0x46c00987068237 0x246c50b801d0296 0x144451e81cf017e)) (q (w 0x84135808b02c6 0x46e02c82a902ce 0x132c487854f0661 0x340da87210236) (w 0x58c0e780bf1236 0x59c02c808b0552 0x144451e8023069e 0x172006c02104d6)))) (q (q (q (w 0x3400e80598026 0x153422c8526817f 0x9ac4af8157044e 0x297405f84c7001a) (w 0x452046c021011a 0x9ac0068513123e 0x2340a38021098e 0x3841f840bf817e)) (q (w 0x186422f8565071e 0x1d9c357876d0bee 0x165c31286ef0e1a 0xbbc25584210062) (w 0x8c1a782330026 0x231405f803d003a 0xc42a8403d801a 0x1bec3eb8773102e))) (q (q (w 0x2b7a01ec00d007a 0x45623a8a790aa2 0x49a08dcacb0a25 0x1bc0a0828f057e) (w 0x22c0068871031e 0x2fc077802104d6 0xf404588fb0236 0xf6006802104d6)) (q (w 0xf4046814900b1 0x82006c01d001a 0x1b1200ec00d0052 0x12e4001402980d6) (w 0x8400689b70376 0xf625b800c8007 0x1c0a02cc5530025 0xc243de83ed1286)))))) (q (q (q (q (q (w 0x21427b835b0032 0x16b430d857f0bfe 0x1b1454f81c70b4e 0x1cc43e6877b0052) (w 0x76400980590a92 0xe41a781350006 0x8c00e800d0042 0x17fc51387ae8007)) (q (w 0x1f5c36285ad018e 0xb0c1ab8029008e 0x8c2668aa9140a 0x1f743bd826b049a) (w 0x84006803900b2 0xe001801d007a 0x7400184bd095d 0x2b541a84003801a))) (q (q (w 0x4fc444400d88ea 0x1ef2009c591117e 0xbec2a9801985d6 0x642b8401d935e) (w 0x156a010c79f0fc2 0x182c2744023803e 0x11e12d8424807b 0x8641c040598f76)) (q (w 0xd8416f844c80df 0x58409d806109a6 0x1e6a045c36304d2 0xc00d408d9432) (w 0x46e1b48776817f 0xd62083c06b020d 0x236432c4127864e 0x4fe45f884510f6)))) (q (q (q (w 0x16420a0c09b0729 0x50e1c4856d1316 0x4f6176813d089d 0xe244f688810901) (w 0x2a841ff8202828f 0x60a0a4c35108ea 0x39407081a1037a 0x231c2438689003e)) (q (w 0x18643248661105a 0x272c312862b0bee 0x1ac436082ef0922 0x52e1938407069e) (w 0xf7c40c85b702b1 0xd941b3835307b6 0x1af425583510896 0x1ac40a584cd0972))) (q (q (w 0x101c2a982750d72 0x1fc41ae41578d46 0xf3c1eb85ff0d6a 0x1abc0ab8351088e) (w 0x154c1f785ef06fe 0x14643518327080e 0x17dc09341578aa6 0x272c05686250296)) (q (w 0x101c1a786c105de 0x55c25e861c8297 0x1dca0a5c14b0006 0xbc20abc775084e) (w 0x7c01f8389071e 0x49c3f388c707de 0xfe19385f70c32 0x11120acc36b08e9))))) (q (q (q (q (w 0x154c4c240138026 0x13c423541638aae 0x18942fb87e682cf 0x30e061810a82f7) (w 0x11742f48503023d 0x54c257418388b6 0x2a427c85d482a7 0xfb4070892907b6)) (q (w 0xdac22f82e30822 0xfa41ad84bf0eba 0x1d6438486cf0dda 0xd3c15c815100d6) (w 0x189430c85f70c4e 0x5c30e836b0842 0xc2988549118a 0x16c24b85b882a3))) (q (q (w 0x146c28089270c7e 0x14da0c7c54904b6 0x18fc1cd825700de 0x1d2c4df83350bd2) (w 0xf1c05783cf031e 0xdfc2b285670216 0x38403082df05c6 0x20b41f780dd01ca)) (q (w 0x1d1c19388c7024e 0x18ac22f805d096e 0x18642fb86310b0a 0x1d0c313885b0c4a) (w 0x1bac38287390e82 0x1ffc0a887350d9a 0x18741b584210c52 0xc2a488c5002e)))) (q (q (w 0x12e40a6405d8a62 0x20b401f8307124a 0x198431285f70e8e 0x108438287390c56) (w 0x231400b861d06d6 0x1743a285310a92 0x12fc0a880030036 0x54400d805d0e8a)) (w 0x1cd4366833b0006 0x231430e836b02a2 0x17600180170a62 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,183),(2,139102986395765),(3,14794586003383372562438),(6,1135020364385681470),(8,1026919682631073931),(9,70730646526254242930868274),(10,80273610948624),(11,639039),(12,1135035757279961163),(13,14362787926),(14,1135035762783297611),(16,100954604177827252956790798),(17,117570655692437422308712458),(18,1139513522277163178),(19,1540348726412509251),(20,1134975281120272399),(21,118761685926023),(24,516155),(28,16980582641),(29,14429921343),(30,9150666037728794869822),(31,68623565752791449333130867214169686050),(33,9335174029561348718773),(34,9335174000420800823471),(35,4464621029225755238425),(36,124824321182498850242396171),(37,579393721486876025016562384936),(38,563013731203350588),(39,1053939631262097546),(40,70728875868538639284846730),(41,8154397743114857177230),(43,19940691831599649017217128282678812719),(44,74957570244187912134909977),(45,16616688715103144019930474951534026758),(46,95665900970047),(47,72539681661929811490684954),(54,1139547611030438069),(58,118211392782471),(59,1058448728984338571),(61,131953543487662),(63,386607293668238145668766643469147292467217),(68,1121530463808970936),(69,487334531986583714675317283691045404925994),(70,8855473096552094556231),(71,15771090990),(73,111838108835818465202454612),(75,103366643605651),(76,118761685672083),(79,14832787611),(81,1139544862318100657),(86,4169446095851568455709),(91,134702792351920),(95,1753174),(97,100615649869959),(100,846779544618819726),(101,117659959222411),(104,139104060121269),(116,13651072556336153288754),(117,163425615864559321056148537350),(120,891425031574052344718489354278),(124,136905573728361),(125,11677581358),(128,16107184156),(131,227808473242741080244338507793),(138,1135024762432127038),(139,94018043199622),(140,98416089710726),(141,1080966170586767418),(143,14905419600110310195234),(144,92918531571846),(145,95117554827398),(146,99515601338502),(147,12322906976431257542670),(153,194620672491619),(158,13208332681419566800903),(159,1032518465439075042392178876442),(160,14363025559),(161,465521976776258918286050910270),(162,16644055056),(163,27808651554922486080708630),(164,113258288316478),(165,4612167953620597448720),(166,1080963977804906559),(167,193522435817501),(169,102266796621887),(170,82209907568657337390530567),(171,1053968769124950074),(172,576509136117153809),(173,1139540460647653546),(176,11142297321521979711530),(177,128651518410858),(178,139100570378413),(179,1711502556964544572),(182,193521630543889),(183,761872),(184,80273610948701),(188,118207567044691),(189,1589814654229102662),(191,2170465435547780508135207559380998),(193,4549901937576752113299368082287969705744760866),(194,10994736881380318609451),(201,136903359135890),(203,139100771729578),(204,1053937981860438154),(205,13355924648408021327914),(206,193522435842136),(209,247606446115881703097323814922),(211,1139513522142937256),(212,102814740168732),(213,4722776358269860651030),(215,1080966725309087856),(217,576493191587774490),(219,9335151511563212128460),(220,396355254343573518),(223,747788327911460493904329359374),(229,32340979549720044529565710),(232,12618608887587232473110),(234,34154847912501202261254158),(239,508963938403745840),(241,968374536943911051),(249,2028404386284037923462673126735878),(251,1116995522328051832),(252,8486470661086043586694),(255,76473708774696121416507574),(256,3800425643785501270038),(259,1035949424760234190),(260,851282596369686674),(261,102266796671155),(262,100067639189650),(263,136343267500048),(267,52593992053775169502044206),(269,555387347823282905212107462991795080863752),(270,1002755310541218761608228102150),(276,26599578080275080573018134),(277,84628054252211733247762454),(279,6862765304006381617207),(285,13577920662914648981551),(288,25577393810344079191474197003519500690074068238353),(289,62128313196606),(290,72540272047814361834250262),(291,16616688722534109170631126697411428358),(293,68725382823965),(295,9335169496821374828717),(298,27717009470),(300,626470203840141374007291535531),(302,104581381609634144050708506),(303,114856808354456190638047292),(306,1139510772960534574),(313,102262970753082),(317,11677450286),(318,1414163272303001642),(319,1414163272303001626),(320,5132066196407472442726687203328169),(321,9187577558973267247304),(322,1414162721943142426),(323,5387070839944347246607),(328,8633923006042299809964),(334,960671695881713977011655163933),(347,1139543212648267963),(349,131955220496465),(357,199027308986435),(359,14794739153262386675778),(375,16107814993),(377,136903627759817),(378,1116963082506813502),(379,7600864798369482096774),(381,132504976629838),(382,8486497688185728516296),(383,13577380161132188737607),(385,1540278906014588953),(390,4612172455569883889693),(391,16712081577),(395,1810633),(401,136353267327054),(407,4722780864069048614986),(408,121509860958346),(411,1540278906819895321),(412,1630361895557636173),(413,3394610784962773180441),(414,307042076882487431396084695084),(415,76473708756678421285077169),(416,972895730300936330),(417,8633913996085943459883),(420,1116991675178483841),(421,9150639005139001679915),(424,70374918914110),(426,1396148323836420134),(428,1504246261309063182),(429,1504246261309030414),(431,118210855911559),(439,1035927973007777808),(441,113255738122257),(443,139104597409979),(444,38689574245281106233778193),(451,21269818378194717900985311825171283985),(456,1585405623944200320),(459,138552290582606),(460,100954161428869262558674958),(464,127243722573444371188432916),(470,118211392749703),(475,1080990361251618863),(476,12618036867212570648598),(477,1540279456911376406),(478,1540278906820018198),(481,4722645732437975711782),(485,8855473083357954695207),(488,139104597401773),(489,1585329197415915537),(499,16644776150),(500,827014676003959742973000204302),(503,1558296054712647754),(504,1558296054712647706),(506,75264635318065312367788238),(514,4722780864068645797914),(518,576493741612023834),(519,8486321986767700803623),(520,7017961338679986557122570189225990),(521,193522637144144),(522,12322888959833657188366),(525,1585337443753328720),(526,193520221225040),(527,193522637176920),(528,193522637176912),(529,193521630511121),(533,1884387),(534,28992077886),(535,28186771518),(536,29922832695026112912244742),(540,4169378540207890579470),(546,27918336062),(547,28723642430),(549,28455206974),(552,827042477460455760500823244872),(553,117661569327182),(554,8855486620552029077654),(559,12322888955985366491143),(560,100953275899619970961244239),(561,508966137426739217),(564,13282196222757367775272),(566,1121528813870317752),(568,1135044011470029001),(570,70374650413118),(571,1080992019110232232),(573,1035926881885814886),(576,12765561280206010277917),(585,4612194984016132833342),(586,4722848424659320815654),(591,576524530555174974),(592,1026919682631098536),(593,198094285300995605387404460046),(597,70374918848574),(599,12483674158),(601,4722848401019082522671),(602,576510785451679773),(615,68725651472446),(619,4722830383871055749134),(622,31131869222130632009891854),(624,9187564017384770920625),(626,1585403422101733468),(627,136901815558313),(628,12987624852554333028444),(635,1504245711217238030),(642,13724936103172250435636),(645,16443400338),(647,1135041810701648007),(650,1121528810581229622),(657,9335174000420800823466),(670,76473745668182069678473425),(672,15052993573043099418649),(674,3394597274164025352214),(679,129205234262155),(680,68724845953053),(682,4722848400468722704410),(685,14351864145614343323654),(686,2941243),(687,14499438098204019736582),(689,14315123789751604543522),(690,14942159955973048975366),(691,15089733908562725388294),(692,15089887040847405711394),(694,4722780864068981342234),(695,9529679895),(697,3547451),(698,15827788350986566361114),(699,14499591230488700059682),(700,1558295503815524371),(702,2616718072093635375570738139750442),(703,3514641),(704,3547409),(705,3449113),(706,3547417),(707,1558296054712688666),(708,3416349),(709,3514653),(710,3547421),(711,14647165183078376472610),(713,127243722429311588778786836),(714,219906553856046),(716,199018785882147),(718,127558852329543),(720,911230263721060714496808845329),(721,3350827),(722,3383599),(725,22482518078),(727,3547439),(728,68915708536078775707115688),(729,18136064262251954405949466),(733,6936818046562150334610),(735,12322906976431189925902),(738,3547447),(739,136904768463029),(740,8633923006042031358099),(745,1693419988129865753),(748,3187043),(749,136901815607472),(750,3187015),(751,2028448957264014187361744988487686),(752,508966138500841551),(754,14942313105852063088706),(755,508963938672173104),(756,15052993570294320398402),(757,1035908187906162790),(758,247614002861602096447494873094),(760,15533280033926355370034),(761,576510785451704349),(762,1116972981198831736),(763,3383631),(766,3481935),(767,3514703),(769,3187027),(770,2596413379569055351506290824839247),(771,1053922586415644778),(772,117270416639030957860732957),(774,3383639),(776,819698566514991119),(778,3514711),(780,3383643),(782,100067235586064),(783,9335151511563211866284),(784,3514715),(785,117571393638779157615820806),(791,11585118278274758623261),(795,116010692018355),(796,113809789468811),(798,3449191),(799,3122240455364105195389349438561857214248787978),(800,132503702012077),(804,3383659),(805,2973999),(806,3481963),(810,262474119589653374185372729350),(811,846779546699481258),(812,13651113082135461191735),(814,76473708756678421285077164),(816,3481969),(817,5973401616),(819,6863008549519725232191),(821,3449203),(828,13651644520636460253234),(833,8633918497494601515146),(836,13577366650333239574576),(839,9335174029561080512725),(840,112443752373287389384835154),(842,193521630511183),(847,38689426666823268199686206),(852,16711983320),(869,14228807835),(901,819735405792378934),(903,837749804301860922),(904,76473708756678421285118124),(906,927821796849270862),(912,139104060407995),(921,1135006073687965820),(960,874061839212780170770870108223),(977,1103507265045233832),(978,14315123807345938333762),(984,1396148323836420118),(1012,1504264403250921542),(1014,138555177099433),(1018,2548015),(1019,2941231),(1022,136355548889177),(1023,3449209),(1024,968389380350853254),(1025,1657386792527921231),(1035,131956831207505),(1036,3481959),(1041,16107044957),(1046,12322906976431257542726),(1048,139104596893867),(1049,13023977845517972111420),(1052,1053941280395296874),(1053,3514721),(1055,3449143),(1058,3416379),(1059,1134987379708313724),(1062,3481903),(1064,3383607),(1065,16980418780),(1066,3449175),(1068,4722762847470978908182),(1069,3416445),(1072,16980418748),(1074,139100771729562),(1075,1585335795895197713),(1076,139100771664026),(1079,102814740168794),(1080,102816082477195),(1082,2580791),(1083,18136064257745605194104854),(1084,16644751449),(1085,1414163272303042586),(1091,136351656714294),(1095,136354877939814),(1097,16644964481),(1099,16711983288),(1102,3383667),(1104,1035927975893524519),(1105,8486430115490425069607),(1107,4612231004565203771417),(1108,9335151511563211866289),(1110,100067235807295),(1111,153521491862228812826698629134),(1113,14564352146),(1114,2028404384168011861222355525255174),(1116,1117005965338992655),(1117,10335928343),(1121,134702389682322),(1122,2064477),(1123,12765628834750780792858),(1133,112443752373287389384572978),(1134,136355885293748),(1137,3416427),(1138,131955757547609),(1142,1080962878159519856),(1143,139104597213372),(1144,16980517037),(1147,139104597278907),(1148,14020088508102268911676),(1152,118211594215559),(1156,85837127803408787347546131),(1157,118210788769938),(1158,153521189446297461233054695446),(1159,129758144315562),(1163,102815948423322),(1166,10334953487),(1172,2028466290842674116885172300431366),(1175,846779546498138282),(1176,134702725243050),(1178,4722780864069048614938),(1179,1117010919316668566),(1180,4722762843622621134918),(1185,1558295504352665629),(1187,13208350699117684908079),(1190,8486475169637500305608),(1200,139100771778736),(1202,1139547610761617589),(1204,231453774987314),(1206,1139547607473193129),(1207,1040450275608510671),(1212,1026942225639629000),(1213,203426093613138),(1216,2535581007851665260734022372622370),(1225,14020088512500718198876),(1229,118761684885575),(1230,14228807831),(1231,118761685942470),(1233,508966138500808783),(1234,1139544862251368629),(1235,103916064104594),(1237,842273197286178962),(1239,16913399937),(1240,70729097265498520244568235),(1242,8855491099955487432747),(1246,102260823253050),(1247,1121521666105204940),(1250,1139547609687875765),(1251,76473598062703729834377396),(1253,193521630543951),(1254,1080977165501472815),(1256,1612416766616059942),(1257,138554908508349),(1261,819750795531894807),(1265,3039575),(1266,84628054112583101765001223),(1270,1540281106246066198),(1273,1139547609419415733),(1275,12348530737),(1279,102816485294234),(1285,3357703783266551832602),(1286,960675626661731354803788120098),(1289,842273197621723275),(1291,103366643761299),(1293,15975159617400802197518),(1296,98416425255046),(1297,136353266999374),(1299,12322888959833657434129),(1302,118207634554970),(1303,136351924822074),(1308,3357667750071486357530),(1309,1026919682966675591),(1312,1121514518809747640),(1315,102266795933759),(1316,128657222615129),(1320,16913465473),(1321,56826413423925238221193362),(1324,1139547061005811892),(1328,1116992769119412278),(1329,102816753819818),(1332,9335151508261589835914),(1333,102266326270010),(1335,118209245298823),(1340,138552827412569),(1343,102266326351930),(1345,4169450597800854544401),(1347,127557711626329),(1351,1080977172481056822),(1352,16643727388),(1353,16643735641),(1354,1612347497450889254),(1359,138552290541649),(1363,91282754745850888697798694),(1371,9298212957725321977899),(1375,1040450275608486038),(1377,12483010618),(1380,1080994214576505000),(1388,16106790940),(1390,117660227149882),(1391,14362026012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514689 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be1eb80b90a89 0xd6a0a8c4c300b9 0x1814535418f8b3a 0x2b7425e877706d2) (w 0x152401d801b07fa 0x5443ba800300ba 0xf4a0cac0170062 0xb0c0a582991066)) (q (w 0x15240f286ef04e6 0x12440ca805d002e 0x68601881510eea 0xc33382b309cd) (w 0x6f62e382c2836b 0x52c332883b07a5 0xda40de81d90d12 0x1bbc0a88775002e))) (q (q (w 0x1740ca81a1036a 0xc413980310a62 0x68602e803114fe 0x1ddc24882730bc1) (w 0x5c0d08457097a 0xc40a8877500ba 0x1bbc517830c8343 0x68401882c30532)) (q (w 0xc40a887750922 0x20ec13983d28343 0x1abc1b686890cca 0x5443ba81a103b2) (w 0x17453f80170062 0x86a0cac1950062 0x150412b803508ce 0x10cc2cf85a30b1e)))) (q (q (q (w 0x2c405485de8343 0x21406c80db00ca 0x10cc000803508ce 0x754058821c810b) (w 0x400b804b0482 0x6d624e811f0936 0xca407280650091 0x35c058856500b6)) (q (w 0x21408f81b50152 0x160431284330002 0x20e410881a1030a 0x1afc36f81e703ca) (w 0x1d7c39287870dfa 0x18c42c2849b02a2 0x6ec26c849d0bce 0x1984344803100ba))) (q (q (w 0x152446284210c56 0xd3c26682ef03b2 0x1262988003002e 0x4cc1c1845b0095) (w 0x149c27884eb09da 0x96c2b187db0bb2 0x10cc160823504ae 0x189444e85e708ae)) (q (w 0x1c943af84d9093a 0x1a2441c82110dbe 0x2314210862b0cc2 0x133417781d90a92) (w 0x14c40018017069e 0x1740f3815103ca 0x4ce29687da81af 0x35c02483cf07be))))) (q (q (q (q (w 0x18ac33086890dbe 0xb042f3842108ae 0x23140a8854903b2 0x5c1a784cd05de) (w 0xec09940498a62 0x35e1e78a4907be 0x3ac0ae82a10345 0x14e400f80410122)) (q (w 0x1664165848709b2 0x20b409388c707de 0x1864324866110b6 0x189431586270bee) (w 0x1740dd85490062 0x133417788c502a2 0xc9c2198531069e 0x272c020c491002e))) (q (q (w 0x14c4462801701d7 0x115c07580d68267 0x14c44628151002e 0x231424885e081af) (w 0x14a2075c531002e 0x12c42d82a102ce 0x78401d86270fb6 0xf7c1ed83dd0bc2)) (q (w 0x1afc52483d30bce 0x54400b80eb0dfa 0x35c1e78531118a 0x108402080ea8097) (w 0x23140a885490dbe 0x5c1a784cd05de 0x2d44f240418a62 0x39401140d78ab6)))) (q (q (q (w 0x24e421c832f0122 0x8e00b85491472 0xc1c1cc80690c45 0x10cc266839b0bd2) (w 0x38407980d68123 0xc7c19480911416 0x5742b185690046 0x118c29982a30542)) (q (w 0x13341778549061a 0x1040258017069e 0x1e1c392875f0866 0x18942fb86310b0a) (w 0x1bf41e9862710b6 0x23140a881330d7e 0x552011c5310006 0xc2c23440338066))) (q (q (w 0x13406d81830a02 0x158c3048253014e 0x156c2b285670c86 0x2602026c4330abe) (w 0xa8406a83850616 0x242405280b107e2 0x1d7c020804b01c2 0x16342c287870e4a)) (q (w 0xf4c31286190c62 0x54409986bf0dfa 0x8c2988003118a 0xca40728a388123) (w 0x24402640a5802e 0x1e1c392875f0096 0xcc24d849d0b0a 0x18c42c0802309a2)))))) (q (q (q (q (q (w 0x10435f88c507a6 0x54409986fd014a 0x5c1a784cd05de 0x212026c0030a62) (w 0x126c268804d04ae 0x18c42c085850046 0x1e1c37e86bf07a6 0x544099875f0e4a)) (q (w 0xd3c26682ef118a 0x12c2988003002e 0x29c03f40238082 0x2c42ad85630c12) (w 0x1f42000c0010c7e 0x24242ad845f098e 0x94c2b182c30532 0x16342fb800104a2))) (q (q (w 0x127424d81e10b0a 0x2942f386310c4a 0x1bf435f83d31346 0x1d7c39287870f82) (w 0x104025802301d6 0xd3c26682ef0092 0x23140a8805d002e 0x1f62000c5310006)) (q (w 0x12f402e4023897a 0x22ec129822a8083 0x182418684990ac6 0x3842ad80410f8a) (w 0x231c030801f01ba 0x294011882d024e 0x23140a8805d002e 0x18c42c280010a62)))) (q (q (q (w 0x67431286190bee 0x5c0a586be8093 0x1043b0404b82a2 0x12c1b580010092) (w 0xfba020c003002e 0x126193882d1336 0xf3c1eb801b0046 0x189430c85f7002e)) (q (w 0x13600185490842 0x5c025836b0082 0x1740a888c50002 0x66c39240418a62) (w 0x1e1a03fc10f0226 0x104042c2c5105a 0x18942fb864900fe 0x1524025836b0842))) (q (q (w 0x14c44628151002e 0x1a941c386fc8083 0x36203fc6e70de2 0x1c2ca88bb04ae) (w 0x18400f80dd01c2 0x5c4168127118e 0xd40dd8023023a 0x1614018807f014a)) (q (w 0x189430c85f70c62 0x231400b836b0842 0x18942fb80850a92 0x1041b58421009a) (w 0x1524018807f0096 0x23140a8805d002e 0x1b82003c0010a62 0x402e8007097a))))) (q (q (q (q (w 0x1e1b485508003 0x8e37280010db1 0x1e9201ac5ab1059 0x106a020c3f907f6) (w 0xe4370404b82f6 0x1362ab85590dc6 0x168202ec5530dca 0x1b6203fc65b0c4a)) (q (w 0x5b431286190b0e 0x187a042c0dd0d46 0x2460f482a90986 0x24406ac1cd1261) (w 0x1c42048c1e7034e 0x11432b8191097a 0xaa400180910586 0x1140c38024808b))) (q (q (w 0x15643b040458006 0x1341eb841c8123 0x24411c85c31076 0x205a06bc4ab0006) (w 0x17206bc0d709ba 0x4c04880d70172 0x3ec08584c500c2 0xbdc001834f002e)) (q (w 0x16ec0f8800b012e 0x62c0b9801b10ca 0x9441fb84f111e2 0x1c8415481ad0586) (w 0x940c688310362 0x1cd2009c0450006 0x1ab43a9875706f2 0xcec04240d78ebe)))) (q (q (q (w 0x35c255814d115a 0x1ee2042c2ef0036 0x24402685590676 0x11400d82ef010a) (w 0x4c1fb818d11e2 0xc01281b10e42 0x15641eb805e810b 0x1854181405f809a)) (q (w 0x50c22386d90eae 0xd1c02982df00be 0xd3c00b81050812 0x6c00980dd010a) (w 0xebc1fb84f111e2 0x940d888310e42 0x2aa009c2a90006 0x8c2012c3b1012a))) (q (q (w 0xea4297405384de 0x23bc4b6816902d6 0x94029805f834e 0x17a012c2a90526) (w 0x2b244b040538552 0x9402981290446 0x14b2012c03906ee 0x5ac1d7831707ca)) (q (w 0x14240d3896d02d2 0x960098045004a 0x9ea029c5590f71 0xc39f8265042e) (w 0x4c245829080bf 0x27144978721008a 0x2161548003004a 0x230c007848b0331))))))) (q (q (q (q (q (q (w 0x1c844e2892f010a 0xaa4001802511ee 0x24c2012c013008a 0x23dc39089c70916) (w 0x122c30f40858006 0xaa411680d114c6 0x1ec4b040958026 0x24ba04ac045012a)) (q (w 0x130432e40ab82e6 0x9404a80130552 0x1b8405c8760812b 0x254177847481a3) (w 0x256012889310f2 0x3663a282b90eb9 0x3641008a2713b5 0xda4312861d0bee))) (q (q (w 0x25400b814d0d2a 0x21e402280030036 0x276c1004095804a 0x18740dc836b00d6) (w 0xc00b80d905ce 0x3ac026847481d7 0xc00d802510f2 0x12ec36a404d808a)) (q (w 0x1a8c026836b01e7 0x12ec3a9404d812a 0x11d4001836b01f7 0x13405c88870d5a) (w 0x9443c809501d6 0x13600180450036 0x17f411e8a27041d 0xeec30b86130b8a)))) (q (q (q (w 0x1e72089c13b05ce 0x1208ec25b0976 0x1e7420f851b07ee 0x20ec33e84bb0646) (w 0x47411e85c310a2 0x3ac13d813b0226 0x6c0128879012a 0x1602680450006)) (q (w 0x1af425d81590f2d 0x2540758005111e 0xc00d802510f2 0x44c0794005808a) (w 0x9ec00286dd009a 0x9443c809501d6 0x1602280030036 0x3ec173836b10b1))) (q (q (w 0x14443875d0d5a 0x6c43c8095009a 0x187a002c003004a 0x136148865d044e) (w 0x1bb444383ff06a1 0x9453080170eae 0xe8204ac0030036 0xed449480a909ea)) (q (w 0x6ac17482e10166 0x1c2400d875707fe 0x1d8c20986290eb2 0x104c31285f706b6) (w 0x104c31285f709ee 0x2984376888706d6 0x1ac36780250036 0x25402280030e6a))))) (q (q (q (q (w 0x1204ac0030d5a 0xf643dd40a98972 0xeec1de83890db2 0x108c0b7841e8167) (w 0x20ec20f882301d7 0x17c15c844681e7 0x91202fc2a90526 0xbd2068c0d11046)) (q (w 0x39432a40fb915a 0x2f405d86c90d8e 0x9c19b893509de 0x6c07d838913da) (w 0x174c3dd402790f2 0x13c427683890db2 0x183401383f711ee 0x1422080eb0c4a))) (q (q (w 0x114009804d08fa 0x3cc33786870552 0x21e444980d1012a 0xc00d80a9004a) (w 0x6c079805f03e2 0x21e404a8003008a 0x1605480251126 0x69c148828d02b5)) (q (w 0xaa40f684b709be 0xe42ac89b48027 0x58a012c4af0696 0x10c49740278ab2) (w 0x154c55b404d8552 0x5fa012c1bb004a 0x4dc09c81fd03ea 0x17e2a4823d0472)))) (q (q (q (w 0x224a04ac5530e65 0x13600189af009a 0x1f5a05dc02502e6 0x154c3c640bd8aa6) (w 0x154c3e640d18072 0x190c109857681cb 0x109c11f815f01e2 0x12e43eb813b128e)) (q (w 0x5dc087854900be 0x39428884cd004e 0x2f202fc0bb0072 0x3ce09d80f18972) (w 0x25207dc5530d89 0x154c28a410f854a 0x4a089c003110e 0x21a40dd80bb03d6))) (q (q (w 0x4e012817314a2 0xaa4009865712c1 0x940b9800314a2 0xa2432b82c28027) (w 0x245c04a411d8006 0x5cc187811d13fe 0x2ec0098039004a 0x43e153810e823b)) (q (w 0x184c2e2881900bd 0x3443de89ed0c2e 0x29e4089805d0172 0x2ec00980390766) (w 0x247411f405f8aa6 0x7ac27080948227 0x4c01c811d0582 0x7408341338176)))))) (q (q (q (q (q (w 0x211c1d68397153e 0x374076810301de 0x17c00d80fb051e 0x5cc3de88c50006) (w 0x4c01c8553004a 0x7b4099405f8176 0x43a083c0bb023a 0xe4012811d861e)) (q (w 0x17a009c0130176 0x251a009c013020e 0x1d92012c1610fee 0x9202fc0030aa6) (w 0x22405e805f01f2 0x294404a826f044e 0x2260f581ed03b2 0x106445d80dd01f9))) (q (q (w 0x16c040808700c2 0x2d406780cd04ae 0x1f2439687010162 0x155c02e820f0f16) (w 0x162441f857f046e 0x7042d385a90b5a 0xe444381d90a92 0x223a02dc2110006)) (q (w 0x21e09d80818972 0xe444381f100b6 0xc00980270112 0x9c04480390692) (w 0x16e0f681eb0026 0x16c04385491219 0x9c0448039110e 0x7640f880130006)))) (q (q (q (w 0x21e21f87a280b7 0x13a044c05b135d 0x24bc461804f801e 0x2d600188a90086) (w 0x224c05a807b0415 0x22402d81bb0006 0x93c2e4820c80b7 0xe411180030416)) (q (w 0x22602d82c30376 0x25c41885210791 0x18dc0028523034e 0x224c138820b041a) (w 0xb0c11180030112 0x12ec4d7408980b6 0x22407d806b072e 0x3cc2a488ae812f))) (q (q (w 0x9444d7805f012e 0x16c0f880130586 0xaa4105405b8112 0x25e11280030113) (w 0x1dea05ac5570ef1 0x2244d740bb8aa6 0x72a044c2250006 0x9f443a85490226)) (q (w 0xc10480bb013a 0x47402f829903e2 0x17c25c80bd0276 0x9c044809714a2) (w 0x294202dc01300b6 0x12ec1cb4089861e 0x3ec0fd81cb00d6 0x17c09d8299004e))))) (q (q (q (q (w 0x3c4044810f0176 0x122425d801c8113 0x238c0138427003b 0x12e405e81610b4e) (w 0x294413782c303b2 0x25e009805f0112 0x18c0588111048d 0x74013406380ce)) (q (w 0x8dc0ed8062803b 0x17140b081c9047a 0x17400e864f0b5e 0xb0c07d80d104a2) (w 0x67c0f5813b084e 0xc3c25c8095017a 0x39401380130a92 0x25c0448a5100be))) (q (q (w 0x2a542ae827c803b 0xaa4148405f83f6 0xac4157834880c7 0x25647882908113) (w 0x296204bc4bb05f5 0x51205dc1290072 0x7ec0e580bd80d6 0x223c00188870276)) (q (w 0xaa405a82990972 0xe404b80270176 0x192c24240bb803a 0x152409d84270392) (w 0x123c05e8081019f 0x9c04b80130176 0xc00e8039110e 0x4c067888e8103)))) (q (q (q (w 0xe40018887004e 0x2d205dc4b9003a 0x14fc27882910afa 0x6ec25c888f084e) (w 0xc443802700b6 0x123c0f5801303b2 0x22404b80bd0176 0x33e00e80390102)) (q (w 0x23c429f80b70691 0x123c06780390112 0xe404080bd0176 0x224a00ec097003a) (w 0x206161801d04e2 0x7cc14280f504f9 0x242041c32b0106 0x128a044c00306aa))) (q (q (w 0x1314177879b0106 0x22409b81390796 0x16b4422883f0afe 0x15240e285a70b52) (w 0x24401382510026 0x1e243e282c30006 0x23b40cf86c10dfe 0x7444980430102)) (q (w 0xdc27e87a48107 0xa6c05380db0b26 0x156c2b3811f0a82 0x160c19583210aca) (w 0x38c14d8430806f 0x238c142827d0912 0x13dc30085f90ae6 0x152411c80b1006e)))))))) (q (q (q (q (q (q (q (w 0x1ca402e80030122 0x22d201bc7890f8a 0x9f419580978536 0x2c42fd85cd06b2) (w 0x2442a48239006e 0x1f14394805d0006 0x37c04b40378f12 0xd64142827d0656)) (q (w 0x17042de85fd108a 0xbbc4e681fb006e 0x4c09c83cb098a 0xc048802704a2) (w 0x1e243e287290586 0x10c04088ed033e 0x7436081db1126 0x6fc3fa8088806f))) (q (q (w 0x1bfc3bb8083006e 0x7412885490ab2 0x40c1e440378586 0x20c42a18521013e) (w 0x65c43282910362 0xb0c4498037000a 0xde00e805b0376 0x1dda040c9b1032d)) (q (w 0x39c02940838ab2 0x7ec14281010113 0x7400180910106 0x7640e285a7108a) (w 0xdc04080130a92 0x26ba01bc1bb00b6 0xde01b8097803a 0x273204fc55911d9)))) (q (q (q (w 0x131423782ef031e 0x21342fe81c5076e 0x72c2e781350276 0x20c04f81fb04fa) (w 0xc2a480270122 0xaa414c801d0026 0xdc04b82af0562 0x25e00e8892806f)) (q (w 0x40c1d64037806e 0x1ddc0028865035e 0x1e6c26287d300ae 0x1f143c486c100d6) (w 0x16c16182510a22 0xc0488027006e 0x7404b89af0ab2 0x115c2f885cc80af))) (q (q (w 0x20c0fd805f04fa 0x15c14c82a9057a 0xc1e580910026 0x13143e98027084e) (w 0x26bc360806b0f36 0x156400e8037012e 0x1ddc154808080af 0xd8429e84f10afa)) (q (w 0x113c18e848f05be 0x238c31e8489090a 0x942d385a908ae 0x109c02b81d90382) (w 0x1e6c26283cb0fa6 0x15643e386c100d6 0x25c0138091135e 0xc2a4803700c2))))) (q (q (q (q (w 0x7402d80130376 0x762ac87d28027 0x27a012c5590f35 0x12dc009403784de) (w 0x148418b82fc80af 0xac41e882c30a86 0x4c4d784bf0982 0x9c401b405b80ae)) (q (w 0x162c1ff80fe806f 0x16cc13f80cd0ba2 0x7ec08080e710ee 0x258416180830532) (w 0x4ec029805b006e 0x4c4d784bf003a 0x17400180570122 0xb0c29d852880b7))) (q (q (w 0x129c2528037137e 0x26bc009805b087a 0x5ac04f405b80ae 0x26fc02fc9f30a5a) (w 0x10f425384a5006e 0x25e02b89af0026 0x17e01b805f135d 0x7042d6883b0839)) (q (w 0xfdc4bc848d02e6 0xf8c17782bf0a86 0xdc44b805f079e 0x4ec00989af0a92) (w 0x76400180570122 0xb04520405f812e 0xd1400782dd0a16 0x150c283890f0662)))) (q (q (q (w 0x4bc15883d1035a 0x16c04b842b00be 0x26bc26084bf003a 0xa0202dc0570026) (w 0x40202fc897137e 0x196433786210902 0x150c1fb80530712 0xac41e884a709e2)) (q (w 0xc00d80130122 0x26bc02d80050106 0x2a1c0a3401380ae 0x2a1c4f6409787ee) (w 0x2e404b813f0c1e 0x7bc02e80e702d6 0x6c04881bb0202 0x16c00280830006))) (q (q (w 0x15c0098037135e 0x17443108942812f 0x6c048838910f6 0x40407382990006) (w 0x4c01b80970586 0x26bc02d80050106 0x224a009c05700a6 0x224a009c01300ae)) (q (w 0x1524009827b097a 0x9ec0c3804c80a7 0x92026c5490026 0x6c0eb810508c2) (w 0xd5405780b9026a 0x19b42e285fd0f62 0x17400180910ce2 0x1524009827b0992)))))) (q (q (q (q (q (w 0x109c263801c80af 0x13c4290805709d6 0x1324177816504a2 0x1524009827b03ca) (w 0xc01c809103f6 0x6c1f088ee80b7 0x15c2e287b10172 0x59412880910ce2)) (q (w 0x1324177800300ba 0x1524009827b03ca 0x23202bc0530072 0x2e4114808d8ab2) (w 0x14fc25689bf0036 0xe40018091098e 0x594128812f00a6 0xf3c2a4801304f6))) (q (q (w 0x4c13d84c900ba 0x23422440978a92 0x2e43d885c11032 0x13bc1bf83c70036) (w 0x7423b84270626 0x25c2928457098e 0x2440fd805b00ae 0x5941288083004e)) (q (w 0x139c01c84c900ba 0x4c13d80530006 0x15bc14240578a92 0x19c42e285730f62) (w 0x74278842709d6 0x7ec2638a6903a6 0x94402b81730312 0x1524009827b02ca)))) (q (q (q (w 0x20c01380030122 0x27a02bc0530072 0x9ec27380570086 0x14c01c85490026) (w 0x1b4026809e8087 0x4c13d84e70086 0x10e02980390a92 0x10a026c9bf13e5)) (q (w 0x1524009827b0986 0x1524009808e8087 0x19dc129850480af 0xb8c05785e50f62) (w 0x132416f8025079a 0x149c19a84570892 0x2064288853100be 0xb241bf883f0b9e))) (q (q (w 0x174277839b086e 0x173433584eb09e2 0x131c00e842703f6 0xa6402b887b004e) (w 0xdc2a4801304f6 0xac40298039013e 0x9201bc043055e 0x60424484c90656)) (q (w 0x94c46d86730ab6 0x2e443b87b1021a 0xdc00d813d071a 0x19ac27782c900ba) (w 0x173440c864d107e 0x14c4001887b0b9e 0x109c0fd85110532 0x4c13d84c7003a))))) (q (q (q (q (w 0x14c01c80270a92 0x40404480570086 0x24200ec0530072 0x7400188870072) (w 0x7401c8082803b 0x7405a80430552 0x12f44d780430552 0x4e2a4801304f6)) (q (w 0x7600186110ea5 0x2c4d380730185 0x285c2fa4025852a 0x20043d64027804a) (w 0x17d40508a2101d2 0x10bc33587d5004a 0x1f6c3dd801303e2 0x43dd40258986))) (q (q (w 0x9c01282a90fc6 0x2cc4f180e8804b 0x1eb405782e70f76 0x1e7450981e310e2) (w 0x1f6c0f887d50992 0x131c14b80250986 0x9e03981f6804b 0x9601381d30049)) (q (w 0xc452381950ef5 0xde0098446804f 0x10e3b4806b0d5d 0x13c10640538552) (w 0x14c027c081125e 0x16c202bc1bb0006 0xf3c121405b8006 0x1b0402388b90a5a)))) (q (q (q (w 0xae403586a30d7a 0x1760f6816b097e 0x1fc2d280ab0381 0x17445186b30f36) (w 0xc25f805b03da 0xb0400e82b903b2 0x218402180570026 0xa1c38a401d80a6)) (q (w 0xdbc03588a28087 0x14252804c80a7 0x9bc098806d12ca 0x15e4e8852c809b) (w 0x11b42f680530f2e 0xf741eb863d06e2 0x10bc2a883cf07b6 0x1b543c980170496))) (q (q (w 0x1e7c00986b300ce 0xe413780030de6 0x14c02b86bc80b7 0xf3c31e835308da) (w 0x1a94125842f0aa2 0x16c03580290c3a 0xe413780030376 0xa60dd807b0026)) (q (w 0x4c00b8a230291 0x1a8c1ef814880af 0x6ec02b806b0c3a 0xa400180131172) (w 0x15e00984128053 0x147202dc013083d 0x4c26c405d8026 0x19e009842080bf))))))) (q (q (q (q (q (q (w 0x24e2040c01306a1 0x4c12a40838026 0x236009842c8113 0x1112047c013085d) (w 0x4c22540918026 0x27e009869e812f 0x1252050c01308e9 0x4c24f40a78026)) (q (w 0x2c600984aa8157 0x12d2059c0130965 0x4c1e140b58026 0x2ee00984d6816f) (w 0x139205ec0130819 0x4c27440c38026 0x33e0098390819b 0x1012068c01305e9))) (q (q (w 0x4c2b640db8026 0x3a600981b281cb 0x6aa078c013045d 0x4c17f40f38026) (w 0x3e6009811481eb 0xf2006c0130019 0x4c045403d8026 0x3ee00985548117)) (q (w 0x17ca07ec01302b1 0x4c01a40ff8026 0x12e009804a806b 0x35a03fc01300fd) (w 0x4c07540d78026 0xd0445989008027 0x260058009005a 0x2c2016c00b0325)))) (q (q (q (w 0x231401680eb8076 0xb626484bd05de 0x28ec0d3818703ad 0xaa4026886109ce) (w 0x2425e8073009b 0x354161402d805a 0xf84290850f13a6 0x1cc25e8009009a)) (q (w 0xb0422a852681ab 0x40626384bd03ce 0x75c14580eb0585 0x231406280d50202) (w 0x1cc25e8009009a 0xbbc016802b14de 0xba015c4c9097a 0x24dc1f583bf0636))) (q (q (w 0x1e040008018805b 0x2c400b80cf0096 0x7fc1e688c505be 0xf3c01683ab0746) (w 0x1ee2016c00305de 0x1d5c36c87b500b2 0x334312861907e2 0x231428581fe805f)) (q (w 0x2c00b802f0097 0xc01683c906fe 0x1324004802b098e 0x31406e84bd0986) (w 0x2c2017ca6f00e6 0xb41e4802f0096 0x1cc062800b0006 0x12f417780090986))))) (q (q (q (q (w 0x2192004c02b0992 0x21a4154886104b2 0x43b2402b897a 0x229c010402d8eae) (w 0x211a012c061004a 0x284c0608a2d0002 0x18942fb80250216 0xf40168023019e)) (q (w 0x2426482ef118a 0xac25e84c30006 0xbe1fe80b0804b 0x1a2201ec8c50161) (w 0x43dc825f13ee 0x95c1298a0c8097 0xcd43d2863f01ea 0xf3c4df83830ab6))) (q (q (w 0x20b41f780e11176 0x18403480650092 0x1e343de801904ba 0x1b143f087030042) (w 0x5c02587310f9a 0xec44b8023005a 0x18642fb86310b0a 0x216c31586610c4a)) (q (w 0xc01e80670c4e 0x9417788c50986 0x1f72010c4bd0056 0xf401087b70002) (w 0x12f401582ef0986 0x15d401b40218992 0x24ba012c0010802 0x4941548003022e)))) (q (q (q (w 0x6a406e8025108e 0x1c54261860710de 0x3b400480ef0992 0x13dc36240098042) (w 0x1cfa00cc79f0032 0x863a6827b0002 0x20a015cac30101 0x1dd43bb832706d2)) (q (w 0x1da2024c031002e 0x3ea025c7770486 0x39c072404d83f6 0xea418b83ea80b3) (w 0x12fc20781c280cb 0x35c0ef835b02e6 0x74497876105de 0x2584154803903b2))) (q (q (w 0x2594004803b0e6a 0xd3c3ad89bf069a 0x16bc018874f002e 0x16c31285f70c62) (w 0x1d3c00283cf07ee 0x143a7401d8062 0x2a0c35640678062 0x1c8401c848f0ec2)) (q (w 0x7403380090e6a 0xb4018874f079e 0xadc03d88dc803b 0xb41f488f712c2) (w 0x15c31285f70eae 0xec356836b00d6 0xc43a783cf0e6a 0x1940048017069e)))))) (q (q (q (q (q (w 0xc43a7801d07ce 0x19656180b0803b 0x1dca033c0e10af1 0xb2034c031008a) (w 0xffc02c40738572 0x16636386d90da2 0xb0a041cadd0095 0x216c04840cd8446)) (q (w 0x43d940d591f2 0x102442940018e66 0x1f0a06bc2d905b6 0x1aa43e584c11326) (w 0x2044e583cf0f2a 0x4bc09580d70e66 0x22434686250262 0x4ac06b873307fa))) (q (q (w 0x1f1c3d98131025e 0x4ac06b800081c3 0x60708131025e 0x1ac27181d90175) (w 0xb6416a86bb06f6 0xc3ad843d0876 0x4bc09584b908f6 0xd3c25e87430262)) (q (w 0x12ec00040bb8002 0x502000c0bb0f2a 0x14434140bb878a 0x7ec4b440519356) (w 0x17ac3878427011e 0x50206bc70b0c0e 0xffc0b640c7818e 0x1d8435687570dda)))) (q (q (q (w 0x23141f780d081c3 0x188425d81b70506 0xe9c1d284c5006e 0x5c4ce82d305ae) (w 0xf0418e837f069e 0xf2068c4c10282 0x13040db834f002e 0xe9416b850b0976)) (q (w 0x35a01ec09b0726 0xd84084807100a2 0x1314260803d06c6 0x31c1bf834f002e) (w 0x31406880bb0992 0x29a01ec09b072a 0x17ac30380518276 0x14c50d40718e16))) (q (q (w 0x42029c0b7011a 0x44df40118002 0x600084a08137 0x2cc2ad829b0539) (w 0x1340fd80e301be 0x2afa05dc1370272 0x1ba01ec96f007a 0x1e3436986f1080e)) (q (w 0xb2400480450efe 0x1ce415c805080df 0x1e1425b8787097a 0x1fa2063c2c50972) (w 0xb1c16280970bfa 0x34606387890572 0x13043c280510f0d 0xb14068877d098a))))) (q (q (q (q (w 0x1bc028c7390572 0x1be01b80310ece 0x1df2028c4c900a1 0xb1c16280510fd2) (w 0x1bc2ff80c70f12 0x144001875080a3 0x314060884680a3 0x1dcc023877680df)) (q (w 0x5c3a786d10ef2 0xffc15d40c78062 0x82068c0810142 0xec054802180e6) (w 0x1ce00184bd02a6 0x2a636682b90d9d 0x35e00184bd0041 0x12dc05180870129))) (q (q (w 0x190406b82a912c2 0xc25e815300e6 0x7b44b08020810f 0x12f40a98073010e) (w 0xc1c01f40738006 0x12fc024805d0eea 0x31c517825b008e 0xbbc386874f0ef2)) (q (w 0x1ffc31286d1069e 0x291c4de89cb0c52 0xc0398777002e 0x1a201fc0510062) (w 0xcd426387a505c6 0xe0c2ad83c70136 0xfbc03382df06fe 0x49c193882d003e)))) (q (q (q (w 0x186401f84c30eea 0x2944e586250bee 0x291c37782ef137a 0x1ddc386876f004e) (w 0x5c1a7803102a6 0x7e02880730006 0x2401d804f12c1 0xaa4039800300da)) (q (w 0x2c17b4027803e 0x104406e8865041a 0x10cc22d82b90e0a 0x18642f38033003a) (w 0x14240ec82fd0b02 0x187418b86310c4a 0x153c4e588ef12c2 0x3641fb82070076))) (q (q (w 0x12fc04280a9115a 0xd3c15480270986 0x5c1b48003003e 0x9e0048020803b) (w 0x532019c009003d 0x9c0398033003a 0x24ba00ec003003e 0x1ec52c833f0916)) (q (w 0xaa4039803b12c2 0xc00f8027003a 0x3c200ec01f0012 0x1cc00b834f05de) (w 0xc4002874f0036 0x1ed200fc01d0006 0xf5c0798201098e 0x8401680230172))))))))) (q (q (q (q (q (q (q (w 0x7400d801f05de 0x1cc0018017069e 0x341b58662802f 0xda00ec01701f2) (w 0x5c046401f802e 0x8e00b80888043 0x282013c3d700ad 0xc1401a402d802e)) (q (w 0x14400b84170082 0xce00b85508063 0x20201ac0170121 0x5c072403b802e) (w 0x106411805a807f 0xf2c1aa823f01a6 0x7ec370827b098a 0x2342e280890c4a))) (q (q (w 0xc26480170ec2 0x1264728040808f 0x250a027c0890c4a 0x1ee4024804102f2) (w 0x239406840498dfe 0x18840244057802e 0x5c04480370c4a 0x11c37f80570182)) (q (w 0x3c0058078806f 0x2406080ed0216 0x1a0a023c0370eee 0x1041e784c10132) (w 0x3c0448625008e 0xdc3bb800901da 0xde00b804f002e 0x712023c017038d)))) (q (q (q (w 0x5c0e44049802e 0x15e00b808e809f 0xb3a02ec017012d 0x1443d2406780a2) (w 0x1b600b809e80d3 0x124a039c01704f5 0x5c053407b802e 0x21600b80aa8103)) (q (w 0xcf2043c0170161 0x5c267408980a2 0x23e00b80b6811b 0x36a048c017154d) (w 0x5c0064097802e 0x26600b80fc801b 0x3fa003c017000d 0x5c038409b802e))) (q (q (w 0x14e00b805280e3 0xaa041c0170105 0x5c025402b802e 0xbe00b802e8097) (w 0x16204fc01701a9 0x5c0324059802e 0x14602880ba80cb 0x25200bc01701a1)) (q (w 0x20435e40958552 0x2f2040c6bf06de 0x1bb43a78765053e 0x131c03940a18686) (w 0x29609d83b68147 0x242a053c4bd00e5 0x26c3db40a985f2 0x1e641b486fd0157))))) (q (q (q (q (w 0x2c626484bd0fb2 0x12ec3ec88670d7d 0x22205bc0230c4a 0x23c02f877502ea) (w 0x77403f83db07ba 0x1afc1ba842302da 0x1f6436f80b70fba 0x1cc3e8813b0976)) (q (w 0x196c312875f0162 0x1edc00184c50046 0x2ac1b586be80ff 0x1fe03f87990dfa) (w 0x1d4c3ab806d0eb9 0x2e442a81d080db 0x20b2036c06d00ae 0x10d440140ab9336))) (q (q (w 0x132403940b18866 0x2e608d8768816f 0x11c205dc68f133d 0xdfc4bd40bd87c6) (w 0x1f5a063c94d0506 0x4ec1b783cb10ce 0x1dec433877681a3 0x12a069c76d0d5e)) (q (w 0x1ec34840d5945e 0xfd4292837f08ae 0x2ac049407b8a22 0x19d403d84f1010a) (w 0xc0403480670c06 0xf3c1ce8339018e 0x55c02580b91396 0x20ec2ff876f0eee)))) (q (q (q (w 0x238c02b866b003e 0x114201ac3b3006a 0x764029404b8bba 0xae517802a80cf) (w 0x162009c0130081 0x1ada020c0bf07ae 0x1ee2034c6c50c5e 0x1a41ba87e10c5e)) (q (w 0x15cc56c80d303f6 0x7c01080871076 0x28bc2114069918a 0x2da03dc7770d5e) (w 0x2a4c54880e7009a 0x5b4357402b8056 0x2d2042c7771586 0x109c3da86fb102e))) (q (q (w 0xf414184f109d6 0x10402b866b05e6 0xf3c015808503f6 0x1fc00f883b0026) (w 0x2d454940138982 0x7c41d807b1522 0x11a015c2ef005a 0x1bec03581dd0276)) (q (w 0xf637986ff0d4a 0x17c02981a50111 0x196c36a89cd07ba 0xd6a020c39d0046) (w 0x267c02082df00d6 0xc261868f00e6 0x7c2ff853108fa 0x9c02c4041879e)))))) (q (q (q (q (q (w 0x208c0b78041017e 0xb441d802b097e 0x4c177801f010e 0x3dc059402b80d2) (w 0x2a4a020c073009a 0x2a4451187fd015a 0xac016807f01aa 0x1e42026c01305de)) (q (w 0xbbc3b486f3016a 0xd404140598026 0x20b416f80ba806b 0x17e1e786f715be) (w 0x13bc278837f07e9 0x9c2138679017e 0x17c05686d90f6a 0x20ec2ff803503f6))) (q (q (w 0xf3c02b866b003e 0xbbc0324035805a 0x9c1ee804a80bf 0x1bdc36383270062) (w 0x21c00f883b0bfe 0x1440484027805a 0x2b438d84c700e6 0xd4220805f004e)) (q (w 0x842d7807f0162 0xbbc01580230cb6 0x208c02c804d0026 0x1a400982ef010e) (w 0x3400e84528027 0x9e25b8012803b 0x262015c4bb0025 0xb63578769145e)))) (q (q (q (w 0x1a9454880990de5 0x7ec25e80408063 0x7c41d80c300fe 0x4c01c8031005a) (w 0xca016c02b004e 0x1abc377876906d6 0xdfc4a640318ef6 0x2b7c21380bd09de)) (q (w 0x21a019c3cf0df6 0x9f414f80f7153e 0x7ec010857301d2 0x1060be80a6806b) (w 0x340fd80350065 0x33c02080570cd6 0xb400f883b0062 0x9c03f80130056))) (q (q (w 0x3425c8012801b 0x4e0dd8078801b 0x132a013c1bb0331 0x6ec0f7402b8376) (w 0xc60dd8682805b 0x18a019c1bb0129 0x2403940358376 0x10602280728013)) (q (w 0x12dc2608a8f0169 0x1d3c3af87570006 0x11600680030dda 0xf7c3b080390ec5) (w 0xc05a803b06ea 0x1ab4376875707fe 0xc006874f0d9e 0x28405387608073))))) (q (q (q (q (w 0xa7c022847d013e 0x39c01c8765080e 0x343a786ed0eae 0x105436e400d8006) (w 0x1b7201cc6d50d46 0x11636a86d90772 0x32025c2050019 0x3bc006404d854a)) (q (w 0x166146800c80a3 0x3202fc0ed0019 0xaa40064063852a 0x1a6153800c80cb) (w 0x32035c18b0019 0x21a4006407390de 0x1ee529800c80f3 0x32041c1970019))) (q (q (w 0x6bc00640858352 0xc6018800c8113 0x32048c15b0019 0x324006407780ee) (w 0x2564d5800c8127 0x3204cc8650019 0xcc0064005800a 0xd601a800c8067)) (q (w 0x32004c0090019 0x1a3c365400d8082 0xffc46340418792 0x1cc0128714813f) (w 0x17c02880dd010a 0x1e3c04f86f4804b 0x1b204fc7a90f42 0x18401c406d87ae)))) (q (q (q (w 0x1b400f85ff0216 0xe6004801b016e 0x185401c80af0089 0x6c05b806d003e) (w 0xfc36c40398012 0x6c036800d118a 0x2405b803901ba 0x33410640098006)) (q (w 0x1a403d400d934e 0x2605180088073 0x9a022c0d11141 0x23c410684b7001e) (w 0x2692034c0790132 0xd60968035044e 0x12602e884d0091 0x122026c04d0bb5))) (q (q (w 0x137c048404980c2 0x27402c820d001a 0x45c04a40598066 0x24c0b9804880bb) (w 0x4b4013404980c6 0x9e0188095041a 0x30408540638016 0x1dc004801300ba)) (q (w 0x1bc0178a2c80ef 0xbe00480130216 0x22442380070e29 0x1e02f8051010a) (w 0x242a037c0c50759 0x2e00580c506be 0x1ee062805f0151 0x27c01f83d70db1))))))) (q (q (q (q (q (w 0x7c41d862100b6 0x1de001807680b7 0x7600d80050039 0x26203bc0770006) (w 0xd60018035041a 0x1fb4016804d0001 0x4b401c408580d6 0x13400840398006)) (q (w 0x1fb40428039005a 0x7c41d80ce805b 0xd4177802f005a 0xb625c80770012) (w 0xbe17788c5010d 0x2160048077006a 0x1e4006817300cd 0x3600180090066))) (q (q (w 0x10c00a85bf1459 0x76402640158e2a 0x5cc035800100a6 0xf3c04640018006) (w 0xa40c98019129a 0xe4008826f009a 0x7e400a88c50002 0x17fc03f80bd061e)) (q (w 0x1dc042800d003e 0x340678009005a 0xb400f883b010a 0x4c085400180ee) (w 0x24000800f0182 0x740058003003a 0x12dc03f40018006 0x20c3998007004a)))) (q (q (q (w 0x45c09081250246 0x402f80510232 0x1041e78016800f 0x20ec070803d018a) (w 0xc01085af003e 0x1c03d84b70012 0x26c11d400b8002 0xf400580230cb6)) (q (w 0x20ec25b82ef01c2 0x2401085af003e 0x1c001800100f6 0x2c25b802e8017) (w 0xc02c802a8017 0x20404b8372801b 0x242c1e482df06fe 0x9740468087079e))) (q (q (w 0x1884005800d118a 0x2403d80c5003e 0x402f80dd0006 0x1b436c4007800e) (w 0x12fc02d400b807e 0x1400d88c50016 0xc00080dd000e 0xd2003c4c10003)) (q (w 0x294070400b8976 0x12c0308069009e 0x5cc00580930092 0x403280790132) (w 0x842d7801f1076 0x1b02005c0030012 0x21c03e83b70116 0x5cc022804f011e))))) (q (q (q (q (w 0x25446280e100aa 0x16bc00f883b00ba 0x2402b863d0042 0x131400580010006) (w 0x360008075000e 0x3600684bb0001 0xedc04384d3128d 0xdc0708045008e)) (q (w 0x842d7801f1076 0x12ec46280570c7a 0x304007c10b00c2 0x1fc262800b001a) (w 0x40018009000e 0xdfc1e783c68017 0x1c404b803b05be 0x14406e807302e2))) (q (q (w 0x1c03784c500be 0x400180090016 0xc06586388017 0x1c0138008801b) (w 0x4005800d0006 0x4e26280008023 0x140188a21001d 0x1fc0088001001a)) (q (w 0xc00580070012 0x1c00680630026 0x2c00080030012 0x1b641eb814e8003) (w 0xfc31287bd0dee 0x406e88c50046 0xc00580050036 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h48 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h112 h119 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2514689 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1262,Z2339,Z3688⟩,⟨(R Z374 u16 16),(R Z1471 u61 61),Z2710,Z3860⟩,⟨(R Z697 u16 16),Z1799,Z2978,(R Z3959 u78 78)⟩,⟨Z1043,Z2065,Z3399,(R Z4083 u109 109)⟩⟩,⟨⟨(R u1 Z103 1),Z1311,(R u48 (R Z2459 u16 16) 48),Z3739⟩,⟨(R u65 Z452 65),Z1519,Z2778,Z3886⟩,⟨(R u82 Z901 82),Z1855,Z3113,Z4003⟩,⟨(R u18 Z1077 18),Z2140,Z3524,(R Z4114 u109 109)⟩⟩,⟨⟨(R u1 Z206 1),Z1369,Z2594,Z3792⟩,⟨(R u79 Z551 79),(R u96 (R u80 Z1649 80) 96),(R u127 (R u119 Z2846 119) 127),(R Z3914 u72 72)⟩,⟨Z948,Z1929,(R (R Z3226 u125 125) u128 128),Z4026⟩,⟨(R Z1151 u55 55),Z2200,Z3577,Z4143⟩⟩,⟨⟨Z300,(R Z1415 u32 32),Z2656,Z3829⟩,⟨Z625,Z1751,(R u119 Z2892 119),(R Z3936 u76 76)⟩,⟨(R u18 Z986 18),(R Z2006 u111 111),Z3321,Z4046⟩,⟨Z1201,Z2252,Z3633,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1282,(R (R (R Z2377 u78 78) u109 109) u112 112),Z3708⟩,⟨Z406,Z1479,(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨(R u79 Z761 79),(R u34 Z1803 34),Z3004,Z3983⟩,⟨Z1052,(R u57 Z2076 57),Z3452,Z4095⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1325 82),Z2511,Z3760⟩,⟨Z472,(R u96 Z1530 96),Z2789,(R Z3899 u72 72)⟩,⟨(R u82 Z907 82),Z1867,(R (R Z3120 u123 123) u128 128),Z4009⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3539,Z4119⟩⟩,⟨⟨Z218,(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨Z558,(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2852 119) 127),(R Z3920 u76 76)⟩,⟨Z961,(R u98 Z1943 98),(R u63 Z3236 63),Z4030⟩,⟨(R Z1155 u55 55),(R (R Z2219 u111 111) u123 123),Z3585,Z4149⟩⟩,⟨⟨Z307,(R u96 Z1425 96),Z2671,Z3835⟩,⟨Z638,Z1764,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3942 u78 78)⟩,⟨(R u82 Z1007 82),(R u48 Z2019 48),Z3328,Z4053⟩,⟨(R u96 Z1217 96),(R (R Z2274 u76 76) u112 112),Z3641,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1288,(R u63 Z2394 63),Z3719⟩,⟨(R u1 Z424 1),(R (R Z1495 u95 95) u125 125),Z2755,Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z3071,Z3991⟩,⟨Z1064,Z2086,Z3489,(R Z4104 u109 109)⟩⟩,⟨⟨Z141,Z1337,(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨Z515,(R u96 Z1541 96),Z2802,(R Z3904 u72 72)⟩,⟨(R u82 Z914 82),(R (R Z1900 u97 97) u109 109),Z3177,Z4015⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3546,(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1394,(R u119 Z2627 119),Z3810⟩,⟨Z574,(R u98 Z1735 98),Z2872,(R Z3924 u76 76)⟩,⟨Z967,Z1959,(R u63 Z3266 63),Z4036⟩,⟨(R u119 Z1168 119),(R u48 Z2224 48),Z3595,Z4153⟩⟩,⟨⟨(R u79 Z341 79),(R u96 Z1438 96),Z2690,Z3841⟩,⟨(R (R Z669 u78 78) u109 109),Z1770,Z2965,(R Z3947 u78 78)⟩,⟨Z1021,(R u48 Z2026 48),Z3337,Z4058⟩,⟨Z1235,(R Z2299 u61 61),Z3656,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1299 18),(R u48 Z2449 48),Z3733⟩,⟨(R u65 Z446 65),Z1500,Z2762,Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),(R Z3093 u59 59),Z3996⟩,⟨Z1072,(R u34 Z2122 34),Z3496,Z4109⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R Z1364 u59 59),(R u98 (R u82 Z2577 82) 98),Z3784⟩,⟨Z522,(R u63 Z1571 63),(R u127 (R u119 Z2837 119) 127),(R Z3910 u72 72)⟩,⟨Z934,(R u34 Z1910 34),(R Z3201 u61 61),Z4020⟩,⟨Z1126,(R Z2193 u59 59),Z3569,(R Z4129 u109 109)⟩⟩,⟨⟨Z249,Z1403,Z2652,Z3823⟩,⟨(R Z590 u16 16),(R u98 Z1740 98),(R Z2883 u55 55),(R (R Z3930 u76 76) u109 109)⟩,⟨(R u18 Z974 18),(R Z1982 u55 55),(R u63 (R u48 Z3272 48) 63),Z4042⟩,⟨Z1182,Z2233,Z3611,Z4158⟩⟩,⟨⟨(R Z349 u72 72),Z1450,Z2697,Z3849⟩,⟨Z691,Z1792,(R u57 Z2971 57),(R Z3954 u78 78)⟩,⟨Z1032,Z2043,Z3390,Z4063⟩,⟨Z1247,(R u48 Z2330 48),Z3682,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1264,(R u48 Z2342 48),Z3697⟩,⟨(R Z377 u16 16),(R Z1472 u61 61),(R (R Z2721 u55 55) u61 61),Z3861⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z1800 34),Z2984,(R Z3960 u78 78)⟩,⟨Z1044,(R u57 Z2070 57),Z3434,Z4088⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R u48 (R Z2460 u16 16) 48),Z3756⟩,⟨Z455,Z1520,Z2781,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z902 82),Z1856,Z3117,Z4006⟩,⟨(R u18 Z1081 18),(R u98 Z2145 98),Z3525,Z4116⟩⟩,⟨⟨(R u1 Z207 1),Z1370,Z2597,Z3794⟩,⟨(R u79 Z555 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u127 (R u119 Z2847 119) 127),(R Z3916 u72 72)⟩,⟨Z951,(R u98 Z1932 98),(R (R Z3227 u125 125) u128 128),Z4027⟩,⟨(R Z1152 u55 55),Z2205,Z3578,Z4144⟩⟩,⟨⟨Z303,(R Z1420 u32 32),Z2664,Z3830⟩,⟨Z626,Z1752,(R Z2911 u128 128),(R Z3938 u76 76)⟩,⟨(R u82 Z997 82),Z2011,Z3323,Z4048⟩,⟨(R Z1203 u32 32),Z2257,Z3635,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1283 u121 121),(R u63 (R u48 Z2385 48) 63),Z3710⟩,⟨(R u1 Z417 1),Z1481,(R u119 Z2730 119),Z3868⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1815 34),(R Z3013 u121 121),Z3984⟩,⟨Z1057,Z2077,Z3456,Z4099⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1328 82),(R (R Z2538 u97 97) u121 121),Z3761⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z1533,Z2794,(R Z3900 u72 72)⟩,⟨(R u82 Z909 82),Z1868,(R Z3121 u123 123),Z4010⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z3540,Z4120⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R Z562 u76 76),(R u34 (R u1 Z1669 1) 34),(R u119 Z2855 119),(R Z3921 u76 76)⟩,⟨Z963,(R u98 Z1944 98),(R u63 Z3246 63),Z4032⟩,⟨Z1156,(R (R Z2221 u111 111) u123 123),Z3591,Z4150⟩⟩,⟨⟨Z310,(R u96 Z1427 96),Z2673,Z3837⟩,⟨(R Z639 u15 15),Z1765,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3943 u78 78)⟩,⟨(R u82 Z1009 82),(R u48 Z2020 48),Z3331,Z4054⟩,⟨(R u96 Z1223 96),(R (R Z2275 u76 76) u112 112),Z3642,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1290 18),(R u63 Z2396 63),Z3721⟩,⟨(R u1 Z426 1),(R (R Z1496 u95 95) u125 125),Z2756,Z3878⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z3085,Z3993⟩,⟨Z1069,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3491,Z4106⟩⟩,⟨⟨Z146,Z1341,(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨Z516,(R Z1551 u78 78),Z2804,(R Z3906 u72 72)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1903 u97 97) u109 109),(R Z3198 u61 61),Z4016⟩,⟨(R u82 Z1113 82),Z2170,Z3553,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1397,(R u119 Z2639 119),Z3813⟩,⟨Z575,(R u98 Z1736 98),Z2878,(R Z3926 u76 76)⟩,⟨Z969,Z1965,(R u63 (R u48 Z3267 48) 63),Z4038⟩,⟨(R u119 Z1171 119),(R u48 Z2228 48),Z3596,Z4154⟩⟩,⟨⟨(R u79 Z343 79),(R Z1444 u76 76),Z2691,Z3842⟩,⟨Z677,Z1777,(R u57 Z2966 57),(R Z3949 u78 78)⟩,⟨Z1023,(R u48 Z2028 48),Z3339,Z4059⟩,⟨Z1236,(R Z2300 u61 61),Z3672,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1302 18),(R u48 Z2456 48),Z3735⟩,⟨(R u65 Z447 65),Z1506,Z2767,Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),(R Z3094 u59 59),(R Z3997 u109 109)⟩,⟨Z1074,(R u34 Z2125 34),Z3498,Z4110⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R Z1365 u59 59),(R u98 (R u82 Z2583 82) 98),Z3786⟩,⟨Z528,(R (R Z1574 u15 15) u32 32),(R u127 (R u119 Z2840 119) 127),(R Z3911 u72 72)⟩,⟨Z935,(R u34 Z1911 34),Z3221,Z4022⟩,⟨Z1129,(R Z2195 u59 59),Z3572,(R Z4131 u109 109)⟩⟩,⟨⟨Z261,Z1404,Z2653,Z3826⟩,⟨(R Z591 u16 16),(R u98 Z1742 98),(R Z2884 u55 55),(R Z3933 u76 76)⟩,⟨(R u18 Z981 18),(R Z1983 u55 55),Z3317,Z4043⟩,⟨Z1188,(R u48 Z2236 48),Z3613,Z4160⟩⟩,⟨⟨Z359,Z1464,Z2699,Z3854⟩,⟨(R Z692 u16 16),(R Z1794 u97 97),(R u57 Z2972 57),(R Z3955 u78 78)⟩,⟨Z1037,(R (R Z2059 u72 72) u112 112),Z3392,Z4064⟩,⟨(R u57 Z1248 57),(R u48 Z2331 48),Z3683,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1267,(R u48 Z2344 48),Z3703⟩,⟨(R Z378 u16 16),(R Z1473 u61 61),(R (R Z2722 u55 55) u61 61),Z3862⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 Z1801 34),Z2991,Z3981⟩,⟨Z1045,Z2071,Z3439,Z4091⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1319 82),(R u48 (R Z2461 u16 16) 48),Z3758⟩,⟨Z460,(R u96 Z1527 96),Z2787,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 Z903 82),Z1860,(R (R Z3118 u123 123) u128 128),Z4007⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3536,Z4117⟩⟩,⟨⟨(R u1 Z212 1),Z1381,Z2598,Z3799⟩,⟨(R u79 Z556 79),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2849 119) 127),(R Z3917 u72 72)⟩,⟨Z952,(R u98 Z1936 98),(R Z3229 u128 128),Z4028⟩,⟨(R Z1153 u55 55),Z2211,Z3579,Z4145⟩⟩,⟨⟨Z304,(R u96 Z1421 96),Z2665,Z3831⟩,⟨Z627,Z1754,(R u57 Z2920 57),(R Z3939 u76 76)⟩,⟨(R u82 Z998 82),(R u48 Z2013 48),Z3325,Z4049⟩,⟨(R u96 Z1210 96),(R (R Z2271 u76 76) u112 112),Z3637,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1285 u121 121),(R u63 (R u48 Z2388 48) 63),Z3716⟩,⟨(R u1 Z421 1),Z1490,(R Z2751 u125 125),Z3873⟩,⟨(R u18 (R u1 Z833 1) 18),Z1824,(R Z3015 u121 121),Z3985⟩,⟨Z1058,(R u57 Z2080 57),Z3458,Z4101⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),(R (R Z2539 u97 97) u121 121),Z3762⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1535,Z2799,(R Z3901 u72 72)⟩,⟨(R u82 Z910 82),Z1872,(R (R Z3122 u123 123) u128 128),Z4013⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z3542,Z4122⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨Z568,(R u34 Z1719 34),Z2859,(R Z3922 u76 76)⟩,⟨Z965,(R u98 Z1948 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4033⟩,⟨(R u119 Z1159 119),(R (R Z2222 u111 111) u123 123),Z3593,Z4151⟩⟩,⟨⟨(R Z322 u15 15),Z1429,Z2678,Z3839⟩,⟨(R u79 Z656 79),Z1766,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3944 u78 78)⟩,⟨(R u82 Z1010 82),Z2021,Z3333,(R Z4055 u109 109)⟩,⟨(R u96 Z1226 96),Z2294,Z3644,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1293 18),(R u63 Z2399 63),Z3722⟩,⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),Z2757,Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z3086,Z3994⟩,⟨Z1070,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3493,Z4107⟩⟩,⟨⟨Z158,Z1342,(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z520,(R u63 Z1566 63),Z2805,(R Z3907 u72 72)⟩,⟨Z917,Z1905,(R Z3199 u61 61),Z4017⟩,⟨(R u82 Z1115 82),Z2185,Z3560,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1398,(R Z2644 u123 123),Z3816⟩,⟨(R Z587 u16 16),(R u98 Z1737 98),(R Z2880 u55 55),(R Z3928 u76 76)⟩,⟨Z970,Z1971,(R u63 Z3269 63),Z4039⟩,⟨(R u119 Z1174 119),(R u48 Z2229 48),Z3606,Z4156⟩⟩,⟨⟨(R u79 Z344 79),Z1447,Z2693,Z3847⟩,⟨Z679,Z1789,(R u57 Z2968 57),(R Z3950 u78 78)⟩,⟨Z1025,(R u48 Z2031 48),Z3341,Z4060⟩,⟨(R u57 Z1239 57),(R Z2302 u61 61),Z3675,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1303 18),(R u48 (R Z2457 u16 16) 48),Z3737⟩,⟨(R u65 Z449 65),Z1508,Z2768,Z3884⟩,⟨(R u18 Z885 18),Z1852,(R Z3096 u59 59),(R Z3998 u109 109)⟩,⟨Z1075,(R u34 Z2128 34),Z3517,Z4112⟩⟩,⟨⟨Z194,(R Z1366 u59 59),(R u98 (R u82 Z2586 82) 98),Z3787⟩,⟨Z532,(R u96 (R u80 Z1644 80) 96),(R u127 (R u119 Z2841 119) 127),(R Z3912 u72 72)⟩,⟨Z937,(R u34 Z1922 34),(R (R Z3224 u125 125) u128 128),Z4023⟩,⟨Z1132,(R Z2196 u59 59),Z3574,(R Z4132 u109 109)⟩⟩,⟨⟨Z262,Z1410,Z2654,Z3827⟩,⟨Z618,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2886 119),(R Z3934 u76 76)⟩,⟨(R u18 Z983 18),(R Z1984 u55 55),Z3318,Z4044⟩,⟨Z1192,(R u48 Z2241 48),Z3620,Z4161⟩⟩,⟨⟨Z363,(R Z1469 u61 61),Z2700,Z3858⟩,⟨(R Z693 u16 16),(R Z1795 u97 97),(R u57 Z2975 57),(R Z3956 u78 78)⟩,⟨Z1038,(R (R Z2063 u72 72) u112 112),Z3395,Z4079⟩,⟨(R u57 Z1251 57),(R u48 Z2332 48),Z3684,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1273,(R u48 Z2345 48),Z3704⟩,⟨(R Z379 u16 16),Z1478,(R (R Z2724 u55 55) u61 61),Z3863⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 Z1802 34),Z3003,Z3982⟩,⟨Z1051,(R u57 Z2074 57),Z3445,Z4093⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1323 82),(R u57 Z2499 57),Z3759⟩,⟨Z471,(R u96 Z1528 96),Z2788,(R Z3898 u72 72)⟩,⟨(R u82 Z906 82),Z1866,(R (R Z3119 u123 123) u128 128),Z4008⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),Z3538,Z4118⟩⟩,⟨⟨(R u1 Z213 1),(R Z1388 u95 95),Z2604,Z3800⟩,⟨(R u79 Z557 79),(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2850 119) 127),(R (R Z3918 u76 76) u78 78)⟩,⟨Z960,(R u98 Z1942 98),(R u63 Z3235 63),Z4029⟩,⟨(R Z1154 u55 55),(R (R Z2217 u111 111) u123 123),Z3582,Z4146⟩⟩,⟨⟨Z306,Z1424,Z2666,Z3833⟩,⟨Z628,Z1763,(R u57 Z2922 57),(R Z3941 u78 78)⟩,⟨(R u82 Z1000 82),(R u48 Z2016 48),Z3327,Z4051⟩,⟨(R u96 Z1213 96),(R (R Z2272 u76 76) u112 112),Z3639,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1286 u121 121),(R u63 (R u48 Z2390 48) 63),Z3718⟩,⟨(R u1 Z423 1),(R Z1494 u95 95),Z2753,Z3874⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),(R Z3016 u121 121),Z3986⟩,⟨Z1063,(R u57 Z2083 57),Z3488,Z4103⟩⟩,⟨⟨Z139,(R u82 Z1332 82),Z2541,Z3763⟩,⟨Z512,(R u96 Z1539 96),Z2800,(R Z3902 u72 72)⟩,⟨(R u82 Z912 82),Z1882,(R Z3123 u128 128),Z4014⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3543,Z4123⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨Z573,(R u34 (R Z1729 u2 2) 34),Z2871,(R Z3923 u76 76)⟩,⟨Z966,Z1958,(R u63 Z3265 63),Z4034⟩,⟨(R u119 Z1162 119),Z2223,Z3594,Z4152⟩⟩,⟨⟨(R u79 Z340 79),(R u96 Z1433 96),Z2682,Z3840⟩,⟨(R u79 Z658 79),Z1768,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3945 u78 78)⟩,⟨(R u82 Z1011 82),(R u48 Z2025 48),Z3335,Z4057⟩,⟨(R Z1231 u72 72),(R Z2297 u61 61),Z3651,(R Z1231 u72 72)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1297 18),(R u48 Z2446 48),Z3724⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),Z2761,Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),(R Z3092 u59 59),Z3995⟩,⟨Z1071,Z2117,Z3495,Z4108⟩⟩,⟨⟨Z159,(R Z1363 u59 59),(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨Z521,(R u63 Z1568 63),(R u127 (R u119 Z2834 119) 127),(R (R Z3908 u72 72) u109 109)⟩,⟨Z922,(R u34 Z1906 34),(R Z3200 u61 61),Z4018⟩,⟨(R u82 Z1120 82),(R Z2191 u59 59),Z3566,(R Z4128 u109 109)⟩⟩,⟨⟨Z244,Z1402,Z2647,Z3817⟩,⟨(R Z588 u16 16),(R u98 Z1739 98),(R Z2881 u55 55),(R Z3929 u76 76)⟩,⟨(R u18 Z971 18),(R Z1979 u55 55),(R u63 (R u48 Z3270 48) 63),(R Z4040 u109 109)⟩,⟨(R Z1176 u95 95),(R u48 Z2230 48),Z3610,Z4157⟩⟩,⟨⟨(R u79 Z346 79),Z1448,Z2696,Z3848⟩,⟨Z681,Z1790,(R u57 Z2969 57),(R (R Z3951 u78 78) u109 109)⟩,⟨Z1027,Z2040,Z3361,Z4061⟩,⟨(R u57 Z1242 57),Z2329,Z3680,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1306 18),(R u48 (R Z2458 u16 16) 48),Z3738⟩,⟨(R u65 Z450 65),Z1510,Z2776,Z3885⟩,⟨(R u18 (R Z900 u2 2) 18),Z1854,Z3112,Z4002⟩,⟨Z1076,(R u34 Z2134 34),Z3521,Z4113⟩⟩,⟨⟨(R u1 Z205 1),(R Z1367 u59 59),(R u98 (R u82 Z2587 82) 98),Z3789⟩,⟨(R u79 Z550 79),(R u96 (R u80 Z1646 80) 96),(R u127 (R u119 Z2843 119) 127),(R Z3913 u72 72)⟩,⟨Z938,(R u34 Z1924 34),(R (R Z3225 u125 125) u128 128),(R Z4024 u109 109)⟩,⟨Z1146,Z2198,Z3575,Z4142⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1414,Z2655,Z3828⟩,⟨Z624,Z1746,(R u119 Z2889 119),(R Z3935 u76 76)⟩,⟨(R u18 Z985 18),(R u119 Z2003 119),Z3319,Z4045⟩,⟨Z1198,(R u48 Z2242 48),Z3632,Z4163⟩⟩,⟨⟨Z365,(R Z1470 u61 61),Z2707,Z3859⟩,⟨(R Z694 u16 16),(R Z1796 u97 97),Z2977,(R Z3957 u78 78)⟩,⟨Z1039,Z2064,Z3397,Z4081⟩,⟨Z1256,(R u48 Z2333 48),Z3686,Z1256⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
