import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2518385 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102266258800686) (lf 90119) (lf 90119)) (lf 11879686315) (lf 62127843434569) (lf 958517)) (node (node (lf 7674638256168252833928) (lf 15369715802) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825639445) (lf 119311441748167) (lf 3326251)) (node (lf 121508719730829) (lf 499771) (lf 123709890977997) (lf 3375457)) (node (lf 1876149) (lf 14564335817) (lf 127558852591782) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 119858981978166) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417126) (lf 123709085573265) (lf 208914457788476)) (node (node (lf 17044108140551) (lf 16108003440) (lf 17044108140551) (lf 17044108140551)) (lf 1396146674501828630) (lf 12691792317210304249880) (lf 3522871)) (node (lf 87971601760398) (lf 3825606689) (lf 6376054863) (lf 3359083)) (node (lf 126455515512999) (lf 99740291233316286277107722) (lf 59930565173323) (lf 126454038577176))) (node (node (node (lf 17043571204103) (lf 128655343566906) (lf 17043571204103) (lf 17043571204103)) (lf 7583703087) (lf 6107619411) (lf 3482023)) (node (lf 14429708439) (lf 3825541145) (lf 9150562459341049888920) (lf 3195205)) (node (lf 53328528777241) (lf 1876173) (lf 15101272273) (lf 3539315)) (node (lf 15637815465) (lf 7315496973) (lf 62129722712109) (lf 126454307012636))) (node (node (node (lf 113811198713999) (lf 13825253454) (lf 113811198713999) (lf 113811198713999)) (lf 1080961228892078224) (lf 14832804051) (lf 3408159)) (node (lf 50029859676187) (lf 11584825526706189451290) (lf 14698561738) (lf 3244369)) (node (lf 123705863905425) (lf 127008023109831) (lf 1941733) (lf 3506559)) (node (lf 102816082665643) (lf 12322848423588720623630) (lf 1657386792527724592) (lf 128653464518686)))) (node (node (node (node (lf 1543626759) (lf 119858445107246) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 62128917192781) (lf 16712016089)) (node (node (lf 1466519) (lf 16644784218) (lf 1466519) (lf 1466519)) (lf 12685058227) (lf 972895731106496662) (lf 3457327)) (node (lf 990895282853224588) (lf 4094009373) (lf 123709890928797) (lf 3514795)) (node (lf 56628003282983) (lf 14564270217) (lf 62129454243881) (lf 86871619387416))) (node (node (node (lf 5033385995) (lf 126456051843126) (lf 5033385995) (lf 5033385995)) (lf 97318524510375) (lf 132505178579089) (lf 1974497)) (node (node (lf 30238650327047) (lf 131956831289446) (lf 30238650327047) (lf 30238650327047)) (lf 101717107859607) (lf 123709622509769) (lf 3391803)) (node (lf 10671538318) (lf 175925618933792) (lf 53332555800657) (lf 3539307)) (node (lf 3288670247) (lf 129207314800843) (lf 1630362445917274154) (lf 86871887822876))) (node (node (node (lf 43433863553039) (lf 14362001475) (lf 43433863553039) (lf 43433863553039)) (lf 3288670225) (lf 14698586323) (lf 3178761)) (node (lf 101715094462601) (lf 101717107875993) (lf 51133398212635) (lf 3162439)) (node (lf 53328528744465) (lf 56630151028807) (lf 1859683) (lf 3219847)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 7584194605) (lf 10603487262))) (node (node (node (lf 113261375783055) (lf 131955220676686) (lf 113261375783055) (lf 113261375783055)) (lf 3959857203) (lf 16443482325) (lf 3178789)) (node (lf 50031738740763) (lf 1414162721943142426) (lf 6510321755) (lf 3408215)) (node (lf 1008894837687255184) (lf 1646665) (lf 57731273482279) (lf 86871082516496)) (node (lf 102266259734699) (lf 114912858300559) (lf 16175145137) (lf 12214255651)))) (node (node (node (node (lf 4764917767) (lf 126455514972206) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 101553901283135817486237712) (lf 1121530463204868280)) (node (node (lf 10537345173) (lf 128657893703776) (lf 10537345173) (lf 10537345173)) (lf 16443220149) (lf 118211594469526) (lf 3162419)) (node (lf 18144022454287) (lf 103916399599773) (lf 1008927826794610844) (lf 3342691)) (node (lf 56628540137479) (lf 58829174317131) (lf 132506789404873) (lf 102264782405656))) (node (node (node (lf 95118293082253) (lf 12482797626) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 8855446076609906966728) (lf 3195139)) (node (node (lf 10256777044238889312262) (lf 16644964464) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 828762948696850582) (lf 119311441666201) (lf 3350935)) (node (lf 53328528793629) (lf 680003) (lf 12986944728738600517712) (lf 3457393)) (node (lf 7046832169) (lf 1679437) (lf 129758144512202) (lf 102265050841116))) (node (node (node (lf 25840603750407) (lf 1876035) (lf 25840603750407) (lf 25840603750407)) (lf 97318524526737) (lf 6241820755) (lf 3162395)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 12765570287955624935450) (lf 3162443)) (node (lf 88521357631633) (lf 56630151012359) (lf 15705342179) (lf 3473789)) (node (lf 58827831877675) (lf 15906480269) (lf 130307900154029) (lf 10603749406))) (node (node (node (lf 97316511015053) (lf 14362124374) (lf 97316511015053) (lf 97316511015053)) (lf 12282405043) (lf 48934106587207) (lf 3309861)) (node (lf 10404369013426366930954) (lf 12617998514) (lf 6241869853) (lf 3178841)) (node (lf 811043) (lf 5973352521) (lf 1612345298024710182) (lf 9664225296)) (node (lf 3288703019) (lf 936862535504150670) (lf 7852417075) (lf 14630469667)))) (node (node (node (node (lf 110511187435657) (lf 102266795671606) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349415) (lf 123709085573321) (lf 7315628093)) (node (node (lf 99516339658901) (lf 15436914790) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796951) (lf 53332287348761) (lf 3408183)) (node (lf 10551960966121102983182) (lf 103915929829532) (lf 6510338079) (lf 3178857)) (node (lf 127005338443943) (lf 58829174300683) (lf 132506789159081) (lf 119856968712216))) (node (node (node (lf 112161729937549) (lf 123157785346106) (lf 112161729937549) (lf 112161729937549)) (lf 1450033) (lf 1728595) (lf 3326211)) (node (lf 100615985504407) (lf 3825655861) (lf 123709622395033) (lf 3506497)) (node (lf 2214846481) (lf 1679561) (lf 123709890961617) (lf 3359091)) (node (lf 11342766217) (lf 6241787981) (lf 1062978719843958954) (lf 119857237147676))) (node (node (node (lf 81605370651179753903570950) (lf 2031683) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 132503030849681) (lf 5973385237) (lf 3326235)) (node (lf 7969822190145161576584) (lf 33539064487979) (lf 120960977617098) (lf 3359055)) (node (lf 123705863954577) (lf 98531217821732469624815622) (lf 893029) (lf 3383707)) (node (lf 58827831861259) (lf 44535523139599) (lf 62129722499121) (lf 123155906297886))) (node (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 12617996333166656897094) (lf 3309863)) (node (lf 103914654638229) (lf 1548349) (lf 53332555702301) (lf 3473755)) (node (lf 1482921) (lf 14027399367) (lf 127008828350631) (lf 123154966773776)) (node (lf 3288702989) (lf 1712209) (lf 203417436438578) (lf 15704342563))))) (node (node (node (node (node (lf 548871) (lf 11677491246) (lf 548871) (lf 548871)) (lf 12684992683) (lf 62128917192783) (lf 136905641074869)) (node (node (lf 1237141) (lf 126458467762266) (lf 1237141) (lf 1237141)) (lf 7852204085) (lf 119311441649815) (lf 3457325)) (node (lf 846764701413179532) (lf 4094124061) (lf 123709890977949) (lf 3408225)) (node (lf 125356406571176) (lf 15638077641) (lf 127008761233574) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 123157516910646) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417102) (lf 132505178595473) (lf 3129438)) (node (node (lf 30238650343447) (lf 2031717) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501730326) (lf 123709622509781) (lf 3211577)) (node (lf 10738720918) (lf 175925887434800) (lf 6376054815) (lf 3391851)) (node (lf 126456052383911) (lf 120410416455883) (lf 58830516477995) (lf 128653061865496))) (node (node (node (lf 43431850270727) (lf 131953878499386) (lf 43431850270727) (lf 43431850270727)) (lf 62125695688721) (lf 12470404365078758056002) (lf 3514795)) (node (lf 14429905047) (lf 11511025036863824265240) (lf 9150593986187708924056) (lf 3227973)) (node (lf 2214830097) (lf 125358554317000) (lf 15101272225) (lf 3252619)) (node (lf 12416524425) (lf 14027432139) (lf 7315742797) (lf 128653330300956))) (node (node (node (lf 113811198828687) (lf 15369617486) (lf 113811198828687) (lf 113811198828687)) (lf 1466419) (lf 16443416787) (lf 3440927)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 1810525) (lf 3162451)) (node (lf 1008894837821505688) (lf 117661570236615) (lf 2007269) (lf 3539327)) (node (lf 129204361732267) (lf 12322848423588720590862) (lf 1657386792259289136) (lf 131951999451166)))) (node (node (node (node (lf 2617368583) (lf 123156980039726) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 53331750395921) (lf 16712016057)) (node (node (lf 1728663) (lf 15033213024) (lf 1728663) (lf 1728663)) (lf 16443154611) (lf 118761685926038) (lf 3506479)) (node (lf 990895282651824268) (lf 499757) (lf 123709890863261) (lf 3539297)) (node (lf 30239724199943) (lf 15638012041) (lf 13282128667113555558440) (lf 10200834072))) (node (node (node (lf 5033517067) (lf 128655075131446) (lf 5033517067) (lf 5033517067)) (lf 97318524510351) (lf 123709085524113) (lf 16644964576)) (node (node (lf 47830836371463) (lf 16644882534) (lf 47830836371463) (lf 47830836371463)) (lf 828762948696850582) (lf 136904298930391) (lf 3473723)) (node (lf 1318945) (lf 1441184869865881632) (lf 53332555800609) (lf 3244397)) (node (lf 3825541159) (lf 119860593524939) (lf 1630361895557480490) (lf 10469269532))) (node (node (node (lf 25840603750411) (lf 14630469699) (lf 25840603750411) (lf 25840603750411)) (lf 7583703081) (lf 14698602707) (lf 3211535)) (node (lf 119307280490633) (lf 136901614297257) (lf 50033349713947) (lf 3211591)) (node (lf 6509830169) (lf 56630687899719) (lf 7181492323) (lf 3375485)) (node (lf 1400875) (lf 14832771277) (lf 110016382146554406048989228) (lf 95668115193886))) (node (node (node (lf 113261375897743) (lf 16644685902) (lf 113261375897743) (lf 113261375897743)) (lf 3959873587) (lf 14832803989) (lf 3195173)) (node (lf 50031738707979) (lf 103916399648939) (lf 53332555816989) (lf 3424599)) (node (lf 319523) (lf 5436416071) (lf 1612345848116297798) (lf 95667175669776)) (node (lf 128654538801323) (lf 114912858267791) (lf 1085497268139327664) (lf 12482723875)))) (node (node (node (node (lf 4765048839) (lf 128654538260526) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 123709085573325) (lf 7852630109)) (node (node (lf 12147957909) (lf 131956428636256) (lf 12147957909) (lf 12147957909)) (lf 9002857885867424759956) (lf 1777753) (lf 3277107)) (node (lf 18144022421519) (lf 103916332548268) (lf 6510338139) (lf 3424615)) (node (lf 88859811084653856798556166) (lf 58829979623499) (lf 132506789404841) (lf 10201096216))) (node (node (node (lf 112710479126669) (lf 113262180548666) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688270) (lf 8265082710607389065360) (lf 3227907)) (node (lf 10671562903) (lf 101167352037526) (lf 136903762043033) (lf 3375425)) (node (lf 18144022437905) (lf 811075) (lf 12986944728738600517664) (lf 3482023)) (node (lf 7046897705) (lf 5436448843) (lf 129758144512170) (lf 10469531676))) (node (node (node (lf 43432789794823) (lf 15435874371) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849709) (lf 7852433491) (lf 3244315)) (node (lf 7969714099905612644488) (lf 1116994424628740264) (lf 12765570287405265141786) (lf 3195211)) (node (lf 123705863954589) (lf 56630687883271) (lf 1876069) (lf 3506557)) (node (lf 32438747488267) (lf 8707854109071898132620) (lf 1067481769849749676) (lf 113260301500446))) (node (node (node (lf 114908697059469) (lf 15369683030) (lf 114908697059469) (lf 114908697059469)) (lf 12550840499) (lf 48934106587159) (lf 3326245)) (node (lf 1286173) (lf 12617998506) (lf 6510321749) (lf 3211609)) (node (lf 368681) (lf 7047094345) (lf 128108608643271) (lf 113259361976336)) (node (lf 4094009387) (lf 114363102478478) (lf 6644457523) (lf 15033172003)))) (node (node (node (node (lf 109962438246537) (lf 12214362166) (lf 109962438246537) (lf 109962438246537)) (lf 26941189349391) (lf 132505178595529) (lf 208914994790492)) (node (node (lf 117108525703317) (lf 15704342629) (lf 117108525703317) (lf 117108525703317)) (lf 31339772698647) (lf 53332287332377) (lf 3424567)) (node (lf 10551960966121102950414) (lf 4094107697) (lf 6376087639) (lf 3211625)) (node (lf 127005875314855) (lf 58829979607051) (lf 8855486620552901755048) (lf 123155503644696))) (node (node (node (lf 112161730035853) (lf 12483076154) (lf 112161730035853) (lf 112161730035853)) (lf 3288719405) (lf 50033618231379) (lf 3350935)) (node (lf 118208171548823) (lf 3825655849) (lf 136904298930329) (lf 3522881)) (node (lf 53328528793617) (lf 1745097) (lf 15101305049) (lf 3391859)) (node (lf 15637749927) (lf 7315529805) (lf 129207784521898) (lf 123155772080156))) (node (node (node (lf 81605370723237347941498886) (lf 117661569302606) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030833297) (lf 7852499029) (lf 3391773)) (node (lf 7969822190145161560200) (lf 33539064487963) (lf 14765744338) (lf 3457359)) (node (lf 88521223381137) (lf 118211393167559) (lf 958565) (lf 3408255)) (node (lf 90067113590792198824411146) (lf 44535523106831) (lf 62129454063665) (lf 10604027934))) (node (node (node (lf 7674566190327676371080) (lf 16644751446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3825639475) (lf 12617996333166656897046) (lf 3162411)) (node (lf 121508719763613) (lf 4094124085) (lf 6510321693) (lf 3490139)) (node (lf 1876137) (lf 14564270279) (lf 127558852821190) (lf 9664503824)) (node (lf 7315267629) (lf 53331750412365) (lf 203416228479026) (lf 16107044899))))) (node (node (node (node (node (lf 548875) (lf 113261375242286) (lf 548875) (lf 548875)) (lf 11611234445) (lf 53331750412305) (lf 136355885383860)) (node (node (lf 1466517) (lf 128657491050586) (lf 1466517) (lf 1466517)) (lf 7852236853) (lf 118211661586583) (lf 3359023)) (node (lf 990879889489035404) (lf 4094074909) (lf 121510733455517) (lf 3473761)) (node (lf 1368103) (lf 14027399305) (lf 1908841) (lf 16644177936))) (node (node (node (lf 5033287691) (lf 12214640694) (lf 5033287691) (lf 5033287691)) (lf 1360113478899384334) (lf 132506252353741) (lf 2040049)) (node (node (lf 47830836387863) (lf 2031845) (lf 47830836387863) (lf 47830836387863)) (lf 1396146124410372118) (lf 136903762043093) (lf 3326265)) (node (lf 10738720910) (lf 175925887434784) (lf 6375989279) (lf 3441003)) (node (lf 126456052433063) (lf 129206509478091) (lf 1630362445917470794) (lf 131951596797976))) (node (node (node (lf 25840603766799) (lf 16644522042) (lf 25840603766799) (lf 25840603766799)) (lf 3288702993) (lf 120410953392339) (lf 3547567)) (node (lf 118209782210711) (lf 101717107974297) (lf 1794139) (lf 3293509)) (node (lf 6509830173) (lf 1630279) (lf 15101206689) (lf 3449251)) (node (lf 15637881001) (lf 14832738507) (lf 7315742765) (lf 131951865233436))) (node (node (node (lf 95668115996815) (lf 126457662455886) (lf 95668115996815) (lf 95668115996815)) (lf 32439284441139) (lf 14295916693) (lf 3490079)) (node (lf 32437673615371) (lf 1414163272303001626) (lf 53332555817045) (lf 3342675)) (node (lf 1008894837821505680) (lf 126457663258823) (lf 1892455) (lf 83572547584016)) (node (lf 129205167038635) (lf 12322848423038629232654) (lf 16175177905) (lf 16644292638)))) (node (node (node (node (lf 4764852231) (lf 11677769774) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 62128917192777) (lf 16711884985)) (node (node (lf 1728691) (lf 15369764960) (lf 1728691) (lf 1728691)) (lf 12685090997) (lf 972895731106496662) (lf 3522863)) (node (lf 1302559) (lf 499741) (lf 1008927827197329612) (lf 3162467)) (node (lf 56628540203047) (lf 1663051) (lf 13282160193960214593576) (lf 95667712540696))) (node (node (node (lf 15944059559947) (lf 131953610063926) (lf 15944059559947) (lf 15944059559947)) (lf 96218744414351) (lf 132505178546321) (lf 3162371)) (node (node (lf 47832447049751) (lf 131957099724906) (lf 47832447049751) (lf 47832447049751)) (lf 101167352135846) (lf 123709622509721) (lf 3506491)) (node (lf 18144022470681) (lf 581699) (lf 53332555735073) (lf 3285391)) (node (lf 7046766631) (lf 128656686547147) (lf 130307900334251) (lf 95667980976156))) (node (node (node (lf 43432789794827) (lf 15033172035) (lf 43432789794827) (lf 43432789794827)) (lf 7583703057) (lf 1744981) (lf 3244303)) (node (lf 119309428072601) (lf 136901614297241) (lf 12765570287955625001034) (lf 3342663)) (node (lf 6509830161) (lf 56630687948871) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 32438747504683) (lf 14027432077) (lf 132507057873101) (lf 100066161770526))) (node (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (lf 11289668611578937106466) (lf 9003002018649834406036) (lf 3227941)) (node (lf 10404224882845128286218) (lf 103366643826858) (lf 6241869909) (lf 3490135)) (node (lf 352291) (lf 5973286983) (lf 1612345848116297766) (lf 100065222246416)) (node (lf 128655344107691) (lf 113813078204559) (lf 7852548179) (lf 13825064995)))) (node (node (node (node (lf 9740061028098951421958) (lf 131953073193006) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 8707709976289488486540) (lf 132505178595533) (lf 7852630077)) (node (node (lf 14295441557) (lf 16644833376) (lf 14295441557) (lf 14295441557)) (lf 1499191) (lf 53332287348821) (lf 3309875)) (node (lf 17044242358287) (lf 103916332548252) (lf 6510338135) (lf 3457383)) (node (lf 88859811120682653817520134) (lf 58829979639883) (lf 136904835915977) (lf 113259898847256))) (node (node (node (lf 112711552966797) (lf 117660227125306) (lf 112711552966797) (lf 112711552966797)) (lf 96768768655502) (lf 8855378520966094717072) (lf 3260675)) (node (lf 12282175639) (lf 100617260679318) (lf 123709622493337) (lf 3408193)) (node (lf 2214846489) (lf 630857) (lf 12986944728738600452128) (lf 3506545)) (node (lf 11879653543) (lf 6241755211) (lf 1062978719843958954) (lf 113260167282716))) (node (node (node (lf 43433863536647) (lf 15704342595) (lf 43433863536647) (lf 43433863536647)) (lf 97318524493969) (lf 6241853525) (lf 3277083)) (node (lf 7969822190145161576596) (lf 1116994424494424216) (lf 121510733439179) (lf 3244363)) (node (lf 88521357598865) (lf 98530627489893313900199942) (lf 827491) (lf 3539325)) (node (lf 58827831894059) (lf 1695823) (lf 1080994217999302828) (lf 117658348077086))) (node (node (node (lf 97316511015049) (lf 126458199326806) (lf 97316511015049) (lf 97316511015049)) (lf 12550856883) (lf 48934106488855) (lf 3162407)) (node (lf 85837127663781805736280084) (lf 103366643826858) (lf 53332555767837) (lf 3359067)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 128108608643239) (lf 117657408552976)) (node (lf 7315234859) (lf 114363102445710) (lf 203417436569682) (lf 1876003)))) (node (node (node (node (lf 109962438312073) (lf 113261912113206) (lf 109962438312073) (lf 109962438312073)) (lf 26941189316623) (lf 114912858284177) (lf 208914994790460)) (node (node (lf 954862087519273109) (lf 15705350250) (lf 954862087519273109) (lf 954862087519273109)) (lf 30239992635415) (lf 53332287234073) (lf 3473719)) (node (lf 10551960965571011592206) (lf 4094107681) (lf 6376087631) (lf 3309929)) (node (lf 127005875364007) (lf 99739700883462732043010058) (lf 9150666052578913616040) (lf 10201374744))) (node (node (node (lf 1171471) (lf 15369453626) (lf 1171471) (lf 1171471)) (lf 3288719401) (lf 5839167571) (lf 3416479)) (node (lf 118209782161559) (lf 3825655833) (lf 136903761928345) (lf 3547567)) (node (lf 6509830175) (lf 1876169) (lf 15101305041) (lf 3424627)) (node (lf 12416589993) (lf 5436448781) (lf 1941613) (lf 10469810204))) (node (node (node (lf 96217938927759) (lf 119860592590926) (lf 96217938927759) (lf 96217938927759)) (lf 132503030800529) (lf 7852433429) (lf 3490077)) (node (lf 17044376608779) (lf 33539064422427) (lf 14765744330) (lf 3490127)) (node (lf 123705863938201) (lf 127007486189767) (lf 1876195) (lf 3441023)) (node (lf 90068884478223274941366282) (lf 43435743043599) (lf 1657386792527921232) (lf 15369224222))) (node (node (node (lf 7674638256168252850316) (lf 123159932829786) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852171315) (lf 12617996333166656798742) (lf 3244331)) (node (lf 121506572181645) (lf 4094124077) (lf 105180088500219139439820828) (lf 3342685)) (node (lf 1482925) (lf 15638012103) (lf 127558852821158) (lf 15369109520)) (node (lf 7315365933) (lf 62127843434573) (lf 2007157) (lf 2031651))))) (node (node (node (node (node (lf 1161964990027087878) (lf 117659421818926) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 15906218155) (lf 62127843434513) (lf 134705476960436)) (node (node (lf 1728661) (lf 131956025983066) (lf 1728661) (lf 1728661)) (lf 12416622771) (lf 118761685926086) (lf 3408175)) (node (lf 990895282853224596) (lf 499765) (lf 121510733389981) (lf 3490145)) (node (lf 30239724216359) (lf 15638143177) (lf 62129454243913) (lf 85772107743256))) (node (node (node (lf 2885902347) (lf 15369420854) (lf 2885902347) (lf 2885902347)) (lf 1360112928808026126) (lf 123709085556881) (lf 2040033)) (node (node (lf 47832447000599) (lf 128658296356966) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957911) (lf 119311441764505) (lf 3359035)) (node (lf 87971601760398) (lf 175925887369248) (lf 1843297) (lf 3457387)) (node (lf 1384489) (lf 129207314784459) (lf 1630362445917470762) (lf 16644243480))) (node (node (node (lf 43432789811215) (lf 13825065027) (lf 43432789811215) (lf 43432789811215)) (lf 7583703085) (lf 14430150867) (lf 3383707)) (node (lf 1253401) (lf 136901614297269) (lf 51133398278219) (lf 3342661)) (node (lf 2214797329) (lf 47834058006599) (lf 1013430876934635680) (lf 3187075)) (node (lf 15637749897) (lf 15906480331) (lf 7584194637) (lf 16644276252))) (node (node (node (lf 113260302041231) (lf 128656685744206) (lf 113260302041231) (lf 113260302041231)) (lf 3691421747) (lf 14832836821) (lf 3522847)) (node (lf 50029859659787) (lf 1414163272302936090) (lf 53332555817037) (lf 3359063)) (node (lf 1008894837821472912) (lf 126458200129735) (lf 57731273482311) (lf 85771570872336)) (node (lf 129205167055019) (lf 114912858300615) (lf 16175145169) (lf 11677319203)))) (node (node (node (node (lf 2617434119) (lf 15369355310) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 62128917192721) (lf 136904835801273)) (node (node (lf 115460667523220) (lf 126458870415456) (lf 115460667523220) (lf 115460667523220)) (lf 12685058197) (lf 118761685827734) (lf 3211569)) (node (lf 18144022454295) (lf 103916399665309) (lf 995415378645057692) (lf 3309923)) (node (lf 56628003266567) (lf 50033081294923) (lf 136905372803303) (lf 100065759117336))) (node (node (node (lf 24740957921293) (lf 16644489270) (lf 24740957921293) (lf 24740957921293)) (lf 792729753094504590) (lf 132506252353681) (lf 3187075)) (node (node (lf 47832446984199) (lf 16644915306) (lf 47832446984199) (lf 47832446984199)) (lf 101167352135830) (lf 136903762043081) (lf 3522875)) (node (lf 2214846493) (lf 614467) (lf 53332287299617) (lf 3375473)) (node (lf 3825606697) (lf 128657491853515) (lf 129207851638955) (lf 100066027552796))) (node (node (node (lf 43433863536651) (lf 827459) (lf 43433863536651) (lf 43433863536651)) (lf 91882494582086001678942224) (lf 5973385299) (lf 3211543)) (node (lf 119309428007049) (lf 136901614280857) (lf 12765570287955625000986) (lf 3424585)) (node (lf 88521357631641) (lf 47834057990151) (lf 15436906723) (lf 3416479)) (node (lf 58827026571307) (lf 15906611405) (lf 132507057873069) (lf 102265185058846))) (node (node (node (lf 79724190736521) (lf 123159664394326) (lf 79724190736521) (lf 79724190736521)) (lf 102816619602099) (lf 1761367) (lf 3260709)) (node (lf 10404368998033204142090) (lf 103366643826858) (lf 6241869901) (lf 3539287)) (node (lf 417827) (lf 7047028807) (lf 1612345848116068390) (lf 102264245534736)) (node (lf 1417261) (lf 114363102478534) (lf 7852548147) (lf 14362001443)))) (node (node (node (node (lf 92919001391241) (lf 16644423726) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 114912858316945) (lf 7852499005)) (node (node (lf 12147990677) (lf 15435874405) (lf 12147990677) (lf 12147990677)) (lf 31339772796967) (lf 53332287348809) (lf 3359031)) (node (lf 10551960966121102983190) (lf 103916332482716) (lf 6510338127) (lf 3539303)) (node (lf 100617059377319) (lf 50033081278475) (lf 136904835915945) (lf 117657945423896))) (node (node (node (lf 94568470151309) (lf 119859250413626) (lf 94568470151309) (lf 94568470151309)) (lf 96218677297294) (lf 8855446076609772716176) (lf 3293443)) (node (lf 14429659287) (lf 1515577) (lf 136903762026649) (lf 3473729)) (node (lf 53328528793625) (lf 11953940565911115726914) (lf 12986944728738332016672) (lf 3539313)) (node (lf 12416524455) (lf 7315497035) (lf 129758144315562) (lf 117658213859356))) (node (node (node (lf 43433863667727) (lf 16107044931) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849705) (lf 7852466261) (lf 3293467)) (node (lf 7969822186296669536392) (lf 1531963) (lf 120960977617098) (lf 3342667)) (node (lf 123705863954585) (lf 98531217785703672605851654) (lf 860261) (lf 3359103)) (node (lf 58827026554891) (lf 44535523139655) (lf 1974385) (lf 119857371365406))) (node (node (node (lf 114908697043081) (lf 128657222615126) (lf 114908697043081) (lf 114908697043081)) (lf 102266796671155) (lf 47834326425623) (lf 3211559)) (node (lf 85837127663781805736280076) (lf 12550815914) (lf 6510321741) (lf 3391835)) (node (lf 1417385) (lf 99135754527527676485877768) (lf 128108608413863) (lf 119856431841296)) (node (lf 4094042157) (lf 113813011087502) (lf 203417436569650) (lf 15435874339)))) (node (node (node (node (lf 1006739467) (lf 117659958689846) (lf 1006739467) (lf 1006739467)) (lf 25841409253391) (lf 132506252353743) (lf 208914994659388)) (node (node (lf 1237015) (lf 16107044965) (lf 1237015) (lf 1237015)) (lf 1396146674501828646) (lf 12691760790363645214744) (lf 3506487)) (node (lf 88521357582479) (lf 4094042145) (lf 6376087583) (lf 3342697)) (node (lf 100067236446375) (lf 99740291179273090748661770) (lf 1925227) (lf 15369175064))) (node (node (node (lf 17043571204107) (lf 126456320278586) (lf 17043571204107) (lf 17043571204107)) (lf 3288719377) (lf 6107603027) (lf 3449251)) (node (lf 12282224791) (lf 3825639449) (lf 9150593986187843240136) (lf 3178821)) (node (lf 2214830105) (lf 1745101) (lf 15101304993) (lf 3473779)) (node (lf 11879653513) (lf 7315628109) (lf 7584194667) (lf 15369207836))) (node (node (node (lf 113810124972175) (lf 123159127523406) (lf 113810124972175) (lf 113810124972175)) (lf 1080961229026328744) (lf 14564368595) (lf 3359007)) (node (lf 32437673631771) (lf 32439015923739) (lf 120960977617098) (lf 3539279)) (node (lf 123705863938193) (lf 127008023060679) (lf 1908965) (lf 3473791)) (node (lf 90068884532266470469812234) (lf 12322848423588720623686) (lf 1657386792527921200) (lf 126454441230366))) (node (node (node (lf 7674638256168252850312) (lf 14630559834) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094107701) (lf 12617996332616565440534) (lf 3309867)) (node (lf 121508719730837) (lf 4094124061) (lf 123709890978005) (lf 3318163)) (node (lf 1876141) (lf 13490512009) (lf 1044962122311188646) (lf 126453501706256)) (node (lf 90673421238059478307651596) (lf 53331750412361) (lf 958549) (lf 100067235512366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ce12682410ed5 0x22d6201851707bd 0xfca45bc3810685 0x88a45cc3f706f2) (w 0x1d6432f48bb808a 0x1aca45fc6b3117b 0x3a408b48c18eb2 0x231620b83f29187)) (q (w 0x191435d48c780c2 0x1ae2464c3290d77 0x232e33283290c86 0x20e2466c24d0651) (w 0x12c41a148cf81d2 0x234e3ac868491a3 0x235609e85190a6d 0x235e44180e9107d))) (q (q (w 0x188a46cc8bd0e01 0x1c0246dc6470eae 0x1d643ab48dd8eb2 0x238631188df8e02) (w 0x1d6435348e38a6e 0x1f8c207876891cb 0x1c56320871491cf 0x230434248e98ae2)) (q (w 0x23ae1d484d68d0b 0x1672476c2b7055d 0xf0c45b48ef8376 0x1cba479c3f511e3) (w 0x23de3ab88f58eb2 0x23e620b841d0685 0x8da47dc6450ccd 0x63411048fd83ce)))) (q (q (q (w 0x2406120832891ff 0x240e44384eb0f89 0x1d8a482c7610c45 0x199e33386230c8a) (w 0x1ee2483c2ff0f89 0xaba484c32505fe 0x61415a490b813e 0x18c11a490d8ae2)) (q (w 0x144c28a886c921f 0x21bc28d887c9223 0x3a408c49119222 0xfda48ac13d1227) (w 0x71415648f391e6 0x1f5a48bc19b0b02 0x1f6248cc5130a32 0x246648c887d0a3e))) (q (q (w 0x1de248dc1d50445 0xfd248ec13d0272 0x564093491f8842 0x1a463a386909243) (w 0xc8a491c0c50251 0xbe417849258602 0x4dc051811a924f 0x190434482249253)) (q (w 0x23c622f88f09257 0x46a496c19d0af9 0x48a497c327117e 0x1f2c40389318176) (w 0x24d603181249267 0x24de3ff80631039 0x1c1a49cc6470e95 0x24f635c893b8e12))))) (q (q (q (q (w 0x1ccc36d493f8a6a 0x1b7638486dc9283 0x18fc34d468b8d16 0x197e49c865e8c7f) (w 0x1f5a34dc8d90a69 0x1d6437a49398a36 0x1ab24a1c7010deb 0x1d3c35449458c86)) (q (w 0x1bea4a3c6610d53 0x18ec3634945928a 0xd0a4a4c673066e 0xd841f7494b8832) (w 0x252e280894a929b 0x23423aec75d0c45 0x18c42e48d1894e 0x1904344494f9012))) (q (q (w 0x24ae49586b692a3 0x254e28b852110dd 0x255642f80631015 0x145442d8063100d) (w 0x1454405495792aa 0x104c1a14959900e 0x1f4c291885a92b7 0x149429087d492bb)) (q (w 0x144c440495d92ba 0x1d6434b495f911a 0x1a7a4b0c6b30d2f 0x1d1437549638c86) (w 0x1b9a4b2c6630dd7 0x18fc33146e78eb2 0x19944b182a492cf 0x1a24399875e92c7)))) (q (q (q (w 0x25a611286898c46 0xad2346c6450d19 0x9ac152496b833a 0x25be373870092db) (w 0x19924b8c74f0e99 0x1a9c17246438c86 0x19aa332c6b30c8e 0x1a9e0ba86a30e92)) (q (w 0x60a4b9c0630465 0x1afc19b497590e6 0x5d431d867292ef 0xcdc14086c70c77) (w 0x18f439d85f88503 0x19ce0f082f28c7b 0x48a4bcc08b09b5 0x14543ec497b8166))) (q (q (w 0x238429a497d8a46 0x260649e832692ff 0x260e41c85151069 0xf8a4c2c44b0915) (w 0x16da323c6470db2 0x191c380498783ce 0x262603181288c8f 0xb9234cc6a90d31)) (q (w 0x189c3d3498b84d6 0x263e4958326931b 0x14d24c8c0bf0245 0x1d6436c49938a2a) (w 0x1bda4cbc701132b 0x1ba637489998e9e 0x15c24cdc35b07e9 0x164c2c045f38be6)))))) (q (q (q (q (q (w 0x148c403499d8332 0x1941fa499f8f96 0x1f7429188729343 0x24e649c87d49347) (w 0x24e4291851f10d9 0x26960ce85809273 0x220a4d3c19d046d 0x23043ab49a98882)) (q (w 0xc34460c623064e 0x26b618687ac9357 0x22224d7c30d0f85 0x21aa4d8c7e50a3e) (w 0x21ea4d9c7e50a4a 0x46a4dac7e50a46 0x1a9c16149b79196 0x14643ea46a79146))) (q (q (w 0x1f7a4bec97d10de 0x1f824dcc88f0a32 0x152c44849bb8a96 0x26fe4dd8519137b) (w 0x27063ee85191119 0x270e3dd80e110f9 0x129c4e2c4470915 0x1d863848760938f)) (q (w 0xaba333c6670235 0x272e05a89c984ea 0x21f24e6c6410e61 0x16da4e7c7bb09e2) (w 0x1c824e8c2030422 0x75417347218eb2 0x8fc19449d38606 0x8fc495832893ab)))) (q (q (q (w 0x275e21c84e09257 0x1d1439e49d9871a 0x276e1e183ae8e7b 0x48a39cc7590e71) (w 0x277605d8759829e 0x277e0bb817d05a5 0x136c27083c50759 0xbc24f1c06313c3)) (q (w 0x63449549e584ea 0x1694390874a93cf 0x27ae1fc83f493d3 0xbc22e9c5610ba5) (w 0xc924f6c287051a 0xbdc41a46658cca 0x217c28e887c93df 0x27ce3a3862c93e3))) (q (q (w 0x27d60ba80070cd2 0x1dba4fbc1cf03ae 0x27e641987cf00be 0x89a39dc74f0e75) (w 0xe2400d49fb83aa 0x88c342832693fb 0x280611f830113ff 0x18b6317862d000d)) (q (w 0xa92317c37906cd 0xfca34cc2e30d32 0x16aa317c3f70c5e 0x8040f64a038a96) (w 0x281e2308510940b 0x1e9a504c26b0541 0x75440b4a0b857a 0x145c40e4a0d908a))))) (q (q (q (q (w 0x145c4354a0f9046 0x145c42e4a11912a 0xd0a4f8c9f10a26 0x9ac1744a138836) (w 0x285e0c68226942b 0x1e5a322c6450d5d 0xea42d846af857a 0x286e04581229433)) (q (w 0x2876151809f0251 0x153a50fc18d0ae1 0xea41fb454f8aba 0x217c28a885a9443) (w 0x254c48883a91447 0x1b6647a86d8944b 0x1f4a320c6410d6d 0x1f6247ac5170a32))) (q (q (w 0x23d647a885f0a4a 0x8ca513c9190752 0x19043984a2983ce 0x1e2428c879a8c83) (w 0x28ae01e82228e63 0x28b641185190f99 0x288a517c26b0bf5 0x112c2704a2392a6)) (q (w 0xc944b082a09463 0x234405b84889467 0x202c28c87ca946b 0x224428c87e0946f) (w 0x1c9e39987269473 0x28542d586ab8d56 0x8ca51dc83903aa 0x8ca51ec2030412)))) (q (q (q (w 0x1aac1734a3f836a 0x1d3c39146ab8b52 0x290612a82348e47 0x20e2521c64505c5) (w 0x220a522c8370a26 0x2212523c88f0a26 0x1b8a524c8910a26 0x1d1c36846e38e8e)) (q (w 0xcdc1ce86bf0da3 0x252e27f894a9497 0x1e0a526c3a909c1 0x904527c815047e) (w 0x22cc5274a51842e 0x294e2df8620949f 0x122c1ad84a30685 0xdec1b24a558922))) (q (q (w 0x123a52bc4910916 0x178252cc4a906b6 0x1d143894a5b8b7e 0x29762a181228e27) (w 0x297e0d081b7055d 0xd0a530c36107ed 0x119c1a14a638a02 0x299e03183f294cb)) (q (w 0x123a534c3c509b5 0x12a41a148f191e2 0x5dc16a4a6b8946 0x29be230834294db) (w 0x49a538c4ff14c5 0x27a43104a7387d6 0x29d639385a893d3 0xfda4adc41912b5))))))) (q (q (q (q (q (q (w 0x6dc0d04a7780c6 0x29ee52f82b494f3 0xcdc00389f30d7d 0x27ce13289f48d7f) (w 0x29f6435851d1111 0x202a53fc94902e9 0xd8a540c8050a2e 0x26042994a8386f6)) (q (w 0x2a1620785369303 0x25ea39ac7090e69 0xea41f74a8782ae 0xa844b083289513) (w 0x2a3653484e09517 0x2a3e29180a5022d 0xaba548c5790a9d 0x1d3c3304a9384e2))) (q (q (w 0x2a5e4708532952b 0x133454cc9990eb5 0x144c2748a9b8c46 0xe3c1cb86be953b) (w 0xe0c1bc8580953f 0xa844b3811a9543 0x2a8e186832492cf 0x72552c5bf0b49)) (q (w 0x25bc29b4aa786fe 0x2a5437b496f88fa 0x10ee21d86be8def 0x12d625c84b50685) (w 0x49254ac0df022d 0x11141d54aa982a2 0x740404aab8686 0x2abe1b08490955b)))) (q (q (q (w 0x8da558c4e909a1 0x1d6c3114a3f947e 0x133c4a185329567 0x3540e1801a9287) (w 0x18e435886d6956b 0x49a55bc007073e 0x1cd43834ab982aa 0x1cd61d188c48e0f)) (q (w 0x5d42c4824b0bbd 0xcdc36286ff0ce2 0x188422b82850616 0x2aee397874b0c36) (w 0x4a255ec0bf0251 0x201c02f8abf8182 0x2b062938515146e 0x2b0e18386010c39))) (q (q (w 0x2b162c3840d0bb9 0xca2563c05f1551 0x1acc12585df0366 0x2b042994ac98e5e) (w 0x162c19b84f31576 0x1d2437f871b0d8a 0xc2c0ba866b0ce2 0x1dac194832704fe)) (q (w 0x1024207840d100a 0x200c2ef85e10806 0x1c04359880d0fce 0x2522565cac90e5e) (w 0x2b24299817508ae 0x1c0440687e71006 0x1d2c30d840d0812 0x2014207876b1582))))) (q (q (q (q (w 0x2aa44d649498806 0x28dc540862100be 0xc1c31049ad8a4e 0x22cc4d685351292) (w 0x25263a587011596 0x26b629b899707bd 0x1772540c2f905e5 0x164c2be4ac18806)) (q (w 0x4dc3c64ac98336 0x188c3b086ec9597 0x2a5a566c47d0ec3 0x13a454b4acf89f6) (w 0x1d343a7875a95a3 0x1d6e30d86230e9b 0x1872363c6c7066d 0x4ac0914ad38e96))) (q (q (w 0x1d5c46e853095ab 0x1bb638486ec8eaf 0x1d36311874d0c41 0x1d8a46ec0ad1599) (w 0x188c1748acd8c8a 0x2b5e09187ca85d3 0x1a8256cc12b0249 0xa843b186a18d7a)) (q (w 0xc0c17246bd8c46 0x2b760ab812295b7 0x1f2a56fc6a10549 0xfba570c76b00be) (w 0x100c2f04ae386ce 0x2b9e056811695cb 0xcda47bc8f70c45 0xd8c2bd46c38d86)))) (q (q (q (w 0x15ec477858295d3 0x2dc56587ca91df 0x6ec2cd4acb8182 0x2bb607484d095d7) (w 0x188a362c6c5066d 0x6b42c64aef8a3e 0x2b82578c56b0ae2 0x188a570c13d029a)) (q (w 0x4f449947578eae 0x14da499c46f0256 0x1c2437d46478c8e 0x2b3656686228df7) (w 0x11b2579c0ad0541 0xeac2d84af58136 0x2be656682e495ef 0x14d257dcae107e5))) (q (q (w 0x237e2748aef11be 0x2a663118a99099d 0x22d2577c34d07bd 0xd842434afd869a) (w 0x2c061a283e295ff 0x27c399848f0db6 0x1b6e31186670ebe 0x181a581c2bd0651)) (q (w 0x158c30246078ac6 0x166e2af859a8c0b 0x17522cec55f0b39 0x5b40ee45d58ac2) (w 0xd66196835883bb 0xe7a1d0c32f0741 0xcbc1ce439f865e 0x77e0b681de873b)))))) (q (q (q (q (q (w 0x16322c5c5570b15 0x5bc136458d8aae 0x172e2ac85ca84db 0x76a221c3310885) (w 0x5ac0ca41db82da 0x64e0b58192832b 0xd521abc32d06ad 0x5c42a64355865a)) (q (w 0x24a628c89288a9b 0x271a4abc95712f9 0x147c46149c7816e 0x2ac62898ab09187) (w 0x1a9a48ac5191229 0xcbc55b46a78ffa 0x27de0b689f6956f 0x2a7a4b7c51512dd))) (q (q (w 0x145c4d64a9f865e 0x2b462898ad0935b 0x250a21dc3310875 0x146446f49438a26) (w 0x18de31b800691bf 0x1a31cc639000d 0x18cc00346318c62 0x1e31a80068c67)) (q (w 0x5d231ac66902e9 0x19b40ba46698cd6 0x19b633781748cd7 0x7fa0bac67102e9) (w 0x1b0419b41ff8d06 0xdde3678376866f 0x188a337c7630c45 0x1d3c32d46238ebe)))) (q (q (q (w 0xdde3a283768cb7 0x19720ffc73303fd 0x1d1c386465d8e12 0x1a0e3a386c88ce3) (w 0x19d2328c7470ca1 0x1d1c33d46758e8e 0x1b063a486d28cf7 0x19a2318c7490c61)) (q (w 0x1d2419b46698e92 0x18ce3a18632866f 0x1b0a335c7430cd5 0x1cb400346c38e86) (w 0x19b6396866c800f 0x18da32bc6ff0cad 0x1bfc36246378dfe 0x196635886588d8b))) (q (q (w 0x1a92340c6b10d01 0x1ac431c46a58d62 0x1554199854c8c73 0x15462ae85508a9b) (w 0x2b9a358c95312ad 0x148c46e46c98a46 0x1b4e1a283ee8d9f 0x134c23f811507c9)) (q (w 0x188c4cc86eb1282 0x2bba37fcab30eba 0x38c56d4709872a 0x1cb617f83248e1b) (w 0x29ea399c37114fd 0x80c0f547438116 0x1d1e17b82f10e8b 0x187a3a4c8db0d65))))) (q (q (q (q (w 0x1d3e46d874b124e 0x17823afc8f70bc1 0xe8c57147638c82 0x255e07086c891bb) (w 0x188a56dc3af07dd 0x204c40a8aa50e4e 0x2bbe055863895cf 0xc2c31d4b058236)) (q (w 0xd3c1a386be960f 0xc0432083269613 0x2c363a483289617 0x1b923b1c763064d) (w 0x27c0904b0f8c72 0x2c4e0e88a7e9623 0x204c40a85bf0e99 0x23b613188ec8e9b))) (q (q (w 0xe723afc5bf0ebd 0x10e426d4b158056 0x45a58cc47b162f 0x187a58dc9050c86) (w 0xd441f14b1d92e2 0x2a7c26840438086 0x1aec1924b1f8a3a 0x2c8e3a483249643)) (q (w 0xf9258ecb1d1565 0x1aec1954b259282 0x17c4267432b8eaa 0x187a593c61f0e1a) (w 0x98c2fc4b298be2 0x1d3e559874f0e76 0x1752539ca73091d 0x16c42dd8b2b840e)))) (q (q (q (w 0x2cbe04f848e965b 0x242a598c0a708f5 0xd1c54f490b84c6 0x1c7259ac34f1667) (w 0x112426d4b378d8a 0x2cee1d484dc9673 0x35a59ec44509b5 0x171c53f4b3f8036)) (q (w 0x98c2fb4b418b92 0x23de47b85dc9687 0xd5a5a2c5bf0bb9 0x135a5a3c6390d9a) (w 0x11fc1ef8439071a 0x1d7448286eb0dba 0x2d2e1d48b2c9693 0x23025a6c4390915))) (q (q (w 0x38c5934b4f8602 0x189c40b4b2789e2 0x1d0e046874296a3 0x14c254dc3951535) (w 0x24ec23c84cd07ae 0x2acc48286eb1332 0x100c3ab4b538eba 0x2d4e2208b528eaf)) (q (w 0x17ea5aac0bb0915 0x52c1924b578a92 0x2d6e2df861a96b3 0x121a499c9330f19) (w 0x2d7e2478b5d8116 0x2c6c08c8009163d 0x5543d687cb01c2 0x14d4202876b02b6)))))))) (q (q (q (q (q (q (q (w 0x2c7e3f3880d0256 0x15ea2e5c72b0b95 0x24ca395c35f0b22 0xd7c2bd49338296) (w 0xee41da83de96c3 0x94004863896c7 0x9b25b2c3e307be 0x286c26d4b678532)) (q (w 0x2dae22185f496d3 0x2db62e683a70b61 0xe825b7c44b09ad 0x2dc61f183df004a) (w 0x2dce1df83b50b49 0x2daa5bac63b0e3d 0x5c0e44b0f961e 0x160c1be857c8393))) (q (q (w 0x1a6e34d811696ef 0x13725bcc6b30651 0x2df62808b7b874e 0x2a7a5bfc0ab08fd) (w 0xd3423c4b818156 0x2e1604687469707 0x2d325c3c35f16bd 0xe3426e4b89813e)) (q (w 0x36404180da9717 0x264e49d8992971b 0x27c1f1803d0241 0xd343118b491282) (w 0x2e463128816971f 0x17742f081b10b15 0x153421c85f50c26 0x19c438e8b8f09b6)))) (q (q (q (w 0x1eb44bb86c5029e 0x125c27d84f70f1a 0x14dc29a8499092a 0x241439e89cd1276) (w 0x2054201875d0c46 0x202c401880d1722 0x4825c7c59f0f96 0xe341f0803d0116)) (q (w 0x250409584db09ba 0x2e4440a84030c46 0x2e3e3e5880b171e 0x205420189931209) (w 0x14141a149939722 0x25ec3e54b938a0e 0xf3c5954b958256 0x1e32595c5b10b76))) (q (q (w 0x20543ab8499172a 0x2e3c27189931722 0x19f40ee49939016 0x112c26d4b8f8cd6) (w 0x2b2e5658122972b 0x2e4440a840312fd 0x201c5ca84e3172f 0x1f2a5ccc80b1326)) (q (w 0x2b2e09588071596 0x264e40589931732 0x2e665b886d112ed 0x2bf424b834d076a) (w 0x20225cdc4550806 0x2cdc2c549939326 0x6c41ba84f309ee 0x17742f085350a6e))))) (q (q (q (q (w 0x188c48289cd1276 0xf8436c85e0966f 0xe340a8803d1166 0x1b6626e81230252) (w 0x100c5cec5bf166d 0x20342b28625102a 0x2e7e40988171006 0x2da25d0c6130b49)) (q (w 0x2e842fa4ba382a2 0x136c26e8439071a 0x100c5c888149743 0x24ec5d08535174b) (w 0x2acc482873d0e46 0x2e7c408854b0eba 0x1e325cfc8131012 0x30405988070932))) (q (q (w 0x2e7c4054ba78246 0x189440a4b9f9326 0x1b625d5c4031753 0x5143d646d992f2) (w 0x20542df87cb0db2 0x2e9440b86251026 0x25e601e83e28db3 0xf8c5d2c03d0249)) (q (w 0x17742c2857b068a 0x273431288150b7e 0x2e7a5d6c12b1282 0x264c40588090db2) (w 0x2e7e0cf857c8db3 0x241449d8bad0a69 0x205c40987cb0c46 0x2eb627188171756)))) (q (q (q (w 0x2b2c092834d12f1 0x2e5c5d5812b0f96 0x2eb440886231282 0x154436c84e3102e) (w 0x2c0236cc80b1326 0x25e6094848f007a 0x264e25784a50685 0x44c29b8b9b0a69)) (q (w 0x167c1a68b4907c6 0x241449d86231282 0x112c2434acb8806 0x4dc29b4b01868a) (w 0x2d2625984930f1a 0x15345b884710be9 0x184c4bb86710da2 0x235429a8495092e))) (q (q (w 0x1cf44a0893b0b8e 0x1d743118905166e 0x15ea338c13d0806 0xd0c1a28b978b2a) (w 0x16c41c683a7116a 0x2e6c2a48b0e9737 0x14c29a84f30c26 0x250449d85bd009a)) (q (w 0x241459b86db0e7a 0x100c2b2875d0c46 0x2c3e2ca8b608db7 0x20344078b3d0db5) (w 0x202436c87e71006 0x1b6e403880b102e 0x1b6c4c983a716dd 0x205409e8671100e)))))) (q (q (q (q (q (w 0x200c406880f0c4a 0x20242cf86d91016 0x14c2338c8170aca 0x2ba236dc4f3092a) (w 0xd0a59ec57b06f6 0x2ea25b0c4bd096e 0x205c401880d1596 0x2c041ef4acb9012)) (q (w 0x91c31d4b01871a 0x17742f086c70b12 0x200c4068ac51586 0x2c042d84ac38fce) (w 0x13cc27b8ac30b7a 0x2acc4b8813d0a6a 0x24ec31189cd1282 0x189440a8403120a))) (q (q (w 0x20542018b49102e 0x205c56588070c4a 0x153c40486d91016 0x19c440889051276) (w 0x119c1e588b68ce3 0x24ec09e8534916f 0x2e4440a8403120a 0x1b6433884e31016)) (q (w 0x203409e8b368ce3 0xc92561c5651006 0x16fc5614acb8602 0x205c31288150806) (w 0x2d2618083269603 0x17da580cb011025 0x18ec0ed860104d2 0x2e6e3f3880d0d02)))) (q (q (q (w 0x1b1c27985ff0c35 0x17840f885891736 0xe4456285a70bba 0x2b9c20185bf0732) (w 0x152c401880d102a 0x1cf446d874b0e5e 0x204c55987230eba 0x205c58088110c4a)) (q (w 0x186e33886d91016 0x1b5a338c5d90c41 0x2dc402680530c72 0x76a36cc34d07c6) (w 0x17d2580c6350cf6 0x186a5cdc75d0e7a 0x1f2a30dc8170c4e 0x14d458f813d174e))) (q (q (w 0x241438086430df6 0x189440a840311b6 0x125c24a84990f1a 0x186c274881716a6) (w 0x9d415a4b1f9016 0x25fa5d3c0c316a7 0x189440a84031266 0x13a440b8b1f100e)) (q (w 0x181a30dc80b0c36 0x2c2c2f14b1f8522 0x186e5a8861a9617 0x16e25d4c5490b65) (w 0x1c8455245b9871a 0x2eb621f8a9e9757 0x2ebe30785750565 0x1d863b084411705))))) (q (q (q (q (w 0xd0a5c1c0a3022d 0x100c5a24bb18796 0x4f409287ca9767 0xe343694bb58256) (w 0x2ede2208a9d08f2 0x1372593c303164d 0x43c56b4bb99656 0x11ec2678ad7813e)) (q (w 0x2eee09586ed0df6 0x1bb429883f9176d 0x2ede46d89050e02 0x4925dec3610af5) (w 0x1f2c3b58bbf80be 0x2f0609581370292 0x23aa5e1c02b1495 0x2eec54b4bc588be))) (q (q (w 0xe8c26e4bbb920a 0x2eee2208bba978f 0x2f26249893315a1 0x2adc366833506ad) (w 0x133c00880290c72 0x2f2e23d8479099a 0x124c5e48bbb100d 0x12f45c98ba29777)) (q (w 0x1e343d687cb0ed6 0x2f040a2813d029a 0x2eec4048a97101e 0x202c30d88050926) (w 0x2eee06089c49747 0x1a3a5e0c20703d1 0xe7a127c24f0cd2 0x11fa1cfc9770da2)))) (q (q (q (w 0x4ac1f7834515ae 0x2b5e24c8b308d1f 0xbc2598c36116bd 0x10e42458bc98112) (w 0x200417c86150e9e 0x2aec2ec8b49064e 0x1c0429a840d0812 0x19bc56888db0d76)) (q (w 0x20344998b311022 0x186c40287e71006 0x189440a8ba31016 0x10241cf474f9012) (w 0x133c34780290a6a 0x125c24a8701071a 0x236c54e86eb1332 0x20343ae8ab3176e))) (q (q (w 0x110430d88051006 0x20065708bb48d1f 0x17f4570c2b70c21 0x20542cf868e976b) (w 0x2bec4a4468f8c4a 0x236c54e830b071a 0x1a3c409874d0b7e 0x189440a861b100a)) (q (w 0x200429a468f8882 0x186c40288db0e02 0x1d3c403868f07f2 0x2bfa347c80b1012) (w 0x2864409474f8896 0x102455d85bd0b7e 0x2a5c3808535081a 0x2034408854f11b6))))))) (q (q (q (q (q (q (w 0x186c40287e71006 0xfe44bf4a19902a 0x24cc3a78a189577 0x1d3e312861b100a) (w 0x24ce08c80dd1609 0x17c5c987cb0f5a 0x10243b586c709ba 0x125c24a8535081e)) (q (w 0x236c54b88fb0e02 0x200c406880f0cde 0xfcc01e88070fce 0x2ee250cc61b100a) (w 0xd7450c4afb8752 0x20141d483ef1002 0x1d3c31288150c36 0xc2c40089488e9f))) (q (q (w 0x204c3a685bf11b6 0x1d3640a861b100a 0x153c4008abb0e9d 0x1894347874d15f6) (w 0x2e8c405861b100a 0x1d365c984dc8d1f 0x1d3e30082670bed 0x11ec23c801106ad)) (q (w 0x28662208bca9293 0x2f1255dc35b16bd 0x112c4754ba388ce 0x11140618aae976f) (w 0xe1c1d18343033e 0x6ec4078b31129a 0x25604a808e901f 0x122a5e2c3370d95)))) (q (q (q (w 0x1a3c40b4bcb816e 0x91c125863a8d1f 0x2f3e056811a979b 0xd5a5e8c38d07e5) (w 0xf145324bd3801a 0x241437d84d097ab 0x23161d288c497af 0x284a5ecc3a507dd)) (q (w 0x23243854a13882a 0xce419f84be9193 0x2f6e05688c2897f 0x2862537c3c514dd) (w 0x14cc38086e70dea 0x177438385368dcf 0x160c2c2880f07f2 0x2f0a407c361177a))) (q (q (w 0x1c8c4e685a7158a 0x152c559862315ce 0x16fc30d8803101a 0x199a50cc813102a) (w 0x1d74375847d17a6 0x1b1c4bb868315de 0x13dc2798529081a 0x163e2c78bbc95cf)) (q (w 0x2bbe24883ed09b1 0x2cea5e1c34513d5 0x1a3c274880909c6 0x2f4e30d88051016) (w 0x28642df880f1021 0x20145e988130aa2 0x202427b84f30c36 0x2054405868f09d2))))) (q (q (q (q (w 0x28645988810901f 0x138c4078493176e 0x13a440484f709e6 0x186c402880b0d1e) (w 0xd5c58b8478901f 0x2b9c4bb80010d06 0x200c4068537081a 0x13dc27984e30fce)) (q (w 0x202c34784e91012 0x1bb446d87010c36 0x14a456147e7920a 0x28642df88110fce) (w 0x203c4038b3b1026 0x138c30d8805102a 0x13a440484f709e6 0x1f9e5c8880b0d1e))) (q (q (w 0x28642df840f166d 0x204c401880d102a 0x20460ec85aa901f 0x202450cc4e31729) (w 0x2b0e405868f09d2 0x17c0a88b1108f5 0x203c482876b0dda 0x201c5c8861b100a)) (q (w 0xea426d84391586 0x201440484e309ba 0x1eb43f387cb0c36 0x13a427984f709f6) (w 0x2e823b5c80b0d1e 0x152c55987230e76 0x138c26e83a91026 0x202c34784e91012)))) (q (q (q (w 0x20523d6c61b100a 0x14a440b8625173a 0xea440987ad0ed6 0x138c401880d09ba) (w 0x202c34784e91012 0x41a347c61b100a 0x23ba3b5c09102b6 0x2e5a3d6c57b070e)) (q (w 0x200434747cb86ba 0x186e30d88051016 0x11e2347c44108f5 0x2d4430d47e78882) (w 0x1334374847e8c37 0x98c15646e98882 0x201605189669003 0x2bf2406c64505cd))) (q (q (w 0x17c093480f871a 0xe1c0e0859c9027 0x259e07184ce902b 0x2b0e31a867b03bd) (w 0x52c3e680b30f1d 0x138c54b4ae7827a 0x1264568882109b6 0x304059881f0f1e)) (q (w 0x17c5078b118116 0x206258bcae70a4e 0x2d4617c8b3785e6 0x7e41de84590501) (w 0x7e607b80f5035e 0x4f43e68ae70245 0x2d245a842818256 0x53c4bd4459864e)))))) (q (q (q (q (q (w 0x2d460e5822295cf 0x11625c8c4ad091d 0x116635d868d16a2 0x20ba5cbc5210cdd) (w 0x11643374b9d8c4e 0x2ede11f803d1743 0x2e7441182810a2a 0x2f7617f88c097a7)) (q (w 0x2cda5efc625105d 0x88c17c82ff0396 0x1c2c35d868d064e 0x1e3c3d784990a6e) (w 0x100c091815502a2 0x9042908281162e 0x17c40e8bdf105a 0x2c5e5e9876d007a))) (q (q (w 0x2c5c59bcb9d1045 0x101414088e2962f 0x1eba5e9cb370a42 0x1aec5738327061a) (w 0xa0424c8b970f1e 0x189c4168823049a 0x24dc5e9882f0c4a 0x2c5c3ff805d0eda)) (q (w 0x12441f684e0962f 0x144c4108b978896 0x1b40348ad5176e 0x2c5c40f80c1042e) (w 0x2f4e5ef882c976f 0xc3427d89810482 0xa0409181510f5e 0x2edc3b6805f141e)))) (q (q (q (w 0x149c58b881f0182 0x1db411f8ba0941f 0x2084289812b007a 0x124c24581230896) (w 0x283c58b881f0182 0x116438585349743 0x189441682410806 0x20743d784eb105e)) (q (w 0x144c5d0805f02a2 0x112c09188210256 0xf450784930916 0x2cdc58b881f0182) (w 0x124c1a2864688b3 0x191e28b848b0922 0x2382507c1e705ed 0x238622c89370a2e))) (q (q (w 0x23845d0c4e90a69 0x2b54323844b1042 0x24dc01e8517080a 0x1ffc060805d0eda) (w 0x2cdc58b881f08b2 0x13a449f8b4888b3 0x238618186208fff 0x24de2ec84fb0c41)) (q (w 0x4a428a80c1103d 0x24fe5ce882308b2 0x4940958b110251 0x2e74411893f08b2) (w 0x2c463208a5a927f 0x187a58bc0e50c71 0x2ede18383250506 0x2f8611d823d0c69))))) (q (q (q (q (w 0xd0a5f1c0e70c6d 0xc92284c50b0a12 0x5d25f2c2fb057e 0x231a5f3c23b047a) (w 0xa2417b4be9874a 0x18944164beb85e6 0x2fbe0f382f297db 0x4a25f8c2530465)) (q (w 0x68c11b4bf38166 0x24fc3e64bf5947e 0x2fe60128ab697ef 0x281611a8a05046d) (w 0x15f25fdc2590469 0x18c1fa4bfd8332 0x16cc1e383aa97ff 0x265c1f04c018b76))) (q (q (w 0x1f40df8aa69807 0x25c0834aa780f6 0x301e0dd81a2980b 0x462604c1990461) (w 0xd0a605c0e10a3e 0x1ce42fd4c0d86ba 0x2254259879a8e73 0x264c44a4c0f857a)) (q (w 0x304e4c987e49823 0xc9a60ac5510b05 0x135c48c4c1785f2 0x306631287e489af) (w 0xd0c60dc46709b5 0x307e6098486983b 0x25f2610c1850449 0xbc43e74c238186)))) (q (q (q (w 0x270460f897c984b 0x135e45b84d6983f 0x307c1d18c2787de 0x23d44be89c1090e) (w 0x138448c4c1f9232 0xbe41818c249853 0x30643f185bf13d2 0x1ea424589bf0112)) (q (w 0x28e42718b9308ce 0xd6c1d18343071a 0x307c48c8c291382 0x246426d88f512fa) (w 0x309620d83ee983f 0x3082614c5fd0c21 0x112c60f4c218d1a 0x25f260fc91912fa))) (q (q (w 0x121a615c9190896 0x30b64758a89116e 0x307c5138c2b09c1 0x16f42f04c1f9232) (w 0x27046098b5e9857 0x25f460f87df06c2 0x304e47a89190746 0x27045af88b716dd)) (q (w 0x25f41b0894d1232 0x307c3ef8c1311ea 0x2bfc252889496df 0x23d44be8b6f0a32) (w 0xe8c26b894c9827 0x15442bd83870686 0xd8457f8c2d1826 0x246447a897d1382))))))))) (q (q (q (q (q (q (q (q (w 0x25f4613848689af 0x304257fc9c111ea 0x246447a8aff0746 0x14644e0897d090e) (w 0x306c2454aff96de 0x2fd451b4c118112 0x28e441c80df1476 0x2dbc28c89b9137e)) (q (w 0x305a51dc2f7145a 0x304e11a82f10472 0x304c41c80df1429 0x15c40c2818d146e) (w 0x1c9435d86450e26 0x28ec0e585ab0e52 0x1384516838d07da 0x122c3dd8c23025a))) (q (q (w 0x14641a284670a0a 0x26e44df8a3916de 0x30444e3873109ae 0x25f448c88f515fe) (w 0x138226bc91909b6 0x135e48c84d7144e 0x1382392c6251129 0xd6c26b83430746)) (q (w 0x24644e0897d15fe 0x1a3411144d791ea 0x246422584d68e53 0x28c44f844d792fa) (w 0x135c10b86b100c6 0xdec5348c1c8e63 0x112c060848b0922 0x18c4f882170d62)))) (q (q (q (w 0x1cc6398888d09ae 0xc6247ac2bd1465 0x25f610489198512 0x224a4dcc2ff11e9) (w 0x16a40b485bf04b2 0x138426d838d01f6 0xa8c0c282350116 0x1a5c39081cb1122)) (q (w 0x1acc17b82f1141e 0xaf447a832504c6 0x2cc3cd809f0256 0x135c39888390252) (w 0x26fc05f893e937f 0x26fe26b87310252 0x270609480c109ad 0x135c39889bf1222))) (q (q (w 0x270639889c0937f 0x4a250ac2bd1515 0x26fc17c8a279792 0x26fe41c873109ae) (w 0x1cc44df812509ad 0x13742308bb0937f 0x28ce1bc8a2d89c2 0x72c11982391691)) (q (w 0x1c9444985bf0b52 0x1a7434b87270d66 0x28140c2826b054a 0x27c1c68a251122) (w 0x4ac05f88230182 0x135c4df82d7024a 0x4a404584e10e62 0xaba34ec73109ae))))) (q (q (q (q (w 0x276c1fa4731859a 0xfd24edca77137f 0x270448848f191e2 0x135a34ec4d70d3a) (w 0x30409149c1957e 0x288c51cc4d7146f 0x29a62258a569477 0x216a53bc1f313e9)) (q (w 0x1a7428a85171382 0x5a42598a109517 0x284628a851710b6 0x284457fcb9309b5) (w 0xdec28b886313e2 0x47c22584910916 0x216c26b8a8b00ba 0x27c434e85150a2e))) (q (q (w 0x2a3460e4a119476 0x9345888b489517 0x2ec60ce82b296df 0x2844608c0631579) (w 0xbc441a4c1389ae 0x16aa60bc2f90602 0xe3430f88770bde 0x138427181cb03ce)) (q (w 0x1c844b884db05ee 0x9ac35986b5106a 0x1abc60b88f5064a 0x207c04f81250256) (w 0x1e5c04580891826 0x284403181290166 0x2afc34e851509ae 0x1abe26b8a1100c6)))) (q (q (q (w 0x30426b89891421 0x145428986af10da 0x244234ec4d70d3a 0x6ec0cf46af9472) (w 0xa7a0cfc57b0b06 0x75444848f584d6 0xbfc0a183269423 0x303e60788229473)) (q (w 0x1de2466c1471199 0x264426b4c138846 0xea45088838982f 0x88c0e584e105ee) (w 0x51c19486b311a6 0x224045879b057a 0x208c35781230166 0x1de411f803d182e))) (q (q (w 0x1a7440584d700be 0x288a508c4d7024a 0x284626b8a11146e 0x16c260dc19f111d) (w 0x135a5e0c5bb1782 0x3043cb4c1d8246 0x308e1b08582983f 0x88c0e581d513dd)) (q (w 0xca443b86b311a6 0x1dd4270823f0752 0xaf4060808b0d62 0xf450885150296) (w 0x24fc357808900be 0x1abe26b8a3b182e 0x145435780b3183d 0x1abe60e84d71422)))))) (q (q (q (q (q (w 0x1ac61fb8a3307e5 0x1abe26b86af0249 0x202a4f7c361033d 0x27d2508c69d0482) (w 0x16da0c4c18f0312 0x19ec31a4a338b7a 0xcb45e283549477 0x305e0798168978b)) (q (w 0x88260ec3cb086d 0x144c3bb4c1f8d1a 0x144c3cc4c278ef2 0x144c4044c2d8f36) (w 0x2ef444c48099016 0x2c0a405c55d0abe 0x144c4104b038482 0x1a744044c2f9046))) (q (q (w 0x29844788aae9013 0x120447948f186c2 0x1a14110448188be 0x225428988888d0b) (w 0xccc2aa89f49863 0x30d61b085809867 0x30de43185171119 0x30e61c3837d091d)) (q (w 0x30ee3598697053d 0x1cec2d589d90bf5 0x152c50b86870e46 0x285e10885d493b3) (w 0x1abc26b811f14d1 0x2a2a61ec9f11382 0x2a2e248848b06be 0x30dc61e8c3f8896)))) (q (q (q (w 0x135c4e0811f13e2 0xbe44ff49f18d5e 0x47c5cb4c378396 0x135c4e089f10d5e) (w 0x310611f8808987b 0xbc4259808d0915 0xaf452282f9185a 0x30c44f38b49064e)) (q (w 0x63411288d30d66 0x1abc08f803d0256 0x17c6138c411012 0x30f426b89c113e2) (w 0x12441f68bc0985b 0x29ec13a808d0a9e 0x1a745238c2d08b2 0x135c4f886af023e))) (q (q (w 0x18aa618c9c1187a 0x18241a18bd90bce 0x2cc42c0845f1872 0x47c6188361155e) (w 0x257c4f886af09ae 0x30522f3cc3d1382 0x754500495f86c2 0x116453d8275148a)) (q (w 0x29244af8a47185a 0x30f44048c270bce 0x47c01e812b0d3a 0x27044f8805f0d5e) (w 0x8fc5a4445989ae 0x17c6208c268bcf 0x257e4f884d71382 0x30b617b8c3705e1))))) (q (q (q (q (w 0x15242fd826b148a 0x4ac34e8295033e 0x2abc046843906c2 0x1abc26b811f13e2) (w 0x257c11286870e76 0xf44048459030a 0xadc495495f9382 0x2344af8c2f055e)) (q (w 0x61401e812b155e 0x2024357811f08b2 0x27044f8805f184e 0x2f04524495f89ae) (w 0x291c0c285710a96 0xfb41a2854f04ea 0x69453d808d0922 0x47c22c869d12be))) (q (q (w 0x27044f886af09ae 0x1a346208224834b 0x202461381a50e2e 0x11640c2805f007a) (w 0x2e5c26b89c113e2 0x135c4e0811f13e2 0x1a744ac41a58d5e 0x28cc2f04459834a)) (q (w 0x72c43b89cd144a 0x179c5008b6f0d6e 0x90c0d286af0256 0x1c5e207851508b2) (w 0x42a404c08b0251 0x1c5c4c14959810e 0x20242704717834a 0x270604482f692bf)))) (q (q (q (w 0x1cdc34682230396 0x257c1d4887714b6 0x135c09484591446 0x145438b81a51222) (w 0x1c5e20784590486 0xad415b81851255 0x4ac270808d055e 0xad413a88348e6f)) (q (w 0x894111818503aa 0x234c3978a5a9257 0xea443b892b12bf 0x24ae08f82430e6e) (w 0x21dc207824312bd 0xfb42c149f18a2a 0xbdc046855109c2 0x6140c681cb10ea))) (q (q (w 0x14544f882250446 0x23461649f18486 0x4ac4f88a2509c2 0x1c5c121892b103e) (w 0x288c4888459081e 0x69428a84d70d5e 0x17840e58a3293e3 0x1cfc34689cd0446)) (q (w 0x10e413585fb0e82 0x28945e084e10a92 0x260c22c89110d3a 0x257c111473f834a) (w 0x260c39f887703aa 0x1c5c495881f13e2 0x1abc26b8243081e 0x11640d289111446))))))) (q (q (q (q (q (q (w 0xfe42f047178a2a 0x16dc1f985bd0e7f 0x7544e68877144a 0xc9c4ff86b70396) (w 0x288c357812b05fe 0x24ae22c8241034a 0x257e5118a250d61 0x27c60d2891110e6)) (q (w 0x98c4698b5105ed 0x9045818a150d66 0x280405f881e9403 0x24ac41a8129013e) (w 0x5540a887970f6e 0x135c38b877500be 0x69451186af0256 0x2f2238bc51508b2))) (q (q (w 0x4a44e081290e8a 0xf428a89f10d3a 0x296a495c4d70e2e 0x257c48849c1881e) (w 0x1704619495f834a 0x2c0c3802104ca 0xb9c17185a90b56 0x234c47287210442)) (q (w 0x207c18083270d66 0x4ac358838d157a 0x7543f789111446 0x1c5c01e895f10ee) (w 0x904495898310e6 0x135c35784590a2a 0x1b460b4717834a 0x192c32a805901de)))) (q (q (q (w 0x16631880070172 0x288a325c3f917a1 0x22340d289110d62 0x24ae0e58a2a90e7) (w 0x224451285b710e6 0x11640d285bd0b7e 0x23d2439c7171422 0x1c742c582bb030e)) (q (w 0x116c1dc83730d8a 0x188430e85e10bbe 0x213422c856510e6 0x1acc34b88d31116) (w 0x1adc4e686b512e2 0x1abc0958a11064e 0x2242439c7170602 0x8940ea803d12be))) (q (q (w 0x234c44684590442 0x1c5c50883270d66 0x27c618086af0256 0x27c40c68873111d) (w 0x1c5c411871708b2 0x2c02c812890e7 0x884173803d0042 0x13144a9810d0446)) (q (w 0x213422c81a51222 0x234c26b88730fe6 0x284419386b311ca 0xc04357812b0e2e) (w 0x17c39b877880b3 0xfe41f9803d023e 0x28942db85bd0bc2 0x1640e581d51122))))) (q (q (q (q (w 0x4ac19386b7139a 0x6944888a230d5e 0xc0438b8a1108b2 0xab202cc4d710e6) (w 0x1cde159811f8112 0x21ce045808d055d 0x257c0f5495389b6 0x72c10189ff007a)) (q (w 0x9d417882f705f2 0x1164357812b0d3a 0x260c38b8a11111a 0x306a4f8c1a500b2) (w 0xfb4448855113b2 0x2340e584e10752 0x1a7417882f304c6 0x244402c898308b2))) (q (q (w 0x288c01e89f11046 0x27a24ecc717034a 0x67c447854b0b7e 0xfb427188910aa2) (w 0x138426d838d0752 0x27c4488869d011a 0xbe438b81a51446 0x72c4ff491193b2)) (q (w 0x276417c891105ee 0x1164357812b007a 0x1644c187171422 0x1d1417b4459834a) (w 0x22344af869d0112 0x260c22c81290e2e 0x2f240d284d700b2 0x1644c184590252)))) (q (q (q (w 0x224a02cc1a509ae 0x1640d288790a2a 0x11660c6888e80b3 0x16431285151129) (w 0x69402c862510f6 0x6960c2822080b3 0x16428d86271111 0x1a7613589b889af)) (q (w 0xd9a357c62700b1 0x18a402c471786fa 0x24461bd83668e8b 0xb6016802f13e9) (w 0x16ea017c54b0bed 0x1da24afc5b3078e 0x1dca4c1c04900ae 0x260e4c187d3008a))) (q (q (w 0x199a4dcc34d07c5 0x116441149d980ae 0x100c601853688b3 0x27fe056847a93e3) (w 0x1f12508c30d0f75 0x285642187e301be 0xf82511c5cf0b65 0xd341f24a258806)) (q (w 0xbca515c8691152 0x285e4af85b3142e 0xc04519ca430cdd 0x76c31b867e9487) (w 0x1f743398182948b 0x29263ee8182948f 0x50c278832b14a5 0x2ddc1b1432b861a)))))) (q (q (q (q (q (w 0x2dbe14682ee96a3 0x300e0de81b70461 0x281260bc3450b05 0xbca60dc23703c6) (w 0x2dba613c1e1147a 0x103c4344b6f850e 0x6740344c2f880a 0x189c4224c3194ae)) (q (w 0x30f61ca83de986f 0x79c22589e3157d 0xd1459286f893c7 0x111c1a146f9899a) (w 0x2c960348128957f 0x310627484fb0f71 0x20a2621c08905d9 0x79c6004c458a96))) (q (q (w 0x311e0f385ba9803 0x157419e855f15d1 0x286e50d89e095d3 0x312619c833b0a1d) (w 0xbc24e7cc41139d 0x1f82625c4e1011a 0x10ac1a14c4d8b7e 0x78c5114c4f884e)) (q (w 0x10ce19f843298a3 0x34a629c4030a69 0x9ec5b34c558032 0x241436e83e096cf) (w 0x1f5a62bc51d072a 0xe542684c59872a 0x10b6216834298b7 0x23da62ec36516bd)))) (q (q (q (w 0x7542d348f78b7e 0x318627487d698bf 0x285a631c5970af9 0xea41f94c658c4a) (w 0x108403083f298cf 0xc540be831698d3 0x52c15e8b0c862b 0x152c4748622862f)) (q (w 0x2c360718bd691d3 0x2f5e3d384991129 0x21ea635c44109a5 0x126442d4bd797ae) (w 0x12643d14c6d8f2a 0xe1400d4c6f9122 0x107c217898298e3 0x7040dd82349307))) (q (q (w 0xce41d788b88377 0x4b60968b8298e7 0x26a25c1c0bf1391 0x26a623d847d069a) (w 0x31d627184db139d 0x19d419b80030329 0x6b42c587190e36 0x5343ec40038aae)) (q (w 0x20720d6c91d0ed2 0x36a48ec82d0806 0x15c40e4c778132 0x31ee2348b1e98f3) (w 0x2bb2575c55f15d5 0xc3c6024aed8a3e 0x27fe29189fe980b 0x1c22347c51b0d1d))))) (q (q (q (q (w 0x145436d47098a3a 0x244e28f89128db7 0x24125e7c523179d 0x5c46194c7d8a32) (w 0xe7e197839e9867 0x29123b0c51d0ec1 0x4fc34e4a4582da 0x237619c88dc8d3b)) (q (w 0x1ffa5a0c5591681 0x5ac0c447ff8a26 0x2c162918b048313 0x1b6237fc5250dfd) (w 0x144c37346d98a4a 0x2b5e28a8ad68dcf 0x2aea3f3c51b0fcd 0x145c51244af895e))) (q (q (w 0x2aee28b8c52944b 0x1d5a4f8c51713e1 0x147454d47578a2e 0x276e03189da9537) (w 0x1ba2195c24d0655 0x193402d46e98a36 0xea46344c538c66 0x320627184da98ff)) (q (w 0x1ac2641c54b0ad9 0x15dc6034c858752 0x1d9c20287b4990f 0x322e1e183aa9913) (w 0x30541b1855116ed 0x32360f18550982b 0x294a647c289055d 0xd9a381c70312e2)))) (q (q (q (w 0x276e4ed8c7398e6 0x32462be8b770b39 0x1cda649c0b90245 0x7a42d94c958336) (w 0x2dd65ba858a992f 0x32663bc840710bd 0xab2490c05d1241 0x257c2ea4c9b84e2)) (q (w 0x22940c14c9d8b66 0x2d465a88582993f 0x21ba615c9cd1855 0x16aa650c87d0d1e) (w 0x78c1184ca3872a 0x329e1e385d2994b 0x60a654c4410be9 0x9bc0c14cab8aba))) (q (q (w 0x118e2318606995b 0x32be3e384f11111 0xac658c1f31601 0x32d606e86389967) (w 0x18e2381c7031575 0xc345294cb78142 0xbcc1888cac9973 0x2f343634cbb85ee)) (q (w 0x32fe31387d8997b 0x2992660c2750559 0x330e245849106f6 0x17da662c27505dd) (w 0x8342d94cc78e76 0xe342704cc9993a 0x333606182ae9997 0x3202667c19d0559)))))))) (q (q (q (q (q (q (q (w 0x33462fc8c818872 0x2ec2669c34d0fa5 0x300c6554cd5818a 0x29ac5984cd796de) (w 0x336e4c6805899b3 0x337624384d507dd 0x207266fc53d00b1 0x1ee2670c865031a)) (q (w 0x7543554ce381be 0x217c1ca887c8d57 0x338e0748ce299cb 0x339e05680a30f2d) (w 0x33a607180e90f51 0x33ae28e851f0fa5 0x1e443e780a51069 0x1e3c052881e99db))) (q (q (w 0x4dc3bc4ce799ce 0x22340c14cef8266 0x226644c818299e3 0xf82679c18d11e9) (w 0x16a2345c2230d16 0x307c3374cf5871a 0x20bc0c688aa983f 0xd3402b83e499ef)) (q (w 0x33ee05682a299f3 0x894110802314ed 0x4b606f812c99fb 0x8824b1c0ad12c5) (w 0x9041934cff8396 0x340e21185ea9a03 0x341615e81350649 0x17962d985e51991)))) (q (q (q (w 0xb8c172802703b9 0xf461e885d49a0f 0x156c0d5828302e9 0x342e02b885e9a13) (w 0x229a686c6ed1941 0xf8c1f0834d072a 0x34460de825e9a1f 0x1f403d81bf04bd)) (q (w 0x234044848a837f 0x29b60be8a6c9a27 0x16f42d085b110ed 0x2d2a2d0c38d0a92) (w 0xfe4201885b11ba 0x90460f48dd90f2 0x189c312805910f2 0x1f5268ac81f031a))) (q (q (w 0x345e095813d1322 0xbe41808bef1069 0x346e27986c49a33 0x492583c307160d) (w 0x1f543ba8d1d80ba 0x347e095813d029a 0x48a690c9cb0f2d 0x79c50b4d239792)) (q (w 0xfcc0e58cf49a4b 0x1f52693c0610466 0xbe4095813d1a46 0x249441a83230652) (w 0x34ae4bd87d49a53 0x1d22696c02303bd 0x21ec3138d2f80b2 0x1a345d282249a63))))) (q (q (q (q (w 0x345c40f818d0cde 0x347c09e88070faa 0x2d025d2cb490256 0x2a7416082bf087e) (w 0x10344e5886d0f2e 0x177c2f185a111ba 0x21bc2b287ef1092 0x236c3978549056e)) (q (w 0x189c02c862510f2 0x72c6324d1790f6 0x349440385690442 0x15a62a4887b0c4a) (w 0x16f42d981cb1a29 0x1a342b485df1a2e 0x16446d872f0cde 0x349440388790c4e))) (q (q (w 0x34a42a4887b0c4a 0x21bc6988ba5106a 0x21dc43d862700b2 0x1d2c338897e8ad3) (w 0x9a45a0467191b6 0x22d40e5836d1486 0x21242de85a10b66 0x250443785490fde)) (q (w 0x21e431380590c46 0x2e622d0c87b0c4a 0x16842ee8ac50ace 0x21c44248afb10b6) (w 0x1643118941139a 0x21dc43688dd10f2 0x21ec312862710de 0x237447185490aca)))) (q (q (q (w 0x13a427b84f310da 0x92c02c85650ce2 0x21bc68f8d25106a 0x9044038d190c4e) (w 0x21ec31288790ad2 0x294a2b3c54910ee 0x1acc1808b490a5a 0x15a63978a5b0e96)) (q (w 0x168627b84f30d8d 0x237642d83f91a4d 0x32722b3c54b0acd 0x2e960f78b418396) (w 0x67408fc11f1761 0x884696822498cb 0x345e313887a9a2b 0x1e5a68dc4f71a35))) (q (q (w 0x4ac0a5813d1a56 0x21bc6978b491a4f 0x264440f4d2b9a2e 0x34be69588349a5b) (w 0x345c699c05911b5 0xb04690881e9a6b 0xc1c185863b0576 0x21c469482b7064e)) (q (w 0x34c4690cd270fde 0x1c4468b886f1a5e 0x201a697c5670a9a 0x34de43c8d250482) (w 0xc9413d8acd1a0d 0x91c5e688071a3e 0x16443788790482 0x1fbc43886270c4a)))))) (q (q (q (q (q (w 0x21ec566c3010d02 0x34bc2b3854d0e22 0x189443d4d399a62 0x34e441a8d371a77) (w 0x34be69788770a92 0x34ca696cd2d0fa9 0x15a44374d338c4e 0x21ec69bc6271a66)) (q (w 0xdd44714d399a5e 0x2f342d0840d11ee 0x294c30e83250506 0x164437874b1a3e) (w 0x21c442486271a66 0x90440385bf0fde 0x21e469c887b1a7b 0x20d41808d311a5e))) (q (q (w 0x4ac09e8d2c9a73 0x34e669d8d389a5b 0x21e46938d3d064d 0x34fe313862510de) (w 0x35066988d2f10f6 0x177c20681b316e9 0x1fbc4388d2914b6 0x237429a4d438b7e)) (q (w 0x137443648dd9576 0xe3446e84e309d2 0x1dd417981cb0b52 0x8e4120824d100e) (w 0x16fc31187271a86 0x21e4380872f1a4e 0x1894699805910de 0x2c0ca48dd8c4e)))) (q (q (q (w 0x2ff26a1c2210446 0x9cc1784d458b26 0xc2c46e887a9a8f 0x34e46a082f9060e) (w 0x159e69785671a62 0x67464881c5023d 0x3c0c9411f925a 0x15f40dd8c9091bb)) (q (w 0x8845d28d149a5f 0x32440e28736974b 0x182c39b4d318afa 0x35064968d39833a) (w 0x347c02c8d191181 0x292a68cc62710de 0x13a427b84f30806 0x294c52d8ac50056))) (q (q (w 0x25c44e68aa50b4e 0x15a435a86b70e42 0x15a62df83011692 0xc2c2c4802b1601) (w 0x177c55285a7060e 0x1acc3978727064e 0x15a42df88db0c46 0x346443b8d4110ea)) (q (w 0x189c02c886f1a3e 0x159c3f788711092 0x20d22b4c87b042e 0x1642eb8d25169e) (w 0x1c86313886f1a3e 0x169c15d82b91965 0x1c9c6948327154a 0x21c446d86230d66))))) (q (q (q (q (w 0x34dc2df85670fde 0x21bc68f872110ee 0x207c10b862700b2 0xab22b4c56910f6) (w 0x61415b86151686 0x1acc1108d29064e 0x2acc46d89510e76 0x34b402c85670c46)) (q (w 0x16cc0e5829510de 0x1c8631388070b7a 0x1b14161849b152d 0x19a40ba86a31a36) (w 0x10240d983070616 0x1784694832706e6 0x236c4e686b30bbe 0x1fbc43888490c46))) (q (q (w 0x189c4378d2d00b2 0x1c8614a87210d47 0x21ea525c1850e6d 0xc9a390c5690e42) (w 0x16446d86b31a4e 0x33fc64e4b4390de 0x2e7c2be8177030a 0x2d0e3138b42973f)) (q (w 0x16142ef86150bed 0x63414b8875173e 0x2acc346873b174a 0x16440f85670cde) (w 0x21dc699872f0c4e 0x18d433d85d7100e 0x34cc3598d290576 0x21bc40f87ef10e2)))) (q (q (q (w 0xc0418583070c4e 0x21dc390887b1686 0x1a8c43d45698ad2 0x1a8e14a85690b7e) (w 0x1b143ad8457152d 0x102420681751a36 0x296c15d82b90616 0x1cbc6938d291a7e)) (q (w 0x34cc02c886f0d66 0x1fbc43888490c4e 0x207c2b4887b0b7e 0x19d46a145698d46) (w 0x2cec43646a38c6a 0x319a390c4e309d2 0x103c42d877500c2 0x2dc240fc3f90806))) (q (q (w 0x1c842d0885b06da 0x14dc29a84e909ee 0x1b5c43b88711092 0x2d0e2cf85508e43) (w 0x2e7e26e83a912b9 0x17fc54b844f1735 0x102420686c70b42 0x349c69089410e42)) (q (w 0x212402c886f0c46 0x1acc68b856710e2 0x34ac41a8d350e02 0x2daa2b4c5691686) (w 0x238c1ba85dd0c26 0x21b436386e5103e 0x13a427b84f3159a 0x19c44e686bb0e76))))))) (q (q (q (q (q (q (w 0xc04311866f1566 0x1642b388711092 0x201c313886f1a3e 0x1c8643b85690482) (w 0x23426d84e30ce1 0x100c46f886d05ee 0x18402e885b0faa 0x79c179823305f2)) (q (w 0x21bc68f8721106a 0x201c11c862700b2 0x15a412687750482 0x32ca338c87b10ee) (w 0x2a942d383070602 0x188c35987271a7a 0x189c02c85bf1a66 0x9042b387ef10e2))) (q (q (w 0x159e33885690496 0x21ea2b4c4eb12fd 0x1c9c2d345678ace 0x18e436683588ce3) (w 0x67415b88008e43 0x159c69d88788eeb 0x67405f8b528acf 0x200613a82f68fdf)) (q (w 0x318a403c0e50c59 0x19ac2e5481f8332 0x19ae06f87b68b97 0x21be2df86710c45) (w 0x2c8a406c80d0cdd 0x16da46fc519027a 0x24e22e6c5cd074e 0x299a566c95d0752)))) (q (q (q (w 0x6141184b2387f2 0x2dae68d81749687 0x8d40e581850d31 0x14045e346998466) (w 0x8be0c2822e974b 0x18b25d0c40f1741 0x14c3164c638152 0xdc435f4cb381ca)) (q (w 0xef400f845d0012 0x45c29985350c3e 0x1d2c07b80f50232 0x239432e86431276) (w 0x37c27d82e50d5a 0x1a6a00fc5190606 0x3d628c80e909d2 0x259a1dec4091979))) (q (q (w 0x19d431a445d89d6 0x345e388854c99ff 0xfca5a1cb4311e9 0x2be260ec8b9183a) (w 0x9045a74d1984d6 0x34861ff858c9a3f 0x15b42b8836f0b19 0x34a640386349a4f)) (q (w 0xc8a519c1d51465 0x12c31b4d2b8d66 0x7341104d2d80a2 0x177c1b9858a9a67) (w 0x34d60fb81fd0bc2 0x5d269bcce70fa9 0x1bcc24f4d3b9a5a 0x8342db4d3d866e))))) (q (q (q (q (w 0x10a42164d3f8402 0x35060ea82e2885b 0xe841a483ff07bd 0x230a6a1c6d70d8e) (w 0x9a46834d49813e 0x352e3408bcd1a0f 0x17ea6a6c03100f9 0x6406b4d4f8a96)) (q (w 0x354e0c282b09aa3 0x16aa6aac38d07e1 0x355e2a58ab30e46 0x464333800f100d) (w 0x24143218057044e 0x1cda6acc62312a2 0x1c7c6934d5b832e 0xab26afc63b1abb))) (q (q (w 0x244a6b0c289051a 0x34b45f34d6380ae 0x359e1c280d29acb 0x16026b4c4e91111) (w 0x10144354d6b868a 0x80c18c4d6d8a6a 0x3c26b7c2f105ee 0x11fa6b8c6330ca6)) (q (w 0x186a6b9c32d0662 0xf40c2821d046a 0x1ca43374d758472 0x125420586c68e53) (w 0x924194440b892e 0x13a430f4d778576 0x35ee2208a989af3 0x18d22e8c5d10b6d)))) (q (q (q (w 0x14c6b84d7d8572 0xffc4b74d7f809a 0x2f3a4b7c347092e 0x35b43c24d81807a) (w 0x360e27d87c69adb 0x100c3c14d859ada 0xf8a6c3cc2f0ee6 0x238c33386dd08ea)) (q (w 0x165c2c04d89920a 0x2c762748b1c9b17 0x7846c6c2510465 0x31e663c87cc9b1f) (w 0x35aa6c8ca0b105d 0x1fc46b84d6b830a 0x339c05387889b27 0x15c08d4d9588de))) (q (q (w 0x8d26ccc0a51b2f 0x23026cdc255032e 0x11cc2674d9d8482 0x6344b44d9f8df6) (w 0x36861a287e692d3 0x2a5c4828d9f1635 0x6341a688e89b3f 0x125427c8a7e9b47)) (q (w 0x8fc3c24da5892e 0x2b926d4c3271b4f 0x13a43bb4ae58482 0x36b618687c49b57) (w 0x36be3e280e1110d 0x36c655d893d1201 0x36ce27c84f50d8d 0x367a610cc210565)))))) (q (q (q (q (q (w 0x3a458d4d9f81d2 0x19bc04f8c209b6b 0x86c4894c218cce 0x24145a7880d0c86) (w 0x31f26dbc0e90602 0xb743944db98c86 0xaca394cdb90232 0x8941948185056e)) (q (w 0x21b405688209b73 0x302e3218c0a9b77 0x3532205c63b0815 0xecc2684d4d84b6) (w 0x139c559897f1332 0xc944808dac9b7b 0x370658385a09b7f 0x4126e1c0e91031))) (q (q (w 0x26c0824dc58066 0x28344574dc78a0a 0x1ca609e8728941b 0x89a058c64f0161) (w 0x26406a464f8d12 0x46416e8d588d13 0x31f4394864317c2 0x1ca617d8057027a)) (q (w 0xc40f285cf0429 0x18cc32980ec9ab3 0x13445d684ce8ca7 0x5140a68766975b) (w 0x1f1c2758d7a9b93 0xd342b84d7b90f6 0x373601186369b97 0x373e188830f1491)))) (q (q (q (w 0x374643385bf10d1 0x12de25b809b01a9 0x374e24b83ff11c5 0x375613584410bf5) (w 0x5145ee4dd78a92 0x227c42b8a7e9bb3 0x6e40d04a7f8ff6 0x376e27488848343)) (q (w 0x83e189820f0209 0xfc26eec0eb0c6d 0x138c26f4ddf807a 0x378621e86be89bf) (w 0x378e073839b09a5 0x22ba6f2c2010305 0x274a6f3c84503aa 0x21143e387e501be))) (q (q (w 0x210c0ea88ac93a7 0x20cc02b87ce9bd3 0x37b60988a949bd7 0x20d26f7c561192d) (w 0x2b44410466b8cd6 0x37ce0a587a49be3 0x37d609e814b0f11 0x22a26fbc8a10305)) (q (w 0x100c4714df9869a 0x37f607488449bf7 0x22040c14dff9112 0x380e3be81829c03) (w 0x1f12702c4fb0f69 0x13a46b64e0789f6 0x21ac20188b09c13 0x5243c44e0b8a6a))))) (q (q (q (q (w 0x4dc3b24e0d8276 0x1e82706ce0d0ed2 0x5043da4e0f8932 0x5043e24e118f2a) (w 0x50670887570f4a 0x2c623abcdd10c41 0x138c052875d0dd6 0x2c6624c8137152e)) (q (w 0x2222708cc950a9d 0x274c4574e099c12 0x228c00f87c69c27 0x7e42288590ffa) (w 0x23ba4f8c05713e1 0xd8440587ad170e 0x157c2bd4b878aca 0x385e1b0848e9c2b))) (q (q (w 0x122c248837b0985 0x38661b088f28987 0x2a4a70dc4030f29 0xea45e04a93816a) (w 0x1f1c098801e9783 0x38762df875a803f 0x60a610c0451841 0xe9c5dc4e1f8f7e)) (q (w 0x322627d8c889773 0x38863d2849910f1 0x388e3b3840f0f89 0x21da712ca53110d) (w 0x126441a4c6f98de 0x12643db4e278f22 0x50454b4e298f0e 0x1f41c2801c8283)))) (q (q (q (w 0x2c9c444438580f2 0xf42593c8450f8e 0x5ac68442138426 0x34261878d4687a3) (w 0x26e26cac2951b29 0x147461e49b98a42 0x1176289845c987b 0x378a6f6c5191bd9)) (q (w 0x148467c451f8a3e 0x2e862898ba099f3 0x323a12dc25b1ab1 0x155c5ba4c8f851a) (w 0x2c060b68b0096eb 0x172a658c16d1961 0x14846cc45cb8ab2 0x364e4258d929ab3))) (q (q (w 0x343a28cc5190d35 0x5cc69a451b8a36 0x1a6e0b789f282e7 0x368a4ecc52513b1) (w 0x148c49949f38a42 0x145628a8d849267 0x316a12dc31104b5 0x144c58e4c5b8a3a)) (q (w 0x2c765b68bb88a27 0x350a28ec51d1759 0x10141f045178a2e 0x2ee620289b8975b) (w 0x60a219c33b0865 0x8040f54207840e 0x343e32282e483d7 0x1f7a69ac5bf1121)))))))))) (q (q (q (q (q (w 0xd344414cd399a6 0x361620389b89a87 0x32726cccd731091 0x4c5e24da38422) (w 0xd145974bc58ada 0xc0c06f82e4965f 0x2d362498b4c9bc7 0x2812715c1cb05c5)) (q (w 0x9d46664e2d830a 0x38c609d8a849c5f 0x2612719c1e10305 0x100c4dc4e358186) (w 0x38e612082209c6f 0x264271dc14b0f21 0x30c53d4e3d82a2 0x149c3154e3f84ea))) (q (q (w 0x272c53c8b529c83 0x5544bd4a79816a 0x2ae602e8ab89c87 0x2d4a722c08d0569) (w 0x5a252fc27514be 0x1d0c26d4e4780ba 0x1a1634283269c93 0x392e048815b01a1)) (q (w 0x40a726c1550f49 0x79c4004e4f82b6 0x51409e87a89ca3 0x395609e87d29ca7) (w 0x34272bc13d0fbd 0x37324fec0d513fa 0x32f26e6c1750012 0x2be4206844f04f6)))) (q (q (q (w 0x11741928a971b7a 0x13ac6ec80e30ad2 0x1bec46d86b305fe 0xe346354569920a) (w 0x2d342674c6b8c5e 0x24145a6c6fb152e 0x396658d809f197b 0x32f472dc0c50fc9)) (q (w 0x53c6494cbd9cb2 0x1d263a489d49cb3 0x39760b781710bf5 0x8fc3a482b71841) (w 0x397e05f8a5e9843 0x8c26a7c4411a9d 0x159a730c257032e 0xdfc06b4e639c6a))) (q (q (w 0x284c1f74e6586f6 0xd9e73283669ccf 0x39960a6814b0ec9 0x328a734c12b1321) (w 0x4f43ee4e6b8a96 0x39be21183f49cdb 0x39c642285e7102d 0x13ac0718cbd1af5)) (q (w 0x39c43c281510f8e 0x236c3598a5f108a 0x2fc4c888891cd2 0xf8c1b68a9e997b) (w 0x1b742728bad0086 0x1ff4482897f11c6 0x1e1420288ab1146 0x32f4608805d10d6))))) (w 0x222405f8129007a 0xcbd9cd2 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,31738066279019207557824551),(3,1805979736741068806),(15,9150422815859045449759),(22,2028404384167864260245419238465542),(23,1666395640982986802),(33,100949106390483070995275783),(44,1835103),(74,959382181297463446),(88,14462634693044667080710),(122,29319808793396580555415574),(143,9150666051479267631279),(150,86441664356074460052430873),(160,594273484292761436827440349272),(185,13578424996245335941165),(186,14905419600110310195234),(196,255045873673483133110347685898),(201,10847144907794660253702),(202,10847144912192706764806),(207,1040455772025569454),(208,126455515504777),(210,1360178899908419626),(214,123155906691105),(221,128104850071694),(223,594274089419844137426158207116),(228,70124486732194071539032209),(237,10994520702001000833034),(238,10994736874783114616842),(239,10994736881380184383498),(245,128654740144299),(252,212523165492200682788326650029407069528578917757329434),(255,128452353101016640017219596),(259,1067478468093370536),(263,66497893785832964295467156),(265,16108069005),(279,792729753094307879),(295,2271877479334687806636249575604240),(301,8892389092256384262289),(310,1378133375436881971),(320,100062068129825),(372,423370803921633306),(394,12685099164),(395,436900844592824345),(405,4169446095850024706065),(411,14499591248083033849922),(426,12027664488512367419398),(427,12027736546106405347334),(428,12027736550504451858438),(435,69521130730622216419066004),(443,127243279833567804797796360),(450,53198934889711963091353740),(462,12175256455500821782538),(463,262473514573395310948597170186),(464,12175328519691929477130),(478,18777373921608059924081185396179214370),(488,1819518574713471015),(517,136129065463174158265326177157794008154129),(534,1085492868750647441),(537,1008923428546789520),(541,2028466291749516060052333485178886),(545,1522266157846528083),(556,8486511180284925698087),(558,12765583798204147130397),(561,16443400372),(576,8412692696942356586638),(599,136903627759817),(602,1026944424662892697),(603,75263491412736369298186390),(607,1117015867454570701),(609,74961665925842512922214550),(619,14630510679),(623,120410617757789),(644,1026944424931295389),(649,63778184716348),(650,871584748658485019619367772192),(651,4549806655356813774617112663118893514687528970),(652,29319845686869884500394006),(653,827014676888993628745944915982),(654,7017961338679986557122570189225990),(655,12765628834200420605963),(678,194620672491619),(679,1884387),(680,1917155),(691,1753174),(692,18777373921611082607538077996043993117),(709,1621353597059530792),(710,1621357445551554600),(711,9187564043226314367183),(717,1080992019110232232),(718,1117024664621220008),(720,15052993577442286829634),(732,1062978719843696715),(741,277331515939561726010775109666),(742,1085496717511073962),(744,1058458625931321514),(745,130307833036972),(746,131957301805228),(754,129207784317098),(755,1441184319505956881),(761,13208332673172088709158),(770,16645005492),(771,16443408564),(781,11677712430),(785,3473502),(790,1751936541212622854),(791,1035945575932575886),(792,1769950939722104838),(793,1787965338231586822),(794,14315123789751604543522),(795,1823994135250550790),(796,1842008533760032774),(797,15089887040847405711394),(798,229255959691314),(799,3449143),(800,3023169),(801,3514655),(802,3547451),(803,532377691032703401500782886926),(805,113808983597131),(807,423364206314962958),(808,3186971),(809,163425615864568328805763072006),(811,3318043),(812,3350811),(813,3416349),(814,3514653),(815,3121439),(818,2213875032012842336282),(819,423355959239426062),(820,14499591230488700059682),(821,7896044218846057586715),(822,14794739135668052885538),(823,3539038),(824,1914089222441812010),(825,103366643802285),(826,3186983),(829,3186987),(832,3350827),(833,3187015),(834,2213825487468602114080),(836,65288783476248604570755222),(837,232756908816962640674497576974),(838,3547439),(839,1540281106246066198),(840,3186995),(843,3383607),(844,435807789572207562141324427286),(845,2028404386284037923462673126735878),(846,265742616530984982),(848,3547447),(849,411078048925814595148352666896638757109794),(850,3350841),(851,74955503988154381854113816),(852,3416379),(853,32644945066126123295170586),(855,2039903),(856,1026941125456904334),(861,3547457),(862,423369154989801494),(863,247613398103517356855681695750),(864,3219787),(865,14647165200672710262850),(866,14942313105852063088706),(867,15052993570294320398402),(868,10551929453568162258970),(871,396364600662482975),(872,3187019),(873,114363102478407),(876,454634856566628982002666284584574281596959),(877,1585320400987529296),(878,3514703),(881,3187027),(883,144296673199045706213600313230392679481376),(884,3394610784962370650134),(885,3449175),(886,3514711),(890,3383643),(891,2842911),(892,492728548786953075409384194062),(893,3514715),(895,27506272499040244306853919),(897,34156102444244794721402912),(899,3023201),(900,100949254004974105169363023),(902,1414180314733232157),(905,3449191),(906,3481959),(907,128108541427911),(912,252565762575990229080561762310),(913,3416427),(914,16175071328),(915,3481963),(916,16617317573799608729162561489792679967),(917,1085494518957662409),(918,1441184320109936669),(920,1121496924475826326),(921,16617155289764583561958767352223170594),(922,986402131606118542),(923,12349530278),(924,227055728476210),(925,3416435),(926,3449203),(927,1657439569421631536),(929,126457998663854),(930,1974367),(931,128655411265710),(932,423369154452783121),(934,1026941125121343645),(935,203416228257845),(939,114856808354500720858873916),(940,87421711753366),(941,63778922938460),(942,3440734),(943,508965588073840688),(944,463920795304517711),(945,4169450593402606714912),(949,990895282651865233),(954,1040432130981044275),(982,74962256293719262833090758),(997,1121523315976560841),(1011,1540281106246066246),(1015,1040434330542137503),(1023,3579078221850168655904),(1024,12550856874),(1026,232749654376493142173167067150),(1027,117570471193471488694116358),(1028,14161272974),(1029,125908511481958),(1030,423371354281426970),(1031,100952795824878851417890895),(1032,13355924648406880313355),(1033,932333094467453073),(1034,1117024664621359281),(1039,1121523315976298665),(1079,508965588342390826),(1081,14161477815),(1100,1035926881885814886),(1113,95667176218673),(1114,12322934001327489499206),(1115,125359158403281),(1116,113813011112078),(1117,11142049619144025038865),(1118,3383583),(1119,2629919),(1120,51681073430560),(1121,10551947470165694996502),(1122,1058459725644046478),(1123,932357836364963985),(1124,194067560792096),(1125,157783677075488),(1126,1441214006923829265),(1127,8264979067335235330075),(1128,1026940026482163865),(1129,3383599),(1130,1585320401054597151),(1131,8486484160886587252763),(1132,2892063),(1133,3383390),(1134,10847144907794660253719),(1135,53330340937759),(1136,1711427238203187229),(1137,436900846807679008),(1138,3383611),(1139,8855148803293056737310),(1140,481941791286280230),(1141,1058466873409683663),(1142,100615380738099),(1143,74962256293719262832951494),(1144,8523422700980246069390),(1145,8412692695292820635790),(1146,1396148323836420134),(1147,508965588745044048),(1148,1026937277300465809),(1149,3547423),(1150,1058448728514674830),(1151,11142297321521979711530),(1152,1441214006924009504),(1153,8855419025868775497821),(1154,3506270),(1155,1080949679992578107),(1156,96722109052197495193927712),(1157,101167351095319),(1158,108205613165563492789141574),(1159,932341891634348191),(1160,126458401571015),(1161,10551947470165694996494),(1162,10551974509357457203214),(1163,1040440377856114857),(1164,103915862720668),(1165,11142315338119512449038),(1166,8855364996965891448886),(1167,1013423728900579470),(1168,1013406134097330321),(1169,118209782210702),(1170,175925820325936),(1171,12550815805),(1172,10551974489564368805902),(1173,1360181105307025455),(1174,1044962122311065775),(1175,28411970586423007132172302),(1176,118208238706841),(1177,8296213655892576140887563882962958),(1178,113811198836895),(1179,114852122264444128058548253),(1180,119861130018911),(1181,3514721),(1182,2892097),(1183,12215115830),(1184,3481935),(1185,29319845736440270149648410),(1186,2842939),(1187,2580767),(1188,6937391252185562137352696987500616),(1189,8412728729038447321295),(1190,1040449725382910154),(1191,8043496567099238236206),(1192,3481903),(1193,120960977404087),(1194,8264857495984155508782),(1195,86441553801710807428620317),(1196,990907929115992204),(1197,1026944424327389391),(1198,117661569892447),(1199,129207784546474),(1200,2629943),(1201,10588822941716789379103),(1202,2810143),(1203,104575551798932480008347677),(1204,3800452647788931833870),(1205,1040432131183337622),(1206,1396148323769171990),(1207,3579060206902842753046),(1208,3416445),(1209,932341891634380959),(1210,963869287847886934),(1211,14315123807345938333762),(1212,827009236169709320113589190735),(1213,10738720921),(1214,103915862761628),(1215,436900847076114464),(1216,29319919527920163138961440),(1217,8892344068353730928655),(1218,120411020517526),(1219,1062978718233223343),(1220,113811198828694),(1221,1414163272303042586),(1222,15100739608),(1223,2213825487468333629454),(1224,12282232991),(1225,1121521666105204940),(1226,3383631),(1227,2892111),(1228,3416411),(1229,968388282987126926),(1230,1085494517078286505),(1231,963865988372881454),(1232,7674777888649368551568),(1233,125908443971679),(1234,1044962120432017583),(1235,1040432130981970062),(1236,846820508149031752095234646038),(1237,51680267993117),(1238,29319698112943136233275424),(1239,128653330300989),(1240,136354072871007),(1241,136353267564639),(1242,136353804435551),(1243,28411823012470417455759374),(1244,12322888959833724805134),(1245,1053929181136314398),(1246,1053965465020031072),(1247,8634058125027915120782),(1248,13577312603838504894481),(1249,8265123215508995563547),(1250,118761685950614),(1251,14430150809),(1252,102816686727318),(1253,102816686727321),(1254,3481969),(1255,123159933321309),(1256,129206173802669),(1257,94909827262565352731402287),(1258,1441182670238515217),(1259,14698496083),(1260,355810211233259542),(1261,579425459663930110099156361358),(1262,118208171581593),(1263,136351858475181),(1264,128657559011534),(1265,8080642281020750913695),(1266,12617998519),(1267,31131906138136776894717966),(1268,3984978658963636174908),(1269,113812742193233),(1270,12550873269),(1271,8523413693780991590574),(1272,279803768576604378913216659487),(1273,3948067150369521066031),(1274,247607957051759260403119505414),(1275,264949393987766175309473579014),(1276,6862832853051513225232),(1277,11142315338119445266446),(1278,55616786528941771532173456),(1279,12617969311018801094687),(1280,463023728876489870970858946574),(1281,1630361895893024810),(1282,1053944579131490446),(1283,1008927826727501980),(1284,1396148323836420118),(1285,136349642858551),(1286,1117021362932006955),(1287,129205167079599),(1288,123155772080189),(1289,1085492868750647503),(1290,8855274911783164182555),(1291,1080993118353318058),(1292,14698602589),(1293,1053962723153674399),(1294,11437697476109758029862),(1295,13208332681418425950255),(1296,1058466322848465038),(1297,1085496717980573866),(1298,12322934001327489499150),(1299,103366643671182),(1300,1058448728581857422),(1301,6774919088359350094984720541106190),(1302,1026941125591122120),(1303,1666385743700254775),(1304,14698602698),(1305,3948026603128125538351),(1306,8412683686993852940441),(1307,14429716639),(1308,1441184319573041169),(1309,11031603344631304355874),(1310,103915594293390),(1311,96218677321870),(1312,788222854663643278),(1313,51681006338090),(1314,19949416053143706691256326),(1315,56826413414915290053197854),(1316,810742502202261534),(1317,12349530151),(1318,129207314825423),(1319,131953073455153),(1320,131951059410991),(1321,1711429987989159996),(1322,68917073721256414755258518),(1323,1035946125889749142),(1324,1013428127551529110),(1325,1657386792460615728),(1326,123709622050966),(1327,1035930730914758806),(1328,1040449725315760270),(1329,8412728729038447345864),(1330,1026942225639637192),(1331,936862535503962271),(1332,1035948325248549014),(1333,1026944424662982860),(1334,136351858401432),(1335,1026942225236975816),(1336,1026944424931451080),(1337,65289927300507802853957782),(1338,1914089222441615402),(1339,2028404386888390116774549011906566),(1340,1035930730914758809),(1341,1035928531555958934),(1342,136354073264223),(1343,594245071879327059109264850984),(1344,12550750269),(1345,119311374598343),(1346,106389641527148872540094481),(1347,15100797081),(1348,1058466322915647686),(1349,8523422703179806687382),(1350,14698561741),(1351,10551929440923711389721),(1352,15235342503),(1353,101167352160409),(1354,86441664356061815668711446),(1355,436900847076180000),(1356,423388948615282714),(1357,481935743771099215),(1358,53332421525578),(1359,247615514018881117783834509318),(1360,127007620407462),(1361,175925618802717),(1362,1630365194696540234),(1363,62871485144761566481203340),(1364,87421711687822),(1365,68916704768358342830153928),(1366,515043509127709532471063355532),(1367,1040449725517127830),(1368,1558298803491651610),(1369,3407966),(1370,534850549165912247018506551433),(1371,32039412254177977467748358),(1372,788217356233130129),(1373,12987016787981905813536),(1374,12282224782),(1375,1026938926702100680),(1376,13577312604388730871887),(1377,2150183023526277184971203076702218),(1378,13577312604388663763017),(1379,113810125070481),(1380,1085494518957400233),(1381,175925820325920),(1382,1058463573800632415),(1383,436900846807285789),(1384,53332421574688),(1385,226507180834876),(1386,10671538209),(1387,12618009843415447429145),(1388,10671472673),(1389,8634058125577939419334),(1390,123705729687702),(1391,1950088878576943126),(1392,1121530463204868153),(1393,8486466158589753508040),(1394,13577312604388260962351),(1395,10671595673),(1396,127008962691278),(1397,1080992019110232231),(1398,12765561280205473407007),(1399,66499000721098271890784399),(1400,891425031278863905493223014470),(1401,11437373169657520209951),(1402,73752592536779443454320793),(1403,8707921672962785788108),(1404,423371354281492506),(1405,1080993118353580239),(1406,100949475365906288218857546),(1407,1026941125658214557),(1408,247605539200129040543652315146),(1409,11806425144171730042905),(1410,8296213655892576140887563882840074),(1411,1842027227269890082),(1412,2028456387322359838346025126608906),(1413,4169432579004030124064),(1414,3468402267055859392541),(1415,1121523315976626377),(1416,1445717609974202416),(1417,145657470096019569166547312004427082432546),(1418,12175256455500821782571),(1419,123615100291544634567647238),(1420,8080110805131523776537),(1421,423355959239458838),(1422,129207784661197),(1423,16443408573),(1424,238048294404128),(1425,932356185285451857),(1426,927837191421477008),(1427,940939013525957965203383746654),(1428,1711418441506193459),(1429,1080993118353596618),(1430,1080993118353457354),(1431,118761684787223),(1432,127008090284239),(1433,2028466291749552967052931537059846),(1434,247615514129584102423453556770),(1435,12214599734),(1436,14765744341),(1437,129207382008015),(1438,8560329705974532849870),(1439,534850550051423518200377278608),(1440,1080993118353195051),(1441,93698245062271104039977015),(1442,1657386792460812368),(1443,252563344724350999822212349958),(1444,175925820260384),(1445,8855495625552529318092),(1446,8701686079521756652679419744485402),(1447,51681006321696),(1448,1040455773099507878),(1449,102816619479190),(1450,972895731106177177),(1451,203424885522482),(1452,1441205211099496473),(1453,1711431637659377756),(1454,118761685827735),(1455,14497276102),(1456,1121521666105114777),(1457,12322848430735546228806),(1458,8296332500252484433236495423520791),(1459,1378133375638200343),(1460,120960977207455),(1461,2028481148842970340620963707944994),(1462,1085496717980950733),(1463,102816753819818),(1464,6775141880085588885621298107613254),(1465,1630361895557636173),(1466,31738066224962816010682402),(1467,127008761258150),(1468,226503153811488),(1469,129207382008013),(1470,129207717552333),(1471,103366625956794904088928263),(1472,16617195862012337906097615701350277143),(1473,102816686727327),(1474,128657021952174),(1475,9150666051479267893455),(1476,118761684885527),(1477,14765744203),(1478,972878685320454280),(1479,2150183021712667094620374800023562),(1480,1013428126947156118),(1481,1026942225773822109),(1482,14765744343),(1483,986406529786888335),(1484,3724368744495445259213762556098501381221564482),(1485,63778251849810),(1486,15100985398),(1487,8670960626972396601439),(1488,12987016787981838319633),(1489,1058466323519676623),(1490,123709756661965),(1491,118210050842790),(1492,129758144053347),(1493,1860048775692435530),(1494,100948885029553636389298190),(1495,75264229494205337832972438),(1496,1040432681274695830),(1497,13577312603838975057999),(1498,1121523865060548665),(1499,1711543786435682336),(1500,100949106403997718168084494),(1501,118761685950623),(1502,1044962122311327951),(1503,113810192195729),(1504,8670987648569691291822),(1505,113808983597127),(1506,487301631484064890391735115939970007236679),(1507,120960977592525),(1508,12617998487),(1509,118761685926041),(1510,15089945614031377539106),(1511,10551929453568162258958),(1512,114363101986891),(1513,12214730806),(1514,1026942225639629000),(1515,1117015867252736089),(1516,1058460275534569670),(1517,86441553801713007995387935),(1518,423370803787333661),(1519,16174727222),(1520,14315123789751940145186),(1521,122407096840658888262115334),(1522,1441184319908610073),(1523,14905419600110645796898),(1524,1058459725644292241),(1525,12550840490),(1526,136901412388918),(1527,129205234262191),(1528,1085463729074946190),(1529,10671562894),(1530,1035927981598785678),(1531,12214255646),(1532,32039412254177977467789318),(1533,1085463728604979342),(1534,1044962122311000233),(1535,936862535235526815),(1536,8670987648019868377263),(1537,101716571013289),(1538,990894734506721437),(1539,128108541165735),(1540,1040428282691272873),(1541,15827716260403152658446),(1542,8523422699330979070151),(1543,8265118744350733107257),(1544,113811735830687),(1545,8892339564757392293904),(1546,1053969320760688806),(1547,127008760971335),(1548,16174530590),(1549,837765749569536142),(1550,72543814313632103021019278),(1551,423364756406353958),(1552,6751931695183339708433),(1553,1040455773166624934),(1554,1085481323207401670),(1555,102816082665614),(1556,1121523865061097589),(1557,1914160141344309296),(1558,6899883950692477698062),(1559,1080977166776803345),(1560,532377693099126095157727985807),(1561,3652689537967054733318),(1562,1044962121573064870),(1563,15101018170),(1564,128107534688406),(1565,1445686270402904102),(1566,12322906976431257542726),(1567,1040456872946753686),(1568,119857237205085),(1569,103366643761303),(1570,1035927977034801206),(1571,1058470170803527855),(1572,121510666248348),(1573,120410080772283),(1574,1053929181807484958),(1575,1026944424327389329),(1576,1085496717980590253),(1577,193138595101796550231355113478),(1578,65289410570967669760229521),(1579,481935193277063182),(1580,8043492043707663343646),(1581,12765628834750780792858),(1582,1035946675981107400),(1583,13355929156955920621615),(1584,981871586695684126),(1585,117570471175457090184601610),(1586,127005942538415),(1587,1058466322915647630),(1588,1013423729169260689),(1589,7018283239966718182604209383989274),(1590,7896134288640320413774),(1591,8634085150470546735193),(1592,114910240571529),(1593,70730646931632093518160014),(1594,123159396450397),(1595,65288783476248604570755208),(1596,7600878300365559554063),(1597,16443482301),(1598,28723388447),(1599,8670983144970063831185),(1600,14697603155),(1601,1612347497450889254),(1602,1058471271456170126),(1603,128106460790951),(1604,7600761199081552584785),(1605,119860794867915),(1606,124806315221163),(1607,103916131229846),(1608,9150666051479267508390),(1609,100616052662425),(1610,127005942538409),(1611,8707921672960638042284),(1612,8265069165717538734161),(1613,101167352160422),(1614,1080993118353195178),(1615,136351522848936),(1616,103371422700298189270614038),(1617,13355924648408021327914),(1618,1058442681200779430),(1619,130307833028780),(1620,1666395640378908759),(1621,124806650757288),(1622,8412557571359201657000),(1623,136354072854621),(1624,247606446115881703097323814922),(1625,963141229284199191599173033999),(1626,123615100178952994481725446),(1627,123615100178952994213257226),(1628,1711429987989159965),(1629,8412557571358597644445),(1630,74961887300266249977339998),(1631,136899801645086),(1632,102816686727334),(1633,8412710711340798935190),(1634,103366643867818),(1635,229255959822386),(1636,1080993118353236138),(1637,14698561611),(1638,118209849516210),(1639,1040432681274720431),(1640,1666452266435715122),(1641,8486430102296889712670),(1642,8523364137141049614495),(1643,8375664084311025746090),(1644,8523422706478341546188),(1645,10201325592),(1646,66801232180508277658476742),(1647,14832771167),(1648,8486430115490425069607),(1649,981870484633411611),(1650,8265123242997524987979),(1651,963870386016215063),(1652,711654509138894875),(1653,113260301639771),(1654,7896044219949998620695),(1655,1008885483583037465),(1656,1008905284121591904),(1657,11437445228900892729391),(1658,1630414672786972714),(1659,1117019163639275559),(1660,100949106358957323512569887),(1661,11437373169657520111647),(1662,411077715929231053555777641852316439298054),(1663,10884029392041627942946),(1664,1441214007192444960),(1665,8892393620597305114769),(1666,1441184869798633497),(1667,777516413555760094553382961196),(1668,12550840477),(1669,8265069139324829949967),(1670,129665559276916373820473366),(1671,1950091627960090650),(1672,1080965627274182828),(1673,14497276083),(1674,747805852612901954708832616486),(1675,224307486441571),(1676,423371354281533466),(1677,14942313113000029519938),(1678,96218006151313),(1679,508958438899179552),(1680,108807456308920429287432232),(1681,103366643679391),(1682,1080993118353318063),(1683,108816532138533191453835302),(1684,16616688732437931716369072554770653190),(1685,226503422312496),(1686,14942159963120948469775),(1687,74962256293718159898493070),(1688,9150666051479267631270),(1689,11142099159290017587238),(1690,1053965465691201632),(1691,7896026205551489368087),(1692,1121524415823536303),(1693,2028404384168122559704495900844047),(1694,247614909629780805311978291224),(1695,129206173704365),(1696,11585037196439035723823),(1697,8486484108109022879815),(1698,1085494518957334697),(1699,12617998517),(1700,10552217703737335218207),(1701,556754126773664642900418956103700458078242),(1702,72845455256526777952116878),(1703,13651072556336153288754),(1704,65289410679054060817121425),(1705,828762948696719399),(1706,936862535235256395),(1707,481941791286313002),(1708,86441406191725022686732313),(1709,101167352111273),(1710,123323641973908741550309414),(1711,59485224696296469153607600217912557602),(1712,103916131229862),(1713,86441553765684210439553055),(1714,247607957051781782249547227151),(1715,65289705903524282327285908),(1716,136354072371293),(1717,127558851551271),(1718,871584748658430950585114787872),(1719,102816418250908),(1720,222849156487367541195838406662),(1721,1540282755446235158),(1722,51680335159311),(1723,1441182120080048145),(1724,1711431636585504828),(1726,117269494108169190139822114),(1727,1825612478804273427332050008104975),(1728,10552181672741024563231),(1729,136349911621725),(1730,100949475365900790123339790),(1731,1080977169931051089),(1732,240188780588218517344544350222),(1733,1121523314097201318),(1734,788225053955334286),(1735,842269349196734606),(1736,136351656902713),(1737,65889777844154731103076358),(1738,711652309847171095),(1739,86441664446142054620454934),(1740,1540348726613663766),(1741,824254950418817166),(1742,508958438966288416),(1743,240188780772735502077399400479),(1744,1540340480075300951),(1745,8855504637700055998634),(1746,136129065544308750253478729796626371854365),(1747,136349105922095),(1748,11807033179050565034016),(1749,981863890114289680),(1750,131951865233469),(1751,8855419025868774957083),(1752,34155733486838174024327200),(1753,123314123386407213708361757),(1754,3468397745861227175958),(1755,3468397745862233817119),(1756,792372905794208177751364730894),(1757,8043744286519219970071),(1758,3579091738697572548634),(1759,11806997156850347401248),(1760,247617327739620402908436430882),(1761,6863008500583537827867),(1762,8117490718327281189009),(1763,8080633258976881090700),(1764,85771571437601),(1765,13208332681419566997542),(1766,2028404384168011874736454016098319),(1767,6973711525362110013470),(1768,1080992567254687822),(1769,3579091736498683846688),(1770,13651032017342168522807),(1771,13651612981694099316791),(1772,436900844861259805),(1773,1053962166686457949),(1774,122407096840672632358789126),(1775,936862535504150543),(1776,2028456387020017684960776139390982),(1777,1414162721943052317),(1778,1026919682966642856),(1779,1117021362930966571),(1780,8855491099955487432747),(1781,7600896314764337471503),(1782,10551974491763392094230),(1783,8671001163215454716076),(1784,8043600124601765904416),(1785,1080947480969617441),(1786,86871619936289),(1787,1080962878159519856),(1788,8855473044873370263623),(1789,4169401061505166336032),(1790,1116994968276426779),(1791,1117012566837813275),(1792,981883686357368922),(1793,810742502202146832),(1794,927827291655610446),(1795,1080949679992873053),(1796,871584749101432057369765593120),(1797,871584749913088770774261268512),(1798,711652313672720417),(1799,8486186877131357364311),(1800,124806919282857),(1801,94909827478753528142594095),(1802,127008962789574),(1803,1040450275608486038),(1804,69823878775441777262977166),(1805,7600743167640612773912),(1806,522479686363365468),(1807,810742502202245148),(1808,8855401009271242760281),(1809,8855139796093801996316),(1810,114856808282388700995469372),(1811,7896044216647773003834),(1812,7895909108658951888924),(1813,1414224295265525810),(1814,1053944579131293735),(1815,118210050850999),(1816,106389641527148872540086289),(1817,8412557569709665771688),(1818,120411020517559),(1819,100949475365906288218857486),(1820,1360149213027319846),(1821,837753100084658209),(1822,100615985537169),(1823,1035946124346056878),(1824,16644964449),(1825,10671562897),(1826,116010759012502),(1827,67706302984011993777897615),(1828,1035948875272609966),(1829,6789108968389319205000),(1830,8855162322341497536536),(1831,6936682920978861400204),(1832,129205167120559),(1833,86871888371745),(1834,927828391167115297),(1835,1035914782559707169),(1836,100615985537177),(1837,1117010917370028062),(1838,24830951459),(1839,1035930730914758815),(1840,1085468127255675049),(1841,120411020255318),(1842,83572548182049),(1843,8892357580805170086086),(1844,12282224673),(1845,13355924651156800397354),(1846,125904685375521),(1847,1085481322938507406),(1848,11807033202147959504913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518385,get4 s2518385 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518385 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f5c6e98db3152d 0x228c42c852710f6 0x8ec11e863b14d2 0x1e9c4358dd917ca) (w 0x5440aa805f0f8e 0x236c3598e710f0a 0x228c3fe8e5f108a 0x4a465e89911cd2)) (q (w 0x398a6bdc817017e 0x238c36e84931372 0xf465e8e69120a 0x1743c284051156) (w 0x304443580bf0252 0xd147374cbd9af6 0x199c23f886b007a 0x35ee48286ed13b2))) (q (q (w 0xa0c134843d0bf1 0x2c1435383b30d8e 0x29467c8d891ba6 0x1b7445188590ffa) (w 0x365c02b875d0e7a 0x21ea2fcc9050c86 0x27c52f4c6b98d6 0x21ec3c284411af6)) (q (w 0x4f47208e3f1842 0x308665e88170fca 0x22246108db71089 0x205c65e87e5027a) (w 0x2c6453c87a69843 0x30843f28e3f10f6 0x8e46814a79997a 0xfbc01e87170446)))) (q (q (q (w 0x317c1c685bd0c5e 0x22bc506854b1aae 0x108c42288ab102e 0x13645c989d28e2f) (w 0x16ac248838d06b6 0x1c5c2a580c30896 0x22945e088af141a 0x19bc322868d0a9e)) (q (w 0x22ac40b8ab30e46 0x17e453485668e2f 0x27c07281af0476 0x276408c88df1182) (w 0x1c5c43580570e52 0x29e44228e710f0a 0x241446d86430d66 0x21643fe8e41052a))) (q (q (w 0x32f43f2813d1146 0x17e661088ab102e 0x1a4c003835316fd 0x147c2fd827d04da) (w 0x2e6c37686fb0e7a 0x22bc2a589050eba 0x1ff414a82d71ca2 0x31aa38bc44110b2)) (q (w 0x190c37d8915007a 0x1264353472981d2 0xc944a181fb035e 0x13a45a48bb70c42) (w 0x1f94074813d0602 0x211439486b90ea6 0xa5443d84410e2e 0x17e465e87e51156))))) (q (q (q (q (w 0x8b424047179112 0xd141768491091e 0x61446f88e905f2 0x38bc5a988af056e) (w 0x30c45282751ca2 0xc9447682e48903 0x2d34394c6b90d5a 0x2114074830109d2)) (q (w 0x22ac38b80c30902 0x17e465e87e5027a 0x2e0423f44819112 0x374c1a684950dfe) (w 0x241437684410ec2 0x279418088448bf3 0x21cc15b88df05f2 0x17e443d80c314ae))) (q (q (w 0x228c3fe848110d6 0x32f43f2813d1156 0x54c09344819112 0x23941318d408bf3) (w 0xc9c0c286b3056a 0x21da342c1d50d0a 0x2a2238bc7e10a46 0x217248ac3a9145a)) (q (w 0x250e67587d70a4a 0x218a342c2ff0d09 0x38ca292c7dd0a4a 0x274e11a8237037a) (w 0x37ba516c4d70acd 0x350253cc55d02fe 0x1a143e34b198602 0x1f8a342c845115e)))) (q (q (q (w 0x26d25a6c8790a46 0x2dfe02c89b58c4e 0x295652c8abf14a9 0x137255fc3a3114a) (w 0x295c2558abf0a76 0x164061844b1c6a 0x189c4d84abf96fe 0x137255fc059157e)) (q (w 0x148443543c7878e 0x314534452190f6 0x2afc6088e489703 0x31ae29f89909843) (w 0x308602c8c21157e 0x2afc6108b810a42 0x28b4610c0590c4e 0x33ae6898a7a997b))) (q (q (w 0x1640628c1114ba 0x1a16342881699f3 0x2afe65e8cf9157d 0x16465ec62714f9) (w 0x2afe6108abf19f3 0x1aaa534c0c314d1 0x19ac41a87b70606 0x1eb2335c7e50a46)) (q (w 0x117c1a1855106ba 0x20d626d89388d57 0x2e144d0815f0cd5 0x151c08f835d133e) (w 0x112435585510686 0xe8c38b85bf106a 0x189c26e838d159a 0x25744d1893900b2)))))) (q (q (q (q (q (w 0x892335cb4d157e 0x267c0c286ab8482 0x1d5408f8b770d1a 0xc344f486210a92) (w 0x189c2b385230f52 0x1c5c1c6803d0b7e 0xd7454483ef07ea 0x140427f85030686)) (q (w 0x1645a6866b09c6 0x2afc4ae89a31272 0x1eb2291c0590c52 0x2e14342466b9c2a) (w 0x54c0ac8a4f0752 0x304426e84db0256 0x16431380bf1322 0x1a1602c86290a46))) (q (q (w 0x148c3428c6b00b1 0x189c2904523945a 0x23ba291c52300b2 0x29ac5ec85510c52) (w 0xd8459884ab0952 0x2afc2b280591016 0x9042ef46858a46 0x1eb634289b28e2f)) (q (w 0x31402c8a5d1c69 0x16431387ad0a46 0x148e02c8685197a 0x14944a18a6b1c69) (w 0x16420f842512ba 0x151402c44258a46 0x1642a08e348a4b 0x1a164a1895d0a46)))) (q (q (q (w 0x104c2b2880b19b1 0x2afc34280590a46 0x23bc1f384dc8f5b 0x24e420c8abf0aa2) (w 0x109429186851346 0x24e45cf80590c4e 0x2cc455f44258f5a 0x14e629180590a72)) (q (w 0x14e449c89a31295 0x1094342852300b2 0x10942a28990884b 0x26ca212c52300b2) (w 0x26d2291c0590c4e 0x29aa29cc059172a 0x29aa342c4ab114a 0x14e44d847ad874a))) (q (q (w 0x34da29cc0590c4e 0x22941a148359b2a 0xc3467b898e91df 0x24e621287c7102e) (w 0x14ec66e835b11dd 0x16427f85010c4e 0x14e2280c5390a46 0x2dfc28080590a7a)) (q (w 0x140602c86271362 0xda291c1430ec9 0xde2db83d3040a 0x164102c543146d) (w 0x101c58845398a02 0x151c2358a628a7b 0x364405d815701aa 0x14042128059056e))))) (q (q (q (q (w 0x93429e48ef914a 0x22c43e387851546 0x18a4095815302b2 0x29c428080590a8e) (w 0x21ac45288af11de 0xda29ec53900b2 0xd0c35b8c2b074e 0x1114551824d080e)) (q (w 0x136c45887c70f0a 0x18a4095815302b2 0x229428080590a8e 0x21ac4528a7111de) (w 0x29f429c80590a7a 0x2ce41a140378a42 0x4fc0a387668a73 0x55c6c88aa28a7b))) (q (q (w 0x140421280590256 0x2ffc24189888d6f 0xcac45848ef8a02 0x222445787c70f0a) (w 0x55c0ac8a0b1287 0x140449f862902a6 0x14024aec059084a 0x494280499f9262)) (q (w 0x282c02f89429343 0x151c284899f1342 0x25742128501127e 0x250e02c8629006e) (w 0x1e92291c5230f0d 0x23ca4cfc783028e 0x128c28081270906 0x51c4f344a380b2)))) (q (q (q (w 0x1e9c3c288ab102e 0x282c251803d00be 0x2e1c4a184ad11de 0x24fc31480370aa2) (w 0x257402c84250a02 0x30452a44a3914a 0x16453383a511df 0x23bc02c49438a02)) (q (w 0x293c49c48ef8a02 0xe941f9803d00be 0x54c095894311de 0x18a459880c10246) (w 0x229449cc0590a02 0x140401b84a3040a 0x29c45ca420580b2 0x8164528059040a))) (q (q (w 0x1645388ba50a71 0x8142b384d7006e 0x24e456d4037914a 0x1642b384a906b6) (w 0x135c01b833d0672 0x14fc5ca420594fa 0x140451b8059040a 0xea251c521067b)) (q (w 0x1ec03f84a98416 0xd745ff819e8a73 0x128c01b8501084a 0x152c5d586b2806f) (w 0x22ac45788b10d6e 0xea42a880370f8e 0x18a429f84dd071a 0x14040a984a3040a))))))) (q (q (q (q (q (q (w 0x25ec280403780b2 0x280440b46b7806e 0x2114092803d00c6 0x1f1c053869d027e) (w 0x109443d882f1162 0xdc19e84a30a02 0x81402c85030e8a 0x8142808b6919b6)) (q (w 0x16a201bc6b7006e 0x32e441642058b7e 0x1643138036867b 0x2332251ccdf006f) (w 0xdc1fc824d1622 0x10940638d91115e 0x16467c84210f0a 0x228447740c7806e))) (q (q (w 0x33e420f8413018e 0x1a12063c03700b2 0x1a7601b80590826 0x1d943d28a0b0655) (w 0x1e1c3cc87a30f1e 0x1404212815302ae 0x16467c8421083e 0x104c477432b806e)) (q (w 0x1ade02c8cf9006e 0xb4c00d80bb01b1 0x1adc0c0817b0f3e 0x109434e80c70656) (w 0x16420c84210a02 0x135c2b38cf9006e 0xda063c0590c4e 0x28dc28042d38a4a)))) (q (q (q (w 0x256a169c52105a6 0x16401b88a51672 0x189c25180c705a6 0x1abc16940c780b2) (w 0x15140608a7285a7 0xdc02c85010a82 0xcae16984d70ace 0x2d2c2ae8a7109b9)) (q (w 0x104c063832b0752 0x1641698419083e 0x14f42914037806e 0x31e01b88da80b3) (w 0x1d9a169ce251109 0x1f82195c139025e 0x10963eb87d31536 0x128e01b80e9099d))) (q (q (w 0x38343cd8cef0fb1 0x140672a885e89af 0x1dda290c13d1121 0x4f43eb4523829a) (w 0x148629087e08a4b 0x14f63eb812f0f71 0x1e8a2a0c1350f0d 0x51c3bc45458296)) (q (w 0x193a34ece650f36 0x21f2327c037031a 0x22f46b145258a4a 0x31343f146af8d66) (w 0x150609785408d6f 0x221a3a2cd351125 0x2a9240bc85d0806 0x4e43b948cd872a))))) (q (q (q (q (w 0x151444848db8fa6 0x1eec09787d88a8b 0x2dc06948ef9ca6 0x100c3f149398122) (w 0x5143dc49438fa6 0x2686120832292bb 0x1ea24d1c4031be5 0x15062a08789027e)) (q (w 0x1be24d8c0570c9d 0xdc245848f0872 0x26ce20188ac8df3 0x26ca4dac1991b15) (w 0xdc1f283e3072a 0x22a40c6882c9367 0x52c15e8db093cf 0x20b44d887e293d3))) (q (q (w 0x24c43cf49b19152 0x1ea40a187689263 0x1f140a288929403 0x225409e87e4945b) (w 0x208c09e87cc94ab 0x299e01b8a9894c7 0x29ae0918e470251 0x1992195c32b1401)) (q (w 0x2ec415a82b704c6 0xdc08b4665833a 0x46e01b811a822f 0x14da23cc03708f1) (w 0xdc2994537806e 0x46601b81188a67 0x134208ec0370239 0xdc26744d1806e)))) (q (q (q (w 0x133601b84cc899f 0x14c229ac0370a69 0xdc23e4531806e 0x11fe01b847e88fb) (w 0x134a23dc03708f5 0xdc1f044d3806e 0xf8e01b83e287c3 0xf921efc03707bd)) (q (w 0xdc49743e5806e 0x199e01b8666925f 0x26aa4dbc037136d 0xdc54b49ab806e) (w 0x260601b89809403 0x2a52539c0371509 0xdc35e4a7d806e 0x19be01b866e8d7b))) (q (q (w 0x2aca3aec0370eb9 0xdc4824a85806e 0x188e01b8622920b 0x2d9254ac03716e1) (w 0xdc1744a97806e 0x2a6601b8b1a85d3 0x2d8a021c0370085 0xdc4bc4ab3806e)) (q (w 0x2afe01b8b9892f3 0x252230dc0370c35 0xdc5154949806e 0x2b3601b8b4e9457) (w 0x290a471c03711c5 0xdc5864a43806e 0x259e01b896695b7 0x23a247bc03711ed)))))) (q (q (q (q (q (w 0xdc5cd48e9806e 0xc5e01b8316961b 0x25fa588c03717b9 0xdc345497f806e) (w 0x1d6e01b875a8d17 0x4b257cc03715f1 0xdc437412d806e 0x28ce01b8a3290df)) (q (w 0x347a3afc0370ebd 0xdc4604b1b806e 0x2d3601b8d569183 0x367a5a7c037183d) (w 0xdc4b44b63806e 0x2d9601b8d7492d3 0x20325b8c0371b79 0xdc6b9480d806e))) (q (q (w 0x2e6601b8d6c96ff 0x37625cdc0371c15 0xdc6db4b9f806e 0x201601b88049757) (w 0x34625eec0371b39 0xdc70e4c1f806e 0x26a601b89a89843 0x2c9a5d6c0371759)) (q (w 0xdc7044b27806e 0x2b3e01b8ace9857 0x36620a0c0370281 0xdc3a44c4d806e) (w 0x31ae01b8dfa8e93 0x365a65ec0371b69 0xdc7184cd9806e 0x15a601b856899b7)))) (q (q (q (w 0x241201bc0370901 0x1bec48244819816 0x3376119861a9817 0x11f266fc03d0092) (w 0x20d43e64cef8dda 0x10e423f483599ce 0x25964b2847e99cf 0x221267cc34d08fd)) (q (w 0x25144b34d0383aa 0x259e6038230928b 0x146e1ca851b10ed 0x2cc2603c0470235) (w 0x253420b8d199326 0x8560f082149a3f 0x14d2597cb2f07c5 0x127436348d991b2))) (q (q (w 0xd141f14d358936 0x355e632861a9a6f 0x34041928d63856e 0x8c46468b509adb) (w 0x9c46664c8d84a2 0x271606189c49ae7 0x1cbc29a83bf0bc1 0xf8a1dfc4090e02)) (q (w 0x139c29a4d7580ae 0xc410a4d7b87f6 0xa2c23142158622 0x294a145c2af0916) (w 0x30e42cd446389c6 0x1ae449d85328b37 0x362606f81189873 0x362e45e87010a6d))))) (q (q (q (q (w 0x1afa6caccd90806 0x6ac1104d9788a2 0x3c0d58a769b33 0x4641128223004e) (w 0x9fc47d868d0236 0x36762258aae94ef 0x88c00780270c71 0x234c66c8119044a)) (q (w 0x72266cc057117a 0x7260cd85930592 0x295a6cfc9970a69 0x5440914db58e86) (w 0x36f60d98b749b6f 0xc9a351cd990d45 0x29de35d832914ee 0x366635d868d1b71))) (q (q (w 0xaca145c28b0c21 0x123c145837d15d6 0xc8a1bec4b3059a 0x18dc0ba82b905f6) (w 0x61c0c581cd03a6 0x1aec34682250446 0x36e645b80da95d7 0x374e06988b70101)) (q (w 0x4746ecc8fb0cdd 0x37ee4b88a849bdf 0xbb2695c0c71a55 0x1bf427e4e098396) (w 0x383611c88c09c17 0xf8a70ac1d505d1 0x38762018537132e 0xfd2712c30d1a01)))) (q (q (q (w 0x18411b85b31522 0x18fc67d4e3183ce 0xdec5444e338cc6 0x90c45d43818702) (w 0x391e0a981229177 0xfda724c4e90999 0x22c4f049bf937e 0x118e17c84629ca7)) (q (w 0x1c0272ac3111989 0x79c5fa47398e72 0x398e16582ae9cbf 0x101429a89971759) (w 0x2eb60ce8582932f 0x39962d985cf142d 0x299a738c4b30515 0x11042694e738882))) (q (q (w 0x39de2a588ae9ceb 0x60a73cc2250c35 0x355273dc2d1059e 0x4d46ac4e7d807a) (w 0x3a06220847e9cff 0x18ea741c0210c59 0x3843e34e85848a 0x2de60638b789d0f)) (q (w 0x20da744c441099d 0x1cb43dd4e8b8dd2 0x1cf43ae4e8d9072 0x3a46063872e9d1f) (w 0x258467d4e938bc6 0x3a5e12683269d2b 0x17824a4c4411291 0x78c6c64e99849a)))))))) (q (q (q (q (q (q (q (w 0x3a6e09a8a8e9b1b 0xf8274ec24116f1 0x18f4542451b8a36 0x1afa74fc4410c7b) (w 0x266427784ed0a3e 0x2a1454d834f068e 0x2c32277c3950dfe 0x16aa28fc55b0aaa)) (q (w 0x13ba750c16d02e2 0x110437f851f065a 0xe5454287231d42 0x147e02b811c89df) (w 0x19ba751c54f1801 0x37ec5294b219642 0x188a753c2f91d4b 0x3aa60e58a7594ea))) (q (q (w 0x14ca755c50b1b89 0x10a40404ead89d2 0x24408244298066 0x5e40be825e9d5f) (w 0x3ace39386229d63 0x2b4e2df80c715a5 0x70401e8d370b01 0x34de0cc8c09046e)) (q (w 0x318a75ac1a30461 0xe8c60640dd81ba 0x303647c83f307ea 0x14da75bc40f0a69) (w 0x9344e04eb98806 0x3aee36e89049383 0x32d275ec39514e9 0x32d608c811b0152)))) (q (q (q (w 0x60a75fc4e912fd 0x134a760c311061e 0x3b162208ec3872a 0x3b1e410881d1056) (w 0x1f4c3eb8ec50fc1 0x37ee6fd86209d8b 0x1cca764c12b1181 0x28042ff85c50b86)) (q (w 0x1d2c30f862112fe 0x7444fa45c3818e 0x46417380230012 0x1aa448286431532) (w 0x125c36342e7950a 0x3aec3844733892a 0x10041fe86c68e13 0x3b2e0448a0e8803))) (q (q (w 0x2c42766c4fb12fd 0x33bc4824b118286 0x2b32767c34d19df 0xc046fd4ed1849a) (w 0xfd41bd8bd49bf7 0x152c454437b87e6 0x3b56097872c9da7 0x32b46fb828d055d)) (q (w 0x170a76bc1971142 0x10e4300889318ea 0x22c42fd85f70c4e 0x6c415b82af04c6) (w 0x1cf435d856d064a 0x1d7433789ab0e26 0x1fec42b88ad0a96 0xbe44548185113e))))) (q (q (q (q (w 0x24843c145c38f8a 0x4bc51681430fc6 0x153c2d985c30f8a 0x3b5c10882030622) (w 0x37da2e1c9e5033a 0xa341188c030412 0x170e2e18b52945b 0x22c416382cb1bed)) (q (w 0x78451682ee9daf 0x170c15482a71dae 0x3b0456787c4854f 0xab405a81971c42) (w 0x170c45080891792 0x189c449813d054e 0x30c43c88b108de 0x170c05f87e30b86))) (q (q (w 0x27c3748888854f 0x641ad80d30ace 0x151c27185090a06 0x60c04c8eab096a) (w 0xd14634838d0c4e 0xaa6210806107ea 0xf1400c803b00f5 0x354143808e8b87)) (q (w 0x32404482928dd3 0xebc71883150dd2 0x60c01d86e980f6 0x29bc1a1846908d6) (w 0xdec2e185d514e2 0x10840308c69078a 0x1bb44824a2d8552 0x110476bc4791c63)))) (q (q (q (w 0x12d42b387350a7a 0x28b42a38493095a 0xfd41a289350552 0x16aa154c42100c2) (w 0x2cc09347359d66 0x3ace25a8546945b 0x1f9c23e8dbb0fad 0x1eba76dce311db3)) (q (w 0x1b3c3f24edd9356 0x60c5498eab1dba 0x1ec2b380cf0196 0x12b425d84b50792) (w 0xfd41a28c690926 0x32e154842100c2 0x29bc234846b0dd1 0x1842e1850f0076))) (q (q (w 0xadc5bc40cf878a 0x142400c8c770dd3 0xf140c185d5019e 0x108463480cb0a8e) (w 0x95412882590552 0x170c53840cb8472 0xe8c25a85470a06 0x28b406540cf8842)) (q (w 0x31a40308251019e 0x1d2c3228b268197 0x2414063866f0df6 0x33e08482f30976) (w 0x82418c80911d55 0x3ac40f584b5019e 0x2f5431483a50792 0x33e06584b9096a)))))) (q (q (q (q (q (w 0x7ae74582ff0645 0x1ea43dc8aed0f61 0x20dc29e89088553 0x7ac2fd84730fce) (w 0xadc064808f04c6 0x1acc3ae873d0dda 0x241437d82a9018e 0x2b6c29e88c08193)) (q (w 0x35404f8e8b05fe 0x241437d82a90192 0x8242d982f30a92 0x6fc03d820d0402) (w 0x11ac4e385670952 0x8e42848a6f0686 0xf141d784e3071a 0x3442064c3450a8e))) (q (q (w 0x24403d80db0416 0xfb40648c490032 0x151c3148bbf0196 0x277a064c421019e) (w 0x36c0698d11016a 0x11ac048850e837f 0x3241fa8075037e 0x18a42a38627078a)) (q (w 0x3260658421019e 0x894067c68d0cdd 0x2140f5c2b5030a 0x277c30d80b5037e) (w 0x1ec5c6803d1a22 0x140c53884a90032 0x12d431485470c4e 0x8e421080c90746)))) (q (q (q (w 0x1d0c270407b8196 0x2e341ae8d1113be 0x18a4313853b14e2 0xfcc1f7807509ba) (w 0x32603d80cb0842 0x36468881eb13bd 0x14ec0df8083010a 0x186c31486270472)) (q (w 0x12b42498eda837f 0x34440da857d1c22 0x24441e9820d04be 0x12b425a88150ace) (w 0x1c41a281bf0a8e 0xfbc01e805f00ea 0x1084314862707e6 0x1c6064807b0196))) (q (q (w 0x210a03ac12f0f8d 0x307a03dc88701d2 0x186a064c0df0606 0x389444880cb941e) (w 0x20e444988ef1972 0x25c444a80c90c4a 0x31d43378a850d76 0x434045808901e6)) (q (w 0xbe45ee861a8193 0xa920dfc2f1141e 0x20e4566826b16ca 0x19bc3508667037e) (w 0x37ea0dfc6251126 0x2e3c26d85c909c6 0xaec15c887d15d6 0x290c08880e50642))))) (q (q (q (q (w 0x9ac60f8a0901d2 0x222c3f9884d0602 0x7ae31288930d42 0x124c5b08a8d1941) (w 0x60c73d801701b6 0x20e41788d090622 0x4d43cd80b703d6 0x167c0df812b035a)) (q (w 0x20c044809f111a 0x3243dd810d0116 0x32648286ed0cde 0x60c2a5881f111d) (w 0x138c63a8549180a 0x80c0e58a530b4e 0xbc417b874705f2 0x224c0458089111a))) (q (q (w 0x2a144b886230e4e 0x6fe31287451122 0xaf43ec80b30f35 0x21f460f8a0901d2) (w 0xc046fd84e309b6 0x19bc350808b013e 0x1e6a0f5c6250e8a 0x31d415e877902b6)) (q (w 0xc9c5298325049a 0xbc40df82f90256 0x22444881eb1072 0x1aec31288930116) (w 0x7ae54289710cde 0xab43ec80c914c5 0x61401e82b7024a 0x2d3c11183230256)))) (q (q (q (w 0x9045ee86bb0d1a 0xbe40e5861b0cde 0x22417882f7141e 0x1f62100c6251126) (w 0xaf43cd80b30192 0x19bc350809f1412 0x18da064c2011072 0x29340ba885f00a6)) (q (w 0x2f9443e82470496 0x3a407283270cce 0x1f642b38e9b026a 0x2d405f80c30f36) (w 0x1aec47d80c91046 0x80441c83010cde 0x27c44587f3109a 0x32631288930116))) (q (q (w 0x230c27184db10f9 0x34240c142019bf6 0x80c0b381631b36 0xbc417b8747037e) (w 0x23ec01e82011072 0x1f6409a866f0cce 0x208c05a80bf0f36 0x1894064874503d6)) (q (w 0x22c044809f111a 0x2b7c33740c9912a 0x7ae0e58a42837f 0x378a100c26b05d1) (w 0x9ac096820b928e 0x83612b8c08825b 0xaa650489611595 0xcbc19985a510a9))))))) (q (q (q (q (q (q (w 0xc8e3208ae4855b 0xaec17e8d290231 0x230447d80a90572 0xebe337866716f2) (w 0x318c17282fb0c69 0x201c6be43d3822a 0x1a6c1e98a990d7a 0x14c1e9c66f0c8a)) (q (w 0xebc17e82bb009a 0x31c35983270652 0xa7c16c8324875f 0x33d2254c1a9035e) (w 0x2e144f044bb8b7e 0xc8e1918d008a1f 0x22e229dc15b18a9 0x6d447e45c38752))) (q (q (w 0x3a8a320c1e70466 0x79c12a80611812 0x4d440247b98c82 0xe245324805857a) (w 0x38021c4c0d101aa 0xf9240ac2c9058a 0x9bc157490980ae 0x25945e74911858a)) (q (w 0x281c2704961815a 0xbe446049df89ba 0x28b61298182940f 0x298e1378e610462) (w 0x216a532c4030ebd 0x217443388651a9e 0x1e6c09a87d890b7 0x26f44474a6f9bea)))) (q (q (q (w 0x1f4c5d987e2937b 0x12643b24adb8fc2 0x2804640847a95bf 0x296a576c75d0dd6) (w 0x1adc2ef4b278482 0xd347404b658fc6 0xee1e4803a971b 0x22121e4c2410fc5)) (q (w 0x3884449402f805e 0x17062e08b00980b 0x1a3a62ac14b1c35 0x13ac4bf4c69980a) (w 0x32866638a8498ef 0x21a2663cdad064d 0x31843ec4cf58482 0x380602b87de9a23))) (q (q (w 0x224a708ce6d1119 0x25fa64ccd871932 0x26ec6504d879a22 0x79c2d94ca18fbe) (w 0x30142018c6c9c37 0x39b66ec89129c43 0x36f2740c4e916c5 0x27b40c14e8b86e6)) (q (w 0x34b43334e9b836e 0x189444f81751d47 0x6bc0b7861b0482 0x2a62758c0a504f6) (w 0x238a659c6671966 0xd141fa8edb87f2 0x189c411849908fa 0x1db4659881d00c2))))) (q (q (q (q (w 0x1a4c416826d049a 0x209433686350c4a 0xadc0b78eb118ca 0xaf45bf827b035e) (w 0x3a8c30d466d814a 0x20bc4518c6502ea 0x6bc15b816f0cda 0xaf40528b7f04f6)) (q (w 0x186c6328bd284f7 0xaf413d82470476 0xdbc2ee427b856e 0x66c5a9466d86d6) (w 0xfdc1e183f48d27 0x2dfe1058a7c8787 0x128e25185f11af1 0x1aa44cc897105ca))) (q (q (w 0x13a448980e90cc2 0x2a644858af89d47 0x3ac606184909217 0x81a76ec1550245) (w 0x9046f442078ac2 0x288e0f28a229dbf 0x722549c2c51525 0x57c75541c984ba)) (q (w 0xf1e1e783c684bb 0x2e3a038c16100e1 0x18c4ed4b8f82da 0x365e1988d9693b7) (w 0x3782755c46f1db1 0x5142b44de18662 0x36d60618db48ad3 0x39921bec0bd06f9)))) (q (q (q (w 0x59406d4e6583ce 0x33e60568cf89db3 0x146c1f18d4310d9 0x21b605287988a37) (w 0x38a2024c0490f05 0x36126a1c8e31d9a 0x8fc3bc4d859d76 0x238c6448a009dc3)) (q (w 0x126427487989913 0x20e2771c5370a6a 0x1bdc08c4ee59c76 0x10e426746f7899e) (w 0x1e6405188209dcf 0x83e10781069dd3 0x302276cc01b1db1 0x1f3a775cbfd0382))) (q (q (w 0x20ca776c7d70ffe 0x3bbe3e9885d01d2 0x3af2761c0e91d85 0x21f442f88910e8a) (w 0x4ec202897e9de3 0x4ac08488ee8277 0x3bd663588b09de7 0x3bde3f1824d0ed1)) (q (w 0x362c08c4eed9dda 0x3be605b8e4a9b17 0x5c77dc8d11271 0x1f6277ec12b1bea) (w 0x9344604eff9b0e 0x342e68587d89e03 0x3c0e3f1805710d1 0x23a782c03d1251)))))) (q (q (q (q (q (w 0xc343d84f07816e 0x13a442e4f098602 0x28b612b8a2c9e17 0x422786c34d08f1) (w 0xb041944f0f8066 0x1b143638175179a 0xecc1cf4f119a7a 0x3c5605a8bb09e27)) (q (w 0x16ea78bc03d0c9d 0x25aa103c5b1040e 0x15242a785fb04c6 0x37e66fc88689e33) (w 0x3c6e41480ad0fbd 0x268e29989a30a61 0x37243dd81430ef1 0x3c7620188429b93))) (q (q (w 0xf7c1da832f157d 0x3c7e52788c0957f 0x14cc29b83ff0b41 0x2edc0fd86349e43) (w 0xc9c19281af0c42 0x3c961ba85a09e47 0xb8c01381f1171d 0x396c1574f2785ca)) (q (w 0xdc40fc4e5b856e 0x94412a8a4883f3 0xbac60180d09e53 0x334a795c089010a) (w 0x1b742a483e516a2 0xf411689050e6a 0x3cb60e587d50fa6 0x1e41e68b610fc9)))) (q (q (q (w 0x3ca400b87dd00fe 0x394c62c8f2c80f3 0x36c03c80610fa6 0x24400b8e4b1df2) (w 0x1e650787e105ee 0x1cc2168dc70fad 0x174c79685eb072a 0x18421487d31dfa)) (q (w 0x6dc0e289d30c56 0xbdc3f0807905a2 0x5dc3ee8f2b141e 0x3ca447787d9002e) (w 0x110421240738256 0xeb43ea8c4b0fae 0x40c27180331dfa 0x1f740308091020e))) (q (q (w 0x2fbc09588ef0fb2 0x6dc6dc810680f3 0x1fc3ee82350122 0x1cc03c8f29002e) (w 0x1f92039c12b11de 0x1ce03980798c4e 0x23ba212c07914dd 0x5e4039442980f2)) (q (w 0x373c6a34073884a 0x373c523842900e6 0x40a039c42900e6 0x3bdc46044258122) (w 0x1f766058c5a8853 0x1ec2523c39507c1 0x338c41b80e119d2 0x338e0ea886698b3))))) (q (q (q (q (w 0x10ea674c1d51019 0x208221dc04d00a6 0x4e453b4d479b86 0x227c42b8a510f06) (w 0x4bc3e24db98ff6 0x9042f04dc38fc6 0x2f165e2856a9b8f 0x373e4358ef51129)) (q (w 0x14d446a84971b65 0x22540a6878491ab 0x6141a688e89deb 0xadc72d82ab10f6) (w 0x1e1272dc7e5017e 0x18d277ec7c702a2 0xae415d8be11a66 0x74c027864e9a67))) (q (q (w 0xecc1dd85a49e53 0x6cc0d5856c9e5b 0x4d425a87649e5f 0x3cc63b4877d035a) (w 0x3cce3d38a0b16b1 0x3cd63c381450f35 0x3cde420854b107d 0x2fd2622cc451055)) (q (w 0xe041a14f3980c6 0x2cc55c4f3b9746 0x163638f858c9e7b 0x77a38fc6dd07c9) (w 0xd4435f4f3f8cfe 0xdac21f8ca3004e 0x152c62d83e51e5a 0x25041ca8a471536)))) (q (q (q (w 0x241437d86230e4e 0x108420f8a508d7f 0x4ac09281ac883f 0x26060a2898098b7) (w 0x3cb63c181390fc5 0x106625c84190a8d 0x12e62bd86090cd5 0x238a57fc44915fd)) (q (w 0x134a0a4c4050292 0x3d0e2208f4181d2 0x4627a2ce8f0bf5 0x11453b4dd99bb2) (w 0x117c0694f47847e 0x22444de8aa49e93 0x2a045ee4f4b9126 0x21fc65488709e9b))) (q (q (w 0x1842438c55b0aaa 0x1143f14ca98c0e 0x238c6864f4f8f06 0x7146564d0d920a) (w 0x32b62af82b3056a 0x3d463d381350fc9 0x3d4e3f1813d1125 0x224a7a3cf470cdd)) (q (w 0x230a7aac8391636 0x3d2245fcacb117e 0x1a4c2a74f4988ca 0x3d5e0458a4c8d27) (w 0x3d66477862700e9 0xbe478486730c35 0x28027adc3251b7e 0x38bc63a88ef1c52))))))))) (q (q (q (q (q (q (q (q (w 0xabc04580bf1396 0x3d7631387bb04ea 0x2b344bf85d91bf5 0x1f1431387bb1ebf) (w 0x3d767ae87b10c4a 0x3d74095899111dd 0x3d76439862718ea 0x3d743d78c59183d)) (q (w 0x3166086830105ae 0x32cc3da80610d31 0x1ef415482b90c6a 0x9ac18087b30f56) (w 0x261234ccf5d0f5e 0x1e1c2b38cb38966 0x1a6404f80a3015a 0x92c11c8f5d0f5e))) (q (q (w 0x1d9c120861b048e 0x316431287c5049a 0x1a5c50e4699959a 0x1e1c15e83250d66) (w 0x8d40c2812502aa 0x93430d876700ba 0x18943e282390482 0x1ea41808f5d0f5e)) (q (w 0x19ba34ccacd0d32 0x17430d824115d6 0x23bc6e48125007a 0x1eac3de86990256) (w 0x18943e286270f66 0x3cd234ccf5d0f5e 0x2876095814b12f6 0x30e61928c751871)))) (q (q (q (w 0x48c17c8e290116 0x1eec50e8d23146e 0xbe461c4c598c4e 0x186a61ccbc90116) (w 0x38a461c8a6b1d3a 0x1eec50e86250f8a 0x3d743d78787057a 0x2343234c398c4e)) (q (w 0x1ed41208403185a 0x29ac01e805f0c36 0x5a461c80c10252 0x1f143c382bd18b2) (w 0x28747ae87af0c4a 0x3c02323c6270f76 0x25fa616c2f105f2 0x388c616808d18ea))) (q (q (w 0x28743238e430ece 0x18943e286270f76 0x186a323c6990f62 0xbcc5f781cb1176) (w 0xc9c52d82f90f86 0x1c1435d868d139a 0x189c3dd8e230e16 0x18943e28767049a)) (q (w 0x21c06a8e288e0b 0x31d42498b950116 0x14d429b84e31882 0x18940b28e230e0a) (w 0x189c47787a90f76 0x92c1238b748e0b 0x1d7c5a68aed06ea 0x186c50787c311ee))))) (q (q (q (q (w 0xbe413c81cb17ba 0xbc46b782f7015a 0x2e54046838d0f6e 0x138c6208c7509ba) (w 0x18943e287bb0f56 0x23bc3d48f5d0f5e 0x23bc3dd897f0c4e 0x1a643d886470c4e)) (q (w 0x283c48c8bee985b 0x189475387c49233 0x30e475482f29873 0xe3448c87c30b7e) (w 0x1f140308c2707e6 0x34ea61cc7050c4a 0xc2c1838a770576 0x9045ee866f16f2))) (q (q (w 0x2e5436787b69a77 0x138c6208529068a 0x186c0308c3907ea 0x1ecc3d587bd1a76) (w 0x23bc3d48f5d0f5e 0x100c3da83f90e0a 0x189c3dd86250f8a 0x191c34c87b1185a)) (q (w 0x1a6605686668c8f 0x3372382ce3108fd 0x1ed23dbc2390482 0x24ec55d85351646) (w 0x189c3dd8f5b0d72 0x191c15b86250f8a 0x2c8e31387bb143a 0x274c02e816918b1)))) (q (q (q (w 0x1efc70f82d1036e 0x27b432382b70c4e 0x191a591c6471646 0x294c3e14c2d93da) (w 0xbe44e889711873 0x1f147ad86730d6a 0x23bc32382b70c4a 0x199a62cc6271646)) (q (w 0x1e1c4e980a3007a 0xb2c16881b70f5e 0x23bc6168c591c3e 0x189c3df8b230f52) (w 0x274461c41b78c8e 0x72c17982f90632 0xfe41f9803d0446 0x234c4b8893b0a6a))) (q (q (w 0x1ed435986b50d72 0x189c3dd8db11202 0x186c1208647056e 0x274e31287c5036e) (w 0x274c50eca1d11dd 0x38a24e9c6270f76 0x14cc0c287c1186a 0x234c49d8e3911fe)) (q (w 0x27a435986b90f6a 0x1ebc3c3814b1606 0x2dbc16382cf0396 0x6dc30d824113a6) (w 0x18943e286270f76 0x186a0dbc6470c16 0x72c01e80610446 0x388c2ec85b707e6)))))) (q (q (q (q (q (w 0x1f0c2de87b507f2 0x294c3108abb0a6a 0x1ae446989711276 0x1eec19286b30d6a) (w 0xadc31287c50c4e 0x28740db8f090c8e 0x31020dbc6270f76 0x138c31387bb09ba)) (q (w 0x28743dd41b7836e 0x265c3b345d98c4e 0x186c4c4805d0f6a 0x31d4094803d1d3a) (w 0x189c3dd808d0112 0xe3415b86250f8a 0x17644f68d6f036e 0x9d46b749d38c8e))) (q (q (w 0x159a4f4c64713da 0x1acc34b8af31a26 0x35bc131860d056e 0x274c3d4864713da) (w 0x29d24e9c9e90f5e 0xbcc3e181cb0b7e 0xc9430d82f917de 0x1f142ec89d31b7e)) (q (w 0xe3432382b70c4a 0x28943da45d9836e 0x2c824e9c03d00be 0x3c2432389e9856e) (w 0x9045754a1d8bb2 0xf44e9861b0dbe 0x3cd405981251572 0x4ac477814b1b92)))) (q (q (q (w 0x1eac3de87af143a 0x1f1431387bb0f66 0x1ec40db838d0c4a 0x31c35941b78bb2) (w 0x6dc166878716b2 0x191c15b86270f76 0x16da0dbc5d91e12 0xf44b045cf8b9e)) (q (w 0x17a42be45d9868a 0x4ac09188ee8bd3 0x15f40e28c908c8f 0xe2c0e3859c838b) (w 0x6de0db87c6838f 0x21c6b789ed01a9 0x23c0498d6e8717 0x366433740938716))) (q (q (w 0x16766d185b28717 0x23c23c3c8f70fc5 0x9343c047ab80be 0x25861e183428f7b) (w 0x230a4e9c4b316a9 0x18c70c4a1d8146 0x202c4b04a759016 0x1534586496186c2)) (q (w 0x18dc54f870f0bfe 0x223a581c397072a 0x6745a84b239c1e 0x2dbe0a9899096ab) (w 0x324a616c1591a39 0x328c3fc4c3982ae 0x217a620c16d02e2 0x290a62cc8910fba))))) (q (q (q (q (w 0x1c9c2df85a70bde 0x32461808ad30c46 0x2b2c57c810f0541 0x1a8435d82b904ca) (w 0x13f2649c3010cde 0x262c2068de301d2 0x2f3437e86c704d6 0xee4180866f0c8a)) (q (w 0x2c4a27ecc931bf6 0xaec1dc8c9106e6 0x2734492875f0bbe 0x116c33786bb0c46) (w 0x16fc6fd830115a6 0x21ac5c3856686e7 0x168c2f683df08f2 0x11f22d1c6ed0dba))) (q (q (w 0x110c31b83e30012 0x17ec55284c7073a 0xdd42c388ab0b46 0x21643fe86c706de) (w 0x241437686dd1146 0x2a1439d86230e4e 0xc04569845b0bae 0x21140ec85bf1bf6)) (q (w 0x2dd21cec6e50dae 0xe7419a8b730a96 0x37ec31187270bb6 0x5d442285bf179a) (w 0x228c12587fd048e 0x1f944b9886a866b 0xcd447b84fd0802 0x186c0e5826b0aa2)))) (q (q (q (w 0x8e41208c91179a 0x228c42c87fd06e6 0x37ec1808ad308b6 0xcd642288af0b7e) (w 0x1f941cec09f15a9 0x9946498acb0542 0x1a8435d83350572 0x8ca132c8450cde)) (q (w 0xd342b3433580ba 0x396c0468c3111d2 0x67445580bf1642 0xcd41188233030a) (w 0x21ac42282dd115e 0x1f940e5823912e6 0x2b7444a44c7941a 0x18dc00883e3080a))) (q (q (w 0x1ff46c882b902ea 0x27c41788a310b2 0x61414f82a5035e 0x25cc435823119be) (w 0x19bc350882f0472 0xcd227ec6231282 0x347219ac7e50396 0x1e1419a82391d92)) (q (w 0x28343f2884505ba 0x51c05987a6866b 0x131a2d1c8c115aa 0xcd42d184fd1cd2) (w 0x28340ec81cb0fca 0xb7416f88af03a2 0x1044034335908a 0x34a208bc11b022e))))))) (q (q (q (q (q (q (w 0x54469144c797ca 0x13941ff86c689fb 0x35ec69a8a0111c6 0x2de22f6c9051276) (w 0x27d2372c23d0582 0x2e4c08246fd8576 0x244069853b00de 0x367c1f049f582b6)) (q (w 0x138426d838d09c6 0x2c8432e81f895bb 0x13ec4828acf1d9a 0x378c4a38d889627) (w 0x2dd62018ecc928f 0x31ac201847507c5 0x324e143896a9923 0x31da66fc0b91761))) (q (q (w 0x18e469a4c77828a 0x2b4c1418b209a53 0xfd269dcbcd160e 0x3092643c235190e) (w 0x2f0c29b4c2586ba 0x22f4375870108fa 0x6d42c046638cc6 0x104c5ec41b58382)) (q (w 0x79c54882308827 0x30247604bc39a4a 0x368e1048cd69b3f 0x2a6459082db0d79) (w 0x333c6d182ee9b63 0xbca177c19d0462 0xe340e584dd08c6 0x118e2df8aa50b4e)))) (q (q (q (w 0x3a7261ecebb1879 0x4e45664da3856e 0xadc6324e0f849a 0x387e6c88b209c33) (w 0x388e0238b2f180d 0x11ce2958473099d 0xc7e406831f169d 0xf8a076c65901d9)) (q (w 0x133454f8055069e 0x125c29784950a56 0x139427389768cb3 0x110451b879689cf) (w 0x38a63cd812b1bea 0x1bb437d865908f5 0x1e5c04f89050dba 0x1e743c58a370246))) (q (q (w 0x37d40958d1d0f1a 0x196634e879b1c52 0x105c1e18033154d 0x19645638794882f) (w 0x1a743cd8df51e6a 0x37d45638f348cb3 0xb8a3cbc69d0f36 0x2a9e13588f50432)) (q (w 0x72c57582f71c75 0x904512868b0dbe 0x1e9c31287a518aa 0x22404584e1071a) (w 0x1e2c0928123007a 0x1e343c7879d0f26 0x264432c87991a3a 0x1a743cd8df50256))))) (q (q (q (q (w 0x21aa345c7970f2a 0x20b23c5c785008e 0x22223c6c7a5014e 0x35523c7c47f0882) (w 0x46c3f24797868a 0x1f923cec03d00c6 0x315601e80630cce 0xbe462a8e0d0465)) (q (w 0x281c1794c5585e6 0x1f9411881390472 0x28fc030878500c6 0x22546b48a009aab) (w 0x124c46884ad151a 0x1e9c79580d70256 0x229405680a310f6 0x1e9a6fac085011a))) (q (q (w 0x1e74095813301a2 0x37d4152869f0c86 0xbdc1318089010a 0x18c3f28c0305e6) (w 0x6e40c280610f0a 0x35540cb882f147e 0x3154056887a8267 0x1f9475a8075155e)) (q (w 0x20bc4c482090622 0x9d4044808d193e 0x4cc17982f717d6 0x22bc62b88888267) (w 0x1e7609c88c08d3f 0x353c43d813314ad 0x1cf4455808d0112 0x222262ac2630eba)))) (q (q (q (w 0x2344578c5513c2 0x138c3104c558266 0xf941a6887b172a 0x84464f8641007a) (w 0x300470d838d0b7a 0x1b743a58c55188e 0x22ac4358905018e 0xbe4139854f0266)) (q (w 0x187a62ac2f705e6 0x327c17c8311195e 0x1b1262bcbeb05e6 0xf941f083b106d6) (w 0x27441c683ab0bfe 0xdac00883589aab 0xe5454d83e508ee 0x1a0c6aa88af0d3e))) (q (q (w 0xa0c15d863502ea 0x1d2c152829f18ae 0x19bc06386dd0d42 0x1ff44518859120a) (w 0x7bc2b2813310d6 0xf417b82631112 0x6141888caf184e 0x824118819d105e)) (q (w 0x315464f8c5785e6 0x241436e8d36995f 0x1e1469bc8b1080e 0x21ac65787b9041a) (w 0x79c62a8beb0266 0x21ac1068d36995f 0x34de0f38c550266 0x18ac28884330bd5)))))) (q (q (q (q (q (w 0x23426d81230a7e 0x8c42ba808900ce 0x28f41088311074e 0x4cc64f89d10412) (w 0x32bc5f582f705e6 0x1e1469b81e718aa 0x14fe02e81288423 0x2fac3208c27193d)) (q (w 0x258c5e74caf83ce 0x1f94545807510f6 0x174044882f011a 0x8c41088185033a) (w 0x8241888c571cca 0xbcc62a88a5193e 0x79c17b826317d6 0x2302108ccaf007a))) (q (q (w 0xbdc033808915aa 0x8e465782f305f2 0x84462a8c0904aa 0x2d4a108c1e70266) (w 0x2fc4b58c55045a 0x35144554c5784ea 0x328c203854b1162 0x60c4f088890d3e)) (q (w 0x1c9c178808d04e6 0x22bc45285510c46 0x32be0f081cb10d6 0x34de05987590f8d) (w 0x10140a68f331d9a 0x31c3598629112a 0xbe42d1824d1162 0x18c435803d195e)))) (q (q (q (w 0x20bc02e87850422 0x23417b45a398ae 0x18a444a4c5793c2 0x1a7c20384051162) (w 0xf42d18c57080f 0x1e14108806310d6 0xaac41745a380ba 0x32be1928bcf056e)) (q (w 0x295412e84b513e9 0x190c65780751ea2 0x241417c822d0d66 0x21ec17882f7018e) (w 0x394c225808d010e 0x229401e806713c2 0x27d610885a30fca 0x32be3c281390fc9))) (q (q (w 0x101a6aac6291161 0x27d4108886b007a 0x37d63148a54880f 0x72c62a8d9f05e5) (w 0x229403a85bf1d7a 0xc3c1764d9f8fca 0x95464f807504e6 0x168c3f2822b04a2)) (q (w 0x37d46cf88b09c1b 0x222443585a3115e 0x1e14706821113ea 0x1afc1ac4407880e) (w 0x228c42c8a9b08ee 0x25041f280110ffa 0xd6643583950c46 0xd641dc84ed12ed))))) (q (q (q (q (w 0x39c31686390d9a 0xf9408c836b0022 0x241433389410c86 0x228c42c869f0c46) (w 0x22bc44483950ffa 0xf44fa840710d6 0xd662d187e50422 0xaac16482c50305)) (q (w 0x29441787a704ea 0xaae04f88a5015a 0x1b1c3e380751969 0x22c404785870122) (w 0x17dc2f5843908a6 0x15ac14e85850bf6 0xf41a283eb0ae2 0x27c3fe88a310b2))) (q (q (w 0x3a5a1f5c0a30f4e 0x101e17882f90272 0x399c20a84471469 0xfac1f784071162) (w 0x1843c2822b114a 0x2e9c41780a30f4e 0x1acc3ae873d0e26 0xe344828643018e)) (q (w 0x1c9c2d383b70b7a 0x22ac2a587350c46 0x784155887b1846 0x154411685a30fca) (w 0x4cc0e58211115e 0x4e408c43eb86b2 0x17ec27088890996 0xe341f58263011a)))) (q (q (q (w 0x241439a873d0c86 0x308c455854b0eba 0x22bc01e82ab10f6 0x7840e585a30fca) (w 0x1843c28133045a 0xaae108855106b2 0xaac3f28caf0ccd 0xf42d1835900c2)) (q (w 0x241c6e188c08557 0x1d2c59443eb9086 0x101e0638af914ce 0x20ca20ac0571bb1) (w 0x132e20a885d1756 0x21044198a651085 0x20cc09687b48d3f 0x4b63e98795103a))) (q (q (w 0x1f8c45684ef110d 0x1b363648ec68d7f 0x1d923dac1fb0b95 0x1e224fac769026a) (w 0x1e264fa81470272 0xb924fac1e505e5 0x1d6a51ac0e90602 0x1b5c54a8ab3076e)) (q (w 0xf8c01280530c72 0x2ca648286dd07be 0x32d6073839709a5 0x3c9a59acb3507c1) (w 0x367e0d7826b0572 0x301a652c2531949 0x21a26ecc40511b2 0x22cc73c40498092)))))))) (q (q (q (q (q (q (q (w 0xb840f883269167 0xae414c863505fa 0xb8632286bb0576 0x3542706c9071085) (w 0x189444944bd897a 0x223c61885671b0a 0x1de45d882b310e6 0x85c4aa8063007a)) (q (w 0x395453542b3817e 0x255605f883903c2 0xadc535c3011641 0xb1c34e818312aa) (w 0x17415982cd0596 0x3d2a159c88d157a 0x13c43ee495599ca 0x18945e184908fbb))) (q (q (w 0x1acc19382390422 0x30451b812b018e 0xbdc04682f305f2 0x22bc4e987a29787) (w 0x2345e18b21057a 0x4ac17982f705f2 0x26cc44847a3946e 0x122c2a18d45068a)) (q (w 0x219c01e8a570922 0x28dc4c489050dba 0x22142a880c10252 0x784139818313c6) (w 0x150e3d181e7113a 0x23c14780f90631 0x78451b854305e2 0x22b207cc7a30182)))) (q (q (q (w 0x23043de88af0c4a 0x3e404682f105f2 0x28dc09587a303ce 0x3e6060812900ba) (w 0x23dc4348a47110d 0xaf459045439932 0x274e24986108f47 0x32647788b1f11c6)) (q (w 0xadc1ac86250c4e 0xbc40e582f91642 0x112c223808d05ee 0x223476049e38b3e) (w 0x12cc64c816911c6 0x168c249812b0c4a 0x15f45fe822d05e6 0x295c2458a5d0aa2))) (q (q (w 0x28dc095898913c6 0x4a407c859f00ba 0x1b742a149e38182 0xd643128627120a) (w 0x17401e89890896 0xd662c280c10252 0x4a424586090b45 0x30407c89e306b2)) (q (w 0xd6617c8b2081f3 0x2d4c15b822d05da 0x4ac49f8e2f04ea 0x3e40608a370252) (w 0xbb64a2870c81f3 0x28da2a1c44b13c1 0x36445bc45a38256 0x251613586bc8e1b))))) (q (q (q (q (w 0x19c6311854b0ce1 0x42a4f1c86510ce 0x25ac6dd4097812e 0x23a441f4a5d813e) (w 0xa1431e4bc39082 0x19bc32282691a82 0x225422e87c69863 0x178474585de88bb)) (q (w 0x27ae01e89ea9a83 0x28021dec40d0779 0x52c32c4d5189c6 0x31ac419465999e2) (w 0x2072678c8431072 0xaf44a24e2998d6 0x385271dc7a5105a 0x14c08e4e1584d6))) (q (q (w 0x4c60988bf69cab 0x20b25fbc1cb0e69 0x4c45674e5b98d6 0x189c3d784931046) (w 0x38c43474131905e 0x3a2e0128e749cf3 0x26c07e8c4f0a8d 0x3f610483128137)) (q (w 0xa065ce82811045 0x142401980771d65 0x26c06940778032 0x29aa04dc033096a) (w 0x20d274bc8190502 0x388a753c09f1c2e 0x2e2a754c8bd132a 0x6cc6e04eb38a06)))) (q (q (q (w 0x321c65385ea9d8f 0x329e030842307e6 0x17da19ac33505c5 0x51441c4ec9852e) (w 0x1144b44f2b8f62 0x3d6e11e8d5e9e6b 0x3d760bb81e11d69 0x3d863e380e31111)) (q (w 0xa8615088dd053d 0x1f1a46ec18b13ed 0x13720a1c7850286 0x4c61d181310a0e) (w 0x209c1a1845f09b5 0x2e744118a0109c6 0x16927b1c2810926 0x20a46228671162a))) (q (q (w 0x20b436885bf1056 0xda43e5862512ee 0x20ac40e881b104a 0x207479d8f630aa2) (w 0x2a1439188e30772 0x208450084f3104e 0x124c5ce882315a2 0x100c5f646d18502)) (q (w 0x124c14088e30da2 0x2c32368cb9d1046 0x20ba22dc43d08b6 0x4c471446d18da2) (w 0xa0456888210da2 0x2f4c5ce88230926 0x6ee0dd81828263 0x3bc2368c28904ed)))))) (q (q (q (q (q (w 0x273c64c8dc912fe 0x25fc7108a00962b 0x207472d882297a7 0x39e44444bed8502) (w 0x125c54f4e21814e 0x396e47e85509c53 0x3cee41c8e2719e1 0x1de27b1cc6d10bd)) (q (w 0x189464c4adf95be 0x3d9e04f8d989ecb 0x3bc279dcee51e75 0x22525e9c9cf17a6) (w 0x8b45134f699ad2 0x249c4604f6b85e6 0x24d4139812b0472 0x8d42be855f0376))) (q (q (w 0xc920ddc55100c6 0xa8c34b86b3124e 0x2fcc04f812b1b22 0x327c094812504e6) (w 0x33ba493c063105e 0x27b414886110926 0x9346fb4f6d9ade 0x5441878ec10efa)) (q (w 0x4ac17c88c11eda 0x2240cc86251ed6 0x18c49a8129013e 0x6144938577068a) (w 0x3220ddc1bb0332 0x2bfc094812b1a86 0x24d440484db09fe 0xfe41a189bf17e6)))) (q (q (q (w 0x2ffc1e1855f0706 0x18c2a881bb0af6 0x17945f58caa8377 0x6ec0f38a290c82) (w 0x6ee3f7856700c6 0x32a227fc1e71829 0x2a0c1b1862b0676 0x48c0e081b502a6)) (q (w 0x24640448cab145a 0x154466b8a0f17d6 0x8c40dd8ae916a2 0x60a0dac1bb09fe) (w 0x8b457481c197d6 0x6d60dd81b50332 0x4ac5908bf31b21 0x23f219dc2f9024a))) (q (q (w 0x305c67744ff9ed6 0x15442b38bf317ae 0x98c17844ff89fe 0x17966c8882f0d7a) (w 0x13fc2f281570249 0x17961ca888889ff 0x3dac094809f09fd 0x2d4219dc1b50676)) (q (w 0x2f4a27fc5510376 0x189c1878b1502aa 0x4ac5f58f6b0396 0x22c09289e10c4a) (w 0x207c0c184ff0252 0x13fe0dd8ae90aa2 0x13fc0f386410381 0x6d40dd833b15d2))))) (q (q (q (q (w 0x67472d8b548383 0x186c0dd81b50382 0x13fe2788e888383 0x307c73986170c79) (w 0xf7a30bc26b0882 0x16fc338477d871a 0x23f631388a48fdf 0x136a493c1f503bd)) (q (w 0xfe42a34a298a06 0x2ba631288a49507 0x38444138e590f3d 0x23043df826b0296) (w 0x23f44468b9f1466 0x34747014b158c36 0x2f4e095814d1c22 0x22340bf818102f6))) (q (q (w 0x277432c4bff91fa 0x15a47af87bf1c22 0x21443fa855309d2 0x5fc41e88fd111a) (w 0x2ba4450818102f6 0x52c4988e108ad3 0x196647e888d0256 0x223432c8a191ebd)) (q (w 0x2ba447e88a1107a 0x16822b4c5691102 0x154c2df8d3b158a 0x23f444688510fea) (w 0x24c657488a10496 0x2d2c103880f10c5 0x13a44408931113a 0xd042ae8f5f1692)))) (q (q (q (w 0x1b7441e88fd111a 0x5ec57488a1120a 0x15a44ba8bd30302 0x226406386b30e5e) (w 0x5fc0bd88fd111a 0x29e444e42078302 0x81c30d8241162a 0x20f41808ae91142)) (q (w 0x2ba45a08a42840f 0x9ac2ae817f107a 0x157453c892d104e 0x15a6103883d0abe) (w 0xef415b89d30a6d 0x9ac1b9829f17fe 0x24b42be8827030a 0x157c2a985630aba))) (q (q (w 0x24ec10388510fea 0x180427988a5120a 0x3a9433786a115a6 0x20f41808569113a) (w 0x23f44468ae91142 0x186c1208b14840f 0x22842b4889d040e 0x81e41e830115d2)) (q (w 0x15a605e82cd1ce1 0x2ecc1258d3b1e49 0x154c5328c6b1576 0x23f444688510fea) (w 0x2ba445080c70e5e 0x177c0d98b06901f 0x24c42d088c116f2 0x2b1442887f50aa6))))))) (q (q (q (w 0x22842df80c70e5e 0x6ce47e888d15d2 0xc2c22b84091e21 0x30845008535176e) (w 0x202c56281b31d4a 0x154c2df880f10c6 0x196423788510fea 0x3e45248c7d1276)) (q (w 0x22340bf818102f6 0x1d2c39786b311fa 0x157470d889d018e 0x2ba445082070ac2) (w 0x124c30888a48367 0x22342af85631402 0x196474e82b711fa 0x2ba445081b30c36))) (w 0x8af 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,31738066279019207557824551),(3,1805979736741068806),(15,9150422815859045449759),(22,2028404384167864260245419238465542),(23,111834272372428192084607026),(27,1117019166056308833),(29,111611974221965),(33,12322888955985366491143),(36,8855364976076176875535),(44,85772108693537),(56,8412728721339046895761),(57,6899870500373311791134),(58,136349911097375),(59,564568665895151981096003018889),(60,15100788766),(61,8855419042361449373723),(73,65288894143202247878844566),(74,959382181297463446),(75,990895284262510732),(77,4624946511013085029141205778276488),(88,14462634693044667080710),(99,413),(100,15033622624),(101,129205167079470),(103,303),(110,963137299869344482792659181591),(118,15089697877567354396682),(122,29319808793396580555415574),(124,118210050777247),(126,103916332548273),(139,7890565457472423925014783756255249),(140,1288047087694594062),(141,1288047087694561294),(142,1288046537603203086),(143,9150666051479267631279),(150,62266542718690826520821838),(152,14564114486),(153,1117006519592149162),(157,436899746691670033),(160,72543149938081230081458264),(161,136349912006689),(164,436897547668365329),(185,13578424996245335941165),(186,14905419600110310195234),(196,255045873673483133110347685898),(201,10847144907794660253702),(202,10847144912192706764806),(207,1040455772025569454),(208,126455515504777),(210,1360178899908419626),(214,123155906691105),(217,15369691311),(218,69823362131477731657113743),(219,1277980),(221,69823362221556321475723423),(223,30239925518358),(224,8523359635189951356974),(226,9150666051479267647654),(227,136355549880457),(228,8892371075658583056529),(237,10994520702001000833034),(238,10994736874783114616842),(239,10994736881380184383498),(245,11476099122),(252,25942769225122153660669548427196984680334556897306),(255,128452353101016640017219596),(256,32439284351002),(258,1630365194696343594),(259,1876154),(261,1292565532004048925),(262,1085494515534741673),(263,8117405160929678827668),(264,136355213959343),(265,16108069005),(266,71333523232276441975726225),(279,792729753094307879),(295,2271877479334687806636249575604240),(301,8892389092256384262289),(302,1013422626637512849),(306,1117021362931507255),(310,1378133375436881971),(317,6937156039043260865830071952465945),(320,12214255649),(325,75264192533156596718952598),(336,767611684168065468537604784168),(339,1080966727188471920),(340,265743168031686678),(341,136351992635535),(342,199027308986435),(345,9187487455640946991200),(361,114856808354507317928738876),(368,71952335094390630085134960507564015639),(371,145657469730896578290034604044681839108122),(372,32438948806682),(374,3394610782212584783901),(375,69823841746828046554751146),(394,12685099164),(395,53330005327897),(399,2176927492972508094490),(401,34156139337725794039750688),(405,86871888756769),(410,6369290704535132968235430133874715),(411,14499591248083033849922),(413,614088082847680097930114859167),(414,114856808120259114409836573),(426,12027664488512367419398),(427,12027736546106405347334),(428,12684034080),(435,69521130730622216419066004),(441,2292177234606626555610944911048738),(443,127243279833567804797796360),(445,8412710712440176369806),(446,9187559539076192723097),(448,1058466323519627465),(450,53198934889711963091353740),(452,564567458592767445992035500180),(453,6752183897313234911246),(462,10670579735),(463,262473514573395310948597170186),(464,12175328519691929477130),(471,2028436574840827119644608366379039),(478,2292159902540046377448017102250018),(479,15200626076826045120544),(481,113813212414094),(483,15906595021),(484,1080950775276232734),(488,1819518574713471015),(489,1115127104275570395223909618900013957127421958),(495,1504246261309063238),(496,1504246261309063182),(497,1504246261309030414),(498,1504245711217672206),(501,8855274911783164182576),(512,123314603015258981840576578),(515,414381197524164634),(517,136129065463174158265326177157794008154129),(521,1058469621383405766),(522,355810211233259546),(523,62569475050789542951002254),(524,8302025738900263403673),(527,1013424829015400495),(530,846764701413220492),(532,8855148803290573307934),(534,1085492868750647441),(537,1008923428546789520),(541,16617195862012035674647215643683971087),(545,1522266157846528083),(555,15369691228),(556,8486511180284925698087),(557,53882311598165),(558,104581233990618068095221819),(561,114861309292490267627970658),(569,856683826994317094600625569815),(572,1540279456911474758),(573,1540279456911474710),(574,1540279456911376406),(575,1540278906820018198),(576,409845160357371918),(593,7708172333214665980675061126160415),(596,792375319070627035314632597536),(599,136903627759817),(602,1026944424662892697),(603,75263491412736369298186390),(604,1080990919330308294),(605,1630414673122517034),(606,75263048690874751508447377),(607,1117015867454570701),(609,74961665925842512922214550),(611,3568255355678995814374085643310471410817900550),(613,65894058065251029718655002),(614,1558296054712647754),(615,1558296054712647706),(616,1558296054712582170),(617,1558295504352788506),(619,1008893188151312417),(623,120410617757789),(627,117269494288334069109948482),(631,481935193746825247),(638,846779544954445969),(639,1558295504687964186),(640,1008919576832491553),(644,1026944424931295389),(647,1053962723153895598),(649,63778184716348),(650,871584748658485019619367772192),(651,4549806655356813774617112663118893514687528970),(652,29319845686869884500394006),(653,827014676889565655717609332750),(654,7017961338679986557122570189225990),(655,10551893420373029634070),(656,1053965468711075873),(657,981863890114265121),(658,1008926173902356513),(664,1585320401323098192),(665,1585320401323098144),(666,1585320401323032608),(667,1585320401054597152),(668,62871669612204502599975048),(669,65289410557456870878118033),(670,981871590655082529),(671,96217938968721),(672,86871888822305),(673,128657559052494),(674,1053965468308422689),(678,194620672491619),(679,1884387),(680,1917155),(691,1753174),(692,1121523864993980569),(709,1621353597059530792),(710,1837530227665338408),(711,9187564043226314367183),(717,8855486620552029077654),(718,1080993118353334442),(720,15052993577442286829634),(721,14429708321),(732,1062978719843696715),(736,18777556488058128429460754557214982154),(737,1058466322848489614),(741,277331515939561726010775109666),(742,1085496717511073962),(743,1085496716369961130),(744,1058458625931321514),(745,130307833036972),(746,131957301805228),(748,60149335686491133622616095),(754,1117012561536606283),(755,1441184319505956881),(756,1085494518957351078),(758,1010189298781438891347935494169),(761,13208332673172088709158),(764,1013397337870090382),(770,16645005492),(771,16443408564),(779,409875398806396954),(781,1425454),(785,424),(790,1751936541212622854),(791,1035945575932575886),(792,1769950939722104838),(793,1787965338231586822),(794,14315123789751604543522),(795,1823994135250550790),(796,1842008533760032774),(797,15089887040847405711394),(798,7785300018),(799,3449143),(800,1058448728514699406),(801,3514655),(802,3547451),(803,123155772522529),(805,113808983597131),(807,463901001343385614),(808,3186971),(809,163425615864568328805763072006),(811,3318043),(812,15369691169),(813,3416349),(814,3514653),(815,3121439),(817,710640149700285549333606301718),(818,571983612963129055019895357466),(819,17594266599438),(820,14499591230488700059682),(821,9150666051479267909830),(822,1657386792527667271),(823,432),(824,59380809392170),(825,103366643802285),(826,3186983),(829,3186987),(832,3350827),(833,3187015),(834,123709622509772),(836,65288783476248604570755222),(837,123155503128600),(838,3547439),(839,1540281106246066198),(840,3186995),(841,1022419932032606358),(843,3383607),(844,391843406298734606),(845,2028404386284037923462673126735878),(846,123155504037921),(847,72544183180948030882267184),(848,3547447),(849,411078048925822023393198867443441444667426),(850,3350841),(851,74955503988154381854113816),(852,3416379),(853,1360149213027287054),(855,97019654687312215718232095),(856,1026941125456904334),(859,1080992564033462302),(861,3547457),(862,30790016974870),(863,72544183234975834254794831),(864,3219787),(865,14647165200672710262850),(866,14942313105852063088706),(867,15052993570294320398402),(868,10551929453568162258970),(870,57494912166266088324436131545224568858),(871,396364600662482975),(872,103916332564659),(873,114363102478407),(876,454634856566628982002666284584574281596959),(877,1585320400987529296),(878,3514703),(881,3187027),(882,25841274978329),(883,144296673199045706213600313230392679481376),(884,12415533088),(885,3449175),(886,3514711),(890,3383643),(891,27808651527870649867649038),(892,534855082268526168386226962446),(893,3514715),(894,2028404385679575018158957764100102),(895,27506272499040244306853919),(897,34156102444244794721402912),(898,47834259308566),(899,3023201),(900,3948067152569081397327),(902,1116992773346951200),(905,3449191),(906,3481959),(907,1657386792527921199),(911,1932087675817869326),(912,252565762575990229080561762310),(913,3416427),(914,16175071328),(915,3481963),(916,129361814882669232803545114),(917,1085494518957662409),(918,1441184320109936669),(920,1121496924475826326),(921,123314123386405015691821122),(922,58830449360938),(923,12349530278),(924,194070379642930),(925,3416435),(926,3449203),(927,1657439569421631536),(929,126457998663854),(930,1080992568462647392),(931,128655411265710),(932,30789479956497),(934,1026941125121343645),(935,203416228257845),(939,114856808354500720858873916),(940,87421711753366),(941,7785513052),(942,420),(943,62129588273200),(944,463920795304517711),(945,4169450593402606714912),(949,990895282651865233),(954,1040432130981044275),(958,1504313881341321286),(963,8855148782952561377310),(964,86871620321313),(965,1117005966949474319),(966,8855256894083166822423),(967,12618689958977527660566),(971,936862531476611143),(974,32988570312721),(977,32989040082969),(981,69823878766430176404488337),(982,71032804631086303169601739),(986,277331515939561726011110653986),(987,93468018745393),(988,8670951602178338660497),(990,1053921485226065969),(997,1121523315976560841),(1006,481935193209544730),(1011,1540281106246066246),(1015,62129588461610),(1023,3579078221850168655904),(1024,12550856874),(1026,247725469376651278),(1027,117570471193471488694116358),(1028,14161272974),(1030,32989308600346),(1032,13355924648406880313355),(1033,932333094467453073),(1034,8043613682685285965914),(1035,8855419053355559501905),(1039,1121523315976298665),(1050,963870386419859479),(1069,916146359718113035518801985586),(1078,8043465012764586795031),(1079,62129588420650),(1080,203424282624101),(1081,14161477815),(1113,11142617126028152455182),(1114,12322934001327489499206),(1115,125359158403281),(1116,113813011112078),(1117,11142342353119804121105),(1118,3383583),(1119,3357573164581626568726),(1120,4026925088),(1121,10551947470165694996502),(1122,1058459725644046478),(1123,932357836364963985),(1124,194067560792096),(1125,157783677075488),(1126,13355951674954057736271),(1127,8264979067335235330075),(1128,1026940026482163865),(1129,3383599),(1130,67797767440828522424378892325744795677),(1131,8486484160886587252763),(1132,1292586425543950368),(1133,927828394321231905),(1134,2170465435547891211119847178305575),(1135,53330340937759),(1136,1711427238203187229),(1137,53332220182560),(1138,3383611),(1139,8855148803293056737310),(1140,58830784872486),(1141,1058466873409683663),(1142,100615380738099),(1143,123155906789409),(1144,8523422700980246069390),(1145,8412692695292820635790),(1146,1396148323836420134),(1147,62129588469840),(1148,1026937277300465809),(1149,3547423),(1150,1876193),(1151,11142297321521979711530),(1152,1441214006924009504),(1153,8855419025868775497821),(1154,428),(1155,1080949679992578107),(1156,12322780866295170981919),(1157,55617339480852335115362330),(1158,108205613165563492789141574),(1159,932341891634348191),(1160,842273747780182166),(1161,10551947470165694996494),(1162,8670996655768946147526),(1163,1040440377856114857),(1164,1058448728514723996),(1165,11142315338119512449038),(1166,8855364996965891448886),(1167,1013423728900579470),(1168,1013406134097330321),(1169,118209782210702),(1170,175925820325936),(1171,10994750418568285085706),(1172,10551974489564368805902),(1173,1360181105307025455),(1174,1044962122311065775),(1175,2213825479221526577166),(1177,8296213655892576140887563882962958),(1178,113811198836895),(1179,114852122264444128058548253),(1180,7969961801733878521992),(1181,3514721),(1182,2892097),(1183,12215115830),(1184,3481935),(1185,8855364983771751915550),(1186,32439351566358),(1187,2176940998273362272270),(1188,846849518089044367295929499720),(1189,8412728729038447321295),(1190,1040449725382910154),(1191,8043496567099238236206),(1192,3481903),(1193,120960977404087),(1194,7342826558471408634656746782941280),(1195,86441553801710807428620317),(1196,990907929115992204),(1197,1026944424327389391),(1198,981870487184031777),(1199,129207784546474),(1200,69823399137573463825432678),(1201,10588822941716789379103),(1202,1292580927314640918),(1203,8597218666330316988586),(1204,463901001410535438),(1205,1040432131183337622),(1206,1396148323769171990),(1207,3579060206902842753046),(1208,3416445),(1209,932341891634380959),(1210,963869287847886934),(1211,14315123807345938333762),(1212,100953275899622719740313679),(1213,10738720921),(1214,103915862761628),(1215,53332488618016),(1216,3579082729847909646365),(1217,8892344068353730928655),(1218,120411020517526),(1219,1062978718233223343),(1220,113811198828694),(1221,1414163272303042586),(1222,15100739608),(1223,2213825487468333629454),(1224,12282232991),(1225,1121521666105204940),(1226,3383631),(1227,29319845682389374684241934),(1228,3416411),(1229,968388282987126926),(1230,1085494517078286505),(1231,1080947483117223969),(1232,1441214007192518703),(1233,106394327247843223807918159),(1234,1044962120432017583),(1235,1040432130981970062),(1236,103371644061157803948630038),(1237,3221487645),(1238,29319698112943136233275424),(1239,128653330300989),(1240,594280738806936846278479700010),(1241,827016490425324027076103684110),(1242,1121523314097250473),(1243,2066251526631850164238),(1244,12322888959833724805134),(1245,1053929181136314398),(1246,1053968771675086944),(1247,1053962173465280654),(1248,1657386792460754961),(1249,8265123215508995563547),(1250,118761685950647),(1251,14430150809),(1252,102816686727318),(1253,102816686727321),(1254,3481969),(1255,123159933321309),(1256,129206173802669),(1258,1441182670238515217),(1259,14698496083),(1260,355810211233259542),(1261,70730646931632093517963423),(1262,118208171581593),(1263,1008926726746095772),(1264,128657559011534),(1265,8634112167667311427626),(1266,12617998519),(1267,8855473083357954695207),(1268,12415631392),(1269,113812741693455),(1270,12550873269),(1271,8523413693780991590574),(1272,279803768576604378913216659487),(1273,3948067150369521066031),(1274,129205234262189),(1275,264949393987766175309473579014),(1276,6862832853051513225232),(1277,11142315338119445266446),(1278,55616786528941771532173456),(1279,12617969311018801094687),(1280,53332488683552),(1281,1630361895893024810),(1282,1053944579131490446),(1283,12683968544),(1284,1396148323836420118),(1285,136349642858551),(1286,1117021362932006955),(1287,129205167079599),(1288,123155772080189),(1289,1085492868750647503),(1290,8855274911783164182555),(1291,1080993118353318058),(1293,1053962723153674399),(1294,86441553675610017862246425),(1295,13208332681418425950255),(1296,1058466322848465038),(1297,1085496717980688557),(1298,12322934001327489499150),(1299,103366643671182),(1300,123709756686493),(1301,827016490278240978391219650574),(1302,1085492866602901679),(1303,1666385743700254775),(1304,14698602698),(1305,481918149437308975),(1306,1414180314733232159),(1307,14429716639),(1308,1441184319573041169),(1309,11031603344631304355874),(1310,103915594293390),(1311,96218677321870),(1312,788222854663643278),(1313,3959832618),(1314,19949416053143706691256326),(1315,12322906976431257542670),(1316,810742502202261534),(1317,12349530151),(1318,129207314825423),(1319,131953073455153),(1320,131951059410991),(1321,1711429987989159996),(1322,136354475524129),(1323,1035946125889749142),(1324,1013428127551529110),(1325,1657386792460615728),(1326,571994192503022884788084400151),(1327,1035930730914758806),(1328,1040449725315760270),(1329,596756014607177867081553363110),(1330,508965588275159088),(1331,50583642456090),(1332,1035948325248549047),(1333,3959881760),(1334,136351858401432),(1335,123155906756641),(1336,1026944424931451080),(1337,12987016787981636993041),(1338,571993890308614609263431770214),(1339,8782530966338077492384473463119886),(1341,1035928531555958934),(1342,10551803340134145040406),(1343,594245071879327059109264850984),(1344,12550750269),(1345,1013430876934242385),(1346,416),(1347,15100797081),(1348,1058466322915647686),(1349,8523422703179806687382),(1350,14698561741),(1351,10551929440923711389721),(1352,15235342503),(1353,12282405017),(1354,827043686533867342118183862342),(1355,1012735900393213761054998544407),(1356,17594266632214),(1357,481935743771099215),(1358,53332421525578),(1359,247615514018881117783834509318),(1360,127007620407462),(1361,175925618802717),(1362,1630365194696540234),(1363,777520038636113978410867761199),(1364,87421711687822),(1365,68916704768358342830153928),(1366,515043509127709532471063355532),(1367,1040449725517127830),(1368,1558298803491651610),(1369,1504253408134668358),(1370,534850549165912247018506551433),(1371,32039412254177977467748358),(1372,788217356233130129),(1373,12987016787981905813536),(1374,12282224782),(1375,55497419007054343473973257905663180870),(1376,13577312604388730871887),(1377,2150183023526277184971203076702218),(1378,13577312604388663763017),(1379,113810125070481),(1380,1085494518957400233),(1381,175925820325920),(1382,3959816224),(1383,53332219789341),(1384,53332421574688),(1385,63779258589244),(1386,10671538209),(1387,12618009843415447429145),(1388,10671472673),(1389,911196413097220814963944988702),(1390,66196436693305054948753422),(1391,8264825971336050040848),(1392,1121530463204868153),(1393,8486466158589753508040),(1394,13577312604388260962351),(1395,10671595673),(1396,1974501),(1397,8782530966338483356790589680271374),(1398,8080110801832988901398),(1399,66499000721098271890784399),(1400,891425031278863905493223014470),(1401,11437373169657520209951),(1402,73752592536779443454320793),(1403,8707921672962785788108),(1404,32989308665882),(1405,1080993118353580239),(1406,100949475365906288218857546),(1407,1026941125859541149),(1408,247605539200129040543652315146),(1409,16949685412547915590730617878435086342),(1410,8296213655892576140887563882840074),(1411,1842027227269890082),(1412,2028456387322359838346025126608906),(1413,4169432579004030124064),(1414,7785431122),(1415,1121523315976626377),(1416,32438814482449),(1417,2028481140682278259793357674094618),(1419,123615100291544634567647238),(1420,1414189110826254383),(1421,62126366777376),(1422,129207784661197),(1423,16443408573),(1424,4026990624),(1425,8486511163792654278743),(1426,927837191421477008),(1427,1657386792460615727),(1428,2353021984515705045999967621365791),(1429,1080993118353596618),(1430,1080993118353457354),(1431,100953275899579284265820174),(1432,127008090284239),(1433,2028466291749552967052931537059846),(1434,55497297290311987246705503496892071950),(1435,12214599734),(1436,14765744341),(1437,129207382008015),(1438,8560329705974532849870),(1439,534850550051423518200377278608),(1441,93698245062271104039977015),(1442,1657386792460812368),(1443,252563344724350999822212349958),(1444,175925820260384),(1446,58830784905258),(1447,26391433527334),(1448,1040455773099507878),(1449,102816619479190),(1450,8523413693231168676015),(1451,203424885522482),(1452,1441205211099496473),(1453,1711431637659377756),(1454,118761685827735),(1455,14497276102),(1456,1121521666105114777),(1457,29319845736439718850330655),(1458,111230030895630445860749342),(1459,1378133375638200343),(1460,120960977207455),(1461,2028481148842970340620963707944994),(1462,1085496717980950733),(1463,123707340349597),(1464,436899196801646618),(1465,1630361895557636173),(1466,508960089508675613),(1467,127008761258150),(1468,3758489632),(1469,129207382008013),(1470,129207717552333),(1471,2176940998273362272278),(1472,8486488680436113793183),(1473,102816686727327),(1474,128657021952174),(1475,9150666051479267893455),(1476,118761684885527),(1477,14765744203),(1478,12618036867212570648598),(1479,262473513392659557448776220682),(1480,1013428126947156118),(1481,1026942225773822109),(1482,14765744343),(1483,986406529786888335),(1484,106394622638968621897580576),(1485,106394622792125094088638496),(1486,15100985398),(1487,53330273763357),(1488,12987016787981838319633),(1489,1058466323519676623),(1490,123709756661965),(1491,118210050842790),(1492,129758144053347),(1493,409860004838113311),(1494,1040455772025577647),(1495,75264229494205337832972438),(1496,1040432681274695830),(1497,13577312603838975057999),(1498,1121523865060548665),(1499,1711543786435682336),(1500,100949106403997718168084494),(1501,118761685950623),(1502,1044962122311327951),(1503,113810192195729),(1504,8670987648569691291822),(1505,8634112156669644849190),(1506,59485062437019639940397353020015870024),(1507,120960977592525),(1508,12617998487),(1509,118761685926041),(1510,15089945614031377539106),(1511,10551929453568162258958),(1512,114363101986891),(1514,1026942225639629000),(1515,1117015867252736089),(1516,1058460275534569670),(1517,86441553801713007995387935),(1518,62126433886240),(1519,16174727222),(1520,14315123789751940145186),(1521,122407096840658888262115334),(1522,1441184319908610073),(1523,14905419600110645796898),(1524,1058459725644292241),(1525,12550840490),(1526,8855446074959027961910),(1527,129205234262191),(1528,1085463729074946190),(1529,10671562894),(1530,1035927981598785678),(1531,94015425626186),(1532,32039412254177977467789318),(1533,1085463728604979342),(1534,1044962122311000233),(1535,15369363489),(1536,8670987648019868377263),(1537,101716571013289),(1538,8855446079355061403737),(1539,10551893412126692392977),(1540,1040428282691272873),(1541,347),(1542,69823878784447326914224270),(1543,8265118744350733107257),(1544,113811735830687),(1545,8892339564757392293904),(1546,1053969320760688806),(1548,16174530590),(1549,837765749569536142),(1550,72543814313632103021019278),(1551,32989308706842),(1552,63779258589276),(1553,1040455773166624934),(1554,1085494517682487497),(1555,102816082665614),(1556,1121523865061097589),(1557,106394622693045905440645152),(1558,123706803478673),(1559,1080977166776803345),(1560,481930244065239087),(1561,3652689537967054733318),(1562,1044962121573064870),(1563,15101018170),(1564,123707340349593),(1565,1445686270402904102),(1566,481935193277063238),(1567,1040456872946753686),(1568,1630431714076123171),(1569,103366643761303),(1570,1053968768856514614),(1571,1058470170803527855),(1572,121510666248348),(1573,120410080772283),(1574,188030850195478),(1575,1026944424327389329),(1576,1085496717980590253),(1577,193138595101796550231355113478),(1578,1117019163975868586),(1579,1053962723153895594),(1580,70730425516595134570651674),(1581,123154967150625),(1582,1035946675981107400),(1583,13355929156955920621615),(1584,981871586695684126),(1585,117570471175457090184601610),(1586,127005942538415),(1587,1058466322915647630),(1588,6937178363375470057013415110172694),(1589,508960090113040416),(1590,7896134288640320413774),(1591,8634085150470546735193),(1592,114910240571529),(1593,70730646931632093518160014),(1594,123159396450397),(1595,53332421509149),(1596,7600878300365559554063),(1597,16443482301),(1598,28723388447),(1599,8670983144970063831185),(1600,14697603155),(1601,1612347497450889254),(1602,1058471271456170126),(1603,70427603770432002836521102),(1604,7600761199081552543776),(1605,119860794867915),(1606,69823362217046124644319377),(1607,103916131229846),(1608,826978101976098343806891646990),(1609,8523229028602338467990),(1610,127005942538409),(1611,8707921672960638042284),(1612,1080987069696835665),(1613,101167352160422),(1614,1080993118353195178),(1615,136351522848936),(1616,8634112141279569002526),(1617,13355924648408021327914),(1618,1085496714558021798),(1619,596757828733772546724802691217),(1621,124806650757288),(1622,8597025012095827361942),(1623,136350046224417),(1624,247606446115881703097323814922),(1625,1121516718168154262),(1626,12765556771658379026443),(1627,123615100178952994213257226),(1628,1711429987989159965),(1629,8412557571358597644445),(1630,409860003831472150),(1631,136899801645086),(1632,102816686727334),(1633,8412710711340798935190),(1634,103366643867818),(1635,11806997156854105505824),(1636,1080993118353236138),(1637,14698561611),(1638,118209849516210),(1639,1040432681274720431),(1640,1666452266435715122),(1641,8486430102296889712670),(1642,8523364137141049614495),(1643,8375664084311025746090),(1644,8377647825138995449960361045000223),(1645,12987016787981636984849),(1646,96768432914478),(1647,8523224525002308313241),(1648,8486430115490425069607),(1649,8634004010904221769771),(1650,8265123242997524987979),(1651,1540347076876484630),(1652,481918149437284378),(1653,8486475169635688104086),(1654,7896044219949998620695),(1655,48384350666774),(1656,72543814246066556087255072),(1657,11437445228900892729391),(1658,1080977165501472815),(1659,1117019163639275559),(1660,103366957998188231465033759),(1661,11437373169657520111647),(1662,411077715929231053555777641852316439298054),(1663,10884029392041627942946),(1664,1441214007192444960),(1665,8634058060696819982379),(1666,1441184869798633497),(1667,777516413555760094553382961196),(1668,12550840477),(1669,8265069173412978876431),(1670,67707889642654075285930006),(1671,1950091627960090650),(1672,1008926173902381086),(1673,14497276083),(1674,747805852612901954708832616486),(1675,224307486441571),(1676,9187519005580034957516),(1677,14942313113000029519938),(1678,96218006151313),(1679,75264155693711646371954833),(1680,108807456308920429287432232),(1681,103366643679391),(1682,1080993118353318063),(1683,108816532138533191453835302),(1684,2028481147634192094949027329687558),(1685,4026990640),(1686,14942159963120948469775),(1687,74962256293718159898493070),(1688,9150666051479267631270),(1689,7870322672225898957079418149060642),(1690,123314123386405014953541657),(1691,136350113407004),(1692,1121524415823536303),(1693,1012669108237898796818969673760),(1694,247614909629780805311978291224),(1695,129206173704365),(1696,7464206541237453734074509424951330),(1697,7895909108658951815200),(1698,1085494518957334697),(1699,8043618185727237677083),(1700,10552217703737335218207),(1701,556754126773664642900418956103700458078242),(1702,72845455256526777952116878),(1703,13651072556336153288754),(1704,121502545149984),(1705,828762948696719399),(1706,16644841584),(1707,127005942538286),(1708,86441406191725022686732313),(1709,101167352111273),(1710,123323641973908741550309414),(1711,59485224696296469153607600217912557602),(1712,103916131229862),(1713,127005874397230),(1714,247607957051781782249547227151),(1715,65289705903524282327285908),(1716,136354072371293),(1717,127558851551271),(1718,11806956639300933353504),(1719,102816418250908),(1720,222849156487367541195838406662),(1721,118209849516213),(1722,12322785372643577421855),(1723,1441182120080048145),(1724,1711431636585504828),(1725,12986944727088460570656),(1726,117269494108169190139822114),(1727,1825612478804273427332050008104975),(1728,10552181672741024563231),(1729,136349911621725),(1730,4169428079254035374094),(1731,67707889390457443955507230),(1732,10551803340134145040398),(1733,29319698112917294823981070),(1734,1058442131310518414),(1735,842269349196734606),(1736,136351656902713),(1737,65889777844154731103076358),(1738,279803768576604364068803043350),(1739,247616118444883924500302872582),(1740,130872972157180921396854798),(1741,824254950418817166),(1742,1040451924875927702),(1743,6368939089060312379136007819632686),(1744,1540340480075300951),(1745,101712409255968),(1746,136129065544308750253478729796626371854365),(1747,136349105922095),(1748,11807033179050565034016),(1749,981863890114289680),(1750,131951865233469),(1751,8855419025868774957083),(1752,2176968032515577339926),(1753,123314123386407213708361757),(1754,1035946125621125294),(1755,87421711728785),(1756,130875075059018910893596686),(1757,8043744286519219970071),(1758,31738066224965565326655522),(1759,11806997156850347401248),(1760,247617327739620402908436430882),(1761,1080950782457413665),(1762,8117490718327281189009),(1763,1657386792527724591),(1764,123155772473377),(1765,13208332681419566997542),(1766,2028404384168011874736454016098319),(1767,9150666047629633978400),(1768,1080992567254687822),(1769,37887480728195765903539943364824760456),(1770,13651032017342168522807),(1771,13651612981694099316791),(1772,29319845682366284872990737),(1773,1053962166686457949),(1774,122407096840672632358789126),(1775,936862535504150543),(1776,247614305056154502556540813318),(1777,1414162721943052317),(1778,1026919682966642856),(1779,1117021362930966571),(1780,8855491099955487432747),(1781,7600896314764337471503),(1782,10551974491763392094230),(1783,17044175241230),(1784,8043600124601765904416),(1785,1080947480969617441),(1786,136355616374817),(1787,1080962878159519856),(1788,8855473096552094556231),(1789,7248511035),(1790,1116994968276426779),(1791,1117012566837813275),(1792,8486213898727913283599),(1793,810742502202146832),(1794,927827291655610446),(1795,1080949679992873053),(1796,103366643826731),(1797,123313975794438577060413468),(1798,1080966175620202557),(1799,62126366646289),(1800,125909115060257),(1801,94909827478753528142594095),(1802,481917599413035034),(1803,1040450275608486038),(1804,127005875363897),(1805,1062978719843836079),(1806,34155733468823776454246414),(1807,1116992773347049504),(1808,9150566893663054913561),(1809,6775032974612055878588697816588305),(1810,1441214006319906845),(1811,7896044216647773003834),(1812,16617317566374991582866161297560715270),(1813,1414224295265525810),(1814,1053944579131293735),(1815,118210050850999),(1816,343),(1817,10588822942266880737311),(1818,120411020517559),(1819,100949475365906288218857486),(1820,1360149213027319846),(1821,8855256894083166593046),(1822,100615985537169),(1823,1035946124346056878),(1824,16644964449),(1825,10671562897),(1826,116010759012502),(1827,123705729720470),(1828,1558298803491717194),(1829,6789108968389319205000),(1830,8855162322341497536536),(1831,6936682920978861400204),(1832,129205167120559),(1833,128657558978711),(1834,10551893411576601034759),(1835,1035914782559707169),(1836,100615985537177),(1838,24830951459),(1839,8671005645374336917646),(1840,1085468127255675049),(1841,1121496924475957398),(1842,1058470169796796589),(1843,8892357580805170086086),(1844,12282224673),(1845,13355924651156800397354),(1846,409860003831472142),(1847,1085481322938507406),(1849,50583642497050),(1850,1558295504688332826),(1851,136355146162275),(1852,50033685356566),(1853,1121521663957368985),(1854,936862535234707471),(1855,10551929466763308425241),(1856,3579078225698459222047),(1857,14351864145614947344390),(1858,123616354638624696366809105),(1859,1116978475602010139),(1860,1558296054712688666),(1861,12765556774403601195019),(1862,96722330548270654896406560),(1863,371),(1864,369),(1865,62129386946608),(1866,11843201539279130247199),(1867,102266795655222),(1868,1657386792527724561),(1869,1026923531794219175),(1870,62126165450784),(1871,63777782030386),(1872,199018785882147),(1873,29319808703324588008005646),(1874,62129588371516),(1875,69823436008529866393845783),(1876,1022603762376443580140264611857),(1877,103371201177208931308200006),(1878,1585320401255989280),(1879,990879889489076364),(1880,118211594469559),(1881,123709756252235),(1882,8486322025807343861928),(1883,12987016787981905428497),(1884,12987016787981637378080),(1885,335),(1886,486447589735653418),(1887,53332421509152),(1888,1026924631440031901),(1889,104576031409769848825667615),(1890,856725237389638850564774412314),(1891,2129900625711165014917369821601826),(1892,13651113085981738590247),(1893,129205167054999),(1894,53331682918429),(1895,463919145969901590),(1896,62126366654481),(1897,1080990361923182691),(1898,1441184320109928477),(1899,48384350765126),(1900,37222765377683665702790216475523317904),(1901,114905475383328),(1902,87421443293329),(1903,8855491099951259574315),(1904,1008885487811043375),(1905,106393515591103980252037152),(1906,1008908581313396769),(1907,1558361475721682970),(1908,8043600154838469697559),(1909,1040455770481967273),(1910,4868318102954409759326423193223198),(1911,8043708259925788049435),(1912,72544183262030423676157994),(1913,8265132240304597991457),(1914,136354475409441),(1915,1080950781651591198),(1916,7932928700348474990728),(1917,68916704736807853516595336),(1918,1116981228944457744),(1919,8265123216607433457694),(1920,62126433763345),(1921,8855364983772758269967),(1922,10552181678238582693913),(1923,968389380552204436),(1924,12483526717),(1925,981897974974750798),(1926,12618036865563303231567),(1927,8117490733720645378193),(1929,262473514573408822846990909450),(1930,1040432681274695833),(1931,644071375254183978),(1932,13651613032277540520018),(1933,8486322015906839584791),(1934,8855274878243026100282),(1935,1080959577744703520),(1936,1010265461218782103974638534688),(1937,960756330244685100811729256480),(1939,52174349017582079009859655311515041832),(1940,3800385095994014294027),(1941,1008908581581832225),(1942,1080950781652107297),(1943,1612345298024603689),(1944,8006805749185011523600),(1945,11807033183451094679607),(1946,3800277003555106447377),(1947,1053968769124950074),(1948,8486434619096563007647),(1949,72543814282106354799935546),(1950,96217938993297),(1951,14905446625006609326090),(1952,12765556771658043711519),(1953,12765556774406822780959),(1954,6577340466),(1955,30225580672271335360290833),(1956,7859263322892843270280),(1957,109416642166248092570746954),(1958,842266596390330400),(1959,8855148803294063091727),(1960,136350046289953),(1961,1080987066475348001),(1962,8855446063958139985952),(1963,129207314800791),(1964,86871887847455),(1965,487302960712060675306353483506986502111266),(1966,8486344547104082747565),(1967,508960090381312032),(1968,1117012564824776731),(1969,8265105228602035347534),(1970,1121519466343170129),(1971,130872971697813208642543630),(1972,136354476015709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518385 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x371c2ef840d1d8d 0x21443fa85530c32 0x2f7412088fd111a 0x31c39786591d3a) (w 0x2ba445081b30c36 0x1ccc47141b388ae 0x230414183bd179a 0x21443fa85531642)) (q (w 0x13cc0d989751142 0x6040bf817b09ee 0x2ffc57488fd111a 0x157470d889d15a6) (w 0x81c57488a10ac2 0x38444bd879e8507 0x2f7422bc12b0296 0x2ba445082830c36))) (q (q (w 0x3842141c8fd111a 0x23f4103812b1a46 0x25622aec28305f2 0x5fc27e84db0072) (w 0x103c74c43418682 0x12640528aec89fb 0x29242ae81b312ea 0x1efc14182f90682)) (q (w 0x2234274888109f6 0x5ec10384e311fa 0x1e7a103c18102fe 0x13f470182070ed6) (w 0x1cbc14182f90c32 0x138c27d87bf018e 0x2ba445088fd111a 0x81e0bd818102fe)))) (q (q (q (w 0x2edc30883bd0dd1 0x1d2c2498c9f092a 0x31c500897f0d66 0x1fd42af85530ac6) (w 0x228447e888d10a2 0x5fc0d9897515d2 0x115c103817b0302 0x277a0bdc8fd111a)) (q (w 0x90c79a417f875a 0x6ce31388b08303 0x151a103ce9d1085 0xc9a121c42102c2) (w 0x36ac29a4283949e 0x1c1c5d043418ef2 0x23ca1d6c40f14b6 0x115e0bd8483094e))) (q (q (w 0x38841408df11045 0x5ec1a144838f4e 0x154e0bd88d08687 0x2aaa2aec17b12b5) (w 0x5ec25a455f82f6 0x60e0bd8182896b 0x22da2b0c17b1325 0x5ec5c9456382f6)) (q (w 0x1ba60bd8b608cb3 0x1ac2383c17b11e1 0x5ec54546b182f6 0x1e7e0bd8c4e8ed7) (w 0x284a3dfc17b1295 0x5ec5ea47f582f6 0x203e0bd8cba9017 0x1d32413c17b1985))))) (q (q (q (q (w 0x5ec733474d82f6 0x21460bd8914907b 0x29c23d6c17b0f59 0x5ec284486382f6) (w 0x22060bd8e7a8a13 0x347a216c17b0859 0x5ec6e9488d82f6 0x22760bd8ec09133)) (q (w 0x1c21bdc17b06f5 0x5ec6f2407182f6 0xe260bd83889143 0x298a452c17b11f1) (w 0x5ec74d48b782f6 0x23c60bd8a2c91a3 0x3212479c17b1819 0x5ec3d548f982f6))) (q (q (w 0x23f60bd8afe8f57 0x30fa48ac17b1a31 0x5ec03b493182f6 0x26e0bd809a80ef) (w 0x8520bdc17b1df5 0x2cd41f1421584a2 0x256677b83269297 0x2de24adc0730359)) (q (w 0x2a0468049758536 0x16ac0e581d51062 0x1a1c46987230d66 0x20c22d5c333065e) (w 0x88c0e5891b1e9a 0x2b462645ab8b56 0x196408346879092 0x264e5d1883c91a7)))) (q (q (q (w 0x274e1988333145d 0x3d024efcebb1211 0x277a509c331065e 0x264a4efc32f065a) (w 0x264e1d48b3106c2 0x216250cc9df108d 0xcbc7244a2d8c4a 0x1c9c5524a2f8662)) (q (w 0x215c199832f0c46 0x24ac47c4a49945a 0x22d4425884705ee 0x98c313884d145e) (w 0x1a344a086fb0bf6 0x19bc31189050e7a 0xccc197832d0eba 0x216451688570662))) (q (q (w 0x215451688570482 0x2b0a495c8031492 0x3a3c4e94a2f83e6 0x24ae49589d39062) (w 0x215415685c10e69 0x17ec2c482671a4a 0x1c4c39e87270ad6 0xcb416b875d0c46)) (q (w 0x144278333065e 0x215c49582170662 0x214c2a789d3145a 0x1f4404f8988800b) (w 0x1bb44958687189a 0x4dc50e42ad920a 0x212c42688310fa2 0x1eb476580c10f26)))))) (q (q (q (q (q (w 0x298438384571442 0x2cc448286431256 0x4de00282ad06c2 0x2134209c4130d09) (w 0x1843e8877119b6 0x28b442b813700c6 0xd84482893b1256 0x141568b310926)) (q (w 0xf449487d0826f 0xf0c426879314ea 0x245425584b3094a 0xd8409b85510cd6) (w 0x159451682ad1662 0x2414321892b000a 0x4de3138858800b 0x1442388b5109a))) (q (q (w 0x28b442b832f065a 0x212a002c9050dba 0x124c24584e90896 0x1dc42028997135a) (w 0x48c01e812b02a2 0x314197832d1246 0xe2a156c0051036 0x211c0318803047e)) (q (w 0x4ac491803d055a 0x31409181510ee2 0x206a156c0051036 0x11e21c5c0051322) (w 0x24143c986ed0932 0xcc4196838b029e 0x3b5a156c2ad1092 0x34721c5c331065a)))) (q (q (q (w 0xab442645c182a2 0xcc41998f44855b 0x1cc4343c2630cd7 0x126442c87930172) (w 0xe2e002881b0716 0xabc15b830d1641 0xe2c42480c50d0e 0x206c15687b3028a)) (q (w 0x20c2156c84d000a 0x2de416d82b71982 0x21343e8813d1182 0x1c4c2b881850cd6) (w 0x1440d82ad0eba 0xe2e429832d0666 0x8e410e82351005 0xf42b881850716))) (q (q (w 0x1d743338a990e26 0x1f4409e8333065a 0x27c429884d055a 0x98c389890c8717) (w 0x214c1c5866b0eba 0x1440d8333065a 0x1f446058a128667 0x368c158438b855a)) (q (w 0x1dc42118a9110ae 0xf40228c671442 0x213415687d1027a 0x215a3b8c0051036) (w 0x35b4282835d107a 0x1ecc16d84dd0e9a 0x1aec3b88d890232 0x19ac337864304c6))))) (q (q (q (q (w 0xab43e8813d18fa 0xccc42680051036 0x3d5c1c5884b0752 0x212c5e0838b1096) (w 0xb6e41882170716 0xe2e1d3855f09b5 0xab43e882db1431 0xab44ef87d085b7)) (q (w 0x2cc42b1894c8abf 0x21cc4e888d08ac7 0x206c52689e516a6 0x157c42383a9000a) (w 0x2a7442542db85b6 0x2134198832f05b6 0x14061881a85b7 0xcbc3828848865f))) (q (q (w 0xcbe04f8331065a 0xcb438242db85b6 0x30c424432d8662 0x16aa198c09f065a) (w 0xab43e8813d0482 0x163c42c455f909a 0x1c1c01e855f10ae 0x157e2a8833310aa)) (q (w 0x98c3c9873110b1 0x2124196866b014a 0xab43e8832f0abe 0x286416d80051036) (w 0x25aa156c2ad0fa2 0xccc15688030d0e 0x206c19880051036 0x462002c137000a)))) (q (q (q (w 0x32da09bc04d01ce 0xa439042ad800a 0x38746c5801106de 0x100c02b89f11b2a) (w 0x82412f42db800a 0x4e45bc425f955a 0x10e4246432d849a 0xcbe2b585fb068a)) (q (w 0x210a198c8cb0231 0x140c2a34333854e 0x157e0e5895e891b 0x36d422580c30ed5) (w 0x16ae7008ce08b1f 0x60a29cc1630a71 0x79c3208c2717d6 0x25622380948cd7))) (q (q (w 0x11862868461104d 0x20e2286cd9708f5 0x1f643bc88931c1e 0x1c864738eec8d0f) (w 0x3ada3b8cad11045 0x159a3c9c14d1192 0x1b3e1a283610d9e 0xe1e59883871779)) (q (w 0x1cd23d6c0c31b39 0x2c923d9c54b1716 0xd0a3e8c0bf1c7a 0x4fc396480392be) (w 0x51e0a389d49037 0x280447184eb102d 0x1acc68088b09063 0x209453b483d818e))))))) (q (q (q (q (q (q (w 0x15c112816b12ea 0x188c4a8866f13b2 0x13c3164847800a 0x318a424c00500aa) (w 0x212e0028415004e 0x1c1a426c151024d 0x214e2b3884f813e 0x267c09a8ac70fc5)) (q (w 0x345a348558f4a 0x2a6438284970042 0x142208e790cce 0x49e05f812690af) (w 0x1bc242cc2cb1ab5 0x12841f284d31d06 0x2e32250c005153e 0x372c3fb46f18dda))) (q (q (w 0x21d2464c16b02e2 0x101456f48759646 0x14da465cd431912 0xdb461e48e78932) (w 0x14a6002852909ce 0x17aa486c0051611 0x95e0bb82570ba6 0x174e179854b17ed)) (q (w 0x1c6c31681911a4d 0x20b415c86690c6a 0x24a6002889f0ff6 0xd141a98eb10acd) (w 0x18c438d8d2686a7 0x1cdc0c2857106a6 0x764494800510e6 0x1c4c421854b0e6a)))) (q (q (q (w 0xadc12482450eba 0x230412687fb1642 0x2f3c01e866a86a7 0x1e340ab8c989253) (w 0x2e1a495c8691372 0x35d24a6cb310966 0x70c06a495f9d76 0x244256815d1272)) (q (w 0x265e18889f48387 0x190632087b900cd 0x186c0248a4f0445 0x46432f86208f73) (w 0x197e3f18dc31b5a 0x3dc5db83c10b95 0x196c6d687fb0cbe 0x2a8c0d7866112e2))) (q (q (w 0x22f43598cc70f8a 0x197c0fd87e30232 0x46445e86b3198e 0x383459040f78fc6) (w 0x6bc6e68d888783 0xfac321826903e2 0x2a6457c880d0782 0x1f8c44f87fb120a)) (q (w 0x370c70687c51086 0xa9c3a343c1800a 0x196e0198e4e87d7 0x197e67783db11c5) (w 0x1e940528667180a 0x26b6449813d10f2 0x210c7068a1515f1 0xb34720889293a7))))) (q (q (q (q (w 0x83c28383890a06 0x22404289df82b6 0x57464c49f184e2 0x1b7415b89b913fa) (w 0x21a445489051642 0x27d40ce8c1a93eb 0x27d6044808502ee 0x37dc0cb81eb046d)) (q (w 0x3cb4033804713ea 0x274c18089f10f06 0x21e4434884304c6 0x1f120cbc7e304e2) (w 0x1aa46dc8de313be 0x186c7818a850cde 0x21413187e3032e 0x65e13888430112))) (q (q (w 0xf44498c9915b9 0x4a461c812b02aa 0x23404481971322 0x3264766419790d2) (w 0x1f1409581571126 0x1f8c023894683d7 0x21a442187c503d6 0x2daa0f5c12b0f06)) (q (w 0x25bc6ec82450492 0x2b40238301125e 0x53c0ae87e31126 0x1e0c4fe812b03d6) (w 0x21a4421889f0ff6 0x1f12023c005105a 0x576095815b16fe 0x7ae3e28dc316fd)))) (q (q (q (w 0x574068801911a6 0x1f8c044808504c6 0x2ae40aec7e3015a 0x2240428263008e) (w 0x5e4368882d1086 0x11e13b828704f2 0x5760448edd02b9 0x53c5288a390f89)) (q (w 0x27f40958bcf0fc6 0x190c0ae87830092 0x186c06389050d66 0x9dc0bc8287008e) (w 0x2140cb882d0da2 0x11e43c88430112 0x1264498c051345 0x1c0426d84e30366))) (q (q (w 0x11c434808d018e 0x65e3b58a6882bb 0x295a124c08d0112 0x234044815d0ed6) (w 0x2a3441384da82bb 0x18da13bc08d0112 0x2bcc15283d10322 0x93a143c005015a)) (q (w 0x2b2c5a483531e5e 0x224c09e86010c2a 0x1acc44f87fb0c4e 0x169438a8843018e) (w 0xd4e2a586230e4e 0x17dc4c487e31162 0x37a40e8873b0c36 0x22a45a6854b150a)))))) (q (q (q (q (q (w 0x22b4421808904c6 0x234270838d149a 0x67430581c487a3 0x290a368cbb1125a) (w 0x210c368861b1bd2 0xc0451948d3949a 0x251e4568843125f 0x22c20f5c1eb0fc5)) (q (w 0x7ac32c896f8f96 0x1f8c05684db1086 0x262443c88d3105a 0x98c1e889470c36) (w 0x57452685510112 0x22a20aec277011a 0x3ec18c41eb8ba6 0xf440287a50712))) (q (q (w 0x20b41798a3f1806 0xf466fb89890fc6 0x370c09e8a291125 0x207c0f545d38fc6) (w 0x37dc1e882eb1162 0xe3426d808504c6 0x1544456827309c2 0x2245468275149a)) (q (w 0x35a0f5c08d02ba 0x15ec405801b0c16 0x22c440287cb0f4a 0xf403083ed1d6a) (w 0x19cc0f08c270412 0x26243f181eb02ee 0x136c044808504c6 0x57413a882d09c2)))) (q (q (q (w 0x7ae0468a4d0aa2 0x46433380dd0f89 0x2f9c1c48d2d01f6 0x230479182b70f4a) (w 0x1fec17c8b211a0a 0x1acc3a58bb7113e 0x37600284e3018e 0xae437e81fd1181)) (q (w 0x12c10f821d0b52 0x2bcc5e782a500a2 0x18fc3118727015a 0x2372104c0050eba) (w 0x35dc11182250572 0x17c3c18a510e92 0x8243f18129007a 0x2414321889f0ff6))) (q (q (w 0x188c4a880c70d66 0x48c2e94209800a 0x209c43c43d18256 0x7ac30d83d10412) (w 0x2241318a4d115a 0x9d44168a8d09b6 0x2340ae84e1071a 0xadc61d832483d7)) (q (w 0x189c28884670c22 0x8c445881850aea 0xbe4416826312fa 0x26b43f142098a9e) (w 0x3ec66b81b50712 0x153c1048a29132e 0x2a343358bef1a4a 0x3934091420987a2))))) (q (q (q (q (w 0xa0c59087e3057a 0x20b417982f901ba 0x37606386b30c36 0x182e3f18f030d31) (w 0x824482864301b9 0x9d454684db010a 0x9dc1e889e110d2 0x224046815d03d6)) (q (w 0x5540ac804881bb 0x25443dc860b0246 0x186c48286231276 0xf4406e81cb03ce) (w 0x20b426d84e30112 0x7ac4f0886904ea 0x9dc43c815d011a 0x82609e87e281bb))) (q (q (w 0x9de474829d08fd 0xf44498209179d 0x1f8c1f786b10aba 0x3cb45e787e287a3) (w 0x1ac401e806100c6 0x2d344168643071a 0x22b41f58747120a 0x72c454854f15f6)) (q (w 0xf42339c87905ee 0x10e4224847f068a 0x2b4376864309c2 0x25bc1a143d18fc6) (w 0x1d261d186fd8892 0x1efc6e18d8107e9 0x2f3a3dcc7e31452 0x224c104853513d6)))) (q (q (q (w 0x1f8c49d86430f72 0x17c415247b989c6 0x1a5c4b8800b0c3e 0x1b435986b518a6) (w 0x321c11c8261064e 0x1b245e786110042 0x30146e1881f1102 0x1964431880b1162)) (q (w 0xfb41f3847f08fa 0x138c3dc834506ba 0x2b41e8874909b6 0x78417c81c10fc6) (w 0x283c17b82f10aa2 0xf5443c87fb042e 0x3743768643105a 0x11a406e8747000a))) (q (q (w 0x136c1d483a30686 0x1bf41d4855112de 0x9861d183a90aa2 0xf46416887907a2) (w 0xfe42ae85351125 0x15cc44086108d2f 0x2cac3c684931162 0xfbc1a2847f08f2)) (q (w 0x1d1c09582030d2e 0x31ec031812305ee 0x22c224808d09c6 0x137462586b10872) (w 0x24ec376887909c2 0x192130c26107a2 0x2a2420e869715aa 0x191471543d186ba)))))))) (q (q (q (q (q (q (q (w 0xf1c3a085b70606 0x1d341a185fb0f8a 0x210c5e083d10a92 0x1124045843909c6) (w 0x16a2181c4d50d62 0x30cc01483d18c2a 0x17ec0fb81870316 0x1c9c39d891b13f6)) (q (w 0x2a1431e8c3112a2 0x37a470a8a330c46 0x1ac401e8303115a 0x210c135843909aa) (w 0x15440cf41f78c36 0x1bf627083ed149a 0x210c3a0c27507d5 0x1bf42c1818513f6))) (q (q (w 0x138430d803d07da 0x188c4a88551115a 0x17bc30f46fd949a 0x138c2828f091632) (w 0x293c0d247b99086 0x1ee41a188f316ee 0x1cd43a589510d52 0x37a40638623150a)) (q (w 0x136c546861b0dfa 0x154445684e1071a 0xf020d2ca4d0e82 0xd4c30f43c1942a) (w 0x140c44983011c82 0x186c60887e30782 0x1d2c39a8de903a2 0x138c45480c70a96)))) (q (q (q (w 0xd4e4218a4d115a 0x2eb40ce83ed1409 0x136c3a08353034a 0x29342a884e1071a) (w 0x25bc32c8906834b 0xf421a9c84309b6 0x7dc31e84dd071a 0x1c0439383530872)) (q (w 0x37a451980c70c46 0x210c13588ad0aa2 0x152439c41f78c36 0x29345e084390606) (w 0x210c13581f71676 0xc0e2bf88a883ef 0xc0a1a9c4d50d61 0xfd42a581850706))) (q (q (w 0x18fc1a285fb054a 0x2a143ae87050e76 0x112c43c8439015a 0x22b404589890fc6) (w 0x3d12181c8f90aa2 0x20b436888a90a96 0x22b404584390606 0xe8c1a188f90aa2)) (q (w 0x1e7462943038892 0x23a4119800d0472 0x6140e581d905b2 0xccc4548a05169a) (w 0xf543fd87410da2 0x22c4c487e3042e 0xe3447c8551115a 0x8ce002803d0606))))) (q (q (q (q (w 0x72c5a687491151 0x9ac42182f707a3 0xe341818233105a 0x23e42a888ad011a) (w 0xf41a984dd007a 0xd4c18184dc8467 0xbdc1c683d08607 0x234135884309ba)) (q (w 0x23e42a888ad06a6 0x22941fa43d18606 0x23a408c83451e5a 0x24140c282df0c86) (w 0xccc4548a050f66 0xf44416896b054e 0x23e41a988ad0606 0x26243f1808d0892))) (q (q (w 0x22c2181c2330116 0x199c05287a50e62 0x21e40468f2d0fc6 0x8cc04589890896) (w 0x199a1a9c30300c2 0xc0c03082331e5a 0x1f8c1a9882d015a 0x112c43c808b1312)) (q (w 0x19447c8b848467 0x8cc78f43038466 0xd4e04682f105f2 0xf4647c85d91511) (w 0x4a226ac439170a 0x1a4c595457f80be 0x200459d82031bee 0xfac4f28c8f0752)))) (q (q (q (w 0x90a1f5c08d0116 0x224c281825d096a 0x13541048dc310aa 0x22c452857f0fc6) (w 0x112c43c80870892 0x9761f5882d0466 0x9741818ad506a5 0x25a4454425d8116)) (q (w 0x974119861b03ee 0xf44048f4e8607 0x246a1a9c2330c36 0x33e30d88ad019e) (w 0x2a244ea893d0d2d 0xad41578579056e 0x153c271882d15aa 0x2f0459d830300ca))) (q (q (w 0x22c52880cf11f2 0x8cc30d808d0892 0xd4c3c1825d1086 0x23cc01e89fa819f) (w 0x22c15a8743030a 0xc0e30d808d0892 0x25444fd8d65169d 0x33a1a9c0050c46)) (q (w 0x254442188ad0606 0xc0e12e82330c46 0x9ac0fb8ed30bf5 0x2a1439d8303105a) (w 0x210c1198439115a 0x285407b41f784ba 0x138c1ae874d1b86 0x2a2401e805f0a9e)))))) (q (q (q (q (q (w 0xea447c8bc11676 0x33c45281f70b3e 0x33e224823304ba 0x9ac52140f7834a) (w 0x37a407b882d03ef 0x210c0678a4d0c36 0x28140c281be81ef 0x29344c48063013e)) (q (w 0x210c13580f7019e 0x6fe3548a8481ef 0x4f4119c6271125 0x18fc152800b0cce) (w 0xae431a88070eba 0x227c3fd88b10576 0x251400288430fc6 0x293445681d104d6))) (q (q (w 0x6fc17282e31086 0xc0407b826b013e 0xaa20dfc843019e 0x97615e80a3026a) (w 0x6fc04780910f4a 0x57407b87e31086 0x3de07b83c1019e 0x33c07b81a51059)) (q (w 0x4ac49a85d281ef 0x6fe59081a5819e 0x3b62154c0b7104d 0x18840fd824f00da) (w 0x1ae43a9846b198e 0x6ec13086590686 0xaa433987cb103e 0xaf43d286270dd2)))) (q (q (q (w 0xadc45882bb0572 0xbdc17c8203037e 0x154444f87fb05e2 0x20b426d84e3151a) (w 0x85c0678a4d0e82 0x6960f581a501ee 0x1d1a0ddc0ad0549 0xbcc0dfcc7b01ba)) (q (w 0x9844548b4d0396 0xe343a084db115a 0x69448280f709c2 0x136a0f5c0cf149a) (w 0x3dc52681a5037e 0x1cd40e582f3019e 0x7ac4f788a90a96 0x1d04270838d034a))) (q (q (w 0x2934456855101ee 0x11a430340cf819e 0x9cc06e808d09b6 0x72c4d840f785e2) (w 0x21a43b5858f05ee 0x35ba0d2c217019e 0x21e46ac87a50122 0x27c047828f034a)) (q (w 0x190c07b87e313b2 0x6960678869120a 0x3fc0348e430139 0x23c094828f08d6) (w 0x1e8c3d2409d89b6 0x27405f80b3105a 0x33c07b82f9034a 0x28a43e2409d842e))))) (q (q (q (q (w 0x1e946f9813f1126 0x3fc4bd85d281ff 0x278204ec09d0256 0x33c04e861b141e) (w 0x3fe63d84da813b 0x4fe4168dc3179d 0xc6472582d11161 0x69600b817702f2)) (q (w 0x1e943378db90116 0x1f8c07b8f031cfe 0x112c43c8a0f0c36 0x21a44828643013a) (w 0xc3c09f41bf819e 0x21e404580f7191e 0x2414321809d0896 0x33c30d8f030fc6))) (q (q (w 0x37dc0f282f6827f 0x6fe50781bf027e 0x5f60be83111add 0xf742e281f10b51) (w 0x199c60381af049e 0x370c66382171546 0x9e4187813f0f8a 0x227c3fd817d1bee)) (q (w 0x190c06386b301ee 0x11fc45686230e4e 0x6fc3a0882d015a 0x112c43c84390fc6) (w 0x21a448286ed013a 0x664520413f819e 0x301c30d803d0f06 0x190c434860b0cce)))) (q (q (q (w 0x5f63f180ad120a 0x3cb40d28d050f49 0x11fc6fc813f02fa 0x6fc3a0882d015a) (w 0x10e407b82f90fc6 0x27422588790116 0x241437680c70d66 0x30140a4413f819e)) (q (w 0x5f63c187a51126 0x6966db87591c8e 0x22a46fc892b0e09 0x10e403482a7036a) (w 0x241436e844b10f2 0xf40458123019e 0xbdc101809d1012 0x29fa0dac0f7027e))) (q (q (w 0x8ec15f836b0dca 0x239c1fd847909ea 0x3014024822316b2 0x56430d87a51126) (w 0x1f140da853f1c86 0xf40e5812b034a 0x4fc40482f70246 0x1acc38086ed12a2)) (q (w 0x21e406389050c46 0x27421c808b0896 0x3dc17c80cf10d2 0x23407f80dc813b) (w 0x57404ec0f7013a 0x3de2a588ac81bb 0x21a204dc0770135 0x25fa07fc7e3135a))))))) (q (q (q (q (q (q (w 0x64c1fd834d1566 0x18dc31c86790e66 0x199c07280530cbe 0x241436e89d91532) (w 0xa940d5813d000a 0x1fec3ae86bd0c7e 0x6cc4498869113e 0x274421826b019e)) (q (w 0x4fe3f18879015a 0x136c5bd84490685 0x82c6f6415d8cb2 0x6d63988e40834b) (w 0x3fc09f882d016a 0x37406781b31126 0x33c061819681ff 0x65e07f813f8896))) (q (q (w 0x1f8c3d280a31c75 0x2441e041bf905a 0x210c0cb81bf1e0e 0x3fc22580dd013a) (w 0x274535884281bb 0x238c6d2853481ff 0x224c64c8b9f048a 0x143c1889f0ff6)) (q (w 0x53c0aa87c502ae 0x65e15c82bb0246 0x22c40cb8cb310f1 0x1c040678ad501fe) (w 0x2cc04e8843018e 0x92402340ff81ba 0x20b461c8893036a 0x27406780b301fe)))) (q (q (q (w 0xffc53f404781ba 0x239c27a84f90476 0x1f144498049173e 0x1a43e886e502b2) (w 0x1c0406788690c36 0x4ac5f280bf0252 0x31c35980dd1322 0x11c3d2809d1086)) (q (w 0x5a2024c13f10f2 0x14fc4c880470366 0x3fe06e80bf0092 0x54c4498c9911cd) (w 0x21e4024853f01fe 0x2fc4c8812b027e 0x31c38080dd019e 0x25e2024c0470f4a))) (q (q (w 0x52443c80ff8926 0x224c64c809f0f1a 0x5440a98e3b0f06 0x1e9448286dd10d2) (w 0x294415e8b78827f 0x1f1409f8a368293 0xaf43c6881b10f2 0x1e94024882d1c76)) (q (w 0x33c06386b3008e 0x11e06e809d1086 0x102a024c1551025 0x14cc29a82b90612) (w 0x1c044ea82831aee 0x186c44f87fb0d66 0x240c06380050f06 0x53c0ab87c51126))))) (q (q (q (q (w 0x11c024897b0256 0x4fe43c882d0166 0x48c0aa806917e5 0x4fe059813f032f) (w 0x224c64c890312fd 0x4ac0a7815782ae 0x4fc4c48ab90246 0x55a09fc0b3008e)) (q (w 0x2ae409189dd0256 0x4fc05980471312 0x55c059819682af 0x25a401e8bf2832f) (w 0x186c0598e171152 0x12cc45841bf905a 0x65c0248a4f037e 0x4fe059813f02ae))) (q (q (w 0x3344c08e2f1c19 0x11c48187c50926 0x385c1be8e4082af 0x210a0abc89302ae) (w 0x98c13a844105da 0x22c402388870e62 0x2624527815710f2 0x1f144c881550166)) (q (w 0x30e44498e591206 0x343a0abc047027e 0x1c2c70680e304c6 0x14d41538333036a) (w 0x240c0ab8c9900d2 0x55409488930f8a 0x264461c8e590256 0x2cc0238887027e)))) (q (q (q (w 0x241436e894a827f 0x51e15e814682af 0x2d5a04bcc8f012d 0x23b457c41978872) (w 0x1f1470680e31036 0x6d606386b305ae 0x293c30d803d1b31 0x38f44c481290256)) (q (w 0x1e9433781b51322 0x6fe0238887027e 0x1f140f5c2bd1035 0x6fc41680c70d66) (w 0x522105c13f0f4a 0x186c56381230256 0x6fc416820b1312 0x243a0dfc13f0f4a))) (q (q (w 0x51c194861b0472 0x6145638783133e 0xaf40f582a30f8a 0x1acc04f813f0f4a) (w 0x20b433786a1018e 0x31a20a3c1bf017e 0x21e43c689050dda 0x11c44381b3052a)) (q (w 0x17b20dfc13f146e 0xc5c6bb8be51d0a 0x5440a987831126 0x31c35981bf0256) (w 0x4fc3d2889f0ff6 0x51c4348047110e 0x54c0be41bf800a 0x21a409f81231c7a)))))) (q (q (q (q (q (w 0x6fc41680bf028e 0x224c07f88e282fb 0x28dc71e81531932 0x241436e8e6902fa) (w 0x21a40df882d017e 0x2fc0da40ff828e 0x221c07f813f0f4a 0x1acc0f54147808e)) (q (w 0x1f1409f87a5018e 0x3fe0a3882d01fe 0x29fa0a3c3f902ad 0x12741fd83050612) (w 0x25fc37287a30936 0x36dc3e289030282 0x4fc3d2886900d2 0x186c0608129008e))) (q (q (w 0x210c51b812b01f2 0x17c0a4414181fe 0x224c09f87a50282 0x3e430d80c10252) (w 0x3fc4218a370256 0xbe470482268283 0x6143378b210d1a 0x9d47178ba7056e)) (q (w 0x4ac01e8141105a 0x3e451b81290c36 0x3fe07f88430182 0x11c4438df315a1) (w 0x4fc07f8c051126 0x1dc03e40ff8366 0x1c6210807100fe 0x70c00d837f1721)))) (q (q (q (w 0x1fe05b80779272 0x1b8409b803f0821 0x139427386c318c6 0x144fb413f800a) (w 0x52600286328283 0x18da003c005000d 0x1431c4157800a 0x6d60028b0482fb)) (q (w 0x25da0dfc0050d89 0x1436341eb800a 0x92600283368417 0x18c2130c0050c59) (w 0x1454b4283800a 0xb4600286d88553 0x1b9a176c00517c5 0x1458b4303800a))) (q (q (w 0xc260028a44860b 0xb20c4c0050311 0x1468d402d800a 0xcce0028cfc862f) (w 0x145a19bc0050b41 0x1469643c1800a 0x102e0028c6287d7 0x201a208c0050d35)) (q (w 0x146d94469800a 0x126e0028d7088d7 0x35fa24ec0051265 0x146ee44d5800a) (w 0x13e6002865289eb 0x34d228bc00514ed 0x14575457f800a 0x16860028cd88b1f))))) (q (q (q (q (w 0xf4a173c00505cd 0x141d743d3800a 0x174e0028d3c875f 0x10022ecc0050e65) (w 0x146294401800a 0xef600283bc8bdb 0x3c820fcc00503f1 0x1446a4607800a)) (q (w 0x18b60028f468c17 0x131a1b9c00506e5 0x1458144c7800a 0x18ce0028b128c63) (w 0x370208bc005022d 0x142734637800a 0x18e60028d2889cf 0x462002c0051651))) (q (q (w 0x4347ac465387b2 0xcee07c833a8ce7 0x88a33cc23f1599 0x1a3408c832705ba) (w 0x241433786430d76 0x1a6e31481ac8d2f 0x68a361c0df1019 0x9343c246c582ee)) (q (w 0x259436446c79182 0x2ad47a446d1815a 0x1ea2232c45f08ca 0x3adc3b646d99c4a) (w 0x25fa370c82d1046 0xfe446c46e787f2 0x46a1e8c3d1179e 0x7d418446fd813e)))) (q (q (q (w 0x1cc61ca8ca30b4a 0x1cce64187150c45 0x365a39cc0570c35 0x23a23a0c36b0772) (w 0x11043824749830a 0x1e0e5c684d48ea7 0x19da3c6c3991021 0x98431a479d8506)) (q (w 0xb8c01382e48f53 0x2be414c8a988f67 0x17403187728f73 0x1efe059884c8ee7) (w 0x39ca402c13d0f9d 0x100c56e480789c6 0x7b43628a049023 0xc3431988c083db))) (q (q (w 0xd3438f8904861b 0x1b1606089308c67 0x9fc38fc3751b79 0x1c0419383291d72) (w 0x324c5d848138d66 0x1fb45fc8ab0909b 0x25fa42ac9050df6 0x1b741fd83e1076a)) (q (w 0x14c28e4863920a 0x7f4409451d8232 0xf920fec5e30bc2 0xf8a469c05306a2) (w 0x147246ac9b3102e 0x4fe54c8119027e 0x341b6826109cd 0x4dc26483df07c2))))))))) (q (q (q (q (q (q (q (q (w 0x2c614180b08a3b 0xfec1ff8403027d 0x4fe48286fb0c86 0x6b246cc5170cdd) (w 0x112c52648dd84a2 0x9842ad863491db 0x9ac0e681d30bee 0x74c20848f382da)) (q (w 0x1914172880d039a 0xfac0ba44118cde 0x1b2e14186ca9207 0x11b2483c1850549) (w 0x11b627189cf088a 0x115e38384571661 0x5d21afc35f0685 0x281430d4317862e))) (q (q (w 0x24ae72b888e921f 0x2282402c8051071 0x24c611a8237037a 0x141c32c801902f5) (w 0x41c144820e8a0f 0x2442258f070a0e 0x6b44778a6f0256 0x15042568bca820f)) (q (w 0x41c2258a290896 0xfca083c12b146e 0x271c4c64289914a 0x141e3e781350f3e) (w 0xc845a149338602 0x371c2f0861b0472 0x189c2db8264928f 0xb8c0e589470b7a)))) (q (q (q (w 0x1cbc35086451266 0xfe413580c70cde 0x2712283c5a30a0e 0x109e213879f0d0a) (w 0x109c14085070365 0x109e0838c8b085e 0x2dc49c81c318e1 0x25120e1c4ad0256)) (q (w 0xcaa217cc1f063a 0x109c0e1c7890386 0xf3475744278b46 0x10b431543cd8796) (w 0x6b453784a70966 0x18941e68430894f 0x23bc537812b14aa 0x141e2d1842706f2))) (q (q (w 0x129e2d18427094d 0x6422383cd0685 0x129c05b89390912 0x23bc537812b0a0e) (w 0xf362d18427035a 0x6b445289c714dd 0x70a213c3cd0b46 0x109c1e684210b46)) (q (w 0x29641ad8b5c8387 0x109e2a38509079b 0x1e240d6832b095a 0x142433944478256) (w 0x4ac2a383cd00f2 0x101a1e6c5a30386 0x18430d448981d2 0x168c1e68a54894f))))) (q (q (q (q (w 0x33ac6798280879b 0x2dc04880d5056e 0x33a2283c61b0256 0x12b452a49338602) (w 0xc4a1e6c5a3079a 0x18412f817902ee 0x142c01984170212 0x1a1421341098672)) (q (w 0x29bc2a086290212 0x168c0958447079a 0x168c7a841098386 0x2d7c1bf817a84bf) (w 0x151c62e83391892 0x70c083812b095a 0x168c52a825f0212 0x271c6e283428213))) (q (q (w 0x1a8428341c38122 0x70c1e288c70cde 0x123c29d834306ca 0x12cc05b8091138e) (w 0x23bc0d688051256 0x4ac084862714de 0x16dc29041098b46 0xa340c182031536)) (q (w 0x35400b84390206 0x2dc09589390916 0x140408385250122 0x12cc52a40d58b46) (w 0xf3c1e2856301aa 0x168c28483430066 0x3562718109138e 0x70a083c4b10a75)))) (q (q (q (w 0x2dc095810701aa 0x12b403b40d58122 0x168c09580d5035a 0x4bc03c4077816e) (w 0x168c03b88ef036e 0x35612c861a80ef 0x29bc083c6271ea1 0x40a03bc5a300ee)) (q (w 0x1092084c099061e 0x1dc09580310622 0x70e0d688ef14de 0x5c77c81bd1131) (w 0x24408481050306 0x29bc03b812b016e 0x4260e181ad11de 0xd0c0c182730129))) (q (q (w 0x2dc048853b002e 0x424019855302f6 0x29bc47781ad0386 0x142200bc0770256) (w 0x151c06980930032 0x122c3cf808d010e 0x1dc09580b7138e 0xcaa019c017095a)) (q (w 0x4ac256803300fe 0x41c00b4033802e 0x5e0958a370066 0x101a019c151146d) (w 0x236203bc30109d2 0xa5c171407f8482 0x212431a8d33039a 0xaec15c831d0b1e)))))) (q (q (q (q (q (w 0x1512049c68d0642 0x4ac293852112f6 0x34e49a861a812b 0x41e54c8b8914cd) (w 0x4260a486d50741 0x176423e836b0a6d 0xc120a8c4f7066e 0x38b4152417b80a6)) (q (w 0x19bc33386a1007a 0x70e073839e837b 0x80e005800d11d1 0x97e01380290e69) (w 0x186a146c4750551 0x78430d431384a6 0xd96613861a83c3 0x1e8a1bfc9b50c35))) (q (q (w 0x1a3c44443a18602 0x20843b08828878b 0x197c33343cd903a 0x105e17e86a2880f) (w 0x186a212c2fd064d 0x19ac30d44279252 0x1f94277886a888f 0x462256c889115e)) (q (w 0xee428644b184be 0x1bb41b5800d0042 0x33bc54c86671402 0x21fc686887d120a) (w 0x1d02283ce790fe2 0x280447188610fda 0x199c010800d080e 0x2414376847b1532)))) (q (q (q (w 0x14361808d6c8a17 0x1bb442f850b08f9 0x223a23ec9051d9e 0x11f623e8865080e) (w 0x1e8a285c00d0bd9 0x1a0c27345278c6e 0x1bb43f3836b1292 0xdae4828a0111c6)) (q (w 0x33ba29dc6e303d5 0x217223ec47d19a6 0x29c3758e791352 0x186a1e6c3cd0eba) (w 0xa4319454197e2 0x3c346f0804d0232 0x1bac4a08ab307fe 0x280447180ab11f6))) (q (q (w 0x3b3c337875d0c46 0x311c30d4545869a 0x64e3ce81928b1f 0x168e1358441106d) (w 0x46232fc8cf10f9 0x190c5b88e7517f2 0x367a335c9050df6 0xb3c344431b8636)) (q (w 0xf1637583c4859f 0xb42341c0ad12d9 0x2aec201834d1566 0x17b42738eb685a3) (w 0x2ac0be44e784c2 0x215c5b886858bb2 0x151440e436b86d6 0x2b441280ad0fd2))))) (q (q (q (q (w 0x94e1298f5c8d13 0x1fdc4418f1b10ad 0x31ac454468f8fbe 0x1a2423e46a390ca) (w 0x9842ab81ea8dab 0x26e42a580530ad6 0x100c1688ab30732 0x232455d834d15fa)) (q (w 0x11f434486a28dc7 0x1ddc707883688fb 0xc6c56546898fae 0x1aa406386b3159a) (w 0x13bc4104741950a 0x2c6c3a0479d9056 0x43c40385469133 0x4ac3f387050926))) (q (q (w 0x201e22089050dda 0x233e0b6816b044d 0x351c1b58e8b1cd9 0x241437d88231032) (w 0x1104542873b1cba 0x1b2442b865e91b3 0x21c472e88d9015a 0x241454286430e76)) (q (w 0x2ec246cc5670882 0xc0475249299262 0x34447af49359a22 0x251e1668cde9273) (w 0x2f3a4a4c2cd18c9 0x2414321882f0f16 0xa824b2c7e50ace 0xa342ec42a199fe)))) (q (q (q (w 0x25ae7198bce851b 0x25be1138edf0449 0x24a60ce884d1251 0x13464bf83d909a1) (w 0x1e2e01e8bfb0f15 0x46404f803d1251 0x25de48286431532 0x386456549799bfa)) (q (w 0x46427484d09303 0x37f444a89050c86 0x388a268ca851332 0x1344444499f8926) (w 0x262a268c10d14aa 0x13424c5c82f0602 0x27c33244d18c52 0x22fc3ba8a348ccb))) (q (q (w 0x199446186610d52 0x1492330c0e90602 0x213a332c10d0c52 0x304c1f94775807a) (w 0x39d472e838d06d6 0x1c1c2b388710882 0x27c01e804b008a 0x32f473689990e76)) (q (w 0x213e0748565150a 0x3bbc4bb84cb0c35 0x2112265c4d1021a 0x13444bc861b109e) (w 0x39b2265c6290996 0x1dd64228cbd0eea 0x21ac3ba862911b1 0x132e26885650996))))))) (q (q (q (q (q (q (w 0x186a268cda107dd 0x214a3bacbab0cc2 0x244c4618bdb007a 0x20bc4c586ad0c86) (w 0x132c44446ad81d2 0x43431485008997 0x132c0868df4909f 0x22fe0868a548997)) (q (w 0x18412c8d4d194d 0x25dc30d42598846 0x25e606189289187 0x18d2461c4151185) (w 0x8c12589a38816 0x39b465e82fd05f6 0x9ac57c82e9075e 0x228c3fe882f1162))) (q (q (w 0x1dd442242e981d2 0x1dd417488448eeb 0xba6444886b0996 0x12c383836b0acd) (w 0x26a630d809f007a 0x1dbc3168d630659 0x26b642187eb1076 0x26a24d8c5af134d)) (q (w 0x15947368cbd12ee 0x24a24bbc0e907aa 0x1acc01e88bd1a92 0xcc607483290662) (w 0x24a633786bb0a19 0x132c4228775110e 0x26a626588b08eeb 0x104a356c6ad1089)))) (q (q (q (w 0x1ab2209cb3106c2 0xba644482e90eea 0x147c112809f1aa5 0x98c667861b1a16) (w 0xadc18e832115f2 0x23ec346813d021a 0x243438246ad8cde 0x152478c845b013e)) (q (w 0x1dd600b8567023e 0xb640be8d170bf5 0x147c4d082230156 0x1dd430d8d0b0482) (w 0x159c2b2810d0d5a 0x1aec09e888b0fe6 0x5c33788fb0d1a 0xa04056842e85b3))) (q (q (w 0x3b0c65a838f05b2 0x39cc37d873b09a6 0x197c2208905150a 0x43428088050a4a) (w 0x5c09e85670996 0x201a16cc9a905d2 0x186c4af86ad87f2 0x32d42768775121a)) (q (w 0x397448286fb10d6 0x159c2208a850e76 0x134c43883b5002e 0x2a1473986fb0e76) (w 0x3a422084cb120a 0x5c2b382d9108a 0x10ba16cc88905d2 0x159c056884501d2))))) (q (q (q (q (w 0xb641408889002e 0x22fc17442d985d2 0x108436988068997 0x1bec269838d0f0a) (w 0x5c2b38441120a 0xb64265884501d2 0xb6644482e90272 0xba620188130bc5)) (q (w 0x132e2ab85590bbd 0x28122f1c63b0bb1 0x14d2030c061033a 0x181a369c3fb09ee) (w 0xafc31d87758afe 0x2f9c4c748138da6 0x257e16082bf032a 0x24ec36986390c0d))) (q (q (w 0x19dc4af8acb0d72 0x284156828302ae 0x33445db42838602 0xa0c353860104d2) (w 0x1a5c11e823b1596 0x260430d89d900ae 0x21ac44a88c301ca 0xa542b288a30ffa)) (q (w 0x31c3a5866f0d76 0x260231cca850e76 0x18e442246778d76 0x102c08b463985b2) (w 0x1ae60ab867e8d2f 0x1b744cf495f83ba 0x19bc48288e311f6 0x101408689651303)))) (q (q (q (w 0x228c2cf874092cb 0x34ca4d4c82f133f 0x290c14d868d1096 0x26a44ec866f1642) (w 0x21ac417826b0602 0x1d324d4c8a30ffa 0x26a4422438b8716 0x26c408f49a98c72)) (q (w 0x26c601e80570c36 0x22c24d9c72f05d1 0x26d6451882f1132 0x89a4e2c11f0c35) (w 0x17624e3c195004e 0x14c38083050da6 0x199c20380c71532 0x13402983d2880f))) (q (q (w 0xebc33382470496 0x1acc21289b293a7 0xac4131801e884b 0xd745488f570cb2) (w 0xea421183ef1676 0x23e200fcc651782 0x7c158c10d00ca 0x293200fc89518ca)) (q (w 0x1f1a4d9c19d1c8a 0xf41ae8d890cb2 0x108c63383ef1676 0x22f47ab89b30562) (w 0x7c15b8acb0d66 0x2cea00fc3a9108a 0x3d5c4d942b18cb2 0x26a400f82d8917b)))))) (q (q (q (q (q (w 0x1fc01e86b0803f 0x1ff445183a90c36 0x26a416c88b1117a 0x10e41e8401f803e) (w 0x19642e184e1007a 0x159c05681a50f8e 0x9ac26e84e30ac6 0xea4422882f112a)) (q (w 0x18a416c89a9003e 0x211449488b0803f 0x90402341a5803e 0x26ce7848b209353) (w 0x69400f89b51089 0x69645f801f8b3e 0x10761ae841d07dd 0x26c445949d58e9a))) (q (q (w 0x2a844d2818509ba 0x254421a838306f2 0x3cb479886230a8e 0x18a409c812b11b6) (w 0x43409781b70a06 0x69416c801f16fa 0x10ac47e879e86f3 0x3d421c1c4b50a8e)) (q (w 0xe0a215c01f021a 0xde421583838a06 0x2df409781b70256 0xde60d282d9003e) (w 0x21141c18d911289 0xde414080ad195e 0x4bc0db85670256 0x7c00b8b7d021a)))) (q (q (q (w 0x140c59d81a505b2 0x7c0d2812f036e 0x384c30d401f85b2 0x2c8432282b718ca) (w 0x7c784810d0cde 0x1f1c06f898a834b 0x694422866f0c8a 0x22bc02b89fa834b)) (q (w 0x19bc346884510d6 0x2ddc49681850c36 0x101a1bcc5510b22 0x1ff44178895015a) (w 0x159c422886b1146 0x7c2a8872b06f2 0x1c045cd889486f3 0x69432c8379018e))) (q (q (w 0x43452a84e305b2 0x2c600780b0834b 0x1b7a1bcc4851c89 0x13641c683e50cee) (w 0x6741a2878b06f2 0xa0c0584383975a 0x186c02b89d913f6 0x22bc46180e50706)) (q (w 0x228c3fe886b112a 0x1a3414a85510aca 0xb640d2846f0cde 0x176430340b1803e) (w 0x1b4c0728115036a 0x21ac44a88c3080e 0x31c38088a30ffa 0x2c42b389050c86))))) (q (q (q (q (w 0x1b44b240b1908a 0x6bc15c81d1049e 0xc045658a331486 0x20bc44a826b075e) (w 0x175c45187fd108a 0x31c35988af10d6 0x2602036c0b1003e 0x342c03f40b1880a)) (q (w 0x2b44c28566834b 0x373c4e98493013e 0x21ac422882f1162 0x2b02141c8a30ffa) (w 0xa0a1c1c5570ab2 0x295416c806d0c72 0x9ec353406d821a 0x186c519823b04d2))) (q (q (w 0x2b2c15b81af18ca 0x1acc3768301159a 0x1eb42b380c7120a 0x22bc42282d9052a) (w 0x27c6ce427b803e 0x20bc6118185054a 0xbf40e882e28507 0x39400582bb07a6)) (q (w 0x1a0c3648bcf15e6 0x18fc32282830ace 0x1d74337826b0c86 0x22bc13d882f120a) (w 0xb6445187fd108a 0x1b6036801f0aa2 0x18841dd85c50bc5 0x9ee3aa870b0a6a)))) (q (q (q (w 0x1b60868a5500d9 0x37c17f87b91da9 0x46a06fc0c70d66 0x38e43fd42838152) (w 0x5ec54c43bb82d6 0x18a4036417b8cce 0x10d602b807e8857 0x12163fe886b1162)) (q (w 0x37ac03f44d99146 0x43441d87eb1086 0x43458d8f028b23 0x47c26c861a8bc7) (w 0x18e600f85510856 0x19de4218deb0d55 0x44402b8ce3063d 0x1a34086867712de))) (q (q (w 0x614698431f8cde 0x154408f861b063e 0x18e4036801f0c52 0xd7447e84c0863f) (w 0x2f1c2a384b9096a 0x26b2260c503170e 0x57c26046399636 0x2f7478486390842)) (q (w 0x186c16c804700da 0x7c18f8551023e 0x4ac26046398856 0x371c2df87808983) (w 0x4e426083f90842 0x154431480470ce6 0x47c30d80c70e5e 0x7c2a886390c52)))))))) (q (q (q (q (q (q (w 0x47e18f82d900da 0x10ac45882651739 0x1b608f806d003e 0x21f208fc2651161) (w 0xbfc361426598b2 0x8be117861a85b3 0x3a4234887f0c69 0x3d0c1da8bf8863f)) (q (w 0x4621dac0091ce6 0x9343c9442b809a 0x1fcc08681a48983 0x10fc0f541a59116) (w 0x3a403b463984c2 0x1de44a88451112 0x27c2038a690acd 0x19de43587fd1146))) (q (q (w 0x98c2fb86011e4d 0x19143ae873d055e 0x1ed430e46ab8cde 0x39822f7cf270bde) (w 0x9a464f8a430396 0x19dc35585ef04f2 0x167c2a7821718a2 0x19bc322874b0bae)) (q (w 0x21ac36987fd1146 0x6bc15b83010e02 0x2b3406386b31596 0x2edc640863c8bdf) (w 0x204c353860104d2 0x6bc2f7861b0476 0x1ff44358acb159a 0x1d2c38086b31146)))) (q (q (q (w 0x2f822f7c295018e 0xae452189d91096 0x2b2c566826b0e82 0x1acc45187fd105e) (w 0x21142f7886b018e 0x2254036859f00ee 0x22246b4848880ef 0x17be27184dc8913)) (q (w 0xea42d885bd1bf6 0x122642283010912 0x122233bc4690c69 0x1dc44a806d0a9e) (w 0x25c42518a3480ef 0x1acc35a88e50dea 0x226441044898602 0x3902251c87f110e))) (q (q (w 0x169a03bc89500ee 0x542355c1d10b8a 0x1a9c31d8567014a 0x187c1318269199a) (w 0xadc3fe88a30bee 0x28408b461f852a 0x18d412782e708d2 0x85c30f86010d4e)) (q (w 0x1d7439e87fd1146 0xd4a050c295035e 0x28cc07282690312 0x228c30d8a0d19d2) (w 0x2c8208bc8af0ffa 0x28656683010142 0x39431a8697049d 0x284417898b0572))))) (q (q (q (q (w 0x6bc3558117042e 0x24ec3a586450e46 0x2b3459086430dda 0x31c2a5866f150a) (w 0x1ff445588af120a 0x211418085d71146 0xcda050c06d00ee 0x34ec2df8117958a)) (q (w 0x22bc4588a5306a7 0x1cbc45187fd1156 0x2b2c0d780c70e96 0x31c3598301159a) (w 0x1dc03688450142 0x7ec2d34077912a 0x18a403b40a183a2 0x8c004895e83f7))) (q (q (w 0x36240b6821b03e2 0x241432182d914fa 0x14c63f886a85b3 0x3a426386671112) (w 0x33342b38a8f014a 0x228c15f8f2704c6 0x31c35988450ffa 0xadc0d7866f0c8a)) (q (w 0xafe30d859f1642 0x2edc04d84e30209 0x1e9c35380b50122 0x6dc417815f057e) (w 0x228c2cf82d90e82 0x1acc70787851636 0x2c840d780c70e96 0x211456682470602)))) (q (q (q (w 0x19b42b5409b9162 0x2dcc2ff820b0b0e 0x152c7528ad31a76 0x6bc04d88af0b7e) (w 0x190c4e687150e4e 0x24143118acd1642 0x22ac42288b10602 0x7ec03b88a30ffa)) (q (w 0x9a4173407780da 0xe341fb409b95f2 0x7ee314888e82bf 0xafe452899b0685) (w 0x134125824707a5 0xadc48542d9875e 0x131e0e587b685cf 0x2302173c2e71641))) (q (q (w 0x124c083456b8616 0x4222d3c4e915a2 0x26e41f283b30052 0x156430e41098156) (w 0x135433343b38ab6 0x187645f807689ab 0x187e4558b8d1111 0x159c086810f1dde)) (q (w 0x19b600b89050dda 0x201c22a8113028d 0xd347398b8d0ec2 0x1ff4455888910d6) (w 0x21c448286ed0ace 0x51e00b875d0e7a 0x1b403b861d0cda 0xe3420c8ae28cdb)))))) (q (q (q (q (w 0x39cc73a842109c6 0x4347a888890f0a 0x241437d85670256 0x1b43368dff002e) (w 0x106630e80770272 0x19b60898b8b0c65 0x159c0878ce709b5 0x2b4c0024697802e)) (q (w 0x5f421e85f10802 0x47472a847f009a 0x19b448286ed0c86 0xd34458869715f2) (w 0x21ac18085030c52 0x1ff4455884500ea 0x106426285671146 0x1dc00b89050dda))) (q (q (w 0x12d2002c61d00da 0x3d443c28243174a 0x187400281b70a06 0x1dc0978139021a) (w 0x1de31280058832 0x47634688cf0a2d 0x21a43fd889f027d 0xb6209cc81700f6)) (q (w 0x208c4e98e6d0012 0x222c42f887d1126 0xe0a09fc8390fe6 0x1ce475142439d22) (w 0x100c42183010cc2 0xc042448d6c8803 0x106643488331e16 0x186a200c8170802)))) (q (q (w 0xc043308d6d0d5e 0x20e442f887d1126 0x12261258328887b 0x20da20cc41910b9) (w 0x1ec6b68ebf0602 0x106406388c30d66 0x28d2200c43d0802 0x100c322883304d6)) (w 0x247440b81390cde 0x273 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,31738066279019207557824551),(2,16644522015),(3,220454363152390),(11,1761313),(15,1117021915707818015),(22,247603725368623709387250311174),(23,111834272372428192084607026),(25,118208171581585),(27,1117019166056308833),(29,111611974221965),(33,12322888955985366491143),(35,16107921520),(36,932332544308986001),(44,85772108693537),(48,70730683775565250262589585),(54,136354945515551),(56,68009715026031669142495374),(57,6899870500373311791134),(58,136349911097375),(59,16174759967),(60,15100788766),(61,8855419042361449373723),(63,34155843964615892427595790),(73,71950834196086004564417656596814118945),(74,128649974784033),(75,8117391650680351146124),(77,2170465433734650001600150000361498),(78,131956093706352),(80,13355924648405873598509),(88,7932536844291819167761),(99,413),(100,15033622624),(101,129205167079470),(103,131956093870192),(105,113810192195630),(106,132503030603822),(110,131956093468784),(111,265742616732360733),(118,15089697877567354396682),(122,29319808793396580555415574),(123,1080992560946405475),(124,118210050777247),(126,103916332548273),(127,16107430000),(131,65289926773522866186215450),(132,3724368744993824620565539639631365104503808014),(139,1010270297401725456251433525341),(140,1288047087694594062),(141,1288047087694561294),(142,130869909538296972857040910),(143,1117024664688214071),(147,100616052662414),(150,62266542718690826520821838),(152,14564114486),(153,1117006519592149162),(155,10551947481160811274251),(156,4868318109000072046204482708832287),(157,436899746691670033),(159,4868332967908058817435746164801567),(160,32342455257719094366240774),(161,136349912006689),(163,614087781022193188667488722970),(164,218255339896838),(168,8276094731444385803449840840212502),(171,222653386407942),(174,129207314743453),(175,113812742193227),(185,13578424996245335941165),(186,14905419600110310195234),(189,123615579906890551083130902),(190,224852409663494),(191,8634085153222950486172),(192,4169428061659701960721),(193,12081004712),(196,31133529438104465258635274),(201,30829305680793253087100934),(202,10847144912192706764806),(203,203424886579250),(207,1040455772025569454),(208,126455515504777),(210,67707446465937139724189727),(214,123155906691105),(217,16107970672),(218,1012721393541430119660534218762),(219,1277980),(221,11437373169107428753439),(222,579412159892778200177200848918),(223,1824012830304206920),(224,8523359635189951356974),(225,17614299410440977953203345825040949275),(226,9150666051479267647654),(227,136355549880457),(228,8892371075658583056529),(237,10994520702001000833034),(238,10994736874783114616842),(239,10994736881380184383498),(240,102815948431406),(245,1747451636638908488),(246,70730646787499311108546702),(251,3959873578),(252,3166841946426044148029137236295895989476368410),(253,132506587021408),(254,560846487465677548217850864178905628295200),(255,128452353101016640017219596),(256,32439284351002),(257,58830784421895),(258,1630365194696343594),(259,8855274856800871374880),(260,1080950779504500769),(261,1837523629186318408),(262,1085494515534741673),(263,8117405160929678827668),(264,136355213959343),(265,16108069005),(266,8707705472140105195665),(279,792727002435403815),(281,136905304703072),(289,62129185759311),(292,1769969634775760968),(295,2271877479334687806636249575604240),(297,8892366574258851537069),(299,72846414752957380297089193),(300,596757828733772546174040121489),(301,8892389092256384262289),(302,32439284260889),(303,58830448975883),(304,213857293385734),(306,70730425570698803507068954),(310,1378133375436881971),(315,846783329437295936797848035379),(317,4817106620352974329084949132552847492632559648),(320,12214255649),(321,10551785325735635435527),(323,51509958133631061579194132508990234634),(324,954876934013198478),(325,75264192533156596718952598),(326,55497297305167872291720338552861769751),(336,421967084667289578646179748031015021772834),(339,1080966727188471920),(340,123624987840968476691021847),(341,136351992635535),(342,15089589791725851959306),(344,1058466322848481437),(345,9187487455640946991200),(351,7933054828629254611086),(359,75263602079690012673384598),(360,3925385790961091677622365131012634857477242911),(361,114856808354507317928738876),(364,18777373877034661764033056755624828934),(365,153825078034754829045910159355506726273055),(368,71952335094390630085134960507564015639),(371,6751778579393078878234),(372,68462705989462591335182352425515499552),(374,14942272545964605792262),(375,69823841746828046554751146),(385,17614339990117884059277381986131656736),(386,15089702383366206349318),(388,2140029502325308604422),(390,3689785682599610654746),(393,132503030833198),(394,12685099164),(395,247617327739620395210714185762),(397,777458384895053158769477689390),(399,4421711386238358975924283461820422),(401,34156139337725794039750688),(405,86871888756769),(406,62126165319697),(407,7505377983709173423876106913333298),(408,4685689757391776498417037220249631),(409,50180385232885341968731617219062284294),(410,6369290704535132968235430133874715),(411,1837523630058872904),(413,74961924054142260266500255),(414,114856808120259114409836573),(416,106393737249296278226206736),(417,14228750536),(425,500914421623534753620338289691009459961888),(426,12027664488512367419398),(427,12027736546106405347334),(428,12684034080),(431,1040449725651321031),(434,102815948193838),(435,69521130730622216419066004),(437,138851823021309267479844529586994787074058),(441,279806791333785190817610465314),(443,127243279833567804797796360),(444,968389931717550246),(445,995414828620832910),(446,9187559539076192723097),(447,1121523314097201198),(448,1058466323519627465),(449,1657386792058101839),(450,53198934889711963091353740),(451,1040455773166624969),(452,66800678634040638034854036),(453,71032509456158425936887965),(462,10670579735),(463,262473514573395310948597170186),(464,32439284269081),(470,34156102444244242884984849),(471,247611886318976968973818789919),(473,25502195772),(474,470968409935437682643994448301546373570575),(477,1360219032015683619),(478,279804675603033005058632851490),(479,15200626076826045120544),(480,555396320233986056471815510634630555992074),(481,113813212414094),(482,15533275522623704064022),(483,15906595021),(484,1080950775276232734),(486,69521278336098899612852249),(488,319901816720765743859613968165253381611534),(489,136122750940485778154724214206602305159174),(495,1504246261309063238),(496,1504246261309063182),(497,1504246261309030414),(498,1504245711217672206),(501,1823983689890258959),(512,4868350300882440354113504952975391),(515,2028481147029839834080958077984790),(517,14351814606019314769930),(520,247606143921333798935885725702),(521,1058472921126330575),(522,355810211233259546),(523,3367551376800415157656411500290138221190660130),(526,1040445326933696657),(527,1013424829015400495),(530,8356632561984554134948547716726816),(531,708172733762614003680923615263),(532,8855148803290573307934),(533,10551893412126692425739),(534,132505379938449),(535,265742616799428630),(537,1008923428546789520),(538,34155844108738227463258143),(541,16617195862012035674647215643683971087),(545,1522266157846528083),(547,129205166784558),(555,1040449725315358862),(556,8486511180284925698087),(557,53882311598165),(558,104581233990618068095221819),(560,8265136760400725508246),(561,114861309292490267627970658),(562,64383085321286005657092240),(564,14351832620417824284678),(565,15052993577442286829597),(566,604182446987125824255425675357),(569,856683826994317094600625569815),(572,1540279456911474758),(573,1540279456911474710),(574,326709292092749578782299759715391142887455),(575,1540278906820018198),(576,409845160357371918),(577,74961665939336815237070935),(578,74962256181058891390648351),(580,1441214006923960352),(582,8302021240248908120221),(589,27202970916779489044283398),(590,1012721393541430119660534341646),(592,258938448018291339841239269359849318492178955393761286),(593,72543592777007300184858656),(595,113809185431598),(596,792375319070627035314632597536),(598,9150639022733335445591),(599,136903627759817),(600,86442144147048117584379915),(603,75263491412736369298186390),(604,1080990919330308294),(605,1630414673122517034),(606,75263048690874751508447377),(607,1117015867454570701),(608,508960090381287441),(609,74961665925842512922214550),(611,78072909275179),(613,202317723639856),(614,1558296054712647754),(615,1558296054712647706),(616,103370832354941637258575959),(617,1558295504352788506),(618,1825612476385536335380054345474070),(619,1008893188151312417),(620,9150666037723358560287),(623,120410617757789),(627,32154296149512646684405254918941967258339864821766),(631,481935193746825247),(634,14942272559708702466054),(636,17530678898132519078674438),(638,1657386792527863825),(639,1558295504687964186),(640,1008919576832491553),(643,554663031952622188590629380118),(644,123709890822301),(645,23576673127328011293679626),(646,11806956639300933345312),(647,1053962723153895598),(649,63778184716348),(650,871584748658485019619367772192),(651,1072086298937728802744458010638),(652,29319845686869884500394006),(653,827014676889565655717609332750),(654,30512035821975053840924863109280808301809214152731),(655,10551893420373029634070),(656,1053965468711075873),(657,981863890114265121),(658,1008926173902356513),(659,2028481148842970291074770065948697),(660,960673812940915499691307376719),(664,1585320401323098192),(665,1585320401323098144),(666,1585320401323032608),(667,1585320401054597152),(668,4543774795935363567277036937527432),(669,1526775254897754184),(670,981871590655082529),(671,96217938968721),(672,1085462629361762350),(673,128657559052494),(674,2089335806503677274189877647507487),(678,194620672491619),(679,1884387),(680,1917155),(681,119311441690777),(686,123709286916303),(687,129207784546347),(688,136903762043084),(689,1040453024387555530),(691,1753174),(692,1121523864993980569),(693,3221594144),(703,15052993577442018426905),(709,1621353597059530792),(710,1837530227665338408),(711,1058470170803527726),(712,72543150073137538500132895),(717,8855486620552029077654),(718,1080993118353334442),(720,1022662088029581465168818470943),(721,8043618133502381711411),(723,7932536850888888934426),(725,569514684466311547505743290383),(732,1062978719843696715),(736,96217939026065),(737,1058466322848489614),(741,277331515939561726010775109666),(742,1085496717511073962),(743,1085496716369961130),(744,1058458625931321514),(745,30226429398166602210934808),(746,131957301805228),(748,15052993577442018517068),(753,72543149501174337503485967),(754,1117012561536606283),(755,1441184319505956881),(756,1085494518957351078),(758,23575750736071234615853062),(759,14698496093),(761,13208332673172088709158),(764,1013397337870090382),(770,16645005492),(771,123323420558933362301591584),(773,8276094658304262991257186722897949),(779,409875398806396954),(781,1425454),(783,103372308198059121276739606),(785,424),(790,3689560502618242146321),(791,1035945575932575886),(792,2069053395086415477384108627476486),(793,463918595677175822),(794,14315123789751604543522),(795,30226724577590380878692386),(796,247615513981974117185715519494),(797,15089887040847405711394),(798,7785300018),(799,3449143),(800,71032435610619940699447454),(801,3514655),(802,3547451),(803,123155772522529),(805,113808983597131),(807,463901001343385614),(808,3186971),(809,86441184830811531334901786),(811,3318043),(812,121510733349021),(813,7564011833272793464977),(814,3514653),(815,8265123232001669980187),(817,710640149700285549333606301718),(818,1085487363003785247),(819,17594266599438),(820,14499591230488700059682),(821,17614238563213073692367610128567058438),(823,432),(824,59380809392170),(825,10469253151),(826,3186983),(827,2028387053007461865898507810070534),(828,32438747398161),(829,3186987),(832,3350827),(833,11437373171306787553311),(834,2028481147634597968354645616287754),(835,8855446063962301530208),(836,8043618172539138613338),(837,123155503128600),(838,3547439),(839,4665494005708967046321137626234912),(840,3186995),(841,1022419932032606358),(844,391843406298734606),(845,132501755527201),(846,123155504037921),(847,72544183180948030882267184),(848,3547447),(849,72544035606949261717733408),(850,3350841),(852,3416379),(853,1630361895557357613),(854,68005435052602008715665439),(856,120410416431246),(859,1080992564033462302),(860,164379270135814),(861,3547457),(862,30790016974870),(863,72544183234975834254794831),(864,3219787),(866,127008291610783),(867,1116971880008876064),(868,10551929453568162258970),(869,179772432924678),(870,57494912166266088324436131545224568858),(871,8523328116583991533599),(872,26297162157928485549760538),(873,1585320400450592800),(874,313097000129772400313660272142696424144927),(876,96719895442921293625950238),(877,1585320400987529296),(878,3514703),(880,871582331471045670604538036256),(881,267919560876763987868879193025419316005258250072358943),(882,25841274978329),(883,114905475416096),(884,136903761952921),(885,3449175),(886,3514711),(888,15827770336038032629782),(890,3383643),(891,27808651527870649867649038),(892,534855082268526168386226962446),(893,3514715),(894,1288112508703596558),(895,27506272499040244306853919),(897,34156102444244794721402912),(898,47834259308566),(899,1040449725315334286),(900,3948067152569081397327),(902,1116992773346951200),(905,3449191),(906,3481959),(907,1657386792527921199),(911,31738066301526758991953954),(912,594277112177051972574025875486),(913,3416427),(914,16175071328),(915,3481963),(916,129361814882669232803545114),(917,1085494518957662409),(918,1441184320109936669),(920,7342497225312352008643822783381510),(921,58830852251686),(922,58830449360938),(923,12349530278),(925,3416435),(926,3449203),(927,1657439569421631536),(928,3911160136028446375968),(929,126457998663854),(930,1080992568462647392),(931,128655411265710),(932,91816402411590),(934,120410080870557),(935,203416228257845),(937,50033618108438),(939,114856808354500720858873916),(940,87421711753366),(941,7785513052),(942,420),(943,62129588273200),(944,463920795304517711),(945,4169450593402606714912),(949,1040451924875952278),(952,8264961050187745640480),(953,788217355561451536),(954,1010265461218782099026634604569),(958,1504313881341321286),(961,465523393523054796384341419085523652362255),(963,8855148782952561377310),(964,86871620321313),(966,13355924648407215857675),(967,12618689958977527660566),(971,936862531476611143),(974,70730204047574910324097055),(977,32989040082969),(980,30225064149929771279663110),(981,8523364149783822516369),(985,1414163272303001611),(990,1053921485226065969),(991,716158662683533454),(997,1121523315976560841),(1000,927842140230508701),(1006,481935193209544730),(1011,1540281106246066246),(1015,62129588461610),(1018,132505379938511),(1023,3579078221850168655904),(1024,12550856874),(1025,1058470171474722986),(1026,1008908581716049953),(1027,68009751608732953795108895),(1028,14161272974),(1029,121510599155912),(1030,32989308600346),(1031,842273747042107549),(1032,66196436765371994835517454),(1033,58488060295680909584238072413102014489),(1034,8043613682685285965914),(1035,8855419053355559501905),(1037,1441184320109912089),(1039,1121523315976298665),(1043,995413729243398294),(1048,72543592885088743304986653),(1050,963870386419859479),(1054,1117024653010133024),(1059,6714970653592272502815),(1060,1751943688910815247),(1062,1040432131384664214),(1063,1085480765128712223),(1064,1058466322848481478),(1065,1040445322906222615),(1066,4178438850960381392350139125981190),(1067,2069045967446364228017054028128278),(1068,136901480013993),(1069,916146359718113035518801985586),(1073,436892599731879950),(1078,8043465012764586795031),(1079,62129588420650),(1080,203424282624101),(1081,14161477815),(1082,8486511197880870289497),(1088,136901614207129),(1094,9187518998432672465041),(1100,4169441597198401200160),(1102,103916399558813),(1104,98967926169768),(1106,116562259992721),(1114,12322934001327489499206),(1115,72844680538322124993282214),(1116,113813011112078),(1117,11142342353119804121105),(1118,8671010166567828119727),(1120,4026925088),(1122,1058459725644046478),(1123,932357836364963985),(1124,1612415116274950179),(1125,37222724827711275799777736282075684896),(1126,13355951674954057736271),(1127,166029410197518),(1128,102816753746087),(1129,12322888955435275247623),(1130,6774919089568719059797132448415758),(1131,8486484160886587252763),(1132,37222805977165799085288116127361400863),(1134,8264938578374802260001),(1135,53330340937759),(1136,1711427238203187229),(1137,53332220182560),(1139,12986944724889504055321),(1140,58830784872486),(1141,1058466873409683663),(1142,129207314866383),(1143,123155906789409),(1144,132503232192687),(1145,7504734207432503206771273614295046),(1146,1396148323836420134),(1147,62129588469840),(1148,129207314800782),(1149,3547423),(1150,120410819068061),(1151,11142297321521979711530),(1152,1441214006924009504),(1153,247603725626923168463912689679),(1154,428),(1155,1396207697397170198),(1156,12322780866295170981919),(1158,247614305093061503704348508170),(1159,1053944578527313966),(1160,842273747780182166),(1161,10551947470165694996494),(1162,1121523315238363340),(1163,1040440377856114857),(1164,1058448728514723996),(1165,11142315338119512449038),(1166,8855364996965891448886),(1167,1013423728900579470),(1168,1013406134097330321),(1169,118209782210702),(1170,175925820325936),(1171,10994750418568285085706),(1172,1040432126820311072),(1173,1035951070201561121),(1174,1044962122311065775),(1175,58827831918639),(1176,833264898855452814),(1177,58827831894042),(1178,67707889390466241860689950),(1179,114852122264444128058548253),(1180,554663029886699447825213947934),(1181,3514721),(1182,2892097),(1183,12215115830),(1184,3481935),(1185,8855364983771751915550),(1187,9187518980838338584729),(1188,1121523313090617497),(1189,6774572423133787505701355407032334),(1190,8855477611153751400601),(1191,8043496567099238236206),(1192,3481903),(1193,120960977404087),(1194,7342826558471408634656746782941280),(1195,86441553801710807428620317),(1196,96722920717973624549802014),(1197,8264983614370068307998),(1198,981870487184031777),(1200,69823399137573463825432678),(1201,10588822941716789379103),(1203,8597218666330316988586),(1204,463901001410535438),(1205,26296202859673312393682958),(1206,1396148323769171990),(1207,91282754872004453815599118),(1208,3416445),(1209,932341891634380959),(1210,247724370401951767),(1211,38385657290193682828892942592676986911),(1212,1040449723704926350),(1213,10738720921),(1214,103915862761628),(1215,53332488618016),(1217,8892344068353730928655),(1219,1062978718233223343),(1220,113811198828694),(1221,1414266634650476570),(1222,15100739608),(1223,2213825487468333629454),(1224,12282232991),(1225,8892389116448727556303),(1226,3383631),(1227,129205167038621),(1228,3416411),(1230,1085494517078286505),(1231,9150643438911654051872),(1232,1441214007192518703),(1233,2028377149487147582856308617043978),(1235,1040432130981970062),(1236,131956092575791),(1237,3221487645),(1239,128653330300989),(1241,102265050824736),(1242,9150666024533178671136),(1243,2066251526631850164238),(1245,1053929181136314398),(1246,1053968771675086944),(1247,1053962173465280654),(1248,1657386792460754961),(1249,8265123215508995563547),(1250,9150666051479267631150),(1251,50184320121860138040179832348880232454),(1252,102816686727318),(1253,102816686727321),(1255,123159933321309),(1256,129206173802669),(1257,2292159897098957734867316498489366),(1258,8523382164185217736849),(1259,14698496083),(1260,355810211233259542),(1261,70730646931632093517963423),(1264,128657559011534),(1265,8634112167667311427626),(1266,12617998519),(1267,8855473083357954695207),(1268,12415631392),(1269,113812741693455),(1270,12550873269),(1271,8523413693780991590574),(1273,3948067150369521066031),(1276,6862832853051513225232),(1279,12617969311018801094687),(1280,53332488683552),(1281,1630361895893024810),(1282,1053944579131490446),(1283,12683968544),(1284,1396148323836420118),(1285,136349642858551),(1288,123155772080189),(1291,1080993118353318058),(1293,1053962723153674399),(1295,13208332681418425950255),(1297,1085496717980688557),(1298,12322934001327489499150),(1299,103366643671182),(1300,123709756686493),(1301,827016490278240978391219650574),(1303,2150183024433192946639856491315210),(1304,14698602698),(1306,1414180314733232159),(1309,11031603344631304355874),(1310,103915594293390),(1311,96218677321870),(1313,3959832618),(1315,12322906976431257542670),(1317,12349530151),(1318,129207314825423),(1320,131951059410991),(1321,1711429987989159996),(1322,136354475524129),(1323,1035946125889749142),(1326,571994192503022884788084400151),(1327,1035930730914758806),(1330,508965588275159088),(1331,50583642456090),(1332,1035948325248549047),(1333,3959881760),(1334,136351858401432),(1335,123155906756641),(1337,12987016787981636993041),(1341,1035928531555958934),(1343,594245071879327059109264850984),(1345,1013430876934242385),(1346,416),(1347,15100797081),(1348,1058466322915647686),(1350,14698561741),(1352,15235342503),(1353,12282405017),(1354,827043686533867342118183862342),(1356,17594266632214),(1357,481935743771099215),(1358,53332421525578),(1360,127007620407462),(1361,175925618802717),(1362,1630365194696540234),(1363,777520038636113978410867761199),(1364,87421711687822),(1367,1040449725517127830),(1371,32039412254177977467748358),(1372,788217356233130129),(1373,12987016787981905813536),(1374,12282224782),(1375,55497419007054343473973257905663180870),(1378,13577312604388663763017),(1380,1085494518957400233),(1381,175925820325920),(1382,3959816224),(1383,53332219789341),(1384,53332421574688),(1385,63779258589244),(1386,10671538209),(1387,12618009843415447429145),(1388,10671472673),(1389,911196413097220814963944988702),(1391,8264825971336050040848),(1392,1121530463204868153),(1394,13577312604388260962351),(1395,10671595673),(1398,8080110801832988901398),(1399,66499000721098271890784399),(1400,891425031278863905493223014470),(1401,11437373169657520209951),(1402,73752592536779443454320793),(1403,8707921672962785788108),(1404,32989308665882),(1405,1080993118353580239),(1408,247605539200129040543652315146),(1411,1842027227269890082),(1413,4169432579004030124064),(1414,7785431122),(1415,1121523315976626377),(1416,32438814482449),(1421,62126366777376),(1422,129207784661197),(1423,16443408573),(1424,4026990624),(1425,8486511163792654278743),(1427,1657386792460615727),(1430,1080993118353457354),(1431,100953275899579284265820174),(1432,127008090284239),(1433,2028466291749552967052931537059846),(1435,12214599734),(1436,14765744341),(1437,129207382008015),(1438,8560329705974532849870),(1439,534850550051423518200377278608),(1442,1657386792460812368),(1444,175925820260384),(1446,58830784905258),(1447,26391433527334),(1448,1040455773099507878),(1449,102816619479190),(1450,8523413693231168676015),(1453,1711431637659377756),(1457,29319845736439718850330655),(1458,111230030895630445860749342),(1459,1378133375638200343),(1460,120960977207455),(1462,1085496717980950733),(1463,123707340349597),(1464,436899196801646618),(1465,1630361895557636173),(1466,508960089508675613),(1468,3758489632),(1472,8486488680436113793183),(1473,102816686727327),(1474,128657021952174),(1475,9150666051479267893455),(1478,12618036867212570648598),(1479,262473513392659557448776220682),(1482,14765744343),(1483,986406529786888335),(1484,106394622638968621897580576),(1486,15100985398),(1487,53330273763357),(1488,12987016787981838319633),(1491,118210050842790),(1492,129758144053347),(1493,409860004838113311),(1495,75264229494205337832972438),(1497,13577312603838975057999),(1498,1121523865060548665),(1499,1711543786435682336),(1500,100949106403997718168084494),(1501,118761685950623),(1503,113810192195729),(1504,8670987648569691291822),(1505,8634112156669644849190),(1506,59485062437019639940397353020015870024),(1508,12617998487),(1509,118761685926041),(1510,15089945614031377539106),(1511,10551929453568162258958),(1512,114363101986891),(1515,1117015867252736089),(1516,1058460275534569670),(1518,62126433886240),(1519,16174727222),(1520,14315123789751940145186),(1523,14905419600110645796898),(1524,1058459725644292241),(1525,12550840490),(1526,8855446074959027961910),(1527,129205234262191),(1529,10671562894),(1530,1035927981598785678),(1533,1085463728604979342),(1534,1044962122311000233),(1536,8670987648019868377263),(1537,101716571013289),(1538,8855446079355061403737),(1540,1040428282691272873),(1543,8265118744350733107257),(1544,113811735830687),(1546,1053969320760688806),(1548,16174530590),(1550,72543814313632103021019278),(1551,32989308706842),(1552,63779258589276),(1553,1040455773166624934),(1554,1085494517682487497),(1556,1121523865061097589),(1557,106394622693045905440645152),(1558,123706803478673),(1559,1080977166776803345),(1561,3652689537967054733318),(1562,1044962121573064870),(1563,15101018170),(1564,123707340349593),(1566,481935193277063238),(1568,1630431714076123171),(1569,103366643761303),(1570,1053968768856514614),(1573,120410080772283),(1578,1117019163975868586),(1579,1053962723153895594),(1581,123154967150625),(1583,13355929156955920621615),(1584,981871586695684126),(1587,1058466322915647630),(1589,508960090113040416),(1590,7896134288640320413774),(1591,8634085150470546735193),(1593,70730646931632093518160014),(1594,123159396450397),(1595,53332421509149),(1596,7600878300365559554063),(1597,16443482301),(1601,1612347497450889254),(1604,7600761199081552543776),(1606,69823362217046124644319377),(1607,103916131229846),(1608,826978101976098343806891646990),(1610,127005942538409),(1611,8707921672960638042284),(1612,1080987069696835665),(1613,101167352160422),(1614,1080993118353195178),(1615,136351522848936),(1616,8634112141279569002526),(1618,1085496714558021798),(1619,596757828733772546724802691217),(1621,124806650757288),(1622,8597025012095827361942),(1624,247606446115881703097323814922),(1626,12765556771658379026443),(1628,1711429987989159965),(1630,409860003831472150),(1631,136899801645086),(1634,103366643867818),(1635,11806997156854105505824),(1636,1080993118353236138),(1637,14698561611),(1638,118209849516210),(1639,1040432681274720431),(1641,8486430102296889712670),(1642,8523364137141049614495),(1643,8375664084311025746090),(1646,96768432914478),(1648,8486430115490425069607),(1650,8265123242997524987979),(1654,7896044219949998620695),(1656,72543814246066556087255072),(1658,1080977165501472815),(1659,1117019163639275559),(1660,103366957998188231465033759),(1661,11437373169657520111647),(1664,1441214007192444960),(1665,8634058060696819982379),(1667,777516413555760094553382961196),(1668,12550840477),(1669,8265069173412978876431),(1672,1008926173902381086),(1673,14497276083),(1674,747805852612901954708832616486),(1678,96218006151313),(1680,108807456308920429287432232),(1682,1080993118353318063),(1683,108816532138533191453835302),(1685,4026990640),(1687,74962256293718159898493070),(1689,7870322672225898957079418149060642),(1691,136350113407004),(1692,1121524415823536303),(1693,1012669108237898796818969673760),(1695,129206173704365),(1696,7464206541237453734074509424951330),(1697,7895909108658951815200),(1698,1085494518957334697),(1701,556754126773664642900418956103700458078242),(1703,13651072556336153288754),(1704,121502545149984),(1706,16644841584),(1707,127005942538286),(1710,123323641973908741550309414),(1711,59485224696296469153607600217912557602),(1712,103916131229862),(1715,65289705903524282327285908),(1716,136354072371293),(1717,127558851551271),(1718,11806956639300933353504),(1719,102816418250908),(1721,118209849516213),(1724,1711431636585504828),(1725,12986944727088460570656),(1726,117269494108169190139822114),(1729,136349911621725),(1730,4169428079254035374094),(1731,67707889390457443955507230),(1734,1058442131310518414),(1735,842269349196734606),(1736,136351656902713),(1737,65889777844154731103076358),(1740,130872972157180921396854798),(1741,824254950418817166),(1745,101712409255968),(1747,136349105922095),(1748,11807033179050565034016),(1751,8855419025868774957083),(1752,2176968032515577339926),(1757,8043744286519219970071),(1759,11806997156850347401248),(1763,1657386792527724591),(1764,123155772473377),(1768,1080992567254687822),(1770,13651032017342168522807),(1771,13651612981694099316791),(1773,1053962166686457949),(1775,936862535504150543),(1776,247614305056154502556540813318),(1779,1117021362930966571),(1781,7600896314764337471503),(1783,17044175241230),(1787,1080962878159519856),(1789,7248511035),(1794,927827291655610446),(1795,1080949679992873053),(1797,123313975794438577060413468),(1799,62126366646289),(1806,34155733468823776454246414),(1807,1116992773347049504),(1811,7896044216647773003834),(1812,16617317566374991582866161297560715270),(1815,118210050850999),(1816,343),(1818,120411020517559),(1819,100949475365906288218857486),(1820,1360149213027319846),(1822,100615985537169),(1823,1035946124346056878),(1824,16644964449),(1825,10671562897),(1826,116010759012502),(1829,6789108968389319205000),(1831,6936682920978861400204),(1832,129205167120559),(1833,128657558978711),(1835,1035914782559707169),(1836,100615985537177),(1838,24830951459),(1839,8671005645374336917646),(1840,1085468127255675049),(1841,1121496924475957398),(1842,1058470169796796589),(1844,12282224673),(1845,13355924651156800397354),(1846,409860003831472142),(1847,1085481322938507406),(1849,50583642497050),(1850,1558295504688332826),(1851,136355146162275),(1852,50033685356566),(1854,936862535234707471),(1856,3579078225698459222047),(1859,1116978475602010139),(1860,1558296054712688666),(1862,96722330548270654896406560),(1863,371),(1865,62129386946608),(1866,11843201539279130247199),(1867,102266795655222),(1870,62126165450784),(1871,63777782030386),(1872,199018785882147),(1874,62129588371516),(1875,69823436008529866393845783),(1876,1022603762376443580140264611857),(1877,103371201177208931308200006),(1878,1585320401255989280),(1881,123709756252235),(1883,12987016787981905428497),(1884,12987016787981637378080),(1886,486447589735653418),(1887,53332421509152),(1890,856725237389638850564774412314),(1892,13651113085981738590247),(1894,53331682918429),(1895,463919145969901590),(1896,62126366654481),(1901,114905475383328),(1904,1008885487811043375),(1905,106393515591103980252037152),(1906,1008908581313396769),(1907,1558361475721682970),(1908,8043600154838469697559),(1909,1040455770481967273),(1912,72544183262030423676157994),(1913,8265132240304597991457),(1914,136354475409441),(1915,1080950781651591198),(1918,1116981228944457744),(1919,8265123216607433457694),(1920,62126433763345),(1921,8855364983772758269967),(1922,10552181678238582693913),(1924,12483526717),(1925,981897974974750798),(1927,8117490733720645378193),(1929,262473514573408822846990909450),(1930,1040432681274695833),(1931,644071375254183978),(1934,8855274878243026100282),(1935,1080959577744703520),(1940,3800385095994014294027),(1941,1008908581581832225),(1943,1612345298024603689),(1945,11807033183451094679607),(1947,1053968769124950074),(1948,8486434619096563007647),(1949,72543814282106354799935546),(1950,96217938993297),(1951,14905446625006609326090),(1953,12765556774406822780959),(1957,109416642166248092570746954),(1960,136350046289953),(1961,1080987066475348001),(1962,8855446063958139985952),(1963,129207314800791),(1965,487302960712060675306353483506986502111266),(1967,508960090381312032),(1968,1117012564824776731),(1969,8265105228602035347534),(1970,1121519466343170129),(1971,130872971697813208642543630),(1972,136354476015709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518385 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c4168301183d 0x3afc41b441980f6 0x122c37a8ee6887b 0x14d404f81310e02) (w 0x13a407a8c1f0ace 0xc7a07ac0e91d02 0x92c12380a90572 0x307c1d789d31642)) (q (w 0xc0407a87f11042 0x3d218fc43d0486 0x10f418f885d0602 0x100409f81390832) (w 0x3c7441940f580ee 0xdd45a28a948273 0x4fe360824906da 0xa0a124c2bb0911))) (q (q (w 0xb1c6b9428380a6 0x100609c8ebe863f 0x1004244c0e90b4d 0xd4409b8260896b) (w 0x30f44bf86430a52 0x4e4420890511c6 0x20ec3f5883f1066 0x12d603b84b486a3)) (q (w 0x24340be85d90fcd 0x13940128009076a 0x3d0c65e8e6d16e2 0x167c20080e916c6) (w 0x397448286fb0dda 0xed6220875d0e7a 0x1764351834b0fcd 0x94004817d0416)))) (q (q (q (w 0x32f47368b7109ca 0xd440748b631e86 0x1cf44388e5d076a 0x24143ae86ed0df6) (w 0x3d425a85670882 0xaa40bd402580ee 0x204c24f83c106da 0x92c12386f301ca)) (q (w 0x2b2c369813f05ce 0x21fc3f88301159a 0x1b74471897f08aa 0x167c168859f120a) (w 0x31c39787010d66 0x5ee3f889050dba 0x2b4c56585851769 0x1b8a1a8c30111ee))) (q (q (w 0x22121dac567092e 0x1acc249817b06a2 0x217444380c711c6 0x9441b8883102e) (w 0x9603b800501ea 0x1c2c47d8b2f0235 0x60a0bdc701132a 0xb9a1e0cd8d1b36)) (q (w 0x197c41c84018602 0x4e421e4025804a 0x3974714881c896b 0x2b473a847d092a) (w 0x242b388710882 0x32f473680e90912 0x1cf431284b50946 0x434482875d0df6))))) (q (q (q (q (w 0x167c01280f5000a 0x1b342d3856688fb 0x241437d864301d2 0x174c2c3832e8913) (w 0x2dcc04f8dbb015a 0x28c2a5849308aa 0x238c4bf826b13a6 0x217441088870946)) (q (w 0x220c3f8887f102e 0x1c8c03b84b50912 0x1d7454287130e7a 0x11f623e802501ea) (w 0x13420582e11595 0x19bc65e8e6d0d66 0x21f432f8823018e 0x20e43f9888b10be))) (q (q (w 0x2042012c02508fa 0x186a170c8430896 0xb8401e8deb12f2 0x9403b8833021a) (w 0x11f64a4861a85c3 0xb8447185911c4e 0xb8603b8139000a 0x186a244c2411615)) (q (w 0xde42c144a39a72 0x94286804689cb 0x31c359807705c2 0x13cc30083bc85c3) (w 0x101c08a82e68a6b 0x1c4c46488970602 0x17642a2461d8eba 0x1c4c53483b48a8b)))) (q (q (q (w 0x1d7422a87010dba 0x25fc47180c7120a 0x131441f88430272 0x941708a68876b) (w 0x1b7464886668cc3 0x22a430e866d920a 0xc1444f85448c3b 0x199c08c866d0156)) (q (w 0x19b6482864310c6 0xc0436983b30a89 0x19b4029804d02fa 0x1874063874b0e02) (w 0x159c3ae87131192 0x9403b83b50cc2 0x29a4012405385c2 0x161c2068376876b))) (q (q (w 0xcdc00a85d90696 0x383c7af824b09ee 0x11a41828649159a 0x199c08c80ab014a) (w 0x1fb4419886110ca 0x21a448286430eba 0x5441018d4a802b 0x91c07281150bda)) (q (w 0x2b347078f5f05ce 0x218410b80150602 0x219406387010fda 0x191448286ed1066) (w 0x159c03b88690cde 0x561708053076a 0x5430d85e300fd 0x20cc3f6807710d2)))))) (q (q (q (q (q (w 0x224a00ac05310c2 0x31c35986250a1a 0x14e00a8839000a 0x54656684c70fdd) (w 0xf7a170c0530769 0x6141c6856f0bb6 0xadc439873709c2 0x18944498acd1596)) (q (w 0x1c4c1708567069a 0x1acc482875d0dba 0x94029888f018e 0x5442f8839000a) (w 0x14e26a8a98802b 0x5f46f083fb0c15 0x125c382804d0f06 0x2b45e786c90506))) (q (q (w 0x20cc40c86d5069a 0x43441d87eb107e 0x1bb432180c70e02 0x226c3a042e1920a) (w 0xc041d9840685cf 0xd2e063874b015a 0x2ac182842b02f9 0x1b5436984070bb2)) (q (w 0x23241a58829104a 0x190c0638701021a 0xdde3ae8713120a 0x31c39781fd1181) (w 0x934754842483fb 0xebc212889e876b 0xc1408c43df818e 0x2414321828305b2)))) (q (q (q (w 0x8dc2d784e085b3 0x2044243803d1522 0x20b4182c44b0aa2 0xa1fdc81d0262) (w 0x171c55d837509e6 0xc8c0bd82db131e 0x11bc02b84890482 0x10c429c40038602)) (q (w 0x136c546801d0cb2 0x2044245803d016e 0x2c3c40f810d0896 0xc30d83fb003b) (w 0x20b448e83b50eda 0x207440c87e90262 0x542b28077004a 0xc1430d4003800a))) (q (q (w 0x33c442185910926 0x15cc5708db082f7 0xb6e2458487013e 0x158429983a709bd) (w 0x17f421c82db0926 0x1c0413585f70bf6 0x15243ae873d018e 0x5ec41942db8aa2)) (q (w 0x7430d417b85b6 0x210c2c8876f0926 0x9403b817b19e2 0x7600180050162) (w 0x2c63e286590715 0x2c3c05882431131 0x1ea2058c0df0b3e 0x1ecc15d82b903e2))))) (q (q (q (q (w 0xf7c1808acb1486 0x31c35987fb113e 0x190c141866f0c8a 0xb9a16dc26b120a) (w 0x31c359843506a2 0x1fe2182c2430806 0x5c60b6817110de 0x31ac0b884930609)) (q (w 0x159400e80b105b6 0x9403b800302f6 0xef41a8401d800a 0x13cc3ca82b90966) (w 0x22647af8acd1596 0x20cc3f6886904ba 0x31c359801d10c2 0xe00280770006))) (q (q (w 0x247420386d30519 0x209440c87e917da 0x1b740638701103a 0x2dd4029401d920a) (w 0x14e05687eb1086 0x14c341816b0695 0x17b2029c75d0c7e 0x178c1808f010016)) (q (w 0x20cc3f688690d06 0x2f3c364802100a6 0x1d74321863f003a 0x13140018567120a) (w 0xe03b8015004a 0x20ac24f83690715 0x138c12386f31026 0x4fc0d783510f5e)))) (q (q (q (w 0x3d7c56686d309e6 0x3a5c416891d16ea 0x20643f4813117da 0x1acc262881d104a) (w 0x1b74063872f0e02 0x174a058c46f120a 0x210209fc4550a4e 0xda42c388f70716)) (q (w 0x2aec3d884e3027e 0x4e45ba86d30492 0x1fac41f8cf11086 0x31c38086b31076) (w 0x19da0bdc0b108de 0x307c15d82b903e2 0xebc1808acb1486 0x31c35987fb113e))) (q (q (w 0x9ac48286430506 0x1acc1a8889884bb 0xa366358493018e 0x5ec12e84030486) (w 0x34ec08b417b8162 0x2b3412483528487 0x1fb443488991ebe 0x5ec43288611066)) (q (w 0x31c39786b30162 0x5ee78085ec8163 0x2c67080210602 0x2f3c36487ed10d2) (w 0xb8400e83770d06 0x190c31f80b10ace 0x1dc00189050eba 0xe00a8025000a))))))) (q (q (q (q (q (q (w 0x760d5816b0325 0x64e29b8ead102d 0x12cc7748ad10f35 0x11141af425d8926) (w 0xa9216dc48b091e 0x761358a09003a 0xb8641c874518bd 0x1b3c33389eb11c5)) (q (w 0x3ba44898790860b 0x2cc438384b3007a 0x27c05680a30ace 0x2cc425289608647) (w 0x190c191434b8aca 0xb6a1a9c9050cce 0x21c6b3435f8aa6 0x10745268a8909ae))) (q (q (w 0x4ac32c835d0702 0x22421bbcf570752 0x10e426f4095812a 0xe342fd8a530703) (w 0x1fbc55282df05ba 0x1ea21c5c829188a 0x17dc19782850b12 0x1d7439e871305ca)) (q (w 0xb9604f866f0c8a 0x294c22184f70a75 0x1aac16e8453050e 0x152c3f7802f0bf6) (w 0x1cf431f874b04d6 0x39454287230eba 0x2b14074887f0fe2 0xbe063872f0b7e)))) (q (q (q (w 0x280216ec5a71105 0xb94249825d1ed2 0x7cc0ec85f70ab6 0x307c13582010a96) (w 0x28c054875d0e7a 0x3adc02d41d99532 0x5f432683371576 0xe345a6405b8292)) (q (w 0x10e427183d08403 0xb960da854484bb 0x320c75b836f08d5 0x17b40be849b1786) (w 0x20ec2628a05030a 0x1c4c06387010fd6 0x3cdc12f82170eba 0x21043338203007a))) (q (q (w 0xd52197c3d5107e 0xd5605680a90d96 0x7c41d7c1571e7d 0x4543278969004e) (w 0xa451243b58152 0x3542026c04d0232 0x138c4bf43d18926 0xf7e54483f91676)) (q (w 0x210a1fdc4411539 0x101e41b876f1742 0x1f5c3b48ba10fc5 0xd341c18abe8857) (w 0x125c24a84031576 0x10d64a18d868863 0x2082221c44b1795 0x307426e44459d7e))))) (q (q (q (q (w 0x22aa234c3a900c6 0xd2a235c4931662 0x13ec4704489895e 0x1ec42078ecc893f) (w 0x3d8a252c8430ede 0x1cd2257cc891196 0x1cf42fd84391996 0x13ec5cc44d58eba)) (q (w 0x11ac5eb44d78f8e 0x137e2de85b888d7 0x186a0f1c1e30c35 0x85c03441e783ce) (w 0x19610b806480d3 0x186a118c2310c35 0x85c0f44235846a 0x8de11b861a83d3))) (q (q (w 0x186a0cec19d0c35 0x8b430d405d80ba 0x1ae10b806a845b 0x186a031c0630c35) (w 0x66430d422b8456 0x95612a861a8333 0x186a128c2510c35 0x28f430d42298452)) (q (w 0x14e6463861a8a4f 0x2e1229dca3f0c35 0x85c3a14553842e 0x16e64ce861a8b23) (w 0x186a2edc9870c35 0x2fd430d45e397d2 0x187610b8a7a8c17 0x27ba0cfc217033d)))) (q (q (q (w 0x302430d4649842e 0x1986601861a8c9b 0x186a336cc010c35 0x304430d46779312) (w 0x1a9e4d3861a8d2f 0x186a357c9210c35 0x24b430d46b593b6 0x1b0e66a861a8d83)) (q (w 0x186a367ccd70c35 0x85c64b46d59a8a 0x1b8e6cd861a8dbf 0x38fa379cd8f0c35) (w 0x85c5e046f5842e 0x1d0e730861a8e73 0x186a3c1c21714bd 0x85c0d0478b9ca2))) (q (q (w 0x1e4e40f861a8343 0x186a3a3c2170e8d 0x347430d479f92ce 0x1ed65f7861a8f5b) (w 0x186a3dbce650c35 0x323430d47b992e6 0xa9e153861a8fcf 0x186a287c2170a1d)) (q (w 0x2ff430d420d841a 0x207e667861a9023 0x186a425c8b70c35 0x1cc30d486f9572) (w 0x22ce78a861a80e7 0x186a45bc2171e3d 0x3bac30d48bf91e2 0x231e79c861a9187)))))) (q (q (q (q (q (w 0x186a465cb550c35 0x2fec30d48db9e7a 0x2396692861a91c3 0x186a478c9190c35) (w 0x84430d48f7985a 0xbbe177861a8423 0x186a485cc550c35 0x4cc30d42ab8556)) (q (w 0x14fe29f861a8267 0x186a489cca50c35 0x34bc30d491994ba 0x94e129861a9243) (w 0x186a496cca70c35 0x3e430d42b38566 0xcee19d861a81f3 0x186a10ac2150c35))) (q (q (w 0x397c30d494592b6 0x85e10b87d09293 0x186a12bc2570c35 0x170430d46418c82) (w 0x1f464a3861a8b83 0x186a498c9310c35 0x7b430d41bd837a 0x237646e861a83db)) (q (w 0x186a426c84d0c35 0xcbc30d47738ee6 0x11a6234861a865f 0x186a1e0c3c10c35) (w 0x22f430d485990b2 0x96612c861a917b 0x186a030c0610c35 0x5c2b343318662)))) (q (q (q (w 0x1ce40cb88ea8c37 0xea420e8658832f 0x23cc1714197832e 0x23ae00287e4883b) (w 0x1a2a4a3c14f01a5 0x256e095814b12f6 0x22624afc12b01a5 0x258645888a30b3e)) (q (w 0x1efa4b2c05f0f7d 0x21ac71b8967807a 0x3bd40a287c712ca 0x1b7479989610c36) (w 0x31c48283010d66 0x211444a88b11156 0x3c5c090496191d6 0x25ea16fc41105be))) (q (q (w 0x1eb434e44118256 0x25ce09584118822 0x211444a895b133d 0x34841f1497991d6) (w 0x124008886b0ade 0x1ecc10d809f1866 0x349c1358a43054a 0xae411d86690e36)) (q (w 0x2c845668da90576 0x1acc18088a30ffa 0x19bc32286a1018e 0x1d7438989050dba) (w 0x2bc11e82de8437 0xa8c695829f013e 0x25a216fc66f0d42 0xb7c190866992ce))))) (q (q (q (q (w 0x186c77a81450f8e 0x1acc799821b0256 0xc044bc8cf7018e 0x211444a88a31156) (w 0xa5447589610bae 0xb7e0c282368437 0x1b1c70f80b30d5d 0x1c6e18088b1052a)) (q (w 0x258612688f70f09 0x2584492897b1415 0x1acc458871b0256 0x2bc4b6471b818e) (w 0x74c30d8d3304c2 0x33dc71c8b1b1342 0x1a3435083010e36 0xa54063866f0d66))) (q (q (w 0x143f288450436 0x18a445888a30ffa 0x3427341d38436 0x20dc24b84410e0a) (w 0x8401e88f90a0e 0x210c3648bcf015a 0x1fac41d87cf1072 0x19bc47d80c70e02)) (q (w 0x1e4210dc56707aa 0xa8c04f80a710de 0x93411a876f030a 0x19bc3508b790472) (w 0x23fc0118a2e89cf 0x1c6e3f5883f12d2 0x15562ad85550bed 0x240b681f3075d)))) (q (q (q (w 0x23fc47a82a30046 0x36a004c18d12d2 0x244d043af8122 0x1743b740098482) (w 0x139e5bc84e7049a 0x2f7412482b90e35 0x20ec42182070482 0x19bc34680c70d66)) (q (w 0xafc22683bc8ab7 0x23b42f184a7087a 0x2de419683070ede 0x1c6e41d87eb11be) (w 0x23e421e840f0bd9 0x199c54c803d0042 0x20fc3f5829b0322 0x1614614486f87aa))) (q (q (w 0xd1421c856f0c7a 0xa9404f848f0916 0x1d74389866f0d42 0x2b4422685d28c7b) (w 0x103420485e3057e 0x23e421e8407106e 0x18f414c8667007a 0xaf43c884b310de)) (q (w 0x86c237871b056e 0x20e441d87cf0006 0x20fc0e989051276 0xcc3b7421b9086) (w 0x2de43d88567049a 0x31c3598aa309ce 0x12940aa80d28533 0x53c3d842bf928e)))))))) (q (q (q (q (q (q (q (w 0xafc4198b7512f6 0x86c14c82bd0f22 0x1d0210dc8391086 0x1d7439e82bf8aaa) (w 0x1296135859f089b 0x10643f1421b8436 0xa5439c863d9636 0x1c6e2cf855b0a9e)) (q (w 0xc3a0cb1b0fc5 0x156c7aa871b10df 0x12238dc59f0436 0xa9445b87a5013e) (w 0x2c6c4f383010742 0x167c2ad826b052a 0x3ba024c66f0d42 0x172c6fd849f09d2))) (q (q (w 0x8ec11e82b90ca2 0x34cc3698f29183e 0x21a41808acd1596 0x2c6c3fd88a913ce) (w 0x155438d810d0092 0x1c043a5868d0e7a 0x19bc3ae826b0d66 0x86c7aa855b018e)) (q (w 0x137a024c59f052a 0x290c54e8dfb0396 0x185c07487d91a22 0x9ac30d85250882) (w 0x37ec2718ef28437 0x16cc2ce85bd0426 0x20141358a430396 0x1dba24fc0490a9e)))) (q (q (q (w 0x3cac0a6855b8b82 0x2cc34e46179072 0x104424f46518246 0x1dba208c0490256) (w 0x210c0a682410cd2 0x20e441f8ee51e56 0x19a624f84110092 0xaec15c818b0f51)) (q (w 0x7341ce86bd054a 0xc0452187b302da 0x127c334826b0aaa 0x1d7435086450e7a) (w 0x189c02484110cde 0x9ac226404983a6 0x2bc3d982608823 0x1f62226cd33054a))) (q (q (w 0x96012849f886a 0x293426e803d04b9 0x221a12ec3a911f2 0x37ea334cb1b1756) (w 0x39c78945cb8b96 0x9ac15f471b953a 0x237e24b839e857f 0x126024862503a5)) (q (w 0x2bc07780070ca9 0x191435e8af90f66 0x2bc2b340078cde 0x12400f87e483a7) (w 0x211414a89b48cab 0x140c5b448ed8b3e 0x5ac150415382a6 0x23d417e82fb0352))))) (q (q (q (q (w 0x19bc3508b2116f2 0x9ac3ae873d0aaa 0xa861bb8b3a8353 0x195409587ad1de9) (w 0x4c27a42fd91da 0xe7421782a50e0a 0x11046ea854d0e1e 0x167c0a987fd1112)) (q (w 0x19bc350861b0aca 0xdde135875d0e7a 0x1241bb88f70285 0x211417e865511da) (w 0x1af20a1c9790c52 0x249217ec26b073a 0x1aec3508645154e 0x62c0ab43778602))) (q (q (w 0x7341ce8175054a 0x1a8432282e30f66 0x19bc18e82bb0572 0x1ff4451826b05fa) (w 0x7c3f288ed108a 0x18a41cec1430092 0x3d842e6835e89eb 0x23ca05dc0330176)) (q (w 0x1c4405d854d03a6 0x72c10c863b054a 0x3ccc11d823d0572 0x2d245658a430f0a) (w 0x22544c585e70602 0x1cf42aa87e50ffa 0x1d7435986a10c8a 0x211413580c70cde)))) (q (q (q (w 0x7c2b2859f052a 0x13d41ce81430092 0x2bc0c582a48177 0x8660e687a883a7) (w 0x290c15d82b90f66 0x1f943fe82fd0602 0x191439e81d30aaa 0x186c337875d0d42)) (q (w 0x12400f884504d6 0x19ba00fc0bb0286 0xf424440bb86ee 0x12414a80f506a6) (w 0x168c58640f5803e 0x50e3ae873d0bee 0x1acc3808abb1d19 0xc5414980c7056e))) (q (q (w 0x30447e812d08da 0x22405b8083008e 0x15841a182db0c06 0x20e57d8017161e) (w 0x1f3c41c80531065 0x1cf42cf82bf00a7 0x2f342ec40b78eba 0x20cc09c81fd0da6)) (q (w 0x20ec421883919e2 0x4b606387010fd6 0x2bec2b2859f0822 0x18943c9818304f2) (w 0xa4e00f85670092 0xa4c4b981f71009 0x1e4c0c180830396 0x189464e85d50dbe)))))) (q (q (q (q (q (w 0x2c7414a8049003e 0x9ac4eb85fa8107 0x1f3a0fbc75d0e7a 0x121a149c8390006) (w 0x17f421c86110ae6 0x28242fb85fb056e 0x19bc350854904d6 0xa4a15fc75d0e7a)) (q (w 0x5c04182bf0d8a 0x158416d809f122a 0x97215fc049003e 0x97641c87cf100a) (w 0x3d5c12e853f08d1 0x14a16dc3a903ee 0x16bc0fb4053900a 0xb7c15241f78a92))) (q (q (w 0x22d45128477007a 0x4c1f242df8412 0x307c3d98111003a 0x1f641808683015a) (w 0x7dc2db838d05be 0x9ac2fd80b70a02 0x1314024856500a6 0x1b7433786450d42)) (q (w 0xb6c3ae873d120a 0xae427340138a92 0x1242b28843025a 0xb6c00989730822) (w 0x16da009c5490b3e 0x3d5205bc3a903d2 0x171c6f0412d90de 0x13c1a38dc70f92)))) (q (q (q (w 0x289445a840300ae 0x24c1bb42db8412 0x4b428082db0fe6 0x17ec2aa85b7071a) (w 0x14c13581f703a6 0x31c3978549098a 0x1b7433786450d42 0x14e3ae873d120a)) (q (w 0x390c0fe803d18b5 0x20cc09c8241144a 0x1fac42188391e76 0x21a216dc9050dba) (w 0x8f447942df9636 0x1acc3008b491486 0x19bc35081d3018e 0x1d7439e826b0bee))) (q (q (w 0xae415d841c862b 0x19bc32282fd063a 0xc54135875d0e7a 0xe3416d826b03a6) (w 0x2dc02981e90b6e 0x159433786a10026 0x159c02480830a92 0x14e15088ee8027)) (q (w 0x2de2ea82bf0025 0x2da0f4c8050525 0x4a05bc01f0c4a 0x2dc1d384dd0ac6) (w 0x1d343d842bf8092 0x210c41c883316ea 0xafc009801703ee 0xe9c19c80830b6e))))) (q (q (q (q (w 0x189405b83c7016e 0xfec41b4013803e 0x34c10d40839072 0x257c29240b78256) (w 0x1cf425280b71bae 0x129c21b40b78eba 0x16542b983ef07ee 0x22040a185fd0c22)) (q (w 0x16c43c885490dd2 0x20c220838d15ae 0x1bb405b8839106e 0x159c2ea8013120a) (w 0x2de00f8049122a 0x20e20a1c6171009 0xafe25281f7896a 0x7a216dc0b70026))) (q (q (w 0x375c29242fd8c2e 0x21f210dc61b0436 0x186c57b8dd712b6 0x4c3ae873d0436) (w 0x2dc16d82fd0baa 0x46c02082ec816f 0x5d43e783230a32 0xc9c784830b128e)) (q (w 0xaec35d88fb0f22 0x93438582b9057a 0x13a4203840f0982 0x210c41c88370ede) (w 0x12414a87eb1076 0x1c843ec42db803e 0x178c25282da862b 0x3722191c013016e)))) (q (q (q (w 0xc8c0d6869d128e 0x86a191c0b70bc6 0x148a10dc75d0e7a 0xd4e43e895d0b82) (w 0xd4c6eb855f1485 0x9ac30d875d0e7a 0xafc17e821b073b 0x2de00980b70646)) (q (w 0x20dc3e780f511b1 0x3d60248565052a 0xf5407a82950c79 0x1dbc4fc87be81eb) (w 0xaf4784840f0f22 0x20dc74e8bdd1d7e 0xafe08683d51086 0x1cf42aa8899110d))) (q (q (w 0x3fa191c26b0eba 0x3d5407a82bf1636 0xafe10d880481eb 0xfdc04f83450e09) (w 0x27e4041838d0242 0x20e441b814d0882 0x43430d812b07aa 0x1ecc0b682188243)) (q (w 0xc7415c82bb05c6 0x1cf40e985550176 0x19bc3ae86a10c8a 0x48410cc26b0c36) (w 0x172a07ac0f5057e 0x1fec0e6823d0572 0x290c566837709d2 0xb7c1918b1b1af6))))))) (q (q (q (q (q (q (w 0x167c7aa81f704d6 0x3d406387010cde 0x34540c3858a8243 0x17640df86810e3a) (w 0x3a4c1c785c9092e 0x13a457286db0a62 0x20cc09c80830482 0x8644218839106e)) (q (w 0x48400b861b10e2 0x1c04397868d0e7a 0x3d4063866f0eba 0x1242b2859f016e) (w 0x4e00f86250026 0x159c2718dfb04b9 0x16f448a87b909ba 0xea42db85d11a7e))) (q (q (w 0x4c0f1801f0092 0x245446c87ce816f 0xb6c12885e30f72 0x1242b28295106e) (w 0x4c0f183d5003e 0x3b2205bc4a5016e 0x19ec6a08d150c2a 0x18d4397868d0e7a)) (q (w 0xaec063866f0eba 0x3a741208bdd0572 0x167c3f5883b1086 0x11a090c0490aca) (w 0x152409081879636 0x7bc05b80f50e72 0x2de00f86250026 0x1ec4120824d0ab5)))) (q (q (q (w 0x4e45ba829303fa 0x1fac42188391066 0x82c1b68a948243 0x390c3d241f78dae) (w 0xc1d088b70e82 0x48418084a51636 0x94602480b70aca 0x94444588991125)) (q (w 0x1242b2859f0242 0x2de00f8625016e 0x4f415889f90b85 0xf5441c8f2b029a) (w 0x9464b980528243 0x6b44778e8f032d 0x65c7ab8ad4832f 0x2dc128812104d6))) (q (q (w 0x390c3b740498092 0x20e44028ee5029a 0xae415d8b8e8243 0x290c57c8007004e) (w 0x25cc3e487db0602 0x514262861b0b3e 0x5b43d44197827a 0x74c3d9855505c6)) (q (w 0x1cf418e82b90576 0x1d7405d86a10c8a 0x9ac30d81970cde 0x2bcc0d58d7c8177) (w 0x7743ec867b0d06 0x9ac30d859f12e6 0x26820cbc88b0fe6 0x1a8432281970126))))) (q (q (q (q (w 0x19bc57c80270d66 0x217c1808a43018e 0x2ec3f9888b1126 0x4c0f7812104d6) (w 0x7c3128049016e 0x23742538cdc8093 0x4c4af81e3035a 0x189407a4093816e)) (q (w 0x24e024801f0126 0x18842668dd709bd 0x1cf418084e90882 0x1d741a9874b0df6) (w 0x2ee30d80c7120a 0x1cf41d58dd70b75 0x2ec43e875d073a 0x4c0f182fd0436))) (q (q (w 0x24c02480b70c36 0x3a2407685d88027 0x13a4298838f072e 0x20cc09c8083028a) (w 0x8644388839106e 0x43438086fb0e7a 0xafc06389050eba 0x2dc30d80170026)) (q (w 0x7c31280930092 0x1b22009c01f0c4e 0x20e43e780ad065e 0x4c33788fb1086) (w 0x129c305401f8ace 0x27040e5876f0093 0x210442188390fde 0x31c3978295107e)))) (q (q (q (w 0x12cc22140838026 0x1e84121879a8127 0x16fc1d08acd1bf6 0x1cbc35982e70492) (w 0x1cf41358555018e 0x33c04981710eba 0x20e47580130106 0x744501401f803e)) (q (w 0x18bc1e9801d071a 0x1a0c01e80e50016 0x23ec0568bcf0d92 0x2a14391866f0d42) (w 0x1cf413585550ace 0x2b1418b40938eba 0x3d7c30086ab016f 0x1f644dd8ca10d6e))) (q (q (w 0x152c35540bb8fbe 0x1b24072801d07a6 0x1a8447d80ad179e 0x155454287230cde) (w 0x33e3ae873d04d6 0x1acc0b882490176 0x2a1439180c70e5e 0x1d7439e826b0aaa)) (q (w 0x12a406740bb85ce 0x1fec3f18acd1486 0x31c35982e70176 0x2ee135866f0d42) (w 0xa940c881bd0fbd 0x7c13580bb015e 0x19bc35080830ace 0x1144705401f8026)))))) (q (q (q (q (q (w 0x37ec16c85fb0722 0x224c42f89bd1e96 0x2c406f87f30e8a 0x13145428723052a) (w 0x1d7439e826b0aaa 0x161c09f40838026 0x3d7c63582490da6 0x1f8c3e487d315b6)) (q (w 0x11bc04187df0fb2 0x31c39787010d66 0x1cf4135855511d6 0x20e00981e90eba) (w 0x1fcc44989d310bd 0x9ac2aa8003015a 0xa32058c75d0e7a 0x1f643f187d31286))) (q (q (w 0xb9c04185670162 0x7c0f4826b0aaa 0x23ac009875d0e7a 0x2a94253864a803f) (w 0x210c41c8407087a 0x31c3808f371082 0x7c0098a850e46 0xa5401781d88107)) (q (w 0xb72017c01302e2 0xbe01780b191ae 0x24a05dca3510f9 0x5c412480bb005e) (w 0x1acc14a82e70832 0x4c3378645018e 0xbe041826b003e 0xbc3ec89390fc5)))) (q (q (q (w 0x7c012801f0106 0xa1c072842e803f 0x1a84056868302d6 0x96135861b0cde) (w 0xc041b98321000d 0x180401287e30f92 0x375454287230d56 0x1cf42a585550bee)) (q (w 0x3cc30d826b0eba 0x1484495814311de 0x182a00fc013003e 0x1fbc3b781cb00ba) (w 0x210442188391382 0x31c3978295107e 0x241a012c01f0026 0x18c33b890f013e))) (q (q (w 0xe341c0402f8026 0x4c08f40838bf6 0x3d7c30080b68127 0x152c2fb86ab0b7e) (w 0x155454287230e5e 0x9243ae873d04d6 0x1c7a05bc0c70d66 0xae45d980bb848e)) (q (w 0x6a43518865084a 0x31c3978171016e 0xdc402140b785ce 0x29fc12782610c0e) (w 0xaec31a863b08a6 0x17ec2fb878d0572 0x152c56580a10da6 0x1fec4548acd10d2))))) (q (q (q (q (w 0x31c38086b3016e 0x2a1439189050dba 0xb9c3ae873d0aaa 0x7c33786a1005e) (w 0xbe012801304d6 0x26f47a580831bf5 0x1d7439e802f0e8a 0x9ac0098a850e46)) (q (w 0x7b44634043804a 0x7c009829500c6 0xb9c01789548107 0x1c8c01280430106) (w 0x286a012c013150a 0x326428d402f8256 0x216c56c803d00ba 0x1d7439e89050dba))) (q (q (w 0x34c017826b002e 0x7c012812b0286 0xc1c658401f8026 0xbe07b88a8804b) (w 0x2562021c6270009 0x3b443bf40838602 0x191419a8c1e8143 0x2de13580130cde)) (q (w 0x7c049c6270125 0xf41f88832803f 0xd141c683dd07f2 0x287c5528b2712de) (w 0x3cdc4208843031a 0x1a34063872f107e 0x1c8c3ae87130cde 0x33e00f8013150a)))) (q (q (q (w 0x7c0098b1b1159 0x9ac49740d3819e 0x634226861a81bf 0x229c06983770602) (w 0x9ac2aa80df0ff2 0x191439e801f019e 0x19bc3ae868d0d42 0x2c00e401f8026)) (q (w 0x2b45e786c901ca 0xd1461e401d8d06 0xd2c7828790819f 0x15443e78293129a) (w 0x4c33788fb003e 0xbfc69b40d39072 0x1b405b8a0b0fca 0x1d9206fc5650352))) (q (q (w 0x303c3d284a714e6 0x2cc44a6834b0926 0x33c24740ed961e 0x3ae421284930636) (w 0x1942067c7010806 0x2b4a07ac05d0256 0x1c142f88c210c6e 0x17b4005800d054a)) (q (w 0x1b241828021092e 0x34c2b380ad179e 0x7a44e083d50f96 0x23ec39785511072) (w 0x20ec3f5866f0d42 0x1acc42182491082 0x1f3c0028013018e 0x1f3c0028627003e))))))))) (q (q (q (q (q (q (q (q (w 0x34e1ba83368017 0x274c12387b31345 0x224c42f83730602 0x19bc32280030fe6) (w 0x1d7439e826b0aaa 0x2b6c05d8eb881ef 0x1f243f187d3159a 0x7c2b280f70fb2)) (q (w 0x4c063872f0e02 0x131a05dc2bb0572 0x1f8c5668a43094e 0x3b42b3801d0106) (w 0x1acc2a882950176 0x1a8447d80c70e02 0x4c173826b0cde 0x37c2b281a9057a))) (q (q (w 0x37c313801f0016 0x1e42005c01f0016 0x270415e876f11b6 0x31c39788390532) (w 0x210c00988410016 0x33c077401d986e 0x1743b9877916ea 0x72c0ba8cdd0cae)) (q (w 0x1ecc11c8247049a 0xc045668a43183e 0x19bc32280c702e2 0x1cf41358555021a) (w 0x6a415d82b90eba 0x20e2b280c101fe 0x1dcc1528c910ef1 0x33740c2803d00ba)))) (q (q (q (w 0x8e412681cb0462 0x19bc3508acd1486 0x3fc13589050dba 0x4c00f80830ace) (w 0x37a005c01d0016 0x7c00e800b0c4e 0x50c02187ce8017 0x1c2628934803b)) (q (w 0x18041b9832115e6 0x19bc350861b15a6 0x3cc3ae873d0aaa 0x290c0b6830111de) (w 0x4c04a8f5304d6 0x1f92003c00b003a 0x1c313801f00da 0x1c0498972800f))) (q (q (w 0x5b41dd40078016 0x16fc1858d408017 0x24045ee82b9003b 0x1fac42088430482) (w 0x1cbc359801f0aca 0x7e0098007018e 0x9ac2aa88991159 0x9ac497875d0e7a)) (q (w 0x7e0098007003e 0x53434f89650edd 0x201441c8ee51e56 0x4c0038241003e) (w 0x252021cc371086 0x1c009801f125e 0x1e049804304d6 0xae4185872f1a81))))) (q (q (q (q (w 0x90474e8bdd018e 0x73c11d88fe8027 0x10e18080b6803f 0x19bc47d803f0961) (w 0x2de41838f5a80db 0x1c4c06386b3064a 0xaec6af40838eba 0x211400280428127)) (q (w 0x1f62003c0070c4a 0x24fa021c0051c82 0x10e00380430d2e 0x1f8c3e789390fb1) (w 0x20842748f5e816f 0x1c40c882d1046 0x33e003893e8177 0x37e2a78afb0175))) (q (q (w 0xb1c1388ccd1c4d 0x2b4425383c11526 0x31c3808837080e 0x78c6648cdc81db) (w 0x221a077c31f0306 0xf42538e6d0d12 0x3be2a780ee81ef 0x9e454983bd1dc5)) (q (w 0x2b347af83c109e6 0x3d0c44387f10d12 0x159c438862f071a 0x1c0407680f701de) (w 0x31c05b89990e76 0x153c57d8859150a 0x1002076c0df0086 0x3b441c87d90cbe)))) (q (q (q (w 0x3b62a780df15f6 0x37e076869701bd 0xc041c58f2f0135 0x1fa43e680bb1d2e) (w 0x3114415882d104a 0x206441480c70e96 0x1d7439e8713000e 0x26e06f8a850e46)) (q (w 0x2b347af8f2f0485 0x24fc04d40bb8b7e 0x8e439f409b800e 0x1dbc2538cdd07e6) (w 0x2a944e081cb071a 0x20e479b85bf0fde 0x1cbc4208843107e 0x3b65428723018e))) (q (q (w 0x14e41f98edb0d0d 0x38d424985610746 0x3d7a077c09b0086 0x169a086c8ad1bb6) (w 0x43203dc88700f6 0x1ec058810d82a2 0x223c0a8889080f7 0x3b4077807b1126)) (q (w 0xf44577407b81be 0x27c07b844b1c6a 0xf425386670d0e 0x37c04d80ed00f6) (w 0x138c15b895280f7 0x31c3598f5f1596 0x43444140b1808e 0x3d2c7a180b1110e)))))) (q (q (q (q (q (w 0x241437d862f071a 0x26c0768a850e46 0x2c603d856701be 0x45a077c7bd1599) (w 0x16fc1808f5f0766 0x5c40da80a101de 0x394063874b0e5e 0x28633788fb0232)) (q (w 0x1a1c0508047110d 0x2c401e84a71cda 0x37c076807b0ace 0x26ec05d8a6a80f7) (w 0x1f243ed87d90fc2 0x3b403d87e30fbe 0x31c3ae872f0e26 0x1ee04d869701be))) (q (q (w 0x26e44289c10eed 0x137427186e718cd 0x1aec5a440a18752 0x1db4370824d0e16) (w 0x137427180a1094e 0x286411882d0752 0x3d7c1a8853515a5 0x31c3598301159a)) (q (w 0x20943f480a11056 0x2860988823105a 0x2cc405088d91041 0x1c40c81310f9a) (w 0x1ec2b2804307aa 0x22841638d568143 0x67442c86a7046a 0x33b47228aae8163)))) (q (q (q (w 0x1dbc12689b7013e 0x2eba05dc8430f9e 0x2cc46118c350186 0xcc443640df833a) (w 0x78c1188239136e 0xc5401e819d0306 0x2ec06f8567117a 0x355c15b82cd058e)) (q (w 0x2164058803d094e 0x10c03d80a1033a 0x1544251857c8177 0x2840ce80bb01bf) (w 0x33c050c04300f6 0x1ec05080630162 0x2a4c1e040438086 0x1ee0d68a6f094e))) (q (q (w 0x1ec050c0f5024d 0x1c02182810256 0x2a4c46e818280f7 0xe345a681cb19ba) (w 0x29bc49584a70c5e 0x129c3718017035a 0x1ec04a895f035a 0x1ee00380430502)) (q (w 0x129c1e082c51165 0x4ac05081ad14de 0x2ec03081ac8177 0x243a030c0070502) (w 0x67405d806101ea 0x1c021828100f6 0x1860038b9d0087 0x1a5c47586270085))))) (q (q (q (q (w 0x31cc4df404380c2 0x10c03b87cc80c3 0x1de003893f000e 0x1a5c021862511d5) (w 0xadc4d9404380ee 0x1ee58d882c80ef 0x10c00388190502 0x1f8c58d87ce8177)) (q (w 0x3d52076c00501cb 0x3b2077c0431c82 0x3de02180bb157a 0x2944086c0bf1b31) (w 0x19bc07b803d00be 0x3de02180bb01da 0x3dc4758e690175 0x45e1fc879681ef))) (q (q (w 0x38c63b81f90a65 0xbfc5cf872d09d6 0x1acc482893b0cba 0x33c47540e3818e) (w 0x38e07187c6823f 0x23e4090c0371129 0x49e07b8629023e 0x1e147ab823f1b31)) (q (w 0x47c3378043006e 0x23ac093805f007a 0x1de411f810c8287 0xf402f81430c52) (w 0x47c07b866f024e 0x246a07bc04311d6 0x2af401e805f1b4e 0x436337868d115e)))) (q (q (q (w 0x2112093c2010c5d 0x47c07b810d821a 0x23aa07bc04311d6 0x3dc0a1c2811cd2) (w 0xbec20b40f7800e 0x19bc5ee8e9d0d1a 0x2c6c40c414d8482 0x1c4168043000e)) (q (w 0x29342bc8e4482a3 0xea405f8c2510a2 0x23ac07b80430e72 0xb5401c809682d7) (w 0x334230816914da 0x1fd40cd812317b2 0x117c3d58e4510e6 0xd8459880c5155e))) (q (q (w 0xe60b588eb01ee 0x3d8404bc6fb0e51 0x11ac05c8e5908ba 0x35a422083010606) (w 0x211444487fd112a 0xf540b580390ace 0x3bc475859f0aca 0x10a01cc0f7023e)) (q (w 0x47c4758039021a 0x3be0ea814c8073 0x222c3f988911126 0x25c27f410d800e) (w 0x2fc5b787c71ec2 0xc04458816b1112 0x10c20985671636 0x20bc07b88450072))))))) (q (q (q (q (q (q (w 0x355204bc8eb000e 0x1ff404b8de7029a 0x10c00388451146 0x50c01c80f70aca) (w 0x39a41404039800e 0xe207bc007012f 0x7aa05dc0bb0c4a 0xe3454e8261089e)) (q (w 0x3afc1b883f907e6 0x12c41d87eb15a2 0x1fc1df803d00a2 0x20e441b8241018e) (w 0x1fac41d88430f9e 0x50e021854f0e72 0x10c2a787390cd1 0x153c39c8143016e))) (q (q (w 0x45433541438086 0x20dc03f885700a2 0x20ec42187cf1072 0x5ae02183d50fd6) (w 0x1b6424e83b30bb1 0x233c15881b71e12 0xfcc544803d06ba 0x25c432186b30d1a)) (q (w 0x31c33783f90812 0x28044bf8a85120a 0x138c2b185671eaa 0x10c1d484dd008e) (w 0x223403241718286 0x159c48a8489074a 0x167c01c804302d6 0x1960b881430aca)))) (q (q (q (w 0x1940b886690085 0x189c02180650e82 0x2f641a140658072 0x12dc00c8367114a) (w 0x4ac05a8e4b0122 0xb340d688ef002e 0x2ec029814394de 0x152458640538072)) (q (w 0x16f4309838d0b6a 0x72c0e68d411e86 0x34ac4cc872f04d2 0x31c57c880d1ce6) (w 0x1fcc4498241150a 0x1594021813d0cbe 0x14c29283010882 0xe40a188050c36))) (q (q (w 0x14c20a1c0650176 0x3ac1cf840d092e 0x39cc2ff83b71276 0x144c54e8dfb120a) (w 0x1f6c3f187d918c2 0xf5422083010286 0x1494402861b0b3e 0xe4313806500a6)) (q (w 0x1fbc028814080a7 0x20fc79b807f1e5e 0x1d74389883b1082 0x10c74e8bdd04fe) (w 0x19bc346800b1636 0x14c02180e50086 0x17fc0df4065808e 0x1d6c562840902ea))))) (q (q (q (q (w 0x9fc79784e9039e 0x1fbc2df8b2717ba 0x20fc79b8207106e 0x2c41d88411086) (w 0x1cbc34687130cd2 0x31c337875d1eaa 0x19405b804300a6 0x7613f801c80cb)) (q (w 0xdac05bc11510ad 0x90400e8e9c81cb 0x159442088431ada 0x2c063872f0d66) (w 0x3ae021866f0d1a 0x5320a1c1870085 0x90426589771a06 0x1cbc2b28043000e))) (q (q (w 0x25dc443414d818e 0x4340a1814d113e 0x1a34005856501d6 0x14c03280430cde) (w 0x3bc3f040eb8176 0x1f3c3e487db0fc6 0x1c032856501d6 0xe4313804300a6)) (q (w 0x1fbc10482e080cb 0x201429081d50a96 0x10c0298a850e46 0x1bc14440eb80ca) (w 0x24425b8e4b020a 0x6b40958659016a 0x24ca037ca6f059a 0x2014021852501d2)))) (q (q (q (w 0x3a603280530a42 0x3a403784bb008d 0x1c8c075892b0f96 0x19cc01c8551150a) (w 0x14c29081d50176 0x189c03288050086 0x3ac495406f8072 0x16145b2406580ca)) (q (w 0x1cbc0c280650afa 0x9042a880c7169e 0x14c3f081d50fc6 0x189c03787cf0086) (w 0x14e01c86250072 0x196003807b1031 0x9046cc803d1579 0x10c05f80ff0cde))) (q (q (w 0xe4312805302a2 0x208a01cc05301ee 0xe400387cd0006 0x18ec3408d068007) (w 0x13dc125824703ee 0x3afc4a086a908aa 0x2a14471897f159a 0x1f6418084030c46)) (q (w 0x1f243ed87d30fc6 0x167c01c8293002a 0x35ac1f140438006 0x4b40f44053844a) (w 0x34a021c0390086 0x1f2463587871a76 0x1f8c12584030fb6 0x1adc18087030ec6)))))) (q (q (q (q (q (w 0x1f4c20187e10526 0x10c00a87e30fb2 0x33c001c0030072 0x38f45c08340802b) (w 0x2c845bc8f09049a 0x1c04249828b056e 0x31401c80c711c6 0x390442c859b0087)) (q (w 0x1be00a8003018a 0x8e441987ff129d 0x124c1a282311c3a 0x1b14245849103c6) (w 0x2134722803d0306 0xe4037819d0162 0xc0628e4110b2 0x174491406f802a))) (q (q (w 0xc01c806f1932 0x3964702406f802a 0x2b9c591407b98da 0x3afc76684310f82) (w 0x1c04471897f00f6 0x241436e80c70e5e 0x1745548e048163 0x100c09c8c991ebe)) (q (w 0x389a05dc0030072 0x238c05887d10a1a 0xe406386b30176 0x167c03785670006) (w 0x10a037c0151c82 0x166c491805d1932 0x31401c8e4110b2 0x122a021c0150006)))) (q (q (q (w 0x1b0c36084e50c1e 0xc0628043033a 0x1bc2a88e41002a 0x238c03d897e8087) (w 0x5400180bb0072 0x92c69d407b8086 0x125c0588a65066e 0x23246358abb0706)) (q (w 0x1cbc389807b0806 0x232c063875d0e02 0x1bc2a880430ace 0x3fc00a80030072) (w 0xacc44a80438006 0xc00380431046 0x366401e89228087 0xc00a80c50cde))) (q (q (w 0x20ca00ac0430482 0x1be021803905be 0x17642c486a50585 0x31ac74988e703fa) (w 0x2f7413f83bf0806 0x31c39784cb1d3a 0x2c037807b8482 0x2414337893b0d1a)) (q (w 0x10c00380150ace 0x10c7aa800301fe 0x5601c8a688007 0x25843c28b110f8d) (w 0x23ac422800302a6 0x10c05f86ae8087 0x10e475811f0006 0x2de440d824d0ecd))))) (q (q (q (q (w 0xadc61c898d108a 0x295c357887316de 0x23ac08f8003018a 0x1be01c866f0d76) (w 0x2c4401e85f90f8d 0x21ac3c2824d1b0a 0x211445586af0072 0x27c30f886a8163)) (q (w 0x1bb403785670162 0xe40018043120a 0x189c47580ff11d6 0x19603280438006) (w 0xa037c0ed0085 0x1be03780b18c4e 0xc0ac899100c9 0x2c6c021406580de))) (q (q (w 0x2b34421406f908a 0x10c0328a5100de 0x24a43e740438162 0x1400387cd0fc6) (w 0x1dc6ab40658086 0x194067804316de 0xe00186270006 0xe0018b1b1089)) (q (w 0x1400180ff0fc5 0x390444a40038162 0x1c04b8002800b 0x78c401404391d6) (w 0x2a4c0c184b7097a 0x23bc09580b50122 0x10c42c854f059a 0xc53780070502)))) (q (q (q (w 0x148452588e880cb 0xd3453782cd00ca 0xe430d892b0a02 0x1c00182810086) (w 0x2d40d08e4a80cb 0x29bc16688ef0e6e 0x10c00180070502 0x196021862700ca)) (q (w 0xc02186270359 0x1de104823280df 0x29bc037847d00c9 0x10c00380030502) (w 0xf2c07e807c812f 0xd0c0188e4f041e 0x1ac25b84bd0306 0xe405a80911526))) (q (q (w 0x325404b88ef0256 0x29bc166806f00ca 0x10c00380030502 0xc07b80430c4e) (w 0xc604281028007 0x10e47586250005 0x2b34565823b1025 0x1ae369877480cb)) (q (w 0x33c02180bf0a7d 0x145444a406f8086 0x159c01c80c70e02 0x33c05c80150eb2) (w 0x3bf203ec0cf0242 0x27c091886b080a 0x1c04079853715da 0x2f5c44a84af018e)))))))) (q (q (q (q (q (w 0x33c01c80150ace 0x30ac44a401580fa 0x5406380390e02 0x19200ac04300de) (w 0x1ff443587a70dca 0x24ec72188451146 0xe406386b3120a 0x19410b84d680cb)) (q (w 0xe4482893b112a 0x560218015023e 0x20ba032c0cd05a9 0x1c02e88e1033a) (w 0xd8a037c0430006 0x17ac2198aa10986 0x164c1648ac90b5a 0x60c45f87430b72))) (q (q (w 0x355c05f884d1c8a 0x10c00180391226 0x1944c8407d833a 0x1b0c1bc848b109a) (w 0x2b242c188cb018a 0x33c0ce807d0aa2 0x54021803900de 0x24fc02140658006)) (q (w 0x5544c8406f800e 0x2f5c567889480fb 0x1f471e81b70d8a 0x56021806f002a) (w 0x5442286790f09 0x19e43bc401580ca 0x38c444407d9072 0x24642288a30ffa)))) (q (q (q (w 0x5403780431c7a 0xe410b4097912a 0x244021806f00ca 0x19404b807d002a) (w 0xa0200ac0030c52 0x4ac02180071322 0x2ee43d04007802a 0x1e8200ac7950eca)) (q (w 0xe63ca8799171a 0x1a021c59109c1 0xb5c001c0030c4a 0xc2a788e4800f) (w 0xea42a7858e80cb 0x2d34457406f8006 0xc625838d00fb 0x22c43f788aa8123))) (q (q (w 0x223c3a28670812f 0x2e662b80028163 0x121a05dc38d0d61 0xe8c32c856106b6) (w 0x3165188b950896 0x6600c815b075d 0x230475b861909f9 0x1cbc38087bd0f02)) (q (w 0x22c25b40cd818e 0x6432c834309b6 0x1ac444083a302b6 0x2bb401e849318de) (w 0x3142b380ad179e 0x20ac0f0866f11f6 0x3b3200cc0030fc2 0x26bc3e188c1126e))))) (q (q (q (q (w 0x1d2c45680cd0032 0x2ec2d44019818e 0x20a45e785bf007a 0x1c9c33788fb0fde) (w 0x1f7a045c5670c46 0x11c04580bb8fde 0x32e2062c1cb018a 0x1d2c0db8b9509c6)) (q (w 0x2740e5808b018e 0x1f8a045c003018a 0x64045809d8176 0x660e5862b00ca) (w 0x24aa045c0b11121 0x2c603b80950fde 0x18ac032808b0032 0x9bc00140198396))) (q (q (w 0x31613980028177 0xa067c30f0005 0x79c00140d383ca 0x3a6179800281c7) (w 0xa075c2f50005 0xbdc00140ed85e2 0x3de00381de81df 0x76a07ec00704d9)) (q (w 0x1c0784105800e 0x4360f0800281e3 0xa08fc2750005 0xc44001412d85d6) (w 0x50e4e580028273 0xa0a6c5530005 0x285c00141518bb6 0x556003830882a7)))) (q (q (q (w 0xa0b5cb530005 0x19b400141719886 0x65e0038b66830f 0xa0d4c3650005) (w 0x2f2400141ab93da 0x6f64078002836b 0xa0dfc0071601 0x1c68a41cd9896)) (q (w 0x7466628002839f 0xa0e9c6cf0005 0x1c6c941d59a12 0x76e003849a83b3) (w 0xa0eec6f30005 0x1c27c41df84b6 0x78e37a800283c3 0xa0f2ce2f0005))) (w 0x279400141e78f06 0x7b63c5800283d3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,186),(2,16644964576),(3,59),(4,6491138687270960293936908026175535),(5,166042362306595),(9,34156139360230597164548128),(10,6774894322303017365448324221698062),(11,1761313),(12,4868347825002398681342502373670958),(14,911158025016506628074706960418),(15,11142315362309238022189),(18,30225396254376791973888010),(22,247603725368623709387250311174),(23,1080992568865325155),(24,846775146975043724),(25,118208171581585),(27,1117019166056308833),(28,846820508149536190437871779862),(29,111611974221965),(33,1035948324375945263),(35,16107921520),(36,8486434619096227258414),(38,827030388608137522873677111307),(41,6775072593529606585026371066912782),(44,85772108693537),(45,479136349998602960988286626364798607114246),(46,87420906364974),(48,8634112174271495790734),(49,113810124955694),(50,131957167800366),(52,113259362508847),(53,123323420558933361697226777),(54,3948044602131592912907),(55,1058472370967797806),(56,68009715026031669142495374),(57,6899793932026177134622),(58,136349911097375),(59,1121528259214704673),(60,15100788766),(61,7139687984253927700109203133972512),(62,1117021357361152042),(63,34155843964615892427595790),(65,18611281276795626948610608435174850592),(69,8855491124152259837994),(72,9150639023281882849322),(73,487302960712060675306537977972070140919842),(74,128657893703713),(75,1117024664419131434),(77,111229809462636271331188826),(78,8855473070163479576606),(80,8264965591725288833057),(88,616566683747408432216517460001),(91,16949624565320615755915706598426894351),(92,128657558978730),(93,12282405043),(98,1482931),(99,413),(100,15033622624),(101,129205167079470),(102,8633724806971932811296),(103,12685058205),(105,15772000427),(106,132503030603822),(110,131956093468784),(111,9187532518026036690990),(113,15771983918),(114,138851823021309267479844529586994786983946),(116,1540266),(117,12617924778),(118,1540274),(119,1458346),(120,1270064574820999178),(122,1008893737302343713),(123,1342130966025822218),(124,118210050646062),(126,168228903354419),(127,16107430000),(130,1342097980676988938),(131,65289926773522866186215450),(132,3724368744993824620565539639631365104503808014),(134,11611234350),(139,932323193627697223),(140,1288047087694594062),(141,1288047087694561294),(142,130869909538296972857040910),(143,1499315),(144,1117019166459248823),(147,69521130766627920606453802),(150,12685041835),(152,14564114486),(153,1117006519592108078),(155,10551947481160811274251),(156,12684992669),(157,436899746691670033),(159,136129065544308749951616299852483130572832),(160,32342455257719094366240774),(161,12349530265),(163,614087781022193188667488722970),(164,218255339896838),(166,15705202735),(168,129758144315438),(169,131957167767722),(170,207189775000616966),(171,222653386407942),(174,129207314743453),(175,113812742193227),(181,12282282134),(184,12617859223),(185,13578424996245335941165),(186,14905419600110310195234),(189,2292105421994351825043123081396230),(190,224852409663494),(191,8634085153222950486172),(192,4169428061659701960721),(193,12081004712),(195,1058470171877425198),(196,31133529438104465258635274),(201,106394327545140722933628960),(202,10847144912192706764806),(203,168229104672791),(204,127004935774254),(206,127005875298350),(207,1040455772025569327),(208,126455045496879),(210,67707446465937139724189727),(212,11610996782),(213,1515701),(214,123155906691105),(217,16107970672),(218,1540247),(219,1277980),(221,11437373169107428753439),(222,100616723824797),(223,30225064158939170161885194),(224,8523359635189951356974),(225,17614299410440977953203345825040949275),(226,9150666051479267647654),(227,136355549880457),(228,8892371075658583056529),(230,14698496188),(231,91284894117780385517895718),(232,12617965738),(233,1022418831782789166),(234,1482909),(236,8043185755498802659334),(237,3320567071050024697862),(238,95117487751214),(239,1085496714423672977),(240,1254513720396045434886),(241,126458267099183),(242,14429913271),(243,126456119345199),(244,1540279),(245,1747451636638908488),(246,15772082222),(253,132506587021408),(254,279805280065924796874930536480),(255,128452353101016640017219596),(257,58830784421895),(258,1630365194696343594),(261,1837523629186318408),(262,1085494515199189038),(264,136355213959214),(265,16108069005),(266,8707705471039519727662),(267,927842139223859247),(276,97318256042030),(277,97318255845422),(278,94019452526638),(279,792727002435403815),(280,96768433111086),(281,136905304703072),(282,96768164479022),(283,93469629595694),(292,1441214006856851488),(295,2271877479334687806636249575604240),(297,8892366574258851520558),(298,97318121644078),(299,72846414752957380297039918),(300,596757828733772537927501488174),(303,58830448975883),(304,213857293385734),(306,70730425570698803507068954),(315,846783329437295936797848035379),(317,4817106620352974329084949132552847492632559648),(320,12214255649),(321,10551893424771143294983),(336,581901642195339221187758891041),(339,1080966727187955758),(340,123624987840968476691021847),(341,136351992373294),(342,15089589791725851959306),(344,1058466322848481437),(359,75263602079690012673384598),(360,3925385790961091677622365131012634857477242911),(361,114856808354507317928738876),(366,569518312461003295929179299866),(370,3189146776342368092355003171307484664834408458),(372,68462705989462591335182352425515499552),(374,14942272545964605792262),(375,69823841746828046554710062),(390,3689785682599610654746),(393,132503030833198),(399,136903627563189),(405,86871888756769),(406,62126165319697),(409,50180385232885341968731617219062284294),(413,74961924054142260065067054),(414,114856808120259114409836573),(416,106393737249296278226206736),(417,14228750536),(426,193140409412957761349448032266),(427,12027736546106405347334),(428,12684034080),(431,8523382168583398432918),(445,995414828620832910),(446,9187559539076192723097),(447,1121523314097201198),(449,1657386792058101839),(450,53198934889711963091353740),(451,1040455773166624969),(452,66800678634040638034854036),(470,34156102444244242884984849),(473,25502195772),(474,2150190451166623591223145204506647),(478,279804675603033005058632851490),(479,15200626076826045120544),(481,113813212414094),(482,15533275522623704064022),(484,1080950775276232734),(486,69521278336098899612852249),(495,8670956116774625222688),(496,1504246261309063182),(501,1823983689890258959),(517,14351814606019314769930),(521,1058472921126330575),(522,355810211233259546),(527,1013424829015400495),(531,708172733762614003680923615263),(532,8855148803290573307934),(533,871582331249576655329301889054),(534,132505379938449),(538,594278926746589195713894416414),(541,16617195862012035674647215643683971087),(546,8043600124601229033504),(547,129205166784558),(555,1040449725315358862),(556,8486511180284925698087),(557,53882311598165),(561,114861309292490267627970658),(562,64383085321286005657092240),(569,856683826994317094600625569815),(572,1540279456911474758),(573,1540279456911474710),(575,1540278906820018198),(576,409845160357371918),(577,74961665939336815237070935),(578,74962256181058891390648351),(580,1121523315238363278),(582,8302021240248908120221),(590,1012721393541430119660534341646),(591,72543814300120751429386270),(592,258938448018291339841239269359849318492178955393761286),(595,113809185431598),(598,9150639022733335445591),(604,1080990919330308294),(607,1117015867454570701),(613,202317723639856),(614,1558296054712647754),(615,1558296054712647706),(616,103370832354941637258575959),(617,1558295504352788506),(618,986347148843302954),(620,9150666037723358560287),(631,481935193746825247),(638,1657386792527863825),(640,1008919576832491553),(643,554663031952622188590629380118),(644,123709890822301),(645,23576673127328011293679626),(647,1053962723153895471),(651,1072086298937728802744458010638),(654,30512035821975053840924863109280808301809214152731),(655,10551893420373029634070),(656,1053965468711075873),(658,1008926173902356513),(659,103915459821614),(660,960673812940915499691307376719),(664,1585320401323098192),(665,1585320401323098144),(669,93469830922286),(670,981871590655082529),(671,87421241925678),(672,1085462629361762350),(673,128657559052494),(674,67792717120837213158438831358239571999),(678,194620672491619),(679,1884387),(680,1917155),(682,24831107122),(686,123709286916303),(688,136903762043084),(691,1753174),(692,1121523864993980569),(693,3221594144),(703,15052993577442018426905),(710,1837530227665338408),(712,126457998663727),(718,1080993118353334442),(720,1022662088029581465168818470943),(723,7932536850888888934426),(725,569514684466311547505743290383),(736,87421711687726),(742,1085496717511073962),(743,1085496716369961130),(745,30226429398166602210934808),(746,131957301805228),(748,15052993577442018517068),(754,1117012561536606283),(756,1085494518957351078),(759,14698496093),(761,13208332673172088709158),(770,16645005492),(771,123323420558933362301591584),(773,1035927981263011886),(781,704545),(782,1035928531555762223),(783,103372308198059121276739606),(785,424),(790,3689560502618242146321),(792,2069053395086415477384108627476486),(793,463918595677175822),(794,14315123789751604543522),(795,30226724577590380878692386),(796,247615513981974117185715519494),(797,15089887040847405711394),(799,3449143),(800,71032435610619940296704046),(801,3514655),(803,123155772522529),(804,8523413693780991590447),(805,113808983597131),(806,1040428282355720238),(807,463901001343385614),(809,86441184830811531334901786),(811,3318043),(812,121510733349021),(813,7564011833272793464977),(816,101716235460654),(817,710640149700285549333606301718),(818,1085487363003785247),(819,17594266599438),(823,432),(824,59380809392170),(825,10469253151),(826,3186983),(827,113810125013038),(829,3186987),(834,2028481147634597968354645616287754),(837,123155503128600),(838,3547439),(839,4665494005708967046321137626234912),(840,3186995),(841,1022419932032606358),(843,113811735699502),(844,391843406298734606),(845,132501755527201),(848,3547447),(851,1040432130646196270),(854,68005435052602008715665439),(856,120410416431246),(858,70730646931632093517832238),(859,1080992564033462302),(860,164379270135814),(861,3547457),(863,72544183234975834254794831),(866,127008291610783),(867,1116971880008876064),(868,10551929453568162258970),(869,179772432924678),(870,57494912166266088324436131545224568858),(872,26297162157928485549760538),(873,1585320400450592800),(874,1085494518957285422),(876,96719895442921293625950238),(877,1585320400987529296),(878,3514703),(881,824251650273296430),(884,136903761952921),(885,3449175),(886,3514711),(888,15827770336038032629782),(891,27808651527870649867649038),(892,534855082268526168386226962446),(893,3514715),(894,1288112508703596558),(895,27506272499040244306853919),(898,47834259308566),(899,1040449725315334286),(900,3948067152569081397327),(902,1116992773346951200),(905,3449191),(906,3481959),(907,1657386792527921199),(909,144296340892044281988711944241994879197211),(913,3416427),(914,16175071328),(915,3481963),(917,1085494518957662409),(920,7342497225312352008643822783381510),(921,58830852251686),(922,58830449360938),(923,12349530278),(926,3449203),(930,1080992568462647392),(931,128655411265583),(932,91816402411590),(935,203416228257845),(937,50033618108438),(939,114856808354500720858873916),(940,87421711753366),(941,7785513052),(942,420),(943,62129588273200),(944,463920795304517711),(949,1040451924875952278),(952,8264961050187745640480),(954,1010265461218782099026634604569),(958,1504313881341321286),(964,86871620321313),(967,12618689958977527660566),(969,1121523315976249390),(974,70730204047574910324097055),(975,8597218666330316947502),(977,32989040082969),(980,30225064149929771279663110),(986,129205234262062),(987,1058470169796780078),(997,1121523315976560841),(1006,481935193209544730),(1011,69823362217045024662757422),(1015,62129588461610),(1024,12550856874),(1027,68009751608732953795108895),(1028,14161272974),(1029,121510599155912),(1032,1044962122310950958),(1033,58488060295680909584238072413102014489),(1034,8043613682685285965914),(1035,8855419053355559501905),(1039,1040432681274720302),(1043,995413729243398294),(1048,72543592885088743304986653),(1050,963870386419859479),(1054,1117024653010133024),(1059,6714970653592272502815),(1060,1751943688910815247),(1061,72844680538322124657705006),(1063,1085480765128712223),(1065,1040445322906222615),(1066,4178438850960381392350139125981190),(1067,2069045967446364228017054028128278),(1068,136901479964718),(1069,916146359718113035518801985586),(1073,436892599731879950),(1080,203424282624101),(1081,14161477815),(1082,8486511197880870289497),(1088,136901614207129),(1102,103916399558813),(1116,113813011112078),(1117,11142342353119804121105),(1119,132503232192558),(1120,4026925088),(1121,1040455770146414638),(1122,1058459725644046478),(1126,13355951674954057736271),(1127,166029410197518),(1128,102816753746087),(1129,12322888955435275247623),(1130,6774919089568719059797132448415758),(1135,17614299425297769913979851183625953290),(1138,1080993118353317934),(1140,58830784872486),(1143,123155906789409),(1144,1058448728313266222),(1148,129207314800782),(1149,3547423),(1151,11142297321521979711530),(1152,1441214006924009504),(1153,247603725626923168463912689679),(1154,428),(1156,12322780866295170981919),(1157,1117019163975827502),(1158,247614305093061503704348508170),(1160,842273747780182166),(1163,1040440377856114857),(1164,571994192503022838055887429655),(1166,8855364996965891448886),(1167,1013423728900579470),(1168,74962256293718159294316590),(1171,10994750418568285085706),(1173,1035951070201561121),(1174,596757828733772546724601143342),(1176,833264898251276334),(1181,3514721),(1182,2892097),(1183,12215115830),(1184,3481935),(1185,8855364983771751915550),(1186,8264983605016703279134),(1188,8671005645374336647214),(1189,6774572423133787505701355407032334),(1192,3481903),(1195,86441553801710807428620317),(1201,10588822941716789379103),(1204,463901001410535438),(1205,26296202859673312393682958),(1208,3416445),(1209,123155972997153),(1210,247724370401951767),(1213,10738720921),(1214,103915862761628),(1215,53332488618016),(1217,8892344068353730928655),(1225,8892389116448727556303),(1226,3383631),(1227,129205167038621),(1236,131956092575791),(1237,3221487645),(1245,1053929181136314398),(1246,1053968771675086944),(1247,1053962173465280654),(1248,1657386792460754961),(1249,8265123215508995563547),(1250,9150666051479267631150),(1251,50184320121860138040179832348880232454),(1252,102816686727318),(1255,123159933321309),(1256,129206173802669),(1258,8523382164185217736849),(1260,355810211233259542),(1264,128657559011534),(1265,8634112167667311427626),(1267,8855473083357954695207),(1268,12415631392),(1273,3948067150369521066031),(1279,12617969311018801094687),(1280,53332488683552),(1281,1630361895893024810),(1283,12683968544),(1285,136349642858551),(1288,123155772080189),(1295,13208332681418425950255),(1297,1085496717980688557),(1299,103366643671182),(1300,123709756686493),(1301,827016490278240978391219650574),(1304,14698602698),(1309,11031603344631304355874),(1315,12322906976431257542670),(1318,129207314825423),(1320,131951059410991),(1321,1711429987989159996),(1322,136354475524129),(1323,1035946125889749142),(1330,508965588275159088),(1331,50583642456090),(1335,123155906756641),(1345,1013430876934242385),(1346,416),(1347,15100797081),(1350,14698561741),(1352,15235342503),(1353,12282405017),(1356,17594266632214),(1357,481935743771099215),(1358,53332421525578),(1361,175925618802717),(1362,1630365194696540234),(1367,1040449725517127830),(1371,32039412254177977467748358),(1373,12987016787981905813536),(1378,13577312604388663763017),(1380,1085494518957400233),(1384,53332421574688),(1387,12618009843415447429145),(1389,911196413097220814963944988702),(1391,8264825971336050040848),(1394,13577312604388260962351),(1398,8080110801832988901398),(1400,891425031278863905493223014470),(1402,73752592536779443454320793),(1405,1080993118353580239),(1411,1842027227269890082),(1423,16443408573),(1424,4026990624),(1427,1657386792460615727),(1430,1080993118353457354),(1432,127008090284239),(1433,2028466291749552967052931537059846),(1435,12214599734),(1436,14765744341),(1437,129207382008015),(1438,8560329705974532849870),(1439,534850550051423518200377278608),(1447,26391433527334),(1448,1040455773099507878),(1453,1711431637659377756),(1462,1085496717980950733),(1468,3758489632),(1473,102816686727327),(1475,9150666051479267893455),(1478,12618036867212570648598),(1482,14765744343),(1483,986406529786888335),(1486,15100985398),(1488,12987016787981838319633),(1491,118210050842790),(1492,129758144053347),(1499,1711543786435682336),(1501,118761685950623),(1503,113810192195729),(1506,59485062437019639940397353020015870024),(1511,10551929453568162258958),(1512,114363101986891),(1515,1117015867252736089),(1518,62126433886240),(1519,16174727222),(1520,14315123789751940145186),(1523,14905419600110645796898),(1525,12550840490),(1526,8855446074959027961910),(1529,10671562894),(1538,8855446079355061403737),(1546,1053969320760688806),(1548,16174530590),(1552,63779258589276),(1553,1040455773166624934),(1557,106394622693045905440645152),(1559,1080977166776803345),(1561,3652689537967054733318),(1566,481935193277063238),(1568,1630431714076123171),(1570,1053968768856514614),(1589,508960090113040416),(1591,8634085150470546735193),(1594,123159396450397),(1596,7600878300365559554063),(1597,16443482301),(1604,7600761199081552543776),(1607,103916131229846),(1610,127005942538409),(1612,1080987069696835665),(1613,101167352160422),(1614,1080993118353195178),(1615,136351522848936),(1621,124806650757288),(1622,8597025012095827361942),(1626,12765556771658379026443),(1628,1711429987989159965),(1631,136899801645086),(1635,11806997156854105505824),(1641,8486430102296889712670),(1650,8265123242997524987979),(1658,1080977165501472815),(1659,1117019163639275559),(1660,103366957998188231465033759),(1661,11437373169657520111647),(1664,1441214007192444960),(1669,8265069173412978876431),(1672,1008926173902381086),(1673,14497276083),(1683,108816532138533191453835302),(1696,7464206541237453734074509424951330),(1697,7895909108658951815200),(1703,13651072556336153288754),(1710,123323641973908741550309414),(1712,103916131229862),(1716,136354072371293),(1719,102816418250908),(1724,1711431636585504828),(1725,12986944727088460570656),(1729,136349911621725),(1736,136351656902713),(1740,130872972157180921396854798),(1745,101712409255968),(1751,8855419025868774957083),(1759,11806997156850347401248),(1763,1657386792527724591),(1768,1080992567254687822),(1773,1053962166686457949),(1775,936862535504150543),(1783,17044175241230),(1787,1080962878159519856),(1795,1080949679992873053),(1816,343),(1820,1360149213027319846),(1824,16644964449),(1825,10671562897),(1833,128657558978711),(1835,1035914782559707169),(1838,24830951459),(1841,1121496924475957398),(1844,12282224673),(1845,13355924651156800397354),(1847,1085481322938507406),(1849,50583642497050),(1851,136355146162275),(1852,50033685356566),(1854,936862535234707471),(1859,1116978475602010139),(1865,62129386946608),(1866,11843201539279130247199),(1870,62126165450784),(1871,63777782030386),(1872,199018785882147),(1874,62129588371516),(1875,69823436008529866393845783),(1877,103371201177208931308200006),(1878,1585320401255989280),(1881,123709756252235),(1886,486447589735653418),(1887,53332421509152),(1890,856725237389638850564774412314),(1894,53331682918429),(1895,463919145969901590),(1904,1008885487811043375),(1905,106393515591103980252037152),(1908,8043600154838469697559),(1912,72544183262030423676157994),(1915,1080950781651591198),(1919,8265123216607433457694),(1920,62126433763345),(1921,8855364983772758269967),(1925,981897974974750798),(1927,8117490733720645378193),(1943,1612345298024603689),(1957,109416642166248092570746954),(1960,136350046289953),(1963,129207314800791),(1970,1121519466343170129),(1971,130872971697813208642543630),(1972,136354476015709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2518385 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0fbcb830005 0x1d1c00141f99ade 0x81e5d380028403 0xa104c9c90005) (w 0x32c001420f8f6a 0x8663db80028197 0xa10dc89d0005 0x143c0014243854e)) (q (w 0x94642580028497 0xa12dc8d10005 0x288c001425d944e 0x9ae488800284d3) (w 0xa039c0730005 0x1a4c001426d995a 0x9c6400800284df 0xa139c8e50005))) (q (q (w 0x118c001427591e2 0x846108800284ff 0xa143c2ef0005 0x2fac00142899216) (w 0xa3615580028517 0x249a099c1330005 0x94c0014293800e 0x3e607c800284a7)) (q (w 0xa14cc33b0005 0x85400141c18382 0xa9e4a28002842b 0xa155c9490005) (w 0x109c00142b3888e 0xafe4cb8002857b 0x1cc2001c6410005 0x1c1da42c3800e)))) (q (q (q (w 0x1e0038024858b 0x4fc26e83490ef9 0x2aec20184e30da6 0x226c12482d118d6) (w 0x1fe43f08867114e 0x13144158891115a 0x250406387010d66 0x9600c80650c46)) (q (w 0x16a455d838d0bdd 0x31c38085bf13c6 0x194a09fc6230e4e 0x1374271897f03b6) (w 0x23ec14184c501e6 0x1cd41cc838d0cde 0x4ec15d824e8593 0x381c6638aa3176e))) (q (q (w 0x19c42e282c90f8a 0x227c43488a9005e 0x1acc09f882d0ff6 0x22c04e80c70e96) (w 0x640e58065004a 0x18ac03281cb0162 0x9629d81828033 0x2764168f010ed9)) (q (w 0x199a058c7ed02f5 0x209c07d8389106a 0x136c5468661007a 0x2240428183004a) (w 0x3a40778139011a 0x27c5cb413b8516 0x4fe305803d0cce 0x5ee14581a90049))))) (q (q (q (q (w 0xcf20d4cbcf007a 0x208c41587af09f6 0x4ec09f85670352 0x19bc47d80c70e96) (w 0x1da209dc0650032 0x1f643f089c10092 0x31c397813b0fc6 0x6405c80650032)) (q (w 0x152c13f401980ca 0x6403b80951256 0x188c3a587270c56 0x22ba00cc065018e) (w 0xf41174049840a 0x23ec0568bcf054a 0xc343d7413b8d42 0x2b7a09fc7e9104a))) (q (q (w 0xec500840f070a 0x138463a8d430ace 0x22c0b18229045a 0x2a4c18f8c9b10e6) (w 0x4340c182c703aa 0x216403282430396 0x47c0778019000a 0xee52a80058032)) (q (w 0xec0b1c2cd0285 0x1600c800514de 0x196420d859904ad 0x662258b95151a) (w 0xa344558127115d 0x94c06781830032 0x8d200cc0e30396 0x230411c803b851a)))) (q (q (q (w 0x640fc81790346 0x6600280ed05f2 0x1f944558cf910d5 0x1bb42258567105e) (w 0x644f08439120a 0x244455401981c6 0x38c00c812d0396 0x24673b88aa8033)) (q (w 0xc6408080fb0101 0x10b428282748103 0x136c11881b90102 0x19c04688bf0306) (w 0x3bc159820f0516 0x1bc00c800504a6 0x40635d83268103 0x2a343cf83e904ad))) (q (q (w 0x22fc0c1802509c2 0x2e414580ef011a 0x64002802584a6 0x35449640198102) (w 0x6652a80188103 0x6600c86250009 0x49e103825b03c9 0x322096c6250075)) (q (w 0x8245eb809f15da 0x4b412d85670286 0x1894138810d024e 0x1b8a093c019000a) (w 0x23bc0d6821b094e 0x49e00c81e9024e 0x8e406a81ad1181 0x640f482f9024e)))))) (q (q (q (q (q (w 0x27a443940d5800a 0x7b44f081e905f2 0x4b650380ec824f 0x189406a8a55024d) (w 0x182002c019000a 0x5c0d68019894e 0x68e3f7882881ab 0xfca0d4c2f901d1)) (q (w 0xe0c43041b9894e 0x81e48e8444840b 0x12443585e5115d 0x72c0718ef08413) (w 0x221c7358868845f 0x153c0c3424f9152 0x199c056809c830f 0x2f3c01e8060813b))) (q (q (w 0x147212bc66f11f6 0x100c6358abb1882 0x31c380866f11f6 0x188c39389050dba) (w 0x31c397820504ff 0x103c76681d88593 0x46433387770152 0xac305803d094e)) (q (w 0x152c3f78aa50396 0x20844438883110a 0x188c393866f11f6 0x552015c54f04e6) (w 0x2adc3f78ea503e6 0x122c21c8a9d1cba 0x2b4427484090926 0x199c04f80a91d7e)))) (q (q (q (w 0x39c3ae873d07aa 0x2a742f982a485a3 0xfcc02d838d0322 0xfe420687f91136) (w 0x182c0e58ebf0fde 0xf408a89bf068a 0x1c0433786a105a2 0x9cc3118715018e)) (q (w 0x16e01580e70a9e 0x124c17c8d1301d9 0x16fc56884e90c42 0x646063874b114e) (w 0xe341fc81b90ed9 0x31145528ebf1742 0x1c040c8805b1056 0x9cc3118727018e))) (q (q (w 0x2bc202dc02b0a9e 0x102c1aa81918e32 0x9841a281908373 0x199c01e8203137e) (w 0x3afc56883710372 0x22a4416802f115a 0x39c02d87fb113e 0x9cc311871507aa)) (q (w 0xac2d3802b0a9e 0xe4c34881ea80b7 0x125c24a827d01fa 0x1dc46a78aa50bea) (w 0x95c416882b188a 0x159c438868f0882 0x1c9c1ea802b00b6 0x9cc3ae873d0c46))))) (q (q (q (q (w 0x129c5e8402b8a9e 0x10ac4dd83f90b4a 0x1f7c77f87e10d6e 0x188c39380c70e02) (w 0x14015854f04e6 0x16e14182c28057 0x7c40f5867b0209 0x16fc53284f3158a)) (q (w 0x1b4c55d804d0fde 0x21fc4438883110a 0x1c0433788fb10ba 0x241436e80c70e5e) (w 0x4166e889e281fb 0x414201824f1159 0x6fc2c48bc48323 0x6e60f982850bfe))) (q (q (w 0x219c3ab875b0a96 0xb2420488651ba2 0x1cbc2a78273040a 0x188c38a80c70e96) (w 0x6fe07384e91d7e 0xbc434805b1159 0x11bc2d380e7037e 0x19bc47d854f04e6)) (q (w 0x142a02dc6230e4e 0x39c266847f07b2 0x1b3422080ad179e 0x6440b6805b0ace) (w 0x3afc2748c2f06e2 0x1bec393819301fa 0x81c47d87010dda 0x19bc06389050c46)))) (q (q (q (w 0xac2a7843504e6 0x4f4153402b800a 0x132408c402b8056 0x182c003803d14a6) (w 0x22c7a581cb0736 0x1f64448888b1126 0x31c3a588fb10fa 0x224c12486230e4e)) (q (w 0x14032866f0d76 0x1d4a02dc02b1046 0x129c4df8191868a 0xff421d42038c36) (w 0x3b3c31986ff06e2 0x217c672834d0e12 0x19444881ad0406 0x21f402d861b015a))) (q (q (w 0x1f64447888b0fe6 0x1401588231126 0x189407181328057 0x16e00281870056) (w 0x72c75f864b0e69 0xa340998091115e 0x1894002805b1112 0x6b401587250056)) (q (w 0x16c01582530102 0xa0c09b82c280cb 0x23ec43588af0122 0x222431187270cde) (w 0x19400287e5105e 0xae015862500b6 0x1cc48280ad0de1 0x24ac29281ad0a02))))))) (q (q (q (q (q (q (w 0x194015861b0502 0xd143a4402b800a 0xac002812080b7 0x219c6ed8aba80cb) (w 0x81e31282728407 0x72c1fb805b046d 0x2a943f784a7071a 0x220c442854b0136)) (q (w 0x162458388c080b7 0x10fc2b7820b077a 0xd1439b8a9d030a 0xfcc1fa82c7071a) (w 0xfe4204840d0306 0x25fc5db84a703ba 0x229c44d8ddb019a 0x19bc35d88590ff2))) (q (q (w 0x1c9c02d87150e96 0x90c063872f0c46 0x60a04dc54f040e 0x216425381dd063e) (w 0xe4c20681b8819b 0x1fbc7528b5b0736 0x1d2c2748aa51d7e 0x188c3938715018e)) (q (w 0x13f43bd41b98a96 0x11bc06681b90ab2 0x8de063872f07aa 0x93e0e582f901d5) (w 0x13a43f78ea504c6 0x8dc43881b91a9e 0x16c3ae873d07aa 0x31c39786230e4e)))) (q (q (q (w 0x26c2a782070486 0xef46a08b788373 0x2d6c5db830b0bfe 0x13a475f85bf1d4a) (w 0x26c0dc87f7112e 0x1cbc3a5872700b6 0x19bc06386230d76 0x16e2a782070486)) (q (w 0x16a04dc4a703b9 0x153c10380d50c4a 0x16e002802b00ca 0x8b40c182c70e6d) (w 0x1a0dcc859021a 0x93419688c11e5e 0x62003c6230e2a 0x662a78207019a))) (q (q (w 0x222c12180070115 0x223c44889bd00da 0x1f6400c87790c4a 0x81c00280d500b6) (w 0x1e01580650a9e 0xd345c682a90a89 0x219c43b84031af6 0x1c043fc88a7110a)) (q (w 0x81448286ed0dba 0x6fa00cc0c70e5e 0x374408285a7158a 0x2334063872f08de) (w 0x3f431187270a96 0x16e06387010406 0x16c43282c905b9 0x1d5a02dc43501fa))))) (q (q (q (q (w 0x3c2c0828263049e 0x34130406d90b6 0x2aec52385291882 0x100c6358c3d026e) (w 0x1c9c39e820500da 0x1c04397874b0dba 0x16c00c80fd11f6 0x31c48286230eba)) (q (w 0x1412184350cde 0x1942a78207000e 0x234c16140198056 0x62015c3950a96) (w 0x1bfa00cc0650c4a 0xa9c1a68441072a 0x25449585250a02 0x4dc015405b8c36))) (q (q (w 0x188c32186dd0e4e 0x21f4448885f120a 0x16c00c87d9111e 0x142a78207000e) (w 0x3ec13a400580ca 0x23404484db0246 0x1e10c80cb041e 0x940e5807d1155)) (q (w 0x18c358838d0c56 0x66002854f000e 0x644f0828d1011 0x1e002854f000e) (w 0x660c380630555 0x1ad2012c4eb1ce5 0x1407c80070032 0x22bc1ca8a9c8057)))) (q (q (q (w 0x159c43588890882 0x9da02dc0f90032 0x217c1a68d4f0882 0x208c447887d1122) (w 0x1d74375873d00b6 0x1c00c85670056 0x49a003c00501f2 0x48400380050d2e)) (q (w 0x4ac0504019800e 0x1e00280070032 0x1c9c6378a0310e9 0x2fcc2b3862315da) (w 0x1bc07c860b0396 0x18c358838d013e 0x327200cc0050cee 0x38c2a782190c4a))) (q (q (w 0xce40bf402b800e 0x5e424980d70036 0x1d6444081f91912 0xf449f8ad7002a) (w 0x23404388090a7e 0x4344f08e530872 0x1b742b380070172 0x1407c89050dda)) (q (w 0x1e6a00cc0190056 0x6d405982f90f46 0x9da02dc0050cee 0x72c26a89e10872) (w 0x224441180b9137a 0x223c2b3885f069a 0xac07c89050dda 0x64002882300b6)))))) (q (q (q (q (q (w 0x18c15980608033 0x12641e6402b81f2 0x273c7b2897e80b7 0xf402e8015029e) (w 0x1b7400381230252 0x64015805b120a 0x1e00280f90ace 0x1c04f80b30071)) (q (w 0x2414376856700b6 0x1400c802b01f2 0x1400c802a800f 0xdc422d84a0802b) (w 0x1b7437d80af014e 0x26f43828c3d1536 0x11043b08891120a 0x1fcc4458823030e))) (q (q (w 0x223c42f834d10fa 0x159c00c8007002a 0x144b9800501f2 0x2c8415b81f6800f) (w 0x6617c81e8802b 0x39a40038005002a 0x22ba002c005000e 0x38c2a14007812e)) (q (w 0xae04e87e4802b 0xe62a7862904e5 0x190c08d84811dd1 0x72c003405b920a) (w 0x1e3a003c0050072 0x1a01cc567106a 0x1e14480050c52 0xae01e84a70055)))) (q (q (q (w 0x1f4c3eb86b71d79 0x2f3c5ce40618fc2 0x19648286430ace 0x1b641581a31059) (w 0x1ca037c3990f51 0x1f60db832b025e 0x160028627000d 0xad2003caa30f8d)) (q (w 0x43c0a3408b84b6 0x8d411c8326812f 0xe3402440a18332 0x188c393802b0d62) (w 0x2e1c2b381cb014f 0xbe40658551000a 0x33606e8a5501da 0x1f1c4448957105d))) (q (q (w 0xbe401580a10436 0x1aec48286430fca 0x15445c385670cde 0x110405687048143) (w 0x3562b38889105e 0x28606580a101d9 0x129c06a8345137d 0x33405081ad00e6)) (q (w 0x32c2a88005170e 0x2e1c05385668143 0x3b417c8551000a 0x2222053c1b30196) (w 0x2a640b080711d0e 0x20bc3f286c7015a 0xac4df83450072 0x145c3856705f2))))) (q (q (q (q (w 0x3b448286ed0aa2 0x28405381b30196 0xa34490402b8396 0x140ea81830332) (w 0x32c03e8551021a 0xa0c3d4402b8056 0x91c45187fd009a 0x21ac45881af0572)) (q (w 0x20bc59088c1112a 0x1b7432182f90fca 0xe6076802b120a 0x1ff4024828300dd) (w 0x22bc15c82471146 0x92459088c110d6 0x72c17c87e5105e 0x19bc35d89050c86))) (q (q (w 0x32c01586230e4e 0xe607680390366 0x1f940248eb300e9 0x1c9c0e582090196) (w 0x18ac0d980cb0c46 0xae077802b0072 0x248401e80650fc9 0x18ac0718551170e)) (q (w 0x43406281830332 0x82201cc0050056 0x18ac04681b313c2 0xe4024c6230e4e) (w 0xe6071802b0396 0x71c25380d10f11 0x6644088921038a 0x21406280890306)))) (q (q (q (w 0x38c2a8810d000a 0x72c01c80490256 0x1932015c02b01c6 0xa340bd403984aa) (w 0x2e52015c02b0093 0x2cc41c38a311016 0x23ec13d8662809b 0x2b44b58bcf0576)) (q (w 0x1be74a832480cb 0x91431081ff0ea1 0xaec01681750b8a 0x10401f815700de) (w 0x22bc6c1878500ca 0x1f9445187fd112a 0x6dc01d8185045a 0x75413c80810396))) (q (q (w 0x38c2a886d50306 0x17a2016c2f9021a 0x20ba01dc0050452 0x18a4016c567005a) (w 0x38c2a8804d0076 0x26fa01dc0050056 0x38c1b08c23045a 0x110407086d0807f)) (q (w 0x26fc1a288890f8e 0x20bc01687e50456 0x43436a818303aa 0x38c2a8803f0ace) (w 0x14076803b0c52 0x15dc4df402d8056 0xb201dc0e3046a 0x1436a8183018a)))))))) (q (q (q (q (q (q (q (w 0x38c2a8810d0056 0x199c1ed8704805b 0x225443580ad1d9a 0x33c41781b70fca) (w 0x38c2a886d50306 0x112c3148567021a 0xac00289e10872 0xc32016c0e3005a)) (q (w 0x1ff444a888901c2 0xfe31481b71146 0xfa020c79d1039 0x3b43f2802d019e) (w 0x38c2a886d50306 0xb608680050056 0x20843d780e10fb9 0x1363e6882b103a))) (q (q (w 0x154436a80c50305 0xb408680050056 0x13bc332402d81c6 0x1b540ea818280cb) (w 0x1544016862911de 0xac00280e3021a 0x1be09980b8805b 0x60c09c803f0fc9)) (q (w 0x1bc10680e90516 0x84401680050056 0x213c05c8064807f 0x23bc0d6807304b2) (w 0x4ac30d8629012a 0xac0168211007e 0x1ebc01288228057 0x159c54c80ad1232)))) (q (q (q (w 0x38c08f8286804b 0x1401589c50aa2 0x9b46b081b4805b 0x1544564857d0306) (w 0xb40ce80e3021a 0x17a201fc0050056 0x944189881f03a6 0xb40ce803f0462)) (q (w 0x322015c0050056 0x11240478c7512fe 0xfd41e183f90686 0x15ec2c1822d0076) (w 0x3b414781d50c4e 0x4343c98183018a 0x1544002802b0f96 0xdec59c402d81c6))) (q (q (w 0xf9c1d186110686 0x1411a86b10aee 0x36c7538666807f 0x6c0b284290c12) (w 0xf411684a70afa 0x6ac0ea8627007e 0x3b4148828f05f2 0x4343c98183018a)) (q (w 0xfe002802b0f96 0x159c2498e311d55 0x10a406d805a80cb 0xf4253801b02ca) (w 0xfc03286110076 0x1f2c016834506c2 0x7540db81ab0c4e 0x3b4148828f05f2))))) (q (q (q (q (w 0x15443c98183018a 0x434002802b01c6 0x2fb42ec88228037 0xb624e8bcf104a) (w 0x454056813f1045 0x15642ec87448077 0x2c41ed85dc807f 0x34010817d007e)) (q (w 0xec382847b1532 0x24143768643005a 0x1f62006c0c70e5e 0xd0c1d8800d15b6) (w 0xac00285850b2a 0x1842006c0c70e5e 0x1cf472e800d167a 0x10e422485670eba))) (q (q (w 0x189c4f080dd002a 0xbe40ea81b70356 0x60c06280ed0522 0x1401585510f26) (w 0x36071801b021a 0x205c24980e1020d 0x184117897f1062 0x205a00ac0e30396)) (q (w 0x54012897f01c2 0x344e78061045e 0x189c0ea81b70036 0x1e4c0c180c50396) (w 0x1401580e30aa2 0x314096400d821a 0x8e408687930306 0x38c2a8802b001a)))) (q (q (q (w 0x754477400d800a 0x15443c981830c4e 0xac086800501c6 0x274214400d801a) (w 0x184200ac03d094e 0x14442ba846713d2 0xe40c1821b0fce 0x544f0806704e6)) (q (w 0x2a343b58c7b0ace 0x22404682f909b6 0x3bc074817b0c4e 0x34002802b0516) (w 0x5c40468aae802b 0xdfc0c1813901d6 0x404377401b86c2 0x2c7c30884931d56))) (q (q (w 0x8e40a885d5067e 0x165c326834507da 0xbe410d81d306fe 0x9cc159820f057e) (w 0x208c4e0876c8043 0x4ec397882d1056 0x1da2012c66f018e 0x1f643f087d7075a)) (q (w 0x3a2016c7e31dee 0x1544461803b8436 0xac00d85670042 0x6e00a800d000a) (w 0x1bda010c9630579 0x84410844101c2 0xc9c49e842a8043 0x6140108ef70fb2)))))) (q (q (q (q (q (w 0x273c55782310ace 0xf425382f912fa 0x6dc131808d0112 0x32c159820f0c4e) (w 0x5400680050056 0xd8425c403f8036 0x16e2a880051662 0xb4131897d0049)) (q (w 0x159c04d80ef01d2 0x1544461818300b6 0xfc313800d000a 0xa2c00a802b0036) (w 0xc0c1401b801a 0x8540b34003857e 0xd4081810b079e 0x122c25985610956))) (q (q (w 0x102012c1390056 0x2bc0f0402d8376 0x18476282a5004e 0x1a8401687c90f9a) (w 0x614482866f0df6 0x214012856716a2 0x3ac0b88263011a 0x154446181830272)) (q (w 0x3400280f30006 0x127a001c01b002a 0x2a4424885670042 0x25f44e78231030a) (w 0x22431381b7007a 0xacc1078263011a 0x3401582730196 0x86001801b002a)))) (q (q (q (w 0xecc4e1827f1b5d 0x149c01e811905a6 0x190c17c87570306 0x273c063874b120a) (w 0x270c1324025893e 0x23424584930a66 0x127c01280eb02e2 0x15444618003139e)) (q (w 0x241449d800d000a 0x9600a801b0042 0x9601286270055 0x55201ac00d01dd) (w 0x2bc0308ec5004e 0xd413182a5005a 0x2d440c2818303de 0x9437d86a10ace))) (q (q (w 0x230c02689050cde 0x1400180210aa2 0xa2c00d8015001a 0xe40c14003801a) (w 0x189c32381ad057e 0x23ba00ac0cb0112 0x1544461803b0c4e 0xac0068003002a)) (q (w 0x1894006828b000a 0x6f44be40038056 0x8c406f80cb041e 0xb1c49881b910b2) (w 0x14015819d0e6e 0x43414c40038006 0x5c2006c003000a 0x5603186770a4e))))) (q (q (q (q (w 0x162006c00d0091 0xf8442f401b950e 0x31d4482897f0dba 0xe3401e805d1932) (w 0x27441598627011a 0x5407480cb057e 0x8607c81c1021a 0x53c2f08ee30e89)) (q (w 0x3fc1a08123049a 0x170410d8c9902e2 0x31c39789051276 0x9605c80f90ace) (w 0x1eea015c05d03b9 0x25fc44888931972 0x2e40128c99139e 0x8431380c70e96))) (q (q (w 0x43400a8177001a 0xc07c81c10056 0x4e400d400d800a 0x48c092817101ea) (w 0x434015800d0256 0xc07c80050382 0x4341468540801b 0x1431280f90382)) (q (w 0x3052006c00d0006 0x43435381ed00c6 0x67400180f90382 0x1e12001c005001a) (w 0x163f288ab0302 0x38e411188ff0b55 0x33dc71c400d8482 0x22c4001862312a2)))) (q (q (q (w 0xb1408c40158396 0x6a441e401b8cce 0x3aa010c0150006 0x16cc2ce82130062) (w 0x4ac2a7812f036e 0x3d440388004804b 0x4ac0018969007a 0xc44a82411156)) (q (w 0x27cc4354005827a 0x6dc45780051156 0x22c43f2812f004a 0x54010861b0502) (w 0x87c19940058006 0x8651d81ce802b 0x28ec149402583e6 0xbb40ba402b83ea))) (q (q (w 0x2bec54c830b1106 0x2d3c47f800d12ea 0xae4359824917ba 0x132c03f80511d3a) (w 0x2c063872f0482 0x14400a862312a2 0x92426582b900fe 0x9045ee8e9d0016)) (q (w 0x31c39786b30a9e 0x1332006c62312a2 0x1034204838d0c72 0x20845968ebf09d2) (w 0x2e7457d88c51046 0xf4028804b18f2 0x2094316807f0eda 0x1bec2a7800d0fd2))))))) (q (q (q (q (q (q (w 0x19ec07b400d920a 0xc2c18386350046 0x2f741248e39044a 0x1f7c3e6818d0482) (w 0x254400687c90fb6 0x167c06386230d66 0x5600e88a6801b 0x14400a818d0665)) (q (w 0x92426585170572 0x9045ee8e9d0016 0x31c39786b30cde 0x31e200ac62312a2) (w 0x87c474803d022e 0x20ac03f8b27154a 0x20944148c4500da 0x2a1439180150fd2))) (q (q (w 0x1f4a00ac0c70e5e 0xf5c112838d1bbe 0x904552834507f2 0x6344dd88e9164e) (w 0x543ef87cd0fc2 0x188c391872f12a2 0x360068a85018e 0x5613382b9053d)) (q (w 0x2f9c460830b039d 0x12c0a483eb0cfa 0x1fec2cf801b00a2 0x188c4a8889f0fc6) (w 0x7c0498082805b 0x54016802f115a 0x190c4a887150c7e 0x279c48286230eba)))) (q (q (q (w 0x1fec44f882d1152 0x3ba006c003001a 0x189c22c401f8396 0x98c00f402d8006) (w 0x4f401682a51c72 0x2544140861b015a 0xc3ae863f0c46 0x18842968cbe803f)) (q (w 0xaec011802b1b8e 0x5471c8225063a 0x1f7c0c680090482 0x167c00f87c90fb6) (w 0x2a144b880770502 0x2544063872f0d66 0xc3ae863f0c46 0x7e31385208013))) (q (q (w 0x89415d80510282 0xb467d80151c72 0xc120813d0996 0x31c39782810c36) (w 0x1d7431f862312a2 0x334c1fc8e7c8047 0x9045528225068a 0x26ec0c688e9164e)) (q (w 0x2401187df0fc2 0x188c391872f12a2 0x186c0018a85018e 0x1400680770502) (w 0x190c467801a800b 0x263118951120a 0xfac6198be70ad5 0x108c1fa83450ae2))))) (q (q (q (q (w 0x21ac3c28015034e 0x11445187fd193e 0xf402880570096 0x167c001818d0012) (w 0x1c54002854f04d2 0x22ac3ae863f0c46 0x357200dc82f0fca 0x2a40d881d702fa)) (q (w 0x15b433389690c9e 0x8e3118715031a 0xf402b8e6f10d5 0x287c0118785068a) (w 0x1ff404888af0c5a 0x188c38a85d71146 0x8e3f280031156 0x6e002801b105e))) (q (q (w 0xfe44c184230681 0xf400188f907ea 0x6c40be858c8057 0x1ccc112801106de) (w 0x189400d402d91d2 0xc844b4401b800a 0xfd41a280d48063 0x15c427842311f2)) (q (w 0x5c34d8031007a 0x2b43ae863f0546 0xa04001818d0c36 0xd6002801b0c4a) (w 0xd401cce5703f5 0x349a01ac01b000a 0x175c457854b1e5e 0xc41f5871d0c4a)))) (q (q (q (w 0x63415182a502de 0x1c5430d8281015a 0xc3ae863f0c46 0x6c00280350072) (w 0xa2a002c0051832 0x9471c401b8396 0x9045ee89010576 0xc60c68b4e804b)) (q (w 0xd631189510445 0x3da01dc6250019 0x106013803f8d72 0x82024c03b1155) (w 0x230415d830b1146 0x634018816d16f2 0xc2cf862312a2 0xd14015886a8043))) (q (q (w 0x8f411d8c330ae2 0x12c022803b0042 0x9e4004805100ae 0x6342cf800d000a) (w 0x188c38a89051276 0xc2004c0030092 0xec3f2401b8036 0xec41740098012)) (q (w 0x189401140098012 0x345ef8009001a 0xf447c8c788013 0x6c01c400d8006) (w 0x1400482810006 0x8e1908cfa8043 0xe40c6875d0c7e 0x24140861b0006)))))) (q (q (q (q (q (w 0x196c37482ce8063 0x23bc06780990fca 0xa8c04f88350c52 0xc843ae87690c7e) (w 0xc43ef818d047e 0x5c09580050006 0x8601080090502 0x1f7c09781d5036d)) (q (w 0xa02018c0050012 0xc00280090036 0x8c30d40058062 0xf243ae863f0502) (w 0xa04018818d000a 0x1600180210012 0x92415c829b0665 0x21a467a890117ba))) (q (q (w 0x27c2b3870710c2 0x14401e8a990d92 0x23ec06386b300ae 0x26337868d0016) (w 0x6e38e817302e9 0x228c0a08be70441 0x5615180150576 0x23ec54c86c910a5)) (q (w 0x15c43540218cde 0xc610e82a28047 0x89201cc6490005 0x1fa403f403b92ea) (w 0x1264168003104a 0x2c26583eb0035 0xaec15c868d0e5e 0x3a745ee866f018e)))) (q (q (q (w 0x1a642b3401b8482 0x1c343508030809b 0xea018ca0b0cde 0x19bc333868d1352) (w 0x15343a740598006 0x16e176870f17ce 0x464120889f110e 0x1cf4054800b0076)) (q (w 0x1d74333868d11f6 0x167c2b280590cde 0x90445840598006 0x1202ec86b108e) (w 0x2ea42fb405980b2 0xd411282970396 0x3a745ee85bd0c2a 0x19bc34680130482))) (q (q (w 0x1f8c030c75d0e7a 0x159400180590f92 0x7c40204059800a 0x17ea020c225044e) (w 0x72c21c8227053a 0x2db42e68a8d0a92 0x1d7439e866f0d1a 0x18c1af87a680c7)) (q (w 0x2222031c09f0006 0x233c03188a300b6 0x1a3439e81190076 0x1d7405180a90c86) (w 0xc33389050cde 0x1894026859f0aca 0x16202dc059000a 0x16602d87e50c4a))))) (q (q (q (q (w 0x172415d82b91205 0x159478180131d3a 0x189402b87ed10c2 0x8c02c8003000a) (w 0x342a031c0590006 0x904313830b05d2 0x1f4c3e485651a02 0x3c0c3f2872f0006)) (q (w 0xc063866f0d76 0x1640318625000a 0x2a8a02cc0630fca 0x76c031cbe10572) (w 0x24241cc83950816 0x1e94259848f068a 0xec120889f115a 0x2a4051809f119e))) (q (q (w 0x159c08c86bb0dba 0x199c4828643179e 0xc02c866f0d1a 0x218403f886880cb) (w 0x19bc34688cf00ca 0x374400940658006 0x19402b8f030fda 0x16400180050aca)) (q (w 0x19402e800280cb 0x56c32c8f0e80bb 0x2c8455182f90f8e 0x89a032c66f0d76) (w 0x19e15c829b0282 0xbb4444806506bd 0x19c590830717ce 0x22bc45187a70f0a)))) (q (q (q (w 0x2a4051809f119e 0x8fc48286430232 0x1a34333803b047a 0x1be201dc0030cde) (w 0x22541ca8a010926 0xea032c8891ed2 0x2f3c2b3872b0c4a 0x8c2a889050c86)) (q (w 0xc002805d0c4a 0x1adc009403b80b2 0x1402ec5650fc6 0xec02c87c90006) (w 0x10201dc03b1832 0x152421c85fb053a 0x2c2b38039155e 0x27c05680a90232))) (q (q (w 0x199c321868d0e7a 0xc482866f0eba 0xe402640418b3e 0xc2020c0410aa2) (w 0xec001848908ae 0xa018c03d000a 0x215c119401b8036 0x159c00d88871162)) (q (w 0x45400588f90062 0xc33780090d1a 0x10401e83d50aca 0x67a026c0050076) (w 0x6c02388870322 0xe40048567022a 0xc020804d0aa2 0x26002803b0aca))))))))) (q (q (q (q (q (q (q (w 0x11c41ab8e5d0d95 0x1cf428380d506da 0x26aa00dc5670eba 0x1fc40ec826100c6) (w 0x21c42b3847f0882 0xac47c8031068a 0x24ec35d873d022a 0x19bc3ae80210dda)) (q (w 0x1401d8009120a 0x114028804b007a 0x26aa015c00300b6 0x55c0ed8015043a) (w 0xe344578ea1098a 0x1a3435087230d62 0xf43378a850042 0x2b433380510096))) (q (q (w 0xc2a886490ace 0xf5400d40158c4a 0x1440258567015a 0x159433380150c52) (w 0x159c05680090c4a 0xec01585510c92 0x1f5a004c003000a 0x1f642498ad107be)) (q (w 0x5620983611662 0x184158803d1171 0x1aec3e485650db2 0x2400280030cde) (w 0x243f1803b0752 0x9414b8e9e8037 0x340474e83070c2a 0x19bc34686bb0026)))) (q (q (q (w 0x543ea801b0fae 0xec2b280030fc6 0x2400287db0f92 0x2460c40138b3e) (w 0x1f2402e40138026 0xc0048013000a 0x122004c0091832 0x1f340018c7917be)) (q (w 0x3403f40138012 0xc41287e90f9a 0x12540e184cc801b 0x11041b884091ce6) (w 0x208475f84e915a2 0xf5441287cd001a 0x2cc42b389050df6 0x2409880050026))) (q (q (w 0x360048b370b3e 0x904480801d17b9 0x31c397866f0d76 0x20ac41687e90aca) (w 0x14001882d001a 0x260048bdf0012 0x36001801917b9 0x54a009c0470012)) (q (w 0x60c24780d30af2 0x79418f8e630c1a 0x5608f80c302d6 0x18aa00cc2cb1929) (w 0x215200ac009002a 0xefc42e8051016e 0x9040d2807b00fe 0x6e482893b018e))))) (q (q (q (q (w 0x218c0c981370d09 0x21a444988870cce 0x2c438801b1e06 0x190c49d868d0e7a) (w 0x159c482866f0eba 0xc14a8013002a 0x5600485650b3e 0x15c3378f6713b1)) (q (w 0x66c06981828037 0xabc15a80ef0356 0x6cc6d181e48043 0xae120801a804b) (w 0x2400a80250005 0x1cf44388484804b 0x189c00980250eba 0x7f2009c003002a))) (q (q (w 0x1f644a187c90aca 0x1e43f182410fa6 0x22009c0030026 0x56009800303c6) (w 0x1445a781f3007d 0x1cdc03f81850096 0x2f7412082b70996 0x31c397859f1d3a)) (q (w 0x46401482e4804b 0x21e44548a2b10c6 0x227c78188691126 0x1b74346800b004a) (w 0xc482866f0c86 0x189c00a80130012 0x18da00ac00309b2 0x3a4c4bf858906ea)))) (q (q (q (w 0x1f244a18bdd18d6 0x4c3ef87d30fb6 0xc00a87e30482 0x4c03c87d88027) (w 0xac4354013802a 0x2f74397801c802b 0x33d443380c71d3a 0x242b2802b0fda)) (q (w 0x82a00ec0130006 0x18dc5838c210bfe 0xefc389840d1e5e 0x3a745ee875f0a96) (w 0x217c43380c70eba 0xac43288610fda 0xc004801d0482 0x15dc39b401d8026))) (q (q (w 0x1e9424782cd0ad2 0x227c303857f0926 0x2f43d240259126 0x227c303857f004a) (w 0x221a012c8930da6 0x18ec02386011af2 0x1c2c3aa8025160e 0x8ec44987fb113e)) (q (w 0x89a015c003047a 0x3c40e58001032a 0xc614a84c5037a 0x221c46a801105d9) (w 0x19d438089950062 0x2f9c5f080250cae 0x46c08c8307160e 0x23ec55183251b7e)))))) (q (q (q (q (q (w 0x227c01586bb0d1a 0x159444988690ff6 0x46001823d0032 0x15a405e8577091d) (w 0xadc0f2402b8966 0xac3d240118022 0x2c1c15b82c10e6e 0x168435983270652)) (q (w 0x4408e870b004a 0x21a43fd889f0006 0x21e412586be8023 0xab43ba402590d2) (w 0x10543d2893b04be 0xdf448288630cce 0x227c0018011005e 0x22b444988690ff6))) (q (q (w 0x7478180251162 0x4600980030012 0x7647d86fd1b31 0x22012c6270021) (w 0x6cc0128003002a 0x299465f40118022 0x1f843f280030482 0x4c00887d30fc6)) (q (w 0x204c58383248023 0x1c04035823b047a 0x189400840138d66 0x17fc1ff85d2802b) (w 0x360c2fb897f1402 0x327c13481df0a92 0x218c00987a70392 0x8fc06388950f0a)))) (q (q (q (w 0x233c3ae873d0aaa 0x98c05d866f0d1a 0x276400d809f0042 0x2422009c05708de) (w 0x360c1c68a0108ea 0x327c06981df0b9e 0x1e143d381c904d6 0x27c48286dd112a)) (q (w 0x4c2b389d9014a 0x271a009c01b047e 0x2f9c5f081570cea 0xa00dc8cf047a) (w 0x92c03240138026 0x276404f8003115e 0x86001801300ae 0x8443d824b0959))) (q (q (w 0x2400880150026 0x3dc11340138006 0x6c33d8001001e 0x4a000c23b17c2) (w 0x21aa007c0110c52 0xa007c00f002a 0xd34084401383c6 0x6c009887a8037)) (q (w 0xc02b859f098a 0x6c31481208037 0x1a3446789050dba 0x15c4ec84151156) (w 0x6e43580030cde 0x1a542fb81971641 0x6240ab8601060e 0x97c11d802d031e))))) (q (q (q (q (w 0x22bc45580910a2e 0x233c3ae873d1146 0x1054337868d00ae 0x3c00d886b13b2) (w 0x175c0048003002a 0x543f2400f8022 0x72c0e8400f801e 0xbe439b81851c72)) (q (w 0x4674e8bdd056e 0x37dc70380d30379 0x224c0008279176e 0x46400e8241113e) (w 0x190c2cf82950cce 0x31c3a586bb120a 0x6337868d0016 0x159c44980e5110d))) (q (q (w 0xf4025848911f2 0xf542b280190002 0xc346800b0c4e 0x1894337800d113e) (w 0x79c05a8c048003 0x2bec4438ad103c6 0x3444980010a9e 0x3c31386250006)) (q (w 0x1c5c44f40018012 0x80200ac5570ab2 0x76001801b823e 0xa000c0090002) (w 0x6cc44940118022 0x19bc3468e410022 0x2222008c0090002 0x124c010c8951d5a)))) (q (q (q (w 0x241449d8b311326 0x22c15740258c52 0x3d5c138811f01a6 0x12541b8871a8057) (w 0x844bf84411ce6 0x24ec44a88891ad2 0xac4388021920a 0x1d7439e80250ace)) (q (w 0x74314859f07aa 0x3c00880010012 0xc7ab861c804b 0x8443d402b823e) (w 0x18a43ae873d10e2 0x942cf80130056 0x2400783d50002 0x6004801d0022))) (q (q (w 0x24000800d0fc5 0x76a000c0011832 0xd411280270316 0x2b42808d0b0a3e) (w 0x19bc34689050c86 0x1a3400586270c36 0x4bc09e84c50cde 0xc00080770482)) (q (w 0x161414985de8013 0xd140ab85810cfe 0x39c38281850316 0x147c2208035044a) (w 0x2b428085251a16 0x19bc34689050c86 0x189c30d80c70e5e 0x24337868d0016))))))) (q (q (q (q (q (q (w 0xa0403b813d0482 0x262cf80030002 0x23407785af033d 0x10e426e8705068a) (w 0x6dc3158a290a06 0xc30d8281015a 0x36000812f0012 0x13341f084e31505)) (q (w 0x1c141b6834f0c62 0x4ac02b88890882 0x2c48286fb0dba 0x1cbc00a866f0d1a) (w 0xf142498003018e 0x21ac30d80ad0eba 0xa04004800d0c56 0x92c004c5650002))) (q (q (w 0x13bc292400d8006 0x186c00f86270a02 0x2400684ad0002 0x2952004c0010c36) (w 0x4314800d8c4a 0xee426640098012 0xd3c4868b331296 0x46313886a801f)) (q (w 0x18aa004c0090009 0xd40e581bd0032 0x23bc4498d0b0482 0x15c1f04013827a) (w 0x124c24683f910d6 0x28a421c812b08f6 0x1b7428184dd071a 0x5630d89050dda)))) (q (q (q (w 0x12e42a885af04e1 0xf841a283f90a8e 0x21ac1c6812b1212 0x241436e80150226) (w 0x6dc313850309ba 0x24000812f0026 0xb3439b40138006 0x8940c2862b002b)) (q (w 0x29bc4498d0b0482 0x6609e866f0d1a 0xc00080090c4e 0x863398000803f) (w 0x3c31884550999 0x39e4382836d069e 0x110448286fb0dba 0xd1c356894a801f))) (q (q (w 0x134c533863109da 0x32d4007810f0156 0x1b742b288890882 0x1a3400589050df6) (w 0x1d7439e88710cde 0x6400f80170c36 0x400480030026 0x7c011801f10d6)) (q (w 0x86c0f4400b8006 0x18a44778a6f0392 0x24000800b0d36 0x18cc1c680428017) (w 0x186c495850100ae 0x842c88a28801f 0x2c0048001001e 0x68406c400f8006))))) (q (q (q (q (w 0x27c24982cd002a 0x14945c6876114aa 0x4ac495850114de 0x4e30d89050dda) (w 0x241437680970c3d 0x3c00986270c36 0xc00080090016 0x400780130022)) (q (w 0x26001800b0012 0x23bc32c8b390685 0x2c3e5862a8017 0x27541d483a30aa2) (w 0x447781ad0012 0x1457d801c801f 0x3e004800f0a9e 0x140c26e83a90299))) (q (q (w 0x2400180211452 0xa84000400f801e 0x18442cb8caa8023 0x98c0768881019e) (w 0x15242fa85fb0bfa 0x1d7439e82bf033e 0x186c2208705068a 0x134c01e815e8027)) (q (w 0x5648286fb1bde 0xd140098551033d 0x2b44ff87050926 0x110453788ef0502) (w 0xc48286ed0a4a 0x58c00780010c36 0x4e315800114de 0x110407084f114cd)))) (q (q (q (w 0x3c30d853d036e 0x107c1f740178002 0x3bc0e585af006a 0x1cf42a485fb04c6) (w 0x4440cf85510eba 0x11043828345002a 0xa0405680031112 0x24313800f0c36)) (q (w 0x50a00ac0130002 0x7a43cc8139102a 0x119457a4019826a 0x124c210855d0f12) (w 0x11e44038509013e 0x4ac1a2835d0e0a 0x110448286ed0012 0x245a00ec0010c36))) (q (q (w 0x152465585fb04c6 0x160c0cd8182803f 0x33c302801d003e 0x1cf431381e90272) (w 0x5400c84410eba 0x186c0078013002e 0x58c009c0050002 0x452a800114de)) (q (w 0x761208034802b 0x201c1a2891f007a 0x22ec3c2861b0842 0x6cc08f80ef0396) (w 0xc00c866f0d1a 0x5431380170026 0x2600780010012 0x243148001001a)))))) (q (q (q (q (q (w 0x21241b481ea8013 0x1f6c3e4805302ba 0x171c2c280030012 0x1a3439786db15ca) (w 0x3a4c3f086dd1276 0x2994482866f018e 0x447787d90c36 0x3600180090482)) (q (w 0x1f240f08d111ce5 0x430d80090fae 0x1a34029804f00aa 0x161448286dd0cde) (w 0x250c00682411d26 0x51400187e30fa6 0x3600480010fb2 0x2a007c16314dd))) (q (q (w 0x441d185510f96 0x447781ad13aa 0x14c42e388de8017 0x1342008c5e10db6) (w 0xa400883f90a5e 0x344454e84cf071a 0x9043ec87db0b3e 0x241449d86fb0dda)) (q (w 0xf5400180c70e5e 0x2400587d70882 0x1332008c0010c36 0x14ac23981e10736) (w 0xd1423f8eab015e 0x442a887e1033e 0x1f640a287c90502 0xc48286fb0dda)))) (q (q (q (w 0x2400587d70882 0x400780010c36 0x243f1800d0c56 0x3c7204005800a) (w 0x243ec8001000a 0x1f9431380091832 0xf401a40018012 0xbe4074825d0396)) (q (w 0x3fc1208bdd000b 0x2302004c0010006 0x52c0644005800a 0x4ac091897b0d16) (w 0x26004800b8002 0x36721806917e5 0x1a007c6250011 0x24ec6c88c2b0066))) (q (q (w 0x1e33786bb120a 0x2a8c3dd40118d8a 0x364433786bb0022 0x14442338bba8023) (w 0x1e0038b9516da 0x304003814d14ad 0x1a401980110a9e 0x28445904007801a)) (q (w 0x4a40348033000e 0x1e0068d910182 0x136c17c808d01d9 0x280435d84e3064a) (w 0x1c5eb8d910cde 0x4006800f0012 0x2f5c2b384830006 0x340078009000e))))) (q (q (q (q (w 0x3c44a80030002 0x85c64781f8800f 0x3608f81e9017e 0x1e00380010006) (w 0x2cfa008c0bf0001 0x189425f81790356 0x5a428883190672 0x21c09189d101f6)) (q (w 0x73402f844b0892 0x29347ab83a91676 0x36441ac401391f2 0x1e1200ac0b3036a) (w 0x14094823f00be 0x4001800f002a 0xdc770400f800e 0x60c1378ac9006a))) (q (q (w 0x323c07781cb01a6 0x47c01e805f0026 0x1894008812903d2 0x6c00480010006) (w 0x2c003800f0006 0x263138014800f 0x400381590246 0x1c00480008017)) (q (w 0xc00580690252 0x4001800d0002 0x2e0ac8bbe8013 0xc002862914a1) (w 0x2400080070016 0x18a400e81b2800b 0xf400180ef0396 0x48c09280070112)))) (w 0x80050256 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h55 h57 h59 h60 h61 h62 h73 h77 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2518385 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4018,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1103 82),Z2017,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,(R u18 Z1302 18),Z2198,Z3525⟩,⟨Z717,(R u62 (R u32 Z1504 32) 62),Z2357,Z3758⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),(R (R Z2645 u119 119) u123 123),Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4040,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1151 u31 31) u55 55),Z2046,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z517,Z4146,Z517,Z517⟩,(R (R Z1364 u31 31) u59 59),(R Z2249 u60 60),Z3579⟩,⟨(R (R Z772 u77 77) u111 111),(R u32 Z1623 32),(R u63 Z2399 63),Z3801⟩,⟨(R (R Z966 u67 67) u81 81),Z1877,Z2706,Z3934⟩⟩,⟨⟨⟨Z305,Z4060,Z305,Z305⟩,(R u32 Z1191 32),(R u57 Z2076 57),Z3335⟩,⟨(R u73 Z551 73),(R u32 Z1411 32),Z2273,Z3633⟩,⟨Z790,(R u98 Z1740 98),(R u128 Z2478 128),Z3841⟩,⟨(R u82 Z1009 82),(R u34 Z1924 34),Z2757,Z3955⟩⟩,⟨⟨⟨Z336,Z4106,Z336,Z336⟩,(R Z1234 u96 96),(R u98 Z2148 98),Z3462⟩,⟨Z622,(R Z1468 u31 31),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3691⟩,⟨Z821,Z1789,(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨Z1051,(R Z1982 u55 55),(R (R Z2883 u55 55) u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4024,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),Z2025,(R u128 Z3114 128)⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R Z4131 u60 60),(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u82 Z1319 82),(R Z2218 u111 111),Z3540⟩,⟨(R Z721 u77 77),(R u32 Z1514 32),Z2368,Z3763⟩,⟨Z924,(R u98 Z1840 98),Z2654,Z3919⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4044,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1156,Z2053,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,Z1375,Z2254,Z3591⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2446,Z3809⟩,⟨(R u18 Z971 18),Z1892,(R (R Z2724 u55 55) u61 61),Z3940⟩⟩,⟨⟨⟨Z310,Z4081,Z310,Z310⟩,(R u32 Z1199 32),(R u73 Z2097 73),Z3351⟩,⟨Z599,Z1428,Z2285,Z3642⟩,⟨Z795,Z1752,Z2488,Z3868⟩,⟨Z1021,(R u98 Z1938 98),(R u62 Z2768 62),Z3961⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4110,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u57 Z1242 57),(R u98 Z2160 98),Z3488⟩,⟨Z634,(R (R Z1473 u31 31) u61 61),(R u62 Z2332 62),Z3718⟩,⟨(R Z829 u96 96),Z1799,Z2598,Z3897⟩,⟨(R (R Z1070 u69 69) u81 81),Z1988,(R u128 Z2903 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),Z2034,(R Z3121 u123 123)⟩,⟨⟨(R u73 Z486 73),Z4136,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨Z726,Z1534,(R Z2381 u126 126),Z3774⟩,⟨Z937,Z1855,Z2679,Z3924⟩⟩,⟨⟨⟨Z287,Z4051,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z2058,Z3319⟩,⟨⟨(R Z536 u9 9),(R Z4163 u60 60),(R Z536 u9 9),(R Z536 u9 9)⟩,(R Z1391 u123 123),Z2258,Z3613⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),(R Z2456 u64 64),Z3829⟩,⟨(R u18 Z983 18),Z1905,(R (R Z2747 u119 119) u125 125),Z3945⟩⟩,⟨⟨⟨Z317,Z4088,Z317,Z317⟩,Z1211,(R u34 Z2122 34),Z3441⟩,⟨Z612,Z1440,(R Z2300 u61 61),Z3661⟩,⟨Z805,Z1765,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3877⟩,⟨Z1032,(R u98 Z1950 98),Z2789,Z3967⟩⟩,⟨⟨⟨Z382,Z4116,Z382,Z382⟩,(R u73 Z1264 73),Z2172,Z3495⟩,⟨(R Z643 u9 9),(R (R (R Z1496 u77 77) u95 95) u125 125),(R u62 Z2339 62),Z3725⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),(R (R Z2620 u55 55) u59 59),Z3904⟩,⟨(R u18 Z1077 18),(R Z2006 u111 111),(R u57 Z2922 57),Z3997⟩⟩⟩,⟨⟨⟨⟨Z185,Z4034,Z185,Z185⟩,Z1130,Z2042,(R u62 Z3197 62)⟩,⟨⟨Z497,Z4142,Z497,Z497⟩,Z1344,Z2230,Z3574⟩,⟨(R Z748 u31 31),(R (R Z1552 u96 96) u126 126),(R u63 Z2392 63),Z3793⟩,⟨Z950,Z1868,Z2692,Z3930⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4056,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1182,Z2064,Z3327⟩,⟨Z544,(R u32 Z1395 32),Z2267,Z3618⟩,⟨(R u32 Z785 32),(R u98 Z1735 98),Z2472,Z3833⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),(R Z2751 u125 125),Z3951⟩⟩,⟨⟨⟨Z322,(R Z4099 u60 60),Z322,Z322⟩,Z1218,(R u34 Z2132 34),Z3449⟩,⟨Z616,Z1452,(R (R Z2324 u77 77) u111 111),Z3680⟩,⟨Z812,Z1770,(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z1043,Z1962,Z2875,Z3972⟩⟩,⟨⟨⟨Z400,Z4120,Z400,Z400⟩,Z1288,(R Z2191 u59 59),Z3505⟩,⟨Z709,Z1500,Z2344,Z3738⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),Z2636,Z3909⟩,⟨(R u18 Z1088 18),Z2011,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4020,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1107 82),Z2019,Z3007⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z4127,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R u18 Z1303 18),Z2205,Z3531⟩,⟨(R Z718 u77 77),(R u62 Z1510 62),Z2359,Z3759⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1837 98),(R (R Z2646 u119 119) u123 123),Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4041,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1153 u31 31) u55 55),Z2047,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z518,(R Z4149 u60 60),Z518,Z518⟩,(R (R Z1366 u31 31) u59 59),Z2250,Z3582⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u63 Z2401 63),Z3803⟩,⟨(R (R Z967 u67 67) u81 81),Z1880,Z2719,Z3935⟩⟩,⟨⟨⟨Z307,Z4061,Z307,Z307⟩,Z1192,(R Z2086 u9 9),Z3337⟩,⟨(R u73 Z554 73),(R Z1418 u60 60),Z2275,Z3635⟩,⟨(R u32 Z791 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z2480 128),Z3854⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),(R u62 Z2761 62),Z3956⟩⟩,⟨⟨⟨Z346,Z4107,Z346,Z346⟩,Z1235,(R u98 Z2151 98),Z3463⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2329,Z3697⟩,⟨(R Z826 u96 96),(R (R Z1794 u67 67) u97 97),(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨Z1053,(R Z1983 u55 55),(R (R Z2884 u55 55) u64 64),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4025,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),Z2026,(R u128 Z3115 128)⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z4133,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),Z3542⟩,⟨(R Z722 u77 77),(R u62 (R u32 Z1515 32) 62),Z2370,Z3764⟩,⟨Z934,(R u98 Z1841 98),(R Z2671 u60 60),Z3920⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4045,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1158,Z2055,(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨⟨Z530,(R Z4156 u60 60),Z530,Z530⟩,(R Z1388 u95 95),Z2255,Z3594⟩,⟨Z777,(R (R u32 Z1632 32) u64 64),Z2448,Z3813⟩,⟨(R u18 Z972 18),(R (R Z1900 u69 69) u97 97),(R (R Z2726 u55 55) u61 61),Z3941⟩⟩,⟨⟨⟨Z314,Z4083,Z314,Z314⟩,(R u32 Z1200 32),(R u73 Z2103 73),Z3384⟩,⟨Z606,Z1429,Z2294,Z3644⟩,⟨(R u32 Z796 32),Z1754,(R u57 Z2499 57),Z3873⟩,⟨Z1023,(R u98 Z1942 98),Z2776,Z3963⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z4112 u60 60),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u57 Z1248 57),(R u98 Z2161 98),Z3489⟩,⟨Z638,Z1478,Z2333,Z3719⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),(R (R Z2615 u55 55) u59 59),Z3900⟩,⟨(R (R Z1072 u69 69) u81 81),Z1991,(R Z2908 u119 119),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),Z2039,(R u62 Z3194 62)⟩,⟨⟨(R u73 Z488 73),Z4137,(R u73 Z488 73),(R u73 Z488 73)⟩,Z1337,Z2223,Z3559⟩,⟨Z729,(R (R Z1548 u96 96) u126 126),(R u63 Z2385 63),Z3787⟩,⟨Z940,Z1860,Z2680,Z3926⟩⟩,⟨⟨⟨Z288,Z4053,Z288,Z288⟩,(R (R Z1179 u95 95) u119 119),Z2059,Z3321⟩,⟨(R u73 Z539 73),(R (R Z1392 u95 95) u123 123),Z2259,Z3614⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R Z2458 u64 64),Z3830⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),(R (R Z2748 u119 119) u125 125),Z3947⟩⟩,⟨⟨⟨Z318,Z4091,Z318,Z318⟩,Z1212,(R u34 Z2125 34),Z3445⟩,⟨Z613,(R Z1442 u96 96),(R Z2302 u61 61),Z3663⟩,⟨Z807,Z1766,Z2541,Z3878⟩,⟨Z1037,Z1955,(R Z2804 u126 126),Z3969⟩⟩,⟨⟨⟨Z383,Z4117,Z383,Z383⟩,(R u73 Z1267 73),Z2174,Z3496⟩,⟨Z671,(R (R (R Z1497 u77 77) u95 95) u125 125),(R u62 Z2341 62),Z3726⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),Z2623,Z3906⟩,⟨(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),(R u57 Z2932 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4036,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1132,Z2043,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z498,Z4143,Z498,Z498⟩,Z1349,Z2236,Z3575⟩,⟨(R Z749 u31 31),(R u32 Z1617 32),(R u63 Z2394 63),Z3794⟩,⟨Z952,Z1872,Z2696,Z3931⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4057,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1184 32),Z2065,Z3328⟩,⟨Z545,(R u32 Z1399 32),Z2268,Z3619⟩,⟨Z786,(R u98 Z1736 98),(R u128 Z2473 128),Z3835⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),(R (R Z2752 u119 119) u125 125),Z3952⟩⟩,⟨⟨⟨Z323,Z4103,Z323,Z323⟩,Z1224,(R u34 Z2134 34),Z3452⟩,⟨Z617,Z1453,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3684⟩,⟨Z814,Z1777,(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨Z1044,Z1965,Z2878,Z3973⟩⟩,⟨⟨⟨Z401,(R Z4122 u60 60),Z401,Z401⟩,(R u18 Z1290 18),(R Z2193 u59 59),Z3517⟩,⟨Z713,(R u32 Z1501 32),(R u62 Z2345 62),Z3739⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),(R (R Z2641 u119 119) u123 123),Z3910⟩,⟨(R u18 Z1089 18),Z2013,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4022,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1108 82),Z2020,(R (R Z3013 u121 121) u126 126)⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z4128,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R u18 Z1306 18),Z2211,Z3536⟩,⟨(R Z719 u77 77),(R u32 Z1512 32),Z2362,Z3761⟩,⟨Z917,(R u98 Z1838 98),Z2647,(R Z3916 u60 60)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4042,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1154 u31 31) u55 55),Z2051,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z519,(R Z4150 u60 60),Z519,Z519⟩,(R (R Z1367 u31 31) u59 59),Z2252,Z3587⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u63 Z2402 63),Z3805⟩,⟨(R (R Z969 u67 67) u81 81),Z1881,(R (R Z2721 u55 55) u61 61),Z3936⟩⟩,⟨⟨⟨Z308,(R Z4063 u60 60),Z308,Z308⟩,(R u32 Z1196 32),Z2091,Z3339⟩,⟨Z557,Z1423,Z2276,Z3639⟩,⟨(R u32 Z793 32),Z1746,(R u128 Z2481 128),Z3861⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R u62 Z2762 62),Z3957⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4108,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1236,(R u98 Z2152 98),Z3465⟩,⟨Z632,(R (R Z1470 u31 31) u61 61),Z2330,Z3706⟩,⟨(R Z827 u96 96),(R (R Z1795 u67 67) u97 97),Z2594,Z3895⟩,⟨Z1058,(R Z1984 u55 55),(R u128 Z2900 128),(R Z3979 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4026,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),Z2028,(R u128 Z3116 128)⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z4134,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u82 Z1325 82),(R Z2220 u123 123),Z3543⟩,⟨Z724,(R u62 (R u32 Z1516 32) 62),(R Z2376 u126 126),Z3765⟩,⟨Z935,Z1852,(R Z2673 u60 60),Z3922⟩⟩,⟨⟨⟨Z249,Z4046,Z249,Z249⟩,Z1167,Z2056,Z3317⟩,⟨⟨Z531,Z4158,Z531,Z531⟩,(R (R Z1389 u95 95) u123 123),Z2256,Z3595⟩,⟨Z778,(R u34 (R u1 Z1663 1) 34),Z2450,Z3823⟩,⟨(R u18 Z974 18),(R (R Z1901 u69 69) u97 97),Z2733,Z3943⟩⟩,⟨⟨⟨Z315,Z4085,Z315,Z315⟩,(R u32 Z1202 32),Z2117,Z3385⟩,⟨Z610,Z1430,(R Z2297 u61 61),Z3651⟩,⟨(R u32 Z797 32),Z1763,Z2511,Z3874⟩,⟨Z1025,(R u98 Z1944 98),Z2782,Z3964⟩⟩,⟨⟨⟨Z353,Z4114,Z353,Z353⟩,(R Z1256 u9 9),Z2166,Z3491⟩,⟨(R Z639 u9 9),(R (R Z1494 u77 77) u95 95),(R u62 Z2335 62),Z3722⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),(R (R Z2616 u55 55) u59 59),Z3901⟩,⟨(R (R Z1074 u69 69) u81 81),Z1997,(R u57 Z2920 57),Z3993⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z4030,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1126,Z2040,(R u62 Z3195 62)⟩,⟨⟨(R u73 Z489 73),(R Z4139 u60 60),(R u73 Z489 73),(R u73 Z489 73)⟩,Z1341,Z2224,Z3560⟩,⟨Z735,(R (R Z1549 u96 96) u126 126),(R u63 Z2388 63),Z3789⟩,⟨Z941,Z1866,Z2681,Z3928⟩⟩,⟨⟨⟨Z293,Z4054,Z293,Z293⟩,(R (R Z1180 u95 95) u119 119),Z2060,Z3323⟩,⟨(R u73 Z541 73),(R (R Z1393 u95 95) u123 123),Z2262,Z3615⟩,⟨(R u32 Z783 32),(R u34 Z1719 34),(R Z2459 u64 64),Z3831⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),(R Z2749 u119 119),Z3949⟩⟩,⟨⟨⟨Z319,Z4093,Z319,Z319⟩,Z1214,(R u34 Z2128 34),Z3446⟩,⟨Z614,(R Z1446 u96 96),Z2307,Z3665⟩,⟨Z808,Z1768,(R u34 (R u18 Z2551 18) 34),Z3879⟩,⟨Z1038,Z1958,(R Z2805 u126 126),Z3970⟩⟩,⟨⟨⟨Z385,Z4118,Z385,Z385⟩,(R u73 Z1273 73),Z2179,Z3498⟩,⟨Z694,(R (R Z1498 u77 77) u125 125),Z2342,Z3733⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),Z2624,Z3907⟩,⟨(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4038,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1135,Z2044,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R Z511 u66 66),Z4144,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1355,Z2241,Z3577⟩,⟨(R Z750 u31 31),(R u32 Z1618 32),(R u63 Z2396 63),Z3799⟩,⟨Z961,Z1874,Z2699,Z3932⟩⟩,⟨⟨⟨Z300,Z4058,Z300,Z300⟩,(R u32 Z1187 32),(R u57 Z2067 57),Z3331⟩,⟨Z548,(R u32 Z1400 32),Z2269,Z3620⟩,⟨(R u32 Z787 32),(R u98 Z1737 98),(R u128 Z2475 128),Z3837⟩,⟨(R u82 Z1007 82),(R u34 Z1918 34),Z2753,Z3953⟩⟩,⟨⟨⟨Z334,Z4104,Z334,Z334⟩,Z1227,(R u34 Z2137 34),Z3456⟩,⟨Z620,Z1455,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3686⟩,⟨Z816,Z1778,(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨Z1046,Z1971,(R (R Z2880 u55 55) u64 64),Z3974⟩⟩,⟨⟨⟨Z403,Z4124,Z403,Z403⟩,(R u18 Z1297 18),(R Z2195 u59 59),Z3521⟩,⟨Z715,(R u32 Z1502 32),Z2351,Z3749⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R (R Z2642 u119 119) u123 123),Z3911⟩,⟨(R u18 Z1094 18),Z2014,Z2965,(R Z4013 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4023,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u82 Z1109 82),Z2021,(R (R Z3016 u121 121) u126 126)⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z4129,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3538⟩,⟨(R Z720 u77 77),(R u62 (R u32 Z1513 32) 62),Z2364,Z3762⟩,⟨Z922,(R u98 Z1839 98),Z2653,Z3918⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4043,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1155 u31 31) u55 55),Z2052,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z522,Z4153,Z522,Z522⟩,Z1370,Z2253,Z3589⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2435,Z3806⟩,⟨Z970,Z1886,(R (R Z2722 u55 55) u61 61),(R Z3938 u60 60)⟩⟩,⟨⟨⟨Z309,Z4079,Z309,Z309⟩,(R u32 Z1197 32),(R u73 Z2094 73),Z3341⟩,⟨Z565,Z1424,Z2281,Z3641⟩,⟨(R u32 Z794 32),Z1751,(R Z2483 u111 111),Z3866⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R u62 Z2767 62),(R Z3959 u60 60)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4109,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u57 Z1239 57),(R u98 Z2154 98),Z3467⟩,⟨Z633,(R (R Z1471 u31 31) u61 61),Z2331,Z3716⟩,⟨(R Z828 u96 96),(R (R Z1796 u67 67) u97 97),Z2597,Z3896⟩,⟨Z1064,Z1985,(R u128 Z2902 128),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),Z2031,Z3117⟩,⟨⟨(R (R u73 Z455 73) u77 77),Z4135,(R (R u73 Z455 73) u77 77),(R (R u73 Z455 73) u77 77)⟩,(R u82 Z1331 82),(R (R Z2221 u111 111) u123 123),Z3546⟩,⟨Z725,Z1532,(R Z2380 u126 126),Z3773⟩,⟨Z936,Z1854,Z2678,Z3923⟩⟩,⟨⟨⟨Z261,(R Z4048 u60 60),Z261,Z261⟩,(R Z1176 u95 95),Z2057,Z3318⟩,⟨⟨Z532,(R Z4160 u60 60),Z532,Z532⟩,(R (R Z1390 u95 95) u123 123),Z2257,Z3596⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1666 1) 34),Z2453,Z3826⟩,⟨(R u18 Z981 18),(R (R Z1903 u69 69) u97 97),Z2745,Z3944⟩⟩,⟨⟨⟨Z316,Z4087,Z316,Z316⟩,Z1205,(R u34 Z2119 34),Z3424⟩,⟨Z611,Z1436,(R Z2299 u61 61),Z3654⟩,⟨Z804,Z1764,(R (R (R Z2538 u81 81) u97 97) u121 121),Z3875⟩,⟨Z1027,(R u98 Z1948 98),Z2783,Z3965⟩⟩,⟨⟨⟨Z380,Z4115,Z380,Z380⟩,Z1262,Z2170,Z3493⟩,⟨(R Z640 u9 9),(R (R Z1495 u95 95) u125 125),(R u62 Z2337 62),Z3724⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R (R Z2619 u55 55) u59 59),Z3902⟩,⟨Z1076,(R (R Z2005 u111 111) u119 119),(R u57 Z2921 57),Z3995⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4032 u60 60),Z184,Z184⟩,Z1129,Z2041,(R u62 Z3196 62)⟩,⟨⟨(R u73 Z491 73),Z4141,(R u73 Z491 73),(R u73 Z491 73)⟩,Z1343,Z2228,Z3572⟩,⟨(R Z747 u31 31),(R (R Z1550 u96 96) u126 126),(R u63 Z2390 63),Z3792⟩,⟨Z948,Z1867,Z2682,Z3929⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4055,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1181 u95 95) u119 119),Z2063,Z3325⟩,⟨(R u73 Z542 73),Z1394,Z2265,Z3617⟩,⟨Z784,(R u34 (R Z1729 u2 2) 34),(R Z2460 u64 64),Z3832⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),(R (R Z2750 u119 119) u125 125),Z3950⟩⟩,⟨⟨⟨Z320,Z4095,Z320,Z320⟩,Z1215,(R u34 Z2131 34),Z3447⟩,⟨Z615,Z1447,(R (R Z2323 u111 111) u125 125),Z3670⟩,⟨Z810,Z1769,(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨Z1039,Z1959,Z2859,Z3971⟩⟩,⟨⟨⟨Z392,Z4119,Z392,Z392⟩,(R (R Z1283 u81 81) u121 121),Z2185,Z3500⟩,⟨Z695,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u62 Z2343 62),Z3735⟩,⟨(R u82 Z906 82),Z1824,Z2630,Z3908⟩,⟨(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4039,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1141,Z2045,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,(R (R Z1363 u31 31) u59 59),(R Z2247 u60 60),Z3578⟩,⟨Z755,(R u32 Z1620 32),(R u63 Z2398 63),Z3800⟩,⟨(R (R Z964 u67 67) u81 81),Z1875,Z2700,Z3933⟩⟩,⟨⟨⟨Z302,Z4059,Z302,Z302⟩,(R u32 Z1190 32),(R u57 Z2070 57),Z3333⟩,⟨(R u73 Z550 73),(R u32 Z1406 32),Z2270,Z3632⟩,⟨(R u32 Z789 32),(R u98 Z1739 98),(R u128 Z2477 128),Z3839⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),(R u62 Z2755 62),Z3954⟩⟩,⟨⟨⟨Z335,Z4105,Z335,Z335⟩,(R Z1230 u96 96),(R u98 Z2145 98),Z3460⟩,⟨Z621,Z1464,(R (R Z2327 u77 77) u125 125),Z3688⟩,⟨Z818,Z1780,(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨Z1048,(R Z1979 u55 55),(R (R Z2881 u55 55) u64 64),Z3975⟩⟩,⟨⟨⟨Z404,Z4125,Z404,Z404⟩,(R u18 Z1299 18),(R Z2196 u59 59),Z3524⟩,⟨Z716,(R u32 Z1503 32),Z2356,Z3756⟩,⟨(R u82 Z912 82),(R u98 Z1829 98),(R Z2643 u119 119),Z3912⟩,⟨Z1100,Z2016,(R u62 (R u57 Z2971 57) 62),Z4017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
