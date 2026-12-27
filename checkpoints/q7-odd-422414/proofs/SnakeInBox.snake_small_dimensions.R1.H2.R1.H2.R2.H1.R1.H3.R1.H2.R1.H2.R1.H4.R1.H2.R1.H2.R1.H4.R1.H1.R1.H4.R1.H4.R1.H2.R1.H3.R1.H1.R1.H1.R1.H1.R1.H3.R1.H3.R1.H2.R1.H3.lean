import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2525002 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16643981413) (lf 90119) (lf 90119)) (lf 15637881001) (lf 123159329734800) (lf 3178789)) (node (lf 1187857) (lf 132503030849681) (lf 9298167940976811278492) (lf 3195235)) (node (lf 120407060603019) (lf 106115288604825) (lf 1135039063399366828) (lf 10939990040)) (node (lf 123705863954589) (lf 106115288670369) (lf 136905574121656) (lf 16912449571))) (node (node (lf 11275534473) (lf 1417261) (lf 16443482325) (lf 3457327)) (node (lf 3422740499) (lf 12550840499) (lf 15101198496) (lf 3285391)) (node (lf 51129237069837) (lf 1126003273486450858) (lf 1085498367919390896) (lf 95667980976156)) (node (lf 123708011454609) (lf 15302557900) (lf 139105067180253) (lf 119859250413626))) (node (node (lf 11476885643) (lf 8707709976289488486540) (lf 1126020867820175514) (lf 3408193)) (node (lf 954862087519248530) (lf 12416622771) (lf 16040878247) (lf 3309943)) (node (lf 1288046537603203086) (lf 68723839311901) (lf 2007157) (lf 105563719991326)) (node (lf 368681) (lf 7315497035) (lf 3260675) (lf 133053792796736))) (node (node (lf 25840603766799) (lf 26941189333009) (lf 123709890977949) (lf 3490127)) (node (lf 50029859676187) (lf 35737953443865) (lf 1630362445917470794) (lf 10939924496)) (node (lf 35736342749201) (lf 139100905971869) (lf 9298276040563618513076) (lf 12886237248)) (node (lf 11745435815) (lf 22414966798) (lf 3293461) (lf 133055537627226)))) (node (node (node (node (lf 1204363) (lf 16107044970) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 1745043) (lf 3309861)) (node (lf 114909770817679) (lf 106114751733905) (lf 53332555800609) (lf 3178857)) (node (lf 102815008776331) (lf 9150449853405299277976) (lf 16175194287) (lf 10201096216)) (node (lf 106113677910161) (lf 106115489988768) (lf 16980599003) (lf 11677491246))) (node (node (lf 1812062219) (lf 7315267629) (lf 53332287332377) (lf 3277107)) (node (lf 12013707411) (lf 12550824083) (lf 827491) (lf 3482023)) (node (lf 121506840682651) (lf 1548349) (lf 7852679267) (lf 119857237147676)) (node (lf 8265006124671624741008) (lf 5973286921) (lf 139104664395965) (lf 12483117114))) (node (node (lf 1155085) (lf 1360113478899384334) (lf 68725987057755) (lf 3522881)) (node (lf 1253401) (lf 12685090997) (lf 1908841) (lf 3187075)) (node (lf 10738720922) (lf 106115557187741) (lf 68727597867093) (lf 10604027934)) (node (lf 1417379) (lf 7315496973) (lf 3416479) (lf 15033172035))) (node (node (lf 2080497675) (lf 62125695688721) (lf 121510733389981) (lf 3473755)) (node (lf 50029859659795) (lf 12953526453) (lf 1941613) (lf 9664225296)) (node (lf 35736342732825) (lf 9298010295745849426076) (lf 991347) (lf 15033172003)) (node (lf 3288670247) (lf 6510223433) (lf 3244315) (lf 15369764960)))) (node (node (node (node (lf 1543626759) (lf 133057014022256) (lf 1543626759) (lf 1543626759)) (lf 90067113590792198824411146) (lf 133055538430098) (lf 3309863)) (node (lf 6493974569610265067656) (lf 7084346957107568115856) (lf 1585320401323098144) (lf 3359083)) (node (lf 120409073868939) (lf 1414163272303001642) (lf 1657386792527921200) (lf 15369175064)) (node (lf 106113677893785) (lf 598083) (lf 16846119099) (lf 15369355310))) (node (node (lf 5033385995) (lf 12684992683) (lf 1794139) (lf 3391803)) (node (lf 1466515) (lf 8929061900174174208146) (lf 1876195) (lf 3391859)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 16846332147) (lf 131951865233436)) (node (lf 417827) (lf 7181393995) (lf 1139548160517701820) (lf 138550948364346))) (node (node (lf 95118293049483) (lf 1071953480082866318) (lf 53332555767837) (lf 3227973)) (node (lf 87971199090824) (lf 12349489318) (lf 13282196222757233557544) (lf 3416479)) (node (lf 1318945) (lf 103916399599773) (lf 139104933028083) (lf 133051511095326)) (node (lf 1876137) (lf 15906513101) (lf 3383707) (lf 16241279043))) (node (node (lf 87420906365067) (lf 106114751783085) (lf 139103322218701) (lf 3318163)) (node (lf 85232590957988797898440714) (lf 12953526425) (lf 110016382146554406048989228) (lf 9664544784)) (node (lf 53330676293661) (lf 35738221944865) (lf 8121131097) (lf 868387)) (node (lf 7046832169) (lf 7583965201) (lf 3490077) (lf 136354475212896)))) (node (node (node (node (lf 22541666230281) (lf 138554706460786) (lf 22541666230281) (lf 22541666230281)) (lf 102815948431499) (lf 7852433429) (lf 3309867)) (node (lf 7674638256168252833928) (lf 8855301943827363070096) (lf 123709890896033) (lf 3539307)) (node (lf 8043618171440365453450) (lf 138001394393267) (lf 132507057856689) (lf 136349643374616)) (node (lf 123708011454621) (lf 11953940565911115726914) (lf 1711436585663037532) (lf 136351119769646))) (node (node (lf 11476770955) (lf 11879686285) (lf 190221619118106) (lf 3277117)) (node (lf 86321931657363) (lf 4094107701) (lf 1958121) (lf 3162487)) (node (lf 1302559) (lf 35738221977629) (lf 138005018599603) (lf 10603487262)) (node (lf 1466531) (lf 120410282221707) (lf 3162371) (lf 12885729344))) (node (node (lf 112710479126669) (lf 35737416622125) (lf 105181121517887267174711324) (lf 3195211)) (node (lf 1269787) (lf 1458342) (lf 136905372803241) (lf 3383707)) (node (lf 53328528793629) (lf 139101174472885) (lf 139104664576181) (lf 11678277678)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 3457297) (lf 14630559834))) (node (node (lf 86871083442314) (lf 97318524493969) (lf 139103053652125) (lf 3490145)) (node (lf 120407194837147) (lf 16711622809) (lf 139104396091565) (lf 138548129792016)) (node (lf 53330676293649) (lf 1441187618913386528) (lf 8120901689) (lf 16241279011)) (node (lf 11342766217) (lf 123709085556881) (lf 3440927) (lf 16107044965))))) (node (node (node (node (node (lf 155655) (lf 16644874360) (lf 155655) (lf 155655)) (lf 8560118009301034123400) (lf 131955422757008) (lf 3195173)) (node (lf 82209907429036952849072140) (lf 106114751766673) (lf 9298154428528259072156) (lf 3260771)) (node (lf 120409073885339) (lf 136902151184553) (lf 1080994217999302828) (lf 95667712540696)) (node (lf 88521357598865) (lf 869298094524989600) (lf 16712106168) (lf 16912769148))) (node (node (lf 1138699) (lf 4094009387) (lf 14832803989) (lf 3506479)) (node (lf 3422773267) (lf 12148170899) (lf 1859683) (lf 3375473)) (node (lf 85837127663781805736280084) (lf 1126003273486450842) (lf 1085498367650955440) (lf 102265050841116)) (node (lf 7084274890716363292816) (lf 5973352521) (lf 139105067180221) (lf 123157785346106))) (node (node (lf 13624369291) (lf 1433647) (lf 1810525) (lf 3440961)) (node (lf 17044108140563) (lf 12685058227) (lf 1859751) (lf 3342711)) (node (lf 88521357615247) (lf 95509714816837451367415836) (lf 68727597867123) (lf 10603749406)) (node (lf 434217) (lf 7315529805) (lf 3293443) (lf 136352327729216))) (node (node (lf 2080514063) (lf 62125695688745) (lf 139103053766869) (lf 3539279)) (node (lf 50029725442067) (lf 66524816023593) (lf 1630362445917470762) (lf 95667175669776)) (node (lf 53328528793617) (lf 139100905906333) (lf 9150688575524852891828) (lf 1335363)) (node (lf 1384615) (lf 1712209) (lf 3162391) (lf 136354072559706)))) (node (node (node (node (lf 1335435) (lf 16241279082) (lf 1335435) (lf 1335435)) (lf 32438747488267) (lf 1990875) (lf 3326245)) (node (lf 114910844559503) (lf 132504104607913) (lf 53332555735073) (lf 3211625)) (node (lf 120407194820747) (lf 1531963) (lf 1958063) (lf 119856968712216)) (node (lf 123705863954577) (lf 106115221553312) (lf 16980598971) (lf 119858445107246))) (node (node (lf 2885804043) (lf 7315365933) (lf 66526963769417) (lf 3309875)) (node (lf 1220755) (lf 16308986035) (lf 860261) (lf 3506545)) (node (lf 121508719730843) (lf 35738222026805) (lf 7852679219) (lf 123155772080156)) (node (lf 8265006124671490523280) (lf 7047028745) (lf 1139548161054703836) (lf 131953878499386))) (node (node (lf 9887797121270329483274) (lf 1360112928808026126) (lf 53332555816989) (lf 3547567)) (node (lf 48929945346057) (lf 16443187381) (lf 66528037642313) (lf 3219847)) (node (lf 87971601793166) (lf 139101174472891) (lf 68727597867061) (lf 15369224222)) (node (lf 1482915) (lf 14027432139) (lf 3482023) (lf 1876035))) (node (node (lf 25840603750407) (lf 62126769446957) (lf 139103053766813) (lf 3490139)) (node (lf 32437673615371) (lf 12416622745) (lf 68727060930667) (lf 119856431841296)) (node (lf 53328528777241) (lf 9298023808193998979228) (lf 25099698290) (lf 15033720928)) (node (lf 3825541159) (lf 7583965257) (lf 3277083) (lf 15033253984)))) (node (node (node (node (lf 2617368583) (lf 136355548954736) (lf 2617368583) (lf 2617368583)) (lf 90068884532266470469812234) (lf 1744981) (lf 3326247)) (node (lf 7674566190327676371080) (lf 8855234388183685070992) (lf 1585320401323032608) (lf 3391851)) (node (lf 8043492070650799079562) (lf 1414163272303001626) (lf 1657386792527724592) (lf 10201415704)) (node (lf 123705863938201) (lf 630851) (lf 1135045111048782010) (lf 11677810734))) (node (node (lf 5033517067) (lf 11611234445) (lf 190221686366282) (lf 3473723)) (node (lf 15944596496403) (lf 1482805) (lf 1908965) (lf 3228021)) (node (lf 8117414157133615939724) (lf 68723570860085) (lf 138005152948403) (lf 133051376877596)) (node (lf 811043) (lf 6107521035) (lf 1139544861982818492) (lf 12885450816))) (node (node (lf 112710479093899) (lf 1071953480082833550) (lf 68725987057741) (lf 3260741)) (node (lf 101165808427156) (lf 1507506) (lf 16712081641) (lf 3473789)) (node (lf 18144022470681) (lf 139100906021037) (lf 136905641320661) (lf 136350046027806)) (node (lf 1482925) (lf 14027432077) (lf 3244301) (lf 16643981379))) (node (node (lf 96216999387275) (lf 97318524526737) (lf 123709890863261) (lf 3375457)) (node (lf 87421711769747) (lf 16711688377) (lf 110016824868412175078228012) (lf 131951059927056)) (node (lf 35736342700049) (lf 35737953509409) (lf 8121131065) (lf 1335402)) (node (lf 7046897705) (lf 62128917192781) (lf 3522845) (lf 138553498501216)))) (node (node (node (node (lf 40133852274697) (lf 138555109113976) (lf 40133852274697) (lf 40133852274697)) (lf 102816082649227) (lf 1810645) (lf 3326251)) (node (lf 1204243) (lf 1466419) (lf 15101296848) (lf 3244397)) (node (lf 8043618172539877081226) (lf 138001394393259) (lf 132507057660081) (lf 138548666662936)) (node (lf 106113677861009) (lf 1745101) (lf 1711436585663037500) (lf 138550143057966))) (node (node (lf 10403045515) (lf 15906250925) (lf 16846135515) (lf 3326269)) (node (lf 99516339658901) (lf 7852204085) (lf 16040927399) (lf 3211639)) (node (lf 1288047087694594070) (lf 68723839311925) (lf 16846315699) (lf 10940039198)) (node (lf 1859747) (lf 14631403723) (lf 3187075) (lf 15369502784))) (node (node (lf 112711552966797) (lf 26941189365777) (lf 123709890978005) (lf 3359055)) (node (lf 17044376608787) (lf 1515577) (lf 1117024664621449384) (lf 83572547584016)) (node (lf 18144022437905) (lf 106115557073053) (lf 139104933028053) (lf 12482723875)) (node (lf 1368103) (lf 22415016010) (lf 3490065) (lf 15369715802))) (node (node (lf 95667176464522) (lf 132503030849705) (lf 9298167940976811344076) (lf 3514795)) (node (lf 102814874558611) (lf 106115288703129) (lf 132507057627309) (lf 85772107743256)) (node (lf 88521357631641) (lf 1441187618644951072) (lf 13872496542763149099064) (lf 16241680498)) (node (lf 12416589993) (lf 132505178579089) (lf 3473695) (lf 16108003440))))) (node (node (node (node (node (lf 548871) (lf 16912449637) (lf 548871) (lf 548871)) (lf 1400875) (lf 1794261) (lf 3227941)) (node (lf 82209907429036952849072136) (lf 132504104607917) (lf 1843297) (lf 3309923)) (node (lf 102815008776339) (lf 136902151184537) (lf 1135037413527748780) (lf 102264782405656)) (node (lf 106113677910169) (lf 106115490054320) (lf 16712007864) (lf 102266258800686))) (node (node (lf 1006739467) (lf 7315234859) (lf 16443416725) (lf 3522863)) (node (lf 10109040946669330530323) (lf 16308936883) (lf 13060808269526108487714) (lf 3408241)) (node (lf 85837127663781805736280076) (lf 1126003273486385306) (lf 1085497268139327664) (lf 105563585773596)) (node (lf 8264866511433774596240) (lf 7047094345) (lf 139105067049149) (lf 12483076154))) (node (node (lf 13624500363) (lf 1360113478899417126) (lf 53332555817045) (lf 3473729)) (node (lf 17044108140551) (lf 12148170901) (lf 1958055) (lf 3424633)) (node (lf 87971601793166) (lf 106115557187765) (lf 68727329415253) (lf 119857371365406)) (node (lf 10773348927599370633250) (lf 5436448781) (lf 3326211) (lf 138551351017536))) (node (node (lf 3154255887) (lf 35737416622097) (lf 121510733455517) (lf 3359067)) (node (lf 50031738724379) (lf 66524816023577) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 53330676293663) (lf 7084401006900703232156) (lf 9298262528114529304756) (lf 14630469667)) (node (lf 1433767) (lf 6510223437) (lf 3211543) (lf 138553095848026)))) (node (node (node (node (lf 1335443) (lf 16643981418) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 1794195) (lf 3162407)) (node (lf 114910844559501) (lf 132503030800529) (lf 53332287299617) (lf 3309929)) (node (lf 120409073901723) (lf 33539064422427) (lf 1974385) (lf 123155503644696)) (node (lf 123708011454623) (lf 614467) (lf 16846315739) (lf 123156980039726))) (node (node (lf 5033287691) (lf 7315234829) (lf 53332287234073) (lf 3211577)) (node (lf 12013756563) (lf 16308920467) (lf 893029) (lf 3539313)) (node (lf 6936696433977169445004) (lf 35738222026797) (lf 7718330419) (lf 15369207836)) (node (lf 319523) (lf 1663051) (lf 1139548161054703804) (lf 133053390143546))) (node (node (lf 86321394720907) (lf 96218744414351) (lf 68725718605853) (lf 3178821)) (node (lf 48932092846103) (lf 16443220149) (lf 66528037642281) (lf 3375485)) (node (lf 10738720910) (lf 103916399665309) (lf 112434528969722038816768052) (lf 10604068894)) (node (lf 1417385) (lf 14832738507) (lf 3514795) (lf 868419))) (node (node (lf 2080497671) (lf 62126769446953) (lf 139103322218709) (lf 3539291)) (node (lf 50029859659787) (lf 16711622837) (lf 62129722712141) (lf 123154966773776)) (node (lf 35736342732817) (lf 1581121) (lf 2039929) (lf 1876003)) (node (lf 7046766631) (lf 7584096337) (lf 3293467) (lf 131956428636256)))) (node (node (node (node (lf 2617434119) (lf 138554572243056) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 6241853525) (lf 3162411)) (node (lf 7674638247921714299016) (lf 8855301943827497320592) (lf 1585320401054597152) (lf 3457387)) (node (lf 8043618172539944263826) (lf 1414163272302936090) (lf 1657386792259289136) (lf 131951596797976)) (node (lf 106113677893777) (lf 696387) (lf 2072701) (lf 131953073193006))) (node (node (lf 9597722763) (lf 15906218155) (lf 190221686366234) (lf 3506491)) (node (lf 29138736029715) (lf 3825639475) (lf 1941733) (lf 3309941)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 134706483716275) (lf 136349911810076)) (node (lf 1368227) (lf 7181262859) (lf 2056431) (lf 119859653066816))) (node (node (lf 112711552835723) (lf 1071952929991475342) (lf 53332555702301) (lf 3293509)) (node (lf 101165338624136) (lf 12349489318) (lf 16175145129) (lf 3506557)) (node (lf 18144022470673) (lf 139100906021021) (lf 136905641320629) (lf 138549069316126)) (node (lf 1876141) (lf 15906611405) (lf 3293453) (lf 16912449603))) (node (node (lf 96217938927759) (lf 132503030849709) (lf 139103322218653) (lf 3408225)) (node (lf 87421711769739) (lf 12416524441) (lf 110016824881924623227781164) (lf 133050571571216)) (node (lf 53328528744465) (lf 1441187618913452080) (lf 8121032793) (lf 16107044899)) (node (lf 11879653543) (lf 62128917192721) (lf 3359007) (lf 868453)))) (node (node (node (lf 92919001391241) (lf 783720904639398026) (lf 2007253) (lf 3359023)) (node (lf 1543675923) (lf 63225878437907) (lf 15101296800) (lf 3260781)) (node (lf 1286173) (lf 138001260109979) (lf 1085498367919587536) (lf 86871887822876)) (node (lf 123705863905425) (lf 1876173) (lf 1711436585662906428) (lf 105565599039546))) (node (node (lf 11476787339) (lf 15906349229) (lf 14832853147) (lf 3350935)) (node (lf 117108525703317) (lf 7852236853) (lf 1908903) (lf 3252619)) (node (lf 1288047087694594062) (lf 35738221912093) (lf 16309313715) (lf 95668115193886)) (node (lf 368675) (lf 1679437) (lf 3195139) (lf 12885770304))) (node (node (lf 1171471) (lf 62125695688749) (lf 123709890977997) (lf 3408207)) (node (lf 17044376608779) (lf 35737953542169) (lf 59930564976683) (lf 85771570872336)) (node (lf 35736342749209) (lf 139101174472877) (lf 139104933028021) (lf 12483584058)) (node (lf 1324080283297005574) (lf 183623811153934) (lf 3522833) (lf 14630600794))) (node (node (lf 95668115996815) (lf 106114751783057) (lf 8265136760400524181660) (lf 3539297)) (node (lf 120407060603027) (lf 136902151184565) (lf 139104127393965) (lf 86871619387416)) (node (lf 88521357631633) (lf 106115557171377) (lf 136905641238713) (lf 16643981347)) (node (lf 15637815465) (lf 132506252353681) (lf 3490079) (lf 16241279077))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16913309820) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747504683) (lf 1990869) (lf 3260709)) (node (lf 82209907429036952849055752) (lf 132503030833297) (lf 53332555800657) (lf 3342691)) (node (lf 120407194820755) (lf 136901614182553) (lf 1974511) (lf 105563317338136)) (node (lf 123705863954585) (lf 106115490054304) (lf 16980599027) (lf 105564793733166))) (node (node (lf 2885787659) (lf 4094042157) (lf 66526963769429) (lf 3162419)) (node (lf 10403094675) (lf 133603213615283) (lf 133056209641634) (lf 3457393)) (node (lf 85837127663781805736230924) (lf 1126002723126591642) (lf 1990771) (lf 10469531676)) (node (lf 8265006124671624773784) (lf 7047159881) (lf 139104664527037) (lf 15369453626))) (node (node (lf 7453250302387237781643) (lf 1360113478899417102) (lf 53332555817037) (lf 3506497)) (node (lf 1252013892092182534) (lf 16443154611) (lf 130857454813350) (lf 3449251)) (node (lf 87971601793166) (lf 106115557187757) (lf 68727329415221) (lf 123155906297886)) (node (lf 1384611) (lf 7315628109) (lf 3350935) (lf 14630469699))) (node (node (lf 25840603750411) (lf 62126769446959) (lf 139103053766861) (lf 3391835)) (node (lf 32437673615379) (lf 11511308765289616048152) (lf 1630361895557480490) (lf 105562780467216)) (node (lf 18143888220177) (lf 9298023808194401697964) (lf 9298276040562678857908) (lf 14631067738)) (node (lf 1384489) (lf 7583965261) (lf 3293463) (lf 15033213024)))) (node (node (node (node (lf 10872832138) (lf 16912449642) (lf 10872832138) (lf 10872832138)) (lf 58827026554891) (lf 1990803) (lf 3211559)) (node (lf 114910844690577) (lf 132504104607889) (lf 1585320401323098192) (lf 3342697)) (node (lf 120409073868947) (lf 32439015923739) (lf 1657386792527921232) (lf 10201374744)) (node (lf 88521223381137) (lf 811075) (lf 16846315707) (lf 11677769774))) (node (node (lf 2885902347) (lf 11879686315) (lf 66526963769369) (lf 3359035)) (node (lf 1269907) (lf 133603213598867) (lf 958565) (lf 3359091)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 1666395641519816754) (lf 10469851164)) (node (lf 352291) (lf 7181279307) (lf 1139548161054572732) (lf 136351925076026))) (node (node (lf 95117487743115) (lf 1071953480082866342) (lf 68725987057749) (lf 3195205)) (node (lf 48932092846089) (lf 12416606375) (lf 13282160193960214593576) (lf 3391869)) (node (lf 10671571086) (lf 139100906021045) (lf 112434676557187076642734132) (lf 131951999451166)) (node (lf 1482921) (lf 14832771277) (lf 3547567) (lf 16107044931))) (node (node (lf 3154370575) (lf 62126769446929) (lf 123709890928797) (lf 3244381)) (node (lf 50031738740763) (lf 12953526441) (lf 68726792478765) (lf 15369109520)) (node (lf 53328528777233) (lf 35738222010417) (lf 8121131113) (lf 1876131)) (node (lf 3825606697) (lf 6510223377) (lf 3391773) (lf 133055940280416)))) (node (node (node (node (lf 13745036271623) (lf 136355683172466) (lf 13745036271623) (lf 13745036271623)) (lf 96218878664843) (lf 7852466261) (lf 3244331)) (node (lf 7674638256168252850316) (lf 8855301943827497287824) (lf 12986944727638820388896) (lf 3506539)) (node (lf 8043618172539944263818) (lf 1414162721943142426) (lf 132507057856721) (lf 133051108442136)) (node (lf 123705863938193) (lf 630857) (lf 68726792364093) (lf 133052584837166))) (node (node (lf 10403029131) (lf 12685025453) (lf 1558296054712582170) (lf 3522875)) (node (lf 10182981059645284720658) (lf 4094074931) (lf 2007269) (lf 3342709)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 16443662515) (lf 138548935098396)) (node (lf 1400995) (lf 99740291233316286277107722) (lf 2048238) (lf 123158187999296))) (node (node (lf 95118293082253) (lf 1450033) (lf 68725987057693) (lf 3342661)) (node (lf 101165808427144) (lf 1507494) (lf 16712016041) (lf 3539325)) (node (lf 35736342749213) (lf 106115557138589) (lf 139104664576213) (lf 11677319203)) (node (lf 1876149) (lf 14832738445) (lf 3375377) (lf 123159932829786))) (node (node (lf 96217938911371) (lf 106114751783081) (lf 139103053717661) (lf 3473761)) (node (lf 102815008792731) (lf 16711622825) (lf 139104396091597) (lf 136349106503696)) (node (lf 53330676293657) (lf 1441187618913452064) (lf 8121032761) (lf 16107462768)) (node (lf 12416524455) (lf 132506252353741) (lf 3408159) (lf 1876074)))) (node (node (node (lf 11275468937) (lf 837764100167843978) (lf 1745045) (lf 3408175)) (node (lf 1812127763) (lf 11289920812058490978322) (lf 123709823778976) (lf 3342701)) (node (lf 33537051025421) (lf 846779546229620890) (lf 1085498367919587504) (lf 10940022812)) (node (lf 123708011454617) (lf 1876181) (lf 1711436585126035516) (lf 12482797626))) (node (node (lf 13624270987) (lf 15906218125) (lf 16846119115) (lf 3375425)) (node (lf 954862087250813074) (lf 7852171285) (lf 1958115) (lf 3277175)) (node (lf 1288047087694561294) (lf 68723839311917) (lf 1126034063570518194) (lf 102265185058846)) (node (lf 434211) (lf 5436448843) (lf 3227907) (lf 131954281152576))) (node (node (lf 1140973575) (lf 35737416622121) (lf 139103322218715) (lf 3457359)) (node (lf 32437673631771) (lf 66524816023605) (lf 58830516477995) (lf 86871082516496)) (node (lf 53328528793625) (lf 139101174472861) (lf 136905641074869) (lf 12885426211)) (node (lf 11745435815) (lf 22415015950) (lf 3424531) (lf 131956025983066))) (node (node (lf 95668115988618) (lf 132504104607919) (lf 9298167940976811344028) (lf 3162467)) (node (lf 102814874558603) (lf 136901614280857) (lf 1135039063399366860) (lf 10200834072)) (node (lf 106113677910173) (lf 106115557171361) (lf 16712106216) (lf 16644333688)) (node (lf 12416524425) (lf 131956429430988) (lf 3522847) (lf 16242221170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x207637682690f19 0x1e1a40fc4ad09e5 0x1b9a410c26904de 0x208e41086e304ce) (w 0xb4a412c3ed07b5 0x1b642fa48278a6e 0x18fa415c63f1053 0x20ac1bc482d8db2)) (q (w 0x1fb42178714905f 0x3bc09d48319026 0x19262e786489067 0x1734323483586f6) (w 0xc8a41bc5fd06f6 0x1b1c362483981b2 0x20ee07787a28d8b 0x125241ec6d90c39))) (q (q (w 0x20a4339483f82ca 0x18ba421c13f1083 0x2116339862f8db2 0x71432a86710c11) (w 0x5e424a48478732 0x212e416861c9093 0x1a8a426c2db05a5 0x173c2ff484f8db2)) (q (w 0x194435e869a8bff 0x176a279c39909e6 0x1a8a2edc6ab0cf6 0x99c1bd4851907a) (w 0x1f7c225873090a7 0x188435485fa90ab 0x2166197873090af 0x91a42dc0ef0279)))) (q (q (q (w 0x1cf439f885d841a 0x5940b086ec90bf 0x6e4157800e90c3 0x218e0c5814c855f) (w 0xa7c30086c90c4d 0xcc41ba4627838a 0x219e165856690cb 0x21a62a583330b35)) (q (w 0x16d429183d10a3d 0x98c266851090d7 0x21be26285b690db 0x20e2438c8570279) (w 0x17ec1bb813d0652 0x18842e885cb0c7e 0x8d42d6461d8c3a 0x18bc31f48398462))) (q (q (w 0x21d60c6814c90e7 0x1ed43db845f0f89 0x21e60f284c690ef 0x4fa43dc5890b6d) (w 0x19d243ec3791056 0x1cf243fc6cf0da2 0x61c0a448818292 0x1e6c03b800e9107)) (q (w 0x174436648858f06 0x222633d8678910f 0x2236249888b8c8e 0x1aa432f488f86f2) (w 0x2246145838a8cbf 0x224e311867b0cc1 0x124a443c8870be9 0x1b4432048959082))))) (q (q (q (q (w 0x40400748978d9e 0x1b6433240fd81fa 0x18d244dc6731133 0x1b44318489d8b9a) (w 0x19aa450c5f7113f 0x3f43d0489d913a 0x1d9c00740fd8eba 0x40c07d80ff0ecf)) (q (w 0x226436640fd81fa 0x22963c1800e9147 0x3a3b0c761001d 0x1d74007476b8ed6) (w 0x11c423683a08ebb 0x22a64458378914f 0x924310c5cb0c41 0xd942d648ab8c8a))) (q (q (w 0x7540eb84b5096e 0x45c0048114915b 0x45e3b7800e822b 0x213c2fa476f8742) (w 0x14542e786ac8beb 0x22c62e78624915f 0x79416c48b38492 0x22de28585b6916b)) (q (w 0x1b3a45cc4670741 0x17342fe46cf8da2 0x18b436586028bfb 0x19e424948bb838a) (w 0x9c40ec48bd8b9a 0x23063268398917f 0x230e25a84b70b59 0x1e0e403878303b1)))) (q (q (q (w 0x171e0e285c70c15 0x952305c5910b6d 0x2b4167800f0076 0x231610a83250642) (w 0x52a463c58b0b6d 0x4140a448c980ee 0x23362a885829197 0x22fa467c86f05b1)) (q (w 0x12dc29f48bf84ee 0xc9a469c4b111a3 0x20f433948d5807a 0xb6246cc24911af) (w 0x1d9a46dc1b50372 0x23760868109020a 0x42446fc077029d 0x1f0c2b487c091c3))) (q (q (w 0x125e43f849691c7 0xde2472c5510a7d 0x41c0a448e79156 0x23ae36c865a91d3) (w 0x23be1ef88ed8ce6 0x2052478c6d10ccd 0x15442bf48f389a6 0x23de32f85fa91eb)) (q (w 0xa141c448f987be 0xb4247ec35d11f7 0xf7a47fc1b50372 0x173631185cd0cc2) (w 0x11a330c2c305a1 0x24061e6845d022a 0x23fc0f28661117d 0x22fe0f282548cc3)))))) (q (q (q (q (q (w 0x23fe198832f0e6d 0x240e399832f0f59 0x241639083410f35 0xb9a483c837027d) (w 0x242640088bb9176 0x3a485c759001d 0xb1406048db91b6 0x1cac07087d68183)) (q (w 0x243e10d8250921b 0x24461248857027d 0x244e23c83630269 0x14ce16385330561) (w 0x24561a282a10641 0x245e25984b70b01 0x1f5a48cc5cb0d4d 0x246e39587f3089a))) (q (q (w 0xc52348c6d90d21 0xdea48ec337041a 0x22ac1bd491f84ca 0xe401e80909243) (w 0x1abe36c86ae8073 0xdda36cc17b0291 0xda2491c59d112e 0x12d428249258592)) (q (w 0xb041648322924f 0xddc43983129253 0x24b636485b89257 0x24be0e280070c02) (w 0x1ac2104c209041e 0x83412546b18da2 0x91c42583789263 0x16ec2dc80069267)))) (q (q (q (w 0x16ee36786a48b73 0x187a49ac1070ed5 0x24e631889378da2 0x1e62439c8730629) (w 0x18da49dc7af041a 0x18bc36645cf8b9e 0x196e427865a8c6f 0x172e35385cb0c89)) (q (w 0x1a52353c4631171 0x22e6319884f8d52 0xc5249ec20d09c9 0x1a4a45cc4e51172) (w 0x146c281493f8da2 0xca431883148a37 0x214412345c98b92 0x1a4e49b86928c63))) (q (q (w 0x1bca428c4210b61 0x99c49bc79504ca 0x208c49b49418486 0x250e275859e926f) (w 0x144a4a2c5b10f89 0x11741d0494789d6 0x252e19b87249293 0xb624a6c0af0231)) (q (w 0x734184494f8536 0x254e106879c92a3 0x15fc2c282cb0ac9 0x116e22d894892ab) (w 0xa5614b81cd0529 0xa5e26485410afd 0x18924a4c4c90b09 0x1c040074625915e))))) (q (q (q (q (w 0x1744366859e8e03 0x1c496864c8ba3 0xb342b3464d8732 0x106c24e48af8b52) (w 0x71e0e3800e925b 0x255e2bf84b712a9 0xb624acc0710295 0xf3c24e495b8556)) (q (w 0xaac193495d8942 0xd1c192495f8b6a 0x8dc1c349618b6a 0x62c0a549638716) (w 0x22a4248496580e2 0x11fc1cd848092cf 0x12061fa849488ff 0x160a4b4c67b0d55))) (q (q (w 0x2524b5c57f0402 0x9424b6c3cf07ae 0x2104248496f84fa 0x25ce36885f692e3) (w 0x158a4bac34106ed 0x100a4bbc2c70a6e 0xe6c24d849d032e 0x14161ea850492f3)) (q (w 0x10cc2e8c5d10cc9 0x25f6145851e92f7 0xfb41ee88ed091d 0x260627584e092ff) (w 0x148a4c1c1ff0041 0x6441c3498589a6 0x199e4b98666930f 0x10da4b9c3f70741)))) (q (q (q (w 0x14124c4c3b101c2 0x1416291851d0476 0x1a5634a86a90cd1 0xec44c5c4e70866) (w 0x4f44208494931b 0x264606f813a931f 0x1bea4c9c58f0b6d 0x16aa4cac6db02aa)) (q (w 0x8404c49978b0e 0x266e22484369333 0x267621a889b0921 0x144233cc9690cf1) (w 0xaac29f496984da 0x13362668968933f 0x5124b4c0f90295 0xf6a0a2c0710306))) (q (q (w 0x268e24a89a191da 0x11a4d2c3290649 0x135426349a7809a 0xfa424a49a983c6) (w 0x26b621784909357 0x1c824d7c35f070d 0xd244c349b186aa 0x195e32b83989367)) (q (w 0x15fa4dac8970b3d 0x113439045178a2e 0x19f43248974936f 0x26ee19b87209373) (w 0x143a4dec3370625 0xfb44dfc8250cb6 0x270e14583849383 0x1612420c8410279))))))) (q (q (q (q (q (q (w 0xfb428949c585ee 0x272644d8492938f 0x272e1ea83d10935 0x16124e6c1fb05ad) (w 0x273e26b84c703ee 0xe624e8c1e3098d 0x16ec2cc46518ca2 0x15d42b889d38a1e)) (q (w 0x275e269857e93ab 0x124a4ecc551132d 0x3bc18b49db8ce6 0x277e0bc86e293bb) (w 0x27860c689050f0d 0x278e24d84a108e6 0xf3c24e818113c1 0x3bc21b49e193c6))) (q (q (w 0x195632a839893c7 0x3a4f2c18d12b9 0x1cf439080f501e6 0x5440b281711102) (w 0x23b424947598eb2 0x58c03189e787ba 0x26c43c249e987de 0x12524d8c0ef01c2)) (q (w 0x19ec33549eb91de 0x199641686648cd7 0x265a416c9b90921 0x16ac3cd49b988da) (w 0x265a4f6c4430892 0x18dc2ce49ef914e 0x27ce269851c93e3 0x5244fac03b0299)))) (q (q (q (w 0x1e1c0d086e293ef 0x27ee031813c93f3 0x18c4fec8f90279 0x2806179858293ff) (w 0x3020fcc1f90041 0x6e415840c18152 0x158e25b85628563 0x129a2b2c4b70ac9)) (q (w 0x6dc10f44a78376 0x8760db821c843f 0x219a2b0c4b70ac1 0x12dc2b34867896e) (w 0x140e25a85028acf 0x13fa26dc4b309b5 0x12d428044ff896a 0x14ce0dc85328a03))) (q (q (w 0x25da49bc36d126d 0x10844574977896e 0x133e25584ce915f 0x84a1dbc38d076d) (w 0x12ac2684213835e 0x153e257854e89a3 0xa7a2a6c4af0a99 0x12b427a429f8362)) (q (w 0x13c625684f089eb 0x772108c1af0421 0x6cc25241dd835a 0x244e02d8912894b) (w 0x189a28dc4b50a35 0xdf433046278362 0x24263be89088cc3 0x24024bcc46f12f1))))) (q (q (q (q (w 0x6bc104490188e6 0x23160e488c48413 0x1a2e1c5c3000d 0x16f400345c58b8a) (w 0x16fe2df80068b7b 0x292003c5c1000d 0x18040e240a58bbe 0x177e30181c48b83)) (q (w 0x712300c6050389 0x18240e246038c0e 0x18163278398838b 0x15aa1ccc6530731) (w 0x1aec2b546078d7e 0x193e360856a8c13 0x15aa329c6c30ad5 0x1b442f7456b8d72))) (q (q (w 0x29636380a48bdf 0x17c22ecc6a90bb1 0x192c2ee45f18cf6 0x17ce32585f28bbb) (w 0x178a325c6c90cfd 0x1b2430645e38d92 0x185636486148c1b 0x1a022b5c6c90ad5)) (q (w 0x1b2c32c467b8d96 0x16f636585bc8cb3 0x18122efc6cb0bbd 0x1af435946058d96) (w 0x16fe35e85be8cff 0x1942300c6bd0c01 0x1a8434146518d7a 0x1a0e350869c8d03)))) (q (q (q (w 0x180a003c6a1000d 0x1a841cc46038d42 0x175633885d48733 0x179a2f0c6710bc1) (w 0x19c42f645e78ce2 0x170e33885c28bdb 0x184a32ac6710ca9 0x18f430d46138c7a)) (q (w 0x18ee31e863a8c37 0x3a2e2c63d0b89 0x72c00741b5836a 0x6ee0dd800e8397) (w 0x3a0dbc1b7001d 0x72400741b98372 0x18f63b1800e8393 0x3a338c73b001d))) (q (q (w 0x1ddc007469d8ef6 0x1aa638f800e8d43 0x3a359c77f001d 0x1b8400746b98ee6) (w 0x2e00581d8801f 0x1292006c00d03b1 0x129a0ecc4a9071e 0x10744bb44a58962)) (q (w 0x1aee25b88ae894f 0x240228dc3d10a35 0x2c40dc46bd87ae 0x1b06478865c8d7f) (w 0x16da361c0e51379 0x2c0dc46c78b0e 0x1b2e19783768d93 0x1672368c4dd0b3d)))))) (q (q (q (q (q (w 0x1b8622184731376 0x87238fc0410439 0x1cee19383230462 0x13923b1c009015e) (w 0x172c2894773861a 0x1dee333813c8eef 0x4c23bfc1db05ad 0x107429f48af81ee)) (q (w 0x25de47b813c9203 0x18c07089bb87c2 0x6840cc86e30e42 0x141c2db49bd82a2) (w 0x148c11d89269407 0x8f42814a058a3a 0x26e4504c5af140f 0x282e20383a09373))) (q (q (w 0xcfc2e34a0d8f22 0x167c4518436941f 0x284619b844d01ca 0xe22509c55313ad) (w 0x221c2cf4a1586b6 0xcc42e58378910f 0x28662268988942f 0x1b4c1f889190a25)) (q (w 0x62c2cf86e31046 0x25742ca89e513c2 0x25740c089b713c3 0x286e47583da936f) (w 0x208c2898a1d8d46 0x27e250fc3e307f2 0x4f42cf80630682 0x19b444c85ff0d9a)))) (q (q (q (w 0x278439e80e11312 0x110c4ae815109d6 0x1e524f0c4730e42 0x28864f089f99406) (w 0x144c39081991041 0x23ac47886a31432 0x1cf403183dd0cba 0x1b8c3ca84eb136e)) (q (w 0x126c1f183f907ee 0x20861d8895d1442 0x241422685d11311 0x28322e8c5950e42) (w 0xde2410c7931042 0xf410e49b5936a 0x1dde3bb8378936f 0x1b8c411834107e2))) (q (q (w 0x5440c6818b0f0e 0x288e2dd859a9443 0x174639e85d10f0d 0x242a512c0d90265) (w 0xf72513c00b001a 0x28a6031897792ee 0x286c31f49b19362 0x1e1c41183791437)) (q (w 0x5444d8873d13ca 0x26c619486e312ba 0x26c2515c05d0299 0xfdc2d887950762) (w 0x1e4c1f183f907a2 0x2834410879b08e2 0x18c1f889769363 0x11c44d8849a945b))))) (q (q (q (q (w 0x208650688210f36 0x28324d8c3b10f25 0x15cc4324a2f92ba 0x1b3429086e104ae) (w 0x19b444c87950c92 0xec4508843709d6 0xf3c1ea84430f32 0x1b86239872101ca)) (q (w 0x10dc33685ff13f5 0x68439e86e30762 0x1e1c5178151031a 0x11cc39080e50dc2) (w 0x16d43c98a0d0886 0x163c3c285870f36 0x6644ae46e19042 0xec450f8a110e42))) (q (q (w 0x28341fb879509d6 0x1e142c3879b0f26 0x126c50fc8210b1e 0xab416946e18dc2) (w 0x28c62698504945f 0x26d2426c29b1099 0x147429184e904ae 0x13ac50849b589a6)) (q (w 0x28c439087951467 0x1e6c3c9879108e6 0x1b8450f89b10936 0x16d42c3858f0f0a) (w 0x1382370ca0d1042 0xd2c2d84821927e 0x1b84205878a9363 0x60451087208dc3)))) (q (q (q (w 0x287e1948388941b 0x208432e4a2184ae 0x13ac1d8897a9043 0x28d625c85b692f7) (w 0x1e6251bc4e90a41 0x1b843cb8a398ad2 0x28f632f83e09477 0x28fe09d882b06ed)) (q (w 0x174250eca1d0a1d 0xe822e8c18b0342 0x290e3c88a418836 0x1272522c5690f2d) (w 0x19543464a479486 0x292e0c3814c9493 0x1c8439e80df13f5 0x6840cc818d0dc6))) (q (q (w 0x8dc1494a4d82a2 0x242a527c38b070e 0xe22528c10b020e 0x143a529c285068e) (w 0x13ac2e84a5589d6 0x126c3ca840312f2 0x17463c883a11486 0x281a523ca471406)) (q (w 0x156c2d585af0a2e 0x290c24d8a470f36 0x1e4c3c883a11476 0x28242d545178f16) (w 0x3642204a078ab6 0x145a523c3ad1413 0x145e3c883a1080a 0x290c24e85d10f25)))))))) (q (q (q (q (q (q (q (w 0x295e2a085828ba3 0xe842e8841d13ad 0x10e22e8ca3b0f22 0xcbc1bb863f1132) (w 0x1c8439e878701c2 0x100c4bc818b0342 0x290c24e849b02a2 0x1e4c1d8858b0f0a)) (q (w 0x1e6c2ad858305b6 0x145c3c883a10ba2 0x1e6c2ad89d71476 0x28ec3c883a10ba2) (w 0x17461798a568a2f 0x11344bcc0e50869 0xdec2e585149487 0x1e4420283a094af))) (q (q (w 0x145228bc5170f16 0xbcc2c24a59852e 0x384226843494b7 0x297e166856294bb) (w 0x2fa530c2f1130d 0x298e09b8133014e 0x297e2d58a5f0b61 0x1c0c1af82f1070d)) (q (w 0x29960b2815f0f0e 0x27dc43786bf05b1 0x1cf453289a293ef 0xfb4225872113ee) (w 0x29963c583b10f2a 0x19cc533c8eb1049 0xec4532848f14d3 0x1e4c3c5879507da)))) (q (q (q (w 0xfec4ef837894cb 0x277e28f851d04ae 0x139c270822509e9 0x13dc41389ec94d7) (w 0x2224424482785b6 0x277c1fd86470dc6 0x1e4451348498a3a 0x14741f1884893bf)) (q (w 0xd8c3c389df09aa 0x16c42ac832906be 0x110c28384f713da 0x1e44505844b0e42) (w 0x1e1c0b889669093 0x95c11b89df06b2 0x1474290872109aa 0x16b41e784790652))) (q (q (w 0x27b627b8507132e 0x277a4d0c9a1091d 0x147429084d5046e 0x289e28389a107c6) (w 0x259c19789930f09 0x277c142878702e2 0x148439084d504ae 0x16c41e784790a3a)) (q (w 0x13dc4f68559144e 0x212450585070762 0x21263c987970f22 0x29924f6c3b10865) (w 0x21263cd878b1092 0x2122513c889091d 0xe82424c78d1472 0x16c4532c47708f2))))) (q (q (q (q (w 0x594390878706be 0x2872536c79102b2 0x13a43c983b10aea 0x27b43c94a6f87da) (w 0x29b44fb873c94e3 0x29c447886750926 0x27e43c583ed14de 0x26fa4fbc79b0f32)) (q (w 0x13a43c983b10aea 0x29b6324866293f3 0xec42bc882506ee 0xca41af87870f26) (w 0x110c3ca89f90b62 0x112c39084870912 0xca4413837693f3 0x13dc2d8835f0f0e))) (q (q (w 0x286c22587210886 0x101c1d087930762 0x27dc244848713f2 0x1e444248a390f2e) (w 0x1e6c3c587990f1a 0x20940ec88208913 0x277a410c6550d0a 0x121c1ed4827850e)) (q (w 0x27de0bb83769093 0x1e6c24485871489 0x1a6c27844898f32 0x291614783889437) (w 0x122453881511391 0x1e541f68431090a 0x2754275879294df 0x1e541f6879914de)))) (q (q (q (w 0x1e4427b8a0a94df 0x29ce44c84329417 0x29de2cc8a758d9a 0xec453b8a0b0f35) (w 0x282e3cb84e90f26 0x95c147837b0f0d 0x12341f785210dc6 0x192432f83db07c6)) (q (w 0x141c219866d0cd2 0x282c3c9848d8762 0x1e6451c85790ae2 0xec44124a0b94de) (w 0x123c33988eb0f26 0x148a537ca0b07da 0xec44d04a79851e 0x19542a4859894f7))) (q (q (w 0x7640a886850912 0x19d436684e10922 0x19a44788899109e 0x1e643c4878f0866) (w 0x13a42188793090a 0x282c53d83e907ca 0x152651c87930762 0x148414787590f0d)) (q (w 0x19cc44c8a708eb3 0xfbc37187590922 0xec42a489a107c6 0x29bc3ca85070f26) (w 0x161c4fc45499416 0x1d663cb84490f36 0x212432e893f14d5 0x1d6428687930762)))))) (q (q (q (q (q (w 0x195434d868503b2 0x1e243c7842b0ca2 0x11242238a390f32 0x1e6a342c549088a) (w 0x141c2a484490d8e 0x14fa3acca390f2e 0x54424448498ab2 0x143c3558889092a)) (q (w 0x1e4c1d888210996 0x12143c4878f09d2 0x11142238a390862 0x1e6434285490892) (w 0x132e3ac879507da 0x208c172818f0e05 0x19f4324837906ee 0xca41af84950f0e))) (q (q (w 0x1e6424485b102a2 0x1e6c2218431090a 0x132c22587210892 0x1a143ac879507da) (w 0x1524224879b0b0e 0x1712244ca390f2e 0xf7c1ed802d0022 0x194433784588997)) (q (w 0x1034080890a88b3 0xa3c1c545498882 0xf6c01683b68ca3 0x102c3cb402d87be) (w 0x12243c587990ad2 0x12262e3868e876f 0x1242337c58d1405 0x80a342c3771116)))) (q (q (q (w 0x30406a4203803a 0x1d661d683dc8d57 0x208619383530439 0xc924afc95f1325) (w 0x3fc19249f98696 0x28e605682d29417 0x145a3b1c0b10ec5 0x1e321fbc49b07ee)) (q (w 0xb421dbc3b71476 0x23dc1ee4a3b8556 0x1ade2e386b694d7 0x11a623484650741) (w 0x167416d85410b01 0x19d432486cf06ee 0x26d41f184930cfa 0x54444049b589a6))) (q (q (w 0x292652484d09103 0x208c1ee865b0a25 0xeb40bf817d00ba 0x3e42208149029e) (w 0x29c6179838494df 0x95c19489050f0e 0x246436785130b3e 0x115c24986770cea)) (q (w 0xfb42758a6f0e42 0x1e4c1db8a030f2a 0x241639e878b0f36 0x2814537c39b12a9) (w 0x100253dc5b509a6 0x5240a7808914de 0x1e442698a5114f6 0xcc43bb4a6f876e))))) (q (q (q (q (w 0x5fc0be87871046 0x21fe43f859e94f7 0x29f622b83370926 0x1c8407c8a7b0291) (w 0x1e541f684eb14fa 0x1e6c3c9878d14de 0x1e2c48285910f0a 0x522482c73d0f1a)) (q (w 0x24140a8873d14a2 0xb0415849058f16 0x242a537c2d905ae 0x11040a7840d007e) (w 0x24143c5858914a2 0x141c51849058e7a 0xf8c1f687951217 0x11a43904a318f22))) (q (q (w 0xed41088a7d14f7 0x18044c084e30c2e 0x7c411385470a52 0x143c28985990b3e) (w 0x1d5c3c7879109d6 0x19dc48c86730d22 0x110c24986750d9e 0xed621d8a028423)) (q (w 0x1e54108843d1101 0x1e4c1db8a31076a 0xb6c1bd43b58f36 0x241435383b48877) (w 0x1e2c3c687970f22 0x53c02e83de876b 0x7ec41384008c2f 0x10ea3abc51f0a3a)))) (q (q (q (w 0xc141c5443b8c92 0x22062108954904f 0x29ea482c4d313ae 0x255253dc79102b2) (w 0x2a062698a7f880a 0x25541d684c91381 0x15263c884050a92 0x18c04280cb027d)) (q (w 0x65438182570dc6 0x1e1c1c38987070a 0x15042cd83290662 0x17742ff83b70b06) (w 0x32e35286cf0d5a 0x1e1c352c33106ed 0x192406582db05e6 0x2922065c3b70d5a))) (q (q (w 0x143c28983a703e2 0x15242c887850196 0x115c22784530e42 0x1e243c78493092a) (w 0xedc3cd83ed0ada 0x152625e82d68197 0x292617c878f8b0a 0x29fa541c15f0e06)) (q (w 0x19dc48c850f0992 0x1e541f68a830196 0x13ac1db87911502 0x1e6c3c88a810f2a) (w 0xcc41bc40cb876e 0x1e2c065879294ff 0x280a065c3b50f1a 0x162451a4a838b12))))))) (q (q (q (q (q (q (w 0xb641a982b0950b 0xe8427e840d0b62 0xb2c17b89df098a 0x2a142c2857f0b6e) (w 0x16241db8791080a 0x1602065c78b0196 0x1e52542c55d05da 0x28c45408a7b0422)) (q (w 0x1e4c3cb83b70f22 0x1e4406586a70f36 0x32e1da878d0f16 0x17fc4fd8a0d0e79) (w 0x132406c850f0d5a 0xf2c4aa86e30882 0x1e4428b839b07f2 0x126c1f1849d02a2))) (q (q (w 0x1e6c3c984eb076e 0x32c3c583f70f2a 0x1e1c4118a7e8423 0x1ab432485ff149a) (w 0xfe44aa84c90a1e 0x16443c285170736 0xf8c3c984eb0422 0xfdc24d81510f2a)) (q (w 0x32c1db8791093a 0x145a108c79b0f16 0x32c3c5821108ba 0x29444ff873c8423) (w 0xf2c371844101b2 0x12740a8858907f2 0x84422f849b07c6 0x32c28b80cb0f16)))) (q (q (q (w 0x84615482d88197 0xed617c841d0b05 0x24642cc82970a1d 0xa5e33a86cf0cee) (w 0x16c23c2c2ed0b05 0x156c2bf4a0d86c6 0x293626b89c49463 0x145a528c01d01ad)) (q (w 0x285c28a4a7b8736 0x14a43488980942f 0x13ac28789d30d46 0x1324269879507da) (w 0x1e4c1d88797076e 0x22f2294c0cb0892 0x148c36a88bd87c6 0x13fc11d85990a0e))) (q (q (w 0x141c3ab49d389d2 0x13ac14b84928eaf 0x274c3ab879507da 0x277c381878702ee) (w 0x157c52682f905e6 0x15fc2c2839b0a82 0x1e4c1db879112aa 0x1e6c29480cb0892)) (q (w 0xd8c4ef45298f1a 0x13a44e0455f86c2 0x1d5e3ca87930762 0x1d5c2d9857d0a91) (w 0x110c22587210abe 0x1d5e26b84d30992 0x19744e0c8f10865 0x1d5c540c82513a7))))) (q (q (q (q (w 0x1e4c1d884d30f2a 0xedc294878d0196 0x14741f183da8eaf 0x2ac4894a878a0e) (w 0x277c1d08411015e 0x15fc2ad855d149a 0x10c43c8844b0e42 0xedc294878d0196)) (q (w 0x274c5434a898eae 0x157452689df09fa 0x1e442bf855b0742 0x274c540879493a7) (w 0x1e3406587930762 0x2a243ab83b70a52 0x126c1f18a1c8a53 0x134c3ca84eb13c2))) (q (q (w 0x1e444aa85170992 0xedc06587930762 0x1d5e3cd852914f6 0x208c0c689bd0e79) (w 0xf6c47586a30a2a 0x126c24e83e307f2 0x134c3ca8517114e 0x1e4c1d887910992)) (q (w 0xedc3ab85290196 0x208c41a8662937b 0xf8c1fc879507b6 0x257424d83f702a2) (w 0xbcc28b88a70f0e 0x1e444de858505b6 0x14a406587930762 0xb4a065c757076e)))) (q (q (q (w 0x226c21b43f78542 0x14a62aa87848a2f 0x155433e843b0b01 0xa340bb89df0922) (w 0x148c3c38257050e 0x1e54371850714f2 0x26841f183ed07de 0x149221dc3b70196)) (q (w 0x1c82371c4fb050e 0x110c22585af0abe 0x1e1611e85ae8eaf 0x26fa41aca670d45) (w 0x26f61d883ed09d6 0x26f44dfc4d30f29 0x26f62648793076e 0x11241d884eb14ed))) (q (q (w 0xc1c27d89de93a7 0xf8c3818a050a3a 0xec41db89a10876 0x141c3cd84490f26) (w 0x29dc274848c860f 0x155418384490762 0x274c3ca858505b6 0x1e6c4de857f0a82)) (q (w 0xc1e1db80cb0f26 0x1c841ae81710f0d 0x10ee164855f13be 0x16bc2d683d51481) (w 0xfb453484930876 0x160c2c383b10f22 0xedc065855112d6 0x15442bf8793137e)))))) (q (q (q (q (q (w 0x1d5c1db80cb060e 0xc1c2a8858712d6 0xc1e3c683b70196 0x32a1dbc2ab0645) (w 0xc1e183878b0816 0x16b221dc3ed14a9 0xd1c1c2448d89f2 0x1c8633183de8abf)) (q (w 0xc1a325c64b0b81 0xe82065c0cb0dc2 0x281c1d04307883a 0x1e4633c85128eaf) (w 0x171a3c9c4690881 0x4f2136c26b04da 0xad4313479581b2 0x132412b85109343))) (q (q (w 0xe1a4dec581070a 0xbcc1c349bf832a 0x195435a854c93a7 0x153635b854c8d6b) (w 0x166415e84170d69 0x7ec29142bd8b3e 0x1ade26a897c8d6b 0x27861cd84f714bd)) (q (w 0x1452502c39b0a05 0xfd42408a078cf2 0x29de1578322943b 0xb4244ec89d0629) (w 0x15742c14a798536 0x2a0621083a094f7 0x25523bdc77b1431 0x8ec2d64a878b1a)))) (q (q (q (w 0xfd43c884809513 0x281e50384948f23 0x1452545c20509c5 0x132428a4a8d9292) (w 0x2a4610d8324951f 0x2a4e33988990869 0xf7a416c4571059 0x223453f4a9591d6)) (q (w 0xcdc2cf488d8892 0x2a662e58946952f 0x91a267c4cf0af5 0x3ac2e2457b9096) (w 0xcec1bb4a9b81ce 0x167254fc2df153b 0xaee19d83770576 0x2a8612c825f0b81))) (q (q (w 0x2a8e07480ed0b85 0x2a96239846f0741 0x163c5014aa78936 0xf0e1e184f49553) (w 0x2aae19582dd06ed 0x2ab612c825f0389 0x2abe19282c3064d 0x2232558c44b1339)) (q (w 0x123a559c17904ca 0x131a28bc0ef0a2e 0x226c2194ab583c2 0xf7255cc491156f) (w 0x2aee24888ed91da 0xc0614483010715 0xe1a50ac2831429 0x29c09b4abd86ae))))) (q (q (q (q (w 0x155429f40a78266 0x78412742a7854e 0xc940568320957f 0x2b0e072891c9583) (w 0x158a562c0e10279 0x5bc38e4ac7883a 0x247431b89429593 0x76c1244637866e)) (q (w 0xfd424b89429597 0x2206440857e892f 0x922566c4e90a25 0x83431846258c4a) (w 0x21cc1bc4631928e 0x2b3e17c82d290e7 0x29fa497c223125d 0xb5a54cc26f1532))) (q (q (w 0x5dc3854ad183ca 0x24e649c831495a7 0x2b56197816d06f1 0x139249ac10b1269) (w 0x42c0a546938d26 0x16b41ea847c95af 0x115c31b4ad98b5e 0x2b7613486e495b7)) (q (w 0x13242a08a230a21 0x200a511c5850b06 0x18542e04adf922e 0x212e425824495c3) (w 0x12a571c2850abd 0x1cc22e9c5bf0ba6 0x16441924ae5866e 0x2ba61328a7e95cf)))) (q (q (q (w 0x162407c846b0881 0x2086410832295d7 0x91418881db14f1 0x131a53cc8b10b9e) (w 0x13f42d84aed89a6 0x2bbe120800a89fb 0x2ce07180b30245 0x1b7a071c3f113fd)) (q (w 0x1452578c06500de 0x23b424a4af387e2 0x58c37348ed87da 0x1cc257ac7b70e82) (w 0x2bde3d5874f01be 0x1d0257cc3ed07b9 0x162c4d84afb80de 0x1ffc005869c9363))) (q (q (w 0x9dc13886c895fb 0x1e9c005875c95ff 0x2c0e36083dc9603 0xec45194b05886e) (w 0x6dc0da824e9467 0x345804b078016 0x2c1e0068b069603 0x10f621e841b0821)) (q (w 0x2c263a5800b0ce1 0xec44a3865b07b9 0x2c22586c3f11617 0x1d82584c74b001a) (w 0x2c3e3dd800b001a 0x219e29f890110cd 0x249a588c509049d 0x249e28f852307a2))))))))) (q (q (q (q (q (q (q (q (w 0x6da589c0770ec1 0x2c5613a8b11042e 0x2c5e08281090ec1 0x279e1f783b113cd) (w 0x2c660fd81f7049d 0xb62428c8510ac5 0x16442204b1b815a 0x158258fc443163b)) (q (w 0x112c39b456190a2 0x4143b548518892 0x1bea590c7a30212 0x1c2a591c735085e) (w 0xf72592c7e3085e 0x1a1c0ec4b2791d6 0xec41ed46878b8e 0x2cae1d883dc9653))) (q (q (w 0x4da596c0f30291 0x2cbe239849f07a6 0x2cc603a8077001d 0x2cce10d840d036d) (w 0x2cd62198a3d0cd1 0x236a59bc07111b5 0x4345734b398212 0x2cee03d814e95cf)) (q (w 0x1f9259ec39b0821 0x2146428872908ae 0x120a59fc5431015 0x16b25a0c49d12ba) (w 0xd141c34b438aa2 0x2d1e1ea8502968b 0x246a5a4c8cb0e01 0xc0c1c5485190a2)))) (q (q (q (w 0x2d1e5a385ae9237 0x5d43c84b4b8b5a 0x12942634b4d885e 0xfe41d04b4f8b1e) (w 0x9ec13a8b0896a3 0x229c353847c96a7 0x2d562108a65079e 0x124a5abc39b0801)) (q (w 0xf410f4b5987da 0x7dc0e68b1904a6 0xa345844b5b83f6 0xd2c1c24b5d850e) (w 0x16b45aa85b096bf 0x2a4e549849296ab 0x1d1c0b8844b01ca 0x141c28f4b618e82))) (q (q (w 0x15a43a98b6389a6 0x2d865b0874496cb 0xf8c2ab840b12e6 0x1a9c5b04b678e96) (w 0x1d445b385ab13de 0xd7439f871d16ca 0x2d541a98363046e 0x27be27c874b07c6)) (q (w 0x13e411b85070a41 0x2bc44f34b5593de 0x1cf43a0816d0e9a 0x2d7413a82850dbe) (w 0x1d1438e85070a42 0x229c3538a650e8e 0x27bc5aa85b10886 0x1cf627c81d30e96))))) (q (q (q (q (w 0x126a4e2c4d91389 0xa2c5af49e792e6 0x2d562c58a0293df 0x275a2e6c5cd0491) (w 0x2d864e28b090aba 0x15742d982c90b01 0x2d9e1d8843696cb 0xa7a5b4c3610b5d)) (q (w 0x184431581dd0386 0xc5400980a30b86 0x18bc12282470622 0x8341ba863f107a) (w 0x91c01483148387 0x70c31f883d0c5e 0x138a014c20d06ea 0x11243a241c3841a))) (q (q (w 0x18ae26b84c689c7 0x16c25b5c86705a5 0x10c08d4b6d8886 0x2dbe179855e8087) (w 0x2dc653283630b65 0xb42472c58711c9 0xbbc1c54b7385e6 0x2dde58d814896eb)) (q (w 0x2a064ae8a810939 0x14dc5bcc0b10561 0xe6c2014537858e 0x25545bec49b16f7) (w 0x42c0da4b7f9102 0xec44074b81820e 0x2e1616382d09707 0x6d245fc50b117d)))) (q (q (q (w 0xf41274b878016 0xd6c1ab8b089713 0x2e265c482529717 0x2e3614582851611) (w 0x236a5c7c3fd15e1 0x53c0848b91820a 0x2e560b8888c9727 0x7725a1c5871685)) (q (w 0x1a2c3068605000a 0x12ac0f684d10d12 0x2e5e1a48386800b 0x7c06b4b99860a) (w 0x1b7c0bc87469737 0xfb424a486190c2 0xcbc0b8888e973b 0x146e11d851a911f))) (q (q (w 0x27ca21ec0af0879 0x218457a49f38a0e 0x1ade28386b690c3 0x1b8a57ac1911731) (w 0x3436446e387f6 0xa9e2c782a68d93 0x2d3a5ccc50b157d 0x12cc5404b4f8b6a)) (q (w 0x2dc60ea8b709503 0x26d24dcc5871371 0x162c4fc49b58a0e 0x2a1e2c48a8693f3) (w 0x1cda5cfc2350a05 0x2c025d0c7f302b2 0x159c29f4b018f4e 0xd0449145679202)))))) (q (q (q (q (q (w 0x2e8e44484909203 0xd641c24ba588ae 0xfbc37c4ba785d2 0x2eae1f786dc9753) (w 0x93c5c48235043d 0x2ebe1748384975b 0xb4a5d8c5890881 0xba44ef4bb38586)) (q (w 0x12d428f49df85de 0xab416c4bb58966 0x1c925dccb13176f 0x136c2634bbb82d6) (w 0x1d1c0d086de977b 0x5225dfc3ed07e2 0x3d40a54a399472 0x16da5e1c0771783))) (q (q (w 0x2e040a74bc58b1a 0x106c201849a978f 0x17c0424bc98736 0x2f2e0bf89ae80bf) (w 0x14fa244c48909a1 0x5fc55e4bcd8982 0x2f462698580979f 0x218a5e9c3f10dd9)) (q (w 0xb1c1694bd580ea 0x343594bd78b02 0x2f6e4018bd98016 0x10e258dcb1b029d) (w 0xec42734bdd8762 0x21262c3884897bf 0x29aa5f0c4490f89 0x1c7c1914a6b8762)))) (q (q (q (w 0x24561a281d3122a 0x219a5f1c58f0641 0x1a5427348678556 0x2f960f18a3a8d2b) (w 0x123627c85610919 0x6ea2edc5db0109 0x2f9e258800b001a 0x6d25f4c2a10d91)) (q (w 0x10742b24beb801a 0x2fbe1f886f497db 0x1712301c6030c71 0x171206dc0dd01b6) (w 0x40c22040dd818a 0x16ec4a346398b22 0xd445f445bb9286 0xc7a5f8c327064a))) (q (q (w 0x2fa25f9c34d0542 0x2f8a5fac2830512 0x3ec18f4be38556 0xa4a5fcc34917ef) (w 0x162c2d64bfb832a 0x16ba2b0c56117fb 0x2bca5ffc4a7087a 0xdc1204c018992)) (q (w 0x30161f889469807 0x2d1e2c58b4717f9 0x162c2b08a050ac5 0xa842b24563968e) (w 0xaa41694a058556 0x301e1f885ba968f 0x30262b1823b0ac1 0xb42605c2690dbd))))) (q (q (q (q (w 0x78c5f44c0d83ca 0x304616982d7181f 0x712609c3e307bd 0x135c2c24c158a96) (w 0xbdc5f343038606 0x142c10e4c1785da 0xd3c1914c19846a 0x24e41234c1b8b16)) (q (w 0x2c00687009273 0x2c35c4c1d8e22 0x2b0260fc7f7001a 0x340db4ac1842a) (w 0xbbc5f385669843 0xec455d4c2385e6 0x37c3944abb80ca 0x309e09e885b184b))) (q (q (w 0x1a4e106869310b9 0xb42614c58b0641 0x340058c2b836a 0x12dc2ae8c2d8d92) (w 0xe1414289c317a2 0x15b456f8c2c9387 0x2f464e1835906ba 0x13642c085a70d6d)) (q (w 0x22e22d3cbd11386 0x112c55d46b7841a 0x1c8c3d187a10dca 0xec43eb48b98f52) (w 0x2aee0778c249387 0x30a22d3c2f30b4d 0x8141274bd18696 0x1a742b486b2984b)))) (q (q (q (w 0x12dc165800b001a 0x25f428f85b3050a 0x30b62c385b50b4e 0x2bf25ecc2e917b1) (w 0xba4617c00d0ad2 0x343b54bd997b2 0x5ac36d4c318016 0x7dc2634c3382de)) (q (w 0x1c5a5ecc4a517b2 0x15a43f84c358ad2 0x2f6261cc7ef186f 0x1c725ecc4b50b6a) (w 0x1f8a61dc0e501de 0x30fe3f08c3d8ad2 0x169c61684f917b1 0x168c28f4bd98b0e))) (q (q (w 0x30b62da837d0b47 0x187c620c8f11311 0x229c12387db0e5a 0x310e2218475171e) (w 0x31160ad815f0dd9 0x311e123885710b5 0x1843778c2f0ded 0x310c6228c3f188e)) (q (w 0x161c2c485a7171a 0x83460e828f04ae 0xa142c58b01183e 0x310e005800e985f) (w 0x91a618c7e91861 0x28ac24788d791ae 0x31261f18443085e 0xec407280651609))))))) (q (q (q (q (q (q (w 0x229c3ed872d0dde 0x2f6c6248c3108ea 0x2c0460e820d185e 0xbc417489df183e) (w 0x110c2c4858b0b4e 0xa3c1c0825712fa 0xf8c28f828504fe 0x30b45ec85a10a3a)) (q (w 0x168c1c2451f8b6a 0x1fba2d1c51f0b6a 0xd641c3497d8ad2 0x2bf60068afc93bf) (w 0x224e123889307b9 0x1eb4582c5690f5d 0xe1c2d2849c97b3 0x17322d2c51f031a))) (q (q (w 0x126a616c3e3171e 0x1694616851d0b42 0x12942da84c703b6 0x9fc06582570b0e) (w 0x18462345a18b46 0x30b614d82d28b4b 0x187c44f8c2f862e 0x312e3bf82449893)) (q (w 0x2f2c39580e51892 0xe1c0a885a50e8e 0x30c43c6820d06b2 0x1f5c3d187eb0dda) (w 0x147c2c4858b0b42 0xa14147828b04ae 0x312a2d0c5a304fe 0x30bc10686330c42)))) (q (q (q (w 0x15a4399478d841a 0x1e340728c2f8e6a 0x202c2b4880c8f1b 0x161c2d3878d1893) (w 0x168c13f80cb04ae 0x22e228fc51f1796 0x1b940b7848507de 0x147c5ec478d8e46)) (q (w 0x30fc2c585870b4e 0x147e2c385890b4e 0x22e610681630b49 0x2f2e40586f50ea2) (w 0x203437b88b90ea5 0xa3c12b8bcb0ad2 0x32c28f8c3f17b2 0x161c2d1827f0b42))) (q (q (w 0x147e2d3858b0b12 0x210a2d0c507098d 0xe222d1cb5900de 0x99c1bc48438312) (w 0x2f2e0f684d09173 0x241a488c06f1221 0x1612625c26500c2 0x15fa540c5831502)) (q (w 0x2bba626c4b70966 0x1efa577c03d006a 0x70a627c9411046 0x8645f14c5189d6) (w 0xa0c1c44c53868e 0x25460e9895098ab 0x4ca44ec89d086d 0x18409e4c578886))))) (q (q (q (q (w 0x169262dc0ef18b3 0x113c32a45a5841a 0x283e19d8a0e98bb 0x195a245c48b1285) (w 0x26aa62fc453089e 0x114c62e49ab8856 0x150c2a5868698bb 0x91c00981dc8a87)) (q (w 0xfb44a34013848a 0x1a1e1bc86451232 0x31862e0860d0025 0x13ca0a5c0750295) (w 0x36442044f3878e 0x1cc4874c638926 0x31962248492921f 0x2562633c5c518bd))) (q (q (w 0x15c42ce4c6981ea 0x1b542bc8ba298d7 0x1a12636c59d1246 0x1a1663685730ae2) (w 0x18aa636c0eb0b71 0x180450d462b83c2 0x2d8c11a89269437 0x31c61fe852298df)) (q (w 0x31ce24e846f16a1 0x9bc5794c758942 0x25be102896e98ef 0x10d263cca1312e5) (w 0x14242db4c7b91e2 0xd5c17d898698fb 0x31fe166836885f7 0x1282640c3f518c9)))) (q (q (q (w 0x95c1bc4c8396a2 0x441d1864c990b 0xf140128419013a 0x4ec24884930b3a) (w 0x1b340928123027a 0x18bc2f885fd1112 0x37c22b83130c6a 0x13a45b64025866e)) (q (w 0x246444485130926 0x262204ec6450c8e 0x112c4bc43a38cce 0x161c2a885ae878b) (w 0x17c61d886b68833 0x1672326c0e718d9 0x13dc1d04b6d8892 0x2e8e5d1869698db))) (q (q (w 0x170a643c2570491 0x127a033c06b00ce 0x2bca035c18b07fa 0x229c24e4c898d46) (w 0x323642b82469917 0x323e22480ef18f5 0x181a648cc5d1559 0x31454d43998732)) (q (w 0xcc413386868c0f 0x148427d83a08d0f 0xfee1fd83a09927 0x8341884c939926) (w 0xc4405189a0992b 0x15c04b40a3862a 0x274610089d09343 0x1452424c2a51091)))))) (q (q (q (q (q (w 0x326648c8c9787da 0x144264dc5770a21 0x1bc42d456f8ade 0x24f61d8893c993b) (w 0x127264fc1df05ad 0x83449c4ca1833a 0x11244b88c5a9273 0x9c11685d292e3)) (q (w 0x167c06180c50792 0x1b3c4c88125062a 0x19d42ff85f30b9e 0x9e06f83370cfa) (w 0x8b61328065048d 0x174e40d84490fc5 0xdaa2f9c21b1415 0xdae19183270462))) (q (q (w 0x16fe2df85e901e1 0x17a609f88570495 0xd0a505cc7b0bed 0xef41d046038c06) (w 0x8f411b8b629947 0xfbc1f686f2994b 0x10862108a04994f 0x94a654c3ef0929)) (q (w 0x9cc1284cab83f6 0x134c2c24cad842a 0x32c6037813e995f 0x32ce13c81df04a5) (w 0x2ff2610c00b1841 0x160a5fec4b7096a 0x44a17fc55d05fe 0x148265ac00d0016)))) (q (q (q (w 0x13dc2d84cb789f2 0x179265cca650742 0x1b2265dc0c70b7a 0x2bf265ec287051a) (w 0x1944994afd8ffe 0x99c4e34cbf84ca 0x330603286e6938f 0x19e64e3867916b1)) (q (w 0x2bea661c3b11375 0xec44cd4cc584ce 0x1be422486ea9337 0x33261e78400998f) (w 0x2052271c4e30ea9 0x1f7a665c7310682 0x214a666c73101c2 0x1e52667cb591116))) (q (q (w 0xe8a3cac3250bfe 0x2024037813d0896 0x1cc43a78ccd0fbe 0x112c1d18ac499a3) (w 0x1154228865699a7 0x33562ff8ac488a3 0x1f8266bc5691031 0x15a43a84cd98ad2)) (q (w 0x2ace1f78ab299b7 0xb5a66ec1e305ad 0xdec0ed8cdf85b6 0xa1c4d04ce18492) (w 0x338e02b81329343 0x33961bb88531995 0x306e0058be91835 0x1cca621c00d1885))))) (q (q (q (q (w 0x1640974ce788ae 0x338e1b18ce299d3 0x10e1ec80a70085 0x29e23280bd025d) (w 0x2032232c1b91855 0xbd4528493b9276 0x17962f280c694a3 0x30ae0d781ad0495)) (q (w 0xbac675c2a505a5 0x33be1c689ba99db 0x2ab2678c3b10425 0x10c0994cf38566) (w 0x5c40bc86dc8087 0x33de4458b5899eb 0x204a547c6a3151d 0x343544cf996b2))) (q (q (w 0x3d40a24cfb8016 0x33f61068bde828b 0x33fe005800d0d41 0x1f643b287c7108d) (w 0x203c22487dc908f 0x340e0ac87249a03 0x27ca4eec20d13b9 0x178c4604d0589ee)) (q (w 0x341e22589888bc7 0x1a56106869513c5 0x1d82684c8a30b31 0x8bc6104d0b81fe) (w 0x343e1ae848c9a1b 0x564688c0df0279 0x335666a866c9a27 0x2032683cd0702b2)))) (q (q (q (w 0x345640788090b4e 0x345e1d880e11459 0x1d34397806f1a25 0x5646134d138f52) (w 0x1e843a2872900de 0x1ebc106880c9a33 0x112c44a8ac49a37 0x5640b186dc9a3b)) (q (w 0xd741ac8bda9a3f 0x302e605874e9a43 0x22c42ff8249027a 0x1cd456187e29a47) (w 0x34963d7880d1036 0x1d4c693c0df1239 0x34a63d7881b0e6a 0x1d52695cac51a31))) (q (q (w 0x8344044ba19742 0x18c43794d2d8f56 0x34be37286f10df2 0x34c63d8885b0ea9) (w 0x1bb45e980650c61 0x335666a8a189a67 0xa4a355c6ab05a5 0x194269ac1cf03a6)) (q (w 0x2b2436f46518336 0x1bc39f4ac99a3e 0x1d54318874e9a6f 0x2b743d54d398e7e) (w 0x34ee1f68d1c95bb 0x309c69ecd2b0e45 0x350622b8b589a7f 0x9a437280df0db9)))))))) (q (q (q (q (q (q (q (w 0x1b0c39f4d4395ee 0x34c42498bab1a56 0x227c2fe88891a32 0x924578861f0c46) (w 0x1b344a14bab95e2 0x35161a38c549a57 0xe124b8c16312e1 0x23c452e4d47850a)) (q (w 0x1840aa8ac50bee 0x1c540bb87be94bb 0x5940af87069a93 0x5940bb86fc9a97) (w 0x1c1464e86fc9a9b 0xba45ed4d4f8e16 0xe241c382830512 0x3400587669aa3))) (q (q (w 0x57c0ac86fa9aa7 0x1bf40b5871c9aab 0xa3c0d24d579aaa 0x33fa6acc387070a) (w 0xec46894cff8ff6 0x125433e85ff1a32 0x334666883ed11da 0x334269dc06f1a75)) (q (w 0x32743754d5b80de 0x1f6c6a94d5d8dca 0x357e21787ae9aa7 0x353e5928d4f193a) (w 0xfbc37b842f0db5 0x29ea6b0c4910926 0xa0c4214a7b85da 0x2fa46108bd09087)))) (q (q (q (w 0x1bbc6214bd197fa 0x1bec0ba86dc9ac7 0xd744214c339866 0x1c6c217881a9087) (w 0x30ec5b38d129acb 0x19cc44c867d0bfe 0x1cfc69b8d3c9a27 0x19f468985ff1a7b)) (q (w 0x357c3824d138862 0x359e22b87349abf 0x125424884491751 0x205422b87309ad3) (w 0x35842248d649ad7 0xa0c1478cfe9adb 0x359e6b3881a9adf 0x1d4a6b4cd6d1ad1))) (q (q (w 0x350438a4d6d99b6 0x15a457e4d418df6 0xa240ca891a9ae3 0x35ce0ca838a9237) (w 0x1e7c3d78aa31829 0x4f442d80c50eb6 0x296a551c4af027e 0x1bc5624c1583fa)) (q (w 0xfb44184d758e6e 0x35de24284910926 0x35e60b181750df9 0x2032448c2ef1121) (w 0x125e37b8813092e 0x9226bdc0650dd5 0x1f7c3758d7b04d2 0x1c540b587309af7))))) (q (q (q (q (w 0x4f43338b6682d7 0x4cc21180be8ccf 0x2b7c3644423825a 0x65414183829afb) (w 0xd6c1ab8d529aff 0x26fe1af89be9b03 0x343a472c6c911c9 0x24546104d0f83a6)) (q (w 0x169c6878be91852 0x343e1a58bfd0b16 0xfd46c1c2690c61 0xa240d24d8580c2) (w 0x73c1b48387070a 0x8e409a4d87839a 0x36260d2835b070a 0x19cc24a8d691649))) (q (q (w 0x2bc4653813d1052 0x4d409b80d9032a 0x363625d8a5a9b17 0x14dc5004d8f96e6) (w 0x32a26c7c5b71b1e 0x35846b48cc7164a 0x19cc4d68d249953 0x21442fb8829113e)) (q (w 0x3bc4ce49ad890a 0x26b46a78d3d1a32 0x57c064848510a2 0x2ebc5fd8386935b) (w 0x159c29f81d3059a 0x2fee28382d10982 0x1124077842f1339 0x1e0c5808d7d1a33)))) (q (q (q (w 0x11a692c15f1aa6 0x8bc23d8129079a 0x6541c28d8b00fa 0x34944b1835b00a2) (w 0x2fec15280bf0372 0x101c20780c9090a 0x90c0af8d8f135a 0x1f62db85070816)) (q (w 0x1e0c5808d1917b5 0x1f921e6c15f1aa6 0x2bc41ef4bfb9a62 0x19cc4758d19994e) (w 0xe82698cca91a4b 0x266202dc1d500b6 0xf3c6988283032a 0xd6c02d8d8b08f6))) (q (q (w 0x1f417480bf079a 0x16dc06484850a0e 0x363c4d68407081e 0x308a02dc40b02be) (w 0x35fa03ec2e90d92 0x14c45004d3186b6 0xd6c0288d8a8a63 0x35f629d82d29ad3)) (q (w 0x12f44354d7f80b6 0x21ae0ea82850742 0x346414181950131 0x35dc33981f911d6) (w 0x35a4221847b079e 0xb640da805110d6 0x101c4d683cd017e 0x102c0648485081e)))))) (q (q (q (q (q (w 0xbcc174805b02be 0x16e02d853b1afe 0x361a1e6c2ef19b9 0x16a4d6c2891ae6) (w 0x3bc3f2405b879a 0x361437b4d198f62 0x35942178831101a 0xd5c5c34d699abe)) (q (w 0x35fe6988195070e 0x1461ad80510269 0x249a50ac1951429 0xba4611492789aa) (w 0xbcc26088669847 0xaac2c782d312b6 0x16e02d8d879326 0x2eba6c5c4d314b5))) (q (q (w 0x293c14981a506ae 0x36342db4d8f83a6 0x115c06f86369b1b 0x364e6b88bda9b23) (w 0x34a44064d95942a 0x339e67388189a53 0x365e56f85690ffd 0x1bd46ccc5690ded)) (q (w 0x34a64508d289b37 0x35a606484851ad1 0x367624a83ed1ad5 0x296a6cfc3ef0de9) (w 0x368e16b8da1897a 0x2a8c5b64da585e6 0x96c1c283291b02 0x3574124825704c2)))) (q (q (q (w 0x17fc3678d3f17f6 0x32a433e86751162 0x96e0af80c915e2 0x75c0e580530741) (w 0x3642218135080a 0x17f4444813d1ac2 0x356412b82490c46 0xb0c15182c5175e)) (q (w 0xb5c0ed82d3090a 0x1034158405395e2 0x57c6d2825b00a6 0xb5c0ed82d30192) (w 0xb0c5bc405380b6 0xb4c029828f070a 0x2c416c405380b6 0x21aa130ca6f04b7))) (q (q (w 0x280c2c98d93080a 0x369402982e904c2 0x9439a405380b6 0x1f4c3be88011036) (w 0x216c3ef4aa38f5e 0x2de41694bfb8f56 0x34fe2b4881096f3 0x12426aec06f0491)) (q (w 0x357431188891b3a 0xe1c1c2819504ae 0xba46c782d30586 0x359a6aec4850486) (w 0x363e2488b9d1a7e 0x206c6b380270e69 0x57c3d787d30efa 0x23b603788ec9b3b))))) (q (q (q (q (w 0x35a46538d250929 0x34960af8da500a6 0xa8c2178d7f1545 0x76c5bc81d71aba) (w 0x14c16982d70536 0x3240af805b1b4a 0x1ccc22b802696f3 0x1f443d687791032)) (q (w 0x9e0af8d9d0ad2 0x35dc6c7842f1acd 0xba46c98a15004e 0x57c6d2808116f2) (w 0x3494029805b0192 0x20346c28812804f 0x14e3d7881b0dee 0x2de63d8820d101d))) (q (q (w 0x27ae03783ed13d5 0xf82013c3cd004d 0x12443398d2591d6 0x206c22483b100de) (w 0x35c26aec80d0fc6 0xa3c2af8385068a 0x19f412b88b29ad3 0x76c5788ca9070a)) (q (w 0xb4c16b8d690632 0x22ce5018d8b0b22 0x202c3f08d9f1655 0x32a433988eb0ad2) (w 0x1bc6694d6995e2 0x15a440587e10e66 0xba46c98d69142a 0x16440af8d5d1166)))) (q (q (q (w 0x9c501805b1b16 0xa8448a48b38192 0x2fa45fa8b6e922b 0x2fa45fa855e96df) (w 0x35fe643838497eb 0x69433e83491162 0x2bc46538a4f092a 0x2fd26cec4850486)) (q (w 0xb5c0ed8d9d1b2e 0x86446d4bf585a6 0x365e19183250552 0x365c2c88d691ab9) (w 0x19f42ff813d01b2 0xd1c5788ca7092a 0x30fc1d8880a9ad3 0x3334428856912fe))) (q (q (w 0x3646cb85911aba 0x19f42ff806f027a 0xd1c6b48a151b1e 0x12145fa82e91b26) (w 0x57c02d80271b4a 0x204a459c8b30192 0x2dbc5b9497f9a7e 0x204a5fac2f3122e)) (q (w 0x7346084c3f8ad2 0x9c45982ef03a2 0x34fe5718c109167 0x2c9e33983ef164d) (w 0x364c50a8ca90dee 0x334c5918d3f05d2 0x200c0af806f0762 0x3245018591164a))))))) (q (q (q (q (q (q (w 0x9c6c5842f101a 0x362202dc05b1166 0x10845028a4f084a 0x30446c68b6f063a) (w 0x245c2c182d705a6 0xc76242824305e6 0x197c2c887590881 0x359c2fd8b2501fa)) (q (w 0x168c09f84430892 0xfb40378d650616 0x8c20688da8843 0x115c22485bf164a) (w 0x17fc339813d1aee 0x3141ef866311d6 0x1bc1f684210186 0x35943e9877d1026))) (q (q (w 0xc2c0af80c9063a 0x16c459842f004e 0xd746a34027879a 0x108628386c680b7) (w 0x26ea2d1c00b17d5 0x1bc3acc3b101de 0x202c502c7e11167 0x2dbe2b487ad0ad2)) (q (w 0x356428c8a650b65 0x1b241ac8baf058e 0x147c259805b05a6 0x17fc64e405b9406) (w 0x14841f184950cfa 0x2f6c3f184f9050a 0xba45b785a70f5e 0x141c1e6858900b6)))) (q (q (q (w 0x9c21084851406 0x27ba02dc0c902be 0x16c163cd0f05de 0x16e01382430842) (w 0x280c2c488b31649 0x169c6af85a7101a 0x32402d842f16aa 0x23b202dc02702be)) (q (w 0x131416b45198762 0x348a476c6c71167 0x1254028867d01b2 0x121465381a515e2) (w 0x27be2c388ce80a3 0x2dbe5a5835f1ab5 0x16bc2d683d50741 0x14dc5b781d506ba))) (q (q (w 0x57c203840b13de 0xf56013858700b6 0x1cd22d6ca891695 0x27be40987e31a76) (w 0x230432f83af07b5 0x2a2609f856b0bf6 0x23025b7c86f05ad 0x3142dc84071946)) (q (w 0x72454480230186 0x2f6c207806f07da 0x1f4c3be8801101a 0xbcc17788311006) (w 0x32424288ed05d2 0x10b4214852702be 0x16c01383d5085e 0x140c20d85b287ab))))) (q (q (q (q (w 0x2cf420881d306b2 0x2a2605885370562 0x16241ac85ad175d 0x2c429b8a890562) (w 0x16c01383d505a6 0x25402e8cd097d7 0x8ec1c48051142a 0x2c1ae85b3047e)) (q (w 0xffc1cf841f0836 0x121446d8b3d0822 0x33fc28c8c1e80a3 0x244c6ad45199aa6) (w 0x102405780ab0742 0x2b1c28c81d500a2 0x260c0ed887b05d2 0xbbc25282f3177a))) (q (q (w 0x10344378a6e80a3 0x2a2446740ab8b6a 0x2fac02885b50156 0xf5402d815f0192) (w 0x181c09e4051804e 0xebc2fe8657027e 0x95c42e88930c46 0x203403783ed070a)) (q (w 0x1f4c3be88011276 0x368c4188d5f1a42 0x57c064848519ba 0x10bc21684290486) (w 0x2c945358d4e8157 0x2b1c2d743af80de 0xebc35385198b12 0x3484401880d07da)))) (q (q (q (w 0xba417982ef1062 0x57c06484850156 0x16c0138051085e 0x1bc09e405187aa) (w 0x110c248867d0bfe 0x3643638c191362 0x162c15583230082 0x1aca055c34b17c6)) (q (w 0x2ac5a1842f081e 0x104363815f1832 0x2f8c2c582ab0646 0x2ae01380510696) (w 0x8d46148bff13f1 0x26c21d7c5630ac2 0x8bc11d8bf10252 0x2dcc5fa8be9034a))) (q (q (w 0x274c1818a5b0976 0xd2c5fe858b14e2 0x231c48a83af0253 0xd2c2c584850486) (w 0xb5c0fa8be8834b 0xd2c5fe8b5f05a6 0x16c06481a487ab 0x9e055802700a2)) (q (w 0x2ae2028cba50c69 0x1d14271805b8762 0x9c3a68a030b1a 0x9c6c5875319b6) (w 0x302c6b9871c8157 0x13ac4a38a7d04ae 0x132452d41a58e9e 0xbcc0d2874c8ac3)))))) (q (q (q (q (q (w 0x1d3c1f687550e7e 0x97432541a5804e 0x251c434886d03b2 0x15a43a684eb18a2) (w 0x246436781a50ea6 0x19cc33b86750d22 0x2ac3a783ed092a 0x1cfc3aa87490e72)) (q (w 0x246c5c540ab804e 0x26b45c5460793a6 0x9c0648485070e 0xbbc50a8b088c97) (w 0x1b7c013864b05d2 0x2ac0a88d571af2 0x1d32055c0270192 0xfb46058af11a72))) (q (q (w 0x24640d2464b8e9e 0x134c3a78b590cee 0x2ac217875314b6 0x65430341a5804e) (w 0x115c38e864b0c0f 0x296c2698755034a 0x9c055842f0ea6 0x35e430386de834b)) (q (w 0x10bc3a981a51aae 0x2ae01380c90156 0x1d3c60587910dbd 0x7341458926834b) (w 0x192e2b487528517 0x217a418c2f31199 0x21a61218c0b15e2 0x102c3a2844b1a25)))) (q (q (q (w 0x21a44df886d8e3a 0x10bc24a867d1162 0xfb43a68da50ea6 0x2ac36385070e9e) (w 0x26bc6ab4913804e 0x2ac064891302a2 0x21a450a886c9227 0x10bc24a867d1162)) (q (w 0xfb43a68da50ea6 0x2c2436385070e9e 0x244c174802705de 0x285436f40ab8156) (w 0x2c240558d571af2 0x32448982e905de 0x36943a98cdb004e 0xaac16940ab804e))) (q (q (w 0x21b66c5864a90d3 0x250c2a083291379 0x19d448c86cf0b32 0x1c7422b84910cee) (w 0x69432584eb0c0e 0x1d44436874f09d6 0x2ac3a688690eaa 0x10142b241a5804e)) (q (w 0x16642718591122a 0x10ea303c5410eaa 0x13ac30386d31232 0x160c26484d30e9e) (w 0x694217875314b6 0x21a43aa82430e9a 0x355a0d2c0270156 0x3240d28151172e))))) (q (q (q (q (w 0x361c3a841a58156 0x2ac17987530ad2 0x30220d2c027034a 0x162c46389150252) (w 0x21a4163834b16be 0x121406480ab034a 0x102c3a240c98486 0x19cc44c8b670253)) (q (w 0xe2422181510922 0x306411780d91362 0xaac6298be30646 0x162c463874d0696) (w 0x6da163c75319b6 0x314c5f18323015e 0x181e1a5858b0556 0x1d4c584842f058d))) (q (q (w 0x32417482f305de 0x9e01380ab034a 0x1bcc19b80611271 0x1eac4048af70e62) (w 0x210424040ab902a 0x1cbc37880df00c2 0x364436e40c98f52 0x69627587910dca)) (q (w 0x83403088d70901 0x3240d287b10df2 0x95c0cd80c98156 0xb1e4c38a7113a6) (w 0x210617d835b19fd 0x2bdc39880511239 0x20543d588091082 0xbec1ad8c1e80a3)))) (q (q (q (w 0x1cbc616802490db 0x1f343b887f510da 0x2dca3fac7a9101e 0x2c364800d036a) (w 0x1b7246bc2fb06b6 0x9a46a186e515b6 0x9a449c41a5834a 0x1cdc37c80df00c2)) (q (w 0x355a0d2c1a50f62 0xda2489cc1d06ae 0x25c4385491b99da 0x280c147858d0db6) (w 0x1b6c0ca86fa924f 0x249c38a8d851b22 0x249e3898387070a 0x3bc24888450629))) (q (q (w 0x102c38548458892 0x249c194884512e3 0x1c1438d8713041a 0x76c5d54927804e) (w 0x214416982d70536 0x66c4c384850b1a 0x26be1c28257070e 0x95c4d78a030191)) (q (w 0x261c1c383850336 0x1e0c10688448193 0xbec1ad8d811602 0x325469e48458652) (w 0x17fc2e782d30536 0x211442884910cfa 0x3243fa8329090a 0x32666e840b124e)))))))))) (q (q (q (q (w 0x121436d89ad1225 0x5441c3838b046e 0x1bbc17d8c42908b 0x251a489c1631a3e) (w 0x29e435686d70916 0x21045808783041a 0x95c19482fb10da 0x5441c3838b046e)) (q (w 0xe2c11b8913051e 0x246c66e8151070e 0xe1c1c58237108a 0x9c064815102c6) (w 0x120413488d88193 0xa6c012448b80c2 0x210611d8292804b 0x211639180e10f41))) (q (q (w 0xda2436cc350e31 0x15a438c49139766 0x249e38b8d8b1237 0xbec4c3835b1b25) (w 0x26f66168aa2935f 0x1ff43d680250e65 0x15a416987d10ef2 0x26bc4de8cd7004b)) (q (w 0x19446c589af1592 0x249e66e8027124e 0x2af460e49bd8192 0x1b6c37d8d31032a) (w 0x1c543898d851b22 0x261a535c7050e36 0x244a46bc91711ae 0x66c489c38b0506)))) (q (q (q (w 0xca43fa8051034a 0x26f453588d7058e 0x288a163ccdd004e 0x1cbc275832904ae) (w 0x2e841c3838b0e62 0x235c163815102b2 0x33744de8a6b090a 0x76c24542c7804e)) (q (w 0x2ac01282d70df2 0x142012c05304ae 0xe1419487f5034a 0x9c53589af004a) (w 0x66c4898386804b 0x29ac16389af004a 0x32466e8027137a 0x940ac8c2e804b))) (w 0x26f453582c7135e 0x960648cdd004e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,4427691501835755520039),(3,14794586003383372562438),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634576),(9,11143157505202449629224),(18,5111645121197224829142273469308959),(19,869281596011044889),(20,18943669321190374361728578988364128290),(22,12323911287395169468492),(28,6494024117452704669832),(33,321263112565330333312722423503567937839244),(45,3948040131521341489184),(47,82209907429036952849022983),(51,122406174417886809864421391),(53,1085491220019667089),(62,623997346629702119525748932776),(78,6511279955996864819152294406127648),(81,6368958896100940945220405467365416),(82,15532383704339938705427),(83,66196547657538609962229900),(85,41875550106091179337440640773608824863),(89,703177750965524787600633831443),(96,116560246309013),(101,1425454),(109,123615100178952994481725446),(110,1012654900665982928595003260938),(113,508924352159498257),(126,86322065391674),(138,981886983952629915),(139,15369126026),(148,133601266712606),(162,716158662683533451),(165,788217906391629969),(181,8855139800492855271457),(218,11208376458),(219,11476811914),(220,12013682826),(221,15234908298),(225,13355929156955920621615),(226,14905419600110310195234),(227,11342594186),(228,11611029642),(229,12147900554),(236,23757471843),(238,161630893957126),(252,11208425609),(257,70124486732194071539032209),(260,2170465435547780508135207559380998),(264,12550717587),(265,10994736881380184383498),(270,95669055742090),(271,102266125508746),(278,1360122824748253201),(301,1360019),(304,16241868966),(310,123616834470152191827386402),(325,1135039613222002857),(330,1080969475564880016),(331,106696890622551815101317200),(335,1378164161628233746),(339,1121529913046163637),(343,133603213598858),(344,1089973376486105234),(349,114859759342597481028821024),(350,517249969341432039186687935647780430217282),(381,106115020071065),(383,139104932503705),(384,869287647553724561),(385,16711688361),(387,16443539660),(398,41875732781485715690023398250050756655),(437,623997344747949569275357003930),(460,36271980896493828345233474),(465,10588913034053053308957),(471,5132068674705845428604814451237044),(474,16711852185),(475,1126033510123397274),(481,13429788193594314203180),(482,1558298803491528733),(486,1581225),(490,1139516821147680940),(507,12550865077),(509,1085492868750647441),(524,1139547611231649980),(528,16980533489),(529,465519862336850895076083253388),(541,13577366650333239771233),(542,16242155675),(552,123314123386407213708361757),(556,2515266406971510306941989988876316),(557,125359426871515),(562,12349227146),(564,125359158419613),(575,1135030266232520860),(576,12987016787981636993041),(580,297137347420929252496962289698),(582,626473226892803397595906343085),(587,41210936004201783134627719979244945440),(594,1982691),(595,16645005491),(613,123624987840961327449432082),(614,13577348635934797078569),(615,7627077364375599745621268613234728),(616,1621361843598065704),(621,136355549880488),(625,9298140884736309698590),(632,13429734148749316948012),(633,2515288693821595332952751874785324),(634,13429788193594314162220),(638,9335178522163913654445),(639,138554573168844),(640,138554573168812),(641,131957301805228),(642,76171219038349435975999696),(651,240188176272918691969226989599),(652,76473708765677926038864052),(653,15906513073),(655,1139548710609158337),(660,16712097973),(664,138005421383873),(665,1130538209128112274),(667,16443195571),(673,309521584144376938896866738210),(676,1908920),(678,2434178864865468816020628893401122),(679,13724936103172250435636),(687,869297544769175725),(688,16711688297),(689,626472622208523625060424384684),(690,1135041812513849524),(691,76171551124784806201032882),(693,26106331250),(695,13577348638134156230704),(701,1445681871819456526),(720,132506722255014),(721,1026919682631073959),(722,264946673646399610962649014289),(723,139104932995265),(726,9335178535360401998001),(732,14351864145614343323654),(733,37783101309053563100954672),(734,14499438098204019736582),(735,1825580289944514897476308764278790),(736,14315123789751604543522),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,1878104952422088730),(741,3023169),(742,360314361623134222),(743,3547451),(744,16711688309),(745,9298276025712023183453),(746,3318029),(748,3481873),(749,111526358554691710335696904),(750,3547409),(751,14499591230488700059682),(752,3318037),(753,10293733599277256081474),(754,1765424249612419078),(755,3318039),(756,14206428078128464511811598),(758,3318043),(759,3416349),(760,32644945142687316960469018),(761,9224218816400803995787),(762,3023135),(766,3514655),(767,3547423),(768,14647165183078376472610),(769,2515266397298923014271456770277404),(770,14499591248083033849922),(771,1139544309341053101),(772,26307657842),(773,15973703867),(774,3186983),(777,3350823),(778,3186987),(779,183629113409616),(781,3350827),(782,6146189136449948229232385472061454),(784,3481903),(786,34155991687194967395319822),(787,34458075442046894512341010),(789,1121527164266995881),(791,3383611),(792,309519165923712734181814820878),(795,309519165923766777377276010522),(796,990912328102273181),(797,3350845),(798,9799024707),(804,3547457),(805,136350045986846),(806,117570471193471488694116358),(807,27112964210),(808,1085473625417654417),(809,27381399666),(810,14942313105852063088706),(811,15052993570294320398402),(812,3219787),(813,3023183),(815,3481935),(816,1026926830597578927),(818,2842945),(819,32342160285446053338234894),(821,3514715),(823,16309428443),(824,86871217618974),(828,34156139337732941200875552),(829,3219811),(831,3252597),(832,3285347),(833,3285357),(834,37783396411922745173442592),(835,309519165923789298674753200160),(840,3383659),(841,32644945066125572801159182),(842,264948790484262715057731133471),(846,133050705985650),(848,131951194357872),(850,11806479192865622130720),(851,139103523545307),(852,85771705991196),(853,954864286542536840),(855,3383667),(856,3416435),(857,136349240868984),(858,8892402627796627038377),(859,32644945066126123295170586),(860,9799024746),(861,136355885326525),(862,557139818393957665187208216715),(863,1466506),(864,2842959),(865,11585118278274758623261),(866,3449209),(867,16980533486),(868,1026919683100868776),(869,11806208973589243494429),(871,3416445),(872,114852565031343941682167851),(876,87421711761561),(880,133605763694638),(881,1085495067303846033),(896,83572682735640),(911,95669055742107),(912,28991684622),(925,9224214307853307166858),(926,9335178533706638016542),(939,76473782584190413989183692),(940,3948013091777675517966),(942,102264380407866),(944,105562915291200),(945,137451504255123),(947,119856566452314),(949,123155101335648),(951,116561923948682),(953,109411771653769707727052827),(955,34156139261156903793066016),(957,309517351944471313702795296782),(959,1507367),(961,1135006073687965820),(962,9335178535360200933549),(966,539798077935070602788583456815),(967,2039992),(968,34156139337730741036646417),(969,9224398977979896799386),(970,1072131638821683270691806502926),(1038,8264925050529462878257),(1039,13429788191944845393964),(1040,76473782304933148607332490),(1041,864786795631353905),(1042,183626025934922),(1043,1121502421899804825),(1044,3383583),(1045,2629919),(1046,37782510927659966457446429),(1047,1292568831210160160),(1048,139104933011649),(1049,10551947470165694996502),(1050,202867479421002),(1051,1292568830941724704),(1052,1139548161054187691),(1053,8264979067335235330075),(1054,3383599),(1055,12986944725439260139551),(1056,8855504605810728960144),(1057,1139516820207952017),(1058,8043618171433854951451),(1059,539769061058762446553242501160),(1060,139104530219189),(1061,1445681871819456550),(1062,466995),(1063,3481963),(1064,1135030266030686301),(1065,11806425149669892284448),(1066,8855419025868775497821),(1067,2482463),(1068,8855139778499468304443),(1069,10551947470165694996494),(1070,11142315338119512449038),(1071,747772005199160331514836926478),(1072,1008911880251637793),(1073,123705729622158),(1074,11806479192865622130736),(1075,76171551124784806201090233),(1076,16308986040),(1077,9261351009073577173159),(1078,136355683434520),(1079,2048167),(1080,1364608281359892494),(1081,19647258443765338347929626),(1082,123708011438222),(1083,8154325639884241059904),(1084,130857454813359),(1085,16980492507),(1086,19647258394216945615552526),(1087,1589839395187032124),(1088,9298280542513307353309),(1089,123705729695897),(1090,9297875165764312334382),(1091,1292601819780579388),(1092,3514721),(1093,2892097),(1094,309514329630138468605683433504),(1095,29319845686888028321480733),(1096,132504104542368),(1097,2951812344557387202574),(1098,1292586425543950368),(1099,3121473),(1100,3383643),(1101,2892123),(1102,27808651491857247890653210),(1103,3416379),(1104,2580767),(1105,3121499),(1106,138548264124540),(1107,139103523578077),(1108,1589806406616612896),(1109,1445681871819423758),(1110,9335178527110843547804),(1111,66497856896837421320347796),(1112,3547439),(1113,1958072),(1114,1458351),(1115,2048175),(1116,11806425149670160719904),(1117,297135834677144667480610062360),(1118,1932159145617358880),(1119,11745443982),(1120,14315123807345938333762),(1121,139105000005820),(1122,75566645222872955865129133),(1123,16980492475),(1124,788217906391629963),(1125,102815075917971),(1126,139104933011640),(1127,2048178),(1128,1126033512875180210),(1129,137455262802098),(1130,9224214307851964899467),(1131,9187347844601784541337),(1132,1589797059895279630),(1133,1196170),(1134,102815008776282),(1135,96217939001483),(1136,102816082550923),(1137,136355683762240),(1138,626472924476817994559859818664),(1139,19647258394225192422604814),(1140,120407261962387),(1141,3383631),(1142,16980533432),(1143,23690084366),(1144,3416411),(1145,1135044010932404336),(1146,139104933011688),(1147,2744607),(1148,19260899342),(1149,1085473625686253728),(1150,1139543209829310624),(1151,1134992872366907451),(1152,37783211921949165929889821),(1153,8929061886975671803965),(1154,9298280542513911333085),(1155,19647110820264355939139598),(1156,74957828291418468139728920),(1157,9298280541963283046608),(1158,8265123215508995563547),(1159,8781492448984833335435),(1160,1771099121151472033814),(1162,1126006022265544878),(1163,16711983288),(1164,3481969),(1165,136349643333656),(1166,94905289007684416478355482),(1167,11806208971939372072977),(1168,19647110820272602746191886),(1169,37783211921949166198521888),(1170,9298010295746184970396),(1171,41875590807094370170079760612017430559),(1172,1126002723596443802),(1173,19647258443769736931311642),(1174,15101239456),(1175,16616688737389691836617105506075492358),(1176,11142315338119445266446),(1177,19647258394225192691040270),(1178,1008926723725811808),(1179,1080959577744744497),(1180,32340979549718945017839630),(1181,1116994973847191595),(1182,13355929156955450859567),(1183,3416427),(1184,1080943079768596527),(1185,14020088508102268911676),(1186,75566571580014598082756672),(1187,13577366650333239574576),(1188,16711614569),(1189,7084252354570109820987),(1190,981886983818403978),(1191,1359923),(1192,1116998273120706712),(1193,7084387452663326171179),(1194,9298280542513307353300),(1195,1135044011537268948),(1196,720663361889640587),(1197,16308986022),(1198,15101173920),(1199,133603213525146),(1200,8818412964777196601498),(1201,106115221528736),(1202,1013397337668722827),(1203,29319845722916825407553568),(1204,986376289995956366),(1205,16712106153),(1206,8154384215269987958920),(1207,8781519470030828453931),(1208,133600864059416),(1209,1085492869623087313),(1210,11806479192865420607517),(1211,2951812335760220307470),(1212,1558296054712459293),(1213,4612194984015327617084),(1214,133055940337760),(1215,136355684155504),(1216,13356005721448725102666),(1217,12416385161),(1218,1121528814340014256),(1219,869298094524833945),(1220,12765628834750780399645),(1221,3948044635120968745002),(1222,481939042373165098),(1223,29319698112917294823981070),(1224,10551803340134145040406),(1225,16309403835),(1226,5756068777307792465944),(1227,1139544862452711644),(1228,62870636630567371377090700),(1229,12765709907790813421594),(1230,3579082731499056005146),(1231,1126034063570518203),(1232,72845455256526777952116878),(1233,436897547735875616),(1234,1126002722589589565),(1235,61057026490673648194666635),(1236,132507124908201),(1237,1585333595798052896),(1238,5111721875595354611154390537666705),(1239,74962329909534578682601625),(1240,1139540462862344379),(1241,869297544769020057),(1242,616566981956874076480680198176),(1243,95669055742095),(1244,626471413319597518921848758476),(1245,333283966692048910),(1247,1139516820946133137),(1248,229254349152330),(1249,1008926170479853643),(1250,16712081577),(1251,13577312604388260847663),(1252,1562802403186180128),(1253,15906644173),(1254,11879653542),(1255,136905171419305),(1256,130857051824297),(1257,136902151209120),(1258,37783396483989137116569680),(1259,16712106225),(1260,1139547611231781084),(1261,1855536378965262368),(1262,94904624852840169098043423),(1263,1139516820946329760),(1264,76473782579687914745856205),(1265,12765561280205473407007),(1266,123708817023135),(1267,1085492869623152852),(1268,436899746356125713),(1269,4169401058203879604255),(1270,190222693007451),(1271,5030631858816684341304442052935711),(1272,1418702609883824188),(1273,136905372827856),(1274,87971601801355),(1275,11806353092076122865689),(1276,1139516821147566234),(1277,1288047087694594065),(1278,360305564456271886),(1279,360305564456271889),(1280,16712106177),(1281,2048241),(1282,599228869677632616745851420703),(1283,34155991763778153507848224),(1284,1126020867820175387),(1285,157786093346842),(1286,9335178530961013186717),(1287,123617277192009961460531234),(1288,4612172457219889520669),(1289,136905507086549),(1290,106114483200145),(1291,309519165813032273038830600224),(1292,12765709907790410276893),(1293,2271899778577775211286597128749090),(1294,34155991763778151360233489),(1295,106114684551229),(1296,106113609998385),(1297,75262421235841874316984368),(1298,8117414157133615824923),(1299,1932097572630626384),(1300,2951812335760220307473),(1301,10738720783),(1302,4169297444625050714129),(1303,16308961427),(1304,139104932921557),(1305,4612194984015260246045),(1306,2048233),(1307,1085498366040080493),(1308,101165808476307),(1309,133603213639846),(1310,28521873422),(1311,19647258430245742634549270),(1312,15302631628),(1313,1558314196654317597),(1314,1085473625686147217),(1315,1126020867819135003),(1316,2039961),(1317,123705729687694),(1318,2039977),(1319,72542670448848202592682128),(1320,92919471218833),(1321,1085473625619144864),(1322,13577366650333239771216),(1323,34155991687204313848217632),(1324,13577925098886459424816),(1325,16712007873),(1326,4612095871834082484241),(1327,76473782579687914410311892),(1328,106115489833113),(1329,544757697290793403921059741836),(1330,139103523545245),(1331,227056735232074),(1332,194071386398794),(1333,343044506611145141463441764669294014357528),(1334,2744641),(1335,133053390569618),(1336,136902151209136),(1337,227055325896778),(1338,209463139852362),(1339,9224466514930870468746),(1340,130873008645351149733797930),(1341,16980582581),(1342,37782916796570231252451357),(1343,11806479192865622065184),(1344,136904298660000),(1345,16980517083),(1346,139104932921525),(1347,9261387048868061602004),(1349,1630397080600928354),(1350,13577925135720098955312),(1351,1855611147165237296),(1352,9224218816400803971211),(1353,3579082731498519134234),(1354,27716616206),(1355,14020088505352482938909),(1356,309519165923712737481087778833),(1357,123615100291544634567647238),(1358,11806479192865420779552),(1359,11806479223652350337056),(1360,117269494144196338226946082),(1361,5111781294600513032167596247744543),(1362,125359426871453),(1363,125359426764957),(1364,16309428411),(1365,11806208973589042167833),(1366,122105197422654854925770786),(1367,1126002723327918234),(1368,3579078226246403072026),(1369,37782510941170765541007377),(1370,1071984269831037097),(1371,194069977063498),(1372,3579082731499056349216),(1373,981870484633411611),(1374,869295895300276381),(1375,1071953480082866345),(1376,9224218816400804126867),(1377,94905289007702009469853725),(1378,10551947455322220896270),(1379,136355885498548),(1381,1360178899908419598),(1382,1657454962584191024),(1383,16711565465),(1384,1507503),(1385,8043465016613079097377),(1386,11806208973588706598929),(1387,986376289995833483),(1388,626473226745148367570164220060),(1390,8855274904080005603375),(1391,15369437304),(1392,11031603344631304355874),(1393,1085473625619234989),(1394,8855139785649448001595),(1395,986391685037899935),(1396,96718677547955175890878481),(1397,1139531115805270173),(1398,1121528814340161702),(1399,584376614251204040031361687691),(1400,86871082655759),(1401,1657386792259026961),(1402,1121502422637977753),(1403,8855274911783164182555),(1404,1504264404458881038),(1405,864777994169081871),(1406,1089970077414260850),(1407,68915892971992665942253714),(1408,837768498281513018),(1409,190770636734478),(1410,136351925035066),(1411,71939498793112749145948328),(1412,810742502202261534),(1413,37783101309053013345042446),(1414,37783101309053011197304846),(1415,864790096045736000),(1416,1085464278964977830),(1417,7084337941660231131200),(1418,1085463729074913426),(1419,864793943463911488),(1420,1071958427885191337),(1421,91270136619150),(1422,990912328102273178),(1423,986399381619163229),(1424,1008893738108059706),(1425,9150287705671201398812),(1426,9150566928848098377817),(1427,1589823999741927438),(1428,183625623232592),(1429,1504261105521393678),(1430,87971601817747),(1431,8301958174457740894356),(1432,788217355763310608),(1433,120409074032811),(1434,50583642390542),(1435,87420973490319),(1436,102815008776338),(1437,783713756672819338),(1438,133055538372754),(1439,1089939837421527146),(1440,9298172442926768193692),(1441,1139547611231781052),(1442,869297544769216672),(1443,12550865043),(1444,6899802946929127669784),(1445,9335178535360401997996),(1446,36574175493945280184918033),(1447,138004280074406),(1448,1026944424327389329),(1449,8892141388779454971934),(1450,16980517051),(1451,123159598211216),(1452,1585329197751697440),(1453,1071958978312134825),(1454,8892141388778314014750),(1455,1139516821147680944),(1456,9335174030106943537182),(1457,136905372827824),(1458,9335174027362191507637),(1459,1558304301117038618),(1460,9335178535359059763357),(1461,9298285049412207788210),(1462,14020088509750865256508),(1463,2048184),(1464,1139544861982433437),(1466,106114684625056),(1467,91270203826323),(1468,1135009369000632363),(1469,131955691233424),(1470,1080987620392738960),(1471,623997044361407792359927455888),(1472,120407731724443),(1473,138546787344459),(1474,134702523916454),(1475,8412526040113757872274),(1476,1071953480082833547),(1477,7121294485151041167390),(1478,8892199937224012447774),(1479,8892344068353730928655),(1480,102815008776330),(1481,12550660238),(1482,309514329630138468605683433501),(1484,96768768688297),(1485,828754701151576208),(1486,1585329197751664672),(1487,131957301805227),(1489,1634859997224173600),(1491,139101174407344),(1492,1134986279256858705),(1494,8781717634463827353766),(1495,106115490029744),(1496,1139531666702287002),(1497,12685082805),(1498,132507124932784),(1499,16308813971),(1500,73449327879534231757643840),(1501,7084252339176946802713),(1502,9150666055327558205606),(1503,7121168378860896133150),(1504,720663362090942603),(1505,788217906391654539),(1506,16309403867),(1507,120407731724430),(1508,131956496572560),(1509,1621361843598065703),(1510,9224471048770557460647),(1511,869295895300268189),(1512,76471679380617293550944424),(1513,1008885488952279121),(1514,123706803478673),(1515,136904768422069),(1516,136355683713082),(1517,1116991675178483832),(1518,190222692999194),(1519,1630361895557619754),(1520,9298023757610624966720),(1521,133603280773290),(1522,133603213639849),(1523,124806650757288),(1524,1026923531391565992),(1526,138554908754100),(1527,1089950282312196177),(1528,75566276283478535056892058),(1529,842272647530389658),(1531,6936818042713054355603),(1532,7121285483450149871763),(1533,708174246064032542235635736590),(1536,1657452763560673297),(1537,71333560125763489681858699),(1538,13577366650333239312401),(1539,37783101309053561758679057),(1540,5132068674705845428602065605001393),(1541,8855148803289835233310),(1542,12349489327),(1543,1026923531391565991),(1544,125356876431532),(1545,22416072718),(1546,136902151119017),(1547,136904432885932),(1549,76472970648190606449524875),(1550,810742502202212376),(1551,98967590600810),(1552,1026919682631098536),(1553,76171551102239317522006188),(1554,1071953480082833451),(1555,86446239585456102966550542),(1557,166029410197518),(1558,1507379),(1560,1008905284121591904),(1561,702645114417979425),(1562,133051108499480),(1563,136354475171936),(1564,136355684024416),(1565,711654509138894875),(1566,136354072518746),(1567,136355548913776),(1568,15385066493217536729117),(1570,1008885483583037465),(1571,225322920576877649162462814222),(1572,16644980842),(1573,19647110815760756311769105),(1574,2040037),(1575,8855301942176215605295),(1577,1094480824873885835),(1578,869298093786661009),(1579,6936696433977169379421),(1580,10551749296938616569873),(1581,86441553675605619815735313),(1582,122408351372412926619615298),(1583,123315045737123898500644930),(1584,6125535304028468298201679662481442),(1585,46849454592792328503812110),(1586,12987070831177367158816),(1587,20771215915288153484462596383238602758),(1588,720663362090967179),(1589,14020088512499308765244),(1590,1139543212782551252),(1591,76171514199768713013887147),(1592,8892402627797767815313),(1593,8412728722437417705617),(1594,1026944420837302417),(1595,1657386792259166225),(1596,9187573055923261546705),(1597,229254349152282),(1598,16779190447),(1599,9298262498974652268700),(1600,106390084321065885076029457),(1601,1026944424326987921),(1602,1441249191900184608),(1603,1360184397399375886),(1604,1855545175863328785),(1605,139103523578016),(1606,1292559484488859662),(1607,15385147560759608696863),(1608,170157800778040553344717729201773397532706),(1609,72846562308897768608211089),(1610,11585037196439035723823),(1611,1657386792259428400),(1612,1914091971019546672),(1613,13577348635934797013040),(1614,10551947470166701637663),(1615,12349464745),(1616,123709823328401),(1618,136905372442797),(1619,131951059804241),(1620,871585959134110364018242494496),(1621,8781483441235420299406),(1622,8781492448434943303822),(1623,16712081592),(1624,1288055334098952214),(1625,1071952929924194446),(1626,564566551012904980684949651611),(1627,9335137999663073198253),(1628,76473782548155018826449053),(1629,19948530510337430280814598),(1630,8892357563211104788625),(1631,2398346971401226027025),(1632,864770297587687439),(1633,3948013076934201393166),(1634,7084261355171288047631),(1635,9298140877039728304144),(1636,123160135082128),(1637,9298239962829606625341),(1638,8855419025868774957083),(1639,34155733486830477442932768),(1642,37782879876034095910985742),(1643,138554706460793),(1644,133055537684570),(1645,133051511152670),(1646,1507497),(1647,1359929),(1648,96725207695351221758197774),(1649,76472675437228434505547921),(1650,792357796324418850233786949664),(1651,9298248970028995846237),(1652,66498483964537087903039633),(1653,16308961461),(1654,16308936857),(1655,301758769300455438),(1656,90068331206513149497139210),(1657,122108185952827929656680482),(1658,702640713217089569),(1659,1445717609303212064),(1660,106394622792077815088644128),(1661,8412526040113757782044),(1662,13355924648408021164079),(1663,1080962878159519856),(1664,1135026959979126877),(1665,7084252339176946802719),(1666,1139547611097333965),(1667,3948040130967558660110),(1668,1562817797959811164),(1669,7084391983756851953728),(1670,1026919682966642856),(1672,10551803340134145040398),(1674,869262905857409130),(1675,34156102417190208386867217),(1676,9298140900131283918875),(1677,1116994970222714923),(1678,29319808793381737081315342),(1679,702640713216827423),(1680,9335169500120178032760),(1682,27716567054),(1683,94905289007684416478371869),(1684,710653754026866816392620867631),(1685,15200680128819680215100),(1686,1080966172666880043),(1687,5111761487559441564054505501360142),(1688,869295894763380881),(1689,4543616315732389673539115950669871),(1690,1080963428250927248),(1691,837756396002205711),(1692,41875550106091177529371455989481717774),(1695,1085492867475398840),(1696,871582328962153358146192801816),(1697,4868238866329340970683740094455835),(1698,869297544030847121),(1700,8855301930079440609313),(1701,864774697848676383),(1702,711652310518341665),(1704,9150454358652851724408),(1705,981883686357368922),(1706,702645111263338527),(1711,9150422813660022513722),(1712,106394622395774242019573792),(1713,810742502202146832),(1714,9298275989428407902297),(1715,9298275991627162722397),(1717,9298239962829606887517),(1718,136355683483678),(1719,7121253957702868148336),(1720,1089970077414260857),(1722,708177870553815886262413033503),(1723,106394622792095407274688544),(1725,91282754799923772919242790),(1726,16846315704),(1727,91281020670894842747076622),(1728,8043649714780571410522),(1729,309519165923712734181747466254),(1730,309519165923789295375412879377),(1731,138554774134971),(1733,16712081601),(1737,1117025760575848616),(1738,74962329909532379659346065),(1739,1126003273486409882),(1740,136349106462736),(1741,136355683368976),(1743,1089950282312065105),(1744,16711688359),(1745,16711688376),(1746,2040001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2525002,get4 s2525002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2525002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fc03783ed0b99 0x17dc2e4838480a3 0x58c2d28c5b04ae 0x280a029c0ef041a) (w 0x29743f140c99afa 0x69640d86f70e6a 0x29c2163c0c9124d 0x31fa245cd35059a)) (q (w 0x66c41389d3046e 0x7c16280d48b9b 0x107c06042c58562 0x2dba20fc2d301a6) (w 0xed42b247f58a62 0x29ac2c182430916 0x1fd401382c70606 0x160c53588d70b9a))) (q (q (w 0xed616380270606 0x1c543898d850db5 0x1aaa2b2c7050e36 0x78c5cd8191003e) (w 0x17362b282d7080e 0x1aae24289ad14d5 0x1fd601382c70b9a 0x13ac36b85710b35)) (q (w 0x33fc5ed820d14f2 0xa2460f8b010f06 0x261c1c5832904ae 0x107c698819b05f6) (w 0x9c2e687f50336 0x961da82c7004a 0x159416980b10589 0x95c1c142c599ba)))) (q (q (q (w 0x107c66e89ae8707 0x9416286ab0336 0x9601382c7076a 0x251a162c4eb167d) (w 0x1b7c35682c787ea 0x2e341448a790e9e 0xe2c1948b8b04ae 0x64410682fb130e)) (q (w 0xb5c0f186c88323 0x1bf21dac2d319da 0x1d343aa80270322 0x22720c8c0250e7e) (w 0x1aae61d85cd8762 0x1d34501858d0e8a 0x173c6168c948feb 0x1fd43a789430dae))) (q (q (w 0x64438e8457066e 0x1cfc3aa874d041a 0x1e3c3254191804a 0x940c887f58ea2) (w 0x3bc5058c5a804b 0x19bc38541918892 0xe2436d81510322 0x1c6c37e8285142a)) (q (w 0xba460e835b0e0a 0x9c01282f105de 0x1bf450a85648323 0x64417782e9183a) (w 0x30d4013802505e2 0x9417882f30e32 0x31ac2484191804e 0x18d431788890d9a))))) (q (q (q (q (w 0x1c4c19b8457123a 0x6446aa86fb01be 0x1bf4382871b0e32 0x9c01282f105e6) (w 0x1c642108c34804b 0x64601285a7004e 0x296a142c8ed0049 0x76c124883d151e)) (q (w 0x246c1fa806105ae 0x95c36d82850e2e 0x1c5437e8385137e 0x941af8a610322) (w 0x16944b84285804e 0x9a42b487170e26 0x307450a86db02c6 0xba417982ef0e32))) (q (q (w 0x1c140c88715050a 0x9c1af8a610dfa 0xfb44fe4285804a 0x1bec06f8d5500de) (w 0x1c5438286fd050a 0x2dba0c8c0270322 0x940c8858705e2 0x235e1348a1c8acb)) (q (w 0x1cb41ac828919f5 0x347c1c3838b12c6 0x1f8a489c15102b2 0x1ebc37b80531506) (w 0x14342d386511a2a 0x27ba029c2f10b2a 0x14c178887b0f1e 0x16b62d683848ca3)))) (q (q (q (w 0xb4c3c78d210a6e 0xbc466e86510b6a 0x94142819100a6 0x1884037824a80a7) (w 0xa6c0ed83170c66 0xb4c10680df05ae 0x15a43d6880b0e66 0x15940c882f1050a)) (q (w 0xa14012891300a6 0x1e3a029c19105e2 0x15960c8828585e2 0xed429b835d0b59) (w 0x141c2c382f105a6 0x336c3a583b58d8e 0x64401285650ea6 0x305418e402580a6))) (q (q (w 0x362c1798349070a 0xfb414b4053804a 0x362c38a84eb1a82 0x14c37d84570e26) (w 0x9c38c80270e36 0xbc456f8d3e80a7 0x76c12b80508323 0x304416b80518abe)) (q (w 0xa1401282f115be 0x14c17888690322 0xd244e94053804a 0x6460a88d550e32) (w 0xd141a38c1519f5 0x2bd448b89d3104e 0x26cc39a428585e2 0x5640c882f1050a)))))) (q (q (q (q (q (w 0x94013805302a2 0x6461f783de80a7 0x940298d871869 0x16445014285804e) (w 0x24542608566863b 0x163c1558a3b1326 0xb5c57180508acb 0x15942b487ff1822)) (q (w 0x14c2b6828505e2 0x91a028c0250486 0x1cb467d405390e2 0x27e42218c62850b) (w 0x329c578822f1362 0x90c50182931082 0xe1c0a88b5f0b16 0x159601280510696))) (q (q (w 0x942b281cd07a9 0x245460e456580a2 0x15940cd82830512 0x9c1218b5f070e) (w 0x144012834b0b16 0x159613480528337 0x307438c86071869 0xba417882f305de)) (q (w 0x9401380510336 0xbc443487f480a3 0x14401280270dfa 0x5fc07c8148804b) (w 0x359c2b48ce6804f 0x22c41618d7e80a3 0x3584004867d0562 0x3e602e824300f6)))) (q (q (q (w 0x76c5c0814f00a2 0x9c61982d305ae 0x280c6c580250b26 0x337452740278192) (w 0x5fc12180270193 0x13ac5a6419b804a 0x29e44a38ae48587 0xfd43984567841a)) (q (w 0x250c3ef45ad8dba 0xb5c29d886e8ca3 0x9a42b3478f85a6 0x159e36e872f0e62) (w 0x1eac3d782690585 0xb0e38286e50f52 0x16b42b347f58f62 0x125c162859e8acf))) (q (q (w 0x1b3c2b383370b3a 0x19f433b86751232 0xb0c4bf80510922 0x335c40d42c39866) (w 0x3e45e342c38586 0xb5c0ed886f0b26 0x3594591845705a6 0x30cc0128da30586)) (q (w 0x9e013878f0336 0x28bc0a480f508c9 0x66e0388ad681f3 0x28e4161cb370299) (w 0x9e01380250312 0xec162ca3908c9 0x614232c149029a 0x236a013c025004e))))) (q (q (q (q (w 0x125e012817f165a 0x5fc2b3c0f50291 0x236a24bc025092e 0x24f439745ad881e) (w 0x24f43f2478f8e52 0x1a443c78a97101e 0x209e33a86cf0ce6 0x1484200839b10d5)) (q (w 0x2144283882709d2 0x210429d82d89083 0x2106501858d0702 0xbc461984910f1a) (w 0x1214501858d10a2 0xba4177800b092e 0x9c1c08507176a 0x21046af478d8b5a))) (q (q (w 0x2ed4005878d1952 0x121450185070b1a 0x30cc17782f305d2 0x9c1c082f1092e) (w 0x2b0c396478d8b5a 0x2c3c18d53183e 0x53c0208c029083 0x13a442081d515de)) (q (w 0x32a433e88270b9e 0x12143fa840b10a2 0xbbc17982e9004a 0xdfc17884971866) (w 0x1e342d680270702 0x1e3601d807a892f 0x90c3fac149029a 0x125c420c025104f)))) (q (q (q (w 0xbbc0e4807c892f 0x84048407d822e 0x62420782c28123 0x1f8a08bc025092e) (w 0x10345c344979486 0x280c130840510d6 0x280c2838bb50b26 0x9c1c082ef05d2)) (q (w 0x76c130486b822e 0x19f445888718492 0x366c6b0826900ca 0x5fc435897f00a2) (w 0xbc4179811702a2 0x2362013c025004e 0x2bc59d405180ca 0xd6c47d411791b6))) (q (q (w 0x2cb42b388da90d7 0x9e013884091b3 0x522420cb2d0585 0x62416188fb815e) (w 0x1bda013c025004e 0x19437a491380ca 0x366c4758190922f 0x2e4c02e8ca90ce6)) (q (w 0x362c0a88a030b22 0x9c0128d87030a 0x249e1218c4e8323 0x35ba4c3c5071351) (w 0x313454349a98512 0x267e2c7899e935b 0x31a243cc50b10f1 0xbb45eb49af82fa))))))) (q (q (q (q (q (q (w 0x11b623689b89363 0x219a410c58b1041 0xb245d948678b1e 0x122625584889367) (w 0x150a246c1d30919 0x12b450d45438366 0x13ce25684f29373 0x312a4dec18f18e9)) (q (w 0x55468b49bf82c2 0x27f66a18c0a93df 0x302250dc1d51925 0x155c2364a1d8b16) (w 0x12be257854288db 0x20b22a1c2871435 0x56468e455782e2 0x940c48190905b))) (q (q (w 0x232c59c81488323 0x9401381911437 0x157c11789608323 0x329c02e88ee8abf) (w 0x32a24b0c189029e 0xfc4b08d77163e 0x6240a8814f036a 0xb4c15482d7030a)) (q (w 0x28be0a18b9292c3 0x258616b8da112c2 0x53c1928d97136d 0xf41208d929473) (w 0x2cf427f88db006a 0x2403d44ff829e 0x164427f4a438486 0xbbc0a78a391486)))) (q (q (q (w 0x28bc12182f305d2 0x25841bf83810312 0x286c0c88027004a 0x1f20c8c025004e) (w 0xd1c6298323020a 0x163c15582d31846 0x9e01280270322 0x148203ec0e51561)) (q (w 0x64627c848d0b6a 0xd661ac8d35175d 0x277a144c28916e9 0x10f451c438185d2) (w 0xd2c1ac8ac70b5e 0x1045c844ff8b16 0x13fc1558be30646 0x13fe0c4834b0b16))) (q (q (w 0xac400480ad1675 0x9a402884808b5f 0xb640ed897f1b36 0x6241ac81510b5e) (w 0x90c012802709fe 0xf1444d8d7680a3 0x21bc2c48b250896 0x2c8c6af85af05b2)) (q (w 0x6140bf815100a2 0x9c27f818906b2 0x233a028c243004a 0x23b41bf8ad9094e) (w 0x940bf840b080e 0x9c0288587090a 0x129e2e7831280a3 0x13fe50185490a3d))))) (q (q (q (q (w 0x16bc437c4bd05b1 0x1b1c28f84ff05d2 0x1445aa85071406 0x940c480270486) (w 0xf54517855e80a3 0xbcc16985af118e 0x23340c485a706b2 0x9c121805105e6)) (q (w 0x2bc46d4051804a 0x5240a6803b07ab 0x53401d88da89ff 0x13fa2afc40f0292) (w 0x1faa012c02500a2 0x181c10e405189d6 0xaac5f183230082 0x34b413486f08b4f))) (q (q (w 0x17dc44f8315041a 0x26bc3b545af8652 0x23b61748b448c0f 0x1c8a4b0c0e50e6d) (w 0x2fe24efc7a1089a 0x56c3784a1b8552 0x11bc24e4a2f8e26 0x1bac0ad870a9473)) (q (w 0x56c36e4a438e8a 0x1840aa8ac4949f 0x1be43f2873714b7 0x296c3994a5d8eaa) (w 0x296e3a886f50fc2 0x1bf2535c0ef1271 0x54c39b4995932a 0xd145ed4a718eaa)))) (q (q (q (w 0xd5c5ed4a79868e 0x293a543c735142a 0x18c2527c99502a6 0x37c0294a8987e2) (w 0x2a5e0728636951f 0x2f8c1c4822f17a1 0x2ef2558c3810696 0xe1a561c1e50a16)) (q (w 0x2f9c3308ac985d2 0x9c413b8ac30962 0x9de13e8a1e84e3 0x1fb2330cbb71629) (w 0x287e0c4818d103a 0x1d4a551caa30fe1 0x21d602e806110ea 0x25f256bc4030941))) (q (q (w 0x15a452d4ad9804a 0x95c12486230bfa 0x16dc2c88319070a 0xb4c16b81db1166) (w 0x2b640c681a115e2 0x3644fd43858196 0x16443568d970bfe 0x27bc1f887e1128e)) (q (w 0x1ccc57e875104d2 0x6842b48d9b1016 0x544012897d031a 0x335c1bf82ef05d2) (w 0xdfe4bf83850196 0x2b0c1c2c2ef15a1 0x2a221bfc4a506fe 0x202c3d68a8984d2)))))) (q (q (q (q (q (w 0x335c57885691b36 0x25f40c681a115b7 0xdfe1bf80cb004a 0xdfc56fc4a51585) (w 0x1faa1bfc97f079a 0x2b963d18ae39a66 0x62450f87f30fda 0x102c4284aef831a)) (q (w 0x1d1c3f580df0c6e 0x34e257ac72b0f46 0x1d3460586df07e2 0x102c3d04b1595e2) (w 0x1ea458fc6e513de 0x113463d4b238e46 0x227c06f891d0fba 0x1e3a59ccc270bee))) (q (q (w 0x24fc59c872f09d6 0xc4a3c7cc270bee 0x1e3a59cc33701be 0x2bc458a8b230816) (w 0x1d142268a969647 0x2a5e39f874d0e3a 0x1b3c48c856f0b31 0x18456285f70bf6)) (q (w 0x1b944ef87a109d6 0x15be39187a915ba 0x54457a81a11645 0x361c065802515de) (w 0x17f462c4b2386fe 0x24740d086350de6 0x202457b874f0fda 0x54459187ab0e62)))) (q (q (q (w 0x361c065802515de 0x1840294af786fe 0x37c0d086f904d2 0x1cdc5bc87f30eaa) (w 0x2bbc57b88150f62 0x361c065802502a2 0x14e416c4aef86fe 0x2b441778ac315ef)) (q (w 0xdfc57788b703ca 0x2bbe0128c3886ff 0x35c256bc95d15ad 0x8dc5778ad70512) (w 0xdfc1c383450716 0x15a43d643458196 0xd144d983689647 0xdfc1c3838b046e))) (q (q (w 0x534161878c868b 0x2cf6465878d8292 0x1f8435685910f29 0x1ccc1f889ef128e) (w 0x2bc42b48d9b1016 0xdf4149822f19b6 0xd1c6c9479584ae 0x336c52787950712)) (q (w 0xbc4174897f19ae 0x2cf41a280cb05de 0x35146c9434786fe 0xbbc174837f068e) (w 0x2bc1614347868a 0x25fa3cac1490fea 0x1bc49c4adb95b6 0x307c580833701be))))) (q (q (q (q (w 0x2cf612b8283050a 0x1284496c92d16a1 0xe2449281d5167f 0xbbc1748b3d967a) (w 0x2b6c66d8cd70196 0xd141bf897d0f2a 0xd161a380cb004a 0x1fb21a3ca970e9d)) (q (w 0x2f3254bc7f315ea 0x33ac1b44adb8b6a 0xda61c3838b046e 0xd1c578878f0add) (w 0x309a055c3470156 0x2b744fe83890b5e 0x293c055856f84ae 0x1f92055caf1068e))) (q (q (w 0x1cdc3aa86f913de 0x2ae0558815101e 0xbbc1748b3d068d 0x16be0658025152e) (w 0x35d41c485c90bed 0x1f9406f828314e2 0x2de43c187550e36 0x2ac2d787b10e6e)) (q (w 0xbc4177855f0816 0x361c065836905d2 0x2492055c37f068a 0xe24127831b0462) (w 0x22dc28582710716 0x2ae1bf80ab03ca 0x664138cad90195 0x25f451c84108637)))) (q (q (q (w 0x8bc50d84230206 0xba453082930472 0x32c012838905de 0x36541a4831b070e) (w 0xc6c1c382e905de 0xc6e0558d870692 0x1fcc3f6881d15c5 0x2ac0cc81950f46)) (q (w 0xd1618d80cb004a 0xda61068c4719b1 0xda61b485691015 0x28bc27583b10d25) (w 0x2bc459183691486 0x15a413486f486d3 0x360c405436986d2 0xf8c2b487ad0dea))) (q (q (w 0x25f41b48461093e 0x335c0658af1004a 0x2ac46c8cdb12fe 0xc6c1a280c905e2) (w 0x2e2c5648b0886d3 0xe1c1ab8d7086ff 0x16bc1748d928b5f 0xda450a8345079a)) (q (w 0x3d446d43698156 0x172658a874e8b5f 0x1be43f2815b188d 0x1e3e3d88b790e36) (w 0x1ea43728b0d0f41 0x2fc59783a0903b 0xa4c0ea8a39081e 0xbbc17882e906fa)))))))) (q (q (q (q (q (q (q (w 0x36045358c1e8527 0xe821bec32906b6 0x286e51c89fd92ba 0x20741be82930711) (w 0x102c57882e915ca 0x9406482ef0b92 0x17c2149c0cb11b2 0x1bac19484eb01de)) (q (w 0x2b7413483890de2 0x1724205829304ae 0x1e3a149c0cb11b2 0xbc414986f904d2) (w 0x3242e4840b15e2 0x1692149c0cb11b2 0xd6c0ad838904ae 0x33fc38a86f30fbe))) (q (q (w 0x172414987ab1012 0xba417882ef0816 0x32646c80cb0192 0xeb42c684611411) (w 0x1bc349837d1272 0x1e0c6188c1f09d6 0xd5c12b89a91602 0x28541c3838b0652)) (q (w 0x1adc51086928527 0x13ac03780ef0762 0x33fc3c18c1f1aa6 0xa4c174840b1602) (w 0x3241448a1506fe 0x941a2836911b2 0x2ae055831b0196 0x2ac064c38515bd)))) (q (q (q (w 0x22dc1c28ac315ee 0x16ea055c0ab03ca 0x27ec0418121023e 0x251c35685ff0bba) (w 0x2bc437b826907e2 0x6340d087350ea6 0x2b5c090c1510332 0xa4e3cc8813101a)) (q (w 0xa4c6a8828914f1 0x1e64409880d0242 0x21d449d80528243 0x1d4c37b80df04d2) (w 0x6640c681a10e6a 0x4843d7881302a2 0x206c3cc80250fe2 0x24b424f42938156))) (q (q (w 0x2a1c06f86370886 0x1bc54486f71aa2 0x200c3ca880d0ea6 0x1ebc1e687991026) (w 0x107a090c81b0242 0xa4c090431b85e2 0x2ac3cc80250fe2 0x4862528bbc8157)) (q (w 0x2ef457b80c90155 0x79445b850b070a 0x943f940ab8156 0xba455e42938f36) (w 0x1eb4693880a868b 0x2b245ed43578e66 0xd6e4488a5314f2 0xda6012818d12f9))))) (q (q (q (q (w 0xdf62fb844d1881 0x202c3a88a5b0fc2 0x6842b488190e66 0x280c2c8836912fa) (w 0x25f220fc0ab004a 0x9420f85f18332 0xda4065441f8196 0x17dc44f835686d3)) (q (w 0x1eb43a880df027a 0xd5e2b488190e66 0xda413881a115e2 0x17c420f80cb02a2) (w 0x1f8a1b4c0cb004a 0x1cd42c8880d19aa 0x37c694813c883f 0x2bc420f87af0be3))) (q (q (w 0x6340d087350ea6 0x1e6401287f10332 0x280c0a883691036 0x23b46b843698156) (w 0xd5a20fc3cd14a6 0x336c18d8af1149e 0x8fc4924357883e 0xff41c589990a42)) (q (w 0x8fe2838a45051e 0x107c138831b06ae 0x2ac1b48795079a 0xa3e5c784a084e3) (w 0x9c443583451ae1 0x9c60558369079a 0xd6c18d823f0349 0x1fc4401849d08b6)))) (q (q (q (w 0x2f6a0d2c0ab004a 0x1d4c0d2886b068a 0xda43ca80cb04e2 0x2b120d2c0ab079a) (w 0x1e8439186e500c2 0xd5e4e1889c84e3 0x2144106833701ca 0xa4c39587eb0fae)) (q (w 0x940c6817f0f46 0xcdc1ab435b8196 0x1f5c428890d041a 0xa4c3a3872b0fd6) (w 0xa4e06580250f46 0x11342e6435786b6 0x1d1410683371876 0x1cfc38e87550e9a))) (q (q (w 0x1ea41be827086d3 0x9c63d887a10e46 0x189c307800303b9 0x70a001c1b10bbe) (w 0x7a400184a9095a 0xc541258227056e 0xe106885d13ba 0xa7c27886830c51)) (q (w 0x167410383c9057e 0x49409180b30b3e 0xcdc59c844d062a 0xc407872f0e26) (w 0x1f7448e87288167 0x188455d80b30fca 0x17bc44f893f0d9e 0x9c461385f70bf6)))))) (q (q (q (q (q (w 0x68457883690167 0x149c2868357033e 0x48e1ad81510196 0x227c49f86210005) (w 0x316c001c5f70bf6 0x1f5c37680ef00c2 0x6543d187470fd6 0x5441ad81230332)) (q (w 0x48e06580250a4e 0x2bc41b48a4f0165 0x1434149831b047e 0x48c065828b0a4e) (w 0xa059c507178a 0x165c34a400381de 0x95c340869303b2 0xadc14f83890c52))) (q (q (w 0x277418a80a10652 0x18ca050c0ef041a 0x5041d880a1147a 0x354c14780ef0006) (w 0xdfc3c18c1f1862 0x2cc43583451602 0x32c01281230abe 0x141c6c3828b178a)) (q (w 0x28605581a50a4e 0x2c1c10a866104c1 0x2c441c28ad105d2 0x9fc2848bb503ca) (w 0xeba050c0ab0142 0x2ae1a5858b122a 0x1d32059c45f0a31 0x21d4029412390be)))) (q (q (q (w 0x24ec39a86f701be 0x1541ec41418196 0x1bdc134814080ab 0x1b7a0a0c0cb1026) (w 0x293c4ca871d02ce 0x2d6444d8b66833f 0x1d120d2c0e50896 0x2820d8cc3b1576)) (q (w 0xd2c2c585a70156 0x19442e40ab8142 0x81e57780ca83d3 0x102c03289c31125) (w 0x62450f86ed17a6 0xc64e41898fda 0x1f5a11fc06f044f 0x1d1c138c23f0816))) (q (q (w 0x83410385270312 0x32c01287eb0f46 0x2ac20c4c1510156 0xe241c38a1d05de) (w 0x9c2103c3810696 0x285461842718a4e 0x31140a982890e56 0x2b641da870d04e2)) (q (w 0x1e8c3f884ff0e8e 0x32c01287eb0fd2 0x2840c48381040e 0xd7405987a08313) (w 0x1c8c3728b0113de 0x2ce3d587a90e7e 0x366c3998269151d 0x35b40a0897f0ad2))))) (q (q (q (q (w 0x5060658af1041a 0x5441e680b31892 0x2840d083590332 0x9c60558189031a) (w 0x1ea439f8b1f0e45 0xec4094428b8f56 0x1d3c5df8c0b1126 0x4a60c681a115e2)) (q (w 0x1f7c55d85650dd5 0x5441068129047e 0x68457885270332 0x3bc0714129831a) (w 0x1f74404874d0de2 0x9c4145840b0252 0x6640d080ab0196 0x2ae0c48151031a))) (q (q (w 0xe043fa88431b25 0x2ca094c3cd0142 0xe2424e828308ea 0x502059cb0106ba) (w 0x11d424e4141833e 0xa0e1ae8c5484e3 0x364c14181411891 0x4a405982710636)) (q (w 0x81c1c08189079a 0x2c02059c0a10156 0x9c414582890506 0xec444941298702) (w 0x302c3a283f10283 0x9c6578874f0dbe 0x9c42b78abb00a5 0x38a138caf1041a)))) (q (q (q (w 0x20243a686f11576 0xc6c205819f04e2 0x81c065855f0252 0x28405981890156) (w 0xe2428d85b0833f 0x9c623a835f093e 0x1bc0a98003184d 0xa1460e8b091aa6)) (q (w 0x67c1448283183e 0x4a4138831b0816 0x2cc29385870abe 0x2ac1c082070196) (w 0x322001c0a10312 0x284001850b0d8e 0x943638c388007 0x28400185070196))) (q (q (w 0x364c60981908157 0x95c18a8ba70652 0x17ec029889f0cbe 0x35b46138abb0bee) (w 0x2bc46248bd9041a 0x2ac0c681990342 0x1b1c1e6887b02a2 0xc28388c70196)) (q (w 0x322c61840ab8142 0x94055838111fa 0x147c25983cd0196 0x2ae00180a11406) (w 0x2c1c5c4825b0391 0x2ac13f81e5174e 0x280c28f83cd0966 0xe05080030a0e))))))) (q (q (q (q (q (q (w 0x2e22055c2151841 0x35343a040b383be 0x5d437340c99a96 0x914662824a8253) (w 0x6460be81488313 0x1eb20cfc1831195 0x26bc35041df8662 0x9c62248942840f)) (q (w 0x162c19283531835 0x9fc10c8c1a84ff 0x1c9407d8d0a84ff 0x56658b874102b2) (w 0xc9419182a9036d 0x41407b86a88507 0xa2e4258378850b 0x19f42bb864910a5))) (q (q (w 0xa3e1338495140e 0x15e428a85cb10a5 0x1c1a149c2670aea 0xd8400641298252) (w 0x745328ce30262 0x340c3a0429f8172 0xafe08388da856f 0xba61bd85770a29)) (q (w 0xadc0b881650e39 0x162c1aa8282856f 0x1ef45ee87b485df 0xd160b286708637) (w 0xd2e15b815901f6 0x2ca21a2c3450ec1 0x99442e43578d82 0xd6e198868486b3)))) (q (q (q (w 0x9ec059435d8892 0x1c4c1ac86da8167 0x142413d8abe86b3 0xda6548828286bf) (w 0xb4a1beca9f1921 0x115c392437f8162 0x42c15f43818f8a 0x5e40bb86da857f)) (q (w 0x4240b88284870b 0x3fc1a5415982b2 0x5bc3734285856e 0x1eea0b7ccf50e4a) (w 0x53a1a5c74b02ca 0xc4a1d7cae7007a 0x191c31a8377109a 0xf3614d8c94876b))) (q (q (w 0x94c12a81fb0155 0x107e2c489e08157 0x4d2254c3b90881 0xaa441044f1817e) (w 0x95c128893689ff 0x12cc25a851c84a3 0x12a608584a88a33 0x146e1dc81110881)) (q (w 0xc52060c0c105a9 0x99c45542d58b9e 0x99c288451f90a6 0xaac08488d48acb) (w 0x14ec437456f9726 0x189e4e88cdc8b4f 0x3092314c8b70f19 0xfc454c463384ae))))) (q (q (q (q (w 0x1a060328a888cc3 0x1bdc3cc87af1026 0x1b6a341c81b101a 0x18dc3d0469582da) (w 0x54425046378fba 0x10f621e81488d53 0x1ade0b481730db9 0x16ea34ac6950df5)) (q (w 0xd044a146c184de 0x1ea43d587b10f1f 0xd0436047958e46 0x1e6e3fd83a08f33) (w 0x1412128c5b504a1 0x161c2da881d8b4e 0x226421a8d7a9043 0x76c1bd863f107a))) (q (q (w 0xb4c16c80cb05b6 0x110c4108251117e 0x106c241839d0a76 0x22fc06542518b0e) (w 0xec444e820d1087 0x1c943de87c5066e 0x110c128879d0f6a 0x464020858f0b0e)) (q (w 0x62c0c68143081e 0x163c25081510302 0x102408c414381b2 0x1adc34a41199682) (w 0x11bc079876e84a3 0x4661e784990232 0x1f945bc80650281 0x2d9a0a0c80f0df2)))) (q (q (q (w 0x2d9c3f2435786ae 0x27d408c4695901e 0x50c24c858f0b0e 0x50e4b087e48233) (w 0x1e743da89790e49 0x20f4478863f06f6 0x76c49382490c3e 0xb4c16c850505b6)) (q (w 0x1b84241839d0b4e 0x237c20d853b00ba 0x163c2da8443029e 0x12640a8858712ca) (w 0x19443ee4505831a 0x16b408c85048b4f 0x224a282c1190292 0x95c328c3b1041a))) (q (q (w 0x2ed43ed87f70f4e 0x169a35bc3e312e6 0x23c434a884b886a 0x1adc201484d8d9e) (w 0x1284464805d0196 0x6042378bc108e6 0x4642d689650a0a 0x148208cc58f0b6a)) (q (w 0x32743ee4505975a 0x1ef451987c48d6f 0x217e3df87250f6a 0x1d3438e8a330e9d) (w 0x23fc426486b8e8a 0x21ac55d8c270bee 0x81435e848290df 0x19ac366884a8d7b)))))) (q (q (q (q (q (w 0x1af418a86350c5e 0x146440e46bd8836 0x126440ec5870b6a 0x21bc02e86bc9097) (w 0x163c2c3844311fe 0xa35ec86b1576 0x161c35e885f0a62 0x22d2298c1510b5a)) (q (w 0x17fc6ba80cb0a76 0x1f940a186950cda 0x110c42585310eaa 0x14c60a885870232) (w 0x163c3d384991041 0x16642e880028a77 0x1eac3ca84eb0f3a 0x262444c86cd0a76))) (q (q (w 0x1e843d487b10e46 0x163c22185310e7e 0x1b72298c5870232 0x2d0229dc16102ae) (w 0x14c62c385310836 0x10d228cc5191549 0x28b437c45ad81de 0x1be22e8c151032e)) (q (w 0x2d441ee86bd80c6 0x197c2e884a107c6 0xec407784370cd2 0x1d5440787e5102a) (w 0x2c0c5b345d1900e 0x1bbc07783b100c6 0xff43ed874b0fee 0x110c28c83e312e6)))) (q (q (q (w 0x19843dd451988de 0x2a9c3cd87f70dde 0x54424c8199032e 0x14c428c847308de) (w 0x2a920ccc5b50232 0xcc469544998e96 0xc5b387bb1132 0x31343fb87fb01de)) (q (w 0x12642018b510fb6 0x11bc22181990942 0x464298851908e6 0x110c28c85d10b6a) (w 0x11bc08c85870b6a 0x1e9c55241198a62 0x4662c785310232 0x1ef437883ef1119))) (q (q (w 0x106c23d41998fd6 0x161c08c881d079e 0x14664758b288933 0x1fcc3e281790925) (w 0x26bc20788a48a63 0x1fac0b287bc8ba3 0x1bbe0b287b48cc3 0x2a621abc0ef06ad)) (q (w 0x1edc3f686ed17a6 0x208628c89da903b 0x66240ec81d194e 0x1ef440486f104de) (w 0x329c54c4199903a 0x1f7437587df0f6a 0x19ca0ccc1990fae 0x1ae41f68b590a32))))) (q (q (q (q (w 0x26bc3b386a10ed6 0x2f4c36041998332 0x1fb43f586ed0662 0x250c37946c18f6e) (w 0x208a40ec33102f2 0x1d844a380f51192 0x1a8c366881d0f7e 0x5e43da484b82a2)) (q (w 0x1464425486f8dd6 0x1ef40bc86f09097 0x1b04653886f1096 0x21be28c8d2a9097) (w 0x1dac35c83ed0662 0x26bc3b386a10ec2 0x110c20781991096 0x4642c3849908fe))) (q (q (w 0x278c45189428333 0x1fac4e187470662 0x212e3db87ed0fae 0xcc443ac66b0769) (w 0x1d3c3df80ef13c6 0x22461d8882107da 0x2d64275833110fd 0x21fe44887df0f6a)) (q (w 0x21365ac884d0ce9 0x1ef440480ef0662 0x161c43f874d0fba 0xfb4437487f9096) (w 0xcc40b2874f10df 0x1efc1f683569123 0x1d121abc8910e82 0x19843a646ef8dde)))) (q (q (q (w 0x21fc37783570cc3 0x126422181991096 0x17443aa41998232 0x20840bc81650df2) (w 0x1f9440a87c507da 0x110c0cc87f3101e 0x12642c3811908fe 0x32c02e8a888333)) (q (w 0x23245e086ed06af 0x1fac3b580f5135e 0x81c65345d18fda 0xa5c001420787da) (w 0x124c41087df09d6 0x22462b386b890ff 0x5fc2e8820710fe 0x22642d6489b881e))) (q (q (w 0x32a455c4930ce6 0x3274272805d12de 0x17fc42786ed10b6 0x3bc3368669145a) (w 0x270c3a384eb13c6 0x23563f687d70fd6 0x32c1eb827d012d 0x216c64e847b00ba)) (q (w 0x278c33685ff0836 0xfb4653874f032a 0x110c41083b107c6 0xfb443f427d88fe) (w 0x9f6221827d0fbe 0x1f7440483ed1155 0x226c46a827d0e9a 0x161c23f85b50886))))))))) (q (q (q (q (q (q (q (q (w 0x5442b386a084fb 0x144c510894290ff 0x226e27586a30d9a 0x2f0446483570dd5) (w 0x14643b380f5135e 0x5d438943579136 0x21fc1ab88909157 0x54420785d1040e)) (q (w 0x2f4c13b80ca840f 0x1b3444d893d1286 0x278c3348899109e 0x1fac4e1874709d6) (w 0xe2a13bc7ed0fae 0x1bcc17d89a905e2 0x1d3c0af81630e2a 0x146444d42f182a2))) (q (q (w 0xbc60a882f107da 0xbec50a83011aa5 0x57c0b1870b0dd6 0xbc60a882f10e8a) (w 0xbec50a8301183d 0x57c0b187130de2 0x81c13b82f10e9a 0x11fc221827d02a2)) (q (w 0x9a40a042078b0e 0x26bc5e086f9110a 0x163c2c3840f114a 0x2854180878284ef) (w 0x58c38d86f905f6 0x54413b875502be 0x1f9440a83ed1042 0x66410387f3101e)))) (q (q (q (w 0x46423f84430932 0xdc43ce41998b0e 0x1b3444d89471286 0x208428c81510d46) (w 0x1ec424c87ab07da 0x6643d187a10f52 0x163c2c384430232 0x217c3dd8aa48233)) (q (w 0x1d140ab87288333 0x1c1c0a98740840f 0x57437d41538e4a 0x39419b889c84ef) (w 0x1ed2178c3b104fb 0x22644f642fb95a6 0x1ed419885a68603 0xd5e51386d4866f))) (q (q (w 0x12663ef833707da 0x226402d85ad0e99 0x250a28cc4910ce6 0x5943a783ed06ae) (w 0xfb428b43578662 0xec41ab87bf0e82 0x121424c85190cc2 0xbf617e8bce86af)) (q (w 0x22641d8877316cd 0x9d406545178d22 0x1e544518a188a33 0x17463d887a90e46) (w 0x1dce50989731215 0x1b723cac1191405 0xec4106827d197e 0x1994574427d8662))))) (q (q (q (q (w 0x9f439786f112f2 0x208610682f084fb 0x21fe1068331197d 0x1aaa3b9cc4d0ee5) (w 0x282c64e46ab841a 0x1d343978157110b 0x1aae1988c3b0d56 0x1bc48e88a1184d)) (q (w 0x83465f48919576 0x235659384929137 0x275a46cc3ef00ca 0x5cc37648ed8aaa) (w 0x1ea1c2c3850e1a 0x23f60a4814d01ea 0x1c1c46d817b0acd 0x1f0c3db8ab9085e))) (q (q (w 0x23f2485c7b50762 0x9940a048fd82f6 0x5061858ba90df2 0x1fcc5d485310df1) (w 0x243637787d68a63 0x327248acc7b0c81 0x2496065863f1052 0x25861f7889513f5)) (q (w 0x25be0f28b8911b5 0x3bc3f5887516cd 0x22dc13e80ca90eb 0x110c2af818110be) (w 0x5442af427d8232 0x157a13ec79504fa 0x25ea13ec27d0316 0x1d3c3a0874d0662)))) (q (q (q (w 0x9f63ca844304fa 0x1aac4bec8b70195 0x12c455246ab8886 0x167414d85410a7e) (w 0x22642e786cd0626 0xcc435585ad0cda 0x3bc09c81190886 0x32c0f38ac28a7f)) (q (w 0x166419a84a3095e 0x1b344bd84e1127a 0x2d9c3348899109e 0x1f0c3de83b109d6) (w 0x9f4077853f0f7e 0x24da13ec7950886 0x5440c58a7f116e 0xb6c606453f8abe))) (q (q (w 0x55c4ba829b0196 0x2aec39483130c6e 0x1d1455283310616 0x1b5c32485cf0a7e) (w 0x1f6c3ef87b5066e 0x1e5408c844304fa 0x1a0c1ae86c084fb 0x157c45b815102fa)) (q (w 0x27521aec4430616 0x1d3c3a984eb07da 0x19d467c453f8e9a 0x14fc64781650d0a) (w 0xcc41ae884b06ae 0xd76221811908fe 0x103c2af81511215 0x14fc4ea83568a7f)))))) (q (q (q (q (q (w 0x1f0c3de83ed09d6 0x110c1ae87b70f7e 0x15d421d435788fe 0x1f7424c86d31232) (w 0x1f5c3ef83370fc6 0x1e54221827d06ae 0x31341d0427d8006 0xbc21abc46f08e6)) (q (w 0xc2c40487311a5a 0xb6c0a88a8086bb 0xd74133837514fe 0x1cc21aec331122a) (w 0xd74072872f12f6 0xd5c22181990662 0x1e5408c88b70196 0x3264369419984fa))) (q (q (w 0x1324275859d0fd6 0x160c2c28a230a82 0xd76133837505b6 0x1a940a882c31039) (w 0x16742a0858305b6 0x2024180863f0d9a 0x296224cc40f0fda 0x24643f5859d07da)) (q (w 0x190432283010d9e 0x1264133835d0c7e 0x1ef21aec8b70196 0xd761ae87bf12f6) (w 0x98c24cc3a70911 0x1a8c4a3848f0a1e 0x13ac28b83ed0ce6 0x1d7c3df87bd0f6e)))) (q (q (q (w 0xd741988333066a 0xd762b688b70196 0x1532287ca730c7d 0x1a9453f82bb03de) (w 0xec402d84170a1e 0x29d42cf859d09de 0x7c424c405b8762 0x1a8c4a3848f0876)) (q (w 0x13ac28b83ed0ce6 0x1d7c3df87bd0f6e 0x7c61988333066a 0x1fe43a7816500b5) (w 0x21bc3df85270eea 0x3bc0b2884c80b7 0x16c40487bd0e9a 0x6640f8835d1096))) (q (q (w 0x15b43ca81190886 0x34245b3405b84fa 0x228c5b3419989d6 0x313452041f19286) (w 0xcd613e805b13ca 0x285418288ab0de1 0x1fac60f8b5912c6 0x1b5418088891012)) (q (w 0x1a82180c59d0d9a 0x36407a86b90332 0xca41c383050846 0xf5c50085410602) (w 0x110c181841b08f6 0x11fc17e817f081e 0x9f402d8795066a 0x2d040a8888482ff))))) (q (q (q (q (w 0x110c45b841b0196 0x1e544358c3b0232 0x9f46268aa502fe 0x3bc505885a8333) (w 0x6542e48af1066b 0xd76185819582a2 0xc0216ac2d50dad 0xd7450085410aaa)) (q (w 0x32c23f83030886 0x32a180c119116e 0x274c18588b7032a 0x46422183010652) (w 0x16c3ca819908fe 0x25f202dc17f04fa 0x54453f817f84ce 0x2d0419b86d70c92))) (q (q (w 0xd5c3da87df0886 0x9f43ca81190836 0x5143b3419580b6 0x2d6437782fb081e) (w 0x1b5413788890dd6 0xfb419b87dd0b76 0x110c0ca847f0fae 0x1ed419887950fbe)) (q (w 0x22441a3419580b6 0x32c3ee89e502a2 0x22dc39483a11682 0xc2c08c83570836) (w 0x65402d87db0f2a 0x3d4211419984fa 0x1d9c6a98239060a 0x103c17e8389070e)))) (q (q (q (w 0xe0a17ec3031b02 0x1bc3858631060a 0x32c17e874502be 0xc0c6c083ed116e) (w 0x13ac14b8b5902a2 0x65408c84430fba 0x1f5c1f6847f04fa 0x1e5402d87df0332)) (q (w 0x57e14d88b480b7 0x173c5bc83130196 0x1a541d8866d113a 0x110c0a188ff101e) (w 0x2a9402d87e50616 0x278a0cac05b100e 0x32a0ccc1651392 0x3d40be814111be))) (q (q (w 0x203c1d881990eaa 0x9f63f287f307da 0x299c33989590a61 0x103c45280f504fa) (w 0x203c1d881990eaa 0x65423f87f307da 0x20543e287e50886 0x29720cac79500b6)) (q (w 0xe845a089e50342 0x1a5433685ff0836 0x32c40384430286 0xd5c0014143916e) (w 0x65402d81190286 0x23f40ba871a8287 0x3d44d788c90df2 0x5d60a8840f114a))))))) (q (q (q (q (q (q (w 0x197c57c806f12f9 0x5d43aa89e30cd2 0xec4533867316b2 0x50c23f87f3101e) (w 0x20543f281190886 0x9da02dc05b0f2a 0x1443f6414382ae 0x5d64f6874c80a3)) (q (w 0x1f7a0cac50b0195 0xec44c0419987da 0x1f5c64e874684ef 0x11d445688a684fb) (w 0xa5e02d81190616 0xbf60bd82c311f9 0x1edc395832f0769 0x226433586731aee))) (q (q (w 0x1c40a780d9086a 0x22dc3c688db0356 0xcbc44e4301881e 0x270c106830381ca) (w 0xa3a182c7eb0e56 0x1cd439883378526 0xc161828ca7111e 0x1ef439281a50f7d)) (q (w 0x249c18287b7068f 0x22dc065878d0306 0x223a180c40f0602 0x1f5c3ef83ed02fe) (w 0x5fe18087b50e52 0xc060a8840f0c51 0xa5c08c844302fe 0xbf4388417f8f2a)))) (q (q (q (w 0x200c3dd8ccf05ca 0x32c532879b0fd2 0x11dc2078443116e 0xa5c08c830108f2) (w 0x5fe02d817f0f2a 0x1cac3a3832f10e9 0x15e41bb42fd8f6e 0x2d643988813065e)) (q (w 0x19b444c86490ce6 0xbf41a38435133a 0x55c3a342fd9876 0xade15b87b70e56) (w 0x22241da42fd85fa 0x1f7c1978abb16b2 0x1ed439487d70e8a 0x110c3ca82b705fa))) (q (q (w 0x299217ec17f052e 0x16b40ba43018fd2 0x19cc5ac879a82eb 0x11dc18081751132) (w 0x5d6221805b08f2 0x5d4180834b14c9 0xbf40bf829700b6 0x142c4b741758f2a)) (q (w 0xba412b82670196 0x19dc3248919081e 0x1bbc1f68b590cfa 0x1f8c3da87d70fbe) (w 0xa5c0bf879502ea 0xa0412941758886 0xa5e05c80d082ff 0x15fa17ec3ed0e9d))))) (q (q (q (q (w 0x5d4180c551146a 0x1eda0bac11900b6 0x2632094c3850252 0xc0ba4305841a) (w 0x16e02d81751062 0x32a0bac8590f7d 0xd044bd434795a2 0x1ec4391879d0f56)) (q (w 0xe8c6ba435d8f52 0xe0e39b880f0eaa 0x50c37e81690e39 0x130c5b5414382a6) (w 0xd7408c82ab05b2 0x54e221879500b6 0xd7639b81570f89 0xe1e45c88b70dc1))) (q (q (w 0x1ca41a0847f02a2 0x11fa1c4c7b50fca 0x169c36b8649070e 0x1ed43f287290682) (w 0x5221c3c7df0886 0xe1c0ab874511ba 0x169c36b86490712 0x46422187950fbe)) (q (w 0x1ca41a0805b0f42 0x2840a987b50fca 0x2843b9847e8143 0x1e742e8873e82a7) (w 0x1b941f88798870f 0x1ec4391879d0f56 0x30042bf43898f52 0xec42a086f11012)))) (q (q (q (w 0x1b3c48c84330b3a 0x18fc32086451132 0x236a1d1c34106f2 0x103c1c484178ade) (w 0x2c3436e43898316 0x1b9a21dc72f0e62 0x1ef43a087bf13de 0x249c578843b0746)) (q (w 0x8dc5f143838706 0x32d401d804112da 0x103c1b580210226 0x67452685290556) (w 0x1b841c483870706 0x313402d8443116e 0x106c241815102a6 0xe0e08c847f0142))) (q (q (w 0x1e3c37088971171 0x1f743ef88b70682 0xe0c3f287290f6a 0x54c23f81190886) (w 0x27bc372438382a2 0x1ea439187ab0e7e 0x1d3c666877a870f 0xbcc43443899012)) (q (w 0x47c0414387870e 0x1ab42ff85dd027a 0xfc413485130b76 0x1f7c3a286eb09d6) (w 0xe1c3f287290fba 0x54445b86e115e2 0x2d041c189e50342 0x110c0a9841b0906)))))) (q (q (q (q (q (w 0x11fc050805b0232 0x2861d888d88107 0x22d208fc5f314ed 0x28437341538556) (w 0xabc39d40a18f7a 0x10407d81b68707 0x1a121c3cbe3076e 0x1e843f183870652)) (q (w 0x10ee07b86d88747 0x9dc2cc84cd095d 0x226448c884f0d9a 0x25ec219833f0cd2) (w 0x1eac3d784eb0762 0x110c3d487b10f3a 0x267c35d838688ef 0x11fe07d81ba88f3))) (q (q (w 0x1e5423b84bf1325 0xfb4404448380b6 0x11dc2418478891f 0x1e54041805b0232) (w 0x2d641b8894688ef 0x1a5c34888890d46 0x6dc190437187da 0x17cc08f82af01f6)) (q (w 0xabe285862a823f 0x16ea23cc119116d 0x9dc13383ed06e2 0x1e743d587a30196) (w 0x11fa1b8c7a90f62 0xec4247447f81fe 0x1d3a241c3e107be 0x123e3aa874d04ee)))) (q (q (q (w 0x1fca23fc47f0645 0x14f423f405180a2 0xd5c23c84a306e2 0x1e5408c808308ee) (w 0xb4223fc44300b6 0xdc41558c1703c6 0x2f9c221805b0946 0xdc423f8351069a)) (q (w 0x1e5404183570946 0x11e423b844300b6 0xfb441a894686e3 0x1e8c06583b104ce) (w 0x1ea43d8879d0f56 0x12661ab838708ff 0x28624988a90141 0xa9c1c18a4d0015))) (q (q (w 0xe7424c812b06a2 0x106c23d835708fe 0x11dc1ab847906e2 0x1e54041805b0232) (w 0xa9e3ed8aa48257 0x3f41c1856f0ddd 0xa9c3eb81530746 0x1ed43d087e50886)) (q (w 0x93c2518a8a81fb 0x95c0f082af0d22 0x169c2dd8d530d9a 0x47c194834d06a2) (w 0xfb43ee84eb0a16 0x10ec17d411f8fbe 0x47c3c586790dde 0x13ac07e83570fae))))) (q (q (q (q (w 0x1e843da87dd0fbe 0x464221812b0fca 0x3f63ca808300b6 0x3f2013c0270195) (w 0x22dc013411f8006 0xd241c340278f46 0x3f408f8357004e 0x9e041805b0232)) (q (w 0x20e1ce839f08f5 0x1b7a07ec18b0941 0x1fb208fc71d02da 0x1d4a095c73102e2) (w 0x2cd20a9c7f102ca 0xec44f441e18762 0x1bb44f78746854f 0x1f5c39587eb0fda))) (q (q (w 0x259c05087b4855f 0xd264938c33194e 0x23921abc55112d5 0x1e9c453437197ce) (w 0x1eac5348b588707 0x5c41d884431406 0x1c8c1c1879d0f46 0x1ea43d080270232)) (q (w 0x16c3d38a6500b6 0x12dc453405b804e 0x12c44534383933e 0xe0e02d80270706) (w 0x1061db804117c5 0x249c1a480a11649 0x69c04c82af194e 0x7ec0ff82f5056e)))) (q (q (q (w 0xd4c56d800b1476 0x10419485a9069e 0x22dc20b88db0196 0x264c15580270886) (w 0x11f41eb83cf073a 0x16c1c18aa90836 0xe1a050c40f0232 0x46402d80a106aa)) (q (w 0xc0202dc003004e 0x9e013805b0232 0x1d4a02dc53b023d 0xa6c49540a19546) (w 0x79456882d905b6 0x47e0fd8afc8233 0x1eb448180e51271 0x60439242af8e66))) (q (q (w 0xd26031813e8603 0x1454289822b0911 0xe8e26e880a8707 0x115c3f0887b1031) (w 0x162c40c43d78896 0x127420d89fc882f 0x32bc1658bec88ef 0x13409742cb93ae)) (q (w 0x11ee2c588b688f3 0x524057803b0d39 0x1ffc552447d829a 0x10a4216865688ff) (w 0xf5e1eb87328933 0x1ccc3f0817d12d1 0x1fba257c4570892 0xf8c5f783ed01fa)))))))) (q (q (q (q (q (q (w 0x95c01b809081fb 0x12fe23f849c8123 0x13e44f944c38e66 0x27142ad8afd12e6) (w 0x134c1658a8513ae 0x20ac35244cd8ffe 0x132452b44ef90b6 0x143e2c1857f05b6)) (q (w 0xd1a28bc2db068d 0x2b2c3cb452984d2 0x14c61798ad105ae 0x14ee45c851706ed) (w 0x8ac0f582b91175 0x1444124837906f6 0x20a448c86210c7e 0x130a29ec2670bf6))) (q (q (w 0x100a261c15102ae 0x1ffc250895d125a 0xb842e3453f899a 0x21f448382b9067a) (w 0x26ec0198052867b 0x31406180db0b8a 0x296a019c06f067a 0x161422d84c90a7a)) (q (w 0xcc38b82f9033a 0x1ff43ff847f0e66 0x99c03787790fa2 0x15b432984cd1022) (w 0x36e29f87510986 0x2dec25e80c101a9 0xbe40ce8585003e 0x1ff439980330e2e)))) (q (q (q (w 0x204413387790fa2 0x29342b68653099a 0x126c29f87510986 0x88c1bc403381b6) (w 0x192445885c70026 0x295c35682dd05c2 0x306309826718ee 0x18fc06188eb0995)) (q (w 0x161416d837b137e 0x1c5c37a80c10992 0xf8c0198193032e 0x130c29f80db0936) (w 0x1f443fe82670ca6 0x1334408856d0ef2 0x129443c40338ea2 0x295c16d8ad08183))) (q (q (w 0x20445f780c10992 0x35601980cb099a 0x36e5c4825b0d39 0x2b4413982ed15f9) (w 0x293406d825701aa 0xcc06581e50a16 0xbb45c2858281ab 0x1c5c17c8ad0867b)) (q (w 0xcc06580d502ba 0xbcc56840338ea2 0x132464440d58f82 0x122c2988581107a) (w 0xbcc40880810a52 0x6844d989d28917 0x1e5c037848b0dea 0x133401987c101aa))))) (q (q (q (q (w 0x8dc57e448b8ea2 0x68414489d30716 0x1dfc31241a185e6 0x2fbc294856100de) (w 0x1e5c24581a10dea 0xcc3e082f301aa 0xce3a884cd1022 0x132425e8cdf14ad)) (q (w 0x68654a863e81ab 0xb6c3cb837b122e 0x9bc06a85850182 0x62c07e87c10dea) (w 0x1ffc23b8151031a 0xce01984cd1022 0xbe452b81730e2d 0x189206ac26f05b6))) (q (q (w 0x2b440ed8797122e 0x1bd413780d505ae 0x245c12440d597de 0x3f60ed81e50f2e) (w 0x245c12383a307b9 0x20f447589190a26 0x9bc5f7863f0c8a 0x12942d0418d8dea)) (q (w 0x63406080ca8513 0x1f0410082891022 0x30601982d70006 0xe2e0c3843d0939) (w 0x1e5c0c58a2b11cd 0x1f040ed81e501fa 0xb0a1d1c0330006 0xc2221ec18b16ee)))) (q (q (q (w 0x10f416b82c10182 0x18fc41e83a305b2 0xe2c38b82e506f6 0xcc40b80030f82) (w 0x1ccc0798b368183 0x5a40a681490dea 0x1c5c060815102e6 0xcc00187c10716)) (q (w 0xb0426a8b068183 0xe2c16c828912a2 0x32c28381e515a2 0x1ffc13782651022) (w 0x95c01980030f82 0x1bd40c5847c8513 0x232c48142898512 0xe2e0c582c3165a))) (q (q (w 0x1a745bb81e50fe9 0xe2c0a681490076 0xc3e082890182 0x63440843a38066) (w 0x11ec2c587971406 0xd04172881906f6 0x61c39989030e2e 0xe2c1d181510302)) (q (w 0x1f0440b82890182 0x100a060c0330006 0x280c24d85b11396 0xd0440c858b114e) (w 0xc3e087ff0e66 0x7720c3c3290066 0x18444a88be903ce 0x76c2e182d705b2)))))) (q (q (q (q (w 0x4f41248247005e 0x30c0628829107a 0x9941bd89bf0c7e 0x2742144c16100c2) (w 0x25445f4838b894a 0x7942858ad105b2 0x1c5c17282890196 0x205c3bc87d10ffe)) (q (w 0x1d4401980030f82 0x136c5a742898182 0x9d411b803b064a 0x1a7457e80ab0436) (w 0x84406d82eb05ea 0x1ffc28581e515a2 0xc7452d40ab8066 0x18fc0c688291022))) (q (q (w 0x2ac3cb826506f2 0x5841448193030e 0xcc00187c11b36 0xed2055c0c10ea2) (w 0x240c06f89fb0bfa 0x1f040b081930e66 0x3043a880330006 0x1e465541878f5a)) (q (w 0x29bc16080090612 0x142c0f28ad105b2 0x18fc41e88708513 0x1e5c0308265123e) (w 0x3043a881610512 0xc3e0871705ca 0x61c0198d9b102e 0x11dc0198d9b0156)))) (q (w 0x67423b40ab8ffe 0x67605587ff030f 0x95c1338c711021 0x131425e806f1242) (w 0x3043a8815d0156 0x205c00187c105ca 0xcc0f2879703b6 0x144c19d0e2e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2031809),(2,4427691501835755520039),(3,14794586003383372562438),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634576),(9,11143157505202449629224),(18,12952805423),(19,16309264602),(20,18943669321190374361728578988364128290),(22,12323911287395169468492),(25,136905439846514),(28,6494024117452704669832),(32,1126033510123397259),(33,321263112565330333312722423503567937839244),(40,1135039062525976672),(41,14508844018487257410519054),(42,71334740861516989502693515),(45,711654512695713825),(47,82209907429036952849022983),(51,122406174417886809864421391),(53,1085491220019667089),(62,3579078226248215035933),(65,1135033015212941530),(72,415996215951847647250538913841),(78,6511279955996864819152294406127648),(80,5111781306086415294320222111416352),(81,6368958896100940945220405467365416),(82,15532383704339938705427),(83,66196547657538609962229900),(85,133056007635058),(89,1085498363825430667),(96,133056007757938),(100,864778000075071521),(101,1425454),(106,75264561143723367636729921),(109,8929296085155505815666),(110,1012654900665982928595003260938),(113,508924352159498257),(124,1094475875259506845),(126,11142923383449278365744),(138,981886983952629915),(139,95668183105674),(140,6456653192763430666266),(143,8929057396574412701810),(144,9150675063627129880742),(145,91280762353413122446049294),(148,1008911879848984609),(149,8855446047466539458593),(160,623987671570221448752001409071),(161,864778000343957537),(162,716158662683533451),(165,788217906391629969),(169,9150593953745940783137),(172,7084391984856363180065),(175,1433651),(181,8855139800492855271457),(183,864776900026572833),(186,8855301932278463569979),(191,8892402596457726746766),(195,125359426314385),(196,91280983642259673844105254),(198,97025225896786692781121583),(200,87421711761553),(202,1957934),(204,1080983763846643793),(205,986376289995858059),(206,133056007708786),(207,842260551761551505),(208,21542600718),(210,34156102444244243623182365),(216,981871590654828571),(218,11208376458),(219,11476811914),(220,12013682826),(221,15234908298),(225,13355929156955920621615),(226,14905419600110310195234),(227,11342594186),(228,11611029642),(229,12147900554),(236,23757471843),(238,161630893957126),(239,8929061869933241573437),(240,58830046846990),(244,11142315338119512449041),(248,37783101309053563839152154),(252,11208425609),(257,70124486732194071539032209),(259,8043492070646436339745),(260,2170465435547780508135207559380998),(264,12550717587),(265,10994736881380184383498),(270,95669055742090),(271,102266125508746),(275,282282671080314553641247957006),(278,1360122824748253201),(287,34458333872108710161285151),(296,702645114417717281),(301,1360019),(304,16241868966),(310,123616834470152191827386402),(312,114852565058373787260248124),(315,13356005721448725102683),(318,708169410360627974135089586208),(319,9335079424827686338699),(321,1126003273486254218),(322,7084391984306607366177),(324,133056007823474),(325,19647258394225192691089440),(327,299615645240530850851462701088),(329,36574175408367542557073440),(330,1080969475564880016),(331,720662262310920328),(335,5132014178744612506526785484234889),(339,3948040131521341022225),(343,40212919786951734956949775539509780494),(344,1089973376486105234),(347,1008911880251736097),(349,114859759342597481028821024),(350,517249969341432039186687935647780430217282),(351,14698143899),(353,87971601727633),(354,101165808476298),(355,111225787599529899735777297),(357,138555177189617),(362,1715904447336759322),(372,911220587444230069240163860512),(375,1139513520599285898),(376,37782879880570133010530333),(381,8043645190835213647905),(382,1080950778497736734),(383,139104932503705),(384,8301899612819110232092),(385,27808651491859996669722653),(386,3948044635120968622127),(387,16443539660),(397,1558365330723045402),(398,16175030459),(410,3394610769566388969486),(411,36574175444396339576037408),(414,16711590054),(418,7084261373319203004449),(419,1507374),(420,1288047087694561297),(421,1031429878388105249),(427,139104933011625),(428,747761728222470101590587146254),(429,37783396411922745173434400),(430,9298023790048297885727),(431,132502896591017),(436,1126003273486426266),(437,623997344747949569275357003930),(440,76473745663674068514472104),(446,29231426707906249435325580566021436396928479019040),(447,1507475),(448,9298023790046486437952),(449,61146921975057198405520127935715278882),(450,1008889889078911009),(451,1126033510123397277),(452,39881261830077277384602241330707669006),(453,133056880386217),(460,36271980896493828345233474),(471,8080520683829738029195),(474,15790705694060463783962),(475,1126033510123397274),(481,13429788193594314203180),(482,1558298803491528733),(486,11585361481450796834863),(490,1269898),(491,8929296074156295331933),(507,12550865077),(509,1085492868750647441),(523,1130536559927328882),(524,1139547611231649980),(527,76473708765689470978318541),(528,16980533489),(529,465519862336850895076083253388),(541,102815008792729),(552,123314123386407213708361757),(556,2515266406971510306941989988876316),(557,125359426871515),(562,12349341855),(564,125359158419613),(566,9335147007962980720844),(572,66496823744058005491163275),(573,16980074671),(574,133051645681778),(575,1089994819714130034),(576,12987016787981636993041),(577,1504334223447384078),(580,36271648728982117673140258),(582,76473782579687914745594029),(583,109417084915087868489850910),(587,104581233963579429846736925),(588,123314123386405014953541657),(594,1982691),(595,1950091627960090650),(596,9224362949183079178379),(599,599211039165649095810855215197),(607,1089994815620489330),(615,7627077364375599745621268613234728),(616,1621361843598065704),(625,9298140884736309698590),(631,309512515282083774287235506190),(632,4462655056206179551408873255616652),(633,307042076882487431396084695084),(634,13429788193594314162220),(638,9335178522163913654445),(639,9334894770095198986378),(640,138554573168812),(641,131957301805228),(642,72846562218811482409656486),(647,75264634791069379107094560),(651,466990),(652,132503030833198),(653,9224362949183079407755),(655,34154552733070276633559054),(665,1130538209128112274),(667,16443195571),(669,1441214007528095776),(673,1085498366308491409),(676,1908920),(679,13724936103172250435636),(683,4612122915974116999197),(689,626472622208523625060424384684),(690,13577312604388730609711),(691,87971601817739),(693,26106331250),(701,1445681871819456526),(721,1026919682631073959),(722,264946673646399610962649014289),(727,87421711769746),(732,14351864145614343323654),(733,37783101309053563100954672),(734,14499438098204019736582),(735,1825580289944514897476308764278790),(736,14315123789751604543522),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(741,3023169),(742,32342160285461448380203034),(743,3547451),(745,9298276025712023183453),(746,3318029),(748,3481873),(749,111526358554691710335696904),(750,3547409),(751,14499591230488700059682),(752,3318037),(753,10293733599277256081474),(754,1765424249612419078),(755,3318039),(756,14206428078128464511811598),(758,3318043),(759,3416349),(760,2810231486030599995779489387459335799288602638),(762,3023135),(766,3514655),(767,3547423),(768,14647165183078376472610),(769,2515266397298923014271456770277404),(770,14499591248083033849922),(771,8264857503684092895328),(772,26307657842),(773,15973703867),(774,3186983),(777,3350823),(778,3186987),(779,183629113409616),(781,3350827),(782,6146189136449948229232385472061454),(784,3481903),(786,34155991687194967395319822),(787,15973761193),(791,3383611),(792,309519165923712734181814820878),(793,1071952929722081323),(796,990912328102273181),(797,3350845),(798,9799024707),(804,3547457),(805,136350045986846),(806,117570471193471488694116358),(807,27112964210),(808,32342123342433154566053902),(809,27381399666),(810,14942313105852063088706),(811,15052993570294320398402),(812,3219787),(813,3023183),(815,3481935),(816,1008911880251326497),(818,2842945),(819,32342160285446053338234894),(821,3514715),(823,16309428443),(824,86871217618974),(828,34156139337732941200875552),(829,3219811),(831,3252597),(832,4612194984013112664081),(834,37783396411922745173442592),(835,309519165923789298674753200160),(840,3383659),(841,32644945066125572801159182),(846,133050705985650),(848,131951194357872),(850,11806479192865622130720),(851,139103523545307),(852,15101198369),(855,3383667),(856,3416435),(857,136349240868984),(858,8892402627796627038377),(859,86446239360276122604666911),(860,9799024746),(862,1134986279256317967),(863,1466506),(865,11585118278274758623261),(866,3449209),(867,16980533486),(868,1026919683100868776),(869,11806208973589243494429),(871,3416445),(872,114852565031343941682167851),(876,87421711761561),(881,1085495067303846033),(896,83572682735640),(911,95669055742107),(912,28991684622),(925,9224214307853307166858),(926,9335178533706638016542),(939,76473782584190413989183692),(940,3948013091777675517966),(942,102264380407866),(944,105562915291200),(945,137451504255123),(949,123155101335648),(951,116561923948682),(955,34156139261156903793066016),(959,1507367),(961,1135006073687965820),(962,9335178535360200933549),(966,95668250337426),(968,34156139337730741036646417),(969,9224398977979896799386),(1039,13429788191944845393964),(1040,37782879880570133010571293),(1041,864786795631353905),(1042,183626025934922),(1043,87971601711151),(1044,3383583),(1046,3579078221848289452046),(1047,1292568831210160160),(1049,10551947470165694996502),(1051,1292568830941724704),(1052,1139548161054187691),(1053,8264979067335235330075),(1054,3383599),(1055,12986944725439260139551),(1056,87971601817745),(1057,11409670190),(1058,8043618171433854951451),(1059,539769061058762446553242501160),(1060,139104530219189),(1063,3481963),(1064,1135030266030686301),(1065,11806425149669892284448),(1066,8855419025868775497821),(1067,2482463),(1069,10551947470165694996494),(1070,11142315338119512449038),(1071,76171182054767300943806523),(1072,1008911880251637793),(1073,123705729622158),(1074,11806479192865622130736),(1075,9298276039463032807609),(1078,136355683434520),(1079,37783101309056312685584444),(1081,19647258443765338347929626),(1083,8154325639884241059904),(1084,15571108015),(1085,16980492507),(1086,19647258394216945615552526),(1087,37782879758955350080094225),(1088,9298280542513307353309),(1089,123705729695897),(1091,1292601819780579388),(1092,3514721),(1093,2892097),(1094,309514329630138468605683433504),(1096,4421951568671200922993423546572829),(1097,2951812344557387202574),(1098,1292586425543950368),(1100,3383643),(1101,32341164021669329054728209),(1102,27808651491857247890653210),(1103,3416379),(1104,2580767),(1106,138548264124540),(1107,139103523578077),(1111,66497856896837421320347796),(1112,3547439),(1113,1958072),(1114,1458351),(1115,2048175),(1116,11806425149670160719904),(1118,1932159145617358880),(1119,11745443982),(1120,14315123807345938333762),(1121,139105000005820),(1122,75566645222872955865129133),(1123,16980492475),(1125,102815075917971),(1126,139104933011640),(1127,2048178),(1128,1126033512875180210),(1129,137455262802098),(1130,29319845686892974311612430),(1131,34155991763778151293124625),(1132,3579082722150455705617),(1133,1196170),(1135,96217939001483),(1136,102816082550923),(1137,136355683762240),(1139,19647258394225192422604814),(1140,120407261962387),(1141,3383631),(1142,136905507086517),(1143,23690084366),(1144,3416411),(1145,1135044010932404336),(1146,139104933011688),(1147,2744607),(1148,19260899342),(1149,10738720915),(1151,1134992872366907451),(1152,37783211921949165929889821),(1153,8929061886975671803965),(1154,9298280542513911333085),(1155,19647110820264355939139598),(1156,74957828291418468139728920),(1158,8265123235304366096417),(1159,8781492448984833335435),(1160,1771099121151472033814),(1161,1116971880478531599),(1163,1089950282311655439),(1164,3481969),(1165,136349643333656),(1166,94905289007684416478355482),(1167,11806208971939372072977),(1168,19647110820272602746191886),(1169,37783211921949166198521888),(1170,11843593371688433352735),(1171,1080969473349263407),(1172,1126002723596443802),(1174,1026944424125661329),(1175,16616688737389691836617105506075492358),(1176,11142315338119445266446),(1177,19647258394225192691040270),(1178,1008926723725811808),(1179,1080959577744744497),(1180,32340979549718945017839630),(1181,1116994973847191595),(1182,13355929156955450859567),(1183,3416427),(1184,1080943079768596527),(1185,14020088508102268911676),(1186,75566571580014598082756672),(1187,13577366650333239574576),(1188,16711614569),(1189,7084252354570109820987),(1190,981886983818403978),(1191,1359923),(1192,1116998273120706712),(1193,7084387452663326171179),(1194,9298280542513307353300),(1195,1135044011537268948),(1196,720663361889640587),(1197,16308986022),(1199,133603213525146),(1200,3579082699059637731345),(1202,1013397337668722827),(1203,29319845722916825407553568),(1208,133600864059416),(1209,1085492869623087313),(1210,11806479192865420607517),(1211,2951812335760220307470),(1212,1558296054712459293),(1214,2048046),(1216,13356005721448725102666),(1217,12416385161),(1218,1121528814340014256),(1219,16175087785),(1221,3948044635120968745002),(1223,29319698112917294823981070),(1224,10551803340134145040406),(1225,16309403835),(1227,1139544862452711644),(1229,12765709907790813421594),(1231,134156727894203),(1232,72845455256526777952116878),(1233,436897547735875616),(1234,1126002722589589565),(1235,61057026490673648194666635),(1237,1585333595798052896),(1238,1130540411238703316),(1239,87421711687819),(1240,16712007861),(1241,1548469),(1242,616566981956874076480680198176),(1243,95669055742095),(1244,277331515939561726010775109666),(1246,1026944420635943057),(1248,229254349152330),(1249,1008926170479853643),(1250,16712081577),(1251,13577312604388260847663),(1252,1562802403186180128),(1253,15906644173),(1254,11879653542),(1255,136905171419305),(1259,16712106225),(1260,1139547611231781084),(1263,8043618171438351753274),(1267,1085492869623152852),(1269,4169401058203879604255),(1272,1418702609883824188),(1273,136905372827856),(1275,11806353092076122865689),(1276,1139516821147566234),(1279,360305564456271889),(1281,2048241),(1282,599228869677632616745851420703),(1283,34155991763778153507848224),(1285,157786093346842),(1286,9335178530961013186717),(1287,123617277192009961460531234),(1288,4612172457219889520669),(1289,136905507086549),(1291,309519165813032273038830600224),(1292,12765709907790410276893),(1293,125359426371741),(1298,8117414157133615824923),(1300,2951812335760220307473),(1302,4169297444625050714129),(1304,139104932921557),(1307,1085498366040080493),(1309,133603213639846),(1311,19647258430245742634549270),(1315,1126020867819135003),(1316,2039961),(1317,123705729687694),(1318,2039977),(1320,92919471218833),(1322,13577366650333239771216),(1323,34155991687204313848217632),(1327,76473782579687914410311892),(1329,544757697290793403921059741836),(1330,139103523545245),(1334,2744641),(1335,133053390569618),(1341,16980582581),(1342,37782916796570231252451357),(1343,11806479192865622065184),(1345,16980517083),(1346,139104932921525),(1350,13577925135720098955312),(1353,3579082731498519134234),(1354,27716616206),(1357,123615100291544634567647238),(1358,11806479192865420779552),(1359,11806479223652350337056),(1360,117269494144196338226946082),(1362,125359426871453),(1363,125359426764957),(1364,16309428411),(1365,11806208973589042167833),(1366,122105197422654854925770786),(1367,1126002723327918234),(1369,37782510941170765541007377),(1370,1071984269831037097),(1371,194069977063498),(1373,981870484633411611),(1376,9224218816400804126867),(1377,1117024664151253160),(1378,10551947455322220896270),(1379,136355885498548),(1382,1657454962584191024),(1383,16711565465),(1384,1507503),(1386,11806208973588706598929),(1387,131956496138384),(1389,1099011915781652647),(1392,11031603344631304355874),(1397,1139531115805270173),(1398,1121528814340161702),(1400,86871082655759),(1401,1657386792259026961),(1404,1504264404458881038),(1405,864777994169081871),(1406,1089970077414260850),(1407,68915892971992665942253714),(1410,136351925035066),(1412,810742502202261534),(1413,37783101309053013345042446),(1415,864790096045736000),(1416,1085464278964977830),(1417,7084337941660231131200),(1419,864793943463911488),(1420,1071958427885191337),(1421,91270136619150),(1422,990912328102273178),(1424,1008893738108059706),(1428,183625623232592),(1429,1504261105521393678),(1430,87971601817747),(1432,788217355763310608),(1433,120409074032811),(1434,50583642390542),(1435,87420973490319),(1436,11585118260681968443421),(1437,783713756672819338),(1439,125359426371729),(1441,1139547611231781052),(1443,12550865043),(1444,6899802946929127669784),(1445,9335178535360401997996),(1447,138004280074406),(1448,1026944424327389329),(1449,8892141388779454971934),(1450,16980517051),(1451,123159598211216),(1452,1585329197751697440),(1453,1071958978312134825),(1454,8892141388778314014750),(1456,9335174030106943537182),(1457,136905372827824),(1458,9335174027362191507637),(1459,1558304301117038618),(1460,9335178535359059763357),(1462,14020088509750865256508),(1464,1139544861982433437),(1468,1135009369000632363),(1470,1080987620392738960),(1471,623997044361407792359927455888),(1473,138546787344459),(1476,1071953480082833547),(1481,12550660238),(1482,309514329630138468605683433501),(1484,96768768688297),(1486,1585329197751664672),(1487,131957301805227),(1489,1634859997224173600),(1494,8781717634463827353766),(1496,1139531666702287002),(1498,132507124932784),(1499,16308813971),(1500,73449327879534231757643840),(1501,7084252339176946802713),(1502,9150666055327558205606),(1505,788217906391654539),(1506,16309403867),(1508,131956496572560),(1509,1621361843598065703),(1513,1008885488952279121),(1514,123706803478673),(1517,1116991675178483832),(1518,190222692999194),(1519,1630361895557619754),(1520,9298023757610624966720),(1521,133603280773290),(1522,133603213639849),(1523,124806650757288),(1524,1026923531391565992),(1526,138554908754100),(1528,75566276283478535056892058),(1529,842272647530389658),(1531,6936818042713054355603),(1533,708174246064032542235635736590),(1538,13577366650333239312401),(1539,37783101309053561758679057),(1543,1026923531391565991),(1544,125356876431532),(1550,810742502202212376),(1551,98967590600810),(1552,1026919682631098536),(1555,86446239585456102966550542),(1557,166029410197518),(1560,1008905284121591904),(1563,136354475171936),(1565,711654509138894875),(1566,136354072518746),(1567,136355548913776),(1571,225322920576877649162462814222),(1574,2040037),(1579,6936696433977169379421),(1581,86441553675605619815735313),(1582,122408351372412926619615298),(1583,123315045737123898500644930),(1584,6125535304028468298201679662481442),(1586,12987070831177367158816),(1587,20771215915288153484462596383238602758),(1590,1139543212782551252),(1591,76171514199768713013887147),(1593,8412728722437417705617),(1594,1026944420837302417),(1596,9187573055923261546705),(1598,16779190447),(1600,106390084321065885076029457),(1601,1026944424326987921),(1602,1441249191900184608),(1603,1360184397399375886),(1605,139103523578016),(1606,1292559484488859662),(1610,11585037196439035723823),(1611,1657386792259428400),(1613,13577348635934797013040),(1614,10551947470166701637663),(1615,12349464745),(1616,123709823328401),(1618,136905372442797),(1619,131951059804241),(1622,8781492448434943303822),(1623,16712081592),(1624,1288055334098952214),(1625,1071952929924194446),(1627,9335137999663073198253),(1628,76473782548155018826449053),(1629,19948530510337430280814598),(1630,8892357563211104788625),(1631,2398346971401226027025),(1632,864770297587687439),(1633,3948013076934201393166),(1635,9298140877039728304144),(1636,123160135082128),(1637,9298239962829606625341),(1638,8855419025868774957083),(1642,37782879876034095910985742),(1647,1359929),(1648,96725207695351221758197774),(1650,792357796324418850233786949664),(1652,66498483964537087903039633),(1655,301758769300455438),(1656,90068331206513149497139210),(1657,122108185952827929656680482),(1659,1445717609303212064),(1662,13355924648408021164079),(1663,1080962878159519856),(1664,1135026959979126877),(1666,1139547611097333965),(1667,3948040130967558660110),(1670,1026919682966642856),(1672,10551803340134145040398),(1676,9298140900131283918875),(1677,1116994970222714923),(1682,27716567054),(1686,1080966172666880043),(1687,5111761487559441564054505501360142),(1691,837756396002205711),(1700,8855301930079440609313),(1701,864774697848676383),(1702,711652310518341665),(1705,981883686357368922),(1713,810742502202146832),(1715,9298275991627162722397),(1717,9298239962829606887517),(1740,136349106462736),(1743,1089950282312065105),(1746,2040001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2525002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc4ba84171205 0x16443d643a38e66 0x4f456280df0fc2 0x1ccc1d1863f1052) (w 0xb94060875102ba 0xcc40b80030f82 0xe8c0cb84be8747 0x67438b80ab1406)) (q (w 0x65c23f849e8807 0x116c3f044178156 0x3043a887ff158a 0x574429897c887b) (w 0x1f0417280c10ea2 0x11de01988170006 0x1f8422083ad07c1 0x4f4562843d01b2))) (q (q (w 0x11dc31f882911d6 0x57420b87330746 0x3043a8819d0e2e 0x204401980030f82) (w 0x142c06d43a38806 0x2a5431f88530196 0x20441d183e30116 0x574055805d0806)) (q (w 0x1c5c17280c10ea2 0x205c00187c1033a 0x94a045c2890066 0x214c12b80cb0a16) (w 0xf8c54a863f06f6 0x57420183a31022 0x1c5c17280c10ea2 0x205c00187c1033a)))) (q (q (q (w 0x36e04582890066 0x32cc12982810241 0x36c03780cb0a16 0x1d4401982890116) (w 0xb4a019c0ab0182 0x99c3e0408b8546 0x2ae01987ef004a 0x2bf402789830129)) (q (w 0x144a060c2ed05f2 0x19cc3518493078e 0x27c06340db87e6 0x4fc124813d002a) (w 0x8ac4a48510833b 0xb6c16e82e1038a 0x36c42988b90caa 0x1f443fe863f0d46))) (q (q (w 0x1fbc01287c10ef2 0xfb414940db8066 0x2a541df85e2838b 0x23ac03783e1033a) (w 0xdec31f8829107a 0x1ff440b842f0af2 0x943e081650fa2 0x67601987ef0ea2)) (q (w 0x2a52144c3070b05 0xdec31f806f07ca 0x1ffc1de828905b6 0x1fbc01287c102ca) (w 0x1bc1ef42898066 0x15627d80548527 0x13e429282871b3d 0xa1e1f1857d17da))))) (q (q (q (q (w 0x15b43a882890731 0x6763fe87d1033a 0xa261f284470925 0xcc3f78025068d) (w 0x79419e402585e6 0x9601287c085e7 0x9601280030f81 0x22d456882cf04c1)) (q (w 0x27604e837a860f 0xd4c2c58ac10d39 0xbdc1768afd060e 0x142c462430795a2) (w 0xbb457e83530b16 0xffa1a3cad105ee 0x13c060824107a2 0x95c13786f500e6))) (q (q (w 0x142440883ed013a 0xbe438b817705b6 0x85c01280330fde 0xbdc1768afd060e) (w 0x108c399404f95a2 0xd46cf81a9105a 0xcc3f7805d00e6 0xbe4176802506da)) (q (w 0x2763a8800915a2 0x272027c04f0b6d 0x1f8445f803b00ee 0xc1c10b804f0b12) (w 0x2b4417b82ed15fa 0x1dc6888750809f 0x18fc41488bf00ba 0xca41b189f70e66)))) (q (q (q (w 0x85c1a387ad009e 0xbb457e82db060e 0xbe438b817705ee 0x9401987ef15a2) (w 0x2bf410b88be809f 0x27656882f705da 0xddc39983290845 0x1fbc38b817712ea)) (q (w 0x319a060c0250066 0x124c06180c5085a 0x20a44448349092a 0x1d44060863f0c8e) (w 0x1dc37a81a91b3e 0x274039803b006a 0x1f443fe80090046 0xbb416d836d0ef2))) (q (q (w 0x2b4417c871702ee 0x206401280330fde 0x30c2e2409d809e 0x1e46cf86168183) (w 0x18fc47580330fde 0x317c01885c4842f 0x28da018c49307ba 0xf9440882bd0a12)) (q (w 0xc41f1848707da 0x1de43e887fd085a 0xbe438b81770ada 0x9401987ef15a2) (w 0x193a018c04f1032 0x20fc24883e918ba 0x4f409f80c50062 0x1ff403a82730ea2)))))) (q (q (q (q (q (w 0xbb457e856d0fa2 0xcc3f7817705ee 0x23ac414805d004a 0x222432086cf0c7e) (w 0x206434e809b0c8e 0x2b4417c8717009e 0x21442494031813a 0x85c07981071b3e)) (q (w 0x222434e803100f2 0xbe438b81770c8e 0x9401987ef15a2 0x2fda018c09d009e) (w 0xca410a869d0552 0x1a941bb87330f5a 0x2bf416d803112ea 0x1c5c0bb82f705da))) (q (q (w 0xcc3f78ad105f2 0x2740278819004a 0x57c1884031917e 0xcc4352863f0c5e) (w 0xc410282150f5a 0x2bf416d804f1032 0x1c5c0bb82f705da 0xcc3f78ad105f2)) (q (w 0x40c5f84031804a 0x2760fd8c9e809f 0x191c2ba88890929 0x5e41fa837b14ae) (w 0x9d413988110dea 0xb640fd82c115fa 0x93c12b8ad105b6 0x205c01280330fde)))) (q (q (q (w 0xc601881e50a16 0x2062081c22f023d 0xcc408fc13514ca 0xc4405480ad1206) (w 0x8cc11887ad14de 0x81401287ff042a 0x79416c829b0062 0x85c1c58afc842f)) (q (w 0xb04285863f0c5e 0x85e0f282d705b2 0x79416b850b0715 0x2a4056811e857b) (w 0x1eb453789030d4a 0xaf457e82150466 0x1ffc10b83770652 0xb0416d8031004a))) (q (q (w 0x2a60f282d705b2 0x5e43a880750de9 0x40c12980a902ca 0x1fbc16b82d90582) (w 0x79428580250066 0x323409f40318062 0x2b60f582448153 0x40e21784290731)) (q (w 0xbc00a81eb125d 0x4f41248247013e 0xae42ff88b1027e 0x19cc4758292823f) (w 0x1e5c01987ef092a 0x2e8c27242178062 0x195c1d883c3088a 0xfa42e285bf0d3e))))) (q (q (q (q (w 0xa1c41c423387ca 0x8cc011821d091a 0x92c0ed801505ae 0x162c192880b040a) (w 0xcec19c87ad1032 0x1f443fe82b30656 0x143401987ef0ef2 0x9412c806f042e)) (q (w 0x32c404f88b101b2 0xca401887970bfe 0xa1e0ee824a8467 0x22c403785c3005e) (w 0x18342ff8cb1013e 0xec42228b34857b 0x1eb419285910fc2 0x92c102830d0426))) (q (q (w 0x185415e8001002a 0x8cc5568aa10caa 0x1f443fe83770652 0xf941f4806f0ef2) (w 0x97c01987ef042e 0x22c406c802504b2 0xc43cb85ff1962 0xaf662f86848467)) (q (w 0xaf440c8c6d0a41 0x1f443fe87ff0a0e 0xc1e01280330fde 0x170c017877f0495) (w 0x104c18382e7018a 0x171c2ef86550c5a 0x1de43e887fd155a 0x1e5c12c825f04ae)))) (q (q (q (w 0xdbc16d809f0062 0x141c4c242e7804a 0xb9c16f8817060f 0x22c42ff8cb10466) (w 0x1e5c03783e3004a 0x85c1f283e90062 0x8ce12b80330fde 0x33ca173c257060d)) (q (w 0x13542098afd0caa 0x148c27c84f70742 0xdf440c830d8a42 0x124417388170a0e) (w 0x1ff43ff82330cfa 0x1e5c01287790fa2 0xf941f483e30062 0x95c01987ef042e))) (q (q (w 0x1ff43ff830c8467 0x1e5c01287790fa2 0xc3628382570062 0x1a3416f854b099d) (w 0x206462f8c5d0b8e 0x1f443fe8817061a 0x143401987ef0ef2 0xc43cb825904be)) (q (w 0x1244183830d804a 0x190c32386c51112 0xf941f483e30466 0x95c01987ef042e) (w 0x1244173830c8467 0x17e441486c50ce6 0x1bc1f18233027a 0xf941f480310f2e))))))) (q (q (q (q (q (q (w 0x8ce01987ef042e 0x1a4c2c48a4700a5 0x111430187e1041a 0x1fbc2e3865708a2) (w 0xae42ca84430066 0x1e5c012837b06f2 0x1ff43e887790062 0x1c5c17f881685cf)) (q (w 0x79c17082e315fa 0x11043f042e3804a 0x162c06c83ad0762 0x88c3d6805309ca) (w 0x1a6417182e7065a 0x1ff41bd8379023e 0x1bc01287790fa2 0x88e22180310f2e))) (q (q (w 0x195c228844501e1 0xbc00385c50bd6 0x91c42e809f002a 0x20f4658813d0492) (w 0x202c111863f1052 0x1de43e887fd09f2 0x1e5c03780330fde 0x1712003c4e90062)) (q (w 0x91c04f8015005e 0x20f4658813d0492 0x1eb2111c06f1052 0x18fc53f82e3863a) (w 0x317c22487e10446 0x1f443fe80071032 0xc43cb80250ef2 0x1fbc10b83e507d2)))) (q (q (q (w 0x1f82003c2330066 0x1fbc2248a7f05c6 0x14ca171c0250066 0x14841698cbd0546) (w 0x16c42d985b50b16 0xa8c17188188547 0xdec1bc82db0652 0xa8e22180250ffe)) (q (w 0x1f842c489f314bd 0x317c20984451032 0xa8c31f82230cae 0x1f443fe8443000e) (w 0x1e5c6cf83e30ef2 0x85c1f283e90062 0x1e11980330fde 0x19f4324811f06f5))) (q (q (w 0x8cc003849112ce 0x1de43e887fd00de 0x1e5c01280330fde 0x2bf2003c7510062) (w 0x13e454284a5139e 0xb2c10bc9f309a6 0x109c0ce42338a0e 0x1fbc11988170856)) (q (w 0x67601887970066 0x10143f0844903c1 0x1ffc27d83a11016 0xaf2119c0330fde) (w 0xbac2e38c1103be 0x1ff43ff8afd0566 0xcc3f787790fa2 0x8cc29041df804a))))) (q (q (q (q (w 0x1e5c283875100de 0x1c018819d04ae 0x135417a82028467 0x1014502420383c6) (w 0x304440583a10f5a 0x2064175852109ee 0x1d443ff81df15fa 0x10ac12c825f0a0e)) (q (w 0x205c21787170406 0x1bd401987ef060e 0x94018879704ca 0x77e003819d04ae) (w 0x77c1198cb71031 0x1c283819d04ae 0x2dc41eb8492833b 0x2d8c54a8ac70ce6))) (q (q (w 0x1e5c03780330fde 0x6741f187510062 0x77e27c81d30a0e 0xdec1bc811f0cc5) (w 0x1ff454a863f0526 0x1bc01287790fa2 0x8ce3a880310f2e 0x10143398c650fc1)) (q (w 0x1bc01987ef152a 0xfec3a880310f2e 0xf8c11982650dea 0x67401280310f2e) (w 0x156c4eb42a38ffe 0x2ab41448654857b 0x101433982b30fc2 0x1c5c1018a9515fa)))) (q (q (q (w 0xaf440b842f0856 0x1ff4151881903be 0xcc3f787790fa2 0x104c12b875100de) (w 0x8cc13286f507f6 0xc43cb800707c6 0x1e3ff819d004a 0x5ec39984571201)) (q (w 0x10bc2bc85710e2e 0x1fbc23e82cb102e 0x165400380250066 0x10440048116833b) (w 0x1ffc10b82bd07f6 0x45e283887b0062 0x1bd448b8265055d 0x10bc38b818302f6))) (q (q (w 0x162c3f08117102e 0x280c43d847d1016 0x1fbc0ce88190a0e 0xc43cb80250066) (w 0x5f46cf4117800e 0xec403e89a30e66 0x202c2c587e10f5a 0x1fbc501887b08fa)) (q (w 0x1c28381170066 0x27cc11d830680fb 0x1eb40be88ae833b 0x192448f86a50dea) (w 0x6741f184950cfa 0x2bf42ab8ca50e66 0x26c44aa82db084a 0x32bc4e289d7120a)))))) (q (q (q (q (q (w 0xcc3f787ff09a6 0x1c0188797004a 0x77e03e8819022e 0xafc25784350fc1) (w 0x185c02e891701b2 0x19cc475889907be 0x1e5c01987ef092a 0x1f440c81170062)) (q (w 0xb942ab4203800e 0x60c0be87170e66 0x205c23e82031b3e 0x9401987ef03be) (w 0x1f440c8117000e 0x83453f881e800f 0x1eb434d839700fb 0x3044300848918c2))) (q (q (w 0xb6c15c81f30456 0x1924458837b06f2 0x120446b87910cfa 0x1fbc3bc87fd0ffe) (w 0x204405580250066 0x45e0188797000e 0xeac1208049010d 0xca46308383040a)) (q (w 0xdec1bc82b903e6 0x192445885dd1232 0x1e4433e867709d2 0x8841fa848111ae) (w 0x20f435183828093 0x35407e83a703e6 0xae416d877905ae 0x205c0c6837906f6)))) (q (q (q (w 0x1fbc37a83f5066e 0x1c40880ab0066 0x21e01280310f2e 0xcdc0438049022d) (w 0x1ff437a829507ea 0xdb401987ef0ef2 0x1c40880ab004a 0x1702024c0310f2e)) (q (w 0xae40f9822b0ad6 0x24641bd83790a26 0x125433e86770c92 0x1fbc3bc87fd140e) (w 0x204405580250066 0x21e0188797000e 0x21a06ac1f30911 0x204401987ef07da))) (q (q (w 0x162c2d84087800e 0x45e0568c6081fb 0xa3a0c6c1db1241 0xcc3f7808707da) (w 0x1e5c0038811004a 0x7143f740878062 0xc43cb80250066 0x71604380071022)) (q (w 0x23ac33c83c107b5 0x10a408180db08aa 0x60c3998717085a 0x1f443fe847d02fa) (w 0x71440b8049004a 0xc43cb80ab0466 0xcc3f783ed010e 0xde2003c0071022))))) (q (q (q (q (w 0xc6324837b023e 0x12632488b119c1 0x51436c80f30d39 0x1d4438b87330dea) (w 0x5940bb817102f2 0xcc3f78025000e 0x961a088b8800f 0x2c72019c1850291)) (q (w 0x11242194087821a 0x36e0398cac8157 0xc02081c65b07bd 0x43622487b7089a) (w 0x235208fc2f705a5 0x924065414587de 0x7160cb849c830b 0x25ca0efc18b1915))) (q (q (w 0x2832101c9f3096e 0xaf4101421789f2 0xf8c1ee420393ae 0x17ec221865f0936) (w 0x8ce1d8813d0cce 0xc52147c10904fd 0x99c52b42a39142 0xb8e1378512855f)) (q (w 0x214a173c58f076d 0x141c29142ff8c7e 0x1bc2bd430189aa 0x2d62186c26710a6) (w 0x15745a543118892 0x9bc163431d83a6 0xce60c98a1a858f 0xc86191871f0641)))) (q (q (q (w 0x195a191c45b0939 0x33fa1a3c3eb07ce 0x33fa1a4c34f06a6 0xb241278b19046e) (w 0x2b4410d81e50a16 0x18fc1d88d2486df 0x16441bd88090fbe 0x1bcc1b487bf02c2)) (q (w 0x1cc01d825715fe 0x142c12a824f00ba 0x1d3c16d80090ff6 0xdbc16c82a111c2) (w 0xda60f2821b15a2 0xb641b482a90d41 0x81c3da436983ca 0x1f7c07787aa840f))) (q (q (w 0xdf66a587b686df 0x1f32122c2670489 0xe0e1c6838f09c2 0xe2e45c85cb138d) (w 0xe5e23a8193093d 0x3de1aa80f70649 0xf821ccc0fb0259 0xbac1fb43a380de)) (q (w 0xede57c87f28757 0x2c441dfc2750d91 0x1f7a150c2a106be 0x5741be43898712) (w 0x326064870d0e8e 0x7121bec267128d 0xd4c27e41c5954a 0xa821e0c4710b16)))))))) (q (q (q (q (q (q (q (w 0x141c57642a18436 0xf5e10d88be8787 0x9021f9c41d0821 0x332c1bc42418432) (w 0x99c3e243f58f7e 0xfcc2c143f7902a 0xffe0a8849c87e7 0xe8a201c4e30e8d)) (q (w 0x11e2209ccb111ee 0x54415b886101fe 0xd2e1a587e8882f 0x10766538bd30fd9) (w 0x1fac212c3b112ed 0xa9e22482a6884f 0x1fac3f988210e55 0x10ae42887a30fae))) (q (q (w 0xe2221ecc4d1905 0x2054398874f00de 0x11560c582c28713 0x672238c2730195) (w 0xf7a23bc1d518f2 0xe9406a447d87e2 0x7dc4948c20874b 0x120617c858488ff)) (q (w 0x234219ac4490669 0x257c118847f17ce 0xb240fb82ab0b1e 0xaac16982d905ce) (w 0x2408784fe85cf 0x11fe30e824a821f 0x1c943a081550dcd 0x1424059405b80b6)))) (q (q (q (w 0x1062c780408167 0x11b207bc58b01ed 0x119c20f41558736 0x117622e84a8883f) (w 0x146a0c8c0f30321 0x142c55a44678b22 0xe1e2c7838688db 0x13a178c44d05e1)) (q (w 0x2427f404f8b22 0x12266268880890f 0x1d8a0b1c16312c1 0x4241d7448b8b22) (w 0x12362848504875f 0x1f2254c11d1121 0x1124437407d844a 0x994417813c895f))) (q (q (w 0x1bc06544bf80c2 0x26dc01e81c88987 0x1336072872a8997 0x12d43ff8027132d) (w 0x36462b44cf896e 0xa26ac4390866 0x1af43aa40039b4a 0x138603286f289b7)) (q (w 0x1612271c58d116d 0x8343f544bb8976 0x13ee2758a7c89cb 0xeea27ec06f0e8d) (w 0xdc09b43bb8796 0x1ec208ac11b022a 0x1d5440787e5047e 0x11b40fe8b98826f))))) (q (q (q (q (w 0xf2e65680ca83fb 0x1b9c37c888d0dd5 0x3bc5ee446d8dca 0x14163c285aa89ff) (w 0xa8e55d82a3184d 0x143661388450279 0x46a28dc1f51399 0x1d64407411b8076)) (q (w 0x148e3aa87e50f62 0x952294c00900f1 0x17457880cb042a 0x14ce5c187e48a63) (w 0x174298806f0795 0x205429983b68797 0x54409982b6876f 0x54e0a987c28a63))) (q (q (w 0x14f664e85f5138d 0x109e3a384270fad 0x14fe3a3830d0fd9 0x1fb43768bd31451) (w 0x1f5c3f583b10e8e 0x2bc449380528a83 0x15361f1819c8a97 0x155620c823d13b1)) (q (w 0x11b63768ca708d9 0x1d1439f8cfd0e99 0x156e037874e8aaf 0x15764ba86651431) (w 0x23fc39183410f61 0x15662ac8b688abf 0x1ed208ac1150261 0x9ec1df413197c2)))) (q (q (q (w 0x2540c78020877f 0x41c3b04021812e 0x99c06541078216 0x1edc0b686ec8ac3) (w 0x1efa0b7c16f0e56 0xfb43d5456b87da 0x12541f48c5e8adf 0xb943a945718922)) (q (w 0x326c1ba45758dfa 0x1b5c36986491232 0xe6605c839886eb 0x9a16ac2d50b3d) (w 0x15222bdc74b08b6 0x250c3a6454985f2 0x50c29d86410d9e 0x24143a784890a92))) (q (q (w 0x1d041a084430af6 0x1d54552871d0006 0x1d422bdc74b114e 0x116c2bd864b004e) (w 0x272c281457b8e96 0x1d3432887448a07 0x16060ea88a68aff 0x16660708c3b0e45)) (q (w 0x168623a872d114d 0x166655d85990f41 0xc22d3c03f07b1 0x1f3c49386f302c2) (w 0x16a63df87750ff2 0x16ae3a781570e61 0x1d5a171c3f105c5 0x16c427c83c103aa)))))) (q (q (q (q (q (w 0x144a1e0c3530b16 0xf0456345ad84ce 0x16042c5850503a6 0x10420781b68783) (w 0xf061a983c117c6 0x1efc37389271809 0x173c0af86c28a0b 0x8345b380cb0cda)) (q (w 0x57e22682f101ca 0xf465b183d1060d 0xe9c1d485db0a29 0x313416483708753) (w 0xd5e20c88cd06ae 0x1bec38681710e0d 0x16060b4872a86e3 0x27022dac9f10629))) (q (q (w 0x92c086861f0762 0x32c3de84870f8a 0x6dc10881db049a 0x1740a48205007a) (w 0x12bc3df45bf829e 0x1f0c0c58ca50f6e 0xca4004856900f6 0x2c3c3e287b503ca)) (q (w 0xc9c164858b0b22 0x2d1c15481f7063e 0xb9c3de87c10292 0x11340f045c9829e) (w 0xd442c887250f6a 0x1ef4167831f064e 0x17462b487c28b97 0x1ed41d8810d1669)))) (q (q (q (w 0x249c603410d8f7a 0x15a43e18caf0f7e 0x21c1d784430652 0x9fc3e285cb021a) (w 0x1740a487bb039a 0xfc3de82e70f82 0x1b9c58980cb0ec2 0xebe0a785c9166e)) (q (w 0x1eec2c88c0f064d 0x78c13f87c48b97 0x1d841d785cb021a 0x1740a487bb0b92) (w 0xbdc2e843af829e 0x1d843e2828f0b93 0x1f0402e87bb021a 0xbe422d81aa821b))) (q (q (w 0xfc04385690f86 0x4342e4804f0ec2 0xebc10882d7166e 0x1f040a4814f0f76) (w 0xfc3b0408785ce 0x1cec15484ca821b 0x16fc3da85911666 0x21e0a78087007a)) (q (w 0x1d3a154c55506ad 0xd5e3df86f302c2 0x4c62c685870261 0xc21d7c0ef0871) (w 0x1d3a265c26500c2 0x2fa2030c6f300c2 0x12cc16b82d90402 0x16fe1338a068aab))))) (q (q (q (q (w 0x1cb22e4cc4d167d 0x15ec3dd815782ae 0x544250849d125a 0x1d2a2e5c2b700b6) (w 0x172a0abc7bb02ae 0xc942af45db8006 0x8045de45df8652 0x222c5ce4201898e)) (q (w 0x2f1400344c790a6 0x203449d85cc8bc7 0x2aa400345cd8f5e 0xfc40328b2a8bd7) (w 0xf8c24d841c8be7 0x187615480068c2b 0x2ed41e88a130741 0x2f9c1e146298a0e))) (q (q (w 0x1084003462b8b46 0x136435a85848c5b 0x1ae4343876089b3 0x1b7231bc8a50d42) (w 0x57e37c86eb02be 0x52a321c1811659 0x196c579414b8316 0x5e00b805e8cb7)) (q (w 0x6bc0d98bdf0ee1 0x6ce1aa8be280bf 0x127e23a8c73093d 0x22d20bfc50902fd) (w 0x30424c46658582 0x1a0e2698c6e8183 0xf7a349c1e50421 0x2c5c043469580c6)))) (q (q (q (w 0x2c40e440878006 0x1e1a10fc03d043e 0x3434471800305e6 0x1eec313821f04a6) (w 0x1e1c252850b03ca 0x8542aa421f8006 0x129443c81e5043e 0x1e1c45a80030f0e)) (q (w 0x196c23e421f8006 0xefc13987bf0dce 0x2b4445a82c1161e 0x93c0fe805d04ae) (w 0x21e4264821f117e 0x142c0f287bb094a 0x2ee20fec0030f0e 0xa9445a421f8006))) (q (q (w 0x2e2413a800b054b 0x142c3dd80790166 0x1e1c0f281fd043e 0x2e243b040798006) (w 0xc3c3850b03ca 0x251c36387c48167 0x95c23e88eb0d46 0x1e1c0fe87bd0a16)) (q (w 0x1b9c03c87bf07e2 0x87c29480b30006 0xc3c381e503fa 0x2ce22f844080f3) (w 0x22fc117851b0531 0x142c0f2807904a6 0x2c3a10fc0030f0e 0x87c13d8299854a))))))) (q (q (q (q (q (q (w 0x1e412988bf045e 0x1e1c0fe850b03ca 0x146c12940798006 0xa6428581e500ba) (w 0x17445f8253045e 0x1e1c28581e500f2 0x7f203cc1fd0006 0x9cc13c8b0f054a)) (q (w 0x1e603c80030f0e 0x1e45c48bb70ec1 0x1e1c0f2850b03fa 0x32941b340798006) (w 0x87e072872483fb 0x19b429086491909 0x2844072843709d2 0x14ea117c331089a))) (q (q (w 0x1b5c1ba864906e6 0x246a139c5730b36 0x116c0138007120a 0x21b213dc7110936) (w 0x9ec4b984070596 0xa66210827b8e22 0x229c4f382bd1235 0xa64003827b0e22)) (q (w 0x2384349870084f7 0x2cec08287008533 0x2d22152c2990102 0xa9615286db0316) (w 0xa94160c1090291 0x124331861685e7 0x99c02e83f106e7 0x2e4c0a881090e0e)))) (q (q (q (w 0x4244b286db05e6 0x1c5414c8703054a 0x229c154429984f6 0x1ddc26e8712854b) (w 0x25e4221849b07c6 0x18fc43988990872 0x1bec1378ad5065e 0x3d436d81510e16)) (q (w 0x11540a680d90216 0xa643828707029e 0xaa613d87150012 0x185c0a880490cc5) (w 0x24dc1f882f38292 0x1dc01d86db0e06 0x1c54154805d00e2 0x1ea154c70704f6))) (q (q (w 0xaa40a483758316 0x23ac30b44218486 0xfc437d8ad50c7e 0x52c0a486db0302) (w 0x9ec38a84210196 0x52e14c87050e0e 0x9ec38a826f029e 0x99c0a542998e0e)) (q (w 0x2f540c58703028e 0x9ec38a82990db6 0x2bc38041478e0e 0x50a0a3c1470552) (w 0x51c38881511436 0xac14e8cba8297 0x2ce4008c3150022 0xae06f89911a22))))) (q (q (q (q (w 0xf8c50b84c916fd 0x2a9436d849b04de 0x18bc01586fb038a 0xcc429d863f1052) (w 0x1c4438486ff0e36 0x1bf4383827b0e2a 0x52c2b48719028e 0x1694385402b800e)) (q (w 0x21e42d889ad0e06 0x144c26484e91462 0x9bc0a386fd0a2a 0xa66383827b0e2a) (w 0x1924265851706f5 0x129414c82a98d5a 0x126c13783e30e26 0x71423a83630db6))) (q (q (w 0x1c4438787090dfe 0x1bf4383827b0e2a 0x29ec60e814b028e 0x441894299949a) (w 0x20a431789911a22 0xcbc06f853b0c7e 0x52c01582990df6 0x1c2437f85690e32)) (q (w 0x1bf4383827b0e2a 0x463828007028e 0x95c28884eb0e25 0x1c043228b891232) (w 0xcc4207853b03ca 0x132428587150e0e 0xac363871a8057 0x1c14008814b04f6)))) (q (q (q (w 0x1b1c008402b8a16 0x9dc4b842998a16 0x18fc25186910e26 0x1c6c198853b10f2) (w 0x1c14383802b0532 0x9ec38a80110296 0xa6622f80268057 0xba431f883d06b1)) (q (w 0x1b6c57884cb0d5a 0xa6424d83e316a2 0x1bfc15281550e32 0x52c388870f0e12) (w 0x51c37e87050022 0x1c1c015870304ce 0x25c20aac27b0e2a 0x29fc31f8829193a))) (q (q (w 0x1c0c13381550e36 0x51c37e87070056 0x1c54008814b0e0a 0x250c389401184f6) (w 0x7c4389402b8d9e 0x1c2c221827b0e2a 0x52e388845b0e36 0x1c5429d802b0c81)) (q (w 0x11840a1871b0886 0xae0a3870704f6 0x3840aacaa50df5 0x1bf4388802b0e16) (w 0x552015c14b028e 0x1c4438d802b0682 0x1c44453402b8e0e 0x272c5cf402b8056)))))) (q (q (q (q (q (w 0x68c1aa81b30b62 0x9ec388840716a2 0x126c008858b028e 0x16c20a5c02b093a) (w 0x2d440d183550a06 0x162c0a3827b0e22 0xf04015849d0936 0x1d5c48d41558022)) (q (w 0xac2c5827b0e22 0xe6c008814b000e 0xaa44a3414b82aa 0xf5c065415584de) (w 0xd04380877704ce 0x2d4404486fb0812 0x13ac0aa86db038a 0x12741f181510e26))) (q (q (w 0x1c3c38486ff0936 0x51c37e87070e22 0x1c6c13d87150022 0xc008c02b0296) (w 0x111422388c08057 0x26bc5968700828f 0x1c346a6836d06e2 0x1c320a5c151070a)) (q (w 0x18c37b41558056 0x11bc4b984a08367 0x9ee2c7800683e3 0x22fa14cc6c7000d) (w 0x84435942a98076 0xaa6154835983ca 0x794285851b0241 0x22d40f288030542)))) (q (q (q (w 0xaa44af81e5049e 0x842090c50b06b2 0x1acc150c121049a 0x1cc35942a980ee) (w 0x48410d81b686b3 0x20615480810a52 0x20437b82a106b1 0xc8c0138ca08103)) (q (w 0x674476862a8243 0x55c0a881208543 0x48615b814300b6 0x1c1a0abc57b1941) (w 0x217c3ce42a98296 0x1b7c0ae86da8647 0x5cc0b086fc86b3 0xcc418a435986b2))) (q (q (w 0xe1603989a686e3 0xac21ebc40b000d 0x163400342b18a4e 0x108629384a48817) (w 0x1a21bc535000d 0x149c20844458a72 0x117e2c380068823 0x1a237c551000d)) (q (w 0x103c0034407880e 0x128e2938592881f 0x1a155c2ab000d 0xab400344a58aa6) (w 0x140e2938956855b 0x1a28bc993000d 0x265c003453593b2 0x15464ad80068a73))))) (q (q (q (q (w 0x1a2a9c52714bd 0x149c53745739426 0x122629384888af7 0x1a2c3c867000d) (w 0x2f8c003458d933e 0x164e51d80068b1f 0x1a2d2cbe5000d 0x149c2b1465b9686)) (q (w 0x106620c80068ac7 0x1a34ec849000d 0x2b6c00340f981f2 0x107e293841e8d3f) (w 0x1a130c52704c1 0x1040034027804e 0xe1e1c380068083 0x1a165c5270595))) (q (q (w 0x23d400346ab92be 0x1aee2938bec8d6b 0x1a35ec8ed000d 0x149c1f944e389c6) (w 0x11de23b800687e7 0x1a173c2e7000d 0x1564003452791a6 0x19be33780068ab3)) (q (w 0x1a098c131000d 0x2edc00346298c52 0xa9615280068d83 0x1a150c2a1000d) (w 0x208c0c240078242 0x61622d8ca08243 0x912361c1750f55 0x1e843ef87dd041a)))) (q (q (q (w 0x160c29b8ace8d8b 0x2c445a453785f2 0x1b1e5e484108b07 0x1b4e470869311b5) (w 0x1c9236ac0f511bd 0x32a178c7bd05e2 0xc0f287b50d8a 0x30f422f46c583b6)) (q (w 0xe9428846db8b12 0x31d437543a58a26 0x5a40b987d70e52 0x1ed43ed815105f6) (w 0x162c13042fb8e16 0xbfc06546e188be 0x1b8436281e5107a 0x162c16d82f905f6))) (q (q (w 0xc3da86db0fbe 0x12f42c242fb8b12 0xbec16b82fb0db6 0x52e0bb814a85f7) (w 0x26d217fc3ed1345 0xd9a362c34108ae 0x19432846db846e 0x1bbe16d8a8c8dc3)) (q (w 0x166a37ac8eb0d29 0x1bfe32086fb8d9e 0x16ca380c1930939 0x87c3da45a18b42) (w 0x133626687d6843f 0x1c0e39a80e50fc5 0x2cb4387c9af0ec1 0x16060bb85808e23))))))))) (q (q (q (q (q (q (q (q (w 0xaa42c08bbb0f6d 0x7cc15c86028b03 0x214c45c85bf0456 0x19f432483ed138e) (w 0x8ae5ce86771232 0x3c3b581790ec1 0x174e2e987f08c07 0x1c5e2af894b0f89)) (q (w 0x163238fc9af0edd 0x1cce25b84b10ad2 0x1ccc39dcc4d1005 0xcbc2d088068e67) (w 0x12d425b83290662 0x14941fe8d628b43 0x7440eb825704ca 0x149625a84b303aa))) (q (q (w 0x9c5da806b0521 0x200c2b488790a0e 0x7540e884b1189a 0x9cc014406b8966) (w 0x133c3c187f709d6 0x1db462688030ad2 0x2c3c3d385a10f96 0x1ccc0ea81d703a2)) (q (w 0x21e4065806b0ff6 0x2b0c2b084b10966 0x12c403587fb189a 0x7540eb81d1161e) (w 0x99c29287fa80d7 0x3bc49c87f684e7 0x16343d3806f0b42 0x12dc25888030ad2)))) (q (q (q (w 0x32c62682730fb6 0x2c3c25984b110f2 0x7540e8806b1612 0x894109406b83ae) (w 0x1ac2b483d684e7 0x200a035cc4d1006 0x12cc1cf85690a06 0x12dc258858d0a4b)) (q (w 0x2ed414084008ac3 0x12cc1ce85090a3a 0x1cb2200c06b096a 0xec4106889d144a) (w 0x20c3fb8449172a 0x1fa4292840b0fb6 0x1e0c587833100d6 0x20e0eb81d503a2))) (q (q (w 0x5c41a580f90e59 0x18fc4328a7f05b6 0x149c14d8c950c5e 0x2c3c198806b0fd2) (w 0x32c0ea81d703a2 0x23404187f70a4a 0xf8c12b8291011e 0x12d4259851d176a)) (q (w 0x1e0c2b087a706ce 0x32c0eb81d503a2 0x200a041c5070802 0x23625b856913ae) (w 0x230c1b2846b099d 0x23422f808f8a72 0x75425b81d70616 0x1e9a046c083096a))))) (q (q (q (q (w 0x20e041808d16aa 0x75425b81d7011d 0x2d62046c45f096a 0x15a439d408f8886) (w 0x12c443c408d811a 0x2cb438f40f98966 0x5e41a5872d1ac6 0x32c343815102e2)) (q (w 0x2343c187f701f2 0x2c3c1cf839d0f4e 0x1fa40ea81d703a2 0x1ccc04187fb00d6) (w 0xd143b5406b8006 0x23616d83f28107 0x11e207ccab70925 0x157c3ce41d1831e))) (q (q (w 0x331c24941d58e2e 0x13ec3e241d78dda 0x1edc3de87bf0f3a 0x1ac55343458e4a) (w 0x71603581c48697 0x229a1b2c06b0741 0x1ac353436780d6 0xe7e0358972873b)) (q (w 0x2a006c06b0019 0x1ac3ab400b80d6 0xfce03584688743 0x1b22200c06b14c9) (w 0x1ac5a8446980d6 0x11e60358be888d7 0x3082258c06b1379 0x1ac3c944b380d6)))) (q (q (q (w 0x9fe035827e896b 0x2a9222dc06b08b5 0x1ac1fd44b780d6 0x61e035818687f7) (w 0x13a0efc06b03bd 0x1ac147404f80d6 0xce60358338851f 0x168a267c06b1a19)) (q (w 0x1ac65c44fb80d6 0xefe03583be8a13 0x127a28ec06b0c55 0x1ac152449f80d6) (w 0x6160358184854b 0x7c2150c06b0541 0x1ac14f41f180d6 0x1ae0358a1a853f))) (q (q (w 0x22e2292ca0f06ed 0x162c4fc87b3134a 0x139c102820d0f3e 0x260409e87d501b2) (w 0x20f449f85fd0c7e 0xe3c1c6861f0c46 0xb5c17b87d28a4f 0x2abc1a984690ad2)) (q (w 0x76c1738325064e 0x15a43e943278b16 0xc9c06c8cee8a73 0x81442e879f0492) (w 0xb9a193c527048e 0x144406c80050ad2 0x1a442ff86a3027a 0x1f5427589810d32)))))) (q (q (q (q (q (w 0x2174124879f064e 0xe4c1c7838d0a4e 0xeba193c3950722 0xe340554391871a) (w 0xebe4c087cc8157 0xe82293c45f116d 0x11244e4446388c6 0xf8c3e481290156)) (q (w 0x147415084770a86 0x32bc4e287d505f2 0x134c35e85730d6a 0x141c1eb87c70006) (w 0x3e61c680f888ef 0x85c006800b0c79 0x1f54393845f0ab2 0x3e422184490896))) (q (q (w 0xfec3e486e902f2 0x1f1c00187b3073e 0x3e620383e307ae 0x1aac3c4820d0f3d) (w 0x139c06c820506be 0x1974478893f0872 0x1f1c1c7838d1652 0xf8c07c87cd07ae)) (q (w 0x22fc598874281f3 0x1e240b28179081e 0x262c1828685040a 0x1f1c1c7838d0892) (w 0xc3d9833107ae 0x544117872682f3 0x1f2424d84a1096e 0x1f3431687d502f2)))) (q (q (q (w 0x1ecc1c685eb0f3e 0x141c1eb87c70006 0x3e607c84770fa6 0x10e4334884f075d) (w 0xe3c1c682e701b2 0x1f1c3ea80f90f9e 0x130414c417987ae 0xd4c02042178aa2)) (q (w 0x103c34e863d09f6 0xb4c0fb8179042e 0xdc2020c5510556 0x149c45f87d5040a) (w 0x173c07780030f66 0x197c1d187890cda 0xf5c3e383910cd2 0x5e61c680410f3e))) (q (q (w 0x19b4137864915a9 0x62c21c87270dd2 0x53c0a680d90302 0x1f3c00187b3071a) (w 0x1f1c020879f01f2 0x85e0bc874307ae 0x23c421c80d9029d 0x85c3e488250cba)) (q (w 0x1f3c1eb87c7071a 0x5e60bc874301f2 0x1c9c06c81810291 0xe443a1843901ca) (w 0x1741f0865d11e2 0xf5c3e3838d02f2 0x1f4a10bc0410f3e 0x52c17f842f0c3a))))) (q (q (q (q (w 0x2ac3ea86d90e12 0x1d0c39382170f92 0xe4422180d901ca 0x197447884330872) (w 0x1e7c0bc805d07c2 0x1f1c07c87cf0082 0xc3d9838d07ae 0x214067837a8083)) (q (w 0x192400187b304de 0xe341f086630bba 0x19fc2a7852e8157 0x1e7c34d8aab061e) (w 0x81411280f709ea 0x1f1c21c838309ce 0xe541c9838f071a 0x165402080030f66))) (q (q (w 0x2ac3e78a830f9a 0x24fc47886630c92 0xe341f0865d0d62 0x1e2413282f28157) (w 0x1f1c206863d11be 0x268c05587d50892 0x5f437483ef028a 0x52402e870902a2)) (q (w 0x1ecc1c6814f0db2 0x3cc31e40ab8006 0x10bc4d140cf81ea 0x1c241c680ab07de) (w 0x5f437481510db2 0x2ae3e480cf0292 0x198c024805d1725 0x1ecc1c6882504ce)))) (q (q (q (w 0x33e36987890006 0x134c5a782cf0b09 0x3de06787cf1406 0x134c4d880b10561) (w 0x29b429d40f98082 0xcbc07c87cf104a 0x1f4c1c680f70f3e 0x2ac39381710ad2)) (q (w 0x1043e480030f66 0x2d5436287d481ef 0x1ecc0b880cf0f9e 0x15343e740cf8006) (w 0x18fc475882507b6 0x13ec067879f0d96 0x7dc2b487d305da 0x3dc16982d905b6))) (q (q (w 0x1c9c0b88041071a 0x1f2400187b30156 0x59413383268157 0xc3d980ab0e86) (w 0x321c5b140cf8f92 0xe0c1e184e903b6 0x1f4c458893f0f9e 0x15a4331865d019e)) (q (w 0x1f3421083a300de 0x2ac3a18041071a 0x139c31985148157 0x1974475893f0d46) (w 0xf0c3e7882507da 0xe3c1c685690fa6 0x132428581e50f92 0x1e24020842110f2))))))) (q (q (q (q (q (q (w 0x14e2055c7cd0156 0x1ba43e783fd060e 0x12412b826504ce 0xc05580410f66) (w 0x33e1c683e10cc6 0x1943a188630dd1 0x2ac067805d00de 0x5b42e486e8819f)) (q (w 0x1ecc24e84b70e4e 0x3de05581510006 0x1e2406780410a72 0x10207cc6d3019f) (w 0x224374414b8a72 0x295c12b826f04a6 0xf8c0a882d705b6 0xd9c3e7849b093a))) (q (q (w 0x108443c83c30992 0x2ac02080030f66 0x226067850b03ca 0x1a6432480f70a75) (w 0x10841e187cf1302 0x1ecc1c7838d0f9a 0x33c0f280410006 0x2243ea83310083)) (q (w 0x1e7c0a580030f66 0x12dc30a8b0a8113 0x1c9c1e580db04ae 0xd040058b890f9e) (w 0x293419e87c709a6 0x2d3c3e680410c7a 0x8443a1860b0faa 0x142c07c847b116e)))) (q (q (q (w 0x2ac00187b303ca 0x106044814b019e 0x22603480ed0279 0x2ae02080c301b9) (w 0x126a067c42104f5 0x9c30e40db88d6 0x3b60c8870e81bb 0x3de10682f11289)) (q (w 0x18d407cc66b0635 0x87c07b8329062a 0x83417887c508be 0x3de21880270862) (w 0x13a449e80f90d2d 0x3de218821f01ee 0x3e607f80fb11b5 0x1eaa0a5c8370279))) (q (q (w 0x10141b2416d86d2 0x5e60e2835882e3 0x1d020bec17d1081 0xd6438386e702b6) (w 0x240c88b3a82b7 0x71437c40f381e6 0xa5c0ff80d283ef 0x4f20c9c0b90326)) (q (w 0x1d3c2d58ccb110e 0xf244dc41ff902a 0x1dd40ff81250576 0x17dc36785ef1996) (w 0x1cc440a897503de 0x4f4414863f07ea 0x7fc114836d0e9e 0x4f4414863f07ea))))) (q (q (q (q (w 0x32a092c74f06da 0x7bc05141ff916a 0x19242e7837906ee 0x39414d84a68147) (w 0x5b445a867d0d86 0x107403d849306d2 0x53c3f6873110aa 0x220c36c81510306)) (q (w 0x1f7c00480330292 0x1b02019c0af081a 0x5ac248416d83ca 0xb6c0c6416b90aa) (w 0x6360a88b2c8307 0x5b410bc1e504c1 0x1fb210fc30b01e6 0x8a639887df078a))) (q (q (w 0x2405781191675 0x5a4072830b0d86 0x1c5439880030f7e 0x1034019821f0fbe) (w 0x8bc0c588fa845f 0x5a41da866b0452 0x1c5400187bf0d86 0x1cc4072830b0066)) (q (w 0x5a620687df043e 0xca4665858b0505 0x5a43d581050012 0x186c1d98cf0843f) (w 0x5ac1448499166a 0x191c41e88890496 0x215410f83770c7e 0x248449382590322)))) (q (q (q (w 0x84404382db03b6 0x54402e8003168e 0x1b4c465814f0196 0x1c5420687df0ff2) (w 0x5a43d581050066 0x53a019c0410fda 0x2436988cb06ea 0xcc0b487ab020a)) (q (w 0x1bcc25f80ca8067 0xcc3a781c50232 0xdbc19880030f7e 0x1efc3d580330e9e) (w 0x24820b4c40d0006 0x1ac0cb893700c2 0x8445a381db05b6 0xcc0b483690196))) (q (q (w 0xbba0b4c0030f7e 0x52a0b5c00901f6 0x1d3c065893700c2 0x1efc16d858300c3) (w 0xcc3a7836f0006 0x185400b4211881a 0x17042ec820b0b72 0xb842fd832d0a96)) (q (w 0x18462d84bf0572 0x84456880cb126e 0x1f7c3fc87750136 0xdbc3d580030f7e) (w 0x1c5420680330e9e 0x5ac23a80410de6 0x1c040e28169102a 0x1860b4881508ea)))))) (q (q (q (q (q (w 0x57438a84b106ad 0x1efc019874f00c2 0xe2406540618006 0x1efc2d5840d06d2) (w 0x32a04dc0330006 0x4942ad81698232 0xcc2d5874f199a 0x113400187bf1996)) (q (w 0x1cc420687df102a 0x4942548168824b 0x3334398809b0f56 0xcc2d5840d0e9e) (w 0x1efc0308ccb102a 0x36c04dc3670006 0xf8c4ff40db8812 0x36c379809b0936))) (q (q (w 0x333400187bf0b56 0x1034019874f00c2 0x4ec04480aa80c3 0x36e15681fe8137) (w 0x170a092c0410411 0x1042e2416b8082 0x82e02084588413 0x2302108c0410ca9)) (q (w 0x10432b421f8082 0x8be02086048453 0x16f2141c0410b71 0x10454d42898082) (w 0xa602080288537 0x19a177c04118b9 0x10432640678082 0xbce02084f285e3)))) (q (q (q (w 0xc217fc04108a1 0x10424c40318082 0x88e0208222860b 0x15c2187c041068d) (w 0x104265431b8082 0x51e0208146864f 0x1aaa020c0410181 0x10ec3a740c181f2)) (q (w 0x1efc0958d4902ca 0xaac46740f98fda 0x4e42cc412b84f6 0x5660ac8284868f) (w 0x1a0a076c00301d9 0x7c424e42858a0e 0xd5e09c854a83e3 0x1d3437884bf0f79))) (q (q (w 0x1b7c132812286b3 0x1c72091c0cb0e82 0x963a08755004a 0x1e0a1afc3d70a45) (w 0x16943c1436785ee 0xdb61c38351069a 0xbd43c18231070d 0x1c6c060836d05d6)) (q (w 0x1f1409c815d000e 0x130428b40078006 0x1ec42c387b10aa2 0x8c615588b48183) (w 0x30c0a580670c9d 0xbe45b1871b07ee 0xb6c0608a3f0ada 0xb4c00187c50f02))))) (q (q (q (q (w 0x8f411b836b01b2 0xaac13d81d306a2 0xca418580cb0006 0xb3434f851680cf) (w 0xaac2c981e30f06 0x304164836683a7 0x19e185806703a6 0x11fa060c2ab05a5)) (q (w 0xb6c2a881db00de 0x19c2c782050182 0x1f14155827b0196 0x2292033c2310006) (w 0x1d541738109020a 0x302033c0670183 0x1a32003c067000e 0x1c6a033c4d10422))) (q (q (w 0x4dc0ae835d0962 0x1d5400380030f8a 0x794140848c8183 0x41406080ca820b) (w 0x8ca060c00707fa 0x30437c84db02c2 0x1f9400187c5101e 0x1e3aa80071a32)) (q (w 0x1ef2060cc950195 0xa0c2e0410592a6 0x1e740b2873e82c3 0x1d540b287c483a7) (w 0x112444a885a82cb 0xae41d380d48423 0x19cc1bc837b173a 0x199456840d58c7e)))) (q (q (q (w 0x22fc02e814a8463 0x95c16b84cf05b6 0xc0204ec1e5013a 0x6fc1a1427b851a) (w 0x111c18280410c76 0x124a0dfc0c50892 0xddc13581bf11de 0x216c09f80cd06f6)) (q (w 0x20b432485ff0112 0x2261f6872107da 0x1ab459482f30a25 0x20cc1a141bf8cc6) (w 0xde41bd82dd019a 0x6fe0df86490bfe 0x3a428a85f50275 0x704055820909a2))) (q (q (w 0x18ec34581bf037a 0x112c2238305045e 0xfb421684290892 0x3a6044806d00d2) (w 0x29605a80a50bf1 0xbca05ac0c302d5 0x124c4e38429085a 0xc433e86ad173a)) (q (w 0x4ee1f6806f04ce 0x6f6241819907bd 0x6fe3da80ef0f39 0x54a104c2890bc9) (w 0x2cb4303426b8ad2 0x2c844ac876a8557 0x1272166c30b1196 0xee425a42e7804e)))))))) (q (q (q (q (q (q (w 0xbce1f8865085d7 0x94437381670e49 0x74e0e987a282cf 0x56e0a181c502b5) (w 0x94c12a81fb099d 0x15a429b815284a3 0x94e00180c907ae 0xffa0b2c1650fe5)) (q (w 0x16a12ac25308c2 0x9540018143030a 0x5440a4418584a6 0x25340c2c185057e) (w 0x95607b87bc84a7 0x94e0a882530291 0x94c17ac0710299 0x94e001815102de))) (q (q (w 0x634301430182fa 0xc040a885670006 0x106c1b2418d84a6 0x59e0b3802a84a7) (w 0x94e0a882530939 0x25320b3c00302cd 0x59c52581490076 0x1274239825282cf)) (q (w 0x5440b3825382a2 0xb0a0b3c18d030a 0x12840a8846b0812 0x5440a642c382a2) (w 0x99c3188c1e829b 0x7240e388a50d42 0x10243b0875d0396 0x53402e80750196)))) (q (q (q (w 0xf8c001846b03be 0x59c0c686a907fa 0x1d40a882f480eb 0x7142ed807582ce) (w 0xa5c0c9801e829b 0x534129805a803f 0x10ca02dc00300ea 0x197447884ff0806)) (q (w 0x16543308b290762 0x61448681d307c6 0x536001807500b6 0x59e14b80af053d) (w 0x6361b183610015 0xec432e88f109aa 0x20c02686611652 0x29440a6816502ce))) (q (q (w 0x218415b83e302a2 0x16c0648185121a 0x3220a6c00300ea 0x2bc674415b82b6) (w 0x59e05c840906ca 0x1b6c04b88b500fd 0x2bc058812d0592 0x240a6815101a6)) (q (w 0x16403a80030172 0x59c204840106ca 0x7c430416782a2 0x1d4001815102ce) (w 0x7e03a80030b96 0x100413585490911 0x16c15b8185004e 0x34a0b3c00300ea))))) (q (q (q (q (w 0x7411b800b0592 0x45408d8093012e 0x6140a68151025e 0xadc00f8083009a) (w 0xc03a805b10c2 0x7ec06b40d382ce 0x25a06bc01d0132 0x2c36d823d0b4e)) (q (w 0x5441b280d7031a 0x7c041804d029a 0x2f405d816710c2 0xc02d82b701a6) (w 0x8ec02140d780ea 0x25c00e800b06ca 0x35c298811b0126 0x59c06980bb017a))) (q (q (w 0xadc4308083009a 0x614001815100b6 0x56c00f814d00ea 0x20a00fc00300ea) (w 0xd92021c003081e 0x9c20b80bd07b2 0xadc021804d07ae 0xc43080c9003e)) (q (w 0x1b3c13887b680b7 0x2cac585865d04ce 0x3e4280805b07c6 0xe140658661121a) (w 0x5941a8832900ba 0x11c013853106aa 0x10c02680ff07ae 0xc15b801f10c2)))) (q (q (q (w 0xfec1468098808f 0x2f4005801d008e 0x14c420b8351069a 0xf5c0648151004e) (w 0x10c026801f01fe 0x11e0018861056e 0x16e05d834d0259 0xd5420185bb02c9)) (q (w 0x224c298806f0652 0xf8c07c80270762 0xe40498257051a 0xf4065800b003a) (w 0x243410282190436 0x13402d866107ae 0xadc02180ff10c2 0x54400f80030192))) (q (q (w 0x741dd80928073 0xd44013813280eb 0x11c01f80750016 0x3fc026805b0072) (w 0x7c0a883d70086 0xc43082b70192 0x2f402784108073 0x20c07f8219025a)) (q (w 0x73402b83510732 0xadc064801f02a2 0xe601c800310c2 0x16c0058a5110c1) (w 0xc06482b701fe 0x10e01c8151003e 0x16c006801d01a1 0x10c04180fb0172)))))) (q (q (q (q (q (w 0xadc064801f02a2 0x3601c800310c2 0x20c00ec40906c9 0x2184006804d00b2) (w 0x176a006c003056e 0x36006815100d6 0x340a882c1003d 0x5cc5258c1c8073)) (q (w 0x1ec0e581c70392 0x232c3b086d3001e 0xc0a8801f001a 0x3c161800c801f) (w 0x5640a4400f8072 0xc0a8816f059a 0xe6007801f001a 0x4a415581770e21))) (q (q (w 0x3c01c843b0552 0x544001801f001a 0x3e27e8426801b 0x32a00fc1ef0159) (w 0x44413f4039842a 0x11e19683788087 0x1f5a02cc16b0c21 0x189c561405b9076)) (q (w 0x20e20686a080eb 0x24e395832f0231 0x794118825115a1 0x1740bf81b2812f) (w 0x264661880c8133 0x2b6077809983ca 0x1ebc0778bdd1019 0x32c64e85f711e2)))) (q (q (q (w 0x54c3d780ad0173 0x2b609c85690fc6 0x236a05ec45f18f9 0x1b941408b890d82) (w 0x34640f287a9054e 0x346283805b01de 0x1b94333805d02fd 0x79422481630f52)) (q (w 0xd7a069c7a30f62 0x35e16d813909de 0x2b4406b805d012d 0x2f406880d300f2) (w 0x2f605685070486 0x1ea2068c0ad0c59 0x3bc68c844903c2 0x1ea2069c06f00b6))) (q (q (w 0xd6a06bc7a31336 0x1fac3de880d1a02 0x23c409b80d7047e 0x344069813d0bee) (w 0x4e405e80cb00de 0x6e205ec00d015a 0x8c415683bf1712 0x3460f28507116a)) (q (w 0x24c400a82f10629 0x20a441e862f1962 0x87c4238a9f0c7e 0x964051867d1356) (w 0x1f74106893304be 0x114c06880cb00de 0x1f941988685089e 0x1e843ec87650c5a))))) (w 0x1f5c48687b50fc6 0x28e09c80ad017a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,193),(2,4427691501835755520039),(3,76171218979794939540373618),(5,98967590600843),(6,33),(7,554663029886622877284894507034),(8,123707944271896),(9,11143157505202449629224),(11,82209907429036953385967623),(14,1671315),(15,1360118426701742121),(16,62870636630565721639862412),(18,6490995052982603582574829605486622),(19,14832844914),(20,2312459633631955943478551856406562),(21,15100739608),(22,12323911287395169468492),(24,8782530966035846037480816169443342),(25,131952066846832),(28,102815948431406),(32,16617317561419300461217300369379508230),(33,1139531114798710923),(35,11806208973588706730016),(36,15975173128199684227086),(39,986391134141218973),(40,1135039062525976672),(41,14508844018487257410519054),(42,72845898136035275971076235),(44,1328580582980009990),(45,8265123232001669980187),(47,24294154275),(48,131956496031856),(51,36271648855100501573304360),(53,15100805277),(58,1117024664956977327),(60,524334),(62,60486364449180741304786930597185806368),(64,1116995523670302840),(65,131956093304944),(67,12550660160),(68,18777373921610175839381872286089027598),(69,12349513875),(70,1121516163781517369),(71,1585388572453380128),(72,415996215951847647250538913841),(73,554650033860275035480896307226),(75,15973343374),(76,614091103723081305541295988762),(77,1012721393689004072250210730009),(78,54408192818226077108527130),(80,5111781306086415294320222111416352),(81,74962293155676713020506143),(82,86742383137415733195227155),(83,66196547657538609962229900),(84,14508844018487257410486286),(85,15089589791725851959306),(89,9335178524913632362650),(90,122404993754203550075928582),(92,614074480956168116244536623135),(96,11585338963452659982386),(100,1008911880251703329),(101,1425454),(103,16846184635),(106,68457675951881792415218874084294410272),(109,9865936942),(110,139104932806770),(113,508924352159498257),(116,1338198536159003224004984818300341417937199129),(118,87421711687744),(121,95668183212179),(123,475416127398890580097058168879),(126,1139540462862303419),(129,24763826190),(130,864793387331870763),(131,986393882181984320),(134,914336287271542848),(135,1139531114798760083),(139,6125535305539773151177804836323362),(140,6456653192763430666266),(143,16711565481),(144,91280983714334314741415950),(145,747773819030683696865655111694),(146,264949393471234821048244518918),(148,1008911879848984609),(149,1532018),(152,9261130278809323151424),(155,623987673119901088177629552672),(157,1382800027553046324251214861369226907112169497),(160,623987671570221448752001409071),(161,864778000343957537),(162,3579082722149448949774),(163,14315123814493904920648),(165,19647110820264355939172366),(170,10201333784),(171,1013396787845799966),(175,76170370118778489259122704),(176,247603725516224686323537100806),(180,2398346977998564229146),(181,1823976541990764550),(182,11745255538),(183,1008911880117420065),(184,1794252),(186,8855301932278463569979),(188,8301746488232286625825),(190,10671595665),(193,55918980662457585532928014),(195,15100747921),(196,91280983642259673844105254),(200,87421711704209),(202,1957934),(204,1080983763846643793),(205,986376289995858059),(206,136905372598445),(207,842260551761551505),(208,21542600718),(210,34156102444244243623182365),(216,981871590654828571),(218,11208376458),(219,11476811914),(220,12013682826),(221,15234908298),(222,1504334231567605774),(223,8043645209524696244251),(225,13355929156955920621615),(226,15100780689),(232,66496713050082214595928203),(233,8265006138415519318049),(234,1135012671697158205),(235,871585958248666644077842006032),(236,23757471843),(238,161630893957126),(239,139103321710737),(240,58830046846990),(244,11142315338119512449041),(248,132506251952285),(251,1135030811692597264),(252,11208425609),(254,76171514199743421360849076),(255,1458222),(256,9150666055327558344870),(257,1139547611097563361),(259,8043645194137707954209),(260,1254486696048898162694),(261,307039356319764441765379637276),(264,309514329630138465305336471566),(265,10994736881380184383498),(267,12483682419),(270,95669055742090),(273,124836680528061379620634655),(275,282282671080314553641247957006),(276,1837523629186318408),(277,168798831366707087146093347214982329401372),(278,1360122824748253201),(279,1769969634775760968),(280,1482927),(281,68006025366399825278615566),(287,34458333872108710161285151),(288,71333560175304735051579531),(290,11142342363015744405542),(296,8781483443984602022030),(298,58034195239113587360751663),(301,1360019),(304,12483608691),(309,9150593972440189001761),(310,123616834470152191827386402),(313,10994750418568285085706),(315,13356005721448725102683),(317,132505111175313),(318,708169410360627974135089586208),(319,1139513521337483403),(321,1751918947952836614),(322,1135044011469701291),(323,91284746278112118821732358),(324,1769933346462318598),(325,19647258394225192691089440),(327,1139513521337524363),(329,183623810932767),(330,1080969475564880016),(332,16980492402),(333,15089702383366206349318),(336,1121528812326420594),(337,539789007449265794708884676622),(338,139104932864114),(340,1008911879848075288),(342,12013690994),(343,34155991687204313848209440),(344,837768498751094899),(349,114859759342597481028821024),(350,139104932995285),(351,14698143899),(354,101165808476298),(355,111225787599529899735916561),(357,138555177181299),(362,37782916774041237999403034),(369,1657386792527601681),(371,123709689167986),(372,911220587444230069240163860512),(373,9224358437883649147019),(375,14942425704640249831496),(376,14351832620417824284678),(377,279806791001743793642212040718),(381,139105067204698),(382,1080950778497736734),(383,15052993577442286829597),(385,27808651491859996669722653),(386,15052993577442018426905),(387,136905372598448),(390,34154552733070276901994527),(391,1837530777085706321),(392,12987070839973862924320),(397,123323420671525002857349152),(398,9335178538109181067445),(400,9224218816401005461676),(401,76171182054767302957826112),(403,1072086299564918101250582765585),(410,37782510941167465194053646),(411,36574175444396339576037408),(412,15100780697),(414,16711590054),(418,5111761499046008215265495122182176),(419,981886983817388059),(420,9335133469124001595504),(421,15101198493),(427,594269252609198019654694723610),(428,475416732968600511191019946010),(434,1736908),(436,131953946124400),(439,8855419042361449373723),(441,393711479088577902801888477198),(446,111225787599529898595065903),(447,1507475),(448,9298023790046486437952),(453,34156139337718097458356256),(459,1139534414742790297),(462,16980353243),(463,132506252378321),(464,9335178538109181329612),(465,183623408279583),(466,7464223873909382364845528995692578),(468,279801350429790208583092281358),(469,12550840473),(474,15790705694060463783962),(475,100954604177821756203958286),(480,139103321940141),(481,136905372745894),(486,11585361481450796834863),(488,136905372573872),(490,1269898),(491,1794162),(505,14832853149),(509,132505379938449),(512,16980353181),(513,9298167939323516395550),(515,1745010),(517,16846119026),(519,1204338),(521,333292213096407062),(524,1139547609687883890),(526,131956428898385),(527,9335169526510470668403),(528,1859699),(529,465519862336850895076083253388),(530,32342123342418310018056206),(533,76170591758953643703533615),(539,134705409581170),(542,1121520016501768337),(546,138003944464498),(554,123705729630353),(557,15101305051),(558,9224385467181216030859),(561,76473782584190413385146572),(562,12349341855),(563,990912328303599755),(564,98968060395688),(565,123709286916241),(566,41875550200192757538778503187186057232),(567,139104933027954),(568,97318390079534),(572,102816351092904),(574,183626025279502),(576,16712007833),(579,1139513521740136595),(580,1135044010866090099),(581,120409074024595),(583,109417084915087868489850910),(587,104581233963579429846736925),(591,1139534411521564817),(593,1135045109437907059),(594,136905641074802),(599,4612194984015663161404),(601,98967590625448),(602,1126020316923142298),(603,15101304989),(605,136905238184103),(609,11677196303),(611,34155733468816078933450784),(614,8265123215508995792923),(616,1621361843598065704),(620,1121528814340014249),(624,1080943082922696719),(625,14698274930),(626,1008859097048932395),(631,309512515282083774287235506190),(632,4462655056206179551408873255616652),(637,98967590600871),(638,1008893184392421391),(641,1135044010866016371),(642,911196411547415071453704880175),(644,9335178533709255508125),(646,86446239720617418101612558),(647,75264634791069379107094560),(652,132503030833198),(653,1450153),(654,1121528810447405224),(655,34154552733070276633559054),(658,8296297847301297351307029624668192),(659,16979976306),(660,86871284777103),(665,138553095848011),(666,1139547610761887858),(667,16711631001),(669,1441214007528095776),(670,2292179709580933125888004757651487),(671,4868332949770112694515265010221088),(672,594278926746373015235132129306),(680,12550717554),(681,76473782579684614801621107),(682,128105655402662),(683,109415830293296476361973790),(685,1080950779504091151),(686,309517351944619946234595237917),(689,626472622134502461034737270899),(690,13577312604388730609711),(693,1080969470195408960),(695,1080966171660525626),(697,136905372639346),(698,9150296712868308394014),(701,102265722650739),(703,539789612650045368271395602446),(704,1008911880117485601),(724,1072128616654514500039738646542),(726,13577312604387119996975),(727,87421711769746),(730,37783211921946417352228890),(735,279805884528870633537433624608),(739,15089887040847405711394),(740,136904298463377),(742,614074480956168116796440150042),(743,3547451),(744,136352327688256),(745,9298276029017134923869),(746,3318029),(751,76171550773456201677545533),(752,3318037),(753,15973703794),(755,3318039),(756,14206428078128464511811598),(758,3318043),(759,3416349),(760,2810231486030599995779489387459335799288602638),(761,12322934006825852723217),(766,3514655),(767,3547423),(768,14647165183078376472610),(772,26307657842),(773,15973703867),(774,3186983),(777,3350823),(778,131956160462929),(779,183629113409616),(784,3481903),(786,34155991687194967395319822),(788,136905372336242),(790,16980516978),(791,3383611),(792,309519165923712734181814820878),(795,5111761489372904341688461329555488),(796,990912328102273181),(801,123705729720467),(804,3547457),(805,136350045986846),(808,32342123342433154566053902),(809,27381399666),(812,3219787),(813,1139547610761625714),(821,3514715),(823,16175030386),(824,86871217618974),(828,34156139337732941200875552),(829,3219811),(832,4612194984013112664081),(834,37783396411922745173442592),(835,309519165923789298674753200160),(840,3383659),(841,12550791315),(842,183623810801681),(848,131951194357872),(850,11806479192865622130720),(853,102815746965618),(855,3383667),(857,136349240868984),(859,86446239360276122604666911),(860,9799024746),(861,138554908246131),(862,136905372377202),(863,1466506),(865,8855301948774091194429),(867,8855450585153309638771),(869,11806208973589243494429),(871,3416445),(872,114852565031343941682167851),(873,12550791327),(874,96217939026059),(876,87421711761561),(880,32342123342433154566053905),(881,1085495067303846033),(887,13577925096685221388336),(890,227054520098833),(893,1878069771875745852),(895,1445724207648178236),(897,9150566931048664883227),(912,28991684622),(926,9335178533706638016542),(940,3948013091777675517966),(944,105562915291200),(949,123155101335648),(955,34156139261156903793066016),(966,95668250337426),(1043,87971601711151),(1044,3383583),(1046,3579078221848289452046),(1054,3383599),(1055,12986944725439260139551),(1057,11409670190),(1064,1135030266030686301),(1065,11806425149669892284448),(1066,8855419025868775497821),(1067,2482463),(1069,10551947470165694996494),(1070,11142315338119512449038),(1081,19647258443765338347929626),(1083,8154325639884241059904),(1084,15571108015),(1085,16980492507),(1086,19647258394216945615552526),(1087,37782879758955350080094225),(1089,123705729695897),(1092,3514721),(1094,309514329630138468605683433504),(1097,2951812344557387202574),(1100,3383643),(1101,32341164021669329054728209),(1103,3416379),(1106,138548264124540),(1112,3547439),(1113,1958072),(1114,1458351),(1115,2048175),(1116,11806425149670160719904),(1118,1932159145617358880),(1123,16980492475),(1132,3579082722150455705617),(1133,1196170),(1139,19647258394225192422604814),(1140,120407261962387),(1141,3383631),(1143,23690084366),(1145,1135044010932404336),(1148,19260899342),(1149,10738720915),(1152,37783211921949165929889821),(1155,19647110820264355939139598),(1156,74957828291418468139728920),(1159,8781492448984833335435),(1160,1771099121151472033814),(1161,1116971880478531599),(1164,3481969),(1166,94905289007684416478355482),(1167,11806208971939372072977),(1168,19647110820272602746191886),(1169,37783211921949166198521888),(1170,11843593371688433352735),(1171,1080969473349263407),(1176,11142315338119445266446),(1177,19647258394225192691040270),(1178,1008926723725811808),(1181,1116994973847191595),(1183,3416427),(1184,1080943079768596527),(1188,16711614569),(1191,1359923),(1192,1116998273120706712),(1210,11806479192865420607517),(1211,2951812335760220307470),(1214,2048046),(1219,16175087785),(1223,29319698112917294823981070),(1232,72845455256526777952116878),(1237,1585333595798052896),(1238,1130540411238703316),(1239,87421711687819),(1240,16712007861),(1241,1548469),(1242,616566981956874076480680198176),(1249,1008926170479853643),(1250,16712081577),(1251,13577312604388260847663),(1259,16712106225),(1263,8043618171438351753274),(1269,4169401058203879604255),(1279,360305564456271889),(1281,2048241),(1285,157786093346842),(1287,123617277192009961460531234),(1291,309519165813032273038830600224),(1300,2951812335760220307473),(1302,4169297444625050714129),(1316,2039961),(1318,2039977),(1322,13577366650333239771216),(1323,34155991687204313848217632),(1329,544757697290793403921059741836),(1341,16980582581),(1343,11806479192865622065184),(1345,16980517083),(1346,139104932921525),(1353,3579082731498519134234),(1358,11806479192865420779552),(1360,117269494144196338226946082),(1366,122105197422654854925770786),(1369,37782510941170765541007377),(1382,1657454962584191024),(1384,1507503),(1386,11806208973588706598929),(1387,131956496138384),(1392,11031603344631304355874),(1397,1139531115805270173),(1400,86871082655759),(1401,1657386792259026961),(1405,864777994169081871),(1410,136351925035066),(1412,810742502202261534),(1413,37783101309053013345042446),(1416,1085464278964977830),(1421,91270136619150),(1428,183625623232592),(1429,1504261105521393678),(1434,50583642390542),(1435,87420973490319),(1449,8892141388779454971934),(1450,16980517051),(1451,123159598211216),(1452,1585329197751697440),(1453,1071958978312134825),(1454,8892141388778314014750),(1456,9335174030106943537182),(1458,9335174027362191507637),(1462,14020088509750865256508),(1464,1139544861982433437),(1468,1135009369000632363),(1470,1080987620392738960),(1476,1071953480082833547),(1486,1585329197751664672),(1494,8781717634463827353766),(1496,1139531666702287002),(1505,788217906391654539),(1509,1621361843598065703),(1514,123706803478673),(1517,1116991675178483832),(1529,842272647530389658),(1533,708174246064032542235635736590),(1557,166029410197518),(1560,1008905284121591904),(1563,136354475171936),(1566,136354072518746),(1567,136355548913776),(1571,225322920576877649162462814222),(1600,106390084321065885076029457),(1611,1657386792259428400),(1614,10551947470166701637663),(1615,12349464745),(1618,136905372442797),(1623,16712081592),(1624,1288055334098952214),(1631,2398346971401226027025),(1632,864770297587687439),(1635,9298140877039728304144),(1636,123160135082128),(1642,37782879876034095910985742),(1647,1359929),(1650,792357796324418850233786949664),(1659,1445717609303212064),(1663,1080962878159519856),(1664,1135026959979126877),(1666,1139547611097333965),(1667,3948040130967558660110),(1672,10551803340134145040398),(1676,9298140900131283918875),(1677,1116994970222714923),(1686,1080966172666880043),(1687,5111761487559441564054505501360142),(1691,837756396002205711),(1705,981883686357368922),(1715,9298275991627162722397),(1717,9298239962829606887517),(1740,136349106462736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2525002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a405c85690131 0x2660068b0501de 0x2b619c82310611 0x1c8a05cc50716b6) (w 0x2b4416d80b90aba 0xe8a05cc7a90f3a 0x34619380bd8cc6 0x335439181c50dca)) (q (w 0x1ec405c80cb00de 0x1e743d483b10c5a 0x28c04c87a50eb6 0x34e19881188173) (w 0x3bc09c8079000e 0xaa003c62d0486 0x13bc1ac82e5030e 0x203431681370662))) (q (q (w 0x32c037823f0f7a 0x4e405c80ef000e 0x1e00680a30132 0x81c0ae83390e15) (w 0x462015c7b50272 0x2d6c0568099868e 0xcc4015850715a2 0x1f8c2b4862d0fca)) (q (w 0x1c3da87a10146 0x32fc0e286ea815b 0x32c037820d0546 0x18b43f28331015a) (w 0x1f7401587b50f42 0x1c05187e30ad2 0xae07780d2800f 0x2e24588816d036d)))) (q (q (q (w 0x28e140850703ca 0x1d2056c02b0195 0x89406a40b98842 0x24643108515048e) (w 0x1df41f682670a7a 0x15a461f85fb1052 0x2e4065806f193a 0xfb413386508173)) (q (w 0x1bc2b48c3f101a 0x30dc05c850b0196 0x2e60038b05187a 0x1bda069c197093d) (w 0x32a06bc0ef01c6 0x18fc4148c9d0132 0x71439a832f0a76 0x2c142b4881301ae))) (q (q (w 0x3461e80b9000e 0x149c40a40998ba2 0x202411f80cb0056 0x26400387ab0fbe) (w 0x80422288b68173 0x7942858ad1116a 0xcdc071c0cb01af 0x1ebc3d183ed01f3)) (q (w 0xfb406a851481ff 0x456285809681ab 0x4b6065811b80ba 0x3bc1d8823f12ee) (w 0x4ce04b80ca825f 0x1fc41f6812f1019 0x16cc11d8b88826f 0xab421b84690372))))) (q (q (q (q (w 0x203c194820116b6 0x4645688231116a 0x32c28581e50056 0x3bc1f68337025e) (w 0xab403981b8829b 0x32c28588b5012e 0x5343f58541047e 0x4dc01380ef0272)) (q (w 0x66407c409781fe 0x1c04b87e30fae 0x2f204bc0b90132 0x32c69b82670062) (w 0x1d6c3d483b101ae 0x1c05c81390f4a 0x7dc0ea40bd8132 0x149c299853b145a))) (q (q (w 0x26404b80b90056 0x1cba07cc0bd01de 0x2de41f18713072e 0x311c17482e5065e) (w 0x214c45c880d14fe 0x32c11f826700de 0x20a448c863f01f2 0x26404b80b90bf6)) (q (w 0x4b442d40f9817a 0x2f605e80f9193a 0x1f9457980d30dd5 0x1ab419883470aee) (w 0xc44998053061a 0x32c133806f041a 0x1e843f187dd01ae 0x2e405e87650fb2)))) (q (q (q (w 0x1e04c8097000e 0xc5402e81151275 0x12ac2568510812f 0x1e411f87bc8173) (w 0x1c04c879d0f6a 0x26605d81d0800f 0x124a003c00d000d 0xc6a05dc3e508a6)) (q (w 0xb742e380bd860a 0x29c1fd40d38176 0x15e0c780571342 0xb740ee8aad11cd) (w 0x10418d40a785c2 0x1a9432388890176 0xa240b5860f014e 0x29e19880c50156))) (q (q (w 0x35206bc0d31211 0x103435940d58d46 0x3fe03a80ca81f3 0x11e31f804701a9) (w 0x14ac08c893b0b69 0x206c39a80a101be 0x754050c1390ad2 0x110c0038b05073a)) (q (w 0x2034037893081ab 0x1c1f980d4825b 0x1a06ac13904d6 0x1c20f8365080a) (w 0x2846b387f0826f 0x2c1409b81d50ad2 0x4de20f81708143 0x261c14080730041)))))) (q (q (q (q (q (w 0xbac0b84021809a 0x54104404d8202 0x1a940968cb101a6 0x39c32488b10bfe) (w 0x13a42cf82d50dae 0x95c12f82590a42 0x32c49d806f1266 0x366435980230042)) (q (w 0x124c1f183ef081a 0xcc43be88010a0e 0x108409b85691036 0x14ac56880c08043) (w 0x1b3c352859d05b6 0x19f433a86490b9e 0x206c198880d0042 0x3e2010c1370ad2))) (q (q (w 0x34c3524073809a 0x4fa060c63f0ce6 0x19f407385ff014e 0x1c64182883f131e) (w 0x171c17783e90132 0x15400582b3155a 0x101421f836507f6 0x1cc07c80230202)) (q (w 0x24cc6cc825f04b2 0x32c49d806f197e 0xcc40108453042e 0x20043be87f11036) (w 0x10844c381370ad2 0x1c06a80a1160a 0x18bc04b8d108043 0xcbc29d863f1052)))) (q (q (q (w 0x1d202ac7af01be 0x20f412340738a16 0x24ec0378267008e 0x1df43d787f11026) (w 0x108403985690196 0xf5c2e8800d0042 0x99c0184021800e 0x32a03ac0cb00de)) (q (w 0x138c06540978146 0x6b412287748133 0x65c2f887348143 0x24ec0378cbf1b32) (w 0x206c19882170196 0x4e422d8137093a 0x154a051c5690f5e 0x206c20284e90b12))) (q (q (w 0xcb4198832b074a 0x12dc01889330d5a 0x1cd40378267061a 0x1cc02a80cb1276) (w 0x1df43d780a31026 0x1c21085691002 0x1c1eb85d10042 0x112c1814007801a)) (q (w 0x15637f83768043 0x28e06c8bb1037d 0x16c205ac0c50169 0x1f143da88770b12) (w 0x3e637d85f681ab 0xd92096c4491415 0x215c2864137857a 0x6a45788a630492))))) (q (q (q (q (w 0x329413a84810196 0x95c0fa8b6509f6 0x341427b83cf07a6 0x4e409b839b07a2) (w 0x1c1e181db09a6 0x53625185b6826f 0x4de2108507026e 0x67413d8a850a39)) (q (w 0xaf41fd415389a6 0xcc4473415382a6 0x4dc0a9814c82b3 0xa8209bc0070a0e) (w 0x1c0a6c50709b2 0x222434a81d682b7 0xdec31f864711d6 0x32bc16d862904ae))) (q (q (w 0x4dc0ad83e30c5a 0x4dc0a6415b800e 0x26d4215415d800e 0xfea0b1c85103aa) (w 0x56c0ae81658ae6 0x98209bc007026e 0x30ac018415b83b6 0x108443c415d9162)) (q (w 0x20242ad875882cf 0x32c1f681390f56 0x4dc0b6c199042e 0x2eb42be8b7082e7) (w 0x794049809d05ae 0x135c61887a30a16 0x180434d807c8127 0xb8416e863f0a22)))) (q (q (q (w 0xc40a588290d5a 0x13f413e826700a6 0x55411080930196 0x4e453d8a491862) (w 0x1da43d184d70992 0xf9c3f6805b0fce 0x4dc00381730fda 0x13f4133814a80fb)) (q (w 0x16c3f681670196 0xb6c09b813902da 0x1f6003807d0b0a 0x1eac38280890455) (w 0x24e03787a50eb6 0x20b404988f91939 0x24e0378a490b2a 0x4ec066820d0151))) (q (q (w 0x8842df82af04ce 0x1f646a9870b0fbe 0x1bc04987a10eca 0x292453d8a4d0b2a) (w 0x17fc4298bfa8127 0x1bc14986630c92 0x24c264858505b6 0x24c02d800e8127)) (q (w 0x3e09c82170196 0x26c136829d0149 0x51c11480410506 0x1b454980e9088e) (w 0x10b4044842900d2 0x4dc03e800e8083 0x130c19a400f800e 0xfb440a87ab0056))))))) (q (q (q (q (q (q (w 0x249429d405b8332 0x1fcc3f683310056 0x1ea2034c7a30fae 0x59c03ec4c914aa) (w 0x19f433b891900ea 0x1ec43d584490926 0x1d63d2875b0f42 0x226108802b0985)) (q (w 0x263a049c7df102a 0x292438d409b8236 0x20143c0809b0082 0x106077856d0056) (w 0x22344148781008d 0x1040658267193a 0x1b409f40418ada 0x1b6075829b0156))) (q (q (w 0x292438583050232 0x32a04dc7d90eca 0x20fc05d809b0526 0x191c41488eb1112) (w 0x1f94198853b0c7e 0x16c03a80930082 0x4dc003800f00d2 0x32c11f8808801f)) (q (w 0x15bc1f688150056 0x9dc3d4402b8332 0x19ec33981d90d22 0x1eac22486090926) (w 0x106003856d0f62 0x1040978089101d 0xe9c52a802c8083 0x113c3048659045e)))) (q (q (q (w 0x222441f84930176 0x191432388eb1232 0x1f7c198853b0c7e 0x1043d087d90fca) (w 0x3742b680690056 0x3e0038137001e 0x275a015c2ed0115 0x2a0c4d8802d8d76)) (q (w 0xf5c003804189a6 0x1a6331829280b7 0x32c69b82670062 0x1e9409c8589116e) (w 0x40c03e40758eb6 0xc4356407d90f2 0x1f4065826706fa 0x32a03ec75b0f4a))) (q (q (w 0x1f469b8089842e 0x1ea421080750f62 0x16c2b787ab0272 0x16e00783d7001e) (w 0x1060038041001d 0x16242db84c504c1 0x5743564075801e 0x99c50b8515100a)) (q (w 0x30c053407d80de 0x9840ed85e90117 0x20c01185370e2a 0x1dd43fc88f31a5a) (w 0x85c065806f000e 0x3c02d804100ea 0x24c1f6807c8127 0x16c26482170196))))) (q (q (q (q (w 0x20a4060409380ea 0x22c12f82591962 0x1c5419880231266 0x1fe469688150106) (w 0x1a2045c06f0eea 0x99c03e84ab02ba 0x1204037808b07da 0x24c21088790196)) (q (w 0x16c007800700ea 0x404175405b8082 0x3c02d83d680d3 0x1d617b8c9e80b7) (w 0x58203ec46f13ad 0xcb407580e7018a 0x14c05482dd05c2 0x1fac106853f1266))) (q (q (w 0x292427e82670e1a 0x4e42c488b70196 0x22e3f687e70ed2 0x2954288826d061d) (w 0x166c26485450a8e 0x1fac210805110f2 0x190436787e70ed2 0xcc429d86451232)) (q (w 0x1c007808b0fe6 0x16c02087ed0f46 0x99c42e87ea8127 0x20f404980cb09fa) (w 0x1fcc198853b0c7e 0x4e402087ed0116 0x16c3d1800f000e 0x1eaa007c00f07ae)))) (q (q (q (w 0x1e8437287b11902 0x1ebc24b881a8083 0x1ee121807a80b7 0x872045c24f0195) (w 0x90c14840938486 0x2760f280ca8137 0x32a03bc0770195 0x90c03f40a5849a)) (q (w 0x29e13c80ca80ff 0x32a060c2430529 0x2e2406540c396a6 0x3765ea80ca819b) (w 0x1e32073c8790195 0x90c24340e98486 0x3be121832081d7 0x122a080c3690195))) (q (q (w 0x90c08741038486 0x46648780ca821f 0x32a08dc2430b99 0x1a4c065412f9786) (w 0x20604080ca826f 0x32a090c2430241 0x1b5406541398da6 0x51e29380ca8277)) (q (w 0x48a079c24301e5 0x94406541238486 0x58611880ca82ab 0x32a0b3c1670195) (w 0x454065407580ea 0x1ce03980ca822b 0x1cfa065c18103e1 0x5b6001879d001e)))))) (q (q (q (q (q (w 0x2820b9c00303a6 0xcfc1d240a1835e 0x23c29a417f89d6 0xe2c32384e91112) (w 0x13a433c408f9172 0xca420c865b0886 0x604250408f811e 0xfc426e83dc830b)) (q (w 0x61e11682e300ca 0x1d3a0c6c26903d1 0x63e3a08747011e 0x1d5437c85331451) (w 0x8ca0c9c7551a32 0x1d043da81bf15f6 0xf0a0ccc0030f7a 0x1baa0d7c1bb036a))) (q (q (w 0x118a0d9c7dd058e 0x108407f41b58736 0x416001810481ff 0x4a43b589af0e55) (w 0x5fe15c817e836f 0x2420ddc6370ed5 0x110402983570076 0x1341dc81a70146)) (q (w 0x2bec20681050ec2 0x16240da8365073a 0x29340018741000e 0x1d0400380791492) (w 0x10943da40538006 0x3e2048c003037e 0x171c09f85470666 0x23bc05d40a38156)))) (q (q (q (w 0x1c1c01180a3060a 0x27ac2068a490376 0x13ac318826304ba 0x2bec04880530f8a) (w 0x1ef42b5800700f2 0x1ee43df87410f6e 0x14e0b680030ebe 0x184c15782e10025)) (q (w 0x10a42168305000a 0x337c26340a384ce 0xe741d083bd0146 0x76c1f683370b12) (w 0x28c59487448147 0x20f447586fd0312 0x1d4c3aa80471492 0x83419b82670d0e))) (q (q (w 0x1d1c3a683ed0112 0x3c39c87490e9e 0x14e001816d00a6 0x28e001800f00f1) (w 0x1d1207cc053028d 0x1d5419884af0132 0x1d0439f805301f2 0x1d3c3a3874d0006)) (q (w 0xf5c04840f98146 0x1edc3de856b15f6 0x3e40298003001e 0x1d540c7875282db) (w 0x1d341f68687066e 0x1cfc3a0874f0e8e 0xc02980f902da 0x17458d857a80a7))))) (q (q (q (q (w 0x346c122824703b6 0x1df41338047107a 0xc2b485d10f5e 0x43207cc0530112) (w 0xe740a78441081a 0x224a083c1070b12 0x1c9407689271982 0x41c3da81a50762)) (q (w 0x15ac3ce87bd020a 0x3b437341078006 0x1f143de83450d02 0xc3ce856b020e) (w 0x236a083c0530112 0xe74220840d007e 0x165c105410d8b12 0xea408e8415078e))) (q (q (w 0x239c24a84930a26 0x76c20e8d2f0356 0x10c4001857b166e 0x132424080b90292) (w 0x124356867d192e 0xafc0a7810d00ba 0x224083826700a6 0x1cba0b6c40d01f2)) (q (w 0xfb45ac8b290896 0x23ac444814f01ea 0x147c31f864700ba 0xbec16982db10a6) (w 0x13144d885b70562 0x15ec46d81db097a 0x53c02e83728313 0x6241f680af031f)))) (q (q (q (w 0x124390418984ce 0x75467b88b8834b 0x63a0d3c00310a2 0x5f446d841d01ea) (w 0x5b40c481a701e6 0x22407c810704ce 0x249c02440f980a6 0x30fa083c05d166e)) (q (w 0x56440a416d81f2 0x17459b810d124e 0xc3df82bf029e 0x2520acc0330f56) (w 0x36401b83b5117a 0x5f40a7817510aa 0x1efc12b8941166e 0x13840d240378066))) (q (q (w 0x19ac21a4095883a 0x5d442a80d9076a 0x25459b817d029e 0x12f424081f9006e) (w 0x76c35081590fbe 0xc3df80890af6 0x3e402980330f56 0x56c473403782da)) (q (w 0x17408687f30662 0x1edc3d18935029e 0x1940d240f98006 0x1fb4133841d0dda) (w 0xcbc2728872821b 0x4320acc72b099a 0x3e4086c15902fa 0x1edc13380530f46)))))))) (q (q (q (q (q (q (q (w 0x22401b87ed0006 0x45403b88da806f 0xdc07cc0db00ef 0x5ec07b411580a6) (w 0xf5c38387b501d2 0x5663de842f081e 0x3b407b83d70f69 0x19f4458818d0dce)) (q (w 0x1f0c3de8159173a 0xaba0acc0030f3a 0x4c122801f03da 0x346c0238613107a) (w 0xcdc3d7877d0ca6 0x14c0ac826707da 0x1942009c115006e 0x3dc07689271982))) (q (q (w 0x1ef41eb87b5003f 0x11e001879d0ad6 0xedc020888d0365 0x124331867d0d5a) (w 0x69c0be846d00ca 0x99c1eb83ed011e 0x14c0018013008e 0x53a009c037022a)) (q (w 0x7c3ce404180e2 0x1384328401f8006 0x1cc40be841d124e 0x202469683b10042) (w 0xc3df83d70fbe 0x42c02040478f56 0x4c02381148083 0x432009c03700a6)))) (q (q (q (w 0x11e3f6826707ae 0x76c31783cd05a1 0xa4145863f05b6 0x23e10682671172) (w 0x1e8c3db80470229 0xc02980370026 0x1ef403180908027 0xde00187410dce)) (q (w 0x1ea413780631615 0x11e39f87a10dca 0x604321812f11b5 0x2bec688872480a7) (w 0x18e001879d0e82 0x62c474819b11b5 0x3de12a87b48123 0xf72085c0ed0122))) (q (q (w 0xfc403280490cc6 0x1ea2086c2670dca 0x38a08ac6e5030e 0xc00387530ad2) (w 0x3e40ca80fe81c7 0x18403b40e381c6 0x1c74197802880ef 0x1ce40ab81c50aea)) (q (w 0x2bc417986de8053 0x99c3a687450052 0x1cfc3a0856907ae 0x1c00987530e9e) (w 0x1ef2014c0e30006 0xfc41eb87b5003e 0x1e742e8810b0dce 0x4c07180290006))))) (q (q (q (q (w 0x5f402d8734803f 0x244c23e405b8122 0x23ac44c805b1b32 0x99c40d8a7f0c7e) (w 0x1cd202dc5690f5e 0xcbc1d687e315d6 0xfc465f88930ca2 0x346c4068d991226)) (q (w 0x15a43d7805b03be 0x103c22a405b84ce 0x1ea41d8810d01ff 0x3fa085c3d70f42) (w 0x38c014801f00b6 0x604035410d8026 0x76c4a7831280d7 0x19431f88e70c5e))) (q (q (w 0x1f741978ad501ca 0xa2a072c72f0de2 0x834133808f035a 0x1ca41f886e0811f) (w 0x394047832f0dba 0x604074408f84ce 0x4c1eb808f01e6 0x16c085810d011f)) (q (w 0xa40718013003e 0x24cc03586c2803f 0x115449384e11a5a 0xa400f87bf00c2) (w 0x7e009800301c6 0x5c422d83f90935 0x126c203846a8053 0x4c0448099004e)))) (q (q (q (w 0x1a5405686ea80b7 0x123c3a240ad80f2 0x18fc4758691015a 0x76402383310a76) (w 0x182430a867b0326 0x26403c856d004e 0x16c0448147003e 0x70c27480d4808f)) (q (w 0x8cc48e852d0652 0x4143de8317062a 0x17dc06f889f127e 0x1d0457d80630e4a) (w 0x71424280030f3a 0x18e014801280b7 0x1e843d483470465 0x1d32056c73f1a6e))) (q (q (w 0x18fc10688290d6e 0x35613388b910e6 0x1cbc394806f0465 0x6c406a832f0e3a) (w 0x71402d8063015a 0x27fa02dc013008e 0x64268868905e2 0x21400b8af30036)) (q (w 0xfc437a85d70d46 0x1e743af87410dce 0x198c34a40178006 0x1b9401883f10033) (w 0x249c3ad87a50e7e 0x214a00dcaf10006 0x21631f86a30dde 0x21743a686f50de1)))))) (q (q (q (q (q (w 0x12dc30a8085107a 0x5c00d8ad70346 0x4402d892715e2 0x7c2b680031492) (w 0x155a008c013008e 0x20f434880a10446 0x76413383e3010a 0x9c33d81990936)) (q (w 0x15b41eb86090ca6 0x440098047003e 0x1ed411387bc8023 0xc3ce874115f6) (w 0xb5c02e8154802f 0x1842bd80988037 0x11e0098011013a 0x202419e801b0465))) (q (q (w 0x27402387df06de 0x1d3c009801f032a 0x16a400c401b8022 0x126c1f180630de6) (w 0x1d3c009800308b6 0x66008801b0ab6 0x1f7c1b782331011 0x1d3c00d855b0032)) (q (w 0x26b2008c0130022 0x15ec202845d097a 0x7c20688db02e2 0x172200cc0110026) (w 0x4c00f80110316 0x11e03d814e8037 0x1b1c004805b815e 0x4c04480190036)))) (q (q (q (w 0x99c28740198022 0x128419184a507c6 0x62c00182a5087a 0x4404881c501ba) (w 0x18e0098019003e 0x1f12042c01907ad 0x1e7437387bd0d02 0x1ac00840918006)) (q (w 0x23c08a40998026 0x191441e88eb1232 0x2640ea88b90c7e 0x3e400182a50122) (w 0x4c0318019003e 0x1dc00940198022 0x1b0a00fc0110032 0x194465f83e3030a))) (q (q (w 0x2143ef88091a5a 0x1bcc00f892709c2 0x643df87ab0036 0x4600980030022) (w 0x6da009c2f908c9 0x4740c880ed02ee 0x54400982a90b02 0x3d417c82c48033)) (q (w 0x640b781290db2 0x4200cc1510006 0xf5c2014011801a 0x1d4c3aa83310d0a) (w 0x1c3a387410e7e 0x15a404b401b8006 0x141c14c801a803f 0x7c43a9801b8ad2))))) (q (q (q (q (w 0x18e00180070022 0x65c3a9801b0021 0x6e001800700c6 0x30c29480cd0371) (w 0x141c0b0813303fe 0x6c031c09d0022 0x1d5203bc003000e 0xca4198840b0a12)) (q (w 0x8343288cbf0e8a 0xfbc2b4874d080e 0x1d4c00883390e8e 0x1dc1328af10e7e) (w 0x1c00d86df0e82 0x20f409140858006 0x2142ba891f0c7e 0x6c36f807715e2))) (q (q (w 0x6e00180070e82 0x1d4c031801f0021 0x6c200fc003000e 0x171c17f406387ae) (w 0xddc2bc82df0922 0x97c444863f1356 0x21cc31a862f04b2 0x55c3a38063062a)) (q (w 0x1d341068cbf0dbe 0x1d2439c87530ad2 0x1cfc3a0871d065e 0xc5203bc003000e) (w 0x18bc3a6820d00c6 0x15d4365863f0ad2 0x1c74197801f00ee 0x1d0439f87530036)))) (q (q (q (w 0x1e0068003000e 0x6e00884d302cd 0x1b9c1f78a83006d 0xc3db801102a6) (w 0x2ec05e401f800e 0x222409e806d006f 0x76c12586230bfa 0x1c1c21081050786)) (q (w 0x2bec00f87c50902 0xc3af87b90f6e 0x6c0b9801109a6 0xc007401f800e) (w 0x5a00fc01f001f 0x7c051800f0cde 0x13e428e400f8022 0x134c54289c50406))) (q (q (w 0x1c00780178596 0xe7c0a6401f8022 0x3c00f80638ae6 0x15fa007c011000e) (w 0xf8c39e82650b12 0x54c0ce86df15e2 0x1d0439f801116c2 0x4400d82cb0006)) (q (w 0x22a00dc00f000e 0x2740618299050a 0xc1a00fc6bd0a0e 0x32fc36f8b5d02ca) (w 0x83431687550662 0x6c3a686bd003e 0xc007873f0e82 0x1e00680070022))))))) (q (q (q (q (q (q (w 0x1c206804111b5 0x6e00185d0801f 0x15ea00fc2650de1 0x99447381db081a) (w 0x206c37b89130662 0x21ec00d85690f5e 0x22400780110a0e 0xcbc225811a801f)) (q (w 0x1ebc3f187030e6a 0x3c044801b0ad2 0x10661b800702fa 0x244c13283ef0349) (w 0x6c036c5691b32 0x10661b80410112 0x62c00883fd0941 0x4203bc041000e))) (q (q (w 0x104042c0070196 0x1cd41978168811f 0x1ebc3e180530e06 0x10400780030ad2) (w 0x346c65f400f800e 0x1bdc0478735065e 0x3c2b487af0f86 0x3e00680770006)) (q (w 0x13c2009c17b0025 0x6746528b571992 0x53c4d880350a3a 0x15ec07a84d303c6) (w 0x3cc008817d11b6 0x3c00880cb0026 0x209a009c089000e 0xb2020c0030356)))) (q (q (q (w 0x4426989b102a6 0x5c020402d801e 0x3c0038537005a 0x3e04480130022) (w 0x236a009c17d000d 0xb9a00bc0070276 0x3c1eb402d8302 0x3c06d80168083)) (q (w 0x5141d887bc802f 0x1f143738cc10892 0xa6400187b70f6a 0x4c0088507001e) (w 0x2362029c0170082 0x1ec437283b10892 0x331a03bc7a10f52 0x1bda044cd011136))) (q (q (w 0x22434287e31566 0x1de03b81410662 0x1fcc376887f0fd5 0x5c02980770f46) (w 0x141c00782990026 0x3e2009c0410022 0x1e72029c007001e 0x3c03bc00301ee)) (q (w 0x1ebc34287b08113 0x14cc5bc8020811f 0x46a010c7370fca 0x8434287e30e06) (w 0x14c044842b011e 0x10400981d510a2 0x141c00780030532 0xb404440138022))))) (q (q (q (q (w 0x3c00985e300f2 0xb600380110a0e 0x2cd2042c0850025 0x277c37283b100ca) (w 0x2143d087a90f62 0x178c07f80530532 0x1c0088507001e 0x7c07240658026)) (q (w 0x83465f815e803f 0x178c07f8065003e 0x2140ea802d0026 0x44283800f0532) (w 0x340298003000e 0x1b9c09888d88027 0x1dc1d880ed1406 0x1ef403c80410f6a))) (q (q (w 0x4400780030f6e 0x7e00980070032 0x4c00889af035d 0x3c03e402d800e) (w 0x4d2032c0110026 0x6745ab80bf0b5e 0x14dc28d809b0472 0xc0fe80270c52)) (q (w 0x4c00786bd00ca 0x5c079802d0022 0x1ec200bc041000e 0x14c21581630042) (w 0x7c020801700ca 0x4c00380030032 0x3c00980630022 0x3e18580078022)))) (q (q (q (w 0x1a008c12b000d 0xd340034013869e 0x660888006802f 0x1a00fc109000d) (w 0xc94003402181f6 0xb62c58006804f 0x84a020c31f000d 0x3c0784053801e)) (q (w 0x1962c8800680c7 0x1a01cc039000d 0x86400340778632 0x2161a9800680fb) (w 0x1a044c351000d 0x231c003408f8aa2 0x25e23c80068123 0x1a04ccbf3000d))) (q (q (w 0x9fc003409b8ac6 0x28e0cf80068143 0x1a056c467000d 0x2d5400340af8c72) (w 0x2fe3558006817b 0x1a061c60b000d 0x3ac003404f809e 0x33614780068197)) (q (w 0x1a06ac0fd000d 0x40400340db81de 0x37e081800681bb 0x1a071c241000d) (w 0x43c00340e58756 0x3b608c800681d7 0x1a077c3c1000d 0x21c00340f18aaa)))))) (q (q (q (q (q (w 0x3ce09b8006810f 0x9ca040c081000d 0x4e4003400f801e 0x33e067800681eb) (w 0x1a07bc349000d 0xcf425940078086 0x10e03a8039014a 0x2960538471012d)) (q (w 0x29605280ed0d7d 0x5e044801709f5 0x1ce03980cf12f9 0xb62047c09d011d) (w 0xe42108987012e 0x20201cc073013a 0x23c01c88430ad2 0x108c36381a88073))) (q (q (w 0x3c405280770472 0xbe400180f305b2 0x108407380c30b6e 0x55402180bf0116) (w 0xe404e82d705da 0x2b5c20e4073832a 0xb6405281a314ae 0x39c26480730286)) (q (w 0x1e400180bf0842 0x22c12b82f905b6 0xb5c17681550086 0x3740ca809d0072) (w 0x1740a5867080e7 0x1dc0bc80c880ef 0xb6c03c80030042 0x10c045825705f2)))) (q (q (q (w 0x554039803b01b2 0xe416b82ed032a 0x30c0894021813a 0x1cc01d802101e6) (w 0xe416b82ed02aa 0x1472010c195013a 0x10c04580210a32 0x1d416b82ed02aa)) (q (w 0x3d40ca8039013a 0x894570800e8043 0xe60328440801f 0xe9201dc1a110a5) (w 0x704029400f801e 0x5ac308861903ba 0xc3428f814b005e 0x494125402f84ce))) (q (q (w 0x14e04f80588087 0x16613383410eed 0x1ce12d818306fd 0xcec19f81eb001d) (w 0x21f448880a9120e 0x1bc13380310d5a 0x27c00a802e801f 0x99c037814b1242)) (q (w 0x76c5788120805f 0xc01082d7038a 0x3ac00387608063 0x1ef43318b2b0f6a) (w 0x2843b040758006 0x17fc09e80d90196 0x174203ac00300ea 0x1edc2b58075149a))))) (q (q (q (q (w 0xb5a03ac00315f6 0xfb401d82db0976 0x1e6003876a80ef 0x1fac03c89c30745) (w 0x244526866300ee 0x84037826700e6 0x84133806f0092 0x19a03bc02100ea)) (q (w 0x105427681f3074e 0x125424985ad0a2a 0xfb433e86ad0076 0x203440087f102ba) (w 0x19e133806f0ad2 0x1d6010807500ee 0x6f2003c0070105 0x8d401340778cc6))) (q (q (w 0x4f420080d901aa 0x1dc68385ff0e62 0x33fc40480070fbe 0x293401680f7063a) (w 0x1d43f680210ab6 0x1d82003c075187e 0x1034057804f008a 0xc4422183810f6a)) (q (w 0x1edc2b588ef16b2 0x9e03780030f8a 0xb5c0ed89490c49 0x1bc1f6803b05b6) (w 0x5fc28f403b84ce 0x15203ac26711ce 0x151434782db141e 0x145e581ed05ae)))) (q (q (q (w 0xfac1f3807503b6 0x57435685ad0aca 0x1f9c02887eb0fe6 0x9c133803b0ed2) (w 0x840378a4d0ada 0x19c2e84027800e 0x9e01080270006 0xc6c1828a490e29)) (q (w 0x20a01dc7ed0ff2 0x151c2ce8d6b009a 0x1dd43fc803b0b8e 0xc3df825f04b2) (w 0x19f405d86d70042 0x13603288150fda 0xee3f680bb0075 0x1342a38b6d0fbd))) (q (q (w 0x1b5c01d8a0f0b8e 0x20543ba87f90cfa 0x1efc12f82590fda 0xa1a026c0210006) (w 0x13c03182050002 0x19cc47581bd0862 0x2a8401d85ed0c1a 0xcec507809f155a)) (q (w 0xddc672813f027a 0x192445885ff12ea 0x20543ba87f9009a 0x1efc12f8a4d0fda) (w 0x1202026c0210006 0x2d409f4051897a 0x34c556867d0bfe 0x8c028871505ba))))))))) (q (q (q (q (q (q (w 0xb6c16b837f0d42 0x8412c825f009a 0x1efc40a87750ff2 0x1c52026c7ed0006) (w 0xb6c17082d700a2 0x18fc1bc837b141e 0x57433e803b0446 0x1dd43fc8021009a)) (q (w 0x30fc00187bf102a 0x8400380270ab6 0x4c27d82d8800f 0xb4077809701b6) (w 0x335401487b4804f 0x8403781c50e4a 0xfc437a40298f7a 0xa428286e70d46))) (q (q (w 0x8452680270f8a 0xa600380030f7a 0xee22d80ad02e1 0xf8c070834b0e6d) (w 0x14cc3f283dd0466 0x22940ae86630076 0x840378805101e 0x1ae41f1837c809b)) (q (w 0x8422d803b0936 0x3c046802e80a3 0x3e2b686b90046 0xf8c26484890935) (w 0x13ac011c37d0aca 0x5743568051001e 0x84133804d00de 0x3c02f8764801f)))) (q (q (q (w 0x1a64039804d00a2 0x1bc02486ad0172 0x166a007c02104ce 0x143478545141e) (w 0xfac1f38bcb03da 0x13ac1be80750aca 0x9c0078028800b 0x3e0108007149a)) (q (w 0x14c09e40298036 0x83c00a882903ba 0x24cc473887d0c7e 0x79c04d832906f2) (w 0x1bc0778027039e 0x99c2b4877d101a 0x54002881a802b 0x1b5c406877d1002))) (q (q (w 0x1bc02485690d5a 0x1c010802904ce 0xc7467f4005801e 0x3e01680ef01ee) (w 0x16a430a86631655 0x335439881c5096e 0x2054350803b0fbe 0x840018a4d001e)) (q (w 0x156c61f880900c2 0x160108007000a 0x29ec06a80851611 0x2d644e3844309d2) (w 0xc3a0867d0d5a 0x214c16d88b2800f 0x8404880070c92 0x29343a780030e82))))) (q (q (q (q (w 0x214c1028116800f 0x1c7432488b1009e 0x1ab4201833b067e 0xdf433c838b00b2) (w 0x2934003875509d6 0x1d1c17e83370ea6 0x99c3a687490e72 0x143a780030e82)) (q (w 0x4c18e40078042 0x3e01680ef1612 0x9442982db0061 0x8c35686491162) (w 0x2934007875509d6 0x1d3c00187410e9a 0x192c0038021000a 0x2f41654005800a))) (q (q (w 0xfc03f4007800a 0x97c0698524801f 0x18fc339803704b2 0x774107824a8027) (w 0x5606286130156 0x2a8430681dd0085 0xb7454e402384be 0xdc33e86490046)) (q (w 0x27c062825f002a 0x4c414813d1962 0x4e009883d00de 0x1cd415d890912e9) (w 0x7ac06b40159ace 0x12d2011c2b9067e 0xeb41d887e300ca 0x24244ba87350826)))) (q (q (q (w 0x1bc09f88290c7e 0x15c0078038804b 0x2f6c2218d670ba6 0x1fc401282b30576) (w 0x18fc2fb86cf1036 0x84037813f1052 0x6446d400f8e32 0x36409687e301be)) (q (w 0x97c0098d99001e 0xc2e8825904ca 0x206c3f888010efa 0x261c2b4880d017a) (w 0x4fc00380050842 0x241a007c02100de 0x3c488887d0046 0x1bc09f88290ce6))) (q (q (w 0x1df400185d10042 0x15a440d87f11002 0x3e00280bd000e 0x8e224845700c5) (w 0x15142f780b7024d 0x25d4480804b0c82 0x13c03183bd0bbe 0x364218806502e2)) (q (w 0x9e03781e0804b 0x1acc072807d0965 0x9c3f180df004a 0x17b406380010046) (w 0x24242ea85e10bce 0x97c1328259155a 0x1df440d80130e32 0x27c010880d1002)))))) (q (q (q (q (q (w 0x13c02286b28003 0x359c2e9840d0072 0xe8a011c7f10886 0x76c125852f09be) (w 0x22c447586af05ae 0x1b5c36682db056a 0xcec011859d1246 0x1bc06c80010a8e)) (q (w 0x203440d87f10042 0x1acc03480148003 0x18fc03280df02e2 0x17dc41487e30d9e) (w 0x4c000813d025a 0x84037825904be 0x206c3f888010efa 0x1b444994001901a))) (q (q (w 0x19425a87350682 0x9c1d187e3075a 0x1b5c331881b0046 0x1f8a009c06f0092) (w 0x36400c813d025a 0x403986b30026 0x10844068987001e 0x15a42e887f11036)) (q (w 0x1405e80070006 0x6a000c02100de 0x34437b400f800e 0xec466a8735038a) (w 0x200440d880d0fc6 0x30c00785690efa 0x1c010806f0002 0x600280bd0a0e)))) (q (q (q (w 0x600080070c95 0x2002c2cf0081 0x99c0194001801a 0x1e02e8049020e) (w 0x2240718acd0129 0x29240d580990016 0x304493841d0d5a 0x1c401e8035000e)) (q (w 0x53c04380e911b6 0x147c043400b949a 0xb4c0ed805d05b6 0x2c4019825b029e) (w 0x2e00080210016 0x2c007c01f07a9 0x16a005c00d0002 0x2009c0090146))) (q (q (w 0xfb430b4015810e 0x1c2b486630fe2 0x2c0008021029e 0x3c0058c3f002a) (w 0x1612005c00d0002 0xf40d58017000a 0x293452483c309a6 0x5240a788db166e)) (q (w 0x134c371851c800b 0xac00e807b023e 0x8400280090162 0x16000814f0016) (w 0x21c59b806d186d 0x13ec4d98040802b 0xdfc4a889870126 0x24058801304b6))))) (q (q (q (w 0x840a78005002a 0x3c00584210002 0x16001800d0002 0x140a005c02d0165) (w 0x11a009c48916fa 0x2600488fb0316 0x30fc40685f30fc5 0x1c33185691b32)) (q (w 0x33400580bd149a 0x236c01f8b37010e 0x30a005c14f0012 0xb2c00986c70972) (w 0xb8a009c14f166e 0x206c37b881309d6 0x1c3568569101a 0xb5c4a88096800f))) (q (q (w 0x239c0ed898705b2 0x206c39a82650682 0x4c00385691b32 0x1ac02e8b370016) (w 0x10840a780870012 0x220c0108001000a 0xc00680050002 0x88001001e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h39 h55 h59 h61 h75 h91 h95 h107 h108 h111 h115 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u105 := (R (R (R (R u107 (R Z2219 u75 75) 107) u108 108) u111 111) u123 123)
  have u99 := (R (R (R (R u107 (R Z2221 u75 75) 107) u108 108) u111 111) u123 123)
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u97 := (R u99 (R u98 (R u65 Z1689 65) 98) 99)
  have u35 := (R u99 Z1746 99)
  have u100 := (R u115 (R u107 (R u99 Z1780 99) 107) 115)
  have u67 := (R u115 (R u107 (R u99 Z1792 99) 107) 115)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2525002 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4149,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),(R (R Z2059 u100 100) u103 103),Z3488⟩,⟨Z353,Z1218,Z2379,Z3767⟩,⟨Z653,Z1437,(R Z2801 u117 117),Z3921⟩,⟨Z807,Z1649,(R (R Z3119 u123 123) u128 128),Z4015⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1076,(R u98 Z2160 98),Z3540⟩,⟨(R u1 Z420 1),(R u91 Z1262 91),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3823⟩,⟨Z680,(R Z1495 u95 95),(R Z2909 u128 128),Z3943⟩,⟨Z823,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100),Z3211,Z4055⟩⟩,⟨⟨(R u65 Z237 65),Z1126,(R Z2326 u111 111),Z3615⟩,⟨(R Z510 u66 66),(R u82 Z1316 82),(R u115 Z2633 115),Z3856⟩,⟨(R (R Z750 u31 31) u47 47),Z1516,Z2965,Z3966⟩,⟨(R u18 Z890 18),(R u34 Z1911 34),Z3323,Z4076⟩⟩,⟨⟨Z308,Z1188,Z2359,Z3686⟩,⟨Z622,Z1411,(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨Z785,Z1545,Z3013,Z3988⟩,⟨(R u115 Z950 115),(R (R (R u39 (R Z1984 u35 35) 39) u47 47) u55 55),Z3418,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4158 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,(R u107 (R u105 Z2094 105) 107),Z3495⟩,⟨Z388,Z1225,Z2448,Z3793⟩,⟨Z658,Z1446,(R u127 Z2841 127),Z3926⟩,⟨Z811,(R (R Z1656 u95 95) u128 128),(R u127 Z3153 127),Z4020⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1089 18),Z2236,Z3559⟩,⟨(R u65 Z440 65),(R u91 Z1273 91),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨Z701,Z1500,(R u59 Z2914 59),Z3951⟩,⟨Z828,(R u34 Z1814 34),Z3222,(R Z4060 u117 117)⟩⟩,⟨⟨Z247,(R (R Z1154 u31 31) u55 55),Z2332,Z3619⟩,⟨Z565,(R u82 Z1325 82),Z2647,Z3866⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1529,Z2977,Z3973⟩,⟨(R u82 Z902 82),(R u34 Z1924 34),Z3331,Z4085⟩⟩,⟨⟨(R u39 Z315 39),Z1192,Z2364,Z3738⟩,⟨Z631,(R u91 Z1421 91),Z2753,Z3904⟩,⟨Z789,Z1551,(R u63 (R u59 Z3019 59) 63),Z3999⟩,⟨(R u18 Z971 18),(R u39 Z2016 39),Z3445,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4162,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1044,(R u105 (R Z2115 u97 97) 105),Z3505⟩,⟨Z400,Z1229,(R (R Z2458 u47 47) u64 64),Z3801⟩,⟨Z664,(R (R Z1469 u31 31) u61 61),(R (R Z2881 u55 55) u64 64),Z3933⟩,⟨Z815,(R u34 Z1714 34),(R u127 Z3166 127),Z4027⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1107 82),Z2276,Z3591⟩,⟨(R u105 (R u65 Z452 65) 105),Z1286,(R u98 (R u82 Z2577 82) 98),Z3835⟩,⟨Z720,Z1504,(R u105 Z2944 105),Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1866 39),(R Z3227 u128 128),Z4064⟩⟩,⟨⟨Z281,(R Z1179 u95 95),Z2342,Z3635⟩,⟨(R (R Z613 u75 75) u108 108),(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z2671 u51 51),Z3875⟩,⟨Z777,Z1534,Z2992,Z3978⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z3341,Z4097⟩⟩,⟨⟨Z328,Z1210,Z2369,Z3756⟩,⟨Z643,(R u91 Z1426 91),Z2776,(R Z3913 u117 117)⟩,⟨Z793,Z1620,(R u59 Z3074 59),(R Z4007 u117 117)⟩,⟨(R u18 Z983 18),(R u39 Z2021 39),Z3456,Z4139⟩⟩⟩,⟨⟨⟨⟨Z158,Z4166,Z158,Z158⟩,Z1057,(R u34 Z2137 34),Z3524⟩,⟨Z405,Z1234,Z2476,Z3809⟩,⟨Z669,Z1480,Z2898,Z3938⟩,⟨Z819,(R u34 (R Z1729 u2 2) 34),(R (R Z3198 u61 61) u64 64),Z4032⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1114 82),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3602⟩,⟨Z486,(R u18 Z1299 18),(R u115 (R u99 Z2626 99) 115),Z3850⟩,⟨Z724,Z1512,Z2956,Z3961⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,Z3317,Z4071⟩⟩,⟨⟨Z288,Z1184,Z2354,Z3663⟩,⟨Z618,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z2691,Z3881⟩,⟨Z781,Z1539,Z2998,Z3982⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,Z3395,Z4125⟩⟩,⟨⟨(R (R Z348 u67 67) u103 103),Z1214,Z2375,Z3762⟩,⟨Z648,(R u91 Z1430 91),Z2794,Z3917⟩,⟨Z797,(R (R Z1630 u31 31) u64 64),(R u59 Z3081 59),Z4011⟩,⟨(R u82 Z999 82),Z2052,Z3463,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4150,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R (R Z2060 u100 100) u103 103),Z3489⟩,⟨Z377,Z1222,Z2380,Z3771⟩,⟨Z654,Z1438,(R Z2802 u117 117),Z3922⟩,⟨Z808,(R Z1653 u95 95),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4016⟩⟩,⟨⟨Z194,(R u18 Z1081 18),(R u98 Z2161 98),Z3542⟩,⟨(R u1 Z423 1),(R u91 Z1264 91),Z2488,Z3826⟩,⟨Z694,(R Z1496 u95 95),(R Z2910 u128 128),Z3945⟩,⟨Z824,(R u34 Z1810 34),Z3212,Z4056⟩⟩,⟨⟨(R u65 Z238 65),Z1129,Z2329,Z3616⟩,⟨Z513,(R u82 Z1319 82),(R u115 (R u99 Z2636 99) 115),Z3857⟩,⟨Z752,Z1525,Z2966,Z3967⟩,⟨(R u18 Z891 18),(R u34 Z1917 34),Z3325,Z4077⟩⟩,⟨⟨(R u39 Z309 39),Z1189,Z2361,Z3688⟩,⟨Z625,Z1412,(R (R Z2722 u55 55) u61 61),Z3900⟩,⟨Z786,Z1546,Z3015,Z3991⟩,⟨(R u115 (R u91 Z952 91) 115),Z2011,Z3422,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4159 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1037,(R u107 (R u105 Z2102 105) 107),Z3496⟩,⟨Z389,Z1226,Z2450,Z3794⟩,⟨Z659,Z1447,(R u127 (R u115 Z2850 115) 127),Z3930⟩,⟨Z812,(R (R Z1657 u95 95) u128 128),(R u127 Z3154 127),Z4024⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1094 18),Z2240,Z3560⟩,⟨(R u105 (R u65 Z441 65) 105),(R u91 Z1274 91),(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨Z707,Z1501,(R u59 Z2916 59),Z3952⟩,⟨Z829,(R u34 Z1815 34),(R Z3224 u128 128),Z4061⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1155 u31 31) u55 55),Z2333,Z3620⟩,⟨Z574,(R u82 Z1329 82),Z2664,Z3868⟩,⟨(R (R Z774 u95 95) u111 111),Z1530,Z2978,Z3974⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z3335,Z4088⟩⟩,⟨⟨Z317,Z1197,Z2365,Z3739⟩,⟨Z632,(R u91 Z1423 91),Z2755,Z3908⟩,⟨Z790,Z1552,(R u59 (R (R (R Z3042 u27 27) u43 43) u51 51) 59),Z4000⟩,⟨(R u18 Z972 18),(R u39 Z2017 39),Z3446,(R Z4136 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4163,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1048,Z2117,Z3506⟩,⟨Z401,Z1231,(R (R Z2459 u47 47) u64 64),Z3803⟩,⟨Z666,(R (R Z1470 u31 31) u61 61),(R (R Z2883 u55 55) u64 64),(R Z3935 u117 117)⟩,⟨Z816,(R u34 Z1715 34),(R Z3175 u117 117),(R Z4029 u117 117)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1108 82),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3594⟩,⟨Z460,Z1288,(R u98 (R u82 Z2583 82) 98),Z3845⟩,⟨Z721,Z1507,Z2945,Z3958⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1867 39),(R Z3229 u128 128),Z4065⟩⟩,⟨⟨Z282,(R Z1180 u95 95),Z2343,Z3637⟩,⟨(R (R Z614 u75 75) u108 108),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R u115 Z2678 115),Z3877⟩,⟨Z778,Z1535,Z2994,Z3979⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),Z3375,Z4099⟩⟩,⟨⟨Z329,Z1211,Z2370,Z3758⟩,⟨Z645,(R u91 Z1427 91),Z2778,Z3914⟩,⟨Z794,Z1623,(R u59 Z3075 59),(R Z4008 u117 117)⟩,⟨(R u18 Z985 18),Z2025,Z3458,Z4140⟩⟩⟩,⟨⟨⟨⟨Z159,Z4167,Z159,Z159⟩,Z1063,(R u105 (R u98 Z2148 98) 105),Z3525⟩,⟨Z406,Z1235,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3813⟩,⟨Z670,Z1482,Z2901,Z3939⟩,⟨Z820,(R u98 Z1739 98),(R (R Z3199 u61 61) u64 64),Z4033⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1115 82),(R u105 Z2308 105),Z3604⟩,⟨Z497,(R u18 Z1303 18),(R u115 Z2627 115),Z3852⟩,⟨(R (R Z747 u31 31) u47 47),Z1513,(R u105 Z2957 105),Z3962⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1899 u97 97) u103 103) u117 117),Z3318,Z4072⟩⟩,⟨⟨Z293,Z1185,Z2356,Z3680⟩,⟨Z619,Z1394,(R Z2699 u100 100),Z3895⟩,⟨Z782,Z1540,Z3003,Z3985⟩,⟨Z917,(R (R (R u39 (R Z1979 u35 35) 39) u47 47) u55 55),Z3397,Z4126⟩⟩,⟨⟨(R (R Z349 u67 67) u103 103),Z1215,Z2376,Z3763⟩,⟨Z650,Z1432,Z2795,Z3918⟩,⟨Z804,(R (R Z1631 u31 31) u64 64),(R Z3097 u64 64),Z4012⟩,⟨(R u82 Z1007 82),Z2053,Z3464,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4151,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1023,(R u107 (R u105 Z2091 105) 107),Z3491⟩,⟨Z378,Z1223,Z2435,Z3773⟩,⟨Z656,Z1439,(R Z2804 u117 117),Z3924⟩,⟨Z809,(R (R Z1654 u95 95) u128 128),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4018⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1083 18),(R u98 Z2163 98),Z3543⟩,⟨(R Z429 u41 41),(R u91 Z1265 91),(R Z2512 u51 51),Z3827⟩,⟨Z695,(R Z1497 u95 95),(R Z2911 u128 128),Z3946⟩,⟨Z825,(R u34 Z1811 34),Z3213,Z4057⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1151 u31 31) u55 55),Z2330,Z3617⟩,⟨Z517,(R u82 Z1322 82),(R u115 (R u99 Z2639 99) 115),Z3860⟩,⟨(R (R Z771 u75 75) u95 95),Z1527,Z2971,Z3971⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1918 34),Z3327,Z4078⟩⟩,⟨⟨(R u39 Z310 39),Z1190,Z2362,Z3733⟩,⟨Z628,Z1413,(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨Z787,Z1547,Z3016,Z3997⟩,⟨(R u115 (R u91 Z961 91) 115),(R u39 Z2013 39),Z3424,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4160 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u107 (R u105 Z2103 105) 107),Z3498⟩,⟨Z395,Z1227,Z2453,Z3799⟩,⟨Z660,Z1455,Z2859,Z3931⟩,⟨Z813,(R u34 (R u1 Z1666 1) 34),(R u127 Z3162 127),Z4025⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1095 18),Z2241,Z3582⟩,⟨(R u65 Z449 65),(R u91 Z1277 91),(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨Z718,Z1502,(R u59 Z2927 59),Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R Z3225 u128 128),Z4062⟩⟩,⟨⟨Z275,Z1167,Z2339,Z3632⟩,⟨Z575,(R u82 Z1332 82),Z2665,Z3873⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1532,Z2989,(R Z3976 u117 117)⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z3337,(R Z4093 u117 117)⟩⟩,⟨⟨(R u39 Z318 39),Z1200,Z2367,Z3741⟩,⟨Z633,(R u91 Z1424 91),Z2756,Z3909⟩,⟨Z791,Z1606,Z3071,Z4002⟩,⟨(R u18 Z974 18),(R u39 Z2019 39),Z3447,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,(R u34 Z2128 34),Z3517⟩,⟨Z402,Z1232,(R (R Z2460 u47 47) u64 64),Z3806⟩,⟨Z667,(R (R Z1471 u31 31) u61 61),(R (R Z2884 u55 55) u64 64),Z3936⟩,⟨Z817,(R u34 Z1716 34),Z3177,Z4030⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1109 82),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3595⟩,⟨Z462,(R u18 Z1290 18),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨Z722,Z1509,Z2947,Z3959⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1868 39),(R u127 Z3254 127),Z4069⟩⟩,⟨⟨Z283,(R Z1181 u95 95),Z2344,Z3639⟩,⟨(R (R Z615 u75 75) u108 108),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R u115 Z2680 115),Z3878⟩,⟨Z779,Z1536,Z2995,Z3980⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z3378,Z4101⟩⟩,⟨⟨Z334,Z1212,Z2371,Z3759⟩,⟨Z646,(R u91 Z1428 91),Z2779,Z3915⟩,⟨Z795,(R (R Z1628 u31 31) u64 64),(R u59 Z3079 59),Z4009⟩,⟨(R u82 Z997 82),Z2031,Z3460,(R Z4143 u117 117)⟩⟩⟩,⟨⟨⟨Z184,(R Z1072 u117 117),(R u105 (R u98 Z2151 98) 105),Z3536⟩,⟨(R u1 Z408 1),Z1254,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3814⟩,⟨Z671,Z1492,(R Z2906 u128 128),Z3940⟩,⟨Z821,(R u98 Z1740 98),(R (R Z3200 u61 61) u64 64),Z4050⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1120 82),(R u105 Z2309 105),Z3613⟩,⟨Z498,(R u18 Z1306 18),(R u115 (R u99 Z2630 99) 115),Z3854⟩,⟨(R (R Z748 u31 31) u47 47),Z1514,(R u105 Z2958 105),Z3963⟩,⟨(R u18 Z886 18),Z1905,Z3319,(R Z4074 u117 117)⟩⟩,⟨⟨Z300,Z1186,Z2357,Z3682⟩,⟨Z620,Z1406,Z2710,Z3896⟩,⟨Z783,Z1541,Z3004,Z3986⟩,⟨(R (R Z941 u27 27) u51 51),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3399,(R Z4128 u117 117)⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),Z1216,Z2377,Z3764⟩,⟨Z651,Z1433,Z2799,Z3919⟩,⟨Z805,Z1643,Z3112,Z4013⟩,⟨(R u82 Z1009 82),Z2057,Z3465,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4152,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1025,(R u107 (R u105 Z2093 105) 107),Z3493⟩,⟨Z379,Z1224,Z2446,Z3774⟩,⟨Z657,Z1440,(R u127 (R u115 Z2837 115) 127),Z3925⟩,⟨Z810,(R (R Z1655 u95 95) u128 128),(R u127 Z3151 127),Z4019⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1087 18),Z2235,Z3553⟩,⟨(R u65 Z437 65),Z1268,(R (R Z2539 u97 97) u117 117),Z3829⟩,⟨Z697,(R Z1499 u95 95),Z2912,Z3947⟩,⟨Z826,(R u34 Z1813 34),Z3221,Z4058⟩⟩,⟨⟨Z244,(R (R Z1153 u31 31) u55 55),Z2331,Z3618⟩,⟨(R (R Z536 u27 27) u43 43),(R u82 Z1323 82),(R (R u115 Z2642 115) u123 123),Z3861⟩,⟨(R (R Z772 u75 75) u111 111),Z1528,Z2972,Z3972⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),Z3328,Z4083⟩⟩,⟨⟨Z314,Z1191,Z2363,Z3735⟩,⟨Z630,(R Z1418 u27 27),(R (R Z2726 u55 55) u61 61),Z3903⟩,⟨Z788,Z1548,Z3017,Z3998⟩,⟨Z970,(R u39 Z2014 39),Z3428,Z4133⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R Z4161 u117 117),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,Z1039,(R u107 (R u105 Z2106 105) 107),Z3500⟩,⟨Z399,Z1228,(R (R Z2456 u47 47) u64 64),Z3800⟩,⟨Z663,Z1464,(R (R Z2880 u55 55) u64 64),Z3932⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),(R u127 Z3163 127),Z4026⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1103 82),Z2242,Z3589⟩,⟨(R u105 (R u65 Z450 65) 105),Z1280,(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨Z719,Z1503,(R (R Z2937 u41 41) u61 61),(R Z3956 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1855 39),(R Z3226 u128 128),Z4063⟩⟩,⟨⟨Z276,(R Z1177 u95 95),Z2341,Z3633⟩,⟨Z585,(R u91 Z1369 91),(R Z2670 u51 51),Z3874⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z1533,Z2991,Z3977⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z3339,Z4095⟩⟩,⟨⟨(R u39 Z320 39),Z1202,Z2368,Z3745⟩,⟨Z634,(R u91 Z1425 91),Z2762,Z3911⟩,⟨Z792,Z1617,(R u59 Z3073 59),Z4004⟩,⟨(R u18 Z981 18),(R u39 Z2020 39),Z3452,Z4138⟩⟩⟩,⟨⟨⟨⟨Z146,Z4165,Z146,Z146⟩,Z1052,(R u34 Z2131 34),Z3521⟩,⟨Z403,Z1233,(R Z2461 u64 64),Z3808⟩,⟨Z668,(R (R Z1473 u31 31) u61 61),Z2897,Z3937⟩,⟨Z818,(R u34 Z1719 34),Z3197,Z4031⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1113 82),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨(R Z483 u2 2),(R u18 Z1293 18),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨Z723,Z1510,(R u105 Z2948 105),Z3960⟩,⟨(R u82 (R u65 Z862 65) 82),Z1877,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4070⟩⟩,⟨⟨Z287,Z1182,Z2345,Z3641⟩,⟨(R (R Z616 u75 75) u108 108),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R u115 Z2682 115),Z3879⟩,⟨Z780,Z1538,Z2997,Z3981⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),Z3392,Z4124⟩⟩,⟨⟨Z340,Z1213,Z2374,Z3761⟩,⟨Z647,(R u91 Z1429 91),Z2793,Z3916⟩,⟨Z796,(R (R Z1629 u31 31) u64 64),(R u59 Z3080 59),Z4010⟩,⟨(R u82 Z998 82),Z2051,Z3462,(R Z4144 u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z1074 u117 117),(R u105 (R u98 Z2152 98) 105),Z3538⟩,⟨(R u1 Z417 1),(R Z1259 u27 27),(R (R Z2485 u111 111) u128 128),Z3817⟩,⟨Z679,(R Z1494 u95 95),(R Z2907 u128 128),Z3942⟩,⟨Z822,(R u98 Z1742 98),(R (R Z3201 u61 61) u64 64),Z4051⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1121 82),(R u105 Z2319 105),Z3614⟩,⟨(R Z509 u66 66),(R u18 Z1308 18),(R u115 (R u99 Z2632 99) 115),Z3855⟩,⟨(R (R Z749 u31 31) u47 47),Z1515,(R Z2960 u123 123),Z3965⟩,⟨(R u18 Z887 18),(R u34 Z1906 34),Z3321,Z4075⟩⟩,⟨⟨(R u39 Z307 39),Z1187,Z2358,Z3684⟩,⟨Z621,Z1407,Z2719,Z3897⟩,⟨Z784,Z1542,Z3007,Z3987⟩,⟨(R u91 Z948 91),(R (R (R u39 (R Z1983 u35 35) 39) u47 47) u55 55),Z3405,Z4129⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z1217,Z2378,Z3765⟩,⟨Z652,Z1436,(R Z2800 u117 117),Z3920⟩,⟨Z806,Z1644,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4014⟩,⟨(R u82 Z1010 82),(R (R Z2058 u100 100) u103 103),Z3467,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
