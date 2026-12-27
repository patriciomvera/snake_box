import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2521993 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113260301500446) (lf 90119) (lf 90119)) (lf 15637749897) (lf 1695823) (lf 63228563054643)) (node (node (lf 43432789794823) (lf 16912449600) (lf 43432789794823) (lf 43432789794823)) (lf 35737416605713) (lf 6241820755) (lf 3482023)) (node (lf 2080563207) (lf 12416614568) (lf 68725718605853) (lf 3260741)) (node (lf 18144022470681) (lf 5302181895) (lf 7584161865) (lf 3539325))) (node (node (node (lf 4765048839) (lf 13825761358) (lf 4765048839) (lf 4765048839)) (lf 129205167055019) (lf 114363102445710) (lf 1135041811574325428)) (node (node (lf 113811198697611) (lf 14630559834) (lf 113811198697611) (lf 113811198697611)) (lf 1466419) (lf 9003002018649834406036) (lf 3375389)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 1135028616763703500) (lf 3211609)) (node (lf 35736342700049) (lf 14564270279) (lf 130307900137643) (lf 9664225296))) (node (node (node (lf 110511187370119) (lf 102266258800686) (lf 110511187370119) (lf 110511187370119)) (lf 12684992683) (lf 101553901283135817486237712) (lf 139104664395965)) (node (node (lf 936845489248239752) (lf 933989) (lf 936845489248239752) (lf 936845489248239752)) (lf 3825639445) (lf 12691792317210304249880) (lf 3326251)) (node (lf 50031738707987) (lf 35738221977629) (lf 53332287299617) (lf 3424615)) (node (lf 1482915) (lf 50033081278475) (lf 110016824868412175078228012) (lf 10201071640))) (node (node (node (lf 13624369291) (lf 123157785346106) (lf 13624369291) (lf 13624369291)) (lf 97318524477583) (lf 132506252353681) (lf 1056833)) (node (lf 14161436819) (lf 170428060811302) (lf 121510733373595) (lf 3440955)) (node (lf 85837127663781805736230924) (lf 96718788228420168508112928) (lf 827491) (lf 3359091)) (node (lf 95668787273890) (lf 5436448843) (lf 62129722695729) (lf 548892)))) (node (node (node (node (lf 1204359) (lf 15369224222) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 43435743043599) (lf 1666395090623021106)) (node (node (lf 81605370723237347941498886) (lf 15704342595) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62126769446953) (lf 5973385237) (lf 3326217)) (node (lf 87421443301511) (lf 33539064487979) (lf 53332555702301) (lf 3211591)) (node (lf 18144022437905) (lf 13490512007) (lf 7584161865) (lf 3441023))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 8633859947400709554314) (lf 62127843434573) (lf 7047159865)) (node (node (lf 113811198828687) (lf 14630666330) (lf 113811198828687) (lf 113811198828687)) (lf 63225475784723) (lf 14564253847) (lf 3490079)) (node (lf 17044376608779) (lf 846779546229620890) (lf 6510338079) (lf 3490139)) (node (lf 1335331) (lf 15638077641) (lf 129758144315562) (lf 9664503824))) (node (node (node (lf 900812294652502150) (lf 119858445107246) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 123709085573321) (lf 139104597278908)) (node (node (lf 3422740499) (lf 131957099724906) (lf 3422740499) (lf 3422740499)) (lf 12685058227) (lf 15101272217) (lf 3457327)) (node (lf 120407194820755) (lf 68723839311901) (lf 106390194929471083827036192) (lf 3441003)) (node (lf 1482925) (lf 99740291179273090748661770) (lf 132507057873069) (lf 10201374744))) (node (node (node (lf 112161729912970) (lf 131953878499386) (lf 112161729912970) (lf 112161729912970)) (lf 96768768688270) (lf 1728595) (lf 3162371)) (node (lf 99516071190675) (lf 1515577) (lf 120960977617050) (lf 3277117)) (node (lf 18144022421519) (lf 811075) (lf 1876195) (lf 3252619)) (node (lf 3825541159) (lf 6241787981) (lf 13577380161132188991536) (lf 827420)))) (node (node (node (node (lf 1335443) (lf 138549069316126) (lf 1335443) (lf 1335443)) (lf 58827026554891) (lf 12322848423038629232654) (lf 7852679221)) (node (node (lf 87420906365063) (lf 123159127523406) (lf 87420906365063) (lf 87420906365063)) (lf 97318524526737) (lf 14832804051) (lf 3375377)) (node (lf 10671546503) (lf 1414163272303001642) (lf 123709890978005) (lf 3244363)) (node (lf 53328528793617) (lf 5436416071) (lf 1925227) (lf 83572547584016))) (node (node (node (lf 11208417415) (lf 15704342563) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 62128917192783) (lf 1693423835615526968)) (node (node (lf 1187857) (lf 128657893703776) (lf 1187857) (lf 1187857)) (lf 63225878437907) (lf 1630359) (lf 3227941)) (node (lf 32437539397643) (lf 35738222026797) (lf 1843297) (lf 3375457)) (node (lf 811043) (lf 15638012041) (lf 62129722712141) (lf 9664610320))) (node (node (node (lf 5033287691) (lf 128654538260526) (lf 5033287691) (lf 5033287691)) (lf 26941189316623) (lf 123709085573265) (lf 1056863)) (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 12416622741) (lf 1794139) (lf 3309875)) (node (lf 120409073868947) (lf 139100906021037) (lf 123709823844560) (lf 3309933)) (node (lf 1368103) (lf 129207314784459) (lf 139104396091565) (lf 10201481240))) (node (node (node (lf 43431850270727) (lf 13825065024) (lf 43431850270727) (lf 43431850270727)) (lf 35737416622125) (lf 12470404363979179180050) (lf 3227907)) (node (lf 116560313360530) (lf 4362543129) (lf 53332555817045) (lf 3408193)) (node (lf 10551960966121102983182) (lf 1745097) (lf 7047241799) (lf 3449251)) (node (lf 11879653543) (lf 14027432139) (lf 132507057660081) (lf 933916)))) (node (node (node (node (lf 2617368583) (lf 12483584058) (lf 2617368583) (lf 2617368583)) (lf 90068884532266470469812234) (lf 113813078204559) (lf 112434676543674628493180980)) (node (node (lf 113810124972175) (lf 131955220676686) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849681) (lf 16443449557) (lf 3293463)) (node (lf 84628054252200188107210760) (lf 103916399648939) (lf 139103053766861) (lf 3162451)) (node (lf 53328528777241) (lf 7047094345) (lf 1630362445917470794) (lf 10939924496))) (node (node (node (lf 1122313) (lf 933923) (lf 1122313) (lf 1122313)) (lf 3288702989) (lf 53331750395921) (lf 14020102025498824900700)) (node (node (lf 936828446616682632) (lf 15704342629) (lf 936828446616682632) (lf 936828446616682632)) (lf 98968060313746) (lf 53332287332377) (lf 3162411)) (node (lf 50029859659795) (lf 68723570860085) (lf 53332689952801) (lf 3514795)) (node (lf 1859747) (lf 58829174317131) (lf 59930564993069) (lf 10200834072))) (node (node (node (lf 10403045515) (lf 12482773050) (lf 10403045515) (lf 10403045515)) (lf 1360113478899384334) (lf 132505178579089) (lf 8658067553)) (node (lf 12013723795) (lf 16443154581) (lf 12765570287955624935450) (lf 3473719)) (node (lf 981886983751221386) (lf 11806492703664571351088) (lf 1859683) (lf 3408241)) (node (lf 3154436103) (lf 129207314768011) (lf 9298226494919463764140) (lf 1335324))) (node (node (node (lf 25840603750411) (lf 1876032) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688745) (lf 14698569875) (lf 3326211)) (node (lf 17044108140551) (lf 35737953542169) (lf 68725718605909) (lf 3547567)) (node (lf 10671571094) (lf 1876181) (lf 196819561267238) (lf 3375485)) (node (lf 11879653513) (lf 14832771277) (lf 132506722107568) (lf 95668115193886))))) (node (node (node (node (node (lf 155659) (lf 119857371365406) (lf 155659) (lf 155659)) (lf 8560118009301034123400) (lf 44535523139655) (lf 1666395641519816786)) (node (node (lf 43433863536647) (lf 13825065027) (lf 43433863536647) (lf 43433863536647)) (lf 62126769446957) (lf 7852433491) (lf 3514795)) (node (lf 10256524826167014998022) (lf 12416614552) (lf 68725987057749) (lf 3293509)) (node (lf 18144022470673) (lf 12027628456416746422278) (lf 7584161833) (lf 3359103))) (node (node (node (lf 9597689991) (lf 14630469667) (lf 9597689991) (lf 9597689991)) (lf 129204361715851) (lf 113813011087502) (lf 7852597337)) (node (node (lf 96217938911367) (lf 15369715802) (lf 96217938911367) (lf 96217938911367)) (lf 3959857203) (lf 14564352199) (lf 3490077)) (node (lf 972878684850667656) (lf 103366643826858) (lf 1135030266232471756) (lf 3342681)) (node (lf 53328528744465) (lf 15638012103) (lf 129758144512202) (lf 113259361976336))) (node (node (node (lf 92919001391241) (lf 11677466670) (lf 92919001391241) (lf 92919001391241)) (lf 15906218155) (lf 123709085573325) (lf 139104127525053)) (node (node (lf 1204243) (lf 1876082) (lf 1204243) (lf 1204243)) (lf 7852204085) (lf 15101272277) (lf 3359023)) (node (lf 50031738707979) (lf 68723839311925) (lf 106390194929471084095537232) (lf 3457383)) (node (lf 1417385) (lf 58829174300683) (lf 110016824881924623227781164) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 12483076154) (lf 13624500363) (lf 13624500363)) (lf 96218744414351) (lf 8265082710607389065360) (lf 8657969249)) (node (lf 7748434236364146507923) (lf 170428060811286) (lf 120410684874907) (lf 3473723)) (node (lf 1302559) (lf 581699) (lf 860261) (lf 3391859)) (node (lf 92370185240710) (lf 6241755211) (lf 62129722499121) (lf 13825064988)))) (node (node (node (node (lf 1335431) (lf 128653464518686) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 12322848423588720623686) (lf 2007157)) (node (node (lf 87420906365067) (lf 16107044931) (lf 87420906365067) (lf 87420906365067)) (lf 62125695639569) (lf 7852499029) (lf 3178765)) (node (lf 10671562903) (lf 33539064487963) (lf 68725987057693) (lf 3260743)) (node (lf 35736342749209) (lf 13893165191) (lf 7584161833) (lf 3473791))) (node (node (node (lf 10134610055) (lf 1876003) (lf 10134610055) (lf 10134610055)) (lf 8633913990596238000266) (lf 53331750412361) (lf 1693423836420964440)) (node (node (lf 6420178585566483398790) (lf 138553095848026) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3959840787) (lf 1777815) (lf 3522847)) (node (lf 32437673631771) (lf 102816283967642) (lf 6376087631) (lf 3244381)) (node (lf 319523) (lf 14027399305) (lf 129207784521898) (lf 15369109520))) (node (node (node (lf 1138699) (lf 123156980039726) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 132505178595529) (lf 139104060407996)) (node (node (lf 5570224147) (lf 15704408170) (lf 5570224147) (lf 5570224147)) (lf 12148170901) (lf 14564270233) (lf 3522863)) (node (lf 102815008776331) (lf 95507501207548606221221916) (lf 106390194929469984315408416) (lf 3457387)) (node (lf 1876141) (lf 99740291233316286277107722) (lf 139104127639757) (lf 15369175064))) (node (node (node (lf 1171471) (lf 12483182650) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 63228026200147) (lf 3187075)) (node (lf 117108257235091) (lf 4362543157) (lf 120960977551514) (lf 3326269)) (node (lf 17044242358287) (lf 630857) (lf 1908965) (lf 3375481)) (node (lf 3825606697) (lf 7315529805) (lf 13577380161132188794928) (lf 1875996)))) (node (node (node (node (lf 89070240874630) (lf 11677319203) (lf 89070240874630) (lf 89070240874630)) (lf 58827831861259) (lf 114912858300615) (lf 68727329415253)) (node (node (lf 96216999387271) (lf 13825253454) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849709) (lf 16443416787) (lf 3178773)) (node (lf 1253401) (lf 1414163272303001626) (lf 123709890977997) (lf 3457359)) (node (lf 53330676293663) (lf 5973286983) (lf 59930565173291) (lf 9663905808))) (node (node (node (lf 13355901063) (lf 15704809578) (lf 13355901063) (lf 13355901063)) (lf 3020251149) (lf 53331750412305) (lf 2072701)) (node (node (lf 82209907429028706310520840) (lf 131956428636256) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 92487031319405306755432466) (lf 118761350283414) (lf 3260709)) (node (lf 50029725442059) (lf 35738222026781) (lf 53332690051161) (lf 3408225)) (node (lf 1368227) (lf 8560262142083443769480) (lf 62129722712109) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 131953073193006) (lf 2885902347) (lf 2885902347)) (lf 25841409253391) (lf 132505178595473) (lf 25636634718)) (node (node (lf 12013707411) (lf 16912449650) (lf 12013707411) (lf 12013707411)) (lf 16443187381) (lf 52233044189211) (lf 3359031)) (node (lf 120409073868939) (lf 138551150149804) (lf 15101296856) (lf 3342701)) (node (lf 3154452519) (lf 129207314800843) (lf 139104127393965) (lf 138548666662936))) (node (node (node (lf 25840603766799) (lf 14630469696) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688749) (lf 12470512450370236071954) (lf 3260675)) (node (lf 116560313385109) (lf 532537) (lf 53332555817037) (lf 3440961)) (node (lf 10551960966121102950414) (lf 1876169) (lf 7047241767) (lf 3539321)) (node (lf 12416524455) (lf 14832738507) (lf 132506990739664) (lf 16912449564)))) (node (node (node (node (lf 4764852231) (lf 524323) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 114363102478534) (lf 139104664330421)) (node (node (lf 113811198713999) (lf 13825359950) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833297) (lf 16443482325) (lf 3375385)) (node (lf 828746454143238280) (lf 103916399648923) (lf 139103322218709) (lf 3277139)) (node (lf 35736342732817) (lf 5436416009) (lf 1630362445917470762) (lf 95667175669776))) (node (node (node (lf 9740205152083657170950) (lf 1335410) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315267629) (lf 62128917192777) (lf 14020102025498824900668)) (node (node (lf 7674638247921714299016) (lf 15705350250) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 5973385241) (lf 3244331)) (node (lf 32437673615371) (lf 33539064438813) (lf 53332555800657) (lf 3539297)) (node (lf 10773348927599370633250) (lf 43435877294091) (lf 68727060930637) (lf 10939990040))) (node (node (node (lf 11476787339) (lf 12482797626) (lf 11476787339) (lf 11476787339)) (lf 1360112928808026126) (lf 132506252353737) (lf 8658067521)) (node (lf 14161207443) (lf 3825623079) (lf 12765570287405265141786) (lf 3522871)) (node (lf 85835946946058649289785356) (lf 11806492703664571351072) (lf 7718396003) (lf 3441009)) (node (lf 385063) (lf 981897982156300426) (lf 9298240007367613317292) (lf 11677319196))) (node (node (node (lf 43432789794827) (lf 15704342592) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622097) (lf 119860996235410) (lf 3350935)) (node (lf 2080579607) (lf 4362543157) (lf 51133398294557) (lf 3178821)) (node (lf 10671571086) (lf 125358554317000) (lf 196819158614054) (lf 3391869)) (node (lf 15637815465) (lf 15906513101) (lf 64329148555347) (lf 102265185058846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155906297886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 44535523139599) (lf 1666395641519816754)) (node (node (lf 43433863667727) (lf 15033172035) (lf 43433863667727) (lf 43433863667727)) (lf 62125695672337) (lf 6241853525) (lf 3547567)) (node (lf 87421443301523) (lf 12416516248) (lf 53332555767837) (lf 3342661)) (node (lf 35736342749213) (lf 13893181639) (lf 860233) (lf 3383707))) (node (node (node (lf 10134560903) (lf 14631067738) (lf 10134560903) (lf 10134560903)) (lf 129205167022219) (lf 1712209) (lf 7852597305)) (node (node (lf 113810124955783) (lf 128657491050586) (lf 113810124955783) (lf 113810124955783)) (lf 7717953587) (lf 1777875) (lf 3359007)) (node (lf 1269787) (lf 103366643826842) (lf 6510338139) (lf 3359067)) (node (lf 53330676293657) (lf 13490512009) (lf 129758144512170) (lf 119856431841296))) (node (node (node (lf 110511187435657) (lf 11677491246) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 132505178595533) (lf 139104597410012)) (node (node (lf 1812111379) (lf 16912449637) (lf 1812111379) (lf 1812111379)) (lf 7852236853) (lf 14564368537) (lf 3408175)) (node (lf 85232590957988797898440714) (lf 35738221912093) (lf 106390194929471084095537184) (lf 3359083)) (node (lf 1482921) (lf 58829979607051) (lf 139104396091627) (lf 119856968712216))) (node (node (node (lf 9887797121270329483274) (lf 15369453626) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 792729753094504590) (lf 8855378520966094717072) (lf 8657969217)) (node (lf 46732801187861) (lf 170428060712982) (lf 120960977617098) (lf 3506491)) (node (lf 18144022454295) (lf 614467) (lf 893029) (lf 3424627)) (node (lf 1384489) (lf 7315497035) (lf 62129454063665) (lf 14630469660)))) (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 12322848423588720623630) (lf 8389566579)) (node (node (lf 96216999387275) (lf 933955) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446929) (lf 6241820693) (lf 3211535)) (node (lf 10268893319) (lf 33539064422427) (lf 68725718491165) (lf 3342663)) (node (lf 53328528793625) (lf 113263121064070) (lf 132506789159081) (lf 3506559))) (node (node (node (lf 11208351879) (lf 1335397) (lf 11208351879) (lf 11208351879)) (lf 8633913991695749628042) (lf 62127843434569) (lf 1693423836420964408)) (node (node (lf 7600770206283894702214) (lf 15033213024) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7718002739) (lf 1728711) (lf 3178789)) (node (lf 50029859676187) (lf 1548349) (lf 6376087583) (lf 3293533)) (node (lf 352291) (lf 15638143177) (lf 1941613) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 11677769774) (lf 1812062219) (lf 1812062219)) (lf 26941189349415) (lf 114912858284177) (lf 1139544861982818492)) (node (node (lf 3422773267) (lf 138554169589866) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 123709622493337) (lf 3211569)) (node (lf 120407194820747) (lf 95509714816837451367415836) (lf 123709890961617) (lf 3178861)) (node (lf 1876149) (lf 120410416455883) (lf 139104127639725) (lf 128653061865496))) (node (node (node (lf 17043571204107) (lf 138550948364346) (lf 17043571204107) (lf 17043571204107)) (lf 96218677297294) (lf 63227623530515) (lf 3195139)) (node (lf 117110136283283) (lf 466997) (lf 120410617757850) (lf 3350935)) (node (lf 10551681742394114621454) (lf 11953940565911115726914) (lf 1941733) (lf 3408249)) (node (lf 7046832169) (lf 5436448781) (lf 13577380161131920359472) (lf 15704342556)))) (node (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (lf 90067113590792198824411146) (lf 114912858300559) (lf 68727329415221)) (node (node (lf 113809185431687) (lf 15369617486) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 14295916693) (lf 3277077)) (node (lf 48932092846103) (lf 1414163272302936090) (lf 139103322218715) (lf 3490127)) (node (lf 18143888220177) (lf 7047028807) (lf 59930564976683) (lf 86871082516496))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 62127843434513) (lf 68727329366109)) (node (node (lf 114908697059465) (lf 15033319520) (lf 114908697059465) (lf 114908697059465)) (lf 102816485367955) (lf 1777753) (lf 3309861)) (node (lf 50031738724379) (lf 68723839311931) (lf 53332690051153) (lf 3440993)) (node (lf 1400995) (lf 1663051) (lf 68726792478797) (lf 10200776728))) (node (node (node (lf 5033385995) (lf 11677876270) (lf 5033385995) (lf 5033385995)) (lf 1360113478899417126) (lf 132506252353741) (lf 1056893)) (node (lf 14161191059) (lf 12685058197) (lf 12765570287955625001034) (lf 3408183)) (node (lf 837756402512576650) (lf 35738222010417) (lf 15101296848) (lf 3285391)) (node (lf 3154452519) (lf 120410416439435) (lf 9298240007368016167116) (lf 10603446300))) (node (node (node (lf 43432789811215) (lf 15033172032) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622121) (lf 14698586323) (lf 3285391)) (node (lf 1237015) (lf 466985) (lf 68725987057755) (lf 3473729)) (node (lf 10551960965571011592206) (lf 1745101) (lf 196819561496646) (lf 3187075)) (node (lf 15637749927) (lf 15906480331) (lf 132506990739632) (lf 10603487262)))) (node (node (node (node (lf 2617434119) (lf 1335360) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 936862535504150670) (lf 138554908639412)) (node (node (lf 96217938911371) (lf 138552290541646) (lf 96217938911371) (lf 96217938911371)) (lf 132503030800529) (lf 14832803989) (lf 3522841)) (node (lf 972861642219094152) (lf 103916399583387) (lf 139103322218701) (lf 3293523)) (node (lf 53328528777233) (lf 7047159881) (lf 1630362445917274154) (lf 102264245534736))) (node (node (node (lf 84122371432583) (lf 16912449571) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 53331750363153) (lf 14020102025498824769596)) (node (node (lf 936845489248256140) (lf 16107044965) (lf 936845489248256140) (lf 936845489248256140)) (lf 4094074931) (lf 6510288969) (lf 3260715)) (node (lf 50029859659787) (lf 68723570860077) (lf 53332555800609) (lf 3359079)) (node (lf 1384611) (lf 58829040082955) (lf 68727060930605) (lf 95667712540696))) (node (node (node (lf 13624270987) (lf 113262180548666) (lf 13624270987) (lf 13624270987)) (lf 97318524510375) (lf 123709085524113) (lf 1056881)) (node (lf 12013756563) (lf 3825623063) (lf 121510733439179) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 11806492703664571285536) (lf 15302680738) (lf 3457393)) (node (lf 319495) (lf 1053955576194228362) (lf 1974385) (lf 12482723868))) (node (node (node (lf 43433863536651) (lf 16107044928) (lf 43433863536651) (lf 43433863536651)) (lf 62126769446959) (lf 1744981) (lf 3416479)) (node (lf 1677910023) (lf 4362543145) (lf 68725718605901) (lf 3195205)) (node (lf 10671538318) (lf 1630279) (lf 1908841) (lf 3416479)) (node (lf 12416524425) (lf 14027432077) (lf 64329148555315) (lf 10603724830))))) (node (node (node (node (node (lf 1138823) (lf 10604027934) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 44535523106831) (lf 1666395641519685682)) (node (node (lf 81605370651179753903570950) (lf 1876035) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 35737416572945) (lf 7852466261) (lf 3383707)) (node (lf 10268893331) (lf 1531963) (lf 68725987057741) (lf 3162439)) (node (lf 53328528793629) (lf 113812943986823) (lf 860201) (lf 3408255))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 6862972516324592599178) (lf 53331750412365) (lf 7852466233)) (node (node (lf 113811198697607) (lf 131956025983066) (lf 113811198697607) (lf 113811198697607)) (lf 63225878454323) (lf 1777863) (lf 3440927)) (node (lf 17044376608787) (lf 103366643761306) (lf 6510338127) (lf 3391835)) (node (lf 53330676293649) (lf 14564335817) (lf 1062978719843958954) (lf 123154966773776))) (node (node (node (lf 900812294115631238) (lf 113261375242286) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906250925) (lf 114912858316945) (lf 139104597409980)) (node (node (lf 1812127763) (lf 16913309820) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 15101272265) (lf 3440943)) (node (lf 102815008776339) (lf 68723839311917) (lf 106390194929471084095471648) (lf 3391851)) (node (lf 1876137) (lf 99739700883462732043010058) (lf 132507057873101) (lf 123155503644696))) (node (node (node (lf 112709673787531) (lf 128655343566906) (lf 112709673787531) (lf 112709673787531)) (lf 96768768688294) (lf 8855446076609772716176) (lf 8657838145)) (node (lf 10182981059645284720658) (lf 170427658059798) (lf 990912328639266970) (lf 3522875)) (node (lf 18144022454287) (lf 680003) (lf 958565) (lf 3342709)) (node (lf 3288670247) (lf 5167996941) (lf 13577380161132188991568) (lf 15033171996)))) (node (node (node (node (lf 1335435) (lf 10604134430) (lf 1335435) (lf 1335435)) (lf 58827831894059) (lf 12322848423588720590862) (lf 7852679253)) (node (node (lf 113809185431691) (lf 119860592590926) (lf 113809185431691) (lf 113809185431691)) (lf 91882494582086001678942224) (lf 14564368595) (lf 3244303)) (node (lf 10671546515) (lf 32439015923739) (lf 105181121517887267174711324) (lf 3162443)) (node (lf 35736342749201) (lf 1646665) (lf 128108407095464) (lf 3539327))) (node (node (node (lf 13355835527) (lf 1876131) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 44535523123217) (lf 1693423836420833336)) (node (node (lf 7600842263877932630150) (lf 15369764960) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7717937171) (lf 1728663) (lf 3195173)) (node (lf 32437539397651) (lf 35738222026805) (lf 6375989279) (lf 3318163)) (node (lf 417827) (lf 14564270217) (lf 68727060930667) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 15369355310) (lf 2885804043) (lf 2885804043)) (lf 26941189349391) (lf 132506252353743) (lf 1139544861982818492)) (node (node (lf 5570453523) (lf 16107061360) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 123709622395033) (lf 3277107)) (node (lf 120409073901723) (lf 139100906021045) (lf 123709823844560) (lf 3244397)) (node (lf 1026919682631073954) (lf 129206509478091) (lf 139104396091597) (lf 131951596797976))) (node (node (node (lf 17043571204103) (lf 548928) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 63228026183699) (lf 3219847)) (node (lf 98966248267922) (lf 4362543145) (lf 1810525) (lf 3375425)) (node (lf 10551960966121102983190) (lf 1679561) (lf 2007269) (lf 3424633)) (node (lf 7046897705) (lf 7315628109) (lf 132507057856689) (lf 16107044892)))) (node (node (node (node (lf 1543626759) (lf 12482723875) (lf 1543626759) (lf 1543626759)) (lf 90068884478223274941366282) (lf 114912858267791) (lf 8389566517)) (node (node (lf 96217938927759) (lf 128656685744206) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849705) (lf 14832836821) (lf 3277079)) (node (lf 84628054252200188107210772) (lf 1414162721943142426) (lf 139103053766869) (lf 3211601)) (node (lf 35736342732825) (lf 5973352521) (lf 58830516477995) (lf 9663963152))) (node (node (node (lf 7305658333200028598407) (lf 16107462768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 62128917192781) (lf 68726792364093)) (node (node (lf 792713258540826760) (lf 138553498501216) (lf 792713258540826760) (lf 792713258540826760)) (lf 102266662445218) (lf 6510288981) (lf 3326245)) (node (lf 32437673615379) (lf 33539064504349) (lf 53332690051105) (lf 3490145)) (node (lf 1466531) (lf 50033081294923) (lf 68726792478765) (lf 86871619387416))) (node (node (node (lf 5033517067) (lf 138550143057966) (lf 5033517067) (lf 5033517067)) (lf 1360113478899417102) (lf 123709085556881) (lf 8658067569)) (node (lf 10403111059) (lf 16443220149) (lf 12765570287955625000986) (lf 3424567)) (node (lf 981871590588432522) (lf 35738221944865) (lf 15101264080) (lf 3375473)) (node (lf 335911) (lf 129206509461643) (lf 8855504637150434525356) (lf 286748))) (node (node (node (lf 43433863553039) (lf 827456) (lf 43433863553039) (lf 43433863553039)) (lf 26941189333009) (lf 14295916691) (lf 3293443)) (node (lf 17044108140563) (lf 466969) (lf 53332555816989) (lf 3522881)) (node (lf 87421510402190) (lf 1876173) (lf 196819561496614) (lf 3219847)) (node (lf 12416589993) (lf 13758980237) (lf 132506990543024) (lf 10940039198)))) (node (node (node (node (lf 4764917767) (lf 13825064995) (lf 4764917767) (lf 4764917767)) (lf 102816082649227) (lf 114363102478478) (lf 134705476960436)) (node (node (lf 113810124955787) (lf 123159932829786) (lf 113810124955787) (lf 113810124955787)) (lf 797232803100295312) (lf 16443416725) (lf 3244315)) (node (lf 972878684850667668) (lf 102816351084699) (lf 1008927827197329612) (lf 3342675)) (node (lf 53330676293661) (lf 14027399367) (lf 1630361895557480490) (lf 9664200720))) (node (node (node (lf 110510650499207) (lf 16912769148) (lf 110510650499207) (lf 110510650499207)) (lf 11879686315) (lf 62128917192721) (lf 14020102025498287898684)) (node (node (lf 936845489248256136) (lf 16108003440) (lf 936845489248256136) (lf 936845489248256136)) (lf 4094107701) (lf 6510288921) (lf 3309867)) (node (lf 50031738740763) (lf 68723570860061) (lf 53332555735073) (lf 3408231)) (node (lf 1417379) (lf 58829979639883) (lf 110016382146554406048989228) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 119859250413626) (lf 11476885643) (lf 11476885643)) (lf 97318524510351) (lf 132505178546321) (lf 1056865)) (node (lf 14161240211) (lf 3422871575) (lf 121510733439131) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 11806492703664302850080) (lf 1876069) (lf 3482023)) (node (lf 96218610196615) (lf 1053962173263995018) (lf 62129722695761) (lf 524316))) (node (node (node (lf 25840603750407) (lf 933952) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688721) (lf 5973385299) (lf 3449251)) (node (lf 2080563219) (lf 4362543129) (lf 51133398229021) (lf 3227973)) (node (lf 87421510402190) (lf 5302198343) (lf 925801) (lf 3441021)) (node (lf 15637881001) (lf 15906611405) (lf 64329148424243) (lf 10603749406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23563d3827f1095 0x210a46bc5650b81 0x1e7a46cc27f051a 0x236646c879b04fa) (w 0x236e0d581b10aed 0x107a46ec3a706f5 0x17b246fc423073e 0x1e1439e48e191b2)) (q (w 0x23963c286a491c7 0x23a60b788e78dde 0x1bba475c7710d8d 0x12fc3e748ed8f0a) (w 0x111c20f48ef9166 0x1bde34286f691e3 0x1bcc479c7710edd 0x1dbc3b8875a91eb))) (q (q (w 0x23e6146835e91ef 0xdea47dc13f10c1 0x1e1436148fd8996 0x1dbc3b8873491ff) (w 0x1522481c5491203 0x17b2482c1930a52 0x24143ca857f051a 0x18aa3adc7350eb6)) (q (w 0x1e0c32949058afe 0x1e143b549078d0e 0x242e3c287309213 0x1cc4486c7850f05) (w 0x1524488c653121f 0x2456471876a9227 0x245e2bf89050aea 0x1e5248cc7850db9)))) (q (q (q (w 0x1cbc35a491b887e 0xdb448ec1bb0e06 0x24863408742923f 0x24343b549238af6) (w 0x1b0a492c653121b 0x2424369492791da 0x24a61e984e49213 0x24ae015805d0025)) (q (w 0x1d5a496c3f111b9 0x24c63c1892f8f0a 0x111e223844d06f5 0xda480c9010c5d) (w 0x1aaa499c4150756 0x1da43a749358d0a 0x24e62e086b1126f 0xdb42e089370dfd))) (q (q (w 0x24de110826c8b83 0xc9a49dc1db04a9 0x23fc3ab493d840a 0x250613e835e927f) (w 0x250e45384f70fdd 0x1e3a3c6c78d0ca5 0x1aae35586530d0a 0x10824a2c3330fdd)) (q (w 0x35c0bd494786fa 0x1fea4a5c17d1293 0x5f24a6c7f90442 0x68c2a4494f8212) (w 0x4fc0b84951887e 0x23862bf88e092a7 0x255629285291005 0x255444f852d1009))))) (q (q (q (q (w 0x64c0c787a692ab 0x152431485ec92af 0x1bbc398875706be 0x256e17982e092b3) (w 0xd624aec3a30b1d 0x954493895f866a 0xce431d492784fa 0x1cf230bc6550c2e)) (q (w 0x11141bd473d925e 0x9a402e85a892c3 0x63407d817292c7 0x904121864692cb) (w 0x25a648c86ee92cf 0x21cc43a85151101 0x25b62e285f292d7 0x1f943f183d30fd9))) (q (q (w 0x1554247892c92df 0x25c627584e90aa6 0x155a4b9c5c50b45 0x1df43994975899e) (w 0x113c2ab47338ef6 0x25e6085817892ef 0x1fe24bdc10b02f9 0x2a40bd497d92f2)) (q (w 0x1324085811c92ff 0x260e34387789303 0x132e08584cb0239 0x1c4a4c2c7390e6d) (w 0x116c2ab47138ebe 0x1c5639c8714930f 0x1bc24c4c67f0dad 0x1c924c5c77b0efa)))) (q (q (q (w 0x1a0c37247258f0a 0x26363be86de8dcb 0x4a372c6e50e51 0x20fc009498f904a) (w 0x264e40e80129323 0x4a4cac8290025 0x11241bd49979032 0x155c28e851b1333)) (q (w 0x11e4009499b8aa6 0x26662898998933b 0x194a4cfc4c90aa5 0x110c2aa47898f12) (w 0x13344d0c37b0a3a 0xdea4d1c99b099e 0x13aa4d2c51d0a36 0x23f24d3c519079a))) (q (q (w 0x2a444748fd898a 0x27c44749a99092 0x1a0436449ab931e 0x26be37a8259135b) (w 0x26c64ca809f1121 0x212a47fc8ff0ef1 0x13b24d9c8910152 0x12c4211499d933a)) (q (w 0x26de221837a936b 0x4a4dcc87910e2 0x26ee1bd882f905e 0x26f60a4814d0025) (w 0x26fe45785251145 0x270645b85251155 0xb924e1c7850da5 0x18ba484c62f1212)))))) (q (q (q (q (q (w 0x270c37749c591ea 0x1bf24e3c2e51387 0x13041b687210eee 0x15b42b786448e43) (w 0x272e49786a49393 0x19124e6c9890d4d 0x273e1bd861f07f6 0x1b244e8c75f0f15)) (q (w 0x274e12c86c98ca6 0xdea365c6850d95 0x1df43bd49d58a32 0x1aa634186a893af) (w 0x151a4ecc2f310e9 0xdea341c6830e6e 0x27c0bd47378a22 0x2a413449db8296))) (q (q (w 0xacc33a86ce93bb 0x1bec1b646cf8d66 0x15b42b7864693bf 0x231c41f81ce93c3) (w 0x6ec33d86b6907f 0xdb4160891c8cf7 0x1ade1ea84ea8583 0x5e248ec09d02f5)) (q (w 0x27960a389e3820a 0x211a4f3c09f1325 0x263a4f4c09f013a 0x27ae0a7814b028e) (w 0x21c24f6c22104cd 0x51c00949e793ce 0x8842d449ef8296 0x21d44e3836093e3)))) (q (q (q (w 0x27ce054817e938f 0x1b5249cc9390375 0xf5400949f5931a 0x2406480854a93ef) (w 0x1c9a4fcc14902f1 0x27340b647278efa 0x27f61c2842093f7 0x27fe330865f10e9)) (q (w 0x3c2475c8eb0dad 0xfcc1bd4a01893a 0x110c501c5550836 0x281e1ea84e4940b) (w 0x282619a83330fe5 0x194c1ae88ed0f05 0x21aa506c3491417 0x215a507c7f10666))) (q (q (w 0x2332508c7db0692 0x15e2509c7ed0692 0x1cf42f64a158afe 0x285e40a80128e7b) (w 0x4a50cc0d11401 0x156c4054a1b9042 0x22c250fc80f143b 0x14a445a8a218ab6)) (q (w 0x142c2a54a23943e 0x289640287d51022 0x289e4048529115d 0x28a641485290fed) (w 0x28ae3f3812d113d 0x163a516c21f04d1 0x28be2fb85f50752 0x22ca518c6ab02e5))))) (q (q (q (q (w 0x17e2519c65d0cbe 0x1d7251ac3a7075a 0x140444f4a378d02 0x16a251cc7e7116e) (w 0x176a51dc2410492 0x1d1251ec56d07f6 0x29063b58a3f8f0a 0x290e2f388f70c61)) (q (w 0xc0a522c20f0629 0xd7a181c305038a 0x26bc1af430584f6 0x12ca4d7c65104f6) (w 0x29261be8a4788d2 0xc8c19380dd0571 0x293649f85e89497 0x1b84527c7710ec9))) (q (q (w 0xcfc15683130c0a 0xfec12185d894a3 0x17e42fa826714a7 0x7440ed88b31096) (w 0x18b4170857d0afe 0x1a1c33e876b0daa 0x194430287610ec6 0x1834458855b115e)) (q (w 0xfc41ef4a55916e 0x29662108a578846 0x1d1252dc4b50965 0x17d4459492f925e) (w 0x18b252ec5ad0b5e 0x16bc2bf859b1482 0xd243f34a5f8ca2 0x298e328835914c3)))) (q (q (q (w 0x16d423f839d0e41 0x166c301862f0c5a 0x19fc3a287610ede 0x298c37786f30d0e) (w 0x22143288323040a 0x1834458855b115a 0x1d821cec26f116a 0x1e1637787218f0a)) (q (w 0x2184156895f0c0a 0xc0416382cf073a 0xba4328826f03ee 0x22d430688b10ab6) (w 0xe76181811310ea 0x16b452e81ff145d 0xba452f859b1166 0x70c1a9495f915e))) (q (q (w 0x297619182cf0602 0x15f42fc8a530be9 0x1d14343876b0c5a 0x81452f895f1166) (w 0xa84156886114ba 0x156c306839d14aa 0x22bc45b88b1116a 0x17d21cec2e90ca2)) (q (w 0x53c0bc495f8b5a 0xfec2ec4a538216 0x71c0ff85f90bea 0xfec2c785f894c7) (w 0x73451785d906de 0x1082531ca630602 0x26a44478a658716 0x1082533c14f13de))))))) (q (q (q (q (q (q (w 0x544009838b014e 0x14a429389551002 0x92c293852514ce 0x223c1c58a5694cf) (w 0x295e0a789eb1352 0x15fc2f3892f0b35 0x202c50f880d0b5e 0x299c2128a57125f)) (q (w 0x194402f82290496 0x6d429485270a4a 0x19444974a69840a 0xd6c4768744925f) (w 0x16bc29c859b11db 0x287c3fe880d125e 0xc9419689791016 0x14a4174865114d2))) (q (q (w 0x11d42594539840a 0xdec47e810d0716 0x54422584450026 0x299c52b89551002) (w 0xc9402f82290496 0x7dc18081cd059e 0x14a4293852514c6 0x295e18181b5073a)) (q (w 0x14e44e08a531021 0xc0c1ce852914ae 0x70c0e483008a73 0x295e1f983dc94a7) (w 0x2a4533c4e909da 0x29ae12589a914d3 0x2034497809b1235 0x9ac53588111002)))) (q (q (q (w 0x7dc0f9822914c6 0x38418f8301001a 0x149429c82c70572 0x6d41ce85290a4e) (w 0x108a29cca53040a 0x200448dc4ed095a 0x24be294852712aa 0x16c497810b02fd)) (q (w 0x14e4115805f00c6 0x6d41ce830314a6 0x29b60fb829e8a73 0x22640ed820f124d) (w 0x211c42e889d112e 0xc02493c65110e2 0xae2537c1bd0382 0x29bc52e8147058e))) (q (q (w 0x29c64bd830294bb 0x2640ed89af0f49 0x149444788731352 0x4a539c06b0a4e) (w 0x249a537ca6f014a 0x28c0488a6d14c6 0x149c1748a6f1436 0x29745388059073a)) (q (w 0x1e9229cca530a72 0x21cc04c8a73034e 0xba429c8149111e 0x29c41ce85270a4a) (w 0x249e08781788a73 0x262e31e898b06b5 0xc0a529c50b0692 0x26ba29cc53912f2))))) (q (q (q (q (w 0x23f42594a5d83b6 0xf34536c41914c7 0x29be23c810709da 0x2543fc8a5d0f29) (w 0x179a538c06b014e 0x1d5c539c5af0afe 0x1d842258687101a 0x11a423a860306f6)) (q (w 0x43421084b3084a 0x203c30686510716 0x69c3ca4a7591fa 0x149c400809514e2) (w 0x67c5294a718a52 0x18343ea8a538ca2 0x14e440887fd101e 0xe761ce852905d2))) (q (q (w 0x1fea29cca3f0ef1 0x81415082ad0656 0x1d143b0859f0c0a 0x12fc317876b0d0e) (w 0xf540098a6f0f6e 0x149c4008651076a 0x203253bc529101e 0x10941bd844b14e6)) (q (w 0x1d5a539c65107f2 0x11d453986030e42 0x13b4275841b08d2 0x1b52539c80f0c1a) (w 0xb8453cc7630efa 0xc8a53dc2ad0c0a 0xb8419682050542 0x1b1436a863d04b6)))) (q (q (q (w 0x1d8c343867d0ef2 0x148a53ec6510ec2 0x12cc272849707f2 0x106c53e860308d2) (w 0x241c5802b02aa 0x1ac4aa80590156 0x12b4276452383b6 0x260c3b04a7394e6)) (q (w 0xcfc30289838c7a 0x1fe253ec651055a 0x4c05380950a46 0x1fec0a88a2900b2) (w 0x204440787d514fa 0xe2c211452392aa 0x148c0a9801314ff 0x289c4aa8a7302a2))) (q (q (w 0x1f5453e87fb1452 0x148e408880f0c1a 0x109425f81991201 0xe2c53a84210f6e) (w 0x183429388010ca2 0x24062858529101e 0x29d62d685f31019 0x2a06004815114ed)) (q (w 0x12ca541c50b14f9 0x1dac3184a85892e 0x13a402d8a56950f 0x21740a7832b09da) (w 0x180c15082ad08d2 0x43c0094a578c0a 0xf54545c1111513 0x233a546c4ed02fe)))))) (q (q (q (q (q (w 0x15ac4ae4a8f8bee 0x2a462b685d892bb 0x19442d7857f1485 0x53408880129487) (w 0x2a4e0be817b01ae 0x2a5616382cf0649 0x18e454bc9d70ed9 0x4444f54a998c5a)) (q (w 0x217c54dc17d02f6 0x1a1c3b08605055a 0x2a7625f862f0ed6 0x26444fcc10f13f1) (w 0x4a54fc09f014a 0x27c0528aa193f2 0x5fc2578a8c9547 0x76c135884a951b))) (q (q (w 0x25a41894aa583a2 0x69c4d74aa786b6 0x96c47582e0935f 0x8a2475c2ad041e) (w 0xc941958aa98482 0x27c05289ef1557 0xcac02d8aa8955b 0x14ac44f4aa9864a)) (q (w 0x2ab40a78aaf9122 0x19a2558c8291552 0x143568ab38eea 0x8241088ab58376) (w 0x2ae62be862c956f 0x1e9c0c18a5d10e9 0x22443f38995012a 0x20144aa852f02a2)))) (q (q (q (w 0x218455480591562 0x1ac41488b511d6 0x18ba558c2a10496 0xef41b684b90c1e) (w 0x1408182110b3e 0x19d437d866d0d2e 0x1c24385866b0cde 0xe5400f83830e0e)) (q (w 0x15dc2bd856306c6 0x1d1c36b874105ca 0x1a1c33e867f0ed6 0x194436186c50d8e) (w 0xef62ad85290a4e 0x21743fd80990f39 0x27ac04887a48973 0x254009466f829e))) (q (q (w 0x28a4400879502a2 0xcac02c866f12aa 0x14a429385250972 0x2ac00a8ab68973) (w 0x21ca337c24b0ffe 0xcac02c866f029e 0x19be10282a1035e 0x217c3fd88191545)) (q (w 0x14a4293852510ba 0x201c55688928ceb 0x9dc33a866f105a 0x81425c80b1135e) (w 0xa941de825b04b2 0x92c03588eb055e 0x149c29282a1035e 0x2a8c45444b98a52))))) (q (q (q (q (w 0x19be41d880f1136 0x149429385290972 0x2ab443344b99562 0x14a415688971016) (w 0x22c441988cb0a4e 0x12e6150824b0972 0x22d234bc4bf0c5d 0x1b1c12c826f14aa)) (q (w 0x12e417086d70cfe 0x10542fc470b80d6 0xae406c817894ab 0xcac19381b70592) (w 0x295a556c0a513d6 0x226c447860d0ab6 0x19f43b18aad113a 0x149c29282050daa))) (q (q (w 0x19fc363825b0e16 0x1ac25c82e10dae 0x225c55188a494af 0x2ab629385251066) (w 0x2ab41078a570ce9 0x1b5c33f86c704b6 0x1c2c03584b905c2 0x203c306860494af)) (q (w 0x14a452b8811143e 0x1b5433e87630e16 0x19d225cc4b905c2 0x142c53e85231502) (w 0x28430680130faa 0x202c3fc880f014e 0x149c29488011022 0x148e5148a2712aa)))) (q (q (q (w 0x36431e832d0649 0x12d434384b30ef2 0x3ec17289090da6 0x13b43e384ef0832) (w 0x19440a88a6f09d2 0x14bc44888b50c1a 0x1df43b1470b88f2 0x1c2c53d886094af)) (q (w 0x224405380a1132a 0x201445a852f0c1a 0x288c29188b71096 0x1c2e25c8955144e) (w 0x52453dc47914cd 0x274051889f132a 0x26cc42584010a56 0x52423c8a6a9367))) (q (q (w 0x26a442380a31436 0x20545504a6b93d2 0x29ac40ac0a9014a 0x149429389a913d2) (w 0x12e43858a819366 0x181453c82e28973 0x17642fb88b28e17 0x81412f824114be)) (q (w 0xab443083250656 0x105407d870b0542 0x29bc27687c7079a 0x22dc30688b1144e) (w 0x29c4ca8479116a 0x201429788910142 0x255451185231096 0x297e25c81db1502)))))))) (q (q (q (q (q (q (q (w 0x5443f38a5110c1 0x2844ca8a5f024a 0x14bc3068891014e 0x22dc4258805116a) (w 0x2a044aa8a230a46 0x96a25cc4b903b6 0xbdc3e34523841e 0x12e252fc97914a3)) (q (w 0x29ac4004a7993b2 0x2a060a4899294d7 0x1f8a550c0590ffa 0x53c05286751506) (w 0x14a455087fd0a4e 0x21cc53c84b905e6 0x12e41798a790a4a 0x2a8c4bc87ba8ceb))) (q (q (w 0x25e43e14aa19436 0x249c4d58aa1013e 0x29cc53789f69543 0x289c51488010f6e) (w 0x48a4fbcaa112aa 0x29cc1e68ab191fa 0x255451388010f6e 0x5e42ad85290a4e)) (q (w 0x19d44fb80230056 0x14a42938525073a 0x156c25c82f714f2 0x12e654f889c873b) (w 0x149c1ce89c11022 0x27021ceca790a52 0xbcc43d44b98972 0x2294551880a8ceb)))) (q (q (q (w 0x12e24fbc833112e 0x183440844b98c1a 0xe7425cc4b914e7 0x1494293852913ee) (w 0x149c292866f14f2 0x121ceca790a52 0xb92334c66b0cd2 0x275c3ac466b85ee)) (q (w 0x27de01984208cdf 0x265253cc60d0c0d 0x8fc1154a9f8292 0x2aee3be86c49547) (w 0x9b44254abd8dbe 0x9b4551826a957f 0x6cc0da826c9547 0xc52551caa31583))) (q (q (w 0x194419a835b12d2 0x7860d981e092d3 0x20642ad860d1505 0x4c419883b0fb2) (w 0xcac541c991132a 0x43c00781b5036e 0xe740bf8a8d0222 0x2b0e0058a92951b)) (q (w 0x5340a781491506 0x210a541c39d151a 0xbcc5294a8d85e6 0x183429388710fc6) (w 0x22d4293889a94a7 0x227429388b6958b 0x2b260a784e8958f 0x294c565c8291525))))) (q (q (q (q (w 0x18c2764a53958a 0x2a0c5298ac6959b 0x149c4474a53873a 0x2a72541caaf0a4a) (w 0x19444bd87c505ee 0x156c29288a90c1a 0x2a7629288a51152 0xc4a557c33510e9)) (q (w 0x1b84557863d09a6 0x1d94343867f0ef2 0x194415686050ec2 0x270454e8a3889a7) (w 0x1c2a567c39d14a6 0x22d40bf80f514be 0x108422283de8e17 0x27bc0a5838b0846))) (q (q (w 0x18e42d788b30e16 0x1d843438779159e 0x218441486510c0a 0x22c42ad860d09a6) (w 0x2a0c54e88b5113e 0x1c2e1ce8a531382 0x52c52fc38b14b1 0x18c4ca4acf93de)) (q (w 0x12c4088810f0846 0xa84567817f0656 0x183426988610e16 0x22c445a889f0ab6) (w 0x27045418a9d1052 0x167a269c39d14a6 0x81431e85398a72 0x1944192832b065a)))) (q (q (q (w 0x167c196893c8e17 0x19fc3bc87490c7a 0x18143b087650d0e 0x13bc1da870b0542) (w 0x1c2e32884e909da 0x112c2cc85af1165 0xf3433f837b0e92 0x108c2108765076a)) (q (w 0x11a425684750c06 0x18ba49ec8b50c1a 0x294625a88fd14a2 0x5b413680731095) (w 0x2afa529c0f50062 0x5b4484807303a2 0x23f43e380fb05ee 0x194452984b3096a))) (q (q (w 0x5b629788910716 0x212c484c1db05c9 0xc43e3826d05ee 0x294425980f5021a) (w 0x1a1c33f876b0dae 0x60c0b686a50d4e 0x16bc45984530f4e 0x19442cf8599040a)) (q (w 0xed421088b50c1a 0x14bc448838b0846 0x9bc1af887482db 0xbdc0c082e5154a) (w 0x12cc07a810d0f8e 0x1bbc3b586d514a2 0x1d143a386870cfa 0xe2c21183cd02da)))))) (q (q (q (q (q (w 0x5440a987e7132a 0x1834328870b024a 0x14bc448893d116a 0x494557831282db) (w 0x1a9645a8861055a 0x13a42778aaf0c79 0xf3421146a78ca2 0x1b8435286a694a7)) (q (w 0x1d94343867f0ef2 0x218415686050ec2 0x14bc448893d02da 0x22c445a88050c1a) (w 0x289c4aa839d116e 0x152a0b6c4d31446 0x19fc28581990e6a 0xbdc317876f0faa))) (q (q (w 0xf3421288fd0f6e 0x12d425384230842 0x200451389550ca2 0x14a4407860d0a4e) (w 0xcb4285863c8d4b 0xab43fd83230faa 0x1a9e29486510542 0x7440ed826d0ff1)) (q (w 0x3d41be84b28e6b 0x1b5439f82e70af6 0x18143b1867d0e6a 0x14a4407860d0d4e) (w 0x54419f87fa8d4f 0x13bc009863d0faa 0x24bc272838b00be 0x8142cf83b50846)))) (q (q (q (w 0x19443a4877f0d4e 0x149c4008a2912aa 0x1a94294880f0c1a 0x240417b87b68d4f) (w 0x108c25983cd021a 0x54c00987d50716 0xab43fd870b02a2 0x1a9c33f87650c0a)) (q (w 0x20045148a2712aa 0x14a4407860d0a4e 0x16bc40646a58d4a 0xdec3a4844b0b32) (w 0x1d941da83cd0cfe 0x11d430184230842 0x18343528469095a 0x2004408880b101e))) (q (q (w 0x288c0b685270a52 0xe742698955144e 0x14d42998a2482db 0x1cc43bc86390a6e) (w 0x203c408860d0ca2 0x25541e985a30b5a 0x14a42ae85271002 0xe760b68a271452)) (q (w 0x176c269c44b06f5 0x12b423a83ff0836 0x4a299c4ed09d6 0xc5a29ac02b01ae) (w 0x76c12d4537855a 0x1b7429b894d0d4b 0x1ac1ce86870d86 0x14cc0928205101e))))) (q (q (q (q (w 0x15742d185ab0486 0x20040b683d31452 0x255451385290a4e 0x1a1634286e6873b) (w 0x1fec353c7810a6e 0x4c27781510c72 0x108c256838b09ca 0x14cc092839d00be)) (q (w 0x18342d68243040a 0x157440785a30b56 0x28a4400881107a6 0x5b43288955144e) (w 0x18f21cec5290a4e 0x142c19f86e78c1a 0x4c53f8ac70fc6 0xe7429386510292))) (q (q (w 0x18ec19f87e48e6b 0x15742d1860d0b5a 0x194439a89bf1382 0x18f239ac52502da) (w 0x1cfe328850b067e 0x1f923a4c11102f9 0x2704306876f8e7e 0x1b7434387790a4a)) (q (w 0x1f8c306873e8eff 0x1cd43bf83d3158e 0x6d4293816d00be 0x1cd636e86870ef2) (w 0x1cd639a817b0739 0x1dfe03586a51351 0x211c17b80a31541 0x181c23484ed07a6)))) (q (q (q (w 0x149c292816d0972 0x267225cc39d0a52 0x5e2480c3d3014a 0xab425c82e301ea) (w 0x1b8433f87650daa 0x19f436287350efe 0x149429382050dbe 0x29442344b9873a)) (q (w 0x12e40a480130146 0x1cd43bf805b036a 0x81436f867d0d8a 0x1a941ce85250a4e) (w 0x1b7c33e86c5040a 0x1a5a25cc73500d6 0x25e43e1869785ee 0xac0878a1a8e6b))) (q (q (w 0x5b402d890102f2 0x24061ce81b50a4e 0x43c2578acd0025 0xe74480817f0222) (w 0x2945444901836a 0x2a0c0bd817900b6 0x4940da839d1202 0x12e610284b90a6e)) (q (w 0x4c1e980a514fd 0x53c02f814910ba 0xe74293816d1202 0x2a6a480c1b50972) (w 0x24be29289eb014a 0xb9449ec0f502fd 0x1a1c36186d30efe 0x1f1417b86970ed6))))))) (q (q (q (q (q (q (w 0x21240ed892f12f2 0x2a0c42f860d0442 0x194425c89011382 0xe74293852502da) (w 0x2a453f44b9840a 0x17c0a482270026 0x168c1218533029e 0x226c461855d07a6)) (q (w 0x6d41ce852702da 0x149425c88a90972 0xf4c2ae85aa8973 0x1dfe44d88c31076) (w 0x22a2480c1db0af5 0x149c292816d0efe 0x15a42ae477f8972 0x1db439a494d8372))) (q (q (w 0x13bc31c877b0cfa 0x16b4328847909d2 0x2b1c293860d0b4a 0xe744a685ab07a6) (w 0x1cd63bf816d0972 0x208439a892b02f1 0x25342d583d30a4e 0x5fc0b684b9073a)) (q (w 0x149c1e988211516 0x12e44a685ab07b2 0x1de239ac39d02da 0x2676189892b9232) (w 0x1f8c156833f0e7e 0x1cd4092814f10ba 0x16ac1e98ac70c1a 0xe74293816d129a)))) (q (q (q (w 0x25ea39ac77f0972 0x1a5c23487c514da 0x19f43b0876d0c0e 0x19443bc877b0d0e) (w 0x24bc42f82ad0c1a 0x2940be473f8a4a 0x217c39f876e8edb 0x2094545860d125e)) (q (w 0xf5c54581790a4a 0x15742d285ab07ea 0x26fc4e08a83104a 0xe7425c877f0e6a) (w 0x21821cec16d0a4a 0x12e615082ad0656 0x108a39ac17912a9 0x43c54589b107ae))) (q (q (w 0x100441484b10222 0x17c03085aa8e7f 0xcfc4ce863c8edf 0x21841568a390fce) (w 0x22dc414865113de 0x5f23bfc12512aa 0xe740b689550e7e 0x1cd43bf80a51506)) (q (w 0x2a0c45a860d0e7e 0xe7445b816d12aa 0x12cc0178a928e6b 0x11a427283d114a2) (w 0x1d9431e860709de 0x1a1c33f876b0ef2 0xab418986dd0dc2 0x22bc414816d0ca2))))) (q (q (q (q (w 0x22d439a839d116e 0xf4c21146dd873a 0x53408889948dc3 0x1d961ce87350292) (w 0x1b743bfc60d1169 0x1f9c4ca833f0eca 0x53c0a4814d10c2 0x49439a839d116e)) (q (w 0x218435386388dbb 0x2654272815109de 0x494328838b095a 0x1dbc45a88b70efe) (w 0x168c2d685ab040a 0x2014297889107a6 0x1b741ce894d0e6a 0x2a1427246a782da))) (q (q (w 0x28f4225837b08ea 0x108c20d853507f6 0x16ac2d182430d4e 0x2534448876f07a6) (w 0x5b436e88050a5e 0x1cd41ce88af1052 0x168c12185328a6b 0x14ce4a683d30b56)) (q (w 0x5e225cc4b91169 0x1b7641486a79516 0x14cc448852f100a 0x5b445787350a6a) (w 0x1742d54765873a 0x25343b2877f80b6 0x14bc448476582da 0x22bc0b688050a66)))) (q (q (q (w 0x14ce29a8735073a 0x1cd4497c4af09d9 0x14d43b2853302fe 0x26741ec8a8a933b) (w 0x14d43b2853302fe 0x5b41ce88290e6a 0xe76179835e82db 0x14ce21f827f0bd9)) (q (w 0x18c229ac2f3135d 0x208435347358afe 0x1d961e983d90a4e 0x22cc4cec5c50b49) (w 0x96412d88d5040a 0xb8436b867f0d8e 0x26be0b6884b03b6 0x1b724e0c6810de9))) (q (q (w 0x5e236ec3d90eca 0x1d9636e8a830e7e 0x15fc13785f9114d 0x1b1c31882590afa) (w 0x1b5c343867f0ed6 0x20943534a258da6 0x2a0c1eb87650a4a 0x14a440046a78dba)) (q (w 0x14bc40246dd8a4e 0xf4c36ec6dd1122 0x23f43e3476592aa 0xbc4d784b305ee) (w 0x253403580910146 0xf444148a8b115e 0x1840a4899509c6 0x1a9c0a78861055a)))))) (q (q (q (q (q (w 0x1912528c8b50eca 0xccc5534a6d8c16 0x29445494a858ca2 0x9a2528c7651052) (w 0x27043ae4a898442 0x27bc15688608ebb 0x2a404c80a5135e 0x22d44a6817d00d6)) (q (w 0x1a9c03088291516 0x27645288a830eca 0x37c53187c49383 0x10644df898f05ee) (w 0x1841e983cf014a 0x270429287650d4e 0x1f0c0118ab094a3 0xf440a482f70026))) (q (q (w 0x5f45288a83112a 0x1d9435380611516 0x294617489c10a4e 0x208641083d31049) (w 0x12cc17084b51449 0x76c42f80df055a 0x22a44d489eb131e 0xf4c05284150832)) (q (w 0x5f40358a510ca2 0x149429388211516 0x1d9435380611382 0x67452e8870944b) (w 0x24405187a3108e 0x2a0c0a480130fc6 0x29440be806b144a 0x149429388211516)))) (q (q (q (w 0x1d9435380611382 0x182c19686488d4f 0x1b7c34b83130ecb 0x1b54343867d0ed6) (w 0x1912410c6510da6 0xab454249c18b8a 0x1edc29487c6944b 0x298e17987fc94a3)) (q (w 0x4a54dc9d90a52 0x53c0a482270146 0x2a4c02d8a8b02f2 0x16ac2d181b50b9a) (w 0xab43044a9d929a 0x5b454e8a9a9543 0x6e42ae4aa58d4e 0x149417988728abb))) (q (q (w 0x89a552caa513b2 0x5f405280a913d6 0x2a9e0da805f1516 0x5ec0bc809f1515) (w 0x255429281b5154e 0x168c2e685ab1506 0x5b435389bf0aba 0x2a44f78226954f)) (q (w 0x5e40be805f014a 0x2554553873f155f 0x17342d581b51506 0x1a9c4df855d0b46) (w 0x6d4557473f82da 0x107c1c28466954f 0x145c4ea44678846 0x95a557c4e513ab))))) (q (q (q (q (w 0x194442588d5149a 0x54423c84ec91ab 0x2541138013149b 0xdea558c05b0136) (w 0xe142e584e50a2e 0x157421185a3095a 0x1a9c0b68a270dba 0x1a9c0b68a9d0e7e)) (q (w 0x2a740b64abf8e7e 0x1ff254ec73f0d4e 0x26bc538c52914e2 0x29c11383250542) (w 0x11e43218ab10026 0x1cfc55284ed09d6 0x16c36e8a2900d6 0x168c2e68abf0b56))) (q (q (w 0x1a9c54e8a270aba 0x15fc46a49af82da 0x2540538a711166 0x81436e806b154a) (w 0x17142d68abf0b56 0x2a74513855d0b46 0x4a46ac16d0d4e 0xe9c2594aa59452)) (q (w 0xdec1c2841b1563 0x35c2728517158f 0x26bc46a8aa508f2 0x16ac2d1805b0b96) (w 0x2a7451386dd0aba 0x5b4353873f157e 0x72430f89668d4f 0x54428b822b0e7f)))) (q (q (q (w 0x187a46ac4ed09ca 0x12cc0e489670932 0x11e40a880d70456 0xc642eb8646935f) (w 0x2a7625980e3146a 0x167c54d819f11d9 0x14a440587d50ffa 0x2afe3538a230ca2)) (q (w 0x25ac2cf895711d9 0x2afc45889d9100a 0x13443198651065a 0x25540b686a71446) (w 0xad430f8a9c959b 0x2b3419280d901a6 0x8ac114809b04be 0x13a428b837b0e7e))) (q (q (w 0xed41e68419135e 0x1a9c0b6820511aa 0x11e436e8a29144e 0x76c4e348d592aa) (w 0x9bc4e3c0fb0302 0x276440287e71096 0x2b3455f809b0182 0x1b7420a83b50ca2)) (q (w 0x271c4254a9d865a 0x19444ec88050fce 0x76c1de8258938f 0x202c40787f91536) (w 0x30413789c70a52 0x30c03586a70156 0x2a740d6832d082a 0xcac06c84b3075e))))))))) (q (q (q (q (q (q (q (q (w 0x1a428b837b0832 0x29440b683cd06a2 0xc9c36e8a2714de 0x11e40a884e911aa) (w 0x1d6a060c955154a 0x15fc21f863111e6 0x20343ca87fd1536 0xb8a1dec6510a52)) (q (w 0x255c07d835b1386 0xef44ec880512d6 0xeb42f980c10136 0x190c1bd84b3096a) (w 0x145c15080d9065a 0x13a4195832714a2 0x18cc328815114de 0x11e42688a2702da))) (q (q (w 0x25541e68aa511aa 0x30636e8419082a 0xbdc07d89fb05c5 0x23f408384b2877b) (w 0xef609583bc8eb7 0x21843f384b90302 0x15f41d944b9900a 0x1dac08c86310072)) (q (w 0xb8c36986870d36 0xbdc25f819d055a 0x203c3ea87950ff6 0x145c1bd84b90a52) (w 0x12cc07a80d709d2 0x1d6c528816d0ca2 0xe6513895508f2 0x152c2cc843f14e9)))) (q (q (q (w 0x1a1c33e87310e8e 0x14a432886d30daa 0x1bbc1af87fc8767 0x12e613785290ca2) (w 0x6ec38c87750d59 0x167c304820b08e2 0x12e434387450ec2 0xb840e881d704ce)) (q (w 0x183c1bd83ad0766 0x29dc27785170c22 0x12d41da84d109d2 0x6743ff87f5100e) (w 0x14a440782ad0faa 0x49454287fc8767 0xbdc0ce82ad0766 0x203c3ea87950ff6))) (q (q (w 0x288c51385291016 0xf340b68a290d4e 0x1b7404d841512aa 0x60415683bc8767) (w 0x22d440288610fce 0x1ac52883b3077b 0x12e60ed88ea8767 0x1fe404d83b30071)) (q (w 0x203c3fd82f70972 0x29441de85291016 0x105420c80c10eb6 0x1b7451386a7079a) (w 0x11e446a80c300d6 0x2b1a01cc955154a 0x139406b85170a32 0x2a9423c803909da))))) (q (q (q (q (w 0x1b74513895502da 0x145c28c88dc8073 0x12e2060c4e50836 0x203c3fd87f905ee) (w 0xece1de85291016 0x7241648229064d 0x13841d98aab0572 0xef651489550d4e)) (q (w 0xc8c52582cd0c91 0x201417b8a708a97 0x271c13d88748d37 0x1a6c294884b0f4e) (w 0x1b740538095065a 0x152c12182288d37 0x1a9c34d87458c96 0x23f452883bd1452))) (q (q (w 0x289c1c580c1079a 0x2436e80a702da 0x2554252806b0072 0x29441de84e902aa) (w 0x129406083cd11fa 0x1ac513895502da 0xe4053838b0012 0x2aec3b140c18dba)) (q (w 0xab410786090d4a 0x203c3fd87f902ab 0x55442543bd9016 0x14a445888b510c2) (w 0x2ada0aaca23077a 0xb8413b80ff05da 0x1b54352825905ce 0x18243b1867d0d8a)))) (q (q (q (w 0xd440e7427783b6 0x2adc19181e5069e 0x16b453643bd840a 0x1d8c2cd869b8c06) (w 0x1a94362867d0e8e 0xabc55484df077a 0x1e9c13b82a1054a 0x22b445888b51096)) (q (w 0x5b42948827110a 0x288c5148a2712aa 0x11a40aa8095002a 0xac1c580c10966) (w 0x1ac36e8039014e 0x1cfc11440c18d4e 0xef629a87fc84ef 0x20143ca87f903b6))) (q (q (w 0xe404a80a70182 0xae201cc06b0dba 0x2aa419380c1869e 0x13b423481550a6b) (w 0x16402d80a100ba 0x5b40358039001a 0x1b7451489550d4e 0x9dc060854a8073)) (q (w 0xf5427184dd1556 0x12b423c84750846 0xe1455884208183 0xae428b80d906f6) (w 0x5564d3832b09d2 0xdec322844b0bad 0x434077454b8c3e 0x1e52077c4b30942)))))) (q (q (q (q (q (w 0x29721dec529077a 0x20143d388750312 0x1fe21dec1db077a 0xef2250c84b0a52) (w 0x68c47643bd9536 0x202c3ca87fd0b32 0x1e9a3b0c6510a52 0x1d84402876380e6)) (q (w 0x3bc47e8a51077a 0x19142d685d708a6 0xf342a583b51446 0xe2c21089550846) (w 0x1a9c51386dd0072 0x271a077ca9b02da 0x15f4101826f0d2e 0x1a043b587430aee))) (q (q (w 0xc0c36986d90d0e 0xc401282e514a2 0x126425980f5021a 0x152c54d80ef0c16) (w 0x108c21083cd09c2 0x5540a88aa50716 0xd3c1a881cf0452 0x76c5118651065a)) (q (w 0x1b7401c80c10942 0x1a9c4aa8a271452 0x182c324402582da 0x54427440ef89de) (w 0xdec552851702ab 0x10841e683850716 0x289c4aa816d083e 0x2a92101c0390dba)))) (q (q (q (w 0x23f43ad84b3021a 0x289c4aa83cd0826 0xe2c55243038dba 0x2554276842302a2) (w 0x9da1dec0390dba 0x1d8627483270a2e 0xef43b084e10e89 0x1b7401c80c1004a)) (q (w 0x1a9c4aa8a271452 0xf54276402582da 0x5b4060802502a6 0x28a451389550d4e) (w 0x281a012c0390dba 0x108c256838513aa 0xe144ea40c187aa 0x23221dec42309ca))) (q (q (w 0x16642bb87458afe 0x19f434087470e86 0x16b417286d50db2 0x72430f86471536) (w 0x1a9c5118a2702da 0x22c4294880a8ec3 0x83c34b886091ab 0x19f43b587470b3e)) (q (w 0xb9436986d50d0e 0x175c323860b1536 0x288c0b686510ec2 0x12840ed86a711aa) (w 0x108422583b5004a 0x289c1bd8039070a 0x294436e8955079a 0x19ac4fa83108dab))))) (q (q (q (q (w 0x203c3fd82ad041e 0x19ac29487628cd7 0xecc07a86d5065a 0x24b42268a510966) (w 0xdec1c284210606 0x1a9c46a80c10a2e 0xf3401284a103b6 0x5b45138039077a)) (q (w 0x1d2a181c6dd12aa 0x19ae37183b38ebe 0x1b5610785370b3e 0x1fea3afc8b510c2) (w 0x1d7c294880f0daa 0xed418184e9024a 0x289c4aa816d077a 0x235401c8a230dba))) (q (q (w 0x9601284a10d4e 0x7840e181c50a95 0xf3426e837b1266 0x11d42118421154a) (w 0x9425784ad08f2 0x1b7401c80c10d4e 0x960b68955144e 0x78632582d70c89)) (q (w 0xdec225854b0bae 0x9a412386448607 0xc0c0e4873f0c3e 0x11d426e83038842) (w 0xc0a250c3cd095a 0x9a2181c37b070a 0x9a22a5c243048e 0x192c3afc241048a)))) (q (q (q (w 0xc74136454b8a96 0x35c55280311546 0x192c32284990966 0x1b7401c80c10d4e) (w 0x13a4012816d144e 0x1264259476192aa 0x2a9418e80310c92 0x9a413589af0456)) (q (w 0x104c3b085d70be2 0x128427480c11452 0x1b744aa83cd0606 0x942a586a7144e) (w 0x9a2181c16d0072 0x8ac0f1876183e2 0x1084101838b1546 0x304514854b0606))) (q (q (w 0x1b7401c80250942 0x5b43538955144e 0x7c401881e28407 0x187a0f8c26904da) (w 0xc943238303859a 0x1cfc2eb822b159a 0x113425981f1040a 0xe14210892d0896)) (q (w 0x80c28b84e106f6 0x1a9c1da83cd0942 0x1b7401c80c11452 0x940b68955144e) (w 0x108c25683bc804b 0x289c36e8039004a 0x2092012c16d12aa 0x9b201cc8290a4a))))))) (q (q (q (q (q (q (w 0x5f2101caa300be 0x187a250c0250962 0xfd4325864505ae 0x225427083750a97) (w 0x1a9c0b68a8307ba 0xfcc2a546dd80c2 0x5b44df83df06ea 0x2b2c012454b8d4e)) (q (w 0x209615683128ec7 0x9a434088410dc6 0x166411585f10e96 0xcb42d682490bae) (w 0x24b424c86490c8a 0x1a9c00581110966 0x2724012814f024a 0x1b7421083cd02da))) (q (q (w 0x138427187630a4e 0x12841da80610a96 0x4c5608a168dc7 0x1842a581490dc6) (w 0x206454946e3804a 0x53c09286e30daa 0xed4030854b004a 0x76c13488508dab)) (q (w 0x175c170822b0be2 0x191417b88210492 0x24b424c87cd0c92 0x2a2c15684b311fa) (w 0x1b54371c83310ce 0x940a781250d4e 0x10841e6816d1392 0x138c3b185270dba)))) (q (q (q (w 0x1284030854b09c2 0x49435386e30ab6 0x5b44e48025029e 0x149c36e8421079a) (w 0x152c27084e30ec6 0xc5236ac4a100c2 0x2154107859d0cd6 0x175c11585f104d2)) (q (w 0x191419685ad0492 0x12cc49684990c92 0x232c41d886b1516 0x940a781250d4e) (w 0x10841e6816d1392 0x138c3b185270dba 0xed4030854b09c2 0x940bd86d50942))) (q (q (w 0x19ae3be87468a97 0x286a36ac92f02fd 0x52456189950a4e 0x108c54186d5029a) (w 0x128625080250a96 0x192a2a5c44b0841 0x1a1418846dd8b5a 0x1d1e49f82568dc7)) (q (w 0x217a3a5c9270049 0x14943a5814913d6 0x5e23b1c009004a 0x243b1886113de) (w 0x1d8e012810f0022 0x14d442e852710c1 0x5b40098059013e 0x208625080250d4e))))) (q (q (q (q (w 0xe440c814f0655 0x26aa01cc025036e 0x100405289b10a4a 0x29442e48199506) (w 0x9443088210a4e 0x14d2410c0390942 0x5b440c8821029e 0xe425080250d4e)) (q (w 0x9412589270073 0x20862d685988a6b 0x1d8e12587630071 0x51c42f852510c1) (w 0x83c3b148298292 0x17e44644763840a 0x1d8c55688b091ab 0x1d8e25080250d4e))) (q (q (w 0x22a2475c5ad0be5 0x1b7c29b88b50a4a 0x52435286c50cfa 0x1ac012874b024a) (w 0x14d23a5c7630942 0x14d6012874b1052 0x1cfc3a5c49b0c95 0x72c12089670486)) (q (w 0x3400885350452 0x5b612586a702da 0x53c55481c90571 0x6d402d822d0452) (w 0x19f436286a4845b 0x14d656285370dbe 0x14d439fc12502f1 0x1ac0098111014a)))) (q (q (q (w 0x128440c822d0072 0x14d612586a7004a 0x13b4414c4af02f1 0x1284012805900ba) (w 0x25e4092853691db 0xbdc33e87bb0dbe 0x20ec35284b90d8a 0xe447685351066)) (q (w 0x1d8c0b68819045a 0x1ac01286a70496 0x1dd438c40398942 0x2052116c6fb02db) (w 0x149c53589a913d2 0x1a9c01c89b30a4a 0x96250802502c6 0x227201cc7750e1d))) (q (q (w 0x14444cc44a18c1a 0x14d62a985570973 0x285a33ec44f0a9d 0x253a352c0a50152) (w 0x194447c46a7814a 0x1b7e2fc887c8d8b 0x1c3e429827b0f5d 0x1c3a38cc24b04fa)) (q (w 0x194439a470f91b2 0x1d8e2d7863e8e6b 0x1ff443984e302fd 0x17aa40ac52f0a56) (w 0x1dc43a048198b5e 0x21c422489b88e83 0x23b602c841e8ee3 0x1f7a47cc51306f5)))))) (q (q (q (q (q (w 0x125c1bd492f867e 0x24fe054841e9267 0x106a4a7c51309c9 0x2944f34955870a) (w 0x5240bf496790e2 0x26a624885529333 0x9542bb85930bd1 0x26ae40e8a928b27)) (q (w 0x104c1c287370a9d 0x1dc239bc3cd094e 0x1cdc25984210986 0x26ac3fe852f10e2) (w 0x1ff239bc02510f2 0x1cdc439852d02fa 0x10844d487708e6f 0x1294256802510e2))) (q (q (w 0x1cde39b88150e6e 0x17cc2fb81fb0b1d 0x21c42958872902b 0x130c263837a9357) (w 0x26c61d0837a935f 0x21e41b783751409 0x155a4d9c7370832 0x21e44d989b9935e)) (q (w 0x12ca4d9c737082a 0x270e26e89bf935e 0x5e24d9c9b30049 0x1cdc40e802f137a) (w 0x14ac439852f0ffa 0x270a39bc9b310e2 0xfc42aa49c387e6 0x154a4e3c9c3137e)))) (q (q (q (w 0x270c4e389e7894a 0x14ac43a88730e6e 0x21e44d988710a4e 0x1cdc4f384e48e6f) (w 0x24542bb49b3804a 0x11dc3b8841a922b 0x149443a842312ce 0x1ff429588710e6e)) (q (w 0x271e4d988730a5a 0x271c4df84430835 0x14ac292887110ea 0x1cdc43c89b310e6) (w 0x1dc424889be938f 0x271c01283f910f2 0x1cde39b88710836 0x144c4df84df02f1))) (q (q (w 0x14ac3fe887510e6 0x21e439b852f0a4e 0x128c2724737938e 0x271e28888f88ee3) (w 0x279e39b84a70aad 0x21c43fe841702f9 0x27a6439852b0a5a 0x26ce4f387371366)) (q (w 0xfe41bd851113d1 0x21e44f3839f1366 0x21ea39bc0250e6e 0x1a6c2cc49b38ab6) (w 0x1b1c3a185928d37 0x1a1c33f86810eae 0xb9436986d70db2 0x76c32882f70afe))))) (q (q (q (q (w 0xf5c545459384fe 0x81403985ab0ffa 0x1a1c361825504b2 0x21f413f88e10eae) (w 0x1944228844f0f3e 0x25340128737103a 0x19fe21281db0496 0x4444de83d909d9)) (q (w 0x14ac3fe88731516 0x1cdc257881d0a5e 0x21c433f85568d03 0x1cdc25580250d02) (w 0x1f7c53e88588cff 0x25ac270860d0e16 0x14c439b84af09de 0x21cc43f855b004a))) (q (q (w 0x21e429a88728d03 0x1a1e39b84ab004a 0x113c3cf859310f9 0x27c3e0842108a2) (w 0x14b43fe8a8b0216 0x9407a881d0d0e 0x19fc43d87370962 0x13a434084ec8d0f)) (q (w 0x1ff44398111137a 0x1a1c438852f0a56 0x12bc40e867f10f6 0x13b44d5467f8e6e) (w 0x7c4031805f0846 0x12c440e8a8b013a 0x19fc4218737095e 0x21cc29a88708cff)))) (q (q (q (w 0x19fc3fe852d0a5e 0x1cdc43c80250956 0x14d61d9859c8957 0x18fa33fc449136d) (w 0x83c2d7825711fe 0x2a421146818ca2 0x1b0e227841a8d0f 0x228a363c7bb0025)) (q (w 0x1bea369c8950a56 0x1b5e1b680051566 0xaae15182ab1569 0x15fc0ed873d0aed) (w 0x190416b86208db3 0x190632886d88c43 0x286a0dec1bd0025 0xdea36cc98f0a56))) (q (q (w 0x22c0bd46fb88b6 0x1f0c29587c48e17 0x155c1fc85528e6f 0x1eee06b817c8e7b) (w 0x20762aa83a70aa5 0x191247fc32d0c95 0x10fc2a444998932 0x26de1e9841a9357)) (q (w 0x6ea4dec5150c91 0xfcc27446cf8d9e 0x115c2aa49e789da 0x194c486862e93d3) (w 0x15124f7c60d121b 0x1c9c3c349119222 0x27ee32984d513eb 0x2816292865909ea)))))))) (q (q (q (q (q (q (q (w 0xede1db83c10dad 0x13a4272806107b9 0xb8c4e681728783 0x196c1a4835a939b) (w 0x19844e2835a940f 0x17661ff85d8938b 0xc3e2cf830f0c11 0x5ba511c5af0b31)) (q (w 0x13341bd4a27827e 0x15f42fc4a29899e 0xd7c318826f1497 0x115437d4a5185fe) (w 0xefc09684d88df7 0x17cc12385d894bb 0xfec2d34a6b8bf2 0x29b61d3892d06f6))) (q (q (w 0x29be16682d70645 0x18c2538c12b02dd 0x240e2bf84bf1206 0x29d63c881830f69) (w 0x23b23b0c76104d9 0x172c2d148ed80c2 0x2a0e04c842094ef 0x1522542c4310bcd)) (q (w 0x1e1c3294a8b8856 0x2a6e28589109527 0x244254ec4f70fb5 0x1df43c34aa589ea) (w 0x18e43bdc6530ef6 0x1c16382836c8efb 0x1d0a3c3c7790c75 0x15fc2ba865313a2)))) (q (q (q (w 0x27c0bf474390a6 0x1e0c485854293a3 0x242e342878e8f07 0x179a554c653062e) (w 0x15fc47bc90511ee 0x1be436d4aab90a6 0x194c171878f0db7 0x2ac602e817a955b)) (q (w 0x2ace20f802f0835 0xb9a55dc33f0625 0x24944824abf8db6 0xffc1fd854e924b) (w 0x24c649886529587 0xdb2562c57f0ae9 0x19bc31c46ff8dfe 0x4fc18b466f8bce))) (q (q (w 0x253e1e8894e958f 0xdb2565c13f09b1 0xbfc3de47038e06 0x2b3e2968652959b) (w 0x194a2e0c23b0b81 0x67c3ed47838f06 0x8b6116836c95a3 0x194a394c7390e51)) (q (w 0x2494429490b9216 0x168c03183da95a7 0x242c1894ad58b4a 0x2b3c48785469217) (w 0x27d426b490f89ea 0x125c2ab49f58ca6 0x1d40b84acf8aaa 0x2b66178835e95af))))) (q (q (q (q (w 0x2b6e212845111c1 0xae230fc56f0c3d 0x6d411342b9836e 0x8ae0da822a844f) (w 0x78a114c1b50451 0x15bc30e41e38366 0xade0db82b68c3b 0x176a2ebc56d0bad)) (q (w 0x15b42ea45db8ada 0x163e2b5858e8bab 0xc0a352c09f0d49 0x126c31043038ade) (w 0x85e0d682168c43 0x1862482c65d1209 0xd941e546198ace 0xf261b283c88797))) (q (q (w 0x8621e3c365078d 0x6bc1594219835a 0x170e2b285c28567 0x11c22dfc5650b7d) (w 0xd9c239447186ce 0x8560d6821488e7 0x25921c1c3630705 0x197c34b49658a52)) (q (w 0x289e2968a268d2f 0x245a4a8c66312a1 0x2b040f849178cba 0x26ae33189aa83e3) (w 0xeda55bc1ad156d 0x149455243b786ca 0x283632d8a0c954b 0x243a13bc1b504ed)))) (q (q (q (w 0x197c481490f8a52 0x256633089589207 0x124e7c9c9139d 0x19e400246778cee) (w 0x19b633680048cf3 0x12338c6710009 0x1ab40dd40058ce6 0x1ab635781ba8ce7)) (q (w 0x6ea357c6b10375 0x1ad40dd46b18d66 0x1ace37e836c8377 0x194a1b6c70106d9) (w 0x1e2c32946b58f1e 0x1a8e39c86a28ca7 0x1c1a34ec6f90d39 0x1dd435c46f98eea))) (q (q (w 0x19b63bb866c8d73 0x1aca356c7770d59 0x1da433846b38eee 0x1abe3b486ae8ce3) (w 0x1af237ec7690dfd 0x1d5400246bd8eaa 0x1ac63aa86b0800b 0x1a621b6c75506d9)) (q (w 0x1cbc38e46998e5e 0x1c06397872c8dff 0x1c0a33bc72f0ced 0x1bb434447038e5e) (w 0x1b0637686c08d13 0x19e2375c6ed0dd5 0x6cc00946798dda 0x7060e080128367)))))) (q (q (q (q (q (w 0x4a0dcc1b90025 0x6d400941a98352 0x6de0db8012836b 0x4a0dfc1bf0025) (w 0x1fdc00946ed905a 0x1c7641d80128e0f 0x4a396c8370025 0x20cc009472f8fb2)) (q (w 0x4e3cc80128e73 0x73a005c00b039d 0x440e7400f801e 0x73e0fa895c8023) (w 0x18823aac4930605 0x197447046218ade 0x1dd632c8aa48ed3 0x106a3bbc659121d))) (q (q (w 0x163c2fc478b86fa 0x1e3e54882470386 0x4d455d4799902a 0x3c00581b68fb3) (w 0x20b6199835a8fef 0x247a419c3ff0bed 0x161c48f4837872e 0x17c114483b8b0a)) (q (w 0xc94120822891c3 0x3406f890f8656 0x2a9648386ee92bb 0x1b4255dc9310bd5) (w 0x173c40a46d18cee 0x1fe4092817a9583 0x103452e84d900d6 0x194c3c687130e52)))) (q (q (q (w 0x5c43fc4add877e 0x106c02e83de95bf 0x91c5484ae18842 0x175a571c5f30bf2) (w 0x19ea572c6490492 0x16c1144ae7868e 0x2bae552835e95d3 0x3c008800b142d)) (q (w 0x2bbe004815895db 0x13a255dc5af1575 0x2bce0928af188d2 0x5ba57ac3f109c9) (w 0x18f257bc78d0d52 0x2b6c508875913ae 0x21442d68ad51086 0x214c2bf866f0b5e))) (q (q (w 0x2154306851109de 0x213c1bd851b10ae 0x103a3acc425129a 0x1c60388adb8702) (w 0x13641dbc46f076d 0x1df257cc52b09ae 0x183456a8afb8b5a 0x211c295894d10aa)) (q (w 0x214257ec849089e 0x1f6c2778afd15ba 0x14ac212851b10ae 0x21243ac844f108e) (w 0x1d66427837b0a22 0x284457ec77b0c79 0x2bfe37b835a9423 0x1d644278acf06f5))))) (q (q (q (q (w 0x2c06552835a8eb3 0xd82581c5ad0bed 0x135a1b0c7810dee 0x2c1631e87d90bfe) (w 0x19222ffc5ff0c79 0x90c2ed4b078926 0x2c2e2d185ab1613 0x179a3acc7590aa5)) (q (w 0x16bc5554b0d8b5a 0xb40d94aab8c1a 0xdec2618758961f 0x1c0c3a84759909e) (w 0x214a588c23d0b7e 0x2440be4aab9556 0x24145208a229627 0x2142482c60d0ab6))) (q (q (w 0x2acc50b4a418b46 0x2b4a58ac4e311da 0x43450b4ad38c1a 0x130c2a94b178eb6) (w 0x16f42dd891e9633 0x5340a48a169637 0x24c649885e6963b 0x1392572cae50c89)) (q (w 0xf4c5854b1f876a 0x2c8618e82269617 0x2c1628081351609 0xd7c3aec75d0bd9) (w 0x1d763ae835c9647 0x273a592c2d70c95 0xb5c30f49cf83c2 0x2ca639e8758964f)))) (q (q (q (w 0x214c42883bf1209 0xfe42ae88150b46 0x215442783ff07e6 0x2aac5204b2b8eb2) (w 0xfc41fd84550aba 0x213c5958555084a 0x290625a875910aa 0x14742aa83fb139d)) (q (w 0x1d641ba8a4110ae 0x273e5948849108e 0x192a520c57d0be5 0x168a555c645164e) (w 0x8d42e14b2787e6 0x2cae2cf8b298b32 0x11ca576c84f15d9 0xefc4fd4b2d845a))) (q (q (w 0x1e0e2188782965f 0x1d3c595c55b1655 0xefc597846b0dfa 0x1662598ca930cd6) (w 0x171442883bf0ab6 0x2a744254b338b5a 0x21442e28814966b 0x109421584271662)) (q (w 0x213c3c689850a86 0x214c42b8845109a 0x212c42a8b350f06 0x1f6a598c849108e) (w 0x2a341af4b35830e 0x10942fb826f1086 0x2b444214b378a8e 0x10c459cc54715a3))))))) (q (q (q (w 0x1ac56d8af89677 0x1fe44be897b024a 0x2ccc59b8b350a82 0x1c544c28b3b10a6) (w 0x1e3437b87270cd6 0x204c42686b51526 0x1ef425b84bd108e 0x21544248a9d097e)) (q (w 0x150642b884b1662 0x244256dc67b0ea5 0x125c24c4af995a2 0xa7414d8aec8933) (w 0xa7624c8aaa8537 0x162c2f681eb0c59 0x2bb62bf862c8933 0x2cea598c5af0c71))) (q (q (w 0x2a7459ac78d130a 0xdbc4a68ad49677 0x171459b4b3d8b8a 0x18f411e85be966f) (w 0x215c3068b3f8c72 0x109c37e874f166e 0x21144268ad10a8e 0x275c35a86f710a6)) (w 0x214425b84bd1526 0x166f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(18,1835103),(28,3187019),(56,12322848423588720156679),(96,9335079442422489530507),(119,139100838338653),(170,990912328639144083),(182,3187027),(212,80273610948643),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(231,15637995687),(240,139104060407989),(241,11275657350),(248,96218677174414),(257,8633913992245169840270),(266,10994520702001000833034),(267,10994736874783114616842),(268,10994736881380184383498),(275,837765199746654346),(276,1053937981860438154),(277,1053944578930204810),(278,12507342888122402275394),(315,76473192193789066321682570),(333,8892141388779387756590),(334,139104060408025),(341,2028404386283890317982686632820742),(345,11289920815357093109778),(347,12483723443),(348,12081062034),(352,16617053857906804222971012032785301525),(385,16443408563),(386,96718788228417968880746513),(391,7505387856700126030729720984199195),(432,115154906977543263422382112),(438,14794739153262386675778),(449,1468216364308684806),(462,1441222253865205792),(473,3481963),(475,19109680905699008494701080303833989126),(478,76472970792326687863947406),(480,8634067138824709456076),(483,12175256455500821782538),(484,12175328513094859710474),(485,12175328519691929477130),(547,1026937277300465809),(563,72543814250580058970390670),(568,1522266157712302098),(569,1522279351851835410),(588,113652604423937924214161449),(592,1135020363647705166),(597,778304),(604,8412728729038447321295),(613,905310946544746632),(617,8892357580805304344780),(657,11142315338119445266446),(665,111225898279992692725637137),(666,1914089222441615402),(667,1414193508872699930),(668,1715930288477519914),(672,4543799555342161792243638853156910),(677,1085481323140268174),(686,1868003),(711,15638003880),(713,34156102435212852830846993),(735,13429734148749316948012),(736,2515288693821595292415957181939761),(737,13429788193594314162220),(746,1135039063399416012),(747,1080994218401956012),(748,9298226494919463903404),(749,1135039063399170220),(767,940873120095320660024565923891),(779,1711436585125765173),(780,13724936101522781667380),(782,16913440948),(783,16443408564),(784,16443482301),(800,4169405565654012395567),(809,28455207006),(820,14351864145614343323654),(821,3416427),(822,14499438098204019736582),(823,316950433269073898775002185808),(824,14647012050793696149510),(825,14315123789751604543522),(826,15704342585),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,1085491220020134095),(831,1026944424327389391),(832,20771479611372406942638275606601916430),(833,129662016957052695708565536),(834,3547451),(835,932356186829086879),(836,3350793),(843,206715971444761),(844,3318039),(845,7505387898412235848170025041674314),(846,3547417),(849,3514653),(850,932332543839166510),(851,113810125037703),(852,3514655),(853,19261292638),(854,14499591230488700059682),(855,14647165183078376472610),(856,14794739135668052885538),(857,14499591248083033849922),(858,28992077918),(859,990912328437547147),(860,3186987),(862,3285291),(864,3350827),(865,1085491219147604166),(866,96718234961208694821617681),(867,684627416971264024),(868,20335034462),(869,3547439),(871,2312442300355490579888528234397714),(872,11326598117525976858630),(873,125908712800351),(874,986399379740115086),(875,2028448957264014187361744988487686),(876,8043708237934213775455),(877,3547447),(878,139102986403949),(879,1044949474571321408),(880,1058466322848465038),(881,1950091627960090666),(882,2842939),(883,14020102025498757660732),(885,3350845),(886,80273610948709),(891,3547457),(892,3187015),(893,1085492869623087313),(894,14647165200672710262850),(895,3318099),(896,3318109),(897,14942313105852063088706),(898,15052993570294320398402),(899,711649014735487006),(901,87421510361227),(903,1080959577744744497),(905,3481935),(906,3514703),(908,1080943079768596527),(910,80273610948722),(912,3383667),(914,3383643),(915,3416411),(916,3514715),(918,1080944184179867760),(919,80273610948636),(921,3121505),(922,1693415588674338872),(923,981897978665754648),(924,1053922586415644778),(926,15101264077),(927,10671538203),(928,3449191),(929,72541969220330036088324142),(930,131957099675753),(931,1661854653933240334),(932,10671472775),(933,1139545411738575036),(938,16443400371),(940,8301953677456122576942),(941,8412661165696778182803),(942,316946806048744554688292454432),(943,103915594293390),(944,96218677321870),(945,114852675792884724251983932),(946,139102985822269),(948,1657420330048561232),(950,113810125013127),(951,129207784136843),(952,990912329109029063),(954,563003285842886688),(955,4612122917624390877215),(957,25569525854),(958,4722929496601989464156),(959,129207784038539),(961,38689795628729639025442895),(962,3039553),(963,15200693646216236204092),(964,28186771550),(965,114363102478407),(966,28723642462),(967,76171219033846934517940424),(972,76171219020332837100945608),(989,87421577486478),(1004,11585118278274758623261),(1019,8412526043962317013138),(1034,1085497267870892232),(1036,111225898334040836727767088),(1038,15101296841),(1040,1630433364417462346),(1042,1414193508939948058),(1044,14161272986),(1046,96718788228419618752167965),(1047,125903880405126),(1049,1085489020191482032),(1051,16617155289764583561958767352223170594),(1053,259997634494815537700442308642),(1055,1135006073687965820),(1130,8634121175970641477738),(1131,13429788191944845393964),(1132,95667176218673),(1133,24025825315),(1134,1026940026280878284),(1135,113813011112078),(1136,1053937981860438171),(1137,3383655),(1138,3383583),(1139,2629919),(1140,11843233051280771596310),(1141,132506722107501),(1142,114363102093451),(1143,1080987066072694873),(1144,932357836364718222),(1145,3449209),(1146,3088705),(1147,38689906381259372707381328),(1148,8412728729038447345864),(1149,8264979067335235330075),(1150,125358889861273),(1151,139104060407869),(1152,196819158614063),(1153,34155733495845923034759193),(1154,4612203994514123849802),(1155,27717009502),(1156,170428060786710),(1157,4722789854223926706202),(1158,576524530286788664),(1159,8633918497494601515146),(1160,4722803383716721393696),(1161,4722803383716452892704),(1162,207264921960486),(1163,522479685759336518),(1164,3383611),(1165,986402131404865678),(1166,96217939001483),(1167,2028448957264014187371642338213922),(1168,3481959),(1169,233652798144550),(1170,576524531561906264),(1171,10671571091),(1172,1058466873409683663),(1173,3121467),(1174,1026940026280878283),(1175,68723772203067),(1176,4722875449008146071632),(1177,1026942225639637192),(1178,3547423),(1179,1058448728514674830),(1180,2515288693821595256373964144181282),(1181,166029477404714),(1182,87421510336535),(1183,936862535503962271),(1184,96718788444595699400957984),(1185,1080983764853334109),(1186,1080925487582650427),(1187,114363101986887),(1188,87421309051022),(1189,10671513742),(1190,227),(1191,1058469622188753101),(1192,106389641527148872540037137),(1193,86441664500191847218667534),(1194,114363102478537),(1195,1008885485730537503),(1196,1020096748104649192440517230624),(1197,170428664791078),(1198,8634026588833729331347),(1199,132506721845357),(1200,8892357580805304344776),(1201,8707921645472109117579),(1202,1288082821822488590),(1203,716152614697943104),(1204,309513724207903388917081309210),(1205,995363693812990016),(1206,1139543212648366288),(1207,914289004512919580),(1208,1026944424864342170),(1209,1139543212648317130),(1210,123709018415257),(1211,132506252411087),(1212,10671571097),(1213,10671562894),(1214,783711007825838110),(1215,113811198828698),(1216,1013397337601638536),(1217,13688060632172052840508),(1218,3514721),(1219,132506252411081),(1220,3449143),(1221,316950433268979299540374323232),(1222,3416379),(1223,981864992377716826),(1224,1134987379708313724),(1225,80273610948672),(1226,1008886590141939808),(1227,837749804301860922),(1228,986375739636080782),(1229,1139536065151566031),(1230,1139543212648317098),(1231,15101296793),(1232,9335079445721360490696),(1233,1139536065151492249),(1234,1139536065151606984),(1235,1139531116141191322),(1236,123709555384531),(1237,106389641527148872540094481),(1238,3481903),(1239,125359426838732),(1240,1026940026280837319),(1241,128650578780224),(1242,113813010702478),(1243,1058466322915647686),(1244,125359426765004),(1245,7822338331537795268742),(1246,1139544861244612796),(1247,8412728722990126645398),(1248,1139544862318485724),(1249,68917073748282960053321878),(1250,4280040977605979471904),(1251,1026944424931451080),(1252,16980418780),(1253,3023135),(1254,28411823021477616710500366),(1255,68010121061590514520817710),(1256,932332544376094859),(1257,4722789847626051534862),(1258,1139536064883155144),(1259,3416445),(1260,15033172025),(1261,113812004135051),(1262,932341891634380959),(1263,14315123807345938333762),(1264,16980418748),(1265,87421510426771),(1266,102815008759955),(1267,120410617782426),(1268,123709823754385),(1269,842260551895662682),(1270,1058448728581857446),(1271,4722929496051294076984),(1272,1062978718233223343),(1273,932341340804694166),(1274,4722789871818260496410),(1275,936862532081139847),(1276,14698143891),(1277,4722789871818260496458),(1278,114363102470286),(1279,1835137),(1280,121508115685522),(1281,68917073707744516361486534),(1282,563003285842837578),(1283,11806479192865420607517),(1284,138542827675707),(1285,4722789856972772868128),(1286,4612109392529710120989),(1287,102262232326205),(1288,5111598061944130695326173193838638),(1289,1135035756071886909),(1290,196820165247014),(1291,783706608773414958),(1292,121508115734677),(1293,927821796849270862),(1294,1053929181941620766),(1295,128653464461342),(1296,1053965465825337440),(1297,13356005721448725102666),(1298,284754923422195783418427711514),(1299,10551947470165694996502),(1300,1026944424662892697),(1301,1008926169741123611),(1302,842269899086741643),(1303,1085497267870630056),(1304,4722789838828884639758),(1305,16107962497),(1306,132505715417264),(1307,3481969),(1308,1135030266030194781),(1309,129206173802669),(1310,1135039063399211180),(1311,3383659),(1312,132506990542953),(1313,37783101309055212905431096),(1314,11585037196439035699226),(1315,118760544583763),(1316,118757322809415),(1317,132505111232617),(1318,120410080764051),(1319,3449203),(1320,7626978365443625776605308049948697),(1321,986402131606552718),(1322,8892375592454631850127),(1323,3416435),(1324,8634058125027579117706),(1325,115462009700441),(1326,856686849419560108616812060701),(1327,8634058125023820988551),(1328,1008875042450710589),(1329,10603667486),(1330,114363101986951),(1331,8634062630277010899082),(1332,579422134822602597914417160330),(1333,76171219020335037466517712),(1334,71032804635589902595661994),(1335,134702725243050),(1336,86441664356061815668711446),(1337,1134993975368638494),(1338,684626310412361752),(1339,1139539913509281994),(1340,1666400589322010674),(1341,8634062628074497925258),(1342,309520072913306434920503533597),(1343,113813010628743),(1344,8080390061846948790336),(1345,936862535235395729),(1346,111225898279994892219064399),(1347,1855553422200864824),(1348,1058448728581857422),(1349,871548476862227118711013711904),(1350,11677409326),(1351,1062963873080819824),(1352,1135037413930401964),(1353,27918336094),(1354,102816753819802),(1355,3121529),(1356,38690238436163498361454648),(1357,38690238350587407785787421),(1358,783679667718283310),(1359,67707926288481080732336224),(1360,1666395090623021115),(1361,8633913992245169733770),(1362,21542994014),(1363,932339692342599830),(1364,4722789853673566847002),(1365,139104060408020),(1366,576512433108434966),(1367,9335079442422691348680),(1368,111611101790347),(1369,114363102478471),(1370,2028404384168011861222355525255174),(1371,2170465435547780508135207559380998),(1372,1693481561586827320),(1373,38690238422652149052342320),(1374,2580783),(1375,238047623168022),(1376,9335137994165515296968),(1377,130307229155533),(1378,196820165476422),(1379,11584965138294637936671),(1380,990912328639144095),(1381,104575551798932479471476767),(1382,783709902408720430),(1383,15101239504),(1384,95664021553185),(1385,594263811853065264371973423150),(1386,8707921672962785788108),(1387,86441664446133808216096785),(1388,11806492703663765848089),(1389,13466573562360965169186),(1390,28913305321698769207915172537695584285),(1391,708154296573985244559505047566),(1392,8634058125577939419334),(1393,9298244509318241714380),(1394,9335151511563212128460),(1395,1012672734756945604285477224482),(1396,1053937981860438159),(1397,4722789856972504432672),(1398,1693423836421038136),(1399,981886983751155847),(1400,120960977158227),(1401,120960976576539),(1402,990912328639324365),(1403,4722789838828884672534),(1404,52592995956620085821112366),(1405,8744333220417893023836),(1406,4722929496601049923644),(1407,15975456864322930016288),(1408,4722789856972772933664),(1409,132505111232621),(1410,517286693199637728055689100903967571271709),(1411,1139531666299707580),(1412,1135039063399170219),(1413,76171182131347190535807180),(1414,13577871061738245128272),(1415,91819019985034),(1416,2271899778577775247328590166507581),(1417,87421241925767),(1418,542281515718759107548736012334),(1419,4624909386111603211085165754400814),(1420,15101296853),(1421,20771479616325677961960456857401491490),(1422,8080457618041523453998),(1423,120960977616971),(1424,6973652980766849851530),(1425,316946806048744554688024018976),(1426,1139545411738632373),(1427,1062978719844114637),(1428,7383693401798483610300883088785451),(1429,901329760961742469883822178378),(1430,282280555201983913344918634514),(1431,38689574254288856049926223),(1432,114852675792886373922201692),(1433,7342858747028308268049913214525486),(1434,430841823466941065303920599086),(1435,3925168012738747333074539746509259532778725422),(1436,871562380652864333614804500526),(1437,430841823466941065303853490222),(1438,9335137998014477091017),(1439,7708216908426472954105779570049100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521993,get4 s2521993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25f22dfc74f0b7d 0xefc2a3840d02ce 0x19ac595497d824a 0x2a3455c4b2b9526) (w 0x183431c85ad0be6 0x1e2447988531656 0x1d3c1df8a9313ae 0x25f421284270dfa)) (q (w 0x1ef459b83bf09b2 0x213425e84b7097e 0x1ca438a8b3b108a 0x23aa4bec78d130a) (w 0x25f457c48eb8afa 0x2ae6599885692fb 0x10042a083711555 0x134455c88570a62))) (q (q (w 0x13d42778a930cd6 0x150659d885312fa 0x17ca239c71b08e5 0x17d24bec3a3073e) (w 0x21521d4c5f70752 0xa6c23145418a82 0xdc41ba85f30bea 0xb5c315857d1556)) (q (w 0xa6e32586450c16 0xf7216bc19f1085 0x124c555446387ea 0x1cac2874ab98c8a) (w 0x33c238472b8dfa 0xd72595c6050c06 0x6ec1a3863b0476 0x213429f884305f6)))) (q (q (q (w 0x1441e5453f9026 0x15c42ad840f0816 0x1c440b6853f1656 0x161437e870313be) (w 0x27bc306862b0b0e 0x1ad437b8845109a 0x275c3c488f3149e 0x141c3c687151526)) (q (w 0xf2e2a088550a06 0x2441c4803f006d 0x7443fc8b1d0222 0x10143cd857b02e2) (w 0xb5c2a484330806 0xee4275872b024a 0x180c2cc860f076a 0x11d41bd838f0ab6))) (q (q (w 0x173c42883c108d2 0x213c14d85ad0b8a 0x14c42008845109a 0x1d0435a893509de) (w 0x19ac3c488f3149e 0x215c3c689851526 0xfe2a088490796 0x1e344c28ad10a91)) (q (w 0x215401f88530862 0xa6e28587da807f 0x179c2f683ef0b81 0x2c8427442d78afe) (w 0x1694249824107b2 0x2704555864b0b46 0x164416b88530b8a 0x215c2778845109a))))) (q (q (q (q (w 0xd6c42143cb929a 0x182c3138649065a 0x21344ef816d1656 0x166229fc55b108a) (w 0x14fa2b8c3ef07c6 0x1e2452786b50dee 0x21442ad857110a2 0x194c3358a370796)) (q (w 0x13bc14d88571526 0x12dc25e85411092 0x215401f853b0a7a 0x2cfa29fcaf9007f) (w 0x2ce22e0c7030ea2 0x21342c885c1084e 0x177425b84bd108a 0x8b45954b1d8c1a))) (q (q (w 0x2c74428855b0b6a 0x293c4eb89850c72 0x18343c48a930f1a 0x12f4422884d10aa) (w 0x14fc2a0803f096e 0xc741208226845b 0x12ca58ec4e90c96 0x2c744ea897d162e)) (q (w 0x13745554b17909e 0xf441ec8b1708ea 0x17144a685a30b4a 0xee42dc8598962f) (w 0x13c10a4b1d8ce6 0x10342cc859f0b72 0x1af41b684270772 0x181459582ad0e36)))) (q (q (q (w 0x277a35ec845109a 0x12c334471b963a 0x4345568a17055e 0x204c42280f5020e) (w 0x16b426f8aaa963b 0xf0c13b85990656 0xab433488410096 0x11d430482a1055e)) (q (w 0x1c6c58e84b308d2 0x15dc1be838103ae 0x188c31386110aea 0x19ac38a855b0d7a) (w 0x2a4c3c68741149e 0x215458b88510f12 0x204c422884d109e 0x1ef425b84bd096a))) (q (q (w 0x1504424853f097e 0x2cd2116c22d10ae 0xfe1168853007e 0xae2116c60d1661) (w 0x14fe19382778592 0xeb44b645418656 0x25342d146bd874e 0x2106377835e8e37)) (q (w 0x2c760868107142d 0x282a590c6fb0aa9 0x189c31e4b31866a 0x2576070895c9667) (w 0x179a566cacd13dd 0x2c645904b358b76 0x12d42648acc9633 0x210c01f884b0aa6)))))) (q (q (q (q (q (w 0x2842566c85710aa 0x18344218acd09de 0x261a508c85710aa 0x17b24e7c9cf098e) (w 0xdd45554acd8afe 0x20742aa875907f6 0x21445868ad49643 0x15fc3298add146e)) (q (w 0x155c429894d084a 0x1f6c42484c7139e 0x13bc4d2851d0a2a 0x2844200884f1642) (w 0x2aaa01fc03f1096 0xcb44de49cf8b9e 0x1d941ad4a118c16 0xffc5844add921a))) (q (q (w 0x85a584c5a30b56 0x1e32586c6af0d76 0xed434d46838d06 0x1a6e27484eb08d2) (w 0x2372590c5c70b45 0x17ca46ec49707f2 0x28ec3254b378b8e 0xcd41ad4a3b8b9a)) (q (w 0xf461e88a769677 0xc8c19380dd0571 0x19cc35c821494ef 0x1e245278602967f) (w 0xa7e11f829e9683 0x1d661b883750eb1 0x17e21dbc46b076d 0x1bec59b4b43884a)))) (q (q (q (w 0x2d1607d816e966f 0x2d1e1ff83f509c9 0x191a5a4c3f906f5 0x31c33b4b4b8ba2) (w 0x1e2e1da878a969b 0x24a2582c33f1609 0x1a9456f4b4f891e 0x90c11346a580d6)) (q (w 0xa3c35686cc95bf 0x2540478a16851f 0x277c01c83c88d9b 0x126c24989288073) (w 0x2d4609286a48793 0x2d4e30a82a50c09 0x2d561bd85cb1555 0x2d3a5abc05b083d))) (q (q (w 0xf3c5904b4f892e 0x13ac23c8b509643 0x2c525a8c3d31252 0x24a42758b1581be) (w 0x10dc3594b5987a6 0x1acc3844b5b8e12 0x151c5ad838296bb 0x2d7e57c884a96b7)) (q (w 0x2d8614182890cf5 0x10dc382884306be 0x204c422884d0a8e 0x2b44546862d0c22) (w 0x241c37787310ed6 0x214c2bf84b7097a 0x17041f58b38951b 0x213439887790c72))))) (q (q (q (q (w 0x20522e0c5dd108a 0x170259cc3850826 0x215c2c8860d120e 0x12cc23489fa8b83) (w 0xed41eb8b1d1672 0x171458b85a31092 0x12dc25e84b50b82 0x2d7c54684bf0f7a)) (q (w 0x213c2ae884b10aa 0x2d6a2aec03f108e 0x15fc2bb802115a2 0x211442688530e86) (w 0x241c398855b007e 0x12dc25e87890e82 0x75c2bb45c195f2 0xb6c31647438b0e))) (q (q (w 0xd7c42149fb8aee 0x151c21285f904de 0x27ec2be862915a2 0x1dac39886ef0c0a) (w 0x293c57c87410b82 0x27ee2ad89070f12 0x114c03580b30f35 0xf9c117841b0846)) (q (w 0x16642cd83b507c2 0x1ab434485b90076 0xe0c384870d0d66 0x15d42bb837d0042) (w 0x1d0c4fd86110c46 0x12f425b84bf0b82 0x1a443a0866b15f2 0x156c48387891526)))) (q (q (q (w 0x2114426855d10a2 0x212c01f88471026 0xed420f403b90aa 0xf9e1f989328167) (w 0x157609281510d49 0x16e63c6872909b1 0x285c2e0c3d7083d 0x113421083870d9a)) (q (w 0xf3c478444d8d9a 0x213c22686cd06f6 0x15dc0108382889b 0x1a461fa85f28d13) (w 0x2552269c44509a5 0x1840bd46ad8896 0xe14570479b8846 0x1e3e1fa878e9027))) (q (q (w 0x2052348c69115c5 0xe642ba478f8f1e 0xec14d88568733 0x84c2cf429b9096) (w 0x212c54e884891e3 0x1dac31549fb8076 0x273e1ba89ce942f 0x1a940b881490ff1)) (q (w 0x214a352c06b024a 0x15d42be85df0be6 0x109421085ad06fa 0x1d042a486a50b32) (w 0x1e2439886a90cd6 0x156c483878d1526 0x13a449483b510a2 0xec277884b09ca))))))) (q (q (q (q (q (q (w 0x21544fd803f108e 0x1a6c2128b148d4b 0x1cc43358a570a92 0x21442ad89071526) (w 0x108c49a855c8d37 0x1dbc256873b044e 0x109427585ab0a92 0x212c5ac83d31476)) (q (w 0xfc423803b09de 0x1a944a6829b13f6 0x13bc42586a50d36 0x211c4fd829b0076) (w 0x2d422aec855007e 0xe3c23383cb1396 0x19241e4837b089a 0x37c2e28227063a))) (q (q (w 0x13ac2d585a30ede 0x24a41e983d11476 0x211c31984ef109e 0x253414d89fb007e) (w 0x1574242884b0a76 0xfec1bd429b8076 0x188c34485748797 0x277c37c816d1656)) (q (w 0x15c4422884d097a 0x1e243358a570e82 0xa6c428855b1526 0x27ec01f84d11096) (w 0xec2ae848510aa 0x5b61ba85d68077 0x152431885e506bd 0x241c4c288f30dde)))) (q (q (q (w 0x139214dc78d0f12 0xf461e689a7162a 0xee01d8ad11095 0x2b4a226c60d1389) (w 0xec3ac867f102a 0x12d4427803f108e 0xec263860d15f6 0x1f6c42b88490a02)) (q (w 0x168c116885088cf 0x14044298a9313ae 0x2b0c3ed88571092 0x153c29083f3129a) (w 0x213c3ac867f08ce 0x205401f88470076 0x153c2908ac306de 0x213c3ac867f08ce))) (q (q (w 0x119e01d803f108e 0x15522aec6e50629 0x1d6433f89af0a26 0x213c01f88470076) (w 0x1d6433f855708ce 0x213c01f88470076 0x1a26263854e88cf 0x2d52233c46710a9)) (q (w 0x1d64263869b934a 0x1a9601d8467109e 0x2682372c9a50aa9 0x213c01f88470eb2) (w 0x2b823edc03b08ce 0x1f6c1b7884d8742 0xec3ac867f0d4a 0x1a96427803f108e))))) (q (q (q (q (w 0xdbc1d086bd15c1 0x19fc35285568fb7 0xfc423884f0eb2 0xf444d746a58076) (w 0x119c35285150a9e 0x211c42787590cfe 0x212a01dc03b007e 0x195442b403f8cbe)) (q (w 0x3ec4e643d18076 0xec32e885288cf 0xeb456089ae8d4b 0x173c4d743ad909e) (w 0x155c42783ad0be6 0x1a941e8803b007e 0x213c26186fa875b 0xeb437d851b0aa6))) (q (q (w 0xfc42783d10d4a 0x131c4d2403b8076 0xeb63428314807f 0x5f21e8c5150cf9) (w 0x276431646a58132 0xfb424482c08eb3 0x57c0ae81eb0472 0xb06110832a82bb)) (q (w 0x2c6a1f6c05f0369 0xcaa244c5890b16 0x4ec33c458b844a 0xd0c1ad484b826e) (w 0xb0c31e485185f6 0x19ca161c34306b6 0x19da42bc27104ea 0x170a4d0c139027a)))) (q (q (q (w 0xbe41ad49cb87d6 0x9d40dd42f9865e 0xb2419549cd84e2 0x9aa51dc32713f7) (w 0xa641344a8d8126 0x2b461108326953b 0x9b2569c94d0b55 0x192257cc76103c6)) (q (w 0x125c47c4afb8592 0x13ac06f84e491f3 0x2c5e2e389ae962b 0xf6a58ec0a90841) (w 0x2ce62d585a507ea 0x25ea5a8c4510aa9 0xfcc4d84b558132 0x9aa4d8c41f0842))) (q (q (w 0x7d40f14b598136 0xc9c06e832296b7 0x4b4296817081bb 0x2d8e0e8826c96bf) (w 0x2d961c580950841 0x18125b3c9d509d1 0x16b42cd4b69855a 0x2db616682b896d7)) (q (w 0x17aa388c6af0e21 0xac0db4b6f8b5a 0xa4c5174b7181b2 0x1ab44b04b738386) (w 0x83c3a349618836 0x288c45b47479032 0x2666087899896eb 0x14da5bbc2c906a5)))))) (q (q (q (q (q (w 0x3640db4537840a 0x13ac2488b4896f3 0x70c1154b4989da 0x17c5518af903c6) (w 0x16dc31d4b7b95f2 0x2dfe1188ab496fb 0x9b25c0c21f0a81 0x2be20d9c1b50366)) (q (w 0x1e6a5c1c41f00c6 0x2af418a479b813e 0x2e160d086c4957b 0x176a54fc14d153d) (w 0x2b7c2d14b8787fe 0x43c3634adf8b56 0x2e2e1be857a9713 0x108c20f839f1691))) (q (q (w 0x2e360a6817a9693 0x180a5c7c3d30b55 0x16b42d44b918ab6 0x1ae43394b93876a) (w 0xd8c5ae8382972b 0x181e52b860696bb 0x952320c27f0c81 0xab41704b978d96)) (q (w 0x2b6613e8ad89733 0x2e6e1b485611569 0x176a5ceca970c59 0x28d41bd4b9f8492) (w 0xe1e1c3854a9743 0x112c57183a30841 0x145c5838b668a97 0x1ac0bf451786e2)))) (q (q (q (w 0x22a430688aa960f 0x2e962ad86049747 0x2e9e2d283f50b55 0x28c25d4c4350bd9) (w 0x298445b4bab810a 0x1ff40c8879e975b 0x4ac3f14baf90ea 0x1fba5d8c85d1002)) (q (w 0x2ece434880d0256 0x15125dac12b0fcd 0x195c2f34bb78a16 0x2eee218840c9773) (w 0xc9a542c6631509 0x2e7e5d385a5173e 0x1ff2371c6e30d69 0x1afa5dec871010a))) (q (q (w 0x1c725dfc2150cee 0x2f06461800f0016 0x2f0e08480a302f9 0x78a5e2c14913c5) (w 0x2f1e1348267005a 0x1645874bc98436 0x374587c26904ce 0x124423d4bcb864e)) (q (w 0x3c3834bcd89be 0x202400888090016 0x14041b08762979f 0x187a1b0c3490336) (w 0x444c94bd18936 0x2f4e43c800b001e 0x2a425eac0a31325 0x2f5e2fa85f907f6))))) (q (q (q (q (w 0x264a5eac09d17a9 0x13b25ecc1470296 0xb3c1914bdb81c2 0x7dc0f9826697bb) (w 0x7de1a88a7683e7 0x2dca3a5c74b0c3d 0x17342d24bdf8ba2 0x1d7c19345cd843a)) (q (w 0xb1c5ee475f8436 0x18763a5861c97bb 0x1d2e219843f1131 0x2f8627a84f70fe5) (w 0x21840a581471329 0x51c432801097c7 0x2f9e25f87b497cb 0x240a5f4c6fb0bf1))) (q (q (w 0x1f72481c1a3087e 0x17d25f5c86109ee 0xefc2054bed8b8a 0x7c602f81f097df) (w 0x4a493c147124d 0x2fc60518097013a 0x2fce08880a302fd 0x6d423c8a691331)) (q (w 0x88410f814f17e6 0x2a5415c832494d3 0x2fd603181b497e7 0x2f843f2850b1155) (w 0x2fde250889a97c3 0x2fe63d9860d0f61 0x52c0bd805b064d 0x154c39e852097f7)))) (q (q (q (w 0x5ec5b8832497fb 0x2fc1fe806896e3 0x2fec5b840b7816e 0xff60518748817f) (w 0x2ce23a4c3ff0bad 0x8842d54b718442 0xdbc1b8852097f7 0x28e65f08a3897ff)) (q (w 0x202a5ffcbff1039 0x1d243244c018b5e 0x300e16987498c8e 0x2a32602c4b50aa5) (w 0x11741bd4a8d83be 0xc41354c0788ae 0xa4c5e74c098056 0x275428f4c0b852e))) (q (q (w 0x147e24d83f9134a 0x7ac15f83e9106d 0x18ec31c85e7046e 0x151a41bc6570bd2) (w 0x16c1154c0d8862 0x15fc2f44c0f84d6 0x19ca609c27d1823 0x2c944e04c158df2)) (q (w 0x147c3254b258b8a 0x1c54206451f8c8e 0x305e29583bf0f1a 0x200a60cc6fb0a9d) (w 0xefc26c4c1b877e 0x117e22f837a983b 0x24c632b85af1261 0x200a60fc20f0b35)))))))) (q (q (q (q (q (q (q (w 0x13bc3254c2189ea 0x30961e9841e9847 0x309e228809b083d 0x248e2ad89230ca5) (w 0x11922dcc1350b71 0x2e0a614c37106ea 0x88c4b14b838142 0xdbc514898692c7)) (q (w 0x7ec0fa826a9857 0x152e1b7854a985b 0x30be1b783df11bd 0x28b25a2c1811689) (w 0x87c5bc4c31813a 0x28e2619c325064e 0x201261ac4ef09d2 0x255e4ab8795034e))) (q (q (w 0x19e261bc513135d 0xdea61cc70500f2 0x37c5e64c3b8c36 0x17662b685d8979b) (w 0x2eba366c09b0d99 0x14b4565495792ae 0x206632b88189597 0x1b9a3fbc0110fed)) (q (w 0x195c3b146e78caa 0x2ebe0848b128ec7 0x29725efc1cb17bd 0x14bc56b4a5d8a56) (w 0x254e296895295af 0x21421d3c3a70fb5 0x6c45cd47db8caa 0x2e6e3318c0c90a3)))) (q (q (q (w 0x2cb2606c65d1825 0xd9401c4b2d86ce 0x2e0e0038b828073 0x2efa4d8c4971361) (w 0xde428b4bbf835a 0x249632e89248a2f 0x19ba4f7c65513dd 0x198c3c1466f8cae)) (q (w 0x126632e84988f07 0x2c6a4c5c65b1315 0x158c2444b1b8aca 0xb0e32d82c28913) (w 0xd8241dc5631075 0x198452843618cca 0x2eee2938bba94a3 0x8b25cdc5271735))) (q (q (w 0x23744d8422d8cba 0x2dce0e58b729827 0x2b625c0c00d1701 0x149c3c14ad98cca) (w 0x2cbe2958b2e8f07 0xd82598c65b1661 0x195c3a34361851a 0xb5e32e82d68e8f)) (q (w 0x175a61ec3331415 0x1a3c0444c3f8486 0xd244c540898ce2 0x5f2620c86d0d1f) (w 0x17c57c4c438062 0x24f6035893c988b 0x2bba623c55b0aed 0xf4c5a44aef800e))))) (q (q (q (q (w 0x227421987b29893 0x1e4c21987e29897 0x313e1b78a90989b 0x17d2628c3f107b5) (w 0x163a629c56b0ada 0x6643ef4c4f989e 0x315e1f3855498ab 0x89a1ddc3bb11ad)) (q (w 0x89e2d285a300c6 0x235e3d384351121 0x1c1a62cc09702f9 0x27da62dc0a70142) (w 0xcfc37349f7814e 0x16945d385da98bb 0x317e00881b28bb7 0xe32630c3bf0b3d))) (q (q (w 0x153c43a4c6386e2 0x319e253841a98cb 0x3ac071848f0241 0x28be6298a2e98d3) (w 0x31ae13581cf0841 0x2d2a636c0d70649 0x231a5a5c5d10c3a 0x2f02637c8c30c1a)) (q (w 0x3c00889910c1a 0x6e2638cc6f0016 0x15a4005800f0022 0x1ec421a889a98e7) (w 0x234430688ce98eb 0x31e61188b3e98ef 0x26ba358c6b10dd1 0x38419246e9879a)))) (q (q (q (w 0xc9c030815698f7 0x2f6c192406181ba 0x8845e54bdb82a2 0x4a4093867898fb) (w 0x196032816098ff 0x300a640cb610e09 0x18743234c038392 0x1d545e686488c3b)) (q (w 0x18740b6861e8eab 0x16b42f4416d8e92 0x176c12385a49907 0x313e6278bd6848f) (w 0x1b9a642c3b509d9 0x2c3a3bdc6550ef6 0xab41714c8782a2 0x322e1a783249913))) (q (q (w 0x16a41028abd04ad 0xcfc09a86810f9a 0x1e44493827f0f7e 0x27c04c87cf0d8e) (w 0x2acc20f881500d6 0x1edc49f87bd0f96 0xf9c1ff87b50a5a 0x1f1439b84c7135e)) (q (w 0x1a062a684ef0f96 0xcb410285390dcd 0x29f43df83250656 0xf540158b790c1a) (w 0x10841da89c309c2 0x1f4c3da84ef0836 0x1f343e8855b0a2a 0x14441bd8385136e)))))) (q (q (q (q (q (w 0x14e601285130f96 0x1a0449fc5570049 0x266a29cc539004a 0x14e43e989a5098e) (w 0x1d7229cc0250f96 0x19440cd8349051a 0x1f4c3da857f0f82 0x11444d287cf0f22)) (q (w 0x14e42128449089e 0x13b229cc0250f96 0x4445c4814d1562 0x20a2340c7cb137e) (w 0x14bc3db868109be 0x144c288837b073e 0x1f0c39b80250f96 0x144c4d7893f0a72))) (q (q (w 0x1f2c01285390e6e 0x1a060888b888a73 0x1f2c00780110d8d 0x1ce23aec7cb0016) (w 0x22ec008800f0016 0x26fe10d80dc9053 0x270e008800b0369 0x254c558c12b0fc9)) (q (w 0xefc44f4abd82e2 0x4fc5584b899122 0x323603b889a9563 0x263a647c65f0d05) (w 0x3246397899509ee 0x3c008800b1329 0x325632f89129927 0x325e09a813f0fa9)))) (q (q (q (w 0x3266295852d1001 0x4a64dc12d0fb9 0x22bc6494c9d801e 0x2f060088bc09927) (w 0x194a5cbcb970d69 0x13c5bf4c9f8cae 0x320a650c25904aa 0xac0bc4c8384de)) (q (w 0x9f41ae4ca382f6 0xbc40c5835a994b 0xc4c0298216994f 0x4340da4ca98622) (w 0x2144484cab820e 0xeac05a8046995b 0x1c6446c887c816b 0x23661798aea8e33))) (q (q (w 0x2aea575c0971539 0x136255dc657086a 0x77c135455d8aba 0x32be281870283bf) (w 0x5e2573c34315cd 0x10dc59a40bf817e 0x1d9e5b08766966b 0x1c12658c04f0431)) (q (w 0x16aa659c5070a06 0x32c412c4cb587b2 0x12f45454cb184aa 0x32be2838cae9517) (w 0x32de17a82ed0cf5 0x2ca65cc09b1849 0x25c0bd40b380d6 0x2360468a2c9977))))) (q (q (q (q (w 0x2d72516c0a104d1 0x107a65ec4b7097a 0x19a265fc08f07aa 0x1abc2df4cc18276) (w 0xeb61d686b48b7f 0x14a629481931601 0x16a2357c57d12bd 0x330e2e3895f879e)) (q (w 0x2ea2662c4510aad 0x165426c4cc7851a 0x1ac1354cc98c7e 0x33360e882649997) (w 0x28a2667c1010cd1 0x10dc6404cd18886 0x334e1d489d49903 0x153a66ac02d16b5))) (q (q (w 0x12340734cd78cfe 0x15542668c0699b3 0x24644124cdb8aa6 0xcec3394cdd8dde) (w 0x338632e8aec99bf 0x1a0a355c6ab15ad 0xffc1bd4ce389ee 0xb82672c5f7146a)) (q (w 0x3302673c2f503a6 0x33063398137826e 0x1b8a667c0ff199d 0xbb433946e3841e) (w 0x1e433b4ce9999e 0x17142fb4ceb80fe 0x33be230855499db 0x17e2672c49719c9)))) (q (q (q (w 0x26942a94cf1889e 0x1dfc02f8b4899e7 0x116422f4cf58b56 0x18c4243861888b3) (w 0x2b6c2e1445f8c5a 0xf943a985c28c33 0x33de2c6837a95b7 0x1fca059c0b30b39)) (q (w 0x21ca67cc7f10c1a 0xaca67dc8810eea 0x9041a942b38da2 0x512368c3250656) (w 0x9aa0a2c6710d3e 0x9ac01d4671814e 0x9bc03581d104a2 0x6bc06682b28d3f))) (q (q (w 0xbbc143835e819b 0xd36358834c8567 0x24da358c2eb0ce5 0x29c1364cfd83a2) (w 0x1e8c21887ae99ff 0x1d4518474b8e96 0x340e219888e9a03 0x9a257ec4f515f9)) (q (w 0xbdc3e042918522 0x9f45054d0585e6 0x270e00789c29a0f 0x55a2e5c5cb12bd) (w 0x324a4afc011001e 0x274a649c351069e 0x1fc61c49d383b6 0x2d7c237847f07c2))))))) (q (q (q (q (q (q (w 0xe5c49a84d709b2 0x1a0c35a89110e4e 0x30e609684f71526 0xd6a5e0c8c31781) (w 0x15f45a14d0985e6 0x18c2d084629687 0x21c403b879e88c7 0x342e13e8bbc8b43)) (q (w 0x3436068849f01e1 0x343e3d984f50f49 0x2342610cc211021 0x229a688c7ef0692) (w 0x1d32689c7ef025a 0x270c1954d158cd2 0x14143824d178fee 0x32ac09045098a12))) (q (q (w 0x346e09f8af69a33 0x2d7a580c2f31601 0xfac5884d1d8d52 0x1362588c6390c7a) (w 0x2a4c341872707c2 0x240ab4d1f89e6 0x2b9c6594157800e 0x2c0088c9c9a43)) (q (w 0x348e1998792993b 0x3496330827d11b1 0x341a693c60d116d 0xab44854d078cca) (w 0x67c0d387929a53 0x13641db84d69a57 0x125c24e811c89af 0x34be02786769a5b)))) (q (q (q (w 0x34c644b85af1131 0x3c00580110e5d 0x2c008872c9a67 0x67c3f14d35801e) (w 0x199c0cf8c3c9a6f 0x22f4445891e987b 0x1ac20e4d39906a 0x34ee0c387de883b)) (q (w 0x19ba563c20f158d 0x13dc3ef4d3d8b5e 0x7ec11f89c29a7f 0x35060ed8c46847f) (w 0x20426a1caed10d1 0x1fea6a2c86d12a6 0x21f26a3c85d010a 0x1f026a4c7cf034a))) (q (q (w 0x1f520c6c193031a 0x6660c687b70332 0x1f0a69ac8bf1a69 0x12fc3c84d4b897e) (w 0x15142a38d4b0866 0x32763d58c9c9a9b 0x1efa6a7c4bf0fa5 0x10c44774d51897e)) (q (w 0x14c42a285471a96 0x354e698889c9a97 0x244a113c5c5044d 0x35144554d558862) (w 0x21b409f88aa9a8b 0x226c21987b09aaf 0x23444f788ce9ab3 0x2a1e4838a869ab7))))) (q (q (q (q (w 0x124c1e04d5d8afe 0x1924325861f0ba6 0x187e5f5885e8ba7 0x2fae3ee812d10bd) (w 0x2e92299c57f0a65 0x357e46788c918ee 0x1df26b0c43f1031 0x1fac6994d638b5e)) (q (w 0x312c2858c4c9a67 0x1e4c21f87ee9acb 0x2e360458b8c9acf 0x2d2646cc8d0f61) (w 0xb6468640b58046 0x316e0548c5a9a1b 0x1a0238cc24b0e31 0xb3c60146818216))) (q (q (w 0x2fbe2958bee9807 0x2cda663c665198d 0x3646364b3786ee 0x2506332894098db) (w 0x2a2a59ac6571669 0x197460845278a4e 0x14ce32e85329517 0x2cfa5a5c1c91695)) (q (w 0x6b463c4b3f835a 0x16fe2b285be9823 0x14a230cc5650c31 0x6bc15545298cce) (w 0x2bf632c8afc8557 0x1aaa5d5c52f1755 0x149461c46ab8a5e 0x31e61b98c2a9873)))) (q (q (q (w 0x3072293c65f0a4d 0x198446c4c1d8a56 0x33966298ce491b3 0x135a292c52515f9) (w 0x61c61c44d78a56 0x30e612189c295fb 0x275432489cf1875 0x16bc4584c3b839a)) (q (w 0x1cfe07a873e9ad3 0x1dea0c4c1890f25 0x35ae45a88b71472 0x1fba53aca750f6d) (w 0x155a6b6c80d0302 0x6040c44d6f9452 0x1ac0be418994ea 0x266c33f884c9ae3))) (q (q (w 0x213628d8515134a 0x15526b9c2490bb5 0x313c5174d758a2a 0x35de6ae8d5a989f) (w 0x20ea6b6cd6d0f9d 0x845ae4d79857a 0x6043f34d7b8aee 0x34d46388aec9afb)) (q (w 0x36063078b5c9aff 0x23326c1c70d0705 0x2f9c3f34d858ab6 0x20de58d883697cf) (w 0xcfc6c3c12b0625 0x31762808c5c9b13 0x1e526c5c9a50c95 0x62453a87d5032a)))))) (q (q (q (q (q (w 0x29d660782668313 0x200a607c1d11545 0x26aa6c6cc971562 0xdf456241918322) (w 0x363e0da85da9357 0x96a6c8c1a30f3d 0x2c52685c2551a16 0x1ff26c9c3d31612)) (q (w 0x36565ec8d3b9a76 0x365e1c289a706f5 0x1cba6ccc14b0fa9 0x23c2e04d9b828e) (w 0x36466c887c08b83 0x117a56fc3d315bd 0x88c65a445f8ece 0x32d669f88728ecf))) (q (q (w 0x34ec0cf81930fa9 0x6ec00b8d2e8327 0x2a9655283049a5f 0x34ee0d781b10c11) (w 0x2d5a5b5c20516d5 0x248c43d4b5780c6 0x2b041bd4d9d90fe 0x26741208b4a9583)) (q (w 0xfd440a4227844e 0x2b8420d836f06ee 0xfd62e48b728483 0x2b7648386ef15b9) (w 0x2bea5b9c64319a5 0xe9409042cd859a 0x142c3ef43a18742 0x340c3d24afb9102)))) (q (q (q (w 0x340e20a83da99a7 0x367e0d381a50f21 0x36864058c1d1001 0x36540a5819f1b35) (w 0x170622985c09b2b 0x31826d1c19f0e5d 0x369e4388da58ab6 0x34ac3ef819d0f3d)) (q (w 0x2a7604d8a9c9a57 0x223a65fc453197d 0x326664c88030a5e 0x36a6404852f1129) (w 0x36ae406852f1131 0x36b63db852f0f85 0x36be455852d1021 0x36c6404852d1145))) (q (q (w 0x36ce453852b1131 0x2e8a6dac52b0f49 0x1f725d1cbf70a56 0x2a40d94bf79882) (w 0x2044297889c9883 0x2fdc504898a9b6f 0x229c296880c97ef 0x212429687f89b73)) (q (w 0x15fc17f8b228ff3 0x26942a74dbb8ca2 0x348c3ce4dbd804a 0x202a691c35b0d8a) (w 0x174a6dfc8a50a5a 0x2aac2eb81c90492 0x9428a83c108ea 0x174e297889a8493))))) (q (q (q (q (w 0x28fc5118a1f0ab6 0x19442d785e70eae 0x202c2978896943f 0x174e2e9880e9b83) (w 0x1c846e1c4691721 0x179c1da875709ca 0x19442bf860d143e 0x287e2e98dc10b5e)) (q (w 0x203a5fbc2ff17ed 0x245a6e2c8a90a5a 0x31bc2ad89050f16 0x23da3c5c8c31176) (w 0x22ec4638c6f0b5e 0x348a47bc57f0ca2 0x131c56049178ca2 0x1dc43614ac18986))) (q (q (w 0x15ac34846c3804a 0x15ac3cc46918f1e 0x113c560477195c6 0x20541ff87708f1f) (w 0x17ca3ccc241070a 0x36f2691c56b0ada 0x942278d230f1e 0x36f61a489c48f1f)) (q (w 0xa8419689831749 0x260e328832b064e 0x371e42e852b10bd 0x3726455852b1139) (w 0x21226e5c47902a9 0x1e8a423c8470a56 0x14ac3f248499b6a 0x14bc3ca4db58fc6)))) (q (q (q (w 0xfec14e452f8f46 0x373e2a98dcd935e 0x2e44234869109c9 0x1834317876b0e42) (w 0x12d432889cf1b6e 0xbdc6d489af098e 0x942a784c91b5a 0xf026d6c5d31b82)) (q (w 0x2b0c1244af595ea 0x2412124c0251556 0x12d42528dab163e 0x174c012854f1b5a) (w 0x1bec6d549059b82 0x109457a8a1f08ea 0x24166d48025120a 0x26bc14e84a5168d))) (q (q (w 0x92258fc025143f 0x2bd423a82498df6 0x24146db8b1f0a9e 0x253a482cda9004a) (w 0x154c4a7c9af094a 0x24160128da9120a 0x1ba247bc8f7117d 0x1b0e01286c31a46)) (q (w 0x1ba445f878b118d 0x106a3c5c025096a 0x1e2c272c4e50946 0x1392361c9050d86) (w 0x9436189c90dd2 0x128c49444e5920a 0x153c48284e5136e 0x2c2c47b44a3804a))))))))) (q (q (q (q (q (q (q (q (w 0x9425a89af0ad2 0x109422784430aa6 0x139601289050946 0x128c27289c91b9d) (w 0xf3c4d744a3804a 0x131c58b881489cb 0x139463346c38cfa 0x217c29687fa920b)) (q (w 0x36c44d780248a5b 0x92494c4430aa6 0x26bc4cd4b178aaa 0x2c5a633c443163f) (w 0x128c64c80251252 0x144c6d489b88947 0x30da494c0250946 0x1e2c20d4dad9a46))) (q (q (w 0x36b44a68b0b094e 0x24a401285130a2a 0x1e2e01285570946 0x22ec6bf8a970459) (w 0x72c45f88c71186 0x12aa494c1cd038e 0x18b43b986f70d8a 0x32ac29c818905ee)) (q (w 0x169426e83d90966 0x16b42d78dc11612 0x2534306857f0cde 0x301c6d5839f0a5e) (w 0x174c6db86fb06f6 0x145427786511b52 0x153421285110a26 0xf6625180250f16)))) (q (q (q (w 0x31bc45d857f1a79 0x12e426ec8bf118e 0xf64227894d1616 0x94289851509de) (w 0xf663c584250946 0xed416d8b8b0835 0x28fc3908a230c0a 0x194431c877911c6)) (q (w 0x1e6216dc5af0ab6 0x32642518025089e 0x2692297c3d91b62 0x113c2978241070a) (w 0x36c464c84a3004a 0xb6c5ce452f87b2 0x13bc328860d045a 0x15fc1ec8c990946))) (q (q (w 0x269428e881285b7 0x128c01282db1b5e 0xf646df8db11932 0x36bc3068d3c85b7) (w 0xb6c2128443109a 0x36fc2978db90afe 0x326425184ef004a 0xb6e1ec8dc51b62)) (q (w 0x25da030c0610b55 0x32640128b21135e 0x14be1ec894d1b62 0x269458483e70aad) (w 0xf646d884a3004a 0x1b1626385568ba7 0x14bc4a680250ba6 0x8843fc45d385b6))))) (q (q (q (q (w 0x3224172852d03b6 0xbdc31687730db6 0x169407a8cab0a72 0xf5c20985ad0966) (w 0x36bc584860d0cde 0x153433f899b0922 0x36e42bf85d3084a 0x37144a682db0a5e)) (q (w 0x128c27780250ca2 0xb6e1ec8db11932 0x36f21ecc6511531 0x256a251cdc91746) (w 0x53c05f452d83b6 0x28241a4886d017f 0x1e42297c2db065a 0x44458945d38336))) (q (q (w 0x128a3c5c2db0cdf 0x272434d44a3832e 0x65c4e247998986 0x231c63787eb0692) (w 0x145425a88f90ff3 0x14e417b84ab004a 0x2292409c0250992 0x12aa426c8970a56)) (q (w 0xbdc4d28db50946 0x2c5c29c88130da6 0x128e01284b50992 0x20ba409c2a512b5) (w 0x128c49f48e393f2 0x23e60858c588947 0x1e4a4e2cbcd02f1 0x22a251fc1970342)))) (q (q (q (w 0x2fe463b88cb06c2 0xf621b0ccf90c1a 0x34443f685af0afe 0xd861b0898b0692) (w 0x280a54bc4a70481 0x942ab8acf094e 0x348c4944a038946 0x1324277853905ee)) (q (w 0x194450185570aaa 0x51c5bd4929804a 0xe2c25481b313e6 0xb6c0548b1d1706) (w 0x24a437280249407 0x76c48a86308dcb 0x280c29c884f05ee 0x155c2aa84b50992))) (q (q (w 0x1e3c45f855b0afe 0x24a437288bb1186 0x1b9625180250ca2 0x2344453850106c1) (w 0x1fbc3d7819b0fde 0x174e2e987b486c3 0x2fe43d9868f0f25 0x245608884b28f1f)) (q (w 0x128a494c2db0716 0x1a92482c025120a 0xb6c04c84210952 0x1eac5c284aa8953) (w 0x1cd43b986f70952 0x348c3e58d3505ee 0x24140e681c70396 0x9449f84b50992)))))) (q (q (q (q (q (w 0x363a251c4a30dca 0xe2448a44a9837e 0xdc416d847b0db2 0x22a2372c025098e) (w 0x262a295c89b0a56 0x36ea39ac3490c1a 0x6e42544905851a 0x2fe05f82da8953)) (q (w 0x128e25186c50049 0x214a362c3490ec5 0x247416d452d8a5a 0x47c0fe80b490a7) (w 0xb6c085897b1302 0x2d625180250a9a 0x4440be802f0965 0x16c4c141fd85b6))) (q (q (w 0x7f436c814b02f6 0x124453e8dc7124e 0xdec6e48ba31b6a 0x13bc36982db134a) (w 0x128c1fc80250a9a 0x2456426852b0ab6 0x241625184251209 0x153416d89c50965)) (q (w 0x214a48ec4a3004a 0x214e16d809d03e2 0x42c42385930e6d 0x3d408786e510a6) (w 0xe7c6d98849123a 0xb6c48a845b08ba 0x164e2518025109a 0x290a372c1d11731)))) (q (q (q (w 0x2c642a98db3096a 0x128c212802505ee 0x92429cdc90da6 0x44436c4915933e) (w 0x12ca49fc2db021e 0x373c429498388ee 0x128c01289150e6e 0x164e2c986d3109a)) (q (w 0x164c228844f06c1 0x2c8a1b0c4a3004a 0xd843c7828d0afe 0x109432882f3147e) (w 0x128c012859308a2 0x214e0d08904909b 0x109425a88f7135d 0x128c012844f0886))) (q (q (w 0x24162a9802491ef 0x262e0a3814b0e59 0xbcc4d7899b06c1 0x164c2278443117e) (w 0x14e21b0c4a3004a 0x19fc24e884d016a 0x23dc2a984ef09ba 0x942c9844f084a)) (q (w 0x66c59144dd8946 0xbcc699857f051a 0x7340e381cb0f56 0x114421286511336) (w 0x26ba426c4a3004a 0x110c426854d1392 0xd8426e80250946 0x109432043618b26))))) (q (q (q (q (w 0xd8425544dd8946 0x164e10f8af886c3 0x9422d89c71631 0x66c34746418946) (w 0x301c3f787af0d1f 0x128c01284ef0a22 0x13bc34787ea909b 0x154c2528af48d1f)) (q (w 0xbcc63b884d1407 0xd8425180250c82 0x144423a8af48c83 0x9432088d10df6) (w 0xd7a320c3610946 0x11a40d08b910f0a 0x1a3c48a8af50f96 0xbcc230826f0f56))) (q (q (w 0x22fc62988c318de 0x194432088bb118e 0x12ac1b084a3004a 0x214c51f878e8c83) (w 0x2474085853905e6 0x14444e38c07073e 0x128c16d802509de 0x128c0128a0306c2)) (q (w 0x1a3e255864106c2 0xb6c5c6878b11c5 0x1a3c1b9837708ca 0xd8425186410bba) (w 0x11d46e682488c83 0x190428a89c915ea 0x9261b084a3004a 0x190625184b90049)))) (q (q (q (w 0x92432088f71209 0x9242218b1f06c2 0x2dea320c4a3004a 0x5ec0be814f0222) (w 0x156c26e884f0152 0x22ec45f87ab1782 0x19040e681c70396 0x94124844f08a2)) (q (w 0x9261b084a305b6 0x1a14644873f1049 0x14ac37387810db6 0x13bc16d8db5067e) (w 0xd866e382f71b92 0x1bec4688c771099 0x137625180250a22 0x16942d1811117e9))) (q (q (w 0xb6c4a689f9123a 0x944e3839f0492 0xa3451b8b6f0946 0x28fc48b878f0dea) (w 0x10943288c0709ba 0xbcc29c84ef0946 0x2fda26ec0250a22 0x231c63787eb032e)) (q (w 0x14e41b084ef09ba 0x49429b43618956 0x3d42ac817914da 0x1a143908c890c0a) (w 0x18bc3b9876b0db6 0xab448284b50986 0x194417b852b1746 0x92425182db004a))))))) (q (q (q (q (q (q (w 0x371c369873706c2 0x21ac297844c89bb 0x234a226c9690fba 0x11343f9886d144a) (w 0xfec2d48a3f040a 0x130c4d7892d180e 0x25c42a98125096a 0x137412484a3004a)) (q (w 0x1fe2226c2f306c2 0xbcc2268553096a 0x11362558361004a 0x2412255caf114f1) (w 0x9422687cb129e 0xd861b084dd0492 0x5ea226c14b0e15 0x1b6426ec76f0efe))) (q (q (w 0x36cc37d849103fa 0x2b542d683d90afe 0x15341fc8927129a 0xb6c251802509de) (w 0x7f617b86d30492 0x9fc12b893f1ae1 0x211c10282250d96 0x16a43b98db31092)) (q (w 0x1bec60383fb13e2 0x130c4d7892d0c5e 0x128c0128651096a 0x2e8c369824905b6) (w 0xbdc5d181fd120a 0x7f61b08dc90e6e 0x9dc19582250369 0x5ec015810f0492)))) (q (q (q (w 0xb6c0a780bf02f2 0x5fa05fc36103fa 0x12a20fec111014a 0x10541eb817d021e) (w 0x19fc2488b091252 0x113c12482db0aa6 0x110c4d784a3004a 0x26ea1b0c0250946)) (q (w 0x2a9c1eb810f0222 0xde42b685db0b46 0xb6c4a683610396 0x112422784430492) (w 0x2fe2518025017e 0x1bec58c849d0169 0x2c221b0c0250946 0x253448a873d07b6))) (q (q (w 0x9240be817900b2 0xb6c08580250992 0xd8605f86d306c2 0x7021ecc915017d) (w 0x2d42598a19005e 0x5f40bc805909be 0x132416d810b178a 0x2d605f83d9004a)) (q (w 0x47409182d101e1 0x2d605a836081e3 0x105c2598bcd1229 0x1324085897b02f2) (w 0x9416d80bf0946 0x171456a40b5816a 0x946e784a2817f 0x137449f4361816a))))) (q (q (q (q (w 0x26944a6839f123a 0x128c16d802506c2 0xf663698249016a 0x2d428a89c906c1) (w 0x5621b0c3d9004a 0x2a9c0bd810f063a 0x168c2d2841507ae 0x15bc0e5856d0c8e)) (q (w 0xb6c2a6899b0ad2 0xd8405a80250946 0x319c25142db8492 0xd8405a82db1392) (w 0x2d3c2a942db804a 0xb6c28a89c90cfe 0x128c12480b506c2 0x28fc2e94025804a))) (q (q (w 0x9260128906816b 0xb6e32e865511a1 0x233444e8c1d1155 0x63c0c2879286c3) (w 0xf6603a87b287af 0x1f7c3e081810ff9 0x11260c587b48303 0x9465380fb11d1)) (q (w 0x1f1c0d087a68923 0x275c59944a39b3e 0x9454989110a52 0x76c364825a89bb) (w 0xfe441944df804a 0xbd40eb82e487f3 0x14be600880c8a57 0x22ca224c1850891)))) (q (q (q (w 0x10c445345379ad2 0xefc5114539911e 0x174e22e85568ab3 0x176e32e866110f9) (w 0x21d43f381851009 0x17141d446418326 0x2004218880c8ca3 0x21cc0cf87e48d1f)) (q (w 0x128c6c888748d93 0x1b4e64b83128947 0x1fba36ccd3710e1 0x1b643c1887d033e) (w 0x21f237ac0251222 0x10c46a44721928a 0x195433088808e6f 0x1b1c22687908e7f))) (q (q (w 0x28fa226c1970336 0x1ed43978d990e16 0x1f52226c163089a 0x2d23bfc7b7032e) (w 0x1134088817d0122 0x11243bf444d924e 0x21426f41818302 0x1dfe14b81de8893)) (q (w 0x166a3c1c4c90aad 0x1e1644e88971a62 0x6d229bc537116d 0xcb45e5478b843e) (w 0x20323c7c35b04de 0x66c3ca44498892 0x1e3c1af47e58faa 0x1b6636c88908f1f)))))) (q (q (q (q (q (w 0x1fe63f7819f1165 0x202a412c02513e9 0x147c40a48339836 0x1f92423c9e10b8a) (w 0x155c23083d787ae 0x317449587d88fcb 0x9bc0358ccc8fb3 0x1b6c1af817305ca)) (q (w 0x212601286f7126a 0x5ca0b7c02502dd 0x942a44173804a 0x151601285448a93) (w 0x5d20b8c02502e1 0x944a84175804a 0x136601284d8909b 0x151a26ac02509a9))) (q (q (w 0x942a14547804a 0x136e01284da8a87 0x1032427c02512b1 0x94207440d804a) (w 0x102e012840a881f 0x28c2208c0250821 0x945064853804a 0x238e0128910918f)) (q (w 0x29c2474c02513dd 0x9455648f7804a 0x241e012890c920b 0x1e2235ac0250d69) (w 0x945494789804a 0x1e36012878c921b 0x2aa2329c0250ca5 0x9457b4911804a)))) (q (q (q (w 0x245e0128b04922b 0xea038c02500e1 0x94598403b804a 0x244e0128912923b) (w 0x24c22dcc0250b71 0x944914929804a 0x24ae0128b409247 0x1a0a481c0251205)) (q (w 0x944924683804a 0x24b60128b44924b 0x2af23bec0250ef9 0x943bd4931804a) (w 0x242e012890a8ef7 0x23622aec0250ab9 0x9455d48d9804a 0x25160128c94927f))) (q (q (w 0x327a4a7c025191d 0x946644951804a 0x1b8e01286e292b3 0x338a4b4c0251415) (w 0x945cb4971804a 0x27be0128b009377 0x1a7a4e9c02513a5 0x9468f469f804a)) (q (w 0xeb601283ac93eb 0x3532501c0251a01 0x946a54a0b804a 0x28960128c3c941b) (w 0x119a518c0251a49 0x946834467804a 0x290e0128d28947f 0x3572536c0251aed))))) (q (q (q (q (w 0x946ad4a71804a 0x2a4e0128d6294fb 0x2eda54cc0251ad5 0x945434aa7804a) (w 0x2a6e0128a9a950f 0x3672552c0251549 0x946aa4aa9804a 0xa6e012829a955b)) (q (w 0x64255dc0251a35 0x9456e4191804a 0x2af668e878c804b 0x1572567c7290f19) (w 0x3354134455d826a 0x289c64d4add84ce 0x257c68b4af182de 0x2bd603a817292bf))) (q (q (w 0x1c72030c22100c1 0x155a57bc111021e 0x2c1658c8b0199ca 0x151a589c47f1659) (w 0x1fc258bc42709e6 0x2c8e4698b1f8692 0x1b5a596c12b02e1 0x2dfa246c48d018a)) (q (w 0x31c029801d03d2 0x5cc0b8825904ae 0xd7415f89350d96 0x5ba36bc6f706be) (w 0x31607b8117018a 0x6ec175832f06b1 0x764103820d0cee 0x1b2c12c825703a6)))) (q (q (q (w 0x22c38e42078dee 0x67c3f84b318122 0x424082871c9667 0x2d1620d889a9683) (w 0x1ad2599cb3310fd 0x5d60ba8b4f926a 0x4725b7c8c31631 0x286626485531432)) (q (w 0x16a22c5c14b0b15 0x174c3d84b7f87f6 0x26943f884cf0336 0x21fc59988b51186) (w 0x2e160cd87f09707 0x25ea5c5c7b110fe 0x1ad25cbcb8b0116 0x2154435827d040e))) (q (q (w 0x3164061814700d6 0x2d0438e817d02f2 0x20e444688c1172e 0x234c5c58baf0cb6) (w 0x1fc2103c87f1706 0x21fc103880f030a 0x2e5e179887e840f 0x1bcc4798a410c61)) (q (w 0x2e5c2fb826f06b2 0x12d4514834907fe 0x233c23085570fe2 0x234c32d8b8b040e) (w 0x2ccc45a88c31706 0x275c486420790fe 0x22d44618cda9483 0x1ec2103c2071666)))))))) (q (q (q (q (q (q (q (w 0x81e43f8207170a 0x81c3e881970fe1 0x23f43e8420790fe 0x2e0e11087609667) (w 0x12ca5c2c20f1221 0x230c4d74b8b871a 0xbfc0124b9d86ea 0x199c24b84b5034a)) (q (w 0xdd45998b9d116a 0xfc468144979186 0x2e7611b867a9667 0x2e8e67f80a1036d) (w 0x2ede0a880db14cd 0x3a5e0c60d1101 0x2fd610f875f0ec2 0x2e7a5fbcbcd0965))) (q (q (w 0x264a2e4c5a50b92 0x362a5cfc111021e 0x1f7a5fcc5c50ca2 0xb3c3244c01825a) (w 0x306e68a85c2859f 0x317a61ec3f307b5 0x29da007c00f0016 0x19845e94bdd97ba)) (q (w 0x317e3948c1c98bb 0x306e109820b1835 0x319e11e82350629 0x3172637c9af13fd) (w 0x31760e681c70396 0x31bc647c51d139d 0x31be4ff873f18ba 0x176a64ac2350c31)))) (q (q (q (w 0x174c6794c6f98de 0x261e4c38cf29933 0x269264dc4ff13bd 0x261a59ec515167a) (w 0x31bc2ed89ff18ba 0x92442045db8e7e 0x210603981708e7f 0x1f9a4ffc1db0af1)) (q (w 0x176c43a8861105a 0x1f1c515849098bb 0x147a248c5db10ea 0xfc456a4a2b8b8a) (w 0x4d45224c6f8b46 0x18145278788948b 0x1e4667816e993f 0x8843c74ca7830a))) (q (q (w 0x335617988709993 0xa42671c28d0bd5 0x181c486421d843a 0x181e0c186aa8523) (w 0x1ad2355c4530bed 0xed426c4aff95fe 0x33e61e984ec99e7 0x151229ac5350ca5)) (q (w 0xecc3294cff89ea 0x195c12487869a03 0x182c3a447878b5e 0x40814d03865a) (w 0x38415c40018006 0x341e21f85468007 0x269468ac4cf0ba5 0x3243674d1799b6))))) (q (q (q (q (w 0xd6c17082e5057a 0xa2414186f70db6 0x1b3a68dc73f0d6a 0x10c42a446cf857a) (w 0x180630084da9a3b 0x191a68fc28d1ac1 0x2672537c34f14de 0x1c543c64d258442)) (q (w 0x14d61df85349a53 0x5c40b9810118fd 0xc9447083229a63 0x34de4d7867c91c3) (w 0x154a520ca410c7d 0xfcc20d4d3d938e 0x5c1058ab49a93 0x24540b88315009e))) (q (q (w 0x24344c6878d0d52 0x1bbc3b58a50956b 0x10b4214870494a3 0x10b65a781708853) (w 0x1a0a6a5c11113e5 0x27ca6a6c6590a16 0x176c4b44d55821e 0x35760cd83331ab7)) (q (w 0x35864c38c8f135d 0x1df2520c3351481 0x17144f84d638c1a 0x1e66263879893e3) (w 0x5b26b4c1851059 0x176c4864c039806 0x3406680859e9ad7 0x35de3f6818510f5)))) (q (q (q (w 0x1ff26bfc2f310b1 0x33126c5c5db0e7e 0x63443a4d8f8992 0x36461f785be831b) (w 0x14fe2c582250a7d 0x28ba2c5cabf0d69 0x24422e8c1c30ba2 0x9f412a4abf855a)) (q (w 0x366617b879084ab 0x333c189832f0ce5 0x4dc3584d9d82d6 0xaac6ce8915120a) (w 0xaae2ed86b50d0a 0xd6a358c23b1b21 0x79c0f582e10612 0xf244e04d918bb6))) (q (q (w 0xf2622584d313aa 0x1dba225c3d319e9 0x7240fb4cf5929a 0x5444ae8a6683ef) (w 0x104090495d801a 0x33b40fd896c9b3b 0x367e136803a83f7 0x33b26d4c94d1339)) (q (w 0xa7e6d481fb053e 0x28ae67686511455 0x119e178818b08cd 0x46c08f83af1265) (w 0xebe02e8b328237 0x133e26684cf0d35 0x104234dcc6d02fd 0x23746724933810a)))))) (q (q (q (q (q (w 0x339642987069667 0x327a6d4c2930fed 0x62c0c64c9f8ab6 0x63613e88188317) (w 0x2034408852f0bd1 0x206660088728a5f 0x22925bfc3f116fd 0x1e326d5c8a9174a)) (q (w 0x124c23d4dad8bb6 0x36c661088049b5f 0x22ca530ca6110e9 0x1e4a3a5c74b11ae) (w 0x8842d248d78692 0x36d647987889b67 0x20426dbc47f0071 0x36e643687f3165a))) (q (q (w 0xdea4a9cb4f12a5 0x2d3e22e8451112a 0x1eee05487bb12fd 0xfc621183f10841) (w 0x26926ddc65511a5 0x266c6ba8555074e 0x10821d3c44f1a46 0x113c691499b8136)) (q (w 0x21ec64f887e9aeb 0xc746434c9f8bb6 0x36fe16682b89b7b 0x273a5f4ccf717d1) (w 0x26bc60c49cf8a32 0x7dc2eb4cf78a2a 0xe2c52945d7987e 0x11d45b34a53814e)))) (q (q (q (w 0x287c2a94c3f86e2 0x37060868d9c943f 0xea61cc56d1871 0x60c3cf4dc59282) (w 0xf5e1eb87df0ffa 0x366a59bc375166d 0x44c0c54d9b8296 0x2d3e22b8b4e8317)) (q (w 0x2cea553c659154d 0x19946524b3b8cb6 0x341e3318d06994b 0x347267fc65919fd) (w 0x345db4d1d8cc6 0xace33082b2976f 0x30fa599cc531665 0x348c5354c3f86f2))) (q (q (w 0x371e691881494d7 0x1b0a28fc9e10a3d 0x6b458646c3889e 0x17562eb85d493c3) (w 0x2a6a2ebc6571525 0x42c5c546578cb2 0x2a6e0a58bf49527 0xa6a29fc00d0a7d)) (q (w 0x6b460d429b8cce 0x1bd62ed86f4961b 0x29b226ec66709b9 0x198401242db85b6) (w 0x114404c841e804b 0x199e2ed835c8cc3 0x2aa2536c65d14e1 0x19546b14a718bb6))))) (q (q (q (q (w 0x196e32d8a409553 0x2a6a331c6631559 0x15346e64a41813a 0x172611085c88a9b) (w 0x5c254dc65f15f9 0x29c0ef4aad994e 0x13400c80cc95fb 0x306e1378cca97eb)) (q (w 0x107a653c44716c9 0x2df21e5c8df0796 0x11d467b4b7d867a 0x90e1218a2e9997) (w 0x13fe27f84fb0e05 0x28be64e8075179d 0x238a1ecc3d91021 0x1f1a5e7c9131aca))) (q (q (w 0x1fda0ccc1991afa 0x8fc2f942cd859a 0x2e9c2e38c6f0bee 0x31be17887be847f) (w 0x5c267bc2f7120d 0x2b2498c93117d6 0x1d625f5c009001a 0x1d6651988b30afe)) (q (w 0x2bb2519c2f310f9 0x8fc05f4d639b6a 0x1e5417b8902847f 0x240e40287b7101a) (w 0x214127859b112d 0x1e3433586a902e2 0x26143c64d65921a 0x2cea506ca0d1afb)))) (q (q (q (w 0xa343ca4db585e6 0x1d44a94dc9901a 0x21cc438879f10b2 0x1ddc4394dcd8bb6) (w 0x1ff26e7c8751102 0x32b44024dcd9b9a 0x20340428898995b 0x35f62ed8d7c9ba3)) (q (w 0x21b26e9c10701c5 0x282650487dd0692 0x9b26d4c2971b51 0x1ac26f4ba39746) (w 0x16ac1e5803b040a 0xf3c1ba85a317f6 0x168c61c85aa8797 0x198462b8cc49873))) (q (q (w 0x2d5a330cbff08a2 0x1a246e34c57889e 0x341407a89088d13 0x534540490982fe) (w 0xcc3708aa29503 0x352c0a7876d0062 0x26644c94d4b8152 0x5346a5c0a91a96)) (q (w 0x352c1ea8b489bab 0x352e05488791baa 0x1eec3cd81111325 0x264a3cdc0a902fa) (w 0x1eec3cd8033188a 0x1e6e054817d02f6 0x13bc27a89c11101 0xcd415688d2988b))))))) (q (q (q (q (q (q (w 0x367a6eac315062e 0x150a6ebc1d103b6 0x1e9a39bc5450e6e 0x34ac3f388750336) (w 0x21f421888709a57 0x376e21888689bb3 0x15142a4842b1965 0x377e11789e09bbb)) (q (w 0x3786189831100a6 0x1b4e3ea83330da5 0x5820aec39702b9 0x1a5433d80e70472) (w 0x1dea073c36d0e0a 0x301c4dc416189de 0xdb66e489688473 0x1ff234ac2ad0fb1))) (q (q (w 0x2044277877b0692 0x203c40489a50faa 0x1fac0c288788fb3 0x146c11c4de39012) (w 0x8e61eb8de30a3a 0x21ea6f2c00714b1 0x2b3443e4de7873a 0x2b3c60e4acd8bb6)) (q (w 0x37a61df840c959f 0x4725dcc5af1771 0x1f72168c12305a2 0x269264bc12d192e) (w 0x1fac4d24deb90f2 0x2ac464b885e9bdb 0x1f3c6648dc49563 0xeb264bc5db0f82)))) (q (q (q (w 0xbc44394dc5841e 0xdb43fe4def8f8a 0xecc2cc436d8bb6 0x21cc43d83bf0ca6) (w 0x6143f74df18bb6 0x10d46714df3901a 0x37d613e85ea99c7 0x15d259bcb37135d)) (q (w 0x42c6724d7b9af6 0x12cc07a8107021a 0x3396035805d0832 0x334a167c2d3059d) (w 0x238c4898c4d09ee 0x334e17b87b485a7 0x33946fbc46909a9 0x1c9c210841b076a))) (q (q (w 0xfac2cc4ce5921a 0x7a42bb4df987c2 0x19643be41e983de 0x1f1c0cf87c083df) (w 0x65c3f346598f6a 0x37ee2ad88668efb 0x9b457c80351bc9 0x83c49d4de58152)) (q (w 0x37fe6f288709bfb 0x33f60358cfd10b1 0x1b6c4b28a2705ca 0x34142ed86b5126a) (w 0x1f0407d85310316 0x640268144944f 0x5bc06282e51912 0x24d434e86db12ca))))) (q (q (q (q (w 0x1834553862f0ee6 0x1524212896d1102 0x12fc40d886f0bb6 0x31607d85310316) (w 0x25941728c8919f9 0x51607d89350db6 0x30943cf8b150d99 0x21f46ec884d07a6)) (q (w 0x1094277857d018a 0x1dcc2a485450c62 0x289c43981450e76 0x341425f85db0496) (w 0x3163e085310316 0x12320a2c5db0d69 0xb9400c80790736 0x25940b78119022e))) (q (q (w 0x51449a869d0db6 0x176c2a4854507d2 0x12fc40d886f10ee 0x35f407d85310316) (w 0x34143e080c50076 0x13141e78960818b 0x311426a411791fa 0x12cc249872908d2)) (q (w 0x23f41bd83b50f1a 0x1b841f8842310e6 0xe2c43c85db070e 0x36bc6228ce48233) (w 0x176c1e9841510e6 0x11d42e28dce8317 0x106c4b085a3084a 0x21e4259894d0316)))) (q (q (q (w 0x255c3fe838b0012 0x46404a8531014a 0x45e43c838b022e 0xdbc2e384451029) (w 0x8040ff81208233 0xec12f85f90b1e 0x3ac259841709be 0x32ac08b81b508ee)) (q (w 0x1ac2ed820500b6 0x3ae43c811906f6 0x17420c89831325 0x4641bd811715a6) (w 0x17643880eb10f2 0x1ff42e0895710a5 0x41c085810d1326 0x14c42ed805d01ea))) (q (q (w 0x264a02ec06b10e2 0xfb2075c107021a 0x32ec5758bc3020a 0x81426f411798b2) (w 0x176c5ea85410076 0x156c680411980d6 0x2dc4438887b077e 0x176c26f803b13e6)) (q (w 0x10d464a418b89a2 0x1d042cc874307d6 0x305c308860d0cd6 0x24343c483bf0ab6) (w 0x37fc3cf887b193e 0x176c4f9809716e2 0x62c10284d11036 0x7c491439b80d6)))))) (q (q (q (q (q (w 0x1ae408180010432 0xbdc0dd86730d32 0x339c17382e105da 0x274c35a822f0db6) (w 0xa841cd803b03b6 0x30c0c582050656 0x176c4a68119001a 0xc1c0b1881b10ee)) (q (w 0x862081c17f00d6 0x268409f81198d7e 0x274c0ba822f027a 0x34544e3418b89be) (w 0x171459380be85ef 0x1ff45cf8102817f 0x12c0a1813d10b2 0xe4c2a14103824a))) (q (q (w 0x1c4c4c28167081e 0x10ac329878d0d06 0x2c6463c89c682cf 0x35940c086410737) (w 0x1504092814f0ffa 0x21642bf895d10fa 0x83c6a0859510e6 0x16ac43d83bf0ab6)) (q (w 0x194c4908879076a 0x8144a6887f13a6 0x21c412585db09be 0x15f42bf86de879f) (w 0x37644dc887487db 0x3192207c42510f2 0x13bc31584b50a76 0x26744408aa90c1a)))) (q (q (q (w 0x16945d385ad081e 0x10941f68d4110f6 0x21fc4a683cf081a 0x137c4e9820504de) (w 0x194c490871310e2 0xf3e2ed82490ed6 0x1c62207c6c310e9 0x150a222c451089e)) (q (w 0x261422288751a7e 0x123621285db0f1a 0x68c4ab897b0f81 0x1ac43a879f1226) (w 0x2b344e9844f08a6 0x194c51b8425091a 0x40c5a6448d8bb6 0xb9c26d81bb003e))) (q (q (w 0x17f42fd861105ea 0xfb42bb862b150e 0x137c4e9822f04de 0x106c21083b500d6) (w 0x206c4378877091a 0x24840ed887f06fa 0x1dac3c687290ca6 0x176c35a86db0492)) (q (w 0x25ec0a789088207 0xb9c07a817c87db 0x13ec64d448d855a 0xabc26b87df0cd2) (w 0x242443982e1024a 0x21644bd83ed1a0a 0x1f45de8083091a 0x21dc43883cf00d6))))) (q (q (q (q (w 0x76c43f881b10de 0x1ad436d878d0e52 0x3d43b643ed8bb6 0x76c48482e517b2) (w 0x2422262cb551a0a 0x21f226bc17f0216 0x1da42778cb5081e 0xf7c1da842509b2)) (q (w 0x108c2108729146e 0xe2c3c6865307e2 0x52c0a78bd910e6 0x1b6c26284d7024a) (w 0x92c43c85db028a 0x103c4938966881f 0xf2c43d440f8802 0xbb408f8ab711fa))) (q (q (w 0xb8408082e91a0a 0x2de40698ce705ce 0xf2e00680c30542 0x8142a0832b0012) (w 0x176c35a84df0db6 0x2534437887710f2 0x131603587fd03b6 0x2e646738ce905cd)) (q (w 0x274c36d822f041a 0x216415686b509be 0x206c43788770bb6 0xf3a106c1db10fe) (w 0x1ff4035820d098a 0x135e03583ce898b 0x5444c9809507ad 0x363c43a44fb80b2)))) (q (q (q (w 0x13ec0ab81930156 0x1aa407d81710f82 0x16426b878d02ea 0x1ac10684c5024a) (w 0x2ae3fe824b0bb6 0x1f0443a84450f05 0x5d40b880fb0326 0x1e3435487fd13a6)) (q (w 0x3412222c1250bb6 0x64c17288751b1e 0x1f7a262c7fd02d2 0x135e6c788751536) (w 0x245427dc0fb0f82 0x206c4378877098a 0x21cc35a86db03b6 0x1e7c092887f0bb6))) (q (q (w 0x11163fe844500e6 0x21cc03984fb0f3d 0x21dc437881b10fe 0xb9426b8d04898b) (w 0x21dc039879f098a 0x1b6c0ed881b10de 0x21fc2ed88730d6a 0x15041e5832a898b)) (q (w 0x131410684df040a 0x21bc43b8879088a 0x1b6c3fe81db129a 0x136a1e5c5db0d6a) (w 0x1f0409288fd148e 0x81407a80fb0a82 0x21e410684df0316 0x1e34394881b10de)))))))))) (q (q (q (w 0x37dc259418b8bb6 0x2d7408688fd09e6 0x285406281030726 0x114423e887d10ea) (w 0x1cc3cf8ca708a6 0xf7c1da85910316 0xe2c1f884230842 0xf2c0038009002a)) (q (w 0x1e3432987291242 0x21dc43c85db10e6 0x2ac3fe81db10fe 0x15fc6a041038802) (w 0x1b84229887b10fa 0x21f20c5c38b16ca 0xdf42bf842108a6 0x21fc2ed89231a82))) (q (q (w 0x5444c9420d83b6 0x21ec624876f15be 0x253443c818b041a 0x20820c5c24b10fe) (w 0x15f421185f5076a 0x29c42ad8d4106fa 0x9bc38c8b8f10f6 0x1cc26f89d3040a)) (w 0x24841d9818b0f3e 0x25342ed81030ca6 0x2ac3fe81db10fe 0x157))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252017190694215691),(1,14161445043),(2,14794586003383372562438),(5,1026919682631073927),(7,8412526041763293757582),(8,1026919682631073939),(9,657604719695413264),(18,9335043341597928783904),(28,262473514573395310948597170186),(29,1425454),(31,1139536065151607001),(46,4888642611587890346849313982365760),(48,71032730812568866141888670),(50,386605299826214757733571640212996262854666),(56,1504246261308596231),(68,1582191371073917348503010435743750),(70,842269899086766219),(85,113810057199663),(89,109415461452963107158966287),(90,83572547919905),(91,6494028612805793497224),(95,76473450479738995382894798),(96,9335079442422489530507),(98,8670654325015278256159),(102,282270278373146871828672757766),(110,103366643761299),(115,14262188209865131906935425040910566144882255701114243992715282),(117,84122774093888),(119,139100838338653),(120,7969948287086235893896),(139,1085463728135282833),(140,14905446625006609326090),(141,68916926097749931902288020),(155,117570471193471488694116358),(162,432),(170,990912328639144083),(171,119857371897991),(174,25942769225122153660669548427196984680334556897306),(176,121504424419388),(179,38689205310393034570194971),(182,9335133493863080427692),(183,1288047087694594070),(184,1288047087694594062),(185,1288047087694561294),(186,576477796478664718),(192,10604445729),(196,86871620321313),(198,111225787599529898595065903),(200,12987016787981636984849),(201,10603995169),(204,1008893188150403103),(212,80273610948643),(217,788210208669253766),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(231,15637995687),(239,792729753027199111),(240,139104060407989),(241,11275657350),(244,196819158507561),(247,563013732344275036),(248,788215157075591307),(249,101716571013289),(251,139100771688618),(253,1139543212648169641),(254,113810125045895),(257,8633913992245169840270),(259,933921),(266,10994520702001000833034),(267,10994736874783114616842),(268,10994736881380184383498),(270,1058442131310518414),(275,9335137998015013798062),(276,1053937981860438154),(277,1053944578930204810),(278,14020088509202183315548),(284,1139534415615213601),(287,626470506330030860124707995828),(288,8892384605701536342214),(289,1085464278830768296),(291,9298240006267967250602),(292,3383424),(298,11142342363015744405542),(315,12685041810),(327,2271877479334687806636249575604240),(328,576524531696025650),(333,4169401058205087760416),(334,139104060408025),(335,9335137998013805740176),(341,1115127105272572521701011130259565041342824454),(345,1441187617638187025),(347,12483723443),(348,12081062034),(352,1058448728716075162),(353,114859759342597481028821024),(358,9335079442970366541992),(359,139102986379445),(360,972877035583225992),(361,65894057876144379952562208),(363,61147003104703472063191119724500549698),(365,138554571948088),(379,8412728729038446862481),(380,96718788228419618550841369),(385,16443408563),(386,96718788228417968880746513),(391,7505387856700126030729720984199195),(422,2515266397298923014271456770277404),(432,856730678146176996341057290266),(438,8855148803290573307934),(449,1468216364308684806),(451,1085481323139809415),(460,1612342548104814662),(461,1085492869623144601),(462,1441222253865205792),(464,7416487435122425118868),(467,139104395993295),(468,132506990485680),(470,576493741612023834),(471,119860794843279),(473,3481963),(475,2332724719933924086383570313297926),(477,901257829322032526695904673803),(478,76472970792326687863947406),(480,8634067138824709456076),(483,12175256455500821782538),(484,76473450479740094760231119),(487,113253993013262),(488,9335137992516986142927),(491,10604380193),(492,9297870661063897899023),(499,1026942225639629000),(502,113254530023471),(504,113813212414094),(506,132506923163821),(508,132505983885488),(510,11745353863),(517,1504246261309063238),(518,1504246261309063182),(519,932347937873723439),(520,1504245711217672206),(526,936862535504150543),(532,123314603015258981840576578),(534,576478346570055694),(547,1026937277300465809),(548,72541378924527372957245482),(549,8670996659618042208395),(550,842260551693770785),(556,1085492868750647441),(559,4192714342500967080268905242941738442690011170),(561,130305953980587),(563,292761465650356238),(568,1522266157712302098),(569,1801502528748806162),(580,309519165997612314212440637474),(582,11437697476113717485606),(584,67707889363435295093293087),(587,1139530017031471169),(588,13873608931871713525801),(592,1135020363647705166),(593,123155504037921),(596,9298240006262598221958),(597,111833755868118620042059826),(604,8412728729038447321295),(613,905310946544746632),(615,9335110972568892022937),(617,1085492868750647503),(618,1558296054712647754),(620,1558296054712582170),(621,1558295504352788506),(622,37782510945674365235363871),(623,70371898638350),(626,8670996659068152176843),(639,122407429003680743806222365),(644,123314123386407213708361757),(651,1139531116543705242),(655,1139540462124204220),(657,11142315338119445266446),(658,563013731606028348),(659,1585320400450560032),(660,436884902009831455),(661,20804083734),(662,11438062285275519262770),(663,7464550728467797512414501032820766),(665,1657386791789256721),(666,4722852930459380867114),(667,9298240005718076661856),(668,8855419053355559501905),(671,1058448727440834699),(672,102815746965650),(673,12987084341976316444752),(674,12987084341976316444704),(675,12987084341976316379168),(676,12987084341976047943712),(677,9298244509316563935374),(678,1139536065151574225),(684,109412398870107956041179215),(686,27808651491857247890653213),(696,1630361895557636173),(709,70372099932182),(711,15638003880),(713,842269347116310662),(720,927820692370874383),(732,4722780864068108902429),(735,277331515939561726010775109666),(737,13429788193594314162220),(740,76170997623352613364146330),(741,1139539912234213546),(742,1139539913509036205),(744,139104395591853),(745,123709555286161),(746,1080994218401956027),(747,563013732679901276),(748,1135037413930541228),(749,129),(767,940873120095320660024565923891),(768,104576326593708772664172570),(771,4722722284284584083473),(779,1711436585125765173),(780,307042983687456028022492430370),(782,139104060145844),(783,1008926175781429306),(784,16443482301),(800,15033679905),(808,1139543212648112304),(809,3473536),(811,563003285641101341),(812,123155503128600),(813,563009333223759931),(816,76170739364449026380652689),(817,508960090113040416),(819,1441187618913386528),(820,14351864145614343323654),(821,3416427),(822,14499438098204019736582),(823,10671497351),(824,932341891634348167),(825,14315123789751604543522),(826,15704342585),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,1085491220020134095),(831,1026944424327389391),(832,87421308977176),(833,576514084792041504),(834,3547451),(835,932356186829086879),(836,1085497267669663952),(839,8855364983771751915550),(840,9298244509316631060680),(842,563013181447299101),(843,206715971444761),(844,3318039),(845,6936818032266620067982),(847,3288653839),(849,3514653),(850,113810125013137),(851,113810125037703),(852,3514655),(853,1085497266461343889),(854,132505044336841),(855,132502963200105),(856,277331515939638287204775952418),(857,14499591248083033849922),(858,3539072),(859,990912328437547147),(860,3186987),(862,1139543212648243401),(864,3350827),(866,114852565058373786924490781),(867,684627416971264024),(868,119853277724705),(869,3547439),(871,2312442301262406305528384630046738),(872,1135009922515615898),(873,94906506420738986611195934),(874,986399379740115086),(875,589390329183402365469699661432475378507790),(876,123159127375905),(877,3547447),(878,139102986403949),(881,4722848401019082522671),(882,1396207701423775800),(883,1711436585595797564),(884,8412728727938801459403),(885,3350845),(886,80273610948709),(890,1080977166776893528),(891,3547457),(892,3187015),(893,1085492869623087313),(894,14647165200672710262850),(895,3318099),(896,3318109),(897,14942313105852063088706),(898,15052993570294320398402),(899,711649014735487006),(901,87421510361227),(903,1080959577744744497),(904,12212194965348715659298),(905,3481935),(906,3514703),(908,131951059410991),(909,15839617226),(910,80273610948722),(912,131948912025659),(914,3383643),(915,3416411),(916,3514715),(917,2515266406971510306941989988876316),(918,1080944184179867760),(919,80273610948636),(921,3121505),(922,37783175028461018510786589),(923,871582328814471303771961622607),(924,1053922586415644778),(926,15101264077),(927,576496490189815840),(928,3449191),(929,24025776169),(930,131957099675753),(931,309519165923712734181814820878),(932,9335151511563211866284),(933,1080987069696835665),(938,1139526716819398811),(940,1693485416319975520),(941,8412661165696778182803),(942,810742502202212376),(943,842269349196808334),(944,96218677321870),(945,14020088508102268911676),(946,139102985822269),(947,1058470171944280203),(951,129207784136843),(952,9298244509316631068872),(954,563003285842886688),(955,4612122917624390877215),(957,68727195009084),(958,1008859097451470873),(959,1085463728806281351),(961,15101198489),(962,896344759624742151614636867626),(963,563013732679901244),(964,3440768),(965,842269349062525062),(966,3506304),(967,792338148881836467957459779616),(972,1139539913442296025),(973,113811198828608),(989,113811198828691),(1004,1013431425616298014),(1005,1441220604597805088),(1010,8892344072202021773345),(1019,1026919683100868776),(1020,1080987063387955233),(1033,1396179110765961254),(1036,119851062648859),(1038,15101296841),(1042,576511335945879578),(1044,1053941280395296874),(1046,96718788228419618752167965),(1047,125903880405126),(1049,8634058098081557733406),(1051,2329668603827925542803029412029136331589442111276283396130),(1053,31737402160198258094604322),(1055,1135006073687965820),(1056,10551749296938616569873),(1059,1139543212648104124),(1060,8782716688778993169534748322947094),(1061,123615100291544634567647238),(1063,124523528821360612035919904),(1064,29922832695026112912244742),(1065,576478346570022926),(1067,117269494144196338226946082),(1123,562985690770702365),(1130,8634121175970641477738),(1131,648587070180663312),(1132,4362469408),(1133,24025825315),(1134,125359158403281),(1135,113813011112078),(1136,8633923006042299809964),(1137,576514084792107040),(1138,3383583),(1139,2629919),(1140,68727194976312),(1141,132505110683753),(1142,114363102093451),(1143,1080987066072694873),(1144,13355924648406880313355),(1145,3449209),(1146,3088705),(1147,10551803340134145040406),(1148,96217938993297),(1149,8264979067335235330075),(1150,125358889861273),(1151,139104060407869),(1152,196819158614063),(1153,8855446048568736088094),(1154,70372502683670),(1155,70376529526840),(1157,576493741612089370),(1158,3408000),(1159,8633918497494601515146),(1160,576493191252230170),(1161,576514084523606048),(1162,576478346570055702),(1163,7708172398800220013494626989596701),(1164,3383611),(1165,986402131404865678),(1166,562985691509030944),(1167,2028448957264014187371642338213922),(1168,3481959),(1169,576523981403242534),(1170,7785554008),(1171,12550660243),(1172,563012083009781840),(1173,576524531696156754),(1174,1288046537804562457),(1175,68723772203067),(1176,10552519497137359413262),(1177,12322780866295170981919),(1178,3547423),(1179,1058448728514674830),(1180,2515288693821595256373964144181282),(1181,166029477404714),(1182,87421509361679),(1183,4612194984014454849553),(1184,11806425149669892284448),(1185,1080983764853334109),(1186,53332220182560),(1187,114363101986887),(1188,87421309051022),(1189,10671513742),(1190,227),(1191,53332488618016),(1192,28455182449),(1193,4722776342873476685838),(1194,114363102478537),(1195,123155906691105),(1196,63145347830456800377835441619514777626),(1197,170428664791078),(1199,68916815340722098231640222),(1200,8892357580805170086086),(1201,1062978716488294539),(1204,576496490458251296),(1205,995363693812990016),(1206,1139543212648366288),(1207,914289004512919580),(1208,4722803382066648186909),(1209,1139543212648317130),(1210,123709018415257),(1211,132506252411087),(1212,10671571097),(1213,10671562894),(1214,132506990485703),(1215,113811198828698),(1216,1013397337601638536),(1218,3514721),(1219,1139543212178546904),(1220,3449143),(1221,8855279415932480438384),(1222,3416379),(1223,981864992377716826),(1224,1134987379708313724),(1225,80273610948672),(1226,1008886590141939808),(1227,837749804301860922),(1228,120407194755214),(1229,936862535235526801),(1230,1139543212648317098),(1231,15101296793),(1233,1139536065151492249),(1234,1139536065151606984),(1235,1139531116141191322),(1236,123709555384531),(1237,196825936961634),(1238,3481903),(1239,125359426838732),(1240,8412710712440176369806),(1241,128650578780224),(1242,113813010702478),(1243,1058466322915647686),(1244,125359426765004),(1245,576487143736950822),(1246,1139544861244612796),(1247,846779546028318867),(1248,1139544862318485724),(1249,1026919682631098536),(1250,121510196142230),(1251,1026944424931451080),(1252,16980418780),(1253,13429788193594314203180),(1254,122105197422654854925770786),(1255,139104395944141),(1256,932332544376094859),(1257,70371965788174),(1258,1139536064883155144),(1259,3416445),(1260,15033172025),(1261,113812004135051),(1262,932341891634380959),(1263,14315123807345938333762),(1264,262473513392659557448776220682),(1265,87421510426771),(1266,102815008759955),(1267,120410617782426),(1268,123709823754385),(1269,842260551895662682),(1270,1058448728581857446),(1271,70373106745376),(1272,9335137998013403193519),(1273,932341340804694166),(1274,4722803382066446860314),(1275,936862533691826311),(1276,14698143891),(1277,851283146058317978),(1278,114363102470286),(1279,196819561267247),(1280,121508115685522),(1281,4722722284834474082321),(1282,563003285842837578),(1283,11806479192865420607517),(1284,138550947881021),(1285,871572052945076654060780355616),(1286,72543149920053637432442912),(1287,102262232326205),(1288,1139534415480660029),(1289,1135035756071886909),(1290,196820165247014),(1291,1855553423006302296),(1292,8301845566324644954248),(1293,927821796849270862),(1294,1053929181941620766),(1295,1139536065151598811),(1296,1053965465825337440),(1297,13356005721448725102666),(1298,436884901942657053),(1300,1026944424662892697),(1301,9335137998015148032176),(1302,932341891634380939),(1303,54408008319311277428695055),(1304,62126769430560),(1305,16107044921),(1306,132505715417264),(1307,3481969),(1308,138553499271261),(1309,102816485294234),(1310,1135039063399211180),(1311,508942496047685664),(1312,8412557569709665673355),(1313,576523978249035802),(1314,94904624852840719457837085),(1316,118757322809415),(1317,132505111232617),(1318,120410080764051),(1319,3449203),(1320,124528251687747438365638681),(1321,986402131606364295),(1322,8892375592454631850127),(1323,3416435),(1324,8634058125027579117706),(1325,115462009700441),(1326,104576031414278396255133725),(1327,8634058125023820988551),(1328,123153691705405),(1329,10603667486),(1330,114363101986951),(1331,8634062630277010899082),(1332,986391134476787871),(1333,9298244509318241820880),(1334,7584022584),(1335,1139540460647653546),(1336,128647558594598),(1337,1134993975368638494),(1338,8633913992795529773222),(1339,103366643843242),(1340,1666400589322010674),(1341,8634062628074497925258),(1342,1135039055009611832),(1343,113813010628743),(1344,986375739971518528),(1345,936862535235395729),(1346,13577312604388730871887),(1347,70375724220472),(1348,1058448728581857422),(1349,202317723697200),(1350,792729753027223687),(1351,1062963873080819824),(1352,1135037413930401964),(1353,65289742819552418518474886),(1354,102816753819802),(1355,8892384605702140330191),(1356,1135030266030194748),(1358,1085481321395208337),(1359,8265127720761850642528),(1360,1666395090623021115),(1361,8633913992245169733770),(1362,4722659247634904252433),(1363,12987070831177165439005),(1364,68727195140188),(1365,139104060408020),(1366,64639512227615910662074884141068034074),(1367,9335079442422691348680),(1368,981886983951605787),(1369,114363102478471),(1370,11693206324639258850398830625206598190873434079250),(1371,2170465435547780508135207559380998),(1372,139104060408019),(1373,4722776342873476685846),(1374,4722776328030002585614),(1375,576523978181787674),(1376,9335137994166656245968),(1377,130307229155533),(1378,196820165476422),(1379,94904624852840169098043423),(1380,990912328639144095),(1381,12765561280205473407007),(1382,1657456609636909104),(1383,4722848418613416288282),(1384,1058449279075868826),(1385,15772237994),(1386,8707921672962785788108),(1387,10551893412126692425745),(1388,11806425149669288181785),(1389,15053101672080754696236),(1390,128104917229738),(1391,71032730817082911062605962),(1392,8634058125577939419334),(1393,9298244509318241714380),(1394,9335151511563212128460),(1395,123617277192009961460531234),(1396,1053937981860438159),(1398,1693423836421038136),(1399,119859250946183),(1400,10552375329722481238038),(1401,120960976576539),(1402,10551893412126692392977),(1403,87421308977266),(1404,96218677100678),(1405,138544975421504),(1406,932341891634372743),(1407,576496490458316832),(1408,1085491220087177392),(1409,132505111232621),(1410,1085492869623054512),(1411,87421510402063),(1412,9298240006267967611082),(1413,76171182131347190535807180),(1414,20605305834445075151186452002658992134),(1415,792729753094414482),(1416,4237315833064222388369022851401518292576829506),(1417,34458075608697675058839570),(1419,106390194929469433955590176),(1420,132506453811420),(1421,2535581007851665260734022372622370),(1422,936862535235526815),(1423,68727127679037),(1424,1085496717980852429),(1425,138546116042813),(1426,1139543212648267957),(1428,7383693401798483610300883088785451),(1429,111838108835827811588194388),(1430,10551803340134145040398),(1431,4722848418613416312911),(1432,716152614832693362),(1433,132505983983792),(1434,13577366650333038387277),(1435,8892389116999087431897),(1436,8670987648019868237962),(1437,11806479192865622130720),(1438,76473450479740095162982606),(1439,247605539200129040543652315146),(1440,716156463526002802),(1441,132502963167313),(1442,936859786455957582),(1443,130306826453197),(1444,8412701699742960402574),(1445,139104395690157),(1447,1013426478417846350),(1448,123709823770769),(1449,1666400589322141749),(1450,113810125037713),(1451,114363102224523),(1452,932341891634348177),(1453,15637733510),(1455,10551947455322220896270),(1456,123616834470152191827386402),(1457,96218677100583),(1459,9335079442422691332250),(1460,1666395641519816763),(1461,1630433368712503394),(1462,16443138194),(1463,132506252443762),(1464,71032730812578761746538634),(1465,76473450448211049077776560),(1466,896344759033901351275193958474),(1467,138551150141612),(1468,98416425255046),(1469,8633913992244431536262),(1470,114852675792886373519155245),(1471,129206643695786),(1472,102816082509963),(1473,1058448728514699406),(1474,4722848400468722704410),(1475,1135039063399309484),(1476,8265123242997524987979),(1477,7969939309027394764934),(1478,120407194738827),(1479,1058470171944542378),(1480,1666395641519890514),(1481,129204025663563),(1482,11031603344631304355874),(1483,933945),(1484,1396179110363332646),(1485,12987016787981905813536),(1486,123616354679158742884614178),(1487,87421308977216),(1488,8892357583554284716208),(1489,7637758287067730985106),(1490,1666395641519890482),(1491,129207784546474),(1492,111225898279992691517685777),(1493,4722722293080878473238),(1494,1135030257842659389),(1495,87421443252359),(1496,927843788423544859),(1497,1080966175754420251),(1498,1008859097048801307),(1499,8634062628076712550547),(1500,13577366650333239771216),(1501,12322934001327489499150),(1502,927828388952268815),(1503,163425616307353245215308726278),(1504,138546317779008),(1505,96217938993287),(1506,120407194804371),(1507,96768768688296),(1508,842269899086995624),(1509,846779546095444138),(1510,14832787611),(1511,76169927342868727937564704),(1512,16443482292),(1513,98967590600768),(1514,788217355763310656),(1515,9298244509318241452204),(1516,842260551895662656),(1517,986399381686542483),(1518,103366643884202),(1519,139104395583661),(1520,138553095626845),(1521,8264857502583775559738),(1522,54408008319311827923263546),(1523,123155503587356),(1524,72846193360505497414140073),(1525,927828394523099279),(1526,1139543212648366256),(1527,12322906976431257542726),(1528,788217355763310608),(1529,846779546699251858),(1530,282270278373146871829478203407),(1531,995414278193504406),(1532,76473450479740095162712240),(1533,1058470170803527855),(1534,1135030815786991828),(1535,138553566380233),(1536,50032074285083),(1537,9335133493863080468652),(1538,15101296729),(1539,1026944424327389329),(1540,96768768532615),(1541,8892141388779454971934),(1542,1657386792527601711),(1543,8633913992243559088167),(1544,247606446115881703097323814922),(1545,1026942225639661710),(1546,12064621012759039246370),(1547,4722848418062922276878),(1548,8892357587952868196564),(1549,96218407903247),(1550,12765628834750780792858),(1551,13355929156955920621615),(1552,9298140884736309698590),(1553,139104060145757),(1554,1058466322915647630),(1555,1013423729169260689),(1556,1080981022584717456),(1557,1085492869622997145),(1558,128104850071694),(1559,8634058125027780444298),(1560,842269899086880907),(1561,6936818041062713122950),(1562,1135030265493799005),(1563,1026944424931451097),(1564,1058470170803470504),(1565,9335137989217175961781),(1566,995415378242396298),(1567,139102919499930),(1568,7637740263871517638790),(1569,91819892392071),(1571,1612351895698735142),(1572,8670996655768945770638),(1573,9298086833846011830353),(1574,927820694585745436),(1575,9298244509314483323048),(1576,981899631557959818),(1577,16175112368),(1578,53330609184793),(1579,1085491219147350155),(1580,96217938968721),(1581,932341339932188702),(1582,11806925115751668318240),(1583,15827788350986566361114),(1584,13355924648408021327914),(1585,117111814414470),(1587,1414190210337841178),(1588,527418073891008798754985894024),(1589,8597119600882410184846),(1590,103366643605651),(1591,837753097937174585),(1592,1135006073687965813),(1593,124806650757288),(1594,927820695726858321),(1595,138554572185712),(1597,950362888018804883),(1598,1058449279075877039),(1599,123615100178952994481725446),(1600,153824247165813226898073070772647151149090),(1601,13577871088677286715496),(1602,120410617364555),(1603,8080516174183870578843),(1604,1396179110363332630),(1605,1139513522210095258),(1606,927820695726317583),(1607,139104395993293),(1608,8265123210014256840797),(1609,9335061411529963667552),(1611,792354169362632225026371485720),(1612,1139536065151565969),(1614,810742502202146832),(1615,128650645602354),(1616,3367548648892260790728930442054176270729756678),(1617,10671571079),(1618,11806425149670160719904),(1620,777516413555760094553181634604),(1621,94018513068170),(1622,8265069173412978876431),(1623,122408351372412926619615298),(1624,747805852612901954708832616486),(1625,123315045737123898500644930),(1626,119853277749312),(1627,1842027227001487394),(1628,8670956117324985655441),(1629,96217939001489),(1630,30226724559579281910980614),(1631,1085487920612253835),(1632,16616688732437931716369072554770653190),(1633,1085496716705767594),(1634,123709555335313),(1635,13577312602188029632529),(1636,792352656434416219274722344992),(1637,76473450448213248101212364),(1638,792729753094307879),(1639,14351864145615215845386),(1640,8412728726838752960665),(1641,10201014300),(1642,13825065017),(1643,8412728728488490205391),(1644,10183021592041931055122),(1645,1026944424863801489),(1646,1445718706331541530),(1647,960671695881713977011655163933),(1648,206715971575864),(1649,111225898279994890541080593),(1653,122406174417886809864421391),(1654,1139543212648169648),(1655,132506252443793),(1656,1085495068646301872),(1657,1558357077675171866),(1658,15771852939),(1659,70376529526809),(1660,1058466323049865370),(1661,9298140851200600834080),(1663,12987070831177367224352),(1664,576519582752784426),(1665,9335133493862006169661),(1666,1245241),(1667,12987016787981905428497),(1668,1441222253865304096),(1669,91281500151093737711550502),(1670,16442941589),(1671,9298140877039728304144),(1672,1135039055009423421),(1673,1080983764852793371),(1674,123708548259985),(1675,1139536065151049873),(1676,65288783431208759402250376),(1677,21269960407058144679213519957207040032),(1678,12987016787981637378080),(1679,111225787599529899735916561),(1680,20771215915288153484462613428554760226),(1681,16175112400),(1682,9335137998015013806255),(1683,1135030259252355168),(1684,2744448),(1685,15033565217),(1686,995412625906122888),(1687,16616688715104353277841031299877453839),(1688,1012721392766666868564733173774),(1689,98967590600732),(1690,1080962878159519856),(1691,8892357587952868122828),(1692,594245071879327059109264850984),(1693,203417369329699),(1694,1026944424797208776),(1696,1612351895698735151),(1697,113647882318670430227349560),(1698,708177872841491411418101317646),(1699,7600896314764337471503),(1700,995409880751382726),(1701,986402129592967232),(1702,563003285104230429),(1703,1134990677303369817),(1704,837753100084912186),(1705,9298240005716868702286),(1706,932341340804694163),(1707,9298140900131283918875),(1708,927820695726727249),(1709,35738154827808),(1710,292766414593564689),(1711,13651725653608265285682),(1712,139104396017889),(1713,70376529731640),(1715,1080943081916342300),(1716,96718788228419618752159773),(1717,416),(1718,1080950782188978209),(1719,1026944424058912921),(1720,10671538191),(1721,76171182140359338062487722),(1722,132506520920271),(1723,128649974259743),(1724,259992798496344135259270774818),(1725,886396503889432470876431417416),(1726,353),(1727,12482723897),(1728,289712729499793042214287368198),(1729,1837511533753065478),(1730,1135035757280256099),(1731,11584825526706189361181),(1732,11585118260681968443421),(1733,711599530671603742),(1734,119857371111451),(1736,792375319292005978597656698912),(1737,76171182131347190535807123),(1738,6899798441129268748321),(1739,76472970792327787375550618),(1740,83572547854352),(1741,842260551895662620),(1742,65289410679054060817121415),(1743,93469629595694),(1744,856725236946700783730016108570),(1745,5387070839945555353633),(1746,13355960682152842616874),(1747,109415387251655095773298730),(1748,8892357563211104788655),(1749,13651644576712425685042),(1750,428),(1751,134704805863570),(1752,9298167939323516395550),(1753,1062978719843836079),(1754,1441220604597854240),(1755,2150183032896596138257680794451978),(1756,86447494099215536036773902),(1757,16912490610),(1758,8080525187430506422427),(1759,139102986330258),(1760,7969898764532966391943),(1761,1666447868389384299),(1762,4722848401019082498074),(1763,132506990543048),(1764,8855148803290908991518),(1765,120960977428627),(1766,65894058065312060130459680),(1768,8855364983772758269967),(1769,7748434236364347834515),(1770,11585690221133783449626),(1771,11409670183),(1772,1080977166776803392),(1773,8855274878243026100282),(1774,67797767510161627584789409332214644768),(1775,262473513392673069347169959946),(1776,52174349017582079009859655311515041832),(1777,15369224225),(1778,8634058125026035843231),(1779,11806970119862775840800),(1780,12322906976431257542670),(1781,1139534415615557696),(1782,1139534415615557660),(1783,119856968712249),(1784,8634058070595042140224),(1785,1080950779504238625),(1786,111225898279994890608189487),(1788,1630361895557537869),(1789,1053944575104409658),(1790,1360145915297792047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521993 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae0558bbd079d 0x24841bf85850af1 0x76c2ed865307da 0x264246410390e2) (w 0x327c3128d408317 0x5f2106c87f10f6 0x21d4259838500ba 0x23f453c897708d2)) (q (w 0x21e41138b211102 0x295c200824b129a 0xb9c07a8d05121a 0x1ad436d8b99041a) (w 0x176c329892103b6 0x40c2078859055a 0x25ea02ec87f0156 0x17438c89d300d6))) (q (q (w 0x1b6c5cc8d050316 0x40c20788590d6a 0x21fc2ed81db0156 0x10cc0d1891280bb) (w 0x8f438883c68157 0x1b5a081c56507ca 0x4720c5c27b00e6 0x28845ba41a3891e)) (q (w 0xb32106c8b31162 0x1cc40642cd9392 0x1c3c39f43c78f5e 0x62e0c586b48797) (w 0x68a1e7c4d30481 0x2842c941a3892a 0x61439743ed800e 0x345469e440f9326)))) (q (q (q (w 0x1a0c2f1865a888b 0x2ddc568448d923a 0x9f439f448f8582 0x135e201859c898b) (w 0x20da27dccb715d9 0x164e17d82fd0c52 0x1cc42a185df1551 0xafc5ce45438492)) (q (w 0x24922e0c63b0bd6 0x16f465b45c78c1a 0x14ec65984990b82 0x1dac3bc85c7097a) (w 0x1f5c3f482490eae 0x1706306865d0fc2 0x1fa43ee833d196d 0x17046b145df8fae))) (q (q (w 0x17063f3860d0cba 0xd2a2fdc60d19c1 0x164c15f85df060e 0x16ec38286eb0bf6) (w 0x2aa43ab87790b7a 0x1f5c3f482490ef6 0xd2e306865d0fc2 0x12dc25e82490ed6)) (q (w 0x16ee2e087e70cba 0x16ec1248543142d 0x183432e87e70b82 0x17b41aa87de8a87) (w 0x19742c483970c5a 0x15fc66387de8b13 0x111433f87930fc6 0x1ed43f5855717fa))))) (q (q (q (q (w 0x16241a5847d0976 0x9243bd87570ed6 0x18cc32e85c7096a 0x267a1a5c5430c1a) (w 0xd2e2a1834b09de 0x1dac1a58cd315d9 0xd2e306865d0492 0x154a222cd730b49)) (q (w 0x203225dc55519a2 0x27ea2a1c8111252 0x16266198a41043e 0x20c22ddc42511d5) (w 0x17060d681b118c2 0x22422e3c1c31791 0x2b722efc8b1159e 0x1bc09b42438486))) (q (q (w 0x1c722fdc17302de 0x16c2a046258296 0x18c6133803a8c5f 0x31f217cc2f91981) (w 0x91e1108445048e 0x29a42a04445929a 0x2ebc312817a8d3b 0x2452312c9e51662)) (q (w 0x12fc3e846c3824a 0x1b7e27b87f08d9b 0x2b7a370cbc50e39 0xecc05946eb8896) (w 0x20ea059c65310a6 0x2a1c16282370916 0xfa457f873f120e 0x20e46be85450a92)))) (q (q (q (w 0xbfc0d285db111a 0x122e3e884bf10fe 0x6842ed8aa510a9 0xbc43d8887f0fa2) (w 0x1cfa2a4c87f0fa2 0x131446747118bb6 0x81c388887e8e77 0x1db658085548ed3)) (q (w 0x122c45a88c31609 0x22d4230876904de 0x215439d85490916 0xbc443f82070bb6) (w 0x2c8a245c87f0fa2 0xc1457f87b11a2e 0x122c43f88551186 0x81c2ed82490dde))) (q (q (w 0x49c3344305972e 0xd141778673155a 0xafc3c686a90fe2 0x1fc03c84c5147e) (w 0x9f444686b50dae 0x176c4608839040e 0x136a093c85510fe 0x1ca409c89150196)) (q (w 0x2e5c39f45498f1a 0x21fc39dc5db040e 0x215452589fe8ed3 0x1dce229842106fa) (w 0x1dca40ac12d0fe1 0x1e243a0876904de 0x1da609388cf0bb6 0x1e343548b5f0fe1)))))) (q (q (q (q (q (w 0x176c103876900d6 0xd0466788568ee7 0x2154460888d1072 0x33e4487482190fe) (w 0xba408f80d301aa 0x2cb443588210a52 0x1dcc45487f10252 0x25438e848b116a)) (q (w 0x215444686d7011e 0x3d446088390d6a 0x1ac0b8812510a6 0x21fc18282070ed2) (w 0x2562ed878d0d52 0x234c4d384971741 0x230c27b8aa71152 0x176c45a84b50a8a))) (q (q (w 0x1fc443f8305040e 0x5c41378125012a 0x20e43b4806b0dae 0x81c42a88c1111a) (w 0x1ad409388cf10fe 0x176c3c689850d52 0x3941a08064812b 0x1c1428489cd0d16)) (q (w 0x109c63f86770cd2 0x24cc2068391003e 0x4a40638271010a 0x18f424380e680cb) (w 0x15ea072c2c30692 0x232c0ed825b0b2e 0x39446989d50ca2 0x1a0c0b384270806)))) (q (q (q (w 0xed427584ef11c6 0x1fc409688a900ca 0x9bc13a8125018e 0x2145d586d702e2) (w 0x275c37780951136 0x1aa438a8741135a 0x243412486b50d46 0x20e43c687890ca6)) (q (w 0x215446188c1111a 0x81c45a81130bb6 0x2c4245830510fe 0x62a032c127119e) (w 0x176c460888d1072 0x1943d8887f040e 0x1b7c341406590aa 0xc1410388b50bb6))) (q (q (w 0x2e343704095884a 0x194407848b175e 0x21ac6ae87f08163 0x203c2458979029e) (w 0x2c43d8827b00ca 0x21fc04a88a9018f 0x2c7c43f409590aa 0x39e6a687f081cb)) (q (w 0x21fc10380e512d1 0x11e467c41278bb6 0x1ec413d89688253 0x176c42a80b18162) (w 0x59e072887f040e 0x353457f86a302b9 0xb0e285878d0cae 0x1ec4312886b026a))))) (q (q (q (q (w 0x59c454812704f6 0x223441c80e50fe2 0x22d42ed88551182 0x122c182887f040e) (w 0x21aa072c065101e 0x1a1431287f1148a 0x33b43d888cb0d6a 0x122c2ed826f04f6)) (q (w 0x234c04a8065101e 0x28fc46788a901ca 0x25a443f8855040e 0x2c443f82070bb6) (w 0x21fc10385db10aa 0x39436e88d28163 0x49e27780b1065a 0x31e42a80c710fd))) (q (q (w 0x2d5c12b8b41160d 0x203c2458327040a 0x2c4196809500ca 0x21542ed86b50d96) (w 0x2acc27b8cf282cf 0x23b40a3871d0fe2 0xc1445a8167024a 0x22a404a8065101e)) (q (w 0x176c063878d0e52 0x59e058887f141e 0x122c43f8625141d 0x1960588065101e) (w 0x226c6ac8c8d1bd1 0x1944548305116a 0x31c42a878d0e2a 0x9ec0b340b18bb6)))) (q (q (q (w 0x215443f80650f62 0x37d2058c8cb0162 0x9243418757024e 0x2c414f88cf087e) (w 0x39446980650f62 0xc1445a8207012a 0x19642a85db10fe 0x274111800715f1)) (q (w 0x20e41aa845e812b 0xfac49c40b19182 0xd7c2f485ed05fa 0x20e4198832f0162) (w 0x320c6d940b19182 0x15fc058886b18fa 0x2c6196859100ca 0x19446180070b11))) (q (q (w 0x1622063caf70296 0x192072c0651186 0x81c36181279702 0x31c407865f01ea) (w 0xc161ae887e82cf 0xc45bc8321065a 0x1ac134826d04de 0x245442986ef024a)) (q (w 0x197c07a80650492 0x16d45898a048723 0x230420f80b3076a 0x1094429806b1196) (w 0x22a43ba8777072e 0x2cba059c2070cbe 0x2cc44d8b171626 0x1ddc3ba84f5072e))))))) (q (q (q (q (q (q (w 0x1cc446588c11152 0x2ce103865f0492 0x19e438b806f0881 0x16d424387050d66) (w 0x167431e8763072e 0xed419688e30d06 0x10045a48c3309de 0x20e40598bb702aa)) (q (w 0x19446188c1111a 0x30c1c882051196 0x59c38e80db01ae 0x194c1d982490ef2) (w 0x2454429804d00d6 0x197c063880f01ea 0x178c2ce406f840e 0x13bc1da88cf0d06))) (q (q (w 0x22a40aa84ed16e6 0x25a43f8826f025a 0x234c43f8c33065a 0x194c48a83b300de) (w 0x230c38e80d701b6 0x232c32f80f500ca 0x203c0b38391040a 0x233a037c207018e)) (q (w 0x226c6ac8b9b0532 0x194341842513ee 0x197c1248731040e 0x21fc47f835c8167) (w 0x13ac1da859d0b5a 0xecc09280b309de 0x92432989150dde 0x814465865f01ea)))) (q (q (q (w 0x31c40781670722 0x1bc604826f040e 0xdfc5f743eb80ca 0x226c33489df0856) (w 0x296409c84f309e2 0x230444688391152 0x197c3c687151196 0x117e4b4887e8883)) (q (w 0x234c1da859d0c6e 0x13bc22083eb09d6 0x2cc1d98125009a 0x9bc329891510a6) (w 0x54019802b1812 0x197c07a806500de 0x59c1c882051196 0xce10380c7101e))) (q (q (w 0x136018802b126d 0x1c745bc80d70581 0x59c019806f809a 0x1bc032403380ca) (w 0x1bc67a812700df 0x2ce2ed891480df 0x203c09280f5040e 0x2bd440740c78296)) (q (w 0x28b461887b11136 0x236032821f011a 0x74407a82a105cd 0xc84196845e824f) (w 0x214c035826d024e 0x23413780e5101e 0x1e3435a86a90db6 0x176c032821f01ea))))) (q (q (q (q (w 0xcaa046c207018e 0x23438e80d716f2 0x109463a8a8e818f 0x14d438a85ad1bd2) (w 0x176c44d88cb0f1a 0x22a410280d71976 0x23438e806f176e 0x31c032825f00d6)) (q (w 0x81c0358853101e 0x5ba063c5db01ea 0x3963c686a9102a 0x39440780c71291) (w 0x3d41038bb71152 0x23438e85db00de 0x1940548948818f 0xe8c57188ce81cb))) (q (q (w 0x271c46984210ec6 0x279c27785150972 0x1ac40a88a909d2 0x394407885302de) (w 0x1e3412486a90ef2 0x232c07a82071186 0x30cc19680db00de 0x23438e80d70bb6)) (q (w 0x1940638033116a 0x5cc5fa816e8067 0x9bc46c406f911a 0x21fc0328c09011b) (w 0x2ee2019c2070066 0x254451b80c78afe 0x36e137830481af 0x155a072cb731381)))) (q (q (q (w 0x147c2fb41279362 0x86c0fb41678752 0x3ec03782e284db 0xcc62c880f1a36) (w 0x1fc450783330682 0x1aa43d88d170fa2 0x1e243c6828d1312 0x230c46088390e7e)) (q (w 0x25c2037c66500ca 0x18c52c4305833e 0x81413243218846 0x1c1430584fa84cb) (w 0x16b42d985b10c8a 0x20e42bf84bd0bce 0x1e2447988c1111a 0x121427782490eae))) (q (q (w 0x81c32f89130d06 0x35c46943919196 0x21aa06bc8cb0722 0x8dc63e81bb0672) (w 0x7b42f0863b065a 0xce603288c11072 0x21ac65482a30911 0x17ac31b85bd088a)) (q (w 0x194125888d1072 0x24344c682490eae 0xe4646985910bba 0x1de41c886230671) (w 0x35c48984850492 0x1a0c4468caf0d7e 0x234c460865f040e 0x21ac1518ca88673)))))) (q (q (q (q (q (w 0x1644032824b088a 0x19ea151c90d131a 0x8ec31a82a30932 0xce42f385ed0c6e) (w 0x20e46578cb30d7e 0x1e2447988c1111a 0x81c34182490eae 0x234c06b85dd0cbe)) (q (w 0x197c1038913097a 0x230444682d68547 0x18cc2c882490eae 0x121406b82a3097a) (w 0x81c32f89130d06 0x332459d886a81af 0xa8e179820700ca 0x197c12486ef10fe))) (q (q (w 0x127c68c899c8673 0x258c555894d03fe 0x2704366858f0402 0x234c5f685c50ca2) (w 0x244c25a80650672 0x197c103868309de 0x18b20ffc0d7119e 0x21fc179835b0eca)) (q (w 0x256a100c2070afa 0x16742b983e31af2 0xc244ad43398b36 0x99c5e581d110d6) (w 0x182c3168339040a 0xd6c19682370c92 0x223441c82f311b2 0x2624479820700ca)))) (q (q (q (w 0xecc12486ef0f12 0x16b443f84ef0ca6 0x1e2447982010bea 0x121427782490dde) (w 0x233c0ff88cb0d06 0x81c32f891301ae 0x7fe57389ee81af 0x81c06b80e711a5)) (q (w 0x35e43f8207011a 0x744073c37d1429 0x1ec404d8b590842 0x194218843f1136) (w 0x98c5e34201884a 0x81426b889a84c7 0x15e413182690842 0xecc03281f5039e))) (q (q (w 0x15f42fb85ad0ca6 0x1d0410088cf0bf2 0x35c212865f0f12 0xdf42018b44839f) (w 0x16742bc83b5084a 0x1940e78267040a 0x17dc2d686530766 0x17e42be8ced1196)) (q (w 0x1e243a08201119e 0x9bc06b84250cbe 0xb1448f41cf8e76 0x18b411b8397096e) (w 0x1e24479835b150e 0xbcc131c2490dde 0x99c102859d07c2 0x15f40e781d103ce))))) (q (q (q (q (w 0x33b42fc85ad1196 0x20e410088cf0bee 0x81c03288c1111a 0x194c1d987890e82) (w 0x9bc06b84250cbe 0x12dc47140d78e76 0x10e40dd8caf0e06 0x1f6c1598281087a)) (q (w 0x1fc20e7c2490dde 0x81c1798201940e 0x234c32f82490dde 0x108a06bc87f01ae) (w 0x99e1e9838b014e 0x295219ccc6b0bf1 0x2a245fd802d16b6 0xc2c482402d93da))) (q (q (w 0xe462ed891515fe 0x22d446189a51645 0x154c4f783e181ae 0x21fc06b88b5040e) (w 0x109406343e38bb6 0x31c58c88ce818f 0x22d446183e311ba 0x9243ab88cb01ae)) (q (w 0x2dbc45a40c78bb6 0x341454343e381ae 0x35c45a84cd0afe 0x1cea1f5c4b50bb6) (w 0xfac60387b1051a 0x26942a983e3119e 0x22d446180c711a6 0x2c0a063c87f01ae)))) (q (q (q (w 0xf84469863f01b6 0x81c46184ef134a 0x36e2ed80d7116a 0x1de406d84c90a9d) (w 0x22d42ed82490dde 0x1f421f0c0c701ae 0x153c25a83e114a2 0x924377877901b6)) (q (w 0x22d406382070bb6 0x21fa06dc87f01ae 0x1fc412487790d8a 0x13bc4d288d31b76) (w 0x232c06b88b51186 0x22d42aa80db119e 0x234a063c0c701ae 0xbc457f806f0402))) (q (q (w 0x22d41038d150fa2 0x92437780c701ae 0x1ec414688d880df 0x22d2037c20700de) (w 0x36e46180d71856 0x14545e68c7b08f5 0xcc1d18c190966 0xcb450785f9146a)) (q (w 0xbc439f8aff04de 0x1bec10380db0fa2 0x31c1b8806f119e 0xce46180d7116a) (w 0x23641378243189d 0x1bec0198ae30b1a 0x194461806f119e 0xdbc06b88b5040e)))))))) (q (q (q (q (q (q (q (w 0x176c43f80c706e2 0xa8c0588afe8067 0x1bbc3ab876b10fe 0x2534103865d0492) (w 0x28ac46940658066 0x1bbc137832d0546 0x21fc12488d915fe 0xcc10388c30bb6)) (q (w 0xce5cb8065119e 0x371a032c5ef15b9 0x1f7a037c36f0b9e 0xed418740b1826a) (w 0xaa42368608818f 0x1d343a786690dfa 0x7b42f085c30c32 0xe54028801b0476))) (q (q (w 0x1b2c623825b1376 0x295c32989210d6a 0x156c68083e5121a 0x36e19f877a81af) (w 0x1552100c60d0f0d 0x18343e989a50a9a 0x1f2c26384b5124a 0x2b02103c0330f9e)) (q (w 0x1f2c26182070df6 0x19546828906840f 0x90e10384b50fa6 0x90c151c60d0065) (w 0x1ed2103c2070fa6 0x1954277863d0692 0x9243bc85530fa6 0x195415187c1040e)))) (q (q (q (w 0x34a45f742438fa6 0x1f2c4c382428553 0x52c3404243840e 0x1cfa187cc591976) (w 0x5e21b7c5db1a0a 0x11341b743e18d02 0x1f3c1878791051a 0xdba187c7c10486)) (q (w 0x90c3e787c104fa 0x1f04226830f0f7a 0xdbe5218032861f 0x5ec09287b50666) (w 0xc3c3df87c10bb6 0x1ef438789d287c7 0xf8c035808b013a 0xf843e085db0486))) (q (q (w 0xcd4092836e813b 0x81c3e58c990fa6 0xc3c3df87c10bb6 0xab4019409d813a) (w 0xa346ae87b487c7 0xc3c3df809d0f22 0x2763e082430f9e 0x176c52183330f69)) (q (w 0x2d841ae430f8f82 0x1d24391832d0302 0xec1c9826d0982 0x1f342ad8d410aea) (w 0x1f0429887c90f72 0x2484536857f013a 0x182c35a86f70ca6 0x18343e9860f0c22))))) (q (q (q (q (w 0x34143c488f315da 0xcc12187cf0bb6 0xd740c08c9686bb 0x2742ed86b50dee) (w 0x1f4a1aec2431a0a 0x2bb43e28aff1422 0x1dac09f81651676 0x92418789050dde)) (q (w 0x34141ae87bf07c6 0x176c12187cf0066 0x27604e87b70f82 0x1f042ed8d0515fd) (w 0x90e2ad855882cb 0xc3e27884f313bd 0xab455f8af30521 0xabc1528ab686bb))) (q (q (w 0xe84014804687c7 0x108a014c4b30242 0x3ec04e43eb876a 0x110628a84e88807) (w 0xf3a222c44f083d 0xf3e2c783710746 0x117e1d9855b0b35 0x11b619b82a70625)) (q (w 0x2e3c1e9825f11bd 0x121e07a84b2890b 0x1482244ca971585 0x19845a8837706f2) (w 0x125e0358af88917 0x372a24cc245178d 0x18d449544c18c86 0x194c1d98599165e)))) (q (q (q (w 0xaa2261c5db077e 0x1aec1c086fd0732 0xefc6808215177e 0xaa62ed87890e82) (w 0x220443d820110f9 0x1ff46e48d8a8403 0x37cc4b4439994c6 0x176c434887d0e42)) (q (w 0x20943bc85fe899b 0x135e2ed82491216 0xcfc3fe812b06dd 0xf5c6f18d171102) (w 0x176c3ef86410302 0x13ee17a8b1a86df 0x10b62ed80850859 0x16fa1b7c36f10b1))) (q (q (w 0x2b1443e451f8476 0x151656288688a43 0x7ac15682eb1bc1 0xab4129858a8a9b) (w 0x238a129c5db157e 0x176c25f8cf701de 0xd7e2ed835e81df 0x18aa1acc5db06b1)) (q (w 0x176c31645598bb6 0x16262ed85e68af3 0x18fa2c5c5db0c71 0x176c2f4458d8bb6) (w 0x165e2ed863a8b1f 0x18f22a3c5db0a8d 0x176c1ad45cf8bb6 0x179e2ed85ec86b7)))))) (q (q (q (q (q (w 0x238a2f4c5db10a5 0x176c48245eb8bb6 0x9262ed82488bdb 0x194a2f7c5db0f11) (w 0x176c48845ff8bb6 0x18962ed89168c1f 0x305a2dcc5db0b71 0x176c491462b8bb6)) (q (w 0x18d62ed892a8c5b 0x242a31bc5db1751 0x176c4ac46398bb6 0x18f62ed86e28c77) (w 0x27ba31fc5db12e1 0x176c4e946538bb6 0x195e2ed8b108cab 0xeb232ec5db13e9))) (q (q (w 0x176c50143ad8bb6 0x19862ed8a0a8cbf 0x290a332c5db1a85 0x176c54346818bb6) (w 0x1a2e2ed8aa48d07 0x137a351c5db1575 0x176c1ce44df8bb6 0x1ace2ed878e873b)) (q (w 0x209235ac5db1091 0x176c22446bb8bb6 0x1b0e2ed8b168893 0x35a2362c5db0dad) (w 0x176c55f46cd8bb6 0x1b762ed8ab48daf 0x20b2303c5db0c0d 0x176c68446df8bb6)))) (q (q (q (w 0x1b8e2ed8abc8dc3 0x14d2387c5db1a01 0x176c66445358bb6 0x5d62ed81748e2f) (w 0x2f3a297c5db0a5d 0x176c148471d8bb6 0x1c8e2ed8b7c8523 0x2832169c5db05a5)) (q (w 0x176c39b473b8bb6 0x1cfe2ed8afe8e6f 0x2e123a6c5db19c5 0x176c67b47638bb6) (w 0x1da62ed89528ecb 0x379a3b9c5db1bb9 0x176c0c547778bb6 0x1e1e2ed8dc48317))) (q (q (w 0x13122efc5db0bbd 0x176c1e544c58bb6 0x12362ed848c8797 0x2aa17cc5db05f1) (w 0x176c16140ab8bb6 0x15262ed85488587 0x7fa182c5db0609 0x176c13141ff8bb6)) (q (w 0x73e2ed81ce84c7 0xd7206bc5db01ad 0xbcc3cf435d8bb6 0xbde17b8cda8bb7) (w 0x21ca390c72110d1 0x32d460e47899b4e 0x1e3e6a788b68f1b 0x36b23d8cb890419))))) (q (q (q (q (w 0x23623dbc50118be 0x6cc1378bf10336 0x366c5ec878b161e 0x6ce0a583fd028e) (w 0x1c3a3dec1970e7d 0x81401987c58ab6 0x286c0d983bf0a82 0x263a3e8c3fd1882)) (q (w 0x6cc1fe87d10d3a 0x1ce411085408d3b 0x249c0d983fd0d3a 0x1a76179873487fb) (w 0xff239ac60d0af1 0xc520d9c1b31702 0x4d4280833f0c76 0x21c4219894e862b))) (q (q (w 0x117e22f85fe87fb 0xcd42cb463b912e 0x1fc631688668fa3 0x219a407c57f188d) (w 0x10ec64048159a82 0x20961568c9e9043 0x2172416cd4110f5 0x20de43488610cc6)) (q (w 0x36a3b1c2ad0ec5 0x35407848398a16 0xe7c1d584cb0966 0x42c46e89a50a36) (w 0xdd424e811a81ab 0xeae4a68b08873f 0x132e37889d70b2d 0x1742424c4f5129d)))) (q (q (q (w 0x1952122cb4b048a 0x14741bd45d180d6 0x214e0cd8012909b 0x21643ee819f10c1) (w 0x1b7c1998cdc90ab 0x1fb443d8867026a 0xccc340486b914a 0x22364ec8c5c90ff)) (q (w 0xd6a058c0b110e5 0x226e179857911ea 0x22a60c2812d0859 0xabc45ac381156d) (w 0x1d0c170862d054a 0x298c3ff81db18c2 0x51436d8807143a 0x17fc1d985ef0e82))) (q (q (w 0x9bc2fc87ee8fff 0x76c32a880f0afa 0x22a46f484251a82 0x17bc3a087ff010a) (w 0x202a3ffc5ff0e26 0x1ffe3ff87ed1152 0x86419687bd0001 0x81434c86b90646)) (q (w 0x137c13889cd10ae 0x3d44338d710caa 0xb945cc82a1054a 0x19d445c81db12b6) (w 0x256a000c1450db6 0x76c2ad874307c6 0xd8c1c08d410ac6 0x156c0ed8c610af6))))))) (q (q (q (q (q (q (w 0x17bc3a081450db6 0x41f1c5ff0766 0xecc2e088a90ffe 0x22d431640018bfe) (w 0x156c0ed8c610e86 0x20240c387ea8b83 0x94c0ba4699915e 0x6960d2877c84a7)) (q (w 0x19640d28c5510e9 0x1e7c4d785d2834b 0x1f7c3e08deb032a 0x19660d2851d10f2) (w 0x1df63e581970fd5 0x2d43be89af1931 0x19660d2851d0cb2 0x1df664e819d1a65))) (q (q (w 0x2f4c64e819b1a65 0x213406a89748f7b 0x19643de81c701ab 0x3523ffcd2b0a36) (w 0x34ac3ff851b039a 0x72c06a47ff8cb2 0x34ac28d86590ffe 0x9e412c40d587ae)) (q (w 0x5a4667867303a6 0x8e611c864084f3 0x1ffe5ea805d1085 0x17ba164c2c9056d) (w 0x368c4c94843949e 0x51437b8358909b 0x5240a6899686b3 0x282449788809153)))) (q (q (q (w 0x230628a89c8916b 0x7345e983490fd5 0xcc3bd81cb038e 0x7340e581c7107e) (w 0x301449248c389de 0x72c0e381cd18e2 0x6cc01d48cb9186 0x24ec517886511a7)) (q (w 0xed4102840d06ba 0x15a461c85a515aa 0xcc44a856d06ee 0x1b2c0e681c70396) (w 0xd762ff8713028a 0x37a42e088d3145d 0xab41e088651146 0x181423480cf054a))) (q (q (w 0xd7445d855b0c6a 0x1d04527866b0e26 0x31c42f78d6b0bfe 0x109413788950066) (w 0x17cc62984611aea 0x73446188cb117e 0x157c1bb81cb038e 0xd76443856d0ad6)) (q (w 0x6cc5e980010075 0x3074404813510ca 0x7346b5872714ba 0xdcc6f681cb038e) (w 0x230445189c909de 0x21e22afc8bb06ba 0x2d3c2f387ab051a 0x2b141be8ae1084a))))) (q (q (q (q (w 0xde41bb855b0afe 0x17fc51b85ef0e82 0x157c44a8d75117e 0xde61ae88c11176) (w 0x28fc32c89790471 0x36cc18e8bd30076 0x35d42ae88bf10ca 0x169456a83b5040a)) (q (w 0x15a40e683791872 0x37b41bb81cb038e 0x15bc323832d06e6 0x228c4e484ef0ada) (w 0x8e6019835d1182 0x67c1aec32d0ca5 0x15b42b786470fd6 0x71c5e98239115e))) (q (q (w 0x117a0cfc1cb039a 0xafc27d43738b5e 0x12dc67086e703de 0x249447989d70a76) (w 0x20ac63885ef1ad6 0x71c0cf883f110e 0x22fc21d81cd0396 0x8e445784251a46)) (q (w 0x35343f541ef8066 0x67c41f8239115e 0x7340e381cb03de 0xdde2c3857883df) (w 0x2ebc0458be5105d 0x36c4bd810b02f2 0x1fac34c877d0a16 0x17bc47986970f96)))) (q (q (q (w 0x8e4457803318e2 0x72c0e3819f107e 0x17fa0cfc1ef039a 0x20844a741c78e26) (w 0x7360cf8d168397 0x7be45a8a0910b1 0x8e661085d71021 0x67c23a867f0841)) (q (w 0x13ee39f885886f3 0x20343fe8a630989 0x22cc13f8dfc8a77 0x1b2c45887a710c2) (w 0x1ff213fc145129e 0x76c316455f8ca6 0xdee0cf837a8ad3 0x26922b5c19f1345))) (q (q (w 0x67c47e456d833e 0xef60cf83bc8adf 0x1d6a060c19f0181 0x67c33f45c1833e) (w 0x19660cf89ae8baf 0x28a233fc19f0df5 0x67c0084697833e 0x2e0cf800a8023)) (q (w 0x304a34cc19f1631 0x67c3fb46fb833e 0x1d6e0cf8aae8e4f 0x301a3bec19f16cd) (w 0x67c60c47ab833e 0x12e60cf84b88f97 0xf9a269c19f09a5 0x67c66d43e7833e)))))) (q (q (q (q (q (w 0x1fde0cf89c28fd7 0x2582404c19f16e5 0x67c6cb482b833e 0x1ba60cf86e8905f) (w 0xfa272c19f09c9 0x67c4e3403f833e 0x11660cf8458907f 0x257a007c19f001d)) (q (w 0x67c5fc4865833e 0x221e0cf8c9890f3 0x2cf244ac19f130d 0x67c4dc48a3833e) (w 0x46e0cf811a915f 0xf22223c19f088d 0x67c22543c9833e 0x22d60cf8be88897))) (q (q (w 0x133a45dc19f143d 0x67c66544cf833e 0x23060cf8b36917f 0x3122461c19f1b51) (w 0x67c11f48cb833e 0x49e0cf8126847f 0x12ea46ec19f19ad 0x67c1cd44bb833e)) (q (w 0x1bae0cf86ea8737 0x3582072c19f01c9 0x67c17b48e3833e 0xf3e0cf83ce85ef) (w 0x35ba475c19f1455 0x67c1cf48ed833e 0x23d60cf8d36873f 0x337a0cfc19f186d)))) (q (q (q (w 0x4bc31e8669066e 0x7643b182ad0262 0xcb4475412f83a6 0xbcc1af86e104de) (w 0xd9c1b48aa08263 0x76601981d39086 0x1e84388819b0fc1 0x17e4137829910de)) (q (w 0x216c1108db300ca 0x102a0cdc94d03b2 0x17c40168883038e 0x25341b283631b66) (w 0x74c42d402d884a 0xb6019819b005a 0x15ec0cdc9210bfd 0xd8c016884503b6))) (q (q (w 0xbcc437402d86d2 0x16ec2cc402d805a 0x1c4c1d985750816 0xd8c2f785ff0e82) (w 0xb4444836906ca 0xbcc0d3835e838f 0x17d413781450dee 0x113c44284530f42)) (q (w 0x1d042ba857d0be6 0x16642d683630bde 0x22241b485ff0766 0x71c4418365005a) (w 0x66c562402d90de 0xb4445836906c6 0x145435e87ca805b 0xccc6c341a786e2))))) (q (q (q (q (w 0xd7c60d8172838f 0x5c20e9c6f7126a 0x1c3a0ecc07b027a 0x17da1b1c5911366) (w 0x3ec059436588b2 0x1c421b3c7c7100a 0x18220c7c28d031e 0xd7a1b4c5751492)) (q (w 0x151a205c17111ce 0x12b41de4459884e 0x78a1dec3d30846 0x1d6a2bdc9371706) (w 0x3a2ddc37b08ea 0x8845c1875f1476 0x1af6270864a8be7 0x162a3d0c4bf0bd5))) (q (q (w 0x1cce27a8cff0e66 0x72e01683570395 0xa0c144834d09ee 0x1f1e4f4865886af) (w 0x21a23f0c1970dbd 0x210e468887d1b6a 0x1bbc6528a330e7d 0x335426248458492)) (q (w 0x1f433444c59132 0x21a203ec02d0106 0x96c10283090646 0x32415e885700fa) (w 0xb9417088d90542 0x22f441a81db1466 0x17bc4c484c51462 0x211419685ff135a)))) (q (q (q (w 0x3d435283ca80fb 0x26240ed8a3305ca 0x5c2041c24b0bde 0x333c675825b00a6) (w 0x215c4e680830a76 0x14b417280c9057a 0x23644c489ad0d52 0x17bc2ff8dad108a)) (q (w 0x20d445e824b03b6 0x1562041c02d1466 0x14b62c285750726 0x2c9229dc5151175) (w 0x8944ce40bf817e 0x118e2318aaa90b7 0x10ac0ec8ccf061d 0x36b44a285eb0d52))) (q (q (w 0x2fc11f442b805a 0x8fe14b85f8817f 0x60c45981cd0f5d 0x1fbc4068d6d030e) (w 0x21f4390873e8bf3 0x7ac6978b2c90df 0x133435482a7045e 0x2cc31c83ad10de)) (q (w 0x203445e88351b5a 0x37cc39087ef10d2 0x2e62266c02d10fa 0x19a433981d705ea) (w 0x2cc5968101009e 0xcfc19b88d10bf2 0x1b5c35489890676 0xab46d685ef0c72))))))))) (q (q (q (q (q (q (q (q (w 0x49445e88350186 0x5444348149101a 0xcde019802d0fde 0x60c45982f70f5d) (w 0x1fbc4068d6d030e 0xcee5198a7c830f 0x15bc32c87371165 0x3ec40645f9896a)) (q (w 0xe8403587cf1332 0x12cc1be838d0822 0x13bc51982e30bf2 0x279c27684e9076a) (w 0x262419b88990012 0x36b42f787310e2a 0xa8415b82c70492 0x240068b7901a6))) (q (q (w 0x191c6af42b781c2 0xed42cc85ad0592 0x156c1d98a5709da 0xcc15085ff1ad6) (w 0xcdc15b8cf91192 0x46c3e742b781c2 0x1d840f9806b08ce 0x34d44f9880d10fa)) (q (w 0xcc34e87ee8237 0x191c468815509de 0x34c150811b0632 0x33e42ea82b502aa) (w 0xcdc4f9818713ce 0x21f4004800d16f2 0x1262069c0e1056e 0x34c0e189bf0436)))) (q (q (q (w 0x5e40c340d3856e 0x34c01d80830237 0x240068b7910fa 0x1c5c01d40d3866e) (w 0x92403e86ef0387 0x34533811b05e6 0x245bc887d066e 0xadc070800d01a6)) (q (w 0x7ce5d984cc8237 0x4bc291893d05cd 0xab43b18bb30fde 0x17fc2f789ad1312) (w 0xcc45e88350076 0xcdc23c8cf91192 0x3552097c02d10d2 0x2cb215bc12f066e))) (q (q (w 0x183c3548205092e 0x1fbc43482ad1b5a 0xadc40681871766 0x4be09780330012) (w 0x21f439f87bb030d 0xcdc192832d1466 0xad45e842b7825e 0x4bc0aa82b701a6)) (q (w 0x46c48740d388f2 0x34c0aa800d0c42 0x11e419b812f19f2 0x156c3878205064e) (w 0x232409784ed076a 0xcc19b847919f2 0x372c24d830281a7 0xcdc192811b8236))))) (q (q (q (q (w 0xcac1028448825f 0xade0698899066e 0xb5424e89e501e5 0xadc0878ac901c6) (w 0x299a079c337025e 0x34079803b0582 0x46c23c833701a6 0x46e2ad88c881e7)) (q (w 0xcc07980c303e5 0x1a840ae40f393f2 0x250c4cf88b2825f 0x12ca0aec0f309de) (w 0x13244c08a93074a 0x37c068810503e7 0xca15bc9e30012 0x15ac468833f09ae))) (q (q (w 0x49407988a7056e 0x1fbc004898b10d2 0x1eba15bc15d13c6 0x22cc3f7819d0d4a) (w 0x83c21e8db6833b 0x253c32e85eb00ae 0xec2dc84df0d76 0x25ec3d7806b0152)) (q (w 0x229c20088bd0d4a 0x244c58869024a 0x22cc0ae87ef01e6 0x278c08282b7033a) (w 0x28940978304833b 0x1fe437a824910de 0x22cc0ce887d0e42 0x21a43f7815d056e)))) (q (q (q (w 0x244f181251316 0x3cc45388bd106a 0xbc43f0412f805a 0x1f3c12486ef10fa) (w 0x21a2097c7ef025e 0x2ca097c12f124e 0x3cc097880d1a26 0x6766f9887c82bb)) (q (w 0xeaa0aec12f02ba 0x73400687eb187a 0x73446887b71192 0x3cc68987ef114e) (w 0x4bc406815d0806 0x1d437142b79132 0x226415b87af0306 0x203407987ef114e))) (q (q (w 0x100c2b582b7825e 0xb1e097880d02ba 0x60c01d83c70dc5 0x357a164c80d0f5e) (w 0x29641be862d05be 0x1b8c6b5806b14ae 0x1a5443482471192 0xb1c4a688a711a2)) (q (w 0x229c3d781830592 0x3415b80f30fde 0x3314097880d02ba 0x57420184c9056e) (w 0x1552079c12f101a 0x233a0aec8af0a3a 0x2ca4630418381e6 0xb455b42b7877e)))))) (q (q (q (q (q (w 0x160168004858f 0x19e2164c02d0ced 0xb416b42df805a 0xc0e016872a85af) (w 0x1c0a182c02d0df9 0xb44ef4337805a 0xe860168704867f 0x19b21d2c02d0cd1)) (q (w 0xb442543ab805a 0x10f60168bbe878f 0x3282224c02d1075 0xb46594497805a) (w 0x12760168cea8933 0x4da266c02d199d 0xb42844137805a 0x1426016865689af))) (q (q (w 0x1b12066c02d0199 0xb4586451d805a 0x16e601686dc8a47 0x34c2155c02d0555) (w 0xb421445f9805a 0x13fe01684fe8853 0x2082044c02d0111 0xb43b94621805a)) (q (w 0x62e016818a8caf 0xbe22c9c02d0b25 0xb416142f9805a 0x17ee01685fa8587) (w 0x35a131c02d04c5 0xb40e740d7805a 0xaa601682a8839f 0xc3a334c02d1a41)))) (q (q (q (w 0xb413c430f805a 0x51436d82e4805b 0xd1c224427983b6 0x19de050872c8cdb) (w 0x2ac20ccc1630331 0x36540c9467982c6 0x67e0cf87988327 0x12422e4c5cd0b91)) (q (w 0x4ac1d641998332 0x173634088588923 0x253448d844b16f5 0x2841ea800707da) (w 0x2861ea891a800f 0x28404f808f12ad 0x144c47681888d2b 0x11d42eb41898972))) (q (q (w 0x1a540c484e70aaa 0x28404f808f07aa 0x20fc25c8954813f 0x9fa0c4c3d50d6e) (w 0x20ac20d84250a82 0x11d402d808f001a 0x13ac277894d0896 0x28404f818907aa)) (q (w 0x13b425680070076 0xf54569400d87aa 0x2042047c00d00be 0x27e40287d51a9a) (w 0x27c42085690f59 0x11d43ad8dad0d52 0xdf421284d30066 0x11144ab88df083e))))) (q (q (q (q (w 0x4941ea8cbf0846 0x23c006814d00b2 0x18b2050c0070076 0x76c16f85811b06) (w 0x1d8c4348817102a 0x362406088cc8313 0x62443387ed055a 0x1d040b8801701fe)) (q (w 0x17bc05986a90d0a 0x10040198dad028a 0xec02c81250096 0x54c04780a1000e) (w 0x1d8c01940c1801a 0xb9a13fc80b0ff6 0x1fc0ed8189055e 0x1b6c129817510ce))) (q (q (w 0x5d62f78741028a 0x1fb4139846d0059 0x195441888b910ce 0x3fc08081690312) (w 0x1b2c342874102ea 0x61c01981450bde 0x23c050827f0182 0x1c01d804b0802)) (q (w 0x340a68153024a 0x23142dc88cc800f 0x8d421e400d907a 0xb61df8c610b32) (w 0x23e13d807704ad 0x19ca050c19b188d 0x356c388834705fa 0x30612486ef0fb6)))) (q (q (q (w 0x23c20b4c5151649 0x14c18941758786 0xb7405941878622 0xe9433941898c72) (w 0x94e6218c408337 0xea139c29910f9 0x35c22f427b91f2 0x9fe27a8aa881af)) (q (w 0xb0e1a482c31ab5 0x5c216ec5ad08bd 0x15cc3024313824a 0xe841e282de87ab) (w 0x197426c801708de 0x4b437180b30d76 0x921e2cdad0e52 0xe04208402589de))) (q (q (w 0x4fc42c43818102 0x12dc19f441190e6 0x1aa40ec84cd0856 0x79c147442b9b5a) (w 0x23644ad832f0662 0x12fc341444b8dc2 0x1c2c4ca446d9b32 0x19bc183892717c6)) (q (w 0x221c01f87c68a27 0x19643ec89e8807f 0x174c3ec4569898e 0x1c222b4c5690aa6) (w 0xd2c3f745d38756 0x744173434b8fe6 0x24450c8d2a8baf 0x197608881790046))))))) (q (q (q (q (q (q (w 0x197416884c91a55 0x5f401180910222 0x27142a940238222 0x1c6a32ec1110966) (w 0x196426383e707fe 0x8145bf855487cf 0xf9c34c871904ae 0x196403581450d96)) (q (w 0x174401d43e78946 0x20fc34c87190146 0x1974051803b098e 0x8c04884a3005e) (w 0x1e941f187ac87ff 0xffc02e81a10f46 0xec04e865d07ce 0x28c01780a50946))) (q (q (w 0x1f7a011c0230122 0x24605a879f032a 0xcc088802302f9 0xf8e551803a8047) (w 0x6021f3c02307ad 0xf9e01183e7007a 0x154a1ffc0230301 0x1324168811d1402)) (q (w 0xf9c00483ff021a 0xf5a011c0230c82 0x436320818105ee 0x1cba08ec87f0065) (w 0x53454088a910fe 0xcc4fc8023024a 0x1cbc0cb83e087cf 0x2d21f0c9f90046)))) (q (q (q (w 0xf861f08979171a 0x2740ca8b8d0f3d 0xf843ef899312f2 0x6561f389f90046) (w 0x5dc045884d1329 0x8c0d28d2b0216 0x5de086819513f2 0x5dc0a6884d153d)) (q (w 0x8c08689f9032a 0x17400087ec821b 0xec364894d1672 0x49436b8763040a) (w 0x316442a803b021a 0x34ac04c86d90216 0x1a02000c033034a 0x40be414d83de))) (q (q (w 0x1f9a000c1a50216 0x4940008875023a 0x694085817910aa 0x476223841e8003) (w 0x42c000808b02f9 0x2ce2000c1a51a56 0x1220bbc1b9036a 0x12605c80bd03f2)) (q (w 0x2e613785f70e31 0x81a0cac0910139 0x155c0fcc4c90122 0x12cc20b81f2840f) (w 0x1640ac80df01a2 0x654085897b02f2 0x434011820703f2 0x70418040598002))))) (q (q (q (q (w 0x68c23b811f0086 0x11743d58a93092a 0x42c264802308a2 0x2202068c4c90aae) (w 0x36e42c87df01b6 0x36c0cb877b0fe5 0x5742aa84ef03de 0x36e068809d0066)) (q (w 0x6fc0de81971a65 0x252c01189930382 0x43c23b8b8a82b3 0x1d1c2d38828832b) (w 0x2644396827d147a 0x265c0e081bf037a 0x6544c981b9036a 0x56403580970076))) (q (q (w 0x109401187ab110e 0x27422e846108a2 0x114422b8c510cb2 0x408680d101b6) (w 0x7c465d40db80b2 0xd620acc08b18b2 0x65c17887ef04fa 0x7bc04e846100ba)) (q (w 0xec22b8659110e 0x402c80db02b2 0x5644d48a9282b3 0x115c22e87ab0cb2) (w 0x56602c80010046 0x131c32c80670091 0x22c01187830aae 0x12422881588093)))) (q (q (q (w 0x6000805901b6 0x363434040498302 0x1f740c287fa80b3 0xcc1b781ef00b2) (w 0x40868049039a 0x166079872c8093 0xf5a033c6f70289 0x432080010092)) (q (w 0x12654e803a8003 0xe82045c09b0075 0xa6401d40db8cf6 0x4361c68bf681e7) (w 0x8c54a8cc50aa6 0xb4408f80450002 0x8c0e0810701d2 0x1eaa022c6410992))) (q (q (w 0x1f642078107073e 0x34542a985570602 0x11432084c90046 0x41c69687aa808b) (w 0x154c2ab87d9081e 0x11402180231a2a 0x6041eb86410992 0x3a60898180808b)) (q (w 0x190407487830139 0xed41128ad2820f 0x1ca43db84d91aee 0x20fc4398dad025a) (w 0x41c228845d10e2 0x1f7c440800109de 0x2743fe8045039a 0x2743f5864101d2)))))) (q (q (q (q (q (w 0x1161eb864101d2 0x19040c081cd07ad 0x1f640c2834a81d3 0xcc1eb87e51a2a) (w 0x1140c084c90aa6 0x1d72022c0e90c82 0x6f40df81a112f6 0x6cc00980af0382)) (q (w 0x402289271326 0x34402240af8046 0x249c4c9844d01a3 0x2bc02280010046) (w 0x52c317817a815f 0x40228927015e 0x1cbc0688852815f 0x2bc4ed8993089a))) (q (q (w 0x402289270046 0x144c0c98178815f 0x8c0d28d2b0216 0x60578001008a) (w 0x512011c2f105c9 0xf1a022c27d0a3a 0x2d0c34140af8102 0x192446640d1928a)) (q (w 0x3a6277860b0c1a 0xd3459585731731 0x1bfc19b84d709e6 0x256a083c1bb0cf6) (w 0x19a408382a507aa 0x20c4074857903da 0x295c124876b1172 0x12f40a286db1ad6)))) (q (q (q (w 0x8dc196887b096e 0x15f42f288d481d3 0x41e212826f0af2 0x1b6c4ad85fd0aed) (w 0x21ec2f78741028a 0x76c14741138c46 0x44c0f382630872 0x41c31186110396)) (q (w 0x1cfc11b80e9129e 0x20c425b887b0eee 0x9243b586ef1172 0x6400d862c81d3) (w 0x14c02a870e8033 0x44e10d803a820f 0xea096c75f0075 0x942f541599706))) (q (q (w 0x21d406287fc804b 0x606359803a818b 0x1fea0c2c5f30075 0x41c0b841938e2e) (w 0x6865fd803a832b 0x15320d1c8fb113d 0x6ce64481a586aa 0x1ff4531829b1019)) (q (w 0x7ce14985c683e3 0x2cea0fcc43b1289 0x924377891d034a 0x96a0d2cd6b131a) (w 0x64a103c1ad0356 0xa641b241939b6a 0xd6c14685da8437 0x9a401d42258cce))))) (q (q (q (q (w 0x9a6156844a84b7 0x11ca149c2050759 0x7343ce4005800a 0x21746da889c8533) (w 0x23a443642d190e2 0x352457043019afe 0xd96266867286b3 0xdbe0e6840315e1)) (q (w 0xe7e146843f109d 0xf1e6bf829b10c1 0xf5e2b185650b1d 0x151a1f0c0a70ced) (w 0x1df21f3c4270a0e 0x19441bd80e50926 0x1afa072c9cf11d6 0x1b9a10bc2170592))) (q (q (w 0x13bc28a896b03de 0x253a1ffc53109a2 0x217443088690862 0x20f44628268881f) (w 0x105e656804484d3 0x107e2b185651509 0x149c1d084b70cad 0x1ec26643e787ce)) (q (w 0xc0c19f8b2d11ee 0xccc0c486cc884f 0x62612486ef0256 0x20d221dc10102e5) (w 0x2ca225c1ab04aa 0xb7a057c5e9015e 0x2be057810101fe 0x227a022c0850089)))) (q (q (q (w 0xccc248444d8bbe 0x1176033813088af 0x19ec19b84d708b1 0x181222cc3410376) (w 0x11641a68611057a 0x943a18237096e 0x37ec46c86e10a4e 0x205c42e88611afe)) (q (w 0x1cc4377863310c6 0x17bc52787410492 0x5d407f819a88e7 0xcbc19881d703ba) (w 0x1b844ad855b0722 0x1fb43eb87e905e6 0x17bc4c482490dde 0x6243f18189055a))) (q (q (w 0x11746b5866b08e6 0x19e430f84d88313 0x4c4377872510be 0x25344b983d3076a) (w 0xccc2ae44738312 0x1bbc098449189ee 0xab433c83171232 0x25cc10283d308e6)) (q (w 0xc5e0c4894d133a 0x218c30f83c50fb9 0x12f442f8861102e 0x236413780d1096e) (w 0xc5c43388611afe 0x11ce35685ba878b 0x59c2d68599076a 0x2364370826f065a)))))))) (q (q (q (q (q (q (w 0x1bdc33583c5139e 0x219c6fd81451ad6 0x148a1e2c3170312 0x5c38785990a92) (w 0x2b2c1f786a30ed2 0x99401d44938b32 0x2b1c36b806b092b 0x1a14156813f0ed2)) (q (w 0x188c1b444a3828a 0x128c6d5855b098f 0x3440e884b501d2 0x293c13780f512b6) (w 0x23641c889890e82 0xc5c17982ad0bde 0xacc04444f7878a 0x82c10986ef0556))) (q (q (w 0x1d8c124801901fe 0x22b43b486a30dae 0x227c0d188b1104e 0xc5c0c4840109ee) (w 0x84c4284019878a 0x11cc1da85990b3a 0x59c07480ff0b5a 0x941c8801d03ce)) (q (w 0x9bc196832f0662 0x236437082f312b6 0x1bbc4c4866b055a 0x273c12485ef1ad6) (w 0x62418b83c50032 0x31e23480c68347 0x8ac1378ccd0075 0x91446c87631732)))) (q (q (q (w 0x2ed40b8806b13b2 0x36b42f786a91312 0x6400381a31162 0x660c48317078a) (w 0x199425b861106ad 0x35fc1e388d90dc2 0x217c12486ef0ed6 0x218c40b886110d2)) (q (w 0x68e00c86330313 0x4fc09b88a10ce5 0x1ac12884948557 0x79c15581710dae) (w 0xcc40e881ab003a 0x256c1378391065e 0xab446c82f30dc2 0x36b435482490dde))) (q (q (w 0x760d185ef1312 0x1d5c25b84bd05ad 0x92420786630347 0x21a442e843110c6) (w 0x94600c85910c66 0x16243ce84251971 0x16b41248757073e 0x94437583d30b46)) (q (w 0x744a688690afe 0x1c8437042518032 0xc5e12486ef0557 0x2e6c29384b705ad) (w 0xd5e20f84310cc6 0x12f40e5862105ad 0x1b8414d832f096e 0xd5c4498cd511b2))))) (q (q (q (q (w 0x18cc18b857f11b6 0x1cc437780190b22 0x17bc3a082490eae 0x29fc39641cb84a2) (w 0xf4c00380d307c2 0x309404d8d66878b 0xf142bf8589084a 0x16ac2d6820508ae)) (q (w 0x72c37583d30b46 0x253412882490eae 0x105a0e5c019003a 0x946456882702c6) (w 0x72c12486ef1119 0xa0c22c83028397 0x23643708743096e 0x103c41b85270ae2))) (q (q (w 0x219c4348dfb10ba 0x1cc43778863102e 0xf162f787410492 0x3a41f0c55b06d1) (w 0x103e14d80f5096a 0x15fc15682f305c6 0x262431983c5062e 0x19ac2f78a4f0e82)) (q (w 0x134400c81cb1ad6 0x30541c14317803a 0x12f40108283058a 0x1d0c46c86e10cca) (w 0x35fc1e38545101e 0x205c43388691bf6 0x9243b586ef10c6 0x303a1e2c5ef0e82)))) (q (q (q (w 0x1cb401d8b99014e 0x262406980831466 0x40a069c0070bde 0x754387832f00f2) (w 0xbcc20783908207 0xf14069857f055a 0x293c3a083170802 0x7400c81cb0bde)) (q (w 0x167c137826481a7 0x101c204803b0bce 0x9243ab889104a2 0x40c51f41d580d6) (w 0x9243ab8c0d041e 0x754200800707c6 0x15fc0b881d100d6 0x22cc5da8ac5101e))) (q (q (w 0x28844588861104e 0x19ac00e84d101a6 0x17bc6b586a90e82 0x6600c81cb1b5a) (w 0xf9c6bf837703fd 0x205c436885d0c1a 0x9243b5873110c6 0x4dc56b401d8032)) (q (w 0x79c0ed828f0ce6 0x256c197833103ba 0x231441e82ad0dc2 0x7416888d91b6a) (w 0x1aa412486ef0bba 0x642f789891b5a 0x165c17e86b0803b 0x2cec48e87db0b9e)))))) (q (q (q (q (q (w 0x209c45b860d066a 0x1de400e80d390c2 0x164400c82490dde 0x12f4284401d8bba) (w 0x13d44248775096e 0x19a2081c2490ef2 0x1b842bc8aa90b0e 0xc046bf85ad097a)) (q (w 0x40c42f83d30b46 0x218c40b886d0c1a 0x1dac3778591129a 0x36441b241cb8492) (w 0x37541978331009e 0x351435188d90dc2 0x22ac6ab88c5107a 0x1aa412486ef02c6))) (q (q (w 0x1a142f789891b5a 0x208c2df41d5828a 0x149417e85070476 0x2cec3ed84dd0b2e) (w 0x7543068335123a 0x94612487790dde 0xcbc08081370ce5 0x6cc6ea82b30502)) (q (w 0x231441e82690dc2 0x4dc30687d0826f 0x16ac46c85ad040a 0x1bac1e9824b0b46) (w 0x16444a681cb04a2 0x262412487790dde 0x34c0a286850bde 0x6412486ef0ef2)))) (q (q (q (w 0x7600e85dd0b22 0x12dc25e85930af1 0x24943ab876b0ef2 0x21b42bf860d0492) (w 0x34e431881710d2 0x1bac00382670951 0xd5c44e81d51b26 0x234412487310eae)) (q (w 0x4de0698591129a 0x4dc0d9c3350ca5 0x34e00e801901a6 0x18342bf83351135) (w 0x34c43088b3116e 0x253a00ec019003a 0x19a425b84491bf2 0x1d0c1808579068e))) (q (q (w 0x1f6c29682f30dc2 0x1bdc3b587410cd6 0x183412485ef1ad6 0x219c4368dfb028a) (w 0x11c2069c863102e 0x120c33d84a30e3e 0xcbc19881d101fe 0x9bc2f686090c0a)) (q (w 0xbcc3708b990e86 0x1d0452788d9055a 0x156c2f786f70db6 0x231441e88cd028a) (w 0x4de00c801d01a6 0x72e10585b70b35 0x7406981b3026d 0x11a452d40d38032))))) (w 0x17b4304829b01ea 0x2b141be82ad05e6 0x1d0446688d10ab6 0x9bc5ef149e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,33),(1,14161445043),(2,34457485285838776661262342),(3,14698537099),(5,98967590600839),(6,343043508290350041451459899711208093335570),(7,810744151738220686),(8,98967590600851),(9,657604719695413264),(12,76472823069703074151137311),(14,71032656881437242864959519),(17,1396151621163098134),(18,9334489398843762212896),(20,534853572365972554773314044048),(22,60149737269758787654810196241998233606),(25,114),(28,262473514573395310948597170186),(29,1425454),(31,16980385937),(34,279804674938864631319263182879),(36,1085481321059459118),(38,1058448728514551943),(44,8855450541172038983792),(46,524335),(48,71032730812568866141888670),(50,1085497817961980074),(51,321),(55,139104395854029),(56,1504246261308596231),(62,1080977164629041184),(65,8855369462080464085024),(68,193132550029904561722414415878),(69,113809185431598),(70,11878801440),(71,11142189240628413808657),(72,83572547657753),(74,129204361617547),(78,15100739608),(79,9298167906332932571166),(80,63229100097574),(85,436897547668365329),(87,123615579906890551083130890),(88,119851062878235),(89,17594266632214),(90,83572547919905),(91,6494028612805793497224),(92,1062963870932803631),(95,9335137998015014060238),(96,117270416639033157420859424),(98,8670978607831640334400),(99,7505387885717887552917912582316059),(102,34456525915544701768908806),(104,8892123330394641072160),(105,67706708605181941560639519),(106,139103053152289),(107,2515303549404298113320173177192482),(109,247613398103517349159771635746),(110,103366643761299),(114,9335137998014543954074),(115,196825936961574),(116,70726403676027652705550368),(117,84122774093888),(119,1139514066327568409),(120,7969948287086235893896),(121,132503030603822),(129,309520072802662002024380063776),(131,58830448975883),(134,66801121454999589233016966),(137,102815948431406),(139,1085463728135282833),(140,14905446625006609326090),(141,1080992561147805795),(142,954876934013198478),(147,1013431426153570446),(148,1058466322848104595),(150,842268248410013742),(151,131952066846832),(152,11807055750386760032288),(155,5111761502065813687320033416929312),(162,432),(166,1135009368396750874),(170,990912328639144083),(171,119857371897991),(172,1058448728111824942),(174,16980386000),(176,121504424419388),(178,83566910504984),(179,1139543212715114672),(180,9335137998014946959541),(182,9335133493863080427692),(183,1288047087694594070),(184,1288047087694594062),(185,1288047087694561294),(186,13355924648407215857675),(187,8670951612621752713350),(192,96720965417101575888158752),(193,131956496031856),(194,1058448727105191982),(195,1414163272303001611),(196,4868332967907320668412785166073888),(197,30225543778783187941187601),(198,111225787599529898595065903),(199,508942495779119121),(200,12987016787981636984849),(201,6490952957883333006645332919189534),(202,86442144147048117584379915),(204,8265123213309972545567),(205,247603725516224686323537100806),(206,131951999451169),(207,1139539913442287833),(208,1058470170803527726),(209,8356659799990296553244638415888464),(210,309519770349819128640803553312),(211,9335137998014946959561),(212,80273610948643),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(225,96722736381093845670412320),(227,11584848044704326213661),(229,13356005718149585920045),(230,139103321661585),(231,2535548817783755670004000765509649),(233,1072108970650359255324858507286),(236,10551947481160811274251),(239,792729753027199111),(240,139104060407989),(241,11275657350),(244,196819158507561),(247,16912957501),(248,8855148777453929103390),(249,132503701938349),(251,139100771688618),(252,508960090112991264),(253,1139543212648169641),(254,113810125045895),(255,123617277192009960051195936),(256,9298240005710761427004),(257,8633913992245169840270),(259,166029410197518),(262,896344759624742161511382515786),(266,10994520702001000833034),(267,262457192598933338477446643718),(268,10994736881380184383498),(269,1085497266796880017),(270,1058442131310518414),(274,11806564787647223922720),(275,9335137998015013798062),(276,1053937981860438154),(277,1053944578930204810),(278,14020088509202183315548),(284,623987672086694262817761796126),(287,1085495067505189033),(288,8892384605701536342214),(289,109412398879118454434783311),(290,16980517037),(291,9298240006267967332527),(292,413),(297,62568368277671416878448778),(298,11142342363015744405542),(301,96768432914478),(305,141574081956652013061740298643342526529568),(310,139100771705005),(313,797233351043711040),(315,12685041810),(316,3758481430),(317,87421443252270),(319,563013182588461147),(327,2271877479334687806636249575604240),(328,63779392602162),(329,94012271190042),(332,9335065913478040993808),(333,4169401058205087760416),(334,139104060408025),(335,9335137998013805740176),(337,1024117),(340,1193225997353045569094503711557484119368810506),(341,11806997173346780061728),(345,1441187617638187025),(347,7383693401798483610300884095459404),(348,12081062034),(352,1058448728716075162),(353,309515236545796537423426199578),(355,264949393471234821048244518918),(356,1823976541990764550),(358,1139531664017686696),(359,139102986379445),(361,8043708236831950307360),(363,7464233777429623054588759731994696),(365,138554571948088),(366,130299846287402),(367,1841990940500246534),(379,123709756219537),(380,3568255355512842314900971159197495528282857478),(385,307039356319764441765379637276),(386,1787984033285242952),(391,14315123814493904920648),(393,1288114707726852110),(394,940939013525403961419945697309),(400,8634058125027579355278),(411,1824012830304206920),(412,8892267506061763010702),(413,138554572144728),(415,1747451636638908488),(421,138554572169244),(422,2515266397298923014271456770277404),(427,911230258961467465011617718304),(428,8634071641874446803142),(429,1441187618913452064),(430,12684107808),(431,1441187618644951072),(432,856730678146176996341057290266),(433,517972785986273322),(434,247603725516224686324409622538),(435,8264852997332330086426),(436,916183835901705955752018722866),(438,8855148803290573307934),(439,708178175331200724958288543775),(441,563013182924087338),(444,8302021237500062253198),(445,14228750536),(448,1504245711217352711),(449,1468216364308684806),(451,1085481323139809415),(460,1080950781651451934),(461,132506252435609),(462,175926222913568),(463,15200626076825239683089),(464,1837523629186318408),(466,1751918947952836614),(467,139104395993295),(468,132506990485680),(469,1769933346462318598),(470,32989308600346),(471,119860794843279),(473,3481963),(475,2332724719933924086383570313297926),(477,901257829322032526695904673803),(478,1139539913039536270),(480,8634067138824709456076),(484,9335137998014544224463),(485,8855220860884946976800),(487,8892384613948544639144),(488,9335137992516986142927),(490,13651113095330808610855),(491,202317723639856),(492,9297870661063897899023),(496,916183835901705955752220098610),(497,8633913987295756763182),(499,123323420671525002857275424),(501,113812742193227),(502,113812004266123),(504,113813212414094),(506,132506923163821),(508,132505983885488),(510,7600495458114020311057),(511,114856254893638867550625856),(513,123705258926103),(517,19647110820264355939172366),(518,1504246261309063182),(520,981886977643372571),(526,936862535504150543),(531,26125724549620599430976888766048261725722975141919),(532,15053052125886106181711),(533,16617317566371968862434687165588037655),(534,355810211233259546),(541,1288047087694495751),(542,17531121683048928624328710),(544,1139534415481421978),(546,1085491219147604110),(547,116562259992721),(548,3874194599632636837922),(549,11142914320168420458531),(550,70730425570698803507068954),(555,292766414190927901),(556,32154151190583307593406650247561024454675923206173),(558,1139543212646998048),(559,63229167231018),(561,9335043409777113260203),(563,292761465650356238),(566,5608458773935159451664),(568,1522266157712302098),(578,71032730817082912069263535),(579,118761350283287),(580,596758736424455115552935502029),(581,9298172442926432641169),(582,37783101264017565820608544),(583,9298217461878128738458),(584,29319808766378283138105373),(585,492786358927632714470458225365623534518303),(586,792724803412148267),(587,411077715827796721407849408258558233034758),(588,15053106169082507141192),(590,14942074387581001416719),(592,1135020363647705166),(597,111833755868118620042059826),(604,1013431426891784399),(605,123709823770777),(608,9335119974817928274067),(609,37783175096033157212422223),(610,8855364939789139042336),(611,7505377983706775198533783946731570),(613,1445724207648178236),(614,1751918948825358346),(615,1139539913442271385),(617,132505379938511),(618,1558296054712647754),(619,15052993577442286829597),(620,1558296054712582170),(621,1558295504352788506),(623,3154460686),(626,1058469622054510795),(637,837702519932518432),(639,14942313110800872046621),(651,1139531116543705242),(655,277331515939561726011110653986),(656,1612420614571212864),(657,2515296122368783587787465577086982),(659,1585320400450560032),(660,436884902009831455),(661,20804083734),(662,1693550280258109513),(663,911200040096166688525549699102),(665,1657386791789256721),(666,486447589735653418),(667,9298240005718076661856),(668,8855419053355559501905),(669,16980386011),(671,1058448727440834699),(672,102815746965650),(673,76171181784504590567866398),(675,1585320401323032608),(676,409868250168680467),(677,9298244509316563935374),(684,206715971502168),(687,86865445388318),(692,123705662513182),(693,139103322103961),(694,139103322218696),(695,14564294809),(696,1630361895557636173),(700,206715971502136),(701,1058448728514478214),(708,1657386792527921232),(709,1711436585663037532),(710,1711436585126035516),(711,1657386792527921200),(715,1711436585663037500),(720,927820692370874383),(732,145657469609199642671983077534381105168402),(735,277331515939561726010775109666),(736,945868085222645907),(737,13429788193594314162220),(740,8670987630975357657242),(741,1139539912234213546),(742,837732756904968218),(745,1472695771055865862),(746,1080994218401956027),(747,170435509895190),(748,1135037413930541228),(749,9664143376),(756,17594266599438),(757,53332488683552),(759,420),(764,123623216746345976574484494),(765,963203790936997240536834424849),(767,424),(768,104576326593708772664172570),(771,355801414938869777),(775,32438948806682),(779,1711436585125765173),(780,307042983687456028022492430370),(782,139104060145844),(786,940939013525403965817992208413),(789,481935193277063182),(790,63229099819046),(792,96768433111086),(794,63779392733266),(795,13577312602188029493265),(796,32989308665882),(797,8634004031248475471914),(798,481918149437308975),(799,436899197002973213),(800,15033679905),(809,4362567712),(810,3221610510),(812,15101272268),(813,563009333223759931),(815,355801964828868625),(816,106393072869272050417238048),(817,508960090113040416),(818,13873032509602518220856),(819,1441187618913386528),(821,3416427),(822,309516747223505266433723891746),(823,10671497351),(824,932341891634348167),(825,14315123789751604543522),(826,15704342585),(829,15089887040847405711394),(830,1085491220020134095),(831,132506252378321),(832,63225945612314),(834,3547451),(835,932356186829086879),(836,1085497267669663952),(837,292764765259038737),(839,8855364983771751915550),(840,9298244509316631060680),(843,123709622419609),(845,6936818032266620067982),(847,3288653839),(851,113810125037703),(852,3514655),(853,1085497266461343889),(854,132505044336841),(855,132502963200105),(858,1072108970797933207914534920214),(860,3186987),(861,50583642456090),(862,9335115471219240435867),(864,3350827),(865,12986944727088460570656),(867,684627416971264024),(869,3547439),(871,2312442301262406305528384630046738),(872,1135009922515615898),(873,94906506420738986611195934),(874,986399379740115086),(875,63225878364186),(877,3547447),(879,11806208973589243494429),(880,175926223011872),(881,409845160357371918),(882,1396207701423775800),(883,1711436585595797564),(884,1013430327245922507),(885,8670987648569691291822),(886,80273610948709),(891,3547457),(892,3187015),(893,121510599188622),(896,3318109),(899,711649014735487006),(903,58830449360938),(904,35737886392352),(905,3481935),(906,3514703),(908,131951059410991),(910,9298086833844199817248),(912,131953878499389),(913,14020088509751536082989),(914,3383643),(915,98968060395688),(916,3514715),(921,37783211994024354503131168),(922,1693422187086413880),(924,1053922586415644778),(925,8855364980473217122336),(926,15101264077),(927,35738154893344),(928,3449191),(929,24025776169),(930,131957099675753),(932,9335151511563211866284),(933,1080987069696835665),(934,13577312604387052888081),(938,1139526716819398811),(940,1693485416319975520),(941,1139531116342493384),(944,96218677321870),(946,7785349145),(947,1058470171944280203),(948,409860003831472142),(950,132506252345520),(951,129207784136843),(952,9298244509316631068872),(955,1441280530732941344),(957,68727195009084),(959,1085463728806281351),(962,896344759624742151614636867626),(963,481918149437284378),(964,109415830383344830013505578),(965,842269349062525062),(966,856720397590692278490995621914),(967,1135030261601239129),(973,113811198828608),(976,53332488224793),(981,123709286916241),(984,60152678570769512752397334941371555936),(987,4612167953620597448730),(989,113811198828691),(990,810742502202146849),(994,63229099851818),(997,1085491220020134100),(1005,1441220604597805088),(1013,123709823328401),(1016,8633913959253377761318),(1019,98967590625448),(1023,87420973473856),(1028,9335137990317962666160),(1031,1612351896101412902),(1033,1396179110765961254),(1034,108207494769468566795665455),(1036,119851062648859),(1038,15101296841),(1042,1053906092197150779),(1046,13208922662317742096431),(1047,9335038906177552965786),(1049,8634058098081557733406),(1052,563013181849952285),(1055,123709890977992),(1056,10551749296938616569873),(1057,11807051246234088898592),(1058,1080899648723738656),(1059,1139543212648104124),(1060,563003285842821152),(1064,29922832695026112912244742),(1066,123157785034785),(1067,117269494144196338226946082),(1069,9335137998015013806219),(1074,8043622688235273388190),(1077,70730204065604703808323616),(1079,1080966172666953760),(1084,9335137998014946705584),(1091,139103322177681),(1094,1441275038543904800),(1098,139104395993304),(1105,9335137998014946975950),(1111,15101198540),(1114,8892344070006086434985),(1119,9335137992516986101964),(1120,1085496718383653081),(1121,1085466478256726191),(1123,562985690770702365),(1125,1058466322848104590),(1129,12550660142),(1131,648587070180663312),(1132,4362469408),(1133,24025825315),(1134,1013430876934668495),(1136,8633923006042299809964),(1137,16980517089),(1138,3383583),(1140,68727194976312),(1141,1139543212648005808),(1142,123709018439833),(1143,1080987066072694873),(1145,3449209),(1146,1085491220020060364),(1147,10551803340134145040406),(1148,96217938993297),(1152,196819158614063),(1153,8855446048568736088094),(1159,8633918497494601515146),(1165,986402131404865678),(1166,562985691509030944),(1168,3481959),(1170,7785554008),(1171,12550660243),(1172,563012083009781840),(1174,1288046537804562457),(1176,10552519497137359413262),(1178,3547423),(1181,166029477404714),(1183,4612194984014454849553),(1184,11806425149669892284448),(1185,1080983764853334109),(1186,53332220182560),(1187,114363101986887),(1190,227),(1191,53332488618016),(1195,123155906691105),(1197,170428664791078),(1205,995363693812990016),(1206,1139543212648366288),(1207,914289004512919580),(1209,1139543212648317130),(1214,132506990485703),(1215,113811198828698),(1216,1013397337601638536),(1218,3514721),(1220,3449143),(1221,8855279415932480438384),(1224,1134987379708313724),(1225,80273610948672),(1229,936862535235526801),(1230,1139543212648317098),(1231,15101296793),(1235,1139531116141191322),(1237,196825936961634),(1238,3481903),(1241,128650578780224),(1242,113813010702478),(1243,1058466322915647686),(1246,1139544861244612796),(1247,846779546028318867),(1253,13429788193594314203180),(1254,122105197422654854925770786),(1255,139104395944141),(1256,932332544376094859),(1259,3416445),(1260,15033172025),(1262,932341891634380959),(1264,262473513392659557448776220682),(1267,120410617782426),(1269,842260551895662682),(1272,9335137998013403193519),(1273,932341340804694166),(1278,114363102470286),(1280,121508115685522),(1283,11806479192865420607517),(1289,1135035756071886909),(1290,196820165247014),(1293,927821796849270862),(1294,1053929181941620766),(1296,1053965465825337440),(1297,13356005721448725102666),(1304,62126769430560),(1305,16107044921),(1306,132505715417264),(1308,138553499271261),(1309,102816485294234),(1311,508942496047685664),(1318,120410080764051),(1319,3449203),(1321,986402131606364295),(1324,8634058125027579117706),(1327,8634058125023820988551),(1328,123153691705405),(1329,10603667486),(1330,114363101986951),(1331,8634062630277010899082),(1333,9298244509318241820880),(1334,7584022584),(1335,1139540460647653546),(1336,128647558594598),(1337,1134993975368638494),(1338,8633913992795529773222),(1339,103366643843242),(1340,1666400589322010674),(1341,8634062628074497925258),(1345,936862535235395729),(1346,13577312604388730871887),(1349,202317723697200),(1350,792729753027223687),(1352,1135037413930401964),(1355,8892384605702140330191),(1356,1135030266030194748),(1364,68727195140188),(1365,139104060408020),(1372,139104060408019),(1377,130307229155533),(1378,196820165476422),(1381,12765561280205473407007),(1382,1657456609636909104),(1384,1058449279075868826),(1387,10551893412126692425745),(1388,11806425149669288181785),(1389,15053101672080754696236),(1390,128104917229738),(1392,8634058125577939419334),(1394,9335151511563212128460),(1395,123617277192009961460531234),(1396,1053937981860438159),(1399,119859250946183),(1404,96218677100678),(1405,138544975421504),(1406,932341891634372743),(1413,76171182131347190535807180),(1422,936862535235526815),(1430,10551803340134145040398),(1433,132505983983792),(1434,13577366650333038387277),(1437,11806479192865622130720),(1439,247605539200129040543652315146),(1443,130306826453197),(1445,139104395690157),(1448,123709823770769),(1449,1666400589322141749),(1450,113810125037713),(1452,932341891634348177),(1455,10551947455322220896270),(1457,96218677100583),(1460,1666395641519816763),(1461,1630433368712503394),(1462,16443138194),(1464,71032730812578761746538634),(1468,98416425255046),(1472,102816082509963),(1475,1135039063399309484),(1476,8265123242997524987979),(1480,1666395641519890514),(1481,129204025663563),(1482,11031603344631304355874),(1484,1396179110363332646),(1485,12987016787981905813536),(1487,87421308977216),(1489,7637758287067730985106),(1490,1666395641519890482),(1491,129207784546474),(1494,1135030257842659389),(1495,87421443252359),(1496,927843788423544859),(1501,12322934001327489499150),(1502,927828388952268815),(1504,138546317779008),(1505,96217938993287),(1509,846779546095444138),(1513,98967590600768),(1515,9298244509318241452204),(1516,842260551895662656),(1517,986399381686542483),(1518,103366643884202),(1519,139104395583661),(1520,138553095626845),(1521,8264857502583775559738),(1523,123155503587356),(1525,927828394523099279),(1529,846779546699251858),(1531,995414278193504406),(1535,138553566380233),(1536,50032074285083),(1537,9335133493863080468652),(1540,96768768532615),(1541,8892141388779454971934),(1544,247606446115881703097323814922),(1550,12765628834750780792858),(1551,13355929156955920621615),(1552,9298140884736309698590),(1553,139104060145757),(1554,1058466322915647630),(1555,1013423729169260689),(1556,1080981022584717456),(1558,128104850071694),(1559,8634058125027780444298),(1562,1135030265493799005),(1565,9335137989217175961781),(1566,995415378242396298),(1567,139102919499930),(1568,7637740263871517638790),(1573,9298086833846011830353),(1574,927820694585745436),(1575,9298244509314483323048),(1579,1085491219147350155),(1580,96217938968721),(1581,932341339932188702),(1582,11806925115751668318240),(1585,117111814414470),(1587,1414190210337841178),(1588,527418073891008798754985894024),(1590,103366643605651),(1591,837753097937174585),(1593,124806650757288),(1595,138554572185712),(1602,120410617364555),(1603,8080516174183870578843),(1604,1396179110363332630),(1605,1139513522210095258),(1607,139104395993293),(1608,8265123210014256840797),(1609,9335061411529963667552),(1615,128650645602354),(1617,10671571079),(1618,11806425149670160719904),(1621,94018513068170),(1624,747805852612901954708832616486),(1626,119853277749312),(1627,1842027227001487394),(1629,96217939001489),(1630,30226724559579281910980614),(1633,1085496716705767594),(1642,13825065017),(1644,10183021592041931055122),(1648,206715971575864),(1655,132506252443793),(1656,1085495068646301872),(1661,9298140851200600834080),(1663,12987070831177367224352),(1665,9335133493862006169661),(1666,1245241),(1667,12987016787981905428497),(1669,91281500151093737711550502),(1670,16442941589),(1671,9298140877039728304144),(1672,1135039055009423421),(1674,123708548259985),(1678,12987016787981637378080),(1679,111225787599529899735916561),(1682,9335137998015013806255),(1683,1135030259252355168),(1692,594245071879327059109264850984),(1693,203417369329699),(1696,1612351895698735151),(1699,7600896314764337471503),(1701,986402129592967232),(1702,563003285104230429),(1703,1134990677303369817),(1704,837753100084912186),(1705,9298240005716868702286),(1709,35738154827808),(1711,13651725653608265285682),(1717,416),(1725,886396503889432470876431417416),(1727,12482723897),(1728,289712729499793042214287368198),(1730,1135035757280256099),(1741,842260551895662620),(1742,65289410679054060817121415),(1743,93469629595694),(1744,856725236946700783730016108570),(1746,13355960682152842616874),(1750,428),(1751,134704805863570),(1752,9298167939323516395550),(1753,1062978719843836079),(1756,86447494099215536036773902),(1758,8080525187430506422427),(1759,139102986330258),(1760,7969898764532966391943),(1761,1666447868389384299),(1763,132506990543048),(1765,120960977428627),(1766,65894058065312060130459680),(1768,8855364983772758269967),(1769,7748434236364347834515),(1771,11409670183),(1772,1080977166776803392),(1773,8855274878243026100282),(1775,262473513392673069347169959946),(1778,8634058125026035843231),(1781,1139534415615557696),(1783,119856968712249),(1784,8634058070595042140224),(1788,1630361895557537869),(1789,1053944575104409658),(1790,1360145915297792047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521993 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac2b8848101b5 0x1dec3ed852d0e46 0x1de43a0866b0e7e 0x247431a86ef0ed6) (w 0x9242f78d6b066a 0x209c45688b70c1a 0x34c51088b110c2 0x166a00cc019003a)) (q (w 0x28200ec20b0476 0x108461e40d383ce 0x97c0d3845b12fa 0x171443c88470c96) (w 0x1b40b841a78446 0x3e407b82f90592 0x6ec339828f0bf6 0x93c0278dde81ef))) (q (q (w 0xbf43f98db908ae 0x7bc39f8d5b05f6 0x21b40b18dad0d52 0x100c64440f9918a) (w 0x164422e80f88367 0x145c34b87ca81f3 0x24c409289cf0a2a 0xd620eac07515ae)) (q (w 0x19f41e8856d070a 0x1be227806f0d2e 0x7343ce81d510ba 0x8aa0f3cdad0d52) (w 0x197c35a8bb118ae 0x1d0c201892d051e 0x17740b187dd0682 0x1d046d686a9028a)))) (q (q (q (w 0x1efc40b88630bde 0x92c6378711046e 0xcb40f38dfb17be 0x145445f83c08417) (w 0x351c4988223939e 0x93422f425182c6 0x1aac2be85ad0142 0x1e74128826f19e2)) (q (w 0x1c44105803b0316 0x1aa419681e718de 0x219c40b88631b5a 0x62c6bf873e8317) (w 0x1f8a0c5c0f90032 0x7343c981d500de 0x36b4354809d00df 0x79e0e6879283ab))) (q (q (w 0xcb400c82ff03a9 0x161c06941d58666 0x1f5c3f487b501ee 0x92437785dd0fda) (w 0x92c3888dad0d52 0x1be6d686a900de 0x19ec60f8adb0e1d 0x1f5c3f4855b041e)) (q (w 0x1bc01d82750fda 0xcbc19881d50e22 0x177400c832d0666 0x62c6b5866b01f2) (w 0xac4006406f8ca6 0xbf43f9812b038e 0x1a140f7873f05f6 0x3e4037886d028a))))) (q (q (q (q (w 0x31bc1468298801b 0x217a037c73f1ab6 0x182c3ce89bd06de 0xcb41798665031e) (w 0x3400c886900de 0x36b435482490ed6 0x17bc4c481b280df 0x1c840c781e681a7)) (q (w 0xac410b40d381a6 0x93c117804f002e 0x23dc59681c7035a 0x1a146d686a908ae) (w 0xbcc06940f7828a 0x74440740d38666 0x1bc06986e081f3 0x924377800d0032))) (q (q (w 0x1bbc0f786e0801b 0x36006806f8492 0x34e6fc85b10b11 0x147a0c5c1ef0e7d) (w 0x1dec2cb82fd0a1a 0x7bc3ee873f1ab6 0x1de42ee8633102e 0x1bbc2c887db0c1a)) (q (w 0x236a0c7c00d0492 0xfbc2fa85bf0afa 0x9bc0f585ad0476 0x247459d877b0b2e) (w 0x18343ed818f066a 0x17bc37787790e82 0x16442ee800d0492 0x6ce265835a831f)))) (q (q (q (w 0x11242da85711551 0x23a42bc834708fe 0x19ac3ed82f30e7e 0x35ac31a86ef0ed6) (w 0x205c4338dfb0492 0x267c04e41c78c1a 0x1cfc3bd82ff09de 0x640c781c7066a)) (q (w 0x35fc2bc4019801a 0x21a4124857f0ed6 0x3dc1a5418f8c1a 0x34e207bc91d0c66) (w 0x156c31a852d0902 0xfbc11d80f70b5e 0x1d040f582fb0b2e 0x1cfc3bd876b0ef2))) (q (q (w 0x183412485ef123a 0x3400c818f066a 0xff42428872801b 0x9cc277879f1596) (w 0x177447588470c96 0x664b983b50b8a 0xeb407bc12b0fbd 0x26741028019065a)) (q (w 0x1ca442c894d044e 0x2ca00cc00d1b5a 0x15c186823106ca 0x1d040f4859908be) (w 0x253a0c7c2bf0bde 0x8f430c8df907de 0x21dc40d82bf031e 0x7a46b5866b10b2)))))) (q (q (q (q (q (w 0x71e00685ef0e82 0x17ac0eac6271049 0x13ac20841e790b2 0x13bc2e681eb824a) (w 0x16641da81e70417 0x21ec4d98d6b0cd6 0xd8c1da81ea842f 0x93642c823518ce)) (q (w 0x186430882a7193d 0x79c2778571049a 0x21ec0f481c7042e 0x216440d80191366) (w 0x17bc3a085dd1102 0x35ac33581450d0a 0xa5c5e941c7801a 0x494208816901ca))) (q (q (w 0x8140d3832d075a 0x89c4ce83f512e6 0x192a0b4c859129a 0xf9456581a792d6) (w 0x16b411e861907de 0x206c19682bf031e 0x36b4394888110ee 0x1d040f48d6b0cd6)) (q (w 0x14540f5418f8bde 0xa9c2dc41eb8822 0x85e05986390192 0x10440f580c70881) (w 0x63c10b80c7824a 0x5a44d9887b03d2 0x21dc40d81c710ea 0x1d042ee888110b2)))) (q (q (q (w 0x35ac33585ef149e 0x5a443a418f801a 0x6ea00cc00d0032 0x184406582c90e86) (w 0x5c464f8609002e 0xc3411883090166 0x206c2cc845f00ae 0x36b4354885910ee)) (q (w 0x19ac2f78a4f0e82 0x5a643d89b31ad6 0x1d420e3c0f710b1 0xe5c4e584b7066e) (w 0x7ae4a785eb1bf2 0x5a42d6823d1846 0x22042ee8877065a 0x21ec4d98d6b0cd6))) (q (q (w 0xcfc2668c8882d3 0x17ac6fc8397096e 0x262443b881b129e 0x166402b88590bde) (w 0x82c22f8d6b0cd6 0x35ac3358599076a 0x319a105c87b1366 0x2aaa07bc85901ee)) (q (w 0x4fc095850f08fa 0x4ae277888110b2 0x5c400b82b10a45 0x4ac05983ad0c72) (w 0x15c42e187510e02 0x82c2d680f703d6 0x177442c887702d2 0x5143428dad0d52))))) (q (q (q (q (w 0x26cc0c78d6b0cd6 0x34440801910f6 0x26f46f8887081ef 0x327c035860b088a) (w 0xed4186830902e2 0x36b4354859908be 0x21ec4d98d6b0cd6 0x69c440412b865a)) (q (w 0x16542228788827f 0x4fc2688493076a 0x16b40e3817100d6 0x177442c832d0256) (w 0x19ac6d687290d52 0x6443d89b31ad6 0x3407b88751102 0x293c06388588257))) (q (q (w 0x31e6b5866b0bde 0x1ac2c38b630141 0x5c410b803b040a 0x4ac0638787075a) (w 0x26cc43d80f710ea 0x206c6d686a90032 0x34440885910ee 0x1ac3b488728033)) (q (w 0x32f2063c421136e 0x253c4a2858907de 0xdf401080c7084a 0x15fc43b85210aee) (w 0x1d04124875710fa 0x3de43888750bde 0x1044465809b0dd5 0x13c4182412b824a)))) (q (q (q (w 0x1044300860e82d3 0xed41e9820510e6 0x1ca442c85a30b4a 0x1a7c0b8418f9b5a) (w 0x1e7c1be812b142a 0x1624212843f018e 0x3dc0c785ad1516 0x253443a835710e2)) (q (w 0x1cc443e857f10b2 0x36b435482490eae 0x164400c85ef0e82 0x57444040c7801a) (w 0x3de21280c7001a 0x1622095c26b0075 0x1d5c43e857f01ee 0x3de00680190492))) (q (q (w 0x104422085151571 0xedc01c415d824a 0xe3c235805107ca 0x13bc6f586bb1596) (w 0x21dc40d813f0c96 0x14c46d687291102 0x8142d240398b5a 0x5c01c832d075a)) (q (w 0x16b40ae80b302e2 0x25342c880c701ee 0x36b4354888110b2 0x149c2154039801a) (w 0x1cc443b881b10e2 0x12f40c840c78492 0x84c1d2830f0112 0xd8c2a48acb041e))))))) (q (q (q (q (q (q (w 0x92439888771036 0x10041f58dad0e52 0x21ec0698859018e 0x9243ab8d6b0cd6) (w 0x26cc2bb802106fa 0x1ac2f787410afe 0x149c25b84268043 0x206c43886631736)) (q (w 0xd8a063c85910ee 0xf8a07bc06b07d6 0x31c00380f7041e 0x1cc442c802110e6) (w 0x1d5c6b5866b01a6 0x744290837d0492 0x1d0443e857f0aee 0x5c403580b30bde))) (q (q (w 0x1aa44d9887b038e 0x9bc24a40219b5a 0x31e5458c1f08be 0x58c6e681cd0805) (w 0x367a0aec1c70166 0x57407b8205041e 0x71c0b8806b06fa 0x15dc0e88dad0d52)) (q (w 0x26cc2f787410afe 0x15e207bc87b10b2 0xcb4305821703d2 0x134428a813f0c8a) (w 0x21d406385ad01ee 0x71c0b8806b0042 0x21ec290857703a2 0x1d0433580391366)))) (q (q (q (w 0x15fc3ab876b0d52 0x9246d685ef1ad6 0x206c440801910fa 0x66006885910ee) (w 0x11a4185816109d1 0x293c30686350c0a 0x12aa010c1250bde 0x2aa42cb84ef0616)) (q (w 0xf9a01cc1250c1a 0x16b40c78871015e 0x253409d80210072 0x6442c88771036) (w 0x293c12487790e62 0x2162010c00d0bde 0x17bc527860d16d2 0x12f465b8498818f))) (q (q (w 0xcf422485790ab2 0x165c30b85070a06 0x216443b881b1552 0x9243bc876b0c1a) (w 0x1ec15882de81ef 0x814438860f07ce 0x3dc2d685a5031e 0x2cc0b88017018e)) (q (w 0x253408188730042 0x183442c88771036 0x1aa412487310032 0x17742c8800d1b5a) (w 0x103421286888043 0xed41e9887100ea 0x33bc27585ad0f3e 0x49420883ff0072))))) (q (q (q (q (w 0x1c54124877910b2 0xe62f78a4f1b5a 0x216443986250fbd 0x1a1439482490ef2) (w 0x1e7a03acdad028a 0x31e4388ad719de 0xffc063844f1849 0xe40b8806b00ea)) (q (w 0x1de400c802110ea 0x346d686a90492 0x16f465b83a08043 0x3dc59a84b7097a) (w 0x15fc3ab88771036 0x2494124876b19c2 0x3400c860d10fa 0x11a41568a788073))) (q (q (w 0x49420883ff09d2 0x293c124877910b2 0x264a063c8750bde 0xf43d58bd301da) (w 0x48c2a8821d0086 0xec3cf8767023e 0x58c4388bbd15ae 0x309201ec17100d6)) (q (w 0xffc01e8b0b0886 0x45403587c100ea 0x31c059817101ea 0x12d4174803910ea) (w 0x8443e892519c2 0x643068633129a 0x1aa412487790ed6 0x1122010c00d1b5a)))) (q (q (q (w 0x8441240398a06 0x3442c80190c1a 0x75c4ad400d8066 0x111c4fe837a8033) (w 0x25b41d18dc68043 0x734682403d8b8a 0x31e2b688dc80eb 0xea076c4b514d9)) (q (w 0xf44db40f78436 0x24c01d41158792 0x136c27c80048127 0x1ec1df8c1d0a92) (w 0x1aa40b880170e52 0x1112002c0b31b5a 0x47e227854b0d22 0x48e29586cf05c5))) (q (q (w 0x133406680190ce5 0x4f409c81230202 0xe944e680c08033 0x1bbc3ed8079093a) (w 0x1ac0b840c18492 0x198c0d1894e819b 0x2e4c2c641238492 0xfa416b413989b2)) (q (w 0x4006413b86d6 0x4f64d98520801b 0x217209fc28906bd 0xbbc09f415d9bb6) (w 0x206040843a827f 0x23320b0c4ef09cd 0x19120b1c8b9034a 0x182c2348ae5168e)))))) (q (q (q (q (q (w 0x49a0c7c6050c12 0x11920c8cb5108a2 0x5820d1c555103a 0x120c238416188d2) (w 0x28520d2c6090c0a 0x4040ee85e90036 0x69e25b8d7a8037 0x6e2f787410035)) (q (w 0x4ee21b813b129d 0xce20e3c4bd03f1 0xe0a04dc4530136 0x75e08080ff0ba6) (w 0x1fc15782a5058d 0x17bc4c485e905ce 0x8bc164811883d3 0x5ac26f865500a6))) (q (q (w 0x4ea029c0ff0202 0x2eea08cc2490eae 0x15603d817100aa 0x5c04383ab0d19) (w 0x21e277894e80f7 0x2a43dd82530405 0x1834081413b92fe 0x379402f813a8207)) (q (w 0x254620405f92fe 0x23e43a5416b8f76 0x253a0fcc73b129e 0x35ea105c68f1b62) (w 0x15fc27984f1038e 0x224c44788990ab6 0x2e92109c5ef0e82 0xc543f742178942)))) (q (q (q (w 0x2e6c0ae853911a2 0x26143948be1129e 0x1de40a286851b5a 0x2a41de421b8492) (w 0x1c3a10ec94d0dd6 0x293c3048469190a 0x9bc357423d8bde 0x83c6fe8d4108be)) (q (w 0x2f9c05587e2841f 0x1982055c7b50f26 0x1c740558d4f0a16 0x2e641ea8578849b) (w 0xcc128c2ad0c1a 0x322407a836884a7 0x51436d8a1d055a 0x9962f78a4f0e82))) (q (q (w 0x5ae0b58aef12fd 0x99e434857f1029 0x11445a88099024d 0x10d42b48794824f) (w 0x202c400857f0a86 0x1040784269901a 0x88401d40418212 0x29e053803a81e3)) (q (w 0xea051c0a30075 0x92c1144221852e 0x87e10f803a8453 0xea04bc0970075) (w 0x2a401d426184c2 0x97e12f803a8153 0xea135c2950075 0x1a1c01d425d84ba))))) (q (q (q (q (w 0xa063b0803a84e7 0xea147caf90075 0x2e0401d429596b2 0xa665e1803a852f) (w 0xea153cbcb0075 0x2dc401d42b19816 0xb46613803a857f 0xea16bcc5b0075)) (q (w 0x302401d42e393e6 0xbee58e803a85f3 0xea17ecc2d0075 0x77c01d42ff98b2) (w 0xc064df803a83bf 0x2ba2182cc870075 0x92c11343098496 0xc2e3b3803a844f))) (q (q (w 0xea186c24b121d 0x3c01d430f95ba 0x186030803a801f 0xea18acad10075) (w 0x172401d42c18582 0xcf64ee803a862f 0xea19fc24b11c1 0x349401d43599b66)) (q (w 0xdae4f8803a86d3 0xea1b7c77f0075 0x294c01d43779b7a 0xe5e57e803a8723) (w 0xea1d1cd4b0075 0x1e6c01d43ab9746 0xede461803a875b 0xf2a1deca8d0075)))) (q (q (q (w 0x92c14f43c18496 0xa7e6f2803a8497 0xea08bc1170075 0x91c01d43c587da) (w 0xf1e247803a848f 0xea1e4c6710075 0x32ec01d404d809a 0x9b6136803a8797)) (q (w 0xea032c0650075 0x1e2c01d43398672 0x7ce0f9803a87a3 0xea04ac0950075) (w 0x80c01d43d59882 0xfa653a803a8407 0xea0e9c1d30075 0x8fc01d43eb8af6))) (q (q (w 0x64e0c9803a847f 0xea04dc09b0075 0x266c01d41f983f2 0x4ee09d803a87db) (w 0xea02fc05f0075 0x1c09d403b82d6 0xb140dd405f80be 0x1b8408c83370506)) (q (w 0x12f41af813f0af2 0x1bbc3b58001096e 0x201c3fa824914da 0x18cc406857f0ffa) (w 0x1644006880514c6 0x4ee00081228233 0x45440184910fa9 0x255a0b5c7fd100a)))))))) (q (q (q (q (q (q (q (w 0x49409880e501e6 0x2fc12486d70dde 0x16941da820502d6 0x1fec4a6822712e6) (w 0x4642e2800d0ffa 0x14f447441198066 0x204419a877b0e7e 0x298c08c87fd0ff6)) (q (w 0x466019800d100a 0xcf454181db01cd 0x109421f826f0f3e 0x16942d685890b1e) (w 0x1ec17340e78afe 0xeb40ed853309be 0x81436b81430282 0x1d5c36d874101ce))) (q (q (w 0xab412481450bde 0x206c43a887d10e6 0x253408c800d10b2 0x2a4095407b8802) (w 0x9bc4ad81d103b6 0xab40a288d90db6 0x1ec00081190312 0x1ee08c821d0c66)) (q (w 0x744073c26f0255 0x51436d8b990e22 0x376409d88708283 0x50e43b887510fa) (w 0x21a40ae813b10b9 0x1e8a09dc86310c2 0xa342b387a70246 0x6d43a5812f19c2)))) (q (q (q (w 0x50431880a3012e 0x1f446c809504de 0x1dac17986330b22 0x1b6c4ad81d10492) (w 0x4ec00082ad028a 0x18cc08c85910286 0x45401d407b80f6 0x46403d894d044e)) (q (w 0x39412f817e8077 0x21645cf86d7024a 0x89c4ce8205012a 0x117204bc94d017e) (w 0x1ec01d80970002 0x9ec3ce403b8232 0x41cf8d511462 0x21a4430824914da))) (q (q (w 0xca03dcd7f10b2 0xf417d403b8076 0x3961968d5a8147 0x114c04c803d0841) (w 0x21d441c87de807b 0xcc42c803b1102 0xbcc01d818a822b 0x1f5201dc001022a)) (q (w 0x298c3fe873f0666 0x456000800d0ff6 0xa3425a88870f39 0x1bbc098886914da) (w 0x46642c824911b2 0x462051c44f0145 0x375a08cc03b1afe 0xcc5cc86d7040a))))) (q (q (q (q (w 0x48e1d180a90162 0xcb409a82930b51 0x191c4b58515187a 0x10d42c485ad0c8a) (w 0x1f7c3cf812310e2 0x338425a860b110e 0x1d5c319853114da 0x51436d82490ed6)) (q (w 0xeec20641238afe 0x6ec03587530592 0x1c4142817d196e 0x18dc06181050b12) (w 0x21c43cf8993086a 0xbb42b581cd0532 0x15fc0918d0505ea 0x164440d887710fa))) (q (q (w 0x9243ab80950c66 0x221a038cdad0e2a 0x1fbc146879301da 0x1c417988d90dbe) (w 0x1bbc08c81150076 0x25c01940718492 0x1bbc03881310146 0x1c608a803b0492)) (q (w 0x21ba04ac1d11b3d 0x25e02e82f31462 0x1c404b894d044d 0x1404149813880e3) (w 0x9243bc88730162 0x25e3ef8dad0e52 0x1b6c124876b04a5 0x21642f78a4f028a)))) (q (q (q (w 0x25e0f780968147 0xbd4176823513c1 0x9440c383110b2e 0x7bc01982ad0c1a) (w 0x164442c88771102 0x1b6c12487790ed6 0x17bc52781450d0a 0x172058c07100de)) (q (w 0x2202058c0b11462 0xe6c04b40a38146 0x216444080a31a0a 0x2c4421806f0076) (w 0x403882490dde 0x159c2b086048077 0x25e2c080da80e3 0x22046ec884910e5))) (q (q (w 0x26e079809a8147 0x2c657d83fd0f3d 0x2012076c3a30ff9 0x18fc3ef410583e2) (w 0x21d46ec811590e6 0x48e2298a828233 0x21d209ac14905c5 0x15fc13240a38146)) (q (w 0x298c082880d096a 0x401d800d0ff6 0x63a03dc07b020b 0xccc270896f0ab6) (w 0x49401a868104e6 0x3d409a82e307aa 0x1c1f181d105ce 0x51436d84d10746)))))) (q (q (q (q (q (w 0xab401d85ef149e 0xb8a09ac0a90802 0xc8436b81250962 0x2a409a829f040a) (w 0xd5c44b41358076 0x1d5c39888b11192 0xab40c741398492 0x223209dc5ef149e)) (q (w 0x156c09d84ef03f2 0x18cc12486ef0272 0xec082807b026a 0xa0c197819a8277) (w 0x1cfc0d581dd0196 0x1b6c5cc8c890e22 0x293c1568071028a 0x924377813f0bde))) (q (q (w 0x34740ba86270197 0x182412487310426 0xab42f78a4f0c0a 0x5062ad8d6b0cd6) (w 0x1844293801d1a71 0x50446c88990e86 0x92439881f90ae2 0x120c6b5866b0e82)) (q (w 0x293c2ad86050c12 0x32a00ec2ad0bde 0x22cc448814182ea 0x156c304801d13b2) (w 0x19ac2f78a4f0272 0x4ec08c82ad1ad6 0x41401d8633026a 0x4940a6401d80f6)))) (q (q (q (w 0xf8c07a85d68233 0xec054800705c6 0x18241da81608277 0x26cc5118b9b0287) (w 0x220443e887110f6 0x293c124873110ea 0x5266b5866b0bde 0x1dac1798251026d)) (q (w 0x293c0a286db0492 0x4ec0a4803b0bde 0x41408c81450db6 0x1ec01d801d055a) (w 0x8340a1865a826f 0x4dc29b88b71442 0x1b6c08c813b0292 0x19ac2f78a4f028a))) (q (q (w 0xab4082803b1ad6 0xc4209bc01d00f6 0x1a1414f820503de 0xab4082803b028a) (w 0x50e09b801d00f6 0xec0b1821b1139 0x1a0409283ca8293 0x347c19a848d1a1e)) (q (w 0x41412487570292 0x4dc0a180a302c6 0x41603d803b003a 0x58c082821b1131) (w 0x7409b81430146 0x58c3d8807b0076 0x7409b81430146 0xec6b5866b00f6))))) (q (q (q (q (w 0x1ee29d801d8002 0x2cfa051c3431821 0x13ec6ad82eb0506 0xdcc51180570146) (w 0x21a409f807b10da 0x218c6fd886710b2 0x35ac33582490dde 0x3407641058076)) (q (w 0x18140068a72826f 0x17bc52781438ab6 0x4dc0b182ad0293 0x4de082803b00f6) (w 0x1b6c09b81190275 0x1ec08282ad028a 0x10a42c08928826f 0x184c1dc80af0742))) (q (q (w 0x26cc4128a2302ea 0x21f443887fd10f6 0x35ac335881b1102 0x17bc52782ad00e2) (w 0x2bc0a18162815f 0xab401d85ef149e 0x2be09b807b020a 0xee4494828b012d)) (q (w 0x18543098435127e 0x20943cf81cb1446 0x21f4438887b1366 0x35ac335881b1102) (w 0x85c1798140812f 0x156c3048d6b0cd6 0x58c15685ef149e 0x2bc08c83cb012e)))) (q (q (q (w 0x293c1568071026e 0x41401d807b0bde 0x924377807b1086 0x3402f87fa80f7) (w 0x39432740978076 0x307420684ef0bc6 0x182c1548107009e 0x1824302848308de)) (q (w 0x293c6d687290e2a 0x16cc2d68da50bde 0x19ac1df85990b62 0x120421440af9ad6) (w 0x13c60e84db081a 0xa9459f867b020e 0xefc2cc85b3015e 0x1c5404b885d1b4a))) (q (q (w 0x35ac3358dad0e52 0x219c6fd8863102e 0x21a409f807b10be 0x216401d82490dde) (w 0x1e741468d5a812f 0x15c42e82d10146 0xdcc5118243076a 0x217c09f809710da)) (q (w 0x37ec433885910d2 0x19ac12486ef10c6 0x1ec00e803b1ad6 0x15e00687fc803b) (w 0x15c00686d31005 0x1ec0a28685026a 0x209202bc01d055a 0x58a04bc8810c1a))))))) (q (q (q (q (q (q (w 0x15c15680970292 0xec02f801d0076 0x18441bf80da80af 0x16c42418ac50e86) (w 0x20946f886090b66 0x21f4438887b1366 0xab403887411036 0x21aa02fc5ef149e)) (q (w 0xe0a051c03b0cea 0x32c0ee839302ea 0xbcc4078ac514da 0x19ac3a086730df2) (w 0x1bbc09f80711ad6 0x293c2ad86090492 0xcc419782ad0bde 0x208c6d2881e815f))) (q (q (w 0x2bc32940cb835a 0x28c6b5866b0196 0x1ec00e805700be 0x1bbc02f82ab0076) (w 0x7403d803b0492 0x90c43d401d80ae 0x220443e887110e6 0x76000801c80af)) (q (w 0xec2f7874104cd 0x178460f405f803a 0x21ec4d9882d1bfa 0x28c4464407b90fa) (w 0x19ac00e805f00f6 0x1b2c2f787411ad6 0x2e62051c03b028a 0x18f40ed8dfd06aa)))) (q (q (q (w 0x17c03d80a3055a 0x1d040a286db0d96 0xec6b5866b0bde 0x112a00ec001003a) (w 0x9f43bb405f835a 0x74019407b9192 0x10d42ca840c803b 0x1de047874d00ee)) (q (w 0x45c1f48d050dc9 0x7442c803b01e6 0xb8a047c00d0ffa 0x131a051c0a90406) (w 0x251425a8c9f1366 0x3d405188710866 0xab45cc8c8903a2 0x1d040a286db10b2))) (q (q (w 0x28e01d85ef149e 0x2a60768cb503cd 0x21c421981d51289 0x343fe80a30152) (w 0x1b6c047879f10b2 0x74122803b028a 0x238c01988750002 0x1b2c107408f803a)) (q (w 0x742f78741028a 0xec43d808f10b2 0x10e44a7408f8066 0xacc33d84d70742) (w 0x9ec152879d0fba 0x354425b84bd12b6 0x8dc1f480d103a2 0x1cfc37786db04de))))) (q (q (q (q (w 0x914124814511b2 0x205c01d801d011e 0x343fd8d7f10c6 0x1a5a051c85510c2) (w 0x2a644a876d08aa 0x4cc21784ff1839 0x88c1e1885f081a 0x96c19e806b10ba)) (q (w 0x3f41d2804b0456 0x19cc0dd80a90f7e 0xbfc3ce8287069a 0xb9415782a501ea) (w 0x8dc1f481d105c2 0x1b6c38a872904de 0x36b400088d90e7e 0x23c1228633028a))) (q (q (w 0x219c4318817003a 0x343fd8d7f0076 0x9bc1f4400d8146 0xec4ad88d903a2) (w 0x51436d808f048a 0x400e800d055a 0x7ac22f400d8066 0x161400f84d7058e)) (q (w 0x1fc406482a50cf6 0x219c6fd87dd102a 0xb944ad881710c6 0x177401d81db1732) (w 0x51436d82f3003a 0x35ac33585ef0e82 0x317446c827504e2 0x92437782f30c66)))) (q (q (q (w 0x4019808f001a 0x7401f879c803b 0x1b7c01f87928097 0x1bbc179868b0096) (w 0x23c006801d0492 0x2f0464f400d8002 0x24d40368194803b 0x25c42c404b828a)) (q (w 0x1ba01dc03b001a 0xcc000803b001a 0x1184079876c801b 0x22044d98a228077) (w 0x1f02036c87d10f6 0x32037c0b50122 0xc4c383408f860e 0x372048c00d0a82))) (q (q (w 0x1ac00080910982 0x2534185835907d6 0x21f2048c00d01e2 0x1504182826f1516) (w 0x3c412380910012 0x344a683590b5a 0x9240a28757126a 0x2a1431486628123)) (q (w 0x70c5198cd513b2 0x3412486ef0eae 0x16ac2d683d30c82 0x244078894d06b2) (w 0x25340d04091801a 0x1d2204bc00d07a6 0x69c4a240a396da 0xdf4069841b084a)))))) (q (q (q (q (q (w 0x14840e3857f076a 0x21f443a89b306c6 0x9243ab887b10ee 0x10042ff83b31242) (w 0xed43e287ac8153 0x341c212841b07da 0x20bc55584ef129e 0x1cc44d38c3f0baa)) (q (w 0x2aaa057c00d0492 0xe4421185d509c2 0x6d430d838b014e 0xc740a8874902da) (w 0x2d6006821f0226 0x1c3c1f283410c31 0x117c37080c9868a 0x1fbc464811b0e86))) (q (q (w 0x248412486ef106a 0x34c6c040cb8bfe 0x28843ac801b0aea 0x201445688b10afe) (w 0xdec1c780cb015e 0x1d5c05a89a7187e 0xecc49082490ed6 0x2a420086330bfe)) (q (w 0x135a057c091040a 0x3465cd84090bf2 0x21c43ef85210a4e 0x1ff443a89b306c6) (w 0x1cc440d887710fa 0x24840a289350492 0x335439f40e58bfe 0xc94277832d1736)))) (q (q (q (w 0x8f42d682a11556 0x924398855b08be 0x3672076cc3f001a 0x146439d8cab0ade) (w 0x11a4555875b09de 0x1c3c30185ad076a 0x17bc527855b08be 0x182c30d8d0d040a)) (q (w 0x300c3a4816d036a 0x32c076831d02a2 0x3b60068633040a 0x1bbc3ac8d030dc1) (w 0x39407680fd8ed6 0x18cc09c82050492 0x87c0898091015e 0x17e2057c641001a))) (q (q (w 0xe0c6eb870d00d6 0x148400d81c7101e 0x1ff443a89b30fbe 0x24d443d881b10fa) (w 0x19042ff8921028a 0x203c045809481db 0x3b41798180812b 0x100432082490dde)) (q (w 0x1b0410a40ed801a 0x2b342c484d70476 0x1540e3857f1736 0x21c46ec80e50fbe) (w 0x21dc43e87fd10ea 0x24d412487570e62 0x19042ff8713028a 0xcb437040e5811e))))) (q (q (q (q (w 0x1bbc2d68a6f14ee 0x98a082c00d0492 0x2a14144889319aa 0x34c08285891516) (w 0x9243ab857f11b6 0x156c2ff83b31242 0xd1425b845881a7 0x1b843a18527004a)) (q (w 0x22643f78a330236 0x3f40698835117a 0x248412487310dde 0x4e407281f70bfe) (w 0x3b400686410c66 0x6d2057c091015e 0xdf42118a4d014e 0x156c3878ac5076a))) (q (q (w 0x87c10285ff1242 0x19d439a40d3801a 0x9243b588cd0e8a 0xd1c2da8d3881fb) (w 0x12f422f87db0e86 0x234408d86e1096e 0x3f4069833b1166 0x248412486ef0152)) (q (w 0x34e00082050bfe 0x1594408883d01a1 0xdcc3c2870f158a 0x924398855b08be) (w 0xecc4908145126a 0x17e2068c1c70bfe 0xf9c6a6870f080a 0x226440688d10236)))) (q (q (q (w 0x1cc40688835117a 0x4160a289350492 0x117a083c0fd0696 0x408341178a6e) (w 0x81406980fd022e 0x41e370820081a7 0xc8c06e80f90755 0x9243778107065a)) (q (w 0x34c07e85ff1242 0x3405780010122 0x21f4519818081f3 0x924377800101f2) (w 0x34057809101a6 0x4fc02a8b3e81f3 0xd2440888b701a2 0x3940388217068a))) (q (q (w 0x29dc15082bb0696 0x1bbc083832d0646 0x1c4c0a289350492 0x34c2f78a4f0bfe) (w 0x4006808f01fa 0x67468886e080ab 0x2bc07c805510fa 0x15604882490dde)) (q (w 0xcac14b800314cd 0x2042048c00d1476 0x45c45840af86e6 0x34e15a800c81a3) (w 0x3207cc34f0019 0x54c00640f181e2 0x4660a8800c822f 0x32099c14f0019))))))))) (q (q (q (q (q (q (q (q (w 0xc7c00641358296 0x4ee18d800c826f 0x320a0c1470019 0xc9c00641438646) (w 0x526194800c828f 0x320a5c3250019 0x23c10c414d8656 0x44e089800c829f)) (q (w 0x320a8c21f0019 0xd4400641538632 0x58618e800c82bb 0x320b1c9eb0019) (w 0x374006415582aa 0x5ae14b800c81bb 0x2f8a0bac08f0879 0xa9c0064187811e))) (q (q (w 0x62e5ec800c8313 0x320c7cbf30019 0x4b40064195857e 0x676493800c825b) (w 0x2cfa0d0cc6d0019 0x2f6c00641a7811e 0x72e0478cb08357 0x320eacc8b0019)) (q (w 0xc1400641dd8602 0x7be047834c83cf 0x320f8cc930019 0x60400641f99b36) (w 0x806368800c8303 0x32101c98b0019 0x2194006420d861a 0x84e5ee800c841f)))) (q (q (q (w 0x3210aca770019 0xc54006406180c2 0x86e160800c8433 0x3210ec3170019) (w 0xcfc006421f94de 0x8ae1ac800c844f 0x3211dc3690019 0x564006425186d6)) (q (w 0x94e29f800c82b3 0x32131c5d50019 0xddc00642659b96 0x9c634d800c84cf) (w 0x32139c5410019 0x70c00641f783ee 0x9ee1e2800c8387 0x32123c2470019))) (q (q (w 0x1340064285878e 0x9b6136800c809b 0xaa2143ca3b0019 0xf440064289811e) (w 0x7ce0f9800c8517 0x32146c8d30019 0xfac0064293949a 0x6160c2800c852f)) (q (w 0xb2006c85b0019 0x23c029402d811e 0x66047801880a7 0x4b4007c281001d) (w 0x15602a8032811f 0x2022096c26b0779 0x3e400882650442 0x12fc0b2428183e6))))) (q (q (q (q (w 0x11e461a8dd30bd6 0xa04196820105aa 0x59602a814b0516 0x10842748425010d) (w 0xe5a043c38b08ea 0x21c1bd42818442 0x29c1c3891b079a 0x59602a8165010f)) (q (w 0xa664ec873f10e9 0xf74110880909d5 0x3c407c89cf0fee 0x356c058429f82a2) (w 0x313c058c26f01e6 0xd4a153c0f1065a 0x59414f82a7038a 0x7cc0a5832d0532))) (q (q (w 0x121c059416580aa 0x10944a2809f096a 0xe2c1bd842108ea 0x29c1c380a70722) (w 0x2eb414c429f80aa 0x2c61d829f10ea 0x7cc0538281070e 0x3dc3cf400b80aa)) (q (w 0x21c42cd8ad70b5a 0x8144d9887b0ffa 0x11b43c840f781e2 0x141422c82b303da) (w 0x2dc11b80ab0cc2 0x180c0908561073a 0x11a430582d91a76 0x9c31d8649059e)))) (q (q (q (w 0x4ac2d68bf70966 0x8140b382f9146a 0x293c12487310dde 0x194c1c4838f0bde) (w 0x24d42ff83b301ee 0x7cc61d8371028a 0x6d407881610016 0x15409281510232)) (q (w 0x182c5c8880a804f 0x1ac324846902e2 0x28d40138bf70966 0xe2407b808d05f2) (w 0x51449a8c3b06e2 0x17bc52785ff0766 0x54408c81b50016 0x154078812502c2))) (q (q (w 0x5c422f880a804f 0x18741b785ad00d6 0x1540f980270fee 0x6d40a28935040a) (w 0x4940b081510232 0x370c405402781e2 0x12d40b884b314e6 0xbe438e806b005e)) (q (w 0x24d4110812d03be 0xbe2f78a4f028a 0x1c3c0b88405129d 0x21ec3fe887115f6) (w 0x2ae0a289351366 0xbc055808d189d 0x81402a81f3004e 0x54408c81b50016)))))) (q (q (q (q (q (w 0x9e078812502c2 0x117c50387430191 0x21d451082990fce 0x9c41388b113b2) (w 0x9242ff86ef1242 0x81402a85dd02ca 0xce2013c03301e2 0x2ccc25984190826)) (q (w 0x6ac0aa8a67076e 0xa2c5bc80e101a6 0x54c09b815100aa 0x21c017c0f1004e) (w 0x21e02a8027026e 0x2ae4588a210479 0x198421280930179 0x13bc0468d9d129e))) (q (q (w 0x30ec25284af00d2 0x54c0c782cd139e 0x299c15c82cb038a 0x1cc409b81510012) (w 0x3612034c0f10492 0x18244d980690c1a 0x11a42f78291149e 0xbc055808714ce)) (q (w 0x3c4102805503e6 0x9c09b82a102a2 0x2c443a40278066 0xcb4133826f1ab6) (w 0x8ec04b8143029a 0xa4126402f929a 0x1c7412484b50e62 0x224456b87a680d3)))) (q (q (q (w 0x5140348935100a 0x3cc110804d0596 0x138c0db82b90426 0x49408c813b03ce) (w 0xc2c2d5802f050a 0x1540f9894d0476 0x8fa017c097004e 0x3c276830f082a)) (q (w 0x53407083b70022 0x7cc1398091050e 0x1ac179840a809b 0x9bc00782b117a6) (w 0xa7c0e040698442 0x4940f9806901f2 0x1340f38119022e 0xcb414c8055004e))) (q (q (w 0x3e45e94087805e 0xa6404380b11ab6 0x88413781f3065a 0x9c017804d03ce) (w 0x12d46e0408780aa 0x92439885eb0cc2 0x25e04688748127 0xb3461d84ef0125)) (q (w 0x72049c2cb03e6 0x2c04b8093011a 0x50c10a82a1036e 0x3cc11080870426) (w 0x49408b811903ce 0xbc0138055009a 0x1f3a005c0010066 0x341423381990536))))) (q (q (q (q (w 0x170425a80c51206 0xc06c89570966 0x22c19682a10832 0x16ac143827300d6) (w 0x2e9c0c282190436 0x2ea013c94d01e2 0x474010844707ee 0x22c655804318d2)) (q (w 0xd6c11282e91a0a 0x75419680cb041e 0x1bdc0b586330296 0x860898205028a) (w 0x54c017c0d302d9 0x2a408980210087 0xa2c0058027040a 0xd601a8a58809b))) (q (q (w 0x13202ac0a70792 0x9c0b580550002 0xbc145404d8016 0x52c1c5802f8226) (w 0x8140548d5b065a 0x13412f8a5904de 0x19040b5800b004e 0x9e005802701da)) (q (w 0x18cc09c835d0f11 0x52a026c5ff0766 0x654102804d005e 0x2c013816b129a) (w 0xbc00480a2805f 0x814026814b0226 0x9c0b5894d032a 0x392017c0010016)))) (q (q (q (w 0xcb432081390ca6 0x9c0ca802f028e 0x2534005863302d6 0x343c11687b2804f) (w 0x1c9c069828a805f 0xa5452c826b0716 0x203c0e8802f0116 0x52c1508d5f073e)) (q (w 0x3f405486e1065a 0x9243bc81450dee 0x17bc52785ff1242 0x3440a881130016) (w 0x25340138247040a 0x12dc6fc866c809b 0x234442482a50af2 0x28cc6af833b0236))) (q (q (w 0x1dac41a88a718ee 0x293c2ff83b30492 0x1bdc07e86e10bde 0x40264055828a) (w 0x16bc6d28302809b 0x71c22f84b707de 0x1c410b86631736 0xecc12487311abe)) (q (w 0x1c62f78a4f0bfe 0x7ba043c2a10295 0x6bc2d785b3027e 0x1b8402a8071057a) (w 0x15c0a286f7020a 0x117c2b285ff0766 0x134000807181fa 0x9c123820501a2))))))) (q (q (q (q (q (q (w 0xba026c00b129a 0x1de402a839f012a 0x3f42ff89210492 0x9fa017c94d048e) (w 0x21cc03688810b2a 0x3f41d9802f0152 0x44a682470bfe 0xbc6938758805f)) (q (w 0x51a017c2490ed6 0x1bdc370806d865a 0x17fc1d98057028a 0xbc000894d048e) (w 0x9e0058027009a 0x2cc02880ff0111 0x30046838b5f09b2 0x1ff465a87df0036))) (q (q (w 0x51449a88731036 0x36b439482490e62 0x51437b832d0dc2 0x9e0138032805f) (w 0xbc5cd86e11969 0x1cc40a286f7065a 0xb14428402f8492 0x6c0ec8549027e)) (q (w 0x24d437b88750532 0x1b8443e404d828a 0xcb40a2802f0dee 0x1d243058ce0805f) (w 0x1dac0b0811305e6 0x81406580f10492 0x814054863301e2 0x2962028c0f1004e)))) (q (q (q (w 0x5c4035855b1356 0x17fc4908145126a 0x24e53982388113 0x154049827b0111) (w 0x2c02880fd0152 0x3c40138205024a 0x182028c0010066 0xd202ac94d005e)) (q (w 0x6241d581c104c2 0xbc0a180dd042a 0x144005805504f6 0x13bc32640358002) (w 0x178c2bc894f0c16 0x16b4124876b0bc2 0x229c6d2889880a3 0x2364179805080ab))) (q (q (w 0x4e422f878900aa 0x3c40b080710c66 0x17fc1d98027040a 0x652028c0350016) (w 0x23643fe40558ede 0x37405181428113 0x1440fb802f0127 0x9c01a894d00aa)) (q (w 0x8c4333402f8016 0x13c07f8175045e 0x15c05981710202 0x154017820b00e2) (w 0x17fc37b89350766 0x494005894d028a 0x40198035004e 0x2fdc6df8142805f))))) (q (q (q (q (w 0x15bc004838b03e2 0x3c42e5829702b2 0x1c4434f8a14806b 0x29644ec887506fa) (w 0x3d40b8806b006a 0xd9c05989351242 0x49400581450bfe 0x1d6201ac27b100a)) (q (w 0x22dc124876b0546 0xbc4598027006a 0x253402a40358002 0xa0c026802c80a3) (w 0xecc1af81d90eb2 0x152437b89350ed6 0x17fc00d89d910ea 0x22c45c481450492))) (q (q (w 0x144448889f1166 0xbc40280350002 0x65200dc00b004e 0x18ea013c05502d6) (w 0x1ac0c2402f9aa6 0xd60b78173024a 0x31cc00783af03f5 0x26742e28251043e)) (q (w 0x141c01c404d81e2 0x275c479858b0af2 0x1bc437983470686 0x183417981c30366) (w 0xe641188ab10e6 0x49425984190309 0xed426a84d908d2 0x1f4c2b78a3900a3)))) (q (q (q (w 0x1c9401a80f501f6 0xbcc0e186ef11ca 0x1560788cc31102 0x1c9401a80f500a1) (w 0x12d43c08779126a 0x183427a87330b16 0x16ac2d6803900aa 0x7cc026894d0b4a)) (q (w 0x2c00d803301e2 0x1ff437b8192806b 0x16b42c5878114c6 0x3c44a685a514e6) (w 0xcc0f9804d1022 0x7cc02680351842 0x112201ac00b0036 0x162c2bc84fd09f2))) (q (q (w 0xd1c1a189d711e6 0x70c0d986f10de6 0x18342d689d910ea 0x22dc413894d0b4a) (w 0x3c444f81f3009a 0x2c00d80350066 0xd40248956806b 0x9a01ac0f10036)) (q (w 0x2c01a8027929a 0xe616e8166806b 0x9bc0c0832d040a 0xbcc46c86f70a52) (w 0x1264528873028a 0x1ab46e384250229 0xd8c22f83b50b5a 0xe4074404d90f6)))))) (q (q (q (q (q (w 0x14a4012826f065a 0x81402682f311b2 0x3004066800e8073 0x3ac014404d81f2) (w 0xb2c3e082610df6 0x8843aa83ab059a 0x85407780dd0426 0x1340c481470286)) (q (w 0x26c13d8145126a 0x19c0c0405183e6 0x12401c805105e6 0x6045b581668073) (w 0x1bdc1d9832d04de 0x5142ff865311b2 0x202c53187fd143a 0x6c01a800b0072))) (q (q (w 0x117c01940398066 0x6040b382050b5a 0x236419686f704de 0x27644588299028a) (w 0x6c01a803910ea 0x14b424c894e8073 0x183415981cf15ce 0x1e9446c86e10ab6)) (q (w 0x228445288ab10e6 0x1dac0a286f71046 0x1262ff89210492 0x12dc2db85b501b5) (w 0x117c3a182a5097a 0x26cc00e888119f6 0x248443b881b10f6 0x20f40f740518bfe)))) (q (q (q (w 0x159c30682c50dc6 0xbf40f2857900d6 0x1565eb8c4f0afa 0x2364370826f046e) (w 0x814028806785e6 0x9243b581450dee 0x1c60f9809b0092 0x9fc02585b7034d)) (q (w 0x1e7c0288743054a 0x21ec4d9801d1102 0x1242ff892110ee 0x12e17981808093) (w 0x51437b80710092 0xc3c5eb40498136 0x7fc3fe405183e6 0x14b425b83a100e3))) (q (q (w 0x33fc2c585b50e86 0x30844088a73143a 0x1fd4403880b1006 0x1cc43b587791242) (w 0x6c12485ff0092 0xcc00580350072 0x9bc02a80328093 0xa644ec88d9068e)) (q (w 0x21d445b889f03e6 0x12440282490ed6 0x6c01a800b0072 0xe600d809b12ae) (w 0x5d2024c00b10e5 0x7640408549046a 0x26cc1df8df11b4a 0x24d4024887110f6))))) (q (q (q (q (w 0x2c2ff83b3028a 0x92024c0350072 0x59c2d6845f01d2 0x14a40c0832d040a) (w 0x12417981450dee 0x122012c0350036 0x96012826f11b2 0x8d43a7816903d5)) (q (w 0xefc3618599056e 0x200450e8da50a4e 0x94403880b1006 0x9242ff87310766) (w 0xe400d85dd0016 0x960198633006a 0x2040ec82af05bd 0x21cc40d801d07ce))) (q (q (w 0x24d4440887110ee 0x1261248731028a 0x156c1f3874315cd 0x228445288ab0dc2) (w 0x51437b888f1046 0x17fc49082490e62 0x1bdc0f9806680ab 0x19e124876b028a)) (q (w 0x15204ac46f0059 0x1c2024c04900ce 0x200450e83e70e86 0x1243fa88071022) (w 0x248412487310036 0xe400580250bfe 0x12012c033006a 0x59c45b83430032)))) (q (q (q (w 0x5d46d285350b5a 0x2040ec826f046e 0x24d436d83b311b2 0x21d44ec832d0a92) (w 0xa645c481450bfe 0x209c44f88911162 0x2c0128805115a 0x1601a80390036)) (q (w 0x76404080950985 0x220443889b310f6 0x17fc1d98145126a 0x1600080048017) (w 0x66008815d03b9 0xefc2ad83810059 0x286a012c1d90037 0x4940fc81630f6e))) (q (q (w 0x12016c141026a 0x17a44084005851a 0x3d40d0832d0ef6 0xe1421084b300d6) (w 0x1ba427784b9107e 0x11e414982650882 0x17a201ac28b000a 0x1b9c47688110806)) (q (w 0x11043bc841509de 0x92427684e913ce 0x534196806b0006 0xd41438215051e) (w 0x12e42744003800a 0x29c1c5842106f2 0xa2a001c0050006 0x22d201ac0f114f6)))))))) (q (q (q (q (q (w 0x11042888b8704d6 0x11e41328011015a 0x6145d3822b043a 0xd40488273050e) (w 0xc4a6800502d6 0x145423184ea8023 0xa842ad823c806b 0x3f4083832d0296)) (q (w 0xd412486ef040a 0x3c4533800508ea 0x24001816b04e6 0x97401b40398022) (w 0x29ac1d483b104be 0x19fc3e5883f0bb2 0x12bc25284ad0072 0x299c23a80350226))) (q (q (w 0x24139816b01e2 0xe00280030022 0xca008c287011d 0x13942a740038006) (w 0xc3c67840358c86 0xebc01a8247076e 0x8642d5822b050e 0x3c401381850436)) (q (w 0x54c0714037929a 0x98c572864b093e 0x12c425388dd06ea 0x30bc190856d095a) (w 0x8440c403982a2 0x22c1cc817104be 0x36b4354803900d6 0x10c0018005006e)))) (q (q (q (w 0x140898003006e 0x2b841c2856c8043 0xe62278c8f11ea 0x126053838b0641) (w 0xdc01c80210516 0x21ea010c0050006 0x1d41ad40558f12 0xcb402a8067844a)) (q (w 0xecc12486ef0296 0x60c02180718bfe 0xe342e04043840a 0xd6c1b884771a0a) (w 0x1fdc02a8221116a 0x8140a581d5065a 0x17fc1d982490dde 0x44c1458043191e))) (q (q (w 0x22d203ac005006e 0xedc040c4b318c6 0x34c0708b790fee 0x10c647865900ea) (w 0x44c00280370516 0x32c02a404382a2 0x17fc1d9863300e2 0x1c413b80a280e3)) (q (w 0xcb4329805480e3 0x17fc1d982050296 0xc433a81d280eb 0x117c259880b01ea) (w 0x1542d6838908f6 0x36fc323856d0a36 0x196403a827716da 0x10c0048071191e))))) (q (q (q (w 0x840a285ff0766 0x8140028003006e 0x2bc40540218226 0x10e19681068063) (w 0xdc12486ef0296 0x22ac1b988a480e3 0x17fc490880e80eb 0x74407388d8811f)) (q (w 0xc841be808f027a 0x23e07e85ff1242 0xb6c25a857f07c1 0x2de407e801d05e6) (w 0xa2c0c180710542 0x17fc490802102a2 0x1401b85ef149e 0xdc024801d8006))) (w 0x24c0050006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,33),(1,986375190147874848),(2,1835054),(3,14698537099),(5,5111746638322529375956469358526495),(6,1139543212648317067),(7,810742502336348206),(8,93468824289326),(9,657604719695413264),(12,1139509673046728750),(13,60154341418833614065794253493385707530),(14,594262906265635812658628640800),(16,76470867588751915204591648),(17,1396151621163098134),(18,492784368371396820528196882140514780176402),(19,129207247683630),(20,534853572365972554773314044048),(22,7600774715930231939179),(23,76171182126832588811780138),(24,76170960423580104703426590),(25,114),(26,626469297404197724800308306109),(27,1058469622121185326),(28,9335137997465191137487),(29,132506251829294),(30,9335137998013738508433),(31,16980385937),(32,65289816583988174828748935),(33,96723363809176049704394784),(34,279804674938864631319263182879),(36,594273787077645715631275098144),(37,1441245343609372704),(38,47525032766933791261348381840776626207),(40,9298244509314483306542),(41,3910921431502689624087),(42,109416420733248412563537962),(43,896344759624742158218954694720),(44,8855450541172038983792),(46,524335),(47,1360219033223684131),(48,8670987648018660180014),(50,1085497817961938990),(51,96723400635043673937510432),(52,4888506426395509272677749470003226),(54,11409768509),(55,10201727009),(58,76170960693796082346049578),(59,7464753769368126177029977337618449),(61,96722921060226305844699168),(62,1080977164629041184),(64,40047557450034985474864012071263191174),(65,8855369462080464085024),(67,12617728051),(68,86864640081950),(69,113809185431598),(70,11878801440),(71,343044507442803170327108614611188633157664),(73,9335133493863080362154),(78,15100739608),(79,9298167906332932571166),(80,63229100097574),(83,113809051148334),(89,17594266632214),(90,626470204061641925474833883182),(92,1062963870932803631),(95,9335137998015014060238),(96,20771215836046086921167016915661611014),(99,9335065929974676054216),(106,139103053152289),(107,2515303549404298113320173177192482),(119,1139514066327568409),(120,15771983918),(121,132503030603822),(124,16980091061),(126,1135039063197114474),(129,309519770571207098367086387232),(131,96723363809176044737888288),(134,66801121454999589233016966),(137,11611234350),(139,14698111115),(140,14698111123),(141,1080992561147805795),(143,9298244509317771944078),(145,1085481322938622097),(147,123708950962321),(148,1058466322848104595),(149,96768164479022),(151,131952066846832),(152,11807055750386760032288),(153,14698143899),(154,10671579275),(159,1441214007527940128),(160,10671579283),(161,12617924778),(162,432),(163,12617859226),(164,103366039781530),(165,12617924762),(166,11946770586),(167,1342130966025822218),(168,11476754478),(171,119857371897991),(176,12684976283),(177,87421577379930),(182,9335133493863080427692),(184,1288047087694594062),(186,1697298636805591089158),(187,8670951612621752713350),(193,131956496031856),(195,1008893738108371040),(197,87421577379904),(198,111225787599529898595065903),(200,123708950847630),(205,247603725516224686323537100806),(206,1302675),(207,1139539913442287833),(209,8855450586256848289936),(210,111838108831314865574789138),(212,80273610948643),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(229,91284894117780385517895718),(230,139103321661585),(235,23576710133406150403743754),(240,139104060407989),(241,11275657350),(243,986385086827159598),(244,19109822904837970723784270937030123542),(249,16174653486),(252,87421577379868),(254,113810125045895),(256,138550546153626),(257,1080951332146298992),(259,166029410197518),(262,1053940179675463727),(265,12617982122),(266,12617941162),(272,132503030800430),(273,9335137997465191145678),(274,11806564787647223922720),(275,1053945678844493871),(276,1053936882281431087),(277,129758144512046),(288,8892384605701536342214),(289,109412398879118454434783311),(290,16980517037),(291,1135039063265132590),(292,413),(293,9335137998013805494319),(297,129203287834763),(298,11142342363015744405542),(301,96768432914478),(303,97318255845422),(305,131957302051020),(308,76171182126843040279805982),(310,16979959854),(312,846764151456030862),(313,11409768594),(316,3758481430),(317,13892673582),(323,12148097178),(324,145657470380010445446106410095634743967754),(325,94018043166766),(326,1302574),(327,93468018917422),(331,129202146820142),(334,139104060408025),(348,12081062034),(353,309515236545796537423426199578),(355,264949393471234821048244518918),(356,1823976541990764550),(361,8043708236831950307360),(363,932325396811464734),(367,1841990940500246534),(379,123709756219537),(388,1053936882281472047),(421,138554572169244),(432,856730678146176996341057290266),(434,247603725516224686324409622538),(438,8855148803290573307934),(441,563013182924087338),(444,8302021237500062253198),(445,14228750536),(460,1080950781651451934),(466,1751918947952836614),(467,139104395993295),(471,119860794843279),(473,3481963),(475,1085466478256726062),(480,8855085709464812511264),(487,8892384613948544639144),(491,202317723639856),(492,9297870661063897899023),(504,113813212414094),(508,132505983885488),(513,123705258926103),(526,936862535504150543),(534,355810211233259546),(549,11142914320168420458531),(550,70730425570698803507068954),(559,63229167231018),(580,596758736424455115552935502029),(581,9298172442926432641169),(587,411077715827796721407849408258558233034758),(590,14942074387581001416719),(605,123709823770777),(610,8855364939789139042336),(614,1751918948825358346),(615,1139539913442271385),(617,132505379938511),(621,1558295504352788506),(623,3154460686),(662,1693550280258109513),(663,911200040096166688525549699102),(675,1585320401323032608),(687,86865445388318),(693,139103322103961),(700,206715971502136),(710,1711436585126035516),(720,927820692370874383),(749,9664143376),(756,17594266599438),(757,53332488683552),(759,420),(767,424),(771,355801414938869777),(782,139104060145844),(789,481935193277063182),(790,63229099819046),(794,63779392733266),(810,3221610510),(812,15101272268),(821,3416427),(823,10671497351),(825,14315123789751604543522),(830,1085491220020134095),(836,1085497267669663952),(837,292764765259038737),(851,113810125037703),(852,3514655),(860,3186987),(862,9335115471219240435867),(867,684627416971264024),(869,3547439),(874,986399379740115086),(877,3547447),(880,175926223011872),(886,80273610948709),(891,3547457),(903,58830449360938),(904,35737886392352),(906,3514703),(908,131951059410991),(916,3514715),(924,1053922586415644778),(926,15101264077),(927,35738154893344),(928,3449191),(929,24025776169),(932,9335151511563211866284),(938,1139526716819398811),(946,7785349145),(952,9298244509316631068872),(957,68727195009084),(966,856720397590692278490995621914),(967,1135030261601239129),(976,53332488224793),(987,4612167953620597448730),(990,810742502202146849),(1013,123709823328401),(1023,87420973473856),(1033,1396179110765961254),(1046,13208922662317742096431),(1049,8634058098081557733406),(1056,10551749296938616569873),(1058,1080899648723738656),(1067,117269494144196338226946082),(1098,139104395993304),(1105,9335137998014946975950),(1111,15101198540),(1120,1085496718383653081),(1123,562985690770702365),(1131,648587070180663312),(1132,4362469408),(1137,16980517089),(1140,68727194976312),(1141,1139543212648005808),(1143,1080987066072694873),(1152,196819158614063),(1168,3481959),(1174,1288046537804562457),(1178,3547423),(1181,166029477404714),(1184,11806425149669892284448),(1185,1080983764853334109),(1187,114363101986887),(1190,227),(1191,53332488618016),(1197,170428664791078),(1209,1139543212648317130),(1214,132506990485703),(1216,1013397337601638536),(1218,3514721),(1220,3449143),(1224,1134987379708313724),(1230,1139543212648317098),(1238,3481903),(1241,128650578780224),(1242,113813010702478),(1254,122105197422654854925770786),(1256,932332544376094859),(1280,121508115685522),(1283,11806479192865420607517),(1289,1135035756071886909),(1293,927821796849270862),(1294,1053929181941620766),(1297,13356005721448725102666),(1304,62126769430560),(1305,16107044921),(1308,138553499271261),(1311,508942496047685664),(1319,3449203),(1324,8634058125027579117706),(1327,8634058125023820988551),(1328,123153691705405),(1329,10603667486),(1330,114363101986951),(1333,9298244509318241820880),(1336,128647558594598),(1337,1134993975368638494),(1352,1135037413930401964),(1355,8892384605702140330191),(1356,1135030266030194748),(1377,130307229155533),(1387,10551893412126692425745),(1388,11806425149669288181785),(1445,139104395690157),(1449,1666400589322141749),(1450,113810125037713),(1482,11031603344631304355874),(1485,12987016787981905813536),(1491,129207784546474),(1495,87421443252359),(1502,927828388952268815),(1515,9298244509318241452204),(1523,123155503587356),(1525,927828394523099279),(1535,138553566380233),(1537,9335133493863080468652),(1550,12765628834750780792858),(1556,1080981022584717456),(1559,8634058125027780444298),(1566,995415378242396298),(1573,9298086833846011830353),(1574,927820694585745436),(1575,9298244509314483323048),(1607,139104395993293),(1608,8265123210014256840797),(1617,10671571079),(1618,11806425149670160719904),(1626,119853277749312),(1642,13825065017),(1644,10183021592041931055122),(1655,132506252443793),(1666,1245241),(1669,91281500151093737711550502),(1671,9298140877039728304144),(1674,123708548259985),(1696,1612351895698735151),(1717,416),(1743,93469629595694),(1744,856725236946700783730016108570),(1746,13355960682152842616874),(1750,428),(1751,134704805863570),(1759,139102986330258),(1768,8855364983772758269967),(1783,119856968712249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521993 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x97c2fb84891521 0xdc024844f023e 0x8408980050006 0x313c0fa812a8093) (w 0xec5f5407197ae 0x154046800500e2 0x44c102828b003a 0x1242ff83b30042)) (q (w 0x760018005006e 0x3f201dc075114d 0x814017803b1b4a 0xee01b85ff0766) (w 0x202c4008da51005 0xecc46c805480eb 0xae410040918bfe 0x2441378c4f038a))) (q (q (w 0x12400e80090076 0xdc10281130042 0x21ca00ec0050006 0x60c1968225009a) (w 0x861368273028e 0x1bbc01dc06d020d 0x841b640498492 0x51c008832d0116)) (q (w 0x924377801d0092 0x1401b8dad0d52 0x1bbc03340118006 0x9443d40218492) (w 0x8443888730ffa 0x51c0618183065a 0x1c54354801d04e6 0xdc2ff83b31b5a)))) (q (q (q (w 0xec0088003000a 0xc01b82490dde 0x202008c01d000a 0x36400c83b70072) (w 0x53432c800901c2 0xdc6478273050e 0x23644404009800a 0x12d42648d0511d2)) (q (w 0x113c1e78a6b0cfa 0x236400588728033 0x9bc11080190112 0x74008800900a2) (w 0xcc0018005006e 0x2607880b48007 0x13241c583790965 0x2e05980f50806))) (q (q (w 0x2c008c0311019 0x46414580a70012 0x8140018125000a 0x129c063400981e2) (w 0x5440788a59185e 0x22c0b88398803b 0x186c00e802180d6 0x494002874902da)) (q (w 0x1aa400181610226 0x7600480f11b5a 0x29641c5808f00b1 0x494002817100d6) (w 0x3c46d686a902a2 0xc004801d0022 0x2992004c0f1040a 0xfe43b8401d814e))))) (q (q (q (q (w 0x47c1c2867d04be 0x46401c8241152e 0x24227801d0516 0x2600180f1000a) (w 0x12d426487650139 0x192c30582631586 0x1eb200ec5150e92 0x961ec87af06e6)) (q (w 0x2cc56b840305ee 0x446d686a902e2 0x1e7a008c01d005e 0x3cc046887115ae) (w 0x1aa40b8806b00e2 0xf0c0cd401d9b5a 0x1d0c2db80cf054a 0x117c31a86050e1e))) (q (q (w 0x20445398801143a 0x743fa88071016 0xa2c00a80110446 0x81409280050232) (w 0x248400181610226 0x242f78a4f0bfe 0x37c6d7401581e2 0xc40e280288063)) (q (w 0x300c0b681cd05b2 0x432018c4c90e92 0x13243f58d1502ae 0xc40178ad7004a) (w 0x3d46d686a902e2 0x1d409280b30806 0x72012c5ff0766 0x5403a802511c6)))) (q (q (q (w 0x58400485ff0766 0x1410280f10226 0x154a004c003024a 0x153a00ac005033e) (w 0x91c03285f11182 0x8ac0f384e1002a 0x564a680050b56 0x3c035817105ad)) (q (w 0x21c4303879e801f 0x100c37081cd0fbe 0x157c12486ef0166 0x146d686a9001e) (w 0x3e40018119024a 0x14546df8143065a 0x2408c800504da 0x2c147400f8006))) (q (q (w 0x36b4354817100d6 0x20342bf852e8017 0x2e12487570016 0x47c03480a70381) (w 0x79c137800b03e6 0x46408b8125000a 0x3c0018009002a 0x56c4968cd88017)) (q (w 0x1a4c118823302be 0x6b402783a502ea 0x8540e482bb0022 0x2cc07f80170086) (w 0x1bbc092800502e2 0x36b435482490d42 0xd2c00480150016 0x141348003001e)))))) (q (q (q (q (q (w 0x2400a800b001e 0x9bc04440118006 0x440f9801d03ce 0x49400a800f0016) (w 0xa5a005c0090006 0xd4030400f82ae 0x16ac123800f075e 0x22ba007c94d0456)) (q (w 0x145d3800f089e 0x297c147400f929a 0x36b4354802104f6 0x5601c80048023) (w 0x14413782210031 0x140078011002a 0x2c0048003024a 0x21c4027801a801f))) (q (q (w 0x1b8402a887310f6 0x1c5412486ef065a 0x9c2ff83b31b5a 0x1aa4059817101fe) (w 0x24c196855f1b5a 0x24001812504da 0x46005800f004e 0x1bbc004804b00ad)) (q (w 0x9c2ff83b30492 0x46008800b001e 0x96c110815703c5 0x4940b8806b1b3e) (w 0x18aa00acdad0d52 0xa240278689084a 0x11ac23785ad046a 0x136c2cc84ef07de)))) (q (q (q (w 0x20cc03a8da1143a 0x201c40588011006 0x1ca41d98011002a 0x3c0138dad0bfe) (w 0x49400280090016 0x1f52001c0330006 0x298c3fe8811140e 0xe0008002800b)) (q (w 0x2202004c32d010d 0x21c443987df0f6e 0xa34001400b90f6 0x5c400b80b28007) (w 0x2a62007cdad0d52 0x5c2008c8b714c2 0xa00ac5e900a6 0x2e540e5401780ba))) (q (q (w 0x53a00dc2310033 0x1c7c0d2401d8d72 0xb1c16f8243054a 0x7a407f810103ae) (w 0x18b42c085830422 0x20b44d981db06e6 0x206c43b888110f6 0x2002010c5ff1242)) (q (w 0xabc24e4025883a 0x20c445c89cd12b6 0x35c211881e804f 0x1c3c1be8563076a) (w 0x9c2ad862d0142 0x137c49d806b010a 0x262440985ff135a 0x158c16340278bde))))) (q (q (q (q (w 0x3fc08082750142 0x1aa42f48655002a 0x17bc4c488131b5a 0x93c46c402f835a) (w 0x9e013802f0063 0xb9403c84cd10ad 0xbcc46c80151026 0x1aa441e88c51102)) (q (w 0x76c2f789891b5a 0x1aa41038014806b 0x562ff89ad1b5a 0x174370800912b5) (w 0x1bbc2f7898903b6 0xb92004c0030492 0x204c46c8857099a 0x2ef466a8893103e))) (q (q (w 0x1e404285ef1312 0xa9417682e0806f 0x8241b281e88073 0x18b43a180d70422) (w 0x20f446288cd0ab6 0x76c01c85ff1242 0x6ea01dc5ef1312 0x350416487430ac6)) (q (w 0x40410882090ab6 0x81c26f801501fe 0x17fc49089ad0bd2 0x17bc4c481db0072) (w 0x29c429681d68073 0x158c2bc40439366 0x3fc02182f30182 0x17fc49082490ed6)))) (q (q (q (w 0x21403f860d03b6 0x251a021c03900f2 0xbcc2ed8a7108a6 0xb840d780428093) (w 0x1cc01b804905ca 0x262401d803900d6 0x2201bc1db0bde 0x7433940098002)) (q (w 0xbbc00d8254803b 0x6e13e8a3f1282 0x7a201cc39503ad 0x842c1804503ae) (w 0x6b42f78a4f0766 0x35041ca85630422 0x76c31685ff1242 0xec03c801c8077))) (q (q (w 0x95401783d70462 0x28fc4a0805f05de 0x1d5c377802104fa 0x17fc1d989ad0492) (w 0x760ed85ef149e 0xbe2ff89ad04ad 0x30201dc6bf0395 0x10e03987970f52)) (q (w 0x2ef4449881f0181 0x15840604045913a 0x10841be89010362 0xd402e804308a6) (w 0x164400a806b001e 0x2cc07f85ff1242 0x3c07f80450006 0xc21680150166))))))) (q (q (q (q (q (q (w 0x562c88009024a 0x5412486ef0009 0xd1c13e803a800b 0x17c4228083093a) (w 0x26b42c88035002e 0x5c405980ff0bfe 0x76c0928dad0d52 0x4fc24b40158006)) (q (w 0x207c4098ca504fa 0x545de8dd11126 0x3c0b880ff03b6 0x24092842d0166) (w 0x9243778dad0d52 0x17bc4c485ff135a 0x62007c003000a 0x329413e813f068e))) (q (q (w 0x1ff440681db1026 0x3c3fa88071022 0x26b412486ef0b22 0x142f789890bfe) (w 0x1ac01740058006 0x134c4be8421001f 0x30f424d826f06f6 0x191c47584e107e6)) (q (w 0x25cc10281610c96 0xc4ce85c5001a 0x28c4041400d929a 0xc002800d00ba) (w 0x8c40a740158012 0x1afc5de8d0b194a 0x76c6e8881f093a 0x3fc0b88079002a)))) (q (q (q (w 0x2cc35486ef135a 0x346d682490bfe 0x240928003085a 0x1af200ac0050b22) (w 0x26742e2897302c2 0x4c44064019817e 0x26b44c488130036 0x9242ff85ef0dde)) (q (w 0x1ff440387f50b22 0x14001801503b6 0x18b42c081d6800b 0xe42bb40159a82) (w 0x248441a811b1202 0x18b2017c1db0bfe 0x225c40f8d410072 0xc0028036806b))) (q (q (w 0x84409801c806f 0x1e40ed8037005e 0x49421680b302e2 0xecc6d686a90012) (w 0x17bc52789890bfe 0xb1a00ec003000a 0x18343a18605055e 0x17bc5278b5309be)) (q (w 0x27a010c5ff1242 0xb9201bc425089e 0x26240108a63003e 0x76c31685ef100e) (w 0xde01b84208043 0x10242cf824f0111 0x8403580371002 0x17fc4088a1d0766))))) (q (q (q (q (w 0x76c405862d06fa 0x102421280248043 0x288c0c68655076a 0x1ff4010880d04fa) (w 0x20440ed862d06fa 0x1d5c00e880b143a 0x142ff83b30492 0x35c316401d8006)) (q (w 0x18cc013887a8043 0x114c3cb402583b6 0xdf41ca842103ae 0x24840128d410c5a) (w 0xd2012c1db0bfe 0x112c40d402783b6 0x76c00a4035835a 0x21ec409801a802b))) (q (q (w 0xbc01a80151172 0x1e40ed8027004a 0x2104216817100d6 0x92437781250166) (w 0x51436d89350d96 0x5600185ef0e82 0x6e0ed80310041 0xb94157801f0591)) (q (w 0x9644e682f312b6 0x1b6c36588130036 0x18b40108211028a 0x202c3fe801b83b6) (w 0x18cc00a87f5100e 0x140018009003a 0x6d413940058002 0x21d465a8b9a8013)))) (q (q (q (w 0x2b64363401590e2 0x50409a818b0406 0x9c4102800e803b 0x5443e400f828e) (w 0xae40e48228802b 0x52200fc20d04e6 0x172010c1b5036e 0x9e2012c00300fa)) (q (w 0x274407a810b1a0a 0x4bc13e800e804f 0x211419680270042 0x5c01280050006) (w 0x86002802503fa 0x36b44c2807d0029 0x80c518818a802b 0x17ac5aa88ee804b))) (q (q (w 0x22cc51989430782 0x4cc00a805d1462 0x400280030042 0x76c01187c2802b) (w 0xbc46d287cc8043 0x840ed82e51bde 0x35ac33581450db6 0x8e1a48c4c8043)) (q (w 0x231c2c685ad0171 0x253c2128c4d0692 0x9e12487791472 0x24031805b0da9) (w 0x22017c00504e6 0x1f02018c00504a6 0x1e3c5f38a070f42 0x1bdc6828a390bd6)))))) (q (q (q (q (q (w 0x42c0104035828a 0x16c02a817f01ea 0xc1398009040a 0x35ac3358031000a) (w 0x26002819d005e 0x260048ca30009 0x864a7877b1895 0x5fc4b984150495)) (q (w 0xc087894d007a 0x1400a80090062 0x21cc0818880805f 0x76c170403790ee) (w 0x3c0a583550542 0x1b6c37b86e1065a 0xdc43a400f828a 0x1774001800f006f))) (q (q (w 0x2401881290b22 0x7f40178005002a 0x5fa017c009000a 0xe604c81230962) (w 0xc244e880631369 0xcb45a581470452 0x1201dc05d0dc2 0x3c00f40398072)) (q (w 0xc0028007002e 0x1e4468787a0800f 0x341402e868b0f4e 0xec01c80070216) (w 0xc00281450dee 0x5e4004802f002a 0x307439c4007800a 0x36b44c887290032)))) (q (q (q (w 0x324437681a90586 0x61c0c58a1b0372 0x4d4092816303f2 0x312a004c1330282) (w 0xd45d780210046 0x28e400880370a8e 0x17746d68985001a 0x5400380090266)) (q (w 0x21ea007c591000a 0x21d443888730f1a 0x1f343dc801a8033 0xcb407740218f92) (w 0x18cc68280210e7e 0x71416580288043 0x89c10a82130eaa 0x1b84169832d096a))) (q (q (w 0x51437b8021175e 0x4d411481110266 0x22b400d88b08043 0x18cc1228021104e) (w 0x36b439480190012 0xd2010c1250266 0xd842268027175e 0x6400480211472)) (q (w 0x4940998dad0e52 0x1c00a8003001e 0x3439c4009800a 0x6a4161801b1322) (w 0x7e40c3818b0dda 0x4d409280150006 0x3e00280070282 0x3451c85470021))))) (q (q (q (q (w 0x36b41ef8425130a 0xe2c1f884230842 0x4cc09a800f014a 0x540048005000e) (w 0x2602d8272800f 0x7a003c001000d 0x67401840098012 0x1cfc46b87b2801b)) (q (w 0x341402e800f8d16 0x5603b8a328023 0x5e40bd802b0019 0x43c004400d800a) (w 0x140bc817b0006 0xd4c0a14009801a 0x6dc0df81b50382 0x140048141026a))) (q (q (w 0x50409a8176801b 0x6600280090266 0x1b1a00dc0050cde 0x4d40fc818b032e) (w 0x168432a401f8282 0x341403787190e22 0x18740b085a88043 0x171445183db03c2)) (q (w 0x4d40018021191e 0x6c00280090266 0x1bc0084023800e 0x46001801b0046) (w 0x51437b866f0039 0x7601f80068037 0x13bc1b0866f0059 0x6c39f8cef1426)))) (q (q (q (w 0x2c6d687290002 0x7409981251a0a 0x1400480070006 0x13bc6df401b8022) (w 0xcb460e8245044e 0x1cfc3d687a30f4a 0x1ca401080170d16 0x5040928d051b5a)) (q (w 0x1bc00180110266 0x5e00280090036 0x1bc682800f0015 0xc008801b002e) (w 0x140048133024a 0x30a402084648023 0x225439e85570032 0x240a081cd099e))) (q (q (w 0x5e00380050022 0x3c370835511b1 0x51437b87ff001f 0x4245d7817d0002) (w 0x5040018017001a 0x5e00280110012 0x4c17987bd0d15 0x62c0df81bd0382)) (q (w 0x240a081350006 0x542ed4013800a 0x1c6403d84c50e22 0x1b2c37b8dad0e2a) (w 0x561248757028a 0x68a00cc8e3000d 0x154c2aa829d07f6 0x5f43ff801501aa)))))))) (q (q (q (w 0x240a080130212 0x7340018017000a 0x4e0088019000e 0x4d439c802d1321) (w 0x1bdc00740158282 0x545d78001028a 0x4c09981250016 0x240018011002e)) (q (w 0x7c0124001800a 0x1c6446c805c8017 0x2940c8800f80de 0x2400183a70016) (w 0x2e0028001000e 0x1c0018127001d 0x2992001c001000a 0x2c002800d014a))) (q (w 0x40038003089e 0x11c50089808007 0x70424584bb17fe 0xc2b586a7037a) (w 0x4d409981410002 0xcc00280070012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h27 h31 h51 h55 h60 h61 h78 h80 h95 h96 h97 h107 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have good : Claims4 f s2521993 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3969,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1012 82),Z1958,Z2932⟩,⟨⟨Z318,(R Z4078 u96 96),Z318,Z318⟩,Z1196,(R u34 Z2122 34),Z3335⟩,⟨(R u27 Z529 27),(R (R (R Z1442 u91 91) u96 96) u124 124),Z2339,Z3637⟩,⟨Z778,(R u51 Z1765 51),(R u51 Z2653 51),Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1064,(R (R Z2009 u111 111) u119 119),(R Z3017 u124 124)⟩,⟨⟨Z342,Z4125,Z342,Z342⟩,Z1235,Z2166,Z3451⟩,⟨Z615,(R Z1494 u95 95),(R Z2380 u78 78),Z3726⟩,⟨Z794,(R u98 Z1827 98),Z2736,Z3904⟩⟩,⟨⟨⟨Z176,Z4018,Z176,Z176⟩,(R u82 Z1107 82),Z2034,Z3222⟩,⟨⟨(R Z405 u80 80),(R Z4147 u121 121),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u18 Z1302 18),(R Z2245 u43 43),Z3525⟩,⟨Z637,Z1512,Z2453,Z3787⟩,⟨(R u82 Z903 82),Z1867,Z2778,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4056,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1161,Z2057,(R u63 (R u60 Z3271 60) 63)⟩,⟨(R u65 Z452 65),(R (R (R u27 Z1363 27) u31 31) u59 59),Z2311,Z3593⟩,⟨Z697,Z1632,(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨(R (R Z965 u91 91) u115 115),(R u34 Z1906 34),Z2872,(R Z3947 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,Z1971,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z323,Z4093,Z323,Z323⟩,Z1200,(R u34 Z2132 34),Z3359⟩,⟨Z543,Z1452,Z2344,Z3644⟩,⟨Z782,(R u107 Z1781 107),(R u60 Z2664 60),Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1072,Z2014,(R u60 Z3091 60)⟩,⟨⟨Z346,(R Z4130 u121 121),Z346,Z346⟩,Z1245,(R u107 Z2205 107),Z3465⟩,⟨Z620,(R Z1498 u125 125),(R u63 Z2392 63),Z3739⟩,⟨Z830,(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),Z3910⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4024,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),Z2042,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4158,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1319 82),(R u107 Z2256 107),Z3540⟩,⟨Z657,Z1516,Z2460,Z3805⟩,⟨(R u82 Z910 82),Z1875,Z2783,Z3932⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4061,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,(R (R Z1179 u95 95) u119 119),Z2064,Z3317⟩,⟨Z488,Z1394,(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨Z729,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3854⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R Z2881 u55 55),(R Z3953 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R Z1984 u55 55),(R u60 Z2969 60)⟩,⟨⟨Z331,Z4105,Z331,Z331⟩,Z1211,(R u98 Z2148 98),Z3392⟩,⟨(R u107 Z556 107),(R (R Z1469 u31 31) u61 61),Z2356,Z3665⟩,⟨Z786,(R u34 Z1800 34),Z2700,Z3895⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z2019,(R u60 (R Z3096 u59 59) 60)⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,Z1254,(R u123 (R u107 Z2216 107) 123),Z3491⟩,⟨Z626,Z1502,Z2435,Z3758⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z2756,(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4029,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1135,Z2046,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z437 65),Z4164,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1328 82),Z2276,Z3560⟩,⟨Z663,Z1535,(R (R Z2483 u80 80) u111 111),Z3816⟩,⟨Z917,Z1886,Z2794,(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z307,(R Z4067 u96 96),Z307,Z307⟩,Z1184,(R Z2086 u43 43),Z3321⟩,⟨(R (R Z510 u66 66) u78 78),(R u27 Z1400 27),Z2330,Z3615⟩,⟨(R Z748 u31 31),(R u98 Z1736 98),(R u51 Z2597 51),Z3861⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),Z2901,(R (R Z3958 u78 78) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3986,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1048,Z1997,Z2990⟩,⟨⟨Z335,Z4110,Z335,Z335⟩,Z1218,(R u98 Z2157 98),Z3428⟩,⟨Z590,Z1478,Z2363,Z3697⟩,⟨Z790,(R u34 Z1811 34),(R (R Z2721 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨Z141,(R Z4011 u121 121),Z141,Z141⟩,(R u18 Z1088 18),Z2026,(R Z3198 u61 61)⟩,⟨⟨(R Z401 u80 80),Z4143,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1285 u91 91) u121 121),Z2236,Z3517⟩,⟨Z631,Z1507,Z2444,Z3763⟩,⟨(R u82 (R u65 Z866 65) 82),Z1855,Z2763,Z3920⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4050 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1154 u31 31) u55 55),Z2053,(R u63 Z3267 63)⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),(R Z2300 u61 61),Z3577⟩,⟨(R Z669 u78 78),(R Z1628 u31 31),Z2488,Z3827⟩,⟨(R u27 Z934 27),Z1898,Z2804,(R Z3942 u78 78)⟩⟩,⟨⟨⟨Z314,(R Z4072 u96 96),Z314,Z314⟩,Z1189,(R u107 Z2103 107),Z3327⟩,⟨Z517,Z1406,Z2335,Z3620⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1742 98),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3873⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3971,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1021,Z1959,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z319,Z4079,Z319,Z319⟩,Z1197,(R u34 Z2125 34),Z3337⟩,⟨(R Z534 u43 43),(R (R (R Z1443 u91 91) u96 96) u124 124),Z2341,Z3639⟩,⟨Z779,(R Z1768 u43 43),(R u51 Z2654 51),Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1065,(R (R Z2010 u111 111) u119 119),(R u60 Z3085 60)⟩,⟨⟨Z343,Z4126,Z343,Z343⟩,(R u27 Z1236 27),(R u107 Z2198 107),Z3456⟩,⟨(R Z616 u80 80),(R (R Z1495 u95 95) u125 125),(R Z2381 u78 78),Z3732⟩,⟨Z795,(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨Z184,(R Z4019 u96 96),Z184,Z184⟩,(R u82 Z1109 82),Z2039,Z3223⟩,⟨⟨Z406,(R Z4148 u121 121),Z406,Z406⟩,(R u18 Z1303 18),(R u107 Z2250 107),Z3536⟩,⟨Z638,Z1513,Z2456,Z3789⟩,⟨(R u82 Z906 82),Z1868,Z2779,Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4057,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1167,Z2059,(R u63 Z3272 63)⟩,⟨Z455,(R (R (R u27 Z1364 27) u31 31) u59 59),Z2320,Z3594⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨(R (R Z967 u91 91) u115 115),(R u34 Z1910 34),Z2875,(R Z3949 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R Z1979 u55 55),Z2965⟩,⟨⟨Z328,Z4095,Z328,Z328⟩,Z1201,(R u34 Z2134 34),Z3372⟩,⟨(R u107 Z545 107),Z1453,Z2345,Z3647⟩,⟨Z783,(R u107 Z1790 107),(R u60 Z2665 60),Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4002,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1074,Z2016,(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨Z347,Z4132,Z347,Z347⟩,(R u27 Z1247 27),(R u123 (R u107 Z2206 107) 123),Z3467⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3745⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),(R (R Z2752 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨Z194,Z4025,Z194,Z194⟩,Z1129,Z2043,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4159 u121 121),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1322 82),(R u107 Z2258 107),Z3543⟩,⟨Z658,Z1521,Z2461,Z3806⟩,⟨(R u82 Z912 82),Z1877,Z2787,Z3933⟩⟩,⟨⟨⟨Z300,(R Z4062 u121 121),Z300,Z300⟩,(R (R Z1180 u95 95) u119 119),Z2070,Z3318⟩,⟨Z489,(R u27 Z1395 27),(R (R Z2326 u111 111) u125 125),Z3604⟩,⟨Z735,(R u34 Z1719 34),(R u98 (R u82 Z2583 82) 98),Z3858⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),(R Z2883 u55 55),(R Z3954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3981,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1043,Z1985,Z2971⟩,⟨⟨Z332,Z4106,Z332,Z332⟩,Z1212,(R u98 Z2151 98),Z3412⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),Z2357,Z3684⟩,⟨Z787,(R u34 Z1801 34),Z2707,(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1082 18),Z2020,Z3177⟩,⟨⟨Z376,Z4137,Z376,Z376⟩,Z1260,(R (R u107 Z2218 107) u111 111),Z3493⟩,⟨Z627,Z1503,Z2436,Z3759⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,Z2757,Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4030,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1141,Z2047,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z440 65),(R Z4166 u121 121),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1329 82),Z2280,Z3572⟩,⟨Z664,(R (R Z1552 u78 78) u96 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3817⟩,⟨(R u27 Z922 27),Z1892,Z2799,Z3939⟩⟩,⟨⟨⟨Z308,(R Z4069 u96 96),Z308,Z308⟩,Z1186,(R Z2088 u43 43),Z3323⟩,⟨(R (R Z511 u66 66) u78 78),(R u60 (R u27 Z1401 27) 60),Z2331,Z3616⟩,⟨(R Z749 u31 31),(R u98 Z1737 98),(R u51 Z2598 51),Z3864⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),(R Z3960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3987 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,(R (R Z2005 u111 111) u119 119),Z3010⟩,⟨⟨Z336,(R Z4111 u121 121),Z336,Z336⟩,Z1224,(R u98 Z2160 98),Z3432⟩,⟨(R Z612 u80 80),Z1479,Z2367,Z3703⟩,⟨Z791,(R u34 Z1812 34),(R (R Z2722 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4012 u121 121),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1089 18),Z2028,(R Z3199 u61 61)⟩,⟨⟨Z402,Z4144,Z402,Z402⟩,Z1288,(R u60 Z2239 60),Z3521⟩,⟨Z632,Z1508,Z2446,Z3764⟩,⟨(R u18 (R Z900 u2 2) 18),Z1856,Z2767,Z3921⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4051,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1155 u31 31) u55 55),Z2054,(R u63 Z3268 63)⟩,⟨(R u65 Z447 65),(R u27 Z1343 27),(R Z2302 u61 61),Z3579⟩,⟨Z692,(R Z1629 u31 31),(R u51 Z2499 51),Z3828⟩,⟨(R u51 (R u27 Z935 27) 51),(R Z1900 u97 97),Z2805,(R Z3943 u78 78)⟩⟩,⟨⟨⟨Z315,(R Z4074 u96 96),Z315,Z315⟩,Z1190,(R (R Z2115 u97 97) u121 121),Z3328⟩,⟨(R u27 Z518 27),(R u60 Z1407 60),Z2336,Z3632⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3874⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z2920,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3972,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,Z1962,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z320,Z4085,Z320,Z320⟩,Z1198,(R u34 Z2128 34),Z3339⟩,⟨Z539,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2342,Z3641⟩,⟨Z780,(R u107 Z1777 107),(R u60 (R u51 Z2655 51) 60),Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1069,Z2011,(R u60 Z3086 60)⟩,⟨⟨Z344,Z4128,Z344,Z344⟩,(R u27 Z1239 27),(R u123 (R u107 Z2199 107) 123),Z3460⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R u63 Z2385 63),Z3733⟩,⟨Z796,(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨Z185,Z4020,Z185,Z185⟩,(R u82 Z1113 82),Z2040,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4151,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1306 18),(R u107 Z2253 107),Z3538⟩,⟨Z643,Z1514,Z2458,Z3801⟩,⟨(R u82 Z907 82),Z1872,Z2781,Z3930⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4058,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1176 u95 95),Z2060,(R u63 Z3273 63)⟩,⟨Z478,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨Z725,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨Z970,(R u34 Z1911 34),Z2878,(R Z3951 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3977,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,(R Z1982 u55 55),(R u60 Z2966 60)⟩,⟨⟨Z329,(R Z4097 u121 121),Z329,Z329⟩,Z1202,(R u34 Z2135 34),Z3384⟩,⟨(R u107 Z547 107),Z1455,Z2349,Z3651⟩,⟨Z784,(R (R Z1795 u97 97) u115 115),Z2692,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1075,Z2017,(R u60 (R Z3093 u59 59) 60)⟩,⟨⟨Z348,Z4133,Z348,Z348⟩,(R u27 Z1248 27),(R u123 (R u107 Z2210 107) 123),Z3488⟩,⟨Z622,Z1500,(R u63 Z2398 63),Z3747⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z2753,Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4026,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1130,Z2044,(R Z3228 u125 125)⟩,⟨⟨(R u1 Z423 1),Z4161,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),Z2262,Z3546⟩,⟨Z659,Z1525,Z2472,Z3810⟩,⟨(R u82 Z914 82),Z1880,Z2788,Z3935⟩⟩,⟨⟨⟨Z302,Z4064,Z302,Z302⟩,(R (R Z1181 u95 95) u119 119),Z2074,Z3319⟩,⟨Z495,(R u60 (R u27 Z1398 27) 60),(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨(R Z745 u31 31),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3859⟩,⟨(R u18 Z983 18),(R u34 Z1918 34),(R Z2884 u55 55),(R Z3956 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3982,Z88,Z88⟩,Z1044,Z1988,Z2972⟩,⟨⟨Z333,Z4107,Z333,Z333⟩,Z1214,(R u98 Z2152 98),Z3417⟩,⟨Z575,(R (R Z1471 u31 31) u61 61),Z2358,Z3686⟩,⟨Z788,(R u34 Z1802 34),Z2710,Z3897⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),Z2021,Z3194⟩,⟨⟨Z386,(R Z4138 u121 121),Z386,Z386⟩,Z1267,Z2223,Z3495⟩,⟨Z628,Z1504,Z2437,Z3760⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2761,(R Z3918 u78 78)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4031 u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1151 u31 31) u55 55),Z2051,(R u63 (R u60 Z3265 60) 63)⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),(R Z2297 u61 61),Z3574⟩,⟨(R Z665 u78 78),Z1617,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3823⟩,⟨(R u51 Z924 51),Z1893,Z2800,(R Z3940 u78 78)⟩⟩,⟨⟨⟨Z309,(R Z4070 u96 96),Z309,Z309⟩,Z1187,(R u107 Z2091 107),Z3324⟩,⟨Z512,(R u60 (R u27 Z1403 27) 60),Z2332,Z3617⟩,⟨(R Z750 u31 31),(R u98 Z1739 98),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3866⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3988 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R Z2006 u111 111),(R (R Z3013 u121 121) u124 124)⟩,⟨⟨Z340,Z4113,Z340,Z340⟩,Z1227,(R u98 Z2161 98),Z3439⟩,⟨(R Z613 u80 80),Z1481,Z2369,Z3704⟩,⟨Z792,(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨Z172,Z4015,Z172,Z172⟩,(R u18 Z1094 18),Z2029,(R Z3200 u61 61)⟩,⟨⟨(R Z403 u80 80),Z4145,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u18 Z1293 18),(R u60 Z2240 60),Z3522⟩,⟨Z633,Z1509,Z2448,Z3784⟩,⟨(R u82 Z901 82),Z1862,Z2768,Z3922⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4053,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1156,Z2055,(R u63 (R u60 Z3269 60) 63)⟩,⟨(R u65 Z449 65),(R u27 Z1344 27),Z2307,Z3589⟩,⟨Z694,(R Z1630 u31 31),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3829⟩,⟨(R u51 (R u27 Z937 27) 51),(R Z1901 u97 97),Z2859,(R Z3945 u78 78)⟩⟩,⟨⟨⟨Z316,(R Z4075 u96 96),Z316,Z316⟩,Z1191,Z2117,Z3331⟩,⟨(R u27 Z520 27),(R u60 Z1412 60),Z2337,Z3633⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1746,Z2647,Z3875⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),Z2921,(R Z3966 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3973,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,Z1965,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z322,Z4088,Z322,Z322⟩,Z1199,(R u34 Z2131 34),Z3341⟩,⟨(R u107 Z542 107),Z1447,Z2343,Z3642⟩,⟨Z781,Z1779,(R u60 (R u51 Z2656 51) 60),Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1070,Z2013,(R u60 Z3087 60)⟩,⟨⟨Z345,Z4129,Z345,Z345⟩,Z1242,(R u123 (R u107 Z2204 107) 123),Z3463⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),(R u63 Z2390 63),Z3735⟩,⟨Z797,(R u98 Z1836 98),(R Z2749 u119 119),Z3909⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4022,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1115 82),Z2041,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),(R u107 Z2254 107),Z3539⟩,⟨Z656,Z1515,Z2459,Z3803⟩,⟨(R u82 Z909 82),Z1874,Z2782,Z3931⟩⟩,⟨⟨⟨Z277,Z4060,Z277,Z277⟩,(R (R Z1177 u95 95) u119 119),Z2063,(R u63 Z3274 63)⟩,⟨(R Z483 u2 2),(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2324 u111 111),Z3596⟩,⟨Z726,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨(R u18 Z971 18),(R u34 Z1912 34),(R Z2880 u55 55),(R Z3952 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3978 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1038,(R Z1983 u55 55),(R u60 Z2968 60)⟩,⟨⟨Z330,Z4104,Z330,Z330⟩,Z1205,(R u98 Z2145 98),Z3385⟩,⟨(R u107 Z551 107),Z1464,Z2354,Z3661⟩,⟨Z785,Z1799,(R (R Z2697 u115 115) u124 124),Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),Z2018,(R u60 (R Z3094 u59 59) 60)⟩,⟨⟨Z349,Z4134,Z349,Z349⟩,(R u27 Z1251 27),(R u123 (R u107 Z2212 107) 123),Z3489⟩,⟨Z624,Z1501,(R u63 Z2402 63),Z3756⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),Z2755,Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4027,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1132,Z2045,(R Z3229 u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4162 u121 121),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),Z2267,Z3559⟩,⟨Z660,Z1533,(R (R Z2482 u111 111) u128 128),Z3813⟩,⟨(R u82 (R Z916 u66 66) 82),Z1881,Z2793,Z3936⟩⟩,⟨⟨⟨Z305,(R Z4065 u96 96),Z305,Z305⟩,Z1182,Z2083,Z3320⟩,⟨(R (R Z506 u66 66) u78 78),(R u27 Z1399 27),Z2329,Z3614⟩,⟨(R Z747 u31 31),(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3860⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z2898,(R Z3957 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3985,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1046,Z1991,(R u60 Z2978 60)⟩,⟨⟨Z334,Z4109,Z334,Z334⟩,Z1215,(R u98 Z2154 98),Z3427⟩,⟨Z588,(R (R Z1473 u31 31) u61 61),Z2361,Z3690⟩,⟨Z789,(R u34 Z1810 34),Z2719,Z3898⟩⟩,⟨⟨⟨Z139,Z4010,Z139,Z139⟩,(R u18 Z1087 18),Z2025,Z3197⟩,⟨⟨(R Z400 u80 80),Z4140,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1283 u91 91) u121 121),(R u60 Z2235 60),Z3496⟩,⟨Z630,Z1506,Z2439,Z3762⟩,⟨(R u82 (R u65 Z864 65) 82),Z1854,Z2762,Z3919⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4033,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1153 u31 31) u55 55),Z2052,(R u63 Z3266 63)⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),(R Z2299 u61 61),Z3575⟩,⟨(R Z666 u78 78),Z1620,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3826⟩,⟨(R u51 (R u27 Z926 27) 51),Z1894,Z2802,(R Z3941 u78 78)⟩⟩,⟨⟨⟨Z310,(R Z4071 u96 96),Z310,Z310⟩,Z1188,(R u107 Z2094 107),Z3325⟩,⟨Z513,(R u60 (R u27 Z1404 27) 60),Z2333,Z3619⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1740 98),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3868⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3993,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1063,(R (R Z2008 u111 111) u119 119),(R (R Z3015 u121 121) u124 124)⟩,⟨⟨Z341,Z4124,Z341,Z341⟩,(R Z1229 u96 96),(R u98 Z2163 98),Z3445⟩,⟨(R Z614 u80 80),Z1490,(R Z2377 u78 78),Z3706⟩,⟨Z793,(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),(R Z3903 u96 96)⟩⟩,⟨⟨⟨Z174,Z4016,Z174,Z174⟩,(R u82 Z1103 82),Z2031,(R Z3201 u61 61)⟩,⟨⟨(R Z404 u80 80),Z4146,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u18 Z1299 18),(R u60 Z2242 60),Z3524⟩,⟨Z634,Z1510,Z2450,Z3786⟩,⟨(R u82 Z902 82),Z1866,Z2776,Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4055,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1158,Z2056,(R u63 (R u60 Z3270 60) 63)⟩,⟨(R u65 Z450 65),(R u27 Z1355 27),Z2309,Z3591⟩,⟨Z695,(R Z1631 u31 31),Z2541,Z3830⟩,⟨Z949,(R Z1903 u97 97),Z2871,(R (R Z3946 u78 78) u96 96)⟩⟩,⟨⟨⟨Z317,(R (R Z4076 u96 96) u121 121),Z317,Z317⟩,Z1192,(R u34 Z2119 34),Z3333⟩,⟨(R u27 Z524 27),(R u60 Z1413 60),Z2338,Z3635⟩,⟨(R (R Z776 u95 95) u111 111),(R u51 Z1752 51),(R u60 (R u51 Z2652 51) 60),Z3876⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),Z2922,Z3967⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
