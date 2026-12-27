import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879686315) (lf 4353854988144777773078) (lf 778303)) (node (lf 114910844559503) (lf 65424767508503) (lf 1843297) (lf 105563317338136)) (node (lf 972865490711134356) (lf 106115557105825) (lf 1925227) (lf 15369420854)) (node (lf 123705863938193) (lf 15906513101) (lf 1099011914909499570) (lf 16643981390))) (node (node (lf 9597689991) (lf 11812552846) (lf 53332287234073) (lf 3293443)) (node (lf 5570256915) (lf 66524816023605) (lf 1013431976714764496) (lf 102265050841116)) (node (lf 102265051635858) (lf 1646787) (lf 1126029664986939562) (lf 126456320278586)) (node (lf 1384611) (lf 1712209) (lf 7986896999) (lf 15704342618))) (node (node (lf 900812294652502150) (lf 132503030833297) (lf 4501428942933745877066) (lf 3318163)) (node (lf 117108525703317) (lf 138001260044443) (lf 1876195) (lf 12482723875)) (node (lf 8117414155484147122316) (lf 109964519030918) (lf 7449960527) (lf 133053792796736)) (node (lf 127005875314855) (lf 132506252353681) (lf 16712007896) (lf 16108003440))) (node (node (lf 112711552966797) (lf 133603213631667) (lf 123709890863261) (lf 9664315408)) (node (lf 100615582834835) (lf 106115557138589) (lf 127008761233574) (lf 16107044899)) (node (lf 6509830173) (lf 15638012041) (lf 1990771) (lf 16107044931)) (node (lf 58827831877675) (lf 6241820693) (lf 138004951548090) (lf 16107143280)))) (node (node (node (lf 1597575) (lf 12685025453) (lf 53332287348821) (lf 8658067577)) (node (lf 114910844690577) (lf 4353710854812276670486) (lf 4722803383716721328160) (lf 10201284632)) (node (lf 1269787) (lf 106115489988768) (lf 4501501009324950700074) (lf 133053121708086)) (node (lf 123708011454617) (lf 8707854109071898132620) (lf 68727329415253) (lf 827478))) (node (node (lf 10134610055) (lf 62126769446929) (lf 136903762026649) (lf 3260709)) (node (lf 14161191059) (lf 4501284810151336230954) (lf 1013430876934635680) (lf 10469687324)) (node (lf 3394471143134332141588) (lf 1745097) (lf 68727060930637) (lf 136351925076026)) (node (lf 1482921) (lf 53331750412361) (lf 7986798647) (lf 1015898))) (node (node (lf 9597722763) (lf 132504104607889) (lf 1810525) (lf 3285391)) (node (lf 954862087519248530) (lf 1126003273486385306) (lf 1892455) (lf 1597603)) (node (lf 1812127759) (lf 5973286983) (lf 62129856946225) (lf 1597518)) (node (lf 127005875298439) (lf 1080987069898621072) (lf 8389615723) (lf 1876092))) (node (node (lf 1140973575) (lf 8929043885775664726162) (lf 1826911) (lf 15369109520)) (node (lf 100065692762246) (lf 864795044384964764) (lf 136905372803303) (lf 16644333688)) (node (lf 4362346513) (lf 58829979623499) (lf 4501537042520553046066) (lf 16644595832)) (node (lf 12550774955) (lf 14832836821) (lf 4722929499900524331068) (lf 12550774955)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 66526963769431) (lf 8658034801)) (node (lf 7674638256168252850316) (lf 12282380438) (lf 123710025212065) (lf 126454038577176)) (node (lf 3959644179) (lf 614467) (lf 130307900334251) (lf 12482797626)) (node (lf 352291) (lf 61028331806735) (lf 136905641074869) (lf 16107044950))) (node (node (lf 13355901063) (lf 12953460905) (lf 136903761928345) (lf 3309875)) (node (lf 12013756563) (lf 103916399648939) (lf 106994141352965631956762658) (lf 126454307012636)) (node (lf 103914386137229) (lf 1876181) (lf 132507057627309) (lf 12885606464)) (node (lf 1876149) (lf 62127843434513) (lf 4722911483303528562776) (lf 131956428636256))) (node (node (lf 11476787339) (lf 92487031319405306755432466) (lf 53332555816989) (lf 83572547584016)) (node (lf 3691192343) (lf 68723839311931) (lf 4353927053985891008550) (lf 737315)) (node (lf 423372451980984342) (lf 14564270279) (lf 132507057856689) (lf 1597530)) (node (lf 11879653543) (lf 50033618214931) (lf 8255332443) (lf 136354877866086))) (node (node (lf 9731956875) (lf 12148170901) (lf 794719) (lf 133050571571216)) (node (lf 3246879176145877778452) (lf 4228341815) (lf 136904835915945) (lf 105565330604086)) (node (lf 53330676293661) (lf 112163810721930) (lf 138005152948403) (lf 737358)) (node (lf 129205167038635) (lf 16443416725) (lf 1056831) (lf 129205167038635)))) (node (node (node (lf 1543626759) (lf 11879637135) (lf 66526426882073) (lf 8657969217)) (node (lf 1812111379) (lf 35737953558569) (lf 123709890961617) (lf 136349643374616)) (node (lf 6107389979) (lf 1663171) (lf 138004481728683) (lf 12482986042)) (node (lf 1400995) (lf 4058707078566841499718) (lf 8121147507) (lf 15033172058))) (node (node (lf 110511187435657) (lf 16174817457) (lf 51133398278171) (lf 3293509)) (node (lf 86321931657363) (lf 138001394393259) (lf 8929278099347788546210) (lf 136349911810076)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 7584211051) (lf 15369502784)) (node (lf 12282306727) (lf 132505178579089) (lf 136905641238745) (lf 15435874405))) (node (node (lf 13624500363) (lf 102816485367955) (lf 68725987057749) (lf 102264245534736)) (node (lf 5838659603) (lf 106115557187757) (lf 127558852821190) (lf 15435874339)) (node (lf 1318945) (lf 15638077641) (lf 132506990739632) (lf 15435874371)) (node (lf 15637815465) (lf 116562394103954) (lf 8255135803) (lf 136355146301546))) (node (node (lf 97316511015053) (lf 16443154581) (lf 6376054863) (lf 10200834072)) (node (lf 119307280507017) (lf 4722659250934311747632) (lf 136904835670185) (lf 12214517814)) (node (lf 88521223381137) (lf 14027432139) (lf 133605898215603) (lf 15435874382)) (node (lf 129205167022219) (lf 65426915254295) (lf 974959) (lf 129205167022219))))) (node (node (node (node (lf 1138823) (lf 12684992683) (lf 4353854988144777674774) (lf 4722915986902753198142)) (node (lf 114908697043081) (lf 65424633258007) (lf 53332555800609) (lf 13087473688)) (node (lf 972861642219094152) (lf 106115489988768) (lf 61030211084363) (lf 126456051843126)) (node (lf 123708011454621) (lf 14027432077) (lf 1126033512673722546) (lf 1015886))) (node (node (lf 10134560903) (lf 11812520078) (lf 66526963769369) (lf 3326211)) (node (lf 10134659219) (lf 66524816023593) (lf 1013431976714764448) (lf 105563585773596)) (node (lf 102265051635850) (lf 1679555) (lf 1126029114627145898) (lf 128655343566906)) (node (lf 1417379) (lf 53331750412365) (lf 7986896983) (lf 16107044954))) (node (node (lf 1812062219) (lf 106114751733905) (lf 4501428942933745877018) (lf 3309923)) (node (lf 117110136316053) (lf 846779546229620890) (lf 1908965) (lf 12483584058)) (node (lf 8117414157133615890572) (lf 126457193447558) (lf 7449927759) (lf 136352327729216)) (node (lf 12282290311) (lf 1008921229187940496) (lf 136905574121688) (lf 16242221170))) (node (node (lf 774704907479523466) (lf 133602945163411) (lf 123160135106716) (lf 9664380944)) (node (lf 100615582834823) (lf 106115557073053) (lf 1908841) (lf 16107462768)) (node (lf 2214797329) (lf 8560262142083443769480) (lf 65428794531891) (lf 16107724912)) (node (lf 58827831861259) (lf 14564368595) (lf 4722929499901061333084) (lf 136355683172466)))) (node (node (node (lf 1204363) (lf 11879686285) (lf 66526426882133) (lf 8658067569)) (node (lf 6493974569610265067656) (lf 100617327796375) (lf 4722803383716452892704) (lf 123155503644696)) (node (lf 3959660571) (lf 12953452704) (lf 4501501009324950503466) (lf 136351656640566)) (node (lf 123708011454609) (lf 44535523139655) (lf 136905641320661) (lf 1876054))) (node (node (lf 11208351879) (lf 12953460909) (lf 136904298930377) (lf 3309863)) (node (lf 10403111059) (lf 4501284810151336230938) (lf 1859683) (lf 10469720092)) (node (lf 86322065875085) (lf 1876169) (lf 132507057873101) (lf 12483264570)) (node (lf 1876137) (lf 62127843434569) (lf 7986667575) (lf 15369764960))) (node (node (lf 10403029131) (lf 8855301943827363070096) (lf 53332555817045) (lf 3252619)) (node (lf 1237015) (lf 1126002723126591642) (lf 4353927054535982596166) (lf 1335374)) (node (lf 4228079639) (lf 5973352521) (lf 62129722695761) (lf 704579)) (node (lf 8486322021408760414342) (lf 1728595) (lf 8389615707) (lf 128658296356966))) (node (node (lf 5301739535) (lf 8929061900174174208146) (lf 6510338139) (lf 126453501706256)) (node (lf 1253401) (lf 4362592315) (lf 132506789404873) (lf 1015843)) (node (lf 6509830161) (lf 58829979639883) (lf 4501537042520552914994) (lf 1015875)) (node (lf 11611234443) (lf 16443449557) (lf 1056891) (lf 11611234443)))) (node (node (node (lf 1597587) (lf 8707709976289488486540) (lf 53332287348761) (lf 8658034785)) (node (lf 7674638256168252850312) (lf 12282282134) (lf 123710025179345) (lf 128653061865496)) (node (lf 6107127827) (lf 680003) (lf 138004616011947) (lf 13087752250)) (node (lf 417827) (lf 43435743043599) (lf 1117027414004498612) (lf 16241279062))) (node (node (lf 13356032135) (lf 11879653521) (lf 1117015867454554312) (lf 3350935)) (node (lf 14161240211) (lf 103916399648923) (lf 133606435250403) (lf 128653330300956)) (node (lf 121506572181645) (lf 1026937276964864194) (lf 1080994218402152620) (lf 12885639232)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 4722911483303528562744) (lf 133055940280416))) (node (node (lf 13624270987) (lf 102816619602099) (lf 68725718605909) (lf 85771570872336)) (node (lf 5838675991) (lf 68723570860061) (lf 128108608643239) (lf 1335386)) (node (lf 423372451980984334) (lf 15638012103) (lf 132507057660081) (lf 15033172035)) (node (lf 11342766217) (lf 102157552558725185994768402) (lf 8255332411) (lf 15436054630))) (node (node (lf 9731956871) (lf 16443154611) (lf 6376087639) (lf 136349106503696)) (node (lf 3246879176145877778440) (lf 516155) (lf 136905372803273) (lf 12214362166)) (node (lf 35736342700049) (lf 128656485138570) (lf 134706483716275) (lf 15033172046)) (node (lf 12550758539) (lf 9003002018649834406036) (lf 1007735) (lf 12550758539)))) (node (node (node (lf 2617368583) (lf 11476983951) (lf 66526963769429) (lf 8657838145)) (node (lf 1812127763) (lf 35737953558553) (lf 123709890961569) (lf 10201563160)) (node (lf 102814874558611) (lf 1728707) (lf 1126029664987136202) (lf 123157785346106)) (node (lf 1466531) (lf 4058707078566841499662) (lf 8121147495) (lf 827482))) (node (node (lf 110512261177481) (lf 16174686353) (lf 51133398212635) (lf 3342661)) (node (lf 99516339626131) (lf 102816351084699) (lf 827491) (lf 10469998620)) (node (lf 8117288054694580748428) (lf 47834057990151) (lf 7584211047) (lf 126456722931776)) (node (lf 11342766215) (lf 132506252353737) (lf 136905574121688) (lf 15436914790))) (node (node (lf 86321394720907) (lf 133603213615283) (lf 68725987057741) (lf 105562780467216)) (node (lf 3691175943) (lf 106115557187741) (lf 127558852821158) (lf 15436374118)) (node (lf 2214830105) (lf 14027399305) (lf 132506990543024) (lf 15436636262)) (node (lf 15637749897) (lf 133055068520594) (lf 16846315755) (lf 15704490090))) (node (node (lf 114908697059465) (lf 1098981675319574676) (lf 778327) (lf 10939990040)) (node (lf 119307280490633) (lf 4722659250934311747616) (lf 8855486620552901755048) (lf 12214550582)) (node (lf 106113677893785) (lf 14832738507) (lf 1126034063570518226) (lf 15704342606)) (node (lf 8633913990596238000266) (lf 47834326425623) (lf 974911) (lf 8633913990596238000266))))) (node (node (node (node (lf 1204359) (lf 11611234445) (lf 4353854987594686316566) (lf 2056415)) (node (lf 114910844559501) (lf 4353710855362368126998) (lf 4722803383716721393744) (lf 10201186328)) (node (lf 972865490711134344) (lf 12953551024) (lf 61030076604459) (lf 128655075131446)) (node (lf 106113677861009) (lf 15906611405) (lf 2007157) (lf 737366))) (node (node (lf 11208302727) (lf 11409866894) (lf 136904298930389) (lf 3178789)) (node (lf 10403094675) (lf 66524816023577) (lf 1013431976714698912) (lf 13087506460)) (node (lf 102264984453258) (lf 1745091) (lf 1941613) (lf 131953878499386)) (node (lf 1482915) (lf 62127843434573) (lf 7986896951) (lf 16241279066))) (node (node (lf 2885804043) (lf 132504104607913) (lf 4501428942933745811482) (lf 3342691)) (node (lf 117110136348821) (lf 1126003273486450858) (lf 1941733) (lf 12885426211)) (node (lf 2214813719) (lf 1646665) (lf 1974385) (lf 12885917760)) (node (lf 15503646887) (lf 1080978823225868432) (lf 2056315) (lf 16644874360))) (node (node (lf 918828891648401546) (lf 133603213598867) (lf 123160135041180) (lf 9664413712)) (node (lf 819738705199775878) (lf 864795044787683500) (lf 66528037642343) (lf 16241680498)) (node (lf 4362346521) (lf 1663051) (lf 63228563054643) (lf 16241942642)) (node (lf 10994520700901422022666) (lf 14832804051) (lf 4722929499901061333052) (lf 16241361010)))) (node (node (node (lf 1335435) (lf 15906250925) (lf 48934106603545) (lf 8658067553)) (node (lf 7674566190327676371080) (lf 100617260679318) (lf 123710025212121) (lf 10201374744)) (node (lf 6107144219) (lf 1597507) (lf 4501501008774590709802) (lf 12214829110)) (node (lf 1008894837687255184) (lf 61028331806795) (lf 136905641320629) (lf 15435874390))) (node (node (lf 13355835527) (lf 11879686289) (lf 123709622395033) (lf 3244331)) (node (lf 12013723795) (lf 4501284810151336165402) (lf 63229100089443) (lf 123155772080156)) (node (lf 103914386186389) (lf 1745101) (lf 132507057873069) (lf 13087801408)) (node (lf 1482925) (lf 62128917192783) (lf 2039929) (lf 126458870415456))) (node (node (lf 11476770955) (lf 1466419) (lf 53332555817037) (lf 3187075)) (node (lf 1677910035) (lf 1548349) (lf 4353927054535982596134) (lf 704547)) (node (lf 6375563287) (lf 5436416009) (lf 62129722499121) (lf 1597526)) (node (lf 3825541159) (lf 50033618231379) (lf 8389615675) (lf 131956831289446))) (node (node (lf 5301723147) (lf 3825639475) (lf 6510338135) (lf 128652524994576)) (node (lf 31338296188951) (lf 4362592311) (lf 132506789404841) (lf 1335420)) (node (lf 6510092321) (lf 50033081278475) (lf 4501537041969656250418) (lf 1597564)) (node (lf 15772000427) (lf 14564368533) (lf 1056887) (lf 15772000427)))) (node (node (node (lf 873787397950750854) (lf 11879669927) (lf 66526426882121) (lf 8658034753)) (node (lf 7674638256168252833928) (lf 100617260679318) (lf 123710025179297) (lf 131951596797976)) (node (lf 3959644171) (lf 811075) (lf 130307900137643) (lf 12482887738)) (node (lf 811043) (lf 61028197556239) (lf 1103514964915290292) (lf 16643981398))) (node (node (lf 84122371432583) (lf 16174686377) (lf 1008925627771322520) (lf 3178821)) (node (lf 14161436819) (lf 138001394393267) (lf 8634112179769926238370) (lf 131951865233436)) (node (lf 121508719730837) (lf 1630279) (lf 1067481769849749676) (lf 123158187999296)) (node (lf 1368103) (lf 132506252353741) (lf 4722911483303528431672) (lf 136354475212896))) (node (node (lf 11476885643) (lf 100617462112403) (lf 68725718605901) (lf 10939924496)) (node (lf 47832447000599) (lf 68723839311901) (lf 128108608413863) (lf 15033720928)) (node (lf 423372451980951566) (lf 13490512009) (lf 132506789224625) (lf 15033983072)) (node (lf 15637749927) (lf 102158438002440724053245970) (lf 8255266907) (lf 131957099724906))) (node (node (lf 79174434898054) (lf 12685058197) (lf 6376087631) (lf 9664692240)) (node (lf 119307280507029) (lf 516151) (lf 136905372803241) (lf 13087719478)) (node (lf 53330676293657) (lf 5436448843) (lf 134706483585203) (lf 827470)) (node (lf 15772115115) (lf 65426915254355) (lf 1007727) (lf 15772115115)))) (node (node (node (lf 4764852231) (lf 96768433111182) (lf 53332287332377) (lf 3162371)) (node (lf 5570224147) (lf 66524816023607) (lf 123709890896033) (lf 10940022812)) (node (lf 102814874558603) (lf 1859779) (lf 1126029664987136170) (lf 12483076154)) (node (lf 1859747) (lf 4058707078566841466894) (lf 8121147479) (lf 1876058))) (node (node (lf 110512261243017) (lf 106114751766673) (lf 67626072694859) (lf 3277139)) (node (lf 117110136283283) (lf 138001260109995) (lf 860261) (lf 12214255651)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 7584211023) (lf 128655746220096)) (node (lf 15503532199) (lf 123709085524113) (lf 16712106216) (lf 15705350250))) (node (node (lf 95118293082253) (lf 133602810945683) (lf 68725987057693) (lf 9664225296)) (node (lf 5838659591) (lf 103916399665309) (lf 1044962122311188646) (lf 15704342563)) (node (lf 2214830097) (lf 15638143177) (lf 132506722107568) (lf 15704342595)) (node (lf 1044931881915957384) (lf 1744981) (lf 16846315707) (lf 133057014022256))) (node (node (lf 97317584773263) (lf 1499191) (lf 778319) (lf 100065759117336)) (node (lf 720660063086346376) (lf 4722659250934311682080) (lf 9150634525732254580904) (lf 123157516910646)) (node (lf 123705863938201) (lf 15906480331) (lf 1126034063570518194) (lf 16107044942)) (node (lf 3288703019) (lf 65426781003799) (lf 909407) (lf 3288703019))))) (node (node (node (node (lf 1335431) (lf 15906218155) (lf 1777753) (lf 2048222)) (node (lf 114910844559497) (lf 4353710855362368028694) (lf 4722803383716721393696) (lf 10201251864)) (node (lf 972865490711117960) (lf 12953551008) (lf 4501501009324950700106) (lf 131953610063926)) (node (lf 123705863905425) (lf 15906480269) (lf 68727597867123) (lf 15033172054))) (node (node (lf 13355786375) (lf 1450033) (lf 123709622493337) (lf 3227941)) (node (lf 12013707411) (lf 1531963) (lf 1013431976446263456) (lf 10469621788)) (node (lf 1286173) (lf 1679561) (lf 68727060930667) (lf 133053390143546)) (node (lf 1417385) (lf 44535523155985) (lf 7986798679) (lf 16643981402))) (node (node (lf 5033287691) (lf 132503030800529) (lf 4501428942383386017818) (lf 3211625)) (node (lf 954862087250813074) (lf 1126003273486450842) (lf 2007269) (lf 12886237248)) (node (lf 2214813711) (lf 5436416071) (lf 62129856946257) (lf 639043)) (node (lf 15503515783) (lf 1080987069898653840) (lf 8389615731) (lf 1015909))) (node (node (lf 1171471) (lf 6863008549520194945170) (lf 121510263619740) (lf 123154966773776)) (node (lf 83573018345606) (lf 851282596235411612) (lf 108807456308923179341512744) (lf 16643981347)) (node (lf 6509830169) (lf 50033081294923) (lf 4501537042520553046098) (lf 16643981379)) (node (lf 10994736873683535806474) (lf 16443416787) (lf 4722929499901061201980) (lf 16644014200)))) (node (node (node (lf 1597579) (lf 12684992653) (lf 53332287348809) (lf 8658067521)) (node (lf 7674638247921714299016) (lf 12282380454) (lf 123710025212113) (lf 15369175064)) (node (lf 50031738724379) (lf 581699) (lf 138004616012003) (lf 105565599039546)) (node (lf 319523) (lf 44535523139599) (lf 134706483601589) (lf 15704342614))) (node (node (lf 11208417415) (lf 16174686381) (lf 136904298930329) (lf 3309867)) (node (lf 14161207443) (lf 4501284809600976371738) (lf 106993846205060452603936802) (lf 15369207836)) (node (lf 121506572230797) (lf 1876173) (lf 130307900154029) (lf 12885540928)) (node (lf 1876141) (lf 53331750412305) (lf 66528440393785) (lf 128657893703776))) (node (node (lf 10403045515) (lf 63225878470707) (lf 68725987057755) (lf 3219847)) (node (lf 1677910023) (lf 35738222026781) (lf 4353927054535982366758) (lf 1335382)) (node (lf 423355958903881742) (lf 14027399367) (lf 132507057856721) (lf 737347)) (node (lf 7046897705) (lf 63228026216531) (lf 8255332459) (lf 133056342933606))) (node (node (lf 5301723143) (lf 12685058227) (lf 6510338127) (lf 131951059927056)) (node (lf 48932092846103) (lf 532543) (lf 136904835915977) (lf 102266795671606)) (node (lf 53328528777241) (lf 128656552321218) (lf 138005152948451) (lf 704590)) (node (lf 102815948431499) (lf 16443482325) (lf 1056879) (lf 102815948431499)))) (node (node (node (lf 1006706695) (lf 11879669903) (lf 48934106505241) (lf 8657969249)) (node (lf 1204243) (lf 35737953558581) (lf 123710025113761) (lf 133051108442136)) (node (lf 6107127819) (lf 1630403) (lf 138004481728715) (lf 12482953274)) (node (lf 1368227) (lf 61028197523471) (lf 1117027413064843444) (lf 1015894))) (node (node (lf 92919001391241) (lf 12953460881) (lf 51133398278219) (lf 3195205)) (node (lf 1220629) (lf 103916399583387) (lf 8929260084949279064226) (lf 133051376877596)) (node (lf 121508719730829) (lf 47834058006599) (lf 1080994217999302828) (lf 12885729344)) (node (lf 10847144904496058220550) (lf 123709085556881) (lf 4722911483302723125304) (lf 15033401440))) (node (node (lf 13624369291) (lf 133602945179827) (lf 68725718605853) (lf 100065222246416)) (node (lf 3691175955) (lf 106115557187765) (lf 127008828350631) (lf 1876131)) (node (lf 423372451578298382) (lf 14564335817) (lf 132506990739664) (lf 1876163)) (node (lf 11879653513) (lf 102158438020455122562727954) (lf 8255266875) (lf 133056611369066))) (node (node (lf 1187857) (lf 16443220149) (lf 778331) (lf 85772107743256)) (node (lf 119307817394327) (lf 1581121) (lf 132506789159081) (lf 12214452278)) (node (lf 53330676293649) (lf 6241787981) (lf 138005018599603) (lf 1876046)) (node (lf 15771984011) (lf 48934106587159) (lf 1007679) (lf 15771984011)))) (node (node (node (lf 4764917767) (lf 11812552870) (lf 66526963769417) (lf 3187075)) (node (lf 3422773267) (lf 66524279136281) (lf 123709622460577) (lf 100066027552796)) (node (lf 85772310036618) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 15369453626)) (node (lf 10773348927599370633250) (lf 4058707078016750108686) (lf 8121147447) (lf 15435874394))) (node (node (lf 900812294115631238) (lf 132504104607917) (lf 50033349713947) (lf 3342675)) (node (lf 99516339658901) (lf 138001260109979) (lf 893029) (lf 12215148598)) (node (lf 8117414157133615939724) (lf 127007083520135) (lf 7449960551) (lf 131954281152576)) (node (lf 100616656707719) (lf 132505178546321) (lf 16712106200) (lf 16107044965))) (node (node (lf 112710479126669) (lf 102816619585683) (lf 123709890928797) (lf 13087408144)) (node (lf 5838921751) (lf 103916399599773) (lf 127558852591782) (lf 15704809578)) (node (lf 4362346525) (lf 14564270217) (lf 1085497268139327664) (lf 15705071722)) (node (lf 1400875) (lf 5973385299) (lf 16846250171) (lf 136355548954736))) (node (node (lf 114909770817679) (lf 31339772796951) (lf 1835231) (lf 102264782405656)) (node (lf 7969714099905612644488) (lf 4722659250934043246624) (lf 9150666052578913616040) (lf 12214640694)) (node (lf 106113677893777) (lf 14832771277) (lf 1126034063570387122) (lf 16241279054)) (node (lf 7315234859) (lf 4353854988144777773126) (lf 909375) (lf 7315234859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe623f4c53d0731 0x1fae1d6853d08de 0x1fb629d853d0ef1 0x132a3f7c3570665) (w 0x4640a847f18b36 0x1fd608482c68fe7 0x13623fbc1190e35 0x11c424547f98966)) (q (w 0x1c823fec16d0ff7 0x5523ffc79f0232 0x14ec301480185de 0xc6418e851a9007) (w 0x201e0ea84fe900b 0x122a404c59f0b65 0x7d4112417782ee 0x20360e182929017))) (q (q (w 0x384148480f81c6 0x204e06582909023 0x1bc240ac4e30b61 0x175c38c481785ea) (w 0x16743c648198baa 0x14fc3e6481b8b36 0x169c3ca481d8a72 0x54a40fc81b0fa2)) (q (w 0x208e0b688218232 0x20962ce85ab0e15 0x20943ca859f0df1 0x11c423b8798904f) (w 0x5b40b486669053 0x66c13280149057 0xd4c26a84fc905b 0xbe616882f8905f)))) (q (q (q (w 0x1482418c0250081 0x14b4419c22100a6 0x1fd241ac1ed045e 0x3440aa47f5859a) (w 0x20e617a8167106f 0x20ee0bd817d0e69 0xbf241ec1c509b5 0x8e4185483f85de)) (q (w 0x1d3436780149083 0x211617582fc9087 0x131c3e2842f0b85 0x91418548478986) (w 0x212e1dd84a69093 0x1caa426c471029d 0x1eda427c7190b96 0x1b4c00a48518c1e))) (q (q (w 0x46c08e86d38ea2 0x1db400a48538e32 0x1b1c00a48558dda 0x1d5400a46c78e5a) (w 0x1b0c00a46d58daa 0x82417346c38e26 0xc2242bc3070616 0x71410f4859841a)) (q (w 0x11d423c878490b7 0x48c005812090bb 0x217423d876e8243 0x1b5e36b80148247) (w 0x21763cb859d0fcd 0x217e3c0859f0ded 0x218639885ab0de1 0x218e37a86bf0029))))) (q (q (q (q (w 0x1e52432c1eb0441 0x219e39886f9053a 0xa52434c5ab0e19 0x1044385486b838a) (w 0x6ca436c6fd0df2 0x16743da486f83aa 0x8c40d948718f0e 0x1c0435f887385ae)) (q (w 0x21ca35fc2090dde 0x82438b878b0d9e 0x21d611581b290e7 0x179a43bc7c90dda) (w 0x8c443b48798b8e 0x1e2c36781b290ef 0x21ee31a831e8d9f 0x1bb63e486ed0365))) (q (q (w 0x21f638b859d0e51 0x1cba43fc42f104d 0x220e39f88818a7a 0x21d2442c04f0449) (w 0x80416248758462 0x21ba443c2d9060a 0x16fc2e084c70b1a 0x131c2be486f832e)) (q (w 0xb1c02a82c49113 0x22360fa821e9117 0x223e2ef81f50a41 0x22463a185990e81) (w 0x224e378859f0e85 0x225637e859f0f69 0x225e39885a30e81 0x147244cc2390609)))) (q (q (q (w 0x18243a1489b8966 0x13a43f0489d8c1e 0xf3c221489f8fa6 0x1e44274878c9143) (w 0x183430487b49147 0x6f427684de914b 0x9dc0ec81b2914f 0x22a610485bf0b82)) (q (w 0x1a52455c23f0611 0xa3a456c69b0c16 0x22a4457c1970336 0xc2c2d6842f108e) (w 0xa3a423c189060e 0x17643d048a984de 0x21d240cc8190e46 0x21d645781c51152))) (q (q (w 0x22be3e2859d0f15 0x892458c1c509bd 0xb3c35d48b3838a 0x171c30142cf85a2) (w 0x1acc16a87da916b 0xc5c18e84e0916f 0x7cc44282c89173 0x100c39848858c0a)) (q (w 0x1dbc2a1878c9177 0x1d243658014917b 0x22fe25687ae8d97 0x1e62460c2710191) (w 0x15ea461c6ad021a 0x882462c4c1098e 0x14c42ab48c783e6 0x232e0ea855c9193)))))) (q (q (q (q (q (w 0x156c2ac835909f9 0x14fc29d87d4919b 0x9cc2b8826a919f 0x6e4118822291a3) (w 0x169c2d0879291a7 0x1c8408586b091ab 0xb5c12982c491af 0x130c26385bc91b3)) (q (w 0x38412f829091b7 0xd5c1ae855c91bb 0x15c29084b891bf 0x115c3cc48e1801e) (w 0x1482471c6ad0f6e 0x14da472c2030422 0x16d2473c4c50702 0xb5417d48e98b0e))) (q (q (w 0x23b612782aa91d7 0x16d2477c5270a11 0x149c2f148f18846 0x23d612682c491e7) (w 0xa2247bc4c50a69 0x193430e48f9849e 0x67c00086250c9b 0x23ee27185b28c4b)) (q (w 0x21e21afc35f007d 0x187400048fd85a6 0x12b4284461d8c3e 0x23c614f88f08c3f) (w 0x179247fc5270bd1 0xa7c14349018b0a 0x8840ef82ac9207 0x241e10081fa920b)))) (q (q (q (w 0xbf2484c86705f5 0x934142490b844e 0x243e11382fe921b 0x244614d829d0d31) (w 0x6a412282e70609 0xa7c2da4913834e 0x1e9c14f8688922b 0x67426084b6922f)) (q (w 0x246622e85e2896f 0x246e02a80570a45 0x148a48ec5250bc9 0xbfa48fc05100a6) (w 0x7d41104921853a 0x249606882849247 0x93c1424927853e 0x80c10482209253))) (q (q (w 0x24b616682fc9257 0xa42497c5870f05 0xa7c3a14931849a 0x24d623b87329267) (w 0x92a49bc2d30d45 0x76427e4939835a 0xcca49dc5570ab6 0x161c2b3493d8856)) (q (w 0x250629285e2927f 0x17024a1c24f0ad5 0x7dc112494583b2 0x25262558506928f) (w 0x2166473821110b1 0x524a5c5df0a35 0x18d233dc6830cf6 0x18d618f80010c9a))))) (q (q (q (q (w 0xcca0d0c1a10029 0x98414a464d8776 0x129c1bf84a2929b 0x254613082ca929f) (w 0x254e1858209060d 0x25563c2810f0d51 0xcca25ac4c10969 0x1d1201dc1ab0076)) (q (w 0xd024abc60d0c36 0xcb4232495986a2 0xecc245446388c6 0x256e130829088cb) (w 0x23c24aec3ef0af5 0x34c0a848f18b3e 0x9842c1495f88f6 0x95414849618bba))) (q (q (w 0xbcc16882aa92c7 0x62c1db84a492cb 0x25a62cc860292cf 0x18d24b5c5d91141) (w 0x137a4b6c36706da 0x15ea4b7c359069e 0x42c4af49718966 0x23ae30788ea92e7)) (q (w 0x195a4bac61505f5 0x5d40b986fd0782 0x14d61c2853492ef 0x14e44bcc5270a0d) (w 0x13a42ae497b8b92 0x25fe179815092fb 0xfe424349818232 0x5ec18349838bda)))) (q (q (q (w 0x261e08c8444930b 0xf361e883cd0c69 0x262621684270665 0x193249ec4251279) (w 0x434222464d876a 0x26362ea836b1317 0x15742ab820d0a69 0x14361b5850c931f)) (q (w 0x6f400a81eb0365 0x9dc1624991838e 0x1ac0a9499384e6 0x265e0858150932b) (w 0x1774303499985e6 0x19440ae86769337 0x2440108040933b 0x113c222499f812a))) (q (q (w 0x9842be49a18b96 0x160c13985969347 0x1ac0aa49a58af6 0x26a60358800934f) (w 0x5424d5c0df0805 0x136a4d6c2f501be 0x122a4d7c1c109da 0x113c24349b18752)) (q (w 0x26d6121830a9367 0x122a4dbc4e30995 0x62407349b9875e 0x26f619c84029377) (w 0xa424dfc45d090d 0x6fc14949c18156 0x271616d89849387 0x180a31dc63b063d))))))) (q (q (q (q (q (q (w 0xcc26d49c78b9a 0x272e2b9828e9393 0x1fc24e6c5db0c0d 0xbd449249cf89ca) (w 0x27461d08488924b 0x180a4e9c44f0909 0x12ac26549d58b96 0x276619c839893af)) (q (w 0x276e169810f0555 0x24524eec11912c9 0x62418349158832 0x26de4db85c093bf) (w 0x110a4f0c2d10551 0xce41ff49e38232 0x279e235844093cb 0xc2a4f4c4770c05))) (q (q (w 0x2bc14849eb8492 0x27be1b2852293db 0x27c627080310529 0x136a4f9c4f10b81) (w 0xd024fac4f10382 0x27de26c84db0066 0x13824fcc1590915 0xab2403c4d9100e)) (q (w 0x13a42dd49fb8232 0x279e22789e693fb 0x2324ffc0d102a1 0x75427d4a01806a) (w 0xa42502c5c11407 0x95c2bf4a0781c6 0x18e418f4a098b1a 0x27a62e589e88c73)))) (q (q (q (w 0x16c23f8c3390fe1 0x282e272859b0c22 0xe6a506c3b90ab5 0x12541834a0f80d6) (w 0x284e22784889423 0x132a4c3c5d9130d 0x13943f84a158672 0x1fc606083f289cb)) (q (w 0x147428d805906e1 0x12941f484a6942f 0x286e27485569433 0xbfa50ec60b0c05) (w 0xbc1474a1f8536 0xc7425b4a218522 0x20c60e98830896f 0x12d2460c0a71181))) (q (q (w 0x66c13544b5833a 0xf6618d83d884d7 0x12e22cac4c70b29 0xc5c1a144b9833a) (w 0xd0618b83408687 0x7ea134c19b04d1 0xc641b841fb8332 0xf6e18d83da86e3)) (q (w 0x20ba0e5c1970395 0x131c2c9482f8986 0x99e0cd82668b27 0xdba2cbc4c70b2d) (w 0xc641b9436f8632 0x13ee26184fa86e7 0x14da27fc4c309fd 0x13142994537898a))))) (q (q (q (q (w 0x13f626184fc8a67 0x241a468c19b11a1 0xc5c4ac49078332 0x226e2ed889a92b3) (w 0x139a0f3c19103cd 0x186c3fe44bd897a 0x9460c9825089cf 0xf4a1ebc31307ad)) (q (w 0xc4c1ea43d38626 0x7960c881e487ab 0x12c20dbc18f036d 0x65425744b1832a) (w 0x1ff62388838895f 0x260241cc61311e1 0x38c4e148f188ee 0x268623589a09387))) (q (q (w 0x119217cc2eb05f1 0x11b44c144658c2e 0x208e23888229307 0x23824c8c1991321) (w 0xbc414448e1833a 0x249e17a892685e3 0x100a511c2f50509 0xc444b64a2588da)) (q (w 0x25ce179897292db 0x2592513c61b090d 0x11f44ca49658b9a 0x28a623589b2932b) (w 0x5421e6c3130799 0x11ac2214a2b88e2 0x26ae2d589aa945b 0x180a517c60f1169)))) (q (q (q (w 0x24d445d4a318b56 0x24d60b188f09177 0x2310c6210001 0x189c0cf40018c46) (w 0x67e314819e8c47 0xc7e3278637063d 0x67a311c64b0c45 0x1904310419f8c92)) (q (w 0x189e32086388c43 0x52000c6330001 0x69400a4197832e 0x6760ce8014834b) (w 0x520ccc1990029 0x68c00a419b8336 0x18a636d80148347 0x52319c6e50029))) (q (q (w 0x1a7400a46378dc6 0x190637480148c73 0x52324c6df0029 0x1c0d940158caa) (w 0x3600681b2800f 0x6ca008c0110365 0xc5425841b38d92 0x12be18a84ae8963)) (q (w 0x12ba258c4bb0961 0x1d5c36b44af8976 0x12d618e84b48c97 0x20ba25cc4c10971) (w 0xc740ce464f83aa 0x6ce3ab81b2833b 0x18ca314c75b0c51 0x1d8c31b46338eca)))))) (q (q (q (q (q (w 0x18e635286388c6f 0x1922320c7690c81 0x197c00a46498ebe 0xbe630782f8802b) (w 0x208a32ac47b1359 0x11dc4c3469d85e6 0x1b5e02a88e08d93 0x265236dc15b12e5)) (q (w 0x183451446df82d6 0x1b9623d89aa8dc7 0x189a374c47312d5 0xf6220ac4150816) (w 0xdac4ec4627816a 0x14fc30148238a7e 0x238621285be905f 0x25ae00680070335))) (q (q (w 0x156a4b9c5d50c05 0xb444224987870a 0x26b608c82aa9357 0x18c24ecc36b088d) (w 0xa7c48646318c42 0x28ce0868654921b 0x160a4aec3e512b9 0x288a1f3c57d07ce)) (q (w 0xdac4bd4a3581be 0x25ce2a08972946f 0x155c2ae820d11ed 0x28ee06989989473) (w 0x27f2026c04d0275 0x162c2df4a3d8b16 0x290622b898c947f 0x283a521c0af07b1)))) (q (q (q (w 0x7241494a0f8762 0x291e0008644948b 0xedc524c1810949 0x5740a84a4b88c2) (w 0x243e487855a949b 0x15fa527c0010c7d 0xa942da4a518796 0x2956086895e94a7)) (q (w 0xa3a52bc16512bd 0x13a44c74a5989a6 0x13a4485855c94b7 0x297e06f815494bb) (w 0x181a530c4251479 0x5744ca4a63891e 0x299e2e888a094cb 0x2852534c4ab0acd))) (q (q (w 0x14942ad4a6b895a 0x43c2214a6d8bd2 0x29c629f8a1494df 0x1002539c24d0ad5) (w 0x29de20c8a7581a6 0x179a53cc2db060d 0x161c2e8845705aa 0x29f6103853694f7)) (q (w 0x14f43014a7f8a46 0x2a0e01581969503 0x23a2542c24d1025 0xcdc4b648e98b32) (w 0x2a262c28566950f 0x2792523ca47095d 0x161c50549e5879e 0x2a362e786029517))))) (q (q (q (q (w 0x257a547c0e301fd 0x149c2f24a9182c6 0x2a560ec830a9527 0xe6254bc10d029d) (w 0x23f254cc54106d6 0xb444ba48fd88ae 0x16142df4a9b854a 0x8fc16c8308953b)) (q (w 0x2a862aa830a953f 0x7e00f80d9150d 0x552551c3cf0acd 0x14b42ac4aa581a6) (w 0x2aa627485c0954f 0x2aae08684570885 0x1102556c4910c0d 0x2940634aaf8ba2))) (q (q (w 0x155a558c143027e 0x161c2cc852b102a 0x11041c58484902b 0x73c25e438b87fe) (w 0xe2e1e7838a839f 0x136225ec1c10525 0x9cc1634ab389d6 0x2ade1e58442956b)) (q (w 0x2ae61a9834f0aad 0x2aee2ed84b31349 0xcec2018019073d 0x2afe259851a957b) (w 0x191c2d881cf0b69 0x13c04641cf863e 0x191e0b682fa863f 0x181a560c58711e5)))) (q (q (q (w 0xdc0ee4ac38b8a 0x13841a984da958b 0x2b261d6848a958f 0x285a565c2770b2d) (w 0x285e2598abf06f6 0xb24566c26f04d1 0x4741644acf8596 0x1292569c1f915a3)) (q (w 0x177c3034ad58c9a 0x252c0f8853695af 0x13ac51c494b8a46 0x60c2334ad9864e) (w 0x2b76257856695b7 0xa3a56fc0cb02a9 0x28c0644ae184c2 0xe6a064c105020e))) (q (q (w 0x11742444ae386d6 0x148c1c28a7c95cb 0x274452e4a7d8a36 0x188c31681e693a3) (w 0x188e1d6848883cf 0x139a316c4f30665 0xd444fb44e7880e 0x10a41994a5d89b2)) (q (w 0xdfc3f74ae78862 0x13cc2e047ef87d2 0x2bae295855695d3 0xb1416480b104d1) (w 0x2bbe2c885be95db 0x2bc616e8253058d 0x1652579c2770b29 0x157257ac4fb0352)))))))) (q (q (q (q (q (q (q (w 0xc44ac4af78742 0x27962d089e495f3 0x16fa575c64d15d5 0xb444e84afb8b1a) (w 0x2bfe23f860695fb 0x2912580c0cb1455 0x9841634b0381c6 0x163412d857e960b)) (q (w 0x15ec313857c960f 0x2c2616c83048c4f 0x16f2585c52b0665 0xf3c1ff4b0d8b0a) (w 0x20be2e7882e961f 0xb1a588c0ad058d 0x21e2589c27304ee 0x151c2f148798b0e))) (q (q (w 0x189a2a3c587090a 0x37c4784b158b72 0x2c66012803e962f 0x2c6e2cb8277060d) (w 0x8fc2ad82110611 0x2c7e13282ca963b 0xfca590c24d0ad9 0x13c42de4b238b26)) (q (w 0x2c9e1e78400964b 0xb1a594c81f0c05 0x34c5934b2b905a 0x4344ca4b2d8b46) (w 0x2abe1e78aae965f 0x2cc619983850aad 0x1362178c24f05e1 0xfbc5794b3389d2)))) (q (q (q (w 0x165259ac5bf060e 0x2ce62de8b3787d6 0x16f24fcc9f90615 0x17c42f24b3b84ee) (w 0x17c443c4b3d8bee 0x2a7654e85e6967f 0x65a5a0c4b3100d 0x1c325a1c02f015e)) (q (w 0x150437b4b45889e 0x113c5134b478e0a 0x2d2e0f982c89693 0x1c2a513c45d144d) (w 0x7d41654b4d854a 0x2d4624586fc969f 0x8825a9c4b30a45 0x113c37d4b5583be))) (q (q (w 0x2d6611482fc96af 0x88247fc5c911fd 0x45c3104b5b9216 0x117c1994b5d8226) (w 0x57c17e4b5f88c2 0xb2413782ca96c3 0x44006886296c7 0x161c4a04b658e02)) (q (w 0x1bd449e870b0aae 0xc9c2fa85ef0e02 0x150c38187f90e12 0x14f4383870d06a2) (w 0xd741ab85410e0a 0x12141d786569283 0x17bc20388df0476 0x1c1c4a086fd0bfa))))) (q (q (q (q (w 0x5d44dc49418a7a 0x8e411d86f10cae 0x10ac33e86fd11be 0x101c38086f515ce) (w 0x1c1c19385fd0bde 0x11640e749b98a7a 0x150c2fc85ef08b6 0x294c33e41cf8a7a)) (q (w 0x1bc40e786fd085a 0x101c37f86f30472 0x25041a285f90bde 0x1c344dc870b0b0e) (w 0x1fe4384853d0e0e 0x150c38185410e0a 0x1c1c2ae835d06a2 0x73e1ab835d0a7a))) (q (q (w 0x1bda4a0c2dd0591 0x17bc4d941cf839e 0x1c5b249b38bfa 0x195c4f586f09373) (w 0x2d960ac816b02da 0x29d433e49b39366 0x1be41e788151312 0x1bd438589b30dfa)) (q (w 0x17e42f784070e02 0x1c0a40acb470bfa 0x1bdc575854309d2 0x1c0437a8425127a) (w 0x113c5b284869367 0x101c40a89b30dfa 0x1c245a385fd0bde 0x1bda40ac70d0df6)))) (q (q (q (w 0x15ea4d9c7030a86 0x226a53ac3eb07c6 0xccc295855b042a 0x26cc25984e114ea) (w 0x1c0437a88150bb6 0xc2a40acb47039e 0x14f437b49b3846e 0x205640a8b658e0e)) (q (w 0x1b7a5b3c0730445 0x274a5b4c5ff0232 0x1bec1d085fd0bde 0x1bbc5b486fa93a7) (w 0xed432b86fd111e 0x20541dc838106f2 0x1c325b4c53d0e0e 0x124c37e89d393a6))) (q (q (w 0x2dae3038815080e 0xc2c0ac849f16a1 0xe842fe85ef080e 0x1364287855896a3) (w 0x1be4227838a96db 0x1c0437a89890dfa 0x17e42fa85ef080e 0x8e45a8438b8bfa)) (q (w 0x2a6a5a8c53d0e0e 0x1c2c5a886f112ee 0x19f429e87070bfe 0x2db411d83c292ef) (w 0xe2c4bb84e9084a 0x1c3437787090df6 0x20545b585df0bb6 0x14f438385430e06)))))) (q (q (q (q (q (w 0x1c040e78b690666 0x8ec110438b8dea 0x25de0fa82c8902b 0x1bda54dc1770de1) (w 0x12cc53a438b8716 0x2da647886ee96a3 0x2d1a5b5c22f0441 0xf8c1ec438b8716)) (q (w 0x2dbe4d5870c96db 0x17e42038b0f0df1 0x1c241c583350bfa 0x8925b8c6fb0bb6) (w 0x87a5b9c223120e 0x2bac49e4b7583f6 0x2a6c32b4b77884a 0x15641d083b90472))) (q (q (w 0x17bc203852b1436 0x13a45bb86fd0bfa 0x14f438385430e06 0x1c0437b85410e0a) (w 0x8ec1114a9b8dea 0x8925bdc3c316f3 0xcc5bd8a1b0a22 0x2a6c1a089f7005a)) (q (w 0x1c0437a84e916ee 0x1504382838b039e 0x14f438385430e06 0xebc0bb4a9b8dee) (w 0x8e411d86f10cae 0x17bc203855d02ef 0x1bdc29e87070bfa 0x2df61d084e696f7)))) (q (q (q (w 0x1bc42fe85ef13f1 0x8ec1d0840716fa 0x12040e78b7b0786 0x27e637b853d0e0e) (w 0x181a5bdc1bd09b5 0x25625bec55b0a26 0x13541118b7f805a 0x17bc20389f902ee)) (q (w 0x150c381838b0bfa 0x27e637b853d0e0e 0x14f4383852b0ab5 0x17bc0bb85410e0a) (w 0x274c29e87070bfa 0x5de20386f713f2 0x7d40b48b6f0ddd 0x8ec11286f10cae))) (q (q (w 0xb401982270472 0x181c24983410ab6 0x1c141c581cf0bde 0x1c1c0bb86fd0a82) (w 0x1c124e9c6f70a7a 0x27e637b854116e2 0x88c11c8a530de1 0x1c2401680330b0e)) (q (w 0x1c345a883410cfa 0x274c29583331312 0x1c2c0bb86fd13f2 0x1c1438187071536) (w 0x1bdc2a085430a7a 0x17bc2fc81cf0716 0x5de20387010dea 0xdc20e7c3e31485))))) (q (q (q (q (w 0xe2e291851d06fa 0xc1a4dcc7011371 0x99416349d385c2 0x290e08d813c93f3) (w 0x294e17182e11371 0x50a521c0bb1485 0x72a052c13f014a 0x12cc53f4a9b83aa)) (q (w 0x16342be4a7f957e 0x6f410f4b6f84b6 0xb6416b89b896e3 0xb2405882c49703) (w 0x2c9e2d18b269707 0x4ec09e820f00c9 0x1c144e68708970b 0x2e261b58444970f))) (q (q (w 0x2e2e086847702a5 0x2bd62e08af50b7d 0x2e3605680290335 0x2e3e0d3822f1199) (w 0xf0a5c8cb210529 0x9bc1744b9386f2 0x66a5cbc209172b 0x9cc1334b99815a)) (q (w 0x2b3a5cdc5830af6 0x8a44d54b9d83e6 0x2e860e28292973f 0x89241cc5871071) (w 0x15625d1c199032e 0xb2c38a4ba5840e 0xbfa5d3c24d049e 0x24042df4ba990ce)))) (q (q (q (w 0x2eb646d87c49757 0x189618a84bb0c49 0x13325d7c23f1611 0x84429b4bb1895a) (w 0xac01684e09767 0x2ede46f8332976b 0x240a5dcc4e909b5 0x237c585490381aa)) (q (w 0x2eee25685689617 0x148a5dec4f30aad 0x271a1bec51d06fa 0x29d431349c78c16) (w 0x1e0c3718770977f 0x185c5644bc18ee6 0x37c2d584009787 0x1cd40b5865a978b))) (q (q (w 0x1c5408586a6978f 0x1c9408586b49793 0x2f36296851c9797 0x2f3e37d85ab0f09) (w 0x2f1a5dfcbbf0b7d 0x18643f0482b9056 0x14745d982c8978f 0x17344f04bb386fa)) (q (w 0x1c6c423872893c3 0x2f4633f86ef0e1e 0x7960f286210c5d 0x18be33882370e81) (w 0x1f0c00680070c65 0x8c4115800697a7 0x8c4115896a97ab 0x2f6610181fa97af))))))) (q (q (q (q (q (q (w 0x1c3614bdb843e 0x1b4a5eec71f001a 0x11125efc00d000e 0x23f25f0c6010bee) (w 0xdac5f04be38b0e 0x6640cb821e97cb 0x2f9e0d9800d000e 0x88410f804f1505)) (q (w 0x2fa61e78a2c9507 0x2fae17a82f30ddd 0x9a25eec01117b9 0x9a616482c30bba) (w 0x2f9a5f6cb831505 0x2fb41644be78022 0x205a5f7c1e917db 0xf3c2b5481785de))) (q (q (w 0x2fce1d88ae297e3 0x1c00680110d8d 0x8bc5414bf58e72 0x18042ff8bf297ef) (w 0x2fe61e7873097e7 0x23da59fc45d167d 0x2fee2ac855d0702 0x1cca5fec2b10af9)) (q (w 0xce42684bff86d6 0xb2c10182c689a3 0x300e1d784889803 0x1382602cac70681) (w 0xce43984c078966 0x12cc26d4c098e76 0x2fa62fb8be89817 0x2dca1f2c3e507b1)))) (q (q (q (w 0xb22606c22503da 0x1df2607c1e91256 0x1aea608c3af0766 0x2fa2609c44f08a2) (w 0x18042324c1588a2 0x110a60bc6590e4a 0x157260cc6010bee 0x177c1c54c1b8c9a)) (q (w 0x27e62ee89f8983b 0x304c355845d0f51 0x24be497877e9827 0x307e33a85870ce1) (w 0x119a610c5870f49 0x1bda611c4a3129e 0xb5c1834c258672 0xdb41b383cc984f))) (q (q (w 0xc1c35f830a86cf 0x30a611881b28d7f 0x284a615c2f510c5 0x7d460e4a138766) (w 0x30b60fa8522983b 0x142a528c58514a1 0xca4233450b86d6 0x304c4714c2f864e)) (q (w 0x304e17a86fc91c7 0x1bea618c2f50e0d 0x149c59e4c3388ae 0x1774059857e967b) (w 0xa9c35f49f993f2 0x128a35fc2f5102e 0x88a61ac449080e 0x2d9a61bcbb5038e))))) (q (q (q (q (w 0x1cc10e4c398376 0x136a61dc2330376 0x30f62ef85dd0972 0x30fe1db83bd0665) (w 0x3106014802f0445 0xa4c1478c439732 0x147c2ed84b6988b 0x7b45e64c478a42)) (q (w 0x16fc1ae8a029893 0xca45024c4b8b7a 0x2816625859507d6 0xf1e1e383270791) (w 0xa3a1e4c32d0785 0x1541634c4d842a 0x181413982771326 0x88c02881fa989f))) (q (q (w 0x314e2b984b698a3 0x2b6262ac03901fd 0x315e19483210c9a 0x2b8a62cc4e90ab1) (w 0x17645374ae388ea 0x316e32684a094df 0x15b262ec3cf14dd 0x186c50f4c5f879e)) (q (w 0x31861df8332943f 0x181425183ef1845 0x12044148b4898c7 0x31961ae84fe9693) (w 0xd461ae83510ff1 0x88a633c4f109b5 0xf62634c4db03b2 0x99a635c341000a)))) (q (q (q (w 0x13bc2e04c6d8526 0x14ac275833298df 0x182c2938baa98e3 0x1edc30987e698e7) (w 0x214439a48a5914a 0x5d450f485192ae 0x1ca420c867e82eb 0x1c2c20c867c92af)) (q (w 0x31d61ac84fe943f 0x31de20884190d15 0x31dc34c84130f69 0x1e1c211868698ef) (w 0x31ee118830a98f3 0xf125f0c36517c1 0x1e5263ec329065a 0xa3a63ccc7718f2))) (q (q (w 0x70c0734c7f84e6 0x1a4a641c0af1903 0x1eca642c7af0826 0x2f9a643c6970826) (w 0x322e2ad8c898422 0x9aa646c051043d 0x323e149828f015a 0x20ca648c35b007d)) (q (w 0x3234111483383ee 0xc9c4c4884a991b 0x16f41f58b0a9097 0x2efa585c5c117f6) (w 0xad41474c938bb6 0x7541114c95991e 0x13d45fd4c9783b2 0x27fe0ad89fe9933)))))) (q (q (q (q (q (w 0x2f9a512c3391449 0x326e26084b5037a 0xb1c16481f31731 0x1be41768730993b) (w 0x8f412189b8993f 0x328e1c085209943 0xaaa011c023007d 0x41a652c2d30216)) (q (w 0x161413d4ca7817e 0xaac2f380b7049a 0x2de2e682d30252 0x13f41ae8361020d) (w 0xd8618e84b88253 0x2faa25cc31b1685 0x131429a4b438d7e 0x280e2618a028a6b))) (q (q (w 0x2d4255fc5db157d 0x5ec4e94b518bb6 0x32ae0c289b49953 0x26aa569c5df15a5) (w 0x177458f49ab8c1e 0x290e16e8a42963f 0x2dba4b5c01112d5 0x182443c4b6f8bba)) (q (w 0x23fe30588fe90f3 0x2c9a5e2c47b1789 0x7b45b54cad88e6 0x1b5e26086d6995f) (w 0x208a4c6c4751319 0x11dc555482388ea 0x276e2e589da9557 0x2082520c4751481)))) (q (q (q (w 0x11d44f2482188ee 0x2c3e2d18b0e93cb 0x297a52ac15b14a9 0x11bc5e14a5f88f6) (w 0x18960ca86249787 0x31c2311c6170c45 0x23144d24c71898a 0x299e2398a66934b)) (q (w 0x2b02474c60911d1 0x18645cf4ac18b9e 0x252e2ef894a973f 0x79253fc5db14fd) (w 0x236c62541e58322 0x5c60b88a269897 0x326248ac5ab1229 0x18244b44a27834e))) (q (q (w 0x326630585e292d3 0x29ea55ec4791579 0x11f45074a7b8c12 0x29de23d8a76941f) (w 0x179a50bc5db142d 0x11cc2234cb18c1e 0x110623984409967 0x2cb265ac46b0911)) (q (w 0xbac4f0447788ee 0x11ee23d8aa493c3 0x2872552c54115c5 0x11e41ff4ae38a72) (w 0x32de309848a965b 0x151a0bac2ed02e9 0x11f430145478bfa 0x32ee30486029973))))) (q (q (q (q (w 0x2eaa487c615121d 0xbac57e4bab8c16 0x2bf6235848685d7 0x146c28e805906e1) (w 0x25ae0d9896a80b3 0x2082555c5cb1555 0x11cc587482185e6 0x297e17a8a5e961f)) (q (w 0x27e2311c46f0c45 0x184456049f984ca 0x2e3e0d78b8e9583 0x22625cec00b1739) (w 0x171c4b44cbd84de 0x14362a0850c92d3 0x283a4b9c47512e5 0x167453b4a0f8a7a))) (q (q (w 0x32fe3068ae494ef 0x20ba660c5c915c5 0x11cc557482f8b42 0x151e2f78546955f) (w 0x2742175c61b05d5 0x168c54649d18c36 0x330e4368cb6951b 0x15f25eec71f17b9)) (q (w 0x32c2662c3e70b2e 0x14ec4e74cc785aa 0x2f665ec821c939f 0x1fe425989c90681) (w 0xcc26a8a9a9393 0x156c2618c8889ab 0x17c44df4c898aba 0xebc33a4cc98c02)))) (q (q (q (w 0xebc3534ccb8f06 0x81c0fd4ccd8ca6 0xb9a667c21f191a 0xa42668c3051152) (w 0xc9c47b4cd381ce 0x335e1bc837099ab 0x336630085fb0805 0x2f9c182826f0521)) (q (w 0xcbc262805899b7 0xc1266fc4c119bb 0x13142ac4ce19256 0xce43e94ce38986) (w 0x216c5c74ce58f06 0xa4a673c2110406 0x273447b4ce98052 0x13f2675c381092e))) (q (q (w 0x7146254cd599aa 0x33be059858299db 0x2a0a678c8230f51 0x14641b04cf380aa) (w 0x136c56384fe99eb 0x2e365c6828e99ef 0x26f630085fb1379 0x16f267cc95d0c4d)) (q (w 0xec43b94cfb89d2 0xf3c6594cfd8cce 0x33fe5cc828e9967 0xd82680c255051d) (w 0x95c1474d0384ae 0x14741be85369a0b 0x2e8e0088ba29a0f 0x8c40d98bd5001a))))))))) (q (q (q (q (q (q (q (q (w 0x443144d098456 0x8c41158bd5001a 0x3400886409a17 0x1382686c7c5000e) (w 0x161c3cb4c05980a 0xe1c51c4d0f8f26 0x125c3034d118aae 0x3456055811e9a27)) (q (w 0xb2c0ea85df17f5 0xac41474d17843e 0xa3a68cc1b9043e 0xb6416b80110372) (w 0x346e11c8ce3060a 0xb8c14781b917b9 0x2b444c82f305c2 0x347e0f6821e9a3b))) (q (q (w 0x34760568d1b1a39 0x1a841798cc90e55 0x56438d84131a3a 0x2b468d867f0e2e) (w 0x334268ec2f301c2 0x156c10f8ccf03da 0xce438a4cd18472 0x33440e2872119b2)) (q (w 0x336617987170196 0x234c5ee82771131 0x193403a83f319c2 0x338c179849d093e) (w 0x322224ec18b0472 0x255c44c85bf04ee 0x334466c81b9080e 0x1c5c68e8183093a)))) (q (q (q (w 0x310417980e11a36 0x2b400580130472 0x1bea24ec0a3015e 0x195c37b806b152e) (w 0x32c17a86010316 0x1c2a668c49d02b2 0x345c0fa8a271986 0xe8444c8b091702)) (q (w 0x2b405582390c02 0x334437e8beb02b2 0x330e17a849d0d3e 0x1c3427a886d1991) (w 0x157437e88991702 0xbd434f8cd11986 0x12745f581590472 0x334616d88989987))) (q (q (w 0x127624e8beb1986 0x18042f88ae50e35 0x26ec17986a102b2 0xb8c644872b0742) (w 0xbcc0d681a705b2 0x127444c82391882 0x31044dd4cc39082 0x26ee420849d0472)) (q (w 0x336611c8c4101cd 0x1ca468bc4111991 0x336407b87170b7e 0x1a8439589bb0e36) (w 0x6e45ee827705c2 0x56417986c3191a 0x127444c82391882 0x2f9a4ddccc31082))))) (q (q (q (q (w 0x330c4dd82d71a32 0x26ee11c8ce31132 0x1ac426810d0df5 0x1bdc32b86fd0d3e) (w 0x3940c2818902f6 0x32c620849d1376 0x21040ac82f50472 0x17c460186f681cb)) (q (w 0x5ec34f845d0c02 0x195c0c486fd0e1a 0xbd44208159030a 0x1bec0868be4893b) (w 0x30cc17a86f70e0a 0xb6c4ddc70d0d3e 0x8e45f5821f03ea 0x300e0dd889905ea))) (q (q (w 0x226250fca1f0df1 0xbd45f58c031702 0x30ce6688bea9807 0x2fac66882f51375) (w 0x9a465e82c29377 0x330e5f5800b009e 0x15745c181d51701 0xbd4038807f1856)) (q (w 0x87c2ef8c031082 0x2fac4dd81f50442 0x33ac2ae4c2b8472 0x20cc41a8b8103aa) (w 0xbd40278cc3173a 0x8e4110821f0bbe 0x7d46198c2b031a 0x12744208beb1376)))) (q (q (q (w 0x7d41108c2b00ea 0x8e45f58c031376 0xb6416b8be6893b 0x6e45c0c8991377) (w 0x8e4671821f1807 0x6e41464c2b893a 0x30ac44c82b11376 0x1274072823919c6)) (q (w 0x8e46718cda9857 0x30ce24e81b901ca 0x17c40758ae517a1 0x16b417982f70c02) (w 0x2c4684ae58742 0x127c03a86070b7e 0xa44572818d092e 0x322439586a100fe))) (q (q (w 0x6b46708ce705c6 0x8e417988991866 0x394420815905ea 0x12740e181b91856) (w 0x396072849d0526 0x17042de83eb15e5 0x2b9612284f5060a 0x1562615c10d17d1)) (q (w 0x115c43c4c338a22 0x232e24b88ca9913 0x12d2661c5dd0589 0x9845708cc50382) (w 0x336e64a860699b3 0x26f2673c4950c0d 0x115c53349bd8832 0x1f22675c10d14cf)))))) (q (q (q (q (q (w 0x34663e287c30b0e 0x190442a858717a5 0x3464003800d0022 0x3476002811e9a37) (w 0x1c00680110339 0x71467b4d218982 0x3496129896a9a47 0x34693c011032d)) (q (w 0x8ac5844d298366 0x34b6256856c9a57 0x34be3f085870fb9 0x1e9a698ca410fa9) (w 0x1aca699c6b908ae 0x6e44dd4d359776 0xc1269bc305043e 0xb5c46c8d39842a))) (q (q (w 0xc141588d369a77 0x1c1269bc1ab0462 0x17dc5dd4d3d85ea 0xbd434f4d3f8bf6) (w 0x17c45ab84889a83 0xecc35f81590c02 0x5fc0728c310cae 0x205c6a081831826)) (q (w 0x2d5e17a8beb0d7e 0x115c6a0c2f50df5 0x161c3854d4396ae 0xc126a2c2f50e12) (w 0x15c08f4d478462 0x262a6a4cb830592 0x2d5c6a086010bee 0x1bda4c5c3651a86)))) (q (q (q (w 0x228437c4d4b85ea 0x17dc17a810d0e12 0x17746a18b570c02 0x34f26a6cbeb1a82) (w 0x353e2928527111e 0x2fac35f8ce70b7d 0x17dc2f885e30b0a 0x3946188d4f1a86)) (q (w 0x205c5f5898b1a9a 0x354617a870299cf 0x34c20183391a95 0x18042fd86f9143e) (w 0x205c0c482f50cfa 0x34f26a9cbeb0d7e 0x30645f283cb12e2 0x25c66a08d4b021a))) (q (q (w 0x35144b88d531aa1 0x339c6a18b570b0a 0x262c6a785e31a9a 0x30c45f585f70be2) (w 0x25c66a1881701ca 0x177c4c5c1f517d9 0x19f420986f896af 0x12241d98657030a)) (q (w 0x18042f882f5090e 0x30c45f586bf02b2 0x304c6a1881701ca 0xc8c4a5460192e2) (w 0x23fa4b8c31d0632 0x33c0004be588ae 0x304e45984b6819f 0xb2c16482df1a49))))) (q (q (q (q (w 0xb7412982c29833 0x339e03982249863 0xa4a661c2611985 0xbc1484d3d8062) (w 0xa426a0c26115c2 0xbc0df8d439a4a 0x35164478360837f 0xb126a6c5df0a39)) (q (w 0x10646564d4f859a 0x33a60158ce89aa3 0xd5e1ac83570b81 0x16526a9c42f01cd) (w 0x24aa6aac26104a6 0x33226abc2cb009e 0x70c112416f82de 0x30c608e8c309993))) (q (q (w 0x32326abcd570589 0x27041654d598412 0x97c4e082c29ab7 0x357e48f880a9abb) (w 0x147259ec5871679 0x15a26b0cd07041a 0x33545fd4b0d961a 0x23a620c88e899ab)) (q (w 0x34926b1c1c5051d 0x359614882930382 0x179a6b3c4191415 0x1702528c44314a2) (w 0x8c45b84d699672 0x35b648f80749ad7 0x35aa6b7c4f11ad1 0x6241854d7183ea)))) (q (q (q (w 0x35d62e385689ae7 0x19ea663c587198d 0x1c347800d0022 0x1c324468f8d1e) (w 0x35de3de8011001a 0x20826bcc1b90525 0x7a45c14d7b80d6 0x4400381989afb)) (q (w 0x36066908cc49aff 0x4400680070d95 0x6ec10f4d838eee 0xbcc1564d85848a) (w 0x362608586aa9b0f 0x29c26c5c1531042 0x1e62538c5a1095a 0xab26c6c77306d6))) (q (q (w 0x174c4764d8f8bae 0x36464af869091db 0x1b226c4c1191b11 0x3443434d9386d6) (w 0x16941424d9581be 0x1c36a4d97849e 0x1926ccc00d0022 0x366e0a1813d0096)) (q (w 0xc01581fb0441 0x367e08686a09b3b 0x1c5a6d0cd9d0395 0x1be26d1c67f01a6) (w 0x36966ca867d01a6 0x369e0b181670ccd 0x36626d4c00d0029 0x1c3144d998f56))))))) (q (q (q (q (q (q (w 0x36ae3dd800d0022 0x11da5e9c01117a5 0x3943014dad8832 0xe7e23e839e9b5f) (w 0xa1a23ec2f3138d 0xbcc15549c781be 0x36ce0f88cc29b63 0xa6c6dac16505f5)) (q (w 0x36e60af86ac9b6f 0x180a4a1c3cf1285 0x16ac3c94dbb85e6 0x1ec01f4dbd8b4a) (w 0x130c2dd4dbf86b6 0xdac3e54dc1898e 0x370e1ce839b0672 0x1aa4230874d1311))) (q (q (w 0x2c1334dc58f16 0x37260b286909b8f 0x360c6928d3b051d 0x1ddc1828d2b0462) (w 0x34dc1474dcb8c0a 0xb5c16c8d830372 0x1cbc6a582f30e2a 0x8dc1844d3785de)) (q (w 0x372a6e7c18b1b9b 0xbbc6a5872f1a6e 0x269269bc2f30e2a 0x352e18e831b064a) (w 0xc226e5c2610afd 0x150c1ce4dd1847a 0x36940a84dd38672 0x19c4104dd585e6)))) (q (q (q (w 0x37661088bec9baf 0x22d63c988d51169 0x376e11682330d9d 0x116622d84590c75) (w 0x26c26eec44f0f09 0x158464749b1883e 0x378612c82c69bbf 0x33da6f1c5af0bc9)) (q (w 0x355a6f2c4db192e 0x46c4214d5783e6 0x37a64d587169bcf 0x36f46f5c4b30f19) (w 0x378c17c4ded8b52 0x378e16885270be6 0x8826f7c1190f09 0x37ce48f8df183ee))) (q (q (w 0x30126fac071118d 0x16bc17d4df7976a 0x16bc2f985e68b5f 0x173417989fa8b5f) (w 0x22f430149fb85a2 0x77c4fd87849bf3 0x89c4d549fb8e62 0xbe611382f89bf7)) (q (w 0x4026fec42f0b7d 0x49c0be813b1b8a 0x319e0de8c669bff 0xbcc17d4e018966) (w 0x156a701c2d10c1e 0x381e3268e0598e2 0x382662c820717f5 0x1b3a4fdc9fb0e2d))))) (q (q (q (q (w 0x1e42705c235045e 0x17346dd48ef91de 0x383e0918e0d8c1e 0x12cc29289010af9) (w 0xb4430785cd1136 0x181c23486029c23 0x17343078e11117a 0x38463c7873105e6)) (q (w 0x324c28e85851239 0x1be470888271bda 0x1cc4168860f0b9a 0x26b43c2491d8f1e) (w 0x1734708c2f3135b 0x1e4c12782d11c27 0x27466ee89d09c2b 0x377637c8e150e61))) (q (q (w 0x536494814d0555 0x183c2e682f3116a 0x1e4c1278dbd05a2 0x247648e8ddc916b) (w 0x12a2494c5410edd 0x30fa6eec4070892 0x129c2518e1588be 0x386652589891c2f)) (q (w 0x1be43c685a91c1d 0x1e1a70dc9290e62 0x2e7a70ec60f0c8e 0xbe460d4e1f82d2) (w 0x1d343c584e914c2 0x198c70c86a885f3 0x1e141b585069c43 0x149c2e6857d0956)))) (q (q (q (w 0xbe43c885271202 0x387470788270ede 0xb4430785cd05e6 0x27460b689d085f3) (w 0x16fc2038bc30edd 0x1e44293890102da 0xbcc414878713a2 0x2746168860f0b9a)) (q (w 0x10bc2e08c731145 0xa6c34389d118e7 0x386c26482f910ce 0xb442e686f91252) (w 0xf4a17cc91d0e62 0x15b40cf85890c7a 0x78408881190ad2 0xb442e689e11b62))) (q (q (w 0x22d414c8297033f 0x1e243c6853f095a 0x93c6de87310d9a 0x5321e9c6f90f26) (w 0x17346dd824f05e6 0x36f439882d10c1e 0x5520a6c6f90f26 0x189406d82890036)) (q (w 0x5b40f181e10222 0x1e1c4f08db1033e 0xbcc36687891052 0x31cc12782d10b9a) (w 0xa6414b829b0d0e 0x1324494814d10ce 0xbe43c98dbd07a6 0x173437c89fb123a)))))) (q (q (q (q (q (w 0x53638b873105a2 0x111c31f845307a9 0x1142828001088a 0x20846c780d701b6) (w 0x4642e682f311e2 0x786494878e833f 0x1aa20f1c60f0c8d 0x128c25386631c2a)) (q (w 0x5640b4815f085e 0x1e2c6db82fb0d0e 0x209c0f187870e9a 0x183c37c82f31c1a) (w 0x38843c341e385a2 0x5640b6816902be 0x54214bc74d0f16 0xa5c1798db104fe))) (q (q (w 0x7840f1829b0d0e 0x176c3c281230232 0x1cc416885cd0df2 0xa5c34341e38c0a) (w 0x93c708427f82ca 0x1be40a681e30f26 0x1c5c39882d10b9a 0x78e02a8842829b)) (q (w 0xa5e2c183e707b1 0x78a14cc29d1c05 0x78e05582211882 0x1e4411c8dd71209) (w 0x1734179878d0a76 0x2adc2c142f98232 0x67c3c743d38bfa 0x1d2c22783d30966)))) (q (q (q (w 0x17f42b085cd0d9a 0x381c60d419f8232 0x1e44259823907ce 0x1dbc2a0853d0f1e) (w 0x1e1417c819f0f0e 0x1be438b874d0f16 0x369449a419f829a 0x8e418442f98d0e)) (q (w 0x11fc29e81830f22 0xb4c35486070ede 0x53438b819f059a 0x19c6848308833f) (w 0x36944108ca902f6 0x23c414182aa87a7 0x1734179860d13aa 0x298432642838232))) (q (q (w 0xf5617186ce8557 0x369433182371ae5 0x46417988f1132a 0x1be414187870ede) (w 0x1e2c1e988f08507 0xf4e16682d30d52 0xa0e3c281230506 0x54c156806716a9)) (q (w 0x19c11142ad85e6 0x17f60bd830a8a0b 0x2412312cc5116e1 0x67c141463d85e6) (w 0xb9a0cfc14d0e2e 0x23fc3c8428384ee 0x173422782ad0472 0x10bc17c463f8232))))) (q (q (q (q (w 0x149c57188271756 0x8e411b87910cc6 0x1e1c15685cd05e6 0x4643c785cd0c7e) (w 0x48c1e985db0f0a 0x53438b819f0f0a 0x8c411586ce833f 0x375417cc5fd1952)) (q (w 0x46470982d30d52 0x1be412787850246 0xf521e9c7170f26 0x60c18343d585c2) (w 0x5340cf83d28c7f 0x1a1c65486a8833f 0x198c367816302ba 0xf4e11882370456))) (q (q (w 0x361a323ca410f09 0xf4c18546cd83be 0x5340cf83d382b2 0x67e3058a12829b) (w 0x2f923c4c4570f09 0x93470948b585a6 0x1c5c39882d1029a 0x247661f84a6920b)) (q (w 0x329206dc0db0c39 0x27462e6892985e6 0x26024f0c8f10f09 0x36944f0447188e2) (w 0x2606482871705f2 0xbcc4c08ca50d51 0x53412687170b9a 0xc1c16689ac9303)))) (q (q (q (w 0x1734179898102b2 0x24140a6824d0e2e 0x41c05c80e8829b 0x941af4905820a) (w 0xd7e13a810101fa 0x1e324c0c02b1535 0x37ac3c749ad8a76 0x1e324f0c5390a76)) (q (w 0x2b9c2e049fb8a7e 0x2ade1e084a89427 0x12a2571c4f31835 0x5343cb4b55987e) (w 0x2b5421284a2829b 0xfb61f6814298a3 0x30fa476c2f311d9 0x31ce25184a5084e))) (q (q (w 0x27fa652c1231bf1 0xcca6c7c10b05e6 0x156c46f8dd5870a 0x2d4e2ed8b529bd7) (w 0x93c154c2f30551 0xb4c08588ec9bf3 0x35e06b80da9c0f 0x24f206dc18b0615)) (q (w 0x383625284a708c2 0x5d657381750d0d 0x37aa524c3c11491 0x12cc6024deb87d2) (w 0xab611382ac9c1f 0x20a43c281191356 0x1c5c3cb82d10b9a 0x1482414c78702da)))))))) (q (q (q (q (q (q (q (w 0x18b2708c201041a 0x18b62ad855d0a62 0x18b4630c3b918c1 0x91c12086ce9c27) (w 0xa3c6468c429c2b 0x1cc2621c1c51742 0x9cc50248299052 0x32346224e1b9896)) (q (w 0x2dd270ec1b9188b 0x2c041484b75991a 0x38862cc87929603 0x388e27583bf0ab9) (w 0x10c627784310b81 0x30d643c8c351415 0x37a2712c2271885 0x1e5c16885cd055a))) (q (q (w 0x48c38b8def0e62 0x13de27b8332855b 0xdc26f4c81f1949 0x6e46474def80a6) (w 0x38a649e84a29c4f 0x1cc2639c18718e5 0x3832715c2ad04fe 0x13f2716c45f0c9a)) (q (w 0x157404a81db1886 0x2624216805f0476 0x5343a6878b085e 0x1a1c0af86a902b2) (w 0x5a433183c102ca 0x13f641482ad0e62 0x38545718e231bd1 0x11841998039194e)))) (q (q (q (w 0xf0427e84a908be 0x59435486630d0e 0x1d343c5815f02d2 0xab40ac882905e6) (w 0x1c5c3cb860f0b9a 0x3e404644fd8e62 0x22a413782190522 0x37a66ed80bf0286)) (q (w 0xa446ff80b11085 0xd407c80fb00e2 0x17c6f480950122 0x1d343c584a91312) (w 0x376c0438ca69bd3 0x20c0f1813a810f 0x21c080810700f6 0x37a42498c3f0182))) (q (q (w 0x5640a6874d0f16 0x5a4331815f0d52 0x20a471581650d0e 0x1e3a043c731055a) (w 0x207c31384b31bc6 0x165c43c8cbb0f26 0x173430c82f30f2a 0x38420f1c79705a2)) (q (w 0x2540468cbb80a6 0x38c367878f1086 0x13e429380b90266 0x17045d58107020a) (w 0x1e5c16885cd03c6 0x1dbc29e86050e2e 0x123c22484fd0f22 0x117c1998039194e))))) (q (q (q (q (w 0x198c3a6878b08c2 0x1a1c043848d02d2 0x38ac0af86a902ca 0xab40ac87311052) (w 0x4cc08341e3829a 0x78c113809509fb 0x117c23083330072 0x1a1c043848d091e)) (q (w 0x5a40b286a90cc6 0x1d343c58e2b02be 0xab40ac88290e62 0x78e0af86a8810f) (w 0x1cc4043846904fd 0xd7c1464087855a 0x1562156c26f0352 0x90c1ea435f9616))) (q (q (w 0x11a604383070616 0x20a635b85870d75 0x207640e88cf0f95 0x233e3eb85410efd) (w 0x2c2e2e485cb0f41 0x1f8a5d5c5c70f49 0x9426f1c59d0b46 0x113c3d342518c62)) (q (w 0xb7c4dc46318fce 0x7a45fd4de985ba 0x240e18c449bff 0x2b460f98ad09c2b) (w 0x238c2434e2b8c0a 0x38c632a87089c5f 0xb1c165820305d1 0xb2271ac6051c67)))) (q (q (q (w 0x294271bc211040e 0x7146024a518b96 0xc3c18984049c73 0x19c0da82229c77) (w 0x27c1284e3d844e 0x13d42ae409f8326 0x9460fa8a268327 0xf3c71fc4071789)) (q (w 0x16ac2d187089c83 0x391601c808e9c87 0x1a9a5d5c5cb1755 0x2cc5b64e4785aa) (w 0xb245ca82ca9c93 0x339a725cc0f03ea 0x15e46494ce783ea 0x16ac51a45798aea))) (q (q (w 0x8441048c589c9b 0x394651986ba9c9f 0x1ea261cc2331871 0x17443d44e519ca2) (w 0x297c37b4e538fca 0x395e29c87a29cab 0x1df2728ce510e19 0x1c1a72cc5410a72)) (q (w 0x19ba72dc70309d2 0x30466088661075a 0x397630082f50e19 0x394a627cc4f0019) (w 0x150c3dd4bab9756 0x130c3ab877713ee 0x1f7a3abc4c10656 0x122424383b30822)))))) (q (q (q (q (q (w 0x222e302888a9ca7 0x1ec272fc4f109bd 0x169c3814e618c16 0xd7421a4e638b56) (w 0x399e11682209ccb 0x2d3433e4e6983d2 0x24cc3404b4d9222 0x6e411149119222)) (q (w 0x346bf49338466 0xfdc2214d7f8366 0x44006811e9cd7 0x17442ea87d6823f) (w 0xf3c2e8856a9cdb 0x28d614e8a348ad7 0x39ae2438e6b02a1 0x121c0a884390801))) (q (q (w 0x39c62ea87ae9cdf 0x14725e9c7c317a5 0x39ce3028d211afe 0x2bda73acc110911) (w 0x65c1474af789c6 0x39e6003800d1cef 0x199265ac44f1969 0x230273dc675089e)) (q (w 0x181471b48c187e2 0x1ad416a87e09c6f 0x1ad408687a29cfb 0x181416e8ab49cff) (w 0x25ac6bf82ca956b 0x3a0e2e387929d03 0xb2a742c29d11d5 0x3a1e3028d7f023e)))) (q (q (q (w 0x39ae08c85d91cd5 0x1e7a744c8f10cb1 0x17d45f84e8b89d2 0x20843d24bf18bf2) (w 0x3a3e2d186b69d1b 0x323a748c5cd0f51 0x167c35c4e938382 0x37c37d4e958d3e)) (q (w 0x172c33a4e978f0a 0x186c41f4e998cca 0x3a6e0e08ae08c37 0x3a7618e831709b1) (w 0x2aa274fc6e30e19 0x172c3f34ea1880e 0x12241ba84449d47 0x3040804375889a))) (q (q (w 0x3a9e51986b89d4b 0x9846a0819d052d 0x134c2de4ea98c0a 0x1e842e787a49d57) (w 0x7bc1644e6d9cda 0x47408d8ea883df 0x2bc63028af09d5b 0x34726f3c11d1bcd)) (q (w 0x7c428e4d1d8006 0x3a1a757c6051c6e 0x81409c4e8792d6 0x3ac630282df0592) (w 0x7be30282df03dd 0x18141638ad31059 0x1c0088da895a7 0x3ace139896a9b53))))) (q (q (q (q (w 0x3ad600180050249 0x1bba75bc6550ded 0x17c09d4eb98232 0x3af627a85c09d77) (w 0x204275fc03f020d 0xe404a48118162 0x39e64b58e789d83 0xa4a761c19b1ced)) (q (w 0x17647484ec583a6 0x3b1e2e587829d23 0x1ea2764c4ed0ab9 0x3a444274ecb85a2) (w 0x222c5108198909f 0xa5a766c605058a 0x3b3e302829101c2 0x36c2768c15f1465))) (q (q (w 0x14b41094a85950a 0x16fa109c05d03e2 0x18141c54ed39aaa 0x3b563028aec8717) (w 0x38866f18e210f29 0x1f52506c52b1419 0x1f6a76bc7e10b92 0x2c2e58587a90baa)) (q (w 0x3b663f085cb0f45 0x3b6e3bd85270ef9 0x3b7635382dd1b05 0x16fa76fc2dd0d9d) (w 0xa743c04ee184ee 0x10443544ee38dee 0x3040834ee58d72 0x21a643487969dcf)))) (q (q (q (w 0x398c3c685a90df1 0x3bae22886229dd3 0x3400380110c71 0x1e342d187ce9ddb) (w 0x3a3c3544eef91aa 0x10a62148ea49d1f 0x3400380110c6d 0x3bc61278c5e9d4b)) (q (w 0x3bce2ac821117f5 0x3bd63ed844f0f41 0x34b277bc58d19f5 0x3b140824d2d8b46) (w 0x3be6108851c9d8b 0x28ca77dc5d50e65 0x149450d4efd82c2 0x3c062c685bc9dff))) (q (q (w 0x1cca5a0c3271681 0x15cc2de4f03995a 0x3c1e0b086a29e0b 0x1a8a784c4ad18bd) (w 0x8442ac4f0b88a2 0x32b40a284429e1b 0x174c3874f0f879e 0x3c4e131819a9e23)) (q (w 0x76478ac2011afd 0x442d286329e2f 0x3c664dc8007001a 0x3c6e2d285a10e05) (w 0x3c762e385cf0fb5 0x3c7e4b58011052d 0x3482790c10b1455 0x167c37d4f23847e))))))) (q (q (q (q (q (q (w 0x5ac3294f258f4e 0x17543d34f2782c2 0x25ac14b4f298fb2 0x9bc13b857c9e57) (w 0x26fc6664f2d8c0a 0x26524dfc48b1996 0x18343f04ccb8216 0xf8c2194ccd8c2e)) (q (w 0x18144b58d808867 0x1c342cf87e69b03 0x3cc608586de9e5f 0x39e60d980111cf1) (w 0x1f2a799c18513d5 0x12cc7964f358b42 0x3ce61b28a0e9e6f 0x3cee2e985cd0fc9))) (q (q (w 0x3cec39585c70e4d 0x332e66586669e7b 0x3cfe377859f0e51 0x3d0616d817b0611) (w 0x34843028cdd1d0d 0xe2c66e8d7e9e87 0xc1a66ecd210c0a 0x172c3cf4f4585b2)) (q (w 0x3d260ae86ac9e8f 0x65a7a5c59d0f01 0xa441478a2101c2 0x25564aa87169e9b) (w 0x1c6c3338d7b0f31 0x3d4651986b29e9f 0x37427a9ca330e05 0x5745c54f5585b2)))) (q (q (q (w 0x5b40b386809eaf 0x1bec2ec86ee9eb3 0x104c0698e6e9eb7 0x446908f2a9cdf) (w 0x2f7e0088bde9e57 0x3d760b381610ced 0x3a927afc8210e49 0x38843014ea58f82)) (q (w 0x2e262ea8b889ec3 0x36a25efc79d17bd 0x81c55f4f638cd2 0x2f244af4f6596a6) (w 0x117435c4f678d0a 0x1a6c20987969ed3 0x3da67b487e69ed7 0x21e27b6c0d311e1))) (q (q (w 0x5fc1854f6f91c6 0x2b846b44f718486 0x3dce0d481d103b2 0x1a6c3cb8a550d75) (w 0x5ac0b386509eeb 0x3d2e7a5876e9eef 0x3de63c285a70f3d 0x1e127bdc5a70fa5)) (q (w 0x1aa27bec7a70b3a 0x1f7a7bfc6b90b3a 0x323a7c0c7910b3a 0x30543bf4f839152) (w 0x30563b786a70ee2 0x1e5c3ca8d0f0bcd 0x3e1e08580b69f0b 0x2c927c4c8f10e65))))) (q (q (q (q (w 0x2eb44b549cb9396 0x37460bf8dd09f17 0x16c27c6c17f13d5 0x2f7a2a5c5e30a96) (w 0x1dc22d8c2e305c2 0x1c8a7c7c71511e2 0xa44a64f9191e2 0x1e7c51487d29f27)) (q (w 0x1e8c59387dc9453 0x11a60bf84689f2b 0x37427cbc44f0c45 0x3c341824dd185c6) (w 0x4643d44f99847e 0x31413d4f9b8e56 0x16642cd87ce84f7 0x3e7e2d087e29f3b))) (q (q (w 0x1ca43f389d10d71 0x1e346878a0a9f43 0x3e8e3ca8c790f22 0x3a4a7d2cf9d0c05) (w 0x3e7c3e84e938352 0x2b246c14f9d9f3a 0x282c3dd4ac99d4a 0x3a946868d251a36)) (q (w 0x16643ef4f9f84a6 0x16843e64fa78fba 0x16843bf4fa98fba 0x1c6934fab8ef2) (w 0x28aa693c00d0366 0x17643b84fad8232 0x13b45fd4faf8e2a 0x3ece0d382451f63)))) (q (q (q (w 0x3a92242c54b0909 0x39da2a5cca905c6 0xb8c73c4e778022 0x32a46d44fb59952) (w 0x36a60b58f270cd2 0xc1a7dbc10d0e31 0x3da42434fb985c6 0x3ef64e9868e9f77)) (q (w 0x3efe3ef84650ce5 0xa0a4b1c0e112c5 0xa0e18583070412 0x3f0646d8a05191d) (w 0x1f743ea8d2f1775 0x3f1636f866a9f87 0x3f1e4cc88f10d55 0x7047e4c1d909b5))) (q (q (w 0x3bb63578eec9f97 0x1e8a6a4cd490a45 0x32143c74fcd91fe 0x1ac42d386a8990b) (w 0x19fc20987169f9f 0x19dc20986a89fa3 0x104e20986889fa7 0xfa7eac45d10f1)) (q (w 0xc227ebc1051d8a 0x102786c23f1e1a 0x106045809106b6 0x36fa455c2e31155) (w 0x17746e54dbf8042 0x37b62d58dec9b97 0x21a0f7c11d03dd 0xbcc157446988d2)))))) (q (q (q (q (q (w 0x276e17989da855f 0x342a62bc32b18ad 0x17744d14d0b8f76 0x2c1e2ee8b069347) (w 0x374a6afc5df1abd 0x11d454c447988f2 0x313e2638c4e9533 0x2baa286c5d50a19)) (q (w 0xbd44ff4aeb865e 0x212e190884a93ff 0x35ba4e3c5ab138d 0xbb46db4d6f8352) (w 0x11be23789b09b6f 0x67a48cc60d1231 0x904109419f88d6 0x233667188cc8427))) (q (q (w 0x250a481c59f1205 0xbcc6c549438ba2 0x2b8e1948ae29363 0x3bc26c5c1791c31) (w 0x177c5d94dd38ba2 0x16d630985b49767 0x16ca6e1c4731b85 0xbb44904e198c12)) (q (w 0x18b60d7862c85db 0x394a490c1af1c25 0x11ac593446d88da 0x2c9e2e78d2c88d7) (w 0x3362502c8db1409 0x150450e4cd98352 0x16be2f685ae9a5b 0x3c3a709c8db1c35)))) (q (q (q (w 0x166c7e1447388e6 0x2de17980b68b37 0x28721afcce306bd 0x176c2bd4a1d8b8e) (w 0x127440b4e1b8966 0x2bae1918aea893b 0x271a425c32b1095 0xbcc6cb49c785ea)) (q (w 0x11be309846e9b2f 0x2e22109c2df0425 0x16ac4a1447588ea 0x250e1908ae28c27) (w 0x151a571c5ab1ba5 0x185417645478bea 0x2e266718dea85db 0x2e2a490c2411241))) (q (q (w 0x177466c4dd382c2 0x34b62e48d2c99b3 0x11ca2d7c5fb0b5d 0x3b5c2cd44738ba2) (w 0xb14262896a8b37 0xf2246cc8d90a3a 0x149c48c43c98652 0x3a943768d1b1dda)) (q (w 0x1f3248cce6d1aee 0x35fa2cdc7df0b36 0x2fa43324deb840e 0x305a5f4c6710cc6) (w 0x19ca60bc60305e6 0x1eba729c6630b3a 0x299c3584ed78a4e 0x299e46b879f0fa6))))) (q (q (q (q (w 0x3bc63cc88f10e35 0x1c5a787c31b0af5 0xb4c6444fc392ae 0x3f6e08786ba9fb3) (w 0x3f7638c84570d41 0x1e9c6998c5d0e51 0x1ea262ec6b90fce 0x58c3444f759eea)) (q (w 0x58c3294fdf8cca 0x1ecc7b787b69fc3 0xb8c6864f6f8f6a 0x56c35d4fe385c2) (w 0x3f9e0ad86b49fcb 0x3fa616c82d71a19 0x3fae16c82d717a5 0x3f827f6c989094d))) (q (q (w 0x2b527f0c99d02b6 0x39da7f7c4a3084e 0x6cc7c58007001a 0x236c2d682d71ee6) (w 0xce43cf4e778412 0x3a9423e8bdc9ee7 0x3fce1d884789fe3 0x1d2a7fac8ff0e45)) (q (w 0x65c6024e3b9c76 0x6cc003800d0022 0x10643494ff79a42 0x6e466d4ff98f1e) (w 0x336e11883050352 0x66a7fdc1b91119 0x8ac48c4ffd84be 0x8ac69282530f56)))) (q (q (q (w 0x21340358c149233 0x2b043d7484d97d2 0x21343db87b30f62 0xb0c08482910196) (w 0x238c11b8919189a 0x1e542368672909b 0x30ac393446d8f6a 0x1c6c35087190e2e)) (q (w 0x238c23682f3109a 0x5647108603046e 0xa42236c81d1cda 0x21366ae828f1902) (w 0x34643e18d3f0f75 0x213248cc24d1a4a 0x2a2c3d6484d989a 0x2b063db87b30f62))) (q (q (w 0x305c63c8f9f1099 0x20747368e211582 0x3efc3da4be998f2 0x11b40bd8c7917d2) (w 0xc140ac822b046e 0x24643de446d99b6 0x348c23649199a4a 0x2362236ccdb06c2)) (q (w 0x1c6a46cc5df03ea 0xbcc392865908ca 0x28a629d8a2897d3 0x28a434a80d31f29) (w 0x31e479e81591ec2 0x2fa45608a299f46 0x1c6a560c15918f2 0x2fa460ac7170822)))))))))) (q (q (q (q (q (q (q (w 0x26b43c84c1785e6 0x3cf47d28e2f0822 0x1c6c5f186ac935b 0x26b43db87b30f32) (w 0x305c5608985135b 0x150c3be4ac182b2 0x3da25f1c7ed0f9a 0x122c2448c77130a)) (q (w 0x1e543ef86730766 0x8dc46c8ac10f6a 0x12dc0ac83050456 0x7d44b88bec8917) (w 0x336c24549718bbe 0x1044656448b88da 0x1c5c393871b0e32 0x238c0ac8e749583))) (q (q (w 0x1ec454087729857 0x388456082f31856 0x39c4c28fa11e7a 0x33a468080cb049a) (w 0x8ac6908ba1051e 0x1464459821f00fa 0x2b5c0e2860719ee 0x1f666d846d0916)) (q (w 0x2132236c5871acd 0x180c1828d2b1232 0x20747368cdb1c42 0x1c82245c07d0312) (w 0x1cac393872508da 0x36ec236c67f0e2e 0x2a2a426c81d1cda 0x1c9c392872112ae)))) (q (q (q (w 0x246617987170e56 0x1ae24abce211099 0x1e5434c87291476 0x56424589571477) (w 0x122e03e81890306 0x1ca246ccd2b11b1 0x299c3c6446d88da 0x255e79e88030f9e)) (q (w 0x19bc34a8bcb1521 0x388417989570f22 0x122c46c895788da 0x6240c18cdb096e) (w 0x348a245c07d0316 0x2b407348d986c2 0x2e841478ce914cf 0x71469185191166))) (q (q (w 0x62424588d90c0e 0x121203eccdb00fa 0x1bb4752845d0822 0x366477686cf1a36) (w 0x388416d82d705b2 0x1c6c68b86a0890b 0x122e17987170e56 0x39b40ac8e210c06)) (q (w 0x2b246cc48d9903a 0x5ec17082e318f2 0x39b40ac848511b2 0x1ed47b485e891b3) (w 0x1f642938fe30fce 0x39b446c87e70fbe 0x2cfc35048d9859a 0x121439587270e36))))) (q (q (q (q (w 0x121616682f30bee 0x177c16c81f51a0d 0x56424289ac9503 0x36641798a28890b) (w 0x5ec17082e308da 0xbcc7b0446d890a 0x1f4429d8f3d0e52 0x2a0423684858fbe)) (q (w 0x3252236c4b711b2 0x23660e286071152 0x11b603e8cdb08da 0x346c3768a931d49) (w 0xb3416b82d91aee 0x38844268a299cda 0x3fa44cc8728909b 0x1e5435c869901a6))) (q (q (w 0x2a044ab484d909a 0x310a426c4b7109a 0x21344abc1c51172 0x11b40c181890316) (w 0x56466d807d0602 0x11b67dd87b480fb 0x1f3a549c89900f9 0x1f4a560c7d70a7e)) (q (w 0x1e3a564c7db0a7e 0x2b7c14649fb93f6 0x234c10f80670562 0x338c07289bb0372) (w 0x2a4c180807d02b2 0x2cfe66a88cc95bf 0x1c6c350816f0cfd 0x1dca0b7c2f30e56)))) (q (q (q (w 0x1e0a615c7ad0a86 0x26fc6154c778a86 0x117441449bf8c06 0x320679e85e90bca) (w 0x1a2c35686db0e35 0x32062928c810f0e 0x1a6c39580d31e41 0x32043db87970d76)) (q (w 0x564466816f08da 0x244c63c8301059a 0x5be03e8a9315be 0x234c6468ce900e9) (w 0xb8c5f3846d8372 0x338c0b7817f05c2 0x1f454988d90602 0x388479e89be82df))) (q (q (w 0x17a43f349bf91b2 0x238c7c28f6f0822 0x244c4668525137e 0x5bc0c2817b01ca) (w 0xc0456f8f3d11b2 0x1f40ac8a93059a 0xa34620807482df 0x234c10f8c8d0562)) (q (w 0x62c44c89bb0372 0x20a2146c23919c6 0x30842f485e508ae 0x150c33548298bca) (w 0x3cf441449bf80d6 0x2b7e035847a9053 0x1e5c33a869b0f06 0x1a6436d87289843)))))) (q (q (q (q (q (w 0x3082640c7950d72 0x14940728c811052 0xb3446c8913119a 0x62c11c828d1526) (w 0x1f40b781830312 0x2a04514407d82b2 0xc2c25b8231060e 0xa362088a0a82df)) (q (w 0xd8461e8a9519ed 0x2b5c0e288b90c0e 0xc1a0b7c07d02de 0x8c469184c110ea) (w 0x3c9c7a486669053 0x233460b89ac919b 0x121611b8829090a 0xc2a46cc81d0c05))) (q (q (w 0x282c6854485890a 0xb847528d0d1a36 0x8c42428c79060e 0x342a4d6c8290456) (w 0x36646868d1b051a 0x261417c8ca90a96 0x8c41158829135a 0x1f40b7830b090a)) (q (w 0x200c0ad86b0851b 0x3884426899d1fce 0x246411882371e7a 0x1f40b78829060e) (w 0x1f8c62e879485f3 0x359a17cc16f05f2 0x1a3c7528d0d1a36 0xbe417083d51a16)))) (q (q (q (w 0x20a41158231060e 0x2a2c39242f980fa 0x29321eac72b0e4e 0x200c35a866f1796) (w 0xf5679e83d505e6 0x12162538c91020d 0x1c8446b82f31499 0x101c1ea86b10cd6)) (q (w 0xab406580e3090a 0x8dc11882e704ea 0x2f4a1eac3070456 0x21dc6858d1b186a) (w 0x38841ea82e10a96 0x20a41158231051a 0xbe418382cd02de 0x5744cb43d580fa))) (q (q (w 0xb8415686b90196 0x2f44686867305e6 0xbe4075830707aa 0x9f411882370456) (w 0xa34240807d05ee 0x210403e830b02de 0x206446c407d80fa 0x5645f4816f939a)) (q (w 0x207c03e899b046e 0x26f438a428d98f2 0x1c5c390867f1b46 0x207c0b742ad85e6) (w 0xa340c18a3b055a 0xa3603e899b02b2 0x8dc0ac8c1702dd 0x62403e899b103e))))) (q (q (q (q (w 0xbcc7c3416f851a 0x1ca46868f690d72 0x6240b787b50fce 0x8c40ac828d02f6) (w 0x5be03e899b0456 0x714146c577051d 0x8c40b786071a46 0x20720b7c30100fa)) (q (w 0x5bc18242f9939a 0x1c6c5e1871487ab 0x2a5a242c2f30e4a 0x152e495871900ce) (w 0x22a41488c830b01 0x152c173827704ae 0x12140c186a11b46 0x12d40ac82f31f86))) (q (q (w 0xf5403e899b139a 0xbe440f8ac30c06 0x122c39443d580fa 0x10443cb448585e6) (w 0x1214301448b8f6e 0xbe41ea817b0312 0x1f44cd8ac3103e 0x5be0b7895702b2)) (q (w 0x266c17982ad0e51 0x20a462142ad80fa 0x266c1798713055a 0x2ca2156c16f00fa) (w 0x2f6a156c2ad1586 0x20a40e28309191a 0x2db41948ebe87ab 0x258c503858107b2)))) (q (q (q (w 0xc1c13b825704ea 0x9d618582370462 0x8ac13a8ff110ed 0x12d4156830b0462) (w 0x5bc1ea881f05f2 0x5be03e899b139a 0x9d640c881f1b5d 0x2cfc156c1d516e9)) (q (w 0x14fc39042f997f6 0x14fc3d044858e46 0x1214410854b8f3e 0x9d4108830902b2) (w 0x2e3c103822100ce 0x27344cd823905f2 0x255a03ec07d02de 0x1f60b7807d0472))) (q (q (w 0x35d20b7c1630ce5 0x18fa13ac587095a 0x113c3cf42f985c2 0x20a60cf86588aef) (w 0xc12426c1a91c4d 0x151a46cc2e30456 0x161c2b44919889e 0x1a5c0ad86b6932f)) (q (w 0x26b61188c42933b 0x1f4a4dec5410ef1 0x17643cf4a0b98ee 0x14ec3904a298e42) (w 0x14ec3d64a3b8e4a 0x354438c4a4d8f62 0x2a2e60a87289503 0x1eba549c3cb14ed))))))) (q (q (q (w 0x11d254ac71b0bae 0x2ac64e4b29821e 0x2f4614880e70026 0x2f6e14782150589) (w 0x94c5eb4be99a4a 0x7141478c4304be 0x305e0dc8c8c982b 0x341a61ac0711be1)) (q (w 0x8140204c3d8332 0xb7c16140418442 0x31de77d873c98bb 0xb24163825f0331) (w 0x1c543f987709903 0x1b0c2ec86d29907 0x2e40bc80fc9923 0x33562ec8732992b))) (w 0xb2a66dc1790271 0x685c1f504be 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,2028466291749552967052931537059863),(17,900812294585450633),(29,7822338328240803946633),(32,435807186068978857755702050950),(38,66497229585940075653529739),(44,1126029664987136204),(62,9150584965792367902814),(67,12886425686),(79,282270278373146871828672757766),(82,8117414157133615882380),(91,3813541178470973675411761162067994),(100,65289816489413132611166344),(103,123615100178949695544115210),(107,14351864157160289263626),(109,123708011577489),(114,16174817343),(143,8412526040113757782171),(144,12483526811),(145,95),(148,74961998034765641493454996),(166,12483739734),(183,1116971880478416921),(184,4612122919274195460125),(186,41376846295522778549416637165172351024),(187,119309226336310),(201,1121528812326486185),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(207,4612194978517701885969),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(217,107214464712872),(219,1324114368224616454),(223,8412557571358731853959),(229,1035927981128999046),(231,14564352151),(240,15704383574),(241,85767678861345),(242,19949416044135956002979846),(243,262473513392650549699564290058),(247,1004405532851937419),(253,1053944578930204810),(265,8892389092256384262289),(296,9187564019033702752425),(307,837769598330101906),(308,56826413423925238221193362),(309,1089973376486105234),(314,37783396506510984550866994),(317,9002970478057132277917),(319,122051562577953),(321,1103488024061411484),(326,1130537112367980710),(331,1126033512673460370),(332,4612230989720387510304),(340,549472143847866410),(341,616567590700032066023480500418),(342,8634125667475641434281),(343,549471593488007194),(359,85766269542459),(373,41377110001486067257503549450413891616),(374,544971292731113504),(376,4353949547791886106646),(380,123708011618461),(399,62870046276201970373058696),(416,13423403142),(417,15436669062),(424,1094503917571219657),(427,16711819465),(431,9187564043773922377900),(432,16242262243),(435,2028466291749516073564784185065478),(439,15705145547),(440,13691871370),(441,15705137290),(442,316949525873647335261576888346),(446,1126029114627170474),(453,1058470172212674698),(463,495439394686681102),(483,131956429430928),(484,123159598211216),(486,2028466291749516060052333485178886),(489,12952715297),(490,614090803668842158225796554912),(491,12470512453668838203410),(492,14228807826),(493,16242073746),(498,14832787602),(499,1126033512673747122),(502,66498926925102680015872140),(521,684600475714789463),(522,122408203798455938494070850),(532,9187437903399454187670),(536,136904701452441),(537,1117015867454546120),(544,4501419935184466886730),(556,123315045737123898500644930),(561,15034196124),(562,4169401061505165950993),(564,102265118662742),(565,4243188036150737166358),(566,869295345208991888),(567,544988886527975456),(568,436899195593687062),(569,4243165518152600313889),(570,481935743771074586),(571,517963990832963609),(572,463918595744325646),(573,391847254589382670),(574,4612217505313207337019),(578,1053968769125048378),(581,123153624801369),(590,16174727231),(599,194620672491619),(600,194621209362531),(602,15705358563),(603,16242229475),(604,116009685147786),(606,127005875314838),(616,35667370426252420283228198),(618,128106460790951),(626,36574175502955781330493519),(627,119303521828929),(635,72846377841457033391915177),(637,1080992019110232232),(638,66801121247810366739685512),(639,1117024664621220008),(642,11812519951),(645,36876296268389995665547306),(646,481939042305957930),(665,131957302050988),(666,130307833176236),(667,131957301805228),(675,309521584070648515997811310680),(677,128658296397914),(693,4353954082180255375410),(699,1035896640617848925),(700,1121529913650340019),(713,136355885498548),(714,134706416484532),(715,136355885252788),(717,74962330121231253120090162),(727,37783396511001936975593504),(728,869298643206905946),(730,4464643554371925901368),(766,106114684526745),(768,12214837311),(777,4280162589091381600311),(781,436884902009765920),(782,14351864145614343323654),(783,36876480744838482845556778),(784,14942159955973048975366),(785,508960090381475872),(786,70730683680984159791423654),(787,1126034063570518228),(788,1035908187906162790),(790,75264524556531677361733805),(791,1089968424253653008),(792,136347495702621),(793,1089951383434608754),(794,2028448957264014187361744988487686),(795,1080944184179867760),(796,702641815480746012),(797,15052993570294320398402),(798,6493893492167085088794),(799,123708011675805),(800,1116972981198831736),(803,563008783065407517),(804,1053922586415644778),(805,125903880405126),(806,8892357587952331268290),(807,136355079839911),(810,47832447057946),(829,684627416971264024),(839,810742502202212376),(846,436899195996561422),(863,102816552321087),(865,837749804301860922),(867,864771402066083904),(868,50583642390587),(869,80273610948686),(870,770182610516664346),(871,98967590600790),(873,80273610948698),(874,1008886590141939808),(875,9224462037722206527627),(877,47832715468825),(879,436892598725197841),(881,563003285842886688),(882,48384350666807),(884,4243165518152532975642),(886,98967590600828),(939,1876079),(964,68725718564893),(1012,4169387543009098809414),(1013,508960089509019718),(1014,15435964527),(1015,1026942225639678146),(1016,73752592536779443454320793),(1017,3468397747512306565142),(1018,1126002723125698587),(1019,1008908577555570715),(1020,1094503917638443206),(1021,576514084523606048),(1022,53330005139470),(1023,126456320278555),(1024,423374101248393230),(1025,38690127764709004070862910),(1026,137454793089219),(1027,74962256293719262832951494),(1028,4722911482203211235383),(1029,129205166981262),(1030,12282151047),(1031,12282175623),(1032,100615717068947),(1033,12282380311),(1034,132502560841870),(1035,12886392895),(1036,15704998011),(1037,15436030071),(1038,131957100691567),(1039,16644882551),(1040,50031738748942),(1041,3948067152569081397327),(1042,136351656632407),(1043,16644489335),(1044,460557220555862567430465732640),(1045,123158188392481),(1046,8965991420966902775942),(1047,4722884455657577889854),(1048,109962371203209),(1049,1126029664986726539),(1050,1126032413765771403),(1051,3468267139273010126862),(1052,4612231017210728341529),(1053,725165861937872960),(1054,127558852821175),(1055,576496490458251296),(1056,16174817440),(1057,80273610948694),(1058,4722659249834732945440),(1059,1121520015226888345),(1060,132504104542368),(1061,8892344075503443116185),(1062,133053390708905),(1063,1523835),(1064,15033958529),(1065,707150362641645626),(1066,80273610948732),(1067,869296994744795292),(1068,1080994216724144288),(1069,127005875372202),(1070,16644014199),(1071,136351656632398),(1072,105565331054656),(1073,819735405792378934),(1074,96768634241163),(1075,1116998272918667321),(1076,12214829175),(1077,127005875388566),(1078,1117015865104736310),(1079,1121529912374952103),(1080,136354475204704),(1081,869298643810304058),(1082,8523422688884410474673),(1083,106114953126012),(1084,563016481593065532),(1085,14315123807345938333762),(1086,136351925067834),(1087,1013429225385042039),(1088,105560700477504),(1089,131954281144384),(1090,1004406083547349131),(1091,1126006022265520301),(1092,1126033512875180210),(1093,1004406083547447435),(1094,129205167063206),(1095,129758144315579),(1096,1117025761380720704),(1097,1116998272918937664),(1098,1117015865104982112),(1099,133053792837696),(1100,16174817468),(1101,1094504467595583658),(1102,136352327803005),(1103,1121524408642306150),(1104,36876480672772091640733722),(1105,1121524407836917846),(1106,16644833409),(1107,132506654916777),(1108,103916131229862),(1109,1085473624679514269),(1110,131951596937240),(1111,16644874359),(1112,127558852591799),(1113,127005875323022),(1114,4612194984015260246045),(1115,1053928081825734717),(1116,15503745190),(1117,7084081197443707306006),(1118,15435948118),(1119,8634085096041432768608),(1120,134702188167317),(1121,123155772080155),(1122,137455262802130),(1123,102816149520523),(1124,1085495067505434797),(1125,72846082671014062343905441),(1126,123155772473377),(1127,133056611369071),(1128,1130538209128112274),(1129,106115154387086),(1130,16241320039),(1131,1035930179346415643),(1132,12953428125),(1133,2040037),(1134,102816619372691),(1135,132505715417264),(1136,136905574064341),(1137,15033663581),(1138,1126029113016426669),(1139,131957301846188),(1140,4612231017210057261081),(1141,4611978786491785805853),(1142,517946946456313882),(1143,594249002290346497887880003626),(1144,50031738748950),(1145,38690238463189494776291420),(1146,1126003273486385203),(1147,130307833036972),(1148,35667554709024130031992854),(1149,8596759265629327753272),(1150,38690238436167345779466269),(1151,563012083009683516),(1152,9039481125597648617532),(1153,4464503913093844484121),(1154,65288709594695068021751942),(1155,1053944579265749130),(1156,5030513005691547397458282919985184),(1157,6530723898583773839392),(1158,54103895071279337860964374),(1159,596758433233301061579059953696),(1160,1116998270905163831),(1161,1085473625552003228),(1162,4722911482202070376473),(1163,1116976276511858743),(1164,309521584070648515997811302488),(1165,1126029114626760843),(1166,564568668182813991052883787921),(1167,1126029114626662539),(1168,9187564032778806075537),(1169,129205167063182),(1170,531455546046693401),(1171,545000429789265945),(1172,563017027590438941),(1173,12684992654),(1174,6973445756352802979872),(1175,133049028091982),(1176,12282150963),(1177,100616656527502),(1178,409860003361636369),(1179,7084252354570109820987),(1180,8855301946026721869968),(1181,74962293209726508034818248),(1182,9187505493132019597506),(1183,37783433413511580656353362),(1184,9224214309502306197658),(1185,9187564041576979701936),(1186,136903694622889),(1187,129203757498507),(1188,8375371309099063795786),(1189,8855495625551522644155),(1190,1094477526070509718),(1191,1013431976446238880),(1192,9224466514380846350490),(1193,12953428128),(1194,102265051070491),(1195,15503646896),(1196,14564253830),(1197,133603213631638),(1198,1126033512673812693),(1199,391847254589390873),(1200,1094498968359362743),(1201,100617461899411),(1202,562985691509047322),(1203,8302034753246612430993),(1204,4612231017211601076286),(1205,1026919683100868776),(1206,2028466290842674116885172300431366),(1207,127007620407462),(1208,1080993115803181232),(1209,4722897966455654572094),(1210,4464404833902378024992),(1211,1126029112076886170),(1212,37783433377478385054007370),(1213,563012083009732682),(1214,1121528813870252208),(1215,423370802713542678),(1216,1049465169229701263),(1217,4390761989290101833751),(1218,106115489833113),(1219,1085489020191482032),(1220,8412728726838417309849),(1221,9224430489432453767344),(1222,481935743771074589),(1223,8892384613399460028624),(1224,69823878671839741628178578),(1225,1126034609567867050),(1226,355818457570426897),(1227,37783433413511580656353330),(1228,423370802713567254),(1229,16309272763),(1230,1089956881932107809),(1231,515043509127709532471063355532),(1232,563003285842771994),(1233,1099011914909311159),(1234,9224489063168194805970),(1235,3468343704314966097937),(1236,3468343705964233539601),(1237,562985691509030944),(1238,1040438179503988905),(1239,1085494518957400233),(1240,702613222875987982),(1241,12953321617),(1242,106114214789265),(1243,75263601795935744734019654),(1244,819754099772031030),(1245,8412584596256037666984),(1246,126451287154790),(1247,1035907086582145039),(1248,100617260589203),(1249,100616656593031),(1250,106115422724249),(1251,47832514355238),(1252,1094503917638443208),(1253,75264598429086809742188710),(1254,16309379294),(1255,544997684231815238),(1256,68723436568605),(1257,106115020095645),(1258,38690238445171796456726590),(1259,8375353294700285845574),(1260,36876185524866361928048666),(1261,562999985160208413),(1262,4612235507614068727858),(1263,123708011675801),(1264,1094499511604994134),(1265,4501428942933745877051),(1266,4243215057748501389391),(1267,4612235510914348630090),(1268,4722929497701635285054),(1269,132504104468625),(1270,116010759110803),(1271,1126029114626883659),(1272,8523413676186859257991),(1273,136904701575337),(1274,1121523315976364201),(1275,1044962122311205058),(1276,1099011912359174291),(1277,128658296397910),(1278,1121530463808970968),(1279,423368603488960537),(1280,62870046267194771252543623),(1281,1080992019110232231),(1282,9187568551774012211367),(1283,100617260572807),(1284,9224493566766748197045),(1285,15436054639),(1286,1085496716571312273),(1287,62127709175825),(1288,1013432526269063356),(1289,9187523509178924023961),(1290,35667370430758769427931215),(1291,8966180598543021744322),(1292,1013431976244936864),(1293,1121528814205984976),(1294,37783285812534644101070910),(1295,1116992773347287094),(1296,12282380423),(1297,531455546046693398),(1298,35667112144808293027143702),(1299,1121528814071316649),(1300,126456320450662),(1301,436883250863095830),(1302,4501442453732627988506),(1303,37783285812532993759649854),(1304,38690127728669760617431095),(1305,409875398537773085),(1306,4464643538426859544626),(1307,4612194984015730270287),(1308,1085496168627699916),(1309,1080990366889271354),(1310,9187573055923462799573),(1311,136905506881749),(1312,563008783400951837),(1313,8117409665079062012051),(1314,127005875159175),(1315,262474119589653374185372729350),(1316,8892344075504718160017),(1317,1013431975707648145),(1318,1080990369439408224),(1319,12507189738243388162054),(1320,41543303934557652608089443189505097754),(1321,7121294492848293650486),(1322,409875399007510553),(1323,391848905870098457),(1324,1049465722005545138),(1325,75264524655623515829674192),(1326,1044962122311344322),(1327,47832447057934),(1328,9187573055923462873301),(1329,137454054777041),(1330,355818457369100305),(1331,98416492470406),(1332,8375371313497647243346),(1333,292188609947429304022713688143),(1334,596749969572003696644192960572),(1335,3468402267056396263453),(1336,4243233079294843084879),(1337,6604483882421530288210),(1338,1126033512673779925),(1339,66526292623385),(1340,106115422748829),(1341,4612231017210325770269),(1342,9224453029973129404618),(1343,8966198612941531087050),(1344,56219515242107884131262486),(1345,873795096142897298),(1346,6752057803121543561239),(1347,16617195862012337906097615151594356742),(1348,9039454100151123853394),(1349,1117015865373171770),(1350,38689869474259875979255870),(1351,65288746488181016082055303),(1352,391847254186729489),(1353,116006597615641),(1354,1053965470590263392),(1355,3468397731017618800654),(1356,481935193277063238),(1357,1049465169229701254),(1358,75263601840979988619952188),(1359,1085473625619144864),(1360,1085495617328259232),(1361,36876591452328370553708631),(1362,481935193277063182),(1363,1085496718383251629),(1364,136905372786904),(1365,68725584314397),(1366,137454054776993),(1367,517964540790104138),(1368,544757697290793403921059741836),(1369,1085494518957547718),(1370,9039909001651069100186),(1371,8892344074404938121361),(1372,132506990485703),(1373,74962366992199753001500882),(1374,35667370358692378021806087),(1375,1094504467595583690),(1376,1089999768120082543),(1377,1818747),(1378,8560081976655523029137),(1379,127008761258150),(1380,128658296504431),(1381,136355885252797),(1382,1089975025887764626),(1383,75566792792319196128297106),(1384,1126003273486278795),(1385,4929207432910592668744105266987142),(1386,596756016009306079611418329248),(1387,15772401851),(1388,1085496168560591049),(1389,8302030245248871440545),(1390,876498424405501562999670620242),(1391,3210089287283032399889),(1392,133603213631654),(1393,4243192539750297198647),(1394,1121529364297031849),(1395,9187505488733100589209),(1396,136905372664009),(1397,8892389116998885998797),(1398,75566792796825545340256426),(1399,136903694917813),(1400,8228090130622240235674),(1401,134706416484541),(1402,75264561576132710451806408),(1403,132502963167313),(1404,14564253847),(1405,136905506881717),(1406,4722803382617142657056),(1407,2048224),(1408,6752310025041842798618),(1409,127005875183751),(1410,9224466514930870706330),(1411,1121529911972421813),(1412,106115422879917),(1413,1917051),(1414,75264192109764900800970802),(1415,517963990832963654),(1416,9224218816399394660499),(1417,1126034609567867034),(1418,75567051298965848499888340),(1419,409875398806396960),(1420,900812295659192457),(1421,1117027411990945952),(1422,1085481872359006368),(1423,1094477525197996179),(1424,6604483882421463040082),(1425,614091407615175588478832771220),(1426,136905574113449),(1427,4243233078744013488178),(1428,3948017612972643278877),(1429,619043469044415206315850285190),(1430,4353827965996922167366),(1431,3357663239872708845585),(1432,596757225045801650684908077250),(1433,1121528813870399686),(1434,9187568541327712329888),(1435,134706416525492),(1436,1121529363693248692),(1437,136904768463029),(1438,37783396492999086156800060),(1439,74962293200719305290121384),(1440,614091710584585833374241366214),(1441,12215124031),(1442,819708464737247286),(1443,128655075172406),(1444,4612122917624928018464),(1445,1126003273486254219),(1446,1116992773347090489),(1447,1126029112009703578),(1448,1094503917571219669),(1449,1094503917571096746),(1450,564568668109027014758045581457),(1451,1058452577677959344),(1452,38689795484596856615600145),(1453,51384586785435164030238752),(1454,14942272563556993163270),(1455,8412728729037172129949),(1456,4722659250934311682077),(1457,1126002723327918234),(1458,131953610055734),(1459,96768164503687),(1460,6863008500583537836054),(1461,132502762373262),(1462,14564352146),(1463,1121529913046163637),(1464,127005405561001),(1465,1053944578527314058),(1466,1053944579198648486),(1467,616566986015765833424005963970),(1468,132502292406414),(1469,127558852821161),(1470,8892389111500186714283),(1471,14564253839),(1472,8892357570358467231912),(1473,1126003273486385299),(1474,544755278406032920444406988938),(1475,999899180485656630),(1476,8892326058356624605360),(1477,409861653098897422),(1478,7158160950600714543242),(1479,1117025214578606253),(1480,453136230334535913870138818642),(1481,1008921229120831632),(1482,864795044317855900),(1483,864795044317896860),(1484,873796744135131270),(1485,75566829861463123251609746),(1486,9224462010781151740043),(1487,4612194960923368357905),(1488,15503646870),(1489,564559297457987292908827525254),(1490,1085495065357689003),(1491,75564136312516954435280947),(1492,5030513005691547397458282919886880),(1493,1982587),(1494,1876088),(1495,132504104689837),(1496,35667554925223303713710118),(1497,8855495625550381531290),(1498,127008760782983),(1499,72846193324476700395323568),(1500,1121528813870399654),(1501,36876591452328371157786674),(1502,1121528814205796553),(1503,1126036812416835810),(1504,123151208529952),(1505,508960090113040416),(1506,48384350765111),(1507,131950053392449),(1508,102265051004955),(1509,1080966175620202523),(1510,9224457533572756381866),(1511,12214788186),(1512,75564800543959785789390982),(1513,1089970077414260850),(1514,1026926829993599111),(1515,68915929924028158407221394),(1516,70729134154481967786213514),(1517,9224218816401341038769),(1518,837768498281513018),(1519,98967590600794),(1520,914281307998511130),(1521,16108011631),(1522,4612194984015260254237),(1523,1026919682899542184),(1524,619038935351226216774823674024),(1525,12483739711),(1526,9224245838549129494698),(1527,9224245838549129494701),(1528,4280162600086766542898),(1529,34156102417216049057505294),(1530,864790096045736000),(1531,8892204436974879334546),(1532,864754356481318976),(1533,1085496168627437740),(1534,75566866831521260630401195),(1535,864749957629435968),(1536,1126002723126616218),(1537,72846193216376564033650855),(1538,127008760971398),(1539,1094503917571063974),(1540,1035933472713662528),(1541,1094503917638443174),(1542,837764649587949706),(1543,1126002722790916238),(1544,131951059804241),(1545,1089995916675727502),(1546,8523422689434434756791),(1547,100617126486155),(1548,619038935314314707081465405594),(1549,72846340947976033335263408),(1550,129207784398986),(1551,1089950282781990928),(1552,684626316519522336),(1553,8302034751048058667164),(1554,819711762869313590),(1555,106115422920864),(1556,878308042290372780),(1557,126458870489184),(1558,1126029114627145915),(1559,14832705692),(1560,6899906541816393212043),(1561,8892389116999019921579),(1562,129204428611723),(1563,127008761053319),(1564,11342585991),(1565,93469830946951),(1566,5071196683164505292992440641339526),(1567,8412728724089973784721),(1568,11812397191),(1569,127006613627056),(1570,106664910258342),(1571,1062978720112394410),(1572,1126032413766205613),(1573,1121530463741853863),(1574,100617260769451),(1575,9039909001650465210507),(1576,616566985757479887895810031776),(1577,134705611301043),(1578,65289410570967669760229521),(1579,1085496168560730313),(1580,1121528814205984944),(1581,596756016009306079611686912194),(1582,6899884019420209848474),(1583,36876591447815424607707186),(1584,8892357580805304238225),(1585,9261369030620455633052),(1586,1117024664621359272),(1587,136904701657257),(1588,1040455770079281294),(1589,116562394153159),(1590,6862999541770311876754),(1591,136904701575369),(1592,72846525446946367144100034),(1593,68917073752787108832157841),(1594,1117024664621293736),(1595,128655746359360),(1596,136354475475033),(1597,12953395360),(1598,131955691233424),(1599,134702456807590),(1600,619028659481759492425294889094),(1601,6862612176670040522774),(1602,1053965468308422745),(1603,8929233021562488823895),(1604,4612231017210325729309),(1605,72846193283931657754509480),(1606,11812520075),(1607,1089973376687440038),(1608,837749804301860987),(1609,1121530463943221474),(1610,5792966772361025167496),(1611,15637749902),(1612,4612235521361185701980),(1613,8634098642579342327975),(1614,75565021909394467344015494),(1615,105565330784319),(1616,7121262966551994310710),(1617,9224430497679931949226),(1618,8486078801736826011710),(1619,7969808679346547925128),(1620,106115020071065),(1621,106114214731921),(1622,517963990832963606),(1623,132506923147406),(1624,4612235521359776063548),(1625,4501523517975896342554),(1626,4722929486155488034848),(1627,4464548966684519170080),(1628,4722915986902753075262),(1629,9224430480085597937803),(1630,132504104640691),(1631,4612122919273658318877),(1632,4612217505313006010430),(1633,1094478076094898346),(1634,9224489063168194543794),(1635,37783433413509929845137437),(1636,100616723611783),(1637,554640662471487170416713400349),(1638,16107184225),(1639,1067481767030948006),(1640,132504104689821),(1641,824256598545416326),(1642,105561371181115),(1643,14027415690),(1644,9150679563924799938729),(1645,56825306493165181198278796),(1646,8670974116327983480970),(1647,16779141349),(1648,106114684657806),(1649,16175112368),(1650,126452159406151),(1651,1058448727910523015),(1652,12282093703),(1653,563013181447528477),(1654,1121530463741468839),(1655,9224466535820987424915),(1656,4575274472070785400911),(1657,873795095136190603),(1658,138004951490731),(1659,9150666051479267508390),(1660,1126034063570518237),(1661,136905574195431),(1662,1008885488952279121),(1663,7158160950600714502278),(1664,100617462005907),(1665,1053967119656853683),(1666,133602945179814),(1667,9224453029973129003178),(1668,1026926829993599118),(1669,9224430485583827255443),(1670,1116991675178483832),(1671,133049028091990),(1672,1085496168627699853),(1673,137454054678689),(1674,85772310077578),(1678,10470252679),(1679,129204428841126),(1680,124806650757288),(1681,9150666051479267631272),(1682,8412557571359201657000),(1683,1026919682631073959),(1684,8412526040113757872262),(1685,12953542829),(1686,37783285803524145237581886),(1687,1090003059340124272),(1688,72544182816115778732548125),(1689,1116978477884440669),(1690,4746470121423339370177796216602652),(1691,14965915711),(1692,106115489947815),(1693,9224241334399477915815),(1694,109413689245831),(1696,133603213631623),(1697,8412557571358731862166),(1698,1090000867431104699),(1699,12953551017),(1700,75566534713545849337888924),(1701,137455598461123),(1702,1062978719843836074),(1703,1126002723126591549),(1704,4464630029828476837910),(1705,9187491977930661314694),(1706,1103498469489172659),(1707,1126002723126616203),(1708,103915460018315),(1709,9224214310602354802835),(1710,846779546565165203),(1711,1058470169796722827),(1712,9224453029973129044138),(1713,15503646898),(1714,8523422685585472848022),(1716,136905439903924),(1717,127006546411689),(1718,9224430507021686661254),(1719,136905439895721),(1720,1058472918978617513),(1721,123708011577497),(1723,1053941280395296874),(1724,12282306710),(1725,409871000759697425),(1726,1126003273486409875),(1727,1026919682631098536),(1728,74962366960670154341843112),(1729,98967590600782),(1730,1085473624478261383),(1731,549472143847800858),(1732,10469466139),(1733,68917073752772812697968785),(1734,123152483745867),(1735,423370804257071129),(1736,69518842897454580157906970),(1737,481935743771074619),(1738,10200997911),(1739,517946396499173398),(1740,1008905284121591904),(1741,544755279439118145865691332752),(1742,8633913992795328405639),(1743,837755298705260571),(1744,579425458483194357151037718695),(1745,102264782405655),(1746,12215058455),(1747,123154966257689),(1748,58337017233056073467568161),(1749,1035926881885814886),(1750,544998782938046489),(1752,549472143847866394),(1753,8966176069101918019757),(1754,4722659250934311747609),(1755,576496490458308633),(1756,1008892084880941089),(1757,4722915986902753198139),(1758,16241319991),(1759,114910240563337),(1760,16711983320),(1761,579425455678879381446652977166),(1762,8302030247994227081244),(1763,837769598330101899),(1764,1035911484024561697),(1765,1099011913835569335),(1766,106115489857681),(1767,123708011675793),(1768,106114483200145),(1769,436899195794989070),(1770,8744783633163631526082),(1771,78621188775968),(1772,75566608356406405606252714),(1773,98967925956694),(1774,1013424276105830489),(1775,837770148085809267),(1776,9224218816401206624403),(1777,136355683164247),(1778,9150666051479267491982),(1779,842259452384034902),(1780,6973711533059362496566),(1781,1067478468093370536),(1782,129207850950711),(1783,13691871375),(1785,1126029114626932875),(1786,102816149545099),(1787,127008760971407),(1788,4501523500931586908202),(1789,797205857883873312),(1790,136905574064281),(1791,8892384613396708196523),(1792,1121529913650503849),(1793,562985691509096480),(1794,596758131924678838390158278832),(1795,563013179299782685),(1796,75264524655624065786445995),(1797,132503232192598),(1798,616563056637872157411526312093),(1799,1094503917570801798),(1800,1126029113016328365),(1801,9187568551774012203175),(1802,12282364039),(1803,564568668182813981154997411985),(1804,4612231018861271253048),(1805,1099011915513651410),(1806,106664910258345),(1807,563012080190840849),(1808,16644980855),(1809,1085494517279621265),(1810,127006613626929),(1812,616563056637872164009267445920),(1813,1004406083547275403),(1814,5050916747325275241643025536123037),(1816,8929043849485605928986),(1817,75564948117910726198395034),(1818,67404698835511979269128346),(1819,1067475719784079514),(1820,127008761110662),(1821,64877494820886),(1822,3288653839),(1823,119302850756663),(1824,977344347165614135),(1825,133053121749079),(1826,62871559003796005113151628),(1827,702630266581557309),(1828,14564352155),(1829,75566534560422910170972302),(1830,47832514355250),(1831,1121528813870096557),(1832,819740902410608672),(1833,136349106495504),(1834,819702966171992078),(1835,131948845293658),(1836,16107036779),(1837,9187527987483609186358),(1838,1491007),(1839,1121523314097201318),(1840,1080987064529297504),(1841,126456051982423),(1842,1049461873043996824),(1843,95119165497486),(1844,102815948218510),(1845,2596388618048186549767325765558304),(1846,16242262139),(1847,2596440612436604687426138247790617),(1848,1053965466362183771),(1849,71335294353921087464898728),(1851,9187347847351838892209),(1852,1026921332435419304),(1853,79171347521552),(1854,1080949679992610877),(1855,131951865233435),(1856,75566276283484032883556506),(1857,133049296576598),(1858,37783396267791063751852061),(1859,68916999808162835327156380),(1860,6862837363796221280272),(1861,1121528814003601498),(1862,1089933785946128398),(1863,133051376918556),(1864,1007675),(1865,1089998115900416169),(1866,1116992773615968284),(1867,12214550551),(1868,9664684048),(1869,1094501715594895529),(1870,15571148995),(1871,6715051742027816812576),(1872,136905372786777),(1873,136347697217627),(1874,1080962878159519856),(1875,74959156740739995114332192),(1876,8966122025356365021322),(1877,1121530463137849511),(1878,8966122025356365111451),(1879,8670987650767372263578),(1880,67404514305009850864844948),(1881,1103507265045233832),(1882,12483518599),(1883,819702966171992090),(1884,837769592356388891),(1885,66498483964537087903039633),(1886,136905372663977),(1887,534850549461091679044518412422),(1888,62871559003799853940744332),(1889,873798942822842502),(1890,7969817691493806317718),(1891,8255135822),(1892,1085494517749383337),(1893,49482385825851),(1894,67404772626995722361127058),(1895,8966135555946456694937),(1896,409875399209050141),(1897,9187451442787652133043),(1898,73148240181321486027882666),(1899,8634085101539662078048),(1900,16107135088),(1901,1080992561818869838),(1902,6973711527561803710492),(1903,6973711527561804357718),(1904,136903694721205),(1905,1116992768381034553),(1906,1116978476005138460),(1907,7969952794534623781000),(1908,15436529783),(1909,4169401059855294529565),(1910,810742502202245148),(1911,16242229367),(1912,1008908577555087382),(1913,1085496168627544240),(1914,128649974784093),(1915,1121529914053157045),(1916,9224430507024706805930),(1918,436899197472923677),(1919,1121528813870252141),(1920,136905507012789),(1921,7084067686645966045206),(1922,1121529913449144499),(1923,864776896872185889),(1924,302093037140544497380322107442),(1925,7084252339178893434944),(1926,1085495066498539680),(1927,1126034063570518211),(1928,864793391291850816),(1929,8965991418767879520390),(1930,1026919682966642856),(1931,1049464069583937707),(1932,73148424621736776397291639),(1933,126456051982451),(1934,15704481907),(1935,75566829870479118196637864),(1937,8892353066758370107560),(1938,136351656632410),(1939,85771571437601),(1940,136355146326136),(1941,9224466536920633409704),(1942,1094498969231794357),(1943,136351656673399),(1944,3579024168759035404305),(1945,132504104411281),(1946,1053968764628787306),(1947,8966176092743833985205),(1948,111608014168081),(1949,16241352763),(1950,16241868923),(1951,1116994974384054330),(1952,869297544232149145),(1953,71032619992488436382892188),(1954,106115422855328),(1955,126452226809958),(1957,16643973198),(1958,873798944970449034),(1959,8264979093723850334240),(1960,70727916309038398219673632),(1961,69519949702101203431981085),(1962,869297544030847121),(1963,409861652897472526),(1964,105563317608481),(1965,102266796204086),(1966,85772108308513),(1967,8855274886490034012174),(1969,810742502202146832),(1970,1094503917571096749),(1971,56220806680826231355064352),(1973,83571206004825),(1974,409875398806208537),(1976,106114214764689),(1977,1035877398157582407),(1978,85772108529726),(1979,83572548182049),(1980,15436013658),(1981,126452159668311),(1982,16643973210),(1983,136349911801884),(1984,136355548946544),(1985,1089975026156232870),(1988,864726316786909206),(1989,810746350761476216),(1990,132504104444049),(1991,102259816136726),(1992,8633913954306984509462),(1993,8965959893569615552647),(1995,4612194978517702271008),(1996,132506721984685),(1997,12483264539),(1998,136355684073591),(2003,1117025764601946224),(2004,1090003066655006832),(2005,133056342974542),(2006,3579078211954563874838),(2007,12483256398),(2008,8892384612846214152361),(2009,1085496168560468137),(2010,68915893012527261007716505),(2011,102258473934875),(2012,106114483224733),(2014,58337017233059922631131160),(2016,75264561576132708438302900),(2017,1116994972370542650),(2018,69518547749554899504316442),(2019,702613222875987990),(2020,1040455770616176806),(2021,1040455771018895529),(2022,8855000164164052926524),(2023,126454307151900),(2024,837753100084912186),(2025,702645111263797276),(2026,4612231017210728382493),(2027,534850550014494001255939178630),(2028,4612231017210325721117),(2029,702629717698109467),(2030,837755300987248698),(2031,83572548124705),(2032,85772108693537),(2034,85770228736025),(2036,9150454359204419666040),(2037,8929093430319905046642),(2038,564568668182777957857818312857),(2039,596756016009306079610210091161),(2041,4169428079254035374094),(2042,70729023199263308676300858),(2043,1040456870329155752),(2044,1053925883809448025),(2045,1058448729051627689),(2046,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cca66accd50e1d 0x5b47834d179e16 0x346e0b6872e9a33 0x1cba69fc16d0e75) (w 0x276639e873313b2 0x33526b3c16d0d8d 0x17744a84d7582da 0x36be75187a692a3)) (q (w 0x2cb63978c091659 0x19226f8c0711029 0x305a713c6290a7e 0x1b8c3954c17846a) (w 0x2d265a487e49c5f 0x8d473ac1b9043d 0x2e3e2968b8e9d47 0x1c525a5cb4b1901))) (q (q (w 0x27b2640c7210a86 0x302439740b5816a 0x26f64de87ca93db 0xf6a741ce830f2d) (w 0x150c3bd4efb8166 0xf624dec9bd0a7e 0x2c46774f078166 0x3c2e0b6873099df)) (q (w 0x1a12790c2d11b0d 0x21940064f4982ca 0x13142ab4f619a12 0x5644d54f698986) (w 0x77c6a785e49edf 0x3e1611f8d7e9a9f 0x33da61ec1a31879 0x30f20d0c1970342)))) (q (q (q (w 0x13a452e4c3d833a 0x1f043b183329f0f 0x3e7e06a8d969f2b 0xc7418d80131735) (w 0x291e18a8a469f43 0x180a7d1c59f0e09 0x244437846038246 0x184430487e09223)) (q (w 0x1e0c23a87a89f4b 0x3f6c3d44fbb8fb6 0xdbe1bd836e9f7f 0x3f6e72c853d0fa9) (w 0x156a7e6cfcd0f41 0x22d43a24fe3999e 0x1cfc35187330e7a 0x3f1e0918fc6916b))) (q (q (w 0x1f7a4d8c1231361 0x1f47f3c6090c16 0x194a7f8c1230c0a 0x19927ffc16902be) (w 0x48c3f9815500d6 0x278a3f9c1231906 0x1ac33a49e38246 0x3ddc6d3868a9907)) (q (w 0x1dcc23887709b4f 0x346e68d877288e3 0x1ebc7bbc16d0e79 0x400e0b68732a003) (w 0x59434550058f32 0x1aaa803cf590e6a 0x56c340500982be 0x59433b500b8d46))))) (q (q (q (q (w 0x11f6091847ca01b 0x3f32243c123090d 0x1f627e6c73305a2 0x5943964fa39f46) (w 0x48c17989d4a01f 0x404623a873c93ab 0x27f2809c0d111e1 0x37ec2ad50158b1a)) (q (w 0x1cbc2a0873ca02f 0x1e842a08770a033 0x8ec0e28fe2a037 0x261e1bf8986a03b) (w 0x407e39785430e75 0x1dc4810c5430f3d 0x1dcc23a87aea047 0xdec7088986a04b))) (q (q (w 0x39647ed877aa04f 0x3f6e1de84a69cb3 0x1cfa6ddc1231b75 0xc2a814c60b0c1e) (w 0x5a46bd502b928a 0x3e967d287e6a05b 0x4032817c1230911 0x3b5c3d8500d82be)) (q (w 0x1dc41d687a29daf 0x110e0918442a063 0x40ce39781690cc1 0x346668c8db90e69) (w 0x36e63b985410f5d 0x54281ac1c516f1 0x8ec71141518246 0x40e60658150a06f)))) (q (q (q (w 0x25fa81dc5d913c5 0x18443be497f8246 0x62c7ed503d8f02 0x40fe0bf8dcc9fb7) (w 0x1d12820c4750ebd 0x185644e87e70c2a 0x1e0a44ed00d2015 0x26343ed4e479c8e)) (q (w 0x1aec0af8744a017 0x3a1674286faa01b 0x180a821c2a50d11 0x3f9c7d250459616) (w 0x1a9c0ad86849f4b 0x1e0c80586baa08f 0x1c2c08689fea017 0x412609186990d72))) (q (q (w 0x412e3d4860f0e65 0x1df2826caab0d4d 0x25aa827cedb1932 0x3ec2828c25b03d2) (w 0x2b445954fb1834e 0xb2482882c69657 0x414e7b48a5aa0a3 0x2a0a5b3c1c716cd)) (q (w 0x415608e811b0332 0x6620a9c12302a5 0x330c58280550236 0x1c3c0b6871aa0af) (w 0x1dcc3068782a0b3 0x417608d819ca0b7 0x1e0c3bd8edb0a11 0x19c0a9505f9cb2)))))) (q (q (q (q (q (w 0x397e0de8e5ea0c3 0x20b408d81990589 0x2cae5688b2b20c7 0x1b2a82ec11d20b9) (w 0x418a832c11d0236 0x7bc0065063823a 0x41a60848152a0cf 0x2f1e8148bc70e89)) (q (w 0x2fb2814c1f30331 0x41ae17d8227059a 0x265231fc2db0c7d 0x39843db506d82d2) (w 0x1ac32c4ccd999a 0x27fe09189fe9cc3 0x20da4d4c1231351 0x57c35748378246))) (q (q (w 0x41ae83582fea0df 0x1bf2838c16d0f69 0x1754344507382da 0x265432b50758d26) (w 0x3e161228f84a0ef 0x1cba83cc4f50aad 0x330a83dc1231002 0xa4283ecb0500aa)) (q (w 0xf047ff41cf839e 0x1e0283fc159094e 0x16943f1492f925e 0x166438550818b3e) (w 0x1f62840d0810e12 0x1f6a841c7810a82 0x1222842c7830a82 0x48c2228123071a)))) (q (q (q (w 0x5560918154871b 0x53a1ffc12307fd 0x48c0ab414f8246 0x1116091844482af) (w 0x1012201c1230805 0x48c20044058246 0x111e09184468803 0xe721cdc1230735)) (q (w 0x48c1cc439d8246 0x122609188008733 0x1192400c123145d 0x48c4b444658246) (w 0x2666091899892d3 0x1fa2517c1231461 0x48c17547e98246 0x28c60918cbe85d7))) (q (q (w 0x29ba0b8c12302e1 0x48c6604a6f8246 0x20be091882e997f 0x2a3265bc123196d) (w 0x48c6c74a8d8246 0x34b60918d2c9983 0x2872528c12314a1 0x48c7354a1d8246)) (q (w 0xdd609183749b1f 0x39ba4d3c123134d 0x48c4014e6b8246 0x228609188a09007) (w 0x38ea54bc123152d 0x48c03e4e3b8246 0x48e09189d880fb 0x32324eccd791a85))))) (q (q (q (q (w 0xa41124e6f83b2 0x421e12f828b0336 0x2212664c0291991 0x18343f24d599ab2) (w 0x1d0430787e4a113 0x42362f8895ea117 0x62434b85f108f5 0x1dfc0c5867100d6)) (q (w 0x5643f2860f0e82 0x423434b508f8f26 0x2cd4254508d885e 0x1d043c9908d2123) (w 0x1e9408687e50c1e 0x10bc4ce508da11e 0x423c8469091024e 0x42363f2860f0e82))) (q (q (w 0x212445589d317a5 0x423435b8183211f 0x42363f2860f0e82 0x422a847d08f2115) (w 0x1e92845d08f0306 0xf0433885f11eae 0x422e846908b0d6e 0x422a847c10b02a5)) (q (w 0x42341e0867100d6 0x2ce475e508b8efe 0x42360d48b3989ea 0x12d2787c31d1e1d) (w 0x1cea848c52b19f6 0x17bc2f689ed0996 0x19d40b98c208997 0x8ec265860f0d36)))) (q (q (q (w 0x8e4255842f0be2 0x156c50d855709c6 0x15ec326893d2122 0x1cc20b9cf0f118a) (w 0xffa265c7970c1e 0x2cb2462c5ed19ca 0x8e426588c50c1e 0x17b425a852b0ab6)) (q (w 0x130449e864d080e 0x5cc1e58f0f19f6 0x23166d2840082e7 0x3086386860f0de1) (w 0x4246340860f0d35 0x424e3e9860f0e75 0x1aa20b9c1730c4d 0x1e1456a81831556))) (q (q (w 0x42563c587970e9a 0xc1424f82110ab5 0x3e2a84bc23f0616 0x73c2c0509984ae) (w 0x13d484b9099039f 0x231284bc5ad0b7a 0x10bc20388c58bda 0x42542ed84b5212e)) (q (w 0x129284ac1730c0a 0x2262550c6051542 0x127c11c8cbd1916 0x236c2de84f51542) (w 0x12d484a83cb0b02 0x2a8667d81730bb6 0x2cce59983171f0d 0x322e18e84c10c99))))))) (q (q (q (q (q (q (w 0x3e1e3e4860f0e71 0x42563b6860f0e59 0x17b484dc0d50805 0x427e117862ca13b) (w 0x1bc40e7825712d6 0x27b42de84f5213a 0x425432684cb080e 0x183c21786811f0e)) (q (w 0xf2c20050a1896a 0x2ccc1b58948a147 0x428450d85250e5e 0x17bc2f5860f0e7a) (w 0x4254326904b0bb6 0x8bc37649499f0e 0x427438681cf04ae 0x33ec27a84b519ca))) (q (q (w 0x176c26584070b7a 0x73a850c42f0d36 0x36847f150a584ae 0x13a437684b5214a) (w 0x42542ae8a270c5a 0x25242ed864d2142 0x17745508f87212a 0x8d4376417382e6)) (q (w 0x24f460d85570a62 0x2fd24a4c76d0c9a 0x2fec11c8bfb046a 0x1934464893c9543) (w 0x183c5508f99212a 0x163426385db1292 0x34824a4c1730b72 0x2fec2c68a5d046a)))) (q (q (q (w 0x24f446481730b72 0x16e42638e9d0c9a 0x427443148c982e6 0x360c0cb8339051e) (w 0x1a3c008800d12d6 0x8d436780071b56 0x24f460d85570a62 0x14c621784070c9a)) (q (w 0x28e4347c4930c0d 0x552298c5310646 0x23242984a399b4a 0x5cc2dc858d098e) (w 0x1a3c2ae45319292 0xc6484a85231f0a 0x25242988b77063a 0x5cc263858d0b72))) (q (q (w 0x14b42c68cdc82e7 0x193402c8627001e 0x128c25483b51916 0x25aa298c5db1b82) (w 0x1642c1858d0a5a 0xc7418d83231e1e 0x2bec739468f8bb6 0xccc295855b047e)) (q (w 0x344c250868f15d2 0x3af46e085db0a62 0x1a3e11f862c8a63 0x2326313858d1e3d) (w 0x232425a90151a41 0x193462d86050d1e 0x156c10883048d1f 0x125c1854949847e))))) (q (q (q (q (w 0x2524303823f1543 0x3af4787858d0366 0x4644ca801498b7 0x1d4438981590316) (w 0x316c30285dd0946 0x2400780130e92 0x3af46e085f10d1e 0x1932298c1730a62)) (q (w 0x14c40b98dc1212a 0x163484f8d208d1f 0x316c84f88c898b7 0x425434785c109ea) (w 0x316e0b98dc10a62 0x1cba6d0c339073d 0x2852739c7830c1e 0x189c84984e30956))) (q (q (w 0x17b462d89fd0b76 0x14c473984cb0bde 0x1a3c250860502e6 0x17b44eb417382e6) (w 0x2382298c3390bde 0x5ce84581730b16 0x1814233853112b9 0x1cf44c686a28a63)) (q (w 0x1a3e739900b0c1e 0x41e428d8afb1a41 0x18141c2837b204e 0x2384347904a91c3) (w 0x39cc84984490a62 0x162c6ea45318996 0x14c2470c5bb0aae 0x2d7c47084e309d2)))) (q (q (q (w 0x422c247848d15d2 0x14c67c3909502e6 0x17bc2f689d712b9 0x275e298860691c3) (w 0x183c7dd8fbf0e55 0x1c3c594872e942b 0x2854594c73d0d46 0x2d7c4eb85db0bba)) (q (w 0x42540b984492116 0x1f6a4ebd04b1f0e 0x2ba44eb4a158c1e 0x176c2ee8b2893af) (w 0x11245af904b0c0e 0x3e1c84a842b2116 0x2ca629889d702e6 0x12d4852909d1841))) (q (q (w 0x8bc37686070bb6 0x39cc19c9091080e 0x2ca430784cb2126 0x2e242ab84f50b72) (w 0x10bc49e83851436 0x42540b9908b13ae 0x2382298c5311f0e 0x16ec27190930bb6)) (q (w 0x424c19c868f0b16 0x2d7c7398a610996 0x14c41dd84990c9a 0x5cc224908b2096) (w 0x552298cf87212a 0x60c45545bb8196 0x14d411c855a8d1f 0x176c0b985311292)))))) (q (q (q (q (q (w 0x37040d9864d2116 0x16fc2c58afb1d7a 0x2b6c18548e1a116 0x162c470823f130e) (w 0x422c0b985310b7e 0x14b4531855a91c3 0x8fc530895d096a 0x370475e8afb1e56)) (q (w 0x5cc845853111c2 0x252445584669293 0x3cac11f8987155a 0x2bec75e8dc111c2) (w 0x22ae84581730a62 0x5cc455848d0c0d 0x16041e588c491c3 0xc1c203885704de))) (q (q (w 0xb840d94581829a 0xc1c11f858116be 0x12d42dc90970616 0x3da44248a5b131e) (w 0x14c447085db0bba 0x10bc24d842b2116 0x5ce0b988ab0932 0x100a24cc02b0395)) (q (w 0x1b6c38a449b8672 0x27da2c0c6a70d0a 0x2bbc5f3852d06c2 0x15741c08c1b127a) (w 0x13a46b78c591d3a 0x344a455cce31286 0x7a4184855b0bc2 0x3672462c203040e)))) (q (q (q (w 0xac11088c51702 0x289c4558ce30396 0x23145c081fa91c3 0x289c4708c8d043e) (w 0x127c2df48c599c6 0x153c02c48e196fa 0x12542df4949876a 0x275e5bb85c2930f)) (q (w 0xb9c13b898711c1 0x7d444c830b0306 0x23860b98561118a 0x884015908d0395) (w 0x158445588e1043e 0x260411048e182e6 0x7b42ac8981843e 0x22ac46288e10a5a))) (q (q (w 0x4132455c1730ac2 0x1e0c3b888c5879e 0x370c3c748e18ede 0xdac3824a5b86d6) (w 0x2c1358cd294c7 0x22ac4958ce900ea 0x8e45f388991a56 0x423446d818b0312)) (q (w 0x14ac2f04aad8ac2 0x181c00983330ab6 0x261c0738425093e 0x9dc14881c30b7e) (w 0x32f44a188ab1f06 0x236c0c482391132 0x5444788d9e95b7 0x158456d8aac9653))))) (q (q (q (q (w 0xb5c44c4aad82e6 0x6fc073801115b7 0x236c6928291051e 0x3a025c0cbaf15ca) (w 0x8e4455411f823e 0x5cc2b08aad1702 0x182c37648ab8312 0x33ac3c84b819d4a)) (q (w 0x1c1c51987909843 0x316e30587a30d6a 0x56462d85f11ee9 0x316e0c488ab0306) (w 0x1e8a689c9a70ef9 0x7d46a44d319a62 0x35be6c586b69a93 0x20fa6cec05b0275))) (q (q (w 0x108431d4d9f8452 0x58c0aa441d883a 0x4344ff442180d6 0x370e084815093ff) (w 0xbf26eac06702a9 0x19c2444e819c4a 0x3e1606589a69eeb 0x1f927cccc7f0b7d)) (q (w 0x94c805c7271356 0x1d94621828f044e 0x409e6de8709038a 0x10ac5d080310681) (w 0x3012826c9f31cbe 0x332484380531a8a 0x323c100820d1166 0x7145d08c43051e)))) (q (q (q (w 0x409c8268bd31a8b 0x409e6de87090eca 0x310c7cc822d17a5 0x1a5c338842f13e6) (w 0x714813816502d2 0x409e6de87090eca 0x310c06584210c5d 0x1c242fd87651742)) (q (w 0x211c34b877f1b7a 0x36f438490270e82 0x129a813ce211dde 0x113c3f250799712) (w 0x40bc81387b32117 0x1f741d9816b0bda 0x1e9481387b31552 0xd821d9ceef0ce2))) (q (q (w 0x38c5cc8c0503ee 0x7144598ba1051e 0x3bbc6de87090eca 0x42767cc8c8ea12f) (w 0x1adc4c289b51f69 0x5640b681610e82 0x1c2481387b30f86 0x3ed62fd81551b7a)) (q (w 0xecc7da8067212d 0x409c64383f9080e 0x113481743b39bc6 0x32c24443a38746) (w 0x321e70982908913 0x3bbc0e28c152139 0xc1c0ac8464982b 0x1f0c621862f10ea)))))))) (q (q (q (q (q (q (q (w 0x1d0481387b30eca 0x101c7778dbd0e12 0x1d943e18c149bc7 0x378c6de87090e82) (w 0x8ac68f4c159c42 0x8e46218eee9bc7 0x1d943a08c150fba 0x1e9260acdbd0e12)) (q (w 0x5b43c983b31692 0xece81387b3182a 0x33ea5a4cdd51165 0x2c0734c1598fe) (w 0x26431a4fb58006 0x42460c409987c2 0x7042768ac487c3 0x286c106897c958b))) (q (q (w 0x425e1d98602a04f 0x42763a0862f0615 0x427284fc11902ad 0x42760b6815902d6) (w 0x2d7a850c6110c05 0x50a7edc4a31fb6 0x2e2425250a7810a 0x55a5c4c2490782)) (q (w 0x184484b50a98212 0x2d0c5d587e30fba 0x1f8c3ee861100fa 0x3f6c49e877f0a7a) (w 0x42743d98a4b02b2 0x2e243ee87c30eca 0x5643b287c31fb6 0x19c25a1d09d0f66)))) (q (q (q (w 0x267434b8b4302c6 0x2d0e5d58602933b 0x31ea5c4c1190f49 0x5743174fdb82b2) (w 0x56418582f70d6e 0x32a41188bd28c5f 0xc2c18382090c5e 0x1d02317c99d02b2)) (q (w 0x2676338862f02d2 0x18bc3a0815f1add 0x1ecc3e1899d0eca 0x14f4301499da13a) (w 0x3e418f813a9adf 0x2c67940f581ea 0x4ec07d809481f3 0x59434b431f80be))) (q (q (w 0x18be3178741133a 0x180a4cec6e30f49 0x26242544cf39cda 0x211c03e50ab830e) (w 0x11062fb8440a15b 0x10142fb814b0245 0xce428081238bf6 0x97c05582ca8297)) (q (w 0xcd44588c08a15f 0x42ce0b18680a163 0xf3c20250b58cb6 0x181412f8d5aa16f) (w 0x1cfc1d8865a9ab7 0x7d47fd8ea30466 0xe7c1ce836b0e7a 0x205c179870f0bfe))))) (q (q (q (q (w 0x42c40ec8c429ff7 0x48a858c72d1812 0x42c47fd80671016 0x2b843a08731079e) (w 0xbcc38788170372 0xe6a091c7330e5e 0x1d125ffc3b117fe 0x1a8a7fdc6a31482)) (q (w 0xbcc387811d1482 0x2fd46188ffaa163 0x89414582c31256 0xbcc38781f3102e) (w 0x8bc5f9873e9ff7 0xb7c161828b043e 0x29043518c3117ea 0x3fec03380710cb6))) (q (q (w 0x205c3a287332162 0xbcc38781f30246 0x47462e8bf497e7 0x3176179870f1862) (w 0x349410f8cbb0449 0x32ee2ef81f30516 0xb2c0278c131235 0x2fcc39e85df1976)) (q (w 0x7cc09188170e72 0x15b25f9c2f30e1e 0x148c39e84ad17f2 0x17ec2fb80570e66) (w 0x9345d084b70e76 0x7cc3a08bf30522 0x304e40b82f30e1e 0x20cc39e8a410e65)))) (q (q (q (w 0x1d143518b970422 0x1cb46098c191696 0x2fcc1488d250006 0x48c39c881703e6) (w 0x2c9a5cbc2f30e1e 0x1ccc39e873117f2 0xa441268b970bbe 0x1d045f98ba10e76)) (q (w 0x2c9e179870f102e 0x1d14399845714a1 0xb3462e81090d46 0x177483e82610596) (w 0x1c3c2f881f3164e 0x48e091881705e6 0x2ac4b08d0b0969 0x2b8436381c50972))) (q (q (w 0x52a593c5dd1a82 0x1cc439e814b879e 0x71439d84b7183a 0x48c40b82f30e1e) (w 0x138439d4b978e82 0x202c39e83610296 0xbcc38780290062 0x2e5c3988cff0e82)) (q (w 0xbcc387872d164e 0x205a091c123102e 0xa4a0a5c1230522 0x48c0a58261172e) (w 0x1ccc40b82f30e1e 0x322435141238e5e 0xcd4202414b8e66 0x2c9e2ef8b4e902f)))))) (q (q (q (q (q (w 0x77c5a7c4ab0a19 0x2fce0e284e0972f 0x35225fcc5d10c05 0x304e3028c1d1c56) (w 0x2b4e302906315a5 0x25224f8c1c913e1 0x31642ac855b096e 0x13d42de4c5d8c0a)) (q (w 0xcd426c8c089977 0x33fe5738ebc9813 0x17040d48b371975 0x2cb265dc4f50ac2) (w 0x185429884e9079e 0x101c39987310bda 0x1012596cbc710a2 0x1cc429883cf0bda))) (q (q (w 0x185427489ed0e66 0x1652685c851178e 0x20ec0808429017e 0x32c06986810b7e) (w 0x2cb439884811a16 0x18545e385310ac2 0x2aac351483b90a2 0x185429883cf1076)) (q (w 0x1ccc3988bc70e8a 0x115c450483b90a2 0x2f1c30a8531165b 0x1ccc39885eb0e8a) (w 0x50a685c6a310a2 0x2cdc13b82791a22 0x1254246849316ee 0x14c42b085c10b7a)))) (q (q (q (w 0x342c59bcbc70c2a 0x20ec428872d0e72 0x1cb439c8b369a17 0x342c08686a31076) (w 0x32ca41dc8510e66 0x124c2e04b3786d6 0x38ae1b584469a17 0x61c14888c10201)) (q (w 0x1c3433a842f1bfa 0x28cc4ca80cb0d36 0x1aec0af815114aa 0x1ea43cb87830be2) (w 0x185441d860f10a2 0x10a432684a8830f 0x32c069869b02fa 0x18545748b5f0f2e))) (q (q (w 0x20ec30786190fc2 0x10a64288f87212a 0x1a6a460c15902a1 0x2ada7fdc42f14ae) (w 0x55c03586750302 0x3fec574842916be 0x42543c185f1030e 0x185430c87e11f0e)) (q (w 0x20ec30788510f2e 0x2ade6728404830f 0xf3c3f085ed13fa 0x2ada7fdc7a90f2e) (w 0x3ac255bc60f0bda 0x27cc3769027092e 0x2ad42ca83f1156e 0xf3c2b084291ff6))))) (q (q (q (q (w 0x185430c87e10a62 0x43435d81090f2e 0x1ea40c381190e56 0x61e41d860f10a2) (w 0x101c21784770d35 0x1ea430a8531030e 0x183c30c87e10f2e 0x14c20c3c8511076)) (q (w 0x4244265840708ee 0x21445e38615085e 0xdec1b84429a096 0x1c3c307872a9077) (w 0xf3c53786a2956b 0x214430a8bc70a62 0x183c53786ba956f 0x14c482583cf156e))) (q (q (w 0x2ade4288615178e 0x112455b8ad71569 0x132c21481870942 0x2ba45af4ab590a2) (w 0x61c2509095156a 0x2f1c21488511f0e 0x285439e4ab58c2a 0x263c2718a71142b)) (q (w 0x2aa48498e730996 0x14c47c381870942 0x18545e3842910a2 0x11e48494187956a) (w 0xe8473984cb131f 0x29a44fb4a7180ce 0x17ac53889fd0b0a 0x10a430a85310bda)))) (q (q (q (w 0x42545e381870776 0xf3c8254a7190a2 0x18545e3853114e2 0x263a538c4cb10a2) (w 0x18540338a7109d2 0x61c1d08e730996 0x32bc5f3498f978e 0x17042df85550b22)) (q (w 0x1c5d14a719d7a 0x2ade6578ab5801a 0x3e1c84a8a710c99 0x2f1c214898f030e) (w 0x2daa214c8510c2a 0x412a4c7c22f174a 0x29ac8494a719532 0x17bc2f684e309d2))) (q (q (w 0x39cc26586150a62 0x10a450a8851178e 0xe845388e7294d7 0x28562148a15030e) (w 0x285419c89f72125 0xeec214836114d6 0x14c42b09095030e 0x132c4288615178e)) (q (w 0x2c5c37841879ce6 0x184c39244298e1e 0x14c60058b848997 0x244230ac4e91d39) (w 0x1ac1cd4851969a 0x22ee4f688ba9223 0x365a157c24f055d 0x131c32649ed8536))))))) (q (q (q (q (q (q (w 0x29ae74e89f6942b 0x208c3ad4a7189d2 0x2d3617781229533 0x180a5c2c1870c05) (w 0x2ca438c4ba38b9e 0xde402c4b299f8e 0x31244de4ba58a36 0xbcc2e98602978f)) (q (w 0x39ce1178bee995f 0x180a7a3cf470fa5 0x3d2c3014f878b4e 0x1dc44f487829f8f) (w 0x40f681e8f4b1ff7 0x7760ee807b0445 0x1a9a81ecd372079 0x57c342904b9dce))) (q (q (w 0x434825506382ca 0x37c48181510d0a 0x418c0da81b90dee 0x744185872f03a6) (w 0x412c11981dca097 0x1dc469b8493092e 0x7763c08c7d0ede 0x88c62280671ca9)) (q (w 0x764185872f20c6 0x125c0ee81d503b6 0x7763b787490926 0x271a72ac1f520d5) (w 0x412e0e286f71dc6 0x1dc2831c1b517c6 0x2e8437b4ec79d8e 0x42463b780cb01be)))) (q (q (q (w 0x424e4fb834f09b1 0xd3c1a0802d1015 0xb6457644d789ae 0x42563028c271b06) (w 0x4254831d0630e5d 0x7d426b84df1162 0x424c25984970ede 0x2f8c72c874918ea)) (q (w 0x22c457186f689af 0x1c5484888170efe 0x12cc3bf83cf09ae 0x1d2463a90930956) (w 0x39647a5876f0ee2 0x24bc2b344d797c6 0x2afc255877f079e 0xf141c08379174a))) (q (q (w 0x7740de8c3f12de 0x17d472c8be309ae 0x1dc43bb87490c0a 0x77681e8f4b0ede) (w 0x412a26bcd370c05 0x3846b24817836a 0x7144e386f69163 0x27543c14abf836a)) (q (w 0x37c4ad86f6a097 0x3b8c39750918196 0x425608d82969dc7 0x28ca858ca330ded) (w 0x32519c6a702ba 0x357c4958f2d037a 0x2d4c1c58c1300a6 0x3062609c1f50966))))) (q (q (q (q (w 0x1ddc1198ce720ca 0x40cc83d4c1983ea 0x19c30289c51832 0x55a60cc1f5043e) (w 0x1dc460c86a7021a 0x32c5c84c1980ce 0x7146fb84ab1832 0x1dbc1e781f51166)) (q (w 0x42a45d34b918ee2 0x19c6fb84ab18be 0x7d43bf8f4b1016 0x1dbc37b80df0c0a) (w 0x2fb44dd9062974f 0x39640fa87770e92 0x418a60ccbe3037a 0x6f44958d8305ae))) (q (q (w 0x306660c821917c6 0x2e9c60c89df20c5 0x1dfc6d686851722 0x34dc3bb86051826) (w 0x3d2c3c0876f0ee2 0x40f45f18e590bea 0x278c0ac8ddc9723 0xf3c08c8151195a)) (q (w 0x37c3b889e39a6e 0x37dc6344ba78ede 0x8541c54c1999ee 0xa5c0c4800b0616) (w 0x1cbc14f824d0d0a 0x181440b8abf0512 0x37c7a587811a6e 0x30640da84b30ede)))) (q (q (q (w 0x1bdc5d3877f0966 0x2f8c72c85f503ba 0x205e5c88715207a 0x1dbc25989e30efd) (w 0x32c5d049e38ee2 0x71460c89e3157f 0x2f8c5c88715102e 0x77481e85f51cb2)) (q (w 0x358c12786f683bb 0x168c255856d049a 0x205e3b7877f079e 0x2e9c4f1c8e71749) (w 0x80448382930dee 0x89411180030062 0x205c6fb84e1180a 0x1c547d787710c0a))) (q (q (w 0x37c47c48178efe 0x205c0da81c50dee 0x1dfc2d187151a6e 0x182c3c148178ede) (w 0x241e52b868491f3 0x180a5c8c42b09f5 0x1df440b87ed11f2 0x1dfc2d18faf1a6e)) (q (w 0x23e43be48178ede 0x39642598be2974f 0x31a60f68e6698bf 0x36a67bcd090445) (w 0x2a443304d5f8486 0x1dbc69b8d831abe 0x37763b887150232 0xc1c17090471ecd)))))) (q (q (q (q (q (w 0x1dbc69b858d130e 0x3ee2733c81703ba 0x37742c08f4b8306 0x16063b780eb1cce) (w 0xc2c81582091b05 0x10bc0c489df0b1a 0x16043424ddd9bfa 0x160640b81dd1bba)) (q (w 0x1fb43bc85a72095 0x1dc438a876f0efa 0x3b6a6eec581030e 0x17940ef85251136) (w 0x16143c182d11b0e 0x1dc438a81191f5e 0x16043978187102e 0x37f448348179bba))) (q (q (w 0x7743b78d37102e 0x1cbc3b887150232 0x1fb426b45818b02 0x1df43b787790b4e) (w 0x205e3be8ec711f2 0x10bc65680d30d09 0x1fd452b48f9880e 0x1fd60b2860505f6)) (q (w 0x358a483cd4f20bd 0x10dc5e24d4f8ae6 0x1bdc30588f312f6 0x27246a787830ef6) (w 0x12ac47c877f1d8e 0x101c2158a5d0b0a 0x1d2440b85c10b7a 0x7743b787710efa)))) (q (q (q (w 0x135c7a28186886f 0x13c42598d831cb2 0x10dc2c08b07092a 0xc2c0c3481783ba) (w 0x13ec26b81d911e7 0x12543be88170fda 0x428c0ee84370856 0x10bc34280d3080e)) (q (w 0x2b8226bc76f03ba 0x16ac3bc86f709a6 0x3b6c48348178b4e 0x241e3be87830c16) (w 0x202c59380672151 0x6d457086f701be 0x12cc3f68779099a 0x16fc2c28573120e))) (q (q (w 0x34dc3be860509ae 0x205c25584e303ba 0x135e3b78581086e 0x1fb630284251629) (w 0x7d45d9891b0715 0x3b1c26b85810c0a 0x241e2d58cbe902f 0x1bdc4b080b507b1)) (q (w 0x1e0c40b877b120e 0x135c3f685bf0b16 0x1dbc69b877d1d8e 0x10de21b858103ba) (w 0x34dc3be8cbf0f05 0x1dbc21b877f0b46 0x23e42df44d78ef6 0x18140fa851c8fdb))))) (q (q (q (q (w 0xdf240bc58109ae 0x160426b860503ea 0xdc448d8eae91f3 0x205c47c894b0a6e) (w 0x135e2c084d70c0a 0x1dfc3b887ed03b9 0x1744544876f086e 0x1dbc3bf83cf0b46)) (q (w 0x135c21b84ab0ee2 0x10de0af86a683bb 0x3aa226bc6051801 0x5422c0c2611382) (w 0xfec1cf43fd87fa 0x2d3430145d182ae 0x205e67782968fdb 0xe6a47ccb4d1709))) (q (q (w 0x3544394490794b6 0x27060c18c7a9297 0x15fa544ce7905ce 0x2c56302827704de) (w 0x300630281ed1df1 0x2f826a7c71f1511 0x23943508fdd021a 0x1c9c58a8d4f05c6)) (q (w 0x2fac30283cb079e 0xbcc39587190e2e 0x3f741b2844097c3 0xbcc38c82e311ca) (w 0x3f740868a508883 0x353c13782e10d42 0x2fac2f886050882 0xbcc39587190e2e)))) (q (q (q (w 0x1a82220cbe1059a 0x30046a782e119d6 0x1c9c7c181c5096e 0x1c6438b8beb0882) (w 0x1a82220c2f30e56 0x1ac1798719152e 0x31ec4e98bdc952f 0x3fd25f0c1831f72)) (q (w 0x39439282cd0882 0xbcc3958be11fba 0x19646d18a968883 0x11044ef8dcf1fc2) (w 0x11061798be11a6e 0x18146a38be90609 0x21dc70e4a979a56 0x2a5c16d82d71d0e))) (q (q (w 0x39743e4876d1a56 0x323403a4be18882 0x11b25f4c8d30372 0x2f8430082311abe) (w 0x18fe31f844088db 0x353e0d882d7152d 0x3bb422b898d1aed 0x18fc6a78bdf1e86)) (q (w 0x2f843008d2b08da 0x32e2220cd370882 0x1b3c73c8f2b1c86 0x172c752860b0a7a) (w 0x3bbc65c446d97be 0xcc426189f70c4e 0x172c236832b098e 0x34840d9853d0c16))))))))) (q (q (q (q (q (q (q (q (w 0x32e2236cea517be 0x2b7c33b463f8b96 0x5640c581890ca6 0x55c1c98404931b) (w 0x2d407349f7888e 0x18144238a0917c3 0x34de12b82911442 0x95c4f48d631035)) (q (w 0x11fc69b87950c12 0x34de6b188bc9037 0x95c69b881b0f2d 0x373e81c82909037) (w 0xa4406588c1060d 0xc2c11c8cec9183 0x9dc43c8795130e 0x11fc14788c1059a))) (q (q (w 0x3f644c387949183 0x9bc1398717060e 0x230417c86a904a6 0x206c3c9879708ae) (w 0x11fc17c86a9021a 0x11fc0c489529037 0x377616d903e9183 0x1702721c16902a5)) (q (w 0x2c12733c29315f2 0x209c3014ea98bba 0x134c55386ce9d8f 0x7d4705821f16e2) (w 0x1cc01a8092954f 0x210c6f38de09ddb 0x3be611d8ad11dda 0x210c6bf80371929)))) (q (q (q (w 0x2fb477c8e73193a 0x379c3c5874d15a2 0x9fa568c23b1dda 0x37343988ad10c0a) (w 0x373439881e302b2 0x7d447b41e382b2 0x75404a821f070e 0x1aa416e86cf006e)) (q (w 0x844185873102be 0x15742ad815903c6 0xc2c04341e38476 0x1e1c4f58f0a95a3) (w 0x56456881e30782 0xc2c39841e38476 0x1a1c11d815902ca 0x57c39841e383c6))) (q (q (w 0x1444a086ce95a3 0x16c04a8091006e 0x17c4c48ca69283 0x3be60b68786992b) (w 0x42b442b881b0f09 0x5840ad87870d0e 0x1c5c179814d02b2 0x1e443cb860b0d52)) (q (w 0x1b3a234c1e308d2 0x11a47aa89b5184e 0x27a43c2446982b2 0x2b462348ad09037) (w 0x3c2e2468ebb1311 0x3b0275dc4611d75 0xb745af848f1bb6 0x1e2c3a681390276))))) (q (q (q (q (w 0xe464e80fe9bb7 0x41a760cb5f026e 0x376c76090ab0106 0x1e2c78580870c0a) (w 0x2e475d827f0e9a 0x1cc40b286871086 0x56456886a908d2 0x2d7c01c81068107)) (q (w 0x1e2c3a68f0b0276 0x16c0b2868702b2 0x1cc413f8ad10d52 0x200c3c64ddb88d2) (w 0x2564149882709be 0x12a42e580f5085e 0x14416481350f2e 0x7440ec81d7011a))) (q (q (w 0x2fc61f86cf1282 0x16c0f78ddb0182 0x5643c5874d0106 0x21c0c381e30f22) (w 0x18145a68ad10d52 0x9fc3c281650d0e 0x232028c4690e62 0x30fc01a808380e6)) (q (w 0x1cc40b286870182 0x1d3456886a908d2 0x3d602881590f16 0x3d402f81332155) (w 0x1e2c3a680c1187e 0x5943438ad10d52 0x41a07ac4690e62 0x14401a80f51e16)))) (q (q (q (w 0x1d3413f81650d0e 0x11a439881590f16 0x41a028cad10d52 0xd413f81590926) (w 0x379c39881650d0e 0x21c56886a900a2 0xa407e40f588d2 0x3d4855805f011a)) (q (w 0xd40ac878b0e9a 0x379c39881650d0e 0x21c56886a900a2 0xa404640f588d2) (w 0x3714247812f01fe 0xd413f815901ea 0x379c39881650d0e 0x21c56886a900a2))) (q (q (w 0x30fc04140f588d2 0xd407a80c10256 0x1446f381650d0e 0x21c0ac878b0e9a) (w 0x2b4435484690e62 0x14623487311df2 0x20e4258b5f1fdd 0x198c1e981690e61)) (q (w 0xb7c76f405180a2 0x17c1dc809481eb 0x1c46be88428257 0x177c553851c825f) (w 0x1e443c7852d03d2 0x6b429e88bd0a82 0x3bac31c41d78ede 0x1d8c3a487550ea2)))))) (q (q (q (q (q (w 0x16ac38241e38026 0x2cc0d2427f8f1e 0x149c3cb43d3960e 0x149e028892c88d3) (w 0x36f40a685dd15fd 0x42482848038df2 0xb344a0c1511097 0x17b417f82fd0502)) (q (w 0x14427885dd0bf6 0x2db2140cdbd0f16 0x10bc3434ad193f2 0xa0417f829b0b82) (w 0x17ec2f680511006 0x53437c88271dd2 0xb641158bec8503 0xb41a0480383d2))) (q (q (w 0x27cc5bf8cf69b8b 0x200c36781bd1cbe 0x2dfe2ee878b0e9a 0x36f414087311e02) (w 0x53477488270df2 0xb5c16c86ce9bb7 0x2c1c7248afa9d83 0x17743c58b7f20a2)) (q (w 0x376c2788edf9d82 0x1be46de88271dd2 0xa061408731029a 0x77c4348a2711dd) (w 0x319c5b8827f0956 0x3ba42f985f91c02 0x89c37c8dbd104e 0x222c0d248ef8502)))) (q (q (q (w 0x163412d8b3b13f2 0x9fc5f28bce9117 0x844354889b10d2 0x39a409782cd05be) (w 0x2d9c44586cf03d2 0x89c3a682290cc6 0x1cc42ee86070502 0x1be46de88ef1dbe)) (q (w 0x222e0a68ee9104e 0x2eda4fcce4f1ce5 0x1b3c583901507c6 0x31644be838113f2) (w 0x27e62ee878b0e9a 0x21a45e78a410d51 0xf4c828876f05ba 0x37b4269827f191a))) (q (q (w 0x222c3c5874d16de 0x1e44114866316ce 0x3b7c39885dd13f2 0x209c37c8dbd11de) (w 0x3ba41408227029a 0x20b46778e3487a7 0x1c416f84d31086 0x7a4734812f043e)) (q (w 0x198c5b383d30d9e 0x27e43c882291116 0x1d343038edf0e62 0x36f42ee88271dd2) (w 0xa04113814d0df2 0x3b04182412f91de 0x1e5c2e485088453 0x96c2ee82c503be))))) (q (q (q (q (w 0x1e3c23489e10956 0xa060a68b6f0966 0x1e5c1e9c5c90c05 0xb5c0c38c9f08d3) (w 0x2784259878f0502 0xa06097814d16de 0x61c3c7853908d1 0x3004683446996fe)) (q (w 0x327c23484b303ea 0x1774097860716fe 0x11a61408545029a 0x1724284c60b0c05) (w 0x17243cb488b8f2e 0x3804301878f11df 0x27e44f08c6693f3 0x27860978187193e))) (q (q (w 0x27e63cb8cbf0f1d 0xa040a68b7f13c1 0x83444d89f893c3 0x2dfc0f48a83193e) (w 0x278436790511afa 0x1e2c3a6828108d2 0xa060a685dd025e 0x4282234c2f50df1)) (q (w 0x1e54477878f0a72 0x38f414348ef8f1e 0x11a409788ee93c3 0x205c16342818502) (w 0x205e2ee825b1e5a 0x23be108820d12e1 0x25c60de8fc916e1 0x7d444d88ef0d9e)))) (q (q (q (w 0xa0425989cd102e 0x2ea2140c545029a 0x1cc464f818700a2 0x4bc64f860293f3) (w 0x88424c821e96ff 0x1e144f487968933 0x14ec305881a976f 0xa0409787970f1a)) (q (w 0x1e4c140c6f905ea 0x2f9629c86029037 0x3a0c301853d0edd 0x158464f8187025e) (w 0x177c72a481b9036 0x14e4097888a9afb 0x12da445c4690f1e 0x7d47608d071ae2))) (q (q (w 0x35c63a685df1006 0x42402889950edd 0x2fb411b866312ee 0x39743a685df03ea) (w 0x151444582811ae2 0xbb2140c81b029a 0xd3c6e2481b80a2 0x6f4764822309ba)) (q (w 0x27ec301434f89da 0x1d3452e8aa89117 0xa043c8879509d2 0x2ea65d4873094bb) (w 0x35c61138239193e 0xa043c880510aba 0x3b044338e189b7b 0x534271855117da))))))) (q (q (q (q (q (q (w 0xa043c8812f0e9a 0x424c6de4ddb8b5a 0x1446b84dbd8e9a 0xa043c886090b5a) (w 0x2dc46ed8dbc9ae3 0x177c0fa851d1ae2 0x35c630485ad029a 0x36f62ac8dd917f5)) (q (w 0x89c11c82ed0e61 0xa043c886f900a2 0x376e76088989bb3 0x144398886711d5) (w 0x5f40414ded8b5a 0x15046ed8b7e8107 0x1e3c6ec8fb10ede 0x29743048d0f1ae2))) (q (q (w 0x1e5c1408791029a 0x23ec5fd4a5d9d06 0x1e5c30481f503d2 0x177c6b648fb8472) (w 0x15745fd830b00fe 0x260411081a71b0a 0x1e1a6b6c2390932 0xb6c6b986a91faa)) (q (w 0xa7c1828687059a 0x1be411c8d6d11f6 0xa043c8814d025e 0x27ec5bf48fb8f2e) (w 0x1e5c304814d03ea 0x69c6be8bfa96ff 0x1d345bf84991302 0xa043c8814d00a2)))) (q (q (q (w 0x1cc464f87970c12 0x206a6b8c5ad10ce 0x23ec3988d71044e 0x297474187930df2) (w 0x170c0ba87869037 0x14744c9855113ae 0x1e2c3a685df06fa 0x222c0fa8e0b044e)) (q (w 0x14763ca879102eb 0xd943b788bd0735 0x19c2ef85230742 0x26041108a270aba) (w 0xa043c8814d0932 0x170c0fa888a8b87 0x327c398851d0b87 0x53409786f9030e))) (q (q (w 0x1e5452e8e830502 0x289c114451d9036 0x8a66b6823903ea 0x53440d87950a3a) (w 0x147652e82810f22 0xa043c882290299 0x4bc2e1814c8453 0x1e541148c9f030e)) (q (w 0x1cc40ba87970b0e 0x1e541148187193e 0x3a0c52e851d0b0e 0x4bc0a686f90f2e) (w 0x5d63c982810f22 0x32c2114cdd90f29 0x3d439886a90f12 0x8a45f682cd1d82))))) (q (q (q (q (w 0x1d343cb8e831a1e 0x264c67d87950352 0x1e4425b8aa70bbe 0x5d41b081f50502) (w 0xa744ba4175829a 0x1476274835e8453 0x22ac4248ec1060d 0x182430687950f0e)) (q (w 0x13d448445c3830e 0x1e443cb85c300a2 0x1e26398814d0502 0x7d43c789fb07a5) (w 0x3b0427683d39302 0x170c09782a710e6 0x53414087910f2e 0x17a428184449037))) (q (q (w 0x126425a8bfc8a07 0xbf4433822719f6 0x144280878905f6 0x1e5c2e181750bba) (w 0x53416682810f22 0x12623c4c81b0e62 0x1e5c2e180511216 0x1cc416682810f22)) (q (w 0x1e243c781f51036 0x3cb41744867829a 0x219c30384b31802 0x5340ba85dd01ea) (w 0x206e3c4878f1036 0x206c11a81d5043d 0x5343c4878f03ea 0x1e4424e82810f22)))) (q (q (q (w 0x37b435447898502 0x13b43ca8ec101ea 0x1e440a6878d1146 0xf4a07ac7970502) (w 0x1e5c2e1812f1c16 0x9dc0a682810f22 0x127407a84c90f12 0x88a07ac2810f22)) (q (w 0x181c40b84d320c2 0x7d43678109167e 0x1d347398bed20a2 0x5d42ee878b00a2) (w 0x3d40a682810f22 0x22645bf412f88d2 0x5d42ee874d17da 0x13b43ca80f5029a))) (q (q (w 0x4be09782810f22 0x4bc2e4898b0f1d 0x1e5c0ba85dd0e9a 0x2dba097c0f5029a) (w 0x39cc4c586cf096a 0x1d3409784f509d2 0x5d42ee82810f22 0x12d2097c0f5029a)) (q (w 0x2dbc1e9c2c503ea 0x12762ee8e0b04b6 0x3d40a6817509d2 0x3d61408791025e) (w 0x89c07a82391751 0x170c0288469025e 0x53414087910f2e 0x4be176879481eb)))))) (q (q (q (q (q (w 0x40542c68ad1160d 0x8e411389f908d3 0x5d414087911c16 0x170c028892d029a) (w 0x327c0a682270f2e 0xa043c882390e62 0x1e5c2e185268b93 0x1cc464f814d044e)) (q (w 0x149e14087910472 0x1724293849d025d 0x1be402882390e62 0x5340ba82810f22) (w 0x37fc6de412f844e 0xb2c08d82e8893b 0x6a441688431082 0x30d424c81bb00fe))) (q (q (w 0x262c2ae83bf1392 0x88410f85590a5a 0x177407a849d03ea 0x1e44097874d02ea) (w 0x1d20ddc14d0502 0x28e207cc22101f2 0x1442498497020a 0x74c11080670aba)) (q (w 0x3d424e81f5043e 0x1e443a681750bba 0x39740a6812f0502 0x2c7c074860708fe) (w 0x88401581bb01f2 0x12740fa821f0932 0x1d340ba85dd01ea 0x53409782810f22)))) (q (q (q (w 0x3e4259909281f3 0x3d4097855d093a 0xa043c881750bba 0x371207ac14d0e9a) (w 0x326c453822312de 0xb745f340f997ce 0x1afc377412f85be 0x11c31a414d85e6)) (q (w 0x29bc364809d07be 0x5440a9801906ea 0x40bc243834b0216 0x1024207863a8033) (w 0xeac1d2863a82eb 0xa0665686fa8377 0x11d21a5c1870ff5 0xbdc5c2437588ae))) (q (q (w 0xeae2a18602874b 0xefe16885cd0bd1 0x10821e6c3cd07fd 0x61a204c5f101a6) (w 0x12cc1c5440f92a6 0x149e1668d86893b 0x24422e1c5dd1ebd 0x18146c545c986d6)) (q (w 0x1afe3e08d428c6b 0xacc14846f98372 0x1f8440e88008f13 0x35345a68fa90fba) (w 0x1cfc3c48951096e 0x1be416c82110406 0x384c2cd46f9838a 0x1afc0f482c3049a))))) (q (q (q (q (w 0x1d8c5a58ea90bbe 0x1be40e281c30372 0x20bc7098fa48b37 0x18dc08e8d490faa) (w 0x166c3e680b1057e 0x71425b87dd0386 0x18da15fc6f91986 0xafa35fc11b023a)) (q (w 0x1f046a1829103d2 0x34e46ae42bf8372 0x2a5c643807c8f13 0x1e2431b80551986) (w 0x166c15f85f1169a 0x1f040e281c30df2 0x3e9403e42bf8526 0x1be65da88b28b37))) (q (q (w 0x323411280710495 0x2d340af81509003 0x221c752481b8e7e 0x1afc35a881b05ae) (w 0x42414781b90386 0x219e15f80cb0596 0x61c39f8169107d 0x1c41138bd70cde)) (q (w 0xa2c112821f210e 0x1d8c166886704a6 0x20fe15f90af0f82 0xa2c112804f210d) (w 0x1d8c41f82c50592 0x206c35a483f857e 0xa2c16181090d7e 0xafc66480cb044a)))) (q (q (q (w 0x2d340b489a68d7f 0x1afc038877d0cde 0x33240658d5d0c6e 0x206a35fc73f057e) (w 0x1f0409786b51cfe 0x1ad240dc2bf0196 0x82475282dd1912 0xad414781b91036)) (q (w 0x1f743d186bf059a 0x17743f08fa500fa 0x206e3ef883f0c0a 0x7d46b1881d0c05) (w 0x206c5a681870562 0x12e425a8960907f 0x7cc0fa8ae1038a 0xb5c4698ab490cf))) (q (q (w 0x7a43e08763107e 0x219c3ee85cf1f4e 0x206c0fa87d5057e 0x86c10b8c44907f) (w 0x20fe40d8763107e 0x1d8c0f9821b1719 0x207447c4873857e 0x94c6928bd71f96)) (q (w 0x1f04111828f04be 0xd847d3876303d2 0xafc43387dd0b9e 0x206c43981f50faa) (w 0x18dc3c488f890e7 0x21cc0e281c3103a 0x173c7d381f3107e 0x1f5415f88670fba)))))))) (q (q (q (q (q (q (w 0x26da40dc81b03ea 0xce4256849b080e 0x219c8578636907f 0x21ce15f85dd1a82) (w 0x21cc3ea8ba30fb9 0x332431b488b9cb2 0xafc0fa85df215e 0x61c5a6888a9147)) (q (w 0x1f743c885a31146 0x9dc752487390e6 0xa3c0dc8ced0f12 0xafc3b18b990c6e) (w 0x872445c81b1a56 0x34945eb8d470562 0xbc014828f04a6 0x1d8c695888b000a))) (q (q (w 0x21ce43982bf0f82 0x1cfc5a6816902a9 0x19c0388bd70cde 0x1f043b18225043e) (w 0xafc06581f30016 0x222e147825310e6 0x1df43378fff134d 0x86403882c3025e)) (q (w 0x7cc06587c1009e 0x6e415f828b10e6 0x1f065a6873f1116 0x1f063e088c710e5) (w 0x3a946188b610d69 0xb343e082270412 0x222c0dc887303e6 0x1afc5a6873f030e)))) (q (q (q (w 0x1df235fc87303e6 0x564337814f00d6 0xb0c18382370212 0x34ac75282d7060a) (w 0x222c14581b90d7e 0xafc065887303e6 0xafe6258ff0829f 0x1cca35fc14f0bc1)) (q (w 0x115c35947c1a012 0xa7438748738fb6 0x57c35c488b8e52 0xb5c4ef48a38e86) (w 0x18bc52f411f823e 0x46439248a78e12 0x16946dd48c78f46 0xcfe19f84dc91f7))) (q (q (w 0x13761838e770615 0x426a484c23516e1 0xd7427d492d8832 0x254e7e085bd0352) (w 0x121a4c5c3970805 0x1f8a4dbc7930822 0x182c30487dd02e6 0x1ecc0c4869693af)) (q (w 0x27ee0558b1093f3 0x202a52ec17918a9 0x29be0fa822103a2 0x2dc4553c4b71839) (w 0x29bc0fa823300e2 0x249614d892495a3 0x335a588c3f101fd 0x2248534b4b80a6))))) (q (q (q (q (w 0x169c24d87828113 0xa9c20387d3010e 0xa4406582770b7e 0x80c0dc8d7f04de) (w 0x2b245d84b618f92 0x7d43f288d50fb6 0x1f4c5b0872b10ce 0x138c1378291036a)) (q (w 0x80c0dc8d7f1676 0x3efc6c34b618f92 0x12e458a4b7f83be 0x20645618f3b03ee) (w 0x26ec170872b16fe 0x35fc137829116c2 0x80c3e482cd0372 0x5a46cf4b618446))) (q (q (w 0x37f40734b7f8c32 0x94c695896a970b 0xac410f4b8d91b6 0xa2c5c682311a8e) (w 0x9847378d68971b 0x180a5d1c28b04a6 0x2d340aa4ba99dde 0xca41ae8ed297fb)) (q (w 0x94c1308d6909f6 0x3156117896a9803 0x321e1298ea3043e 0x9844b58d451801) (w 0x236c643800f04a6 0x2e8e5d1828b03e6 0x5943aa8dfd0cf5 0x2d340aa86c71ace)))) (q (q (q (w 0x97c0cd80cb171a 0x66c1928d5500ce 0x359c0aa467b84be 0x12b40ec8b0c8d8f) (w 0x88c3248f150b9e 0x18a446a8c2d044a 0x94c12686051172 0x984319819d0516)) (q (w 0x97c0cd83190c96 0x18343b644ad8cf6 0x181c15e82248b9f 0x12b6256867b0516) (w 0x8d4777881d1685 0x3c547e58187169a 0x385467b8cc906c2 0xa2c12982611016))) (q (q (w 0x12b646d84ad19d2 0x1ad2325c60513c5 0x3c243b7467b9a62 0x1dc43bf877b0ef2) (w 0x1eb24f1ceef1756 0x168c1d948bf917e 0x1eba5c6c603161b 0x20fe3d98787107e)) (q (w 0x1f8433a8a0f0f05 0x292c0c08e289803 0xce485b4a4b96be 0x327e1bc8ca29913) (w 0x2f32651c1f3190d 0x2b9c0734bcd8bbe 0x33de47184869963 0x2eee3d28bbb0f41)))))) (q (q (q (q (q (w 0x2eec0868d350d6d 0x19ac24d86629777 0x227c67887da9a1f 0x2e8c256489f8f2e) (w 0x1cfc73e82fc895b 0x304467e87b09747 0x7e448d8bb299e3 0x124c1e14bb38c0a)) (q (w 0xcac1978dc11ed2 0x199c4618994865f 0x101c4718bc1205e 0x34641e48d550b7e) (w 0x230e1d08b4d030e 0xe6c5dd8a5b0f3d 0x22742c2815313c6 0x125c7eb85bf1dde))) (q (q (w 0xe8446183b5127a 0x26f403384f30ab6 0x35a45a68e371cda 0x2fdc117883516d6) (w 0x276483381c5175e 0x7cc6f8832f1946 0x97c130824d1672 0xc30284ad04a6)) (q (w 0x714502432f801e 0x236c4ec48359ab2 0x12b41298261106a 0x230e2568292906b) (w 0x20d24eccd651c25 0x2764149432f865e 0x94c130896b1672 0x67c3ce4835895a)))) (q (q (q (w 0x8c440d87ab1ec6 0x94c43b8a97046e 0xc1418381591a56 0x26ea0cfc3050472) (w 0xac411c8ea319c6 0x1eec13a8d769037 0x3e2c6918d070b32 0x25ac3768bd31a42)) (q (w 0x39d213ac24d0c0a 0x94c13082750462 0x34ac0cf82b11036 0x9d60fa8d4c833f) (w 0x2eb441a47bb8f7a 0x34ac0cf87bd8b5a 0x353c0dc8e78833f 0x21de30288871037))) (q (q (w 0x67c14785ad175a 0x67c43b828e93b3 0xb6c7ea86ae90ef 0x13044d18bd3059a) (w 0x6ac30288870362 0x221e3e284c70f92 0x1eac4438bdb0609 0x27640cf860510ee)) (q (w 0x1eae81c894c833f 0x251a43bc60519f1 0x3db43d348879baa 0x278e12b829093b3) (w 0x1e8a52dc22b19c1 0x2f8c3014a978a76 0x1cac41487189673 0x375411048298e4a))))) (q (q (q (q (w 0x2f0646d8e789777 0x552494c24d1251 0x370448e4bdb9026 0x4341fe8aaa923b) (w 0x113c6c743fd969a 0x328e0e28ae097ef 0xa5c0ce81c90f55 0x2c1483e81090236)) (q (w 0x2c3413085dd05be 0x21ac6ab8d148f57 0x17745a687ab1c66 0x1eae5868261035a) (w 0x36cc58284b52129 0x9842ee8fcf05be 0x1eae1fe87ab161a 0x283a4a0c5dd1281))) (q (q (w 0x25045864a0f94c6 0x1a7c16f81af034e 0x16ac3d58b4d07fa 0x1eac37e844f1306) (w 0xaac81349418b56 0x42483b42ab835e 0x50c09e81dd00ba 0x5f422f80c10946)) (q (w 0x298e83b86f69307 0x298c02e8c3f1401 0x6bc08e811b0346 0x21fc4c1817d0dea) (w 0x54c828806705be 0xb7c0d781a70bba 0x1c2c77486f50556 0x16ac6d28b0d0b3a)))) (q (q (q (w 0x6bc0d385dd1096 0x195a425cb0d05be 0x1bdc033806b1cd2 0x1a7c4a0884b02aa) (w 0xff42d58b4d0f56 0x2dbc6338f1e8f57 0x28dc382484b8bba 0x181c37b8c131283)) (q (w 0x1c047748b0d0bba 0x37a423449838b56 0x396c5fd82351372 0x12ac25989830e0e) (w 0x1c2c2d38b0d1096 0x16ac3808ee90b3a 0x12d2234c5ab0d3e 0x2d414b484b9946))) (w 0x9842ee898392c2 0x3f3c0e1905c9403 0x212c259880b164e 0x212e0338b0d04c2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1427413767118334867879931445742309715745177629),(15,2028466291749552967052931537059863),(17,900812294585450633),(29,7822338328240803946633),(32,435807186068978857755702050950),(38,66497229585940075653529739),(40,704545),(44,1126029664987136204),(62,1117014766332076160),(65,72846193360510994301034649),(67,12886425686),(68,66498631664601462463430801),(76,16617236399593237087901235419493253126),(79,282270278373146871828672757766),(82,8117414157133615882380),(90,14161469587),(91,3813541178470973675411761162067994),(100,65289816489413132611166344),(103,123615100178949695544115210),(107,14351864157160289263626),(109,123708011577489),(114,16174817343),(122,1491030),(124,4888640140242316950614413204127916),(143,5071166969580030378195209380135065),(144,12483526811),(145,12885426239),(148,74961998034765641493454996),(149,72845344589573134576918664),(151,8412566580757278294173),(165,58034195288669679358836796),(166,100066296062006),(167,131953946189936),(168,34087008157718),(169,34087008157710),(170,34087008124942),(171,34086605471758),(183,1116971880478416921),(184,563003285641371677),(185,1121528813466951794),(186,123314123386405015691821122),(187,119309226336310),(195,1572993),(201,1121528812326486185),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(207,1008928925031030967),(208,614090803558139176332473483398),(209,873793445264703622),(210,873797843311214726),(217,107214464712872),(219,1324114368224616454),(221,123314603015258981840576578),(223,8412557571358731853959),(229,1035927981128999046),(231,9003105606939090280626),(235,102815947939926),(238,131956496654414),(240,15704383574),(241,72543814196510470867828768),(242,19949416044135956002979846),(243,262473513392650549699564290058),(247,1004405532851937419),(253,1053944578930204810),(265,8892389092256384262289),(276,4464404833902378016800),(296,9187564019033702752425),(307,837769598330101906),(308,56826413423925238221193362),(309,1089973376486105234),(314,129758144512187),(317,9002970478057132277917),(319,128655075237994),(320,6715132805171774930966),(321,1103488024061411484),(326,1130537112367980710),(331,1126033512673460370),(332,4612230989720387510304),(340,549472143847866410),(341,75264598474125007857926317),(342,8634125667475641434281),(343,4501523500381562552346),(351,621519653051730479789051797629),(359,85766269542459),(373,5050916748228279694518374927654944),(374,544971292731113504),(376,4353949547791886106646),(380,123708011618461),(399,36558171682014199202284711022618157201),(407,9187482954240879911051),(415,8560329705973458714759),(416,13423403142),(417,15436669062),(421,864744460675317792),(423,1085494518957342889),(424,1094503917571219657),(427,16711819465),(431,9187564043773922377900),(432,16242262243),(435,2028466291749516073564784185065478),(439,15705284811),(440,13691871370),(441,15705137290),(442,4612167953620597448730),(446,1126029114627170474),(453,1058470172212674698),(454,2596450520188270024089781601042458),(460,495439944778072134),(461,495439944778072078),(462,495439944778039310),(463,495439394686681102),(465,4722803382066581446688),(466,549504033107746878),(469,4722915986902283313214),(473,16241320050),(479,4722929492202868973627),(483,131956429430928),(484,123159598211216),(486,160629894382547443879281153818676974141446),(489,9224407989576258773170),(490,614090803668842158225796554912),(491,12470512453668838203410),(492,14228807826),(493,16242073746),(496,619038935314314707081465405467),(498,14832787602),(499,1126033512673747122),(502,66498926925102680015872140),(510,58033051563499017048686621),(511,531473140380483654),(512,531473140380483606),(513,531473140380385302),(514,531472590289027094),(516,581012185988407313),(519,11611144321),(521,684600475714789463),(522,122408203798455938494070850),(526,123314123386405014953541657),(528,355818457100632081),(532,58035302350002786138587168),(536,136904701452441),(537,1117015867454546120),(539,85767141990433),(544,123710024982591),(545,549489738181656602),(546,549489738181591066),(547,549489187821797402),(556,123315045737123898500644930),(561,15034196124),(562,508960090112655377),(564,463044587163767665176278130716),(565,4243188036150737166358),(566,619042561833469593238756778046),(567,544988886527975456),(568,1008849201444159510),(569,4243165518152600313889),(570,481935743771074586),(571,517963990832963609),(572,463918595744325646),(573,391847254589382670),(574,563014832191553595),(578,1053968769125048378),(579,576514084792107040),(580,83017490235406),(581,123153624801369),(588,1035927981665894568),(589,4353895520541424082966),(590,8966176092743833829514),(598,1121499123834839191),(599,194620672491619),(600,194621209362531),(602,15705358563),(603,16242229475),(604,116009685147786),(606,127005875314838),(613,594267438187757212844725821495),(616,35667370426252420283228198),(618,128106460790951),(619,1004405533187612826),(622,1121502422638190752),(626,36574175502955781330493519),(627,119303521828929),(635,72846377841457033391915177),(637,1080992019110232232),(638,66801121247810366739685512),(639,1117024664621220008),(641,2596457951153568316700270065582106),(642,11812519951),(644,4612235522460697346110),(645,36876296268389995665547306),(646,481939042305957930),(654,9187564043224166564012),(659,851247403742085146),(664,544755278406032920444407013520),(665,131957302050988),(666,130307833176236),(667,131957301805228),(675,309521584070648515997811310680),(677,128658296397914),(693,4353954082180255375410),(699,1035896640617848925),(700,1121529913650340019),(704,8966122025356365095050),(713,136355885498548),(714,134706416484532),(715,136355885252788),(717,1117024663882965175),(727,37783396511001936975593504),(728,869298643206905946),(730,4464643554371925901368),(733,83017288908814),(737,75869061379363292882141198),(740,4058765631409378418705),(743,13087285345),(744,272373105841875619954796216334),(766,106114684526745),(768,12214837311),(769,576527830432464958),(777,4280162589091381600311),(778,136905372786883),(781,436884902009765920),(782,14351864145614343323654),(783,36876480744838482845556778),(784,14942159955973048975366),(785,508960090381475872),(786,70730683680984159791423654),(787,1126034063570518228),(788,1035908187906162790),(790,75264524556531677361733805),(791,133055806062625),(792,136347495702621),(793,1089951383434608754),(794,75868507909532171591950481),(795,1080944184179867760),(796,702641815480746012),(797,15052993570294320398402),(798,6493893492167085088794),(799,38690238445171796255301694),(800,1116972981198831736),(803,563008783065407517),(804,1053922586415644778),(805,8855495625552797769900),(806,8892357587952331268290),(807,136355079839911),(810,47832447057946),(829,8855491083463685963855),(839,1085491218207842461),(846,436899195996561422),(863,9261355528069118877808),(865,837749804301860922),(867,475413105969906859550519246862),(868,50583642390587),(869,80273610948686),(870,770182610516664346),(871,98967590600790),(873,80273610948698),(874,1008886590141939808),(875,9224462037722206527627),(877,47832715468825),(879,436892598725197841),(881,563003285842886688),(882,48384350666807),(884,4243165518152532975642),(886,98967590600828),(892,1040455771018838151),(939,1876079),(964,7121289991998452064403),(981,475425498750789474359156858912),(989,1062975421308952682),(990,1121499123834839212),(992,105563585986593),(1012,508950743660183622),(1013,508960089509019718),(1014,864761505387561070),(1015,1026942225639678146),(1016,73752592536779443454320793),(1017,6862837347855114698774),(1018,4523440384990936967945823099224089),(1019,1008908577555570715),(1020,1094503917638443206),(1021,576514084523606048),(1022,53330005139470),(1023,126456320278555),(1024,72542633501314660621926539),(1025,1126006572424061101),(1026,137454793089219),(1027,74962256293719262832951494),(1028,4722911482203211235383),(1029,129205166981262),(1030,12282151047),(1031,12282175623),(1032,100615717068947),(1033,12282380311),(1034,132502560841870),(1035,1094498969231777973),(1036,15704998011),(1037,68916999835188282120306855),(1038,131957100691567),(1039,16644882551),(1040,50031738748942),(1041,3948067152569081397327),(1042,136351656632407),(1043,16644489335),(1044,8855274904082622922784),(1045,123158188392481),(1046,8965991420966902775942),(1047,576523981403512894),(1048,109962371203209),(1049,1126029664986726539),(1050,9187505472239016763564),(1051,279253415614423054),(1052,4612231017210728341529),(1053,14832722058),(1054,127558852821175),(1055,41377130291353232833757031858367488022),(1056,16174817440),(1057,80273610948694),(1058,4722659249834732945440),(1059,1121520015226888345),(1060,132504104542368),(1061,68613440169637931626233871),(1062,133053390708905),(1063,1523835),(1064,1116998272919207993),(1065,707150362641645626),(1066,80273610948732),(1067,869296994744795292),(1068,1080994216724144288),(1069,127005875372202),(1070,16644014199),(1071,136351656632398),(1072,105565331054656),(1073,819735405792378934),(1074,96768634241163),(1075,1094477526070550679),(1076,12214829175),(1077,127005875388566),(1078,1117015865104736310),(1079,1121529912374952103),(1080,136354475204704),(1081,1053928081825964123),(1082,8523422688884410474673),(1083,1099011914909606109),(1084,563016481593065532),(1085,14315123807345938333762),(1086,136351925067834),(1087,1013429225385042039),(1088,105560700477504),(1089,131954281144384),(1090,1004406083547349131),(1091,8670717388601851904022),(1092,1126033512875180210),(1093,9150449853946866901047),(1094,129205167063206),(1095,129758144315579),(1096,1117025761380720704),(1097,1116998272918937664),(1098,1117015865104982112),(1099,133053792837696),(1100,16174817468),(1101,1094504467595583658),(1102,105563586494497),(1103,75264266396644052610711631),(1104,4501523518525920698394),(1105,1116998271174115361),(1106,16644833409),(1107,8929224030855908483086),(1108,103916131229862),(1109,9187564039925564448897),(1110,131951596937240),(1111,16644874359),(1112,69823878640316193571020947),(1113,127005875323022),(1114,8855491103256975245371),(1115,1053928081825734717),(1116,15503745190),(1117,8486367029911941021718),(1118,15435948118),(1119,8634112177563386011744),(1120,122608499925145),(1121,1121499123834839206),(1122,5755947164178827632718),(1123,131953878499355),(1124,619045284241105712912612556968),(1125,72846082671014062343905441),(1126,123155772473377),(1127,133056611369071),(1128,1130538209128112274),(1129,106115154387086),(1130,16241320039),(1131,1035930179346415643),(1132,12953428125),(1133,2040037),(1134,102816619372691),(1135,132505715417264),(1136,10469924942),(1137,15033663581),(1138,1126029113016426669),(1139,131957301846188),(1140,4612231017210057261081),(1141,4611978786491785805853),(1142,517946946456313882),(1143,1080994218468925613),(1144,50031738748950),(1145,11812470913),(1146,1126003273486385203),(1147,130307833036972),(1148,105561304514670),(1149,4722915985253485469751),(1150,38690238436167345779466269),(1151,563012083009683516),(1152,9039481125597648617532),(1153,4464503913093844484121),(1154,65288709594695068021751942),(1155,70730646445175705273229326),(1156,132506654687401),(1157,6530723898583773839392),(1158,54103895071279337860964374),(1159,596758433233301061579059953696),(1160,495439944778072081),(1161,1085473625552003228),(1162,4722911482202070376473),(1163,1116976276511858743),(1164,309521584070648515997811302488),(1165,1126029114626760843),(1166,616562149832799962598647005329),(1167,1126029114626662539),(1168,9187564032778806075537),(1169,129205167063182),(1170,531460493849018393),(1171,545000429789265945),(1172,806213060963819549),(1173,12684992654),(1174,4464643538427195088921),(1175,136355683147854),(1176,12282150963),(1177,100616656527502),(1178,409860003361636369),(1179,7084252354570109820987),(1180,8855301946026721869968),(1181,74962293209726508034818248),(1182,9187505493132019597506),(1183,37783433413511580656353362),(1184,579410949122545413347697352758),(1185,9187564041576979701936),(1186,136903694622889),(1187,129203757498507),(1188,75566756115031872128164049),(1189,614074478779321708958525366294),(1190,1094477526070509718),(1191,1013431976446238880),(1192,1094477526070542490),(1193,616567892968420991323814183095),(1194,102265051070491),(1195,15503646896),(1196,14564253830),(1197,133603213631638),(1198,1126033512673812693),(1199,391847254589390873),(1200,1094498968359362743),(1201,100617461899411),(1202,562985691509047322),(1203,8302034753246612430993),(1204,563016481593212990),(1205,1026919683100868776),(1206,2028466290842674116885172300431366),(1207,127007620407462),(1208,127008761004201),(1209,4722897966455654572094),(1210,4464404833902378024992),(1211,1126029112076886170),(1212,37783433377478385054007370),(1213,563012083009732682),(1214,1121528813870252208),(1215,32437740716054),(1216,1049465169229775018),(1217,9224466535821591634098),(1218,106115489833113),(1219,1121530462735163553),(1220,8412728726838417309849),(1221,35667407252180525440483343),(1222,557131354289771730672688807964),(1223,132506721820814),(1224,69823878671839741628178578),(1225,1126034609567867050),(1226,355818457570426897),(1227,37783433413511580656353330),(1228,32437740740630),(1229,16309272763),(1230,8928787144307517358112),(1231,515043509127709532471063355532),(1232,563003285842771994),(1233,1099011914909311159),(1234,9224489063168194805970),(1235,355818457570394129),(1236,355820106837835793),(1237,562985691509030944),(1238,1040438179503988905),(1239,1085494518957400233),(1240,85765866651662),(1241,12953321617),(1242,106114214789265),(1243,73144734998166168299864096),(1244,819754099772031030),(1245,8412584596256037666984),(1246,15705358447),(1247,1035907086582145039),(1248,123708011520157),(1249,100616656593031),(1250,106115422724249),(1251,47832514355238),(1252,1094503917638443208),(1253,75264598429086809742188710),(1254,16309379294),(1255,544997684231815238),(1256,68723436568605),(1257,106115020095645),(1258,4722929497701635285051),(1259,1089994813539852402),(1260,9150125540347937554457),(1261,562999985160208413),(1262,4612235507614068727858),(1263,123708011675801),(1264,35665599327128519629258767),(1265,133602945179798),(1266,4243215057748501389391),(1267,4612235510914348630090),(1268,4722929497701635285054),(1269,132504104468625),(1270,4243043903368260165654),(1271,1126029114626883659),(1272,1040455771018903687),(1273,136904701575337),(1274,1121523315976364201),(1275,2474746153001047640506684351397910),(1276,8929093414921842720792),(1277,1126003273486229651),(1278,1121530463808970968),(1279,50031470288921),(1280,133605830910135),(1281,1080992019110232231),(1282,9187568551774012211367),(1283,100617260572807),(1284,9224493566766748197045),(1285,15436054639),(1286,1085496716571312273),(1287,70728875571255427971072017),(1288,1013432526269063356),(1289,9187523509178924023961),(1290,9039990087337163497666),(1291,8966180598543021744322),(1292,1013431976244936864),(1293,1121528814205984976),(1294,4612217506412920422462),(1295,1116992773347287094),(1296,12282380423),(1297,531455546046693398),(1298,35667112144808293027143702),(1299,1121528814071316649),(1300,126456320450662),(1301,436883250863095830),(1302,4501442453732627988506),(1303,4722915982503162921015),(1304,563003285104230429),(1305,5755794026397461569553),(1306,4464643538426859544626),(1307,4612194984015730270287),(1308,819738699226152974),(1309,1080990366889271354),(1310,9187573055923462799573),(1311,136905506881749),(1312,563008783400951837),(1313,8117409665079062012051),(1314,127005875159175),(1315,32040297801453765893636102),(1316,8892344075504718160017),(1317,616563056637872153013479776401),(1318,1080990369439408224),(1319,12507189738243388162054),(1320,5071204093573932203134818779103258),(1321,7121294492848293650486),(1322,409875399007510553),(1323,391848905870098457),(1324,1049465722005545138),(1325,12953428110),(1326,65289410557456870878118033),(1327,47832447057934),(1328,9187573055923462873301),(1329,6715263395265102741530),(1330,355818457369100305),(1331,98416492470406),(1332,8375371313497647243346),(1333,127558852821192),(1334,596749969572003696644192960572),(1335,129205167005838),(1336,1121528813870399688),(1337,6604483882421530288210),(1338,1126033512673779925),(1339,66526292623385),(1340,106115422748829),(1341,4612231017210325770269),(1342,9224453029973129404618),(1343,8966198612941531087050),(1344,56219515242107884131262486),(1345,873795096142897298),(1346,6752057803121543561239),(1347,16617195862012337906097615151594356742),(1348,564568667112781223293401596076),(1349,1117015865373171770),(1350,4722884457307113709630),(1351,65288746488181016082055303),(1352,391847254186729489),(1353,116006597615641),(1354,1053965470590263392),(1355,131948845260890),(1356,69520429339965118017568847),(1357,1049465169229701254),(1358,75263601840979988619952188),(1359,1085473625619144864),(1360,1013432525732192432),(1361,36876591452328370553708631),(1362,481935193277063182),(1363,1090000317876494474),(1364,136905372786904),(1365,68725584314397),(1366,75264524615070225643348097),(1367,517964540790104138),(1368,544757697290793403921059741836),(1369,1085494518957547718),(1370,8412589094906856013966),(1371,72846451628423431014645902),(1372,132506990485703),(1373,74962366992199753001500882),(1374,35667370358692378021806087),(1375,15503646743),(1376,1089999768120082543),(1377,1818747),(1378,72846303851798961763590289),(1379,127008761258150),(1380,128658296504431),(1381,136355885252797),(1382,1089975025887764626),(1383,75566792792319196128297106),(1384,1090000314990665873),(1385,601709891712718831633801912454),(1386,596756016009306079611418329248),(1387,15772401851),(1388,1085496168560591049),(1389,132504104689845),(1390,876498424405501562999670620242),(1391,3210089287283032399889),(1392,133603213631654),(1393,4243192539750297198647),(1394,1121529364297031849),(1395,9187505488733100589209),(1396,136905372664009),(1397,8892389116998885998797),(1398,75566792796825545340256426),(1399,136903694917813),(1400,8228090130622240235674),(1401,134706416484541),(1402,75264561576132710451806408),(1403,132502963167313),(1404,14564253847),(1405,136905506881717),(1406,4722803382617142657056),(1407,2048224),(1408,6752310025041842798618),(1409,127005875183751),(1411,1121529911972421813),(1412,106115422879917),(1413,1917051),(1414,16241320023),(1415,517963990832963654),(1416,74054676404190571306074248),(1417,1126034609567867034),(1418,1094497319091937461),(1419,409875398806396960),(1420,900812295659192457),(1421,1117027411990945952),(1422,1085481872359006368),(1423,1094477525197996179),(1424,6604483882421463040082),(1425,614091407615175588478832771220),(1426,136905574113449),(1427,129205167079578),(1428,837755296758890518),(1429,75566829717335840614752390),(1430,37783433386475137605541914),(1431,3357663239872708845585),(1432,596757225045801650684908077250),(1433,1121528813870399705),(1434,9187568541327712329888),(1435,36876480731318336772235290),(1436,8855473053671812415550),(1437,136904768463029),(1438,37783396492999086156800060),(1439,74962293200719305290121384),(1440,614091710584585833374241366214),(1441,1089941486487584830),(1442,819708464737247286),(1443,128655075172406),(1444,8523220014248271020054),(1445,14027415695),(1446,1572927),(1447,1022375945392742442),(1448,1094503917571219669),(1449,1094503917571096746),(1450,564568668109027014758045581457),(1451,1058452577677959344),(1452,38689795484596856615600145),(1453,51384586785435164030238752),(1454,14942272563556993163270),(1455,8412728729037172129949),(1456,616563659772440733439828803708),(1457,1126002723327918234),(1458,131953610055734),(1459,127005405356167),(1460,6863008500583537836054),(1461,132502762373262),(1462,14564352146),(1463,1121529913046163637),(1464,127005405561001),(1465,1053944578527314058),(1466,1053944579198648486),(1467,616566986015765833424005963970),(1468,132502292406414),(1469,127558852821161),(1470,8892389111500186714283),(1471,62126769537041),(1472,1080962878159519873),(1473,1126003273486385299),(1474,9187577550721627865222),(1475,999899180485656630),(1476,133048557854747),(1477,409861653098897422),(1478,8928800659505318387774),(1479,1117025214511497389),(1480,75264487757631218826027176),(1481,1008921229120831632),(1482,864795044317855900),(1483,1022411130838671439),(1484,873796744135131270),(1485,75566829861463123251609746),(1486,9224462010781151740043),(1487,4612194960923368357905),(1488,15503646870),(1489,594269253052284707478461349920),(1490,1126029664987136209),(1491,16107184206),(1492,8929260029966650556478),(1493,1982587),(1494,1876088),(1495,132504104689837),(1496,35667554925223303713710118),(1497,8855495625552797589643),(1498,127008760782983),(1499,576525630872141886),(1500,1121528813870399654),(1501,792726997066579990),(1502,1121528814205796553),(1503,1126036812416835810),(1504,1121496924610199720),(1505,508960090113040416),(1506,48384350765111),(1507,9224457530823977312367),(1508,102265051004955),(1509,1080966175620202523),(1510,8892389113697800659114),(1511,12214788186),(1512,75564800543959785789390982),(1513,1089970077414260850),(1514,1026926829993599111),(1515,68915929924028158407221394),(1516,70729134154481967786213514),(1517,824256592504684558),(1518,837768498281513018),(1519,98967590600794),(1520,950360136890900614),(1521,16108011631),(1522,4722915986902954631230),(1523,1026919682899542184),(1524,7121267467952061546630),(1525,12483739711),(1526,9224245838549129494698),(1527,9224245838549129494701),(1528,4280162600086766542898),(1529,127008761233591),(1530,864790096045736000),(1531,316950432567998533234546139168),(1532,4722897970854976249918),(1533,1085496168627437740),(1534,105555263930382),(1535,475403131298755763646683553806),(1536,131951060025418),(1537,72846193216376564033650855),(1538,127008760971398),(1539,1094503917571063974),(1540,8560307169275436130368),(1541,1094503917638443174),(1542,837764649587949706),(1543,1126002722790916238),(1544,131951059804241),(1545,8966176092744169808059),(1546,9187564043223428407462),(1547,132503433453707),(1548,1117024664487215270),(1549,72846340947976033335263408),(1550,129207784398986),(1551,1089950282781990928),(1552,8855000168563441623069),(1553,8302034751048058667164),(1554,819711762869313590),(1555,106115422920864),(1556,878308042290372780),(1557,126458870489184),(1558,1126029114627145915),(1559,14832705692),(1560,6899906541816393212043),(1561,8892389116999019921579),(1562,129204428611723),(1563,127008761053319),(1564,11342585991),(1565,93469830946951),(1566,75566719221522278862897286),(1567,8412728724089973784721),(1568,11812397191),(1569,127006613627056),(1570,106664910258342),(1571,1062978720112394410),(1572,1126032413766205613),(1573,1121530463741853863),(1574,100617260769451),(1575,9039909001650465210507),(1576,616566985757479887895810031776),(1577,134705611301043),(1578,8892357563211104788648),(1579,1085496168560730313),(1580,1121528814205984944),(1581,9187491964738602279041),(1582,616567288468599684212614488240),(1583,133606770761839),(1584,8892357580805304238225),(1585,9261369030620455633052),(1586,1117024664621359272),(1587,136904701657257),(1588,129204227285134),(1589,116562394153159),(1590,6862999541770311876754),(1591,136904701575369),(1592,72846525446946367144100034),(1593,68917073752787108832157841),(1594,1117024664621293736),(1595,128655746359360),(1596,136354475475033),(1597,12953395360),(1598,131955691233424),(1599,134702456807590),(1600,126456320352314),(1601,79173159346191),(1602,1053965468308422745),(1603,72846193189352766977687718),(1604,35667554893689309088047126),(1605,1085492319867273425),(1606,11812520075),(1607,1089973376687440038),(1608,837749804301860987),(1609,1121530463943221474),(1610,37887561902406369043334250831469977736),(1611,15637749902),(1612,4612235521361185701980),(1613,8634098642579342327975),(1614,75565021909394467344015494),(1615,1126029113486319786),(1616,7121262966551994310710),(1618,8486078801736826011710),(1619,7969808679346547925128),(1620,106115020071065),(1621,106114214731921),(1622,517963990832963606),(1623,576525631207882811),(1624,616563056342643179739413627014),(1625,4501523517975896342554),(1626,4722929486155488034848),(1627,544988887132012576),(1628,4722915986902753075262),(1629,136905372278899),(1630,132504104640691),(1631,563014832191529022),(1632,32439284244505),(1633,1094478076094898346),(1634,9224489063168194543794),(1635,37783433413509929845137437),(1636,100616723685511),(1637,554640662471487170416713400349),(1638,16107962497),(1639,1067481767030948006),(1640,132504104689821),(1641,824256598545416326),(1642,105565599522880),(1643,14027415690),(1644,9150679563924799938729),(1645,56825306493165181198278796),(1646,8670974116327983480970),(1647,16779141349),(1649,16175112368),(1650,126452159406151),(1651,1058448727910523015),(1652,12282093703),(1653,563013181447528477),(1654,1121530463741468839),(1655,1126033512673271955),(1656,131956428898385),(1657,8929278044364891603006),(1658,138004951490731),(1659,8264843976939003379744),(1661,136905574195431),(1663,75264524628587072376348825),(1664,100617462005907),(1665,1053967119656853683),(1666,133602945179814),(1667,9224453029973129003178),(1668,1026926829993599118),(1669,1121523865665396945),(1670,1116991675178483832),(1671,69518547821607545739591696),(1672,1085496168627699853),(1673,8854941592625858396177),(1674,85772310077578),(1675,864776896872423488),(1676,123158188490785),(1677,123158187851809),(1678,10470252679),(1679,129204428841126),(1680,124806650757288),(1681,9150666051479267631272),(1682,8412557571359201657000),(1683,1026919682631073959),(1684,8412526040113757872262),(1685,12953542829),(1686,4612217505313005887550),(1687,1090003059340124272),(1689,1116978477884440669),(1691,100617260228694),(1692,106115489947815),(1693,9224241334399477915815),(1694,109413689245831),(1695,1035933474257379361),(1696,133603213631623),(1697,8412557571358731862166),(1699,12953551017),(1701,137455598461123),(1703,1004408832326557877),(1704,4464630029828476837910),(1705,9187491977930661314694),(1707,1126002723126616203),(1709,1004405533523132563),(1710,846779546565165203),(1711,123708011520145),(1712,9224453029973129044138),(1713,15503646898),(1714,8523422685585472848022),(1715,7084207325725359611937),(1716,136905439903924),(1717,127006546411689),(1719,4722915986902954401854),(1721,123708011577497),(1722,864793391291703329),(1723,1053941280395296874),(1724,12282306710),(1725,409871000759697425),(1726,581890458266038818775526473760),(1727,1026919682631098536),(1728,74962366960670154341843112),(1729,98967590600782),(1730,1085473624478261383),(1731,549472143847800858),(1732,10469466139),(1733,68917073752772812697968785),(1734,123152483745867),(1735,316941969902793790093227679776),(1736,69518842897454580157906970),(1737,481935743771074619),(1738,10200997911),(1739,517946396499173398),(1740,1008905284121591904),(1741,544755279439118145865691332752),(1742,66496823744058005491163275),(1744,4058747614811778531342),(1745,102264782405655),(1746,12215058455),(1747,123155504037921),(1748,58337017233056073467568161),(1749,1035926881885814886),(1750,544998782938046489),(1751,16644006008),(1752,549472143847866394),(1753,8966176069101918019757),(1754,4722659250934311747609),(1755,576496490458308633),(1756,128657893744736),(1757,576527830432464955),(1759,114910240563337),(1760,16711983320),(1761,85216312164374),(1763,837769598330101899),(1764,1035911484024561697),(1765,1099011913835569335),(1766,106115489857681),(1767,824256592504684570),(1768,106114483200145),(1769,436899195794989070),(1771,78621188775968),(1774,106115422724241),(1775,837770148085809267),(1776,9224218816401206624403),(1777,129205569691814),(1778,9150666051479267491982),(1779,842259452384034902),(1780,6973711533059362496566),(1781,1067478468093370536),(1783,13691871375),(1784,132502560841867),(1785,1126029114626932875),(1786,102816149545099),(1787,127008760971407),(1788,4501523500931586908202),(1789,797205857883873312),(1790,136905574064281),(1792,1121529913650503849),(1793,562985691509096480),(1794,596758131924678838390158278832),(1795,563013179299782685),(1796,75264524655624065786445995),(1798,616563056637872157411526312093),(1799,1094503917570801798),(1800,1126029113016328365),(1801,9187568551774012203175),(1803,564568668182813981154997411985),(1804,4612231018861271253048),(1805,1099011915513651410),(1806,106664910258345),(1807,563012080190840849),(1808,16644980855),(1809,1085494517279621265),(1810,127006613626929),(1811,8634112134683976319087),(1813,4501487489178541875226),(1814,5050916747325275241643025536123037),(1815,6862625694617493258272),(1816,8929043849485605928986),(1817,75564948117910726198395034),(1819,1067475719784079514),(1820,127008761110662),(1821,7919394838),(1822,3288653839),(1823,119302850756663),(1824,977344347165614135),(1825,292768062384513038),(1826,62871559003796005113151628),(1827,85767141990461),(1828,14564352155),(1829,75566534560422910170972302),(1830,47832514355250),(1831,1121528813870096557),(1832,819740902410608672),(1833,136349106495504),(1835,131948845293658),(1836,16108044399),(1838,1491007),(1839,136904701427881),(1840,837748700830187535),(1841,126456051982423),(1842,1049461873043996824),(1843,1121523863920238758),(1844,102815948218510),(1845,316948316947814207633490182169),(1846,16242262139),(1848,1053965466362183771),(1852,1026921332435419304),(1853,79171347521552),(1855,131951865233435),(1856,571986937804181823986657099808),(1858,450647957696258802767454535709),(1859,68916999808162835327156380),(1860,6862837363796221280272),(1861,1121528814003601498),(1862,1089933785946128398),(1863,133051376918556),(1864,1007675),(1865,1089998115900416169),(1866,1116992773615968284),(1867,12214550551),(1868,9664684048),(1869,1094501715594895529),(1870,15571148995),(1871,6715051742027816812576),(1872,136905372786777),(1873,132503433461929),(1874,1080962878159519856),(1875,74959156740739995114332192),(1876,1094478076094898330),(1877,1121530463137849511),(1878,8966122025356365111451),(1879,8670987650767372263578),(1880,67404514305009850864844948),(1881,1103507265045233832),(1882,12483518599),(1883,819702966171992090),(1884,837769592356388891),(1885,68009641239055374371422353),(1886,136905372663977),(1887,534850549461091679044518412422),(1889,873798942822842502),(1890,7969817691493806317718),(1891,9150404786069051392062),(1892,1085494517749383337),(1893,49482385825851),(1894,67404772626995722361127058),(1895,8966135555946456694937),(1896,409875399209050141),(1898,73148240181321486027882666),(1899,8855491120847081283680),(1900,16107135088),(1901,1080992561818869838),(1902,6973711527561803710492),(1904,136903694721205),(1905,1116998272918601785),(1906,1116978476005138460),(1907,7969952794534623781000),(1908,15436529783),(1910,7674638256168789745799),(1911,16242229367),(1912,1008908577555087382),(1913,1085496168627544240),(1914,128649974784093),(1915,1121529914053157045),(1917,16242073755),(1918,436899197472923677),(1919,1121528813870252141),(1920,136905507012789),(1921,7084067686645966045206),(1922,1121529913449144499),(1923,14228807835),(1926,1085495066498539680),(1927,137455330025667),(1928,864793391291850816),(1929,8965991418767879520390),(1930,1026919682966642856),(1931,1049464069583937707),(1932,73148424621736776397291639),(1933,126456051982451),(1934,15704481907),(1936,4612235493320014774298),(1937,8892353066758370107560),(1938,136351656632410),(1939,85771571437601),(1940,136355146326136),(1941,9224466536920633409704),(1943,136351656673399),(1944,3579024168759035404305),(1945,132504104411281),(1946,1053968764628787306),(1947,8966176092743833985205),(1948,111608014168081),(1950,16241868923),(1951,1116994974384054330),(1952,869297544232149145),(1954,106115422855328),(1955,15436046438),(1956,83568118734881),(1957,123708011552925),(1958,873798944970449034),(1959,8264979093723850334240),(1960,70727916309038398219673632),(1961,69519949702101203431981085),(1962,869297544030847121),(1963,409861652897472526),(1964,105563317608481),(1965,102266796204086),(1966,85772108308513),(1968,8412584591306959995019),(1969,810742502202146832),(1970,1094503917571096749),(1971,56220806680826231355064352),(1972,16175112400),(1973,83571206004825),(1974,409875398806208537),(1975,725148263845945392),(1976,106114214764689),(1977,1035877398157582407),(1978,78619443724310),(1979,1053947873035296801),(1980,15436013658),(1981,126452159668311),(1982,16643973210),(1983,136349911801884),(1984,136355548946544),(1985,1089975026156232870),(1986,680086978603253777),(1987,4722915982504236867646),(1988,864726316786909206),(1990,132504104444049),(1991,102259816136726),(1992,8633913954306984509462),(1993,8965959893569615552647),(1994,1080980472493310064),(1995,4612194978517702271008),(1996,1121515066753458342),(1997,12483264539),(1998,136355684073591),(1999,4243142982560129671193),(2000,1126033510593151158),(2001,1117021362663121002),(2002,16644964481),(2005,133056342974542),(2006,3579078211954563874838),(2008,1085496168560328873),(2009,1085496168560468137),(2010,10201784459),(2011,102258473934875),(2012,106114483224733),(2013,128651182702618),(2014,58337017233059922631131160),(2016,75264561576132708438302900),(2017,1116994972370542650),(2018,69518547749554899504316442),(2019,9150161588389832933438),(2021,1040455771018895529),(2022,72544183117864100659150907),(2023,126454307151900),(2024,837753100084912186),(2025,702645111263797276),(2026,4612231017210728382493),(2027,534850550014494001255939178630),(2028,4612231017210325721117),(2029,12953395233),(2030,837755300987248698),(2031,83572548124705),(2033,8892384600202501554342),(2034,85770228736025),(2035,136355549028477),(2036,9150454359204419666040),(2037,8929093430319905046642),(2038,564568668182777957857818312857),(2040,9261382549664131637373),(2041,4169428079254035374094),(2043,1040456870329155752),(2044,1053925883809448025),(2045,576525630872076350),(2046,7158178974346951868550),(2047,85771571175457),(2048,1053965470992777249),(2049,105559626563617),(2050,123158187950113),(2051,123158188458017),(2053,8929061863882639147040),(2054,105563586265121),(2055,107215268880409),(2056,70729244411561309987405850),(2057,409860005374984217),(2058,9187573055923462799541),(2059,72846488431801645016768544),(2060,128655746261056),(2061,15704383578),(2062,72846414748453779461824657),(2063,126456723005504),(2064,126451287015503),(2065,15435948122),(2066,8634085085595334041626),(2067,1121528813870252205),(2068,873801143523885190),(2069,1121515067424448672),(2070,409871001162571793),(2071,576514084792041504),(2072,131947905630289),(2073,105562780581921),(2074,1085494516071407758),(2075,132506654941329),(2077,50583642456123),(2078,1117024663949393998),(2080,8633954479007049834522),(2081,684613669854126137),(2082,1053912689468620862),(2084,9150404801464227528795),(2086,1121523315909255337),(2087,72544182816121277968515150),(2088,75566829870458227945439386),(2089,9187564044875917402320),(2090,7158178970497184915590),(2091,619043469044415206317796597894),(2092,1008911882129981473),(2093,15033442382),(2094,1022419930287661190),(2096,78619242397722),(2098,842259452384034894),(2099,68916999808162835058630795),(2100,85216312164366),(2101,5071082778171714869998939439300640),(2102,355820108851134481),(2103,125904550895649),(2104,1117015860943790113),(2105,1008906376451637281),(2106,128653062004760),(2108,596755109204256393999374745760),(2110,9224466514930870706315),(2111,72846082666532452075839521),(2112,136355683680375),(2113,136355146301551),(2114,15704490095),(2116,133049564938337),(2117,1089933788496765019),(2118,136905439977641),(2119,279255614637711374),(2120,1094477519627337751),(2121,1044962122311278786),(2123,8928800659505587011646),(2124,8965941876972485673080),(2126,133048558166049),(2127,409861654910779406),(2130,9003105606939090280629),(2133,564568668108990981562980049041),(2135,9224214310601817776275),(2136,6715024718230358065181),(2137,864774695634083857),(2138,864774701003046945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c586826117b5 0x2d343d584691402 0x3482234c3fd161a 0x1eae0e084d31e02) (w 0x1c7c68289cb1e55 0xa363d5828d0f56 0x1bbc62182011691 0x1c4c2d387210b56)) (q (w 0x16ac37782930196 0x1674394828d169a 0x16ac37785a70e42 0x1bbc0e28b0d08d2) (w 0x11a42d387210b56 0x16340e78afa851b 0x16e40e747ab84ae 0x212e21785c0839f))) (q (q (w 0x1bbc2d3883d0e41 0x2ed460649cb8b56 0x28060e28c050006 0x1eac4e584f117ba) (w 0x1bbc3908729051a 0x169c58685ab08d2 0x62c4d9428d8b3a 0x4642fd895e88d3)) (q (w 0x3ba44238d909397 0x17ec5fb87ad0232 0x17ee40f85a70bda 0x934774881311e1) (w 0xb4408c85f31b62 0x17ee2d385fb0e76 0x10d2409c6150ec5 0x25f41f588df0c9a)))) (q (q (q (w 0x2c166718cfb1552 0x1fea5a4c2f502ad 0x24f42e04c439fa2 0x1a9c22b904e9947) (w 0xb0c2c2877120ca 0x2b5c69d82d7057e 0x6e4695881b1b06 0x17dc3bb8783038a)) (q (w 0xbc1458b4d01ca 0x35dc59e8fe8857f 0x219c50286ed1fd6 0x53c0e281b9164e) (w 0xb3415b82d905ae 0xafc1458b4d01ca 0xade5a682bf1a72 0x17c4256903d00f9))) (q (q (w 0xafe5a680e50bfe 0xade15f82b7051d 0xade15b82f30e29 0x397215fc1dd08fd) (w 0x6e469242b7856e 0x206e14982911a56 0x2d3472e82b70eee 0x142215bc2f30e2a)) (q (w 0x1de43c1876f0b4e 0x384c4e6881d0efa 0xa4c1488ba11586 0x33b23bcc07d056e) (w 0x3b6c494828f1202 0x1e0c35382cd139a 0x255c1828ac31f82 0x1f40d6822b11b2))))) (q (q (q (q (w 0x1fcc38a49018e2a 0xc1c11b82b702b2 0x33b46c18277060a 0x1de4065807d0372) (w 0x3eb43b949299202 0x33d466487711aa6 0xd7427d84e10c0e 0xc1c57c85bd02b2)) (q (w 0x42644548f9904e6 0x16b415b823117ae 0x2b43a480cb11b6 0x11c259ec07d051e) (w 0x56438a82e70306 0x2cf418583051152 0x32c38a89011252 0x6e45ba44718ef2))) (q (q (w 0x17ec3e9477997ce 0x1e8a2fdc5a71ef2 0x184468645c38b86 0x2e9c23849019d4a) (w 0xa4c065899888e3 0xa3c1ae8a029253 0xd7612b8afb1e02 0x2cf67cc827312a5)) (q (w 0x1f925bac8a9060d 0x229403e49d793ae 0x33863048780974f 0x32f45804cf980fa) (w 0x4644108067156e 0x1d2467182b70ee2 0x8e442081590ee6 0x1a9c0338dd29603)))) (q (q (q (w 0x1eac5f388d91256 0x338c15b87710bc2 0x12d418286070ee6 0x1f44ab87151602) (w 0x2c06238823920b6 0xd7a542ca8502a1 0x1f458081a709ea 0x1d24238823920b6)) (q (w 0xadc65e8dce9603 0x21040c18bc902b2 0x178267ecb0108e2 0x14c2df8c470b16) (w 0x156c03a864d093e 0x2f9c10882031256 0x244c49481c319fa 0x11a40ac81830d4e))) (q (q (w 0x181c420830512ae 0x11c411c8ce300fa 0x244e58087150e92 0x2ab4494ccf90f05) (w 0x2c0423882390616 0x6247b344719226 0xadc17c830b02b2 0x2a8423f49138ede)) (q (w 0x5647b34aa188e2 0x156c108830913be 0x1a3c3b782b71542 0x3d9a550c47108fe) (w 0x21246b981590306 0xadc4898aa11b06 0x8e4238847f0ede 0xb0a15fc471057e)))))) (q (q (q (q (q (w 0xb5c18282151b86 0xa3c0dc81c31a52 0x34ac40d88350196 0x2e9c46d84dd02b2) (w 0x11c615f82b7033e 0xc1410a8d5d01cd 0x6e40e18d2905ae 0x34ac40d84ad051e)) (q (w 0x166c256c8db108e 0x11c623881dd057e 0x67a40dc8c3051d 0x1374437899b092a) (w 0xafc2388baf1036 0x2b9456d8d289187 0x206c5d781bf1186 0x230e23882bf11b6))) (q (q (w 0x27ec76649139252 0x360c69282d70522 0xafc3bb87490c0a 0x11c434788c49253) (w 0x1e0c3b8877f0ede 0x231648982bf033e 0x9146b98a770d09 0x1dc41e788c51252)) (q (w 0x67c3b7877f0f02 0x230c23882bf1226 0x2124465828e9187 0x81c2ad48c5848a) (w 0x8fc16c84971986 0x67c4628929153e 0xafc461826108e2 0x8fe15f88c31336)))) (q (q (q (w 0xafe01980311299 0x27ea238c02b1f25 0x2222461d0af0406 0xc6c4b048899a42) (w 0x330c4fd8199033a 0x13dc60d48c58bba 0x232e2628dea89ef 0x1cf2444c8891afd)) (q (w 0x892489c70f0bae 0x57432d49299eea 0x1e624a6cfff0d46 0x3945a649fb9ce2) (w 0x2a861968aea81cb 0x25da556c5dd20f9 0x22ac0c349778bbe 0x2b6e2ef8c2c9157))) (q (q (w 0x250a572c1f11799 0x91c562432b8656 0x295e1778a569287 0x423a562c1811d75) (w 0x18541554aeb85e6 0x231655688c48557 0x415a556c5dd1655 0x17748284b018bba)) (q (w 0x2f360d58cfe9657 0x9d25e3cbc717c5 0x3da449d48ef91de 0x2fe62d18bf89277) (w 0x2ad2616ce9d2125 0x316c0c341b38366 0x79e0c881e6956b 0x363a24dc5a70935))))) (q (q (q (q (w 0x59c7354c5b85e6 0x33f62a0847c99f3 0xc7a30cc6191d01 0x8d41a7431f82f2) (w 0x2e8e0c38ba2869f 0xe32020c1a70081 0xbbc3fa438d8bde 0x18fe2a0863e8bdf)) (q (w 0x623fac1791929 0x134c28f401985e6 0x2dac0298c470ab2 0x8bc0f6821f0a5a) (w 0x23be57288ee80a7 0x42921dfc60f077d 0x8b4020460f8b1a 0x2fa61188be88083))) (q (q (w 0x1a6a31fc5a30c7d 0x32145124c9594ee 0x1d7a512c77b0f96 0x141267fc7510baa) (w 0x11fc5d34505844e 0x60c4c686a8974f 0x2954329498d8882 0x1992694c6510cc6)) (q (w 0x2b7e3c2868915be 0x11040ac8b8b1319 0x8fc56f8d2900d6 0x62c0c1818902b2) (w 0x26365d3807d0882 0x1ae43ec8a410f4d 0x1ac0ab4d298fce 0x19cc59787a69a63)))) (q (q (q (w 0x2cbc33a4d358d72 0x34d430487a90d76 0x62c0c18159047e 0x26364c685f1174e) (w 0x2cbe33a86090ce5 0x241c1ce8f730f09 0x34e64208fa4920f 0x1ac7b14d3b931a)) (q (w 0x352640f8b389a8b 0x2dd46a781c5109e 0x110411f8c7b1a8a 0x26345d38d3b00fa) (w 0x8ac49583089a77 0xc244208d3a8613 0x2e9a184c067131a 0xc261848d3b88d2))) (q (q (w 0x326a6c98d1081 0x33763028cdd19be 0x1f47f8844108d9 0x2e9c11f89010dda) (w 0x26347a2407d9a9a 0x240463d807c9203 0x11f203ec98d184e 0x3fcc3cf447d8b3a)) (q (w 0xf542598d229203 0x263463d807d1a9a 0x199448087a29a9f 0x353c6a449018f0a) (w 0x1f44278d4d1fce 0x2ce26a7cba70882 0x378c2364d55909e 0x35541ea81c516ea))))))) (q (q (q (q (q (q (w 0x8fc63d8d4f1c42 0x1104302807d131a 0xf566a68fe7174e 0x3eda236c85d0c05) (w 0x77c4f74d4f9b12 0x19d40ae89b093df 0x1f4184872b0d76 0x2a22184cd3b07aa)) (q (w 0x58c34d89df05c6 0x1f2433a8f9b132a 0xf54220807d047e 0x1f65d3830905f2) (w 0x1f44da8dd10dd9 0x2e9c1ea830905f2 0x1f66a6859b131a 0x62c34d84090ce9))) (q (q (w 0x1f411f87b7108e 0x2dd2184c60b0c2e 0xc1c42b82771896 0x1f4264830909ba) (w 0x21d41854309824e 0x1f42d68bad060e 0xf540ac847a87ab 0x1edc3e988470d36)) (q (w 0x182c30b85f100fa 0x2f0403e43098612 0xc24305879687ab 0x1edc0c58c828613) (w 0x11ee67a84e08813 0x33b22cdc409047d 0x215c4c6cb7504ee 0x1f42cd8a89860e)))) (q (q (q (w 0x13722cdc60b0c2e 0x182c184859b0812 0x49c03e823f0c2e 0x56473f81528613) (w 0x8fc0c5866f00d6 0xc2409385f1199a 0xc2426e8a888613 0x1ad2184c07d024e)) (q (w 0x2704204c6bb0c16 0xf5226ecccd0612 0x60c17c84dd081e 0xc261848ccd0812) (w 0xc2c104898d07a9 0x103e63d807d060e 0x1ac433588d714c9 0x13744278f8689bb))) (q (q (w 0x103c0c1818b0612 0x255226ec23f17c6 0x56411f89950306 0x42c1698a848b37) (w 0x166c32986178cea 0x5640c5818309ba 0x269a26ec84f081e 0x8fc26e86591b46)) (q (w 0x62c0ac807d108e 0x3fcc39044dd881e 0x62c179865900d6 0x1c5c20784dd047e) (w 0x2a1226ec4dd05e6 0x2f2c16982f30b9a 0x137435a87250fc2 0x1376207818302b2))))) (q (q (q (q (w 0x1ac2cdc5bb1741 0x8fc26e840f02b2 0x138428c8b7292ab 0xc67485199992) (w 0x23447cc8b8515f2 0x255c30380ad17ae 0x1c4c0e28d631742 0x16b45d682f30882)) (q (w 0x185c32c444180fa 0x110442789550ca6 0x60c0c5815909ba 0x7c41c5440f881e) (w 0xb5c1ea44419766 0x206a26ecb09060a 0x12b403e4617838a 0xc428c440f881e))) (q (q (w 0x22e43038b9919d2 0x7146b18ba11036 0x254c7cc44ad80fa 0x181c6208d0911a2) (w 0x12b42d68bad139a 0x2b440d840f08fe 0x1f4674828f0526 0x12b459e8fc08a33)) (q (w 0x206c147840f08fe 0x2f6418248d180fa 0x33a428c8bd512a7 0xd7440d85ad175a) (w 0x103c23f84ad11a2 0x206c4a9451980fa 0x8ac614495380fa 0x1d40bf863892ab)))) (q (q (q (w 0xc2c4a981591462 0x215431b83ad12aa 0x14644e68ec30daa 0xa4c05688d106ba) (w 0x12b403e823f051e 0x142228cc40f08fe 0x1e1c3cc89cb05e6 0x188c3db871b0d16)) (q (w 0x78c76185c301c2 0x23642b888e30522 0x9dc0ac8779140a 0xc1418584dd0b8a) (w 0x2eb403382190c0e 0x6e411f8be30b5a 0x12b428c8c4b0386 0x78e03e840f08fe))) (q (q (w 0x1f41ae8a5b07a9 0x11fc25685190372 0x2bd20f1c1e3081e 0x541908465080e) (w 0xd760cb86d50c6e 0xbcc32c8fd108c9 0x28943c74465997e 0x19d417989a68a13)) (q (w 0x1afc30345c38e56 0x18e6207847f03c6 0x119628484650b85 0x18e4232883f0f59) (w 0xd743c489631dde 0xc140658159046e 0x9dc2c88291060e 0x2f8c0f18a051c26)))))) (q (q (q (q (q (w 0x11fc2568c4b047e 0x14640e1807d081e 0xd760ac8f4e83c7 0x310c232c2f30fe5) (w 0x30440ac80cb12c6 0x384c148830706ba 0x9dc18282370612 0x78c4e68ad71f82)) (q (w 0x11fc25685191896 0xd7611f807d081e 0x70c1ae84650d85 0x56470982910196) (w 0x9dc1828237060e 0x78c4e68ad71f82 0x11fc25685191896 0x3f4a0f1c07d081e))) (q (q (w 0xd763fd8f6b1462 0x12b63db85cd0e35 0x3cf440c847f1399 0x36344884509881e) (w 0x1ac7f987868a33 0x103c3d886670f5a 0xc245d445c3847e 0x1426179850917c6)) (q (w 0x2f8c28489cd120d 0x8fc03585c31822 0x39ec62d86628a13 0xc242e185090cca) (w 0x103c23f85c31052 0x1edc76b8c988613 0xf5461888e30c46 0x34ac56b81b91616)))) (q (q (q (w 0x8fc0f181f3029e 0x312c2c2840f033e 0x67e03e83091036 0x206c0dc823709b9) (w 0x3d82184c19f00fa 0x312c0dc850984ee 0x78c03885ad175a 0x67c03e8237060a)) (q (w 0x8740f582e68b87 0xc2c0bf85c31152 0x78c11b8071060a 0x14220bfc309033e) (w 0x2eb4625821903a2 0x2dd45eb419f8b5a 0xc1c185819f051e 0x16b45d6817f02b2))) (q (q (w 0x78c005800f00fa 0x1a2c49a879882ff 0x221a0cfc71b0cce 0x67c311872505e6) (w 0x32c402483890892 0xd842878517128e 0x56407b8af909c2 0x426418383c71f32)) (q (w 0x8ac43a823717ae 0x11fc4ab89ad0c0e 0xa3c40d82930196 0x1f42d68bad047e) (w 0x2c0078003081e 0x5fc0e2817f03c6 0x2eb411c8c0281ef 0x1f440d80f70b5a))))) (q (q (q (q (w 0x67e727851c82ff 0x138c26783390f0d 0x235411f8c2b1676 0x6d411c89570f5a) (w 0x226423f89cd1f06 0x78e0bf807d01ee 0x147c1b883b91725 0x14b40f680530ab6)) (q (w 0x42346b483d509e6 0x255c23f89cd096e 0x78c03e80f70472 0x235445f84cc83c7) (w 0x16fc307821d8f66 0x2cec13b81b509c6 0x1eb461588991152 0x8e44ab81e3096a))) (q (q (w 0x332a184c07d01ee 0x844356855b00fe 0xc241ea88d91256 0x1c6c17981e3144e) (w 0xc2c0ac8899047e 0x1f407b817f0472 0x198c79886a883c7 0xee646b8fc48613)) (q (w 0xee423c83090e2d 0x19c2ad83a100fe 0x8fc46c892b0422 0x8e44ab830b1132) (w 0x3dc07281e302fe 0xc2c0ac8154847f 0x32c03380f70472 0x22641738cbd0522)))) (q (q (q (w 0x8fc07b80e502fe 0xb845f483d481cb 0x226467480e51f1a 0x33da072c23f01ee) (w 0xb8413b85bf080e 0x234c5b08d7f0c1a 0x2eb411f80e50442 0x5644ab88990b5a)) (q (w 0x1f407b82390616 0x28fc32640e583c6 0xf54108855b093e 0x16b45d68cbd04d6) (w 0xc2c0bf889901ca 0x334c03e80f70472 0x2fa403a800f0016 0x33a4072884708d2))) (q (q (w 0x62c4f5417f80fa 0x8fe42080f683c7 0x2daa184c23901ed 0xc1410180f702fe) (w 0x60c17383b98612 0xc1413780e5047e 0x2ebc41a426f8612 0x1f407b85ad175a)) (q (w 0x18540cf426f84de 0x170424f855c833f 0xc24072823f01ee 0x2df40fd43c780fa) (w 0x261c5c2849f0016 0x5fc13b82210b7e 0xf1c27a84dd07aa 0xc14072823f01ee)))))))) (q (q (q (q (q (q (q (w 0xa44147802f0612 0x1f61dc807d04de 0x1eb2072c05719ad 0x11e43b940f7843a) (w 0x21c41587fb0f5a 0x6bc03e818718c2 0x3c3c20383a11c9e 0x181c24985590b72)) (q (w 0x5fe10882090ab6 0xf242bf80711e25 0x3c3c249817f07c6 0x16e4033855b0c0e) (w 0x5fe10882090ab2 0x87631484790d95 0x1ebc3b985190ccd 0x61c41587fb047f))) (q (q (w 0x24f2137c07d137a 0x3c6f8826f076a 0x6bc03e8087043a 0x19c10f81c31c9e) (w 0x156c1d0820316d6 0x98c20382110412 0x5fc2ed84b5039e 0x87c0e185591c9e)) (q (w 0x824108820316d6 0x4c630807482ff 0x3b0c10e874c839f 0x162c1d08067039e) (w 0x1c820e7c1c30b7e 0x2f6a10ec5a70bf6 0x9be03e8b4d0ae2 0x2bfa184c07d17f9)))) (q (q (q (w 0x37c4326882b04de 0x16fc2c581cf001e 0x393c0d7807d02fe 0x80c5b58067043e) (w 0x5fe10482110ab6 0x355c0ce84b912c1 0x9842ee8d5b0522 0x87c0e1817f1336)) (q (w 0x2ec20bfc2090406 0x1924713863311aa 0x22745fe41cf8c52 0x6d403e81cf11ba) (w 0x32c033821f0386 0x554483903284df 0x37c41dccb4d137a 0x19c03e80cb04de))) (q (q (w 0x1564271820316d6 0x69c097855b0742 0x84413a8209035e 0x9be0bf8e4f096e) (w 0xad4303832f039d 0x9d4137829104be 0x80c10f81c3036a 0x844104855909c6)) (q (w 0x73e727817f096e 0x40bc224813b06b9 0x1fc07b80fd1eb2 0x393c0c380750782) (w 0x138c0d38dbf041e 0x8242ad83a10ab2 0x70c0da8b6b0422 0x2c1048203043e))))) (q (q (q (q (w 0x6b413580a70162 0x1f40bf8291039e 0x311a053ce4f137a 0x156c4de81cf9696) (w 0x9be03e834a84bf 0x9bc6b380e11eb1 0x20ac3fd426f80fa 0x61c07b826f1be2)) (q (w 0x138c0e181b500fa 0x87c12f83a10ab2 0x5fc2ad81cf014e 0x393c101821116d6) (w 0xee2137c4070412 0x1f413782b58782 0x73c05380cb00ce 0x824108855b0742))) (q (q (w 0x9be727820316d6 0x2bca15ac3a10569 0x9bc15a85bf0792 0x5fc0e780a70196) (w 0x1f42ad8b6b00ce 0x393c10482030422 0xd2e5a686c684df 0xd2c0708f590611)) (q (w 0xad407b826f00e2 0x97c0da81c300ce 0x73c05380cb043e 0x5fc1018b6b0ab6) (w 0x844104855909c6 0x3972053c07d1c9e 0x29ba07bcb4d00fa 0x33720bfcc1d123e)))) (q (q (q (w 0x73e3028c49069e 0x23bc24e8dc71989 0x181466e8d2303da 0x148212fc4b3039e) (w 0x14c117855b19ae 0x162029c52d03da 0x3584110426f8a6e 0x3c5c2ab42b5923e)) (q (w 0xdf42958ba50ab6 0x56409e889c8613 0x1a2406886fa8697 0xe2c48d826886bb) (w 0x3e6c7dd43b98c0a 0x4840258142878f 0xa94394404b824a 0x5ec7dc41218cfe))) (q (q (w 0xf562cf86028793 0x103e3b881190e29 0x127224fc1191c55 0x7b424c44b983da) (w 0xe2a284ccdd09bb 0xd2a15ac605056a 0x492287c1590096 0x7ac1124517809e)) (q (w 0x404c342451996e6 0x1400580748a3b 0x15c6086869e8a6f 0x1c3a04fc26d013d) (w 0x41c43a1426d9f12 0x170e44586ee8b5b 0x1c1c39f829d0fbd 0x6622880188c1f)))))) (q (q (q (q (q (w 0x1ca4228c8f10f4d 0xfae1f585968c47 0x18ce5a6807d17d5 0x1c8231cc0cb1651) (w 0x1c522d4c6ef0b52 0x14763b886f70a3a 0x36da35fc1591f71 0x1c54397868505a2)) (q (w 0x30d2363c1870dee 0x14444c04717845a 0x1c3a288c55b0aba 0x1ccc397865b1af6) (w 0x1e260dc8ae08f0f 0x387414781d91e09 0x1e0a3f9c1b9063a 0x19c5374829889e))) (q (q (w 0x326c312483582aa 0x88a312c1a7096a 0x1caa41fc0250042 0xb3e16786a105aa) (w 0x1dc2025c04b0279 0x8d462a48299052 0x1e042a187d0908f 0x369c65488cc90eb)) (q (w 0x146c4658522910f 0x146c1bd80589117 0x14ec39d437b8952 0x203c761451b8e7e) (w 0x37c38148bf92c6 0x1c3c2e98740919b 0xfa43f78b308ba7 0x21c03e80f491a3)))) (q (q (q (w 0x1e742ec871e810f 0x234e1d687248e3f 0x23560ac8c7b1055 0x2efa0c9c2350325) (w 0x244644588dd8b1a 0xffc5e28c251199 0x7dc40043ff8802 0x1cec24d872e9003)) (q (w 0x254e11a8e1c928f 0x255670683bd1495 0x4ac855845f09ed 0x2aa2095c0370782) (w 0x1a4227bc4e911a2 0x1e7c358878d14aa 0x150c34245ff8bfe 0xd642aa84fa8f1b))) (q (q (w 0x1c1c507865691a3 0x26365c680f492c3 0x26b639285390e45 0x110a087c10f0889) (w 0x10c43354443821a 0x270633185a71ca6 0x272e08681190d41 0x1c62502c8a10e4d)) (q (w 0x2d224e5cd891396 0x10bc5544a0f81be 0x1e7c27287a6944b 0x296e03382209497) (w 0x42aa532c15f0e59 0x29943524a89987e 0x8d407c855c94cb 0x6a44de84ed16f6))))) (q (q (q (q (w 0xf0485540f9834e 0x54406f8a6295f3 0x2bfe2558ae294c7 0x3962319c6331651) (w 0xa6c39940f981f2 0x11e45144b098d12 0x61c03583b10c06 0x1e8c816866e8763)) (q (w 0x195a514c7250e7e 0x1992594c6f102d2 0x35da598c73302d2 0x2cf66c18cdd0a82) (w 0x325a5b0ceb90df5 0x2f3a5b5c15500ce 0x1a524b0c5ab12c2 0x2be44a64a899512))) (q (q (w 0xafc1a04b75913a 0x1acc7688704857f 0x2e2c52f869e96f7 0x2e160af86b496fb) (w 0x2a263b18a890cdd 0xb145c185730771 0x388440d80868773 0x3d243974b83961a)) (q (w 0x83c1028cc29727 0x207c43a89d4841f 0x1e9c0c387290fce 0x544065807d1742) (w 0x1ae439482f30216 0x2e9e32a808685e7 0x1ca408582f30e16 0xe044be42f38d72)))) (q (q (q (w 0x2ac4354ba998b2 0x3ecc7914bad84c6 0x2661a68098975f 0x48c0c38f870e75) (w 0x20b4593434d8e62 0x407c63b834c9763 0x1cfc0b4866e869b 0x2efe74c86029767)) (q (w 0x1cb432d80832165 0x19a40414bc18e72 0x5940b486510cbe 0xf3c81d4bc19782) (w 0x161c1278bf09797 0x2d441a8833297b3 0x2f6e08c844696a3 0x1a625f4c44f0e89))) (q (q (w 0x1e543f187a708ee 0x2ff60b2869897d7 0xd5c2df83f10665 0x231c52b86949807) (w 0x1a6c7cd895e9823 0x87610e8086984b 0x1a6a4c1c2611305 0x3232614c6890b96)) (q (w 0x7ec1af80031536 0x8e451384990406 0x41bc39c4c319132 0x311e4f487c09887) (w 0x61c1778f7f0c05 0x14f417b900d0b96 0x1a9c1f785bf0d6a 0x1a940ac8c731846))))))) (q (q (q (q (q (q (w 0x1f047ff889d1886 0x308e17b8d1920fe 0x26ac817854d077d 0x2c9c5ca8976877f) (w 0x24e60d489388a9b 0x379250ec5991439 0x1ab25cacbb5038e 0x151c3014c4b9dca)) (q (w 0x184435688e31896 0x151e35c85c70b32 0x1aaa308ca1d0d71 0x358a50ec6a917b2) (w 0x161c5f88c4b849a 0x1a7c355853b0d62 0x2b5c35486a1143a 0x14f429c81dd0d66))) (q (q (w 0x1ae42a285470c22 0x7d44778d068a8f 0x18342a485e88c23 0x349c6908bb88a93) (w 0x28762d580f48bd3 0x3e5c3994bf184fa 0xb84171801098ab 0x11ec69e8c0498b3)) (q (w 0x162456e447b99ea 0xdac310896d0c86 0xc044dd458986da 0x2b767dc8bdc9377) (w 0x30c24a5c94b0cfd 0x143436e4c5b89d2 0x2fea0c8c191032a 0x26ec44c46dd9a56)))) (q (q (q (w 0x2df407a4c7799c6 0x5ec63b8c9700ce 0x1f407b830b02b2 0x33440c64b7d8dba) (w 0x1fc536418d96fa 0x26ec27a8c97114a 0x37744718899059a 0x172c36e830b031a)) (q (w 0x183465a407f99c6 0x1b7607b8602831b 0x1c22308c5df0c21 0x238e5a6807d05ea) (w 0x275c3d94a6da12e 0x38c43c949d7a112 0x112c1d4863a96fb 0xe8c20e84870ff6))) (q (q (w 0x107683c84a48753 0x111a63bcad70e4d 0x2760898151013a 0x29b65d5908914d9) (w 0x2fea03fc23900fd 0xa44054c9b842a 0x264c2de4cb1805e 0x180a65ac60503ea)) (q (w 0x177c5764ccb93ae 0x42c169863c99a3 0x1c9c3f28f3d0d6e 0x330422e89f885a7) (w 0x34241808709016e 0x1f0c4d5874100fa 0xb4c0ac810b044e 0x1c9c35b89d70fca))))) (q (q (q (q (w 0xb4e0338aea816f 0x1c9c35b8159016e 0x11760ef8b5a816f 0x18f60fa85df1325) (w 0x2de3e189bb016d 0x1d024fcc07d16f9 0x27e62e689f91e42 0x1f92575c5cd0c05)) (q (w 0x69c15649f993f2 0x2d6e29c8dba855b 0xecc47189d71685 0xf4406c89f693af) (w 0x1adc097872687a3 0x27de3e1810d0232 0x8241648b890e4d 0x2df608486050402))) (q (q (w 0x4644fb8bef0e4d 0x1d940d38b7d0f4a 0x2dc44fb4b7d8c0a 0x150c4bb81f50f9e) (w 0x464393877f119e 0x30ca4fbc10913ae 0x30ce1a7890909da 0x1c224fbc9f70f49)) (q (w 0x330606580df1742 0x1c9c16e8977119d 0x275c08681190d6e 0x8d45e987a50212) (w 0x1dfa4fbc9f716fa 0x275c4fb87dd0a7a 0x1f3c2a1877e93ef 0x2aa43f14b7d93ae)))) (q (q (q (w 0x5425e9c4070822 0x27dc660c8e31982 0x1e94845838c99a7 0x1dfc4fb85f5213a) (w 0x334c3c94ced93ae 0x2d7c57c4cd396fa 0x1a5c3388a0d1c46 0x57c0b281690d6e)) (q (w 0x334c0ac830b0e82 0x14f43ee8ced0f66 0x1d943e1877f119e 0x334a34bcb7d13ae) (w 0x19c411c874102d2 0x3302338c6970476 0x7743d98793213a 0x2df433887dd0a7a))) (q (q (w 0x30ca338c9d713ee 0x19c4534697846a 0x1d962748e088d6f 0x8240d482d70495) (w 0x1f0e5c489f88eff 0x1e943f1844f136d 0x19c431787e50eca 0x1f5c29c87dd2112)) (q (w 0x1e4a3d2ca6d1582 0x8840338671114e 0x29b4560821f038a 0x19c456b47a58f4a) (w 0x8840ef87c2936f 0x3a323e1c6710c5e 0x18bc39387c300ce 0x1e943388ad70ce2)))))) (q (q (q (q (q (w 0x181c2ef900a8f4b 0x19c431782390e82 0x26723d2c7a5044e 0x1f0e3f286710c5e) (w 0x19c43178cc10f25 0x1f7429d87cf0fcb 0x31da3d2ca6d0f4a 0x1e963d286711712)) (q (w 0x1f745608bd30f25 0x29b43d287d70a72 0x71c67347a58f86 0xed46f7851e8f87) (w 0x1f3e2ac855b09a6 0x26dc3938b890fc9 0x13a4616897c8e4f 0xa744f082ec8fcb))) (q (q (w 0x18bc38488a701be 0x238c1d987930ce2 0x181c23d821e8c5f 0x1f943f1862f038a) (w 0x18be39383610ce2 0xecc3178be50fb9 0x1c9c3eb8e6d11c6 0x2da317c2f7030e)) (q (w 0x1ecc18583050306 0x18bc3a081bd0f4a 0x2dc35b8222816f 0x1d04338879300fa) (w 0xecc66540b78c5e 0x1f7429c8e6d11c6 0x1c9c3eb80b70472 0xecc3938cf2816f)))) (q (q (q (w 0x233c05b818711c6 0x6247f640b78e4e 0x2de05b8b7c8767 0x1f439c8c871ac5) (w 0x206c3a1462f838a 0x358c12685690b0e 0x7142e386110956 0x1d1403e81f50c5e)) (q (w 0x98405b881b1122 0x15a66b1807d038a 0x1f4091909f0e65 0x2dc03e8f028247) (w 0x18be03e873101a6 0x303403380d30245 0x27cc1358bf50016 0x101c20c87431f32))) (q (q (w 0x358c38781c50c5e 0x48e03e85690e62 0x358c0e28255191d 0x12ac4cb42558ad2) (w 0x305460287430e8a 0x9ac0cd81ad1002 0x714396884d04aa 0x174c05b8d63049a)) (q (w 0x48c340880f112e 0x226a091c07d0ad2 0x76478a8bf5041a 0x1ce4605825712ae) (w 0x48c6b181c500fa 0x95610b89568247 0x9545b980031809 0x9560918361038a))))) (q (q (q (q (w 0xa4c64e8fcb1881 0xaf415882bb1a4a 0x1ce4396825503d2 0x1f40918361038a) (w 0x1be460242559ac6 0x71412a812306c2 0x255c12b884684ab 0x95439c826b9ac6)) (q (w 0x2ffc39f42bd80fa 0x48c80c873d0cb6 0xaf603e872f057a 0x15a60338ae116e5) (w 0x61c1358b5b0e7d 0x244c387873d0e72 0x71412a856903e6 0x48c15e80671166))) (q (q (w 0x1f4398859d00fa 0x2fd477b824a8ad3 0x1fcc7e545d380fa 0x9542b487430ba6) (w 0x19c11188b30402 0xaf603e81c5057a 0x8cc5fa82571ac5 0xaf412a807d045a)) (q (w 0x151428d82bd92ae 0x43e22b810e8ad3 0x2a722e9c07d1699 0x301c05b462f85a2) (w 0x112c226887a8ce3 0x11360b6868a8897 0x1a6a35bc78d0d21 0x273405b46f98c1a)))) (q (q (q (w 0x3dc46e88fbc8e13 0x195c03586f68e4f 0x19cc03587808e83 0xc7418c8ada8f1b) (w 0x1be637c868a8f27 0x1e96339816b0f69 0x1e0a3d9c5611669 0x2cd40c347d799c2)) (q (w 0x19d4305866e8fbb 0x1c3430587068fc7 0x1bb23f2c18700fa 0x2da3f9cd990c1a) (w 0x266c05b489b8bba 0x233e16b87f2914f 0x182638586090e19 0x238e37e860d0e19))) (q (q (w 0x233e0c382d9119d 0x238e0c3807d11c5 0xc2a489c4c71d65 0x1f4304499b9156) (w 0x18343954609830e 0x17ac6fc499d8e36 0x1aec30686ac936f 0x275e2c180b68c1b)) (q (w 0x275a4f0c60b0f45 0x15961e584ab0aca 0x2e024fbce9d0eb5 0x27e60d881ab035e) (w 0x182e392860b0e55 0x2da4f0c9e10f51 0xf0420e4a6d942e 0x9146b942498492))))))))) (q (q (q (q (q (q (q (q (w 0x173e2e78754848b 0x1bea54ec2d30441 0x1ac7f94ac196d2 0x2d6e69c8186966b) (w 0x2cbc0aa806b0fad 0x36545ad81590316 0x17c40c38609114a 0x61c11c88a51ae6)) (q (w 0x69c1af46099f4a 0x182403e89810932 0x1be23ebc1870472 0x13a45d48a13106e) (w 0x338c30481590fae 0x17c411c822100ce 0xc2c2e788e3030e 0x8e44cd81870472))) (q (q (w 0x2eea37cc609030e 0x23cc0ac81891b2a 0x1f9466681870be2 0x2ad418347d78df2) (w 0x182403e8b3b106f 0x1be41158b81199a 0x22960c387d70462 0x33340c3807d1569)) (q (w 0x182a479c6f90c12 0x23cc18382d705e2 0x8ac5c087e50bda 0x10bc6d287d70462) (w 0x1f430486f9199a 0x24d430542f1830e 0xbc405b8b6f13c2 0x33342178da5115a)))) (q (q (q (w 0x1f8c118822b1702 0x1f43eb86f9046e 0x6d445284d3030e 0x2bcc41b42f18c12) (w 0xbc457d85bf15de 0x8ac5c08ccd00fa 0x61c3eb82310df2 0xbe466642f18c12)) (q (w 0x8c437c822b1702 0x278217cc1870fae 0xbc411280671eae 0x8dc3f182f90812) (w 0x1be42f881870fae 0x3c045c88afa85e3 0x8ac5c08ccd0c12 0x61c3eb82310df2))) (q (q (w 0x2cec5c042f985e2 0x333421584fb0456 0x61c3eb82310c12 0x1f441b86f905e2) (w 0x1be40c38ccd0c12 0x17c603e88368bdb 0x1be40c38ccd0c12 0xc043ee84a88fc7)) (q (w 0x17b445288d10fc6 0x1f5c11882f105f2 0x18240c386f9199a 0x8c47708f1485e3) (w 0x27e430481870616 0x182403e8ab505e2 0x33342f88187199a 0x61a17cc1870c12))))) (q (q (q (q (w 0x80c44c43019082 0xbe42f6c18705e2 0x2bec75e87f28be3 0x182417c83011156) (w 0xbc40ef89b68df3 0x182418088ab11c6 0x94612888ce8faf 0x1be405b87d7133a)) (q (w 0xbc42f88305059a 0xc0445581870472 0xbc217cc60905f2 0x22ac0c3823904a2) (w 0x2732128c6090602 0x9443f98c31162a 0xd7c1828b0509ea 0x173c21a83e30bda))) (q (q (w 0x61c03e88df02e6 0xd7e304856105f2 0x61c03e8ab50615 0x267221ac609199a) (w 0xc1430682511332 0x564471817b01be 0x10d4180817306be 0x1f407a85610c12)) (q (w 0x1b6c3054173830e 0x3d417082d70812 0x10bc456818700fa 0x20dc30482f9199a) (w 0x8ac66689f91afe 0x1f40bdc2390462 0x5cc1788609030e 0x9446fc899c82e7)))) (q (q (q (w 0x22ac4718305059a 0x18240c385eb0602 0x5cc05b82f103be 0x1824178817b086a) (w 0x3b1c0b9c18700fa 0x61e0b9860282f7 0x3882128c0df0f29 0x2d4c69442f192a2)) (q (w 0x13c3c088b32102 0xbe640f8057023a 0x38845d684710c81 0x209c17c881f1166) (w 0xbe4178882685f3 0x5a4033859a85e3 0xbe615e80710ce6 0x19cc3a18b7f0fbd))) (q (q (w 0x87c0388bd7108e 0xb2c58f8769044a 0x17745b182c9059a 0x9444d343018f8a) (w 0x1c2c17a878102d2 0x72c0e88df50ce6 0x94618089510006 0xb6c35c815d1a69)) (q (w 0x37d433982510e86 0xbd418081cb03a2 0x254438582c90f02 0x61a128c0030bba) (w 0x1e340aa43019e52 0x3fa435c8c3b02b6 0x21446da435f85b6 0x1a64068835f0e86)))))) (q (q (q (q (q (w 0x5cc38582f5059a 0xac4918f2886bf 0xbc40c3890b043e 0xb2438582f5059a) (w 0x10260b989510bba 0xb7c3398c3b1a19 0x1d0c20488a302d2 0x10262ee82c916c6)) (q (w 0x1ed467887a51461 0x1ae43f38d851876 0xb6c5ea8fe91ae6 0x2d8c3e2835f0812) (w 0x20b42ee89510592 0x1da42ee82cb04a2 0xbc4301425190ea 0x177c2e98b9c85b7))) (q (q (w 0x3dc1788b4286bf 0x9460b9825110ea 0x1b72204c1730db9 0x172c16d44359616) (w 0xb6e0b987a701ee 0x9d466b84d30abd 0x420c3ef88e51066 0x84410f82db0a7a)) (q (w 0x8463c082c90412 0xbc429e8daf0c05 0x5cc5a681f50f02 0x1f7c830881484eb) (w 0x7d45a688a304ea 0x31e437142758212 0x32ac3f387b502b2 0x1e9c7f484690616)))) (q (q (q (w 0x1da413a823716ae 0xb6e6b787de84eb 0x2d8c5378c0f1a19 0x1f9a2afc1f50bbe) (w 0x2d8c1288d0d0422 0x2b32108c5df03ea 0x1d429b8cb11742 0x157c2ef82c90596)) (q (w 0x8cc0de81d91816 0x7d4108825116e2 0x2e741af82f88b37 0x6f40ec8c0b0b36) (w 0x9442af821116e2 0x1082108c1f50bbe 0x3194081869901a2 0x390c3a1410385ea))) (q (q (w 0x137a17cccbd04a3 0x32c43c082f90206 0x6a438582f50ce6 0x7d46038cd104e2) (w 0x1d0a081ccb11742 0x2a9c12d8bd720da 0x4243e2870b05ea 0xacc5ab80b10f02)) (q (w 0xbe633987690422 0x12dc3ef8f3915b5 0x40c17c8cc3190e 0x1cc01680210ce6) (w 0x2c45ab86410432 0x1da43e280670566 0x1e04108804f0212 0x2f54128402d83ea))))) (q (q (q (q (w 0x1d429b8a830efe 0x4243b487c500ce 0xb41628211009e 0xb633985df03ea) (w 0x1cc320811b04e9 0xb6108804f005a 0x1cc11d905504e9 0x40e01682110ed2)) (q (w 0x14dc541823904a1 0x19c01681030ce6 0x8440fa81090ed2 0x1f4385402d81ee) (w 0x30da081c2f5169a 0x3e740f98199042e 0xb41b0876905e2 0x7cc2388198842f))) (q (q (w 0x1e543b482f1104a 0xc0403b8537042e 0x85e01690830206 0x25ca10ccb1f016d) (w 0x2d3c602425182e6 0xbc440f81df0436 0x1f643d3878100e6 0x180c10b8673005a)) (q (w 0xb479490830206 0x2cc1f9410382e6 0x2f605e8b631326 0xdea10bc561112d) (w 0x30fc19984b30a5e 0x162c45a8c6317ea 0x28942188afb13e6 0x1cec451842f1bfa)))) (q (q (q (w 0xa9c04385a70b3a 0x2534621872d02b2 0x85c05b8d19113a 0x1d142e687ec842f) (w 0x257457c427582e6 0x29ac2ad8a0d18e2 0x176c25990370476 0x1cfc1e09019203e)) (q (w 0x253462182751102 0x9d63968d19113a 0x8ec4be8fd90e85 0xace1e08745203e) (w 0xacc10b817315d5 0x25343a28b4d0e66 0x180a159c6a31a32 0xacc39f8881042e))) (q (q (w 0x1d142e68b4d016e 0x85c13a42b382e6 0x98471942178566 0x1acc23a81091396) (w 0x1f046118605142e 0x11240af86a50d4e 0x30fc19984a9070a 0x10c46fe8afb0b16)) (q (w 0x3f3c21785ab0d3e 0x57c3528f7f00a2 0x22744a68c4302b2 0x40542f442759a32) (w 0x167445142b3a04e 0x134c40d42f180a2 0x169c42589830e76 0x1774178805110c2))))))) (q (q (q (q (q (q (w 0x227413a82170e1e 0x311c80642759a32 0x2d3439f888105e3 0x27a217cc17304ea) (w 0xbc2180c1730a7a 0x57c5c286a70a7a 0x5cc13a8b4d05f2 0xbe621b872e85e3)) (q (w 0x1f042e582750fd9 0xd7e0b9815f0d76 0xcca1bdc23b1419 0x12cc1bd8af912ba) (w 0x150c35986b1206e 0x181417c835f0a82 0x34641788a6502be 0xd7e621894d113a))) (q (q (w 0x26241c2823b0ab5 0xd7c639907f06f7 0xf0444e8c4314ca 0xd7e4a68d1905e2) (w 0xf04639837b094d 0x310c39682f102b2 0xd7c68c889d129a 0x4064609901e85e3)) (q (w 0x172c178860306f7 0x85c387900d0f82 0x2d34621827506be 0x5cc4f4421782e6) (w 0xdec091842884eb 0x1cc439c8275203e 0xff480887450e66 0x1ccc3a2810d08ae)))) (q (q (q (w 0xbc63988b4d0e5e 0x1a8a1afce691a85 0x2d8a178c21705e2 0xd7c38c442983ea) (w 0x19c3328a851266 0x54c4ca80cb1d2e 0x2d34822435f82a2 0x191c3cb443782e6)) (q (w 0x2de4336452f8f1e 0x2dec4ca8067038a 0x1504359810d1716 0x4340b985028abf) (w 0x391c353877b08ae 0x396480d81e10abe 0x2d3421b89bd210a 0x10de58582f1042e))) (q (q (w 0x1dba1afc79d06bd 0x1e0c3b886a707fa 0x12d481a86628a07 0x260c033806b0f22) (w 0x3d43c7815311fe 0xff416a8457010e 0x3c521fec10d169a 0x71445982231a0a)) (q (w 0x2e2c2afc067209a 0x21743cb85a70fa6 0x2d341fe87c910d2 0x289458243fd8c0a) (w 0xbf430c82270cf6 0x3df43d4817305aa 0xff45e787511ef2 0x10dc28182f1169a))))) (q (q (q (q (w 0x157c41042fd842e 0x1aec2d5828d0d3e 0x3f3c7bf86a90d56 0x85c21b82fd0d5e) (w 0x11746c3871485fb 0x111403383952122 0xb5413a8b8b02a2 0x5cc22b810d0b96)) (q (w 0xff445e89e887fb 0x9846e743fd82e6 0x54221bc217169a 0xd7a22ecb4d1d2e) (w 0x11741afc437109e 0x11763b88217169a 0x3a14281c1f512a1 0x1e9c22e81091a9e))) (q (q (w 0x85c5a682d507fa 0x1ac21fec2fd05e2 0x5cc5a686a70756 0xeae1fe86ab0b96) (w 0xa4463489331225 0x19dc03386531bfa 0x32c0698153132a 0xff635486a702a2)) (q (w 0x17fc79581f7117d 0x19c4df8933102a 0x2e2c2a1875b0c0a 0x181466f8be300a6) (w 0x33744238e1c88bb 0x18140298cdf04ae 0x2f8c22e874914a2 0xb54302845704ea)))) (q (q (q (w 0xd7c3b8445d82e6 0x2d341fe82d508ba 0xeac17e82f1042e 0x1bec10b865486bf) (w 0x3abc2a643fd81ea 0x37f457d8e3318a6 0x23ac3028b09085e 0x1bec1fe81091a9e)) (q (w 0xbc410b8b4d04ea 0xeae77483ab05fa 0x4244e580671c95 0x1a7c06f815102aa) (w 0x181410b8b4d0756 0x1e7a1d5c0f505fa 0xeac2a186b11ea6 0x85c72880f5042e))) (q (q (w 0x42c435343ab81ea 0x85c07a83ab0ee2 0x42428189ca8757 0x10dc1fec3ab05fa) (w 0x2a1439544378756 0xd7c21b884f059e 0xeac1788217169a 0x239443742f187fa)) (q (w 0x2ac4628d5300ae 0x181457082910b02 0x8742818d1d04c2 0x85c1d582f1103e) (w 0x95c4f842f185fa 0x383c6fb8c971e56 0x260c0e2883d1402 0xbc4259860519be)))))) (q (q (q (q (q (w 0x154402c435f85fa 0x15e41ec8b95065a 0x71c14b8b9b1816 0x12cc3028005186e) (w 0x1642a882208757 0xcb40fb891f100e 0x97431381a50652 0x181466f825f04e6)) (q (w 0x383c26a81bd0966 0x7b60f682b4834b 0x69464984e91226 0x97e70781bd0966) (w 0x9cc0e788cb0569 0xc9c19480590c4e 0x12cc302825f1392 0x9ba0e7ce0f037a))) (q (q (w 0x337c4e48c1b064e 0x9ba12fc4b30c0a 0x12cc3028cdf1682 0x9bc4a48e0484df) (w 0x854464825f09aa 0xa5c005849d0972 0x383c0de81cf07ce 0x181466f8fa10756)) (q (w 0x337c60941cf8966 0xbc41af81cf0c0a 0x113434041cf85fa 0x369c0b3872684bf) (w 0xad624081591eba 0x1afc6d442f19eb2 0x12044158f2711aa 0x5cc21a42f185e2)))) (q (q (q (w 0x24440d3864a86bf 0x16fc2c58c3f063a 0xeae1e08dc10c0a 0x4ec08e8b8d010d) (w 0x123c07b805b0182 0x125c1e08e591616 0x396421a43fd82e6 0x14bc747443582e6)) (q (w 0xff40ee8435161a 0x124c6e08c3f0782 0x16446fe43fd801e 0x8cc11681b2886b) (w 0x19945208652886f 0x263c44f806b0cda 0x238448380671a8a 0x11764de85450742))) (q (q (w 0x88449582050285 0x13566df8106893b 0x135424ec49d17cd 0xd84538845d0182) (w 0xca46e0848f016e 0x124c63e8ebd086a 0x162c6fe44d5892e 0x5a439d44d589aa)) (q (w 0x28fc62e45038cd6 0x10d426a8cdd0a5a 0x10d62498c7d1d7a 0x31f421a85550b81) (w 0x208c32444358926 0x1d243a88ba513ee 0x2400780130e9a 0x193464585550aa6))))) (q (q (q (q (w 0x124c6e083a10c0a 0x2e6c269851889ab 0x892297c6050a2e 0x2ab42b981c7176a) (w 0x4fc1ec852f058a 0x82470881cf014a 0x24e41258f150b2a 0x13ec24b848f0c0a)) (q (w 0xe0c1bc832303b2 0x3caa125c359078a 0x277c4608af304ee 0x37043028dfd0496) (w 0x76421a84d50926 0x15cc5f9424b9a16 0x24e41a08d630b2a 0x92c03e8dfd1606))) (q (q (w 0x342c0ec835909f6 0x2962125c43509aa 0xa2c27044d58ae6 0x3841ec84d50b06) (w 0x181458183411fae 0x14be1ac84970926 0x16542978e1d09f5 0xc8c6fe824b086a)) (q (w 0x16064258359078a 0x9cc13c8a211d7d 0x2a643af45838352 0x166e3a48751100a) (w 0x14bc326854f0e9a 0xd642c185950b02 0xe84302884b1bfa 0x10d42498dc1092e)))) (q (q (q (w 0x13a42a7859a8a5f 0x37041d086050c9a 0x310407445818926 0x76c08381050172) (w 0xc2c57a84fb039e 0x16041ab84970496 0x14bc07a84930b82 0x20fc0824583886a)) (q (w 0x124c24b824b1882 0x166c01f89048b37 0x125c125830b039e 0x160c4f983570a5e) (w 0x8c083403f8926 0xfc2ca82790202 0x37f41ab858313e6 0xfe21a84970926))) (q (q (w 0x3bbc01f83c11671 0x92e0b980f71756 0x1db4445863f0c91 0x3c00983190ea2) (w 0x3dc302831d0012 0x31a466e443582e6 0x41c03d824b13e6 0x124c6fe859507e2)) (q (w 0x263203dc497007e 0x39641fe8b991e9a 0x404083803500f6 0x3dc2ca832507e2) (w 0x2eac01f83c1092e 0x1ee0b984931bfa 0x1d443b6863f0ebd 0x239c61f88050e9a)))))))) (q (q (q (q (q (q (w 0x37f403d81ad0b22 0x370407b8605016e 0xfc1e081dd0926 0x157c1cd407b82e6) (w 0x208c2d5875b0dea 0xeac3af830106d6 0x1d343a8876d0a7a 0x162c61f8a890632)) (q (w 0x123c1d080f71bfa 0xedc03b80eb1b82 0x1ec01f83c103ba 0x304439f403f8926) (w 0xb7c16c81ce80ef 0x1ec6d983b880f7 0x31a125c60503e2 0xe0c6cd80650016))) (q (q (w 0xb7c55842d99562 0x2f7c31f8d768757 0x5cc07b8cdd0dda 0x1f8431f87a28773) (w 0xff60b980f70faa 0x1ad2297c1731add 0x1a543d1870713fe 0x123c033849c8b07)) (q (w 0x2e4c0aa449d892e 0x26f422e849d120e 0x162c1f880b718ba 0x3d46d285810b22) (w 0xfc6e083a101ee 0x153c55483c10b7e 0x17042aa830b09ea 0x241a2cac4970926)))) (q (q (q (w 0xfc462e849d137a 0x40cc2c085910b16 0x16fc6e083a100a2 0x13d42a78aa90782) (w 0x124c2e085550616 0x41a409e459b892e 0x125c24780f7093a 0x300c00980c6893b)) (q (w 0x39e4053849d07e2 0xed42df803f1b82 0x124c2e084f50aaa 0x366a053c59b0b2a) (w 0x29c0d6827904ee 0x124c2df8497091e 0x1d32053c3b50782 0x17046e0864d0b02))) (q (q (w 0x317422e42798926 0xf0405381cf016e 0xc2c27a854f1552 0x164424b85c10aaa) (w 0x29e24985bf04f2 0x98c17280c70095 0xa3c57081cf0b16 0x3ba40d481a72056)) (q (w 0x123c27d8a031dde 0x16fc2e0803f092e 0x31e05383570926 0x30fc146902d0cad) (w 0x16ac33e86f502ca 0x3d44348bcf10c2 0x13544c18a0084f3 0x77401f8f4b04f2))))) (q (q (q (q (w 0x37043028f2b014e 0x170406384f10b1a 0x9e624985bf0b16 0x9e40e78f4510ad) (w 0x125c302858d1e56 0x31c27885bf1b82 0x3d213cc4930b82 0x9e458680870c2e)) (q (w 0x71450140c7818e 0x124c2e083571036 0x11043254279814e 0x3dc0638b4287e3) (w 0xfc472c444182e6 0x3b521f8c0a70882 0x7d466e8b4b11ca 0x134c302863d1016))) (q (q (w 0xfc41b084b709e2 0x124c2df85c104f2 0xfc6297807684f3 0x1da22ec0c70db9) (w 0x9e404384410a7a 0x1de05381dd007e 0x82413b852f1d49 0x1dc185902b060e)) (q (w 0x16fc24b80f71756 0x31c05381dd0926 0xc1c1048f2a80ef 0x125c302830b2056) (w 0x16fc03b858d1b82 0x82455842798926 0x1741e2420b8416 0x213c1f8406180c2)))) (q (q (q (w 0x3cac03083ab010e 0x125c24780f70c0a 0x7741ab803f1b82 0x162c2c680c7014e) (w 0x9e40e784930b7e 0x2f8c22e43ab80ee 0x124c2e083ab09e2 0x3a621f8c173014e)) (q (w 0xfc476c8f47166a 0x3d405384f103ba 0x17041d581d515c2 0x19221f8c0770926) (w 0x4c3b68805197e 0x30fc7ca8009001e 0x370407b8605076e 0x1dc2c580c706ae))) (q (q (w 0x69c47384930b7e 0xb92053c0a70756 0x69c05382d907e2 0x162c13c81cf0756) (w 0xfc2df80770b1a 0xfe24b8493091e 0x99c29088b30969 0x145c092857f00aa)) (q (w 0xe0c052813f07b2 0x125c247833306f2 0x189c26081cf1a96 0x1de302803f0b2e) (w 0x99c145896f1a91 0x41405c83d90afe 0x1dc193803d1b36 0xb64427849301ee)))))) (q (q (q (q (w 0x123c24b81cf05ca 0x189c64588e71a42 0x5cc302803f0b2e 0x1de07b8d6e807b) (w 0x3a2433240a5909e 0xa4406589a7014f 0x3b1a063c0f704ae 0x31c0b9853d109e)) (q (w 0x77451481dd01ee 0x1d0c2ce8300818f 0x21c01f80f70e8a 0xd6c0118100824b) (w 0x8e0d48ca7017e 0x99e0b481650ca1 0x31c59881250046 0x6c432681dd1452))) (q (q (w 0x352c24b8493007a 0xf60e78605007e 0x1c62063c1250e65 0x1ea433287a31c3e) (w 0x32fc39141258e66 0x20841d88f9b0966 0x9e629e806b132a 0x9e442e8b9f10f9)) (q (w 0x3dc5148169010e 0x9e60ee803f024a 0x31e0ee80c70e7d 0x19bc33a8e530601) (w 0x77409280c704f2 0x6bc2cb864d0c4e 0x18146a5803d035a 0x29201ec03f01ee)))) (q (q (w 0x38840ee8a2902e6 0x40b439640a5807e 0x1d243a8865f0e26 0x6bc1dc8776818f) (w 0x1934092c1b10356 0xf405b80a5018e 0x464507403d810e 0x197c38986f500d6)) (q (w 0x49432687490ea2 0x29601e807d010e 0x2dc6a58a150c4d 0xfc3028c8b014a) (w 0x14b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,21270122634147627136059035694873706525),(15,2028466291749552967052931537059863),(17,65289705813452290048336016),(22,1117021912754675832),(29,7822338328240803946633),(30,68010305556057798391316624),(31,136904298979537),(32,6383294109016499798150),(37,66497856892333821558685842),(38,66497229585940075653529739),(40,704545),(41,137455128633517),(44,1126029664987136204),(48,8855378517665479106701),(59,576527830432489551),(61,8966131052347232051373),(62,1581239),(63,72846414716920335799656539),(65,72846193360510994301034649),(67,1523798),(68,66498631664601462463430801),(76,136128400686889749762659555718424179056646),(78,4501415422237312548883),(79,282270278373169389826809610246),(82,72846082671033856237715600),(83,837748697675776016),(90,14161469587),(91,1982578),(94,619036518532721751433812459667),(100,65289816489413132611166344),(103,123615100178949695544115210),(107,14351864157160289263626),(109,123708011577489),(114,14027415707),(122,1491030),(123,63),(124,128658162655343),(129,136351992373368),(135,4612235507614672707613),(143,5071166969580030378195209380135065),(144,9150422813657874776121),(145,129208119910464),(146,125909047599191),(148,74961998034765641493454996),(149,40047618319541880326771391138073092241),(151,8412566580757278294173),(165,58034195288669679358836796),(166,100066296062006),(167,131953946189936),(168,34087008157718),(169,34087008157710),(170,34087008124942),(171,34086605471758),(183,1116971880478416921),(184,563003285641371677),(185,129),(186,123314123386405015691821122),(187,119309226336310),(189,1116992771334193214),(191,1126029114627023017),(195,67078129041470),(198,563003285842821152),(200,128648968003619),(201,136905372598441),(203,873790146729820294),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(207,1121528813870096560),(208,614090803558139176332473483398),(209,873793445264703622),(210,41210997076768326332452490838327844998),(217,1026919682631073934),(219,1324114368224616454),(221,123314603015258981840576578),(223,8412557571358731853959),(229,1035927981128999046),(231,1094498419476005020),(235,102815947939926),(238,131956496654414),(240,15704383574),(241,132506252222609),(242,19949416044135956002979846),(243,32040223802813787805122570),(246,1080993118353612973),(247,1004405532851937419),(253,1053944578930204810),(261,544757696995631995089851752600),(263,1094477526070567053),(264,1117021912754765944),(265,8892389092256384262289),(267,133603548954657),(268,842266599142613106),(270,126456320417824),(276,4464404833902378016800),(287,8634085111984821108816),(290,1085491218207809689),(292,72846082666520359931740305),(293,606664070164361070590679220397),(296,531483586009358398),(298,133056410607680),(303,1008911879848075288),(307,83572547919905),(308,56826413423925238221193362),(309,1094507216106193079),(310,864793387331747862),(311,614091710584585833373905764524),(314,563014831990071358),(317,9002970478057132277917),(319,128655075237994),(320,6715132805171774930966),(321,1103488024061411484),(326,58033051563499017048899616),(331,1126033512673460370),(332,4612230989720387510304),(340,549472143847866410),(341,9187573055923462873261),(342,1053970418393022633),(343,4501523500381562552346),(345,616567590700032066022876512424),(346,106113073422369),(347,639039),(350,15503646784),(351,1094484673970004151),(359,102265050898493),(361,78619041071133),(365,614090799757641482103249559614),(373,5050916748228279694518374927654944),(374,544971292731113504),(376,9664471073),(377,1116994972639232032),(380,105563585888289),(382,8966171585845671755932),(384,4612217505311932145726),(388,75566756115029123348930740),(399,4462667441652123926058495919726737),(405,1121528813467541680),(407,9187482954240879911051),(415,8560329705973458714759),(416,13423403142),(417,15436669062),(421,66498004475290311619412001),(422,128658297061440),(423,132506655146153),(424,1094503917571219657),(427,16711819465),(430,100065759412247),(431,15704440942),(432,16242262243),(435,2028466291749516073564784185065478),(439,15705284811),(440,13691871370),(441,15705137290),(442,4612167953620597448730),(445,73450656261294616489091136),(446,1126029114627170474),(453,1058470172212674698),(454,302090920856209824533436432410),(460,495439944778072134),(461,495439944778072078),(462,495439944778039310),(463,495439394686681102),(465,4722803382066581446688),(466,549504033107746878),(468,8275540061166663158907882950623257),(473,564568668182777957857818583193),(476,67404256046093614531141711),(479,316950433158321367939996409888),(483,128655343714396),(484,106114483200153),(486,160629894382547443879281153818676974141446),(488,302093036255010696653630029843),(489,9224407989576258773170),(490,4722915988552020377655),(491,12470512453668838203410),(492,14228807826),(493,16242073746),(496,619038935314314707081465405467),(498,14832787602),(499,1126033512673747122),(501,136355885293748),(502,66498926925102680015872140),(510,8855491060922824974415),(511,8486321993915667505234),(512,531473140380483606),(513,531473140380385302),(514,531472590289027094),(516,8188248174),(519,12482887707),(521,684600475714789463),(522,122408203798455938494070850),(526,72846082666528056580374688),(528,355818457100632081),(532,1126029112009728154),(536,136904701452441),(537,1117015867454546120),(538,67404809484444622836654159),(539,1026919682966429838),(545,549489738181656605),(546,549489738181591066),(547,549489187821797402),(549,117269494288334069109948482),(550,1008889883777048600),(552,1116958682245234710),(556,123315045737123898500644930),(561,15034196124),(562,837748699487797270),(564,15101075601),(565,4243188036150737166358),(566,9150161589490150129726),(567,544988886527975456),(568,1094477526070321287),(569,4243165518152600313889),(570,481935743771074586),(571,517963990832963609),(572,463918595744325646),(573,9261355523117893902502),(574,4612231016112089391163),(578,1053968769125048378),(579,576514084792107040),(580,83017490235406),(581,123153624801369),(588,1035927981665894568),(589,463919145969901590),(591,4501487489178541875259),(598,123157785567328),(599,194620672491619),(600,194621209362531),(602,15705358563),(603,16242229475),(604,8966176092743833854090),(606,127005875314838),(613,594267438187757212844725821495),(616,35667370426252420283228198),(618,9039999098935739965623),(619,1004405533187612826),(622,8671005642625155178664),(626,36574175502955781330493519),(627,119303521828929),(635,75264524642111067210186946),(637,1080992019110232232),(638,66801121247810366739685512),(639,1117024664621220008),(641,1035933477075992609),(642,11140472847),(644,71032878409036154950516904),(645,36876296268389995665547306),(646,481939042305957930),(647,544751652661722347974299893793),(648,72846451637448774090408112),(651,102264984453263),(652,1053944578997272718),(653,1080990367291924544),(654,837769596450226208),(659,851247403742085146),(663,549504033309188158),(664,544755278406032920444407013520),(665,131957302050988),(666,130307833176236),(667,9866182799),(675,74959156763271189135605788),(676,309521886228307428464094838833),(677,128658296397914),(678,8670834508587825594522),(687,75264598429087362316689423),(690,1125997770021953587),(692,864791741353287744),(693,4353954082180255375410),(696,819740900195745819),(699,1035896640617848925),(700,1121529913650340019),(705,1080963976597274736),(708,766339072451075673715203620719883846060395560151489331206),(713,136355885498548),(715,136355885252788),(724,1035930181091385402),(726,1117015865776078881),(727,37783396511001936975593504),(728,869298643206905946),(730,4464643554371925901368),(733,83017288908814),(737,9150449853955188408377),(740,4058765631409378418705),(744,272373105841875619954796216334),(756,75264524642111064458494120),(759,552177781370963985344949059609),(765,1035893341076021280),(766,106114684526745),(768,12214837311),(769,576527830432464958),(775,9150666030035837517881),(776,131957167767739),(777,4280162589091381600311),(778,136905372786883),(780,571986937804114269992246542368),(781,436884902009765920),(782,14351864145614343323654),(783,36876480744838482845556778),(784,14942159955973048975366),(785,1116994970222592022),(786,8634098645878145679529),(787,1126034063570518228),(788,1035908187906162790),(790,75264524556531677361733805),(791,616559426281308066774648365115),(792,136347495702621),(793,102265050628118),(794,75868507909532171591950481),(795,1080944184179867760),(796,837755302731825184),(797,15052993570294320398402),(798,134705946517685),(799,316950433232153379682829066302),(804,1053922586415644778),(805,8855495625552797769900),(806,8892357587952331268290),(807,136355079839911),(810,47832447057946),(824,1058472919313989746),(839,1085491218207842461),(843,132506923622569),(846,436899195996561422),(859,126454038650904),(865,837749804301860922),(867,7084387493900918431822),(868,50583642390587),(869,80273610948686),(870,770182610516664346),(871,98967590600790),(873,80273610948698),(874,1008886590141939808),(875,9224462037722206527627),(878,70376932425838),(879,436892598725197841),(881,563003285842886688),(882,48384350666807),(884,4243165518152532975642),(886,98967590600828),(900,15772401778),(907,129204227285131),(911,15369453691),(928,100065222246415),(939,1876079),(946,9187564044875917033643),(956,70730573000523566361739436),(963,864793392700719136),(964,133603213631657),(966,136349106503695),(969,15772180667),(981,1121529913046130869),(985,9187473962985214705779),(989,1062975421308952682),(990,1121499123834839212),(992,105563585986593),(993,1058472918575620231),(999,4888645093211510583189242364878991),(1012,508950743660183622),(1013,508960089509019718),(1015,1026942225639678146),(1016,73752592536779443454320793),(1018,4624946521289839957597139598680200),(1019,1008908577555570715),(1020,1094503917638443206),(1021,576514084523606048),(1022,53330005139470),(1023,126456320278555),(1024,72544220011378091702403211),(1025,1126006572424061101),(1027,74962256293719262832951494),(1028,4722911482203211235383),(1029,129205166981262),(1030,12282151047),(1031,12282175623),(1032,100615717068947),(1033,136904701403248),(1035,1094498969231777973),(1036,15704998011),(1037,136901748514982),(1038,131957100691567),(1039,16644882551),(1040,50031738748942),(1041,3948067152569081397327),(1042,136351656632407),(1043,16644489335),(1044,6510321742),(1045,123158188392481),(1046,8965991420966902775942),(1047,576523981403512894),(1048,109962371203209),(1050,8670811980686701101078),(1052,4612231017210728341529),(1053,14832722058),(1054,127558852821175),(1056,16174817440),(1057,80273610948694),(1058,4722659249834732945440),(1059,1085492866602918065),(1060,132504104542368),(1061,136904768757913),(1062,133053390708905),(1063,1523835),(1064,1116998272919207993),(1065,707150362641645626),(1066,80273610948732),(1067,869296994744795292),(1068,1080994216724144288),(1069,127005875372202),(1070,16644014199),(1071,136351656632398),(1073,819735405792378934),(1074,96768634241163),(1075,1094477526070550679),(1076,12214829175),(1077,127005875388566),(1078,1117015865104736310),(1079,1121529912374952103),(1080,136354475204704),(1081,1053928081825964123),(1082,136354877866095),(1083,1099011914909606109),(1084,563016481593065532),(1085,14315123807345938333762),(1086,136351925067834),(1087,1013429225385042039),(1089,131954281144384),(1090,1004406083547349131),(1091,1008912431550955553),(1092,75566829654279947266908328),(1093,9224430507025579278504),(1094,129205167063206),(1095,129758144315579),(1096,1117025761380720704),(1097,1116998272918937664),(1098,1117015865104982112),(1100,16174817468),(1101,16845856882),(1102,105563586494497),(1104,4501523518525920698394),(1105,1116998271174115361),(1107,14899699826),(1108,103916131229862),(1111,16644874359),(1112,69823878640316193571020947),(1113,127005875323022),(1115,1053928081825734717),(1116,15503745190),(1117,8486367029911941021718),(1118,15435948118),(1119,873798945171775626),(1120,122608499925145),(1121,9224214310602019102867),(1123,131953878499355),(1124,619045284241105712912612556968),(1125,130304208887976),(1126,1035927976699158551),(1129,8855274878243026100282),(1131,1035930179346415643),(1132,12953428125),(1133,2040037),(1134,1126036812349587637),(1138,1126029113016426669),(1139,131957301846188),(1140,4612231017210057261081),(1142,517946946456313882),(1143,129207784399021),(1144,50031738748950),(1146,1126003273486385203),(1147,130307833036972),(1148,105561304514670),(1149,4722915985253485469751),(1150,38690238436167345779466269),(1152,8855473062465757634574),(1153,4464503913093844484121),(1155,8634112114888874254350),(1156,132506654687401),(1158,54103895071279337860964374),(1159,596758433233301061579059953696),(1162,4722911482202070376473),(1163,1116976276511858743),(1164,309521584070648515997811302488),(1165,1126029114626760843),(1166,616562149832799962598647005329),(1168,9187564032778806075537),(1169,129205167063182),(1170,531460493849018393),(1171,545000429789265945),(1172,765703200480428054),(1173,12684992654),(1174,4464643538427195088921),(1175,136355683147854),(1176,12282150963),(1177,100616656527502),(1179,7084252354570109820987),(1180,1080969475833340048),(1181,9150670557827942711496),(1182,9187505493132019597506),(1183,37783433413511580656353362),(1184,579410949122545413347697352758),(1185,8892371075658583056529),(1186,136903694622889),(1187,8486367013419199496214),(1188,75566756115031872128164049),(1189,614074480144488859005058760726),(1190,105563586428961),(1191,1013431976446238880),(1192,1094477526070542490),(1193,132504171765929),(1194,616563056637872149712663191697),(1195,15503646896),(1196,14564253830),(1197,133603213631638),(1198,1126033512673812693),(1199,391847254589390873),(1200,72544183072838551557824591),(1201,100617461899411),(1202,562985691509047322),(1203,8302034753246612430993),(1204,563016481593212990),(1205,1026919683100868776),(1206,2028466290842674116885172300431366),(1207,127007620407462),(1208,127008761004201),(1210,4464404833902378024992),(1211,129205234262170),(1212,37783433377478385054007370),(1213,563012083009732682),(1214,1121528813870252208),(1215,32437740716054),(1216,1049465169229775018),(1217,1126033512673534135),(1218,106115489833113),(1219,1121530462735163553),(1220,8412728726838417309849),(1221,35667407252180525440483343),(1224,69823878671839741628178578),(1226,355818457570426897),(1227,37783433413511580656353330),(1231,515043509127709532471063355532),(1232,563003285842771994),(1233,1099011914909311159),(1234,9224489063168194805970),(1235,355818457570394129),(1236,355820106837835793),(1237,562985691509030944),(1238,1080992565912526906),(1239,1085494518957400233),(1240,85765866651662),(1241,12953321617),(1242,106114214789265),(1244,819754099772031030),(1245,8412584596256037601441),(1246,15705358447),(1247,1035907086582145039),(1248,905307647405645840),(1249,100616656593031),(1250,106115422724249),(1251,47832514355238),(1252,1094503917638443208),(1253,12483526683),(1255,544997684231815238),(1256,68723436568605),(1257,106115020095645),(1258,4722929497701635285051),(1259,1126024165750882418),(1260,9150125540347937554457),(1261,562999985160208413),(1262,4612235507614068727858),(1263,123708011675801),(1265,133602945179798),(1266,4243215057748501389391),(1267,4612235510914348630090),(1269,132504104468625),(1270,4243043903368260165654),(1271,1126029114626105387),(1273,136904701575337),(1274,1121523315976364201),(1277,128657893843040),(1278,1121530463808970968),(1279,50031470288921),(1280,1040455771220271277),(1282,599219198566156068492266651674),(1283,100617260572807),(1284,9224493566766748197045),(1285,15436054639),(1286,1085496716571312273),(1288,1013432526269063356),(1289,9187523509178924023961),(1292,1013431976244936864),(1293,1121528814205984976),(1294,12214788151),(1295,1116992773347287094),(1296,12282380423),(1297,531455546046693398),(1298,1121528813870391449),(1299,1121528814071316649),(1301,436883250863095830),(1302,4501442453732627988506),(1303,4722915982503162921015),(1305,5755794026397461569553),(1306,4464643538426859544626),(1307,4612194984015730270287),(1308,819738699226152974),(1309,1080990366889271354),(1310,9187573055923462799573),(1312,563008783400951837),(1313,8117409665079062012051),(1314,127005875159175),(1315,32040297801453765893636102),(1316,8892344075504718160017),(1317,614087776889636068026990911567),(1318,1080990369439408224),(1319,12507189738243388162054),(1321,7121294492848293650486),(1322,409875399007510553),(1323,47833118097433),(1325,11812552719),(1326,65289410557456870878118033),(1327,47832447057934),(1328,9187573055923462873301),(1329,6715263409009534959642),(1331,98416492470406),(1332,8375371313497647243346),(1333,127558852821192),(1334,8707921675711766085746),(1335,129205167005838),(1336,1121528813870399688),(1337,6604483882421530288210),(1338,1126033512673779925),(1339,66526292623385),(1340,106115422748829),(1341,4612231017210325770269),(1342,9224453029973129404618),(1343,8966198612941531087050),(1344,56219515242107884131262486),(1345,873795096142897298),(1346,55312857532179436078891034),(1347,16617195862012337906097615151594356742),(1349,1117015865373171770),(1350,4722884457307113709630),(1351,65288746488181016082055303),(1352,391847254186729489),(1353,116006597615641),(1354,1053965470590263392),(1355,131948845260890),(1357,1049465169229701254),(1358,792726996865253405),(1359,1085473625619144864),(1360,1085496718383653069),(1361,36876591452328370553708631),(1362,481935193277063182),(1364,136905372786904),(1365,68725584314397),(1366,8965991421517195616390),(1367,517964540790104138),(1368,544757697290793403921059741836),(1369,1085494518957547718),(1371,72846451628423431014645902),(1372,132506990485703),(1373,74962366992199753001500882),(1374,35667370358692378021806087),(1375,15503646743),(1376,837769589873180694),(1377,1818747),(1378,8301958157414907936913),(1379,127008761258150),(1380,128658296504431),(1381,136355885252797),(1383,75566792792319196128297106),(1384,1090000314990665873),(1385,601709891712718831633801912454),(1386,596756016009306079611418329248),(1387,15772401851),(1388,1085496168560591049),(1390,58337533795941580274901050),(1391,5608458766237370400800),(1392,133603213631654),(1393,4243192539750297198647),(1394,1085496717980688557),(1395,9187505488733100589209),(1396,136905372664009),(1398,75566792796825545340256426),(1400,8228090130622240235674),(1403,132502963167313),(1405,136905506881717),(1406,4722803382617142657056),(1407,8375339773454902059063),(1408,73449401725068868234485894),(1411,1121529911972421813),(1412,864774697379110967),(1413,1917051),(1415,517963990832963654),(1416,74054676404190571306074248),(1417,1126034609567867034),(1418,1094497319091937461),(1419,409875398806396960),(1420,900812295659192457),(1421,1117027411990945952),(1422,1085481872359006368),(1424,6604483882421463040082),(1425,614091407615175588478832771220),(1426,136905574113449),(1427,129205167079578),(1428,864791193677381665),(1429,8966144543904526303386),(1430,37783433386475137605541914),(1432,105562780680225),(1433,1121528813870399705),(1434,508963388580814865),(1435,36876480731318336772235290),(1437,136904768463029),(1438,1004401684494221423),(1439,74962293200719305290121384),(1441,1089941486487584830),(1442,819708464737247286),(1443,128655075172406),(1444,30238314774542),(1446,1572927),(1448,73450914551760238665105602),(1449,1094503917571096746),(1450,564568668109027014758045581457),(1452,38689795484596856615600145),(1454,14942272563556993163270),(1455,8412728729037172129949),(1456,102266795638811),(1457,1126002723327918234),(1458,131953610055734),(1459,127005405356167),(1461,1049431626070884374),(1462,14564352146),(1463,1121529913046163637),(1465,1053944578527314058),(1466,4888625283148161545132954338164769),(1467,616566986015765833424005963970),(1468,132502292406414),(1473,133053189242999),(1474,1080949679992610849),(1475,999899180485656630),(1477,409861653098897422),(1479,1117025214511497389),(1481,105563317452833),(1482,1117024664487215239),(1483,1022411130838671439),(1485,75566829861463123251609746),(1486,9224462010781151740043),(1488,15503646870),(1489,72542633429225173632286752),(1490,1126029664987136209),(1491,102258272632858),(1492,1121528813870227632),(1493,1982587),(1495,72846414748464225292026033),(1496,73450914385104508235628678),(1497,1080969473349779489),(1498,127008760782983),(1499,576525630872141886),(1500,1121528813870399654),(1502,1121528814205796553),(1503,5313238818859222810640),(1504,72846082666519258004062241),(1505,508960090113040416),(1506,48384350765111),(1507,1126026365847838831),(1508,102265051004955),(1509,517964540790104123),(1510,9187564028380759531673),(1511,12214788186),(1512,75564800543959785789390982),(1516,309521584070639497802768932919),(1517,549489187821797435),(1518,837768498281513018),(1519,98967590600794),(1520,950360136890900614),(1521,16108011631),(1523,1026919682899542184),(1524,864744461010952256),(1525,1117025758696374360),(1526,9224245838549129494698),(1527,9224245838549129494701),(1528,974903),(1529,127008761233591),(1530,864790096045736000),(1531,316950432567998533234546139168),(1532,4722884457306039967806),(1533,1085496168627437740),(1534,1116976278525190177),(1536,131951060025418),(1538,127008760971398),(1540,8560307169275436130368),(1541,1094503917638443174),(1542,837764649587949706),(1543,1126002722790916238),(1545,8966176092744169808059),(1546,9187564043223428407462),(1547,132503433453707),(1548,1117024664487215270),(1549,72846340947976033335263408),(1550,129207784398986),(1551,1089950282781990928),(1552,8855000168563441623069),(1554,6862873410738873417760),(1555,106115422920864),(1556,10201554968),(1557,126458870489184),(1558,127558852821201),(1559,14832705692),(1561,1085496718316142761),(1562,129204428611723),(1563,127008761053319),(1564,11342585991),(1566,75566719221522278862897286),(1567,8412728724089973784721),(1570,106664910258342),(1572,1126032413766205613),(1573,15503646771),(1574,100617260769451),(1575,9039909001650465210507),(1576,616566985757479887895810031776),(1578,58033051536480717282738208),(1579,1085496168560730313),(1580,8412584596254762442899),(1581,616566985978876830182368821430),(1583,133606770761839),(1584,8892357580805304238225),(1587,136904701657257),(1589,116562394153159),(1590,6862999541770311876754),(1591,136904701575369),(1593,68917073752787108832157841),(1594,1117024664621293736),(1597,12953395360),(1598,131955691233424),(1599,134702456807590),(1600,126456320352314),(1601,79173159346191),(1602,1053965468308422745),(1603,72846193189352766977687718),(1604,35667554893689309088047126),(1605,1085492319867273425),(1606,11812520075),(1608,837749804301860987),(1609,1121530463943221474),(1610,684615321202122834),(1611,15637749902),(1612,4612235521361185701980),(1613,8892384613395701522599),(1615,1126029113486319786),(1616,7121262966551994310710),(1617,9187523509180333392066),(1618,8486078801736826011710),(1619,7969808679346547925128),(1620,106115020071065),(1621,106114214731921),(1622,517963990832963606),(1623,576525631207882811),(1624,129205166858375),(1625,4501523517975896342554),(1626,9187537022178104402101),(1627,544988887132012576),(1628,4722915986902753075262),(1629,136905372278899),(1631,563014832191529022),(1634,9224489063168194543794),(1635,37783433413509929845137437),(1636,100616723685511),(1639,1067481767030948006),(1640,73148682903179255057121450),(1642,105565599522880),(1644,9150679563924799938729),(1645,56825306493165181198278796),(1646,1058468520059568296),(1647,16779141349),(1650,126452159406151),(1651,1058448727910523015),(1652,12282093703),(1653,563013181447528477),(1655,1126033512673271955),(1660,38689980096168726517760025),(1661,136905574195431),(1662,4612217505313005887547),(1663,15705071739),(1664,100617462005907),(1665,1053967119656853683),(1671,69518547821607545739591696),(1672,1085496168627699853),(1673,8854941592625858396177),(1674,85772310077578),(1675,864776896872423488),(1676,123158188490785),(1677,123158187851809),(1678,10470252679),(1679,129204428841126),(1680,124806650757288),(1681,9150666051479267631272),(1682,8412557571359201657000),(1683,1026919682631073959),(1685,12953542829),(1686,4612217505313005887550),(1687,1090003059340124272),(1688,355818457167740945),(1689,1116978477884440669),(1691,100617260228694),(1694,109413689245831),(1695,1035933474257379361),(1696,133603213631623),(1699,12953551017),(1701,137455598461123),(1704,4464630029828476837910),(1711,123708011520145),(1713,15503646898),(1714,8523422685585472848022),(1715,7084207325725359611937),(1716,136905439903924),(1717,127006546411689),(1721,123708011577497),(1722,864793391291703329),(1723,1053941280395296874),(1724,12282306710),(1726,581890458266038818775526473760),(1727,1026919682631098536),(1728,74962366960670154341843112),(1729,98967590600782),(1731,549472143847800858),(1733,68917073752772812697968785),(1737,481935743771074619),(1738,10200997911),(1739,517946396499173398),(1740,1008905284121591904),(1741,544755279439118145865691332752),(1742,66496823744058005491163275),(1744,4058747614811778531342),(1745,102264782405655),(1746,12215058455),(1747,123155504037921),(1749,1035926881885814886),(1750,544998782938046489),(1752,549472143847866394),(1756,128657893744736),(1757,576527830432464955),(1764,1035911484024561697),(1765,1099011913835569335),(1766,106115489857681),(1768,106114483200145),(1771,78621188775968),(1774,106115422724241),(1775,837770148085809267),(1776,9224218816401206624403),(1779,842259452384034902),(1780,6973711533059362496566),(1785,1126029114626932875),(1787,127008760971407),(1789,797205857883873312),(1790,136905574064281),(1792,1121529913650503849),(1793,562985691509096480),(1794,596758131924678838390158278832),(1795,563013179299782685),(1798,616563056637872157411526312093),(1800,1126029113016328365),(1803,564568668182813981154997411985),(1804,4612231018861271253048),(1805,1099011915513651410),(1806,106664910258345),(1808,16644980855),(1810,127006613626929),(1814,5050916747325275241643025536123037),(1815,6862625694617493258272),(1819,1067475719784079514),(1820,127008761110662),(1821,7919394838),(1822,3288653839),(1823,119302850756663),(1824,977344347165614135),(1826,62871559003796005113151628),(1827,85767141990461),(1828,14564352155),(1830,47832514355250),(1831,1121528813870096557),(1833,136349106495504),(1835,131948845293658),(1836,16108044399),(1838,1491007),(1839,136904701427881),(1840,837748700830187535),(1841,126456051982423),(1842,1049461873043996824),(1843,1121523863920238758),(1844,102815948218510),(1853,79171347521552),(1855,131951865233435),(1859,68916999808162835327156380),(1861,1121528814003601498),(1864,1007675),(1865,1089998115900416169),(1866,1116992773615968284),(1867,12214550551),(1869,1094501715594895529),(1870,15571148995),(1871,6715051742027816812576),(1872,136905372786777),(1873,132503433461929),(1875,74959156740739995114332192),(1876,1094478076094898330),(1877,1121530463137849511),(1878,8966122025356365111451),(1880,67404514305009850864844948),(1882,12483518599),(1883,819702966171992090),(1886,136905372663977),(1887,534850549461091679044518412422),(1890,7969817691493806317718),(1891,9150404786069051392062),(1892,1085494517749383337),(1893,49482385825851),(1895,8966135555946456694937),(1900,16107135088),(1902,6973711527561803710492),(1905,1116998272918601785),(1907,7969952794534623781000),(1908,15436529783),(1910,7674638256168789745799),(1911,16242229367),(1912,1008908577555087382),(1913,1085496168627544240),(1914,128649974784093),(1915,1121529914053157045),(1917,16242073755),(1918,436899197472923677),(1919,1121528813870252141),(1920,136905507012789),(1923,14228807835),(1926,1085495066498539680),(1928,864793391291850816),(1930,1026919682966642856),(1932,73148424621736776397291639),(1933,126456051982451),(1934,15704481907),(1938,136351656632410),(1941,9224466536920633409704),(1943,136351656673399),(1945,132504104411281),(1946,1053968764628787306),(1947,8966176092743833985205),(1950,16241868923),(1951,1116994974384054330),(1952,869297544232149145),(1955,15436046438),(1958,873798944970449034),(1960,70727916309038398219673632),(1962,869297544030847121),(1965,102266796204086),(1969,810742502202146832),(1970,1094503917571096749),(1974,409875398806208537),(1975,725148263845945392),(1978,78619443724310),(1979,1053947873035296801),(1980,15436013658),(1981,126452159668311),(1982,16643973210),(1984,136355548946544),(1986,680086978603253777),(1991,102259816136726),(1992,8633913954306984509462),(1996,1121515066753458342),(1997,12483264539),(1998,136355684073591),(1999,4243142982560129671193),(2000,1126033510593151158),(2001,1117021362663121002),(2005,133056342974542),(2008,1085496168560328873),(2009,1085496168560468137),(2010,10201784459),(2012,106114483224733),(2017,1116994972370542650),(2019,9150161588389832933438),(2021,1040455771018895529),(2022,72544183117864100659150907),(2026,4612231017210728382493),(2028,4612231017210325721117),(2029,12953395233),(2030,837755300987248698),(2031,83572548124705),(2033,8892384600202501554342),(2034,85770228736025),(2043,1040456870329155752),(2044,1053925883809448025),(2045,576525630872076350),(2046,7158178974346951868550),(2047,85771571175457),(2048,1053965470992777249),(2049,105559626563617),(2050,123158187950113),(2051,123158188458017),(2054,105563586265121),(2055,107215268880409),(2059,72846488431801645016768544),(2060,128655746261056),(2061,15704383578),(2062,72846414748453779461824657),(2063,126456723005504),(2064,126451287015503),(2065,15435948122),(2066,8634085085595334041626),(2067,1121528813870252205),(2068,873801143523885190),(2069,1121515067424448672),(2070,409871001162571793),(2071,576514084792041504),(2072,131947905630289),(2073,105562780581921),(2075,132506654941329),(2077,50583642456123),(2080,8633954479007049834522),(2081,684613669854126137),(2082,1053912689468620862),(2084,9150404801464227528795),(2089,9187564044875917402320),(2092,1008911882129981473),(2094,1022419930287661190),(2098,842259452384034894),(2099,68916999808162835058630795),(2101,5071082778171714869998939439300640),(2102,355820108851134481),(2105,1008906376451637281),(2106,128653062004760),(2112,136355683680375),(2113,136355146301551),(2114,15704490095),(2133,564568668108990981562980049041),(2138,864774701003046945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18143138c5f0c05 0x1f4413884f01ee 0xfc01e8b1b014a 0x1b72063c173092e) (w 0xfc03e8827109e 0x1c1a13cc173007a 0x2e943d1872515fe 0x181413c8e590a7a)) (q (w 0x21640ee807d010e 0x2dc24b803d014a 0x2cc298403d818e 0x366c13b83f307b6) (w 0x29619681ad018a 0x1c0c059c24f12c9 0x3e41858c33203e 0x1c12063c543046a))) (q (q (w 0x236402990190166 0x150430280c70772 0x124c24780a5016e 0xf463e8331092e) (w 0x1aca063c0870232 0x34c213cd0831fb2 0x1a7c32982d981be 0x1ae21bcc1191fb2)) (q (w 0x31c1bc870b1c0e 0x21c01f80f7016e 0x125c42081ce818f 0x19b21bcc03d18fa) (w 0x14c1d5d019205a 0xec62a086050d1e 0x8c1f98a930d25 0x420c6c080c50b1e)))) (q (q (q (w 0x125c249848f01f2 0xf41988087007e 0x3cdc34843f18a82 0xcb406280231b36) (w 0x1176816901e8883 0x127611a86970616 0x163c2208a9307e5 0x123c24e8d81018a)) (q (w 0xcc404384970926 0x31f41d883f10a86 0x31c1bc803f007a 0x12cc4a489c88883) (w 0x21d4220866a893b 0xde41d883f1093a 0xfc3028543018e 0x31e01e8c7d0652))) (q (q (w 0x30401182e51b35 0x123c420832d0d8e 0xf463e84970926 0xec6819815086f3) (w 0xf463e868f06f1 0x37c1d886611466 0x46406380870dee 0x274435540c781ee)) (q (w 0x2f7c05b80a5049e 0x1e7c0298697093a 0x1dc437d901b0a86 0x124c2478605018e) (w 0xf463e8329092e 0x19d47cd82d8818f 0x3dc063870d0f06 0x3f7450240c7810e))))) (q (q (q (q (w 0x12745ee80a51396 0x150439180530d2e 0x1cac38a87191902 0x125c249848f0c0a) (w 0x31f4194884f010e 0x18e45d042d9807a 0x1a5c59e80a516ea 0xcc424b8493091e)) (q (w 0x31c03e832d064a 0xf463e805305b2 0x19aa192c0f70c0a 0x1f4192837988ba) (w 0xc962a182d9018e 0x9e450080a51679 0xc944de80f906c2 0x125c249848f016e))) (q (q (w 0x31c01e8331007e 0xeaa13cc54105b2 0xde2192c54100fa 0x181413c8325093a) (w 0x1f401e8c7d0652 0x9e62a182d9018e 0x12745ef80a51361 0x1e7c03580530d2e)) (q (w 0x9e4332901b1662 0x124c24786050a86 0xf463e8329092e 0x9e616c80c700fa) (w 0x8d40dc8dd70445 0x26f41b08a008373 0x1a9c0528d8300a6 0x123c30280b71fb2)))) (q (q (q (w 0xfc3c084970926 0x1dc403e90330372 0x31f416c80c704f2 0x255c4de4325807a) (w 0xcc63028053045e 0x15fc5108be10521 0x2cf42c782570046 0x6e419281cf0662)) (q (w 0x181413c87712066 0xf463e84970926 0x8e16c80c700fa 0x1a6c40780c31d7d) (w 0x14c1e783b914ee 0x1ea424e80b70d2e 0x282c3f38783210a 0x181416c80c70046))) (q (q (w 0x21c01f84970926 0x8e01e8c7d0652 0x19d47cd906d0e89 0x3df430140c38f06) (w 0x5cc4ca8119018f 0xe6c06e8a868373 0x16740ab83d1073a 0x46436287370e86)) (q (w 0x1ac0dc8b3102d2 0xa520dcc07d010e 0x3fe76280ff1632 0x6e43328e5304e9) (w 0xf41ee884f0742 0xfc011807d0186 0x8c4278fc701ee 0x6e60b980f7007e)))))) (q (q (q (q (q (w 0xe741cd801f02a9 0x1964387806b02d2 0x1c5438c871d0d82 0xe8407b807d0372) (w 0x8c01e83dd010e 0x3dc42780231d8e 0x2efa00fc173007e 0xfc413817301ee)) (q (w 0x29455586528047 0x14c05b8f63079e 0xeec326849d0d2e 0x1504337866b0cda) (w 0x197c011853d0a86 0x198433486750cca 0x125c249848f0c0a 0x394447402381ea))) (q (q (w 0x2f45b18a830aa6 0x1e4c249848f0c0a 0x74c773403d83ea 0x2fb410f869105d2) (w 0xf459e82350d2e 0x1814326884100a6 0x1e4c3ab84970926 0x34bc2b340bd83ea)) (q (w 0x184460984ab016e 0x209c00f80bd0f9a 0x29dc3ab85f5007e 0x5a452f40e581ea) (w 0x396438288410e7a 0x3d424b80e50373 0x150c29e802300d6 0x6e407a40e58a82)))) (q (q (q (w 0x233421080bc8373 0x2dc0dc8c1317c6 0x7c24b80e5079e 0x1d5c011806b01ea) (w 0x2f607b85410a86 0x1934029803d0365 0x1f7c08187d90d2e 0x150405e87d10ed2)) (q (w 0x18143ab853d0a86 0x1c0a05ec01f007e 0x4144288479138e 0x6d40e9802b01d2) (w 0x1a5c537821f0a6e 0x193401e8cdd046a 0x1e4c0fa884100a6 0x7c24b84930742))) (q (q (w 0x8c035803f01ea 0x9ba015c60519be 0x7c466840e59eca 0x40e30281ad11ca) (w 0x7c08188e7111d 0x1b64205896c8373 0x6e407287b90fa2 0x55c21f81130802)) (q (w 0xcd4015847906ca 0x2f41ce833b066e 0xfc413802300d6 0xe6c07a80f70742) (w 0xe84011806b017a 0x162407280b68373 0xcd419b83fb06ca 0x1c342e5839d0736))))) (q (q (q (q (w 0x233435e86ff0de6 0x6e406c80df01ba 0x1ac05e84790056 0x3d401f88270046) (w 0x3dc05e90450742 0xae0b9803f104e 0x5745988a790d55 0x2f7a05ec0f702aa)) (q (w 0x19340298697007a 0x14f42a187a30f3e 0xf63a8879d0c0a 0x1ac0158e970179) (w 0x8e24b801f0046 0xc2c18382d7175d 0x77401f84971dc6 0x1a14588857e8057))) (q (q (w 0x9c01884190796 0xcd41a086e5080a 0x271c12681b509be 0x125c24986051c9a) (w 0x19341dd803f0f02 0x37c3bb874903ba 0x163c12d827a804f 0x209c01380f4817b)) (q (w 0xac1b086f7007e 0x2f2013c01f0046 0xbf40f48d7f025e 0x7c24b8841043e) (w 0x1ddc3a481dd0c9a 0x9c276855509a6 0x9e01181dd06c2 0x205c6c1807b17dd)))) (q (q (q (w 0x2022015c7490c0a 0x5cc37b87811dc6 0x2a7c7a0811e817b 0x24bc48a8685017a) (w 0x138c27685550056 0x125c3028027185a 0x7743bb80f5003e 0x8c37b803f0f02)) (q (w 0x209c7fd402782e6 0x9c4de817301ee 0x1cba013c023007e 0x21048198ee320d6) (w 0x125c07b860503ea 0x1d240ee801f007e 0x8e0b980270046 0x3046cd89531db9))) (q (q (w 0x8c00f8497091e 0x1d240ee864d076a 0x17ba013c1270eee 0xa946a880b704c2) (w 0x2da015c17301a6 0x1e0c0e786a719d6 0x2c8a072c76f0ee2 0x50c08d820f07b6)) (q (w 0x3040d682df027a 0xac34280e5004e 0x1dbc3c0872f0c9a 0x1d243bb877103ba) (w 0xfc24b8493091e 0x9e011807d003e 0x1840d1835b151d 0xb7c09e81430236))))))) (q (q (q (q (q (q (w 0x68c5398a0680c3 0x124c24780610172 0x7c0f78023092e 0x1fc477d813c80c3) (w 0x161c16d40e58182 0xb7c072864d00c2 0x125c249848f01ee 0x2eac05b8027003e)) (q (w 0xfc0d685931c42 0x151c35a406182e6 0x29a457240e59556 0x110a09ecaab0d66) (w 0x4f42c386b91a66 0x69c21a806101ca 0x38845d5801f035a 0x18fc1e78125007e))) (q (q (w 0x5cc01380f7016e 0x39607b899480c3 0x4242a6413d804e 0x2aac32986b3027a) (w 0x8c03e801f129a 0x3dc05b863f079e 0xf6a0dcc173004e 0x164c1f98ec501c2)) (q (w 0x123c05280c10772 0x8c01f84970926 0x1d7a052c0b7004e 0x1934645800f183a) (w 0x49400f81b9014a 0x9c07b80b70c7e 0x35920dcc17300c2 0x5a40aa89070196)))) (q (q (q (w 0x3dc3368e5900d6 0x9c011801f0742 0xb2c145896e83a7 0x7e464f83c50dae) (w 0x22c46b280e3033a 0x239c0e9864b096e 0x181431f80610372 0x9c011801f01ee)) (q (w 0x1860b980b7024a 0x29203bc17300ed 0x43435d80c11d62 0x1f84326813d0212) (w 0x1db433a816900ee 0x2eac710812500c2 0x7c01f8497016e 0x1344a84061804e))) (q (q (w 0x38c070819d20ba 0xeec32680c101fe 0x352c24b8493091e 0x98403e81cf007e) (w 0x181400f89830982 0xf646e5404d8046 0x256c75480e11596 0x73c0268c7d1d5a)) (q (w 0x8c03e801f007e 0x61c01e901a809b 0x9c00f80f700c2 0xfc0268e211756) (w 0x7d476283e0807b 0x55435480cb132a 0x1ac552878f1716 0x1443c587850cc6))))) (q (q (q (q (w 0xe8407b8605007a 0x8c00f84970926 0x153c1e2403d804e 0x2e94604838106b2) (w 0x18142b384ab073a 0x1ccc1e780270742 0xfc3a185870e62 0x186011807d0e8a)) (q (w 0x184052c2bd203d 0x1d14035863f0e7a 0xf4398865b0e66 0x13405b8bab1c42) (w 0x8c03e803f01ee 0x22ea01ec173004e 0x167420c80d3057a 0x1f439887430d02))) (q (q (w 0x1865d08022809b 0x13413380f70b76 0x1ac01e803f0046 0x11e434840ff804e) (w 0x3dc07f815501a6 0xfc011804d04ce 0x9c035803d0742 0x4960b98ca481ff)) (q (w 0x3fc0928f8500c1 0x9c026826701ee 0x18601e803f0046 0x198c339802b0ca1) (w 0x12cc2e4878e8057 0x388442e8983051a 0x1f415385f9103e 0x12cc672839c81ff)))) (q (q (q (w 0x2c2c2e589830f2e 0x3fc03085f51756 0x7c302802b00d6 0x8c013804d04ce) (w 0x2b7c01e83a1007e 0x3dc01e804d04ce 0x7e0138023007e 0x208c3e983010f99)) (q (w 0xf040ee83a101ee 0x7bc4274027803e 0x81c20481cf0716 0x18145d2864b10b2) (w 0xae00f83c1092e 0xac585852f0fa9 0xf040ee80f7004e 0x75460c4027803e))) (q (q (w 0xfc0138c2d09fe 0x9e00f83c1077a 0x32fc0d3864b0f41 0xef401f80f709fe) (w 0x7c1e087a30f52 0x1fa41b2888a8057 0x1e8432581ad034e 0x30b43cf8339197e)) (q (w 0x9c3d487a30056 0x7741d080f70c0a 0x3d2013c01f0782 0xd02015c0871306) (w 0x30b4403864f1a7a 0xfc40f8827115e 0xf600f83bd0782 0xf0472c81ed0c95)))))) (q (q (q (q (q (w 0x9c5a1404d803e 0x5cc026803d01ee 0x13401e80f7176e 0xf3c49f402782e6) (w 0x1365258784807b 0x1e5c3f38ce5139d 0x3d1c2fa804d0b96 0x2eac5858ed90966)) (q (w 0x14a42f1404d8956 0x111a030c17308aa 0xf4207fc11706da 0x12cc71041258226) (w 0x9c0268603103e 0xfc00f83c103ba 0x25e209ec17301ee 0x1e143c8878f06d6))) (q (q (w 0xf040ee804d0956 0x9c09e803f003e 0x74e16e8d208373 0x137c0e48b0100f6) (w 0xafc0e78e9b18ea 0xef41e0803f00fa 0x12d41b0831d003e 0x13476341ef804e)) (q (w 0xfc00f83c103ba 0x83e0b9802701ee 0x28dc3ec847d0e45 0x774255820f03de) (w 0x4f401f801f0782 0x13406381b9004e 0x7c1e081dd004e 0x31e0b980f7007e)))) (q (q (q (w 0x1340638f810c05 0x7c1e081dd004e 0x11b40b980f7007e 0xf040ee8027009a) (w 0x5cc07b803f003e 0x2dc6978aa2818f 0x317c3c887a30fbe 0x13406385f90a7a)) (q (w 0xf040ee80270956 0x386a00fc03f003e 0x347a013cabb0b1e 0x5cc47d403f845e) (w 0x31e0b98cae809b 0x4f62ed84b311b9 0x2da0dcc17307a9 0x96c05b41ef84ae))) (q (q (w 0x95e12e80b6841f 0x2da12dc58d016d 0x15ec05b425d8afa 0x9ee2bf80b684f3) (w 0x2da145c5db016d 0x20b405b42bf8966 0xb662b083608597 0x2da16dc573016d)) (q (w 0x5cc17f42e98ade 0xc960b987fa85ff 0x16da198c173090d 0x5cc2d9433782e6) (w 0xd862ba80b686b3 0x17921b6c1730bc5 0x5cc817437982e6 0xeae0b985e6873b))))) (q (q (q (q (w 0x2da1d8c5610bc1 0x162c05b426184c2 0x99613280b68777 0xbea131c263016d) (w 0x5cc42242fb82e6 0xf4643780b6877b 0x12da1eac5611121 0x269405b43db8ac2)) (q (w 0xf860b98a2e87bb 0x2da1f8ca09016d 0x28f405b43f39576 0x10d653080b687f7) (w 0x32e2220c7f9016d 0x5cc47e444382e6 0x11b60b9891488bb 0x2da23ec1731b75))) (q (q (w 0xf9c05b448792ba 0x123e31380b687cf 0x2da249cafb016d 0x5cc57e449794ea) (w 0x12ce64980b6893b 0x2da25bca7f016d 0x15845ce44ff96de 0x14a60b9882e8a43)) (q (w 0x307a1a8c351016d 0x331405b45318ac2 0x153e0b98a8c8a9b 0x34ba2a9c9c9016d) (w 0x350405b45558ac2 0x15ce4d180b68adf 0x2da2bacae1016d 0x352c05b457b99b2)))) (q (q (q (w 0x15fe58380b68afb 0x2da2c0cb9b016d 0x2d4c05b4297852e 0x162e70080b68b13) (w 0x33e22c6c5611c41 0x158478c458f82e6 0x164e2b08eee8b23 0x3e722cacecf016d)) (q (w 0x15847d5459b8ac2 0x16de2b08f3c8b67 0x3a4a2ddc5611099 0x33bc05b45c98ac2) (w 0x174e2b090808b9f 0x2da2edcaad016d 0x2cac05b45dd9602 0x178e7d080b68bc3))) (q (q (w 0x2da2f2c17313a9 0x158449745798af2 0xe8e0b983a28bcf 0x2da2f5c17317f1) (w 0x3cac05b45ed92a2 0x17fe2b08aec8be3 0x2da301cad3016d 0x205c05b46099192)) (q (w 0x183660980b68c17 0x2da30bc56115a1 0x302c05b462790ce 0x17be0b985ee8c73) (w 0x2da31fc1730c7d 0x5cc40446419e02 0x192e58a80b68c8f 0x62327c1731af9)))))))) (q (q (q (q (q (q (q (w 0x5cc5fb401982e6 0x198677b80b68ca3 0x2eaa331c877016d 0x15846b446698ac2) (w 0xaae15580b68cf7 0x2b3a357c889016d 0x11c405b46bf8ac2 0x1b163d580b688e3)) (q (w 0x2da363c5611705 0x237405b44b98972 0x1b6e0b98b588daf 0x2da36ec789016d) (w 0x5cc1df46f996a2 0x1c9e2b08cd0877f 0x2faa1d4c1730751 0x2ec405b47378ac2))) (q (q (w 0x1dde4c180b68e73 0x95223dc56108f5 0x9ac05b42558ac2 0x5ce0b9862e84d7) (w 0x2da159c2b3016d 0xdec05b462f93c6 0x85e10b80b686f7 0x2da2afc55f016d)) (q (w 0x69405b42fd85fa 0x9be13780b6834b 0x2da0e7c1cf016d 0x1ec05b44d589aa) (w 0x92e12580b680f7 0x2da081c5610205 0x9c05b402b8056 0x2de09e80b6804f)))) (q (q (q (w 0x8e25180230951 0x61a09ec5a7030d 0x67c44c45618b42 0x2f8c0c3419f8472) (w 0x396427489bc8ef7 0x1b8e371869a8eff 0x1e26119822d0019 0x1e2e38a85410e45)) (q (w 0x61a3d2c5d3030d 0x71423d47ab8cd2 0x26f415b818688f7 0x187c3cf42b78b66) (w 0x77c2e285250a16 0x323454d8bfa8b67 0x187e001807d0472 0x144c15b89bd0b65))) (q (q (w 0x3cd420442b78b8a 0x144c15b85c5137a 0x144c0f983b0856f 0x16ce4b3807e8763) (w 0x386205dc0bb0281 0x1d42d9873d053a 0x1f6461b82230b0e 0x136c5dc84e30aa2)) (q (w 0x14d43d082d90c0a 0x169447b87db0a66 0x81c0fd847b0e0a 0x16ce28982b70762) (w 0x161c05d887306d9 0x65c3b288cb0fb2 0x16cc10a81bd038e 0x23dc29987db070e))))) (q (q (q (q (w 0x7ec16082b90a6a 0x14942e287a10762 0x144c3af82b7040e 0x2ee410a87648177) (w 0x136e64d84da832f 0x61a062c0c50281 0x11ec0cb85d30b8a 0x144c29982b705b2)) (q (w 0x3b8c70c4535840e 0x42142a090830b0e 0x65c2e980bb0a6a 0xb6426d84e308f6) (w 0x81c2898533056e 0xb6426d8551060a 0x7ec15c8533056e 0x3dc10385130762))) (q (q (w 0x65e79281868177 0x232c59f81ef1899 0x7ec2628c1704d6 0x81c28985331136) (w 0x171480d8196856f 0x2ec15b80f70a26 0x3e8c285885e832f 0x226480c43b18bf2)) (q (w 0x103c6c382cd05a2 0x9443c581df0b8a 0x226c07b82070a66 0x11ee28980bb210a) (w 0xb3416888990e79 0x421423d81191b0e 0x17141d881870f16 0x144c29981df0a4a)))) (q (q (q (w 0xadc44d80f7040e 0x1b120cbc1970176 0x232a15bc661096a 0x23dc1c081930cc2) (w 0x2ec1038533032e 0x15442de43b18a26 0xc1d881cb199e 0x232c15b825b03f6)) (q (w 0x23dc1c0889b0326 0x2ec1038533032e 0x395c3d040bb8a26 0x1c1429c8706832f) (w 0xade0c48d948397 0x55a1d8c1610d65 0x17ac37d447b80de 0xde6292837889b7))) (q (q (w 0x136a285c17712d1 0x136e07a8e5d02ee 0x142a289c5a30f55 0x3694140450b8c02) (w 0x142c385842f01ea 0x61a285c70d080e 0x11c6594535829a 0x112c30e811702a6)) (q (w 0x37465b8331068e 0x1bc2023ccad01b2 0x5ac37e45b3860e 0x3d546138e868c03) (w 0x1bec2f286ef0d8b 0x12a4655817710fe 0x19f432b83b712ce 0x564380815b02ba)))))) (q (q (q (q (q (w 0x1c321dbc69f0e1a 0x58437e47b984ea 0x1bea1dbc69f076e 0x5dc386814d04ea) (w 0x7c63947d7904e 0x1bf432b87dda156 0x56c0b0815d0cfa 0x1a7c37a8701076e)) (q (w 0x209a231c463076f 0x21fc0c347e39bfa 0x1bec3f183008fcb 0xf041f786f70e0e) (w 0x53437a8701187e 0x57432b870d02b2 0x1b123f1c15b0cfa 0x8f47fb46c59956))) (q (q (w 0x209c774830b0926 0x32ac07a85eb0bca 0x14f47998706847b 0x1bdc36286ef047a) (w 0x1bec386814d094e 0x195c38083b70fc6 0x118c0ad867d02ba 0x1bba11ec69f02b2)) (q (w 0x5dc3f243b78bca 0x19f437d85cb047a 0x1c34231869f02b6 0x1bc211ec159029a) (w 0x8f634f823d02be 0x118e4c484fd0951 0x41cc3788ca91941 0x41cc37844fd847a)))) (q (q (q (w 0x1f8e05f8ca10d8b 0x24c02f846309f9 0x56437a8701011a 0xc0c3624093847a) (w 0x4c611e81590262 0x564839830b0de1 0x3b9c61f4085810a 0x1c041c180851312)) (q (w 0x21611e81590dea 0x1b141c1c2e11941 0x1c0408387ef0112 0x1f8c11e81590dea) (w 0x24c042808b1b16 0x8f40ac86f50e02 0xc0c6558a52810b 0x21404090730de2))) (q (q (w 0x1bd40ac823d1b16 0x2b144c440818e02 0x2541c18cda8113 0x3162045c23d02b2) (w 0x22c03c83031956 0x2ac04490730de2 0x8f437a870110c6 0x3f401481070102)) (q (w 0x3a203cc08502b2 0x3f401480790016 0x41ca03cc08502b2 0x1c0465086f11b16) (w 0x4c2042c23d0dea 0x1c0404a805f08c6 0x20411e81590dea 0x2fc042408180f2))))) (q (q (q (q (w 0x1e603c8081047a 0x1b12040c0b104f5 0x1bd46c5408594a6 0x2d52045c701047a) (w 0xe45af80c101f6 0xdc042823c8127 0x16ca03cc08b00f2 0x1e40ac808b20e6)) (q (w 0x21fc29786f680f3 0x1bf404184a30e0e 0x1c044e28f5b02d6 0x8f40ac814d0dea) (w 0x1e459480790cae 0x22e03c8b28810b 0xf14055c35b020d 0x1bd43f7807902b2))) (q (q (w 0x2c6042837f0e02 0x2c404180ab0785 0x1fbc03c823d02b2 0x2141bf87010dea) (w 0x180423083b28157 0x1c04042808b0156 0x1e432b823d0dea 0x8c09a8984810b)) (q (w 0x1bf4594808502b2 0x1e432b823d02d6 0x21fc6968b86810b 0x5640a680850a16) (w 0x1bf404187070e1a 0x8f403c865702d6 0x1e637b87010dea 0x32a47dc8c7b1371)))) (q (q (q (w 0x216362823d02b2 0x234045c05f08c5 0x22c04a408d806e 0x1e400f80370466) (w 0x1bd40ac823d010a 0x8c46b940378e02 0xde04280371652 0x8f45948a5313bd)) (q (w 0x124a045c037010a 0x3d443f88270b46 0x2c621784928157 0x12a45af8039194d) (w 0x3c1c285864a81f7 0x109c044805f0286 0x1bd4380848d1312 0x22c042807902b2))) (q (q (w 0x3ec098c23d017e 0x1bd4380822d1372 0x21400f823d02b2 0x3ee045803700f2) (w 0x2d7c01c87f50129 0x1bd438081310952 0x21400f823d02b2 0x4c607d808b00f2)) (q (w 0x2b2c4318f070101 0x13c2858427085e 0x2d7c09d84a90286 0x24401c80350126) (w 0x4c44dc805d012a 0x7c01b808b01f6 0x1c0403c8605010a 0xde11e81590dea))))))) (q (q (q (q (q (q (w 0x19f40b280db0de1 0x25543eb4079806e 0x32840b286f08103 0x1e601b867d00f2) (w 0x19f403c81630cad 0x59c37e4079806e 0x1e601b867d00f2 0xde01b81650cf9)) (q (w 0x1bc40ac89d30479 0x176a01bc079006e 0x60429a40799dda 0x209c38686fb0b96) (w 0x1c0c81b8b5e810b 0x14f42a184a90e0e 0x60437a870102ee 0x61a045c6f7003e))) (q (q (w 0x170427780939dd2 0x1bd438084a916be 0x172c00f8181029a 0x22c042870d0df6) (w 0x2dc255894081b7 0x8ec4dc86090e0e 0x1bec3808233045a 0x2d9c4ac8e5e81f7)) (q (w 0x126c38180fb133e 0x24f42128da500be 0x36c203842f0856 0x18140c086f50e02) (w 0x1c3407a86f7003e 0x22c2f5808b010a 0x6040a686fb01ea 0x22e0c08e16810b)))) (q (q (q (w 0x21404581810101 0x2d32040c7010dea 0x28e4042c14d0306 0x20432b806b006e) (w 0x150c0c340db8dee 0x3c6c38180850dee 0x2143d540fb8cd2 0x4c42d180f48263)) (q (w 0x20c6d289a68263 0x21401b86f50e02 0x14f438380810cae 0x1bba09ac1310dee) (w 0x265441081090852 0x1a5c02986fb167a 0x195c3a081350c0a 0x150438387050102))) (q (q (w 0x21401b86f70a7a 0x1d0207dc13101f6 0x1bbc01b88210102 0x21fc3dc41318df6) (w 0x204042802302ee 0x94438241358df6 0xf34205863a829b 0x26c06e81170002)) (q (w 0xce40aa8a63074e 0x1834381409b88f2 0x1c2c413814d0136 0xdc37986bd0dfe) (w 0x1c0437d83450cae 0x26e07a87410dee 0xcac5de820d1371 0x193404d84931d7a))))) (q (q (q (q (w 0x4c404080850106 0x2d7c216845f01f6 0x26e38086f5026a 0x2d9407a828d030d) (w 0xa9c0428037138a 0x26c38685cb0262 0x1bda04dc0db0df6 0x55206dcda5134e)) (q (w 0x36a09ac0370e82 0x20432b809b02fa 0x1842040c085006e 0x213c0c34085857e) (w 0x36e2c283588137 0x3c0098d670ea9 0x2ae4559414d8012 0x1c6477e871a841b))) (q (q (w 0x8f613e80f50d42 0xcae0d381e90931 0xd6e271829d06b1 0x20aa1bfcd3f0f59) (w 0x5ac00a4383910e 0xbd40c3416b8daa 0xece3e1905c874f 0x1bea1e1c23b1751)) (q (w 0x325c0d943c59d3e 0x102e29e8724879b 0x1e9a213c58708d9 0x35465687a912d2) (w 0x118e2c386128853 0xd3a24cc69719b9 0x202a1a7c69705b2 0x14c24c44fd838e)))) (q (q (q (w 0x181429e901b0f46 0x7d416c8df68933 0x3072285c21f0446 0x1ed2297c7c3033a) (w 0x52c3a245358c62 0x29c45998ae88297 0xb3c49b87448b67 0x182617a87008c03)) (q (w 0x1eea318c8db115d 0x61c26284c10a7e 0x131c26085730cd2 0x6bc6d58631169a) (w 0x61a0d5c1ab0362 0x2d340d5871f0eae 0x130c260883d0c62 0x1e742e587c88357))) (q (q (w 0x1f142cf88f8835f 0x6ac0d7870111b6 0x18c40c341ab8eae 0x6bc0d5807d0c12) (w 0x359c36a41ab8eae 0x56409d894c835f 0x6c647887208277 0x4ee02780490275)) (q (w 0x1f9a0bcc1791b39 0x2c2c0c3448b8916 0x1804167870e8983 0x1e8c29d879e859f) (w 0xcdc2c3848a8987 0x6ac184433786b2 0x1e8477a849c8613 0xcce0d5833286b3)))))) (q (q (q (q (q (w 0x1932245c1ab1321 0x6ac49e449d8356 0x131e0d58988898b 0x421f9c1ab07e5) (w 0x6ac00640118356 0x1e0d58006801b 0x2b9a29fc1ab15a9 0x6ac5bb45738356)) (q (w 0x18260d5896a8c03 0x2f9a318c1ab1835 0x6ac692463b8356 0x6fe0d581be8c9b) (w 0x3832362c1ab18e5 0x6ac6c546d58356 0x1c7e0d58d7e8e03 0x17822c8c1ab0b21))) (q (q (w 0x6ac83345e18356 0x1e760d58b5e8eaf 0x31823d6c1ab156d 0x6ac0d947b98356) (w 0x17c60d585f08367 0x4ba3ddc1ab0fb9 0x6ac041412f8356 0x18360d5860c8107)) (q (w 0x47a31ac1ab0c69 0x6ac78a411f8356 0x1de60d587788f87 0x321a3e2c1ab1a4d) (w 0x6ac50947c98356 0x4ae0d5812a8faf 0x25523eec1ab1945 0x6ac42347e38356)))) (q (q (q (w 0x3e60d580f88fcb 0x1be227bc1ab09ed 0x6ac2f446f98356 0x1fa60d589ba8bd3) (w 0x3fda3f6c1ab18a1 0x6ac21b47ef8356 0x157e0d5855e886f 0x9aa013c1ab004d)) (q (w 0x6ac159426b8356 0x1fc60d58e2c8567 0x1e221bdc1ab06f5 0x6ac04447898356) (w 0x2360d5808c8113 0xf32045c1ab0115 0x2fc09c41ab8356 0xc9c3ce853e879b))) (q (q (w 0xc22191c323065a 0x1fc3cc43098516 0xbd450e818680ff 0x27ec03e82f58dfa) (w 0x21043d787b10a72 0x3bcc3f48c5a8a7f 0x1f43aa8a271132 0xab23f9c2390a7e)) (q (w 0x1edc7798b3f00fe 0x260203fc7f30472 0x8e4779807f0406 0x1ab203fc89900fa) (w 0x2364495871b05a6 0x226429f81591a56 0x42c3668a9c8407 0x366438d82e10d5a))))) (q (q (q (q (w 0x5644fd8fb30fd2 0x226416682390a7e 0x1bf203fc20300fe 0x1ec429c807d074e) (w 0x1fe03f89fb0f5e 0x1bf403f807d1439 0x293c1eb407f80fa 0x126c20283df0142)) (q (w 0x544021806f0672 0xb34114420382aa 0xbbc726824d058e 0x3c404c80f2855b) (w 0x6fc40d409986ee 0x37c71d40f1835a 0xc4c18a893e837f 0x1d2c5f881be85a7))) (q (q (w 0xbbe11c85fc837f 0x8a2169c5c705a5 0xc445ed437785a2 0xb4c3b543a78626) (w 0xc4c18889e685a7 0xe9e2ec83a68627 0x1d7206dc4e301b5 0x172c22143d792f6)) (q (w 0x14fe2ec818687bf 0xf5a189c3130ed5 0xc4c3a743d7857e 0x17f611a82228627) (w 0x1b360df826b0de5 0xf7a24bc497091d 0x1d642d387470a86 0x1dac3a780f70d9a)))) (q (q (q (w 0xc4c3a946cd8e96 0x169c1eb87588627 0xc5418880f707be 0x1b343b0853d0e9e) (w 0x1bcc3bb874b0ed6 0xc563a3889b037e 0x1d3c18a83a70e21 0xe9e2fa8312862b)) (q (w 0x6fc379807d11f1 0xc542d083a707af 0xe9e18a86690eb2 0x552169c59905a5) (w 0x197217fc2ff0a0a 0xebc033876116f2 0xc3c1cc839f0fd6 0x17d40e287530622))) (q (q (w 0x1bcc18983a70e8e 0xb4c18a41bf837e 0x168c3a542d38ece 0x1804554430f862a) (w 0x1d743b084e90623 0x150c2a0853d0eb2 0xb4c1eb81bf061a 0xc543348747061e)) (q (w 0xb4e0e38670837f 0x160414b85790349 0x69614585e3057e 0x2dc1f38e0504dd) (w 0xe2c66e821504ae 0x178c0d2800b0972 0xa2c384801f0c1a 0x19c422081d5057e))))))))) (q (q (q (q (q (q (q (q (w 0x69633881c505a6 0xa2c1be87dd07e5 0xdc400583d9057e 0xdf42c4833306a6) (w 0x69418b828b057e 0xdc4001834084df 0xca40d2837d0b12 0x9be15f828b04de)) (q (w 0x9e41f985b90aa5 0x69415f828b18d6 0xcc0188c6c84f3 0xd0412589d7000a) (w 0x12842f8848f18d6 0xafc14586d713e6 0xfca13cc279034a 0xc9c13cc27918d6))) (q (q (w 0xa2c5d2805914da 0xb4e0d28317057e 0xa2c169832d00b1 0x154411142d3857e) (w 0xd042a98bb50066 0xcb425b8329034a 0xafc13782d30a2a 0xe141c08278861b)) (q (w 0xb4c0d283170666 0x8543184279861a 0xc9c5638353096e 0x14540d28317057e) (w 0x9e4186826f05a6 0xa5c139848a834b 0x9be247800f0016 0xaec15881bd0bc1)))) (q (q (q (w 0x71414b83d90b02 0x99426b86ae84f3 0x73a15dc5cf0c16 0xccc1c4879d060a) (w 0x4e423342d3803e 0x25840c3430d8922 0x13bc26c8355011e 0x286c72c81dd05a6)) (q (w 0x81c102892b0b2e 0x86c15d81fb035a 0x9e400981bd042a 0x181c00f80f7038a) (w 0x694585826f06e6 0xcca047c48f0056 0x1b0a103c01318de 0x72436986491b26))) (q (q (w 0x13bc42842158b02 0xcd426c83070202 0x16ac06f8405138e 0x73a098c79d0262) (w 0x9be33184910506 0x4c416683ab078d 0x9bc1488b0b0892 0x30140da808f0432)) (q (w 0x2bc78380050152 0xc6c1e583d906c2 0xac2468491090e 0x2a60d286630b0a) (w 0x9941378461040d 0x121c05483dd13ae 0x2b1c1694131891a 0x23c3e182051172))))) (q (q (q (q (w 0x1fbc03d82691c6e 0x30143ce8d1c811f 0xc1c0e74207958e 0xb2a10cc4910f3a) (w 0x13bc3ab84d90066 0x1ec1038219185e 0x27cc33182730fde 0x41043a84033891a)) (q (w 0x160404781090066 0x275c139836f0892 0x77424689f30cc6 0x121c05483dd20a6) (w 0xce09881a5003e 0x1e7400782151171 0x1f43bb8c6f039e 0x414c0ee81310066))) (q (q (w 0x12340d280a907ba 0xce2438449003e 0x1b6036811702a5 0x23e0df80cd019d) (w 0x19c52d8b63086d 0xb746f040a98c0a 0x226c2ef82d8819b 0x4c60de85fc819f)) (q (w 0xa5a0e9c1d30bc1 0x98444d811b20ba 0x53c39242078ade 0x303c5b181b2842b) (w 0x3bc210cc1f514de 0x19a43d242658662 0x9ce0d384dc84df 0x14ec0cb858b0f3d)))) (q (q (q (w 0x151407b81870f46 0x2c9416d828e84f3 0x2f3c7bc89f50382 0x9e436e884e8507) (w 0x10c04f42978506 0x195452f8289138e 0x100c19e809f837e 0xa9c2fb87851d2e)) (q (w 0x6d41418279109e 0x1bec0ea85c1080e 0x1514042879f052e 0xa0c13c8b0b109e) (w 0x199416686da852f 0x8c411982c50e66 0x7d4308821f05b6 0x17dc2de85450c0a))) (q (q (w 0x9e45858297109e 0x764446421f8506 0x213c5858297043e 0xc9210fc28304f2) (w 0xe043cc8bcd0826 0x64c2ac83a1003e 0x87c3d184f5046a 0x400a10fc7850ea2)) (q (w 0x7c3cc815918f6 0x1ccc0b2868884f3 0x12a427c879c8507 0xa5e0e7842f0b82) (w 0x31ec1418279200a 0x87e10f81590ea2 0x1a0a133c2672169 0x126c6e44279a01e)))))) (q (q (q (q (q (w 0xb94446834d0577 0x369404a8ab11062 0x9e42628e1d00be 0x8cc61c89591cbe) (w 0x109421582671726 0x401c00f81cf091a 0x5640d381a9080e 0x1892162cfdb00a2)) (q (w 0x4dc2c58c670bb6 0x13e41b180950686 0x11843ce8c390076 0x12a44a2826704f2) (w 0x6a40ac801f039e 0xb1480385bf0776 0x5a400a403b9fb6 0x24007872d012a))) (q (q (w 0x7c25482970266 0x32408280a308fe 0xeec0ed81d9020e 0x6a42df902b0b82) (w 0x11fa00ac03b02b2 0x5601d8015085e 0x24a01dcbe30135 0x1ddc774409381ee)) (q (w 0x1db41808095843a 0x5f414b831d0ec6 0x7740ec8d73039e 0x3dc75e89f30b82) (w 0x181423f801f085e 0x369204dc015043e 0x1302051c0cb0526 0x254064c0f701f2)))) (q (q (q (w 0x25600a8605096a 0x13c40e08e6709bd 0x3d42d580c88267 0x2540e781330102) (w 0x12545b585c08193 0x32403e830b1b4a 0x32607b809b002a 0x18c09bc6e50101)) (q (w 0x170420381a70486 0x4dc0e7406383b2 0xc1b9838900c6 0x1f7407a833512b2) (w 0x25474e813309be 0x74400f81a70a66 0x7642e0848d080e 0xf8409a40638192))) (q (q (w 0x2ac4172857501ea 0x21241238d11039e 0x1254246842500c6 0x7440ec80a30b82) (w 0x6a458580f90192 0x3dc00f809b034e 0x1e5c069883480c7 0x87c42785cb1852)) (q (w 0x18c07b809b002a 0x17ec1468f7a812b 0x26c04a84088137 0x87c00a8063034a) (w 0x2560c98be2802b 0x5404386dd01e9 0x7c03181a5012a 0xb9c1e8888c802b))))) (q (q (q (q (w 0x31ec6a38183092a 0x540d381a90462 0x163c3db401580c6 0x11fa031c5cb1852) (w 0x181424b4095802a 0x1f9c486854c8137 0x12042f980628147 0x1edc3cb87a901d6)) (q (w 0x25425986ed0496 0x17cc2e2860b0146 0x354585884f0cd2 0x8b460040a38f2e) (w 0x2543768509045e 0xf2c21e87e70afe 0x17cc3d48405125a 0x9f4585884f0cd2))) (q (q (w 0xafc3cb8ce501aa 0x17c2064c6691616 0x4ce30588ef02fe 0x2c2a051c0c90145) (w 0x36c12e40c9834a 0x6d458582bf0c72 0x167c1428287049a 0xddc39240db8b8a)) (q (w 0x1f8439f87070fbe 0x1dc44ff86a6826b 0x32b209bc6f70d0a 0x150c09e41a781be) (w 0x26f4204413d81ee 0x74607b82748383 0x63c0ca84d10db1 0xb7416f85f0832b)))) (q (q (q (w 0x156a0ecc6050bba 0x181402941db845e 0x90e2d384cc843f 0x26ca12ec0f71509) (w 0x246c2904185830a 0x206a13ac605183a 0x1c7a142c5c103aa 0x19c0548e691266)) (q (w 0xf6c13a89bc852f 0xb2e6808dde858b 0x195403381090431 0x7e431b42d394be) (w 0x1c9a172c5df0d7e 0x3aaa173c2df03e2 0x40c537880b189e 0x246c02b804f07b6))) (q (q (w 0x15e2ef82e50c6e 0x40e53786170a6d 0x248a0a9c0f702a5 0x54c0338ba3044e) (w 0x1e42172c0f705ee 0x3dc29442f787c2 0xc4e2aa87de861f 0xf8218ac0f70ef5)) (q (w 0xe44192432781ee 0xcf607b853e865b 0x61a17bc2f70e0d 0x3dc11441879db2) (w 0x2f8c0d28e588453 0x3dc76c82f70683 0x5947a6869485ef 0x1cfc131800b0026))))))) (q (q (q (q (q (q (w 0x1c921a1c2f700fa 0x1416682d10bba 0xd4e03e873f0026 0x53c39288c704b9) (w 0x3b6417b834306a6 0x19a454242f78fc2 0x3dc39288c705ee 0x1f439f872505a2)) (q (w 0x1c021a1c7e1029e 0x59434a8bb30026 0xd4e03e873f0686 0xd562548a5d0f39) (w 0x7c1aa88110111 0x1a5405c80e106a6 0xd0c0ac8bb302ca 0x226009807d0e7e))) (q (q (w 0xf3c0448e3f0e0d 0x1f7a05cc7a305ee 0x12ac1ed8c6f007a 0x12a43ce883b14fa) (w 0x7c3c883fd0172 0x19a43d1800b03ba 0xbdc04487070b4a 0x4c3f0863502fa)) (q (w 0x1e421a1c0130e02 0x29e45d943538172 0x5f43be806b02aa 0x1c1c06f83430cde) (w 0x1ba21aac0f70112 0x1c943d182f70892 0x2240118355118e 0x1e441a9834302fa)))) (q (q (q (w 0x1c1c6ca8d128047 0x1a5433781630112 0xb4a1a1c0f70046 0xd4e72c82d38bbe) (w 0x29f43ef8c6f07b5 0x1f843ce883b084e 0x181400f83fd0952 0x4c05c808b0efa)) (q (w 0x22438382f70016 0x1e441a180230d2a 0x1c941278a228117 0xda455740b98b4a) (w 0x1a430e887b08aa 0xb4c52f81170faa 0x1efc37080971522 0x2e407b81bf0f46))) (q (q (w 0xa6c6568417081a 0x60c39f81810cde 0x1c1c6ca808b02b2 0x1a543d182f70112) (w 0x8e3f087910046 0x3dc0118e7f02a1 0x1cfc4d9866e80d3 0x1a40ac8b8502ba)) (q (w 0x1e42034c0230d6a 0x1f82034c06901be 0x8c35a87a31842 0x3dc1a081868113) (w 0xdd438487d48117 0x39fc35a87a30efa 0x25e01180890fc2 0xd0476c83270e0d))))) (q (q (q (q (w 0x25c0e7879100fa 0xa42011c0890046 0x542044c0e104c6 0x3dc0aa409781ee) (w 0x55607b815682a3 0xbea0abc0f7050d 0x3dc144418781ee 0xa2607b895e850f)) (q (w 0x25a217bc0f712e9 0x3dc36f42fb81ee 0xd5607b8a2a8687 0x9421b0c0f70885) (w 0x3dc487425181ee 0xda60df841486c7 0x21b7c1bf0c41 0x6fc43d4001837e))) (q (q (w 0xdce0df861c86e3 0x2d721bbc0f714a9 0x6fc0f2437d837e 0xe0607b8cbe83cb) (w 0x240a1c2c0f70a9d 0x6fc22c438981ee 0x35e0df80d68717 0x163a1d3c0f7134d)) (q (w 0x3dc2f543af81ee 0xf5e07b861887a3 0x18fa1d2c0f70749 0x6fc0ba43dd81ee) (w 0x6ee0df81ba82eb 0x621efc0f70c9d 0x3dc3284019837e 0xf9e07b8a6287c3)))) (q (q (q (w 0x17420dcc0f70371 0x3dc61243fd81ee 0xea60df83a88827 0x27220ac0f70a8d) (w 0x3dc061409d81ee 0xc0607b83008187 0x1082213c1bf0895 0x3dc092442181ee)) (q (w 0x10de07b8560824b 0x144a21ec0f70f55 0x3dc23d444181ee 0x5ee07b817a8887) (w 0x11a214c0f70851 0x80a023c1bf01ee 0x262101c1bf01ee 0x3dc17f4099837e))) (q (q (w 0x1b607b806c837f 0x27a137c0f704dd 0x3dc01d409f81ee 0x18e07b80628077) (w 0x36a051c0f70145 0x3dc09a40db81ee 0x4d6084809681ef 0x25a103c2070bd9)) (q (w 0x39fc17242ff8196 0x662ec801885cb 0x15a2225c2a7010d 0x379c043445980fa) (w 0x75e0eb808688cf 0x1dda10cc5df0431 0x1674496447b9136 0x122e0d48624890f)))))) (q (q (q (q (q (w 0x92a105c1ad0415 0x1fc43f6424b835a 0x125e2d08c88891f 0xb9a099c6050265) (w 0x17ec22541ad835a 0xffe73183fe85cf 0xf2225c5110969 0x58400c403d8b3a)) (q (w 0x5862a084088033 0xcda24cc4990ee1 0xa9c23243378b1a 0x12862d1840888cb) (w 0x12ce4158bc11299 0x1f6225bc59b0811 0x1c1439e87230532 0x206420444b98fb6))) (q (q (w 0x1336069849a8983 0x169c268c84f0811 0x8ec64644d9810e 0x38c1d388550cea) (w 0x69226ec0cb01c2 0x19a421b44df995a 0x141c0ff81e4886f 0xdac2ea85410a1a)) (q (w 0xfc405a8b6c83cb 0x25437680b58926 0x7fe1458709043e 0x1e5a1f8c1c51829) (w 0xa4227ac7d30b4e 0x85c10382610c4e 0xb340c344f980fa 0x189c09a85ec8a0b)))) (q (q (q (w 0x13e413082910196 0x143629e87e089f3 0x13e2288c5a70811 0x4072289c84f0cd2) (w 0x14560d284f90782 0x19d4641816902a5 0x3e6c03e87450a2a 0x102227cc78309f2)) (q (w 0x13d62898ac909ea 0x7fc28ac81f0811 0x7fe27a85131416 0xc5227ac81f09a1) (w 0x2cd432d4513903e 0x144a290c73b0e7e 0x213c23e4513909e 0x16340d28b728a53))) (q (q (w 0x32c6a886948a67 0xd043ef8a45101e 0x144c0ee80870a7a 0xc29985288a7f) (w 0x14fc28981c919d2 0x12ac01e81a48a53 0x21c4278c1916e6 0xc294872b0e52)) (q (w 0x144e28981c919d2 0x144c3d18f7d00ed 0x3252289c1dd109e 0x13e452283cf01c6) (w 0x38e28980870fce 0x89c45f82671355 0x2dcc11181310f5a 0xc03e82bd16f2))))) (q (q (q (q (w 0x38c67481c90012 0x32c4a540e38a26 0x1e2c0d28a45101e 0x21f420480e3010e) (w 0x2912071c84f01c6 0x2cc4332806b0912 0x38c399877116f2 0x144c674807d0392)) (q (w 0x13e62a1840881c7 0x99c3c389ab0185 0x89c11a87c3117e 0x70c112822316f2) (w 0x33a4004800300fa 0x320420445138a26 0x213c071881f0a26 0x12c1a5863281c7))) (q (q (w 0x261c510848d04e2 0x1f44548c7f1f32 0x203c0718eb5000a 0x1c2dd8014800b) (w 0x33a40018c0d000a 0x203401780cb01c6 0x1b9c1ee8a46800b 0x161c09280ff0ada)) (q (w 0x1b1a017c3cf0ad6 0xb64270404b8392 0xc60e480311962 0x1f940ee80770429) (w 0x12c018829504a6 0x1415386690a16 0x7242ba40318392 0x1022018c031000a)))) (q (q (q (w 0x12d423d804b8b26 0x2c2c01889bd000a 0x202c1ed847081c7 0xc40e180e3183a) (w 0x2f22001c003000a 0x1a52002c8d70a86 0x5b40b287b10e02 0x1cfc3b18b851766)) (q (w 0x4745c282e48063 0x177c0a780850d7e 0x2e39f81f70016 0x1c92042c8c7174d) (w 0x262071c8c711da 0xcc41928017022e 0x59c07980970ffa 0x18da00bc42301a2))) (q (q (w 0xafa068c6cb0a7a 0x1d12079c4ab15c6 0x3484445416782da 0x1d342d582508387) (w 0xa2c32486d30d96 0x7260cc88630bc6 0x6d410ac0df050d 0x13821a5c24f0b4a)) (q (w 0x6640ce834b062e 0x9f436188630392 0x2fcc37a41c9810e 0xc5c0ce81c90697) (w 0x6745f941c98332 0x1f12211c199062e 0x3a7427081e903aa 0x83c4eb41d5862e)))))))) (q (q (q (q (q (q (q (w 0x169412844719136 0x75432486cb08e2 0x66418d819d03ea 0x1b4c21188630392) (w 0x1b0c648847c8393 0xc6e3a4819883ab 0x210a211c543086d 0x33fa238c6290b4e)) (q (w 0x102223ecc910f26 0x18a418d854308e2 0x6660cc847d0392 0xc4a0e4c5431b41) (w 0x662189c5e70a7a 0x1664204431b8026 0x4641c6872e88fb 0x134c446450b85a2))) (q (q (w 0x18146f9451384ea 0x1dc429e87a28a53 0x14fe28687828a67 0x20a450585430aed) (w 0x113c28688288a8f 0x2fa41c6450d8a66 0x153e12789268a9b 0x109a17bc2d105ed)) (q (w 0x1f1c036846f01ae 0xa74511844f0dd6 0xe4406b815088df 0x106c1d1839d06e2) (w 0x44c00040d7883e 0x23c0a8809700de 0x1b435e86ff0752 0xdc61238ec8811f)))) (q (q (q (w 0x42408c8af10e51 0xe8e08980968723 0x1c3a1d4c22712ad 0x109a20dc7330232) (w 0xe6c00e834906e6 0x1b4089843b0732 0xd26176865a8227 0xdce116822b1055)) (q (w 0x95e12b825b04f5 0x1caa1cdc5a50879 0x1ad220fc72905f6 0xa1a20ac6bb082a) (w 0x340b54427836a 0x39ec333400d800e 0x10ee72c840882d7 0x35d425645518cd2))) (q (q (w 0x59e0b387b6895b 0x19b22aac15f0d41 0x2ff43a1455982d2 0x346c211837e8ab7) (w 0xa9415e88508847 0x14f401180d08ac3 0xb8c4da8d7681a3 0xb8e7bb815905c2)) (q (w 0x3ddc17181591b99 0xd64171c3b105e2 0xb8c4e28f5085e3 0x1e8403e87050f1e) (w 0x1e3c06f82e31f22 0xd663d0807d0e0a 0x5d420183470649 0xa1a0bac45b0716))))) (q (q (q (q (w 0x3214178401b8036 0x17c2178c3590902 0x9063028241048e 0x131c254844906d9) (w 0x14943c187491542 0x5f40ee801f0aae 0x315c53542478d4e 0x1a121a3c2d9137a)) (q (w 0x1e0c55582471b5a 0x1e043b78771079e 0x7741a385f50bce 0x1d241a38aa10fba) (w 0xcbc7fe424783ba 0x181413b8bd0865f 0x97e15a825e86b3 0x3c412983590b7d))) (q (q (w 0x97e12f868a81e3 0xad604380f101e9 0x303a1acc9b31b4d 0x25c0a8810900ce) (w 0xc9c01b438b8c0a 0x116e08482888763 0xa243d3839105e5 0x972179c0870832)) (q (w 0x1a0408c839185a2 0x104c7e182f30d12 0x36946cb42f3810e 0x19a41798a1f10a2) (w 0x245c6cb42f39f86 0x1f450f8da5162e 0xbce7e1808705e6 0x34da2abc58d0879)))) (q (q (q (w 0x358c43a456984a6 0x358c348456b84a6 0x15ac20c86850a86 0x4172129c2530ad2) (w 0x9d4108802d09fa 0x420c43a89ff0d72 0xb607a84190f4e 0x1a142a082d31ff1)) (q (w 0x287c07a802d0d32 0xb62ab82f304a6 0x1a02179c41913b1 0x36941c8c07d0722) (w 0x1a2427ec8f10232 0x3f0c043841305e6 0x42414b878c85e7 0x1064069828902a2))) (q (q (w 0x2cf41a78790852f 0x1dbc0eb88bd0a7a 0x87c34b83b883af 0x21d429e87df069f) (w 0x15ae0eb90830f02 0x1a54348834f1ff1 0x1a1429e85430a82 0x155c0eb856b0832)) (q (w 0x3bc0c3402d805a 0x119c35482d50716 0xa1419786cf09ae 0x1d3415a87970e62) (w 0xb420380870d0e 0x110423f800300fa 0xb5608c839081df 0x3be077844101e9)))))) (q (q (q (q (q (w 0xd3e3028b130b7d 0xb420382b503ad 0x3db464042b581de 0x3db438a4391838a) (w 0x1dc4554902088cf 0xe467cc83910a66 0x320475e902719b9 0xa2408c88c70f16)) (q (w 0x119e00f84670a7a 0x150c66e90270f3d 0x14cc3b8901b1d7a 0xe4600f839108ce) (w 0xd1a078c40701e1 0x14f40a7821f0efe 0x15ae1ed8bc688cf 0x119c0ee824709d2))) (q (q (w 0xe4414280f1167a 0xb423f84070c0a 0x3202078c2b501de 0xa2408c88c709d2) (w 0x3a2c29942858a7a 0x3ada142c543050a 0xa162e08285081e 0x1dfc1c8c63d0b7d)) (q (w 0x6b42c1456d8b82 0x1dfc27884e919ba 0x15b429e82c50b82 0x3bc15a80f1050a) (w 0x2cf2162c407005a 0x91c75e84e90ad6 0xa142b682c503ba 0x3bc15a860501e2)))) (q (q (q (w 0x3c6203847f005a 0x150c34a8aa90d21 0x3bc07886850a7a 0x1cca016c407005a) (w 0x110402840ef87a2 0x40dc3ce40f1805a 0x56c29e86b90fbe 0x21d43b4816f0f02)) (q (w 0x14f40ee416f8832 0x2aa439f42858a8a 0x5bc0b287b3203e 0xb40ac84a900a2) (w 0x3c41428407003e 0x11245e5416f88fe 0x22741d98266856b 0x9d40fa884116c6))) (q (q (w 0xee415a8fc304a6 0x1a4c0298aa90d2e 0x1a142a185410d22 0xa140b786950d12) (w 0x56402884a901e2 0x7c2038605005a 0xa94282402d88fe 0xc0e787310bba)) (q (w 0x3d43ca808700fa 0x11fc302802d0afa 0x1f9c2e582f281e3 0x2bc414b416f8f4e) (w 0xc23d81cf20ba 0x9443ec425380fa 0x94c50f882505a6 0x10643d3878102de))))) (q (q (q (q (w 0x3c6016847f01e2 0x1f400181d9039d 0x5be07a80870e9a 0x1962128c55f02a1) (w 0x544033806b0082 0x17c4001849111e2 0x5430284070926 0x542129c47f005a)) (q (w 0x12a40c088f11cc2 0x73c00f840704a6 0x3e3c016847f00fa 0x3c400a816f01a6) (w 0x1e7a129c47f005a 0x80e3688f790406 0x34c129877104a2 0xb4078801502de))) (q (q (w 0x16ac180425388fe 0xa5e39586ef0e4a 0x7c20382b311e2 0x1c92162c01502de) (w 0x6d41cc8b790376 0x196404f896d0002 0x19c035806f0672 0x1c7439086ef022e)) (q (w 0x25c1d181510d82 0x5bc162821d11e2 0x2f3c204406f802a 0x34c1298f8f00de) (w 0x540b7840d082e 0x3c4427847f005a 0x17c482e84d680df 0x124c130847b039e)))) (q (q (q (w 0x54302807d0006 0x17c4084834e813f 0x6ee302838b012e 0x28e2e580a30e19) (w 0x540b780d30375 0xb16126856484a7 0x101c078825300dd 0x1022037c02d08fe)) (q (w 0xbce34c80f18b3a 0x1bc61483998d0e 0x1a2427e867e8747 0x1be0378c290d36) (w 0x1bc04f8da50375 0x11fc20383a3002a 0x69443a406f805a 0x69445e41bba106))) (q (q (w 0x124c2f841e183c2 0x5415989bd00a6 0x101c30284190376 0xe8e0f08341003e) (w 0x150434881a50d25 0x11fc1d186850a86 0x209420443a3805a 0x1f9c2ad85cb00fa)) (q (w 0x1bc02884190f4e 0xfd481d43b38746 0x117c490873f0602 0x99c3878bf50e8a) (w 0x73c13c8b930506 0x1124028807d0926 0x101c00f81590952 0xecc016847f002a))))))) (q (q (w 0xc061d1806f02ca 0x1aac2498dd10be1 0x101c30282831fbe 0x11fc00a83a300de) (w 0xc041d8440d805a 0x213c1d1806f00a2 0x103405184088603 0x27c01b85ab02b6)) (w 0x11fc01683b30602 0xe8c0378051080e 0xd9c1fb84428603 0xd9e08c86c92076)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1841990940500246534),(1,123710024900743),(2,1035930179346489371),(3,98967590600839),(5,72544220187029473560977520),(6,67706487500997273905659937),(8,98967590600851),(10,1121520017240039538),(11,299611716231630600910716289049),(12,3689785713937504026653),(13,4353679326864226770951),(15,15101321425),(17,131956496031856),(19,9150643533480057020530),(21,137454121009238),(22,122605747986521),(23,337580879647751255321337733611097466224646),(24,1080985969245421601),(25,75566387139613603042926706),(27,12214255649),(29,131956831895670),(30,37783433413509930248003671),(31,132506923147430),(32,6383294109016499798150),(35,166077901963578938770312482758176704577568),(37,126452025417838),(38,549502383840256055),(40,704545),(41,137455128633517),(43,41377089729009605923507005843508715632),(44,1126029664987136204),(48,4612235521361185562701),(49,8264825959793124139095),(52,1080987615492964407),(54,50033080926219),(55,1004386287170035744),(59,67078129066063),(60,34563863143392899666905772818099740786),(61,8302039239802601447538),(62,1581239),(63,128657894416480),(64,123707273224246),(65,8892344075502973329561),(66,1080966172666945568),(67,1523798),(68,100615582802034),(69,1080987613546823792),(70,4564057202517106535051180687630478),(71,55009703870686927526297625),(73,126456052007022),(74,136904164319346),(75,2147696662),(76,1115163859590176713656726126375146872920686598),(77,1099002568859394162),(78,549489187284582419),(79,75263934310265312133963890),(81,1004402780716883993),(82,105565398097984),(83,837748697675776016),(84,8228090123473602617359),(85,1013409983864447095),(88,1121520014421336178),(89,4612203968122623287322),(90,1126036808322687090),(91,1121525515335147634),(92,72542411883648703992881174),(93,16846266539),(94,9150449851751736344654),(97,105565599694972),(98,66498779238556251163148428),(99,64878904459323),(100,127008693510258),(102,9224214309501433757843),(103,16846184635),(104,8855450541172038950991),(107,1349346186499333165592164891932099837954359306),(109,69820004526785198222139414),(113,8855274888140710969399),(114,43432856993809),(119,864754357756420160),(120,67078330368087),(121,71032915320488666857955383),(122,1491030),(123,74962256118055784667807776),(124,15704858735),(125,1013409982253522998),(127,549489187821838347),(129,1058448728111865971),(135,4612235507614672707613),(137,149740858762784251280161513721583334850587),(143,619038028841328940492120096921),(144,9150422813657874776121),(145,129208119910464),(146,4501537028774778494995),(148,74961998034765641493454996),(149,4888617846137127259714761394430097),(151,851283145722757277),(152,132506654679182),(153,1058470172212813938),(154,10402136086),(155,100066028355662),(157,66498004295140828362399777),(158,67077122220111),(165,7084252352374509142076),(166,123158390112289),(167,131953946189936),(168,2147663886),(169,2147696654),(170,1745010702),(171,531455546046595094),(176,67078129016911),(179,123158188228641),(181,123154966749200),(183,1013432522980081750),(184,563003285641371677),(185,75263601827467538456911931),(186,8275532638966704342385802854268950),(187,119309226336310),(188,66496713050082214595928203),(189,136351656657006),(191,1126029114627023017),(194,12953264273),(195,35738154893344),(198,563003285842821152),(200,128648968003619),(201,136905372598441),(202,8486033759141402107939),(203,131957099716698),(204,94018043199622),(205,873796743799586950),(206,124804368777350),(207,136905372786881),(208,614090803558139176332473483398),(209,873793445264703622),(210,129208120254578),(211,517963990832963639),(213,128105185640590),(214,8670811987840976789619),(215,8265006116423945207841),(216,8486339999518284840982),(217,98967590600846),(219,1324114368224616454),(220,67078330368055),(221,1117016410700005487),(223,747633276029763606),(224,128658296488054),(225,9224430493829963284648),(228,463918595677175822),(229,1080992565644091446),(231,1013432524591038578),(232,68727396483163),(233,68613440120125278458691698),(234,6862846396840845164654),(235,1004401680668549206),(236,552179897323437446788677681266),(237,132506990543021),(238,131956496654414),(240,123702709444694),(241,132506252222609),(242,264948790447315174915938795526),(243,32040223802813787805122570),(246,1080993118353612973),(247,100617462112370),(253,1053944578930204810),(255,1085493966315421810),(257,69517440890861783844388886),(259,842273747042017394),(261,66498742295524109997809816),(262,1085497268072366281),(263,102816485367922),(264,1117021912754765944),(265,8892389092256384262289),(266,531472588476923942),(267,105563586183201),(268,129205166882958),(270,126456320417824),(271,132506923557037),(276,544971293066715168),(286,1008908581581832247),(287,8634085111984821108816),(288,8892335045212833456242),(289,4058752127208774098982),(290,1085491218207809689),(291,8560302682720655237198),(292,72846082666520359931740305),(293,74055377434543204695646322),(296,75264155680183249061281814),(297,616562149869693436996801003545),(298,127005874872384),(299,9224493548622859886706),(301,136905640812658),(302,6752057803121543610394),(303,123155503128600),(304,102816619585650),(305,100617327632498),(306,8264979065136010756118),(307,105563317993505),(308,56826413423925238221193362),(309,132506654793842),(310,864793387331747862),(311,136351656599662),(313,1058472368484516013),(314,8670987650767372337267),(316,107215269855265),(317,1126034061355532402),(319,128655075237994),(320,6715132805171774930966),(321,105563317551137),(322,123710024327279),(323,531454995955236886),(324,47830903504921),(325,16846250098),(326,58033051563499017048899616),(331,72542412185378336235184186),(332,4612230989720387510304),(340,549472143847866410),(341,9187564043226246914162),(342,5071065437035718897287591499325472),(343,4501523500381562552346),(345,75264524642104469267742834),(346,995358745675096123),(347,1013416029835419671),(349,569498360499439095937769938966),(350,15503646784),(351,129208120270962),(354,137445597929523),(357,837770147146129523),(359,105565599793213),(361,1058448722608185376),(362,453131998171830044135384154136),(364,15705333875),(365,134705409581170),(369,128649974784033),(370,72544219988851293713604640),(371,126451823632416),(372,138005152817266),(373,5050916748228279694518374927654944),(374,544971292731113504),(375,132504104444057),(376,128655813328993),(377,9150269674780889899032),(378,1008906380277301344),(379,4612230989720387518496),(380,105563585888289),(381,68727597850734),(382,8634089659020661194866),(383,10133700634),(384,122605747773465),(388,8892389113699008675954),(390,4564094348880120997023939713728652),(391,7718396007),(392,75264524660127665414217922),(393,1117024656835895407),(394,131956831371382),(397,107213860454534),(399,4462667441652123926058495919726737),(401,8892344075503711551645),(402,53332220182560),(403,67077591982135),(405,1035930730847666349),(406,4095614081911188881423),(407,75263860392668684914942086),(408,53332488683552),(409,116561924391106),(411,9150593933404640444472),(414,64878568759355),(415,8560329705973458714759),(416,131956495761519),(417,53331615760401),(419,8892384613399257833583),(420,58033752548761223439843344),(421,1040455772025675830),(422,128658297061440),(423,9187482970184066965658),(424,1058472920589344882),(425,8855279389539637321760),(426,53328461643798),(427,16711819465),(428,1008912430141734945),(429,8596727738782534082615),(430,100065759412247),(431,15704440942),(432,67078129041487),(433,72846488431799445993488416),(435,2028468768838741860899843715063842),(436,14942407690241203429452),(438,563017031416119388),(439,1823976541990764550),(440,1085494517749325969),(441,123157181997089),(442,4612167953620597448730),(443,50033617772569),(444,1067421839351775292),(445,8228112650814903672896),(446,1824007879146037254),(447,1035951072483262497),(448,68727396507755),(449,123157450194977),(450,63229301448791),(452,544983387358937113),(453,1004405532850913302),(454,302090920856209824533436432410),(456,1121525514328563893),(460,1116976278659776536),(461,7718420535),(462,53332488618016),(463,495439394686681102),(465,122605747953753),(466,67078129041473),(467,43432856961041),(468,15503646769),(469,563017031415988284),(471,531478088451285017),(475,56221765789937918890696758),(476,67404256046093614531141711),(477,136905641074802),(478,292766965087731744),(479,37783101264017565820608544),(481,1121528813870227601),(482,819708464401399840),(483,128655343714396),(484,106114483200153),(486,56826191963904516446953612),(488,63229301317719),(489,9224407989576258773170),(490,1116998268691046464),(491,69822624243666292723646496),(492,14228807826),(493,15436898419),(494,4612203991214515216463),(495,8670843515779898867744),(496,4612122917624860860448),(498,14832787602),(499,819734302857363482),(501,136355885293748),(502,66498926925102680015872140),(504,1121528813870047413),(505,9150643533480191475826),(509,9187564043225643262066),(510,33248670146713332513718286),(511,1035927975759634514),(512,531473140380483606),(513,531473140380385302),(514,531472590289027094),(516,8188248174),(517,1080966172600033338),(519,12482887707),(521,837753101896835104),(522,1117024659453141020),(525,105565599039515),(526,72846082666528056580374688),(527,1116994969887686714),(528,43432387198993),(529,1035951072483368993),(531,752166012648308758),(532,74957644062688305389953049),(536,136904701452441),(537,1117015867454546120),(538,9187564043226247241842),(539,7718420583),(541,131957099806838),(542,7919788142),(544,7718420567),(546,549489738181591066),(547,549489187821797402),(549,8892366596250828980400),(550,1008889883777048600),(552,1116958682245234710),(556,100612898152512),(557,85217989885977),(558,4612208499212188868637),(561,37783396492986990186684471),(562,79168796885014),(563,5050877131731458706739561321324623),(564,15101075601),(565,4243188036150737166358),(566,544999332425162777),(567,20106967000768561979113162544653942816),(568,1035908187906162807),(569,4243165518152600313889),(570,481935743771074586),(571,517963990832963609),(572,463918595744325646),(573,124257364795506),(574,67078330409070),(578,1053968769125048378),(579,544983388365709337),(580,83017490235406),(581,1053967119858139305),(583,75264524615086169098813597),(585,136903694655602),(587,4243215057748434214934),(588,1040454121549586522),(589,463919145969901590),(590,1085491219483205826),(591,4501487489178541875259),(592,67077927714903),(598,1008911882130513953),(599,194620672491619),(600,194621209362531),(601,1085489568873054241),(602,15705358563),(603,1117019159613300846),(604,74962034757126900153139232),(606,127005875314838),(608,128655343665262),(609,131956831281242),(610,1121520016837673154),(611,1013429226861772953),(613,594267438187757212844725821495),(614,463919145969901593),(616,12483215470),(618,9039954061839685836914),(619,1004405533187612826),(620,12483149927),(621,119309226369078),(622,596742413416808828022129549344),(623,71032915311481467670552598),(626,36574175502955781330493519),(627,119303521828929),(634,136354878406766),(635,9187564043225978699970),(636,67078128984143),(637,1080992019110232232),(639,1121520564580032626),(641,1035933477075992609),(642,103908211359776),(644,71032878409036154950516904),(645,31904007502129358264704187385367715872),(646,131948845211741),(647,544751652661722347974299893793),(648,67077592113239),(649,581902246916521448939283939443),(650,136354877882478),(651,102264984453263),(652,1053944578997272718),(653,1080990367291924544),(654,837769596450226208),(656,72544035543921956007567424),(659,851247403742085146),(660,1058470172212723851),(663,8671010148971548123274),(664,648584874647511056),(665,16107036762),(666,136354475212893),(667,9866182799),(671,16107143279),(675,126451287072861),(676,309521886228307428464094838833),(677,128658296397914),(678,3894524734821976926712207979577370),(679,4464643553819619680281),(680,131957099774067),(681,1058473471284674674),(682,837755296960430113),(683,16643940462),(684,1053921484755968033),(685,1116998270905679905),(687,9187519003928619270159),(688,74961924076643762104115225),(692,842273747779838038),(694,1121515067021893743),(696,819740900195745819),(697,1121515617918664857),(698,102816619479154),(701,9150639005689361801330),(702,137455598067826),(703,1121511768487010418),(710,16643973235),(712,6715425585332478730355),(713,15436013683),(714,8338932724650881523826),(715,136355885252788),(717,136354877857907),(724,1035930181091385402),(726,1117015865776078881),(727,37783396511001936975593504),(728,869298643206905946),(729,136905372786914),(730,4464643554371925901368),(731,12483256435),(733,102266863689843),(737,9150449853955188408377),(740,1040433780786274419),(743,1126024162059640946),(745,136351656632435),(750,58639839069354975934070898),(752,846779545558401138),(753,1126007121710071922),(754,563014831990071355),(755,136347294523470),(756,9187564043223227007144),(759,67404514327487710652465177),(760,1125998874433224818),(767,75564800543959236167942259),(769,581899223236755724923204321394),(772,98968060395688),(773,1017936123883069554),(775,9150666030035837517881),(776,131957167767739),(777,4280162589091381600311),(778,136905372786883),(781,436884902009765920),(783,8892384612297599189131),(785,1116994970222592022),(790,75264524556531677361733805),(791,100617461874802),(793,102265050628118),(796,1058473471284396146),(797,98967859069096),(798,134705946517685),(800,136904768397426),(803,544999333566021687),(804,1053922586415644778),(805,1004418178309595250),(806,842273747646120104),(810,47832447057946),(816,1121528813870030962),(817,1099002568859426930),(820,1007731),(829,136904768389235),(839,1085491218207842461),(843,132506923622569),(846,436899195996561422),(859,126454038650904),(863,75564763627946491797192819),(866,8302034753245873905809),(867,100616454987891),(868,50583642390587),(874,75263934305757314929655965),(881,5608247097605243535384),(882,48384350666807),(884,4243165518152532975642),(892,8671010165468115255410),(896,8302034738949739716753),(900,15772401778),(907,129204227285131),(911,98967590625448),(923,1116976278525599832),(924,71031550081317865295757426),(928,100065222246415),(946,9187564044875917033643),(956,8633913996644156047532),(959,136904903041135),(963,864793392700719136),(964,98967925956747),(965,128655343607866),(966,136349106503695),(969,15772180667),(974,1013431425616593053),(988,1085484072456175761),(989,8302025737250526142609),(990,1121499123834839212),(992,105563585986593),(994,98967590600871),(996,8892172917275649982630),(999,4888645093211510583189242364878991),(1003,1121523864255873177),(1006,1121523865665241282),(1009,75263934305749616066535569),(1010,132503232209073),(1012,869298644482064545),(1015,127005674012840),(1019,1008908577555570715),(1023,126456320278555),(1024,72544220011378091702403211),(1025,1126006572424061101),(1029,129205166981262),(1031,12282175623),(1033,136904701403248),(1036,15704998011),(1037,136901748514982),(1038,131957100691567),(1039,16644882551),(1040,50031738748942),(1042,136351656632407),(1043,16644489335),(1044,6510321742),(1045,123158188392481),(1052,4612231017210728341529),(1054,127558852821175),(1056,16174817440),(1061,136904768757913),(1063,1523835),(1064,1116998272919207993),(1065,707150362641645626),(1067,869296994744795292),(1069,127005875372202),(1074,96768634241163),(1076,12214829175),(1077,127005875388566),(1078,1117015865104736310),(1080,136354475204704),(1082,136354877866095),(1084,563016481593065532),(1086,136351925067834),(1089,131954281144384),(1090,1004406083547349131),(1094,129205167063206),(1097,1116998272918937664),(1098,1117015865104982112),(1100,16174817468),(1102,105563586494497),(1104,4501523518525920698394),(1105,1116998271174115361),(1107,14899699826),(1108,103916131229862),(1113,127005875323022),(1115,1053928081825734717),(1116,15503745190),(1119,873798945171775626),(1120,122608499925145),(1121,9224214310602019102867),(1123,131953878499355),(1129,8855274878243026100282),(1140,4612231017210057261081),(1142,517946946456313882),(1144,50031738748950),(1146,1126003273486385203),(1147,130307833036972),(1152,8855473062465757634574),(1156,132506654687401),(1164,309521584070648515997811302488),(1165,1126029114626760843),(1166,616562149832799962598647005329),(1168,9187564032778806075537),(1170,531460493849018393),(1172,765703200480428054),(1173,12684992654),(1176,12282150963),(1177,100616656527502),(1180,1080969475833340048),(1181,9150670557827942711496),(1183,37783433413511580656353362),(1185,8892371075658583056529),(1187,8486367013419199496214),(1190,105563586428961),(1191,1013431976446238880),(1193,132504171765929),(1195,15503646896),(1201,100617461899411),(1202,562985691509047322),(1208,127008761004201),(1211,129205234262170),(1213,563012083009732682),(1214,1121528813870252208),(1215,32437740716054),(1221,35667407252180525440483343),(1227,37783433413511580656353330),(1231,515043509127709532471063355532),(1232,563003285842771994),(1236,355820106837835793),(1237,562985691509030944),(1238,1080992565912526906),(1239,1085494518957400233),(1241,12953321617),(1246,15705358447),(1247,1035907086582145039),(1248,905307647405645840),(1249,100616656593031),(1250,106115422724249),(1251,47832514355238),(1253,12483526683),(1261,562999985160208413),(1262,4612235507614068727858),(1263,123708011675801),(1266,4243215057748501389391),(1269,132504104468625),(1270,4243043903368260165654),(1271,1126029114626105387),(1273,136904701575337),(1278,1121530463808970968),(1285,15436054639),(1286,1085496716571312273),(1288,1013432526269063356),(1292,1013431976244936864),(1293,1121528814205984976),(1294,12214788151),(1297,531455546046693398),(1298,1121528813870391449),(1302,4501442453732627988506),(1306,4464643538426859544626),(1307,4612194984015730270287),(1309,1080990366889271354),(1312,563008783400951837),(1313,8117409665079062012051),(1316,8892344075504718160017),(1318,1080990369439408224),(1323,47833118097433),(1327,47832447057934),(1331,98416492470406),(1332,8375371313497647243346),(1333,127558852821192),(1335,129205167005838),(1336,1121528813870399688),(1341,4612231017210325770269),(1344,56219515242107884131262486),(1345,873795096142897298),(1347,16617195862012337906097615151594356742),(1349,1117015865373171770),(1354,1053965470590263392),(1355,131948845260890),(1364,136905372786904),(1365,68725584314397),(1368,544757697290793403921059741836),(1374,35667370358692378021806087),(1375,15503646743),(1376,837769589873180694),(1377,1818747),(1387,15772401851),(1388,1085496168560591049),(1390,58337533795941580274901050),(1403,132502963167313),(1412,864774697379110967),(1413,1917051),(1415,517963990832963654),(1419,409875398806396960),(1422,1085481872359006368),(1424,6604483882421463040082),(1427,129205167079578),(1430,37783433386475137605541914),(1432,105562780680225),(1434,508963388580814865),(1435,36876480731318336772235290),(1437,136904768463029),(1438,1004401684494221423),(1442,819708464737247286),(1443,128655075172406),(1444,30238314774542),(1456,102266795638811),(1457,1126002723327918234),(1458,131953610055734),(1462,14564352146),(1465,1053944578527314058),(1468,132502292406414),(1474,1080949679992610849),(1479,1117025214511497389),(1481,105563317452833),(1482,1117024664487215239),(1483,1022411130838671439),(1488,15503646870),(1491,102258272632858),(1497,1080969473349779489),(1498,127008760782983),(1505,508960090113040416),(1506,48384350765111),(1509,517964540790104123),(1511,12214788186),(1516,309521584070639497802768932919),(1521,16108011631),(1527,9224245838549129494701),(1528,974903),(1530,864790096045736000),(1533,1085496168627437740),(1538,127008760971398),(1543,1126002722790916238),(1547,132503433453707),(1550,129207784398986),(1555,106115422920864),(1556,10201554968),(1557,126458870489184),(1558,127558852821201),(1562,129204428611723),(1564,11342585991),(1566,75566719221522278862897286),(1570,106664910258342),(1572,1126032413766205613),(1573,15503646771),(1578,58033051536480717282738208),(1579,1085496168560730313),(1591,136904701575369),(1597,12953395360),(1598,131955691233424),(1600,126456320352314),(1606,11812520075),(1612,4612235521361185701980),(1619,7969808679346547925128),(1620,106115020071065),(1622,517963990832963606),(1624,129205166858375),(1625,4501523517975896342554),(1626,9187537022178104402101),(1629,136905372278899),(1635,37783433413509929845137437),(1636,100616723685511),(1642,105565599522880),(1646,1058468520059568296),(1651,1058448727910523015),(1653,563013181447528477),(1661,136905574195431),(1662,4612217505313005887547),(1665,1053967119656853683),(1671,69518547821607545739591696),(1674,85772310077578),(1675,864776896872423488),(1676,123158188490785),(1677,123158187851809),(1680,124806650757288),(1681,9150666051479267631272),(1685,12953542829),(1704,4464630029828476837910),(1711,123708011520145),(1713,15503646898),(1717,127006546411689),(1724,12282306710),(1729,98967590600782),(1731,549472143847800858),(1737,481935743771074619),(1738,10200997911),(1739,517946396499173398),(1745,102264782405655),(1746,12215058455),(1752,549472143847866394),(1756,128657893744736),(1768,106114483200145),(1774,106115422724241),(1780,6973711533059362496566),(1787,127008760971407),(1789,797205857883873312),(1790,136905574064281),(1793,562985691509096480),(1800,1126029113016328365),(1804,4612231018861271253048),(1810,127006613626929),(1815,6862625694617493258272),(1820,127008761110662),(1822,3288653839),(1824,977344347165614135),(1826,62871559003796005113151628),(1827,85767141990461),(1828,14564352155),(1830,47832514355250),(1831,1121528813870096557),(1833,136349106495504),(1836,16108044399),(1840,837748700830187535),(1842,1049461873043996824),(1864,1007675),(1866,1116992773615968284),(1867,12214550551),(1870,15571148995),(1872,136905372786777),(1873,132503433461929),(1875,74959156740739995114332192),(1893,49482385825851),(1905,1116998272918601785),(1908,15436529783),(1910,7674638256168789745799),(1919,1121528813870252141),(1923,14228807835),(1926,1085495066498539680),(1928,864793391291850816),(1933,126456051982451),(1934,15704481907),(1943,136351656673399),(1945,132504104411281),(1951,1116994974384054330),(1958,873798944970449034),(1974,409875398806208537),(1975,725148263845945392),(1978,78619443724310),(1982,16643973210),(1991,102259816136726),(1997,12483264539),(1999,4243142982560129671193),(2001,1117021362663121002),(2008,1085496168560328873),(2009,1085496168560468137),(2010,10201784459),(2021,1040455771018895529),(2022,72544183117864100659150907),(2026,4612231017210728382493),(2028,4612231017210325721117),(2030,837755300987248698),(2031,83572548124705),(2033,8892384600202501554342),(2034,85770228736025),(2047,85771571175457),(2048,1053965470992777249),(2050,123158187950113),(2051,123158188458017),(2054,105563586265121),(2059,72846488431801645016768544),(2060,128655746261056),(2061,15704383578),(2062,72846414748453779461824657),(2063,126456723005504),(2065,15435948122),(2066,8634085085595334041626),(2067,1121528813870252205),(2068,873801143523885190),(2072,131947905630289),(2073,105562780581921),(2075,132506654941329),(2077,50583642456123),(2081,684613669854126137),(2084,9150404801464227528795),(2089,9187564044875917402320),(2092,1008911882129981473),(2094,1022419930287661190),(2098,842259452384034894),(2106,128653062004760),(2113,136355146301551),(2114,15704490095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c03782f300a1 0x19fa179c3011852 0xfd401b809f2076 0x1124028802d0b56) (w 0xe8c03781590952 0xc043448407003e 0x1a221d8c2f308fe 0xe8c1d8869b0bca)) (q (w 0x28dc34a43b38602 0xacc34983f58956 0x12a430281a50066 0x101c00f806f02b2) (w 0x54342869b0d12 0x11fc180802d05e6 0x8b413343f78746 0x17c403d880317de))) (q (q (w 0xce420283cb0afe 0x27c6d283f70d22 0x541d883b30cfe 0xc04341868505e6) (w 0xb41d1806f00a2 0xb6302840708fe 0x1cdc6d281b90501 0x7140df406f8cd2)) (q (w 0x6e620d8288813f 0xa0615282610bdd 0x1bbc360871d002d 0xbce14f8ac0802f) (w 0x1e7a180c3af0df5 0xb7c2f043a38936 0x15a40eb41d383a6 0x1e5c04382fb03af)))) (q (q (q (w 0x14142ee42fb81ea 0x1cc415282fb039e 0x21c3a6807d0006 0x407a1d8c0f50f2a) (w 0x1a7a1d9c85104aa 0x1bec38683f799d6 0xa941d9440d8102 0x104c1688a808767)) (q (w 0x2920dcc1b9030e 0xecc0dc879307be 0x11fc1d887370aae 0x1034069807d005a) (w 0x1f42052c47f0762 0x1c0a1d9c781099a 0x180a1efc6f70936 0x73c00184d10a0a))) (q (q (w 0x69403e8947054a 0x262c207440d805a 0x1034140828902a2 0xb41ef807d128e) (w 0x207c1d980d3034a 0x1814052857d034a 0x296016847f0762 0xa7c06a82d30371)) (q (w 0xd4c11c888c8373 0xe240da81b91502 0x10a439b829f1b2e 0x11fc1d880a501aa) (w 0xb4c26841b9805a 0xe5c24342818b56 0xa240a882d3081e 0x6941d980d50502))))) (q (q (q (q (w 0xb41d880a50372 0x21043ef40a588fe 0x156c03e806f050a 0x1440ac847f005a) (w 0xa060b287448373 0xa046a880ed11d1 0x6e4028807d0506 0x1446a8828281db)) (q (w 0xa060768da50372 0xa04420831308d9 0x6e4076803700de 0x1be0288159005a) (w 0x3b65c982bb128d 0x69403e81b981a6 0x11fc052805100de 0xb40764281805a))) (q (q (w 0x1aaa076cda500a2 0x213c7ef815b1bba 0xd02051c0ed0146 0x28c14fc4091082) (w 0x69440f828101da 0x11fc052815900de 0xbf45cb820680df 0x1e3c03e82fb0056)) (q (w 0x1e5404387850ede 0x1e02015c60501ea 0x1e9c3ec87e707ba 0x155c6a8901a8147) (w 0x1bc01580d30146 0x38941de40a588fe 0x15ec0ec40ed85a2 0x18142be80ed0e52)))) (q (q (q (w 0x1c2c001870b0fce 0x156c19382fd0e86 0x2c2c1d980a50376 0xb423f806f0056) (w 0x357c17087ee81db 0xa066e88183060e 0x1f482484210ce6 0x1e041d980d301da)) (q (w 0x11fc037802b0f4e 0x15844a340ed805a 0x380c3c542bb854a 0x3e4842901903b2) (w 0xbf40018b0b01e2 0x1e2c08482ac85f7 0x421480c8e0314ae 0xaec17d80810812))) (q (q (w 0x1674302857d1616 0xbf4016802b01da 0xab6037847f014a 0xab420481652031) (w 0xac076859d1616 0xac069847f00de 0x25a156c47f00de 0xaee04086fb0ae2)) (q (w 0x6d4111806702a1 0x10241a082390712 0x16740528b0b0576 0x3694037802b01da) (w 0xbee23f82ad00fa 0xab417d8159053d 0xac05280ed0b3a 0xae23f806f1616)))))) (q (q (q (q (q (w 0x1a24037c02d0dc5 0x1a04345844d0056 0x137c34840a58056 0xa7e34480ed8936) (w 0x2794148824d005d 0x1a1c34c859d005a 0xe62017c02b0d36 0x69434885430056)) (q (w 0x32c6d280dd005e 0x2946148685053e 0xac343802d0d12 0x2961968150805f) (w 0xb46d280ed08fd 0x1a24017807d0d0e 0xbe01586850056 0x792023c047161d))) (q (q (w 0x27424d88f10962 0xdac2a08abd00da 0x16740b0868481db 0x41d434986870d32) (w 0x358a015c02f0056 0x3d423f8003065e 0x164c015874d010e 0x11fa017c43d0b46)) (q (w 0xbc015809502de 0x79630280b482df 0x2d43f7429f8056 0xab604a80b58c0a) (w 0xac23f82510439 0x9460b780d3005e 0xa7c2f8845b09ad 0xac04a816f0c0a)))) (q (q (q (w 0x946017825104c2 0x2b407382011991 0x2b65d089571ac6 0x1bf443483e10519) (w 0x73a100c5ab0df6 0x94410082fb8102 0x8060b7802f0b56 0x1e6c3cc800102e9)) (q (w 0x9947cd84390da2 0x25c20080a10086 0x2860a88403003a 0x424050826109ad) (w 0x181414f85f1012e 0x5d60158095005a 0x157c68781810081 0x544207806700d6))) (q (q (w 0x17c4001802d012e 0xac04a860503ca 0x11ec18e81d88083 0x5d40e780030082) (w 0x34c100802b012a 0x16f2020c02f02de 0x4241a783e31cca 0xb4050857f0512)) (q (w 0x5d6015825b01a6 0x123424a8a4316d9 0x73c26882530afe 0x5bc017802b02ea) (w 0x2c2404c41758402 0xc9418086d10f36 0x7417a83af0662 0x25c0a880430806))))) (q (q (q (q (w 0x5bc06982010082 0xb7c47a401d805a 0x2c240b886ab1c9a 0x1ccc3cc86fb0f52) (w 0x74585806303e2 0x5bc069802d0142 0x5d430285f10402 0xac01780950082)) (q (w 0x10610084d0803b 0x2ac410281350591 0x1ec2468495084a 0x740e7804104a6) (w 0x181404a81750be2 0x5bc069802f0056 0xbe2358718803b 0x1065d08a671ac5))) (q (q (w 0x10465683a30ee1 0x34c016847f0006 0x2b42f84041810e 0xac04a860503ca) (w 0x121410f8a3a8087 0x1e7c10f8a9680c7 0x17c40318f6d0a96 0xac04a860503ca)) (q (w 0x26f2021c0870086 0xd04155806380a6 0x74020804280f7 0x1bec4f687188083) (w 0x10e06984770e66 0x2660df81b502ad 0x9340bb829b1445 0x10041e5827b0b7e)))) (q (q (q (w 0x96c2fc802d0c0a 0x10c069826d0056 0xb400e80870082 0x17c403d847e8143) (w 0x10402180950142 0xac0168605010e 0x230c0734041803a 0x1ef46b140438c0a)) (q (w 0x3ed4148407b8056 0x1ec1ed89bd183a 0xa4203dc02b0f7a 0x119c0218749065e) (w 0xac23f800300f6 0x15a021c041003a 0x134c034893919ce 0x18f465a8cfb0a26))) (q (q (w 0xd1c72c405784ea 0x15c26d40698efe 0x15e03482850ada 0xb402b84770931) (w 0x11fc02180f50082 0x9d202bc02b003a 0x11fc034805707b6 0x10400e802b0086)) (q (w 0x2c9c72483908087 0x83c2bf84ff096a 0x4fc783857e80af 0x13141c38b3d1676) (w 0x185421a84e9092a 0xacc50d90530556 0xd0400f8095034a 0x15c02985f080f7))))))) (q (q (q (q (q (q (w 0x73c1a0807b137a 0x104021809508fe 0x7600e802b0c0a 0x1063d882d107ad) (w 0xa0c028802d08ed 0x12342874043803a 0x95c13d85bf04e2 0x10041e5857f0c96)) (q (w 0x96c01b8da50b56 0xb430287ef016a 0x401c015809500a2 0x1094105899e80af) (w 0x28602e84a90856 0x2842468c6f0f39 0x99c13c801f00ae 0x740ac9007113a))) (q (q (w 0x10e0158043012a 0x393c1fd83e907d9 0x6e2056c05d1242 0x10c00e8051005a) (w 0x10842348664803b 0x3d40168cad0ee2 0x7403e847f1b4a 0x2d6520869e8087)) (q (w 0x21a413f80810dee 0x39e07a8bcf0b56 0x4d6249864b1421 0xdf4391864301d9) (w 0xcec47880970716 0x1382076c1910806 0x181425582c5084e 0x1e8c1c9897a82af)))) (q (q (q (w 0x3b43d487a102a2 0xaac0ee82bb02ae 0xcd41e581350fde 0x32407384030802) (w 0x369407a802d034a 0x10c00a801d00fa 0x6c2073c02b08fe 0x3b619c82030716)) (q (w 0x7741bb868f0d4d 0x4d42f880ed0ee2 0x181437283ff0796 0xf7c0158043002a) (w 0x39c0168da501ea 0x39e23f801d00fa 0x39c0ac83590039 0x56c14086aa81db))) (q (q (w 0x5be073801d1fbe 0x13a43208f0d0be1 0x1aca0b8c0950c0a 0x56c7f2808b146e) (w 0x28dc337408b83ba 0x22c6e8866d0cea 0x55c09a87ef02c6 0x100c20083350796)) (q (w 0x6940b7817103ba 0x3542d58159005a 0x1f407a80e7006e 0x3b40218015003a) (w 0x78c687408b8056 0xc1c27d82e1026e 0xb424986410856 0xdc06a85ab02b2))))) (q (q (q (q (w 0xac021801501ea 0x7403e808b02c6 0x1ac209ac0e701da 0x7746878dd10936) (w 0x58c09a85f1163a 0x7c00a808b02b6 0x16ac06a804301da 0x3d40738159006e)) (q (w 0xb4302801d00fa 0x1bc345401d8056 0x7412f801d0d12 0x19fc197886a8087) (w 0x32c6d2800305aa 0x1a6c341802b195a 0x1a1c4f286911852 0x10c344802d0d0a))) (q (q (w 0x114c543406f803a 0x5142398447161e 0x32b403780d901ba 0x19e4346802d079e) (w 0x30a434d86890d0e 0x2082037c01d0d0a 0x16ac146867d0abe 0x1a6c34486870056)) (q (w 0x22e00e806f0086 0x28dc2838eff0d29 0x2af400086450962 0xb4045809d00da) (w 0x7c34386790056 0x15042648c290d36 0x1bc0d2869306d6 0x7402186890d0a)))) (q (q (q (w 0xaac1fa80328003 0x56413380570142 0x18140d286930002 0x1a1434d8689003e) (w 0x740378015039e 0x742000c02b0086 0x434885a70a86 0x1a1434d86890d0e)) (q (w 0x5c434a4001803a 0x19dc0ab8183146e 0x1a4c19a8a41178a 0x1a4403781a50dca) (w 0x19f46d285ab0936 0x1a6c342800100fa 0x7434380430d12 0x1d02000c02d0056))) (q (q (w 0x54416981090152 0x102200ac1f5012e 0x18aa00ec1c50d8e 0x3d2015c1b706de) (w 0x1fdc3cc402d8942 0x32c0fb89288087 0x2a2c052871480af 0x5407a406d81be)) (q (w 0x1be2e48d22802b 0x65a045c5490c35 0x46c066409d962e 0x40042a08d1a8143) (w 0x13a41e187d68153 0x22fc4a9863a819b 0x2a2c71740d58002 0x2d1451640d98e32)))))) (q (q (q (q (q (w 0xc640cc852281bb 0x39e30280090026 0xce423c8af7099d 0x4d6117832a81db) (w 0x2c9a00ec6690039 0x30740bf864d1236 0x7402541378c0a 0x2c5c395401d8cd2)) (q (w 0x1bea0a2c7a90e1a 0x5120abc70507ba 0x1bea0adc70d05a6 0xb20b7c08107ee) (w 0x35200ec669003a 0x1eea0b8c23b0a52 0x8ec81b8a0d0f3a 0x1e7425441758002))) (q (q (w 0x7c000842f18de 0x6461e8805082ff 0x7407a81d7010d 0x71426e8ba08363) (w 0x1e0c14287e10002 0x6c40ad847f003a 0x12ac590828e82b7 0x17e433481c5180a)) (q (w 0xf3c23f8003003a 0x3a9c38541b78362 0x17e4334893f0373 0xe9c33941d1879e) (w 0x5d4040893f01be 0x19a418e84ab03a2 0x6c41e785f908fe 0x75e00e81b702b6)))) (q (q (q (w 0x115c1b481a70d3d 0x12bc32188a108aa 0x6e40e889cb0976 0x37c31141a78cd2) (w 0x5d44d486588373 0x6e45ec870f0e26 0x9d40d3808101be 0x13240d8847f03ae)) (q (w 0x740db815b0a02 0x56e23f8001144a 0x138c27485e70179 0x7423f815b048e) (w 0x5405c40bd836e 0x74142870701be 0x5fa00ac1b108fe 0x183c04282e502fa))) (q (q (w 0x1d8c39f8707002a 0xa1400081b7017a 0x38e200ac47f003a 0xa7432340858006) (w 0x161c2718085168e 0x406472c9083068e 0x5416c8069210a 0x22fa00ac01d08fe)) (q (w 0xef4113852901ce 0x32042dd82d119ba 0x282c1ed8001026e 0x26f43028053203e) (w 0x2e600e801517c6 0x23b405ec0810d3d 0x2f209bc2d11fb2 0x37f42c28aab0c26))))) (q (q (q (q (w 0x320408c813710ea 0x282c80f80b904ea 0xf3c00a83db137a 0x6c400e847f0002) (w 0x1e9c1268996802b 0x2141f88d630956 0x12643d485f90cd2 0x14cc3b885430f3e)) (q (w 0x1c6205cc47f003a 0x1e9a0adcd9705a6 0x3a5c0ad829d144a 0x150c3cf80b90df6) (w 0x1ccc299901b0ee2 0x7423f8001002a 0x5d433a40158362 0x1d143b687e102d2))) (q (q (w 0xc3205cc285201a 0x145c024845f08c2 0x8ec4598fff0276 0x255c0fb888504e2) (w 0x258c45f88a91ac6 0x181402986971a42 0x21418e81c50002 0x1c5c2dd88008277)) (q (w 0x7745d9814f01a2 0xa140e282550276 0x11fc0018015003a 0x34416c808481a3) (w 0x5c433540d188fe 0x5c4819413b8eb6 0x14c09d85430e92 0x26f480f8be302d2)))) (q (q (q (w 0x7430280d107b6 0x5d432c40d1802a 0x144c2ae413b8aaa 0x14c42b3414f803e) (w 0x4ec0a7823b0ce6 0x19a418e84ab01e6 0x34401b801d0bf2 0x451281b1079e)) (q (w 0x3ce00a816908fe 0x53e45184630aa9 0x5d433985310c25 0x28940a781690276) (w 0xdc00e80b90002 0x11fc0d8801501a2 0x4ec00780e68277 0x39e06880f304ea))) (q (q (w 0x742fc866914d1 0x32ca079c1b1079e 0x1c3c20d82af13de 0x1d0c2c380f304ea) (w 0xdc0d8866901ce 0x289400e80b901a2 0x11fc3028001002a 0x132c005852e8173)) (q (w 0x1cfc5c2817f0626 0x2e43b180231766 0xdc0ac81b1050a 0x11fc00e801501a2) (w 0xd1c2c3835a8017 0x421480c8e592106 0x17e423f800b00d2 0x540688037003a)))))))) (q (q (q (q (q (q (q (w 0x320408c80b28017 0x26f4505901f04ea 0xdc00e800b07b6 0x1e7a005c01501a2) (w 0x406c3b8854302ea 0x1d443e08b310a66 0x7423f80150016 0x36008800c8017)) (q (w 0x5600081891081 0x19943398fd90cb1 0x37f420a815d0cea 0xc2c4ef823704ee) (w 0x2c00a80010312 0x8e695800a803b 0x1c0a003c0071809 0x6ca034c7070a76))) (q (q (w 0x18cc0338ca90792 0x5140b780df14be 0x62403e80f518f6 0x2e623f800b0002) (w 0x2c0008ca90039 0xee200ec0b908fe 0x31ec0ee801d1182 0x11fc0008189002a)) (q (w 0x76005807d01ea 0x91458e83b91b05 0x62400f807d01ea 0xee205cc00b0002) (w 0x1f407a8c7b0046 0x7461380b903ba 0x11fc00580010312 0x7140f7828e8017)))) (q (q (q (w 0x6434f401d8016 0x1bfc35e86fd0dde 0x21c04b80df1d2e 0xbfc5d040199396) (w 0x2e6005826a8047 0x662068c23d0ddd 0x270c60b8ea301c2 0x68a073c0011af2)) (q (w 0x36438d40898112 0x3ce14c87a881b3 0x9ca09dc29d0131 0x146c204414f845a) (w 0x32a41e485f082b7 0x5be00580010c0a 0x5c600581c50ae9 0x2c0d481d30c15))) (q (q (w 0x2845b6849282eb 0x28600586050afe 0x182c10782dd07a5 0x1ce20bfc00b0c0a) (w 0x271400041a3a0ba 0x34841168c44834f 0x71445c80b91a46 0x6a64b287288173)) (q (w 0x2e3c11d8c3501a9 0x6c62e684f881ab 0x203c00587170111 0x21940d940898002) (w 0x6de03887891266 0xc920dcc51106fd 0x26ac73041d187f2 0x89c06581dd02a2))))) (q (q (q (q (w 0x1fbc3bc84bd01ce 0xaf423f800b034a 0x4640d441d7803a 0x21c2ce8f7d10fa) (w 0x165c13d824d0812 0x4e409f80c107ca 0x1240278c8d0412 0x75c28c853700ea)) (q (w 0x73c0be884f0186 0x2c30281a50002 0xaf40e2847f0006 0x8bc3f74049803a) (w 0x7c1a080f91fc6 0x714005847f034a 0x126024804f803a 0x2e605c82330915))) (q (q (w 0x694042801d0092 0x1142024c00b08fe 0x106c04c85c3053a 0x21c06f8825012e) (w 0x26623f800b05f6 0x13bc3ee40498092 0x117c230831d0666 0x12421784a90066)) (q (w 0x73c0be801f0c0a 0xce23f80010016 0x39c029862f0385 0xe7c39280cb06ca) (w 0xce40358b35074e 0x181438a87210cb2 0x1342024c0870016 0x4e601980c1843a)))) (q (q (q (w 0x2fc0948dfb0ab9 0x282c073805319ba 0x4e41a0901f1902 0x40e7817d003e) (w 0x2c302847f0066 0x213c10e81c081cf 0x98c0db819a8253 0xd8438a413983de)) (q (w 0x240209fc9bd109e 0x5240da879f01da 0x89c149840f0232 0xb444d580cb04ba) (w 0x213c043878708ca 0x4e2076c033043a 0x4e623f80030016 0x8744de813f01da))) (q (q (w 0x39c09440ed8066 0x119204cc0990066 0x22414880490196 0x87c0f6831d05b6) (w 0x181405885f10066 0x11fc6fe800b012a 0x13ea024c0990002 0x3b4292832103b6)) (q (w 0x12d41e3859506da 0x17c4019884f0092 0x112404a86050162 0x5f400f842f0952) (w 0x1614425800b039e 0x11fc04c80011bfa 0x12403183408093 0x405885f10066)))))) (q (q (q (q (q (w 0x2c04c80950c0a 0x8b4722403388fe 0x3e6c0b9865900ba 0x3e3c033806b0836) (w 0x17c44278151012e 0x1e7422480950162 0x10bc25486050bc6 0x40be801f0132)) (q (w 0xbec04380df039e 0xce23f800b0066 0x16ac055808110ad 0x40c4807d010e) (w 0xedc74b404988fe 0x5144e586330caa 0xcc03e80870092 0x12463d816e8093))) (q (q (w 0xcc23f80010312 0x2c00a83408093 0xcc024801588fe 0xe9c1a4878c8067) (w 0x88c0ee808d044e 0x2540de81311d3a 0x303c0ba85f10356 0x54404b80670212)) (q (w 0x5c407a82fb01be 0x5f4019801f0c0a 0x2c23f8001039e 0x764156857a8093) (w 0x98418e905d09ae 0x11fc0d2800308f6 0x7e47a640038016 0x984103831d096a)))) (q (q (q (w 0x176005800108f6 0x12401981cf0126 0x17c2046c00b08fe 0x181409a844b046a) (w 0x26623f801f0016 0x3d404682d31615 0x11fc0e7805d05f6 0x12602480330016)) (q (w 0x31ec0d38d2b023d 0x11fc00081890c0a 0x1260198049011b 0x420a001c00300b9) (w 0x17e40d2807b0276 0xc17d80df06f6 0x78400a8033039e 0x176005847f0092))) (q (q (w 0x4cc055c17f0131 0x73c001805d137a 0x2c0248341002a 0x2e2019c03308fe) (w 0x11fc042800b034a 0x312c6d8401d803a 0x30c32c811905a2 0x5a4427801d1662)) (q (w 0x212a00ec033057a 0x21400e8dfd09aa 0x7623f800b0002 0x1c62024c32700a1) (w 0xc9c17d405d9f9a 0x213c01980510016 0x13d400ec01d08fe 0x7c295893a810b))))) (q (q (q (q (w 0x2c302857d098e 0x2e6000847f085a 0x5a433584e50ce5 0xcc02885211766) (w 0x117c2cb866281cf 0x26a076c47f0016 0x26e07684a907d6 0x140a076c367128d)) (q (w 0x22414781b50486 0x7b418e84ab05b6 0x144005860500a6 0x181404a85f10066) (w 0x138c6fe800b0162 0x226000847f1096 0x76c0ff852506d9 0x2c430280950be2))) (q (q (w 0x10bc25484490016 0x16140198159003e 0x47e23f80011bfa 0x19d432c89c119f9) (w 0x2ecc1a681690cda 0x47c27d83210272 0x16544258033012a 0x744278089096a)) (q (w 0x2c042800108fe 0x774279879c8113 0x73c42580890e92 0x21421784a90016) (w 0x56423f801f0002 0x1b2432c40898066 0x2cc4290836502d2 0x1424029814f1c22)))) (q (q (q (w 0x181404a85f100a2 0x10bc25484490162 0x56400f8001010a 0x11fc044800b0066) (w 0xb440764053803a 0x12fc0ed805d052e 0x16141d5836d0a4a 0x14c25a83c70cc6)) (q (w 0x2c404a85f1032a 0x14417d80df0892 0x18142f1879d068a 0x4042842f0952) (w 0x73c0198159003e 0x740448ee90016 0x40ca00ec47f109e 0x178c00e81dd1242))) (q (q (w 0x12a42f8845f0112 0x21421780950162 0x56400f80010c0a 0x2c23f81cf0066) (w 0x5a406a866a803b 0x150c027901f137a 0x15f400e83410066 0x13e005860508fe)) (q (w 0xd0400f81a52039 0x26f2029c47f0016 0x13c819805301aa 0xd0401986050afa) (w 0x13e23f800b003a 0x212c59e821f0efd 0x402780950162 0x11fc005801d0682))))))) (q (q (q (q (q (q (w 0x86c2e78a82809f 0x3f8c18f809109a6 0x1eec11d805f0aba 0x1e742ac80538952) (w 0x18140d28ad92032 0xcc0ac801f0002 0x11fc0058341039e 0x161470c405d8a82)) (q (w 0x157422584e30cc6 0x19ac042c4a90476 0x282c0b4829d0172 0x150c02e901f137a) (w 0x17e40198159003e 0x13c2f182fb0682 0x7400581bb0c0a 0x1e74029405d88fe))) (q (q (w 0x430281a515b2 0xd040198159003e 0x212029c47f0016 0x40cc02989bd0172) (w 0x6ec02e87831dc6 0x73c0198159003e 0x11fc00e83410bf2 0x1814005804f0bc6)) (q (w 0xacc0318b3c809f 0x13c21780950162 0x4302801d0682 0x7623f801f0016) (w 0xbec2d580c90811 0x2c0e7801d0006 0x13e019805108fe 0x1c40d1405381ce)))) (q (q (q (w 0x53c2f88a6f1872 0x4cc255809900a6 0x5fc302857d0006 0x74005847f039e) (w 0x12d404d4053809e 0x56400f817f00a6 0x2c23f81cf0066 0x17c2029c04f003a)) (q (w 0x430282410256 0xcc0ac847f0016 0x12a43ce8039194e 0x7c00080b90426) (w 0x11fc2be803302b2 0x26a02ec00b0c0a 0x11fc00f800b0c16 0x40ca031c03302b2))) (q (q (w 0x12d402981dd00ba 0x73c019804f00c6 0x13e00e800b08fe 0x18142f8824b1bf9) (w 0x73c00e80a1012a 0x11fc000804f0016 0xc17d85ab06be 0x740e7803300a2)) (q (w 0x1e2027c00b08fe 0x156407c823b025e 0x56400f8001034a 0x11fc00583410066) (w 0x15f403180ab0a82 0x2c1a080030c0a 0x4d459e405388fe 0x14c04a80a100f6))))) (q (q (q (q (w 0x11fc00583410006 0x8ec77690648007 0x7c00080f903a6 0x2c1a0803302b2) (w 0x69402e405388fe 0x2c1a0806300a6 0x117c316405388fe 0x2842548b3d0482)) (q (w 0x40cc029842f012a 0xd041bd80030e92 0x7c000801d009e 0x11fc0e7803302b2) (w 0x5426840018016 0x403e80370b56 0x2001c03300a2 0x1112000c003011a))) (q (q (w 0x61a001c39d071e 0x2de43c6400b859e 0x714410801580ce 0x174c3d385ad0e52) (w 0x7633484090b32 0x2de200fc11910f9 0xd0c32c815300ce 0xce38d8f3f038a)) (q (w 0x16ba027c0010e11 0x3cbc1688895089e 0x364a029c8930e16 0x1ac5bc866d02d6) (w 0x714027815300ce 0x7400f803300a6 0x14200ec4d117e2 0x12b42d6801f81e2)))) (q (q (q (w 0x1bea00ec01d0067 0x26ac16882290752 0x1c6439987a70f52 0x122200ec01d200a) (w 0x174c0e28ba1002a 0x1f9a00ac59907aa 0x14e3a1870b0166 0x1766ca876d0105)) (q (w 0x5620f8015018d 0x129c224840708e5 0x14425983c1094a 0x400e801502b2) (w 0xdac0878e94802b 0x9ac7978fa30102 0x20645f8887d034a 0x102400e8015034a))) (q (q (w 0x7400a81a51032 0x18e334847c802b 0x1a2203cd0431c05 0x1d443e081650106) (w 0x3df203dc0010e66 0x69440c83a5002a 0x5439987a700c6 0x14d41c64015803a)) (q (w 0x36200ec5f50f6a 0x35a031cabf11e2 0x113c1c685b5022e 0x1bbc2e1872b0b0e) (w 0x1c6c38e86c10e52 0x11ba042c5f90bea 0xe34227870d049e 0x22608c85f90bea)))))) (q (q (q (q (q (w 0x2243db80b30df9 0x113c1c640898232 0x2242a68734811b 0x18c0428119003a) (w 0x255a00ec0150bea 0xe540aa40638476 0x18c01b80df088e 0x12cc82c83cf0232)) (q (w 0x542fa801d00a2 0x368c04f401d8002 0x29ec35040638242 0x1ca439580630106) (w 0x18e00081c51172 0x18c042cabf11e1 0x21a031c01d04aa 0x1c4c041867f08da))) (q (q (w 0x3f7466340898002 0x1cac2c380890d42 0x17d438787290dde 0x226031801d002a) (w 0x1c32029c11900a5 0x24608c829d026e 0x23b451182d100b9 0x2440058081049e)) (q (w 0x402981190bf2 0x1a0404186a28017 0x1bc43a2854f1fb2 0x224029800b0e5a) (w 0x7400a85f900c6 0x2f2c389400b8002 0x8ec252841d0892 0x56402884b30782)))) (q (q (q (w 0x2e000801d0016 0x7602780850f15 0x1bbc38d806d010d 0x14e00a800b003a) (w 0x17d437e808d0e19 0x18e06f808680bb 0x174036c119174d 0x2c00e80530232)) (q (w 0x69425c4053802a 0x542a0801d00a6 0x2bc082401d8016 0xd4401c83f307b2) (w 0x2bc07440398652 0x10cc0838101006a 0x13b42f88027017e 0xa2c62480390aa6))) (q (q (w 0x5648039001057e 0x28641994027842e 0xc8c1e08c570ebe 0x85c1358027034a) (w 0x2c00e81590966 0x2e00080150a82 0x2e8416580570335 0x7143a8880f1ac6)) (q (w 0x1e9c38c87a900f2 0x7407986fa803b 0x401200ec7a70e32 0x74027402780f6) (w 0x2c399901b004e 0xf44043400b802a 0x1bdc14c8782802b 0x21439787150f02))))) (q (q (q (q (w 0x1bf200ec00b0e2a 0xde480b403587c2 0x1dc201cc58705a2 0xbe200ec01d0016) (w 0x2e4c3a48d1b0106 0x7400580538002 0x20a41df87828017 0x1dc392401d8efa)) (q (w 0x174c02ec71500af 0x1bdc059878280f3 0x22629e83a480f7 0x15a048c5330811) (w 0x2c38a87290b32 0x1f8202bc0850cd2 0x1e408c87070166 0x1dc005866900ae))) (q (q (w 0x1ec33480570ba6 0x2c02b80790232 0x11f43d340578cd2 0x19a400580570a66) (w 0x1d4476583d680af 0x15c005803080f3 0x14f41e8407b8002 0x15c0288d1b200a)) (q (w 0xcec587409580f6 0x12bc321836906de 0xf4030812501fe 0x1ca4395858707ba) (w 0xf3c38e86c10e2a 0x2660c8805680c3 0x1bc25585e70acd 0x2c1e780990a7a)))) (q (q (q (w 0x15c2c680510cd2 0x1c04344406f80f6 0x1d443e080999662 0x25402b816500de) (w 0x179c309406f8002 0x163403084090a7a 0x14cc1cd406180a2 0x1ec037803700c2)) (q (w 0x15c334800b0992 0x1964380867e80af 0x1be03686f080c3 0x1ee387873304aa) (w 0x1ec028845907a1 0x15c005873f0e66 0xdc2318744812b 0x1d0c03d8051012a))) (q (q (w 0x15e02b87330e1e 0x2c463802301ed 0x23c40e8808680f7 0x2563c087b5075a) (w 0x21f404a859d010d 0x44c1ce40959efa 0xeb429e80231786 0x21438e86c10e36)) (q (w 0x26c20780228137 0x24402788188047 0x36a011c0950046 0x170c03b809b80c6) (w 0xcf402b87290dde 0x1ec01180950a7a 0x1bda04fc00b00ae 0x8c04f840f174e))))))))) (q (q (q (q (q (q (q (q (w 0x27e005805700f6 0x1bec14e809b0749 0x8c04f85330f4e 0x1ec02b800b012a) (w 0x1ee042887c8047 0x1c541eb82d10f05 0x69426040958e92 0x8c005834100f6)) (q (w 0x3df4204407b80ae 0x2064005834100f6 0x5ec02b8023034a 0x8c1a081a51032) (w 0x13a011c00b00ae 0x214392407b80ae 0x1bc01182bc8137 0x8e01187330e1e))) (q (q (w 0x85c389806120b1 0x8c0b2816900ae 0x1c042ad40618002 0x16744388e530ed2) (w 0x5a40b6821700a2 0x4018406f8002 0x15405f81788063 0x88c5b988b30f12)) (q (w 0x11241fe81c500ce 0x4004812836b093e 0x14468d90071056 0x1a4a04fc5d90232) (w 0x22e40b285590e02 0x30a050c001038a 0x22a41e640ab8702 0x1e2402a805b1f6a)))) (q (q (q (w 0x88c5b988b31742 0x98c14a4055838a 0x1cc0aa819d0196 0x1540338df700e2) (w 0x5640e280a10156 0x3964018816d013e 0x18408c804f00de 0x2c0118057042e)) (q (w 0x1d4404c90048063 0x59402b82170062 0x1ec2018c0010046 0x69468d84ad00ee) (w 0x8c41380570016 0x396441384c080ab 0x5b401880550016 0x14e400f40318046))) (q (q (w 0x1d0c39f807b0e7a 0x2c011803119aa 0x1e0c1d386748017 0x8e0008606803f) (w 0xc638281cb0709 0x156334800b096d 0x282c168887910e9 0x15461585471902)) (q (w 0x20c34840578016 0x102202dc0010d62 0x186005859b1416 0x292202dc75b00b5) (w 0x19a4030406f8002 0x154005887480c3 0x1540058c8080e3 0xbdc15286b680e7))))) (q (q (q (q (w 0xe62e3803880ef 0x1140fe877503cd 0x140a98d87137e 0x171c4d580390782) (w 0x15403982d10a02 0xa84005805700c2 0x1d22002c0710546 0x49c041805b0a86)) (q (w 0xbda01cc00101d6 0x1cc03b8039000a 0x15c005805500e2 0x26f402a400580c2) (w 0x152002c00b000a 0x16005800517c6 0x166c0028f110811 0x2c80f40458016))) (q (q (w 0x2b0a002c005008a 0x2c27a40458002 0x2c38489bc80ab 0x160008055000a) (w 0x208202bd01f0811 0x16a001c72f0006 0x57c5f180530a86 0xcc002406182ca)) (q (w 0x140b6800b1856 0x72421f84048067 0x2c28a40718672 0x2c019884f00c2) (w 0x407c02a4005800a 0xd0a002c00b000a 0x1edc3c186751f36 0x1562d180868067)))) (q (q (q (w 0x1f12030c84f0812 0x1be402c89f30a5a 0xafc14586390612 0x16630a84e9016e) (w 0x4039c2e90c0d 0x16456c8cfb14e2 0x1cc6164077800a 0x18403b84e913fa)) (q (w 0x8fc2738001000a 0x18402c80770742 0x19042f44059800a 0x184274902706e2) (w 0x16f2039c059000a 0x16403987b90776 0x14274861500c2 0x1bdc5b080e480b3))) (q (q (w 0xeb404d40618cae 0x1cc04a877c80e7 0x1043db4073a062 0x1caa020c71b0eaa) (w 0x1ee38c8077831a 0xd5204ac0850f45 0x25403c8119157e 0x106020807300f6)) (q (w 0x222039c8d30e29 0x1640204079979e 0x1a741c789a08083 0x7408c83ad0fc2) (w 0x22200ed03100e6 0x1e0c0c6884f10d2 0x7600e818d0fc2 0x743b880790f45)))))) (q (q (q (q (q (w 0x760208059109e 0x1c6c3cc806d0df9 0x1e7a00ec041003a 0x740604041886e) (w 0x1660398076803b 0x102200ac0150081 0x16438c40418b52 0x1ce288808680b3)) (q (w 0x119203bc4db1551 0x1f4137407988d2 0xe9c4d980a680f7 0x25c4e5840f0306) (w 0x1c32044c08701be 0x1c1404cc69f1482 0x22437d86f70102 0x1f403d8089834a))) (q (q (w 0x7340c7802a80f7 0x196438987e28057 0x103c0c183a700f2 0x21c06f86550c66) (w 0x276a03cc00100f6 0x1bec386845d0ac6 0x102407d869f00f7 0x1e4427807d0dde)) (q (w 0x21a03cc07d0112 0x1d02044c84f064e 0x23c410867d030a 0x1bf437d86f70dde) (w 0x1e603c807d0112 0xa1a047c2f11529 0x93c6cb81110056 0x109c111402b8b4a)))) (q (q (q (w 0x454015409b80ce 0x6e52f801b0caa 0xae3b9853d0f61 0xf1204fc40b0e29) (w 0x286240807d10da 0x28412780df0035 0x1e426485f9010e 0x1c9448c872a8037)) (q (w 0x6c39487191516 0x272053c48100f2 0x1e404380a10e12 0x26b204ec001014e) (w 0x1e4053809d0e12 0xf3c06e409d8002 0x21c03e86fb16c2 0x6c545802e8143))) (q (q (w 0x17d404380a101be 0x1ea200dc48100f2 0xbe3d386891072 0x1f437d80350e19) (w 0xc1201ac0870902 0x18cc32a81190b62 0x1c2411c8fb101be 0xd4000809d0036)) (q (w 0xbcc00b401b810e 0x34406f82ef0cfe 0x6c39487190dde 0x274240807d010e) (w 0x6e17789ca802f 0xd634f8fd90e19 0x2760cb806d1359 0x1f45b2806d0a65))))) (q (q (q (q (w 0x28603c809f00f2 0xbbc3db8fd90d59 0x1e643da854f0d16 0x1e42fc807d0dfa) (w 0xd2053c0a1002e 0x1f438586fb01f6 0x60c1854035814e 0x37c11c897f1396)) (q (w 0x21c01a80a70142 0x19fc1778632806b 0x1f437780df08da 0x1ca439580870b0e) (w 0x1fa01ac0a1006a 0x2d1a03fc0010e12 0x69480d878b00da 0x1f400b803500fe))) (q (q (w 0x67c050401780f2 0x12401b4017802e 0x16ac0634035802e 0x8ac1c1800c80db) (w 0x5641858231046e 0x1f40368036801b 0x3400b406d80a2 0xdc720805080f3)) (q (w 0x1ba42418cac80ff 0xad425140a180a2 0x1440ac853300fe 0x5c03c806d00fa) (w 0x32a456e406d8002 0x57433f86a118f6 0x110203fc15902c6 0x5c028806d013e)))) (q (q (q (w 0x29e293830280db 0x5e00b81591081 0xb8c3d7406d80da 0x23e2eb808e8157) (w 0x396403e88190069 0x5c03c806d034a 0xd678d80c6802f 0x2074036c07d0125)) (q (w 0xd203cc08f002e 0x1e4384801700fa 0x46426180358002 0x2e9c034408f802e) (w 0x5c01a808f00fa 0x1a600b806c806b 0x29a036ca4d00d9 0x1c22047c22103be))) (q (q (w 0x1a426181190142 0x14406f801700f2 0x403e8035006e 0xd6748801700da) (w 0x6e03e801b06b9 0x2264495861f03f5 0x8e40a880670442 0xd408c801b002e)) (q (w 0x1f45b0401b974e 0x3694177801880d3 0x6c034809700fa 0x26c0a84019806a) (w 0x32ec2d888988037 0x4644e582ef005e 0x400c8709006a 0xbe0348019974e))))))) (q (q (q (q (q (q (w 0x3ccc32b83430ded 0x25c03e8da500fa 0x660178019006a 0x2e9c37e402f8086) (w 0x34017801900fa 0x1f400b8040801b 0x3400b8c81001a 0x1bba006c0011586)) (q (w 0x194a00cc07d00c6 0xc1c0c186a7074e 0x8940ef82a9059a 0x6c1438237036a) (w 0x19c04b810b049e 0x125c043401b82a2 0x1c8438a87190032 0x37c00d4019802e))) (q (q (w 0x1f478d800d010e 0x1c3200dc019002e 0x6c38186f70362 0x5c03e8f1b0032) (w 0x6e47890228033 0x664278019009d 0x5c03e8ee90629 0x6600c81591082)) (q (w 0x1962017c0010491 0x11400c403580fe 0x1f477484c10033 0x10600c8017103a) (w 0x10e00682b7012d 0x3982022c18313d5 0x18e28e815108ca 0x51c3ff8071081d)))) (q (q (q (w 0x23c01a406980a2 0x2d2403380358472 0x1140318fdf00d2 0x60c0418bf11b2a) (w 0x6440c80170102 0x4020800d00fa 0x104017800c802f 0x1f41f38086808b)) (q (w 0x11602280171396 0x2d24033802f0069 0x114028803701be 0x3403e80191032) (w 0x6600b89cb0082 0x5640c5804300c1 0x1f400b89cb0032 0x4643a8400d801a))) (q (q (w 0x663898ba7002f 0x197c017c2370441 0x24009819900d6 0x2d243a48067001e) (w 0x5c00c805101be 0x1f400687130dea 0x665b28408801b 0x129201ac0010945)) (q (w 0x445340418002 0x116000894e8087 0x1b12030c00115ad 0x436a40638002) (w 0x1ae000808280d3 0x1f8a036c0011239 0x420e40718002 0x1f6000848e80f3))))) (q (q (q (q (w 0x682000c0010965 0x3c18d407f833a 0x348400340838012 0x23e0068004800f) (w 0x15a049c00d02b5 0x3e7a02bcbf1001a 0x213c02640978536 0x1441e890048137)) (q (w 0x29e0c080708143 0x15540b480710cb1 0xea057c1590e26 0x2bc387403b97e2) (w 0x320400e40af801a 0xa059c00d0e1e 0x1ccc20d8745089e 0x282a001c00d0e6a))) (q (q (w 0xc026902313ba 0x108c42780b3049e 0x15a001c04f001a 0x1ac3424057909e) (w 0x16e02d85430d4e 0xe481189db0d4a 0x282c07a80970d6e 0x15c0448c81049e)) (q (w 0x13c001803b04fa 0x2e006800b0007 0x1c3a01cc00d20b1 0x3482c800d003a) (w 0x37c75080a48077 0x3438d871520b2 0x147a02bc00b0006 0x20e18e83190106)))) (q (q (q (w 0x26c02cc0590e35 0x142c04580e2812f 0xac29f88830a1a 0x213c00680970a66) (w 0x1694048405980b2 0x3444180ee8117 0x2840b6802a8123 0x164028800d0122)) (q (w 0xec02b80f48057 0x26c01dc02b04fa 0x1cbc20d808c80af 0x3439a87450e66) (w 0x15cc1e1803280b3 0x1694492869b1552 0x93c001802b0c2a 0x213c02b80590076))) (q (q (w 0x3a5c05240338016 0x1e643b88aa9080e 0x113c175408d84fa 0xcc4ee808c8123) (w 0xac427805700b2 0xec127800b0006 0x20ac06690068067 0xac00680330c2a)) (q (w 0x1022015c00b0006 0x1694427800d1106 0x1694427805c8067 0x1344ee853e8077) (w 0x213c01d824f0116 0xc4401540338066 0x2c01984e90c2a 0x1e62001c04f0006)))))) (q (q (q (q (q (w 0x12005c7b713ba 0xae0068039015e 0xc04e80030981 0x2064024827d143a) (w 0xce0018e590006 0xe61e0823b00f1 0xee00189bd0111 0x406a024c06b1299)) (q (w 0x40646dc878b0122 0xcc001800d210a 0x2a404780890076 0x1360448003001a) (w 0x10202bc2d90b65 0x127411390531ede 0x15c155843517f6 0x13484290190f16))) (q (q (w 0x224047881309d2 0xc01985450076 0x113c1df4003801a 0x1c1c37e870d0df6) (w 0xc00686f10dde 0x10bc4f981b28067 0x2dcc7da81eb0162 0xee0e28ba11166)) (q (w 0x3439d85a10125 0x10601985b70246 0x104026c00d0039 0x2f8c04285328083) (w 0x13c0198041013e 0x1cd462a87448067 0x3400e873f0e5e 0x5200ec0331cb2)))) (q (q (q (w 0x2f8c039401597c6 0xe043e94033909e 0x1c8402787cb05ce 0x5600a80330f9a) (w 0xb3a00cc0030031 0xce00e800d014e 0x27c29e80850ee1 0x54427801909a2)) (q (w 0x10404a87248083 0x6642780150032 0x20434f86ef00f6 0x262020c003003a) (w 0x69438286fb0102 0x7400186f70082 0xcc1eb4041802a 0x23c0208015057a))) (q (q (w 0x6602a80188067 0x1d41748dfd1f69 0x2e8401d80291bee 0x8c00c804f0066) (w 0x23c00a8041038a 0x25400a4019803a 0x6439280030e0e 0xc7418b834a8033)) (q (w 0x5600180150032 0x54028800d0371 0x1b200ccbe3109e 0x10bc6fe806307de) (w 0x6400ec071113a 0x540478159001a 0xd5c02283328033 0x99c034842f18fa))))) (q (q (q (q (w 0x564006882b129a 0x340a014c015011e 0x3840cd80071002 0x203c60283730466) (w 0x7144ab8ba11ac6 0x3480380290032 0x740018015006e 0x23c0ac800d0052)) (q (w 0x14940414007802a 0x112423a8c990ebe 0xd42c2876d0ea2 0x5c2178dfd109e) (w 0x340a68279000a 0x1d8c389801502b2 0x99a003c0070e92 0x1c00690070072))) (q (q (w 0x136439d401582b2 0x21a00bc00d203e 0x13c81185471796 0x1344de8c811856) (w 0x33ac0434017802e 0x16c0278a0b2046 0x1c00b80c1137a 0x34c00d401781d6)) (q (w 0x21c2688c810d6e 0x348200bc21d002e 0xaf43784019807e 0xb6200dc003001a) (w 0xfc40e285bb0032 0x13a40018077107a 0x6600b808f000e 0x8d40bb83f10bd1)))) (q (q (q (w 0x1c001822f1552 0x2d1c3b2885a803b 0x744be8c2d057e 0x13a4001801b009a) (w 0x5c0478019000e 0x64c33085e88037 0x1c21a849d0556 0x5c00d8019011e)) (q (w 0x661879000802f 0x150c00680ef00a1 0x341bf800700a6 0x2c07089308037) (w 0xac4278c35035e 0x1c00680010476 0x640b68003006e 0xe4407837f0036))) (q (q (w 0xc01b8159002a 0x1c00680170002 0x2fc02f81428017 0x19ec27b85731676) (w 0x401c68c84311552 0x13a400b8159001a 0xc4404780070016 0x23c27485b305b2)) (q (w 0x2005c0070016 0xdfa000c007001a 0x250c2f44015827a 0x401c00a8661015a) (w 0x2c10b807d1a36 0x56402880370002 0x34047884f002e 0x752000c0070006)))))))) (q (q (q (q (q (q (w 0x4c004854308e2 0x43ad8749001e 0xc30a80048007 0x600680070002) (w 0x9640004003854e 0x1e16b8000800b 0x2004c2dd0001 0x7d4000400b8bbe)) (q (w 0x3e08e8000801b 0x2009c2c10001 0xb1c00040158236 0x661618000802f) (w 0x200dc2b90001 0x7cc000401d83d2 0xae15880008053 0x214a019c2df0001))) (q (q (w 0x10c00040038006 0xee0308000806b 0x2020c2690001 0x202c0004043983a) (w 0x1363268000808b 0x2027d0650001 0x17fc0004055a0ba 0x16e4bb800080b3)) (q (w 0x202ecb270001 0x200c000405f9bd2 0x18e40d800080c3 0x2034c7c90001) (w 0x1fa4000406d8d7e 0x1ce308800080e3 0x203accb10001 0x2d8c00040778422)))) (q (q (q (w 0x1ee814800080f3 0x203ec52f0001 0x8640004081819e 0x2160d680008107) (w 0x10a000c1030001 0x152021c00b1236 0x11a02acd1500ea 0x43405e40478822)) (q (w 0x5440a98a5f1d2e 0x4c011407581ea 0x8401280448027 0x3f411982668043) (w 0x2409680331a42 0x124133402582b2 0x1d1201cc1590072 0x1cbc39986a306ea))) (q (q (w 0x12c01a40458e7a 0x12601d89bd1616 0x12e72c85d306bd 0x21e01980090f89) (w 0x42044c29d037d 0x35ac03c806d00c2 0x434399408b8092 0xd401d804a811b)) (q (w 0x8e403883048097 0x1247d9808f9082 0x21e2048c00d0096 0x8a43a287351a2e) (w 0x1a7c7ea86fc8127 0x3ec204ac70b0e1a 0x8a40a54097846a 0x26e0ab86f68133))))) (q (q (q (q (w 0x264051409d8e1a 0x2407a8099813a 0x1c7c0488017059a 0x124025800d012e) (w 0x2340224017803a 0x2d437d40458d46 0x236382870d0dee 0x1f1c3d480470f6d)) (q (w 0x1cba023cf1d0dd6 0x27e39e873307ba 0x11c04f829d066d 0x127403280c48143) (w 0x7c04f8363076a 0x1e744288da500de 0x26a00fc0f500d6 0x3d400f80470142))) (q (q (w 0x271c71e807480cb 0x23414e80a105da 0x138c0518065008a 0x6c10680f514d6) (w 0x25c38f80170176 0xa400e804b0092 0x5e048800d05b2 0x22200dc4eb067d)) (q (w 0x11c04f809d01be 0x5041c388f6808f 0xa4023879d003e 0x6c138802b0122) (w 0x1ec07a80a3038e 0xb6404b871f000a 0x5c00e80490096 0x5847234005801a)))) (q (q (q (w 0x1140468229116e 0x24407a80a3000a 0x160068f1d0ba6 0x14c0b383dd004d) (w 0x14442080390156 0x34002801782b2 0x24c04a40058096 0xfc29687cf1a32)) (q (w 0xb3430487e5010a 0x17402d80790116 0x242400580770106 0x6e00280490096) (w 0x2fd200fc0711081 0x2406f82251eea 0x26402f8033010e 0x64166801f01ea))) (q (q (w 0x14024804b1212 0x2424047401f8036 0x1600280490096 0x272013c09f0e89) (w 0x3d40518027146a 0x174c00f824d000a 0x12c00d80170036 0x19540184005806a)) (q (w 0x4c002401781ea 0x6e32a809c8027 0x2c00a800f1879 0x1840038d20803f) (w 0x54007807e800f 0x6c07a40278092 0x6e01d80050212 0x35ac0398007060d)))))) (q (q (q (w 0x1e00581590092 0x8449c802500b1 0x10c541807d00aa 0x12400a800f003e) (w 0x1f0200fc0070016 0x228c25585c7007a 0x1c00f8073201a 0x6c0288013000a)) (q (w 0x1245ca8026800f 0x1994033802e803f 0x37c0ae83d11692 0x105401b80510212) (w 0x396416c8013003e 0x7e00280070036 0xc0278b370c91 0x3c740848015001e))) (w 0x7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,129203958866035),(1,8633783376858712006743),(2,136352462454938),(3,9150666053676143394931),(4,12685058205),(5,2056427),(6,1925291),(8,98967590600851),(9,136352462454955),(10,10537361555),(11,8855491097756665380890),(12,103366039781530),(13,1116999372430532640),(14,1417387),(15,9150666031136087916659),(17,250),(22,100063746351214),(25,12684992669),(26,114),(28,1085491218275106849),(29,235),(32,6936795525814429106322),(36,230),(38,100617327837352),(40,704545),(43,1121528814071767155),(46,15772041370),(49,16711606438),(52,1085468127524110502),(54,9224191785455781560435),(60,137451101569178),(64,2056419),(66,1058445979601313907),(70,128655075541046),(78,1053942376081055798),(122,1491030),(266,531472588476923942),(364,15705333875),(494,4612203991214515216463),(516,8188248174),(522,1117024659453141020),(541,131957099806838),(680,131957099774067),(712,6715425585332478730355),(772,98968060395688),(820,1007731),(992,105563585986593),(1045,123158188392481),(1056,16174817440),(1195,15503646896),(1208,127008761004201),(1239,1085494518957400233),(1345,873795096142897298),(1430,37783433386475137605541914),(1482,1117024664487215239),(1498,127008760782983),(1538,127008760971398),(1676,123158188490785),(1681,9150666051479267631272),(1713,15503646898),(1836,16108044399),(1934,15704481907),(2021,1040455771018895529),(2054,105563586265121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2576592 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x10548068b2d0f81 0x3c7402881090006 0x1c16c801f172a 0xe00d80050092) (w 0x2a0a003c0391055 0x1c68c823b002a 0x56400188410072 0xd400980050036)) (q (w 0x348c7e589568007 0x1e0408022800b 0x160248003000a 0xb644d7804d1ac5) (w 0xc002800d003a 0x1a46b1400f8092 0xc00281c5001e 0xb2001c0350092))) (q (q (w 0x160068e591e3a 0x10ec006c5a50119 0x4304400f9e3a 0x2c02e808500da) (w 0xcc2c884088003 0x85404e40138082 0x3d460281b50b46 0xcc00ac019049a)) (q (w 0x39644b880130022 0x14024800105b2 0x601d800f0cd2 0x20402480090029) (w 0x1400080790016 0x1e400585508013 0x1e40058009001a 0x5a000c0050002)))) (q (q (w 0x600081090076 0x71c11280071769 0x1442d18550800f 0x1400380010076) (w 0x15a000c0350092 0xc00080350076 0x71403140018092 0x602480030002)) (q (w 0xf743b640038e9a 0x1d7c0018751006a 0x87490076 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h15 h79 h87 h92 h95 h103 h107 h109 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1103 82),(R Z2193 u171 171),(R u63 Z3246 63)⟩,⟨Z389,Z1351,Z2435,Z3925⟩,⟨(R Z614 u92 92),Z1646,Z2700,Z4043⟩,⟨Z818,(R u98 Z1943 98),(R Z2962 u123 123),(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R u87 Z1179 87) u95 95) u119 119),Z2241,Z3325⟩,⟨(R u1 Z424 1),Z1407,(R Z2482 u128 128),Z3945⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1730 98),(R Z2750 u119 119),Z4059⟩,⟨(R u82 Z901 82),Z2011,(R u63 Z3029 63),(R Z4128 u109 109)⟩⟩,⟨⟨(R Z191 u66 66),Z1224,(R Z2297 u173 173),Z3756⟩,⟨Z498,Z1493,(R u98 (R u82 Z2577 82) 98),Z3985⟩,⟨Z722,(R (R Z1794 u103 103) u107 107),(R u63 Z2820 63),Z4076⟩,⟨Z952,Z2057,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4146⟩⟩,⟨⟨Z293,Z1274,Z2370,(R Z3906 u103 103)⟩,⟨Z541,Z1538,(R (R Z2646 u119 119) u123 123),Z4009⟩,⟨(R u15 Z781 15),(R u98 Z1841 98),Z2912,Z4095⟩,⟨Z1032,(R u34 Z2135 34),(R (R Z3175 u109 109) u126 126),(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1113 82),Z2224,(R u63 Z3265 63)⟩,⟨Z399,(R Z1367 u155 155),(R Z2459 u176 176),(R Z3930 u109 109)⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),(R Z2722 u181 181),Z4047⟩,⟨Z822,Z1955,Z2971,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z125 65),Z1202,Z2265,Z3493⟩,⟨(R u65 Z441 65),(R Z1469 u157 157),(R Z2487 u128 128),(R Z3950 u107 107)⟩,⟨(R Z694 u142 142),(R u98 Z1736 98),Z2767,Z4063⟩,⟨(R u82 Z907 82),Z2016,(R u63 Z3036 63),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z1228,Z2329,Z3823⟩,⟨(R Z510 u66 66),(R Z1497 u95 95),Z2594,Z3992⟩,⟨(R u15 Z735 15),(R u34 Z1801 34),Z2863,(R Z4080 u103 103)⟩,⟨Z963,(R Z2062 u103 103),(R u63 Z3126 63),(R Z4152 u126 126)⟩⟩,⟨⟨(R u15 Z305 15),Z1285,Z2382,Z3911⟩,⟨(R (R Z564 u79 79) u107 107),(R Z1552 u126 126),Z2678,Z4014⟩,⟨(R u15 Z785 15),Z1860,(R Z2934 u185 185),Z4100⟩,⟨(R u87 Z1051 87),(R u98 Z2154 98),(R Z3201 u190 190),(R u87 Z1051 87)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1120 82),Z2229,(R u63 Z3269 63)⟩,⟨Z403,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2465,Z3934⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1666 1) 34),Z2733,Z4051⟩,⟨(R u18 (R u1 Z836 1) 18),Z1968,Z3007,(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),(R u87 Z1213 87),Z2269,Z3560⟩,⟨(R u65 Z449 65),Z1478,Z2512,Z3955⟩,⟨Z714,(R u98 Z1742 98),Z2795,(R Z4068 u107 107)⟩,⟨(R u82 Z914 82),Z2021,(R Z3092 u188 188),Z4137⟩⟩,⟨⟨(R u65 Z232 65),Z1260,Z2333,Z3895⟩,⟨(R u15 Z518 15),Z1504,(R Z2620 u179 179),(R Z3997 u109 109)⟩,⟨(R (R u15 Z747 15) u143 143),(R u98 Z1827 98),Z2898,(R Z4084 u109 109)⟩,⟨(R u82 Z997 82),Z2077,(R u63 Z3136 63),Z4156⟩⟩,⟨⟨(R u87 Z329 87),(R u82 Z1322 82),(R u63 (R u15 Z2392 15) 63),Z3915⟩,⟨(R Z588 u140 140),(R u63 Z1566 63),Z2682,Z4035⟩,⟨Z793,(R (R Z1900 u103 103) u109 109),Z2945,(R (R Z4104 u103 103) u109 109)⟩,⟨Z1058,(R u98 Z2163 98),(R u63 Z3236 63),Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u87 Z1161 87),Z2233,(R u63 Z3273 63)⟩,⟨(R u1 Z411 1),Z1399,Z2472,Z3938⟩,⟨(R u15 Z634 15),(R u98 (R u65 Z1692 65) 98),Z2744,(R Z4055 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1979 u167 167),(R u63 Z3019 63),(R Z4124 u109 109)⟩⟩,⟨⟨Z185,(R u87 Z1217 87),Z2283,Z3639⟩,⟨Z486,Z1482,Z2539,Z3959⟩,⟨Z718,Z1763,(R u63 Z2808 63),Z4072⟩,⟨(R u87 Z948 87),Z2053,Z3111,Z4141⟩⟩,⟨⟨(R u65 Z239 65),Z1267,Z2341,Z3902⟩,⟨(R u15 Z525 15),Z1528,(R (R Z2641 u119 119) u123 123),Z4005⟩,⟨Z777,(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),Z4091⟩,⟨(R u82 Z1009 82),(R (R Z2112 u107 107) u109 109),(R u63 Z3140 63),Z4160⟩⟩,⟨⟨Z382,(R u82 Z1334 82),(R u63 Z2399 63),Z3920⟩,⟨Z600,(R Z1628 u160 160),Z2693,(R Z4039 u107 107)⟩,⟨Z814,(R u98 Z1932 98),Z2958,(R Z4108 u103 103)⟩,⟨Z1069,Z2180,(R u63 Z3241 63),Z1069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1107 82),(R Z2195 u171 171),(R (R u63 Z3247 63) u191 191)⟩,⟨Z392,Z1357,Z2448,Z3927⟩,⟨(R Z615 u92 92),(R (R Z1653 u92 92) u95 95),Z2703,Z4044⟩,⟨Z819,(R u98 Z1944 98),(R Z2964 u123 123),(R (R Z4113 u103 103) u126 126)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u87 Z1180 87) u95 95) u119 119),Z2242,Z3327⟩,⟨(R u65 Z434 65),Z1412,(R Z2484 u128 128),Z3946⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1731 98),(R Z2752 u119 119),Z4060⟩,⟨(R u82 Z902 82),Z2013,(R u63 Z3030 63),(R Z4129 u109 109)⟩⟩,⟨⟨(R u1 Z205 1),Z1225,(R Z2299 u173 173),Z3773⟩,⟨Z501,(R Z1494 u95 95),(R u98 (R u82 Z2583 82) 98),Z3986⟩,⟨Z723,(R (R Z1798 u103 103) u107 107),(R u63 Z2823 63),Z4077⟩,⟨(R u87 Z960 87),(R Z2059 u103 103),(R (R Z3123 u92 92) u128 128),Z4148⟩⟩,⟨⟨(R Z294 u66 66),Z1277,(R (R Z2378 u109 109) u126 126),(R Z3907 u107 107)⟩,⟨Z546,Z1540,Z2647,Z4010⟩,⟨(R u15 Z782 15),Z1850,Z2916,Z4096⟩,⟨Z1043,(R u98 Z2145 98),(R Z3198 u190 190),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1114 82),Z2226,(R u63 Z3266 63)⟩,⟨Z400,Z1381,(R Z2460 u176 176),Z3931⟩,⟨(R u15 Z621 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2724 u181 181),Z4048⟩,⟨Z823,Z1959,Z2994,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),(R u87 Z1210 87),Z2266,Z3505⟩,⟨(R u65 Z443 65),(R Z1470 u157 157),Z2488,(R Z3951 u109 109)⟩,⟨Z702,(R u98 Z1737 98),Z2782,(R Z4064 u126 126)⟩,⟨(R u82 Z909 82),Z2017,(R u63 Z3037 63),Z4134⟩⟩,⟨⟨(R u65 Z225 65),Z1234,Z2330,Z3854⟩,⟨Z512,(R Z1499 u95 95),(R Z2615 u179 179),(R Z3994 u103 103)⟩,⟨(R u15 Z736 15),(R u34 Z1810 34),Z2871,(R Z4081 u107 107)⟩,⟨Z967,Z2064,(R u63 Z3127 63),Z4153⟩⟩,⟨⟨(R u15 Z309 15),Z1286,(R u63 Z2385 63),Z3912⟩,⟨Z565,(R u63 Z1557 63),Z2679,(R Z4015 u126 126)⟩,⟨(R u15 Z786 15),Z1866,(R Z2935 u185 185),(R Z4101 u126 126)⟩,⟨(R u87 Z1052 87),(R u98 Z2157 98),(R u63 Z3232 63),(R u87 Z1052 87)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1126,Z2230,(R u63 Z3270 63)⟩,⟨Z404,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2466,Z3935⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1668 1) 34),Z2735,Z4052⟩,⟨(R u18 (R u1 Z838 1) 18),Z1971,(R Z3013 u126 126),(R Z4121 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),(R u87 Z1214 87),(R Z2270 u107 107),Z3613⟩,⟨(R u65 Z450 65),Z1479,Z2525,Z3956⟩,⟨Z715,(R u98 (R Z1745 u66 66) 98),(R Z2801 u126 126),(R Z4069 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,(R Z3093 u188 188),Z4138⟩⟩,⟨⟨(R u65 Z233 65),Z1262,Z2335,Z3896⟩,⟨(R u15 Z519 15),Z1510,Z2624,(R Z3998 u109 109)⟩,⟨(R (R u15 Z748 15) u143 143),(R u98 Z1828 98),Z2901,Z4085⟩,⟨(R u82 Z999 82),Z2086,(R u63 Z3137 63),(R Z4157 u126 126)⟩⟩,⟨⟨(R u87 Z332 87),(R u82 Z1323 82),(R u63 Z2394 63),Z3916⟩,⟨(R Z590 u140 140),(R u63 (R u15 Z1569 15) 63),Z2690,Z4036⟩,⟨Z794,(R (R Z1904 u103 103) u109 109),Z2947,(R Z4105 u103 103)⟩,⟨(R u87 Z1063 87),Z2166,(R u63 Z3237 63),(R u87 Z1063 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u87 Z1167 87),Z2235,(R u63 Z3274 63)⟩,⟨(R u1 Z417 1),Z1400,Z2474,(R Z3939 u126 126)⟩,⟨Z650,(R u98 (R u65 Z1694 65) 98),(R Z2747 u119 119),Z4056⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1982 u167 167),(R u63 Z3023 63),(R Z4125 u109 109)⟩⟩,⟨⟨Z186,(R u87 Z1218 87),Z2285,Z3641⟩,⟨Z491,Z1490,(R u34 (R u18 Z2551 18) 34),(R Z3960 u126 126)⟩,⟨Z719,Z1764,(R u63 Z2811 63),Z4073⟩,⟨(R u87 Z949 87),Z2054,(R (R Z3118 u123 123) u128 128),Z4142⟩⟩,⟨⟨Z275,Z1268,Z2343,Z3903⟩,⟨(R u15 Z529 15),Z1529,(R (R Z2642 u119 119) u123 123),Z4006⟩,⟨(R u15 Z778 15),(R u98 Z1838 98),(R (R Z2909 u119 119) u128 128),Z4092⟩,⟨(R u82 Z1012 82),(R (R Z2116 u107 107) u109 109),(R u127 Z3161 127),(R Z4161 u126 126)⟩⟩,⟨⟨Z386,(R Z1337 u92 92),(R u63 (R u15 Z2401 15) 63),Z3921⟩,⟨Z606,(R Z1629 u160 160),Z2696,(R Z4040 u109 109)⟩,⟨Z815,(R u98 Z1936 98),(R Z2959 u123 123),(R Z4109 u103 103)⟩,⟨Z1074,Z2185,(R u63 Z3243 63),Z1074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1108 82),(R Z2196 u171 171),(R u127 Z3255 127)⟩,⟨Z395,(R Z1364 u155 155),(R Z2456 u176 176),(R Z3928 u103 103)⟩,⟨(R Z616 u92 92),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2716,Z4045⟩,⟨Z820,(R u98 Z1948 98),Z2965,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2261,Z3488⟩,⟨(R u65 Z437 65),Z1413,(R Z2485 u128 128),Z3948⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1732 98),Z2753,Z4061⟩,⟨(R u82 Z903 82),Z2014,(R u63 Z3031 63),(R Z4130 u109 109)⟩⟩,⟨⟨(R u1 Z206 1),Z1226,(R Z2300 u173 173),Z3774⟩,⟨Z504,(R Z1495 u95 95),(R u98 (R u82 Z2586 82) 98),Z3987⟩,⟨(R u15 Z725 15),Z1799,Z2859,(R Z4078 u126 126)⟩,⟨(R u87 Z961 87),(R Z2060 u103 103),Z3124,Z4150⟩⟩,⟨⟨(R Z296 u66 66),Z1280,(R (R Z2379 u109 109) u126 126),(R Z3908 u109 109)⟩,⟨(R Z559 u79 79),(R Z1548 u126 126),Z2652,Z4012⟩,⟨(R u15 Z783 15),Z1852,Z2932,Z4098⟩,⟨(R Z1044 u23 23),(R u98 Z2148 98),(R Z3199 u190 190),(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1115 82),Z2227,(R u63 Z3267 63)⟩,⟨Z401,(R (R Z1388 u92 92) u95 95),Z2462,Z3932⟩,⟨(R u15 Z622 15),Z1659,(R Z2726 u181 181),(R Z4049 u126 126)⟩,⟨(R Z825 u79 79),Z1961,Z2995,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),(R u87 Z1211 87),Z2267,Z3521⟩,⟨(R u65 Z446 65),(R Z1471 u157 157),Z2499,Z3952⟩,⟨Z703,(R u98 Z1739 98),Z2783,Z4066⟩,⟨(R u82 Z910 82),Z2019,Z3071,Z4135⟩⟩,⟨⟨(R u65 Z226 65),Z1235,Z2331,Z3866⟩,⟨(R u15 Z513 15),Z1500,(R Z2616 u179 179),(R Z3995 u107 107)⟩,⟨(R u15 Z737 15),(R u34 Z1812 34),Z2875,(R Z4082 u107 107)⟩,⟨(R u18 Z972 18),Z2065,(R u63 Z3128 63),Z4154⟩⟩,⟨⟨(R u15 Z315 15),(R u18 Z1290 18),(R u63 Z2388 63),Z3913⟩,⟨Z571,(R u63 Z1560 63),Z2680,(R Z4016 u126 126)⟩,⟨(R u15 Z787 15),Z1867,(R Z2938 u185 185),(R Z4102 u126 126)⟩,⟨(R u87 Z1053 87),(R u98 Z2158 98),(R u63 Z3233 63),(R u87 Z1053 87)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u87 Z1156 87),Z2231,(R u63 Z3271 63)⟩,⟨Z405,(R (R Z1393 u95 95) u123 123),Z2468,Z3936⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1669 1) 34),Z2736,(R Z4053 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1974,(R Z3016 u126 126),(R Z4122 u107 107)⟩⟩,⟨⟨Z172,(R u87 Z1215 87),(R Z2271 u107 107),Z3632⟩,⟨(R u65 Z452 65),Z1480,Z2537,Z3957⟩,⟨Z716,Z1746,(R Z2804 u126 126),Z4070⟩,⟨Z917,Z2051,(R Z3094 u188 188),Z4139⟩⟩,⟨⟨(R u65 Z237 65),Z1264,Z2337,Z3899⟩,⟨Z522,Z1516,Z2630,Z4000⟩,⟨(R (R u15 Z749 15) u143 143),(R u98 Z1829 98),Z2904,Z4086⟩,⟨(R u82 Z1000 82),Z2088,(R u63 Z3138 63),Z4158⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u82 Z1331 82),(R u63 Z2396 63),(R Z3917 u126 126)⟩,⟨Z595,(R u63 (R u15 Z1572 15) 63),Z2691,Z4037⟩,⟨Z796,(R u34 Z1906 34),Z2948,(R Z4106 u103 103)⟩,⟨(R u87 Z1064 87),Z2173,(R u63 Z3238 63),(R u87 Z1064 87)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R u87 Z1176 87) u95 95),Z2236,Z3317⟩,⟨(R u1 Z421 1),Z1401,Z2476,Z3942⟩,⟨Z652,(R u98 (R u65 Z1695 65) 98),(R Z2748 u119 119),Z4057⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1983 u167 167),(R u63 Z3024 63),(R Z4126 u109 109)⟩⟩,⟨⟨Z187,Z1222,Z2293,Z3703⟩,⟨Z495,Z1491,(R u34 (R u18 Z2557 18) 34),Z3983⟩,⟨Z720,Z1766,(R u63 Z2814 63),Z4074⟩,⟨(R u87 Z950 87),Z2055,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4144⟩⟩,⟨⟨Z287,Z1271,Z2345,Z3904⟩,⟨(R u15 Z530 15),Z1532,(R Z2643 u119 119),Z4007⟩,⟨(R u15 Z779 15),(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),Z4093⟩,⟨(R Z1021 u92 92),Z2117,(R u127 Z3163 127),Z4162⟩⟩,⟨⟨Z387,Z1341,(R u63 (R u15 Z2402 15) 63),Z3923⟩,⟨(R Z612 u92 92),(R Z1630 u160 160),Z2697,Z4041⟩,⟨Z816,(R u98 Z1937 98),(R Z2960 u123 123),(R Z4110 u103 103)⟩,⟨(R u18 Z1077 18),Z2186,(R u63 Z3244 63),(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1109 82),Z2223,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z398,(R Z1366 u155 155),(R Z2458 u176 176),(R Z3929 u107 107)⟩,⟨(R Z617 u92 92),(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2721 u181 181),Z4046⟩,⟨Z821,(R u98 Z1950 98),Z2966,(R Z4115 u107 107)⟩⟩,⟨⟨(R u65 Z118 65),Z1182,Z2262,Z3491⟩,⟨(R u65 Z440 65),Z1447,(R Z2486 u128 128),(R Z3949 u103 103)⟩,⟨Z671,(R u98 Z1735 98),Z2755,Z4062⟩,⟨(R u82 Z906 82),Z2015,(R u63 Z3035 63),(R Z4131 u109 109)⟩⟩,⟨⟨(R u1 Z207 1),Z1227,(R Z2302 u173 173),Z3794⟩,⟨(R Z509 u66 66),(R Z1496 u95 95),(R u98 (R u82 Z2587 82) 98),Z3988⟩,⟨(R u15 Z726 15),(R u34 Z1800 34),Z2862,(R Z4079 u103 103)⟩,⟨(R u87 Z962 87),(R Z2061 u103 103),(R u63 Z3125 63),(R Z4151 u126 126)⟩⟩,⟨⟨Z300,Z1282,(R (R Z2380 u109 109) u126 126),Z3909⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1551 u126 126),Z2670,Z4013⟩,⟨(R u15 Z784 15),Z1854,(R Z2933 u185 185),Z4099⟩,⟨(R Z1046 u23 23),(R u98 Z2151 98),(R Z3200 u190 190),(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1119 82),Z2228,(R u63 Z3268 63)⟩,⟨Z402,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2463,Z3933⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2731,Z4050⟩,⟨(R u18 (R u1 Z833 1) 18),Z1962,Z3001,(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),(R u87 Z1212 87),Z2268,Z3524⟩,⟨(R u65 Z447 65),(R Z1473 u157 157),Z2511,Z3954⟩,⟨Z706,(R u98 Z1740 98),Z2789,(R Z4067 u103 103)⟩,⟨(R u82 Z912 82),Z2020,Z3075,Z4136⟩⟩,⟨⟨(R u65 Z231 65),Z1248,Z2332,Z3868⟩,⟨(R u15 Z517 15),Z1503,(R Z2619 u179 179),(R Z3996 u107 107)⟩,⟨(R (R u15 Z746 15) u143 143),(R u98 Z1826 98),Z2897,(R Z4083 u109 109)⟩,⟨(R u18 Z985 18),Z2076,(R u63 Z3135 63),Z4155⟩⟩,⟨⟨(R u15 Z318 15),(R u82 Z1319 82),(R u63 Z2390 63),Z3914⟩,⟨Z575,(R u63 (R u15 Z1563 15) 63),Z2681,Z4034⟩,⟨Z790,(R (R Z1899 u103 103) u109 109),Z2943,(R (R Z4103 u103 103) u107 107)⟩,⟨Z1057,(R u98 Z2160 98),(R u63 Z3234 63),Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u87 Z1158 87),Z2232,(R u63 Z3272 63)⟩,⟨Z406,Z1395,Z2470,Z3937⟩,⟨(R u15 Z633 15),(R u98 (R u65 Z1689 65) 98),Z2743,(R Z4054 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1977,(R Z3017 u126 126),(R (R Z4123 u107 107) u126 126)⟩⟩,⟨⟨Z184,(R u87 Z1216 87),Z2281,Z3633⟩,⟨Z459,Z1481,Z2538,Z3958⟩,⟨Z717,Z1751,(R Z2805 u126 126),Z4071⟩,⟨(R Z940 u23 23),Z2052,(R Z3096 u188 188),(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z238 65),Z1265,Z2339,Z3901⟩,⟨(R u15 Z524 15),Z1527,Z2636,Z4004⟩,⟨(R (R u15 Z750 15) u143 143),(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),Z4090⟩,⟨(R u82 Z1008 82),Z2089,(R u63 Z3139 63),Z4159⟩⟩,⟨⟨Z353,(R u82 Z1332 82),(R u63 (R u15 Z2398 15) 63),Z3918⟩,⟨Z598,Z1606,Z2692,(R Z4038 u103 103)⟩,⟨Z797,(R u34 Z1916 34),Z2956,(R Z4107 u103 103)⟩,⟨(R u87 Z1065 87),Z2174,(R u63 Z3240 63),(R u87 Z1065 87)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R u87 Z1177 87) u95 95) u119 119),Z2240,Z3318⟩,⟨(R u1 Z423 1),Z1404,Z2479,Z3944⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),Z4058⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u167 167),(R u63 Z3025 63),(R Z4127 u109 109)⟩⟩,⟨⟨(R Z190 u66 66),Z1223,Z2294,Z3706⟩,⟨Z497,Z1492,(R u34 (R u18 Z2560 18) 34),Z3984⟩,⟨Z721,Z1782,(R u63 Z2817 63),Z4075⟩,⟨Z951,Z2056,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4145⟩⟩,⟨⟨Z288,Z1273,Z2368,Z3905⟩,⟨(R u15 Z531 15),Z1534,(R (R Z2645 u119 119) u123 123),Z4008⟩,⟨(R u15 Z780 15),(R u98 Z1840 98),(R Z2911 u128 128),Z4094⟩,⟨Z1023,(R u34 Z2119 34),(R u127 Z3165 127),Z4163⟩⟩,⟨⟨Z388,Z1344,(R (R (R (R Z2430 u79 79) u103 103) u107 107) u109 109),Z3924⟩,⟨Z613,(R Z1631 u160 160),Z2699,Z4042⟩,⟨Z817,(R u98 Z1942 98),(R Z2961 u123 123),(R Z4111 u103 103)⟩,⟨(R u18 Z1083 18),(R Z2191 u171 171),(R u63 Z3245 63),(R u18 Z1083 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
