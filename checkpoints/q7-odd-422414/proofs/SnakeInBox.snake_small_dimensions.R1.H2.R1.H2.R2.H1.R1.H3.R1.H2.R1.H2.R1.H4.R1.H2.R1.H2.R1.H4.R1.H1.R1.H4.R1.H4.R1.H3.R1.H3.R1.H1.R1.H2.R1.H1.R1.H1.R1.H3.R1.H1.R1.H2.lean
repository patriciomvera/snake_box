import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2573632 : Store4 := (node (node (node (node (node (lf 548871) (lf 15637815465) (lf 15906480269) (lf 136905641107641)) (node (lf 25840603766799) (lf 106114751733905) (lf 118761685926038) (lf 3293509)) (node (lf 118209782161559) (lf 66524816023593) (lf 128108608413863) (lf 15435874334)) (node (lf 18144022470673) (lf 106115557171377) (lf 1080992568866095278) (lf 15704342595))) (node (node (lf 11208302727) (lf 1417261) (lf 62127843385361) (lf 4722929499901061333084)) (node (lf 927837190414786694) (lf 12282388627) (lf 119311441666201) (lf 105562780467216)) (node (lf 88520954929301) (lf 136902151184553) (lf 136904835670185) (lf 14362632278)) (node (lf 10805780625) (lf 1745101) (lf 4501537042520552914994) (lf 131955757547606))) (node (node (lf 110512261177481) (lf 279249568330498062) (lf 63227757748243) (lf 1007679)) (node (lf 10134659219) (lf 16443220149) (lf 14094516378) (lf 10201096216)) (node (lf 17044376608787) (lf 35738221912093) (lf 15772442795) (lf 117659421818926)) (node (lf 1417385) (lf 1035945575865450695) (lf 68727597867093) (lf 138554169589866))) (node (node (lf 10403045515) (lf 62126769446957) (lf 16443416725) (lf 3326211)) (node (lf 954862087519248530) (lf 101167352135846) (lf 128658297348258) (lf 117658213859356)) (node (lf 3394471143134332141580) (lf 139101174472877) (lf 132507057627309) (lf 133053121708086)) (node (lf 127005875364007) (lf 58829174300683) (lf 8121147447) (lf 127005875364007)))) (node (node (node (lf 1204359) (lf 8560118009301034123400) (lf 423382350740144142) (lf 136905573990584)) (node (lf 43433863536651) (lf 8855301943827497320616) (lf 48934106603545) (lf 3318163)) (node (lf 963853893275631750) (lf 101717107974297) (lf 1044962122311188646) (lf 16643981342)) (node (lf 35736342749201) (lf 869298094524989600) (lf 16175145169) (lf 16912449603))) (node (node (lf 13355835527) (lf 12684992683) (lf 114912858284177) (lf 139104664527037)) (node (lf 2951695242168969035784) (lf 8929043885775664726162) (lf 136903762026649) (lf 128652524994576)) (node (lf 119307280507017) (lf 9150418326558640242840) (lf 1117024664621220008) (lf 15704809578)) (node (lf 1335331) (lf 56630151028807) (lf 133605898215603) (lf 15435874405))) (node (node (lf 900812294652502150) (lf 11879702699) (lf 16309199059) (lf 576527830432333886)) (node (lf 10403111059) (lf 65424767508519) (lf 6376054815) (lf 126454038577176)) (node (lf 10537361547) (lf 12953559221) (lf 68727060930667) (lf 131953073193006)) (node (lf 1368103) (lf 14027399367) (lf 139104664576213) (lf 136355683172466))) (node (node (lf 13624369291) (lf 62126769446929) (lf 65426780905495) (lf 3260709)) (node (lf 30238650343447) (lf 100617260679318) (lf 893029) (lf 133051376877596)) (node (lf 720662262378037388) (lf 4362592311) (lf 1080994218401956012) (lf 113262583201856)) (node (lf 8486285992611741450374) (lf 13758980235) (lf 7986798679) (lf 8486285992611741450374)))) (node (node (node (lf 1335443) (lf 10994736873683535806474) (lf 14027448523) (lf 8389615723)) (node (lf 96216999387275) (lf 63225610002451) (lf 66526426767385) (lf 3187075)) (node (lf 1253401) (lf 136902151184567) (lf 62129454243881) (lf 12214255651)) (node (lf 35736342700049) (lf 106115221553312) (lf 132507057660081) (lf 128656685744206))) (node (node (lf 7305658333200028598407) (lf 11879686285) (lf 14027432081) (lf 16980476092)) (node (lf 7674638256168252850316) (lf 4094107701) (lf 136903761928345) (lf 138548129792016)) (node (lf 119309428007049) (lf 12684976283) (lf 549498535348551722) (lf 16241680498)) (node (lf 1368227) (lf 98531217821732469624815622) (lf 1099011914909499570) (lf 128658296356966))) (node (node (lf 1812062219) (lf 792729753094504590) (lf 133605092909203) (lf 8658034801)) (node (lf 14161240211) (lf 4353710855362368126998) (lf 14497218720) (lf 136349643374616)) (node (lf 1269899) (lf 12685058205) (lf 139104396091627) (lf 105565330604086)) (node (lf 88858040197222780681601030) (lf 14564335817) (lf 139104664330421) (lf 88858040197222780681601030))) (node (node (lf 42333143965709) (lf 106114751783081) (lf 4353854988144777674774) (lf 3326247)) (node (lf 47830836371475) (lf 35737953558553) (lf 531481937547378758) (lf 1335326)) (node (lf 2287540397372235497486) (lf 4228309023) (lf 1974479) (lf 128655746220096)) (node (lf 3825541159) (lf 1053955576194228362) (lf 2039929) (lf 3825541159)))) (node (node (node (lf 2617368583) (lf 11745452171) (lf 1712209) (lf 70926889492573)) (node (lf 113811198713999) (lf 100617462112403) (lf 14564384969) (lf 9663922192)) (node (lf 3246771085906328846344) (lf 106115288703129) (lf 136904835915977) (lf 1335363)) (node (lf 106113677893777) (lf 811075) (lf 67627817787443) (lf 138552290541646))) (node (node (lf 110510650499207) (lf 8707709976289488486540) (lf 16174948497) (lf 1056863)) (node (lf 3422740499) (lf 16443154611) (lf 14094516378) (lf 10939990040)) (node (lf 7969822186296669536392) (lf 12617859226) (lf 15906726091) (lf 100067235512366)) (node (lf 10773348927599370633250) (lf 118210990497927) (lf 66528306159701) (lf 138553901154406))) (node (node (lf 5033517067) (lf 35737416622121) (lf 14564368595) (lf 3187075)) (node (lf 46731190542357) (lf 101717107957911) (lf 14497218720) (lf 95667980976156)) (node (lf 51131384602653) (lf 16980091037) (lf 139104127639725) (lf 12214640694)) (node (lf 100616656707719) (lf 15638012041) (lf 1135043461982617780) (lf 100616656707719))) (node (node (lf 918820095555379338) (lf 132504104607919) (lf 119311441649815) (lf 3309875)) (node (lf 100615582834835) (lf 35737953542169) (lf 15638257891) (lf 548894)) (node (lf 3468267126628559273998) (lf 4722659250934311747616) (lf 1925295) (lf 138551351017536)) (node (lf 11342766217) (lf 15906480331) (lf 4722911483303528431672) (lf 11342766217))))) (node (node (node (node (lf 548883) (lf 12416524425) (lf 1062963875027697804) (lf 136904835801273)) (node (lf 43432789811215) (lf 132504104607913) (lf 118761685827734) (lf 3342661)) (node (lf 118209782145171) (lf 66524816023577) (lf 15504007367) (lf 15704342558)) (node (lf 35736342749213) (lf 106115557171361) (lf 1974385) (lf 16107044931))) (node (node (lf 13355786375) (lf 4094009387) (lf 14027448525) (lf 4722929499901061333052)) (node (lf 1187857) (lf 16308953267) (lf 136903762043033) (lf 113259361976336)) (node (lf 101715094462613) (lf 136902151184537) (lf 1117024664621465768) (lf 1335397)) (node (lf 12953329817) (lf 14228750536) (lf 4501537041969656250418) (lf 133055269191766))) (node (node (lf 110512261243017) (lf 279249568330465294) (lf 12470512450370236071954) (lf 974943)) (node (lf 10403094675) (lf 16443154581) (lf 68725718556701) (lf 113259898847256)) (node (lf 17044376608779) (lf 68723839311901) (lf 15772246187) (lf 11677769774)) (node (lf 1482921) (lf 963883583378350214) (lf 139104933028083) (lf 133057014022256))) (node (node (lf 11476787339) (lf 62125695672337) (lf 1098997070630109332) (lf 3350935)) (node (lf 1237015) (lf 101167352135830) (lf 133056343859362) (lf 126454307012636)) (node (lf 103914654638235) (lf 139101174472861) (lf 139104127393965) (lf 136351656640566)) (node (lf 127005875298439) (lf 13893214411) (lf 7986896999) (lf 127005875298439)))) (node (node (node (lf 1335431) (lf 1400875) (lf 423382350740111374) (lf 136904768684216)) (node (lf 25840603750407) (lf 8855234388183685070992) (lf 48934106505241) (lf 3309929)) (node (lf 963870386017198226) (lf 136901614297269) (lf 1908841) (lf 16912449566)) (node (lf 18143888220177) (lf 106115490054320) (lf 16175145137) (lf 117661569302606))) (node (node (lf 11208417415) (lf 11611234445) (lf 16174948559) (lf 16980541676)) (node (lf 97317584773263) (lf 1482805) (lf 16711885001) (lf 131951059927056)) (node (lf 119309428007063) (lf 9150449853405299277976) (lf 1925227) (lf 16107044899)) (node (lf 319523) (lf 56630687948871) (lf 134156727894226) (lf 16107044965))) (node (node (lf 900812294652559497) (lf 11879702695) (lf 14295916691) (lf 8658067577)) (node (lf 12013723795) (lf 30239992635415) (lf 6375989279) (lf 128653061865496)) (node (lf 10537361547) (lf 12953559213) (lf 62129722712109) (lf 133052584837166)) (node (lf 30239724216359) (lf 14564270279) (lf 139104664576181) (lf 138554706460786))) (node (node (lf 13624500363) (lf 106114751783085) (lf 4353854988144777773126) (lf 3309861)) (node (lf 47830836387863) (lf 1515577) (lf 958565) (lf 136349911810076)) (node (lf 846764701413228684) (lf 4362592303) (lf 1135039063399170220) (lf 117660629778496)) (node (lf 8486322021408760414342) (lf 15772278987) (lf 7986798647) (lf 8486322021408760414342)))) (node (node (node (lf 89070240874630) (lf 11745468587) (lf 114912858300559) (lf 8255332459)) (node (lf 113809185431691) (lf 11289650596080848748562) (lf 14564384981) (lf 3219847)) (node (lf 31337759301641) (lf 101717107875993) (lf 66528037642281) (lf 12215148598)) (node (lf 88521223381137) (lf 581699) (lf 1085497268139327664) (lf 131955220676686))) (node (node (lf 13745036271623) (lf 15906250925) (lf 132505178579089) (lf 139104597409980)) (node (lf 7674638256168252850312) (lf 12416622771) (lf 9150562459341049888920) (lf 85772107743256)) (node (lf 6789122479188201341064) (lf 12013887643) (lf 549498535348355114) (lf 16644333688)) (node (lf 1400995) (lf 118211393167559) (lf 133605831098546) (lf 131956831289446))) (node (node (lf 2885804043) (lf 1450033) (lf 16309182611) (lf 8658034753)) (node (lf 14161436819) (lf 4353710855362368028694) (lf 1769632) (lf 138548666662936)) (node (lf 33537051025421) (lf 16980091061) (lf 132507057873101) (lf 12214362166)) (node (lf 88859811120682653817520134) (lf 15638077641) (lf 1135043461982863540) (lf 88859811120682653817520134))) (node (node (lf 95118293049483) (lf 97318524493969) (lf 4353854987594686316566) (lf 3162411)) (node (lf 30238650327047) (lf 66524816023607) (lf 531481937547378726) (lf 11677319198)) (node (lf 3468132018089646800910) (lf 4228243487) (lf 1974447) (lf 131954281152576)) (node (lf 7046766631) (lf 1679437) (lf 66528306077785) (lf 7046766631)))) (node (node (node (lf 2617434119) (lf 15772016811) (lf 44535523123217) (lf 70926889492541)) (node (lf 113811198697607) (lf 133602945179827) (lf 16711885015) (lf 10939924496)) (node (lf 3246879176145877778452) (lf 136902151184565) (lf 136904835915945) (lf 13825064995)) (node (lf 10805813393) (lf 11953940565911115726914) (lf 64329148555347) (lf 14362124374))) (node (node (lf 92919001325703) (lf 1433647) (lf 8855378520966094717072) (lf 1056831)) (node (lf 5570224147) (lf 12685090997) (lf 1720474) (lf 95667712540696)) (node (lf 7969822190145161576584) (lf 103366039781530) (lf 15906726059) (lf 105564793733166)) (node (lf 1384611) (lf 127008023109831) (lf 66528306159669) (lf 131957099724906))) (node (node (lf 9597722763) (lf 35737416622097) (lf 16443416787) (lf 3227907)) (node (lf 86321931657363) (lf 101717107859607) (lf 1859683) (lf 100066027552796)) (node (lf 51131384569877) (lf 106115557138589) (lf 130307900154029) (lf 126456051843126)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 8121147507) (lf 127005875314855))) (node (node (lf 918828892453707914) (lf 106114751766673) (lf 118211661586583) (lf 3350935)) (node (lf 118207768879251) (lf 66524816023605) (lf 128108608643271) (lf 13825064990)) (node (lf 3468267126078467915790) (lf 4722659250934311682080) (lf 1892559) (lf 13825065027)) (node (lf 15637749927) (lf 13758980237) (lf 4722911483302723125304) (lf 15637749927))))) (node (node (node (node (lf 9518817198302440800262) (lf 15637881001) (lf 1695823) (lf 136905574121688)) (node (lf 43433863553039) (lf 132503030800529) (lf 118211594469526) (lf 3211591)) (node (lf 118209782145159) (lf 66524279021593) (lf 15504007335) (lf 16107044894)) (node (lf 18144022437905) (lf 106115557105825) (lf 16175177937) (lf 16241279043))) (node (node (lf 10134610055) (lf 3984766962290204688396) (lf 114912858316945) (lf 4722929499901061201980)) (node (lf 2951695242168969052172) (lf 133602945163411) (lf 16711885013) (lf 117657408552976)) (node (lf 101715631349911) (lf 136901614182553) (lf 1080992019110232232) (lf 15435874339)) (node (lf 12953329809) (lf 1630279) (lf 134706483716275) (lf 136353804124246))) (node (node (lf 900803498022609030) (lf 279249018239107086) (lf 14430150867) (lf 974911)) (node (lf 12013707411) (lf 9002857885867424759956) (lf 68725718491165) (lf 117657945423896)) (node (lf 1270030489893355530) (lf 68723570810909) (lf 1062978719843958954) (lf 126455514972206)) (node (lf 1482925) (lf 1035941177416278150) (lf 136905641320661) (lf 136355548954736))) (node (node (lf 13624270987) (lf 62126769446953) (lf 1761367) (lf 3244315)) (node (lf 17044108140563) (lf 828762948696850582) (lf 133056612294818) (lf 128653330300956)) (node (lf 103914386186389) (lf 139100905906333) (lf 1135039063399416012) (lf 138550679928886)) (node (lf 6715398561535624495238) (lf 113813212455051) (lf 7986896983) (lf 6715398561535624495238)))) (node (node (node (lf 1204363) (lf 58827026554891) (lf 423381800648753166) (lf 1121530463204868280)) (node (lf 43432789794823) (lf 1466419) (lf 66526426882073) (lf 3252619)) (node (lf 963870386017198214) (lf 106115288719529) (lf 66528037642343) (lf 11677319203)) (node (lf 35736342732825) (lf 106115490054304) (lf 16174948529) (lf 13825253454))) (node (node (lf 13355901063) (lf 15906218155) (lf 14027448465) (lf 139104597409980)) (node (lf 114909770817679) (lf 3825639475) (lf 14564270233) (lf 133050571571216)) (node (lf 119309428007061) (lf 12685041835) (lf 67627146371115) (lf 16107462768)) (node (lf 352291) (lf 47834057990151) (lf 134156727894194) (lf 16241279077))) (node (node (lf 1138699) (lf 11745452199) (lf 16309215443) (lf 8658067569)) (node (lf 14161207443) (lf 65424633159703) (lf 14564335777) (lf 131951596797976)) (node (lf 1286299) (lf 12953559197) (lf 68727060930637) (lf 136351119769646)) (node (lf 30239724199943) (lf 15638012103) (lf 139104933028053) (lf 138555109113976))) (node (node (lf 15944059559947) (lf 97318524526737) (lf 4353854988144777773078) (lf 3326245)) (node (lf 47832447000599) (lf 35737953558581) (lf 1892455) (lf 138548935098396)) (node (lf 846763051944411276) (lf 4362592287) (lf 1974507) (lf 12885729344)) (node (lf 8486322024707295297670) (lf 13893197963) (lf 7986667575) (lf 8486322024707295297670)))) (node (node (node (lf 1105927) (lf 11611234443) (lf 14027448519) (lf 2072701)) (node (lf 96216999387271) (lf 11289920812058490978322) (lf 136903762043093) (lf 83572547584016)) (node (lf 48929945346057) (lf 136901614297257) (lf 108807751456828358694338600) (lf 12885426211)) (node (lf 106113677893785) (lf 614467) (lf 1990771) (lf 133054732320846))) (node (node (lf 22541666230281) (lf 12684992653) (lf 16174948553) (lf 1056891)) (node (lf 7674638256168252833928) (lf 12685058227) (lf 14161633435) (lf 10200793112)) (node (lf 7969714099905612644488) (lf 12617924778) (lf 549497984988561450) (lf 16912449571)) (node (lf 1466531) (lf 113812943986823) (lf 2007157) (lf 133056342933606))) (node (node (lf 5033287691) (lf 35737416622125) (lf 1089988771796639890) (lf 8657969217)) (node (lf 15944596496403) (lf 4353710854812276670486) (lf 1704096) (lf 10469228572)) (node (lf 51129237069837) (lf 12684992669) (lf 132507057873069) (lf 113261912113206)) (node (lf 100617059377319) (lf 15638143177) (lf 1117027414004367540) (lf 100617059377319))) (node (node (lf 112711552966797) (lf 132503030849705) (lf 119311441748167) (lf 3195187)) (node (lf 47830836371463) (lf 31339772715033) (lf 531481937547149350) (lf 12214255646)) (node (lf 3468267126628559306774) (lf 1581121) (lf 1925351) (lf 133053792796736)) (node (lf 11879653543) (lf 6241787981) (lf 4722911483303528562776) (lf 11879653543)))) (node (node (node (lf 9597689991) (lf 15771984011) (lf 62127843434513) (lf 68727329235005)) (node (lf 927820697673220230) (lf 12148170899) (lf 14564384921) (lf 95667175669776)) (node (lf 3246879176145877778440) (lf 136901614280857) (lf 136905372803273) (lf 13825761358)) (node (lf 12953329821) (lf 1679561) (lf 4501537042520553046098) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 26941189316623) (lf 1728595) (lf 1007735)) (node (lf 3422773267) (lf 12416622741) (lf 1654938) (lf 100065759117336)) (node (lf 7969822190145161560200) (lf 11946770586) (lf 130307900137643) (lf 11677491246)) (node (lf 1417379) (lf 118211393151111) (lf 68727329415253) (lf 133056611369066))) (node (node (lf 10403029131) (lf 62126769446959) (lf 14295916693) (lf 3285391)) (node (lf 117108525703317) (lf 100617327796375) (lf 63229100089443) (lf 105563585773596)) (node (lf 51131384569869) (lf 139101174472885) (lf 139104396091597) (lf 128655075131446)) (node (lf 127004935774343) (lf 1663051) (lf 8121147495) (lf 127004935774343))) (node (node (lf 1171471) (lf 132504104607917) (lf 118761685926086) (lf 3178821)) (node (lf 100615582834823) (lf 66524279119897) (lf 15638257863) (lf 14362001438)) (node (lf 1318945) (lf 4722659250934043246624) (lf 1892527) (lf 14362001475)) (node (lf 12416589993) (lf 15906513101) (lf 136905641238745) (lf 12416589993))))) (node (node (node (node (lf 1138823) (lf 15637749897) (lf 423382350740144198) (lf 136905574121656)) (node (lf 25840603750411) (lf 132504104607889) (lf 1777753) (lf 3342675)) (node (lf 819738705199775878) (lf 106115288719541) (lf 127008828350631) (lf 16241279006)) (node (lf 35736342749209) (lf 106115288670369) (lf 16175177905) (lf 16643981379))) (node (node (lf 11208351879) (lf 11879686315) (lf 14027448521) (lf 4722929499900524331068)) (node (lf 2951695242168969052168) (lf 16308920467) (lf 14564368537) (lf 126453501706256)) (node (lf 119307817394327) (lf 7084382990303170461848) (lf 1117020816129196200) (lf 15436374118)) (node (lf 864779649611399312) (lf 47834058006599) (lf 134706483585203) (lf 138552827412566))) (node (node (lf 900812294115631238) (lf 97318524510375) (lf 133605092925651) (lf 778303)) (node (lf 14161191059) (lf 1499191) (lf 6376054863) (lf 10201374744)) (node (lf 10537361555) (lf 68723570745373) (lf 1941613) (lf 128654538260526)) (node (lf 98967590600866) (lf 1035945575462789254) (lf 136905641320629) (lf 138554572243056))) (node (node (lf 11476885643) (lf 62125695639569) (lf 52232775721031) (lf 3178789)) (node (lf 17044108140551) (lf 101167352037526) (lf 860261) (lf 131951865233436)) (node (lf 6936696433977169445004) (lf 9298023808193998979228) (lf 1135039063399415980) (lf 12885450816)) (node (lf 8486322024707362447522) (lf 15772262603) (lf 7986896951) (lf 8486322024707362447522)))) (node (node (node (lf 1335435) (lf 10994466657705893576714) (lf 114912858300615) (lf 8389615731)) (node (lf 43433863667727) (lf 63225610018867) (lf 66526426865689) (lf 3342711)) (node (lf 963870385950048390) (lf 106115288719513) (lf 62129454243913) (lf 11678277678)) (node (lf 35736342732817) (lf 106115489988768) (lf 132507057856721) (lf 126457662455886))) (node (node (lf 13356032135) (lf 12685025453) (lf 16174948557) (lf 16980541628)) (node (lf 7674638247921714299016) (lf 7852171315) (lf 16711884953) (lf 136349106503696)) (node (lf 119309428072601) (lf 12685041819) (lf 549498535348551754) (lf 16241279011)) (node (lf 417827) (lf 56630151012359) (lf 134156727763122) (lf 16912449637))) (node (node (lf 1812045835) (lf 11745452175) (lf 14430134419) (lf 8658067521)) (node (lf 12013756563) (lf 4353710855362368127014) (lf 1769680) (lf 133051108442136)) (node (lf 1269907) (lf 16980123837) (lf 68727060930605) (lf 138550143057966)) (node (lf 56628540203047) (lf 13490512009) (lf 139104933028021) (lf 56628540203047))) (node (node (lf 24740957921293) (lf 132503030849709) (lf 4353827965996922093590) (lf 3211559)) (node (lf 30238650327059) (lf 35737953558569) (lf 65427854647335) (lf 286750)) (node (lf 846764701413179532) (lf 4228309039) (lf 1974503) (lf 126456722931776)) (node (lf 1384489) (lf 15772246155) (lf 113038991888536552793096246) (lf 1384489)))) (node (node (node (lf 1543626759) (lf 15772000427) (lf 936862535504150670) (lf 68727731888189)) (node (lf 113809185431687) (lf 12282405043) (lf 119311441764505) (lf 85771570872336)) (node (lf 48932092846089) (lf 136901614297241) (lf 136905372803303) (lf 12886237248)) (node (lf 10805813401) (lf 680003) (lf 67627817787491) (lf 136353267253326))) (node (node (lf 40133852274697) (lf 15906349229) (lf 14027399313) (lf 1056887)) (node (lf 1812127763) (lf 12148170901) (lf 1720522) (lf 10200834072)) (node (lf 7969822190145161576596) (lf 12617924762) (lf 15906726115) (lf 16912769148)) (node (lf 1859747) (lf 127008023060679) (lf 68727597867123) (lf 136354877866086))) (node (node (lf 2885902347) (lf 26941189365777) (lf 5973385299) (lf 3162371)) (node (lf 29139004497941) (lf 101717107957927) (lf 14497218720) (lf 10940022812)) (node (lf 51131384569883) (lf 16980091053) (lf 139104127639757) (lf 117659958689846)) (node (lf 96218610196615) (lf 14564270217) (lf 1135041812513849524) (lf 96218610196615))) (node (node (lf 774704907479523466) (lf 106114751783057) (lf 119311441748119) (lf 3277107)) (node (lf 47832447049751) (lf 66524279136281) (lf 531481387455791142) (lf 12885426206)) (node (lf 3468267126628559306766) (lf 4722659250934311747632) (lf 1925327) (lf 136352327729216)) (node (lf 12416524455) (lf 14027432139) (lf 4722911483303528562744) (lf 12416524455)))) (node (node (node (lf 10134560903) (lf 8633859947400709554314) (lf 62127843418129) (lf 68726792364093)) (node (lf 927837190414786698) (lf 16308936883) (lf 136903762043081) (lf 100065222246416)) (node (lf 3246879176145877762056) (lf 106115288604825) (lf 136905372803241) (lf 14362001443)) (node (lf 106113677861009) (lf 1745097) (lf 4501537042520553046066) (lf 128657222615126))) (node (node (lf 110511187435657) (lf 279249568330498086) (lf 63227757764691) (lf 1007711)) (node (lf 5570256915) (lf 16443187381) (lf 14094516378) (lf 105563317338136)) (node (lf 1269787) (lf 1548349) (lf 15772442827) (lf 113261375242286)) (node (lf 1482915) (lf 127008023044231) (lf 68727329415221) (lf 136355146301546))) (node (node (lf 11476770955) (lf 62125695688721) (lf 16443449557) (lf 3293443)) (node (lf 954862087250813074) (lf 828762948696850582) (lf 133606435250403) (lf 113260167282716)) (node (lf 3394471143134332141588) (lf 106115557073053) (lf 139104396091565) (lf 131953610063926)) (node (lf 100617059360903) (lf 58829174317131) (lf 8121147479) (lf 100617059360903))) (node (node (lf 43431850270727) (lf 132503030833297) (lf 972895731106496662) (lf 3195205)) (node (lf 118207768879239) (lf 35737953443865) (lf 15638257831) (lf 827422)) (node (lf 18144022470681) (lf 4722659249834531618848) (lf 1695919) (lf 15435874371)) (node (lf 11879653513) (lf 14027432077) (lf 136905641238713) (lf 11879653513))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cea3e7c44d08f9 0x1a823e8c25f04d2 0x1f463e8869d04ba 0x1f4e1c9839909e1) (w 0x13c23eac3d10745 0x20412047d78bba 0x1f6e12d837c8fb3 0xdf23eec1cf09ed)) (q (w 0x12841d147df84d2 0x14342ee85f48fc3 0x1f96181837c8fc7 0x19223f3c36d02f1) (w 0x72427947e98bba 0xfac25b47eb85c2 0x1f561fb87d48fdb 0xef41d183e50025))) (q (q (w 0x10a41d143e58766 0x73c11f4425884a 0x1fbe15182e28853 0xdf23f8c13f0671) (w 0xdc437b47f384ba 0x3fc24147f58ea2 0x17742ef879c8fef 0x1edc2f487a48ff3)) (q (w 0x177c3a047f98ff2 0x17b43b147fb8e9a 0x17843ab47fd8bbe 0x1d6a3fec7fd0f4a) (w 0x1eda3ffc5dd0bc2 0x1ffe3ff87630bd6 0x20060da82a70025 0x8fa401c2bf0bb1)))) (q (q (q (w 0xf44241480584ba 0x143427a48078792 0x14342fd48098bba 0x20362ee864b1017) (w 0x1f52407c0e902f1 0x12ec26984d508b2 0x128c3054811897a 0x20562e185ae9027)) (q (w 0x1de240bc36d06f5 0xc640e34819869a 0x20661ac88189037 0xe4240ec7210025) (w 0x1cdc009481f8506 0x208e38b80129043 0x19b41cd86630d05 0xe8c21184d4904b))) (q (q (w 0x209e26984ad094e 0xd843188233071d 0x206e18f881a9053 0x1f82415c3e30979) (w 0x15fc39d4497892e 0x108c1d147e18ed2 0x1e9a417c769105b 0x1e2a418c70b0992)) (q (w 0x1daa419c6fb0992 0x1bf241ac6f70992 0x20ce41984cb098e 0x20de26a87d5096d) (w 0x20e63cb85e10ea9 0x20ee37a85ed0df9 0xe3a41ec7130025 0x1e9241fc36104d6))))) (q (q (q (q (w 0x21063b5875705e6 0x71a421c4a30c11 0x9c40e3484583f6 0x8bc38987390692) (w 0xd3c39b881a8e27 0x9ac0e348478696 0x1892424c7370e9e 0x197433b46258c1e)) (q (w 0x1d3a32ec669052a 0x71a334c84904e2 0x6d419a46778e42 0x71a390c81b0366) (w 0x177c38447378e6e 0x12bc3fe481b8dfa 0x17843844849893a 0x198c336484b8dea))) (q (q (w 0xda437a46638372 0x21362e186088cdb 0xcd2427c1510671 0x21461a5838b044e) (w 0x182430585c71089 0xd3c19b48458362 0x2156033833490a7 0xba242bc44f0901)) (q (w 0x1dd242cc1b1036a 0x1dd242dc7770bb6 0xe2a42ec76b0bca 0x170c2d6485f84f2) (w 0x218e325870a90c3 0x2196327864b0eed 0x219e37b86530e11 0x14741d1842f099d)))) (q (q (q (w 0x21a6304860b0b9a 0x1f1a435c6530f49 0x1812436c7990856 0x19543bb486f8b86) (w 0x145c3ce48718ca2 0x8040e348738f42 0x8bc304860b0582 0x21de13e838e90eb)) (q (w 0x1934366487986c2 0x126c305487b8da6 0x6c40da82e090fb 0xe341c884af10ea) (w 0x1bca43ac30f0346 0x13243a0487f82f2 0x102c37d48818de6 0x1cfc26586f29107))) (q (q (w 0x221e1f684b6910b 0x1c2c30782a30e0d 0x222e30786489113 0x223636c83430e9d) (w 0x223e37283430f81 0x224637b836b0de5 0x22441b683730e75 0x1c2426587969123)) (q (w 0x1c2426487a49127 0x220e0bc8882912b 0x4a387c70f0025 0x11c43b5485990b2) (w 0x1c7638e8012912f 0x226638384dd0e05 0x90a44dc2b701c1 0x6c40f4489d86e6)))))) (q (q (q (q (q (w 0x17a42f187a283d3 0x228614b8334913f 0xa8417148a38692 0x17e2453c0f9114b) (w 0xd0c1bc48a98b6e 0x7040e283289157 0x22be24685f8915b 0xc2458c5490a61)) (q (w 0x10f42ce48b3877a 0x22de2a48620916b 0xcd245cc4450745 0x22ee19f820b051a) (w 0x202a45ec28d0b3d 0xaec19b48bf8c72 0x7f433b48c18566 0xcf4114821e9187))) (q (q (w 0x1a4432b48c5866e 0x6e40028667118f 0x232e28585f69193 0x1dc2466c5b70e11) (w 0x1c2a467c7bf05e6 0xf7429748cd919a 0x234e1a1837a91a3 0x195e32c86570009)) (q (w 0x188a313c5490c4d 0xbdc16946598b6a 0x235e129837a91ab 0xde246cc28d05a1) (w 0xbcc36848db867e 0x6c40f348dd85e2 0x1ce4179873a83cf 0x23860e782d291bf)))) (q (q (q (w 0x4a471c2f70bf1 0x912472c0250192 0x6dc27148e7839e 0x23a62a3862289c7) (w 0x97c475c1cf0485 0x23be179837c91db 0x1bda478c5510c55 0x97c12048f385e6)) (q (w 0x53c22784c091eb 0x23e622f85d491ef 0x18ba47dc0e905a1 0x53c25d48fd8b6a) (w 0x18c4160862a91ff 0x18ac16085d49203 0x10f42d149038c62 0x241e22d8454920b))) (q (q (w 0x15a2484c30d0715 0xa3416745918b22 0x243619f837a9217 0x1302487c42b099d) (w 0x236c19b491187d6 0x23160d988c49227 0xf5c05a4915867a 0x191c31c87de922f)) (q (w 0x246e1a7862e9233 0x24763a4825b0d55 0x247248fc48d0bf5 0x2472490c23b04ba) (w 0x190c45f491d8fa2 0x248e1058532917f 0x18bc492c5b50bed 0x24a617b8776924f))))) (q (q (q (q (w 0x24ae2bf857b03d9 0x24b624c83e30745 0x124c1d1492f8926 0x24c624284810766) (w 0xfb41f18013089e 0xfb441149338e2e 0x24ce41a89330206 0x1da449ac4cb0ded)) (q (w 0x120a499c933126f 0x116449649398766 0x20d40178483090a 0x24d43b489330056) (w 0x105c403882e925b 0x1164013892d080a 0x20d40178483090a 0x1302499c9370056))) (q (q (w 0x109c417493b889a 0x11d4267493d8ed2 0x24f425e8061082e 0x1da422784451046) (w 0x250624984ce927f 0x24cc49a893f096d 0x17da496c835125a 0xbc24249338a1a)) (q (w 0xbc20b49438056 0x111441a4945804e 0x251449f4947896e 0x12dc41a8769127a) (w 0xe8a49fc935128e 0x103c1d983e31282 0x24fe49b893f106a 0x1bdc265892b0ed1)))) (q (q (q (w 0x22fa495c717125a 0x126c35f877705ee 0x1dbc3b98487093a 0x20d42bd85710906) (w 0xac49f892d0ea2 0xe8a495c9371256 0xf5c1d1492d88be 0x12641d1493f88be)) (q (w 0xb9c3a849418926 0x12124a3c2eb05ee 0x22fc3b94949877a 0xfdc1e483a29297) (w 0x22ca4a6c4cf0906 0xe8c411848307ae 0x1c5c222844f07ca 0x24ac49883e307da))) (q (q (w 0xf9649a876907c6 0x22ce323864311a9 0x20d24a7c4ab0745 0x34c25d43e587ca) (w 0x133c4a0883492a3 0xf961f2841307c6 0x24da209c1c10655 0x24d449e43e587ca)) (q (w 0x251c4a54935899e 0x1da42bd876f0ae2 0x121c49586f70996 0x127424d87770d7e) (w 0x175a495c8350906 0x24de302860b057e 0x133c25b84751069 0x24c21f2c92b07ca))))))) (q (q (q (q (q (q (w 0x1da449e8423088a 0xf9437b88350996 0x24ae146833c87cb 0x105a49ec2eb05a1) (w 0x2504417894787c6 0xb423e84990926 0x1c5c47280c91046 0x103c23e47178ed2)) (q (w 0xf8c4a0840f899e 0x1da438b84b9105f 0x1c5e1f286f70996 0x12ec472c069096d) (w 0x24d238bc7171297 0xf9438b8477088a 0x1c5e0e788b287cb 0x1492459c2b3064d))) (q (q (w 0x24d63028609040a 0x69a4a9c2010c15 0x20d24aac14d01fe 0x109c41643e587ca) (w 0xb8c0fb81e8905b 0x4a4abc2e9106b 0x105423e46b98d72 0x256e2da85f892b3)) (q (w 0xaec1c7495d8b5e 0x714145895f8722 0x231c33e49618386 0xcc33ec39b000a) (w 0x47406c80d5006e 0x138206cc18b0236 0x1762463c57d0af2 0x6ec00949638582)))) (q (q (q (w 0xe340fe83288377 0x10d41d14965871e 0x25a615182e892cf 0xe741d084b309a5) (w 0x117c2b4862a92d7 0x97c121496d8746 0x134a4b8c6a512df 0xcf24b9c4d50faa)) (q (w 0xd2c19c49758546 0x209641281b892ef 0x25e61c8822f0719 0x25ee26a83d109a5) (w 0xe8c4bec45f0c55 0xa2a4bfc42f0b0a 0xe4430389790402 0x1cfc26387409303))) (q (q (w 0x26162e1862a9307 0xf0a4c3c0410745 0x113424049898796 0x26361f384bc9317) (w 0x12ea3fbc4970fed 0x18d41bc498f8892 0x81430449918c82 0xf2c24049938c0a)) (q (w 0x20434f4995890a 0x19740dc49978e72 0x5d22ccc2af0b32 0x16ca32ec4c901d6) (w 0x10c426a49998546 0x176c324499b834a 0xd4182811c933b 0x12dc03483f0933f))))) (q (q (q (q (w 0x193c45549a18976 0xae42d385d49157 0x269632983789347 0x133c269819b0875) (w 0x19224d3c3a1073e 0x152429749a98caa 0x6541c649ab8c22 0x12b425383a2935b)) (q (w 0x253e252894e935f 0xcd24b3c42f12cd 0x5da4d8c2b90582 0x60435949b38106) (w 0x7402449b58d2a 0xdf200ec0b50162 0x1fa43a240498fa2 0x26de15185ac8163))) (q (q (w 0x1f9a4dcc08302f1 0x26f639d89bb8106 0x26fe1b880f702e9 0xe424e0c21d12e9) (w 0x142c27849c38502 0x271e0fa81e8938b 0x11c24e4c33f0c45 0x4fc32e49cb8756)) (q (w 0x273e18982e6939b 0xd344d649d183b2 0x1a0e341839a935b 0x1d224e9c3710e71) (w 0x14343eb47e38fc6 0x23ee1b888fa93ab 0x18124ebc1a3104d 0x177440549d98b1e)))) (q (q (q (w 0x134c0d0843a9017 0x19224edc56d099e 0x1f8c3a249dd8bd2 0x277e1d584068fc7) (w 0x12024f0c1831321 0x1cfa4f1c47d005a 0xbac2fb49e58756 0x27a629c84b693cf)) (q (w 0x11f24f5c1a30719 0x24d24f6c9e3078a 0x126c26749ef8936 0xb8c01581e893e3) (w 0x3ac23849f385c2 0xa8c39c49f58d76 0x271430549f786e2 0x27ee1fc84b693f3))) (q (q (w 0x11aa4fec45b1269 0xff426749ff8756 0x111c24d83a31403 0x2816243846a9407) (w 0x1d0421e83fd099e 0x27f2503c5771306 0x281a4fec3a3129e 0x1d042f4857713ca)) (q (w 0x281e32e86f293cb 0x27f24ffc98313fd 0x1d144f48a0313ca 0x116c4ec84ce93cb) (w 0x27942a983a3129e 0x27fc3a0455393d2 0x133c39f8487089a 0x17744f4843d0aee)))))) (q (q (q (q (q (w 0x1aea4f2c3fd0e9a 0x154c4f249ff8342 0x11241d145538e8a 0x22422a9c9e90aa6) (w 0xf7420349e5869e 0x280e18682e093d3 0x154a504c0cd05c5 0xa6c2d645538aea)) (q (w 0x145c3024a0b8b8e 0x283e22d8604941b 0x237c17b81a30d75 0xc441734a118e72) (w 0x28562bb89ec9427 0x1d3a50bc0e902e9 0x12da50cc64d130a 0x7ec2924a1b87ce))) (q (q (w 0x1bca50fc60b143b 0x286c1d14a218106 0x1a06340839a9447 0x16ac2d982b90bb1) (w 0x1f5e1d587d6944b 0xc0c513c18d06f1 0x177432885f49453 0x27743a04a2b8a1a)) (q (w 0x28b624d89ec93bb 0x12da517c0830811 0x5442604a318a7e 0x28c651885aa9467) (w 0x13c251aca230b8a 0x12342fa4a378756 0x1aec51dc50d1473 0x15dc2b689db0e92)))) (q (q (q (w 0xe8450a87410bba 0x16d43a28a350e9a 0x28565188a2308be 0x1bca518c1a31121) (w 0x14343eb49f793ee 0x274e4e986f28faf 0x192c3a785c90c55 0x28fe19f838a947b)) (q (w 0x28d43a68a3d1429 0x12da2a9c5531446 0xd3419b49e993d2 0x288e1fb84d4942b) (w 0x11f22a9c5750aa5 0x6944484a358776 0x29063268648947b 0x1d32521c3031349))) (q (q (w 0xe942054a458fc6 0x2926178837c948f 0x1aec37980eb08e5 0x17a450284d31462) (w 0x26cc3794a4b8756 0x10c40be869d149b 0x281409f84cf09a6 0xeac1f384bd1496)) (q (w 0x1d044c183a30bd2 0x154c21e844d0892 0x154e2bb873f0e8a 0x281650c86510e99) (w 0x182250cc0830d39 0x31444d4a4b8622 0x13860db84e09137 0x7b20f2c1b103c9))))) (q (q (q (q (w 0x6dc27241ed8362 0xaa60da82a889cb 0x7aa10fc1b3043d 0xdd448e41eb8362) (w 0x231e0db88c6923b 0xec2527c3751121 0x6b410843b18726 0x145627385148423)) (q (w 0xa4a14ac1af0529 0x6ac0e84293835e 0x110e1cb844283a3 0x74a107c1ad041d) (w 0x3f44e841d38356 0x2946423872093a3 0xb422ccc4eb0b31 0x132c4d94a5386e2))) (q (q (w 0x295e327888a94ab 0x21fa52cc5ed0c91 0xf9444b4a5b910a 0x21fe440887e912f) (w 0x12441c8331105 0x1984002465f8cbe 0x1632d80048cc3 0x6e232dc6670371)) (q (w 0x19fc1cd41b98cd6 0x17be34785ee8737 0x19d2333c6910ce5 0x1a4c1cd466b8d26) (w 0x1634680048737 0x1a0232fc6890cbd 0x19ec33846738d12 0x198633d86608ce3)))) (q (q (q (w 0x4a0d8c1b10025 0x6dc00941bf837e 0x6a60d48012836f 0x4a0d9c1b30025) (w 0x6f400941b5836a 0x19d638c8012837b 0x4a33dc7230025 0x1c9c009467f8de2)) (q (w 0x1a2639880128d03 0x4a346c72d0025 0x1ccc009468f8dae 0x1a4e39480128d23) (w 0x71a009c69b0025 0x3c0e3400b8016 0x4600881c6801f 0x16420e3c45b1345))) (q (q (w 0xd3c390459187fa 0x1b5e26489be8d37 0x25fa2ccc1af0b31 0x15d42a946f1886a) (w 0x123451886ba8aa7 0x2c632587e30162 0x117c38cc411099d 0x11242d584b71342)) (q (w 0x1c862a984e10746 0x6d2391c02103d1 0x1602393c00f0016 0x87a394c42f0846) (w 0x3344ab472d80ce 0x8a410f47318012 0x3406889148e67 0x268e39484ce92ff)))))))) (q (q (q (q (q (q (q (w 0x19e24dfca110bf1 0xcbc31846798cbe 0x297e2d98a2514bb 0x12bc3a08a070d75) (w 0x133c0be8a5f13e2 0x27dc1fc83f709aa 0x12ec2d984b7027e 0x11b2530c3a109c2)) (q (w 0x133c24386f301ee 0x154c15187390e52 0x1d042f4843d0e42 0x26fa531c745089a) (w 0x12cc097812705c6 0x1ca426a84cf090e 0x138453185ad0b6a 0x11343a085e90742))) (q (q (w 0x1d142a9872114c2 0x298422688810e9a 0x1bca394c5530e42 0x3ac37949bf94aa) (w 0x17a4532c46d14c7 0x12bc35d888114cf 0x1d0439489a3090e 0x1d14530843d089a)) (q (w 0x12ea394c7210aa6 0x68c259844d14be 0x10bc2ae84d5099e 0x19443a7873b0e92) (w 0x13843a6864b0ca6 0x1ca439083a10aa6 0x10bc50287489347 0xa0c0054a5f87fa)))) (q (q (q (w 0x1d2439d859304fa 0x1d3c0da8a050c9e 0x170c2fe83e907f2 0x16cc25b80cf0b8e) (w 0x299a502c4bb0b56 0x1d0435d8a05087a 0x133c4f88487095e 0x1ca431c89a314be)) (q (w 0x1c842a984e10e8a 0xcdc1f487328e43 0x1cea394c4bd067a 0x184432440498092) (w 0x16b422d85b28e67 0x281607b8a529347 0x192252fc57b0e7d 0x10144d04a618ff6))) (q (q (w 0xc0c1bc4a678aa6 0x1d1c4d5874894d3 0x1c845338a5e94d7 0x18bc11b856894cf) (w 0x11245334a6d8c56 0x22341bd4a678746 0x2832538c7d114df 0xd7c1c74a738b8a)) (q (w 0x10e450c840894eb 0x15bc3a44a198832 0x1aec3e887e494ef 0x28be20e8a2e94f3) (w 0x29ee218819b09a9 0x1a1a53ec063043d 0x2c3874a7f8cc2 0x1022540c00f0022))))) (q (q (q (q (w 0x28bc53b4a83883a 0x5fc32e4a858e7e 0x2a260c3865c950f 0x78c4b480e302e5) (w 0x1c3c36c81810106 0x4fc0a8814d0de6 0x266c34e89d31517 0x114c25e857b0e7e)) (q (w 0x78c3874a8d896e 0x2a3e151815105c2 0x2a34548c3dd0811 0x1cfc3798083083a) (w 0x1d244cd869d0af6 0x1c84527873b0ade 0x2a4e1a78630951b 0x20c54ac0f702f1))) (q (q (w 0x1bcc36c87390302 0x2a34390814d1516 0x114c3a0869d14ce 0x12dc25e873f089a) (w 0x299c21883f70846 0xf741f18a849517 0x1bcc259844d096e 0x1c844cd81a30d3a)) (q (w 0x2a1626784d50742 0x1cce3a387330e9d 0x24741be87ef11bd 0x4bc09381a10ade) (w 0x2a341d087210966 0x133c26a817d0e9a 0x299c5458a850e76 0x237e2b78a6a8fdf)))) (q (q (q (w 0x29ae08181050e1d 0x1d3c51284db11bd 0x18c419f89a491bf 0xc0c1ee83f911be) (w 0x127422686bb096e 0x5f4542873b0fde 0x1c842a984d5099e 0x1d345338a8d0742)) (q (w 0x53436c47ef9516 0x61c37948df9156 0x237e18188df150b 0x169c545c1f505c1) (w 0xe444bc89810516 0x169c17049818622 0x1334305860909fe 0x17b439c83111302))) (q (q (w 0xfdc21784b70c92 0x26064cd87470c22 0x3ac0bc808314bd 0x5f40d186f30d76) (w 0x266c34e898109aa 0x4fc0c88a069303 0x5f40cb8a6e952f 0x2a5c35d84af09a6)) (q (w 0x10bc34e84bd123a 0x12ea48ec43107ee 0x29be236813f087a 0x12f254bc0eb0cba) (w 0x273425d4a99939a 0x25d254ec17d1537 0x12d4462c2a3118a 0x1bcc54c83e9153a)))))) (q (q (q (q (q (w 0x5f439985ed0e72 0x133c25786bb09aa 0x1d3c4c0873b123a 0x24761fb84b68e67) (w 0x281a4c0c9f1089a 0x1972503c17d027e 0x1aea54cc6f302fa 0x135426784af140e)) (q (w 0x26141fc83fd097a 0x1fbc4c087410e66 0x299c3908553151a 0x1cce1df84848aa7) (w 0x113425b83e31109 0x154e53385531102 0x13523f7c4a514e5 0x194453b4a078856))) (q (q (w 0x29ce2e1891a94cf 0x193432a874f0e76 0x154c3908a670e9a 0x16722a9c72114ee) (w 0x60452a472189ba 0x1fc1d7840a94cf 0xc6c1908a8080ff 0x2a36075846c94ef)) (q (w 0x1aec3798a9d891a 0x18ba550c197153f 0xd643174aa388b6 0x65c53c873a954b) (w 0x144c4124a79833a 0x2aa60718482954f 0x12da345c6730d15 0x12da207c445081e)))) (q (q (q (w 0x15ec0584aab8822 0x18ba058c6410b6e 0x116c058874f13ca 0x10ec20787411556) (w 0x1d2c2698a3d099e 0x1d12058c3a30aa6 0x103e4d08a2b0aea 0x1d12556c5b71455)) (q (w 0x103c5568aaf8af6 0x1d243a6874b0b6e 0x2ac648d874e881f 0x117c527873b081e) (w 0x154c058848708b2 0x27b2058c74d0746 0x10f4235440f888a 0x1d0424683ab13d2))) (q (q (w 0x28c420c86bb081e 0x243c26984cf0e7e 0x1d142a9874b0bb6 0x277c39f49e98ade) (w 0x1d1426a84190856 0x293e25b83dd0ade 0x1cfa559c08302e5 0x1bcc0758ab30ae2)) (q (w 0x293c0be8a3d0d3a 0x1d0425d86bb027e 0x27a42498459094e 0x2c63a683a30162) (w 0x1d1c4f4c6130c91 0x2ad62ed87ed149f 0x18ba55bc17d11a5 0x243655b874f121a))))) (q (q (q (q (w 0x10ec36c8ab508b6 0x6840cb873b0fa2 0xe8c24686bb0346 0x5f43a485530e96) (w 0x278c064870e956f 0x12dc25d80690902 0xe8c55dc4451573 0x1bcc54b86ba957b)) (q (w 0x1d2c2ed843b0342 0x1d0455b817d0aa6 0x2afe26984cf157a 0x68c39d87d11219) (w 0x2a8436c842d02fa 0x176c3a48ab5087a 0x243453286ba921b 0x2afc55a843d08b6))) (q (q (w 0x133c55e8741156e 0x1d2c2ed83a309a6 0x2436058874d0aa6 0x293609f817d1499) (w 0x1bca532c1a3153d 0x12f41ee873f1432 0x134c487873f149a 0x286626784390d3a)) (q (w 0x2432526cabb0e81 0x1f8a486c0b11432 0x5d250cc5b70aea 0x2ac254fc0eb02fe) (w 0x2a141bc4a199432 0x237c3a7862f067e 0x286439d48df8606 0x286625d89a111be)))) (q (q (q (w 0x1bcc542c1850cb9 0x286426a842d0d3a 0x121c54c84bb027e 0x268250cc4bb027e) (w 0x2a7c3794a998ada 0x1cea54fc19d0db2 0x10ac26a8a9f11be 0x1aec09f8a191532)) (q (w 0x129c22f87410976 0x2c4486849308b2 0x154c3a5874d0746 0x237e145838a8163) (w 0x188a486cabb1101 0x124c4404a198a92 0x2c61d180b1121a 0x15362a7854d1049))) (q (q (w 0xe441c6822f0515 0x24361a5838e8a9f 0x12942694a9f84fa 0x2ac61d180b11543) (w 0x2ad6267856d0875 0x283e4d08589141d 0x12942678ab50876 0x10444fe84b6956b)) (q (w 0x2ad44878ab78af6 0x2c42528a3d099e 0x2a0255acab10746 0x18ac31785590576) (w 0x2af62e689930c12 0x192255fc0eb02f1 0x2b0e3a28ac18bc6 0x12ea562c5cd14d9))))))) (q (q (q (q (q (q (w 0x27f454d4ac7827e 0x15b42ba86bb0de6 0x2ad4558817d13b6 0x2c42528abb0e82) (w 0x4fc25e49db8746 0x276c52749fd87ba 0x2aec3a085e5156a 0x1d2c1d180b1094a)) (q (w 0x2adc26749db8aa6 0x2ac61d184a5121e 0x293a55bc5cd0c55 0x17944ed8ac98aee) (w 0x154c3a58abb0e82 0x2c41d184a5156a 0x2ad609f86d693b7 0x2b2e17585b50c11))) (q (q (w 0xe8c2528abb1305 0x2c605889db1562 0x29e2398c0d30e61 0x1d124c1c19b02fa) (w 0xa3419b49db9456 0x2ac6014848494f3 0x240a566c19d1121 0x111c2d5497d92fa)) (q (w 0x4042414acf8b92 0x2b4e2e585ac95a3 0x101c02a80170cc1 0x2ec22186870816) (w 0xfc200bc46b08e2 0x10f42d5405587f2 0x3fc24240bb88da 0x4143994407877e)))) (q (q (q (w 0x1cce2268ab88d0f 0x12f255cc5b7116d 0x1d1a56ac15107de 0xd5c10f4ad78ada) (w 0xd3c19c4ad9867a 0x2b760a6833695b7 0xaa256fc3bf0905 0xcf419c8ae1856a)) (q (w 0x2b961dc848295c7 0x2b5a573c3b90745 0x52419c4ad78c22 0x1152575c21d15d3) (w 0x286c576c4bd01a2 0x1352577c3a107ce 0x2a3435d4af192ce 0x12da546c487095a))) (q (q (w 0x12b44fa4af388aa 0x34c4bf49f5890e 0x1cea57ac45512ff 0x22345144a7194e2) (w 0x89c396488d8db2 0x63c5384af7866e 0x29c634e86d90e76 0x1cec538888d13fd)) (q (w 0x2b5c530488d9306 0x121c2fd49838e9e 0x2b5e4bd855293ff 0x1d3c530860f0e96) (w 0x4fc53386f295f3 0xd2c10b833894cf 0x2886510840a95f7 0x260c3a4888d0e99))))) (q (q (q (q (w 0x20c52d488d95f2 0x1bcc35d869d01d6 0x5f444681a3034a 0x2236202874115f2) (w 0x260e578849309a5 0x1d3c3a5860f1339 0x10bc0584af98e9a 0x1cca57ec4cf086a)) (q (w 0x223457c85530932 0x2be61ee84bc911b 0x2bfe1fe83a11205 0x22344bd84d50162) (w 0x1d1c309899c9603 0x1d2c44689030aae 0x2c0e05883a10e9a 0xcdc379813f1365))) (q (q (w 0xcfc31785d50572 0x5f439d87d106f6 0x26c24d9c69d111a 0x18bc25b85d50a7a) (w 0x26cc532834f087a 0x10dc32486130e8e 0x176c57e84cf0e92 0x240c580874d0e96)) (q (w 0x2c16581839f111a 0x344583c3f10979 0x2c264d08455001a 0x5f437985db152d) (w 0x121c58184ad0d76 0x1d2c3a68b01160a 0xafc46f4b058e82 0x156431785d50386)))) (q (q (q (w 0x19243098747069e 0x1d2c2ed89031366 0x1d241cf8b010e9a 0x1264267843715fa) (w 0x2236581888d160a 0x223246fc2a305c1 0xeac4fa49b395ae 0x4f406080e093eb)) (q (w 0x2a3437940c18276 0x1d043fd89a1087a 0x101457e84990ada 0x4f64468553073a) (w 0x1fee446873314c1 0x154c3fd849914c1 0xeac51047fb911a 0x1a7420c85750e8a))) (q (q (w 0x28864468553086e 0xa8c19b8a8f0b01 0xdec1758a11067e 0x299439d87d106fa) (w 0x28844d0843d08a6 0x1d3420284cf086e 0x5f44468553073a 0x18f409e87491366)) (q (w 0x1ccc3a0413d8ff6 0x1bca09ec88d027a 0x1d043fd863d13ea 0x22342a9813d0932) (w 0x268421e8a8c9367 0x154c24c8741073a 0x1bcc4d987450aea 0x10143fd863d027a)))))) (q (q (q (q (q (w 0xa1c1c8413d911a 0x1d2c2ba8ac28ff7 0x14563458514911b 0x18aa345c3110715) (w 0x4fc0bb49b38aba 0x284621e84b693eb 0x125624f84950745 0xe8a510c10515bd)) (q (w 0x1b5a254c4b10952 0x2a3621e8a61958e 0x24da547c3230721 0x1822561c39f0a3a) (w 0x2bb425b4ac78bae 0x2bb6191860a95af 0x456053811502f1 0xac0fb82db03c9))) (q (q (w 0x181a0f2c4830a12 0x182a580c5cf0616 0x18c2581c3b703ca 0x18ba582c55906ae) (w 0x2ba585c5cf06a6 0xcc42a24b0d80f6 0xf9c4c685570c62 0xce406782a8961f)) (q (w 0x14ec3148b11866a 0x2c562ba84e29627 0xf4c49b4b17961e 0x199c1074b19873e) (w 0x4fc4df420f8cb6 0x10c41fb869d097a 0x26fe26784d302fa 0x7943a285e30e41)))) (q (q (q (w 0x2c24302860b0b6a 0xe7c1e983c9087a 0x13944df80b11342 0x1014267888d0e8e) (w 0x122446c13d0e96 0x134c0be82eb14ee 0x10dc5828afd0e92 0x2bbc058813d099e)) (q (w 0x183c3a786130e8e 0xf4c305874b111a 0x184c3a38aef0162 0x4f43a5888d099e) (w 0x29dc4de86f2937f 0x201c305869d01c6 0x2c5c05883d3086e 0x134c267817d137e))) (q (q (w 0x184c3a78747160a 0x4f43a5888d0c1e 0x17945778a4e911b 0x22344a7849b0e82) (w 0xba2446c74b027a 0xb042eb49bd8542 0x293e18a860a937f 0xe840584b1b8a36)) (q (w 0xfdc4f84b1d873e 0x14940e185d6963f 0x1aec07687389643 0x1c3a591c315064a) (w 0xa5c5404b258542 0x29ac17382e303b6 0x16ca593c21d042e 0x9fc2c94b2988a6))))) (q (q (q (q (w 0x8dc3174b2b8ac2 0x2cbe1518336965b 0xe2a598c55f0c59 0xa8c4f94b338696) (w 0x2cde1e984ce966b 0x29c45338afb14ed 0x122533c69d0db2 0x134c21b817d033a)) (q (w 0x12ac57e4049899e 0x1245334a718aa6 0xf4c30582eb086e 0x12ac5388749099e) (w 0x299e09e888d0aa6 0x1ce418b8311034d 0x184402486490bda 0x182c1758a670e8e))) (q (q (w 0x134c3a083d3086e 0x29c43a48733099e 0x22342a984ab0e9e 0x2cdc3024049827a) (w 0x22342a984ab0b86 0x2b5a024c049027a 0x149209ec7ed08b2 0xf8c56b47338402)) (q (w 0xe7c2e68934911b 0x25c049870e94cf 0x147c28b81e894e3 0x2ce62e683a295fb) (w 0x2aba59dc5590c59 0x2cf6024873f0bc6 0xe8a59fc45b0fd9 0xe844464ac5958a)))) (q (q (q (w 0x2d0e1e986049683 0x2b2255bcab70745 0x1d2c024873f167a 0xe440ff80469593) (w 0xe8c2ab8902967b 0x2d1e0e38632968b 0x1212312c5b70c49 0xe6c3424b49887a)) (q (w 0xd841ae8a808737 0x2d2e1a783348d0b 0x2ea5a6c3110719 0x1d142ee87e30b6a) (w 0x1f8e0a889c08177 0x2d3e22881030901 0x120a5a8c5c50b55 0xa9c19e4b5385b2))) (q (q (w 0x2d5e19784ba96ab 0x1724224862f0b62 0x2abc3078ac096b3 0x1d3c3a580490e7e) (w 0xe842ae8902955f 0x146c192860a9583 0x2d761fe83a296b7 0x29162da85c31489)) (q (w 0x20aa5afc3a10ad1 0x16b411b8569065e 0x12439f862b0c5e 0x29162708571148a) (w 0x21fa5b0cabf0de5 0x5f45b0487f81d6 0x2d8e24d8ad696c3 0x1d0435d8a630175))))))))) (q (q (q (q (q (q (q (q (w 0x12ac24c84ad0e9a 0x15c42bd84e1090e 0x154c024873f0aee 0xecc23e40bb955e) (w 0x154c05d89dd089a 0x1d1c3a28611155e 0x1cfc3a785770af6 0xa3417040bb8092)) (q (w 0x2b242bd8a4493bb 0x2ec2678577090e 0x12439f8b1d105a 0x2ee2e786088093) (w 0x2ce2522c5cf0c5d 0x1a14318862f0aba 0xe2a28ec51d0a3e 0x173c30346858c52))) (q (q (w 0x9f41418a771502 0x29dc342860694c7 0x18ba342ca630abe 0x1a142c94a778b96) (w 0x268228ec51d14c6 0x15742a883a308b2 0x1bcc041887e8d0b 0x2bc434e817d10ff)) (q (w 0x12944cd87410d76 0x1cec4a7849b095e 0x192c32787490e9a 0x28bc3a44a638c9a) (w 0x69428e86f30d3a 0x21fe43f87408a3b 0x1a72557c0d308a9 0x8bc540828510fe)))) (q (q (q (w 0x1cec32a87490b26 0x18ac2e785fd0a3a 0x1aec1ee83f90c62 0x12bc252855315ae) (w 0x5f4255894f0936 0x1cfc531874f09aa 0x1a144be451d8092 0x10f453246858aa6)) (q (w 0x12642b689a10e82 0x1cec3a48685073a 0x14743a686530ca2 0x298c3a7863709aa) (w 0x2b5a28ec0490e7e 0x253c24d84a507ee 0x1a14328874890ff 0xf442a9887f0e9a))) (q (q (w 0x1cfc531874f0a3a 0x15c43a4451d8092 0x12942a9888c8d0b 0x1474255894f0936) (w 0x298e211894e90ff 0x21fc3a686510d09 0x133c28ec0490a3a 0x1bcc0758a5a8d0b)) (q (w 0x1aec0418abb0e82 0x134c0be81a30de6 0x1cec4b384390d3a 0x1d3c326864f0e92) (w 0x1a1439f851d0092 0x2996190860a90ff 0x10ec564ca011525 0x2ce626981a507a6))))) (q (q (q (q (w 0xc4439c80e914b5 0x5f43428b390c16 0x1bcc04181a30d76 0x1cec0d2869d0e7e) (w 0x21fc26987490caa 0x11ca52dc0490a3a 0x10f415d8a811646 0x1d144d0860d0756)) (q (w 0x23c43a0855f0b1e 0x2aec55b8a0d0c5e 0x259c21784350b9a 0x12431b887f14b6) (w 0x1836342873f0a3a 0x20c0d18b610d75 0x1cec28e84d30de6 0x10e434e873f0ca6))) (q (q (w 0x1d3434286510e92 0x259c52680490c1a 0x18343a686510e92 0x183628e80490d0a) (w 0x19343a78abd1589 0x20b4213842b0e92 0x1d22342c4cf0846 0x1a143a68651121e)) (q (w 0x126024851d0c1a 0x2a0228ec2330c59 0x27dc3a5460d8692 0x21fe22f85d68d0b) (w 0xb043034a0d8c0e 0x190431d8622949b 0x209255dc33f14b7 0x7d41454abd868e)))) (q (q (q (w 0x2ce6096816e9647 0x2d8601580cd0361 0xce25b2c3bd0905 0x82c1204b678432) (w 0x2dae24e848296d3 0xcf25b6c3030ec5 0x18443134b6f8436 0x2dc612e837a8c4f)) (q (w 0x2dce19c82b50679 0x2dd6008800f1079 0x2dd25bbc14d0671 0x11642d54b758016) (w 0xad43174b7988be 0x2df61f5813c96f7 0x2dfe25e80d1096d 0x5a5c0c29f0669))) (q (q (w 0x10b426a4017898e 0xd6c18c838c9707 0x29d613d8a74970b 0x725c3c2a7066d) (w 0x2e2605a820707b2 0x8bc5c5c2330c61 0x20f44008b28971b 0xa7c2e385ac971f)) (q (w 0xd2c1a48b749723 0xce406783349727 0x2e5e2ba875c972b 0x2e6618c831f16e9) (w 0x4c609882030095 0x25e1de8097082d 0x13025cdc1c90485 0x2c8449a4b9d8192)))))) (q (q (q (q (q (w 0xae41544b21926e 0x2e8615a8366973f 0xb7419e4ba3845e 0x2e9e06581b4974b) (w 0x12045d4c3cb0789 0x2eb62278bab890a 0x16ca5d7c44d0b65 0x2ec622685ab0572)) (q (w 0x2b8a5d9c2231191 0x7841734bb58432 0xe1c1be83e4976f 0x252422c84829773) (w 0xf7429a4bbb877a 0xcf41a482a8977b 0xedc1d14bbf8672 0xb54105892a9783))) (q (q (w 0x1964304492b847e 0x199e333865a9787 0x2c825e2c25d1491 0x73c27a4bc79632) (w 0x2f2613e8b3289eb 0x2f2e1ea83cd0905 0x264c15d8383064d 0x2b2c2d043278c12)) (q (w 0x18fc321864705a2 0x12040148ba89597 0x9741204ba9890a 0x2f3e2eb8606979b) (w 0x14ca56ccad9066d 0x8cc2b4453387ba 0x2f4e1a189a497a3 0x12ea5eac3030d89)))) (q (q (q (w 0x20b426b4aa39546 0x2f6603e824297af 0xdea46ac0ed11a9 0x158c3184bdb84b6) (w 0x134c53184d497bb 0x18fc321872097bf 0x2f8e1e583c697c3 0x1f9632386390fc9)) (q (w 0x1be036806f1191 0x190c464c4dd0b3d 0x170c4db4be58c7e 0x2fa619784bc97cf) (w 0x16b431585390c5e 0x23c34c4beb8b86 0x2043514bed810a 0x20ca5f7cbed0df6))) (q (q (w 0xdbc37a4bf18936 0x23c0bc4bf386e6 0x11b25fbc0e917eb 0x13525fcc0f70bda) (w 0x19543e34bfb82fa 0x2ffe22685aa97fb 0x1bda600c25d0ed1 0x1a12601c769011e)) (q (w 0xdb43f0468586e6 0x2c3444c0586e6 0x9ac0054c07801e 0x9ac6034c0984e2) (w 0x9ac3934c0b84e2 0x2c33f4c0d84e2 0xdc4607c011001e 0xc641878c1196ea))))) (q (q (q (q (w 0x15f40f54c13863e 0x68c48641eb84a2 0x53c33f4c139826 0x305e2bf89a0982b) (w 0x302400780110cfd 0xc3c1358b7506e2 0x304e609831f0632 0x304c5f9cbf313a5)) (q (w 0xdb43364c13861e 0x24cc380466d8fea 0x30660a7833c8feb 0xa8c38388cd0bed) (w 0x306e38486450c76 0x3076322863b0bed 0x16d446685ad0e0d 0x1c242868c1b183a))) (q (q (w 0x306c1ab89269837 0x231c38087050a1a 0x1c24607857d0ae6 0x224417586450c76) (w 0x19b418983170612 0x444114c1f9826 0x84c10c800b1843 0x191431d89329847)) (q (w 0x30942be876e984b 0x224418b877705d6 0x304c60f836d0cda 0x30a62be8890984f) (w 0xa43fb8a370ed5 0x1dc4411856309ba 0x30142bc80610c5a 0x1dbc286851d04a2)))) (q (q (q (w 0x1dd461385b51852 0xce415182d70e4e 0x1ddc3228335172a 0xc241898c23062e) (w 0x307c1b688910cda 0x3c610451d9826 0x15cc3b94c058016 0x22441ab851d1843)) (q (w 0xc4c60f836d180a 0x1476609866d0612 0x309e0ef80fd05d1 0x30ae2d689a31005) (w 0x16d42db89b70ee9 0x231c3b78773184a 0x14743bc857d0ae6 0xc5c60f836d0eee))) (q (q (w 0x304c17588910cda 0x20961a288248a3b 0x304e3b783ab0ed5 0x2c4260fc2bb0669) (w 0x8b43184c2d86ae 0x2cb6596862a985f 0xacc60f4c31838e 0x7f40fb8250983f)) (q (w 0x174e31885d29867 0x2ea261ac6470815 0x231c2d64c378d0e 0x30ee5e585269873) (w 0x4c261ec03500dd 0x4c62418031093e 0x30fe26a83ff02dd 0x2a620c1df05d1))))))) (q (q (q (q (q (q (w 0x2502621c31b0642 0xaa419b4c4587f2 0x16dc3564c479182 0x18ec2fc4c498d62) (w 0x121c2fc4c4b8c8a 0x15b42b784e0989b 0x3146154833c989f 0x314e3ab836f0e81)) (q (w 0x102a62ac5c30c59 0x191c1d5841d010a 0x31661d5875498af 0x106e323841b0815) (w 0x316e20e8037014d 0x307a62ec3490719 0xafc3174c5f8492 0xe34389839098c3))) (q (q (w 0x318e35e851d0e27 0x319628e83910cd9 0x9c41358c5d181d 0x2fcc35a851d18ca) (w 0xdc46314c658cda 0x2fcc11d866d18ca 0x319606684ba98c7 0x319e41e83710cfd)) (q (w 0x31a61a48c1f0719 0x31ae3af83710e09 0x1c02636c3210721 0x15cc2be8c6b184a) (w 0x1c2417b8707119a 0x152452d4c6f8dea 0x2fcc11d871298e3 0x2fca639c3710cda)))) (q (q (q (w 0x121c2694c7598be 0xe3c63a8c7298ef 0x2042639c66d0692 0x1d8461c8c75865e) (w 0x1d6c61285b50b6e 0x31b43b182eb0afa 0xe3c5c9857318d6 0x1c4c1b88bf30cda)) (q (w 0xdc43368bf30476 0x1d941a7838e8e27 0x1c4e1b8866d0e26 0x1c4c13582711821) (w 0x1c4e3368bf318e6 0x31ce1a48c610719 0x30441a48c5f0719 0x2fcc336826b04e2))) (q (q (w 0x12044f1810698bf 0x31ee28684f298f3 0x1c0a63ec7011132 0x32063808c7f8aea) (w 0x31bc4638c751855 0xd3c1a48c0f18da 0x317c1c783910696 0x2fcc631866d0e26)) (q (w 0x317e04a82508e27 0xe8a631c27303ae 0x303a637c431086e 0x2872137c27504de) (w 0x31d6303860907aa 0x175c22f839f143d 0x12442a64a1f98ea 0x1c1a641c30505fa))))) (q (q (q (q (w 0x19c19b4c858b42 0x321e15c82c11362 0x322613f8285181d 0xe2a645c35916ed) (w 0x15bc2934c8d869e 0xd4c3164c8f8b26 0xc846464c918b9e 0x32561ac81a69927)) (q (w 0x167a64bc967099d 0x15cc4484c999132 0xd640d384d49937 0x164c3188a931912) (w 0x253c257842f0aba 0x173464b4c898a3e 0x303c6448993193b 0x15443164c899616))) (q (q (w 0x17f44d9894e993f 0x328e2ae894e9943 0xa5c159885f17e5 0x329e0a684ba994b) (w 0x1b52278c5e309e1 0x14a2654c343029a 0x14a6301820507aa 0x32ae2be8bf30c91)) (q (w 0x253c25282a31119 0x1bd438482e313e2 0x38c17582f5060a 0x198c01a8119023e) (w 0x1bbc0ad8347068a 0x1ad40be84cf090e 0x130c21086830346 0xfd437c819d0daa)))) (q (q (q (w 0x1a6420e86fb0dfe 0x188c20c84d5034a 0x187430b864d0152 0xd40ae81590c3e) (w 0x20cc32441198e0a 0x13541c684230a3a 0x68c4d784af1036 0xdc054411f893a)) (q (w 0x46433186830842 0xd1c1a2811f0d6a 0x13140ac84c302ba 0x193437f86f90dde) (w 0x2a630b833f0e0a 0x2bc0cc805f00f5 0x4661ce83cf0166 0xb8208fc3111665))) (q (q (w 0x15ec29241598622 0x123435e415b8ae2 0xc44305415d8ec6 0xfd6186839085eb) (w 0xe8421d442184e2 0xae41704617873e 0x32b6466859e911b 0x1c02657c1030cfd)) (q (w 0xf344f64cb18afa 0xd841c54cb388fa 0x9f46074cb584d6 0xc6c6074cb78506) (w 0x15d43804cb98642 0x32f632589329977 0x285a65fc3710e05 0xc8c4f54a1782fe)))))) (q (q (q (q (q (w 0xce410c8ba69983 0xda43b54cc3866e 0xe9c28a4cc58eae 0x26c2273c4e70726) (w 0x9f45ba45158436 0x250426b4cc78506 0x259c637828a9993 0x333604787549997)) (q (w 0x1642667c5d10745 0x26453845918466 0x29c61878b988133 0x2caa5c2c1951709) (w 0x443934b2b8866 0x189632586248e4f 0x2fe2313c64d0c4d 0x4146204b998992))) (q (q (w 0x2a562648a9497f3 0x2f1255cc6131571 0xdac5e64bc586d2 0x30de0128c36979b) (w 0x139a60bc579182d 0x192c4ce44e78756 0x334632686209883 0x2a72517c4cb145d)) (q (w 0x13a42a64a9d8992 0x15361b5824089d3 0x2afa524c3691491 0xea420d4cd38992) (w 0x33562638ab28837 0x1fca5b1c4a516c5 0x19345e14cd786d6 0x27c00380a09787)))) (q (q (q (w 0x42c004810c813f 0x42e1b88a948143 0x2ed2086c6511571 0x19545e24ab9801a) (w 0x2f1615a8ca4976b 0x2a72620c60f1881 0x18445204ca58bbe 0x336e2f189e899b3)) (q (w 0x335a593c21b164d 0x17a400b4cd78caa 0x33762f289e8802f 0x272a66fc22d0ad1) (w 0x15fc3ad87550bd2 0xd242ec4ce18afa 0x17642d64ce3869e 0x945584ce59346))) (q (q (w 0x339e17588aa9563 0xe2a674c8ad0715 0x253c5254ceb860e 0xc341838a8099db) (w 0x1e641d587b899df 0x33ce01282e699e3 0x31d267ac1e118e9 0x11dc0844cf783b6)) (q (w 0x191c32289ca99f3 0x33f60d2869899f7 0x940844cff883a 0x1ee428687cc9a03) (w 0x341628285ac9a07 0x1c22683c60b0eed 0xae41714d098a1a 0x14343e44d0b8c0e))))) (q (q (q (q (w 0x443404d0d8f6a 0x9c41358c09001e 0x1a42687c76f060e 0x3446005800f0022) (w 0x7f413583070622 0x1e8c2db87a69a27 0x345e22d84809a2b 0xcd268cc0c9020d)) (q (w 0x9f408f4d1b85ae 0x181c22f89be9a3b 0x324c28f868b05ea 0x2f1415187270506) (w 0x15cc5f98d1d0622 0x26644bf8cf89a3f 0x49c2eb8c4f0ada 0xe4417a860708be))) (q (q (w 0x1a2c1a48311191a 0x32dc1b98a8099f3 0x348e06483369a43 0x33e4141856f03d1) (w 0xb8c170802b15fa 0x15cc5f983111a3e 0x347e1b9867e99f3 0xc1c451821d164e)) (q (w 0x1cb419b4b2797e6 0xd240e288a31a4b 0x347e68f870e9a4f 0x7a40848b271a4d) (w 0x348c170802b0386 0xd245f9830705c6 0xb12593c573178a 0x347c5938121190e)))) (q (q (q (w 0xb8c1708d230056 0xc1c1a4838d178a 0x2422090c57317e6 0x40417142c58506) (w 0x9f41418d209213 0xb9a593c1210ae6 0xdcc6074bc594d6 0xc34690ccef190f)) (q (w 0x15cc5f98391153e 0x2fca694cb270242 0x348609085731a42 0x30aa695c6850669) (w 0x321c5404d2d8546 0x33940ed84e0990f 0x34c615188df1a5f 0x191432089dd0b3d))) (q (q (w 0x1c04466889913bb 0x323467c8bf30e0e 0x1d2a699c573164e 0x1d142db84dd13ba) (w 0x1d343a3874f0e96 0x33e45f98d3306e6 0x15bc2b98b27191a 0x190431d88e893bb)) (q (w 0xb8c4a58a6a91d3 0xeac146843d0e82 0x190427b859f0b3a 0x1cfc2db84dd0c8a) (w 0x1d1c3a7874b0e8a 0x11f24a5c5710e9a 0xeac21e86fd099a 0x164c27b859d074a)))))))) (q (q (q (q (q (q (q (w 0x1bec466889911d2 0xdcc38587070e02 0x7ec0ed85711296 0x191432089dd0392) (w 0xcfc6468cf917e6 0x15cc6948b270716 0x1c041b9874491d3 0x1c2c1b9874e9297)) (q (w 0x123451886b493bb 0x23a62b688e89a67 0x2fcc474856d1a61 0x2c9c646812119f2) (w 0x15cc5998c870ae6 0x2cc2090cb270242 0x32b2474c55f0ba6 0xa3415187071132))) (q (q (w 0x1914320822d066a 0x10bc45a89a0990f 0x164a45ac6450c82 0x226446688b51196) (w 0x18ec6438d2d0e0e 0x138438482eb0c8a 0x15bc4a58cf90ada 0xe0c1868d210ae2)) (q (w 0x15cc5f98b270242 0x18c245acd2906e6 0xe0c45a88cb8abe 0x4841868d211a52) (w 0x133a45ac57317e6 0x259c2c98c8f07aa 0xc34593863b163a 0x15cc45a8bf30242)))) (q (q (q (w 0x23244a54b2799f2 0xa3434285b70ade 0x157c19a874713ba 0x1d34593822d0aaa) (w 0xc3469088b50de6 0x33e469481210706 0x1914320857317e6 0x18ec6268a008243)) (q (w 0x24cc4a545558c8a 0x18ec2aa85650aea 0x22d609087490c8a 0x1e427183e70a89) (w 0x2bec11c81510aea 0x2a9a593c34b042e 0x18ec2fc85f70922 0x321e1a28aa78c8a))) (q (q (w 0x188431184c3098a 0x22d459387470a92 0x4843a486410b2a 0x1cf43a1870d13ba) (w 0x2fcc67782210c76 0x6940ce86d9070e 0x136c4588746916b 0xcd4615820b042e)) (q (w 0x22d4458c74b0d0a 0x277409087490c82 0x33bc1a585f10de6 0x31dc2fc48b597e6) (w 0x22d6322863b116a 0x204425981511789 0x2a040fa897b09a6 0xe441c6822f0692))))) (q (q (q (q (w 0x17c431d8b1d17e6 0x2c941714b278222 0x29ae5e28a6b03b2 0xcc1d880710735) (w 0x20c053840b014a 0x1d142bd873f083a 0x191c32285f70a1a 0x18ec39e87430de6)) (q (w 0x14241e780448067 0x139460e850b0412 0x1c60ed88df0aea 0x1c0388cbd1295) (w 0x2ccc1a48a8114d6 0x1d0401982530716 0x312c2468491091e 0x6740d286d90d3a))) (q (q (w 0x4843a48645164e 0x22d40888bf313ba 0x26bc5118ad68067 0x7fc46f80c1093a) (w 0xd241a68a8103ea 0x28c41c8838d045e 0x1c631d8b1d0a3a 0xe341c7827b19dd)) (q (w 0x5fc34e86d9069a 0x1aec019817d030a 0xce3798bf300e2 0x1c62bd8ab30e7d) (w 0x126c292874101d6 0x181c6768a4b073a 0x25dc151813f0bae 0x18ec58e864710a2)))) (q (q (q (w 0x7040e288750d76 0xc441a5838d02fa 0x89c13d869d0737 0x80446f8bce8763) (w 0xe3245ac1c303ea 0x2a041458349034a 0x18ec58e83b1116a 0x115425d43b18622)) (q (w 0xb84150832f1447 0x181c52581fb0936 0xc4431d8b1d0bae 0x12ac4224b258692) (w 0x2a0459288df0aa6 0xec4345811f0692 0x31ec4a543b18622 0x33940e481db09b6))) (q (q (w 0x2fcc32282a311be 0x5443874b278e9a 0x123467d4bc58192 0x8745358741179f) (w 0xb8c0718bc5067a 0x26342b58544978b 0xcb4387856b87de 0x1cfc5e282a1065e)) (q (w 0x76c27181d90aee 0x1d2419f8c710e8e 0x2fcc4ee81db1296 0xcbc2b54bc58e9a) (w 0x29ae53582e1043a 0x1d0424680eb1395 0x19142bb873f14d6 0x1d1a4e5c74d0c8e)))))) (q (q (q (q (q (w 0x252c27189cb18e2 0x1bcc4ee874917e6 0x28643a349cb867e 0x29ae320863b0aea) (w 0x1aec5938bc51396 0xcfc1a481a31502 0x1d241c58b330722 0xec43a6803305d6)) (q (w 0x4845f989dd0de6 0x1d2419f8a6a9397 0x20c5234a6b8242 0x139439f8509083a) (w 0x80446f85750af6 0x2fcc379864703ea 0xb9c0718070948f 0x4fc5f986f30c8e))) (q (q (w 0x78c0a88d1e80e3 0x2fcc4bb8b9500e2 0xe340d2869d02fa 0x1a74523828b044e) (w 0x1d24535838d034a 0x121c51540718242 0x28c41c6834d0182 0x28aa060c63b163a)) (q (w 0x1c44a5838518ee 0x1d3401982eb1396 0x2fcc4ee86f30762 0x188a523c1210e92) (w 0x28ac6418491157a 0x190431d84c3098a 0x123c6414a6b85fa 0x190431d86211456)))) (q (q (q (w 0x67436c8a6b94d6 0x30435d8a47071a 0x1c340e181ef03fe 0x1d244a5873d0e86) (w 0xcc17589cb00e2 0x2fcc37983b10e9a 0x29aa060c9dd0242 0x68c36c86bb060a)) (q (w 0x1c34060854f033a 0x1c44a5873d0e86 0x1d3401982eb1396 0x2fcc4ee86f30762) (w 0x1c605181210e92 0x30659a81f511bd 0xa0413d860d0719 0x272c038869d034a))) (q (q (w 0xec43a6803305d6 0xce379812117e6 0x1c65408cef18b9 0x33ba182c28104f6) (w 0xec61c8838f0696 0x34aa182c1a5060a 0xe043a682270b6e 0x1d2a306c31119de)) (q (w 0x22d446f874d0b6e 0xec4306854f03ea 0xa2c113839a8763 0x1a742db874d116a) (w 0x2c7418283b1070e 0x19c5b0439b8c76 0x16bc1718335066e 0xe6c3a5868511be))))) (q (q (q (q (w 0xec42da8387070a 0xe6e31d8b1d060a 0x2fcc46f8cf7164d 0x16dc3a6460d8e92) (w 0x2a04306874b164a 0x16d41c58b330692 0x277437980330736 0x22c21cdc12117e6)) (q (w 0x33bc1c1874d0b6e 0xc141d8839b0622 0x27743798b1d0066 0x190431d8bf30e92) (w 0x231c69640338242 0x16dc60343058622 0x3c00886911042 0x3ac0b9439b8016))) (q (q (w 0x10f45d487a50763 0x4fc14684dd0b46 0x9419a87b70f7e 0x15e42bf897700fa) (w 0x19040ef82510afa 0xd2c13586470c8a 0x1e411c460d8426 0x84c4bb40798aca)) (q (w 0x22c668d82508d0b 0x183436848b580c2 0x147446685b70c1b 0xf8433e494b8622) (w 0x5cc20480e507be 0x1b3c2e0841b083a 0x1ed435687bd0f2a 0x1c1c3c2872f0f92)))) (q (q (q (w 0x27400a894b0f86 0x191c2be85790afe 0x1f4275851d0242 0x9ac1a582131162) (w 0xc1c188830d0736 0x4fc1c781a502fa 0xd2c1098685116a 0xc34182839b04d6)) (q (w 0xf7e01983070622 0x6e41338035014d 0x1e420d83f30ce6 0x10742be85790f72) (w 0x16e42dd857f0f32 0x1e243e586d30d62 0xf7c3e387cd0e6a 0x1a1445a88b100fa))) (q (q (w 0xe3c0be819d034a 0x884135834b0426 0x147409084eb0736 0xc141868311060e) (w 0x313426740358066 0x18ec2aa823907fe 0x183438443df8c8a 0x9ac1c7817d07be)) (q (w 0x17da1efc34b0426 0xf7c3e187c91a1a 0x2742be857900f2 0xbac09086450c76) (w 0xd418283110a3a 0x84c34288b51162 0x9ac1c781a5033a 0xcc2bf834b0066))))))) (q (q (q (q (q (q (w 0x1a04612868c860b 0x2c00780110d22 0x3c00881b687bf 0x15f41ef43e18016) (w 0xc441868035060a 0xcc09082eb060e 0xd614b87268067 0x3c182c0110361)) (q (w 0x13ae1358b3287bf 0x1e522aac45b0bad 0x168a2dcc6ad083a 0x16dc3e145c189ba) (w 0x91c1c5460d8f8e 0x1a461a488a30d0b 0x23224a5ccbf0eb9 0x83a4e5c6450c82))) (q (q (w 0xdc436d49dd8446 0x6743364a478daa 0x15fc3aa4a6b8e26 0x2c960ce8a46957b) (w 0x2c9e3368713068e 0x2c963898b250cd9 0xce425e820b0a65 0xeac2394bc58c82)) (q (w 0x1c042bf80ed0df6 0x1914226857d0dfa 0x68c35a8bf30c8e 0x1c4c21e86f50cda) (w 0x1914320828d190a 0x1c22625c43d0c3a 0x31ac1758c43154e 0x13141a28b270242)))) (q (q (q (w 0x1bbc37c861d0986 0x2c940d186b50dfe 0xe2a626c66d0e26 0x84c6268c778492) (w 0x19b45f98c4b066a 0x2f140a8814f18ce 0x312e19f861f1296 0x248e30f86411245)) (q (w 0x118c1fb882d07e1 0x2a415c82b7099e 0x8e215bc253181a 0x305c62683f907f6) (w 0x248c19a82b70716 0x1a6462584b707ba 0x19b40d2812117e6 0x2f140a8814f18ce))) (q (q (w 0xcfc30f87131296 0x8e462142b7964a 0xe841fc83fb1006 0x118e25a83f10b56) (w 0x12dc22683b10ead 0x1d54154808308c6 0xe2c2bf88c7183e 0x544389817d0c8e)) (q (w 0x118e19a8371029e 0x1374401c57d0eb5 0x303414f87610b3e 0x190419a828d08c6) (w 0x53c4a586150c8a 0x68c35e81a50d3e 0x133a231c3710e26 0x1d8a491c3e3129e))))) (q (q (q (q (w 0xe2c1758c43154e 0x1af423182130492 0xdc43a987110eb2 0x5440a78c67056e) (w 0x4846358bf3178a 0x13141a28b27067e 0x187c30e81570986 0x1c4c4a5866d0346)) (q (w 0x55e5f98579164a 0xade3b085b70ec5 0xadc1b888cd0e0d 0x118e2bc8bf2868b) (w 0xd1230ec57f17e5 0x34c19b43458c2a 0xc84138838a8c3f 0x1d541b886fa954f))) (q (q (w 0x2c9e0ae8756964b 0xe1c65c821300f1 0x15e445b894a80f3 0x48463586410c76) (w 0x16d43368bf302ae 0x10741b8869e916f 0x484635871319fe 0x20c1d84bc58cda)) (q (w 0xdc434f86bd0eae 0x18ec31043b18c8e 0x252a625c1570c82 0x1822626c5490af2) (w 0x32ac2924c7b9362 0x18ec30486070956 0x48432386450c82 0x320e3368bf3154e)))) (q (q (q (w 0x1bf43808899146d 0x16d46414a378c8a 0x55c320863b0c42 0xcfc0908c6b189a) (w 0x11ca642c66d17e6 0x1c042d583ab087a 0x1bf4076857d118e 0xaa41d886b50dea)) (q (w 0x16d419a8b95027e 0x3044625821312ee 0x191c3228c850636 0x31ac62681a302fa) (w 0x2fcc19f8aa70242 0xec63368713034a 0x18142be8b370a49 0x2c941d8849b116e))) (q (q (w 0x2fcc19f8aa70242 0x84c58843b18cda 0xec245bcbf31822 0x1d6a1d8cbf30afe) (w 0x2f3a59bc70106e2 0x1bd438486fd01da 0x3ac6704c4b8d6a 0x2fcc3238757164e)) (q (w 0x19b40d183710d7a 0x231c5ff4c858e26 0x32165f98c851957 0x16ac642844d1895) (w 0x68c2be88c7166e 0x1c4c5f9857f164a 0xec42da83450cda 0x190431d8c4d0c42)))))) (q (q (q (q (q (w 0x19b40908c6b17e6 0x15fc592415782ae 0x31ac6268bf28763 0x2f12626c66d0242) (w 0x2f163368713034a 0x226426e83710ec1 0x55c3134c859296 0x48463584631296)) (q (w 0xd345bb4cad8cda 0x1ba65ec66d16ef 0x5840af80d501ae 0x11344ef86fc81ab) (w 0x34c2be8bbf166e 0xcf425e84bb07ba 0x2f143368bf30c8e 0xd120afc61d164a))) (q (q (w 0x188c2318a3713e2 0x55c31d861d164a 0x5a0b0cc4d0c82 0x16545ff86fd0756) (w 0x18ec31185b502c2 0x2f1462681570c82 0x130c377861d164a 0x1be465e8a47195a)) (q (w 0x5e23184ed09c2 0x1bf407684e708e1 0x1434288870913e2 0x31ac3238645002e) (w 0x1bd430e8b250242 0x68c35a84c3098a 0x19b465e8a47195a 0x133c2438cb10e26)))) (q (q (q (w 0xe0c03c401797e6 0x1e61d183d30c16 0x1e41ce86591269 0x18ec2be8b371896) (w 0x55c5f986150c82 0x68c5928463189a 0x185c266815f02a2 0x1c4c65e81a5002e)) (q (w 0x1e633681210c3a 0x30720b0c44d13c5 0xd14384850d05ee 0x1bd4336812118d6) (w 0x15f459b8bc7068b 0x19b40908bf30c2a 0x133430b807902c2 0x53c0a88c67002e))) (q (q (w 0x69430e812102be 0x1c4c33681a30d6a 0x1a7c0418c34802f 0xeac401407986e2) (w 0x2f145f9875700f2 0x2c943368713034a 0x1e600b83710c3a 0x57e0a181410cc1)) (q (w 0x126c3b08aad0ec5 0x1214241844d090e 0x1a0c0af817301c6 0x191c1d283a9075e) (w 0x1c440908c6b02fa 0x69434f80830eb2 0x131430e8b250e26 0x1e42be8b370986))))) (q (w 0x1d4c3368cbd148e 0x102c5f9801706e2 0x1a7c0418bc50c8e 0x18745928713034a) (w 0x189c00b83710cda 0x55c336812118d6 0xbc4631296 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,100066967658559),(14,515043509127709532471063355532),(25,9298028309594803527726),(26,100617327837352),(36,95663820357678),(42,1067481768373346442),(55,16616688715103144019930474951534026758),(56,58337423088457739813519406),(63,3800452661534907310087),(75,7933036814230610911367),(76,932325396946477102),(79,113261375783055),(80,117659959230615),(84,39881241634314106126985095312249692177),(88,918844286824349742),(93,1139547609419415733),(96,8966153548904489427118),(106,1115162494804906071278595680189183790239850502),(108,136127569817955574348880391086603411529738),(133,391843406298734606),(134,4612231017211802509404),(138,15620234283016632912183898308027228174),(140,4219238909606520932819894937985166),(143,1121502422369697965),(144,16174817343),(152,5050852365374812762992500056113287),(158,8929282596899229655242),(171,100063947251773),(172,1121502422369714342),(173,128106997809320),(174,9150404799260976144438),(175,123615100178952994481725446),(176,133605160050823),(212,80273610948643),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,14905419600110310195234),(221,92918531571846),(222,95117554827398),(223,99515601338502),(227,136355885244595),(232,10846928735012546469894),(233,10847144912192706764806),(242,574474002033400409435051335854),(243,1035927981531660455),(244,1035923583082487942),(245,55012618834602977764950150),(246,1035927981531652230),(263,247603725590029681966163705866),(264,1342130966025822218),(271,1053937981860438154),(311,1085466478122491934),(329,1378131176279400466),(330,1378164161628233746),(340,1089971177462849682),(347,9150675031733708955702),(354,1085473625686335657),(378,1121523865061171383),(386,6641602578041531351174),(403,75264635255000071962632344),(418,614091406212813150827810373657),(461,76171477310752275358351477),(472,100067302817855),(495,810742502202335366),(496,124806650757288),(498,12885680192),(506,869295345208991904),(515,1040449725516685447),(519,8486475169637701632200),(521,9150449853405299318936),(525,3800385103691132313614),(528,869295345141883040),(530,116562259992721),(532,3800308532600855978026),(545,1522279351851835410),(586,136903762043084),(587,119311441690777),(596,136903761952921),(624,15705358563),(625,16242229475),(626,16242262243),(628,2535581007851665260734022372622370),(629,106115221545133),(632,517971138665267270),(634,4353900032386247614511),(650,134705946468527),(654,12416393279),(660,131957033476281),(665,914297801814138922),(678,292760367212609550),(679,72542670448848202592682128),(681,133604085973038),(682,1135041812513841332),(693,623994324019996159028325728395),(712,130307833077937),(716,4538425991329451671570),(732,8929151952371149840465),(736,36876591447820373215297586),(745,9150688575525389566132),(759,123314861355260900778098742),(774,9298249016208954138736),(779,1080981022584717456),(783,116011094458515),(786,563016481593065532),(787,563012083009683516),(811,14351864145614343323654),(813,14315123789751604543522),(814,3210012709596625584153),(815,14942159955973048975366),(816,15089733908562725388294),(817,15089887040847405711394),(819,11031603344631304355874),(820,9298028306845622304814),(821,3219763),(822,12886392895),(824,3350823),(825,14942313105852063088706),(826,80273610948675),(827,963869287847886934),(828,11326598117525976858630),(829,80273610948709),(830,2028448957264014187361744988487686),(831,80273610948638),(832,1035908187906162790),(833,15052993570294320398402),(834,7121289990348647784615),(835,1040449725516931207),(836,1089951383434608754),(837,1121502422705299632),(838,1080944184179867760),(839,702641815480746012),(840,7121271975400785174695),(841,1053922586415644778),(845,1139516821013364889),(860,684627416971264024),(875,391843406298734618),(888,139104395927761),(903,783706608773414958),(905,12215124031),(907,36573806500493921026777110),(908,14497210571),(910,927821796849270862),(912,36876591452328371157786706),(913,1035923583082487945),(915,98968060395688),(916,1053955024693346458),(918,1053937981860438171),(920,1035943925054292115),(921,1080992019110232241),(923,1135006073687965820),(999,133605160050886),(1000,864786795631353905),(1001,64878166204483),(1002,119311240405195),(1003,4464621029227030569039),(1004,2287612463763440263185),(1005,38688024583651682209234961),(1006,4353895526037841174575),(1007,38689795484596856347164689),(1008,105558351282222),(1009,133606434857099),(1010,4464539943539661078553),(1011,3468280637427441385486),(1012,4722915988551550877758),(1013,55617340012309531570528354),(1014,15772303567),(1015,1121529914053157077),(1016,12617859099),(1017,38689795484596856347287584),(1018,569491108162146148960187121694),(1019,968386083359498375),(1020,136354878636151),(1021,1085473625417711761),(1022,136353804632183),(1023,136354878374007),(1024,133602676392070),(1025,100067303014454),(1026,4169256928722152669222),(1027,118211527385238),(1028,544997684231585830),(1029,4722911480553876947000),(1030,4612231016111619637304),(1031,28412044404924499361996814),(1032,1310874),(1033,1121523864993988761),(1034,1139547611231568050),(1035,4722659249833994616863),(1036,103914385932352),(1037,136353804115998),(1038,963850593868234838),(1039,1085473625417785504),(1040,1134987379708313724),(1041,864771402066083904),(1042,170157800514327138535910292742315400511517),(1043,13892845721),(1044,139101174341792),(1045,13893214362),(1046,14228791503),(1047,118211594543307),(1048,138552827412575),(1049,14362984543),(1050,69519986937908557633470598),(1051,119311240413344),(1052,1117005969500332110),(1053,117659958960158),(1054,819735405792378934),(1055,1139516820342284448),(1056,9150548936445525671993),(1057,1121530462063755417),(1058,9187573042176412975271),(1059,869298644347723900),(1060,119309226680439),(1061,136351656632350),(1062,1139547611231617208),(1063,12617859211),(1064,106115221569709),(1065,139101174382746),(1066,103366039658635),(1067,118761685434515),(1068,824241204979908742),(1069,1117025761380720704),(1070,1089988770453708864),(1071,1085473625686343855),(1072,1139547611231699122),(1073,138547123134494),(1074,136352327803005),(1075,136352327802910),(1076,1139547611097399480),(1077,1117010363989803073),(1078,1135022013384884302),(1079,1139547611231748312),(1080,136352327802993),(1081,9187528005075795230806),(1082,136902151168153),(1083,1085473625686253728),(1084,1139543209829310624),(1085,1135039057694302232),(1086,136904768676024),(1087,1135041812513890484),(1088,117659421892654),(1089,529900599445647248913774854158),(1090,113261375381550),(1091,14094557323),(1092,1135007723424800798),(1093,4722929497701970853950),(1094,1103483076057931942),(1095,9298212941231439749181),(1096,12886327359),(1097,136353267253343),(1098,136353804124255),(1099,64684615430580104554086422),(1100,1089999759597133854),(1101,116560246309013),(1102,216198623187427342),(1103,133055269232743),(1104,103366375415978),(1105,106115154485418),(1106,101167351906451),(1107,101167351931027),(1108,38690238458686994794610744),(1109,4611978786491785805853),(1110,1116994424628682904),(1111,38690090871222504845148185),(1112,56826339641450344322777230),(1113,7084382990303103352984),(1114,465521374342761220692191174795),(1115,8929070908473007734847),(1116,118211661627592),(1117,4094058539),(1118,6604483882421530288226),(1119,4464621029226829250616),(1120,12416622746),(1121,7896039728446677811286),(1122,8966171562752638926986),(1123,1859759),(1124,36876591452328371157786674),(1125,139104395690157),(1126,1135043453391888414),(1127,9150639008432972570679),(1128,914297801814138978),(1129,38690238206454624839532573),(1130,36574359866791184122036249),(1131,6530723898583773839392),(1132,6604465837232668205078),(1133,6973445756352803045408),(1134,1116976274834137143),(1135,133603012305062),(1136,35667111987164711735386134),(1137,38690090871222504912248857),(1138,14094131339),(1139,3800308532600788828174),(1140,76473708765689468830515373),(1141,3800308532600855977998),(1142,34155954712645874974072846),(1143,38690090632502035633012768),(1144,139104597450987),(1145,864757652734271518),(1146,4169243409676597600270),(1147,14430060691),(1148,1117027414004408500),(1149,4353683833214512390169),(1150,16980082805),(1151,1720467),(1152,16980476085),(1153,1139547061408858324),(1154,7785075503138874343474),(1155,1103514963975757970),(1156,968375087236792473),(1157,6604465837232668205094),(1158,106114684657824),(1159,16175005903),(1160,129206710821018),(1161,53802881146522191408857120),(1162,1053940181017772170),(1163,65591900464948588764602508),(1164,4169392038360845123601),(1165,16980541633),(1166,14094573773),(1167,38690090871215907775381529),(1168,1080943079768596527),(1169,136903157997771),(1170,9039481123398356893752),(1171,76471494642924290768175160),(1172,9150449786876590481433),(1173,381321197699219745740507365398),(1174,134704738697416),(1175,119311441715403),(1176,968389382498779286),(1177,38690090871222506590363704),(1178,9187577558973267247304),(1179,9298280542513307254996),(1180,972895730905194646),(1181,133605092835482),(1182,6825826766117115674646),(1183,134704738697353),(1184,14564384972),(1185,118211594215559),(1186,936862535503896711),(1187,936862535705477262),(1188,968389382498336903),(1189,128655075131455),(1190,972895731240755350),(1191,16711885004),(1192,12013748371),(1193,1121515066820534441),(1194,64986847079175384900698247),(1195,8486326530506415587462),(1196,972895731106586831),(1197,9039481123398356762680),(1198,601702334265841999153923293240),(1199,106115020226720),(1200,8855306449626147848336),(1201,1135043461982617789),(1202,74960522106096258303393944),(1203,16174973137),(1204,133602945056918),(1205,1117010369090683032),(1206,76473413581742299393097900),(1207,4169243409676329164814),(1208,529881862313000388621442007054),(1209,14228742304),(1210,133602945089690),(1211,106114483306650),(1212,106115221528736),(1213,1646752),(1214,1139547061408858329),(1215,128657021845651),(1216,136905506873549),(1217,16174997664),(1218,139104933011692),(1219,954875282531164297),(1220,977398780709625990),(1221,133605160050838),(1222,15772262554),(1223,16309199002),(1224,553978492321464352),(1225,136905573990569),(1226,118211594494102),(1227,6715398548333900587023),(1228,133605831098551),(1229,13758898321),(1230,4722915988552356184126),(1231,36573252854964684002082833),(1232,128656954998988),(1233,133605831123122),(1234,4464404833902378024992),(1235,1080982672120594589),(1236,4501537040869876047934),(1237,563012083009732682),(1238,106115221397657),(1239,14564294809),(1240,16443154602),(1241,139104597450957),(1242,5756068777307792465944),(1243,134156727894199),(1244,28412671625748202878320657),(1245,28412671639259001760432145),(1246,100616455241875),(1247,1135041812513849533),(1248,1094503914349478027),(1249,869295894494970001),(1250,1049403591276380230),(1251,1035925232752582790),(1252,6973445789342178902124),(1253,4280162597888548397106),(1254,5718882510104550432793),(1255,824251651682672790),(1256,100616656593031),(1257,100067235586094),(1258,544997684231815238),(1259,13893116057),(1260,9187577559523492823249),(1261,69519654639778162639831086),(1262,247606445894493750965576155146),(1264,4538191809097435963421),(1265,118761685926023),(1266,139100905914431),(1267,6825871834553210798184),(1268,4722897970854774947902),(1269,106115490054297),(1270,8486475169637500305608),(1271,9187577558973267239112),(1272,16711868624),(1273,8486331036855090659496),(1274,5718914035301942026254),(1275,1094473127419174958),(1276,75263602093177718186983494),(1277,15906521293),(1278,614427),(1279,8006463455270622003256),(1280,15906570445),(1281,869295345343209638),(1282,4353823445353052389407),(1283,16174932128),(1284,950360688727310483),(1285,1121529913046130869),(1286,76171514204269013099806900),(1287,616566985978800279435137892556),(1288,1654867),(1289,1121502422369616022),(1290,106114818744474),(1291,28412044404923949471973401),(1292,38690238463189494776291388),(1293,15772303565),(1294,1080992019110232231),(1295,623997044361407791257462669479),(1296,1040450275608289415),(1297,1089988771796172946),(1298,9298276039463033012434),(1299,38688024583653881836445721),(1300,38690090632502035968401433),(1301,544999334170386520),(1302,9187514494833246453960),(1303,508950193568473105),(1304,95668317397055),(1305,14094516363),(1306,1040450275608510671),(1307,599233709661037610264454225950),(1308,38690090871222505986252825),(1309,316949224417054773988259717145),(1310,95668317331519),(1311,106115221553213),(1312,4612235522460697215038),(1313,4464404833902377828377),(1314,139104932561077),(1315,100066027626524),(1316,4722659247085215547417),(1317,1121530462130938039),(1318,1121523863249158325),(1319,1121523865061089449),(1320,869296444452053116),(1321,4353683833214512390166),(1322,2914864804417272758289),(1323,4612217506411644985406),(1324,4722915973707069898807),(1325,563013732343996476),(1326,139104060072091),(1327,127005270589486),(1328,945803754194862111),(1329,136903761993935),(1330,1121523865061171369),(1331,9335174029561080512725),(1332,38690090632502035968426009),(1333,12215099455),(1334,1139544862251368652),(1335,4353854988144777322518),(1336,869296444452053046),(1337,139104933011649),(1338,869289846577012881),(1339,139104529907893),(1340,12617728051),(1341,13758603409),(1342,1053937981860438159),(1343,12507189738243388162054),(1344,810743601982406702),(1345,4169387542459006984206),(1346,3210012709046534217745),(1347,3210012709046735552537),(1348,3210026236888182112281),(1349,828762948696940713),(1350,391858801005035551),(1351,1121502421899804825),(1352,914282406772072462),(1353,16980476097),(1354,3210012722241076453390),(1355,292182262275129492889269428249),(1356,132505245696204),(1357,7748024358212601110553),(1358,4464643538428000198681),(1359,132504104575136),(1360,16711852192),(1361,139102516641946),(1362,16980541597),(1363,1121502422705234089),(1364,118761685827607),(1365,14094573775),(1366,4612231017211802476632),(1367,1089988771796639923),(1368,118211594018951),(1369,28412671490639663965847569),(1370,698105774689484831),(1371,1139547610761756872),(1372,1089971177127100555),(1373,851249056835272767),(1374,100067302817846),(1375,28412966773653382231171086),(1376,1139547061408899277),(1377,9298280542513911234761),(1378,9335174029561348849864),(1379,76171514204260216671240372),(1380,139102718107841),(1381,616559425801557590876663201814),(1382,95668317429823),(1383,1139544311555875029),(1384,972895730301067417),(1385,1139544311555596466),(1386,1925259),(1387,133055269994698),(1388,9335106441478050889866),(1389,139101174317210),(1390,12617924765),(1391,1040450275608019079),(1392,1089975025887764626),(1393,1089971176791556242),(1394,972895730502123655),(1395,968390481809039495),(1396,103365502804107),(1397,129205234016395),(1398,1121523865061171353),(1399,133056679297229),(1400,16174973088),(1401,1089988771796566162),(1402,8929278091650200658094),(1403,8633923001094430376107),(1404,1261643),(1405,129205569691802),(1406,9187564044322335940742),(1407,1139547061408637133),(1408,1139547610493149365),(1409,616564265785070719723181252782),(1410,16980467885),(1411,1053955576193826954),(1412,8929278091650200617164),(1413,16980582581),(1414,4219246330294658328979492876402824),(1415,139103993348301),(1416,1089974476131958954),(1417,76473598085222830704083124),(1418,16242270435),(1419,139104463184077),(1420,9298280542512233455817),(1421,1121523315305275561),(1422,117109666349102),(1423,136903627743435),(1424,623997044361407791259610415304),(1425,8855234388183685062800),(1426,113261912113215),(1427,9150548930945954291766),(1428,133605830836371),(1429,1085495067303846033),(1430,16980541613),(1431,133603280740506),(1432,1139544862318100653),(1433,106115221553325),(1434,8966153548904489402536),(1435,126456051843135),(1436,65591162523119250050326668),(1437,1139544861915447469),(1438,60453412252694212653424774),(1439,134705946730703),(1440,133055269953741),(1441,1121530462131069129),(1442,9335169527061300281544),(1443,9335169523761154588851),(1444,118210788769875),(1445,139101174382762),(1446,1121502422705299616),(1447,1094493471136735379),(1448,1121529913046376658),(1449,7969961822626478743731),(1450,133602072543379),(1451,14094409907),(1452,139104530219221),(1453,1121523315305160857),(1454,130306356682952),(1455,1080994218402029740),(1456,116009685147786),(1457,136905439781066),(1458,972895730904776839),(1459,103365838323851),(1460,770149624362426382),(1461,118210788794518),(1462,9150404751430072582169),(1463,129204563075226),(1464,38689795484596856615723040),(1465,12148097178),(1466,819754099772031030),(1467,12953403549),(1468,133605831155925),(1469,139104596959411),(1470,1090000317004300495),(1471,1654931),(1472,133603280724138),(1473,13892845713),(1474,106115020071065),(1475,133603280502931),(1476,70427603630808318149271692),(1477,139100838830253),(1478,16979992749),(1479,8966135533403448066102),(1480,136905506963637),(1481,869298644146520118),(1482,12617859219),(1483,127005807689782),(1484,396364601467789343),(1485,752135225852944398),(1486,115462278144147),(1487,1103514961828012178),(1488,9298023808193931870364),(1489,9298023808193931911324),(1490,824252201505603735),(1491,98416425255046),(1492,8486470663288824971407),(1493,8486470663288824971398),(1494,8486470661086043594886),(1495,133605831139506),(1496,133605831139509),(1497,16616688737389691836617105506075492358),(1498,4169256924873861890073),(1499,1040432681274695830),(1500,3752684056113453086895302924173344),(1501,968391031765778567),(1502,914297801746956330),(1503,8929093426470473384082),(1504,1040449725651321031),(1505,616559428347343403031527784508),(1508,132504104665261),(1509,128107534688406),(1510,508942495175229454),(1511,36573806464478319221088278),(1512,1080994218401956017),(1513,37783396267791063818960925),(1514,7895891077217273782329),(1515,118761484574880),(1516,644048834796052518),(1517,38688024583653881232490513),(1518,139101979771053),(1519,16711803040),(1520,4280162597888548659282),(1521,1035947225669755014),(1522,4280162597888548659250),(1523,1139547611231699127),(1524,13557538995),(1525,1139547611231772898),(1526,79170139185167),(1527,113259361722383),(1528,136903761969247),(1529,12215238719),(1530,28412671625756449282711574),(1531,232756605958232869567396569113),(1532,968374537145409671),(1533,1703969),(1534,1135039056150757441),(1535,134156727894231),(1536,7600923311624432263215),(1537,927847080649941007),(1538,864790096045736000),(1539,8929034874177625145458),(1540,869293696008708231),(1541,73147133340642768407642226),(1542,7121253958802984001682),(1543,98967590600734),(1544,819754099772031039),(1545,8486466149785069477952),(1546,85221413273630),(1547,14094532783),(1548,11946770579),(1549,5111781306690767320971970326495262),(1550,544999333566079032),(1551,12416622762),(1552,105564861235264),(1553,7084360468456138932288),(1554,4464634545523806167096),(1555,824256600088977543),(1556,15503720511),(1557,9298276039463032791218),(1558,9335142472474495918250),(1559,139100838797483),(1560,1139547059328016557),(1561,833262149740863630),(1563,7933045820878834753671),(1564,134156727500975),(1565,9150634525731381903510),(1566,136123913954110099019494177768791812939782),(1567,923341288442667156),(1568,563016481593081918),(1569,1121502422503882887),(1570,130306692276427),(1571,8929070910122409279634),(1572,9298248963432396005392),(1573,614082943732197445614600445982),(1574,100063947628607),(1575,1974499),(1576,8929043885775060680850),(1577,963870387493060671),(1578,1139547611231781052),(1579,34155954825249060871856145),(1580,7600878270131204579382),(1581,279798327856874156190974746638),(1582,106115221594272),(1583,6494042137350181625991),(1584,139100838895797),(1585,788223404620783751),(1586,10336002195),(1587,819735405792378943),(1588,106115020177568),(1589,131953610063935),(1590,1121502421899878560),(1591,14228791441),(1592,4612208498113751015484),(1593,139101174407328),(1594,9187577558973266985127),(1595,869298094524981419),(1596,7969961829223346929810),(1597,1121515066820567210),(1598,599233709660618783197971660830),(1599,15503015966),(1600,7114375198),(1601,9187577530382877638719),(1602,8929278074050698829887),(1603,766338323979527352156430409399806843810829106646050119705),(1604,1139547611097038878),(1605,16979935389),(1606,139101174431920),(1607,74962293209714411527602344),(1608,139104932954293),(1609,1139547607875846313),(1610,9334917296340142850192),(1611,16175005908),(1612,4908922516898681252892258490269726),(1613,16174809151),(1614,1139547611366039768),(1615,1139544862318485692),(1616,1139547611097538777),(1617,1139547611097571545),(1618,544983389170819097),(1619,1720477),(1620,698126666081738782),(1621,134156727804079),(1622,100063947489343),(1623,7932924193449306013726),(1624,11744886814),(1625,8597218685024632193230),(1626,1139516820946280621),(1627,1085473625149415454),(1628,1121502422503882782),(1629,15771418654),(1632,136902151209113),(1633,846772947549085830),(1634,963875885588070463),(1635,8892199938323725557814),(1636,118211460300960),(1637,7822360836893427728552),(1638,7600878243190485016591),(1639,1139545409590984885),(1640,4612235521361185701980),(1641,3210012709596625575950),(1642,26297051306314062910111761),(1643,508942495779250208),(1644,4612217505313006010430),(1645,4722884455657577889854),(1646,4722884455656973852734),(1647,1080994218401956011),(1649,1117027411990945981),(1650,9298276039463032750258),(1651,6825858292964244324381),(1652,74960522106096258035064984),(1653,869298094457921712),(1655,7121276478999942758446),(1656,9298194954321929101383),(1657,828762947891355783),(1658,75264635363083714307678375),(1661,3800425643785434161174),(1662,106113676853264),(1663,7121168354119737008158),(1664,963853893275631759),(1665,9298276032309361516649),(1666,1099011915244781735),(1667,8560262133286209257536),(1668,1116954837042126878),(1669,9187523484988258820246),(1670,9150675058121249792105),(1671,69520060747404500412448832),(1672,1116991675178483832),(1673,7121276479000144109688),(1674,9298249001915302977622),(1675,1103500670391722134),(1676,819740354534367366),(1678,1121528811319910573),(1681,103366039625875),(1682,8633923001094229033131),(1683,8633945521841614766254),(1686,9298276039463032791223),(1687,5111781311830583937523975525310631),(1688,623996742166819328860989325481),(1689,52594213549812592593592350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573632,get4 s2573632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x313432085330979 0x5c10d894b0416 0x3214298407997e6 0x15fc66a8b248753) (w 0x69434f8bf302fa 0x1af40758079027e 0x1bd4389866d0346 0x19045d783a8875f)) (q (w 0xccc4a5820b189a 0x1d5c2be84e1166e 0x5c10d8079075e 0x53425e407997e6) (w 0x32e41938c828753 0x13845ff83450936 0x3b437e857d166e 0x188c2da81a30d6a))) (q (q (w 0x19b438986410c76 0x86c1098c4d02ae 0x1e41b88bf3002e 0x19b40d18712875f) (w 0x32e43208bc288c7 0x31340ab812118d6 0xdc45f980170426 0x2ffa273c66d00f2)) (q (w 0x138461283450b6a 0xbdc37e857d166e 0x121c2738709091a 0x5c10d812118d6) (w 0x19b403c837117e6 0x6e41318224868b 0x1b406b80370ce6 0x267c06c811b023a)))) (q (q (q (w 0x31ac389817d05ee 0x31340ab866d0242 0x1bbc37c80170416 0xebc03c83710dfe) (w 0x253c2998402806f 0xdc38484e7099a 0x69434c8077068a 0x190465684c50986)) (q (w 0x8641058c4d0e26 0x86c10985671296 0x19b40908bf3002e 0x291c03c83710c2a) (w 0x118c35a401794d6 0x5e03c8371002e 0x326a01bc1510679 0xd5419c406d8242))) (q (q (w 0x4343834077806a 0x1de03b833c80f3 0xd206bcb150a89 0xcd206cc27b0502) (w 0xac171411b8546 0xb8a08ec2a311be 0x55e01581d9006a 0x303c01a830b05c1)) (q (w 0x18ec654837e844b 0x48427f8c74868b 0x234456b43af8c0e 0x129437e846d0b36) (w 0x191432085490936 0x121c07187070c8e 0x18b4385440398fe 0x18241ea85250806))))) (q (q (q (q (w 0x1b52201c7050b6a 0x94c1358acd0152 0x152431086231852 0x160c29285750e06) (w 0x8041ea86410c76 0x48413788908153 0xe34054869884df 0x14942be889101b2)) (q (w 0x18b4385826f0e0a 0x804112822f0466 0x2a630483d5052e 0xb9c05482330805) (w 0xc441c588df05c2 0x2a60e088910696 0x15e43048b53146d 0x84c117811b066a))) (q (q (w 0x100e2be857f0df6 0x142c16c8bcb146d 0x324030867e88c7 0x139e174833d004a) (w 0x231c30489b708c6 0xf3420182510af2 0x15f437d852507aa 0x142c05482130afe)) (q (w 0x6441bf40a98382 0xce434c833f04d2 0x84c31d80610122 0x28dc5a485a28807) (w 0xb64201867f0052 0x1ad4273828d0542 0xbac28e87071132 0x47c30389b70dee)))) (q (q (q (w 0x19041288579118e 0x1bec10987010c8a 0x127c4f744038afe 0x46c2bc8605146e) (w 0x2a43828403045e 0x100e2bf86fb0426 0x16d43168ca90e15 0x190431d837f0b3e)) (q (w 0x147435a81910c8a 0x137414686f705d6 0x2a430344638e0e 0x167c2da862d119a) (w 0x1c0414684dd08c6 0x15f419a83390e06 0x94c32286410af2 0x1a640e2826f0466))) (q (q (w 0x19b408d870704da 0x118e117821304d6 0x1bf2299c8910496 0x102c33f83ab186e) (w 0x1014323807d00c2 0x31d468484f28acf 0x159c12888b10392 0x167c2d185b5087a)) (q (w 0xce45ca8899051a 0x19143208579066a 0x46c38384ed0b06 0x84c336841d0a66) (w 0x226429845339122 0x159e38185490c82 0x8922cdc2bf0b59 0x8b45494225862a)))))) (q (q (q (q (q (w 0x18860e3862e8c3b 0xc1c607834b0c5d 0x15ec4e587008cb3 0x23e40d284cf0c2e) (w 0xe3c32c85b50baa 0x1c1c318828d0466 0x1c0c30e811b066a 0x303c1a583110242)) (q (w 0xc1c6078b05060e 0x48450085648cb3 0xe1c02e823891a3 0x234451084d30cfe) (w 0x123437e84870696 0x139460d87010bf2 0x1ad417586450c76 0x1c2409087050a3a))) (q (q (w 0x1c1c4668b9512ee 0x176188834b0236 0x18ec02e85750fe9 0x48438282eb0c8a) (w 0x46c38388cd0e12 0x1e202ec3110696 0x1c2c38484db1a5a 0xc4432085310e06)) (q (w 0x1c1438587030a92 0x190429840798242 0x8e609087050a92 0x1c1c4668c8714b5) (w 0x131411c84db1a5a 0x1e40ce86d50986 0x85c1c787030a92 0x1c2c02e820b044e)))) (q (q (q (w 0x303c110834b0cb2 0xc4418387050e12 0x1bfc37786f90242 0x17628e86b505d6) (w 0xd41128c2b0acd 0x18541058213049a 0x15cc38288c70af2 0x174448857d0e02)) (q (w 0x8964e4811a80f3 0x89211cc4e704a1 0x1c0c2a486410c76 0x8962b987050af2) (w 0xcd2273c5491575 0x1c1c44c84e7117a 0x1c143228641044a 0x1c042bc87030ae6))) (q (q (w 0xd12273c8910afa 0x25434c819104d2 0x118c12888b50cfe 0xcd419c8b9505ae) (w 0x1bdc28e86b505d6 0xd1644885730e0a 0x198c34183f3129d 0x100c302850f0a22)) (q (w 0x1bbc37c82d70152 0x1c1438088910dfe 0x54460a42218442 0x88419e823903be) (w 0x16f42df8345045e 0x139c2da89b70e0e 0x1e460f8c1b181e 0x231c2be87050e02))))) (q (q (q (q (w 0x17444882eb0ae6 0xd5c60740798c2a 0x14cc34c42218576 0x22c445a867f012a) (w 0x1c042b984630e0a 0x84c2be86fb0672 0xa8416b80350afe 0x1c2c110805d1122)) (q (w 0x3184607434580f2 0x8841a283350426 0x17444880790e16 0x1e65e786fc80bb) (w 0x306c31785b51839 0x1c0428688c705d6 0x1c1418a87090afa 0x17418688910ae6))) (q (q (w 0x1bf44828ba88443 0xb6438388990fae 0x8e4128828d0546 0x7f40fb86450c82) (w 0x1c042bf86fb0af2 0x1c1418a87090afa 0x17418688910ae6 0x1e45fc8cae8473)) (q (w 0x86419682e901c6 0x1c0437d82210472 0x2244384857d0afe 0x1740fb830d062a) (w 0xec202ec51d0d6a 0x1745f9851d1896 0x84c65c8cb100f3 0x88602e866d17e6)))) (q (q (q (w 0xca411cc5c30c5d 0x15f403c8b36868b 0x2e5415483450642 0x14741108c1f066a) (w 0x19b4389838317e6 0x1e602e80170e16 0x319c110c44d1561 0x2e5412882a900c2)) (q (w 0x2fcc60f8339066a 0x19b43898383070e 0x15a41fc893a868b 0x1c2c03c8c471526) (w 0x15cc3898383002e 0xec602e866d17e6 0x18bc3188b5f0ba9 0xccc15383b08807))) (q (q (w 0x2fcc28e88ad0436 0x231c5d743b180ba 0x1e41a283b117e6 0xafc20143b180ba) (w 0xd1410d862f0762 0x2fcc2b9851d115a 0x1c2c33687130706 0xd1603c805d002e)) (q (w 0xc6c45b85c31955 0x2fcc1a283210763 0x1c2c33687130706 0xd1603c805d002e) (w 0x1c4c1c183b117e5 0x17400b870b0cda 0x1e61a281f700f2 0x7dc03c8c610651))))))) (q (q (q (q (q (q (w 0x5c1c1870b068a 0x147402e866d0e26 0x1c2c1248c8c80bb 0x2fcc336805d002e) (w 0xd164d8862e80f3 0x9c465a8c11069e 0x17400b870b191a 0x1e603c866d17e6)) (q (w 0x191432085571931 0x32621d8c28d0e0e 0xe8c29080350ab2 0x1914320860b0762) (w 0x1e408d870700ba 0x17342da8335051a 0xec638086310c5e 0xec44a783f916c5))) (q (q (w 0xec631880790236 0x182a231c02719e5 0x105a273c3d307a2 0x253c30543b5876a) (w 0x143e02e83a30a32 0x142401684790785 0x146c58d81db05ce 0x158c2ab803509ca)) (q (w 0xec42bd850f073a 0xcd431786310b9a 0xec603c805d0236 0x143e1d8857d13c9) (w 0x19fc288c0650979 0x182c1008251004a 0xb8417380cb065e 0xd5c60789e503aa)))) (q (q (q (w 0x17403c83b106a6 0x1bec24d8a368a67 0x237c285857f0af2 0xd5c60789e503aa) (w 0x17403c83b106a6 0x3262299c5330a1e 0x1c1c32286410af2 0x126c25781088b7b)) (q (w 0xa3446f85bc8b7f 0x303c4f281d505c2 0x143c380835306ae 0x17429986070b6a) (w 0x21fa1d8c3b100f2 0x4241718d0b0546 0x143e303849b095e 0x14ce1d8807900ba))) (q (q (w 0x16f615182970bad 0x16f40e2815705c1 0x474303845f10fe 0xec403c805d0a66) (w 0x31d409088908a67 0x288a32cc1df03c6 0x8041c5832f094a 0x224409080a9181e)) (q (w 0xa5c1738105023a 0x1742fe865905c2 0x9bc39940a980f2 0xa5c054857d04a2) (w 0x174231865905c2 0x14cc1ea85fd00f2 0x1742df82e68153 0x2242054c0a900f2))))) (q (q (q (q (w 0x2a42fe805d075e 0x15cc67a426f8a66 0x14cc13785fd00ba 0x175a054c0a900f2) (w 0x16d44d8839f044a 0x15f430586090a4a 0xec4385807900ba 0x3262112c0a90ae6)) (q (w 0x15e430487010b6a 0xb84383828d0afa 0x190411281d511be 0x2a403c805d0c8a) (w 0xcbc22d84ba844b 0x237c170868b0bae 0x1740e181fb0402 0x224417a8a4b0762))) (q (q (w 0x9be0548079044a 0x26821d7c1510cfd 0x116c292815b0aea 0x21442de839f0742) (w 0xbd413788a3181e 0x89444881211496 0xec403c805d0152 0x287c0ed8c0e8153)) (q (w 0x174090834b0692 0x32419e422580f2 0x2a415082e304df 0x3062054c07900ba) (w 0xcd21d8c0790542 0xac1d745338542 0x17403c82e105c6 0x1a6232cc33d0762)))) (q (q (q (w 0x94c13482510122 0x24454186988e67 0x83a3fac64700fa 0x14d429782fb0a96) (w 0x9cc34c818f06fe 0x1bfc37787f504a2 0x2a438486410c76 0x1bec02681ef0476)) (q (w 0x1e40ea87330afe 0xdfe08086b4841f 0x1c0c44c8af9041d 0x2b6c37b86d50af2) (w 0x22643eb420f8e02 0x15fc2bc86fd0df6 0x1c04107867f020a 0xb9c1d880a90e12))) (q (q (w 0x15f403c81d500ba 0xd5c01a85730e0a 0x1e4151833f06b2 0x1c0a107c659065e) (w 0x15f42bc87011396 0x1c1c10788cd051a 0x2a403c86590546 0x35c5f78a90841f)) (q (w 0x20442a38a3d19fe 0x191c320863b0c46 0x224409087050de6 0x233438585770df6) (w 0x1c0a29ac0a90e0e 0x233438285351432 0x22444f281210e16 0xa8c1978707041e)))))) (q (q (q (q (q (w 0x1e4320863b0cb2 0x1c12107c33f0152 0x16dc19f812118e2 0x151e2db8c708a6b) (w 0x152e03c820f1141 0x3262399cb8b0805 0x46c38386450c82 0x19641468079041e)) (q (w 0xe9467f840a8faf 0x11f43fac6fb17de 0x34cc37e86470aee 0x36460686f3071a) (w 0x2a4384807900ba 0x121c382820f0762 0x1684515843d0716 0x1c2402e86450c82))) (q (q (w 0x83c08d87070152 0x1964146854b00f2 0x1bdc3eb806d0e0a 0x1f5e12f86988a97) (w 0x3264450c5791121 0x1964146854b06ea 0x46c38386450c82 0x28e22a5c079041e)) (q (w 0x1bf428486b50a16 0xb9c082802d01fa 0x174322863b03c6 0x152c38080a90e12) (w 0xec419c83af00f2 0x1e4107811b09ca 0xebe2a587010aea 0x1c1c1d788fd1199)))) (q (q (q (w 0x1e410780a90236 0xac064867e8153 0x19c19982e105c6 0x83e054807900ba) (w 0x1c1c11285350e11 0x143c42243af8e16 0x87438183af1a62 0x2794171802b0cfe)) (q (w 0x22441a48c0f03f6 0x83c19b8229049a 0x17403c82e10152 0x8945e78708875f) (w 0x15042bb89990df6 0x33410f86b50dfa 0xebc00688a70206 0xd2460781db0e02))) (q (q (w 0x38c114889113ca 0xb841718337049a 0x83c054807900ba 0x89c06c8b22844b) (w 0x93444881210716 0x315c37e43af865a 0x19fc38086fb020a 0xb9c10e85750aee)) (q (w 0x1bcc0908705075e 0x1a641508297181a 0xcb402e838b01b2 0xec603c82250152) (w 0x1c042bd87f50a11 0x82c323870b0ace 0x1bcc382838d075e 0xa5c606828b0402))))) (q (q (q (q (w 0x36409082270542 0x2a4196805d0716 0x89415183b109ca 0xa8c1d8840300f2) (w 0x89c0908079052e 0x894196805d0716 0x126c08443b18152 0x1bea287c127000e)) (q (w 0x15dc37e870118ae 0x19fc10f81050aea 0x8041d8860b0a1e 0x36414586f30d32) (w 0xe343828227181a 0xcb414b81210716 0x8941d782e70542 0xec602e80790152))) (q (q (w 0x1bf410483ab1389 0x1bec082801f1132 0x15fc66180350e02 0x84c10d82490afa) (w 0xebc17383b11122 0x83c11282a3065a 0x2a403c805d0c8a 0x2a608182e280bb)) (q (w 0xb8c17381db0069 0x896196838a841f 0xbd21d7c48d1455 0x143e28f83b1941a) (w 0x14d60ec810505cd 0x31fa2a5c3ab0df5 0x21fc30545678c22 0xc8428d86598c0e)))) (q (q (q (w 0x22d60d184d28feb 0x152432685b70c45 0x23460d18390917b 0x183c2cf494b863e) (w 0xc2c18a83e0933f 0x175c22d89e2938b 0x14ec10f45d790fe 0xcda4efc22d0afa)) (q (w 0x1ac49d49e586a6 0x132435a4a2380ce 0x16d45f04a378d8a 0x1b0c26586b49473) (w 0x3c00886b8948f 0x11a40bc4a838016 0x2c34944698c8a 0x6ca548c011001e))) (q (q (w 0x3392558c0110016 0x2aee188830d07c2 0x44007800b0e39 0x1e3c0e78754959b) (w 0xe2c2c3863095f3 0x20444e4b15869e 0x2c962e186069647 0x268259bc7d515ad)) (q (w 0x17344b34b498ae2 0x2d7e2c98b538c56 0xe045af85ff0c55 0x18125afc631162a) (w 0x2d7c2ae894f193a 0x18bc1c184d89787 0x253c5e185ff0b1e 0x163e58a8b5f0aba)))))))) (q (q (q (q (q (q (q (w 0x1ed258ac0850f29 0x3a43624b5f8bd6 0x3ac3ab4bc381ee 0x4a5e2cbc30d7a) (w 0x2c3404bc7801e 0xe325e7c00f0022 0x446034c1186ba 0x1d8c0e787b6980f)) (q (w 0x306e22684ba982b 0x30961e483d10f9d 0x1032614c4cb0819 0xb4a206c3ab011e) (w 0x9741bb4c3581ee 0x165e2cb84f2986f 0x2b4a625c90b0669 0x85c08d4c4d853e))) (q (q (w 0x319e19f8c3698af 0xde2638c1cf11a9 0x61c1bc4c7f8306 0x32160ab82e69907) (w 0x2272643c51b14c9 0x2043f34c99811e 0x32761b6805c9937 0x1e8a654c37300b9)) (q (w 0x1dca655c5e70bda 0x1f12490c9210fa2 0x1c02656c6550ca6 0xe3a657c6c9030e) (w 0x85408d4cb184ee 0xc945664cb98696 0xa8c2d74cbd863a 0x330e0658480997f)))) (q (q (q (w 0x33864638541043d 0x102a676c27b071d 0x7142094cf38756 0x33de04081768827) (w 0x322a67cc0810df9 0x14c1084d098436 0x74a029c23f0486 0x6611f82410032)) (q (w 0xdda0e9c2eb06ed 0x74c46f4211867e 0x346e1758cd683a7 0x17ac65584df0f39) (w 0x2ef61058bbc9a3f 0x181a690c3eb16fd 0x12bc3044d298a2e 0x34ce2bc879e9a57))) (q (q (w 0x134a69ac3eb1065 0x34e653d8d37935e 0x6240c186a50dc2 0x34ee0c386c502fa) (w 0x1e8269ec31f0ced 0x7241284d3f8ae6 0x350e09f88109a83 0x26ba079c0f30cad)) (q (w 0xff44d746578846 0x351e32a837c9a8b 0x209a6a4c82d099d 0x170c6954d4b832e) (w 0x2a865508af09a9b 0x134c26a84a718dd 0x354618c89ea9a9f 0x1e826a9c35d1489))))) (q (q (q (q (w 0x2e242c94d558ade 0x3be07780f29713 0xe32079c5771065 0x21c32f4d578636) (w 0x1724317465f8116 0x356e5e286fc9ab3 0x1e2a6aec1a51705 0x25f26afc08f0ae2)) (q (w 0x351626a84d31a8a 0x35862ba84e50a11 0x14de5f585371309 0x19da615cc2b05c5) (w 0x287a13fc28504fe 0x18b26b1cc750572 0x1e8a6b2c2bf0576 0xf543044d678bb6))) (q (q (w 0x35a658085cf0a4a 0x182a6b5c29b15a5 0x12c618b85190962 0x35b6120808f0df9) (w 0x35be15a82bb05c1 0x35c618181970d89 0x2ca26b9c9af099d 0x241c3154b29854a)) (q (w 0x35de5338d489aeb 0x134a6bcc5711065 0x6846a74d7b929e 0x1dac69d86fc9a9f) (w 0x35fe17983789afb 0x36062ef85e50f91 0x23ba14ac6790529 0x204085467984b6)))) (q (q (q (w 0x361610980349b07 0x1da574c21915d1 0x2f4c36a4d87829a 0xcf4114836697a7) (w 0x19940a24d89866e 0x235c0574005800a 0xe4c1cb8472828b 0x6bc05e82948ccb)) (q (w 0xa5612d8816817b 0x235e308860f0f79 0x1f726c5c3430dbd 0x1b5c3b24d8d8756) (w 0x28162f68a049b1f 0x23c0854d91851a 0x365604081789b27 0x1bdc0248c0302f1))) (q (q (w 0x1e41b887649b2f 0x89c4bb4079802e 0x18443b24d999666 0x17b42f4875a9b37) (w 0x333666686f49b3b 0x2db646e8b6d0d79 0x237646e89290d7d 0x11945e280ed0d69)) (q (w 0x1afc1b586ba9253 0x2ac60078ab09b3f 0x360e3a88d830d41 0x6e26d0c15f0d05) (w 0xdec18082fb0682 0x1fca17dc25d0fe6 0x87c5ca430185e6 0x1e521a0c2a9001a)))))) (q (q (q (q (q (w 0xcd26d1c7910c26 0xbcc34f4d259a4a 0x14f402a4da58d5e 0xd4692405580d6) (w 0x1c0c4f487069b4f 0x36a60d882e093d3 0x36ae3b480850d41 0x30e061846101c1)) (q (w 0x36b637383430f8d 0xce26d7c60f0f45 0x35fc38449f593ea 0x2e6c1734d7f8dea) (w 0x36c65f7810a9737 0x2e6a27ac3ab09e9 0xb9a6d9c17901c6 0x90c1be81c905d6))) (q (q (w 0x145e28b860a9b6b 0x237a2a6c20b0a99 0xd44f94db783b6 0xde43f98dac9b73) (w 0x3c01a89e48fe7 0x5440a7871c9b5b 0x2c0088bc69b77 0x36f615c8726978f)) (q (w 0x36fe358860f0d59 0x32626d4c1b51b51 0x176c3ca42c98592 0xc0632983009b83) (w 0x4ca6e1c5bd0c11 0x184c383403d807a 0x371e0f181bc9b8b 0x359e6c08d670f49)))) (q (q (q (w 0x6da6c0c0f90cfd 0x32ea6e4c4e103c6 0x171c3044dcb8bd6 0x18443dd4dcd863a) (w 0x17b46c64dcf8f8e 0x1d5417987969b1b 0x1e742f587569ba3 0x443474dd39b3a)) (q (w 0x1ed26eac00f0016 0x227e44f879d0bca 0x1c026ebc36b06f5 0x1a326ecc7090bba) (w 0x376e007800b0022 0x36320fcc1f90e45 0x147c592472389ba 0x10fe21f867c9b1b))) (q (q (w 0x2ac22d2c5a50c0d 0x179c37a467d844e 0x178c3ad4ddd8e0e 0x2d7c3b04ddf8bce) (w 0xa0c3934b5f9bbe 0x378e1a784031bc3 0x37963d186130f3d 0x1f026f3c36111d1)) (q (w 0xd741f04de98c26 0x1c9c6924deb86c2 0x1f5e3eb87049bdb 0x1c2a6f7c2c10b59) (w 0xa2a6f8c7030c22 0x1a8a6f9c1c3038a 0x1bd26fac79304be 0x2da456d4dcb9b96))))) (q (q (q (q (w 0xfbc0dd4b69827e 0x37e61a58cec9bef 0x1b226fdc27d0715 0x1a926fec6bd0bd6) (w 0xc1c6884dff9b2a 0xe3c1c6827b0502 0x380e5fa87929c03 0x1c0a702c08f19a5)) (q (w 0xc2c05d4dc59b8a 0x381e5588b4a8177 0x3ac6ca4e09806a 0x197404086949b2b) (w 0x33dc37e4e0b82ee 0x177c33b4cf78d4a 0x80446f83b09c1b 0x383e18681c303ea))) (q (q (w 0x301a40fc30d103d 0x34446968e119882 0x422709c73707c2 0x27cc17082e303c6) (w 0xe2613d83889c2b 0x334a537ca6f02e9 0x1c9c4304e178102 0x141450580109c33)) (q (w 0x237c59a88511c2a 0x227a505c3110546 0x15044624e158af6 0x1cc40648b551332) (w 0xb8c0ed8109001a 0x386e15188df023a 0x315a6f3c1c51bcd 0x944b44e1d8696)))) (q (q (q (w 0x235c6f487ca9c3f 0x37a606c89f291af 0x76408487311739 0x2e761868a0305c6) (w 0x16cc0ec84530211 0x38861868a0305c6 0x329c19b8aa3155d 0x13e42d24aaf829a)) (q (w 0x388e23c85088b4b 0x2e72712cb791449 0x2aea5cece210a7e 0x5b2710c3070e4e) (w 0x66453a407380e6 0x70c6978a0294eb 0x2aee1838aba9a5f 0xc44696850509c1))) (q (q (w 0x389e15182e312d2 0x384639b8e111a21 0x38a62ed85dd0f69 0x1f2253aca751c21) (w 0x176c3574e2b8bc6 0x342c1d84e2d8d5a 0x15dc5d54d0b8622 0x1f1c62087c29c5f)) (q (w 0x38ce1fc84bc9c63 0x38d61888d1d1b71 0x1eda71bc56d11ad 0x349a714ce291c56) (w 0x14a42844d27852e 0x21641df8adf1c57 0xce415082d7042a 0x38c43e24e39866e))))))) (q (q (q (q (q (q (w 0xe7c1ea8ac69c63 0x27cc14b83b10a4a 0x38a43244ac78622 0x38f646b86489c77) (w 0x143e18681c30a1d 0x38fe3e185db0f89 0x1eca6e0cdc10f2d 0x390e3e18e418bc6)) (q (w 0x39163c785e30f29 0x37ea723c3bb0905 0x2c4ab4dfb86c2 0x2c1824e498e4e) (w 0xd8459d4305801e 0x27cc0fa838a9677 0x116c4d04e4b85c2 0x18bc31885d50ac6))) (q (q (w 0x15642e98b3a9c9b 0x345c2ea45d386c2 0x4740d94b3b91f2 0x26645588731061a) (w 0x160470e85411ad6 0x46c151833700ce 0x2cec3174d17869e 0x37a61408de89ad7)) (q (w 0xb8c17381f50069 0x143c71a4e4f991a 0xd3c30e811a9ca3 0x440d881589ca7) (w 0x395e119828a9cab 0x1a2a72cc99d0f95 0x226a72dcdf30582 0x2424240813708ba)))) (q (q (q (w 0x13bc2054e5d8202 0x13be12f86490486 0x192272fc5770d85 0x18344644e619952) (w 0xe32731c7c30f76 0x235c7304e65833e 0x349c2828ce49ccf 0x39a62ba82a311be)) (q (w 0x270a735ce291cc1 0x183c39b49c3833e 0x183c3d34e6d980e 0xe261a583889cdf) (w 0x36e2738ce6d0c91 0xfb46d44db99792 0x1ecc2f487a09ce7 0x39de11d85809ceb))) (q (q (w 0x39e61d88e5b0c0d 0x388618681bd1c41 0x1e5a43bc35f10ed 0x1ab273dc6af010a) (w 0xb0c0614b15962a 0xb0e65489f68187 0x347a490c23b1241 0xb1c49449f78bda)) (q (w 0x33ce2638cf29253 0x379a68fc2bb18c1 0x7142e94de78b1e 0x348e0658d228ba7) (w 0x103250bc371142d 0x17b461a440d898e 0x22be2ef88ae898f 0x11a23fac1c30fe9))))) (q (q (q (q (w 0xdac3ed44698c86 0x143e2c7850e986b 0xca08cc3c90231 0x71447440339952) (w 0x27760d689dc91d3 0x34e246ac5e111a9 0xdac33c41938326 0x34e61b788ea8cf3)) (q (w 0x326a14ac1890529 0xdbc1804c9b8312 0x39f61b583768603 0x2fd2477c36911dd) (w 0xdbc16a4bf58996 0xec618883b09cff 0x34c2557c359155d 0x61408a4d318386))) (q (q (w 0x398e2ee8e62822b 0xbea6bfc05d1afd 0x62c06a42fb8caa 0x29063078a4081ab) (w 0x29b2263c371098d 0xf4458c4e818b92 0x2c661b98e0487a3 0x13d233cc6530cf1)) (q (w 0xc1c34844f58bd2 0x23be32988ee8d23 0x22f2741c37317e9 0x373c73148bd8c22) (w 0xbee1b582fa9cc7 0x398e3e28e630f65 0x12ec22a83a1160d 0x3a161168ab0960f)))) (q (q (q (w 0x33aa703c7271c0d 0x12f2743c35d1be6 0x177c3574e739ce6 0x38346884e898d4a) (w 0x3a2e113821e9c1b 0x30421fac28107e9 0xc346464c11860e 0x3a3e0428cf29d1b)) (q (w 0x16dc0408abf0da5 0x2afe65488cd1892 0x1b343558d950e09 0x359c7334c499952) (w 0x1a9c6ca86c89ccf 0x31245158cbb0aea 0x2afe7338ca9157e 0x31263568d950d9d))) (q (q (w 0x2afe6548abf0e0e 0x32ee3d3888b0f45 0x2afe6b38ca9157e 0x1abc3688d950f49) (w 0x1b3a6cacca90e12 0x399e38386ad1c2e 0x1b4a55fcabf1b29 0x32a424686cf1116)) (q (w 0x107c6d08cf69d23 0x97c6ff811501ce 0x1e8424784910102 0x1df437086fd0d4a) (w 0x3a44362871f0f36 0x359c6548d95157e 0x1ac470b86d2883f 0x32a4730860f0e16)))))) (q (q (q (q (q (w 0x32ec6548e671ace 0x68c247cd671952 0x1c02248c17d034a 0x2aec4f9454b8a96) (w 0x159c55fcb9d1c3a 0x1c2c7308df11112 0xe0c1714b9d8476 0x38c1518cbb866e)) (q (w 0x1abc24686949b43 0x36840bc8a6f0102 0x2e746548e0b027e 0x5f424881a50346) (w 0x15d41518abe94df 0x5e40718e27157f 0x1a940408ca90476 0x12440be8b9d14de))) (q (q (w 0x389a537c1a3034a 0x15d4040817901c6 0x29bc3fc881b1d12 0x32a40be8491034a) (w 0x29be65489e88923 0x1c1447ec8fd1455 0xd3c2ba87010ada 0x12342488a6f0e12)) (q (w 0x1bf438481a30d6a 0x214417588ae94df 0x19c317821f0b6a 0xd3c151811b066e) (w 0x68c35a8a6f0476 0x22be24886fd0e12 0x1bec5f78cff19e5 0x15dc380870514df)))) (q (q (q (w 0x69445785750ada 0x378c74648af8dfa 0x2b6c19b8e85045a 0x26825cec34f0c62) (w 0x133c67fc4b70822 0x18bc47c89071402 0x2e741a78631029e 0x382c67b4da19a4e)) (q (w 0x349c5ce8cf7827e 0x68c0d2817d0476 0x22be6548491115e 0x17542678b3f0c2d) (w 0x3a1c5cec62f11f2 0x8ec1a7856d1bc7 0x22be0d28491115e 0xcdc033861d043d))) (q (q (w 0xd3c6ffc2a30236 0x345a70bc23b1c17 0x385c2b685750aee 0x22be248823b115e) (w 0x1fe46b385751c15 0x124611d8491115e 0x15dc4a7843b099d 0x148473088d715de)) (q (w 0x8ec7288e79158e 0x22be24881a50622 0x22bc65485751c79 0x27a42bb8a6e915f) (w 0x1c040d287051952 0x1c08449e98dfa 0x366410f82a11c9e 0x29be1a78adb066e))))) (q (q (q (q (w 0x2f465a08bd11525 0x32a411d8cf714dd 0x15dc5f78db294df 0x5f4646825314de) (w 0x27a46548875034a 0x124418888af0b1e 0x1c1c66e870293d3 0x2fbc6d98ca90dfa)) (q (w 0x5f4646857b04a6 0x15d465481a50622 0x22be457849113d2 0x27a61888e1b1415) (w 0x124443a823b115e 0x1bf42f28706915f 0x29be2f28c489417 0x204624c25f1b65))) (q (q (w 0xc4453786a50f42 0x21d40d2817d0ade 0x282c44f8ca90922 0x124443a89e9115e) (w 0xc1c62e44918476 0x25ac21d84d4915f 0x1c240c28d9493d3 0x1a5a537c6af0da2)) (q (w 0x26d435a4cf7830a 0x1c2c0bf86ec936b 0x107c4da8c411b2b 0xa2c1138977029a) (w 0x8ec1c6838f061a 0x29be5378ca90922 0x36ce382817f0dcd 0x107c4da888b1b29)))) (q (q (q (w 0x32a46b38a6f069a 0xc1c13d8e109117 0x29be1fa838d071e 0x19dc0bf848d152d) (w 0xd246ea8a83181e 0x359c537834b069a 0xd246884a9787ea 0x2a5c7008e178696)) (q (w 0x32a4248888b07ea 0x329421e8ca69117 0x1b3c3568185083e 0x107e38387c90f46) (w 0x2a5e1a58349180d 0x222c20f83f514de 0x135220fcca90922 0x22d4253888b966e))) (q (q (w 0x384220fc491083e 0xa1c2474a6f860e 0x375465b8a8302fe 0xe341c8834d0692) (w 0x107c40f8a9f14de 0x33da247c4911952 0x39c2537c9b502fe 0x2cde6548d670692)) (q (w 0x33de26984a715e1 0xe341c8822f166d 0x107c40f848f061e 0x3c72a441f8922) (w 0x383c247c7270016 0xec259bc22f0692 0xe42707c1c30402 0x386e1888b4d166e))))))))) (q (q (q (q (q (q (q (q (w 0x2d2a20fc491083e 0x1ccc2ac8e85006a 0x23e43174e518c62 0x107c60884d31cab) (w 0x399e20f834f0922 0x107c733834f1699 0x89c55d441f8922 0x27a2733c2a30236)) (q (w 0x107467949e992f6 0xe34733838e9ce3 0x39e620f84911ccf 0xe04744ce690181) (w 0x3a3611d841f1cf2 0x1df2748c0851ce1 0xd2c55d4e938cca 0x7274bc2a31d2b))) (q (q (w 0xe4200ec4d7122e 0x107c2488e8d1d2e 0x25ec1d149179cf2 0x134c4b58b791cf3) (w 0x8ec270858113ae 0x25cc2d484b69d1b 0x274425389890a12 0x8041fa89e9116a)) (q (w 0x7d45018e8d0af6 0x107c248830d0722 0xe3c1138e089d1b 0x3a34608834f0236) (w 0x3a3620f89170922 0x12dc21d85a9161d 0x27442568df709aa 0x280c15289e9116a)))) (q (q (q (w 0xc341fa839103ea 0x107c74685770922 0x20a414545a9922e 0x332c26a49e98476) (w 0x27a413d862f0b92 0x245c20f8491071e 0x15124f4c5a90476 0x268c2d6862912e6)) (q (w 0xd846f58ab10e4e 0x107c74685a913d2 0x16a624889171822 0x313c39389a315e1) (w 0x30442d48879103e 0x107e20f8491122e 0x272c01685090e89 0x28c4150828d0212))) (q (q (w 0x1d1c2db82e105ce 0x8043a580490e9a 0x70c138866903ea 0x1d3a248c4e5061a) (w 0x1243a687470a8e 0x4222d4c74b0e92 0xcb4065825108c6 0x16a40ea82e105ce)) (q (w 0x12441c5833f1296 0x1d12248c30d083e 0x28c42ba86bb075e 0x1243a687410b6e) (w 0x9c4334874b0e92 0x21e624881c3083e 0x1d1435d85b71475 0x1d243a6874f0e82))))) (q (q (q (q (w 0x107c4a585790e96 0x15d443c84911ace 0xa840da44918922 0x245e07e82de90f3) (w 0x1d1435d85b7075d 0x1d243a6874f0e82 0x92419a43af8e96 0xe2c27589e9806a)) (q (w 0x28ee20f83af0066 0x1922665c5b70da5 0x235c2488d671476 0x335439f4a3b8346) (w 0x3ac57d813f0aee 0x1d0434e86bb0516 0xcc02e838b0af2 0x1e3a6f5c5790092))) (q (q (w 0x37ac51d4df78aee 0x68c248817d083e 0x4fc5594a3b834a 0x89c2bd89770e7e) (w 0xe2c075869d0516 0x1aec37980490066 0x69451d857d0e82 0x12440be841f0346)) (q (w 0x1cdc50c8dda9477 0xd241a58a910736 0x2a02559c8d7067e 0x2acc1a4834b0af2) (w 0xd241a58a809bd7 0x12446f58a3a9d1b 0x20c6694491883e 0x1c2c35886d30f32)))) (q (q (q (w 0x15cc0244a3b8f4e 0x124620f84910242 0xeba559c5791565 0x123440643af883e) (w 0x19a45418ddb0cee 0xbac1838d131a1e 0x9ac1388375071a 0x107c1d782711566)) (q (w 0x25ec05843af8922 0x107c4b583af0afa 0x222c45a43af8922 0x343e248841f163a) (w 0xcfc2bc8a191521 0xd241388ddb1cda 0x9c41cdc39b045e 0x8bc1a486691a1e))) (q (q (w 0x107c1d7830f071a 0x2acc67743af8922 0xe3c1c8834b061a 0xebe248841f075e) (w 0x2866371817f0e01 0x2a7c40f857300e1 0x1c620f8491075e 0xcc6988e6913e5)) (q (w 0xebe1518a31157e 0x399c74b8e890721 0x237a1d7c049075e 0x34b4248cce50d22) (w 0x107c15183af118e 0x34bc4f9407180e2 0x13841518d2d0ae6 0x235c73543af8ada)))))) (q (q (q (q (q (w 0x272c14687ea903f 0x1d1c28685b709ba 0x1d343a787450e96 0xe1c40f87490092) (w 0x36cc36647eb9c52 0x16415889dc9397 0x14c431185f703e2 0x13742db84f30a5e)) (q (w 0x1d2c3a3850d0a92 0x1d0c3a6874f0e8a 0x207c46b8e290e92 0x16a651f85a893bb) (w 0x5e405381130bf5 0x1e54089c41d022a 0x1b3c38386ad1a1a 0x44c3cc41159c52))) (q (q (w 0x1b4c681870b0d62 0x44e71481150c1e 0x1f0c08ac60f0f8d 0x2ace30787cc947f) (w 0x28fc089c1130f92 0x32a40d28bef1cc2 0x15dc55fce2902fa 0x4a687c25313ba)) (q (w 0x4144da856b030a 0xcb419782a11112 0x2fbc17082e70226 0x28fc73683f503ea) (w 0x32a41a4834d1cd6 0x94c687838d12f2 0x1c44ee857709c6 0x15ae12f8dbe8027)))) (q (q (q (w 0x2afc0d28649147e 0x38a400983911952 0x1aba009c9dd0aee 0x25042694abf830a) (w 0x8cc2a283e71a1f 0xe1c7358e6d044e 0xc1c03889dd09c6 0x44a689c013061a)) (q (w 0x2fbc7358a3f0ad6 0x44e654817d034a 0x44c1c7834b1c25 0xc1c1868d131952) (w 0x4e4ee85770026 0x29c2fb81170be9 0x130c3124113883a 0x19cc2628cd0822f))) (q (q (w 0x30720dcc1b909d2 0xcfc08b81b905fa 0x94c13182670716 0x1a74041841b0226) (w 0x5f40ce81a50db2 0x190439e870d0e86 0x45e2db850d0092 0x5fc34e80830225)) (q (w 0xd3474686d907ea 0x45c1c8838d04a6 0x16dc3a4850d0de6 0x1cfc019874f0e96) (w 0x1243a686bb0e8a 0x38a44ee85770026 0x13846938ce48027 0x1f8c0d841178546))))) (q (q (q (q (w 0x2aec08e88df0152 0x4c15181171c3a 0x9c44f4401380e2 0x6e600984eb070a) (w 0x94423185110139 0xcbc01a832d03aa 0x2a442a38c06813b 0x267a131c2e103aa)) (q (w 0x98a133c5b709ba 0x27619f857f013a 0x29403f814100dd 0x107408985bb02e6) (w 0x2414519406f8106 0x2e9c128806500ff 0xb9c146832d020a 0x50626e81d505c2))) (q (q (w 0x1f2c3e087b90e6e 0x27646b8e29013a 0x754170828d1cc5 0x1efa04ec09d1bb6) (w 0x1f243db8e170282 0x6e41c58349013a 0x235c7148071034a 0x19a204ec01309d6)) (q (w 0xe441a482710736 0x8ec275809d071a 0x1c1204ec0330026 0x274324414198fa) (w 0x2aa204ece2911ae 0xa8c24841b9874a 0x15e4270809d1a5a 0x207c2d440138026)))) (q (q (q (w 0x1fac24e8e5c813b 0x242415189ad013a 0x2760388013061e 0x98e27581d50069) (w 0x242408082e7013a 0x2760388013061e 0x7d40f4802f16d5 0x2344187810105ce)) (q (w 0x4c187809d0af2 0x15dc3cc401380e2 0x286c4a089ec813b 0x336438142fd889a) (w 0x106e5f781790737 0x106c2ed81790e0d 0x3664107441b97de 0xb9c0f1885902a2))) (q (q (w 0x106c07182e30542 0x15ec0be8ca9034a 0x2092248c0130aea 0x296c26184c5068e) (w 0x16dc2a48c5b021a 0x94c4e4838a821b 0x16dc2a481ef021a 0x44c289810c868f)) (q (w 0xd1c746838b04a6 0x1aec379869d0106 0x191451881a50b6e 0x1d0c386873d0e7e) (w 0x1d1c02486d90e96 0x15ec46b817d0922 0x1ac2086c0130aea 0x1c2c6548bed1892))))))) (q (q (q (q (q (q (w 0x4343cc874f034a 0x436009857b02fa 0x38e4089c13f14a9 0x38b46e08c070e0e) (w 0x106c0718e3d0bb6 0x15ec0be8ca9034a 0xe0c186830709ca 0xce0198048868f)) (q (w 0xcc65483471cb1 0x4c2ba88d7021a 0xa3465d410d80e2 0x4fc25d843d0b42) (w 0x1aac70180e314aa 0x1d240d28ca90e0a 0x1f0c71f860d0f26 0x15ec46b817d021a))) (q (q (w 0x4c2be80130aea 0xf8465c8e20821b 0x39a4082810319ca 0x15f47138d2f1a4e) (w 0x12da1a3c5750546 0xd1c086441b889a 0x1f62086c0710026 0x11e4269449184be)) (q (w 0x76c100820f0a12 0xe341c8822f0a9e 0xfd44ce8c0688f3 0xe441178ca908f2) (w 0x235c086838d0692 0x1c4009857509ca 0x3a3414084788987 0x13942618391071a)))) (q (q (q (w 0x43403880130aea 0x1b3c0bf86e88987 0x1c1c2ed839a898b 0x27d21cdc7050e16) (w 0xa2c113839b17de 0xd2c70844e98702 0xe6c53784e9071e 0x32a4186830f060e)) (q (w 0x15d42bd84c30066 0x38421cdc013021a 0xcc654839b1bf2 0x130c1868307021a) (w 0xe6e2188d0e821b 0x4c03883470219 0x5aa086c0130afa 0xc341458231029a))) (q (q (w 0xd340ce838d071e 0xc340198ca914ea 0xd340ce838d060e 0x4340098071068e) (w 0x189a019c0130afa 0x2954052815502a6 0x2fbc357825f083a 0x69437587091952)) (q (w 0x4363cb817d033a 0x89c52a813f12ed 0x344470b8185071e 0xc1c187830d0da2) (w 0x1efc08686af08f2 0x1e5c3a687c50aea 0x38041fa8e1682ab 0x4343848ca902aa))))) (q (q (q (q (w 0x15d427287bf0af6 0x4c3e6874d0f8a 0x1c41a3803300e2 0x4e009857d0026) (w 0x4c71b81211c75 0x4a019c0130ade 0x4c2b78033075e 0xc3c48f86ba8027)) (q (w 0x100c3998b3305d6 0x1d24286834f1a4e 0x7bc03740338e9a 0x1b6435d869d0516) (w 0x1740ce81a3034a 0x15dc39f8e4f01c6 0x1cf4386874302fa 0x1d343a4850d0e96))) (q (q (w 0x174c677838b04a6 0x107c3a080490066 0x107c3a28013069e 0xb646b540339c52) (w 0x7045998e851696 0x349c20186310e66 0x37a46f1406f869e 0xcc037834f070e)) (q (w 0xc3470440718026 0x174c0388c8d19d6 0x4c1a7803300de 0xe341868e508067) (w 0xd3c019838f115e 0x394c10f40338026 0x345c19b80670aee 0xd3c01982a30236)))) (q (q (q (w 0xc1c6dc40338026 0xd3c16288e91c12 0x1c42b68dfe80e3 0xce009834f0066) (w 0xd3c39982491145 0x4364fd863080e3 0x3244838bd11612 0x279434885d105be)) (q (w 0x9c4399862f006a 0xcc1a7838704d6 0x15fc72641558026 0x3234675830d1c12) (w 0xcc009834f02aa 0xb643108ba882ab 0x18c47428b4b1162 0x1c46468ceb061a))) (q (q (w 0x1c62bc834f0afe 0x5541c788af0e65 0xcc2bc834f00e2 0x280c70440718026) (w 0x1384569824d0426 0x1c42bc82a30236 0x4c1a780330ae6 0x1c654589f28067)) (q (w 0x1a620aac82d09a9 0x29bc4da86d50316 0x37540bf8c0e82d7 0x7be0b5827b1506) (w 0x1e5a0a0c1c90281 0x15fc3c9430f8afe 0x382c0378da0868f 0xebe00980330aea)))))) (q (q (q (q (q (w 0x18c220fc36119d9 0xd8c26a838f0b22 0xcc2be83ae88f3 0x2a21d7c0330ade) (w 0x16dc4ed44c38542 0x13a63a4874d0e96 0x215a289c2131561 0xc0c66b456b8206)) (q (w 0x208c34686b90b53 0x237c12689b08b77 0x231c61c8d2d19ca 0x20d44b445d38546) (w 0x40c4ab46258546 0x34b46d446278542 0x20d44de4669836e 0x1ac25e46738542))) (q (q (w 0xce41ab8dac8db3 0x1c3610c80368de7 0x8546d647438546 0x153419e46f38de6) (w 0xcdc15081b28a9b 0x53c34647458672 0x16ba3a6c1510e8f 0x40c4de47eb888e)) (q (w 0x86c150833c903f 0x1dc43098774904b 0x215e40383c4906b 0x1dbc3ba8cdb0ee1) (w 0xa9439885b2915f 0x1cc65b38744854b 0x1d163a286d90671 0x2dea458c0d31411)))) (q (q (q (w 0x304c3b449058572 0x26766d787a6923f 0x267e36586130d9d 0x26d63da86130f61) (w 0x34606780d10b65 0x12e21e7c3cf078d 0x11641d149bd87c6 0x10fe220843e9393)) (q (w 0x2882220c3dd1851 0x15ec41949db8936 0x133a4edc9db13bb 0x20b44a249e9884e) (w 0x16cc17489a3096a 0x27d64ed857709c2 0x234e323863911a5 0xb4501c82d082d))) (q (q (w 0x27d44d184b5004a 0x15dc27082a31332 0x234a4fac9db1066 0x35dc41948d384ba) (w 0x1b5446987049413 0x1b8446987a09463 0xe2a469ca310992 0x287c70782e1065e)) (q (w 0xf941888d27158e 0x20c4269817d11a6 0x27d45a0894f1412 0x15fc2bb88810ae2) (w 0x234e4ed814d1066 0xe8c5908a010c61 0xcbc17449f5992e 0x111401783b913ea))))) (q (q (q (q (w 0x126c24081610906 0x234e4ed88d3020a 0x276e38184c90f3d 0x12f2504c3e3129d) (w 0x20cc4c7882d1246 0x253c38c84bc9247 0x20cc46989231682 0xe8c58f84bc9247)) (q (w 0x120424184450772 0x234c49181050936 0x13545bc882c91a7 0x67423c492389a6) (w 0x119e23384f088f3 0x22646d088cd0bea 0x143432186390e0e 0x2254419857b0e02))) (q (q (w 0x45a278c4c90e0a 0x15ec2bf88d31c16 0xa3472541179066 0xcfc2fb8be505d6) (w 0x1e8c3d088bd0a1a 0x13c44188d150f3a 0x15fc2bd81171b42 0x234c44a86430c72)) (q (w 0x45e419857113b6 0xed4267812f0965 0x268c25a882d1246 0x4741518999118a) (w 0x4be41988d3000e 0xdf4175814105cd 0x5f43f286b501fa 0xf9432186470c72)))) (q (q (q (w 0xd5c47e41418992 0x134c4bd848712da 0x2d0446988950282 0x1324382825d0e02) (w 0xf9444088330ae2 0x119c5154141822e 0x22640a083b5919a 0x1c14380850d0e0e)) (q (w 0x15c446988950992 0x2f5466b41419066 0x3f45cd4467935e 0x1a940d382eb0102) (w 0x2abc267842d06fa 0x134c12e86470c72 0x2d0437e8d3b08ce 0x234c44a83e51102))) (q (q (w 0x35c437044f19066 0x20c445e834319ae 0x34ec23384d309e2 0x5043d186fd0f42) (w 0x234c44a812f1682 0xf94419857113b6 0x4be2708881022e 0xed2233cd2d0239)) (q (w 0x4ba1dac7071132 0x4be419857b0afe 0x1bf43d08d3b19ad 0x45c1f285710282) (w 0x944b4846305d6 0x4bc04d8881004e 0x15dc419857b1066 0x11344cc41179066)))))))) (q (q (q (q (q (q (w 0x1114573412f822e 0x5064a089e30906 0x13c638084cb0f1d 0x15fc04b806f034d) (w 0x2fe4197862080df 0x12f40a6806f0b02 0xff41fc849d09aa 0xe8448189fb1402)) (q (w 0x45c08288d30282 0x1d3a037c4e1025e 0x22a43dc44e989d2 0x18e473188bf0f6a) (w 0x17043e445f58c86 0xa342fa87b70f7e 0x251423182e905d6 0x250421183e3082e))) (q (q (w 0x4bc469863f0c86 0x252421e806f09c2 0x4141de8483090e 0x22fc73145c1822e) (w 0x2fe4173828d05d6 0x414243858103be 0x17d627888d31126 0x1d3e38284cb0f25)) (q (w 0x5340b5889b0269 0x13441fb8c6f097a 0x2ee2268c3a102fa 0x12f4199825104a6) (w 0x13442c084d3129a 0x8c17482e705d6 0x17d4241802f0052 0x1bc2e081410742)))) (q (q (q (w 0x45c08286470c72 0x3922037c4e1025e 0xe1c1868c8f0ac2 0x2f2464244d1873a) (w 0x13460828d2709a2 0x1e622e0cbd30e15 0x132c3c8879504ce 0xfe425e814d0b82)) (q (w 0xcac10281fd0b26 0xba4173828d052e 0x2b0421786430c8e 0x224c52383e50606) (w 0x8c40a6816c84cf 0x37c2c981a7045e 0x55c14b85611656 0xe84082800905c6))) (q (q (w 0xcac10f8c1e82db 0x76461d816d0826 0x234c00384d104ce 0x10bc27884e1025e) (w 0x2bc40be8c97093a 0x45c08281410742 0x1bc2b9806f0ae2 0x15bc29482e680df)) (q (w 0xefc22684e50a12 0x1bc0f186871442 0x502037c117020a 0x35a097c44d1436) (w 0xb8c0ab83330ab6 0x27fc500416d820a 0xb9c19982eb01ae 0x99e321863905d2))))) (q (q (q (q (w 0x5b424182eb13fd 0x224c2868267005e 0xf9c2bb84f10e9e 0x190c31c8141131a) (w 0x414037812f11a6 0x15d4037856d022e 0x49c491406f80de 0x4ac09284d2822f)) (q (w 0x20b408b84ce8257 0x4ac46f82dd1346 0x15fc03782a50212 0x2f8c267411789c2) (w 0x1124030882d082e 0x6d41f68887097a 0x15fc03782a512ae 0x15dc419811709c2))) (q (q (w 0x221c0da41179066 0x11342d98b2900de 0x19fc265871c8257 0x4bc4728c1a825f) (w 0x11340378b290256 0x1c2c26587988257 0x5b61f784b68283 0x25040378b4f036e)) (q (w 0x113409584e11436 0x14845274117822e 0x99e2e487ea8257 0x1e8a268c5c513dd) (w 0x3246324529955a 0x2074264867e8ab7 0x1e7426487008b83 0x1e8426487048beb)))) (q (q (q (w 0x1bc2ad85c08fcb 0x22f603786728fd7 0x2254264850d0769 0x20cc2bf88bc876b) (w 0x53c1508ad8917b 0x234e26e89aa919b 0x1bc2e087eb1179 0x1fae4838a6c8b83)) (q (w 0xfb445ec1510979 0x170641985c111cb 0x1bc0d981b51695 0x4041958da891fb) (w 0x216403781bb037e 0x23f603785c111fa 0x126c533882d13e1 0x1704037812f11fa))) (q (q (w 0x2eac1f1893091fb 0x248e081844f16fe 0x23f62e0806f11fa 0x24c622284771a91) (w 0xf744694945896e 0x1a344108859128a 0x1a04097806f0d26 0x170408b806f0d12)) (q (w 0x1704037892311fa 0x23f62bb812e91a7 0x23f4081844f1c5d 0x234e46985c100de) (w 0x11dc4a089fb12f9 0x71411b8e4c91fb 0x268422289030ad2 0x23f42678aff1247)))))) (q (q (q (q (q (w 0x52c1b2807291fb 0x293c0d380df001e 0x1ce00682f51602 0x2b1406fc3e91179) (w 0x31bc03983d30297 0x2fc453389f109a6 0x234c472810111fa 0x248a039c1170b82)) (q (w 0x45c46988e501be 0x215c24143658b82 0x1cc1b28bf113e2 0x234c2e0806f11ca) (w 0xd9647288d280e7 0x250442bc3e9096d 0x132c3ca48fd88ee 0x26ac44c84dd128b))) (q (q (w 0x1c0c26587909133 0x25164a28706929b 0xf7425b843d17c1 0x25342db889912db) (w 0x103c5904899928a 0x133c44c889307a2 0x22660a0874f09e2 0x1cc46985c111fa)) (q (w 0x2f8247ec365022e 0x226424d88930b6e 0x1bc47e8bab087a 0x251403981410b82) (w 0xd94278894d022e 0x2ba039c8d315aa 0x18fc29741178512 0x71411b8e548513)))) (q (q (q (w 0x2df42b4436592fa 0x14be5a0897d06ca 0x234e1d083f915ad 0x375a47ec3d10875) (w 0x15c403949ff867e 0x28ce0818bac9463 0x4bc26780df1281 0x1704518806f1466)) (q (w 0xb9644d82e4947f 0x103a1e6c3cd0789 0x170451889671282 0x1cc51f842f086a) (w 0x20cc2e0c57b00e7 0x28fe22788fe9463 0x250452dc0df025e 0x28c42e084cf14df))) (q (q (w 0x215c4d04a3180de 0x29d612d8dd690af 0x1a62545c56f00e5 0x2682554c6a30996) (w 0xf4c2844abb82da 0x90c21d81c9076e 0x2aa45f7825f01be 0x139442b844518de)) (q (w 0x15f40978575110a 0x1cc32384cd0ad6 0x1d3c03788331462 0x29bc26940739516) (w 0x1ce039806f1066 0x126c4a083fd12f9 0x4bc4a0856a94df 0x12ec25b806907ee))))) (q (q (q (q (w 0x20cc5188073089a 0x1324352406f80de 0x1ce3f2825f0fae 0x28d2037c5c100dd) (w 0x132c3aa45c1888e 0x291a265c06f0dea 0x127444985b711c6 0x502518c4870936)) (q (w 0x18e456088a99152 0x250424389450c86 0x133c24e8a4705ee 0x132c41989f11126) (w 0x190c31c88a89517 0x127452382f7090e 0x2b9e26588931066 0x2bfe1a786211695))) (q (q (w 0x7740138021022d 0x69c2fd850b0a12 0x296c0a6821f15fe 0x12f423a857d01be) (w 0x240c1fc89fb0802 0x13945458ae706ca 0x13544a286430c72 0xbdc4a08493090e)) (q (w 0x224c267849d148e 0x86265883313e2 0x18e40108b451151 0x124c24389450c86) (w 0x127452382f70932 0x20cc4f88893099e 0x22fc3a740218996 0x291c17b84871516)))) (q (q (q (w 0x27c444984cf093a 0x8427884cb1066 0x45e49984f08043 0xff417b897d1151) (w 0x12744a08893148e 0x190c31c84870936 0x100626589451066 0x248a454c91d1341)) (q (w 0x28c245fc9031402 0x132c41986430c72 0x168445d8622923b 0x22145f7825f0482) (w 0x18e444985b70afa 0x2aa431f86430c8e 0x259c3a7854918de 0x1be461e86d48b43))) (q (q (w 0x5c405380a50dfe 0xa444428bef04be 0x2b2c2be81af051e 0x4fc0a680e3148e) (w 0x12f400a8adf01fe 0x168447e83f714b6 0x2474269889902fa 0x132c4a286470c2a)) (w 0x1d3c21e894d0832 0x11146378aa912ce 0x29e01088331152 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,19948530528354027813552134),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,9298276011972355948638),(11,12214837311),(12,727939572995843260595935985704),(14,62870636630567371377090700),(16,133054867292255),(25,9150620994589386866782),(26,100617327837352),(27,11946770571),(30,55616823422429918951276689),(36,95663820357678),(41,90068884550283068271067174),(42,130305953980587),(46,516126),(54,1974335),(55,1499231),(56,8486331036855090684078),(57,8855401004872055005231),(59,824252201572737178),(60,16912924735),(63,61055882634895298021572658),(75,7933036814230610911367),(76,932325396946477102),(78,138554236698702),(79,113261375783055),(80,117659959230615),(83,1089999766509559903),(84,968375087236792467),(88,918844286824349742),(93,1139547609419407541),(94,34456821063449881121734662),(96,8966153548904489427118),(97,134700644655253),(104,133605830647955),(106,136128234229114510654125435729395507666950),(107,1090000867967975594),(108,869295345410384017),(111,1679499),(119,117570471175457090184601610),(121,15772336223),(133,391843406298734606),(134,139102315454652),(137,5718846481307531468817),(138,1135039055748030576),(139,4665464278826160645403632825262136),(140,497712046973484638866670493838),(141,133603280740522),(142,133603012305031),(143,1121502422369697965),(144,16174817343),(149,1121515067961434281),(151,927821796849270879),(152,5050852365374812762992500056113287),(158,8929282596899229655242),(160,138552290541663),(162,34562869191417630766535850550782033952),(165,9335174029561348817035),(170,14228775072),(171,828762948294205575),(172,1121502422369714342),(173,128106997809320),(174,9150404799260976144438),(175,123615100178952994481725446),(176,133605160050823),(181,85772108693537),(182,15772303499),(201,10537345169),(212,80273610948643),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,118761684787223),(221,92918531571846),(222,95117554827398),(223,99515601338502),(227,136355885244595),(232,10846928735012546469894),(233,601694173573837711847880884272),(242,574474002033400409435051335854),(243,1035927981531660455),(244,1035923583082487942),(245,55012618834602977764950150),(246,1035927981531652230),(247,58337312421501896609693729),(252,126455515504777),(263,1040432681274671254),(264,6973445756352803045424),(271,1053937981860438154),(272,133605092352135),(274,869295895166189739),(284,139104933011644),(305,7121271975400650956967),(307,1139544310817661106),(311,97867944616083),(319,8892294512816187121750),(324,486447590205546570),(329,1378131176279400466),(330,4722659249833927499793),(338,8966153571994233585811),(340,1089971177462849682),(347,9150675031733708955702),(353,133602676686911),(354,1085473625686335657),(356,35968457975834282608156703),(370,64079857665644473118539925),(378,1121523865061171383),(381,8194393095520625958989047787683869),(382,8966176092193541439688),(384,4464621008333423632416),(386,98967590600871),(391,136351186878542),(403,75264635255000071962632344),(416,599233708111367034672929685676),(418,139100838863018),(419,131953140301902),(434,1139547061408702637),(447,968374535332282392),(452,869295894763405457),(461,118211527049361),(468,1654941),(471,1116998822741934174),(472,76171514204269011489185972),(474,5111781311528352622195068006817879),(486,1049465170840576134),(487,1035945575395172486),(488,1135044011537080521),(495,810742502202335366),(496,124806650757288),(498,12885680192),(506,869295344739156113),(512,1089990420862713951),(513,626472622208523650349258932396),(515,1040449725516685447),(518,3800421135787424604191),(519,8486475169637701632200),(521,1116998273120706712),(525,16309215434),(527,1139516820207960209),(528,869295345141883040),(530,116562259992721),(532,3800308532600855978026),(543,19109680895795185690677187267669344262),(544,914274159763382286),(545,1522279351851835410),(561,101167351849095),(563,9298276039463032774791),(564,4390716941745265041422),(572,139103925969053),(583,9187347844052834156712),(584,4169243409676597714961),(586,136903762043084),(587,119311441690777),(596,136903761952921),(600,1121523314298642585),(609,118209849516179),(610,8928926776787827171359),(611,391843957598109727),(613,13825204278),(616,75264598469620857803808968),(624,15705358563),(625,16242229475),(626,16242262243),(627,136903225057464),(628,623996742129952887599497150510),(629,106115221545133),(631,174244844882623542533749724119440925270030),(632,126457662455903),(634,3837386685927263756335),(647,9187568552321285021865),(648,10335936651),(649,98967791952040),(650,134705946468527),(651,1121528813870317752),(654,12416393279),(660,599227661157704451823642542166),(663,76473708765688921021137103),(665,103366375325843),(666,968375087236718727),(667,139104933011691),(675,37783396492999086156800060),(677,1035941169831927838),(678,6567734480320564944910),(679,72542670448848202592682128),(681,133604085973038),(682,1135041812513841332),(685,1237139),(691,127001982623774),(693,118761685704851),(711,139104932995265),(712,130307833077937),(715,37178822911735627877507110),(716,4538425991329451671570),(717,1094498966681591986),(722,9187573050425635963059),(724,4464621008332886638617),(732,8929151952371149840465),(733,4868253719796054703968757376999456),(734,1135041810500346035),(735,1121515614361501830),(736,8966158070098450620623),(745,1135043461848162479),(747,9298262528113656627335),(759,123314861355260900778098742),(762,126458199326815),(774,9298249016208954138736),(779,1080981022584717456),(782,139101174341803),(783,116011094458515),(784,1139547059328090291),(786,8966153548354129412230),(787,8486470648443270488198),(811,119311039062169),(812,9298280542513306992820),(813,14315123789751604543522),(814,3210012709596625584153),(815,122406174417886809864421391),(816,15089733908562725388294),(817,15089887040847405711394),(818,531476438915244054),(819,11031603344631304355874),(820,76171477315257522508087430),(821,3219763),(822,12886392895),(824,3350823),(825,8486326528305781694598),(826,80273610948675),(827,963869287847886934),(828,4464404830053214715921),(829,80273610948709),(830,98967926169768),(831,80273610948638),(832,1035908187906162790),(833,15052993570294320398402),(834,7121289990348647784615),(835,1040449725516931207),(836,1089951383434608754),(837,1121502422705299632),(838,1080944184179867760),(839,702641815480746012),(840,869295345544585383),(841,1053922586415644778),(845,1139516821013364889),(860,684627416971264024),(875,391843406298734618),(876,11476877451),(888,139104395927761),(889,1139511322314227851),(902,11946811531),(903,783706608773414958),(905,12215124031),(907,36573806500493921026777110),(908,14497210571),(910,927821796849270862),(912,36876591452328371157786706),(913,34760565381070958293868591),(915,98968060395688),(916,1053955024693346458),(918,1053937981860438171),(920,846777347004907654),(921,626472622208523650349258932401),(923,1135006073687965820),(929,133602945130635),(930,103366375194758),(931,1080949131982192752),(934,131951798304880),(935,131955220676703),(999,133605160050886),(1000,864786795631353905),(1001,64878166204483),(1002,119311240405195),(1003,1080943078694838302),(1004,2287612463763440263185),(1005,38688024583651682209234961),(1006,4353895526037841174575),(1007,38689795484596856347164689),(1008,105558351282222),(1009,133606434857099),(1010,131955757547615),(1011,3468280637427441385486),(1012,4722915988551550877758),(1013,626470808745980219519321866386),(1014,15772303567),(1015,1121529914053157077),(1016,12617859099),(1017,5111761478491907553588130760482848),(1018,9298280542513239957673),(1019,968386083359498375),(1020,136354878636151),(1021,1085473625417711761),(1022,136353804632183),(1023,136354878374007),(1024,133602676392070),(1025,100067303014454),(1026,4169256928722152669222),(1027,118211527385238),(1028,544997684231585830),(1029,4722911480553876947000),(1030,4612231016111619637304),(1031,28412044404924499361996814),(1032,1310874),(1033,1121523864993988761),(1034,1139547611231568050),(1035,4722659249833994616863),(1036,103914385932352),(1037,136353804115998),(1038,963850593868234838),(1039,118209782268051),(1040,1134987379708313724),(1041,864771402066083904),(1042,1058446529491320979),(1043,13892845721),(1044,139101174341792),(1045,13893214362),(1046,14228791503),(1047,118211594543307),(1048,138552827412575),(1049,14362984543),(1050,1089999765570019392),(1051,119311240413344),(1052,1117005969500332110),(1053,117659958960158),(1054,819735405792378934),(1055,1139516820342284448),(1056,9150548936445525671993),(1057,1121530462063755417),(1058,9187573042176412975271),(1059,869298644347723900),(1060,119309226680439),(1061,136351656632350),(1062,1139547611231617208),(1063,12617859211),(1064,106115221569709),(1065,139101174382746),(1066,103366039658635),(1067,128656954998923),(1068,824241204979908742),(1069,1117025761380720704),(1070,1089988770453708864),(1071,1085473625686343855),(1072,1139547611231699122),(1073,138547123134494),(1074,136352327803005),(1075,136352327802910),(1076,1139547611097399480),(1077,1117010363989803073),(1078,1135022013384884302),(1079,1139547611231748312),(1080,136352327802993),(1081,9187528005075795230806),(1082,136902151168153),(1083,1085473624679514269),(1084,100617327558790),(1085,1135039057694302232),(1086,136904768676024),(1087,1135041812513890484),(1088,117659421892654),(1089,529900599445647248913774854158),(1090,113261375381550),(1091,14094557323),(1092,1135007723424800798),(1093,1089990421198307488),(1094,1103483076057931942),(1095,9298212941231439749181),(1096,12886327359),(1097,136353267253343),(1098,136353804124255),(1099,64684615430580104554086422),(1101,116560246309013),(1102,216198623187427342),(1103,133056343752823),(1104,15772155967),(1105,106115154485418),(1106,101167351906451),(1107,101167351931027),(1108,128656955023566),(1109,4611978786491785805853),(1110,1116994424628682904),(1111,599233709660938544267798249534),(1112,116010826260627),(1113,7084382990303103352984),(1114,14497095833),(1115,8929070908473007734847),(1116,118211661627592),(1118,1654923),(1119,5132063721132225743676524686115022),(1120,12416622746),(1121,7896039728446677811286),(1122,8966171562752638926986),(1123,1859759),(1124,36876591452328371157786674),(1125,139104395690157),(1126,9335106444226829901962),(1127,9150639008432972570679),(1128,106115221553305),(1129,133056813514957),(1130,4464503913093844484121),(1131,138554707361915),(1132,6604465837232668205078),(1133,6973445756352803045408),(1134,1116998270905163831),(1135,133603012305062),(1136,35667111987164711735386134),(1137,38690090871222504912248857),(1138,1695883),(1139,3800308532600788828174),(1140,9335169527061702738093),(1141,3800308532600855977998),(1142,34155954712645874974072846),(1143,544971292731113504),(1144,139104597450987),(1145,864757652734271518),(1146,4169243409676597600270),(1147,14430060691),(1148,1117027414004408500),(1149,4353683833214512390169),(1151,1720467),(1152,16980476085),(1153,1139547061408858324),(1154,16980025523),(1155,1103514963975757970),(1156,968375087236792473),(1157,6604465837232668205094),(1158,106114684657824),(1159,16175005903),(1160,129206710821018),(1161,53802881146522191408857120),(1162,1053940181017772170),(1163,6789226075724599992455),(1164,4169392038360845123601),(1165,16980541633),(1167,8486466157489234174016),(1168,1080969473349263407),(1170,9039481123398356893752),(1171,76471494642924290768175160),(1172,83568722632727),(1173,381321197699219745740507365398),(1174,134704738697416),(1175,119311441715403),(1176,118211661652119),(1178,9187577558973267247304),(1179,9298280542513307254996),(1180,972895730905194646),(1181,133605092835482),(1182,6825826766117115674646),(1183,134704738697353),(1184,14564384972),(1185,118211594215559),(1186,133054732320863),(1187,936862535705477262),(1188,968389382498336903),(1189,106114684625049),(1190,128656685744223),(1191,16711885004),(1192,12013748371),(1193,1121515066820534441),(1194,64986847079175384900698247),(1195,8486326530506415587462),(1196,972895731106586831),(1197,9039481123398356762680),(1198,601702334265841999153923293240),(1199,106115020226720),(1200,8855306449626147848336),(1201,1135043461982617789),(1202,74960522106096258303393944),(1203,16174973137),(1204,133602945056918),(1205,1117010369090683032),(1206,4280162597888548659275),(1207,4169243409676329164814),(1208,529881862313000388621442007054),(1209,14228742304),(1210,133602945089690),(1211,106114483306650),(1212,106115221528736),(1213,1646752),(1214,1139547061408858329),(1215,128657021845651),(1216,136905506873549),(1217,16174997664),(1218,139104933011692),(1219,954875282531164297),(1220,977398780709625990),(1221,133605160050838),(1222,15772262554),(1223,16309199002),(1224,553978492321464352),(1225,136905573990569),(1226,118211594494102),(1227,6715398548333900587023),(1228,133605831098551),(1229,13758898321),(1230,1135040161366630486),(1231,1089999762885664792),(1232,128656954998988),(1233,133605831123122),(1234,4464404833902378024992),(1235,1080982672120594589),(1236,4501537040869876047934),(1237,563012083009732682),(1238,106115221397657),(1239,14564294809),(1240,16443154602),(1241,139104597450957),(1242,1089999768120156262),(1243,134156727894199),(1244,28412671625748202878320657),(1245,28412671639259001760432145),(1246,115462614130842),(1247,1135041812513849533),(1248,1094503914349478027),(1249,869295894494912657),(1250,1121521114201645228),(1251,1035925232752582790),(1252,119311173255368),(1253,1080949682677350433),(1254,5718882510104550432793),(1255,824251651682672790),(1256,100616656593031),(1257,100067235586094),(1258,544997684231815238),(1259,13893116057),(1260,9187577559523492823249),(1261,128657222615135),(1262,15503900767),(1263,130307631440010),(1264,4538191809097435963421),(1265,118761685926023),(1266,139100369076378),(1267,6825871834553210798184),(1268,14497210569),(1269,106115490054297),(1270,8486475169637500305608),(1271,9187577558973267239112),(1272,16711868624),(1273,8486331036855090659496),(1274,75264561531089017328173244),(1275,1058470721364090935),(1276,75263602093177718186983494),(1277,15906521293),(1278,614427),(1279,6973445756351863447584),(1280,15906570445),(1281,954876934013632654),(1282,391843957598208031),(1283,16174932128),(1284,136903761977547),(1285,133055269232670),(1286,76171514204269013099806900),(1287,616566985978800279435137892556),(1288,1654867),(1289,1121502422369616022),(1290,106114818744474),(1291,3468235600881277681689),(1292,1035913683047555097),(1293,15772303565),(1294,1080992019110232231),(1295,623997044361407791257462669479),(1296,1040450275608289415),(1297,133605092581515),(1298,9298276039463033012434),(1299,38688024583653881836445721),(1300,38690090632502035968401433),(1301,544999334170386520),(1302,9187514494833246453960),(1303,508950193568473105),(1305,8486470661088258187398),(1306,1040450275608510671),(1307,117657945497624),(1308,9039422568905612976210),(1309,623986464931924225894860177440),(1310,95668317331519),(1311,1761427),(1312,4612217506412920291390),(1313,4464404833902377828377),(1314,139104932561077),(1315,113259898986520),(1316,4722659247085215547417),(1317,1121530462130938039),(1318,1121523863249158325),(1319,1121523865061089449),(1320,869296444452053116),(1321,4353683833214512390166),(1322,2914864804417272758289),(1323,4612217506411644985406),(1324,4722915973707069898807),(1325,968387183340732511),(1326,139104060072091),(1327,127005270589486),(1328,945803754194862111),(1329,136903761993935),(1330,1121523865061171369),(1331,9335174029561080512725),(1332,38690090632502035968426009),(1333,12215099455),(1334,1139544862251368652),(1335,1139543761196081361),(1336,869296444452053046),(1337,139104933011649),(1338,4722659249833927507985),(1339,139104529907893),(1340,12617728051),(1341,13758603409),(1342,1053937981860438159),(1343,12507189738243388162054),(1344,810743601982406702),(1345,810742502202212376),(1346,3210012709046534217745),(1347,3210012709046735552537),(1348,3210026236888182112281),(1350,391858801005035551),(1351,1121502421899804825),(1352,1053941280395296874),(1353,16980476097),(1354,3210012722241076453390),(1355,1089977225380692082),(1356,132505245696204),(1357,7748024358212601110553),(1358,4464643538428000198681),(1359,132504104575136),(1360,16712081568),(1361,139102516641946),(1362,16980541597),(1363,1121502422705234089),(1364,113259362115600),(1365,14094573775),(1366,4612231017211802476632),(1367,139104463011997),(1368,98967590625448),(1369,1135043453794582643),(1370,698105774689484831),(1371,1139547610761756872),(1372,1089971177127100555),(1373,115462547013771),(1374,100067302817846),(1375,9150233644879191466009),(1376,1139547061408899277),(1377,9298280542513911234761),(1378,9335174029561348849864),(1379,5111783787408652625986082192081064),(1380,139102718107841),(1382,927840490828922958),(1383,1139544311555875029),(1384,972895730301067417),(1385,1139544311555596466),(1386,1925259),(1387,133055269994698),(1388,9335106441478050889866),(1389,139101174317210),(1390,12617924765),(1391,1040450275608019079),(1392,1089975025887764626),(1393,1089971176791556242),(1394,972895730502123655),(1396,103365838348427),(1397,129205234016395),(1398,1121523865061171353),(1399,133056679297229),(1400,16174973088),(1401,1089988771796566162),(1402,8929278091650200658094),(1403,8633923001094430376107),(1404,8486430115490425069607),(1405,129205569691802),(1406,9187564044322335940742),(1407,1139547059328131242),(1409,616564265785070719723181252782),(1410,16980467885),(1411,73148646126795141430788234),(1412,8929278091650200617164),(1413,16980582581),(1414,4219246330294658328979492876402824),(1415,139103993348301),(1416,1089974476131958954),(1417,76473598085222830704083124),(1418,8929151952371149299727),(1419,139104463184077),(1420,3210089279036695240729),(1421,1121523315305275561),(1422,117109666349102),(1423,136903627743435),(1424,623997044361407791259610415304),(1425,216198623187427345),(1426,1139547611231748280),(1427,9150548930945954291766),(1430,16980541613),(1431,133603280740506),(1432,1139544862318100653),(1433,106115221553325),(1434,8966153548904489402536),(1435,9298280515572386422961),(1436,65591162523119250050326668),(1437,9150688575523980214422),(1438,60453412252694212653424774),(1439,134705946730703),(1440,133055269953741),(1441,1121530462131069129),(1442,9335169527061300281544),(1443,9335169523761154588851),(1444,132506856341708),(1445,139101174382762),(1446,1121502422705299616),(1448,1121529913046376658),(1449,1139547611097563345),(1450,133602072543379),(1451,14094409907),(1452,139104530219221),(1453,1121523315305160857),(1454,130306356682952),(1455,133056343490679),(1456,116009685147786),(1457,136905439781066),(1458,972895730904776839),(1460,76471678813087315517464590),(1461,118210788794518),(1462,1116992773347090489),(1463,129204563075226),(1464,38689795484596856615723040),(1465,12148097178),(1466,819754099772031030),(1467,12953403549),(1468,133605831155925),(1471,1654931),(1472,133603280724138),(1473,13892845713),(1474,106115020071065),(1475,133603280502931),(1476,596758433233548811791408177292),(1477,139100838830253),(1478,16979992749),(1479,8966135533403448066102),(1480,136905506963637),(1481,869298644146520118),(1482,12617859219),(1483,127005807689782),(1484,396364601467789343),(1485,55617339886177951920021518),(1486,626472622208523650899014746256),(1487,1103514961828012178),(1488,9298023808193931870364),(1489,9298023808193931911324),(1490,824252201505603735),(1491,98416425255046),(1495,133605831139506),(1496,133605831139509),(1497,16616688737389691836617105506075492358),(1498,4169256924873861890073),(1499,1040432681274695830),(1501,968391031765778567),(1502,914324740788543586),(1503,8929093426470473384082),(1504,1040449725651321031),(1505,963853886832238615),(1506,963870386016215063),(1507,810742502202146832),(1508,132504104665261),(1509,128107534688406),(1510,508942495175229454),(1511,1035926881885814886),(1515,118761484574880),(1516,644048834796052518),(1517,38688024583653881232490513),(1518,139101979771053),(1519,16711803040),(1523,1139547611231699127),(1524,13557538995),(1525,1139547611231772898),(1526,79170139185167),(1527,113259361722383),(1529,12215238719),(1530,2914864812663677116438),(1531,232756605958232869567396569113),(1532,968374537145409671),(1533,1703969),(1534,1135039056150757441),(1535,134156727894231),(1536,7600923311624432263215),(1537,927847080649941007),(1538,864790096045736000),(1539,1089970077414260850),(1540,869293696008708231),(1541,73147133340642768407642226),(1542,7121253958802984001682),(1543,98967590600734),(1544,1139516820879220896),(1545,8486466149785069477952),(1546,9150620988537844391975),(1547,14094532783),(1548,11946770579),(1549,16309215386),(1550,544999333566079032),(1551,12416622762),(1552,105564861235264),(1553,7084360468456138932288),(1554,133605092892873),(1555,824256600088977543),(1556,355825057190371342),(1557,76171477315281164491440278),(1558,9335142472474495918250),(1559,139100838797483),(1560,1139547059328016557),(1561,833262149740863630),(1562,4722659247634904252433),(1563,38689795484596856615796783),(1564,134156727500975),(1567,923341288442667156),(1568,563016481593081918),(1569,1121502422503882887),(1570,130306692276427),(1571,8929070910122409279634),(1573,56825785946331477107466278),(1574,139104530219189),(1575,1974499),(1576,8929043885775060680850),(1577,963870387493060671),(1578,1139547611231781052),(1579,1094503914685259949),(1580,7600878270131204579382),(1582,106115221594272),(1583,6494042137350181625991),(1584,139100838895797),(1585,788223404620783751),(1587,57126467852216594332057647),(1588,106115020177568),(1589,131953610063935),(1590,1121502421899878560),(1591,14228791441),(1592,299617156619161784526542594073),(1593,139101174407328),(1594,9187577558973266985127),(1595,869298094524981419),(1596,7969961829223346929810),(1597,1121515066820567210),(1599,38688024583653881836462109),(1600,7114375198),(1601,38688024583653881836462105),(1602,828762948294066311),(1603,1121523315305357481),(1604,1139547611097038878),(1605,16979935389),(1606,139101174431920),(1608,139104932954293),(1609,1139547607875846313),(1610,9334917296340142850192),(1611,16175005908),(1612,355810761995763743),(1613,3468280645673778593809),(1614,532543),(1615,1139544862318485692),(1616,1139547611097538777),(1617,1139547611097571545),(1618,544983389170819097),(1619,1720477),(1620,516143),(1621,133055269232695),(1622,136355549028417),(1623,1035911484024561697),(1624,869298093920878737),(1625,8597218685024632193230),(1626,1139516820946280621),(1627,1085473625149415454),(1630,9187406391946964574286),(1631,134156727763127),(1632,136902151209113),(1633,972895731106341011),(1634,963875885588070463),(1635,8892199938323725557814),(1636,118211460300960),(1637,9297843626821280489496),(1638,927841582420713487),(1639,1139545409590984885),(1641,3210012709596625575950),(1642,26297051306314062910111761),(1643,508942495779250208),(1644,4612217505313006010430),(1646,4722884455656973852734),(1647,1080994218401956011),(1648,124806113878154),(1649,1117027411990945981),(1650,9298276039463032750258),(1651,6825858292964244324381),(1652,74960522106096258035064984),(1656,9298194954321929101383),(1657,463918595744325646),(1658,75264635363083714307678375),(1659,16174547097),(1660,963817602411536399),(1661,3800425643785434161174),(1662,106113676853264),(1663,128656955023564),(1664,963853893275631759),(1665,9298276032309361516649),(1666,1099011915244781735),(1667,8560262133286209257536),(1668,139103992930461),(1669,76171514204269011489185942),(1670,9150675058121249792105),(1672,1116991675178483832),(1674,9298249001915302977622),(1676,819740354534367366),(1677,833228057832972320),(1678,1121528811319910573),(1679,16980058293),(1680,15772278931),(1681,12617703571),(1682,1053945678844510380),(1683,1053948427959181486),(1684,1121530463808970936),(1685,136905573728409),(1686,9298276039463032791223),(1688,76171477315285562605101225),(1689,117659489091670),(1690,129206979223647),(1691,13691519129),(1692,463901001410535438),(1693,963817603619627039),(1694,64684652625860011387723862),(1695,117659489140822),(1696,792729753094307879),(1697,1310747),(1698,1139547061408235673),(1699,4169256928722756698144),(1700,14497251535),(1701,13892821145),(1702,1139547611231355033),(1703,1253521),(1704,106115490029721),(1705,139104932602037),(1706,127007955222614),(1707,1121502422705283232),(1708,139104530112700),(1709,963870386016665623),(1710,13893116049),(1711,8892294461130415529999),(1712,1089998668676251814),(1713,623997044361407791257462661287),(1714,139104060121269),(1715,136355683942519),(1716,626472924366146514227314466984),(1717,76473708765675175179354262),(1718,64680704545181797533999146),(1719,103916131229862),(1721,13960315033),(1722,9335142502163591880850),(1724,16174989407),(1725,16711778464),(1726,117660629778465),(1727,74960116007446329566691358),(1728,6752197464743073595422),(1729,475423986523432632772171399199),(1730,824257149844938920),(1731,100616723824797),(1732,9298023803246062305434),(1733,7600761188634916823101),(1734,9335174031211085889705),(1735,76169041809058652980764698),(1736,806192165813674015),(1737,3210089283435748392991),(1738,1134992876326101017),(1739,510089331044808486663254966294),(1740,106115221528730),(1741,1135007169910759478),(1742,126456051982423),(1743,864786796167815192),(1745,1089999766509543502),(1746,9150404794861318774800),(1747,8633923003843008102568),(1748,828762946549137542),(1749,7600923328665922953231),(1752,62264992764290038153609247),(1754,3712052378168065885312100885331982),(1755,1094501715393568937),(1757,113260100632654),(1758,134702188298408),(1760,1117025762320244814),(1761,76171514087164425457295539),(1762,133056611442718),(1763,8523220015904585826442),(1764,8634098644228005576842),(1765,129204831051806),(1766,1121529912375025817),(1767,1135039063197180016),(1768,9150512902143969075257),(1769,126458199982199),(1770,810742502202245148),(1771,4722659249833994739744),(1772,136354877857822),(1773,1080962878159519856),(1774,133053121749022),(1775,126456051982451),(1776,8892199937224146821292),(1778,1089999767046414422),(1779,1139543762806513837),(1782,8633923002193740660904),(1783,1094498966950027442),(1784,138554169581598),(1785,1080963428250927248),(1786,8855364976073895190575),(1787,129208052138062),(1788,106114483224721),(1789,1139543209829400749),(1790,1035927980054863896),(1794,26297051441430848226975769),(1795,1139516820677820584),(1798,9150548929847785488503),(1799,76171514204247570341306537),(1802,133055269953655),(1803,1116998823144915064),(1804,76473745663672969002844328),(1805,1135044008248533152),(1807,1094475325906215047),(1809,70126220951343373172916375),(1810,9298276039463033053394),(1812,136355684073591),(1813,72544072590572630381633702),(1814,1117025758159495184),(1816,76171477310785256680046654),(1817,15906480282),(1818,75264524637588223578980520),(1823,1117025764601946224),(1824,1080990362393010288),(1825,1090003066655006832),(1826,1089997567486255182),(1827,1040450275608486038),(1829,69520355917831526730317998),(1831,9334921797192467710102),(1835,8855504605810728960144),(1837,616568195125877223662843969680),(1839,129202817450008),(1841,623996742129952889802278699058),(1842,869298094524801169),(1847,1135024762096869462),(1848,4169428079254035374094),(1849,7637780809462840443014),(1850,1080990368768385136),(1851,1080992568866095151),(1852,14228750496),(1853,9150512881256066572303),(1854,4722659249834531618863),(1855,4353679326865904680982),(1856,9335147007963584700620),(1857,355810211233259542),(1858,130304208887976),(1859,76473413397076021429518480),(1861,1053939631262097546),(1863,3800421136337515962385),(1864,4169428079254035619857),(1865,963835197752107030),(1866,76171292622640105196544178)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f4549895515bd 0x20cc1fb8a0114b6 0x79427341af89a6 0x6bc1d183b707a6) (w 0x6be63788330afa 0x3fc192803b0271 0xd5c06181a70016 0x27bc25e8a9306b2)) (q (w 0xfdc5008a5b13ea 0x134c6378967073a 0x2c2c419802114de 0xf4c51c86048187) (w 0x6bc27880c30746 0x29c0a08a6f117e 0x10f4272894d128a 0x20cc454844512ce))) (q (q (w 0x100401040a78042 0x2aec064812e8187 0x278c240812f8976 0x20cc2178967088a) (w 0x120450d812e835f 0xf92097c83313c6 0xbdc1798a470346 0x15d408b428f8996)) (q (w 0x18e444985b7051e 0x1d3c26989450c86 0x8405380c3035e 0xf442ba8b20822f) (w 0x6bc0978445022e 0x29c01088330186 0x2fbc47640c38c2a 0x15e42ba888509e2)))) (q (q (q (w 0x1d3c2228c6f1552 0x50453781af025e 0x191c01080a70186 0x5c2010c4cb1066) (w 0x3a438b40a781d2 0x1f0c30687208187 0x18fc32187b30f76 0xadc515875a822f)) (q (w 0x1c0405386c882e3 0xa4655681af8c8e 0xa4436780c30e0d 0x1bc08b8171035e) (w 0x1b4208bc07d0af6 0x191c3b18709014e 0x30c36940a780de 0x45c38587650f72))) (q (q (w 0x13540be84e9014e 0x4fc20b857f00fa 0x12dc25e843d08ea 0x1274243806f125e) (w 0x842b889f10af6 0x53457f81a68187 0x26404b85ba822f 0x87c0538aff022e)) (q (w 0x105c2bf807d00c2 0x12dc25e8475027e 0x1354497817d16fe 0x12744f880c306ca) (w 0x842bb80210ae2 0x13243ab4097899e 0x1c1a04cc06f0dea 0xed429440a78992))))) (q (q (q (q (w 0x15c43f2857b0bea 0x2d044a78895090e 0x30e01080971062 0x45e0108d350279) (w 0x45c06185710a5d 0x8404b8b41129e 0x13741444097899e 0x2aac04b40c38a92)) (q (w 0x111441641178042 0x4f60108097022e 0x2a4c2c88ce90ad1 0x29a0b8c1a7069e) (w 0x29e4188d150b6e 0x30a0d7c57b0041 0x1f941da87a312da 0x20c401080970856))) (q (q (w 0x4f44ed8895014e 0x29c0d785f4814f 0x29e0108577027a 0x30e35284c90d31) (w 0x45c22589071269 0x20b42158427035e 0x4f4010809714c6 0x20460740a7814e)) (q (w 0xf941798918822f 0x2abc0b889d7035f 0x1f9404c842300de 0x5f444a842d0186) (w 0x29c09e852f09a6 0x5c601080970856 0x2cfc317834f035d 0x14bc269817d02e2)))) (q (q (q (w 0x10ac3f28099112a 0x10b409e80c3105a 0x4f60538021012e 0x29c09e85771589) (w 0x25c21584270846 0x15bc3a740218042 0x113425b83dd1356 0x289426d84e10042)) (q (w 0x25340a089a10742 0x133a04bc021089a 0x113425b8097125e 0x24bc4ac40978042) (w 0x113425b80971152 0x68c51b40978042 0x26417b82f307ca 0x4f604b89dc814f))) (q (q (w 0x17d42b8880d0fc9 0x20cc26a80a7027a 0x121c04b8831112a 0x20b42248aaa827b) (w 0x20cc010813d0283 0x504267413d812e 0x25c419813d0042 0x121c147895a812f)) (q (w 0x27ec26784d50c56 0x18e444989a11152 0x8422680970c86 0x8422684b7105e) (w 0x17d20a0cd79027b 0x20cc31c857b1016 0x356a053c7e5014e 0x50405341719252)))))) (q (q (q (q (q (w 0x225426a84cf090e 0x3a0441640a7827a 0x29c21581418846 0x8404b813d1066) (w 0x27c44ac88a8812f 0x11ba053c44d0936 0x90c04086fd1252 0x10f404c86430c8e)) (q (w 0x4f604c8881039e 0x4f41d28bd9082d 0xf940d280c300e6 0x73c419864705e2) (w 0xb4c51b80991102 0x22040e786430c8e 0x17d4037809902e2 0x12dc2b8857b0afe))) (q (q (w 0x133c2438a09095e 0x84053883317be 0x15ec49a406f812e 0x109c4168a630b8a) (w 0x29c419806f0856 0x4ba037c021012e 0x11343f68a1b1282 0x1bc079806f0042)) (q (w 0x1be0b882d28043 0x2d144a0844d1435 0x11244d040738926 0x2db41be40978742) (w 0x29e5e087ce8133 0x18244c988b30b59 0x3ce24e84d28187 0x4be2e183270471)))) (q (q (q (w 0xfc209ec3c908f9 0x109c56241af87ee 0xa3e19f8e7c8513 0x1d42148c0210c91) (w 0x192c3e342b791ba 0x9424143278ca2 0x4040d340298052 0x192c32687c4876b)) (q (w 0x6240c1869687a3 0x1d442f5876e87cb 0x108e1ad8d568803 0x1b7435f817f0ded) (w 0x11d60c386b288df 0x293a264c28318d9 0x10dc26b44cb8a3e 0x1e3c2f5875489d3))) (q (q (w 0x1934327877289e3 0x181427d85aa8a53 0xc844a98c6c89f7 0x152619387cc8a5f) (w 0x1eca23ac18308e9 0x62435145a18bba 0x1e5a2ddc7690df6 0x1dca2fac7690ca6)) (q (w 0x1fda306c871195a 0x840ba46238772 0x16862d087c482eb 0x1e4a31cc10515c9) (w 0x1c1231fc7970ca2 0x164a321c7090ca2 0x694274464784fa 0x1edc32887b289d3))))) (q (q (q (q (w 0x194420e86ae8c93 0x1c5e1408c6c8d2f 0x21943e686530ef1 0x1ad40c686d48e43) (w 0x1e62237c46f08ea 0x248412044759b16 0x60c3bc474f97de 0xdac5b847cf8dda)) (q (w 0xf461e885488fcb 0x152636f817f0d85 0x1fb635381cf0d3d 0x1fde14f82130e4d) (w 0x2b7a405ccc318f1 0x1fdc19b480d81fe 0x840bb47f78672 0x78c082896882ef))) (q (q (w 0x20c60068914905f 0x1d7c3828bf70d99 0x4fc0bb48338042 0x14a45fe877890cb) (w 0x21c610c81b28a53 0x2012440c1890e01 0x73c3af488595f2 0x8450b48938f66)) (q (w 0x22660478176912b 0x203a454c0211375 0x3a45fa480f8042 0x1b540c786989167) (w 0x120c0718bf4831f 0x22fe4b089649177 0x386246eca550d3d 0x19c08d48ed87c2)))) (q (q (q (w 0xf940c748fd965e 0x17842f387c8831f 0x1d842ed876287cb 0x40c0d9491987ca) (w 0x5e248ec2e917f2 0x8423541798042 0x5ce010817288d7 0x11c20bdc02102f5)) (q (w 0x8423944718042 0x11b6010846c88e7 0x102a204c0210811 0x843f3440b8042) (w 0x248e0108a568fcf 0x2962499c0211881 0x8402449358042 0x25160108cd88093))) (q (q (w 0x29024a6c02119b9 0x846cb49538042 0x1996010866492ab 0x26e24adc0211935) (w 0x844d449618042 0x1fa601087e892db 0x13ba4d4c0211c61 0x8474944ef8042)) (q (w 0xebe01083ae9373 0x22ba009c0210025 0x8401948af8042 0xce66987068043) (w 0x182431782bb180d 0x157c1d185cd1326 0x27c43d149bb8aba 0x21dc2118c0693b7))))))) (q (q (q (q (q (q (w 0x26ec31544238992 0x147c53248778b9a 0x38d4459876093bb 0x2772459c74b0c76) (w 0x70c28f8321141a 0x22ce45989dd8b1e 0x22cc0be84230989 0x1e5454b8cc10d9e)) (q (w 0x27742b9856f0ae2 0x68c25784d28847 0x108e21187069167 0x27d626a86f109a5) (w 0x301c1428b150065 0x12bc3d1822f0d9e 0x133c4f88c910c62 0x15c431d858d0b0e))) (q (q (w 0x27d40be85730e96 0x108c3ba864f0f96 0x325c65185928067 0x129443b458d92ce) (w 0x32842c64877873e 0x1f2c0198877192e 0xce21187750c9e 0x108e4c2855d0745)) (q (w 0x253c2b78a1b09c1 0x5c437a48778b56 0x193c3b54171978a 0x5c423649f58f4e) (w 0x310c2b08592941b 0x28344fa4a17870e 0x253c06f81b5142e 0x18dc301896709aa)))) (q (q (q (w 0x180e24d84af090e 0x285e35f864f0da5 0xe2c15a834b0e4d 0x28de31b846a9463) (w 0x28dc678864f123d 0x147c2c58a3113ea 0x126c24386030c0e 0x34c2b789b70ae2)) (q (w 0x21dc21e8c4f0b5a 0x11c22c5c4ab0846 0x21de31b860381da 0x11b24dbc1cf1cfd) (w 0xa940844a31887a 0x11410481ed0c4a 0x28de0b8847083db 0x158460781ed023a))) (q (q (w 0x18dc6698cb70b26 0x28e65f784e10c76 0x28e22b0c5610c8d 0x12f2323c6b50a96) (w 0x18ec2c983f910ca 0x2f3c1d58a389483 0x29041418a83159a 0x2fbc2b985c70c8e)) (q (w 0x5e2323c5610ae2 0x7b408e8a3982e2 0x191c33b86fd0506 0x18ec4cd8bef0ac2) (w 0x154c2b884e10b8e 0x1c2a0f6c17d0ae6 0x191e31d87991c0a 0x193c37b8c0319a5))))) (q (q (q (q (w 0x7b44fa8a170c8e 0x259c4a78af102fa 0x15bc2b885730aa6 0x12bc24d84870c76) (w 0x18042fe84ab0846 0x7b664b856d0b16 0x108e3cc864f0ed1 0x154e385864f0ded)) (q (w 0x162e0f684a5099d 0x17142c585890c09 0xce01981ed094a 0x1bea0f6c3ab08e5) (w 0x162e3c58755140a 0x1e743808a050eb5 0x1ad450286bc9483 0x283a52bc6c5148f))) (q (q (w 0x15c464b84cf0742 0x38d40b84a0f8ada 0x16544ee854b02f2 0x18dc2384a598c76) (w 0x277471a817114b2 0x2bd447f4a598b2a 0x2840188a59103a 0x27c5f78e3503ce)) (q (w 0x266c445804b02fa 0x2b5c1e08b0907d2 0x121c252849b0956 0x27744598049141e) (w 0x15c42b6856f0ae6 0x12e01985950c76 0x12dc4eec3dd0811 0x21de1d5887694b3)))) (q (q (q (w 0x18dc52dc3ab08e1 0x2a2e040817894cb 0x42400883491a45 0xd4171815902ae) (w 0x2aa61888d1d0a1e 0x1c02555ccf90d49 0x18ec1204aad91ce 0x376c32687369577)) (q (w 0x2b7e190831b1597 0x32341a7831b1621 0x2b9418d851295cb 0x1e64289cc8d1926) (w 0xc6c109867695cf 0x1e9c6468c9315ca 0x1ac44b0870a95cb 0x5c42bf864d15ce))) (q (q (w 0x18ec0be81a50346 0x25843c94ae78a26 0x2b9c57fc7050d56 0x6940be863b0afe) (w 0x2b9e0d181710096 0x2bfe0b8863b15fd 0x1ac438589610f31 0x18ec57f864d14e6)) (q (w 0x5c402581a502fa 0x2b9e573857f0346 0x445a5864d1041 0x1c9c5588ddb001e) (w 0x46138826b1812 0x2bfe57383850669 0x181c255857d0a49 0x2b9c1c382710c12)))))) (q (q (q (q (q (w 0x92457f4b018096 0x12c0088b010572 0x15ec5af401195ce 0x128c2694ae7858e) (w 0x1ba257fc3e51956 0xe942054b018326 0x182c68d8774962b 0xf9465584a315da)) (q (w 0x2bfc0be856f0f86 0xb1c5af857d0e96 0x2ca427e88ba9653 0x1d2c57f817d1bba) (w 0xb1c5af86450afa 0x32ac2518ae70f2a 0x6e420544fd87ca 0x22ee19f87e48373))) (q (q (w 0x2bfe163857d16bd 0x1d2c594c08f0fcd 0x3a4573879515fe 0x2bfe27e86cf030e) (w 0x2cae322863706f9 0x2bfe1638aff1bb9 0x2cfe041818502f1 0x1dd45a7c1a509a5)) (q (w 0x15f40244aff95fe 0x126c57f86ac96bf 0x191459f8cab07ca 0x37740748ae70f2a) (w 0xf9627e86cf058e 0x2d4c2b789f1113d 0x21a41858c070abe 0x15bc44f849b0996)))) (q (q (q (w 0x28b227ec3e50ec2 0x2b0c2158967088a 0x15bc44f849b09fa 0x15bc3da85e913b6) (w 0x27bc22d89588857 0x126c2158427105a 0x5d2213c9f10af6 0x97c5af44fd827e)) (q (w 0x1d8454b868a92b3 0x1f40bc49db87ca 0x2b9e3f28b5e9587 0x102a213c4271c29) (w 0x10ac3e185b908d2 0x1c1c2138795011e 0x68458c86ce88d3 0x109c3ca817d08d2))) (q (q (w 0x13622dcc7a30e0e 0x4dc2308aff98de 0x12bc6958bf501c6 0x191458c86cf062e) (w 0x109c3ca83e50ec2 0x11862dc87a30e0e 0x61c0c18b010d9d 0x11a2230c70708c2)) (q (w 0x1e8c23086ad0312 0x5f426944618e0e 0x16e624d84d288d3 0x1641204b1988c2) (w 0x120c33083a51852 0x1f9c07180e701ca 0x4e202cc08f0c8a 0x11c30b850105ca))))) (q (q (q (q (w 0xc5c0d088130906 0x16436784b10202 0x109c3ca872f0f0a 0x17bc21587c304ba) (w 0x288427685f108ca 0x11a41f287611636 0x27c458c87070936 0x88c1bd404788c2)) (q (w 0xbe417f86630032 0x1b3c338825d06fa 0x11a458c8047032e 0x1184232849b0bde) (w 0x191431b872f0f5a 0x10ac3e185f107ca 0x38c4b0401989da 0xc2c4468608808f))) (q (q (w 0x191400c8b5e80b3 0x28c6f989da8033 0x72464c40a38386 0x2d341c88d6f04a6) (w 0xc4405186ad034a 0x1d843ba857d0e96 0x1e54215801907ca 0x301a051c707084e)) (q (w 0xfd45a68391045e 0x2cda072c311034a 0x11c17340e7869e 0x11e04782430392) (w 0x3943568959030a 0xc442be874b0146 0x10ac3e184270f2a 0x1dd443a86cf0c8a)))) (q (q (q (w 0x1c1c1f287610032 0x292c1a789be8033 0x302c12580588147 0xc4445880a30d16) (w 0x227c24d8a4b08b6 0x1ab202cc3e50ec2 0x5f40d28253008e 0x1c1c3228b4d0d16)) (q (w 0x1643a583110f2a 0xf943b082f51966 0x6444f849b084e 0x106427786ac808f) (w 0x11c16084cf01ca 0x32cc02c874b011e 0x191431b82f51496 0x1f0c1f287610c7a))) (q (q (w 0x109c3ca87070856 0x6444f849b0f6a 0xc5c64186ce808f 0x18dc38383e50ec2) (w 0xcfc02387750c8a 0x2c7c5f4405985d6 0x116c50e83a305c2 0x182c2678cb307a6)) (q (w 0xf943b080590c12 0x227c24d84270856 0xff431840598032 0x139c59083a30147) (w 0x182c659845b13e2 0x126c213842b0c12 0x16602c8019113e 0x201c35680e31151)))))))) (q (q (q (q (q (q (q (w 0x1f7c35640e5886e 0x28b44f7845b18de 0x1b3c0c389f101ca 0x1dd402c82eb062e) (w 0x1e5400c889f008e 0x191431b8707084e 0x10ac3e183e50ec2 0x2c6c4c485088033)) (q (w 0x280421d40478a36 0xeec2b784cf0c62 0x12745b587cb076e 0x1ba40d383430202) (w 0x359c1d787751c52 0xf943b086370032 0x6243ed4059867e 0x1914367830316be))) (q (q (w 0xebc3ba8e290f92 0xf943b086370032 0x15f471440e58e0e 0x2f6c3a542e58032) (w 0x3940cb805905ca 0x1dd471681890c8a 0x1d8431b8019075e 0x1d2a02cc70707ca)) (q (w 0x624714857d186a 0x1dd436783030e0e 0xf943b08637075e 0x3cc00c8e2d0f92) (w 0x16600c8d6700b2 0x646b381a101e5 0x15bc714405980b2 0x335c5af40e58032)))) (q (q (q (w 0x61c714864505cb 0xebc3ba83030e0e 0x1f241f287610c6e 0x1f0c02c86cf0032) (w 0xa64054401981ca 0x94418a8d8480b3 0x4140ef8bf905ce 0x3960828b648153)) (q (w 0x1f9a14cc5730091 0x2e9412842f981c6 0x1bca17fc21902a2 0x2f2c29243b782a2) (w 0x109e13486ac8777 0x10ae003800d0211 0x15c00d81f11765 0x5dc1218241016e))) (q (q (w 0xdf41bd82b102f2 0xa4202bc08f0037 0xa0460341f18032 0xc7c18c8c068563) (w 0xf601e8c0688c3 0xa42158c2b10721 0x23c0bd44b18ca2 0x140609f817a89df)) (q (w 0x17be6378459194d 0x5f426a817d09a6 0x1ab40c287068cc3 0xeba330c6cf0cc2) (w 0x8d400e466385ea 0x19842628706803b 0x11543ea84b8898b 0x1ba40b280db09aa))))) (q (q (q (q (w 0x127425381330302 0xa0445a81ff0d5a 0xe341c88707098a 0x353c35640db82fa) (w 0xd6c0b2c6e90302 0xe3411780db180e 0x1c1c262817d0722 0x1ab40c086e881b7)) (q (w 0x5f41c0827b187e 0x131409689af08c2 0xe3c1af816483ff 0x1184383817d03fe) (w 0x5f426984c501b6 0x1ba4280816681b7 0x1d2c35681810102 0xe04135827b0462))) (q (q (w 0x118428e80e30e0e 0x13140be80db0246 0x13140be8461121a 0x1ab41408a9681b7) (w 0xe3438386e90302 0x26b40be80db0722 0x35a06dc4c501b6 0x60c580412387fa)) (q (w 0x59606d87750e0e 0x1c1a0b3caef11ad 0x1dd40b286ad0312 0x61c383416581b6) (w 0x36c3ba81650d9e 0x53430f845481b7 0xcf20b2c359194e 0xfe44be41ff8a86)))) (q (q (q (w 0x2ca2118c9410936 0xdac4b6435b81ee 0x131622084b68973 0x15a280c08f1851) (w 0x18d4320825d01b6 0x187e3d687850e5e 0x19861b5891b0ee9 0x1b3c19f830306ed)) (q (w 0x1294253862f0f92 0x117c330865504ba 0x23c422c8b4886ef 0xe8422f83770f86) (w 0x19861a187e486ef 0x1242009c8750025 0x39c43b944919952 0x19c62be85730ede))) (q (q (w 0x1f820b9c08302e5 0x3ac3b78ca919f6 0x1f6e37b851d0d7e 0x1a8409f818502e5) (w 0x944117826d0672 0xc546028c230fc2 0x1f6c24687770616 0x224465486f701d6)) (q (w 0x5ce28e86bf0cda 0x304a137c2a104dd 0x308c6c347db8afa 0x22c62bf8890911b) (w 0x23c61508333160d 0x237c10c88b105c2 0x2436336889103aa 0x225c243848d1a0d)))))) (q (q (q (q (q (w 0x3f412886bf0402 0x1dac0ea8645004a 0x19b445887690fb6 0x19c23edc0e31122) (w 0x9cc44bc6a10106 0x208c0a8851104a2 0x75437b826f0fb6 0x243445887690ed6)) (q (w 0x75417388910cda 0x102a3edc66d1122 0x15e43ed440b883a 0x107458a47db9122) (w 0x10241ee88bc9163 0x9cc3508083083a 0x1dcc2bf87690dee 0x1fa139c8910ae6))) (q (q (w 0x1dbc26e86450c82 0x9cc12880650afa 0x208c45087710432 0x1dd4170828d0986) (w 0x754173810511be 0x1fe33687db1122 0xb745d1851104a1 0x361c19e86f30e62)) (q (w 0x1c03f866d02a2 0x942139c8910432 0x1ddc288857319ea 0x13742cf85b50b6e) (w 0x1de45d185790ee2 0x54437980770e62 0x1dbc00386450c82 0x9cc01b828d176e)))) (q (q (q (w 0x19b444882190eea 0xa8c01b427380fe 0x224410c8273006f 0x209427042738cda) (w 0x7845b080c91332 0x144608e88df1046 0x167e26181051045 0x208a3edc2e70cd9)) (q (w 0x9cc3ed81df114a 0x225a3edc66d1122 0xd4478825104da 0x942bc876b0dee) (w 0x10142ad882303be 0x77c17088910cda 0x14442cf855b1046 0x19b444882730fb6))) (q (q (w 0xa840d8407f80fe 0x9ce17382e303be 0x1fe654807f0fc1 0x6c460c824d1121) (w 0x19b444882e903be 0x1a8433888908a23 0x1f404d80950ed2 0x1fc16b889102e6)) (q (w 0x15f433682a1036a 0x308204dc8910a22 0x191431d85fb0a1a 0x1ddc03f82eb1122) (w 0x18bc2db87788b3f 0x14346198c1d065a 0xbac3bb8b3b0656 0x15cc3b9809b0ed6))))) (q (q (q (q (w 0x147414b857d0ede 0xa8c3ba889100fe 0x22c22dbc66d0a22 0x9b435081310106) (w 0xc5405487730016 0x1bdc2db85730fc2 0xb5c15081b51952 0x19b403f8511052e)) (q (w 0x2a604d876b1122 0xa4243849b0b3d 0x1dbc04d876b0152 0x144415081b50afa) (w 0x12f204dc66d1122 0x26c054c06500c2 0xb5c5d182508263 0x2234379833d0e62))) (q (q (w 0x30cc003866d02a2 0x26c10c8c1f0262 0x5ca04dc07f1122 0xb6c28e84651a02) (w 0x15f403f866d0136 0x1c3441141319122 0xb6416d881f020a 0x224403f866d0136)) (q (w 0x1dac2ad813080ff 0x280203fc09b00fe 0x1614267409b8966 0x5ce22c81318c56) (w 0x11a288c31505c5 0x7040f5404783b6 0xb8a0f5cba11746 0x2584350451d8612)))) (q (q (q (w 0x8bc11a80b48b3f 0x19b644c80488b6f 0x28ea338c17d02e9 0x12bc24d87db8c76) (w 0x135453d817d0ae2 0x14a4390894f085e 0x20962b88528903f 0x18ec2b986470091)) (q (w 0x285c40f86ed031a 0x27d42948779095e 0x191e41287210936 0x1cea40fc59515dd) (w 0x193c669808f0ae6 0x5f42b884230c8e 0x12bc50b842f09aa 0x1c844a7849b13ea))) (q (q (w 0x108e2a9863b0a52 0x283a2a9c2430091 0x108e39085290846 0x1834211857b14cd) (w 0x126c294cd490ae2 0x193e2b8860c8c8f 0x307c58846478c8e 0x376c32a8c048e43)) (q (w 0x5d2412c2bb0e77 0x12ac306488d82e2 0x34443298c04912f 0x58e0b181a69143) (w 0xf8c2b8894f0c19 0x58c11c48a58a52 0x12f44168ad709aa 0x191c30684af094a))))))) (q (q (q (q (q (q (w 0x15c445284230a52 0x1c1432a86f682c7 0x1b3432a86be8a53 0x229609f882a8c8f) (w 0x22c63b586550f41 0x191c45888a50cb9 0x12942b883a30a52 0x684327849b0956)) (q (w 0x18ec26784d502fa 0x10b40b1464f82c6 0x21ae435876a82c7 0x28da0b1c1630c9d) (w 0x1ac45e464f8c6e 0x116454c48a5843e 0x10bc0b18a98921b 0x24324acc96708b2))) (q (q (w 0xada4b6c1630742 0x250458442b796da 0x194c3a8498982c6 0x15b44c449db8ec6) (w 0x26264b684231582 0x126c4b681631611 0x2bd45ab49f59312 0x32542114a0f80e2)) (q (w 0x12bc507864e942f 0x26cc30085fd0b1a 0x15bc2ae86310ae6 0x262424d89f50846) (w 0x193e1d5848712da 0x2b34507c285142d 0x285a516c22f02c6 0x193c516427f84fe)))) (q (q (q (w 0x26cc2fe858d04fe 0x13542ae89010c62 0x12bc21189f512b2 0x9fe4b689890936) (w 0x8bc13f8a0f179d 0x240431885fd0b1a 0x15bc2ae89b309aa 0x25b44ac842313ea)) (q (w 0x9fe2b68989095e 0x12cc5d7832f1835 0x1384211863112da 0x9fc2ca803309da) (w 0x3dc532458d87aa 0x21ac43382e713b6 0x7ec2c6849d024e 0x121c2768527040a))) (q (q (w 0x165401981630bea 0xf544ac84d504fe 0x1edc329876e8b1b 0xcc2c6856f0c9f) (w 0x276a2c6c27f0b2a 0x58c6d5864f11d6 0x18c411788a1050a 0x15cc02484231202)) (q (w 0x15bc2c982530c76 0x165401989590b1a 0x5e4433464f84fe 0x5f432782e701c6) (w 0x36ac0fe81f509aa 0x8bc450828502c6 0x24042ca80330c62 0x1242c9842304fe))))) (q (q (q (q (w 0x18ec4ac858d0ae6 0x23ae66988668c9f 0x39ec0608c150485 0xa140fe864f0ca6) (w 0x94c11780491142 0x16342c9856f0ae6 0x58c31d89010c62 0x165401989590846)) (q (w 0x23c433458d84fe 0x23aa327c1630bea 0x256426a817d0c76 0x26bc368894110d6) (w 0x9fc2ca80330c9e 0x124211858d0aba 0x300c475464f8c76 0x12432786530d7e))) (q (q (w 0x13540be81630c76 0x250443589af12b2 0xcc211858d0aba 0x15b42b9827f0b2a) (w 0x163651889fa84ff 0x12bc32380eb1461 0x121c24d88b10a52 0x14a2327c60d0c6e)) (q (w 0x18ec25d813f0cba 0x5f425786471162 0x183424d84a51116 0x193e13f864f04fe) (w 0x163227cc4f909c1 0x193c4c2852901d6 0x126c45884870c6e 0x12941d184af0c8e)))) (q (q (q (w 0x108c13f88970c1a 0x1da432a879284ff 0x66c269464782c6 0x1a8404184088c9f) (w 0x133c1ee841918de 0x264c412486b84fe 0x17345518b2d0c12 0x12f4306827f10d6)) (q (w 0x18ec0ba48258846 0x4fc13f84d302fa 0x21ac56b4897904a 0x353c18b8617109a) (w 0x3ac07b86bf0ea2 0x18340b188b1112e 0x21ae13f8423099e 0x11146378a550d41))) (q (q (w 0x5f4267863b096e 0x209409f827f09a6 0x324411489790d6 0x1a425a848113c6) (w 0x9fc412886b112e 0x15e402448258a52 0x18bc1ab873a90d7 0x1cee30684231616)) (q (w 0x2772089c1130979 0x14a408988978106 0x134c0be84190c76 0x19542678c6f0d56) (w 0x1cea089c27f104a 0x108c08985cd1326 0x2682089c60d04fe 0x3142294c55d0aa2)))))) (q (q (q (q (q (w 0x1a82306c00d00d6 0x219239dc6af0ca6 0x134c31d886702fa 0x277425e482584fe) (w 0x9fc2678419104a 0x1cec21c84ce904b 0x9fc43388250106 0x276455b473b8226)) (q (w 0x325c21784350b9a 0x44c13f8423099e 0x2d4c26741138e76 0x58c2fa827f0846) (w 0x133c2c281130c8e 0x44e13f81130c8e 0xa420b1c08102ed 0x13f425d427f8226))) (q (q (w 0x161630982908847 0x2cc22facc9d00fd 0xd5c465464786ae 0x132c05d8acd0e77) (w 0x191c65e40bb8ae2 0x2ec42685c30186 0xda414840c38ae2 0x2ec3aa84f10ed2)) (q (w 0x2ee089856f0ae2 0x15b427080c31b45 0x2ee2b785710176 0x2e441028b2d1599) (w 0x368c426886f0b86 0x221439f40c389c2 0xda6320820b0436 0x15e439f8c671621)))) (q (q (q (w 0x324432082eb06d2 0x2b342908a4f0c16 0x2ec3c987690226 0x2fac5878ab71922) (w 0xda60618b050186 0x2e7c566812b0745 0x2e543178b0b0b9a 0x4ae2ac8b0f066a)) (q (w 0x4aa323c1871491 0x264c566412b97d6 0x1564095862906a6 0xda429d80c306d2) (w 0x2be4279412b8186 0x1e3c31e8559138a 0x84462a436989b6 0x1da4089825d06d2))) (q (q (w 0x142c17584e30c82 0x844463873e8423 0x4ac271884d10de 0x30e05d87930186) (w 0x4ae2e78c1f0c11 0x146c5968b0b1599 0x15d46d1886f0b86 0x37443b440c38186)) (q (w 0xda632687988423 0x1b7a271c35717b9 0x17d414844f38306 0x219e2fa827e904b) (w 0x5da437c7fd0521 0x1bf2442c6fd1556 0x1b8418f86c502fe 0x1b840a688c09143))))) (q (q (q (q (w 0xc6436286fd02fe 0x22c60be8349071a 0xe3c1c8834d1141 0x37e445886770502) (w 0xce2450cd7d02fa 0x2ce44d648b1869a 0x26bc26a83ff069a 0x6243b584d302fa)) (q (w 0x2284352817d0dfa 0x1b840c086fc87ff 0xffe45086a507fe 0xffc36281850df9) (w 0x31521ffc8a10d4a 0x19dc33e8b110466 0x19343d287a70636 0x5da370c1fd0ca2))) (q (q (w 0x232e1ff88a180fa 0x1df438f879b0035 0xaec526471f87fe 0xb261648b2a91d7) (w 0xb244acc57b0f15 0x1bf43ab8dd307fe 0xb266e9864516be 0xffc257817117e9)) (q (w 0x15ec3c587fd0c8a 0x15f432280491ba6 0x2fd43c5496d9ba6 0x5c41ff857b1313) (w 0x1244b68aed138b 0x1ff4164876b0afa 0x25b637e86451ba6 0x27661a4834b0ced)))) (q (q (q (w 0x19141ff88990df9 0xce41058d6c93b7 0x191402489db027e 0x146c4ac89d90afa) (w 0x1dac3fe8dd312da 0x69463642c98592 0x97412f876b0d4a 0x1914024856f0f42)) (q (w 0x374c3fe82c904a6 0x374a4b6cdd30afa 0xc8c4e249db8afa 0x1bf43fe82531666) (w 0x124164825d0ed6 0x35543228dd313b6 0x27164b68dd30cee 0x71443988eb1a49))) (q (q (w 0xc6c1c54873853e 0x21cc12e876b13b2 0x1244e28b9113ee 0xb24129896d13b6) (w 0x19143fe8cab0bd6 0x184414842c98eae 0x21ce4a287a68c8b 0x1f943b5496d869e)) (q (w 0x15d43cf896d0226 0xcfc2be8c530e82 0x1e9a4e2c2c907fe 0xb244a249db8472) (w 0x27143cf89db18a6 0xa424e2c57d0aea 0x27143d286510592 0x1e9c03c879f0c22))))))))) (q (q (q (q (q (q (q (q (w 0x27762be8c5293b7 0x27d637e83ff1471 0x1a9412f8b6902ed 0x1e2c04789f5033e) (w 0x1d041ff86fd0af6 0x27de4ed89dd0afa 0xce43a0813f1109 0x19dc33e8df9107e)) (q (w 0xe3431781fd057e 0xffc1a789f7071e 0xb92442c9db13ba 0x21043b589dd07fe) (w 0xb962ba89c5110a 0xe32323c25d0c8d 0x335a442c28113b2 0xffc66b49c59082))) (q (q (w 0x694442839093b7 0x27763a08aab110b 0x68426b84af1389 0x191c3c586c5085a) (w 0x1dac55586fd011e 0x1d5c1ff89dd0226 0x97469c41a18e82 0x22143a087570ed6)) (q (w 0x68c40849c58342 0x6844e2897093bb 0x1d046298757039e 0x25c630782908343) (w 0x27724e2c99d0521 0x5e40b88177027e 0x2aac37e8c5307fe 0x1c7a4eec8850e82)))) (q (q (q (w 0x97408986fd18a6 0x1c7e3a089dd0ed6 0x25624eec0d30551 0x1bf43a0871f011e) (w 0x1d020d0c1a10f3a 0x1c7e0d082eb13b6 0x2566528819f1bf1 0x2aac62983ff02f1)) (q (w 0x30bc39049db8e82 0x1a94555896e93ef 0x73c037861512b2 0xb243ab82e50f3a) (w 0x684175874118a6 0x22924acc71f0ed6 0x1d04047878b0aee 0x314c1ff88ad02f2))) (q (q (w 0xd3c0d089590e42 0x283e0b8871f0ed6 0xc6c33e81a5071d 0x5c44ed8a0f0642) (w 0xd3c0d089590e42 0x29424edc71f0ed6 0x6844ac89db13ee 0x1c7c3b5834f0c2a)) (q (w 0x8cc62a87208e3f 0x1c7c37e4959844e 0x1a940cf81708e3f 0x94c12f82d3071e) (w 0x314c1648757047e 0x8fe0d082eb0e82 0x2712352c3191a79 0x314c164879d05ca))))) (q (q (q (q (w 0x73c38f87a70c9a 0x8fc4e2c7410eae 0xb246258756847f 0x27140d082eb18a6) (w 0x1d5a11fc23f0416 0xbac62982c900de 0x68411f834b0d4a 0xb9449987a280df)) (q (w 0x1e9403781cf0f3a 0xe041c189d918da 0x1d046298757047e 0x1be38f87a70342) (w 0xbac0378cd70ed5 0x1be1ff87410342 0x99413085990bed 0x21843d2850d06fa))) (q (q (w 0x1e8c1ff828d0172 0xa4416782d30173 0x1e7c27086450f4e 0xb243ab82eb0af2) (w 0x1e743b58cc50226 0x68603787a305ca 0x138430880b90f4d 0xb4c2bc879d0f3e)) (q (w 0x1e9a05cc291059e 0x1e7c14886111a9a 0x210417886c50af2 0x1e8c17281a10172) (w 0x44c03782c90eae 0x379205cc76b198a 0x1bc16482910af2 0x6862ca8cc50226)))) (q (q (q (w 0x20b211fcde50521 0x986267862f0b9a 0xe3205cc1a10171 0xd3c57280110dc2) (w 0x193432887a70f4a 0xdc437e41a180de 0x31cc46142cf8eae 0xe061c6838f107e)) (q (w 0x6944cd80971cf1 0xb244b643839aba 0x166605c82cf0f3e 0x5d409f8a7905a9) (w 0x166437e81a302e2 0x1d5c16480b9059e 0xe0443945f787fe 0x1e7c16785990bee))) (q (q (w 0x2e605c806f0592 0x2e21c0c13f1195 0x1ba05cc06f0af2 0xdc41c045998af2) (w 0xe2a1c0c7570dfa 0x1434558827113ce 0x1e942da85cb0ca2 0x1e7416488610c5e)) (q (w 0x84c2cc82e509c2 0xb24439806f066a 0x1bf41b885990f3e 0x303412845f78eae) (w 0x17dc19980cf053e 0xe0405c81c900de 0x6860d0823e8173 0x1d5c37e83710172)))))) (q (q (q (q (q (w 0x1b1205cc5990592 0xe2c17586a511f6 0xb243ab87f704e2 0xce41098337051a) (w 0x68437e806f0172 0x2e62cc82cf0592 0xa4405c834f00f1 0xd3c3d3864d0c22)) (q (w 0xb242cc879f0172 0xde419f89268173 0x18443d3876b07fe 0xb943ce850d0522) (w 0x44c662852b047e 0x38ca0d0c2c90172 0x261453682cf865e 0xe0643085c30472))) (q (q (w 0x1e9c2c181a10f4a 0xb9427082910c22 0x2e40898cc5047e 0x21020d0c52b0592) (w 0x1e9c27081a10702 0xa4411f861105ca 0x44c2c182c90a56 0x1bc69980b9198a)) (q (w 0xd4c4d8862c80df 0x6860378d3e8173 0x145a172c19719ed 0x121c0cd2910fe) (w 0x15b411f4005809e 0x314c164806f0f42 0x12c3d2404f8342 0x1cb211fc1130c96)))) (q (q (q (w 0x359460f88c10aa2 0x221455589f48a2f 0x1d046298d510a2e 0x1e9c1a78de70342) (w 0x44c03787a1047e 0x19c6234599809e 0xa0c10f838b001a 0x18c433b8b110aa2)) (q (w 0x1e9c6f3834f0b32 0x6840278113047e 0x27d2027c06f0f42 0x314c3a086fd1abe) (w 0xa0c1a7838b063e 0x19dc2b9806f0f42 0x22b22a8c06f0f42 0x2a7c6fd85998346))) (q (q (w 0x17de03787a10b1e 0x1544316c5cb1235 0x21022a8c04f0bee 0x1bc3d082eb1b1a) (w 0x34922fbc551009e 0x331416487571216 0x73c33b85f711b6 0x15b4627879d189a)) (q (w 0xffc0d087410ade 0x13c03787a10eae 0x15443b58cc50226 0x13e03787a10e76) (w 0x15cc3cf8c530c89 0x1e9c11f82c90ada 0x13e03787a1009e 0x15b46278def1a49))))) (q (q (q (q (w 0x1c22037c29f038a 0x265c0bc41a190c6 0x113c22682a8847f 0xe340fe867c8593) (w 0x5f40bb4551871e 0x19de1ba827e8bef 0x20404183470e91 0x13540d287050d56)) (q (w 0x2cfa1a3c4190226 0x44a352c63b01d6 0x106426a46c592f2 0x1ce24c80728dc3) (w 0xd1c0be81770e09 0x71c19b471f8c76 0x1cb61a7891b0976 0xf4438f8757827e))) (q (q (w 0x334a38fc1130dc2 0x18ec0d186cd02fa 0x44c3708705068e 0xd1c4f887a0868f) (w 0x1a321a3c71f0832 0x1cc45ca86e182a2 0x8643a3479d83be 0x1e760ef87310f3a)) (q (w 0x1fde1a983571bb5 0xb8a3cec1d50f3a 0x75401a8ddb0576 0x60c67382e29083) (w 0x1f1c19787050bea 0x1b9c1a587730f3a 0x1f1a431c84106aa 0x17d472187c31246)))) (q (q (q (w 0x8a43b9886312ea 0x1e740f088410696 0x1e740ef87308f3b 0x210406786e09083) (w 0xc441e846e183be 0x52434648638226 0x1b8419a4147828e 0x1d1a370c79d0426)) (q (w 0x754370803510aa 0x1b860ef88410f3a 0xb9a299c6850a65 0x16143dd46858dc2) (w 0x1f0c2be85791c86 0x1e7618883ae8e8f 0x2106089834f10c5 0x1a1437089690e8e))) (q (q (w 0x1c0a8873090ab 0x17d242ac85510c7 0x1a1442a863b0f3a 0xc341a58dda8d0b) (w 0x1a1413985f50576 0x21ce0ac83ae90ab 0xa5c606868b075d 0x21542fa88730542)) (q (w 0x12da42ac6e10c76 0x376c2b183f10c42 0xc3431885790afe 0xebc1e88c8d069e) (w 0xa5c1508c0d0d0a 0x398a342c6e11426 0x44c3a348858e66 0x1b844b488550d0a))))))) (q (q (q (q (q (q (w 0xc241898dda8d0b 0x230e68f840290ab 0x1a16370868505d1 0x1e82370c30d10cd) (w 0x16cc5d7843d153a 0x168437086130f86 0x1eec3e2857d118e 0x1a1416c87050af2)) (q (w 0x168642a8ddb0d9a 0x307a370c18702f1 0x273446048678432 0x1e8438285f5030e) (w 0x1dcc4338c1f123a 0xb6416d85a1060e 0x168642a86cd0d0a 0x168418583151bb5))) (q (q (w 0x17d419f8c828b43 0xb6417583350e0a 0x44c2d082130d0a 0xc5c36683110ee6) (w 0x17d42e9874690ab 0x2154420834b06ae 0xb642d08213066a 0x1d1e17085a18d0a)) (q (w 0x17d4420c18302e9 0x376a42ac7050ee6 0x1b9c42a834910a2 0x1d1c0ea81df028e) (w 0x1684071833d027e 0xd3c1e841478d0a 0x38fc41240218042 0x1f0c2bc87bb0c26)))) (q (q (q (w 0xa8c2be80210226 0x303442a4021828e 0x2ba403086e704a2 0x51e19c813f066a) (w 0x2e9c012888504a1 0xb742be8579028e 0xcd408d828d052e 0x1a14071826f0042)) (q (w 0x2d8427089988043 0x86410d88df03c2 0xccc0828b068e8f 0x93417082a1174e) (w 0x86c10c87470afe 0x862d086850042 0x137452d848713f1 0x9bc346424d8756))) (q (q (w 0x1684342811d0e8e 0x1eec2c287c290ab 0x414346458590aa 0x17d42c248678206) (w 0x1e842f285790226 0x21543e1868510ce 0x14cc1608dda8b0b 0x1a3417081d519ea)) (q (w 0x842758685174e 0xcb412845338b42 0xa5c01a8c0d154e 0x24015802505c2) (w 0x168434284eb0a66 0x2322299c5850042 0x15e43dd85858c26 0xa343e187b31c86))))) (q (q (q (q (w 0x168446f85b505c2 0x17d40c4817890ab 0x10aa442c7050ee6 0x2214636812713de) (w 0x94403e80910d56 0x182430383d50402 0x1a14071857d10aa 0x168401085330432)) (q (w 0x9440c18ac28123 0x8bc37387730bea 0x24401a807709d6 0x86434280e3065e) (w 0x168417087050a66 0x864006814680ef 0x14cc34280e300ee 0x1de2d082e1052e))) (q (q (w 0x4fc0a488410dcd 0x14cc10c80e3067a 0x1dc34282dd0e0a 0x376a048c5f50ee6) (w 0x2442758cf51362 0x14cc10c807703aa 0x1f22010c5a10042 0x1de3b087750602)) (q (w 0x24626e86131779 0x51e12081790fad 0x52634a82f70d5d 0x62299c48d0c05) (w 0x3dc23945a18bc6 0x19de00c86768c07 0x192c3e180330f91 0xdc402e46858c9a)))) (q (q (q (w 0x2d402d807a90ab 0x36c1bd40b38166 0x133c20c8408910b 0x12ac65287c89197) (w 0xe8c3d186cf1196 0x10f4225844f0346 0x1c1c04184bb1022 0xf9c0a78b7f07ba)) (q (w 0x1a223d1c79516fe 0x1e8e35687a315aa 0x1ab438380db14a9 0x11144a083a309d2) (w 0x1d82465c13f0f2a 0x242e31d88550cc6 0x242c46588970979 0x13a420c83d30d5a))) (q (q (w 0x1e544a083a3099e 0x1d821e9c4450e0e 0x194437483af112a 0x12f43e1819d027e) (w 0x1f2456086cf09aa 0x126c24e8a6f0462 0x12da118c7071592 0x1e8a274c23107a6)) (q (w 0x1a425a83f113c6 0x8c44a084d3034a 0xf4c25d44e989d2 0x12ea118c23109d2) (w 0x11a1e9c14f12fe 0x321c10081db1c46 0x89c33e8007041e 0x301a023c3111d16)))))) (q (q (q (q (q (w 0x4e2274c27d0506 0x204c22a80cd018e 0xe7402184a9064a 0x4e2021c521073e) (w 0xe7431140c781fe 0x225e0cb84d48f47 0x15e320863500ad 0x1542465c57b0f69)) (q (w 0x1532485c38d0566 0x153612e864110ca 0x12b625384ad1689 0x422491c64102f1) (w 0x5e2493c49b1a56 0x21fc493496d86e6 0xe7c1ea8dc290ff 0xa5c15186590a4a))) (q (q (w 0x249e493860887ab 0x1c0a4bcc50f1c69 0x1c1c37e8701049a 0x17d43a7424d913e) (w 0x1e9c70286d28e9f 0x395a4e2cca90e16 0x116430449cd8402 0x1bea4ecc55508aa)) (q (w 0x183c367424d849a 0x179400c49db8da6 0x3034112825093cf 0x1cfc1ee8a2e844b) (w 0xf54304857b16c6 0x1741518e0f0b7a 0x1a743a4863b163a 0x15a234ecca901b2)))) (q (q (q (w 0x12dc1fc82330a72 0x39c34e87498c62 0x2c7422a80fd1552 0x118c112863b1952) (w 0xa8c14b82d905ba 0x1a761508879020a 0x115434e8b570715 0xa8c31d8ca9163a)) (q (w 0x21e42318225020a 0xa8414b82d905ba 0xe2c4ec8b56844b 0xa5c16c8105191a) (w 0x1a7615188790542 0x1c1438589450e05 0x4fc0ba8a0b13eb 0x2c1ea8d990aea))) (q (q (w 0x41455480e31c1e 0x21e414b822501fa 0x2d340be82d90546 0x1d22112c69d01ce) (w 0xa84112862f120e 0x3f408282a31552 0x39e34e80e710f2 0x89653d819b1af5)) (q (w 0x15ec3a08d3b1311 0x217444f89e70afa 0x17d407181130522 0x235c43c810501ce) (w 0x282c148469d8546 0x17d408981050d3a 0xa8c46b887901ce 0x20b45318a668d3b))))) (q (q (q (q (w 0x133c5a0894e8e83 0x2b123a0c5810e82 0x146c28c800b09c6 0x9243f847499ac2) (w 0x17f40be820902ea 0x18c41fe8a0109aa 0x138c3938b570c5e 0x1fc62fa83a108aa)) (q (w 0x1fc44a78a671611 0x1d243a0857f049a 0xa5c15082a30d3a 0x7c08282dd01c6) (w 0x21e407382d9005a 0xe8c27384ce8d3b 0x69a3a0c94f14ce 0x25cc1fd8955028a))) (q (q (w 0xd6406b846f07ee 0x155c318833f065a 0x17d408987410742 0x48e1fb8122828b) (w 0x17d408981670521 0x15d42bb8145113e 0x7c073869d0af2 0x21e423180fd020a)) (q (w 0xfee16c82a301c6 0x1d06382825d0ded 0x22244ce8a9b13b5 0xe8c4d3846f0522) (w 0xf5429083fb129e 0x227c0a2865913b2 0x1a742bc85750aee 0x38c14b82a10546)))) (q (q (q (w 0x7c08280fd08c6 0x39c2fa811305b2 0x4fc583401f90f2 0x16245fd85f502ea) (w 0xa8415186590ae2 0xb6408280e3052e 0x7c2b6887901ce 0x164c14281a6828b)) (q (w 0x18c42fe872706b2 0x15744d984e309aa 0xfee434894f0de2 0xe040a285710499) (w 0x39c00f856d07f6 0xa8c43c80fd020a 0x7e16c80e3052e 0x1c9c2d08bc904fd))) (q (q (w 0xe04444851f0e02 0x17416c82970cb2 0x7041db40e78546 0x7c0738c89028b) (w 0x15c45fa8e4481cf 0x227c3b78101195e 0x163c2fa80e30b42 0xfee0be8af0849b)) (q (w 0x1aa435685850d4d 0xa141fd81790102 0x164a142c58f0bea 0x24fc022855d0866) (w 0x11610483d70252 0x9d4024824d0509 0x181c22f85b5008a 0x514393851f0996)))))))) (q (q (q (q (q (q (w 0x38c14b82a3051a 0xb6400f800705ba 0x15bc2c785f501ce 0x12a408440458ada) (w 0x1c43f4129892a 0xa8c02282a1003e 0x13620a2c29705b2 0x108a126c17d0b12)) (q (w 0x25e412685f501c6 0x39c0a286090aaa 0xa5c02283810cb2 0x11616c85730546) (w 0x1b8c35383430529 0x39e089876f0f72 0x44c148836b00fd 0x2a6054801e828b))) (q (q (w 0x80430580df0251 0x2a417f822f0e4e 0xa5c15081510e62 0x2a616c801f000e) (w 0x12431d8b1d0b79 0x93424d8608849b 0x54456d424d85b2 0xa5c15184e5008e)) (q (w 0x1c084824d191a 0x12444882a1003e 0x11e2ba82d90152 0x126c06b89cd0c15) (w 0x323410e8adb00d2 0x323406c80470b02 0x2a40248891049a 0x1c15082a30212)))) (q (q (q (w 0x11e16c8045003e 0x218c00f40a990ea 0x2a605485f50092 0x404695890716ad) (w 0xb6402382a30542 0x9743bc40478152 0x30043c940a98f8e 0x7c19986d881af)) (q (w 0x155206cc01f109e 0x4a458d86090de6 0x37c56a84bb0b02 0x3641978297000e) (w 0x7c02280470476 0x11e15182a105b2 0x36600381511ce5 0xa8400f804705b2))) (q (q (w 0xc5428f8658803f 0xb9c1078d628253 0xa8c39383150252 0x2272094c01f052e) (w 0xc546db424d97de 0x335c0ba870484eb 0x7dc4608ab0850b 0xc5c257860a852b)) (q (w 0x69413b839085b3 0x5ee42a817a85ff 0xe065a6834f1c35 0x75427586911599) (w 0x1742fa83730e7e 0x108e45185f487f7 0x7ec1d7849b0cc5 0x1c3c54080130856))))) (q (q (q (q (w 0x1742fa83730c76 0xd2c2bf80138056 0x2d2c0648423066a 0xb7416d83fb0bea) (w 0x20c21fdc2dd067a 0xdcc39f80130aee 0xd2c198834f05ba 0x1742fa834907f6)) (q (w 0x2a442a38e168027 0x1d1c50f8737152e 0x840f081d516de 0xcc41a583490026) (w 0x17d4090833f069e 0x4e1fd82db05ba 0xe2c1238a5f138d 0xac16d83fb0026))) (q (q (w 0x4e02e85f506e6 0x91e2fa863b10e5 0x17d431d801f075d 0xb6c009824685b7) (w 0x4c55e87388027 0x4e02e837306e2 0xdc41b9857f0e71 0x91e02e83710eaa)) (q (w 0x98e173826305c5 0x17d412380130f3a 0x18ec1d742db8c76 0x2b1a16ec5f5048e) (w 0xfee0e0857b1526 0xc440e08b331cae 0x108c72781288847 0xe0417182c3147a)))) (q (q (q (w 0xb6c39f82dd0622 0x91c009812106e6 0x153a009c05d0bea 0x1bea090c39103ea) (w 0x19446884247849a 0x304420f824d9bb6 0xb0e1e881a507ea 0x1e4a123cdf5048d)) (q (w 0x12940aa82db86d2 0x3444325873682ab 0xda634287ca85bb 0xebc1fac64b0f2d) (w 0x30470783d48847 0xf56188868b1c96 0x7540ef869107bd 0x13ac131801f05c2))) (q (q (w 0x15fc31f42638622 0x12da219c263075e 0x18841b284638e32 0xd3c6178b4b0236) (w 0xb0c743830d049a 0x1cca1b2c3af07a2 0x323406084a5973a 0x3a1c31f83650af6)) (q (w 0xf441a784330586 0x7c17340c1875e 0x566188815906cb 0xc446b184ff1a15) (w 0x8cc1fd824689d7 0x7c2758e4f191a 0xc4400984330092 0x5640e48381034a)))))) (q (q (q (q (w 0xd3c50f42338182 0x15dc2bd8d271a4a 0x1241198851048e 0x69418880130866) (w 0x3040ac81c90702 0x3242bb89148467 0x126c2df82470856 0x47442882e3108a)) (q (w 0x5640e482330546 0xc441c08875034a 0x4c21980490182 0x15bc15285be8183) (w 0xb8c0ab8573189e 0x564422858f0252 0x8ce18880c11a3a 0xd242b6885f1a4d))) (q (q (w 0x55c119850f07be 0x30418881591a3a 0x91e2b680c08467 0x30411985710845) (w 0xf7c2b8879887bf 0xb146d343df8182 0x2f2412383df069e 0x32341ef42478182)) (q (w 0x91e060824704f2 0x3046f385711599 0x91e123830d060e 0x91c2b884230f31) (w 0x3492123c2330182 0x33946718b4b185e 0x313c69385ad1346 0x91c151856d0ae6)))) (q (q (q (w 0x3392119c0c10466 0x19f42c985ff185e 0x27cc2d6811b045a 0x3392123c2a30382) (w 0xd5c11785930bfe 0x7044f98247046e 0x164a123c2a30b5a 0xc541028ce50c52)) (q (w 0x325a1efc5ad03fa 0x164c3148d310b7e 0x237c171807103f6 0x349456683df023a) (w 0xa94037856d048e 0x259c2d685730ade 0x15c41518c4f1346 0x44c0098290848f))) (q (q (w 0xbc0168968854b 0x9e0138e1e87bf 0xfee13782291a45 0x108e36f88410df5) (w 0xa14219c1750ded 0x10ce1bc843289d7 0xa564ba82290529 0x143e08d8d230365)) (w 0x3341fd8ce11331 0x2cba28fc00d04de 0xa8c17182e9052a 0x52b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,19948530528354027813576710),(5,98967590600839),(7,98967590600843),(8,75263528346769009199554689),(9,639039),(11,12214837311),(12,16241320050),(13,174241188552267789527897747155278956322830),(14,515040184581728114637553205393),(15,136901480046743),(16,131953677688944),(19,133602944868487),(20,118761685377159),(25,136905371951218),(26,100617327837352),(27,133602945089675),(30,40212879281571180919325734689263722610),(33,9187568535829147361433),(34,1121528810648789143),(35,1121509569195303063),(36,11677450286),(37,136905372475521),(39,14362787926),(41,90068884550283068271067174),(42,130305953980587),(43,20438908871767922594345081297543888927),(44,968375087236817043),(46,516126),(54,1974335),(55,133606837493934),(56,8486331036855090684078),(57,1139547060938940631),(59,614091406582004743531431059488),(60,16912924735),(63,12885426239),(72,914324740318781543),(75,133606367994062),(76,614073271218727776875710906400),(77,74962145536684829408034968),(78,138554236698702),(79,113261375783055),(80,117659959230615),(81,139102248345788),(83,8966158070098450612428),(84,9298239982621621100591),(88,918844286824349742),(89,515044718053547161499015979144),(92,139104060088490),(93,9335174030109896605774),(94,34456821063449881121734662),(96,131954348843086),(97,76473745542064784752468046),(99,65289927187888124550250631),(104,133605830647955),(106,136128234229114510654125435729395507666950),(107,8855365002462174257199),(108,932346290217566347),(109,16241279009),(111,1679499),(114,972895730905047175),(115,623991300118711864744724520991),(119,117570471175457090184601610),(121,14429716633),(133,391843406298734606),(134,139102315454652),(137,1572993),(138,1135039055748030576),(139,6641602578033477296143),(140,497712046973484638866670493838),(141,133603280740522),(142,133603012305031),(143,1121502422369697965),(144,72542670448848202525573264),(145,1090000316467355818),(148,1135044007577411756),(149,1139547609419391146),(151,76473745663667471578833048),(152,139104597450968),(158,972895731106586825),(160,9335147007963584667855),(162,105561304514607),(163,594254742474096616016231710734),(164,9150269686871960772624),(165,9335174029561348817035),(170,76171514195253563682201678),(171,828762948294205575),(172,136902151168166),(173,128106997809320),(174,9150404799260976144438),(175,123615100178952994481725446),(176,133605160050823),(177,2287607951916737445905),(178,1139543760994730141),(179,1135040161367302267),(181,85772108693537),(182,15772303499),(184,117659959230487),(185,1139544862318305491),(186,279240771163602966),(187,279240771163602958),(188,279240771163570190),(189,247715023680618510),(199,85771571175457),(201,10537345169),(208,138555109154846),(212,80273610948643),(215,1053957225595887754),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,7969961757748177854478),(221,92918531571846),(222,95117554827398),(223,99515601338502),(227,136355885244595),(232,10846928735012546469894),(233,601694173573837711847880884272),(242,574474002033400409435051335854),(243,1035927981531660455),(244,1035923583082487942),(245,41874576557865098696580131602163679366),(246,4353895519991332724758),(247,58337312421501896609693729),(248,1089941486756053054),(252,126455515504777),(255,129206240821402),(263,1040432681274671254),(264,9150512907648506642489),(271,1053937981860438154),(272,133605092352135),(274,16711393425),(280,9335142490618182770802),(281,12953509966),(284,139104933011644),(287,450662767885973202526590459926),(291,133606837510222),(294,9150666023438097121409),(304,1139547609419604156),(305,136902151168175),(307,1139544310817661106),(311,100616723685523),(313,828762948495392906),(314,1121529913381675177),(319,105561304514622),(322,594230866189199762235456700438),(324,76473745650166570113687756),(327,6973445756352400326703),(328,70376932425790),(329,1378131176279400466),(330,133602944958614),(332,16173744174),(338,105561304514638),(340,1089971177462849682),(344,599221316474133020535635976306),(347,1116998272919207993),(353,9150666030585660711041),(354,1085473625686335657),(356,968389930576674995),(359,130305886757043),(364,136904768413849),(365,1135039061318180942),(366,9298276004824792498305),(370,16174522521),(378,1121523865061171383),(380,680079280008585230),(381,8194393095520625958989047787683869),(382,8966176092193541439688),(383,106115221545105),(384,4464621008333423632416),(386,98967590600871),(391,136351186878542),(403,138554572284025),(416,599233708111367034672929685676),(418,139100838863018),(419,131950053294161),(429,26297051454946046162239519),(434,1121497474567397542),(436,138554706501746),(443,76473487292155195501846575),(447,968374535332282392),(448,136902151168160),(449,133606367830161),(452,869295894763405457),(461,118211527049361),(468,1654941),(471,136352395354240),(472,76171514204269011489185972),(474,64986847178257875573334160),(475,139100503212171),(477,8855486620552029077654),(486,1049465170840576134),(487,1035945575395172486),(488,138555110064257),(489,15704899731),(490,623997044287575758625654104238),(495,133604018937991),(496,124806650757288),(498,133048893849655),(506,1117005965943611470),(509,100616925012115),(511,14362001441),(512,1035933479626268736),(513,626472622208523650349258932396),(515,1040449725516685447),(516,43985767317518),(517,508950193299922958),(518,3800421135787424604191),(519,8486475169637701632200),(521,1116998273120706712),(525,16309215434),(527,1139516820207960209),(528,869295345141883040),(529,62265435445620909101236246),(530,116562259992721),(531,8928872712701510950961),(532,3800308532600855978026),(533,117657945956491),(537,475407662999480205600954204182),(543,19109680895795185690677187267669344262),(544,914274159763382286),(545,1522279351851835410),(560,8929093428119875035250),(561,14497235151),(563,9298276039463032774791),(564,1769505),(565,531473140380483654),(566,531473140380483606),(567,105563586494497),(568,531473140380385302),(569,531472590289027094),(570,9298086840439994327101),(572,139103925969053),(583,9187347844052834156712),(584,508932599234945041),(586,136903762043084),(587,119311441690777),(594,626472622208523625059954598032),(596,136903761952921),(598,9335169527061300322457),(600,549505682912452670),(604,549504033309073455),(609,118209849516179),(610,945799357154975758),(611,391843957598109727),(612,1121528811319795872),(613,1121528812863414441),(616,75264598469620857803808968),(624,15705358563),(625,16980222125),(626,16242262243),(627,136903225057464),(628,8929309605300572397682),(629,594269249583972526711753621526),(631,2914864812663609966614),(632,1035941176207663182),(633,7600761162795520892959),(634,3837386685927263756335),(636,15705383139),(637,75264635376620353927921863),(638,698092029250625558),(640,355825057190502431),(647,8965964397168236249222),(648,1121496924475957398),(649,76473745659151227567866031),(650,134705946468527),(651,9335137970524203106476),(654,824258249557745814),(655,133602944934035),(660,1139543212782403790),(663,1121515067424448672),(665,4464643538427195088921),(666,968375087236718727),(667,139104933011691),(676,7600761203478323535903),(677,1035941169831927838),(678,440743832623805448186019176462),(680,869298094256513184),(681,783660423244464142),(685,1237139),(688,8892375593004522021037),(691,127001982623774),(693,118761685704851),(709,7896134305131719491634),(710,8744679993739030749206),(711,139104932995265),(712,130307833077937),(715,37178822911735627877507110),(716,9150454357005060907169),(717,1094498966681591986),(719,475412499329965980320822190102),(720,16241320039),(722,9187573050425635963059),(724,4464621008332886638617),(731,7674696810111240904840),(732,16711868576),(733,927847086018904097),(734,1135041810500346035),(735,1121515614361501830),(736,8966158070098450620623),(745,1135043461848162479),(747,9298262528113656627335),(759,119311038652561),(762,1572927),(763,725113626947698702),(769,4353823459647710224415),(774,8929138462467418177675),(779,1080981022584717456),(782,139101174341803),(783,599200157689443801897040732191),(784,1139547059328090291),(785,968386083560824967),(786,8966153548354129412230),(787,8486470648443270488198),(790,139104529948853),(796,972895730502393991),(799,1117024662808698958),(801,136355549028382),(802,576529479699882046),(803,38689795484593007452479513),(804,1117024664419311718),(807,14496800913),(811,119311039062169),(812,9298280542513306992820),(813,14315123789751604543522),(814,3210012709596625584153),(815,122406174417886809864421391),(816,38690238422629056153649181),(818,64877025058838),(819,11031603344631304355874),(820,76171477315257522508087430),(821,3219763),(822,6419822756108494430234),(824,725113626947698710),(825,8486326528305781694598),(826,80273610948675),(827,1089938187683897406),(828,4464404830053214715921),(829,80273610948709),(831,80273610948638),(832,1035908187906162790),(833,15052993570294320398402),(835,1040449725516931207),(836,1089951383434608754),(837,1121502422705299632),(838,1080944184179867760),(839,702641815480746012),(840,869295345544585383),(841,1053922586415644778),(843,9150233649832362909775),(845,1139516821013364889),(850,4759651827617435426833),(860,684627416971264024),(866,101166680899713),(875,391843406298734618),(876,11476877451),(880,2398355969803246813198),(889,1139511322314227851),(902,11946811531),(905,12215124031),(907,1121502421430042769),(910,927821796849270862),(911,1117024657641177169),(912,1089974476333301930),(913,34760565381070958293868591),(915,98968060395688),(916,1053955024693346458),(918,139104865493146),(923,1135006073687965820),(925,16980517037),(928,1080969466973904926),(929,133602945130635),(930,103366375194758),(931,8965946382771337650327),(934,131951798304880),(935,8855365002466603425834),(939,139104865493019),(974,106115288719488),(977,118210990121095),(999,9298023790048297885727),(1000,864786795631353905),(1001,64878166204483),(1002,119311240405195),(1003,1080943078694838302),(1004,2287612463763440263185),(1005,623986464931924225895196229664),(1006,4353895526037841174575),(1007,38689795484596856347164689),(1008,105558351282222),(1009,133606434857099),(1010,4722875425365692899360),(1011,292751570045681678),(1012,576527830633734206),(1013,626470808745980219519321866386),(1014,8486322008206566809616),(1015,1121529914053157077),(1017,5111761478491907553588130760482848),(1018,9298280542513239957673),(1019,1139542659805020272),(1020,136354878636151),(1021,1085473625417711761),(1022,136353804632183),(1023,136354878374007),(1024,133602676392070),(1025,100067303014454),(1026,4169256928722152669222),(1027,118211527385238),(1028,544997684231585830),(1029,7969961829223347151000),(1030,1040450275608043655),(1031,2287643980713756401678),(1032,1310874),(1033,1121523864993988761),(1034,1139547611231568050),(1035,4722659249833994616863),(1036,103914385932352),(1037,136353804115998),(1038,963850593868234838),(1039,129206979240051),(1040,1134987379708313724),(1041,864771402066083904),(1042,105561707200630),(1043,13892845721),(1044,139101174341792),(1045,13893214362),(1046,14228791503),(1047,1094501717473943687),(1049,594266230590089642579868377120),(1050,1089999765570019392),(1051,119311240413344),(1052,1117005969500332110),(1053,117659958960158),(1054,819735405792378934),(1055,1139516820342284448),(1057,1121530462063755417),(1059,869298644347723900),(1060,119309226680439),(1061,136351656632350),(1062,1139547611231617208),(1064,106115221569709),(1065,139101174382746),(1066,516151),(1067,128656954998923),(1068,824241204979908742),(1069,1117025761380720704),(1070,1089988770453708864),(1072,1139547611231699122),(1074,698092029250625550),(1075,8855405529915917942896),(1077,15771090990),(1078,1135022013384884302),(1079,9150548930944343949374),(1080,96218744242310),(1083,38991658108215576318369817),(1084,100617327558790),(1085,1135039057694302232),(1086,136904768676024),(1088,1035883993750577169),(1089,529900599445647248913774854158),(1090,73144734966614030524317744),(1091,14094557323),(1093,1089990421198307488),(1094,64684246648806721492082714),(1095,9298212941231439749181),(1097,8855473083357954695207),(1098,247715023881977881),(1099,13959930009),(1100,2914864812663677116442),(1101,116560246309013),(1102,216198623187427342),(1103,133056343752823),(1104,644048833722179610),(1105,106115154485418),(1106,128654538801323),(1107,101167351931027),(1108,2914878315216154837009),(1109,4611978786491785805853),(1110,1116994424628682904),(1111,73148646198845037141819454),(1112,106114281873562),(1113,16711688345),(1114,14497095833),(1115,8929070908473007734847),(1116,118211661627592),(1117,6973445782741283364896),(1118,1654923),(1119,5030631851262078839599242801250448),(1120,12416622746),(1121,626472622208523650349258973356),(1122,8966171562752638926986),(1123,1859759),(1124,36876591452328371157786674),(1125,133054799429734),(1126,9335106444226829901962),(1127,9150639008432972570679),(1128,106115221553305),(1129,133056813514957),(1130,4464503913093844484121),(1131,138554707361915),(1132,6604465837232668205078),(1133,6973445756352803045408),(1134,450653698544249363225538453530),(1135,133603012305062),(1136,35667111987164711735386134),(1137,38690090871222504912248857),(1138,1695883),(1139,3800308532600788828174),(1140,9335169527061702738093),(1141,136904768463029),(1142,9335174031206992150696),(1143,544971292731113504),(1144,599233709070705814546150678666),(1145,864757652734271518),(1146,4169243409676597600270),(1147,14430060691),(1148,1117027414004408500),(1149,4353683833214512390169),(1150,133603280740491),(1151,1720467),(1152,16980476085),(1153,1139547061408858324),(1154,16980025523),(1155,1103514963975757970),(1156,968375087236792473),(1157,869298094189404320),(1158,1085486821503779020),(1159,16175005903),(1160,129206710821018),(1161,53802881146522191408857120),(1162,1053940181017772170),(1163,6789226075724599992455),(1164,136355683680375),(1165,16980541633),(1166,64986515114354248252702858),(1167,8486466157489234174016),(1168,1080969473349263407),(1169,553960348433170446),(1170,9039481123398356893752),(1171,9187577528181639495814),(1172,83568722632727),(1173,381321197699219745740507365398),(1174,134704738697416),(1175,119311441715403),(1176,118211661652119),(1177,68727597850686),(1178,576527828351696951),(1179,9298280542513307254996),(1180,972895730905194646),(1181,133605092835482),(1182,6825826766117115674646),(1184,14564384972),(1185,118211594215559),(1186,563014832191529022),(1187,936862535705477262),(1188,968389382498336903),(1189,106114684625049),(1190,576523981403381822),(1191,16711885004),(1192,12013748371),(1193,563014832325795902),(1194,62266764043539230660755478),(1195,8486326530506415587462),(1196,76473745415952449643356333),(1197,292759816382890001),(1198,601702334265841999153923293240),(1199,106115020226720),(1200,2914864804417272725521),(1201,1135043461982617789),(1202,74960522106096258303393944),(1203,16174973137),(1204,133602945056918),(1205,1117010369090683032),(1206,211686776753012750),(1207,4169243409676329164814),(1208,576529479699947582),(1210,133602945089690),(1211,106114483306650),(1213,1646752),(1214,1139547061408858329),(1215,128657021845651),(1216,136905506873549),(1217,16174997664),(1218,139104933011692),(1219,954875282531164297),(1221,133605160050838),(1222,15772262554),(1223,16309199002),(1224,553978492321464352),(1225,136905573990569),(1226,118211594494102),(1227,6715398548333900587023),(1228,133605831098551),(1229,13758898321),(1231,1089999762885664792),(1232,128656954998988),(1233,133605831123122),(1234,4464404833902378024992),(1235,1080982672120594589),(1236,9298276038914215903294),(1237,563012083009732682),(1238,106115221397657),(1239,14564294809),(1240,16443154602),(1242,1089999768120156262),(1243,4353895502396998934550),(1244,117655663566870),(1245,626472924439983059257326633074),(1246,115462614130842),(1247,1135041812513849533),(1248,1094503914349478027),(1249,869295894494912657),(1250,76170222526800504077803552),(1252,119311173255368),(1253,1080949682677350433),(1255,824251651682672790),(1256,100616656593031),(1257,100067235586094),(1258,544997684231815238),(1259,13893116057),(1261,1135040157205880856),(1262,1089987120515678387),(1263,130307631440010),(1264,4538191809097435963421),(1265,118761685926023),(1266,139100369076378),(1268,14497210569),(1269,106115490054297),(1270,8486475169637500305608),(1271,9187577558973267239112),(1272,16711868624),(1273,8486331036855090659496),(1274,9298240005710962737182),(1275,9335142475773366419629),(1277,15906521293),(1278,614427),(1279,6973445756351863447584),(1280,15906570445),(1281,954876934013632654),(1282,391843957598208031),(1283,16174932128),(1284,136903761977547),(1286,64684246648837511576215634),(1288,1654867),(1290,106114818744474),(1292,1035913683047555097),(1293,15772303565),(1294,1080992019110232231),(1295,623997044361407791257462669479),(1296,1040450275608289415),(1297,133605092581515),(1298,9298276039463033012434),(1299,38688024583653881836445721),(1300,38690090632502035968401433),(1301,544999334170386520),(1303,508950193568473105),(1305,8486470661088258187398),(1306,1040450275608510671),(1311,1761427),(1312,8486466144289054720050),(1313,4464404833902377828377),(1314,139104932561077),(1315,6715299437806151417880),(1319,1121523865061089449),(1320,869296444452053116),(1321,4353683833214512390166),(1322,2914864804417272758289),(1323,7896026202246511738904),(1324,115454090272782),(1325,4353895520541424082966),(1326,139104060072091),(1328,945803754194862111),(1331,9335174029561080512725),(1332,38690090632502035968426009),(1333,12215099455),(1334,1139544862251368652),(1335,1139543761196081361),(1336,869296444452053046),(1337,139104933011649),(1338,4722659249833927507985),(1339,139104529907893),(1341,13758603409),(1342,1053937981860438159),(1343,12507189738243388162054),(1345,810742502202212376),(1346,3210012709046534217745),(1347,3210012709046735552537),(1348,3210026236888182112281),(1349,2287607951916737413137),(1350,391858801005035551),(1351,1121502421899804825),(1352,1053941280395296874),(1353,16980476097),(1354,3210012722241076453390),(1355,1089977225380692082),(1359,132504104575136),(1360,16712081568),(1361,139102516641946),(1362,16980541597),(1363,1121502422705234089),(1366,69515522271830138377453582),(1367,139104463011997),(1368,98967590625448),(1369,1135043453794582643),(1370,698105774689484831),(1371,1139547610761756872),(1372,1089971177127100555),(1373,580990743364321294),(1375,9150233644879191466009),(1376,1139547061408899277),(1378,9335174029561348849864),(1381,9298239976027773534337),(1382,927840490828922958),(1383,1139544311555875029),(1384,972895730301067417),(1385,1139544311555596466),(1386,1925259),(1387,133055269994698),(1388,9335106441478050889866),(1389,139101174317210),(1390,12617924765),(1391,76171514195240371220742273),(1392,1089975025887764626),(1393,1089971176791556242),(1395,69820188958170200666505248),(1397,129205234016395),(1400,16174973088),(1401,1089988771796566162),(1402,8929278091650200658094),(1403,8633923001094430376107),(1404,8486430115490425069607),(1405,129205569691802),(1406,9187564044322335940742),(1407,118761484189841),(1409,616564265785070719723181252782),(1410,16980467885),(1411,73148646126795141430788234),(1412,8929278091650200617164),(1413,16980582581),(1414,4219246330294658328979492876402824),(1416,1089974476131958954),(1417,76473598085222830704083124),(1419,139104463184077),(1423,136903627743435),(1425,216198623187427345),(1426,1139547611231748280),(1427,9150548930945954291766),(1430,16980541613),(1431,133603280740506),(1434,8966153548904489402536),(1437,9150688575523980214422),(1438,60453412252694212653424774),(1439,2914864803867114258449),(1440,133055269953741),(1441,1121530462131069129),(1442,9335169527061300281544),(1443,9335169523761154588851),(1445,139101174382762),(1447,14497095825),(1448,1121529913046376658),(1450,133602072543379),(1452,139104530219221),(1453,1121523315305160857),(1454,130306356682952),(1455,15502655534),(1456,116009685147786),(1457,136905439781066),(1463,129204563075226),(1465,12148097178),(1466,819754099772031030),(1467,12953403549),(1468,133605831155925),(1472,133603280724138),(1473,13892845713),(1474,106115020071065),(1475,133603280502931),(1476,596758433233548811791408177292),(1477,139100838830253),(1478,16979992749),(1479,8966135533403448066102),(1480,136905506963637),(1481,869298644146520118),(1482,12617859219),(1483,127005807689782),(1484,396364601467789343),(1485,55617339886177951920021518),(1487,1103514961828012178),(1491,98416425255046),(1495,133605831139506),(1496,133605831139509),(1498,4169256924873861890073),(1501,968391031765778567),(1503,8929093426470473384082),(1505,963853886832238615),(1506,963870386016215063),(1507,810742502202146832),(1508,132504104665261),(1509,128107534688406),(1510,508942495175229454),(1511,1035926881885814886),(1515,118761484574880),(1518,139101979771053),(1519,16711803040),(1523,1139547611231699127),(1525,1139547611231772898),(1526,79170139185167),(1527,113259361722383),(1529,12215238719),(1530,2914864812663677116438),(1532,968374537145409671),(1533,1703969),(1535,134156727894231),(1537,927847080649941007),(1538,864790096045736000),(1539,1089970077414260850),(1540,869293696008708231),(1542,7121253958802984001682),(1543,98967590600734),(1544,1139516820879220896),(1546,9150620988537844391975),(1547,14094532783),(1549,16309215386),(1551,12416622762),(1554,133605092892873),(1555,824256600088977543),(1557,76171477315281164491440278),(1558,9335142472474495918250),(1559,139100838797483),(1560,1139547059328016557),(1561,833262149740863630),(1562,4722659247634904252433),(1563,38689795484596856615796783),(1564,134156727500975),(1567,923341288442667156),(1570,130306692276427),(1574,139104530219189),(1575,1974499),(1578,1139547611231781052),(1579,1094503914685259949),(1580,7600878270131204579382),(1582,106115221594272),(1583,6494042137350181625991),(1584,139100838895797),(1585,788223404620783751),(1588,106115020177568),(1589,131953610063935),(1590,1121502421899878560),(1591,14228791441),(1592,299617156619161784526542594073),(1594,9187577558973266985127),(1595,869298094524981419),(1596,7969961829223346929810),(1597,1121515066820567210),(1599,38688024583653881836462109),(1600,7114375198),(1601,38688024583653881836462105),(1602,828762948294066311),(1603,1121523315305357481),(1604,1139547611097038878),(1605,16979935389),(1606,139101174431920),(1611,16175005908),(1612,355810761995763743),(1615,1139544862318485692),(1618,544983389170819097),(1619,1720477),(1620,516143),(1623,1035911484024561697),(1624,869298093920878737),(1626,1139516820946280621),(1627,1085473625149415454),(1631,134156727763127),(1632,136902151209113),(1635,8892199938323725557814),(1636,118211460300960),(1637,9297843626821280489496),(1638,927841582420713487),(1639,1139545409590984885),(1641,3210012709596625575950),(1642,26297051306314062910111761),(1643,508942495779250208),(1647,1080994218401956011),(1648,124806113878154),(1649,1117027411990945981),(1650,9298276039463032750258),(1652,74960522106096258035064984),(1657,463918595744325646),(1659,16174547097),(1661,3800425643785434161174),(1662,106113676853264),(1663,128656955023564),(1665,9298276032309361516649),(1666,1099011915244781735),(1668,139103992930461),(1670,9150675058121249792105),(1672,1116991675178483832),(1676,819740354534367366),(1678,1121528811319910573),(1680,15772278931),(1682,1053945678844510380),(1683,1053948427959181486),(1685,136905573728409),(1686,9298276039463032791223),(1688,76171477315285562605101225),(1691,13691519129),(1692,463901001410535438),(1696,792729753094307879),(1697,1310747),(1698,1139547061408235673),(1699,4169256928722756698144),(1700,14497251535),(1701,13892821145),(1703,1253521),(1705,139104932602037),(1707,1121502422705283232),(1708,139104530112700),(1712,1089998668676251814),(1713,623997044361407791257462661287),(1715,136355683942519),(1716,626472924366146514227314466984),(1717,76473708765675175179354262),(1719,103916131229862),(1721,13960315033),(1722,9335142502163591880850),(1727,74960116007446329566691358),(1728,6752197464743073595422),(1729,475423986523432632772171399199),(1731,100616723824797),(1732,9298023803246062305434),(1735,76169041809058652980764698),(1736,806192165813674015),(1737,3210089283435748392991),(1738,1134992876326101017),(1741,1135007169910759478),(1742,126456051982423),(1743,864786796167815192),(1745,1089999766509543502),(1746,9150404794861318774800),(1748,828762946549137542),(1752,62264992764290038153609247),(1754,3712052378168065885312100885331982),(1757,113260100632654),(1758,134702188298408),(1760,1117025762320244814),(1762,133056611442718),(1763,8523220015904585826442),(1764,8634098644228005576842),(1765,129204831051806),(1766,1121529912375025817),(1767,1135039063197180016),(1768,9150512902143969075257),(1769,126458199982199),(1770,810742502202245148),(1771,4722659249833994739744),(1772,136354877857822),(1773,1080962878159519856),(1775,126456051982451),(1776,8892199937224146821292),(1778,1089999767046414422),(1782,8633923002193740660904),(1784,138554169581598),(1785,1080963428250927248),(1787,129208052138062),(1788,106114483224721),(1790,1035927980054863896),(1794,26297051441430848226975769),(1795,1139516820677820584),(1798,9150548929847785488503),(1810,9298276039463033053394),(1812,136355684073591),(1813,72544072590572630381633702),(1824,1080990362393010288),(1827,1040450275608486038),(1835,8855504605810728960144),(1837,616568195125877223662843969680),(1839,129202817450008),(1842,869298094524801169),(1847,1135024762096869462),(1848,4169428079254035374094),(1850,1080990368768385136),(1851,1080992568866095151),(1853,9150512881256066572303),(1855,4353679326865904680982),(1857,355810211233259542),(1858,130304208887976),(1859,76473413397076021429518480),(1861,1053939631262097546),(1863,3800421136337515962385),(1864,4169428079254035619857),(1866,76171292622640105196544178)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34446385050c49 0x2428f82e9052a 0x974147451f8546 0x15043c987690236) (w 0x141402484e10aee 0x8cc0898013118e 0xba417182eb048e 0x280c2c0428f8546)) (q (w 0xcc411b84b50a8a 0xf7c4cc89a3052a 0xafc00581e3004e 0xba417181f70b5a) (w 0x12d450145418546 0xf7c15189991346 0x315c2c083df804e 0xa540f1800b0a82))) (q (q (w 0x16b415f82e903ee 0x6c22a0c2a305c6 0x147c123854102a2 0xa8c14782e9052a) (w 0x77c2bf8dba851f 0xa8c1748295051e 0x4c2118768851f 0xa8c1aa8d89027e)) (q (w 0x108e11981c506ae 0x280a1efc4e107bd 0x1a4030854188f6 0xc5c1ef81bd0212) (w 0x27cc4cc89a31a5a 0x15fc2bb857b09c2 0x704071851f0846 0xd5c15183551b12)))) (q (q (q (w 0x7a2211c233038a 0xb046b78c391a0a 0x60c40b41e98386 0x534024868f04ba) (w 0x1a3433f871d0afe 0x8cc08980131046 0x91c19f81510a3e 0x15062a081088a8b)) (q (w 0x2ac42a0831301b1 0x13842c089991346 0x18c03589c10432 0x147c2a289750366) (w 0x7a4123828f0846 0x76c0e945418546 0x1e4c3b48acd04ba 0x15042be857b0092))) (q (q (w 0x8cc089801303d2 0xa3c211833f0546 0x30dc3b441d3848e 0x8cc08980130f26) (w 0x19743b5454185d6 0x11bc14286f70d7e 0x15dc462813f029a 0x8cc00980490a82)) (q (w 0xa1608e82eb000e 0xc540c389a50f2d 0x1f8456686fb0d86 0xaec142823b0afe) (w 0x47407e810505d6 0x4c19f842303a6 0xa3c07182470466 0x1b0c544878a83a7))))) (q (q (q (q (w 0x15fc3f082858df6 0x4fc11980130476 0x143c08280fd165e 0x108e14781d311fa) (w 0x3384672853b0c61 0x70c0e083151a4a 0x150608d88fd0546 0x104c1958ce10b35)) (q (w 0x34942bb8acc8a8b 0xf7e2bd83de8a8f 0x315c1ef82850ed1 0x15042a2830b0a8e) (w 0x47407e81050846 0x23f408d813f0a1e 0xa8c14781d3165e 0x1e820e9c2330026))) (q (q (w 0x335c38286cd0cba 0xa140a6846e850b 0x235a142c13f0026 0x44c14885770c62) (w 0xce4116857b113e 0xa162b88013050a 0x24619c80910981 0x4fc0a6846f0cb9)) (q (w 0x13742d1843d0122 0x1afc3b58775106a 0xa143b886f70ede 0x8cc00982eb062e) (w 0x15ec44f8577051a 0x20d4464409183a6 0xa163b8876f0eea 0x18c21efc1830e05)))) (q (q (q (w 0x15c419c882b19be 0x108e15188d70f22 0x18e452786f310b1 0x13761d184951796) (w 0x150625e83f90c61 0x1376150801f09b9 0xcdc14b85d50c5d 0x151e59788d71546)) (q (w 0x184c0e488050f85 0xa14048842305ce 0x15ec1198049114a 0x23c420285710afe) (w 0x1d1431780070b6a 0x15042a3801f09ba 0x82c46b828d1546 0x190419c8b2f066e))) (q (q (w 0x98458440918c7a 0x27a45844285929e 0x4e2211c3a3129e 0x2abc173889b03f2) (w 0x4e600f83170952 0x3a2c14089b11bd9 0x7e61a7862f04f6 0x118a26ec1630d59)) (q (w 0x2d04536845b08be 0x116c584446391ae 0x267a2a0cac11342 0x24141544547912a) (w 0x25fc0358ad90a9f 0x30b22aac4bb097a 0x250464b4585838a 0xb9c0ab86888b13)))))) (q (q (q (q (q (w 0xc5424a847701be 0x2441ab8c070996 0x235c585857307a6 0x155457144cb8976) (w 0x15cc1e988d70996 0x371404780db10ca 0x15cc02485711b46 0x54434444cb8c82)) (q (w 0x26ec6ba84c48b37 0xe741cf84228c53 0x23c1e988d70c52 0x19042b980491b8a) (w 0x368c2658de50756 0x18a62b789b50ae2 0x18a41bb8af50989 0x20d42658de50756))) (q (q (w 0x15bc4da88d70b1e 0x15c46d18dc5011e 0xdde32085730092 0x131656089c90989) (w 0x13141ce839f1611 0x1246e2808f11ae 0xeac1bb86410ae6 0x26d42b88da31bca)) (q (w 0x150409844c58ade 0xddc2b888d7098a 0x2b0445c89a08263 0xe741cf8588898b) (w 0x4c42b88377098a 0x188c027413191ae 0xe7407480f70d9e 0x36c4914377858e)))) (q (q (q (w 0x2f436b44c586ee 0x190416982d5055a 0x73c00a87850c7a 0x26d4043837701b6) (w 0x13140478da30af6 0x664115807a810f 0xe2c1c780af0e42 0x191c3ba834f03f2)) (q (w 0x21c0278623133e 0x368c35684250072 0x131403e808f0102 0x1f0c46b86350476) (w 0xe7c1ce80070262 0x9245864087858e 0x15a405c41998426 0x7e66318585180e))) (q (q (w 0xea41ce84370331 0x20c356803903f2 0x235c2bf8da307e2 0xb1c1ce80070262) (w 0x1f432080870092 0x188c4cf80e902f2 0x666320839d01b6 0x7e666f85850ad1)) (q (w 0x6661638199009d 0x1241ce857f1611 0x6642328641010e 0x3c432f4087873e) (w 0x190417d817502ee 0x1f0c3d687850e5e 0x122078c7c90262 0x4fc07881998afe))))) (q (q (q (q (w 0x2c240b284bb0dd2 0x115421183af106a 0x235c32086351bca 0xe7c1ce800901b6) (w 0x18e2078c0870ec2 0x21c3b080f11282 0x18ca043c707073a 0x18d425d890711b6)) (q (w 0xbcc00480db0c82 0x1f2446b8a93106a 0x4fc36b8dc481e3 0x2b140fc80f102cb) (w 0x235c04380db0262 0x301a078cde50ec2 0x8ae1ab833118c6 0x3c45a08165160d))) (q (q (w 0x1d84004800701b6 0x2a4c03b40f19bca 0x4c43e18ac503f2 0x1904024808701b6) (w 0xef44a3407791ae 0x2046d186ad084a 0x5961d0807d011e 0x3c406d807702ee)) (q (w 0x4fc6e286410092 0x2a4c30f883480ef 0xe8c41583f91b46 0x1dc25d84bd088a) (w 0x1f0c32080491b8a 0x3c446b80870262 0x279458f85d480ef 0x18ac00483a1173e)))) (q (q (q (w 0x3c446b84bd07f2 0xdde115863085f7 0x15f43178d0d1249 0xd4c58587c905e6) (w 0x4c43e1863d0c6a 0x20d403b876111ae 0x8ac2138884886f 0x18d4317822b867e)) (q (w 0x4c43e185d50c82 0x20d41d0807711ae 0x27c2213c2fb086e 0x109c115863107fa) (w 0x1f0c3208635086e 0x1dc07888d70262 0x15fc118883505f6 0x8ae03b80f111ae))) (q (q (w 0x8ac1d18445182d 0x1de04380f100ee 0x3c623181051775 0x175448182cf0c5d) (w 0x8ae5fc82970742 0x8ac18a84e3180d 0x4145fc8273052e 0x8ae03b88d7000e)) (q (w 0x28bc356890106ed 0x234c56b83dd1b8a 0x1f0c1d0822b160e 0x235c00480070262) (w 0x1faa115c57f1b46 0x4c41d189a1088a 0x15fc46b80870012 0x8c4469422b8456))))))) (q (q (q (q (q (q (w 0x4c40608a93080a 0xb9a060c07711ae 0x28840f183bf1c56 0x1532118c1050b02) (w 0x371419782cf811e 0x8c458388d30c62 0x4c43e184e51b46 0x235c004800701b6)) (q (w 0x1904115804900ee 0x3212118c0c1106a 0x18c431086010ac6 0x5942a6832f0c5e) (w 0x41425b80e51b8a 0x8c45a0882b07c6 0x235c06d81310f86 0x1904115804900ee))) (q (q (w 0x3712060c0c1106a 0x1243e18da30c3e 0xebc41a86410456 0x4c404380c1158a) (w 0x3c431a807711ae 0x21c03b80c10746 0x233434440778262 0x29b40e3833c810f)) (q (w 0x12ec25e80df00d6 0x22ec04840c182a2 0x4c43e180db0c6a 0x1dc11d808702a2) (w 0x85445240f191ae 0x1a220b2c00d15c6 0x8ec03b816507a6 0x53c2cd40f181e2)))) (q (q (q (w 0x3c603b80f102cb 0x2b6c11d80870aa9 0x59446b80f10eea 0x1dd456d86d900ee) (w 0x1dc0b288d701e2 0x11c0e38a6c810f 0x12f40328c3305ce 0x7542bf885701be)) (q (w 0x2ae410c86f3067a 0x1dc0b2813111ae 0x11e32080870092 0x26d41d586031b89) (w 0x379421e863d0afa 0x3342888761147e 0xcdc1ab89e5180e 0x1904043804911ae))) (q (q (w 0x368c34484bb01a6 0x175403b8165008e 0x12ec06989e50896 0x59446b80470d12) (w 0x20ac211408780ee 0x28fc22585d5010e 0x1a2425d80d313ca 0x235c03b8165008e)) (q (w 0x29b4469862a810f 0x28fc09888d7010e 0x11e03b80470d12 0x173431888d30845) (w 0x173431740778c5e 0x3c631788d6810f 0x2dc07a81530009 0x29540418961014a))))) (q (q (q (q (w 0x2961b282e0800b 0x241a05bc00d1199 0x36442b80df092a 0x182c30380b71b52) (w 0x2940ea815703f6 0x184c1ab8a91062a 0x3d646b8353008e 0x2c2425d854102e5)) (q (w 0x22f41f481510182 0x1622098c8d701ea 0x12ec5608153888a 0x3d446b81310182) (w 0x235c05b80d902a2 0x2744514899e81b3 0x190431a80d90376 0x2a441a78835067e))) (q (q (w 0xd64372835306ae 0x11c30980f50f7e 0x267a06cc8d7016e 0xf7c41a41659486) (w 0x235c1ac86e5069e 0x4c20b9c0470c26 0x111425d413191ca 0xc4c513899e842b)) (q (w 0x190431a80d905d6 0x2a441a78835067e 0xd64372835306ae 0x366023861311ae) (w 0xcfc320863514d1 0x3d43df834f106a 0x11c30988d702e6 0x1b2c08089ce8457)))) (q (q (q (w 0x2a4406c81d50456 0xd4c023861306ae 0x229c0dd40d991ae 0xc4c06c813113a2) (w 0x11c30983571522 0x5cc0b288d706a6 0xd3c41a833f0c82 0x184c07a87bf11ae)) (q (w 0x2d0414440d9808e 0x2ee26787910176 0x190431a82f1144d 0x1b941a78835067e) (w 0x3643ae88d706b2 0x351207ac0470c26 0x1efc17989a502fa 0xd3c41a833f0c82))) (q (q (w 0x1b2c06c875d11ae 0x4c6023861301ea 0x28fc34980e1018d 0x299c29082070296) (w 0x128c409857d0ae6 0xd5c548832506b2 0x18d453a40c786a6 0xeac041888281c3)) (q (w 0x379405d80f7080a 0x37140708049018e 0x1aa44da817d0832 0x353c5ad84d3099e) (w 0xcfc3208131095e 0xd5c548834f106a 0x3643ae88d706a6 0x11c30980f50d96)))))) (q (q (q (q (q (w 0x190432e899e8177 0x31e6f28dc5027e 0x2fe40638309122d 0x1a4c0e28d2503be) (w 0x2ec19b8151029e 0xb7a06cc0470c26 0x38607e81d90626 0x38407ace850c61)) (q (w 0x5440a78693066a 0x3d419a40e1866e 0x31a098c8d70176 0x7040ec8d25123a) (w 0x53c34983350262 0x364070833702a2 0x235c02386130176 0x414063809081b3))) (q (q (w 0x2ec04840e18176 0x4c46b580c68263 0x36414b80bb11ae 0x125431c40c781c2) (w 0xc5405240e18746 0x2f74070413183b2 0x19746f2414b810e 0x37140988a910296)) (q (w 0x267c0638091027e 0x11c30988d70c82 0x31e06c82970176 0x2a440f18bdd0271) (w 0x21c09880a504e6 0x4e607e8007052e 0x1eec515850d0b2d 0x7240f188e9136a)))) (q (q (q (w 0x18f44e882e71522 0x1efc07e80bb11ae 0x3c20b2c0470c26 0x4e40b240f18b6a) (w 0x11c30980c705d6 0x235c05d80d9052e 0x1efc07885f882cb 0x11c309863d0c6a)) (q (w 0xc5c09c40f18176 0x11c309816501e2 0x235c06c80c70176 0x133c0e38cfe81e3) (w 0x18c431780771402 0x121c06c80bb11ae 0x52c59d407781e2 0x1dc4e8862f1522))) (q (q (w 0x184c46b80c701fa 0x36414b80bb008e 0x1a4c0a8809080ef 0x184c06c82a100ee) (w 0x371a03bc0bb008e 0x2dc2c08a9102a2 0x291412581f50122 0x564202858f0d16)) (q (w 0x235c31a8233075e 0x24605d80470c26 0x60c408814d0dc9 0x20d403b817d1b8a) (w 0x1de02386130122 0x135422f8a6f1115 0x12742a3409189a6 0x1b9409f80770eba))))) (q (q (q (q (w 0x37140238613029a 0x31e22289a0816f 0x268206ccc6f085a 0x7e2078c47f077a) (w 0x3fc0788445192e 0x280426780d9034e 0x5341ba8077016e 0x18c40a781510d26)) (q (w 0x184c05d862f0122 0x379205bc8d7008e 0x1dc3ae80b70dae 0x5343728183027e) (w 0x2de6e280470c26 0x153a078c0570091 0x2dc25d833701a6 0x2de03b80bb11ae))) (q (q (w 0x34e19b89dd0975 0x87c55385730805 0x8b474280d302a2 0x368a069ca931622) (w 0x37142bf86a914aa 0xe3409f827702fa 0xafc19b8d25191a 0x246c06981c50572)) (q (w 0x1dc05d88d70c82 0x11c30980b70ee2 0xc2c1848544808f 0x46c47e81c3060e) (w 0x1d1c1714077808e 0x2ee5448702816f 0x46c6928077016d 0x7a203bc1c5008e)))) (q (q (q (w 0x11c03b82bb023a 0xcc436c891480ef 0x1dc41a78e9481a7 0x1c0c08e82eb13c2) (w 0x5440a786e50d26 0x34c4ba833f029a 0x54434940d3808e 0x11c08e82e304de)) (q (w 0x8bc54840ff8662 0x9c0ef8c3304a2 0x3fc0a8814f0d26 0x34c03b80470662) (w 0x1dc464186ca81ff 0xbac18683130e06 0x25d410987471522 0xcfc06980ff052a))) (q (q (w 0x1dc02386410c6a 0x1b2c05d879e81a7 0x7541898771123a 0x84c05b8a91061a) (w 0x46c47e80770c82 0x11c0698b2f027e 0x19045448770816f 0x1e7c3ce86cb027e)) (q (w 0x143c381810501fa 0x11c47e8b2f0c6a 0x154404785f68177 0x1e4207fc6410466) (w 0x9143dd808f0ae2 0x3fc3b88641100a 0x7241058b2f027e 0x12408d80bb12d2)))))))) (q (q (q (q (q (q (q (w 0x1dc0698641016e 0xb8a03bc703008e 0x23f403b811d0a1e 0x143a03bc04701a6) (w 0xfec10f40b791fa 0x13840db81e104de 0x2ee0238b611332 0x2dc19888df0db2)) (q (w 0xdc02382e3023a 0x47446f82e30176 0x31fc4114037808e 0x208433f868f069e) (w 0x190431a814d02a2 0x11bc21940bb867e 0x34e19f82eb069e 0x1bb43d38a870da5))) (q (q (w 0x190431a80d31be2 0x53401b80770c22 0x4fc05d810501fa 0x11c08d897504de) (w 0xdc17580770c22 0xc542e940bb81c6 0x34e003821f0e6e 0x1b4c0a68d950cb9)) (q (w 0x18443208df10f4e 0x4fc07e810500ee 0x2b4c463821e81ff 0x4e60238007038a) (w 0x26a0a5c4b3099d 0x18c404dc569073a 0x87c46389a30ae6 0x3fc07e8047000e)))) (q (q (q (w 0x56605d81050662 0x18d40ac879d0825 0x31520acc0fd006e 0x4e40ac81311d0a) (w 0x2ec023833101fe 0xe741fb814a81ff 0x21842bf84bd07e2 0x8a406988c71346)) (q (w 0x3fc59788c1122a 0x11c003810501fa 0x2ec01b80770c22 0x86428f81b281a7) (w 0x3fe05d804701a6 0x3fc48a8a230855 0x34c05b80bb0662 0x8a45588313008e))) (q (q (w 0x2ec06980b70576 0xa3a05dc037008e 0x30ac5d78317138a 0x78c0c1804909c2) (w 0x6c46f8877903be 0x5440a7879d0dda 0x18443208635029a 0xa544b4803700ee)) (q (w 0x1c1203bc0470176 0x3d408d40d399ae 0x31340d8800b06ae 0xa540a8814f1b92) (w 0x11c05d896903ee 0x11b201bc077006e 0x11242d740778c7a 0x18f423540bb8b92))))) (q (q (q (q (w 0x133c09384d481eb 0x2ee05d804681ff 0x1a8209cc35915b9 0x63c36e86f70302) (w 0x5662378d4f0297 0x2d720b2c139069e 0x25ec31786310b92 0x2fec0be804702ca)) (q (w 0x3494658816a82cb 0x1544113814d0632 0xe341c78337066a 0x5fc6f8417382fa) (w 0x1b94548831f0d96 0x211c6ca86d2831f 0x18440c741d9869a 0xd2c1a4816503b2))) (q (q (w 0x6046f8418f869a 0x1b9454882810d52 0x60438541d982ca 0x1bb439b82810d62) (w 0x63c1c881d90c22 0x5f41a4834b069a 0x1c2a0b9c17302ca 0x64c358418f8306)) (q (w 0x37c40c381890da6 0x5943bc818f0dda 0x534408418f82e6 0x37c20f1c17d03b3) (w 0x1dc40f186e50306 0x5cc0b2818f0c22 0x1a4c308882082cb 0x63e0368c6a82e7)))) (q (q (q (w 0x1220f1c5e707c9 0x3f46c041e993a6 0x12e0258112840f 0x44a037c57300dd) (w 0x24313422b8586 0x92e0048a328463 0x44a137c6550fc9 0xdbc214427395be)) (q (w 0xa261b68a8884ef 0x215a147c0090ce5 0x7bc23742c3910e 0xb7e32a866083df) (w 0x4a17dc36b1009 0x1fc457430799f6 0xd961cf84d08613 0x44a1bbc3731515))) (q (q (w 0x1a430640118022 0xf7e2f28470877b 0x145a1f2c5e914b5 0x195432343fb838a) (w 0x108e11789588827 0x1592213c4af0959 0x19442fd41f983f2 0x10ce32887e88853)) (q (w 0x2fd221bc18f1065 0x1954573437186e2 0x10fe1cb843e88ab 0x2552231c36b0fe5) (w 0x32a40a3447f80fe 0x12b61ab89f6828f 0x6a193c3270521 0xdac6da401b86da)))))) (q (q (q (q (q (w 0xdb6329829086d7 0x13161ba811306f5 0xc22139c27307a1 0xdbc47343098226) (w 0x13460c488a88997 0x1ca287c30b1ad1 0x12740b040738936 0x12141df84e08a23)) (q (w 0x13c071844d175e 0x11c32086d702ea 0x58228bc165006e 0x145c3ae45418946) (w 0x53c0b9813f006e 0x145c3b2454582a2 0x4fc01b85450c22 0x15160a8814f02e6))) (q (q (w 0xc6618f83190015 0x53c0b9813f0a2d 0x366c3ae431f82a2 0x1de417989128a8f) (w 0x153e45a86410c6a 0x121c2a78ca50da5 0x1f3425d843d1732 0xdc2a3854502ca)) (q (w 0x1de07b80768a9f 0x133a2aac0370a8e 0xe8c25e856587ee 0x18242e387370a42) (w 0x153c2aa84870c16 0x11c224843d0c22 0x151419e83370452 0x122c341455585d6)))) (q (q (q (w 0xe8c36983f30912 0x182c29785210346 0x1bb40af87af090e 0xc8439a87891032) (w 0xcdc11483490e6e 0xde42368779067a 0x18f432086350aaa 0x1b5c308854f01ee)) (q (w 0x11c224843d02ca 0x151c2a28337067e 0x15f448a415f806e 0x12262a2833d0db2) (w 0x122e2a282490679 0x375c35882810ef1 0x94c245804906ee 0x3dc0b286410c6a))) (q (q (w 0x13845c88737067e 0x8a4023854f0912 0x151c2a2833d066e 0xf3c057448b806e) (w 0x1e643588425082e 0x1ac4b6808f0102 0x245453e800700be 0x11940b286410092)) (q (w 0xcf419b822901ee 0x151c2a28489131e 0xf3e2458047006e 0x8640b9801502bd) (w 0x13842d98453079e 0xcf402387c10912 0x27fc19b40158a8a 0x57e2a281650c6a))))) (q (q (q (q (w 0x5942b88e830f21 0x184401b854701ee 0x57c12e8dcf002a 0x57e00a86110ee2) (w 0x2bc20b8041078d 0x13042bd8449084a 0xa0454a808f0f22 0x18c02f806b001e)) (q (w 0x24541a58349000e 0x19040af8337067a 0x15142328165008e 0x5430880370a8e) (w 0x2a2c35440418476 0x3dc00a86110082 0x59432080370a8e 0x17e3208b5f0083))) (q (q (w 0x18f42bf81ed0f21 0x1ec402385b3087a 0x184407b805f09c2 0x12401b8547002a) (w 0x138200ac6410082 0x1060238baf0afa 0x24ec19e806b1229 0x151c18f8041008e)) (q (w 0x5601b8015009e 0x10631e863511c5 0x17e3df86110f99 0x235200ac0151be1) (w 0x18b42a84063839e 0x54023834f1696 0x15f42cc8d24815f 0x170c0578037191a)))) (q (q (q (w 0xd3c023891b09c2 0x89c67040af802a 0xd3c19b8067015e 0xc2057c0151696) (w 0xc6410183c10142 0x75c2b48c8d073a 0x15cc2bf8c09049e 0x8b474289df1a4a)) (q (w 0x2bc0688a930366 0xd3c19b8067006e 0x119448d85cb1696 0x1da033c047002a) (w 0x5945304077951a 0xd5c1a983e0815f 0x264c0ebc62f02bf 0x5402388610b86))) (q (q (w 0x15f40f687b6844f 0x7b618780f7087a 0x2043688d4f0d5d 0x15c43e2854d0826) (w 0x19c3bb81ed0092 0x59438480370ec6 0x121c11386410c7a 0x1246c98762861f)) (q (w 0xc3c3cb43198c82 0x1c243b181ed0632 0xdc31e8487044e 0x2e643b141ed82ca) (w 0x7b421e80370e12 0x1d7c1678754844f 0x2e643a8430f9732 0x75a187c30f0633))))))) (q (q (q (q (q (q (w 0x520ebc5c30a36 0x283218fc0470472 0x2c9418f815f064a 0x89c43084e103ae) (w 0x11c31e843d03da 0x7b62328015006e 0xdc3b180af0e11 0x11c00a81ed102a)) (q (w 0xec04f8030815f 0x133c2598d4f01fe 0x6dc1fb81dd0a06 0x53c1ce84b707c2) (w 0x2684271857d02a2 0x10142e584e10976 0x11942d780150b92 0x11c2d980af0be2))) (q (q (w 0x27e47986f48077 0x1afc0eecd4f0b3d 0x190423680f7091a 0x244a0f6c0f70c7a) (w 0x190431a86d7027e 0x2bc033816503da 0x15f4187804883db 0xeac3ad86410ade)) (q (w 0x10140b2863d08d6 0x19c01b803b087a 0x1a7c3ef875e844f 0x121c0ae8d4f192e) (w 0x190431a8751044e 0x17c40338165006e 0x11c01d8449015e 0x7b601d843d03da)))) (q (q (q (w 0x2fbc3a7852d0811 0x15f434c8049083a 0x101432087051a9e 0x24a4235854b0ade) (w 0x10f4202863d08da 0x1c143ef8698844f 0x123435a8c971a9e 0x1bdc3818227090e)) (q (w 0x190431a81ed0dea 0x2bc0338165006e 0x7b6023803b0892 0x1064134800506f5) (w 0x121c64b84cf0ebe 0x369417987110ea6 0x15f407840058be2 0x190407a83ab0eb6))) (q (q (w 0x9a43ac87110ea6 0x3c42b7875e81e3 0x1407a83ab0eb6 0x17c432086351b4a) (w 0x10f40b28d4f05e6 0xadc023803b0892 0x2bc0f6809f0be2 0x772002c03700ce)) (q (w 0x27c002875101ee 0xdc32081ed056e 0x2bc2f8806702ca 0x243c0a084ce800b) (w 0x1d440b28a8c8077 0xc62078c067006e 0x3c60788067006e 0x1da407884870075))))) (q (q (q (q (w 0x140338015008e 0x3d61348d4681e3 0x11c243803b0029 0x1a8c07a87928283) (w 0x133c6a7809712ce 0x12340a086c31ba2 0xdc0238641090e 0x1405785f102ca)) (q (w 0x1dc3aa40f181e2 0x3c40028165006e 0x2ee05d801480ef 0xf8c09f89af1119) (w 0x228207ac4b70976 0xf8c4158417027e 0x11b41d28bc5135e 0x190407a843d08d6))) (q (q (w 0xec41684650c7a 0xdc02380f100ee 0x1de05d801502ca 0x15fc2b880d30091) (w 0x1dc37b809f0df6 0x59401b8641000a 0x2572002c0af00ce 0x13c31e8635089a)) (q (w 0x19e0238037000a 0x12dc1f480c9036d 0x120427080a70976 0x99c2268baf02c2) (w 0xdc002804f002a 0x19c2438077808e 0x28fc20381b680cf 0x1dc270849701be)))) (q (q (q (w 0x13c15b844d175e 0x17c40238037000a 0x1542033c06706ea 0x2142057cb85032a) (w 0x121409380bb915a 0x2d2c2818d250aa2 0x1dc1338ce30afa 0x16bc2e58baf09c2)) (q (w 0xdc002804f089a 0x208a03bc015008e 0xb0c51f86f70a2e 0x11c002804f089a) (w 0xdc2f880770ea2 0xb3c3e2406780ce 0x15bc02487090f2e 0x1dc3bb857d0af6))) (q (q (w 0x11345d7881509c2 0x13c00a81650c82 0x19c0238037000a 0x5409f8c1a802b) (w 0x11c01b8005009e 0x25f462284bc802b 0x19e0ce84d2806f 0x1f6a03bc0850489)) (q (w 0x5f40d181a50c96 0x15cc6938d1081a7 0x3c61d783d10ada 0xc3406f85351b51) (w 0x149c2b080f081eb 0x133c4a0849901ea 0x1abc35287a50496 0x68c36881a1034a)))))) (q (q (q (q (q (w 0x10141d783d10ade 0x133420740f18466 0x1e940788967086a 0x8cc202856f0d4a) (w 0x6840d186d107a2 0x3c60d286af075e 0x1e9411986a50e11 0x135421c86af1306)) (q (w 0x2bc426984a70da2 0x3c61d783d101e2 0x49e1d7856f07a1 0x134c1cf840f01a5) (w 0x5061198405192e 0x1e9c25386a50da5 0x1ac20b2c98315e2 0x59626a81650872))) (q (q (w 0x149c693856105b9 0x12642b9856d01ea 0x34c266824b1282 0x49c0a081a102ca) (w 0x10141e880f10c96 0x2ac2069c3af0466 0x54c4838b4b0b96 0xb142ae8529006a)) (q (w 0xd3c11984050e76 0x1cb40a78a931236 0x71c4d040f181a6 0x3a1458284e31696) (w 0xebc1198405049a 0x3c40698a931236 0x15448e8af281eb 0x1a442e888a30b96)))) (q (q (q (w 0x8cc2028e87052e 0x1292093ca931236 0xc340dd8c8d023a 0x53c078812701ea) (w 0x34c1a7872d02a2 0x3d634b871e81e3 0x49e35786510d55 0x2432078c1a501e1)) (q (w 0x50626a8af1085e 0x18ac09081c705c1 0xff441b830d0842 0x8ac21d8617049a) (w 0x134c608897b0282 0x8cc20284d51052 0x34e07880d3075e 0x3c6358864b0d5d))) (q (q (w 0x1c14380854b1011 0x2e22090c6fd0e12 0x34a0a0c235046e 0x23c3854153891e) (w 0x1bb432686e682cb 0x7b61c080d283bb 0x396c2de885102a5 0x76c30382f508be)) (q (w 0x34c18880a503c2 0x1a2c1a48152844f 0x89a08fc0d3023e 0x2940f681a509fe) (w 0xf52113c0d30622 0x8ae11380d304c6 0xb8c11ac51f0b7d 0x4a450f81fb149e))))) (q (q (q (q (w 0xd2c1a4811f02ae 0x294113822b070a 0x47e069831103da 0x34c08f83111919) (w 0x173c5c5815283db 0x2941a78c7503ea 0x34c08f831103da 0x7b627f860a82a7)) (q (w 0x7840d28e570c61 0x2941c0834f03ea 0x54c08f80d30622 0x34c188811f191a) (w 0xc442b78070823f 0x1fea038c11f01a6 0x9e40384153834a 0x1140694071823e))) (q (q (w 0x2fbc5cd8071023e 0x101412982790092 0x34c18881530466 0x1bf2022c11f00da) (w 0x4a2038c7010bd2 0x34c08f858f1a3a 0x23ac11a83b08253 0x1a2c08f858f05ea)) (q (w 0xb8c170802b008a 0x11606983110252 0x47c022857315f9 0x4a417182e10056) (w 0x13ea022c0d30622 0x246c03c40d38b8a 0x1c9a08fc5f5008a 0x17841484129920a)))) (q (q (q (w 0x114415385b282a7 0x7ee0748e8283eb 0x1b32113c09f0e11 0x117c2ec422b91f6) (w 0x17d402280788467 0x8e411b8984846b 0x1c1413486988497 0x23c3c942638dee)) (q (w 0x1fc13f42a78e0a 0x1d6c07b8700858b 0xc360b88e8285eb 0x11a187c6390379) (w 0x6dc2d943118af2 0x120425d8ba70192 0x106c22689e307de 0x2e6462c82f48633))) (q (q (w 0x11ac2a5846d08d6 0xc7e286842885eb 0xc9635a83030e11 0x18921bdc2eb1212) (w 0xd642374381823a 0x93c19c43af869e 0xf1e02289648763 0x1bf40b8848d07c9)) (q (w 0xf560238290879f 0x269a1e7c3cf0d69 0x24b21f4cc6f0872 0xfa21fec64f12f6) (w 0x29ec6648941085a 0xe341a48cb687d3 0xbdc35a81a30722 0x1c2437a82eb044e))))))))) (q (q (q (q (q (q (q (q (w 0x103e18b8d2a880f 0x1a8a210c3cf0e11 0x15a2212c6a719e6 0x31bc34a44299402) (w 0x4ec15e8134885f 0xa044c380b2826b 0x4ee1e787008167 0x1d5215ec5c31325)) (q (w 0xf3e0ba80f711ba 0x11963a881890d3d 0xa2a244c2bd11d9 0x1754536448b834a) (w 0x982247c39d073e 0x253c1874261929e 0x17340a88285158a 0x157c5828b2d09c6))) (q (q (w 0x18c41168339172a 0x359c412428586ae 0x2c1402380450226 0xc0c275430f850a) (w 0x5d423f870906fe 0x2c402285f501c6 0x11f420a83c50afa 0x5f41878b3b13c6)) (q (w 0x23e424784cf09a6 0x44c0e28285038e 0x2c1459684e3008a 0xce409f83350abe) (w 0x2c61ab8631045a 0xd5c0588c2f0235 0x1c2424686b48163 0xc3e18d8c5c850b)))) (q (q (q (w 0xdfe023829f0029 0x213415e82bb11d9 0x23c00d42bb8472 0xaee12582ba882b) (w 0x1bd2247c3491701 0x114152446588ca 0x20400d42a5808e 0x227c15244a584b6)) (q (w 0x10140e985770af6 0x1aac0408704854b 0x1b440c38708894f 0xa9424d80e48983) (w 0x11c1518014899b 0x135a27dc57709d7 0x12740a5817d0736 0x254a1cdc04508de))) (q (q (w 0xcfc19c450d8bb6 0x14a671289e28a2f 0x135a286c50d0dd5 0x111c4f644d78936) (w 0x27b221ac967086a 0x34c23e413d827a 0x46a069c4950746 0x66c1f4452d86b2)) (q (w 0x11442a876087d3 0x7c60f885358bea 0x232a2a2c911008d 0x3a41bb454f9a72) (w 0x1142a787608aab 0x1b3a2a7c25f0102 0x1d842b0c1a303f6 0x153c3ca817d008a))))) (q (q (q (q (w 0x165e35687070e96 0x1143b085610f29 0x5e22b0c17d0e0e 0x15c42b045998a6a) (w 0x15863a585970f86 0xbac23088fb0d9d 0x1f0c2748a9f0722 0x1143b080190a9e)) (q (w 0xd3405788b089d3 0x6040c286e90d9e 0x1140fd87608a9f 0x4dc1eb8b3c8b2f) (w 0x2bec1e941338266 0x165c367813308c2 0x158427487950a9e 0x1c1c146874b0d5a))) (q (q (w 0xa7406580cf0012 0x11c1934133818a 0x107c54f8afb0f92 0x14d400c84610646) (w 0xe2401e4137833e 0xac201ec19f026e 0x14d400c893d0712 0x1143b086cf01d2)) (q (w 0x314099803d034a 0xa3406780cb053a 0x73c3da403d8e0e 0x3a0c3ca857b1256) (w 0x5f407485350032 0x1c1c1c6838b04a6 0xacc57087610e96 0x316022803d0552)))) (q (q (q (w 0x196a099c0db0b31 0x91412081cb04ae 0x50c5df80ef0416 0x1e14397813302ee) (w 0x1143b085350f5a 0x1ab404086e901b6 0xe340cf81950e0e 0x2b843a580c50d9e)) (q (w 0xf415482b30556 0x399436740c5808a 0x1d8429a817501d2 0x137406d813f008a) (w 0x2b84383874b0a6a 0x11401e82a90566 0xf606d80c5027e 0x11841c689c3152d))) (q (q (w 0x58a062c19f1bf2 0x31435641338302 0x4ce3a585350266 0xd345c280af1621) (w 0x2be02281330dd2 0x1ed4248856f0f85 0x20402287610996 0x31419e820b0d5a)) (q (w 0xf4057813f0e96 0x14d440740af8e0e 0x31636780450ec2 0x4ce269899b129d) (w 0x31605780c50e0d 0x31209bcd570aa1 0x14d427e40c581b6 0x24541de84bc8287)))))) (q (q (q (q (q (w 0x50c19b85770692 0x1143b080e9007a 0x1c1c04780db0f2a 0x2bc367874b018a) (w 0x2be040880e807b 0xa42062c14d1429 0x44c0f8414386d2 0x1e5412e841482c7)) (q (w 0x1cbc2b685770f86 0x44c3a587ad0f0a 0x1c1c01e877501b6 0x6540238162832b) (w 0x109c0b3403d807a 0x58e02389af093a 0x1ed20cac5790079 0xb8a0cfc03d0afa))) (q (q (w 0x13b40cf41f1862e 0x95e29a8676833f 0x25143e5835d0c61 0x9c413587c3180e) (w 0x164412b877504f2 0x11c01e85350032 0x15fc3ca42578f7a 0x36c01e853512c2)) (q (w 0x1c1c36786ad01d2 0x1f0a06dc1a3034a 0x31b42b987c90866 0x1ed429a883f180e) (w 0x50c01e895f033e 0x11c29a801901b6 0x11c00c827f04ae 0x36c26a41438a6a)))) (q (q (q (w 0x14d400c827f0286 0xf5206dc195008e 0x114089803d0af2 0x14d400c80db0ec2) (w 0x10b404b8c6e8033 0x2a2a01ec4cf0a56 0x1fe03f86a1030a 0x36e24685df08e1)) (q (w 0x11408281031045 0x2d146658a2a8207 0x1b0c497841a8287 0x177400984b0832b) (w 0x15c4366849b0da2 0x1b0c3648195008e 0x65672f86c30af6 0x654202849905f9))) (q (q (w 0x1b440a18018833f 0x124c24c8487033e 0x1b320a1c49b0d92 0x50e2ba81430ada) (w 0x367c1b780450d79 0x19120cfc57d0d76 0x1af412bc6510bc2 0x71c25b427f808a)) (q (w 0xd3c27183f91a4a 0x9fc369891b1526 0x9fe36886cd0d96 0x1adc35a846f0829) (w 0x97432886c70d82 0x30410f8c8b0d7e 0x1b3435d86d109c6 0x67c2be856f04fe))))) (q (q (q (q (w 0x126c4a081950286 0x341423b89688183 0x1ae447e8963197e 0x6441782a30a3e) (w 0x1b4c12b86bd1266 0x124c2b786cd0182 0x50c365849b0da2 0x306c01b40c1833e)) (q (w 0xfe420d40378936 0x67e4a286ca832b 0x126c36885dd0286 0x297212bc0c10d92) (w 0xa8c164803713f6 0x50c4a0801506fe 0x95c369829104ff 0x1b4436686510bba))) (q (q (w 0x95e06086c90936 0x215435e80450be9 0xa4212bc2570563 0x1b3432885dd0562) (w 0x95c023849b0da2 0x95e0a180c10d92 0x44c193cd9f0521 0x2b042b98a9304fe)) (q (w 0x1b242ee89410aba 0x95c24d86d10182 0x1b242ee832684ff 0x1b4c32586cb0c22) (w 0xa42193c5730da2 0xc9c02286bd10aa 0x95c06086c90bba 0x192c0a186cb0c22)))) (q (q (q (w 0x126c368827f0da6 0x243c21a84ce8183 0x95e222813c8287 0x9fe060856f0285) (w 0x2962193c0c1192d 0x1ad40418369888a 0x1a5448786c30832 0x30419384cf0872)) (q (w 0xdbe49d8018864f 0x351c63782690d29 0x111c4054389888e 0x101441681d304ce) (w 0x10ba1dec0c1099e 0x202c071826709a2 0x133c35a86bf0902 0xe2406083bd0d86))) (q (q (w 0x133c23486bf056e 0xaec19386cd0562 0x14ec66f43898182 0xd6429686311402) (w 0xa8c1338c6f034e 0x134c26783270712 0x8c435c42678182 0x15e42ba8aeb0c72)) (q (w 0x18c450085690876 0x352463781a706b2 0x30426984cf064e 0x174420143898162) (w 0xd64552857704c2 0x133c19381a70c2e 0x2c413380c109a6 0x133a130c3890742))))))) (q (q (q (q (q (q (w 0x9841c483a101b2 0x15d412b40d98182 0xe24130842d01b2 0x29b206cc0c1099e) (w 0x15f42bc813d08b6 0x1b0c1b4808f0092 0xc9c2168c6f0862 0x133c20c86b50562)) (q (w 0xc4402442578182 0x1a540f184a50522 0x36412b84690d7a 0x1b1c36086b704ce) (w 0xac435a86bf0226 0x15e436540d98182 0x1adc25289450092 0x31a12bc6c70d82))) (q (q (w 0x1acc16f80490af2 0x10b41f48c6f0862 0x1afc08982570d2a 0xc9c36682b10d6a) (w 0x5f426780d90da6 0x4f2063c0c109a6 0x10b463784470aea 0x1aea12bc0c1099e)) (q (w 0x1b0435b8579094a 0x17046fe42618d8e 0x30436181d3105a 0x95c130869484cf) (w 0x5f435a86bf0226 0xf212bc0c109a6 0xf612b86cb0182 0x20c20483dd0751)))) (q (q (q (w 0x99c01e8695034e 0x133c20c84d30d6a 0x29201ec0c1018e 0xdf402482eb03c2) (w 0x2b9a0f0c269094a 0x1a541f486b30686 0x1b2435e86d103c2 0x642d081e30bb6)) (q (w 0x134c0be80c7007a 0x44c36386c10d6e 0x1b3415886b50d7e 0x30406c86d3064e) (w 0x73c041896e807b 0x15e436486c30d76 0x1af415885750aee 0xc9c366803d008a))) (q (q (w 0x31e461880ba818f 0x2a4c51f8a010ad2 0x1b3406089450da6 0x1af42f082b1064e) (w 0x31c365803d008a 0x3045a740c78da2 0x31c35a40d9807a 0x381a063c0d90d2a)) (q (w 0x4dc29788290256 0x2c4c0fc40d9869e 0x246c0978b0b1402 0x364095c0451526) (w 0x31c01e83270182 0x20c0dc896081b3 0x1b0c2bb819e825f 0x11435e81e3025e))))) (q (q (q (q (w 0xc9c36686d30562 0x133c20c817d01b2 0x134c35a81a50d2a 0xd9206cc03d0182) (w 0x4f209bc82d0af6 0x2604053419f889a 0x36409b8617033e 0x31c26984cf034a)) (q (w 0x30601e83270182 0x62063cbeb0031 0x335434f40d9975e 0x162c04a842111f6) (w 0x20040b88a471482 0xcd409f8061051a 0x5f4027824f0762 0x2562be8dd30afe))) (q (q (w 0xc42b4839d0781 0x381c06881bb1526 0xc1c6694137989a 0x291c52088fb02ba) (w 0x5760b88dd3009e 0x67e34f80830ea9 0x5f4027815d140a 0x4ec37d415d808a)) (q (w 0xf0408c815d0e12 0x214c14688010062 0xe3c17580a1026e 0x170c30a8a51008a) (w 0x381c10181f70c5e 0x8641a7838b189a 0x170c0fb809504a2 0x1854528862f1c0e)))) (q (q (q (w 0x15e41c7838b05d6 0x31342b9857f069e 0x256022857d118e 0x268208cc5a71235) (w 0xcd408c8a930ac6 0x15e42bf80950426 0x29dc7034095869e 0xd3c04a827104d6)) (q (w 0x26e04d8a92812b 0x381c48d82491361 0x15cc461411984e2 0xe2c28987210436) (w 0x2541a780450232 0x46410985848233 0x161204ac045012a 0x259208cc0450c3a))) (q (q (w 0x1141c6838f0846 0x33a209bc1c5069e 0x11454982391cae 0x4dc0d281c1069e) (w 0x20a208cc119012a 0x22b45e441378346 0x11409b81190b1e 0x349429e8ad68233)) (q (w 0x246c2e68a93012a 0xd3c53980451622 0x12fa09bc1191616 0xccc006821f0a7a) (w 0x2c4409b8b9f13ba 0x29cc48d8a931616 0x46404a834f008a 0x2c4c29d89b0826f)))))) (q (q (q (q (q (w 0x576022891b1526 0x23520dcc045117d 0x20434a86af0fda 0x18c38041e192da) (w 0x18e35a86f50e12 0x18c11f804503c2 0x5f40f48bf302e2 0x2541a7804f0372)) (q (w 0x1af2031c045026e 0x5f4027899719a6 0x6e6022809517e6 0x5e4040814905a5) (w 0x15b46924149839e 0x1b2417b88fb051a 0xd3c0dc81490f6e 0x18c09b87fd0232))) (q (q (w 0x2545f981e902fa 0x23820a4c04502e2 0x52437a8701080e 0x2540f48bf302e2) (w 0x18c02281370ffa 0xe341fd89648293 0xd3c02280630292 0x2592031c137012a)) (q (w 0x18c0d2838d18c2 0x18e09b834f008a 0x52636680ed0ebd 0x349420182b90c5d) (w 0x7862b780628373 0x18bc0dc85c90135 0x78409b8119069e 0x18e0318575012a)))) (q (q (q (w 0x18c34d834f13d5 0xccc05c40638232 0x15b42c38e071a4a 0x204204dc34f0506) (w 0x68c67b411982fa 0x126c15d8b10826f 0x1141a78063148a 0x7f45c68e0683c3)) (q (w 0xe341c78721053e 0x44c022834f1696 0x260c1e841e38416 0x44a0f4c1e30936) (w 0x33cc3db41f998d2 0x1ee20fec7971cf6 0x7f4325886d1d1e 0x135420c843901e2))) (q (q (w 0xf442c1856f0ae2 0x7f60898045009e 0x15bc07688e1179d 0x18dc54f8a8316ea) (w 0x12bc08980450c76 0x87e46c83348407 0x18ec31b875f0292 0x8fe1758113008a)) (q (w 0x1d9436980ed043d 0x2b2c1a5823f0c9a 0x7f425783210406 0x7e431d863705d6) (w 0x44c02281e9009e 0x1c2a101c20b03c6 0x1ac4076818b1d06 0x11432687650da6))))) (q (q (q (q (w 0x11421b421f8226 0x1b34355818b0226 0x7741408155043e 0x44c022804f1596) (w 0x281c566421f895e 0x2a0c2b78bcf10ee 0x12bc10f84c9198e 0x7a402781f9090e)) (q (w 0x1b1410581e3008a 0x80c1c6834d0722 0xa0c16e41e98226 0xe4436281e907a2) (w 0x82c08981f90406 0xfd43cc41e383c6 0x2dd43918bce83d3 0x7e608980450636))) (q (q (w 0x2b2a0f1c1e309a5 0x193435542038696 0x19343af421f8d62 0x8fe08980450eca) (w 0x203a0f0c1e10225 0x19343668705094e 0x2bc369424f8c76 0x8fc31d824f0e16)) (q (w 0x19343d7424f843e 0x18ec54542578f56 0x1c2c326870484c3 0xa7e07480c084cf) (w 0x78412742b182e2 0x82c0d281a302fa 0x1d8a0f0c1e30226 0x44c022875f0ca2)))) (q (q (q (w 0x93c1588260849f 0x6940f081270c86 0x5f408980450346 0x192c36841e183c6) (w 0xbde08981a30da6 0x982183c1a30181 0x2b6a130c1e302fa 0x5f4089863b09fa)) (q (w 0x69402580f08623 0x82c08982610622 0x3232130c1e103c6 0x162204dcbc90136) (w 0x2b3c4b385930aba 0xca410287210623 0x313c04d8387183e 0x1d941a7806315b6))) (q (q (w 0x68c02587630c96 0xc1a04dc113008a 0x98407b804f01d2 0x82c0f181e10136) (w 0x98608980450476 0xca41028c4f0621 0x1141c38c1f0e42 0x18c1a7804b0346)) (q (w 0xa0c09442058226 0x2d2c1028bc9191a 0x784089804b0342 0x4a6130820b03c6) (w 0x18ba0f0c2531575 0x44c141827d1b7a 0x15bc13b8bce83c7 0x1141598205998e)))))))) (q (q (q (q (q (w 0x9f414182530252 0x192c3b142618226 0xddc074827d8eca 0x12c17b81a101e2) (w 0xc1e089804502fa 0xa1c0f18261071a 0x1f6410f41e38226 0xc4632686d284c3)) (q (w 0x99c18dc63b0fb1 0xe34139827b043e 0x78c09482530226 0x6941308266864f) (w 0x4a4089863b064e 0x1a6a130c1e304a6 0x1141c68965171a 0xddc09343278226))) (q (q (w 0x5f40d181a50562 0x114321824f064e 0x277440543278226 0xc9c11c8cc10936) (w 0x114031862f0572 0x78e13081e30226 0x44c02284ad0681 0x97c11542618566)) (q (w 0x93c093822b8636 0x4a431b82390c86 0x44c0d281a305d6 0x9fe13f8a5684bf) (w 0x18ec31b88fb1559 0x18ec3ab8a548637 0x1bd40d2869f02fa 0xc6c3aa8113008a)))) (q (q (q (w 0x15bc2b88bef04fe 0x9842ca825f0066 0xe2c17581a3034a 0x8ec0898045071e) (w 0x97e0f1828d0252 0x68417b88fb04f9 0x98608980450c6e 0x8fc133822b043d)) (q (w 0x68c0d282610096 0xbac115c1130c6e 0x44c0f1838f0716 0x78e094828d04be) (w 0x135212fc63b0489 0x19343d9426198de 0x8c1e1427f8f72 0x146c25585090412))) (q (q (w 0x9cc56585a5190e 0xd2c2bd83d10226 0x13c07b8e7f0392 0xa3408980450c6e) (w 0x8e133823f056a 0x44c24d8c870405 0x8e01183d1056a 0x44c01187f50405)) (q (w 0x39fa011c3d1056a 0xd2c13988d10562 0x8fc08980450c6e 0x8c13f81cf04ce) (w 0xd3c0f1828d047e 0x44a011c1e30226 0x25b2101c1e3069e 0x1140408181178a))))) (q (q (q (q (w 0x12bc13382098226 0xf44089852f0936 0xa041a681dd043e 0xe1411782031596) (w 0x78c15a81130046 0xb72101c04b0047 0x78c15a81130696 0x1554078431b8406)) (q (w 0x5f40d282f70136 0x9f204dc23b0226 0x294a13ec113008a 0x26c1c882eb0562) (w 0x252c13e80450c6e 0xa3419681a10226 0x80c011831b03c6 0x8bc14182048137))) (q (q (w 0x44c022809b04a6 0x8c0f182b50252 0x8e0f18113069e 0xdda04dc25304ed) (w 0x44c0228c0f0562 0x37545e38a830316 0x11419183211726 0xe441a4834b069a)) (q (w 0x7a20d0c113060e 0x3c40e7857100ee 0x4a431d81a104fa 0x1ee432587b680ef) (w 0x1dc025856f01e3 0x6864c181fc80ef 0x2b340fc84d7009d 0xcc2b8856f0722)))) (q (q (w 0x69402282dd1522 0x257a019c4390226 0x149a0f1c113034a 0x164c1ec856f151e) (w 0xcc11b81410b6e 0x78c21c8113034a 0x13240d0403380ee 0xcc03b8113034a)) (w 0x67 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,128654806835287),(5,98967590600839),(7,98967590600843),(8,9187442419094917488769),(9,639039),(10,15704932475),(11,12214837311),(12,1982578),(13,21269676336946751134841360652836265998),(14,515040184581728114637553205393),(15,136901480046743),(16,131953677688944),(17,128654873993263),(19,133602944868487),(20,118761685377159),(25,76171219020311394476105775),(26,100617327837352),(27,139102785298586),(29,1139544312092754127),(30,118210386133016),(32,4538444041465041969177),(33,9187568535829147361433),(34,1581239),(35,16242262139),(36,11677450286),(37,16712081537),(39,14362787926),(41,90068884550283068271067174),(42,130305953980587),(43,20438908871767922594345081297543888927),(44,968375087236817043),(46,516126),(47,1135043461243691128),(49,16980295873),(51,14497095837),(54,1974335),(55,16309428405),(56,126458199466014),(57,139103993274583),(60,16912924735),(63,58033752292051645492305942),(67,139104932765884),(72,139104664567968),(74,139102583791791),(75,133606367994062),(76,614073271218727776875710906400),(77,797193762584780842),(78,138554236698702),(79,864791192133902366),(80,117659959230615),(81,139102248345788),(82,136901547188390),(83,8966158070098450612428),(84,9298239982621621100591),(87,18740379557561637011660817),(88,16980041901),(89,4300385880692834866341770484220049),(91,1094478075826200710),(92,139104060088490),(93,9150454355355525030040),(94,34456821063449881121734662),(96,14429650968),(97,76473745542064784752468046),(98,12953469085),(99,1139547610694828146),(104,133605830647955),(105,75264598429080214484648136),(106,136128234229114510654125435729395507666950),(107,8855365002462174257199),(108,124259243802738),(109,544983388365463574),(111,1679499),(112,9187446939189165613191),(114,972895730905047175),(115,623991300118711864744724520991),(119,117570471175457090184601610),(120,1135043460975304806),(121,14429716633),(122,9150666003644001427535),(127,13959897239),(129,968374535333167168),(133,391843406298734606),(134,139102315454652),(137,1572993),(138,1135039055748030576),(139,6641602578033477296143),(140,1261601),(141,133603280740522),(142,133603012305031),(143,1998911),(144,74962256289207965280682014),(145,1090000316467355818),(147,1117024658647949328),(148,8657428523),(149,76473745650156673434919064),(151,534855079685923435325660848145),(152,136901479964807),(153,136902150979729),(154,7969808679346279465096),(155,16174817433),(156,16980000925),(157,69521130654043428419657758),(158,8486475169637500330190),(161,1094507216038985943),(162,105561304514607),(163,72540862050863253211496462),(164,8855256894083166822423),(165,105563586428961),(169,576527830633398327),(170,76171514195253563682201678),(171,828762948294205575),(172,12886179873),(173,128106997809320),(174,139104463184065),(175,139103456174248),(176,133605160050823),(177,133055470837883),(178,1134975281120272399),(179,1135040161367302267),(181,85772108693537),(182,15772303499),(184,117659959230487),(185,9298212935736029659259),(186,279240771163602966),(187,279240771163602958),(188,279240771163570190),(189,247715023680618510),(199,12214730815),(201,10537345169),(202,133606569337037),(204,13892042798),(207,7600878292668978028559),(212,80273610948643),(215,1053957225595887754),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,626472622208523650349258883244),(221,92918531571846),(222,95117554827398),(223,99515601338502),(227,136355885244595),(232,10846928735012546469894),(233,16308953166),(235,9335174031210549403875),(236,1310877),(238,1135039057962737692),(240,797208055699030030),(242,574474002033400409435051335854),(243,1035927981531660455),(245,41874576557865098696580131602163679366),(246,1121523315305283751),(247,6641625096038930120737),(248,1121496924475826326),(250,133605831139475),(253,2914833287466285522969),(255,129206240821402),(259,824242854582894622),(260,64683139740571261085130769),(263,1040432681274671254),(264,9150512907648506642489),(266,14430150810),(271,1135039057157431312),(272,133605092352135),(274,16711393425),(275,1116998272918429726),(277,76168267068308514094309418),(280,1035946124077547667),(281,1135043461982658740),(282,2064447),(284,139104933011644),(287,138554572283958),(291,133606837510222),(293,139104933011629),(294,9150666023438097121409),(295,136355549028406),(299,138554572284005),(303,580990193272930318),(304,14228390033),(305,1080969473349263390),(307,138554572283934),(311,508942496047685664),(313,1135039059909247105),(314,1121529913381675177),(315,463901001410535466),(318,138555109154870),(319,1135039062928793702),(322,1116976276444995614),(324,391848903789723673),(327,1035928531287326867),(328,70376932425790),(329,1378131176279400466),(330,133602944958614),(332,16173744174),(335,968357486459609111),(338,14362992823),(339,1080977167783157775),(340,1089971177462849682),(344,819738698756382743),(347,1116998272919207993),(349,139104933011672),(350,1139547611231617193),(353,15705194635),(354,105561304514624),(356,968389930576674995),(359,440743832623868508477413654559),(364,136904768413849),(365,1135039061318180942),(367,4612194960922563051549),(370,16174522521),(378,69520835506119555154632786),(380,680079280008585230),(381,508942495175229478),(382,8966176092193541439688),(383,106115221545105),(384,4464621008333423632416),(386,98967590600871),(387,9298244469180161073199),(388,1089999768120721472),(390,64684246648816068347559967),(391,136902151151776),(392,1134990677639045144),(396,133606435127511),(399,4464643552723061112888),(402,1116976274834137118),(418,139100838863018),(419,131950053294161),(429,26297051454946046162239519),(437,453131393819343972443988688910),(438,549505682912059454),(439,118211057238130),(440,2914833287466285522966),(443,211686776753012753),(445,74961333740315296645193758),(447,15704957051),(448,8966153548904489402518),(449,133606367830161),(461,118209782186017),(468,1654941),(471,139100905734177),(474,64986847178257875573334160),(475,139100503212171),(477,8855486620552029077654),(483,9150454358654194024600),(486,1049465170840576134),(487,510086307623423279368828608538),(488,138555110064257),(489,15704899731),(495,517962341498273814),(496,124806650757288),(498,463919145969901590),(500,14429692049),(510,1103494069630509201),(511,14362001441),(512,1035933479626268736),(513,626472622208523650349258932396),(516,43985767317518),(517,508950193299922958),(518,3800421135787424604191),(519,136905573720217),(521,4169256924873861881881),(525,16309215434),(530,69520835334965726346870798),(532,1080994218402054316),(533,117657945956491),(537,549505682576826430),(543,2332724718724998253256490438705158),(544,914274159763382286),(545,1522279351851835410),(554,8522904704549994856480),(561,623994321104969183787210891296),(562,864791193677381665),(563,9298276039463032774791),(564,1769505),(565,531473140380483654),(566,531473140380483606),(567,105563586494497),(569,531472590289027094),(570,9298086840439994327101),(572,139103925969053),(575,7600923345158597246998),(580,9335174031209408135340),(581,72542670417323005469589665),(583,133603616268458),(586,136903762043084),(587,119311441690777),(594,2596396037224945202379067945639953),(596,136903761952921),(604,549504033309073455),(608,1116976278525190177),(609,118209849516179),(610,292768064666468384),(611,391843957598109727),(614,136903090692231),(624,15705358563),(625,16980222125),(626,16242262243),(627,136903225057464),(629,15704973435),(631,2914864812663609966614),(632,1035941176207663182),(633,7600761162795520892959),(634,3837386685927263756335),(636,15705383139),(637,13893034107),(640,355825057190502431),(646,74959156763271189135605788),(647,76473745650164369345388712),(648,133605092434055),(650,134705946468527),(651,11409768509),(654,824258249557745814),(655,16308953235),(660,76171477315281166639186055),(665,4464643538427195088921),(667,139104933011691),(672,1121529912307687559),(674,1089986572437373051),(675,1135035761172635702),(676,7600761203478323535903),(677,1035941169831927838),(678,440743832623805448186019176462),(681,783660423244464142),(685,1237139),(690,14497194187),(691,127001982623774),(693,118761685704851),(710,8744679993739030749206),(724,4464621008332886638617),(732,16711868576),(733,927847086018904097),(735,1121515614361501830),(747,9298262528113656627335),(759,119311038652561),(762,1572927),(779,1080981022584717456),(784,1139547059328090291),(790,139104529948853),(796,972895730502393991),(799,1117024662808698958),(801,136355549028382),(802,576529479699882046),(804,1117024664419311718),(807,14496800913),(811,119311039062169),(812,9298280542513306992820),(813,14315123789751604543522),(814,3210012709596625584153),(818,64877025058838),(819,11031603344631304355874),(820,76171477315257522508087430),(821,3219763),(822,6419822756108494430234),(824,725113626947698710),(826,80273610948675),(828,4464404830053214715921),(829,80273610948709),(831,80273610948638),(832,1035908187906162790),(835,1040449725516931207),(838,1080944184179867760),(860,684627416971264024),(880,2398355969803246813198),(902,11946811531),(905,12215124031),(907,1121502421430042769),(910,927821796849270862),(912,1089974476333301930),(915,98968060395688),(916,1053955024693346458),(928,1080969466973904926),(929,133602945130635),(934,131951798304880),(977,118210990121095),(999,9298023790048297885727),(1000,864786795631353905),(1001,64878166204483),(1002,119311240405195),(1003,1080943078694838302),(1006,4353895526037841174575),(1009,133606434857099),(1011,292751570045681678),(1015,1121529914053157077),(1019,1139542659805020272),(1020,136354878636151),(1022,136353804632183),(1023,136354878374007),(1024,133602676392070),(1025,100067303014454),(1027,118211527385238),(1028,544997684231585830),(1029,7969961829223347151000),(1030,1040450275608043655),(1031,2287643980713756401678),(1034,1139547611231568050),(1037,136353804115998),(1038,963850593868234838),(1039,129206979240051),(1040,1134987379708313724),(1041,864771402066083904),(1043,13892845721),(1045,13893214362),(1046,14228791503),(1047,1094501717473943687),(1052,1117005969500332110),(1053,117659958960158),(1054,819735405792378934),(1057,1121530462063755417),(1060,119309226680439),(1061,136351656632350),(1065,139101174382746),(1066,516151),(1068,824241204979908742),(1069,1117025761380720704),(1070,1089988770453708864),(1072,1139547611231699122),(1074,698092029250625550),(1075,8855405529915917942896),(1077,15771090990),(1079,9150548930944343949374),(1080,96218744242310),(1084,100617327558790),(1085,1135039057694302232),(1086,136904768676024),(1088,1035883993750577169),(1089,529900599445647248913774854158),(1095,9298212941231439749181),(1097,8855473083357954695207),(1098,247715023881977881),(1099,13959930009),(1100,2914864812663677116442),(1102,216198623187427342),(1103,133056343752823),(1109,4611978786491785805853),(1110,1116994424628682904),(1113,16711688345),(1115,8929070908473007734847),(1116,118211661627592),(1120,12416622746),(1121,626472622208523650349258973356),(1123,1859759),(1127,9150639008432972570679),(1129,133056813514957),(1130,4464503913093844484121),(1138,1695883),(1141,136904768463029),(1143,544971292731113504),(1146,4169243409676597600270),(1147,14430060691),(1148,1117027414004408500),(1150,133603280740491),(1151,1720467),(1152,16980476085),(1154,16980025523),(1156,968375087236792473),(1157,869298094189404320),(1159,16175005903),(1162,1053940181017772170),(1164,136355683680375),(1165,16980541633),(1166,64986515114354248252702858),(1167,8486466157489234174016),(1168,1080969473349263407),(1171,9187577528181639495814),(1175,119311441715403),(1176,118211661652119),(1177,68727597850686),(1178,576527828351696951),(1179,9298280542513307254996),(1180,972895730905194646),(1184,14564384972),(1185,118211594215559),(1186,563014832191529022),(1188,968389382498336903),(1189,106114684625049),(1190,576523981403381822),(1191,16711885004),(1192,12013748371),(1195,8486326530506415587462),(1197,292759816382890001),(1199,106115020226720),(1200,2914864804417272725521),(1201,1135043461982617789),(1202,74960522106096258303393944),(1204,133602945056918),(1205,1117010369090683032),(1206,211686776753012750),(1208,576529479699947582),(1210,133602945089690),(1211,106114483306650),(1213,1646752),(1214,1139547061408858329),(1215,128657021845651),(1216,136905506873549),(1218,139104933011692),(1221,133605160050838),(1222,15772262554),(1224,553978492321464352),(1226,118211594494102),(1227,6715398548333900587023),(1228,133605831098551),(1229,13758898321),(1232,128656954998988),(1233,133605831123122),(1236,9298276038914215903294),(1237,563012083009732682),(1238,106115221397657),(1239,14564294809),(1243,4353895502396998934550),(1244,117655663566870),(1246,115462614130842),(1247,1135041812513849533),(1253,1080949682677350433),(1258,544997684231815238),(1259,13893116057),(1261,1135040157205880856),(1262,1089987120515678387),(1265,118761685926023),(1266,139100369076378),(1271,9187577558973267239112),(1272,16711868624),(1273,8486331036855090659496),(1274,9298240005710962737182),(1277,15906521293),(1278,614427),(1280,15906570445),(1282,391843957598208031),(1284,136903761977547),(1288,1654867),(1292,1035913683047555097),(1293,15772303565),(1294,1080992019110232231),(1296,1040450275608289415),(1298,9298276039463033012434),(1301,544999334170386520),(1306,1040450275608510671),(1311,1761427),(1314,139104932561077),(1319,1121523865061089449),(1322,2914864804417272758289),(1325,4353895520541424082966),(1326,139104060072091),(1331,9335174029561080512725),(1333,12215099455),(1334,1139544862251368652),(1335,1139543761196081361),(1336,869296444452053046),(1341,13758603409),(1343,12507189738243388162054),(1346,3210012709046534217745),(1351,1121502421899804825),(1353,16980476097),(1354,3210012722241076453390),(1360,16712081568),(1363,1121502422705234089),(1368,98967590625448),(1369,1135043453794582643),(1370,698105774689484831),(1371,1139547610761756872),(1375,9150233644879191466009),(1376,1139547061408899277),(1378,9335174029561348849864),(1381,9298239976027773534337),(1382,927840490828922958),(1383,1139544311555875029),(1384,972895730301067417),(1386,1925259),(1387,133055269994698),(1389,139101174317210),(1392,1089975025887764626),(1393,1089971176791556242),(1403,8633923001094430376107),(1404,8486430115490425069607),(1406,9187564044322335940742),(1407,118761484189841),(1409,616564265785070719723181252782),(1410,16980467885),(1411,73148646126795141430788234),(1412,8929278091650200617164),(1413,16980582581),(1419,139104463184077),(1425,216198623187427345),(1426,1139547611231748280),(1427,9150548930945954291766),(1431,133603280740506),(1434,8966153548904489402536),(1437,9150688575523980214422),(1439,2914864803867114258449),(1440,133055269953741),(1441,1121530462131069129),(1442,9335169527061300281544),(1443,9335169523761154588851),(1445,139101174382762),(1447,14497095825),(1448,1121529913046376658),(1450,133602072543379),(1452,139104530219221),(1455,15502655534),(1457,136905439781066),(1463,129204563075226),(1465,12148097178),(1467,12953403549),(1468,133605831155925),(1473,13892845713),(1475,133603280502931),(1478,16979992749),(1479,8966135533403448066102),(1480,136905506963637),(1483,127005807689782),(1491,98416425255046),(1496,133605831139509),(1498,4169256924873861890073),(1503,8929093426470473384082),(1505,963853886832238615),(1506,963870386016215063),(1507,810742502202146832),(1508,132504104665261),(1509,128107534688406),(1510,508942495175229454),(1511,1035926881885814886),(1515,118761484574880),(1519,16711803040),(1523,1139547611231699127),(1526,79170139185167),(1527,113259361722383),(1529,12215238719),(1532,968374537145409671),(1533,1703969),(1535,134156727894231),(1537,927847080649941007),(1538,864790096045736000),(1542,7121253958802984001682),(1543,98967590600734),(1546,9150620988537844391975),(1547,14094532783),(1549,16309215386),(1554,133605092892873),(1555,824256600088977543),(1562,4722659247634904252433),(1567,923341288442667156),(1575,1974499),(1578,1139547611231781052),(1583,6494042137350181625991),(1591,14228791441),(1592,299617156619161784526542594073),(1595,869298094524981419),(1596,7969961829223346929810),(1597,1121515066820567210),(1600,7114375198),(1603,1121523315305357481),(1604,1139547611097038878),(1605,16979935389),(1606,139101174431920),(1611,16175005908),(1612,355810761995763743),(1615,1139544862318485692),(1618,544983389170819097),(1619,1720477),(1623,1035911484024561697),(1624,869298093920878737),(1626,1139516820946280621),(1632,136902151209113),(1638,927841582420713487),(1639,1139545409590984885),(1641,3210012709596625575950),(1643,508942495779250208),(1650,9298276039463032750258),(1657,463918595744325646),(1659,16174547097),(1662,106113676853264),(1665,9298276032309361516649),(1668,139103992930461),(1676,819740354534367366),(1680,15772278931),(1682,1053945678844510380),(1685,136905573728409),(1686,9298276039463032791223),(1688,76171477315285562605101225),(1691,13691519129),(1692,463901001410535438),(1696,792729753094307879),(1697,1310747),(1698,1139547061408235673),(1699,4169256928722756698144),(1700,14497251535),(1701,13892821145),(1703,1253521),(1705,139104932602037),(1708,139104530112700),(1712,1089998668676251814),(1713,623997044361407791257462661287),(1719,103916131229862),(1721,13960315033),(1727,74960116007446329566691358),(1729,475423986523432632772171399199),(1731,100616723824797),(1735,76169041809058652980764698),(1736,806192165813674015),(1738,1134992876326101017),(1742,126456051982423),(1748,828762946549137542),(1752,62264992764290038153609247),(1757,113260100632654),(1760,1117025762320244814),(1765,129204831051806),(1766,1121529912375025817),(1767,1135039063197180016),(1768,9150512902143969075257),(1769,126458199982199),(1771,4722659249833994739744),(1772,136354877857822),(1773,1080962878159519856),(1775,126456051982451),(1776,8892199937224146821292),(1784,138554169581598),(1785,1080963428250927248),(1787,129208052138062),(1788,106114483224721),(1794,26297051441430848226975769),(1795,1139516820677820584),(1798,9150548929847785488503),(1812,136355684073591),(1824,1080990362393010288),(1827,1040450275608486038),(1847,1135024762096869462),(1848,4169428079254035374094),(1850,1080990368768385136),(1851,1080992568866095151),(1857,355810211233259542),(1864,4169428079254035619857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573632 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c1c781a5060d 0x4a412f40338066 0xa1c1838aa080ef 0x3c20a0c1130066) (w 0x33cc02740f184ee 0x78e2d980188343 0x9f4094825301e1 0xce2b781410066)) (q (w 0x782078c34f1a49 0x68c19441418252 0x44c022838f0716 0x8ec2af8d2483c3) (w 0xca0f4c0330046 0xcc1a781e90c62 0x70469240338226 0x620f4c23b0046))) (q (q (w 0xf240f24097812e 0x28042c08b09158a 0x17fc27284cf1a92 0x78411c80870c02) (w 0xe2c3178631057e 0xcc0f481e58226 0x2bdc5a541e98476 0x7a60a081e883f3)) (q (w 0x774100887d0411 0x674145821f04ce 0x8ec139838d034a 0xcc08983d11982) (w 0x1f0432687ba83fb 0x186430d80d48407 0x1dc165814681ab 0xbac0be81a50456)))) (q (q (q (w 0x8fc0a0838b071e 0xcc094811303d2 0xe940a4888280ef 0x62c24d8509009e) (w 0x376c0ee8c870a36 0x136c1a58349069a 0x11431d86350a62 0x80c1e881290226)) (q (w 0x8fc0e7827f0392 0xcc1a386cd043e 0x253c09f87288283 0x376c0ee8c8701aa) (w 0x44c1a58349069a 0x95c1e880230476 0x9fc0e681cb0356 0x1e0c10f823f039e))) (q (q (w 0x50401987c70d9a 0x73c13f857b00ee 0x18ec47a8033047e 0x356019821f0252) (w 0x3540a0c1a50265 0x35601983d10226 0x1140a480ed0621 0x912076c23f0226)) (q (w 0x22cc094863b01aa 0x356019811307a2 0x4a643084f91649 0x44c03b834f01a9) (w 0x7140e081e080ef 0x44c1a78d2503f2 0xcc1e8823b0046 0xe34245838a81ab))))) (q (q (q (q (w 0x51e089824d057e 0x126c3188b410ad1 0x8045f781290c16 0xe341c581a503fa) (w 0xc8403b80330046 0x2fba011c0d50226 0x1dc1c2828117be 0x99a094c0d50226)) (q (w 0xd3c0a4c21f0102 0x8c0948391034a 0x1dc01981130642 0x45c5e3402381aa) (w 0x44c0d281491aa6 0x8c06a80770066 0x23c5ef8acc822f 0x1dc0898d53181e))) (q (q (w 0x4a608b802301aa 0xb6c30484ab02b5 0xe3404782c111d6 0x4a413982671596) (w 0x35403b80330226 0x72011c1170046 0xb6c1c78a8f085a 0x52404781a504f6)) (q (w 0x760e0811304ce 0xd840e0823b03c9 0x354011801d0226 0x745c6803300ee) (w 0x35403b80330046 0xd841ae824c803b 0x1f545b140238226 0x5045ef84d30c2e)))) (q (q (q (w 0xce089853709aa 0x134c0aa848714b5 0x16e402780ed0c6e 0x1142ba803304fe) (w 0xce025801d0226 0x1a5435a817106ed 0x6940be80450182 0x99a03bc0330226)) (q (w 0x35631d8149101e 0x44c031849b0255 0x354076c0330096 0x5f40d2804b00ee) (w 0x8fa019c1130066 0xce025803301da 0xf4203bc2b30715 0x35600e80330ada))) (q (q (w 0x72076c6510d99 0x51c31741178ada 0xf4401181c50476 0x190a094c033022e) (w 0x9ec0e781271646 0x15d41c5864904a6 0xca41278023049a 0x44c02280330252)) (q (w 0x8e00e856d003a 0xcc011811707a1 0x3b607686d08047 0x2592057c0af0c85) (w 0x70c0898045069e 0x8e06a80330046 0x5f40d280af024d 0x44c31d824f0046)))))) (q (q (q (q (q (w 0xcc2b680ed0066 0x12740d04023803a 0x2140d1804509a6 0x275c31f80f5024e) (w 0x19240118d4f0226 0x742b6801d0aea 0x7608980231166 0x100a011c8150031)) (q (w 0x15e42b98569032a 0x254549891b057e 0x1141c781a3115a 0x18ec00e80490716) (w 0x9241a240338226 0x9ac13c8271049a 0x18ec00e80490066 0xa7c5e140338226))) (q (q (w 0x25611c8032810b 0x2be31d801d0331 0x41c014802b04a1 0x2c2460b8807089e) (w 0x158c11684cf0746 0x18bc04386310c02 0x3304022826b012a 0x7402480af0066)) (q (w 0x2a9c70381130c76 0x7402480331aa6 0x381a014c1130c76 0x2a9c6a98029196a) (w 0x18ec00e80490066 0x7402485790226 0x7414c40298c76 0x745af402b8c76)))) (q (q (q (w 0xd3c01440338c76 0x15cc1e840298226 0x18ec00e80490052 0x12c0148266810f) (w 0xd2c139404b810e 0xac0898391071e 0x2cfc16d40958052 0x18ec00e80490afe)) (q (w 0x12c0d1808510f6 0x2540d2821f047e 0x12e014802b0226 0x149413588eb1595) (w 0x9c404380290956 0x7402481130096 0xce01580330c76 0x126c01980110719))) (q (q (w 0x9ac1398087008a 0x7402481130096 0xce014802b0c76 0x2b2c1398c7b010d) (w 0x9c4019802904d6 0x7402481130096 0x26fa015c02b0c76 0x15fc30486171836)) (q (w 0x134c198801113e2 0x9cc17f8087008a 0x74024802b0452 0x4601481130c76) (w 0x1240088c770055 0x46089863b003a 0x124008821304e5 0xac014863b003a))))) (q (q (q (q (w 0x18ec00e80490ae6 0x7643780118066 0xcaa014c0110521 0x2004023402b8202) (w 0xce0068009002a 0x62025c19d03b1 0x13cc3b4408596aa 0x1b2c30886d2810f)) (q (w 0x1e643088790812b 0x35630887b0815f 0x3b635381890edd 0x3d634c81870d29) (w 0x3d40c881890d69 0x41e22284b681eb 0x25c2089c42d082d 0x440a941178022))) (q (q (w 0x4a62268018824f 0x62095c29b0031 0x16ac00c41418b5a 0x5262d78018828f) (w 0x620a9c5b10031 0x16542ea415589be 0x646400801882b7 0xdf20cac59509c9)) (q (w 0x165415441998022 0x72e2e180188343 0x620e6c4490031 0x114400c41dd88a6) (w 0x7962d3801883c3 0x620f4c2a30031 0x441bc41f98b8a 0x8062ca885c83fb)))) (q (q (q (w 0x23e2101c59510b5 0x165449b42058b2a 0x87e4cc80188413 0x62114ca250031) (w 0x25a400c422b930a 0x8de0088934845b 0x6211fc9810031 0x2b3c00c42498fde)) (q (w 0x93e4d18018849b 0x2c5a12bc59515ad 0x2cd400c425f8b2a 0x9ae2ca8b4484cf) (w 0x62138c59512f9 0x2d6400c427396f2 0x9e65d8801884ef 0x6213dcbe70031))) (q (q (w 0x16545df427d9722 0xa0e5c7801884ff 0x62143cb870031 0x34b400c428b90c2) (w 0xa6667280188523 0x6214dc0111299 0x2ffc00c416182c2 0xa8e2ca88b6853f)) (q (w 0x6208ec11d0031 0x34c400c411b8236 0xace62a80188553 0x100a15ac5950bad) (w 0x309400c42c18b2a 0xb6e60d80188597 0x6216ec5951a89 0x16546b142398472))))))) (q (q (q (q (q (q (w 0xbfe0088d7e85ef 0x375a183c0111869 0x165444f43118022 0xc862ca89a88637) (w 0x2cea191c5951c51 0x16546e043278b2a 0xbf617e80188653 0x234a184c5950611)) (q (w 0x119c00c432b8b2a 0xd0e33480188683 0x29ba1a2c7430031 0x34400c43478b2a) (w 0xd2e2ca891881a3 0x2621aec82f0031 0x106c00c40998022 0xd9647e801886c3))) (q (q (w 0x621b4c59515c1 0x165456040a7814e 0x6e008801a86ef 0x35820b3c59502cd) (w 0x25d400c43798b2a 0xe162ca8b0686fb 0xdaa1c3c5950e41 0xe0c00c436b8022)) (q (w 0xe2659780188707 0x1912037c06f0031 0x1654021438f8022 0x74e0e980188087) (w 0x62123c2470031 0xec00c427584ea 0xec62ca86588077 0x620ebc1d70031)))) (q (q (q (w 0x2dc00c4295852a 0x48e2ca8122816f 0x2b8a1dec5951681 0x165404843c18b2a) (w 0x11e2ca80468123 0x276a1e1c5410031 0x147c00c43c98b2a 0xf56008846287a3)) (q (w 0x62013c0270031 0x92c00c43d996a2 0xfd624480188497 0x6218cc3190031) (w 0xaf400c43fb8c5a 0x7d60fa8018857b 0x621c0c3810031 0x4425244039ab2))) (q (q (w 0x101e24780188023 0x62069c0d30031 0x16540b144158a22 0xaee15d801882c7) (w 0x6220dc7e30031 0x16544ee441f9316 0x108e29480188843 0x62213c5950a89)) (q (w 0x50c00c42218442 0x10be2ca88c28287 0x6e20aec59502b9 0x373400c41b98b2a) (w 0x10c63e885528033 0xa221ac5db0051 0x21c419c44378bc6 0x179c0144287850e))))) (q (q (q (q (w 0x112617881fc888f 0x18c4317855d199d 0x11460098028889b 0x1d92229c1c30a1d) (w 0x18c2fa44619266 0xd3c55382a288c7 0x2c2c5f982a38bea 0x118c03c4467846a)) (q (w 0x16d4515880280f3 0x1d8c5f9818f023e 0x200a08fc48708ce 0x81428a837f086e) (w 0x1d8c08f84611236 0x1d8c08f8932831f 0x118e2bc8046840b 0xd2c0c7875106da))) (q (q (w 0x63e24d811f0ec6 0x1d421b6c25f008d 0x62c0c6869f1336 0x1d7c1bb87648317) (w 0x63c02485a9040a 0x3040c5849b0ec6 0x1b6c08f8941093a 0xd3c1bb81b88317)) (q (w 0x1d44230826b09c6 0x250424c84930316 0x126c3b1811f031e 0x12dc22c82568317) (w 0x179408f8028831f 0x5c20dcc18b009e 0x58e0c581b902c6 0x12ec09f81750de9)))) (q (q (q (w 0x1d440c6846d087a 0x1af402785e500c6 0x121c138832b135e 0x58c0c5811f0db6) (w 0x8340448244831b 0x10fc2be81c90092 0xeb41d3846d06f2 0x17f41ef875b074a)) (q (w 0x1d54315875d07ca 0x28241f9832b103e 0x63c0b1818d129e 0x47c24387110eb2) (w 0x2260c5804f0bca 0x2240b1c1170ec9 0x47c0c5804f0bca 0x47e00b89328113))) (q (q (w 0x2cfc09f89bd0ea9 0x10f4112869f150a 0x2f1435e85e508da 0x126c4a784af009e) (w 0x121c00b811f0ec6 0x67a00bc6f50112 0x253c37a8179077a 0x1e424d8089044a)) (q (w 0x8945e2869f030a 0x1af404486f50936 0x2441b1862e823f 0x5d4144817d0ea2) (w 0x329421e84bb027e 0x1bd40278bc500f2 0x1d9408f87630d7a 0xda048c089002e)))))) (q (q (q (q (q (w 0x5c3b28091029a 0x65c16e40378112 0x5c3b28037095e 0x124c18c40178112) (w 0x4a41fb89a10746 0x1bd201bc3610596 0x353c35e86db02fe 0xd8c1fe862e8113)) (q (w 0x1bd40c3875114f6 0x5f46a786bd0112 0x26bc0968c3e8113 0xd8c35e84d3071a) (w 0x5f437a8465030a 0x1bd2048c0890d3e 0x1a7c04886db0302 0x353c34f40898112))) (q (q (w 0x1bd40bf81810d7a 0x47e0c980918db6 0x34da096c9ad0121 0x29c41af816f00ea) (w 0x1194048817d025a 0x2e5c3ad4075823e 0x21240278e71128a 0x5f43898469093a)) (q (w 0x1d7c0cf80890eca 0x47c34f86f505ca 0x2fea044c7550122 0x24403a80dd105a) (w 0x61c37a40758112 0x12c03a86bd0ea2 0x17bc32740758122 0x1bd2044c19b09aa)))) (q (q (q (w 0x13c653843d194a 0x3522048c6bd0ec6 0x329c1d48445125e 0xc1c39c40918122) (w 0x1bd403c8cd281bb 0xd8208fc04f00ea 0x5c08f894107ce 0x4a443284ba823f)) (q (w 0x2682096c01700ea 0x12cc652839d087a 0x47c04b812d009e 0x1bd400b87630d7a) (w 0x1bd208fc09114d6 0x22434f811f0106 0x58a041c0910eaa 0x1d5208fcddf14d6))) (q (q (w 0xf741f589970812 0xa402383a91a12 0x47c32784cf0832 0x377c00b8a6b0dea) (w 0x4b600b84ce823f 0x67c52a89fd0811 0x29ac37a80750d3e 0x4b420c864f0eaa)) (q (w 0x15ec08f412d802e 0x5c44b0411f825a 0x325c1248142825b 0x352c04841638936) (w 0x18c42ab89ae8123 0xd8c033847912ca 0xdc267416f833a 0xd640518896806f))))) (q (q (q (q (w 0x1bd403a812c8147 0x50c2be80dc8317 0xadc3aa818b00ea 0x47c53580910106) (w 0x6743a880890d3e 0x4b2041c1d9032e 0x1bd403a875502c6 0x65c044869f14d6)) (q (w 0x15c408f808303b2 0x1c443ac80108107 0x1a7c37a80750ea6 0x7640ce87510112) (w 0x262048c57f0e72 0x9a40cb8a6b00ea 0x1d7c0ec819d0ea2 0x266044869f0106))) (q (q (w 0x1d404c849b025d 0x1d5420e8a6b0dea 0x1a7c041875f0122 0x2443aa812d0112) (w 0x22434f81d9032e 0x20e53586f500ea 0x11a044c3e70751 0x42c02740918ada)) (q (w 0x27ec52e84ba8133 0x4a424d89410452 0x58406ec27301b2 0x4a425d81510506) (w 0x4b603a8174823f 0x38c096857d17e5 0xf9c27083bf090a 0x12ec09f8361023e)))) (q (q (q (w 0x5844a081290dea 0xf8c28183c4825b 0x5241e5845f0746 0x3240678485083e) (w 0x12ec034812d107a 0x1a608f812906c2 0x12ea064c0e306d5 0x101422840cf8842)) (q (w 0x15ec038811f89f6 0xa44f88dd8825b 0x15ec27d84050026 0xc920a1c12d105a) (w 0x98c6a382eb124e 0x1c14267842d01ea 0x4c0a1845b121e 0x40402286f7080a))) (q (q (w 0x334096847701ca 0x208c37086b8825b 0x4c089807d0126 0x11406680e3080a) (w 0x24e080847701ca 0x1244b6817d17ad 0x38c20280130afe 0x44e03e812d08ee)) (q (w 0x5e40be81690295 0x1014009806100b6 0x4b4049804501c6 0x16e089845d00fa) (w 0x16c41180f50fcd 0x11406680e300fa 0x24c080847701ca 0x2874052405b825a)))))))) (q (q (q (q (q (q (q (w 0xc0c35784e70c16 0x15ec175895b0d2a 0x101400980f50332 0x40423b812d01c6) (w 0x1afa030c0451242 0x15fc024806100fe 0x24c02d8571082e 0x11407184050026)) (q (w 0x219a02dc101025a 0x15fc2b8804919ae 0x4c41186b9030e 0x4b402280cd080a) (w 0xbac080847701ca 0x16a030c05b07da 0x3940308da907da 0x16e15280cd08ee))) (q (q (w 0x20740dd8e0d08e5 0x36a2030c1bf037a 0xe9421e8061062e 0x11ec016810911ca) (w 0x16e07180cd00b6 0x12f4269813f0ce1 0x101400984110cae 0x105c1f18d7280c3)) (q (w 0x284071806100ff 0x3340878025005a 0x11c0e6406180b6 0x1c1403f882d0866) (w 0x15dc20280130ae2 0x28403087090e02 0x3340878025005a 0x1822009c57b00b6)))) (q (q (q (w 0x20b4269845b024a 0x28400984af00fe 0x3340878025005a 0x37c4014401380b6) (w 0x16e0e784c6804b 0x1dda009c9310025 0x1bda030c6bf01b6 0x29fc221407f85fe)) (q (w 0xf942398457017e 0x5d4028808d0756 0x17408b408d82f2 0x55c052405d8e16) (w 0xa2049c1c50616 0xc543c340a1859a 0x12e439385db05ce 0xce419e8b7306ae))) (q (q (w 0x38c0508753052a 0x1f9c56d87670392 0x2861b98adb0ece 0x12ea05fc37310c9) (w 0x1d4c085877d0592 0x54023837f03d2 0x90c29580bf0142 0x2861b982410416)) (q (w 0xe5405089ab0f11 0x3dc33240a18732 0x4c72340bf8df2 0x140437c40cd946a) (w 0x3961ca839301b7 0x11aa05fc0bf0ef9 0xe4c3ee4109890e 0x43e3bf85eb0732))))) (q (q (q (q (w 0x44e1cc839313a9 0x3943bd41178f06 0x1dea096c57b024b 0x15ec08740db81b6) (w 0x43e39e80e50ef6 0x43a0a1c1250e79 0x15e408741498afe 0x107c09e80fe8297)) (q (w 0x5406e81291016 0x118c163814b09c2 0x52442a8029021e 0x2fe087857d017e) (w 0x3fe1cb83990b45 0x2fc2f5857d0efd 0xf8c09240bf821e 0x43e39e894106c2))) (q (q (w 0x15ac33a83190585 0x4a4343857d021e 0xdf2087c0bf0ea6 0x1d4c0a884bd00d6) (w 0x23c050406b817e 0x24540a686f902b2 0x9740e981e90143 0x2fc3a980450ece)) (q (w 0x1ac2ba87810e7a 0x325c487809680d7 0x1ae2ba806b0f06 0x25e1cb839308d5) (w 0x74c0f480df0141 0x1143b3825d0f02 0x28639e80bf0ea6 0x253c050856f0f05)))) (q (q (q (w 0x121c04b85df0f0e 0x43c3be857500d6 0x15cc08b406b8afa 0x26ac13d8788812f) (w 0x2fc3a98399072a 0x1e1c03584e10f02 0x15cc3c180970143 0x25e2bc806b0efe)) (q (w 0x36a087c1130efd 0xe4c39e83950aee 0x39412340db812e 0x25c39e80bf0ea6) (w 0x1e0c08780a0812f 0x1ae03580db012e 0x1aa04bc5050459 0x4b439e40a181fe))) (q (q (w 0x1e1c24d860481b7 0x142c2b8878313aa 0x13ec2ce85b50fa6 0x178c1cb83990726) (w 0x1d4c06d877f00d6 0x1e1a072c143017e 0x121c2f9850b0c0a 0x16742da846b0fa6)) (q (w 0x178c1cb83990726 0x1df406d877f00d6 0x13ec09240db81ca 0x1cf405f875301b6) (w 0x19bc335829281b7 0x13dc3e981f303a2 0xe4c050859d055e 0xe5c00180010732)))))) (q (q (q (q (q (w 0x176c06d823b017e 0x63c3877f00d6 0x4001c57d01b5 0x38c24d89b88003) (w 0x72428582e90c0a 0xa342da84f70fa6 0x1dfc2f180a10b3a 0xe5c1cc83930006)) (q (w 0x2fc3a9800100d6 0x603580db08c6 0xe04981311561 0x28c26a82e50875) (w 0x1ae4bd8d4f104e 0x317a050c1310015 0x5441e040a384da 0x60c231866c817f))) (q (q (w 0x4fc0a686ed0e16 0x1e6402287790c82 0x2aca06dc60f09f6 0x874181833d003e) (w 0x41408088210792 0x183c0228779008e 0x39617584c301b6 0x87410b81570365)) (q (w 0xc442b680a881ff 0x3fc02287790a2e 0xbac26180e505ce 0x36e06d80470c1e) (w 0x452072c44f0975 0x1de40238cd70ada 0x36e06d860f008a 0x1274653844515fd)))) (q (q (q (w 0x61c0c486d30d62 0x1de406d817d0736 0x183c385860f008a 0x36e023864110d6) (w 0xf02082c18703f5 0x278a087c0db147e 0x208425a83e71282 0x183c02383ef029e)) (q (w 0x36c05f410f821e 0x1de205fc10f11ee 0x183c320827f0dc2 0x4fc27741138792) (w 0x124385808f0226 0x120c3cc80e30af2 0xe8c1dc87a30aee 0x2fc41089e3088a))) (q (q (w 0x11c30780db0c82 0x1c2a05fc10f11ee 0x4fc0a686ed112a 0xf241e081138c1e) (w 0x36c3b280bf092e 0x2fe08788f70c1e 0x44c369849d099d 0x36c3b28123097a)) (q (w 0x2fc08780470c1e 0x73c2ba87b8817f 0x86c02480db0eca 0x2fc023860f0c82) (w 0x15dc0b2879881b7 0x12410580db048a 0x11c30786410436 0x12c3bc40bf817e))))) (q (q (q (q (w 0x19fa025c1871b2a 0x120c06183b9011e 0x18ac1938495156e 0x14e40ae8a3f0172) (w 0x19042bc80490a86 0x11c1f583e7017e 0x36e08383a28173 0xee401c894107b5)) (q (w 0x36c5f788071796 0x15e4024857704be 0x2fc05c8641008e 0x23c2bb871c81b7) (w 0x15e402480db0cfe 0x11c32080b911ee 0x2e9c0ff88f68173 0x15dc047871d1b76))) (q (q (w 0x23dc06581fe81b7 0x12406d867f029e 0x2e402386410af2 0x36e2a184bc8197) (w 0x133c083c44518dd 0x2fbc05f807308fa 0x15dc32085790092 0x11c05c80cb005a)) (q (w 0x1c22016c04715aa 0x61437b40b9886a 0x32e07a86bf0d42 0x2502025c04b0e15) (w 0x3d609483191436 0xb4414685750029 0xdd40a2410f8bc2 0x45e0228bf28227)))) (q (q (q (w 0x18bc21782bf0545 0x1b402283870426 0x2a4a091c235069e 0x15e40918cb50852) (w 0x11411a8855002e 0x1e2036c11700da 0x1b4022885500d2 0x24c050406d8bea)) (q (w 0x286036802880f3 0x2a08bc06d05a1 0x2e0988093160a 0x250a091cad510cd) (w 0x8411689570252 0x13ac091857503d2 0x4b64ca82fc824b 0x12dc1d284410e09))) (q (q (w 0x18e2098c793090a 0x21e41f383a30932 0x18820a1c4eb15aa 0x50c25e832f0016) (w 0x4c42228ad510f2 0x13ac0918115005a 0x120a005c12509f6 0xba408a802f00e6)) (q (w 0x13ac09181250016 0xbc51f81b0805f 0x48c56a800b05d2 0x353c355400b89d6) (w 0x1b9c38289cb0302 0x179407287a0805f 0x39d472082da81cb 0x53c0724123829e))))))) (q (q (q (q (q (q (w 0x86010891481cb 0x1d7c2f682db0f41 0x7740f181550042 0x3400480e50322) (w 0x23fa004c123029e 0x24014400d83ba 0x39603683208043 0x1b438282a71529)) (q (w 0x4960a789508247 0x12f469080550c55 0xcc0a78125067a 0x82098c00d022a) (w 0x25fa010c00d084e 0x53c010857f0aee 0x49419b402180da 0x1b42244143829e))) (q (q (w 0x10c70286cc828b 0x1243d0881f0746 0x1c14017806d16de 0xd5c1a9815b1bb6) (w 0xcc08a813106b2 0x843c9800d029e 0x23fc225844f0286 0x49403680090052)) (q (w 0x3603682368013 0x5d2010c06d18e1 0x3ec240402980da 0x10e0368242805f) (w 0x66207dc06d0489 0x1b4262412580da 0x50e03681788263 0xb4a0a4c06d02ed)))) (q (q (q (w 0x1b40fe414b80da 0x55e03682d482ab 0x22aa0adc06d0cb9 0x1b4024415d80da) (w 0x58e0368cd28093 0xa6a0b2c06d1289 0x1b446a416980da 0x14e036805282eb)) (q (w 0x2f2077c00101dd 0x1b46a340bd8002 0x6e000801a82ef 0xe3a0bcc06d08a9) (w 0x402b418580da 0x62e03683ce80af 0x42093c06d024d 0x1b428640118002))) (q (q (w 0x64e0368898831b 0x4ba0ccc06d0861 0x1b44fa412f80da 0x67e0368436833b) (w 0x72012c06d0049 0x1b4046401d80da 0x1b422340018002 0x2e603680b8811b)) (q (w 0xa2036c06d021d 0x5341be410f827e 0x716004868c8373 0x746094874d0975) (w 0x1d7c20a88950d99 0x4fc37381d1008a 0x7ce16d8705029a 0x1dcc0c1810f05b5))))) (q (q (q (q (w 0x4a465386e703e6 0x1382087c70501c6 0x121406e83bf01ea 0x4a408781d1083e) (w 0x43e2ef853281bb 0x820c1c5ed02ad 0x11405d40218bba 0x7466ce82f48177)) (q (w 0x282059c1c10165 0x179405041f39c82 0x7fe19180a083fb 0x1b52102cddf0141) (w 0x83637b870b05be 0x377c11ac0470141 0x9062bb8234846f 0x62437680670ef1))) (q (q (w 0x1c2c6a786b10302 0x12c3694067935e 0x4fc0a4406780ce 0x91619f81548487) (w 0x282123c5790091 0x206c05042498ff2 0x97e18d80a084af 0x282131c0f702ad)) (q (w 0x15f402442698c1e 0x9c612e801a84db 0x73c0a54273811e 0x134c4cd894084ff) (w 0x2afc384428382fa 0x5bc1a383fa8513 0xd820b7c49b008a 0xa24093816f017e)))) (q (q (q (w 0x135424d894107ee 0x304141816b09a6 0x306022807502fa 0x49e376818d0dcd) (w 0x306060849d08d1 0x1220b7c5730091 0x6d406c418d8afe 0x6d414c4283836e)) (q (w 0xfa40654289836e 0x5f407980c108de 0xa4e4ca83a28183 0x12214dc7cf0e15) (w 0x3764050425184a2 0x4e009847c8547 0x282152c4c10eed 0x6fc14442038406))) (q (q (w 0x34c1cf80a6837f 0x11c04640a7892a 0x34e1098048811b 0xf62109cd910029) (w 0x6c16242af839a 0x6ac07d42bf9242 0xcfc09841ab835a 0x12a42ab822a8263)) (q (w 0x8ae19480a0835b 0x8d2087c10f0d7d 0x24bc1b042c58aea 0x2e0c06542c7819a) (w 0x122164c17d1a96 0x66c13042cb9a82 0x12f41ee85008337 0xb361fc8a6c84c3)))))) (q (q (q (q (q (w 0x18ba168c7ff0141 0x1472169c33f03ca 0x24e41d1412b8256 0x4a409642d5892e) (w 0x6e0d5801a825b 0x6a0d5c2650249 0xbbc0d5426584ba 0x16618580588357)) (q (w 0x992173c49f1605 0x14641d14265811e 0x4a411f80a685df 0x9861d28260814f) (w 0xbd626a897b0875 0x2f217fc57717dd 0x22c0ab814b055a 0xb52028c051039e))) (q (q (w 0xe8c1d984970026 0xa402881428027 0xfdc50881d080a3 0x134c26a82f5090e) (w 0x113c017408b808a 0x1f5c5f78d38817b 0x7560ea8048855b 0x1220f3c23b03cd)) (q (w 0x77c024421b8436 0x86610c804883bf 0x99a16ac8c70091 0x303402442678476) (w 0xc0e613804885eb 0x2bf2183cbf90091 0x8ec4f9430b8476 0xc6611d847e8623)))) (q (q (q (w 0x8c2190c23b1be5 0x8ec14742318476 0xc9e6588048851f 0x122194c23b1229) (w 0x7ac024432b923a 0xcde11d8d2483d7 0x1221a3c23b07a5 0x8ec1c043578e1a)) (q (w 0xd161a2804886bf 0x662078c23b01e1 0x21c402441998476 0xa1e143804886c7) (w 0xb9a024c0a30091 0x3041ff40a38476 0x43e48f810e8477 0x11ba173c41d025d))) (q (q (w 0x12bc4a780cb14f6 0xb9c350436b88d2 0xdce55a804e85cf 0xc12164c2c902b1) (w 0x128c05e41f783ee 0x62411286b086eb 0xaea0c4c70b0536 0x73425d43778936)) (q (w 0xdfe0c2877886f3 0x28a1c0c19f0e01 0x12bc15d40a38a32 0x9963d482648577) (w 0x126c094813d13e1 0x2fbc2058698870f 0x92c644438f8df6 0xe4e01681488497))))) (q (q (q (q (w 0x4e425d8055168d 0x1560a683590752 0x2dcc067c0cf0679 0x8de12382368273) (w 0xd8c0c881dd03c5 0x1844179877883bb 0x9e4211828883c7 0x94213cc12903ea)) (q (w 0x5440c882211286 0x6460948adb05ea 0x742086c10d0525 0xcbc11c4221890e) (w 0xa2603e82ca8473 0x9e609482c304f1 0x3dc085828902ad 0xa4e27581fe8513))) (q (q (w 0xb2e18a81d50149 0x91c179c4eb0141 0x77c013825086b3 0xd5c1b381bd045e) (w 0xccc00a80a0804f 0x23bc37b41bd8ffe 0x17ac05041df8dea 0xe5e37a83958e02)) (q (w 0xe069800306c5 0x361c1a883551561 0x1ffc10d823486a3 0x11c16841398272) (w 0x77610c81dc8437 0x37c0e3816f14d9 0x2c9c0e841c78976 0x13c3ff819d0512)))) (q (q (q (w 0x25dc17a800f1296 0xa345b982db031a 0x6d40e3816f087a 0x13840ee833d010a) (w 0x45a144c139048e 0x7640cb82b702e2 0x1ffc14481eb0106 0x6d40e3828d05b6)) (q (w 0x13840ee833d010a 0x45e09c8287048e 0x2846f8810b0a8d 0x13c3ff811700fa) (w 0x2140da81c705b6 0x91c27081dd067a 0x71c4b181470272 0x774042833d036a))) (q (q (w 0x91c2708379050e 0x884267407d8272 0x10f425e83f107ee 0x6bc26740858976) (w 0x2140274117897a 0x91c03e800705b6 0x12f2003c139031a 0x1f60b7862b059a)) (q (w 0x682042c32d0581 0x1fa03bc36900ee 0x77c384407f867e 0xcb44b181408273) (w 0x51e123821a8283 0x68612381bd000d 0x62c0148d4f02e1 0xc9a0d7c04f0053))))))))) (q (q (q (q (q (q (q (q (w 0x18c0ce818b034a 0x1b520dac7ff009e 0x27c37b870b02ba 0x64413c409f8e12) (w 0x6d20aec40701b2 0x63409f8299065e 0x6840ae8063080e 0x91c2708007029e)) (q (w 0xfe44d0415d828e 0x9e4197863106c2 0x26820c8c12901b2 0x18c40f281b593f6) (w 0x1fa0dec32f0c5e 0x4fc0de8335035e 0x13c09f802880ff 0x71e30887788053))) (q (q (w 0xa20eec1e3119d 0x63412384e10322 0x1fc04f8007028e 0x6440a681a102ba) (w 0x51c0c6824709c2 0x562003c16f000e 0x4640034029829a 0x634045823a80ff)) (q (w 0x91c0a3838302de 0x1fc014800702fa 0x8e41454007800e 0x5c424d841e80ff) (w 0x744027408b81c6 0x1f204fc4870936 0xb5412381cb00fe 0x10ec0f28b4280fb)))) (q (q (q (w 0x12f408b83f706ae 0x91c0c6816f0976 0x133c16a82af18de 0x27a08bc007046e) (w 0x63408b84bb087a 0x62c0ce409f800e 0x133c0278dd318de 0x91c0c6816f070e)) (q (w 0x8dc03e82d5055e 0x1f604f813f000e 0x6bc38083e50df5 0x126c257804f0116) (w 0x27c09f807d090e 0x1f60038237031a 0x27e09988b302d5 0x45e0be81d902b2))) (q (q (w 0x46623782250195 0x1e003811700f9 0x1b0a03ec10f0eed 0xbda087c475028a) (w 0x2140f4414585ae 0xcac1244085852e 0x2144f28ab103aa 0x34c123800709d6)) (q (w 0x91c14940858432 0x93c0a04147800e 0x1c0a381e90712 0x216042824709c2) (w 0x13ac04281ff06f9 0x97a042c007048e 0xc55883d100b2 0xb2c12384eb01a6))))) (q (q (q (q (w 0xeec1044003800e 0x94202cc49b042a 0x12f41c28065028a 0xd4058822f00b2) (w 0xce419e82a1003e 0x292032c37d0596 0xc032414185ee 0x91c0c68007010a)) (q (w 0x35bc015406582de 0xae02282e105d2 0xe8450083030965 0xd8c2b48307073a) (w 0x91c003814f0c62 0x194198833301a6 0xd040688342810b 0x13840038085028e))) (q (q (w 0x5bc0328219048e 0x6c40dd802a810b 0xdec37e402b860e 0xd14015824881a7) (w 0x51c0f4811b01a2 0x21403284eb09c2 0xc015c247000e 0x2161ac80068007)) (q (w 0xc1c0a781510d01 0x1c042831b0bc6 0x344013408580ca 0x46c13e828b0372) (w 0x91c2708045010a 0xc003802b00ca 0x69c2dc825e804f 0x5340a888790092)))) (q (q (q (w 0xc12384eb008a 0x50416b831700ca 0x7a416580350162 0x5bc01380070056) (w 0x36c11a400384da 0x1e62003c0cf1bbe 0x1d943dc8d0309ea 0x2fc737860f022a)) (q (w 0x1d6402b8754804f 0x353c35f402b8e22 0xc3a881fb0093 0x305464c879680cb) (w 0x11c2bb8026810b 0x88c3338052804f 0x33e0c4877880a7 0x34605f810b1cdd))) (q (q (w 0x12c14d82e50791 0x82c04d404b8c1e 0x327c15c89e48137 0x6c3b740db86a6) (w 0x4563d480031aa6 0xe407180ab0061 0x6cc4b683210772 0x242c10e838b0746)) (q (w 0x2b6c4608215053a 0xd4c001806310a6 0xc043b74039931a 0x79c08a87b70072) (w 0x2ae3d980030386 0x456001808f1bed 0x1c0408a80db0155 0x36e4608c8c8157)))))) (q (q (q (q (q (w 0x15b43d9825d0ede 0xc3dc80ab04a6 0xc64c809c8157 0xa08ac60f008e) (w 0x353c361411b9a72 0x1a8c3c987690826 0x23c040857700c6 0x11c08a811b005a)) (q (w 0x89a08ac003039e 0x18c37b8cd71616 0x1c14385811b005a 0x2ac0018091022a) (w 0x1c10280470c1e 0x344047809c8157 0x1da204ec60f008e 0x36c490857700ca))) (q (q (w 0x262032c00304a6 0x414366831d1086 0xc2e785770f26 0xc405683da81a3) (w 0x4d4026868d0772 0x38c07784a1007e 0x1e4c08283710d9a 0x13c10a83a30aee)) (q (w 0x196c06885230216 0x95439587ab0012 0xaac032825d04b2 0x24844c681c303ce) (w 0xc6001825301b6 0xc4047857701ad 0x11c048809d01b6 0x94c0018007040a)))) (q (q (q (w 0x15b43a040318156 0x94c018870b01b6 0x11c00380030156 0xe2018c2050c1e) (w 0xe60238063005a 0x333201fc7590035 0x196001804d8aee 0xc01c803f0ea1)) (q (w 0x1d4201cc60f0eca 0xe4129825d01b6 0x1d942b6875f00ca 0x11c30780310dea) (w 0x1c0e181e7040a 0x23041c640318006 0x12c10240398692 0xc40be80070072))) (q (q (w 0xd4c4bd844c807f 0xc40be8007007e 0x183c0678026807f 0x5f40038039040a) (w 0x9e001803f0062 0x2414480853d0675 0x1c01384bd06a6 0x2b32003cddf046a)) (q (w 0x1c2a013c7171bf2 0x183c05f8e6f1b1e 0xc6003813f040a 0x94c10580771695) (w 0x1a01cc04301f6 0x81409f839306e6 0x53c01c403f800e 0x1c0318205005a))))) (q (q (q (q (w 0xfc38081cf0062 0x14c13740318006 0xbb412e81ab05f6 0x1bdc2b6870519ae) (w 0x1bfc38081cf0062 0x14ac001803f0dde 0x1bd402681488063 0x1c09f80030062)) (q (w 0x52a018cddf046a 0x9842414039847a 0x15bc018403f8006 0x4fc01f80628087) (w 0x9c40c980e30ea2 0xc3ac87110286 0x15ec00b875f0eaa 0x23437a80310086))) (q (q (w 0x3340b4804e807f 0x5c3ae803f199a 0x15d40188003011a 0x7f4027403f8062) (w 0x12e74180028087 0xc2026c5670141 0xc3c01340538aea 0x14e029808c804f)) (q (w 0x1a7a032c1650e09 0x4bc34f40778022 0x106416f8751169e 0x17941a5804f13e2) (w 0x5c04186db02ca 0x1d743af80030eaa 0xc42b785750eca 0x20e01f80530dea)))) (q (q (q (w 0x183c00b80cd0085 0xc4041803f0eca 0x154645401780a6 0xc540ed80a48063) (w 0x23c0648e82807f 0x293c1db404384ba 0x120c07083cd10b2 0x153424a801f14ce)) (q (w 0x8c4016800b06da 0x2fc0ff400b8006 0x2c56a8822803f 0x2e0018231008a) (w 0x293c05285211439 0x67c5e7402d862a 0x114c05880790016 0x162005c49b005a))) (q (q (w 0x1da40818193027e 0x14e24d802d008a 0x24c31c82b513dd 0x9cc34640558936) (w 0x15438e867b0352 0x8c40058ad500a6 0xed4403400b8006 0x4f4222826b18de)) (q (w 0xc403984cf09a6 0x5c0058031808a 0x15d4005801f0aea 0x2a402b400b802e) (w 0x1cd43d787990ef2 0x30c1678c04803f 0x253c0e28879005a 0x114001881f15aa))))))) (q (q (q (q (q (q (w 0x284058807908a6 0x15d4005831b002e 0x114307801e80a7 0x5c02980a10006) (w 0x7e2ba800b0636 0xf7420c818f099d 0x1dac029c40d19e6 0xc3b787691806)) (q (w 0x6a02ac017008a 0xa02bc25d0f36 0x23c02b805304ca 0x2fbc00d40578006) (w 0x1e5c2d486c31a9e 0x15412e80570f1a 0x7c00585750006 0x1e8402987b28037))) (q (q (w 0xc00d82a70f26 0xa3a005c00b0aea 0x2c1403c867f0ab6 0xe3a00dcad50006) (w 0x16a42a586b51a9e 0x6c38480310dfa 0x11437b87050aea 0x6e0058003002e)) (q (w 0x8940e48bef0331 0x7e0228003014a 0x1c042f1801b00b9 0x8aa005c5750016) (w 0xbe4174401b8086 0x30145668305011e 0x2c401a833706a6 0x41c1614031808a)))) (q (q (q (w 0xc1a3882313e2 0x11424d8a2105ce 0xafc0758048806b 0xd4100876b0286) (w 0x11c02287150eda 0xc04780170016 0xb0c06f88b8806b 0x5c02180348093)) (q (w 0x89423a40358006 0x1da400881790d46 0xc401a878d0e36 0x2c0018045007e) (w 0x2c0018e77002e 0x11c02282028063 0x6c00b80310016 0x2c0238003002e))) (q (q (w 0x29146ed401b8062 0xec2018c0b10fee 0x29417184ff052e 0x38c11283d505d6) (w 0x1eac0018143057e 0xd602287730e56 0x28c51080490d19 0xd42f287a10936)) (q (w 0x654001803f0062 0x10ba004c009008e 0x2c410782eb048a 0x240a180e301ca) (w 0xa9c0f980450ee6 0x11c00180170036 0x2c2c60740098016 0xbac00f401b8162))))) (q (q (q (q (w 0xfc00d820d19ae 0x2438280450dee 0x11c05c80170006 0x241c080090016) (w 0x15bc004c00b008e 0x7e02283088017 0x1a9a018c56d0469 0x1ea44f884390022)) (q (w 0xc418d85e30e4a 0x2c001856d003e 0x22008c009002e 0x2c19182350ada) (w 0x2c1c040118022 0x44004856d008e 0x2e00b811f0013 0x1a02008c57b0011))) (q (q (w 0x4418d823111ca 0x1334001800b0bc6 0x7fa005c0170012 0x5c00484fb0022) (w 0x76423740098016 0x3040be806305ba 0x353c358400b8012 0xdac00540118da6)) (q (w 0x1794162400b8012 0x242a00bc0090476 0x7e0628b77069a 0xc607b8c0302f5) (w 0x4201ac17d013d 0x49c0bf818104d2 0x8ec2f2814d006a 0x3040318017000e)))) (q (q (q (w 0x8946e840358012 0x23c57c8087098e 0x3dc018817b17de 0xc004823b00ea) (w 0xc600b8007027e 0x33dc2a4808f02f5 0x1d407b817d029a 0xd409f80030476)) (q (w 0x2400b80070062 0x183c0b38066800f 0x179400580a10182 0x114005c0090476) (w 0xc5c0524007800e 0x8ec2f28240802f 0x7f2003c009000e 0x304031870b0c1e))) (q (q (w 0x2c00480070476 0x261f588f6800f 0x1dbc3508e910ee5 0x7ec3b4400b8ed2) (w 0xc635f86f70ea2 0x32c1d784030335 0xa01ac00702b2 0x4fc14a404399ae)) (q (w 0xc741814901c6 0xc047800703a6 0x1d52023c00703a6 0x1bd2024c6c305e2) (w 0x1e3a029c6b505e2 0xc4001405580a2 0xac40348bc48063 0x15e00380031d06)))))) (q (q (q (q (q (w 0x1e3c27882b100a1 0xc00380570eaa 0x4b40b840578aea 0x1c040e7814b01c6) (w 0x1c02b86f51b96 0x14a02cc5750006 0xc6018805900ae 0xadc03e827f195d)) (q (w 0x32c0b88dd3044a 0x30411d815900ea 0xc600185750062 0x14e01880470ded) (w 0x10c02bc56d0e09 0xb41e885be8087 0xc94133835f023a 0x14c023804305d6))) (q (q (w 0xc42b685750006 0x3ac030402d800e 0x15d437b86bf123e 0x564112823b0182) (w 0x1b32021c02d0196 0x74c0478187179a 0x1c0dc820b0006 0xc94142831e80a7)) (q (w 0x10c65780530e0a 0x32c11287f9054a 0xb4060823b02b2 0xb601885750ada) (w 0x17b4018cccd0285 0x14e05780a08087 0xc74180af0225 0x176074805080b3)))) (q (q (q (w 0x12a030c0950141 0x1d443b480678562 0x1c033806880e7 0x3742b7805480f3) (w 0x1e43aa82b1176a 0x1cc01e8003000e 0x1a4082800280f3 0xddc41c407d800e)) (q (w 0x1c039807900fa 0xac418c403d807a 0xac474140798ea2 0x1a8c1f4810e80fb) (w 0x1a4158807d12b6 0xf4001800700f2 0x264416984ba807b 0x1240898005037a))) (q (q (w 0x1c03980590096 0x5c40278003005a 0x13c0b88043007a 0x1dc2002c003007a) (w 0x18201ec5ed06fe 0x17b401a803d030e 0xb4002823b00ea 0x540de82da800b)) (q (w 0x4ea01ec0070142 0x1c1412587090ade 0xc003803d176a 0x9437a86b50df6) (w 0x17ac0538700807b 0x1c01e884b1076 0x37c4006403d8dea 0x1bd401e823b006a))))) (q (q (q (q (w 0x1601680050dee 0x25c0eb84770c09 0x9ec01181cb09c2 0x362006c00703d2) (w 0x11a011c1e9189e 0x8a01ec0050182 0xf437b4023800e 0x341bd8cd6807b)) (q (w 0x8c06e804703d2 0x3600180c1000e 0xd7433f813106c9 0x11c12e83d11cee) (w 0x304003802301ba 0xb4002803d0006 0xa5421583288047 0xf600381e90006))) (q (q (w 0x1c0e981930005 0x8c01e813f0052 0x832014c02d000a 0x39dc01f801b029a) (w 0x325a00dc0030e0a 0x87c127843d0212 0x15bc62780710a96 0x1c0f481190036)) (q (w 0x1bf40168005007a 0xa412b80230052 0xb400284eb0046 0x6e2a380a0800b) (w 0x142011c00705b5 0x1d443b780e90bd6 0x1dba014c6f70d7e 0x5d2016c75100ba)))) (q (q (q (w 0x1d7c36687c51126 0x1dbc0108776807b 0x335c01fc6bf0ea2 0x12021c04f056e) (w 0x15ec00240498aee 0x74c014800280b3 0xa60038005080a 0x16427081cb053d)) (q (w 0x1afa02ec0070092 0x1ffc00186f7005a 0x1c002840503a6 0x74c15b800319ae) (w 0x1740038005080a 0x15c400380dd00b2 0x20ac536402d800a 0x12427081cb00fe))) (q (q (w 0x176003800500b2 0x16402e80430079 0x74c016804f0006 0xb60038005080a) (w 0xb601685710009 0xf638080210e11 0x44a016c0350059 0x17b40018bb51b9e)) (q (w 0x182c0fc82ee806b 0x182021c0070c12 0xd8201ac5ed006a 0x7d463c849507c6) (w 0x1c20281d30252 0xa401a801a80bb 0x138402e804f1ba6 0x1420281d30092)))))))) (q (q (q (q (q (q (q (w 0x15c402c802d000e 0x1640144035800a 0x186036805e8053 0xb402484e104f1) (w 0x1b6003803500b2 0x1ffc00182130225 0x6c003840503a6 0xb4036804f0092)) (q (w 0x1643ff8029056e 0x1420281d3006a 0x252433f4029800e 0x37c447281290012) (w 0x52c07181710142 0xa437a8701039e 0xd415b80590ffe 0x1420281d30006))) (q (q (w 0x1dc2004c02d000e 0x3043fe8575030a 0x1c002840503a6 0x2408c802d0ef2) (w 0x74c11d8003007e 0x4640038005080a 0x25400e40298012 0x464060802d0aea)) (q (w 0x1c002840503a6 0x760048029030e 0xc00e805b195d 0x46415b80750476) (w 0x1420281d30012 0x32ba00ec029000e 0x1ad4385804d0042 0xa943fe8029003a)))) (q (q (q (w 0x30411d80750232 0x74c001802d0012 0x160038005080a 0x1c00280f500c5) (w 0x2a4c09481b48013 0x14003800900c6 0xdbc29f81f48013 0x107c0b08c791a32)) (q (w 0x1c0948005008a 0x1c7418054803b 0x58c35e40218006 0x72014c6f5199a) (w 0x15d400382fd0932 0x2fbc0d28026803b 0x374c0b88020804f 0x142ba8045003a))) (q (q (w 0x1a6467e81328043 0x1bec38087051d22 0x13c2ba80030042 0x142b68045003a) (w 0xb401886f4805b 0x11400e81710006 0xf435a402d800a 0x13c2ba80030042)) (q (w 0xb40028045003a 0xc00e804f0052 0x12a00ec005008a 0x9c0a1402181d2) (w 0x1400180e90042 0x8403e86c28043 0x860028003008a 0x192013c007014d))))) (q (q (q (q (w 0x1c0c38580271076 0x15bc00e8009008a 0x22c7414027800a 0x11401380210eaa) (w 0x9e00380050006 0x18045e48de10715 0x36414f8c79065e 0x1bc02282db0252)) (q (w 0x1c0028e7703ea 0x1ee2014c4e10006 0x374c000402d81aa 0x1d6c014804f02e2) (w 0x11401087110eaa 0x740038005004e 0x1402283968003 0x2401380011be2))) (q (q (w 0x20e40294001803a 0x1402280668043 0x7400480450042 0xc32010c0050002) (w 0x114010875500d2 0x8600380050006 0x84013c84b0049 0x740048005008a)) (q (w 0x262bd80018002 0x18c2bb84e100b9 0x30540ab401d800a 0x8602287ff0006) (w 0x840208a2b0d91 0x4a408680e3051a 0x18c270824d069e 0x121c00a8007000a)))) (q (q (q (w 0x7d406e812918f2 0x16d4022806309c2 0x15c4004801d1236 0x1400080070aee) (w 0xc05d80f08043 0x840504029800a 0x2400e80450ffe 0x1d8a010c001000a)) (q (w 0x121c010875b1456 0x16d401481e518f2 0x13840fa801d1236 0x18c2bb857101ba) (w 0x40028045000e 0x26dc016401d8012 0x5404a80e9051a 0x24001863d1be2))) (q (q (w 0x860008577003a 0x1746e940298142 0x138402280290063 0x2400280010aee) (w 0x42bb80450036 0x13840188005003a 0x400280450aee 0x24168801b8012)) (q (w 0x860108005008a 0xa600380510005 0x8a2018c04500d1 0x56c21e813f06f2) (w 0x13c0b88b2708da 0x1af42bb84e10062 0x6c3ff80210dea 0x1c0008009003a)))))) (q (q (q (q (q (w 0x45c000c005008a 0x7bc03d80b48013 0xe8c05983d7001e 0x304004896b18de) (w 0x7c0b58df9169e 0x3e002800102fa 0x52a00dca190d91 0xf84140839105d6)) (q (w 0x7341bc832f02a6 0x17b41e38233001e 0x18c00481710476 0x5ac6fc8b4f0182) (w 0x5f400f801b039e 0x403a80070aea 0x260018005008a 0x1c4af809b080d))) (q (q (w 0x114000807502fa 0x6c0048003000a 0x15d4000817d003e 0xe0c0b54009800a) (w 0x40be8007003e 0xaca000c009000a 0xaf41fa815f0ab2 0x6b400080070032)) (q (w 0x160008007018e 0xa0a004c1230005 0xf0c094837502da 0x42a007c0070002) (w 0xa200cc0031806 0x6e3a8876f01ee 0x7602780f700a1 0x7e12e83010109)))) (q (q (q (w 0x70c0e081b906cd 0x3f405b831101fe 0x7c418b801701f2 0x1c0f480010006) (w 0x15dc00c40218aea 0x66007804f0ea2 0xc073819709a5 0xc60008d4f095e)) (q (w 0xc49082ff1139 0x36c201ac0011a9e 0xc40e780350ae2 0x46a785750006) (w 0x1c443ac8076806b 0xc00c8035007b 0x13c00280011a9e 0x7c0044005801e))) (q (q (w 0x39c43aa40098006 0x3e3ad869f0ebe 0x15b42bb8bef0012 0x13c3fe85750036) (w 0x1c0018d4f01ea 0x6fa002c0050002 0x127409480bd02da 0x260008007082a)) (q (w 0x1c00081e1005d 0x13c74880568033 0xc6a780f50d32 0x1c2ba87010002) (w 0x1600285770df6 0x400381cb081d 0x33cc06981768037 0x1c1434c841d0036))))) (q (q (q (q (w 0x248402386f70e02 0x46a7857517da 0x140e9856d03d2 0x202200dc003000e) (w 0x1bf4116854b0392 0x420d8009040e 0x1c1438481d3080a 0x15d438080070ada)) (q (w 0x1400d8021008e 0x3e407e81b2800b 0x4ac0fb40098002 0x85c004822d05c6) (w 0x1c0f481b9043a 0x33cc44040098002 0x2fb40058419084a 0x15d411284d50b76))) (q (q (w 0x8ec0be80030592 0x140ac800105ca 0x2fb467980ec8017 0x106463785750b76) (w 0xde44d783eb09b2 0xc0a680890752 0x564000823b02fa 0x48200dc007000a)) (q (w 0x15d438081cf1a96 0x1d4172800b0036 0x1406081590012 0x13a002c0010006) (w 0xa004c0f705b6 0x282005c5ed0226 0xd6c108401b8802 0x1e4a00fc25d024a)))) (q (q (q (w 0x3dc001801f0096 0x17c1808dce803f 0xbe1088a048043 0x1e5c108803911dd) (w 0x17a01ace830286 0x90c004403983ba 0xc00383191806 0x9a004c003006a)) (q (w 0xc4c1544027800a 0xd6000800704ea 0xfe00080070575 0x1c24e82c7006d) (w 0x20404c80378002 0x353c00187510d42 0x248401540418002 0x13c2bd856f003e))) (q (q (w 0x46a78003006e 0x133a00fc041007e 0x12740948d49027a 0x13a015c001000e) (w 0x9dc0e7802b04c6 0x1c00187510ede 0x138400a828d0c7a 0x2972020c005003e)) (q (w 0x121c4d7882b0b1a 0x3dc741802f0076 0x54146863d0006 0x9dc015804f0002) (w 0x7c003800509c2 0x353c001803d007e 0x1dc200fc0410002 0x159425b402b838e))))))) (q (q (w 0xbac695804303ca 0x353c2b78921024a 0x1c0008003095e 0x10540a88172805f) (w 0xcc00080070046 0x44308888e8067 0x554010895b05ca 0xe4019804f01ee)) (w 0x40888003005e 0x7c0158547002a 0x11800a 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,152),(1,46),(2,1925312),(3,115),(4,5030547671036954329612202168016918),(5,67076048298039),(6,1139539363015090241),(7,594280739692488665800318042126),(8,8523260553246080761887),(9,968390482010407065),(10,15704932475),(11,136901479940249),(12,14497276051),(13,1035933479626293312),(14,4340886301023275349326142831329311),(15,9334917292489301032991),(17,1761434),(18,138554169540638),(19,1135043458425602078),(20,4353895502395790843926),(21,1135035761843724352),(22,1135035764393861222),(24,9298280535913552199711),(26,1135035764461461673),(27,1892567),(28,76171477274730072119910455),(30,55011437747522521547407391),(31,2072825),(34,1581239),(35,12281184287),(39,14362787926),(48,623996741834764391191706787862),(49,16980295873),(50,1080932637965377566),(53,139098959618201),(58,12214255649),(80,999542),(83,136904701567090),(87,1135035762783248462),(96,1761313),(121,14429716633),(139,2039841),(155,16174817433),(156,9150449851747172352030),(172,12886179873),(178,68727396507755),(189,247715023680618510),(193,391843407506751510),(219,124804368777350),(233,12281856078),(244,12282388594),(246,1121523315305283751),(248,1121496924475826326),(278,100616455241842),(285,704545),(287,136903627743346),(299,136353804140574),(316,9298276034515230711922),(328,9298276030114432475250),(337,136354877882398),(342,72543149884011093699190814),(343,136904366006386),(360,136354878374010),(364,136904768413849),(377,15704973430),(389,9187564044321865908271),(424,103916131123357),(451,1121522765482541170),(452,103366375194738),(458,126452024926238),(624,15705358563),(629,15704973435),(675,1135035761172635702),(828,4464404830053214715921),(1020,136354878636151),(1022,136353804632183),(1030,1040450275608043655),(1053,117659958960158),(1113,16711688345),(1156,968375087236792473),(1259,13893116057),(1384,972895730301067417),(1483,127005807689782),(1527,113259361722383),(1600,7114375198),(1643,508942495779250208),(1697,1310747),(1703,1253521),(1729,475423986523432632772171399199),(1767,1135039063197180016),(1769,126458199982199),(1784,138554169581598),(1851,1080992568866095151),(1857,355810211233259542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2573632 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x411f8013070d 0x1c2708013855e 0xb431e8007003a 0x1400f85470022) (w 0x15c4057401d8006 0x13c6e780f71d06 0x7401c827919ae 0x151c015801109c2)) (q (w 0x140038003003e 0xfc33c87088023 0x1bd46f88d4f0d32 0x400180110dee) (w 0x360c0274011800a 0x3dc2bd8008803b 0xfc01b87fd009e 0xc01b801d007a))) (q (q (w 0xb42004c0011a9e 0x260088009007e 0x1a6412d803f0271 0xc6a780090dee) (w 0x2c01e40098002 0x29c6a7804f003a 0x400380110006 0x8c0a881b68017)) (q (w 0x127413c880d0032 0x28200cc001000e 0x1400c87fd0022 0x2005c00b0012) (w 0x4400d40199a9e 0x1c009401b8016 0x3dc01480308027 0x4c0278dd3007a)))) (q (q (q (w 0xc00584e10012 0xb4400d8019000a 0x20ea005c0110016 0xe5400380a1014e) (w 0x2400586f5004e 0x2e08b80098022 0x17b4050803900c1 0x5f403580750476)) (q (w 0x14000800902b2 0x8ec03a80f70016 0x73c0c1400b8012 0xc00a802d051a) (w 0x5f40ac806b000a 0x8ec03a80f70002 0x17b4050800b0012 0x94004823b00ea))) (q (q (w 0x56403a85ed00d6 0x4004817d0476 0x7b473b4009800a 0x5c16c80fd0616) (w 0xc25781f1062e 0x74c20281e90002 0x11c004400b800e 0x5341a883888023)) (q (w 0x2400282f28027 0x1ac01a8012802b 0x4008817d02b2 0x4e0038009000a) (w 0x4406087f90029 0x14004800b0026 0x8b428382908023 0x404484800d15a2))))) (q (q (q (w 0x1c0f48001093a 0x2c27582570016 0x4437b80050012 0x13ac00580110546) (w 0x3a002c0050012 0x353c079804f026e 0x1402280010346 0x144eb8000800f)) (q (w 0x1c0b28b968013 0x1ff4031875f0eca 0x22cc02281a301e6 0x240028001026e) (w 0xab40328c80800f 0x3cc3fe80630e16 0x4dc45980450346 0x353c0048bef000e))) (q (q (w 0x2e00180050002 0x2c07b8d4302f5 0x13c0048bef000e 0x1140018d4f01e6) (w 0x80050346 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h93 h95 h97 h109 h110 h111 h112 h114 h123 h125 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573632 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1009 82),(R u98 Z1950 98),Z3113⟩,⟨Z308,Z1225,(R (R Z2219 u111 111) u123 123),Z3639⟩,⟨Z548,Z1412,Z2630,(R Z3975 u79 79)⟩,⟨Z779,Z1643,(R u119 Z2855 119),Z4093⟩⟩,⟨⟨(R u65 Z117 65),Z1076,Z2030,(R Z3198 u190 190)⟩,⟨(R Z351 u79 79),(R u93 Z1273 93),Z2258,Z3903⟩,⟨Z592,Z1438,Z2693,Z3996⟩,⟨(R u112 Z821 112),(R u98 Z1739 98),(R Z2935 u185 185),Z4120⟩⟩,⟨⟨Z186,(R (R Z1153 u55 55) u151 151),Z2080,(R u63 Z3240 63)⟩,⟨(R u65 Z434 65),(R u82 Z1332 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3926⟩,⟨Z619,Z1514,(R u119 Z2739 119),Z4023⟩,⟨(R u82 Z906 82),(R Z1793 u97 97),Z2977,Z4161⟩⟩,⟨⟨(R u65 Z231 65),Z1197,(R u98 Z2163 98),Z3327⟩,⟨(R Z510 u66 66),(R (R Z1389 u95 95) u123 123),(R (R Z2537 u97 97) u114 114),Z3950⟩,⟨(R Z695 u142 142),Z1541,Z2795,Z4047⟩,⟨Z961,Z1868,(R u63 Z3025 63),Z961⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1021,(R (R Z1982 u55 55) u167 167),(R (R Z3120 u123 123) u128 128)⟩,⟨Z316,Z1230,Z2227,Z3756⟩,⟨(R Z560 u79 79),Z1423,(R Z2644 u123 123),(R Z3979 u79 79)⟩,⟨Z785,(R Z1653 u95 95),(R u119 Z2891 119),Z4101⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1107 82),Z2044,Z3221⟩,⟨(R Z379 u136 136),Z1285,Z2265,Z3913⟩,⟨Z600,Z1444,(R Z2699 u114 114),Z4008⟩,⟨Z830,Z1752,Z2958,Z4141⟩⟩,⟨⟨(R Z191 u66 66),(R u119 Z1159 119),(R u109 Z2096 109),(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨(R u65 Z443 65),Z1350,(R u63 Z2401 63),Z3934⟩,⟨(R u93 Z652 93),(R u93 Z1527 93),Z2755,Z4030⟩,⟨Z917,(R u98 Z1826 98),Z2997,Z4165⟩⟩,⟨⟨(R u65 Z238 65),Z1202,Z2190,Z3493⟩,⟨Z518,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3958⟩,⟨(R Z719 u110 110),(R u63 Z1560 63),(R Z2802 u114 114),Z4067⟩,⟨Z966,(R u109 Z1887 109),(R u63 Z3035 63),Z966⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1048 u29 29),(R u119 Z1987 119),(R u63 Z3126 63)⟩,⟨Z329,Z1251,Z2243,Z3866⟩,⟨Z565,Z1427,Z2654,Z3983⟩,⟨Z794,(R (R Z1657 u95 95) u128 128),Z2901,Z4109⟩⟩,⟨⟨Z139,(R u82 Z1114 82),(R u112 Z2052 112),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z403,(R u18 Z1299 18),Z2269,Z3917⟩,⟨Z611,(R u93 Z1481 93),(R (R Z2722 u55 55) u181 181),Z4012⟩,⟨(R u82 (R u65 Z859 65) 82),Z1770,(R Z2963 u125 125),Z4153⟩⟩,⟨⟨(R u1 Z205 1),(R Z1176 u95 95),Z2106,(R u63 Z3269 63)⟩,⟨(R u65 Z450 65),(R Z1364 u155 155),(R u112 (R (R Z2483 u110 110) u111 111) 112),Z3938⟩,⟨(R u109 (R u93 Z664 93) 109),(R u93 Z1532 93),Z2781,Z4035⟩,⟨Z938,(R u98 Z1836 98),Z3010,Z938⟩⟩,⟨⟨Z262,Z1213,(R Z2195 u171 171),Z3506⟩,⟨Z525,Z1400,(R (R Z2615 u55 55) u179 179),(R Z3962 u79 79)⟩,⟨(R Z745 u143 143),(R u63 Z1572 63),(R u127 (R u119 Z2840 119) 127),Z4074⟩,⟨(R u18 Z972 18),(R Z1901 u97 97),Z3071,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u93 Z1063 93),Z2011,Z3191⟩,⟨Z336,Z1264,(R u112 Z2254 112),(R Z3897 u79 79)⟩,⟨(R Z587 u140 140),Z1432,Z2681,Z3991⟩,⟨Z817,(R u34 (R u1 Z1669 1) 34),Z2919,Z4113⟩⟩,⟨⟨Z174,Z1126,(R u112 Z2057 112),(R u63 Z3235 63)⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),(R (R (R u109 Z2324 109) u110 110) u111 111),Z3921⟩,⟨Z615,(R (R (R u93 Z1497 93) u95 95) u125 125),(R u119 Z2729 119),Z4017⟩,⟨(R u18 (R Z900 u2 2) 18),Z1781,Z2968,Z4157⟩⟩,⟨⟨(R u1 Z213 1),Z1187,(R u98 Z2145 98),Z3318⟩,⟨Z472,Z1370,(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3943⟩,⟨Z687,(R u93 Z1536 93),Z2788,Z4042⟩,⟨Z951,(R u98 Z1841 98),(R Z3017 u114 114),Z951⟩⟩,⟨⟨(R Z295 u66 66),Z1217,Z2205,Z3560⟩,⟨Z541,Z1406,(R u119 Z2621 119),(R Z3967 u79 79)⟩,⟨(R Z749 u143 143),(R Z1629 u160 160),(R u127 (R u119 Z2847 119) 127),Z4078⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),(R Z3094 u188 188),(R u82 Z999 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u82 Z1010 82),(R Z1955 u110 110),Z3117⟩,⟨Z309,Z1226,(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨Z554,Z1413,(R u119 Z2632 119),(R Z3976 u79 79)⟩,⟨Z780,Z1644,Z2859,Z4095⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1081 18),(R u112 Z2039 112),(R Z3199 u190 190)⟩,⟨Z353,(R u93 Z1274 93),Z2259,Z3906⟩,⟨Z594,Z1439,(R Z2695 u114 114),Z4003⟩,⟨(R u112 Z822 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2938 u185 185),Z4121⟩⟩,⟨⟨Z187,(R (R Z1154 u55 55) u151 151),(R Z2089 u45 45),(R u63 Z3242 63)⟩,⟨(R u65 Z437 65),(R u82 Z1334 82),Z2348,Z3928⟩,⟨Z620,Z1516,(R u119 Z2742 119),Z4026⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),Z2992,Z4162⟩⟩,⟨⟨(R u65 Z232 65),Z1198,(R Z2166 u110 110),Z3328⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),(R (R Z2538 u97 97) u114 114),Z3955⟩,⟨Z700,Z1542,Z2799,Z4048⟩,⟨Z963,(R u109 Z1880 109),(R u63 Z3029 63),Z963⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1023,(R (R Z1983 u55 55) u167 167),(R (R Z3122 u123 123) u128 128)⟩,⟨Z317,Z1231,Z2232,Z3799⟩,⟨(R Z561 u79 79),Z1424,Z2647,(R Z3980 u79 79)⟩,⟨Z788,(R (R Z1654 u95 95) u128 128),(R u119 Z2892 119),Z4103⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),(R u112 Z2045 112),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z387,Z1288,(R u112 Z2266 112),Z3914⟩,⟨Z601,Z1446,Z2700,Z4009⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,(R (R Z2959 u123 123) u125 125),Z4145⟩⟩,⟨⟨(R Z193 u66 66),(R u119 Z1162 119),(R u109 Z2097 109),(R u63 Z3265 63)⟩,⟨(R u65 Z446 65),Z1355,(R u63 Z2402 63),Z3935⟩,⟨(R u109 Z653 109),(R u93 Z1528 93),Z2757,Z4031⟩,⟨Z922,(R u98 Z1827 98),Z2998,Z4166⟩⟩,⟨⟨(R u65 Z239 65),Z1210,(R Z2191 u171 171),Z3495⟩,⟨Z519,Z1394,(R u34 (R u18 Z2561 18) 34),Z3959⟩,⟨(R Z721 u110 110),(R u63 Z1562 63),(R Z2805 u114 114),Z4068⟩,⟨Z967,(R u109 Z1892 109),(R u63 Z3036 63),Z967⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u93 Z1051 93),Z1988,(R u63 Z3135 63)⟩,⟨Z330,(R Z1256 u29 29),(R u112 Z2250 112),Z3868⟩,⟨Z573,Z1428,Z2665,Z3984⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),(R Z2911 u128 128),Z4110⟩⟩,⟨⟨Z146,(R u82 Z1115 82),Z2053,(R (R Z3228 u110 110) u125 125)⟩,⟨Z404,(R u82 Z1316 82),Z2273,Z3918⟩,⟨Z612,(R u93 Z1490 93),(R (R Z2724 u55 55) u181 181),Z4014⟩,⟨(R u82 (R u65 Z862 65) 82),Z1777,(R (R Z2964 u123 123) u125 125),Z4154⟩⟩,⟨⟨(R u1 Z206 1),Z1182,(R u109 Z2109 109),(R u63 Z3271 63)⟩,⟨(R u65 Z452 65),(R Z1366 u155 155),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z3939⟩,⟨Z679,(R u93 Z1533 93),Z2782,Z4036⟩,⟨Z941,(R u98 Z1837 98),(R Z3013 u114 114),Z941⟩⟩,⟨⟨Z281,Z1214,(R Z2196 u171 171),Z3517⟩,⟨Z529,Z1401,(R (R Z2616 u55 55) u179 179),(R Z3963 u79 79)⟩,⟨(R Z746 u143 143),(R u63 Z1573 63),(R u127 (R u119 Z2841 119) 127),Z4075⟩,⟨(R u18 Z974 18),Z1905,Z3085,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u93 Z1064 93),Z2018,Z3192⟩,⟨Z345,Z1265,(R u112 Z2255 112),Z3899⟩,⟨(R Z588 u140 140),Z1433,Z2682,Z3993⟩,⟨(R u112 Z818 112),(R u34 (R Z1729 u2 2) 34),Z2920,Z4116⟩⟩,⟨⟨Z175,Z1129,Z2060,(R u63 Z3236 63)⟩,⟨(R u1 Z421 1),(R u82 Z1325 82),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3922⟩,⟨Z616,(R (R u93 Z1498 93) u125 125),(R u119 Z2730 119),Z4019⟩,⟨(R u82 Z901 82),Z1789,Z2969,Z4158⟩⟩,⟨⟨(R u65 Z221 65),Z1190,(R u98 Z2151 98),Z3321⟩,⟨Z486,Z1375,Z2488,Z3944⟩,⟨Z690,Z1538,Z2789,Z4044⟩,⟨Z952,Z1850,(R u63 Z3019 63),Z952⟩⟩,⟨⟨(R Z298 u66 66),Z1222,Z2211,Z3613⟩,⟨Z542,Z1407,Z2623,(R Z3969 u79 79)⟩,⟨(R Z750 u143 143),(R Z1630 u160 160),(R u127 (R u119 Z2849 119) 127),Z4079⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),(R Z3096 u188 188),(R u82 Z1000 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1011 82),Z1958,(R (R Z3118 u123 123) u128 128)⟩,⟨Z310,Z1227,(R (R Z2222 u111 111) u123 123),Z3644⟩,⟨Z558,Z1414,(R u119 Z2633 119),(R Z3977 u79 79)⟩,⟨Z782,Z1646,(R u119 Z2888 119),Z4097⟩⟩,⟨⟨(R u65 Z125 65),(R Z1100 u150 150),Z2041,(R Z3200 u190 190)⟩,⟨(R Z377 u136 136),Z1277,(R u112 Z2261 112),Z3907⟩,⟨Z597,Z1440,(R Z2696 u114 114),Z4005⟩,⟨(R u112 Z823 112),Z1746,Z2947,Z4122⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1155 u55 55) u151 151),(R u109 Z2091 109),(R u63 Z3243 63)⟩,⟨(R u65 Z440 65),Z1337,Z2349,Z3929⟩,⟨(R (R Z643 u29 29) u45 45),Z1519,(R Z2751 u125 125),Z4028⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),Z2994,Z4163⟩⟩,⟨⟨(R u65 Z233 65),Z1200,Z2170,Z3445⟩,⟨Z513,(R Z1391 u123 123),(R (R Z2539 u97 97) u114 114),Z3956⟩,⟨Z703,Z1546,(R Z2800 u114 114),Z4049⟩,⟨Z964,Z1882,(R u63 Z3030 63),Z964⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1039,(R (R Z1984 u55 55) u167 167),(R Z3123 u128 128)⟩,⟨Z318,Z1235,Z2233,Z3854⟩,⟨(R Z563 u79 79),Z1425,Z2652,Z3981⟩,⟨Z789,(R (R Z1655 u95 95) u128 128),(R u119 Z2895 119),Z4106⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),(R u112 Z2046 112),(R (R Z3225 u125 125) u128 128)⟩,⟨Z388,(R u18 Z1290 18),(R u112 Z2267 112),Z3915⟩,⟨Z607,(R u93 Z1478 93),Z2720,Z4010⟩,⟨(R u18 (R u1 Z836 1) 18),Z1764,(R (R Z2960 u123 123) u125 125),Z4147⟩⟩,⟨⟨Z194,(R u119 Z1168 119),(R u109 Z2102 109),(R u63 Z3266 63)⟩,⟨(R u65 Z447 65),Z1361,(R u112 Z2479 112),Z3936⟩,⟨(R u109 (R u93 Z654 93) 109),(R u93 Z1529 93),Z2767,Z4032⟩,⟨Z934,(R u98 Z1828 98),Z3003,Z4167⟩⟩,⟨⟨Z249,Z1211,(R Z2193 u171 171),Z3496⟩,⟨Z522,Z1395,Z2594,Z3960⟩,⟨(R Z722 u110 110),(R u63 Z1563 63),(R u127 (R u119 Z2834 119) 127),Z4071⟩,⟨Z969,(R u109 Z1893 109),(R u63 Z3037 63),Z969⟩⟩⟩,⟨⟨⟨Z88,(R u93 Z1057 93),(R u119 Z1990 119),Z3177⟩,⟨Z332,(R Z1260 u29 29),Z2252,Z3895⟩,⟨Z574,Z1429,Z2671,Z3987⟩,⟨Z815,(R u34 (R u1 Z1666 1) 34),Z2912,Z4111⟩⟩,⟨⟨Z158,(R u82 Z1119 82),(R u112 Z2054 112),(R u63 Z3232 63)⟩,⟨Z405,(R u82 Z1319 82),(R u109 Z2320 109),(R Z3919 u79 79)⟩,⟨Z613,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R Z2726 u55 55) u181 181),Z4015⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,Z2965,Z4155⟩⟩,⟨⟨(R u1 Z207 1),Z1184,(R Z2114 u97 97),(R u63 Z3273 63)⟩,⟨Z460,(R Z1367 u155 155),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R Z3940 u79 79)⟩,⟨Z680,(R u93 Z1534 93),Z2783,Z4038⟩,⟨Z948,(R u98 Z1839 98),(R Z3015 u114 114),Z948⟩⟩,⟨⟨Z293,Z1215,Z2198,Z3555⟩,⟨Z530,Z1402,(R (R Z2619 u55 55) u179 179),(R Z3964 u79 79)⟩,⟨(R Z747 u143 143),Z1606,(R u127 (R u119 Z2843 119) 127),Z4076⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R Z3092 u188 188),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u93 Z1069 93),Z2021,Z3196⟩,⟨(R Z348 u79 79),(R u93 Z1267 93),(R u112 Z2256 112),Z3900⟩,⟨(R Z590 u140 140),Z1436,Z2690,Z3994⟩,⟨(R u112 Z819 112),(R u98 Z1735 98),(R Z2933 u185 185),Z4118⟩⟩,⟨⟨Z184,Z1135,Z2064,(R u63 Z3237 63)⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3923⟩,⟨Z617,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2736,Z4020⟩,⟨(R u82 Z902 82),Z1790,Z2971,Z4159⟩⟩,⟨⟨(R u65 Z225 65),Z1191,(R u98 Z2152 98),Z3324⟩,⟨Z498,Z1381,Z2499,Z3946⟩,⟨Z691,Z1539,Z2793,Z4045⟩,⟨Z953,Z1852,(R u63 Z3023 63),Z953⟩⟩,⟨⟨Z300,Z1223,(R (R Z2217 u111 111) u123 123),Z3632⟩,⟨Z546,Z1410,(R u119 Z2626 119),(R Z3970 u79 79)⟩,⟨Z777,(R Z1631 u160 160),(R u127 (R u119 Z2850 119) 127),Z4081⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z3111,(R u82 Z1007 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1012 82),(R (R Z1979 u55 55) u167 167),(R (R Z3119 u123 123) u128 128)⟩,⟨Z314,Z1228,Z2223,Z3706⟩,⟨(R Z559 u79 79),Z1421,Z2636,(R Z3978 u79 79)⟩,⟨Z783,Z1649,(R u119 Z2889 119),Z4099⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R u112 Z2042 112),(R Z3201 u190 190)⟩,⟨(R Z378 u136 136),(R u93 Z1280 93),(R u112 Z2262 112),Z3912⟩,⟨Z598,Z1441,(R Z2697 u114 114),Z4006⟩,⟨(R Z824 u79 79),Z1751,Z2948,Z4123⟩⟩,⟨⟨(R Z190 u66 66),Z1156,Z2093,(R u63 Z3246 63)⟩,⟨(R u65 Z441 65),Z1341,(R u63 Z2399 63),Z3932⟩,⟨(R u93 Z650 93),Z1520,Z2753,Z4029⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1796 u97 97),Z2995,Z4164⟩⟩,⟨⟨(R u65 Z237 65),Z1201,Z2175,Z3488⟩,⟨Z517,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3957⟩,⟨Z718,Z1552,(R Z2801 u114 114),Z4065⟩,⟨Z965,(R u109 Z1886 109),(R u63 Z3031 63),Z965⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1044 u29 29),Z1985,(R u63 Z3125 63)⟩,⟨Z320,Z1239,Z2239,Z3857⟩,⟨(R Z564 u79 79),Z1426,Z2653,Z3982⟩,⟨Z791,(R (R Z1656 u95 95) u128 128),Z2897,Z4108⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1113 82),(R u112 Z2051 112),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨Z402,(R u18 Z1297 18),(R u112 Z2268 112),Z3916⟩,⟨Z610,(R u93 Z1479 93),(R (R Z2721 u55 55) u181 181),Z4011⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,(R (R Z2961 u123 123) u125 125),Z4151⟩⟩,⟨⟨(R u1 Z199 1),(R u119 Z1171 119),(R u109 Z2103 109),(R u63 Z3268 63)⟩,⟨(R u65 Z449 65),(R Z1363 u155 155),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z3937⟩,⟨(R u109 (R u93 Z663 93) 109),(R u93 Z1530 93),Z2768,Z4033⟩,⟨Z935,(R u98 Z1829 98),Z3004,Z935⟩⟩,⟨⟨Z261,Z1212,(R Z2194 u171 171),Z3500⟩,⟨Z524,Z1399,Z2614,(R Z3961 u79 79)⟩,⟨(R Z723 u110 110),(R u63 Z1571 63),(R u127 (R u119 Z2837 119) 127),Z4073⟩,⟨Z970,(R u109 Z1898 109),Z3042,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u93 Z1058 93),(R Z2006 u111 111),Z3187⟩,⟨Z333,(R u93 Z1262 93),Z2253,Z3896⟩,⟨Z585,Z1430,Z2678,Z3988⟩,⟨(R u112 Z816 112),(R u34 (R u1 Z1668 1) 34),Z2917,Z4112⟩⟩,⟨⟨Z159,(R u82 Z1120 82),(R u112 Z2055 112),(R u63 Z3233 63)⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3920⟩,⟨Z614,(R (R (R u93 Z1496 93) u95 95) u125 125),(R u119 Z2727 119),Z4016⟩,⟨(R u82 (R u65 Z866 65) 82),Z1780,Z2966,Z4156⟩⟩,⟨⟨(R u1 Z211 1),Z1185,(R u34 Z2119 34),Z3317⟩,⟨Z471,Z1369,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3942⟩,⟨Z681,(R u93 Z1535 93),Z2787,Z4039⟩,⟨Z949,(R u98 Z1840 98),(R Z3016 u114 114),Z949⟩⟩,⟨⟨(R Z294 u66 66),Z1216,Z2200,Z3559⟩,⟨Z531,Z1404,(R (R Z2620 u55 55) u179 179),(R Z3966 u79 79)⟩,⟨(R Z748 u143 143),(R Z1628 u160 160),(R u127 (R u119 Z2846 119) 127),Z4077⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),(R Z3093 u188 188),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1072,Z2027,Z3197⟩,⟨(R Z350 u79 79),(R u93 Z1268 93),Z2257,Z3901⟩,⟨(R Z591 u140 140),Z1437,Z2691,Z3995⟩,⟨Z820,(R u98 Z1736 98),(R Z2934 u185 185),Z4119⟩⟩,⟨⟨Z185,(R (R Z1151 u55 55) u151 151),Z2067,(R u63 Z3239 63)⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3925⟩,⟨Z618,Z1500,(R u119 Z2738 119),Z4022⟩,⟨(R u82 Z903 82),Z1792,Z2972,Z4160⟩⟩,⟨⟨(R u65 Z226 65),Z1192,(R u98 Z2157 98),Z3325⟩,⟨(R Z509 u66 66),(R Z1388 u95 95),Z2525,Z3949⟩,⟨(R Z694 u142 142),Z1540,Z2794,Z4046⟩,⟨Z960,Z1855,(R u63 Z3024 63),Z960⟩⟩,⟨⟨Z307,Z1224,(R Z2218 u111 111),Z3633⟩,⟨Z547,Z1411,(R u119 Z2627 119),(R Z3973 u79 79)⟩,⟨Z778,(R Z1632 u160 160),(R u127 (R u119 Z2852 119) 127),Z4091⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),Z3112,(R u82 Z1008 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
