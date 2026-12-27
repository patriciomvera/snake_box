import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7047028745) (lf 3195173) (lf 9518817198302440800262)) (node (lf 10403111059) (lf 14832803989) (lf 3424633) (lf 10403111059)) (node (lf 319523) (lf 9298167940976811278492) (lf 138548935098396) (lf 319523)) (node (lf 63225878470707) (lf 7584194665) (lf 15033172035) (lf 63225878470707))) (node (node (lf 11208417415) (lf 129206509461643) (lf 3473723) (lf 11208417415)) (node (lf 10268893331) (lf 66526963769369) (lf 10939924496) (lf 10268893331)) (node (lf 56628003282983) (lf 106994141352965631956762658) (lf 16107462768) (lf 56628003282983)) (node (lf 1474712) (lf 138554908639412) (lf 15369617486) (lf 1474712))) (node (node (lf 13624369291) (lf 5302181903) (lf 3359067) (lf 13624369291)) (node (lf 50031738707987) (lf 121510733439131) (lf 10939990040) (lf 50031738707987)) (node (lf 129205167022219) (lf 66528037642343) (lf 131953073193006) (lf 129205167022219)) (node (lf 4228309039) (lf 139104597410012) (lf 15369764960) (lf 4228309039))) (node (node (lf 13892706443) (lf 7584096273) (lf 3457383) (lf 13892706443)) (node (lf 86321998758028) (lf 53332555702301) (lf 10940022812) (lf 86321998758028)) (node (lf 1360121175480811534) (lf 1941613) (lf 983094) (lf 1360121175480811534)) (node (lf 1745101) (lf 3195139) (lf 16913309820) (lf 1745101)))) (node (node (node (lf 1597575) (lf 15638143177) (lf 3408175) (lf 1597575)) (node (lf 14161240211) (lf 14564253847) (lf 3375485) (lf 14161240211)) (node (lf 1368227) (lf 6510338127) (lf 1335350) (lf 1368227)) (node (lf 4094074931) (lf 64329148424243) (lf 835651) (lf 4094074931))) (node (node (lf 109960827576454) (lf 8634058123378647646346) (lf 3178821) (lf 109960827576454)) (node (lf 1237139) (lf 15101272217) (lf 13087408144) (lf 1237139)) (node (lf 56628003266567) (lf 893029) (lf 16912769148) (lf 56628003266567)) (node (lf 11584834534455803985946) (lf 1693423836756607080) (lf 13825359950) (lf 11584834534455803985946))) (node (node (lf 918828891648401546) (lf 13893189774) (lf 3244381) (lf 918828891648401546)) (node (lf 12550643867) (lf 120960977617050) (lf 13087473688) (lf 12550643867)) (node (lf 8633913991695749628042) (lf 66528037642281) (lf 12482723894) (lf 8633913991695749628042)) (node (lf 811075) (lf 1056863) (lf 15033319520) (lf 811075))) (node (node (lf 13892968591) (lf 12470404363979179180050) (lf 3309933) (lf 13892968591)) (node (lf 10335993998) (lf 123709890977997) (lf 10469531676) (lf 10335993998)) (node (lf 96218677297294) (lf 68727060930605) (lf 119859250413626) (lf 96218677297294)) (node (lf 1630279) (lf 3416479) (lf 983142) (lf 1630279)))) (node (node (node (lf 1335443) (lf 58829979607051) (lf 3359031) (lf 1335443)) (node (lf 117108525670547) (lf 1728663) (lf 3383707) (lf 117108525670547)) (node (lf 10773348927599370633250) (lf 106390194929471084095537184) (lf 13825761358) (lf 10773348927599370633250)) (node (lf 16443154611) (lf 1666395090623021106) (lf 16107724912) (lf 16443154611))) (node (node (lf 5033517067) (lf 761933) (lf 3293509) (lf 5033517067)) (node (lf 10330573015638421454868) (lf 1008925627771322520) (lf 15369109520) (lf 10330573015638421454868)) (node (lf 32438747504683) (lf 1941733) (lf 13087653934) (lf 32438747504683)) (node (lf 12550815914) (lf 68727329366109) (lf 15369715802) (lf 12550815914))) (node (node (lf 9961593089371192508422) (lf 7583948877) (lf 3440993) (lf 9961593089371192508422)) (node (lf 12550627467) (lf 53332555817045) (lf 15369175064) (lf 12550627467)) (node (lf 7315365933) (lf 1630362445917470762) (lf 14630469686) (lf 7315365933)) (node (lf 1859779) (lf 8658067577) (lf 1876070) (lf 1859779))) (node (node (lf 79724123619464) (lf 981901281160872082) (lf 3482023) (lf 79724123619464)) (node (lf 1228942) (lf 139103053766813) (lf 123155772080156) (lf 1228942)) (node (lf 1417361) (lf 139104127639757) (lf 12483084346) (lf 1417361)) (node (lf 113812943986823) (lf 3383707) (lf 15704457322) (lf 113812943986823)))) (node (node (node (lf 2617368583) (lf 129206509478091) (lf 3522871) (lf 2617368583)) (node (lf 1237015) (lf 66526963769429) (lf 3506559) (lf 1237015)) (node (lf 1876141) (lf 1843416) (lf 1876131) (lf 1876141)) (node (lf 1396149973036711958) (lf 68727597867093) (lf 1597560) (lf 1396149973036711958))) (node (node (lf 10403045515) (lf 15906611405) (lf 3342667) (lf 10403045515)) (node (lf 14563877013) (lf 12765570287955625001034) (lf 9664610320) (lf 14563877013)) (node (lf 58827831861259) (lf 1612345848116297766) (lf 11677769774) (lf 58827831861259)) (node (lf 68723570860061) (lf 14020102025498824900668) (lf 14630666330) (lf 68723570860061))) (node (node (lf 113809185431687) (lf 7583948817) (lf 3309923) (lf 113809185431687)) (node (lf 1286173) (lf 68725718605853) (lf 10201481240) (lf 1286173)) (node (lf 1941677) (lf 129758144512170) (lf 835638) (lf 1941677)) (node (lf 1745091) (lf 8658034785) (lf 16108003440) (lf 1745091))) (node (node (lf 5570256915) (lf 14832804051) (lf 3309941) (lf 5570256915)) (node (lf 53328528777233) (lf 139103322218653) (lf 128653330300956) (lf 53328528777233)) (node (lf 1466419) (lf 8855504637150434525356) (lf 12483231802) (lf 1466419)) (node (lf 1646665) (lf 3277077) (lf 138554572243056) (lf 1646665))))) (node (node (node (node (lf 1138823) (lf 14564270279) (lf 3309861) (lf 1138823)) (node (lf 12013723795) (lf 9003002018649834406036) (lf 3449251) (lf 12013723795)) (node (lf 352291) (lf 9298154428528259072156) (lf 11677319203) (lf 352291)) (node (lf 63225878437907) (lf 1657395039200706664) (lf 15033983072) (lf 63225878437907))) (node (node (lf 13355901063) (lf 129207314768011) (lf 3522875) (lf 13355901063)) (node (lf 10268893319) (lf 15101272277) (lf 95667175669776) (lf 10268893319)) (node (lf 56628540153895) (lf 125359560868002) (lf 933923) (lf 56628540153895)) (node (lf 1531963) (lf 134705476960436) (lf 13825261646) (lf 1531963))) (node (node (lf 13624500363) (lf 12322848423038629232654) (lf 3391835) (lf 13624500363)) (node (lf 50031738707979) (lf 121510733373595) (lf 95667712540696) (lf 50031738707979)) (node (lf 6862972516324592599178) (lf 66527500755017) (lf 11677876270) (lf 6862972516324592599178)) (node (lf 581699) (lf 16980541676) (lf 15033221216) (lf 581699))) (node (node (lf 113811198697611) (lf 1728595) (lf 3359083) (lf 113811198697611)) (node (lf 120956816408716) (lf 68725987057693) (lf 95667980976156) (lf 120956816408716)) (node (lf 1360121175480778766) (lf 68727060930667) (lf 16912449590) (lf 1360121175480778766)) (node (lf 1876173) (lf 3293443) (lf 15704342630) (lf 1876173)))) (node (node (node (lf 1204363) (lf 1663051) (lf 3440943) (lf 1204363)) (node (lf 7748434236364146507923) (lf 1777815) (lf 3391869) (lf 7748434236364146507923)) (node (lf 1400995) (lf 6376087631) (lf 12483584058) (lf 1400995)) (node (lf 7852171315) (lf 1666395641519816786) (lf 1597542) (lf 7852171315))) (node (node (lf 109961364447366) (lf 1679437) (lf 3195205) (lf 109961364447366)) (node (lf 1237127) (lf 14564270233) (lf 113259361976336) (lf 1237127)) (node (lf 11208507526) (lf 958565) (lf 11677384750) (lf 11208507526)) (node (lf 11584834533905444192282) (lf 1693423836756607064) (lf 13825409102) (lf 11584834533905444192282))) (node (node (lf 1171471) (lf 13893157006) (lf 3318163) (lf 1171471)) (node (lf 14698127515) (lf 120960977551514) (lf 113259898847256) (lf 14698127515)) (node (lf 1417261) (lf 15638233288) (lf 548918) (lf 1417261)) (node (lf 1630403) (lf 1056831) (lf 15033368672) (lf 1630403))) (node (node (lf 7600842263877932630150) (lf 12470512450370236071954) (lf 3285391) (lf 7600842263877932630150)) (node (lf 10335993998) (lf 139103322218715) (lf 13087506460) (lf 10335993998)) (node (lf 1433773) (lf 110016382146554406048989228) (lf 123157785346106) (lf 1433773)) (node (lf 56630151012359) (lf 3449251) (lf 16912449638) (lf 56630151012359)))) (node (node (node (lf 1597587) (lf 99739700883462732043010058) (lf 3408183) (lf 1597587)) (node (lf 99516339658901) (lf 1630359) (lf 3408255) (lf 99516339658901)) (node (lf 1417379) (lf 15101296856) (lf 14631067738) (lf 1417379)) (node (lf 1482901) (lf 2007157) (lf 933955) (lf 1482901))) (node (node (lf 80396297311661228071944203) (lf 893005) (lf 3342661) (lf 80396297311661228071944203)) (node (lf 10330573015638421454856) (lf 1794139) (lf 9664512016) (lf 10330573015638421454856)) (node (lf 58827831877675) (lf 2007269) (lf 113261375242286) (lf 58827831877675)) (node (lf 12550815898) (lf 68727329366077) (lf 14630568026) (lf 12550815898))) (node (node (lf 9731956875) (lf 6510207049) (lf 3490145) (lf 9731956875)) (node (lf 14698111115) (lf 53332555817037) (lf 10201382936) (lf 14698111115)) (node (lf 1417387) (lf 1630362445917274154) (lf 15033172022) (lf 1417387)) (node (lf 11953940565911115726914) (lf 8658067569) (lf 15704342629) (lf 11953940565911115726914))) (node (node (lf 1204243) (lf 5973385299) (lf 3359091) (lf 1204243)) (node (lf 10335993998) (lf 139103322218709) (lf 10469810204) (lf 10335993998)) (node (lf 1974445) (lf 139104127639725) (lf 128655343566906) (lf 1974445)) (node (lf 13490512007) (lf 3490059) (lf 138554169589866) (lf 13490512007)))) (node (node (node (lf 4765048839) (lf 129207314784459) (lf 3359035) (lf 4765048839)) (node (lf 30238247673875) (lf 53332287332377) (lf 3539327) (lf 30238247673875)) (node (lf 1876149) (lf 15101296856) (lf 1335398) (lf 1876149)) (node (lf 1396149973036613654) (lf 68727597867061) (lf 16913031292) (lf 1396149973036613654))) (node (node (lf 11476787339) (lf 1695823) (lf 3457359) (lf 11476787339)) (node (lf 972861642219094152) (lf 12765570287955625000986) (lf 9664659472) (lf 972861642219094152)) (node (lf 102816082649227) (lf 1612345848116068390) (lf 15369355310) (lf 102816082649227)) (node (lf 68723570745373) (lf 14020102025498824769596) (lf 14630715482) (lf 68723570745373))) (node (node (lf 11745239183) (lf 7584096333) (lf 3359079) (lf 11745239183)) (node (lf 51131384602653) (lf 68725987057749) (lf 10201530392) (lf 51131384602653)) (node (lf 1433647) (lf 1062978719843958954) (lf 15704342582) (lf 1433647)) (node (lf 1679561) (lf 8657969249) (lf 933989) (lf 1679561))) (node (node (lf 5570453523) (lf 14832836821) (lf 3252619) (lf 5570453523)) (node (lf 53328528744465) (lf 139103053717661) (lf 131951865233436) (lf 53328528744465)) (node (lf 32439284441139) (lf 9298226494919463764140) (lf 138550948364346) (lf 32439284441139)) (node (lf 598087) (lf 3375385) (lf 983154) (lf 598087))))) (node (node (node (node (lf 1204359) (lf 15638012103) (lf 3326245) (lf 1204359)) (node (lf 14161207443) (lf 1777875) (lf 3187075) (lf 14161207443)) (node (lf 417827) (lf 9298167940976408625308) (lf 11678277678) (lf 417827)) (node (lf 98968060313746) (lf 16175169768) (lf 1597541) (lf 98968060313746))) (node (node (lf 13356032135) (lf 8043708269824413548682) (lf 3350935) (lf 13356032135)) (node (lf 1253527) (lf 14564368537) (lf 9664118800) (lf 1253527)) (node (lf 30239724199943) (lf 827491) (lf 1335410) (lf 30239724199943)) (node (lf 11584834534455804051498) (lf 66528306077785) (lf 128656685744206) (lf 11584834534455804051498))) (node (node (lf 9887797121271134814221) (lf 113813078204559) (lf 3473755) (lf 9887797121271134814221)) (node (lf 10537361555) (lf 120410684874907) (lf 10200989720) (lf 10537361555)) (node (lf 8633859947400709554314) (lf 66527500754985) (lf 11677925422) (lf 8633859947400709554314)) (node (lf 614467) (lf 16980541660) (lf 128657893703776) (lf 614467))) (node (node (lf 11745222791) (lf 63228026200147) (lf 3391851) (lf 11745222791)) (node (lf 120956816359564) (lf 105181121517887267174711324) (lf 10469425180) (lf 120956816359564)) (node (lf 11142112669538808283150) (lf 59930564993069) (lf 13087752250) (lf 11142112669538808283150)) (node (lf 1876181) (lf 3326211) (lf 16107044966) (lf 1876181)))) (node (node (node (lf 1335435) (lf 58829979639883) (lf 3457327) (lf 1335435)) (node (lf 10182981059645553156114) (lf 1728711) (lf 3416479) (lf 10182981059645553156114)) (node (lf 1466531) (lf 1843297) (lf 1597475) (lf 1466531)) (node (lf 7852236853) (lf 1666395641519816754) (lf 15705071722) (lf 7852236853))) (node (node (lf 5033287691) (lf 630859) (lf 3227973) (lf 5033287691)) (node (lf 1253401) (lf 123709622493337) (lf 119856431841296) (lf 1253401)) (node (lf 7046766601) (lf 1876195) (lf 102266258800686) (lf 7046766601)) (node (lf 102816351084699) (lf 1693423836756508760) (lf 138552290541646) (lf 102816351084699))) (node (node (lf 25839664226315) (lf 113813011087502) (lf 3375457) (lf 25839664226315)) (node (lf 12550627475) (lf 120410617757850) (lf 119856968712216) (lf 12550627475)) (node (lf 7315234859) (lf 1925227) (lf 1597494) (lf 7315234859)) (node (lf 1663171) (lf 778303) (lf 138553498501216) (lf 1663171))) (node (node (lf 1187857) (lf 14295916691) (lf 3375473) (lf 1187857)) (node (lf 1261718) (lf 139103053766869) (lf 113260167282716) (lf 1261718)) (node (lf 1433745) (lf 139104396091627) (lf 12483076154) (lf 1433745)) (node (lf 12027628456416746422278) (lf 3482023) (lf 131957099724906) (lf 12027628456416746422278)))) (node (node (node (lf 873787397950750854) (lf 99740291179273090748661770) (lf 3424567) (lf 873787397950750854)) (node (lf 954862087250813074) (lf 118761350283414) (lf 3441023) (lf 954862087250813074)) (node (lf 1482915) (lf 15101296856) (lf 15033720928) (lf 1482915)) (node (lf 2007221) (lf 68727597867123) (lf 1597554) (lf 2007221))) (node (node (lf 9597722763) (lf 14832738507) (lf 3211591) (lf 9597722763)) (node (lf 10268893333) (lf 51133398278219) (lf 128652524994576) (lf 10268893333)) (node (lf 32438747488267) (lf 57731273252903) (lf 119858445107246) (lf 32438747488267)) (node (lf 12550750362) (lf 68727329235005) (lf 128657491050586) (lf 12550750362))) (node (node (lf 113809185431691) (lf 7584096335) (lf 3514795) (lf 113809185431691)) (node (lf 14698373275) (lf 68725987057755) (lf 128653061865496) (lf 14698373275)) (node (lf 15906218155) (lf 1630361895557480490) (lf 827446) (lf 15906218155)) (node (lf 1646787) (lf 8658067553) (lf 15705350250) (lf 1646787))) (node (node (lf 5570224147) (lf 7852433491) (lf 3391859) (lf 5570224147)) (node (lf 18143888220177) (lf 139103322218701) (lf 15369207836) (lf 18143888220177)) (node (lf 1974417) (lf 139104396091597) (lf 131953878499386) (lf 1974417)) (node (lf 13893165191) (lf 3326221) (lf 16107061360) (lf 13893165191)))) (node (node (node (lf 10134610055) (lf 129207314800843) (lf 3391803) (lf 10134610055)) (node (lf 30238247673863) (lf 66526963769417) (lf 83572547584016) (lf 30238247673863)) (node (lf 125356406571170) (lf 63229100089443) (lf 15704342563) (lf 125356406571170)) (node (lf 11437260579116744491030) (lf 112434676543674628493180980) (lf 119860592590926) (lf 11437260579116744491030))) (node (node (lf 13624270987) (lf 5302214727) (lf 3162451) (lf 13624270987)) (node (lf 1269787) (lf 12765570287955624935450) (lf 138548129792016) (lf 1269787)) (node (lf 129205167055019) (lf 1612345298024710182) (lf 11677777966) (lf 129205167055019)) (node (lf 4228341815) (lf 14020102025498287898684) (lf 138553095848026) (lf 4228341815))) (node (node (lf 13892722831) (lf 7584096329) (lf 3408231) (lf 13892722831)) (node (lf 121506572230805) (lf 53332555767837) (lf 138548666662936) (lf 121506572230805)) (node (lf 25841409253391) (lf 129758144315562) (lf 16107044918) (lf 25841409253391)) (node (lf 1745097) (lf 3162371) (lf 1876082) (lf 1745097))) (node (node (lf 10134659219) (lf 16443449557) (lf 3375481) (lf 10134659219)) (node (lf 1297089471455658000) (lf 139103053652125) (lf 10469916700) (lf 1297089471455658000)) (node (lf 63225878454323) (lf 9298240007367613317292) (lf 13826023502) (lf 63225878454323)) (node (lf 729161) (lf 3178785) (lf 16912449650) (lf 729161))))) (node (node (node (node (lf 1335431) (lf 13490512009) (lf 3359023) (lf 1335431)) (node (lf 12013756563) (lf 1777863) (lf 3219847) (lf 12013756563)) (node (lf 811043) (lf 6510338139) (lf 442403) (lf 811043)) (node (lf 1482805) (lf 64329148555347) (lf 1876163) (lf 1482805))) (node (node (lf 110511187435657) (lf 8634004080183119200394) (lf 3547567) (lf 110511187435657)) (node (lf 10268893319) (lf 15101272265) (lf 102264245534736) (lf 10268893319)) (node (lf 56628540203047) (lf 860261) (lf 1335416) (lf 56628540203047)) (node (lf 11584834534455804051482) (lf 13872528070710125199448) (lf 131955220676686) (lf 11584834534455804051482))) (node (node (lf 86321394720907) (lf 13893189830) (lf 3490139) (lf 86321394720907)) (node (lf 10537361547) (lf 120960977617098) (lf 102264782405656) (lf 10537361547)) (node (lf 8633913990596238000266) (lf 66528037642313) (lf 138550143057966) (lf 8633913990596238000266)) (node (lf 680003) (lf 16980476124) (lf 131956428636256) (lf 680003))) (node (node (lf 13892706439) (lf 63228026183699) (lf 3457387) (lf 13892706439)) (node (lf 10403111055) (lf 123709890978005) (lf 102265050841116) (lf 10403111055)) (node (lf 11745452175) (lf 68727060930637) (lf 113262180548666) (lf 11745452175)) (node (lf 1026937276964864194) (lf 3350935) (lf 933990) (lf 1026937276964864194)))) (node (node (node (lf 1597579) (lf 50033081278475) (lf 3522863) (lf 1597579)) (node (lf 86321931657363) (lf 14161600663) (lf 3359103) (lf 86321931657363)) (node (lf 1859747) (lf 6510321753) (lf 1597603) (lf 1859747)) (node (lf 1482931) (lf 1666395641519685682) (lf 16107044931) (lf 1482931))) (node (node (lf 2885902347) (lf 7315497035) (lf 3260741) (lf 2885902347)) (node (lf 48930482233367) (lf 123709622395033) (lf 123154966773776) (lf 48930482233367)) (node (lf 1400875) (lf 1908965) (lf 11677491246) (lf 1400875)) (node (lf 102816283967642) (lf 2072701) (lf 123159932829786) (lf 102816283967642))) (node (node (lf 43433863553039) (lf 6510207053) (lf 3408225) (lf 43433863553039)) (node (lf 14698111123) (lf 1810525) (lf 123155503644696) (lf 14698111123)) (node (lf 4094009357) (lf 1630362445917470794) (lf 13825065014) (lf 4094009357)) (node (lf 1728707) (lf 210015311609918) (lf 835685) (lf 1728707))) (node (node (lf 9731956877) (lf 14698569875) (lf 3441009) (lf 9731956877)) (node (lf 1261710) (lf 139103053766861) (lf 119857237147676) (lf 1261710)) (node (lf 1974447) (lf 132507057873101) (lf 15369453626) (lf 1974447)) (node (lf 13893181639) (lf 3547567) (lf 15704408170) (lf 13893181639)))) (node (node (node (lf 1543626759) (lf 120410416455883) (lf 3473719) (lf 1543626759)) (node (lf 954862087519248530) (lf 1777753) (lf 3473791) (lf 954862087519248530)) (node (lf 1482925) (lf 1843420) (lf 1335397) (lf 1482925)) (node (lf 1396149973036711974) (lf 66528306159669) (lf 983107) (lf 1396149973036711974))) (node (node (lf 10403029131) (lf 15906480331) (lf 3162443) (lf 10403029131)) (node (lf 14563877015) (lf 50033349713947) (lf 131951059927056) (lf 14563877015)) (node (lf 58827831894059) (lf 1612345848116297798) (lf 123156980039726) (lf 58827831894059)) (node (lf 102816283967642) (lf 14020102025498824900700) (lf 131956025983066) (lf 102816283967642))) (node (node (lf 9731956871) (lf 6510206993) (lf 3162467) (lf 9731956871)) (node (lf 8043618171440365453450) (lf 53332555816989) (lf 131951596797976) (lf 8043618171440365453450)) (node (lf 1417357) (lf 129758144512202) (lf 1876022) (lf 1417357)) (node (lf 1679555) (lf 8658034801) (lf 16107044965) (lf 1679555))) (node (node (lf 3422773267) (lf 7852499029) (lf 3424627) (lf 3422773267)) (node (lf 53328528777241) (lf 123709890863261) (lf 10469818396) (lf 53328528777241)) (node (lf 131953073684624) (lf 139104396091565) (lf 12483182650) (lf 131953073684624)) (node (lf 927851487757353094) (lf 3211535) (lf 16107110512) (lf 927851487757353094)))) (node (node (node (lf 13355835527) (lf 120410416439435) (lf 3440955) (lf 13355835527)) (node (lf 10268893331) (lf 53332287234073) (lf 85771570872336) (lf 10268893331)) (node (lf 30239724216359) (lf 106993846205060452603936802) (lf 15704809578) (lf 30239724216359)) (node (lf 1482905) (lf 112434676557187076642734132) (lf 123159127523406) (lf 1482905))) (node (node (lf 11476885643) (lf 5302214671) (lf 3277139) (lf 11476885643)) (node (lf 50031738724379) (lf 121510733439179) (lf 85772107743256) (lf 50031738724379)) (node (lf 129204361715851) (lf 1908841) (lf 128654538260526) (lf 129204361715851)) (node (lf 4228341807) (lf 139104664527069) (lf 15033213024) (lf 4228341807))) (node (node (lf 11745222795) (lf 6510157841) (lf 3424615) (lf 11745222795)) (node (lf 121506572230797) (lf 68725987057741) (lf 10469269532) (lf 121506572230797)) (node (lf 1360121175480811558) (lf 129207784521898) (lf 933942) (lf 1360121175480811558)) (node (lf 1876169) (lf 3187075) (lf 1876088) (lf 1876169))) (node (node (lf 10403094675) (lf 16443482325) (lf 3408249) (lf 10403094675)) (node (lf 1335331) (lf 9298167940976811344028) (lf 10469965852) (lf 1335331)) (node (lf 32439284424723) (lf 1974385) (lf 14631329882) (lf 32439284424723)) (node (lf 598025) (lf 3178789) (lf 16912449656) (lf 598025))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102a22dc49108b5 0xec12446018906 0x170c1a085ca8c07 0x181e24184808c0b) (w 0x11be240848308dd 0x1142155c2ab03cd 0xe9a240c4810906 0x123c1e746098682)) (q (w 0x1244247460b87e2 0x18361e7844d091f 0x106a22dc45b08f9 0x112c201460f8922) (w 0x18460e981110862 0x11f2309c3ed08c1 0x18241e7848f891e 0x185e10e82c68c2b))) (q (q (w 0x18660e681d106ad 0x186e00e803d0029 0x92230ec49108d9 0x49c0af461f8072) (w 0x16dc16b84fa8c43 0x126624c83ce8c47 0x1896078808101dd 0x582313c0a301e1)) (q (w 0x11bc1c14629826e 0xf441b18341075a 0x18ae0aa83c288df 0xc5a316c36d0709) (w 0xdb41ab462f85d6 0x18ce0cf811c8c63 0x3c231ac2af0631 0x2940764637814a)))) (q (q (q (w 0x18ee03480ee8c73 0x18f615480a50175 0x18fe29580690a9d 0x114a320c3f10911) (w 0x11c421d445388aa 0x113424884408877 0x190e246841c8883 0x19162bf85130029)) (q (w 0x191e294859b0029 0x192628a85830029 0x192e2b2850b0029 0x52326c0c5018e) (w 0x12541e7464f84de 0x194617a8316892b 0xc6415782ad03ce 0xbd417981e68ca7))) (q (q (w 0x195e0ac83c68cab 0x1672152c2a50555 0x1672155c53500d2 0x103232cc64500c2) (w 0x1842cf43ed87da 0x1a429b465b8c92 0x193c166465d8b3e 0x146628c80148c9f)) (q (w 0x33c32fc0d30029 0x7340e782c68cc3 0x170418385b08cc7 0x173418385bc8ccb) (w 0x153428480148ccf 0x19ae23884968cd3 0x58c206c3cf081a 0x103e1f7840e8cdb))))) (q (q (q (q (w 0x122a337c2ef03cd 0x1a40794671891a 0x19d603080ee8ce7 0x5ac08e467781a2) (w 0x7040b5852c8cf3 0x142c2b785490c66 0x19f621481d28cf7 0x19fe085810d0361)) (q (w 0x1a0619883330785 0x47233fc67f0c66 0x19fc341c5e10a52 0xf9c202467f833e) (w 0x17c07743e78222 0x1a1604f80ec880b 0x54c0d84687819a 0x14dc09d86488d13))) (q (q (w 0x18402f85328d17 0x34406686448d1b 0x33400a468f81aa 0x33c076469181a2) (w 0x110e24684428d27 0xc5a34ac6550625 0xf442e546978caa 0xf6c2e5469987aa)) (q (w 0xf642b043db87ae 0x19e429b469b8aa6 0x105233cc5150b82 0x8d40f346018c02) (w 0x1a7618b8247039a 0x5219dc3410675 0x5234fc5050a62 0x17a2350c57d0a22)))) (q (q (q (w 0x17da351c5c307b2 0xf6e1ed85c707b2 0x13c42e682d90b5d 0x11f424884628d4b) (w 0x28c04f865e8923 0x6a2353c0f101de 0x682354c1b9026e 0x120c23b46ab822e)) (q (w 0x171c0b785368d5b 0xea40cb8605024e 0xfc41f4847d0826 0xf241c6847308ea) (w 0x17142e1831d079a 0x1abe2e585cd072a 0xd441c1861d08c5 0x5bc2e383630c0a))) (q (q (w 0x6c4097803f028a 0x171428a83c90366 0x17142e1831d0d56 0x6042b581790b9a) (w 0x118e2a985c90d5e 0x15ac23186890c65 0x145435781790302 0x118e2e485530b82)) (q (w 0x89a302c1f50495 0xb24166861d846a 0x56c15580690d13 0x1ac601d80ee8d5f) (w 0x1ace0e581cf0529 0x1ad62db82610959 0x1ade0e581cd048d 0x3b235cc0670029)))))) (q (q (q (q (q (w 0x49c2d946bb8152 0xa9414a46bd8aa2 0xa3416646bf848a 0x190423946c1848e) (w 0x6040dc838d0776 0x7d412646418792 0xb3406583048d87 0x73c0eb81d90cc6)) (q (w 0xb8c32041d9839a 0x354065850b09c2 0x6841ca831d0c72 0x142428d851f0a4a) (w 0x19640ec8015022a 0x1842318309060e 0x9ec14a46c580ce 0xb2410b8245060a))) (q (q (w 0x2a4067826f059a 0x15a406680ec842f 0xe5418e82e30c82 0x15442d985b909de) (w 0x118c18382170b6a 0x3b210bc6c50152 0x1b140548217018a 0x91623e83ac842f)) (q (w 0xb34164803b0c39 0x98c2b380d5036e 0xe341c581790302 0x5cc31943058afa) (w 0xa841a084cb0b4e 0xfc423e83ab0752 0xe5418e830508e6 0x16942a785a30b52)))) (q (q (q (w 0x85c288859d0b42 0x118c18483070792 0x159c06a80ee842f 0xfc4239838d0302) (w 0x132c15083ab08fa 0x16a41ca831d0d4e 0x16742d2854f0b46 0xc1c1e4857d0a22)) (q (w 0x2a400a43058612 0x87c319c0ab0c3b 0xdea320c2cd01e6 0x8c12546a78662) (w 0x20406980150047 0xc14362c0f101de 0xc1623181d9042e 0x197a363c1150341))) (q (q (w 0x3c407780810156 0x1b260c781b28cbf 0xc12365c67108fd 0xc1610b86370d8e) (w 0x3c407780ab0d1d 0x11cc1c681810ad2 0xa841d5847d07e2 0xc741ca8637099a)) (q (w 0x16d42a885b30b72 0xc1c1e48217060a 0x166c32f421788c6 0x2a434943058a52) (w 0x18403386470a53 0x85c33385ad060a 0x5210bc4630612 0xc1603080670a52))))) (q (q (q (q (w 0x190607982910c81 0x16ac2dd83050d89 0xc2410b85270b32 0x65a10bc463060e) (w 0x60409b81650c02 0xc2c2d74463879a 0x12141ee46018b3e 0x44400083ff0d8b)) (q (w 0x1b3615083aa8d8f 0x10541f5840b02c5 0x123423a440b832e 0x33c1378688882b) (w 0x17c03285af0c92 0x197429b823b0616 0x9bc357465d8b06 0x14cc03286a1019e))) (q (q (w 0xe12344c68d0556 0x15f434446af86c2 0x1b3e00e80ec8d13 0xf761ef83dd0001) (w 0x3ba10fc21f0491 0x190c22e43df8196 0x1b461ca838e88bb 0x51a369c0cf0c91)) (q (w 0x84078414782a6 0x1b5e24684088dab 0x5a20a3c14702d1 0x51c36cc1090216) (w 0x15e409b8544828f 0x172418485a88db7 0x154c184854e8dbb 0x172c18485aa8dbf)))) (q (q (q (w 0x16b418485cc8dc3 0x1b9602182cc8dc7 0x180418383090b39 0x180614b83aa8b3b) (w 0x1b9e1e681810355 0x108a374c12702c9 0xe541dd43ef87de 0xb8c0dc86e10847)) (q (w 0x5436186e309da 0xf240ec80cf0196 0x6e427746eb8612 0xd8432283b9018a) (w 0x16ec1ab81f5072a 0x16742bf8323049a 0xf2437586650cce 0xeea1dcc307042e))) (q (q (w 0x1bae1e482e30372 0x1914376c0ab01e1 0xe5437584ef018a 0x122418386670b76) (w 0x1b82377c41b07e2 0x1b8c27686eb072a 0xee4377821d0196 0x42c1848217007e)) (q (w 0x3bc20d83f10912 0xaac37485b28773 0x193a377c04b079a 0x3b2327c21d00ce) (w 0x6041e681990132 0x104e20e83e90826 0x5403280670a65 0xec0858413019e))))))) (q (q (q (q (q (q (w 0x10241dc86ef03b2 0xc24097841d07d2 0x8741ab4413860e 0x17442d181550646) (w 0x56c0b281270286 0xf3437781d90826 0x42c1848307042e 0xfa420481a3025e)) (q (w 0xee401d804b083a 0x18e436684ca8773 0x7405486a08827 0x85c01d864f01da) (w 0x1bc60ec810b0612 0x1b9614886e50029 0x1bc407980ab0152 0x1872378c10b03b2))) (q (q (w 0x3bc076803b00ce 0xc1c378859d0afe 0xee437380bd0216 0x2ac37243b9825e) (w 0x76408586bb01da 0x1b9603386c28c3b 0x159c00a86f1843a 0x187406a803f019e)) (q (w 0xee4184821703b2 0x19c302461d8216 0x1bd6183868f0de7 0x1bbc0cd809901e5) (w 0x11f41f884070822 0x1bd431c84cd0d9a 0xe5409e8535024e 0x16742dd85b30ad2)))) (q (q (q (w 0xf241dc861d0cce 0xc241838217079a 0x1a436143b9825e 0xfc0678143002a) (w 0xd5c0aa86c101aa 0x153c203c323043a 0x92230ec10b0aae 0x76430e46c180d2)) (q (w 0xc1c10b83b90aa2 0x177420343b98612 0xc2410b81d90b52 0xee42dc83b90216) (w 0xc8c1af43b9860e 0x16a42ee8525043a 0x1876093833c880f 0x85c2dc81d9080d))) (q (q (w 0x101e1dc8309060e 0x1b0e087832d0645 0x122c1f4847f0825 0x9bc16482cf076e) (w 0xe541ac83610792 0x87437183090b56 0xee40ec86c306be 0x3b2137c407042e)) (q (w 0xc24288826f0c36 0x764361835f043a 0x18cc07982170772 0x88c184821d0a22) (w 0x85c1dc86c306be 0x183c244426f83b2 0x1bac307c1a70827 0x159c27681810372))))) (q (q (q (q (w 0x9bc05e80d50196 0x1b7c37185ab072a 0x764361835f043a 0xee41848217079a) (w 0x1afc31b41d9880e 0xe3c3668263099a 0xfc41f4847308fe 0x15fc1e484890916)) (q (w 0x15a40c085bb072a 0x3c2137c3070dea 0x314322847380ce 0x15a413786eb09de) (w 0x18cc2dd83950dea 0x3b4183857f0a26 0xd7c11b82210c66 0x144c2a8832306b2))) (q (q (w 0x1994333859d0afe 0xc1c1dc840703b2 0x88412641d9842e 0x2ac05486330cb6) (w 0x8ec28a85830526 0xfc020835e84df 0x6e430783ba8773 0x192406286a509e2)) (q (w 0xf24348856b0302 0x173428a8583079a 0xee43028407817a 0x9bc07685830d86) (w 0x17342e58395042e 0x16740ec85530b92 0x3b41dc840700ce 0x1b0c2e4839504de)))) (q (q (q (w 0x85c2ce85530b96 0x101e0ec85cd0b06 0x180414a801f0cbd 0x11dc1c782630b96) (w 0x107c1f883eb08fa 0xf240c081a70836 0x76428a8583079a 0xfae0ec85c9080e)) (q (w 0x34c20dc0ab0c91 0x107e0ec8407019e 0xfac2e583950b91 0x19240dc8553083e) (w 0x32c069856b09e2 0x7642e680d5019e 0x3b21f5c0bd080e 0x11de28a841f8c66))) (q (q (w 0x11fe0ec858307d6 0xd7a2e5c2590b8d 0x11fc300c03b007a 0x7642c182170d86) (w 0x11fc14880f288ff 0x183e20383eb059a 0x3cc30782230c65 0x145420383eb08fe)) (q (w 0x76610b81d90b06 0xeb210bc2610b4d 0x144420f43eb8682 0x87411181cd0612) (w 0x11fe1b68358880f 0xf3429b81270815 0x88c20384768c1f 0x9bc0764407839a)))))) (q (q (q (q (q (w 0x107a23bc4070b3a 0x88423b83070a26 0x101e0e684070b3a 0x170c02580650c1d) (w 0x60402080cf0c92 0x154c20380d50ad6 0xe4c1e0441f8b92 0x145420f865e88ef)) (q (w 0x6042b5441f839a 0x1a4033860f0d22 0x170c2a980f10096 0x10428a86330b92) (w 0x107c2ce81cd080e 0x144410e8512883f 0x15a40c0840a8c1f 0x16cc155868f024e))) (q (q (w 0x87403385510b72 0x18cc078804b079a 0x107c18383090c1e 0x102e0e684070082) (w 0xeb41b683410b4d 0xfc40a1847d06b2 0xa5c0cb84110cae 0x7c2998295024e)) (q (w 0x159c00a818100ca 0xb1416180d5019e 0x1b7c37086dd0b46 0xf24078840b0b3a) (w 0x18cc36181d9079a 0x107c18383090c1e 0xfc60e684070082 0x193a203c3930789)))) (q (q (q (w 0x52205c64100c2 0x354067814300ca 0x197c01d863301da 0xd7c1ab810b06e6) (w 0xfc35844118d86 0x43c0e88322883f 0x1a434781428647 0xfc31980f100ce)) (q (w 0x184319460f8216 0x42c30780ef01da 0xd7c2ce83070afe 0x1994191835706e6) (w 0x50a307c1d907e2 0xfc03380690d22 0x160c13780ed01e2 0xd7c085859d0c1e))) (q (q (w 0x1994191835706e6 0xd7a137c1d907e2 0x73c20586c30216 0xbb4337440b859a) (w 0x7cc33082cc8c1f 0xc242be41f3851a 0xf34374461b8b06 0x193e30d84108c83)) (q (w 0x7640788293049a 0x762330c26f07e2 0x193e13783f10c9e 0xd7c1ab83730285) (w 0x102c28781d101aa 0x193c03080690822 0x198413783f103b2 0x45c1d1862a84df))))) (q (q (q (q (w 0x102e13e83a287e3 0x4c15280a10529 0x118e09384628823 0x11da23ac6d708e9) (w 0x101a23bc38b06c2 0x11c42334407859e 0x1b9c1aa842108cf 0x10862e4856b026e)) (q (w 0x860b480210255 0x11c628a83070a25 0x144e0a3803f02d1 0x7cc0f3464f8a6e) (w 0x72c28a85c103e7 0x14442d081f28a2b 0xbb417785150612 0x764124859d058e))) (q (q (w 0xf1a0f9c28d0396 0x89c161828d846e 0x10413781d90b3a 0x8a411a828c844f) (w 0x1b9a146c26f03b2 0x49c09b833d08ba 0x1b64282850b063a 0x147c284851b0a4a)) (q (w 0x89c0fa868f002a 0x2f40f4826f060e 0x7cc020828d019e 0xbb614980f30396) (w 0xc7401284210c9d 0x154c2e185c90c92 0x33c17680d50b8a 0x7cc1058041051a)))) (q (q (q (w 0x72c14980f3017a 0x4dc1a9402584de 0x94125822683e7 0xa361838550844f) (w 0x1192113c22701dd 0xa4416642ed891a 0xc2435040f381e6 0x1c32f44218c92)) (q (w 0x3cc06980cf0842 0x94113824d0b3a 0x734126861a81e7 0x1192012c02501e6) (w 0x33c34240f38dae 0x33c3478568844f 0x117600283070d76 0x11742b5869101d9))) (q (q (w 0x2a40098011000a 0x1b7c03086b888bb 0x15aa232c54d0a12 0x1840da85670612) (w 0x142601280150072 0x11c428580d5036d 0xc1c32c4471821a 0x167411d80670cb6)) (q (w 0xc2403385668a17 0x942b2856b0a12 0x3540da447188e2 0x11c6012850b08e2) (w 0x117423845098d76 0x15a4183856a88bb 0x1172288c0cf019a 0x169222ec12f026e)))))))) (q (q (q (q (q (q (q (w 0xc1c18485b5060a 0x11742e2858d0a3e 0x17d2182c02504de 0xc1c2d9445d84c2) (w 0xa342a945158b86 0x172418385b8851b 0x10241f4841d0dce 0x33c28a828d0c82)) (q (w 0x9402586bb017a 0x1444284428d860a 0x9fc1e3428d851a 0x18ac0aa83f10a13) (w 0x4414681450232 0x56c13781d90016 0x6cc08b818483b3 0xec0a4814501aa))) (q (q (w 0x73c16641498216 0xc242d1428d839a 0xfa420486410b86 0xfa636e86e7083a) (w 0xfc600a86b70841 0x19c1f480bd01d9 0x119402583f10156 0x94285814908e2)) (q (w 0x3b21f4c15b04de 0xe401e82cd0522 0x118c2924291804a 0xa441f4851f0a36) (w 0x1194285814908e2 0x9bc0ad830503b2 0x10f20a4c0250096 0x1a4a0ecc429090a)))) (q (q (q (w 0x1414298869f0c66 0xaac346806700d2 0x197418383090d12 0x96012826f0292) (w 0x1a7a0a4c485086d 0x1a82137c06700d2 0x33c137853300ca 0x3c407680390556)) (q (w 0xaae10e82cc8523 0x117a182c0670c4d 0xba40f343098906 0xfc613d81e687d3) (w 0x79a20ec34b0709 0x79a210c2a3054e 0x108418c44378406 0x116e22d8338887b))) (q (q (w 0xd3a173c2e707d1 0xc64012445f88ee 0x936034824c88c7 0x119626484c10029) (w 0x11c62d0830b0b61 0x1c223bc11702ed 0x10a2015c0530056 0x10a60e980010d8a)) (q (w 0x120e0bd817f0d8d 0x13062d5830b0b75 0x142e322830b0d41 0x3c2288c05301dd) (w 0x9f41e045158102 0x167610483188783 0xbfe17f81e10601 0x91a180c06101e1))))) (q (q (q (q (w 0xbac1e245a1843a 0xf3c24783aa8b63 0xc4230dc395091f 0x110c249460d8c1a) (w 0xae61e782b90c4f 0xa0a1bdc23906f5 0xd3a147c28f0512 0xab40f3462b86c6)) (q (w 0x5641bd42ad855e 0x10430f42af870a 0xaec22083108083 0xf9421284388883) (w 0x3a221cc001042a 0x95c251461f80a6 0x3dc06384e28c83 0x10cc12981d28c9f))) (q (q (w 0x124e24983ce8cb3 0x124a32ec2e30c19 0xedc245c48b091a 0x197e16a860c891b) (w 0x1182219c43303a5 0xd0419b83cf0cd6 0xfbc24d44618a82 0x19961e781ab0cc3)) (q (w 0x1062333c2970631 0x66424d8419884e 0x6e40d34427879e 0x19be20c819c8cd7) (w 0x11e2344c3170a6d 0x74c1ce84310896 0x1a361a08336873b 0x922216c42d03a5)))) (q (q (q (w 0x1414319469180ba 0xba416345058a62 0x10c40e946338436 0x125e24b83ce8863) (w 0x111a0ecc1d903a5 0x19841e7444788aa 0x1ac630a85408cc3 0x14f2230c4610a79)) (q (w 0x6f429646b18d62 0x69e33081a68d73 0x189e1e786270575 0x198618b827b0631) (w 0x1afe076803901e1 0xe8a361c1d10d85 0x4340c243a38666 0x9c60e78270830b))) (q (q (w 0x5120a1c10b0285 0x73411241458216 0x4ae084812a844b 0xe820fbc1cb03ed) (w 0x73411443a18666 0xde619883788453 0xd2a1bec33106f9 0x184137434b865e)) (q (w 0x102e199840a84df 0x852304c3d70c11 0x7141094215838a 0xe7e195839e8427) (w 0x9a21b5c32906d5 0x71c1354269838e 0x7b60e181ec84d7 0xc7a190c1070641)))))) (q (q (q (q (q (w 0xf64366431f820e 0x8636c80208d8b 0x10e210fc061043d 0xc1c32f4439838a) (w 0x110618384408cbf 0x21f1c3e30001 0xf8400043e587ca 0xce1f980328003)) (q (w 0x4421f0c3ff0221 0x100c08843f38802 0xffe21581d28223 0xf3a0e9c42f03a5) (w 0x115401943cf8936 0x100624284568067 0xfca000c4870001 0x121c1ff43f3890e))) (q (q (w 0x100e23d842c87ff 0xf8a0e9c46b03a5 0x112c21843e38896 0xfd621283f48857) (w 0x521f2c42507c9 0x45400a41098212 0x43e0878014822b 0x5207fc0ff0029)) (q (w 0x43400a410b8216 0x44e0898014821b 0x52212c5170029 0x149400a442d8a36) (w 0x10c62908014885f 0x52225c4e10029 0x147c00a44558a4e 0x56250801488af)))) (q (q (q (w 0x472003c0070239 0x4408e400d801a 0x476287811c8023 0xc7a190c1c90641) (w 0xc94190431f8392 0xc7e192831e8643 0x43a235c5870a31 0x143407f410f83a2)) (q (w 0x10962c2842481ff 0x10b208ec5870239 0x1654217442d8b16 0x10c62c88430885f) (w 0x1152225c4eb0895 0x163422b44558b32 0x56254801488af 0x197a23dc1bf0d51))) (q (q (w 0x564353448587aa 0x19aa24dc41d090f 0x1c08644a1817e 0xbdc18b44e1801a) (w 0x145e16783168a1f 0x124a28cc6510a8d 0x83415c451b8886 0xd0c1a286108a3f)) (q (w 0x14ec33081e68687 0xdd420e45218a62 0x91c01e82288a4b 0x121c1c242298496) (w 0x149e01d8144890f 0x3400880070d3d 0x14ec0cf81730b0f 0x197e12c85328ca3))))) (q (q (q (q (w 0xaf2335c00501ad 0xe2415d46a78a36 0x3c21c4c3bb0942 0x124431546a980ae) (w 0x12461ca831d0c12 0xb1402086e50d3d 0x1044053869e8c57 0xda41b386108823)) (q (w 0xb6405f83888d9b 0x14fc10684908713 0x14f420e83570a82 0x14ec11c82350646) (w 0xc5c2a285210a86 0x14cc2908519052e 0x161a248c3190a6a 0x76413545198a76))) (q (q (w 0x9ae16783c683b3 0x150412b81750945 0xbf40f3458784aa 0x9ec1e046d785f6) (w 0x1b661b183b68783 0xedc1dd815106d5 0xedc19f86ae86d7 0x8141c243bb874e)) (q (w 0x100c22482e4840b 0xe2c03d826885cb 0xddc1e1407b871a 0x10ac234836a84d3) (w 0x814208829486d7 0x14ec29883c70c1e 0x81415f83c6840b 0x1b0c1ab821b0446)))) (q (q (q (w 0xe5436c420586da 0x88e104862c8437 0x28605380a10d3d 0x123a053c5870d11) (w 0x151c1ca8319052e 0x100e1538318857f 0x181c1dd44118922 0xba420843bb8ce2)) (q (w 0x14dc11d8521014e 0x161c29b84030b0e 0x10461118318814f 0xc5c224c4030ca9) (w 0x14c07d84a288d3 0x18e407785050986 0xec41a7449181da 0xb2c131820b0716))) (q (q (w 0xb8c27180cb0592 0x161e02580ee8763 0xb2c131820b08bd 0xdbc1c2445f8592) (w 0x1a261b983c686df 0x6c40da80870309 0x7740f085208d5f 0xd3c1b0826a8db3)) (q (w 0x8f611e83368dbb 0xe22200c40107c1 0x17407743898372 0x17428280f08dbf) (w 0x3ec24884a30c9e 0x141610c81e68923 0x1a7a327c1550285 0x85202cc05900aa))))))) (q (q (q (q (q (q (w 0xe7a10ac67d0292 0x62e1c583910316 0x130a1cfc3730785 0xdc41e346e18ca2) (w 0xeec22846e383ce 0x8cc1b543bb889e 0x180c1af436b876e 0x113e044862a876f)) (q (w 0x180e10e86170596 0xffa240c4810621 0x150212dc43504b6 0x14f4305847d07d6) (w 0x6c12d81ec87d7 0x150423083410672 0x96e053852f0a72 0xd04122c60b0489))) (q (q (w 0x18ae1d6854488c3 0x18b42a383950775 0x1144303862b067e 0x124437043bb8a8a) (w 0x14dc1dd831108a3 0x14cc2a1854507d6 0xe541d443bb814e 0x67c1cf85188923)) (q (w 0x12442a383a90726 0xa84261860b08fa 0xe7e29e85410682 0x14bc29c848906d5) (w 0xd341ca860b06fe 0x1072248c5450a8e 0x98c15c462b83de 0x884050862b052a)))) (q (q (q (w 0x8141ab85350416 0xa7414b849106da 0xe7c15084c30532 0x14dc2a185450776) (w 0x29c299853b0646 0xfac228860c8143 0x96a102c0a70a66 0xa7424a8309063a)) (q (w 0x96e29e82050532 0x48e1a281230671 0xd841a8812f0361 0x14b41d4833f070a) (w 0x11f41c681790302 0x1ab412d849305da 0x14f418e860b092a 0x8b41a7425b8a56))) (q (q (w 0x10d41ff83f306ca 0xcdc19c801b03da 0x48c12d8397074a 0xbb4102829d0532) (w 0xc7424a84930612 0x14ac29e80a10a7e 0x29c281852f0a72 0x6e2a185450a6e)) (q (w 0xfc2050c36d0785 0x5c433f4123846a 0x816110824883db 0x79a12dc0590d3e) (w 0xae61b682230782 0x14cc00d82cf0c05 0x10541d84323814e 0x14fc18e849305da))))) (q (q (q (q (w 0x138c06582cb043a 0xb5429a82cf05c6 0x29c29985370036 0xb2e2a385430a7a) (w 0x16612d80590c09 0x1ac41c982870505 0x79c13680910a8a 0x924125821903de)) (q (w 0x14ec298805900ba 0x6c16b84e3059e 0x98425180a70a66 0x1b7202cc5370a82) (w 0xc741f5818b056a 0x1054176853d075e 0x97421584790926 0xb4429785390a82))) (q (q (w 0x62e00d853705a6 0xb2c0c580590a7d 0x62e1b6826a80b3 0x96e114837504d5) (w 0x5e414780c50115 0xe4413680910726 0xad4124826f0716 0xdd41a781e70416)) (q (w 0xcdc19f838506c2 0xc2412d81e903de 0x124c24a82ed082a 0x1640c5853f063a) (w 0x150c29d85310a7a 0x14dc29a82d709c6 0x14cc00d82cf0596 0xc3c29b4059814e)))) (q (q (q (w 0xe9a02cc0590036 0xdb41e3408b88fa 0x62e1ba83c68123 0x9ba0f7c32300b1) (w 0xe142a0425b819e 0x7a419b833f0702 0x96c1a7824b06c2 0x124c24a82ed0612)) (q (w 0x185c105853f063a 0x6c16782c70592 0x14f402c80a70a66 0x113c22f425b8a86) (w 0xc7424982ed082a 0xb3c12d81ef0a7e 0x14cc02c82cb0036 0x6e2a1853d014e))) (q (q (w 0x92a02cc1e106f1 0xafc2a241ef83e2 0x1a5c0f8c5430036 0x96e00d85310a76) (w 0x1b6415386550dc5 0x6c0f885310a76 0x76c101822884d7 0x29c299826b04b6)) (q (w 0x80c1118228814f 0x29c18c422383b6 0x6c0f8862f0036 0x14dc1ec85448037) (w 0x6c1e88544814f 0xf5c2a241f18a8e 0x1a5a12dc5410036 0x82629d85310412)))))) (q (q (q (q (q (w 0x8241c283750841 0x29c18c853b0a62 0x6e12d81f10036 0xe12053c3ef0351) (w 0xf0a0f8c1e70472 0x174078420982b2 0x9ae05f82ba84b7 0x1292136c2570a9d)) (q (w 0x9542a7428384c2 0xad60628668851f 0x129215dc2590ab9 0x9842ae42bf84b2) (w 0x157412a8552858f 0xb2e12c854e8593 0x1572191c1b90779 0xd24366428f851e))) (q (q (w 0x31c15a4337868e 0x154c141855c856b 0xb3606a82cc8507 0x155c008800d0cd1) (w 0xd1617983c6867f 0xcfa1b2c2d70881 0x4ac0b4433f800e 0xe4613d83e88717)) (q (w 0x19a21cfc0690495 0x8921d2c0d1019a 0xe9e1af8359046e 0x19a219fc557067d) (w 0x8d421b43b18082 0x15821ddc2490496 0x3440a243c18542 0xafc2ae43e98362)))) (q (q (q (w 0xec604083b0857f 0x4321f5c19f067d 0x5821f8c083003a 0x20c08643f3881e) (w 0xfc09581468107 0x964257412b8716 0x42c0848168828f 0x72c0e6824c8213)) (q (w 0x924021838a82d3 0x10d606986d287ff 0x10de1af864f06ad 0x3ba220c0a908c9) (w 0x49c216444f81a6 0x4a409086c688a3 0x11e61b0835c88bf 0x57a1c7c415071d))) (q (q (w 0x6040cb4415881e 0x72419286c68923 0x98412c865a8a07 0x14e609385c28a63) (w 0xc5c18c86610775 0x9229ec05d0777 0x31c077453f862e 0x180e18e838c8a8f)) (q (w 0x18161ac823706bd 0x19b2206c40d02c9 0x14e42a94617824e 0x18ae06480ec8a73) (w 0x12e2164c2c90a9d 0x1c217462d82da 0x192a327c5dd001a 0x194078465b837a))))) (q (q (q (q (w 0x19a2358c0a30cdb 0x70435c465b8cb6 0xfac0b5852a8d73 0x6ba369c1bd037e) (w 0x3bc0b3805f021a 0x1b66343811d0d62 0x42c36ec10d0361 0x1a1c36c86b101a2)) (q (w 0x19ec0cf816b023a 0x9bc32f46d98da6 0x34434f80a301e2 0x1a1c3288541036a) (w 0x14640a981710946 0x28c23982ca8947 0x157425281b5074a 0xfac0a9817302e2))) (q (q (w 0x19ec36c84a30382 0x6d2165c19f0da6 0x9e413843a581a2 0x9fc1d142718582) (w 0xb061e382798786 0x1a22240c4810755 0xe8a13cc37304f2 0x9842ba43738a12)) (q (w 0x142632085328947 0xe8228cc18f0361 0x95c10b437386e6 0xb5416b8500842f) (w 0x34406686488743 0x96421845338ad6 0x138c07b84c28a83 0xd961e583648c83)))) (q (q (q (w 0xa8425f46518542 0x1944261465f89fe 0x138e2a2853509c6 0xe2a2a2c2590acd) (w 0x2a4055865b007e 0x6fc29580f101de 0x5bc15d4651837a 0xaee02d84a50c7e)) (q (w 0x6f40df852b0ca2 0x1ae40b784a28c7f 0x1512328c63f0a92 0xc5c21082350d82) (w 0x15940b785750632 0x18fc2a486b90ade 0x196e06286ba8a8b 0x18fc32885450ad5))) (q (q (w 0x15140b684a68a8b 0x151631f85490d72 0x2ac068816d0029 0x151407880ef0152) (w 0x194606686ba8c7f 0x19402d805f0029 0x1514328863f0cf7 0x1a2612a84b68c7f)) (q (w 0xc6235cc2610bd9 0x15f412b868b0516 0x3c4055810b02d2 0x151409d865102ce) (w 0x68209dc63f02b6 0xb2c09d863f8a32 0x6140db413b8a8a 0x7042a841b78d92))))))))) (q (q (q (q (q (q (q (q (w 0x70433445358a6a 0x7042a9468b8d3e 0xb8c2de469f8a6e 0x12e21d0c3a109de) (w 0x120235dc4bd072a 0xf361ca83cd0796 0x3bc240c03b0369 0x6541b946c181a2)) (q (w 0x5140bb836d0786 0x3c402b863f02a6 0xb2c360868b0156 0x1b4e2a286510276) (w 0x18fe2a282cb0c7d 0xd92271c64109c5 0x131427283c101ea 0x1a7c27181c1094a))) (q (q (w 0x98c1428271062a 0xf32142c535017a 0x15842b1855f01ea 0xb2c25284c509ca) (w 0xc540e08508862b 0xd2c1b743158742 0xc5434f82a70842 0x46c1428295052e)) (q (w 0x5dc0a282cb0342 0x194409d863f02a6 0x11cc00480030da6 0x354078801f00ae) (w 0x151405580ed0192 0x3bc01d81b6850b 0x4ec142868b01a2 0x6ba09dc5450ca2)))) (q (q (q (w 0xfc40d941b7831e 0xc742ac428581de 0xd960ca840a862b 0xde2142c6c10509) (w 0xf0c09e83798472 0xf060ca8519078a 0x171a1e6c2570995 0x12aa0a3c59f028e)) (q (w 0x51e0a382170d12 0x7760ed81dd0605 0x169210bc3a10d49 0x77418b43a184ae) (w 0xf0c1bc83c483bb 0x2ea1f8c19506f3 0x83415e40bb804e 0x12ae09b83508817))) (q (q (w 0x1a642e683d90bfd 0x6fc05f86a689c7 0x14d612a84d68a13 0xc62031c06307fd) (w 0x1ae425a43ff855a 0x18fe0b9833e8a8b 0xffa19fc171067d 0xa9c1c8468985ee)) (q (w 0x27c05186688d17 0x9c604482708d33 0x48a1bdc33106f5 0x442704123839a) (w 0x108e1e8842289c3 0x140a34fc0a30d51 0x45c13c4107820e 0x71e0e381d884f3))))) (q (q (q (q (w 0x18a0e2c1c50429 0x45c1e040638006 0x8561eb861483b3 0x186a015c0030055) (w 0xca436643c187a2 0xcde19383368653 0xd0a080c10108bd 0x4742704327864e)) (q (w 0x86e1eb821a8687 0xce222fc30b0a3d 0xc3354339863a 0x9841dd855289c3) (w 0x5b40b784a50aba 0xafa1ddc55702d2 0xeec2a7816d02de 0xaec0de81bf0a56))) (q (q (w 0x6f60de81bf0a56 0x6fe2d682570979 0xaee24f825709d9 0x5215fc2590975) (w 0xc5a1ddc6a104b2 0xd042ff45038246 0x16c078451f8bd6 0xd5c02181428a57)) (q (w 0x19c0f7404386b2 0x18560dc842283df 0x18161ac860506f9 0x186e2f383410bf5) (w 0x1c006801108a9 0x8341aa466b8bbe 0xddc1b982688d4b 0xbde17b842084d3)))) (q (q (q (w 0x177c2ee83950bc1 0x191c1ca864e86e7 0x1c006801108aa 0x44087437386e6) (w 0xcb61968007001a 0x1a9e2fc83950be9 0x1b0627e82d90b71 0xea2366c3950ac1)) (q (w 0x45c1f846d38682 0x18461cd861087e3 0x9461f382510865 0xde416080590745) (w 0x18140ac835880b3 0xf44245842286b3 0x6660c0819887cf 0x115a211c0ab0881))) (q (q (w 0x1754008800d000e 0x44003810a8883 0x168c093854e8917 0x6c0de852c8db3) (w 0xe3423a815e8a5b 0xcbc198838488eb 0xfb409b815e870b 0x49c0c08197082e)) (q (w 0x13c2d4415f8382 0x152409b855a87db 0x192416b8644882f 0x1c32446e18896) (w 0x52371c00d0022 0x1272372c44b01f2 0x1242373c0f901ee 0x3400a4491837a)))))) (q (q (q (q (q (w 0x1b8e2e086e28dd3 0x3400880070859 0x4432746eb8ba2 0x105620a83ce8c9f) (w 0x1bbe2b081270bd1 0x178a0d3c1bd034d 0x18a42ad86f5824e 0xb6c21546f782c6)) (q (w 0xa1614280ec85b7 0xe0a16dc2df05b5 0x1a1216fc3a90766 0x16c0774383818a) (w 0x1be623383508767 0x182a37dc0c70a21 0x29c1e746fd837a 0x1bfe28783fe814f))) (q (q (w 0x9aa380c2f9062d 0x6040d3426b85ae 0x1c160ca83c48e07 0x10da383c3d70da5) (w 0x12aa1dbc21d076e 0x47c24144ab8642 0x1c260988135024a 0x44418f83970719)) (q (w 0x4dc0d2431f88b2 0x1c2e0ca83c2834b 0x17d20f9c20d03e5 0xb8c0df470d84aa) (w 0x95c25c41bf8576 0x3424542bb8b52 0x734282411d823a 0x1774327448b86ae)))) (q (q (q (w 0x110c11682bc8a0b 0x1ba2327c2d30926 0xd0a374c0070022 0x1b6c2f8470f8322) (w 0x3c009842c8db7 0x28c02b80e88e23 0x1c008844a81d3 0x31c30f4713801a)) (q (w 0x1c00884308c3f 0x30c1f14715801a 0x54c08e40c18182 0x1c5e09383388187) (w 0xde238cc6810685 0x4dc2f6471b822e 0x176438a471d8aea 0x132c15085aa8e2b))) (q (q (w 0x12ec150849c8e3f 0x1c7e188871f04ae 0x1ba208ec11d0361 0x3ec24f46e98962) (w 0x1c5224fc6e7097e 0x13b225fc17102ea 0x13ea276c4cb01ee 0x13b412a84d701ee)) (q (w 0x38c140809489db 0x45c134409581c2 0x9a61b6804281c7 0x17d20f0c1e10561) (w 0xac62fb85f90782 0x5da104c20906f1 0x1a9c301417782b2 0x12fa1bcc5f50bda))))) (q (q (q (q (w 0xd8c24644bf84aa 0x180e27a871286c7 0x50a353c0c70ce9 0x14c2274143883e) (w 0x113e276860c883f 0x13b607780350129 0x108a1f6c3ed0971 0x6f40d44423814a)) (q (w 0x6ae0de81aa8353 0x18a2250c1bd0941 0xc1c1354629837a 0xc1e082870884d7) (w 0x199230bc1c10c2d 0x6f437b4665837a 0x120e08284828dcf 0xe22053c1bd014d))) (q (q (w 0x6f40cc4389837a 0x102e185840a8333 0x17920d2c1bd0349 0x2521bcc5f706f2) (w 0xd0c08e409580de 0x129c07d84c6823b 0x2f42c386288def 0x1c2637d86488b0f)) (q (w 0x147a389c03900d5 0x3b228fc2450782 0x186a389c0f10e26 0xac615882450a3e) (w 0xdcc1d483410dd5 0x1504350451f8e2a 0xb6430a4541802a 0x181608586048c2b)))) (q (q (q (w 0x42202ac0550409 0x324225416982d2 0x10c2102c0d1019a 0x115230dc0d1019a) (w 0x14940f344558df6 0x1c8e07182688e43 0x76c0f182370839 0x168a114c229048e)) (q (w 0x169a11bc5b30616 0x5a22d1c5b70616 0x1a54012416980d2 0x3c00984308d2b) (w 0xa8c15387208e4b 0x121c197849a8e43 0xe143908694865f 0xc2c2d64487804a))) (q (q (w 0x54c0a1449b8b7a 0x66604c819882a7 0x8660e682190841 0xa9c2ef859903cd) (w 0x147c365821a8b5b 0x17842ee85df0baa 0x86e08d81190bb2 0x2400780130a15)) (q (w 0x147e05586a88a17 0x16342cd846f0e21 0x86c1c880090e4a 0xb3c14b83c9065e) (w 0xcbe01282e905d6 0xcbc21b816706bd 0x3b406a80d30586 0x16b4361828b01e2))))))) (q (q (q (q (q (q (w 0xa2e01282a305d2 0x11bc2d2830b0b69 0x10741ab82370b46 0x108424d82390d86) (w 0x130428581230caa 0xa5c29f828b08e2 0x1a7211bc463004a 0x9418c8661050e)) (q (w 0xe1410d428b846e 0xf241458317059e 0x334095421b804a 0x7d414481090ce6) (w 0x1adc034839f00c6 0x1adc34b802480c7 0xeb2084c21b046e 0x18c29d812708b6))) (q (q (w 0xc741a08319052e 0x177424385d10bb2 0x4242ef85570baa 0x1adc01283c90436) (w 0xa1c1234063846e 0x42601282370432 0xaa4084811b0341 0x18e031802508c6)) (q (w 0x92084c1130c09 0x422012c0630806 0x3442884063821e 0x44e30080ee8213) (w 0x17e2095c0250c15 0x102a0fac3d707a2 0xf4c2fb42198a36 0x9542b5421b87a2)))) (q (q (q (w 0x94093840c846f 0x167c10c85c4850f 0xa260ba84a48433 0x107210cc0250431) (w 0x1bec22b42398472 0xc2e01286fc8517 0x169a197c1f50bfd 0x19aa1c8c5ab07ae)) (q (w 0x17121cfc6e307b2 0x14b409b86db07b2 0x16ba1e4c0250346 0xafa201c5bb07b2) (w 0xa9c32a42bf87ae 0x116e1548318881b 0x129210dc21b065d 0x18e2197c4b3024e))) (q (q (w 0x8dc2ba44638192 0x49c2ae42378ace 0x9424a446f8bca 0x121e23b81a088e3) (w 0x128224ac0250c4d 0xc42209c6150826 0x9415e4311804a 0x90e0128242857b)) (q (w 0xf0224dc0250c19 0x9421343c1804a 0x123e012848e884f 0x124a1e7c025079d) (w 0x9424c4493804a 0x125e01284968933 0xe22259c0250cc9 0x9400d4389804a))))) (q (q (q (q (w 0x130601285088037 0x123210ac0250429 0x94296448d804a 0xf9e01283e68a13) (w 0x10520d3c025034d 0x9430b4415804a 0x146e012864e8a17 0x1c7a053c025014d)) (q (w 0x94381452d804a 0x118601284608a77 0xd8a158c0250561 0x941224363804a) (w 0x14fe012865c848b 0x10ca012c025089d 0x10ba14dc29b053e 0x151c07880ab0152))) (q (q (w 0xae0ee802a853f 0x1a7c07680c5085d 0x14c21744338c3e 0x37c038444f80ae) (w 0x151c03082ba81bf 0x27c21745a38df6 0x113c14f40a38146 0x28c26c80fb0972)) (q (w 0x5d438645a58b46 0x169404086df0b52 0x28c26c80fb0972 0x67c28240a38b46) (w 0x169625c81710b47 0x13f407b80f909b2 0x16ae07680a38146 0x10cc21780670575)))) (q (q (q (w 0x10ce0788039018a 0x10cc27e80f90b49 0x3c2219c0a30b56 0x169607680c5089e) (w 0x3ec07b84b909fa 0x28e051843309b2 0x113c03e806f01c1 0x1be2d2829f01ce)) (q (w 0x16542ee82f7062d 0x172418c80a30b92 0x6ec128407d8146 0xe6c1cc8329077a) (w 0x123c2448349068e 0x17ec09d812b048a 0xb3c29185930bb6 0x172418c8317052e))) (q (q (w 0x16a403e84fd0146 0x16542ee84688377 0x6ec2fe80a30b92 0x9461eb85fa8377) (w 0x1774128853d0375 0x12e405185c90b2a 0x136403e84fd01ea 0xa7e0ba85f48377)) (q (w 0x13f407a84b90376 0x168a03ec4d900fa 0x18420ddc07d02e6 0x123c13a8349068e) (w 0x16e424a85fd048a 0xb9c16786550456 0x18d418b8297055a 0x177407680bd0632)))))) (q (q (q (q (q (w 0x148c2c985db0b2a 0xb2c0a580a30b92 0x17d403e85fb07ae 0x2dc18c414b8376) (w 0x1f405185c90296 0x195203ec07d0b46 0x4dc25940a38c6a 0x52e0fb8294816f)) (q (w 0x8920ddc3d90bf5 0x146435741f7846a 0x8d6223840a844b 0xf2c093818108e9) (w 0x5440a681a8848b 0x54630c858c829b 0x6a600780130029 0x1b9c2b8850b0a91))) (q (q (w 0xab61c7849284eb 0x25a165c2d50621 0x119c24b40978502 0x8940aa82c08503) (w 0xbde16b82bc85cf 0x11f2194c0bd0579 0xfa40d943478256 0x84e1168212871f)) (q (w 0xbda1ccc0690715 0x1a6407642f7817e 0xfa603286ec877b 0x48a219c3950919) (w 0x92412581238406 0x164432a821a889f 0xc5c18c82a70bb2 0xc5c091831888eb)))) (q (q (q (w 0x171a091c2490496 0xa041aa424988ea 0xd5633783ce8503 0x17ea23ac1810965) (w 0x654282448d87a2 0x6d436480c28a7b 0x5041d245a38192 0x7dc0f7848a8283)) (q (w 0xf1c050835704fe 0x5420a0c14106da 0x190429b415186da 0x71613981c483df) (w 0x1b6c1e483d90ad5 0x9fe35b857c83ef 0xd5e03485150c75 0xe9638a83d70cd5))) (q (q (w 0xf2633583d10d05 0x12ea245c48d0bf9 0x1952246c4af07b2 0xc6431783170446) (w 0x107c22b4223870a 0x16b228ac2270d3e 0xbbc0c542a38546 0xbbe0e086208317)) (q (w 0xaba165c3d50595 0xe1420e42af870a 0x8e60ed8238883b 0x14fa1b1c3d306c5) (w 0x2940a543d387aa 0xb7e1eb82de8297 0x11820fac1f50561 0x70414342b187ae))))) (q (q (q (q (w 0x8e60f18238850f 0xb9a1eac3d10865 0x67c00342e7822e 0x10ce05f84f0800f) (w 0x15ea124c2bf0491 0x102a15fc57907a2 0x18a420484430a2e 0x476340811c88c3)) (q (w 0x195c17983a30411 0x6fe0df849a85e7 0x1e40e3c273038d 0x1a44281831880f3) (w 0x1b042fe427383ba 0x7c613d81f08a07 0x104a287c50f0879 0xe8c1e144138302))) (q (q (w 0x15bc2b286548a2f 0x7440e6835e8a6f 0xd3a2d5c13d0b4b 0x15c2116c22d0466) (w 0x156a119c573063a 0x4dc1774315862a 0x16f6361835e8b5b 0x1a9401781eb0851)) (q (w 0x8b40fd826704ca 0x117c18e840b0486 0x125c233843b041a 0x29a017c499088e) (w 0xf7a0d3c1a7060e 0xd2a0f5c0cb0d9e 0x7401141fb8b3a 0x21404082aa8047)))) (q (q (q (w 0x8b61ec85f0810b 0x13fa121c38107a9 0x996278830f0782 0xd2419b8189063d) (w 0xe541eb83a90da6 0x1ab41b3842b06d2 0x13cc23883e707aa 0xd8c1eb84e909be)) (q (w 0xa74095847d072a 0x13c427f83d70532 0x90c045418984ca 0xf5c13281890256) (w 0xeaa045c4ff072a 0xf5c1a3839507ae 0x22e045866709fe 0x2ac21180fb0029))) (q (q (w 0x34421741898152 0x90e07880ef0156 0x5cc0d881410a4d 0x17741eb848b0bea) (w 0x12c2af850b00ca 0x14620a0c0650a86 0x17ec0a08185035a 0x34421785e70d86)) (q (w 0x194412180ed01aa 0x74240842e8283 0x1944121814101ce 0x12c28585e6803b) (w 0x177418c8317089e 0xf3a0a0c55f0916 0xf4429f41ad8276 0x195c29e83c48487)))))))) (q (q (q (q (q (q (q (w 0x99e0c980e084cb 0x5062ca82230281 0x88a155c2a10bf5 0x6ec2e4848b0b2a) (w 0x5d41f68460861f 0x13f405f830f0b52 0x6ec2e4848b0e02 0x1c8a187c5b90aee)) (q (w 0x150c18785ef0d86 0x17d2187c01d0916 0x12aa187c30f04a2 0x120c1f1814d08b2) (w 0x3bc05e84b302fe 0x49408f804b009a 0x148c20a85ad02c2 0x4dc2af85db0b26))) (q (q (w 0x119c0d683ef081e 0x179a026c13b092e 0x103c2bb855f0b5a 0xc1c21341ad835a) (w 0xf3c207816102c6 0xa1c09783a6860f 0x10bc23985e70d86 0x26407680c5018e)) (q (w 0x157c2ed8593060e 0x8c217431f8276 0xfb431280f10a8e 0x6b42f7831f0096) (w 0x150c00e830f0aee 0x58c00b8438863f 0x5fc018822f0336 0x130419180a7034e)))) (q (q (q (w 0x17f428181b90942 0x157c2ed85930a46 0x15dc27e80bf035a 0xfbc20c840f0b72) (w 0x4ec2498671079e 0x5c32981a0802f 0x16542ee814108ee 0xc3c00e831f0a86)) (q (w 0x138438940178476 0xfb4183809901da 0x176c2c9831f002e 0xc3c2bb855f0276) (w 0x1b1a00bc543003a 0x4c4092811f030e 0x5840b18505026a 0x176c2c9852302e2))) (q (q (w 0x12c039855f0276 0x3b4078803901ae 0x4ec1e7840f0132 0x69c0cd41418aee) (w 0x4ec2af83cf0832 0x17f20d3c5930bb6 0x5040d381b908d2 0x13f405f85950bba)) (q (w 0x5c03785b90aee 0x5e187801d0a86 0x4d409b81fd0389 0x126c28d84950982) (w 0x13f42f382d7050e 0x3b421780bd0706 0xc14052804b00c2 0x157c09d85db0c6e))))) (q (q (q (q (w 0x992030c5a900fa 0x121424d85fd059e 0x136403e813b0556 0x15dc2a185b900c2) (w 0x5c2e4830f003a 0x126c12981c680c3 0x111c2ed82d704d6 0x50609d8499049e)) (q (w 0x1be11d806f0575 0x50411f8075060d 0x13f416b84c104d6 0x176c2c9807d00de) (w 0x4ec24c84470abe 0xc3c00b80610b92 0x742bb85430b72 0x95414f82ba802f))) (q (q (w 0xba421e40618476 0x172418b85dd0b2a 0xeda030c01700c2 0x1842d4801d0d86) (w 0x944026406f802e 0x6b203ac5ef0aee 0x1f62f785c90376 0x1f4111848b0099)) (q (w 0x15dc2ca80750bea 0x1842d4806f0bde 0x1412026c543003a 0x5c42fe853d0e36) (w 0x2f427e864308f6 0x94407783df0926 0x17d42f7813b00ba 0x15dc2a1806f02ea)))) (q (q (q (w 0x1842d48017003a 0x196200bc04d0972 0x93c14d849b05a2 0x4fc001838a803b) (w 0x1174316404d80be 0x48a030c01702de 0x177412c85a900d2 0x17d431680610b92)) (q (w 0xf9a00bc01702de 0x1a5c26e40618372 0xa5c09d8215072a 0x135c26884c9054e) (w 0x1c84269801709b6 0x123a037c4d10992 0x13741e882970276 0x5a03ac4db00de))) (q (q (w 0x1bc26e8075072a 0x16f2037c31909b6 0xd840f940758416 0x102c22284670786) (w 0x1bec32d846480fb 0xf6405b41238a3e 0x8426d84d50986 0x5c0c086c30772)) (q (w 0x2f407884c5099e 0x3bc06884c7007e 0x4fe28f846500a6 0x17426581750a69) (w 0x133c09f80a901e2 0x11bc130832e80bb 0x17542c68468827f 0x17c20a0c22d0b8a)))))) (q (q (q (q (q (w 0x5060a085f307a2 0x11a20d3c15b03ed 0x50409b856f0aca 0x16620d6c12f044a) (w 0xf220ddc59b07a2 0x14641e441c78236 0x4bc0d6821b02e6 0x50409b81ad057e)) (q (w 0x138c28c811c8283 0x5040d383db02e6 0x8b42e24141825e 0x6b6199870e834f) (w 0x7ce0b9818f0e31 0x7cc0b9818f0791 0x63c22d81a083e7 0x15e20f9c1f307b6))) (q (q (w 0xe3a0fbc56b07b2 0xabc18b41fd82b6 0x1122111c4e303f6 0xc5c1c2822304fe) (w 0x5cc0cf839e845b 0x69c0af86a2845f 0xe3a0afc22d0d36 0x5c0af81f70d56)) (q (w 0x8b40f9815b045e 0x38e071838e82bf 0xc740b280f306a1 0x1a8c00b83cb024e) (w 0x3ce34d81a70282 0x59602781750919 0xe4c1c7824503ed 0x56c351831d0786)))) (q (q (q (w 0x50434d81a703e6 0x3cc1b08173002e 0x3ce111815f02ca 0x1f20a0c0d701dd) (w 0x5140d88565017e 0x3c2c6857f09d6 0x57c11181f302b6 0xc5c16783bf08d2)) (q (w 0x3cc19883770e02 0x1084189407d8446 0xdd403e82eb0cc6 0x1f607982230662) (w 0xd141e1870b0745 0x1f603e822301e6 0xe92079c2490721 0x4641d24145832a))) (q (q (w 0x654179415f8236 0x1f410483db028a 0x50203ec07d0436 0x8e421e41418c4a) (w 0x46c10d81bb062e 0x1864208865482cb 0x1f408d836d0122 0x46c224409182ca)) (q (w 0x16420b2c31702ca 0x2440b2859907ae 0xf5c0a885908123 0x5461a685990376) (w 0x9a2048c0910341 0x1f40ad832d023a 0x57c329821a823b 0x57e03e81510122))))) (q (q (q (q (w 0x5961ff8119038d 0x5cc0b2819f0239 0x54431a834b06de 0x246048815f00fa) (w 0x2f416182bd0805 0x10c20481b30886 0xb3c0b982ef035a 0x1a6c0ad83c70142)) (q (w 0x11fc09786a306da 0x138c1ed86310416 0x10e361807d0122 0xf2c021816f0035) (w 0x7641d2407d87b6 0x10c00d816f02d6 0xfc41d240918796 0x10c00d816f02d6))) (q (q (w 0x5ac0a240a18796 0xf2c021801b02de 0x50403480f2823b 0x16c41e282f9009a) (w 0x5b418680a1023a 0x6c0b7809100fa 0x86a03ec3cb0086 0xf2c021801b02de)) (q (w 0x34c202404380fa 0x78c0f2830280fb 0x1192048c273062e 0x5741aa40a181f6) (w 0x10c0e084750302 0xcbc02786d881e7 0x123c203849a809f 0xc4208ec0430542)))) (q (q (q (w 0x10c1d641458086 0x576021849a82a3 0x4aa0afc043084d 0x10c247412b8086) (w 0x65602183ce82cb 0x124a0d3c04308e1 0x10c24c41ad8086 0x70602184968377)) (q (w 0xe220e3c04308bd 0x10c18541e38086 0x7ce02184c083cb 0x142a0fbc0430829) (w 0x10c1b542098086 0x88e021851a8437 0x14b2053c043014d 0x10c29d422d8086))) (q (q (w 0x8fe0218322845f 0xa1a012c0430049 0x10c24a42458086 0x94602182748493) (w 0xa02132c04308e9 0x10c0df42698086 0x9ce02182ac837f 0x86205bc043016d)) (q (w 0x10c01742198086 0x76021801c805f 0x992021c043060d 0x34436e4275825e) (w 0x6d42d5813d019a 0x150209ec3e9027a 0xecc02f80690ca2 0x17e0b783e901de))))))) (q (q (q (q (q (q (w 0x4ec16c82350375 0x11ac06186ae846b 0xa040b781d88503 0x81405e82350c8e) (w 0x1a8409e84570d1e 0x3341f480d102d2 0x6040af405f80be 0x70418e86f8827b)) (q (w 0x6940c6827283b3 0x6360ca83ef02fa 0x15220d2c3410671 0x9ce2b985710e2e) (w 0x1c22140c2cf02b9 0x60405b42878a3e 0x3e4144855c8537 0xaae0ae8255053f))) (q (q (w 0x1584156c3c10ac5 0xa5c09d82aa855f 0xaac20685528557 0x155c2a684e50a9e) (w 0x39c22742ab859e 0x1a341c382148577 0x14942a8855d0492 0x7a410181e70c1e)) (q (w 0xa5c167854d0aae 0x69c184856104f6 0x82c12342bf8ab2 0x19a40678551057a) (w 0xb3c180824b00ce 0xafc2ab82bb017a 0x1842b180bd0556 0xb3c2b084e50a92)))) (q (q (q (w 0x92e09d81bb088e 0x57407b86390989 0x1842b1840d0aa6 0x15342ab85610496) (w 0x139409d8297059e 0xa5c140424b8a92 0x15342ab840d0aa6 0x13140f684a48503)) (q (w 0x154c14080f701f2 0x15342ab83af081a 0xa0607b83d283db 0xa5c2b081ed0559) (w 0x4ec18b81ed89ca 0x90c10a829e8557 0x4ec27282970d9a 0xd941e242158ac2))) (q (q (w 0xaac2a982150ac6 0x7b609d81ed0ab2 0x90e18b82158496 0x8f20edc1db03c1) (w 0x4cc1cb8213064e 0x76403d834f0272 0xc242838559062a 0x70423381a70d5a)) (q (w 0x19f40a481d3087e 0x1ee1a6854b0aaa 0x1684147413383f2 0x80c099855b0572) (w 0x4ce2a8854d0aae 0x4cc0f3827d0789 0xb741e3836103b6 0x158c16782d705c2))))) (q (q (q (q (w 0x155c2b0828102ba 0x152409d82970a9a 0x154c07b80ad03da 0x182056c4e50486) (w 0x5c41f5406185c6 0x51407c84a50267 0x156c12e807a8273 0x15741e3836106e2)) (q (w 0xb5c16e85510316 0x1842b182150272 0x8ac2b081e5089a 0x154c05684c5054a) (w 0x155c0f685490486 0x4ec27282970a9a 0x89c20f866880c3 0x3e426284a50d3e))) (q (q (w 0xbe4157407b81ee 0x18409d8297062e 0xa84158855880c3 0x12940ba855d0ac2) (w 0x154a056c13b01f6 0x155c26280ad0892 0x28c2a941398a9a 0x155c09984a501f2)) (q (w 0xb1a051c1390a9a 0x154c09c83eb02e6 0x52605184e505f2 0x15e074805701bd) (w 0x3ac03880470d31 0x11c02983bc808f 0x1b5c0138057056a 0x52425285570a9a)))) (q (q (q (w 0x9e09c80a309ca 0x11e0138705067d 0x3ec262865707d5 0x129401383170aa6) (w 0xfac2624027808e 0x12940b8855301ee 0x139418b855301f2 0x154c03d82fe808f)) (q (w 0x11e2728047004e 0x15e18c8061002d 0x55c0724047808e 0x19a2030c04707d6) (w 0x1c618282b50cea 0x154c13680470706 0x153402380610d12 0x18609984a50aae))) (q (q (w 0x2e431f831b028d 0x18406e80930266 0x1ee023869901da 0x1ec06380b501d9) (w 0x23c0388061008e 0x1312030c04700c2 0x1862a98061015a 0x11c2a685570a1d)) (q (w 0x184c0e0404780c2 0x1c6025820880c3 0x3203dc4330b5d 0x1bdc2b5400d833e) (w 0x10642288490811f 0x11ac2d1864b032a 0x5b437d851f0036 0x178a049c13b0cb6)))))) (q (q (q (q (q (w 0x121c14d82090e46 0xe9c1f840a38036 0x5bc0348167015b 0x28e0d0804b0146) (w 0x1bb407881890c91 0x12405e80e0816b 0x68435580a30326 0x168c04780b50d86)) (q (w 0xbc432d82fd05f2 0x12601380930276 0x170426880fb0961 0xd413384ec811f) (w 0x23c02480c70a8e 0x9c17c865b0126 0x126054841a806b 0x242168127032d))) (q (q (w 0x65420c8013001e 0x23e0ea813b0a42 0x23c1d9805f01ad 0x10b2047c013001e) (w 0x1484097840f05de 0x4ec02f81b1032a 0x23c0bc81810a6e 0x75400482eb05ea)) (q (w 0x1a042248013001e 0x1332047c027006a 0x24e25684ef01ea 0x3d425884a90879) (w 0x13d422440a385ea 0x23c051803509d6 0x57c013408f80de 0x28e27381bd0302)))) (q (q (q (w 0x10c05781750049 0x6f4025805b03de 0x2a4273825b01e2 0x3dc27484f30ca2) (w 0x34404c80a2804b 0x112c02980ef01e2 0x3dc013851f004a 0x9601a808f059e)) (q (w 0x1922051c1bd0279 0x2be28f841f0a52 0x86405cc6c3074d 0x14cc02d81bd0286) (w 0x3b40788651017a 0x5c4024864904b6 0x37605785af0a3e 0x9c0f780f30085))) (q (q (w 0x37e0de85810b7e 0x2f4299809902da 0x37402980ef01e2 0x23c16780250a3e) (w 0x96047805d006a 0x12bc26780f509e1 0xd40478025093e 0x15ac173867e804b)) (q (w 0xa6c2e24035875e 0x67c371867904f2 0x29407680bd006a 0x180a01ac027004a) (w 0x129a047c6e901f2 0x12d206ec4e701f2 0x60405b84f901f2 0x142431c80bd01ba))))) (q (q (q (w 0x23c0b5827905ce 0x940138035033e 0x192a013c02508b6 0x176201ac0cf01a6) (w 0x1c1c2ef408f883a 0xdcc0d38607011e 0x46419881df0dd6 0xccc1e1813b0236)) (q (w 0x904104408f8662 0x386047850e81bb 0x7dc0ca804f07e5 0x3960478652809f) (w 0xd0a008c08f0021 0x23c37f40e9811e 0x3ce04785a281d7 0x30a08cc08f0879))) (q (w 0x23c00340c3811e 0x46e04781f0800f 0x32099c08f08d1 0x23c345400d811e) (w 0x4dc29c81f6811f 0x6f42e2816f0036 0x1398ad6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,11543978119),(6,11543978123),(8,12081004691),(10,657604719695413264),(11,114),(13,11677450286),(14,8275470735617547397922289581555737),(16,96218677174414),(17,13892771975),(18,1139532211961094177),(19,9335047882586253582369),(21,623989789920668042692085776523),(23,156547669297411121435583051938136097832974),(25,129660024460957366941220875),(26,986390583378493498),(32,13892804747),(33,247607957420761704118930817038),(35,442401),(36,123155436879968),(38,15772016779),(39,927820692236656682),(42,129206508986507),(43,1843254),(44,1139542662825017516),(46,123155504046104),(47,1532079),(48,2940990),(49,76171182131329593450250374),(55,15100739608),(56,78621994049583),(58,15771975755),(60,34458075608697675058839579),(61,8265123215508995792923),(62,14698274955),(65,873796744135131270),(66,1058466322848080019),(69,5755947164180303822876),(71,1013431426891849922),(72,9298172442926432616593),(73,8043483061251782426657),(74,54407454853935372958834831),(75,995394484165582994),(80,45944568216195854193926161),(81,63225878470678),(83,32989308600346),(86,626470203766489516146769084554),(87,123160000340064),(90,8264798949741843005473),(91,481917599077490714),(92,1058465773025312906),(93,7969898747490334834833),(96,122407096840672632358789126),(97,1474731),(110,463914197093638191),(111,344402977237397256940448430602091401265174),(112,15101083805),(113,9335137997462640672942),(114,139103321997465),(116,12081062060),(117,123708078530713),(121,1532061),(127,80273610948643),(128,2089335797133173826439968242941962),(131,29922832695026112912244742),(132,12550545547),(133,873792345753075846),(134,873796743799586950),(135,124804368777350),(136,14905419600110310195234),(137,129207784128651),(138,873797843311214726),(140,15101165762),(141,8892375600152152965314),(142,9334597490182419906585),(145,86321864515608),(149,3383358),(153,16980385986),(156,1085496168090648672),(157,63),(159,1080943081916063783),(160,981886983818297482),(161,102266259734699),(162,1585320401323098144),(163,131956429406352),(165,7969939309027394789510),(166,1414190210337841178),(168,206716307046488),(169,12483674283),(174,436899747295903776),(175,34088551858198),(178,66528238829630),(180,932341339932147846),(187,131957301559440),(194,12081062034),(196,680122717831962657),(198,34760565286481620881547311),(202,3539006),(204,1396198905330753591),(210,108203325485551235583762470),(211,3440702),(212,107212048482320),(213,1414162721943142426),(214,3407934),(219,102816485294234),(221,3506238),(223,623984045235574534627597467680),(226,2150183032896596138257680794451978),(227,3948017612972844769342),(233,14794739153262386675778),(236,4243237584543737692202),(238,1135030815786868892),(241,940939013525403965817992208413),(245,14698127495),(249,3394610777814538248221),(250,1135039055613591614),(251,34088014921766),(253,1908961),(254,1053945129088679983),(258,102814740168732),(260,56628540203022),(267,1135030266030686301),(268,579423645831947342402778808346),(269,63140865388219903370051416335550316610),(271,14698537099),(273,436899196801892378),(274,1532074),(276,1085496167688167622),(278,106393072869272050417238048),(279,517946946456313882),(281,1053944575104409658),(282,4612167953620597448730),(283,1080987069697179706),(284,16175046861),(287,14020088505352482938909),(290,463901001343385614),(292,414381199000584218),(294,113813011087535),(296,1360215742808973326),(301,13892763793),(306,517946396431958042),(308,481939041164967978),(309,12765583798204147130397),(311,113809252540462),(312,14832787611),(313,108207494769468566795665455),(314,770178762158825498),(316,16980467885),(319,1597518),(321,131956428898358),(322,13020651674),(323,1008892637992853600),(324,16173678608),(325,8633783371911648034922),(326,14698438810),(328,82469412519982),(333,4243233054552609906714),(337,123709622419576),(344,544997684231733310),(350,1558296054712582170),(352,16980476084),(356,131956429406262),(357,12987070831177367224352),(358,120410617757883),(365,122408351372412926619615298),(367,113652604410429874111316029),(370,2515266406971510306941989988876316),(374,3416427),(379,12765583798203610259485),(386,13892788359),(388,3449191),(394,128650578780214),(400,194621209362531),(404,1558330689396105290),(413,13208413754460270542886),(427,13892968595),(428,1135039063265132714),(444,13651725653608265285682),(445,1135037413930541228),(446,1135039063399170220),(453,96218677100678),(460,113811198918790),(462,2515308503280075497729613917339700),(464,1053955569616691217),(467,8670987648019868237962),(472,932330345151381558),(475,8670987648569691291822),(476,129207784136843),(477,7600716163088030679153),(480,563016481593032766),(486,927825092631789585),(489,4612122915973915475997),(494,14351864145614343323654),(496,14315123789751604543522),(498,15089733908562725388294),(499,4612231017210392854588),(500,1433735),(503,3547451),(506,3350797),(512,13097638680886774136866),(517,12765628834750780792858),(519,3547439),(521,37783396492986988307603485),(523,1053944571010342955),(524,3547447),(526,16175169736),(527,14698029195),(530,80273610948709),(534,80273610948710),(536,1080944184179867760),(538,1008926723457204320),(539,8670987639222433071242),(544,128654941454442),(547,3514715),(552,5387070839942736633895),(553,3514721),(554,707145415577878648),(555,1053922586415644778),(561,12550643865),(567,131948911910951),(569,13892763783),(572,129206173646957),(578,4612122917624927993888),(579,131953073520784),(584,1396179110363324454),(591,702645114417979425),(593,1080966171660337169),(607,98965778079823),(624,981886983818403975),(648,10335953035),(649,8633913992245169840270),(650,1053962719596781674),(651,139104060342452),(655,1187975),(660,1794195),(661,11745280145),(664,8264798949191550115857),(665,1008891537675518010),(668,123151745146919),(674,1080992563093913697),(675,10537255051),(707,1360145915297783835),(722,15772180650),(726,11142315362309506523183),(734,15772237994),(741,1080987062314328081),(772,13872496542763753201752),(778,114852565094406981922807837),(781,1080966725309087856),(782,13208332681418425950255),(785,8855419025868775497821),(788,1360145915297783822),(789,12550643862),(791,16980386011),(793,1058469622188753101),(795,1253518),(796,1261721),(797,13892968602),(798,123705326993544),(802,981864992377716826),(803,1134987379708313724),(804,1008886590141939808),(805,837749804301860922),(806,837755852756664378),(808,1532051),(811,16980345005),(813,1286291),(815,702645111263797276),(819,1843289),(820,80273610948662),(822,11745280135),(825,113811198787734),(827,13893066891),(829,96217066496016),(834,10336018579),(835,12550611091),(838,13208413754460270772294),(839,102814740168794),(841,14698070163),(847,10268844167),(848,927821796849270862),(851,13892821131),(854,3449203),(855,12550832298),(856,11745304711),(857,14497112214),(858,1080983767000817754),(860,1080992560543703057),(861,1134986279055695888),(862,119852807610407),(863,1228939),(865,227),(866,1693419988130209817),(872,13651153631026661179442),(874,11208343687),(876,113254932537383),(879,13892796561),(880,67707889381477186628796509),(882,47153494062834282639663137),(884,98967590404112),(887,8053448743),(888,129207314800775),(889,1695879),(890,1053900590612340775),(893,10537279627),(896,16980385949),(898,16980345013),(905,927837190817448070),(906,131953476337776),(909,1139544862251368629),(910,8855491099955487432747),(913,9335137998015013798062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x14bc09380610679 0x16240e481c302de 0x1a342cb413d8276 0x1840e481c30b12) (w 0x152c09d813d0b1e 0x196c28f845480c3 0x4bc03a82bc827b 0x6ec10c8265088e)) (q (w 0x5c03d85af0aa6 0xb4c168839c80eb 0x4ec0dd414980c2 0x5d609d819482af) (w 0x57a0c5c13b0255 0x20c34941938276 0x6cc002800b0026 0x65e09d81ac8107))) (q (q (w 0x1c52041c0cf0105 0x2640af41ad833e 0x15740c080cf01da 0x4ec00b80830aea) (w 0x57e03580ee8107 0xb3c31183170b8d 0x6ce34280c50106 0x18f40a582070529)) (q (w 0x22403f809f0552 0x8fa044c685000a 0x1c74244820b08f2 0x29c09581f3025e) (w 0x6e404180bd0b6e 0x4ec00d813b0aea 0x2241ab80e50bf2 0x13ec002861b0026)))) (q (q (q (w 0x2260d98685018a 0x13ec07c825b096d 0x97c0e240f98b8e 0x88c0ae8031026e) (w 0x6c0f982450492 0x18dc25b804b00d2 0x179411d85d704b6 0x8bc00b40318276)) (q (w 0x57609d815c837b 0x15d405e80310b6d 0x13ec04180050c36 0x22407c85c70366) (w 0x1574342809f018a 0xd740ac81ac8063 0xbdc205820b0bda 0x6ec1328447025e))) (q (q (w 0x2f42db80170276 0x20c002861b0aea 0x157434280c509f6 0x169c04485c70366) (w 0x11bc24840318062 0x15740ca84190036 0x9d41c540898276 0x2243398069017a)) (q (w 0x1600b80050aba 0x10642ae846f0335 0xd5c00d813b032a 0x1609d80050132) (w 0x4bc2fc80ad0341 0x5c361826503c6 0x6ec24483ef088e 0xc4005812b032a))))) (q (q (q (q (w 0x196c27d80bf000a 0x4ec2ae80830b6e 0x143288574800b 0x2e09d8162800b) (w 0x66a018c13b02c1 0x4ec0ce40838276 0x2b609d83c08113 0x59205fc13b0909)) (q (w 0x4ec0d340f98276 0x58609d81c68257 0xb920b1c06107c9 0x1840e9416580c2) (w 0x66e03083dc832b 0x6a000c0610001 0x184080401b8276 0x67603082da8203))) (q (q (w 0x7da0d3c13b07cd 0x18410d41b38276 0x30603080c08377 0x7d20e0c13b0561) (w 0x4ec1e941c38276 0x71e09d8268838b 0x8620dfc13b037d 0x18401741c98276)) (q (w 0x4ec00e402f8276 0x4ec045401d80c2 0x18409d80428117 0x18609d811c8087) (w 0x762027c13b009d 0x4ec0c6411d8276 0x1d609d8074831b 0xec209dc0ab01d9)))) (q (q (q (w 0x60c05b41d38046 0x5d420782508307 0x766207817483ab 0x5a2050c0a10029) (w 0x2f413241db8daa 0x6c09381b283bf 0x786216812f0cd2 0x2f43348265002d)) (q (w 0xb34325812f051a 0x79608581cd039e 0x3ba0f3c05f03c1 0x4bc13280bd02ce) (w 0x79c334864b002e 0x1c140d0416783c2 0xa8407c41e7804a 0x2b20f6c4bb0d76))) (q (q (w 0x1bec09e86470542 0x196c0f381ed0a3e 0xf1207dc01701f6 0x3e42808393004a) (w 0x3ec32f84ff015a 0x5a012c0f7002e 0x151c0c440f78146 0x106404440f981e2)) (q (w 0x3ee09384908113 0x17424f413d8832 0x19c050405d861a 0x127407c83cd0d4e) (w 0x9402e865b0246 0x17603784ce804b 0x1922037c65b050d 0x196c353804908e6)))))) (q (q (q (q (q (w 0x3e609c85ca8143 0x5d420c8491002d 0x2d4032801b0a72 0x324063856b0c92) (w 0x94037865b008e 0x12bc2de80f8816b 0x3bc01e803b00de 0x167c05a80ed0092)) (q (w 0xec0da80250142 0x2d407680ef0092 0x1444324403d804a 0x147c0d186510a66) (w 0x13c40dc81bc816b 0x5a07cc56b00f6 0x11c07c85cd01be 0x5b4012856b00f6))) (q (q (w 0x17427880f5095e 0x26405a80af004a 0x3d4257805301e2 0x9402e803d09e2) (w 0x8bc06d807480a7 0x14c024825b002e 0x2bc05a856b00f6 0xf427880f5095e)) (q (w 0xf6012805d008e 0xe340cd832b07c1 0x40c0c08131026a 0x15e4056857a80a7) (w 0x4d4083805280eb 0x49408f80750262 0x103c35680310016 0x4ac0c38017052e)))) (q (q (q (w 0x5c4008831902ea 0x12c00980730266 0x5d2005c14101ae 0xd400b842d027a) (w 0x66a018c0470a52 0x28c09a809d0136 0x3fc1fe801704ca 0x36432d864d01fa)) (q (w 0x11c05e80310016 0x1b401e802500ba 0x3dc325400b8a3e 0x2c07680990152) (w 0x6c2005c51f008e 0x147c328815b03c2 0xc40c780e88063 0xaa005c00b02e2))) (q (q (w 0x107c2888133006e 0xf4005800f0df6 0x129c07a84e68017 0xa9c0fd811a8057) (w 0x13ea018c319062e 0x121a01bc4b701ea 0x14e005815b06fe 0x1740298031006d)) (q (w 0x14e005803d004a 0x1ce25480f509d5 0x2c012805d00a6 0x5c04c80a280a7) (w 0x166a03ac5650d66 0xa8c00b81e7015a 0x11c0eb8075052e 0x14c0708075807a))))) (q (q (q (q (w 0x3d4280407b807a 0xb6404540a9897a 0x56c24340af834e 0x6ba06dc00b016b) (w 0x26401d819302f2 0x19dc068871301de 0xee023815b0006 0x2b206fc13b02bd)) (q (w 0x39c00f8295052e 0x812056c15b00d6 0x3c4055801501ea 0x32413880a9015a) (w 0x56328815b01be 0x2b611d827f0061 0x4cc18b8015002d 0x2b406f80c900e6))) (q (q (w 0x9402e80db0076 0xf403d800b02b6 0x13fc07a84ba8017 0xf40708052802b) (w 0x1d2005c00b0b32 0xee005801b00be 0x22a029c3190079 0xdc00b80930826)) (q (w 0xc5c0b780a9011e 0x5402f802b0266 0x9402e804701c2 0x2c00d803b00a6) (w 0x2c00d816d007a 0x14e404481748017 0x140404584fa802b 0xae0ce8110804b)))) (q (q (q (w 0x6c01bc2090859 0x18dc01c804b060a 0x1c035403b8c72 0x18dc01c80110076) (w 0xf632b803b8c72 0x5cc17d81770a2d 0x11c01e803b004e 0x9e00b800b033e)) (q (w 0x5bc0d687010a61 0xee0cf816b0dd2 0x35c372862f0869 0x5ac35880110076) (w 0x18dc01c802700be 0x9e005819f0c72 0x5c400d8011006d 0x67c013852b0a3e))) (q (q (w 0xe402580a5008e 0x9e00586390c6e 0x6b201bc19f0015 0x5bc33d86a104b2) (w 0x82400d826f02d6 0xee023804b085a 0x5ac1ac81d50035 0x4401ec0c302e6)) (q (w 0x12c361803b0ca2 0xdc31c86370072 0xf2008c00b004e 0x94201dc04b0d86) (w 0x12c23180c3074e 0x29423986390072 0x1b0c31b80650036 0x138406182248073))))))) (q (q (q (q (q (q (w 0x1a01cc6390072 0x18dc31c80d50076 0xec0ec80388077 0x2c01380370022) (w 0x1600284308017 0x3bc0b381b70129 0x118c06480ab0df6 0x19a2008c62b0ca2)) (q (w 0x196c04c864b01ee 0x112013c6fb0a3e 0x83c01980a7029e 0x26c1fa8163026a) (w 0x55c127801d013a 0x48c0cf84be803b 0x3640058043003a 0x3fc212866900da))) (q (q (w 0x6c28f865b0df6 0x12c02d86a10c8a 0x3c412d80bd0196 0x1bec325802701da) (w 0x44037851f0cb6 0x3b404f828a8023 0x31c0628456803b 0xaa00ec69f003a)) (q (w 0x5cc35c40278736 0x32015c19f0882 0x42422b400d82e2 0x52a019c69f0d0e) (w 0x96c076807f0176 0x98c0068457013e 0x1a7c0ab844704d6 0x16d40198573052e)))) (q (q (q (w 0x57400e84f90a2a 0x16d400e84f905ae 0x12d2006c00b0a2a 0x1512006c00d0056) (w 0x68200ec16f02da 0x1dc053402b801a 0xfe4098808d0326 0x5940ca8027076a)) (q (w 0x7fc1188277025a 0x2cc0a286c502a2 0xfec226847d0162 0x1474159818b0542) (w 0x7400d800b0ba6 0x156c00684d50be2 0x52200ec02b030e 0x1b140a882010146))) (q (q (w 0x11f405982cb028a 0x16d40c583fb089a 0x156c00585d3003a 0x3426a85f10542) (w 0x13e200ec02b030e 0x7600e857301e6 0x31c22b86f30741 0x196c00880ed096a)) (q (w 0xc3427c801d0132 0x71403085f2803b 0x742f882a10016 0x16ba006c00d09aa) (w 0xa740dd401d8392 0x122416a80bf0532 0x342e240278316 0x11bc12a86d8801b))))) (q (q (q (q (w 0x14400083f68057 0xce05e86de8003 0x2642b881270105 0x10640b6801b04b6) (w 0x8c228403782ea 0x5b400d80550106 0x20404c81750832 0x6a011c6df04b6)) (q (w 0x534200403982da 0x71c1a983250642 0x64000811f005a 0x5fc2d686290366) (w 0x4dc05b810502f6 0x8ec01c80370536 0xbb40ba83ef081e 0x34019806d032e))) (q (q (w 0xa4c12640018046 0x6611d801b0522 0x8e067808501d9 0xedc01186f1021d) (w 0xacc10e801902b6 0x76c2894019843e 0x8e31d806906ae 0x942016c6f30069)) (q (w 0x6c07780338096 0xd610f80190046 0x3bc03385290c95 0x3b2016c21f005a) (w 0xde14d80bd0332 0x340ba8419005a 0x87c00c80230036 0x1bcc0b34019802e)))) (q (q (q (w 0x860348021009a 0x8c001803f0731 0xd5c07880210007 0x128a010c63b00d2) (w 0xb625386c30e46 0x3ec216865b09ed 0x82c11086b505ee 0x9e40a186f30b7a)) (q (w 0x111c36187230036 0xb40ba841902ae 0x1c4078402d8042 0x6c2e180150132) (w 0x84016856b0302 0x9e1ca8026802b 0x129c2bd82610af2 0xb61a6856d0ad2))) (q (q (w 0x9a01cc6bd0921 0xe4377813f06fe 0x124409385cf0bd6 0x6c01681750832) (w 0x6400a8021069a 0x284278402d8002 0x15ac2d785cd03c6 0x55c2238015005a)) (q (w 0x62c244817507de 0x15d2000c0190002 0x15c42bc81a50452 0x15c430e833503d2) (w 0x4ac184823304e6 0x5d420c801b006e 0x640008021001a 0xc31d4001802e)))))) (q (q (q (q (q (w 0x5d420785ac8007 0x6609b81b2802b 0x861ab804d02d1 0x19a2016c16f0e45) (w 0x87c01a80cf0de6 0xd60008175081e 0xa0c12d81d30dbd 0x63415b81aa8077)) (q (w 0xf60ba83ef02fa 0x44408080c10305 0x158c0138560807f 0x15442aa86c30e46) (w 0x5bc00b834d06fe 0x532013c03b0aa6 0x84401e803f0b0e 0x484094840f07de))) (q (q (w 0x47400c8175038e 0x15642838555062a 0xc00d8417002e 0x15242a88027001a) (w 0x51a000c001006a 0x9e000801982da 0x1244013802b0035 0x40ba8419046e)) (q (w 0x3b43368434804f 0x14e400d81930132 0x6040ba84190922 0x18a015c0270ad6) (w 0x192a01ac52907d2 0xa5201dc42d01f6 0xa5c162801f803e 0x147c0df80ed01e2)))) (q (q (q (w 0x10dc01d81eb0156 0x1064294816f0036 0xb6361802d02ea 0x1b0c01680d30225) (w 0xee0b7801a805b 0x5d420c84910a72 0x4015802d0ad6 0xb61dc81128057)) (q (w 0x15a201ec1530171 0xe60ba84190072 0xe9c076812f03bd 0x14e400d804d0092) (w 0x5d420c86c30922 0xac00080270ad6 0x5bc016803c804f 0x401580270d86))) (q (q (w 0xdc00c801a804f 0x8dc0ba8419001a 0x94200cc0270002 0x5bc00d861d0482) (w 0x4ac1848175081e 0xae11985710ace 0x3401580370075 0x9c00081750832)) (q (w 0xb22006c0170032 0xa2200cc00d0002 0x642a7855304ae 0x1692000c00d0002) (w 0x4c004800f02ce 0x6633381c0801b 0x9e00c85910265 0x4ca015c5990265))))) (q (q (q (q (w 0x401580270b16 0xdc37a8490804f 0x9ca015c1750832 0x15d42b885790682) (w 0xae09583090056 0x15e41ca86670c11 0xb62ba857b0ae2 0x46201ac07d0069)) (q (w 0x17ac36882630c66 0xd400d81270dde 0x106401681810922 0x1ab40c5847d02ea) (w 0x7941af40358256 0x240078013039a 0x9c00b86c3006a 0xd0416f40358002))) (q (q (w 0x15d42bd8579015e 0x17aa01bc1270922 0x15c42f4803f8c2a 0x11b423e8489006e) (w 0xe40ba818b0832 0x38401080250036 0xd400080170de6 0x78c2dd4021804e)) (q (w 0x16ca01bc5790bfe 0xdc00c8571007e 0xfa400280e1004a 0xfbc0ab8447009a) (w 0x160c5848902ea 0x29424383b90a21 0x1b0c002803d0d7e 0xd40008021002e)))) (q (q (q (w 0x5641be4005804e 0x7340eb816706b6 0x744004800f0026 0x6a002c027000a) (w 0x87c00b80230056 0x3bc02081408043 0x5d420780eb0066 0x121a011c0030036)) (q (w 0xc01180e10122 0xfa41dd40038042 0x6c1bc807d02da 0x14a4016802b0302) (w 0x1ab40c5847d002e 0x70a001c0030256 0x38401280370cce 0x5d41f78157088e))) (q (q (w 0x5c001818b0912 0x166400c858a8007 0x400280030b22 0xc40004003804e) (w 0xd7c2c640058006 0x59c0b7801b002a 0x4c0e685650b16 0x140e88009001e)) (q (w 0x56c07140038006 0x5602f801a800b 0x1a000c00b0001 0x2c001400782e6) (w 0xc02b80008007 0x2001c0d50003 0x324000401781a2 0x6e06680008033)))))))) (q (q (q (q (q (w 0x2010c1b10001 0xa1400040238d1e 0x9e1028000804b 0x2015c6af0001) (w 0x14000402d859a 0xce0fe8000800b 0x200ac0150001 0x8d43504001844a)) (q (w 0x5c05e80270046 0x55402c40238036 0x64438d40278582 0x612019c1170066) (w 0x160028087031e 0x5c086810b0041 0xd601280218036 0x5c1d3812f009d))) (q (q (w 0x9400180150d86 0xaa01bc0350a3e 0x160028033004e 0x51c00e80070459) (w 0x147c01b8005042e 0x2f400a815708a6 0xd401280030032 0x143798020800b)) (q (w 0xe9a002c00b004a 0x6c00b810f0216 0x191a003c0250006 0x6c00b84570046) (w 0x860998004803b 0x3c2011c51f0069 0x8e4181827b003e 0xc18b80ab04e2)))) (q (q (q (w 0x2d400280250032 0x8400a8023000e 0xc5c1bd841c800f 0x7428f80b502e6) (w 0x5401081dd000e 0x9400280030032 0x67c0618000800f 0xc40024001800e)) (q (w 0x540108091016a 0x940018019000a 0x25c31e40078002 0x24418b81dd0052) (w 0x1c0728305022a 0xc00c801b0002 0x60028025002e 0x73c00040038012))) (q (q (w 0x1e0e58000800b 0x2004c00f0001 0x734000400f8026 0x5e28680008027) (w 0x200dc5850001 0x37419d400d801a 0xc24218857d0b32 0x42c581270256)) (q (w 0x19a400780090006 0x5400780030012 0xaf403c815c802b 0x162c370802f02c2) (w 0x94c223800b0022 0x55c12b81a9049e 0x1634016857f041a 0x6c2c1857d001a))))) (q (q (q (w 0x3c0018009002e 0x2e00980050002 0x2f400c86e10815 0x15fc005804b01de) (w 0x16340ab8447005a 0xc004857d001a 0x4c0028001001e 0x19a4104858a8017)) (q (w 0xc00780090002 0x3bc16783288007 0x2c001804b062e 0x15fc1068157088e) (w 0x342c6857d005a 0xec00980050002 0x1c0098247002a 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h40 h55 h59 h61 h79 h80 h94 h95 h96 h107 h111 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 Z1815 34),Z3489,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z443 65),(R u98 Z2161 98),Z3860,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2379,Z3960,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1248,(R u40 Z2871 40),Z4085,Z1248⟩⟩,⟨⟨(R u65 Z128 65),Z1894,Z3594,(R u65 Z128 65)⟩,⟨(R u107 Z542 107),Z2242,Z3899,(R u107 Z542 107)⟩,⟨Z924,Z2512,Z4010,Z924⟩,⟨(R (R u92 (R (R Z1444 u84 84) u91 91) 92) u124 124),(R (R Z3013 u121 121) u124 124),Z4107,(R (R u92 (R (R Z1444 u84 84) u91 91) 92) u124 124)⟩⟩,⟨⟨(R u65 Z238 65),(R u40 Z1965 40),Z3733,(R u65 Z238 65)⟩,⟨Z637,Z2309,Z3921,Z637⟩,⟨Z1069,Z2652,Z4030,Z1069⟩,⟨(R u63 Z1571 63),(R (R Z3224 u125 125) u128 128),Z4134,(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 Z341 79),(R u40 Z2031 40),Z3789,(R u79 Z341 79)⟩,⟨(R (R Z718 u80 80) u94 94),Z2344,Z3942,(R (R Z718 u80 80) u94 94)⟩,⟨(R (R Z1153 u24 24) u55 55),Z2753,(R (R Z4048 u91 91) u124 124),(R (R Z1153 u24 24) u55 55)⟩,⟨(R u98 Z1739 98),Z3319,Z4152,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1839 98),Z3538,(R u65 Z27 65)⟩,⟨(R u65 Z450 65),(R u107 Z2205 107),Z3873,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u63 Z2390 63),(R Z3984 u91 91),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1293 18),Z2922,(R Z4091 u115 115),(R u18 Z1293 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1903,Z3632,(R (R Z190 u66 66) u84 84)⟩,⟨(R u107 (R u79 Z551 79) 107),(R u107 Z2256 107),Z3905,(R u107 (R u79 Z551 79) 107)⟩,⟨Z936,(R u34 (R u18 Z2560 18) 34),Z4016,Z936⟩,⟨(R Z1471 u61 61),(R (R Z3093 u28 28) u59 59),(R Z4111 u121 121),(R Z1471 u61 61)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3745,(R Z296 u66 66)⟩,⟨(R u79 Z647 79),(R (R Z2325 u111 111) u125 125),Z3927,(R u79 Z647 79)⟩,⟨Z1075,Z2665,(R Z4034 u91 91),Z1075⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u63 Z3235 63),(R Z4138 u121 121),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u79 Z346 79),(R Z2086 u43 43),Z3816,(R u79 Z346 79)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2357,Z3947,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2768,Z4055,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1746,Z3331,(R (R Z4156 u115 115) u124 124),Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1872,Z3572,(R u65 Z31 65)⟩,⟨Z492,(R u123 (R u107 Z2212 107) 123),Z3881,Z492⟩,⟨(R u18 (R Z900 u2 2) 18),Z2458,Z3994,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1323 82),(R (R Z2938 u59 59) u61 61),Z4096,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u40 (R u34 Z1916 34) 40),Z3639,(R u1 Z213 1)⟩,⟨(R Z588 u28 28),(R Z2275 u124 124),Z3911,(R Z588 u28 28)⟩,⟨Z1025,(R u98 (R u82 Z2586 82) 98),Z4021,Z1025⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3194,Z4126,(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R Z322 u15 15),(R u40 Z2014 40),Z3760,(R Z322 u15 15)⟩,⟨(R u79 Z658 79),Z2330,Z3933,(R u79 Z658 79)⟩,⟨(R u18 Z1094 18),(R (R Z2722 u55 55) u61 61),(R Z4040 u91 91),(R u18 Z1094 18)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u63 Z3265 63),(R Z4142 u115 115),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z2115 u121 121),Z3830,(R (R Z401 u80 80) u104 104)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2365,Z3952,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1222 88) 96),Z2787,(R Z4059 u115 115),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z1779,Z3341,(R Z4160 u124 124),Z1779⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1881,Z3579,(R u1 Z100 1)⟩,⟨Z512,Z2235,Z3885,Z512⟩,⟨(R u82 Z912 82),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z4004,(R u82 Z912 82)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2977,(R Z4100 u124 124),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1948 98),Z3670,(R u65 Z231 65)⟩,⟨(R u92 Z607 92),(R Z2297 u61 61),(R Z3915 u121 121),(R u92 Z607 92)⟩,⟨Z1043,(R (R Z2616 u55 55) u59 59),Z4026,Z1043⟩,⟨Z1510,(R Z3199 u61 61),(R Z4130 u121 121),Z1510⟩⟩,⟨⟨Z333,(R u40 Z2021 40),Z3773,Z333⟩,⟨Z671,Z2339,(R Z3937 u121 121),Z671⟩,⟨(R u88 (R u82 Z1115 82) 88),(R (R Z2748 u119 119) u125 125),(R (R Z4044 u91 91) u115 115),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u98 Z1732 98),(R u63 Z3270 63),Z4146,(R u98 Z1732 98)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z2148 98),Z3848,(R u1 Z424 1)⟩,⟨Z792,Z2371,Z3956,Z792⟩,⟨Z1235,Z2802,(R Z4063 u124 124),Z1235⟩,⟨Z1799,Z3417,Z4164,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1827 98),Z3495,(R u65 Z24 65)⟩,⟨(R u65 Z446 65),Z2166,Z3861,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2380,Z3981,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1254,(R (R Z2881 u24 24) u55 55),Z4086,Z1254⟩⟩,⟨⟨(R u65 Z129 65),Z1898,Z3596,(R u65 Z129 65)⟩,⟨(R u79 Z543 79),(R u107 Z2250 107),Z3900,(R u79 Z543 79)⟩,⟨Z926,(R (R Z2538 u115 115) u121 121),(R Z4011 u121 121),Z926⟩,⟨Z1447,(R (R Z3015 u121 121) u124 124),(R Z4108 u115 115),Z1447⟩⟩,⟨⟨(R u65 Z239 65),(R Z1984 u55 55),Z3735,(R u65 Z239 65)⟩,⟨Z638,Z2311,Z3922,Z638⟩,⟨Z1070,Z2655,(R Z4031 u121 121),Z1070⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4135 u115 115),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z342,Z2064,Z3801,Z342⟩,⟨(R (R Z721 u80 80) u94 94),Z2345,Z3943,(R (R Z721 u80 80) u94 94)⟩,⟨(R (R Z1154 u24 24) u55 55),Z2755,(R Z4049 u91 91),(R (R Z1154 u24 24) u55 55)⟩,⟨(R u98 Z1740 98),Z3325,(R Z4153 u115 115),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1852,Z3539,(R u65 Z28 65)⟩,⟨Z455,(R u123 (R u107 Z2206 107) 123),Z3874,Z455⟩,⟨(R u82 (R u65 Z862 65) 82),(R u63 Z2396 63),Z3986,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1297 18),(R (R Z2933 u59 59) u61 61),(R Z4092 u115 115),(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1905,Z3633,(R (R Z191 u66 66) u84 84)⟩,⟨(R u107 (R u79 Z556 79) 107),(R u107 Z2258 107),Z3906,(R u107 (R u79 Z556 79) 107)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R u34 (R u18 Z2561 18) 34),(R Z4017 u91 91),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨(R Z1473 u61 61),(R (R Z3094 u28 28) u59 59),(R Z4112 u124 124),(R Z1473 u61 61)⟩⟩,⟨⟨Z300,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3756,Z300⟩,⟨(R u79 Z648 79),(R (R Z2326 u111 111) u125 125),Z3928,(R u79 Z648 79)⟩,⟨Z1076,(R (R (R Z2697 u84 84) u115 115) u124 124),(R Z4036 u91 91),Z1076⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u63 Z3236 63),(R Z4139 u124 124),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z349,(R Z2088 u43 43),Z3823,Z349⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2358,Z3948,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2776,Z4056,(R u96 (R u88 Z1210 88) 96)⟩,⟨Z1765,Z3333,(R Z4157 u115 115),Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1874,Z3574,(R u65 Z32 65)⟩,⟨Z497,(R u123 (R u107 Z2216 107) 123),Z3882,Z497⟩,⟨(R u82 Z902 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3998,(R u82 Z902 82)⟩,⟨(R u92 (R u82 Z1328 82) 92),Z2965,(R Z4097 u121 121),(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨Z218,(R u40 (R u34 Z1917 34) 40),Z3641,Z218⟩,⟨(R Z590 u28 28),Z2276,(R Z3912 u115 115),(R Z590 u28 28)⟩,⟨Z1032,(R u98 (R u82 Z2587 82) 98),Z4022,Z1032⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3195,(R Z4127 u115 115),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z328 79),(R u40 Z2016 40),Z3762,(R u79 Z328 79)⟩,⟨(R u79 Z659 79),Z2331,(R Z3934 u115 115),(R u79 Z659 79)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R Z2724 u55 55) u61 61),(R Z4041 u91 91),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u63 Z3266 63),Z4143,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z406,(R u34 Z2119 34),Z3833,Z406⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2367,Z3953,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z2788,Z4060,(R u96 (R u88 Z1223 88) 96)⟩,⟨(R u107 Z1781 107),Z3368,Z4161,(R u107 Z1781 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1886,Z3589,(R u1 Z104 1)⟩,⟨Z515,Z2236,Z3886,Z515⟩,⟨(R u82 Z914 82),(R (R (R Z2487 u80 80) u104 104) u128 128),(R Z4006 u115 115),(R u82 Z914 82)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2978,Z4102,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),Z1958,Z3684,(R u65 Z232 65)⟩,⟨(R Z613 u80 80),(R Z2299 u61 61),(R Z3916 u124 124),(R Z613 u80 80)⟩,⟨Z1063,(R (R Z2619 u55 55) u59 59),Z4027,Z1063⟩,⟨Z1520,(R Z3200 u61 61),(R Z4131 u124 124),Z1520⟩⟩,⟨⟨(R u79 Z334 79),(R u40 Z2025 40),Z3784,(R u79 Z334 79)⟩,⟨Z687,Z2341,(R Z3938 u124 124),Z687⟩,⟨Z1129,(R Z2749 u119 119),(R Z4045 u91 91),Z1129⟩,⟨(R u98 Z1735 98),(R u63 Z3272 63),(R Z4147 u121 121),(R u98 Z1735 98)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2154 98),Z3854,(R u1 Z426 1)⟩,⟨Z795,Z2374,Z3957,Z795⟩,⟨Z1236,Z2804,Z4064,Z1236⟩,⟨(R u40 (R u34 Z1800 34) 40),Z3432,(R (R Z4165 u121 121) u124 124),(R u40 (R u34 Z1800 34) 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1828 98),Z3496,(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R u123 (R u107 Z2199 107) 123),Z3866,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2381,Z3982,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1285 u91 91) u121 121),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4089,(R (R Z1285 u91 91) u121 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1900,Z3613,(R u65 Z130 65)⟩,⟨(R u107 (R u79 Z545 79) 107),(R u107 Z2253 107),(R Z3901 u91 91),(R u107 (R u79 Z545 79) 107)⟩,⟨Z934,(R u34 (R u18 Z2551 18) 34),(R Z4012 u121 121),Z934⟩,⟨(R Z1469 u61 61),Z3085,Z4109,(R Z1469 u61 61)⟩⟩,⟨⟨(R Z273 u2 2),Z1997,Z3738,(R Z273 u2 2)⟩,⟨(R u79 Z645 79),Z2320,(R Z3923 u91 91),(R u79 Z645 79)⟩,⟨Z1072,Z2656,(R Z4032 u124 124),Z1072⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4136,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u79 Z343 79),Z2070,Z3803,(R u79 Z343 79)⟩,⟨(R (R Z723 u80 80) u94 94),Z2354,(R Z3944 u91 91),(R (R Z723 u80 80) u94 94)⟩,⟨(R Z1155 u55 55),Z2763,Z4052,(R Z1155 u55 55)⟩,⟨(R u98 Z1742 98),Z3327,(R Z4154 u115 115),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1866,Z3540,(R u65 Z29 65)⟩,⟨(R Z484 u2 2),(R u123 (R u107 Z2210 107) 123),Z3875,(R Z484 u2 2)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2435,Z3990,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1306 18),(R (R Z2934 u59 59) u61 61),Z4094,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u40 (R u34 Z1906 34) 40),Z3635,(R u1 Z207 1)⟩,⟨Z565,Z2262,Z3908,Z565⟩,⟨(R u18 Z986 18),(R u98 (R u82 Z2577 82) 98),Z4018,(R u18 Z986 18)⟩,⟨Z1490,(R (R Z3096 u28 28) u59 59),Z4113,Z1490⟩⟩,⟨⟨Z303,(R (R Z2010 u111 111) u119 119),Z3758,Z303⟩,⟨(R u79 Z656 79),(R (R Z2328 u111 111) u125 125),Z3930,(R u79 Z656 79)⟩,⟨(R u18 Z1083 18),Z2700,(R Z4037 u91 91),(R u18 Z1083 18)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u63 Z3246 63),Z4140,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z353,(R u107 Z2094 107),Z3826,Z353⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2361,Z3949,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2781,Z4057,(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z1768 u43 43),Z3335,Z4158,(R Z1768 u43 43)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1875,Z3575,(R (R u65 Z34 65) u66 66)⟩,⟨(R Z509 u66 66),(R (R u107 Z2218 107) u111 111),Z3883,(R Z509 u66 66)⟩,⟨(R u82 Z903 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4000,(R u82 Z903 82)⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2966,(R Z4098 u121 121),(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1936 98),Z3644,(R u65 Z221 65)⟩,⟨(R u92 Z594 92),Z2281,Z3913,(R u92 Z594 92)⟩,⟨Z1037,Z2604,Z4024,Z1037⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3196,Z4128,(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z330,(R u40 Z2019 40),Z3763,Z330⟩,⟨(R u79 Z660 79),Z2332,Z3935,(R u79 Z660 79)⟩,⟨(R u82 Z1109 82),(R (R Z2726 u55 55) u61 61),(R Z4042 u91 91),(R u82 Z1109 82)⟩,⟨(R u98 Z1730 98),(R u63 Z3267 63),Z4144,(R u98 Z1730 98)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z2125 34),Z3835,(R u1 Z421 1)⟩,⟨Z788,Z2369,Z3954,Z788⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2793,Z4061,(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u107 Z1790 107),Z3380,(R Z4162 u121 121),(R u107 Z1790 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1892,Z3591,(R u65 Z125 65)⟩,⟨Z520,Z2240,Z3895,Z520⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2499,Z4007,(R (R u82 (R Z916 u66 66) 82) u84 84)⟩,⟨(R Z1367 u59 59),Z2990,Z4104,(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z233 65),(R u40 Z1959 40),Z3697,(R u65 Z233 65)⟩,⟨Z618,(R Z2300 u61 61),Z3917,Z618⟩,⟨Z1064,(R (R Z2620 u55 55) u59 59),(R Z4028 u115 115),Z1064⟩,⟨(R u63 Z1566 63),(R Z3201 u61 61),Z4132,(R u63 Z1566 63)⟩⟩,⟨⟨(R u79 Z335 79),(R u40 Z2028 40),Z3786,(R u79 Z335 79)⟩,⟨Z704,Z2342,Z3939,Z704⟩,⟨Z1141,(R (R Z2750 u119 119) u125 125),(R Z4046 u91 91),Z1141⟩,⟨(R u98 Z1736 98),Z3317,(R Z4148 u121 121),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z2157 98),Z3858,(R u65 Z434 65)⟩,⟨(R (R Z801 u15 15) u32 32),Z2375,(R Z3958 u121 121),(R (R Z801 u15 15) u32 32)⟩,⟨Z1242,Z2805,Z4080,Z1242⟩,⟨(R u40 (R u34 Z1810 34) 40),Z3469,(R Z4166 u121 121),(R u40 (R u34 Z1810 34) 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1829 98),Z3536,(R u65 Z26 65)⟩,⟨(R u65 Z449 65),(R u123 (R u107 Z2204 107) 123),Z3868,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u63 Z2385 63),(R Z3983 u91 91),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1288,Z2920,Z4090,Z1288⟩⟩,⟨⟨Z185,Z1901,Z3620,Z185⟩,⟨(R u107 Z547 107),(R u107 Z2254 107),Z3902,(R u107 Z547 107)⟩,⟨Z935,(R u34 (R u18 Z2557 18) 34),(R Z4014 u124 124),Z935⟩,⟨(R Z1470 u61 61),(R Z3092 u59 59),Z4110,(R Z1470 u61 61)⟩⟩,⟨⟨Z275,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3739,Z275⟩,⟨(R u79 Z646 79),(R (R Z2323 u111 111) u125 125),Z3924,(R u79 Z646 79)⟩,⟨Z1074,Z2664,Z4033,Z1074⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4137,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u79 Z344 79),Z2083,Z3806,(R u79 Z344 79)⟩,⟨(R u79 Z761 79),Z2356,Z3945,(R u79 Z761 79)⟩,⟨(R u88 Z1158 88),Z2767,Z4053,(R u88 Z1158 88)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3328,(R (R Z4155 u115 115) u121 121),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1867,Z3543,(R u65 Z30 65)⟩,⟨Z486,(R u107 Z2211 107),Z3880,Z486⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 Z2446 40),Z3992,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z2935 u59 59) u61 61),Z4095,(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1911 34),Z3637,(R u1 Z211 1)⟩,⟨Z572,Z2267,Z3909,Z572⟩,⟨Z1023,(R u98 (R u82 Z2583 82) 98),Z4020,Z1023⟩,⟨(R (R Z1494 u94 94) u95 95),Z3177,Z4124,(R (R Z1494 u94 94) u95 95)⟩⟩,⟨⟨Z310,(R u40 Z2013 40),Z3759,Z310⟩,⟨(R u79 Z657 79),Z2329,Z3931,(R u79 Z657 79)⟩,⟨(R u18 Z1093 18),(R (R Z2721 u55 55) u61 61),(R Z4038 u91 91),(R u18 Z1093 18)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4141 u115 115),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u88 Z382 88),(R u107 Z2103 107),Z3828,(R u88 Z382 88)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2363,Z3951,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2782,Z4058,(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u107 Z1777 107),Z3339,(R Z4159 u121 121),(R u107 Z1777 107)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1880,Z3577,(R u1 Z99 1)⟩,⟨(R Z510 u66 66),Z2223,Z3884,(R Z510 u66 66)⟩,⟨(R u82 Z910 82),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z4003,(R u82 Z910 82)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2969,(R Z4099 u124 124),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1937 98),Z3661,(R u65 Z225 65)⟩,⟨(R u92 Z601 92),Z2294,Z3914,(R u92 Z601 92)⟩,⟨Z1038,(R (R Z2615 u55 55) u59 59),Z4025,Z1038⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3198 u61 61),Z4129,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z331 79),(R u40 Z2020 40),Z3765,(R u79 Z331 79)⟩,⟨Z669,Z2333,Z3936,Z669⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R Z2747 u119 119) u125 125),(R Z4043 u91 91),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u98 Z1731 98),(R u63 Z3269 63),Z4145,(R u98 Z1731 98)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z2134 34),Z3837,(R u1 Z423 1)⟩,⟨Z790,Z2370,(R Z3955 u115 115),Z790⟩,⟨(R u88 (R Z1231 u84 84) 88),Z2794,(R Z4062 u121 121),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z1795 u115 115),Z3384,(R Z4163 u124 124),(R Z1795 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1893,Z3593,(R u65 Z127 65)⟩,⟨(R u79 Z539 79),Z2241,Z3896,(R u79 Z539 79)⟩,⟨Z922,Z2511,Z4008,Z922⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2991,Z4105,(R u96 (R u92 Z1432 92) 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u40 Z1962 40),Z3703,(R u65 Z237 65)⟩,⟨Z628,Z2307,Z3918,Z628⟩,⟨Z1065,Z2647,Z4029,Z1065⟩,⟨(R u63 Z1568 63),Z3220,Z4133,(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z340 79),(R u40 Z2029 40),Z3787,(R u79 Z340 79)⟩,⟨Z706,Z2343,Z3941,Z706⟩,⟨(R (R Z1151 u24 24) u55 55),(R (R Z2752 u119 119) u125 125),(R (R Z4047 u91 91) u121 121),(R (R Z1151 u24 24) u55 55)⟩,⟨(R u98 Z1737 98),Z3318,(R Z4150 u124 124),(R u98 Z1737 98)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2160 98),Z3859,(R u65 Z437 65)⟩,⟨Z830,Z2378,(R Z3959 u124 124),Z830⟩,⟨Z1247,Z2859,Z4084,Z1247⟩,⟨(R u40 (R u34 Z1812 34) 40),Z3488,(R Z4167 u124 124),(R u40 (R u34 Z1812 34) 40)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
