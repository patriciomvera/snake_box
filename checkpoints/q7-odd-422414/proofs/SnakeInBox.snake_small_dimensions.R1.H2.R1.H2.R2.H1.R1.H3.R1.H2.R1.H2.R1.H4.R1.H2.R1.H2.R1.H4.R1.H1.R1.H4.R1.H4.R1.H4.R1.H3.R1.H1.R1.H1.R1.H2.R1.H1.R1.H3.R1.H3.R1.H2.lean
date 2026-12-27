import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1630279) (lf 130307900334283) (lf 10939990040)) (node (lf 3422740499) (lf 44535523139599) (lf 13872528070710125199448) (lf 14630469678)) (node (lf 1843353) (lf 16443416725) (lf 3440943) (lf 15436914790)) (node (lf 26941189365777) (lf 12987084341976450695256) (lf 3309929) (lf 26941189365777))) (node (node (lf 10134610055) (lf 5973286983) (lf 132507057873069) (lf 113260167282716)) (node (lf 30238247673875) (lf 53331750412361) (lf 1711431637323710524) (lf 15435874358)) (node (lf 1482925) (lf 1794139) (lf 3506491) (lf 136355548954736)) (node (lf 133052988022946) (lf 860261) (lf 3391859) (lf 133052988022946))) (node (node (lf 5033517067) (lf 99739700883462732043010058) (lf 64329148555347) (lf 827422)) (node (lf 32437539397651) (lf 132506252353741) (lf 3350935) (lf 14630469699)) (node (lf 3288670247) (lf 53332555817045) (lf 3359055) (lf 3288670247)) (node (lf 30239992635415) (lf 127558852821158) (lf 3416479) (lf 30239992635415))) (node (node (lf 25840603750411) (lf 1679437) (lf 66528306159669) (lf 14631067738)) (node (lf 990878240020267148) (lf 14295916691) (lf 3473695) (lf 123159932829786)) (node (lf 90068884478223274941366282) (lf 123709890928797) (lf 3408225) (lf 90068884478223274941366282)) (node (lf 33539064504349) (lf 132506789404873) (lf 9664053264) (lf 33539064504349)))) (node (node (node (lf 1204363) (lf 12027736542807803314182) (lf 129758144315562) (lf 113259898847256)) (node (lf 5570453523) (lf 12322848423588720590862) (lf 16712106216) (lf 15435874350)) (node (lf 417827) (lf 14094483606) (lf 3178801) (lf 16108003440)) (node (lf 62125695688721) (lf 15101296848) (lf 3441003) (lf 62125695688721))) (node (node (lf 13355901063) (lf 7047159881) (lf 1080994217999302828) (lf 131951865233436)) (node (lf 30238650327047) (lf 62128917192781) (lf 1056881) (lf 16643981366)) (node (lf 1368103) (lf 12765570287955624935450) (lf 3178821) (lf 1368103)) (node (lf 3825639475) (lf 1908965) (lf 3277173) (lf 3825639475))) (node (node (lf 13624270987) (lf 129206509478091) (lf 1666395641519685682) (lf 16107044894)) (node (lf 50029859659795) (lf 123709085524113) (lf 3547567) (lf 15704342595)) (node (lf 7046897705) (lf 6241869853) (lf 3539279) (lf 7046897705)) (node (lf 1396146124410372118) (lf 1908841) (lf 3359103) (lf 1396146124410372118))) (node (node (lf 43433863667727) (lf 7315529805) (lf 8121131061) (lf 15436374118)) (node (lf 1288081172555055126) (lf 16309182611) (lf 3227941) (lf 128657491050586)) (node (lf 3288703019) (lf 1008927827197264028) (lf 3514795) (lf 3288703019)) (node (lf 4094124061) (lf 136905372803273) (lf 113259361976336) (lf 4094124061)))) (node (node (node (lf 1105927) (lf 15503794375) (lf 62129722712141) (lf 128653061865496)) (node (lf 12013723795) (lf 114363102478534) (lf 2040040) (lf 16643981358)) (node (lf 1466531) (lf 14094483606) (lf 3424567) (lf 128658296356966)) (node (lf 63225878454323) (lf 106994141352965631956762658) (lf 3285391) (lf 63225878454323))) (node (node (lf 900812294652502150) (lf 15638012041) (lf 13577380161132188794928) (lf 1335326)) (node (lf 83573018345606) (lf 132505178595533) (lf 8657969249) (lf 827450)) (node (lf 56628540203047) (lf 120410684874907) (lf 3293509) (lf 56628540203047)) (node (lf 4094107701) (lf 57731273482311) (lf 3424633) (lf 4094107701))) (node (node (lf 15944059559947) (lf 129206375243915) (lf 134706483585203) (lf 1335342)) (node (lf 50031738707987) (lf 8855446076609772716176) (lf 3522833) (lf 123159127523406)) (node (lf 1400875) (lf 53332555702301) (lf 3211609) (lf 1400875)) (node (lf 66524279136281) (lf 66527500755017) (lf 3473791) (lf 66524279136281))) (node (node (lf 1187857) (lf 14832738507) (lf 134706483601589) (lf 16241279011)) (node (lf 10537345169) (lf 6241820755) (lf 3211559) (lf 15033213024)) (node (lf 15906218125) (lf 6510338127) (lf 3342691) (lf 15906218125)) (node (lf 811075) (lf 9150666052578913616040) (lf 15369109520) (lf 811075)))) (node (node (node (lf 2617434119) (lf 15503777927) (lf 7584194637) (lf 10469228572)) (node (lf 14161436819) (lf 113813011087502) (lf 1711438234930479196) (lf 14630469686)) (node (lf 1482915) (lf 53332287234073) (lf 3359035) (lf 131957099724906)) (node (lf 92487031301390908245950482) (lf 1089997568963535010) (lf 3457393) (lf 92487031301390908245950482))) (node (node (lf 2885804043) (lf 58829174317131) (lf 16175169768) (lf 548894)) (node (lf 1269787) (lf 114912858284177) (lf 3227907) (lf 16107044922)) (node (lf 127004935774343) (lf 120960977551514) (lf 3162443) (lf 127004935774343)) (node (lf 12148170901) (lf 1612345848116068390) (lf 3187075) (lf 12148170901))) (node (node (lf 43431850270727) (lf 129207314768011) (lf 1099011914909499570) (lf 1335354)) (node (lf 85772310036618) (lf 12470404363979179180050) (lf 3522845) (lf 128656685744206)) (node (lf 32438747488267) (lf 123709890977997) (lf 3490139) (lf 32438747488267)) (node (lf 1414163272303001642) (lf 108807456308923179341512744) (lf 85771570872336) (lf 1414163272303001642))) (node (node (lf 936828446616682632) (lf 15906513101) (lf 2039929) (lf 442414)) (node (lf 15100780689) (lf 7852433429) (lf 3309867) (lf 131956428636256)) (node (lf 1360113478899417126) (lf 6375989279) (lf 3457383) (lf 1360113478899417126)) (node (lf 1876169) (lf 1630362445917470794) (lf 133050571571216) (lf 1876169))))) (node (node (node (node (lf 1138823) (lf 56630151028807) (lf 129758144512202) (lf 10200924184)) (node (lf 5570224147) (lf 43435743043599) (lf 13872528070710125199416) (lf 15033172014)) (node (lf 1843345) (lf 1098999269653364884) (lf 3457327) (lf 15704342629)) (node (lf 62125695688749) (lf 12987084341976450695248) (lf 3342697) (lf 62125695688749))) (node (node (lf 11208351879) (lf 7047028807) (lf 130307900154029) (lf 119857237147676)) (node (lf 17044108140551) (lf 62128917192783) (lf 1056863) (lf 15704342582)) (node (lf 1876141) (lf 50033349713947) (lf 3522875) (lf 136355683172466)) (node (lf 1089970077883973778) (lf 893029) (lf 3424627) (lf 1089970077883973778))) (node (node (lf 13624254603) (lf 99740291179273090748661770) (lf 64329148424243) (lf 1875998)) (node (lf 32437539397643) (lf 123709085556881) (lf 3449251) (lf 15033172035)) (node (lf 3825541159) (lf 53332555817037) (lf 3408207) (lf 3825541159)) (node (lf 1396146674501828646) (lf 1044962122311188646) (lf 3441021) (lf 1396146674501828646))) (node (node (lf 43432789794827) (lf 5436448843) (lf 7852679253) (lf 15033172003)) (node (lf 17044242358287) (lf 133605361361107) (lf 3490079) (lf 14630559834)) (node (lf 90068884532266470469812234) (lf 123709890863261) (lf 3440993) (lf 90068884532266470469812234)) (node (lf 4094124085) (lf 132506789404841) (lf 9664118800) (lf 4094124085)))) (node (node (node (lf 1335435) (lf 13893181639) (lf 129207784521898) (lf 119856968712216)) (node (lf 12013707411) (lf 12322848423038629232654) (lf 16712106216) (lf 15704342574)) (node (lf 811043) (lf 1720470) (lf 3162419) (lf 16242221170)) (node (lf 11216124826914660876304) (lf 1859683) (lf 3457387) (lf 11216124826914660876304))) (node (node (lf 13356032135) (lf 14027399367) (lf 1974385) (lf 133051376877596)) (node (lf 10256632912558071889926) (lf 62128917192777) (lf 1056865) (lf 13825065018)) (node (lf 30239724216359) (lf 12765570287405265141786) (lf 3195205) (lf 30239724216359)) (node (lf 4094074931) (lf 1941733) (lf 3309941) (lf 4094074931))) (node (node (lf 11476885643) (lf 113813212455051) (lf 1666395090623021106) (lf 16241279006)) (node (lf 32437673615371) (lf 132505178546321) (lf 3383707) (lf 16241279043)) (node (lf 89464347826477860678582280) (lf 6510321749) (lf 3162451) (lf 89464347826477860678582280)) (node (lf 31339772813337) (lf 66528037642343) (lf 3383707) (lf 31339772813337))) (node (node (lf 113809185431691) (lf 5436448781) (lf 112434528969722038816768052) (lf 15704342563)) (node (lf 1288081172555055118) (lf 1089990970819895442) (lf 3260709) (lf 131956025983066)) (node (lf 4094042157) (lf 995415378645057692) (lf 3539297) (lf 4094042157)) (node (lf 581699) (lf 136905372803241) (lf 119856431841296) (lf 581699)))) (node (node (node (lf 1543626759) (lf 15503843527) (lf 62129722712109) (lf 131951596797976)) (node (lf 14161207443) (lf 936862535504150670) (lf 8658001981) (lf 475190)) (node (lf 1859747) (lf 66526963769429) (lf 3473719) (lf 131956831289446)) (node (lf 32439284424723) (lf 106994141370980030466244642) (lf 3375473) (lf 32439284424723))) (node (node (lf 1138699) (lf 1044949476249747592) (lf 13577380161131920359472) (lf 376862)) (node (lf 1253401) (lf 114912858316945) (lf 3162371) (lf 1876026)) (node (lf 56628003266567) (lf 120960977617098) (lf 3342661) (lf 56628003266567)) (node (lf 7852204085) (lf 57731273482279) (lf 3449251) (lf 7852204085))) (node (node (lf 24740957921293) (lf 129207314800843) (lf 134156727894226) (lf 442403)) (node (lf 85232590957988797898440714) (lf 1728595) (lf 3211543) (lf 13825253454)) (node (lf 32438747504683) (lf 6510321693) (lf 3359067) (lf 32438747504683)) (node (lf 33539064487963) (lf 66527500754985) (lf 3506559) (lf 33539064487963))) (node (node (lf 44533509398543) (lf 15906480331) (lf 136905641074869) (lf 16241680498)) (node (lf 1286297) (lf 7852433491) (lf 3309863) (lf 15369764960)) (node (lf 26941189349391) (lf 6510338079) (lf 3359079) (lf 26941189349391)) (node (lf 11953940565911115726914) (lf 1925227) (lf 126453501706256) (lf 11953940565911115726914)))) (node (node (node (lf 4764917767) (lf 1035941177416278150) (lf 7584194605) (lf 10469359644)) (node (lf 29139004497941) (lf 1712209) (lf 1711438234930479164) (lf 15033172022)) (node (lf 1417385) (lf 66526963769369) (lf 3391803) (lf 133056611369066)) (node (lf 92487031319405306755432466) (lf 1089999767986790562) (lf 3482023) (lf 92487031319405306755432466))) (node (node (lf 5033287691) (lf 58829979639883) (lf 16175169744) (lf 13825064990)) (node (lf 17044376608787) (lf 132506252353743) (lf 3260675) (lf 16241279034)) (node (lf 92370185240710) (lf 990912328639266970) (lf 3195211) (lf 92370185240710)) (node (lf 16443154611) (lf 1612345298024710182) (lf 3219847) (lf 16443154611))) (node (node (lf 25840603766799) (lf 981897982156300426) (lf 133605831098546) (lf 13825064995)) (node (lf 33537051025421) (lf 12470512450370236071954) (lf 3359007) (lf 131955220676686)) (node (lf 58827831894059) (lf 123709890977949) (lf 3539291) (lf 58827831894059)) (node (lf 1414163272303001626) (lf 108807751456828358694338600) (lf 9663922192) (lf 1414163272303001626))) (node (node (lf 1204243) (lf 15906611405) (lf 66528306077785) (lf 475182)) (node (lf 1843357) (lf 14832804051) (lf 3326251) (lf 133055940280416)) (node (lf 1360113478899417102) (lf 1843297) (lf 3539303) (lf 1360113478899417102)) (node (lf 1745101) (lf 1630362445917470762) (lf 136349106503696) (lf 1745101))))) (node (node (node (node (lf 1204359) (lf 56630151012359) (lf 129758144512170) (lf 10200989720)) (node (lf 3422773267) (lf 12322848423588720623686) (lf 13872528070710125068344) (lf 827438)) (node (lf 319523) (lf 14161600663) (lf 3506479) (lf 15705350250)) (node (lf 26941189333009) (lf 12987084341976450662480) (lf 3359083) (lf 26941189333009))) (node (node (lf 13355835527) (lf 5973352521) (lf 132507057627309) (lf 123155772080156)) (node (lf 30238650343447) (lf 53331750412305) (lf 25636634718) (lf 16107044918)) (node (lf 1876149) (lf 12765570287955625001034) (lf 3350935) (lf 1876149)) (node (lf 133052920774802) (lf 958565) (lf 3506547) (lf 133052920774802))) (node (node (lf 10403045515) (lf 99740291233316286277107722) (lf 1666395641519816786) (lf 15435874334)) (node (lf 50031738724379) (lf 132505178579089) (lf 3482023) (lf 1876035)) (node (lf 3825606697) (lf 6510321755) (lf 3457359) (lf 3825606697)) (node (lf 1396146674501828630) (lf 127558852591782) (lf 3506557) (lf 1396146674501828630))) (node (node (lf 25840603750407) (lf 6241755211) (lf 7852679221) (lf 15033720928)) (node (lf 1288046537603203086) (lf 16309248211) (lf 3522847) (lf 15369715802)) (node (lf 129204227498123) (lf 1008927827197329612) (lf 3473761) (lf 129204227498123)) (node (lf 33539064438813) (lf 136904835915977) (lf 9664151568) (lf 33539064438813)))) (node (node (node (lf 1335443) (lf 127007486189767) (lf 1941613) (lf 123155503644696)) (node (lf 14161191059) (lf 114912858300615) (lf 2040052) (lf 16107044910)) (node (lf 1368227) (lf 14094483606) (lf 3309875) (lf 16643981413)) (node (lf 1466419) (lf 63229100089443) (lf 3539307) (lf 1466419))) (node (node (lf 13745036271623) (lf 15638012103) (lf 13577380161132188991568) (lf 136349911810076)) (node (lf 10268893331) (lf 62128917192721) (lf 8658034801) (lf 14630469690)) (node (lf 56628003282983) (lf 121510733439179) (lf 3227973) (lf 56628003282983)) (node (lf 3557187605) (lf 2007269) (lf 3252619) (lf 3557187605))) (node (node (lf 13624369291) (lf 129207314784459) (lf 134706483716307) (lf 16643981342)) (node (lf 50029859659787) (lf 132506252353681) (lf 3424519) (lf 16643981379)) (node (lf 15637749927) (lf 53332555767837) (lf 3277139) (lf 15637749927)) (node (lf 66524279136309) (lf 62129454243913) (lf 3408255) (lf 66524279136309))) (node (node (lf 113809185431687) (lf 7315628109) (lf 136905641320661) (lf 15704809578)) (node (lf 1288081172555022350) (lf 1744981) (lf 3309861) (lf 133055537627226)) (node (lf 7315365933) (lf 1008927826794610844) (lf 3162467) (lf 7315365933)) (node (lf 614467) (lf 8855486620552901755048) (lf 123154966773776) (lf 614467)))) (node (node (node (lf 2617368583) (lf 13893165191) (lf 7315742797) (lf 133051108442136)) (node (lf 12013756563) (lf 114363102478478) (lf 7852630109) (lf 548918)) (node (lf 10773348927599370633250) (lf 53332287332377) (lf 3506487) (lf 133056342933606)) (node (lf 63225878470707) (lf 133606435250403) (lf 3408241) (lf 63225878470707))) (node (node (lf 1006739467) (lf 1663051) (lf 132507057856721) (lf 442398)) (node (lf 48929945346057) (lf 123709085573321) (lf 3187075) (lf 15435874362)) (node (lf 56628540137479) (lf 990912328639266970) (lf 3211591) (lf 56628540137479)) (node (lf 7852236853) (lf 1612345848116297798) (lf 3473785) (lf 7852236853))) (node (node (lf 918828892453707914) (lf 120410416439435) (lf 134156727894194) (lf 1335350)) (node (lf 120407060603027) (lf 63228026200147) (lf 3244315) (lf 15369617486)) (node (lf 58827026571307) (lf 6241820701) (lf 3391835) (lf 58827026571307)) (node (lf 33539064422427) (lf 66528037642313) (lf 3539327) (lf 33539064422427))) (node (node (lf 10035389090457605750796) (lf 13758980237) (lf 1103514964915290292) (lf 16643981347)) (node (lf 15100780697) (lf 6241853525) (lf 3375401) (lf 126458870415456)) (node (lf 26941189316623) (lf 6376087631) (lf 3408231) (lf 26941189316623)) (node (lf 1679561) (lf 59930565173323) (lf 128652524994576) (lf 1679561)))) (node (node (node (lf 79187223900077411688054791) (lf 1646665) (lf 110016382146554406048989228) (lf 10469425180)) (node (lf 1237015) (lf 53331750412365) (lf 1711438234930348092) (lf 827446)) (node (lf 1482921) (lf 66526426767385) (lf 3440955) (lf 136355146301546)) (node (lf 133602810945683) (lf 1876069) (lf 3539313) (lf 133602810945683))) (node (node (lf 2885902347) (lf 50033081278475) (lf 16175136976) (lf 14630469662)) (node (lf 32437673631771) (lf 123709085573265) (lf 3293443) (lf 16643981370)) (node (lf 126455045701766) (lf 120410617757850) (lf 3244363) (lf 126455045701766)) (node (lf 31339772796967) (lf 128108608643271) (lf 3375485) (lf 31339772796967))) (node (node (lf 43432789811215) (lf 1053955576194228362) (lf 2007157) (lf 13825761358)) (node (lf 10478164998020038606868) (lf 14698586323) (lf 3408159) (lf 133054732320846)) (node (lf 58827831861259) (lf 121510733455517) (lf 3318163) (lf 58827831861259)) (node (lf 1414163272302936090) (lf 108807751488355205353373736) (lf 9663963152) (lf 1414163272302936090))) (node (node (lf 1543675923) (lf 1695823) (lf 66528306077753) (lf 548910)) (node (lf 1253521) (lf 16443416787) (lf 3359023) (lf 136354475212896)) (node (lf 1360113478899384334) (lf 53332555800657) (lf 3178857) (lf 1360113478899384334)) (node (lf 1876173) (lf 1630362445917274154) (lf 85772107743256) (lf 1876173))))) (node (node (node (node (lf 1335431) (lf 12027628456416746422278) (lf 1062978719843958954) (lf 10201022488)) (node (lf 5570256915) (lf 12322848423588720623630) (lf 13872528070709319761976) (lf 1876014)) (node (lf 352291) (lf 1720518) (lf 3522863) (lf 16107044965)) (node (lf 62125695688745) (lf 15101305041) (lf 3391851) (lf 62125695688745))) (node (node (lf 11208417415) (lf 7047094345) (lf 1067481769849749676) (lf 128653330300956)) (node (lf 30238650327059) (lf 62127843434513) (lf 1056889) (lf 16241279030)) (node (lf 1026919682631073954) (lf 12765570287955625000986) (lf 3547567) (lf 1026919682631073954)) (node (lf 1482805) (lf 1876195) (lf 3539315) (lf 1482805))) (node (node (lf 11476787339) (lf 120410416455883) (lf 1666395641519816754) (lf 15704342558)) (node (lf 32437673615379) (lf 132506252353737) (lf 3514795) (lf 15435874371)) (node (lf 7046832169) (lf 53332555816989) (lf 3490127) (lf 7046832169)) (node (lf 1396146674501730326) (lf 127008761233574) (lf 3539325) (lf 1396146674501730326))) (node (node (lf 43432789794823) (lf 7315497035) (lf 8121131093) (lf 1876003)) (node (lf 10551960965571011592206) (lf 14698569875) (lf 3178789) (lf 126458467762266)) (node (lf 94569476931722) (lf 1008927827197329564) (lf 3490145) (lf 94569476931722)) (node (lf 4094124077) (lf 136904835915945) (lf 9664225296) (lf 4094124077)))) (node (node (node (lf 89070240874630) (lf 113812943986823) (lf 7584194667) (lf 15369175064)) (node (lf 10403111059) (lf 113813078204559) (lf 16712106216) (lf 16241279022)) (node (lf 1400995) (lf 1622166) (lf 3391797) (lf 16644874360)) (node (lf 32439284441139) (lf 106993846205060452603936802) (lf 3309933) (lf 32439284441139))) (node (node (lf 900812294115631238) (lf 15638077641) (lf 13577380161132188991536) (lf 286750)) (node (lf 10268893319) (lf 123709085573325) (lf 8658034785) (lf 15033172026)) (node (lf 30239724199943) (lf 121510733373595) (lf 3260741) (lf 30239724199943)) (node (lf 7852171315) (lf 1892455) (lf 3375481) (lf 7852171315))) (node (node (lf 13624500363) (lf 120410282221707) (lf 134706483716275) (lf 376867)) (node (lf 50031738740763) (lf 8855378520966094717072) (lf 3490065) (lf 119860592590926)) (node (lf 15637749897) (lf 6510321741) (lf 3342675) (lf 15637749897)) (node (lf 66524279136297) (lf 62129454243881) (lf 3441023) (lf 66524279136297))) (node (node (lf 79174434898054) (lf 14027432139) (lf 136905641320629) (lf 16107044899)) (node (lf 10551960965571011592206) (lf 5973385299) (lf 3326245) (lf 136354072559706)) (node (lf 15906218155) (lf 6510338139) (lf 3309923) (lf 15906218155)) (node (lf 680003) (lf 9150634525732254580904) (lf 9664503824) (lf 680003)))) (node (node (node (lf 4764852231) (lf 127007486173319) (lf 7315742765) (lf 136349643374616)) (node (lf 14161240211) (lf 114363102445710) (lf 7852630077) (lf 13825065014)) (node (lf 1417379) (lf 66526963769417) (lf 3522871) (lf 136354877866086)) (node (lf 63225610002451) (lf 1053968771944571042) (lf 3441009) (lf 63225610002451))) (node (node (lf 1812062219) (lf 50033081294923) (lf 132506990739664) (lf 475166)) (node (lf 84122707067016) (lf 132505178595529) (lf 3195139) (lf 15704342586)) (node (lf 88859811084653856798556166) (lf 120960977617050) (lf 3342663) (lf 88859811084653856798556166)) (node (lf 93091568025198314593337364) (lf 1612345848116297766) (lf 3539321) (lf 93091568025198314593337364))) (node (node (lf 1171471) (lf 129206509461643) (lf 134156727763122) (lf 475171)) (node (lf 120407060603019) (lf 63228026183699) (lf 3490077) (lf 126457662455886)) (node (lf 58827831877675) (lf 123709890978005) (lf 3473755) (lf 58827831877675)) (node (lf 32439015923739) (lf 66528037642281) (lf 83572547584016) (lf 32439015923739))) (node (node (lf 10035389090457605750792) (lf 14832771277) (lf 1117027413064843444) (lf 16644333688)) (node (lf 1286289) (lf 7852466261) (lf 3244331) (lf 128657893703776)) (node (lf 25841409253391) (lf 6376087583) (lf 3424615) (lf 25841409253391)) (node (lf 1745097) (lf 59930564976683) (lf 131951059927056) (lf 1745097)))) (node (node (node (lf 10134560903) (lf 5436416071) (lf 132507057873101) (lf 10469457948)) (node (lf 17044108140563) (lf 62127843434573) (lf 1711438234393477180) (lf 1876022)) (node (lf 1876137) (lf 12691900403601361141784) (lf 3473723) (lf 133057014022256)) (node (lf 98968060313746) (lf 827491) (lf 3359091) (lf 98968060313746))) (node (node (lf 5033385995) (lf 58829174300683) (lf 1990771) (lf 15033171998)) (node (lf 50029859676187) (lf 132505178595473) (lf 3326211) (lf 13825065027)) (node (lf 1384489) (lf 1810525) (lf 3342667) (lf 1384489)) (node (lf 31339772698647) (lf 127558852821190) (lf 3391869) (lf 31339772698647))) (node (node (lf 43433863553039) (lf 1053962173263995018) (lf 8121131123) (lf 14630469667)) (node (lf 10478164998020038606860) (lf 16309199059) (lf 3440927) (lf 136353267253326)) (node (lf 90067113590792198824411146) (lf 121510733389981) (lf 3375457) (lf 90067113590792198824411146)) (node (lf 1414162721943142426) (lf 136905372803303) (lf 10939924496) (lf 1414162721943142426))) (node (node (lf 3422724115) (lf 44535523139655) (lf 66528305946681) (lf 13825065006)) (node (lf 15100747921) (lf 16443482325) (lf 3408175) (lf 15435874405)) (node (lf 1360112928808026126) (lf 106390194929471084095537232) (lf 3211625) (lf 1360112928808026126)) (node (lf 125358554317000) (lf 1630361895557480490) (lf 10200793112) (lf 125358554317000))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0a392c2e5060d 0xa12393c5ed0312 0xa52394c2a306e2 0x5ea395c2990456) (w 0x172c2b9472d80b6 0x136e2e584da8e5f 0x1bf2280c5b30a01 0x3a2398c6f50796)) (q (w 0x11c0374733819e 0x1cde15982948e6b 0x1aba39cc5b30b61 0x172c27e473b819e) (w 0x16c42d9856289fb 0xf2c24045b1870a 0x1b9c06786b48e7b 0x1d0626d855e8e7f))) (q (q (w 0x174c252474381da 0x1d1e27184c70e8b 0x1724252474981da 0x1d362d7874b8996) (w 0x12942af85cb0b91 0x14623a8c3850e9f 0xab42ed45198b96 0x157427647538c92)) (q (w 0x1d560f981150a62 0x15e2242c74d0909 0x1d661dd8757898a 0xcca3adc74d0e79) (w 0x5341f8475d84a6 0x1d8617283328ebf 0x164a3b1c021052d 0x10cc2e487658b96)))) (q (q (q (w 0x7fa3b3c3cb094a 0x7fa3b4c2b30572 0x1324272476b8496 0x133e2b484ce8edb) (w 0x100a3b7c13102f1 0x13f42c94771889a 0x140c2cd84e08ee7 0x1dde057830e8eeb)) (q (w 0xce23bcc0cf01d5 0xdcc31e477b808a 0xddc31f477d86de 0x5ea3bec77d0dc2) (w 0x18cc31b877f82b6 0x142e2dc850a8f03 0x129c23481e30935 0x1e16115830e8f07))) (q (q (w 0x1d9621687650ae5 0x86c3c3c2b103fd 0x1dd407547898456 0x1e3605280ec8f17) (w 0x1384262850302f9 0xaec21b478f81da 0x1e4e07d85fc8f23 0xe0c2df85c10ac1)) (q (w 0x132e26585bc8f2b 0x15123cbc5690acd 0x15a42a347998b36 0x130e26185108a8f) (w 0x3a3cdc7410705 0x154a3cec0d501ae 0x1e7e2af85538b96 0x146a3d0c4c70a41))))) (q (q (q (q (w 0x1e9626e87a38b82 0x3a3d0c7a10ab1 0x154c2de46618cc2 0x1ea6332800e8f4f) (w 0x7fa32cc659001d 0x84c14847ab856a 0x1eae1ac87aa8f5b 0x140a2e7c5cf0949)) (q (w 0xabc0ff47af898a 0x1ece0c681da8f63 0x137a28ac4c70a29 0x14540e447b58986) (w 0x1954007451589c6 0x140c2cd85d08cab 0x1ede0be8503894a 0x16fa283c4c90a0d))) (q (q (w 0x131c27147b98b82 0x131c2b383828f77 0x159e29481f2898f 0x130608a84c109dd) (w 0xcda277c2550671 0xeb422a47bd8126 0x1d3c1c147bf874e 0x1f0e1ca84048f83)) (q (w 0x15062af85cb0a81 0xa5a3e2c5c10aa9 0x1e6427047c78416 0x1bf23e5c2890f93) (w 0x19323e6c4ab094e 0x14423e7c63f095e 0x12a430945018a02 0xa44024806e8a23)))) (q (q (q (w 0xde431947d1852e 0x95419947d38cfe 0x19341bb86ee8fab 0x1f661e583b88faf) (w 0x1f6e32683790dbd 0x3a3eec651001d 0xdcc322465d8cba 0xe3432347df8dea)) (q (w 0x1bda3f1c64b0fc3 0x1f8c1b986fb071a 0x190c1b986f28fc7 0x19941b986308fcb) (w 0xe9c1d684528ccb 0x1fa63c4843c8fcf 0xfba3f5c2e10615 0x1fb621d8439045e))) (q (q (w 0x138e27185690ba5 0x174e1d483ad0915 0x1b823f7c4c50b31 0x10a23f8c6250692) (w 0xb423f9c3ab04f2 0x1612168c1f703f6 0x1fd62d785858b96 0x1fde0f4815b03b9)) (q (w 0x14742d1c5b30b45 0x1fe62e5859e8a3b 0x1b9a3fdc40d0871 0x16f23fec6990262) (w 0x164a3ffc3f90b0a 0x132c2cf48018ff2 0x7a4223849d0997 0x109a2cfc4a3032a)))))) (q (q (q (q (q (w 0x14040bf48038756 0x201e2dc84b2900b 0x202608a800109ce 0x1682405c45f0c99) (w 0x10ec37c45a18b82 0x203e0ad817e901b 0x12ce25a84b30001 0xa5a25ac7b90b29)) (q (w 0x117c22445958052 0x146c2e084fe9023 0x1af40ad869089ff 0x205615b81fe9027) (w 0x205e010808f001d 0x1272264c4c90a45 0x7a4311452388be 0xd4c0f4849c9033))) (q (q (w 0x4c41dd481b8946 0x44c1d38398903b 0x207e28c85bc8733 0x1314289482183b6) (w 0x208e410849c898b 0x102a412c2530531 0x10ca413c0470092 0x128c414c2ad0312)) (q (w 0x20b61e584869057 0x20be1b883730c75 0x20bc36883790c7d 0x20c63be8253105f) (w 0x20ce2ff83730c19 0x20d634d83730c69 0x139a332c665001d 0x20de08a854b0b72)))) (q (q (q (w 0x1a0c41cc3730c65 0x1bdc1b986469077 0x162e2cd858a907b 0x70c262c4c50af1) (w 0x56c1fe483f8776 0x161e2e085869083 0x762421c2b7052d 0x1dcc0bd48458992)) (q (w 0x20ae0c4882b0ee7 0x10da1e1c1290785 0x16e42a54847881a 0x14e2424c5290a97) (w 0x90429485398b72 0xd5c3d5484b83e6 0x213615d83888f57 0x20b2427c2530679))) (q (q (w 0x103c24f482d8946 0x214e207843090a3 0x82c18748558b26 0x2166172833c90af) (w 0xa622bbc5b30aed 0xd6419c485b8426 0x217e022829490bb 0xcca430c35903fd)) (q (w 0x82c148486386b2 0x219e138833690cb 0xc42434c2e7060d 0x14040bc486b842a) (w 0xcb41844501838e 0x21b617d81fe8613 0xc1a430c35710c1 0x13140e3486f851a))))) (q (q (q (q (w 0x117424444c58772 0x1242439c3c910e3 0x1ffc24f48758792 0x4ec1e047ff8946) (w 0xad615a87b090ef 0x100c205816f0fe5 0x1806300800e8f63 0x7cc00088070a51)) (q (w 0x63c0c988088a53 0x21e616381fe900f 0xda21cbc3a7072d 0xc2a1b3c36703f6) (w 0xbfc229436985ca 0x21f6171833710f7 0x178a43fc2530521 0xcf2440c67900b6))) (q (q (w 0x170426e486790ce 0x221622f84849107 0x1732443c74f0701 0x129419288898f8a) (w 0xdbc25583451117 0x8dc11e8528911b 0x8bc11583c4911f 0x224e3d281dc9123)) (q (w 0xcdc199804d04b9 0x7143da80ec84bb 0x109e13d8426912b 0x10f244bc40f07f1) (w 0x220c2aa489987be 0x33c19487331107 0x22762e884a49137 0x15e62bc889f8b36)))) (q (q (q (w 0x21e2450c3c90879 0x2fc19448798582 0x1d041c248a38476 0x229602e82a501d6) (w 0x121a453c0bd01d1 0x22a61e5831b0b62 0xca2455c2130621 0x13442f48ad868a)) (q (w 0x129427180ea90bf 0x11142b485a489c7 0x149429f48af8ab2 0x22c60008243097e) (w 0x22ce1e682ab0859 0x22d622e818d08ad 0x7123a3c74701d1 0x22de07487b58f6a))) (q (q (w 0xe1245cc2a30859 0xd1444348bb8542 0x22fe0678746917b 0x19ea460c5cd0949) (w 0x1732461c633117e 0x12942dfc5bf0b82 0xd14463c499118b 0x14cc0f948c988ba)) (q (w 0xf2c2bc83b48a67 0x1232466c68d1197 0xdbc46448cf88da 0xa6c1c448c9881a) (w 0x15cc2e58593085a 0x5bc205838b076a 0x213434684290796 0xc1c10088c90d06))))))) (q (q (q (q (q (q (w 0x7ec206868705fe 0x233434445738d12 0x2741b788c29193 0xa6c1c148c38616) (w 0x230e4618680919b 0xed2468c1010161 0x24446847658eca 0x115c46186830616)) (q (w 0x1a0446786910ae6 0x230e21a84888ae7 0x234e216889f0b31 0x17242e5855f0705) (w 0x235e1a287c091ab 0x23661e582a30ec9 0x16fe25285bf093d 0x15cc46dc21b060d))) (q (q (w 0x67c00481668ae7 0x77c26485d491bb 0x207c24f48df894a 0x19ec470c1e903b6) (w 0x1e7430d80b9031a 0xcfc17f84570ca2 0x10342b9833d0666 0x24412b800e8ae7)) (q (w 0x1e76183830b0436 0x116a471c5c11181 0x15cc20086510f3a 0x145e29385168803) (w 0x15ce25281c50baa 0x1ba472c1e90c35 0x7a42df48e781fe 0xc1c014830a91d3)))) (q (q (q (w 0xa54012829091d7 0x23be3a7837e91db 0xa62200c8eb0801 0x21ac10a88f18042) (w 0x23d60f481da91e7 0x67a47bc2bb11d9 0x11c4328830b0122 0x10041ca845308b6)) (q (w 0x23e628b81c88803 0x100425388cf0d21 0x236e47588da8803 0x231a47dc2a30705) (w 0x12a422988fd88ba 0x1234465869091ff 0x1a3425482910402 0x80418348cb8d12))) (q (q (w 0x123434888d91203 0x1a3425488cb0cfe 0x1d0407548cb8d12 0x178406782ad0706) (w 0x15c007806b0c66 0xdbc328829511da 0x113c46547418cf6 0x115a465c38b06de)) (q (w 0x103447f88cb11fa 0x1a34254827904e6 0x7fc1a2836f083e 0x1782465c6870802) (w 0x23fe15388d98206 0xe243414903885a 0x7fc13d82791196 0xe22465c4010d0e))))) (q (q (q (q (w 0x7fc482c27904f6 0x24261998680920f 0x7fc13d82731196 0x2372465c6870802) (w 0x114c22d840b0376 0x9cc21188cb072a 0x1a1c328840103fe 0x123425888fc8803)) (q (w 0x1262465c68d081a 0x232a3cac45d0f2a 0x1d02465c36f068a 0xd1413c84b105d2) (w 0x15941c147418802 0xa8c21685990b36 0xdbc20687410cfe 0x1a2434883cb0962))) (q (q (w 0x1a3434188cb068a 0x1d0616f81fe8b33 0x166620086870b32 0x1664465c41f0e81) (w 0x1d022ccc4010d0e 0x1004343859904e6 0x237617286808b33 0x241a2ccc4010b32)) (q (w 0x10042cc88fd85be 0xf2c1da45998d0e 0xf9e1f38490920f 0x11bc0ff8423024d) (w 0x242e1f3848d05fa 0x1662296c52d03e5 0x194434384011216 0x23be15188ee9217)))) (q (q (q (w 0x243621684b50931 0xefc1e082190275 0x19440cf490f87e2 0x1e5422a890f023a) (w 0xba43d6867f0546 0x7fc1398279068a 0x100420686870ca2 0x242c3468599072a)) (q (w 0x1e5620082df06de 0x1d7e1df875f078d 0x1e56200879511b9 0x77428dc8e30a35) (w 0x100434388fc91bb 0x12223cac7950d06 0x232c3ca48e387be 0x12223cac4010d0e))) (q (q (w 0x107c1ef81ff05fa 0x129c34884a90d1a 0x100434385990f2a 0x74408086028803) (w 0x33c31945998cf2 0x22f2465c1df0f2b 0x1d2431948bd86de 0xa6c14a805711fb)) (q (w 0x17242e5855f0706 0x9241b78345094a 0x10222e4c30b013a 0x236a2e5c151046a) (w 0x172634381ff0b92 0xa5442f88170615 0xccc13b88db0ca2 0x17243408867049a)))))) (q (q (q (q (q (w 0x1d222e4c68703fe 0xd64319868106ee 0x92414a838900ae 0xc2c46d809d056a) (w 0x1a1c0ff85c90d06 0x205e12688628b93 0x172634684a90b91 0x218e15380f90bc1)) (q (w 0x7ca485c0cf0651 0xddc25245318a62 0x116c0dd8476921f 0x1d34243491188a6) (w 0x236c158843a890f 0x1a1c20081ff0b92 0x1d36160843a8b93 0xc6c18580ad0c05))) (q (q (w 0x212642481f29227 0x6340a888cb0cf5 0x24562b485589197 0x151248bc8cf0b91) (w 0x1e74201489f913e 0x1004328844f11d6 0x1394399867a8f3b 0xd141c1856b0a4e)) (q (w 0x232421d829b0c66 0xc2c183809d0402 0xe2c48b84010d22 0x236a272c79d08b6) (w 0x1394340833304a6 0x2322272c5c905fe 0xa3442684030716 0xe2418388db0402)))) (q (q (q (w 0x7ec08182ce8f3b 0x17431949198712 0x13943ce86829237 0xbfc48b86910802) (w 0xddc34044e58b92 0xe2414686330666 0xc1c46d88390d06 0x13962e482ff09ca)) (q (w 0x76a3cec0c50cf5 0x1fb4464451b8a36 0x244100819f023a 0x1a1c328830b060e) (w 0x115c48b86910802 0x20e627284530716 0xcf4025809501b1 0x1d74129835d0812))) (q (q (w 0x24761bb86329193 0x236c464891f8d02 0x100427284571072 0x221c34144e58b92) (w 0x100c027825a8b93 0x23544874839880a 0xcfc3e048c9868a 0x1a4425384e491ab)) (q (w 0x222419344e5922e 0xd5c3ae4889894a 0x254475800e921f 0x13c12d8337122f) (w 0x46c1f888769243 0x1d7c490821702ce 0x114c0fd82ff08da 0x67a10bc04f08b6))))) (q (q (q (q (w 0x194412d8337012a 0xbfc10b884d009e 0x6ec343865103f6 0xe2210bc45308b6) (w 0x2486138887784de 0x100c343821703fe 0x100427287c3072a 0x194448b887c842f)) (q (w 0x7ec027825b08b6 0x15643ca88ac8ca3 0x232c33d85210ad2 0x84c183455986de) (w 0x15662ac86809197 0x116c3e1865104a6 0x10041ca8403046a 0x194610b868309ca))) (q (q (w 0x19440ff824d0ab1 0x8d434382170d06 0x1f0c1ca845b0806 0x10da10bc40109ca) (w 0x12ac34144e587be 0x15543ce83268ab3 0xcfc25285cd0b82 0x23622e6c3630c36)) (q (w 0x170426e80eb00ba 0x17407545558aaa 0xa223e1c0bf0ca3 0x166c18785450402) (w 0x12943a485d1013a 0x1f2c075454580ba 0x44c1cb459b80ba 0x68e08881a2872f)))) (q (q (q (w 0x4f209dc10d0275 0xeb423a413d821a 0xe6e089839a88eb 0x6920b3c10f02cd) (w 0x4440d041a58222 0x67e088819e8343 0xfb21d6c3ad08ed 0xea41f843ed8752)) (q (w 0x10a61d5842887e3 0x5821f7c3a907dd 0x12b439e4161820e 0xf661d083d888ef) (w 0x912104c1eb0411 0x7b4121424583da 0x9060f682408487 0xf6a0b1c10702c5))) (q (q (w 0xe841ee43db8742 0x11ae1d2846a87bb 0x6620cdc1090335 0xe8c20e41998212) (w 0xb660f782d8883b 0x57a16dc1ef05b5 0x41409b415f820e 0x81e0f58206826f)) (q (w 0xe3a1c8c10b0721 0x42c1c9438f8216 0x17461b9878c8727 0x1cca39ec0ad0fd5) (w 0xdbc456473386ee 0x1f2e0f688b08f1b 0x22923f5c1ed111d 0xde42cd488f86f2)))))))) (q (q (q (q (q (q (q (w 0x22961b988c88b37 0x2454c4af1151 0x12fc00044bd897a 0x12de25b8000897f) (w 0x225cc4b90001 0x133400e40018976 0x12ee2738114803b 0x452266c4e90229)) (q (w 0x13b408a44e789d6 0x52e27a814a822b 0x7ca0dbc50f036d 0x14bc0f944e98a56) (w 0x12962ea84a483e7 0x720dbc5c1036d 0x15a426b401d8b66 0x134629384d089af))) (q (q (w 0x15b226cc52709b1 0x16ec29d44eb8b72 0x12de2dd84b689db 0x12e2274c5bb09d1) (w 0x16b426644b98b5a 0x13d62d6852c899b 0x139a000c5910001 0x16440f944e78b22)) (q (w 0x12f62ae84bc83e7 0x13ea287c55d0a61 0x149425f44fb8a4a 0x436086800e897f) (w 0x3a08cc119001d 0x43c00741138226 0x446088800e821f 0x3a08bc117001d)))) (q (q (q (w 0x19a400745258c62 0x14ae339800e8a4f 0x3a296c677001d 0x177c007452f8cda) (w 0x1e0038126801f 0x49a005c00b024d 0x7c41c8400d801a 0xe3e0f8838e824f)) (q (w 0x49a1c8c1f10725 0xe7c1c74127873e 0xe461cf8390871f 0x226a1c9c3a70735) (w 0x12ac45e439b86ee 0x14ee25588a48a63 0x15763438741042d 0x15a62f085450c65))) (q (q (w 0x17341c4829b0586 0xe24157867e8adb 0x157416985cd0ada 0x11c3ee456d842e) (w 0x24742b64591852a 0x12a43a6868c8adb 0x1a042ae84010ada 0x16b648d85e08adb)) (q (w 0x15b610b82e50ad9 0xf2c2d9c40f0859 0x150a2dcc56d0d16 0xfbc21e45bb8f8a) (w 0x10ec1f7c8030236 0x175606288f48b83 0x177e2b6839708a5 0x164c318c91d0e95))))) (q (q (q (q (w 0x1a341e5840f085a 0x129c14d88db109a 0x11b417f86910712 0x1a1c0ff86890bbe) (w 0x19a62b6868b0d02 0xd24336c0fb0c35 0x7fc16f86688ce7 0x23ac08846698d0e)) (q (w 0x254199825d04aa 0xb8c43e835708b6 0xe5c34381ff0cd2 0x16e434646698ada) (w 0xe222dcc29b0582 0x22743f785b90b9a 0x1a0433482d3123a 0x186a2dcc5df0d12))) (q (q (w 0xcfc1b18327018a 0x16e62dc86908b9b 0x16e22efc23b1115 0x9ec21d45b9891a) (w 0x129c24686908cef 0xf4c3aa45b98b72 0x18c42de474187a2 0x7a433d46318d02)) (q (w 0x186c318849d0e9b 0x16e422e833f06c6 0xabc46d46318cd2 0x18c633486310712) (w 0xcfc1b188e50939 0x154c48e85cc9117 0x1a0433d888b0b7a 0x7541fe488b85a6)))) (q (q (q (w 0x1f142c3849b0656 0x19ec3a588c10b7a 0x19fc20783750476 0xe2416082af0d1a) (w 0x1a2c34086691116 0x18c4169845d0ada 0x129c34846318b72 0x226e04e830a9117)) (q (w 0x1282452c4a3114e 0x1ee40ee832907ee 0x18ca456c7a30f8a 0x7a445684dd114a) (w 0xcfc1b1861b018a 0x19ec251845d0d16 0x12a434682c10712 0x1432452c6690ada))) (q (q (w 0x28c0cc88ad897a 0xe6c03f81ad014a 0x40431980dd0c06 0xfdc062864f0cfa) (w 0x17540ee84a102ba 0x7a426c84c90b7a 0x186c2ad8553018a 0x1a0419f83630b9a)) (q (w 0xe24169845d0d16 0x12a434682c10cf6 0x16e431884a3114a 0x1a04334856d087e) (w 0xd6443b833280ff 0x6b605e81da82bb 0x19a403f82e502b9 0x576254868c80ff)))))) (q (q (q (q (q (w 0x145c0e244a18582 0x16e617d887a89b3 0x173622a82fd08b5 0x19ea318c7c901d5) (w 0x19a646087a30baa 0xa4443bc04904bd 0x19a4340487b852e 0x19fa334c457031a)) (q (w 0x186c33483751196 0xd8417d82ff0d02 0x16b4143466986ae 0x227448c8799059a) (w 0x8ec1c4829b04fa 0x9f42d6c25d0d02 0x1a1c0ff86690d16 0x67a452c56d00fe))) (q (q (w 0x115c18181b90116 0x1fc34381ff0cd2 0x225c2c5889c8373 0x1262181c68b0d1a) (w 0x19ce48485bd0ce6 0x103c181874b046a 0x6e422e884d0d1a 0x1a2c1c588a50cfe)) (q (w 0x1fc34381ff0cd2 0x16b433f41b98ada 0x1a1c0ff807f0cd2 0x19ca2d6c56d0d16) (w 0x1d7c207828d0e96 0xe242d6884d0d1a 0x6e4229845d08da 0x1a1c0ff86690d16)))) (q (q (q (w 0x7fc16f856d00fe 0x97434041b98d0e 0x16b633f837505be 0x16b4339c2df1195) (w 0x1fc2b686690372 0xca20dcc68703fe 0xd24062849f0f4e 0x11b447145ad83d2)) (q (w 0x22961a488a28cd3 0x18cc05f85551145 0x15561b1861b067e 0x150c3e288a50cd9) (w 0x1784319805d050e 0x15541c4829b0586 0x15b434581b90476 0x1e7427186328a87))) (q (q (w 0xd8c14a861b00ae 0x19fc157838904e2 0x186a2a1c1b90a86 0x12fc2a7455590c6) (w 0x218e16984568adb 0x4a41e248a5831a 0x18c414348b18792 0x16fa318c05d054e)) (q (w 0x16fe345868d081e 0x215245ec81f03b9 0x9bc3b048558e96 0x6e42a1868106b2) (w 0x18c421d868c9193 0x8d412382730cfe 0xb9443383330172 0xd6408185e10c66))))) (q (q (q (q (w 0x23240dc85430d02 0x232616983368a87 0x1f4a46cc26f0665 0xd641728333048e) (w 0x6e60dc8543123e 0x19a4445415d82ba 0x6e434381ff02ba 0x12a40dc415d80fe)) (q (w 0x222e44c868c8a87 0x1fc25386910a86 0x1fe0dc815d0942 0xc9c19482d70fd5) (w 0x2743a341b986ea 0x18cc05f830b0943 0x1a041b0861b05f6 0x247434381ff06ae))) (q (q (w 0x1a1c0ff83570d02 0x12743d383268a87 0x23960e884828f4f 0x12742ea8443064d) (w 0x16f43d187c50887 0x3140f4874b1182 0x2426206890c91eb 0x19ec0528195116d)) (q (w 0x18cc30186790b32 0x3a431945998202 0x19b43ce8598916f 0x166603f868f0d22) (w 0x102c336c16f0851 0xa341cc879d8806 0xc3a48bc3071196 0x143c2c04919813a)))) (q (q (q (w 0x1074287858e8b03 0x138a48ec16d1237 0x1243ee44e380ba 0x11dc3fa88969247) (w 0x1f7223bc45f071a 0x1fd618588eb011e 0x24961998337009a 0x24a60ff892785ba)) (q (w 0x24b62a1892b8d0e 0xcc442f88ed0fb9 0x166449686808663 0x1664493891e8b33) (w 0x16662a1868703fe 0x186c31980bd0ca1 0x24b608180fb0bc2 0x1d52497c4a50eda))) (q (q (w 0x19ea20dc41b0832 0x17523aac34911ea 0x1d5430d48f58992 0x1fc340868f01f6) (w 0x1db4496867a8eab 0x1232496c67f094a 0x24ce487893185fa 0x103c14d88750859)) (q (w 0x24cc345874b0b26 0xe24496884d0d1a 0x1a1c0ff85430eaa 0x94c3ce45998b32) (w 0x1e76169830a8eab 0x2432496c45d0919 0x1e942ea490d88ba 0x2fc052819501d2))))))) (q (q (q (q (q (q (w 0xd2406284429267 0x1664495891e8887 0xd2419345438a86 0x1f0c2f04599817e) (w 0x1294081876d0c66 0x1a0433f80fb0c36 0x22be45783248f87 0x822495c3c9086d)) (q (w 0x212416d49358a6a 0x5e00b8208926f 0x1214240814907b1 0x100c11a832487b3) (w 0x85c1ca82d3090b 0xa1429a80169273 0xc5c1be84e9050e 0x24f63dc84989277))) (q (q (w 0x1004347845f118d 0x103c24c493f881a 0x186c07986029283 0xe0c1c283470636) (w 0x250e15187450f2e 0xc3c183809305d5 0x12740b6841c928b 0x4c0dc416d8932)) (q (w 0x18cc05f874701d6 0xa942f080f10c36 0x107632786850706 0x251e10883e1077d) (w 0xc4c18d841d0c05 0x1e5c48a87bb062e 0x107644386910e8a 0x10724a4c38b088d)))) (q (q (q (w 0x8441df441d868a 0x253615187c09297 0x250e34889430d19 0x20e24a7c94d0d19) (w 0x153416d495183ea 0xca40f986330192 0x23043e087c5053a 0x19f4342823b0bbe)) (q (w 0x25561ca894692a7 0x22343c6808705b5 0x15bc1c883b504fe 0xa740f9850f0a9a) (w 0x1e5c24c847b0706 0x1d142bb87c50f72 0x19f434285cf1182 0x10044aa8689081a))) (q (q (w 0xc5c18989530d16 0x8bc21c41f38d1e 0xa6c21d49538876 0x1d143cb838312ab) (w 0x1a4420e894303e6 0xa1c00b828483e7 0x107610c8776802f 0xc841ca89511271)) (q (w 0x7ce0f988869273 0x100a4a1c3951221 0xd140f94951872a 0x255e078860283e7) (w 0x15fc2e7873907b1 0xb4c22943d989d2 0x256615187508aff 0x111c222808905b1))))) (q (q (q (q (w 0xcdc12c87f492b7 0x93420147f58666 0x35c3ee495d883e 0x257e199833905ce) (w 0x186c15280f70bc1 0xec122496186a6 0xe3401dc289050a 0x152c4b0895b0762)) (q (w 0xf4427a85670a7a 0x19f4342845f0902 0x151c2e787390b46 0xec61a5834f0e8a) (w 0x18c25f809f12ad 0xa8429980eb01d2 0xd3c327867d0d0a 0x441a9861b0696))) (q (q (w 0x1f7444785e1070a 0x2e402680d50c66 0xcfc1728333066e 0xf621e8c3530c36) (w 0x1a1415082a30762 0x117c1a5834f0cfa 0x1a441e8868f070a 0x12943b681f30d02)) (q (w 0x257a1d8c7450f2e 0x1a2449d8235083a 0x180c189867d0d0a 0x1f721e8c33f0636) (w 0x1fd43bb83d985ce 0x2bc4af441d84b2 0xec100830f083a 0xdf41e8838d0d16)))) (q (q (q (w 0x19f434284f50a7a 0xc6c30183170626 0x186c1a78681067e 0x168c2a3895b06a6) (w 0x159c2a585cf0e8a 0x19f4342834f08be 0x22da1e8c313062e 0x80418744f5813a)) (q (w 0xec40f983d08feb 0xb9449243b18d22 0xf441d8868e87a3 0xec60f98681067e) (w 0x35c1b6488f910e 0x65441148b790b2 0x35c30d867b03d2 0x96433c833d0172))) (q (q (w 0x117c48988eb0fba 0x5b4265895a9047 0x15bc2c7854b071e 0x1692492c50f0ace) (w 0x251c1c58445098e 0x2494130829d03fe 0xfcc41182d305ba 0xc5c33e86850d0e)) (q (w 0x117c21586810626 0x2ec30d44c7875e 0x19c0ff84b306ba 0xa2c019833710ce) (w 0x8043ee86330172 0xc2c18388eb09ea 0x193c33e86871226 0xfd44aa80168177)))))) (q (q (q (q (q (w 0x159c29a854b12b6 0x1264206841509d2 0x1d142d187b90a8e 0x131c34585cf1182) (w 0xc5c33e8685075e 0x5e347845f0626 0x5b6287858f02d9 0xfcc0b6829d0705)) (q (w 0xc4c18b867d0d0a 0x256a0b6c45f0856 0xe3420a84c79092 0x1e5c24c816d0d16) (w 0x23043a285a30f72 0x117c00b86890b9e 0xc5c33e86850d1e 0x7dc45b40178626))) (q (q (w 0xb9410b825903ea 0x3b414080ba82db 0x18cc185809d0706 0x1a1424c84150ace) (w 0x1db418983170cfa 0x151c46087b9094a 0xc1c10887450f2e 0x115c0c685728177)) (q (w 0x24422a5c45d08fe 0x152c05d83970b72 0x1f7433c816d0d16 0x244c18588eb013a) (w 0x1a1c00b82e507a2 0x7cc34083b106f6 0x15b200bc691111e 0x1114223895b0112)))) (q (q (q (w 0xeec019847b026a 0x8043ee8679076a 0x19f4489830711d6 0x250205dc3130c9e) (w 0x35c42c416d88be 0xec400b894e83e7 0xf1c11683c0802f 0x152e49583b48763)) (q (w 0x20e202ac0f700a9 0x15b61ca895104e2 0x3a22c7c219061d 0x2b43ee45a58f36) (w 0x9f43e1479b815e 0x5c49786828f87 0x106421640178cf6 0xe2c222429f853e))) (q (q (w 0xb1c16085428833 0x8444a248238712 0xf8421e488f83ee 0x249604e879c916f) (w 0xc9a495c2350671 0xd4c1c1492f924a 0xd7c1ae81fe9277 0x102c13d866c86bf)) (q (w 0x14e42b3466d8806 0x16041ed49418076 0x51c114834b069e 0x10b42188383070a) (w 0x22743a287ef0f2e 0xefc015813a87b7 0xa8c445402b8782 0x84418745818536))))) (q (q (q (q (w 0x253e1ef84909117 0x9344944957802e 0xf94216840d0806 0xa8c34384910792) (w 0x111424a83829253 0xef4216830705a6 0x1fbc2e785a30792 0xa8c3a28797113a)) (q (w 0x5c49484910716 0x1a3444e87ef0d1e 0x100a494c68312ae 0xfa40ff4961883e) (w 0x249c4b2c49112c7 0x259e1cc895d0d0e 0x159c22481970965 0xe0c18a84950cf2))) (q (q (w 0xc1c30182d3070a 0x8141018063083a 0x8d439482870402 0x10b414f840d0806) (w 0x19f434284910792 0x1a34151868f0c9e 0x24a4344839912ce 0x168c3cc87ef0f2e)) (q (w 0x5c2e7889d0e8a 0x65e34086330d06 0x102c211804b02cd 0xf944a5441d8806) (w 0x24a61f484908847 0x24a44a5c86d11b5 0xe644ae827d0d0e 0x23524abc957002e)))) (q (q (q (w 0x1a0c4ab868d0546 0xf6a0cbc681032e 0xebc23c867d0d0a 0xf661ec830687b7) (w 0x1f7417380d5066d 0xf6a4abc95f049e 0x253c34682a3081e 0x12ca1edc68b002e)) (q (w 0x1d243a3808500c6 0x984231856712cf 0x7fc04e84450896 0xc1c493830f05a6) (w 0xed410082050406 0x1a1c49484910792 0x5c327867d0d0a 0x173c2d18577071a))) (q (q (w 0x1a3c34183db0d12 0x64422349698d16 0x13ec260815f08ca 0x12620afc64f0d0a) (w 0x57c299834b08c6 0x10b42188169079e 0x8fc11c88b307f6 0x1a3418182a3081e)) (q (w 0x164c1c6867d0d0a 0x173c2d1874b0b7a 0x57e34588c10b0e 0x1a3c1ed868912d2) (w 0x65c31986830d02 0xc3c04e89668473 0xed42b38201040a 0x118c1e482610542))))))))) (q (q (q (q (q (q (q (q (w 0x112c24881ff0706 0x236c16982fb088a 0x157c2bb85a31252 0xe340af874b0b9e) (w 0x1a1434383db0d12 0x5c13e864f0cfa 0x8e419f868b0d1e 0x57e3198683032e)) (q (w 0x17820cbc22f0921 0x65c2a182c30a8a 0x57c31983890536 0x229c33d4239802e) (w 0x1244116830f013a 0x1d143dd835b0c36 0x1a0411c83590a86 0x57e319801702be))) (q (q (w 0x8e62e785a30889 0x253c11fc8fb0d19 0x1a0c1a2874b0abe 0x19ea1edc01702be) (w 0xb4c1938463819e 0xd1413e892911b6 0x57c3a28915002e 0x1a3415188d688cb)) (q (w 0x1a0c31983db08ca 0x24bc07443db82be 0x15161e483b888cb 0x1fbc24c88730859) (w 0x21ce2b087b90aca 0x24be0fb81fb0a85 0x1d2c2c9840d1205 0x259e1cc84029207)))) (q (q (q (w 0x208c1ef841f04e2 0x100a411c22d0a86 0x208c34683c91206 0x8b42a183bd1242) (w 0x24bc19089450922 0x240e0af83db002e 0x12341f6811d08e9 0x8b4411890307db)) (q (w 0x57c1908491128a 0x208e1ed892f002e 0x12622aac3490aa9 0x10b42aa85df0882) (w 0x1d2c18185930b7a 0xf6c0af823b0d1e 0x208c345868d081e 0x5c24883c907be))) (q (q (w 0x152c10089448883 0x161c43c83f9081a 0x173c46083030aee 0x1a1c2208689071a) (w 0x1a2c11d868f0642 0xf6c497815f1046 0xf6e298868282bf 0xb9410b822d060d)) (q (w 0x152e05280e88883 0x155613d82730665 0x2432188c09d0621 0xef43468453081e) (w 0x8b446d858107be 0xcfc345827d0792 0x9dc0ff4581860e 0x16ce15185b29047))))) (q (q (q (q (w 0xdfc24c829b108d 0x1d2c1a2855f0b7a 0x1a341ef88e308ba 0x1a0c1a2801711de) (w 0x240e471823e908f 0x24dc15082210509 0x10543c682ef010e 0x24e4345823b0bbe)) (q (w 0x240c22e8499081a 0x157c2de8547122a 0x19f4342874b0e8a 0x5c0af843f04fa) (w 0xa164238683068a 0x1a2c1cb857f0bbd 0x1a0c1a2823e882b 0xe0a11fc74b0abe))) (q (q (w 0x100c1c583b504fe 0x10041698325046a 0x8fc1f48415042e 0x1a0c1a2801702be) (w 0x1d1448a874b0abe 0xa1434485cf0aee 0x1134242423f8792 0x235a13fc21705a6)) (q (w 0xbbc04389370542 0x1a2c11d85df0f1a 0xfa40ff826104fe 0x126420688fb0d1a) (w 0x1a1c11f845d08da 0x57c21f867d0d0a 0x157c3418345002e 0x1d1448a874b0b7a)))) (q (q (q (w 0x21e00b849107b6 0xb941e884410b01 0x1a0434180170922 0xdaa043c15f010e) (w 0x24bc190838901f6 0x21c03f822f03ea 0x1c94340423f82be 0x21c03f822d047e)) (q (w 0x3e41b5423f82be 0x113441c427f8712 0x1fc0fa827d060e 0x1d2c2de8499081a) (w 0xa16043815f08ba 0xa14115827f0ad1 0x103c34581f5125e 0x11743a585bd0932))) (q (q (w 0x57c03f823f0912 0x186a13fc017010e 0x12741e8835b0e9a 0x117413f874b0b7a) (w 0x57c043823f0912 0x8fe04388ff002e 0x1fc11f89290d19 0x5e00b808702be)) (q (w 0xcfc1e887c3010d 0x110a00bc15f002e 0x84c1df408783d2 0x8fe020884a82bf) (w 0x18ca13fc24903fd 0xa1614a80570ef2 0xa1411a87950f19 0x15ac2af876d0aa6)))))) (q (q (q (q (q (w 0xa1600b867f0702 0xed21adc16f02cd 0xf461008689071a 0xc1a1edc2910f5a) (w 0xf4616988cb07a2 0x1192142c2850cf5 0x24543dd863308c6 0x11cc24644158e8a)) (q (w 0x8543b1830e8883 0x8d41e883248887 0x1ac14c43d187b6 0x119617e81fe88c7) (w 0x11ce036806b0fb9 0xa6420380210e69 0xc3c1698325046a 0xa342014407860e))) (q (q (w 0xe0c2af8553080e 0x121614d80170cfe 0x12142b0840d1279 0x90a242c29b0706) (w 0xe0a29cc5670a72 0xa6c02b86330e86 0x19fc12982910532 0xf6a2b0c09d002e)) (q (w 0x157c2bb8247119a 0x1d2c2e781ff0792 0x1a2c1c9842302be 0x84c16e830f0ac2) (w 0x19fc34786871196 0xbf43ae4423802e 0x108c341456985fe 0x59a211c4150d02)))) (q (q (q (w 0x249a2bfc295008e 0x65c46181ff05fe 0x15fc13c86870fe6 0x94c201840b02de) (w 0x95410083d88b03 0x110c1c683db076a 0x1a3c345887507b3 0x157c2bb83830536)) (q (w 0x19fc2c0874b0b9e 0x1a241cc8681002e 0x105634184150846 0x1eb42218923052d) (w 0x232c17384238426 0x1d3607686328b03 0xc3a3b1c35f0671 0x232c10984230126))) (q (q (w 0x1e5600b867f0847 0x1d3602b809d0e99 0xa6411a845f115d 0xb44170838b08e6) (w 0x223c16989450ebe 0x1a4434388cb0426 0x19fc3ca86810d1e 0x24fa168c415002e)) (q (w 0xa443e1c4030416 0x221a423c0170cfe 0xc943ee82d31226 0x110c423823504ae) (w 0x1d1448a80170cfe 0xe643a28797119a 0x1054348868305a2 0x106420342d18d02))))) (q (q (q (q (w 0x173c49f89150b46 0x117c00b867f0e8a 0x223c21182d3057e 0x5c33f82131196) (w 0x2512203c68f0d02 0xa5220cc1f70416 0x211e12b840b008e 0x1f7417089130509)) (q (w 0x10ec20f81ff108e 0x19fc34886870886 0x1212142c399002e 0x106414282bf08be) (w 0x19fc34884070732 0xb443478681002e 0x1f0a142c4150d06 0x94c2c082910732))) (q (q (w 0xc3a168c0170cfe 0x5c33f82130ac2 0xf2c484840285c3 0xa6c17086890732) (w 0x1a44347845f05a2 0x1a3400b867f04a6 0x836106829085a3 0xa1420a82d10d05)) (q (w 0xb86170868285a3 0x1e5c46682530afd 0x108422f84990b8a 0xe64201840b081a) (w 0x1054348868305c2 0x19fc14282530d1e 0x180a142c2d1002e 0xb4618d830f0f36)))) (q (q (q (w 0xcc2170c24912c1 0x94c3ae8339012e 0xf2422f84808663 0x1ce400b867f02be) (w 0x1a44341837f0ac6 0x1e5420a829b0d1e 0x4ea203c2850726 0x101c168c2d10006)) (q (w 0x84c0af83c7029a 0xe4c20a86910d06 0x101e00b867f050a 0x1d2c2de816d0d19) (w 0x13d418544858d1e 0x11141fc82d30646 0xf4421d847b081a 0x19fc3408887090a))) (q (q (w 0x24543dd838d002e 0x173c2d185770e8a 0x1a4434488c10b0e 0x11ec1ec43238d1e) (w 0x221c05d82d3088a 0x5c33f83230642 0x173c2d18577071a 0x233434786910d12)) (q (w 0x101c345874b0abe 0x2ee20a8683050a 0xa520dec1bd0905 0x82c10b4285846a) (w 0x143c2d5846a842f 0x1d3c46684228647 0xc8a1e8c0170cfe 0xa52191c1b505ee))))))) (q (q (q (q (q (q (w 0x178423987dd04ae 0xe0c14d82ad0886 0xb7c236845287b3 0x127c1918498880f) (w 0x85e10b83068647 0x19fc10b82e907b1 0x1a3405d8683002e 0x1056446868087b3)) (q (w 0x139a1ecc74f07b1 0x10c42d483cf02d6 0x6d4154846b085a 0x22cc24c832305ee) (w 0x1d2c2df85930b7a 0x1a241ec868b081e 0x193c33e868507a2 0x1a3405d843f0d06))) (q (q (w 0x3f42f041b58b92 0x1d2c2c9842d055a 0x180c1ec868b081e 0xf4434483cb0636) (w 0x6d434686830b92 0xf3e1248736836b 0x57a1e8c2b11029 0xf7c47188cb089a)) (q (w 0xadc1f4843c87b3 0x110c2c8446b83fe 0x10040ff84090562 0x85c17482df0d0e) (w 0x11ce15b88648803 0x1f741f482570801 0x85c17484430922 0x1a1c10b82df07a2)))) (q (q (q (w 0xb4c1728414890b 0x1d341da830b07ea 0xfd614882950402 0xc9403d82ef126d) (w 0x91c12586810fba 0x10dc1e483f5046a 0xe0c1128323081a 0x110c21f867d0d0a)) (q (w 0x1eec3a585bd0abe 0x173c2bb8745122a 0x121434583d90d12 0x98400b867f0d22) (w 0xfd6203846a80f7 0x12141cb868700f6 0x5c33f869107b2 0x1ec15883f480f7))) (q (q (w 0x1a1c1ec8485072e 0x172434880170cfe 0x1ee0da80bb0d06 0x84c3d68877052d) (w 0x108c16f83d087b3 0x21ea1fac6871196 0x9242ae44078416 0x248c14842498802)) (q (w 0xadc1058443052e 0x85e10b82e90492 0x29c01982610a51 0x7143ee81ff0032) (w 0x63404c82df0386 0x11fc22a84530cf2 0x1034319849908ba 0x19f434286870876))))) (q (q (q (q (w 0x1ee42e784c30c9e 0xc4c14d84431182 0xe5c1c08383062e 0xfd410b874b0abe) (w 0xfba00cc0170cfe 0x1c9443d424984e6 0x640fa82b70416 0x6600b867f042e)) (q (w 0x1a0a10bc2490875 0x1ec0da80bb0032 0x1ee138886c8033 0x8fa05dc2b108d5) (w 0x161c3f783fb1166 0xe34460889d0606 0x103c00b867d0d0a 0x57a0dac68b0d1a))) (q (q (w 0x22841da423f87be 0x16c2124c2970402 0xb42130c4810536 0x84c0af83c707c6) (w 0xe6420e875485a3 0x85414c80210b1e 0xc0e129833912be 0x8bc013895703fd)) (q (w 0x249c211830f078e 0x6d4344821302be 0xcfc34383030726 0xd4c30d834f0696) (w 0x1a0c00c83450d02 0x6d634780170cfe 0xac415b82dd03fd 0xcfc34383310eba)))) (q (q (q (w 0x1a0c00c83450d02 0x982181c0170cfe 0xf24348842308be 0x11aa130c15f047e) (w 0xce419b824705ba 0x92402b80eb0172 0x256c11388488663 0xcc4348845f0902)) (q (w 0x16842bb83850536 0x173c2af85af0f76 0xe343a587451182 0x1a1434382610d12) (w 0xd3c1a5833f0cfa 0x1a0c00c83450d02 0x89e00b867f0d16 0x8fe11f82d10d21))) (q (q (w 0x1a1c19889270175 0x117c18b84c68177 0x16842bb80bb0d22 0x1d1446085cf0f76) (w 0x89c11f8689071a 0xd2c19f867d0d0a 0x641a28681069e 0x1a2c00b867f0d06)) (q (w 0x1a3c0da83030726 0x128443540bb8c66 0x2e406a86330fba 0xcfc17287d5066e) (w 0x5c33f83530c36 0x641a286810176 0x24c46540198d06 0x22aa05dc213061e)))))) (q (q (q (q (q (w 0x7fa06ac097011e 0xba418341b584f2 0x3ec00c42278416 0xf6c43a8690847f) (w 0x1ee4201868b02da 0x1a342e788c10aee 0x241430d86810692 0x9c43d6843f0732)) (q (w 0xad41c4823f06d6 0x19fc00c8687125e 0x10fc4b34261802e 0x6449782b50f5a) (w 0xb4600b867f0d0e 0xb44345857907b5 0x241413084370792 0xe2411f836b04e2))) (q (q (w 0x19fc343892f056a 0x772130c019002e 0x27447e42d18f42 0xa5c148830900ae) (w 0x19fc49782b50416 0xd642a18687002e 0xad41c483038032 0x5c33f8687125e)) (q (w 0xe22130c01904c2 0x19fc49782b506d6 0x7d411f8687002e 0x64130868f00fe) (w 0x24bc15a83890606 0x6400b867f0d0e 0x7d4343846a802f 0xb9410583068033)))) (q (q (q (w 0x986285819a847f 0x10ec1c489051295 0x1a3434383df07d2 0x5c25386910952) (w 0x12a43468559087a 0x1f140dc4303802e 0x166c26e82050406 0x186c1a480bf0ca2)) (q (w 0x193c34280fb0c66 0x19fc34083df0d12 0x1a1c43c82ed0536 0xb342f084a70d22) (w 0xb1c160815d0d1e 0x12a434685590606 0x1244348415d802e 0x5760ae8017094e))) (q (q (w 0x5a0dcc0a51129 0x24cc33c42038956 0x40430186810cf6 0x1a0c07d861b0c66) (w 0x7dc00c43038406 0x1a44181868f00fe 0x5c25484a70d1a 0x66101868302ba)) (q (w 0x129c34689290d21 0xd5c1ac81ff0952 0x1a1c25586830712 0x249a0aec019002e) (w 0x1a0c346887906ae 0x5c34384ab0952 0xeda00bc15d0032 0x119c20d40198716))))) (q (q (q (q (w 0x314193415d88d2 0x9c049810c8407 0xc2610a830e8607 0x102a198c31b0a61) (w 0x7a424f43db872a 0xf541eb841a87df 0x31c06584be87eb 0x32406684bc8803)) (q (w 0xd8c1b081fe882b 0xce404b833286c3 0xd8e2068954812f 0x1076047885f0ca9) (w 0x108e05f837701d5 0x102424e81511179 0xc2a21bc39708ba 0x11a61738467811e))) (q (q (w 0x4c4319447f8efa 0x121604e84d88903 0x102432481511055 0xe4c1e482b104f2) (w 0xf142ed883b03fe 0xb9416e8785078e 0x23cc010802300da 0xa6402b80450cca)) (q (w 0x1f9406a87ad0426 0x8e1b9877d105e 0xa5206ac309105d 0x63441044a180de) (w 0x1034263c457093e 0x20ea26cc409122e 0x21442de85190fee 0x18dc0f484d9107a)))) (q (q (q (w 0x23ac30c86650096 0xbfc1af80b9011e 0x128c199833d067e 0x7fc16e830b0c92) (w 0x21bc3f2882f0efa 0x1f940ff82dd105e 0xacc15c82bf0efa 0x23c33242b3905e)) (q (w 0x1fdc40f885089b3 0x1ac14a44e783d2 0xa4a27ac2b3105e 0x1df2285c21500da) (w 0xb9c2338543867a 0x13d433245598efa 0xacc417850b0ab2 0x854036829689eb))) (q (q (w 0x142c23486648a17 0x1df427a82550566 0x123410b4559905e 0x7fc19b82ff0abb) (w 0x15641098831048e 0x199417382970416 0x13d412a82b30a16 0x15663f2877d105e)) (q (w 0xb9c2ac828f060d 0x954159850b0cca 0x1566417877d09ea 0x1992119c3c90465) (w 0x120441a45618a16 0x225c2c485770776 0x7fc234887d0fc6 0x82c3ef83970cca)))))))) (q (q (q (q (q (q (q (w 0x1f941008213042a 0x1df412a8247046a 0x20f42ac8649105e 0x2442234c4f51062) (w 0x11dc32582e510fa 0x158223bc64d0636 0x1df412a82b310d2 0xace23484f5105e)) (q (w 0x1994185808f0679 0x20bc18382150efa 0x1174246880a88d3 0x12062ba87b91036) (w 0x1244405859f1069 0x80424083b50792 0x82c1af8619067e 0x18fc3f2877d105e))) (q (q (w 0x7fc2dc87e30c96 0x150c42f82770c6e 0x82c1d783970fca 0x1f54234882f060e) (w 0x11a63be882f08d2 0x1574324848d08ed 0xe5c41e832f05fe 0x20cc1468235075e)) (q (w 0x82c12381ff0e7a 0x11a412a86650fca 0x20bc18382150efa 0x119c19b44778c7e) (w 0x11a412a866508ee 0x20bc18382150efa 0x11de0ca844688d3 0x10b21f6c3ed0921)))) (q (q (q (w 0xf2c22284819002 0x13d6251864d1016 0x92c42f86770671 0x82c332878903fe) (w 0xb9c1d787e5042a 0x20bc3be846905ba 0x95422186648a87 0xf44417877d0522)) (q (w 0xb9c41787e50a86 0x150e3be846905ba 0x3522acc19703fd 0x7d41f640d58042) (w 0xb9416e87e50ab2 0x91c14845598efa 0xa422aec77d105e 0x164c2c28897046a))) (q (q (w 0xab441784a3085a 0x103c31f82b30bb6 0xa4412a86648ac3 0xc3c2b08233003e) (w 0x1f942ac855d03fe 0xb7417383af105e 0xacc2ed82ad09ea 0x192441e840f0c7e)) (q (w 0xb9432587e30a86 0x7e23482d30efa 0x13d400f820b07d9 0x150c32482ad081e) (w 0xb9416e864b0fc6 0x20bc41e846905a6 0xacc2ed863f0efa 0x9e4423401f875e))))) (q (q (q (q (w 0x854105866503fe 0x20c441784030fca 0x1fcc23981fe8467 0x5bc119887f04f2) (w 0xb741cc84030816 0x20bc3f282e705ca 0x131a234c8310efa 0x18dc1cc840d03d2)) (q (w 0x15a4025840b0812 0x9dc04781ff0cca 0xcfc47984a30616 0x1864418833d0172) (w 0x1d74183820b06be 0x131e3f2877d105e 0x131c42f84670cc9 0x20c423488f3067a))) (q (q (w 0xebc3be882f003e 0x6bc266853c803f 0x4b420884130482 0xfec1ff84450896) (w 0x141c2c287f902f2 0x10c2096c59d0b26 0x10242c981af881a 0x5f41c9841189fa)) (q (w 0x104e324815f0312 0x119e1838303061d 0x19141098393078e 0x1df412a8831003e) (w 0x84c3be8725105e 0x131e417801f0c8a 0xc1c06a82e70cc9 0x191441782130532)))) (q (q (q (w 0x3563be84c7003e 0xb7413d835f06d9 0xe4c18384090672 0x1eb43f28891078e) (w 0x1df431f802310b2 0x131c14c80d5008e 0x20bc00f86450426 0x1046208817c86db)) (q (w 0x7fc239822f0825 0x1eb414d833904ee 0x2164109829900ae 0xacc2ed87e50946) (w 0x11c3be863f0046 0x131c14c80d51076 0x20bc00f86450426 0x232a011c36d0252))) (q (q (w 0x7c322802305ba 0x20ba00fc77d105e 0x7a421b40239196 0x254357845b08ae) (w 0xd7c42f86250cca 0xccc05c833f04ee 0x128c12388670aaa 0x8c00f83730fca)) (q (w 0x20bc183820b042a 0x103447040d58efa 0x199402584090d5e 0x2e4312808f031a) (w 0xcfc1ae830b08ae 0x20c43ae856910b2 0x7fc3be82150946 0x20bc183820b01aa)))))) (q (q (q (q (q (w 0xace00f83730fca 0xc2c04887d50cc9 0xacc1cb85cd0b72 0x1df43f280d503fe) (w 0xc1c10582150046 0x92437c40d5905e 0x1ffc28f840f0eae 0x2f40ca81e903b6)) (q (w 0x20f437d882f0d5e 0x7c1b987df0fc6 0x8d4147828d106a 0xc2c312808f067a) (w 0x7c1b9833f06ba 0x854332802301aa 0x9263be882f060e 0x1df4124847f066d))) (q (q (w 0x20bc18382150cca 0x123c17f87d48493 0x12740f48624851f 0x1f54159c33f06ba) (w 0x1df441782490946 0x15d43dc801f06e6 0x3543f183c9076a 0x8c3ef83070402)) (q (w 0x20bc124828f125a 0xd74312428f8efa 0xcd605c80bd066a 0x55c0c883d3106d) (w 0x7740ed83b512b6 0x7a4264872f0ff2 0xacc31285c70b7a 0x1df419084a306ba)))) (q (q (q (w 0x7c1b986630de2 0x1bf43ea845f05da 0x9543578335051e 0x1df441e87e30492) (w 0xc1c10080230fbe 0xdcc06a86fb105e 0x12c26c4157803e 0x20c4205833d0616)) (q (w 0xc1c10a877d02ae 0x8c06a8399105e 0x217c23f86648047 0xcf410a833304ee) (w 0x82c01181ff048e 0x1df441787e5060e 0xa4423987868047 0x214c0ad877281ab))) (q (q (w 0x9263bd866482af 0xa3e18782990042 0x20bc3be802305ce 0xf2424887308567) (w 0xdcc251840f0eca 0x20f43f187df003e 0x84c3ef83990466 0xac437c82b30402)) (q (w 0xb94173882f0536 0x1df401182dd03fe 0x8ce00f83730fca 0x8cc22182490529) (w 0x1df401182e7105e 0x8cc105828e8467 0x1df401182e7105e 0x74424886fc8467))))) (q (q (q (q (w 0x112c2d38517038a 0x1bec16986af032a 0xb9c33287771066 0x8bc1878835013a) (w 0x119c44887df0fc6 0xb7412381ff0416 0xdcc41782550fca 0x1df401182e5003e)) (q (w 0x199422182331062 0xb9c417823304aa 0x2032119c77d0046 0x15ec283817d0e4e) (w 0x20ec13d81310776 0x82c02b806b03fe 0xa4414a86650402 0x7c1b987e511da))) (q (q (w 0x1eb43ef82dd05ce 0x8c119832d105e 0x11a43f188350efa 0x20bc3d687df05ca) (w 0x1df40118233065a 0xe4c09484108493 0x8bc14d83bf1122 0x4b40ad86ae851f)) (q (w 0x198c378832104fa 0x199401986fb05a6 0x11a43f1883d05ce 0x8439a828f0fbe) (w 0x1c9c2f6805b0f0a 0xadc37c883b0572 0x9dc0ff882f0416 0xcb412487e505ba)))) (q (q (q (w 0x1df401182e50466 0x214c251801f06e6 0x1cd41478469107a 0xcb417284a30042) (w 0x1c9c3c2820b0536 0x20ec02d82b70df2 0x9dc0ff82b90bda 0x1df401182dd0466)) (q (w 0xdcc41782490fca 0x82c1968299003e 0xb74119827703fe 0x9243f2877d0046) (w 0x244088401f905e 0xce417d88228047 0x8ce115812d867a 0x116c22981bb033d))) (q (q (w 0xa3e20b849a8493 0x116a159c2e508b5 0xcd617284530376 0xb9419a819f08b5) (w 0xf1c0a6813a866b 0x13fc0ee436d877e 0x102c1ad8402877f 0xf4e10983c686b7)) (q (w 0xa52208c2010775 0x7fa119c2990466 0x84c1b644138422 0x10de1c68444882f) (w 0x1792234c51d0891 0x1684224447f8312 0x5e62838178898f 0x1c0226cc1950385))))))) (q (q (q (q (w 0x13d61d383a902be 0x202227ec213061d 0x15d227fc1f1073e 0x1e14203451d8b0e) (w 0x4c437a440783ea 0x83e10788428a3f 0xadc21e822d052d 0x150e1ef83c0856f)) (q (w 0x7622aac29b1141 0x20222acc18f03c6 0x111a028c05100a6 0x9cc2054053871a) (w 0x1a42ed455d880a 0x16c2f4456180be 0x5a2b1c5610c76 0x140c0bf45758fa6))) (q (q (w 0x15fe03487488af3 0x1a6a2c0c1310f6d 0x93442e451f8a3e 0x18ec05e86208b0b) (w 0x2f431445898d56 0x10122c8c6b90c92 0x12a4216459b8842 0x16a615182868b3f)) (q (w 0x123a2d5c4b11171 0x211425245b1845e 0x2c003852a8b7f 0x16ec14345c58e16) (w 0x1c00585248b77 0x1726321800d0c86 0x10e421e82791005 0x180e1ca83c68bc3)))) (q (q (q (w 0x1b6a30dc3950781 0x1fb2327c2a5055a 0x182a332c1230842 0x22a233dc6ef0636) (w 0xd4c311467f855a 0xe343504683868a 0x1a1e22e88628d0b 0x1a260fa81f706d5)) (q (w 0x191a341c6830fe1 0xb240ff468b881e 0x1b429242c38586 0x16e41c4406d80d6) (w 0x7dc43c88b68593 0x1a461ef84388d1b 0xe22398c5a30895 0x8ec194473790f2))) (q (q (w 0xb2e16581fe8e7b 0xbac4a280050435 0x12a420788d28e9b 0x1dce0ad83fa8e9f) (w 0xd6a3bdc3450c79 0x11bc3bec19f0012 0x1e1e1ca845308b6 0x1df23c4c0e10c31)) (q (w 0x244185477d872a 0x14923cdc0990f2b 0x13c3cd87a18432 0x86417485248f37) (w 0x13c3cd845b0433 0x79b872a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,770094),(12,1612413468148555814),(14,127242025229758921382625287),(15,1835103),(17,98416425255046),(21,127558852821160),(29,6775141880085588885621298107613254),(40,16616688715103144019930474951534026758),(41,13651113095330943262770),(42,918828891715510410),(54,932325396946477086),(61,1026942225236975816),(63,133605763907630),(67,7708172398800219968447085843800093),(75,120960977551507),(93,15503843475),(106,8892357580805170086086),(134,91819019944070),(135,94018043199622),(136,98416089710726),(137,124804368777350),(138,14905419600110310195234),(139,95117554827398),(140,99515601338502),(147,194621209362531),(150,8412701700842472407194),(155,10847144907794660253702),(157,11275657350),(158,15436406918),(165,124523196595302106745061384),(171,316946806159425015831209566222),(174,2454461274167221145002836253540386),(175,127558852821199),(176,10994736874783114616842),(177,10994736881380184383498),(179,11544125578),(182,114852675774871425656905820),(188,1950085030084952102),(203,16711819465),(204,11289920813158069854226),(205,11289920815357093109778),(207,12081062034),(208,16241819827),(209,133052988022930),(210,16241811602),(214,11584825526706189361181),(215,13577871061738244931632),(218,1067478470241165512),(219,126034796609696959604080660),(220,28411823044005510452027406),(222,930969599633468175430514532391),(249,1094495119531548811),(257,104575551798932480008347677),(259,1468216364308684806),(260,1468229558448218118),(262,1040445877025063113),(263,1085481323139809415),(267,74962293200719307437859016),(268,8966158067348597194782),(275,133604555956371),(281,8412701699742960402574),(284,4722888963654916227154),(287,133605361311945),(288,12175256455500821782538),(289,12175328513094859710474),(290,12175328519691929477130),(292,133605831098514),(302,8634067138824709456076),(304,14352080331592878678034),(319,8670996651920655474888),(322,114363101986891),(327,14020102020550418202669),(335,13577380161131920351309),(345,133605831172274),(346,1026944424327389391),(347,132505044328590),(353,1026944424327389329),(356,1094498969366208720),(357,8892357580805304320145),(360,1562782060006162458),(364,1522266157712302098),(365,1522279351851835410),(368,1085496717980852429),(385,116009685147786),(388,13892763783),(392,14094483479),(401,517250467801930458530140274575428035346498),(408,66526963785753),(410,133605831172242),(429,129207784521866),(431,1026942225773822109),(432,1026944424931295389),(433,16174129233),(435,123160135155868),(436,16309248150),(438,127008761233542),(455,194620672491619),(456,194621209395299),(457,16242262243),(459,15705358563),(460,16242229475),(461,3394610777814538117142),(470,136355885252788),(472,127008761258150),(479,1364623676401860634),(481,1044962122311188519),(487,1058459725644046478),(488,1085492868750647503),(489,127008761307302),(492,8634116677870720508108),(493,1094503917571096746),(494,13282196226605859799080),(499,16711999657),(502,9187568551774012473544),(503,14020102016151365050397),(504,1117024664621220008),(506,2454451369437833468400015279292450),(512,123615100291544634567647238),(515,1053962173465305238),(520,1612398074918617126),(521,1040456872476901575),(522,122407096840658888262115334),(523,127008761307270),(524,133055538389193),(525,2292182186367447838471540521107490),(526,7674777865008324853814),(529,1288079523287638030),(531,1067481769849888940),(532,131957301805228),(539,13651113095330943262802),(544,16711852213),(545,13960339591),(561,932356186828841099),(562,1103507267192979656),(563,13288923274),(564,1418697662014308402),(565,9187564041576107335884),(569,132505044336841),(570,134706416484532),(571,13651113095330338922551),(575,648580472641036335),(576,13688060625574446301264),(578,1950141655537868850),(579,4722911475605470642232),(592,7674777890846378377350),(594,28992077918),(601,14351864145614343323654),(602,3121521),(603,14499438098204019736582),(604,14647012050793696149510),(605,14315123789751604543522),(606,14942159955973048975366),(607,15089733908562725388294),(608,15089887040847405711394),(609,3449143),(610,31435871654542306642804758),(611,1878064824006098994),(612,3547451),(613,3121523),(614,14647165183078376472610),(615,3514641),(616,3547409),(619,3514653),(620,11437499272096421175334),(621,3383583),(625,4722789864667407925265),(626,1121528814205984976),(627,316946806159479059026670755866),(628,14499591248083033849922),(629,3187043),(630,3219787),(631,990912328437547147),(634,15369625702),(637,3350827),(638,15503843478),(639,245127845437653925773738852358),(640,16926990832651539952484374),(641,20335034462),(643,3547439),(645,114363102011527),(647,14942313105852063088706),(648,131951596937240),(650,1292563332980850710),(651,3547447),(652,3383611),(653,4722789854223926706202),(654,2974055),(655,1035951066040360999),(657,14020102023299734405180),(658,80273610948638),(659,1035908187906162790),(660,2028448957264014187361744988487686),(661,1089951383434608754),(662,1116972981198831736),(663,1053922586415644778),(664,6510305368),(665,15052993570294320398402),(668,2150183031385254387290908018622474),(669,53332421509151),(672,2892111),(673,1121528813870399654),(674,1612416766616059942),(675,3514703),(677,10551960978765486702617),(681,3383643),(682,16174096465),(684,1414162722278776874),(686,129207784546474),(688,79170139185167),(689,113259361722383),(691,14315123807345938333762),(692,1103511116020621519),(694,73450951463264434129682638),(697,4722789852024635015190),(698,1687598),(699,3449191),(700,4722789847075960176654),(703,4722789864668481708054),(704,38689426680315922522431502),(706,1058469622188712090),(707,3416427),(708,113260167282715),(709,3481963),(711,15503376519),(712,131951865233435),(714,936862532081139847),(716,12765570287405264789533),(717,1085496717980573866),(719,1657386792527921232),(720,3416435),(721,3449203),(722,316941969976585266137321914390),(724,100949475338883040650280974),(725,13577312604388730871887),(726,38689611147776452572176413),(728,136905573933257),(729,111225898279994342463250511),(732,133605831188693),(733,12802463769505168965646),(735,4722789854223926706218),(736,74962293200719307437867208),(738,8929034874177625145458),(740,98967590600734),(741,129758143275051),(742,133605831123122),(743,28186771550),(744,10551974489564368805902),(745,2040037),(746,1414180314733232157),(751,38689574254288856049926223),(752,132506856521900),(768,684627416971264024),(769,1094503917571063974),(781,1094503917638443174),(792,34155622747824186154237969),(807,1080977166776803345),(808,10551960991959626235921),(810,80273610948662),(812,80273610948666),(814,927821796849270862),(816,981864992377716826),(818,9150670557278186610856),(820,1121529914053157077),(822,1080993118353596618),(825,133606166667471),(827,132505983910093),(829,9150566928848098377817),(831,299615645461932319828600889361),(833,123159933321309),(834,1035891143395270710),(835,133602609111123),(836,121510666248348),(837,128650444644382),(838,1085494519091962057),(840,136905372827879),(914,16309248198),(915,1008885488952279089),(916,12322934001327489499206),(917,113813011112078),(918,11142049619144025038865),(919,3383655),(920,1896078671618916402),(921,1288079525166702614),(922,94017909022854),(923,1085492869623152852),(924,3449209),(925,1008859099196284955),(926,104576031423286146071388186),(927,1035947767907999771),(928,20106703344301110340738612848971055138),(929,1589822347588845582),(930,28723642462),(931,576512431430516758),(932,576512431430483982),(933,27717009502),(934,73148498570860252624437448),(935,508965588745044048),(936,576514084926324816),(937,1080943081916342302),(938,8855495625552529318092),(939,3481959),(940,1914086473058533414),(941,38690090862213657397018712),(942,1058466873409683663),(943,74962256293719262832951494),(944,133605428519114),(945,8412701696994047139994),(946,316946806196426614562297086022),(947,38690090848697360352673840),(948,1026937277300465809),(949,8412670174545636294795),(950,3547423),(951,11142297321521979711530),(952,9039999100585275711690),(953,13355929156955920621615),(954,2482463),(955,13288808583),(956,10551960998558575091726),(957,119853277749278),(958,8966176092742424625331),(959,11142315338119512449038),(960,1360145914559447054),(961,1711434386102509621),(962,14027399318),(963,9187573052624927867082),(964,8117261028148073709596),(965,1364642366220353550),(966,1558298803491651610),(967,28411527860064937010446350),(968,1085497268139466959),(969,123705258901528),(970,14094327955),(971,3514721),(972,3481935),(973,73450914551746493561528350),(974,1228883),(975,2892123),(976,1040440925128572958),(977,3416379),(978,2580767),(979,316947712374228441676638552090),(980,1008886590141939808),(981,8412728729038447321295),(982,127007553347786),(983,3481903),(984,1080993118353498314),(985,1414228693312036890),(986,1292563883072307222),(988,3416445),(989,3514655),(990,990912324880752787),(991,16309330098),(992,576514084926357584),(994,3416411),(995,114363102470286),(996,2744607),(997,262466865186225991416331452422),(998,16644833409),(999,136354475286558),(1000,936862535235272838),(1002,990912328639307915),(1003,136354072559711),(1004,13208413754460270542886),(1005,136353267253343),(1008,1053905541636317214),(1011,16309330130),(1012,72846340956984881857486982),(1013,2028466290842674116885172300431366),(1015,3481969),(1017,131957301846188),(1018,1228871),(1019,11585037195888474431514),(1020,3383667),(1021,16175136877),(1022,1035947767102824487),(1026,1400645325454360590),(1027,16616688732438838669006218255830958086),(1029,136347294523422),(1031,11142315338119445266446),(1032,1666398390298755122),(1033,136347495784491),(1035,1058469622188753101),(1036,981870486714032187),(1038,13208332681418425950255),(1039,3121467),(1042,1058466322848465038),(1043,129207784038539),(1044,111225898279992692725637137),(1046,113643491664804369251631160),(1052,8707921672962785788108),(1055,31133455732197912253710374),(1056,13355929156954310008879),(1062,132506252443855),(1063,1058466323049865370),(1064,14020102018901151023164),(1065,13577380161132121686064),(1066,4722875448457719054384),(1067,13893181590),(1068,133605361270938),(1069,127007486197902),(1072,1026944424931451080),(1074,114363102478537),(1075,120410617782426),(1079,115462748365003),(1080,16712007797),(1081,106696890636062613983428688),(1082,2039913),(1084,1085492869623087313),(1085,8634058125577939419334),(1087,1058466322915647686),(1088,79168461332495),(1089,2842911),(1090,4722911481652784595000),(1091,576514084926357592),(1092,4722789871818260496410),(1093,15503794326),(1094,53332421525578),(1095,133056410894537),(1096,127007620407462),(1097,1292566082363932698),(1099,1630365194696540234),(1100,136905372786896),(1101,1720343),(1102,28455207006),(1103,22482518110),(1104,16174940265),(1105,856686849419560108616812060701),(1106,134156726722611),(1107,10551960980964509982742),(1110,11326598117525976858630),(1112,127006881423399),(1114,133604756594739),(1115,132506654998729),(1117,106390194929471083827028041),(1119,4722789871266356781078),(1120,27918336094),(1121,1121530463809020113),(1122,25569525854),(1123,576524531226361948),(1124,120960977158227),(1125,15503868111),(1127,16712098005),(1128,123705192759430),(1130,995365892903387216),(1132,990912328639324365),(1133,126457931743432),(1134,4722789854223926640666),(1135,4722789853673566847002),(1137,136905574195431),(1138,113643749955257345633607705),(1139,1013394038395584646),(1140,4722852923312622231581),(1141,1720455),(1142,114363102478471),(1143,38689795628729639025442895),(1144,932356186828890247),(1146,1950108670390321181),(1147,1085491219147604103),(1148,1950088878576943126),(1149,106390195001530327535157327),(1152,1720391),(1154,15906644173),(1155,13208413754460270772294),(1157,104575551798932479471476767),(1159,8670983144970466771151),(1160,9150679560628882538706),(1162,3514715),(1164,1622039),(1165,2271899778577775247328590166507564),(1166,2271899778577775247328590166507581),(1167,14630510638),(1168,15101173963),(1170,679959),(1172,16712081609),(1173,120960977158219),(1174,2039925),(1176,16711852243),(1178,1765467133854670854),(1179,282280555201983913344918634514),(1181,12987084341976450596893),(1184,3724368744495445259213762556098501381221564482),(1185,74962366992199753001500882),(1186,133055538430150),(1187,132506655146185),(1188,1666456664482406450),(1189,8486529216131295183048),(1190,4722875442960161013839),(1191,16712081639),(1192,1094504467595583690),(1193,16175169737),(1196,4722875442960160981071),(1198,1085496717980950733),(1201,9187564044325960188108),(1202,1121528813668958412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96417187950f41 0x157410881ff0b9a 0x1e561ca86430f36 0x16f424c83490f11) (w 0x117418084a70e96 0x10c02682df08a6 0x1e5431e825b06ea 0x103410881ff0b72)) (q (w 0x190c3cd84050aba 0x1934109863b072a 0x114c238877c84b7 0xc061ca85cd05be) (w 0x11c608e83f10055 0x11c41d6819f08a9 0x2418081ff083e 0xe5412d89510c86))) (q (q (w 0x864180891088e3 0x11c412d83950c86 0xc063c3825b8422 0x1ca430c88f50a91) (w 0x254045863f01c2 0x18ec10085250712 0x140cf408b831a 0x139432486370116)) (q (w 0x9c413982750c7a 0xc0411a824d04de 0x11b4109864303fe 0xe5422d825b08de) (w 0x114a045c2190422 0x22e1ca808b0432 0x22c004846f033d 0x25612d848d04b6)))) (q (q (q (w 0x1734321855d0825 0x7a070c395012a 0xf9c2e442198712 0x115423780e102ca) (w 0xe5412d808b012a 0x107c1f081fe8117 0xe54001836c812b 0xe541e384670116)) (q (w 0x94c14a408b8116 0xe343ac889c81c3 0x93611783f082cb 0x68a12dc31b0bfd) (w 0x68e0dd84510132 0x236a0ddc5930859 0x24ea13ac307045a 0x3cc2ed8619055a))) (q (q (w 0xb342b1430181fa 0x22c32543c78576 0x11461f585e087c3 0x11b6183822d0921) (w 0x109a238c0690d2d 0xddc48544278756 0x1d6625488528e53 0x2142291c4a70a45)) (q (w 0xdd4451477d8952 0x16661bb85988f0f 0x1de2328c3790ca1 0x42c27f477986ee) (w 0x1e2625888fa89ff 0x244204ac3ab0129 0x7bc49b47958fce 0x16ce25885b28f37))))) (q (q (q (q (w 0x139a29cc1ed0a71 0x46c33244e78952 0x114608d84508ccb 0x22123adc4ad0eb5) (w 0x12c447747a1894e 0x18c61bc86308f6f 0xfd220dc3a30835 0xe8c0ae43f58742)) (q (w 0x1d061d0874082bb 0x21ca180c4b10601 0x12a414f47c38952 0x16a61b885a8853f) (w 0x5b23c4c3710f11 0xdc43db416d895a 0x177e1ba85de8f6f 0x11520abc4a902ad))) (q (q (w 0xeda1d6c5cd075a 0x94c11947d3871a 0x16b611d85ac8fbb 0xe9c0fe83ab1071) (w 0xea41d5843883fb 0xf041d883f08fbf 0x18fc08185da8763 0x1f8e15182a70783)) (q (w 0x1014201804f02cd 0x16602c80768fcb 0x10a203bc1e90a45 0x1c8a214c4050aba) (w 0x14b23f6c7150796 0x1c3c003800b001a 0x6be3f781ae8a5b 0x11623f8c23b07fd)))) (q (q (q (w 0x8c4018445988ba 0x8c619683068063 0x1ffe387845f0e15 0x1c005800d0225) (w 0x340864801874e 0x11d617e8474821b 0x120a1f6c2ff07d9 0xb9447548038796)) (q (w 0x28e05184be9013 0x12d63be84b50eb1 0x148a3acc1890bb5 0x1272291c4a7118a) (w 0x16f4343c3270d0e 0x20363a2874b122a 0x216240ac1950389 0xa4240dc04b009e))) (q (q (w 0x82c410c307065a 0x183c1ab882383fe 0x17fa415c01f06b2 0x20ac417c60b06ee) (w 0x17fa415c01f070e 0x20ac418c60906f2 0xb4c23481de9057 0x11a619c83330172)) (q (w 0x20ce0068007021d 0x20d636b81310d2d 0x1de441bc0bd0c45 0xf7c015483b81d6) (w 0x1b4411d86e0907b 0x20de06788369087 0x13121cdc23b0735 0x56c35144c58262)))))) (q (q (q (q (q (w 0x12bc3e048458d26 0x3400387a8908f 0x12bc3a848498016 0x31406786189097) (w 0xdd41bb863a90a3 0x217605f861e90a7 0x2122007c00b001d 0x1c29348498de6)) (q (w 0x217e380800b001a 0x1712431c1010c21 0x40430a45c5801a 0x21ae11a83fc90d3) (w 0x10f20bcc1790949 0x8b4392486d857e 0x1e240348742845b 0x21ce254889c8e87))) (q (q (w 0xc2a43bc0bd0a95 0x1a4368487d8046 0x225603480ec910b 0x1dca451c8830b31) (w 0x240cf48a9881e 0xb4616883289157 0x22be067805b01d5 0x14ca459c34b0a1d)) (q (w 0x22ea1a5c34f0696 0xd3c45948b9862e 0x22ee2b781269167 0xa1245ec057052d) (w 0x162c1fd428580ae 0x234e1a28382919b 0xc0a46bc253012d 0x94c47648e184aa)))) (q (q (q (w 0x1ac12a829491db 0xb6e17782da91df 0x23da479c0cb0965 0x233443948f584a6) (w 0xb3421d48f7881e 0x1fee1e487fa91f7 0x1f02028c05100e9 0xfdc19448fd854a)) (q (w 0x11743d343f7893e 0x19a443c449f85a6 0x1ee43e286868f4f 0x23fe45981148d0f) (w 0x1232481c2250a71 0xab4469490988de 0x2a425948d38952 0x4c11285289217))) (q (q (w 0x9ac01a82f900fa 0x3a41c08383093a 0x16f406f80dd01d6 0x146426b87bb0f2e) (w 0x2f41a981db0a42 0xd6255837303d2 0xdcc06783450b49 0xd1c101407d8956)) (q (w 0x37e0ca851a81bb 0x1942135c1e50975 0xd1c3e042f98eda 0xeec11183dc89af) (w 0x4ac0e143dd876e 0x38c0e4490d839e 0x31c479491182fe 0x4bc09584bb11e7))))) (q (q (q (q (w 0x7642ac891103ce 0x132428b850711be 0x29c48541d9894a 0x242e1c883dc8ab3) (w 0x564097812b100d 0xc5c1bf491382a6 0x16fe0ad85be86ff 0x4541c78461088d)) (q (w 0x18425e44618ade 0x2640cf491780ca 0x249e3ba817a9247 0x1a1e1a280cf0d0d) (w 0x102c413804b0465 0x33c3d98686925f 0x1ece11d87288d0f 0xc7e2748551063d))) (q (q (w 0x10ec21e842512c5 0x109416282ca884b 0xb2e0348778858b 0xff22a8c23b1081) (w 0xefc3bf4285850a 0x22b40cd43bf82b6 0x12e426a80d28337 0x3b43ba817e81a7)) (q (w 0x424042819a89ab 0x1dd602d85d88337 0x193c2f482a30bed 0x210625486f88c9f) (w 0x20ca238c4710c69 0x9fc20148338016 0x22b63f3870a84ff 0x1f022e2c70b0b89)))) (q (q (q (w 0xd142f5464f8c9e 0xd441a685329267 0x1b042ef86c8869b 0x16243a341ef83de) (w 0x63428d43518afe 0x1b3c0628620926f 0x24ee3dd84229273 0x126424e82691239)) (q (w 0x1f141318328923b 0x24f61a188c10f82 0x36003800d001d 0x1c72007c0cf0d25) (w 0x134c05548139026 0x134e40281c88157 0xdfa402c8430ded 0x103c36d437f8542))) (q (q (w 0x1e2439048438db2 0x25561a286e8927f 0x122a272c40d09c9 0x4c43e9448b88de) (w 0x256e079862692af 0x17aa4afc0f30c49 0x2fc31848fd91fa 0x22bc2fa46318476)) (q (w 0xec2457c6b70c8e 0x1d6432449618276 0x258e05e87f68eb3 0x259e35e862d0c9a) (w 0x25a635c815b0e31 0x18da19dc2350675 0x19224b5c6ab00d2 0x1ae20abc63702ae))))))) (q (q (q (q (q (q (w 0x6242f4447f88fe 0x2f4328496d8db6 0x25c61d587e492df 0x6242f280bd0bb1) (w 0x22bc37445d98b22 0x1bbc06786bc915f 0x362f8800c92e7 0x25d61ed816f12a1)) (q (w 0x17aa4bbc05b0bc9 0xcc4326497981ee 0x25ee07b85628663 0xd921adc25306b5) (w 0x33c2f2497d84ee 0x3b4074805b0bd6 0x2606273862092ff 0x18b24b3c9670e39))) (q (q (w 0x1b3433a870d006a 0x95c23146758d7a 0x223c47087ac88c7 0x57c3af824d1196) (w 0xec41d7821309ea 0x232c17e8944849b 0x1c08643b18426 0x33c36740078016)) (q (w 0x3b4074806912d6 0x4361e584868017 0x1edc3a584950375 0x6ee15183cb0eb6) (w 0x125608d83e30bc1 0x178630f80bf0d59 0x17fa3adc3cb1051 0x3f42f2475f81e6)))) (q (q (q (w 0x229c39986229053 0x238620788c6911f 0x5ea4c1c10f0815 0x53c018417b8f16) (w 0x53e0fc868c8063 0x229a06ec36f01b9 0xdc445c41f986e6 0x1e2e1b788d28d1b)) (q (w 0x1d6a1bfc4af06fd 0xe8c48d475b895a 0x234e08489129173 0x1fa22ecc5d90eb1) (w 0xdcc2d247e98fbe 0x16961b8874286e7 0x10923a1c109100d 0x48c16244258246))) (q (q (w 0x15fe1bc857e858b 0x1a1a271c37909c5 0x12bc346436f86de 0xdc61b8837e8d0f) (w 0x21521bac3750e79 0x12ac1b7437f8952 0x1a36152828686df 0x1a320b7c16f1065)) (q (w 0x1a362f286ab00be 0x17b239ec40f0ded 0x20ce02d880781ee 0xefa42ac8830405) (w 0x6242fa491383d2 0xefa48dc15b12d2 0x108a1dfc05b0312 0x314273442380b6))))) (q (q (q (q (w 0x26163b6883a89cf 0x19d637e86750c99 0x24624c2c9850b8d 0x14dc10349198402) (w 0x164432885f68a6f 0x229410145918c92 0x146628c855303b6 0x9322a9c1030b21)) (q (w 0x57c1e984fd029a 0x18ec1538156829b 0x158c32387590bb6 0x6b60f481ac82af) (w 0x186431e834909cd 0x1922126c6370c8e 0x258c38d44e782ae 0x1da2c8c62b0d76))) (q (q (w 0x108c2f240778692 0x191a211c6ad0c3e 0x20dc31e47818f02 0x3ec2a948a590a2) (w 0x108e21186368aa7 0x115a214c10f0851 0x35c3b1496385fe 0x1aac45f86ce930f)) (q (w 0x24543ce83269313 0x262e3a3809d0e8a 0xeb24c6c2351119 0x44608981190222) (w 0x21ec14882730875 0x191c1ba863a8233 0x263e31e877b10f7 0x23ba4c8c5b906c9)))) (q (q (q (w 0xde436748ef857e 0x1b52429c8530c7a 0x1b5a4c9c64306f2 0x1b6a4cac64506f2) (w 0x19124cbc64906f2 0x1b924ccc6e706ee 0x25c24cdc64306ee 0x19724b8c3a70246)) (q (w 0x198232ec52506f2 0x19224cec52506ee 0xefa4cfc6eb06ee 0x1a0435685eb106e) (w 0xa421dfc3770dd2 0x12414b4681856a 0xb7c18286809343 0x20643564681803e))) (q (q (w 0x40c1268377077e 0x93648f801f01f6 0xad418289a10d01 0xc2a1dfc01f05be) (w 0x206615a868185be 0x10dc10082d3060d 0x16f439787f9120e 0x21bc19949a3871a)) (q (w 0xe2415a82dd10df 0xddc32349a5803e 0xddc2f549a78dd2 0x26ae4d1816c9353) (w 0x1ffc38789a30931 0x268e207870b0946 0x1b72127c24f0665 0xde436c49ad86f2)))))) (q (q (q (q (q (w 0x26b432549af8c8e 0x26c616e88da935b 0x10da4d5c45f1355 0x132e25184990996) (w 0x26ce37683770c95 0x128c2078481086d 0x6244d487588903 0x6bc20449a9933e)) (q (w 0x65e0cb82ce835f 0x8c2167c3a90879 0x8c60ff84730416 0xefe18383bf1339) (w 0x82c21d827b0b81 0x1e9407241198232 0x1aac1a483ee81cb 0xf4a2e0c6cf0c42))) (q (q (w 0x84c05d84670226 0x25b448986aa936b 0x55c1bc85890c42 0x55e2b189af132e) (w 0x244e35583790c6d 0x1702127c24f04b9 0x96419945c19086 0xb7415a496d84ba)) (q (w 0x18d41bc8696936f 0xf0e1e483c286f3 0x15d246cc8d904b9 0xb0c43c80fb02ae) (w 0x7c4c988d905ba 0x23c32e41578432 0xc2c32ec33712da 0xb0443c82dd11d6)))) (q (q (q (w 0x19724dcc993003e 0x7c475830b102e 0x11a40a884088cbb 0x11a600f826f120a) (w 0x7c0e881011061 0x12143c2481786f2 0x11a440881ff0b4e 0x205c489845f032a)) (q (w 0xb4c1bc89ad0fb6 0x264c0ab865d05ba 0x3ec06c44698432 0x24142c284090096) (w 0xb0c234819704de 0x26e432e82e705ba 0x55c10c8993003e 0x55c437821882af))) (q (q (w 0x1c041e584808587 0x1c2c38787ff0e0a 0xb4c16e82b50e12 0xa6c1c9814d0586) (w 0x55c00f82190576 0xb741d382b48587 0xabc15d875d0eaa 0xb0c2e989a488d3)) (q (w 0x7c0ab821908d2 0x18d41bb869882af 0xedc0de80528587 0x165c39787f90e72) (w 0xf2c1c6842d0b26 0x267c0a6840f1332 0xe4c10c829b0576 0x214c00f84a3134e))))) (q (q (q (q (w 0x26cc3eb845f0586 0x110c4da405382ae 0x23420dec7ad04ae 0xc3c05d801f0042) (w 0x23921bbc8530426 0x1ddc1e2882f0792 0xb0c251899d08ce 0x2ee42980bb0426)) (q (w 0x2ec12b837710b5 0xb4c22287f90b5e 0x26cc0a688cb0716 0x2ee0ab88530fae) (w 0x7c0e88101105d 0x26a448f43778586 0x120c2da87ef0866 0x26641e584a306ee))) (q (q (w 0x14c14d82bd0176 0x267c3eb89b308be 0x214c00f82190576 0xec4246405382ae) (w 0x4c448f40bb90a6 0x80443a87648763 0x12341c682fd060e 0x269c20780bb1332)) (q (w 0x267c14d89b30946 0x214c00f899b056a 0x144c0a881ae88cf 0x4c44d481c70a02) (w 0x26644cf82c30946 0xc1c14687b0835f 0x2ec1cc848d05fa 0xe2442682b508ce)))) (q (q (q (w 0x266c429801f00a6 0x21bc46c405382ae 0x2ee02982e50432 0x14c172875d0cb9) (w 0x92c4da40bb8176 0x11620abc7ad07b2 0x128c0e28483031a 0x165c28b873906ee)) (q (w 0x1f5c1e5842d0b3a 0x26641cb88cf081e 0x267c16f809d1196 0xa6c15d82b51032) (w 0x7c25189a70432 0x2ec161899b10a6 0xddc3eb424b80a6 0x8644cd82b5119e))) (q (q (w 0x2ec00f805310a6 0x10b40d7891e885b 0x27418388cb051a 0xaf415a881905be) (w 0x92c10c829b0576 0x14c05d88531336 0x132c4ca4053803e 0xb4c22e83e5081e)) (q (w 0x11b42468491132e 0x205c05dc7db1252 0x6be4d68053067e 0x1ce40e383c30905) (w 0x2742e385c30a2e 0x8444cb830f02da 0xcfc00f84a3029e 0x117c4d7837900a6)))))))) (q (q (q (q (q (q (q (w 0x86613a843c82db 0x1fe42d788a10905 0x265c10c82d3086e 0x117c19f84a31356) (w 0x5b44d7899500a6 0xd644c9835703fe 0xcfc05d801f00a6 0x26bc0d78393135a)) (q (w 0xd644c9835703fe 0x19b205dc053003e 0x124419683e50732 0x5b63ed892908da) (w 0xd5c1ac81ff102e 0x2ec4c9801f00a6 0x71c4588482835f 0x169c3fc85170b5e))) (q (q (w 0x22dc336838b088a 0xc3c169832d013a 0x8662518211060e 0xc1c47582750fd1) (w 0x20440ca89128497 0x103424c85bd0ff2 0x92c169832d0806 0x117c10c833f0946)) (q (w 0xd644c9835703fe 0x92e0298379003e 0xc2c04e88151225 0x14c1bc866d065a) (w 0xf2c24185b70a2e 0x26541cc824b132e 0x7fc1bc84a30432 0x2ec4c9835706b2)))) (q (q (q (w 0x14c00f845f035e 0xd640ff816d135a 0x264c00f805306ae 0xb3c11840bb8176) (w 0x5b600f835706b2 0x6be38289a30e01 0x6ba10cc2131041 0x1d5441187090ba6)) (q (w 0xcfc0b682190732 0x14c05d835706b2 0x11b43ca40bb803e 0x1f9c1ab835903fe) (w 0x5b600f805305ca 0xd640ff822d0879 0x1f9c00f805306ae 0x120a0d7c0bb05ca))) (q (q (w 0x145c2d781c5116a 0xf2c483857b0e5e 0x7161bc84a3102e 0x265c0e2846d0fb5) (w 0x2740b6838b035e 0x8444ca82010616 0xd5c1ac81ff0e4a 0xb943f3801f00a6)) (q (w 0x8fc0ff416d8176 0x2ec0b682e50fce 0x7c029835706b2 0x2ee029801f070e) (w 0xf620b6c32d0525 0xaec08c87ad04e2 0x2ec4298053003e 0x5344d589988233))))) (q (q (q (q (w 0x269c1c98119133e 0x214c4d987d7067e 0x71a0a6c0bb00a6 0x12642e385170762) (w 0x266421d809d081a 0xbec0de830b06ee 0x128c15d867703fe 0x266c22f82c3067e)) (q (w 0x214c3eb801f00a6 0x9ec13f41af8176 0x214c029899b03f6 0x131448f41c58176) (w 0x80405d82c306ee 0xbec1858307013a 0xe641e581c503fe 0x14c4cd81bd1332))) (q (q (w 0x5340d7899f0fae 0x2ec4d988530832 0x536029801f070e 0x4644cf80bb0499) (w 0xec441f41198176 0x115c1c58201031a 0xb7c17f85b9060e 0xb0c4cd867703fe)) (q (w 0x6f44cc87d706ee 0x214c0a6811900a6 0x1ec33641af8176 0x5720e2c5b90f2a) (w 0x2d421786390296 0x20ac4d4831d014a 0x120c08481010206 0x16bc0e381c3105a)))) (q (q (q (w 0x15ec39785170b26 0x7c2518131076e 0xf2c1bb82c300a6 0xe2c48f80bb133e) (w 0x6f44cc81af038a 0x214c08c814d0fae 0x2d605d80531336 0x89c42b8443077d)) (q (w 0x5344cd80b50416 0x7c1c380bb10a6 0x19dc0ff40b580a6 0x266c05a848d05fe) (w 0x123208cc0530176 0x14c08c814b87da 0x214c05a844302ae 0x19dc02941198176))) (q (q (w 0x6be2dc8052829b 0x4c40be81031351 0x247c05d82c3003e 0x117424c85c70a0e) (w 0x267c2468057081e 0x7fc138814d052a 0x26641cb8119035e 0xcfc251844302ae)) (q (w 0x14c4cd80b510a6 0x100a08cc0bb134e 0xbfc0ff827104f6 0xbfc246414d891a) (w 0x1cd20d7c1ff02af 0x9ec14a84090206 0x123417f81ff04e2 0x214c02981190886)))))) (q (q (q (q (q (w 0x7c05a80bb1336 0x3d607a86888233 0x215c07a84430161 0x14c08c8419044e) (w 0x3d605d801f10a6 0x2d407a81570569 0x14c05d88531336 0xb8c12e401f803e)) (q (w 0x45c214405383f6 0x104c39240b58226 0x18743fb86928177 0x5b418340f58d46) (w 0x466228883c822f 0x5b633482df11b5 0xc1a0dec25f0531 0x63c0db41c58456))) (q (q (w 0x2324408409b8136 0x94010830e836f 0x103c25485ac804b 0x188c1ba86268433) (w 0x1f140ee81e90c42 0x20dc44784dd0f46 0x8643244231803e 0x18f431d86470c32)) (q (w 0x12a43904219803e 0x12a436d424b894e 0x7c12588c50b82 0x1d2402e85ea849b) (w 0x191a138c01f117e 0x9fe31e863b0bbe 0x9c600f82711311 0xa3600f80cf064d)))) (q (q (q (w 0xdd2161c7331106 0x33c11d805d0b76 0x1b5432187050be2 0xa6c43c82cd0dca) (w 0x7c3a242e3803e 0xe6c03e86f6863b 0x3140f482d080fb 0xcb611d82d1803e)) (q (w 0x1bac311840f11d1 0x1df21bbc01f0496 0x16f41fe837503aa 0x1d143a5858b122a) (w 0x7c20784a910e6 0xe6e00f888686f3 0xec637587b30c91 0xefe00f89371019))) (q (q (w 0xe5413d85b906d5 0x3141df43c38ada 0xc2c04e823087b3 0x148448a820305a6) (w 0x1b642ba87f702b6 0x1b3c31d86211272 0x1e9441d4203803e 0x7c41b80690fee)) (q (w 0x18b425388c08463 0xdd40ad87c505a2 0xb4600f88510476 0x1c740f484a7077d) (w 0xb4642882d10c4e 0x22bc16587f70c31 0xc9c2ad876d0992 0x226408188db05a6))))) (q (q (q (q (w 0x2144168816d05c6 0x15d419f86890406 0x8c431142d1803e 0x15d4168863d0dd2) (w 0x10ea101c33f0406 0xbec1b58387120a 0x1a2410183c311b6 0x7dc1b2420381f6)) (q (w 0x4c42bc423183ea 0x9ec4c842d1803e 0x1ca2171c56d072a 0x1db43e287790502) (w 0x7c25288c10a76 0x9de13b86768503 0xa744c780d10f35 0x1f043e282ef062e))) (q (q (w 0x1904460827f0a62 0x10fc19f801f0c76 0x25f213fc64d0c7e 0xd921f6c8990cd2) (w 0xfb41cb85b904ee 0x262a13fc20304fe 0xfb619f80cf003e 0x104e3b68651100d)) (q (w 0x1b4437b83750ab6 0x9fa214c0cf067e 0x10a431f427f87da 0x80c1b3827f0956) (w 0x14c418d875e84ff 0x80c31f83670c9a 0x9dc0ab836487db 0xfb610183ed02af)))) (q (q (q (w 0xa0c186809d01dd 0x8dc3a083b50402 0x78c0f3838b0e52 0x16e43b687c50aee) (w 0x173c1df82ed05f6 0x9dc1b284a51182 0x198c36886fd0dea 0x7c067833f0d86)) (q (w 0x14c449e890283c7 0x237c020801f0a76 0xbfc3948457031a 0xd943e282ed05f6) (w 0xcfc36982771182 0xfb40f180cf07e6 0x7c101827f05c6 0xb8c19f81e30502))) (q (q (w 0x78e1f6820304fe 0x7c06784130949 0xfb410183670da2 0xc8c17788b88507) (w 0x1ee40f38225051a 0x14ec298893d0f8a 0x33c21f88c1077e 0x10ac36986bf003e)) (q (w 0x78c141828108f2 0x9fc1f9833f07da 0x1f34101815683c7 0x23f20abc20303c6) (w 0x1b841b3833f01ee 0x1b84255801f0d9e 0xde20abc20302ae 0x18a431381e38476))))))) (q (q (q (q (q (q (w 0x93607d824c8407 0x80a13fc1e907b1 0xcfc126827f01f6 0x5a101c1570496) (w 0xb4c229838b0ee6 0x231c22e863b051a 0x161c3e288430db2 0x93600f824b1182)) (q (w 0x5820f1c1e30761 0x13ec46f80ef00d2 0x1e6c29980890106 0xc4c11e823703ce) (w 0x33c394828d06de 0x1c7432387b706e2 0x78c37b87030e32 0x1f143cb824d03de))) (q (q (w 0x23043a2876d0992 0x7c125843f094a 0x3be2c585508113 0x55c19f82030111) (w 0xcfc07d83768113 0x11ec3a741e38dd2 0x7c15187b711c2 0x1ba40f186e103df)) (q (w 0x22436786eb0dde 0x2260ab824b067e 0x186209ac1350fb1 0x230413f87c5051a) (w 0x1a241e188db05a6 0x2240ab824b067e 0xf0a0f1c0fb003e 0x81409a420381f6)))) (q (q (q (w 0x6ec1b883130fd6 0x191431d862f0c6a 0x34431f86490c82 0xb4c1468327064a) (w 0x1f14118833f11b6 0x15dc3a287971182 0x2240f182e30b9e 0x34600f81570496)) (q (w 0x34437e893f0dbd 0x92c19f87450f2e 0x34600f815703c6 0x182a09ac20305c5) (w 0x7c31188770202 0x1db434c863d01f6 0x120a0f1c01f094a 0x57420d849d0362))) (q (q (w 0x13ac1c883b70282 0xdc421983130ace 0x1b8415181bb0b56 0x16bc2bb829f03c6) (w 0x173c3dc87970b26 0xcfc46087450e96 0x1b8c36083f3087e 0x1b9c1e586cf0cbe)) (q (w 0x1bac1258089026a 0x7c06886ef02ae 0x1b6c4c086d88113 0x18a44b4832c81a3) (w 0x127c24641358e32 0xcfc344885111b6 0x261424e4141803e 0x344034848d08ba))))) (q (q (q (q (w 0x864428833f002e 0x3bc2ab415d803e 0x4d43138375081e 0x21440ae80d103d2) (w 0x5c0ab833f0786 0x34607d801f0112 0x3be24483bd08a5 0x1f438c82a30ded)) (q (w 0x117424c884306ea 0xc2c183809d01de 0x1f143dc828d05a6 0x158c067877909ba) (w 0x7c00b80f709ce 0x192203ec367067e 0xb8c03e40ef8d16 0x1f6044815701a2))) (q (q (w 0xb0c2fe80a50c39 0x7a408082d30c32 0xcfc344814111b6 0x1f607d808900fa) (w 0x7c36880f70c9d 0x50600f88d481a3 0x576324863f0546 0x33c14084e30bd9)) (q (w 0x3440ae833f01ee 0x55c19f807d06ce 0x3ec1e1813480fb 0x1be436d833f002e) (w 0x55c03e84ab0952 0xb4c42a40d1803e 0x1a2431488db0aa6 0x7c0ab86db067e)))) (q (q (q (w 0x12a437c80d101f6 0x1f60ab807d0956 0x17ac2e3883705f1 0x7a4081849d0c7a) (w 0x3ec367833f0c46 0x1bac254848d08ba 0x226044815700fa 0x502068c01f0f81)) (q (w 0x1b3c37082a30952 0x2240ab807d0dd6 0x22639e86f880fb 0x18fa09ac4ab0735) (w 0x1d2a0a0c6e10596 0xea40154157803e 0x116a0aec3a7023e 0x6ee18582490122))) (q (q (w 0x78e31d82a30c91 0x1c62101c7a503bd 0x2c210cc71d095a 0x31428c423781e6) (w 0x93600f8380847b 0x252a11ec01f0479 0x236a0fec1fd04ee 0x1e1c31b428185f6)) (q (w 0x1ab419f88c10f8a 0x1f430f86b70d56 0x1f435e84a7003e 0xc9c16988da8507) (w 0x18dc05f88c10f8a 0xcfc00f824b0c3e 0xf0c34481fd00fa 0x7f603e86ad0506)))))) (q (q (q (q (q (w 0x187c31b88a30845 0xb4c081807f0d5a 0x5b443c889911b6 0xd9c2e9868900fa) (w 0x18c42f2428383fa 0x1adc30f86b90c6e 0x36c03a429f8d56 0x16743b684d101d6)) (q (w 0xa9c0c48431096a 0x18f42f5840f0952 0x1b3c31186e90dd6 0x40c03f8563053e) (w 0x1f419f8283003e 0x178a03ac3670d12 0x123203fc5f30262 0x1ec1b5827b0ee2))) (q (q (w 0x1d41e188db0502 0x1d634481fd0ba6 0x140a06dc2fb12c5 0x227c34641fd803e) (w 0x3ec35784ab01ee 0x1aac35b80170476 0x12ac368427b803e 0x1d403e827a8507)) (q (w 0x1d213dc07d0d5a 0x4c4352407581f6 0x253435c429f8e26 0x1aac35784ab04ee) (w 0xa041b2807d067e 0x9ec03a823105c6 0x12ac4204075803e 0x8c600f884680fb)))) (q (q (q (w 0x222213dc01f0b9d 0xa043a642a7803e 0x1752171c07511b6 0x3a203bc077103e) (w 0x7c07640e9803e 0xbe600f838481db 0x39a075c01f01d5 0x7c19440e7803e)) (q (w 0xc8e00f8326861b 0xe0a192c01f0649 0x7c1954327803e 0xa1e00f82868653) (w 0xa2a144c01f0511 0x7c3a4428b803e 0xcb600f878e8657 0x229a1b2c01f0f41))) (q (q (w 0x7c2b94367803e 0xdc600f84a486df 0x22721bbc01f1181 0x7c01d4379803e) (w 0xe0600f88de8077 0x21a1c1c01f0e8d 0x7c4a04087803e 0x5e00f8016870b)) (q (w 0x1d3a1d3c01f0ea1 0x7c0b243b1803e 0x8e600f823882cb 0x152a1dac01f0cfd) (w 0x7c18043bf803e 0xf0e00f88c68603 0x148a1ecc01f1075 0x7c28d43ed803e))))) (q (q (q (q (w 0x106e00f88768827 0x21ca211c01f1095 0x7c47b4429803e 0xfde00f83f6885b) (w 0xdfa217c01f0b7d 0x7c0ec437f803e 0x10de00f84d683b3 0x16020bcc01f02f1)) (q (w 0x7c49e4445803e 0x116600f88dc88a7 0x37a0dcc01f0371 0x7c45740df803e) (w 0x5ee00f817a88cf 0x1352086c01f0219 0x7c4474469803e 0x120600f897e88db))) (q (q (w 0xd42242c01f090d 0x7c0054351803e 0x121e00f89588017 0x22fa244c01f0ecd) (w 0x7c44a449f803e 0x128e49d831c803f 0xe2413b870b035d 0xb8a0d7c9290576)) (q (w 0x24a44a784a590c2 0x12d60d7870b0712 0x1242262c0fb0c55 0x10842e543eb87d6) (w 0x1e642c881dd050e 0x3ac26e84e10f46 0x192c2e281e9017a 0xfac220868f0d76)))) (q (q (q (w 0xa6c38588790c56 0x12d407d81af0dba 0x132c02e864a8997 0x1b7425a82cd0bf2) (w 0x4c426941af835e 0x132e2e98736896b 0x132c0fb884d02d9 0x9dc0ff416d835e)) (q (w 0xe5a265c8010b72 0x10ec1ef85b90842 0x3ec1c3849106d6 0xfac2e984cb04ee) (w 0x6bc0b689091252 0x24a42e9816d10c2 0x213417e88da82db 0x24a424688610e6e))) (q (q (w 0x21720d7c94f0ba6 0x1282074c0e90e66 0x1400482e300f6 0xbf417588790e6e) (w 0x40c248848d07be 0x6bc18589290ba6 0xbaa002c16d087e 0x6bc049807b9262)) (q (w 0xb8e002816d087e 0xc1c494894f0435 0x97a10dc2e311d6 0x1bc14a8921029a) (w 0x40447580b10012 0x1a2417180050206 0x253c1cc81af01f6 0x86c15d82cf109a))))))))) (q (q (q (q (q (q (q (q (w 0x3b2002c16d087e 0x944da414d80ba 0x6be48c8288804b 0x86e18a83190a65) (w 0x45c20c42cf8802 0x45e1c4814b0416 0x10c2171c06b052d 0x157c2c9832704da)) (q (w 0xfa4232426d8552 0xc9a154c491091a 0xa221b5c29d0686 0x2f407542898f92) (w 0x119604f84be8833 0xa1c1a5803f097d 0x249c07644a1864e 0xc9a268c05b0997))) (q (q (w 0x1db41b844d38a82 0x71a26bc0e709ab 0x234c0be44e391a6 0xfc608e83f089f7) (w 0x932280c15b0701 0x62439645038636 0x146e44183288a33 0x14862a4876d01d5)) (q (w 0xa2602e82890299 0xa1a291c1950391 0x6540dc45218a42 0x152e02d80ea8a83) (w 0x3a623680e90d59 0x11b6201826f1071 0xde22a8c33f064d 0xd2413f45538fde)))) (q (q (q (w 0xc743dd80ea84ff 0xdda2adc0690aaf 0x40c2f244c7898e 0x2fe05f83be8adb) (w 0x10ea2b9c79906f1 0xd141264575857e 0x16061f1843c8af3 0xc9a2c2c58b06f1)) (q (w 0xd1c1864591855a 0xd1e0ab85ae861b 0xca22cbc4a70c99 0x25bc30e459d8476) (w 0x40c07d86350bc6 0x5fc48d847e8b4f 0x11cc3b145ad82fa 0x12ac1a980d08b6b))) (q (q (w 0xc36062830c8b6f 0x21822dcc45f0785 0x16141ff45bb858e 0x1bac06786b887ff) (w 0xe060ca83808b0b 0x6b205fc8a3017d 0x65420d85bf8f4a 0x170e254831c8b83)) (q (w 0x3960d680bd01c9 0xbf429d886f0dd9 0x1da437d848d0296 0x1c2c14d82b9057a) (w 0x1e407e80308297 0xa54021803190da 0x152021c297042a 0x15d4018827302e2))))) (q (q (q (q (w 0x10c14b8215052a 0xee443a87228063 0x80413d85770fb2 0xc438f86a70262) (w 0xa5c1098715002e 0x1c8c08b86fa8087 0x1c7c02184ad0962 0xc614b82130062)) (q (w 0x192c02d81890889 0x12c4021c6a7002e 0x17e421581170df6 0xa5c10987150062) (w 0x1c8c256804280ab 0x84c2fc871500aa 0x1bb2021c2970062 0x1c2c05c80cf0fba))) (q (q (w 0x13543bc40558c96 0x45e04e84fc80f3 0x129c38f816d0e45 0x3cc31541718952) (w 0x185407580bd035b 0x15fc1b880a50eda 0x192c03486a70956 0x2944344215802e)) (q (w 0x85437d81710afe 0x85600b86a70c96 0x185402d80ff0bf1 0x192c05e841b01d6) (w 0x1db400b86a70d76 0x3fe0b884c506e2 0x174405e81ad0c29 0x1db4353864b01d6)))) (q (q (q (w 0x21aa0b8c4ab06e2 0x1c6c119815b081e 0x2e406780550dda 0xe4202ac64b0e16) (w 0x4c41db829b0762 0x10c0a587ed0ade 0x29c08b89170e2a 0x16c2fc80550706)) (q (w 0x161c2bb817100ae 0x1b2c38f837704f6 0x5c353864b0ce2 0x12ac35d82150dba) (w 0xc2021c0ff0df6 0x15c02d85f9057e 0x85436e80170c96 0x14aa018c0430d76))) (q (q (w 0xf442da82550886 0x27418582dd05ce 0x2f4376862b0656 0x192c38580b9019e) (w 0x12ac02180310aae 0x85436e80ff0df6 0x24ba018c6bb0c96 0x23c3de404384a6)) (q (w 0x3fe052849e80ab 0x5ea08bc2530e55 0x1a4145414b80b6 0x5ee02d832c82e3) (w 0x19220d6c2a306fd 0x856323863b0b66 0xbaa15cc5530865 0x1dec31f42e785fa)))))) (q (q (q (q (q (w 0x7c3e4817085d7 0xbae17580d086ff 0xf4c42d82570725 0x13160a484fe8763) (w 0x14ae2f6872702f5 0x14ee09187a71131 0x154e14c826f052d 0x18a435c83670c91)) (q (w 0x1c9c196863e8b67 0x16fc1b345b58df2 0x14b6253852c8b7f 0x1b7a0a5c0bd0295) (w 0xeac0b745c5894e 0x1646258859082df 0x93a2bcc4ab0af1 0x1f544b6424f8faa))) (q (q (w 0x9b6258826c8b97 0xa0204dc1e10135 0x12b4244428183ee 0x7be25781ee8913) (w 0x432250c4ab0941 0x72c04d410d895a 0x12b625385b88137 0x142a243c4b1090d)) (q (w 0x6d414a44af8ed2 0x113418341b58e56 0x79e0f3828e8963 0xa3e20c80bd1125) (w 0x17ea2dcc15108d1 0x1742e445cf894e 0x129c35e45d1801a 0x17c625486288bab)))) (q (q (q (w 0x4b602280490259 0x18fc3e785030c99 0x107c236843a8a07 0x18f4198863e88db) (w 0x29434c43318bfe 0x3f401745f98c16 0x29400f402f816e 0x1b3c06786aa816f)) (q (w 0x33c2ce46158c76 0x59e45581668b3b 0xf661ec85e101d5 0x18fa30fc4ab1009) (w 0x2941c146218956 0x342311c69b0c1a 0x200c326462b854a 0xed21a3c3470c8a))) (q (q (w 0x17fc32485db03a2 0x18fc32286350c9a 0xbae175863e876b 0x17aa318c8850c7d) (w 0x5bc205464f81fa 0x174251416f8806 0x194612a89868947 0x7ca32ec2010771)) (q (w 0xa8c35c41f384b2 0xe541f3816e8ce3 0x23c089845a82df 0x96418583370046) (w 0x8e3b082e511d6 0x93417c82a10695 0xf444d0847284b3 0x5b42cb434b8416))))) (q (q (q (q (w 0x19de13f863688e7 0x1864430863d08e6 0x11ce21f864306c2 0x55c2de83ef0c6d) (w 0x11cc32480ef0952 0xd8430c833f0116 0x21c31b408b8c86 0x16f426487c5010f)) (q (w 0x18f40ab837106ee 0x192c1b0861910c2 0x190c32484a90116 0x1de0ca80768cff) (w 0x19fc4a7864d0c6e 0x18f431a808b0c96 0x190c1b0861910c2 0x12b4206843a8117))) (q (q (w 0x192c326833f070e 0x19fc1a386488cff 0x193404585ff03a2 0x18d4325880b0b2e) (w 0x1324043408b8202 0x55c1b889150b7a 0x18f432484a90b86 0x190c1b0861910c2)) (q (w 0x1404540878c96 0x22e2398087810e 0x186443086770c79 0x190c32484a906c2) (w 0xa1a043c0870116 0x103c2cf408b8476 0x11ce41b85e0868f 0x1a622cfc15b08b1)))) (q (q (q (w 0x142f8400f801e 0xa5c02489b48bc3 0xfe2024c4430f5a 0xeda131c26304d2) (w 0x22620a4c1490286 0x1732321c69104f2 0x11b2325c2df10fa 0xe3435a446d92ba)) (q (w 0x1a1435146778d6e 0x1a160ad876e8cff 0x14a2344c4f902c5 0xb543f8803d040a) (w 0xa2c131821f05ae 0x22c2ef838d06ea 0xde42c587990476 0xe9a102c31d122a))) (q (q (w 0x16c324421f854a 0x842ca42638bee 0x1dbc48b88ba85af 0x49a1bac15b0efe) (w 0x454275891705a2 0xdd40c181870976 0x251a093c15b1152 0x10f40ff822b0962)) (q (w 0x1f7c321866911c6 0x20042a1422b87be 0x154c0ff4375800e 0x14a610980488963) (w 0x19cc1e8454380ea 0x10ea2a1c0750a86 0x236a158c2b1083e 0x13d425841c5838a))))))) (q (q (q (q (q (q (w 0x1e7c19242138426 0x232c16f82128963 0xc1c1de81ba8aa7 0x16601680588377) (w 0x2941df81d10f69 0x1656052817a877f 0x13843d784fb0295 0x10c1ad414b8832)) (q (w 0xcac2c5828486b7 0xa84299428586f2 0x86c1cd83a70682 0xe6e18e879706d6) (w 0x13ee19f892b0b51 0x3241c180830651 0xa1a041c31d122a 0xcdc11a833f09a6))) (q (q (w 0x154419944d3867a 0x148426d82350abe 0xcce26980b901d6 0x86a269c2350f19) (w 0x125c223421b88ca 0x125e253861688cb 0x1e4a1f6c1e907d9 0x148619f849d03d2)) (q (w 0x17f42eb896f0bfd 0x213407d81030c12 0x55c3b685bd0a42 0x181c30b84a706e2) (w 0x1cdc16f81c48a43 0x2c20e2c84d0712 0xda440484570122 0x8f42de455185ca)))) (q (q (q (w 0x10342fe81e907de 0x181c253843b06c2 0x1d415d860b067e 0xc40e2845d0aa2) (w 0x183c30b852108be 0x89c1a58600847b 0xaec221823d03ee 0xc40e2855100ea)) (q (w 0x183c290845d08be 0x7dc1a542278c2e 0x89e0028226847b 0x150a1a5c2bb0a51) (w 0x22dc43045218e4a 0xc1c17d8521128a 0x128c2ff42fb8712 0x129c08185d70947))) (q (q (w 0x17f4305894f0c2e 0xbec108836110c2 0xd2c304860f0712 0x128c30442fb844e) (w 0xb342eb82270696 0x1e4c30b84a705f6 0x1543004227800a 0xb7418588eb0b96)) (q (w 0x21e4113860b10c2 0xbec16082c70c1e 0x182c04e836880ab 0x1740d7814c844f) (w 0x12a40f48412835f 0x184c0188195059b 0x17fc05e860500aa 0xbee30380fb0bfa))))) (q (q (q (q (w 0x2f413f82270705 0x17f42ff82fb0952 0x181c02a861301f6 0x89e301803080ab) (w 0xbee1a083430acd 0x49a1a0c15b03b1 0x162c0ca818f0326 0xdc41bc83410a0e)) (q (w 0x63e1598030824f 0x64e2f1805d0d2d 0xd0e32684230c7d 0x25da211c4ab0c19) (w 0x1dd41c1832b017a 0x40c2fa44a38656 0x138c1df452180b6 0x5b21dfc0bd03a2))) (q (q (w 0x124c37b8969088e 0x16840ed84ab0952 0xe3c07384dd0f46 0x130425d857111e6) (w 0x4ac0bb8153020e 0x1c0c4698131025e 0x5c422815b0d92 0x12ac00286f682db)) (q (w 0x130c1df44938e32 0x191c20d80a509be 0x1c0c35180fb0c4e 0x218c25586f70d92) (w 0x1bdc35b84931026 0x72c0b643bf8956 0x2940a5832d0372 0x17d448d86470a42)))) (q (q (q (w 0x3ec08186110c4e 0x1b2438186a30202 0xefc21582190d6e 0x1aba0a5c4ab0dee) (w 0x52c0ad816d8956 0xefe25485f68433 0x212220dc4a90d49 0x12a438344938956)) (q (w 0x1486254864889c7 0x1752294c4a912d1 0x52c0ad8219000a 0x12ac37a414b8a52) (w 0x1f3408084968433 0x150e25585ec8a53 0x1a6a2a8c4ab0ded 0x129c35445a98956))) (q (q (w 0x173c26880a50b97 0x175e00285290b2e 0xf6202ac0a500a9 0x172a101c4730406) (w 0x173c294805b0372 0xe4a0dcc1030b2e 0x113e08c88e3089e 0x27424681a30615)) (q (w 0x52c2278219096a 0x16a43e6807d031a 0xee428e83fc8347 0x86410082350262) (w 0xa5c14a840d0792 0xafc2ba886d1132 0x1a402d82830a86 0x16a431081a300ae)))))) (q (q (q (q (q (w 0x52c03e85510f9a 0xadc10b82948347 0x142cb80690b8a 0xefa10bc057078e) (w 0xade290805b0206 0x165c02d81030b9d 0xadc1e382171132 0xade1b08202842f)) (q (w 0x53c1c4836190c2 0x17542cb87df031a 0x67c04c8794878f 0xd8409081f70342) (w 0xf1c1cb8389084e 0x165c3ef818d0876 0x16ec15b41a18baa 0x7de16385d50b2e))) (q (q (w 0x97402980990349 0x21e40fb80fb0406 0x17540d082c10576 0x143ef818d0b2e) (w 0x132c072847e80a7 0x3ec08185e100aa 0x148420d824b0202 0x68c10b80530133)) (q (w 0x1c4a029c18d0296 0x24440ef40e58952 0x68628385170992 0x16343e987fb07f5) (w 0x5b40ca81a10af6 0x15440a58031071a 0x6862d481310c42 0xa0c14382b30c3d)))) (q (q (q (w 0x150c14d83d100b6 0x11bc24982c5084a 0x1efc22a85cd08a2 0xe5c31087cd00a6) (w 0x16c2a141a3875e 0x141c249817f058a 0x1734228854908de 0x14c0a581a308aa)) (q (w 0x16a409886210f9a 0x14e0d083af072e 0xe4a0d0c4ab0c49 0x8620d1c1190456) (w 0x14e3e681a300a6 0xa3a0d2c4a70e2d 0x129c4b341df80b6 0x29407684dd0f46))) (q (q (w 0x1429485cb0b2e 0x14e029821701f6 0xc20fbc2bb0529 0xf24436420388b6) (w 0x18f4428887a842f 0xa3e25486b884bb 0x3ec29085f10832 0x5fc28287bb00fa)) (q (w 0x1482159c0530296 0x77a15bc3bf00b6 0x704268847f03d2 0xefc20d814b0132) (w 0xacc29080fb0be2 0x14c03e8103056e 0x266002851080a7 0x25441c584770061))))) (q (q (q (q (w 0x52e48289210806 0xbf41c488cb032d 0x11740a581ff05fe 0x1244147848d07ca) (w 0x13742d080050206 0xadc29080a501da 0x14081805302ba 0x654147414b8132)) (q (w 0x15c42c183dd0722 0x7240e381a90982 0x6140c084c30aee 0x12a419684df0cde) (w 0x394052813101da 0x138c1df82b70a42 0x11e40a5805307e6 0x26604c80050206))) (q (q (w 0x3960f0819103b5 0x1600280990835 0x65401883db0389 0xa1c11a804102c6) (w 0xa6c15d83870b8a 0x5442e5824b07e6 0x165c07684e10f32 0x1d411688608133)) (q (w 0x694100860280eb 0xb41db813b003a 0x1d0c01883910022 0xf242ea8159032a) (w 0x13dc2b88099087a 0x1b3438684cd0982 0x15dc0e481c703a2 0x11a426f81070986)))) (q (q (q (w 0x29407681850302 0x173c2cb859500b6 0x92c2e584970206 0x494002805307e6) (w 0x15042cb401d834e 0x744016c5cb0baa 0x26600284970b96 0x5d42eb414b8062)) (q (w 0xe543f2416382ee 0x4c40d2814b030b 0x14c09080050b96 0x175a0a5c8fb02c6) (w 0x58e0bb81750206 0x186c1ca85cd0129 0x6e40c6802d0062 0x4c40d2812900a6))) (q (q (w 0x7440a581630b96 0x1400e85cb092e 0x165c2e085d4805b 0x172c24b80fb0c5a) (w 0x2520a5c005005a 0x186c1ca84350592 0x4a4029814b0062 0x742e58131034a)) (q (w 0x6fc2df4095800a 0x3ec0dc862d0b2e 0x17540ca814b8b96 0x4c40d281850062) (w 0x25400e81210b96 0x92c016800500a6 0x52c0bf401d800a 0xc40a881950132)))))))) (q (q (q (q (q (q (q (w 0xa1c11a89750812 0x2dc27087af0f32 0x199424b85cb0b2e 0x171402f829b0baa) (w 0x23ec2e7843b0576 0x14c00e852d0842 0x1c3200ec0050496 0x654485402d894e)) (q (w 0x13042ea84eb0b06 0x41c0e581d10976 0x11a40e381c90302 0x14c1f981310b2a) (w 0x130c016824b0856 0x29407684df0aee 0x2c2016c05b0b96 0xc1c1e280930272))) (q (q (w 0x17141448201061e 0x16041f1834b0536 0x165c052802d034a 0x172c24b81030b9e) (w 0x7409f80050496 0xe643f240058202 0x7fa00ec1211212 0x1f2016c4930882)) (q (w 0x166c016405f800a 0x5fc1c581510aba 0x13842bb87af076e 0x16c20c813109be) (w 0x5b42a181a10432 0x253c1f486210b52 0x12441e4805f07d6 0x25c400280fd01e6)))) (q (q (q (w 0x11044b2402d80a6 0x150c15f828280bf 0x256002805b00d2 0x5443ab80190b35) (w 0x14c0e484b50a26 0x233c01840198262 0x25400c81950133 0x10e40ff82190792)) (q (w 0x10844a986910876 0x14c4b8805f0926 0x1884052816d07d6 0x1401684230b52) (w 0x2542dc84088033 0x74249842504de 0x2941f583af0262 0xb421185a90c42))) (q (q (w 0x6420f81fb000a 0x253c10c401980a6 0x1403e80050032 0x1600b80050f9a) (w 0x141b8401989aa 0xb60028556803b 0x156a029c0050655 0x1415c405f800a)) (q (w 0x1a9405f862880fb 0x25632486130dd6 0x17fc0f1831b0685 0x96c32640bf8c9a) (w 0x4fe17280308273 0xc20a5c19d0061 0xe54018416388ae 0x5d621f839282db))))) (q (q (q (q (w 0xbe20c0c44d0061 0x141264185800a 0x65e00284828323 0xc20cec2df0061) (w 0x1421841a185d2 0x69e0028498834b 0xc9a0dcc0050935 0x1424e41c5800a)) (q (w 0x76e00284328397 0xe620efc8590061 0x141b74219887e 0x92e4a18030845b) (w 0x55a126c43f1289 0x1413d4157800a 0x9be002837684b7 0xde213dc0050639))) (q (q (w 0x141c14283800a 0xa3e4a880308513 0xc2159c7250061 0xcd4018423f847e) (w 0xae600283a6856f 0x8e20b2c00502c9 0xeb40184239800a 0xb1640480308583)) (q (w 0xdca068c00501a1 0x10fc3ff42c7800a 0xb7e00283c28593 0xc2124c2490061) (w 0x1420942e59036 0xbe61b4803085d3 0x10ba17fc00507ed 0x140ec4307800a)))) (q (q (q (w 0xc6e002843683b3 0x11120bcc00502f1 0x1448e431d800a 0xcae002857e864f) (w 0x1162196c00508a5 0x1406f4335800a 0xd2e002848481bf 0xd421b0c00507dd)) (q (w 0x1424f4351800a 0x446088803086d3 0xc2168c00505a1 0x2ec018436f8ec2) (w 0xa9e00282a68177 0x9fe018800504fd 0xdaa138c00504e1 0x2424018436b800a))) (q (q (w 0xdce21f847486e3 0xe020fec00503f9 0x1407f4377800a 0xde630d803081ff) (w 0xffa1c0c48b0061 0x1426b4383800a 0x1ee21f807a8713 0x131a1c9c53b0061)) (q (w 0x10fc1d84395800a 0xe9e3df80308733 0x79a173c43f05cd 0x8c01841e7800a) (w 0x5be0b780308047 0x1e21d6c0050a01 0x1412c4079800a 0xbae00282ea84b3)))))) (q (q (q (q (q (w 0x188a0f9c1f30061 0x142cf43b1800a 0x8160028204877f 0xe6a1e1c0050c55) (w 0x154c018439b800a 0xf6e3258030878f 0xc21f1c6810061 0x1410f422b8456)) (q (w 0x6ee0dd8030843f 0xcca142c0050509 0x140414333800a 0x36e06d80308107) (w 0xd021f2c0050ae5 0x140934341800a 0x1600284a2824f 0x772018c0750061))) (q (q (w 0x3141a481e905fe 0xa0c1c688cc80eb 0x1adc0b286b4818b 0x18fc3a981a483bb) (w 0x1f843b942ff8c92 0x164a1a4c6450c8e 0x145407343e982ae 0xfae080805481cf)) (q (w 0x1a4a1e5c3cb0fa5 0xfbe35b86b512ae 0xeb21fbc0f70c39 0xd4c1f643fb832a) (w 0xffe02b805287fb 0xa0a209c34501a1 0x16c18e42838eae 0x63c04882f88837)))) (q (q (q (w 0x23c17c4091856e 0xcdc02682c50caa 0x18d2026c13f06de 0x2e420e829b058e) (w 0x21841cb869b109e 0x4fc34f823f1196 0xb14026833f0122 0xd820c7c2f9013a)) (q (w 0xd9c20684dd0f72 0x1a4c31a861d0812 0x23c32a81f305ca 0xb14026833f065e) (w 0x19e2047c2f9013a 0x77c11a863506fe 0x2741598201011e 0x23e0c7869705f2))) (q (q (w 0x171c3b683670c69 0xbe404e833f0396 0x8441af861d03d2 0x1a7c1598091072e) (w 0xd431a418f809a 0x63c22e8163031a 0x1a54329869d0d26 0x1a6c1af861d027e)) (q (w 0x2441cb821110c2 0x23c026869f0566 0x1360e88364806b 0x23e1d583a90f21) (w 0xcea0b1c29b0825 0x248c456418f85a6 0x5a0f9c125074e 0x7cc27a838d1152))))) (q (q (q (q (w 0x1c2435984290b16 0xf540f388fe8423 0x1c3c16481ef0f06 0x16f43628667073a) (w 0x1b542d581ad028e 0x1acc0ab85930422 0x174c384840f03e6 0x6b44b88704835b)) (q (w 0x62420d41ad8fbe 0x7bc081800c83df 0x1a7c00b815d10be 0x6b4379808f0e12) (w 0x494091811f0b92 0x172402a8052801b 0x48c08f81250202 0x1560d686f30d3e))) (q (q (w 0x49402a81030ba1 0x6b43798123023e 0x712006c00d0daa 0x1dac06a40558962) (w 0xa4a047c00d047a 0xa6208fc06b0ed2 0x16c029412387fe 0x576067851a824b)) (q (w 0xebc1cc8891078d 0x5760ae8732835b 0x1aba0f9c8bd00a5 0x12020aec6e102ba) (w 0x3408f40198032 0x17cc4ab85f4823f 0x6240bd42118bc6 0xa6c11a805482f7)))) (q (q (q (w 0x8401482d70532 0x198202ac3450053 0xb8c14887a9131a 0x24c1698769095e) (w 0x8f6006819d060a 0x6960be81a5053d 0x141c0d280530eb1 0x10340ab801d0b26)) (q (w 0x1ff40bd41a58812 0x5ee31e85eb0dd6 0xa4400b829b0349 0x44412b808f008e) (w 0xdb2088c057033a 0x27408841a582da 0x2bc0d2823d0126 0x16c40ff4111860a))) (q (q (w 0x209c204818104f2 0x1bc3e8873504ae 0xc14088800d033a 0x2d2088c0af047a) (w 0xa6414b825707a2 0xc1404980af0222 0x14aa05ac00d033a 0x5ea088c6f90a3e)) (q (w 0x274175811100aa 0x89c11e82d3002e 0xc141e8829b004e 0x2d40588443033a) (w 0xa205ac00d0126 0xa631f863d0ef6 0x61402a807b0cf5 0x12040ae84db0abe))))))) (q (q (q (q (q (w 0x8d4221829b013a 0xa418280210532 0x5c16980930162 0x11cc19140b5816a) (w 0x13743e280f30d06 0x44600b82d30902 0x44433082570245 0x95c0b182908223)) (q (w 0x44431f863d0a4a 0x24c04e80b5015e 0xb0c32c40b5860a 0x14943d48661068a) (w 0x24c169809d015e 0x182c16786ac8223 0xd3c360865f0dc6 0xa2406882b900aa))) (q (q (w 0x2740ae8011013a 0x8d405a850b0536 0xa418280210532 0xb4c04981110162) (w 0x4618280b508c6 0x1fbc076875905fd 0x7142b585650eda 0xcfc20681290b6a)) (q (w 0x5c19c84091122 0x114023812d0432 0x209402b82530086 0xa6006887f0536) (w 0xa408781130815 0x21fc01080d50ed2 0x4fc16e882504a6 0xc14049809d0022)))) (q (q (q (w 0x3b42924011801a 0x24c04e80570042 0x9ec3dd82990053 0x21d43264047860a) (w 0x1d64322875b00fa 0x176c31f86490ea6 0x8e443885fa80ab 0x8441c683cb0792)) (q (w 0x96c2bb81ef0bea 0x98c07640b58262 0x48e09285f28223 0x48c05a888100a5) (w 0x1eec02a80b58222 0x105c0ab827b0b26 0x11c001811f002e 0xc14169809d01aa))) (q (q (w 0x4409f817505ba 0x2d400b4047801a 0x9ec3dd82d3013a 0x11c12a830307a6) (w 0x15609f801102ea 0x27402a83d103e5 0x15600682dd060a 0x9ec3dd8029052d)) (q (w 0xb7418280550ed2 0xa6006804704aa 0x161c10780ef07f1 0x191413780210fc2) (w 0xf4c01486470a4a 0x91c12a81ff0606 0xb740ba8047046a 0x340088093027e))))) (q (q (q (q (w 0xc9411a82988053 0x18fc18282d30ef6 0xa413d89150c7a 0x5c3ac831c808f) (w 0x193202ac05700da 0x154023406d891e 0x11e31a86450126 0x71c1e4847d00d9)) (q (w 0x8e400b813112ae 0x191c16982e70fc2 0x96c2bb801d0a2e 0xf44221852480ab) (w 0x11c02a819d011e 0xc14049809d0c8a 0x3431a80290022 0x944488212808f))) (q (q (w 0xc1402483af0606 0x6a40eb8260804b 0x71c0e4808505f6 0x245428b8329064a) (w 0xe2c13d801d0706 0x8d410e822f02be 0x6b442d82130252 0x18fc31c864105a6)) (q (w 0x1560ce83af0c7a 0x5c09481fd02f9 0xf141e4807c80db 0x15c00b875900da) (w 0x1da4324802500aa 0xa404e819d07a2 0xa6c00886470c6a 0x3402383050092)))) (q (q (q (w 0xf4c0138416804b 0x44023802502ea 0x4f40ba8416804b 0x3a2013c011004e) (w 0x9ec3dd848101e2 0x27400180b1002e 0x11e0148093004a 0xe3412d81950e61)) (q (w 0x195429785270cb2 0xb4c023825f11e2 0xc1412681fb0126 0x5d401383d30052) (w 0x2740f940118022 0x1eec2408016804f 0x340ce876904f6 0x94014809d004e))) (w 0x8c3050022 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(2,702640709861367830),(3,1026919682631073959),(5,10552519508133482323990),(6,229),(7,119850391560219),(8,123159463977111),(11,46),(12,981863886758338582),(14,432),(15,1288072927291629590),(17,129207382007922),(21,127558852821160),(22,2080587790),(23,7379454318343925956742),(24,8597209682773582397554),(26,14697775158),(29,827043686533867342118183862342),(33,8670996659618042208395),(38,544998782736457753),(40,24846642980786600741089406530492738447876611489798),(41,2080555022),(44,82209907568657337927475207),(47,43433863667738),(58,114860719424477891580616733),(59,4464630029826598035485),(60,50031738740750),(61,1121516168143847539),(62,62129386946608),(63,1035907082286850064),(65,50032745373715),(67,123709890822174),(68,1080992568462647392),(69,12322906976431257542670),(72,15168397426),(74,8855419025871459975250),(75,120960977551507),(76,16711852146),(77,126034796605192810220724249),(81,1012654900665982928595003260938),(85,14462490561363849658374),(91,10551893424772149927961),(93,8523422703179605311602),(95,74962256262181965846552606),(98,517973337956999210),(104,6510313552),(105,1825580289944514897476308764278790),(106,8892357580805170086086),(109,121510330515570),(110,12765583798204147130397),(111,517946946456313882),(112,1058466322915647630),(114,11585073224685896048666),(115,16624574865262352122691598),(116,1288149350664626198),(117,157232243359758),(118,157232243326990),(119,131957099700254),(122,11585609206367934341146),(127,409860005374976025),(134,544997684231733304),(135,94018043199622),(137,124804368777350),(138,14905419600110310195234),(139,1058466322848489614),(140,1121528814071767266),(147,2292177234606626555610944575389727),(150,8412701700842337722507),(154,6510313560),(155,10847144907794660253702),(156,1116976276981882910),(157,11275657350),(159,14698569842),(160,86446461225628508497600559),(164,1612345298024603689),(165,99517816004722),(166,1288072926217814033),(167,132506655137993),(171,413),(176,10994736874783114616842),(178,517972787932479526),(179,98968060395691),(182,129208120270962),(183,9187537021626939244658),(184,12322780866295170981919),(186,15705333875),(188,26391433527334),(199,990912324880195659),(200,193520556802136),(201,927820691699654671),(203,1693419988130267192),(204,11289920813158069854226),(205,282270278373146871828672757766),(206,14295916658),(207,12081062034),(208,14161174642),(209,136905372811495),(211,208914994790492),(215,12323713114717175406609),(218,8744783628215493673102),(219,111833755868118619773624370),(220,208914994790460),(221,128108608503922),(222,70730204160229230425260170),(226,193520556802128),(229,208914994659388),(236,2028404386284037918960722901221407),(237,1657386792259289136),(238,8634112117636982063142),(239,120410080493682),(241,1080977166776803358),(243,1711431637256331309),(247,4169428061659701960721),(251,1085491219147604110),(252,10551974491763392094230),(257,124258908258418),(258,19109822912281631034617071769791774734),(259,1468216364308684806),(260,1468229558448218118),(262,1040445877025063113),(266,111230030895656834140217374),(267,132505043869801),(268,15436898419),(269,136129065463146919049809389030130734678022),(271,53332220174353),(277,136905372786802),(278,30790016974870),(280,66526963794000),(281,8412701699742960402574),(283,86321797415046),(288,12175256455500821782538),(289,12175328513094859710474),(290,12175328519691929477130),(292,124258907996274),(293,74962071826278524797993074),(295,1053963273782313099),(300,123323420558933362301591618),(301,420),(302,856725237389638849465598566430),(309,960671695881713977011655163933),(310,1855545175393804336),(311,416),(312,8043708236829399703574),(314,128108541395150),(315,16175046861),(317,428),(319,62678270173213),(320,126458669998286),(321,359),(322,62871780058454819286016022),(323,1504246261309063182),(324,2080587798),(325,1504245711217672206),(326,12765561280206010277919),(327,1062978720179503218),(335,1080990361922691111),(339,50583642456090),(340,1121528813668950220),(344,132506923425997),(346,1026944424327389391),(348,6510280784),(352,1117016964482875506),(355,3579082725447916797974),(357,10551947481162623344671),(358,508939196841566234),(360,463901001343385614),(364,1522266157712302098),(365,1522279352187379730),(367,7785513052),(368,1085496717980852429),(372,32989308665882),(373,123159932698654),(380,14698070130),(381,117269494288334069109948482),(383,111230030850586753274085406),(384,1585351189058035742),(385,116009685147786),(387,481918149437308975),(388,13892763783),(390,12765583798203610259485),(392,14094483479),(397,53332421509149),(398,463901001410535438),(399,297135835857880420980431011864),(403,63140682836628136580608174587552268354),(405,43433863667734),(406,53332421484570),(408,1117015867521171486),(409,66196436693305054948745230),(410,32989308600346),(416,2170465435548038798584885272657951),(417,1117015858796429342),(419,1657386792460812368),(420,896339319089083022074815307806),(421,66527433523256),(422,123314123386407213708361757),(424,927827288299659286),(429,1058471271926030543),(432,1711427238203187229),(433,16174129233),(435,1288061931101593622),(436,50031738740758),(437,1585320401255915597),(439,120960977551474),(440,16711590002),(441,134704335847539),(442,75264524642111064458494120),(443,517946396431958042),(444,1058473471284396146),(448,136904768397426),(449,58830449360938),(450,454634856505781752285016908601761049657410),(452,17044175241230),(455,194620672491619),(456,194621209395299),(457,9187564043226246914162),(458,63779392602162),(459,15705358563),(461,123314123386406114666496025),(470,481917599077490714),(472,1008889885857407002),(474,74962256289213459215810590),(479,481918149437284378),(480,6442696720),(481,53332488609809),(485,108203325485551235583762470),(487,1058459725644046478),(488,1085492868750647503),(492,1288149350664626190),(493,1017930623036211314),(494,891425031574052344718489354278),(496,129208119345182),(497,14295416946),(498,335),(499,16711999657),(500,369),(501,123698749366295),(502,544998783004925981),(503,108207494967626950399967279),(504,1117024664621220021),(506,299615645683329272013247643682),(507,9731227676),(509,4243233054552609906714),(510,544998783340470301),(512,123615100291544634567647238),(515,1053962173465305238),(520,1612398074918617126),(521,6510305360),(522,122407096840658888262115334),(524,1288061931101593614),(534,62129588420650),(544,16711852213),(560,549957784193497929607120731413282958934050),(562,13651108588432176685106),(563,10552591572331100192815),(565,9187564041576107335884),(566,1085496717980844237),(568,113253321924623),(571,13651113095330338922551),(576,10552519474048621862934),(579,62128917250127),(580,544997684231667760),(586,132506856513705),(592,32156760381857084095158364856459160759616114114566),(594,8486529218331325087944),(598,66528171884636),(601,14351864145614343323654),(603,14499438098204019736582),(604,14647012050793696149510),(605,14315123789751604543522),(606,14942159955973048975366),(607,15089733908562725388294),(609,3449143),(610,259997331267128355574866067462),(612,3547451),(615,3514641),(617,1558357078010716186),(620,11437499272096421175334),(626,1121528813870252141),(627,8855491110952751194142),(628,14499591248083033849922),(630,3219787),(631,990912328437547147),(637,827010140613364059372920627214),(638,15503843478),(639,29922832695026112912244742),(641,12987624843750588792857),(643,3547439),(647,14942313105852063088706),(651,3547447),(652,11142342353119804121105),(655,1035951066040360999),(657,11437499272096353927190),(663,1053922586415644778),(664,6510305368),(665,15052993570294320398402),(667,1837511533753065478),(668,262473514573395310948597170186),(674,1612416766616059942),(675,3514703),(677,1288055334031802385),(682,16174096465),(684,117570471175457090184601610),(686,129207784546474),(688,79170139185167),(689,113259361722383),(691,14315123807345938333762),(692,1103511116020621519),(694,15099969552),(698,132506990534801),(699,3449191),(700,193520556793944),(706,1080983764852793371),(707,3416427),(708,113260167282715),(711,15503376519),(712,1585329197751697425),(716,1558295504352436253),(718,104576031409769848825667615),(721,3449203),(722,34155733486838173420216342),(723,1288153193788170294),(725,13577312604388730871887),(726,91282754871981364071415822),(729,1288161445293195286),(731,6510215197),(733,8892357587952935330001),(737,3506289),(748,8855139796090580492315),(764,981868287690530839),(778,119860592492571),(792,1008919572671488015),(807,119857035821072),(808,8412701699742826209419),(814,1612398074985766950),(822,1080993118353596618),(824,1080917242319331386),(826,1117015863360159794),(827,1053968764360220730),(831,1053968764360220726),(834,91277847448039477437923375),(835,1585333595798102089),(836,14905446625006609326090),(921,1288079525166702614),(923,1085492869623152852),(925,1008859099196284955),(927,1035947767907999771),(929,2028404386284037923462673126735878),(937,1080943081916342302),(940,1080943078694838302),(948,1026937277300465809),(950,3547423),(951,11142297321521979711530),(957,119853277749278),(959,11142315338119512449038),(960,1360215733547810830),(961,1711434386102509621),(962,14027399318),(964,1585329197751697487),(965,1585329197751689233),(966,1558298803491651610),(971,3514721),(974,1228883),(981,8412728729038447321295),(989,3514655),(993,13024522774475814174800),(995,114363102470286),(997,262466865186225991416331452422),(1001,13208386729564038815782),(1006,8670996655768945770638),(1008,1053905541636317214),(1009,62127843434526),(1012,8892375605099619737734),(1017,131957301846188),(1018,1228871),(1019,11585037195888474431514),(1022,1035947767102824487),(1029,136347294523422),(1031,11142315338119445266446),(1032,1666398390298755122),(1034,11437499272096421175318),(1038,13208332681418425950255),(1042,1058466322848465038),(1044,10268131344),(1049,8264848462943088795663),(1050,1035941169227751463),(1052,8707921672962785788108),(1054,1121528813870399656),(1058,128646484713515),(1062,132506252443855),(1064,85768014356507),(1069,127007486197902),(1072,1026944424931451080),(1074,114363102478537),(1075,120410617782426),(1078,132506722099345),(1082,2039913),(1088,79168461332495),(1093,15503794326),(1094,53332421525578),(1099,1630365194696540234),(1101,1720343),(1106,119857236893723),(1108,13355951674954057474095),(1113,14942313113000029519938),(1121,1121530463809020113),(1125,15503868111),(1128,123705192759430),(1131,1058466873409659027),(1137,136905574195431),(1139,1013394038395584646),(1141,1720455),(1142,1058466322915647623),(1143,1085487920612253835),(1145,117570471193471488694116358),(1146,8892389113150192607367),(1148,1950088878576943126),(1152,1720391),(1158,11437526291494759424041),(1159,8670983144970466771151),(1160,6288294709540321106910483858055195),(1162,3514715),(1163,122406174417886809864421391),(1170,679959),(1172,16712081609),(1174,2039925),(1177,981863890114289680),(1178,1765467133854670854),(1188,1666456664482406450),(1191,16712081639),(1194,1053962166686457949),(1197,128653128974364),(1198,1085496717980950733),(1199,123155570753564),(1200,9150666051479267508358),(1205,113253590360079),(1209,1117012562408628251),(1212,119857304256528),(1213,113260234137615),(1217,8670987639219748421766),(1240,1035948325114331336),(1243,8412728727938398822607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17bc2ee81270be9 0x17aa012c5e50bce 0xa5a013c5e5051a 0x1932014c00d136e) (w 0x6f2023c7590912 0xa60148297055e 0x8601088e70161 0x4418280930052)) (q (w 0x24c01080108053 0x4404988d08043 0x1f400287588093 0xaf414d80fb012a) (w 0x1561e283c90576 0x142d980470c89 0x123413d87bb01f6 0x124057801700aa))) (q (q (w 0xaf415a82bb05fa 0x8441282970536 0xb4c04e83030052 0x860068011060a) (w 0x24c010800311a1 0x62434240118022 0x17b437a86af0df2 0x344283869b0dee)) (q (w 0x1f0c0e24021803a 0x11e156829e8053 0x18d431b81310a45 0x96c26180190c8a) (w 0xe00182368033 0x7fa024c2e108d9 0x341254055801a 0x1f6006823280db)))) (q (q (q (w 0x1eaa042c00d0e6d 0x341e8408f801a 0x25600680d48127 0x2182057c00d0175) (w 0x3425240b1801a 0x2ee00682a8816b 0x16ea06ac00d0ed1 0x3402140f1801a)) (q (w 0x1e00680068087 0x6d2088c00d0259 0x34235411f801a 0x49600686508247) (w 0xdd2094c00d0fb9 0x341ad412d801a 0x360068030827b 0xc1c25981e104d5))) (q (q (w 0xfec0ca80c30182 0x65a018c12b025e 0x2f41d840c1837e 0x30e07b80fd0c4a) (w 0x13f2097c3e502e1 0x4ba0aec8cb0022 0x1afa097c1ed03d6 0x18e433e812f02ba)) (q (w 0xc2c04e82c6825f 0x4c414183ba82bf 0x1b1c0f881eb0cfa 0x57a097c695025e) (w 0xaa0afc33f0536 0xae0cf816d023a 0x58e03180cd01d5 0x27e097809f0145))))) (q (q (q (q (w 0x183431f80a50511 0xb7414083368147 0xce404b80d882f7 0x17a407e860882fb) (w 0x61628185fe8303 0x1b20c4c88b00a9 0x5b400481a107b6 0x67c1f8802a80db)) (q (w 0xb0408e89608057 0x6740c481f50056 0x163c036816d0492 0x4761f181888057) (w 0xa3c08e841f0055 0x163c036810f009e 0xae0b6811d0aba 0x474128837102dd))) (q (q (w 0x46c0b3402b8056 0x80c1bc814b0276 0xac08781a10376 0x5b408e855d0b1e) (w 0x17c01e85588057 0x103c014404f825e 0x58c2ac82fa8053 0xae409a87bb0542)) (q (w 0x24d2036c12f04f6 0xa1c14584b70542 0x9ec02985470152 0x164028410f825e) (w 0x4bc25c4051825e 0x609780008237 0x12fa08ec12f0979 0x4bc287413b825e)))) (q (q (q (w 0x59e09785668297 0x13a20b7c12f0a65 0x4bc2594189825e 0x68609784b6833b) (w 0xfd20d2c12f0709 0x4bc20a41ad825e 0x6ee0978400836b 0x7620dec12f1165)) (q (w 0x4bc48b41bf825e 0x7ae097855883b3 0x23ca0f6c12f0e85 0x4bc1a641f1825e) (w 0x34e09780d283e7 0x66a0fac12f064d 0x4bc250419b825e 0x7f6097831e83f7))) (q (q (w 0x8120ffc12f04b1 0x4bc1cd4203825e 0x49e0978126840b 0x86a107c12f05f5) (w 0x4bc1a04211825e 0xc609780308427 0x1f2001c0090005 0x57410c407d84aa)) (q (w 0x15c03585ac825f 0x1a6c2c885e28437 0x942ed421d8d4a 0xd8435740258bee) (w 0x2192044c0890c4a 0x95427780b1011e 0xa443c28110844f 0x4603e82550022)))))) (q (q (q (q (q (w 0x86c04480470049 0x1f4035821d0042 0x141c13d8797044e 0x10c0ab85bd003a) (w 0x9540ef80170432 0x82c092805504ee 0xce419f815d0022 0x95419e82dd04aa)) (q (w 0x147c02d80e68023 0x18fa010c15f0bda 0x230c33a80210462 0x27409087f311de) (w 0xcfc185818d033e 0x4fc2b4890f01b6 0x47c14d803506de 0x10c20480e10432))) (q (q (w 0x2e400b82550012 0x4402280d70096 0x18fc2db86188013 0x1fc0b285f28043) (w 0x1eec010854b0bea 0x80414d809104f6 0x23bc14c81f7052a 0x11406b80b904aa)) (q (w 0x5c00483970022 0x17d41fd85e4804b 0x1eec075854b1102 0x244021c01704f6) (w 0x241cb80110172 0x12e1cb8090808f 0x2e407a406b8012 0x4400e84c901ae)))) (q (q (q (w 0x59203ec0170012 0x4c409d83cd0a6e 0x1ae435a865707de 0x3f4308407f87f6) (w 0x1f405380a500fe 0x1eec2bb80eb0026 0x1ac13d825b0512 0x2e4019827d008e)) (q (w 0x440048025002e 0x18dc1fd80908027 0x4c1cb86350c8e 0x4405c80170012) (w 0x1a4c0f483348013 0x4e00b88450c3a 0x44022885b0011 0x235c4c1400984aa))) (q (q (w 0x25c00481130012 0x9609f83368023 0x1822019c0f90ac5 0x42022c6df03a2) (w 0xcca008c8ed04a6 0xecc22340478546 0x19c064813a80d7 0x81404f80530512)) (q (w 0x1eec0b186530d3a 0x994068407d84f6 0x9ec2a3829d050e 0x2260d080aa80ff) (w 0x25e0b383130269 0x7ac036831302cd 0x27e13d87bb02c6 0x4341e4886d0c91))))) (q (q (q (q (w 0xe9425d40ab8696 0x54c0ac8447033a 0x35e27f8107032a 0x36e28f88f90039) (w 0x2052073c1a10a69 0x24cc01340f59136 0x3e645280de804f 0x4fc2fa805d0665)) (q (w 0xa8c20986e901fa 0x5744a786d90e32 0x16644ad410d8c8e 0x9a448a81fd05de) (w 0x104c13d82df044a 0x191c05987030a62 0xe5c04886e912aa 0x123422e8479021a))) (q (q (w 0xa2449282a68167 0x14bc0018626821b 0x23ac04e80ad06ce 0xe54169830b0223) (w 0x9ec3dd86b7032a 0x1a8c246845d0166 0xc29740b38c8e 0xe18588eb015a)) (q (w 0x12ec27c890d02c1 0xe40f281eb023a 0x29c1bb80df01ca 0x7e420c80bd0152) (w 0x19ac35b895b032a 0x1db432386a30e06 0x1c7400e84c90a2e 0xb4c1ca40398166)))) (q (q (q (w 0x4d4048895481cb 0x24407e84668227 0xe400b827b0f76 0xdac04f411f872e) (w 0x4860ab855f06d2 0x93c00180ad01b1 0x1ba409f82f9004a 0x1b643c4833f0242)) (q (w 0x1c0c335831702ba 0x2cc38e86470d46 0x157c35b811f0072 0x57436c400382ae) (w 0xe08f8003090e 0x10f414483bd0621 0x255409f80250172 0x4d414d833f0226))) (q (q (w 0x47c01c86470572 0x4fc08882f8815b 0x57436c81210dd2 0xc38c80ad062e) (w 0x1c0c335827b0f76 0x2cc38e86470d46 0xe35b811f0072 0x74415c85550695)) (q (w 0x1adc07f86468073 0x1ba435180030c22 0x65405281c8815b 0x145c35b80910c8e) (w 0x1c4409880ad003a 0x1844351815d072e 0x191a056c0170006 0x1a8c13d87bb016e))))))) (q (q (q (q (q (q (w 0x2b436c80030c22 0x3241444003802e 0xf401f8382815b 0x2ce0a5856e807f) (w 0x13ca001c0030ded 0x1b8205bc137023a 0x32c1c440c98e76 0x4dc27881a100c6)) (q (w 0x65440a81c9039e 0xae206cc01d0a2e 0x4140bf40ff8556 0x1d4c0684111820e) (w 0x47e0d981b88227 0x4861c8813b0ae1 0x1af43498687013d 0x9ec3cb836b0d62))) (q (q (w 0x274015409f8d5e 0x6640ec850c8057 0xa741a781c4824b 0x1db42a381ae826f) (w 0x8320a5c01d04f6 0x52a047c0b1011e 0xe8c2d5414b854a 0xc4c0ff415f8742)) (q (w 0x4de09b868702de 0x3b20b0c0b90049 0xcc1a841658152 0xce13d87bb01da) (w 0x3b61ab8359015d 0x33c0f886e30975 0xcfc0e981b682cf 0x2e422f84ad0372)))) (q (q (q (w 0x64411281f4831b 0x27417c4191838a 0x3543e380548333 0x17cc1e783e301ab) (w 0x11c37e419f813a 0xcfc01140478e42 0xd1408641a18f12 0x6be0cc8288821b)) (q (w 0x20e41f38421000d 0xdc40b683790092 0xfa40af400787be 0x57e33886aa8093) (w 0x88411483470075 0x59201dc4ed0312 0xb6c446406780ce 0x19c000854d0a62))) (q (q (w 0x8ec3dd808302c6 0x1aac34986b704f6 0x24a402a40018cae 0x59610c895d02f6) (w 0x9d20b6c23502e1 0x3a205dc4910176 0x9ec3dd80fb07d6 0x1a5c2d3869282f7)) (q (w 0x5ee13d87bb02f6 0x2de0a18105016d 0x20540e48063018e 0xfac01980530512) (w 0x96c2618195075e 0xce13d87bb00ce 0xfac14480fb0b11 0x1742b640338066))))) (q (q (q (q (w 0xcc1f586ab00a6 0x9ec3dd85a68067 0xce01986970d26 0x40c05c85630059) (w 0x5c09f80ed066e 0x3a2016c17b0066 0x1ae2019c73312f2 0xc115815f0052)) (q (w 0x1abc35683450053 0x169400b405d805a 0x1aac02e80070d72 0xb435786ad068a) (w 0x1c0158028800f 0xb435786ad068a 0x9c40388032800f 0x9a014c27b0f76))) (q (q (w 0x1b842fc814b01fa 0x245418582d30b3a 0xa32013c09d04f6 0xb4c36786d1068a) (w 0xac001830b004e 0x9ec48a8029013a 0x5a003c02d000e 0xa435580278656)) (q (w 0xce0a080168057 0x1a4165897907b1 0x1eec019814b002e 0x1854086403384f6) (w 0xb401986cf0da2 0x1ab404f86aa8067 0xb401580330cae 0x3f40c94007800e)))) (q (q (q (w 0x1a4c03e80790c0a 0xae34d86990d2e 0xc2c169892d0891 0x27412d85a30067) (w 0x1eec165801680bb 0x65402e406384f6 0xa6003802900bb 0x81403cc0fd0c0d)) (q (w 0x2b40a6813b0bca 0x1eec0b186570d62 0x23403d407d84f6 0xf9c185858f005e) (w 0x27405286071116 0x1ab4355806700fa 0x1eec01680290d5e 0x362014c00704f6))) (q (q (w 0x1854063865f002a 0xda400581c912e6 0x9ec3dd80530512 0x2e0ca825b0986) (w 0x33c031810d0da1 0x17e40a5864e805f 0x2c01786e10d9e 0xa4003802d075e)) (q (w 0x6741078096800f 0x19c0b1809f015a 0x1ab4355868706d6 0x1ac432b86bd0d5e) (w 0x157c3dd8029000e 0xac016815704f6 0x1e744084007805a 0x2e357809d032a)))))) (q (q (q (q (q (w 0xa2400f80c701b1 0x1eec2d180670016 0x1abc331827b04b6 0x2e01683af0dfa) (w 0x5ac0c58049024d 0xc1c407877f0256 0x14fc284810f048a 0x1fc0dd81f10196)) (q (w 0x5c034811100be 0x740a585070053 0x29c19083af032a 0xf24060402b8152) (w 0x57c01e843d02fe 0x117c0fd813b0536 0x1a1c32b86b1026e 0x141c00b896b00be))) (q (q (w 0x742af85af0a8e 0x2a4053815704f6 0x1c005802b0d7a 0x764230400b804e) (w 0xddc07583fb02a6 0x24342d1827b0f76 0xae0ca825b0986 0x5c01580f30b11)) (q (w 0xebc05380a50c12 0x196c35586d30dbe 0x3cc022402b8016 0xac144822d0b12) (w 0x2e00586ab032a 0x9c015c0070332 0x219c1ae80ae805f 0x2e42c4813f004a)))) (q (q (q (w 0x2c015802f0512 0x654019400b800e 0x65401440258d5e 0x742838321075e) (w 0x52c13d87bb00ce 0xa441486068053 0x29c05280250296 0x168c003802d013a)) (q (w 0x722012c00b04b6 0x65440a80c7016e 0x9601280268053 0x1aac0ca809d0065) (w 0x544bd8028804f 0xa240e480370b12 0x1aac0ca802700a6 0x96c26185a3004a))) (q (q (w 0xd42005c00b075e 0x664029801592f6 0x1e003800b002e 0x5c238841907ed) (w 0x1eec34b814b0bc6 0xb434d869304f6 0x4a003c15d000e 0x462005c61d017a)) (q (w 0x2114216401382ea 0x9633f86a30d4a 0x41409886ff0425 0xa60ca83fb1222) (w 0x96c261815b004a 0xc003801d0a0e 0x178c07b800a804b 0xc0ad86a50a32))))) (q (q (q (q (w 0x2e00e8507002e 0x7b2015c6ff024d 0x242016c1870306 0x1c1cb8017004a) (w 0x197c3718126804b 0xeda017c0cf0b0a 0xac01683a1073e 0x5e4084825b0aee)) (q (w 0x434375402b82b6 0x704030802b0df2 0xa241d680eb0152 0x2c13d87bb005e) (w 0x9400b8003000e 0x111c17982d88017 0x43437340258896 0x9143fa81708057))) (q (q (w 0x44403f81bb0a7e 0x27407180a9004e 0x96c2d1827b0a8e 0x9e065801d0a0e) (w 0xbe19588350391 0x6cc36f80e5008d 0x54c0a284ff039a 0x4c4168831d09b2)) (q (w 0x15c42a78025071e 0x38c08881bb004e 0x168c1f980cb018e 0x2a4190801d0a0e) (w 0x2c10c813d005e 0x5c12d84c3032a 0x152c0c04027800e 0xbc052802700be)))) (q (q (q (w 0x1eec00b800b027a 0x86412d84c304f6 0x17e2013c195000e 0x7bc0e485eb01fa) (w 0x33c39f85850ffa 0x1c12d84c3002e 0x243425d4033832a 0x1e32022c6d30dbe)) (q (w 0x1c84377826d0486 0x11c48680d6808f 0x136429e81b100ba 0x54c0bb81730236) (w 0x29c0548061020e 0xa2407580df06ee 0x654013803300be 0x55c00b800b07e6))) (q (q (w 0x130c13d89150f76 0x1dba013c25b0b46 0x1b6c016c1d7005a 0x4a401786d70da6) (w 0x14c195805700ca 0x130c05c80cb0332 0x6bc00e850704b6 0xedc43a89728067)) (q (w 0x70c0b38391039a 0x75c0a981870ae2 0x2a4168831d0376 0x96c2bb84c301c6) (w 0x197c00387fd0e7e 0x1940164047819e 0x1b8c02380530392 0x32c39f85850ffa)))))))) (q (q (q (q (q (q (q (w 0x141c12d84c3019e 0x1b3a016c007003a 0x42c0904047821a 0x11e02f80468093) (w 0x18e18781310821 0x1840248047033e 0x27405380a900ae 0xb42a5828901d6)) (q (w 0x2c1f980270066 0x15dc13d87bb002e 0x17b2013c00704b6 0x1be40f7802d8186) (w 0x9c00380170dea 0x11c427d8788804f 0x2e4007813d0d2e 0xdcc2464033802e))) (q (q (w 0x3fa023c4410616 0x20c09d4067862e 0x1aa4033816f0a72 0xcb406a82ed008e) (w 0x1841e7813d0d32 0x178c04e805700ca 0x152c14480eb0d2e 0x1eec2a3803300be)) (q (w 0x8640ab827b0abe 0x1a74003801707e6 0x3a019c6a50ca6 0x43434d4047806a) (w 0x11c01ac0350d32 0x9c005869b0066 0x130c0ad80288017 0x1c00e850704b6)))) (q (q (q (w 0x66416886e6804f 0x244240402981c6 0x56c1cb80cf0052 0x9c003827b0f76) (w 0x15143f44033802e 0xc3c18483e30402 0x7042f985e9013a 0xeb402f854b0512)) (q (w 0x15dc13d87bb0066 0x5c013800704b6 0x7c04886148067 0x33c014827b0f76) (w 0x7e003815b004e 0xafc2ba840d0509 0x56c0678029003e 0xee200fc027000e))) (q (q (w 0x51c08686e70fea 0x244284816b0316 0x27403081eb02f2 0xa2407581090382) (w 0x1c400f83ad077e 0x1eec2bb80270066 0xe5c215827b04b6 0x7e00b815b000e)) (q (w 0x1f4c23882171101 0x222019c017101e 0x90419581ff0422 0x32c06381bb0a7e) (w 0x157c329869d019e 0x1a84062826702ae 0x1a5a033c00702b6 0x19c02f80430aea))))) (q (q (q (q (w 0x15dc28380330266 0x96c00e8383081a 0x5c0ad867f018a 0xce003801f0d42) (w 0x19e019801f008d 0x2040d5812501d5 0xeb41df82890f76 0x194c019806704f6)) (q (w 0x2c0018017003e 0xbbc1788134803f 0x4540d9839505b2 0xc7426c8153028a) (w 0xe7c1c7813105a2 0x4742b8854f004a 0x2a407181110376 0x31c06580cf032a))) (q (q (w 0x141c12d85a30986 0x4f43fe4025803a 0x9400b802f0392 0xfcc067825b0986) (w 0x960ca8219002e 0x8041dc84c50775 0x11409e830f0056 0x7ac0bb84d90362)) (q (w 0x41c0ac815301d6 0x37c3dd84c30aee 0x86413d825b06ee 0x27400b805f032a) (w 0x9402e80a9014e 0x941448007003e 0xf72012c007003e 0x70c0a48115039a)))) (q (q (q (w 0x15f412d84c30aee 0x47402481d702a6 0x1b9c371802903d6 0x32c0cc87fd0cbe) (w 0xa605480a7019e 0x96c2bb80630055 0x184024809d05f2 0x1c13d87bb01d6)) (q (w 0xfcc05380a9002e 0x10ac00380290057 0xeda014c01707e6 0x18543fe85eb042e) (w 0x4a400a402f8e7e 0x124017805300ae 0x14c2bb806500b6 0xcac1f9800704b6))) (q (q (w 0x33c06580c70172 0x7c0128029002e 0x9401482890016 0x100a00ac01f0016) (w 0x6ec206801b02da 0x1aa200dc137031a 0x1a5c195801b02ca 0x1a7405c800f027a)) (q (w 0x55c2de855f0ca6 0x168c13d85470432 0xa52007c01704b6 0x4f415f869909a6) (w 0x3ac34b85e300ae 0x2454007805f0a96 0x5c10c827b0f76 0x2c00a8047001f)))))) (q (q (q (q (q (w 0xd200dc01f000e 0x1c0058015001e 0x5a005c01b003e 0x3e34d8003004e) (w 0x101425d840d023d 0x7540a984d9028a 0x16f4261831d02a2 0x96c31881eb037e)) (q (w 0x4f406d851f02ae 0x1bc406580c9002e 0x1c10c86f50cc6 0x2c007869b032a) (w 0x28c0f4895e801f 0x1a6c0ca800f05d2 0x20cc00b400f8016 0x66405e862500a6))) (q (q (w 0x3e005800f0192 0x5c3dd854b0059 0x2e007800b04f6 0x2a405380e7040d) (w 0xf2424886bc801f 0x15dc35b83ef0796 0x1ad4349813104b6 0x29403c4015800e)) (q (w 0x1c35a81ef0bca 0x2c35c80170d26 0x7e0d4819a8037 0x7240e3806500c2) (w 0x6c012c28900a6 0x1ad400b8131002a 0x1c12d84c30d26 0x25200ac00b0d72)))) (q (q (q (w 0xf2413983b90402 0x101c21e843b00aa 0x435640278126 0x9a000c3970122) (w 0x274000809107c6 0x96c2bb83970d5e 0x1c35a86930262 0x4c4012800b002a)) (q (w 0x96c26186930d6a 0x71a000c0070016 0x400b401f803e 0x3c06680428003) (w 0x1a4c32b827d10da 0x80c1be808a804b 0x94355896b00da 0x1adc35786570d62))) (q (q (w 0xf2400a827b0a8e 0x1a4c09881dd0446 0x96c2bb83ef0d6a 0x9600580070002) (w 0x21b4007803f0085 0x19dc35b865704fa 0x4c40ee82230792 0x15dc1f786b50d26)) (q (w 0xf0a007c00704b6 0x4ec284818b03e6 0x554027814701a6 0x17c168831d007e) (w 0x9400786ab12d6 0x4c41f781dd0446 0x1abc35a86570d62 0x10ac12d85770d6e))))) (q (q (q (q (w 0x1c0008677002a 0x2c34980a70152 0x21b42f2400f802e 0xfbc4b5805b0792) (w 0x3c0298017000e 0x2c12d85770002 0x7c0e44001802a 0x5c01b813100ca)) (q (w 0x5a40da8688801f 0xb4418e86ad007a 0x5c01580e30332 0x1c35a86570152) (w 0xfcc00586af0d26 0x130c00740158002 0x1ad412d828900a6 0x540058693000e))) (q (q (w 0x5a408e8688801f 0x38c168831d007a 0x6200ac0a70152 0x4a4074801701ee) (w 0x9ec3dd800f0002 0xa2402980570172 0x5a00cc0070036 0x6c029801912d6)) (q (w 0x1843e540198016 0x1ab4075832d0f1a 0x9f400b813d002a 0xfcc35786b50cae) (w 0x1eec00782190002 0x2a4003827b122a 0x3e0058693014e 0x1aac00b801500bd)))) (q (q (q (w 0x1c35a8657001e 0x41f9800b0d26 0xf2432e82968003 0x16c2f2886d057e) (w 0x15c00b813112d6 0x96c2bb800100a6 0x2c34980070d6a 0x1e1f580018032)) (q (w 0x3ec000400b8d26 0x384081806e801f 0x5615d800911ea 0x8c078800d0879) (w 0x40818004801b 0x220420c4005801e 0x1400580070c3a 0x1eec00b810301f6))) (q (q (w 0x102a000c00104f6 0x18dc1bb8151025e 0xe34232400584a6 0xb42003c6450692) (w 0x2e0ad868500e6 0x18f42ed878b0c91 0x6540038306801f 0x9bc2c3825b0b46)) (q (w 0x1e0c0f38114800f 0x103c1eb847b037a 0x85424386870f12 0x18dc31d86490c9a) (w 0x9ec3cb86410c5e 0x660ab85bd0b26 0x68200dc0010c7d 0x78c175827b0f2e))))))) (q (q (q (q (q (q (w 0x431d863f0c92 0xe2c480881c803f 0x96c2bb8091027e 0x431983e10c8a) (w 0xe4417b80b28047 0xf2420683b7034e 0xa6c112843d0876 0xdac175877b0af2)) (q (w 0x96c3cb85bd0aee 0x8c31e827b02ae 0xf843228131003e 0x18fc320863307e6) (w 0x12011c0010c76 0x94c00083390172 0x14097866c800b 0xb5429c402584a6))) (q (q (w 0xddc19682ab0082 0x214418d830d01ba 0x9ec48a86410c32 0x9c07b800e804f) (w 0xfcc13e827b0f2e 0x18f4324863f0c6e 0xd82012c0250002 0x1d64319402786a6)) (q (w 0x9c30c80f705fe 0x55c2c985bd01de 0x9400086370c7e 0xa62078026804b) (w 0x158402c831d0411 0x14d40d280170eb2 0x17fc01d85db0632 0xc04209834f01ee)))) (q (q (q (w 0x133c32083f30042 0x164c13d87970a8e 0x78c06882f502ae 0x18ec31f8649090e) (w 0x62015c0250002 0xac001821510ea 0x431f81570b26 0x7440554019804a)) (q (w 0x4e42ff8645076a 0xc0405f83e10c9a 0x6432485c30f2e 0x24b40e540258002) (w 0x55c2de835303d2 0xcfc129836e8057 0x186407b8113001e 0x431b801f0056))) (q (q (w 0x9413d87970032 0x244007401f8036 0x1924014861901ee 0x18ca007c0010c6e) (w 0x161c007838b1152 0x55c13787970b7a 0x4324863704f6 0x6c00f80030032)) (q (w 0x841b18026801f 0x16f407b80198c32 0x4e4026401f82ae 0x2ea012c5ff0c9a) (w 0x642014c95d027a 0xc54014877b125a 0x1e5c32083f30856 0x40ab85bd04f6))))) (q (q (q (q (w 0xcfc002863a8057 0x14c409a821f0c7a 0x17fc012802b0002 0x3c31b801f0bb6) (w 0x3e2002c2190002 0xff40f4864d0052 0x86400280f30c32 0x16000800f0c6e)) (q (w 0xcfc14d80110c75 0xcc40c28343043e 0x4613d87970272 0x8c15880990245) (w 0x18dc00f85db0022 0x160028001001e 0x16f400280f30031 0x4007863702ae))) (q (q (w 0x3c4a78024800b 0x46000800507c2 0x9c14d84e50c99 0x3cc30c802107fa) (w 0x16f400283e10022 0x431b800f02ae 0x1e0038632800b 0x12c175800b0c65)) (q (w 0x1c00e85070bb6 0x1432280030c6e 0x1034013400b8002 0x2c07b85750c32) (w 0x431b81570b7a 0xa94010400b801e 0x4607e80f30bb6 0x66000809105d5)))) (q (q (q (w 0x18641a9809104b9 0x6415285db01ee 0x18ec13d8915000e 0xe5c00180010c6e) (w 0xe2001c0050016 0x2e07e85ff0272 0x176a00cc15d0005 0x19340058139043e)) (q (w 0x6431d80110346 0x3c00280030002 0x136403581968007 0x6a002c19508be) (w 0x240be40038006 0x158c18e400b84a6 0x1862007c6330eb2 0x4631e80fb04fe))) (q (q (w 0x19143f0880b08ed 0x3e413f40198c6e 0x23b4037401b8c7a 0x2c0438387022e) (w 0x40c07d80010012 0x18640f4801a8013 0x6c004800e8037 0x18dc32280fb0206)) (q (w 0x2e40c740098002 0x65406f88970896 0x161c12d85a30fc2 0xcfc048864704de) (w 0x1d40f483610c7a 0x191c07780fb0c32 0x431b86490c8a 0x132413d8915072e)))))) (q (q (q (q (q (w 0x240ab85bd003a 0x42007c0030013 0x18f407d861900ee 0x18dc0078003002a) (w 0x18f2008c0010c9a 0x744002800d04fe 0x40407d85ff0c32 0x96c28b85af0b46)) (q (w 0x1934008801d02ae 0xc00086370c8a 0x24431e4005801e 0xe5c07d861900ea) (w 0x191c13d89150c6e 0x55c2de801d0992 0x412d85a30032 0x6a002c003000a))) (q (q (w 0x407d8637002a 0x26c405a8084801b 0x3ec006801b1252 0x191a006c0010c6e) (w 0x2440008637000e 0x16f430c80750c7a 0x55c07d89150992 0x18dc323827b003a)) (q (w 0x1e00683970002 0x16001800f000a 0xd540c681ad032d 0x16bc2de85a30136) (w 0x96c13783ed059a 0x1924317880b02ae 0x186431b83e1032a 0x4042ff81d101f6)))) (q (q (q (w 0x142006c0010c9a 0x145c0f080a1121a 0x1f8c3ac8563099e 0x9ec00e80f9045a) (w 0x340ae863b0c66 0xf042ff861903a2 0x65408080fb0206 0x14001837b07c2)) (q (w 0x192431b862f0c82 0x1e02006c0010c9a 0x57400b87590ac6 0x4081801d0a0e) (w 0x14001800d001f 0xc0008634801b 0x23c07d800a8007 0xa005c00304a6))) (q (q (w 0x2132005c00b001e 0xc005814f0162 0x3ec00d400b800a 0x2c00180010c6e) (w 0x245426480748017 0x9ec00e86190b7a 0x191c31e80fb02ae 0x17fc0e880f4801f)) (q (w 0x65440882d30202 0x145c2d1800507c2 0xc326801d04b6 0x22008c0010c6e) (w 0x21d40ed4009800e 0x186416680170bb2 0x192407d81030fc6 0x55c2c9800b0c76))))) (q (q (q (w 0x4400483e1032a 0x5600086370006 0x238c22e89491079 0xf840ca83e7002a) (w 0x4412d85a30012 0x2600180010c6e 0xa008c0010c6d 0xc400b40158202)) (q (w 0x1fda00cc51709b2 0x186400c801702c2 0x19342ff81d101f6 0x132431786410c8e) (w 0x40a780b1003a 0x140048003001a 0x4400780150022 0x1600180090002))) (q (w 0x2c000800909cd 0x2e0018103002e 0xf7c1c983810259 0x2c00384950026) (w 0x18d400280030012 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h32 h55 h59 h61 h62 h80 h95 h96 h97 h107 h108 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u94 := (R u96 (R u95 (R u80 Z1635 80) 95) 96)
  have u92 := (R u96 (R u95 (R u80 Z1638 80) 95) 96)
  have u88 := (R u96 (R u95 (R u80 Z1640 80) 95) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1746,Z2732,Z3921⟩,⟨(R u1 Z420 1),Z1962,(R Z3092 u59 59),(R Z4024 u87 87)⟩,⟨(R u96 (R u80 Z822 80) 96),(R u98 Z2163 98),Z3539,Z4142⟩,⟨Z1185,(R Z2458 u16 16),Z3799,Z1185⟩⟩,⟨⟨(R u65 Z125 65),(R u34 Z1801 34),Z2783,Z3949⟩,⟨Z515,Z2016,(R u62 (R Z3202 u61 61) 62),(R Z4044 u91 91)⟩,⟨(R u82 Z910 82),Z2276,Z3595,Z4163⟩,⟨(R (R Z1283 u91 91) u93 93),(R u34 (R u18 Z2557 18) 34),Z3835,(R (R Z1283 u91 91) u93 93)⟩⟩,⟨⟨(R u1 Z213 1),Z1874,Z2920,(R Z3973 u79 79)⟩,⟨Z624,Z2051,Z3328,Z4083⟩,⟨(R u18 Z971 18),Z2330,Z3680,(R u18 Z971 18)⟩,⟨Z1355,(R (R Z2642 u119 119) u123 123),Z3875,Z1355⟩⟩,⟨⟨Z314,Z1905,Z2969,Z3998⟩,⟨(R Z722 u94 94),(R u107 Z2094 107),Z3464,Z4124⟩,⟨Z1046,Z2368,Z3759,Z1046⟩,⟨Z1506,Z2679,(R Z3900 u87 87),Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1770 u43 43),(R (R Z2750 u119 119) u125 125),Z3928⟩,⟨(R u1 Z426 1),(R Z1983 u55 55),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4028 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3545,Z4146⟩,⟨Z1192,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3805,Z1192⟩⟩,⟨⟨(R u65 Z129 65),(R u34 Z1813 34),(R Z2805 u126 126),Z3957⟩,⟨Z529,Z2025,(R u63 (R u62 Z3266 62) 63),(R Z4048 u91 91)⟩,⟨Z917,(R Z2300 u61 61),Z3632,Z917⟩,⟨(R u18 Z1290 18),(R u98 (R u82 Z2583 82) 98),Z3847,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1881,(R (R Z2935 u59 59) u61 61),(R Z3977 u79 79)⟩,⟨Z631,Z2055,Z3339,Z4093⟩,⟨(R u18 Z985 18),(R u62 Z2339 62),Z3688,(R u18 Z985 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2647,Z3880,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z320,(R u34 Z1917 34),(R u62 Z2978 62),Z4006⟩,⟨(R (R Z747 u16 16) u31 31),(R u107 Z2106 107),Z3491,Z4128⟩,⟨(R u18 Z1077 18),(R Z2379 u126 126),Z3763,(R u18 Z1077 18)⟩,⟨(R u62 Z1510 62),Z2690,Z3906,(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨Z88,(R u107 Z1780 107),Z2756,Z3935⟩,⟨(R u65 Z446 65),(R (R Z2005 u111 111) u119 119),(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128),(R Z4032 u87 87)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3575,Z4153⟩,⟨Z1242,Z2512,Z3823,Z1242⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1841 98),(R Z2883 u55 55),(R Z3962 u79 79)⟩,⟨(R (R Z559 u79 79) u91 91),Z2040,(R u63 Z3272 63),(R Z4057 u93 93)⟩,⟨Z935,Z2320,Z3639,Z935⟩,⟨(R u18 Z1299 18),Z2597,Z3860,(R u18 Z1299 18)⟩⟩,⟨⟨Z249,Z1888,Z2948,(R Z3982 u87 87)⟩,⟨Z637,Z2063,Z3399,Z4105⟩,⟨Z1023,Z2344,Z3726,Z1023⟩,⟨Z1404,Z2655,Z3884,Z1404⟩⟩,⟨⟨Z353,(R u98 Z1936 98),Z3001,Z4011⟩,⟨(R u80 Z814 80),(R u34 Z2122 34),Z3500,Z4133⟩,⟨(R u82 Z1121 82),(R u63 Z2390 63),Z3774,(R u82 Z1121 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2699,Z3911,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u107 Z1792 107),(R u62 Z2767 62),(R Z3940 u79 79)⟩,⟨(R u65 Z452 65),(R (R Z2010 u111 111) u119 119),(R u62 (R Z3198 u61 61) 62),(R Z4040 u91 91)⟩,⟨(R u82 Z903 82),Z2241,Z3589,Z4158⟩,⟨Z1259,(R Z2538 u97 97),Z3829,Z1259⟩⟩,⟨⟨(R u1 Z206 1),Z1855,(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3967 u79 79)⟩,⟨Z618,Z2044,Z3321,(R Z4061 u93 93)⟩,⟨Z953,(R (R Z2326 u111 111) u125 125),Z3661,Z953⟩,⟨(R u82 Z1322 82),(R (R Z2619 u55 55) u59 59),Z3866,(R u82 Z1322 82)⟩⟩,⟨⟨Z307,Z1898,(R Z2962 u123 123),(R Z3986 u93 93)⟩,⟨(R (R Z665 u79 79) u93 93),(R Z2086 u43 43),Z3458,Z4109⟩,⟨Z1037,Z2357,Z3739,Z1037⟩,⟨(R (R Z1469 u31 31) u61 61),Z2670,Z3896,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R Z402 u88 88),(R u98 Z1943 98),Z3071,(R (R Z4017 u87 87) u91 91)⟩,⟨(R u80 Z818 80),(R u34 Z2137 34),Z3524,Z4137⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2402 63),Z3789,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3915,(R u98 Z1737 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1752,(R (R Z2747 u119 119) u125 125),(R Z3922 u87 87)⟩,⟨(R u1 Z421 1),Z1971,(R Z3093 u59 59),(R Z4025 u87 87)⟩,⟨(R u96 (R u80 Z823 80) 96),(R Z2166 u108 108),Z3540,Z4143⟩,⟨Z1186,(R Z2459 u16 16),Z3800,Z1186⟩⟩,⟨⟨(R u65 Z126 65),(R u34 Z1802 34),Z2789,Z3951⟩,⟨Z517,Z2019,(R u63 Z3235 63),(R Z4045 u91 91)⟩,⟨(R u82 Z912 82),Z2294,Z3596,Z4165⟩,⟨(R Z1286 u93 93),(R u34 (R u18 Z2560 18) 34),Z3837,(R Z1286 u93 93)⟩⟩,⟨⟨(R u65 Z227 65),Z1875,Z2922,(R Z3974 u79 79)⟩,⟨Z626,Z2052,Z3333,Z4085⟩,⟨(R u18 Z972 18),Z2331,Z3682,(R u18 Z972 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2643 u119 119),Z3876,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z315,(R u34 Z1906 34),(R u62 Z2971 62),Z3999⟩,⟨Z735,Z2096,Z3465,Z4125⟩,⟨Z1048,Z2370,Z3760,Z1048⟩,⟨(R u62 Z1507 62),Z2680,(R Z3901 u91 91),(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z1777 107),(R (R Z2752 u119 119) u125 125),Z3930⟩,⟨(R u65 Z440 65),(R Z1984 u55 55),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4029 u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3553,Z4148⟩,⟨(R Z1208 u32 32),Z2488,Z3806,(R Z1208 u32 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1826 98),Z2859,Z3958⟩,⟨(R Z536 u43 43),Z2028,(R u63 (R u62 Z3267 62) 63),(R Z4053 u93 93)⟩,⟨Z922,(R Z2302 u61 61),Z3633,Z922⟩,⟨(R u18 Z1293 18),(R u98 (R u82 Z2586 82) 98),Z3848,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1882,(R (R Z2938 u59 59) u61 61),(R Z3978 u79 79)⟩,⟨Z632,Z2056,Z3341,Z4097⟩,⟨Z995,(R u62 Z2341 62),Z3697,Z995⟩,⟨Z1397,Z2652,Z3881,Z1397⟩⟩,⟨⟨Z330,(R u34 Z1918 34),Z2989,Z4007⟩,⟨(R (R Z748 u16 16) u31 31),(R Z2115 u97 97),Z3493,Z4129⟩,⟨(R u18 Z1087 18),(R Z2380 u126 126),Z3764,(R u18 Z1087 18)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2691,Z3908,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u107 Z1789 107),Z2757,Z3936⟩,⟨(R u65 Z447 65),(R Z2006 u111 111),(R u62 Z3190 62),(R (R Z4034 u91 91) u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2235,Z3577,Z4154⟩,⟨Z1247,Z2513,Z3826,Z1247⟩⟩,⟨⟨Z194,(R Z1850 u108 108),(R Z2884 u55 55),(R (R Z3963 u79 79) u87 87)⟩,⟨Z565,Z2041,Z3317,(R Z4058 u93 93)⟩,⟨Z936,(R (R Z2323 u111 111) u125 125),Z3641,Z936⟩,⟨(R u18 Z1303 18),Z2598,Z3861,(R u18 Z1303 18)⟩⟩,⟨⟨Z261,Z1892,(R (R Z2959 u123 123) u125 125),(R Z3983 u91 91)⟩,⟨Z643,Z2064,Z3424,Z4106⟩,⟨Z1025,(R u62 Z2345 62),Z3733,Z1025⟩,⟨Z1453,Z2656,Z3885,Z1453⟩⟩,⟨⟨Z363,(R u98 Z1937 98),Z3007,Z4012⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z2125 34),Z3505,Z4134⟩,⟨Z1132,(R u63 Z2392 63),Z3784,Z1132⟩,⟨(R u34 (R Z1729 u2 2) 34),Z2700,Z3912,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1795 u97 97),(R u62 Z2768 62),(R Z3943 u87 87)⟩,⟨Z471,Z2011,(R u62 (R Z3199 u61 61) 62),(R Z4041 u91 91)⟩,⟨(R u82 Z906 82),Z2242,Z3591,Z4159⟩,⟨Z1260,(R Z2539 u97 97),Z3830,Z1260⟩⟩,⟨⟨(R u1 Z207 1),Z1866,(R (R (R Z2909 u88 88) u119 119) u128 128),(R Z3969 u79 79)⟩,⟨Z619,Z2045,Z3323,(R Z4062 u93 93)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z2327 u125 125),Z3663,(R (R Z964 u87 87) u91 91)⟩,⟨(R u82 Z1323 82),(R (R Z2620 u55 55) u59 59),Z3868,(R u82 Z1323 82)⟩⟩,⟨⟨Z308,(R Z1900 u97 97),(R (R Z2964 u123 123) u125 125),Z3993⟩,⟨Z679,(R Z2088 u43 43),Z3460,Z4110⟩,⟨Z1038,Z2359,Z3741,Z1038⟩,⟨(R (R Z1470 u31 31) u61 61),Z2671,(R Z3897 u79 79),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z406,(R u98 Z1948 98),Z3085,(R (R Z4018 u87 87) u93 93)⟩,⟨(R u96 (R u80 Z819 80) 96),(R u98 Z2148 98),Z3525,Z4138⟩,⟨(R (R Z1153 u31 31) u55 55),Z2435,Z3792,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3916,(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1765,(R (R Z2748 u119 119) u125 125),(R Z3923 u91 91)⟩,⟨(R u1 Z423 1),(R Z1979 u55 55),(R Z3094 u59 59),(R Z4026 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z2211 107),Z3542,Z4144⟩,⟨Z1188,(R Z2460 u16 16),Z3801,Z1188⟩⟩,⟨⟨(R u65 Z127 65),(R u34 Z1810 34),Z2795,Z3952⟩,⟨Z518,Z2020,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4046 u91 91)⟩,⟨(R u82 Z914 82),(R Z2297 u61 61),Z3613,(R u82 Z914 82)⟩,⟨(R (R Z1287 u91 91) u93 93),(R u34 (R u18 Z2561 18) 34),Z3840,(R (R Z1287 u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z231 65),Z1877,(R (R Z2933 u59 59) u61 61),(R Z3975 u79 79)⟩,⟨Z628,Z2053,Z3335,Z4088⟩,⟨(R u18 Z981 18),(R u62 Z2332 62),Z3684,(R u18 Z981 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3878,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z317,(R u34 Z1910 34),(R u62 Z2972 62),Z4000⟩,⟨(R (R Z745 u16 16) u31 31),(R u107 Z2102 107),Z3467,Z4126⟩,⟨Z1059,(R Z2376 u126 126),Z3761,Z1059⟩,⟨Z1508,Z2681,(R Z3902 u93 93),Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1778,Z2753,Z3931⟩,⟨(R u65 Z441 65),Z1985,(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128),(R Z4030 u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3560,Z4149⟩,⟨Z1235,Z2499,Z3809,Z1235⟩⟩,⟨⟨Z146,(R u98 Z1828 98),(R Z2880 u55 55),Z3959⟩,⟨(R u107 Z542 107),Z2031,(R u63 Z3269 63),(R Z4055 u93 93)⟩,⟨Z924,Z2307,Z3635,Z924⟩,⟨(R u18 Z1296 18),(R u98 (R u82 Z2587 82) 98),Z3854,(R u18 Z1296 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1886,Z2946,(R Z3979 u79 79)⟩,⟨Z633,Z2057,Z3343,Z4099⟩,⟨(R u82 Z1000 82),Z2342,Z3703,(R u82 Z1000 82)⟩,⟨Z1398,Z2653,Z3882,Z1398⟩⟩,⟨⟨Z333,(R u34 Z1922 34),Z2994,Z4008⟩,⟨(R (R Z749 u16 16) u31 31),Z2117,Z3495,Z4130⟩,⟨(R u18 Z1094 18),(R Z2381 u126 126),Z3765,(R u18 Z1094 18)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2696,Z3909,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u107 Z1790 107),(R u62 Z2761 62),Z3937⟩,⟨(R u65 Z449 65),(R (R Z2008 u111 111) u119 119),(R u62 Z3194 62),(R Z4036 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2236,Z3578,Z4155⟩,⟨Z1248,Z2525,Z3827,Z1248⟩⟩,⟨⟨(R u1 Z195 1),Z1852,Z2897,(R (R Z3964 u79 79) u91 91)⟩,⟨Z574,Z2042,Z3318,(R Z4059 u93 93)⟩,⟨Z937,(R Z2324 u111 111),Z3644,Z937⟩,⟨(R u18 Z1306 18),(R (R Z2615 u55 55) u59 59),Z3862,(R u18 Z1306 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1893,(R (R Z2960 u123 123) u125 125),(R Z3984 u91 91)⟩,⟨Z651,Z2070,Z3445,Z4107⟩,⟨Z1027,(R u62 Z2348 62),Z3735,Z1027⟩,⟨Z1455,Z2664,Z3886,Z1455⟩⟩,⟨⟨(R Z377 u16 16),(R u98 Z1938 98),(R Z3016 u126 126),Z4013⟩,⟨(R u80 Z816 80),(R u34 Z2128 34),Z3508,Z4135⟩,⟨Z1135,(R u63 Z2396 63),Z3786,Z1135⟩,⟨(R u98 Z1735 98),Z2706,Z3913,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨Z113,Z1799,Z2776,(R Z3944 u91 91)⟩,⟨Z512,Z2013,(R u62 (R Z3200 u61 61) 62),(R Z4042 u91 91)⟩,⟨(R u82 Z907 82),Z2243,Z3593,Z4160⟩,⟨Z1271,Z2541,Z3832,Z1271⟩⟩,⟨⟨(R u1 Z211 1),Z1867,(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3971 u79 79)⟩,⟨Z621,Z2046,Z3325,(R Z4063 u93 93)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z2328 u111 111) u125 125),Z3665,(R (R Z969 u87 87) u91 91)⟩,⟨Z1343,Z2623,Z3873,Z1343⟩⟩,⟨⟨Z309,(R Z1901 u97 97),Z2965,Z3994⟩,⟨(R Z694 u16 16),(R u107 Z2091 107),Z3462,Z4111⟩,⟨Z1043,Z2362,Z3756,Z1043⟩,⟨(R (R Z1471 u31 31) u61 61),Z2673,Z3898,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z408 1),Z1958,Z3086,(R Z4020 u87 87)⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z2151 98),Z3536,Z4139⟩,⟨(R (R Z1154 u31 31) u55 55),Z2446,Z3793,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3918,(R u98 Z1740 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1768 u43 43),(R Z2749 u119 119),(R Z3924 u93 93)⟩,⟨(R u1 Z424 1),(R Z1982 u55 55),(R Z3096 u59 59),(R Z4027 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3543,Z4145⟩,⟨Z1189,(R u80 Z2476 80),Z3803,Z1189⟩⟩,⟨⟨(R u65 Z128 65),(R u34 Z1811 34),(R Z2804 u126 126),Z3956⟩,⟨Z524,Z2021,(R u63 (R u62 Z3265 62) 63),(R Z4047 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2299 u61 61),Z3620,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1288,(R u98 (R u82 Z2577 82) 98),Z3841,Z1288⟩⟩,⟨⟨(R u65 Z232 65),Z1880,(R (R Z2934 u59 59) u61 61),(R Z3976 u79 79)⟩,⟨Z630,Z2054,Z3337,Z4091⟩,⟨(R u18 Z983 18),Z2333,Z3686,(R u18 Z983 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z3879,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z318,(R u34 Z1911 34),(R u62 Z2977 62),Z4002⟩,⟨(R Z746 u16 16),(R u107 Z2103 107),Z3488,Z4127⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z2378 u126 126),Z3762,(R (R Z1070 u87 87) u93 93)⟩,⟨(R u62 Z1509 62),Z2682,Z3904,(R u62 Z1509 62)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1779,(R u62 Z2755 62),Z3933⟩,⟨(R u65 Z443 65),Z1997,(R (R (R Z3121 u92 92) u108 108) u123 123),(R Z4031 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3564,Z4150⟩,⟨Z1236,Z2511,Z3816,Z1236⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1837 98),(R Z2881 u55 55),(R Z3961 u79 79)⟩,⟨(R u107 Z547 107),Z2039,(R u63 Z3270 63),(R Z4056 u93 93)⟩,⟨Z934,Z2311,Z3637,Z934⟩,⟨(R u18 Z1297 18),Z2594,Z3858,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1887,Z2947,(R Z3981 u87 87)⟩,⟨Z634,Z2060,Z3397,Z4104⟩,⟨(R u82 Z1012 82),(R u62 Z2343 62),Z3706,(R u82 Z1012 82)⟩,⟨Z1403,Z2654,Z3883,Z1403⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u98 Z1932 98),Z2995,Z4009⟩,⟨(R Z750 u31 31),(R u34 Z2119 34),Z3496,Z4131⟩,⟨(R u82 Z1109 82),(R u63 Z2385 63),Z3773,(R u82 Z1109 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2697,Z3910,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1791,(R u62 Z2762 62),Z3938⟩,⟨(R u65 Z450 65),(R (R Z2009 u111 111) u119 119),(R u62 Z3195 62),(R Z4038 u91 91)⟩,⟨(R u82 Z902 82),Z2240,Z3579,Z4156⟩,⟨Z1251,(R Z2537 u97 97),Z3828,Z1251⟩⟩,⟨⟨(R u1 Z205 1),Z1854,(R (R Z2906 u119 119) u128 128),(R (R Z3965 u79 79) u93 93)⟩,⟨(R (R Z615 u92 92) u108 108),Z2043,Z3319,(R Z4060 u93 93)⟩,⟨Z940,(R (R Z2325 u111 111) u125 125),Z3651,Z940⟩,⟨Z1311,(R (R Z2616 u55 55) u59 59),Z3864,Z1311⟩⟩,⟨⟨Z300,Z1894,(R (R Z2961 u123 123) u125 125),(R Z3985 u93 93)⟩,⟨Z653,Z2083,Z3456,Z4108⟩,⟨Z1032,Z2356,Z3738,Z1032⟩,⟨Z1464,Z2665,Z3895,Z1464⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z1942 98),(R Z3017 u126 126),Z4014⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z2131 34),Z3521,Z4136⟩,⟨Z1141,(R u63 Z2398 63),Z3787,Z1141⟩,⟨(R u98 Z1736 98),Z2710,Z3914,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u34 Z1800 34),Z2782,(R Z3945 u93 93)⟩,⟨Z513,Z2014,(R u62 (R Z3201 u61 61) 62),(R Z4043 u91 91)⟩,⟨(R u82 Z909 82),(R Z2247 u43 43),Z3594,Z4162⟩,⟨(R (R Z1282 u91 91) u93 93),(R u34 (R u18 Z2551 18) 34),Z3833,(R (R Z1282 u91 91) u93 93)⟩⟩,⟨⟨(R u1 Z212 1),Z1868,Z2912,(R Z3972 u79 79)⟩,⟨Z622,Z2047,Z3327,Z4079⟩,⟨Z970,Z2329,Z3670,Z970⟩,⟨Z1349,(R (R Z2641 u119 119) u123 123),Z3874,Z1349⟩⟩,⟨⟨Z310,(R Z1903 u97 97),(R u62 Z2966 62),Z3997⟩,⟨(R Z695 u16 16),(R u107 Z2093 107),Z3463,Z4112⟩,⟨Z1044,Z2364,Z3758,Z1044⟩,⟨(R (R Z1473 u31 31) u61 61),Z2678,Z3899,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z414 1),Z1959,Z3087,(R Z4022 u87 87)⟩,⟨(R u80 Z821 80),(R u98 Z2160 98),Z3538,Z4141⟩,⟨(R (R Z1155 u31 31) u55 55),Z2456,Z3794,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),(R Z3919 u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
