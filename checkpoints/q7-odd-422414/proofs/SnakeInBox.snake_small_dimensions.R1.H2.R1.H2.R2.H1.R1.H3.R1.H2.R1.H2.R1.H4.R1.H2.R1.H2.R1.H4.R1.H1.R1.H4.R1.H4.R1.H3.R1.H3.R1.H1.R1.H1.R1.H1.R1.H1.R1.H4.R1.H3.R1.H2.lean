import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2577354 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 9002857885867424759956) (lf 66528440393785) (lf 9518817198302440800262)) (node (lf 7674638256168252850316) (lf 532543) (lf 113259361976336) (lf 7674638256168252850316)) (node (lf 12953329821) (lf 114363102445710) (lf 11677679662) (lf 12953329821)) (node (lf 11879686285) (lf 15638249640) (lf 16107044954) (lf 11879686285))) (node (node (lf 10134610055) (lf 100617260679318) (lf 1056879) (lf 10134610055)) (node (lf 12080816274) (lf 106115490054320) (lf 737304) (lf 12080816274)) (node (lf 1482925) (lf 1728711) (lf 128655075131446) (lf 1482925)) (node (lf 792729753094504590) (lf 132507057873101) (lf 16107110512) (lf 792729753094504590))) (node (node (lf 11476787339) (lf 279256166205636650) (lf 3162371) (lf 11476787339)) (node (lf 50031738707979) (lf 12027736542807803314182) (lf 128653330300956) (lf 50031738707979)) (node (lf 1384489) (lf 778319) (lf 12483264570) (lf 1384489)) (node (lf 132503030849705) (lf 7449731119) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 96216999387275) (lf 68723570860061) (lf 3342661) (lf 96216999387275)) (node (lf 423355958903881742) (lf 14832738507) (lf 1335386) (lf 423355958903881742)) (node (lf 129204361732267) (lf 4353927054535982366758) (lf 16107724912) (lf 129204361732267)) (node (lf 100617462112403) (lf 16309313715) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 1597575) (lf 4353710855362368126998) (lf 576527280676601912) (lf 1597575)) (node (lf 5570224147) (lf 516151) (lf 131951059927056) (lf 5570224147)) (node (lf 352291) (lf 14027448525) (lf 131953073193006) (lf 352291)) (node (lf 15906218125) (lf 495455339820105770) (lf 15435874405) (lf 15906218125))) (node (node (lf 13356032135) (lf 66524279136281) (lf 974943) (lf 13356032135)) (node (lf 3691192343) (lf 581699) (lf 16241279000) (lf 3691192343)) (node (lf 88859811120682653817520134) (lf 423388948615282762) (lf 12214829110) (lf 88859811120682653817520134)) (node (lf 96218677297294) (lf 131957302050988) (lf 1015928) (lf 96218677297294))) (node (node (lf 13624500363) (lf 103916399648939) (lf 3350935) (lf 13624500363)) (node (lf 102265051635858) (lf 1035941177349128326) (lf 10469998620) (lf 102265051635858)) (node (lf 15637749927) (lf 14765654176) (lf 126456722931776) (lf 15637749927)) (node (lf 106114751766673) (lf 132506789224625) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 113811198713999) (lf 106115557187765) (lf 3309923) (lf 113811198713999)) (node (lf 423372451578298382) (lf 14027432077) (lf 16107044899) (lf 423372451578298382)) (node (lf 129204361715851) (lf 128108608413863) (lf 1015875) (lf 129204361715851)) (node (lf 133603213631667) (lf 68727597867123) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 1335443) (lf 101717107957911) (lf 1925307) (lf 1335443)) (node (lf 12013723795) (lf 4722659250934311747616) (lf 10469212184) (lf 12013723795)) (node (lf 1400995) (lf 14027448465) (lf 102266795671606) (lf 1400995)) (node (lf 4058562945784431853606) (lf 15906726091) (lf 133056342933606) (lf 4058562945784431853606))) (node (node (lf 1138699) (lf 106115288719541) (lf 778303) (lf 1138699)) (node (lf 100065692762246) (lf 1630403) (lf 95667980976156) (lf 100065692762246)) (node (lf 127005875314855) (lf 1810525) (lf 113262180548666) (lf 127005875314855)) (node (lf 62125695688721) (lf 7584211047) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 918828892453732493) (lf 12550758555) (lf 3309861) (lf 918828892453732493)) (node (lf 51129237069837) (lf 99740291179273090748661770) (lf 12215148598) (lf 51129237069837)) (node (lf 15637881001) (lf 133606435250403) (lf 12885884992) (lf 15637881001)) (node (lf 132504104607889) (lf 132506722107568) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 927820697673220230) (lf 103916399599773) (lf 9663873040) (lf 927820697673220230)) (node (lf 4362346525) (lf 1695823) (lf 1335416) (lf 4362346525)) (node (lf 8633913991695749628042) (lf 127558852591782) (lf 128656685744206) (lf 8633913991695749628042)) (node (lf 8929061900174174208146) (lf 2007282) (lf 8929061900174174208146) (lf 8929061900174174208146)))) (node (node (node (lf 2617368583) (lf 101167352135846) (lf 576529479565672508) (lf 2617368583)) (node (lf 7748434236364146507923) (lf 106115557171361) (lf 12482723864) (lf 7748434236364146507923)) (node (lf 1417379) (lf 16174948497) (lf 113261912113206) (lf 1417379)) (node (lf 97318524510375) (lf 129207851638955) (lf 133056611369066) (lf 97318524510375))) (node (node (lf 9597722763) (lf 101717040857256) (lf 8658067521) (lf 9597722763)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 13087506460) (lf 50031738724379)) (node (lf 127005875298439) (lf 14832738461) (lf 128655343566906) (lf 127005875298439)) (node (lf 97318524526737) (lf 7449960527) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 43433863553039) (lf 35738222026781) (lf 3244331) (lf 43433863553039)) (node (lf 8117414157133615939724) (lf 1053954476615417994) (lf 12886237248) (lf 8117414157133615939724)) (node (lf 90067113590792198824411146) (lf 827491) (lf 1597530) (lf 90067113590792198824411146)) (node (lf 1466419) (lf 531488535422451794) (lf 1466419) (lf 1466419))) (node (node (lf 97317584773263) (lf 851282596235411612) (lf 100065222246416) (lf 97317584773263)) (node (lf 35736342732825) (lf 4058707078016750108686) (lf 105564793733166) (lf 35736342732825)) (node (lf 11879686315) (lf 62129454243913) (lf 13825441870) (lf 11879686315)) (node (lf 12685090997) (lf 8121147447) (lf 12685090997) (lf 12685090997))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 576527280676700264) (lf 1138823)) (node (lf 7674638256168252833928) (lf 4228341807) (lf 9664413712) (lf 7674638256168252833928)) (node (lf 12953329809) (lf 113813011087502) (lf 11677769774) (lf 12953329809)) (node (lf 15906250925) (lf 16108036264) (lf 16241279066) (lf 15906250925))) (node (node (lf 11208351879) (lf 1515577) (lf 1056863) (lf 11208351879)) (node (lf 1237015) (lf 106115490054304) (lf 15435874328) (lf 1237015)) (node (lf 98967590600866) (lf 1630359) (lf 131953610063926) (lf 98967590600866)) (node (lf 96768768688294) (lf 132507057873069) (lf 16107143280) (lf 96768768688294))) (node (node (lf 13624270987) (lf 279256166205636634) (lf 3260675) (lf 13624270987)) (node (lf 102814874558611) (lf 15503843527) (lf 131951865233436) (lf 102814874558611)) (node (lf 3825541159) (lf 1810641) (lf 13087801408) (lf 3825541159)) (node (lf 106114751783057) (lf 1974385) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 113809185431691) (lf 68723839311901) (lf 3342663) (lf 113809185431691)) (node (lf 423372451980984342) (lf 15906480331) (lf 15435874339) (lf 423372451980984342)) (node (lf 129205167038635) (lf 4353927053985891008550) (lf 16241942642) (lf 129205167038635)) (node (lf 133602945179827) (lf 133605898215603) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 1204363) (lf 4353710855362368028694) (lf 576527280542384184) (lf 1204363)) (node (lf 5570453523) (lf 516143) (lf 133050571571216) (lf 5570453523)) (node (lf 417827) (lf 132505178595533) (lf 133052584837166) (lf 417827)) (node (lf 8707709976289488486540) (lf 495455339819909162) (lf 983141) (lf 8707709976289488486540))) (node (node (lf 7305658333200028598407) (lf 35737953542169) (lf 974911) (lf 7305658333200028598407)) (node (lf 10256632912558071889926) (lf 614467) (lf 983064) (lf 10256632912558071889926)) (node (lf 100617059377319) (lf 423388948615282714) (lf 105565599039546) (lf 100617059377319)) (node (lf 1450033) (lf 130307833036972) (lf 1450033) (lf 1450033))) (node (node (lf 7453250302387237781643) (lf 12685107379) (lf 3277079) (lf 7453250302387237781643)) (node (lf 102265051635850) (lf 5436416071) (lf 11677319203) (lf 102265051635850)) (node (lf 12416589993) (lf 1859683) (lf 128655746220096) (lf 12416589993)) (node (lf 132504104607917) (lf 132506990739664) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 113811198697611) (lf 106115557187757) (lf 3285391) (lf 113811198697611)) (node (lf 1318945) (lf 15906611405) (lf 16107462768) (lf 1318945)) (node (lf 8633913991695816810658) (lf 127558852821190) (lf 1597564) (lf 8633913991695816810658)) (node (lf 133602945163411) (lf 68727329415253) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 1597587) (lf 101717107859607) (lf 16242262202) (lf 1597587)) (node (lf 14161207443) (lf 4722659250934311682080) (lf 1335320) (lf 14161207443)) (node (lf 1466531) (lf 132505178595473) (lf 105565330604086) (lf 1466531)) (node (lf 4058562945784431853582) (lf 15906726059) (lf 15436021862) (lf 4058562945784431853582))) (node (node (lf 5033287691) (lf 106115288719529) (lf 576525630872207422) (lf 5033287691)) (node (lf 1269787) (lf 1663171) (lf 100066027552796) (lf 1269787)) (node (lf 100617059360903) (lf 68725718605853) (lf 12482986042) (lf 100617059360903)) (node (lf 35737416605713) (lf 7584211023) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 1171471) (lf 846779546229620890) (lf 3326245) (lf 1171471)) (node (lf 3394471143134332141588) (lf 129206509478091) (lf 12482723875) (lf 3394471143134332141588)) (node (lf 15637749897) (lf 1053968771877191842) (lf 12885917760) (lf 15637749897)) (node (lf 7084346957107568115856) (lf 1085497268139327664) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 1187857) (lf 106115557138589) (lf 85771570872336) (lf 1187857)) (node (lf 2214797329) (lf 4058707078566841499718) (lf 1335420) (lf 2214797329)) (node (lf 1417261) (lf 127008761233574) (lf 131955220676686) (lf 1417261)) (node (lf 4094107701) (lf 2007220) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 2617434119) (lf 101167352135830) (lf 576529479565541436) (lf 2617434119)) (node (lf 1220629) (lf 106115557105825) (lf 12885426200) (lf 1220629)) (node (lf 1482915) (lf 1728595) (lf 12214550582) (lf 1482915)) (node (lf 97318524510351) (lf 1062978719843958954) (lf 15704457322) (lf 97318524510351))) (node (node (lf 10403029131) (lf 105565532897448) (lf 8658034801) (lf 10403029131)) (node (lf 6107127819) (lf 1679555) (lf 113260167282716) (lf 6107127819)) (node (lf 6715398561535624495238) (lf 14832730268) (lf 131953878499386) (lf 6715398561535624495238)) (node (lf 132503030849709) (lf 7449960495) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 3154239499) (lf 68723839311931) (lf 3277107) (lf 3154239499)) (node (lf 8117414155484147122316) (lf 1679437) (lf 1597603) (lf 8117414155484147122316)) (node (lf 90068884478223274941366282) (lf 958565) (lf 15435874371) (lf 90068884478223274941366282)) (node (lf 63225878470707) (lf 531488535422451762) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 114909770817679) (lf 4362592315) (lf 102264245534736) (lf 114909770817679)) (node (lf 35736342700049) (lf 114912858267791) (lf 11677491246) (lf 35736342700049)) (node (lf 12684992683) (lf 62129454243881) (lf 827482) (lf 12684992683)) (node (lf 12416622741) (lf 7986896999) (lf 12416622741) (lf 12416622741))))) (node (node (node (node (lf 1204359) (lf 31339772698647) (lf 4722911483303528562744) (lf 1204359)) (node (lf 1812127763) (lf 516155) (lf 126453501706256) (lf 1812127763)) (node (lf 105563922071696) (lf 1712209) (lf 126455514972206) (lf 105563922071696)) (node (lf 12684992653) (lf 1925227) (lf 983130) (lf 12684992653))) (node (node (lf 13355835527) (lf 35737953558553) (lf 1056831) (lf 13355835527)) (node (lf 1677910035) (lf 106115489988768) (lf 15704342552) (lf 1677910035)) (node (lf 1368103) (lf 14094483606) (lf 133053121708086) (lf 1368103)) (node (lf 96768768688270) (lf 132507057627309) (lf 16241328242) (lf 96768768688270))) (node (node (lf 11476885643) (lf 279256166205571098) (lf 3293443) (lf 11476885643)) (node (lf 102814874558603) (lf 13893165191) (lf 133051376877596) (lf 102814874558603)) (node (lf 11879653543) (lf 1810593) (lf 113262583201856) (lf 11879653543)) (node (lf 132504104607919) (lf 132507057856721) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 96216999387271) (lf 68723570810909) (lf 3342667) (lf 96216999387271)) (node (lf 423372451980984334) (lf 14832771277) (lf 15436374118) (lf 423372451980984334)) (node (lf 102816082649227) (lf 128108608643271) (lf 983107) (lf 102816082649227)) (node (lf 102816485367955) (lf 1099011914909499570) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 1335435) (lf 4353710854812276670486) (lf 1990891) (lf 1335435)) (node (lf 10403094675) (lf 1581121) (lf 9664659472) (lf 10403094675)) (node (lf 811043) (lf 114912858316945) (lf 11677925422) (lf 811043)) (node (lf 1433647) (lf 495454789460115498) (lf 128658296356966) (lf 1433647))) (node (node (lf 40133852274697) (lf 35737953443865) (lf 909407) (lf 40133852274697)) (node (lf 12282159251) (lf 680003) (lf 1015832) (lf 12282159251)) (node (lf 96218610196615) (lf 423388948615217178) (lf 12482797626) (lf 96218610196615)) (node (lf 35737416622097) (lf 131957301805228) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 918820095555379338) (lf 12685107371) (lf 3178789) (lf 918820095555379338)) (node (lf 102264984453258) (lf 1663051) (lf 11678277678) (lf 102264984453258)) (node (lf 15637815465) (lf 63229100089443) (lf 131954281152576) (lf 15637815465)) (node (lf 106114751733905) (lf 132506990739632) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 113811198697607) (lf 106115557187741) (lf 3252619) (lf 113811198697607)) (node (lf 2214830105) (lf 14832738445) (lf 16241680498) (lf 2214830105)) (node (lf 8633859947400709554314) (lf 127558852821158) (lf 13825163342) (lf 8633859947400709554314)) (node (lf 6863008549520194945170) (lf 68727329415221) (lf 6863008549520194945170) (lf 6863008549520194945170)))) (node (node (node (lf 873787397950750854) (lf 100617327796375) (lf 68727329235005) (lf 873787397950750854)) (node (lf 14161240211) (lf 4722659250934043246624) (lf 11677319192) (lf 14161240211)) (node (lf 1859747) (lf 16174948557) (lf 12214362166) (lf 1859747)) (node (lf 4058562945784431820814) (lf 15772442827) (lf 15436054630) (lf 4058562945784431820814))) (node (node (lf 2885902347) (lf 864792845495992488) (lf 8658067577) (lf 2885902347)) (node (lf 3959660571) (lf 1728707) (lf 102265050841116) (lf 3959660571)) (node (lf 127005875364007) (lf 68725718556701) (lf 12483076154) (lf 127005875364007)) (node (lf 62126769446929) (lf 7584210991) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 3154255887) (lf 1548349) (lf 3162407) (lf 3154255887)) (node (lf 6936696433977169445004) (lf 113813212455051) (lf 12483584058) (lf 6936696433977169445004)) (node (lf 1400875) (lf 1089997568896155810) (lf 13826023502) (lf 1400875)) (node (lf 8855234388183685070992) (lf 1990771) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 2951695242168969052172) (lf 106115557073053) (lf 10939924496) (lf 2951695242168969052172)) (node (lf 4362346521) (lf 4058707078566841499662) (lf 100067235512366) (lf 4362346521)) (node (lf 3288703019) (lf 1908841) (lf 133054732320846) (lf 3288703019)) (node (lf 12416622771) (lf 8121147507) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 9597689991) (lf 828762948696850582) (lf 576529479028670524) (lf 9597689991)) (node (lf 99516339626131) (lf 106115288670369) (lf 1597464) (lf 99516339626131)) (node (lf 1417385) (lf 16309182611) (lf 12214640694) (lf 1417385)) (node (lf 97318524477583) (lf 1941613) (lf 15704490090) (lf 97318524477583))) (node (node (lf 11476770955) (lf 105565532881064) (lf 8658034753) (lf 11476770955)) (node (lf 6107389979) (lf 1671362) (lf 10469720092) (lf 6107389979)) (node (lf 8486285992611741450374) (lf 6376087631) (lf 133053390143546) (lf 8486285992611741450374)) (node (lf 106114751783081) (lf 7449927759) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 3154239495) (lf 68723570860085) (lf 3350935) (lf 3154239495)) (node (lf 8117414157133615890572) (lf 7315497035) (lf 13825761358) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 1892455) (lf 15436636262) (lf 102816082665643)) (node (lf 92487031301390908245950482) (lf 531488535422320690) (lf 92487031301390908245950482) (lf 92487031301390908245950482))) (node (node (lf 6493974569610265067656) (lf 4362592311) (lf 105562780467216) (lf 6493974569610265067656)) (node (lf 106113677893777) (lf 114363102478534) (lf 13087653934) (lf 106113677893777)) (node (lf 15906218155) (lf 66528037642281) (lf 15435874394) (lf 15906218155)) (node (lf 16443187381) (lf 7986896951) (lf 16443187381) (lf 16443187381))))) (node (node (node (node (lf 1335431) (lf 4353710855362368127014) (lf 576527280676700216) (lf 1335431)) (node (lf 3422740499) (lf 4228309039) (lf 128652524994576) (lf 3422740499)) (node (lf 319523) (lf 62127843434513) (lf 128654538260526) (lf 319523)) (node (lf 15906349229) (lf 495455339820105802) (lf 1015898) (lf 15906349229))) (node (node (lf 11208417415) (lf 66524816023607) (lf 974959) (lf 11208417415)) (node (lf 1677910023) (lf 106115221553312) (lf 16107044888) (lf 1677910023)) (node (lf 56628540203047) (lf 51133398212635) (lf 12214796342) (lf 56628540203047)) (node (lf 96768768655502) (lf 131957302051020) (lf 16241361010) (lf 96768768655502))) (node (node (lf 13624369291) (lf 279255615845777434) (lf 3326211) (lf 13624369291)) (node (lf 85772310036618) (lf 15503777927) (lf 10469965852) (lf 85772310036618)) (node (lf 12416524455) (lf 1712289) (lf 12885639232) (lf 12416524455)) (node (lf 132503030849681) (lf 132507057856689) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 113809185431687) (lf 68723570745373) (lf 3318163) (lf 113809185431687)) (node (lf 423372451980951566) (lf 15906513101) (lf 15704809578) (lf 423372451980951566)) (node (lf 129205167055019) (lf 128108608643239) (lf 1597560) (lf 129205167055019)) (node (lf 102816619585683) (lf 2007157) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 1597579) (lf 101717107957927) (lf 1990843) (lf 1597579)) (node (lf 10403111059) (lf 4722659250934311747632) (lf 9664692240) (lf 10403111059)) (node (lf 1368227) (lf 16174948559) (lf 11677958190) (lf 1368227)) (node (lf 26941189349391) (lf 15906726115) (lf 131956831289446) (lf 26941189349391))) (node (node (lf 11275411590) (lf 66524816023577) (lf 909375) (lf 11275411590)) (node (lf 12282159239) (lf 811075) (lf 10940022812) (lf 12282159239)) (node (lf 127005338443943) (lf 423388398255423514) (lf 13087752250) (lf 127005338443943)) (node (lf 62126769446959) (lf 7584211051) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 918828891648401546) (lf 12550824107) (lf 3227941) (lf 918828891648401546)) (node (lf 33537051025421) (lf 58829979639883) (lf 12214255651) (lf 33537051025421)) (node (lf 12416524425) (lf 106994141352965631956762658) (lf 133053792796736) (lf 12416524425)) (node (lf 132504104607913) (lf 132506990543024) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 783705509597364358) (lf 103916399665309) (lf 3187075) (lf 783705509597364358)) (node (lf 2214830097) (lf 15906480269) (lf 983075) (lf 2214830097)) (node (lf 8633913990596238000266) (lf 1044962122311188646) (lf 126457662455886) (lf 8633913990596238000266)) (node (lf 8929043885775664726162) (lf 68727597867061) (lf 8929043885775664726162) (lf 8929043885775664726162)))) (node (node (node (lf 1543626759) (lf 828762948696850582) (lf 576529479565672540) (lf 1543626759)) (node (lf 14161436819) (lf 106115557171377) (lf 12214255640) (lf 14161436819)) (node (lf 10773348927599370633250) (lf 14027432081) (lf 13087719478) (lf 10773348927599370633250)) (node (lf 4058562945234340462606) (lf 15772442795) (lf 131957099724906) (lf 4058562945234340462606))) (node (node (lf 5033517067) (lf 105565532897460) (lf 8658067569) (lf 5033517067)) (node (lf 6107144219) (lf 1859779) (lf 105563585773596) (lf 6107144219)) (node (lf 127005338427527) (lf 68725718491165) (lf 126456320278586) (lf 127005338427527)) (node (lf 106114751783085) (lf 7449960551) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 5301739535) (lf 35738222026805) (lf 3162411) (lf 5301739535)) (node (lf 8117414157133615939732) (lf 129206509461643) (lf 12885426211) (lf 8117414157133615939732)) (node (lf 58827831894059) (lf 1089999767919411362) (lf 737347) (lf 58827831894059)) (node (lf 8855301943827363070096) (lf 64329148424243) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 2951695242168969052168) (lf 864795044787683500) (lf 95667175669776) (lf 2951695242168969052168)) (node (lf 4362346513) (lf 4058707078566841466894) (lf 102266258800686) (lf 4362346513)) (node (lf 4094009387) (lf 66528037642343) (lf 13825409102) (lf 4094009387)) (node (lf 12685058227) (lf 8121147495) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 11208302727) (lf 101167352037526) (lf 1056887) (lf 11208302727)) (node (lf 10470203538) (lf 869298094524989600) (lf 13825064984) (lf 10470203538)) (node (lf 1482921) (lf 133055068520594) (lf 126456051843126) (lf 1482921)) (node (lf 96218744414351) (lf 68727060930667) (lf 133057014022256) (lf 96218744414351))) (node (node (lf 10403045515) (lf 1531963) (lf 8657969217) (lf 10403045515)) (node (lf 50031738707987) (lf 1630279) (lf 126454307012636) (lf 50031738707987)) (node (lf 8486322021408760414342) (lf 778331) (lf 12483231802) (lf 8486322021408760414342)) (node (lf 97318524493969) (lf 7449927727) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 5301985295) (lf 68723570860077) (lf 3293509) (lf 5301985295)) (node (lf 1812127759) (lf 14027432139) (lf 737315) (lf 1812127759)) (node (lf 96218878664843) (lf 4353927054535982596134) (lf 15705071722) (lf 96218878664843)) (node (lf 102816619602099) (lf 16309313747) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 7674566190327676371080) (lf 4362592303) (lf 13087408144) (lf 7674566190327676371080)) (node (lf 10805813393) (lf 114363102478478) (lf 113261375242286) (lf 10805813393)) (node (lf 12685025453) (lf 132506789404841) (lf 15704342618) (lf 12685025453)) (node (lf 16443220149) (lf 7986798647) (lf 16443220149) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16ae1d883b30add 0x16b62c783b50a09 0x16b41d883bf0a11 0x16be0d682948b5b) (w 0x100a2d8c0bd01c5 0x39a2d9c37707ee 0x51c10d45b58502 0x16e61d884328b6f)) (q (w 0x4941af45bb87ee 0x5241c145bd8432 0x170616f82bc8b7f 0xc3415e45c38602) (w 0x17160b381a8861b 0xa522e3c1270321 0x28c10d45c9835e 0x17361ba84028b97))) (q (q (w 0x163a2e7c2890a25 0x3922e8c3af076e 0x170c18145d3817a 0xfdc1fc851e8b87) (w 0x149c1ff85928bab 0x55c0c943ff8baa 0x175e161857c8bab 0xbf22ecc3690701)) (q (w 0x96c14745db85aa 0x7f60fe83f28bbb 0x10d41f7825d0831 0xfbe1bb836084bb) (w 0x10222efc3f7076e 0xfdc21a85e186ee 0x179605480e68bc7 0xa422f3c1f503d9)))) (q (q (q (w 0x4d41b645e984b6 0x17b614082928bd7 0xa9a2f7c27b0525 0x138400a45f1839e) (w 0x15ac00a44e18ab2 0x136400a45f389e6 0x135400a44d98a86 0x112423044d58a5e)) (q (w 0xbf2224c4530572 0x4d40d144538586 0x32c00580c888c3 0x32e18482bc8193) (w 0x17d62bb83f90a31 0x17de28b84d10029 0x8822fcc1b70549 0x6f409145fb826a))) (q (q (w 0x144426884f504d2 0x6dc09144d182fe 0x17fe279850f0bfb 0x17fe2ff81bd0a1d) (w 0x17f2279c4f30245 0x44c11045fd837a 0x59c0d14601821e 0xac415a83248c07)) (q (w 0x15441fa854e8c0b 0x144c1fc85508c0f 0x182e0e282a08c13 0x183621c84350aa1) (w 0x168a307c2c30601 0xa92308c579061e 0x44c10c46138396 0x10c0374615821e))))) (q (q (q (q (w 0xaf230bc30105fa 0xbf430cc2b305c2 0x86230ec3490c37 0xc2430e461f83ee) (w 0xb84064804a8c43 0x189614284f68c47 0x187c2fe46278516 0x13fa2fec615026a)) (q (w 0x4d41b846158682 0x18a609a81a88c3f 0x96612d82590991 0x18ae26082630b39) (w 0x18b627c83c10a89 0x18be140828b09f1 0x18c615882b706e5 0x6ec1e7817d0345))) (q (q (w 0xcfc2c24633861e 0x133427e80148c6b 0x18143008014899b 0x155426e80148c03) (w 0x1ac0b281a489bb 0x18e614581948c6f 0xf3209ec10f0279 0xec42cb463b8702)) (q (w 0x6f40d3463d876e 0xeec284463f8256 0xebc28346418b2e 0xeb2320c641076a) (w 0xfa420343ad85ce 0x191613182908c87 0x191e13081570489 0x8de11d811f046d)))) (q (q (q (w 0x8ee08e81210471 0xeaa324c1db0485 0x192e1e883cd05ce 0xb14015464d82a2) (w 0x193e1cf84168057 0x9e2328c1db07b5 0x108c2f0465383f2 0x195613082448bc3)) (q (w 0x65a32bc2610839 0x10b6218842d02ae 0x4226846f0881 0xdd42024441822e) (w 0xa840d581948cb3 0x1976130841a8cb7 0x107232fc34d0711 0x5541224661873e))) (q (q (w 0x5e40b74663834a 0x199e0d582928ccb 0x19a621884230bd1 0x12aa335c1ab0529) (w 0xa82336c225044e 0x47c337c1cf04f2 0x55c2864671823a 0x8a420346738a7e)) (q (w 0xd5608a83548ceb 0xa5233bc1270329 0x59c0d24679844e 0x19f605482088cf7) (w 0x49c216467f8452 0x5ec0bf81a4885b 0x1a0e0a281a48d03 0x1782342c2330541)))))) (q (q (q (q (q (w 0x76410d45e18852 0x1a2611485508d0f 0x4f2345c33f0a8d 0xb0c18145b78b6e) (w 0x1a3e13084b68d1b 0xe02348c3770809 0x1a4e1e583cf029a 0xc9232ac4310ca9)) (q (w 0xc3c1e74695858a 0xf661f483d88d2f 0x105a34cc11d0479 0x55c32a469b873a) (w 0x1a761f484048cab 0xbf234fc0590325 0x16dc11046a1861e 0x127424980148b6f))) (q (q (w 0xa9c0fc82a48927 0x1a960f482208d47 0xa8a224c449022d 0x1072353c2a702fe) (w 0x96c12146a98666 0xc5c1a446ab850a 0xfd421946ad8206 0x191621c86448d5f)) (q (w 0xeaa358c43d0521 0xe7c1c346b385d6 0xa1407146b5875e 0xcb235cc0bd0d6f) (w 0xc5415e46bb817a 0xb3c05b832c8d7b 0xf2c0c186b28d7f 0xb3c1c646c187a2)))) (q (q (q (w 0x1b0e02b80e4871b 0x1b1614280b501c5 0x1b1e23880ef0921 0x20c040801d005d) (w 0x2061618324803b 0x185a341c6830351 0xbfa364c3010046 0x1192365c047007e)) (q (w 0x4168844708ba 0x11961fb843285a3 0x16d2366c05701cd 0x10d428746cf80ae) (w 0x4c41bf836c8da3 0x1b5631384328da7 0x13d236bc2550831 0x16cc28446d98512))) (q (q (w 0x19f6144867c8b67 0x141236dc3330961 0x9417e45b38b66 0x1b6c35d46dd85fe) (w 0x86c013813c8db7 0xcfc21946df8432 0x1b8e0a5821e8dc3 0x86a372c2330431)) (q (w 0x4c41b640938126 0xdac2df83728dcf 0x22e045832a8b7f 0x38a374c0bd048d) (w 0x16b421946eb8152 0xae622f82b88ddb 0xddc1fb843b0805 0x1bbe02b82f488bf))))) (q (q (q (q (w 0x10ca370c3f70dc1 0x8bc35846f1886e 0x1bd605b86c28de7 0xd4a1aac2b706a9) (w 0x44c0f84353822a 0x4ee087813a83e3 0x7ba1abc11506ad 0xad418f41ef8226)) (q (w 0x5ae088816a863f 0x5b20b7c11102dd 0x43c09f416d8222 0xb2615882c8827f) (w 0x5c20f6c11303d9 0xacc16c41718222 0x170615985c085b3 0x19922f3c1130bcd))) (q (q (w 0x4240ad46658222 0xaa615482c082b7 0x562085c10b03b9 0x41c09441598212) (w 0x436086834e820f 0x1772094c33f0d71 0xa5c2fe41dd84f6 0xb0615582d0852f)) (q (w 0xaf2168c3390c45 0xa2433f434f8c0a 0x17f614482088bbb 0x4a2311c3410d85) (w 0x1114000467f81e6 0x111e2238000888b 0x45a000c4430001 0x113c08b4443889a)))) (q (q (q (w 0x45e2288116889b 0x115a227c46f08a9 0x11b4226445188de 0x62358000889b) (w 0xae2222c4670889 0x117422342b988ce 0x43e0878014888f 0x5208dc11b0029)) (q (w 0x44400a4115822a 0x44e08980148223 0x5208cc1190029 0x13b400a445589ca) (w 0x1176275801488af 0x52233c4af0029 0x139c00a446b89e2 0x5623a801488db))) (q (q (w 0x48a003c0070245 0x44091400d801a 0x48e26d81228023 0x4361ac82af0219) (w 0x17621a9c2b706a5 0xadc08a43598292 0x11562ae8454822b 0x117222bc56308ad)) (q (w 0x12e4233445d8ac2 0x11ae2b3846a88cf 0x52236c55f08d9 0x10e40ee401588fe) (w 0x11be141864683bb 0xb4223ac33f0d75 0xedc21942d185da 0x136e2068507095f))))))) (q (q (q (q (q (q (w 0x474272c38107a1 0x13ae1d584e78306 0x8442f344ed8d26 0x1766207862689e3) (w 0x44a2f3c4fd0579 0x136a323c00d000e 0x1764280833f07ee 0xcfc28044db8a0a)) (q (w 0x136e26d850c8d73 0x136c35dc6d10a19 0x17be12d85ee89b7 0xb62361c3b90865) (w 0xc0417e86d18086 0xf440c183aa8def 0x8bc14846f98796 0x1ad61a586b48df7))) (q (q (w 0x11d2354c2610d51 0x9d415246fd8666 0x1afe19986be8dff 0xe1c15f834b0b7d) (w 0x114a179c30505e6 0x1bba380c30905c2 0x3fc1a446ef860e 0x1c1619c83170e07)) (q (w 0x13fa383c04102d9 0x1c2616682cf08a6 0x1332385c66b079d 0x13360068011000e) (w 0xcb4167870109fd 0xce425880b90662 0x103428385e709b6 0xbca380c40f09ee)))) (q (q (q (w 0x190427f839f059e 0x136c18a83090a12 0x143c20685070bce 0x1034384850685e7) (w 0x1b6a26dc2f309b6 0x96c37d46db8202 0x136c24a86db09f2 0x1c04179834901d6)) (q (w 0x13dc287850d0bb2 0xc92179c501081e 0xb1c19244db863a 0xbce35c82f28bb3) (w 0xbca36dc4350a19 0x95415242f38d76 0x197427b46bb8356 0xe7c283841109ef))) (q (q (w 0x1bee28483e9082e 0xcaa27bc3e909ed 0xecc21947018172 0x1c361f485b28e13) (w 0x172a387c023021d 0xfd432145cb83b2 0x1bd42584711845e 0x117a37ac0eb0202)) (q (w 0xfd4384445f87d2 0x1c561cf84188e27 0x1044287833309ed 0x1c5e05b80e089ef) (w 0x1972160c2dd0581 0x5fc0ea42dd8666 0xa9232ec2a70546 0x142238cc1cb04d6))))) (q (q (q (q (w 0xccc19547098e12 0x13dc283432b816e 0x13de19c84b10d7e 0x1c6e06c808d0141) (w 0x140427f84f70bcd 0x13de28682f30a16 0x143428583330df5 0x2340fd80a08df7)) (q (w 0x9b406e80d90546 0xc92046c62f0c4e 0x23425840d9804a 0xd2417483150df6) (w 0x14042f382f309ee 0x17341e5408d8a1e 0x1abc1d9850909ef 0xfa41fa82eb05ca))) (q (q (w 0xc5438985088b9b 0x179c27f85cd0692 0x13da2e6c2f30a16 0x1bee1f483f50742) (w 0x23428785cd0a19 0x1736080862e811b 0xf42389c1d10549 0x2bc2ec471d83a2)) (q (w 0x193e1f4864e8bb3 0x1c2a38fc6bd0691 0xee411785070742 0xd1c15e86af092a) (w 0x143427e871f01d6 0x142c1fa84f90e12 0xd1404647218a1a 0xbcc39082f1011b)))) (q (q (q (w 0xf7618d83dc8e43 0x1ab423b86f50a01 0x1c842f384fd0e3e 0xf72046c2f1011a) (w 0x23438443dd83b2 0xbcc286850b07ea 0x1bd605180e6811b 0xbd2384c1e90431)) (q (w 0x88c1484721859e 0x113422c815a8e47 0xdac014813a82b7 0x7d40f8444d86da) (w 0xaf222cc221043e 0xe841e5472585ca 0x110c22881588e4f 0x11460f3822082b3))) (q (q (w 0x1c9a394c0bd0c45 0x9ac15047278d7a 0x1cb6161836a8e57 0x202397c04105fd) (w 0xfa420d4731815a 0x1cd6011813a8e67 0xf2a39bc05305fd 0xb4c17e473985c6)) (q (w 0x1cf618582bc8e77 0xb0c22986d10601 0x13ae17184ea8da3 0xf3c39fc1870549) (w 0x1ce437c47418396 0x13ae27586928df3 0x100a39cc2cd0605 0x5141b8474387d2)))))) (q (q (q (q (q (w 0x25404780808e8b 0x1d260a2813a8e8f 0x142a3a5c7050579 0x1c44286474d85e6) (w 0xd2424a810109f2 0x13fc3a684fd0196 0x179a388c50f011a 0xd5a388c7110672)) (q (w 0x1d3e2df82fd05a6 0xb0c28686930e19 0x13f404684ff0196 0xcec31082eb0e1b) (w 0x23427f80cb0692 0x1d46388850f09fa 0x32c2d982c30e9d 0x143427e808d09fe))) (q (q (w 0xdcc03c86c88b67 0xb8c2758357079e 0x1d3e18082fd05a6 0x16cc3a7869b0e19) (w 0x32c15e850d07d2 0xf5427e808d09fe 0x12c428785010666 0x106a046c7510e22)) (q (w 0x1d322d9c5010666 0x76410c408d811a 0x143c36d808c8d37 0x1b6e05b8622811b) (w 0x1c3615e82eb0795 0x1062388c26d0c4d 0x5341c1474d884a 0x14841dc85188e9f)))) (q (q (q (w 0x1d4e16183fe8ea3 0x170a3aac22f0a4d 0x199c0d24757858a 0x1d6619c82bc8ccf) (w 0x95e12b822b0521 0x17da3adc3fb0865 0x1d223aec011001a 0x1bda3a4c023033a)) (q (w 0x1d241e7875f85c6 0x148c28b835706e6 0xbf41db851f075e 0x14841dc85190602) (w 0x6ac21085ee8ec3 0x14a428880f7079e 0xf3c0e28513081e 0x11e43b082bd05c6))) (q (q (w 0x145c17e830100d2 0xebc29183bb09ea 0x1d8629083b90a32 0xaf23aec0070eb9) (w 0x1d8428b87638742 0x1d941f484f68ecb 0x14a429284270842 0x13de3b0840d0a4e)) (q (w 0xbf43b2c2d30579 0x13dc29183b30a32 0x69a27bc7610a2e 0xc5427b476180ca) (w 0x145c15e83b30a46 0x1da60e381a48ecf 0x146428b80cb09ed 0x1ac18144f78ece))))) (q (q (q (q (w 0x147c16184f68ecf 0x1a0c09f81a88ed7 0x1dbe161851e8edb 0xaf418783a10d25) (w 0xec4291835d0a2e 0x19940d4476b8ed6 0x5bc0d14665834e 0x14841db876e8ee3)) (q (w 0x69a27bc4f70ed6 0x4bc1b6476b838e 0x1dce1c983ce8edf 0x149c21083150df5) (w 0x149429483b30a46 0x14641dc8521081a 0x13de28b82bd09ee 0xd2216fc2df05b1))) (q (q (w 0x72437f46fb8622 0x1dd606180d68dff 0x1dd23bbc2730545 0x54c00e4775813a) (w 0x52409f40838106 0x1de609781a282a7 0x1d7613582690eb9 0x3923bdc2cf0659)) (q (w 0xe223bec0b7067e 0x19c180477f82ae 0x4940ca4781858a 0x24401081128f07) (w 0x4740dd863a8f0b 0x1e2604881128f0f 0xd8a16fc2df0601 0x1704180478b869a)))) (q (q (q (w 0xb2616483248b83 0x87a220c1770881 0x494106478d826a 0x44408781a88f1f) (w 0xdcc0a4813a8f23 0xb0c1b9413b86d6 0x1e5615f83628f27 0x86a3cbc2c30275)) (q (w 0x4f408f814703e2 0xc7c192479988b2 0x1e760d8847a8f37 0x170616185c10d19) (w 0x1caa190c3210b85 0xd341af479f8396 0x1e8e0d585ee8f43 0x1e963cc802308b1))) (q (q (w 0x1e9e011802506e5 0x2041b9831d06ad 0x49434d47a98586 0xf6a34dc1910482) (w 0x1eb621487ab869a 0x1ebe02f80550901 0x39a30ac6150119 0x6bc2f647b180be)) (q (w 0x1ece05a84ba8bdb 0x2d426147b58a62 0x17c2a247b78a76 0x3400384568f73) (w 0x6f40db80068f77 0x6f40db86468f7b 0x68c0bd816e8f7f 0x3400384d48f83)))))))) (q (q (q (q (q (q (q (w 0x3400384e08f87 0x1f1e218832c8f8b 0x1f1a16ec3e905b9 0x43c0d147c7859e) (w 0x48c00680070222 0x68c01f870e8f93 0xa14288470f834a 0x443e147cb8512)) (q (w 0x1b6614586d88f87 0x7be129840f03dd 0x173a3e4c0110f91 0xc1c39045cf8502) (w 0x1f3e00884d88f9b 0x1a4621584250d21 0x1f3e003800d0f9d 0x105a3e8c1bb0e1d))) (q (q (w 0x10bc3e647d38666 0x83c12947d58862 0x9340d147d78346 0x1f6e16785468fb3) (w 0x68a132c2650891 0x1992224c14b028e 0x1a423eec1a902c2 0x51c0d047df87d2)) (q (w 0xe8c31d47e18296 0x1f9635e83d08fc7 0xce41a482e901b9 0x1f9e18e82c885d3) (w 0x7ba3f4c1330441 0x94c0fa8253012e 0x1fb61f485828fd7 0x101e2158425080d)))) (q (q (q (w 0x5b23cdc40f0f35 0xb403b47ef8822 0x9a4151402d860e 0xa8c26882a680ef) (w 0x1fc6126844889a3 0xe2a3f9c2890bed 0xa2429147f5859e 0x1fe6199851a8fef)) (q (w 0x1f4a3fdc39f0e99 0x8fc26847d3873e 0xa242e786d9031a 0x103c321852489a3) (w 0x149c111842b084a 0x134626882890a52 0x190e0d181670c95 0x1ff63d38137034d))) (q (q (w 0x1044207835706d9 0xc5e18b82bc8fff 0x9e0108027034d 0x87c10c88018f12) (w 0xe6c20683549007 0x20160cc821886ab 0x11240d3804102dd 0x201e0a58147023a)) (q (w 0x1b62390c33d0e41 0x20260ef81f50c16 0x10ca405c1510705 0x1a417f480d876a) (w 0x61c31d480f8622 0x204e11982a69023 0x68a40ac2cf0b39 0x2440f848178082))))) (q (q (q (q (w 0x69a40cc21f0432 0xc643d74817902e 0x92c10c481b861e 0x1f643e5481d9032) (w 0x1baa3ecc81d0db2 0x5743eb46eb81da 0xa8411982310f92 0x207e05a80e48faf)) (q (w 0x90a410c0cb0691 0x802411c261016a 0x106c04d81d907ce 0x26e13080d30486) (w 0xd5a069c3bb0ba9 0x13443e54357856e 0x175621c85ee87cf 0x191a2f7c26f0ee9))) (q (q (w 0x10d439946478022 0x198621b86608e67 0xcaa3bac0af0fd1 0xcf435f432b867e) (w 0x174e19f85d28fd3 0xc8212bc27b04ad 0x4743f1427b856a 0x1f8e21a86ae8643)) (q (w 0x106a377c3410ddd 0x9fc0c9441b8872 0x1ea600987a8904b 0x1c823abc0090ead) (w 0xebc37847218772 0x20a613f85c8904f 0x1c2a415c4350865 0xa0c34d470b887a)))) (q (q (q (w 0x191e09186468507 0x1dfa34dc2850ba5 0x10ec327477f8776 0x20260fb88088c9f) (w 0x1b0a1c6c3b90719 0xecc37746c3867a 0x12be1fd84ae8ddf 0x1caa414c43f1051)) (q (w 0x362416c1830476 0x4cc22c40d98042 0x1f92418c7cb105f 0x98c20d47e5838e) (w 0x20ce11d82a08837 0x20d6014836902a5 0x68c40b817d02dd 0x20e611882a0906f))) (q (q (w 0x20ee11982310f91 0x20f6007801309b1 0x86a41fc2610e65 0x1f24150884183ee) (w 0x8c426648439076 0x1409e48458466 0x7dc40e813d83e2 0xd5c17d8372908f)) (q (w 0x5840be81eb079e 0x212609a81a30442 0x61c0bd84610f0d 0x4d4095863a88c3) (w 0x2136010821e9097 0x7ac3e7815f0231 0x43a08cc83d03c6 0xd5a0afc00d0246)))))) (q (q (q (q (q (w 0xe0c1b6483d872e 0x1e163c28218909f 0x21462ca83770b51 0xfbe217842b07dd) (w 0x1692429c8450545 0x1e4242ac59106ee 0x4422a48578022 0x6f40db87bd001a)) (q (w 0x34008846a8f7b 0x216e1188859800e 0x7ba42ec14b036e 0x14090815d0fa2) (w 0x23c06347d18012 0x524208864a90bf 0x92410c48618346 0x862431c12b0346))) (q (q (w 0x5840d148658256 0x21a617183aa90cf 0x1cac3ae824d10c1 0x149a430c1c50c16) (w 0x103c29285290d3a 0xf441ba88610446 0xa240e2842b084a 0x1c5c28d469d8f96)) (q (w 0x1a74187851900ae 0xa24218810308f2 0x12cc05680eb0146 0x1a7608080ad0512) (w 0xa941f384611075 0x13521f3c1c5054e 0x84c0d1881702ba 0x71401382851076)))) (q (q (q (w 0x182c0e2846090d7 0x21b61f3869d10d6 0x4ac09a834709c9 0x71401384d5102e) (w 0x139614283e70d3a 0x139413488630f91 0x714435860b10da 0x1a7405883e70d3a)) (q (w 0x13961f381c5004e 0x148428d80b70f8d 0x12cc3fc82890a32 0x59c136869d8a52) (w 0xa240e287cb0346 0x182c0a886428f8f 0x4b40d3806d0f8e 0x4b63e581c5023a))) (q (q (w 0x69c01280050f35 0x190e3e581c509ca 0x7143cdc3810c95 0x4dc01181a502ce) (w 0x1d740e287d10c86 0x4b614487cb025a 0x190e0d383590601 0xe04321819f0f51)) (q (w 0x714272830f07a2 0x1f2c09681650fe6 0xf440a888608c87 0xa240e28643061e) (w 0x1fa428d46438f96 0xa2428c82890a52 0x1a723aec2890966 0xf9c08082890c86))))) (q (q (q (q (w 0x7bc40482528c87 0x7be3e5800b007e 0x1c406187eb0101 0x112409f81ef0fe6) (w 0xf9c13680fd0c16 0x68c09687cb09ca 0x21a2096c1c5034a 0xf3c41a86a1105a)) (q (w 0x7be0e2830f07a2 0x1d7234ec1490c95 0x190c0d1812d03de 0x1f2c14481c50a42) (w 0xe02096c7cb0822 0x1c20f7c1350256 0x4cc3eb803f061e 0x68c0d281ef07a2))) (q (q (w 0x1f220f7c1c5025a 0x139a321c26b04d2 0x182c0f7883b00f6 0x4ac09a884b0c86) (w 0xf9c0e281a3034a 0x4ac10b41ef825a 0x20ec30582490c86 0x13940e281ef02ba)) (q (w 0x71442141ef825a 0x1184096812b09ca 0x85e09681c50c16 0xc3c1e883590ded) (w 0x14c43f4853288c3 0x14e42a084b508c2 0xe8c1d28101050a 0x4d410b883b0f0e)))) (q (q (q (w 0x7bc09683e7038a 0x21240be8786842f 0x135410f81c51076 0x69c0d1828500da) (w 0x87a230c1c5102e 0x139e272812d042e 0x20c43aec3e10f4d 0x18ec03d8071000a)) (q (w 0x8cc0be8221079e 0xf9c23084e71076 0x68c0f7812d09ca 0x71410b8817034e) (w 0x7be14584cc825b 0x2c04787ef04a5 0xf9e2088356842f 0x27a230c4110c4d))) (q (q (w 0x85c1f882010b9a 0x1b6410d86270242 0x1b6411882a3081e 0x4b4313880904d2) (w 0x85e0e78684813f 0x4b40e581cf03dd 0x4b423044e5813e 0x139e199873288c3)) (q (w 0x4b436c828b1089 0xf3c1d285e68b9b 0x4b414584fd0d7a 0x7ba27ec5cd09ca) (w 0x4b431384fd0e56 0x1f620f7c4e5013e 0x474207864b0292 0x11840f782330542))))))) (q (q (q (q (q (q (w 0x27c09686d90c4e 0xa2c287409f89ca 0x141c3e98500825b 0x103c28541ef8822) (w 0x1396384881c88c3 0xa8c08081ef0961 0x95421285b283df 0xa8438884b1025a)) (q (w 0x13f628684070446 0x9a4266814509c9 0x7bc36c862702fe 0x27c2848627084a) (w 0x1434203822309fa 0xfa428641ef825a 0x189c09681ef08c2 0x17cc1f487ba825b))) (q (q (w 0x1c006801108d6 0xe9c026818a83df 0xde408b82b905b6 0x164c1a6835f06f6) (w 0x68c2cd8125026a 0x5cc217842b0822 0x159427785a102ba 0x9ac0db87d6809b)) (q (w 0x3c005870e822f 0x169442a840882e7 0x62e21584250b3e 0xfa41f583ed0099) (w 0x27c0d181350316 0x40c080835b0446 0x57408b8173054a 0x103c0f781b704d6)))) (q (q (q (w 0x13609682310466 0x165420887a10b39 0x68c092813510a2 0x168c2d3842f0856) (w 0x7bc0db815d009a 0x103c1198231013e 0x2154202404d825a 0x10ac212859f0b4a)) (q (w 0x164c3c5859a8317 0x62c19282bf080e 0x84c20880c7012a 0x4040d18125026a) (w 0x57408b82a502e6 0x10bc21581b704d6 0x4b42078223013e 0x1a4422e4117809a))) (q (q (w 0x34008846b08aa 0x8c4111809f000e 0x13608b804d0466 0x1c00680110229) (w 0x62e09a884e82e7 0x5cc096809f009a 0x1361188233022e 0x43a08bc1df0c8d)) (q (w 0x6dc395412d8022 0x168c1f4859e8573 0x130c3f4859685b7 0xd6e2d185810ae6) (w 0xde626383330b09 0x14821bdc1990541 0x10ac3d543a78512 0x5660bb815887d7))))) (q (q (q (q (w 0x173c08082890965 0x146a0bbc7cb09a2 0x5de0bb83330512 0xa2429283e90a4d) (w 0x103c0bb8425082e 0x1f2c20883a7073e 0x5de2e7809f0fee 0xc021d3c3330cc1)) (q (w 0x29c22343ed8052 0x9bc0ef8252880f 0x118607e82a4888f 0x134613680c304a5) (w 0x139611984490c5d 0x6a227ec0231099 0x31422345b38266 0x94c047821a888f))) (q (q (w 0xfa43fd45cd83ce 0x17ce199864e8bcf 0x862342c0ad0435 0x4c408b4691826a) (w 0x1a5a36cc21b043e 0xcfc2504709839e 0x106e1f4841a8e23 0x1c00680110925)) (q (w 0x34003846c8e57 0x15c34d478b8022 0x4400381108f53 0x3400384dc8f8f) (w 0xa1412247d18022 0xefc1dd858c8fa7 0x1896312808c8faf 0x1a6c3ecc0b50979)))) (q (q (q (w 0xa1406947eb81ca 0x55c1dd838a81a7 0x1f6605e87d88fe7 0x8223fbc2cf08e9) (w 0x13a104c1db07fa 0xee06e80d70076 0x64a027c0b70969 0x3400a40dd850a)) (q (w 0x4400384548ff3 0x443dd47fb801a 0x12d402a877c8f77 0x20b602a80dc9013) (w 0x20b2418c09f0865 0xf42416c3bb02ae 0xd0417c483b8626 0x210e14286f085f3))) (q (q (w 0x18e2121c2850485 0x10ca422c3c100be 0xeec2b84849850a 0x70c152484d8782) (w 0x21860e482a490ab 0x39234cc1210d31 0x21a605e886380aa 0x41a435c0530d35)) (q (w 0x41e0c881930032 0xa3e14784010831 0x41a200c2cd08e9 0x692083c443089e) (w 0xebc421444382d2 0x11d603581a4889f 0x1992154c4630551 0x6ac2ea446380da)))))) (q (q (q (q (q (w 0x21be1d8884290db 0xa42438c1ab03b9 0x21ce12d8439050a 0x21ca43ac319079d) (w 0x14c0d34877844e 0x198e142866290f3 0x1f4a43dc1010545 0x9841d3487d82aa)) (q (w 0x208e1428822874f 0x21fe0fb81f50c15 0xa52440c02302a5 0xa143244883887e) (w 0x2d414286ea8c93 0x10e41428722910b 0xb3c3f9488784b6 0xbac15e47f3873e))) (q (q (w 0xa141204889879e 0x20ee0e8883a8483 0x1c0a445c05f032d 0x40c37d47038632) (w 0x223618783d08df7 0x1e3410c88171001 0xa143ad4801826a 0x200e40b88028eb7)) (q (w 0x205c3b8488f8256 0x19ae33581a28ee3 0x862373c1510dcd 0x19a2448c1f703f2) (w 0x96c3e94669845e 0x225602f869a9127 0x209244bc12b1031 0xfa4264482580b2)))) (q (q (q (w 0x18f42c64899898a 0xee42ba45d18ba2 0x1bd410d463d8b32 0x1a0e03586828deb) (w 0x12ea44dc03d01b5 0x1ee4073489d84c6 0x1b40d447b9811a 0x22861d78580913f)) (q (w 0x228e1dc83af0ae5 0x22960bb82890a51 0x229e1e083bf0add 0x125a454c14b034d) (w 0x126a3aac66d0eaa 0x69a336c66d0d12 0x1f1a344c12b0dc6 0x19da3e3c123001a))) (q (q (w 0x89c2e44677877e 0x20960d688248b93 0x22ae1e083b50ae5 0x12da456c10f0431) (w 0x98c2d148af8efa 0x2dc2c048b18986 0x1df42c248b38986 0x87a45bc4c7116b)) (q (w 0x1a6c2a048b98f06 0x22f636284ba9177 0x22e607380a31171 0x1a6a45fc1311031) (w 0x96c2ea8245031e 0x88c10f418f817a 0x9160ca8295024a 0x230625983f9098d))))) (q (q (q (q (w 0x1fe600380110ff1 0x20b2461c0bd0a21 0x52440c48c5835a 0x22b608988ac918f) (w 0x202623d88090a65 0x166a464c0bd0b09 0xfd42ba46738ce6 0x233612d85869197)) (q (w 0x63a2e4c43d0b91 0x55c141418f8502 0x233e2e582428507 0x234625d82cf0981) (w 0x234e1a981390229 0x23562b8839f0ae5 0x235e28c82270aed 0x34003801108cd))) (q (q (w 0x1c008845c88cf 0x61c32548d9801a 0x30422248db879a 0x182421940bf817e) (w 0x18260ab86e88183 0x1f1a1e6c1870799 0xfec28f46e982f2 0x17c2b848dd87fa)) (q (w 0x1bbe16786ee91bf 0x238629c8869090d 0x146a434c8690901 0x16a2471c58507f2) (w 0x752472c52907f2 0x14c2473c11f0242 0x1e7429d48e980be 0x23ae1fd858c8f3b)))) (q (q (q (w 0x23b62b981b10901 0x23be28883f90a7d 0x2182470c8e10afd 0x3bc3be486184d6) (w 0xfe42d048f180aa 0x7240e6885a91e7 0x1f1242dc2a50546 0x1ed407147c58022)) (q (w 0x22f645e853091eb 0x17c247bc7af01cd 0x1f8c3dd45f18466 0x23ee448881891f3) (w 0xa7a06ac0a101a9 0x23d247ec0fd0392 0xb2247ac28b0f62 0x23fe10f83250052))) (q (q (w 0x23f245dc8bb0b0d 0x2f42c348fd84ea 0xb8c1e749018a82 0x744481c6d108a6) (w 0x9cc0af49058626 0x57e47e80fd0546 0x16fa07ec0fd0dfd 0x1bfe04082c307be)) (q (w 0x14fa470c28b11c1 0x11ea47ec53707ee 0x38c02a8483017a 0x2bc08a490781ce) (w 0x9cc41c4909815a 0x2436031868c9217 0x23e627988f910b1 0x243e1fa83f70b21))))))))) (q (q (q (q (q (q (q (q (w 0x1692488c0fd11f1 0xfec227491387f6 0x122c1fa848c889f 0x14c4434856c922b) (w 0x25c04048698516 0x16a441184c6922f 0x168c3f1859e9233 0x15040ab859c9237)) (q (w 0x247e16185be923b 0x164c2cd844f0b41 0x113e29f85a90b4a 0x1e62490c6af0b4d) (w 0xfb622c87a507da 0x164a3ccc11f117d 0x16823d2c90f1226 0x1e9421948bf9236))) (q (q (w 0x47c098881c921f 0x244e11981cf0542 0x168248dc1491039 0x15da491c59f07ea) (w 0xfec2ba48cb9196 0x1c2db49258ade 0x1c09649278c8e 0x10ca096c00d0246)) (q (w 0x51415049298fae 0x192a495c2190dbe 0x4740e7837f86fe 0x11be2378472925b) (w 0x123426388f10b09 0x24c61458432925f 0x4f636f813d1031 0x167c2cb82db0f55)))) (q (q (q (w 0x1eae1fa880c85b7 0x203636281290979 0x37c0518687048d 0x1a1e3f5880d02ae) (w 0x4c4499c14d06d9 0x19be08e866e926b 0x22b615982d71159 0xa9249bc3e11269)) (q (w 0x1f21e6c1cb079a 0x212426a402f805e 0x24e614287e280fb 0x15da309c2750c25) (w 0x91a49dc48d00b2 0xa243754247850a 0x24f613f85ae8dd7 0x2102026c28b0099))) (q (q (w 0x4240ac484183f2 0x1fae14287ea82b3 0x209233bc2870ced 0xa1c2e448258782) (w 0x211e12588468b93 0x19e249fc4350809 0xd043d8427d84fa 0x10261fb84088cf3)) (q (w 0xb6a3d8c3b90de1 0xa1404d42db87ee 0x1c9e15d87268137 0x1dea104c2850411) (w 0xa14304433d867a 0x9f621e827c8c13 0xf4a33cc28b0cf1 0x163a3bdc2eb05ca))))) (q (q (q (q (w 0x36216dc5a105b6 0x5f43e34941863e 0x25160d880d29287 0x231a409c1cd1025) (w 0x231e1c0811f0466 0xe56364839506e5 0x25124a3c1b11171 0x8c403b494980aa)) (q (w 0x130c273858080ef 0x24e649c879c9297 0x19724a6c8490a81 0x984273494f8f32) (w 0x14cc19984b492a3 0x13460f384d092a7 0x12824aac4110c81 0x11ca4abc48301e6))) (q (q (w 0x23c4264447381e6 0x2566145848f0b0e 0x122c2c188f10989 0x3b426448f18516) (w 0x257607684c292b7 0x257e135826910b1 0x21624b0c0ed0d89 0x259607e896384e6)) (q (w 0x11ce36380ed08e5 0x2064003801102bd 0x210c3e1401184f2 0x24dc37246c791b2) (w 0x4ac30146e5828a 0x24de0f381128c07 0x15ca4b3c75b0a7d 0x16ae2d5858f077a)))) (q (q (q (w 0x1894134826b0999 0x4d4318880084d7 0x16641db8590899b 0x16741db859492d3) (w 0x25b61de857892d7 0xc3c350835907a1 0x94c01f807105b2 0x212c099820f074a)) (q (w 0x5740d181a50822 0x85c30588390f92 0x226216cc1c50206 0x1fb420e84190666) (w 0x8c415147ed8832 0x62c0b982971073 0x1e2a425c1b7037a 0x236412a84110e2a))) (q (q (w 0x1c560bf8269037a 0x1f22429c26b10a5 0x17c442981c50d46 0x6f40db896290a7) (w 0x236244cc2a70546 0xa8c0de81b704e6 0x9d42fc4963854e 0xa9440b87c08bf3)) (q (w 0x17fa3e0c84b026a 0x20443cd46c78d8e 0x20460e2860b0ce2 0x1e6c3b8c1490ee1) (w 0xedc29b496f8c96 0xedc2bf49718a72 0x1d7411049738afa 0x71409a81a7004e)))))) (q (q (q (q (q (w 0x204413a896e804f 0x103c31281c50c16 0x7642de475d881a 0xddc1f4834d07d6) (w 0x20464ae84a68b7b 0x24c24aec95b0959 0x562498c7a512aa 0x10140a1803703e6)) (q (w 0xd7c1c383890832 0xddc1cf834d07d2 0x143c282850b0a0e 0x1e9428485030a1a) (w 0x5664aa823f1262 0x5621c3c0f30919 0x1f520acc40f0822 0x17cc25f438980ae))) (q (q (w 0xafc2ef85910bae 0x14141f7858c8a0b 0x15d21f7c303057e 0xd7c1a6848b00ae) (w 0x15f2070c37701c2 0x3842b784850712 0xfa41bb840281c3 0x3841afc5990b1a)) (q (w 0x21443d040e187de 0x3842d3859d0b2a 0x1afc2b940e18f4a 0xd341b182bf0606) (w 0x165c2c784c30b02 0x11c070859f0b46 0x66412980b3018e 0x8640518125033a)))) (q (q (q (w 0x1e9408b821b0d0a 0x1e5418140c78ba2 0x3841c4857681c3 0x6740cc8253008e) (w 0x1a1410c846b024a 0x16141a681170eea 0x16842c9859b091a 0x6f414d80c70b4a)) (q (w 0x56415c85d10f4a 0x31e080810301d6 0x1e941af839f0fd9 0x4ac40e435f84aa) (w 0xd7e1af84f306c7 0x4ac10c81d905b5 0x257a16dc35f11b2 0xa8413482db06c6))) (q (q (w 0x56415c8101018e 0x17fc0f78714818f 0xa8c1538269037a 0x5640c682b9018e) (w 0x1e942e88433009a 0x4f2063c411081e 0x1b1a0acc819028a 0x6dc0de818d0ba2)) (q (w 0x14e42de853683df 0xa142a0853d0a76 0x1e942e884330ba2 0x259c2c942b9818e) (w 0x31c2e882b90b4a 0x14ec3ef85368573 0x10cc14285410a7a 0x88c3d280c70ba2))))) (q (q (q (q (w 0xae6063844f0572 0x107216dc52f111d 0x1f0c13a835f92a6 0x7bc150825505b6) (w 0xa142a08539073e 0x14c216dc0c70c4e 0x2dc3f4832d0e72 0xd8e29984b512a6)) (q (w 0xafc1b1827310f5 0x4941bb819d06c2 0x954139835e86c3 0x78c10c83610542) (w 0xe7c15c85d105b6 0x189c14285410a72 0xb6e2e88433018e 0xb6c2ca88430a6d))) (q (q (w 0x15f216dc0c70ba2 0x18921afc6570666 0x9cc3de83618506 0x12fc08082a304aa) (w 0xe7c1fb853706be 0xd8e1fb858d0356 0xe261af8101097d 0x233c4b043ef873e)) (q (w 0xd8c1f782a6889f 0xfdc2ca85370b1a 0xb6e06385d105b6 0x160425380a30cfd) (w 0x70c0f184890436 0x163c1fb853b03de 0xa8c08084c286c7 0x1894141825504c2)))) (q (q (q (w 0x165c2d181ab06c6 0x113a1b1c5d10a76 0x14ec26184a70f6e 0xa9c15082550202) (w 0xae406382db06c6 0x17440f786d485b7 0x7be16d8231018e 0x15f405f808b048d)) (q (w 0x102c2ad84e3082a 0x4340198469088a 0x41c1be877f0716 0xf5406981910032) (w 0x55c2c4855b09c6 0x6612f839f04ba 0x15f43e983270715 0xfdc21580190cc2))) (q (q (w 0x1ef43128157073e 0xfdc2ca85370b1a 0x174410181ab03de 0x8c411182b9018e) (w 0x88c2f1401985b6 0x31c2e8894d05b6 0xcc42485368067 0xe22019c0c70ba2)) (q (w 0xd7c25f408b87ee 0xfdc0458536817f 0x9d405f408b873e 0xe7c04582a50ff6) (w 0xfdc2ca85370b1a 0x8c406380190066 0x212200cc2db0466 0x642c7853b07ee))))))) (q (q (q (q (q (q (w 0x195a00cc0c70ba2 0xe7c29f84c706f2 0xce2d485a10b36 0x226412a81ab06c1) (w 0x14fc08082a3054e 0x217441686248117 0x123408082a50356 0x8cc42c827501fa)) (q (w 0x166c019808b0462 0x31c2e880190a7e 0x14ec22f85368033 0x2124019c0c70a7a) (w 0xb742be408b8f4a 0x22c1d88591097e 0x9844a5408b8066 0xcc045859f0986))) (q (q (w 0x2482019c019081a 0xa142d185950762 0x31c019840d0a82 0xec43ad40338032) (w 0x168c2ca85410b4e 0x2fe08f88968117 0x6f43e1886f0ff5 0xa9c13a827302b2)) (q (w 0xcc08087a50546 0x189c2dd4107818e 0x212429b87c30bf2 0x31c01981010f4a) (w 0x43608382330462 0x16b41d885f90ff5 0x41c1188233021a 0x562083c0330202)))) (q (q (q (w 0xa8c153896304e6 0x1bb2086c0c70202 0x8cc46c81010bf2 0x14ec142810d0462) (w 0x31c3d28033020e 0xba2019c0c70116 0x22e15e83390e36 0xce00c840d0065)) (q (w 0x16842c983b1121d 0xcc063853f050a 0x196a00cc019081a 0x86c10f81250496) (w 0x40c3d788f70146 0xd5c48f80eb0516 0xce4aa80190822 0xcd419b826704c9))) (q (q (w 0xe7c016864f0e9a 0x1b5c150402d87d2 0xe7c0a0802d0356 0xdf401640c787d2) (w 0x9ac15081ab0806 0x125423b8057018e 0x13fc215810307d2 0x142c28184cb09f6)) (q (w 0xcc283808d0962 0x10441ab891f01d6 0x251c247402d8032 0x143c081828b00be) (w 0x247c075802d0af2 0x255400c841106ae 0x16643778582805b 0x10cc1fa89151196))))) (q (q (q (q (w 0x247c14581030067 0x13404640c786ae 0x104401680c7009b 0x188a016c9550032) (w 0x40c14584891166 0x3ac01685730a12 0x642088357123e 0x8cc49a8800805b)) (q (w 0xb409a818b0c62 0xb600c841106ae 0x31e21983f511e1 0x40c3128107876a) (w 0x1e62086c02d0c4e 0xfa41ed41418466 0xa1421585410a7a 0x14f436284c482b3))) (q (q (w 0x22f20f7c43307ea 0x1ac0ac81ef0766 0x13f4051878903b2 0x68c14e878d0432) (w 0xd2c1ab83970c52 0x43409a86310316 0x64016814101d6 0x1edc4318488821b)) (q (w 0xa1407586250206 0x26c40c41598a76 0xa5c14e83330172 0xd5c1cb81a30b02) (w 0x130c0ac81350316 0x50408685a30a76 0xb60758019005a 0x1bfc05783470c2d)))) (q (q (q (w 0x1ebc3f5409b8586 0x3ac08188090136 0xb420786250c4e 0x6f4427409b8032) (w 0x18c410c880107c2 0x242411040b9826a 0xa740c5881707c2 0x26c09a80b90466)) (q (w 0xdba016c019005a 0x4c40a686d90646 0xa8c153817f0cba 0x204c35787ba8137) (w 0xa9c0bf828b0136 0xb4151826912aa 0x43600c841106ae 0xa8c13581cd0135))) (q (q (w 0x10441ab810d054e 0x22e2086c02d0032 0x12d424c88e901da 0xa0c46f819482b3) (w 0x12a407684c4839b 0x247c0e6815883df 0x56631283570c82 0x247c456890d1211)) (q (w 0x23d435781ee848f 0x28c0ac82471156 0x4e40fb88410d0a 0x189c47d8279024a) (w 0x5fc086894f0c4a 0xa8c15382550356 0x22fa086c02d0032 0x13414589550066)))))) (q (q (q (q (q (w 0x10441ab891f021a 0x218447c40338032 0x2554026828b0066 0x4341198231005a) (w 0x56602f80d28067 0x7de3c587d10f86 0xc5a123c1ab0392 0xadc15e425d8c0a)) (q (w 0x97e161891f0c42 0x22aa083c107117d 0x25443e2426584be 0x99e23387bb0f86) (w 0x974109832306e1 0x7241528185003a 0x726119823104ce 0x12b4076805f0fd5))) (q (q (w 0x7242a084c90af2 0x994083838304be 0x8cc01986250c4e 0xce0168019021a) (w 0xb0c37d86210675 0x4364228530820f 0x3b42528159093d 0x12d2086c10d11ea)) (q (w 0x28c083810d039a 0x2244473821b024a 0x6ac0bf827903c6 0xa8c153862704aa) (w 0x436312840d0c82 0xb0c1b882130dfd 0x7263f5880882b3 0x1c5a0e6c4730f5e)))) (q (q (q (w 0x12d424c853301da 0x9943ec80e884cb 0x28c057802f00a6 0x194c0c2801d04ba) (w 0x8cc1188247054a 0x734017c6250c4e 0x8cc313838302b2 0x10342078625021a)) (q (w 0xce01680190066 0x68c126817b0ca5 0x4d442582a7054a 0xb600c802d0066) (w 0x11b422e83f50f61 0xc7c2ec845709ba 0x123c07986228067 0x3140198579095a))) (q (q (w 0x5e426880d50166 0x8cc11881d50302 0xa8c026828b054a 0x244413684110202) (w 0x8c4119804d0516 0xd5c48f81010546 0x1044207895504da 0xb2019c02d0032)) (q (w 0x6c4245404d8202 0x60404540d59272 0x18c40b98275054a 0x3540ca4173909e) (w 0x253c1188173024a 0x22fc31281410516 0x97c3d788ab0516 0xb4019804d0c4a))))) (q (q (q (q (w 0x3cc39440d58032 0x15e4256848f0b0e 0xa2c12f80d50a82 0xcc3128019009a) (w 0xa8c139801081ab 0x2362008c0fd0282 0x4411887bb0f56 0x50414580d501fa)) (q (w 0xcc312802d0032 0x247406e4011809a 0x1b9432e40d58a82 0xe0c0ac40dd854e) (w 0x14c43e6853282b3 0x1e2a0b9c53908f6 0xaf20c2c27501a6 0x2b431880a105d2))) (q (q (w 0x181404541cd8426 0xa940ea8181039a 0x8c43208173030a 0x37411981590f5e) (w 0x22e3128019081a 0x6c424387f30905 0x564045879d11da 0x6420680dd0466)) (q (w 0x6c406a408b8c4a 0x1ebc320808b091e 0x103406e823302b2 0x20b2045c6250032) (w 0x122413a82a50356 0x22c29d859711b2 0x189406e82310466 0x862045c019081a)))) (q (q (q (w 0x2b4139815f0c8e 0x56437f82a3015e 0x7da06ac0fd1026 0xa8c15382730356) (w 0x1aec06940dd81fa 0x1f443f987c482bf 0x1f0c46c84f30f16 0x3f406a80dd0462)) (q (w 0x44206808b1026 0x640198625009a 0x6f44004011805a 0x40442540338466) (w 0xb41ab83970346 0x4d431880330316 0x2422016c0110032 0x8843e0829d102e))) (q (q (w 0xd441f0840f0172 0xcc0c5802d009b 0x6400881350c62 0x34406786608023) (w 0x6c4183862300ea 0x131c14587af091a 0x15dc07581010206 0x654092884e805b)) (q (w 0x123404d81b10466 0x10442cd802d076a 0x15dc286805f0b42 0x216c409895e80eb) (w 0x247c016828b00ea 0x168420883570b36 0x2d4431402d8a1a 0x40408184c7091a)))))))) (q (q (q (q (q (q (q (w 0xb429f828501d6 0x4400c85a90a1a 0x2f407980e480eb 0xa1424680550956) (w 0x16142d4802d0a7e 0x22e00880190a1a 0x26e05e828501c9 0x17c04d80ed0955)) (q (w 0x14fc26381070aee 0x259400880190b0a 0x50403a808b10b6 0x14342d48019005a) (w 0x564017402d8022 0x12340818813021a 0x10342cd853f1292 0x103c008850d0b42))) (q (q (w 0x204c4b28019005a 0x2524246810310b6 0x1034207859b0a7e 0x442d0850d005a) (w 0x212c075869a805b 0x68c29f858500a6 0xd5c41e84110c52 0x159c0198135109e)) (q (w 0x13400c802d0022 0xb409a8033109e 0x4600c80110ace 0x1e9420889290119) (w 0x23fa00cc011013e 0x39c051821b07ba 0x246c1e8402d8f5e 0xbe08f81cf042e)))) (q (q (q (w 0x1892016c3e90059 0xfb2026c09f1252 0xb409e830f03c2 0x28c47886710dbe) (w 0x27c31280eb120e 0xa741908266805b 0x40401682310466 0x443d2804d0206)) (q (w 0x1543f5402d8032 0x40c0168541091e 0x6431280eb0202 0x1361188776805b) (w 0x8c415188470dbd 0x17c41c083cd04ce 0x1d600c802d0022 0x231c247883b0af1))) (q (q (w 0x256c072805500be 0x150426484ad016a 0x1894008809f00ea 0x9cc09e40758032) (w 0x27c47c408b8546 0x184c00c808b0462 0x4401685f100ea 0x22c11887fb077e)) (q (w 0xb42f880750c26 0x6600880190c4a 0x27c24680551169 0x3ac0808103098e) (w 0x20e442c402d8022 0x1d62f8871912be 0x16941df802d12ce 0x4400c85930a1a))))) (q (q (q (q (w 0x206c30787ae8033 0x6ac3c1402d80a6 0x39c05186d88117 0x40c063409b8f3e) (w 0x1b2205cc011013e 0x31e1618793061e 0x6405c884d120a 0x404008841106ae)) (q (w 0x2e6008809f011a 0x33e262881f0a79 0x3461ab80c71099 0xb0c18783950d41) (w 0xf04068886901ab 0xb406783f51062 0x4400c809f0206 0x40405c862501d6))) (q (q (w 0x27c01688b68173 0x2e428681010206 0x2e6008801901d6 0x8c4233877d0f89) (w 0xb204dc09f0136 0x1ccc04d82550e26 0x1f14199872b01da 0x1dc3dd846709e6)) (q (w 0x33a03bc9130e32 0x1dc01684730d5e 0x624329409b813e 0xc64153801d079e) (w 0x39200ec71303a2 0x34406a87b508e6 0x74016809b0782 0x2e404f891300ee)))) (q (q (q (w 0x222203bc0110032 0x206c016834903a2 0x33e04f87e28137 0x1f44161830f0c39) (w 0x1eec27980cf0782 0x244c03b8613009a 0x1de00880190172 0x4403a801d125d)) (q (w 0x184c026885880eb 0x27c046807700ea 0x4400c89130172 0x47c119866e8033) (w 0x206c14e83d080eb 0xe0440487eb0d0e 0x27c08180eb11c2 0x1894206801100ea))) (q (q (w 0x1de0808019081e 0x1fac02a80df08dd 0x256447089071012 0x61c32940b988e6) (w 0x74418c82a7079e 0x27c31280b90e26 0x44207840d00ee 0xc8c11040b98032)) (q (w 0x1ebc0928301019f 0x34c0c880531036 0x95438982a50356 0x2f430487d303b2) (w 0x1f1414281570022 0x184c02687c30f16 0x1f5c03b85f10172 0x64206840f0c4a)))))) (q (q (q (q (q (w 0xb40e440778022 0x27c07586250206 0x11cc0e440b98202 0x1034496801d005a) (w 0x7604f80b90c4a 0x2f40ab815f0fa5 0x1e2c09187c50136 0x74309804d0f86)) (q (w 0x103c49686250172 0x4400c840d00ee 0x761dc856e8033 0xa64321824b10c9) (w 0x4400c81c505b2 0x1dc38c885280ef 0x1de00c818d0022 0x1bd205cc96d0b29))) (q (q (w 0x69443f823100a6 0x104c19083930f92 0x71403a863b013e 0x3ac03b80110032) (w 0x34611980be813f 0x104c1d1890b0f91 0x1dc068863b013e 0x27e0088019038a)) (q (w 0x18ec04f873f10a5 0x7140c6807701a2 0xd3a03bc0110032 0x1e1c1d288370426) (w 0x1034207875d12de 0x640e2818d00ee 0x1e9c03840778022 0x1cc204fc83d0f26)))) (q (q (q (w 0x44403880d1863a 0xa9403d809f004e 0x1f244a1817b079e 0x205c01988010462) (w 0x4d40d18631034e 0x4400c81c500ee 0xacc03783028023 0x6600482b1001e)) (q (w 0x9e29d83b10a6d 0x1f1a019c1e70d09 0xec42c9407782ba 0x4ac40b409f8b42) (w 0x3760f5868481ab 0x94a06fc0610885 0x2b42db40fd84e2 0x60c1d6410783ce))) (q (q (w 0x1ac0d2835505fe 0x1152086c16905ae 0x116209ec45d0762 0x15b20a0c221012e) (w 0x11420acc5310b62 0x19cc3e9415f815a 0x5ee20787a482e7 0x26409581fb0479)) (q (w 0x7ac18e80dd0442 0xc2c0284181815a 0x15241db854a80a3 0x616024872e8307) (w 0xb220c3c0610ed1 0x70406a4189863e 0xbf4171869281ab 0x4ac0d141918dee))))) (q (q (q (q (w 0xef429841b18382 0x25c04941c98a6e 0x7600e858c8127 0x741db83bd0ae1) (w 0x7361a683d8803b 0x75619f83410ad9 0x1da0fbc13308c5 0x1de0d381a90296)) (q (w 0x249c050827505d1 0x1b72026c101009a 0xaf2123c0090196 0x1f6432a425d8012) (w 0x15fc29984bd0b0e 0xcfc2be425f867e 0x8cc026825e84cb 0x9741798005043e))) (q (q (w 0xcfc2c3404d815e 0x9ae011827a84cf 0x1360578695009a 0xcfc2c089571051) (w 0x8f40a7802b00ce 0x88410f81e30446 0x9ac34580af05e6 0xae0578695009a)) (q (w 0x1a54015806d04f5 0x1a5418f840f015e 0xae05781d5000a 0x1362c085e30b0d) (w 0x19e002831f0d29 0x91a0a7c0051281 0xac12e81d505a6 0x19e03381d48057)))) (q (q (q (w 0xc540ea82c50321 0x19c206802b04ba 0xf7c1b9402b815e 0x4e42ec82c7063e) (w 0x1382015c0050056 0xcfc2c04067867e 0x14cc4a484828273 0x91e19f857f0a02)) (q (w 0x97619180cb05f9 0xaf2123c103048d 0x19c00783230bb6 0x32c0ea802b015a) (w 0x2b40ea8067001e 0xce412f426b8056 0x1ae409c82470692 0x3740fe83e4848f))) (q (q (w 0x97e0f5831d01bb 0x1a2c117833f0099 0x1c4417f806b048e 0x19c1a782d50c6a) (w 0x103c206835304be 0x181401582650196 0x160a026c1d504d6 0xcfc2bf4247867e)) (q (w 0xac415982fc84d7 0x3c009806684f7 0x108c3a182668507 0x9941bb82470852) (w 0x13631a8139009a 0xa5e34982eb09d9 0x103c0f18075124d 0xbe119802e8533))))))) (q (q (q (q (q (q (w 0x16dc14c8413022e 0x1e6c12f802e8533 0xa6403581c500ce 0xe841a983a50202) (w 0x97417f82eb0692 0xaf4187869305c6 0xbe0158283009a 0x18c12fc0db0209)) (q (w 0x19c13b80a10d96 0xac20781eb03c6 0xfa43d640678692 0x99c0ec8067048e) (w 0x4ac0ce879a80cf 0xbc03385b70442 0xbbc13582ff04ba 0xe841d282eb05c6))) (q (q (w 0xc3c15e86350d26 0xac1418265009a 0x1aa4298402f83aa 0x136a026c56d0976) (w 0x19e1ab81151212 0x2864818079018d 0x16fc38f8793026a 0xaf430c873b00ce)) (q (w 0xb0c18082b30086 0xbe017802b08a6 0x752021c8d50099 0xa0c15e402f805e) (w 0xbc0ea83090056 0xbe37387988057 0x822026c1c512dd 0x1d241e740678152)))) (q (q (q (w 0x1e4c2e086d105c6 0xcfc28d40c788a6 0x19d438842098056 0xfa410484290846) (w 0x1d92123c2470c6a 0xac43b1425d8566 0x97422986a10d26 0x97612e845284ef)) (q (w 0x99a14cc33f0a65 0x241414247848e 0x1a2c0e286168507 0x3641e7870b00f2) (w 0x31c2e082e307be 0xac21884530586 0xa0c15e824703aa 0x82431a87110452))) (q (q (w 0x1ae2015c34901d6 0x14c104826b085a 0x1361328299009a 0xbfc02686690d15) (w 0xac34984eb074a 0x1c4414182bd03aa 0xa641a480eb0c6a 0xae1238267081e)) (q (w 0xb0c2df82cd0d69 0x1784132404d88a6 0xac09c804d018f 0x8a413581d504ce) (w 0x32c10486350e22 0x31a015c28303aa 0xaa026c4530452 0xaf2015c247081a))))) (q (q (q (q (w 0xb8436840c78ace 0xc3c14b80d988a6 0x1a4a132c1d50056 0x99e17082eb08a6) (w 0x75430c804d0e21 0x99409c86350412 0xae01583430056 0xae015840d048d)) (q (w 0x34a026c0591289 0x1ecc3e940d380a6 0x7560b2876c8273 0xa9c152823b0ca5) (w 0x91e1fc85208413 0x144a132c02b0865 0x10d42d1426b8cda 0xcf42c342838876))) (q (q (w 0x165a14bc59d0af2 0xf3a14cc8a30766 0x1fa425a42b9906e 0x14cc29885390a82) (w 0xb5e015880c858b 0x161a16cc02b0fd5 0x1fdc27042db8fee 0xb76057846d09ba)) (q (w 0xbce21a84370b41 0x15ca18bc02b0022 0x1aa2021c043086e 0x204425284a1073e) (w 0x15c241431f81da 0x56401585b101ce 0x15c24741598056 0x30601580c08643)))) (q (q (q (w 0x17a2191c5d50a8d 0xcc43fb4327850a 0x127c1178326866b 0x15e42a284390aee) (w 0x6ac1918586864f 0x16742ea854a8647 0x22240d583230fee 0x103419383310686)) (q (w 0xe7c32b84bc8647 0x161c2c087590c1a 0x180219ac331066a 0x1fc1688181003e) (w 0x55405185210352 0x20344428625090e 0x14c02f80570fa6 0xb6417680c90982))) (q (q (w 0xaf43ac87d904b6 0xcd42ce854b094a 0x103c2068343068a 0x7e19383230056) (w 0x1d6424f80f90975 0x3c425e407f8a8a 0x3b424d40c98fee 0x3c426040f9896e)) (q (w 0xcc43ac80f90192 0x3d4248407f80fe 0x103403f801e8193 0x1fe4718432803f) (w 0x1fa021c0430af1 0x1fe01582f3050a 0x1faa0c0c02b1085 0x7141c086150136)))))) (q (q (q (q (q (w 0x1b044448759039e 0xa142068343068a 0x1fa04dc02b003e 0xa6418b87d9067a) (w 0x16c2168c2db00ff 0x129418b85210152 0x10c168859d0afe 0xcc43ac802b050a)) (q (w 0x7c207840d0136 0x1d640e884728137 0x1302168c3431112 0x2574179807f063e) (w 0xb4419887590086 0x103c206801f0136 0x10e123859a803f 0x103400f87590589))) (q (q (w 0x3d42a1401f881e 0x4c00782dc80ff 0x17dc1fc807c8137 0x31c1dc84350136) (w 0x15ac2af86050a5e 0x3c00982bb0aaa 0x1034207801f0012 0x4a200fc02b0662)) (q (w 0x21b41e7407d8152 0x15141dc854a8137 0x15fc1dc856c848f 0x71c09a82b8858b) (w 0x15141de854885a3 0x15441fb854885b7 0x228c14c857085bb 0xc5e01588488533)))) (q (q (q (w 0x13c218fc6230919 0xbb404140918122 0x1ea4247408385ca 0xa0e14185a885cb) (w 0x1892064c0f10191 0xbb6015823f112a 0x38a191c7230f19 0xac35b40e38056)) (q (w 0xcd605480e2864f 0x18342d4843d0aa5 0x32606480f8866f 0x128207cc89d0af1) (w 0xbcc141433f845e 0xbce08e837e8507 0x3921a0c1370ec1 0xac19440e58056))) (q (q (w 0xb1c09b83728653 0xd0e0b28110858f 0x11ea1a2c0f70c45 0xac375435580ae) (w 0xcd605b833486bf 0x1b3a1b0c05f01c9 0xac2f243638056 0xfe41fe85a486df)) (q (w 0x14941fa852686f3 0xee42cd437d86f2 0xee42ce437f8aee 0x2b408843898af2) (w 0x39a1cac2210eea 0xac07440e78056 0xcb6015832c81d3 0xbd2197c02b065d))))) (q (q (q (q (w 0xac17b42f58056 0xe9601585b485ef 0x1b121d6c02b0fc5 0xac41543cd8056) (w 0x236015808c87b7 0x209a1eec02b0e01 0xac25743df8056 0xfbe015888487db)) (q (w 0x1ee2205c02b0de1 0xac36644158056 0x10a601584648847 0x22fa216c02b0b71) (w 0xac48344318056 0x10e601588528867 0x16ca008c02b0021 0xedc132402b8042))) (q (q (w 0xb36166832c887b 0x1bf2221c0b501c9 0x1acc1e94445859e 0x39a1e9c11d0296) (w 0x8c09f444f8146 0x68c44081a48047 0x38c094804e827f 0x114602a80e6809f)) (q (w 0x15ca21bc4370b4d 0xafc17b445f8846 0x119607980e688c7 0x2dc1af446980ae) (w 0x6ac400808c86bf 0x14c073446f8446 0x17b4237829088ef 0x14c1d2446f8526)))) (q (q (q (w 0x191426244858c52 0x28c1b144878b4e 0x3ee07d893c86c7 0xd5a24ac0f70b5d) (w 0x45c0a586e70c06 0x4d43c682210d32 0x115c0b28484895f 0x12bc05180af015a)) (q (w 0x12a41178495011a 0x3dc3d285a50856 0x149420f80110a9e 0x22a222bc91506f2) (w 0x2c040823d00e2 0x11640a081f5000a 0x50609a878d0442 0x1e940a0893d0a15))) (q (q (w 0x153c254822f01ee 0xde4292841f0022 0x160a0a0c9150b4a 0x14f40a080a30252) (w 0x153c48a80f708ae 0xde4292841f0022 0x10ac38284868283 0x442a7822f01ea)) (q (w 0xde429285a5083e 0x12a40a08563057a 0x18e03183008283 0x1a321bcc0a30749) (w 0x52c05f44578092 0x6c0a18440817f 0x6540c98085006a 0xa4c0f980e701ca)))))))))) (q (q (q (w 0xed4132401b852a 0x50e0a08264810b 0x15d40c9c3c104c9 0x3a605e80e883e7) (w 0x1d2a220c8890691 0x5040f944858ac6 0x1214079848a83e7 0x160a0f7c1ef0952)) (q (w 0xecc1324485817a 0xbe224ac575090f 0x7342a544cb80be 0x264208854f0636) (w 0x10ac0fd8551081e 0xa1429585cf03ce 0x15240958553047a 0x4cc0878033026a))) (q (q (w 0x14ac2e785430c5e 0x41438f4099850a 0xaf406582670fca 0x10241bb854d0a86) (w 0x152421283810592 0x25411180c3026a 0xcc09585510132 0x150c3178133021e)) (w 0x266142852b0b9e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(6,98967590600843),(8,12953510016),(10,657604719695413264),(12,113812541128848),(13,174242850776866923984185120144642984378382),(14,128658297176175),(15,16309264590),(17,1035927981128999055),(19,1080990366889271354),(21,824254950485975175),(22,1085494513453359119),(23,8929264587446643253417),(25,102816686727315),(29,544755279439118145865691332752),(33,128655075237994),(38,4169446089253156413457),(39,6862891406993763074070),(40,72845492303143909704466573),(49,936862535235281035),(51,517946396499173401),(58,8892199940522950074524),(59,6899915548466227757198),(62,409860005374984217),(63,107215268880409),(64,127007687565462),(65,8597178146578054250641),(66,576525631073271855),(69,6530899563708252807182),(70,11677450286),(72,102266997989527),(73,116010826260627),(76,7084301907914872324159),(77,72846488431801645016768544),(79,131956831354991),(80,4888640140242243078068625531478159),(92,126457662636143),(95,8929061901823307538601),(96,7084369449812775927870),(99,1671288),(100,12886179873),(101,14027448514),(103,109413689344166),(104,1094501716937072787),(105,644073574545883183),(106,1085468127255666827),(108,1053969321230467279),(110,8966135548799631114387),(111,1058442681200550027),(112,512568232257444774751155011622),(113,34087008157718),(114,34087008157710),(115,34087008124942),(116,409861654910779406),(124,927827290380312637),(125,4722659247634904195089),(126,6899884019420209848474),(131,8486344547653704114310),(133,11289920813158069854226),(134,8855495627750747005067),(135,873790146729820294),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(139,842273747646120104),(140,4929100957977402469016370397888576),(141,873797843311214726),(145,107214464712872),(148,50031738748950),(150,98967590600871),(156,7600761162795185561642),(157,8523413684433464967302),(158,8855473063568490938479),(159,8597218666330316988586),(160,16241320050),(161,1089941486219149374),(167,16241516679),(169,1049465169229701254),(172,62266542547501257612066838),(173,2150183021712667094620374800023562),(175,102816619479187),(181,1053944579064430763),(182,1053937981860438154),(183,1053944578930204810),(184,1053944579064422538),(185,70729023419943536560660506),(187,12214837311),(189,15436570743),(192,563014832191553595),(193,1053968769527701568),(194,114363102224523),(195,1085463728873414795),(196,8929260072849483382918),(197,8855477611151603654824),(199,4612095881731566329888),(200,8892384612298606108870),(201,576525628791570479),(216,1085468127255675049),(228,1035941176476033082),(234,69520134529876093897367686),(238,562985691509096496),(246,837769598330101906),(247,16241279009),(248,1089973376486105234),(249,8929151943575056400431),(251,70729798237272470224715911),(254,2007225),(260,7121280982049948434588),(267,1085473625686335657),(283,12886417590),(285,12416630957),(288,32989308665898),(289,32989308665882),(290,30409133081966396258690910418658131982),(291,1053955575388168256),(299,4722659249284574347289),(300,85766269542459),(302,129208120115407),(303,544751652661609759083127242892),(306,70376663924798),(309,105565330604089),(315,132506923434191),(317,13960339651),(318,544971292731113504),(321,1966209),(327,2596457950851632014190546398969904),(331,1053955570824609818),(332,131957100494959),(340,1837524727892598790),(348,72846414644858892733243558),(352,269902967976462551764787347462),(354,128656685785178),(355,127008761045127),(356,1035943376841785478),(358,111606604980250),(360,596757829619333361351267836049),(363,85765866651670),(364,85765866651662),(365,1035941176878686272),(366,126456723071040),(367,8634008583232654786698),(370,5313220789615225954336),(372,923341288442667156),(374,783676368243613728),(377,1085496168560328873),(378,495439944778072078),(379,495439944778039310),(380,495439394686681102),(390,114912858226833),(395,70376663924795),(399,5313202768618505633818),(400,79173159346191),(401,4685689757393953524971057977983008),(403,32437740716054),(404,50583642456138),(405,68725584314397),(406,50583642390554),(407,50033282596890),(410,3357586674830752849945),(411,1572993),(414,481935743771074586),(415,66526493810745),(416,1040428282691068039),(417,7158178969948368552070),(418,355820108851134481),(423,1671318),(425,15705358563),(426,837748700830187535),(427,16242262243),(428,15637995687),(429,1080992567255072880),(431,50031470288921),(432,355818458577109018),(433,680086978804580369),(439,279253415614423054),(444,83017490235406),(445,7121289990348647784615),(446,16241836151),(447,128656685858927),(451,79172890533913),(452,128656685891695),(454,481939042305957930),(458,58639654561377445085495434),(466,35736275566606),(467,4612194984015260246045),(470,563016481593212990),(486,32437740740630),(489,72846414752964527391187113),(492,4612231018861204095058),(493,563016481794539582),(494,414381199000559645),(495,563014832191529022),(499,16242204859),(501,4280162597888548397106),(502,576523981403512894),(503,32439284244505),(511,15436529783),(512,111606604980283),(515,123615100178949695544115210),(517,563014832191553598),(522,62266764043539230660755478),(525,4612231017210392879133),(529,355818457570394129),(532,576527280139722814),(534,576525631073607742),(536,1090003058736087102),(537,6862837347854309392406),(539,133049564938353),(540,8892199938872944361518),(542,576525630670954558),(544,1085481872426139808),(545,279255614637711374),(546,4612167953620597694493),(547,6899906541816393212043),(548,101716571013289),(550,8560329705972183711912),(551,83017288908814),(552,279249017567887377),(553,127007553347786),(554,1035908187906162790),(555,1040445324852838539),(556,8929061901822569136274),(558,1080944184179867760),(559,72543149739873364091256849),(560,869298093987963025),(561,896276804355612686),(562,279236922268852238),(563,810742502202245148),(564,355818457100632081),(565,80273610948728),(566,1053922586415644778),(567,4685716994491857718273126477299744),(569,10470162465),(570,932341891634380939),(571,78619242397718),(578,133048557854747),(579,576525631073411134),(585,80273610948632),(586,73147612721769064545787966),(599,73148535347241063957258390),(613,495439394686681135),(614,1040432681274704047),(618,837749804301860922),(620,864771402066083904),(622,927821796849270862),(624,80273610948698),(626,833266547787374655),(627,4612231017210325729309),(629,1085496168493482187),(633,98967590600828),(635,12214722614),(638,101167351849095),(725,131956832059503),(726,131956831797359),(731,8486326530506415587462),(735,131956899332294),(736,15503843470),(737,113812742619278),(738,1058448728514674830),(739,33249260347934903160397866),(740,4464621008333423632416),(741,101167351095319),(742,6936818046012461760659),(743,12886392895),(744,131957100691567),(745,409861654910861326),(746,562985691509030944),(748,127007687368839),(750,545000429789265945),(755,37783396492999086156800060),(757,1044962122311065775),(759,8117409665079062012051),(760,1085473625350676640),(762,113261912449102),(763,819735405792378934),(764,869290946961080477),(765,1040432131183337622),(766,531455546046693398),(768,824241204979908742),(770,1597590),(771,133053792837696),(773,1085473625686343855),(776,114907287519310),(777,1085473624679514269),(779,7674777888649368436870),(780,1810635),(781,121509995208902),(782,114363102445728),(783,1044962120432017583),(785,355818457570426897),(788,1040432130981970062),(789,1053928081825734717),(790,927847088032440384),(791,12886327359),(792,15503745190),(793,1085481321395232934),(795,932347939015483531),(796,495422350444249102),(798,1089999766509469807),(799,869295345141883022),(800,131957100232815),(801,7121294495597609738408),(802,4611978786491785805853),(803,98968060395688),(804,517946946456313882),(805,1085496168627437740),(806,8892384587557446713513),(808,4353954082180724908087),(812,8596759265629327753272),(815,4243246592293017018410),(817,6494042121949904592922),(818,8633913992245169733770),(819,433330398336668531378723717152),(821,433330399222112246916782161952),(827,463901001410535438),(828,43433863675926),(829,1058448728581857422),(830,531455546046693401),(832,103915594293390),(833,932341341543014539),(836,824254950418858126),(838,127007486197902),(839,7084252354570109820987),(840,1040432681274720431),(841,132506990723280),(843,132506990534832),(844,12886417581),(845,50031738748942),(846,8892384582609375928487),(847,33248374904215516744073233),(848,132505044336838),(849,106115020226720),(850,1094477526070509718),(851,106115221528736),(852,4722929492202801815581),(853,562985691509047322),(854,120960037953681),(856,4464404833902378024992),(857,130307833176236),(862,16174948546),(865,4722897966455654572094),(868,7674777888649368625296),(869,114363102093451),(873,1085494518957400233),(877,3357663239872708845585),(880,4722911478904609529918),(881,824256049930616982),(883,1040455771153162409),(884,98967926169768),(889,4464404833902377828377),(891,1053956675907190982),(892,1085496168627699915),(893,120960172171409),(894,562999986166915101),(897,132505916383377),(899,1053937981860438159),(900,1085497266461483177),(901,596758433233301061579059953696),(902,1085495068377874626),(903,7158129430352400441490),(905,1085473625686147217),(908,1085473625619144864),(910,1085495067505336465),(911,132505916686496),(912,481935193277063182),(914,14832771266),(915,132506923630797),(918,127558852821199),(922,819750800968704143),(923,114363102478351),(925,1058460275534569670),(926,132505178595522),(928,1085481872359006368),(930,1044962120431968425),(931,127007485812883),(932,100067437764751),(933,13020405905),(935,16108036273),(936,1053955574717079606),(937,113812809629815),(938,12214345785),(939,13892698247),(940,14832648349),(943,8744810647614234648774),(945,132507057873090),(947,932356186829086859),(948,1085463728873414798),(949,1085463728604979342),(950,8486322025257252274310),(951,1044962122311000233),(952,70730757467960454830981289),(953,1085496716772638891),(954,100617260753031),(956,1040428282691272873),(957,1085495068377850032),(960,114363102011527),(962,58639691477378641496760458),(964,873796744135131270),(966,1040432681274695830),(967,6161743979463571816470),(968,7158124910807975280774),(969,127008761307302),(971,8523413689381267292294),(973,8892384612296458338472),(975,1085473625619234989),(977,6530723931569323991072),(978,16242229367),(979,127008760782983),(980,409871000759697425),(989,1089970077414260850),(991,58640023505268317957251218),(995,98967590625448),(996,810744701695393960),(997,12483739711),(999,864790096045736000),(1001,32989308600346),(1002,34156102417216049057505294),(1003,128658296397871),(1004,10469466139),(1005,864749957629435968),(1006,6862977020473640075402),(1008,833262149740863630),(1011,8966153560996902494342),(1012,563008783400951837),(1015,842268799374024842),(1016,851283146326794409),(1018,4058770143805837008938),(1020,810742502202146832),(1022,1040455770549117063),(1023,1044962120163614886),(1025,7158165463547868733606),(1026,6789226075725338370219),(1027,1053944579802652841),(1029,16108036281),(1031,113813010899089),(1032,131951865233441),(1034,1053910488633172043),(1035,96768768655499),(1036,8929061902373466046630),(1038,8929075413172348158118),(1040,120960172179616),(1041,68723436568605),(1042,355820107844632593),(1044,508942495779250208),(1047,73146875099735434166681735),(1049,869298094390771885),(1050,128106460790951),(1051,8744810635517526139046),(1052,869298094457921696),(1054,16242204843),(1055,4612231017210392829981),(1062,128656685785135),(1063,1080990919329906854),(1066,869298093920878737),(1067,480375143361745342276480090246),(1068,98967590600824),(1071,85772310077578),(1072,869297544030847121),(1075,1058442681200779430),(1077,78621188775968),(1078,797205857883873312),(1080,797205857883873336),(1081,562985691509096480),(1082,132506990280849),(1083,4612230989720387510304),(1084,96768768655375),(1086,94012271190042),(1087,1085473625216540847),(1089,4169256928722756698144),(1091,833234654902837280),(1092,1085489020191391920),(1093,4058639514674678546470),(1094,132506722099376),(1096,103916131229862),(1097,562985691508981786),(1101,66497856824778177679360139),(1103,932341341542989959),(1104,131948845293658),(1106,1491007),(1107,126457662529583),(1109,131955220668463),(1111,58034195135515952389816334),(1112,1080949679992610877),(1113,131951865233435),(1117,102262903144462),(1120,100066028085276),(1121,837769592356388891),(1122,481920898216353809),(1124,8053547035),(1125,133054732361806),(1126,49482385825851),(1127,6789226010846232264727),(1128,8634004053787322966044),(1129,8634098644228005576842),(1131,927841584031473721),(1132,1080962878159519856),(1133,1085496168627544240),(1134,126456051982451),(1137,12214788186),(1138,12214829175),(1140,927843781712404495),(1141,1053968764628787306),(1143,102266796171322),(1145,131949382205495),(1150,126456320417850),(1152,12483264539),(1153,8892384612848361922736),(1156,124806851911818),(1163,1040445325389774995),(1164,85769960513586),(1167,131956899332303),(1169,133057014063216),(1170,1089997567486255182),(1173,69520355917831526730317998),(1177,1040455770616176806),(1178,1040455771018895529),(1179,7158178974346951868550),(1181,927820696128970767),(1183,4612231018861271253048),(1185,130304208887976),(1192,4612231017210325721117),(1193,837755300987248698),(1199,869298644482064504),(1204,1089999768120082543),(1205,128658296504431),(1208,1053968769125048378),(1209,128658296397914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577354,get4 s2577354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0a082c0f30935 0xc1c17b41cd85be 0xa14208852a84cf 0xc1c3ed82f485bf) (w 0xbd217bc47d05eb 0x10bc0df847d00ae 0x6c42a686830a8a 0x173c142852b02ca)) (q (w 0x18417b43078c5e 0x152c18381a100a6 0x6c42a2854d05be 0x2bc26c81650d06) (w 0x10bc0958033043e 0x173c31782850a56 0x12dc3f485528343 0xc1e3f484b685ef))) (q (q (w 0xdde142852b018a 0x1a043e7844705ed 0x173c0d4821504a6 0x18bc142852b02ca) (w 0x6ec3ea854c85ef 0x9c412982150346 0x1fa425b84470f9e 0xbdc029806108fa)) (q (w 0x173c2a9854706ee 0xa1429581650342 0x3f43e742f78c5e 0xa142958447018a) (w 0xdde208854a81fb 0xbde142852b05ee 0x173c17b878d0311 0x18bc005800305e2)))) (q (q (q (w 0xbde142852b081e 0x14ac099803309b1 0xbdc2e7862f050a 0x111e05784d88813) (w 0x173c142852b0066 0x87a17bc2f709a3 0xbde2e782f70812 0x1542204c19f0399)) (q (w 0x154c2a7854d0bce 0x11c12944db84aa 0x10bc21584db01c2 0xd3409282850a56) (w 0x1b2a26dc5490a9e 0x152c20784db061e 0x173c31482150822 0x14ac0b2806b0352))) (q (q (w 0x1514268862f050a 0x14402544e385ee 0x6ec27182cd05fe 0x2dc19984db030e) (w 0x10442a5840f0a8e 0x85407e8553096e 0x18dc03581a90c52 0xa1429584d102ca)) (q (w 0x15140d085cf0c5e 0xfa41f5404b85ee 0x10442a585530aa2 0x103c2a7821b03b2) (w 0x173c025878d0a92 0x12e31782850a56 0x1462a384e7096d 0x2662e780990441))))) (q (q (q (q (w 0x2640ef820f00ed 0x14ac31785cf0096 0x79c089814f050a 0x14ac2a1809903d2) (w 0x62204cc5cf050a 0x173c142852b095e 0x18bc035800b0006 0xa14295840f0132)) (q (w 0x1fa407085448227 0x94c2a78047069a 0x10bc2158681081e 0x12dc09286290a92) (w 0x6a4107855301fa 0x12c08987e10b9e 0xa14295809902ca 0x3840c441878c5e))) (q (q (w 0x94c2a78047069a 0x61c00681f9081e 0xc217842b0a8e 0x49431485490016) (w 0x1f842e781a9041e 0x2640b2804b0226 0xddc31782850a56 0x1f3a04cc2850a56)) (q (w 0x1fa42a240e182fe 0x18bc07e806b096e 0x173c04c82110aa6 0x7e407040fd8096) (w 0x3f426c808f04a6 0x13940d481a30a8e 0x18bc142852b0056 0x173c04c82110426)))) (q (q (q (w 0x38616f854b0096 0x38407ec1650729 0x18bc142852b0a86 0x173c04c82110426) (w 0xd2c1c6404b8096 0x38609a83728133 0xcba089c0290399 0x1c42b4187859e)) (q (w 0x1d541354007801a 0x3c00980148313 0x686140804a802b 0x14ca107c33704c9) (w 0x1512027c2d7009e 0x684107421b91ae 0xb36231837084d7 0xb5e09789330ef1))) (q (q (w 0x8e0d280230345 0x1ac216fc3b904c9 0x1d2418042f7844e 0xdde1df85c6869b) (w 0xfae138826f0f91 0xcf20a5c14b0dd1 0xa34107433d8666 0x118e30c82fe841f)) (q (w 0x12be17f86190691 0x165a268c6a7066d 0x31422e44db87da 0xa0c26d44e38186) (w 0x4d42cf858f0822 0xdec2e644db881e 0x109400881a086f7 0x87c26dc4db09cb)))))) (q (q (q (q (q (w 0x11240bf88d8843f 0xa52276c1f90346 0x1efc244854d01ee 0x6a40d180610356) (w 0x77c111800b0ac2 0x136c0b2821f0442 0x42278c4e50506 0x139433544fb8506)) (q (w 0x122407b8223066e 0x77c26d807700ca 0x13c40f3845d043e 0x99227fc4fb0a9a) (w 0x1b427f81670532 0x11740ef84e500ee 0x13ec19b84f103ce 0x136c3528923043e))) (q (q (w 0x13c63d38628843f 0x87e26d821f0441 0x684051847700ed 0x8cc2a684a701ea) (w 0x136e46c821f0426 0x205c0d4806103ad 0xe540d444ff82ca 0x87c10882130ac2)) (q (w 0x840af845c8a03 0x87c10984ff0a02 0x136e26d8231023e 0x94c271803f10bd) (w 0x84c03b84ed0056 0x574090821f0422 0x3c4071407789b6 0x130c108c54d0342)))) (q (q (q (w 0x85412980b309c6 0x87c01580a30352 0x68407b84228427 0x1ac03085730912) (w 0x28c2e6845d0426 0x153410f802b00ee 0x130c45982108057 0x84610f80a307d6)) (q (w 0x236413784e70985 0x864095821102fe 0x160401582550496 0x168c14180110b3e) (w 0xae2d08077081e 0x1dc34885d104c9 0x68419b824902ce 0x18fc003412b8056))) (q (q (w 0x5742b0812b04d2 0x4ae015840f1246 0x4ac0cf819b1005 0x4ae01580770ac2) (w 0x59403b819f0f09 0x9aa108c21f0ac2 0x45c3df89350ba2 0x69c10c81e703be)) (q (w 0xd5c491856102ba 0x8440b38077081e 0xdec13542118056 0x4d409985d108ba) (w 0x248c0b2812b0422 0xac0b38077081e 0x2b4057845c8057 0x167419984c080ef))))) (q (q (q (q (w 0x14fc113852a8257 0x160405e853a8423 0x8561fe83168427 0x87e23882290919) (w 0x1252124c1c10ef1 0xeec18b426b8282 0xfae31e826486f7 0x222224ac4350b49)) (q (w 0xa2c07344db8e4a 0x139e0dd864689c7 0x13b60ef81b10346 0x9fc02544ff82ca) (w 0x140e14583608a03 0x14162a688b10525 0x141e2a084430991 0x992284c3f70859))) (q (q (w 0x9ec2aa450d8f4a 0x40c0e182a68a1f 0x139627288a48ab7 0x15be15882b30605) (w 0x110a283c0550a0d 0x14fc24684c700aa 0x40408180eb086a 0x1624283848e8b13)) (q (w 0x141e07581030202 0x162611888910545 0x2164279c43509e5 0x22240e585890b1b) (w 0xc3c28785070692 0x141e00884fb09ca 0x14c17f83910df1 0x1b241ac83cb032a)))) (q (q (q (w 0x49404681ab03a2 0x163e008830f0842 0xbf417183910ded 0x163c44683cf06b2) (w 0x13940468507061e 0x12542d342fd89f6 0x1d408085f08723 0x15da17ec4fb05fa)) (q (w 0x15e40088495886a 0x38a17ec2fd0a0f 0xe8c0c8458f919e 0x18cc1e78359026a) (w 0x8cc3e4830f111a 0x22321acc1c50462 0x133408080750702 0x7142838359054e))) (q (q (w 0x257a03ac4fb05fa 0x18e217ec26909e6 0x8644958125005a 0x163415081df0356) (w 0x443cf842105fa 0x73c34e881c805b 0x1044016811f042e 0x1e7c08184e5011a)) (q (w 0x6c2016c4fb00ea 0xb430582fd049a 0x4427d80750f3e 0xe8c4818380805b) (w 0xa74187888d0d2e 0x4411982310b1a 0xb627d802d0a0e 0x1c642c682fd1071))))))) (q (q (q (q (q (q (w 0x1d4008802d0be2 0xb603a840f09f6 0x185a03ac4e504c9 0x14083406380c6) (w 0x47e1438376820f 0x110a0efc3c10995 0xecc1334217850a 0x8ce14584328463)) (q (w 0xf4a133c30f04ed 0xa2c228427782a2 0x1e0918006850f 0x18a084c10902b5) (w 0x10fc23740638006 0x56e19b85048247 0x302145c04b0829 0x12c45740c1866e))) (q (q (w 0xc8e1428322853b 0x91200dc2810035 0xbf419b424584fe 0xa0621d850884ff) (w 0x21e2060c04b0181 0xc343c042fd8356 0x166c3f48584861b 0x16121acc5a9098e)) (q (w 0xdde263848d0db6 0x161c26486db091d 0x3ac0168377086a 0x4421281030202) (w 0x161421a858686ef 0x123c21a848c87a7 0xa0c3408438882b 0x15c046841510aa)))) (q (q (q (w 0x14c1bb802d00be 0x1502219c011084a 0xcea21fc53f086a 0xddc3098741062a) (w 0xc5421a80c68677 0x31e1bb80110e82 0xcec063856b0e3d 0x22c2c440c786ee)) (q (w 0x44212858d0d46 0x10e41e085f10866 0x13ec0168377018e 0xb614281588023) (w 0x322045c29d0a8d 0x174a063c0eb01ae 0x15e42c3854100be 0x1264117853e81af))) (q (q (w 0xa761fc826482b3 0xc562b680bd0a61 0x1b8a0c3c0bd030d 0xfc0664145828a) (w 0xcee03e849e819b 0xdde002800b00e1 0x19e2219c8150b0d 0x84428844398152)) (q (w 0x68400887ca8423 0x146419d85308887 0x1ea4295433b8ada 0x11be2a3854508fa) (w 0x15ca265c07d0a75 0x98c2a044f380be 0x36a12cc259096a 0x139a01cc039019a))))) (q (q (q (q (w 0xef42c940cd8382 0xec42a442638aee 0xec42ca44e78a9a 0x1c9438644fb8b46) (w 0xd40ba81088a0b 0x37201ac2430482 0x7ac18e80d106a6 0x5d632c83d081bb)) (q (w 0x14e2120c1890e15 0x12d2283c53b075e 0x1f6429980b7017a 0x1526111858e8a13) (w 0x146a027c443009d 0x3c426144439186 0x234161861e81e3 0x16261d883b5097e))) (q (q (w 0x1c7a2c7c7e70f49 0x41423e459781d6 0x3d407b8470820b 0x2f41974105820a) (w 0x6b402a801a8b5f 0x16c6002882e835b 0x7520fbc00303ed 0x12fa0eac00300d6)) (q (w 0xed41d8808d026a 0x16d643688168b67 0x213a205c3f50815 0x131a2dcc36d02a2) (w 0x1d3c0d1440b8816 0x12c42d98589107a 0x12ec1e1891f076a 0x12c61d884bf0766)))) (q (q (q (w 0x12cc20886510969 0xf5448f834b0962 0xecc25d84c707ea 0x13041d884bf0786) (w 0x131c1f4840b075e 0xfe42b385968817 0x1e4c1e4834c8963 0xc7a1a6c2c30e5a)) (q (w 0xfe447180bd0856 0x1d2c1ac431f8406 0x50420683f90ace 0x15dc258831f07fa) (w 0x1cd43ab431f87f2 0xc0225fc7930f2e 0x238c43582c3061e 0xc7e18f84b10406))) (q (q (w 0x186a258c30f1205 0x1cf42c4c01f0586 0x159c18f85b3803e 0xffc1fe814107f2) (w 0xb0c2e1431f8406 0xa6e14d86428b77 0x10263c982c30811 0x1a8c38c81510f91)) (q (w 0x4d42c945bd854e 0x220a2e1c3b70346 0x1a9433245c781ee 0x17360018133015e) (w 0xb2418d81870b09 0x15dc02f808d0b9a 0x14c2cd80110342 0x2ac12b810a830f)))))) (q (q (q (q (q (w 0x21c000844b08b6 0xcdc101856509de 0x90c01880110aa2 0x600b83d508d6) (w 0x37400085cd02e5 0x38c02980a3030e 0x8fc00881a101ca 0x164c1db83370a1a)) (q (w 0x62cd80110342 0x442a8825b0b51 0x362000c8c90002 0xe6a00bc3490822) (w 0x186428283650ec6 0xc3c1a484130c3a 0x14c33b8591002e 0x158c187834908c6))) (q (q (w 0xf7a018c5250356 0xa2429240878282 0x50c055c1a10022 0x50e05482868217) (w 0x167c05581410109 0x5ce2cf84370a16 0x11820c3c3910215 0x14941af84c504da)) (q (w 0x12a40e885830022 0x95e02a836e8487 0x4429280ab01d6 0x5cc121848b0952) (w 0x104438342438a16 0xd2426d84630062 0x442858563061e 0xc60b982430e32)))) (q (q (q (w 0x142c01880ab03e5 0x7bc34d40318722 0x14f4245858300aa 0x64a0b9c50b0062) (w 0x118a0c9c1410156 0xc4437d81ef10d6 0x142c0b981930aea 0xe442c180310a7a)) (q (w 0x5ce19b810a8063 0x10442d3818f0a79 0x12a407a850b0b06 0x5ca0c9c0310a9e) (w 0x142c0c985990776 0xa4c2a740318062 0x64e0cc864a82e7 0x14920ccc0ab04d5))) (q (q (w 0x6ac1118227099a 0xc405585d50522 0x14f42d3825b0722 0x984331803083e7) (w 0x14f42d384c5016a 0x14941f784a8816b 0x6ac2ea854f0022 0x7140b9424381d6)) (q (w 0x169c12180b482e7 0x85a05ac53d098a 0x131407580b500a6 0x6ac0b940b58a7a) (w 0x2d608080b482e7 0x7ec17487590075 0x13140db81bd0f76 0x98415282a310aa))))) (q (q (q (q (w 0x158c05a87d304aa 0x12ba01dc23f0062 0x224c2a740b5861e 0x2ac0b9403b8076) (w 0x4743b841738062 0x16441d8810a8487 0xec29e410b8b3e 0xee018815502ce)) (q (w 0x732135c1f50bf5 0xc02149c3030092 0xf44174c1a7106a 0x169411784a886bf) (w 0x71419b854f052a 0x6ac0f780310156 0xe6e0a6874486cb 0x167a1efc3090e75))) (q (q (w 0x6661b283910332 0x17040ce874f06e1 0xd9401881990586 0xb8c22983ea8333) (w 0xaf41a383cf0742 0x66405581410ac6 0x136c2b1871f0722 0x1dba1b2c1990ac6)) (q (w 0x1eec4058449107a 0x40435185f9054e 0x66601883650332 0x66426283350b05) (w 0x7bc05580110a4a 0x21c2cc41998952 0xd942cf85a70156 0x6642a781f30822)))) (q (q (q (w 0xf3a043c1ef0b4a 0xc42b181c50ec6 0xef42ba830f12d2 0x16440c383b10b3e) (w 0x121401d4199810e 0x14f42d3808712d2 0x7bc0b983ce8077 0xef42ba830f0842)) (q (w 0x16440c383b10b3e 0xf1c09f4173810e 0x7cc3d183d083e7 0x15d418780310406) (w 0x16441d8859f077a 0xec0b98421010e 0x6642a785a704b6 0x10440f7853d030e))) (q (q (w 0xc6043818712d2 0x4419b80870215 0x15d201dc0310a4a 0x9944b483bd04ce) (w 0x164405581410076 0x14940088337010e 0x3a42a340318062 0x28c208852b0096)) (q (w 0x442fd862900a6 0xec0b483948077 0xee00881350a86 0x68c3fe81510231) (w 0x21e09a8011099a 0x18424d846508f9 0x116427e80a30f12 0x12c32381e103ea)))))))) (q (q (q (q (q (q (q (w 0x103401d81350a86 0x2ae02980110822 0x2c04b808100e1 0x20640f88091000a) (w 0x18a405581210372 0x103405f803b026a 0x111c22c40918822 0x2440b486e903c2)) (q (w 0x104409a8011017e 0x1b9a048c40d0076 0x7d40b08647072e 0xec04884cd0346) (w 0xee00884f9026a 0x16e407082fb079d 0x992048c4cd026a 0x12c19b8091048e))) (q (q (w 0x4427c803b06ae 0x15143ed82f88123 0x38415f803b0a96 0x109c3c9801109f2) (w 0x14c0cd88370122 0x13e401d8357026a 0x11a424d40918022 0x2ae23e82ff0a8a)) (q (w 0x28c42781c70792 0x1994005804908b2 0x12c0178091034e 0xec1ab85eb026a) (w 0x246127801109f2 0x2fe008854301f9 0x3a6008869902dd 0x71c1e480410155)))) (q (q (q (w 0x16e407488170092 0x2fc05185eb0096 0xd5c04885fb0d22 0x4427c81350076) (w 0x151408284228083 0x28c314804b00d6 0xb5c42781c708fa 0x1040d1803b06ae)) (q (w 0x12e00884f9026a 0x1f3c02580ad0235 0x68c2a1884f0376 0xd5c27882d7026a) (w 0x4427c80410076 0x8c43c985448097 0x3340dc854d08fa 0x1e342fd81f50f9e))) (q (q (w 0x68c16b80530096 0x38415f80410c52 0xec27c813506ae 0x2b42fd40418022) (w 0x1b403584d903d6 0x12e020801109f2 0x154c2a38039060d 0x3444881fb003e)) (q (w 0x1c440b81bb081e 0x44010854506ee 0x3341f080868123 0x54404885fb03ea) (w 0x104025803b0a96 0x21e00884f9026a 0x3cc00f80390115 0x3444881fb0936))))) (q (q (q (q (w 0x35440b81bb081e 0x21c30f802500e2 0x13e409a804106ee 0x96008847d0096) (w 0x1a4426681e30199 0x10427c80250073 0xbd42a640258022 0xafc118408788fa)) (q (w 0x91c043854a8117 0x12c2a280250076 0xb0c2a240258022 0x75c0a6861f0116) (w 0x18a40bc847d0a9a 0x13e409a8025034e 0x97c38f404b8022 0x115c0088543003e))) (q (q (w 0x7ec4488045007a 0x12c0e087cf0072 0x940d3862902f2 0x4427c8041026a) (w 0x7043e781e3072a 0x18a40d381790096 0x13e409a8543004a 0x151200fc0110082)) (q (w 0x187c161802580ae 0x14c0d38011029a 0x115c012403d826a 0xf43e781e3072a) (w 0x14c31481a702f2 0x4d42a1847d003e 0x7e020801109f2 0x1a342a3838d0a89)))) (q (q (q (w 0x18431481550092 0x17ec01d854b1212 0x1a4409a85b90696 0x6fc3e7804103c6) (w 0x4427c81c70372 0x7ac1ca4025803e 0x68c40b834109b2 0x4d4020801f004a)) (q (w 0x7e008854309f2 0x232012c0f308a1 0x12943c983bb033a 0xb0c2dd873b06ae) (w 0x1b84250403b893a 0xaf416984530946 0x1394255843b093a 0xf6c256403d893e))) (q (q (w 0xfdc25283b709ca 0x12b2024c4ab0946 0x91424d404b875a 0x3ac008808d066e) (w 0x67405681ab0076 0x124c481871f0e92 0xd5c0a7891f0f26 0xb8416a84e507aa)) (q (w 0x12422985c100a6 0x127415e849f0196 0x23446284708077 0x126424981f7061a) (w 0x4420780d10936 0x127c25284e5093a 0x12ac21a84ac810f 0x3ac120849a8117)))))) (q (q (q (q (q (w 0x129c481871f038a 0x1d41dd83af011a 0x21c24b83f90116 0xb84171803b0062) (w 0x1294024845305aa 0x32c27284ab057a 0xf201dc49d093e 0x128c13384a70762)) (q (w 0x32c01d82d308a6 0xee24e82bd093e 0x12b41f484350805 0x12ac206803107ea) (w 0x127415e872706ea 0x12ac1d68030807b 0xec01e84a70766 0x126201ec4ad081a))) (q (q (w 0xf601e82850822 0x12ac207804b0061 0xec01e84a50772 0x1d2c238404b89ca) (w 0x3ac37e84910f52 0xb3c02584990e3e 0xf4252803b0942 0xc2043c49d095a)) (q (w 0x1d642c48491107e 0x127435e80870662 0x12b402584990956 0x24621a82de810f) (w 0x7c12d81b5051d 0x13404883f9092e 0x1aa4248874b08e2 0x10d404384a7073e)))) (q (q (q (w 0x12c24c84a1095a 0xf425284ab093a 0x124025c4e50076 0x20cc325403d807a) (w 0x12600881c511b6 0x1462026c40d0061 0x15da043c47900ae 0x166a048c48d00ae)) (q (w 0x159a055c59d086a 0x15da05fc56b086a 0xa5c21a84c70fd2 0x94c34980b3002e) (w 0x163413f82a303ea 0xcc41e983cf039e 0x1af438f833905d6 0xa0c38c80bf057a))) (q (q (w 0x5e0558155066e 0x104a065c4950af1 0x5c21f40cd87aa 0xc200bc0ab02ae) (w 0x109422840e9881e 0x42e054803c81fb 0x3f600b80eb01f9 0xcdc07e81030829)) (q (w 0x10d42944017802e 0xcdc00880fd8a4e 0x46408580168233 0xa1c05480fc802f) (w 0x44075808b082a 0x19f407e411b866e 0xcdc008841f0116 0x8e411d864c81fb))))) (q (q (q (q (w 0xa9c0fc83370022 0x53e08d83370283 0x5862ca84350b25 0x85a0b4c30f0881) (w 0x50202ac05501de 0x3be19b814f0206 0xcdc15281030235 0xc3c17f40ef81de)) (q (w 0x12fc34f80ca8283 0x105400884250842 0xd5c00b81d10356 0xcdc07781cf081e) (w 0x47c0b0414f831a 0x3bc0d58017029e 0x108434f411f8232 0x105400b81ab084a))) (q (q (w 0x5e19b80ef03a2 0xc3c1a480d308c5 0x47c21f80170196 0x6ac0e8811b0156) (w 0x155200bc33701de 0x2ae15882b30d42 0x1c4a069c2390541 0x12ca077c3370206)) (q (w 0x10e202ac47900aa 0x3cc0a1411b81e6 0x5e00b8282823f 0xcdc0e8811f0829) (w 0x134208fc1190506 0xcdc008858d0472 0x16405a80ca8287 0x74420a819500a6)))) (q (q (q (w 0x109421086a30356 0x105202cc283066e 0x164075810304ae 0xcdc21281190116) (w 0xf3c08d861080b3 0x22c08c84350786 0x22a077c0ef082a 0x21d2077c0ef023e)) (q (w 0x3f208dc33703a2 0x3bc134843f03b6 0x1034018808b0452 0x3be00b83370232) (w 0x47e0e883190881 0x53e1e283c70881 0x3bc1d080bf0579 0x3ac03e40ef802e))) (q (q (w 0x113421f83d3029e 0xcdc0088411071e 0x22c00b80bf031a 0x16408c812702c2) (w 0x131c10283cc82e7 0xcdc075810101fa 0xf241a441798232 0x88c1398759053e)) (q (w 0x107c1f7867d098e 0x4640ed80bf066e 0x10fc0ed81790116 0x46420680310822) (w 0x10841664179802e 0x4640938161024a 0xc3c49d80cb060a 0x46c02c81790796))))))) (q (q (q (q (q (q (w 0x16614180ef02e6 0x46414f80eb0871 0x32c00882390116 0xcdc0e583cf061e) (w 0x5c02c858d0746 0x8a448c40ef8506 0x103401881db01fa 0x1e7c21f80ef04ea)) (q (w 0xa0c08c808b0b1a 0xcdc00880590472 0x40c2204017802e 0x9202cc3370632) (w 0x22c08c84250152 0xcdc0e78059082a 0x5e05f8283002e 0x15c012c10b01cd))) (q (q (w 0xa942de88da80b3 0x14c075802481df 0x223438482e9029e 0x46405f8011061e) (w 0x5c0468283038a 0x1052012c337084a 0xa9c2ad80eb00b2 0x23414181c50232)) (q (w 0x32c19b8425002e 0x42c2344059804a 0x5441e88319082a 0x22c01280cb00b2) (w 0xa0c19b81c50232 0x962128017011a 0xa0c0e286a30285 0xcdc2128017011a)))) (q (q (q (w 0xc3c1af4025804a 0x4402980570196 0x5c0468283038a 0x10540738337084a) (w 0x42c01280eb0206 0x5e21283370232 0xb0c23580470ecd 0x5c13240258e8e)) (q (w 0x166208859a808f 0xc400b808b87da 0x942c984e5081e 0x2fe21e859a804b) (w 0x11da012c0050049 0x139433340cb89ca 0x5c4af855104aa 0xedc02c40fd8196))) (q (q (w 0x139413286290b26 0x79c1294059802e 0x1ac036846b004a 0x6a202cc0fd00b2) (w 0x149c27280cb0f1e 0x3f412981d900b2 0x1b4089889e80b3 0x3f627280e28197)) (q (w 0x164a02cc0590166 0x7042d084e5085a 0x5343ff80170346 0x164a089c5670346) (w 0xc4089812f0116 0x22e00b84e5081e 0x5c2728411017d 0x1d600b8074817f))))) (q (q (q (q (w 0x44e20882c30399 0x3dc02c80a90955 0x149c0898069091a 0x257c12585510d22) (w 0x2fc2c9800b0116 0x94c3c4891680b3 0x159c05f859300b2 0x166012800b000a)) (q (w 0x8d40db80810045 0x1e2404b81e510b2 0x2c002856703ce 0x5fc2e18074812f) (w 0x257c0fc8859046a 0x22c02c809704a6 0x96208859b004a 0x164a02cc0cb08d5))) (q (q (w 0x25e00b84e507da 0xdac18083c90705 0x1ac23a80970586 0xc42cd835700b2) (w 0x22c012840f0822 0x103c31487a4804b 0x22e207837c80b3 0x25e012806b00b2)) (q (w 0x11aa05fc08b0049 0x1e94036813502be 0x25c05f840f00b2 0x10341ac4025804a) (w 0x942bb862906fa 0xfe0bd80c5007e 0x1dd423580ad0b1d 0x25e1ff87a503d2)))) (q (q (q (w 0x13b424685c70b41 0x13f43ba80650446 0x68c0d5815f08d6 0x6343148135003e) (w 0x9401f80970856 0xf9c163403f8116 0x103c09a815f08d6 0x2fe01280970116)) (q (w 0x4d40a283e7109d 0x14c09a84ff089e 0x7c030848d01ee 0x1fc411e40cb831a) (w 0x32c12986911122 0x103c02c81350346 0x2fc01f842b0022 0x99401fc17b0116))) (q (q (w 0x5c012826309ca 0x684008852680b3 0x184235408b8512 0x264163406180ca) (w 0x5540b28111012e 0x166c2c28567007e 0x1cc1bb85770822 0x10441bf808b008e)) (q (w 0x1ce00b86c280cb 0x67c207815f06f9 0x1234030803f012f 0xdfc045826500ca) (w 0x9201fc0170822 0x1ac036846b012e 0x10f42c94061807e 0x67c045859b0f26)))))) (q (q (q (q (q (w 0xd5c030803f004a 0x9600b8411081e 0x15e42b6818f0a61 0x121a030c361007f) (w 0x76c355406589ca 0x25e27286228117 0x219a032c01700c9 0x5c10a40998376)) (q (w 0x32e00b8316817f 0xa72089c05f0aa9 0x78c0184119802e 0x49e1f280308237) (w 0xfc20a1c3510061 0xf541ab414587aa 0x53e1f18030829b 0x100a0a8c0170529))) (q (q (w 0x5c2024161802e 0x5e618e803082e7 0x10720bdc017082d 0x5c20c417f802e) (w 0x65600b8290830f 0x11620ccc3d50c0d 0xf5441e41a187aa 0x6e600b8428836f)) (q (w 0x1e920dfc3d50861 0xf5449241cb87aa 0x7861ea88ca83af 0xc8a017c3d5005d) (w 0xf541be41e3802e 0x6e00b801a83d3 0xc207dc01701f5 0x5c0ba40d181a2)))) (q (q (q (w 0x7ae00b837a82eb 0xc206ec0dd0061 0x5c0d641ef8b66 0x5e00b8084835b) (w 0x102042c3d50b61 0xe4018404187aa 0xe61fd80468063 0x14e2077c1c501dd)) (q (w 0x11a0f8c5310772 0x1cc28c41f383d2 0x856022889a840b 0x75c10bc01d00e9) (w 0x1fd432f857c83af 0x192a118c155073a 0x440e2881702a6 0x7411842358006))) (q (q (w 0x1d20ebc39303ae 0x462118c01d11d6 0x75c118411989ca 0x4642cd41d78726) (w 0x31c33c41198a42 0x88410c80a303f6 0x222a063c0110ae2 0x1b4c4a180c7024a)) (q (w 0x594046884d0232 0xea4272824d049e 0x55402280cd0d66 0x15c40eb814d02fa) (w 0x4d41ca40458726 0x36e04e80da818f 0x1ab42a58227127d 0x1ff40d383e900e2))))) (q (q (q (q (w 0xdb41ba83c70b36 0x16741d486b3029a 0x31c29083fd0756 0x5f40b6816f049e) (w 0xe4c0eb855f008a 0x36c095817a8233 0x43c4a1859b07d2 0xbbc08c812f026e)) (q (w 0x93435983ab0b3a 0x1140b7816d04a2 0x75c0be839d0afe 0xdb2022c3930abe) (w 0xe4c06640db8326 0x14c40398532821f 0x23442680468233 0x43c0b281e909ca))) (q (q (w 0xeec046412f8726 0x1394046417b885e 0x14040bd80468327 0x1fd42c242198326) (w 0x5ec10c83f503c2 0x43c0b2812f0022 0x43e0228155073a 0xaec12780c703e5)) (q (w 0x5bc1d581d702da 0x4be0be8393021e 0xdfc1f4821b127d 0x11409783890772) (w 0xdd412780c703d2 0x5340b680db0576 0x5bc1d583a903ae 0x1160be8393021e)))) (q (q (q (w 0xe241bf83e902e9 0x1141508223008e 0x93c06381e905ce 0x5b406d82bb078e) (w 0xeac1d481d7029a 0xe4c087816f049a 0x1fd2022c4e502fa 0x31e29c853103e2)) (q (w 0x4d400f8871106d 0x175423740db831a 0x1e6c0d581c70192 0x85406383a901b6) (w 0x250c0fc86b303f6 0x5f40b7816b100e 0x5541c9804501d2 0x111425b410f873a))) (q (q (w 0x1ca097c54b0a8a 0xccc09584bb1182 0x4bc12c817f02eb 0x7ec10a80c7021e) (w 0x201c4a181f90d66 0x5f40b7816b09ca 0x5541c9804501d2 0x2344194410f873a)) (q (w 0x49c18d812f87ba 0x1240ba881706ce 0x43c0088235038a 0xea40aa839d018e) (w 0x8540fa81fd09ca 0x7e40b786b303f6 0x5f40b588071286 0x12602280e90726))))))))) (q (q (q (q (q (q (q (q (w 0x16742bc84330715 0x5541ce80490712 0x6e42be40498726 0x161c16284e501b6) (w 0x5f40b580490a66 0x31e02280e90726 0x31c06dc8e3008d 0x13941c98049058a)) (q (w 0x1e6c08d8804818f 0x5bc06a80311286 0xe4c1d480e902d6 0xb1406d40d582fa) (w 0x31c06a84e50726 0x81429040db808a 0x10c3fa85f4821f 0x7741234175884e))) (q (q (w 0x127a0ebc1ab038a 0x776092820b0152 0x1cc0ee81d7106d 0x13940be83a902d6) (w 0x1141c480e903e2 0x75c0b541dd8726 0x3a40f8817d0752 0x75e1c980450712)) (q (w 0x49410580a90949 0x43c0ee81d7102e 0x5541ce8175008e 0x5f41c9816f02d6) (w 0x31c06a80e909ca 0x152a054c0db008a 0x4e2063c21b00e6 0x4ba06dc11900e6)))) (q (q (q (w 0xc6c06d85390256 0x21fc0ff8273024e 0x90c0a9894306ce 0x5ac0aa88170c96) (w 0xe4c0b780030752 0x3a4272825502fa 0x31c30581c5008a 0xea40b5810f044e)) (q (w 0x3a4272839302fa 0x114054822301aa 0xe4c0aa839d02ea 0x114054822301aa) (w 0x146c11484a0818f 0x2a411180d5018e 0x88c02440a9808a 0x1cc18f852701aa))) (q (q (w 0x15dc2cd853f0b0a 0x5f41c983a90152 0x11602280e909ca 0xec023836f09ed) (w 0x13941ca88dd0b2e 0x67c02986b305e2 0x5bc12780e90576 0x6140b682e305fe)) (q (w 0xe4c02283ab0616 0x3a40a6840902fa 0xc2c0c2816f02da 0x1140be83930756) (w 0x1161c9817d0752 0x148a024c8a10afd 0x61a054c521075e 0x13dc1d640c7873a))))) (q (q (q (q (w 0x356294852702ee 0x36e25980ed092d 0x36c087c5170e95 0x36c079847881b7) (w 0x40441040db892e 0x6b427a41198eb2 0x14740bc85f700da 0x4be06d8515099e)) (q (w 0xb5409783790649 0x1704184805308a6 0x1d4c08c8513057a 0x13dc03a83ff03d2) (w 0x43c23c80db0a2e 0x1a6c0878086825f 0x146c097851101b6 0x23ba043c0d501d2))) (q (q (w 0x574011410f863e 0xecc29d4023823a 0x4e61d98522823b 0x154a028c0510aa5) (w 0x14aa0a9c2590d1e 0x1f220a9c15304b2 0x5ae35182a7100e 0x5b615682af07b1)) (q (w 0xbda0b5c5f902d5 0x16bc2ab417584b6 0x15a20bbc2ad0556 0x5dc296416d82da) (w 0xf7c15e417781d2 0x5b61fa816c82f3 0x5f60a882fd01cd 0x5b62b2816d02ed)))) (q (q (q (w 0x2960b680a5080d 0x5de07484110299 0x11a03fc07f0939 0xaf2013c4e5004e) (w 0x5d429d41858d5a 0x168c2a685230b42 0x75e2a4819482eb 0x139407241dd89ca)) (q (w 0xcb404482c081cb 0xccc0bf83330656 0x17c02e805b01c6 0x56c0d5867b011a) (w 0x168c45880e500a6 0x130c1c2828d09d2 0x6fa02dc4e50b02 0x894033405d89ca))) (q (q (w 0x2262e8807480cf 0x3720adc04d0c81 0x23cc02340dd809a 0x139417b404789ca) (w 0x6fe026829882ff 0x122418884630df5 0x1f407a80f30a9a 0x14ec0df8581094e)) (q (w 0x11920fdc04701d2 0x1a424484a70216 0x6fc0ad81fb00a6 0x2082023c4e5008e) (w 0x7ee00987590026 0x84c3a583450911 0x4c0fd857301d2 0x11c29180110a9a)))))) (q (q (q (q (q (w 0x3742b9404789ca 0x14ec24485810f52 0x3a402380ff01d6 0x148c07484ca81bb) (w 0x11c07584a701ba 0x75c2a640478b02 0x139429d82130022 0x442a6853b04b6)) (q (w 0x75e2f7823c81bb 0x75c07f80fb0911 0x4c43ac8223094e 0x1dc0af85b70066) (w 0x3740f3802b011a 0x15340058013000a 0xce2d184e50022 0x153401980f5094d))) (q (q (w 0xc2422f40338022 0x3cc15e87590692 0x148c085801309ca 0x1d2c25384890066) (w 0x76c2fe40dd8026 0xa6207dc3fd0a76 0x104402e85d1123e 0x153411280fb02ee)) (q (w 0x42c06e84a70202 0xce02380330a46 0x139401988b301c5 0x11e08580331022) (w 0x41c0a6891f06b5 0x3c4459802b00b6 0x392015c0110a9a 0xc2406682d30e6e)))) (q (q (q (w 0x153407888b3069e 0xac00580770022 0x16e01980470a46 0x78c11180930591) (w 0x394279808d10e6 0x22c407888b3000a 0x1dc2d180110a9a 0x14ec02d84e50016)) (q (w 0x11c29180330056 0x2e2728196800b 0x39a015c4e502a1 0x13940ca403389ca) (w 0x16e2728206808f 0x1ac202ec4e50419 0x1394322407789ca 0x24e27283ac811b))) (q (q (w 0x1c2a039c4e500e5 0x139421140dd89ca 0x39e27281b881c7 0x6a078c4e50501) (w 0x1394091401b82da 0x41e272820e81f7 0x6b206bc4e501ad 0x139400b412382da)) (q (w 0x4c6272840a802f 0x1820a8c4e50de5 0x1394234406189ca 0xe6272803882bf) (w 0x7ca0b6c4e502f9 0x13940ba417d89ca 0x65633c819282eb 0x7aa087c203021d))))) (q (q (q (q (w 0xee403a419787fa 0x6e60088208835b 0x1d2016c23f0059 0x72c03a41d78fae) (w 0x1a8c0b5827883cf 0x13020b5c1c310aa 0x21dc2cd41eb875e 0x1674290854b0a72)) (q (w 0x7ee1e0807483e7 0x53e1a9814f0bb1 0x3920fec0e90a81 0x88c02341ff80a6) (w 0x7f611f81fc8407 0x12b2102c96b00e9 0x442a980d701ea 0xc64168819303fa))) (q (q (w 0x39206bc04d03fa 0x35c247832101ee 0x7f448080110aa6 0xef403a40d78af2) (w 0x88408d800681ef 0x1e3ee8689010a 0x21208dc84d00e9 0x8602680210822)) (q (w 0x842e28003000d 0x172001c0af0266 0x8a424f40078146 0xecc22e40218aee) (w 0xdd40b9405d89ba 0x9d413987f8810b 0x5ce0b3813a8267 0x4840f683f3024d)))) (q (q (q (w 0xad408a804d02de 0x1c30241218222 0xff40ed8373024a 0x44426a82b1022a) (w 0x28c03f8128800f 0x145c27080110c02 0x1e26a8111000e 0x484070804d02e1)) (q (w 0x4441588115000e 0x2e092800a800f 0x14c051807f09c5 0xacc15a868d0102) (w 0xac407081930022 0x44c00586308103 0x58c236817b0102 0x3840c9800702aa))) (q (q (w 0x1fbc08a81110562 0x444158811501c2 0x1cc26e400b800e 0xdcc236819f039a) (w 0x4541fe81730276 0x17dc00381110562 0x1812005c4e10016 0x2c07440738162)) (q (w 0xefc01c4007800e 0x2e00384550326 0x2c02680e902e1 0x11fc079849c8017) (w 0xcc05186048073 0x15bc02980690072 0x2e00581110aaa 0x159a01cc0530605))))))) (q (q (q (q (q (q (w 0x44403a845507ee 0x1c22a800b077a 0xe543ba8013000f 0x2061fa80748017) (w 0x2c62b683b30b01 0xfa088c26b0f19 0x76c2ee403f8782 0x1de12d80768243)) (q (w 0x29605380a50551 0x6a053c4cd0325 0x64c02f8127835e 0x151c05e852a8277) (w 0x5be281819282c7 0x150200bc0170325 0xe020b8c53f0126 0x141430c81cf08a6))) (q (q (w 0x5ce187871f0882 0xbc40b9830f0a1d 0x1d2c0e181b882e7 0x3b43f884668373) (w 0x7e401e81b910c2 0x1d2c2ad80eb10aa 0x1c22482388387 0x70c004800f0026)) (q (w 0x3ac2ad885503f2 0x3cc23f41c38022 0x1f4c05e8482839f 0x11ec12a81a302aa) (w 0x6f4153814704da 0xfe403241338266 0xa940e28489091a 0x36c07984810266)))) (q (q (q (w 0x73c08c80eb0022 0x3ce0e18473007a 0x1d2c004801300e5 0x3cc00b40738022) (w 0xf407680111182 0x20c3bd401780e6 0x5c40881d1057a 0x1cc07684b9030a)) (q (w 0x1d6200bc03d01d6 0x5c239803d039e 0xfe4455807480e7 0x464039871f070e) (w 0x64c00b8473039e 0x36c075803d01e6 0x4c426140178022 0x237403a40738992))) (q (q (w 0x3243a581048107 0x69c0a581a88193 0x3b6034819281b7 0x64a03fc07f0191) (w 0x5c03f40c9838e 0x12640cb84a4802f 0x3ce0dd819280ff 0xca098c15d0325)) (q (w 0x4d40b6413386aa 0x64c01f862c828f 0x52e3f484b2807f 0x166a017c02f0315) (w 0x8a0aac593076e 0x21c25940238376 0x57612d89510c92 0x61629183b10a3d))))) (q (q (q (q (w 0x1e320cbc1eb0985 0x6940c940db81b6 0x4d408880da834b 0x11e0a9804681b7) (w 0x246029876b0121 0x394051805301b5 0x80c018415381fa 0x2441bc41bb84b6)) (q (w 0x96c176813503c6 0xfd40cc81e90b52 0x22c2d4409185e2 0x32a0dec5510a4e) (w 0x24600b81710122 0x8f423d83630221 0x201c295852f0e96 0x70c04684b48387))) (q (q (w 0x23629580310446 0x12d43a5812308f5 0x150404681930fd2 0x134c295853911de) (w 0x244026852f0a6a 0x70e05181e2811b 0x7c018888701ad 0x1bf44604031831a)) (q (w 0x23940218087059e 0xbb402682f10062 0x1d4048810f011a 0xcfc4394031802e) (w 0x151c07a84a0811b 0x238c2c381bb0123 0x151c29985850102 0x1d2c24140d78062)))) (q (q (q (w 0x55c16c882501eb 0x156406b819300be 0x15fc04885470a66 0xc42c28081009a) (w 0xc60188547020e 0x6dc0fa86d30c8d 0x37c26681a30016 0x26609a8099038e)) (q (w 0x28c06d81a106ee 0xbc40ac8147026a 0x70c09440d78a72 0x26403840db84b6) (w 0x26609a81a7102e 0x36c04c81c705c9 0x10406b80cd0006 0xf040c983b905e2))) (q (q (w 0x1d2c09940418062 0x106a04cc52f0216 0x150404c84b512a6 0x104295853f0a22) (w 0x35e05e81bc8133 0x2f4113815d0a51 0x43e08585fc81bf 0x37c023808703b6)) (q (w 0x126a023c0d7084e 0x35c02385130242 0xc421380410132 0x36c1c44041802e) (w 0x64c00f804d03e2 0x11c02681f2808f 0xc41e083b905e2 0x1282018c0170082)))))) (q (q (q (q (q (w 0x161a020c58502a2 0x11e2c28533011a 0xc601885470122 0x1a6c046c0530b81) (w 0xc3c05085c08123 0x54c03081928133 0x1860188545062a 0x184050c30f04b9)) (q (w 0x26406c871e80c3 0x1840664099861e 0x146443b857880c3 0x3662a285310aee) (w 0x18406c809102e1 0x192428c40618062 0x15e401f825b01b6 0xfe2a28531062a))) (q (q (w 0x36e0c780db0325 0x18401f80a10199 0xc4c00c403f8062 0x36c2bc401984f6) (w 0x14c406c854500c3 0xa4c31440318062 0x7dc070811500d6 0x1a640a7821c80d7)) (q (w 0x1e40e9806f1212 0x240c03188d30736 0xc3c2e080990e3e 0x7bc06882c3009a) (w 0x13416180d100d6 0x6201fc03f0062 0xfc15b82b101c2 0xb8c06e403f8062)))) (q (q (q (w 0x84418782bd0d42 0xb0c048852b0a7e 0x15ba01fc03f0062 0xc401f852f10d6) (w 0x96c063809a8063 0x1aa01fc30f07d2 0x151a031c2c301a2 0xc600b8031008e)) (q (w 0x2f40b780bd02a5 0x140c0a98192808f 0x1be032853a80d7 0x15e204cc1e90a62) (w 0x1ba04dc5190116 0xc4298853f07ea 0x1bc023806080df 0x148c04585a280c3))) (q (q (w 0xc40308099017a 0x26c03081e900ca 0xc40308099017a 0x2c4040858480c3) (w 0x18a2030c03100c2 0xbc034814d0732 0x564015402f901e 0x64c017847b036a)) (q (w 0xc429d8171076a 0x244030402f80c2 0x233407d406f805e 0xbc03785810ab2) (w 0x24429d402f8062 0x206030803100df 0x43a045c1b50055 0x35c29f40998312))))) (q (q (q (q (w 0x28616181788137 0x11ec034c0690b81 0x8442e481930116 0xbc040809b0a22) (w 0x206030809100c2 0x120a045c08b0b01 0x17240c9808b00d2 0x16142c0851b044e)) (q (w 0xc4030802f0102 0x1942a2402f802e 0x14ac048854680c3 0x153400b806100cb) (w 0xbe018802f0332 0x15cc109806b02e9 0x5640b640618062 0x8f2034c195026a))) (q (q (w 0x2063c68111100e 0x2040c988e9024d 0x14d426980690146 0x13401881bf00c2) (w 0x15e2023c047005e 0x155429880fb04b6 0x1382023c061008e 0x2b405785870b6a)) (q (w 0x13429981350102 0x137c2bd856d0276 0xc40df8061008e 0x1f42554047805e) (w 0xe9c29440698a4e 0x1a41fc80870966 0x1d402188e311de 0x6fc0268061008e)))) (q (q (q (w 0x132021c031005e 0x5644144047805e 0x24402680630326 0x10c017803100de) (w 0x1704029801a80c3 0x50c0318193035e 0x15ec2c082c30b7e 0xc4213806109be)) (q (w 0x1d200dc043005e 0x12403a40638a0e 0x18400d802f009a 0x244477401b8062) (w 0x6e00d804311c6 0x11c00d803100c5 0x11c0488042808f 0x1860a1891e808f))) (q (q (w 0x11c0308049020d 0xbc01880430036 0x3040b1806a8037 0x6c2a685450766) (w 0x6c032402f8062 0x146200dc017005e 0x25c403a402f8272 0x72c0aa80ca8063)) (q (w 0x11e00d81e68087 0x79a013c1cb004d 0x72c01840498ba2 0xd3a021c0430063) (w 0x14c051814105a6 0x15042c388bb0252 0x6c0e580750172 0x18600d81cb040a)))))))) (q (q (q (q (q (q (q (w 0x6c03084fb008d 0xf342e5882280c3 0xdc1974063898e 0x1f4c0c3810907ae) (w 0xe7424681b3006a 0x6ac0b483cf01fe 0x18c2c280bd0baa 0xe14111822b045a)) (q (w 0xc3c12d85670b16 0x21cc25580670a4e 0xefc131853f00c2 0xd6023801b0b26) (w 0xac0d580851119 0x72c0e483e902b2 0x18401a80470036 0xef401f849e8057))) (q (q (w 0xac03b822f0946 0x18400d8047006a 0xac00d80428057 0x11c01f801c806b) (w 0x6c01580350062 0x27c0c0402b80c2 0xc60e5853f0b42 0x4f400283b10945)) (q (w 0x8bc0c28003021a 0x16b42d58031044e 0x9c02380770ba2 0x6c030802b0062) (w 0xb6c13381828007 0xc023801b09ce 0x6c47e80748007 0x9e001804c800b)))) (q (q (q (w 0x1d2000c04d0001 0x6c000802b87fe 0x1652000c0050006 0x600d800101ce) (w 0x102018c4eb0281 0x96c0ee825b017a 0xc2000c001000a 0x40154005861e)) (q (w 0x9c4b840018036 0x72018c0010036 0x4001801b009a 0x25cc4358004806b) (w 0x40188035004e 0x1342e840318036 0xc000801b0062 0x9c0c180748003))) (q (q (w 0x5c00d800105ba 0x146422180968003 0x1141e7400388f2 0x9e008817c8037) (w 0x1f401685590e95 0x17e40b5847a8063 0x13c0c981010062 0xcec085843902be)) (q (w 0x9c02680110096 0x12cc3f48528806b 0x146c28c80870a42 0x44013804d006a) (w 0xd600880d4804f 0x9c2e0844303fd 0x23401940378022 0x9e01380370216))))) (q (q (q (q (w 0x1c7a01bc11d0a61 0x28201fc7590202 0x64c1da86410ac2 0x4427b4041804e) (w 0x76c2ee807e8087 0x64c21385390b36 0x64050404782f6 0x9c0208043008e)) (q (w 0x114c09584008083 0x14e42bf830f0232 0x5ec020815b0032 0x66020804d004e) (w 0x4bc25989510a51 0x4428885270a36 0x10e0a6891e8083 0x10c48f82b70141))) (q (q (w 0xc3c05089028087 0xc9a025c559008f 0x12c030c0bd0216 0x6402181c50082) (w 0x10429780468083 0x10600c8043038a 0x16fa023c04d0151 0xea025c2b70562)) (q (w 0x50c08c819707de 0x4402382f1123e 0xee01380410096 0x9c01d804d0a0d) (w 0x1d7c350403b8082 0x223415c83cf06d2 0xec0e2804d061e 0x8200cc0190082)))) (q (q (q (w 0x42c2fe821f012e 0xf32010c1db0e96 0x12c01080730216 0xbc0588427017a) (w 0xdc01380190022 0x3d2010c019004e 0xf3401984bd00ae 0x1842ac856d0216)) (q (w 0x13a017c019006a 0x14bc288810b007e 0x860088021005e 0xb140f880610ea1) (w 0x4400c8021009a 0x32a00cc017004e 0x14fa010c01111ba 0x42c288402781e2))) (q (q (w 0x9c29b402f8022 0x1d2013c53b0032 0x4446e810b030a 0x156408c40358032) (w 0x3f401bc0bd0a12 0xd60268027006a 0xd42d58021004d 0x4fa010c04d0032)) (q (w 0x440e2888d0ee6 0x118c3814027861e 0xcc28480530466 0xbc013819301fa) (w 0x9e00c8021061e 0x984446887d027d 0xefc0c98529038a 0x46428f84b300ea)))))) (q (q (q (q (q (w 0x4446e810b006e 0xbc405580270032 0x9c01b80fd0042 0x6e423d4021809a) (w 0x64c02780e30202 0x84298802f0cf2 0xf4018804e804f 0x9e01380210216)) (q (w 0x9c28f80f70a31 0x8400c801111ba 0x145c1de80be804f 0x9c297855d0aaa) (w 0x13401080190022 0x67c09f4021802e 0x71415c888d06be 0xc3c01080190022))) (q (q (w 0x1744008802a804f 0x3f200cc0210032 0xc6284802f8216 0xa9413b81f90471) (w 0xc640e88703054e 0xd5201ac1010022 0x5c19d8033005a 0x21c08580350232)) (q (w 0x8600c80110042 0xc2016c11f0031 0x4401680030042 0xb600b801902e6) (w 0x64c01780550a21 0x142400c8011004e 0xb408180eb0042 0x6401780028033)))) (q (q (q (w 0x142401680eb0206 0x1562001c0110042 0x5c297802f017a 0xe00880030a2e) (w 0x64a00cc1670325 0x4dc0c9402180da 0xb60d18192804f 0x64a017c1c10325)) (q (w 0x6a40c94031838a 0xde0b28192806b 0x64a01dc1350325 0x6740c9403d833e) (w 0x1060cd8192807f 0x64a023c18d0d91 0x1e440c9404d8eda 0x1563878192809f))) (q (q (w 0x64a030c7690325 0x21fc0c940638c52 0x19e0c6828a80cb 0x64a034c18b0325) (w 0xb1c0c9406b8362 0x2e005819280db 0x64a037c13f0325 0x1a440c940738492)) (q (w 0x1f6276819280ef 0x64a03fc18d097d 0x7540c940818536 0x16602c8192810b) (w 0x64a012c0250325 0x8c0c9408b8686 0x23607781928047 0x1102000c0030001))))) (q (q (q (q (w 0x20a001c3190192 0x79400040838ba2 0x25e13780008123 0x204dc4110001) (w 0x31400040198032 0x2861288000813f 0x2054c0c30001 0x3a400040ab84a6)) (q (w 0x2be1268000815b 0x2058c1310001 0x9c40004037806e 0x2f608b80008173) (w 0x205fc1770001 0x204000407d80fa 0x21604280008103 0x202cc0590001))) (q (q (w 0x22c0004025804a 0x8e01180008117 0x2046c08d0001 0x843ab4001926e) (w 0x12602480ac8043 0x192a060c01d03cd 0x20a011c02300de 0x10400d406f8136)) (q (w 0x26c037830f000a 0x6e04d83ff042e 0x154a061c0310045 0xe92049c09304fa) (w 0x35404981830216 0x6ac10b800500a6 0x16403780c30046 0x2b41ff809b0036)))) (q (q (q (w 0x73401480348037 0x222011c085009a 0x26c07583ff011a 0x10405a40298036) (w 0x3ac041830f0882 0x412020c01b0136 0xa4020802301da 0x6e056809b0036)) (q (w 0xe07580030209 0x26c00d801d0055 0x12dc19e85528037 0x762a585450a8e) (w 0x12011c09b0091 0xdc000800b007a 0x33a000c01b0042 0x3cc05e8005007e))) (q (q (w 0x4035838107a2 0x8c187801b0322 0x2b404d80c10136 0x39402980348003) (w 0x53448f8000800b 0x8614c817c8037 0x8e05c80970259 0x6a014c0b70a8d)) (q (w 0x6e04d80210136 0xd1c1e74021815a 0x840468031008a 0xf4149402b8032) (w 0x53400c82c30f26 0xbca01ec0010032 0x5fc028402f805e 0x1061bf8074807f))))))) (q (w 0x27411b81450401 0x2c401787c7015e 0x840a6806d0116 0x11600c802b0002) (w 0xa625b80290039 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15436628014),(1,1085474175709462561),(2,765703199205359642),(3,94018043199622),(5,6752310065730753216558),(6,98967590600843),(8,1581239),(10,107212048482320),(11,33),(12,15771983918),(13,1080970575411568686),(14,8634004073582894252058),(15,127005874454574),(16,131954415943726),(17,103915124482205),(18,9597550638),(19,127004801294382),(20,1053955575388536896),(21,873804442797170734),(22,96768433111086),(23,1085496168560271406),(24,132504104607790),(25,2147663886),(26,93469629595694),(27,11476754478),(28,113813011087375),(29,127005875298350),(30,932351786970144814),(31,58034195270651978623410208),(32,128656685858934),(33,131956899176563),(34,58639617667887097703194670),(35,7674777888648898674735),(37,16108019907),(39,7157994304219489812526),(42,7158129427602614665262),(45,531455546046693414),(46,8855364977177434046575),(48,1085460978416599086),(49,1040432130646196270),(50,1085473625216540718),(51,7600923284684316868630),(52,8855477611151603597358),(54,127008760717358),(57,1085494515199189038),(58,966766),(59,1040432681274720302),(62,8892154900677513232430),(63,8523413689381267243055),(64,869298643206938670),(67,12215099446),(69,873792345753042990),(70,1085496166010060846),(72,12148170899),(75,12685058205),(76,864791191932559410),(77,235),(79,10537361547),(80,1400987),(82,30830265051093925049327626),(83,1040432681274703918),(84,10537361555),(85,103366039781530),(86,114),(88,11611234350),(92,12684992669),(94,100617327837352),(95,227),(100,132503030603822),(105,7121289989249471742120),(106,12214755382),(110,72846488431799445993488416),(124,927827290380312637),(137,113262784274447),(141,128656685842479),(145,33249149680976860799041553),(165,55011880739625408230187062),(166,15705333875),(176,66528373276776),(190,12214755438),(210,96768432914478),(214,7919722575),(235,128658296455215),(239,43435675926575),(240,113257684557902),(243,15435980910),(244,12214788211),(253,7919493167),(255,9596829722),(318,544971292731113504),(414,4612167953620597448730),(422,8892371099300633428145),(443,113259563843727),(600,1085496168560582832),(641,43433863675930),(732,1080990919330046118),(736,15503843470),(782,114363102445728),(789,1053928081825734717),(873,1085494518957400233),(910,1085495067505336465),(912,481935193277063182),(918,127558852821199),(933,13020405905),(969,127008761307302),(995,98967590625448),(1003,128658296397871),(1012,563008783400951837),(1107,126457662529583),(1134,126456051982451),(1153,8892384612848361922736),(1178,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577354 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x18ac07c83b902f9 0xf40228029007e 0x146a015c0190056 0x148429485190296) (w 0x16143f484c68093 0x1362d4859b0aee 0xf402280490056 0x6b407c402b8032)) (q (w 0x1b4045403d8c56 0xac01787c70122 0x53405880210002 0x12c2015c0170032) (w 0x40a6802f869a 0x146040808c808b 0x1d2c00680710069 0x3605c8023012e))) (q (q (w 0x954006803f0091 0x1040a6800100da 0x1cc02881e9008a 0xac01080ab0002) (w 0x194069400d8136 0x84039803100a2 0x8e04d802b0002 0x21a017c02f0001)) (q (w 0x8c0ec81e90132 0x4940164035801a 0x89c13e81ab00b6 0xd40148049009a) (w 0x7640a681e9005e 0xac04d800d0046 0x3605680170042 0x25419240218142)))) (q (q (q (w 0x1c40274023811e 0x2cc0ff81a48053 0x6c1a6800d0042 0xae04d814d0002) (w 0xbe046807b0e39 0xbc00e803d007d 0xb4059802306d2 0x402a80a9034a)) (q (w 0x9405483770092 0x8400681a500aa 0xac04d801b03d2 0x15dc19e84c68047) (w 0x9f42d4859b0b0a 0x1200ec049003a 0x2a404f8029004e 0x6ac01880c9003a))) (q (q (w 0x6c04d802b0046 0x8400680b30002 0x29a002c0ad002e 0xec03485b9126a) (w 0x360008005017e 0x53436980bd0015 0xec00c80b1006e 0x2e0008005001a)) (q (w 0xdb41e483c701b9 0x1dc0018223017e 0x18c016807d004a 0xec00f80110016) (w 0x2b40008005001a 0x404d81d68003 0x46c000400391ba 0x1fa002c09b07fa))))) (q (q (q (q (w 0x5343c9872d0292 0xc00280010136 0x26c08d400381aa 0x7ec00040058002) (w 0x126c16580a48017 0xb3c39080bb03be 0x152c2a380670a06 0x17c1ae801109ae)) (q (w 0xe001809b0002 0x131c3a581230919 0x16a42cd85850fd2 0x2c1fa84ef0b16) (w 0x41e0809b0006 0xc0f080048007 0x445381e68007 0x79c02180038006))) (q (q (w 0x187403c8046800b 0x1e4c18785c11206 0x404d814d0586 0x160f38003000a) (w 0x1cb41f4837502c1 0x5343eb859b0b3a 0xeec21380030136 0x2b400b8001000a)) (q (w 0x2001c0090003 0xac40004005856a 0x2e00780008013 0x2006c0130001) (w 0x34003400f8566 0x2003c00b0006 0xfec05640118096 0x4c02e80748027)))) (q (q (w 0x2c00080110aba 0x52005c00d0006 0x28c192400d80c2 0x2400280170066) (w 0x14c02b800c800b 0xc000800b0aaa 0x44c0024003800e 0xc00240018002)) (w 0xe400240018002 0x780090002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h79 h95 h107 h108 h109 h112 h114 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u61 := (R u125 Z3124 125)
  have good : Claims4 f s2577354 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1337,Z3075,(R (R u1 Z18 1) u2 2)⟩,⟨Z403,(R u63 (R u15 Z1563 15) 63),Z3906,Z403⟩,⟨(R u112 Z819 112),(R (R Z2009 u111 111) u119 119),(R Z4024 u109 109),(R u112 Z819 112)⟩,⟨(R u82 Z1114 82),(R (R (R Z2697 u100 100) u114 114) u124 124),(R Z4129 u109 109),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1393 u95 95) u123 123),(R u63 Z3234 63),(R u65 Z125 65)⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R (R Z1654 u95 95) u128 128),(R (R Z3930 u76 76) u109 109),(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨(R u82 Z910 82),(R u108 (R u107 Z2198 107) 108),Z4045,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),Z2782,(R Z4163 u124 124),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1469 u61 61) u157 157),Z3317,(R u65 Z232 65)⟩,⟨Z638,(R Z1770 u43 43),Z3956,Z638⟩,⟨Z970,(R u63 (R u15 Z2402 15) 63),(R Z4064 u126 126),Z970⟩,⟨Z1215,(R u63 Z2826 63),Z1215,Z1215⟩⟩,⟨⟨Z329,Z1510,Z3641,Z329⟩,⟨(R (R u15 Z746 15) u143 143),(R u98 Z1936 98),(R Z3998 u109 109),(R (R u15 Z746 15) u143 143)⟩,⟨Z1053,(R Z2619 u179 179),Z4096,Z1053⟩,⟨Z1264,(R u125 Z2956 125),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1364 u155 155),(R (R Z3096 u44 44) u188 188),(R u65 Z27 65)⟩,⟨(R u1 Z421 1),(R u63 (R u15 Z1572 15) 63),Z3914,(R u1 Z421 1)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u112 Z2039 112),Z4030,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1121 82),(R (R Z2722 u61 61) u181 181),Z4141,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1404,(R u63 Z3242 63),(R u65 Z130 65)⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1663 1) 34),(R Z3937 u76 76),(R u15 Z518 15)⟩,⟨Z941,(R (R Z2297 u61 61) u173 173),(R Z4049 u126 126),Z941⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2801 u114 114) u126 126),(R (R Z4167 u124 124) u126 126),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1478,Z3328,(R u65 Z239 65)⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1795 u100 100),(R Z3960 u126 126),(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1000 82),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4073,(R u82 Z1000 82)⟩,⟨Z1222,Z2904,Z1222,Z1222⟩⟩,⟨⟨Z336,Z1527,Z3773,Z336⟩,⟨(R (R u15 Z750 15) u143 143),(R u98 Z1944 98),Z4009,(R (R u15 Z750 15) u143 143)⟩,⟨Z1065,Z2630,(R Z4101 u126 126),Z1065⟩,⟨Z1274,Z2966,Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1370,(R u127 (R u125 Z3165 125) 127),(R u65 Z31 65)⟩,⟨(R u65 Z446 65),(R Z1629 u160 160),(R Z3918 u76 76),(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2046 112),Z4034,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1151 u151 151),(R u125 Z2734 125),Z4155,(R Z1151 u151 151)⟩⟩,⟨⟨Z194,Z1421,(R u63 Z3246 63),Z194⟩,⟨(R (R Z559 u76 76) u79 79),(R u98 (R u65 Z1689 65) 98),Z3943,(R (R Z559 u76 76) u79 79)⟩,⟨Z952,Z2329,Z4053,Z952⟩,⟨Z1192,(R u63 Z2811 63),Z1192,Z1192⟩⟩,⟨⟨(R Z299 u66 66),(R u125 Z1493 125),Z3495,(R Z299 u66 66)⟩,⟨Z680,Z1875,Z3984,Z680⟩,⟨(R u82 Z1011 82),Z2525,(R Z4077 u124 124),(R u82 Z1011 82)⟩,⟨Z1228,(R (R Z2910 u119 119) u128 128),Z1228,Z1228⟩⟩,⟨⟨(R Z348 u79 79),Z1534,(R Z3895 u76 76),(R Z348 u79 79)⟩,⟨(R u15 Z780 15),Z1958,(R Z4014 u124 124),(R u15 Z780 15)⟩,⟨Z1075,(R (R Z2645 u119 119) u123 123),Z4109,Z1075⟩,⟨Z1286,(R (R (R (R Z3012 u106 106) u114 114) u124 124) u126 126),Z1286,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1389 u95 95) u123 123),(R (R Z3199 u61 61) u190 190),(R u1 Z100 1)⟩,⟨Z455,Z1644,(R Z3924 u76 76),Z455⟩,⟨(R u82 Z902 82),(R u112 Z2057 112),Z4038,(R u82 Z902 82)⟩,⟨Z1156,Z2745,Z4159,Z1156⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1444 u76 76) u124 124),(R u63 Z3268 63),(R u65 Z221 65)⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),Z3948,Z628⟩,⟨Z963,(R u112 Z2370 112),Z4060,Z963⟩,⟨Z1211,(R u63 Z2820 63),Z1211,Z1211⟩⟩,⟨⟨Z310,Z1503,Z3521,Z310⟩,⟨Z721,(R Z1903 u109 109),Z3988,Z721⟩,⟨Z1044,(R u34 (R u18 Z2551 18) 34),(R Z4084 u109 109),Z1044⟩,⟨Z1235,(R (R Z2933 u61 61) u185 185),Z1235,Z1235⟩⟩,⟨⟨Z387,(R Z1551 u126 126),Z3901,Z387⟩,⟨Z789,(R Z1984 u167 167),Z4019,Z789⟩,⟨(R u82 Z1103 82),Z2653,(R Z4113 u126 126),(R u82 Z1103 82)⟩,⟨(R u82 Z1325 82),(R u63 Z3025 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,(R (R Z3092 u44 44) u188 188),(R u65 Z24 65)⟩,⟨Z405,(R u63 Z1568 63),(R Z3908 u109 109),Z405⟩,⟨(R u112 Z823 112),(R (R Z2010 u111 111) u119 119),Z4026,(R u112 Z823 112)⟩,⟨(R u82 Z1115 82),(R (R (R Z2699 u100 100) u114 114) u124 124),(R Z4130 u109 109),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1394,(R u63 Z3235 63),(R u65 Z126 65)⟩,⟨Z512,(R (R Z1655 u95 95) u128 128),(R Z3934 u76 76),Z512⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 (R u107 Z2205 107) 108),Z4046,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2783,(R Z4164 u126 126),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1470 u61 61) u157 157),Z3323,(R u65 Z233 65)⟩,⟨Z650,(R u107 Z1789 107),Z3957,Z650⟩,⟨(R u18 Z972 18),(R u112 (R u108 Z2472 108) 112),Z4066,(R u18 Z972 18)⟩,⟨Z1216,Z2859,Z1216,Z1216⟩⟩,⟨⟨Z330,Z1516,Z3651,Z330⟩,⟨(R (R u15 Z747 15) u143 143),(R u98 Z1937 98),Z4005,(R (R u15 Z747 15) u143 143)⟩,⟨Z1058,(R Z2620 u179 179),Z4098,Z1058⟩,⟨Z1265,Z2958,Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1366 u155 155),(R (R Z3097 u44 44) u188 188),(R u65 Z28 65)⟩,⟨(R u1 Z426 1),(R u63 (R u15 Z1573 15) 63),Z3915,(R u1 Z426 1)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2040,Z4031,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1126,(R (R Z2724 u61 61) u181 181),(R Z4149 u124 124),Z1126⟩⟩,⟨⟨Z139,Z1406,(R u63 Z3243 63),Z139⟩,⟨(R Z536 u43 43),(R u34 (R u1 Z1666 1) 34),(R (R Z3938 u76 76) u124 124),(R Z536 u43 43)⟩,⟨Z948,(R (R Z2299 u61 61) u173 173),Z4050,Z948⟩,⟨Z1182,(R (R Z2804 u114 114) u126 126),Z1182,Z1182⟩⟩,⟨⟨Z244,(R u125 Z1480 125),Z3427,Z244⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1800 34),Z3981,(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1007 82),Z2488,Z4074,(R u82 Z1007 82)⟩,⟨Z1223,(R (R Z2906 u119 119) u128 128),Z1223,Z1223⟩⟩,⟨⟨Z342,Z1528,Z3823,Z342⟩,⟨Z777,(R u98 Z1948 98),Z4010,Z777⟩,⟨Z1071,(R (R Z2641 u119 119) u123 123),(R Z4102 u126 126),Z1071⟩,⟨Z1277,Z2971,Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1375,(R (R u125 (R Z3175 u109 109) 125) u126 126),(R u65 Z32 65)⟩,⟨(R u65 Z447 65),(R Z1630 u160 160),(R Z3921 u76 76),(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2047,Z4035,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1153 u151 151),(R u125 Z2735 125),(R Z4156 u124 124),(R Z1153 u151 151)⟩⟩,⟨⟨(R u1 Z207 1),Z1425,(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u1 Z207 1)⟩,⟨Z618,(R u98 (R u65 Z1692 65) 98),Z3944,Z618⟩,⟨Z960,Z2339,(R Z4055 u109 109),Z960⟩,⟨Z1196,(R u63 Z2814 63),Z1196,Z1196⟩⟩,⟨⟨Z300,(R Z1494 u95 95),Z3496,Z300⟩,⟨(R Z694 u142 142),Z1881,Z3985,(R Z694 u142 142)⟩,⟨(R u82 Z1012 82),(R Z2537 u114 114),(R Z4078 u126 126),(R u82 Z1012 82)⟩,⟨Z1229,(R Z2911 u128 128),Z1229,Z1229⟩⟩,⟨⟨Z353,Z1538,Z3896,Z353⟩,⟨(R u15 Z782 15),(R Z1979 u167 167),(R Z4016 u126 126),(R u15 Z782 15)⟩,⟨Z1076,(R (R Z2646 u119 119) u123 123),Z4110,Z1076⟩,⟨(R u18 Z1299 18),(R (R (R (R Z3017 u106 106) u114 114) u124 124) u126 126),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1390 u95 95) u123 123),(R (R Z3200 u61 61) u190 190),(R u1 Z102 1)⟩,⟨Z459,Z1646,(R Z3925 u76 76),Z459⟩,⟨(R u82 Z903 82),Z2064,(R Z4040 u109 109),(R u82 Z903 82)⟩,⟨Z1158,(R Z2749 u119 119),(R Z4160 u124 124),Z1158⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1445 u76 76) u124 124),(R u63 Z3269 63),(R u65 Z225 65)⟩,⟨(R u15 Z633 15),(R u98 Z1731 98),Z3949,(R u15 Z633 15)⟩,⟨Z964,(R (R (R Z2380 u106 106) u109 109) u126 126),Z4061,Z964⟩,⟨Z1212,(R u63 Z2821 63),Z1212,Z1212⟩⟩,⟨⟨(R u15 Z314 15),Z1504,Z3559,(R u15 Z314 15)⟩,⟨Z722,Z1905,Z3992,Z722⟩,⟨Z1046,(R u34 (R u18 Z2561 18) 34),Z4091,Z1046⟩,⟨Z1248,(R (R Z2934 u61 61) u185 185),Z1248,Z1248⟩⟩,⟨⟨Z388,(R u63 Z1557 63),Z3902,Z388⟩,⟨Z794,Z1991,Z4020,Z794⟩,⟨(R u82 Z1107 82),Z2654,(R Z4125 u109 109),(R u82 Z1107 82)⟩,⟨(R u82 Z1328 82),(R u63 Z3029 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1349,(R Z3093 u188 188),(R u65 Z25 65)⟩,⟨(R u1 Z417 1),(R u63 (R u15 Z1569 15) 63),Z3912,(R u1 Z417 1)⟩,⟨(R (R Z824 u76 76) u79 79),Z2011,Z4028,(R (R Z824 u76 76) u79 79)⟩,⟨(R u82 Z1119 82),Z2700,(R (R Z4131 u109 109) u124 124),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1400,(R u63 Z3236 63),(R u65 Z127 65)⟩,⟨(R u15 Z513 15),(R (R Z1656 u95 95) u128 128),(R Z3935 u76 76),(R u15 Z513 15)⟩,⟨Z917,(R (R (R u107 Z2222 107) u111 111) u123 123),Z4047,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),Z2795,(R Z4165 u124 124),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1471 u61 61) u157 157),Z3325,(R u65 Z237 65)⟩,⟨Z652,(R u107 Z1790 107),Z3958,Z652⟩,⟨(R u82 Z997 82),(R u112 (R u108 Z2474 108) 112),Z4067,(R u82 Z997 82)⟩,⟨Z1217,Z2897,Z1217,Z1217⟩⟩,⟨⟨Z332,Z1519,Z3670,Z332⟩,⟨(R (R u15 Z748 15) u143 143),(R u98 Z1942 98),Z4006,(R (R u15 Z748 15) u143 143)⟩,⟨Z1063,Z2623,(R Z4099 u124 124),Z1063⟩,⟨Z1267,(R Z2962 u123 123),Z1267,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1367 u155 155),(R u127 (R u125 Z3161 125) 127),(R u65 Z29 65)⟩,⟨(R u65 Z437 65),Z1606,(R Z3916 u124 124),(R u65 Z437 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2041,(R Z4032 u124 124),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1129,(R (R Z2726 u61 61) u181 181),Z4153,Z1129⟩⟩,⟨⟨Z159,Z1411,(R u63 Z3244 63),Z159⟩,⟨(R u107 Z554 107),(R u34 (R u1 Z1668 1) 34),(R (R Z3939 u76 76) u126 126),(R u107 Z554 107)⟩,⟨Z949,(R (R Z2300 u61 61) u173 173),Z4051,Z949⟩,⟨Z1190,(R (R Z2805 u114 114) u126 126),Z1190,Z1190⟩⟩,⟨⟨(R Z295 u66 66),(R u125 Z1482 125),Z3488,(R Z295 u66 66)⟩,⟨(R (R Z670 u79 79) u109 109),Z1852,Z3982,(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1009 82),Z2499,Z4075,(R u82 Z1009 82)⟩,⟨Z1225,(R (R Z2907 u119 119) u128 128),Z1225,Z1225⟩⟩,⟨⟨Z345,Z1529,Z3854,Z345⟩,⟨(R u15 Z778 15),(R u98 Z1949 98),Z4012,(R u15 Z778 15)⟩,⟨Z1072,(R (R Z2642 u119 119) u123 123),(R Z4104 u109 109),Z1072⟩,⟨Z1282,Z2972,Z1282,Z1282⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1381,Z3196,(R (R u65 Z34 65) u66 66)⟩,⟨(R u65 Z450 65),(R Z1631 u160 160),(R Z3922 u76 76),(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2051 112),Z4036,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1154 u151 151),(R u125 Z2743 125),(R Z4157 u126 126),(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1442 u124 124),(R u63 Z3265 63),(R u1 Z211 1)⟩,⟨(R u15 Z621 15),(R u98 (R u65 Z1694 65) 98),Z3945,(R u15 Z621 15)⟩,⟨Z961,Z2348,Z4057,Z961⟩,⟨Z1202,(R u63 Z2815 63),Z1202,Z1202⟩⟩,⟨⟨(R u15 Z308 15),Z1500,Z3498,(R u15 Z308 15)⟩,⟨Z718,Z1882,Z3986,Z718⟩,⟨Z1023,(R Z2538 u114 114),Z4080,Z1023⟩,⟨Z1231,Z2912,Z1231,Z1231⟩⟩,⟨⟨(R Z377 u136 136),Z1540,Z3899,(R Z377 u136 136)⟩,⟨(R u15 Z783 15),(R Z1982 u167 167),Z4017,(R u15 Z783 15)⟩,⟨(R u18 Z1077 18),Z2647,Z4111,(R u18 Z1077 18)⟩,⟨(R u82 Z1316 82),(R u63 Z3019 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1391 u123 123),(R (R Z3201 u61 61) u190 190),(R u65 Z115 65)⟩,⟨Z491,Z1649,(R Z3927 u76 76),Z491⟩,⟨(R u82 Z906 82),(R u107 Z2106 107),Z4042,(R u82 Z906 82)⟩,⟨Z1161,Z2753,(R Z4161 u126 126),Z1161⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1446 u76 76) u124 124),(R u63 Z3271 63),(R u65 Z226 65)⟩,⟨(R u15 Z634 15),(R (R (R (R u98 (R Z1745 u66 66) 98) u100 100) u106 106) u114 114),(R Z3951 u109 109),(R u15 Z634 15)⟩,⟨Z966,(R u63 Z2396 63),Z4062,Z966⟩,⟨Z1213,(R u63 Z2823 63),Z1213,Z1213⟩⟩,⟨⟨(R u15 Z317 15),Z1507,Z3613,(R u15 Z317 15)⟩,⟨Z723,(R u34 Z1911 34),Z3994,Z723⟩,⟨Z1051,Z2594,Z4092,Z1051⟩,⟨Z1259,(R (R Z2935 u61 61) u185 185),Z1259,Z1259⟩⟩,⟨⟨Z400,(R u63 Z1560 63),Z3903,Z400⟩,⟨Z817,(R (R Z2005 u111 111) u119 119),Z4021,Z817⟩,⟨(R u82 Z1109 82),Z2665,(R Z4127 u109 109),(R u82 Z1109 82)⟩,⟨(R u82 Z1329 82),(R u63 Z3031 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1363 u155 155),(R (R Z3094 u44 44) u188 188),(R u65 Z26 65)⟩,⟨(R u1 Z420 1),(R u63 Z1571 63),Z3913,(R u1 Z420 1)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,Z4029,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),(R (R Z2721 u61 61) u181 181),(R (R Z4132 u109 109) u126 126),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1401,(R u63 Z3241 63),(R u65 Z128 65)⟩,⟨(R u15 Z517 15),(R (R Z1657 u95 95) u128 128),(R Z3936 u76 76),(R u15 Z517 15)⟩,⟨Z935,Z2285,(R Z4048 u124 124),Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2800 u114 114) u126 126),(R Z4166 u126 126),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1473 u61 61) u157 157),Z3327,(R u65 Z238 65)⟩,⟨(R (R Z666 u79 79) u109 109),(R u107 Z1792 107),(R Z3959 u124 124),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z998 82),(R u112 (R u108 Z2479 108) 112),(R Z4069 u109 109),(R u82 Z998 82)⟩,⟨Z1218,Z2898,Z1218,Z1218⟩⟩,⟨⟨Z333,Z1520,Z3756,Z333⟩,⟨(R (R u15 Z749 15) u143 143),(R u98 Z1943 98),Z4008,(R (R u15 Z749 15) u143 143)⟩,⟨Z1064,Z2624,(R Z4100 u124 124),Z1064⟩,⟨Z1273,Z2965,Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1369,(R u127 (R u125 Z3163 125) 127),(R u65 Z30 65)⟩,⟨(R u65 Z443 65),(R Z1628 u160 160),(R Z3917 u126 126),(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2045 112),(R Z4033 u126 126),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1132,(R u125 Z2731 125),Z4154,Z1132⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z1413,(R u63 Z3245 63),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨(R u107 Z558 107),(R u34 (R u1 Z1669 1) 34),Z3942,(R u107 Z558 107)⟩,⟨Z950,(R (R Z2302 u61 61) u173 173),Z4052,Z950⟩,⟨Z1191,(R u63 Z2808 63),Z1191,Z1191⟩⟩,⟨⟨(R Z296 u66 66),(R u125 Z1491 125),Z3491,(R Z296 u66 66)⟩,⟨Z679,Z1866,Z3983,Z679⟩,⟨(R u82 Z1010 82),Z2512,Z4076,(R u82 Z1010 82)⟩,⟨Z1226,(R (R Z2909 u119 119) u128 128),Z1226,Z1226⟩⟩,⟨⟨(R Z347 u79 79),Z1532,Z3866,(R Z347 u79 79)⟩,⟨(R u15 Z779 15),(R u98 Z1950 98),(R Z4013 u124 124),(R u15 Z779 15)⟩,⟨Z1074,(R Z2644 u123 123),Z4108,Z1074⟩,⟨Z1285,Z2978,Z1285,Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1388 u95 95),(R (R Z3198 u61 61) u190 190),(R u1 Z99 1)⟩,⟨(R u65 Z452 65),Z1643,(R Z3923 u76 76),(R u65 Z452 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2052 112),Z4037,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1155 u151 151),(R u125 Z2744 125),Z4158,(R Z1155 u151 151)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1443 u76 76) u124 124),(R u63 Z3266 63),(R u1 Z213 1)⟩,⟨(R u15 Z622 15),(R u98 (R u65 Z1695 65) 98),Z3946,(R u15 Z622 15)⟩,⟨Z962,Z2349,Z4059,Z962⟩,⟨Z1210,(R u63 Z2817 63),Z1210,Z1210⟩⟩,⟨⟨(R u15 Z309 15),Z1501,Z3517,(R u15 Z309 15)⟩,⟨Z720,Z1894,Z3987,Z720⟩,⟨Z1038,(R Z2539 u114 114),(R Z4083 u109 109),Z1038⟩,⟨Z1234,Z2922,Z1234,Z1234⟩⟩,⟨⟨(R Z378 u136 136),(R Z1548 u126 126),Z3900,(R Z378 u136 136)⟩,⟨(R u15 Z785 15),(R Z1983 u167 167),Z4018,(R u15 Z785 15)⟩,⟨(R u18 Z1081 18),Z2652,(R Z4112 u124 124),(R u18 Z1081 18)⟩,⟨(R u82 Z1319 82),(R u63 Z3023 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1392 u95 95) u123 123),(R u63 Z3233 63),(R u65 Z117 65)⟩,⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R Z1653 u95 95),(R Z3928 u76 76),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨(R u82 Z907 82),(R (R Z2115 u106 106) u109 109),Z4044,(R u82 Z907 82)⟩,⟨Z1167,Z2755,Z4162,Z1167⟩⟩,⟨⟨(R u65 Z231 65),Z1447,(R u63 Z3273 63),(R u65 Z231 65)⟩,⟨Z637,Z1746,Z3955,Z637⟩,⟨Z967,(R u63 (R u15 Z2398 15) 63),(R Z4063 u124 124),Z967⟩,⟨Z1214,(R u63 Z2824 63),Z1214,Z1214⟩⟩,⟨⟨(R u15 Z320 15),Z1509,Z3639,(R u15 Z320 15)⟩,⟨(R u15 Z735 15),(R u98 Z1932 98),(R Z3997 u109 109),(R u15 Z735 15)⟩,⟨Z1052,(R Z2616 u179 179),Z4094,Z1052⟩,⟨Z1262,(R u125 Z2955 125),Z1262,Z1262⟩⟩,⟨⟨Z401,(R u63 Z1562 63),Z3905,Z401⟩,⟨(R u112 Z818 112),(R (R Z2008 u111 111) u119 119),Z4022,(R u112 Z818 112)⟩,⟨(R u82 Z1113 82),Z2680,(R Z4128 u109 109),(R u82 Z1113 82)⟩,⟨(R u82 Z1332 82),(R u63 Z3036 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
