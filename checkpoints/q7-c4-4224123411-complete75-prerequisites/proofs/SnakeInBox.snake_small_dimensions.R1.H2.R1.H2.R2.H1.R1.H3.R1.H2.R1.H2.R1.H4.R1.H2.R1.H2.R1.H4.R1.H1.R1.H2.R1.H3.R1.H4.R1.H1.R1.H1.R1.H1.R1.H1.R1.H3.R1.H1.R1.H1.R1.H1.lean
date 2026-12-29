import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2570354 : Store4 := (node (node (node (node (node (lf 90119) (lf 10994736874783114616842) (lf 183623811121166) (lf 136905574121688)) (node (lf 122887) (lf 11289920813158069854226) (lf 999917878962176198) (lf 3391789)) (node (lf 963870385950048390) (lf 11584825526706189451290) (lf 16242229475) (lf 3342685)) (node (lf 157232310468630) (lf 56630687883271) (lf 13429734148749316948012) (lf 126454307012636))) (node (node (lf 10134560903) (lf 1417261) (lf 63228026183699) (lf 1056833)) (node (lf 1812127763) (lf 4094074931) (lf 136903762043081) (lf 3473719)) (node (lf 1269787) (lf 35738222026797) (lf 127558852591782) (lf 3391851)) (node (lf 1482921) (lf 14564270279) (lf 140753663525096) (lf 126456320278586))) (node (node (lf 1812062219) (lf 26941189349415) (lf 6241820755) (lf 3350935)) (node (lf 7748434236364146507923) (lf 31339772698647) (lf 122610379350219) (lf 3547567)) (node (lf 120409073885339) (lf 864795044787683500) (lf 136904835915977) (lf 3252619)) (node (lf 100616656707719) (lf 12175328519691929477130) (lf 133605898215603) (lf 126458467762266))) (node (node (lf 7453250302387237781643) (lf 35737416622121) (lf 48934106488855) (lf 3490079)) (node (lf 5838659603) (lf 66524816023607) (lf 12839352759550854397980) (lf 3244369)) (node (lf 121508719730843) (lf 140750441906336) (lf 1630362445917274154) (lf 3539327)) (node (lf 3288670217) (lf 14027432139) (lf 136905641074869) (lf 3288670217)))) (node (node (node (lf 1204359) (lf 129204361732267) (lf 7583965257) (lf 7852499005)) (node (lf 11745222791) (lf 133602945179827) (lf 999917328870719638) (lf 3457327)) (node (lf 84628054252200188107210760) (lf 1414162721943142426) (lf 56631493189671) (lf 3228003)) (node (lf 1318945) (lf 127007083520135) (lf 132507057627309) (lf 102266795671606))) (node (node (lf 11208351879) (lf 4094042157) (lf 120410953392339) (lf 17249018097)) (node (lf 5570256915) (lf 4094074901) (lf 136903761928345) (lf 3359035)) (node (lf 6107144219) (lf 4094124077) (lf 62129454243913) (lf 3244397)) (node (lf 30239724216359) (lf 15638077641) (lf 1153054011597586640) (lf 117660629778496))) (node (node (lf 5033385995) (lf 1360113478899417126) (lf 14564368595) (lf 3547567)) (node (lf 117108257235091) (lf 1396146674501828630) (lf 999920078253867210) (lf 3342661)) (node (lf 981870491076804746) (lf 35738222010417) (lf 132506789159081) (lf 3539321)) (node (lf 127005875364007) (lf 129207314768011) (lf 1099011914909499570) (lf 1884262))) (node (node (lf 95118293049483) (lf 62126769446953) (lf 1540279456911376406) (lf 3178789)) (node (lf 5838921751) (lf 66524816023605) (lf 121510666338460) (lf 3342675)) (node (lf 121508719730837) (lf 178126521466952) (lf 129758144512202) (lf 117657945423896)) (node (lf 15637749927) (lf 14832771277) (lf 66528306077753) (lf 15637749927)))) (node (node (node (lf 1006706695) (lf 102816082649227) (lf 131955422757064) (lf 1711438234930348092)) (node (lf 87970460827784) (lf 133603213631667) (lf 66526426882121) (lf 3211569)) (node (lf 119307280507017) (lf 102816351084699) (lf 1612345298024710182) (lf 3424615)) (node (lf 1297071879269613592) (lf 1646665) (lf 62129722695729) (lf 1490998))) (node (node (lf 13356032135) (lf 12684992683) (lf 133605361377491) (lf 3162371)) (node (lf 12013707411) (lf 16443154611) (lf 1794139) (lf 3522875)) (node (lf 3959644171) (lf 4362575901) (lf 66528037642313) (lf 3457393)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 63228563054643) (lf 128655746220096))) (node (node (lf 11476770955) (lf 96218744414351) (lf 16443449557) (lf 3277077)) (node (lf 954862087519248530) (lf 12282380454) (lf 990912328639266970) (lf 3293515)) (node (lf 1286173) (lf 11806492703664571351088) (lf 1117020816129196200) (lf 3391869)) (node (lf 1035927981531660455) (lf 128657491845258) (lf 7852679253) (lf 2031736))) (node (node (lf 13758734477) (lf 32439284441139) (lf 119311441748119) (lf 3309861)) (node (lf 118207768879251) (lf 66524816023577) (lf 14967062742) (lf 3490135)) (node (lf 8117414157133615939732) (lf 14228750536) (lf 1062978719843958954) (lf 128653061865496)) (node (lf 32438747504683) (lf 14832738445) (lf 13872528070710125068344) (lf 32438747504683)))) (node (node (node (lf 2617434119) (lf 837765199746654346) (lf 63228026200147) (lf 2097374)) (node (lf 114359947870344) (lf 1089971177462849682) (lf 66526426767385) (lf 3309875)) (node (lf 972865490711134356) (lf 846779546229620890) (lf 127008828350631) (lf 3211625)) (node (lf 12953329817) (lf 5973352521) (lf 13577380161132188794928) (lf 136351656640566))) (node (node (lf 13490135177) (lf 15906349229) (lf 981902380739747986) (lf 3260675)) (node (lf 14161207443) (lf 1098981675319574676) (lf 1558296054712647754) (lf 3440961)) (node (lf 102814874558611) (lf 103916399665309) (lf 13282196226605859799080) (lf 3506547)) (node (lf 10847144912192706764806) (lf 7181393995) (lf 1666395090623021106) (lf 119861129461846))) (node (node (lf 13624270987) (lf 11745411214) (lf 16443416725) (lf 3359007)) (node (lf 3691192343) (lf 35737953558581) (lf 6241869901) (lf 3440975)) (node (lf 121506840682651) (lf 141300197728417) (lf 59930564976683) (lf 3408255)) (node (lf 1384489) (lf 5167996941) (lf 13724918087124272185396) (lf 131957099724906))) (node (node (lf 3154239499) (lf 63225878470707) (lf 122609976631495) (lf 3309863)) (node (lf 118209782145171) (lf 33539064487979) (lf 194621209362531) (lf 3391835)) (node (lf 2214813719) (lf 56630687899719) (lf 7315742797) (lf 102265050841116)) (node (lf 58827831894059) (lf 5436399631) (lf 141303956185305) (lf 58827831894059))))) (node (node (node (node (lf 155655) (lf 10994736881380184383498) (lf 183623408467982) (lf 140754200363224)) (node (lf 3154239495) (lf 11289920815357093109778) (lf 999917878962176150) (lf 3359023)) (node (lf 1253401) (lf 1414163272303001642) (lf 16242262243) (lf 3318163)) (node (lf 157232310468622) (lf 12027736550504451858438) (lf 132507057873101) (lf 131951865233436))) (node (node (lf 11208302727) (lf 3288703019) (lf 12470404365078758055954) (lf 8658034801)) (node (lf 3422740499) (lf 7852171315) (lf 119311441666201) (lf 3506487)) (node (lf 1946378259) (lf 35738222026781) (lf 127008761233574) (lf 3457387)) (node (lf 1482925) (lf 15638012103) (lf 132506990739664) (lf 128655343566906))) (node (node (lf 2885804043) (lf 26941189349391) (lf 7852433491) (lf 3449251)) (node (lf 10182981059645553156114) (lf 30239992635415) (lf 121510733439179) (lf 3178821)) (node (lf 120409073868947) (lf 851282596235411612) (lf 136904835915945) (lf 3375481)) (node (lf 127005875314855) (lf 129207314784459) (lf 134156727894226) (lf 128657491050586))) (node (node (lf 1207006483456303114) (lf 62125695688745) (lf 47834326425623) (lf 3522847)) (node (lf 47832446984211) (lf 66524279136297) (lf 121510733455517) (lf 3342673)) (node (lf 103914654638221) (lf 17181450400) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 7046832169) (lf 14832738507) (lf 134706416484532) (lf 7046832169)))) (node (node (node (lf 1204363) (lf 102815948431499) (lf 1513271052884082760) (lf 7315628093)) (node (lf 95667109314694) (lf 102816485367955) (lf 1777753) (lf 3506479)) (node (lf 84122774184073) (lf 103916399648939) (lf 1612345848116297798) (lf 3309923)) (node (lf 2214830105) (lf 127008023044231) (lf 130307833036972) (lf 105565330604086))) (node (node (lf 13355835527) (lf 7315267629) (lf 133605092925651) (lf 17249018049)) (node (lf 5570453523) (lf 7852236853) (lf 1117012018962530504) (lf 3391803)) (node (lf 50031738724379) (lf 4094124061) (lf 62129454243881) (lf 3342701)) (node (lf 56628003282983) (lf 14027399305) (lf 1990771) (lf 119859653066816))) (node (node (lf 5033517067) (lf 1360113478899417102) (lf 14832804051) (lf 3383707)) (node (lf 99516339658901) (lf 1396146674501730326) (lf 8191345281055680184474) (lf 3293511)) (node (lf 981886983818403986) (lf 35738222010401) (lf 136904835670185) (lf 3187075)) (node (lf 127005338427527) (lf 128657491853515) (lf 133605831098546) (lf 1917034))) (node (node (lf 112710479093899) (lf 11216124826914795126824) (lf 1540278906820018198) (lf 3195173)) (node (lf 47832446984199) (lf 66524279119897) (lf 121510666272924) (lf 3359063)) (node (lf 121508719730829) (lf 1679561) (lf 129758144512170) (lf 119856968712216)) (node (lf 15637749897) (lf 15906513101) (lf 66528305946681) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 129205167055019) (lf 1728595) (lf 1711438234393477180)) (node (lf 936836692953890952) (lf 133602945163411) (lf 48934106505241) (lf 3244337)) (node (lf 119307280490633) (lf 103366643826858) (lf 128108608643271) (lf 3457383)) (node (lf 10805813401) (lf 5436416071) (lf 62129454063665) (lf 126456051843126))) (node (node (lf 1188989886728839174) (lf 11611234445) (lf 120410953375891) (lf 3187075)) (node (lf 14161191059) (lf 12685058197) (lf 51133398278219) (lf 3350935)) (node (lf 6107127819) (lf 106115557187765) (lf 66528037642281) (lf 3482023)) (node (lf 56628003266567) (lf 1663051) (lf 1666395641519816786) (lf 131954281152576))) (node (node (lf 13624254603) (lf 96218677297294) (lf 14564368533) (lf 3211543)) (node (lf 1237015) (lf 12282380438) (lf 999919527894007962) (lf 3342667)) (node (lf 33537319477275) (lf 11806492703664571351072) (lf 1117024664621220008) (lf 3416479)) (node (lf 1035923583082487942) (lf 1679437) (lf 7852679221) (lf 128658296356966))) (node (node (lf 112711552966797) (lf 63225610018867) (lf 122610110881991) (lf 3326245)) (node (lf 100615582834823) (lf 66524279021593) (lf 1859683) (lf 3539287)) (node (lf 8117414157133615939724) (lf 1630279) (lf 129207784521898) (lf 131951596797976)) (node (lf 58827026571307) (lf 15906480269) (lf 13872528070709319761976) (lf 58827026571307)))) (node (node (node (lf 4764917767) (lf 1053944579064430763) (lf 63228026216531) (lf 2105473)) (node (lf 114359947853960) (lf 1089973376486105234) (lf 12691900403601361141784) (lf 3359031)) (node (lf 972861642219094152) (lf 102816283967642) (lf 127558852821190) (lf 3309929)) (node (lf 105563922071704) (lf 7047094345) (lf 13577380161131920359472) (lf 105565599039546))) (node (node (lf 13490266249) (lf 15906218125) (lf 1089988771796639890) (lf 3285391)) (node (lf 12013756563) (lf 1499191) (lf 1558296054712647706) (lf 3473729)) (node (lf 120407060603027) (lf 103916399599773) (lf 136905372803303) (lf 3539315)) (node (lf 100617059377319) (lf 6107521035) (lf 134706483716307) (lf 1753174))) (node (node (lf 11476885643) (lf 96218677297294) (lf 1761367) (lf 3408159)) (node (lf 5838675991) (lf 66524279136309) (lf 6241869853) (lf 3457359)) (node (lf 103914386186389) (lf 12953551008) (lf 58830516477995) (lf 3441023)) (node (lf 3288670247) (lf 6241787981) (lf 136905641320661) (lf 136355146301546))) (node (node (lf 122891) (lf 63225610002451) (lf 122609976631447) (lf 3162411)) (node (lf 118209782145159) (lf 33539064487963) (lf 194621209395299) (lf 3473755)) (node (lf 2214813711) (lf 6912925767) (lf 7315742765) (lf 105563585773596)) (node (lf 58827026554891) (lf 5033746447) (lf 1153058410180968664) (lf 58827026554891))))) (node (node (node (node (lf 141838208024582) (lf 102816082665643) (lf 1712209) (lf 7852630109)) (node (lf 385039) (lf 102816619602099) (lf 972895731106496662) (lf 3408175)) (node (lf 84628054144109948558278664) (lf 1414163272303001626) (lf 1892455) (lf 3514795)) (node (lf 157232310435854) (lf 127008023060679) (lf 132507057873069) (lf 136349911810076))) (node (node (lf 13355786375) (lf 4094009387) (lf 12470512451469814947858) (lf 8658034753)) (node (lf 5570224147) (lf 4094107701) (lf 136903762043033) (lf 3522871)) (node (lf 1946378251) (lf 4362575931) (lf 1908841) (lf 3539307)) (node (lf 12081004712) (lf 13490512009) (lf 140753663525072) (lf 131953878499386))) (node (node (lf 5033287691) (lf 26941189316623) (lf 6241853525) (lf 3482023)) (node (lf 86321931657363) (lf 11437233557518980268054) (lf 122610245066955) (lf 3227973)) (node (lf 120409073868939) (lf 864795044384964764) (lf 136905372803273) (lf 3424633)) (node (lf 127004935774343) (lf 120410282221707) (lf 134156727894194) (lf 131956025983066))) (node (node (lf 10537246859) (lf 62126769446959) (lf 1540279456911474758) (lf 3178785)) (node (lf 3691175943) (lf 66524279136281) (lf 121510733389981) (lf 3162451)) (node (lf 121508719763613) (lf 630857) (lf 130307900334251) (lf 100065759117336)) (node (lf 7046897705) (lf 15906480331) (lf 136355885252788) (lf 7046897705)))) (node (node (node (lf 9799024774) (lf 129205167038635) (lf 16174948557) (lf 1711438234930479196)) (node (lf 10805698697) (lf 133603213615283) (lf 66526426882133) (lf 3522863)) (node (lf 119307280507029) (lf 103916399648923) (lf 1612345848116297766) (lf 3342691)) (node (lf 4362346525) (lf 117661167575174) (lf 131957301805228) (lf 117659958689846))) (node (node (lf 11208417415) (lf 7315365933) (lf 118211795902611) (lf 17248952513)) (node (lf 10134659219) (lf 12685058227) (lf 977398781112287384) (lf 3473723)) (node (lf 3959644179) (lf 4362575925) (lf 66527500755017) (lf 3285391)) (node (lf 56628540153895) (lf 15638143177) (lf 64329148555315) (lf 1572928))) (node (node (lf 9597722763) (lf 1360113478899384334) (lf 16443416787) (lf 3211529)) (node (lf 117108525703317) (lf 1396146124410372118) (lf 999920078253867162) (lf 3342663)) (node (lf 981886983818403978) (lf 35738221944865) (lf 1117024664621465800) (lf 3219847)) (node (lf 127005875298439) (lf 119860459298954) (lf 2007157) (lf 1966192))) (node (node (lf 11611119757) (lf 11216124835161333661736) (lf 122610110882003) (lf 3227941)) (node (lf 84023517546404981246148614) (lf 35737953443865) (lf 121510263619740) (lf 3424599)) (node (lf 6936696433977169445004) (lf 1745097) (lf 1062978719843958954) (lf 1245208)) (node (lf 127554691580040) (lf 14027432077) (lf 13872528070710125199448) (lf 127554691580040)))) (node (node (node (lf 2617368583) (lf 129204361715851) (lf 50033618231379) (lf 3129472)) (node (lf 114358739894408) (lf 133603213598867) (lf 66526426882073) (lf 3162419)) (node (lf 720660063086346376) (lf 103366643826842) (lf 128108608643239) (lf 3506535)) (node (lf 106113677893785) (lf 5973286983) (lf 13577380161132188991568) (lf 128655075131446))) (node (node (lf 10268778631) (lf 15906218155) (lf 133605092909203) (lf 3195139)) (node (lf 10403111059) (lf 16443220149) (lf 51133398278171) (lf 3375425)) (node (lf 6107389979) (lf 106115557187757) (lf 13282160193960348811304) (lf 3391859)) (node (lf 56628540137479) (lf 6107537483) (lf 1666395641519816754) (lf 133053792796736))) (node (node (lf 10403045515) (lf 11745444006) (lf 16443482325) (lf 3490073)) (node (lf 1677910035) (lf 12282282134) (lf 1810525) (lf 3359055)) (node (lf 51129505521691) (lf 11806492703664571285536) (lf 1925227) (lf 3359103)) (node (lf 1035927981128999046) (lf 5436448843) (lf 8121131093) (lf 131956831289446))) (node (node (lf 918828892453707914) (lf 63225878454323) (lf 122610110881943) (lf 3162407)) (node (lf 118207768879239) (lf 94300641436780481642561560) (lf 63229100089443) (lf 3342681)) (node (lf 8117414155484147122316) (lf 5839069255) (lf 1941613) (lf 136349643374616)) (node (lf 58827831877675) (lf 8707854109071898132620) (lf 141303956283609) (lf 58827831877675)))) (node (node (node (lf 4765048839) (lf 1053937981860438154) (lf 50033618214931) (lf 1056889)) (node (lf 1204243) (lf 1482805) (lf 136903762043093) (lf 3408183)) (node (lf 972865490711134344) (lf 1548349) (lf 127558852821158) (lf 3342697)) (node (lf 160532187676712) (lf 7047159881) (lf 132507057856721) (lf 119859250413626))) (node (node (lf 900812294652502150) (lf 1062952877763674252) (lf 1089990970819895442) (lf 3293443)) (node (lf 14161240211) (lf 31339772796967) (lf 1558296054712582170) (lf 3506497)) (node (lf 102814874558603) (lf 106115557138589) (lf 132506789404873) (lf 3309941)) (node (lf 96218610196615) (lf 7181262859) (lf 134706483716275) (lf 131955757547606))) (node (node (lf 13624369291) (lf 35737416622125) (lf 48934106587207) (lf 3440927)) (node (lf 47832447000599) (lf 35737953558569) (lf 6241820701) (lf 3490127)) (node (lf 121506572230805) (lf 17181450428) (lf 1630362445917470794) (lf 3473791)) (node (lf 3825541159) (lf 7315529805) (lf 136905641320629) (lf 133057014022256))) (node (node (lf 3154239499) (lf 63225878437907) (lf 118211661586583) (lf 3244331)) (node (lf 819738705199775878) (lf 33539064422427) (lf 133606435250403) (lf 3490139)) (node (lf 2214780943) (lf 5839052807) (lf 7584194637) (lf 119857237147676)) (node (lf 58827831861259) (lf 183623811153990) (lf 140754200461544) (lf 58827831861259))))) (node (node (node (node (lf 1138823) (lf 96218878664843) (lf 7583965261) (lf 7852630077)) (node (lf 11745222795) (lf 100617462112403) (lf 999917878962077846) (lf 3440943)) (node (lf 84628054252200188107210772) (lf 1414163272302936090) (lf 57731273482279) (lf 3162467)) (node (lf 157231907782670) (lf 118210990497927) (lf 130307900154029) (lf 1425454))) (node (node (lf 10134610055) (lf 7315234859) (lf 12470512453668838203410) (lf 8657969217)) (node (lf 3422773267) (lf 7852204085) (lf 136903762026649) (lf 3211577)) (node (lf 3959660571) (lf 4094124085) (lf 66528037642343) (lf 3178861)) (node (lf 1368103) (lf 14564335817) (lf 140753663492304) (lf 136351925076026))) (node (node (lf 2885902347) (lf 25841409253391) (lf 7852499029) (lf 3514795)) (node (lf 99516071190675) (lf 1396146674501828646) (lf 122610245001371) (lf 3293509)) (node (lf 837755303000948874) (lf 1581121) (lf 136905372803241) (lf 3449251)) (node (lf 100617059360903) (lf 129206375243915) (lf 134156727763122) (lf 136354072559706))) (node (node (lf 11610988683) (lf 62126769446957) (lf 1540279456911474710) (lf 3277089)) (node (lf 5838659591) (lf 35737953542169) (lf 121510666338508) (lf 3293523)) (node (lf 103914386137229) (lf 696397) (lf 129207851638955) (lf 105563317338136)) (node (lf 11342766217) (lf 13758980237) (lf 2039929) (lf 11342766217)))) (node (node (node (lf 1105927) (lf 129204227498123) (lf 16174948553) (lf 1711438234930479164)) (node (lf 14027071631) (lf 102816619585683) (lf 48934106603545) (lf 3178801)) (node (lf 119307817394327) (lf 103916399583387) (lf 1612345848116068390) (lf 3408231)) (node (lf 4362346521) (lf 126457260597382) (lf 1974385) (lf 119858981978166))) (node (node (lf 13355901063) (lf 90673421238059478307651596) (lf 133605361361107) (lf 141303889133760)) (node (lf 10403094675) (lf 12148170901) (lf 1117012018828214424) (lf 3506491)) (node (lf 6107127827) (lf 4362575917) (lf 66527500754985) (lf 3375473)) (node (lf 30239724199943) (lf 15638012041) (lf 64329148424243) (lf 126456722931776))) (node (node (lf 10403029131) (lf 1360112928808026126) (lf 14832836821) (lf 3293453)) (node (lf 954862087250813074) (lf 100617327796375) (lf 999920078253801626) (lf 3244363)) (node (lf 981886983751221386) (lf 35737953509409) (lf 1080992019110232232) (lf 3375485)) (node (lf 819750800968704134) (lf 128656552321162) (lf 8121131123) (lf 1982578))) (node (node (lf 13758603405) (lf 1466419) (lf 119311441748167) (lf 3260709)) (node (lf 100615582834835) (lf 66524816023593) (lf 14967070935) (lf 3473751)) (node (lf 8117288054694580748428) (lf 1745101) (lf 129758144315562) (lf 126454038577176)) (node (lf 1400875) (lf 15906611405) (lf 13872528070710125199416) (lf 1400875)))) (node (node (node (lf 4764852231) (lf 129205167022219) (lf 63227757764691) (lf 2105567)) (node (lf 114359947870348) (lf 837769598330101906) (lf 66526426865689) (lf 3277107)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 128108608413863) (lf 3178857)) (node (lf 12953329821) (lf 7047028807) (lf 13577380161132188991536) (lf 131953610063926))) (node (node (lf 11342651529) (lf 12684992653) (lf 133605361344659) (lf 3227907)) (node (lf 12013723795) (lf 16443154581) (lf 50033349713947) (lf 3408193)) (node (lf 85232590957988797898440714) (lf 106115557187741) (lf 13282196222757367775272) (lf 3424627)) (node (lf 10847144907794660253702) (lf 7181279307) (lf 1666395641519685682) (lf 136352327729216))) (node (node (lf 11476787339) (lf 11745443982) (lf 14832803989) (lf 3244315)) (node (lf 1677910023) (lf 100617260679318) (lf 6241869909) (lf 3408207)) (node (lf 51131384569883) (lf 11806492703664302850080) (lf 59930565173291) (lf 3383707)) (node (lf 1035927981531652230) (lf 6241755211) (lf 8121131061) (lf 136354877866086))) (node (node (lf 1171471) (lf 32439284424723) (lf 119311441649815) (lf 3211559)) (node (lf 118209782161559) (lf 1531963) (lf 194620672491619) (lf 3359067)) (node (lf 8117414157133615890572) (lf 6912811079) (lf 7584194667) (lf 100066027552796)) (node (lf 32438747488267) (lf 5436432399) (lf 136905641238745) (lf 32438747488267)))) (node (node (node (lf 9597689991) (lf 1053944578930204810) (lf 63227757748243) (lf 1056881)) (node (lf 1812111379) (lf 3825639475) (lf 119311441764505) (lf 3424567)) (node (lf 972865490711117960) (lf 35738222026805) (lf 1044962122311188646) (lf 3359083)) (node (lf 1417385) (lf 14027399367) (lf 1153054011597586640) (lf 1523770))) (node (node (lf 1138699) (lf 1433647) (lf 5973385299) (lf 3326211)) (node (lf 14161436819) (lf 31339772796951) (lf 1558295504352788506) (lf 3522881)) (node (lf 120407060603019) (lf 106115557073053) (lf 132506789404841) (lf 3342709)) (node (lf 127005338443943) (lf 58829979607051) (lf 134706483585203) (lf 1785946))) (node (node (lf 13624500363) (lf 62125695688749) (lf 48934106587159) (lf 3473695)) (node (lf 3691175955) (lf 35737953558553) (lf 6241755165) (lf 3539279)) (node (lf 103914386186381) (lf 140750441906336) (lf 1630362445917470762) (lf 3506559)) (node (lf 3825606697) (lf 7315628109) (lf 134706483601589) (lf 136355548954736))) (node (node (lf 3154239495) (lf 11289668611578937106450) (lf 122609976533143) (lf 3309867)) (node (lf 963853893275631750) (lf 32439015923739) (lf 15705358563) (lf 3244381)) (node (lf 1812127759) (lf 6912794631) (lf 7584194605) (lf 1277980)) (node (lf 10994520702001000833034) (lf 183623811153934) (lf 140754200461528) (lf 10994520702001000833034))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19623f0c3a706e1 0x1f8e35a86598eae 0x149c3e847e58302 0x1d5c35a47e78f92) (w 0x1fae09a81808fd3 0x1af235fc6490d7d 0x1af633083570c8e 0x1d123f6c1210629)) (q (w 0x1ae635c87458e8e 0x146a3f7c1350f3d 0x128c1b847f189fa 0x1a0e3ab86828fe7) (w 0x1e823fac5270bd9 0x18523fbc7c1026a 0x1d523fcc64b0eaa 0x1d5c35447fb8eae))) (q (q (w 0x1ff632287128d53 0x1fec3a147ff8a22 0xc4a400c6150ff7 0x7a42a948038426) (w 0x201e1f087e0900b 0xb4a404c7570e5d 0x198a405c0ef0526 0x84c12d480d8c92)) (q (w 0x20460d88248901f 0xb4a409c1ef062d 0x71c16a48158522 0x1cba40cc0f3102f) (w 0x9941ab46838d06 0x20763af86149037 0x198c30a86490ec1 0x1a24399865e8cc7)))) (q (q (q (w 0x208606982d2903f 0x1444411c1a705ad 0x209e07a8486904b 0x92a414c1350305) (w 0x72c290482b83f2 0x20be14a800c905b 0x19a434ac74b0d29 0xb1a418c19d0502)) (q (w 0xc941a8483385c2 0x175c193860e906b 0x14cc2cb48378c3a 0xe9c243483984c6) (w 0x1642b7483b873e 0x20fe18e87ec907b 0x1b12420c6a90d69 0x13841b486ff0e82))) (q (q (w 0x210e0e4851c8dff 0x1b6a422c4a50c05 0xbfc16646db8e66 0x1b7638286dc908f) (w 0x1ada321c6430d3d 0x32424c7510ea6 0x1bda425c13b027e 0x191c357484d8eae)) (q (w 0x21463a986aa909f 0x213c37e48538cb6 0x4e409e800c909f 0x2136426874e90ab) (w 0x19cc1b486410d91 0x1d6e3ad861490af 0x9523f9c49f0fe5 0x10c424048598392))))) (q (q (q (q (w 0x2176322868890b7 0x52a42fc6bb049a 0x1a6a0a5c14d0016 0x1ae42f8414d8eae) (w 0x21860a686b48d37 0x1a8a431c26f0609 0x198416586a38c8e 0x1bb63a386ec90cb)) (q (w 0x1baa433c4690cba 0x190c32e46eb8eae 0x198435182cc90d3 0x21ae399875c8d47) (w 0x934436c6150d12 0x1a36324868c90df 0xb5a438c20704ad 0x1d4c3a848738392))) (q (q (w 0x191e323866090eb 0x69243bc4a50bfd 0xb843e8487983d2 0x19aa43dc7910f5a) (w 0x1a9e0ce86a70e9a 0x19bc141863b0d2d 0x67432086728c77 0x19ce19a835c8c83)) (q (w 0x17fc30185dd10f1 0xc5402d831290f3 0x21fe108800c90fb 0x84c12a48818f0e) (w 0x2216109856e9107 0x1a72443c0bb0019 0x13f42b5469d90a2 0x217e42f83549113)))) (q (q (q (w 0x1be2445c7570da9 0x13f42e5488d8ea6 0x224636d865e911f 0x1f42449c61d0fa1) (w 0x18943e848958c46 0x14fc29048978f5a 0x5a40684899837e 0x612159c2b308ae)) (q (w 0x1a2634486450cbe 0x96a44dc8670309 0x1fa43aa489d8392 0xcc43aac61506aa) (w 0x2286293850e913f 0x1f2a35ec6bd0309 0xabc06848a389ea 0x229e272816e914b))) (q (q (w 0x22a63bf81290f7d 0x120a455c6890499 0x22be24f88ad885a 0x1542458c1e90b4d) (w 0x22ce2d285a10752 0x1d7a45ac1bb04b1 0x1986330875f8e0a 0x1f3245bc6630309)) (q (w 0xa141894895912a 0xa3c16948b98666 0xeb42d348bb81de 0x191439848bd874e) (w 0x1742b78502917f 0x1dfc26d87be9183 0x231629e83b09187 0x231e11882390add)))))) (q (q (q (q (q (w 0x1c7a464c3eb0b19 0x7e418347578eae 0x1a0c2cb48cb8656 0x1cde3a387368d07) (w 0x233602880570121 0x162a467c5750b41 0x169c2d088d187d6 0x1c7e3f4871e91a7)) (q (w 0x1f023f4c84906a5 0x1d3a424c78f0362 0x9bc18947578eae 0x1d2c31848d583de) (w 0x674002866911af 0x236e0f981fb11b3 0x93a46ec7530e69 0x69c28848df83f2))) (q (q (w 0x1cd43a9870e91c3 0x1cd622980d08e1f 0x18c631986310009 0xb32319c5cf0b6d) (w 0x1a7613c83030d3a 0x1aae35587530d09 0x238e16f82e10ee9 0x204a472c34306b9)) (q (w 0x19243584813863a 0x1ac60d885108c93 0x1a82473c6a90e9d 0x1742b946458c8a) (w 0x1642b948e980b6 0x202436a48eb80ae 0x1a0e341824a8dab 0x20260a1843309a5)))) (q (q (q (w 0x1c8a476c1430999 0x1ab635688ef8e66 0x8c412b48f18ac6 0x1916322871291e7) (w 0x158247ac2790609 0x1ab418348f783f2 0x1d4c39046ad8ac2 0x23e632483028e43)) (q (w 0x1b9247dc1b1058d 0xe8c0f646e58e96 0x15dc30948fd874a 0x240617287b691ff) (w 0x1662481c43109a5 0x1d1c38849058aee 0x241e195877a8e23 0xdc2484c44f06e1))) (q (q (w 0x12542f8490b8896 0x1ebc27a87b0921b 0x143c32282ca921f 0x244647785608c8b) (w 0x184a489c85d0495 0x1b0a325c64b0e9e 0x235e1b4800511ae 0x2456138827711b1)) (q (w 0xad42f24917835e 0x246e14882d69233 0xc5a48ec2910635 0x215c0ce491f866a) (w 0xee01d837090af 0x13aa490c3a10719 0x120a274c4e906de 0x1fcc41344eb8862))))) (q (q (q (q (w 0x248e22a85c2904f 0x120a492c42f099a 0x672493c4890742 0xfc404a463b8c76) (w 0x3ec006492987d2 0xf8c266492b81f2 0xc340a3492d89a6 0x36c0c0492f8176)) (q (w 0x24ce14885ca9263 0xb4a49ac5190a01 0x1d4c32d4937850e 0x18543fd85f09273) (w 0x1d6249ec5cf1277 0x185425c893f911a 0xed41dd88d69283 0x251642983069287))) (q (q (w 0xf3a4a3c1271262 0x252626684c900ba 0x252e310833106a5 0x1a6e312869b06a5) (w 0x1bda4a6c3ef0b15 0x1682325c4b90c96 0x15dc2ae46f78c5a 0x941d2803c929f)) (q (w 0x254e29d85a692a3 0x6541af49558c2e 0x1be649c86f892af 0x24e609a84bd0fd6) (w 0x256620e841511ad 0x256e1dc81290979 0x12e439187330df5 0x692391c3b90ac6)))) (q (q (q (w 0x6fc4aec00d040e 0x16241b8495f8396 0xc4a4b0c8bd0b42 0x6024b1c2b1056a) (w 0x7c01e4965824e 0x60a4b3c09b012e 0x214330c6150cc2 0x25ae14885c492d3)) (q (w 0x170c2e582b10bc9 0x1a7c3a3875a92db 0x198c0c0469f8592 0x25be2c281a48e8f) (w 0x182433c8670301 0x85c48e497180ca 0x70c29f851c92e7 0x25de3ac861492eb))) (q (q (w 0x183c4bcc7510ea6 0x18543af86f092f7 0xdec4bec4690ebf 0x26061c7848492ff) (w 0x1d624c1c1c105a9 0x18323a8c7510ea6 0x1b241b4475992f2 0x261601a81148d93)) (q (w 0x15ca4c3c0e912f9 0x21ac389498989e6 0x18ac30c47138c2a 0x262e314861890d7) (w 0x184a378c7050de1 0x20ba3a8c6150ea2 0x19243b0498d842e 0x264630a8309131f))))))) (q (q (q (q (q (q (w 0xd8a4c9c38f0901 0x1b0435249958332 0x120401784828d4b 0x265e19583048d83) (w 0x264a4ccc6a50599 0xbc16a49938d82 0x18524cec0311337 0x1cc4399875d8eba)) (q (w 0x74a399c5950e63 0xb44169899f805a 0xb4c0d0899e9343 0x3a40c0499f85a2) (w 0x1c1c3a586c29347 0x149c28546c386d2 0x269e05c82d2934b 0x14724d4c5430c05))) (q (q (w 0x17124d5c5430386 0x26a4d6c5dd0512 0x1b141b449af8312 0x1474018838c8d8b) (w 0x148a4d9c51b1363 0x17ea402c51b100a 0xc224dac53b0c52 0x11d443c49b7826a)) (q (w 0x26ee0f4854e9373 0x26f62ee82890b8d 0xda24dfc1350979 0xf0c26443698d8e) (w 0x18543fd85f28d8f 0x1fee27985c28be7 0x264a4e0c40d0b49 0x1c1437e49c3893a)))) (q (q (q (w 0x27160a284d28dfb 0xf324c7c98f0c29 0x3a416449c7800e 0x15a402f83cc9393) (w 0x263c18249cb8ad6 0xdcc0698484931f 0x273e18e835c939b 0x24fe30a893f0975)) (q (w 0x16824e8c3370629 0xdec1fe49d38a4a 0x275e0d3850c93ab 0x2766169802d05a1) (w 0x240a452c0b11149 0x115448c490389de 0x1fd631187f493b7 0x260a457c0f1115d))) (q (q (w 0x188c41c498381e6 0x227e310889e9073 0x1231ec63d0009 0x18d4002463f8c7e) (w 0x18de31b80048c6b 0x672002c6390009 0x19ac0ce46398cd2 0x19ae336819c8cd3)) (q (w 0x672336c66f0339 0x1a04117419d8ce2 0x18563b08614845f 0x1952117c753045d) (w 0x1d2c38346558e0a 0x19c63a586748cdf 0x18d233ac74b0cf5 0x1d3433446358e9a))))) (q (q (q (q (w 0x19ee3a087088cd3 0x19aa31bc7410c6d 0x1d04362466b8e82 0x1639680048d03) (w 0x193a336c72d0cd9 0x1c0c365464f8e06 0x1b2e38186d08d8b 0x18f2368c7030dcd)) (q (w 0x1c0c1b4463d8e06 0x18fe359863e86d3 0x2302359c6211069 0x62c4a346e780b6) (w 0x124424683688e07 0x11ac0bf84028e0b 0x223437686db097e 0x1c1e4bb875b0eba))) (q (q (w 0x265a384c3b913a9 0xd242f7472d8256 0x21d43a185970c1e 0x1d744bb87f9117e) (w 0x1d2e01181d28e83 0x16923a6c32306a5 0xe6442b475387de 0x14b429788568ec3)) (q (w 0x230602d821c906b 0xc6c18a82310439 0x265e00580bd128f 0x12ea4eec7f90d69) (w 0x16624efc611107e 0x1be40c149e18e62 0x279631e869893c7 0x248a382c7050339)))) (q (q (q (w 0x11342e549238896 0x22440c149e78b8a 0x27ae197864093d3 0x4ac309884d0979) (w 0x26d24f6c32b09b6 0xdd446b49ef8bb6 0xcfc1b049f186fa 0x27d626d895a93e7)) (q (w 0x10e23fdc4130ff5 0x2fc21c49f78172 0x27ee4ee835693f3 0x171a4fec63f0dd1) (w 0x7d442b49ff8826 0x27862bb89e09403 0x1842501c38b0911 0x3643a34a0590ea))) (q (q (w 0x282635f8352940f 0x196a505c74f0c21 0xee43254a05940a 0x16bc25d464b8aee) (w 0x1632506c6110e5a 0x28462b98a0f846a 0x2082509c0290019 0xdd44a1482184de)) (q (w 0x14d250bc37d142b 0x215a38cc6690e32 0xd8250cc57f0afa 0x16142d04a1b866a) (w 0x287e2e685fe943b 0x283626d812b1419 0x1222510c37b0a15 0xee44a04a238056)))))) (q (q (q (q (q (w 0x28962bb860c9283 0x121c24080b90879 0x28a63948580944f 0x28ae1c2853d0a35) (w 0x146a516c2b10629 0x13f45154a2f870a 0x28ce20683709463 0x28d62d283a90b41)) (q (w 0x13e421286d10e15 0x28e631685a6946f 0x15a251dc4fd12d9 0x3dc2434a3d89fa) (w 0xf6c1eb83fc947f 0x290e15f827e9483 0x29162c183c30ad1 0xd8a523c33d0349))) (q (q (w 0x1141e04a49832e 0x280a525c40107fa 0xf5c2ae4a0381f6 0x190438e4a4d87be) (w 0x29462e78a24949f 0x133a529c13f1205 0x7b252ac1450792 0xf242684a57806e)) (q (w 0x229408d4a59828a 0x29762e685c494b7 0x297e29183a30a39 0x272a4cfc99f0bc9) (w 0x298627e8a3d07c6 0xa62531c38b090d 0xc6c18b8a65855a 0x29a609e831694cf)))) (q (q (q (w 0x4844314a6b842e 0x1aca431c4cd0b8e 0x1d52536c26905de 0x39c4a14a6f864a) (w 0x11961bd846494e3 0xd424cbc0bf132d 0x175450c82ef04d2 0x29ce30986110bae)) (q (w 0x29d619a820d062d 0x29de203857d0b29 0x29e61b68385144d 0x133a53dc3b3099d) (w 0x2c05e8a7d879e 0xb4253fc9490876 0x13cc52e4a818522 0x47c05680d094bb))) (q (q (w 0x138c1b840ad823a 0xfbc5074a8389ca 0x802507c5690ae6 0xd72542c66b0cfa) (w 0xc40e74a878c56 0x254a544c51d0a36 0xf0c1b849538c52 0x107c070846a9517)) (q (w 0x2a3e2a28370951b 0x2a46250849d06e1 0x26ca517c541145d 0xdc2549c51b0742) (w 0x180a54ac4a9094e 0x1f8254bc53b0c52 0x180a3f0c44f07d2 0x180a54cc6290a8a))))) (q (q (q (q (w 0xc941a94a9b8c56 0x2a7e09d84cc953b 0x6da550c32506a9 0x2ec14c4aa38cee) (w 0x7fa552c313062e 0x16ca553c6390cea 0xb5a554c75b0e6e 0x10144aa4aab851e)) (q (w 0x113428b8484955b 0x3dc30185ff05aa 0xce41428314955f 0x2ace15a85e29563) (w 0x169a55ac0370239 0xbc4904ab7880a 0x2aee239851a9573 0x1d7e3af841b08c9))) (q (q (w 0x184255ec5dd0bfd 0x10dc2e547e98fd2 0x2b0606c8180957f 0x2b0e1f783e50991) (w 0xdc2361c6c309f1 0x13543094ac587d2 0x2b261488314958f 0x2b2e2ee828d0b8d)) (q (w 0x1712566c06d0121 0x26824fcc5c313f2 0x13f45174acf8522 0x28361958a0c95a3) (w 0x17fa569c58306e1 0x19a43484ad58bc2 0x14ec0e9426b84d6 0x16142d246918a8e)))) (q (q (q (w 0x2b6615a831495af 0x2a0c2674adb8562 0x174c13985b495bb 0x32606480c095bf) (w 0x1902570c5cf0c21 0x1432571c26704d2 0x612297c52f035a 0xa7c4184ae581d2)) (q (w 0xda439e85d895cf 0x2ba61f189088e7b 0x4d440e86fd0979 0x2bb60a2897295d7) (w 0x170a577c2dd0339 0x2bce2158af18bb6 0x2bd621b814309a5 0x12aa57bc4350905))) (q (q (w 0x2a8a255c36b06de 0xab414b4aa383b6 0x2bee14a831a95f3 0x9fa485c3e31215) (w 0x9bc2e24afd8d2e 0x2c060fe856295ff 0x10f254fc437153d 0x1bc439c4b038892)) (q (w 0x2c1620d84668e73 0xc52583c5cf0d35 0x213c1834b09905e 0x2c2e13782d0909f) (w 0x27d249cc0d91271 0x19241834b0d93c6 0xdc41f7859e961f 0x2c4622a8ab28b3f)))))))) (q (q (q (q (q (q (q (w 0x17f4589c4510bc5 0x2c5e27e85c4962b 0x286258cc4f30a19 0x184258dc5d70baa) (w 0x13f44024b1d943e 0x2c8643d85ee963f 0x2c8e01680b90019 0x1e62592c1ef0495)) (q (w 0x84c18d4b2785e2 0x2cae27e85729653 0x184a4eec9dd0d65 0x14cc50c4b2d8656) (w 0x4c431f4b2f8a62 0xcb41a94b31825a 0x184259ac2e91667 0x2cde1968353054e))) (q (q (w 0x2ce612e82610c71 0x2cee09781330c79 0x2cf618f82e706a5 0x2cfe12e82610339) (w 0x2d0618b82ad0635 0x2d0e22884490b85 0x1825a2c08904b1 0x84c18b4b47842a)) (q (w 0x2d2e27e8b429693 0x226a49ac5ab1269 0x6fc28e489b81b6 0x27de22489f6969b) (w 0xf325a7c28d0625 0x15cc5a8c56b07ca 0x2d5614a831496a7 0x291a5abc33d06bd)))) (q (q (q (w 0x2bc0bb4b59867e 0x7a40ea40af82e6 0x28f427e8a1096b7 0x2d761d683709423) (w 0x2d7e27e8b4b1526 0x2d8614685dd0b89 0x9523fdc7fb129d 0xccc0d24b63837e)) (q (w 0x2ec1894b65866a 0x4a40c14b67862e 0x2dae252876c96d3 0x23fa5b6c2df10f6) (w 0x239e19588cb11ce 0x14325b7c1a70499 0x1c3c2d94b718e22 0x2dce2e686008e1f))) (q (q (w 0x121a5b7c68d16dd 0x22ca5bac4811646 0x113c2664b77833e 0xab41a24b7986e2) (w 0x2df6581848696f7 0x2b125bfc0b70019 0x2b1626984cf0896 0x172c2e182b1052d)) (q (w 0x2e0e2bd860e9703 0x122424183a1071d 0x172a5c3c433170b 0xac42e54b898862) (w 0x23625c5c4310b86 0xa5c2e54b8d844a 0x299a5c7c4311716 0x24b45bc4b918422))))) (q (q (q (q (w 0x2e4e0e482d496f3 0x73a5cac2350b41 0x2e5e28d852303d2 0x1e425ccc1f90f95) (w 0x2e643cf4b6d96da 0xc6c19982989733 0xdcc2884b9b862e 0x2e7e1c28370973b)) (q (w 0x6ae0d981ab11b1 0x2e861d985750add 0x9225d1c8dd0b6d 0x9e41634ba58d1a) (w 0x2ea61208302974f 0xf0c26783ef0ae1 0x2eae11c858c8ae3 0x2eb6014802b0a45))) (q (q (w 0x1224241838516f1 0x2ebe1c2848696f3 0x133a5d8c02f0a45 0x2ece4e2843b0896) (w 0x2ed62af85ad0c1d 0xc0c585c1a71615 0x2ede34686490492 0x1f225dcc44b0875)) (q (w 0x2e42e34bbb8362 0x10142928a38977b 0x9c41938302977f 0x2b4e45e8ad29783) (w 0x183a5e1c51703a5 0x13d42da4bc58aee 0x15ac1f28572978f 0x186423689f89793)))) (q (q (q (w 0x2f2e5a185c30786 0x1eb431382650d05 0x1a26344824e8d07 0x1e5c3ea80e90362) (w 0x1dc0c486830f7a 0xfcc3c380950136 0x18642b4846d0aea 0x170c5a183710a4a)) (q (w 0x1a0e1d6854f03d6 0x10023dec0d9116d 0x21b41274bcd86f6 0xd745e5868290db) (w 0xdc40f782130616 0x153c0d082971686 0x17142e180bf075a 0x2f2e04288b68d07))) (q (q (w 0xdc25ddcbbb0f21 0x2d0c1d68bcf9792 0x2f4e074846697a3 0x1dfa341c68317a1) (w 0x1a0c2fe4bd18662 0x1c4908b968d07 0x187c4c34bd58432 0xdcc3c887cd0f76)) (q (w 0x85400681cb0a46 0x150c0d2828d17aa 0x28442b98a930b0e 0x11b44fc84c5147a) (w 0x17142e180bf0c32 0x10425eacb430916 0x27e4262856907d6 0xe9c5a185c308da)))))) (q (q (q (q (q (w 0x1af606c86bc97af 0x2f543418bd70c31 0x291445e83708d07 0x1a0c4c5846d13f2) (w 0x15aa341c5c31686 0x1a0c2ff49f98b0a 0x2f5602a80948d07 0xc5a5ebc61f0b29)) (q (w 0x2eae5e4856b1756 0xc9447cc8f90c29 0x2f6e31e867e97b3 0x15450941ff83fe) (w 0x2d9c509c25704aa 0x2f761028b67862e 0xb5a5efc2050349 0xc525f0c1c701e6))) (q (q (w 0x134a5f1c31b0462 0x297c1c64be5817e 0x2fa627e852297cf 0x1ea63d7837b0f51) (w 0x148a5f5c4fd0a39 0x112c21c4bed86e6 0x814479831697df 0x190438684f897e3)) (q (w 0x2fd61dc83fc97e7 0xf3a5fbc4351709 0xb5a1e7c4d3125a 0xa6418d4bf9838e) (w 0x2ff627a879297f7 0x24404c83ed00e9 0x300602c890297ff 0x200a601c33306bd)))) (q (q (q (w 0xed44ac4803851a 0xdc08a4c058776 0x30260438256980f 0x84c5a94c0b8422) (w 0x303e1098572981b 0xd8a4ffc5cd13fd 0x2f42e34c118c56 0x1b0407e4c1396aa)) (q (w 0x72c12c4c158906 0x6f45a24c17975a 0x306e043800c9833 0x6f460ec08904a5) (w 0xea42ce8410983f 0xb412c459d87d6 0x308e5bf8c21804e 0x27e2612c2d505a2))) (q (q (w 0xeb44dd4c278412 0x180a614c5fd0bfe 0x178c228836d1376 0xf6c3b04c2b9852) (w 0x165411481df054a 0x187c2cb860f0c1a 0x30b609f84ce8ec3 0x17c2b44c2f8792)) (q (w 0x16c18a4c318ad6 0x30ce15882b512c6 0x165a61ac23504a9 0xe408b4c378a4e) (w 0xa7c0518a429873 0x30ee29d85a09487 0xee440e86dd07fd 0x51e02e8146987b))))) (q (q (q (q (w 0x12f261fc47505a9 0x103c1b84c418772 0x1c3e387850a9887 0x10f45138009071d) (w 0x187c2bb8732988b 0x311e0fc855e8e67 0x31261d683a10fe1 0x2de2625c5430a39)) (q (w 0x7ac04a4b7989de 0x313e0f38094989b 0x53a628c6950c71 0x18843d64c5380ba) (w 0x13d43ff875c98ab 0x315e24a876c8fff 0x2fc14d4c598fa2 0x1eea62dc2b10b7e))) (q (q (w 0x15c12a4c5d98b2 0xb4405b829a98bf 0x317c12c4c6185aa 0x17f42288ad298bf) (w 0x16e2569c60311a6 0x1ce620d8b050e72 0x234a631c1e904b1 0x62c5604c658a8e)) (q (w 0x122c3018c5c9583 0x31a60df81a498cf 0x31ae26a84cd1185 0x31b619b862b06bd) (w 0x1d2637c8010fe9 0x32c08f4c7180a6 0x1b2403c863e98e7 0xdac1b784ac98eb)))) (q (q (q (w 0x27de23889f698ef 0x1eea42dc4ef10b5 0x6546364c5798ae 0x31e63168a1a98db) (w 0x2a8263dc62d0c31 0x187c4824aa18c42 0x2b8630e8ae0920b 0xd7247fc61f11fd)) (q (w 0x3ec5fc4c7d8c5a 0x2cd630e8b3497f3 0x239a5b6c34716d9 0x67c63248e78c3e) (w 0x31be3118c6e98cb 0x2aba49ec61d1279 0x18843f44aaf893a 0x2cde3108b368fd3))) (q (q (w 0x17fa3a0c61d0e81 0x187c53b4c7f8c56 0x304e14a8c1294ef 0x2e42528c62314a1) (w 0x18a46324b918016 0x29be3108a6e98cb 0x17125ecc62117b1 0x288a640c9e70bca)) (q (w 0x13f44d84a23804e 0x13d428649b18fe2 0x317c11a821e9907 0xdac2c54c8584aa) (w 0x27b61dc89ec990f 0x1692644c37b0a1d 0x69c12c4c8b8c52 0x1c3427d4c8d80ee))))))) (q (q (q (q (q (q (w 0x32461f083cc991f 0x324e14d800903a5 0x32560e481bb1165 0x154264bc02705a9) (w 0xa4c4ae4c87990e 0x297c2a9495d8512 0x2240064c998a3a 0x140264ec2931937)) (q (w 0x17c10c4c9f8b82 0x14da650c56b0ad2 0x71c0064537949e 0x15ac5e4858c949f) (w 0x2f9e5f385229947 0x32963df8b050f75 0xee425f4ca78f9e 0x32ae1dc85629953))) (q (q (w 0x522656c08f0b4d 0x82412a4caf816a 0x32ce1d7803c9963 0x2aca65ac62d0ce5) (w 0x2a1c54d85fd08a2 0x2d418a4ab38a8e 0x22e44608314996f 0xb4a460c3330346)) (q (w 0x70c27f4cb981ee 0xa445408cbb9902 0x32fe01780fe997b 0x178a660c2850349) (w 0x173c3ee444d889a 0x2a9e1128aa69987 0x17ba662c5cf0f31 0x2f9418a4cc78a4e)))) (q (q (q (w 0x84c5b34be58286 0x332e21885c29993 0x18fa666c4310d81 0x133a667c1250246) (w 0xf244e24cd18282 0xc5c19d8cc099a7 0x65c1b04cd58636 0x3366148831299af)) (q (w 0xa44540802d05a5 0x337666082d299b7 0x242266fc02d0382 0xe8624184890742) (w 0x242627f838b0a41 0x325a670c0f30235 0xe9c3014c978052 0x21c12d4ce38752))) (q (q (w 0xa4414285e299cb 0xc6c02a88f299cf 0x33ae0e3825a99d3 0xb4a674cce90625) (w 0x234a676c31b016a 0x3e41694c87990e 0x33c60e482d099df 0xb4c16a81c31981)) (q (w 0x33d60e18be699e7 0x33de30e897915c1 0x27fe25d89ff0c21 0x20743fc86fd0e9e) (w 0x33ee202840099f3 0x186267ec1431425 0x1fe45054cff89de 0x2c4e58986029417))))) (q (q (q (q (w 0x340e2a18d018bfa 0x286459784910bd9 0x9e41644d058c3a 0x2b6656c896a9a0f) (w 0x342640e86dd0805 0x342e02d805f1205 0xb42686c1bb05a9 0x49c3be4d0f850e)) (q (w 0x344e0c188291a23 0x1ab268ac53b1511 0x13d43e046ad83f2 0x34661dc87be9a2f) (w 0x1da2688c1351a21 0x19123b4c0e901b2 0x4a43bc46458362 0x1d9406d878c9a37))) (q (q (w 0x3643b7478d8ed2 0x9bc4d04d1d8362 0x2e965d286149a3f 0x10c449683a10999) (w 0xe9c42d4d2189de 0x187c3ae4d23873e 0x349e04284029a4b 0x3a41654d2986f6)) (q (w 0x9240218b8c9a57 0x49c5604d2d849a 0x1a8e07486a29a5f 0xc6a698cb7f0905) (w 0x51410b8573193e 0x24ca64fc617138a 0x2bd421b831b0ace 0x2622699c6170286)))) (q (q (q (w 0xdec69485110766 0x34d604281829313 0x93269bc26506a9 0x63c1a94d39810a) (w 0x9dc1664d3b85be 0xc1402382009a7b 0x2dfc5de4d3f8606 0x35061f9858c977b)) (q (w 0x350e0ee82a70339 0x3261dc6291875 0x351e0788d4581ea 0x20726a4c62b1351) (w 0x32dc0064d4b98aa 0xb4c01682b51866 0x1f3a6a6c2b105a2 0x2144554d4f8bba))) (q (q (w 0x354630f87cc9157 0x185c6a9c35d1a95 0xc945054d55856a 0x5c43d68c5509aa) (w 0x49c0c4877f06be 0x2140c381850242 0xadc15a85cd0c2e 0x1e7c505cd550c8e)) (q (w 0xac416980d31a9a 0x21ec34f4d558f0e 0x282a6abc79118aa 0x354a505c78701a6) (w 0x48404281870c8e 0x185c505879f062a 0x34c3c382b50562 0x5b403784e69417)))))) (q (q (q (q (q (w 0x3643b64d5382e2 0x356e13c8d4e9ab3 0xad46aec61706b9 0x17bc1ce85349abf) (w 0x35863e8887b0be2 0x358461d853b15a5 0x19043e687c90e3a 0x76c12e82650362)) (q (w 0x68c30b824b049e 0x1eb43c385cd053a 0x1d6c3a286150d1a 0x35543c88d5f18aa) (w 0xb346ad887a9ac3 0x353a6adc7910596 0x9dc27b8d570b6a 0x674320863d0e1a))) (q (q (w 0xa740fb81f903e2 0x6a43ad87370b9a 0x1a946ad81b1035e 0x355e3c88c550c2a) (w 0x17743e7827917b1 0x358c43d86b29ac7 0x356c6ab8d61048a 0x1e1c30a86bf0d4a)) (q (w 0x31543d68d550f22 0x63c3b64d579abe 0xd5c0c481191ab7 0x1a9424582cb048a) (w 0x18546b0893b0d7e 0xadc2e687d110f6 0x282c6aa87910f0e 0x7bc6af8c550f5a)))) (q (q (q (w 0x358e6ab879f12c6 0x6746b2c0790c79 0x6bc1228351065e 0x1a7c165827b0352) (w 0x359e30a86a50d7e 0x1494320857f0b2d 0x345428e870d0f9a 0x1f242da84f309ee)) (q (w 0x9240d381b1057a 0x1e443c3829d0342 0x1d7445f86150d1a 0x16026b4c75b0e6e) (w 0x183c3958d6b87be 0x9941a486410c22 0x359c16e8d6904ba 0x1f3c3fc8d610e9e))) (q (q (w 0x8742aa8d630bba 0x1e7c619896303de 0x173414e81a31aae 0x1eb46aa87910f0e) (w 0x1eea395cd5f18aa 0x1dfa619c4ef01d2 0x20a43cf4d579296 0x7bc08c83130312)) (q (w 0x21406c8d610eda 0x207449d86470916 0x17342ee87d110f6 0x1e1c15b82b50562) (w 0x1efc6af8c551416 0x35543c8872b1866 0x23640d4824c9417 0x7dc0f8898f069a))))) (q (q (q (q (w 0x1e7c13c8829026a 0x191c34681ef0626 0x21440e86151ac2 0xac414e80df01ca) (w 0x31543d68787056a 0x1cac61987bf1abe 0x282c3e78d550f22 0x277631089dc8e57)) (q (w 0xa5a505c577188d 0xb844fd4d558016 0xcd41058cd89abf 0x358e14885c69ac3) (w 0x12f26b3c0b70905 0x8ec04b484f909e 0x35b60de82589ad3 0x27aa400c8010bdd))) (q (q (w 0x7bc2b049eb865a 0x35c6571873e9adf 0x17626b9c295157d 0x2bfa6b8c2a71ae2) (w 0xf242b94aff8b9a 0x2c8c10b89629aeb 0x24cc40a8a811902 0xb526bbc96b0522)) (q (w 0x31826bcc1cd01e6 0x1c2c27c4d7b8b56 0x2d3629f8b4c9afb 0x6da6bfc28b0629) (w 0x318c64c4d818032 0x8446744d838a3a 0xb440158b7e99d3 0x32646318c5f1726)))) (q (q (q (w 0x210e42181c90a46 0x183a6c2c1390019 0x5b22f4c5970bd2 0x4e418a4d8780ca) (w 0x362e21b88ec9b13 0x95a389c7130a19 0x363e4758d8d842a 0x297c2918bad0719)) (q (w 0x21c0328b469b23 0x30925a3c13f0792 0x21c4384c2598be 0x365618e835a9b27) (w 0x26ca6cbc8ef0abd 0xf2464f49b38aa6 0x36660e38258993f 0xd645b34d9b992e))) (q (q (w 0x367e09886309b3b 0x312a6d0c53b0bf9 0x19ac5144c4b837e 0x368e292851c9453) (w 0x369661d823511a5 0x369e2bb8d971a49 0x233a587cb0f0c29 0x233e2f7860f0a4a)) (q (w 0x36a62c183c30add 0x10e62e589e70871 0x27fe43a888d13fd 0x255a6d5c07704b1) (w 0x3943184957867a 0x36be1568c7c9b5b 0x2d6a4adc6f912b5 0x19640c14db18052))))))))) (q (q (q (q (q (q (q (q (w 0x36d633886389b67 0x13da6dbca950c05 0x188c6634db98e1a 0x9945374cc78b9a) (w 0x14441cb85389b77 0xaf41244dbd8a1a 0x188430a868d13ba 0x6a41634dbf97b2)) (q (w 0x5fc1664dc185c6 0x29743074dc3849e 0x65c1ad4a5d988e 0x367e0968d9e9b8b) (w 0x6bc0d48dc78c72 0xc0c5e08dc30652 0x1924352868d1322 0x37c6d64dc98c2a))) (q (q (w 0x6bc0d489149b5b 0x23e26e5c1f103ee 0x19bc27b48f983f2 0x35926e7c6391b9b) (w 0x7c41244d6580fe 0x374e05f82969ba3 0x26fa6eac4fd17cd 0x16245474dd78772)) (q (w 0x310a2c4c5a50b4e 0x310e2c48a8f881a 0x2b9a6ecc1f90605 0x2b9e1838303014e) (w 0x2e4c1688c5f1845 0xac46154c238392 0x87c12a4ddb9852 0x69c6424ddd98be)))) (q (q (q (w 0x3786077800c9bbf 0x169a6f1c0390235 0x36f26f2c53d081e 0x379e3208dbd8e3a) (w 0x20a26f4c2ad05a1 0xee447b4deb810a 0x37b60dd8c6091ef 0x7e441586ab060d)) (q (w 0x37be06583408d57 0x1dda569cad30b41 0x2794141477785c2 0x37c6011811a93cb) (w 0x37ce19c833b0349 0x204e1aa88130495 0x29a26facb3b0339 0x8c41a24a698422))) (q (q (w 0x4da6fbc3150636 0x1a2209bc6370cae 0xc6c0d380d303de 0x2cfa32bc2d105a6) (w 0x8d418b4df98c7a 0x104c5e94dfb8472 0x1ad42e686eb0b8e 0x2c1c1a9869b0f9e)) (q (w 0x1c1234dc315063a 0x183c1aa83df0456 0x1bae35a8b350e9e 0xa0c36484df15c1) (w 0x1a5c14e848d0922 0x9bc0028df70d36 0x540908123199e 0x268c69582c90082))))) (q (q (q (q (w 0x19640a6887515ca 0x3a44a586b50d6e 0x315417b879110f6 0x1eb43bf83310fa2) (w 0x137e0428656829b 0xc6c16980f31102 0x274c2f646579176 0x15d468286eb0f9a)) (q (w 0x184430782ef09ba 0x1d0c3a7894b166a 0x1f3c2e787f90d6a 0x185c32b869b8522) (w 0x1eb43bf833118aa 0x2b844ff87ce8caf 0x51443a88c30f7e 0x3cc0c0800d0cb6))) (q (q (w 0x22ec09082d301a6 0x1dfc19886170d36 0x1f440c9814d0cae 0x53662a81890f5a) (w 0x91434dc2590f0d 0x2792375c077034e 0x84c6324705814e 0x37f6028817493a7)) (q (w 0x15ba6ffc4fd1791 0xdec3584e018b0e 0x38162a38ad29c07 0x2662703c2d90c71) (w 0x84c60e4e098dd6 0x16fc2e086829c17 0x383e11c8c3a9c1b 0x185445b8e090ea9)))) (q (q (q (w 0x3401a8ce09c13 0x185c2ff8ce708b2 0x43c2ff4ce19176 0x37dc18a82d3056a) (w 0x11c1274df78c2e 0x384e0748bca9c23 0x1dfc19880e91c11 0x15ec5da4e098312)) (q (w 0x84c0ce87050f96 0x18f416e82d903de 0x1ec091894b04ae 0x1d3c47780770102) (w 0x1d7445b87470d6a 0x384c3c38e090ff2 0x1dfc198818905ee 0x31543c8819301d2))) (q (q (w 0x155c2da41238f5a 0x2cfc10182a70c1e 0x494127863d0cfe 0xb544a58183034e) (w 0x191c346873704ba 0x39c07086b50e9e 0x18543ad875501a6 0x2145e587f9103a)) (q (w 0x1f3c137833105ee 0x302c00645578522 0x22ec2ab87871032 0x2ed646186108aaf) (w 0x196c2e6814510ea 0x4840c085ff001a 0x37dc069810f01e6 0x185c0c4855705a6)))))) (q (q (q (q (q (w 0x1dfc19888bb18aa 0x48c0a687ad0326 0x48e30b8672821f 0x38120a6c1e905a9) (w 0x6640874df78c2e 0x38162a18520821f 0x38260b281590629 0x12b2709c45519cd)) (q (w 0x17fc2fe844f075a 0x385e10282569c2b 0x1d964718b270ec9 0x240647189010ecd) (w 0x612593c20d13f1 0x386e06d8e19810a 0x46a70ec2650ea9 0x1cc42cd4e1f806e))) (q (q (w 0x21be0d8886e8e63 0x26a2710c1c514bd 0x15242d34e238916 0x2ade2928ab69c4b) (w 0x1f2a713c3c90add 0x14041bd87ff1aea 0xb5467981a70f92 0x11644524e298f9e)) (q (w 0x1e0c09487c49c57 0x28b619c8a2c9c5b 0x1eec27788a912d1 0x1e1c08781890326) (w 0x256c5b4410f98aa 0x3346f881d292b7 0xb540f484a5155e 0x2abe30b884501ee)))) (q (q (q (w 0x2f2a5b7cb6f05a9 0x198c5b44df181a6 0x1ad40908db29c5f 0x185c45882d49b67) (w 0x38c609a87469163 0x2dba719c1f71229 0x38d645b861501a6 0x318271bc26f131d)) (q (w 0x90c4144e398386 0x20745378b0f0c8e 0x198271dc135064a 0x64c3bf8e3d824e) (w 0x1e1c0c4879f010a 0x352a087cc55021e 0x3a43c74e3f8c8e 0x4bc46b47b98f72))) (q (q (w 0x21864308d2a9c83 0x2a52721ca2d0bfd 0x5c40b685ff07e2 0x32c19c8617145a) (w 0x391601b8090945b 0x2682723c20b062d 0x240a44e499982 0x114c4524e4b800e)) (q (w 0x3cc4ec811d022a 0x15c7224453806a 0xc5418d833b034a 0x39360328ab10522) (w 0x325c727cacd0349 0x394655880351306 0xcec18b823302d9 0x395619d8e469ca7))))) (q (q (q (q (w 0x338404581130121 0x33040368e531caa 0xdc4664ce19ca2 0x53a72bc20b034a) (w 0x287272cc0070012 0x4d43c44e5b8c2e 0x397e037816e9cbb 0x5ba730c5470c05)) (q (w 0x314a6f7c1731bde 0xdc2629c3f5015e 0x325c0064e63819a 0x138c066816e9ccb) (w 0x60c09088129ccf 0x185432386bf0d1a 0xe0e1c983829027 0x93a556caad07fd))) (q (q (w 0x169a46ac2c711aa 0x194c0764e698a7e 0x8c5e1848481db 0xb5408e8c5b03d2) (w 0x12944228cb90bfe 0x32e2329c0f70c2e 0x32c08c4bc38512 0x38d60428e3498b7)) (q (w 0x3a4735cc551795 0x1eec3c387911cdb 0x395c6f88e289cdf 0x3944148819f001a) (w 0x50451684df19c2 0x33863c388bb0f76 0x340a2855709bd 0x1eec670877f08a6)))) (q (q (q (w 0x13c462a87871176 0x137e3e8810f1cde 0x2f4a2abc39b0e79 0xcec05481a51c46) (w 0x7bc0238317026e 0x93412587c9035e 0x1dfc17b861710de 0x61c30a868d0de2)) (q (w 0x3386074881d0c8e 0x4dc3e480491559 0x1f3405381af0362 0xd3c132869f1a56) (w 0x1b74352818719c2 0x21440e86150c8e 0x13c42588141145a 0x1dfc3e882f70f0e))) (q (q (w 0x31543dd80e9031a 0x2ab626f810f0f22 0x229c62a810d1c51 0x395c2f185ff152a) (w 0x39540328e4d1cce 0x5045168e51001a 0x1dfc55688bb09e2 0x185c3e884df031a)) (q (w 0x357a26fc7bb021e 0x6e22f1c62504ca 0x93c6948b390ce2 0x4dc0238049166a) (w 0x21425882f702a2 0x48432b878704c2 0x1a343c881831c6a 0x38432386dd0d7e))))))) (q (q (q (q (q (q (w 0x207430a8c3301ce 0x1e1c27880851796 0x195e3dd84df0c4a 0x39a2453c61715ad) (w 0x9941ff87cd080a 0x1f241a881a50092 0xc7419d8339026e 0xc5405381af0362)) (q (w 0x1a9413781871a56 0x1a7c32386dd0d7e 0x504042881d0c2a 0x21ec07484f10962) (w 0xbdc3c386170f22 0x1eec26f86250bce 0x28b632b818d0efe 0xc741a68b25062d))) (q (q (w 0x111424886fe955b 0xd3c307893b07be 0x1f3c12585cf19ee 0xc5418b829103de) (w 0x1a3455687f90e9e 0x1f2256bc6250c2a 0xecc2818d2919ea 0x33dc26a84d114b2)) (q (w 0x393473387cf0876 0x260c45d800d00ca 0x2ab456b833b034a 0x207430a86dd0d1a) (w 0x12c40a080851562 0x6343bf8a2d09e2 0x43c26f86250cae 0x69226fc7bb0f0e)))) (q (q (q (w 0x188471d46578e56 0x359457782ca945b 0x9dc1388dcb030e 0x263c32386a503e2) (w 0x188440e8615161e 0x1940494a59864a 0x2bbe3138e1c95af 0xb640f881af1b8d)) (q (w 0x27746df824d05ba 0x34ac48b869e964b 0x2c941a7825d04c2 0x296434686a50262) (w 0x39b40748c550c2a 0x35aa48bc0850f22 0xa7c59b860f11f2 0x367c3938639054e))) (q (q (w 0x1d3c07383530306 0x97413086470d7e 0x1fe45e583251b76 0x315471a881d0c2a) (w 0x137c3cf8917010a 0x2b1a393c7870f76 0x19471381730aea 0xb540798b7f1096)) (q (w 0x7bc3e581a705a2 0x1a345db882b049a 0x263c4108186958f 0x102a592c81d0c8e) (w 0x389a340c6810dc2 0x3cc5bf83410472 0x69c16882d51bd2 0x93456381ef0f96))))) (q (q (q (q (w 0x1e7c1928bb71056 0x1fe43a786150d1a 0x2c2c12746e198aa 0x1a340fc88f9158f) (w 0x2b1c1814b0b8c2a 0x5c40378e62958f 0x1f246f28a8302e6 0x2b1c0f782411312)) (q (w 0x2c940908b0b0f96 0x207436e80850c2e 0x1ff430a86490d1a 0x16143e54ce18eba) (w 0x35ae0f781f9047a 0x1b44638e671515 0x1946f082d29517 0x2a2c1a08def055a))) (q (q (w 0x1f246bc8de51506 0x1f2c0f782411312 0x2c945858ac70242 0x207436e80850c2e) (w 0x1ff430a86490d1a 0x1e7c62a8ce10eba 0xc9437082650f9a 0x1e7c2788917010a)) (q (w 0x43c3c387bb09be 0x137e393818d0efe 0x2072370c4fd19e9 0x100a393c0851026) (w 0x36b41dd83ff0706 0x4843668383830e 0xcbc55689eb0c72 0x672366c085065a)))) (q (q (q (w 0x1f3459d860f0afe 0x17fc29d81870b9a 0x2db416c82c1108a 0x6a4366835110f6) (w 0x1a343a7824d035e 0x1fe432386dd0d7e 0x116c30b881d0c2a 0x21bc3e484ef0f7e)) (q (w 0x1e4462a8727010a 0x2cca366c78709be 0x60c59d819d05b2 0x2f2c32386bf01ca) (w 0x1c9e042881d0c2a 0x135c27a82a30e79 0x183c2ae82c709b2 0x1f242ba81b10c26))) (q (q (w 0x10141c989550b4a 0x185c68c83ff0806 0x1a9440e86dd0f7e 0x23bc3fc874f0c2a) (w 0x195a1c9c5e70eba 0x14ec4d489b51cb6 0x56c70f46578c2e 0xcec19c831b034a)) (q (w 0x2354069826f03de 0x6c416582c7049e 0xe4c3e586570f92 0x1a9434684ef094a) (w 0x1fca1c9c7870c2a 0x45c4d7840d881a 0x6940af815b006e 0x7bc19d83390636)))))) (q (q (q (q (q (w 0x93c46a826f01a6 0x1dfc04288330596 0x13cc5f6415f831a 0x8342c2823c8caf) (w 0x2cec1c1481380da 0x21459f8b390d8a 0xe0c2eb88ce8707 0x1f440af81af0362)) (q (w 0xd341a7877f0726 0x1a943a1874f031a 0x1c9c32386dd0d1a 0x1f3440e86150ff2) (w 0x1b34132825d04c2 0x116c087861718aa 0x137c04284ef0f7e 0x57e3cf87910f0e))) (q (q (w 0x32e21c1cb6f0c29 0x129455785ff19ce 0x31541c143938c2e 0x137c07b8787010a) (w 0xb5401186908707 0x129442287cd023a 0x3dc30b88970c4e 0xe0e1c1815e8d8b)) (q (w 0xe4c16a84530d21 0xe4e07b8617108a 0x100c1278d190405 0x2cec33a801b0032) (w 0x2cd40998b3f1672 0x1b7435f868d0306 0x207430a8bcb0c8e 0x13bc12e80850f7e)))) (q (q (q (w 0x103445844538fa2 0x22a206c0f7156a 0x25c6fd801f027a 0x1b430b85a50136) (w 0x7c2028c3c803f 0x1dfc19d88130f96 0x1efc1c98453031a 0x3374362808509de)) (q (w 0xe0c13287cd081a 0x137c07b810f0f0e 0x5ca00fc79f02be 0x28f453083e118a6) (w 0x6941b8858700e6 0x1a0c4d48af30e56 0x13bc30b84a515a2 0x21ec4ee415f89fa))) (q (q (w 0xe4e13c898e8707 0x57c3bf818d1459 0x1f241c183930f9e 0xbdc087879110de) (w 0xc9435587cb18aa 0x1efc00f8135010a 0x57e3c384df09de 0x4d404283251649)) (q (w 0x114e3c384ef0f7e 0xdc41a082311791 0x13f43418af30e56 0xe4c3e487cf15a2) (w 0x1e441c1815f10de 0x185c35587cb08a6 0x4d417b8787010a 0x315426f84ef0f7e))))) (q (q (q (q (w 0x38ca0afc01f064a 0x2964587898f01ca 0xe0e130825d064a 0x1f2c11d88891165) (w 0x2c3c0f781f91ad6 0x114e30b8bc3034a 0x7e413a8a290c1d 0x2c3c4c784d90e9e)) (q (w 0x1a462e78cf70ff2 0x22cc0fc88890f95 0xd0411c8231161e 0x1a443e78bc308a6) (w 0x1e44329840d0fa2 0x97413087cd0706 0x3154192815f04ca 0xbdc3c3810f0c2e))) (q (q (w 0x13bc3df801f026a 0x34643e5401f89be 0x57e1f88092821f 0x27021c1c6171cc1) (w 0x3222206c6170b06 0xa3418a44538362 0x194e19c81a489bf 0x462348c7770f09)) (q (w 0x16e2355c4a7019a 0x1d2a362c2790836 0x8e446946cd83ce 0x8dc0b747278b42) (w 0x8c4650474b8682 0x2ea45d347778ad6 0x374c2e248b184f2 0x185c43b48cf8b86)))) (q (q (q (w 0x245e11c856a91ab 0xbd200fc01f0f59 0x135426842f58d4e 0x9bc16646a78766) (w 0x26345e449558626 0x26366cf81869313 0x26da4e0c41711ad 0xbfc12749b783f2)) (q (w 0x4cc1df84be93bb 0x28b62e785b4877f 0x183252cc2930019 0x6c4641460d909a) (w 0x2ab630b83609517 0x3262557c61706c5 0x7e43ec41cf839e 0x13cc6d34ad18f4a))) (q (q (w 0x3dc52d8cb89617 0x2c9630b899494b7 0x196c42881f9158d 0x185c4e7865f10ba) (w 0x7e592801e939f 0x2441f080390821 0x27646f04ac7812e 0x2d941ae4b3385a6)) (q (w 0x2ea61e4800c96df 0x2aee30b8abb1351 0x335a5f6c0b7197d 0x4d43d34c538c2e) (w 0x8d451e4c898f8e 0x13f44d04cbf9656 0x3042670c9ad0512 0x185c5244cf5832e)))))))) (q (q (q (q (q (q (q (w 0xce01981049ad7 0x3102082cde918c1 0x33a37cc1830df2 0x115e0b6817308ae) (w 0xd824f9c19713e5 0x23926dfc1970c5a 0xdec44d48e599ea 0x374e27e8d769137)) (q (w 0x148a6f2c0271235 0x13f416a82d117da 0x38e42804bed8386 0x2d0c4b64def8342) (w 0x387e19f8dc49c3b 0xd7a41ec8c91079 0x291e70f8197148e 0xb42711c3e909cd))) (q (q (w 0x3265dc1a11976 0x14640e68489086a 0x6946b0892b1236 0x389e0d08e389ac3) (w 0x2302714ccb51c91 0x18b455948c1850a 0x371619b8dc49567 0x17ca719c2170ae5)) (q (w 0xac414d4e358a4e 0x67c29f88d28537 0x67271dc62d1c73 0x2acc7144e4984be) (w 0x39460cc8c109c9b 0xbe01784771241 0x26ca490cb5906b5 0x16340d2836b1786)))) (q (q (q (w 0x8e41ad49b389fa 0x13f40068c311366 0x26ce6bc880b0c5a 0x1d3c390826f14b9) (w 0x29763fc897711f2 0x1e7272dc34306b5 0x24da731c7790252 0x3dc16a493781de)) (q (w 0x35e44d981c30dc2 0x3182370c6190c56 0xa240d249b39856 0x20f40484c2b9342) (w 0x3446680650136 0x202c6158983006e 0x396a41ece1f0332 0x2b1a72dc1a1033e))) (q (q (w 0x8dc46383c91cca 0x26846498c60958f 0x1f646618bc698c3 0x173c5e247dd8fba) (w 0x2f1e3168994978b 0x324e4b287eb0ef9 0xd6a732c5770eb1 0x387c0d24e6f866e)) (q (w 0x39ce0ca835a9ce3 0x85c0064e75866e 0x39e619a835a9cef 0x31ba73dc8ff0f89) (w 0xeac01e4e7d8b9e 0x32ca1d5c091012e 0x8ec6a04cb383d6 0x33362778ccc9a83))))) (q (q (q (q (w 0x39526d0c6291b41 0xcfc6294e55827a 0x2aee2a18aba98a7 0x340a65bc0b7196d) (w 0xa1456c4d038342 0x206e313881a95b3 0x2ef2699c2951a65 0x188c61b4bbd8012)) (q (w 0x32f60d08cbc986f 0x170a539c62714e5 0x18ac6814e7f89fa 0x204e19d88129a07) (w 0x2782312c6251abd 0x18a42c449e18c3e 0x2b4e3148ad28b13 0x1f526afc0591765))) (q (q (w 0x29f23eec7df0fba 0xf3c21d844b06de 0x288c0158b7c94fb 0x3a0611a81a496fb) (w 0x183a741c5770f95 0x21d426e85ed165e 0x25dc67b82eb0e8a 0x173c195893d0eb6)) (q (w 0x203470d876c89bb 0x65c3bf4b2f8c2a 0x29440ab860e9d0b 0x49c3cf4e878aee) (w 0x191c16981830522 0x3a2645b881d01a6 0x13342648293028d 0x66459741478b96)))) (q (q (q (w 0x1efa745c7bb0312 0x230c67b4a0d941a 0xcdc746c7d10f9e 0x3a3e745835b063a) (w 0x61c248801718e9 0xb4c0698ca708d6 0x9bc13e83d709ae 0x106c2db84bf0976)) (q (w 0x1efc3cf85cf026a 0x191c3dd87d10f9e 0x20743768737111a 0x9f6747875b12ee) (w 0x2cbc0c58e6f0efd 0xc5a1ebc7bb0eda 0x32597c3370282 0x15dc4c187cb14aa))) (q (q (w 0x33dc30781a509aa 0x39e41ad831d0666 0xf5c3fc88bb0e9e 0x1f443e787cd0b9e) (w 0x25921ebc27d1d16 0xcf41ad4c758316 0x329e70f8e27034a 0x13742f6877f0fce)) (q (w 0x1fe43a18c5d0eda 0x1f3c3e885cf0f3e 0x67c6f78ca089bb 0xf246bc8de09bdf) (w 0x9bc2b789a105a6 0x49c587898f03de 0x1f2c6f78b590efe 0xc7430785750aee)))))) (q (q (q (q (q (w 0x1e7c2e784dd06b6 0x1d3c3e887cf0f9a 0x9f4745823f0ff2 0x18b41b1427d87ae) (w 0x304413e8e8b07af 0x3a2c1ad427d9d16 0x20e441b8bf289bb 0x1f443e585771416)) (q (w 0x315c3f385f2906f 0x2fce65e81a49073 0x1e7a65ec3350666 0x1f2c2bb8cbd14ba) (w 0x13cc3894a5d863a 0x35dc0d387c90fce 0x269265eca811ba6 0x13cc27e87c906f6))) (q (q (w 0x1f445db81ef1946 0x67c3e68d250ffa 0x90c4c686389aef 0x11a457382eb0702) (w 0x2fb406d87c91072 0x16ac15d8c570eda 0x21443ad86ed0fa2 0x76440e864712ee)) (q (w 0x1b8441e498d84be 0x67c1a18d77131a 0xc74745823f0342 0x32f43cf86150f76) (w 0x9f426e87cd14ba 0x10141c88966907b 0x31bc2cd82f31636 0x1f9c41c8237186e)))) (q (q (q (w 0x349445f8c2b0f92 0x8de3b687d118ae 0x22244c6c2391945 0x2b1c3df4b1b89fa) (w 0x9bc149872d8e5a 0x2c6c4d08c2b046e 0xc7411f8bb703de 0x25dc42887cd0c2a)) (q (w 0x90458c42378f3e 0x8c411c8ae70ad6 0x30ac3e487e71072 0xc742d582bb047e) (w 0x1e7c4bb88510fa2 0x1c0a41cc25f04c6 0x1db441c8b1b03de 0x34943fe87bb063a))) (q (q (w 0x1cb2381c7cd0f3e 0x1b844d08c2b04de 0x1dfc11b87031016 0x25dc428883d16b2) (w 0x1f3452e8cbd0f3e 0x137413e8e8b047e 0xa3c006423798f6 0x13760e48c9884fb)) (q (w 0x1f3c3e68e7d0f91 0x1cb60028afc8e07 0x377241ccc871165 0x308c3c3483d83d2) (w 0x1f345e287ca958f 0x2b9e3fc874f0f9e 0x200257ec18b0efd 0x1f343e885cf0fce))))) (q (q (q (q (w 0x230464048018f9e 0x1efa58dc29109fe 0x6925dbc8c319f2 0x230c47f4bc58376) (w 0x1f3c506877e97db 0x1dfc0428e88941b 0x321e1b9840298af 0x37b265ec20904ad)) (q (w 0x28643b04d778342 0xbcc1758499092e 0x1e7c1958ae685d7 0x10c426442f38efe) (w 0x135446183b3092f 0x49c2bb88e70d5a 0x1dfc3cf87cb0656 0xcac09383048933))) (q (q (w 0x126624c87cc8ec3 0x24aa473c68d1055 0x248c4b64ae798be 0x213a0a3c431028e) (w 0x22a40fc832b1a32 0x1dfc3e587bf1186 0x37be3c38ded8f3e 0x20c433b80030371)) (q (w 0xa840ed86698cd2 0x26dc183824f0452 0x214442e81f91056 0x39f609a865b0cbe) (w 0x3a2640e86fd1881 0x7bc1814e8b8f96 0x69c4504e8f863a 0x3dc24382d506e6)))) (q (q (q (w 0x21473e8dea9d23 0x3a4e11b87869cfb 0x664175c2eb0ed9 0x25dc3ae8875117e) (w 0x20043f385cf0e06 0x18b43e687cf0fa2 0x3a1c69a4e958c32 0x207432385cf0f96)) (q (w 0x1f343e8897710ea 0x33bc73b4d358f9e 0x104c1378a030626 0x25dc46e8aa90b6a) (w 0x60c06b8cce9cef 0x13dc38680851796 0x1db469a85551cee 0x65c0cc86470efe))) (q (q (w 0x1f3c3e885cf103a 0x18641ac81890c5a 0x1e1c7498e950a0a 0x34d605a800c999f) (w 0x205466d831510fa 0x18641ac8ccf0522 0x22fc74882ea999f 0x1d7424588750e22)) (q (w 0x200438189770eb6 0x1f3c3e887e70b9e 0x186431687cd0f92 0x2f2a381ce9305d7) (w 0x34c07b876d0316 0x39bc3bf8e7919e6 0x1e1c3818e93199e 0xcdc0908bb69003))))))) (q (q (q (q (q (q (w 0xd6c64f8973063a 0x186458d88151256 0x3a4c4008291199e 0x23046b08c809637) (w 0x3a4c58d8dd31976 0x1d82400c8010522 0x1db43bf8c751042 0x20743238199032e)) (q (w 0x20863cf86150c92 0x15bc1e4892b05a5 0xc1c137857503de 0xcac09387610c1e) (w 0x173c3bf8a0d05e6 0x1854324881d0dfa 0x1e7c3e7897710ea 0x283667d809a85e7))) (q (q (w 0x1c0c4108ca705e5 0x1e1c31687d1046e 0x315a179c6191002 0x1e1c1798189032e) (w 0x1d8472d8d1e8e07 0x1e7c30a86490efe 0x1f3452e835a9043 0x2ea44814a5d8c5a)) (q (w 0x2c6e09081350f7e 0x9bc04881e705a1 0x2c6c0c3830500ee 0x3ec07c800d00ca) (w 0x2c6c4c74ba981a6 0xb4c0e0826f0526 0xd6c18e8ba905aa 0x208470f8a5d1856)))) (q (q (q (w 0x1854324881d0c8e 0x2692410c7870f3e 0x1c0c4104a5d86e6 0x18644008787046e) (w 0x15d4596482185e6 0x3432d8c3110ea 0x34c07d80f91926 0x1d844298dea9637)) (q (w 0x62c58d82d304de 0x51c3b687bf1186 0x12643bf84fd0dc2 0x208417987030f3e) (w 0x1e1c30c82370c5a 0x193c03141479002 0x97c117870b07b2 0x158441b84f90652))) (q (q (w 0x1c8443a88bf1416 0x7e42bb865b0cbe 0x2140c340638f96 0x2a0c6918096845f) (w 0x10c448184cd00b2 0x8bc09081350f7e 0x3401f806500c6 0x1e1c06980fb01f2)) (q (w 0x54428285ab0f3e 0xa2473840638f9a 0xf6616a82d30386 0x232404b406380c6) (w 0x23ac6188d411c3e 0x18b407d80f9001a 0x51c03183d909fa 0x18b441082f30e06))))) (q (q (q (q (w 0x20043c38619046e 0x51e1498cee80c7 0x342c12b8a131801 0xbce0438d8c846f) (w 0x30940d3837b1141 0x1eec31687cd0f92 0x1f443ad871100c6 0x34642b043d98c32)) (q (w 0x1f2c12b857703de 0x341798087046e 0x18b43e689770e42 0xf6417581471b36) (w 0x18a0a3c0630c32 0x66a031c1471846 0x51e04c809500ca 0x58e04c81630129))) (q (q (w 0xc52175c085049d 0x64c08a43d984fa 0x8546ba4499818a 0x1b860c9816c8c9f) (w 0x1c0e109828f0635 0x5d2400c0370931 0xa4c55f4821855e 0x1c0e381800c906f)) (q (w 0x2dda55fc1bb04a9 0x2c5d94b1b8b0a 0xf661ec831700be 0xec24d3c0bf134d) (w 0x20c21d8c5490076 0x2f42e548318446 0x16c12b4b2d8176 0x113c4c94b7780aa)))) (q (q (q (w 0x2ede27a8caa9753 0x28ca600c92309cd 0x233473380970072 0x28ce6048065010e) (w 0x34824e0c41f1381 0xcc43bc4c2b81f2 0x245be4c31864a 0x315e108831a96fb)) (q (w 0x172a63ac8710349 0x32ee1498ca7886a 0x2ece00581451765 0x317a264c3c50991) (w 0x3e45c34ccf834e 0xf140a284ce970f 0x347e1d1838e99f7 0x25226b0c43311d9))) (q (q (w 0x9942cb44c98992 0x1c3e27a870e9aeb 0x248c4b6890b141d 0x34566328d149217) (w 0x1f0a480c9010f15 0x9c2434d8d9cf6 0x187c4f64dd38056 0x1dec3d587b10aee)) (q (w 0x4d425d49ed8f66 0x1db468c89389c3f 0x21ba49cc7910f96 0x4d47444e5b810a) (w 0x356e6ad87ac9cdf 0x1d9a3bec18d0ef9 0x1d8a3bdc77b0316 0xcac4274763831e)))))) (q (q (q (q (q (w 0xbf447f484f8256 0x1bf43a785611882 0x349440e87f911de 0x3632738c5770c3e) (w 0x1f126c6c7ab064a 0x38dc67c4dd79bae 0x34ec06c87e49cef 0xdac1b684e68fcb)) (q (w 0x3a1e09a8e769cf7 0x3a261928c5509aa 0x1ec2436c1b110d9 0xfbc6004e6f9cde) (w 0x1eb2600ca6109fa 0xfa43a94e919d12 0x3a4674887be8ea7 0x39be26a8e891cdd))) (q (q (w 0x388e4a989ef1c45 0x4d473b831d1b7d 0x3a2674884e909aa 0x3a4e608819709d1) (w 0x3a267488e891126 0x3a5600480b71301 0x1ec2744ce890f7d 0x223473b8c41064a)) (q (w 0xee47384e9792ee 0x3a6614e85e49ce3 0x2bfe1828aff0c21 0x135444a81351d2d) (w 0x3a5c4bc8d8c9d2f 0x25e6744889509aa 0x3636195812b1ced 0x22343e58e711bad)))) (q (q (q (w 0x3a2426a889512ee 0x6d44504dd78f7e 0x3a5e19287ac9ce3 0x3a2426a88951d0e) (w 0xb8c0d682ca9d37 0x3a7e2098e1e9d3b 0x223473d84d51326 0x22546eb8c0112ee)) (q (w 0xc7466b4dd79d12 0x225427484d51cee 0x3a6c6eb8617026a 0xddc5254dd79d12) (w 0x29840ce87c10d96 0x10242ba857f0bae 0x29cc309861106ca 0x1afc43a86dd14da))) (q (q (w 0x135430a8977103a 0x1f1444a83250aaa 0x375c3df43778f8e 0x292e6008e6e8d97) (w 0x1842530c4d51d3d 0x185c2ff85cd1d2e 0x21d473d8a611326 0x13545258977111a)) (q (w 0x18346204a4b8d96 0x2134620460d8aee 0x18843d9484d91fe 0x3a245258a618c3e) (w 0x17ec28985c29497 0x29b662981a48bf7 0x1efc3658e931495 0x1d8e0c687628d97))))) (q (q (q (q (w 0x3a1a525ce830f99 0x2baa6ebce9718aa 0x2bae3e583b909aa 0x1efc5758cf51125) (w 0x15dc47b4aeb89d2 0x2bae5758e9091ef 0x199c6d681911c61 0x13cc297866d0c72)) (q (w 0xca41dd841312da 0x3a1c4df8e1f064e 0x25dc3ad888d0e22 0x1efc3e487d10f22) (w 0x224c0318103068e 0x30044358151095e 0x113c2748e7b15d6 0xc9e74884d50d96))) (q (q (w 0x1eaa333c19506c5 0x25e43a98dd706ee 0x185c26a84af0cce 0xc9c2738e7b09d2) (w 0x253a193c6cb089e 0x2f643d643778772 0x1b2e6f587be8cdb 0x13a41938cf51d21)) (q (w 0xe1e1c38826864f 0x1dfa413c9410f95 0x45a4bcc7ad031a 0xd42575c0c501e2) (w 0x17ec2424dd784ca 0x321664285a08bf7 0x1fea3bdc7630ef5 0x39944a087210b9a)))) (q (q (q (w 0xd4a3fdc3b912ee 0xbc43b54e1f8eca 0x2b060948ac09ccb 0x39be3ba87850f32) (w 0x2c363ec8e2d1619 0x1e2a73bc08510d9 0x3a0e04287af10da 0x39ec2278953095d)) (q (w 0x3a261468bde9d0f 0x2c226b3cd671829 0x104c4134b0994d2 0x3a4e193879e9d23) (w 0x3a2618b8e890629 0x171a74dc1cb1689 0x317c185800d086a 0x276c0d281bf16c6))) (q (q (w 0x2154584833b0672 0x2c2419d894d1876 0x13a47498e9b10aa 0x3a8641789469d3f) (w 0x3940998b371bf1 0x1be443a86b50152 0x25dc3fc89411796 0x1f443c880850c4a)) (q (w 0x8726fcc7cb0f5a 0x37e2751c06500da 0x3a7c3c38c5509aa 0x3a9607d891a9bf3) (w 0x16c6c24ea7839a 0x2fca754ccd91592 0x3a9c75483390676 0x3a4c2748df917e7)))))))))) (q (q (q (q (q (w 0x139c1f48e869bf3 0x388e711844f094a 0x3a626fcc7bf1bf2 0x12042e38705089e) (w 0xdcc00f826f035e 0x100c3b6869f0596 0x2140c781790266 0x190c36d84131882)) (q (w 0x1d6c3ae8941111a 0x1e4443d83b912ee 0x16ac26a87cb0f5a 0x37e4193878718aa) (w 0x13a43cf8bf31d3e 0x2fce71187bf064e 0x37e64918e9112d9 0x13545f9889709fe))) (q (q (w 0x248c3a984e69c47 0x388c3148bf309fe 0x1f2472d879097e7 0x27de4fb82d29c47) (w 0x1efa72dc6291cc1 0x38ec5364bf397e6 0x248c2e384ff1b5e 0x1d4c273844b08aa)) (q (w 0x13a45f9862d0c32 0x29a46c28b0894db 0x2c263fd87cc94d3 0x29b444b84d50f96) (w 0x361623d891a97e7 0x1f341bb875711fd 0xdc08f47578f96 0x1d5e18e87569b5f)))) (q (q (q (w 0x13cc26a86c114d2 0x150c15c81a49d0f 0xe2c416815d040a 0x170453483150626) (w 0x242400642b98b76 0x694108895f0a86 0x58419c833b0636 0xae621a85c10572)) (q (w 0x20b24afc79f1d0e 0x2d8c0d2482d8716 0x20b4534833b0616 0x257c2fa85f90b8e) (w 0x1e7c30c82b91596 0x150c5ef825a8573 0x72c2428521004e 0x26a40d2482d8716))) (q (q (w 0x2b2c4168a690676 0x1c8c3e5482d8c2e 0x16ec2ff472383de 0x20b630b882d12bf) (w 0x6945efc2050479 0x29a40e589090a86 0x38160df8e049213 0x38140d2833b1211)) (q (w 0x11cc1f783f11596 0xae44168a9108da 0x72c29142b98f3e 0x312c0d2482d8716) (w 0x2d844168a690676 0x29b4193879f0572 0x20ba15cc4e917e6 0x24261898317027a))))) (q (q (q (q (w 0x87443e85bd0c01 0x20bc6c4800c90fb 0x1b04484887d0416 0xae43cf84810a26) (w 0x21f65f9832709d2 0x2db41bb871f1035 0x1c7e3e587ad0f9a 0x4f422bc4570312)) (q (w 0x24a2484c4f3001a 0xc6410e819f007a 0x115c00582950116 0x13cc754878710aa) (w 0x2a441f884a51596 0x3a1e0ac80929b13 0x1224010878708ae 0x241c58ea71446))) (q (q (w 0x2a443f083f11b12 0x39ec565887d094a 0x2fcc15c84f30f3e 0x115e1938a6d09d2) (w 0x1572391c7230631 0x23bc3e583b91496 0x1c8c09084bb0df6 0x1e7c22b84130b82)) (q (w 0x13541938a6d09e6 0x14448485fa88af 0x3f414685c10b7a 0x2d5418a8317001a) (w 0x57a2fdcea910aa 0x139c704815f87d2 0x9c2ff84550b7a 0x1e7c1c584850042)))) (q (w 0x185c4af8617064e 0x1db40c7871e8043 0x17ec75380210f5a 0x115c30b801f0f0e) (w 0x2fcc15c84f30f3e 0x861938a6d09d2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(15,14966702233),(16,40380047027810986974883943830651371611),(23,14564253847),(25,46528334626506628647488815721754034182),(29,116561924137097),(49,1117014766332076160),(86,65289816489413132611166344),(87,8117414157133615882380),(100,64383048328715367900954771),(118,118477903405421912725274630),(130,1089975026156232870),(135,15705260107),(145,122608500039853),(155,27202970889757340920266758),(163,7674710309364042915976),(165,119859250954395),(166,128105386942614),(175,995408228329308296),(177,936852636879143048),(206,222104838832168),(213,31131758528153741401669642),(231,614090803558139169737283010694),(255,17531121683048928624328710),(279,157233317101590),(283,8966104026350481457291),(309,4132304886632685076520),(318,842273747645841542),(333,1103514962096447634),(345,121508719665298),(348,4929204959449361996516178466824283),(373,166029410254886),(377,15772016779),(378,36270136028414079079350296),(403,1094496220117393467),(436,222656742391880),(443,1630365194696540251),(449,1121528813333446825),(451,8191322754810601742471),(457,4722884429816101527578),(464,8191349782456284315798),(469,6198826668279202939014),(472,596752388752168830615831494825),(479,1558304301049856011),(487,8634076146023963771018),(491,16174817440),(492,4908892835657731628581331590660230),(518,132506923557069),(540,8966135553199758000274),(550,134706416476340),(553,13208337187767973240879),(562,1540287703315832914),(587,8966117539901095993546),(588,707149264204226696),(597,136354006221005),(612,8634076146574324023435),(622,74962256293718160435437736),(623,1094478076094881946),(628,14832844956),(629,8966117539351138853014),(663,13208413748962376736809),(667,36271648864101102147436584),(683,297140974715045566830726447156),(696,71032730830600308289519770),(708,1121528812595183789),(718,15906709713),(719,77380144830936418998681800),(753,4464621008333423632416),(756,7708226811946639649682388093968432),(761,576527279736946744),(774,38689906381258822146285594),(778,3539072),(786,544971292731113504),(792,213856219643910),(793,1666398390298755122),(794,216055242899462),(795,218254266155014),(796,213308745809960),(797,34456525915544702910005266),(798,222652312666118),(799,224851335921670),(800,224853617901608),(801,3449143),(802,31435871654542306642878486),(803,3514655),(804,3547451),(805,38689795673764535720362044),(807,1058470171944280203),(809,851283145454321821),(810,3514649),(811,127004733890631),(812,3383583),(816,70370891874318),(817,2351232),(819,140750441652377),(820,282281158557949450902709796903),(821,218256548134952),(822,105557076099114),(823,3187043),(824,3186983),(825,140750441898157),(826,3186987),(829,3252579),(832,504449343190302792),(833,77380440032896890051510454),(836,1734183115005916004366),(838,3547439),(840,9150404801458388541468),(842,3186995),(845,11141234734),(846,34758831188952051322503190),(847,576491542320398358),(849,1292580925502537766),(850,3547447),(851,986403777450582091),(852,3383611),(853,9187437903399454187670),(854,32644945066126123295170586),(856,13208332681418425950255),(857,1441187618846343216),(860,3088705),(862,316932297167909148723666690062),(863,3547457),(864,999917878962176135),(865,4206317070399232901192),(866,111829881506892948957519927),(867,8670969634721743126733),(868,224306009833544),(869,1288149344155197472),(870,126455515504777),(872,3318099),(874,3023183),(877,3481935),(878,3514703),(880,6936682921528952782988),(882,3187027),(883,1090000867430719627),(885,3288653839),(886,3449175),(888,3514711),(891,132506990739649),(892,3948017612969488891918),(894,3514715),(895,3431499767861029175324),(897,71031291808897980798419078),(898,34456525915544701768908806),(899,4722776358269995270214),(900,12322906983029065572432),(903,35063092001903540909523014),(904,3449191),(905,576517933821083686),(908,33853797224871843798024232),(912,3416427),(915,1153054011463368893),(917,134705141162158),(918,17531416866987303042629638),(920,576522881690370096),(921,62129588469840),(922,977380085656101010),(923,3449203),(924,34760233285634986286137366),(926,36272091640008665385730100),(928,4464634545524142047297),(930,3449209),(931,70370891874326),(933,4462605538907061055616509398958228),(934,96718788228419618752167965),(936,70375992688700),(937,140753663402189),(938,576496490458251296),(939,8855491101603815719003),(940,70376529690716),(941,3440768),(942,3473536),(943,4722884453457749278807),(944,172627285393437),(945,85772108046369),(946,1116992773347090489),(948,117657945169943),(955,8707921672960839467182),(957,105563586494497),(958,981870486714064929),(966,117659959230487),(980,1035945574924869696),(988,981902378725490711),(990,576490991020875790),(1006,916150591401302634678472015922),(1008,14832836817),(1009,2629919),(1010,38688024574643932191997977),(1011,136354877808745),(1012,4280058992004488953888),(1013,1288079525166710806),(1014,103366643826715),(1015,12482994203),(1016,1094503917638443206),(1017,119311441690777),(1018,13872496542763753201752),(1019,1035947773545725979),(1020,3383424),(1021,8965694142704733880411),(1022,3481959),(1023,4722884455657577693222),(1024,761194658957279379),(1025,8966176069101918003375),(1026,9150666051479267770566),(1027,119311240405195),(1028,8191340775256492564627),(1029,133602944950419),(1030,3547423),(1031,1058448728514674830),(1032,11142297321521979711530),(1033,1085496715363328157),(1034,133603213631638),(1035,100617059221639),(1036,100617059246215),(1037,11806425149669892284448),(1038,3506304),(1039,2482463),(1040,66497856869826268782346380),(1041,100617260548135),(1042,108205613165563492789141574),(1043,1053912687723634770),(1044,1288079525166710798),(1045,11142315338119512449038),(1046,1040455773166362759),(1047,1094477525801844870),(1048,282266651374322594358569009170),(1049,11437526296992653131814),(1050,36573880323514957748928556),(1051,1094498968963309715),(1052,77380403125892995611984040),(1053,999917328803635350),(1054,8634125667475574325417),(1055,102816283074587),(1056,2629947),(1057,9150666051479267631279),(1058,1153058409375522969),(1059,93693927983656080322551830),(1060,8486484158686758821927),(1061,120407060603014),(1062,4169446096402129584154),(1063,3394610777814538207261),(1064,3416379),(1065,2580767),(1066,102814874558598),(1067,3099395317540793450536),(1068,127005875364010),(1069,1094495120471548102),(1070,3481903),(1071,316932297315451575566598406158),(1072,1445703312900284454),(1073,6369280803736230665563365718851643),(1074,1292563883072208918),(1075,3247018808625516986390),(1076,2547999),(1077,16711925953),(1078,4722830383870988599310),(1079,4722830383871055749134),(1080,96218878427275),(1081,1040432131183337622),(1082,3416445),(1083,1153058410180829337),(1084,9445854495651665379495),(1085,136352328237113),(1087,842269349062525062),(1088,842267148361449518),(1089,129205167055014),(1090,1062978718233223343),(1091,98416693690502),(1092,1094504467595583658),(1093,3383631),(1094,3416411),(1095,1094503917571162290),(1096,2744607),(1097,2031745),(1098,16644964481),(1099,16644571265),(1100,1085494517078286505),(1101,3800425643782279733262),(1102,1040432130981970062),(1103,35737349390365),(1104,13208413754460270542886),(1105,128650578813027),(1106,116560246309013),(1107,1085496717779533997),(1108,14631010331),(1109,216198623187435542),(1110,8191327264458348347539),(1111,999917329071677587),(1112,6369444173129812637842476311650351),(1113,9445849990953869033640),(1114,100617059377294),(1115,70370891841550),(1116,869297544702107818),(1117,102816619372691),(1118,140753663369417),(1119,3481969),(1120,8633945524040772264110),(1121,14631010397),(1122,72846304000435343800713352),(1123,129206173802669),(1124,131957301846188),(1125,11585037195888474431514),(1126,94018982731912),(1127,9003105606937009897652),(1128,130307833077932),(1129,1153054011463368876),(1130,1121530462600880281),(1131,3099395317538511470598),(1132,1918659564040838266886),(1133,32340684347767820887670790),(1134,3416435),(1135,11142315338119445266446),(1136,1612380482732572742),(1137,1116976274834137143),(1138,9445854468161861484716),(1139,15975362285431414972430),(1140,129207784136843),(1141,129207784038539),(1142,8191345281055680061587),(1143,3481963),(1144,1418692713071067178),(1145,103915594293390),(1146,11585073225236054728730),(1147,13355951674953587712047),(1148,4722848401019082522671),(1149,11437445227251558137903),(1150,110514274640038),(1151,1711429987989159996),(1152,9150449851754151936057),(1153,1094495120404332698),(1154,1657386792460615728),(1155,864776894657568827),(1157,74962367014719950027464904),(1158,113643749955257344492765209),(1159,8634112159971199967296),(1160,1914089222441615402),(1161,1914056233065988110),(1162,17833685210871661313736710),(1163,1058470169930997930),(1164,136355885252797),(1165,1094477526070509718),(1166,1094477526070542490),(1167,869297544030929050),(1168,106114147680413),(1169,133605831188693),(1170,8966135555399117086874),(1171,999917328870744214),(1172,121509793349768),(1173,118209782145162),(1174,999919527894032538),(1175,851278746333962378),(1176,1288077324331466777),(1177,1094498968359362743),(1178,124807925784691),(1179,100617461899411),(1180,579421831558026406500090994720),(1181,576527280542253112),(1182,66528171720760),(1183,576511335945879578),(1184,576519582350270546),(1185,3357685765020355543046),(1186,1292566082363932698),(1187,8633918497494601515146),(1188,8634076146574324023500),(1189,1441187618644819997),(1190,130307833176236),(1191,1630365194696540234),(1192,109412682498185),(1193,136905372786896),(1194,93698687838172068329078806),(1195,1153027619626918041),(1196,27506272503542194532073478),(1197,3948017612969488916494),(1198,73448995856160252103032966),(1200,9445818460807399899309),(1201,134702725243050),(1202,1288061931168702486),(1203,7674746346958362968204),(1204,70371898556442),(1205,1099011914909311159),(1206,1117026313418997970),(1207,1085497818096238760),(1208,7453250304037310546059),(1209,8966176068551893532811),(1210,1085494518957400233),(1211,3408000),(1212,12886179873),(1213,70376529690684),(1214,576509136654090262),(1215,576517383058546710),(1216,69521204589670402100478086),(1217,100616656593031),(1218,720660063086346375),(1219,576509136654090295),(1220,73450914529229594131062918),(1221,16712081630),(1222,8855504637700055998634),(1223,576493741612089370),(1224,576493191252230170),(1225,8486502191785355919560),(1226,17181450393),(1227,1053958323832209555),(1228,1950088878576943126),(1229,109413689245831),(1230,13356163207),(1231,74962440756647601322213550),(1232,1035928531555958952),(1233,1288077325875019802),(1234,13208413754460270772294),(1235,14161469587),(1236,1153058409308422313),(1237,1121523315976364201),(1238,1121529913046130869),(1239,114358605643809),(1240,8966176093294126874824),(1241,633900564675690833456789905588),(1242,1121530463808970968),(1243,11585037213481465954351),(1244,633900564712507752163266846871),(1245,1080992019110232231),(1246,1121529911972389045),(1247,1558296054712582203),(1248,34759827421229969580310534),(1249,75264118773201901591347400),(1250,8191340772507713495179),(1251,119860459298951),(1252,1396163716999209010),(1253,1062978719844090060),(1254,972895731105456151),(1255,710644987285519223380114792462),(1256,869297544366366874),(1257,9187564019033635643561),(1258,1504258906229702730),(1259,1612380482799722594),(1260,12282380423),(1261,136355885326525),(1262,91276076326414622486913038),(1263,7708172360418669928648870353133650),(1264,62129588273200),(1265,190767415115790),(1266,34456525915544701164929030),(1267,133605831123122),(1268,184170345349134),(1269,224854490456104),(1270,72544183234994528905068603),(1271,9187573055923462799573),(1272,3210111812980367835146),(1273,140750441783453),(1274,190222692999197),(1275,981904029939851442),(1276,1085496717980573866),(1277,576496490189815840),(1278,186368428949510),(1279,1032515441575166139564779077658),(1280,264944558653512676857186967592),(1281,8523395679382683443335),(1282,1292603469584891964),(1283,576490991020883993),(1284,15975456864322930016288),(1285,13355951674954057474095),(1286,12323145694153301082126),(1287,1080993118353596618),(1288,8966198612941531087050),(1289,96218677207186),(1290,27506272508045244336586758),(1291,3357699280767241740306),(1292,4169455099202062680104),(1293,1153027620029702304),(1294,1153054011530477741),(1295,140754200232053),(1296,1612345848116297815),(1297,999917328870269063),(1298,14020102020550821240924),(1299,73148203422957272563351750),(1300,33853944816841031007174696),(1301,1085494518957662409),(1302,1666398390298886194),(1303,1121523315976626377),(1304,8966203116541158547657),(1305,596753294081258281509414183051),(1306,140753663525065),(1307,34458149440711615975153682),(1308,132506722107585),(1309,9150679564477508780242),(1310,1094504467595583690),(1311,8191327264457341984921),(1312,183624683593798),(1313,1378133375638200343),(1314,1085496717980950733),(1315,140750441742493),(1316,17181450397),(1317,16108044397),(1318,1630361895557636173),(1319,824254950284607626),(1320,14020070494803673833564),(1321,8966104026352293486731),(1322,8670969634721742938251),(1323,127554691580057),(1324,1094475326778589318),(1325,65289927314005407328051336),(1326,13208765039629923311714),(1327,127008761258150),(1328,16107700353),(1329,8523395679932774531207),(1330,1089975025887764626),(1331,8929066404872709161106),(1332,8965964399368870273158),(1333,1058449279075721355),(1334,8966203115990731669719),(1335,35738087718944),(1336,27506272508045244403736594),(1337,940931148387079202435282509884),(1338,1058452027854921882),(1339,202317723664461),(1340,73148535482366097423524041),(1341,999920078253408331),(1342,599233709365912283561411625098),(1343,599233709365916789913845137612),(1344,133603213631654),(1345,121510733349021),(1346,32038452888361113923944458),(1347,16711688380),(1348,8560329705972183711912),(1349,108203104088588605979025455),(1350,1540294300318351379),(1351,16174973137),(1352,136903762043084),(1353,1044962122311344342),(1354,136903761952921),(1355,136905372786904),(1356,136905372664009),(1357,136904768684225),(1358,11806492703664504242208),(1359,8966117539901095518355),(1360,1441187618846277664),(1361,14462706747891402465286),(1362,8929070911221921120426),(1363,18438258805648117498970122),(1364,576524531696156754),(1365,842273746773524627),(1366,122608500048032),(1367,14966857888),(1368,842273747780214938),(1369,1121529364297031849),(1370,972870438983245974),(1371,140753662451793),(1372,119311374540951),(1373,9187519004481060266153),(1374,1153058410113728693),(1375,100617059385513),(1376,1288079524898250777),(1377,1067475172176052429),(1378,8191340771957957787802),(1379,15503646766),(1380,1094478076094898330),(1381,1121529911972421813),(1382,779210707002572936),(1383,8966153550553756844200),(1384,8855491099955487432747),(1385,136905372795052),(1386,1153058408301764789),(1387,7674566196924746129544),(1388,8966135536155247419546),(1389,134702725243034),(1390,8191340768109532520602),(1391,1666395090622799925),(1392,1711434386572542012),(1393,1842034374364004401),(1394,1288077325875019790),(1395,968374536944009367),(1396,121510599155912),(1397,65289927079803932852248712),(1398,8966176086144348250251),(1399,508942496047685664),(1400,1121529913046376658),(1401,1121529913046393045),(1402,8966117539350199099539),(1403,8966117537701803770003),(1404,851282596369686674),(1405,1094477525197996179),(1406,10469253145),(1407,7708093149182888026333965084745754),(1408,13355924648406880313355),(1409,1089990971155439762),(1410,12618090910408166268950),(1411,36574249190831991095230496),(1412,8966198554109336584283),(1413,124802153930794),(1414,4868357726706999517317468692652046),(1415,576493741612023834),(1416,134706416558269),(1417,9445854496752922329268),(1418,9445854495102983676084),(1419,1099011915513651378),(1420,1612413468148555814),(1421,9445849990953801924781),(1422,114857398717870573949255740),(1423,74962367014719950362837190),(1424,931005870027791523546487750760),(1425,116009685147786),(1426,14966857881),(1427,1085496717980688557),(1428,1058448728716075162),(1429,1094503917571096746),(1430,133605830647955),(1431,986394433816969373),(1432,224854087524358),(1433,100617260572810),(1434,1441218405574549536),(1435,14020966698481915174944),(1436,1747432393037717551),(1437,222657211752454),(1438,96718788228419618550841369),(1439,1819489987075645487),(1440,102816485294234),(1441,133605831155925),(1442,11745411207),(1443,1058466320700645515),(1444,1058449279075868826),(1445,1094503917571219669),(1446,1085494518957334697),(1447,1094478076094881962),(1448,8670987648019666911370),(1449,1058470171877130378),(1450,1094478076094660755),(1451,1153027619626942621),(1452,106115557032093),(1453,1049465169229701254),(1454,128107668996300),(1455,8966176092743431536844),(1456,1121529913046163637),(1457,127005338452137),(1458,106115557187752),(1459,103366643802282),(1460,1288079523354746894),(1461,136903762042904),(1462,977399328853729337),(1463,140750441898152),(1464,1896072624640639014),(1465,136904768684149),(1466,8191327264457341853834),(1467,11745321099),(1468,8523382168583801094294),(1469,864795044317855900),(1470,73148203422956718444896391),(1471,98416425255046),(1472,8966135548799832473746),(1473,14020102020550418202669),(1474,8486502191235264069766),(1475,69521425968616432762773638),(1476,1094498968963571890),(1477,1094498968963571893),(1478,18438037404183536125165574),(1479,73450582456316567458594962),(1480,8929066404873044705419),(1481,127005875363990),(1482,1153054011328667819),(1483,8523413684433464967302),(1484,128655343083563),(1485,73147133372170714242826386),(1486,1612398074918617126),(1487,1040449725651321031),(1488,129204025663563),(1489,1878064824006098994),(1490,576487143736950822),(1491,11437499272096421175334),(1492,69521425977623634031296712),(1493,8855495625550381531290),(1494,127008760782983),(1495,8523395679932774949014),(1496,1040455769877831815),(1497,73148203427459771806474379),(1498,14020507366508523847740),(1499,13355960682153648021546),(1500,1089992620221554834),(1501,126456051392551),(1502,1099011909875818634),(1503,132504104018001),(1504,1414162722278776874),(1505,1094492919233421465),(1506,824257699600760999),(1507,16174817433),(1508,129207784546474),(1509,70371898556438),(1510,1504258906229702670),(1511,1058470171474722986),(1512,10469515325),(1513,1540279456911474743),(1514,936833944040595592),(1515,1657386792527921232),(1516,35738087735338),(1517,164378196393990),(1518,103366643802285),(1519,8707709982336936681612),(1520,824256600088977543),(1521,102816283992218),(1522,8191340768108727459987),(1523,1040455773099180166),(1524,1094503917571063974),(1525,1094503917638443174),(1526,14020507366507517141052),(1527,995415378779332754),(1528,842269349196808334),(1529,614091710363161846947245457499),(1530,1504261105521393734),(1531,73450730043779953600913542),(1532,968374537145409671),(1533,73146911988722732079726738),(1534,8486321992267675230262),(1535,6346400623067902591112),(1536,1094503917571252442),(1537,1153027620029767840),(1538,3357699280217485934598),(1539,761196308224721044),(1540,11745443979),(1541,12550791307),(1542,8670987648018593210506),(1543,1058470170803527855),(1544,16711688352),(1545,1099011912359174291),(1546,67103352950441142543122578),(1547,127008761045127),(1548,11745435783),(1549,96217066496134),(1550,96218677297287),(1551,96218677321863),(1552,11745288327),(1553,15503646895),(1554,12282355878),(1555,1085496717980590253),(1556,9445854496203032281255),(1557,8966104026351018393747),(1558,8191345281055142944907),(1559,8670969634721742692491),(1560,102265050898493),(1561,122610243788823),(1562,130303873360038),(1563,13577348635934797389872),(1564,7969898751338826875028),(1565,136905372827879),(1566,576519582283071502),(1567,1004422028345139366),(1568,1558304301117038618),(1569,1153058409979478189),(1570,4908912643605202259445476209877192),(1571,13355929156955920621615),(1572,1094503917571219657),(1573,1121523315976298665),(1574,1049453073729175692),(1575,936841642433953932),(1576,168778524885032),(1577,122608499925149),(1578,1572993),(1579,842270998598467723),(1580,136349643120727),(1581,7969808679346547925142),(1582,136353804386393),(1583,11745411211),(1584,73148498426729119549341864),(1585,128104850071694),(1586,136905372811433),(1587,1153049062318211161),(1588,1040430481714544807),(1589,999914576467411037),(1590,1121502422637977753),(1591,544999334170386520),(1592,918845935957803149),(1593,7969808679346547925128),(1594,810744151469572235),(1595,119311374590104),(1596,1085473625619144864),(1597,16175055041),(1598,16174817468),(1599,136905573990593),(1600,1117026313418735794),(1601,13208386729564038815782),(1602,77380144839949663822274726),(1603,183631797108750),(1604,1117012566838542363),(1605,136905372827856),(1606,11744370703),(1607,224308023345251),(1608,119860794843274),(1609,10552519480646496944150),(1610,77380403125894091969519783),(1611,12282093703),(1612,9150666051479267508390),(1613,96217066496138),(1614,8965941876972686794890),(1615,9482684926257677164683),(1616,8707921672960638042284),(1617,1080993118353195178),(1618,12618554848791562485782),(1619,1094498968694833299),(1620,1558304301049856026),(1621,1630361895557619754),(1622,1153054011328569487),(1623,981870491076845706),(1624,129204361732262),(1625,128103306305670),(1626,132504104689837),(1627,103366643605651),(1628,118209782366361),(1629,1094498968694874259),(1630,129204361732238),(1631,1094503917571096749),(1632,842273747646120104),(1633,1090003059340124272),(1634,1116992770998689846),(1635,13873054991866326212664),(1636,129205234262191),(1637,1099011914909573335),(1638,1094495120471548039),(1639,11745189927),(1640,8191345281055143190685),(1641,8670969634171383144587),(1642,6899906535768945041562),(1643,140750441906333),(1644,1094478076094898346),(1645,133603213631623),(1646,842273747176325270),(1647,842273747176317063),(1648,75264598447077018861682856),(1649,140754200174793),(1650,96218677297291),(1651,1103498469489172659),(1652,842270998598623371),(1653,824254950485901447),(1654,842273747578994835),(1655,118209782366355),(1656,127005875388591),(1657,1040434330542112918),(1658,16711688349),(1659,66528171753532),(1660,73448811158990298909474842),(1661,8191345281055344517259),(1662,986391134476779675),(1663,17181663447),(1664,1153058410046750900),(1665,1121529363625943209),(1666,7626485627525553365355790273511464),(1667,11437499272096421175318),(1668,70373710807054),(1669,1094495120404078731),(1670,100617059377302),(1671,100617462005907),(1672,119857236893723),(1673,10552519480646496944142),(1674,75264524655623515695136942),(1675,8486484121854260568154),(1676,14630608971),(1677,837755298705260571),(1678,8486186851289478258711),(1679,128108541304966),(1680,1094495120403939478),(1681,1094495120404390089),(1682,3473521),(1683,183623408468015),(1684,1504258906229653551),(1685,1396163716999208998),(1686,6125438744705404038538038238920710),(1687,1288061932712206361),(1688,67103352950441142341681286),(1689,77682450086326068823122067),(1690,85222285721734),(1691,96718788444595699669393440),(1692,166029477404710),(1693,11806492703664571342873),(1694,11437247068317056942099),(1695,777516413555760094553181634604),(1696,16108069005),(1697,1819518574713471015),(1698,968358042658816138),(1699,118207768879242),(1700,1121523315305357481),(1701,3506368),(1702,134702725259445),(1703,136905640812658),(1704,1966209),(1705,65894279435249244284600468),(1706,837769598330101899),(1707,1441237647028060192),(1708,10200997911),(1709,12886147105),(1710,14966857916),(1711,4908892835657731624059587538313355),(1712,8191345281056015605907),(1713,1099011913835569335),(1714,222654258888719),(1715,67103352950441142543343768),(1716,1067467472507240590),(1717,14966857885),(1718,96218609991815),(1719,1630397080600928330),(1720,297140974715081595626671513649),(1721,1094498968963342483),(1722,111225898279994892218802223),(1723,1089973376687399081),(1724,127005875183751),(1725,837770148085809267),(1726,222109000056931),(1727,846779546430816403),(1728,10847144907794660253719),(1729,74962256293718159898493070),(1730,73450471757835527735664806),(1731,6936696433977169445003),(1733,8966117539901095764115),(1734,8965694131158787776541),(1735,129207784300683),(1736,1040455773099180175),(1737,11745468555),(1738,12953321533),(1739,1914089222441812010),(1740,100617059156103),(1741,12282355847),(1742,9482495751430874677409),(1743,213858971246598),(1744,136905574195431),(1745,127008760971369),(1746,77380440019381143165788331),(1747,62129588420650),(1748,1085496717511073962),(1749,11745411087),(1750,213858702778378),(1751,972870438983245972),(1752,1049465169229701263),(1753,176482018394126),(1754,162181455118376),(1755,1153058409375432857),(1756,224307486441571),(1757,508942495980576800),(1758,1010267275345448851108805279782),(1759,132504104698013),(1760,11437526291494759424041),(1761,767614100285683728870908674075),(1762,12953542813),(1763,2176950012070290743302),(1764,4722632225487585665066),(1765,2176963526717933445159),(1766,213862125977699),(1767,3911169165217732329512),(1768,11142099159290017587238),(1769,999917878961627271),(1770,8966176092743229816966),(1771,96718788444595699669467183),(1772,11585037196439035723823),(1773,77380440023888041193398439),(1774,1053944579131539622),(1775,1067481767030939687),(1776,824242854582894726),(1777,972888030699503764),(1778,8965959893569615552647),(1779,7261399777570449922909246547361830),(1780,103916131229862),(1781,1288079525166833696),(1782,1053962172055650351),(1783,1053962172055797916),(1784,83021718216736),(1785,103916399558813),(1786,3357541632787702046726),(1787,1121528813333086377),(1788,614091710363184366588810461275),(1789,130304678666394),(1790,66497856824778177679360139),(1791,1094503917571121322),(1792,1058458625931321514),(1793,13208332681419566800943),(1794,1121523314097250473),(1795,14314966166514163875880),(1797,1058448728514674823),(1798,77380440028388890766655667),(1799,1121528813870096557),(1800,11142045110595588571147),(1801,1103503417291497651),(1802,9445854496201757081752),(1803,102816082665614),(1804,157233317150742),(1805,1288077325338148889),(1806,1117026313419038930),(1807,792356585258758943291015135264),(1808,1040455772226789511),(1809,1035927978443669551),(1810,1153054009718284457),(1811,1089998115900416169),(1812,72846267003352858871840936),(1813,134702188167317),(1814,1080983767806246939),(1815,576510782230208526),(1816,576510784042172438),(1817,1058470170803527819),(1818,4722911480553876947000),(1819,806214706070511642),(1820,1153054011463360681),(1821,1085496168560468137),(1822,576493190044164110),(1823,2351296),(1824,27506161791550352840015878),(1825,77380439906765310535114906),(1826,761196308224655500),(1827,846779545893945483),(1828,14905478146905801613352),(1829,119857237680263),(1830,616567288468572639522555617454),(1831,6641584559244304302216),(1832,16711688345),(1833,6899861494274374975636),(1834,102815948316811),(1835,6899893025519281840267),(1836,119859250946183),(1837,136905372663977),(1838,837769592356388891),(1839,8117490718327281238164),(1840,1153058409979510953),(1841,981886983817609243),(1842,8043465029807218630713),(1843,66196547657538609962229900),(1844,1153054011261845673),(1845,105556270645270),(1846,864738960902316064),(1847,86447346507247450219020379),(1848,108203325476538536287461383),(1849,106115489833113),(1850,106115422724249),(1851,576517380843626538),(1852,106115422855328),(1853,14832845001),(1854,282282671486287045049480241184),(1855,1099011915513651410),(1856,130304208887976),(1857,69520318997290987234385962),(1858,12953329692),(1859,66800826086393288254914696),(1860,8965964399368870363290),(1861,1053912687723634714),(1862,1117025763125854268),(1863,1414234198319259698),(1865,1094496220117393594),(1866,69521204589670402100715667),(1867,12885401659),(1869,15503581319),(1870,11437526317883373985814),(1872,73450877460084016599351430),(1873,1053937981793214605),(1874,8966085996559346221191),(1875,8966158069546815512711),(1876,8965964399369407144070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570354,get4 s2570354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30546b3800b128d 0x17ee02b809688af 0x29b427987570041 0x16fc300402189aa) (w 0x24a238fc543182a 0x6942a1851d03ce 0xc5c41780570416 0x1e7c5b08855062a)) (q (w 0xe2c5ba85228e47 0x1c7a391c723000e 0x17ec005831b1b5e 0xcec5b08ea1034a) (w 0x17ec4d581a48bf7 0x147a2fdc33b16c2 0xe2c0d28b750a86 0xcec0b285fb000e))) (q (q (w 0xfa4391816102d2 0x5863cf8b6107e2 0x3a8228fce550349 0x3a1c4a345fb90aa) (w 0xb401184850b7e 0xe2c5d685230bfe 0x2aec28f85fb0f3e 0xfc41f481610c2e)) (q (w 0x1af20b0c79f16c2 0x2db43b68265010a 0x17ee3d687910f9a 0x1dcc38fc0d91c31) (w 0x63c2fd47238f2e 0x1e1c2fdc7ad0eda 0x24ca3abc4a518aa 0x5843ab829113ee)))) (q (q (q (w 0x8449184e70f3e 0x13a41938bf30572 0x1e92010c7bf14da 0x58644a87a30ff6) (w 0x288a15cc33706c1 0x56430b83150b82 0x154c631835b06ba 0xe2c0e5882d0a42)) (q (w 0x1d5e3cf833714d2 0x12ba22bce7508ad 0x170422b844f1cea 0x13546fc8337062a) (w 0xcdc7548855112a 0x21f60cb82b888af 0x58422b89098c2e 0xc9c5368e7b0eae))) (q (q (w 0x115e274802109aa 0x122422780f5095d 0x48449f49298d82 0x24a420984d5112a) (w 0x20124afce7b0716 0xcdc4af83150b82 0x24a426a832702c2 0x842748e7b0716)) (q (w 0x8724afc45714da 0x2ab40ac83170246 0xcdc22b800712be 0x135473d875702c2) (w 0x8453684e9064e 0x18ac66b41618f7e 0x5843cf8457866e 0x8627483270042))))) (q (q (q (q (w 0x104c44a84d5104d 0x13fc4918a6d12da 0x1fea010c7bf0042 0x1e9430f87a309aa) (w 0x264c2df85fe82c3 0x1f2c5308b088eaf 0x26a3fdc4d514da 0x115c3fd482782ca)) (q (w 0x29b4274832702c2 0x2d9a010c7bf0042 0x22120b0c353063a 0x306a22bc3ef07c6) (w 0x9543fdc257037a 0xb22442cb1b034a 0x1e4443d89a5139a 0x1d6c38886430f92))) (q (q (w 0x225e3e687d1112e 0x221444b833716cd 0x9bc14682950c2e 0x358c2e384f31326) (w 0x112c22a8923089e 0x39ec600845709ce 0x3a4c01084e90426 0x225e2258ba8910b)) (q (w 0x374c18a8165012d 0x170425d800d0242 0x13544c98413086a 0x168a4afc977111a) (w 0x3a0c17085f30a4a 0x257c24587910fa2 0x15a40f782171126 0xfbc1f883e30ade)))) (q (q (q (w 0x13a444b84e707d2 0x22143c38e7b1d26 0xb1a4afc0211802 0x1d6c321869f1a3a) (w 0x23ea4e6c7650f22 0x27343d7878b1202 0x9bc47dc75b0c86 0x139c22584550b8e)) (q (w 0x257c30b801f0ea6 0x300444988850f0e 0xcdc6df47538042 0x1d4e74984e90ea6) (w 0x1d4c4afc62f0c31 0x2ac1dd89e4939b 0x215425d84bd001e 0xc7419683150242))) (q (q (w 0x1f324f2c26f0b56 0x27941a889f784ca 0x223435a87ad0eca 0x224c4bb87f911f6) (w 0x13543c389cd003e 0x221474984e9064e 0x23ee3a980211802 0x12bc01284770229)) (q (w 0x12ec20989931252 0x4840ac815d10aa 0x225c19b84d5062a 0x940ca809282b3) (w 0x264c5118929095e 0xfa444b890b0b82 0xcdc535882f07e2 0x224c4bb888d02b2)))))) (q (q (q (q (q (w 0x1d4c73d889709ce 0x3a4c47d80211802 0x13a447d890909d2 0x24ac40a40259d26) (w 0xfbc1f1856f042e 0x39ec44b815989ce 0x358a0aec0211802 0x20521f8c44b08aa)) (q (w 0x358c0ae847788f6 0x8460083f1133e 0x3a4c44280250522 0x223443a89de804b) (w 0x1d5c20985cd12ee 0x57662a89930bfe 0x12be3ea81b10f2d 0x13540ae84a50bf5))) (q (q (w 0x944c5878718aa 0x225c2738e9308ae 0x5760108e7b1802 0x17ee3ea8e770f2d) (w 0x3a0c2fd82651c45 0x18a42b781ef0f0e 0x3154749845702ba 0x139c1f183ef004a)) (q (w 0x39ec0108c01112e 0x17fa0aec02510d6 0x115c2738a9108aa 0x63c3de43e38c2e) (w 0x1e443d6876d010a 0x1d4e14687ec88af 0x7c3c38c5508ad 0x940ae879f07c6)))) (q (q (q (w 0x3a4a012c3270042 0x57430b802510fa 0xfc40ac402589d2 0x1efc01280211d26) (w 0x964328e188043 0x1c920acc67b0e51 0x16c66c415d901a 0x225c62243279592)) (q (w 0x321f1c0211326 0xfc616b8bf901f2 0x3684314853b1625 0x13a66868cdc88af) (w 0x219a33dc02719d5 0x95c3c3472981b6 0x151c58a8e608eaf 0x1fb626d884e8f7b))) (q (q (w 0x1de2427c5db0bfd 0x21963ce87a312b6 0x38a44d082ad18c1 0x221601481d490cf) (w 0x225e20280771799 0x23ee12a8db104ad 0x24260c087eb1a35 0x2acc0d2833318f9)) (q (w 0x9c5be490b996a 0x256e032816e9253 0x140a4e6cd37158d 0x3a6c12a8be70412) (w 0x27961438cee93bf 0x252456c0f91159 0x1b40cd4a618466 0x2142004a6b812a))))) (q (q (q (q (w 0xcec0368bde94db 0x120c158844c955b 0xf842084ac985a6 0x2c4e26a88fe9613) (w 0x60a58ac23b02e9 0x13bc5c34b7d824e 0x2ea60a08cd4970f 0x2f7e003800b01fd)) (q (w 0x2fce22080a911ad 0x2e32600c1dd0491 0x284023801903ba 0x6140c1824d0496) (w 0x2e36152880d0d1a 0x295a535ca6b0131 0x30ea52bc1c30a7e 0x79429b4c158b0a))) (q (q (w 0xd5c5c68354988b 0x27c0c04b8d8d7e 0x180204fc0d5020e 0xc7c1a840d59592) (w 0x7dc31e819d05b2 0x92c0d481af03e2 0x2b2635f868d049a 0x335e0b787e1023d)) (q (w 0x26a66ec663030d 0x15ba675c1170fc2 0x1d3c5394cef87d6 0xc9430a87f90d7e) (w 0x3a6c42a4a738c42 0x5bc089809a9a37 0x154a6b3c06f1a3b 0x1c042704d898342)))) (q (q (q (w 0x36fe0438e169b63 0x12fa676c28f19d9 0xc4453e4dd3911a 0xc745894df9851e) (w 0x1b5636a83fe9627 0x24fa704c1c90a45 0x21434d4e238836 0x2a541c1469b80ee)) (q (w 0x395627a87da9c53 0x1e925cacb9504ad 0x9bc1844e7784f2 0x87402f8bb29d0f) (w 0x8b411383069d23 0x1d963b28900845b 0x2fea480c00b0799 0xffa5fdc00b00be))) (q (q (w 0x15142d349e993d2 0x86e748821a9d27 0x12ea748c1210305 0x106c2354e998836) (w 0x133409087469d3f 0x324c484879c9d43 0x1db445487e49213 0x324e62a87ad0f22)) (q (w 0x3aae2b483e11395 0x3ab62da87370eb5 0x1f92757c26f1391 0x6ec61247e5831e) (w 0x3ace10481a49d63 0x3ad624a80db08cd 0x27fa6c6c4db1b19 0x63c4984eb789b6))))))) (q (q (q (q (q (q (w 0x20341a9883f1263 0x11aa41fc18f0d7e 0x118c2014eb98de2 0x180a231c6dd030e) (w 0x25da75dc6170a82 0xefc7204ba39746 0x223426c84d7097e 0x25dc4a0837d06ea)) (q (w 0x171a1dfc3b90e0e 0x245a720c2b5055a 0xccc6ae49178412 0xefe20d83be9d7b) (w 0x12fc0c383fb08d5 0xb5455c86029d7f 0x282650486149573 0x3b0604480350131))) (q (q (w 0x1e1a488c9110eb9 0x3140b74ec19d82 0x3b1619b83169d87 0x3b1e56580bd0019) (w 0x3b26102833516cd 0x12b20aec15d06ed 0x2a4c4d44ecb803e 0x3b3e7078bdc9d9b)) (q (w 0x25ea768c8ef0eb9 0x33224bdc5770c3e 0x221412a4ed38472 0xa40eb488584ae) (w 0x3b5e05f82989dab 0x18ea76cc26513f5 0xb2c1968edb8146 0x1afc3528353058e)))) (q (q (q (w 0x27ec30a826904ce 0x3b7e150863a9dbb 0x692770c21302c1 0x1454301496392c6) (w 0x3b961288b669dc7 0x207238cc1e30e31 0xb9449d4ee78dba 0x24461dc89109dd3)) (q (w 0x1b22384cee70e11 0x2362775c409080e 0x78400882290552 0x4241ab809f020e) (w 0xc943a84011830a 0x41e2e78758813f 0x1d32084c4fd16a5 0x111442b41e1831a))) (q (q (w 0x17bc2f881e3073a 0x4600883528553 0x6923a6c21119c9 0x31544bb4ce5856a) (w 0x227e0c6889e9ddb 0x158a3bec77d0f55 0xb843cd4ed19da2 0x4d43d24eef8f4e)) (q (w 0x18ac0314ef18f8a 0x1efa031c61b0c2e 0xf7c5144ef3899a 0x1e4443d82c89deb) (w 0x253611c894c9def 0x264277cc9990c29 0x994124499184f2 0x3bee42987608493))))) (q (q (q (q (w 0x61a77ec61f1039 0x3bfe3b0812710a6 0x11a4235843f084d 0x183c22385d89e03) (w 0x1fe43a78325013e 0xec1d380948bb3 0x371c0c14f0386e2 0x39416c82dd0642)) (q (w 0x22dc4fd8755101a 0x3c161a38c550c2a 0x36b4182831f0c71 0x367c7034f0782fe) (w 0x245478387470d3e 0xd1c62a86150c92 0x3c261158ef49e0f 0x3c2e03d80811e0d))) (q (q (w 0xd5c782832105ba 0x31543fc86b506aa 0x13403a4f05868e 0x1662026c0990136) (w 0x265c1e740998daa 0x38c236ac00b0286 0x64c61c4f0d81b2 0x1af616f86bc9873)) (q (w 0x3782787c21304ad 0x23408c4de181e6 0x164648408d8236 0x3c4e09c816c9e23) (w 0x26a78ac28505a5 0x13d47564f178332 0x3c666cd827c9d5b 0x1f243dd889b0ed9)))) (q (q (q (w 0x3c6e4648eaa9137 0x1e0e3c18b0d0f89 0x356a586c18f0f59 0x354278ec18906c6) (w 0x34c5e58c551216 0x1e1c14880f31e3a 0x3c6613e86171e32 0x692451c8a30f91)) (q (w 0x385278fc547164e 0x1ce43df4f219c26 0x2f2a39cc7cf0f76 0x11242ff4f239aa2) (w 0x2412792c44d0876 0x31546f8490584ca 0x3cc3b68b0d1e4f 0x35447504f2984fa))) (q (q (w 0x242c78e8f211e4a 0xa3c1488f2900c6 0x3ec07980d3050a 0x19ea750cf1904fa) (w 0x3a843c3880f1bf2 0x3ec64b82cf0522 0x1f2a33dcf1904fa 0x203c3e787bf077e)) (q (w 0x37d26fcc7bb18aa 0x1d1c197832d05da 0x2c34577826513f6 0x1db43df87cd0f5a) (w 0x18a46fc878718aa 0x325c00782cf01a6 0xa4433d80fb01e6 0x3e78c861904fa)))))) (q (q (q (q (q (w 0x1eec3df88a91c45 0x354419b88c30f9e 0x19ec031829106ba 0x3c07d82911216) (w 0xdec74f400f84fa 0x242e1f38c708cf7 0x3fa638c3e119dd 0x2f2a64bca91152a)) (q (w 0x4f466a4cef92f2 0x37e679387869beb 0x82c6fa8e4d12f2 0x115c6808547034a) (w 0x18a43a68291050a 0x1ce23a6c2cf001e 0x35d239cc7cf1146 0x31543d687cd1496))) (q (q (w 0x84416782529aeb 0x37d60078087001e 0x7c0674e4d8f0e 0x1be43df4e9f82ea) (w 0x271237cc0850f96 0x1c0a283d908e2 0x11c60698f2287b3 0x3a865f3847f0a45)) (q (w 0x15ba238c74d08e1 0x3c747914f19878e 0x393411f8619003e 0x259a726c74d01a6) (w 0x22446934f218336 0x4f44ad48919c32 0x37e2791c18912f2 0x37e67268df50c56)))) (q (q (q (w 0x3340868ce70c01 0x116424e86009e4b 0xa3c79280ff019e 0x3c960078007050a) (w 0x2eac3fc872f1ae9 0x149466a85430a02 0x186c1488f231e4a 0x3c02a874d0f0e)) (q (w 0x18ac6fc89791bea 0xf8c07f4f259c9a 0x150c0f58add023e 0x185c2fc8cd50a96) (w 0x1ce2793c3170566 0x356a6afc0551abe 0x14045d58d5f01ee 0x1804245802f0a42))) (q (q (w 0x25e47928b111e4e 0x15418b8df90312 0xa3c148826f00b2 0x3c00382cf01a6) (w 0x393431586170e9a 0x5ac57480609abf 0xc5c5e589791e46 0x2f465e887ac9bf3)) (q (w 0x33c6fc813d19dd 0x34c07b84a1093a 0x1ce2677c62b0c36 0x37e6280814511d2) (w 0x1ce42668ae91389 0x12a421d8df91756 0x140467780ff094e 0x34c245802f0a42))))) (q (q (q (q (w 0x10ee3c38617000e 0x339c23884591e45 0x37d43c3800f1c26 0x242238ce4d0c56) (w 0x4f466a806503d6 0x1e1a253c18912f2 0x129e31584a71cd6 0x129a574c3a91611)) (q (w 0x39346af8df501a6 0x10ec30044a7801e 0xa441378d5f094e 0x3c1678285051e) (w 0x11c47268df50e9a 0x6246a989788877 0x3dc24e80cf1796 0x147424583d90e72))) (q (q (w 0x140c3c380d30c02 0x129e0c4809087b3 0xf640d281eb1be2 0x82c10b805100be) (w 0x10ec02b830b0622 0x18ac6fa878708e2 0x9bc72686170c36 0xb3c142828f0522)) (q (w 0x4f4461400f801e 0x23a45d543d9828a 0x19c1d5443b842e 0x33cc6ed4471800e) (w 0x1d3628a8d008e73 0x6943de873905a9 0x1ce600782850522 0x1ef65e580db0f75)))) (q (q (q (w 0x692584ce8d09de 0x2c22142c285157e 0x7c3c3876d1e3a 0xc741858337050a) (w 0x48c14886171aba 0x84c2b542859126 0x48c39c8284957f 0x3af45e242858c2e)) (q (w 0x2c2665b800c8e73 0x22e419988c1042e 0x1a2245cc739034a 0x1d40f78f0300ee) (w 0x3fc5ef836b19da 0x11d42ed8337095a 0x340430185fd06ba 0x1e1c45c81a103d2))) (q (q (w 0x69c4ec83630312 0x1ce400f82d301a6 0xa1416886170ce6 0x6246f8878681ff) (w 0x3fc39c889306c6 0xb4c16886170ce6 0x33fc01040ff850a 0xa2416942858c2e)) (q (w 0x22e60c483628e73 0x224c40e48c18c2e 0x23040c189d98c8e 0x3fc3cf877f024e) (w 0x2f1630b89f300ee 0x96412b82351929 0x169477e87cc992b 0x1dc5be8647011e)))))))) (q (q (q (q (q (q (q (w 0x8e4479877f0312 0x185c54389f306c6 0x38f265bc0ff0f3e 0x1dfc0c488f300ee) (w 0x185c4f9836306ba 0x32dc44a80ff0f3e 0x196c3908caa99cf 0x2f1430b8c9499db)) (q (w 0x27a25e2ccb719ce 0x20a264ac7cb0772 0xecc3f64cb78cc6 0x339e2b5856903de) (w 0x31fa677c1ef1d0d 0xdec44987290916 0x344f287bb0e8e 0xc1c0f78257010e))) (q (q (w 0x49c4b2865b10a2 0x1db418e82b50f92 0x366c1ae8c230efe 0x185c0c481970332) (w 0x3ac40d280ff0f3e 0xd72394c0d3178a 0x2abc39482d3055a 0x2f1430b8eb1034a)) (q (w 0x185c07f88e48e53 0x279645c8dea91cb 0x36c4f98eff0efd 0x185c27787bb010a) (w 0x1ca400f876d0f0e 0x27925e2c0ff0f3e 0x4d418286af0c8e 0x1e7c5e287bf0c2e)))) (q (q (q (w 0x279607f87290f0e 0x1d325e2c31d150d 0x232c3e587771112 0x49c4b2865b10a2) (w 0x1dfc0c482310472 0x185c4f9836306ba 0x268407f879f0f0e 0x34c1688729033e)) (q (w 0x2f144f2826f05a6 0x38dc169474d91ca 0x198c6f548e581a6 0x1d344ec8e1a93cb) (w 0x1ca400f876d0f0e 0x37aa5e2c4ef0f76 0x1d345e287bf13b2 0x1ca43c3879f1182))) (q (q (w 0x6245ab474d81fe 0x1fb44e7877f1bd6 0x1f2c0fc8d19010a 0x1e1c30b879f0f7e) (w 0x1fb63a6872901fe 0xd724e7c1a119c1 0x185c4e78da110ce 0xcf474648678342)) (q (w 0x1cac4338d5d063a 0x219e3f687290e9a 0x219c1448b171341 0x1d340d087290e56) (w 0x1ca439547ed8fda 0x1ef43b6472b8e9a 0x1fb446084ef0f0e 0x226a3dec729003e))))) (q (q (q (q (w 0x224c6d08c7f0916 0x1fb446084ef0e56 0x2143de8729003e 0x35443dec7290f0e) (w 0x9942bb87b08fdb 0x219e62a859b0b2a 0x226e4398ce9195d 0x18a462185db1b41)) (q (w 0x273e1cd8c449343 0x9624ecc5db151d 0x2c5e0e48be7175a 0x2a5c22888bd0959) (w 0x37725e2c6291b42 0x2592622c1a50376 0x4840b74ce19df6 0x3406031861899e7))) (q (q (w 0x2d5a472c8e50e8d 0x354e0318b57832e 0xb526aec5171375 0x3792007c2d1001e) (w 0x3ab43da4d5f8052 0x1ed662a87b10f5e 0x169a6edc30f19f9 0x7040074de58a8e)) (q (w 0x1cd639a811c9beb 0x3152568c26515a1 0x2c5de47ed8fda 0x125e2778496977b) (w 0x35826fcc62b1579 0x6641ad4d6189de 0x2e1e0048b869c27 0x34da54ec6211539)))) (q (q (q (w 0x18ac56a4d378c4e 0x2c261938b0895ab 0xe1a621c6291885 0x63c35e438786d6) (w 0x1af67698abe831f 0x296a238c19f08e1 0x187c3254a5b894a 0x2afe02e8bfa8c97)) (q (w 0xec25fdc0bf1d29 0x189c4e643b186da 0x27360c98d668c4f 0x1efa519c1931465) (w 0x31541aa49399272 0x196435a8d67868e 0x67c6fb4e37830a 0x188e3118e349bef))) (q (q (w 0x41a22bc1a308ad 0x188404f41078c3a 0x8de0058236813f 0x18321d8c40f0761) (w 0x4fc519440f8c3e 0x187662a8e828c1b 0x2b4a30fc4a51999 0x268446846218a76)) (q (w 0x315a468cc3b12a6 0x29ec1ff49a1828a 0x29ee3758d2a9467 0x45e03787f3022d) (w 0x2e0a62bc5bb0901 0x36c3a343298652 0x1eec3cf81270316 0x354c00f877f0eda)))))) (q (q (q (q (q (w 0x13bc07f874d0e52 0x344a5c1c8931a02 0x62c14489ff0cb6 0x4ac1958e8d010a) (w 0x1dfc3b6879f0f7e 0x1e1c6a9801f1186 0x340407f874d0e52 0x9b2095cb831126)) (q (w 0x32aa0c5c66b0d26 0x1e1a195c4bf0b62 0x2e0e03b8085197a 0x31fa1d1c3a31ab9) (w 0xd0c5434c7f856a 0x30a43958618999b 0x1dfa395c12b00c6 0x6246084d538ec2))) (q (q (w 0xb540698bcb1abb 0x35443c3812b0e56 0x3bfc67a877e8e57 0x9bc3cf80d3010a) (w 0x4ac168800f05aa 0x27cc6a94e358f0e 0x1e7c0d2897710a2 0x18c137828f050e)) (q (w 0x357409542879aa2 0xa1c16980d31796 0x38d40e181cd001a 0xa1e6a887870e56) (w 0xa1e14387291a01 0x3402394c2b506b9 0xad463a40ff81fe 0xa1c0438c290376)))) (q (q (q (w 0x1cae031812b150e 0x37a412982070685 0x2a1c1b181970e56 0xa1c0958063010e) (w 0x33843bf472b81fe 0x9bc0698ce1832e 0x4ac16882d51822 0x33d46664d538f3e)) (q (w 0x354c0e981a1033e 0x1c09580ff0e56 0x1cae03188b9050e 0x33363958c231c69) (w 0x18643a6847518fd 0x1d8413782d317be 0x2145be865b10a2 0x2a1c1b181890332))) (q (q (w 0x70c523877f0f3e 0x7243c3812b050e 0x3fc031872b199a 0x3fe707862080c7) (w 0x18e03187bd1a01 0x18a411c89d90b49 0x383c0cf81a318c2 0x2d0c2368eca8257)) (q (w 0x1ff451042878b86 0x12743dd87c90eba 0x13cc27f856f100e 0xa1e0318c55050e) (w 0x11c21e5c3e10795 0xa1c30c447180aa 0x8e42d285250462 0x383c0cf81a318c2))))) (q (q (q (q (w 0x18a42a2812b0bfe 0x1f3c45187128257 0x69c0318c550f92 0x67c7078acf001e) (w 0x4ac56785011e3e 0x1494707819f0346 0x114454785a88257 0x4ac2fe82390c06)) (q (w 0x2a3c2d2412b8c52 0x16a63148239050f 0x11242e3808714b1 0x18a42d085f70b52) (w 0x95c12a81c70472 0x17fa095c12b0462 0x1694095862913b2 0x344a095c2390c52))) (q (q (w 0x25e446188651c7e 0x13fa2d4c06309de 0xc9457f87830c4e 0x21d435a87ad1186) (w 0x344c32d865910a2 0x25e43f6879f1a22 0x1f1a310c4ef00c6 0x13fc2ba8c3b1cca)) (q (w 0x9bc57f861313fe 0x21d435a830506a6 0x344c32d865910a2 0x315443283251a22) (w 0x24e2389c3470ec6 0x1cae46187ad00c6 0x21923a6cafd0ed9 0x1c4c3b1c74d0e56)))) (q (q (q (w 0x23ac78747139186 0x2d340d24783981a 0x355464047bd984e 0x137410486bd0212) (w 0x201e27e87bd034a 0x12ea432c6171c71 0x10ec60649d993c6 0x28862c689ca93c7)) (q (w 0x1692523c8eb04ad 0x9b252cc5831d56 0x80c33a868f1c3e 0xc5c0c482f7063a) (w 0xfc47480911702 0x42478880530016 0x9340f782231656 0x1b7c35f868d049e))) (q (q (w 0x39a420280850802 0x1fc40d381e706e6 0x76429f897517d6 0x161400f8787034a) (w 0x224c30b858f0f7a 0x272c2aa842b15e6 0x29aa347c36f09de 0xa5c00f806312a2)) (q (w 0x2c475843b100e 0x163420883cd033e 0xdb434788051422 0x13bc4e58af313ce) (w 0xf4535468f86de 0xa5c00f80630f7b 0x1c475843b04ae 0x10440cf823516a6))))))) (q (q (q (q (q (q (w 0xdbc27789cb0b1a 0xdb44f3868f17f6 0x37c424248059686 0x2d4c403c007071e) (w 0x8624a8c4ef1126 0x8fc4498951100e 0x18c11f801f1ab6 0x201c7588786900f)) (q (w 0x1a3c2158af30522 0x6945a1836d13ce 0xdbc4e588050b0a 0x5c43bd480589de) (w 0x2eec127477b8312 0x1e3a403c6150d1a 0x201a3b5c76b01b2 0x224c403c1ef010a))) (q (q (w 0x2d4c474831692a3 0x25463c1878712a2 0x1c1c780fd0909 0x7c4a8830b16a6) (w 0x2fec4028b810f06 0x2d0c1b684ef0d1e 0x1a3e2158af313ce 0x1f4417280d90d3d)) (q (w 0x20163c887838eda 0x1214015803104b1 0x8445b3403181ea 0x1a9419b8ef692a3) (w 0xc745da88930c2a 0x34242895101a6 0x9bc00f8031071e 0x13bc3fc874f17f6)))) (q (q (q (w 0x224c40240319126 0x2e04018880492a3 0x1734579889304de 0x279c5fd842b0b86) (w 0x263a018cb4306da 0x1e7c3d68325026a 0xa444bac8930f7e 0x9bc579803100c6)) (q (w 0x5da018c4ef13ce 0x52e0a7814b009e 0x28463c380850b51 0x1d8a3a5c74b02e1) (w 0x5c23b1c34709de 0x263c3bf831d032a 0x1e4459687831b1a 0x1e7c09a80631702))) (q (q (w 0x1eb4192898e94d7 0x1efc3cf813514d6 0x224c4f3826f050a 0x10ac2e1845915e6) (w 0x25ec3e64a6b89de 0x29a428f831d10ca 0x20b44fa800d0efe 0x1e0c40e801f0dfa)) (q (w 0x9bc3e587bf0f22 0x170c2e68af31126 0xc4277868f0856 0x279c5358291052a) (w 0x170c2fb84848063 0x6946df801e8d1f 0x3400f821116c6 0xb7c0b04a6b852a))))) (q (q (q (q (w 0x5867648c550f5a 0xdc468c89890f95 0x2141b983850806 0x1ad40b08787172e) (w 0x60432f86590db6 0x147c10588a90e9a 0x3401884ef034a 0x29ac3b680d9052a)) (q (w 0x25b20b0c2910f22 0x147e0188b9708f2 0x2aec28f821116c5 0xa54148800d02c2) (w 0x1dfc4f98b0c82c3 0x1db406c8ac11c32 0xb7c33987ac8a3f 0x147c32e8643058a))) (q (q (w 0x1efc3c8876d01b2 0x1b419d8174858b 0x71416281a49313 0x7c3c38523034e) (w 0xa440b0882d0716 0x586277861704de 0x4220e2ce170f0d 0xc4a162c8e9041a)) (q (w 0x1bec19d88ef1ade 0xee420784bf1186 0x1efc3e68a4b0f96 0x4842f2853b058a) (w 0x148c0f481a517c6 0x104c23c85cd0a36 0x13bc0b085cb0b8a 0x81c50941618062)))) (q (q (q (w 0xb1672c814f172e 0x8241188e9f0efd 0x37fc2c38ce707ce 0x10243614587997e) (w 0x22fc477859506ee 0x103c25f84d70df6 0x161c52587cb1a32 0x1efc3cf87cd026a)) (q (w 0x354416983d3058a 0x16ac517853b06e2 0x1414018828509de 0x10d423d841302c2) (w 0x69429285c50b9a 0x11e4291851b03d2 0x4d465442c58b96 0xb161628c808b0f))) (q (q (w 0x14c444859d0129 0x165665f88eb041e 0x16746f68bd502e9 0x13bc3c382850476) (w 0x1b0e2778dee8b3b 0x16740ba805b0479 0x1a63618069050a 0x1f143ec8e7d0f49)) (q (w 0x21442f8265050e 0x11c43a5423d8b56 0x8e411e84718312 0x14143618069063a) (w 0x185c0d387ed0576 0x33c65985950f5a 0x6940e6800d0062 0x72400f87870386)))))) (q (q (q (q (q (w 0x10d414b80630a46 0x58416284790a36 0xb52034c4ef050a 0x180a11ec52308fe) (w 0x11fe30b84730a2e 0x11fc28bc68f0a35 0xc42f2823d059e 0x8f603485c3058a)) (q (w 0x146e68889451a25 0x103a2cac9390f3d 0x1e8c3d287790252 0x824084440f8f3a) (w 0x1dec46185948b3b 0x23c118836102de 0x1c404683f504aa 0xa1430b8c3504b2))) (q (q (w 0x37b2038c4ef07a2 0x219c391408d89de 0x1b7c445880d0e5e 0x58c20280850802) (w 0x5bc4f981750312 0x22c01e808d00e6 0x185c038801f0f0e 0xd743de403d850a)) (q (w 0x2ba4118801f0116 0xf465f81090b3a 0x11fc28e85250a76 0xdc428b837308e6) (w 0x25b455d8a2f034a 0x2c59680b1016e 0x1a411e8b810012 0x13bc30b8161058a)))) (q (q (q (w 0x23ac0a3403d8062 0x8e4740835d16a6 0xdac67183af1396 0x7c30b819f0a9e) (w 0x6246088d5a80d3 0x1bc6a089ca80e3 0x1a44038ca280e7 0x354401e84ef0f0e)) (q (w 0x1db4786879e80d3 0x13bc046c7bf0f22 0x22120b0cd510213 0x8f60d281638412) (w 0x13bc4f1807102c1 0x38ac65380d082c3 0x351c08d811d0326 0x185c341803102c2))) (q (q (w 0x8f40f481eb18be 0x1a0c01e85f700d2 0xf9c2b440698c2e 0x1c4046411b87e6) (w 0x278c6a88617108a 0xf4403416189de 0x232162c7871aa2 0x2a4430143618312)) (q (w 0x5841628bc907e7 0x1e1a034c61700d2 0x278c5a98161900e 0x1a42f288cf0876) (w 0x354401e803109de 0x8346fa81a480d3 0x25ac5a9800d133e 0x25a162c43b0522))))) (q (q (q (q (w 0x23a447581750336 0x288410c83410236 0x33c03182851e36 0x1a465d82c5003e) (w 0x46e2778031007a 0x272c0cd836b12cd 0x8d40a781751d56 0x67c118820f0466)) (q (w 0x33c03182850236 0x1a465d82c5003e 0x46e2778031007a 0x8e40ba819b0755) (w 0x1c47488eb00a6 0x2d4c2b9856b033e 0x7c067811b1946 0x32ec018828509de))) (q (q (w 0x60a08dc06900c6 0x198a10ccd131cc6 0x32f40d242c59aa2 0xb1410c8077116a) (w 0x13bc08d89e300d2 0x10ee474814e858b 0x5d2239c9170681 0x1dec162407380e6)) (q (w 0xc414280cf00e6 0x278c2398cbb0876 0x1a4031811b09de 0x8245238b5280e7) (w 0x1cc07b8d0d034a 0x1a627780690236 0x1ce21a82950b95 0x46e23684790761)))) (q (q (q (w 0x152408d83f312d9 0x16140d2803106e2 0x13bc30b8a591396 0x2a3c6f2406980d2) (w 0x11ec0a688d28237 0x67c30b8c6512da 0x197c45f8d74829b 0x180c03885251c32)) (q (w 0x11d423d878712da 0xb5462280d301ee 0x67c03186171502 0xb160188069029a) (w 0x32041d8c26f12e9 0x5d4032800c87e7 0x1a2c32381830242 0x52c3bd4473849a))) (q (q (w 0x994239414b8312 0x52c04285a90f9a 0x7c14284ef0682 0x11ce03187870f5a) (w 0x33c23984771265 0x69c0e081bb003e 0x1a40a6819f1976 0x3614499414d8062)) (q (w 0x5360a682c488e7 0x165a162c055029d 0x38dc37c88bf0c16 0x1f3470c82650cbe) (w 0x310c3c387ad010a 0x53c02d82c504b6 0x52c3f681750242 0x27dc71b414b80c6))))))))) (q (q (q (q (q (q (q (q (w 0x51c3d6847100ee 0x9541d4878716fe 0xc7409582310a9e 0xf4142806d0296) (w 0x11cc03184ef00d2 0x69465d80cf01a6 0x180c6598525029a 0x11ec4b684750b96)) (q (w 0x3ec07b86170062 0x1c4c310412b85aa 0x28446d5814789de 0x11cc16a80f70256) (w 0x11ec2e5412b80d2 0x21c4006414b859e 0x32ec0d28a11038e 0x51c03b812b029a))) (q (q (w 0x16fc4c0414780d2 0x32e42528845075e 0xc430b85e514b6 0x7c0e3814b007a) (w 0x257460444718256 0x11c4239c5c5001a 0x32ec0a3801f038e 0x11ca0a3c12b029a)) (q (w 0x7c0e3814d1976 0x347c24244718256 0x32e425288450b7e 0x7c0e384710bca) (w 0x52c01e80310c2e 0x81c0a744718256 0x1b4479825702ea 0x217a0a7c1c71836)))) (q (q (q (w 0x62404287cd04ca 0x310c0ba874b063a 0x1e1c0e987ad1cb2 0x13bc0d2806d029e) (w 0x18c3f6803d050a 0x51c09581a7029a 0x32ec0188471019e 0x205403184ef07e6)) (q (w 0x2e52095c12b0296 0x185c30141478c2e 0xea453088848297 0x2e04236814b1376) (w 0x385c46785e50012 0x7440ea80230052 0xc401e812b033e 0x385c46785e51886))) (q (q (w 0xc40e881d50052 0x8e0cf812b007a 0x8620a6cb2d0589 0x27b41928a050d36) (w 0x25e462a88c3081e 0x8c03484ef1886 0x4ac46785e50b9a 0x8c41ae414f8062)) (q (w 0x74630b801f04aa 0x53c0e8869b0ec5 0x8c03484ef1186 0x172a0e9cc53029f) (w 0x8c421a81750162 0x1b404482551836 0x964277814d050a 0x329a0bac14f0046))))) (q (q (q (q (w 0x24a067c0cf0162 0x32cc2a783a906c2 0x5345c0846d0c06 0xf430b8e59165a) (w 0x74c62a819f09de 0x17946218175003e 0x1b40958031119e 0xd843a5414d829e)) (q (w 0x5d400f80cf029a 0x13bc0a781d318aa 0x5360958031050a 0xa1409189890335) (w 0x48e01880cf029a 0xc5a0a7c6171435 0x5860cf8e8902c2 0x31540b0831d1925))) (q (q (w 0x48c729874d029e 0x53409584ef007a 0x3372067c031019e 0x1e443b680d90d36) (w 0x33c09080230256 0x315463c8d508247 0x27a2091c14d0246 0x10142c441618d36)) (q (w 0x3544449810f02c2 0x586503876c821f 0x2140e241758f22 0x43c33081c580ee) (w 0x33c09081230312 0x8c27780690062 0x8144424023829a 0x534011801f019f)))) (q (q (q (w 0x8e095803d033e 0x1efc3e58a4b1221 0x224440403d9aa2 0x43e11f825904aa) (w 0x1c12091c073003e 0x37dc449414d853e 0x43c3c341d39aa2 0xae43a6410f9796)) (q (w 0x74c0878189161a 0x6943c8876d01b2 0x8c09586170246 0x1fec00f410f80e6) (w 0x6241b18b0d0eda 0x2db443c41238c2e 0x16ac3d68edd10f6 0x21f43c881a70c2e))) (q (q (w 0x27d40f7877f0246 0x234c44687cd007a 0x1f2c0e981e912ee 0x13bc30b87bf034a) (w 0x1a4039810f05ee 0x1eb2087c0230256 0x25ec18e8325150e 0x48e3e5879f0f9a)) (q (w 0x17940918c650349 0x8c08788cf0b9a 0x8e01880690256 0x185c1b88a8f1c49) (w 0x7c07b8d0c8063 0x6240b9897880d3 0x1f443f38b20821f 0x1e22091c8950f9a)))))) (q (q (q (q (q (w 0xb843ef412b9dde 0x22d2103c7970f66 0x279465b878700ee 0x1efc3cf876d161a) (w 0x32543df42b980c6 0xfce5ee81a486c3 0xa44137801f1009 0x103e0d28bdd1126)) (q (w 0x38041f088a70a9d 0x17fc2fe8a910942 0xf9c1e644718c2e 0x13e11d804f0ade) (w 0x103c0d284fd08e1 0x147a11dc0230b7a 0x1e443e587cd02ba 0x13bc30b815d8f7e))) (q (q (w 0x14ec24e896087cf 0x8ec27f83e7136a 0x103c1f9801f0f0e 0x16f414881a509e6) (w 0x254211dc6170046 0x7c3c3815d1876 0x834102823509fe 0x69427984ef0476)) (q (w 0x185c011829104de 0x13bc4bc8c9282bb 0xa46df800c846b 0x8d400f88f304aa) (w 0xc2c18e8291052a 0x6940ae83350676 0x12142528f208053 0xdbc2e3838f0bca)))) (q (q (q (w 0xf34657843506d6 0x392c02e800d1922 0x13c19a833b118e 0x13bc10684fd0626) (w 0x8c0d2802917c6 0x57622885e4809f 0x10d428c85c7090a 0xcec0a48caf04aa)) (q (w 0x13bc1028ce90626 0x5820a4cbe30046 0x4844498149003e 0x1f320a4c79117c6) (w 0x1c84202837712a6 0x147c042865b06c2 0x1efc30b801f0f0e 0x230c42641618f96))) (q (q (w 0xc4c3e6831d0676 0x5240b082051d9e 0x13fc5f1812109e6 0x1e4427787bf0046) (w 0x81400f41498f96 0x2c3419d876d0626 0x5240c4814f12f2 0x5260278029034a)) (q (w 0x25e444d86f90f0d 0x18c75388551186 0x13bc5f181210292 0x13c27f81a50052) (w 0x3b8c0e840298046 0x862027c617094a 0x13f411e41498cc6 0x22344498976829f))))) (q (q (q (q (w 0x230c49c89bf009e 0x1e7c3e58d1913e6 0x185c0a784ff0f7e 0x13bc0318023034a) (w 0x7e4676404f8052 0x1efc3cf87cb0d96 0x1e7c629872a82c3 0x18c04641d1868e)) (q (w 0x1b2c5b8865c846b 0x14943e4879f1776 0x8d46a885850b42 0x13f427780630c2e) (w 0x13c00f878703a2 0x8c0d284f309de 0x13e30b88b90052 0x2a8454e82d915c5))) (q (q (w 0x1c9426b86bf0d92 0x15742048407109a 0x10142d28a4b0f9a 0x74619287cb0772) (w 0x95c0f788f1060d 0x4d40e8836100ee 0x1f2c3d683b9064a 0x7463df87910f3e)) (q (w 0x2bc0b98b770019 0x74211dc19300da 0x3a6c11d41d189e6 0x8ec0a4423d92f2) (w 0x74461a81cb18aa 0x185c2778285047a 0x8ee03b801f09fe 0x1f1c1b0c2e11539)))) (q (q (q (w 0x3a0411d8256879b 0xa1430b823d03a2 0xa4027801f09fe 0x7462778023034a) (w 0x1f343df83770f95 0x14542d08eed0e42 0x744118823904aa 0x13cc277861709fe)) (q (w 0x7c0278023034a 0x53e011801f029e 0x1f920c7c18f0ed9 0xa408441d1864a) (w 0x13c0a78d5b18aa 0x53e5c181828213 0x19fc34c82811a7d 0x35c318863d1672))) (q (q (w 0x15541108b83030a 0xc9459e812d0262 0x1e743d5814f14de 0x207432387f90d6a) (w 0x53e62a86150c92 0x1e7c62a8b83196d 0xaec2d5876d029e 0x53e27f84ef1ab6)) (q (w 0x1e1c5c981c915cd 0x356c0a784fd02c2 0x326a0a7c4f309de 0x21cc12c829318be) (w 0x8ee07b801f0392 0x4240a782931971 0x8c0d28029009e 0xbcc5278254847b))))))) (q (q (q (q (q (q (w 0x8ec27f82090526 0x694027814f003e 0xf9e01480230212 0x8f4207c2f30019) (w 0x13fc00f83e717f2 0x13c084814f0476 0xa601181a50052 0x22d44958c9d05ad)) (q (w 0x1262027c0290376 0x33240a4410981e2 0x52662a834512f2 0x53e109885515f5) (w 0x33746ad80d31001 0x1efc3cf8135196e 0x13bc0a4814f18aa 0xbcc60c800d033e))) (q (q (w 0x356c04641498052 0x79c2778c550212 0xec42e3414f8052 0x8ee277836f0bca) (w 0x254242839f0821 0x211411d80750fe6 0x53c5ff819b01e2 0x318c787825903ce)) (q (w 0x67c30b814900ee 0x30640068435009e 0x2baa03ac02905e6 0x127442740958fe6) (w 0x356c594808c8293 0x2fec24280f1016a 0x3421a8c5509de 0xc460c836d071e)))) (q (q (q (w 0x8c27e8075081a 0x53e01482f3009e 0x356c2e382950119 0xc40a7849f08a2) (w 0x31542778075081a 0x30640068435009e 0x92018c02905e6 0x1e443b68bbb01b2)) (q (w 0x1d9427e8d5b0f0e 0x960188023003e 0x67c0f48a810681 0x21540e08ea4809f) (w 0xd141a08565123a 0x8c30b804f0b42 0xae2027c029033e 0x185c2d0856519b2))) (q (q (w 0x2a0415c407598aa 0x94027807503d2 0x8c62a802909de 0x46a012c031003e) (w 0x9430b80290292 0x13e4fb87ac804b 0x1eb4027818f0f21 0x1e1c042804f98aa)) (q (w 0x1d60128031003e 0x185c2ff8c29187d 0xb4c4dc82d0811b 0x8c30b808d0b7a) (w 0xae2046c029033e 0x1742b7411b98aa 0x163408d8973042e 0x24ac2e385e506de))))) (q (q (q (q (w 0x7c0cf84ef08f6 0x1d404680290062 0xb4c01184fd004a 0xa4415c402580ea) (w 0xc400f8075004a 0x9662a802909de 0x3114018c1610f0d 0x67c27984ef1236)) (q (w 0x8c01284ff0386 0x1d601480691ab6 0x24ac62f8a810061 0x1a40e18d5b00ea) (w 0x13fc01484f309de 0x3b42018c023004a 0x2d8c0f787cb1a32 0x13fc62a84f309de))) (q (q (w 0x1d60118029004a 0x1d400f804f0f0d 0x1d43c380850062 0x9401184ff10ca) (w 0x38e427f40238052 0xcdc45c8234804b 0x74c01184ef0c2e 0x22a40ba40318052)) (q (w 0x18c27780310e9a 0xd7401481d30046 0x8c59280230c2e 0x189437588b68047) (w 0x1dfc5ab87ad1ab6 0xb9406c8ac10596 0x190c40e86470eda 0xce43cf40298eb6)))) (q (q (q (w 0x61c090813502e2 0x32c3df8193191a 0xc44bc81848063 0x355a018c2cb191a) (w 0x1d4a027c7ad12f2 0xd4c0c1879f063a 0xd408b4075953a 0xa1419c8a6902ee)) (q (w 0x64c01180cb003e 0x171c2e682a8811b 0x3a6c60d84d9086a 0x9bc442825713fe) (w 0xc1c18281ef0446 0x1e7c3598325026a 0x1d0c14e81a1011a 0x1eb44bb86150c92))) (q (q (w 0xa400f803101a6 0x191c3ad86430c2e 0xa140118791103a 0x1efc3fc86b5009e) (w 0x224c3e8887b09de 0x1e7c72088028063 0x12ec6c687cb0826 0x230c3bf88a91882)) (q (w 0xa400f803112ae 0x185c3c8881d0dfa 0x1efc44987d10046 0x71c1f8402989de) (w 0x2141938ea90f0e 0x2a7403a831d0f3e 0x1ad43238353009e 0x1eb414487f9103a)))))) (q (q (q (q (q (w 0x8c5e180631ab6 0x2f0c3d6876d05e2 0x8c449802900c6 0x11b42ff40298fa2) (w 0x8c2ee86170b8e 0x7443d640318052 0x624670404f98aa 0x1db406c804f06be)) (q (w 0x1e7c3c888d5026a 0x9bc1468289055a 0x1efc01485dd0062 0x8e01184ef0c2e) (w 0x5ca014c0f10181 0x2ee4269403180de 0x3a042b9404f899e 0x9bc43940758ad2))) (q (q (w 0x16ac27985010b72 0x24dc40c800c811b 0x45e54a8a9a8183 0x46e22787e10b3d) (w 0x100a0a4c3c914a5 0x26b4341414f80ee 0x34d426641618bba 0x10c436083c90906)) (q (w 0x18e20c7c023092e 0x77c3098b370456 0x2a120e0c35506a6 0xc0c02381d18446) (w 0xf7c37f41d3860a 0x8ae0628f1283d3 0x8d604480351599 0x46e29d811b152d)))) (q (q (q (w 0x8ee1bd80e90c89 0x269211ec3b907fd 0x398a142c37b09ea 0xec02642a99a22) (w 0x13632384628077 0xae603b80850ead 0x2562183c1f9161d 0xfd21a0c07b0102)) (q (w 0x39743c7435580b2 0x1dc631878686bf 0x207432388b71c32 0xf9e1be8f008763) (w 0x3bb46a5804d1ba5 0x821f8c0850772 0x8c5fb44519206 0x374431c44638012))) (q (q (w 0x11b616c82dd1672 0x1572071c0e31a79 0x14321eec3d507ba 0x254a0f2c1e503ba) (w 0x2cb2238cc3b07d6 0x127c241447389fa 0x297a23ac0230856 0x8c1c28c4916ea)) (q (w 0x2d0c698447789fa 0x11e6215802313ce 0x1e8223dca4514b1 0x1e5223fc7a309ea) (w 0x7e4408448597fa 0x126638e8538892f 0x80a24ec92512d9 0x10c451144a18cfe))))) (q (q (q (q (w 0x20bc59444bb89de 0x46e314811a8a2f 0x137a28ec5271515 0xccc5a744df8666) (w 0x263c6e58b0e8a3f 0x2d2c62483708a73 0x1f2c451894e8a93 0x36ec3e645658f9a)) (q (w 0x1bc423345738f3e 0x10e405c88148b2b 0x317a2cec2911266 0x87c569800716b6) (w 0x31f463288850462 0xfa41f785a2843f 0x71c10282548b3f 0x16fe03189788b53))) (q (q (w 0x369a2e1cb770f0d 0x2dec5a445dd89ea 0x30843c3460b9652 0x191613287568c43) (w 0x198630b8bbd15ed 0x2cb430b84370939 0x198e70e86c0893b 0x360a345c02d1761)) (q (w 0x154a347cbad0396 0x15aa0f5c3af03d6 0x35946be43af931a 0x154e0fc882b1022) (w 0x19bc6b2886d09f1 0x97c1318639033a 0x154e0fc8a0b0aa6 0x1a6e30c85f51cfd)))) (q (q (q (w 0xdc41cf8c571455 0x27bc4da80230b4e 0x14ec31484711522 0xa5c57c88208d87) (w 0x174427b8aa88dbf 0xee431e89430e16 0x23c12b46f98776 0x169c469820518f2)) (q (w 0x15d43a846fb8c5a 0x318c449808f0b4a 0x31f418e8b650a8e 0x1bec1eb887d1186) (w 0x176237dc62d0962 0x2b8c2d685d98e7e 0x15dc5e0855f17b2 0x18543248d2511de))) (q (q (w 0x1762389c32512f6 0x5e416445d995c6 0xb641388a9d131e 0xc9430a86a50d7e) (w 0x1d8409a84e08e47 0x1764380827911ea 0xc9430a864915c6 0x1386391809f07b6)) (q (w 0x1c4c2d685570b2d 0x22fc5e0855f17b2 0x18543248d2511de 0xf6c192897b088e) (w 0x28022abc577013e 0xb741ed85570736 0x22fc35989e10b2e 0x111c30a86bf1a4a)))))))) (q (q (q (q (q (q (w 0x15dc04f832512f6 0x1b742ad83fc8aaf 0x100400984688b5b 0x12cc05484230c7a) (w 0xe742d685b9129e 0x1bc436e86c9072e 0x237469288ef103a 0x111c2c7889512ee)) (q (w 0x15dc04f832512f6 0x7f637487a703fa 0xd9452684f50a6d 0x3494477859303fa) (w 0x15dc2ec8ae3013e 0x6743d3858f112a 0x1cca0fec26904ce 0x9e447a81fd09c2))) (q (q (w 0x19242ab87130bb2 0x111c2c788950c2a 0x15dc04f832512f6 0x225439187a70fb6) (w 0x28e20fec7a70b1e 0x25021b2c8fb011e 0x371a270c4d7082a 0xebc66445ad967a)) (q (w 0x5044e847018426 0x1d1c05284be8e27 0x1c8e40e86fd025e 0x2ca2395c1931a39) (w 0x185c6db473f96fe 0x1d4e4298b7c8ea3 0x67c41e47638ec2 0x10740708ebe8ef3)))) (q (q (q (w 0x18a429d8da48ef7 0x116622c8b148f7b 0x1a7a333c62d0ccd 0x31543a38a0905f6) (w 0x1ba478047e5868e 0x1fee03187ac8fdb 0xc5a401c135030d 0xecc0f784cf1626)) (q (w 0x20162bb894f0abe 0x54e0aa815315c1 0x2fd20aac5cf12f5 0xc9458e48079dce) (w 0xdde27a83769043 0x20f627e8a4516bd 0x33dc1c984b51745 0x1f3a25ac5cf04f2))) (q (q (w 0x213c1b8484d97d2 0x15d404f484f9522 0x217e0fc8dc890a7 0x9e413882770aa5) (w 0x1d7442f868d11de 0x2e243e745538c2a 0x63e2a4818e90cb 0x19740f7864312a9)) (q (w 0x219e0d881850d12 0x21c613d827311b5 0x21e64498c1118a9 0x1f2471d89631b41) (w 0x32d444981ef0362 0x2b2a43ecc551aa2 0x34540d285030b76 0x224c0318e3b1b42))))) (q (q (q (q (w 0xd722ddcc55196a 0x222e62a861b0666 0x19ac349826d1155 0xa7c44581a503b2) (w 0x32d443e82cb059a 0x1f2c0f98c55068e 0x35445cc858f0312 0x3862136c64310f2)) (q (w 0x21e40c4826d0cba 0x1976031879084db 0x1c3c3e7466b98aa 0x694209837316c2) (w 0x121c2e684ff0f92 0x16ec29285470906 0x21142528877196a 0x186c449876d003e))) (q (q (w 0x1eec06c80d318aa 0x3544335826d01d2 0x9b65cc823f0f96 0x2f122ddcb6518a9) (w 0x140c23886c3022e 0x3154031853b1a2a 0x2146ae8688822f 0x45c3e481b118aa)) (q (w 0x36411f826d1126 0x34ba08bc66b0eda 0x1e7c3bf8127128a 0x19ac62a8333067a) (w 0x2f1c08b426d863a 0x172c3e7411798aa 0x1a4e48a83028b97 0x104c27985b10b95)))) (q (q (q (w 0x45e08b8d508b63 0x1ff45e68bbf08a5 0x114e62a86ef0db6 0x11a2361c4130b29) (w 0xdc2229c37b08a6 0x1dda377cad51532 0x1c3e1ae8cb50a02 0x28d461d83710bb6)) (q (w 0x398437781a50b0a 0x45c11f861b1522 0x1614387477798aa 0x1bbc1b881a50bb6) (w 0x186c2a2853b0a8e 0x1bbe62a8117047e 0x2f32387c61b1439 0x214572865f0db6))) (q (q (w 0x1eec3358189080a 0x6946088d490f92 0xd7243ecc55056a 0x28e2445cc550c36) (w 0x1bbc387888b10fa 0x1bbe3bb8c55022e 0x1bbc2fb870f15a5 0x1ca40d246ef822e)) (q (w 0xd72394cc550c36 0x186c2c483e1118e 0x1bda2c4c36f18aa 0x160c2c487290a8e) (w 0x162662a81170dde 0x17f2229c08508a5 0x19aa377c61b0b12 0x16246d087c908a6)))))) (q (q (q (q (q (w 0x21443344538916 0x315465088c10b76 0x1bde3358117047e 0x31ea394c0851005) (w 0x1f242d585010dee 0x315437785471b42 0x1bde08b85830b12 0x1bdc3e7802318f5)) (q (w 0x315422987bb1522 0xdbc5e384ac88a7 0x1bbe62a86ef0a8a 0x186c37788771ab1) (w 0x1bbe22985890cd6 0x1bbc5488a950ed1 0x186c2ff866b08a6 0x8c44fc44538b12))) (q (q (w 0x3154229811706ba 0x1b744ea45898c36 0x143442787150f76 0xf842c484f30a02) (w 0xd74118856f0766 0x10143878525146a 0x1f240d8861b0b4a 0x45c22985851876)) (q (w 0x224c6a88c550cd6 0x95c0318364822f 0xd9662a81170f0e 0x224c1b280ff06b9) (w 0x186c1b18c550c36 0x31f207fcd5118aa 0x354462a83658462 0xd9407f445381fe)))) (q (q (q (w 0x3984672436598aa 0x3544449835d0bfe 0x1a722c4c61b18aa 0x1abc3238ae5191a) (w 0x3fc0f782790606 0x3a40c481170f0e 0x16ea2d2c8790cd6 0x114c2c445bb93a6)) (q (w 0x1e1c2dd80fe88a7 0x69208bc893022e 0x2b4c1ae85471c82 0x22f4256844906ca) (w 0x224c2298c550c36 0x49c4a289648893 0x1dfc18e81170f3e 0x19ac0ca80e906ba))) (q (q (w 0x354443c84490312 0x1eec07f81ef0c36 0x31ec6a8444998aa 0x112662a84490046) (w 0x2acc3b6826d0349 0x7bc2248453094a 0x31541b2835d01fe 0x1eea07fc8930c36)) (q (w 0x45c3cf80ff0b4a 0x315430d835d063a 0x3fe6a884490f9e 0x3fc3ed8c3d0f8d) (w 0x23fc353894e822f 0x25043028aa884db 0xee43ae88ef0aba 0x2bec3e7436581fe))))) (q (q (q (q (w 0x114e23187ce8893 0x17144f3891916a9 0x1eca231c295165a 0x17ca256c7b102aa) (w 0x14c4204859b069e 0x162607f87f90e5e 0xba41778a190bd1 0x2b8c2d2c0ff06a2)) (q (w 0xc1f345bb8d92 0xf9e63186028007 0x61a2f4c0ff12d1 0x95403b81a7108e) (w 0x375a30dc1ef04ae 0x3fc398466b81fe 0x106c2e78aa88d3b 0xc9418246a781fe))) (q (q (w 0x15f43ac46af826a 0x12fa377c0ff09b2 0x1dea37bc1330776 0x285c1ff470f825e) (w 0x28ec2ef8e7e8e2b 0x9e416c81d28bbf 0x21c4b8473183be 0x9e41238ef88eb3)) (q (w 0x1f3a123c0ff1322 0x13f40b047699112 0x1dde3158c0282c3 0x1f3a218c4310f9d) (w 0xa343e742898512 0x17162e287ce851b 0x1f3a2e3c5c70f9d 0x13f43e745c98b92)))) (q (w 0x1dee41787ce89fb 0x1f3a281c5ab0a05 0x17043e745bd8b7a 0xd5e07f83568b83) (w 0x1a8c0ff06a1 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,103375628089504463476408327),(2,220453289410566),(7,136901748514982),(8,435608955239042172246866945141269950808074),(15,14966702233),(16,133605495619799),(17,16309280983),(18,1153054011463327913),(20,64987511238522682488291475),(23,14564253847),(24,8117490733720645378202),(25,46528334626506628647488815721754034182),(29,64080743203938902759178396),(30,131957100593194),(38,15827698274045075341326),(39,73148203427459771806204050),(49,1581239),(52,1004420926685913241),(56,16711352353),(57,1094498968694907027),(58,1058470170803470504),(70,111834013960417611940257874),(74,64987289796530653948436616),(76,38689795678261537136836622),(79,59379802447931),(86,65289816489413132611166344),(87,8117414157133615882380),(96,824258249356419210),(100,64383048328715367900954771),(103,8486344547104015622312),(106,616567288136495230045027491990),(113,11437373171306787553299),(118,118477903405421912725274630),(127,129),(130,1089975026156232870),(131,66528171884636),(132,968360241816297608),(135,8117432186925086769185),(139,9150639022727563444238),(141,1121528813870358728),(145,113648177709826069652488308),(149,9150449853955188408377),(155,27202970889757340920266758),(163,8892375601248845799566),(164,8966176086146227085451),(165,136904768741592),(166,34456525938062699905761286),(167,183628039012422),(169,14020070494798304485403),(170,544998784414605372),(172,2990435),(174,136355885293748),(175,995408228329308296),(176,9445854495652940931253),(177,8671005642625088069800),(186,819738703655338010),(197,4132358931477682290728),(199,73450914551755840752902348),(206,222104838832168),(213,31131758528153741401669642),(224,960756330244811201601631387680),(226,12550774799),(231,614090803558139169737283010694),(232,32038452901873012317683722),(233,6368939076971017257972522568499240),(240,11806492703664504242205),(242,1612345298024603689),(244,4021809092317688692764),(245,136355549880457),(254,74962034730069013874352183),(255,17531121683048928624328710),(259,9150666030035837517881),(268,10552519497145680920590),(269,599233709365912283562754015403),(271,616566985978863318833261101231),(277,56826413324833400894414988),(278,1414190210337841178),(279,157233317101590),(282,6457139636505345728647),(283,1094495120404111499),(285,3837386685925720252463),(286,1504261105521393678),(291,34758794277445106273533967),(292,11142342363015744405542),(309,4132304886632685076520),(310,7708211984172514326447359984943164),(318,842273747645841542),(322,108203325485551235583762519),(323,140753663525076),(324,100617462112370),(326,102816485367922),(333,1103514962096447634),(340,119859250954267),(345,121508719665298),(348,1392655),(354,981886983751221391),(373,166029410254886),(377,15772016779),(378,36270136028414079079350296),(387,4722848401019082498074),(403,1094478076094898315),(404,14020102020550418194477),(405,7343088965789655503639749220188186),(416,3357699280217553043471),(424,1441187618913452080),(426,71334740861516985543000203),(427,1441187618644951072),(431,981886985562406939),(432,11806461178467112640544),(434,517972787597107282),(436,222656742391880),(443,13355960685452451438683),(449,1121528813333446825),(451,999917328266371207),(457,4722884429816101527578),(464,8191349782456284315798),(465,131957033328807),(469,6198826668279202939014),(471,1080993118353334442),(472,1049431630500069398),(479,576523981403414615),(485,128657491894475),(486,792356586586645258786186911776),(487,8634076146023963771018),(491,16174817440),(492,102814740209757),(494,1630361895557537869),(497,69521425977625283500105928),(499,9445854480805506916494),(504,7084031659498214383642),(505,846779546363879592),(518,132506923557069),(519,129204361511046),(536,120410953375858),(540,8966135553199758000274),(541,8670987648018525937810),(548,842266599142613106),(550,134706416476340),(552,1094496219915960474),(553,1035946121862733938),(555,1121529364297343149),(556,606662256222175263997708968090),(561,1117026313418793107),(562,1540287703315832914),(566,960732746783178471124440047654),(568,136905372786893),(569,1094503917570711699),(570,1094492921246458006),(571,8966176092743297212554),(572,8966135551550423122054),(573,1153054011530428621),(575,8634112156672665083962),(578,8634112154473641828406),(587,91277847448039477437923375),(588,15053083657681976754216),(590,9482743480200128585875),(592,14905446625006609326090),(595,78074721927201),(597,136354006221005),(598,72544183117861903179186236),(599,8855473083357954695207),(602,38690090857697960255774775),(605,1094495120403849351),(612,8634076146574324023435),(622,74962256293718160435437736),(623,1094480824873951386),(624,576519582283128917),(628,842273747377684630),(629,8966117539351138853014),(638,129208120270962),(641,15705333875),(651,73450914353572713774268550),(653,65892212823396703455674382),(654,886401642377635721902182293551),(655,1094480824873951402),(663,13208413748962376736809),(667,36271648864101102147436584),(668,38687840102699596475850778),(676,1094503917571219660),(681,4722875448455370039343),(683,2596445569032944605642687047434288),(690,13356523701934580719690),(696,71032730830600308289519770),(697,1080966169512763424),(707,1558304301049856059),(708,4464621020979015458849),(714,1932092624492707862),(718,8966135553199758074039),(719,132506722214093),(722,63145794518835847095676069033602940976),(724,842273747377692807),(726,53171716140775940716398939242125008902),(728,97863179329587),(733,517290348698303259407778375541522428297268),(734,134705409581170),(735,12282200097),(736,124808731189362),(737,10403012654),(738,134155586650226),(739,134154512908402),(740,1099002567986659442),(741,124258908258418),(748,2596445569335397615133311635980337),(750,517976086736068650),(751,9150679564477508763829),(753,4464621008333423632416),(756,3154378778),(761,576527279736946744),(765,72544035498877165318299690),(773,71031476294353117611524250),(774,8892317028064202793099),(778,3539072),(781,93702303345906296977448982),(782,8486367065094702358570),(783,9187573043827760636039),(784,10134544430),(785,544997684231733304),(786,544971292731113504),(787,96722588789153246367678496),(792,213856219643910),(793,1666398390298755122),(794,216055242899462),(795,218254266155014),(796,213308745809960),(797,34456525915544702910005266),(798,222652312666118),(799,224851335921670),(800,224853617901608),(801,3449143),(802,765690009562390577),(803,3514655),(804,3547451),(805,4169446096402129764412),(807,1058470171944280203),(809,851283145454321821),(810,3514649),(811,127004733890631),(812,3383583),(814,1581110),(816,9482725465800947982483),(817,74962366951662407680409735),(819,132504104444057),(820,282281158557949450902709796903),(821,11806425149670160793647),(822,105557076099114),(823,3187043),(824,3186983),(825,140750441898157),(826,3186987),(829,12618090917005437362198),(832,504449343190302792),(833,77380440032896890051510454),(836,1734183115005916004366),(837,127008760848519),(838,3547439),(839,9150666051479267565703),(840,9150404801458388541468),(841,6368825186185023938097789209231366),(842,3186995),(845,75264598447103409892565202),(846,62129386946608),(847,576491542320398358),(849,1292580925502537766),(850,3547447),(851,544998783407841367),(852,3383611),(853,9187437903399454187670),(854,32644945066126123295170586),(855,1414180315135959090),(856,13208332681418425950255),(857,1441187618846343216),(860,3088705),(862,1058470169796796589),(863,3547457),(864,999917878962176135),(865,1932160244524965910),(866,111829881506892948957519927),(867,8670969634721743126733),(868,224306009833544),(869,1288149344155197472),(870,126455515504777),(872,3318099),(874,8634076146022420430995),(877,3481935),(878,3514703),(879,544749839051600474697813344396),(880,6936682921528952782988),(882,3187027),(883,1090000867430719627),(885,3288653839),(886,3449175),(887,63779258458189),(888,3514711),(891,190221619183627),(892,2596433186307415528659340018991110),(893,8892384591956231446619),(894,3514715),(895,3431499767861029175324),(896,1080993118353318063),(897,71031291808897980798419078),(898,34456525915544701768908806),(899,4722776358269995270214),(900,4722848424660730306640),(903,12766687287315840819219),(904,3449191),(905,986394433817034909),(906,826971452515142071625730637838),(908,33853797224871843798065196),(911,1288059733152104473),(912,3416427),(913,576510785048805395),(915,1153054011463368893),(916,1288079525166833686),(917,66498926902567639046103180),(918,17531416866987303042629638),(920,52174531574125303540517569615538561070),(921,62129588469840),(922,445706776931594768344413257864),(923,3449203),(924,133602945179798),(926,36272091640008665385730100),(927,71031291772857638706036870),(928,4464634545524142047297),(930,3449209),(931,70370891874326),(933,544751652587908354480348020884),(934,10470228001),(936,1121523865531023513),(937,1418666320362446862),(938,576496490458251296),(939,11409670190),(940,7453272829182474403979),(941,3440768),(942,3473536),(943,4722884453457749278807),(944,172627285393437),(945,265739867953274894),(946,1116998272919207993),(948,1062978720179241074),(949,981884784526180375),(955,1121502422638174368),(956,1053970418393014441),(957,842271545871089778),(958,981890282352754721),(961,1116976279061979186),(966,117659959230487),(980,1035945574924869696),(986,73148646198845036336513074),(988,981902378725490711),(990,1121528814071767211),(1006,916150591401302634678472015922),(1008,14832836817),(1009,2629919),(1010,2398342472750273396758),(1011,136354877808745),(1012,4280058992004488953888),(1013,1288079525166710806),(1014,1010262439420710375717817466898),(1015,12482994203),(1016,1094503917638443206),(1017,119311441690777),(1018,13872496542763753201752),(1019,1035947773545725979),(1020,3383424),(1021,1499200),(1022,3481959),(1023,4722884455657577693222),(1024,761194658957279379),(1026,7708211985079540881192986732224610),(1027,576519582283071558),(1028,8191340775256492564627),(1029,133602944950419),(1030,3547423),(1031,1058448728514674830),(1032,11142297321521979711530),(1033,1085496715363328157),(1034,133603213631638),(1035,100617059221639),(1036,100617059246215),(1037,11806425149669892284448),(1038,3506304),(1039,2482463),(1040,940911810296795741792303063099),(1041,100617260548135),(1042,108205613165563492789141574),(1043,8154397733216500940936),(1044,1288079525166710798),(1045,11142315338119512449038),(1046,1040455773166362759),(1048,282266651374322594358569009170),(1049,11437526296992653131814),(1050,36573880323514957748928556),(1051,1094498968963309715),(1052,77380403125892995611984040),(1053,999917328803635350),(1054,73451135930705171090972886),(1055,1072112597870823700802581233689),(1056,2629947),(1057,9150666051479267631279),(1058,1153058409375522969),(1059,93693927983656080322551830),(1060,8486484158686758821927),(1061,120407060603014),(1062,1058472919313989746),(1064,3416379),(1065,130298302439483),(1066,102814874558598),(1067,3099395317540793450536),(1068,127005875364010),(1069,1094495120471548102),(1070,3481903),(1071,4722848400469058273327),(1072,1445703312900284454),(1073,6369280803736230665563365718851643),(1074,1017933926738837618),(1076,2547999),(1077,16711925953),(1078,4722830383870988599310),(1079,4722830383871055749134),(1080,284758549830683712087677796358),(1081,1040432131183337622),(1082,3416445),(1085,136352328237113),(1087,842269349062525062),(1088,842267148361449518),(1089,129205167055014),(1090,1035927981598785704),(1091,98416693690502),(1094,3416411),(1095,1094503917571162290),(1096,333304858486767638),(1099,1504317184104259671),(1100,1085494517078286505),(1102,1040432130981970062),(1103,4362469405),(1104,13208413754460270542886),(1105,128658296430691),(1106,116560246309013),(1108,14631010331),(1110,8191327264458348617875),(1111,999917329071677587),(1112,6369444173129812637842476311650351),(1113,9445849990953869033640),(1114,100617059377294),(1115,70370891841550),(1117,102816619372691),(1119,3481969),(1120,14966857761),(1121,14631010397),(1122,72846304000435343800713352),(1124,131957301846188),(1125,11585037195888474431514),(1126,94018982731912),(1127,9003105606937009897652),(1128,1121529914053181671),(1131,3099395317538511470598),(1132,1918659564040838266886),(1133,32340684347767820887670790),(1134,3416435),(1135,11142315338119445266446),(1136,1612380482732572742),(1137,1116976274834137143),(1138,6752084824719307833370),(1139,15975362285431414972430),(1140,129207784136843),(1141,129207784038539),(1142,8191345281055680061587),(1143,3481963),(1145,103915594293390),(1146,11585073225236054728730),(1147,13355951674953587712047),(1148,4722848401019082522671),(1149,1049465169229766826),(1150,110514274640038),(1151,1711429987989159996),(1152,119860459298963),(1153,1094495120404332698),(1154,13577312603837364183087),(1155,864776894657568827),(1156,10552519497145680920598),(1157,111611974221965),(1158,113643749955257344492765209),(1159,8634112159971199967296),(1160,576520133112717354),(1161,1914056233065988110),(1162,17833685210871661313736710),(1163,1058470169931014317),(1164,136355885252797),(1166,1094477526070542490),(1167,869297544030929050),(1168,106114147680413),(1169,133605831188693),(1170,8966135555399117086874),(1171,999917328870744214),(1172,8929224050653896237191),(1174,999919527894032538),(1175,851278746333962378),(1176,1288077326546059289),(1177,1094498968359362743),(1178,124807925784691),(1179,100617461899411),(1181,576527280542253112),(1182,66528171720760),(1183,576511335945879578),(1185,3357685765020355543046),(1187,8633918497494601515146),(1188,8634076146574324023500),(1189,1441187618644819997),(1190,130307833176253),(1191,1630365194696540234),(1192,136351656902706),(1193,136905372786896),(1196,27506272503542194532073478),(1197,8117288054694580748427),(1199,136355549790400),(1202,1288061931168702486),(1205,1099011914909311159),(1206,1117026313418997970),(1207,1085497818096238760),(1209,8966176068551893532811),(1211,3408000),(1212,12886179873),(1213,63779258589244),(1214,576509136654090262),(1215,576517383058546710),(1217,100616656593031),(1218,720660063086346375),(1219,576509136654090295),(1221,16712081630),(1223,576493741612089370),(1224,4722884429266077171738),(1225,8486502191785355919560),(1226,17181450393),(1227,1053958323832209555),(1228,1950088878576943126),(1229,109413689245831),(1230,13356163207),(1232,986391134678147211),(1233,1288077325875019802),(1234,13208413754460270772294),(1235,14161469587),(1236,1153058409308422313),(1237,1121523315976364201),(1238,1121529913046130869),(1239,114358605643809),(1240,8966176093294126874824),(1241,633900564675690833456789905588),(1242,1121530463808970968),(1243,11585037213481465954351),(1246,1121529911972389045),(1248,34759827421229969580310534),(1249,75264118773201901591347400),(1250,8191340772507713495179),(1251,119860459298951),(1252,1396163716999209010),(1253,1062978719844090060),(1254,66498926902594027526504601),(1255,36271648864106050285371436),(1259,1612380482799722594),(1260,3394610782210772647950),(1261,136355885326525),(1262,91276076326414622486913038),(1263,8929264580848835207334),(1267,133605831123122),(1269,224854490456104),(1272,3210111812980367835146),(1273,140750441783453),(1275,131945757810735),(1276,1085496717980573866),(1277,576496490189815840),(1278,186368428949510),(1281,8523395679382683443335),(1284,576496490458316832),(1285,13355951674954057474095),(1286,12323145694153301082126),(1287,1080993118353596618),(1289,96218677207186),(1290,27506272508045244336586758),(1293,1153027620029702304),(1295,140754200232053),(1296,8855495625552462184620),(1298,14020102020550821240924),(1299,73148203422957272563351750),(1300,33853944816841031007174696),(1301,1085494518957662409),(1302,1666398390298886194),(1304,8966203116541158547657),(1305,100953497283102588009054222),(1307,34458149440711615975153682),(1308,132506722107585),(1309,9150679564477508780242),(1310,1094504467595583690),(1311,8191327264457341984921),(1312,183624683593798),(1313,1378133375638200343),(1314,1085496717980950733),(1316,17181450397),(1317,16108044397),(1318,1630361895557636173),(1320,14020070494803673833564),(1322,8670969634721742938251),(1323,1085494516071604377),(1326,13208765039629923311714),(1327,127008761258150),(1329,8523395679932774531207),(1330,1089975025887764626),(1331,8929066404872709161106),(1332,8965964399368870273158),(1334,183623811121199),(1335,35738087718944),(1336,27506272508045244403736594),(1337,4464621023177971605563),(1338,1058452027854921882),(1339,202317723664461),(1340,73148535482366097423524041),(1341,11437373169657520201743),(1342,599233709365912283561411625098),(1343,599233709365916789913845137612),(1344,133603213631654),(1345,121510733349021),(1347,16711688380),(1348,8560329705972183711912),(1349,108203104088588605979025455),(1350,1540294300318351379),(1351,16174973137),(1352,136903762043084),(1353,1044962122311344342),(1354,136903761952921),(1355,136905372786904),(1356,136905372664009),(1357,136904768684225),(1358,1441187618846343200),(1359,8966117539901095518355),(1360,1441187618846277664),(1361,14462706747891402465286),(1362,8929070911221921120426),(1363,18438258805648117498970122),(1364,576524531696156754),(1365,842273746773524627),(1366,1062952328142102685),(1367,14966857888),(1368,842273747780214938),(1370,972870438983245974),(1371,140753662451793),(1372,77380439978837749188190374),(1374,1153058410113728693),(1375,8929138465216331677835),(1377,1067475172176052429),(1378,8191340771957957787802),(1379,15503646766),(1380,8782600290678451883182326737420302),(1381,1121529911972421813),(1383,8966153550553756844200),(1384,72544183090809514660061227),(1385,136905372795052),(1387,7674566196924746129544),(1388,8966135536155247419546),(1389,134702725243034),(1390,8191340768109532520602),(1391,1666395090622799925),(1392,1711434386572542012),(1393,1842034374364004401),(1394,1288077325875019790),(1398,8966176086144348250251),(1399,508942496047685664),(1400,1121529913046376658),(1402,8966117539350199099539),(1404,851282596369686674),(1408,13355924648406880313355),(1409,1089990971155439762),(1410,12618090910408166268950),(1411,36574249190831991095230496),(1412,8965964399369407094918),(1413,124802153930794),(1415,576493741612023834),(1416,134706416558269),(1419,1040455773099319471),(1420,1612413468148555814),(1421,9445849990953801924781),(1423,74962367014719950362837190),(1425,116009685147786),(1426,14966857881),(1427,1085496717980688557),(1428,1058448728716075162),(1429,1094503917571096746),(1430,133605830647955),(1431,986394433816969373),(1432,224854087524358),(1433,100617260572810),(1434,1441218405574549536),(1436,1747432393037717551),(1437,222657211752454),(1438,96718788228419618550841369),(1439,1819489987075645487),(1440,102816485294234),(1442,11745411207),(1443,1058466320700645515),(1444,1058449279075868826),(1446,1085494518957334697),(1448,8670987648019666911370),(1449,1058470171877130378),(1450,1094478076094660755),(1452,106115557032093),(1454,128107668996300),(1455,8966176092743431536844),(1456,1121529913046163637),(1457,127005338452137),(1458,106115557187752),(1459,103366643802282),(1460,1288079523354746894),(1461,136903762042904),(1462,977399328853729337),(1463,140750441898152),(1465,136904768684149),(1468,8523382168583801094294),(1470,1288061931168702478),(1471,98416425255046),(1472,8966135548799832473746),(1474,8486502191235264069766),(1475,1035948325248360595),(1477,1094498968963571893),(1478,130870942632526845019684878),(1479,73450582456316567458594962),(1480,8929066404873044705419),(1481,127005875363990),(1483,8523413684433464967302),(1485,73147133372170714242826386),(1486,1612398074918617126),(1487,1040449725651321031),(1488,129204025663563),(1489,576524531696025650),(1490,576487143736950822),(1491,11437499272096421175334),(1492,8080516178031825715357),(1493,8855495625550381531290),(1494,127008760782983),(1495,8523395679932774949014),(1497,73148203427459771806474379),(1499,13355960682153648021546),(1501,126456051392551),(1504,1414162722278776874),(1506,1121528813870301336),(1507,16174817433),(1508,129207784546474),(1509,70371898556438),(1510,1504258906229702670),(1511,1058470171474722986),(1512,12886179901),(1513,1540279456911474743),(1515,1657386792527921232),(1516,35738087735338),(1517,164378196393990),(1518,103366643802285),(1520,824256600088977543),(1521,102816283992218),(1522,8191340768108727459987),(1523,1040455773099180166),(1525,1094503917638443174),(1526,14020507366507517141052),(1527,995415378779332754),(1528,842269349196808334),(1529,28110587807869520008265734),(1530,1504261105521393734),(1532,968374537145409671),(1535,6346400623067902591112),(1536,11142090152090762821673),(1538,3357699280217485934598),(1539,761196308224721044),(1540,11745443979),(1541,12550791307),(1542,8670987648018593210506),(1543,1058470170803527855),(1544,16711688352),(1545,1099011912359174291),(1546,1121528814138876077),(1547,127008761045127),(1548,11745435783),(1550,96218677297287),(1551,96218677321863),(1553,15503646895),(1554,12282355878),(1555,1085496717980590253),(1557,8966104026351018393747),(1558,8191345281055142944907),(1559,8670969634721742692491),(1560,102265050898493),(1561,122610243788823),(1562,130303873360038),(1563,13577348635934797389872),(1564,7969898749689559433364),(1568,1558304301117038618),(1569,136905372631213),(1570,8633913996644156039340),(1571,13355929156955920621615),(1573,1121523315976298665),(1574,1049453073729175692),(1575,936841642433953932),(1576,168778524885032),(1580,136349643120727),(1581,7969808679346547925142),(1582,136353804386393),(1583,11745411211),(1585,128104850071694),(1586,136905372811433),(1587,1153049062318211161),(1588,1040430481714544807),(1589,999914576467411037),(1590,1121502422637977753),(1591,544999334170386520),(1592,129206643695786),(1593,7969808679346547925128),(1594,810744151469572235),(1595,119311374590104),(1597,16175055041),(1598,16174817468),(1600,1117026313418735794),(1601,13208386729564038815782),(1602,77380144839949663822274726),(1603,183631797108750),(1604,1117012566838542363),(1605,136905372827856),(1607,224308023345251),(1611,9187455941986816770182),(1612,9150666051479267508390),(1613,96217066496138),(1615,9482684926257677164683),(1617,1080993118353195178),(1618,12618554848791562485782),(1621,1630361895557619754),(1622,1153054011328569487),(1623,981870491076845706),(1624,129204361732262),(1627,576510784042172430),(1628,118209782366361),(1630,129204361732238),(1632,842273747646120104),(1633,1090003059340124272),(1634,1116992770998689846),(1635,13873054991866326212664),(1636,129205234262191),(1637,1099011914909573335),(1639,11745189927),(1640,8191345281055143190685),(1641,8670969634171383144587),(1642,6899906535768945041562),(1643,517507299247044817684809220232),(1644,1094478076094898346),(1645,133603213631623),(1646,70370489188366),(1647,842273747176317063),(1653,66799055180945065252061320),(1655,1414228700761120794),(1656,127005875388591),(1657,8117288054694178029595),(1658,16711688349),(1659,66528171753532),(1660,73448811158990298909474842),(1661,8191345281055344517259),(1662,986391134476779675),(1663,17181663447),(1665,1121529363625943209),(1666,7626485627525553365355790273511464),(1667,11437499272096421175318),(1668,70373710807054),(1669,1094495120404078731),(1670,100617059377302),(1671,100617462005907),(1674,75264524655623515695136942),(1675,8486484121854260568154),(1676,14630608971),(1677,1040434330005119131),(1680,1094495120403939478),(1681,1094495120404390089),(1683,183623408468015),(1684,1504258906229653551),(1685,1396163716999208998),(1686,6125438744705404038538038238920710),(1689,77682450086326068823122067),(1691,11806425149670160719904),(1692,166029477404710),(1693,11806492703664571342873),(1696,16108069005),(1697,1819518574713471015),(1698,968358042658816138),(1699,118207768879242),(1701,3506368),(1702,134702725259445),(1703,136905640812658),(1707,1441237647028060192),(1709,12886147105),(1711,1094477526070321287),(1712,990912328974688403),(1713,1099011913835569335),(1714,222654258888719),(1715,1441187618913386528),(1716,1067467472507240590),(1717,14966857885),(1718,96218609991815),(1720,297140974715081595626671513649),(1721,1094498968963342483),(1722,13577884630816545112111),(1723,1089973376687399081),(1724,127005875183751),(1725,837770148085809267),(1727,846779546430816403),(1728,10847144907794660253719),(1731,6936696433977169445003),(1732,1117024664621220021),(1733,8966117539901095764115),(1735,129207784300683),(1736,1040455773099180175),(1737,11745468555),(1738,12953321533),(1739,1914089222441812010),(1740,100617059156103),(1741,12282355847),(1742,9482495751430874677409),(1743,213858971246598),(1744,136905574195431),(1745,127008760971369),(1748,1085496717511073962),(1749,11745411087),(1750,213858702778378),(1751,972870438983245972),(1752,15052962048396000591900),(1753,176482018394126),(1754,162181455118376),(1756,224307486441571),(1757,508942495980576800),(1758,1010267275345448851108805279782),(1759,102816082665611),(1760,11437526291494759424041),(1761,767614100285683728870908674075),(1762,12953542813),(1763,2176950012070290743302),(1766,213862125977699),(1767,3911169165217732329512),(1770,8966176092743229816966),(1772,11585037196439035723823),(1773,986392234793754779),(1774,1053944579131539622),(1775,1067481767030939687),(1776,100615582834826),(1777,972888030699503764),(1779,7261399777570449922909246547361830),(1781,1288079525166833696),(1785,103916399558813),(1788,1121529912375124149),(1789,130304678666394),(1790,66497856824778177679360139),(1793,13208332681419566800943),(1794,1121523314097250473),(1795,14314966166514163875880),(1796,1040455772025577647),(1797,1058448728514674823),(1798,77380440028388890766655667),(1800,11142045110595588571147),(1801,12953551001),(1802,9445854496201757081752),(1803,102816082665614),(1804,157233317150742),(1805,1288077325338148889),(1808,1040455772226789511),(1809,4722884447410435317786),(1811,1089998115900416169),(1812,9187564038826791084185),(1814,1080983767806246939),(1815,576510782230208526),(1816,576510784042172438),(1817,1058470170803527819),(1820,1153054011463360681),(1821,1085496168560468137),(1823,2351296),(1825,77380439906765310535114906),(1826,761196308224655500),(1827,846779545893945483),(1828,14905478146905801613352),(1831,6641584559244304302216),(1832,16711688345),(1834,9150638968851158327395),(1835,6899893025519281840267),(1837,136905372663977),(1839,8117490718327281238164),(1843,66196547657538609962229900),(1845,105556270645270),(1846,864738960902316064),(1847,86447346507247450219020379),(1848,108203325476538536287461383),(1849,106115489833113),(1850,106115422724249),(1851,8855274888140710928435),(1852,106115422855328),(1853,14832845001),(1858,12953329692),(1860,8965964399368870363290),(1861,1053912687723634714),(1862,1117025763125854268),(1863,1414234198319259698),(1864,157240564908046),(1865,1153058409979445449),(1867,12885401659),(1868,12765664863547799822362),(1869,15503581319),(1870,11437526317883373985814),(1872,8523413698176286384262),(1873,1053937981793214605),(1877,1062978719844090065),(1879,1396214296614469687),(1880,12282355881),(1881,1058444880224018600),(1882,1540297598853333017),(1883,1032515441575166139012942635034),(1884,1932092074401251350),(1885,1121523315775307977),(1888,936836693692047406),(1889,66496823744058005826723980),(1890,869297543829495962),(1891,75264598230903135491145862),(1892,106115422871725),(1894,77380439978847096849219753),(1896,576519582752784426),(1898,1035927981531652239),(1899,1089987120515678387),(1900,4722875425365424463904),(1901,34456525915544702910005271),(1903,34456636623030742931537938),(1904,792352656434416219274722344992),(1906,846779546028269711),(1908,4722911482202137485337),(1909,224307956056145),(1910,3408064),(1912,1080983769819512859),(1913,999920077649428570),(1914,33853944816850376856010792),(1920,846853145309220564801958363154),(1922,292766415063482400),(1923,1318502717786347765770225310580742),(1924,33853944816850376856051752),(1925,19647221532260593261871119),(1926,4722776342875020197913),(1927,129205167054990),(1930,102816619602070),(1931,936854835633946760),(1932,1062978718434410635),(1934,17181114401),(1937,8117432186374928293921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570354 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f214cc5ab0531 0x3fc2f8443d8b56 0x17b607f85ec8be3 0x1f3a2f7c0ff0bdd) (w 0x10bc3e7442b8856 0x10de21b87ce885f 0x166221ac4350f9d 0x3fc309459981fe)) (q (w 0x165e07f85968c27 0x1842307c0ff0c1d 0xa443e7461181fe 0x176e2ed87ce8523) (w 0x1f3a14ac2950f9d 0x3fc1a942938526 0x166e07f859a86a7 0x1b9a401c0ff116d))) (q (q (w 0x240c3e746e78b56 0x14062d58500905f 0x1f3a427c9330f9d 0x25b43e74867924a) (w 0x21e64b987ce90ef 0x1f3a34fc0ff0d3d 0x3fc4c3487d937a 0x222e51d87ce9113)) (q (w 0x1f3a449c5ab144d 0x1fc43e748959462 0x1c1e07f87068fe3 0x24ea3fcc0ff0ff1) (w 0x3fc30a489b81fe 0x1d6e07f875a8c2b 0x2072453c0ff12ed 0x3fc3ae481d81fe)))) (q (q (q (w 0x22ae49187ce8ebb 0x1d1a45bc9e70f9d 0x28f43e7474781fe 0x22f62d58a789173) (w 0x29fa42dc85b0f9d 0x218c3e748c78b56 0x234e55e87ce90c7 0x1f3a46acacf0f9d)) (q (w 0x3fc3af48f195ea 0x240e58f87ce8ebf 0x1f3a48dc0ff1679 0x2e3c3e74923953e) (w 0x24ae5c587ce924b 0x1f3a341c6830f9d 0x16ac5cd493396c2 0x24ee2d58b909273))) (q (q (w 0x1f3a4a0c5ab1621 0x3fc3ff494596be 0x25565aa87ce8fff 0x1f3a4abc0ff1551) (w 0x32043e7495d9826 0x258e4d887ce92c3 0x330a4b3cccb0f9d 0x336c3e749698b56)) (q (w 0x25ae4b587ce92db 0x1f3a4b8ccd90f9d 0x3fc48649739502 0x25d62d58d02921b) (w 0x1f3a4bbcd630f9d 0x2e043e749819596 0x262668587ce930f 0x1f3a4c6c0ff131d))))) (q (q (q (q (w 0x1f3a4c7c0ff19f2 0x3fc69d499f95b2 0x26e669187ce9363 0x34224ddcd210f9d) (w 0x34cc3e749bd81fe 0x27466b987ce937f 0x1d5247cc0ff11f1 0x26b43e7475581fe)) (q (w 0x10e621c87ce935b 0x1f3a4e9cb2b0f9d 0x202c3e749d59b16 0x278607f8ba49017) (w 0x2f2a437c0ff10dd 0x3fc58749e381fe 0x233e46787ce93cb 0x26ca1c9c0ff0725))) (q (q (w 0x16ac74649b38b56 0x4162d5810493cf 0x17ca3eec5ab0fb9 0x16ac6bb45f381fe) (w 0x20de41b87ce93d3 0x24a24f6c0ff1c61 0x8dc3e749298b56 0x27be61587ce846f)) (q (w 0x2eca4fac5ab1c4d 0x2cb43e749ff8b56 0x8601087ce9403 0x21b2502ca690f9d) (w 0xc9c3e7486d81fe 0x281e74487ce864f 0x24fa508c5ab14c9 0x3fc2fd493f81fe)))) (q (q (q (w 0x285e70687ce8bf7 0x2e3222bc5ab08ad 0x3fc7114a1981fe 0x247648e87ce943b) (w 0x29f210dc5ab0435 0x16ac06a4a238b56 0x289e2d58aa481ab 0x2b224fdc0ff13f5)) (q (w 0x37e43e74a2f81fe 0x277e2d589de9463 0x113251ac5ab157d 0x3b1c3e7444d8b56) (w 0x78607f81e09477 0x2642447c88f0f9d 0x3fc786499181fe 0x4607f8010947b))) (q (q (w 0x25fa523cbeb0f9d 0x3fc04c497f81fe 0x20fe07f883e8133 0x38ba1dfc0ff077d) (w 0x3fc7684a4f81fe 0x244607f891094a7 0x1c2252cc0ff1dc1 0x3fc66e470981fe)) (q (w 0x25f607f897c94b7 0x2392468c8d10f9d 0x16ac3da48e581fe 0x1f3c07f8eb68f6b) (w 0x205640a87ce94c3 0x299a532cb090f9d 0x16ac5814a678b56 0x187e30f87ce94d3)))))) (q (q (q (q (q (w 0x1f3a535c0ff1745 0x3fc1944a799abe 0x29f657887ce8653 0x1f3a027c5ab009d) (w 0x3fc504445188a2 0xec607f83b09413 0x3ba2512c0ff1449 0x3fc3c14a7f81fe)) (q (w 0x2a0607f8cb68f07 0x1f3a011c0230f9d 0x3fc0ba41498292 0x1ce03987ce82eb) (w 0x1f3a0e0c0ff0381 0x137c3e7447788ee 0x147e28f87ce89bf 0x14e2183c0ff060d))) (q (q (w 0x11cc3e7453981fe 0x15262a487ce88e7 0x3b62542c0ff1d15 0x3fc2ab4a9f81fe) (w 0x198633087ce8aaf 0x1f3a28bc5170f9d 0x2bb43e7447988f2 0x13ae27587ce954b)) (q (w 0x16b223ac4750f9d 0x3fc37c45ad81fe 0xa6e2d5829a8df3 0x1f3a2d5c5ab1dad) (w 0x3fc2ec46638cc6 0x16762ce87ce8bb3 0x1f3a270c0ff09c1 0x1a6c3e7449d893a)))) (q (q (q (w 0x12ee25d87ce8d37 0x1f3a391c0ff0e45 0x3fc4034aa99baa 0x208607f8820900f) (w 0x12d241ec83d0f9d 0x3fc42f44b581fe 0x3fe07f855290bf 0x1f3a0c7c18f0f9d)) (q (w 0x1ce43e7446388c6 0x177e2ef87ce8aa7 0x359a0b0c1610f9d 0x18e419083010446) (w 0x1afc16e82d9057e 0x12a46f143018c92 0x1f3e2b987ac8e73 0x1eac3cd89b70f61))) (q (q (w 0xcae1dc832a936f 0x145a559c431079d 0x17ba55dc21314ce 0xb7c5044abd8b9e) (w 0x2b062458600957f 0x37f2564c48b0be5 0x13d46cb4acb80b6 0x345c2af4acd8eba)) (q (w 0x24463ae88ef1222 0x1d0a567c1c904b1 0x149c6414ad58ff2 0x16644e7859695b3) (w 0x1ec4545878a939f 0x9e434f4a8b8f5e 0x2ba6040818695cf 0x173c57081e90c1d))))) (q (q (q (q (w 0x2bae376875a83d3 0x44c0494aed960a 0x2bc640686148227 0x262579c08514b5) (w 0x171a04cc5770772 0xc945044af584de 0x2bee1e18cd095ef 0x165a57ec4fd0e01)) (q (w 0x341c3cf4aff8e5e 0x2c261308de69607 0xd4a067c19f019d 0x1ae617085ef0d72) (w 0x2c361648d81058d 0x16d2123c24714b5 0x26ea587c4f71a86 0x24944328a01016e))) (q (q (w 0x2bd62e68af4924b 0x2c4620b844712ad 0xde61cd83790a15 0x5c415780b10531) (w 0x195c2dc4299862a 0x84c2818d90855f 0xd4a589c25504b2 0x1afc1a84b1585c2)) (q (w 0x12b43db4b1d8c2a 0x13dc0ac8580895b 0x1606248871882b3 0x3a6238ccc31120d) (w 0x1824535490789b6 0x9e420d8393143a 0x23fc43a88a68c13 0x2c861138202963f)))) (q (q (q (w 0x1e1a595c6a50c29 0x3ec40b4b2d93c6 0x14c02e816e902f 0xb3e1678438966f) (w 0x256a59eceb91039 0x30c43cd495b8326 0x1ac04847198e32 0x2d0e3f9819500aa)) (q (w 0x1ac5a18cd71e2d 0x40408681110fe6 0x18c00380fd032a 0x1c01b80fc80d7) (w 0x10f40104b4380c6 0x2d0c5ac8d869697 0x18c00380fd032a 0x1c07e8195023e))) (q (q (w 0x3f25a1c06b00c6 0x2d3e03180071c26 0x29c11182ff0c75 0xb34127824d05b6) (w 0x1a4c3d14b558596 0x166c399824104be 0x69c0d781ed0a4a 0x296c778811716aa)) (q (w 0x190c397868d0c92 0x7643ad87f90c2a 0x18c19b8791063a 0xdcc36e8400822f) (w 0x15bc08b8893103a 0x24403b8d6b1822 0x3c5c4648405032a 0x21c2678787067e))))))) (q (q (q (q (q (q (w 0x35ac466809100b2 0x2d3c5ac816902ce 0x34c5a1810b019a 0x3f40ca8101007e) (w 0x45e0358063000e 0x6545ac815b1b5d 0x3f403581171ce6 0x2112035c063000e)) (q (w 0x199c03541178a8e 0x3514031800701fa 0x5a6093817480d7 0x5d63cf81270725) (w 0x6562af84f30b89 0x17144b082b506b5 0x121c2998ac88a8f 0x39415f87bb122a))) (q (q (w 0x1dc52d80d301d2 0x185c12a82570a32 0x7bc0fa82ff06c6 0x13fc4a7855f0096) (w 0x229c390854709e6 0x1e7c52587910fa2 0x1f2c3e680631822 0x7bc5b184fe8a8f)) (q (w 0xcfc1818961034a 0x1dfc1ad831d067a 0x185432485470ec2 0x3bca19fcc110f3e) (w 0x2fc05d84d5026a 0xc7457c8b1f131a 0x185c1ad826f0f3e 0x1f2c3e6833f06c6)))) (q (q (q (w 0x1643bd433f80c6 0x135446181bd099e 0x2d9458f825504ae 0x2abc18e830d0616) (w 0x9bc3c18e7506b6 0x2012186c0630f22 0x258446184f31bb6 0xc741998337163e)) (q (w 0xcfc186835b155e 0x229c39087f90e9e 0xc363e587cd1822 0x1f441868d9502a9) (w 0xc363e587cd1822 0xcfe3df88c31509 0x87a186c3d70619 0x31f43938b650a76))) (q (q (w 0x87e316806318ca 0x2b943df8cff0f75 0x1de432380770df6 0x1c9c41c881d18c6) (w 0x18b418681890f22 0x23ea1b1c21f00c6 0x18b439383630462 0x25821b1cc7d00c6)) (q (w 0x1d8c28a826f04f2 0x1e7c3bf825500ee 0x27cc11888f30e4e 0x18c3c881a30ce6) (w 0x87c316830d0312 0x171210fc36318fa 0x145403b876304f2 0x27922a3c25504ae))))) (q (q (q (q (w 0x49c2a3859b83de 0xab419e82b50efe 0x38ec5b281a50f3e 0xc340c487910e4e) (w 0x31f418e80630c5a 0x186210fc21f06c6 0xcf63c888031866 0x21fc2ee84370b91)) (q (w 0x95c6b681ef0616 0x1734461833d00ee 0x2d9419b897b163e 0xc340c4835d063a) (w 0x13fc3e5821f0f9a 0x281a19ec0630f92 0xfdc60c81830242 0x17742b08463001a))) (q (q (w 0x84439986470e42 0x292c40e88a703de 0x18ac1ac8d9d0fce 0x62427f87c9067a) (w 0x1f2c10f87cd061a 0x21fc5f2803c867b 0x158427983b3182e 0x7bc45387210abe)) (q (w 0x185c1ac8d9d1496 0xcf43e5821f061a 0x55462587d086b3 0x140c1ae831d16ca) (w 0xd6419e87cd0f96 0x31a412c421f843e 0x2b94090807709be 0x3b2401187bb1346)))) (q (q (q (w 0xc340c4821f0c32 0x20743238359067a 0x1db210fc0630f22 0x2594742433d8332) (w 0x2074323879f0312 0xd6406c833c86b3 0xc3410f80630f22 0x6640b4877e843f)) (q (w 0x5a60c48063032e 0x10fc05489fd084d 0x2041bd897f167a 0xc3640187470082) (w 0xc741a58eaf0629 0xd6643d89c8867b 0x28243aa84471ae1 0x10021b1c97b163e))) (q (q (w 0x337c00745478e2a 0x199e16089fa8b93 0x2722339c9db0b8d 0xb7c4d8893105f6) (w 0x2a743988aa085f7 0x11540c74693864a 0x2254522896706e2 0x1ff43ae418f89fa)) (q (w 0x20346d5818488ab 0x1c0c0a1800c8df7 0x2a22381c1c70c9e 0x1c5627e81a10512) (w 0x1c5403a81c3052d 0x252238ac4fd148e 0x4cc0c1472789da 0xce46bf473380f6)))))) (q (q (q (q (q (w 0x1de60df82588ec7 0x1d1a329c653140d 0x13c23c1c76d01b2 0x25b442a48398046) (w 0x22562f08370908b 0x85c1068cdf0019 0x2026404800c9193 0x322498c4350019)) (q (w 0x112c1d040c9885a 0x67c0b1442d89ce 0x34ac020814c82c7 0x1a944d18ae5059a) (w 0x150c5234949901a 0x185c27e8ecc92cb 0xc745028bd09363 0x70c55c852093b7))) (q (q (w 0x25824f9c5430c2e 0x15245d74aa189fa 0x24c255cc02306e2 0x24c6011848314c6) (w 0x31ec43d85f30fa1 0x240e3f885251206 0x240c2fb85f90d05 0x122c3f8884d039a)) (q (w 0x1c531838b08ee 0x222a23bc4fd0046 0x13f4005843508f2 0xa5c6c4871488f3) (w 0x25840d081ce8bef 0x2f241f282150bee 0x261c2158ab906d6 0x11dc23c800d09fa)))) (q (q (q (w 0x2ae42158482839f 0x73a2fbc0230a92 0x160c00683e51c66 0x11dc23c85f709fa) (w 0x6946268714839f 0x17e627e88eb12c2 0x214127881f0431 0x246415b810f1596)) (q (w 0xa2464c85c5034e 0x73c03185f90342 0x14422887870b06 0x83c10b88b907d6) (w 0x3402d805f042a 0x7bc1b7847708f2 0x17e27e85f71792 0x13f44d589ad0349))) (q (q (w 0x6946278964839f 0x1e7210cc4fd11d6 0xaa4042851b13b2 0x1b7c46189790e32) (w 0x8645188d4f0b8a 0x2e5c4c3846f0826 0x15a43c383eb039e 0x854107821708a2)) (q (w 0x2c4748051078e 0x17dc5e481ef08ee 0x1a6a028c05f09fa 0x1440068931086a) (w 0x8e23b802300be 0x26244dd888710c9 0x11dc2fb8bc90046 0x81c504402389fa))))) (q (q (q (q (w 0x1463fc86b51a6e 0x185402fc0851431 0x18c210cc265039f 0x36b203ec08300fa) (w 0x1f412785e9008e 0x189405182a11672 0x1f7c10382cb058e 0x190c10c8797095e)) (q (w 0x1443ae885d0eb6 0x1d8c0d24051868e 0x20e18b8bf110fe 0x14b428583950bd9) (w 0x10452088d68553 0x250c4de84b9097e 0xade20d8491091a 0x239228dc9e9003d))) (q (q (w 0x2df2296c323024e 0x279432381ef0572 0x15a61918127103a 0x171660688e91275) (w 0x3c3a2fbcd0f1af5 0x6022fccae500ee 0x213234dc2c910d2 0x11de23b802d0716)) (q (w 0x1b7e53686dd1a95 0x1c5619d820d144d 0x85c52a83ef1e31 0x2eaa404c3c31012) (w 0x85c4e984fd00ba 0x207e074874680bb 0x2aca434c5e90f0d 0x158c3ec487f89de)))) (q (q (q (w 0x135426883b30ace 0x1d743a788ef0c22 0x13460f784f30ff2 0x18f238ec71d0a69) (w 0x27241668d43036a 0x29643c3488781d2 0x24c607488029207 0x3c41d04943810a)) (q (w 0x259627a87d88743 0xd6a518c31d0605 0x2b9252ac2551d1e 0xa23f1cb150fc6) (w 0x211448e4a59886a 0x2ace137869e908b 0x2ae644d8af50d3d 0x2fba275c4ef09d5))) (q (q (w 0x18a408b4ac99696 0x24e60318938822f 0xea38ac1a30e29 0xbf4125403b833e) (w 0x60c565cd6705fb 0x185432386bf0d1a 0x104c59e4af59a96 0x1e8c1b087da9687)) (q (w 0xb325a5c7950f62 0x308c00f4b4f84f6 0x2d5e074897e96ab 0x24925adc4310999) (w 0x89c0ff4b5f80e6 0x89e1dc8cab0aba 0x2b7222ac4551905 0x29941694b61827e)))))))) (q (q (q (q (q (q (q (w 0x16524b6c29112da 0x29fc34f881d0b5e 0xb222cac2e501ba 0x16be17085f10b5e) (w 0x27ec19782ef0c71 0x1fe435a8b350eaa 0xa4c279882494cb 0x238412d4825906e)) (q (w 0x85610a8d8f09e6 0xc1212dc3bd1601 0x1d1a470c303008e 0x261a53fc98d057e) (w 0xe4c3c84b0189fa 0x2dc654a811e96cb 0x26d472d85e10349 0x341c1a583028bc3))) (q (q (w 0x1d6c30a86430c92 0xdec4de49b584f2 0x2dde73b879696eb 0x115e29d845715a5) (w 0x11c62388a91152d 0x2b4e0e48ea11725 0x210647a88411629 0x23d63a3812117c5)) (q (w 0x100a5bdc2f11279 0xb325bec08106fe 0x1a9413c8f050dd6 0x18d407646eb8c2a) (w 0x20a43f5808101db 0x7bc15c47eb8e66 0x207432381831322 0xc944724829826a)))) (q (q (q (w 0x1e4403187ad026a 0x13bc41c87bf1052 0x2bc40c148298f3e 0xb9c1968a089703) (w 0x200c06b8b3b167e 0x1eb411f801f0eda 0x35e27787bf00c6 0x1e1c7588df307e5)) (q (w 0x13bc4548ab101ae 0x35e4148b810242 0xb9e0d2820519a9 0x1eb41f9ca190c29) (w 0x3ac41734b8380c6 0x22a45588b830f0e 0x35c41484ef0242 0x228c52940d79702))) (q (q (w 0x9643e581c90772 0xae43c381ef0426 0x20e406b8077010a 0x35e41484ef0f7e) (w 0xb1c43d87bd0079 0x1efc0f787cb0656 0x1d8c45442e78f22 0x340d282e70242)) (q (w 0x294c4518e9b037e 0x69c10f87cb0772 0x3c3c0f782050422 0x1efc03b82b904b2) (w 0x1854352881d0dfa 0x20a173c75d11de 0x6fc0e58df31dca 0x148c1dc8c868107))))) (q (q (q (q (w 0x20c44185030f96 0x1f2c45182268107 0x48404185010b8a 0x60c07280df0efe) (w 0x1e1c1738803149e 0x1d7447786dd05ee 0x1e4440e86470e66 0x7c3b6432b8f7e)) (q (w 0x191c195823f0e3e 0x20e406b8791103a 0x278a06bc82909de 0x2abc6ad432b81b2) (w 0xc941c945238312 0x1efc46087ad026a 0x1716277883901ae 0x1b744518d1b0105))) (q (q (w 0xee440e82e714a6 0x2d9c66481ef0f96 0x20e43df8523003e 0x424006408392f2) (w 0x20c6f980371832 0x25e42e2879f1816 0x148c00f82bb1182 0x32e2041c4ef01ae)) (q (w 0x1e7c09a898d04de 0x1a42df831d1be6 0x1e4427787bf0a46 0x3b2173c0d70106) (w 0xae40c384030036 0x228c5db825b03de 0x96e1dc81350f92 0xae642c8cef10e5)))) (q (q (q (w 0x1f2c2c3842104b5 0x2d4c0608eb284b7 0xae4280825b05e6 0x1b7437e864911de) (w 0x207430a875d0c8e 0x20e4291801f0206 0x96e3df81350f22 0x96c3cf8bdd09d1)) (q (w 0x1e4407b806905ce 0x148c00f845b0106 0x472034c4ef01ae 0x1f42041c0f5006a) (w 0xbcc10f40d799ee 0x7c40fb88d884b7 0x33dc26d877e8573 0x1d0c663866085cf))) (q (q (w 0x1f2431187f90916 0x31ec23c87cd0c32 0x3322210c7d100d2 0x2b9c2104479866e) (w 0x30643e8800d05ca 0x1e7c12d876d19ea 0x364490821f08f2 0x18c3c881890e9a)) (q (w 0x2eec16544218eda 0x136e0c4892088f3 0x9223cc4fd08f1 0x9bc3e689610c5a) (w 0x684031895101fe 0x1c44a882790f96 0x18c3c88dc50f3e 0x9626d84210f0e)))))) (q (q (q (q (q (w 0x9e4352847912c1 0x254430a82e504de 0x11e606c80630fa2 0x1852277cd650339) (w 0x11e2291cbbb1332 0x1db4210878700e2 0x1e7c0d080630f22 0x9601284db1b8a)) (q (w 0x10863e680ff0f95 0x1d3223cc0850495 0x1b745364025804a 0xdcc0438787103a) (w 0x29a44948489001a 0x26c20283e1158a 0x128c3f9806f0122 0x296a26dc03700d2))) (q (q (w 0x1bdc09a85bf9b5a 0x6443cf87bf0cca 0x171c209881d0dfa 0x2b1403b84db02ba) (w 0x128c3f9809107c2 0xacc0b3872b094a 0x1ac08a815b023a 0xdc73a8109052e)) (q (w 0xd1c03481a11c26 0x1e4401281510206 0x1ae5ac818900c6 0xd6a084c83b0135) (w 0xd6a035c18900d6 0x3d44c2415b8312 0x22bc21a887682bb 0x59e034896115f2)))) (q (q (q (w 0x15ba0c8ce510049 0x351c2c68217146a 0x2b6056811d06de 0x358440480d102b9) (w 0x1fcc67b89e709aa 0x5543e580ad093e 0x1a41a187d10f9a 0x62401b831d00c6)) (q (w 0x56c0d28191004a 0x2b60128bc700d6 0x2b419a81750efd 0xc7403580630f22) (w 0x8c0b140ad82b6 0x96c10f8d470686 0x2c643e4415d80c6 0x1c443b481670fce))) (q (q (w 0x3fc29c875b0f96 0x1e4411882391822 0x1e7c093831d00c6 0x2b40ae87870efe) (w 0x624012806b02b6 0x5760ad806b0686 0x3b540eb800717fd 0x1f320b3c54d03da)) (q (w 0x24bc2e3415d82ba 0x17345ad84310992 0x2c7c4bd84d51186 0x5d618e80690aaa) (w 0x4544dd814301a1 0x10c46698d4708ea 0x22944c740d180d2 0x4566a38475022a))))) (q (q (q (q (w 0xdac1b683a90075 0x1740eb816703da 0x22a408a800704b6 0x18c06887bf1186) (w 0x6246088025006e 0xec0ba87ca8077 0x57419a87cd034a 0x2b40ad831d00d6)) (q (w 0x2b60c483d68077 0x960128bc70075 0x29842e384310f7d 0x1e7c09388a70726) (w 0xc7403187910efe 0x6241ad82b5055a 0x16d201dc02500d6 0xd6a035cdc11b9e))) (q (q (w 0x624012803b0666 0x18e46cf85be804b 0x7dc0f881a9035e 0x1854346824b049a) (w 0x3461e28adc8077 0x1f2c3cf88e70c29 0x56e3f984ea822b 0x13ac2188ac30fe5)) (q (w 0x13fc43b415d80d2 0x5d60128d5a82cf 0x26a041c1890106 0x1fcc0378189006a) (w 0x356c041802512f2 0x12943174191804a 0x356c041849f151e 0x1eb2041c191004a)))) (q (q (q (w 0x188c34e8191869e 0x20c30c41d78a4e 0x4ec265408380d2 0x3209dc0690866) (w 0x20c034813b185a 0x1e1a09dc02512f2 0x1d64153834f0076 0x5e40f7861115ce)) (q (w 0x26345ec874f02f6 0x1eb419282790ff2 0x34012879f12f2 0x3dc084403b8106) (w 0x624034803b0f22 0x2a0c01c806509aa 0x4fc09d84511ab6 0x944bc8083001a))) (q (q (w 0x2a0c3f98c388077 0x139401d80f1018a 0x944bc8d5b0276 0xdc401c80908077) (w 0x19402c83c51cce 0x944bc8d5b0312 0x2a0c01c80948213 0xab43a5413b89ca)) (q (w 0x10cc014813b02e2 0x624084800d018a 0x944bc8d5b0106 0x944bc803b1096) (w 0x1b7450640298106 0xc9467b403b903a 0xe4c1a58ae68213 0x1b5c44685868277))))))) (q (q (q (q (q (q (w 0x3b0c21e417197ea 0x8c61b783e907da 0x22b4066895b0019 0x1a41188371085a) (w 0x3dc4bc80830312 0x1e1a12dc0251ab6 0xb1402d889d0dbe 0x8c12d80bd001a)) (q (w 0x1e7c20281710f96 0xe3c1b980290f7e 0x356c07b839f0106 0x5c62378413004a) (w 0xa43df8405100d 0x135c2d2425b86e6 0x1afc397874f069e 0x18543fc893d19ee))) (q (q (w 0x8c19287cd0b12 0x2a3c3e8825b0f96 0x120c245849f094a 0x356c03480f702e2) (w 0x9401487bf0f3e 0x5c61cf8083071e 0x201c3e584b50045 0x1014252802f0fa2)) (q (w 0x20c1c783731ab6 0x1aba017c025073e 0x173c2db873b0c92 0x120c011841304f2) (w 0xc9425a425b80d2 0x96c078847d1602 0xa43df879f1ab6 0x178212dc0250f22)))) (q (q (q (w 0xfac1b884110b0a 0x46c066895a852f 0x42c25342ad951e 0xfa4638895b00ae) (w 0x3aac37382ad0822 0x2c044bc80651ab6 0xa5c078847d001a 0xc94017825b0fa2)) (q (w 0xa43df81710f22 0xe7c041838f0f3e 0x10f202bc0251ab6 0xdbc118c231017a) (w 0x120c0118a970822 0x1a412d87d100ae 0xe3c4bc8d5b0312 0xc94017839f0106))) (q (q (w 0xa43df81710f22 0x1f2a017c0250f3e 0x1efc202802f100e 0x1222017c3730052) (w 0x1d3c2dd405780d2 0x175c2ea86b50e5e 0xb8444d87f90b12 0x356c25287d10916)) (q (w 0x317a0b8c325004a 0x4d435687870392 0x1f2c00683b90aee 0x1efc0418023086a) (w 0x75c3e481710f22 0x1f4424583250f9a 0x8c40128d5b094a 0x25e4202818900ae))))) (q (q (q (q (w 0x1fcc1e9849f151e 0x129a0ebc0251ab6 0x3c4086816f058a 0xa40c481d70222) (w 0x1f84017879f12f2 0x946ad87f307da 0x1a4215848083af 0x96e0348a3e8463)) (q (w 0x34c2258cf30275 0x62403484870902 0x2a3c118c0cd0462 0x1946ad825b0f22) (w 0x1e1a14bc02512f2 0x1da43e542ad84a6 0x12fc12983b903aa 0x5bc1f5812100b6))) (q (q (w 0xdc01c810b0822 0x356c0c480870122 0x1e1a02dc97900ca 0x191c37e805b0e52) (w 0x356c12d87bf103a 0x1e7c041800d052e 0x224c209848701a6 0x940eb84811592)) (q (w 0x8c4014802f00d2 0x25e4041800d00ca 0x75c12d87910f3e 0x16e0128d5b005e) (w 0x75c02d80f1090d 0x946ad8069005e 0x21ea017c0250f5a 0x3a5c307405b9972)))) (q (q (q (w 0xe3c44941d58b9e 0x1a44e5836b06de 0x7542ba85010106 0xa43e887f90e9e) (w 0x17ba0ebc0250f3e 0x9bc13a883500b6 0x15ec1b285b50832 0x23743e584f50af2)) (q (w 0x943e885cf1dda 0x14942d187cc80b7 0x75c24585ed18de 0x16c2ba85cf005e) (w 0x1d0c3e8874f03aa 0xa43df87c90ff2 0x16e0ba80250f3e 0x30da0ebc0f108a5))) (q (q (w 0x160c3e686230322 0x1cbc1e383f50aea 0x1f2a0c8c7d10ff2 0x122c3f981910b0e) (w 0x1943e4881d0dfa 0xe9404d4191804a 0x104c0c88487071e 0xbc0c48069170a)) (q (w 0xa43df879f0042 0x5d40eb800d00ca 0x9402d89790106 0x194085809a8323) (w 0x1f9c1fb8bd68217 0x296c2ba85830f9a 0xee43e5837107ea 0x1efc209842b097e)))))) (q (q (q (q (q (w 0x1fe4397881d0dfa 0x8c408889928463 0x48416280930072 0x34c085816f166e) (w 0x1a400680650322 0x25e401780830312 0x75c0148021004a 0x397a02dc17500b6)) (q (w 0x22bc2418371017a 0x44603480f1018a 0x42a0bac2c5012d 0x19404d410b8312) (w 0x5bc08584868323 0x129403482c5071e 0x340c8803900ca 0x356c01489790106))) (q (q (w 0x940c4802f00b6 0x20c0068065012e 0x940c4802f12f2 0x64473d83e28323) (w 0x356c252802900d2 0xe3a0c8c05b004a 0x3c406284871872 0x356c4bc84a50322)) (q (w 0x20c012806900b6 0x3c40c4811880b7 0x2b542f64191818a 0x8c624585a30a4a) (w 0x5c601281710f59 0x1e440b882310f99 0x5c63e885cf1726 0x12940b8808b012d)))) (q (q (q (w 0x1bc1f780210322 0x6241b8879f07a6 0x2c01780290106 0x1a402d88af01e2) (w 0x6462518c3882e3 0x12fc2ae8441146d 0x3bb437e8721097a 0xee41fa8575103a)) (q (w 0x141423987cb07a2 0x1efc090809d0016 0x3bb443a81d48463 0x26f214bc0250aea) (w 0x21cc5b24343810a 0xfd41d983430f0e 0x12241b98231052e 0x2ec18e879f0fa2))) (q (q (w 0x5dc2528121017a 0x5c4037811102de 0x62422d819106e2 0x3c40178029004a) (w 0x314034805b115e 0x1e1a05dc02512f2 0xe8c16a41119812 0x1e4407b825b01aa)) (q (w 0x1e7c06b811b0726 0xa401088bd09aa 0x1efc09a805b00d2 0x1eb4014879f064a) (w 0x5d40b740d5804a 0x194014802f0312 0x25e404180bb001a 0x42a06bc0d5004a))))) (q (q (q (q (w 0x20c05d800d005e 0x42e012897901ae 0x25a08dc0370135 0x46c0d2823906aa) (w 0x42c243838506e2 0x16c034802f0312 0x20c05d800d00ca 0x35c06680cb01aa)) (q (w 0x43a02dc02512f2 0x19406a805b02ea 0x940c48979001a 0x2ec01780290106) (w 0x5dc162811280b7 0x3564bc8189021e 0x13540108e9719ed 0xa43cf802f01aa))) (q (q (w 0x3403284a50fa2 0x16c4bc80830176 0x135457040d5804a 0x25e47768875139a) (w 0x35c01089cc81af 0xdc4014802f058a 0x12943e8849f0946 0x9402d89790176)) (q (w 0x19404b80d5063a 0x62405d8979001a 0x356c0178083004a 0x16456b4029804a) (w 0x2a0c00680391372 0x2d6c417892d0742 0x62403481410862 0x944bc8d5b0106)))) (q (q (q (w 0x840b9402f8052 0x62409e806500b7 0x31452c40bb8052 0x20c006877b0272) (w 0x944bc8d5b0052 0x4f410b831a81ab 0x94014897901aa 0xb3406f863681af)) (q (w 0x80c1bf86a50cfa 0x21b401d86150446 0x1dc3e481b110de 0x1d6403089d30f0e) (w 0x25e4032803f0312 0x174291403b8aaa 0x1e1c41d8a8f01a6 0x1641b88f0f0126))) (q (q (w 0x35c137803b078e 0xcec19c81a5006e 0xbdc0c480690176 0x85c032802f1ab6) (w 0x35409e88790f22 0xee014802512f2 0xec06680211e45 0x354014802f1ab6)) (q (w 0x26ba01dc02512f2 0xcec19c81a5006e 0x4f40178021021e 0xa44bc80d500ca) (w 0x1eb201fc0251ab6 0xfc202809904ca 0xec3e587bf0f9a 0x18403b87590f0e))))))))) (q (q (q (q (q (q (q (q (w 0x354032813d005e 0xfe01289790052 0xdc01f8a8f0135 0xcec19c80cd034a) (w 0x624010810f1e46 0xa409e802f1ab6 0x944bc80d500ca 0x32c19c816c8043)) (q (w 0x4f40328e57007f 0x946ad897901aa 0x24a030c1890052 0x16a04cc0370796) (w 0x16404c81a50676 0xec01f80610042 0xbc06a813d00ca 0x25e46ad80290312))) (q (q (w 0x4f47234021804a 0x1b419d822b001a 0x356c01480830312 0x136a017c02512f2) (w 0x356c4bc818901ee 0x1eb201dc021004a 0xec245893d16da 0x2c01084a50fa2)) (q (w 0x356c01781a5027a 0xee01289790052 0x4f40058a670041 0x2e014802512f2) (w 0x69400580f71569 0x6240128d5b005e 0x25e409e803f0076 0x940c480291ab6)))) (q (q (q (w 0xfc0d28037119a 0x356c0148189027a 0x2e017802512f2 0x5bc0d2803719d5) (w 0x4e407880c5007e 0x20c0c4800b001a 0x944bc8d5b0052 0xa2c064400b805e)) (q (w 0x30e401b8371034a 0x25409c80f1018a 0x194037800d0fe6 0x356c4bc802f0016) (w 0xa404180250312 0x8613283f28017 0x11b40f882bd0605 0xd2c517807d0c72))) (q (q (w 0x1a341a782dd05b2 0x18dc36783c0804b 0xbe0408b308053 0x1ffa01dc62b16dd) (w 0x294a02dc015002e 0xb32030c0470092 0x9e4166407d81d2 0x25659d8b3e8107)) (q (w 0x1eb43c887e50f3d 0x26e0ef8c008133 0x1a430b83b118cd 0x32603484f08177) (w 0x1e1a066c6171c85 0x35342ff40d59d92 0x8143c340d78c2e 0x42e30b88d281e3))))) (q (q (q (q (w 0x2904611837b0f91 0x1e1c31f86c91042 0x1d3c098812d0102 0x1d1c40189e30dba) (w 0x185c3cf881d0ff2 0x123c2498c5d0916 0x1db406d80630f5a 0x200a089c0690f76)) (q (w 0x4f60d2811b838a 0x122c06d811301ae 0x1a43dd876d18ba 0x1dfc52487ac81af) (w 0x1e0c40181270dd6 0x1eec06e86170f3e 0x2f4455f416f80d2 0x87c0d287ad019a))) (q (q (w 0x48403b85f917e2 0x1e0c40187870c8e 0x3740b789e3103a 0x317424580d70f22) (w 0x33603487bb0eda 0x1eec06680db0175 0x185c78e876d00d2 0xbec67a87ac819b)) (q (w 0x191c35a86a50efe 0x20743fc8615024e 0x1e7c03487bb0f06 0x35c089879081af) (w 0x35e034876d18ba 0x1eec3b680db0279 0x317406680d70216 0x36c05d848b00d2)))) (q (q (q (w 0x1c403487bb0eda 0x17fa038c06918ba 0x1e1a05dc61715b6 0x9bc2d840cd9c0a) (w 0x6c470182cd01af 0x42e58287c681bb 0x1c43e88b7b0ff5 0x1f442ca87908227)) (q (w 0x1a403881130f76 0x173420989768227 0x1bcc3a48eb5121a 0x4f61788291107e) (w 0x78c11480810b59 0x282440187470d6a 0xbc43fc85f313f6 0x1c406d813d0f3e))) (q (q (w 0x1f4403487bb0226 0x18c6ad80630f5a 0x5c62fc8786827b 0x5d640e86c31571) (w 0x3c3c3c3417785ca 0x194c19d8a068323 0x1e440bb87d0838b 0x1eec08980710f1a)) (q (w 0xde2089c069027a 0x4f6602863f191e 0x190c37685af08cd 0x2bf43c341778e8a) (w 0x44e089876c8457 0xca118c0690f75 0x194432682ed0186 0x441ba85691236)))))) (q (q (q (q (q (w 0x1eb43cf80050c6a 0x104233841f082e 0x191c37886b5002e 0x25f43a388030caa) (w 0x8c406d881d0ff2 0x140c569403380e2 0x46c78787c90b92 0x1dc042878712fe)) (q (w 0x44c03880331006 0x42019c23101b6 0x1043d6879105be 0x200c32a86470d6a) (w 0xcc40e87f90e8e 0x46038823101b6 0x31dc2fe842f16b9 0x6944698d4f10fa))) (q (q (w 0xce08980690c2e 0x2f12061cebb06e1 0x326a11cc11300d2 0x2b3c3c3425b810e) (w 0x19640c28e1b00ee 0x8e43e686270d6a 0x8c406d879f064a 0xa5e2178a7c8473)) (q (w 0x27cc162c97f0f91 0x44c03880690066 0x4411880db0192 0xb1411c87fa8067) (w 0x8e611880db00e2 0xcc11c829111e9 0xce11880db0022 0x1eb43c882df0131)))) (q (q (q (w 0x26040d2409981b6 0x207437884670826 0xb9608980710473 0x14843c881a71291) (w 0x150c2348373002e 0x185440182c50de2 0xbb60898071103a 0xbee03485431361)) (q (w 0x36c00882ed05c9 0x8c4019809905ee 0x4406d811a8023 0x4611880330132) (w 0x13142a48a7d0185 0xbec27e80750786 0x466ad80108067 0x25d43c8803b02dd))) (q (q (w 0xee00880630226 0x381465e81610349 0xdcc03b8787043e 0x1e44444880313c6) (w 0x1eec08980710c2e 0x4403180690f1a 0x1c4162403b8076 0x18c034878d0f76)) (q (w 0x1d3201dc0110076 0xec008811319ea 0xee03181628023 0x1bea008c0110ed9) (w 0x29ec4fd40718392 0x1854352887b0f5a 0x1e4440e864715ca 0x1c40698b928133))))) (q (q (q (q (w 0x1c630a8011003e 0x19e2061c2310132 0x44e0db80db8c7a 0x385c05dc0bb0349) (w 0x1bac090879f02df 0x3a457289a300ee 0x191c00f87ad0f22 0x1a403887bb103a)) (q (w 0x30c30b848b1352 0x1fbc3df42e58022 0xf4c54a816e85db 0x1bac70289c10f3e) (w 0x1e441b9837d06ea 0x48403b80410f5a 0x1d1c401897d08ce 0x1bc40618011003e))) (q (q (w 0x1a403887bb103a 0x3a43c840c385ca 0x1c43dd80c305cb 0xd24398407180d2) (w 0x4c452d40c39a0e 0x6dc33b863500f6 0x9e468382cd05c6 0x140a17dc6150d4a)) (q (w 0x6945f380c1168e 0x277c278851b1032 0x1a4008801f0392 0x3ce079800c8687) (w 0x7c0e48b130685 0x7a21a1c0690022 0x12442468141067a 0x3a468381770f3e)))) (q (q (q (w 0x1eb41a1879110f6 0x1d3c3ad897902a2 0x1eec30a86a50ff2 0x1f4403484f10962) (w 0x186c4da435580e2 0x20743238011003e 0x1eec07486150d4a 0x37ec556436580d2)) (q (w 0x185c4d480ba86df 0xfc70281a48177 0x2a54444806f06e6 0x5041b780bb0916) (w 0x1e443d683650f3e 0x624008801f0686 0x13c403889790f76 0x42a01fc35500d2))) (q (q (w 0x1372038c6ed02ee 0x4e43b140bb93ea 0x221405b88008217 0x1c0c594860b1576) (w 0x3c3c4418cfd0112 0x2c6c32780110426 0x3ac40d243438c2e 0x193c1aac0110182)) (q (w 0x20e074808286eb 0x2c6c11883750131 0x140403484f10c2e 0x8c6008801f007e) (w 0x13a42638e0b0e7d 0x193c35e8c0f0e06 0x30d4104856a86eb 0x228468681a7034a))))))) (q (q (q (q (q (q (w 0x34060837b01de 0x20643e687d10f92 0x7c28084f10c9e 0x1a43ad87110022) (w 0xfc11887bb0132 0x151444a423180d2 0x2a540d287510bfe 0xe3e00886171c52)) (q (w 0x7c1188c27148a 0x140403484f10022 0x3044d943a1807e 0x3c121d1c0110c2e) (w 0x1e7c3c880e90186 0x1a9445388510f5a 0x8fc3dd83a30c2a 0x7c32782310aaa))) (q (q (w 0x140403484f10022 0xe84380803f0742 0xfc2808011003e 0x2f3455b850e8187) (w 0x51a118c61706f6 0x8c428780770a4a 0x377400f414786f6 0x30d42d042318022)) (q (w 0x1ffc29281a70462 0x1f24451837b0a16 0x185c3ad87110f96 0x1a43dd80c3007e) (w 0x1bea118c011003e 0xe86008801f01a6 0x2aac2d48c5f0019 0x4400f83a109d2)))) (q (q (q (w 0x69c1bd87fe8743 0x1f2c3e486150742 0x1a401f82310f76 0x1bac40143a18186) (w 0x237436287bf1866 0x1e7c3c888a3114e 0x1eec061803f0f5a 0x48403b816e8747)) (q (w 0x207432381811006 0x142c292814a82df 0x5bc23080e9090a 0x1a43ad87110f76) (w 0x2d5c24583830916 0x4400f80c30132 0xe843dd87910462 0x52e01f87c900d2))) (q (q (w 0xb442fe82b11af5 0x142c3e881a70a4a 0x185c1bd82850ffe 0x1c44118c0690f76) (w 0x69c00742b18eb6 0xdec14287ff0fa2 0x1f3445182b10707 0x1c443dd87cb0f92)) (q (w 0x1a401f814b0eb6 0x1a41d182b18186 0x5bc03b83e68743 0x191c30b80e915ca) (w 0x2224245816f903a 0xa141bd87d10747 0x1d6c3888011003e 0x1f2c1d080690f76))))) (q (q (q (q (w 0x1f3401f87c90186 0x30e15887910296 0x2ba0a5c6171909 0x34260891700da) (w 0x20644f48075034a 0x7c32783750182 0x62401f85010022 0x1a427880c312f2)) (q (w 0x8c40a587cc80db 0x2be3e58011003e 0x1f341b7860d06a9 0x149405783830282) (w 0xdec3ff850b034e 0x1eec008801f09e2 0x30c4bc87cb00d2 0x1c4403688a30f92))) (q (q (w 0x169a036c03f0eb6 0x2be30b8259112e 0xe3c1a1887b1605 0x4400f8c27148a) (w 0x1e4407484f10a02 0x1a43dd803f00da 0x1e441b287ac8297 0x1c02118c0c300da)) (q (w 0x1404008801f0296 0x9b43e6414b807e 0x142c0d38525015e 0xcf43e588a30ffe) (w 0x8c43cf81410296 0x13c41bd8b3d0826 0x1f243d68011003e 0x207436e87f90e9e)))) (q (q (q (w 0x185435288a70e42 0x25e401f875b0e22 0x1e4403487bb01d2 0x1a4a01fc0c300da) (w 0x229c42887f90d6a 0x1e541df878e80db 0x30e5928010815f 0xa24168403f807e)) (q (w 0x36820a5c03f0392 0xd8a118c03f1a9e 0x1f34136c7cb064a 0x7121a1c7ad0563) (w 0x321aac03f0342 0x177c3278437182e 0x4400f803f09fa 0x15a434843658192))) (q (q (w 0x1eb44bc8a090256 0x7c0a5836f8e32 0x308c1b743758022 0x23421b7c011003e) (w 0x2aa46ee4383807e 0x1a40cf81bf1832 0xe3e008801f007e 0x179c0b082310685)) (q (w 0xfc4bc861706ea 0xe0c1a143758f3e 0xdd41b785e70066 0x32401f89790f3e) (w 0x34ac0d38ddc8687 0x21ec1b286150d4a 0x7c0a587910346 0x52e03487bb0022)))))) (q (q (q (q (q (w 0x1fe429285d915fd 0x8c42fe87cd1496 0x52c2f381611a9e 0x185c14e87ad0f3e) (w 0x11642f2414b807e 0x245c2b584c70982 0x1d41048b17119e 0x7c01f806909fa)) (q (w 0x8c606481a50022 0x9aa1b2cb550021 0x9c411a8be71616 0x62430d81a703b6) (w 0x30cc69589c90d66 0xd943c8887b0132 0x185432386bf0d4a 0x1f2c3d6879f103a))) (q (q (w 0x4400f823f0462 0x8841a180690f76 0x8c6064814b034a 0x2f041a1c5d90aad) (w 0xe0c30d87cd1496 0x185432386a50c92 0x1f2c3c880e9103a 0xcc1b287ad0f3e)) (q (w 0xfc0a582310bce 0x1eec0648011003e 0x7a019c38f00d2 0x3020a5c011081e) (w 0x306008801f05e6 0x22400682931665 0x3040d28cbd05e6 0x30601f8011003e)))) (q (q (q (w 0x34344c180ef0295 0x306008801f0182 0x1ba44f281b51661 0x1234213861b0596) (w 0x2cf413b86470d4a 0x1a7c40e861502ea 0x21ec19282e506f6 0x1e7c3e487d10f22)) (q (w 0x7c01f80c10f5a 0x1eec06484b10022 0x153a0a5c03300d2 0x12a454a85fd081a) (w 0x185c0d088d31a9e 0x47a0bac03f0022 0xdc179800d018a 0x5d40b181a51832))) (q (q (w 0x25fc0c489790916 0x3043e482e5061a 0x4400f803f0296 0x1a43dd80c90962) (w 0x377c0a340c18066 0x1eec30b8c451166 0x333c450414780d2 0x51c11a87cd001a)) (q (w 0x34342a981a50326 0x1dfc06986dd0e22 0xdec186881d0eb6 0x1e7c3e487d10a5a) (w 0x12c4008801f0f5a 0x13fc41b80690f76 0x32401f80330182 0x51e75881468297))))) (q (q (q (q (w 0x1f3445081a71849 0x7c2e58289028e 0xdec01f84ff0022 0x235a0a3c0690f76) (w 0x2dd45e683bd07aa 0x384073848d0922 0x104c59e846502fa 0x1b743788711028e)) (q (w 0x1f2c1bd881d0eb6 0x1eec0a587d10f92 0x51e01980690182 0x172a04cc0990f75) (w 0x1a7c59e826f0826 0x1f241bd887b1866 0x1eec01f81470f22 0x32406084ff00d2))) (q (q (w 0x22d463a41478066 0x20dc40c800d010e 0x4400f803f135a 0x32406084ff0297) (w 0xc320b1c1470066 0x5d63e487911866 0x1eec258803f02c6 0x58e01980c900d2)) (q (w 0x1d2a0a5c14b0191 0x2804062861109aa 0x234c2ff89870b9a 0x222459e848b0826) (w 0x1e443d68c33064a 0xdec3fc874f0296 0x6244bc879f0f92 0x30427f814702c6)))) (q (q (q (w 0x1a430b87bb0066 0xce064803f0022 0x2f8400680ef1029 0x7c01f82911342) (w 0x2c32060c0c90022 0x30404c41479b6a 0x7a04cc0690066 0x1a43dd801102de)) (q (w 0x33f43bd8be28297 0x8146df8e170112 0x324008801f007e 0xdcc702823882c7) (w 0x52c1d1811b0916 0xfc04c87911866 0x1eec0648011003e 0x5d403480330182))) (q (q (w 0x1eec06484b1007e 0x26603480330182 0xc742e6897b09a1 0x1f2c21b85c71c72) (w 0x345f3877b140a 0x3064605888316c6 0x1a430b81a5037e 0x25e40a0835502c6)) (q (w 0xcc01f80c90132 0x172a034c011003e 0x1dec28b843709fe 0x69460c8c0b001a) (w 0x5040b1835500d2 0xfc019809912f2 0x30c0648011003e 0x7e5958d2a8023)))))))) (q (q (q (q (q (q (w 0xce27d863f0e19 0x93201fc63f1dd5 0x2b3a034c24f15a2 0x191c0c1809980ee) (w 0x30e17680c1903a 0x1f44064c3610f21 0x185435f87ad0f3e 0x8b40ac40c38186)) (q (w 0x12fc1da81d50d4e 0x1f4420d81350b0e 0x2c3dd87bf0f3e 0x21442c785050186) (w 0x46e7768875111a 0x52e3c382ed0bd1 0x13dc35341598236 0x1bdc073863f0e1a))) (q (q (w 0x106c38787290b0e 0x2c3dd879f0fa2 0x3bb4446850502b2 0x1e1c40e86f10c8e) (w 0x52a08dc7bf0236 0x2a8c16540c38186 0x21ec31a8325163a 0x296c574807b0f5a)) (q (w 0x1a9409a879101d2 0x3bb4446870f0c2a 0x1eec40e86f10c8e 0xc942cd414b8016) (w 0x52c0e487fb04aa 0x56609a8505047e 0x10e44e98bc91201 0x1abc4f2826f03de)))) (q (q (q (w 0x13f43d6832502c7 0x5643c383f10f96 0x1e7c09a8eed10a2 0x46c061800b0f76) (w 0xc94420411b8f7e 0x3a401187ba82b3 0x2e4080416f81a6 0x47e08f8119006a)) (q (w 0x5d62f480c10f0d 0x17a20eac1350181 0x7543c34205826a 0x7563cf87bf040a) (w 0x3c1a102cdad0c71 0x2a04312807b04d2 0x210434d832101ca 0x21ec3e887cd04f2))) (q (q (w 0x46c3cf81350f22 0x1f320eac7bf03aa 0x34c41142318236 0x1e1c042822f049a) (w 0xd3c4c6826f19e2 0x1854406868d0696 0x34c4f88b3c846b 0x2ec279808d1622)) (q (w 0x16e2046c00b0f76 0x39c17c863f1b72 0x994117866b0496 0x8d40468787010a) (w 0x1a3435f87bb0a0a 0x2360058615101a 0x2343c880e90275 0x12fc2c386f7076a))))) (q (q (q (q (w 0x1bc437e88dd0e1e 0x20747768a1d101a 0x1efc176841b0c2a 0x2c3dd811b0f3e) (w 0x2363d6823103aa 0x210a0eac3250c4d 0x2f244e3423189fa 0x69c0f78aa913a6)) (q (w 0x1854346824d0496 0x1f343c38265010a 0x8e600584fd0462 0x161c3c380990099) (w 0x1eec3e583b907e2 0x207437e81350016 0x23408d879f0472 0x52a026c7bf0186))) (q (q (w 0x1e44074879f0e52 0x2c30a880d0f76 0x1efc061804d0a0a 0x90c4f2404d8f5a) (w 0x33dc77a860e811b 0x97419285cf166a 0x1afc0428acb04c2 0x1fe43a786150d1a)) (q (w 0xc940468a6e8133 0x308c3c380990306 0x1854406879f0fa2 0x802046c58f0aaa) (w 0x21d40f440c397b6 0x46e35b8445073a 0x46a04cc0990bd1 0x2c1c35c87e9024e)))) (q (q (q (w 0xc942e7815906c2 0x1e7c3e8879110f6 0x23602684b1011a 0x23408dc01112bd) (w 0xc7c1348146811b 0x6e4708414b8642 0x99c1348f0a82b3 0x2ce211ccf051006)) (q (w 0x28240738d9f05d2 0x2144f185e915ea 0x308c43d8a088487 0x1eec19282430f0e) (w 0x1e7c046804d031e 0x8643c3418f8fa2 0x8e2118c7cd0462 0x1f34118879102de))) (q (q (w 0x236046879f031e 0x1eb20bbc0e902ed 0x11cc580408d811a 0x4427e8867085e) (w 0x13541928ae0831f 0x119c24689f08463 0x4b42668413167a 0x191c11781210262)) (q (w 0xa26008881d0de2 0xd442f782750b01 0x8d4182822d127a 0x183c1ef828902f2) (w 0x8c419285cf19ee 0x1ad43a1874f0c92 0x308c3c387f90c2a 0x1eec02685050b1e)))))) (q (q (q (q (w 0x23400587d10f3e 0x2a0c1c88a72845b 0x32118c97909aa 0x9d60e488190bee) (w 0xa2409084071465 0x207436e8647045e 0x117c2f942898022 0x13dc0dc85b90a66)) (q (w 0xd44385867905f2 0x38407382350c7a 0x9340fb828902f2 0x1e1c04282650496) (w 0x1a341188c2f04ea 0x1d6c30a86b50e6e 0xaec11687cd0ff2 0x1eec02685550a0a))) (q (q (w 0x25e43e8879f1ab6 0x7de008808d0016 0x1e4443d80e915cd 0x1e7c3dd81f7045b) (w 0x22e20fbc08d0016 0x138c44584c310a6 0x393a118c97909aa 0x2eb401a8a5718e6)) (q (w 0xe24462423589fa 0x8d40c78371151e 0xd427e883d148a 0x30bc491800d12be) (w 0x356c0c4804d0462 0x23400589790f3e 0x2363d6801103ee 0x13543cf81090fa1)))) (q (q (q (w 0x7de23e82d48213 0x76c00c80db0371 0x237c098812d1056 0x2640ba808513c6) (w 0x185434682bb0a0a 0xecc0a782588133 0x4841b981f70996 0x1e1c0608e090392)) (q (w 0x140c2c787d10132 0x207436e804d0212 0xe32060c011011a 0x2643c38e09133a) (w 0x140c2c780c10fa2 0x231a04cc08d0f3e 0x2641b5836d1456 0x4240468503009a))) (q (q (w 0x7d413540998022 0x23e45ec81df05b2 0x9e47828325153a 0x2d2c2c787a70f32) (w 0x26404687f90d6a 0x304064879e8183 0x26604c87f90d6a 0x1e1c060c2190f99)) (q (w 0x26404685030176 0x1e640fe87de8177 0x367c2f48b0c8193 0x3940ed86390ce2) (w 0x1f945d38321063e 0x81c5bb8625162a 0x190c3fc86b50f2e 0xdb8eb6))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,103375628089504463476408327),(2,220453289410566),(5,1761313),(7,136901748514982),(8,223),(15,47832514355238),(16,508942495175147534),(17,1058472920454709362),(18,8783060804373066053655636757192722),(20,32039854976035745423245318),(23,224854087524367),(24,8117490733720645378202),(25,4206335084793312657414),(29,1058472369222705325),(30,131957100593194),(31,4169342507558486753286),(38,1117019715812196538),(39,67103463626397585247453299),(40,74962256289190363632361504),(43,118211594469526),(45,517972787932028935),(46,8855495628299160346738),(47,1950094376000938016),(48,58830448975883),(49,1581239),(52,747788327911460495553596801038),(53,4126059831970073725397927969633190445918314540),(54,34760528316430630261211168),(56,8539508527287539113596986302324758),(57,1017931725836279922),(58,1058470170803470504),(62,1396163716932059174),(65,11437499287489785290790),(70,1117021915707867322),(74,27505460707176517778759686),(76,614091105789440953202309079072),(77,1360118426701742121),(79,59379802447931),(86,16174817313),(87,8634058111278113284150),(93,614088082036018855632995622944),(96,131945757794336),(97,32038231518424478720802822),(100,74962256307206969017434177),(102,1121523314097201198),(103,1035930730847658157),(104,67103463585864089290883211),(106,106115422855214),(107,6644457523),(109,2765619107595286248146362614999113746426060832),(110,886458763679773548573985464342),(113,11437373171306787553299),(118,25993897478173524536410118),(120,102815948431406),(121,824242854582960266),(127,508965585724825647),(130,851282596436689011),(131,66528171884636),(133,102816485187731),(135,8117432186925086769185),(136,11409645614),(137,30829305680793252013359110),(138,1053944570607689742),(139,1121528812796190873),(141,16644964544),(143,65289890416013110794199188),(145,113648177709826069652488308),(149,9150449853955188408377),(155,27202970889757340920266758),(157,34759015656392787813941270),(158,3991988576910657747944928656694332966159073286),(163,6287799533827022899667315317899304),(164,8670956121169920614514),(165,421968912396370886847162479324087259111470),(166,34456525938062699905761286),(169,14020070494798304485403),(170,544998784414605372),(172,50184320121860138040179832348880232454),(173,8080642290365123182706),(174,8744743097464490475634),(175,995408228329308296),(176,9445854491254625575026),(177,3501536899980256258043173314592714189831626778),(179,9150639029330808291442),(180,12953329723),(183,1058472913675935767),(184,86446866914381592246206496),(187,127243907144467899847548983),(197,4132358931477682290728),(199,71032915284526946693070962),(200,129205166784558),(202,109416789487935323655462954),(206,222104838832168),(213,31131758528153741401669642),(224,117279825469317511861731360),(226,6899870505871676227698),(231,35737349513248),(232,32038452901873012317683722),(233,6368939076971017257972522568499240),(234,96722588789153246367670304),(235,1035946122064060530),(240,1441187618846343197),(242,1612345298024603689),(244,940871004106088858559850184732),(245,136355549880457),(254,74962034730069013874352183),(255,17531121683048928624328710),(258,2029376059480614297610),(259,9150666030035837517881),(266,108207531613431964069847110),(268,62126769430560),(269,579423041849184350846082965619),(271,15705055407),(275,7342497225312351914061631659786246),(277,8855495628299160141870),(278,9150449851751669096507),(279,157233317101590),(283,986406527639314546),(284,4169256927073422016534),(285,3837386685925720252463),(286,1504261105521393678),(289,475405548301655603884348268576),(291,4243016879570935824406),(292,11142342363015744405542),(301,11745247375),(309,4132304886632685076520),(310,70726588179505981302464544),(318,842273747645841542),(322,108203325485551235583762519),(323,140753663525076),(326,102816485367922),(328,102816619585650),(330,102816350888050),(331,1121520566727778418),(332,544750443698991235197847158899),(333,1103484175300837491),(340,113652235457531251960594505),(342,93469629595694),(343,111834161457776018038775858),(344,72544182793598878362329120),(345,121508719665298),(347,57495885442121480643095490468843241478),(348,17833574512392270791196678),(354,126449743486998),(359,559614792110191595643278082162),(370,12214525975),(371,702628070041542716),(373,166029410254886),(374,14631256091),(377,15772016779),(378,36270136028414079079350296),(381,2454456319080673122457855635636230),(382,91276150149420264703877134),(384,8783244019498880289936320820887575),(387,481918149437284378),(390,4206321569051258912790),(403,846779546564911218),(404,1711431637256331309),(405,30239724142617),(414,767579347320991777959719657505),(415,128657491460122),(416,3357699280217553043471),(417,2434171436923296900330440819662900),(425,1441187618913452064),(427,1441187618644951072),(428,93700901469985510829514802),(431,981886985562406939),(433,36271980955053267146473504),(436,222656742391880),(443,13355960685452451438683),(444,13208332681419567013961),(451,999917328266371207),(457,517946946456313882),(469,6198826668279202939014),(471,1080993118353334442),(479,63229099991127),(486,792356586586645258786186911776),(487,8634076146023963771018),(491,16174817440),(492,102814740209757),(494,1630361895557537869),(504,7084031659498214383642),(528,1080992557389242415),(535,120410819158130),(536,120410953375858),(539,120410684416114),(540,8338910223695174844530),(541,8670987648018525937810),(548,842266599142613106),(550,134704335847539),(553,1035946121862733938),(554,517972787999858726),(555,136905372786803),(561,1117016964952383602),(562,1540287703315832914),(566,960732746783178471124440047654),(568,136905372786903),(569,1058472916428152946),(570,968391028141899890),(571,1058472920454586482),(572,166029477404714),(573,1153054011530428621),(575,8634112156672665083962),(578,8634112154473641828406),(587,91277847448039477437923375),(588,15053083657681976754216),(590,9482743470853809397874),(592,14905446625006609326090),(597,136354006221005),(598,74962256307210263055564860),(599,8855473083357954695207),(605,986406525491798130),(612,8634076146574324023435),(623,869297544567668850),(624,58829979705429),(629,986407080079573106),(631,1918673077040220094479),(638,129208120270962),(640,15436898419),(641,15705333875),(651,71031291772857637833588850),(654,886401642377635721902182293551),(655,869297544567799922),(657,8486321959278500765718),(663,13208413748962376736809),(667,36271648864101102147436584),(668,2213875031462885253146),(675,100948663637102303664816142),(676,1058472920589369458),(683,297139765530791377438882824240),(690,13356523701934580719690),(696,71032730830600308289519770),(697,1080966169512763424),(708,4464621020979015458849),(714,4464630028179209642009),(715,1657386792527921200),(716,1657386792527724592),(718,8338910223695779127410),(719,132506722214093),(725,950359589014364275),(734,134705409581170),(736,124808731189362),(737,10403012654),(739,134154512908402),(740,1121499123834781831),(741,124258908258418),(749,136905641074802),(750,517976086736068650),(751,9150643533480057020530),(753,4464621008333423632416),(756,3154378778),(758,1693419988130267224),(759,1693419988130267192),(760,1693419988130136120),(763,837770147146129523),(765,8855473083357954695210),(772,4243161012352003268634),(773,71031476294353117611524250),(774,8892317028064202793099),(775,208914994790460),(776,208914994659388),(777,208914457788476),(778,432),(782,8486367065094702358570),(783,9187464955233519591538),(784,10134544430),(785,544997684231733304),(786,544971292731113504),(787,96722588789153246367678496),(792,213856219643910),(793,1666398390298755122),(795,218254266155014),(796,213308745809960),(797,34456525915544702910005266),(798,222652312666118),(799,224851335921670),(800,224853617901608),(801,3449143),(802,765690009562390577),(803,3514655),(804,3547451),(805,4169446096402129764412),(807,1058470171944280203),(811,127004733890631),(814,1581110),(817,74961739744345654419316850),(819,2398324453952643661847),(820,282281158557949450902709796903),(821,11806425149670160793647),(822,105557076099114),(823,3187043),(824,3186983),(825,9150580471538992431218),(826,3186987),(829,12618090917005437362198),(832,504449343190302792),(833,77380440032892491400659058),(836,1734183115005916004366),(837,127008760848519),(838,3547439),(839,9150666051479267565703),(840,9150404801458388541468),(842,3186995),(847,30790016974870),(849,1292580925502537766),(850,3547447),(852,3383611),(853,9187437903399454187670),(855,1414180315135959090),(856,13208332681418425950255),(857,1441187618846343216),(860,36574286156377732552253472),(863,3547457),(864,999917878962176135),(867,8670969634721743126733),(869,1288149344155197472),(870,126455515504777),(872,3318099),(874,8634076146022420430995),(877,3481935),(878,3514703),(879,105558485549103),(880,6936682921528952782988),(882,3187027),(886,3449175),(887,63779258458189),(888,3514711),(891,190221619183627),(892,284757040001714394091854381062),(894,3514715),(895,3431499767861029175324),(896,1080993118353318063),(897,71032730817071915745009831),(898,34456525915544701768908806),(899,409875400350056518),(900,481941791085092944),(903,12766687287315840819219),(904,3449191),(905,986394433817034909),(906,8670811987840976789619),(910,15053047625036465766440),(912,3416427),(913,50032745381907),(915,70730351788229414482444444),(918,17531416866987303042629638),(921,157236269940747),(922,445706776931594768344413257864),(923,3449203),(924,1121506818402730132),(926,36272091640008665385730100),(928,4464634545524142047297),(931,2147696662),(934,10470228001),(937,1418666320362446862),(938,35738154827808),(939,11409670190),(941,420),(942,424),(943,517970588104065111),(944,172627285393437),(946,1116998272919207993),(949,981884784526180375),(955,1121502422638174368),(956,127005338443918),(957,842271545871089778),(958,981890282352754721),(961,83566574960666),(966,117659959230487),(980,1035945574924869696),(986,70730646814484620961644594),(988,981902378725490711),(999,1080969476167819296),(1006,916150591327488634579128811570),(1008,14832836817),(1009,36573216069578322816008206),(1010,2398342472750273396758),(1011,136354877808745),(1013,708129208706739472801042989074),(1014,1010262439420710375717817466898),(1016,1058473471284658290),(1017,119311441690777),(1018,13872496542763753201752),(1019,1035947773545725979),(1020,413),(1021,1499200),(1022,3481959),(1023,517972787932479526),(1025,2147663886),(1026,7708211985079540881192986732224610),(1029,100615582802034),(1030,3547423),(1031,1058448728514674830),(1032,11142297321521979711530),(1033,1085496715363328157),(1034,102816619348082),(1035,118209782341767),(1036,100617059246215),(1037,11806425149669892284448),(1038,428),(1039,47832447057946),(1040,114857398717870571533115451),(1042,886431263569140129518645469254),(1043,8154397733216500940936),(1045,11142315338119512449038),(1046,1040455773166362759),(1047,986406529451376754),(1048,282266651374322594358569009170),(1049,11437526296992653131814),(1051,1017933924591100018),(1058,842273747042017394),(1059,93693927983656080322551830),(1060,8486484158686758821927),(1062,1058472919313989746),(1063,1017928977057505394),(1066,102814874558598),(1067,3099395317540793450536),(1069,986407080079966322),(1070,3481903),(1071,481917599413059631),(1072,1445703312900284454),(1073,6369280797389296321101713841291323),(1074,1017933926738837618),(1075,8338928240844812271730),(1076,11677204506),(1077,16711925953),(1078,463901001343385614),(1079,463901001410535438),(1080,284758549830683712087677796358),(1082,3416445),(1085,136352328237113),(1087,8634062633022300176498),(1088,842267148361449518),(1091,6287836686234260446678971253407754),(1092,48384350666807),(1094,3416411),(1095,1058472920119394418),(1096,333304858486767638),(1100,1085494517078286505),(1101,66528238829624),(1103,4362469405),(1104,13208413754460270542886),(1105,128658296430691),(1107,416),(1108,14631010331),(1109,124259646742642),(1112,6369444173129812637842476311650351),(1115,124259109585010),(1117,102816619372691),(1119,3481969),(1121,14631010397),(1124,8670811988390598467730),(1125,11585037195888474431514),(1128,1121528814071767154),(1129,1153058408301502578),(1130,8486344547653704286322),(1132,1918659564040838266886),(1133,32340684347767820887670790),(1134,3416435),(1135,11142315338119445266446),(1136,1414163272303001611),(1137,1116976274834137143),(1138,824191721117319194),(1140,129207784136843),(1141,129207784038539),(1142,8191345281055680061587),(1143,3481963),(1144,8191340768108660023410),(1145,103915594293390),(1147,13355951674953587712047),(1148,481918149437308975),(1149,1049465169229766826),(1150,110514274640038),(1151,1711429987989159996),(1153,96722736381093845670412320),(1154,13577312603837364183087),(1155,12765664862997775097882),(1156,10552519497145680920598),(1157,111611974221965),(1159,8634112159971199967296),(1160,8486484121854327742506),(1161,1914056233065988110),(1162,17833685210871661313736710),(1164,136355885252797),(1166,842273747041992818),(1167,869297544030929050),(1168,106114147680413),(1169,8191345281052122964082),(1170,8338914727845095194738),(1171,999917328870744214),(1173,1017933926738862194),(1174,999919527894032538),(1176,47832447057934),(1177,1121520564580032626),(1178,124807925784691),(1179,100617461899411),(1180,7121285479051029528691),(1181,6899902034917157068915),(1182,66528171720760),(1183,50583642456090),(1184,134705007009907),(1185,47832447180832),(1186,8671010165468786425970),(1187,8633918497494601515146),(1189,1441187618644819997),(1190,130307833176253),(1191,1630365194696540234),(1192,136351656902706),(1193,136905372786896),(1194,846779544618819698),(1195,63779392733266),(1196,27506272503542194532073478),(1198,1098981675721973874),(1200,1117016964482875506),(1201,8671014676764995158130),(1202,8855491060922825105507),(1203,1099002568590942322),(1204,1080930438875078768),(1205,1099002566443196530),(1206,103366643867762),(1207,1085497818096238760),(1208,846779546565165170),(1209,102816619479154),(1210,1121523313761656947),(1212,12886179873),(1213,63779258589244),(1215,56630755123222),(1216,1121511768487010418),(1220,986406527370879090),(1221,16712081630),(1222,32989308665882),(1224,517946396431958042),(1226,17181450393),(1227,1053958323832209555),(1229,109413689245831),(1231,8338770595064497520754),(1232,986391134678147211),(1233,1288077325875019802),(1234,13208413754460270772294),(1235,14161469587),(1236,1153058409308422313),(1237,1121523315976364201),(1238,1121520564311597170),(1243,777497074875311477968066723887),(1245,986406526230118514),(1246,4966629390),(1247,77682154866345702977593458),(1248,34759827421229969580310534),(1249,75264118773201901591347400),(1250,8191340772507713495179),(1252,1396163716999209010),(1253,1062978719844090060),(1255,7464223873909382567510261274902572),(1256,1017933924859535474),(1257,1058472919582457970),(1258,8191345281054136230002),(1259,1612380482799722594),(1260,3394610782210772647950),(1261,7084391993651047055421),(1262,91276076326414622486913038),(1263,8523359628592948756595),(1264,26391433527334),(1265,3154378774),(1266,32989308600346),(1267,1117012564825235516),(1268,837770147750289523),(1269,224854490456104),(1270,50031738748950),(1271,8080642278820318175346),(1272,3210111812980367835146),(1275,131945757810735),(1276,1085496717980573866),(1277,35737886392352),(1278,186368428949510),(1279,67103463626397587461988467),(1281,8523395679382683443335),(1282,6936818041062914310258),(1283,6936818041063652671602),(1284,35738154893344),(1285,13355951674954057474095),(1287,1080993118353596618),(1288,851280397144834163),(1289,96218677207186),(1290,27506272508045244336586758),(1291,77380439992346897661976690),(1292,15975173128199684227086),(1293,1153027620029702304),(1295,140754200232053),(1296,8855495625552462184620),(1297,579423041849184339849221587059),(1298,1711431637659377756),(1299,6936818044912748806259),(1300,33853944816841031007174696),(1301,1085494518957662409),(1302,1666398390298886194),(1304,1414234190802993194),(1308,132506722107585),(1309,75262532168530987465097330),(1310,409860005374984217),(1312,183624683593798),(1313,1378133375638200343),(1314,1085496717980950733),(1315,1058473471284396146),(1317,16108044397),(1318,1630361895557636173),(1320,14020070494803673833564),(1321,58830449360938),(1322,94907798071182047094202418),(1323,1085494516071604377),(1325,1745010702),(1326,13208765039629923311714),(1327,127008761258150),(1328,126037084249175721389563930),(1329,8523395679932774531207),(1330,1747463180235702304),(1331,6899902032168378056819),(1332,981904029939548275),(1333,63779392602162),(1335,35738087718944),(1336,27506272508045244403736594),(1337,4464621023177971605563),(1338,1058452027854921882),(1339,202317723664461),(1340,842273745229897842),(1343,2213875032562933694490),(1344,50031738748942),(1345,121510733349021),(1346,128649035210778),(1347,16711688380),(1348,8560329705972183711912),(1349,7261682063566002567025611843829807),(1350,1540294300318351379),(1351,16174973137),(1352,136903762043084),(1353,1044962122311344342),(1354,136903761952921),(1356,136905372664009),(1357,136904768684225),(1358,1441187618846343200),(1359,508942495779250208),(1360,9150643533478043730034),(1362,8670956105778502656114),(1363,18438258805648117498970122),(1364,8671010163816297185394),(1369,98410049232918),(1370,972870438983245974),(1374,1693419988063158328),(1376,136905574121561),(1377,1067475172176052429),(1379,15503646766),(1382,517973337956999210),(1383,127005875363982),(1388,108203325485551235583762470),(1390,8191340768109532520602),(1391,1666395090622799925),(1393,1842034374364004401),(1394,1288077325875019790),(1396,157231907782663),(1397,343),(1398,517963990832963606),(1399,508942496047685664),(1400,287),(1401,3154329622),(1403,35738087784480),(1405,71032583247640519358505117),(1412,487304290122605574295806762269036482232358),(1415,67133519155187911042231414372339908647),(1416,517967839459205205),(1418,11806461178467179749408),(1422,35738154893360),(1423,62129588371516),(1424,10994750418568285085706),(1425,116009685147786),(1427,1085496717980688557),(1428,1058448728716075162),(1429,311),(1430,11677204502),(1431,986394433816969373),(1432,224854087524358),(1434,1441218405574549536),(1436,1747432393037717551),(1437,222657211752454),(1438,47834259308566),(1439,1819489987075645487),(1440,102816485294234),(1441,116004315774998),(1442,11745411207),(1444,1058449279075868826),(1446,1085494518957334697),(1447,11437499269896189689875),(1448,8670987648019666911370),(1453,8191345281056015335538),(1455,8338914727844826472562),(1456,8191340768109532520587),(1457,127005338452137),(1459,103366643802282),(1460,1288079523354746894),(1461,136903762042904),(1462,977399328853729337),(1464,9187397371002539376776),(1465,136904768684149),(1466,56630687907854),(1468,8523382168583801094294),(1470,183625354657799),(1471,98416425255046),(1473,824185123242246158),(1474,8486502191235264069766),(1475,1035948325248360595),(1483,8523413684433464967302),(1486,1612398074918617126),(1487,1040449725651321031),(1488,129204025663563),(1491,11437499272096421175334),(1492,8080516178031825715357),(1493,8855495625550381531290),(1494,127008760782983),(1499,13355960682153648021546),(1501,126456051392551),(1510,1504258906229702670),(1511,1058470171474722986),(1513,1540279456911474743),(1515,1657386792527921232),(1516,35738087735338),(1517,164378196393990),(1520,824256600088977543),(1522,8191340768108727459987),(1523,1040455773099180166),(1526,14020507366507517141052),(1529,28110587807869520008265734),(1532,968374537145409671),(1535,6346400623067902591112),(1539,761196308224721044),(1542,8670987648018593210506),(1544,16711688352),(1546,1121528814138876077),(1547,127008761045127),(1548,11745435783),(1550,96218677297287),(1551,96218677321863),(1553,15503646895),(1555,1085496717980590253),(1563,13577348635934797389872),(1568,1558304301117038618),(1569,136905372631213),(1570,8633913996644156039340),(1571,13355929156955920621615),(1573,1121523315976298665),(1576,168778524885032),(1580,136349643120727),(1581,7969808679346547925142),(1582,136353804386393),(1589,999914576467411037),(1590,1121502422637977753),(1591,544999334170386520),(1597,16175055041),(1604,1117012566838542363),(1605,136905372827856),(1611,9187455941986816770182),(1615,9482684926257677164683),(1617,1080993118353195178),(1618,12618554848791562485782),(1622,1153054011328569487),(1623,981870491076845706),(1624,129204361732262),(1628,118209782366361),(1632,842273747646120104),(1634,1116992770998689846),(1636,129205234262191),(1641,8670969634171383144587),(1658,16711688349),(1659,66528171753532),(1661,8191345281055344517259),(1662,986391134476779675),(1666,7626485627525553365355790273511464),(1667,11437499272096421175318),(1671,100617462005907),(1674,75264524655623515695136942),(1676,14630608971),(1683,183623408468015),(1684,1504258906229653551),(1685,1396163716999208998),(1686,6125438744705404038538038238920710),(1691,11806425149670160719904),(1692,166029477404710),(1696,16108069005),(1699,118207768879242),(1701,3506368),(1707,1441237647028060192),(1709,12886147105),(1714,222654258888719),(1715,1441187618913386528),(1716,1067467472507240590),(1722,13577884630816545112111),(1724,127005875183751),(1725,837770148085809267),(1735,129207784300683),(1737,11745468555),(1738,12953321533),(1740,100617059156103),(1741,12282355847),(1743,213858971246598),(1745,127008760971369),(1748,1085496717511073962),(1750,213858702778378),(1752,15052962048396000591900),(1753,176482018394126),(1757,508942495980576800),(1758,1010267275345448851108805279782),(1761,767614100285683728870908674075),(1762,12953542813),(1763,2176950012070290743302),(1766,213862125977699),(1772,11585037196439035723823),(1773,986392234793754779),(1776,100615582834826),(1779,7261399777570449922909246547361830),(1781,1288079525166833696),(1785,103916399558813),(1795,14314966166514163875880),(1801,12953551001),(1802,9445854496201757081752),(1804,157233317150742),(1808,1040455772226789511),(1814,1080983767806246939),(1817,1058470170803527819),(1821,1085496168560468137),(1823,2351296),(1826,761196308224655500),(1828,14905478146905801613352),(1832,16711688345),(1834,9150638968851158327395),(1837,136905372663977),(1845,105556270645270),(1846,864738960902316064),(1847,86447346507247450219020379),(1848,108203325476538536287461383),(1852,106115422855328),(1864,157240564908046),(1865,1153058409979445449),(1868,12765664863547799822362),(1869,15503581319),(1870,11437526317883373985814),(1873,1053937981793214605),(1882,1540297598853333017),(1888,936836693692047406),(1890,869297543829495962),(1898,1035927981531652239),(1901,34456525915544702910005271),(1903,34456636623030742931537938),(1910,3408064),(1912,1080983769819512859),(1920,846853145309220564801958363154),(1922,292766415063482400),(1923,1318502717786347765770225310580742),(1924,33853944816850376856051752),(1930,102816619602070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570354 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189413c814b1629 0x36c3c8887b0bc6 0x1ad432180c90f3e 0x26405d87f90eb6) (w 0x2af204cc08d0a0a 0x237c1a781a71b46 0x308c3c38085022a 0x1a343fc87430a06)) (q (w 0x8b43dd40bb8c2a 0x1f2c05d800b0f3e 0x23404c879f0fa2 0x217c3c340998f5a) (w 0xc8c53f81e08177 0x3263fc86b5024e 0x4449184c90019 0x2143a988ca81b7))) (q (q (w 0x1dfc0938c230f0e 0x34c0d386888213 0x14f41c289270a42 0x1e1c541808503f2) (w 0x1f2c0848c2301b6 0x13404684311406 0x36e008879f0132 0x1eec1928243158d)) (q (w 0x36e3cf87d101b6 0x46a084c0110c31 0x293437f40db81b6 0x12444b0861109e6) (w 0xa74151889b091a 0x97447c826f0cd2 0x237c1a6834f04c2 0x308c3c38085022a)))) (q (q (q (w 0x1d3c3dd82bb0a0a 0x2c30a868d0ff2 0x52e12d8ace822b 0x63477687210229) (w 0x12c406d879f0f96 0x1f440268099011a 0x456072818481b7 0x2bda0a7c9bb0f75)) (q (w 0x5d606d879f10f6 0xca42bd85cd0329 0x6bc6cf419583ea 0x65413586390a72) (w 0x163c19286b303b6 0x1c843fc874f0d6a 0x1a7c138826f1dda 0x1d6c3218d2b01d2))) (q (q (w 0x1e4400587bb0f3e 0xc33581b6832b 0x2b8c31c86e90ce2 0x1ad458e826704d2) (w 0xc9440e86f10ff2 0x9c469581950f9a 0x21ec3ad869f0c86 0x1e7c3e5879101d2)) (q (w 0x36c0ba800b0f76 0x23402684b10a0a 0xbc3a340038132 0x37c31f402f9006) (w 0x1eb2026c02f01ca 0x2a143df40038006 0x36e09089e48133 0x320bac1ef04a5))))) (q (q (q (q (w 0x158a0cacb87102e 0x8641fd878702ea 0xbbc784417580ee 0x29bc59a86110c1e) (w 0x1f442e78325153a 0x1fe435a874f0f3e 0x1eea0dbc58f0aaa 0x34143b6826f1972)) (q (w 0x111417482f103a6 0x1e443a1864904d2 0x18545378cf71412 0xc943a086b90ff2) (w 0x15cc2e78c6f0a4e 0x1e7c3e887c90f9a 0x6de0018555036e 0x7260fa857b0abd))) (q (q (w 0x77c526844110ad 0x33dc59a82a90652 0x1d3c38887211412 0x29bc4ab86b50e86) (w 0x1fe43ad8eed064a 0x1e7c3e887c90b9e 0xc0db88a30f96 0x786111826a836f)) (q (w 0x20ca0dbc1b70f59 0x3a43f241ad835a 0xc320fac87b0f22 0x53a0fbcb7502fe) (w 0x3c1a0a7c0d301d2 0x3c1403d826904ce 0x8c64d18790845b 0x188a11ac9fd0849)))) (q (q (q (w 0x12ec6cc42438916 0x226044878684a7 0x2a744f282ef03a1 0x1ec3cf832514de) (w 0x1ad459a85550bd2 0x1f4417681830ff2 0x1c120e8c81d0c8e 0x34ac4e48133036a)) (q (w 0x1e743c4812b1346 0x4ae0db80030f42 0x1c8c25f84d70469 0x1bf403d83b91882) (w 0x207432381830026 0x1e8c17682358e8e 0x116c0db81d10f3a 0xc9417688e483a3))) (q (q (w 0x3b7c164425b8f3e 0x6b431c426b9d3a 0x9ac0728dad0e0a 0xf320d6c133025e) (w 0x1e3a13ac35f026a 0x263453f80a30fd6 0x1d9408182750e8e 0x116c0e88325153a)) (q (w 0x1fe435a881d0c8e 0x2cd409541d184b6 0x9d4118412b8f4e 0x190c0e887bb0256) (w 0x20743ad86b50c8e 0x702095c25b0ff2 0x18c409b84d50662 0x12405080e7099e)))))) (q (q (q (q (q (w 0x12c40fb830d0766 0x4843fc874f0d6a 0x2cfc53241c18022 0x2cd403c8d650c62) (w 0xa20e8c7f90d6a 0x2f3420183d50092 0x138c1e481668053 0x28220b3c785001a)) (q (w 0x3ec0b3876d05e2 0x26ec4178b5b01ee 0x44090843113de 0x59e073802881ef) (w 0x6720fbc30d0f91 0x1a5c1408bd90446 0x7dc07380050c7a 0x28241748a6f03be))) (q (q (w 0x4c425882bb064a 0x3dc3e887bb025a 0x6dc0018325024e 0x20c2002c79f0256) (w 0x27940ef82e90146 0x29bc5048747131a 0x1419282bb0fa2 0x26ea002c1b70f3e)) (q (w 0x1a4409081491a8e 0x24940648a7f09fe 0x3de1928a090f22 0x1eea0a4c0e90619) (w 0x28243b280f703ea 0x4ac002879f064a 0x163d68003036e 0x1c3c33d80e7056d)))) (q (q (q (w 0x1b74323875f06f6 0x3de40e86fd0de2 0x4ae25e8ba10c25 0x1ec4bf849112b1) (w 0x12fc5ba817d0102 0x29c20dbc00b0f76 0x12cc2328b3d0922 0x1c3c26c84d7036e)) (q (w 0x207437e86470de2 0x7d600587bb06f6 0x7bc0fa812b0131 0x1d3c3df832513ca) (w 0x4ae40e86fd0ff2 0x31041dc8a41036d 0x6de00587bb06f6 0x22820fbc077030d))) (q (q (w 0x11740c38959002a 0x30da13ac45f0922 0x1fd43118605069e 0xc09587c88503) (w 0x1417687d10f3e 0x1eec24885888257 0x4f45e642898016 0x25fc1dd817d01ce)) (q (w 0x207437e86dd036e 0x1eec20e875b0e22 0x29dc1dd82750016 0x1fe4397800b0f76) (w 0x1d6c38885270c8e 0x207437e84bd127e 0x1bfc2228280827b 0x1cbc1448a7714e6))))) (q (q (q (q (w 0x9d629387f90e86 0x124424683d50d01 0x9d44bf8bcd16ea 0x207436e800b0f76) (w 0x12c40c6817902f6 0x2702140c7d10f92 0x2ba4235807b0922 0xa261bd818712fe)) (q (w 0xecc2ac856d0f95 0x15d4144817d16ea 0x173c67b860f07be 0x1d3c00587bb0a02) (w 0x207437886470ff2 0x1fb2144c1ef0f92 0x11ac03d80ab0c7e 0x1bc4323818715d2))) (q (q (w 0x102c2ad8378830f 0x18fc36986e30782 0x2f345ba83d50096 0x61c0be80e701c2) (w 0x1eec1bd82750512 0x207436e818d0016 0x26343e4875b0e22 0x1f44140832513ca)) (q (w 0x1409584b10f3e 0x1bb478040038006 0x2cc401486e90db2 0xdec0bc817b025a) (w 0x1eb2002c00b0f76 0x26a44b740038006 0x13f423d85491396 0x8b2014c62902c2)))) (q (q (q (w 0x9a41ab404b8102 0x20408a40e185ba 0x456008898a81cf 0x311207cc0f908a5) (w 0xc0454e412b9b26 0x2a0435a807b1b5a 0x1e443fc861513da 0x96c3cf87bf05da)) (q (w 0x5e650784ce82c3 0x340e6899b1099 0x20dc4d680750792 0x3420bec4fd1356) (w 0x270a068c011027e 0xb4a0e6c0110852 0x2e1420985b904de 0x1d6c39b880301a6))) (q (q (w 0xdcc42d425b8022 0x34c07d8c971122 0x134c4dd892d0766 0x1f3207dc0110862) (w 0x1fe435a845703aa 0x19120eac79f0006 0x1dc53785dd03de 0x193c3e588a304b6)) (q (w 0x8643c38195102e 0x14040b081150f9a 0xc0ea87c90f3e 0x143c2c983fc832b) (w 0x17dc26981a70766 0x193c6cd800d134e 0x14a437f425b8022 0x23fc28583b71622))))))) (q (q (q (q (q (q (w 0x96c3e588a30aca 0x29bc4728121024e 0x1f3410c8787064a 0x6543dd837b022a) (w 0x3bb436e87110e42 0x1fe43a7881d0eb6 0x12c40ea87c90a02 0x6563cf800302c2)) (q (w 0x1cf437f82a30ec1 0x7562238409080e 0x7540a589050f0d 0x13542e68863086e) (w 0x21d445f88ff0c1e 0x1ad435b86bb0d52 0x1f3452583250c4e 0x179c0be87cb022a))) (q (q (w 0x52e008879f0962 0x320eac1150005 0x94e07c8253046e 0x21407d8db31a6d) (w 0x3e419282530f0e 0x3ee3e6814b0f3e 0x71c00682f304d9 0x34c3c3882505aa)) (q (w 0x1d6c18682190e22 0x1f3407d87bb06f6 0x6540a587c903aa 0x12c400185e70f3e) (w 0x7e45ec40fb82c2 0x8b459881828297 0x65640e864701ce 0x2422089c1dd0225)))) (q (q (q (w 0x75640e864719ea 0x1e1a116c2ed0e8d 0x5bc3658253843e 0x1e7c116881d0c8e) (w 0x16da116c0630f22 0x2dac2418413143e 0x34c315875b0e6e 0x3a406c87bb0022)) (q (w 0x1e7c116827903aa 0x4b400a82fa83ab 0x1d1c70c82cd1912 0x190c40e86471006) (w 0x87a12dc2790eb6 0x37ac3c382010aaa 0xe4c112881d0c8e 0x2a0402186370cfa))) (q (q (w 0x4d44c880df01ca 0x8b4282825b0f7e 0x75632e879f03aa 0x1f2a116c0110d8d) (w 0x1fcc116821f0176 0x1dfc24189271506 0x9e431987610826 0x34c07487bb0022)) (q (w 0x4b417d40bb8f3e 0x39c05d87471c32 0x254432387370c92 0x9e440e875b0c2a) (w 0x141403187d10f3e 0x10a45cf40bb83aa 0x96e0088483090e 0x4840b7821f10d1))))) (q (q (q (q (w 0x1eec05d81d51376 0x32134c0d301d2 0x13f4327868f093a 0x4463d8619043e) (w 0x9a405d8b2d03aa 0x4b408982cc8177 0x2ea089c2791a0e 0x311a05dc01110d6)) (q (w 0x1e420eac79f1496 0xdc205dc0630176 0x1fcc12d42698722 0x9d6255854884db) (w 0x92a140c4a51535 0x92e30a868d0572 0x9061208a3106b5 0x92c27b82a70b69))) (q (q (w 0x2cc438682411056 0x192404181af0352 0x4b432187370d1a 0x1d6c30a869f02f6) (w 0x624282827915e6 0x1eec031879101d2 0x92e3cf80bb0016 0x20c144c1a714a9)) (q (w 0x1d6c30a86430c92 0x18c3c8818904f2 0x1e7c149c00b0f76 0x92e12587870176) (w 0x7c431e870d161d 0x2384181812d1662 0x1cdc13c83931bb2 0x6bc30a86490eb6)))) (q (q (q (w 0x91c0bd82fc8547 0x1a340c482410546 0x3a434f86150c92 0x1d6c321808304f2) (w 0x18c3c8800b0f76 0x1c3427c81d48483 0x5ec46f81af1662 0x1c8430a868d0f96)) (q (w 0x1eec0748af3114e 0x1e1c12585050016 0x75603180bb0f22 0xb320bcc01102f1) (w 0xdc452f81a713ba 0x4840bd81790786 0x1a343ad864301d2 0x91e00587bb0c2a))) (q (q (w 0x9bc2e58b230239 0x297c01c81a7059a 0xf241e1894506e2 0x91c11742a389fa) (w 0x191c27e878701d2 0x1e4400587bb103a 0x92c0ea80bb031e 0xbb411741d580c6)) (q (w 0x1e44074881d0c8e 0x2ec00587bb00c6 0xb320eac1d50f0e 0x19243ad86430512) (w 0x87c0ea42478c2a 0x2f4c08c8c5c8513 0x223c20980b90166 0x1bc432182cd04de)))))) (q (q (q (q (q (w 0x340d3881d0eb6 0x363c13a868f1552 0x75414484fd10d6 0x18c3c880e90312) (w 0x92c05d800b0f76 0x1e7c0088c7b0022 0x9040d880828167 0x18c00587bb0f22)) (q (w 0x2ee21087868173 0x466131825f1229 0x2ee10f80bb0cb9 0x16e42da84430845) (w 0x87e05987c883ab 0x6d440180171141 0x5e3ad871101ca 0x7bc18181971b29))) (q (q (w 0x9e4093877f1946 0xec28080630f22 0x95201dc6150c92 0x18c492882f0ace) (w 0x65c0a487ba832f 0x1c3427d850d034e 0x1f443f380171662 0x1d6c388803b10d6)) (q (w 0x18c3c887cd05da 0x48405d85550166 0xee008821f026a 0x37c02182250185) (w 0x4e00983931322 0x10c42798a5d0911 0x21ac00987d1124a 0x1c4406987bb0306)))) (q (q (q (w 0x1d6c3a380e90c8e 0x1e443e487cd103a 0x8fc2aa80b300c6 0x10e008803b0176) (w 0x191c0c180130f21 0x1554031881d0e8e 0x4e01d823f0176 0x1c3412c84fb13ad)) (q (w 0x1d6c3888733009a 0x2074323818300ee 0x1efc3f380630f22 0x4c43587c90f9a) (w 0x2ec2aa80b30086 0xd6a009c0110076 0x1dac0f78199075e 0x4d442482cd1b86))) (q (q (w 0x1d6c321878700c6 0x2cc28086150d1a 0x464408403b84f2 0x53c4f1404385fe) (w 0x1494140404d8242 0x13ec16d850d1912 0x98c38682c71b8e 0x21bc59882ff03e2)) (q (w 0x3943dc876b10da 0x1d6c388864302fe 0x18c05988490fee 0x1fc02140c3826a) (w 0x21240618803059a 0x4d409887f71de2 0x1a343ad864300c6 0x2482021c0b30c2a))))) (q (q (q (q (w 0x7bc2b887f3156a 0x49c01d8dc30efe 0x185434680bb0242 0x1db4069850102d2) (w 0x1eec13c852301b2 0x18c3c38bbb0106 0x44059875b0c86 0xee00987870bd2)) (q (w 0x17a42aa804d0085 0x4c3c380bb0076 0x2e2009c0630f22 0xee14987871656) (w 0x10e1bd8187048d 0x1360d8884710d9 0x9e405c82470f0d 0x141bd8e708173))) (q (q (w 0x12c42aa800b0f76 0x207407480428187 0x62443587d10186 0x1f2425887910f76) (w 0x18c005875b0e22 0x5ec02640438022 0x13600587bb01d2 0xec021878715e6)) (q (w 0x1f243e6875b0c86 0x1eec07480b30176 0x18c00987910016 0x3a40c480b88077) (w 0x1d6c32187910f76 0x10e03180130016 0x95c0f78d9513c9 0x245205cc0770312)))) (q (q (q (w 0x278401981f103ca 0x1e408c82770596 0x1e1c2918bbb00fe 0x296c32187110172) (w 0x1f34176875b0086 0x2ec2aa803b0f92 0x2c3dd80e90166 0x4e03180130f22)) (q (w 0x4c01dc01118f5 0x1eec0748af28027 0x21c2021c7910016 0x190c40182cd00fe) (w 0x53416540b38eb6 0x1040d8807f059a 0x88c1318c508083 0x29c436886f0506))) (q (q (w 0x18f425040b982f6 0x21b443780470446 0x2ee06f80e502fe 0x612009c0130f3d) (w 0x203435281810082 0x30e6d4815a8083 0x121a08cc4f70b71 0x4424041278022)) (q (w 0x56e00884ce829b 0x120a0b4c01109a5 0x44266417f8022 0x61e008892c8303) (w 0x1b020cbc01110cd 0x4453141f18022 0x89600888f0843f 0x23b2120c0111585)))))))) (q (q (q (q (q (q (q (w 0x444e242478022 0x95e0088b848497 0x334a12cc011079d 0x445f242638022) (w 0xa0e0088c6a8503 0x2b72144c01113a9 0x4426442938022 0xade0088cfa854f)) (q (w 0xe1a15cc01113fd 0x4410d42c98022 0xba60088a228437 0x21aa177c0110da9) (w 0x4402742f38022 0xbee0088662809f 0x2bea17ec0111009 0x4439342ff8022))) (q (q (w 0xc0e0088b608603 0x1652008c01116b5 0x6ec3c34305892a 0x82610487868377) (w 0x1e1a109c2130f0d 0x72c3c341c7838e 0x6f60de87868397 0x87212ac2550f0d)) (q (w 0x8443c3421d847e 0x94612887868423 0x1e1a045c23f0115 0x6fc3c34087810e) (w 0xc364798786837f 0x2a22191c23f132d 0x8fc46a4329847e 0xd2e44c87868663)))) (q (q (q (w 0x2e5a1a6c93b0f0d 0x2d8c3c34351847e 0xd7e5b3878686ab 0x1e1a1b0cc1f0f0d) (w 0x30343c343659426 0xdbe613878686db 0x1e1a1bacbe10f0d 0x2fe43c34379901e)) (q (w 0xe165a687868707 0x1e1a1c3ccfd0f0d 0x18343c34237846e 0xe3e11f86cc8713) (w 0x1e1a1c8c23f1a29 0x281c3c343a1940a 0xea662587868747 0x1e1a1d8c23f128d))) (q (q (w 0x3a6c3c343b5905a 0xf0611f8ea28777 0x86a1e2c8fb0f0d 0x2d243c3421b847e) (w 0xf3659487868797 0x1e1a1e7c9df0f0d 0x8fc76a43d19992 0x8fe11f82ee87a7)) (q (w 0x1e1a177c9a10f0d 0x30643c343d59bb6 0xf9e60b878687c7 0x1e1a1f4c8190f0d) (w 0x1c043c343eb8a2e 0xfbe305878687db 0x1e1a1f9ccb10f0d 0x1c0c3c340cf819e))))) (q (q (q (q (w 0xfde3bc878687eb 0x1e1a0e2c1c50f0d 0x276c3c343fd983a 0x85610a87868817) (w 0x1e1a206cb450f0d 0x4ac3c3440f93d2 0x104600587ba8257 0xa20bce990f75)) (q (w 0x3ac69640038026 0xbe40d882cd01c6 0x268c00a8dc685f3 0x2dca00acae50106) (w 0x104c2878a6b0a4a 0x34c093817f06e6 0x1c4430a86a5059a 0x4c3d644198eb6))) (q (q (w 0x1e7c2aa806d083b 0x109600987ce8843 0x129420c44278842 0x1efc09a86088833) (w 0x135408741358822 0xebc2ba8d41013e 0xe4c0f781210ad6 0x9e43d6832517b2)) (q (w 0x109c28080130f3e 0x1c3420f81188853 0x3ac47086308233 0x10ae23682cd01c6) (w 0x39c01780331b79 0x29fc09882390faa 0xaf43ad8711101a 0xb640e98277057e)))) (q (q (q (w 0x29bc0ef86150c92 0xc943fc86b5153a 0x10a400185e70aaa 0x4c3e7879f083a) (w 0x1bfc1168268805f 0x183c308857d09aa 0xce25885cd0bb6 0x263416681b50009)) (q (w 0x10fc01985c704de 0x3a44448b3d0826 0x12c43d683250f9a 0x1a943fc874f0aaa) (w 0xdec4bc81510c2a 0x126a002c4110f92 0x18fc28586f50a52 0x2ba406b841500f6))) (q (q (w 0x1c3c4448b3d14b6 0x1f3407482ed0d5e 0xdec00287bf0f5a 0x1f243cf8d5b0206) (w 0x104421485e70026 0x1854324880d005e 0x1c4440e86fd0de2 0xbe2002c0030eb6)) (q (w 0x27ec40882a505ba 0x1854352868d0eaa 0x2a640e68370805f 0x4d43cf40339522) (w 0xc08a800480f7 0x35e4a187ba800b 0x51a0dac1150005 0x2e9c190831f03b6)))))) (q (q (q (q (q (w 0x18543528a0913f6 0x22c4359414784f2 0xc9435f86a50c92 0x74e5a889d2839b) (w 0x7ac52381e70651 0x4c04641db89fa 0x9e4336408d800a 0x328c0f780130f3e)) (q (w 0x5a20f5c08d022a 0x26442dc81210826 0x9a63ad873704f2 0x104c30085130299) (w 0x9e42da85b90b9a 0x1e7c3ad873709e6 0x140468a9103d6 0x7bc2b38268829b))) (q (q (w 0x74201426989e6 0xe4c470817b0226 0x1eb4192808301d2 0x1084134856f0766) (w 0x1414009879f04f2 0x185432486a5000a 0x732089c81d0dba 0x107c21287ad004a)) (q (w 0x4c3cf82790b72 0x1cdc30a864909e6 0x1eec0f581130eb6 0x23408a858d029a) (w 0x15bc134879e8227 0x53608983c303d6 0x1cdc2dc82790f3d 0x53412084130eb6)))) (q (q (q (w 0x44e08981eb09e6 0x4d6210879f026a 0x44c09a807b0849 0x23422b800480f7) (w 0x3054213407b80f6 0x44e03d8005011a 0x20c4e481dd1c0d 0x10442aa82010cea)) (q (w 0x190408c413584f2 0x19ac16c82dd004a 0x1a943248737026a 0x1d6c4c680470d6a) (w 0xc945ec87f90c2a 0x10743cf82790f9a 0x1ec11085050aaa 0x305400281130822))) (q (q (w 0x9603d8005011a 0x5bc401804b0f99 0x1eb400280250f3e 0x7bc06d404b8026) (w 0x63c15189d302f2 0x94005818909fa 0x185435282bb000a 0xbb40b1407b8096)) (q (w 0x1854324807b0f7e 0x356c0b7841d064a 0x9400584fd0026 0x12e025879f000a) (w 0x176c1b8839f12a5 0x14ec34187f108f6 0x9427e804b0c52 0x1615d8005011a))))) (q (q (q (q (w 0x16e41db84411b61 0x228c2b2809f032a 0x1c840648a4b0f9a 0x1cdc13c84b1114e) (w 0x1e7c3d680050eb6 0x1e7c3d6806d0026 0x58420e40258026 0x4c409d4025804a)) (q (w 0x27240ee888705ea 0x185435280e90106 0x174c025c2790822 0x229c39085cf0392) (w 0x13d42dc841f0b6a 0x104413c875b0e6e 0x1f243cf8d5b0206 0x1400980250f96))) (q (q (w 0x1ee1968aa6804b 0x311a041c9650fa9 0x243c54584970b22 0xaec3d787b30f62) (w 0x125c1a48ba6811b 0x27e13c88f90362 0x1a34009808d0f35 0x1c843ad87110c2a)) (q (w 0x2360128005114e 0x1ac44a783fb00d1 0x11fc3d187a50362 0x1c4430a868d0f42) (w 0x1445387210eb6 0x1f62034c08d004a 0x23401280051b76 0x9e40a540c980d2)))) (q (q (q (w 0x6c4215841081b7 0x1f4c06481cd064a 0x234034827901b6 0x1a343528649004a) (w 0x812012c0050c2a 0xc9411c826711c2 0x185432487cd0aae 0xb7416c82e104f2)) (q (w 0x1074282814700da 0x7f2012c0250f3e 0x143e587cd02aa 0x2722034c79f064a) (w 0x25ec2e98557069e 0xc9430a86a50822 0x1a42f387cd04f2 0x1e7c00287cb083a))) (q (q (w 0x3fc3d84025804a 0x94009879b0f66 0xcbc4e74069800a 0x52c3e5406d8aee) (w 0x9e4012800500d2 0x1cbc4e740258f3e 0x2bbc3fc82d9065e 0x1a62f18265153e)) (q (w 0x143cf80250561 0x23620e80030bce 0xd0c16c82711391 0x185435287cd1496) (w 0xc2f384110f96 0x107400280250f3e 0x9744084025811a 0xd24470408d83e6))))))) (q (q (q (q (q (q (w 0x3ac071802f0c62 0x1dc423684190f76 0x1a340d8809f059a 0x9e430a86490d4a) (w 0x12940bf402f85be 0x34c06c87bb0ece 0x27e13c8d071392 0x1b443a3812d0845)) (q (w 0x540ce80d9147a 0x104c04f81e505ea 0x17442e981c90b72 0x1ec43da87af121e) (w 0x1c4430a86a5101a 0x9e42f388a70e42 0x2f6200ac75b0e6e 0xb6416e8a6f03c2))) (q (q (w 0x9e42c7801515ee 0x1401280130f3e 0xcb458440158006 0x1fe435a835313f6) (w 0x379a04fc75b0e22 0x27c16c80c985ba 0x11fc3d081b1011a 0x163c00987a30f36)) (q (w 0x1c4430a868d004a 0x311a071c0050eb6 0x1ed448788f90c0e 0x9e445387210f62) (w 0x1f4c01781cc81d7 0x5407180eb01b6 0x4c30a80030bce 0x107c0254015800a)))) (q (q (q (w 0x16d42dc85cf0ba6 0x356c27a81030392 0x1f2c20880130f92 0x1c843ad8737002a) (w 0x1e7c13c8005114e 0xcb41308eda802b 0xd4c4fd82c70596 0x185435287f90d6a)) (q (w 0xf941f08c8a805f 0x13542a2815b06e2 0xb1424588210c06 0x24940cb814f0f76) (w 0x1d3c27f82bb02c2 0x48400a80250c52 0x1ad454e832514fe 0xc3cf80050ff2))) (q (q (w 0x10dc006404b883a 0x3b042c5824101a2 0x2a3c1438c431d26 0x25e43148189052e) (w 0x1bc2c540d19ab6 0x322c03b8d69012e 0x1c241dc840516ea 0x25e43e480d10f7e)) (q (w 0x1f2c208818909fe 0x54012801300df 0x56001804b000a 0x1f24192804d060d) (w 0x1e7c00a86150d4a 0x12c00287cb083a 0x12e4f5871c802b 0xc00a84570049))))) (q (q (q (q (w 0x544688024809b 0x1602680050006 0x1e4200ac2a500d9 0x4c07d4025800a) (w 0x2aa2012c41d004a 0x13627e817d059e 0xdec036c0870429 0x2f3a04bc4110f92)) (q (w 0x69435587390412 0x3407780c5126e 0x1ff44bc8189012e 0xfa420785010eba) (w 0x356c00287910006 0x25fa04bc0250026 0x1494069829b1582 0x142c16a82d10bee))) (q (q (w 0x1f2c3ff84f5034e 0x1d743fe837b012e 0x1e4400184110f92 0x3204bc005004a) (w 0x356c1f4880b00da 0x344d6812a80db 0x1b427f8d5b07d2 0x10441bd875d0ffa)) (q (w 0x9400287910f92 0x356c04b880b0026 0x1401287910026 0x5a43df406d8006) (w 0xc944c68121096e 0x34c1378b3d0826 0x10441bd82d505a2 0x99469c40978766)))) (q (q (q (w 0x3140d38096818b 0x1b6c036841d1a52 0x1e7c3e4875d10ba 0x1401287910822) (w 0x1e443e68ac700db 0x4fc3df4097800a 0x16e4032816d0836 0x13cc00680cb04de)) (q (w 0x4146bd82d10bee 0x25e4005818917ce 0x4c6ad8d790822 0x1072065c0050f22) (w 0x1cdc06581a7018a 0x1d7442e806d0eb6 0x31601280970f9a 0x1aac1d784e7021d))) (q (q (w 0x10ec033820f078e 0x69403a804d001a 0x13f40e189ad1016 0x2c0c48aa902fa) (w 0x356c6bc8979018a 0x1e4400987cd00da 0x1360018005004a 0x43454185410c01)) (q (w 0xc94370810f136e 0xc246ec8121063a 0x16f462387250c92 0x7e46ad897909e6) (w 0x9bc009879f0f96 0x3bc006806517ce 0x25c00582d505a2 0x1343e585771af2)))))) (q (q (q (q (q (w 0x1f340368979018a 0xc00287911ab6 0x2892032c0250026 0x12a426a86010b9a) (w 0x4fc181815b0a82 0x1efc1d98837001a 0x282c47b856109e6 0xbac342872110ea)) (q (w 0x7e42bb8065034e 0x1e7c6bc804d0f96 0x1b44bc80c5012e 0x143c88d5b0f9a) (w 0x6d401280130006 0xfb2002c2f70007 0xfaa009c0030a02 0xc64f81910112))) (q (q (w 0x4c0848213070e 0x292c56640138006 0x2cbc00140258f92 0x1960098252809b) (w 0xc6c1a685ab04b1 0x1f2a033c0031682 0xa2c0014025804a 0x1d6146800280db)) (q (w 0xa04bc3330005 0x83400140c58672 0x34610b80028197 0xa06dc2130005) (w 0x51400140e38ef6 0x3be0a1800281d7 0xa07dc1410005 0xcdc00140ff8622)))) (q (q (q (w 0x41609c80028207 0xa086c3130005 0xc64001410f862e 0x46618a80028227) (w 0x80a095c31b0005 0x1413f412d800a 0x4d614880028263 0xa078c0f10005)) (q (w 0xcd400141398422 0x4fe14a80028277 0xa0a0c28f0005 0x82c00141438616) (w 0x51e19d8002828b 0xa0a5c30f0005 0x213c001414d9176 0x58e191800282c3))) (q (q (w 0xa0b6c3310005 0x29d4001416f844a 0x63e123800282fb 0xa0cac4490005) (w 0x92c00141b59756 0x73649980028393 0xa0eec9390005 0x140ff41e1869a)) (q (w 0x7ae1af800283cb 0xa0fcc9550005 0xdb400141fd923e 0x8064ae800283ff) (w 0xa101c0051485 0x3304001420986f2 0x83613180028417 0xa107c96b0005))))) (q (q (q (q (w 0x25c4001421198da 0x8564b980028427 0xa10bc2810005 0x327c00142219302) (w 0x8e64cf8002844b 0xa120c9bf0005 0xe1c001424793a2 0x98e14480028497)) (q (w 0xa09bc005026d 0x215400142699026 0x9de6e2800284e3 0xa13cce790005) (w 0xadc001427f9436 0xa1e15c80028503 0xa144c3a10005 0xe8c001428b864e))) (q (q (w 0xa3e1d88002851b 0xa148ce330005 0x289c0014295923a 0xa8e1e580028537) (w 0xa152c3cd0005 0x28ec00142b19752 0xae66f98002856f 0xa15ecec50005)) (q (w 0x8fc00142c587a2 0xb3e4818002847f 0xa06ac0d50005 0xf5400142d185de) (w 0x3e007800285ab 0xa16fc8150005 0x1431d42eb94ce 0xbbe1ec800285db)))) (q (q (q (w 0xa17acb270005 0x29e400142f79e2a 0x1ce039800285f3 0xa181c4df0005) (w 0xfac00143078a3e 0xc2e55280028613 0xa187c0050e59 0x644001431187da)) (q (w 0xc4e38980028323 0xa18ac3ef0005 0xbf400143178b3a 0xc663bb800285fb) (w 0xa18dc4630005 0x2204001431f9682 0xa6614c80028643 0xa191c0051641))) (q (q (w 0xbfc00140cf819e 0xc9619e800285ff 0xa115c22b0005 0x9f4001432787ea) (w 0xcbe2e4800284fb 0xa085c10b0005 0x211400141c5838a 0xcce46480028663)) (q (w 0xa19ac40b0005 0x1c54001417182e2 0x17602e8002866f 0xa113c005044d) (w 0x140e0400392da 0x9ae002826a8383 0x6b205dc0050175 0x1476f41ad800a))))))))) (q (q (q (q (q (q (q (q (w 0x10600280408673 0x1ea05cc0050171 0x14017407b800a 0x7bc0098024800b) (w 0x29424285b8804b 0x227a017c0df0146 0x3ec3d6877f0c8a 0x1854406818300ee)) (q (w 0x943e680670242 0xbf2012c01300ca 0x25e43e480fb09ea 0x19401287cd0f96) (w 0x1fe43ae874f11de 0x3fc43f40258026 0x7044d1433b90ca 0x203412987c90f5a))) (q (q (w 0xcec3dd86150f22 0x4c01284ff0272 0x2d7c17d800c8383 0x22ac15342fb8862) (w 0x259c21882fb0bca 0xe945b842a79256 0x2a441b8816510b6 0x1c07e82b30602)) (q (w 0x21fc4dd8011030e 0x1e0a008c431021e 0x48407580e30c3e 0x219415382970022) (w 0x4c27f879116be 0x1f22008c1c1004a 0x1eec25887910292 0x2d0a008c0250022)))) (q (q (q (w 0x3f61bd825901d2 0x1944bc87c901f6 0x4c3c884110272 0xb8434f40658022) (w 0x4ac074826f0f5a 0x94c3e8897901f6 0x4c3c8841100ca 0x6f40f640658022)) (q (w 0x5bc149800d0a96 0x1d7447785610766 0x1f3407d80370aee 0x69460889791ab6) (w 0x6240f780f10272 0x4720a4c1cd0f96 0x38c0808281152a 0x2c7c01b836109aa))) (q (q (w 0x65418e8147034a 0x1f3407d810f0256 0x52412989791ab6 0x2c3e58065039a) (w 0x13fc01280110312 0xbc412140118026 0x18406980ed024e 0x5d40c188030142)) (q (w 0x69c00e87bb06e6 0x228c56c8285134a 0x1f443e487cb0f5a 0x1d7440687fd11de) (w 0x1f3403182bb0c2a 0x11941ba8c58803b 0x1bc43e4800d0f76 0xb444328413103a))))) (q (q (q (q (w 0x7409a883702c2 0x76009801109fe 0xeaa012c1bb001d 0x66c12881691216) (w 0x42c49b8d0f134e 0xcbc19080ef034a 0x74012806301e2 0x71c1fe401d8022)) (q (w 0x3b6075827d00cb 0xb4407780650019 0x3b417e40658256 0x1d743a788ef00ca) (w 0x1f343e588a30ff2 0x196008801d0026 0x340e382f90559 0x19409a883705a2))) (q (q (w 0x4400984ff003a 0x44031811a8027 0x5341f48320803b 0x25e400e80250562) (w 0x4403180131ab6 0x21ec50487ac8023 0xf8c0d2401384a6 0x121466285b2803b)) (q (w 0x46418e801280cb 0x355c3d640ed81b6 0x1fe435a825310f6 0x52606d80ed01f6) (w 0x53630a880d0461 0x173c0b4ce550fad 0x1d6c53587370b72 0x4e406d82590826)))) (q (q (q (w 0x5be0a480ff04de 0x5bc07183e30519 0x4e40a480ff0286 0x43416a812a8293) (w 0xd140b5882682df 0xf5c18a41759472 0x5d4547808f09c6 0x6940c7825503ce)) (q (w 0xa8c175831f017e 0x5bc125808f8322 0x52400880cf078a 0xc24112810882eb) (w 0x69412a8365037a 0x5d40b78075027e 0x19a0bac149019e 0x6560ba81490496))) (q (q (w 0x3ad41d3811d0ed9 0x13b457585a302ca 0x10bc2cf894d06e2 0x4040e4815b0826) (w 0x3411b80590f76 0xf140de81e70fa2 0x9541b281eb0eae 0x5bc03a813f034a)) (q (w 0x33c0a48175032a 0x23c18440758022 0x1d5c04482a5078a 0x356c4bc80fb0712) (w 0x4406780db07ae 0xe2407e408f8312 0x356c4bc87c901f6 0x10443c8808f07ae)))))) (q (q (q (q (q (w 0x1d600880750312 0x1d603a81150021 0xa5412a8501064d 0x23e06d824b01b6) (w 0x2e1c19081c70819 0x33c4d382e8819f 0x33e047813904b2 0x4ac13788a31459)) (q (w 0x1d6c39b80cf0fa2 0x2582067c08f022a 0x33c08a81350472 0x1d4008808f09fe) (w 0x71c31082d68023 0x3bc1b280ff0642 0x2362008c0750022 0x1ccc39180e10556))) (q (q (w 0x1f443c88013002e 0x1afc12987ad0f92 0xf200bc615101a 0x60a03ac1ef01b6) (w 0x1dc15e808f9152 0x4c58a81910f5a 0x43c18e87d10f22 0x1234682860e819f)) (q (w 0x3a744bf82db0bd6 0x33c20880e91392 0x43c095831d04de 0x1a943a1874f00ea) (w 0x18543fc86bf101a 0x1e443e687d10f92 0x23a40ff40cf8022 0x48c133801681fb)))) (q (q (q (w 0x1eb435f874306ae 0x346430a87f910f6 0x1efc3e687cb04a6 0x1dc0d38208802f) (w 0x20343fe81830a1a 0x3f427986150eba 0x1f9c3e48121002e 0x3dc09e40178f9a)) (q (w 0x1efc00b841103ea 0x4843e687d10f92 0x7fa00bc011019e 0x642067c0fd03c2) (w 0x49a07ec18500ee 0x34c5b682c1173a 0x5c407e82cf0f76 0x1afc40687fd0f5a))) (q (q (w 0x13cc30a875d05e6 0x1f243c880170622 0xf403d836281fb 0x39c39182271146) (w 0x23bc0708d190e66 0x1d743d686bf101a 0x3f43e582530c2a 0x1f343c880170bce)) (q (w 0x95200bc0110f7e 0x1d743fe8511034e 0x36c1bd831109e6 0x1ee00b84110f92) (w 0x1c1c1cc84070681 0xdec384897f16ea 0x3a403d87cb1a32 0x1f243df80170822))))) (q (q (q (q (w 0x5e00887910f9a 0x32b203dc501019d 0x18b40c883d7078a 0x1afc16740cf81b6) (w 0x33c3d6887b0c2a 0xc22070c017022a 0x4443ab808904e2 0x1ec06780e112f2)) (q (w 0x1ee00b801101b6 0x3a419681ad0469 0x8a40f28bb704d6 0x23bc31280e70e66) (w 0x21ec391880d0d4a 0x346430a875d0f5a 0x1f2c12987d10026 0x443c887c90f7e))) (q (q (w 0x4e00b811500f6 0x5ec03781b70fa1 0x1b7437886fd0cf6 0xee440e80e916ea) (w 0x1f2c1eb87c90f7e 0x4c0c484110f22 0x4e008801700f6 0x14040ff88eb0321)) (q (w 0x32bc16940178022 0x4d414a83310b86 0x4c00880db002e 0x49c5348056802f) (w 0x2041bf89bc80df 0x10443918733044e 0x1f444518d1901ee 0x23bc3e487bf0f96)))) (q (q (q (w 0x5c30a875d101a 0x2464145407b8022 0x22dc1c180f9001a 0x1ec09a8317041e) (w 0x4c008801709fe 0x1ee08a8310802f 0xee427a8b7d044d 0x106c1dc87068103)) (q (w 0x1f2c3e487bf06f6 0x1ccc04040cf8822 0x1d7432386dd11de 0x1f2c68c881d0e46) (w 0x1ec06787c90f7e 0x1ee00b80110a02 0x359c5b480770c89 0xc7453086b70cb6))) (q (q (w 0x84c198877f0242 0x1f3409a80db054a 0xbbc3254081822a 0x3c40068335052a) (w 0x69407c83830826 0x1f2c0e6831702c2 0x1efc3d6808109fe 0x4d401280630022)) (q (w 0x5c03d81150f9a 0x9c40e240118026 0x446ad897906ea 0x5c012807b026a) (w 0x962008c01300c6 0x4e06d83210866 0x1f143e085dd0f85 0x96508835c802f))))))) (q (q (q (q (q (q (w 0x76078801d0641 0x5c33d83bf0fa5 0x106c0748b3c802f 0x1ee3dd87bf0f22) (w 0x94a040c43704b1 0xd643c840cf81b6 0x39e067811a81c3 0xd5418f80d50349)) (q (w 0x46c07380f98022 0x3f61aa81a481cf 0x2182091c7e30f59 0x4f63d68b1505c2) (w 0x4419083b505d1 0x52606d85030272 0x2f9c3e881a70279 0x36c18e87910a06))) (q (q (w 0x52400484330f76 0x33c09c801104b2 0x3144f3413d81b6 0x69408c831d027a) (w 0x39c06d8503070a 0x1eaa09ec0f10022 0xc820a4c7b1077e 0x69403681618776)) (q (w 0x440738503070a 0x4f606d813d01e2 0x6920b2c3bf0f7d 0xeec1c283210216) (w 0x4f40c483d712f2 0x4406d80f10a06 0x48c3dd413d81ce 0x146402b89790f22)))) (q (q (q (w 0x69419b83f306de 0x1dc05f80b7063a 0xa8c18f82eb01f2 0xd543e88191054a) (w 0x2fe09e801101ce 0xc740d2814713cd 0x19c1aa810f063e 0x2fe05f8011027a)) (q (w 0x98a07cc0770ead 0xd2a091c4370ce6 0x38c14683f70056 0xae09c80110286) (w 0x13cc3df83b914a5 0x31400e89610102 0x46407689790f96 0x7bc06d81390056))) (q (q (w 0xae07380bf0076 0x9540e5811101c5 0x4405f802b0256 0xed40a687ba8057) (w 0x48400880ef0642 0x1d406d802b0a06 0x3ec0678978817f 0x2fe01580bf00ea)) (q (w 0xac00880ef02c1 0xc84082833e818b 0xac0908011076a 0x33e06280db0a06) (w 0x33c3dd881f015d 0x36c0158121018a 0x25e40828160819f 0x2fc067818907ae))))) (q (q (q (q (w 0xa2205fc02b0022 0x2fc015814b0776 0x484062833f0022 0x25e205fc0db0056) (w 0x3bc00640c584a6 0x25c0d240cf81d6 0x2f402b40d581aa 0x35408d40e7816a)) (q (w 0xb1405f801106aa 0x3b60e583fc81ab 0xac09080f90305 0x3e640e8647017e) (w 0x1df206ac0d504a5 0x9c43bf8907019e 0x207437e84110242 0xac00880d501da))) (q (q (w 0xd9206ac0f9017e 0x3541eb8979020a 0x2fc01580f90312 0x44239836481ab) (w 0x4460048364820b 0x44407c82710189 0xac05f80d5020a 0x1e42015c011158e)) (q (w 0xfe45eb40bf95ca 0x2fc1728b3d1496 0x1fe4397881d0c8e 0x2a4c30040bf8a4a) (w 0x4c20987bb017e 0xad409c82590f9a 0x694190806d0232 0x4401585030752)))) (q (q (q (w 0x4e03a80db01e2 0x36c28183e70021 0x6940858978817f 0x4406d85030752) (w 0xac0c48c1101e2 0x4e05f83210026 0x140c07783e70641 0x1d4008801301b6)) (q (w 0x145422786008027 0x69415c83cf09da 0x250412c831106aa 0x16ac0c0818716f2) (w 0x4ac0f0810f016e 0x44015831f05d6 0x1a8c0b840bf8026 0x106c09489d881ab))) (q (q (w 0x43a06ac0d50f1e 0x1f405740db8572 0x441aa80da80fb 0x3543dd40af8026) (w 0x9540d3893500ae 0x2dfc3bf80771186 0x6440f0826f0b56 0x2fc0098311054a)) (q (w 0x1dc04740d5815e 0x207432381a5061a 0x230c4548098811f 0x2fc06a80af0133) (w 0x1f6137807c815f 0x2be009831f015d 0x82449a80e700dd 0x191c069818300ee)))))) (q (q (q (q (q (w 0x1be090881d0e8e 0x1bc44684170f71 0xc440908eed0e8e 0xcfa037c2f31186) (w 0x33c138806f0242 0x3f2037c02b015e 0x1de1798979066e 0x69c15c807d0225)) (q (w 0x31420886150d4a 0x140c1aa806717ce 0x3b4037800b00ee 0x19e008802b0026) (w 0x1bc179827112f1 0x44015801301da 0xc7a033c06700df 0x4e033801300de))) (q (q (w 0x8ac190808100e9 0xf8c00881390026 0x38a033c0f1034a 0x1be3ab812b010e) (w 0x19c076801300ce 0x23f41c640678022 0x2f410085f502fe 0x52c0848321016a)) (q (w 0x440df802b019a 0x3c40d283e30026 0x51c144407780ce 0x1540df82ac80fb) (w 0xd1408680e3034a 0x23c0f540558022 0x9c402a819f0496 0x1dc033802b05e6)))) (q (q (q (w 0x4403b80ed0026 0x157c27983a880ab 0x1bc03e81ef034a 0x7415640678022) (w 0x4400481cb0112 0x741388066803b 0x1f342bb875d11de 0xac02a80c50f96)) (q (w 0x7600880130456 0x884006843700e9 0xac00e831f0272 0x15600883bb0026) (w 0x1541dd85c3056d 0x44009802b003a 0x42009c02b022a 0x1f1a008c013158e))) (q (q (w 0x21443640139cde 0x7bc00887c90f22 0x6244548746803b 0x33d44ca8c110f1a) (w 0xcac3b6402b8c56 0x14040da40558f22 0x6646034067803a 0x1d65f687ca80df)) (q (w 0x4c0aa82e70f85 0x2c405b806f0fba 0x69418e823f04de 0x7f414d82eb0256) (w 0x1cdc40e8647057a 0x7400880670eb6 0x63c4a08e148027 0x95c315806f0056))))) (q (q (q (q (w 0x242d580b1016e 0xa6c175812b034a 0x23fc3e6402b82fa 0x1fe43a787cb0506) (w 0xa6c1758163063a 0x74009802b057a 0xc7403a40138022 0xae02887b2803b)) (q (w 0x1d625782071a55 0x17ec03bc26508f1 0x4430e875d10ba 0x60a03ec1ef0026) (w 0x1ebc3c580818176 0x15540288e6b010a 0x21e0088d4b0c8e 0x214040c0811005))) (q (q (w 0x1e2c28e87b08113 0x1ff404387af0f6e 0x4402880110eba 0x44009802b0026) (w 0x6c43d488a08057 0x1d743fe87af0f6e 0x1463ad864300ea 0x21e132808510dd)) (q (w 0x1a7c18e826f0225 0x21c3eb82e1163a 0x9943c8841101d2 0x10443c8807500a2) (w 0x1d6c321802b0016 0xae009801100fa 0x1eba028c1ef021d 0x352c32385550112)))) (q (q (q (w 0x1d7442e807680eb 0x1d4577831d00a2 0x1de10c878a80eb 0x1ba40ea407580ea) (w 0x236c31f837704e6 0x2cc01780e501d2 0x6c42ee852b03f6 0x1ebc3d88a8b121e)) (q (w 0x1f4a03ec75d0ffa 0x1444084015802a 0x2bbc54f831d002a 0x1fe4397807d04ca) (w 0x1c8403b875d10ba 0x179c03a8eed11ba 0x9cc16c82c680a3 0x21e2aa808880eb))) (q (q (w 0x1f6404680c9013d 0x1d404380898106 0x191c42e87fd0c86 0x1ecc6a5875d0eb6) (w 0x1443cb87d5095e 0xac2f380130022 0x26c6b28e488057 0x1d7442e886d13c2)) (q (w 0x7bc09540518362 0x9ec1398051010f 0x6c469582cd04de 0x3a43ad86430f5e) (w 0x23e5dd801080a3 0xb34124826f010d 0x10440748051011e 0x190c3ae885d0f22)))))))) (q (q (q (q (q (q (w 0x1463e680110eb6 0x14ac166838110e1 0x2a2c0d885dd0ffe 0x1f2a043c7af0f62) (w 0xb7413d807f11b6 0x1d412482cd049a 0x21c132808f1a56 0x1e44208801101d2)) (q (w 0x190c3ae87fd10ba 0x14401540758eb6 0x45c3dd40138026 0xec009402b8ede) (w 0x2074323808080a3 0x44043c0850103 0xe74025408f8aaa 0x76449e85ef0137))) (q (q (w 0x6942e782e1162a 0x1d0c04787d70f5e 0xbd42c787f90d6a 0x27e02885010026) (w 0x2c542f7809b0be1 0x26e17086b50e86 0x6ac28480491a4d 0x93c023812c815f)) (q (w 0x4c42da80af0163 0x97459c86750d2a 0x200c0c18a190142 0x191c30a878b0aaa) (w 0x1d7442e881d0dba 0x2be042875b0e6e 0x33143fc86b5166a 0x27c3c9878b0f32)))) (q (q (q (w 0xb1a028c01100a2 0x67204fc27305b6 0x7cc27a863d0a5e 0x20401780e503f6) (w 0x1d743fe880310da 0x190c0d8809f0e6e 0x2d604280b38eb6 0x18fc6de40b78022)) (q (w 0xbc07281e303f6 0x1cdc401886f10da 0x1ff40d8850d0eb6 0x1f6c04280bb8eba) (w 0x442c780b702d2 0x1b9459d8422816f 0xe7429a87170e36 0x24f42f78a6b087e))) (q (q (w 0x1d0c0d482c10586 0x2f607285cf0ff2 0x236c17181e30bdd 0x2f404f824d049e) (w 0x60c01780e5017f 0x2074323880315ca 0x1d7442e87f90e86 0x1f4c3ad87370c86)) (q (w 0x2dc3eb80850b9e 0x236205bc58f0022 0x294c02d857b008a 0x2fca022c86d159a) (w 0xa8467b860f07be 0x1ffa02dc0ab061e 0x18402d81b30036 0x207432388030306))))) (q (q (q (q (w 0x1d6c39b85b50e9e 0x1d0c3ae87fd0552 0x1e54042805b8ff2 0x1942428799198a) (w 0x1d6c39b80b70f26 0x146009801100a2 0xaa055c555010d 0x191c4018ae501b2)) (q (w 0x23c0d28085103a 0x4c02882f50022 0x13d405d402b8a02 0x236c022408f8102) (w 0x163c042808e808b 0x2ee008808f8bce 0x12940bf844d0bfd 0x34c06c87bb0ede))) (q (q (w 0x191c314880315ca 0x4404280bb103a 0xae00980510056 0xe5c0f1863f0931) (w 0x1ffc22a824d0036 0xae015879080a3 0xd3c0ef82230315 0x2142c7886f10da)) (q (w 0xb2c16682730177 0x10443c880e90362 0x1f24008875b0c86 0xda2009c02b0026) (w 0x1c2c298844107b6 0x13dc2cc8597020e 0x1ac2da825f0afe 0x1fe439785cf0c66)))) (q (q (q (w 0xae3ad87370c86 0x155400880870f91 0x17743e5406b8f22 0x3260f7831e818b) (w 0x1fc02240c5818a 0x1f74059852f04f6 0x3143ef80830fb2 0x1cdc3ae87fd053a)) (q (w 0x56c48840458eb6 0x1d7447785610766 0x1f4c52884d50aee 0x3243fc874f0faa) (w 0x2a1a022c0450fae 0x1f2022c045012e 0x1d6c39b88ef0432 0x2d43ef407d8eba))) (q (q (w 0x2243d9408380fa 0x6c404185e700fa 0x1d743fe885d053a 0x206c170801480fb) (w 0x1f543d7826515de 0x1cbc35a804500fa 0x4403587910ff2 0x244c3ae40158026)) (q (w 0x4640368024808b 0x54009862d012e 0x1ebc0e7801080db 0x2cec0ea407d80da) (w 0x2b940c180df0586 0x1b440d782451006 0x1d6c39b881d0c8e 0x35946d68b4e8107)))))) (q (q (q (w 0x190c041824f00f2 0x13dc3ae875b10ba 0x1f459f8b390cde 0x1554009829d0022) (w 0x4c064806d0f5e 0x11c5ed812c80db 0x1f606f8b4e80f3 0x1b600880ab00d9)) (q (w 0x18a4041c09706b9 0x22402f878a8113 0x1eea02fc0110c2a 0x1e3c522803316ea) (w 0x6cc0d58b3b0092 0x2c43c985010022 0x155440181830142 0x1d7442e881d0c8e))) (w 0x97433a80850022 0x20c3c58b3f1672 0x4c14e862900be 0xce008806d002a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,12617965682),(2,282269976067918500477540810784),(5,1761313),(7,16711606438),(8,46),(9,1035927981934198899),(10,8855473083360773824544),(11,6937178366398375199099571157680150),(14,14020579458191516205169),(15,47832514355238),(16,508942495175147534),(17,1058472920454709362),(18,9445602260534944743539),(20,9187564045425673191538),(21,2454456322406953332015146866196527),(23,111834272426507672301527059),(24,8117490733720645378202),(25,75264303276653289803767840),(29,1974465),(30,131957100593194),(31,4169342507558486753286),(32,130870426294833415283015702),(33,100058712514586),(34,26391433527310),(37,33853797224871844670578728),(38,120409476645021),(39,8080637785666051260531),(40,3367575879624170479068430520152726309609521162),(42,100065759060000),(43,118211594469526),(45,164715941728415152318235376075719550697486),(46,1080993118688469106),(48,58830448975883),(49,1581239),(50,916150591106109664907825397814),(51,8855495627749069111411),(52,34156139360236095259664416),(53,129208052793376),(54,71032878224373172702470176),(55,869287647083937940),(56,8539508527287539113596986302324758),(57,124259243548786),(58,70730646814520904845762593),(59,7084369441562680483872),(60,3910907925651341328390),(61,981902378725695558),(62,1396179110094749715),(64,3911173644627768246286),(65,17181450421),(67,477438189041475616),(69,78624343506991),(70,91277847448042775972798509),(71,41377110008945444932021789285085995040),(74,27505460707176517778759686),(75,12953559221),(76,15705260188),(77,8356652373256976575592449934950432),(79,11437526324480443850790),(86,16174817313),(87,39049967049471042279133011982449762336),(91,614091105900292552231383130144),(92,2312474500397038155412144472203291),(93,72841580917796010763608097),(94,164715775514056065852882082534898991816722),(95,154692997451842293843460396874874807811549144265374987864229658630),(96,131945757794336),(97,596758131408097923638817374322),(101,15772000427),(104,15771984011),(107,117651435544608),(110,886458763679773548573985464342),(112,11438098323972840677426),(113,98415552807026),(117,14698111115),(119,14698111123),(121,824242854582960266),(123,544998783743385687),(125,14698127515),(127,12013887643),(129,12953559197),(131,66528171884636),(132,256),(135,12617859226),(137,103366039781530),(138,2040049),(139,1121528812796190873),(140,12617924762),(141,16644964544),(143,65289890416013110794199188),(145,9150571452794127147122),(147,118761685827734),(150,1342130966025822218),(152,1378131176279400466),(154,12282388594),(155,3320540048901900681222),(157,12953559213),(159,12013690994),(160,12282388627),(162,11611234443),(163,12684992669),(164,8634058116775671423040),(167,986372988440338455),(169,14020070494798304485403),(172,50184320121860138040179832348880232454),(173,120960977551514),(174,8744743097464490475634),(175,995408228329308296),(178,119854485823575),(179,55497419014481076904577284605319725070),(180,9150639029324633497699),(182,1035928530884378671),(187,127243907144467899847548983),(188,8855495625552529277082),(190,129205569691802),(191,118761685926038),(195,120410617782426),(203,1017933926604423282),(213,31131758528153741401669642),(218,1080993118353178778),(228,120410617757835),(230,136904365744242),(231,35737349513248),(232,36572404331758890657112070),(233,71032915316054891789631602),(235,1035946122064060530),(237,614090803705735640322612805679),(238,869288196906827891),(244,940871004106088858559850184732),(248,118761685926023),(251,157239759552534),(252,103364428980338),(254,106114483306650),(257,168229104672791),(258,2029376059480614297610),(261,100617327837352),(262,129207314825355),(263,134155586691186),(264,136902150955161),(266,12282282098),(267,120410080772243),(269,70730241085224981237751855),(270,1053936882281431087),(271,1040450275608019079),(274,1157554312287314059),(278,1058466873409683661),(279,157233317101590),(282,4206339583999457099802),(285,3837386685925720252463),(286,1504261105521393678),(287,128657558495279),(288,9482684920207946965106),(291,124259511984242),(300,1053962723422060682),(301,8523382169133892862102),(308,132506923147421),(310,8523382168583398432918),(314,9150643533480527052914),(315,1581213),(316,12953428128),(319,140750441783456),(323,986405979695439987),(327,1053940179675463727),(328,129207784521867),(329,986399382491603098),(332,66497856874319423049252979),(339,74962034910267431640809586),(343,111834161457776018038775858),(344,986388935117963421),(348,12684951709),(356,118210990121095),(367,12282151026),(372,70730241085215083955568755),(373,819748601005752435),(374,4206091864026900660242),(377,2040001),(378,132506923581613),(379,12282405014),(383,1058466873409642653),(385,106115020046450),(386,544998782669348889),(387,106115020177522),(389,1058466321237368946),(393,120409476710557),(396,136902151151776),(397,136354609651826),(401,1342132619454013450),(402,93697433009157369384853537),(404,8560329705972183662639),(408,100616723734642),(409,1058446529222992018),(412,4206132396423546994706),(424,8523413684433464639535),(455,126455045496879),(456,75264524655623515695136815),(471,1080993118353334442),(479,63229099991127),(480,1053936331586117679),(489,1035927981061693487),(494,1630361895557537869),(504,7084031659498214383642),(520,704545),(536,120410953375858),(540,8338910223695174844530),(568,136905372786903),(570,968391028141899890),(571,1058472920454586482),(578,8634112154473641828406),(598,74962256307210263055564860),(605,986406525491798130),(624,58829979705429),(629,986407080079573106),(631,1918673077040220094479),(638,129208120270962),(641,15705333875),(657,8486321959278500765718),(667,36271648864101102147436584),(675,100948663637102303664816142),(715,1657386792527921200),(736,124808731189362),(739,134154512908402),(741,124258908258418),(751,9150643533480057020530),(756,3154378778),(758,1693419988130267224),(759,1693419988130267192),(778,432),(786,544971292731113504),(793,1666398390298755122),(798,222652312666118),(801,3449143),(803,3514655),(811,127004733890631),(819,2398324453952643661847),(824,3186983),(826,3186987),(829,12618090917005437362198),(837,127008760848519),(838,3547439),(842,3186995),(847,30790016974870),(850,3547447),(863,3547457),(872,3318099),(877,3481935),(878,3514703),(879,105558485549103),(886,3449175),(887,63779258458189),(888,3514711),(891,190221619183627),(892,284757040001714394091854381062),(894,3514715),(903,12766687287315840819219),(904,3449191),(912,3416427),(921,157236269940747),(922,445706776931594768344413257864),(923,3449203),(931,2147696662),(934,10470228001),(941,420),(942,424),(943,517970588104065111),(1008,14832836817),(1011,136354877808745),(1017,119311441690777),(1020,413),(1021,1499200),(1025,2147663886),(1030,3547423),(1038,428),(1049,11437526296992653131814),(1070,3481903),(1074,1017933926738837618),(1085,136352328237113),(1094,3416411),(1095,1058472920119394418),(1128,1121528814071767154),(1129,1153058408301502578),(1133,32340684347767820887670790),(1137,1116976274834137143),(1154,13577312603837364183087),(1176,47832447057934),(1182,66528171720760),(1189,1441187618644819997),(1195,63779392733266),(1201,8671014676764995158130),(1204,1080930438875078768),(1210,1121523313761656947),(1212,12886179873),(1215,56630755123222),(1220,986406527370879090),(1235,14161469587),(1245,986406526230118514),(1265,3154378774),(1272,3210111812980367835146),(1275,131945757810735),(1276,1085496717980573866),(1277,35737886392352),(1284,35738154893344),(1290,27506272508045244336586758),(1291,77380439992346897661976690),(1292,15975173128199684227086),(1296,8855495625552462184620),(1300,33853944816841031007174696),(1301,1085494518957662409),(1314,1085496717980950733),(1315,1058473471284396146),(1317,16108044397),(1320,14020070494803673833564),(1323,1085494516071604377),(1325,1745010702),(1327,127008761258150),(1333,63779392602162),(1345,121510733349021),(1347,16711688380),(1350,1540294300318351379),(1360,9150643533478043730034),(1369,98410049232918),(1374,1693419988063158328),(1391,1666395090622799925),(1394,1288077325875019790),(1398,517963990832963606),(1400,287),(1401,3154329622),(1422,35738154893360),(1434,1441218405574549536),(1436,1747432393037717551),(1437,222657211752454),(1438,47834259308566),(1439,1819489987075645487),(1460,1288079523354746894),(1466,56630687907854),(1473,824185123242246158),(1494,127008760782983),(1501,126456051392551),(1535,6346400623067902591112),(1581,7969808679346547925142),(1618,12618554848791562485782),(1634,1116992770998689846),(1676,14630608971),(1683,183623408468015),(1685,1396163716999208998),(1699,118207768879242),(1701,3506368),(1709,12886147105),(1714,222654258888719),(1722,13577884630816545112111),(1748,1085496717511073962),(1750,213858702778378),(1766,213862125977699),(1776,100615582834826),(1801,12953551001),(1804,157233317150742),(1808,1040455772226789511),(1814,1080983767806246939),(1821,1085496168560468137),(1823,2351296),(1826,761196308224655500),(1832,16711688345),(1837,136905372663977),(1845,105556270645270),(1846,864738960902316064),(1864,157240564908046),(1910,3408064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570354 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa74057862d0105 0x4c0198cc50022 0xce0368793002a 0x7cc0fd81a90409) (w 0x2174022824d1006 0xa7400880850eba 0x1e040c98c5a8093 0x1eec3b78125094a)) (q (w 0x60c06980d91b5a 0x2074323880315ca 0x91403e8d6480bf 0x1ebc59f8b3900be) (w 0x2dc31480490106 0x190c00a8013053a 0xcc3e980110eb6 0x5404780b68093))) (q (q (w 0x12600880490066 0x7ec0f9802f0355 0x2174022824d1006 0x17e3ad87370eba) (w 0x1443c5825d0355 0xa742f386290106 0x331402d406d8b1e 0x184036879900ca)) (q (w 0x200c0c1805f005e 0x2074323829d010a 0x1d6c39b875d10ba 0x1243ca84850f26) (w 0x4c00880150066 0x190c05d8d2a802b 0x443e481b10eb6 0x543c88411053a)))) (q (q (q (w 0xce033802f8026 0x5a024c097021d 0x1240f7821b01d2 0x207437880750346) (w 0x1e44009800b0822 0x440178033002a 0x17a2009c02f0f9a 0x5600880130242)) (q (w 0x4200bc5cf0135 0x11aa017c1210bd2 0x1dc3cb403381ba 0x17e333824c8093) (w 0x1eb2032c9310f75 0x27dc02f406785e6 0x4430a88030d1a 0x2cfc27b8ade80db))) (q (q (w 0x19a03acb3b0e16 0x344006406780da 0x87c0bf843303ba 0xb6c15f802a80db) (w 0x1f443e6802b927a 0x4843d6806d0916 0x200c40680d30306 0x442aa85050c2a)) (q (w 0x1b600a806700ca 0x349c20486f90f7d 0x104c40e86dd0802 0x1de093817f06e6) (w 0x1dc245802b0fa1 0x39406f80d30aaa 0x3a43dd87cd1006 0x44282806d1006))))) (q (q (q (q (w 0x1f7a015c01500ce 0x73c1328261002e 0x19c015806d8ff2 0xae00a85050022) (w 0x1e2033c47100c9 0x1a34126824f0446 0x28407480e5017a 0x1edc2f48e6b0c2a)) (q (w 0x155428280110076 0x5401580670b1e 0x93c16185b880ef 0x61c27981ef0826) (w 0x18543468a451b52 0x1dd203cc75b0e6e 0x9b424588e3127a 0x34c008807904b6))) (q (q (w 0x5c03a87c680f3 0x17c090807904c2 0x191c34687370306 0x1fe43ad80d901ca) (w 0x44401881d0c2a 0x1942c785550a0a 0xac00a807700ce 0x252a015c011010a)) (q (w 0x36b409b8b3905b2 0xdcc69383bd0772 0x1f643b984a5024e 0x37c069805f04ca) (w 0x462032c0e501b2 0x20c01281a50276 0x2a1a012c62b047e 0x1d3c3b68211003a)))) (q (q (q (w 0x8443b9401d8ff2 0x25d4012801d1c5a 0x1afc36e80650f5a 0x2b943dd81830242) (w 0x200c06c881d0c8e 0x5401586150d1a 0x7600880850022 0x64c0b983c1021d)) (q (w 0xc7426a81570efe 0x1ecc3b384ad14a2 0x9609087b70f62 0x93c16186330fa1) (w 0x7740c381ef0826 0x1854346823f04da 0x34c008875b0e6e 0xfa032c0d90eda))) (q (q (w 0x29440fd83ff09ae 0x1f4401e8d190f7e 0x1d3c36e80650f96 0x200c07280df0ff2) (w 0x207432381830242 0x25a405f403f8022 0x9401f87d90fbe 0x1fe43a787430d4a)) (q (w 0x1854346850500da 0x200c07280d901be 0x191c0c18ae50f76 0x740428011103a) (w 0x76008802b002a 0x1edc3d885cf017d 0x1a343fc87430d4a 0xfe07280df0c2a)))))) (q (q (q (q (q (w 0x1e140c98a830061 0x1afc504894b063a 0x236c12740318c2a 0x19e16c82c100cb) (w 0x2cec3e3803104d9 0x19c504832d167e 0x37c06987db0eea 0x60c09080e501b2)) (q (w 0x17c130881d0c8e 0x4430a868d1006 0x141402f8261002e 0x1a3400888030ff2) (w 0xb8c46d40178c2a 0x2f42f7824f013e 0x14943e587d10b9e 0x5c01f8e3b0652))) (q (q (w 0x1fe43a186a50a0a 0x440c183910b1e 0x39406f86150d1a 0x2b943dd8a2b1006) (w 0x214281881d0c8e 0xac0088015003a 0x843d640158f22 0x540318011010a)) (q (w 0x2145c140178f9a 0x8659a8094803b 0x5a015c05b12ad 0x6e40324031822a) (w 0xfe1308b390ce2 0x173c59c8dcd0b69 0xb4c13787d1166a 0x7435f873701a6)))) (q (q (q (w 0x141430a875b13c6 0x56202dc7fb0aaa 0x2cfc59c863d0ce2 0x16c008405f84c2) (w 0x93c2ad85b480b7 0x6c00c81311a4e 0x6e59c803f0d2a 0x1f4459a85cf0f96)) (q (w 0x207436e85050576 0x2843ad87370d7e 0x185434689e30bd2 0x4402d801d010a) (w 0x7600a80310ff6 0x6401fc12d049d 0x2ce402f86750002 0x6a000c25d0142))) (q (q (w 0x1d6c39b881d0dba 0x6604286150d1a 0x74405480a70c65 0x1cdc3a3880300fe) (w 0x294535401b8eb6 0x1fec00a405b8146 0x286459a800080bf 0x634686bf0fae)) (q (w 0x196050837b02cd 0xd9c2208a29020d 0x1a5409886330846 0x98459f8b390da2) (w 0x1afc59a8a1904ba 0x1b7415d806500db 0x2143ad8737103a 0x278c2f480a10c2a))))) (q (q (q (q (w 0x6ac33a803e80cb 0x1a3450c825d1672 0x2cd40328733007f 0x17a405080010fa2) (w 0x163c15d808513c6 0x185435f881d0c8e 0x17b2000c5550022 0x18cc2da845f0a0e)) (q (w 0x1a54036824f0262 0xfc59c8133008e 0x207432381831432 0x1cdc3fc87430d1a) (w 0x185435f8b350eb6 0x282200dc01b00b6 0xcb434c85b50406 0x6cc0d5863d0ba6))) (q (q (w 0x2864030825d00a2 0x1cdc3ed87d702d2 0x185434680850eb6 0xfe4f185e90142) (w 0x2143e980191431 0x278c2f480a10c2a 0x6c27a802a8033 0x173c59a80190b9e)) (q (w 0x185435f8085007e 0xc400e805f0002 0x163c00a82bb0022 0xabc5464001802e) (w 0x6bc09b827b083e 0x1141268047034e 0x191c0748085045e 0x1854346881d0de2)))) (q (q (q (w 0x12c4208875b0e6e 0x1f343d68265031a 0x56008800105e6 0x19fc29283230b2d) (w 0x6bc1b9863d0a42 0x9340998b3d034e 0x8bc20d870f008a 0x191c07487bf010a)) (q (w 0x1a3440e86fd0de2 0x10443fc872f0c2a 0x1f343d68265002a 0x44000879105e6) (w 0x85c02740158aaa 0x2a0c0d38a5f0ace 0x40c1378299059a 0x62407d8313009a))) (q (q (w 0x8ba00bc7910016 0x663bf87d102a6 0x1e4407487ad002e 0x1a9440e8647002a) (w 0x10443fc874f0c2a 0x27c200bc0110002 0x1c3c099848d0dde 0x329400dc5cf15e6)) (q (w 0x1ec3e687d10f7e 0x1bc4323879101d2 0x2c208881d0dfa 0x440008017003b) (w 0xc9458e4017802a 0x1e443e6887b04ca 0x104430a86a5068e 0x54008877f01f6))))))) (q (q (q (q (q (q (w 0xae0008017031a 0x1ec3e6801b0f7d 0x1bc4323800b0fa2 0x1d6c038881d0dfa) (w 0xac208879101d2 0x440008015002e 0x62413f81a4802b 0xc643158975002f)) (q (w 0x6e00081890f5a 0x1edc11783050049 0x2074323879101d2 0x420887f90e9e) (w 0x51410d40258022 0x8fc07d804d05d2 0x2c00d80250032 0x2074323879101d2))) (q (q (w 0x104400a87f90e9e 0x104200cc0110002 0xc6400b401b8292 0x6c4ba862b0312) (w 0x7400c8001002a 0x5e00880010032 0x1140f7823f05d5 0x9944bc808501f6)) (q (w 0x5400b83470f9a 0x1f2a00bc0110002 0x5c000841102ca 0x2b43d64015802a) (w 0x7a200bc0150002 0x123424881a90096 0x21ec0bb8abd1a56 0x163c28281150fa2)))) (q (q (q (w 0xd1c2088791031a 0x1d6c35287430e9e 0x5c25886150ff2 0x5e00880150002) (w 0x28542a383db0971 0x1f4200cc37d13e2 0x2cf408a8019091a 0x1b7437e812f0266)) (q (w 0x207452d841b15da 0x5404280170f7e 0x10443c880e90022 0x10c00040158002) (w 0x5400981210022 0x46a00ac7fb0027 0x99412681a7001e 0x1a3403187cd010a))) (q (q (w 0x4400980150c2a 0x1be422284b8802b 0x2cf41ca837d0032 0x207437e86dd15da) (w 0x51417440178836 0x4640a0820b0196 0x3ec52b82b90562 0x18c00589791ab6)) (q (w 0x9a417b81a48033 0xefc00b87cb01a6 0x14144bc8d5b14ae 0x191c387841b0dee) (w 0x207437886fd0f7e 0x21403180190822 0x4c0008011002a 0x3c1c7811c802b))))) (q (q (q (q (w 0x1d7c3e880d30916 0x356c3df80f70cf6 0x1bc403181890f92 0x24a007c411103a) (w 0x85c01c808b02d6 0x13c14382930012 0x2dd420283b302b6 0x25e46ad80fb0dbe)) (q (w 0x10441bd800b0312 0x543e48011010a 0x3c00980630002 0x40088013002a) (w 0x32c0a381128003 0x3e1bd80328013 0x4470c80d305bd 0x278c00840138002))) (q (q (w 0x1eb40608010802b 0x660208614802f 0x164fd825d0009 0xad41d789f90349) (w 0x85400183330386 0x13f4447820f134e 0x4a00dc001026a 0x7bc198401d9c7e)) (q (w 0x67c0d38345049e 0x5b410a80030342 0x4a001c0110002 0x154008402595e2) (w 0xf72018cd5b0057 0xfe38589f109f2 0x966ad80250061 0x341b88e210349)))) (q (q (q (w 0x91c0cb83c30196 0x1740bc81b5039a 0x258a018c00109fa 0x28840d2836b0a86) (w 0x74c27e81cd0196 0x19a020c4fd00ba 0x3c008404385ba 0x94031802a801f)) (q (w 0x400c80108057 0x11e0a281fc8033 0x9401582770e99 0x11dc10680e2804b) (w 0x427e843110ca 0x13ac1068d468057 0x401284a50862 0x13e27282fe8097))) (q (q (w 0x8340128d4709d5 0x52028c0010862 0x12402ac7bb01d2 0x424317804b0022) (w 0x12e01580548093 0x1e4202dc3c90521 0x15442d1404b8096 0x171c3f085e50342)) (q (w 0x30c3f980ff045a 0xb244dd847502ba 0x75c00680f503e2 0x18a401280010862) (w 0x1e4202fc109044a 0x12c02f806580aa 0x3cc16940498092 0xc2c0008135004a)))))) (q (q (q (q (q (w 0x408480490482 0x11dc039800c8093 0xa2025c00109fa 0x21c3d740298002) (w 0x21c3e0405f8f16 0xbc004878080cf 0x15540408b69034a 0x2140088d4b0c8e)) (q (w 0x34c0bf8a1700ce 0x129408b88d3002a 0xa43148001004a 0x442aa8049002e) (w 0x349a004c79100aa 0x69c16686a10db6 0x694137853f148e 0xa442ef85cb0766))) (q (q (w 0xd44006837308fa 0x8c23b807301a6 0x427e82f50022 0x2400b801101ae) (w 0xce441940178f22 0x97413087c90362 0x1894504864301be 0x1f44170875b002a)) (q (w 0x17c3c880010022 0x2400b85550022 0x197c42e80028013 0x6c0088013010a) (w 0x3ec01840038012 0xe4016811c8013 0xc6c1b8800d14be 0x3ec027805b032e)))) (q (q (q (w 0x13f44bc8189004a 0x4001800b04ea 0x1bb438880328027 0x240008040802b) (w 0x45400189790016 0x10e4063811e8013 0x13f40128aa10b96 0x21ec0098ab30002)) (q (w 0x2c0c4800904ea 0x1e4420880e90002 0x190c00a40098006 0x2141bd824d0d0e) (w 0x3a413280110822 0x1eb45dd87910822 0x4400180090f92 0x396c46981a48027))) (q (q (w 0x25fa00ac6290002 0x1f3413480150916 0x104407489790026 0xc00487c90f22) (w 0x4c43d801e8027 0x1e4400880091776 0x92004c0030822 0xcc406882d31bc2)) (q (w 0x25e40048001026a 0x1a43e640038006 0x446840099496 0x4400487ac8027) (w 0x35a004c5050006 0x26008800908e2 0xb7416c84ef0085 0x23400280df01ca))))) (q (q (q (q (w 0x1f2c3e48bbb0032 0x43d6875d10ba 0x1e4400480030022 0x214748814e800b) (w 0x352c32380011cd6 0x8d2004c7910022 0x18943e587bf0042 0x1eb44f180e50fa2)) (q (w 0x1400887f90d6a 0x116c00180090002 0x1473687ba800b 0x1600e87910022) (w 0x1a7a004c00f0f91 0x14dc09b82d9014e 0x7cc0fd81af0352 0x2141178045049a))) (q (q (w 0x191c3ae885d01d2 0x24141cd84111a96 0x4c3e68d7504ca 0x1cbc2f381510a0a) (w 0x1f2c4bc87ad0ff2 0x4400287910006 0x190c07480090962 0x1e443ad87110dda)) (q (w 0x27c2004c0050822 0x1c3c2038d2703f6 0x1f2c68c803d09c2 0x1d6c3768eed111a) (w 0x352c323875d0db6 0x24143e687bf0822 0x1fe439780130f9a 0xc00887ad0f96)))) (q (q (q (w 0xbb2007c0050012 0xa7c16e8439013a 0x148c0468d2b04de 0x3c27f87c91776) (w 0x1d74321885d0012 0x2c07487ad0eb6 0x1e4400180110f96 0x2600080050822)) (q (w 0xef403086571a4d 0x1b6c11780a7026e 0x69c0d78bbb0eba 0x1eb417080e11a56) (w 0x25e40a887cb0962 0x190c07480090fa2 0x446a586470eb6 0x1420887910006))) (q (q (w 0x4cc59d803e8017 0x1384387823d1a4e 0x40428d1907e2 0x1c8444687cb0822) (w 0x1b6c3ad86ed1dda 0x446a586470eba 0x6c400287bf0006 0x1eb41708d2b035e)) (q (w 0x443ad86430016 0x243e884110f22 0x69c10a4003800a 0x7bc0008011049e) (w 0xcc4042875d10ba 0x4400289790006 0xe2c02b40038002 0x66408e400581ea)))))))) (q (q (q (q (q (w 0x401d81db004a 0x1a2c00180630022 0x91c004c00d04ea 0x13f402e802b05e6) (w 0x2e00080030076 0x1640298e450349 0x26240e4830303fa 0x10c4002800d01d6)) (q (w 0x664008823f0002 0xa002c0250006 0x692007c0251ca2 0xc00080eb0606) (w 0x1bc08187348027 0x11c0098e13006e 0x40400680eb0606 0xc0cc80630002))) (q (q (w 0x2eb40484013804a 0x9640fe85c10466 0x6640088001051e 0xc0128035000e) (w 0x2eb40268bfe802b 0x96400a85c1043a 0x6640008011051e 0x9401a80070006)) (q (w 0xc0cc8278802b 0x3a40fb4017804a 0x2074323801717fe 0x5409080fb0f22) (w 0x1eec0098007006a 0x18c0128199000a 0xc008800b047e 0x1fcc0af822c800b)))) (q (q (q (w 0x3402884bb006a 0x421881d7041a 0x940018199000a 0x4fc09181f88017) (w 0xeb42a6400d8002 0xf4c01381ed023a 0xc03180250022 0x5413b8bfe802b)) (q (w 0x6640038035034a 0x4a003c0250006 0xc0c006c007001a 0x56001800102fa) (w 0xc031800b00c9 0x1c04b835a8033 0x5407780170026 0x1400780250332))) (q (q (w 0x6405680030016 0x5c006400b8006 0x13fc00782a70606 0x18c0058001000a) (w 0x874183400d8006 0x3ac0098017000e 0xa9c008823f001a 0x400284ff001e)) (q (w 0xec00180630016 0x12c00440058006 0x13f402e82f30636 0x1e00180010076) (w 0x26001806300d6 0x296c11d829f0171 0x1f343e487e70a46 0x400880e9010a))))) (q (w 0xc03187910822 0xec003800f0012 0x600280990006 0x9400081031c25) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h62 h72 h79 h88 h92 h95 h97 h103 h112 h119 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2570354 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1046 u17 17),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3121 u92 92) u123 123)⟩,⟨(R u39 (R u15 Z318 15) 39),(R Z1259 u17 17),(R Z2217 u123 123),Z3528⟩,⟨(R Z564 u79 79),(R Z1468 u31 31),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3749⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1766,(R Z2776 u50 50),Z3955⟩⟩,⟨⟨(R u65 Z116 65),Z1076,Z2083,(R u63 (R u62 Z3268 62) 63)⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),Z2257,Z3577⟩,⟨Z618,Z1502,(R (R Z2645 u119 119) u123 123),Z3803⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R (R Z2907 u88 88) u119 119),Z4059⟩⟩,⟨⟨(R u1 Z205 1),Z1130,(R u34 Z2122 34),Z3328⟩,⟨Z455,Z1349,Z2304,Z3620⟩,⟨Z654,(R Z1548 u126 126),Z2681,Z3854⟩,⟨Z951,(R Z1877 u33 33),Z2958,Z4127⟩⟩,⟨⟨Z244,Z1187,Z2179,Z3465⟩,⟨(R u15 Z525 15),Z1401,(R Z2351 u48 48),Z3691⟩,⟨Z707,(R (R Z1656 u88 88) u95 95),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),Z3007,(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1053,(R u39 Z2017 39),(R u62 Z3196 62)⟩,⟨(R u72 Z332 72),Z1265,(R Z2222 u123 123),Z3540⟩,⟨Z590,(R (R Z1473 u31 31) u61 61),Z2610,Z3769⟩,⟨Z777,Z1782,Z2795,Z4034⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1087 18),Z2091,(R u127 Z3295 127)⟩,⟨(R u1 Z424 1),(R u18 Z1305 18),Z2269,Z3589⟩,⟨(R u15 Z622 15),(R u62 Z1509 62),Z2653,Z3813⟩,⟨Z922,(R u98 Z1837 98),(R Z2911 u88 88),Z4068⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3339⟩,⟨Z489,(R (R Z1364 u31 31) u59 59),(R Z2323 u125 125),Z3641⟩,⟨(R Z666 u79 79),Z1617,Z2692,Z3864⟩,⟨Z961,Z1898,(R Z2963 u125 125),(R (R Z4135 u48 48) u112 112)⟩⟩,⟨⟨Z281,Z1200,(R (R Z2195 u47 47) u59 59),Z3488⟩,⟨(R u15 Z531 15),Z1407,(R (R Z2378 u112 112) u126 126),Z3706⟩,⟨Z716,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2747 u119 119) u125 125),Z3929⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z3086,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1063,(R (R Z2058 u103 103) u112 112),(R u62 (R Z3200 u61 61) 62)⟩,⟨(R (R u72 Z400 72) u88 88),Z1274,Z2231,Z3546⟩,⟨Z600,Z1490,(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R (R Z803 u8 8) u48 48),Z1799,Z2872,(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1107 82),Z2102,Z3317⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),Z2276,Z3596⟩,⟨(R u15 Z632 15),(R u62 Z1516 62),Z2664,Z3829⟩,⟨Z935,Z1850,Z2932,Z4074⟩⟩,⟨⟨(R u65 Z226 65),Z1167,(R u98 Z2157 98),Z3417⟩,⟨(R Z510 u66 66),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2327 u125 125),Z3668⟩,⟨Z671,(R Z1628 u31 31),(R Z2697 u114 114),Z3874⟩,⟨(R Z965 u81 81),(R (R Z1904 u97 97) u103 103),(R u62 Z2971 62),(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨(R u72 Z289 72),Z1236,Z2200,Z3495⟩,⟨Z542,Z1413,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3722⟩,⟨Z720,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2751 u125 125),Z3935⟩,⟨Z1025,(R u98 Z1949 98),(R Z3094 u59 59),Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1070 u81 81),Z2070,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨(R (R u72 Z404 72) u88 88),(R Z1285 u81 81),Z2243,Z3560⟩,⟨(R Z614 u92 92),(R Z1498 u125 125),Z2636,Z3794⟩,⟨(R u72 Z820 72),(R u34 Z1810 34),(R Z2883 u55 55),Z4048⟩⟩,⟨⟨(R u72 Z185 72),(R u82 Z1120 82),(R Z2112 u97 97),Z3323⟩,⟨(R u65 Z447 65),(R Z1337 u92 92),(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨Z650,Z1532,(R Z2673 u50 50),Z3840⟩,⟨(R Z941 u17 17),(R u39 Z1866 39),(R (R Z2938 u59 59) u61 61),Z4114⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2163 98),Z3460⟩,⟨(R u15 Z518 15),Z1395,(R u62 Z2337 62),Z3683⟩,⟨Z701,Z1648,Z2710,Z3882⟩,⟨Z970,(R u34 Z1912 34),(R Z2989 u50 50),Z4158⟩⟩,⟨⟨(R u15 Z314 15),Z1248,Z2207,Z3505⟩,⟨Z554,Z1452,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3735⟩,⟨(R u15 Z725 15),Z1754,(R u62 Z2761 62),Z3945⟩,⟨Z1038,(R u39 Z1965 39),Z3114,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1048 u17 17),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3122 u92 92) u123 123)⟩,⟨(R u39 Z319 39),(R Z1260 u17 17),(R Z2219 u123 123),Z3536⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3756⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R Z1770 u33 33),Z2782,Z3957⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1077 18),(R Z2086 u33 33),(R u63 Z3269 63)⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2258,Z3578⟩,⟨(R u15 Z619 15),Z1503,(R (R Z2646 u119 119) u123 123),Z3806⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R (R Z2908 u88 88) u119 119),Z4060⟩⟩,⟨⟨(R u1 Z206 1),Z1132,(R u34 Z2125 34),Z3333⟩,⟨(R Z484 u2 2),Z1355,Z2307,Z3632⟩,⟨Z663,(R Z1551 u126 126),Z2682,Z3858⟩,⟨Z952,Z1886,(R (R Z2959 u123 123) u125 125),Z4128⟩⟩,⟨⟨(R (R Z269 u2 2) u8 8),Z1189,Z2185,Z3467⟩,⟨Z528,Z1403,Z2362,Z3696⟩,⟨Z711,(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R (R Z3016 u114 114) u126 126),(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1057,(R (R Z2037 u8 8) u48 48),(R u62 Z3197 62)⟩,⟨(R (R Z352 u79 79) u103 103),Z1267,Z2223,Z3542⟩,⟨Z593,Z1478,(R (R Z2615 u55 55) u59 59),Z3773⟩,⟨(R u15 Z778 15),Z1792,(R (R Z2804 u114 114) u126 126),Z4035⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1089 18),Z2093,(R u127 Z3297 127)⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),(R Z2270 u112 112),Z3591⟩,⟨Z628,(R u62 Z1510 62),Z2654,Z3817⟩,⟨Z924,(R u98 Z1838 98),Z2912,Z4069⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3341⟩,⟨Z497,(R (R Z1366 u31 31) u59 59),Z2324,Z3649⟩,⟨(R Z667 u79 79),Z1618,Z2693,Z3866⟩,⟨Z962,(R (R Z1899 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),(R (R Z4136 u48 48) u112 112)⟩⟩,⟨⟨Z282,(R Z1205 u8 8),(R (R Z2196 u47 47) u59 59),Z3489⟩,⟨Z532,Z1410,(R (R Z2379 u112 112) u126 126),Z3716⟩,⟨Z717,(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z3930⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),Z3087,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1064,Z2064,(R u62 (R Z3201 u61 61) 62)⟩,⟨(R u72 Z401 72),Z1277,Z2232,Z3547⟩,⟨Z606,(R (R Z1495 u95 95) u125 125),Z2623,Z3789⟩,⟨(R u72 Z814 72),(R u34 Z1800 34),Z2878,Z4044⟩⟩,⟨⟨(R (R Z164 u2 2) u8 8),(R u82 Z1108 82),Z2103,Z3318⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),Z2281,Z3613⟩,⟨(R u15 Z633 15),Z1527,Z2665,Z3830⟩,⟨Z936,Z1852,(R (R Z2933 u59 59) u61 61),Z4075⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1176 u88 88) u95 95),(R u98 Z2158 98),Z3424⟩,⟨Z512,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2328 u125 125),Z3670⟩,⟨Z674,(R Z1629 u31 31),(R Z2699 u114 114),Z3875⟩,⟨(R Z966 u81 81),Z1905,(R u62 Z2972 62),Z4153⟩⟩,⟨⟨Z293,Z1239,Z2201,Z3496⟩,⟨Z546,Z1414,Z2488,Z3724⟩,⟨Z721,Z1746,(R (R Z2752 u119 119) u125 125),Z3936⟩,⟨Z1027,(R u98 Z1950 98),(R Z3096 u59 59),Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1071 u81 81),Z2076,Z3264⟩,⟨(R (R u72 Z405 72) u88 88),(R Z1286 u81 81),(R Z2249 u48 48),Z3572⟩,⟨(R Z615 u92 92),(R (R Z1499 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1811 34),(R Z2884 u55 55),Z4050⟩⟩,⟨⟨(R u72 Z186 72),(R u82 Z1121 82),(R Z2114 u97 97),Z3324⟩,⟨(R u65 Z449 65),Z1341,(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨Z651,Z1534,Z2678,Z3841⟩,⟨Z948,(R u39 Z1867 39),Z2946,(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1181 u95 95) u119 119),Z2170,Z3462⟩,⟨(R u15 Z519 15),Z1398,(R u62 Z2339 62),Z3684⟩,⟨Z703,(R (R (R Z1653 u88 88) u92 92) u95 95),Z2719,Z3883⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z2994,Z4160⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1251,Z2209,Z3517⟩,⟨Z558,Z1453,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3738⟩,⟨(R u15 Z726 15),(R u39 Z1763 39),(R u62 Z2762 62),Z3946⟩,⟨Z1039,(R u39 Z1971 39),(R Z3118 u123 123),Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1051,Z2011,(R u62 Z3194 62)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1262,(R Z2220 u123 123),Z3538⟩,⟨Z587,(R (R Z1470 u31 31) u61 61),Z2594,Z3763⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1780,Z2783,Z3959⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1081 18),(R Z2088 u33 33),(R u63 Z3271 63)⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),Z2259,Z3579⟩,⟨(R u15 Z620 15),(R u62 Z1504 62),Z2647,Z3809⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),(R (R Z2909 u88 88) u119 119),Z4061⟩⟩,⟨⟨(R u1 Z207 1),Z1135,(R u34 Z2128 34),Z3335⟩,⟨Z486,(R Z1362 u31 31),Z2313,Z3635⟩,⟨Z664,(R Z1552 u126 126),Z2690,Z3860⟩,⟨Z953,Z1887,(R (R Z2960 u123 123) u125 125),Z4129⟩⟩,⟨⟨(R u72 Z275 72),Z1191,(R (R Z2191 u47 47) u59 59),Z3469⟩,⟨(R u15 Z529 15),Z1404,Z2364,Z3697⟩,⟨Z713,(R u34 Z1719 34),Z2733,Z3923⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R (R Z3017 u114 114) u126 126),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1058,(R u72 Z2053 72),(R u62 (R Z3198 u61 61) 62)⟩,⟨(R u72 Z384 72),Z1268,Z2226,Z3543⟩,⟨Z595,Z1479,(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨(R u15 Z780 15),(R (R Z1794 u97 97) u103 103),(R (R Z2805 u114 114) u126 126),Z4039⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1094 18),Z2094,(R u127 Z3299 127)⟩,⟨(R u65 Z434 65),(R u82 Z1319 82),(R Z2271 u112 112),Z3594⟩,⟨(R u15 Z630 15),(R u62 Z1513 62),Z2655,Z3823⟩,⟨Z926,(R u98 Z1839 98),Z2921,(R (R Z4070 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3352⟩,⟨Z498,(R (R Z1367 u31 31) u59 59),(R Z2325 u125 125),Z3651⟩,⟨(R Z668 u79 79),Z1620,(R Z2694 u114 114),Z3868⟩,⟨Z963,(R (R Z1900 u97 97) u103 103),Z2965,(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨(R u72 Z287 72),(R Z1208 u8 8),Z2197,Z3491⟩,⟨Z536,Z1411,(R (R Z2381 u112 112) u126 126),Z3719⟩,⟨Z718,(R u98 Z1736 98),(R Z2749 u119 119),(R (R Z3931 u48 48) u112 112)⟩,⟨(R (R Z1021 u88 88) u92 92),(R u98 Z1944 98),(R Z3092 u59 59),(R (R Z1021 u88 88) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1065,Z2065,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R (R u72 Z402 72) u88 88),Z1280,Z2233,Z3553⟩,⟨(R Z612 u92 92),(R (R Z1496 u95 95) u125 125),Z2624,Z3791⟩,⟨Z815,(R u34 Z1801 34),(R Z2880 u55 55),Z4045⟩⟩,⟨⟨(R u72 Z172 72),(R u82 Z1109 82),Z2106,Z3319⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),Z2283,Z3614⟩,⟨(R u15 Z634 15),Z1528,(R Z2670 u50 50),Z3835⟩,⟨Z937,(R u39 Z1854 39),(R (R Z2934 u59 59) u61 61),Z4076⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2160 98),Z3437⟩,⟨(R u15 Z513 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2329,Z3680⟩,⟨Z675,(R Z1630 u31 31),Z2700,Z3880⟩,⟨(R Z967 u81 81),(R u34 Z1906 34),(R u62 Z2977 62),Z4154⟩⟩,⟨⟨(R Z298 u66 66),Z1242,Z2203,Z3498⟩,⟨Z547,Z1420,Z2499,Z3732⟩,⟨Z722,(R u39 Z1751 39),Z2753,Z3938⟩,⟨Z1032,Z1955,Z3109,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1072 u81 81),Z2077,(R u63 (R u62 Z3265 62) 63)⟩,⟨Z406,Z1288,Z2252,Z3574⟩,⟨(R Z616 u92 92),Z1500,(R (R Z2642 u119 119) u123 123),Z3800⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1813 34),Z2897,Z4055⟩⟩,⟨⟨(R Z191 u66 66),(R Z1126 u88 88),(R Z2115 u97 97),Z3325⟩,⟨(R u65 Z450 65),Z1343,(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨Z652,Z1538,Z2679,Z3848⟩,⟨Z949,(R u39 Z1868 39),Z2947,Z4120⟩⟩,⟨⟨(R u65 Z238 65),Z1184,Z2172,Z3463⟩,⟨Z522,Z1399,(R u62 Z2348 62),Z3686⟩,⟨Z704,(R (R (R Z1654 u88 88) u92 92) u95 95),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z2995,Z4162⟩⟩,⟨⟨(R u39 Z316 39),Z1254,Z2211,Z3521⟩,⟨(R Z559 u79 79),Z1455,Z2525,Z3739⟩,⟨(R u15 Z729 15),(R u39 Z1764 39),(R u62 Z2767 62),Z3951⟩,⟨Z1043,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3119 u92 92) u123 123),Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1052,(R u39 Z2014 39),(R u62 Z3195 62)⟩,⟨(R u72 Z329 72),Z1264,(R Z2221 u123 123),Z3539⟩,⟨Z588,(R (R Z1471 u31 31) u61 61),Z2598,Z3765⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1781,Z2789,(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1083 18),(R Z2089 u33 33),(R u63 Z3273 63)⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),Z2265,Z3582⟩,⟨(R u15 Z621 15),(R u62 Z1507 62),Z2652,Z3810⟩,⟨Z917,(R u98 Z1836 98),(R (R Z2910 u88 88) u119 119),Z4063⟩⟩,⟨⟨(R u1 Z211 1),Z1141,(R u34 Z2134 34),Z3337⟩,⟨Z488,(R (R Z1363 u31 31) u59 59),Z2317,Z3639⟩,⟨(R Z665 u79 79),Z1606,Z2691,Z3861⟩,⟨Z960,Z1888,(R (R Z2961 u123 123) u125 125),Z4131⟩⟩,⟨⟨(R u72 Z276 72),Z1197,(R (R Z2193 u47 47) u59 59),Z3472⟩,⟨(R u15 Z530 15),Z1406,(R (R Z2376 u112 112) u126 126),Z3704⟩,⟨Z714,(R u34 Z1723 34),Z2745,Z3925⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z3071,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨Z88,Z1059,(R u72 Z2056 72),(R u62 (R Z3199 u61 61) 62)⟩,⟨(R u72 Z388 72),Z1273,Z2227,Z3545⟩,⟨Z598,Z1481,(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨(R u15 Z783 15),(R (R Z1795 u97 97) u103 103),Z2859,Z4040⟩⟩,⟨⟨(R u65 Z129 65),Z1100,Z2096,(R (R Z3316 u112 112) u126 126)⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),(R Z2275 u112 112),Z3595⟩,⟨(R u15 Z631 15),(R u62 Z1515 62),Z2656,Z3826⟩,⟨Z934,(R u98 Z1841 98),Z2922,Z4073⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3378⟩,⟨(R Z509 u66 66),Z1381,(R Z2326 u125 125),Z3665⟩,⟨(R Z670 u79 79),Z1623,(R Z2696 u114 114),Z3873⟩,⟨(R Z964 u81 81),(R (R Z1901 u97 97) u103 103),(R u62 Z2966 62),(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨(R u72 Z288 72),Z1235,Z2198,Z3493⟩,⟨Z541,Z1412,(R u127 Z2420 127),Z3721⟩,⟨Z719,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3934⟩,⟨Z1023,(R u98 Z1948 98),(R Z3093 u59 59),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1069,Z2067,(R u127 Z3251 127)⟩,⟨(R (R u72 Z403 72) u88 88),(R Z1282 u81 81),Z2239,Z3559⟩,⟨Z613,(R (R Z1497 u95 95) u125 125),Z2630,Z3793⟩,⟨(R u72 Z817 72),(R u34 Z1802 34),(R Z2881 u55 55),Z4046⟩⟩,⟨⟨(R u72 Z184 72),(R u82 Z1119 82),Z2109,Z3321⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),Z2294,Z3615⟩,⟨Z643,Z1529,(R Z2671 u50 50),Z3837⟩,⟨(R Z940 u17 17),(R u39 Z1855 39),(R (R Z2935 u59 59) u61 61),Z4077⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2161 98),Z3445⟩,⟨(R u15 Z517 15),(R (R Z1393 u95 95) u123 123),(R u62 Z2335 62),Z3682⟩,⟨Z681,(R Z1631 u31 31),Z2707,Z3881⟩,⟨(R Z969 u81 81),(R u34 Z1910 34),(R u62 Z2978 62),Z4156⟩⟩,⟨⟨Z300,Z1247,Z2205,Z3500⟩,⟨Z548,Z1447,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩,⟨Z723,(R u39 Z1752 39),(R u62 Z2755 62),Z3944⟩,⟨Z1037,(R u39 Z1962 39),Z3111,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1074 u81 81),Z2080,(R u63 (R u62 Z3266 62) 63)⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),Z2253,Z3575⟩,⟨(R Z617 u92 92),Z1501,(R Z2644 u123 123),Z3801⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R Z2906 u119 119),(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨Z194,Z1129,(R u34 Z2119 34),Z3327⟩,⟨(R u65 Z452 65),Z1344,(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨Z653,Z1540,Z2680,Z3849⟩,⟨Z950,Z1872,Z2948,(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1186,Z2174,Z3464⟩,⟨(R u15 Z524 15),Z1400,(R u62 Z2349 62),Z3688⟩,⟨Z705,(R (R Z1655 u92 92) u95 95),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z3001,Z4163⟩⟩,⟨⟨(R u15 Z317 15),(R Z1256 u17 17),Z2214,Z3524⟩,⟨(R Z560 u79 79),Z1464,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3745⟩,⟨(R u15 Z735 15),(R u39 Z1765 39),(R u62 Z2768 62),(R (R Z3952 u48 48) u112 112)⟩,⟨(R Z1044 u17 17),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3120 u92 92) u123 123),(R Z1044 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
