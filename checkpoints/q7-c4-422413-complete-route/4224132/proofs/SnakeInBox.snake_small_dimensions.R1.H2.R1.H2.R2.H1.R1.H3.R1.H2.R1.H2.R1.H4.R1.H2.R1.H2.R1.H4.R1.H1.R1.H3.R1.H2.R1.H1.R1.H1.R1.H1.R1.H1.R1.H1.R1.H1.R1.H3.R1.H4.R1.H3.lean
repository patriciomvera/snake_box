import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2569631 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906480269) (lf 3457393) (lf 141838208024582)) (node (lf 118207768879239) (lf 14967087259) (lf 118207768879239) (lf 118207768879239)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033)) (node (lf 103366643826858) (lf 139104127525053) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 110511187435657) (lf 1522279351851835410) (lf 100065759117336) (lf 110511187435657)) (node (lf 1286173) (lf 6241755165) (lf 1286173) (lf 1286173)) (node (lf 131953275027600) (lf 1085498367919587536) (lf 131953275027600) (lf 131953275027600)) (node (lf 16980091037) (lf 3309861) (lf 16980091037) (lf 16980091037))) (node (node (lf 3154255887) (lf 16443482325) (lf 1884262) (lf 3154255887)) (node (lf 56628540203047) (lf 1612345848116297798) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548473) (lf 2007157) (lf 1548473) (lf 1548473)) (node (lf 1745101) (lf 3440961) (lf 1745101) (lf 1745101))) (node (node (lf 10403094675) (lf 5973401625) (lf 126456722931776) (lf 10403094675)) (node (lf 4094009387) (lf 136355549880550) (lf 4094009387) (lf 4094009387)) (node (lf 66524816023607) (lf 1693419987324829752) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638077641) (lf 3490135) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1543626759) (lf 1712209) (lf 3375481) (lf 1543626759)) (node (lf 819738705199775878) (lf 14967005339) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 62125695688745) (lf 139104396091597) (lf 62125695688745) (lf 62125695688745)) (node (lf 102816283967642) (lf 139104060407996) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 10403029131) (lf 14430134419) (lf 131951596797976) (lf 10403029131)) (node (lf 8117414157133615939732) (lf 14832738461) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12550856883) (lf 1990771) (lf 12550856883) (lf 12550856883)) (node (lf 175926223011888) (lf 3440943) (lf 175926223011888) (lf 175926223011888))) (node (node (lf 10035389090457605750796) (lf 1540279456911376406) (lf 2064508) (lf 10035389090457605750796)) (node (lf 127005875298439) (lf 131407143526567) (lf 127005875298439) (lf 127005875298439)) (node (lf 1098981675520901268) (lf 139104933028083) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6912925767) (lf 3547567) (lf 6912925767) (lf 6912925767))) (node (node (lf 12013756563) (lf 8120901705) (lf 133055269191766) (lf 12013756563)) (node (lf 26941189316623) (lf 16040960203) (lf 26941189316623) (lf 26941189316623)) (node (lf 12416639129) (lf 136905573990584) (lf 12416639129) (lf 12416639129)) (node (lf 1663051) (lf 3440993) (lf 1663051) (lf 1663051)))) (node (node (node (lf 11208351879) (lf 663569) (lf 3539321) (lf 11208351879)) (node (lf 119307817394327) (lf 122060556353690) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446953) (lf 1958119) (lf 62126769446953) (lf 62126769446953)) (node (lf 12953559227) (lf 3326211) (lf 12953559227) (lf 12953559227))) (node (node (lf 11476885643) (lf 1744981) (lf 1277980) (lf 11476885643)) (node (lf 106113677893785) (lf 193520221225040) (lf 106113677893785) (lf 106113677893785)) (node (lf 16308920467) (lf 64329148424243) (lf 16308920467) (lf 16308920467)) (node (lf 106115490054320) (lf 3309875) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 6493974569610265067656) (lf 999917878962176198) (lf 138550679928886) (lf 6493974569610265067656)) (node (lf 2751782921) (lf 1071983720075411622) (lf 2751782921) (lf 2751782921)) (node (lf 1396146124410372118) (lf 16980549875) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 127008023044231) (lf 3162443) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 954848893111279762) (lf 119311441764505) (lf 138553901154406) (lf 954848893111279762)) (node (lf 1360113478899384334) (lf 16040878251) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 136901614297241) (lf 1024059) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241755211) (lf 3539297) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 13356032135) (lf 132505178546321) (lf 102264245534736) (lf 13356032135)) (node (lf 102814874558603) (lf 1810525) (lf 102814874558603) (lf 102814874558603)) (node (lf 132503030849681) (lf 1657386792527921200) (lf 132503030849681) (lf 132503030849681)) (node (lf 16980091067) (lf 3293453) (lf 16980091067) (lf 16980091067))) (node (node (lf 9887797121271134789642) (lf 14832804051) (lf 1490998) (lf 9887797121271134789642)) (node (lf 105563922071704) (lf 1859683) (lf 105563922071704) (lf 105563922071704)) (node (lf 1515699) (lf 134156727894226) (lf 1515699) (lf 1515699)) (node (lf 696397) (lf 3473719) (lf 696397) (lf 696397))) (node (node (lf 3422724115) (lf 1777753) (lf 131953878499386) (lf 3422724115)) (node (lf 12550791339) (lf 136905372803303) (lf 12550791339) (lf 12550791339)) (node (lf 100617260679318) (lf 16712114389) (lf 100617260679318) (lf 100617260679318)) (node (lf 14027399367) (lf 3539279) (lf 14027399367) (lf 14027399367))) (node (node (lf 47832446984199) (lf 136903761928345) (lf 138555109113976) (lf 47832446984199)) (node (lf 1071953480082866342) (lf 130857723248810) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 136902151184537) (lf 8389566557) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832771277) (lf 3506535) (lf 14832771277) (lf 14832771277))))) (node (node (node (node (lf 1138823) (lf 183623811153990) (lf 3506545) (lf 1138823)) (node (lf 118209782161559) (lf 14832787611) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416622125) (lf 16980517101) (lf 35737416622125) (lf 35737416622125)) (node (lf 103366643826842) (lf 139104597410012) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 2885804043) (lf 14430150867) (lf 105563317338136) (lf 2885804043)) (node (lf 121506840682651) (lf 8389369885) (lf 121506840682651) (lf 121506840682651)) (node (lf 131954281685136) (lf 1085498367919587504) (lf 131954281685136) (lf 131954281685136)) (node (lf 1581121) (lf 3326245) (lf 1581121) (lf 1581121))) (node (node (lf 3154239499) (lf 14832803989) (lf 1966192) (lf 3154239499)) (node (lf 100617059360903) (lf 1612345848116297766) (lf 100617059360903) (lf 100617059360903)) (node (lf 2007225) (lf 68727597867123) (lf 2007225) (lf 2007225)) (node (lf 14228750536) (lf 3473729) (lf 14228750536) (lf 14228750536))) (node (node (lf 10403111059) (lf 66526426882073) (lf 131954281152576) (lf 10403111059)) (node (lf 3020251149) (lf 131957033582792) (lf 3020251149) (lf 3020251149)) (node (lf 66524279136281) (lf 136905641238745) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638143177) (lf 3539287) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 10134560903) (lf 663629) (lf 3424633) (lf 10134560903)) (node (lf 963853893275631750) (lf 14966939803) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737416622097) (lf 138554573168844) (lf 35737416622097) (lf 35737416622097)) (node (lf 1548349) (lf 1958111) (lf 1548349) (lf 1548349))) (node (node (lf 10403045515) (lf 133605092909203) (lf 133051108442136) (lf 10403045515)) (node (lf 8117414155484147122316) (lf 16980353181) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12282388627) (lf 7852679267) (lf 12282388627) (lf 12282388627)) (node (lf 175926222979120) (lf 3457327) (lf 175926222979120) (lf 175926222979120))) (node (node (lf 10035389090457605750792) (lf 1540278906820018198) (lf 105565330604086) (lf 10035389090457605750792)) (node (lf 100067236438150) (lf 1071984270166999238) (lf 100067236438150) (lf 100067236438150)) (node (lf 1396146674501828646) (lf 136905641320661) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 127008023060679) (lf 3178821) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 14161240211) (lf 5973286937) (lf 136353804124246) (lf 14161240211)) (node (lf 11142049619144025096206) (lf 16040960171) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16711622839) (lf 136904768684216) (lf 16711622839) (lf 16711622839)) (node (lf 181424519471114) (lf 3473761) (lf 181424519471114) (lf 181424519471114)))) (node (node (node (lf 13355835527) (lf 7583965201) (lf 3187075) (lf 13355835527)) (node (lf 6789122479188201341064) (lf 122060556288154) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446929) (lf 1958063) (lf 62126769446929) (lf 62126769446929)) (node (lf 106115557187741) (lf 3350935) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 13624369291) (lf 6241820755) (lf 117658213859356) (lf 13624369291)) (node (lf 106113677893777) (lf 23623073880) (lf 106113677893777) (lf 106113677893777)) (node (lf 102816619585683) (lf 7718330419) (lf 102816619585683) (lf 102816619585683)) (node (lf 106115490054304) (lf 3326259) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 7674566190327676371080) (lf 999917878962176150) (lf 105565599039546) (lf 7674566190327676371080)) (node (lf 1400875) (lf 1908841) (lf 1400875) (lf 1400875)) (node (lf 101167352135846) (lf 16443662549) (lf 101167352135846) (lf 101167352135846)) (node (lf 117661167575174) (lf 3342667) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 1237015) (lf 136903762043081) (lf 133057014022256) (lf 1237015)) (node (lf 1360112928808026126) (lf 16040681643) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12953526425) (lf 942139) (lf 12953526425) (lf 12953526425)) (node (lf 5167996941) (lf 3309923) (lf 5167996941) (lf 5167996941)))) (node (node (node (lf 84122371432583) (lf 114912656949392) (lf 117657408552976) (lf 84122371432583)) (node (lf 12550643867) (lf 8389369941) (lf 12550643867) (lf 12550643867)) (node (lf 132504104607889) (lf 1657386792527724592) (lf 132504104607889) (lf 132504104607889)) (node (lf 139100906021021) (lf 3522833) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 112159850864778) (lf 16443416787) (lf 1523770) (lf 112159850864778)) (node (lf 105563922071696) (lf 23757471843) (lf 105563922071696) (lf 105563922071696)) (node (lf 1548467) (lf 134156727894194) (lf 1548467) (lf 1548467)) (node (lf 178126521466952) (lf 3522871) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 3422740499) (lf 5973401685) (lf 133053390143546) (lf 3422740499)) (node (lf 11745452171) (lf 132506789404873) (lf 11745452171) (lf 11745452171)) (node (lf 1515577) (lf 1693419988130267224) (lf 1515577) (lf 1515577)) (node (lf 14564270279) (lf 3342675) (lf 14564270279) (lf 14564270279))) (node (node (lf 100615582834835) (lf 977398781112287384) (lf 100615582834835) (lf 100615582834835)) (node (lf 1071953480082866318) (lf 130857723052202) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1531963) (lf 8389566525) (lf 1531963) (lf 1531963)) (node (lf 15906513101) (lf 3539303) (lf 15906513101) (lf 15906513101))))) (node (node (node (node (lf 1204359) (lf 183623811153934) (lf 3309941) (lf 1204359)) (node (lf 118209782145171) (lf 14832722075) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695688749) (lf 16175177933) (lf 62125695688749) (lf 62125695688749)) (node (lf 103366643761306) (lf 139104597409980) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 5033287691) (lf 16309199059) (lf 117657945423896) (lf 5033287691)) (node (lf 121506840682645) (lf 16980353237) (lf 121506840682645) (lf 121506840682645)) (node (lf 1466419) (lf 1085498367919390896) (lf 1466419) (lf 1466419)) (node (lf 1441187618913452080) (lf 3162411) (lf 1441187618913452080) (lf 1441187618913452080))) (node (node (lf 96216999387275) (lf 1540279456911474758) (lf 1982578) (lf 96216999387275)) (node (lf 127005875364007) (lf 1612345848116068390) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548437) (lf 68727597867093) (lf 1548437) (lf 1548437)) (node (lf 1630279) (lf 3506497) (lf 1630279) (lf 1630279))) (node (node (lf 12013723795) (lf 5973385241) (lf 136352327729216) (lf 12013723795)) (node (lf 7315234859) (lf 136355080093896) (lf 7315234859) (lf 7315234859)) (node (lf 66524816023577) (lf 136905574121688) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638012041) (lf 3318163) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 11208302727) (lf 663625) (lf 3449251) (lf 11208302727)) (node (lf 10330573028832560988180) (lf 14161633435) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 62126769446959) (lf 1974511) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738222026781) (lf 1949918) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 11476787339) (lf 16309182611) (lf 136349643374616) (lf 11476787339)) (node (lf 8117414157133615890572) (lf 139103053652125) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16308953267) (lf 7852679251) (lf 16308953267) (lf 16308953267)) (node (lf 106115557171377) (lf 3506479) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 97316510998665) (lf 122610110882003) (lf 126456051843126) (lf 97316510998665)) (node (lf 126455515504774) (lf 1071984270166999206) (lf 126455515504774) (lf 126455515504774)) (node (lf 1396146674501828630) (lf 16712114419) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 118210990497927) (lf 3293509) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 14161436819) (lf 8120901657) (lf 138552827412566) (lf 14161436819)) (node (lf 1360113478899417126) (lf 15906660523) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 106115288719513) (lf 1121530463204868280) (lf 106115288719513) (lf 106115288719513)) (node (lf 1679563) (lf 3490145) (lf 1679563) (lf 1679563)))) (node (node (node (lf 11208417415) (lf 7583965201) (lf 3383707) (lf 11208417415)) (node (lf 7969822186296669536392) (lf 120960373571738) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751783057) (lf 16040911023) (lf 106114751783057) (lf 106114751783057)) (node (lf 139101174472891) (lf 3482023) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 13624500363) (lf 7852433429) (lf 131951865233436) (lf 13624500363)) (node (lf 106113677861009) (lf 23623073872) (lf 106113677861009) (lf 106113677861009)) (node (lf 133603213631667) (lf 134706483716275) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115489988768) (lf 3359031) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 7674638247921714299016) (lf 999917878962077846) (lf 117660227125306) (lf 7674638247921714299016)) (node (lf 1342104577746755594) (lf 66528037642343) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 101167352135830) (lf 139104933028053) (lf 101167352135830) (lf 101167352135830)) (node (lf 126457260597382) (lf 3359055) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 47832447000599) (lf 119311441666201) (lf 138554572243056) (lf 47832447000599)) (node (lf 97318524510375) (lf 15235375275) (lf 97318524510375) (lf 97318524510375)) (node (lf 16711688377) (lf 2072701) (lf 16711688377) (lf 16711688377)) (node (lf 14832738507) (lf 3342691) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 110510650499207) (lf 1728595) (lf 138548129792016) (lf 110510650499207)) (node (lf 12550627475) (lf 6241820701) (lf 12550627475) (lf 12550627475)) (node (lf 105564995960976) (lf 1657386792259289136) (lf 105564995960976) (lf 105564995960976)) (node (lf 16980123837) (lf 3522841) (lf 16980123837) (lf 16980123837))) (node (node (lf 112160656171146) (lf 14832836821) (lf 1572928) (lf 112160656171146)) (node (lf 19596148776) (lf 16309346531) (lf 19596148776) (lf 19596148776)) (node (lf 1466517) (lf 134156727763122) (lf 1466517) (lf 1466517)) (node (lf 1679561) (lf 3350935) (lf 1679561) (lf 1679561))) (node (node (lf 5570224147) (lf 5973401673) (lf 136351925076026) (lf 5570224147)) (node (lf 12550758539) (lf 136904835915977) (lf 12550758539) (lf 12550758539)) (node (lf 35737953558569) (lf 1693419988130267192) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638012103) (lf 3359063) (lf 15638012103) (lf 15638012103))) (node (node (lf 118207768879251) (lf 14967087315) (lf 118207768879251) (lf 118207768879251)) (node (lf 1071953480082833550) (lf 129757540335786) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 103916399583387) (lf 8389369917) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906611405) (lf 3375473) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 9799024774) (lf 183623811121166) (lf 3342709) (lf 9799024774)) (node (lf 118209782145159) (lf 14967005387) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737416622121) (lf 16980484301) (lf 35737416622121) (lf 35737416622121)) (node (lf 846779546229620890) (lf 139104597278908) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 5033517067) (lf 16309215443) (lf 126454038577176) (lf 5033517067)) (node (lf 6936696433977169445004) (lf 16980353229) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1378164162030886930) (lf 1085498367650955440) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 175926223011896) (lf 3359023) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 96216999387271) (lf 1540279456911474710) (lf 2031736) (lf 96216999387271)) (node (lf 127005338427527) (lf 1612345298024710182) (lf 127005338427527) (lf 127005338427527)) (node (lf 2007229) (lf 1675407238955417684) (lf 2007229) (lf 2007229)) (node (lf 5839069255) (lf 3522881) (lf 5839069255) (lf 5839069255))) (node (node (lf 14161207443) (lf 66526426865689) (lf 131955757547606) (lf 14161207443)) (node (lf 1433647) (lf 136355549880520) (lf 1433647) (lf 1433647)) (node (lf 12953526455) (lf 136905574121656) (lf 12953526455) (lf 12953526455)) (node (lf 8560262142083443769480) (lf 3375457) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 10134610055) (lf 925777) (lf 3506553) (lf 10134610055)) (node (lf 88520954929301) (lf 122060556353738) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695688721) (lf 16175194343) (lf 62125695688721) (lf 62125695688721)) (node (lf 68723839311901) (lf 3293443) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 13624270987) (lf 1089988771796639890) (lf 138548666662936) (lf 13624270987)) (node (lf 88521223381137) (lf 1827031) (lf 88521223381137) (lf 88521223381137)) (node (lf 16308986035) (lf 7852679219) (lf 16308986035) (lf 16308986035)) (node (lf 106115557105825) (lf 3522863) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 114910844559501) (lf 122610110881943) (lf 136351656640566) (lf 114910844559501)) (node (lf 126456052375686) (lf 1071984270166769830) (lf 126456052375686) (lf 126456052375686)) (node (lf 1396146674501730326) (lf 139104664576213) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 127007083520135) (lf 3342661) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 10537345173) (lf 136903762043093) (lf 131956831289446) (lf 10537345173)) (node (lf 1360113478899417102) (lf 15906463915) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 136902151184567) (lf 1024115) (lf 136902151184567) (lf 136902151184567)) (node (lf 1663115) (lf 3514795) (lf 1663115) (lf 1663115)))) (node (node (node (lf 13355901063) (lf 132505178579089) (lf 1179664) (lf 13355901063)) (node (lf 7969822190145161560200) (lf 122059885199514) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607919) (lf 1657386792527921232) (lf 132504104607919) (lf 132504104607919)) (node (lf 12685107357) (lf 3547567) (lf 12685107357) (lf 12685107357))) (node (node (lf 7453250302387237781643) (lf 14564368595) (lf 1425454) (lf 7453250302387237781643)) (node (lf 88521156264080) (lf 23623041104) (lf 88521156264080) (lf 88521156264080)) (node (lf 133603213598867) (lf 134706483585203) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115221553312) (lf 3424567) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 7674638256168252850316) (lf 999917328870719638) (lf 126456320278586) (lf 7674638256168252850316)) (node (lf 102816082649227) (lf 66528037642281) (lf 102816082649227) (lf 102816082649227)) (node (lf 101167352037526) (lf 16980582645) (lf 101167352037526) (lf 101167352037526)) (node (lf 126458200121478) (lf 3490127) (lf 126458200121478) (lf 126458200121478))) (node (node (lf 47832446984211) (lf 136903762026649) (lf 138554706460786) (lf 47832446984211)) (node (lf 97318524510351) (lf 130857723248842) (lf 97318524510351) (lf 97318524510351)) (node (lf 16711622809) (lf 8389566573) (lf 16711622809) (lf 16711622809)) (node (lf 15906480331) (lf 3359079) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 110511187370119) (lf 47834460741651) (lf 1245208) (lf 110511187370119)) (node (lf 12550627467) (lf 8389369933) (lf 12550627467) (lf 12550627467)) (node (lf 131954281685166) (lf 132507057856689) (lf 131954281685166) (lf 131954281685166)) (node (lf 139101174472861) (lf 3178789) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 1171471) (lf 16443449557) (lf 1753174) (lf 1171471)) (node (lf 1368103) (lf 16242229475) (lf 1368103) (lf 1368103)) (node (lf 2007219) (lf 133605831098546) (lf 2007219) (lf 2007219)) (node (lf 1745097) (lf 3375425) (lf 1745097) (lf 1745097))) (node (node (lf 10134659219) (lf 8120901719) (lf 138550948364346) (lf 10134659219)) (node (lf 102266259726474) (lf 136905372803273) (lf 102266259726474) (lf 102266259726474)) (node (lf 35737953558553) (lf 1693419988130136120) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564335817) (lf 3424599) (lf 14564335817) (lf 14564335817))) (node (node (lf 100615582834823) (lf 14967087307) (lf 100615582834823) (lf 100615582834823)) (node (lf 1071952929991475342) (lf 130857051963562) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102816351084699) (lf 139104664527069) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738445) (lf 3441009) (lf 14832738445) (lf 14832738445))))))
set_option maxRecDepth 65536 in
private def p2569631 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70a23dc20f0405 0x10541fb447d83be 0xea223fc3bf07ef 0x10541df43a9881a) (w 0xf1e1cb83c68903 0xf04241c40d0815 0x102c20683fe890b 0x121e15e82ca87ff)) (q (w 0xe9a244c2750385 0x10341f4448b882a 0xadc205c40b081b 0xd6a247c35f091b) (w 0xfdc204449185aa 0x110c10a84168927 0xe9e24083a6892b 0x3b2240c0d901fd))) (q (q (w 0x30c0ab44978182 0x4340d5449980fe 0x10d60c684348937 0x127621b80d90875) (w 0x52a24fc08104a9 0xb5c18c44a182c2 0x77c12a41098212 0xc0c19042d783b2)) (q (w 0x12961a4833c8947 0xd92253c30305ed 0xfbc1f644a985be 0xad4256c3c50957) (w 0xf5e1f783d6895f 0x9c424444b1875a 0x1226113825084e3 0xeaa259c4ad0351)))) (q (q (q (w 0xeae1e180f1072a 0xd7a1dac4150769 0xed41df44b5890a 0x10541ee44b7829e) (w 0xe5e1cb83ae87bb 0xf9a1d7c2a70385 0xf2c0dd44b987ba 0x2f41c983a28797)) (q (w 0xe8e1a483688727 0xda225dc09f0309 0x6540c144bd869a 0x60c0188180897f) (w 0x130e06c82fa8983 0xbe2262c1170361 0xeac0d444c7857a 0xf5620a83d48993))) (q (q (w 0xd241b2441587ce 0x133618483248997 0x54a1d4c3a9076d 0x10ea1dbc0c50276) (w 0xdbc1b88445026a 0x78417244cf8892 0x602172c3250646 0x552268c1910252)) (q (w 0xc9a269c07b0266 0x100226ac1df03c6 0x5040c144d7872a 0xd0c22344d98272) (w 0xe9c0d443438892 0x58421644db81de 0x58c1af44dd82be 0x138606082c689bf))))) (q (q (q (q (w 0xbe2271c1610355 0xe541e144e58606 0x62c1c343958802 0xc0c1c144018682) (w 0x13a60b0843c89cf 0xa3c1d7c2a5075d 0x274114829689d7 0xa641a083868453)) (q (w 0xe240a3838289db 0x62c180838889df 0x13ce16d832089e3 0xe1a1e8c41307a1) (w 0x58c23244f5832a 0x13e6113829689ef 0x3b227dc23d0385 0x7bc14b43a98752))) (q (q (w 0x13fe066815889fb 0x14060db81410369 0x622281c13502b1 0x8fc1c14505826a) (w 0x12ce25982b28a0f 0x100a284c215056d 0x89c129450b87de 0xa9c0f682928a1b)) (q (w 0x127e138849e8a1f 0xaca120c2410671 0xc44263451184c2 0xa5c0fa8290898f) (w 0xa5e09a833e83eb 0xb3a289c12b02a9 0xce2167c1e103b2 0x5041b44515857a)))) (q (q (q (w 0x14660c781a68a2f 0xada25ac4b5034d 0x6ca28dc2490972 0x51c0c0451d8162) (w 0x12341b0451f827e 0xbda246c2d504da 0x142c1f64521860e 0x142e0f782fe87db)) (q (w 0x80a291c3530671 0xda220ac2b7082a 0x103415945258272 0x83c18b43df87be) (w 0x141606e8504881b 0x1472293c20d056d 0xfb418b41938326 0xf3c0dd451d8566))) (q (q (w 0x14a6096833c879f 0xf82295c2990565 0x75412843e187de 0xfc41e3851887df) (w 0xeee1e483ba8a33 0x14b6128801704a5 0xdaa28cc5190565 0xfba297c2d304b2)) (q (w 0x83c18d43ef8a5a 0x14ce10782b48a63 0x54c0aa80150199 0xce409f833e8a6b) (w 0xe1a29cc2bd0a6f 0xc441c645178a2e 0xb3400c81d28a77 0xb9c16541d38596)))))) (q (q (q (q (q (w 0x14fe1a483828a7b 0x150606981e905f5 0x14a22a1c3af0a7d 0x12e41584529869a) (w 0xf340dd44b98492 0xf360f6828e8377 0xc922a2c40b06b5 0xc341c64547842e)) (q (w 0x152e09d83848a93 0x1a152c2a50705 0x7b40e1438380ca 0x153e0b284b48a9b) (w 0x54a2a8c15f0355 0x13e22a9c155002a 0x6b41db44f9855e 0xe3e1c78000835b))) (q (q (w 0x2f2000c3910001 0xe8405e4391873e 0xe6e1e4839a817b 0xe921cec3c90739) (w 0xf941cc439f8826 0xe3e1f2838e8733 0xeca0ddc3e50375 0xef400043a1877a)) (q (w 0x1403384fe8003 0xece1e381a8874b 0x9021cac3950635 0x8ec19f42398472) (w 0xc3c1c6423b8676 0xede00083f48483 0xb4c0d5848506c1 0xef619283210202)))) (q (q (q (w 0xbda1e4c1950711 0x4400343e58602 0x69c200835e87eb 0xf8c1ee83c70812) (w 0x18c01980068803 0x94c296828f0522 0x104e04080068067 0xe92242c141070d)) (q (w 0x4c12b43a580da 0x155625582b689ff 0x141a2abc4ab0569 0xb6c1654507847a) (w 0x156e09f81828ab3 0xc820dac11b0369 0xc8a0ecc1dd03b2 0x121a190c32503c2))) (q (q (w 0xaf417b44878622 0xd6a2afc3110abb 0x24000435b868e 0x15861038203004a) (w 0x92402e822107b6 0xc0c277405d848a 0xc140f682f68443 0x158e08d81b687b7)) (q (w 0x81c101802503d5 0x159e10782b68acb 0xb4c251c30d0945 0xabc11380328ad3) (w 0x15ae1ef82448067 0xaca2b6c2af0a91 0x15c60d3856f895a 0xa4a27ec09f09f9))))) (q (q (q (q (w 0xe1a2b9c09f03de 0x15841e945758332 0x6641c245618aca 0x15e619682468aef) (w 0x15ee16881dd0599 0x12ca2bec3030711 0x6741c2457f831a 0x160e0a3833a8b03)) (q (w 0x100a2c2c2a30565 0xc5e18b84038aaa 0x6122aac1d104a9 0x128a2c3c1890276) (w 0xcea0efc1df03c6 0x6122c4c351025e 0x72412240998132 0x163610e82448b17))) (q (q (w 0x139a2c7c13502a5 0xf441e5459186ae 0xc920f8c1f10aca 0x6406543cb8236) (w 0x55a1e8c2cd0596 0xda22b2c1590272 0xe040c2459384b2 0x9cc13781c28b2b)) (q (w 0xb2c0ed81d284df 0x9e413b81c28b2f 0x8f40fc847c84ef 0xd5c0b5836688fb) (w 0x14860f685208b33 0x14ea2bac3570ae9 0x5f417e459b855e 0x7b428783070712)))) (q (q (q (w 0x1676157838c8a1f 0x143e290838b0a1d 0xe34290c311057d 0x41e9459f8a1e) (w 0xf4e0b583688003 0xf4a2d0c1290305 0x7dc14743d3869a 0xa9c29f428f83fa)) (q (w 0xabc147826e8b47 0x4d40c1428f844e 0xd34097833c8b4b 0x9bc14785a28b4f) (w 0x168e0bb8368851f 0x6e410f800103d5 0x17412280250012 0xf541ee847b040e))) (q (q (w 0x83c15884b907ce 0x260a083848003 0x70a012c1350a69 0xb6406641eb860a) (w 0x11ee1f6831a85b3 0x532205c40b0565 0x5cc0d943318662 0x141604f85048973)) (q (w 0xc0c0ef85070385 0x16a60dd84048a0f 0x14f22d5c25f056d 0xada165c2cb03c6) (w 0xc2427745458a8a 0x16be1f6831c8b5b 0xda210ac2150a12 0xd441c3450986ae))))))) (q (q (q (q (q (q (w 0x16ce1a883848b63 0xada2dac14706cd 0xaf429e45af8b5e 0x5403380068a7b) (w 0x16e606980ee8b6f 0x12ca28cc2a30a31 0x113a2ddc18f0546 0x36c07d444f82ca)) (q (w 0x5942b845bd808a 0x85c266457184da 0x16fe04d8184899b 0x170611f82370671) (w 0xe1a2e1c0d90309 0x4bc0c045c58276 0xd6e2d4835a8b8f 0x124e1b084930589))) (q (q (w 0xfa41bb84830921 0xdde16a82b10a3a 0x70a1f4c30b0ab9 0xd3419d449183c6) (w 0x1a40c0451d825e 0xf9c15945a9830a 0x49c1b883468b93 0x9521d8c3b1080a)) (q (w 0x6aa202c2510b6e 0x76c0ea44b7896e 0xcfa0eac25704a6 0x89c29b45cb844e) (w 0x173e06281568b9b 0xb4225bc15f096d 0x3342b245d18196 0xe461cf83908ba7)))) (q (q (q (w 0x3b21cfc10d0aa1 0xed40a543a7874e 0x4c1684551877e 0x13540f540138022) (w 0x4e4248836683d7 0x1356183854a8923 0x12422a5c13906cd 0x17041a4833b09aa)) (q (w 0x13561a4833b0a4a 0x7de17c81f705fd 0x81a2eac041082d 0x83c18e45d78392) (w 0x176e109831c8bb3 0xb8a18bc20f062d 0xcec2a585dd83c6 0xb4c18b84428a97))) (q (q (w 0xa1c2af85970602 0xce429d8311049a 0x1242126c54b04b2 0x1704126830d07b6) (w 0x93619d85250676 0xa1e0fb830b05f1 0x124618980db01fd 0x3ec07c802b07e9)) (q (w 0xd7a1fac1850b52 0xaf4168440b8816 0x152e0a081808a4b 0x152a2cbc3f70585) (w 0xc0c191454b8272 0x170611581d48b53 0xe122efc211056d 0x6440d945e18692))))) (q (q (q (q (w 0x120618984808bc7 0x2222f2c0d905fd 0x3f22f3c2530a5a 0x3f2009c013018e) (w 0xe222f4c00f002a 0x17741b445eb875e 0x60a2f7c3670bdb 0x51c28f85f18062)) (q (w 0xb5418c45f3827e 0x16fe0cd85be8beb 0xc6a2fbc1950361 0xf1c26b81a909e2) (w 0x13c615b83f107d6 0xf6c097823b0385 0xdbc1b884450876 0x17e411084488bf3))) (q (q (w 0x13ce18784f28bf3 0x15da2fdc30d0649 0x11f4251457786ae 0x17f618183848947) (w 0x17fe1ab836d0282 0xb7c1ab83af09cd 0x180425185ff0c03 0x8640e144a38b22)) (q (w 0x17fe0cc85fc8b23 0x18060f181db090d 0x70c291c2250a45 0x1c0e781ed0c07) (w 0x181601a82bd0262 0x8ae0e8822b000d 0x15340e7822d000d 0xd4302833f0476)))) (q (q (q (w 0x7bc003454d857a 0x12c40784605845a 0x73c30285368963 0x15340fb8603057a) (w 0x14da2a6c2bd0622 0xb9a115c2bd0456 0x74c29181c307b6 0x8aa0e9c2bd0622)) (q (w 0xbfc0e984f90062 0xc615e83110a9a 0xd440e9c3710891 0x10ec1e8812d0676) (w 0x153417f80db01ba 0xaf4188803103ba 0x1c11685368457 0xaf401881cf0456))) (q (q (w 0x9320e7c34d0063 0xc601881cf057a 0x70a0e7c2bd09a9 0xfa2115c30505b6) (w 0xd4411582e7037a 0xcec11d834d07d3 0x36c2af85d1025a 0xaf41888003006a)) (q (w 0x1a11dc031090e 0xcec06f806d018e 0x148e1a6851d0672 0x4bc00380c701bd) (w 0x1b619c833b00da 0x148c036835307d1 0xaf418882d105de 0xbbe11d8031090e)))))) (q (q (q (q (q (w 0x157406f828d0305 0x4fc29b814705de 0xc4168823b00da 0x1272146c2bd0622) (w 0x112414680e706e2 0xaf4168806d06a2 0x1b6188823b0062 0xd1a11dc2990711)) (q (w 0x4141c98267080e 0xc64084836106ba 0xee41da84d70812 0x25420f81630296) (w 0x2fc07385d1002a 0x1812082c43905a2 0x4f40828437018e 0xcec092812d0272))) (q (q (w 0xb2c0f283510672 0xc0c223844305ce 0xb4c1948375039e 0xbfc018848705a2) (w 0xaf403682f90602 0x7dc18541058622 0xaf403682f9020a 0x8e42fc41058622)) (q (w 0x121c08282db0456 0xaf403682f90062 0x74c21d40318622 0x4160c8819d00db) (w 0x96412f836b088d 0x97c130842c8213 0x79613684248297 0xfba0a5c14b08d6)))) (q (q (q (w 0xe320fbc25103ba 0xb407c422b8626 0x80401d402d81fa 0x2b41c480290077) (w 0x150410240298152 0x105c2ea821101de 0xc422240ad886e 0xd9c11f81ea81fb)) (q (w 0x36428f41eb86d6 0x8fe1ac81c28473 0x9dc0bb806f012d 0x6f40e0827a812f) (w 0x99e157848884a3 0x130a146c30d07b5 0x97c0f242cb8626 0xa961a782a483cb))) (q (q (w 0x16a216dc32f0761 0xa9c28742ef861a 0xcee188853c865f 0x81a1a9c2a70b3d) (w 0xd660e482110082 0x6c21d8c00f09fd 0x59c0d843b9833a 0xfa60e482c487b7)) (q (w 0xb9a1f7c1c908e1 0x37a166c2cd0af6 0xbe417b8035806a 0x131c01a855e85cf) (w 0xb541b38446806b 0x31424842f785a6 0x10b60a185fe884b 0x60a235c0630111))))) (q (q (q (q (w 0x89c296448980c6 0x130e04d82928923 0x1a17cc2bf05f1 0xbf2263c4d30932) (w 0x60217ec2fb0a42 0x18c0c444ff826a 0x163c00a81548a1f 0x4a40aa4521826a)) (q (w 0x13ea296c0150a47 0x76e129825703b6 0x105a129c0c301fd 0x37400344fb821e) (w 0x14f606281528a6f 0x1722a0c36f0889 0x99c21f405d8392 0xb4c16281c50392))) (q (q (w 0xdbc07e454d86d6 0x157e1d581a48abb 0x54a009c38b0025 0xd5c2fe458f8256) (w 0x139618684e48b3f 0xd9a2cfc19d0b3d 0x85c0e145a98692 0xc3e18783d08ba3)) (q (w 0x6ca1e8c1950301 0x76c14845f9833a 0x76e157822703ea 0x7760ee81e304cd) (w 0xb0a0fac3a70349 0x6a2133c35d0656 0x14b40ab4291821a 0x17cc24480068587)))) (q (q (q (w 0x54c0aa8015028e 0x101a195c13f0286 0x47c02b435d8742 0xc3418183ca80af) (w 0x6ee14d81ba8743 0x16fa1d3c165034d 0x1fc16143cb81b2 0x101e01180d48587)) (q (w 0xa6e14f829b079d 0x101e076840701e1 0x6ea134c2690a4d 0x1fc0ab41bb853e) (w 0x37425d40c98192 0x149e116833c8977 0x1312089c1130bb5 0x8ea296c13b0272))) (q (q (w 0x12ac18d82b50602 0x8ee1e183c509ae 0x16c2110c2990441 0xd241c345b18342) (w 0x176e107848c8b7f 0xc3a2f9c3210bd5 0xd615e8035063e 0x150a187c1750365)) (q (w 0xc7e13c8277060e 0x17421d4c3a90941 0xc341928321054a 0xc0c2fd43258606) (w 0x85e10b85908ba3 0xe0a2c8c12d0a69 0x173c0a9802d0bd2 0x50c00445e9818a)))))))) (q (q (q (q (q (q (q (w 0x17ee03d80068013 0x17761d185dd0b51 0x17b22ffc3af070d 0x139a2f6c59906ae) (w 0xa6429946038532 0x7ae0f583228c0b 0x612191c161034d 0x181e04d80d9032e)) (q (w 0x2ea01dc03b0155 0x42c27140ab8c0e 0xf1425585de89c7 0x177c271843c8bbf) (w 0x111a303c4470872 0x10dc303860984be 0x157422040ab8156 0xadc1f383d50bae))) (q (q (w 0x35c26346078422 0xfc2ea843701f6 0x262303c4490c0e 0x4740cb84c701ae) (w 0x2ec05586090c0e 0x2ac20b4099882e 0x10e204cc09902d2 0x146421840ab82c2)) (q (w 0x112412f80ab01af 0x264057843d088e 0x62403f85368157 0x476269812902aa) (w 0x111404f8521000d 0x1124269836f023a 0x35a055c0ab023b 0x112421e815b04be)))) (q (q (q (w 0x26405780ab088e 0x2ae08584da8133 0x110a06bc22f0529 0xf5416f83fd0226) (w 0x7a40f682030386 0xb4c1a58337052a 0x84412c810906d2 0xf742c682948213)) (q (w 0xadc20a83e703d2 0x62c2ea80aa8227 0x6240c180d3093a 0x8440e481130212) (w 0x157422284410136 0x2640bd841706de 0x112404c8177015e 0x4260e484e08157))) (q (q (w 0x9dc00083050885 0xbec19a836904b2 0x44e194817f05fe 0x15aa0bfc0d90b0d) (w 0x169c1b4821d04b2 0x111422081c9069a 0x5dc04c836f0aba 0xa8c21840998132)) (q (w 0x2660558099045f 0x71c12e820d0a35 0x26604c84488157 0x4a40aa807f000d) (w 0x10f20e3c4d3013e 0x6bc07d40998132 0x97c1594295830a 0x604089829485ff))))) (q (q (q (q (w 0xfc21b849d03d2 0xf542eb83590406 0x8440e482b507ce 0x15741b78441088a) (w 0x11240c8822f082e 0x2d4058817b02f2 0x110c29681808227 0xd641bb8437093a)) (q (w 0xacc1f383d50422 0x105c2ae825f0882 0x11240c88447045e 0x2d4058817b0226) (w 0x4bc22240998132 0x44e224836f0163 0x11140bcc36f0891 0xa040c18147067a))) (q (q (w 0x26604c811304fa 0x9ea089c28109b1 0xd9c11e81e983c6 0x113c210422f86d2) (w 0x13dc211423d89ba 0x1d420f429589ba 0x10bc1b7842a866b 0xd2e1ab85a2866f)) (q (w 0xaca1acc59707cd 0x120c255835f09da 0x110a1bbc3c1078a 0xcac1c244158606) (w 0x5a40aa44218332 0xd0414c840a8857 0x602227c3850712 0x9dc1a541818b72)))) (q (q (q (w 0xe2c04c834b860e 0x131e1c580990aee 0xf0c26dc4d70a61 0x60a26ec10d0352) (w 0x15da276c3890502 0x83c27844f78696 0x156c1c34521821a 0x66e155819b0136)) (q (w 0x14de12f85210885 0x434107823b0935 0x8ee21c81610886 0x111c11d83810a6d) (w 0x15ba11dc4370606 0x58429b81a70532 0x664227453784be 0x111c21c825f02c2))) (q (q (w 0x264263843d0476 0x434298423b8716 0x131e0f782fa889f 0x12ac18e852f056d) (w 0x6a41e183c509ae 0xb0a1e1c10d041e 0x12ec00342c382e2 0x71e0e385a08a5f)) (q (w 0x71a298c553000d 0x71e1c580990332 0x1c2b5c1290aa5 0x71c11d44bb8976) (w 0x14ca0e3c23b02d2 0x103211dc44f07da 0x10f21f6c53307da 0x12b424d440d821a)))))) (q (q (q (q (q (w 0x65c2ad456f8a66 0x1636157843e8ab7 0xe2c2f941c7838e 0x137422145978606) (w 0x14fc251818b0602 0xaac1b984450b7e 0x10dc036843b0176 0x12c42eb45a3838e)) (q (w 0x128c22144b18182 0x4222f9c10d0b73 0x73c26a84410572 0xdcc1df844507ee) (w 0x10c40c685f30352 0x10dc036843b0872 0x71c21f85a3015e 0x97c2ef84e28b47))) (q (q (w 0x10dc21c8447082e 0xaca271c5a3087e 0xd0429b84ab0c06 0x69c25a8449078a) (w 0x63412f81610a32 0x10c422384390876 0x10dc2d184e3015e 0x138e21e81c7087e)) (q (w 0x107229bc1c70875 0xb4c10a45a386e2 0x177e1d185a904b2 0xd242ef84e70885) (w 0x105c2f984450556 0x5c40e983730176 0x139e21b84e30a6e 0x10c40c683c30b71)))) (q (q (q (w 0x14dc0e984e7015e 0x138e2718171086e 0xe5c1ea83030159 0x13c41f883e70886) (w 0x97c10882ab056e 0xe2c223841703a6 0x10fc271843b0176 0x8242b440ad838e)) (q (w 0x9a415b844306b6 0xa7424184ab0a42 0xf041e282990542 0x6a4259844906e6) (w 0x111c0c6825f06e2 0x10ec05680af0862 0x71c21b843f09c6 0x2be15281c2815b))) (q (q (w 0x11241b983250889 0x42c20b844306e2 0x10ec0568101021a 0xe8a056c1c7086e) (w 0x2b421e40bb863e 0x2fc0ad8156815b 0x2b20e3c0f10356 0x7fc13b40ad855e)) (q (w 0x156c05480a706d2 0x29e0378177032e 0x2a61be83790969 0x80418481fb00ad) (w 0xe8c13c82770a86 0x7ee094853480af 0x29a049c13d0125 0xa8c25740a78136))))) (q (q (q (q (w 0x55c00680928403 0xda2006c07f0aa6 0x25c13b8021047e 0x8415683868043) (w 0x860bb83570342 0x8403781a10051 0xdbc22d40218556 0x1be1bb81aa8053)) (q (w 0x1332049c3030841 0x130429840978716 0x134c006852e847f 0xc0c19080ae801b) (w 0x5dc2a64097812e 0x9640d483bf07ee 0x29c21885bb031e 0x157422284410182))) (q (q (w 0x10ec21c844906de 0x110406083a8814f 0x61409280d30aba 0x16ec218809b0306) (w 0x10e4224844704be 0x29e053843f0876 0x2be16382b90a39 0x29e05680a7086d)) (q (w 0x111c12f816100dd 0x14a037c43f09ee 0x1bc21c41ff83fe 0x9a61a585e080df) (w 0x1be053806f0875 0x5c426984cf047d 0x10c404d85a0814f 0x1124223825f0b76)))) (q (q (q (w 0x32053c0a7087e 0x1fc2fd400d82e2 0x13fc09a80dd0856 0x83c201844e853b) (w 0x108418083030886 0x10fc006844704be 0x10ec0568437014e 0x2ba006c2af00de)) (q (w 0xc422080c10392 0x29e0bb84bc80df 0x2be1c583050a8d 0xdbc053c0a70889) (w 0xa8622480af04ee 0x1761ea83dd00b9 0x1024158837906bd 0x70c118805d07ce))) (q (q (w 0xb4c19382090432 0x11040e480c10926 0x58412f836f0aba 0x11241508231888e) (w 0x2bc21c843f0716 0x434221810b082e 0x17aa156c101086e 0xab42e883030432)) (q (w 0x4340808443082e 0x86621b800d0216 0xd82156c0c107d1 0x17aa158c16104be) (w 0xbbc2e8830303c2 0x112414e854083c3 0x110a14ec2190876 0xa74086843b0126))))))) (q (q (q (q (q (q (w 0xabc00684370432 0x175410884b0801b 0xecc1fd4093882e 0x62c1b7844500de) (w 0x10e421b843f0892 0x1e4011838e80df 0x7d42af805b05b6 0x110406084a1029e)) (q (w 0xd0c1a284450062 0xf041da848306be 0x58412f81a5077e 0x62c21b806f088e) (w 0x8e21f84390892 0x110c08582a1082d 0x8c0808437021a 0x110c20b80af0462))) (q (q (w 0x8c080810d0216 0x10fc21d84390892 0x8e00684370716 0x8c00681990875) (w 0x65c0064023855e 0x16ec195859280b7 0x5c4224805b0862 0xb640a9405b8046)) (q (w 0x43422181eb0252 0xe2c161805b0202 0x16e0118171086e 0x10c428c815b0239) (w 0x65c223825f0892 0x8c006805b087e 0xabc21d800d0332 0x8e1b98444801b)))) (q (q (q (w 0x16e1b982690889 0xc041af83ff089d 0xaac1c383890682 0xe22037c25f02c2) (w 0x1bc22183030556 0x1be223843f0872 0xd04255852b070d 0x6340d384b5078a)) (q (w 0x58412f806f0862 0x10e40e9805b088e 0x16e006843f086e 0x1782037c1d30019) (w 0xdcc22283c3082a 0x5c40108431031a 0x17411982448043 0x418e83fd07ba))) (q (q (w 0x72412f820f05aa 0xaac2bf84308003 0x110c18183890532 0xc4220825f0002) (w 0x165c22140af888a 0xdcc0578101021a 0x2b421b8021088e 0x1bc02d800d087e)) (q (w 0x56c01f80568043 0xf1c1cb81a501e2 0x304049810907f6 0xc426a84410572) (w 0x62c21c8373088a 0x17cc006843f0042 0x15e056843700de 0x5c41b980bb0889))))) (q (q (q (q (w 0x15e006806f00ae 0x68421882210afd 0x110412f80010886 0x105a02dc4450062) (w 0x4340858443012e 0xdcc222805b0202 0x10dc1c58057088e 0x1bc010800d087e)) (q (w 0x861c582e6801b 0x3621e82af0019 0x114a02bc34d06cd 0x175c220405b86e2) (w 0x25e27d844280df 0x160a056c39701e2 0x64425c40af8276 0x42e05a85628177))) (q (q (w 0x11dc258803508e1 0x8441b8837308a2 0xd608084370b46 0x47600681050365) (w 0x24c22080310045 0xebc2d6821a8127 0xc0c1c585d10642 0xc06582ce82e3)) (q (w 0xbec15f80df09e6 0xe1413f83af06a2 0xe2c0b881af0712 0x10ea065c3030042) (w 0x10dc2ea843f006a 0x6c4157800d016a 0x47405a80cb020a 0x25c0494035801a)))) (q (q (q (w 0x482049c4390876 0x24c21f4097816a 0x47405a8035055e 0x11da01ac00d086e) (w 0x117a049c37306e2 0xd2014c0930052 0x2ea01ac00d02e6 0x6440d84093816a)) (q (w 0x4fc27640bb82e6 0xd40ca8303070a 0xe5c0c040cb801a 0xad423483f1025e) (w 0x106c151821106de 0x1754157846d0866 0x32c0c881b30132 0x2ec080838b0326))) (q (q (w 0x3421b80350126 0x6c2049c00d02e6 0x340c881b3012e 0x340b98093006a) (w 0x24e2ae8448806b 0x14d204bc1050019 0x155c1d640938126 0x13cc05f80eb0412)) (q (w 0xbec15f815301a6 0x9fc1d78351027e 0x841c483850532 0x40421b838b0606) (w 0x175404980218362 0x25c21b81b3016a 0x133c006803502da 0x6cc05a85d50042)))))) (q (q (q (q (q (w 0x3401a816d012e 0x6c405a8121086e 0xd40b680970366 0x64425d4021801a) (w 0xd40b6802109a6 0x4223400d801a 0x6221843f0882 0xd5c010c22f070d)) (q (w 0x6c408d80b6806b 0xdcc23940938366 0x554244823e812f 0x8c21d40998252) (w 0xe1421083510177 0xfac26b831b0602 0x3420f826d056e 0x111c1578034817f))) (q (q (w 0x110c080820f017e 0xd600680930362 0x72416a80e90589 0xc4220806f0002) (w 0xdcc1ea83f7088a 0x110c10782b707ce 0x621f84470876 0xd2018c3010a85)) (q (w 0xd60738167033a 0x2f2037c2d50429 0x3440f980390732 0x124102802701c6) (w 0xf5407880ef0096 0xfc41f383970736 0x167c223826d056e 0x175420b82110242)))) (q (q (q (w 0x6cc0d880b30202 0xd40cf80a102ce 0x10f4073800d083e 0xd60b58508804f) (w 0x11b201cc09900d9 0xe2024c42f04c2 0x644036403982ce 0x9e013843d0072)) (q (w 0xa5a01cc19d0b7d 0x9c29d404b85e2 0x640ea40938346 0x1642050c15704ae) (w 0x39c0d180270a76 0x11741b884788167 0x159400c85d2817b 0x6442f880068033))) (q (q (w 0x28205fc12909a2 0xc418b40a1844e 0xe8c17b825903c6 0x167c22183490b52) (w 0x24c011844102de 0x110a018c06d0876 0x2cc0ad85490bb6 0xc422381a3004e)) (q (w 0x10ec01180930882 0x59c04980e703f6 0xc603d85128047 0x177203dc023083d) (w 0xebc01c40b382da 0x5b42d480b305ba 0x5b404180a08073 0x2ce10785d68143))))) (q (q (q (q (w 0x10fa01cc59f0071 0x32e223825f0142 0x152406580a10001 0x1b40d180270072) (w 0x605d809300f6 0x4a429a80c9017d 0x420f816d09a6 0x119a000c0e70046)) (q (w 0x1242011c42904c2 0xc542f44027855e 0x1ee14281848073 0x1102049c1670bf1) (w 0x72422b40a18392 0x32612f8454817f 0x32e000822b086d 0x34621b81170a01))) (q (q (w 0x10da06fc25f08d9 0x6741ed40018002 0x326064845c81c7 0x3b2074c0f5050d) (w 0x12ac2b340eb881a 0x336066850281df 0x16ba08ec0ef0789 0x10f416a810d041e)) (q (w 0x5b622080cb086e 0x9520b7c083083d 0x9b421f816f0032 0x660b6825904be) (w 0x5b61f383dd0b15 0x142a00cc0190885 0x5c6189816f81b6 0x16f200cc22b0031)))) (q (q (q (w 0x6422341818626 0x17120c6c5490033 0xdc405f4193827e 0x1ac19f40bf87de) (w 0x4341d5406980d2 0xcd421f406b8936 0x14e01e8052832f 0xe320cfc2950895)) (q (w 0x73424f41a1801a 0x69610784428347 0xfd20e6c43508c5 0x6ac0d381010316) (w 0x7ce15c835883d7 0x10e20fac00f04a5 0x440674197832e 0x99413583ce8023))) (q (q (w 0x141d281d483f7 0xf1c1cb81c6840b 0x47608e849a838f 0x49a10ac2eb0a3d) (w 0xa42093c34706ba 0xafc0b7418f831e 0x8661ee824682df 0x22a099c1330a1d)) (q (w 0x3c24041f583ea 0x86e1ab8516801f 0xd9a118c4a3088d 0x8f40cf423383c6) (w 0x7de0fb8364833f 0x8fe1ab854b06d1 0x94e0a3813b0679 0x16d2132c15b0add))))))))) (q (q (q (q (q (q (q (q (w 0x5d402b42698282 0x3ec00880f880af 0x36418981ea8023 0xc1c0f682ca81f3) (w 0x3ec13b823e81f7 0x147c1c240fb81b2 0x9dc1b641eb8332 0x9ae0f684c2847f)) (q (w 0x9140dc821f0ac1 0xf9c1ea83dd00ba 0x48a02ec1c9056e 0xb601680ff008a) (w 0x252076c10d01d9 0x6f40d1401f803e 0x48e23d82b4812b 0x15dc1ab8307047d))) (q (q (w 0x104413341a382ee 0xc4c2f241b987f6 0x87e2068442837b 0x2620cdc19b016d) (w 0xbe204cc1670322 0x4fc0a9853d01ea 0xe2c1a8800901c6 0x9f419c40f5870a)) (q (w 0x3d60ce80f4847f 0xc04091c4950245 0x131407181150202 0x64c14c80f5033a) (w 0x1314221816702a6 0xea0a9c167033a 0x18c02f814906fe 0x4ac0188155016e)))) (q (q (q (w 0xd440b7403b800e 0x2da02fc38b070e 0xdfc0a480a5011e 0x48a02fc15500be) (w 0x40402f81930532 0x30c262803b018a 0x59c071811502a6 0x3d40ce83010126)) (q (w 0x17c096809680c7 0x31401d806308b2 0x131408a81530186 0x674049816701c6) (w 0x2f201dc09901ea 0x10aa02fc03b0132 0xec0744063825a 0x4ec09683db057e))) (q (q (w 0x55c0aa85cf0a5a 0x11c2047c1670716 0x1072049c45706e2 0x25e06f847500de) (w 0x116420c80c900dd 0xabc049809706e2 0x40404c803b00be 0x7a202fc115022e)) (q (w 0x15c15782250122 0x264014852907a6 0x8202bc08f00be 0xd41ab824f0122) (w 0x59c0d7805f00ae 0x97c2c24021811e 0x8408281b0806b 0x7f406b402182ce))))) (q (q (q (q (w 0xbc17d830b0382 0x1094015803b01ee 0x23c24c8083000e 0xe2c01c81170b1e) (w 0x8429e812d018a 0xe14014402b82ce 0x7d400b82d105da 0x163c0d680990116)) (q (w 0xac29e812d027e 0x3141c58039011e 0x5e15781670042 0x51c0d685ef00bd) (w 0x5c06881b70366 0x600080e702ce 0x5e13080750491 0x6541e8807b0325))) (q (q (w 0x4cc033804a8043 0x5540a085a48053 0xb24066402b826a 0x56401580690626) (w 0xa609a80050052 0x17fa015c5510935 0x15e2017c1bf06aa 0x89419e403987ba)) (q (w 0x5a4018403b869e 0x12e0b585ec8063 0x14aa02bc0850409 0x164093405f87ce) (w 0x137c046814d046a 0xe74131807502c6 0xf7420483e30776 0xefc12c821880b3)))) (q (q (q (w 0x1be200824680cf 0x60c27a82830679 0x97c205407b832a 0x21627484388107) (w 0x10f40d384ad05fd 0x600080ca8117 0x2361fb80bf0581 0x1232042c085088d)) (q (w 0x176c231408f82ca 0x24623084650846 0x149a04bc1630bb5 0x17428d4099826e) (w 0x2de1b9843a814b 0x2f613481cf05c5 0x92a05fc1390949 0xb041fc83e1032e))) (q (q (w 0xfb423740c38392 0x5dc26a82b90186 0x2fc21f821d02d6 0xe8c16981dd05ba) (w 0x109a061c0bb0996 0x162c123844d00ea 0x166405f821d07be 0x10fc11782990176)) (q (w 0x180413c827303c6 0x152414c80c304b2 0xc041d780bb0692 0x2203ac0bb0bc2) (w 0xe8a004c0750702 0x242d4807583c6 0x2603680bb075e 0x8ba061c0bf0745)))))) (q (q (q (q (q (w 0xabc0618277017e 0x2413e82a70692 0x4e411740bf8176 0xabc13e833d0187) (w 0x1722062c0090176 0xd9c169808d811a 0xa6412c80c502ee 0x8fc15c82af087e)) (q (w 0x9f405d85150126 0x232062c0bf0012 0xd940bb82d30092 0xae404980c506d2) (w 0x10fc14c823f0a2a 0x10ec1b880bb055e 0xd3405f800904fa 0xd3412640098176))) (q (q (w 0x7c4101408d857a 0x9a403a80bc8127 0x14fc2df83030282 0x2605d800900da) (w 0x159a03ac0a10489 0x36c01640bd82da 0xadc106829a805b 0x43c25840bf8566)) (q (w 0x50c24240418082 0x1415785c0818b 0xed419882468193 0x5041d140cb87ba) (w 0x10142bd40cd8b7e 0xaf415781cb0c02 0x1f420940d18622 0x37e188852481af)))) (q (q (q (w 0x38e15782270761 0x153a074c1910b8d 0x31c16640f583ca 0x41615584c281ef) (w 0x8606c80210379 0xe22007c015001d 0x152c29e410f850a 0x111208bc0d90252)) (q (w 0x135422240df81be 0x49e2e584448247 0x14ea094c0d901d1 0x170c01082bf0502) (w 0x8e4094819509ea 0x4a61ec82068043 0x1c2061c3570185 0x522030c24300c2))) (q (q (w 0xc3c051806102ea 0x6541ab80c30306 0x8541e440618aea 0x4bc03d407189ea) (w 0x84428d407b86a2 0x421c40a38392 0x46c21681b08187 0xadc06583e68257)) (q (w 0x111c0b181a5091e 0x65c03d8445083e 0x10fc03080c30296 0x4ae0ca812b0002) (w 0xd04065805f09e9 0x32e095819a80bf 0x65c223805f0815 0x11140ad80c3087e))))) (q (q (q (q (w 0x50c27a829900f6 0x6cc03080010296 0x68202fc1950196 0x482030c05f0042) (w 0x6cc05a85f70042 0xc3402f819502e6 0x9bc284405f80c2 0x106109804080c3)) (q (w 0x178a03dc0c90889 0x182061c00902ea 0x5d42bb805f060e 0xdcc21d817900c3) (w 0x166c02f40c9888a 0x123c22080bb0686 0x69404b826d02c6 0x11142218447083e))) (q (q (w 0x32405a80010872 0x111205dc5d50236 0x4b422240c9844e 0x46e09884448197) (w 0x1112090c34d0889 0xcf4222412b86a2 0x4be15e8444825b 0x1112098c3490889)) (q (w 0x4d42224133845a 0x4de27c8444826b 0x11120a4c329057d 0x121c222414d8a7e) (w 0x556152844482a7 0xd4a0abc28f0889 0x9422241598652 0x58e19d8444804b)))) (q (q (q (w 0x11120b3c5cd0889 0x9c222416d849a 0x5be2f08444804f 0x11120b9c5a70889) (w 0x76c22241758a86 0x60e2c4844482ef 0x11120c8c32905f9 0x73c22241958b7e)) (q (w 0x2be05784448337 0x1112034c0690889 0x8fc222419d84a6 0x69e19483368343) (w 0x1112014c0290889 0xcc222403b8076 0x6b62d884448067 0x111204cc0990889))) (q (q (w 0x3a422240d181a2 0x336066844481d3 0x11120d7c5050889 0x38c22241b38a1a) (w 0x6de2d9844481c7 0x1112031c0630889 0x23422241bf8a72 0x2ee19480ba811b)) (q (w 0x15620e0c1cd08b1 0x1940bb41cb83b2 0x70a034c12700d2 0xa3418181550396) (w 0x77c2544127825e 0x72e18181750262 0x12fa06ac0e501a9 0x88424a4125824a))))))) (q (q (q (q (q (q (w 0xd415b82b30892 0xdbc074403584be 0x10ec0738449093a 0x15aa010c43b0042) (w 0x51c09640e982d6 0x4040c581e0828f 0x5860b081ab0646 0xb5405e832d0a89)) (q (w 0xba40f540bd841e 0x5e4157838d05e6 0x2ec05c416b816e 0xfc2ea805300aa) (w 0x31c0a44053807a 0x1562408007037a 0x2ee0e1822309d5 0xb5c04a801d00a5))) (q (q (w 0x10dc0ac80bb0baa 0x41401f822900aa 0xabc0bc80b702d6 0x2dc0b58229000e) (w 0xbcc0c4401d855e 0x1c04e822900ca 0x7415780b70b3a 0x54409280ea80ab)) (q (w 0xeec22184410182 0x82415a83f1072e 0x414149829900a6 0x1cc2c380d305e6) (w 0x10dc21c80810016 0x7402a8087001e 0xabc0ac8311061a 0x11f42f3406582f2)))) (q (q (q (w 0x14e04d828300a6 0xfc05c811f00a1 0x14c038803d0baa 0xc340ac80650136) (w 0x21c0028179055e 0x3c21b80810016 0x10ec2ce801d00aa 0x16540c8400586e6)) (q (w 0x2dc06e809f0ae6 0x5e4157800503de 0x2e1208162800b 0x54c005836302d9) (w 0xc2aa81d101a2 0xb92005c12f055e 0x3e1c58303024e 0x3f4220805d0145))) (q (q (w 0x111c12f80b7082e 0x105a00ec2af087e 0x76004801d0422 0x37a01ec261056d) (w 0x2e005801503a2 0x7fa014c0290719 0xabc0d9403f83f2 0x14e18a80f680a3)) (q (w 0x3a016c3130059 0x22c223400f8396 0x63c2184055810a 0x6d202ec43d0892) (w 0x19608580b50282 0x131a038c11905dd 0x4e4096408b81b6 0xabc12b409b8286))))) (q (q (q (q (w 0x1ee03e807a8173 0x1f610484ab0079 0x52a05dc37909bd 0x31e157804906ae) (w 0x8c0a483e507d9 0x9fc1d782df05ba 0xa641b282d30716 0x52c02480c70436)) (q (w 0x26a011c259055e 0xda410d802304fa 0x52c12c8049018e 0xdd40d34023855e) (w 0x240a540238046 0x13641b44049855e 0x31e0b981210512 0xabc0a582590092))) (q (q (w 0x9842c640238046 0x44c06240238046 0xe41f340498a46 0x69201cc5110106) (w 0x3d4247818b0afa 0xe414c806f065a 0xdbc2248023055e 0x10f4223803982ca)) (q (w 0x12421d406f8002 0xdcc224806f00e6 0x10f2024c58d06de 0x111c05b805f0072) (w 0x10fc0cb836f0892 0xef201cc2af0092 0x1f41e240498412 0xe2c1818161077a)))) (q (q (q (w 0xfc41e383a680df 0x3a01ec03d0316 0x85c00e400f8232 0xe2c1818155077a) (w 0x694047844080fb 0x8c0b2807d0886 0x1f601c844701fa 0x10f2047c2ab0359)) (q (w 0x20a03ec00100fa 0x2a42b8808386f6 0x112402d80d182ca 0x111c000802300fa) (w 0x82401e405b8b1a 0x110c18183bd09da 0x112407e84410bb6 0x4d41c5816501a2))) (q (q (w 0xe4011805b087a 0xf62c684470002 0x69428d405b8872 0x112403780fd0142) (w 0x8c11e844701a2 0xabc0cb843f0072 0x105a037c05b007a 0x28c10481a50742)) (q (w 0x28421e84410a36 0x8c037806d01fa 0xe41578197087e 0x2ec159403d807a) (w 0xf7402c83e70812 0x111c07e80a1002e 0xabc21f80390046 0x107c02d803d02f6)))))) (q (q (q (q (q (w 0x8ba011c009002f 0x15d41ab828109b2 0x5e40118017055e 0x48404c80068047) (w 0xe600480e9035e 0xa2413d84d90465 0x4840638173046e 0x240118017055e)) (q (w 0x18242c64017802e 0xf608b80b68047 0xd416980710885 0x120c25582b10ace) (w 0x10e407c83c1078a 0xf2c218803d010a 0x1634223843d016e 0x34011836f0892))) (q (q (w 0x3ec2244023802e 0x34011800906de 0xefc0b04023802e 0xf618384ee806b) (w 0x2dc0de828b02fd 0x8c0a48017001a 0x45405a85008047 0x8c00b8059803a)) (q (w 0x8202dc017001a 0x5c006805b02f6 0x6841c340218046 0x8e01080af0256) (w 0x1c02981190025 0x4bc0df81710266 0x7400b800d0042 0xb92009c021011a)))) (q (q (q (w 0x14e1c583030232 0x62c0f380670351 0xe1c0e1804f009a 0x9f41838101006e) (w 0x60406d821d0512 0x75c0f7808b008a 0x1c039803b025a 0x18c065812b0932)) (q (w 0xabc1c581690062 0xb8400b800d0042 0x3400e843d00a6 0x4c157843f002e) (w 0x84007403180da 0x4b2007c017001a 0xb400381330236 0x5c00680210256))) (q (q (w 0x136c0e0402d819e 0x96415984b307d6 0x3fc0808015003e 0x4f418082ed0022) (w 0x67404d812d036e 0xe2c14c827d075e 0xb402380230256 0x3c21e8017001a)) (q (w 0x4c0108031003a 0xefc1ee8074802b 0x40400f81a904b2 0x3fc0e1821d0b6e) (w 0x4b40c581450022 0x64c1c382ed0076 0xe2c277803d018a 0x840958017001a))))) (q (q (q (q (w 0x10f400a80030046 0xb402382af087e 0x340098031001e 0x84047801d002e) (w 0xc1c0ba400380da 0xa007c27904ee 0xa2409640038012 0x8405882390b0e)) (q (w 0x4600b800d01b2 0x16400640038006 0xe0088003002e 0x8aa006c3b70575) (w 0xc2a440118006 0x56001853a8027 0x5e105829f0569 0x5c1c981fb017d))) (q (q (w 0x460088436802f 0x14cc12c82990065 0x1fc031401d8ace 0x57408881aa803f) (w 0x4c40ab81f68043 0xf32011c0030192 0x724049402d8006 0x97412d820f0a66)) (q (w 0x740f981668063 0x28412f80a48067 0x110416a8033087e 0xce0d2844301fa) (w 0x3040198009088d 0x8ac21b80fd0882 0xc2a48003016e 0xce00182548013)))) (q (q (q (w 0x13aa01bc0030ae5 0xc0ea403b8006 0x11600184fc807b 0x25200cc0030031) (w 0xc0c640478006 0x13e0018056809b 0xa2029c00304d5 0x39c01240038006)) (q (w 0xa6073804e804b 0x4004c0090871 0xd84077840e809f 0x1242d5405785aa) (w 0x1260b084ad04be 0x53202cc10d0631 0xf1418084ab0c0a 0x8ea02dc29109ba))) (q (q (w 0x5bc031c2990602 0x110c02d818b032a 0x12ac00e405b887a 0x6402d81d2803b) (w 0x2dc004843b01fa 0x4a2004c04f0022 0xb4c02c4019838e 0x260098008809f)) (q (w 0x2c4004405982f6 0x1b60cc800880cf 0x22037c0dd0011 0x2740044071813e) (w 0x1d60c2800880e7 0x2203ec1870011 0xdc004407f82fa 0x960128008806f)))))))) (q (q (q (q (q (q (w 0x22045c32f0011 0x15dc004408d8aea 0x24e26c8008811f 0x101a022c0450011) (w 0x5cc004409580b2 0x26e0c180088133 0x2204ec3d10011 0x12fc004409f8346)) (q (w 0x2960d780088147 0x2202fc05f0011 0x16406a406180c2 0x14e029800880b3) (w 0x15a001c0030011 0x1104223808504be 0xc42b340098886 0x4ec09c81b08063))) (q (q (w 0x2be099814680af 0x25607083910129 0xefc19983f709c1 0xae060849b0056) (w 0x166072839100b1 0x10f2049c0930771 0x125c051848b006a 0x13942fe80d3027e)) (q (w 0x44224823100da 0xc042c0403586de 0x28c223813f0bea 0x13a051c44300c2) (w 0x107c047809f0602 0x10f4035839f010a 0x122c1df83fd0146 0x110c00880c101e2)))) (q (q (q (w 0x23c031808c809f 0x28421e802b010a 0x13c002843f00be 0x4401a84430892) (w 0xd60a4836f0882 0x1b404981e1043d 0x4401a81010892 0x43a01ac43906de)) (q (w 0x139418184a700fe 0x15c04e404f861a 0x3c4079810101a6 0xee408085d880af) (w 0x18e16a81b902b6 0xff40318061088d 0x15c221848b072e 0x52402f8005009e))) (q (q (w 0x11040608179006a 0x25414840578022 0x86086802101da 0x70c0598047087d) (w 0xf5c017841f0116 0xeb4042815f0316 0x304078806b0992 0xbe008843d021a)) (q (w 0x3b401080590729 0x12ac0184021821a 0x841d6803187ae 0x284015815d034a) (w 0xbc0028043087e 0x1c402780070886 0x30402b843d00e6 0xd40a480110882))))) (q (q (q (q (w 0x8600a843902f2 0x642015c2590acd 0x1d2017c1ef00de 0xdc038802f0702) (w 0x97c05e402f80de 0x159c12c8032806b 0x71c00c83f1038a 0xa40028007010e)) (q (w 0x16000843d021a 0x10fc0258035088d 0x44010802f000a 0x69422180150882) (w 0x41c00b400582f2 0x1200bc3e70206 0xbd403e40058026 0x86130851a8033))) (q (q (w 0xa6002805b0021 0x264176828300f9 0x334036838500ce 0x141a017c1230262) (w 0x8c017802904a2 0x62011c0050336 0x2241c18069015e 0x32409b8177008a)) (q (w 0xac0134019800a 0x126c1e284ab000a 0x64005c00b0122 0x110c011819f0022) (w 0x32401e4019800a 0x64002859b08d6 0x67c00284430016 0x110a005c0110046)))) (q (q (q (w 0x660cf8091023a 0x52c00c812f0135 0x8c00280110016 0x54026400b8026) (w 0xf12005c0230016 0x10f400cc49b003a 0x7600284430022 0x8e20f815f0871)) (q (w 0x5a00ec01d087a 0x5e25b814f076a 0x5a00ec0130039 0x10e422084490182) (w 0x65c0118011083e 0x54005843d003a 0x1400c80108017 0x660098442802f))) (q (q (w 0x47400c4017802e 0x10fa00cc01104c2 0x5e20f8019002e 0x10f400b815b0049) (w 0x2c00a8011000a 0x36021800c8017 0xc0c21c8049088d 0x140648098802f)) (q (w 0x110404b84468033 0x4c2218015083e 0x2c00084390032 0x2840d28020803b) (w 0x65c21f8013083e 0x540058001003a 0x2c00280a68017 0x3e0058005001e)))))) (q (q (q (q (w 0x7602e847f09c1 0x10c402e81a50401 0x3c00884430892 0x8e01883f88043) (w 0xfcc1b581bb04c9 0x42415682bb05a6 0x112422080ab0046 0x10fc0088005087a)) (q (w 0x3e00a800f0032 0x8c258800d0211 0x1e421e81a5021a 0x14007844100ee) (w 0x6421f80150022 0x3e1548052801b 0x3c13b800d0885 0x3621c800b0042))) (q (q (w 0x32010c0050071 0x142006c0210026 0x324022800b01ae 0x71400e4021800a) (w 0x1c15c80810172 0x7b4007803b02ce 0x1104010827104ea 0x324221807b008a)) (q (w 0x54008800b000a 0x3c004843e801f 0x2621c800d002a 0x1124054808300a9) (w 0x214223801704be 0x15b421f830d087a 0x1a004c00d0012 0x240528003003e)))) (q (q (q (w 0x30a001c00b000a 0x260058003016a 0x6c138803f0059 0x114003802101c6) (w 0x5400280c900f6 0x360058003016a 0x30416a80230589 0x110422384430142)) (q (w 0x400a80110872 0x10fc004800f8006 0xc0058065001a 0x110402084428013) (w 0x6421f8439082e 0x5400180010026 0x1382006c0110012 0x2e40e280ad07f6))) (q (w 0x1c06082b90102 0x1ec022844102ce 0x2c00284390192 0x5400880090baa) (w 0x3a000c0030002 0x4c000843f001a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569631 : (runProg 5 (evenMask 217) (s2569631,get4 s2569631 0) p2569631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2569631 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1950 98),Z3829,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z547,(R u109 Z2306 109),Z547,Z547⟩,⟨Z1182,Z2753,Z1182,Z1182⟩,⟨(R (R Z1495 u95 95) u125 125),Z3223,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z185,(R (R Z2089 u33 33) u45 45),Z3923,Z185⟩,⟨Z671,(R u48 Z2344 48),Z671,Z671⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z2906 u128 128),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u90 Z1545 90),Z3495,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z2160 98),(R (R Z3975 u15 15) u79 79),(R u39 Z310 39)⟩,⟨Z935,(R (R Z2615 u55 55) u59 59),Z935,Z935⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2965,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u98 Z1739 98),Z3616,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z437 65),(R u48 Z2230 48),Z4073,(R u65 Z437 65)⟩,⟨(R u18 Z1081 18),(R (R Z2695 u84 84) u114 114),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1401,(R (R Z3096 u59 59) u64 64),Z1401,Z1401⟩,⟨(R u98 Z1837 98),Z3722,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2011,Z3858,(R u1 Z99 1)⟩,⟨(R Z559 u79 79),(R u109 Z2315 109),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1189,Z2793,Z1189,Z1189⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z225 65),(R u109 Z2103 109),Z3936,(R u65 Z225 65)⟩,⟨Z720,(R u109 Z2364 109),Z720,Z720⟩,⟨(R u90 Z1262 90),Z2912,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z3539,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z2195 u47 47) u59 59),(R (R Z3980 u15 15) u79 79),(R Z377 u16 16)⟩,⟨Z963,Z2633,Z963,Z963⟩,⟨(R u90 Z1337 90),Z2992,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u39 Z1763 39),Z3620,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨(R u65 Z449 65),(R u48 Z2240 48),Z4121,(R u65 Z449 65)⟩,⟨Z1135,(R u117 Z2729 117),Z1135,Z1135⟩,⟨(R u90 Z1423 90),(R (R Z3120 u123 123) u128 128),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z1852,Z3760,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u48 (R u39 Z2020 39) 48),Z3864,(R u65 Z126 65)⟩,⟨Z598,(R (R u109 Z2325 109) u125 125),Z598,Z598⟩,⟨Z1200,(R u127 (R u117 Z2843 117) 127),Z1200,Z1200⟩,⟨(R u90 Z1527 90),Z3327,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨(R u65 Z237 65),Z2117,(R (R Z3940 u15 15) u79 79),(R u65 Z237 65)⟩,⟨Z815,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z815,Z815⟩,⟨(R u90 Z1271 90),Z2922,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3560,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z400,(R Z2217 u123 123),Z4049,Z400⟩,⟨(R u18 Z973 18),(R Z2646 u123 123),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u90 Z2998 90),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1792,Z3661,Z1792,Z1792⟩⟩,⟨⟨(R Z507 u66 66),Z2253,Z4157,(R Z507 u66 66)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u117 Z2739 117),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1430,(R u63 (R u61 Z3128 61) 63),Z1430,Z1430⟩,⟨(R u34 Z1910 34),Z3764,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2056,Z3902,(R u65 Z130 65)⟩,⟨Z652,Z2329,Z652,Z652⟩,⟨Z1218,(R (R Z2881 u55 55) u64 64),Z1218,Z1218⟩,⟨(R u90 Z1533 90),Z3378,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨(R Z272 u2 2),(R u98 Z2148 98),(R (R Z3964 u15 15) u79 79),(R Z272 u2 2)⟩,⟨(R (R Z826 u79 79) u112 112),Z2488,(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z2959 u123 123) u125 125),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u34 Z1723 34),Z3577,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨(R u1 Z414 1),Z2223,Z4061,(R u1 Z414 1)⟩,⟨(R u117 Z1064 117),Z2678,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u90 Z3007 90),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z3688,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z532,Z2269,Z4167,Z532⟩,⟨(R Z1177 u95 95),(R (R u117 Z2748 117) u125 125),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1439,(R u61 Z3183 61),Z1439,Z1439⟩,⟨(R u98 Z1942 98),Z3791,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3831,(R u65 Z24 65)⟩,⟨Z548,(R u109 Z2309 109),Z548,Z548⟩,⟨Z1184,(R u117 Z2781 117),Z1184,Z1184⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z206 1),(R u109 Z2091 109),Z3925,(R u1 Z206 1)⟩,⟨Z701,(R u48 Z2345 48),Z701,Z701⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z2907 u128 128),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z1606,Z3496,Z1606,Z1606⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z2161 98),(R (R Z3977 u15 15) u79 79),(R u39 Z316 39)⟩,⟨Z960,(R (R Z2616 u55 55) u59 59),Z960,Z960⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2966,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3617,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z443 65),Z2233,Z4075,(R u65 Z443 65)⟩,⟨(R u18 Z1082 18),(R (R Z2696 u84 84) u114 114),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1404,Z3111,Z1404,Z1404⟩,⟨(R u98 Z1839 98),Z3724,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u48 (R u39 Z2013 39) 48),Z3860,(R u65 Z116 65)⟩,⟨(R Z560 u79 79),(R u109 Z2317 109),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1190,(R (R Z2805 u86 86) u114 114),Z1190,Z1190⟩,⟨Z1500,(R u127 Z3260 127),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z231 65),Z2106,Z3937,(R u65 Z231 65)⟩,⟨Z722,(R u109 Z2365 109),Z722,Z722⟩,⟨(R u90 Z1264 90),(R u61 Z2917 61),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z3540,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z2196 u47 47) u59 59),Z4035,(R Z378 u16 16)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2641 u123 123),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2994,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1780,Z3632,Z1780,Z1780⟩⟩,⟨⟨(R u65 Z450 65),(R u48 Z2241 48),Z4122,(R u65 Z450 65)⟩,⟨(R Z1150 u31 31),(R u117 Z2730 117),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u90 Z1424 90),(R (R Z3122 u123 123) u128 128),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R (R Z1877 u33 33) u45 45) u53 53),Z3761,(R (R (R Z1877 u33 33) u45 45) u53 53),(R (R (R Z1877 u33 33) u45 45) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u39 Z2021 39),Z3866,(R u65 Z127 65)⟩,⟨Z612,(R (R u109 Z2326 109) u125 125),Z612,Z612⟩,⟨Z1202,(R u127 (R u117 Z2847 117) 127),Z1202,Z1202⟩,⟨Z1529,Z3328,Z1529,Z1529⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z2122 34),Z3950,(R u65 Z238 65)⟩,⟨Z817,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z817,Z817⟩,⟨Z1273,(R u61 Z2930 61),Z1273,Z1273⟩,⟨(R (R Z1655 u95 95) u128 128),Z3561,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z401,(R Z2219 u123 123),Z4050,Z401⟩,⟨Z1023,Z2647,Z1023,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R u90 Z3001 90),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z1794 u97 97) u103 103),Z3670,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨Z512,Z2257,Z4162,Z512⟩,⟨(R (R Z1155 u31 31) u55 55),(R u117 Z2742 117),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u90 Z1432 90),(R u63 (R u61 Z3137 61) 63),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u34 Z1912 34),Z3773,(R u34 Z1912 34),(R u34 Z1912 34)⟩⟩⟩,⟨⟨⟨Z172,(R (R Z2059 u103 103) u112 112),Z3907,Z172⟩,⟨(R u109 Z654 109),(R u48 Z2341 48),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1228,(R (R Z2883 u55 55) u64 64),Z1228,Z1228⟩,⟨Z1536,Z3399,Z1536,Z1536⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z2151 98),(R (R Z3965 u15 15) u79 79),(R (R Z296 u66 66) u86 86)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z2960 u123 123) u125 125),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3579,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u1 Z420 1),(R u48 Z2224 48),Z4062,(R u1 Z420 1)⟩,⟨(R u117 Z1065 117),Z2679,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1394,(R (R Z3092 u59 59) u64 64),Z1394,Z1394⟩,⟨(R u98 Z1827 98),Z3706,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z541,(R Z2271 u112 112),Z541,Z541⟩,⟨(R Z1179 u95 95),(R (R u117 Z2750 117) u125 125),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1447,(R u61 Z3184 61),Z1447,Z1447⟩,⟨(R u98 Z1943 98),Z3792,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3848,(R u65 Z25 65)⟩,⟨Z554,(R u109 Z2311 109),Z554,Z554⟩,⟨Z1186,(R u117 Z2782 117),Z1186,Z1186⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z207 1),(R u109 Z2096 109),Z3929,(R u1 Z207 1)⟩,⟨Z710,(R u109 Z2361 109),Z710,Z710⟩,⟨Z1235,(R Z2909 u128 128),Z1235,Z1235⟩,⟨(R (R Z1628 u31 31) u64 64),Z3517,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨Z329,(R (R Z2191 u47 47) u59 59),(R (R Z3978 u15 15) u79 79),Z329⟩,⟨Z961,(R (R Z2619 u55 55) u59 59),Z961,Z961⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2977,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z1746,Z3618,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z446 65),(R u48 Z2236 48),Z4077,(R u65 Z446 65)⟩,⟨(R u18 Z1083 18),(R (R Z2697 u84 84) u114 114),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1413,(R (R Z3118 u123 123) u128 128),Z1413,Z1413⟩,⟨(R u98 Z1841 98),Z3756,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u48 (R u39 Z2016 39) 48),Z3861,(R u65 Z117 65)⟩,⟨(R Z588 u16 16),(R u109 Z2320 109),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1191,(R u127 (R u117 Z2834 117) 127),Z1191,Z1191⟩,⟨Z1503,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1503,Z1503⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z2109 109),Z3938,(R u65 Z232 65)⟩,⟨Z723,Z2375,Z723,Z723⟩,⟨(R u90 Z1265 90),(R u61 Z2918 61),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z1643,Z3542,Z1643,Z1643⟩⟩,⟨⟨Z391,Z2197,Z4044,Z391⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2642 u123 123),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u90 Z2995 90),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1781,Z3639,Z1781,Z1781⟩⟩,⟨⟨(R u65 Z452 65),(R u48 Z2242 48),Z4123,(R u65 Z452 65)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u117 Z2733 117),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1426,(R Z3123 u128 128),Z1426,Z1426⟩,⟨(R u117 (R u109 Z1886 109) 117),Z3762,(R u117 (R u109 Z1886 109) 117),(R u117 (R u109 Z1886 109) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u48 Z2031 48),Z3881,(R u65 Z128 65)⟩,⟨Z615,(R (R u109 Z2327 109) u125 125),Z615,Z615⟩,⟨Z1216,(R u127 Z2850 127),Z1216,Z1216⟩,⟨Z1530,Z3335,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z2137 34),Z3957,(R u65 Z239 65)⟩,⟨Z820,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z820,Z820⟩,⟨Z1274,Z2947,Z1274,Z1274⟩,⟨(R (R Z1656 u95 95) u128 128),Z3572,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z402,(R Z2221 u123 123),Z4054,Z402⟩,⟨(R (R Z1048 u17 17) u53 53),Z2652,(R (R Z1048 u17 17) u53 53),(R (R Z1048 u17 17) u53 53)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3003,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z1795 u97 97) u103 103),Z3680,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨Z522,Z2258,Z4164,Z522⟩,⟨Z1156,(R u117 Z2745 117),Z1156,Z1156⟩,⟨(R u90 Z1433 90),Z3177,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u98 Z1936 98),Z3774,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨Z174,Z2064,Z3917,Z174⟩,⟨(R u109 Z663 109),(R u48 Z2342 48),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z2884 u55 55) u64 64),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u90 Z1539 90),Z3439,(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z2154 98),(R (R Z3966 u15 15) u79 79),(R (R Z298 u66 66) u86 86)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R u117 Z2525 117),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z2961 u123 123) u125 125),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u98 Z1735 98),Z3613,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u1 Z421 1),(R u48 Z2228 48),Z4063,(R u1 Z421 1)⟩,⟨(R u117 Z1069 117),Z2681,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1399,(R (R Z3093 u59 59) u64 64),Z1399,Z1399⟩,⟨(R u98 Z1828 98),Z3716,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z542,(R u109 Z2303 109),Z542,Z542⟩,⟨(R Z1180 u95 95),(R (R u117 Z2751 117) u125 125),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1481,(R u61 Z3187 61),Z1481,Z1481⟩,⟨(R u98 Z1948 98),Z3826,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3849,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z558,(R u109 Z2313 109),Z558,Z558⟩,⟨Z1187,(R u117 Z2787 117),Z1187,Z1187⟩,⟨(R Z1498 u125 125),(R (R Z3226 u125 125) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u1 Z213 1),(R u109 Z2102 109),Z3934,(R u1 Z213 1)⟩,⟨Z718,(R u109 Z2363 109),Z718,Z718⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z2910 u128 128),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z3536,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z332,(R (R Z2193 u47 47) u59 59),(R (R Z3979 u15 15) u79 79),Z332⟩,⟨Z962,(R (R Z2620 u55 55) u59 59),Z962,Z962⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2990 u26 26) u50 50),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u39 Z1751 39),Z3619,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩,⟨⟨(R u65 Z447 65),Z2239,Z4120,(R u65 Z447 65)⟩,⟨Z1129,(R (R Z2699 u84 84) u114 114),Z1129,Z1129⟩,⟨(R u90 Z1421 90),(R (R Z3119 u123 123) u128 128),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z1850,Z3758,Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u48 (R u39 Z2019 39) 48),Z3863,(R u65 Z125 65)⟩,⟨Z592,(R (R u109 Z2323 109) u125 125),Z592,Z592⟩,⟨Z1192,(R u127 Z2837 127),Z1192,Z1192⟩,⟨Z1516,Z3325,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z233 65),(R Z2114 u97 97),Z3939,(R u65 Z233 65)⟩,⟨Z814,(R u127 (R u109 Z2420 109) 127),Z814,Z814⟩,⟨(R u90 Z1268 90),(R u61 Z2919 61),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z1646,Z3543,Z1646,Z1646⟩⟩,⟨⟨Z395,Z2203,Z4048,Z395⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2645 u123 123),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2997,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1782,Z3641,Z1782,Z1782⟩⟩,⟨⟨(R u90 Z497 90),Z2252,Z4154,(R u90 Z497 90)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u117 Z2736 117),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1427,(R u63 (R u61 Z3125 61) 63),Z1427,Z1427⟩,⟨(R u117 (R u109 Z1898 109) 117),Z3763,(R u117 (R u109 Z1898 109) 117),(R u117 (R u109 Z1898 109) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2053,(R (R Z3897 u15 15) u79 79),(R u65 Z129 65)⟩,⟨Z617,(R (R u109 Z2328 109) u125 125),Z617,Z617⟩,⟨Z1217,(R (R Z2880 u55 55) u64 64),Z1217,Z1217⟩,⟨(R u90 Z1532 90),Z3339,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨Z244,(R u98 Z2145 98),(R (R Z3963 u15 15) u79 79),Z244⟩,⟨(R (R Z825 u79 79) u112 112),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1280,Z2948,Z1280,Z1280⟩,⟨(R (R Z1657 u95 95) u128 128),Z3575,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z403,(R Z2222 u123 123),Z4059,Z403⟩,⟨Z1063,Z2665,Z1063,Z1063⟩,⟨(R (R Z1392 u95 95) u123 123),(R u90 Z3004 90),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1798 u97 97) u103 103),Z3686,(R (R Z1798 u97 97) u103 103),(R (R Z1798 u97 97) u103 103)⟩⟩,⟨⟨Z528,Z2265,Z4166,Z528⟩,⟨Z1158,(R (R u117 Z2747 117) u125 125),Z1158,Z1158⟩,⟨(R u90 Z1436 90),(R u61 Z3182 61),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u98 Z1937 98),Z3784,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨Z176,Z2068,(R (R Z3919 u15 15) u79 79),Z176⟩,⟨(R u109 Z664 109),(R u48 Z2343 48),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1230 u84 84) u86 86),Z2898,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z1542,Z3488,Z1542,Z1542⟩⟩,⟨⟨Z300,(R u98 Z2157 98),(R (R Z3970 u15 15) u79 79),Z300⟩,⟨Z917,(R (R (R Z2538 u81 81) u97 97) u114 114),Z917,Z917⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2964 u123 123) u125 125),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u98 Z1736 98),Z3614,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z434 65),(R u48 Z2229 48),Z4064,(R u65 Z434 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2690,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1400,(R (R Z3094 u59 59) u64 64),Z1400,Z1400⟩,⟨(R u98 Z1836 98),Z3719,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z546,(R u109 Z2304 109),Z546,Z546⟩,⟨(R Z1181 u95 95),(R (R u117 Z2752 117) u125 125),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1490,Z3220,Z1490,Z1490⟩,⟨(R u98 Z1949 98),Z3828,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569631 ok2569631)
