import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2575824 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138550948364346) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218155) (lf 6241853525) (lf 3326211)) (node (lf 96216999387275) (lf 828762948696850582) (lf 51133398294557) (lf 3408207)) (node (lf 31337759301653) (lf 499769) (lf 860261) (lf 3506559)) (node (lf 2214846493) (lf 6241755211) (lf 134156727894194) (lf 14630469662))) (node (node (node (lf 4765048839) (lf 119861129461846) (lf 4765048839) (lf 4765048839)) (lf 92487031301390908245950482) (lf 12617996333166656798742) (lf 3408159)) (node (lf 5570224147) (lf 136901614297269) (lf 121510733455517) (lf 3244381)) (node (lf 32437673615379) (lf 1646787) (lf 15504007335) (lf 1876112)) (node (lf 417827) (lf 5436432455) (lf 139104933028083) (lf 14362001443))) (node (node (node (lf 92919001391241) (lf 15369764960) (lf 92919001391241) (lf 92919001391241)) (lf 1482805) (lf 66526426882073) (lf 3326251)) (node (lf 117108257235091) (lf 1414162721943142426) (lf 9298167940976408625308) (lf 3342697)) (node (lf 981870491076804746) (lf 6912794631) (lf 7315677227) (lf 123155503644696)) (node (lf 1026919682631073954) (lf 123709085556881) (lf 1693419988130267224) (lf 12483674170))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 16443187381) (lf 12765570287955624935450) (lf 3408193)) (node (lf 47832447049751) (lf 68723570860061) (lf 12986944728738600517712) (lf 3252619)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 7315726417) (lf 119857237147676)) (node (lf 15637749927) (lf 133605092925651) (lf 139104664527069) (lf 123157516910646)))) (node (node (node (node (lf 1597575) (lf 14631329882) (lf 1597575) (lf 1597575)) (lf 1062952877763674252) (lf 7852433429) (lf 3482023)) (node (lf 95667109314694) (lf 101167352037526) (lf 53332555767837) (lf 3162451)) (node (lf 6789122479188201341064) (lf 175925887434784) (lf 1908965) (lf 1179678)) (node (lf 6509830175) (lf 7315628109) (lf 2007157) (lf 15435874334))) (node (node (node (lf 10134610055) (lf 126458199326806) (lf 10134610055) (lf 10134610055)) (lf 133602945179827) (lf 118211594469526) (lf 3178789)) (node (lf 12013707411) (lf 136901614280857) (lf 139103322218709) (lf 3408225)) (node (lf 50031738740763) (lf 1745097) (lf 1908841) (lf 16912613500)) (node (lf 1466531) (lf 1504253957957566534) (lf 139104664576181) (lf 15033172003))) (node (node (node (lf 1138699) (lf 138553498501216) (lf 1138699) (lf 1138699)) (lf 7852171315) (lf 66526963769417) (lf 3391797)) (node (lf 954862087519248530) (lf 102816351084699) (lf 794719) (lf 3285391)) (node (lf 1286173) (lf 127008023044231) (lf 199018852991018) (lf 133051108442136)) (node (lf 1324114368157466630) (lf 1728595) (lf 16712106216) (lf 14631157850))) (node (node (lf 13624500363) (lf 1499191) (lf 120960977617098) (lf 3522881)) (node (lf 118207768879251) (lf 68723570810909) (lf 15101296848) (lf 3187075)) (node (lf 8117414155484147122316) (lf 1663051) (lf 202317388120144) (lf 126454307012636)) (node (lf 1044936279962468488) (lf 133605361377491) (lf 139104597278908) (lf 133053121708086)))) (node (node (node (node (lf 1335443) (lf 1876163) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 16443482325) (lf 3162391)) (node (lf 936836693155233932) (lf 66524279136309) (lf 68725718491165) (lf 3424599)) (node (lf 828750302635278472) (lf 811075) (lf 57731273482311) (lf 12214992950)) (node (lf 88521223381137) (lf 13758980237) (lf 68727329415253) (lf 1425443))) (node (node (node (lf 13355901063) (lf 123159932829786) (lf 13355901063) (lf 13355901063)) (lf 133603213631667) (lf 118211594469526) (lf 3326245)) (node (lf 14161207443) (lf 1531963) (lf 139103322218653) (lf 3514795)) (node (lf 102814874558611) (lf 1876181) (lf 8121032777) (lf 10939990040)) (node (lf 1417379) (lf 1712209) (lf 9298276040563618513076) (lf 15436374118))) (node (node (node (lf 5033287691) (lf 16242221170) (lf 5033287691) (lf 5033287691)) (lf 7852236853) (lf 103972048106303450790821912) (lf 3211577)) (node (lf 30238650343447) (lf 103366643761306) (lf 6376087583) (lf 3482023)) (node (lf 121506840682651) (lf 5436416071) (lf 893005) (lf 10469269532)) (node (lf 127005875314855) (lf 63228026216531) (lf 16712007864) (lf 15436464230))) (node (node (lf 95118293049483) (lf 1396146674501828646) (lf 990912328639266970) (lf 3227973)) (node (lf 118209782145171) (lf 103916399599773) (lf 15101198496) (lf 3416479)) (node (lf 18144022421519) (lf 6107521035) (lf 64329148424243) (lf 286750)) (node (lf 102816082665643) (lf 8929206034056162730178) (lf 3129438) (lf 117660227125306)))) (node (node (node (node (lf 1543626759) (lf 16241942642) (lf 1543626759) (lf 1543626759)) (lf 32439284424723) (lf 48934106587159) (lf 3293467)) (node (lf 1543675923) (lf 8120639541) (lf 123709890977997) (lf 3359067)) (node (lf 17044376608779) (lf 1859779) (lf 1612345298024710182) (lf 14362476630)) (node (lf 88521156264080) (lf 15906611405) (lf 66528305913909) (lf 12482723875))) (node (node (node (lf 92918464454791) (lf 133055537627226) (lf 92918464454791) (lf 92918464454791)) (lf 8929061901273753084066) (lf 66526963769431) (lf 3162411)) (node (lf 7748434236364146507923) (lf 32439015923739) (lf 8265136760400524181660) (lf 3359079)) (node (lf 120409073885339) (lf 6912811079) (lf 136904835670185) (lf 10201096216)) (node (lf 1876137) (lf 663625) (lf 2039929) (lf 16644333688))) (node (node (node (lf 10403029131) (lf 16913309820) (lf 10403029131) (lf 10403029131)) (lf 12148170901) (lf 51133398212635) (lf 3522875)) (node (lf 47830836371475) (lf 4094124085) (lf 1843297) (lf 3424627)) (node (lf 121506572230797) (lf 7047094345) (lf 138554371768492) (lf 102265050841116)) (node (lf 6715398561535624495238) (lf 102157552558725185994768402) (lf 1711436585663037532) (lf 102266795671606))) (node (node (lf 918828892453707914) (lf 101717107957927) (lf 53332555817037) (lf 3211591)) (node (lf 963870386017198226) (lf 139100905906333) (lf 1035953273856082082) (lf 3383707)) (node (lf 10551960966121102950414) (lf 119860459299010) (lf 1666395090623021106) (lf 12482723870)) (node (lf 783720904639398026) (lf 1744981) (lf 3227907) (lf 15369453626))))) (node (node (node (node (node (lf 1138823) (lf 14362001475) (lf 1138823) (lf 1138823)) (lf 12684992653) (lf 7852466261) (lf 3350935)) (node (lf 96216999387271) (lf 101167352135846) (lf 68725718605901) (lf 3457359)) (node (lf 84122774184073) (lf 4094107681) (lf 893029) (lf 3539327)) (node (lf 53328528793629) (lf 6241787981) (lf 134156727763122) (lf 15033171998))) (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (lf 92487031319405306755432466) (lf 12617996332616565440534) (lf 3440927)) (node (lf 3422773267) (lf 101717107875993) (lf 139103053766861) (lf 3342685)) (node (lf 50029859659795) (lf 1679555) (lf 127008828350631) (lf 15436218470)) (node (lf 811043) (lf 5436432399) (lf 136905641320661) (lf 14362632278))) (node (node (node (lf 110511187435657) (lf 126458870415456) (lf 110511187435657) (lf 110511187435657)) (lf 3825639475) (lf 66526963769429) (lf 3162419)) (node (lf 99516339658901) (lf 103916399648939) (lf 6510338139) (lf 3359083)) (node (lf 981886983818403986) (lf 98531217821732469624815622) (lf 6644391979) (lf 10201374744)) (node (lf 1368103) (lf 123709085524113) (lf 1693419988130267192) (lf 1425475))) (node (node (node (lf 13624270987) (lf 138554706460786) (lf 13624270987) (lf 13624270987)) (lf 12685058197) (lf 12765570287405265141786) (lf 3440961)) (node (lf 47832446984199) (lf 4094074909) (lf 12986944728738600517664) (lf 3375481)) (node (lf 8117288054694580748428) (lf 15638077641) (lf 893033) (lf 123155772080156)) (node (lf 12416524425) (lf 118211795902611) (lf 139104664395965) (lf 12214640694)))) (node (node (node (node (lf 1204363) (lf 15033983072) (lf 1204363) (lf 1204363)) (lf 11745452199) (lf 14832804051) (lf 3514795)) (node (lf 720655664502898824) (lf 100617260679318) (lf 68725987057741) (lf 3277139)) (node (lf 720660063086346376) (lf 581699) (lf 1941733) (lf 1179683)) (node (lf 2214830105) (lf 14027432139) (lf 68727597867123) (lf 16241279006))) (node (node (node (lf 11208351879) (lf 133055269191766) (lf 11208351879) (lf 11208351879)) (lf 102816485367955) (lf 14430126230) (lf 3195173)) (node (lf 14161191059) (lf 136901614182553) (lf 123709890928797) (lf 3440993)) (node (lf 50031738707987) (lf 1876169) (lf 8121032807) (lf 85772107743256)) (node (lf 1859747) (lf 1504253957957566478) (lf 139104933028053) (lf 15033720928))) (node (node (node (lf 1006739467) (lf 15435874405) (lf 1006739467) (lf 1006739467)) (lf 4094107701) (lf 53332287234073) (lf 3359031)) (node (lf 1237015) (lf 846779546229620890) (lf 6510338079) (lf 3375473)) (node (lf 51129505521691) (lf 1035945575462789314) (lf 199018181902378) (lf 136349643374616)) (node (lf 100617059377319) (lf 50033618231379) (lf 136905574121656) (lf 15033811040))) (node (node (lf 7453250302387237781643) (lf 31339772796967) (lf 990912328639266970) (lf 3547567)) (node (lf 100615582834823) (lf 11658900734477227950108) (lf 123709823778976) (lf 3219847)) (node (lf 8117414157133615890572) (lf 6107537483) (lf 1990771) (lf 133051376877596)) (node (lf 1400875) (lf 120410953375891) (lf 139104060407996) (lf 136351656640566)))) (node (node (node (node (lf 1597587) (lf 15435874371) (lf 1597587) (lf 1597587)) (lf 32439284441139) (lf 14832803989) (lf 3211543)) (node (lf 936836693155233928) (lf 3825655833) (lf 105180088500219139439820828) (lf 3490135)) (node (lf 828750302635262088) (lf 1630403) (lf 1612345848116297798) (lf 12483428410)) (node (lf 123705863938201) (lf 14832771277) (lf 68727329415221) (lf 1425571))) (node (node (node (lf 13356032135) (lf 14630559834) (lf 13356032135) (lf 13356032135)) (lf 133602945163411) (lf 53332287348821) (lf 3162407)) (node (lf 12013756563) (lf 33539064487979) (lf 139103053717661) (lf 3539297)) (node (lf 120407060603027) (lf 1026937276964864194) (lf 13282196222757368004680) (lf 11678187544)) (node (lf 1482915) (lf 6510223437) (lf 9150688575524852891828) (lf 16241279011))) (node (node (node (lf 2885902347) (lf 16643981413) (lf 2885902347) (lf 2885902347)) (lf 93091568025198314593337364) (lf 1794139) (lf 3359035)) (node (lf 47830836387863) (lf 846779546229620890) (lf 778327) (lf 3506545)) (node (lf 86322065875085) (lf 5973286983) (lf 8389501005) (lf 10940022812)) (node (lf 100617059360903) (lf 50033618214931) (lf 136905574121656) (lf 16241770610))) (node (node (lf 95118293082253) (lf 1396146674501828630) (lf 120410617757850) (lf 3293509)) (node (lf 118209782145159) (lf 139100906021037) (lf 1859683) (lf 3441021)) (node (lf 17044242358287) (lf 614411) (lf 1666395641519816786) (lf 1335326)) (node (lf 96218878664843) (lf 8043744303020015894674) (lf 3162371) (lf 119859250413626)))) (node (node (node (node (lf 2617368583) (lf 16643981379) (lf 2617368583) (lf 2617368583)) (lf 63225878470707) (lf 48934106488855) (lf 3490077)) (node (lf 3422724115) (lf 8120639513) (lf 139103322218715) (lf 3391835)) (node (lf 32437673631771) (lf 630857) (lf 128108608643271) (lf 14630912090)) (node (lf 123156108116120) (lf 14832738445) (lf 112434528969722038816768052) (lf 12483584058))) (node (node (node (lf 110510650499207) (lf 136354072559706) (lf 110510650499207) (lf 110510650499207)) (lf 8929043885775664726162) (lf 53332287348761) (lf 3195179)) (node (lf 46732801122323) (lf 1414163272303001642) (lf 9298167940976811344028) (lf 3424615)) (node (lf 120409073868947) (lf 56630687899719) (lf 1117020816129425608) (lf 13087473688)) (node (lf 1482925) (lf 794705) (lf 66528306077785) (lf 16912449571))) (node (node (node (lf 11476770955) (lf 133056342933606) (lf 11476770955) (lf 11476770955)) (lf 16443154611) (lf 50033349713947) (lf 3277117)) (node (lf 47832446984211) (lf 4094124061) (lf 53332555800657) (lf 3178869)) (node (lf 121508719730843) (lf 7047159881) (lf 130307430383788) (lf 10469531676)) (node (lf 8486285992611741450374) (lf 102158438002440724053245970) (lf 1711436585663037500) (lf 13087719478))) (node (node (lf 1171471) (lf 101717107957911) (lf 68725987057755) (lf 3293511)) (node (lf 963870386017198214) (lf 851282596235411612) (lf 1089996469384528034) (lf 3408255)) (node (lf 10551960965571011592206) (lf 112163810721930) (lf 134706483716275) (lf 548894)) (node (lf 837764100167843978) (lf 5973385299) (lf 3260675) (lf 126456320278586))))) (node (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 5973385237) (lf 3416479)) (node (lf 95667176464522) (lf 101167352135830) (lf 68725718605853) (lf 3490127)) (node (lf 101715094462613) (lf 499745) (lf 958565) (lf 10201727000)) (node (lf 2214846489) (lf 7315529805) (lf 1099011914909499570) (lf 827422))) (node (node (node (lf 10134560903) (lf 14362124374) (lf 10134560903) (lf 10134560903)) (lf 102816619602099) (lf 118211661586583) (lf 3490079)) (node (lf 5570256915) (lf 136901614297257) (lf 121510733389981) (lf 3318163)) (node (lf 32437673615371) (lf 1745091) (lf 15503777959) (lf 16241524850)) (node (lf 1368227) (lf 5436399631) (lf 136905641320629) (lf 14630469667))) (node (node (node (lf 900812294115631238) (lf 133055940280416) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094074931) (lf 53332287332377) (lf 3277107)) (node (lf 117108525703317) (lf 103916399648923) (lf 6510338139) (lf 3391851)) (node (lf 981886983818403978) (lf 127008023060679) (lf 199018853187658) (lf 15369175064)) (node (lf 56628540137479) (lf 123159329734856) (lf 1693419988130136120) (lf 1597614))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (lf 16443220149) (lf 121510733439179) (lf 3473729)) (node (lf 84023517546404981246148614) (lf 8389107765) (lf 12986944728738600452128) (lf 3424633)) (node (lf 8117414157133615939732) (lf 14027399305) (lf 893009) (lf 10469810204)) (node (lf 15637881001) (lf 133605361361107) (lf 139104597410012) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 1876035) (lf 1335435) (lf 1335435)) (lf 11745452175) (lf 16443416787) (lf 3547567)) (node (lf 7674566190327676371080) (lf 1515577) (lf 53332555702301) (lf 3342675)) (node (lf 828750302635278484) (lf 614467) (lf 2007269) (lf 1335440)) (node (lf 6509830173) (lf 14832738507) (lf 66528306159701) (lf 16643981342))) (node (node (node (lf 13355835527) (lf 136353804124246) (lf 13355835527) (lf 13355835527)) (lf 133603213615283) (lf 118211594469526) (lf 3260709)) (node (lf 10403111059) (lf 833265998702641304) (lf 139103322218701) (lf 3473761)) (node (lf 85232590831888008332066826) (lf 1745101) (lf 7047274569) (lf 10200793112)) (node (lf 160535408967714) (lf 1504253957957533710) (lf 139104933028021) (lf 1876003))) (node (node (node (lf 1812062219) (lf 15436914790) (lf 1812062219) (lf 1812062219)) (lf 3825639445) (lf 66526963769369) (lf 3424567)) (node (lf 17044108140563) (lf 103366643826858) (lf 6376087639) (lf 3408241)) (node (lf 85837127663781805736280084) (lf 1035937878814244998) (lf 1941613) (lf 138548666662936)) (node (lf 96218610196615) (lf 63227757764691) (lf 16712106168) (lf 1425509))) (node (node (lf 86321394720907) (lf 31339772796951) (lf 120960977617050) (lf 3178821)) (node (lf 118207768879239) (lf 103916399665309) (lf 15101296800) (lf 3375485)) (node (lf 18144022454295) (lf 630859) (lf 64329148555347) (lf 136349911810076)) (node (lf 3959775243) (lf 133605092909203) (lf 1139544861982818492) (lf 138550679928886)))) (node (node (node (node (lf 873787397950750854) (lf 15436636262) (lf 873787397950750854) (lf 873787397950750854)) (lf 32439150206995) (lf 16443416725) (lf 3244315)) (node (lf 936836693155217544) (lf 8120639543) (lf 105181121517887267174711324) (lf 3539287)) (node (lf 1269787) (lf 1663171) (lf 1612345848116297766) (lf 1179715)) (node (lf 123705863938193) (lf 15906513101) (lf 68727597867093) (lf 12214255651))) (node (node (node (lf 7305658333200028598407) (lf 15369715802) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 133603213598867) (lf 66526426882133) (lf 3211559)) (node (lf 14161240211) (lf 33539064487963) (lf 139103053652125) (lf 3309923)) (node (lf 102814874558603) (lf 1630279) (lf 136904835915977) (lf 100065759117336)) (node (lf 1417385) (lf 663629) (lf 9298262528114529304756) (lf 16241680498))) (node (node (node (lf 5033385995) (lf 16644874360) (lf 5033385995) (lf 5033385995)) (lf 12416622771) (lf 51133398278219) (lf 3391803)) (node (lf 47832447000599) (lf 102816283967642) (lf 6376054815) (lf 3359091)) (node (lf 103914386186389) (lf 7047028807) (lf 139104127393965) (lf 11678220316)) (node (lf 127005875364007) (lf 63227757748243) (lf 2072701) (lf 16644423800))) (node (node (lf 112710479126669) (lf 1396146674501730326) (lf 1810525) (lf 3342661)) (node (lf 819738705199775878) (lf 139100906021021) (lf 7718363235) (lf 3539325)) (node (lf 10551960966121102983190) (lf 6107521035) (lf 1666395641519816754) (lf 1425438)) (node (lf 102815948431499) (lf 8929188018558074372242) (lf 3187075) (lf 123157785346106)))) (node (node (node (node (lf 4764852231) (lf 16644595832) (lf 4764852231) (lf 4764852231)) (lf 63225610002451) (lf 12617996333166656897094) (lf 3522845)) (node (lf 1812127763) (lf 11511308765289750364184) (lf 123709890977949) (lf 3490139)) (node (lf 50029859676187) (lf 696393) (lf 15638257863) (lf 15033565280)) (node (lf 319523) (lf 15906480269) (lf 112434676543674628493180980) (lf 1597475))) (node (node (node (lf 92919001325703) (lf 138553095848026) (lf 92919001325703) (lf 92919001325703)) (lf 8929061900174174208146) (lf 66526426882121) (lf 3244331)) (node (lf 86321931657363) (lf 1414163272303001626) (lf 9298167940976811278492) (lf 3457383)) (node (lf 120409073868939) (lf 6912925767) (lf 1049465172316979368) (lf 117657945423896)) (node (lf 1876141) (lf 6510223437) (lf 66528305946681) (lf 16912769148))) (node (node (node (lf 13624254603) (lf 136354877866086) (lf 13624254603) (lf 13624254603)) (lf 12685090997) (lf 12765570287955625001034) (lf 3350935)) (node (lf 30238650327047) (lf 8389107771) (lf 53332555800609) (lf 3309941)) (node (lf 121508719763613) (lf 14027399367) (lf 1892527) (lf 13087506460)) (node (lf 8486322021408760414342) (lf 102158438020455122562727954) (lf 1711436585662906428) (lf 117659958689846))) (node (node (lf 2080497675) (lf 101717107859607) (lf 53332555816989) (lf 3342663)) (node (lf 963870385950048390) (lf 1135011022429913260) (lf 1876069) (lf 3441023)) (node (lf 1318945) (lf 1679437) (lf 134706483585203) (lf 1597470)) (node (lf 12684992683) (lf 6241820755) (lf 3285391) (lf 133053390143546))))) (node (node (node (node (node (lf 1335431) (lf 14630469699) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 7852499029) (lf 3449251)) (node (lf 95667176464518) (lf 828762948696850582) (lf 68725987057749) (lf 3539279)) (node (lf 101715631349911) (lf 466977) (lf 1876195) (lf 10470162460)) (node (lf 53328528793625) (lf 5436448781) (lf 133605831098546) (lf 1875998))) (node (node (node (lf 13355786375) (lf 15369683030) (lf 13355786375) (lf 13355786375)) (lf 100617462112403) (lf 14430126278) (lf 3522847)) (node (lf 5570453523) (lf 136901614297241) (lf 139103053766813) (lf 3375457)) (node (lf 50029859659787) (lf 1679561) (lf 1044962122311188646) (lf 16644178040)) (node (lf 1400995) (lf 5033746447) (lf 139104664576213) (lf 14631067738))) (node (node (node (lf 900812294652502150) (lf 136354475212896) (lf 900812294652502150) (lf 900812294652502150)) (lf 3557187605) (lf 66526426865689) (lf 3309875)) (node (lf 954862087250813074) (lf 103916399583387) (lf 6510338135) (lf 3457387)) (node (lf 981886983751221386) (lf 118210990497927) (lf 199018853187626) (lf 126454038577176)) (node (lf 1324087979878400006) (lf 114912656949392) (lf 1693419987324829752) (lf 14362722390))) (node (node (lf 13624369291) (lf 16443154581) (lf 121510733439131) (lf 3506497)) (node (lf 100615582834835) (lf 8389107741) (lf 12986944728738332016672) (lf 3449251)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 860241) (lf 15369207836)) (node (lf 15637749897) (lf 120410819158163) (lf 139104597409980) (lf 126456051843126)))) (node (node (node (node (lf 1597579) (lf 1597541) (lf 1597579) (lf 1597579)) (lf 96218677297294) (lf 14295916693) (lf 3383707)) (node (lf 936828446616682632) (lf 3825655861) (lf 68725987057693) (lf 3359063)) (node (lf 828746454143238280) (lf 680003) (lf 1892455) (lf 1425552)) (node (lf 6509830169) (lf 15906480331) (lf 66528306159669) (lf 16912449566))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (lf 102816619585683) (lf 14430027926) (lf 3309861)) (node (lf 12013723795) (lf 1116994424494424216) (lf 123709890863261) (lf 3490145)) (node (lf 85232590957988797898440714) (lf 1876173) (lf 66527500755017) (lf 10200834072)) (node (lf 1384611) (lf 1504253957554880526) (lf 139104664330421) (lf 15435874339))) (node (node (node (lf 2885804043) (lf 16241279077) (lf 2885804043) (lf 2885804043)) (lf 7852204085) (lf 66526426767385) (lf 3522871)) (node (lf 17044108140551) (lf 103366643826842) (lf 778331) (lf 3457393)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 1024109) (lf 10469228572)) (node (lf 100616656707719) (lf 63228026200147) (lf 136905574121656) (lf 1876142))) (node (node (lf 95117487743115) (lf 30239992635415) (lf 120960977551514) (lf 3195205)) (node (lf 118209782161559) (lf 139100906021045) (lf 123709823778976) (lf 3391869)) (node (lf 18144022454287) (lf 745547) (lf 64329148555315) (lf 138548935098396)) (node (lf 1342104577679573002) (lf 133605361344659) (lf 1139544861982818492) (lf 13087752250)))) (node (node (node (node (lf 1105927) (lf 16241279043) (lf 1105927) (lf 1105927)) (lf 63225878454323) (lf 1761367) (lf 3277083)) (node (lf 1204243) (lf 3825639449) (lf 123709890978005) (lf 3211609)) (node (lf 17044376608787) (lf 1728707) (lf 1612345848116068390) (lf 1597584)) (node (lf 123705863905425) (lf 14027432077) (lf 68727597867061) (lf 12215148598))) (node (node (node (lf 84122371432583) (lf 126458467762266) (lf 84122371432583) (lf 84122371432583)) (lf 6863008549520194945170) (lf 53332287348809) (lf 3309863)) (node (lf 14161436819) (lf 33539064422427) (lf 9298167940976811344076) (lf 3342691)) (node (lf 120407060603019) (lf 5839069255) (lf 136904835915945) (lf 102264782405656)) (node (lf 1482921) (lf 6510223433) (lf 9298276040562678857908) (lf 16643981347))) (node (node (node (lf 5033517067) (lf 16912449637) (lf 5033517067) (lf 5033517067)) (lf 12685058227) (lf 51133398278171) (lf 3506491)) (node (lf 30238650327059) (lf 1548349) (lf 778271) (lf 3391859)) (node (lf 103914386186381) (lf 5973352521) (lf 138554371768524) (lf 100066027552796)) (node (lf 127005875298439) (lf 63228026183699) (lf 68727329366109) (lf 16912859260))) (node (node (lf 918828891648401546) (lf 1396146124410372118) (lf 53332555817045) (lf 3162439)) (node (lf 963853893275631750) (lf 139100905971869) (lf 106994141352965631956762658) (lf 3359103)) (node (lf 10551960966121102983182) (lf 120410282221707) (lf 1666395641519685682) (lf 12214255646)) (node (lf 102816082649227) (lf 8929206032956583854226) (lf 3195139) (lf 12483076154)))) (node (node (node (node (lf 2617434119) (lf 16913031292) (lf 2617434119) (lf 2617434119)) (lf 63225878437907) (lf 12617996333166656897046) (lf 3359007)) (node (lf 3422740499) (lf 101717107974297) (lf 139103053766869) (lf 3539291)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 128108608413863) (lf 1179749)) (node (lf 352291) (lf 8707854109071898132620) (lf 112434676557187076642734132) (lf 1597603))) (node (node (node (lf 110512261111943) (lf 15033213024) (lf 110512261111943) (lf 110512261111943)) (lf 8929061901273685835922) (lf 48934106505241) (lf 3309867)) (node (lf 99516071190675) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3309929)) (node (lf 837755303000948874) (lf 5839052807) (lf 7315677259) (lf 119856968712216)) (node (lf 1876149) (lf 6510223433) (lf 66527500640313) (lf 12215238710))) (node (node (node (lf 10403045515) (lf 138553901154406) (lf 10403045515) (lf 10403045515)) (lf 12416622741) (lf 12765570287955625000986) (lf 3375425)) (node (lf 47830836371463) (lf 68723570860085) (lf 53332287299617) (lf 3342709)) (node (lf 121508719730837) (lf 15638012103) (lf 1884334) (lf 117658213859356)) (node (lf 12416524455) (lf 120410953392339) (lf 1711436585126035516) (lf 119858981978166))) (node (node (lf 2080497671) (lf 100617327796375) (lf 68725718605909) (lf 3359055)) (node (lf 1253401) (lf 1135011022027194524) (lf 827491) (lf 3473791)) (node (lf 18144022470681) (lf 5436448843) (lf 134156727894226) (lf 14362001438)) (node (lf 11611234445) (lf 7852433491) (lf 3293443) (lf 136351925076026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xea2433c3e9084d 0x211c41d84c30776 0xeec26483a88987 0xc2c188851290d3) (w 0x6740d1851490d7 0x1ae637c86b890db 0x197c30fc6f90c3d 0x211a438c17510df)) (q (w 0x1d1a439c8430a56 0x21de2958875889a 0x62443cc12902e9 0x20ec3c687ff098a) (w 0x19a6306866890f7 0x21d642e88751085 0x1b9243ec115059d 0x2206331887f8dce))) (q (q (w 0x1aaa441c1290fe9 0x1b9627386e50dce 0x22160c484cb09cd 0x1fea443c52b0b81) (w 0x1a9a444c8370252 0x1c042f8488b8c3e 0x1894447c60b111b 0x17c2449c1791123)) (q (w 0x1b8c44ac60f0dee 0x226637c86a6912f 0x17c435386f90ded 0x194a44ec4e71137) (w 0x225c2e246538df2 0x1af630486bc913f 0x225c44348a18a32 0x229644b85c29147)))) (q (q (q (w 0x11a2453c28d0509 0x1be436548a987d2 0x189e30686269157 0x1e22456c2310599) (w 0x183438148af8312 0xb6c3b048b18be2 0x32c14248b38612 0x22de076842e916b)) (q (w 0x1c7245cc12902ed 0x8d400a48bb8312 0x1ba432148bd8352 0x6b411086290c87) (w 0x230614a8270917f 0x176a461c2610b6d 0x10ba462c59705be 0xb5c43e48c786ba))) (q (q (w 0x232612a823690fb 0x232e0fe82010bcd 0x19c2466c6530cbd 0x124c18f86a10dc2) (w 0x234617a82ce919f 0x234e40287a30029 0x42246ac60f0dd9 0x1ac435748d78546)) (q (w 0x236636886828d5f 0x1932342c6b10d09 0x222c27248db8c0e 0x1bbc378866091bb) (w 0x4cc09b801491bf 0x238e37c869891c3 0x182c32b48e58d4e 0x23a6378865491cf))))) (q (q (q (q (w 0x2122473c8e70d39 0x1fca475c7f505ea 0x23863f7879b11c2 0x1e9e40487a70029) (w 0x238409c8131026a 0x23b647186ec91c3 0x23be3de881f0029 0x1eae3d5880b0029)) (q (w 0x1e6e3f7879b0029 0x18c418f86030ce9 0x1bf637e85f091e3 0xcca458c8b10c9d) (w 0x2082479c4ad0952 0x179a47ac4cf09a6 0x6fc285850d05f6 0x2c0a148f7837a))) (q (q (w 0x4c09f4143828a 0x134c3bf4145801e 0xc5c23448f989ae 0x1be432548fb862a) (w 0x220644085c48c97 0x179247ec64b0cbd 0x1a4247fc50b0a1a 0x1be434746918dce)) (q (w 0x240646d86228d1f 0x1e5e3ed87970029 0x240e3ee82951059 0x1faa251c4a30665) (w 0x24163f087dd0872 0x1bba483c68f0d4d 0x182c31249098de2 0x1f8414a88468c17)))) (q (q (q (w 0x1944375862a8c4b 0x17f43224651835a 0x7022fec62d0446 0xc7a322c8270f46) (w 0x14342f347a38cda 0x1ef40e0490b8a16 0x180c31847bd90b2 0x93433a8603835a)) (q (w 0x16842e6424d863e 0x243628685808c63 0xfac215490f8a0e 0x6940d4828a9223) (w 0xc4c18b84309227 0x245e2d08580922b 0x1a9c48cc6f90cfd 0x2476378869a9237))) (q (q (w 0x32248fc5a10b91 0x57e131841302be 0x98e3ba84d50f8d 0x20da490c4d70ee9) (w 0x1dba491c85b07a2 0x1da2492c2dd05b6 0x1ff2493c7fb05b6 0x1f5a494c76b05b6)) (q (w 0x145a495c75505ce 0x135c3c6492d8a56 0x214c328829c925f 0x1e4c3e28014853b) (w 0x245448980148ca3 0x244e27a878a8f27 0x20c2498c2590191 0x15fa499c763023a)))))) (q (q (q (q (q (w 0x10aa49ac5070a1a 0x6940ed493787c6 0x1e2408d876883b7 0x1ac438049398ff6) (w 0x142428685ca8e03 0x39c11782849277 0x182630486ce927b 0x24fe3e384390fa9)) (q (w 0x1d8c42484851061 0x1b0e37c86c29283 0x22a36cc6e70db1 0x1b5202dc05b00c2) (w 0x153c2ef40618df2 0x181630286ef1287 0xb9c2ee88df0611 0x2516295856891bf))) (q (q (w 0x1b524a3c6c30dd9 0x97416746d591aa 0x233415e48d584aa 0x17ca4a4c309119b) (w 0x4314894b8dd2 0x162c3c6494d835a 0x1b5e37886d6929f 0x24a7c94f0f1d)) (q (w 0x15da2f9c5f50be6 0x153c2ed45f58b16 0x1bb44a1495185ba 0xa4c14a874a92a7) (w 0x255e14a87be92ab 0x15124acc54f0bb1 0x183432c495b8a9e 0x19662c585dc8c1b)))) (q (q (q (w 0x19fa4aec52b0b8d 0x135c3c1467f9156 0x16242f248ab8992 0x252616d894892bf) (w 0x25862c482d70bd1 0x128a4b1c2951039 0xfac23944a3893e 0x23f413949658276)) (q (w 0x15cc2a6895e91fb 0x259e2c485e892bf 0x1b1a4b4c13b08d9 0x86c15e46c78da2) (w 0x1b1637886c492d7 0xaea4b6c40d07e9 0x1934138496f8c1a 0x10442f546078c0e))) (q (q (w 0xc5418b84728c9b 0x1a26374868892e3 0xfa423949738cda 0x1aee37386ba92eb) (w 0xcca373c4990665 0x13a4217838b06ba 0x25e6108828a92ef 0x16d24bdc1b5055d)) (q (w 0x25f62e485d104c2 0x1b9a4bfc25705f5 0x11042e246e7892e 0x257e4af85449303) (w 0x260e29485890b91 0xab24c2c5290ba1 0x79429e498784aa 0x15224c4c5c90b9a))))) (q (q (q (q (w 0x77c0ed498b8d8e 0x1cc400a41db850a 0x1bb42ef47318e76 0x252c336460f8c1e) (w 0x13e2336c31f0002 0x8644a6494b8aba 0x9942db42198426 0x6bc00a498d8bc6)) (q (w 0x1724286897c835f 0x26461b18332931f 0x13b24c9c2310515 0xb524cac4f10726) (w 0x23c40d649978462 0x266616b85ea91e3 0x266e410811f0ebd 0x13e24cec5390b91))) (q (q (w 0xcb425e44f98a0e 0xfa421544bb8976 0x267e208857e897b 0x17a24d0c3e508da) (w 0x7942e649a38936 0x17f40d641e58b92 0xe4c1cd808e8bfb 0x11cc1c6846c934b)) (q (w 0x2cc162813e934f 0x135406981749353 0x26b611885869357 0x227a4d7c6f10c41) (w 0x226c27149b18b16 0x26d648e86fa9367 0x19b24dbc5f108ba 0xdea1b8c36b06e2)))) (q (q (q (w 0x26e6236846900ce 0x2406139890102f1 0x16ca4ddc2e70611 0xc224dec25b0afa) (w 0x6541e348819102 0xcb419484e909da 0x152c15c8578937f 0x183e30786989383)) (q (w 0x246c270469988ba 0x11a4e1c3bb0756 0x27160f1802706c2 0x241e210890709cd) (w 0x19b24d7c9af0d35 0x17c24e3c3d30796 0x272e36889c98dfe 0x27361b7811d08c1))) (q (q (w 0x273e12d82650599 0x5d2445c88b09cd 0x1b942e349d18236 0x11a372c52b089a) (w 0x8e04a80910046 0x1602317c62f0359 0x93c18449d38462 0xb944eac5db05ca)) (q (w 0x14b41df856893af 0x276e0c4877493b3 0x1f02458c8b104e5 0x22440ba49dd859e) (w 0x27860cb870e93bf 0x144a4aec6e312b9 0xa3413949e38a56 0x279e16a87c093cb))))))) (q (q (q (q (q (q (w 0x15a2445c88b02e9 0x1b403549e98776 0x27b61db84e693d7 0x1be435383bb09cd) (w 0x1a4a37cc5f10dee 0x21e2380c5f10e02 0x1bec2f849ef9122 0x27ce24789b293e3)) (q (w 0x1f5c4fac2f50ea9 0x27c24fbc47b08fa 0x27ee37789f98de2 0x11ec4d949fd8bb2) (w 0x1bbc37886fa93ff 0x28061dd84e48ddf 0x1cca33ac675063d 0x3bc3994a03821a))) (q (q (w 0x3540c78906940b 0x1bdc44c84e0920f 0x1a4e35886928def 0x22662f886ef0bbd) (w 0x1c0a503c3b10751 0x28262f882c10c1a 0x193a505c34d084d 0xec42b4464f8cd6)) (q (w 0x283e08e8774941b 0x284621380310855 0x176a509c18f1365 0xaf2377c5f10dde) (w 0xe40474a1585c2 0x21a433f8568942f 0x2844505467f8776 0x286626887749417)))) (q (q (q (w 0x117c50dc8e509c9 0x139250ec1290312 0xa9c3994a1f93b6 0x15a44e586ce9443) (w 0x288e07081748d9f 0xe64512c39509d1 0x28a644b85c6944f 0xa6c515c1970e65)) (q (w 0x27843994a2d8e1e 0x28be058828493c3 0x28c62d282290b01 0xc7a510ca210f7d) (w 0x27e432a46718ce2 0x27824fcc2bf0cab 0x24ac18449e18882 0x28d62d085e49467))) (q (q (w 0x13c251bc92b0bb9 0x78429e4a3982fa 0x28ee2c485dc83c3 0x13bc51ec1950e1d) (w 0xf043874a3f8762 0x1182521c4e91483 0x19cc18f4a458252 0x291e279857e8ce7)) (q (w 0x15fc2c3825b0b6d 0xa6c0c583089493 0x1bde37b85f09497 0x4a408e89f50f81) (w 0x25ce4b9831e93eb 0x1a0a526c6b10d39 0x38413949cb9396 0x294645187d0949f))))) (q (q (q (q (w 0x110414d892b1101 0x26fc1e381970e66 0x13b40be84e9065a 0x195632a82bc9103) (w 0x2812529c9e30fa1 0x1f22502c9570536 0x12a42f24a559432 0x29662f287d694af)) (q (w 0x117a52dc47508f6 0x26d422f4a5d822a 0x297e08f89b58be2 0x21a2530c33d0751) (w 0x223c34e4a63867a 0x1a6c507845e8d3b 0x1a6e2f886fb0de2 0x13a237dc9cb0751))) (q (q (w 0xcd41d6488f8716 0x32c368842f0d06 0x1a0e2f888930dfe 0x1b46142802f0505) (w 0x13e237fc0a91261 0x6a411e44f98356 0x7660d281d8847b 0x16ca1f9c31707e5)) (q (w 0x14342da45b38a1a 0x13ee0d584fa8b6b 0x8ea1a5c3130695 0xc5c1fb423b8352) (w 0x7ee0d381fa87ef 0xfc20fcc1a703f1 0xc5c1fa43f1862e 0x7760d281dc87eb)))) (q (q (q (w 0xd3211fc1a9047d 0x14342d8434d8626 0x8e60d482388b63 0x230a11bc1a9046d) (w 0x14342db48c38a1a 0x156e285855a8b6f 0xde21bdc31506f5 0x142429d4379862a)) (q (w 0x14f6284853c8a77 0x15622abc50b0aad 0x6a446445598a16 0x24c618b896c9193) (w 0x26f24a5c1ab1295 0x10444c6496d8a1a 0x1676282859c931b 0x14ca1a1c30b0685))) (q (q (w 0x14142cf45338a02 0x166e282859a8b3f 0x882111c1a10445 0x6740e342218342) (w 0xf7618783dc838f 0xf6a1ecc30f07b1 0x67c0f743db861e 0x7260ce81c883df)) (q (w 0x24da27bc1a309ed 0x134443c493781d2 0x22fe0d088be90f3 0x26fa14ec7b70539) (w 0xc341b849bd8956 0x26fe26289fe86e3 0x222a4e3c30f138d 0x10ec483488b8996)))))) (q (q (q (q (q (w 0x17fe2ff8000920f 0x2300c6010001 0x17e400045f78bee 0x62fd80008bf3) (w 0x6b22fdc6290359 0x18b40d646298c56 0x94e3248252835b 0x17c218fc66f063d)) (q (w 0x1bc412945f18e06 0x186e358861a84a7 0x19da30ec66b0c39 0x1ba4308462b8dd2) (w 0x18b637486328c23 0x18ea319c6e90c71 0x1bac2fb46398dd6 0x18a637586288bef))) (q (q (w 0x17e218fc6eb063d 0x1b8433845f98dc2 0x636480008c77 0x18620d6c6c90359) (w 0x1a9433d46198d4a 0x17fe35285fe8c93 0x1902335c6a50ce5 0x197430046418cba)) (q (w 0x6960d280148c03 0x520d9c1b30029 0x69c00a41ab8356 0x6a60d48014834f) (w 0x520d8c1b10029 0x1ec400a465d8ee6 0x19c63da80148cdf 0x52339c7530029)))) (q (q (q (w 0x1c3400a46778f72 0x1e00381c0802b 0x702006c00d0381 0x1e7c0e040118022) (w 0x13fc18884f68383 0x19ee18c84f889ef 0x252a27dc50709f5 0x10344b646a58a0e)) (q (w 0x1b26286898c8d63 0x7020d5c3190355 0x1df432e41c19022 0x19be40a866e8cbb) (w 0x19ca338c8190ce1 0x207433b46738eba 0x5638b80148cef 0x270a370c4d51445))) (q (q (w 0x10d433546e98992 0x5cc1d746eb887a 0x1a4446c84630846 0x27c437e89c9123a) (w 0x1c0e1b78a608de3 0x2322386c11f1429 0xc042e1475384f6 0x242437185db0ee7)) (q (w 0x6a23cfc9f1112a 0x1d523d8c00d000e 0x22544ae47b5947a 0x204616d83088f73) (w 0xa6c4dd494b8536 0xfcc05b858092bb 0x26362568a4292db 0xbfa4e1c35711e1))))) (q (q (q (q (w 0x225432f49cb83fa 0x177443e845e93ff 0xade15b854890fb 0x191a4abc28512ad) (w 0xddc2374a0f8bfe 0x288e08e86e0942b 0x161a4cfc40b133d 0x256a530c581081a)) (q (w 0xdbc532c9c90d8e 0x133c3e484f30fae 0x125c254899f0f92 0x4ae09581ee94cf) (w 0x153452b895b0fad 0x13cc4e486c70a8a 0x1b144ad4a6986de 0x109c19a83a90d02))) (q (q (w 0x1f541d888810f8e 0x169c2d184e90fae 0x1f241b78a690b12 0x1f3c1998a671372) (w 0x156a534c4f30f8a 0x295c535c5e9040a 0x109c19a86fa94af 0x1f241b788810f8e)) (q (w 0x168c3ea85891372 0x169c53384e90762 0x1f3c1998a690afe 0x4ac2f946fb8f8a) (w 0xe2433587a30c7e 0x118c027833f066e 0xea42a2854b08ba 0x23643638a4d0756)))) (q (q (q (w 0x1f0c3e689c9111a 0x1dd2095c36f0f22 0x1342ff88818246 0xea423186b5067e) (w 0x236452684f70756 0x1f0c4e4888d0256 0x143c2b5836f0f22 0x13a41d887c707f2)) (q (w 0xf941f087c914ce 0x1f3c19986fb0792 0x1f2237dc55f0f8a 0x98c26783e11372) (w 0xccc53386fb0f8a 0x180237dc7c50f9e 0x299e0bc80df01b2 0x19b24a9c8e312a5))) (q (q (w 0x2732534c33f066e 0xf245234a6d890a 0x1bb417385de948f 0x153c3ba89cd11c6) (w 0x290c257875508ea 0x121430789cc94df 0x1dd42ea87551256 0x29be53786fa8c1f)) (q (w 0x273251fca3f0ea9 0x6542774a718d3a 0x271a539c4af0782 0x29d603e807f0772) (w 0x194253bc6010d19 0x29e60068011000e 0x1bea53dc3c90b05 0x263653787d7131a)))))))) (q (q (q (q (q (q (q (w 0x2262537ca410df5 0x84445348998a9e 0x1f2424c84e894fb 0x1bee53786fb131a) (w 0x107c08a83c908d9 0x29be20388f0931b 0x26aa53fc38b08d1 0x248437d48919122)) (q (w 0x2a061eb83708df7 0x1772541c3350751 0x2a1e4958a8593f6 0x1f4c2c584ab08ea) (w 0xccc25487d70df6 0x28ca544c7c50f9e 0x28645444a338cd2 0x1f3c19984970f92))) (q (q (w 0x19a41844a198f8a 0x286650c87d49513 0x1f3c19984111311 0x1a62545ca190f8a) (w 0x24ac34cc54f06de 0x14742134a8d87a2 0x1f5a547c7c70a3b 0x277c3ba4a8d951a)) (q (w 0x17245468a8e9523 0x102c25484751516 0x125c3e484ab0822 0x1f4c3e287cf0666) (w 0x125c52a8a190df6 0x28663e287cf0666 0x117a545c9ff0611 0x1c362ee870d0ae2)))) (q (q (q (w 0x2242546c5710bb9 0x65c3ba8733023a 0x28f43aa817d078e 0x2a3e50c84e909da) (w 0xe9c1b8843d0839 0x277c0bb80d901be 0x118c44686930c16 0x17a2549c9f1123a)) (q (w 0x10ac16b892b081a 0x277c32f80cb0612 0x1ccc08e88950536 0xf1c3aa81970eea) (w 0x1f143e78333137a 0x2864276817d09d2 0x2a5e0ba8774952b 0x2a3c3e38a950fa9))) (q (q (w 0x281414d8a02951f 0x25743994a03851a 0x1c3c37a81970cd2 0x162c24282e70bba) (w 0x1ed63da895d82fa 0x22d2502ca1909d9 0xcdc1b84a958422 0x16242b94a99867e)) (q (w 0x1afe33586be9537 0x171254ec0d906e1 0x19a4371830912c2 0x19422e2c6950d1e) (w 0x19c2158a11015a 0xf7c347c46908da 0x1f143e78333153f 0x17145194aa19432))))) (q (q (q (q (w 0x11b41e4841f0d2a 0x34c14d8891022a 0x26f40cb87750e66 0x1f143e78333078e) (w 0x2a843e389e102fa 0x171650c84ed09d2 0x1f5234ac54f0ddd 0x171654787c90b8a)) (q (w 0x2962377c3b109dd 0x2a7c13148918a9a 0x1f3c19985c514aa 0x23c2131ca190f8a) (w 0x153c2b445c58aa6 0x28ce1e384e893c3 0x16ac52aca6b0bc9 0x183a550c7d7151f))) (q (q (w 0x1f3c19989bd0a9e 0x98c50c8aa10f8a 0x1f243e287cf0666 0x15a44dd88908c1f) (w 0x5f451981950eaa 0xa3450c84e90762 0x98c2e485290b9a 0x103444a865f0d96)) (q (w 0x28643078a051372 0x183e3e287cf0666 0x11a2448c6e11441 0xf242154a0586d2) (w 0x121408f870c9433 0x183e490860e8e1b 0x288608e848508bd 0x29662c4858b14b1)))) (q (q (q (w 0x1f5a550c9950c1d 0x12bc479875512ba 0x1f2430787cf0f8a 0x183a4aec6fb0fa6) (w 0x120422f4a419482 0x4744f88a93123a 0x2a4e13285b28903 0x1f544ae8a4109d1)) (q (w 0x844167495d9542 0x17aa551c1151543 0x296a549c5e51526 0xccc2d3847514d6) (w 0x1f4c37b87c50f9e 0x13c4e34a6b8776 0x152c43483ab067e 0x1e443e6836f0256))) (q (q (w 0x1a144f886c50776 0x19ac35a84f7111a 0x1704270853108ee 0x1bf4446887f0d5e) (w 0x1f543e187cd0f8e 0xd0a095c50f0776 0x14c400e831f0cf2 0x1a142e088690756)) (q (w 0xeec37e888d10fe 0xdf43e187cd08ee 0x105c3ea8a510a1e 0xf6a552c7c906de) (w 0x19f43468343063a 0x7402680a50c02 0x238c434845d08c2 0x138437486a71232)))))) (q (q (q (q (q (w 0x1e443e1836f154a 0x143c3e48a6b0776 0x4ac20b87d514a2 0x29ac1be87d514a2) (w 0x1ec1d5412b8f92 0xe54387836f0122 0x1abc2708a5b073a 0x16241dd888d0d0a)) (q (w 0x4ae3e48a6b0256 0xf6a18ec7cf14f1 0x4ac3eb46e992e6 0x11d44fb85ea8257) (w 0xa34108895692e7 0x1b6452c889f0aee 0x1bf4348841f0196 0x27430049578f8e))) (q (q (w 0xdbc2a4846300a6 0x11dc33a89570a9a 0xcdc19f847508f2 0x1abc20e841f09c2) (w 0x2234348891d0d8a 0x1f341dd86fd13e2 0x1f1c1e887910f86 0x26de1b789b692af)) (q (w 0x255e3ea89570f95 0x21a41a1c01d0685 0x18ba4fbc3bb0756 0xdbc4fb4a518b1e) (w 0x14ac298831f0cf2 0x11e43e187cd0ad2 0x223434283bb08ee 0x227a535c8950d96)))) (q (q (q (w 0x2a4c52c84151406 0x15ac535854d14b6 0x105623a84170faa 0x1f2a501c07f0cd9) (w 0x1bda20ac957082a 0x1f2c20a86f78776 0x1f243e5812b0fae 0x74300867c8257)) (q (w 0xeac4fb83d7009a 0xeec22e846110d2 0x12cc25a8332882b 0x287a52cc5eb12af) (w 0x22343578a1f8776 0x27d452c875494b7 0x27d63e787c5023a 0x27dc43485110ad1))) (q (q (w 0x1b1434286cb0a8a 0xdbc4f8888d112a 0x27de21c84490a9a 0x19a418482990c5d) (w 0x27dc2f582d70be2 0x136c26e84750f22 0x11e4335831f0cf2 0x112422187c30f9a)) (q (w 0x1f543e5812b14b6 0x118a095c7d70f92 0x19e41a149f79382 0x136c18f83ab0752) (w 0x63c1844a598892 0x29e62c5895894d7 0x2a964f8890908f6 0x4aa553c8850ee9))))) (q (q (q (q (w 0x1f54552845309b2 0x1ccc0c8870e8257 0x139c23e844d0eaa 0x109a552c17d09ca) (w 0xf5c4fb4aa98792 0x152c02781ef0c02 0xeac52c834109ea 0x1e4421c836f10d2)) (q (w 0x1bf436c8a4d0d0a 0x18f433a89f10d8a 0x1f0c3e684790c76 0x1abc552812b069e) (w 0x11dc3ea83bb111a 0x22343578aa714b6 0x2c41fb412b8776 0xea2552c42f084e))) (q (q (w 0xeba1a1c3ab0686 0x2a9e19f84210032 0x2a42555c36f14b1 0x2aaa548c4570142) (w 0x11dc23c87c30f9a 0x2a443744aab8872 0x1802548c7c30f9a 0x2a44231804d1102)) (q (w 0xdbc43483ab0682 0x223448e86851556 0x137421c879113e2 0x1f34224867509b6) (w 0x4ac23b84790f86 0x1672095ca5b0faa 0x139a440c5c7049e 0xeec44686af13b6)))) (q (q (q (w 0x15fa095c12b13b7 0x1702548c5a707c2 0x3bc21748819102 0x8a42d485809557) (w 0xe0c1c083a8955b 0x14400c8600955f 0xf72558c3ad0752 0x2ace20e84210142)) (q (w 0x2841ee8ab10d19 0xdea55ac41d0842 0xcdc55a4ab7871e 0x1a8424a4ab9876e) (w 0x24fc4ed46a18c76 0x15cc05383d8927f 0x4dc3284abb8aea 0x2af6234846f07d6))) (q (q (w 0x2a5a55fc3910119 0x150c5044a978196 0x277c558821f0af2 0x194409e87750f82) (w 0x2a5c21783350692 0x11bc1e483eb022a 0x19d452c836908d2 0x11d43c887c30f9a)) (q (w 0x13742218449082e 0x1b642f8862709b6 0x1f4444686850dfa 0x18bc10b81ee94b3) (w 0x192402785770c72 0x15241e485bb0cf2 0x26e42b483ab0686 0x29641be83890702))))))) (q (q (q (q (q (q (w 0x105c3c887cd0f8a 0x1bf436c84db0892 0x223434289f10d8a 0x1f544ed89c90c12) (w 0x4ac3e48475127e 0x192619a842e8c73 0x19e61c483810a89 0x1e8c3448a511575)) (q (w 0x18e427a86790cd6 0x1bf44f886d90d8a 0x105c3c887c30f9a 0x110c224812b127e) (w 0x1a3a31cc7d513b6 0x18e43e9468f87d2 0x1f2423a893f0d1e 0x180c360412b8256))) (q (q (w 0x1b061a284268c73 0x2812095c12b14b5 0xcd41a288690946 0x1bfc087493f884e) (w 0x17a42be82ce93b7 0x294609c82ce940b 0x19b252cc2650b6d 0xd242174a9780fa)) (q (w 0x2b0612b823a9577 0x19b2561c2d505a2 0x13740bb807d091a 0x2b1e1a38332958b) (w 0x9ca46ec8dd02e9 0x8b42c04ac98422 0x4d416845a98b52 0x11bc05a83f49597)))) (q (q (q (w 0x2b3e1e1870e959b 0x162c4a84ad189d2 0x27c448487d50fa6 0xc224a8c7c10fae) (w 0x1f540be82dd145a 0x170a516c12b0f96 0x28b42764ad38ac6 0x4ac3e585f10cd2)) (q (w 0x165c2ca85c4945b 0x242456ac5df0bba 0x12743aa82e113e2 0x1f0c3e68a2d08ea) (w 0x1f043eb87d50f22 0x1f2c4a886fb069e 0xadc2304a2d8256 0x1f5c44c836f0a9e))) (q (q (w 0x247451687c90f82 0x18ba15bc9f10d8a 0x1f543c8854f118a 0x19ac4f889090f82) (w 0x120c3e187cd08fe 0x28b43e487d7056e 0x1f2c4a886fb069e 0x37c1b842b78256)) (q (w 0x254619e841c918b 0xfd2516c5bd0bb9 0xe2c234846f0276 0x183c196849909d2) (w 0xadc09587cb12ba 0x11d424e8a3692bb 0x162c4f8890909d2 0x28de3e98acf0fae))))) (q (q (q (q (w 0x4ac3e587b50fa9 0x13b423a887c8f6b 0xf442bb82110f6a 0x1f2c4ae8a370f92) (w 0x1b6415b87c70256 0x27c4484891d0dfa 0x1f543eb87d30b16 0x1ed656886fa856f)) (q (w 0x21f609587cb056e 0x25763aa892b1495 0x2b3c09584f10f95 0x4ac3e582b70df6) (w 0x1c3c4ae8a2a946f 0x1f5424e8a3712bb 0x17c4334812b0f96 0x2b3c2784a2b90fa))) (q (q (w 0x28f451b4a4b8df6 0xc9c43e8a2b097e 0x1f2c15b86fb0652 0x28f44ae42b78256) (w 0x25762a9856890fb 0x21f42764a2b876a 0x4ac3e585f10cd2 0x12745434a378faa)) (q (w 0x1f2c51b8475150f 0x1f5c3e9858b0256 0xd745524ad78faa 0x13ac5208ad98652) (w 0xadc2f8866910fa 0x2b5c3ea812b0f96 0xca41a28aa495b7 0x2b7e56c84f095bb)))) (q (q (q (w 0x177449584af04c6 0x27c4334890910fa 0x2b5c56d84750be2 0x1f5c3ea87d30b16) (w 0x98e09587cb056e 0x24ae09587cb1496 0x294a56bc0cb1431 0x109c2798335068a)) (q (w 0x1f543e783e91492 0x28f425f4a538652 0x197c35c8a53147b 0xca451b892b10fa) (w 0x1f5413186fb064e 0x98e09587cb056e 0x11ba15bc3c90aed 0xcb4549487d86d2))) (q (q (w 0xf4434d492b872a 0x1a6c56f87c68d37 0x12c424d87550f92 0x1f14276847511e6) (w 0x4ac3e582630f9e 0x2894549469b8fa6 0xcb409587cb04c6 0x28de09587cb0c1e)) (q (w 0x28dc0958ad10f95 0x294e1bd846e946f 0x26e41fa800b016a 0xf5c067837095b7) (w 0x117c2308175079e 0x65c3ba8733023a 0x1c3c0be87910f9a 0x1f24446860b149a)))))) (q (q (q (q (q (w 0x12c424d834f0eaa 0x1a6c51b847511e6 0x1f2c13187cf0f8a 0x292c34dc7d30256) (w 0xa0a51bc12b0f96 0x25841844a4b8462 0x1ed434d4961913e 0x11823dac12b0f96)) (q (w 0xf2c1e989df118a 0x24743ba8481023a 0x1f543c887cd13e2 0x1d5423a817d069e) (w 0x1ed424d87c90962 0x1f2c34d86fb146e 0x117a240c2630256 0x1dd408e89df15ae))) (q (q (w 0x11d40be89f1123a 0x126c3e484b10eaa 0x4ac3e58a370f6a 0x4ae24087c704c6) (w 0x1674131c6030dbd 0xc2234dc4030903 0x128419947b5851a 0x226c27244a5894a)) (q (w 0x10ba462c3bb1137 0x6342724a37868e 0x2b7e44686af0776 0x122c35fc6bf0a65) (w 0x1394273835b090e 0x223430486af0ad2 0xda44af4ae19392 0x257e236846f0792)))) (q (q (q (w 0xa2c14482550479 0xc2414685cc95c7 0xf5406c842295cb 0xedc1d98a9695cf) (w 0x10741d483af079a 0x2a5e19e8aa715ce 0x1382553c0f31575 0x23c255dc4870866)) (q (w 0x1f0c3e689d913ae 0x1f450149d78f22 0x2b9c54b83af0866 0x280e1d983b7067a) (w 0x25f254bc41112f9 0x46c15f4ae98a6a 0x2b36566846895d7 0x226a576c25d0639))) (q (q (w 0x129c1dd87550306 0x6245704aef88ea 0x143c2dc87c30f9a 0x2bc616e830895c3) (w 0x2bce2b4835b0d7d 0xfac57ac13308d9 0x2af655e83770ca2 0x1f5c1dd854f15c1)) (q (w 0x85c2ba4ae18256 0x190430181ef0b26 0x1762320c7910f9a 0x190433a84870b22) (w 0xdcc1b689d90a8e 0x1f0c3e68a650a9e 0x225437686cb09ea 0x27c436286fd0db2))))) (q (q (q (q (w 0x1f4c3eb8ae10fa2 0x2b863ba87cb0c83 0x1a4c3428a030751 0x26ac4484a03867a) (w 0x280c1b48471022a 0x17242c485730792 0xcf428985290ba2 0x182c3c887c30f9a)) (q (w 0x15cc4c185129123 0x10ac21783c9066a 0x257c08a89df0196 0x223409588910f8e) (w 0x1b1437e86d90d76 0x2742448c4f513e2 0xbcc43487c10836 0x16b4566831d06d2))) (q (q (w 0x17942f586a10b56 0x14dc2b4854d0aa2 0x17543e187cd0a52 0x10dc20083bb0f92) (w 0x26641844a038f8e 0x16ac18e8adb0aaa 0x172414682610556 0x1dd43e28a030ba2)) (q (w 0x10ec399812b0f92 0x1b2c32f87cb0f8e 0x139444686850c16 0x1a9c57083bb09ce) (w 0x1f024ccc7cb112a 0xbe4179875515d6 0xb5c2b9831d0a82 0x17942f585890b5a)))) (q (q (q (w 0x14a429b85690a9a 0x77c13e81d88a83 0x7662178527005e 0x87408a835b1589) (w 0x1efc23785690eaa 0xa2c1b4853f157a 0x149421288690666 0x76419a8349068a)) (q (w 0x16242b985770422 0xf242a085d10b92 0x2a7c341893f00fe 0x139c27284011332) (w 0x1e443e187cd0f9e 0x182c44a86cb0d4e 0x1bf436c888d0d0a 0x2b841dd89f111d2))) (q (q (w 0x1f243ba87c509f6 0x62409587cb0fa6 0x224210ec7cb0eea 0x1f4c10e87d10312) (w 0x1f2457087750f96 0xa1e1088286843b 0xd262d682a10b95 0x1f2410e8aef0c81)) (q (w 0x17a210ec7750f96 0x23a212c5ad05de 0x2cc11d452580f2 0x25f22a0c2cd05a2) (w 0x2904320c32906c6 0x4ac10e84e90f9e 0x22461b48acc8d07 0x7ba49fc5650bbd))))))))) (q (q (q (q (q (q (q (q (w 0x151c4ccc5fb0c66 0x153c17482e106e6 0x1e443e6889914ca 0x12743aa84750fae) (w 0x1f4c27a89f10d8a 0x12643078ae90fa2 0x8743e48683092e 0x290a174c7cf0256)) (q (w 0x8743e482e90936 0x1a0c567860e8d07 0x1f24174849b09d2 0x1b642b9421d843a) (w 0x11ec52d42e98dfa 0x280e117828a8d07 0x16d2216c3c90859 0xa942e84a4184ca))) (q (q (w 0x296e02081109487 0x2a7e194832d0c1d 0x262429e81b70b69 0xbdc17c831c957b) (w 0x11d423e87550bd6 0xf441a98414863b 0x153418e89b70dee 0x14dc1dd88690ad2)) (q (w 0x4ac3c887c30a1e 0x14a457087cb06de 0x293434288950d96 0x10563e9821d111a) (w 0x27dc0f683d70c01 0x11dc4b986750f82 0x1e443e187cd08f2 0x27de2a2854d0a96)))) (q (q (q (w 0x18fc3ba812903dd 0x11841eb80530bfe 0xd0419c89f7136e 0x1f4427a85130a96) (w 0x1aec36c86c5082a 0x223437e89f1149a 0xdbc3e987910f86 0x14a457087cb043a)) (q (w 0x1dd64fa8774882b 0xd5435f49f588c2 0x15341dd88690ad2 0x143c2dc87c30f9a) (w 0x27de1d88a828a1f 0xcd418e81df0a4d 0x11e42e8850f10d2 0x29ac399431d88ee))) (q (q (w 0xacc10d87bf054e 0x17442c4828d0aea 0x15344b987c10b92 0x1f4427a85450a96) (w 0x1a1436c86c5063a 0x1bf44f8865f0d96 0x13ec3e98895111a 0x1f2c10e836f0f8a)) (q (w 0xc7620a812b15c2 0xccc1be850f13e9 0xf441e787c715ba 0x26dc3658685149a) (w 0x114c3e78895111a 0x8741b787c50fa6 0x17242d5831d0f96 0x143e570812b082a))))) (q (q (q (q (w 0x15d410882b913cd 0x4540f585c90b12 0x1b6436284610a96 0x223437e89f1149a) (w 0xc7428787d109ea 0xdbc3e9812b082a 0x121451f42b9843a 0x15b42ec431d88ea)) (q (w 0x1bb42b4831d136e 0x1f4c44a8a650d96 0x153c15c821d06de 0x4ac3e7897d0a52) (w 0xc763eb82b9153e 0xcd419e8aa50f8d 0xf443ba8462882b 0xc7410e836f0fa6))) (q (q (w 0x13a44fb8aa48a1f 0x2934512850f0f8e 0xdbc229888d0d0a 0x23cc3078a9f043a) (w 0xae43e287cf063a 0x2772287c12b0a6a 0x5f418482d7056a 0x11d408a821109da)) (q (w 0xf444db84630aee 0x174414685c90b12 0x1b6452688950cbe 0x143c3e9888d0dfa) (w 0x4ac10e836f0572 0xcd450384e88adb 0x1f1c56e81d911e6 0x1f3c44686850ada)))) (q (q (q (w 0xdbc3e284fb08a6 0x143c2e8831d043a 0x15120ecc12b0572 0x1b141d485130ac2) (w 0x1bf44f886850d76 0x1f4427a8415111a 0xdbc15c8a9f03b2 0x7663e9821d08a6)) (q (w 0x194210ec3cf1501 0xf444a842b9845e 0x1ed4142431d8e02 0x143e1f78586882b) (w 0x5d22b6c2050bd1 0xe3c234465181a2 0x8c416747018732 0x1dd61dd89e08e67))) (q (q (w 0x1a1434984871569 0xeec19e888d0dee 0x122c55c86be8f83 0x1dd43e086f71576) (w 0x225436586a70776 0x1afe44686930d0a 0x1a0e3eb86830f95 0x22543538a1f0f95)) (q (w 0x1f3e17286028f83 0x1afc57984dd13ad 0x1f0c3e683bb0a9e 0x197c2b585b90f22) (w 0x121c44a86ed0d96 0x1f1c3e587d70916 0x4ac3e084750d1e 0x1a0e0ec86830f92)))))) (q (q (q (q (q (w 0x12e2347c0730115 0x168451a85e705ea 0x17a41028aec8d7f 0x17343e08475146a) (w 0x76434185a103ca 0x28f427446838256 0x25b42bf479189e2 0x2a7c22987908f83)) (q (w 0x1a0c37d8363064e 0x197c4dd479183b2 0x5f424e8755112a 0x1e443e484f109d2) (w 0x173414683630fae 0x4ac0ec86830df6 0x1f2454384e88eab 0x1f5c3aa85890f22))) (q (q (w 0x76434186fb06c6 0x225437689588eab 0x17242c487d70f23 0x2b423aac12b0eaa) (w 0x76437d875508ea 0xf244db47558d06 0x1f2427c857f0f97 0xd8c3e284e90936)) (q (w 0x1d542d085c90a6a 0x4ac0ec86830df6 0x17241b184e908ea 0x1a0c37d87550b42) (w 0x1c32095c12b03b2 0x16ac4c441d985c2 0x9242cf44f98652 0x582124c5730af2)))) (q (q (q (w 0xcca341c19100e6 0xd8c2e4470d951e 0x1f3605782ce8eab 0x1f462c4828d0b9d) (w 0x17b23ebc4a508dd 0x30405c49518d62 0x25b619484b88183 0x171a4b9c0e102f1)) (q (w 0x90c45f49d78ace 0x19ac36e859a93bb 0x27d650c845e93cf 0x279a4fbc2630b35) (w 0x10aa503c2510806 0x15fa50fc3ed01e2 0x281c2ec4a258b46 0x4ec2394a078bbe))) (q (q (w 0x28c2f94a3d87de 0x38443c4a3f8bf6 0x29ae12b823694cb 0x1b72540c23505a9) (w 0xd6428946dd8cd6 0x2a0e0f6854a86b3 0x1742543c3ef15e9 0x180a547c5370556)) (q (w 0xcb42ad4a9f8532 0x21fc4eb84e6956b 0x275e44686fd0d5e 0xb3a55cc3d1083d) (w 0x1bb456a4abb917a 0x2b3e24d84e8958b 0x1452568c5ad0b99 0x117a570c1c309e6))))) (q (q (q (q (w 0x2c40d24ae9823e 0xbd43ab4aeb805e 0x2bb623d847d0fda 0x932577c1f705a1) (w 0x53c0a68387080a 0x10160c48776849b 0x1712579c29b0fd5 0x4943004af78a62)) (q (w 0xb941844af98242 0x93c2ee4afb8532 0x17fa57ec2e50612 0xcca57fc123024e) (w 0x13a4580c4af0956 0xb6414b83089607 0xb4412b82d4960b 0x440068796960f))) (q (q (w 0x4e41684b098fca 0x2c260038b089617 0x22fa586c2570bd1 0x1b744404b0f814e) (w 0x22063f28b088dbb 0x8a584c235059d 0x8e04a81e706ce 0x1f6c3cb88bd0a1d)) (q (w 0x8b42d285809623 0x291e523895a9627 0x2c5616880b30599 0x2c5e08e84d102ed) (w 0x172258cc4a308d9 0x2af44be4a97952e 0x2c6e12d823a957b 0xbfa58ec95b1091)))) (q (q (q (w 0x2bc0d44b1f84ae 0x15fc12d82369643 0x21fc2e14b238b0e 0x2c9e1f48586964b) (w 0xfa42bf825b0b0d 0x2ca411b85869653 0x7ac1074b2b87d2 0x2cbe0fb8ac2965b)) (q (w 0xcca292c1bb0a49 0xe6425c4b31868a 0x15ca599c5e90bce 0x24ec42a4b3589ea) (w 0x2ce636b8576966f 0x253259dc21b04e1 0x10ba4a6c31109fe 0x178c5204b3d86be))) (q (q (w 0x2cfe2c585c29483 0x2d0619983e51631 0xb7e10982df0575 0x25e25a1c5550bd5) (w 0x13d441c49798386 0x2d1e27a8574968b 0x4aa5a4c5a113a5 0xb9c3b14b4b9242)) (q (w 0x1e0c19e867e969b 0x12fa33fc77f0f12 0x54627484f102a2 0x17c25a7c3bb0755) (w 0x18fa4b7c2dd12de 0x19c231fc1ef0bfe 0x2d46428800d000e 0x776107855d03b9))))))) (q (q (q (q (q (q (w 0x2d4e233840b07ed 0x1e1c003800d0cb9 0xa2a5aac7870022 0x2c925abc1d301d6) (w 0x230a592c6f30a56 0x160a461c58114c2 0xbcc2a04b59816a 0x2d7620583f296b7)) (q (w 0x156a326c64d0b65 0xe662f485e70732 0x8042ad4b5f9196 0xcb420885eb16c3) (w 0x15b42f24b6396be 0x2d960ef820e8adb 0x1dba2d8c64d0b61 0x1602326c47b08fa))) (q (q (w 0x11343954b678d4a 0x113439f4b698eda 0xdbc1d44b6b9076 0x2dbe1f6842a96db) (w 0x83a5b8cb6503b9 0x269c1bd4b738592 0x74c1454b7588e6 0xcb42058a3296ef)) (q (w 0x123c41e4a338652 0x12fa326c64d0ec2 0x179a5bcc4ed132a 0x13d43f34b7b8b42) (w 0x24c1cb807896fb 0xbbc1664b7f8116 0x29ee2c48a7a9703 0x12fe1938329097d)))) (q (q (q (w 0x13b2326c64d1281 0x2d645844941897e 0x2e0e23a84ec96b3 0x2e162158a1101e9) (w 0x2e1e04180810cb9 0x7345c4c083041d 0xf041e183329717 0xca40f085d0971b)) (q (w 0x270a5c7c5cd0b6a 0x17642b4824b0706 0x4dc23749c38bb6 0x2e4e021810a9723) (w 0xeaa585c2f51615 0x133c1b7888d0d0a 0x4fe033813e972b 0x2e5e2d682ef0bcd))) (q (q (w 0x11825ccc36f0f01 0x4e42364b9b86de 0x2a94002834c973b 0x153c3674b9f87ee) (w 0x2e8623d87808d9f 0x228627a88a11391 0x2e8e21c84410e81 0x2e8c3a5843b108d)) (q (w 0x208c226873c9747 0x2e9e226872c974b 0x15f45d4c0b70479 0xcb41e34bab84b6) (w 0x2e944164bad8652 0x1e4c4694ba59746 0x2ebe36585688f27 0x2ec6213835f1415))))) (q (q (q (q (w 0xa2414180af0479 0x2ed61b280449767 0x1da5dbc0ef0efd 0x5fc3284077873a) (w 0x109c1af85d0873b 0x2ee611582ce8ca3 0x2c825ddc5d11749 0x2ef616782d103ee)) (q (w 0x13b245dc8bb0e11 0x30c0894bbf893a 0x13ee18c84fa9783 0x2baa352c3190d49) (w 0x10445204aeb862e 0x2d4e05a8b529483 0x29120f0c50903c1 0x443d84a4589a2))) (q (q (w 0x13362668ab88f63 0x273255cc0f316ed 0x133c38149cd899e 0x28862688a208e07) (w 0x22e2536c4cf14d9 0x135457348b989a2 0x25ce26a897295cf 0x25325bbc4cb1119)) (q (w 0x23ec4dc494d8346 0x292649a8a489787 0x1ba2263c4c7120d 0xcc427c46e9861e) (w 0x241e28289e689f3 0x18fa18ec4cf0639 0x140c2e2463f833e 0x279e2808af68b8b)))) (q (q (q (w 0x2b6a26ac4d514cd 0x24544bb4a6791f6 0x1bc626b86f092ef 0x2160428003010d) (w 0x21e07c800501f5 0x2d3a07cc1c10f61 0x132450040fb8992 0x2b6e11a8b588f63)) (q (w 0x1bda57bc00b165d 0x133c4db46f78992 0x29842db8580936f 0x2d3e0e98ae2965f) (w 0x11b25acc361011d 0x13d428a4bc588ea 0x2f2601081c6978f 0x10ba5e5c33d10bd))) (q (q (w 0x18143544bcd869a 0x1bbe23a86ee8c0b 0x2f3e42f852b10c9 0x3c5a084a31429) (w 0x2d0631a81c6942b 0x2182299c6390a65 0x19da31cc85b0a56 0x2154003800d0022)) (q (w 0x2f4e1b7854a97a3 0xa025eac0ad0281 0x3bc1424bd78396 0x2ede5db872c97b3) (w 0x15ca461c2311185 0x126c2f54bdb87a2 0x21442c5885897bb 0x162c5a84bdf90aa)))))) (q (q (q (q (q (w 0x34008867711de 0xb325efcbdf000e 0x6aa5f0c20f04f2 0x141c003800d0022) (w 0x2f9611280f897c7 0x16d25f3c0110349 0x6b432d4be9881a 0x2fae2c587ea8cb7)) (q (w 0x15fa5f6c52b0b85 0xfa45084bef87d2 0x46408b860097e3 0x181630287b0822f) (w 0x11ba067c0cf0c01 0xb9c4a14bf38272 0x2fde51d85cc97eb 0xb5416882f117c9))) (q (q (w 0x292c017828497f3 0x2f941424bfb8462 0xaba5fec02f039e 0x20c32e42af81fe) (w 0x2b402f865c97ff 0x16c42f34c018052 0x16c455a85b28b63 0x2ad613085b18732)) (q (w 0x300e01580290511 0x16d2602c3630ba1 0xb522dac231044a 0x3bc3964c07815a) (w 0x302e36b85749813 0x1972606c6291681 0xda42394c0f815a 0x304e07882849823)))) (q (q (q (w 0x2f1260ac1d50505 0x27ec32c4bc58792 0x117c53d85dc982f 0x223444a8a4d0dda) (w 0x279c21e85c094f7 0x86c13949e78b8a 0xa841528be29833 0x307617782ce9837)) (q (w 0x307e4468685075d 0x1d1400680110e61 0x2c52610c745000e 0x1c0d34c2383e2) (w 0x89c1414c258022 0x30a608d8760984f 0x20da2e5c5a10b95 0xdbc4184c2b89ea))) (q (q (w 0x30a60948c28985b 0x30be07080d10e79 0x3400880070f55 0x47c094874e9863) (w 0x30d608e87589867 0x1cdc3bc80d30fe1 0x1cd406987dc986f 0x21046184c39985e)) (q (w 0x44003866e9863 0x2d4261dc84d001a 0xd7c4334b518022 0x30fe1ae8866987b) (w 0x267c433851b1761 0x269c4b88c3d0666 0x9d261ec3e908da 0x46c1ce4c4181c2))))) (q (q (q (q (w 0x311619a80349887 0x311e14981850611 0x3126282824f0c5d 0x312e07480ed034d) (w 0xc15482a101e9 0x46c32a4c4d8016 0x1722627c77f11f2 0x1e22628c50d0a12)) (q (w 0x2922629c747030a 0x315618c8317064a 0x10aa62bc2310b05 0x1a940fc4c59815e) (w 0x316e19e83ac83f3 0x2424bdc1bb12f5 0x121c3354c5d840e 0x31860c4877e98bf))) (q (q (w 0x19aa4aec3bd12b9 0x1202631c4430892 0x171c2e1844304a2 0x154463144818612) (w 0x27243048569113a 0x319645589fe98c7 0x2254376893f1135 0x122c2438674927f)) (q (w 0x31a612789f698cf 0x242427285db090e 0x15a436986cd0d5e 0x1b4e22489ec8d9b) (w 0x2eca4f6c48b18bd 0x14c433a4c5f8ad6 0x31b600f81c898d7 0x582637c13111a5)))) (q (q (q (w 0xfbc4b44c7180da 0x278c5e4851498e7 0xe0c2b44bc98a56 0x2b4e56985da98eb) (w 0x31de2fd862d0391 0x120263cc47d1135 0x1b1c2a344818dc6 0x1bb451689b298f7)) (q (w 0x4942f94a2d912a 0x153c63d89c898fb 0x1a5647c869498ff 0x320626581891515) (w 0x1912641c37f0ce9 0x12ac5c64c8580e6 0x32262788c8789da 0x1a52645c7190ebe))) (q (q (w 0x19ec2c086958b12 0x1b7c2cd4c8d85ba 0x24fc30185db090e 0x209444a86ed0a9e) (w 0x22ac2b582dd0f42 0x13c249fc8230312 0x15746464c8f832e 0x164434583d8991b)) (q (w 0x4a42ba8579035a 0x27c432a86d70242 0x65c38c41ad85ba 0x197c0b683089923) (w 0x324e44a86551162 0x86c3bf82dd11f2 0x224a64ac7dd1056 0x253406e82770036)))))))) (q (q (q (q (q (q (q (w 0x62432781ed0242 0x17c44b78655035a 0x1e8441288ab1046 0x17320d6c21b05ba) (w 0x325414689030d2a 0x1a563f882dd191a 0x6240c08c8b1045 0x322e402882702fa)) (q (w 0xfca646c6af0f61 0x13a264bc58714c2 0x11ec4a14c9988ea 0x327635387b09937) (w 0xe141ab8409120d 0x177c272814d0bba 0x18ba64fc48f09c6 0x32862a789d913da))) (q (q (w 0x1ec651c1c3041d 0x1c62653c277194b 0x32444114ca98322 0xa4c47e8c469923) (w 0x23f63ee873d1872 0x20144138c890e31 0x32b65c684f09957 0x23f2657c0dd0be5)) (q (w 0x132c64f4cb185ba 0xc2414a828f1922 0x186c357865f0dda 0x46c15e86570ca6) (w 0x5f46588ca90ebe 0x1a5410887dd1006 0x1fc42b5877f05ba 0x49403f85f29923)))) (q (q (q (w 0xa3c49f4c9f8242 0xb743ee8c81052a 0x24fe3f8877f09b2 0x13b42e684751475) (w 0x1bb4184828d1206 0x46c15e86530cbe 0x24fc4118cab0ebe 0x1dfc16e86950422)) (q (w 0x1dfc6458c910fe2 0xd9c0cb8044927f 0x6b4087810d0ba6 0x2bc05481b704b6) (w 0xa34481828f000a 0x325411f823911fa 0x1f743bf893f1056 0x1fc416e86950422))) (q (q (w 0x641ab866c835b 0xe1c02584090132 0x5d427184e50bba 0x1bb40a7814d02ee) (w 0x194c30d860b0d5e 0x46c24782bd0cae 0x237204cc4cb05c2 0xe1e265812908f6)) (q (w 0x102617b82f90c89 0x22922e9c55d1051 0x197c24046538a56 0x20b448186528903) (w 0x2d9c48b88290b12 0x201447c86a50aba 0x2ba2329c1ad105e 0xffc2cf469588fa))))) (q (q (q (q (w 0x23f631685fa914b 0x17cc0e280dd04ed 0x4942ae85fb1052 0x1954327828f0242) (w 0x209440185f11926 0x1dfc415821b0f42 0x24fe3f887dd11f2 0x15d42e9c4f50ba5)) (q (w 0x17a42c489f10dae 0xb5c3ee882b0436 0x24fc3f881ad105e 0x313a574c65311f2) (w 0xb6c3ee882b0436 0x1fc44818c929923 0x1022649c2110fba 0x324c2d085e903ca))) (q (q (w 0x1dfc41788f9127e 0x252249fc1ad15d2 0x25fa4a4c11b1206 0x28d42f4897f840a) (w 0x1d7c64889490b42 0x8443bf882f127e 0x24fe3f881ad15d2 0x5a42f7819100ed)) (q (w 0x2a40dd825b02ca 0x8fc11c800b0166 0x64410380768473 0x2cc054816502d2) (w 0x15ec5d58b230016 0x1d7c11c85e90bd6 0x2ba449f82d705b6 0x1de0d6882f0fe2)))) (q (q (q (w 0x84410d86531055 0xada054c7dd0fe2 0x23e445842398b12 0x1dc39e8c390526) (w 0x1de054877f0fba 0x1441fd837f0cd9 0x138c27280d701ba 0x21e445c8a4508be)) (q (w 0x195c3058a4d0d5e 0xd3c4118129057a 0x129c4ab84b11042 0x209c412880311f2) (w 0x11d43bf88050f42 0xade08d88cc847f 0x35c06e804b0be5 0x12e08d89d102ee))) (q (q (w 0x15ee455849b11e9 0x182c0a7804b0bf5 0xa3c15e86570c36 0x1e8441288030612) (w 0xadc08d84750fba 0x1dfc3ee823f0ebe 0x239c522404b8af6 0x17cc02780510582)) (q (w 0x5d40bb80d701ba 0x209440185fb0252 0xdfc478414f8f42 0x117c27184e507f6) (w 0x187c48e86a7148a 0x208c094814f0c42 0x255c2588821069e 0xb6c16c875f094e)))))) (q (q (q (q (q (w 0x209c41288030096 0x1dfc3ee88050f42 0x2a403b857b08ea 0x322c0d6882f0fe2) (w 0x16845b3404b8efe 0x1dc4bf8a3480ef 0x2a62d085e880ef 0x2b920a7c8f51129)) (q (w 0x31f20d6c5f10cd2 0x35c657423f8242 0xb0622484e0856f 0x1f1a2bdc0cb13c9) (w 0xa342e5404b8096 0x22942bc45cb8a52 0x267c38645ef8aea 0x8da329c329065a))) (q (q (w 0x30e43bf48a5816e 0x239e24d84ec919b 0xc2247ac4fb0a4d 0x1fc416e818918ca) (w 0x24fe417877f1046 0x1b2c2ae8ca11051 0x20944018895145a 0xb7441188ab0f42)) (q (w 0x62441687f10532 0x20bc3e3877f1046 0x260c4f4493f927e 0x199448486090bb6) (w 0x261436646618cc2 0x153c3308309051a 0x22ac3d088250776 0x16e43f8882f05ba)))) (q (q (q (w 0x208c0c4856b127e 0xc7c34b84508cc3 0x1986330877e88a3 0xafc15d80a313b9) (w 0x1bb451d81ac8d2f 0x176a0d6c2dd112a 0x1b2c3768ca10b26 0x20a42a78895035a)) (q (w 0x1e8441288030aba 0x20ac16e88231156 0x24fc41787f10f8e 0x96c5c741ad8cc2) (w 0x31840d646618b9a 0x13d42bc41ad9046 0x24fe07388d28d9b 0x13d416c88fd1791))) (q (q (w 0x197c24086bb0612 0x20a429588950dfa 0x12c13487a1104a 0x1452240c7f1105a) (w 0x12c5d981c3130a 0x252641486fd0d76 0x170c2e384030b39 0x2a425387c08b3b)) (q (w 0x17424bfc5a10ca6 0x152a4c1c2a70a6a 0x28b627a89f10d8a 0x14ac14c8c630c5d) (w 0x157441484810776 0x1e8441288030f8e 0x22ac41185d5105a 0x72c3188bb28903))))) (q (q (q (q (w 0x12c20482f7054a 0x174c2d689488813 0xa3441585cd1293 0x197c23a830900ee) (w 0x157440288951136 0x120420482d70776 0x1de41181ad1156 0x17a414689491055)) (q (w 0x197c23a83090152 0x25fa204c8951136 0x19d24a4c805104e 0x17ac301854d13b2) (w 0x11d420082d90cf2 0x227420486cb0d8a 0x22542e989f11136 0x1e8441288031056))) (q (q (w 0x27a2204c8290fe2 0x19a430483090b96 0x1ec416d86b30d5a 0x25242a684750ebe) (w 0x1dc2048b7b0152 0x1fc4352855d0776 0x6b424088ab1046 0x1de4118c610f8e)) (q (w 0x6b628983530b81 0xaf4204c243161d 0x143e119850e8903 0x1f022e5c52b0ee5) (w 0x168440288270ca6 0x1ab60e58bb28ca7 0x197c10880cb0829 0x15743e3441593be)))) (q (q (q (w 0x21f623a887c8ee7 0x250c36781970ddd 0x1c64184829b0e7a 0x14ac44a865f0dda) (w 0xb7403b87731052 0x20bc47c882d0fe2 0x2e3424b84ec8ddf 0x16242e6477389e2)) (q (w 0x225437685db1293 0xc24146854f05ba 0x20bc3f882dd13fe 0x118a377c8f90dde) (w 0x2f244cd84f50902 0x17ec0cb862d1912 0xc2414d82990e7a 0x20143d08827104a))) (q (q (w 0x1c6403b804b04d2 0x223452685f10c1a 0x1fc441086fd0d76 0x170c25889668903) (w 0xb5c16d83010ebe 0xdbc32f86e30902 0x1574414814f0a56 0x1fc441086ef00ee)) (q (w 0x14520a7c7c7105a 0x15942b183ab194a 0x1b1435d81eb0a8a 0x27c437e8a2d0d0a) (w 0x20ac1b785d3111a 0x1a942ae86531052 0x1bbc0a787c71042 0x12060cb84ec829f))))))) (q (q (q (q (q (q (w 0x12c44a8415189d 0x1fc43bf811b05b6 0x1c643b981950ebe 0x1dc4028827029e) (w 0x322c3bf407791f2 0xc2203bc077029f 0xa543ab4415852a 0x194e50782228c5b)) (q (w 0x1bbe432847b1075 0x9ca3b9c1f71595 0x272c16a49679546 0x1854097497f859e) (w 0x28c32945f98bf2 0xe142ec46158342 0x266e07087108ca7 0x914175c65b05d5))) (q (q (w 0x272e23d85dc8cb7 0x17e24ffc28f0bf5 0x1742507c07d00fe 0x29042e64a3b8a72) (w 0x2b9623d8a849597 0x2ba64aa8af30e69 0x105c61c80d50e59 0x7040068c2481ab)) (q (w 0x16b415485cc95e7 0x2dee2d087c0961f 0x2e3e02082ab021d 0x2eae526841908bd) (w 0x2ece008800d0281 0x26cc4468bab13bd 0x1a4c22b841e9757 0x115e44689b313be)))) (q (q (q (w 0x2d425e4c3bd0cd9 0xa543884b5190a2 0x1a455b4c258e4e 0x313e0d28282956f) (w 0x1a825d0cba10f1d 0x122433a4c619066 0xb8c1844c63891a 0xc3c4db880698cb)) (q (w 0x322e171860298fb 0x2eaa648c28d0ba1 0x14042e04c938252 0x2a7c1844c958a0a) (w 0xa545454ca198c6 0x1f7a652c78d0eee 0x19b2654c82101c2 0x182c58b4cab8246))) (q (q (w 0x226c0918bc8995f 0x2f2621984371756 0x226c48e837f08c1 0x31ba658c47913e2) (w 0x140a04c6f826a 0x2f9460e4cb38006 0x1f3c6334cb5801a 0x32e609487d8996f)) (q (w 0x32ee25080c502c5 0x319a627c1a9189d 0xa8c52d4cbd95f2 0x184e30980e494b7) (w 0x23265fc2430539 0x16d42e64cc180da 0x330e10d86548b6b 0x117a160c3b70581))))) (q (q (q (q (w 0x146210ec461043a 0x13c2ff4cc5867a 0xbc41768b54998f 0x332e17686449993) (w 0x2f42316c62d0ed9 0x432440c881052a 0xedc44e4ccd818a 0xf442bc4ccf886e)) (q (w 0x201c4784cd18436 0x58a669c8330f4a 0x11c266ac2fd0406 0x26ca238c36908ea) (w 0xf343364bc99792 0x336623e89cc99af 0xdd6093837508c5 0x1d62476c8ed0bb1))) (q (q (w 0x2fb43ff4cdb99b2 0x276c5ec4cdd8ff6 0x60c4e849db81de 0x1c4c08d870699bf) (w 0x6240c7872c99c3 0x10ec0698456831f 0x3400387a688af 0x1ffa671c8350022)) (q (w 0xa845684ce5889a 0x1d34226886499cf 0x3396672873699d3 0x20ba675c48f0ed9) (w 0x2192676c74d0876 0x10ec3a34ceb99d6 0x277c348898c99df 0x245a4c6c0d30dfa)))) (q (q (q (w 0x11d44c64cf181f2 0x263621d81871366 0x264a679c4070db9 0x148c2184cf58052) (w 0x2004094883c8863 0x339466f8b688a47 0x1c6038816896d3 0x1db24e2c9c5085d)) (q (w 0x1edc42988650132 0x19d204cc7ff1036 0x337e1de83bf088a 0x340e0800717cd) (w 0x15542068bc297cf 0x33de2f485eb0b66 0x2eba67cc25b0479 0x228c37b88950bae))) (q (q (w 0x33ca5d7c3bb0a56 0x228c37183bd077e 0x14ac44a889d1366 0x33ee34984cc99e7) (w 0x33f63ac811d0fe5 0x33fe4e888790ec1 0x1d7a4afc4f512bd 0x3172680c72b0876)) (q (w 0xe562ac8557072a 0x11a2acc58b1145 0x11e045809106ca 0x31221b2c5091879) (w 0x9a406a4c3d833a 0x134e2698c5a81ab 0x1a525b6c4cf16d9 0x13441ba4695898a)))))) (q (q (q (q (q (w 0x134626486d286eb 0x1902369c4a914ad 0x140429946418656 0x26660cf89988a67) (w 0x318252bc1911911 0x25c43eb4c49900e 0x132e26588dc8faf 0x307a10cc1a10431)) (q (w 0x24ec33048dd899e 0x1b7664a86dc8cc3 0x2e6a160c4c90581 0x169c36944c9899e) (w 0x13162628ae48da7 0x294a10ec4cf0439 0x2dd41fa840b065a 0x2b9627a866e94a7))) (q (q (w 0x2e6e1428ba90855 0x1f025d4c33d0f11 0x8cc09f4c1f8936 0x316e2c3846d08d2) (w 0x1dba62ec0d313a1 0x33ec4464c61823e 0x28a44d88bce99f7 0x1c140bf87069a07)) (q (w 0x133419e883682ff 0x307c47f44cd8842 0x6a260fc50d0662 0x10e43fa4d05845e) (w 0x340c31c47f18fe2 0x31743c44d039452 0x20a43fd87470ed2 0x212421c882e98bb)))) (q (q (q (w 0xc4e18984269a0f 0x1522684c081041d 0x2644234d0b88b2 0x250461f84f08133) (w 0x1ab60db86ac9283 0xaf22e2c5c51385 0xb861708d0d8236 0x2922360c6c10665)) (q (w 0x343e1f48c5b133e 0x316e1f4849b18b5 0x1ffa0bfc17f0e11 0x70c49647f18fe2) (w 0x25e428c4d11866a 0x10bc1e483350af2 0x239426445198856 0x239608f847d0f62))) (q (q (w 0x25e66198c290f01 0xc4a689c22f1825 0x13d428c4313862e 0x1d242958b3e8a33) (w 0x113443a8ce90dc6 0x244259fcd03112a 0xeec269491181e2 0xb5413f820e9a2b)) (q (w 0x1d242c588869a2f 0xa6c371874d0e8e 0x273a68ccb3f112a 0x230c5978a4b0416) (w 0x315411886a516ce 0x8c40ed89929a37 0x347668d812a83b7 0x270a68cc4d91a31))))) (q (q (q (q (w 0x21ac43687430a9e 0x1134221887519d2 0x1bb435d85bf0b7a 0x1bf459f8d190d96) (w 0x270e68e84d9112a 0x180a59fc18f0df1 0x2b5433a84dd15f6 0x182432f86ed12ba)) (q (w 0x1ce44e482dd112a 0x33a443b87430e5e 0x1134221844919ca 0x1e3a39cc9c3167e) (w 0x6243c4878b0ab2 0x3bc3c945598df2 0x270e3e7867490ef 0x25743d9881711e1))) (q (q (w 0x110c28285bb0b16 0x153c3cf4b3f8892 0x347e414852b1a33 0x29e268cc6391a31) (w 0xc4427f860318ce 0xf2468c85730346 0x2cfc68f80ef0856 0x197c224843915f6)) (q (w 0x1b5c44a86ed0d96 0x3bc28c4d1993e2 0x346442f88631a0e 0x1aec4f886d709b2) (w 0x165c59f4d198dfa 0x1e3c44a86cb0f22 0x156468c84dd0312 0x230c62745598e72)))) (q (q (q (w 0x156259fcc550356 0x108403b4d199a3a 0x2b8a68ec0cb01de 0x1ee268fc28b016e) (w 0x1be40c48789060e 0x257427f88f09a43 0x14ac435886d0a26 0xb7464d495d95f6)) (q (w 0x1b3a64dc7fb106e 0x326c295895d09be 0x197c36586ed0d76 0x112422188950dfa) (w 0x1dc077842f066a 0xeec5b644df8872 0x137c41e888d0d0a 0x10ac1f4842f066a))) (q (q (w 0x348421c807701de 0x137e39c8d190ab2 0x32d22acc53f0a25 0x292a39cc2d105e6) (w 0x17c5d981cb16ca 0xb5417782f3027a 0x257611881f7115a 0x1ce639c81f51969)) (q (w 0x1e2c3bf8cfb0f01 0xb3c11781a69937 0x3bc49f4cb585a2 0x1e244f78836927f) (w 0x14fc2b44cfb8ff6 0x14ac231845f09b6 0x10e421580769a33 0x348e49f87309a43)))))))))) (q (q (q (q (w 0x224c3844d25815a 0x9fc107807b0102 0x11f43d84d278196 0x318a694c8210ebe) (w 0x200c41287b10c06 0x30ea695c75f0f42 0xcd40e181cb125a 0x1124695842f0512)) (q (w 0xa3414c86f90872 0x1a9c35d8d270612 0x7dc44a86fd0cbe 0xb5c17a82ef05e6) (w 0x349e0fb82d105aa 0x1ee4451829914dd 0x1aec295886b10da 0x22543718c950dfa))) (q (q (w 0x3bc5b4872c94df 0x21e45b54b698196 0x32c077872d19ca 0x98e131859c9a57) (w 0xa342e1830904a2 0x13fc57182890ad6 0x21b449689e30386 0xb6415e459d8a56)) (q (w 0x19d42f9809f0c06 0x4a400c8cb10f46 0x1e2441b8cfb1172 0x1ebc409884b0ff6) (w 0x34ac21783350b3a 0x1134221844900ee 0x12400586f90872 0x182c44a86e30cbe)))) (w 0x1aec2f8860d111a 0xcfb8dfa 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634694),(17,8597119575042276073612),(35,50780788066544879878111366),(37,117660227911766),(45,770203506942501000),(48,3383667),(56,66497856833785376934101131),(59,14362820694),(66,11678122127),(67,117659959230615),(76,5111781306086415285293226949607455),(84,1139547611231649980),(96,64383048328715367900954771),(103,1012654900665982928595003260938),(106,83568722632727),(124,1026919683100868776),(125,183624952004622),(139,123615100178952994481725446),(149,1425502),(159,914332989407846546),(161,119859250954395),(162,107214867234971),(167,14362001441),(168,76170628652456088264343707),(175,121508719665298),(191,85772108693537),(199,10201341985),(210,873790146729820294),(211,873792345753075846),(212,873796743799586950),(213,124804368777350),(214,931039112868096016611281748041),(215,873791246241448070),(216,873793445264703622),(217,873797843311214726),(224,107214464712872),(227,161631833481222),(228,161635054706694),(236,7708172398800109287982643586490397),(237,73450729886136376067539078),(238,6715403066234830438534),(240,128108541313191),(242,16712106153),(247,163831125205002),(252,124806113878154),(253,102266125508746),(268,30225580726326077035724806),(270,7017998479299053705291418459914246),(272,11289920813158069854226),(273,11289920815357093109778),(283,837769598330101906),(284,1666466566462398514),(285,1089971177462849682),(286,1089973376486105234),(287,117570471193471488694116358),(292,921139219441970303187357958226),(294,25942769225122153660684405521167855158816384720922),(297,126034796609696959604080660),(305,7626493056676983223133020365422626),(323,828762947891413043),(334,9150125523854927757336),(343,1116994424494424089),(347,117570471175457090184601610),(348,6899906540717149864070),(352,1585333595798208585),(367,11585118260682304167978),(368,11585118260681968443421),(372,522480785271013458),(373,37480390031619712922959900),(393,1761475),(398,517970588104065111),(399,14499591248083033849922),(417,827042477460491792596444201032),(420,1139547610493149365),(421,126458200129735),(422,126457260597382),(428,13208332681419164295238),(434,1094502817254269082),(440,247615514018863101733507317766),(442,1558295504352436235),(444,14631403723),(445,13691871370),(451,309514329630138465305336471574),(458,1135037408963862670),(460,139104597016748),(462,86441664338046867269173273),(492,12470404365078758055954),(493,12470512451469814947858),(494,12470512453668838203410),(504,1089990970954121427),(505,981902380739747986),(506,1089988771796639890),(507,1089990970819895442),(514,100062068129825),(516,4206308054402073018419),(522,1441218405239021600),(530,1139547609687875765),(534,118210788769875),(536,8523418197380820164758),(552,2434136767347830231678982132613144),(555,29319919523416011876589593),(568,986403777450582091),(576,123709823328401),(593,9335079443522806939842),(594,8412710713539151020189),(605,1135030266232520860),(606,133605361377430),(607,1135028616763613340),(609,100954456531808267377655878),(610,563013731606028348),(611,3579060207452397428761),(612,190221686366234),(613,29319845686869884500394006),(614,846820508149126330986011484182),(616,1585333595798052896),(617,1504258906229702670),(618,8296213655892576140887563882840074),(623,76171477256710725674213470),(635,194621209362531),(636,139104932905173),(637,1982691),(647,1094498968963309715),(652,111838847151484509965148263),(654,128108608544978),(657,9298140900131283918875),(658,515044718237942536394796777608),(665,4427691511731091570722),(669,136355080093896),(670,128108541313192),(672,8929070911221921120426),(683,16913375436),(684,13208359706316939812934),(685,15906472108),(694,139104597278893),(701,1396217599444312114),(717,13724918087124272185396),(718,4193027434846080747202703198239382466636333088),(719,13724936103172250435636),(724,1139544311555645621),(728,9335169527058145902764),(729,1117027414004367540),(730,76171514069136283052466355),(731,1135043461982617780),(738,34714767393885933318021884050347961804440849514530),(741,1693419988130259005),(745,963866535243046998),(759,921139219441970303187357696050),(760,3539038),(761,14351864145614343323654),(762,13651153631026661179442),(763,14499438098204019736582),(764,1825580289944514897476308764278790),(765,213311967100962),(766,34458075469069042502090770),(767,14942159955973048975366),(768,15089733908562725388294),(769,224856839192610),(770,563003285909766176),(771,1896046233139953702),(772,3481969),(773,3514655),(774,3547451),(775,123708749971630),(776,3186967),(777,118477903405421912725274630),(778,282270278373146871828672757766),(780,3318043),(781,3514653),(782,3547421),(783,3383583),(786,1117015865104793657),(787,3547423),(788,216060746170402),(789,3187015),(790,1116992773615460380),(791,222108060123170),(792,139104933011640),(793,3186987),(796,1117025763930816617),(797,14647165200672710262850),(799,2435231450148756340742),(800,1135044011537080521),(801,3186995),(802,963869287847886934),(804,14429634631),(805,3383607),(806,1135030266030686301),(807,3547447),(808,1121514518809747640),(809,14020088509750529630285),(810,423371354281492506),(812,14020088512500852293692),(813,37480390031619712855851036),(814,80273610948638),(816,76171514204267911373545639),(820,3547457),(821,14942313105852063088706),(822,2028448957264014187361744988487686),(823,1035908187906162790),(824,1089951383434608754),(825,702641815480746012),(826,15052993570294320398402),(827,1116972981198831736),(828,199018182058061),(829,1884387),(831,69521499733015900289843230),(833,56825896802486888877424785),(834,3514703),(836,3187027),(839,6383294111765278867592),(840,3449175),(841,3514711),(842,12765583798204147130397),(843,777460802746696892727100358698),(844,4612109407376003186748),(845,37481017459632091525709858),(846,2842718),(848,2515266406971510306941989988876316),(850,1859759),(854,8929061902373466005673),(855,3514721),(856,136355885244595),(860,3383655),(861,3449191),(862,3481959),(863,5132066197314388150353245138157755),(864,69823878766432928606552258),(865,3383659),(866,3416427),(867,3481963),(868,136355885326525),(870,1666395090958565426),(871,68726456827984),(872,101167352135815),(873,1139544311488749772),(874,3121523),(875,3416435),(876,3449203),(878,62476231120297846563851675032787419202),(880,10551929453568162258970),(882,299612622926008835875686055961),(883,8412728729038447247554),(884,282280555275775397087943393298),(885,122408203798455938494070850),(887,9298276025712023183453),(888,3357699279667662995487),(891,6510313560),(892,53332622901280),(893,133605763907758),(894,3440734),(895,116560246309013),(896,130306826453197),(897,1504258906498195536),(902,76473745596115677668245698),(920,684627416971264024),(921,1094478076094898330),(924,76472970648196653763477643),(937,837771247530205330),(938,136905573933257),(953,846779546028187787),(954,202318528970849),(968,68727262134364),(969,6752183951195412414550),(971,819735405792378934),(973,837749804301860922),(975,4612231017761222754398),(977,14315123807345938333762),(979,981864992377716826),(981,1008886590141939808),(984,193520556802080),(986,175934276075552),(988,544992186069614648),(990,1135006073687965820),(992,9003105606939157643476),(997,116004785717339),(998,846779544618852499),(999,1842040973782655010),(1000,136904767873081),(1003,8412701696994047139994),(1016,9150593984536695742522),(1032,1441184320109936669),(1075,133605361377478),(1076,183624952004678),(1077,196819561537603),(1078,196819561537571),(1079,2629919),(1080,11843233051280771596310),(1081,1117019166458323040),(1082,9150621011629736509529),(1083,64986515001748312434982998),(1084,10551947470165694996502),(1085,86447346669393527331102742),(1086,120406858768459),(1087,3449209),(1088,9150404814659709632569),(1089,8264979067335235330075),(1090,1585320401054597151),(1091,1693419988130259032),(1092,8486484160886587252763),(1093,29319698112917294823981078),(1094,3506270),(1095,123709823754443),(1096,8929215044004330766411),(1097,423355959239426062),(1098,3383390),(1099,3088478),(1100,68725785722940),(1101,436900847076114464),(1102,436900846807679008),(1103,544999332895195192),(1104,517970588305244198),(1105,544999333499224152),(1106,950361788171845811),(1107,100617260548153),(1108,1094495670428688586),(1109,1835103),(1110,1094478076094898346),(1111,126450683093025),(1112,423369154989801494),(1113,96722109052197495193927712),(1114,101167352135703),(1115,118210788794503),(1116,10551947470165694996494),(1117,15033565217),(1118,8965991420966902775942),(1119,4206308038458818846738),(1120,1396182408629731366),(1121,76171477315281164759933111),(1122,53332622934048),(1123,118211527385238),(1124,837771247731761298),(1125,139104596893867),(1126,963870386016665623),(1127,2028478672963555933725056765018140),(1128,1139513522008596634),(1129,963850593868234838),(1130,102816753819802),(1131,55314591967526261657600136),(1132,3481935),(1133,3449143),(1134,50032745693198),(1135,4612208486565456117789),(1136,707150362641645626),(1137,3383643),(1138,436899195593687069),(1139,139103322202272),(1140,3416379),(1141,8264992611671437213754),(1142,1562817797959811164),(1143,1134987379708313724),(1144,30226244885683271100694562),(1145,9335079445721964413122),(1146,1089998668676251814),(1147,139103590367388),(1148,1753183),(1149,14765744323),(1150,162184676409378),(1151,16980418780),(1152,232749654376493142173167042574),(1153,1117010367546572857),(1154,9150593984536427307062),(1155,297140974714950986839901093940),(1156,3416445),(1157,16980418748),(1158,133606032556210),(1159,16309330098),(1160,120410953146515),(1161,133047819984926),(1162,14430003350),(1163,1139547611231699122),(1164,3383631),(1165,2892111),(1166,3416411),(1167,139104933011688),(1168,1425503),(1169,8929260079443331440723),(1170,138548934582331),(1171,1035930179346415677),(1172,1089973374874959933),(1173,9335169527060293624013),(1174,1612355193964904486),(1175,16643981407),(1176,1103514963975757970),(1177,8265123215508995563547),(1178,16309330130),(1179,118211795427475),(1180,1035930179346415643),(1181,16711983288),(1182,842274297670213779),(1183,6752197464743073595478),(1184,76171292766769587997114524),(1185,208915598639164),(1186,1657391190574424144),(1187,3121515),(1188,16711614581),(1189,11806461175166765604889),(1190,445884951620042758),(1191,1135043453391888414),(1192,76473708738656327737770163),(1193,190773656780860),(1194,136349642858551),(1195,9335079443521531822237),(1196,208915598835804),(1197,199019994038346),(1198,626471110534501579180253347979),(1199,916185046192899940987576410215),(1200,792358097817846380900806754336),(1201,136352528539703),(1202,986406529451647123),(1203,93698687838109396166205462),(1204,990912328639144083),(1205,11585073225236054728730),(1206,8265136760399987286172),(1207,563001634427650090),(1208,14698438810),(1209,10551929453568162258958),(1210,1094495120404332698),(1211,68917073743777162006716566),(1212,119857236893723),(1213,136351858401432),(1214,9298280542513307353300),(1215,9298001285247925452954),(1216,13872496542762007986201),(1217,1121523314298642585),(1218,16711614569),(1219,833265998635532440),(1220,1121530463070748872),(1221,233653469265962),(1222,8080110805131523776537),(1223,1135044011537268948),(1224,8597209675625951494338),(1225,1094477526070509718),(1226,15101173920),(1227,1094477526070542490),(1228,450391852064268298),(1229,819734302857355287),(1230,136905573867689),(1231,133605831188693),(1232,1094498968963555482),(1233,1139544861244612796),(1234,995408227322675336),(1235,120410617782426),(1236,851278746333962378),(1237,10551929440923711389721),(1238,1094498968359362743),(1239,2842911),(1240,4612231017210527285304),(1241,436900847076180000),(1242,423388948615282714),(1243,6174761042),(1244,990912328639283394),(1245,1441220603993653277),(1246,15101239453),(1247,563003285842886688),(1248,916185041101049062167285293083),(1249,309515236066230751995881824290),(1250,968375634912002185),(1251,2028466291749516060052333485178886),(1252,3473502),(1253,14020088509750865256508),(1254,1558296054712229917),(1255,134702725243050),(1256,86441664356061815668711446),(1257,1099011914909311159),(1258,114859759342606276786298912),(1259,4464548966684518973472),(1260,1657384043413250121),(1261,64987585052536518210691208),(1262,4206308040108220506130),(1263,423355959239458838),(1264,202318528970832),(1265,1612355193965133894),(1266,1396217593001820182),(1267,62476251402708054862894843431422951458),(1268,202317388120161),(1269,61057026490673648194666635),(1270,122408351372412926619615298),(1271,3468397745861227175958),(1272,3407966),(1273,4612122919274195189789),(1274,104580016172208746046119962),(1275,36272091640017462015459362),(1276,423371354281426970),(1277,3121246),(1278,563013732344250460),(1279,1747451634826797090),(1280,1585320401457348640),(1281,842273746773524627),(1282,76473524199153047258488986),(1283,517249969341432039186687935647780430217282),(1284,423370803921633306),(1285,1035946125889700034),(1286,202324166148200),(1287,1825580289944514910987658006249487),(1288,14430126215),(1289,436900847076179993),(1290,76473524235186243129000075),(1291,7674606722724322705543),(1292,14429634643),(1293,12802477288001504935968),(1294,240188780772735499330029838367),(1295,133605092679827),(1296,12765709898993713274909),(1297,86441553801710807428620317),(1298,1121529913046376658),(1299,15906644173),(1300,544992735825428536),(1301,202318528970829),(1302,517970588305276970),(1303,950360688727310483),(1304,1121529913046130869),(1305,123709354041488),(1306,1139547611231781084),(1307,118210990096519),(1308,15101198369),(1309,136902688047273),(1310,1094495119531794579),(1311,247607957051790782301506453510),(1312,134706416558269),(1313,136904768413865),(1314,12765561280205473407007),(1315,13356541721273845833802),(1316,9298276039463033012434),(1317,1094477526137757862),(1318,3514715),(1319,11437373169657520209951),(1320,986391685037965469),(1321,8929210537651897254026),(1322,139104597278924),(1323,8412728714190879137937),(1324,1135043461982617789),(1325,6752269527285920612497),(1326,12765845008632473411666),(1327,3468402267056396263453),(1328,133605831123122),(1329,1504258906900848714),(1330,86441553801713007995387935),(1331,8929215044004330766540),(1332,2028456387322249135360833805762570),(1333,851282596369686674),(1334,1558314196654088221),(1335,36573806496011214872215624),(1336,423388948614864925),(1337,123708816728209),(1338,2028466291749516082572530645458959),(1339,12507189738243388162054),(1340,1711436585998639196),(1341,601692660903777071975251804186),(1342,100615380738099),(1343,990912328639324365),(1344,1094477525197996179),(1345,1630356946144419851),(1346,563013731404709948),(1347,1094495670428213395),(1348,238048294404128),(1349,51681073496096),(1350,114852565067372739238002739),(1351,136904701190297),(1352,1139544311555875029),(1353,9335169527061367455956),(1354,101167351095319),(1355,9298280542513307353309),(1356,247615514129584100224161562642),(1357,1666466560019808338),(1358,16617195862012337758510131421869432838),(1359,1842038774759366690),(1360,103366643630131),(1361,103366642786331),(1362,1089990971021230278),(1363,127008022913159),(1364,14430027859),(1365,118210789040281),(1366,1139544311555612853),(1367,1504253958830006342),(1368,8296332500252484392701897606357010),(1369,6937420966373282454330931436748870),(1370,76473708779200817468481708),(1371,15906463915),(1372,968374537145409671),(1373,73449401725068866288173190),(1374,76171514204267914326606024),(1375,62871706699349633019265160),(1376,1089975025887764626),(1377,8929066404872709161106),(1378,8356662278288005366263019322441762),(1379,68916704772860842610278535),(1380,1396214294534086678),(1381,1121529362954821816),(1382,8929215044004330766538),(1383,139103322202320),(1384,139104932528309),(1385,114861825377949682839814200),(1386,7707625170971151912696707281289250),(1387,14429085719),(1388,1089990971021205705),(1389,1099011912359174291),(1390,1089998118048161993),(1391,53332622934045),(1392,1612413472376422503),(1393,8929061901822569136274),(1394,8486159875327285682275),(1395,12618090908207934595091),(1396,136351656902713),(1397,116009685147786),(1398,57128644878783260614418486),(1399,846779546028163211),(1400,1441220604195176480),(1401,1026919682631098536),(1402,990912328638898323),(1403,8929066404873044705419),(1404,123615100291544634567647238),(1405,1441220608355901472),(1406,14020966716625668972576),(1407,122407096840658888262115334),(1408,8412728729037172129949),(1409,8412728721890346549405),(1410,1441184319908610073),(1411,102816485294234),(1412,1094478076094660755),(1413,1139531114798727325),(1414,1139544860908757171),(1415,139104932503705),(1416,601707171482019217629267410998),(1417,1121529913046163637),(1418,103366643761299),(1419,10551947455322220896270),(1420,76472970792326687394119834),(1421,1103514961828012178),(1422,13356577739623692501066),(1423,1135011021960085660),(1424,873796744135131270),(1425,8966135548799832473746),(1426,1715937986267111480),(1427,1094498968963571890),(1428,1094498968963571893),(1429,73450582456316567458594962),(1430,96218408665131),(1431,9298276039463032750258),(1432,69823878766432928203858114),(1433,76473561110659443088392348),(1434,1666395641519857746),(1435,15369437304),(1436,1878064824006098994),(1437,11437499272096421175334),(1438,128107534688406),(1439,623996742166607659126263726214),(1440,215507903242246),(1441,1139531665762648237),(1442,1089990963504111706),(1443,1666395641519857714),(1444,9335174031210079281335),(1445,174),(1446,1008892086827352125),(1447,73146875099735434166681735),(1448,1089970077414260850),(1449,133055739748507),(1450,98967590600734),(1451,824256600088977543),(1452,7674750867599413854348),(1453,76473487157030168680571050),(1454,995415378779332754),(1455,139104597016747),(1456,15906472107),(1457,139102516641963),(1458,833262149740863630),(1459,1099011912761753775),(1460,389324238186601568387996183148891504058392),(1461,9150566928848098377817),(1462,183624549400646),(1463,133605092409491),(1464,6826115058623392628870),(1465,6899888524119080394894),(1466,120410617364618),(1467,28723388447),(1468,9298172442926768193692),(1469,76473745663672971553325268),(1470,1035927977571672118),(1471,51989713904173907562283144),(1472,1139513522210095274),(1473,15100805213),(1474,968389380820631698),(1475,788210208870621214),(1476,788223404419457159),(1477,788223404620783751),(1478,8412728724089973784721),(1479,9187239741167089385617),(1480,990912328102027403),(1481,7416311777694326096017),(1482,6107561998),(1483,1139547610761617589),(1484,14630346782),(1485,73147945024407458219982998),(1486,990912328639144093),(1487,73148498570861901959028936),(1488,1135026959375114270),(1489,1117015863091470423),(1490,1117015867252736089),(1491,684613670324084766),(1492,126449676247070),(1493,240188780772735502075587452954),(1494,14295900304),(1495,4612231010613658894424),(1496,1049465171444646082),(1497,68916815309192502525001883),(1498,941344690761965702),(1499,824241750708305944),(1500,846779546430816403),(1501,8560298174177856389209),(1502,58639839069350577686372486),(1503,123709756276893),(1504,6789217058629136621704),(1505,120960977617100),(1506,120406858768467),(1507,1612351895497400358),(1508,1115169305105191638688290884918023634225807366),(1509,1135033558256771143),(1510,1035946125218201734),(1511,1135043460975263849),(1512,1116991675178483832),(1513,199018182041642),(1514,981870491076845706),(1515,6789226075725204103318),(1516,968375087236792473),(1517,13651113095330339184727),(1518,1139540463198101692),(1519,76171477310752275358351477),(1520,56826413437437686706421902),(1521,124806650757288),(1522,8412557571359201657000),(1523,1026919682631073959),(1524,1135041812513841332),(1525,9150404784419448447030),(1526,1693419988130259000),(1527,1099011914909573335),(1528,133605361377415),(1529,990912328102273181),(1530,208915598639133),(1531,14020646993489933598780),(1532,68915671624569631903293594),(1533,1094477526137757831),(1534,68915671629080378624761991),(1535,6457018031068129869854),(1536,85222285762590),(1537,101167351849095),(1538,136903225057464),(1539,842270998262898835),(1540,968374535332282392),(1541,1878064824006230066),(1542,3689592037711708176390),(1543,698140964632444958),(1544,120410617364555),(1545,968375087236792467),(1546,1040432681274720431),(1547,4612231017210527318076),(1548,11437499272096421175318),(1549,1121521114201645228),(1550,1139513522210095258),(1551,9335147001915733975254),(1552,810742502202212376),(1553,846779546028318867),(1554,136351656837177),(1555,828762948898177171),(1556,981870484633411611),(1557,1035947768780972122),(1558,123159932829771),(1559,963853886832238615),(1560,1008905284121591904),(1561,85768014356507),(1562,6862891406993494630427),(1563,963872585039691799),(1564,963870386016215063),(1565,1035926881885814886),(1566,222109201014823),(1567,1094495120404390089),(1568,11437373169657520111647),(1569,86441664356074460052430873),(1570,6124994650490130194503),(1571,1441184869798633497),(1572,539779337260333621221463228444),(1573,7932973744041330139274),(1574,1121498024188764299),(1575,7158165463545855164550),(1576,2040037),(1577,126454038577185),(1578,138555110088899),(1579,1099011913835569335),(1580,118211594313875),(1581,5132051336895576141538501596733596),(1582,5801338663746843256998559864307744),(1583,6863017558368784269427),(1584,9297861642867312123931),(1585,123314123386407213708361757),(1586,1441182670641168413),(1587,123315045737123898500644930),(1588,36272091640017462015500322),(1589,123314898185690955624579138),(1590,161635054706711),(1591,7896048723000072126550),(1592,56825417187140972093513867),(1593,1094495670428459155),(1594,1657384043480326221),(1595,3763586179589405425670),(1596,3579091738697773875229),(1597,233653469462570),(1598,14630486083),(1599,68726054174762),(1600,53330340937759),(1601,123314123327853821684154434),(1602,64684172933940255078326358),(1603,68917073694226017743511697),(1604,8412728714191080497297),(1605,1842027227269840925),(1606,235851754471456),(1607,123709018022033),(1608,16712007737),(1609,240188780772735502077399400479),(1610,206716307021912),(1611,8966135553199758000274),(1612,15101198429),(1613,73148055830923205643845654),(1614,226505905635360),(1615,117570471193471488694116367),(1616,435581536260718628928667508219811134177309),(1617,96218677100583),(1618,9150404767373192331294),(1619,93698208146201735961165839),(1620,8043744286519219970071),(1621,136128068440738034159215693611858126782470),(1622,8412728724088966873233),(1623,15827716260403152658446),(1624,3579091738697572548634),(1625,119857237680263),(1626,58639839069354975732777094),(1627,309515236545922659105995464738),(1628,6863008500583537827867),(1629,66196547657538609962229900),(1630,170157800778040553344717702170278820536326),(1631,9150125523854927749144),(1632,62870046285209169762017416),(1633,4243174508307478405146),(1634,1612345298024849446),(1635,122406174399872410482499590),(1636,851283145185796126),(1637,64684505060910222651138134),(1638,7859141725703172726934),(1639,436900846740512800),(1640,111829881506892948957519927),(1641,8043185786288417079348),(1642,5111711970866114490478215791067284),(1643,156546505898354161178027518096747805097990),(1644,1558298803491299357),(1645,104578946288075717856411679),(1646,113648177664765879021682744),(1647,123314123386405015289085977),(1648,837755302261809179),(1649,981883686357368922),(1650,9150422813660022513722),(1651,139104932520117),(1652,9298275989428407902297),(1653,9298275991627162722397),(1654,9298122867041077305433),(1655,8486186877131357364311),(1656,626472924476817994559859818664),(1657,20605488388509700368837802018717843488),(1658,8965959893569615552647),(1659,626472622208433570110374314157),(1660,1103514962096447634),(1661,337598327712475634691176909642717136142368),(1662,8043618171433854951451),(1663,708167594684214036332414230550),(1664,7895909108658951888924),(1665,623996742129907791674471022648),(1666,7158178974346951868550),(1667,9298167937122211668057),(1668,788223404419457163),(1669,13355929149258869325851),(1670,11584825526706189361181),(1671,5111781311830288951767624748294300),(1672,1612398079213772903),(1673,968376736571383955),(1674,1504258906900848654),(1675,56524034363538295227605134),(1676,500953135672865723444028548629937009606682),(1677,9298276039460415529135),(1678,846807208674009653027745235014),(1679,8929174493463661822102),(1680,7748470262960195641433),(1681,55313927821680965919096856),(1682,55314075418151553732362264),(1683,344403974422132276189708737014285663453216),(1684,106393515870359593413165088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575824,get4 s2575824 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575824 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa43a484f51381 0x11bc23683690792 0x1cb467284a713be 0x182c06580ef16d2) (w 0x27c436b86c5111a 0x10bc19a859c96d3 0x197c00585d516d2 0x1bf435d88950dc6)) (q (w 0x2da621c8077089a 0xcd43d8887d10d1 0x2da443a80ef085e 0x33ec37c843900ee) (w 0x225444686a70d0a 0x180a43ec5d509b2 0x21f25b4c675160a 0x21f609584df1a4e))) (q (q (w 0x197c37186bb0b39 0x29ba2cec8950dfa 0x22744d983bd077e 0x32c4ef8bb694df) (w 0x34644c98b44976f 0xcd449689e30386 0x34a4215842f0792 0x29bc21c844d176e)) (q (w 0x1a9c3658a4d0d76 0x2d1644a888d0dfa 0x20dc68cc47d1189 0x4d409e8b450ed2) (w 0xcd42ce4b45822a 0x113403b8bb7085e 0x32022ceca6f0872 0x1da44938c63153e)))) (q (q (q (w 0x1ebc67d889b026e 0x16743c4884b1026 0x2274224800b022a 0x137c2ea8b450776) (w 0x3c4501459d90fa 0x441468bd690fb 0x307416b82f30612 0x209c1178cb5127e)) (q (w 0x280e46988050e7a 0xc241468d13189d 0x280c1898cb505ae 0x197c5378439089a) (w 0xefc6504a03912a 0x225444e89b30cbe 0x20a41518bd8953f 0x1da454f843910ea))) (q (q (w 0xb5c17a82f315e6 0x8bc65a82d5183a 0x212c426866f0026 0x136450187af1026) (w 0x10bc6888d1e9407 0x2a7e0788a1f1a42 0x2a7c43bc8770e61 0x29bc21c844d00ee)) (q (w 0x1c8a54fc6fd0d76 0x30ec3b482d70d06 0xa3414f86950612 0x304c41b865f149a) (w 0xfac44a888d0396 0x347c1e480ab016e 0x1dc0778a1f1a42 0x1fec37c843910ea))))) (q (q (q (q (w 0x13645018a9f0cde 0xa7e2ce812b09be 0x313c0d781b3055d 0xabe20b831310ee) (w 0x10e42268d250f25 0x392341c66f14de 0x277c3d180190c22 0x1d7c3bf8cb1162e)) (q (w 0x22343058821104a 0x113422184490856 0x1aec4358a6f0872 0x396134852b0dfa) (w 0x10ac41484391365 0x39441b876908fa 0x25c08a813b0262 0x167434180b5015a))) (q (q (w 0x348437c40e5853e 0xa7c34180b5015a 0x1d3a072c59d01ca 0x197214fc18d0312) (w 0xbd43b9859d8312 0x31c414f4611853e 0x8f412b825902fa 0x10e40c48c9a8d07)) (q (w 0x280e253846c90ef 0x32c20f88770792 0x136445d8683050a 0x1a0e03b8439053e) (w 0xef4279867909c1 0xf241ff86dd0afe 0x32c68e841f0676 0x15ac2c484390a56)))) (q (q (q (w 0x138666687c08677 0xa240e1833d0a2d 0x63c2ea86830676 0x1a4c44a86e30d4e) (w 0x21ac4f886c5111a 0xa3429586fd0d76 0x1dc21c88a30f72 0x70c32485168d07)) (q (w 0xd3236ec18f01de 0x10bc0488a6f918e 0x184434180ef153f 0xa7c0368081031e) (w 0x22bc26c817d1176 0xbd465a46118b3a 0x1ee4146810c8d07 0x2c5e05e80770872))) (q (q (w 0x63c07386dd0511 0x348450f8d1e968b 0x2d1414687b90dba 0x14ac37e86bb162e) (w 0x5f40c780e7053e 0x2c14f8683115e 0x4ac26f86110026 0x4d414f461181ca)) (q (w 0x32c19d88768dbb 0x1b8c353818f0baa 0x1b144468693112a 0x1bf435d886b13e2) (w 0x1dc21c88a30a56 0x8f412c810c8677 0x63c005817d050a 0xa2457084e090d7)))))) (q (q (q (q (q (w 0xa342c4833b10d6 0x1dc21c87b91146 0x14ac14f818f02fa 0x145a19dc6fd0d76) (w 0x3bc21783351946 0x14ac37e86bb0676 0xa7c09b88af031e 0xcee02f80650dba)) (q (w 0x138614f81310b39 0x348445788a70f71 0x167405980ad016a 0x137c308833b09c2) (w 0x331a072c0e50256 0x1f5219dc62f0032 0x2fe467544df81ca 0x1ec410781cb0e72))) (q (q (w 0x225435387270102 0x137c0fb80e510aa 0x219423d87b089c3 0x207468c876d0d06) (w 0x4228bc8950d4e 0x39c12082810396 0x20b44c6874b053a 0xc241468d130f1a)) (q (w 0x32d416a82d703e2 0x225432f85171076 0x8bc40e885504d2 0x137c07284e10cee) (w 0xfec12188f081cf 0x26cc6588655077e 0x47c63c86950612 0x225432f82db08fa)))) (q (q (q (w 0x298a140c88d149a 0x22343428ccf153a 0x225435387b108ee 0xd344638b5889c3) (w 0x642708077085e 0x1e3443d88b90196 0x1db4393808100da 0x206c3db883b0502)) (q (w 0x223430584df10a6 0x39442e80e70ffe 0x1e3406589d08503 0xea403b8335085e) (w 0x1db4237836914c6 0x138623a83bb0ffe 0xb742a789d50c05 0xcf455786a10cea))) (q (q (w 0x1a14376865f199e 0x1a9c3d88401111a 0x32f228bc6f9112a 0x277c3a5807f0896) (w 0x1edc06580ef1126 0x5a2308c8531036 0xa145cd825704b2 0xc241468611097a)) (q (w 0x1ffc44a865f05ba 0x257c430425988ea 0x964432846d07d2 0x1dc393806d0f1a) (w 0x11d427081490a2e 0xa0422986f90f62 0x182c34286c50dae 0x225444689f10d4e))))) (q (q (q (q (w 0x2174429881b0f6e 0x96607280e70ffe 0x11a140c0a10dd1 0x112c5b440478336) (w 0x3bc0c88a9e89c3 0x1c9c03684e10e96 0x206c3db861f0cbe 0x20439344e190a6)) (q (w 0x1a0e253876c8c23 0x11541b880190845 0x134c53187b10866 0xeec37c8ccf067a) (w 0x25c42987b71076 0x1a9c41682590cee 0x22343498685112a 0x180a34ac0e510ba))) (q (q (w 0x318c64086550486 0x1ec43c682db0236 0x1a542298ccf0a2e 0x1edc41688950d4e) (w 0x1ffc42e88531036 0x27d2073c0e501ce 0xdc228bc88d149a 0xeb4261834f00fe)) (q (w 0x2a9419a834d0f1a 0xfac1f184011076 0x10ac1dd86f90f62 0x225444686a70d0a) (w 0x25c07380f1143e 0x1edc26c82590cee 0x2f22073c0e510a6 0x1edc41689df01be)))) (q (q (q (w 0x145a12cc8531036 0x96428bc9df0196 0x1e343b6883b08fa 0x4540728135027a) (w 0x19b212cc0e70092 0x324c06f80d908ee 0x20ec658878d10f6 0x454429881b0f6e)) (q (w 0x333c446860b0092 0x32fc64046958ffe 0x1db44d582db0caa 0x182c34a81370f1a) (w 0x1ffc08a882d111a 0x145e28b878c8d2b 0x39c12c8695022a 0x1b76072883b04d2))) (q (q (w 0x27c436b851910c1 0x27bc06586fd0d76 0x96434a885d0ffe 0x39c41d878d04d2) (w 0x1384445451981ca 0xeec3c687ff10f6 0xa140c889c489c3 0x231c3588091011e)) (q (w 0xccc27080cb0856 0xbe410485e90aaa 0x1c9c10781cb17a2 0x19ec5568a9109be) (w 0x16408a881d10aa 0x96434a806500be 0x11e423b847504d2 0x1464073847d0eda))))))) (q (q (q (q (q (q (w 0x20ec36e847b10ca 0x32c53e44df81ca 0x1e344ef8c810caa 0x13863ff876d05b6) (w 0x39412c84df026e 0x20b212cc0e7022a 0x11f428b84df9756 0x4ec3c6876d1076)) (q (w 0x96433b81150262 0x88228bc0e701ca 0x27e450483d105b2 0x1804028804f08c6) (w 0x11dc33586750c8e 0x21ec26f88b901be 0x333c3058a4d0f1a 0x1edc416888d1962))) (q (q (w 0x25c08a88531036 0x9a4215883b0ffe 0x96433b80b5015a 0x886072851701ce) (w 0x145c110813309c1 0x45407282590cee 0x6243c640e781ce 0x39607280e70443)) (q (w 0x39e1fb83291799 0x15e212cc4790ce9 0x1b3226fc1a10346 0x39c21544e187a2) (w 0x145e14d898081cf 0x146644a865f12c1 0x28ba2aacaef1969 0x96c5864647816e)))) (q (q (q (w 0x1b761b0810e8d2b 0x234a3eac28d1901 0x2d42c342af855e 0x634339486b8166) (w 0x222e0c4878690ef 0xaf24afc3d519ad 0x199c32b830914fa 0x133c26b87808caf)) (q (w 0x25864618bfa899f 0x1e1a4c0cbf111f1 0xf7c563498d89ae 0x27160048a11085e) (w 0x24824fac4d70f11 0x23e40798005169e 0x2dcc23749819302 0xb4145892112ee))) (q (q (w 0xcb424c842f0066 0x22ac4c0898d138a 0x25de26788f901e6 0xcca4c0c1f705a9) (w 0x135c32e49c58ca2 0x126c2e88a48945f 0x22ac1b2846d1342 0x27146874a7d87d2)) (q (w 0x11a462d8499092e 0x3c53e8067026e 0x26b4215827b145e 0x25dc455850f0b0e) (w 0x1e3a4e2c3e9126a 0x19ec4e24a7d89ae 0x26224e2c4cf11f2 0xfb42c34a9d8b46))))) (q (q (q (q (w 0xc042ed42338466 0x24444bb8a2e953f 0x2aa2563c4cf11f2 0x1844f18b35066a) (w 0x2aa627a86ed0d72 0x156c0dd820519ed 0x126c4dc83df1526 0x126c274892b1156)) (q (w 0xbe4038492b9156 0x664063800d026e 0x1c600583491486 0xddc23781370331) (w 0x2e3403883630e1a 0x24ac27c84e909da 0x126c47f800f01de 0x271447c8ac71156))) (q (q (w 0xd26047819880e3 0x1c42748a6f085d 0x23e44bb88ab0936 0x24ae5548a7880e3) (w 0x244a4bbc37708d1 0x1b2c361895b09ae 0x1e2a361c54f0ad2 0xf2459a4a4389ae)) (q (w 0xda4365846900c2 0x14ac2c586c30ad2 0x282a030ca430a9e 0x24bc3208abd07be) (w 0x22ac27483b100c2 0x23e453e89f5131a 0x27140388ac7001e 0x1b0e2c5892a80c3)))) (q (q (q (w 0x17662ec86d51669 0x3403781f300d5 0x17340cc8c4d0102 0x3bc49085d90b12) (w 0x13c41e48b5308ca 0x19045d88b3d0a72 0xccc24e854f152e 0x125c563800f0932)) (q (w 0x1b0c497898d1156 0x2714521806108ea 0x23e44fa807114fa 0x103c0854061899e) (w 0x7ce13e85d080e3 0x9f61bb813d08dd 0x25a2207c35f0699 0x1574490446587d6))) (q (q (w 0x4c517406180c2 0x25dc5e146c3801e 0x2e3426b87088dab 0x18426b87769243) (w 0x1b0e00486c289af 0x24ae29481c30a4d 0x26e24b4c4e91155 0xf7c490497794fe)) (q (w 0x263447c88ab12ee 0x135a4b4c9690d86 0x25a42674977852a 0x35606a88cc92d3) (w 0x14d42a785d913e9 0x17342e883c90b12 0x11d44bb892f0ca2 0xa3453e8a4312d2)))))) (q (q (q (q (q (w 0x9d449585c2919b 0x1bd4379864f10fe 0xd142178a790196 0x162c26b896908ea) (w 0x2c9453c434594fa 0x11d42c5834513ea 0x125c199849b14fa 0x25a424c86c3131a)) (q (w 0x149415643459156 0x127424c80610332 0xc01489691156 0x16242e6810701ea) (w 0x27d41e483eb0bb2 0x2cf41b385390a9e 0x24bc4be85351762 0x11d403084f1068a))) (q (q (w 0x233427d8a7d1486 0x1b0c4c684970666 0x25a4455849b0932 0xd9e0838b84868b) (w 0x2c9c52480af0ca2 0x126c4a0842b00c2 0x24d424b84990666 0x22ac4b4849d07d2)) (q (w 0x135e3528b4a80c3 0x1861a286c300c2 0x125c4c686c31241 0x23e44b488ab00c2) (w 0x18c425f4061899e 0x10a21a2c193020e 0xc4c59844cf868e 0x261c2c0452590ce)))) (q (q (q (w 0x15222ecc5cd03ca 0x2fd440046c38a9e 0x20ba455c7590de7 0x109a466c75f17ea) (w 0x4c59148f986ba 0x31a18cc319062e 0x97c06440c78156 0x20f2490c10b0222)) (q (w 0x318441e492b8992 0xde61c68378925f 0x242448e89431255 0x25060308ca4871b) (w 0xb60168029085d 0x273447186ed1155 0x60438348ab8eb2 0x1f94068874492d3))) (q (q (w 0x25f64db878092ef 0x261e030812908bd 0x1d024c6c879135e 0x27c45f49c5830a) (w 0x28be0c4878093eb 0x1d824a9c9530991 0x1caa521c7810302 0xb744a14a6f830a)) (q (w 0x311c068887094fb 0xca425b487180c2 0xf244db4a7f864e 0x20c2563ca0b1553) (w 0xa345fb4ae1945e 0x1b0649a86c095df 0x29f234cc0610d31 0x29f6030847513f6))))) (q (q (q (q (w 0x25f2354c6a90f61 0x16ec367497d930e 0x1841dd86f70f22 0x2c362ae812a8b77) (w 0x132258bc0af0ea5 0x1aa476c54f11da 0xa9c5ec406b810a 0x26266288988810b)) (q (w 0x8e1c9839b0045 0x2c962e4851b0afd 0x109a586c0611619 0x102c2088b25964a) (w 0x2a162c48a849663 0x24aa59ac0611135 0x29f423a892f0d3a 0x2aa4360469d80c2))) (q (q (w 0x11d434e84ab095e 0x2912255ca7d107a 0x1a7603081891436 0x21241dd836f0f1e) (w 0x29f441e84750956 0x282c1e48a5e8957 0x20f423a84bf0ede 0x24be0308a7d0956)) (q (w 0x65450dc3c309e1 0x21644978b010e52 0x28743c7492f94fa 0x212450583bb0792) (w 0x20f423a892f14fe 0x12ae03084ab14fa 0x256a497c18114dd 0x2aa45244a1d86de)))) (q (q (q (w 0x30cc2644a5f8cf6 0x1844f8891d14df 0x1cfc4a5876094fb 0x17c43348a7d1076) (w 0x286c0bf494b80c2 0x1c6a0bfc94b02fa 0xf0c647494b94fa 0x11d40bf894b1437)) (q (w 0xac425888f711e6 0xd1c45b417f8956 0x252e462883091ef 0x1e0a5a2c8e31939) (w 0xa7e14f87630302 0x11d414f8a7d1295 0x1e0a4a5c06102fe 0x161a522cc2d148a))) (q (q (w 0x29f62158b23015e 0x2d661e4842b01de 0x24743578a011489 0x11d403089f1111a) (w 0x11d43e586c09403 0x1f2e03084b3096a 0x29144be8b59031d 0x18415889f1123a)) (q (w 0x11d450087cb0cf6 0x1f2e4a5817f0956 0x1f2c4188a2f1189 0x5fe030847502fe) (w 0x1f2e05e80e90215 0x28da4a5c32712d9 0x1a9448b496d81e6 0x1a7c30682bd0422)))))))) (q (q (q (q (q (q (q (w 0x47c16d812b0992 0x25f603088310ec6 0xd142c0827b0bb1 0xd8c59e867b09e2) (w 0x314431888f30a6a 0x6c21a2c5a10b92 0x2a9c2ae802300d6 0x8e1cd819b055a)) (q (w 0x1ae4c688e50e9d 0x1ac3c08c290995 0x146c21780cb0776 0x8c15388c9122e) (w 0x2ccc12e82fb1196 0xf241f6840b0972 0x25f41bc81e5164a 0x11d42d085c90c62))) (q (q (w 0x12ac0bf83450286 0x252c2d089890562 0xa7c255817f068a 0x8e255817f068a) (w 0x2ec42c083ed0ea5 0x255c29a8b3d0cf6 0x314431882b10046 0x12ac0bf85a10b92)) (q (w 0x1ae03088c48047 0x15fc0a1c6c10cf5 0x29f20bfc329064e 0x278c3c441438286) (w 0x8dc4648bc0855b 0xe6e554893486f3 0x2a2a011c3130045 0x1bea255c06115d2)))) (q (q (q (w 0x1b0625f84bb0aba 0x24bc396818b0e9d 0x11d43608a5e8ea7 0xb9c538878e918b) (w 0xe344f848c980c2 0x22643b748e580c2 0x1844a088e5023a 0x1e3c4fd8bf491cb)) (q (w 0x291a497c0610302 0x1e444db86c50b12 0x1dbc49ac36f13e2 0x2fd2497c061125e) (w 0x20043ac8a1d128e 0x18b44588756928f 0x24bc03088e51192 0x32c108894718ae))) (q (q (w 0x267c215858309e6 0x11d4462840b0822 0x6043bc48c58046 0x23960c0876e9193) (w 0x1d8417384751131 0x226603088c5107a 0xe72462c0611269 0x1db43c687eb023a)) (q (w 0x1de2497c0610e96 0x1844f848ab9156 0x14f40f981dc926b 0xb3417f81b5041e) (w 0xd3402f8065085e 0x22ac4bf8cb30282 0x26242be85a50df6 0x237a0f9ca0b07da))))) (q (q (q (q (w 0x1cfc3c081750202 0x4540a6871b032e 0x1bd4313861d12fe 0x1fcc3b08bf505ce) (w 0x16942be81f3107a 0x1b044c48a0b0b12 0x12fc011847502fa 0x40603084bb1132)) (q (w 0x7ce6288b311539 0x12fc0f9810116f1 0x3e2080c4bb1132 0x2e120f9c22d03e2) (w 0x1dcc55d44bb98b2 0xb440f982ce897f 0x169622186e883e7 0x75e0eb80f31325))) (q (q (w 0x1ccc0328131034d 0x6243bc46c1915a 0x247452e46fb8fea 0x6aa44cc9f1059e) (w 0x7c410448ab8262 0x4c40d382cc91bf 0x12fe3b984bf117a 0x2122455c1351155)) (q (w 0x74414149478a9e 0x1f220e8c2311836 0x11d44db497d8aba 0x267c52483c9131b) (w 0x250a4fdcb0d0cf6 0x24242ca83b51386 0x201c4f889fd0d9e 0x20f42a787a51066)))) (q (q (q (w 0x1841a7883b0a56 0x20dc41a84751602 0x270c2dd88309387 0x11d44fd883d1076) (w 0x23122ddcb0d0202 0x24d2462c80108ea 0x15f444c49c3923a 0x284445b83c90bb2)) (q (w 0x18433d84bf068e 0xd8c54285c89133 0x226416b815d09e2 0x1846288b0108ea) (w 0x1944108857a9133 0xf2446d85870856 0x22643f689b70dfa 0x3144580867b08ea))) (q (q (w 0x8c462812b00c2 0x1840808b0d0b76 0x22660fb81a68af7 0x1b042af815b132e) (w 0x15ec33d896d0466 0x16ec4628c511602 0x56e0808b0d0046 0x2c340ad8a7f158d)) (q (w 0xd8c0a8415b88ea 0x26742e482d703e6 0x1e4448485891286 0x11d42578b0113e2) (w 0x19ec41a883d133e 0x8c0ad87f3161a 0x40603081010b76 0x1b3c484852d140d)))))) (q (q (q (q (q (w 0x20cc40389f10dee 0xdf403083bb0a9e 0x11d408084b71062 0x20f42dc899f0ad6) (w 0x19ec2dd815b106e 0x4060ad87c9161a 0x32320a8c40b1415 0x1fd43bc8b770312)) (q (w 0xf244c687f282b7 0x50e25684a90286 0x188c171887f04c5 0x60414a839d10e2) (w 0x286c38944af80c2 0x8c0a18100896f 0x138c1d985a48287 0x2943bc818909ca))) (q (q (w 0x1a9c52682c10992 0x1ffc4db8895111a 0x1fd43fb8475082e 0x2d1466c42c180c2) (w 0x2aa42bf457b8ef2 0xb042d08b0d0cf6 0x1fcc080856b08ea 0x20d20a1c0230286)) (q (w 0x32c56442c18736 0x17c421585870c9e 0x18423a89b70792 0xe6a2d2c83b0737) (w 0x1e322ddc67b052a 0x16ec030876d14e2 0x319430a45bb88ea 0x224c458866900fe)))) (q (q (q (w 0x18408c81810be2 0x20cc39f80d1095e 0x20ec29582950f4a 0x46450d871a8233) (w 0x16ec3b08781106e 0x31f42ea80230ad6 0x11d458682c111e6 0x27343bb41198202)) (q (w 0x1f7c3ab89f1123a 0x46603084750232 0x1843b18a710f05 0x25f4160c29f00d6) (w 0x334a257c11908ea 0x171c17184490886 0x1aac334887f0612 0x14ac14a87b10d66))) (q (q (w 0x1d8441d88371062 0x12e41be829f0582 0x12bc080867b1522 0x1f82160c4750232) (w 0x11d4160875715be 0x20c208cc0610232 0x1b9439f42c18736 0xb041dd839b106e)) (q (w 0x18433d89550b4a 0x23dc25f812a895f 0x242c4ab84b1095e 0x40408c814305ea) (w 0x1dda257c061161a 0x110c26486e90246 0x226c4d9891d0766 0x1f8c3f089b713e2))))) (q (q (q (q (w 0x105c25787df0fd6 0xd3c258856b08ea 0x50c17a890b12ae 0x12be03081010232) (w 0x1f82110c221108d 0xe6c5174405880a 0xa54586867b0582 0x12c42578221080a)) (q (w 0x1e0a08cc1010232 0x26d20c7c18f138a 0x15744c442c180c2 0x4641a2894b0b42) (w 0x4ae030812b0202 0x5821cdcbe319e1 0x41408381a9026a 0x176411a8b3d11ee))) (q (q (w 0xe6433d8207122e 0xbd42e485350c62 0xbd448589570b42 0x12d425984b10d7e) (w 0x4040a181190256 0x4ae554817e8233 0x1624586889719b9 0x1ffc39b829b0256)) (q (w 0x11d447984b700c2 0x6342bd412b8ff2 0x11d409587f50eb2 0x4ae01187f30202) (w 0x11d409584b102b5 0x22b2095c1010046 0xabc032c73300ca 0x157c4e98ab90d92)))) (q (q (q (w 0x8c420b8b0d0cf6 0x46450f81190256 0x19a43da86308257 0xf2416b845d0d3e) (w 0x19ec0a8857f1666 0x1d644a5818d161a 0x1fcc1b785a108ea 0x40409583450fea)) (q (w 0x245a0a1c0610046 0x14d459e867b04f6 0x50c4ab86310b92 0x40409585a10232) (w 0x2f8a011c0230ff2 0x19417782f303a2 0xfb45a481d70356 0x2d2433d85a118ae))) (q (q (w 0x40408c812b0046 0x25a438440238626 0x282c0a88b9e8203 0x2b7458041198046) (w 0x2ae407881a68257 0x2643c641438516 0x56e03081748133 0x10720bac06102f1)) (q (w 0x184273417980c2 0x74603084e282ff 0x5ea0bbc06102ed 0x184230417b80c2) (w 0x81e030845e83af 0x1392157c06108b9 0x184210434580c2 0x10860308422883b))))))) (q (q (q (q (q (q (w 0x118a20fc061083d 0x1841d5442380c2 0xeb603083ac8757 0xeba1d4c0610751) (w 0x18444943af80c2 0x117e030890088bb 0x26c2230c0611365 0x1844e8446380c2)) (q (w 0x12ce03088b0895f 0x227a25ac0611129 0x1843cf44b780c2 0x138e03085f08973) (w 0x2232272c0610df9 0x1844e444e780c2 0xd0e03083428af7 0x28222d2c0611561))) (q (q (w 0x18455945bb80c2 0x17c603089de8bb3 0x2aba0ecc06103b1 0x18444e462380c2) (w 0x1aae030896e8d3f 0x228235fc0610d9d 0x18417446c180c2 0x1b3e0308a1285d3)) (q (w 0xe72372c0611145 0x18460b439d80c2 0x195603086548dd3 0x310a37bc06114f5) (w 0x18463f46fd80c2 0x1ed60308a2c8f3f 0x32c2403c0611925 0x1844fc487180c2)))) (q (q (q (w 0x115e0308456911b 0x33ca449c0611985 0x184681489580c2 0x1ee603087b8912f) (w 0x2eba3c8c0610f21 0x184266489b80c2 0x22760308cfe899b 0x28a244fc06118b9)) (q (w 0x1844f948a180c2 0x39603080e49147 0x275a37cc0610df1 0x1844f748b180c2) (w 0x1860308518916f 0x29b228cccaf09cd 0x1b9c08c48c59386 0x252e349841c9203))) (q (q (w 0x35661c80d50eed 0x25c24aac33d0841 0x2b2c2744957828a 0x56c43c8c3492df) (w 0x26c60f8864492fb 0x4aa4d9c06d02c5 0x654392412b893a 0x11142258674936b)) (q (w 0x271619a83ac888b 0xd12113c2271825 0x237a4e4c3b308f2 0xe624e6c2f100e6) (w 0x4f468b49d18b5a 0x11d44a149d783ee 0x218c173876a93bf 0x27c659e853c93df))))) (q (q (q (q (w 0x18024f9c11b02ed 0x4e45fc49f9819a 0xff4052866c93f7 0x180c3e789d493fb) (w 0xa945a849d598ce 0x246e48d83449403 0x5ea503c1890f15 0x189c2714a09822a)) (q (w 0x2b12514c17b1427 0x2b52516c2dd096a 0x28be25a86ed060a 0x1e2c0c08a570ed5) (w 0x281c422881910a2 0x242449a4a078e4a 0x1d240c2878a946f 0x1a8c2494a07940e))) (q (q (w 0x291e3e78308948b 0x301a52ec3bb02fd 0x2c45ba4a5f845e 0xb5c4ef4a718276) (w 0x74c11781a493bf 0x77253dc289050a 0xb020eecb1f036a 0xec41d44a7d87a2)) (q (w 0x2a161e8842294ff 0x16b42e6825d0bd1 0x1dc21286448b5b 0x26be4d78422884b) (w 0x1a1e343862702ed 0xaa615582a915e5 0x13b2545c49b14cd 0x2012553c4b1032a)))) (q (q (q (w 0x2e7c1f84aa98626 0x1a1e34383aa87e3 0x1082557c4a30bd1 0x20443b14ab187a2) (w 0x25f43f94ab38fea 0x11d41a2489d913a 0x2aee304857a92fb 0x2b1622080d3083d)) (q (w 0x26aa563c21b0965 0x1a4c2734ac9830a 0x108256ac4211597 0x28dc2ed4adf8d26) (w 0x2cc61b783aa964b 0xf44599cb391269 0x32aa59cc8051032 0x120c23f842306ea))) (q (q (w 0x26dc19f8337123a 0xcde1b786f1126a 0x2cf628284ff05d1 0x2d160cf81a30a95) (w 0x1bc459e830b066d 0x24d43628b4507a2 0xe9c210433786de 0x138a59ec42302f6)) (q (w 0xdc0494a899512 0x31bc5dc4b598106 0x262c2bd4b6991a6 0xf407588d69317) (w 0x2dce1468a8891af 0x1c3a5c2c14f0212 0xbc014808b041e 0x55c322803d170a)))))) (q (q (q (q (q (w 0xbc41768155058e 0x7420abcc6f05ae 0x22c38c470f88f6 0x54c0454b85807a) (w 0x53c06585f0973f 0x320a5d5c1150efe 0x54c0854baf8f9e 0x20c3e34bb78116)) (q (w 0x54c5c287191773 0x2eac637803d0216 0x32c5db403d80ee 0x53c0bb815b00f6) (w 0xd5c5d74b85822a 0x177c387834507f6 0x81e23d81d7040e 0x24c0a980290215))) (q (q (w 0x2e7a387c037012a 0x32125cfc0371772 0x2e7c089816b04c2 0xec41a284750bd2) (w 0x20bc01b814f0e1e 0x247448486a7040e 0x15345c286210c3e 0x53c40187a1104a)) (q (w 0x4e441081150efe 0x31bc01b803d02ae 0x201452b882300ee 0x21bc0ad4207904e) (w 0x191446f87c6970b 0x20ba0a9c0c302a6 0x132c0ac847b0bd6 0x32c01483b10116)))) (q (q (q (w 0x81c0a9810b0e1e 0x208408a877f029e 0xdc01e81570272 0x295c411807718de) (w 0x332a01ec827100a 0x201452b415385e2 0x64401e4157904e 0x162c329867482b3)) (q (w 0xd1411184490886 0x180c23a864303a2 0x9140b282eb0bf6 0x197c353830905ae) (w 0x188430f80971212 0x20b40ba845f01fa 0xa3415580cb0052 0x1e8441281130216))) (q (q (w 0xac43ee814f1006 0x1ec3bf804b0292 0x6bc04087c6840f 0x56410380bd100a) (w 0x6440ab88230082 0x4140f442079772 0xd8c1ae81cd006a 0x31405e8333035e)) (q (w 0xaac458882c8447 0x2d2c1118113051a 0x1d40a78827100a 0x644049808b00da) (w 0x81c02081571046 0x1341228a3e8447 0x5d413982750036 0x132c35986270c9e))))) (q (q (q (q (w 0xb5c0b28475068a 0x180412c445f8612 0x6c02680a30bf2 0x56c1398275068a) (w 0x187c32586af02ea 0xec422f865f0cce 0x20b404984490886 0x42c14682ab0196)) (q (w 0x200c3d088250226 0x52415887dd029e 0x1040ab88230322 0x81c3bf81590096) (w 0xd7401a41578446 0x1b403a81af0666 0x64408281df0116 0x41605e80c50082))) (q (q (w 0x22c0f480751321 0x44407e802f02b3 0x6444138805020a 0x2f406282070082) (w 0x644103809302ae 0x23545e0402f8082 0xb3c0f9823b0096 0xbc0a98191104e)) (q (w 0xf401b80050096 0x2da44d841058322 0xf4082877305a2 0x12c01781530322) (w 0x1b1c2bd402f8f8e 0x4162a78b24807b 0xe620a9c1150be1 0x15ea0abc2d70b12)))) (q (q (q (w 0x88e28a82078d7a 0x8ea12cccdf0689 0x286c479445f816e 0x27c2fe45f98902) (w 0xc241388275048a 0x190e27186690c9e 0x190a2fec2450bf9 0x53c3d08825051a)) (q (w 0x192e02582b10fba 0x53c3d088250c85 0x326441146538562 0x1afc3ba87910762) (w 0x17442c4882f0a52 0x12d436585cd0c62 0x20ac32586531206 0x2a7a325c04b0fba))) (q (q (w 0xa342a785cd0b12 0x20bc25a86ed1206 0x1b0454788288ca7 0x15342f582f3084a) (w 0x11441ad835313d2 0x122424683bb02fe 0x200c412804b08ea 0x194c3658295029e)) (q (w 0x1cf432584b50d4e 0x1ec448187dd0526 0x12d4353814f1046 0x17e438c44258ebe) (w 0x194c4138805084a 0x10963ee82930e7a 0x1cf4212802f0e31 0x181a212c7dd0526))))))))) (q (q (q (q (q (q (q (q (w 0xc2417584e5048a 0x20940a484b50cbe 0x1754158814f0f42 0x5dc03e82b68913) (w 0x53c40187a10efe 0x9d410882cf022a 0x139c46d860b04e2 0xb5c17185fb09ca)) (q (w 0x1e84412865f0612 0x1094244875f029e 0x122625a804b0fba 0x1c6413a802f01a9) (w 0x138c4dd864f0ebe 0x122441784b50cbe 0x10963ee814f084a 0x122646684750901))) (q (q (w 0x123641388050bf2 0x1d7c417848f1199 0x20a427a85ee8c0f 0x19143188a8f1056) (w 0x181c2ea82f305de 0x1b7c017848d1046 0x9ac301873d0e32 0x240c1498295051e)) (q (w 0x12c16b8309051a 0x1f740a787a1104a 0x1b64376865f084a 0x174c415426b89ca) (w 0x11d42b283448ba7 0x7ac2a3854d0bd6 0x15ec363814f0a82 0x6ec4e8464b8096)))) (q (q (q (w 0x1f1c2e9864a8ca7 0x119c0f945d38ca6 0x13e41558adb07e6 0x2a42d0867b0afe) (w 0x209c2e98b0d0c62 0x2cd22e9c04b0f8e 0x180c3358c63077a 0x110c22482e30c5e)) (q (w 0x20b448188b10612 0x53c40187a1104a 0x96612c86ce877b 0x192e1df844b02fd) (w 0xb8c301825918c6 0x174c39e82930612 0x200c3d08825077a 0x1a9c32f87dd029e))) (q (q (w 0x35425943bd84d6 0x199e17582450ba7 0xbc39e82930612 0x1e8441283bd0ebe) (w 0x12c15887dd029e 0xef638c85d50cbe 0x291c12c864b13a9 0x1c64017873d0526)) (q (w 0xef441786070a9e 0x53c40187a1104a 0x1bb4353865f0fba 0x2bfc026812e84b3) (w 0x9cc2f8801b0146 0x18643bf80d502ea 0xc244dd82e50c5e 0x1e84412873d0526))))) (q (q (q (q (w 0xac43ee814f1006 0x139c30584250096 0x1222097c4e30c9e 0x1bb432f812f005e) (w 0x1c6441782591046 0x1cf4017848c825f 0x17e2017c7dd0526 0xe721dec827100a)) (q (w 0x1f743bf80d512ce 0x199c1de873d0096 0x1c640178309077a 0x964411812f0baa) (w 0x138c305864f04d6 0x53c3d0882509ce 0x197c02582b10fba 0x16242e5402f8dda))) (q (q (w 0xbe25a802e8097 0x4be17789cf0bcd 0x262a12cc68509cd 0x37408b426b86de) (w 0xfca1dec17702ea 0x10962058467016a 0xf44244c36f0845 0x1e2a303c7df091b)) (q (w 0x177a30cc781091a 0x1b9c276464b946e 0x5dc19d82be8ccf 0x23a4273860b0be2) (w 0x10dc33a42bf926a 0x964381433b8866 0xee41da86748d67 0xfac1f4823a8d9f)))) (q (q (q (w 0x1c3e2478b348e07 0xcf439ec94b09cd 0x192e16e864a8ebf 0x4fe234813f08d9) (w 0x3923d0c90109d1 0x60440847dd8aba 0x2c8402f820e9007 0xb52466c0eb04fe)) (q (w 0x237e0fb8b6500be 0x26b2480cb850611 0x292c0ea8aeb0cf6 0x2614289490383ee) (w 0xcf427a84e50d76 0xf601e854a9297 0x22ca4b3c2950ffd 0x1db2459c7f31486))) (q (q (w 0x1b2423649858302 0x264610d85ba9317 0x26c618683110a89 0x166a4e8c3c90845) (w 0xb7432585db080e 0x17ea4eac4b50dda 0x5cc15b82bd05b2 0x12cc11f89fe947f)) (q (w 0x183410c8a3f0be2 0xe2c55f421989c6 0x27164e2842e93ff 0x2fca3e6c0ad0f99) (w 0x6445c94a3f894e 0x2a3e6728a5c948f 0x24fa54fc19309dd 0x4c40b0493f81d6)))))) (q (q (q (q (q (w 0x2c840408728957f 0xa24107881f0052 0x2b6e49d80f90396 0x155455e8bad12dd) (w 0x9ec11885d10a72 0x17c00781b90052 0xdbc33f4aeb8102 0x1f5c5d8854f0f02)) (q (w 0x14a429c8be908ba 0x17442e68adb163e 0x9ec06582250aaa 0x18c007802900f6) (w 0x7dc04088bb00be 0x15740dc81b50462 0x14f419485b48cff 0x16d62ae827b0ba2))) (q (q (w 0x1574575467f8cfe 0x348a2dac67f0b6a 0x197422e894b030a 0xa4338807b0196) (w 0x9ec044855d0cde 0x2b92014c22f0462 0xdbc01e40898aba 0x7ac16489710f4e)) (q (w 0xae4044820f0352 0x8bc118867104fe 0x252c3c440298052 0x210a044c78b0efe) (w 0x115c3a342b989ea 0x20dc3c488291086 0x2b6e3ba878e8cff 0x1a442308bc5083d)))) (q (q (q (w 0x54c0444ae589ca 0x8c40c7855d14a6 0x3cc07580cb045e 0x2bae13d80291696) (w 0x2c7e422894b1045 0xb0c2f586bf19d9 0x14a42b4854d041e 0x1ec437c84751776)) (q (w 0x18243578b1f0776 0x157433f857b09ce 0x300c13f818f1696 0xa407980eb04f6) (w 0x152233fc23115d6 0x2d2c10781eb0746 0x28e449a86c508ba 0x2ac2575c5690762))) (q (q (w 0x153c5754b1f867a 0x252c42f4aeb9576 0x218c4178b4b0aba 0x300c13f80cb15d6) (w 0x1744294802901e6 0x252e13d867f0462 0x252c5a5855d0111 0x9ec118802901e6)) (q (w 0x2bae1798b429297 0x14d400388f30e1a 0x14de00488f50a6e 0x17aa47ac4ad15d5) (w 0x83a256c4ad144e 0xb42256c4ad0586 0x1c25881f10282 0x301429c84e912de))))) (q (q (q (q (w 0x174427c83331516 0x252c29b855f095a 0x9fc112822f0462 0xc40798c030012) (w 0xa413d867f1276 0xc609a8bf88053 0x1daa256cb471071 0x14de256811d168e)) (q (w 0x14dc3b4811d106d 0x14de49a85f10dae 0x15de2bb83d10959 0x128c2f1c5e31339) (w 0x18c2da846f0e72 0x4f4001800f0aaa 0x24ec01489d70052 0x11f459a467f84f6))) (q (q (w 0x252e20683f688fb 0x17444a5855d1761 0x9ec118867f0b9a 0xa400180f7001e) (w 0x155207bcb4b045e 0x3c001867f919a 0x2d2c01481f701ee 0x9fc2da820e919b)) (q (w 0x11722dac02903ee 0x1574044820f00f6 0x8c446682f5053e 0x3bc13d827f0196) (w 0x16d401481f701ee 0x14dc04448cd9696 0x157429c8b1902fa 0xbd4520873909da)))) (q (q (q (w 0x3c0658211058a 0x2d2c2da893b0052 0x3bc2e689310b12 0x23342e88231045e) (w 0x7dc33f827b01ee 0x3c00180f71696 0x7d410440898052 0x14de4a585cc81ef)) (q (w 0x21022dacba10f05 0xeec38e467f9116 0x4f409a864c8e73 0x23362f887829117) (w 0x1e244898c0b1269 0x21fc27249318f16 0x267650988b892df 0x201a4ebcc511959))) (q (q (w 0x2bf42fd4a1388f6 0x77c46a8af29483 0x2c961b4895a95d7 0x17c25a1c2a70ba1) (w 0x15a25a3c45d193e 0x58a5b4c35106aa 0x2a5432a4b85822a 0x147c0f04a958be2)) (q (w 0x147e044828883c3 0x1f32015c02b19e9 0x24325c9ca5f03fa 0x265c0fe8aeb17c6) (w 0x77e12e81df0462 0x69c0d583171359 0x2e4c0fc89ac921b 0x7e60058a5f0162))))))) (q (q (q (q (q (q (w 0xa1414581df0e65 0x14840ed41df8462 0xa2c0ef886b0d4a 0x76e118800503f2) (w 0x2d6a0fcc03b011d 0x2d842ad85218376 0x295435882d496b7 0x11b4237827d00d2)) (q (w 0x29525c9c13d0936 0x16ac5574b9f8d62 0x11d43d84aaf8652 0x2eae21c81d09743) (w 0x2c6228fc51f0505 0x147a58cc32907be 0x73e0e78baf854a 0x19ea5dbc3df1371))) (q (q (w 0x10c659383e90862 0x29725dcca03053d 0xbd45284bbb8d4e 0x2f062d0857e94a3) (w 0x2aba369c32d0da5 0x141c60f4aaf8662 0x29c60058a70978b 0x282a58cc3311631)) (q (w 0x314454b4a0b8626 0x2ec61898bb0952f 0x54254ec3291539 0x2d6c2ab41518652) (w 0x61e0c384568aaf 0x27f208cc3130231 0xc3c4af4457861e 0x257e6288abc861f)))) (q (q (q (w 0x3924fec325155d 0xcc454e4aaf8b72 0x5461928150953b 0x260244bc5b9112d) (w 0x18945f64981827a 0xa543bb4abd9086 0x2556070895496b7 0x2f26026801b0c29)) (q (w 0x1b846208a4f05c6 0x189c327830912e6 0x7340d24bd78cd2 0x2fde0c8808a97d3) (w 0x24b253fc36914fd 0x1dfc3c687891752 0x302e1e885f4980f 0x782609c7810f1a))) (q (q (w 0x83c2af41e186be 0x33b43878d00982f 0xae41114c1b8d3e 0x248a111c843108a) (w 0x15de59986d70aee 0x24aa491cb170b05 0x59260fc78f0a46 0xa6c3ff4c3599aa)) (q (w 0x4a42444c438e6e 0xfb411a8586989b 0x31660e58b4a98af 0x1d5a0a3c05f028d) (w 0xdbc41e4c5b823a 0x318606885f098bb 0x3196418894704d5 0x1852637c16f0755))))) (q (q (q (q (w 0x24746264c718486 0x2af655e884698f3 0x1f6263ecb5b0f19 0x2fb43c6496792ce) (w 0x25be4b78c7f8f12 0x28d2641c6f9108d 0x2bc2102c0a9040a 0x321641d8a35852a)) (q (w 0x2e2647c5b500d5 0xb9c4004c9381d2 0x5e2492c9250eb2 0x2d940874c99867a) (w 0x1f9c070878896cb 0x25b64b681b09937 0x7440bf83b718cd 0x1cb414d878c82ff))) (q (q (w 0x32761468bd903a3 0x10aa126c3570499 0x1da607ca11181e 0x1d4a64fc43917e2) (w 0x29cc2ad4ca185ea 0x63c3a984b10bd6 0x1e1c2fc4a739942 0x1f340854ca58efa)) (q (w 0x25ba3e6c2f5017a 0x5642c4828d0556 0x7345ac839916c6 0x19742ae80831716) (w 0xa7c17a87730f9a 0x3294020877d0f0e 0x1f360be81b514e6 0x13743018c6b1141)))) (q (q (q (w 0x165448489430916 0x1dec08289350b2e 0xaac3c687850ee2 0x44c26ec78f051a) (w 0xa7c05e87830082 0x20432e830502fa 0xc1426e477b8106 0x56405e8be889bb)) (q (w 0xf1419484dd0226 0x24c045839700da 0x1e1c3c1829f0ef6 0x5f402087cd0efa) (w 0x1d3c51b8bf482b3 0x120452b83c588ea 0x1f343c7877d0f0e 0xe24467415982b2))) (q (q (w 0x354220875e89bb 0x1e1c644477b8efe 0x1d4c0c7817d0efa 0x25be51b89428f9b) (w 0xb9c2408a3788ea 0x1e1c539c5f90f1e 0x1f3414f874f0efa 0x5660ac87cc96b3)) (q (w 0x424065830704e5 0x1974272803711b6 0x89411582550eee 0x426061817d0422) (w 0x7ac09c826b0f01 0x153c08482cd059e 0x56466487730f1e 0xe52084c7cd16b2)))))) (q (q (q (q (q (w 0x1cc1048c2317fe 0x1dcc0848b5503e2 0x2d640ac8cc902fa 0x82605e8abe8213) (w 0x29440f58b990079 0x1e2412d89cf1226 0x1a942ae83990b52 0x1a3a12accc90376)) (q (w 0x19741cac083006e 0x1dcc12a8b551846 0x5645ac8cc90212 0x1cb2084c17d0f9a) (w 0x2c041e241598ef6 0x1e1c3be88f30f1e 0xf1615385cc84ab 0x16a63c381810ecd))) (q (q (w 0x278a347c9c30991 0x42a3bdc33d09ea 0x23ca12fc11104be 0x1f3625887670eba) (w 0x1f32489cbc510a1 0x33f24e1c2550302 0x16840f24abf9852 0x2d661e88c4c83cb)) (q (w 0x278a54ac28d1529 0x2d8e41b883b067a 0x17c25e2c1810eb9 0x1fc4e34be99336) (w 0x1f7a614c07d17ff 0x7941cd4c6b9972 0x28362a68a0c994b 0x1e043c58ba91561)))) (q (q (q (w 0x20e46158b629563 0x16cc52a4b639042 0x1cfa655c3270652 0x145e410883b0a2e) (w 0xab63c68ba90559 0x2b2441b89830e7d 0x208440484ad0e1a 0x149c03d8c16895b)) (q (w 0xd741b1817704f2 0x13b4274817d180a 0x13ec2568b390e1a 0x12b6273860b0422) (w 0x1b5c25686190efd 0x252c2158935123a 0x15b42c488f5037a 0x2241688115162a))) (q (q (w 0xbcc2f58201059a 0x2a2c4b6870c895b 0x16ac25688fb027a 0x2c542b688f5037a) (w 0xbcc2f5820105a2 0x1ac447a89b8895b 0xbcc2f58201059a 0x15b425685b3064a)) (q (w 0x20c5d644fb8376 0x16ae30781d3041e 0x145c1eb863f04d5 0x18e42fc807f1666) (w 0x24c42b48bad02ee 0x18244d8860f0aba 0x15ec362860b10fe 0x12449a84e709ca))))) (q (q (q (q (w 0xac40de85ab0362 0x2c542a6858911ea 0xb4408a82cd0422 0xbcc2f58cab0402) (w 0x13a41d885b3064a 0x15b425684ed02fa 0x183a192c4fb0376 0x2844213834d0aba)) (q (w 0x12b43588cab064a 0xb342b688f50376 0xc9617985eb0402 0x504179805901ed) (w 0x157c61181f105a2 0xc9424d84b105e6 0xb4458a814080b3 0x20843bd883681ef))) (q (q (w 0x13245b144ad9076 0x24d4272891d0d76 0x2f8413f842b0b9a 0xb3423a855f041e) (w 0x3dc168805f022a 0x8042548b1507ee 0x12c424d80590bc2 0x2cca02cc2f3064a)) (q (w 0xbcc1e88a7d1546 0x1f1c192858908ea 0x1f1a02fc0590aba 0x232c168811514fa) (w 0x157423a82f300be 0x15743e9832500b2 0x157424d87c900b2 0x23ca02fc32500b2)))) (q (q (q (w 0x157402f87c515ba 0xc9424d81bd00b2 0x12c424d814080b3 0x1ccc0ed82010bd6) (w 0xbcc02c88ad00ca 0x1e34220872c80b3 0x221421b8c6280bf 0x91c45f40f7868a)) (q (w 0x26e30e814d0136 0x19d20a6c29b0e55 0xe142a2424786a6 0x9741cd432586fe) (w 0x2a431881e518a2 0x9761f0842a83cb 0x8140548b4905f5 0x13d43fd437f955a))) (q (q (w 0xe6e21c869e870b 0x1b9a254c685075d 0x8140f244fb9436 0x1c9c517872883cb) (w 0xd3c38f87150e16 0x1c5c58084b108ea 0x81608088bb0e42 0x145e1e881290845)) (q (w 0x2c722afc54f10bd 0xb9c3b445ab8572 0x2f6c41245b390be 0x141427f8833109e) (w 0x1c9c60587288bc3 0x304c3c7460f8e36 0x1c2e4a78c7e8c3b 0x1e022bbc5771269)))))))) (q (q (q (q (q (q (w 0x1e3238ac78909c2 0x21e238bc74b030a 0x2d3a390caf110de 0x2c40ef47c5800a) (w 0x8c44d68c97016a 0x1f1e0c0867283bf 0x75a333ca1b0ccd 0x247446c836f18de)) (q (w 0x11d43a789350af6 0x5f424084f10762 0xa7c52181010ea6 0x2cd42b2864a8f93) (w 0x11842de84c4904b 0x10e43dc44c59512 0x25fc46a810c90df 0x25fa465c0b50156))) (q (q (w 0x2e646580b9017e 0x2fe14c85bf0b89 0x153c2ed824b0c05 0x1d942e0853118ce) (w 0x1b8c2c5875b0ea2 0x2fa125c4b50dda 0x1b2c376824b0892 0x1d6c3a88765096a)) (q (w 0x1db2125c4870b16 0x1f3c08245bf88c6 0x92c2df844918ce 0x162c3ad87510eca) (w 0x1e42125c7630eda 0x92c2dfc76d0b16 0x11d424087068497 0xd0a2e0c24b0b7e)))) (q (q (q (w 0x180c33e86750702 0x1d6c3a8876515f6 0x111c27386850cbe 0x12d43718bed089e) (w 0xec4276817d0b16 0x11d4395844109d2 0x17040a684630b7e 0x293a0a6c24b0eda)) (q (w 0x1afc3c7424b852a 0x29ac36485828883 0xca41f08a0a888f 0x118e47c8a0a889f) (w 0x16fe35389190751 0x2f042c083ed14d5 0x2bc439445c18b42 0x17062e080a88cfb))) (q (q (w 0x4fa364c9230b9d 0x33bc421413f87d2 0x67c0d18bd28eb7 0x235636f89d49197) (w 0x151c35586030ade 0x15ec363854f05be 0xb7408284e30c1a 0x15be30188d485bf)) (q (w 0x2bc432a816d04e5 0x193c334828f0426 0x124a46ac2dd09c6 0x25ac1df82e10252) (w 0x15bc35186750436 0xb74271860d0c06 0x23d646a864b0706 0x150e34285430751))))) (q (q (q (q (w 0x17fc1d680190839 0x256c22a80a507b2 0xd541ad85430af2 0x214c40d87b70cea) (w 0x1b1c27386930d0a 0x101c49a86d70af6 0x153c32582dd020a 0x7b634687ff03da)) (q (w 0xc6c33c84f50a65 0x15ec363856703da 0x153c2b786030c96 0x214c3db862f0ffe) (w 0x1afc47a878c83db 0x15bc10d896b03da 0x214c40d87b705be 0x41420384e30c1a))) (q (q (w 0x1ffc2a7864b05ba 0x7b446a878c83db 0xbd445641ed8ffe 0x8cc308867685bf) (w 0x65464442338cf6 0x8ce11988608637 0x8cc1aac0830e4d 0x2fdc0be80988467)) (q (w 0x269404585eb0902 0x9741998727006e 0x8040ff897b11ee 0x84410781fb03fa) (w 0x3cc55c82891326 0x215440e800303a6 0x7fe626883a8133 0x90c45f8b27014e)))) (q (q (q (w 0x197c15e83090422 0x188430f88e9123a 0x19ec134886110a6 0xfa40ff40a78f1a) (w 0x195c2158a4d0792 0x29c0ad80cb0f1a 0xafa053c78d0ad6 0x218432a8217043e)) (q (w 0x214c40d87b7014e 0xc6c39340a78f1a 0xb6c3b687dd108e 0x29220ffc855103a) (w 0x20ec1f489a11406 0x45408d81290eda 0x7fc11980988403 0x19ec10080a70ad6))) (q (q (w 0x68c2a340998f1a 0x321c27740a7833e 0x322439241ff8962 0x26da100c81910a2) (w 0x19d2119c47f0796 0x118434f8477076e 0x139c35789c9088a 0x17c405084228797)) (q (w 0x10762738a4d0246 0xda423a891b0755 0x11a222ac47308da 0x187c1b486a712fa) (w 0x115408a81770d0e 0x2a2430d824c88ab 0x123c27388a30e1e 0x13be21c86f8891f)))))) (q (q (q (q (q (w 0x17aa2a1c55d0fa5 0xad41394567956e 0x138c32780d10be2 0xb5404480e48c23) (w 0x54a451c55d1586 0x2c0fb88a3140e 0x1e2c06587d30006 0x3ac0148ba482a7)) (q (w 0x2c840578ac101e6 0x45452e82d505a2 0x206425a85f10d4e 0x2db2451c4d90196) (w 0x1e8c27b83b70672 0x11642f986b5007a 0x48c23c8aff08ee 0x213c40b87b31072))) (q (q (w 0x23a46ac4e70d0a 0x11bc1bd83910716 0x13408a802511aa 0x1c9422e807f0be2) (w 0xe4623a80cb140e 0xe443388a7111a9 0x1a9c02687b100fe 0x83425a85f108ba)) (q (w 0x281c3e988a303d6 0x54e0a9878b0196 0xe4608a85f10f15 0x1c92451c0cb140e) (w 0x2bdc16a827f1a12 0x228e45187d303ee 0xb5246ac2931511 0x19c405688191642)))) (q (q (q (w 0x342c4a148f59146 0x1dac17a88630a9e 0x12d437682d7023a 0x218a47cc57b0d8e) (w 0x11b423a849b1286 0x1e2c0ad88f91072 0x139c25a860b0dda 0x7ac05880cb140e)) (q (w 0x2b45de82d711ea 0x211440c88a30ce2 0x56a058c7d302a6 0x19c640b81751792) (w 0x2c6c12d80290b61 0xb3c16881f116be 0x1fa40e7886084b7 0x2a246238b510536))) (q (q (w 0x96c16b82ef05e6 0x214439285f90e92 0x1400187d31032 0x17c408a84b50cbe) (w 0x2114058878b0196 0x1d220a9ca0702a6 0xa5414d87e901d6 0xf7c294898e84b7)) (q (w 0xe8c5298b7513c2 0x1b2c13585491072 0x228e431854f096a 0x7ac561802905a9) (w 0x117400280031146 0x17c408a89350d8a 0x281c058878b0196 0x100c367402982a6))))) (q (q (q (q (w 0x225c35f84b90c06 0x218431c8afb04b6 0x218c2ae854f0052 0x2c425a865f02a6) (w 0x1f4c42788170f66 0x5d43c54029940e 0xeec38740b18196 0x96e153828482a7)) (q (w 0x206442889b503fd 0x7c402c85209147 0x16c40e58bae91eb 0xe6416689cf17ca) (w 0x1f4c40c8a7a91f3 0x98450085b09233 0x214447c81f71232 0x9ca130c3990fa6))) (q (q (w 0x1fa432180d10ce2 0xa43c588f504c2 0x1dac49482db05c6 0x1c942fc88a30e92) (w 0x139427388db0c16 0x2064428884f0f66 0x2cf2130c2d70fa6 0xeb21e9c3d301b2)) (q (w 0x190e37c83bb0836 0x180223ec18d08f9 0x2cc403e807f083a 0x91c2bd88d906de) (w 0x1ecc2bd88d916da 0x11e4200884f102e 0x281c34f8b350f16 0x19c64fc8444848f)))) (q (q (w 0x11441ad855913b1 0x1e2c03f815b0ce2 0xda41b9846f022a 0xcd443483ad0c46) (w 0x1aec42788170f66 0x236425a86cb09ca 0x11d4273860b0af6 0x281c34f8b350802)) (q (w 0x216c2dc82471072 0x19e428889e88ab3 0x1e2a288c5510c46 0xd4c3d188a3968e) (w 0x281c42788170f66 0xa43fe80cb0802 0x11f3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634694),(17,133605495619799),(20,133053457555570),(21,1094477526070321287),(22,14429577351),(23,14362787926),(24,68915671624569631903293579),(30,6577274922),(35,554647918240342955445009350790),(37,1693488158186725437),(44,1139534413333717165),(45,770203506942501000),(47,1116976276444995614),(48,9335043359741414146080),(50,1094478076094898315),(53,6510313504),(56,7859263322892843270280),(59,14362820694),(66,1121514516997619865),(67,117659959230615),(68,1121499123834839191),(76,5030639290085874512000339075883040),(77,71946777714169203276126589839881773082),(83,24294293539),(84,1139547611231649980),(88,10552627564292465754126),(92,5111630263498016312658319461499027),(95,4237642504136567911243672469065987765041569826),(96,64383048328715367900954771),(99,954879131560116373),(103,1012654900665982928595003260938),(106,117659959230487),(114,1117019163707097185),(115,73148498570861897797746822),(123,67797767440828522424378892325744795677),(124,1026919683100868776),(125,183624952004622),(128,10470162465),(130,8389558332),(132,842269347316768798),(139,123615100178952994481725446),(140,1035949424961577160),(149,599232802892935526924194168989),(151,1139540460647653546),(159,73450361095387682943762578),(161,532372856547274895651708911754),(162,107214867234971),(163,981886983751221391),(166,1116978477884399644),(167,14362001441),(168,126458670014677),(169,68725986557981),(171,139099764596797),(172,7896026202250874249246),(173,1288047087694594070),(175,121508719665298),(186,1288047087694561294),(187,1288047087694594062),(188,1540279456911474758),(189,1288046537603203086),(191,1010265462141132823407404531744),(195,436899197472727065),(199,15033630753),(210,873790146729820294),(211,873792345753075846),(212,873796743799586950),(213,124804368777350),(214,931039112868096016611281748041),(215,873791246241448070),(216,873793445264703622),(217,873797843311214726),(224,107214464712872),(227,161631833481222),(228,161635054706694),(231,1121499123834757255),(232,136349642858526),(235,1558296054712582170),(236,940939013525403965817992208413),(237,133603213631635),(238,5111635216467800335646038409986182),(239,8966135553199758074039),(240,15637995687),(242,139104933011676),(246,1116994970558857271),(247,163831125205002),(249,73450656103665879947215002),(252,7674750837912398561415),(253,102266125508746),(255,76472970819339486380662929),(256,1089994815620489330),(258,136354274082849),(259,359),(260,56826413324833400894414988),(268,16616688732438838041762871605100363782),(270,7017998479299053705291418459914246),(272,136354475212833),(273,8929260082742000615462),(275,968375087236817043),(281,68725584355413),(283,837769598330101906),(284,1666466566462398514),(285,1089971177462849682),(286,1089973376486105234),(287,117570471193471488694116358),(291,1089933788496748624),(292,921139219441970303187357958226),(293,11437526309087281037343),(294,3166841946426044148030950735741811172514701338),(297,126034796609696959604080660),(298,123709890822174),(300,335),(301,1121496924475826326),(302,133605092925590),(303,815239503753166984),(304,76473487328129563138392096),(305,7626493056676983223133020365422626),(309,7248502826),(318,990912328303599755),(320,282280555275775397087943393303),(323,828762947891413043),(334,9150125523854927757336),(335,15033663521),(340,9187505471138766872729),(342,13208985775934041415710),(343,1558296054712647754),(347,117570471175457090184601610),(348,1035951067315855456),(351,16616688734915927710245041187701604370),(352,50583642456090),(367,9335146978823103660189),(368,11585118260681968443421),(372,63779392733266),(373,37480390031619712922959900),(391,2332724718724998253256490438705158),(393,1761475),(396,133603750527158),(397,1026944423119003793),(398,517970588104065111),(399,14499591248083033849922),(402,199018181959757),(411,563013181447528479),(413,123314123386405015691821122),(417,100957333674372041076719688),(418,1585320401323032608),(420,62870083174197565844455560),(421,126458200129735),(422,126457260597382),(426,1116988924452987000),(428,13208332681419164295238),(434,1094502817254269082),(435,64987511270063273579569298),(440,247615514018863101733507317766),(442,1558295504352436235),(444,460568707343608968540253733000),(445,13691871370),(447,76473745663672971687288988),(450,1035930176594927674),(451,309514329630138465305336471574),(454,15385719584432805347354),(456,1089956329625485334),(458,52896887902251792209158279),(460,139104597016748),(461,544988887064903712),(462,10551785325185745502233),(468,183623811153990),(469,183623811153934),(470,183623811121166),(471,183623408467982),(478,8296213649545309759541139105619982),(482,136905573720217),(485,123314123386406113793802265),(489,856757880895007686583421976595),(492,12470404365078758055954),(493,12470512451469814947858),(494,12470512453668838203410),(504,8929260079450714431688),(505,981902380739747986),(506,1089988771796639890),(507,1089990970819895442),(514,123157516566561),(516,4206308054402073018419),(519,128108541304966),(522,1441218405239021600),(526,409868250168680467),(527,1540279456911474710),(528,1540278906820018198),(529,1558295504352788506),(530,121510397894811),(534,118210788769875),(536,8966104026350682955926),(544,138545445077022),(546,123314123386405014953541657),(547,614091709883496945490031198354),(551,133606099574997),(552,2434136767347830231678982132613144),(554,66196436693305051794628622),(555,2028471242300489109506482273075206),(558,17594266599438),(559,1089987120515678387),(560,53332488683552),(561,126458267320529),(562,990912328974688403),(568,986403777450582091),(574,53332421509149),(576,123709823328401),(580,190221619183642),(582,1558308699096408090),(583,2535548817783202245155544870658074),(593,9335079443522806939842),(594,8412710713539151020189),(596,235850210787342),(597,1116992773347049504),(598,108208011476517646498685018),(599,10551803340134145040406),(601,30790016974870),(602,413),(603,66528238829624),(604,563016481660305512),(605,968389380820852888),(606,133605361377430),(607,73449401725068867697614982),(609,100954456531808267377655878),(610,37783396411922746918273056),(611,3579060207452397428761),(612,190221686366234),(613,29319845686869884500394006),(614,103371644061172647422779414),(615,968389382095683719),(616,1585333595798052896),(617,1504258906229702670),(618,8296213655892576140887563882840074),(619,227),(622,2211030263823540322784191168659484),(623,203417369329699),(624,13651108585133172252722),(625,432),(626,420),(627,428),(631,66526963752992),(635,194621209362531),(636,139104932905173),(637,68917073748282959448973457),(647,1094498968963309715),(648,111234532351514156689236045),(651,104576326557677776622018591),(652,409845160357371918),(654,128108608544978),(655,1121499123901980838),(656,9335142475223409205418),(657,9298140900131283918875),(658,73450766964291902170104012),(665,4427691511731091570722),(667,9187568539678109270162),(669,136355080093896),(670,128108541313192),(672,8929070911221921120426),(673,16242237554),(682,58639839069354977142194310),(683,1090001415643291830),(684,616567288062604614875747106896),(685,15906472108),(687,138553901031526),(691,1139531665628430507),(694,139104597278893),(695,309521281802277600145097261090),(699,73148498570807469622878258),(701,424),(717,13724918087124272185396),(718,657601420891791393),(719,13724936103172250435636),(722,1012735900393173226457181380626),(724,15369207841),(725,109417084870088157240754250),(726,139104932823221),(728,9335169527058145902764),(729,1135033560404377661),(730,1135030266030170142),(731,1135043461982617780),(733,32438948806682),(735,194069171617862),(736,626472924476808984064419119286),(738,34714767393885933318021884050347961804440849514530),(741,1693419988130259005),(745,7896026202246511779890),(748,846853145309220565352855535686),(752,1666464917665529957),(753,9335174019113773670569),(759,921139219441970303187357696050),(760,17594266632214),(761,14351864145614343323654),(762,13651153631026661179442),(763,14499438098204019736582),(764,9335079445720152088721),(765,213311967100962),(766,34458075482583139919085586),(767,14942159955973048975366),(768,15089733908562725388294),(769,224856839192610),(770,563003285909766176),(771,104580126996799920915529754),(772,3481969),(773,3514655),(774,3547451),(775,916151800548384049514618216498),(776,18438295717155610491609113),(777,118477903405421912725274630),(778,282270278373146871828672757766),(780,12766236889969439522842),(781,3514653),(782,916151800548384033569820262430),(783,3383583),(785,183624683593798),(786,1117015865104793657),(787,3547423),(788,216060746170402),(789,3187015),(790,1116992773615460380),(791,222108060123170),(792,139104933011640),(793,3186987),(796,1117025763930816617),(797,14647165200672710262850),(799,2435231450148756340742),(800,1135044011537080521),(801,12322861938232738897934),(802,963869287847886934),(803,116010826260627),(804,14429634631),(805,68726725247035),(806,1135030266030686301),(807,3547447),(808,1121514518809747640),(809,139104932561077),(810,32989308665882),(811,129361814882669232803545114),(812,14020088512500852293692),(813,37480390031619712855851036),(814,80273610948638),(816,76171514204267911373545639),(819,68917073739262014017183889),(820,3547457),(821,14942313105852063088706),(822,2028448957264014187361744988487686),(823,1035908187906162790),(824,136129065463146919049809389030130734678022),(825,702641815480746012),(826,15052993570294320398402),(827,1116972981198831736),(828,199018182058061),(829,1884387),(830,11807051193449007480864),(831,15369764897),(833,9335169515515353694236),(834,3514703),(835,2951812335760220307470),(836,3187027),(839,6174760986),(840,3449175),(841,3514711),(842,139102986346675),(843,777460802746696892727100358698),(844,563000537063768124),(845,37481017459632091525709858),(846,29319845736435871566487583),(847,53332220182560),(848,2515266406971510306941989988876316),(850,1859759),(852,228704928890912),(853,68723436568618),(854,8929061902373466005673),(855,3514721),(856,136355885244595),(857,56630956449872),(860,3383655),(861,3449191),(862,3481959),(863,8389460048),(864,63228831383590),(865,199019993841706),(866,3416427),(867,3481963),(868,75264635376620903280885911),(870,1666395090958565426),(871,1837523629186359362),(872,101167352135815),(873,139104530211029),(874,120960977617035),(875,3416435),(876,3449203),(878,7416487435122425118868),(880,10551929453568162258970),(882,66528238952536),(883,8412728729038447247554),(884,563016481593065532),(885,122408203798455938494070850),(887,9298276025712023183453),(888,3357699279667662995487),(889,14020660505386112466973),(891,73448811145479500027363354),(892,6510280736),(893,123157785034785),(894,10551803352778528759833),(895,116560246309013),(896,130306826453197),(897,8080642294215360282803),(901,113648325319807451179450398),(902,76473745596115677668245698),(903,563003285104230429),(906,111834124798475051578310686),(907,136349643374625),(912,37782289436121743336136726),(920,684627416971264024),(921,1094478076094898330),(924,15033565265),(926,48384350666774),(937,10470228001),(938,136905573933257),(941,8486511163792654278743),(943,56630755123222),(953,846779546028187787),(954,202318528970849),(957,1612355194770481239),(968,8389558364),(969,6752183951195412414550),(971,819735405792378934),(973,837749804301860922),(975,8389410858),(976,69521647356566916719771842),(977,14315123807345938333762),(979,981864992377716826),(981,1008886590141939808),(984,193520556802080),(986,63228831416362),(988,66527366414392),(990,1135006073687965820),(992,9003105606939157643476),(994,8929061901823173116039),(995,5756041752418271371295),(996,119857236680732),(997,7932820613957418115208),(998,1139534415615557660),(999,1842040973782655010),(1000,136904767873081),(1002,101711335620639),(1003,8412701696994047139994),(1006,1116993324646973537),(1016,9150593984536695742522),(1025,1441184320109928477),(1027,29319845736439718850330655),(1032,1441184320109936669),(1042,563003285909757984),(1075,133605361377478),(1076,183624952004678),(1077,133605830647955),(1078,196819561537571),(1079,544992186270933048),(1080,436899196801646618),(1081,1117019166458323040),(1082,9150621011629736509529),(1083,5756041752418271895585),(1084,10551947470165694996502),(1085,86447346669393527331102742),(1086,968376736504135827),(1087,3449209),(1088,9150404814659709632569),(1089,8264979067335235330075),(1090,1585320401054597151),(1091,1693419988130259032),(1092,8486484160886587252763),(1093,9298167922280885215325),(1094,32989308600346),(1095,123709823754443),(1096,8929215044004330766411),(1097,517946946456313882),(1098,2515318406800500533305395351404576),(1099,9298249010711395762232),(1100,7158178969948368552070),(1101,563016480787800152),(1102,86446239720617418101612566),(1103,708171223601909577270332014624),(1104,66527433523256),(1105,963190494782267457755647574038),(1106,950361788171845811),(1107,100617260548153),(1108,1094495670428688586),(1109,1022419930287661190),(1110,1094478076094898346),(1111,126450683093025),(1112,544988887131815968),(1113,11806898094157930905656),(1114,101167352135703),(1115,409860003831472150),(1116,10551947470165694996494),(1117,15033565217),(1118,8965991420966902775942),(1119,4206308038458818846738),(1120,1396182408629731366),(1121,76171477315281164759933111),(1122,68725583896605),(1123,118211527385238),(1124,102258473967645),(1125,24294154275),(1126,1008859095236821014),(1127,2028478672963555933725056765018140),(1128,1139513522008596634),(1129,963850593868234838),(1130,32989040082969),(1131,6752269527285920596103),(1132,3481935),(1133,3449143),(1134,50032745693198),(1135,6899915547366716153995),(1136,707150362641645626),(1137,3383643),(1138,1134992876326101023),(1139,139103322202272),(1140,3416379),(1141,8264992611671437213754),(1142,563013731270483994),(1143,1134987379708313724),(1144,30226244885683271100694562),(1145,9335079445721964413122),(1146,9335142496114465693869),(1147,118210990121095),(1148,73145583516856816138551367),(1149,14765744323),(1150,162184676409378),(1151,16980418780),(1152,2213861508018545573910),(1153,73449143452635238231269527),(1154,9150593984536427307062),(1155,297140974714950986839901093940),(1156,3416445),(1157,16980418748),(1158,73449143448125039587704966),(1159,16309330098),(1160,120410953146515),(1161,1139536614907363442),(1162,14430003350),(1163,1139547611231699122),(1166,3416411),(1167,139104933011688),(1168,64078972100324597892792456),(1170,138550948626493),(1171,1035930179346415677),(1172,1089973374874959933),(1173,12766281925968196763674),(1174,1612355193964904486),(1175,86447346507247450219020379),(1176,1089997561445892126),(1177,8265123215508995563547),(1178,416),(1179,118211795427475),(1180,1035930179346415643),(1181,16711983288),(1182,842274297670213779),(1183,824242854582894678),(1184,1116992767172804638),(1185,208915598639164),(1186,1657391190574424144),(1187,138553498378336),(1188,16711614581),(1189,1103514964244193426),(1190,445884951620042758),(1191,1135043453391888414),(1192,76473708738656327737770163),(1193,563000537063587866),(1194,12618036865013211652127),(1195,120409610993820),(1196,208915598835804),(1197,199019994038346),(1198,626471110534501579180253347979),(1199,9298280542513173004488),(1200,76171477315281164759916679),(1201,136352528539703),(1202,986406529451647123),(1203,1116994974383554617),(1204,85771570913311),(1207,8389361724),(1208,14698438810),(1209,10551929453568162258958),(1210,1094495120404332698),(1211,1031424380426772503),(1212,119857236893723),(1215,9298001285247925452954),(1216,986391134678147211),(1218,1116978477548183583),(1219,12765561280206010277919),(1220,136905574105288),(1221,9150688562879261024410),(1222,14831804498),(1223,1135044011537268948),(1224,517946396431958042),(1225,1094477526070509718),(1226,15101173920),(1227,1094477526070542490),(1228,450391852064268298),(1229,819734302857355287),(1230,409860003831472142),(1231,133605831188693),(1232,1094498968963555482),(1233,1139544861244612796),(1235,120410617782426),(1236,851278746333962378),(1237,10551929440923711389721),(1238,1094498968359362743),(1239,1292583126337929242),(1240,24294293571),(1241,66496823744058005491163275),(1243,6174761042),(1245,1441220603993653277),(1246,15101239453),(1247,563003285842886688),(1248,916185041101049062167285293083),(1249,1139534415615557665),(1250,1504320483108716558),(1251,2028466291749516060052333485178886),(1252,1585320401255899168),(1253,14020088509750865256508),(1254,8707705472140105195665),(1256,1558361475654434842),(1257,1099011914909311159),(1259,9187491975184768041105),(1260,1657384043413250121),(1261,64987585052536518210691208),(1262,4206308040108220506130),(1263,208922041884797),(1264,202318528970832),(1265,1612355193965133894),(1266,1396217593001820182),(1267,62476251402708054862894843431422951458),(1268,202317388120161),(1269,61057026490673648194666635),(1270,122408351372412926619615298),(1271,1135040157474242621),(1272,1049465171444301974),(1273,10551803340134145040398),(1274,4206308038458818846743),(1275,36272091640017462015459362),(1277,68916852234211894783967389),(1278,1139547609620979900),(1279,7564079388915934544008),(1281,1139531116342124698),(1282,76473524199153047258488986),(1283,16241279009),(1284,1288114707659669518),(1285,126458267320520),(1286,202326046023784),(1287,1825580289944514910987658006249487),(1288,14430126215),(1289,37782510941182860168790047),(1290,76473524235186243129000075),(1291,7674606722724322705543),(1292,14429634643),(1293,123708548259985),(1294,199019994038363),(1295,133605092679827),(1296,12765709898993713274909),(1297,86441553801710807428620317),(1298,1121529913046376658),(1299,15906644173),(1300,17044175241230),(1301,202318528970829),(1302,309521583517151596751792594978),(1304,1121529913046130869),(1305,123709354041488),(1306,11806479223651947700256),(1307,14832083004),(1308,15101198369),(1309,136902688047273),(1310,1094495119531794579),(1311,1139531115805499549),(1312,960756330244797695202607513632),(1314,123313975794438577060413468),(1315,7416298266895443984529),(1316,9298276039463033012434),(1317,1094477526137757862),(1318,3514715),(1319,11437373169657520209951),(1320,1139531114798792861),(1321,8929210537651897254026),(1322,139104597278924),(1323,8412728714190879137937),(1324,1135043461982617789),(1325,6752269527285920612497),(1327,842273747041968275),(1328,133605831123122),(1329,1504258906900848714),(1330,86441553801713007995387935),(1331,8929215044004330766540),(1332,2028456387322249135360833805762570),(1334,1558314196654088221),(1335,1558331239151919163),(1336,120409073836179),(1337,68917073626649482336911389),(1338,2028466291749516082572530645458959),(1339,12507189738243388162054),(1340,1711436585998639196),(1341,58639802162356030840946826),(1342,517964540790104090),(1343,183632469254214),(1344,1094477525197996179),(1345,1630356946144419851),(1346,12765664862997775466522),(1347,1094495670428213395),(1348,4026990624),(1349,76473487328187297767784652),(1350,114852565067372739238002739),(1351,106394622548901027396403232),(1352,1139544311555875029),(1353,9335169527061367455956),(1354,55310570122401846132989978),(1355,1135044011537268957),(1356,247615514129584100224161562642),(1357,1666466560019808338),(1358,136905506996437),(1359,1013430876397346969),(1360,103366643630131),(1361,103366642786331),(1362,1089990971021230278),(1363,139103321694353),(1364,1597526),(1365,118210789040281),(1366,1139544311555612853),(1367,1035928528602734689),(1368,103372086837130236761718806),(1369,96722330548270654896406560),(1370,76473708779200817468481708),(1371,15906463915),(1372,968374537145409671),(1373,369),(1374,113648177664786774172270688),(1375,981886983817388059),(1376,1089975025887764626),(1377,8929066404872709161106),(1378,12618117929806504124441),(1379,517946396499173398),(1380,1288077324264357913),(1381,343),(1382,8929215044004330766538),(1383,139103322202320),(1384,139104932528309),(1385,114861825377949682839814200),(1386,47834259308566),(1387,14429085719),(1388,1089990971021205705),(1389,1657463208317558814),(1391,1932092074401251350),(1392,123159932780577),(1393,8929061901822569136274),(1394,66194370657973198062354454),(1395,12618090908207934595091),(1396,136351656902713),(1397,68915671633577930871070874),(1398,57128644878783260614418486),(1399,14020646961052125724729),(1400,1441220604195176480),(1401,1026919682631098536),(1402,990912328638898323),(1403,8929066404873044705419),(1404,123615100291544634567647238),(1405,1441220608355901472),(1406,14020966716625668972576),(1408,8412728729037172129949),(1409,8412728721890346549405),(1410,1441184319908610073),(1411,102816485294234),(1412,1094478076094660755),(1413,1139531114798727325),(1414,231),(1415,139104932503705),(1416,601707171482019217629267410998),(1417,1121529913046163637),(1418,103366643761299),(1419,102266997989527),(1420,9335038907827223019674),(1421,1103514961828012178),(1423,12618090917005437362198),(1424,873796744135131270),(1425,8966135548799832473746),(1426,199025228750946),(1427,1094498968963571890),(1428,1094498968963571893),(1429,73450582456316567458594962),(1430,96218408665131),(1431,9298276039463032750258),(1432,183624549400590),(1433,63779392602162),(1434,53332488618016),(1435,15369437304),(1437,11437499272096421175334),(1439,623996742166607659126263726214),(1440,215507903242246),(1441,136904768413849),(1442,24294015011),(1444,9335174031210079281335),(1445,174),(1446,1008892086827352125),(1448,1089970077414260850),(1449,133055739748507),(1450,98967590600734),(1451,824256600088977543),(1452,12765664862997775343647),(1453,100063678767134),(1454,995415378779332754),(1455,139104597016747),(1456,15906472107),(1458,433330399332905348084739981448),(1459,1099011912761753775),(1460,202317387866183),(1461,9150566928848098377817),(1462,183624549400646),(1463,133605092409491),(1464,6826115058623392628870),(1465,12415631392),(1466,120410617364618),(1467,28723388447),(1468,9298172442926768193692),(1469,76473745663672971553325268),(1470,1035927977571672118),(1471,51989713904173907562283144),(1472,1139513522210095274),(1473,15100805213),(1474,8117288054694178029595),(1475,788210208870621214),(1476,788223404419457159),(1477,788223404620783751),(1478,8412728724089973784721),(1479,9187239741167089385617),(1480,990912328102027403),(1481,9335169517714377498763),(1482,6107561998),(1483,1139547610761617589),(1484,14630346782),(1485,73147945024407458219982998),(1486,990912328639144093),(1487,9335169514965061697715),(1488,193528878342176),(1489,1117015863091470423),(1490,1117015867252736089),(1491,684613670324084766),(1492,126449676247070),(1493,12987052816778924843040),(1494,14295900304),(1496,128108541436114),(1497,68916815309192502525001883),(1498,941344690761965702),(1499,8117553798962392694978),(1500,9335061428024181473313),(1501,226505905602592),(1503,123709756276893),(1504,1139547611231699154),(1505,120960977617100),(1506,107212852961311),(1507,1612351895497400358),(1509,1135033558256771143),(1510,1035946125218201734),(1511,1135043460975263849),(1512,1116991675178483832),(1513,199018182041642),(1514,981870491076845706),(1515,71946777681974904163101240706308759581),(1516,968375087236792473),(1518,1139540463198101692),(1519,76171477310752275358351477),(1521,124806650757288),(1522,8412557571359201657000),(1523,1026919682631073959),(1524,6715263409007521685530),(1525,9150404784419448447030),(1526,1693419988130259000),(1527,1099011914909573335),(1528,133605361377415),(1529,990912328102273181),(1530,208915598639133),(1532,68915671624569631903293594),(1533,1094477526137757831),(1534,68915671629080378624761991),(1535,16617195862012035563948715911994793994),(1536,85222285762590),(1537,101167351849095),(1538,136903225057464),(1539,13208985775941825642526),(1540,968374535332282392),(1542,3689592037711708176390),(1543,968389379008577566),(1544,120410617364555),(1546,1040432681274720431),(1548,11437499272096421175318),(1549,76170222544830296958304288),(1550,1139513522210095258),(1551,12766281925972357775452),(1552,810742502202212376),(1553,846779546028318867),(1554,136351656837177),(1555,828762948898177171),(1556,2028466291749516060052333485350927),(1557,1035947768780972122),(1558,123159932829771),(1559,963853886832238615),(1560,1008905284121591904),(1561,85768014356507),(1562,623988277582909994478114914452),(1563,963872585039691799),(1564,963870386016215063),(1565,1035926881885814886),(1566,222109201014823),(1567,1094495120404390089),(1568,11437373169657520111647),(1569,1116994972370288697),(1570,6124994650490130194503),(1571,1441184869798633497),(1572,539779337260333621221463228444),(1573,7932973744041330139274),(1574,1558295504352665631),(1575,7158165463545855164550),(1576,2040037),(1577,126454038577185),(1578,138555110088899),(1579,1094498968694907027),(1580,12282306727),(1581,6715317454403549782043),(1582,138553095848011),(1583,6863017558368784269427),(1584,247715573772009497),(1585,123314123386407213708361757),(1586,1135030266030194730),(1587,123315045737123898500644930),(1588,36272091640017462015500322),(1589,8043618185727237677083),(1590,161635054706711),(1592,282270278373169389826809610246),(1593,1094495670428459155),(1594,1657384043480326221),(1595,3763586179589405425670),(1596,1878051077895970847),(1597,233653469462570),(1598,136351656124446),(1599,13873068562588792979486),(1600,53330340937759),(1601,1117015860943978528),(1602,792356586586802898517040226336),(1604,8412728714191080497297),(1605,1842027227269840925),(1606,235851754471456),(1607,9298167939319422255134),(1608,16712007737),(1609,64987511238522682488291475),(1610,206716307021912),(1611,8966135553199758000274),(1612,1540287703315832914),(1613,1035927976699158551),(1614,9150553435097082044446),(1615,73450324053236762993762393),(1616,1139514622124163105),(1617,96218677100583),(1618,9335174031210213441708),(1619,93698208146201735961165839),(1620,8043744286519219970071),(1625,119857237680263),(1627,309515236545922659105995464738),(1629,66196547657538609962229900),(1632,62870046285209169762017416),(1634,1612345298024849446),(1640,111829881506892948957519927),(1644,1558298803491299357),(1645,104578946288075717856411679),(1646,113648177664765879021682744),(1648,837755302261809179),(1649,981883686357368922),(1651,139104932520117),(1652,9298275989428407902297),(1660,1103514962096447634),(1666,7158178974346951868550),(1667,9298167937122211668057),(1670,11584825526706189361181),(1673,968376736571383955),(1674,1504258906900848654),(1677,9298276039460415529135),(1679,8929174493463661822102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575824 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a41b4839108dd 0x156421780cb11f2 0x144423a869f1056 0x91c41c855d10b6) (w 0x1b1c5038b350fa6 0x12d4365857b11b2 0x105c4488a628723 0x157442d84f90722)) (q (w 0x11d42bd88d90fa6 0x91c41c8a07166a 0xe9c058842e848f 0x281c29f8513066a) (w 0xa445187fc8163 0x21a419a842f0196 0x14444f487a30162 0x205c3d9885b0c72))) (q (q (w 0x1b2c27286bb109e 0x15ec36388d9096a 0x2cd420084e70c16 0x218421c882b0892) (w 0x1f4c2ae8a070d3e 0x93c5444029848e 0x2c630187cf020a 0x1afc123c35b18ce)) (q (w 0x205c3d9802910c6 0x281c59a869f109e 0x2b4429c8b508053 0x10e445843918ba2) (w 0xa240e98aae8a23 0xeec014453f8aba 0x74c0ea8aae8053 0x96612c8b6c83ab)))) (q (q (q (w 0x17c454482b50965 0x23cc58089ee8ab3 0xa4422881910a2 0xfe414a89f68c73) (w 0xccc57e85dd1512 0x13b44ca84750c72 0x2064428884f0f66 0x197c0148845140e)) (q (w 0x13b22eec4b50dda 0x21442ee886311e6 0x177601488451032 0x12cc3fe82d71545) (w 0xe7414986fd188e 0x1e2c3b5874901a2 0xa44228195032e 0x138c31384b50cbe))) (q (q (w 0x8022eec5dd0e4a 0x218c4dd876b032a 0x1d241498a8904c2 0xa44228a071436) (w 0x1c9425a865f0bba 0x47c04d82bc8403 0x281c42787fd1252 0x1dac10084e30c1a)) (q (w 0x1c9427c8b8c8137 0xa4422881910a2 0x984544411f8a86 0x17e43a4829b04c3) (w 0x214408f88610e4a 0xa44228a071032 0x21145038260823f 0x17e43a442618052))))) (q (q (q (q (w 0x2064428829b0e4a 0x21822eec029108a 0x98414685dd0722 0x126c41c809b00b2) (w 0x13a423a88f30962 0xa4422881910a2 0x26e10087e9023e 0x11d40ca8bf50ed5)) (q (w 0xa442284e909e2 0x12d4376809b10c6 0x12445fa411f8e4a 0x26f4296876b0cea) (w 0xec45c686bf07f2 0x1bb439280b1023e 0x216c04d8863096a 0x281c01488450a86))) (q (q (w 0x205c42788511032 0xda44e040298f66 0x280c25383c908de 0x11bc4ef82d08137) (w 0x256c2a3836903d6 0x162c082411f8a9e 0x98661f86e68403 0x1d4c1c8c4b109d9)) (q (w 0xc1c2e143f982fa 0xb745778af08923 0x177651b874c8a87 0xb9c395849d0045) (w 0x287231cc74d0bba 0x24d436286fd89ea 0xa409587470e4b 0x1cac24e873f0c72)))) (q (q (q (w 0x1d143a685dd05ce 0x293410e412b8e76 0x146427385f10032 0x11d43a1872f0052) (w 0x1cec479834f07f2 0x126c39f811d0e8a 0x4ac258872b0e5a 0x4ae095849b0046)) (q (w 0x1574231840d14a9 0x1d145c683c11696 0x1c1409584e90e76 0x23145db873e843b) (w 0xc6c5c683c10e56 0x1cb439d87450e0a 0x4ac274821d0e9a 0x87613080228257))) (q (q (w 0x1e8a130c0a30af1 0xa21e0c47708f2 0x2ad41cc43f9964e 0x18e634f87828bbb) (w 0x1123a4c0d10255 0x10a408786dd004e 0x43e24d846c808b 0x1e02214c5870051)) (q (w 0x126c47d458794de 0xc5c1908a0a8ed7 0x1ece070802e8f17 0x1c9a3a4c749185d) (w 0x2e5441d47d394ae 0x2fbc381898a8fd3 0x211c18d876c8e07 0x26dc21183c1023a)))))) (q (q (q (q (q (w 0xce42f984270792 0x964393807f066a 0x1edc429881b0fd2 0x107442e881d10aa) (w 0x139c526883b06de 0x120418d892e8fd3 0x1fa41dd88470e4e 0x20ec01184e70c16)) (q (w 0x1a9440e88550e06 0xee41da8bfe8e07 0x1acc378845d0fd3 0x1edc429883b06de) (w 0xf2456f47fd867a 0x2066524881789ce 0x1d2c040804316c9 0x211c1dd84c70e4e))) (q (q (w 0xbcc5c986ff17a2 0x268440c8b0b142a 0x3f4070833d0ffa 0x217442a8703105a) (w 0x1fac58382d51502 0x12400182d1132e 0x882263c78d0d4a 0x207442a89850fa6)) (q (w 0x131e26387170f1a 0x138c3278ca708b9 0xd561aa820e8dff 0x20b41aa8033085d) (w 0x1e3437f80cb01c2 0x265c16a82110fd6 0x1c9c5c58bd08067 0x2c1c019898505e2)))) (q (q (q (w 0x131c45e878d05a2 0xd52019c81d05aa 0x140198ac103a6 0x10ac416435585a2) (w 0x2dc40e8b2109c2 0xa442e83550cee 0x84427286d90066 0x131c5ba883a898f)) (q (w 0x131e1aa8677016e 0x138641d872510c9 0x1e344c2807f0a31 0x2f4c2bc83d70c7e) (w 0x138417a876d09ea 0x13942bd86d90d8e 0x124158881b1076 0x2174014821105a2))) (q (q (w 0x211a270c4c70066 0x256a28cc10f0fba 0x1464432894308e2 0x1bb436385790792) (w 0x139425a857b0db2 0x2bdc16b84e109ea 0x8441aa84c705a2 0xce019802910ba)) (q (w 0x15144db85d705d1 0xd561b7857b0d8e 0xd0431d835904b1 0xf40f7863f0c7a) (w 0xd6627286bb06de 0xa2019c03305a9 0x2dbc01444719502 0xb043768a8c898f))))) (q (q (q (q (w 0x1f22270c4b50caa 0x16a40c0875d0cce 0x5f414f81010ea6 0x1d3c3be8a728a33) (w 0xa7c08087530b52 0xc1c45045198a32 0x2a22298c531087a 0x42445d45a9952a)) (q (w 0x1c240c287048baf 0x18f61088b328c77 0x199e03b81df005d 0x1bfe1e8858b05d1) (w 0x1c0e09482dd0579 0x1fea1e9c12307a5 0x2a641d5472593c6 0x1f4e1768be28f93))) (q (q (w 0x1e323fec08113d5 0xfa40144819974e 0x8f62b5823c87d3 0xa2114c2290051) (w 0x1604014422d845a 0x15fe2bf80288b03 0xa22c1c5830051 0x22f401445858b0a)) (q (w 0x8ee2b5823a9037 0xa21fbc56b07ed 0x169c01445a18b42 0xf861f080288b4f) (w 0xfd21f2c3e50051 0xfbc01443f58ad6 0xfb61f6802887df 0xa22bec57d0051)))) (q (q (q (w 0x168c01442318462 0x8d611a80288b47 0x263a415c9750051 0x26b4014482d8ad6) (w 0x21164d080289073 0xa2427ca490051 0x1b4c01448519326 0x216e2b58a928da7)) (q (w 0xa2430c56b1549 0x267c01448639522 0x2246530802890d3 0x299a433c8670051) (w 0x15ac56648a18ad6 0x19062b586409147 0xa245ec56b15b1 0x287c01447c18f82))) (q (q (w 0x23ce51e8028918b 0xa247cca050051 0x2cac0144919950e 0x248e59480289237) (w 0xa2494c56b15c5 0x15ac4af492f9692 0x25ae589802892bf 0xa24b6c56b15ed)) (q (w 0x15ac54b49759622 0x25f62b58b5292f7 0xa24c1cb090051 0x2d9c0144917922e) (w 0x230e4618028930b 0xa24c5cb2f0051 0x2fbc014498f97e2 0x267e5fd80289327))))))) (q (q (q (q (q (q (w 0xa24d0c56b17bd 0x22b401449a593a6 0x26b65258028915b 0x16c24dacc550051) (w 0x2c8c01445b18ad6 0x1bde37b80289373 0xa21b2c3650051 0x12f401449cf987e)) (q (w 0x274e5188028897b 0xa2054c0a90051 0x2ab401446318c62 0x277e64b802893ab) (w 0xa2330c56b0cc1 0x15ac2a049eb98e6 0x225e2b588968a83 0x1ab24f7c56b1735))) (q (q (w 0x346c01446ad8ad6 0x27e654e802893ef 0x347a287c50f0051 0x15ac0734a018ad6) (w 0x25864b0802881cf 0xa2502cb3f0051 0x21ac014495d92ba 0x8e011802890d7)) (q (w 0xa225fc4bf0051 0x19401448a99152 0x7ce0f9802880cb 0xa2503c56b1581) (w 0xc6401445258a4a 0x265e4cb80288633 0x2a2a50ac56b14a5 0x15ac1f84a1d8ad6)))) (q (q (q (w 0x287e5bd802887e3 0xa2517cbc10051 0x15ac58d491f923e 0x240e48180289463) (w 0x1862399c7330051 0x15ac2ab46198ad6 0x14de2b585368aaf 0x2b0a486c90d0051)) (q (w 0x15ac1114a3d8ad6 0x10c621880288447 0xa2498c56b1261 0xac01441db83b6) (w 0x243e48780288057 0x14824a5c56b1295 0x289401445218ad6 0x290e6528028944b))) (q (q (w 0xa2524cc9f0051 0x15ac5584a4b98ae 0x17062e0802894a7 0xa209fc13f0051) (w 0x111c01442df85be 0x26604c8028888f 0x17822bbc56b0aed 0x15ac3e245e18ad6)) (q (w 0x1b2636480288f8b 0xa20f2c1e50051 0x15ac67c425d84ba 0x117e2b5845e94bb) (w 0xa21bfc37f0051 0x77c014444f889e 0x23d62b588f483bf 0x177210ec21d0051))))) (q (q (q (q (w 0x199c014456b8ad6 0x13ee27d84808053 0x2f4a2eeca3307ed 0x33a4424466789ea) (w 0x260c44c82d09467 0x298661685aa9307 0x2dd2533c4850d1d 0x13d463d4a6b87d2)) (q (w 0x30ac2a34a6f8af6 0x151e2bd86c704d6 0x2f1a539c3c91899 0x1be43fa4a818a56) (w 0x196426e85da950f 0x6143bb44dd8b16 0x6043bb46598e6a 0x295c20247358eae))) (q (q (w 0x10163f287db0e6a 0x2c040628b8d09d5 0x101438847358086 0xf242bf44058cb2) (w 0x1f943ed831a8cb3 0x1ddc06a88b69517 0xb745444a8d880a 0x2a2e54587109523)) (q (w 0x17b2549c47b1669 0x18945594a978f9a 0x9cc63682709533 0x3c2ce880a84e3) (w 0x60c3394a9d8012 0x12c40c741838f56 0x286c4e146738ea6 0x19ce14f81010ce6)))) (q (q (q (w 0x12f24e1c10f1771 0x246e48d83f9015e 0x10141dd85bf0689 0x17441b384f08b7f) (w 0x16fc3f0849b109e 0xda44e78867066a 0x20ac4d3833308ea 0x1f6c1b2884508da)) (q (w 0x246c1fc823507d2 0x269c29287e50cf6 0xd963f283e9097a 0xd9e09e898f12e9) (w 0x21a41b245bf9236 0xd9c23643658b7e 0xd961f4891b06ca 0xd961b286a50f7d))) (q (q (w 0xd9e1e6840705d1 0xf3620286f90fc1 0x1ef22dfc6ef108d 0xdbc41d46ef8402) (w 0x64c4dd87668f7f 0x126c47f497582fa 0x10f414885c49547 0x13f43728bed086a)) (q (w 0x21fc295880d0f5a 0x15ec30489351212 0x153c53745c589ca 0x26364c688fe954b) (w 0xb7416d8a9710b1 0x142c286832b05ae 0x23fc25882fa8657 0x6f428681bf0bce)))))) (q (q (q (q (q (w 0x13d437f42fb8a16 0x6e40df898d0f7a 0x14344d283d1037a 0x314442a88350a0e) (w 0x6fc0de86451876 0x23fc42c450b8372 0x29f423a84f50dfe 0x19143fc81291876)) (q (w 0x1bfe0dc81bf037a 0x1d9c23a81931869 0x2ac51082c1016a 0x1ef43a283c907e6) (w 0x8444898ac90b0a 0x195437f891d0c16 0xcac094893509ce 0x141c322850b0ff2))) (q (q (w 0x2d5441a83310a1a 0x6e40de8c5110aa 0x8442c043f3837e 0x143428386550a17) (w 0xbec37745858252 0x6fc0dc87f90656 0xcac42a8585037a 0x31445aa88350ff2)) (q (w 0xbee0df81b9037a 0x13d44f1833510c1 0xfcc62888550662 0xbec4d284e50d76) (w 0x6f461d85070a1a 0xbee58681bf0372 0x9d41f9c0cb085d 0x6fc0dc8c511102)))) (q (q (q (w 0x220213ac7e5037a 0x6e40df828d1276 0x193c2714585837a 0x1bfe586884c8ddf) (w 0xcd427286bb125a 0x1bbc620882704ea 0x1f9462888550b0a 0xcf461d427585f6)) (q (w 0xf4421083350a4e 0x6f40dc8507037e 0x1f0434881c30a12 0x20d4198850d0a0e) (w 0x6fc0de864501c2 0xbec3f284e50372 0x8c276427584ea 0x197c4bb89750a13))) (q (q (w 0xbec2c28275096a 0x9d4285827284eb 0x1f942c2850d0a0e 0x2fb437f427585f6) (w 0x16143de82751342 0x21fc0de81bf0372 0xbec628885509ca 0xb5c3398a8884eb)) (q (w 0x161447f890b0962 0x139446d827505f6 0xcac54442758f0e 0x314442a82950ff2) (w 0x2f641f5823c85f7 0xa6c23a874508da 0x215454486e9051a 0x141c286899318a2))))) (q (q (q (q (w 0x2a8c3de87f90656 0x6fc0de81b904ea 0x2a2408a8a948a17 0x1fe41958b550a16) (w 0x142e0de81bf0372 0x1ef4628820110a9 0x9d428689931546 0x6f40dc81bf0a0e)) (q (w 0xb3c1e4863c8a4f 0x1d9c24e8139173a 0x268429382d705ce 0x6e42858aa30f7a) (w 0x264c62881bd037e 0x142e28382750a1a 0x1dcc24e837b17e5 0xb5c1738b4b0ece))) (q (q (w 0x1ef42c2832f1512 0x142c3f282fb1546 0x6f40dc81bf04ea 0x38455084b28a17) (w 0xb9c3b3813916aa 0x2a8c3de8a8905ae 0x9d4134858505f6 0x6fc0de850b0c8a)) (q (w 0x4e408f42fb8372 0x1bb417386c50ece 0x13d425a8a89126a 0x2a8c3de855d1876) (w 0x141c28689a504ea 0x6e40df82fb0fca 0xfd2293cb4b037a 0x2e721fac3310c8e)))) (q (q (q (w 0xcbc450463d893a 0x141c28689a50662 0x18f43b382e7146e 0x1ef4293828d07ea) (w 0x143428389a51546 0x6fc0de850b04ea 0xfd617d87e50372 0x70c59b833d1259)) (q (w 0x139414686bb18be 0x1f942ae8c3b1512 0x19143fc832b05f6 0x6e40df81bd0a16) (w 0x124a17dcb4b07ea 0x41435183830b2a 0xb8430189e112de 0x2cdc5aa82990a56))) (q (q (w 0x15ec14688e90c12 0x157461d8a89126a 0x243c3de82111696 0x1fe419582fb1226) (w 0x1eb427e850b07ea 0x13640de81bf0372 0xdea170c27508a6 0x11bc3b3816700ba)) (q (w 0x5f419784750296 0xcac3258655022a 0x243c3fc82fd0422 0xb842868507134a) (w 0x6e455187bd0a9e 0x52e13a81bf037a 0x11d424e8bf50ecd 0xcc4197814b1142)))))))) (q (q (q (q (q (q (q (w 0x2a8c3de89351212 0x9d40df81bd0372 0xbee2c585c48297 0x243c1088a4f0f0d) (w 0xbec3f284e511b6 0x1f942c28c5110aa 0x9d455187bd0296 0x6e40df81bd0c8a)) (q (w 0x52c2ae884c8297 0x30ec29584908297 0x31444d088550aba 0x139443f814b1326) (w 0x6fc0dc850d0a0e 0x9d455182e1037a 0xa54288414b9696 0xb860a5867e84eb))) (q (q (w 0x39417dc0f30f89 0x1ec4123877485fb 0x20343d684fd0df2 0x12d4365814b1082) (w 0x2d546468b76848f 0x21040de81bf0372 0x23fa195c2e10296 0x1ef2195c32b08ea)) (q (w 0x2ddc357832b048e 0x6f40df81b916aa 0x52e170814b1082 0x5160a2849d11f5) (w 0x6e60a5876b0bf1 0x30020dec195177d 0x6fe03d80cb1412 0x26ba123c59d0f55)))) (q (q (q (w 0x58a170c8790252 0x26ca033c05d00ce 0x341c432432b8322 0x80e101808e865f) (w 0xcc63c68b5b18fd 0xfd60be8067053d 0x8da248c28d0505 0xde42c142378d2a)) (q (w 0x104c08180c30b6e 0x8a1bcc16702c2 0x162c197441387ee 0xcca249c5c30b8e) (w 0x52c25143338296 0x460a580108947 0x1a006c14b0019 0x52c38640078296))) (q (q (w 0x12960a584a489fb 0x3e2283c14b1605 0x52c5c640f98296 0x14360a58be48a17) (w 0x2ff2288c14b17f1 0x52c52b45278296 0x16160a58bb28b07 0x1f5a2cac14b15e5)) (q (w 0x52c0f9459d8296 0x14960a5852483e7 0x2c022e2c14b0dcd 0x52c15445c78296) (w 0x19160a589fa8553 0x1e822fcc14b0bf1 0x52c018467f8296 0x1b9e0a58be68063))))) (q (q (q (q (w 0x290a377c14b15d5 0x52c64446ff8296 0xc6e0a5831a8e1b 0x13ea0ffc14b03fd) (w 0x52c10e44fb8296 0x1d160a5895c843b 0xf720a5c14b0e69 0x2b541fd80a514ee)) (q (w 0x13403f833d0ebe 0x31a2052c45d0be2 0x4144b78a89080e 0xeb63e483ac87bb) (w 0x147a1fdc47503c9 0x149e0dd82a10a4e 0x144c1d485611361 0x15ec35d88d90d8e))) (q (q (w 0xc44186830b09ca 0x15743e1430b9026 0x127c27e430b8616 0xc4635288c2861b) (w 0x165224fc2db1a19 0x2f0a27ec527039e 0x49c0bb45278982 0x334067455d80fa)) (q (w 0x1f4c0f940cd8616 0x158628584e8819f 0x1a963a08c610f05 0x2d2a0e7c1cf000d) (w 0x73e4cf81cf0622 0x61424880cb1201 0x105c39881a50f26 0x10a44ef8085062e)))) (q (q (q (w 0x454455865d140a 0x8c409a81390262 0xb5c17682f1039e 0x10b20e7c8ad05be) (w 0xb7e2898579066a 0xd12188c49d09d5 0x54423647318766 0x1a5411d473587be)) (q (w 0x1d4c18d863a8ecf 0x3023bac18f0ee7 0x13463840c187c6 0x1b844b982771882) (w 0xf8e18586270c9e 0x1e1e3be81850e75 0x2d323c9c0131539 0xb5c4058849097e))) (q (q (w 0x1e860c4878e897f 0x6b20c5c18b1021 0x2adc42d41ad8a5e 0x1eb617982d08a5f) (w 0x108c02686230cd9 0x10d41b888dd055e 0xabe18583d1087a 0x1eba1b8c37d0665)) (q (w 0x19b60ce81a3198a 0x16a23e1c39b0f19 0xadc1e047c98236 0x118430583b70aba) (w 0x1f4e18584e70d3e 0x136c1e0835304b1 0xc2c53447d78616 0x1fe66138c5e8fcb)))))) (q (q (q (q (q (w 0x2036003850d1701 0x64c3e581e30219 0x1a5c18441e3817a 0x1a7a34bc6690c1a) (w 0x17fa1d2c73d074a 0x293c13b8c3d038a 0x10aa409c30b01c2 0x188c59a482781d2)) (q (w 0xcec0e483b3067a 0xe942ff86010c6e 0x17c422e812500fe 0x72618584e70d0a) (w 0xec427386850759 0xfb61f68c92875b 0x231bc30b0dd5 0xc2c2ff40018616))) (q (q (w 0x180618586008bff 0x1a8226ac30b09a9 0xc2c33546a18616 0x1bae18587a28cd7) (w 0xc7a33ac30b0ce9 0xc2c2f9431f8616 0x17de18585f68be7 0x241a2d2c30b0b49)) (q (w 0xc2c46747a38616 0x21061858af8906b 0x45a31fc30b0c7d 0xc2c4f341178616) (w 0x215618589ec909b 0xada42cc30b18cd 0xc2c11f42b78616 0x22061858c62847f)))) (q (q (q (w 0x283a30ac30b0c29 0xc2c44a48c38616 0x11161858444912b 0xafa467c30b1459) (w 0xc2c10c42bf8616 0xef618583bc8433 0xcea228c30b08a1 0xc2c367433b8616)) (q (w 0x23fe1858bd68d9f 0x5fa126c30b0499 0xc2c07b417f8616 0x2fe18580be81ef) (w 0x123a1e5c30b0795 0xc2c1ac448f8616 0x241e1858cb686b3 0x23c21e0c30b0781))) (q (q (w 0xc2c33848f18616 0x137618584dc8ce3 0x265a052c30b0149 0x104c5ae41cf839e) (w 0x104e3c5867e8617 0xc2233fc11b1119 0x1c3c3c7488d984a 0x1a82387c7830e9e)) (q (w 0x221431184370866 0x1a9c2bd88d9166a 0x187c5dd4885896a 0x1e863d088489217) (w 0x1baa487c3e908d9 0x292c48d49138be6 0x62418d88489277 0x1ca440f878f11ca))))) (q (q (q (q (w 0x207c18d88e492bb 0x24b2472c7290f1e 0x18fc5e946498c92 0x81e1038bc692eb) (w 0x2d2a0e9c1d31695 0x2636400897793ee 0x19ec62e89d10851 0x2604310883d123a)) (q (w 0x297c08a88ef02b6 0x30540658903132e 0x2d2c118899f050a 0x20f462e89d09207) (w 0x214441784310856 0x197c06580d311c6 0xb5c08a83091202 0x1d340f882cd132e))) (q (q (w 0xa8415382a50f7a 0xac4481828d131a 0x2d2a218cb4b0462 0x10c43c748e383ee) (w 0x188c19d443192ba 0xe9448581749203 0x107e565841e874b 0x230a481ca530efd)) (q (w 0x242e58f833d15ce 0x221c64c85890cb1 0x221e1b98a828cb3 0x166405d821504a5) (w 0xc7c31482d90532 0x2ee0e386350bee 0x14e15d80530579 0x85632a826d0be1)))) (q (q (q (w 0x29f2089c2ab0225 0xeec22a425388ea 0xc7e2a7826a84db 0x170a22ac9710f4e) (w 0x12d429586e312c6 0x28bc40e857f0b12 0x10a41648455103e 0x2c34337890d0f2e)) (q (w 0x69c0d5831703d6 0x11d43d887aa88ab 0x23ec09c876b0ce6 0x207c1b7880912e2) (w 0x139c552803d0d5e 0x69c0f5845509ea 0x1ec222acb0d0cde 0x126c25387ab10ee))) (q (q (w 0xdbc2f5880908ea 0x2a94353803d103e 0x19bc0f584b509ea 0x69c1918b61161a) (w 0x166622a81fb03fa 0xb6c3ee87cd1015 0x207c15d8a2f0bd6 0xc8427186ab0c1a)) (q (w 0xc6418b84290422 0x7ec5b081fd0b32 0x69c19181ab03d6 0x69e5a584550f36) (w 0x25c20fec2e7091d 0x129c4ab4145828a 0x12a427342bb91f6 0x4c0d34323867a))))))) (q (q (q (q (q (q (w 0xf020a1c1431572 0x1abc2ae84d1056e 0x11ec3dd88570c16 0x123e16b841488ab) (w 0x2cd4640861b0499 0x1802126cb7708c2 0x11742f8807f0246 0x1e543f183cb019a)) (q (w 0xf2e273860b0aba 0xecc1d583811669 0x27a21c0c4e70d0a 0xc22254c5010a06) (w 0xa5e2cf829704a2 0x166603f8341075d 0x741a985f30781 0x48c22c83a90756))) (q (q (w 0x17dc30943c18aba 0x22e443c807f08b3 0x110c375459f8aba 0x182c2ae82b70fa6) (w 0x4ac3a0461389ce 0x1ba4242814c8c37 0x5343b744858b72 0x1aae0408b4a829b)) (q (w 0x1e9e49080710855 0x262a3e6c1c304ed 0x22a0d5c1ab0352 0x213a049c093072e) (w 0x22bc42143978cf6 0x9c012842e8fbb 0x21de0048772804b 0x12742e3830b099d)))) (q (q (q (w 0x2400280c509da 0x5f443b80ed0216 0x21dc07687a7004a 0x133e012800502fa) (w 0xb447b80930665 0x94076810b018a 0x22ec004829f031e 0x1ee2012c4cf02fa)) (q (w 0x4cc2354093860e 0x2e4412340ed87d6 0x3b614f802501da 0x5f45a5805b0ff9) (w 0x10c14f8025048e 0x2a7425288bb031e 0x94123813701da 0x291c25244cf853e))) (q (q (w 0x133c00980e9017a 0x22ec14f818f01da 0x4cc4e1895c81db 0x22a267c29f07d6) (w 0x3143d3c3330086 0x1b41fa806306ee 0x133c3d08247094e 0xa7c0c7802502fa)) (q (w 0xfd607683151176 0x18c1bb8cbb0f4d 0xa7c0c7817d00da 0x1f2a1bbc3151176) (w 0x30d2267c4a50086 0x324c267816504ae 0xddc12380bd07d6 0xa7c0c7802502fa))))) (q (q (q (q (w 0x5962ea83151176 0x59409b8133048d 0x9414f80ed07ea 0x12740be84ec81db) (w 0x3c27d416581da 0x19721bbc7530202 0x940b283770f8e 0x209c3a9416581da)) (q (w 0x127457a437787d6 0x3b40b283eb06ee 0x8c45e85c681db 0x23243ac416589da) (w 0x7b60f6886486ef 0x1464189817d0e19 0x1f2c0f18bb48627 0x78e012817d01d2))) (q (q (w 0x231c0be8995078d 0x224c1818ac687eb 0xfd406585090607 0x1c6c0be87130252) (w 0xc4c384831301da 0x1a0463c870887eb 0xcd41e4871316da 0x1014077842f0856)) (q (w 0xc4c31d871b07ea 0x32189c3b101da 0x96217bc2f905ee 0xcd40768ae10762) (w 0x2d41fb42f98626 0x133e1f0842687eb 0x32c2058b850605 0x133c0be842f084e)))) (q (q (q (w 0x14261078b4a899f 0x40c0b181150911 0x63c0be80810116 0x2d2c45d829f00da) (w 0x91c57084e7149a 0xc2c1e4842f004a 0x3b417c8313084e 0x109c06284ce884f)) (q (w 0xa7c012824700da 0x2aac20286fb1176 0x316189818f05f2 0xbe406280e9085d) (w 0x1dca062c313031e 0x28e217cc18f0f0e 0x16344784313818a 0x101410d85750b1e))) (q (q (w 0x278c19a83391556 0x14ac43684f50aa2 0x151428184e50d76 0x88457084f506de) (w 0x1f7449a86d70d8a 0x3b417c83130df6 0x109e07484c68627 0x10bc1a683610129)) (q (w 0x1b4062817d099f 0x9417c8427048e 0x1a0645d83130a32 0x25603681030129) (w 0x153443983a30ad1 0x16d41cf847b1452 0xf8421182c10666 0x29343c98ae10792)))))) (q (q (q (q (q (w 0x1e8425a86cb09ce 0x10402182f71416 0x19c08a8147011a 0x32c04a816302d6) (w 0x22ec123806d0d02 0x1464062802502fa 0xc4c21380ed0046 0xc4c01184eb05f2)) (q (w 0x19e06280ed02fa 0x3bc1468ac70809 0x103c07385d10196 0x54402188610f96) (w 0xa7c01280230232 0x5f4278818f1176 0x40e5d885d0811b 0x1014563828d0a6e))) (q (q (w 0x9407380cb01de 0x10ac52383f08233 0x46407480bd126e 0x1bec0c788bb053e) (w 0x314033817d09e2 0x51c048411981da 0x252048c06d0656 0x1b404884cf02fa)) (q (w 0x23408c8427048e 0x22ec14f80ed004a 0x314278818f0df6 0x24a2033c06702fa) (w 0x2aac15385d103c2 0x2c34033408d81de 0x273c0318cc080cf 0x209c25282470086)))) (q (q (q (w 0x4e41f4890f1056 0xa7c0c7802502fa 0x24603387931176 0x206c09880bd07d9) (w 0x63c0338025048e 0x2d2a04ac793053e 0x22ec04a81350ffa 0x582062c29f00ce)) (q (w 0x252061c0c305da 0x22a076c06711c6 0x8c0b3408b8082 0x18c045800d05e2) (w 0x1b406180ed018a 0x5f40488095026a 0x22ec14f818f00ce 0xc411d82d28117))) (q (q (w 0x824123813503ea 0x6ec0da807305e2 0x63c033802502fa 0xc604588bb053e) (w 0x4d40058a3d0115 0x296a005c067053e 0xc4006800b01de 0x2e0be818f1176)) (q (w 0x2a039c8df1695 0x63c14f81350186 0x10402d817d00ce 0x5f409a80c3001a) (w 0x22ec14f818f00ce 0x104085400b8062 0x3a405e80c30022 0x5f400582470262))))) (q (q (q (q (w 0xa7c0c78067004a 0x302005c0311176 0x10419980110456 0x4c407480bd148e) (w 0x1b403a82470f96 0x22ec3c980310016 0x940be818f053e 0x2f143be400b80ce)) (q (w 0x2e402185c68063 0x2dc05584eb0216 0x24dc215850b016a 0x17e4033817d01d2) (w 0x1f1a021c4171552 0x2aa4021865d0636 0x10e0058025082e 0x40400a81e309e1))) (q (q (w 0x2c012817d0086 0x17e4080402585f2 0x5f43ba83910087 0x16e012800f0016) (w 0x5344c4851d0b91 0x95420584110302 0x8740808a1b0a16 0x5f43ba84f109da)) (q (w 0x16c0058025001e 0x19e4b68b4a80b7 0x13c402d8bbf02c9 0x94007800b02fa) (w 0x960848b4a8017 0x2bf41db84030f45 0x26fc4e584e1098a 0x21c416e847b1526)))) (q (q (q (w 0x12d432f89351212 0x17c456b82c080b7 0x22dc4e4861280eb 0x2102045c4b50d4e) (w 0x74360409180fe 0x86c13b40958036 0x36420d85a48157 0x2f606586568173)) (q (w 0x2d2a060c1f11695 0x2c1447840c383e6 0x247c29a84a2818b 0x29441b40ed83ca) (w 0xb7446a41098f4a 0x4661dd86388217 0x7ca0a3c4a70ec5 0x17c2067c0cf05e2))) (q (q (w 0x54654587df18b6 0x210a0b0c3e51449 0x23520b1c75f074a 0xc743c04165920e) (w 0x1baa0b3c77f0f12 0x121c1db85d90d12 0x1a7c34888d90c46 0x5ae272857b08c2)) (q (w 0x6ee0b18ba90e79 0x1f40bb80550645 0x188c1db8c99061e 0x37c313869111b2) (w 0x13942bd84610d3e 0x78619e875f09c6 0xf320f1c8831061 0x180c19d41f1920a))))))))) (q (q (q (q (q (q (q (q (w 0x2ae07080aa83e7 0x7d63c68c7d1161 0x19dc0fb813d0065 0x3843ca81e083ef) (w 0xc3a104c0e10fc6 0xcf403f8ad50c46 0x1a9c3db88530f62 0x10e42738685096a)) (q (w 0x11742f8804d086e 0x2e448087b08583 0x214c1dd841b05a7 0x12d435382c10f6e) (w 0xb0621c84e70d0a 0xbe62c482110aed 0x1baa0ddc2090375 0x1fc28985f30a02))) (q (q (w 0x2b9c1b984d309ea 0xcf453183bb0c46 0x1a7a104c66d0f62 0xf441aa4313877e) (w 0x1dfc27a87810f1e 0x1fb453288008657 0x94c2754355907a 0xf440be8ad502da)) (q (w 0xe7e545875684a7 0x22521dbc6e10c0d 0x22543f543ed8872 0xf72205c7e70fc6) (w 0x106e424840f85ba 0x1aca213c7a9107e 0x20ec42e84c58776 0x138607085f0899f)))) (q (q (q (w 0x2172275c3bb0e1d 0x14d63db851d814a 0x9c20b1c1630872 0x2e419d427191fa) (w 0x1b3a2bbc6850a6f 0x325442945b58c02 0x176609389c68b8f 0x75e59a83a303ad)) (q (w 0x2a220c5c29b0315 0x134430943a3924a 0x27243fb87ff0fb2 0x1f5a303c4e70d5e) (w 0x29cc2154613856e 0x181e30387f48c73 0x1d5c2fc8ae91005 0x17e438946818e22))) (q (q (w 0x1a4650987e08d13 0x13c387c2b70bf5 0x16ec4ce88b705b2 0x1edc3f5821b0caa) (w 0x1f4a39ec12910a6 0x862045c08b0892 0x3744ce877380fa 0x1a0654586808eeb)) (q (w 0xc0a3d1c5f90fd9 0x22c45b47a781c2 0x312419a86228117 0x32c16e82db085e) (w 0x1a14224844300ee 0x9d459a85591512 0xa543f984e70df2 0x1c5c2c187268f8f))))) (q (q (q (q (w 0x122c1a24717903a 0xb6413843458766 0xd1419d448b882a 0x17c403f86a71082) (w 0xe9622e83a5096a 0x8620f9c28f03e5 0x1f2e22e807d00fe 0x1d4a3e9c2951511)) (q (w 0x1fd23fec10109f6 0x86c24f482780d6 0x21de3ff87eb0eda 0x5fa441cc8b1101) (w 0xd1426886750886 0xb6c10a880282ff 0x22be25a865f0236 0x2b92464c0dd02e9))) (q (q (w 0x26d246fc5f1022a 0x10e446f48fd8576 0x117404885f09203 0x37406b86008123) (w 0x8043f6491f8122 0xafa4abc415126f 0x1f8c3ca8243013e 0x46c457849f095e)) (q (w 0x182c4928a890c5a 0x2576271860d09ce 0x1adc23784f71649 0x1ade2f88091022a) (w 0x1fd20f6c29503d9 0x20c24b1c7f319b6 0x3134459468f8d1e 0x139c52684b50cbe)))) (q (q (q (w 0x1f1432380e69167 0xf24459828d1696 0x182c44e80cb0856 0x22ce2738a4d12c6) (w 0x25b64188c2d1509 0x22a33fc2db0cfd 0x22bc0cf87610eca 0x258c54c88771322)) (q (w 0x12d432f8269157e 0x138c30684e7149a 0x105432d84b28117 0x1e643ff89670c0e) (w 0x197c13487f30fee 0x22e0458149096a 0x180c33588810e61 0x11ba171c2e30c5e))) (q (q (w 0x181e08a811b0d06 0x45408d809b0ec5 0x196e6518b4a8137 0x2d2c06587c501c9) (w 0x139c305887b0fd6 0x1a0e27780768cd7 0x20ea398c2fb155d 0x70c324473d8e7a)) (q (w 0x17ea324c42b1402 0x1d86094823f1066 0x31da3e2c07d02ed 0x105446080dd05b2) (w 0x1ebc3f3821b0f96 0x236c25a865f1096 0xbec3d5487789ca 0x5cc191487b9222)))))) (q (q (q (q (q (w 0x11bc1e4836915aa 0x46c3b184a71406 0x2d2a4b1c33d022a 0x1a0e34187318e62) (w 0x19ae58682690cd6 0x1f6239ec73d0ffd 0x242045c5d50116 0x1bac33a80bb056e)) (q (w 0x221c28986790682 0x110c29584f5033a 0x1be43d888771502 0x1cf4268808b0952) (w 0x12d436586a70cd6 0x24d436284e50d76 0xf3c375408b961a 0xce433c841d0be6))) (q (q (w 0x1a3c6168887189a 0x1ea441884e7149a 0x278c5408021107e 0x78c3fa88471086) (w 0x139435d808b0572 0x22e58689350d8a 0x2d2c17e82c100ed 0x2c34341885d1906)) (q (w 0x110c17186a085fb 0x2a1c2688679082a 0x1ffc1c288270fb2 0x1a9c32f87f70f32) (w 0x247c35142e3896a 0x22bc4438679092a 0x1fac27a87b10802 0x1a9c3db885d1906)))) (q (q (q (w 0x8405d4339896a 0x1ec44f188870cf2 0x1f8c5be8a8109a2 0x21b436284b50d4e) (w 0x2ee27286bb0a56 0x1dc06584f505bd 0x86c14a827504e6 0xce443b852b0176)) (q (w 0x236c2ea82fd05c6 0x1b1427286d90d76 0x22c2298b0d126a 0x86c14a848a8177) (w 0x197c42587af0fce 0xb8e27288db096a 0xe9c5a58b2d0a95 0x5dc0e182fd80f6))) (q (q (w 0x210c04d89e31502 0x2ec15c87f5108e 0x1aec36c86c50116 0x139c27289350c16) (w 0x8fc2fd408b961a 0x112405f85c28177 0x1b2c37186ed0886 0x14ac2c584b50dca)) (q (w 0x1e643ff88010ff6 0x2aac51943398fee 0x10b21e7c6f9065e 0x12cc2bc84930196) (w 0xf3c3f6821b052a 0x13d45e789e3066a 0x12d4371885f10ca 0xf3e27286d90d76))))) (q (q (q (q (w 0x2c42a789d910b1 0x214c3db885d1286 0x80425a86ed0d96 0x2c3419c83cf05ba) (w 0xff447843398116 0x1ba457d81ad0cf2 0x197c37186bb0d8a 0x139449a82dd05d2)) (q (w 0x210c424858b096a 0x1fd43d4883f108e 0x2c3404583390572 0x4a4087883a8117) (w 0x87c10b82bf022a 0x214c17485750792 0x6b627286d90f6e 0xf400c80510bfd))) (q (q (w 0xad415985f102ee 0x18bc36f85ef043e 0x139c30582d90c06 0x20ea159c4e50db2) (w 0x27044c383690c0e 0x87c2b88407057e 0x1b7c3a585ef052e 0x93c39386030bf2)) (q (w 0x1edc42982b3035a 0x12d432f8865103a 0x139436c84e7149a 0xacc54441ad89ea) (w 0x24d436284f5035a 0x214c3db885d0ffe 0x30620d6c08b161a 0x17e4383424f8e92)))) (q (q (q (w 0x15343678568852f 0x163c2c686030bce 0xb5c1808cdd0b12 0x1fdc25a86e30d96) (w 0x1fec0d6852b0f32 0x1a246214339961a 0xce41e7c7ef1512 0x12c2f443398116)) (q (w 0xa5e3ae8296885b 0x2d02245c5f90e45 0x13d431485130042 0x1d94249c52b1502) (w 0x7fa2a5c9270ea2 0x7fe40a8723032a 0x16242748a0d0bd9 0x12c40ff852b17da))) (q (q (w 0x1b8c365824f0a96 0x139435d88db096a 0xc0416c82db05ae 0x93e0c984ec83ff) (w 0x7fc14b854b8962 0x124c3a341ff85b6 0x212a249c7430e5e 0x83c15f81c31502)) (q (w 0x7ac03d821f1696 0x19fc4f9849f033e 0x139c30582970236 0x138c30684e50d76) (w 0x124c2a58a890532 0x2a2420a82990536 0x6b4045833903fe 0x139435d84b50cbe))))))) (q (q (q (q (q (q (w 0x15442b4408b961a 0x19d2192c32503ff 0x2fb4301840306a6 0x1b8c16c8301112e) (w 0x1eec42b8801096a 0x1aec42f84f513c6 0xa64606430189ca 0xc0419cca89082a)) (q (w 0x2a044f18021064a 0x215c3dd8bcf09ea 0x1aec362808b10be 0x139449a865f0d96) (w 0x22e0d68b0d096a 0x16242f28a0d09d1 0x199443f860917da 0x6b629583090cc6))) (q (q (w 0x19d42968b690a25 0x41405886790b22 0x1b1c2a784f512de 0xb742bd86090d7a) (w 0x214c3db885d0ffe 0x17d40e182868603 0x10ac19a83c9125a 0x18dc03b80ef1556)) (q (w 0x259c62185530c5e 0x170c25c8afb051a 0x197c37186bb0db2 0x1b9425a84e50a56) (w 0x162c3fb87990ff6 0xa1c16e8200850f 0x22e0458b0d0602 0x195404f8217057d)))) (q (q (q (w 0xf043d842178be2 0x1fdc44a82878776 0x1fcc3fd87ff0f32 0x1a1430584b50d4e) (w 0xafe586808b09ce 0xf3c180c2d70859 0xafc3fa84b1064b 0x1ffc3fd84b50dc6)) (q (w 0xafe2918abf161a 0x156416c80dd0ec1 0x4a43d28295082a 0xdc21a9c4b50cbe) (w 0x24fc375825d11ee 0x110c2248b6b00ee 0x5c11f88950872 0x1e944048aaf0006))) (q (q (w 0x20dc1a98c6b1066 0x13c211fc1291076 0x1c6c0cac1950a16 0x202411f81e30da6) (w 0x148c55f82bf0252 0x243a11fc08b161a 0x22543f882bf9742 0xd4e3ff87f709b2)) (q (w 0xf3c16b804b1345 0x1a9c37183530fea 0x1ffc40087fb096a 0x298a025c08b161a) (w 0xd4e273868506d2 0xd4c42381950e4d 0x280c48783e500ee 0x2194303876d094e))))) (q (q (q (q (w 0x46c08a897110ba 0x43c501876286a7 0x51e24d814686e3 0x1d5c1e7c0e10ab1) (w 0xf3c3f0442d8c5a 0x1a9c15f43cf8c4a 0x14fc20542bf896a 0x101c25b828d1696)) (q (w 0xf240bc83510d42 0xe0c06580e108da 0x2eac2e38ae508ea 0xafc03b84390736) (w 0x1b8c353811b08a6 0xd4c2738693096a 0x22c11f81150096 0xa5c39542bf961a))) (q (q (w 0x210a1c1c11b0ec6 0x64c382440792c6 0xe0c2038bbf032a 0x2b141f28971161a) (w 0xf2404583e900ee 0x1a4c08a811b06e2 0x12c1a982bf09ce 0x2c34045823f022a)) (q (w 0x111c02e8378857f 0x3a407288ef0322 0xfa448784bd1056 0xcbc5198a490e52) (w 0x215c42f84d9112a 0xc8c0b980a480bb 0x243c1b4807701d3 0x174424849d08de)))) (q (q (q (w 0xafc42f87bb0ede 0x114c025811b06a6 0x4540458b0d047e 0x1fbc18d87128097) (w 0x6460798aae80bb 0x12f211fc38f14a9 0x31145b642bf8322 0xeec54781d5006e)) (q (w 0x1fd2197c7ff155e 0x2d2c389832f064a 0x1a9c40087fb0046 0x32c34284b50dc6) (w 0x182c0bb807b0be2 0xc963ff87f309ce 0x30dc1f686890fe9 0x1fdc3f7832500ee))) (q (q (w 0x1ffc2f888010ff6 0x3374128869a864b 0xc944b38a890f72 0x12c04584b50dc6) (w 0x1fec3ff87990fee 0x2645a54325961a 0x320c1b5833a8133 0x17e42618601108e)) (q (w 0x214c393833d00fa 0x1d2c41d881d0f6e 0x1a1400c80d301b2 0x1dc27385f1133a) (w 0x26641d885d0132 0x2643f587750be1 0x214c3db88651076 0xc94025808b161a)))))) (q (q (q (q (q (w 0x210c24587468133 0xd4e24487de865f 0x2ae41088b2d0b75 0x6b21b5caaf03aa) (w 0x1c743918301152a 0x20c21b8c4b50dc6 0x32c2738a4d0c72 0x245401183710ac2)) (q (w 0x1ec1b5867b10c6 0x32c273860b02ee 0x2c340458b4b0be2 0xdae02583250132) (w 0x14fc23a828d00c1 0x12d435384390f62 0xdc620c865880c3 0x71e19e81c71259))) (q (q (w 0x18d40e38815065d 0x2c34336807d0bee 0x34c27286bb04d2 0x5dc2f880d901be) (w 0x2d2c03084e70c16 0xdac03b85f10196 0x1f82030c04b0132 0xc04197436b8d02)) (q (w 0x10542f880d10dc6 0x24541b584b50cbe 0x32c25a865f0046 0x1f6c1b543798be2) (w 0x197c1bc80770dc2 0xdae273860b096a 0x293462683bb0f8d 0x26e41e4835309ce)))) (q (q (q (w 0x139c0658a4d098e 0x7c21bcc67b0be2 0x13641bc80770dc2 0x184273860b06d6) (w 0xc9404c808b161a 0x34419740618096 0x2ba21b5c5f10fce 0x180434643798bf2)) (q (w 0x10741fe838387b6 0x1f460f8c5d189a 0x20f44ce80190f76 0x105c2f884e7149a) (w 0x184045804b064a 0x17dc31a81c687b7 0x217c3dd81c780fa 0xf6c03b80d904d2))) (q (q (w 0xc9441e899d0032 0x1842f884e50d76 0x2660258099161a 0xf6e3dd88570ee5) (w 0x2643f6883d133a 0x20f44ce85f10032 0x186192804b00c2 0x17c404cc0cb0979)) (q (w 0xcec1b68a62864b 0x6e430088471906 0x2174393874b00fa 0x19d2203c8530f6e) (w 0x10f421a86cf03fe 0x1ea402486590c02 0x1eac41f884310e6 0x1b540d441ff8cf6))))) (q (q (q (q (w 0xdb433a440b8852 0xec428583a90e3e 0x326421e843509d2 0x1f41978601067a) (w 0xf2420cc1770cda 0x7fc24d86d30816 0x7fe33d850f01ca 0x71a223ca490df1)) (q (w 0x71e13488430f52 0x6420c8371065d 0x19ec06c80d302ee 0x111c0e386d30936) (w 0x1b8c365840703fe 0x1aec3498685096a 0x182c0bb801909ca 0x1dc06c80d309ce))) (q (q (w 0x71e2f888fd064a 0xfb43a684fb1091 0x1ca425e807701a6 0x17c4065885f10ae) (w 0x2c3447e81c710ca 0x71e030804b0116 0x7fe07084bd00ed 0x1c42192c0cb0fd6)) (q (w 0x1f8c1f687e10372 0x1dc06a86e11936 0x22c0308325097a 0x17c4273860b0196) (w 0xc960258b0d038e 0x32c19281ff0fd9 0x12c04581c70be2 0x854544404b80c2)))) (q (q (q (w 0x27c4ee40618fd6 0x23a432f870315e2 0x18020e3c6210c3e 0x5fe557817f002e) (w 0x1852041c0831695 0x31045278127038a 0x1fcc3ec89670dc2 0x7fe0458b0d0ff6)) (q (w 0x1fdc2a7899904d5 0x1ffc25a865f15f6 0xe0a135c7f3024e 0x132420e842308fe) (w 0x64526807d06de 0x17c4273860b02ee 0x12c3cc87f304d6 0x1c6a135c4170116))) (q (q (w 0x64c08681110296 0x2d2a086c809157e 0x3bc08681e30a7e 0x2a24146829b0e7e) (w 0x16a416e81291076 0x436025826b05ba 0x8cc191807f0b69 0x1e643fb86b306de)) (q (w 0x48e3f98123024e 0x1acc2ae82330b69 0x36406f87990fee 0x1fec3f981230be2) (w 0x48e273860b00ee 0x20dc05280df0ec1 0x12d432f8afb0f4a 0x16a4094883b0252)))))))) (q (q (q (q (q (q (w 0x43403b812305ba 0x436025808b161a 0x321203ac47b00e9 0x1f7a091cc6b0252) (w 0x8540d0809f0b3e 0x3fc09185f10caa 0x9ac16e8af115d2 0x197c273860b082e)) (q (w 0x52e086804b096a 0x7fe3ff8afb03fd 0x1b843ef8a8b0d21 0x1dc0ff895d0246) (w 0x197c30588db0296 0x43425a84e709ca 0xe8a086c04b0baa 0x3bc3fa8c43093a))) (q (q (w 0x1ffc48784bd057e 0x17cc23a8a408247 0x15404e80df08de 0x114c07480a506d2) (w 0x45425a86ed0cbe 0x4540918077013b 0x22c086804b0baa 0x2c343fd87990fee)) (q (w 0x1fdc03e817e8247 0x13ec389414b8f32 0x30dc06c814b0fea 0x5dc06584bd00ee) (w 0x1a9c30581230be2 0x23f402584b509ce 0x2c343ff810d0116 0x1db425083968247)))) (q (q (q (w 0x186c14d8a888297 0x243c077814b057e 0x52e08a83e9097a 0x32640b984d50675) (w 0x12d43538163068a 0x214c27386930c16 0xf24423885d0f6e 0x114c33d8845109e)) (q (w 0x52c03b8125022a 0x5fe2ea82dd0236 0x1274237836901d1 0x1edc42e876d02fe) (w 0x52c03b811508a6 0x3a62ea82dd0236 0x19b405281631085 0x20fa0b1c4e50d76))) (q (q (w 0x17fc5a5862f0a7e 0x19b40b180cb01be 0xa6414684e50d76 0x49422982dd1512) (w 0x52c07480770242 0x58e16e85d50236 0x5fe28285030bb5 0x29449c849d0d6d)) (q (w 0x139435d866d08a6 0x7fc06f80ba83ff 0x1b1427286bb0cda 0x5fc5448299126a) (w 0x58c16e84b50dda 0x46c0a5807701d2 0x43404585d5161a 0x3a6025812305ba))))) (q (q (q (q (w 0xaf4108867b07f1 0x2640ad414b91d2 0x52e16e814b0c42 0x364121817f117d) (w 0x2a242f886550dda 0x3a40a58077096a 0x2c34134812305ba 0x3a6086804b0116)) (q (w 0x12cc22e80a31185 0x175426081490247 0x52e06587d90f32 0xcd432f86b90e49) (w 0x12744928867082a 0x269c27987350296 0xfa448d84bd121e 0x114c02585d5161a))) (q (q (w 0x1f643ff808b021a 0x52e08a80e912ce 0x2a2425980a30bf9 0x22c0a5807701c2) (w 0x259c3ec87990fee 0x2642f880a381d2 0x1da04cc10d0116 0x1f64051809909c2)) (q (w 0x19ec48d409981d2 0x52e07080a48147 0x114c3db885d0fd6 0x2c3407480a300ee) (w 0x5e20b1c08b021a 0x13541e4885906a2 0x2b9423a817308da 0xf3c4828bab0736)))) (q (q (q (w 0x58c51a87951516 0x45408d8125085a 0x1a4c30586a70cbe 0x12d4376817f09ce) (w 0x26416e80a300ee 0x22c025810d01d2 0xa644fa40a3961a 0x18410a86550be2)) (q (w 0x2a24376817f0146 0x3a404c82dd096a 0x3e2025c08b0096 0xa1414482290396) (w 0x2c7c06f82ae80c3 0x182c18e833d07a6 0x139c52686930d0a 0x88458687dd0117))) (q (q (w 0x53c0c4883f0f52 0x12c570804b0016 0x217458f883a8133 0x1fcc16e84dc8147) (w 0x10f421a8889163e 0x13341c885230146 0x53c0be816d157e 0x12d437681890302)) (q (w 0x1b642f084e70d26 0xeb2051c00b09ca 0xc74129840102e2 0xcf453e8b1f07a6) (w 0x53c3db885d1076 0x139c52686930c16 0x2c27286d90bc2 0x4362c18c5281d3)))))) (q (q (q (q (q (w 0x60439188150ed2 0x58e586804b0132 0x2fb421e8435017d 0x17e441e858b0dca) (w 0x22c404871b0e7e 0x6140a7866d02c6 0x12d437686e30d96 0x139436c85e10d76)) (q (w 0x26405180e90016 0x271a04ccb0d0096 0x1fc03e875f087a 0x53c211832302e2) (w 0x13241b786230016 0x28e005814f067a 0x62441f87a915c2 0x2fe2738a4d0d0a))) (q (q (w 0x1f720b1c55118e9 0x78c1108b0d017e 0x53a05fc04b0312 0x2b4a0bcc00b0a62) (w 0x23c20ffc2990b2e 0x120c23f81ff0a62 0xb7438182110dee 0x217c37186ed0c1a)) (q (w 0xcbc44484b509c6 0x212c3d78815106e 0x2c0a787fb10ba 0x2640c48185161a) (w 0x29d41d440998096 0x7fe19e84230646 0x12c05f87170a31 0xc8c22d8420842b)))) (q (q (q (w 0x53c0b6816f067a 0x2c27386930132 0x19b4051416f8096 0x1aec2738a4d0d0a) (w 0x8a6005814f09ca 0x1c4c39b85f91001 0x5f41c842338fde 0x293434280a28487)) (q (w 0x139435d886d09ce 0x1464295824310ae 0x8540b782288147 0x94e586804b0132) (w 0x94c28285cb02fd 0x12d437686e30146 0x2fc04c821502de 0x100404940a38096))) (q (q (w 0x5e451588cf106a 0x24e29584b50d96 0x1c6c39f85f9107a 0x20ec40487a51066) (w 0x6140c080a30fe6 0x26405f804b0312 0x2c4b1814e8133 0x2fe0b186748147)) (q (w 0x60405180930f41 0x1ea411087dd08a6 0xae2051c189107e 0x139435d89e30312) (w 0x2c0a787dd067a 0xdc4ff8bc282c7 0x270c2348137048e 0x5ec210807b0792))))) (q (q (q (w 0x139c349860b02fa 0x53c19e88bb031e 0x5be14f89190016 0x10d436783730c01) (w 0x36426983230cb2 0x58c0b7817101be 0x53c19e89e309e6 0x1a4c34284b50dc6)) (q (w 0x2c27286bb09ce 0x20fc3d482210fba 0x51c58687f50146 0x26402581890302) (w 0x24a051c04b0f42 0x20fc3d487dd0302 0x1fd411080a30312 0x12c58684530312))) (q (q (w 0xec418840938132 0x1ff2051c17109a6 0x205408641638062 0x24c086c1630e46) (w 0x5be58680990096 0xf241888a7f08d1 0xcf4051849d0842 0x1a14005814f02fa)) (q (w 0x58c0b784e70d26 0x12e04c804b0126 0x1f2a049c2590e35 0x20fc41887e10eea) (w 0x125204cc7f50f52 0x12a2051c6a30702 0x2a4c400416f9576 0xbcc7f302e3))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,1761313),(6,98967590600843),(8,98967590600851),(10,80274013634694),(17,121510666362994),(18,102814068252702),(20,1017933376915390550),(21,842273745229897842),(22,14429577351),(23,14362787926),(24,13087506465),(25,74961887160650264221007992),(30,6577274922),(33,9335065917876289609761),(34,532377692287401794223515795600),(35,554647918240342955445009350790),(37,16644522015),(41,1414163272303001611),(44,1139534413333717165),(45,4612122917622981591066),(46,123707541659706),(47,1116976276444995614),(48,6789226074075735179378),(50,846779546564911218),(51,842273196212314227),(53,6510313504),(56,7859263322892843270280),(57,842274847090614411),(58,64984374927203939310100506),(59,14362820694),(65,9731956871),(66,1121514516997619865),(67,117659959230615),(68,1121499123834839191),(69,299616249924855636294883360799),(70,75263565208732507506360435),(72,15089702383366273490966),(73,119856431759430),(74,63228830932999),(76,67707889516604963839803423),(77,503678055741802486423447600333748533714971),(78,36390151968093990966207137663171158043),(81,8275530156739506932701269070151694),(82,282281462117727544507394940950),(83,24294293539),(84,1139547609687883890),(85,93695994163116321102151711),(88,1842040973782433824),(92,1012735900725291188674200068119),(93,30225322440372301496279046),(94,129361814477344714772398103),(95,123324010872759769119752264),(96,12550774955),(97,846779545558401138),(98,6490618686566638053016127802703897),(99,954879131560116373),(102,15089589791725851959306),(103,68613440133636077340803186),(106,117659959230487),(114,1117019163707097185),(115,69521278376613707965841523),(116,5030607102133806214299579775705114),(118,9335174024612539809906),(123,8276094658304262991257186722897949),(124,98968060395688),(125,183624952004622),(128,10470162465),(129,1121522765482574008),(130,8389558332),(132,569518308734706944346763288598),(133,562982392705581081),(134,1035951624051015713),(135,1139534415481421978),(137,9187239745015581409416),(139,15089589791726120427526),(140,1008859648750780446),(143,114861309292490270379581538),(145,14954991471003223751557439553217454102),(149,123709487775768),(151,1139540460647653546),(159,66499000721085074328666226),(161,64986515114354248252702858),(162,123709756563642),(163,1139532216457232412),(165,282281462117727556052401258527),(166,1135043456009134108),(167,14362001441),(168,68010120953423849584844822),(169,68725986557981),(171,139099764596797),(172,7896026202250874249246),(173,1288047087694594070),(175,121508719665298),(176,1121520566727778418),(177,123709756244001),(178,2535548817784198423390265721225241),(179,8486484176280622923806),(181,2535583481012140433784463245754400),(183,827489),(184,76169189261416254962876448),(186,1288047087694561294),(187,1288047087694594062),(188,76170370253860637745037344),(191,208915598712892),(193,67705601940171652054917151),(195,436899197472727065),(197,1441218405171699737),(199,15033630753),(200,8486470648441726771297),(202,1013426477411311761),(210,873790146729820294),(211,94018043199622),(212,873796743799586950),(213,623996740358795194363834056818),(214,626465670072868126606024441888),(215,873791246241448070),(216,873793445264703622),(217,873797843311214726),(220,1139534415480955025),(221,38219848589212484037817934551774920735),(222,123709756252305),(223,157240565883023),(224,107214464712872),(227,47688589932264868859357303582451032087),(228,16617317556462402553823372480595804178),(231,842273747042017394),(232,136349642858526),(233,12282290311),(234,824254950284402785),(235,104575662479396918909943823),(236,940939013525403965817992208413),(237,102816619323506),(238,5111635216467800335646038409986182),(239,8338910223695779127410),(240,2332732150294759442171190384525343),(241,8265123232001669980187),(242,139104932823154),(246,1135043458021924919),(247,163831125205002),(248,1117015867252981814),(249,247617327592114009810460401698),(250,9150404769024338821150),(251,614087780800692631159679533176),(252,7674750837912398561415),(253,102266125508746),(254,37782621648639761320222746),(255,471006293176738658361255792367775695233050),(256,68727597850684),(257,7674696810110234247304),(258,136354274082849),(259,63228898762790),(260,32705024531995672066387162856371765845299558613023),(267,284756434395002848873172688922),(268,2028387053913787259697558139781126),(270,8302030246898474434674),(272,136354475212833),(273,8486511143451823439910),(275,968375087236817043),(276,569488991877797958163030597658),(278,102816485367922),(280,102816619585650),(281,1013412179061719064),(282,102816350888050),(283,9335043395481851289746),(284,1666466566462398514),(285,819754100241612915),(286,837768498751094899),(287,1139544862049927371),(289,139103321694241),(292,921139219441970303187357958226),(293,11437526309087281037343),(294,2028481148540296019733353320390682),(295,123709823361177),(298,123709890822174),(300,6107562054),(301,1121496924475826326),(302,118211795402866),(303,815239503753166984),(304,13651108582383788711955),(305,7626493056676983223133020365422626),(310,8080619713534993096718),(312,767553655654936990042514931746),(314,544988887064698912),(318,990912328303599755),(320,282280555275775397087943393303),(323,479173073694522140766168832427823345164315),(331,1139534411253096476),(334,9150125523854927757336),(335,15033663521),(340,1121498023584948377),(342,13208985775934041415710),(343,3858483556694910338239653052797115670122872838),(345,20605468108575070027424302522882588703),(347,14351814606019314769930),(348,1035951067315855456),(349,139102919352506),(352,614053019903328714220867158047),(361,3925385788800913608120100188958981182145683479),(367,7505377983404543734616880419979314),(368,27506087995559712257204246),(369,69519949787682791498407968),(372,63779392733266),(373,37480390031619712922959900),(379,1139514620849135755),(380,9039940543890756362327),(381,7932937721842857205875),(382,1630394331150475279),(384,13873091075089707622461),(385,4243016879569996300310),(389,995415378645115026),(390,76473745555579432731214018),(391,2332724718724998253256490438705158),(393,53332220125216),(396,107214867447922),(397,123708078530705),(399,8389353514),(401,56630687907854),(405,9298140915523843317790),(408,13873068562593222656030),(409,116561924391106),(411,563013181447528479),(412,792318198838305770630285623302),(413,15052993577442018517068),(417,100957333674372041076719688),(418,1585335794821341216),(420,62870083174197565844455560),(421,126458200129735),(422,126457260597382),(425,12766128783786837983258),(426,5801393134317497750423480742182943),(428,2089335806806019396045530659438602),(434,986406528108871734),(435,517967839459205205),(437,5132019140781561217757394120204314),(442,1558295504352436235),(443,102265050841121),(444,76473708689102436239024185),(445,13691871370),(447,76473745587108477003858034),(449,282276323961615239049438642182),(450,1035930176594927674),(451,309514329630138465305336471574),(454,15385719584432805347354),(456,139103321718941),(458,52896887902251792209158279),(459,9298276032315267891314),(460,139104597016748),(461,544988887064903712),(462,10551785325185745502233),(463,123707272380444),(466,2535548817783977003903041044471830),(469,183623811153934),(471,183623408467982),(475,7018421890459121506004899593445402),(478,1012721392360838498943123038222),(480,3724613747799689189566023328769605180508594203),(482,136905573720217),(485,55009703870673182154547225),(486,123157516845110),(489,104584702257691367991140371),(492,12470404365078758055954),(493,623959258677203228325073510406),(494,37783359595000189130391584),(496,118211795902578),(497,71946777681972486200700469567958466566),(498,120410819158130),(500,120410953375858),(502,307045703955139225257006260256),(503,120410684416114),(504,8486484175187554664563),(505,14430027799),(506,981901281160552563),(507,981901281160478835),(508,1017933926738837618),(509,139104931954781),(514,12214255649),(516,4206308054402073018419),(517,559615396757690455727971287154),(519,37783359595000189063282720),(521,1035951623783448776),(522,1441218405239021600),(525,5111721853529801693698286405566496),(526,409868250168680467),(527,48384350765078),(528,1540278906820018198),(529,1558295504352788506),(530,121510397894811),(531,76170591317561293775790112),(532,124258908258418),(536,1135009922716500082),(544,138545445077022),(546,15052993577442018426905),(551,126458267345010),(552,297135835857889432578000748568),(554,71284962740797043295105425112717058071),(555,2028471242300489109506482273075206),(556,212942008510136900825406062598),(558,17594266599438),(559,950359589014364275),(560,53332488683552),(561,126458267320529),(562,990912328974688403),(568,842266599142613106),(574,53332421509149),(576,123709823328401),(578,5755947167478973161532),(580,190221619183642),(582,1558308699096408090),(583,1441255792728006688),(584,100617260679225),(593,1139532216458084546),(594,995415927595483293),(596,24696889441),(597,1116992773347049504),(598,108208011476517646498685018),(599,10551803340134145040406),(601,30790016974870),(602,413),(605,968389380820852888),(606,120410952876146),(607,623989486545600564960034553917),(610,56631359135831),(612,190221686366234),(613,29319845686869884500394006),(615,9150621008329054101591),(616,1585333595798052896),(619,227),(623,203417369329699),(625,432),(626,420),(627,428),(629,9298167905234561794078),(631,66526963752992),(635,194621209362531),(636,139104932905173),(637,1013430325701976209),(638,9187320822454533054599),(643,1013424278791012509),(644,11409866894),(645,1013426478418247825),(646,842273747646120104),(647,1017933924591100018),(648,6899906535768945041562),(651,104576326557677776622018591),(652,1277985),(654,41210733120681299079371574772901339158),(655,1121499123901980838),(656,9334894774494520754291),(657,9298140900131283918875),(658,8523382168583935721586),(659,76170591763471540606828700),(663,76473708666594335116320883),(665,4427691511731091570722),(666,5030607070395666391524850301919254),(667,55497297305167872291720336900775731223),(669,136355080093896),(670,128108541313192),(672,6936818044912748806259),(673,114859759901061978576609312),(675,1035947768781045802),(682,58639839069354977142194310),(683,1067465274423689331),(685,15906472108),(686,1288079523354763275),(687,138553901031526),(688,1013430876666085521),(691,1139531665628430507),(693,9335169497371130560627),(694,139104597278893),(695,309521281802277600145097261090),(699,71281879755113748282453045741604823063),(701,424),(702,134704335839346),(703,134155586912370),(704,134155586650226),(706,8043591158639566749851),(707,12766128769493857951774),(714,98967590625448),(716,1504258905356886023),(717,13724918087124272185396),(718,986399382491603098),(719,47521746761528195163645904610094415890),(720,139104933027954),(721,136905641074802),(722,123624987840963526472687634),(723,139104664330354),(724,6751778579393078878234),(725,109417084870088157240754250),(726,139104932823221),(728,9335169497370795016307),(729,1135033560404377661),(731,1135043461982617780),(735,9298276029017134923869),(736,626472923849592661209804882034),(738,1013431426891710658),(745,7896026202246511779890),(747,1008909132612509726),(748,16617195862012035563948715911994892294),(750,8302016733896340799603),(752,1666451723256750181),(753,9335174019113773670569),(759,921139219441970303187357696050),(760,17594266632214),(761,1751918947952836614),(762,13651153631026661179442),(764,1139534413803233425),(768,1841990940500246534),(769,224856839192610),(770,563003285909766176),(773,3514655),(774,3547451),(775,916151800548384049514618216498),(776,18438295717155610491609113),(777,16617317571327356276573836875424522250),(780,12766128746953533800474),(781,118207701319704),(782,916151800548384033569820262430),(785,183624683593798),(786,1117015865104793657),(787,3547423),(789,3187015),(790,1116992773615460380),(792,139104932528242),(793,3186987),(796,12766115255396373848095),(797,10201727009),(798,1013430326775996573),(799,261232419095527430),(800,1135044009322422387),(801,12322861938232738897934),(802,8080516178031825715357),(803,116010826260627),(804,886430054754149599769168601191),(805,68726725247035),(806,1135030266030686301),(807,3547447),(808,1121514518809747640),(809,139104932561077),(810,32989308665882),(811,129361814882669232803545114),(812,931034281038656337069283672151),(813,11409670183),(814,80273610948638),(816,76171514150199426742018163),(819,1630366293939675178),(820,3547457),(822,196828017123363),(823,1035908187906162790),(824,16617317561419300461217300369379508230),(825,139103053250593),(826,1837523629186318408),(827,1116972981198831736),(828,199018182058061),(829,1884387),(830,11807051193449007480864),(834,3514703),(835,2951812335760220307470),(841,3514711),(842,139102986346675),(843,1072090532096617398152890499104),(844,563000537063768124),(846,29319845736435871566487583),(847,53332220182560),(848,307039356319764441765379637276),(850,8264825944945488822298),(852,228704928890912),(853,9731956875),(854,6863017558368448749683),(855,3514721),(856,136355885244595),(857,56630956449872),(861,3449191),(862,3481959),(863,8389460048),(864,63228831383590),(865,199019993841706),(866,3416427),(867,3481963),(868,75264635327069211141005426),(870,1666395090958565426),(872,101167352135815),(873,139103322153074),(874,120960977617035),(875,3416435),(876,3449203),(878,7416487435122425118868),(880,10551929453568162258970),(883,98967590600871),(885,1747451636638908488),(887,6899915544067912818842),(888,3357699279667662995487),(889,14020660505386112466973),(892,6510280736),(893,123157785034785),(894,1630371792303218779),(895,1139547607003398258),(896,130306826453197),(897,11585118278274758623263),(901,113648325319807451179450398),(902,1013416579524960401),(903,30225174866419711819833354),(906,111834124798475051578310686),(912,37782289436121743336136726),(920,69521167565563016778768481),(921,846779546565034098),(922,1035948325248606362),(924,15033565265),(930,76471457997163812218822770),(932,1013393482733314071),(937,10470228001),(938,136905573933257),(941,8486511163792654278743),(943,56630755123222),(947,9335043393282626437235),(949,139103322202307),(953,247605841542210358849799577606),(957,1612355194770481239),(963,13087473697),(965,15436800195),(968,8389558364),(969,15033983009),(971,819735405792378934),(973,837749804301860922),(975,8389410858),(976,138553498501153),(977,68009235509762744936005686),(979,34759827313132031034253338),(981,1008886590141939808),(982,1139513521673158810),(984,193520556802080),(985,963870379506655255),(986,63228831416362),(988,66527366414392),(990,1135006073687965820),(991,136354072559691),(992,9003029041347177382002),(993,9150021957557917319198),(994,1288047087694594059),(996,6751778579393078878237),(997,30225322453883100445532182),(998,1396207697397170198),(999,1842040973782655010),(1000,136904767873081),(1001,66524480462880),(1002,101711335620639),(1003,14315123814493904920665),(1006,126458870415393),(1010,247614305093047990154204168202),(1012,2028466291749516082549440699817994),(1020,6863017558367844589683),(1025,1441184320109928477),(1027,29319845736439718850330655),(1030,76471457997162163891142791),(1032,1441184320109936669),(1033,51509958133631061579194127011230662666),(1035,116004315774998),(1036,1116976276981882910),(1037,7158178972145177116786),(1042,563003285909757984),(1046,1135044010866016371),(1050,247617025508246573941046968348),(1052,1017928977057505394),(1056,15089702383366206349318),(1062,7626495532557135603380718192197666),(1064,842273746773524594),(1066,14942425704640249831496),(1068,15053106169082507141192),(1069,9335169523761758765171),(1072,981902930495455347),(1075,120410953269362),(1076,124259646742642),(1077,124255217016946),(1078,196819561537571),(1079,544992186270933048),(1080,436899196801646618),(1081,1117019166458323040),(1082,9150621011629736509529),(1084,10551947470165694996502),(1085,4543802033941806988861276536332384),(1086,968376736504135827),(1088,15052993577442286829597),(1089,30226724577590380878643229),(1090,20605062415814132859450301927041261596),(1091,199018181779467),(1092,8486484160886587252763),(1093,9298167922280885215325),(1094,11807033199946923212832),(1095,123709823754443),(1096,124259109585010),(1097,517946946456313882),(1100,7158178969948368552070),(1101,563016480787800152),(1102,86446239720617418101612566),(1103,708171223601909577270332014624),(1104,8117553798412569772147),(1105,8117553798412569755763),(1106,950361788171845811),(1107,100617260548153),(1108,990912328974811250),(1109,1022419930287661190),(1110,846779546565165170),(1111,265742616732360733),(1112,544988887131815968),(1113,38219848678374393074402543262893342751),(1114,101167352135703),(1115,409860003831472150),(1116,10551947470165694996494),(1117,15033565217),(1118,981902930294153331),(1120,1396182408629731366),(1121,222846737750271085600548470799),(1122,118209782112370),(1123,118211527385238),(1124,10551785325735635435527),(1125,24294154275),(1126,1008859095236821014),(1128,1139513522008596634),(1129,963850593868234838),(1130,32989040082969),(1131,6752269527285920596103),(1132,3481935),(1133,3449143),(1134,50032745693198),(1135,66192267688615845080326166),(1136,707150362641645626),(1137,12550758539),(1138,138553565610017),(1139,139103322202272),(1140,3416379),(1141,8264992611671437213754),(1142,563013731270483994),(1143,1134987379708313724),(1145,986399381619105906),(1146,9335065914029274144883),(1147,118210990121095),(1148,76472675608380615521681522),(1149,14765744323),(1151,8782565635006407011434389515264029),(1152,66193153172863779785138198),(1153,103371644061227075059826710),(1155,37782621648672199597858850),(1156,3416445),(1157,465525387689586834457206067663668479442959),(1158,56524034345510701504708722),(1159,990912328974418034),(1160,120410953146515),(1161,247613398103517339262421909510),(1162,14430003350),(1163,1139547610090455154),(1165,8338914727845095194738),(1166,3416411),(1168,64078972100324597892792456),(1169,1017933926738862194),(1170,138550948626493),(1171,1035930179346415677),(1172,6863013045421294633075),(1173,12766281925968196763674),(1174,1612355193964904486),(1175,9335174021861613166706),(1176,1035891693687554078),(1177,8265123215508995563547),(1178,416),(1179,9297978734809966936118),(1180,1035930179346415643),(1181,8338914727844826472562),(1182,842274297670213779),(1184,1116992767172804638),(1185,208915598639164),(1186,1657391190574424144),(1187,138553498378336),(1188,16711614581),(1189,1103501769634365555),(1190,445884951620042758),(1191,1135043453391888414),(1192,76473708738656327737770163),(1193,563000537063587866),(1194,12618036865013211652127),(1195,96723363547905143943430176),(1196,208915598835804),(1197,199019994038346),(1199,9298280535914895179891),(1200,76171477238698530349047922),(1201,5132004293053961553195337808863259),(1202,986406529451647123),(1204,85771570913311),(1205,1121520564580032626),(1206,104580348519858392619737114),(1207,8389361724),(1209,10551929453568162258958),(1210,109411402646821840518987782),(1211,1135043458090066034),(1212,119857236893723),(1213,1135044010866090099),(1214,121510196109427),(1215,9298001285247925452954),(1216,986391134678147211),(1217,58639839069350577686233202),(1218,1098984973653106802),(1220,136905574105288),(1221,9298276030114096889970),(1223,120410952753266),(1225,1099002568590942322),(1226,15101173920),(1227,842273747041992818),(1228,450391852064268298),(1229,819734302857355287),(1230,409860003831472142),(1233,1139544861244612796),(1234,1099002566443196530),(1235,120410617782426),(1236,851278746333962378),(1237,10551929440923711389721),(1238,842274297670320242),(1243,6174761042),(1245,1441220603993653277),(1246,15101239453),(1250,1504320483108716558),(1251,2028466291749516060052333485178886),(1252,1585320401255899168),(1254,8707705472140105195665),(1257,1121520564311597170),(1258,1139534962821079154),(1259,9187491975184768041105),(1260,1657384043413250121),(1261,64987585052536518210691208),(1263,8338910223695174844530),(1265,1612355193965133894),(1266,1396217593001820182),(1268,202317388120161),(1269,990912327095312498),(1271,64986625821844686924595315),(1272,1049465171444301974),(1276,136904634441842),(1278,1139547609620979900),(1280,7785363769252576936051),(1281,1139531116342124698),(1282,623996740100554288130782445682),(1283,851280397144834163),(1285,126458267320520),(1288,14430126215),(1289,37782510941182860168790047),(1290,8080637759277235257459),(1291,7674606722724322705543),(1292,14429634643),(1293,123708548259985),(1294,76472860111864444965453939),(1295,76473745587107379573063794),(1297,86441553801710807428620317),(1299,15906644173),(1300,17044175241230),(1303,1139547610090717298),(1304,1103481976277581939),(1309,136902688047273),(1310,6899902032168378056819),(1311,1139531115805499549),(1312,960756330244797695202607513632),(1314,123313975794438577060413468),(1317,1017931725836279922),(1318,3514715),(1319,11437373169657520209951),(1320,1139531114798792861),(1322,139104597278924),(1324,1135043461982617789),(1326,1103484175300837491),(1328,109417084870088164153122912),(1331,68725583880218),(1333,986406526230020210),(1334,1558314196654088221),(1335,63229167198250),(1336,120409073836179),(1340,1711436585998639196),(1341,58639802162356030840946826),(1344,1612355194770481190),(1346,12765664862997775466522),(1347,1008908577018429472),(1348,4026990624),(1349,123707273224246),(1350,7896026202248860622902),(1352,68723436617760),(1353,563003285842821152),(1357,1666466560019808338),(1359,1013430876397346969),(1362,68727195099178),(1363,139103321694353),(1364,1597526),(1365,118210789040281),(1367,1035928528602734689),(1371,15906463915),(1372,968374537145409671),(1374,113648177664786774172270688),(1375,981886983817388059),(1378,12618117929806504124441),(1383,139103322202320),(1386,47834259308566),(1389,1657463208317558814),(1392,123159932780577),(1395,12618090908207934595091),(1396,136351656902713),(1398,57128644878783260614418486),(1400,1441220604195176480),(1410,1441184319908610073),(1411,102816485294234),(1413,1139531114798727325),(1414,231),(1415,139104932503705),(1418,103366643761299),(1419,102266997989527),(1420,9335038907827223019674),(1423,12618090917005437362198),(1424,873796744135131270),(1430,96218408665131),(1432,183624549400590),(1433,63779392602162),(1434,53332488618016),(1437,11437499272096421175334),(1441,136904768413849),(1442,24294015011),(1445,174),(1450,98967590600734),(1451,824256600088977543),(1452,12765664862997775343647),(1453,100063678767134),(1454,995415378779332754),(1455,139104597016747),(1456,15906472107),(1462,183624549400646),(1464,6826115058623392628870),(1465,12415631392),(1466,120410617364618),(1468,9298172442926768193692),(1470,1035927977571672118),(1471,51989713904173907562283144),(1472,1139513522210095274),(1473,15100805213),(1475,788210208870621214),(1476,788223404419457159),(1477,788223404620783751),(1479,9187239741167089385617),(1483,1139547610761617589),(1484,14630346782),(1487,9335169514965061697715),(1488,193528878342176),(1489,1117015863091470423),(1490,1117015867252736089),(1492,126449676247070),(1493,12987052816778924843040),(1494,14295900304),(1496,128108541436114),(1501,226505905602592),(1503,123709756276893),(1505,120960977617100),(1509,1135033558256771143),(1510,1035946125218201734),(1512,1116991675178483832),(1514,981870491076845706),(1516,968375087236792473),(1518,1139540463198101692),(1524,6715263409007521685530),(1525,9150404784419448447030),(1529,990912328102273181),(1530,208915598639133),(1537,101167351849095),(1538,136903225057464),(1539,13208985775941825642526),(1540,968374535332282392),(1543,968389379008577566),(1544,120410617364555),(1548,11437499272096421175318),(1549,76170222544830296958304288),(1550,1139513522210095258),(1552,810742502202212376),(1553,846779546028318867),(1556,2028466291749516060052333485350927),(1558,123159932829771),(1560,1008905284121591904),(1561,85768014356507),(1563,963872585039691799),(1564,963870386016215063),(1565,1035926881885814886),(1568,11437373169657520111647),(1571,1441184869798633497),(1573,7932973744041330139274),(1574,1558295504352665631),(1575,7158165463545855164550),(1580,12282306727),(1582,138553095848011),(1583,6863017558368784269427),(1586,1135030266030194730),(1589,8043618185727237677083),(1598,136351656124446),(1599,13873068562588792979486),(1601,1117015860943978528),(1607,9298167939319422255134),(1608,16712007737),(1612,1540287703315832914),(1613,1035927976699158551),(1614,9150553435097082044446),(1616,1139514622124163105),(1620,8043744286519219970071),(1625,119857237680263),(1640,111829881506892948957519927),(1644,1558298803491299357),(1648,837755302261809179),(1649,981883686357368922),(1651,139104932520117),(1666,7158178974346951868550),(1673,968376736571383955),(1674,1504258906900848654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575824 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da0bdc07f1191 0xa8411341859432 0x89e26d8542842b 0x1ec41c386af0179) (w 0x91e16e847b0776 0xd0420e855d0be5 0x2cd41b7860b0fae 0xeec273869f04b2)) (q (w 0x94e3fb87990ff6 0xd3c1a684f910c1 0x2934065863884d7 0x94c15ec4e7116e) (w 0xcec37c42bf961a 0x14400c80d90c02 0x145c45b899d10e2 0x178426f82530252))) (q (q (w 0x139c2728a4d0db2 0x2c3415f807707a2 0x20f413586a084a7 0x14a43e8426b9066) (w 0xb7435f810515e2 0x22cc0a4826a857f 0x822135c04b05f6 0x9ac188c077086e)) (q (w 0x2d2c27a8679057e 0x1a1434986bb0d8a 0x24d432f86a70802 0x1a7c59a84e709ca) (w 0x1fcc41b83bb096a 0x94e0258b0d04a6 0x139c45b85770df1 0x284c42b87bb0776)))) (q (q (q (w 0x5c2135c80708f2 0x1acc03b802303ca 0x167a0b8c7fb0776 0x1be420e860b0ce2) (w 0x1f403f84e7116e 0xeec34e868708f2 0x4a462e88570f76 0x9a40f28247082e)) (q (w 0x91e01181710252 0x201c23a81e504d5 0x2c340b8824700ee 0x20f20b8c2530096) (w 0x16e401181e5081e 0x12c3d288330fe6 0x10dc2d28880848f 0x103c06c88850d0a))) (q (q (w 0xcf427386f9166a 0xeec12380770212 0x1fcc41b87a51066 0x12c2dc825302e2) (w 0x6146264171961a 0x233452680cb12da 0x78c41887f509ce 0x23a42048702830b)) (q (w 0x21e439082e10c42 0x2841c1424784d2 0x1574526807f189a 0x32c0e386571172) (w 0xb744a9847f048e 0x1ea413481e51092 0x20c40118417107e 0xed44e341c7985a))))) (q (q (q (q (w 0x1f43f442538772 0xcf419186b30de2 0x30b40c281c700ee 0x1ea441f883103c6) (w 0x12c0b887f51086 0xd3c1f84171961a 0x616215845109f2 0x17c403b80cb01a2)) (q (w 0x1ec4370840102f2 0x2a1c1dd82871392 0x1fdc3cc87f30fb2 0x182c25a86a70b72) (w 0x20020bcc4e70d0a 0xeec5498b3507f6 0xf6c3f641c78fe6 0x22dc4ce805b0032))) (q (q (w 0x7941aa405b8252 0x201c27384750c16 0x1da0f1c0771426 0x182c09483b7057a) (w 0xb7a135c4e7149a 0x32a407084510a5a 0x13d420086790196 0x2cd410d87cb01a2)) (q (w 0x20cc1dd87df0d3e 0x5e413588370f4a 0x24d435d86d90d8a 0x2c3402585b909ca) (w 0x170402d417982e2 0x78c0e3867b0046 0x170441e405b838e 0x1f2c20784751952)))) (q (q (q (w 0x20cc1dd87df166a 0x5e40e3805b0f4a 0x2c3402585b90cf6 0x16e0b8809902e2) (w 0x282a04cc2bb01d9 0x5cc2d4417187be 0x212c42f82dd074a 0x5e627286bb0cda)) (q (w 0x18020e3c33b03c1 0x17c403f845704c2 0x19e422280cd02ea 0x1cdc024844b070a) (w 0x244417d808d0f36 0x1a7c59a87990fee 0x1b64273860b0776 0x1aec362831109ca))) (q (q (w 0x100435386850d26 0x139c27289351696 0xeec59a869f096a 0x83a0f0c04b0ff6) (w 0x5a403482f70396 0x1a609b806d08de 0x2fa036c2a50d59 0x2c1422586030a66)) (q (w 0x1ec4200808d0e8e 0x16e442587af0df2 0x1b2c353865f1222 0xad436640bf896a) (w 0x27bc1e4828d1512 0x11740bb80cb0856 0x139436c84e70c16 0x12d43538ba0826f)))))) (q (q (q (q (q (w 0x1a6063806882d3 0xf242c484f505d1 0x31e00686d50ada 0x31c0d381a5041d) (w 0x339c09b807b02d2 0x2c340f080bf1222 0x12c03682fb00b6 0x32c1dd89c4818f)) (q (w 0x4de273868508ba 0x1d3433880910889 0x13d415f86790f76 0xeec37c84a9011a) (w 0x1ac25a86cb0cbe 0x31c09b807f00fa 0x2fc49a86c51222 0x12c02d8b0d03c2))) (q (q (w 0x190c22e406b9696 0x14f2046c4e70d0a 0x13e42e888a1064e 0x11d4153808d02f2) (w 0x1a9c37c87b10eb6 0x3dc44240bf896a 0x1b2c35383bb0952 0x71a063c33d096a)) (q (w 0x31c16e834502fe 0x23403f807d0c02 0x1bb4353833d15ce 0x31e2738693096a) (w 0x31c5a5806d017d 0x1dc27286bb0cda 0x114c02581e100d6 0xa12035cb0d00b6)))) (q (q (q (w 0x15e410882b516e6 0x5dc065842b0792 0x1b64273860b08ba 0x31c55440bf89ca) (w 0x1ac40a87ef0f3a 0x1ae586805b08a6 0x102a09bc67b145d 0x132c23a8169931e)) (q (w 0x2c5c32841c787d2 0x1304252867b07f2 0x113c23684bd134e 0x71a09bc3e9026e) (w 0xfa421580cb0776 0x231409b867b022a 0x16c586806b0096 0x11d433d8168826f))) (q (q (w 0xcea0b4c3e90f62 0x36631180d90b4a 0xcf405282d30df1 0x1a9c3fb87fb0776) (w 0x19b42738685096a 0x2920e3c4e50d76 0x7940bc833d01b2 0x1be43d884a908ea)) (q (w 0x19b40e3808d0776 0x1a1435d813700ee 0x139c27286a70d96 0x1ac5868453096a) (w 0x2092035c04b00b6 0x23ec15d88ef08ea 0x2400780130fde 0x1722035c05b00d6))))) (q (q (q (q (w 0xfa42d0808d9762 0x27f40a3806881b3 0xb5c16d80470856 0x16a403780850196) (w 0x26c618823d119a 0x244427286d919ce 0x2fc38e807b00da 0x2d2c17d887b0572)) (q (w 0x1fd402d89350d8a 0x11e035804b161a 0x2bc42ed828d1291 0x11c424894705ba) (w 0x1fd425a86ed0cbe 0x16a2023c04b00d6 0x17544b182b90566 0x1ea4421883f0b72))) (q (q (w 0xd9c296883480d3 0x16ac4a1851306da 0xb742d4811b0572 0x1dc19e80691092) (w 0x24d435d86c5008e 0x210c25a86ed09ca 0x12c02d8453161a 0x11e035883f0fea)) (q (w 0x2c8413f80811659 0x10ac38e869701e6 0xfe42c485db0dea 0x9a433d89471326) (w 0x212416e83e9107e 0x2d2c3fa880b01b2 0x18c420d4069961a 0x2940698741054e)))) (q (q (q (w 0x2c34421806900ee 0x1fd43d4883f008e 0x114c02585b900d6 0x48c2f8404780b6) (w 0xc3c1d980f680d3 0x2b5403e890b0c02 0x1b840bd843715ce 0x6ec19e80e112e6)) (q (w 0x1fdc3cc87fb0fb2 0x1a4c30584b50d4e 0x13fc2f7406b89ce 0x48414786df0392) (w 0x1b840558a4f0122 0x139c305821b01c2 0x1be27286d911b6 0x1bc16e817f0749))) (q (q (w 0x1be25a86ed01c2 0x37c42087c50c01 0xd141d2833b15ce 0x1f8c3f681bb067a) (w 0x1a9c336806f0fce 0x139c349860b096a 0x5da040c4e50d76 0x182c0bd87731082)) (q (w 0xf2454d409b89ce 0x37e5058989017f 0x19d422880cd0121 0x19e444380df069e) (w 0xf343d8840116fa 0x16e43f187d90f2a 0x139436c84b50d4e 0x45c1ce4091882e))))))) (q (q (q (q (q (q (w 0xd3c33a86a108a2 0x10041c2867901be 0x1e64543817b0f62 0x175422985b90fee) (w 0x139c30584b50d4e 0x24420b84e50db2 0x11c58689350d8a 0x3242066c04b00b6)) (q (w 0x1ebc59d85150a52 0x1aec46d819d0346 0x100405140f789ca 0x1be43d887730136) (w 0x22bc25a86a702de 0x28e273860b02f6 0x1792090c5d508a6 0x16241e48a550e02))) (q (q (w 0x482091c5750af2 0x1b1404880cd01ee 0x2c34023805b126a 0x1e5406340918096) (w 0x67403740c78fce 0x1dc03580c70156 0x2c3427288db0122 0x16c229804b0b72)) (q (w 0x1eec051406f808e 0x68c3cf87ba8123 0xd1429b40a3833e 0x1fb41e683bb074a) (w 0x1a9c3f187d90f2a 0x31e2738685096a 0x54c1a281f300d1 0x1a9c3fb87991002)))) (q (q (q (w 0xafa066c0e1096a 0x197c3ec87ed0776 0x59422840f7896a 0x5c44af41218802) (w 0xd143d88121069e 0x1fdc3cc8801150e 0x105c25a86a70b72 0x197c15f413781ee)) (q (w 0xeec0488165896a 0x24607b8453026e 0x24403b808100d5 0x12c2dc806f161a) (w 0x4fa035c04700b6 0x238405684cb08ea 0x168c29289a7022a 0x219c065851b0d92))) (q (q (w 0xfa422984bd131e 0x1dca037c3bb1236 0x9b4040c0a30952 0x139c365860b02f6) (w 0x1bc04c83e9096a 0x1ac023805b06ca 0xa34401406f8096 0x26625386310eae)) (q (w 0x1dc18c80ed018d 0x1fc04080cc818f 0x12d436580e108ba 0x31c07088df01da) (w 0xc64229806f00ee 0x12c035804700b6 0x245c1f7823680df 0x2063ec8099145e))))) (q (q (q (q (w 0x5ac19d82270171 0x114c04087ed068a 0x1dc3ca87d90fc6 0x1bb4353865f06ca) (w 0x19ec2738685096a 0xd9403b833d014a 0x20622987e70f2a 0x217a04cc4a70ce5)) (q (w 0x1ec205cc83700ea 0x1522063c60110b2 0x20cc0638051009e 0x1a9c2a7807513b2) (w 0x24d436284b50d96 0x1d6273860b02ee 0x71422e801d1259 0x33627286bb01ba))) (q (q (w 0x1162076c4490625 0x15407d40f78ce2 0x1fca02ac07d02ee 0x17c207dc7fb163e) (w 0x1274235413799c2 0x4a408d88090eba 0x4fe18a8317022a 0x1b84065891500ed)) (q (w 0x4fc273860b0be2 0xeec3e1416f8fde 0x1ec427785be82e3 0x10dc04a830e82f3) (w 0xf2404680771a2a 0x19e42ba85790b12 0x1be43d884f5110e 0x1dc43bc87890436)))) (q (q (q (w 0x139c35786850f0a 0x24d436284e50db2 0x1f5c3158342812b 0x6ee1fd8b34833f) (w 0xcf435a84f70079 0x2eac0b588550742 0x1abc268839b0872 0x2294517416b89ce)) (q (w 0x304401e41c7922e 0x139436c85790792 0x306406582de8393 0x138c32784f50436) (w 0x72e27286d90d76 0x2d2a0e6c1cd1695 0x82c5a541e1841a 0x7ce5b88b4a83c7))) (q (q (w 0x2d2a105cb8b1695 0x26145a5420d96ae 0x89e55c8b4a841f 0x2d2a11bcc231695) (w 0x50c5a5423d8aaa 0x98653d8b4a8287 0x2d2a0eec1dd1695 0x2e1c5a5426b9302)) (q (w 0xad61ca8b4a84ff 0x2d2a15dc8f51695 0x1d145a540338066 0x7560ea8b4a857b) (w 0x2d2a15fc8991695 0x27345a542d39306 0xba62eb8b4a85c3 0x2d2a067c0cf1695)))))) (q (q (q (q (q (w 0x12fc5a542f79712 0x7de0fb8b4a8623 0x2d2a036c06d1695 0xbec5a5406180c2) (w 0x53e005814e85f7 0x2a2437182d904c5 0x1d3a131c295096a 0x2a2438482db154e)) (q (w 0xc66548878e8627 0x1d3c2d381950e11 0x6b416b82db1346 0x13b218ec49b0efa) (w 0xc960be83910ce6 0x17442e682391761 0x141427f85748473 0x142c567889c865f))) (q (q (w 0x8cc38980d10636 0x2ea119c7790baa 0x2ac370801b033a 0xc6c39440bb92e6) (w 0xd4646a812a8687 0x1fbc1bb870d0e25 0x148c3d3436782fa 0x4021b8c14f0f1e)) (q (w 0x52c42f41018a16 0x139435d866d0f1e 0xa4c3088c4686e7 0x12d432f878f0e9a) (w 0x4b4000861686ef 0x195402980db01c6 0x14e271860d0966 0x7d206dc3550f1d)))) (q (q (q (w 0x38e3c687830872 0x2cec16c819d04e1 0xcbc271864f1512 0x4b610d84e50db2) (w 0x7d63fa806b0ef1 0xfbc21442718df6 0xbc29581ca85b3 0x1e243bc8c7d01c6)) (q (w 0x72e134804b0f1a 0x1e0a186c3290619 0x266204ac1cb012a 0x49410c4355851e) (w 0x138c31389730dc2 0x139436c821b065e 0x51c15c81228433 0x1b6404a806b115e))) (q (q (w 0xe06138821b09ca 0x15e41b683fd1489 0xae42d5864b0136 0x22bc3d489471092) (w 0x24d436282690122 0x1b6410d832f08a6 0x14b4090409189ca 0x2b6c41286f9068a)) (q (w 0x1e243c187710f1e 0x1b2c35384170122 0xe040e585b9096a 0x139436c821b065e) (w 0x1ea43e5409184e2 0x86c197806b01c2 0x1e3a04dc4e50db2 0x26c3c183bb02ca))))) (q (q (q (q (w 0x9c41c08091005e 0x252048c1cb04d2 0xc0a048c09100b6 0x2ac0ce8813024a) (w 0x53c271864f01c2 0xc1c02940958436 0x334404a877105ba 0x13d42bc83d50aea)) (q (w 0x53c10d84e50db2 0x1e8404c8122812b 0x5246688ae1012a 0x1bec14f84f50436) (w 0x1b64048814f0fba 0xb8c42e409189ca 0x12c27c82328133 0x1fbc27186270ef2))) (q (q (w 0xb944cc409b8122 0x4941aa8a88824b 0x2004552895b00ae 0x1fdc3fd83850136) (w 0x1d1a04dc9350d8a 0xdac49c82930326 0x9a427a812d0f12 0x1dac24d812309b2)) (q (w 0x24427286d911ce 0x1df20a4c09b0436 0x2ec017416582de 0x42c2c9872d0256) (w 0x193c313826906ee 0x1b642ba832f09c6 0x253a05dc21b09ca 0x8e43d941cb8096)))) (q (q (q (w 0x1e2404c828d0f96 0x9a40d184f5025a 0x139436c821b065e 0x2ac00d82188133) (w 0x234017870912e6 0x9a405180bb09f6 0xf24271864f0c4e 0x2642ba85890af2)) (q (w 0x72c10d84e50db2 0x1b640b280990aea 0x26c10d809109ca 0x15941d540ab8292) (w 0xffc1eb8359009e 0x139c34285790aea 0x154433384e50db2 0x24d4362836f0a8a))) (q (q (w 0x12c63e83128177 0x19b43e5412d84d2 0x9a4017871501c2 0x1b6410d832f0d76) (w 0x4b4046814989ca 0x15e42ba83c90b12 0x139436c821b0132 0x4b604880ab0136)) (q (w 0xf242c4808d0395 0x2640a485790aea 0x2ac10d84e50db2 0x242046c09b025a) (w 0x24204cc08d064a 0xd0a04dc08d06ce 0x6040b18095103e 0x71429684568157)))))))) (q (q (q (q (q (q (q (w 0x144c449894306da 0x221c16e895b0d82 0x15e4055878f1752 0x1aec25a86ed09ea) (w 0xcbc0a789350d8a 0x43427286d90436 0x26404d80910146 0x25441b4091811a)) (q (w 0xdc438a8181066e 0x1b6404c821b029e 0x234048809b09ca 0xd6c42c408d961a) (w 0x2561b386fa8123 0x194a04cc04b0ef1 0x9a448b81c704ae 0x26404dc4d7011a))) (q (q (w 0x1184201859a8157 0xd6c35f410d8f22 0x43448383bf0d3e 0xf7417287cf0dbe) (w 0x1e643fa80990b72 0x174492410d8fee 0x1fdc3cc85b907ba 0x234400810d0132)) (q (w 0x98a02ec0950156 0x1e343b887850a56 0x2342ea805d0f12 0x31f443740958096) (w 0x53c3c187890442 0x12c055c2690133 0x25604d8b0d012a 0x197c0f68af10f1d)))) (q (q (q (w 0x25402e810d896a 0x2c3402580ab0096 0x246c1b9802e8157 0x234134805b08a6) (w 0x103a096c67b012a 0xb740bf81498146 0x4b40b2c4b50dda 0x2ac2dc805d011a)) (q (w 0x2543c7412d812a 0x1740468165025a 0x1bc05585b9012a 0x522096c0950f1e) (w 0x12d4376817f0b72 0x2ac04a808d05ba 0x234213805d025a 0x2ac2dc809500ba))) (q (q (w 0x15bc1098052825b 0x153c4b7847b060e 0x5fc0c681890146 0x53c25a86ed05ba) (w 0x293c3c140538f42 0x21242b7828f0426 0x14c3d4883f128e 0x4b40a784e30c9e)) (q (w 0x23404a80ab0b72 0xb6c3a7405380ba 0x1c244a0877d032a 0x234369805d0096) (w 0x25604d805304d2 0x25402e804b0219 0x150c06d802e8137 0x13b423a821d093a))))) (q (q (q (q (w 0x103a055c19309e2 0x2ac3b787650ea2 0x234134816f115e 0x26c2dc805300ba) (w 0x189c25a86ed0cbe 0x103a055c09509c6 0x36e3c787710f0a 0x42c0bf872f081d)) (q (w 0x1bb4055837705ba 0x26c2dc80db096a 0x236046805d012a 0x2563b2840f0edd) (w 0x26e02983250119 0xb742a78b830bbd 0x17449a890911ca 0x26c046817d00a6))) (q (q (w 0x176196830c80a7 0x1f82046cb5d03c9 0x1ae029877700d6 0x12c02d806f0101) (w 0x16e02987770fc2 0x5c4586873100ed 0x314228406f8f1a 0x13d433c80df069e)) (q (w 0x16e43c287710f12 0x100425a865f082e 0x2cd436286d7161a 0x1bc1dd89350df2) (w 0x1ac023878303ea 0x1b040e18c5e8103 0x1cb43c48ba9054e 0x1be421d8ce7161a)))) (q (q (q (w 0x1e0c037808100ee 0x242037c06b008e 0x1dc437c84410162 0x18143c783bb0f0a) (w 0x7d4037878f05ba 0x1ae03580470f06 0x11e035804700b5 0x12f419a8b6d0f01)) (q (w 0x113440c8c091556 0xeec27386f90d0a 0x1e341cd80770f1a 0x1e0c1dd806b00b6) (w 0x6ec06d405b808e 0x1e0c02d85b90776 0x11e03580470ef2 0x1dda02dc3691145))) (q (q (w 0x24a2035c04b00a6 0x81c03b81c31222 0x1e243c6852b0ef6 0x1ac2bd86bd0096) (w 0x17e410f861c80df 0x7c19e805f055e 0x240c03b8c0702ce 0x11c03787810c92)) (q (w 0x24743be87850ee2 0x1af446c89350dae 0x1ac27386930af6 0x1de43c4878d0e12) (w 0x51c180401f8096 0xa6c0c5870b1512 0x13643bd80771812 0x1b8c32f878d008e)))))) (q (q (q (q (q (w 0x12c3bc8789096a 0x7c035857b0d7a 0x62c18d874e80df 0x32c03789031812) (w 0x197c3498709003e 0x1de43be84b509ce 0x1ac02580470f1a 0x46c16d8216803f)) (q (w 0x1f8c3bb8a8b0eae 0x1ae02987d90f2a 0xd341ae8acf1059 0x10ac4f8842f07be) (w 0x11d424d86f280df 0x37c3ac83c309d2 0x1e2c38983850636 0x139436c84b50dda))) (q (q (w 0x1dba040c047003e 0x126c2a1878f095e 0x37c1e184e908ea 0x19a43c5831b09ea) (w 0x12d437684e30c4e 0x2952048c4e50db2 0x13a43208463017e 0x139436c80df064e)) (q (w 0x127409b87088137 0x20404884f50136 0x1b417d806f0196 0x20600f804700d6) (w 0x17c449c831b0e45 0x20402387890f16 0xbec036806f0196 0x1be023801f00d6)))) (q (q (q (w 0x280419a81c30d81 0x11c035842b085e 0x1e3c0ec87808103 0x24644e87790e9e) (w 0x26f42ee8bb11059 0x11c3c580910636 0x22742c387788123 0x118c27484750962)) (q (w 0x3c404884f907ee 0x183452680810196 0x138c27386ed0c4e 0x11c00f806b096a) (w 0xc6c493408180de 0x1fec3c585a90e46 0x1bc04087891112 0x2002037c04700d6))) (q (q (w 0x17cc08786231482 0x1fc21f83c9061e 0x1d7c56a8115009a 0x30dc39b85f108ba) (w 0xcf43898ae709f6 0x1e643fb87ef0ef2 0x19a42bd88d900ee 0x1a4c25a86ed09c6)) (q (w 0x43c492404d89ce 0xa2c14680b31512 0x20649482891402 0x2bc440882b30e9d) (w 0x14a42e8828d1512 0x19b419e85130a02 0x1af42dc81bd09ea 0x24627186690af6))))) (q (q (q (q (w 0x4cc1468a030cf9 0x70c49482891402 0x138c334833d0d82 0x26f4087882c8157) (w 0x2b542f883c9022a 0x14a402380ab0196 0x15ec35e84f50a26 0x32c09b40ab867a)) (q (w 0x1b040e180ab0102 0x1340488709067a 0x7c035806f00ee 0x13ec44f404d808e) (w 0x2063918815037a 0x138c3138047009a 0x1984144404d80de 0x1c4c15385f904b6))) (q (q (w 0x1fbc07d80cb186e 0x246273869300ee 0x14f44d58b430e75 0x1caa055c321027e) (w 0x16a449282db0bf2 0xc6c44e897901a6 0x138c31380470156 0xc6c61986188157)) (q (w 0x1b4055877d0f02 0x293403b804700d6 0x13400f806f09ce 0x29345ac871a80db) (w 0x244036870909ce 0x1bc03b804700d6 0x30e200fc04d003e 0x46c0528be909f6)))) (q (q (q (w 0x2a2c1b2875700ee 0x14c3ec87950eee 0xc62026c14508a6 0x12f407781d1063a) (w 0x13ec02f406b8f1a 0x1dc15684f30cb2 0x1b8c349870900d6 0x15ec25a84e70d7a)) (q (w 0x514025878d0ef2 0x1ae00f8047009a 0xfe45d8827b0ba1 0x1b626b84bd07d2) (w 0x1dc3bc8c370149 0x24624d837e80df 0x36c04ac7c90129 0x19b40378091124a))) (q (q (w 0x514229831b09f6 0x1dc35e85b9009a 0x1ca2037c0470af6 0x16e438f840f03ca) (w 0x1c2449280948123 0x19b4048849d0936 0x15ec35e806f0e26 0x1dc2dc8047009a)) (q (w 0x13403584d700da 0x202026c047003e 0x12c03684e30c4e 0x14c02687e70f12) (w 0x1582026c047003e 0x1e8a035c9f90046 0x1c440358a8d14ce 0x1f7c0258c6b0eae))))))) (q (q (q (q (q (q (w 0x1f643ed87771516 0x13400f804700a6 0x1d3c0c5812a80db 0x8c3be831b0902) (w 0x1be27186690ef2 0x1e340e8805f0f71 0x286c12a848080bf 0x1bc03b805f0103)) (q (w 0x11c025878d0e12 0x91a037c04d003e 0x31341b78a4d017a 0x1c2438d871f0252) (w 0x118c1e4871305ba 0x1ac0f284e90e52 0x7c02380230f16 0x7fa048c06d009a))) (q (q (w 0xdbc3598abf076a 0x1fbc3bc87f30636 0x15ec46c87990fee 0x18204ac4e7149a) (w 0x22740da82a50196 0x1b4026801f0156 0x287a030c4e30c4e 0x103c40f406d8da6)) (q (w 0x36c030831b101e 0x1af42dc80950cda 0x24403680770af6 0x7c026806f0cf6) (w 0x1c7c2074061808e 0x18438980a30e52 0x16e4026809100da 0x7c023806f0cf6)))) (q (q (q (w 0x1b4207885e80c3 0x12c04885b90cf6 0x1e243fd87af1096 0x7c023804d00c2) (w 0xfa423184e8803f 0x7e586801e808f 0x75415a81fb0a11 0x1014002800304fe)) (q (w 0x22ec072817d00a6 0x10143c1818f053e 0x12c3c6801f00a6 0x17c0408708809b) (w 0x12c3c4801f029e 0x173a026cb0d009a 0xa0c3fc852914ba 0x1b0427a81c30a26))) (q (q (w 0x1af419e818f054e 0x1340a787dd0af6 0x17e029801f080a 0x18607581d30511) (w 0x7c20282a70c61 0x2524082406d80a6 0x1bec03687a105ba 0x14c202818f054e)) (q (w 0x17e026805f003e 0xf14240841113ad 0x5f402f870d0ea6 0x14c00f8405009a) (w 0x30144ca833280bf 0x18ec27882a7175a 0x1014026817d1176 0x17a026c053003e))))) (q (q (q (q (w 0x23b2026c04d161a 0x162440f880908ea 0xf1419281bd09da 0x1e1c00a804b027e) (w 0x5f43c9877d0062 0x1fbc029801f080a 0x1340048013001e 0x7e55787aa802b)) (q (w 0xc639f8b1f0e8d 0x12e42f8bcb0d81 0x16c2026c2b10029 0xbd452884a70d2a) (w 0xef44404053802a 0x216a02fc7b1074e 0x1a9c537854d1742 0x220c3d8406d896a))) (q (q (w 0x1da420a84d100df 0x1b43f3885d1096 0x2dd458c83c909be 0x1b6425a86a70cbe) (w 0x7ac036407789ca 0x17c402a870e80db 0x1f9c3c487af1096 0x16c42d7824100da)) (q (w 0x1dc08a82c70732 0x15ec46c84e30c4e 0x14e00a81eb00a6 0x211c55e81570829) (w 0x1b6371865f0fc2 0x1be413a82c110b9 0x14c01781f101c6 0x2542029c4b500da)))) (q (q (q (w 0x29442538a03156e 0x5409c82f5147e 0x238c060805280ef 0x1dc14f4053802a) (w 0xb5c19c405380a6 0x1534281812f0a82 0x27a400a84b50cbe 0x2a044f1886d0042)) (q (w 0x1af425a86cb0a56 0x2f42010c4f50af6 0x11d410587671702 0x4ec3d881f70e4e) (w 0x20600a85210066 0x212c3b4806f0829 0x3b401087e70f5e 0x12d4353865f0102))) (q (q (w 0x12d403680151616 0x54585829f0a42 0x22043ca86028043 0x1b607682950532) (w 0x2192010c0530041 0x17a029c85d154a 0x140c3f6878f0f76 0x29bc552803d13c6)) (q (w 0x189c25a86a709ea 0x3b42bd86bd09c6 0x17c0a9885e80bf 0x1a413781c880df) (w 0x217c14a84f51502 0x1af422987ed0f1e 0x241a034c04d0af6 0x2a9453c82011096)))))) (q (q (q (q (q (w 0x12d437680ed00d2 0x4e45ba83c909be 0x139436c806f029a 0x29ba034c01500a6) (w 0x1f72040c843128e 0x1a4048c14f0ef6 0x7ac47180530102 0x1a600a857b0d7a)) (q (w 0x212402f80551331 0xcbc17385b30f1e 0x4e41088241029a 0xb5c16882cd0a82) (w 0x189c25a865f12ae 0x1b642bd88d909c6 0x54026806909ca 0x17e2bd86bd0122))) (q (q (w 0x219409c81530299 0x17c0198221108e 0x86010801500d2 0x17e55281530ed1) (w 0x17c412482b70db5 0x11bc23481150792 0x11d4200803d06d2 0x1be43d8805509ea)) (q (w 0x1a9c3f687bb10be 0x23642718627096a 0x1a627286d90af6 0x117c5ba405f80be) (w 0x5458382d500ce 0x6c1478c408123 0x237c19d81170c06 0x326c2a886e112e6)))) (q (q (q (w 0x2d143f3884b0ed2 0x193c31387b50a92 0xbc2bd86c709c6 0x1e24552878e8037) (w 0x28e27a885e812b 0x52052c2250029 0x8b400a40ab8456 0x2ce17780148163)) (q (w 0x5205ec2ed0029 0x4f400a40bf9036 0x34e09d8014818b 0x5206dc1390029) (w 0xb1400a40f18592 0x42e09a801481f7 0x52086c1310029 0xb4400a411b859a))) (q (q (w 0x4ae16780148253 0x52096c2f50029 0xb2c00a413185aa 0x4d602681ee8267) (w 0x5209bc2310029 0x238c00a40c18182 0x4ee11a80148273 0x5209ec22f0029)) (q (w 0xbcc00a413f8586 0x51e1788014828b 0x23aa0a4c2c70029 0x24f400a4153809a) (w 0x59641c801482af 0x520b3c8510029 0x23e400a416f91e6 0x5fe576801482e3))))) (q (q (q (q (w 0x520c5c4710029 0x2c5400a418d925e 0x68e4b58014832b 0x18fa033c0670029) (w 0x2e5c00a41b5809a 0x7165858014837b 0x520e3c50d0029 0x269400a41cb8a22)) (q (w 0x766026899883ab 0x520f6c8ad0029 0x307400a41ef935a 0x7de11b801483eb) (w 0xbaa0fdc9eb0029 0x13446141ff809a 0x84e6898014840f 0x5210bc9610029))) (q (q (w 0x8f400a4219940a 0x87e13e80148437 0x52112c8ab0029 0x30c00a406580ca) (w 0x8ae4bf80148187 0x52116cbf30029 0x265c00a422f90fa 0x8ce13080148463)) (q (w 0x5211ac5410029 0x191400a423794e2 0x4be09780148473 0x5211ec7330029) (w 0x155c00a407380e6 0x91e23280148483 0x5212ac26b0029 0x13447f425794a2)))) (q (q (q (w 0x98628f801484b7 0x52044c0890029 0x243400a42638dde 0x9c651e801484d7) (w 0x5213ac88b0029 0x148400a402b8056 0x96012801484f7 0x5202cc0590029)) (q (w 0x292c00a427d9942 0x77e0ef801484ff 0x52141c2bb0029 0xcc00a411f823e) (w 0xa4e4bb80148067 0x52156c2bd0029 0xb4c00a42af857e 0xace31e80148563))) (q (q (w 0x5215ac2e10029 0x341400a42bb85d2 0xafe27e8014857b 0x52067c0cf0029) (w 0x259400a41cf839e 0xb0e51f80148583 0x52162c04d07c5 0x1eb400a42c78622)) (q (w 0xb2e40680148593 0x520edc1db0029 0x1344ba42cd8862 0x564688014859f) (w 0x2ea092c04d0249 0x312c5c7404d809a 0xe40648b7f0336 0x16b43b3859504ae))))))))) (q (q (q (q (q (q (q (q (w 0x28441ef80830182 0x2ee09c8247034e 0x4b416184a70acd 0x4ac2f184a28337) (w 0x25f4215424788de 0x5242f885eb0196 0xb0411d8247022a 0x159459a4247837a)) (q (w 0x165412388a308ea 0xf42a68369037a 0xb060f584f514de 0x1c8c05d805b0035) (w 0x1a9c16087b108ea 0x17406081eb096a 0x11ba00dc0210336 0x15341b485eb0292))) (q (q (w 0x13d45378475007a 0x1a9c00d87890f62 0x2dd200dc1eb096a 0xcf408a84210792) (w 0x91c01786e101c2 0x15341b481bd0b2a 0x210c15c8a6f007a 0x189c00d87e10f06)) (q (w 0x84273869309c6 0x6e09c80c103d6 0x1ec41b484750459 0x17c034854f0a92) (w 0x15ec36384b50d4e 0x6c040809500b7 0x6e0f580210b72 0x2a941b482c30f41)))) (q (q (q (w 0x6c14f87dd0f6a 0x9bc091401b83d6 0x1ec41d384750d82 0x12d435384f5007a) (w 0x189c0bb84e50db2 0x24408a85f109c6 0x82c5878c3a80bf 0x17c33787230e8e)) (q (w 0x34c062827b01a2 0x17e04881150be2 0x1e5c217834701bd 0x139436c805f16fa) (w 0x17c406580d3018a 0x82202fc091022a 0x1be464d84370866 0x1af446c84b50d4e))) (q (q (w 0x17c427386930af6 0x2845be857880d3 0x6d204fc0d7013e 0xbc02f80a1809e) (w 0x189c0bb801900d2 0x4542f8809f09c6 0x1b640e2829f0122 0x23dc06f405f89ca)) (q (w 0x1eac35286e1005e 0x138c31387e10572 0x17c034c4e50db2 0x24406980c5022a) (w 0x1c2202fc1c5053e 0x11d42d680070416 0x17c3c1865d0f62 0xa7c04880c501a6))))) (q (q (q (q (w 0x12d435381c504f6 0x1a4050805a800f 0x34c06280070b72 0x138c31381770032) (w 0x24408a85f1013e 0x1e0a02dc4e50db2 0x36c02d805f89d6 0x8400d80070122)) (q (w 0x36c27a811e80b7 0x16c14f87dd0f42 0x1b1c010801b000e 0x1e25a857b0dda) (w 0x162412d8993005d 0x1f843128abd0ec6 0xabc05f82d88037 0x16e36188648043))) (q (q (w 0x1a61fc80f114d5 0x38400d89010a69 0x138c0f880e30dc6 0x6e0178453096a) (w 0x1c09c806900ee 0x67428e40778cf6 0x114c07082c51202 0x5ac3c740bb89c6)) (q (w 0x5c05d87850f1a 0x1ec423a81fb034e 0x12d435381eb08a6 0x212404e86e08177) (w 0x1e0c421883f0f52 0x7c431380bb013b 0x4e4034802f09c6 0x1de00380770cf6)))) (q (q (q (w 0x168448b813f0731 0x153c1d385488177 0x2dd41e48ad51796 0x3843708973022a) (w 0x15ec36384e30c4e 0x1ec421b890681c7 0x1f8c3f683cd07ba 0x14b448341238f2a)) (q (w 0x1e3c56d83dd0f62 0x38c3b887850f12 0x12d436586a70246 0x38c04e87e081c7) (w 0xbc0f584e30c4e 0x2ec2dc813900d2 0x1c03b867b0182 0x248c50881aa80ef))) (q (q (w 0x2af204ec3e91276 0x12d435386e302d2 0x24ec4c980d90b12 0x109416440d98cf6) (w 0x68c51781e50dfe 0x1c33d80d90036 0x2a200dc077038a 0x196a054c0fb08ce)) (q (w 0x21a436a40d980f6 0x264c1f4809d0b6e 0xd84089409d9246 0x51c0ae886701f2) (w 0x3d40af85270666 0x12f448789a70006 0x38e1f4812914d6 0x38c062898f017d)))))) (q (q (q (q (q (w 0xfe4491809d02c2 0x1dc003867b1276 0x123c09440e38036 0x3d625a865f0066) (w 0x45406d86e100bd 0x138c0f8862701ea 0x36413b405f805e 0x193c31380e112e6)) (q (w 0x1e141ee878e81b3 0xf743f640f58ee2 0x3d406c87950fc6 0x4a409882d70422) (w 0x7f43ab41138b72 0x48e3ca87e30fda 0x36c09186e109d5 0x189c0178113022a))) (q (q (w 0x1ea40a5411389c6 0x44c3f087831086 0x38c02f802f08a6 0x6e00380770036) (w 0x205a02fc21101b1 0x9419e8b7501c2 0x146445d87dd01b6 0x6c202814f0272)) (q (w 0x84414a84b280ef 0x36c012813101c2 0x1dc11085191176 0x1de00d8405029e) (w 0x69c29c81cd03d1 0x15241b4816f0b3a 0x1042a7857b0d8e 0x63c45d80db0552)))) (q (q (q (w 0x165405d87a10a32 0x68c0f580c10272 0x82c07e811081c7 0x51c07c82ab0082) (w 0x36c09481310316 0x38c28c818f1176 0x5f400580770346 0x1e33d80070036)) (q (w 0xa8c27a88750df1 0xa2410881c70af2 0x2dd411380f30792 0x1409c80c1142a) (w 0x139436c80e503a6 0x17c45d281188037 0x89c14580cb01d6 0x74c00d811501e2))) (q (q (w 0x2e9434f401b81ca 0x1a4020c3bb041a 0x19ec072801b026e 0x3c40e4401b8272) (w 0x70c41181430422 0x7ac15c82230ef6 0x15ec35e88430272 0x208c562874080ef)) (q (w 0x9ac034820d0792 0x1dc09b850f02ca 0x211c43984e70d26 0x1c33d801b0f06) (w 0x514165401b8272 0x6445b9828880ef 0xcc0948a1505ae 0x20c0bb870881c7))))) (q (q (q (q (w 0x1424271862700f6 0x74c071811501d7 0x38e0728003000a 0xcd417e83f308b9) (w 0x1dec4f181c31046 0x211c42182b91502 0x1af436380e30f06 0x10407240e38af6)) (q (w 0x32641068ba28083 0x10442187ab1046 0xfe41e484e70d26 0x4dc287816504aa) (w 0x1c33d801b01c6 0xa9462c82608037 0xa8413285cc8083 0xabc069821b0b2a))) (q (q (w 0x6c02080c1057e 0x1f5462740e3800e 0x1ce460d40f98cba 0x89c106807705ee) (w 0xb5c02080f903a6 0x46c098825501a6 0x6c07180410472 0x19841304077800e)) (q (w 0xb5c544828d01f3 0x1040e381290592 0x4460e980ea81fb 0x3f408a80c5057a) (w 0x1c00d807701c6 0x1c740e982f680ef 0x95406987ab01fb 0x47c42441138262)))) (q (q (q (w 0x3f415e41198592 0x44c0e38119018a 0x12d42bd86ed0d8e 0x38c02080770572) (w 0x142203bc0070036 0xae0d881d30056 0x7b44e9825505fe 0x1dc09b818d0a1e)) (q (w 0x6c02080e30472 0xa4a00dc0070cf6 0x4ac3d082d70402 0x88414f80db04ae) (w 0x1dc3bd813680ef 0x53c2bd86bd0442 0x1de003801b0fba 0x55c0308139034d))) (q (q (w 0x1dc02082a70472 0x1c00d818f053e 0x6e3128a88800f 0x2df43f68beb0ae5) (w 0x38e27a885c80ef 0x3f6071858b0145 0x44e11782630425 0x16c200fc01f0ced)) (q (w 0x46609f80ab8156 0x12a43d8806d1075 0x2504184862d19b2 0x19a416b812d0036) (w 0x12d436586a709c6 0xaba036c4e7149a 0x1b409580c10156 0x28c45af40ab800e))))))) (q (q (q (q (q (q (w 0x1b409580ab000a 0x199c57040ab800e 0x1b1c0f580ab0fba 0x1b2055c0070af6) (w 0x2ac094812d053e 0x2a943f6406d800e 0x199c42f40ab8fce 0x110c1c4854f0d42)) (q (w 0x1be43d880ed0a8e 0x1b1c25a86a7065e 0x14c27286d90af6 0x6842a781fe823f) (w 0x1bc4ab811f048a 0x140c02984e30cd2 0x62404c406f8a8e 0x7ac040806f0133))) (q (q (w 0x4a2040c00700da 0x48e4ab811f85ae 0x26401984e30cd2 0x15ec363808114c2) (w 0x932036c00700da 0x1f7c3ab817f023a 0x10544a087950fc6 0x138c33482d7025a)) (q (w 0x10e450880288103 0x4ac5af857d1776 0x12d433d80810562 0x17c2014c06d000e) (w 0x15414387b10c26 0x1e343f58c831076 0x1a1401488530f6e 0x12d427386270d4e)))) (q (q (q (w 0x2b82014c00709c6 0xa40a787dd098a 0x9444a64029800e 0x6c066855d083a) (w 0x189c42188470fc2 0x4b45af414b89c6 0x2af42c4814b053e 0x30b401e84b50dc6)) (q (w 0x7ac01487831062 0x2040194029800e 0x4a4003812d053e 0x4b414f801b0052) (w 0x6e014812905ae 0xa609f8a59041d 0x20cc41e8055018d 0xdd41be8912807b))) (q (q (w 0x10bc1a3803d0666 0x67422180cb01ae 0xa5446088b10966 0x1a9c271864f0c4e) (w 0x5c2738a4d0d0a 0x3b425a86cb0952 0x1f7c54987ec807b 0x1efc02d40c78776)) (q (w 0x4ac10880c7007a 0x28441e483e10052 0x323c017827f055e 0x19ec0f5806d02f2) (w 0x15ec36384b50d4e 0x1f7201ec0070036 0x16e21c87a11136 0x1c01e814f099e))))) (q (q (q (q (w 0x1f4c063403d8036 0xb5c019801b000e 0x53a036c03d0252 0xf4019806d00b6) (w 0x7ac632403d8036 0x211c20a87e080b7 0x176a036c12905ae 0xa442de8435109a)) (q (w 0x53c0708a4f0ebe 0x4c416b821100da 0x1b8c376805b0252 0x138c25a86690c9e) (w 0x211c42187a91092 0x6c01e87e10f06 0x199c3ef401b800e 0x11d42f6403d8fce))) (q (q (w 0x15942e18b350b12 0x153425a86e30ac6 0x199c41d405b852a 0x151c01e805b10ba) (w 0x6c0f5814900de 0x1b6003857b0d8e 0x46c0abca310731 0x9ec040815f832a)) (q (w 0x15404f82ce82d3 0x38c41d85f101ba 0x4540b4878d0fd6 0x139c34284e30c4e) (w 0x139436c857b0d8e 0x1b6003801b00da 0x374027809f0369 0x31c03785f102ee)))) (q (q (q (w 0x189c36c806d191e 0x45400384e309ca 0xdb4375406d8036 0x22c40288443056e) (w 0x16c14a80a70a92 0x284076857b0d8e 0xa02028c01901ae 0xd4c1f6844310e2)) (q (w 0x1443f383cd0fbe 0x189c2ea85f102ee 0x12a42738a4d09c6 0x14607684b50d96) (w 0x1e241dd805b1289 0x1b2c04080510eee 0x1543094051896a 0x320c41d85f10f62))) (q (q (w 0x1443db878d0fd6 0x1a9c36586850952 0x138c25a84e70c4e 0x1c00d811500da) (w 0x20f422a892a80a3 0x2934295886d00ea 0x35c2bd86bd09ce 0x219202dc5f101ba)) (q (w 0x35c02d87b700ea 0xbc05c85f101ba 0x14464780c702f2 0x45400384b50d4e) (w 0xf4425640518036 0x14604c805080b7 0x157455e814b059d 0x107431386e30d8e)))))) (q (q (q (q (q (w 0x138c25a857b019a 0x210c42387e1185a 0x20fc41882291062 0x1443c188471086) (w 0x6e003801b022a 0x1a82028c99b08b9 0x37c1a78675022e 0x1ec427a84010cf2)) (q (w 0x20cc41b86f902f6 0x138c31387df0f4a 0x15ec36384b50d4e 0xf02036c4e50db2) (w 0xeec37c87b11196 0x12d435384e30c4e 0x15ec36384e70d0a 0x1be25a86cb0952))) (q (q (w 0x922036c5d500da 0x1b6c345840107b2 0x437c87b109ea 0x1e9441b8055056e) (w 0x1a9c27186270fbe 0x27c2738685096a 0x612000c4e50db2 0x16e40eb86f908ee)) (q (w 0x5dc20b84e7149a 0x138c313815b0196 0x12d436584a910e2 0x1d406883ca80eb) (w 0x56c0bb80190002 0x17542dc841700da 0x20da000c4e30c4e 0x137c143406d8412)))) (q (q (q (w 0x10dc219806d07a2 0xbc2f086f9076e 0x293435e86d90002 0x189c35386850d26) (w 0x12d4273857b09ca 0x8c0f2400189c6 0x245c517813b011a 0x4d2000c67b0002)) (q (w 0x199c3198b31009e 0x6ec3eb86850d8e 0x1a7c59a84e70af6 0x1e143c483bb0f02) (w 0x6003801b0002 0x13e21584f907e9 0x5ec03ac41d059d 0x217c62e84f500aa))) (q (q (w 0x1a142718627107a 0x2062bd86c709ce 0x276437586330269 0x154552854f090e) (w 0x20cc41b83450f62 0x1b2c35384e30c4e 0x2362738685096a 0x23404cc3bb1525)) (q (w 0x20664780c70102 0xd142a789d90241 0x20dc41e86f90f62 0x105c35385b90f4a) (w 0x29e25a86cb0952 0x1ec420e85f30fad 0x317437c855d02f6 0x1a9c27186270f76))))) (q (q (q (q (w 0x26425a86cb0952 0x1bc0844099814e 0x26401786e101c2 0x323c06384e30c4e) (w 0x6c00380010102 0x40c482ba8003 0x11d40a981708003 0x108c4db81151266)) (q (w 0x20c42ea8a2f0792 0x319409283dc8103 0xb3c15c80811092 0x30b42ae817b083a) (w 0x15ec3138a4d0d8e 0x16e433d84e309ce 0x20fc3c187e10036 0x1c00088310f52))) (q (q (w 0xd5c1da8c288037 0x1acc3af83230de2 0x53c0708c2d067a 0x20fc3d488310036) (w 0x43f087831086 0x13d403a4001800e 0x15ec363885f18ba 0x6e27186270aba)) (q (w 0x644113821105bd 0x20dc25684f50a56 0x1b642bd86bd1076 0x6d2040c0e509ca) (w 0xdbc3338055083a 0x139c34284e30c4e 0x39400b857b0d8e 0xeec21c819e8133)))) (q (q (q (w 0x26437c836f0f62 0x139c34286a701da 0x26625a86cb0952 0x38c1b7805500e9) (w 0x1a1427186270132 0x5c2bd86c709ce 0x89a02ac08101ca 0x1dec026877f0422)) (q (w 0x1543c4878d09ea 0x3942bd86bd0102 0x15625a86cb0952 0x53c3ee877b0441) (w 0x1c2bd86bd00aa 0xd0446e40558002 0x10742ae82cf00fe 0xae4616808b029e))) (q (q (w 0x20fc3d48831108e 0x1b1c02a87831086 0x1c271857b0c4e 0x73c1568a5880ab) (w 0x231400f82af00ca 0x77c0ea8891044e 0x1c33d8055026e 0x61c610401f8002)) (q (w 0x234c0d981b1054e 0x156020865d189e 0x4542f880cb009d 0x1e0467180c10592) (w 0xaba032cce70082 0x4c203ac0c1057e 0x32c04485f1022a 0xb601685088103)))))))) (q (q (q (q (q (w 0x1d404080e703a6 0x440a281f68113 0x1d3c2a682b48023 0x2d5423e85450e12) (w 0x1e241dd84f51732 0x15ec03280890d8e 0x1960208ce70022 0x1be4219843700d9)) (q (w 0x844026406d9042 0x340a2811b009b 0x134145400d89ea 0x13d4006805503a6) (w 0x20425a86cb0952 0x36020801100ea 0x34414806f0919 0x12d43538ce700da))) (q (q (w 0x139c52686930d0a 0x36032857b0d7a 0x1e041dd86b30efd 0x36032800d0f12) (w 0x17ca008c08d1079 0x1f5c20e88cb003a 0x9642ae87b11662 0x12a41dd86f906de)) (q (w 0x1a9c36586850d8e 0x139c2bd80110c4e 0x3464784e3096a 0x36000801f000e) (w 0xdbc27a8599059d 0xf441b786f08023 0x1f7457082bb067a 0x1574008401d829e)))) (q (q (q (w 0x182c34286c70023 0x30b4273841d0af6 0x343c188431062 0x1aa2006c007003a) (w 0x45416b864d071a 0x1d411881ed039e 0x19ec48b81df118a 0x7c0068137000e)) (q (w 0x9d434c401d8002 0x3040d882c70462 0xb3446282270792 0x245c0ef81651862) (w 0x74418867b0346 0x3409b8041000e 0x33a00ec001003e 0xa7c0ef820d044a))) (q (q (w 0x4dc00e800b031e 0x400f8041001a 0x30405d4001800e 0x2f40a38594800f) (w 0x2d6c385400d8472 0xabc1f58b74803b 0x1360338091003f 0x126c50e8a2710b5)) (q (w 0x1dc20a805280ab 0x1b6409582d700aa 0xf2405b83e70cbe 0xabc5ba84b509ca) (w 0x4026806703d6 0x14bc237404d8122 0x17d405140558936 0xb5c09582110392))))) (q (q (q (w 0x197c0f5805312ae 0x41ef8055096a 0x2dd427286d90792 0x140338271142a) (w 0xf94236404d809a 0x43c1cb4065892e 0x1b6000806507d2 0x2e7a010c1390041)) (q (w 0x1de24d810f043e 0x2efc0c98ae90ba5 0x84403681dd1516 0x4c40c581a900ee) (w 0x134158867b0042 0x14438440778002 0xbc03b807b0d56 0x4c40c581a900da))) (w 0x146026867b0042 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15436873922),(3,1139547610090397810),(5,1761313),(6,986392234525261981),(8,7343059306910586644996268314845202),(10,139100167577754),(13,5111736738429324701252717985914886),(14,931007081019862676900059963422),(15,66196621597644988712304774),(16,8338914716299216076914),(17,121510666362994),(18,9731055646),(20,76171477175651984259506290),(21,58639654538856696491622514),(22,118208909852807),(23,14362787926),(24,846820508149292975717028659222),(25,1117019162834845816),(30,109416273159282628747509802),(32,16711606441),(33,9335065917876289609761),(34,532377692287401794223515795600),(35,8486515704783529762930),(37,9298194909241348382758),(38,614087780800724160205898539040),(39,626472923997157606598145917043),(40,614087780800724160205898694688),(41,9298276032309093097514),(42,626472621581239764155190427763),(44,139103321907373),(45,886440030015632560117227642963),(46,1139547609620979906),(47,130872824673321765281464351),(48,101167351931015),(50,1013430326977052786),(51,100065894031475),(52,8338914727844088201330),(53,616563661100763954175894757490),(54,74961887304787444140032114),(55,436899193781739547),(56,7859263322892843270280),(57,101716772331659),(58,1121502972125470866),(64,9187302800907787567135),(65,9731956871),(66,1121514516997619865),(67,117659959230615),(72,986388385362034803),(73,119856431759430),(74,1135033557652422686),(77,75264118786715449385967714),(78,623996741539562493403622457458),(79,111834124636345461234655251),(80,23640708079622),(82,12282405043),(84,76473745555578331541495922),(85,9298194941127185317930),(88,12148170866),(89,16980091061),(94,12685058205),(95,873796743262683250),(96,1417387),(97,103365368561778),(98,14698111115),(105,14698111123),(106,117659959230487),(108,130872492258112076916195359),(109,14698127515),(115,69521278376613707965841523),(116,5030607102133806214299579775705114),(117,765703205178048538),(120,12013887643),(122,9297699507781088051230),(123,1115169304274302409716920557152235135409668102),(124,76171514150199427010551923),(125,12685041819),(126,9298276032308891770979),(128,8301989711202286272545),(129,1121522765482574008),(130,8389558332),(132,569518308734706944346763288598),(133,10537361547),(134,10537361555),(135,1139534415481421978),(136,824252199357120538),(137,7932924204996392861843),(140,76473708481924758013894771),(141,12617924778),(143,11409768509),(145,792357794184659637010892218400),(148,12617859226),(149,12617924762),(150,16980091037),(151,139104060088490),(152,11946770586),(153,103366039781530),(155,12282388594),(156,1400971),(157,12013690994),(158,12282388627),(159,12685041835),(161,7932924208294927843466),(163,12684992669),(164,12684976283),(166,1135043456009134108),(167,704545),(168,68010120953423849584844822),(171,76471494886150560107610227),(172,7896026202250874249246),(173,1288047087694594070),(175,9334899278094081015923),(176,1121520566727778418),(177,123709756244001),(178,124258908299378),(179,100616455241842),(186,1288047087694561294),(187,1288047087694594062),(189,1288059732145463303),(193,67705601940171652054917151),(197,93468824330354),(202,12617859219),(209,136904365744242),(210,873790146729820294),(211,94018043199622),(214,626465670072868126606024441888),(215,873791246241448070),(217,873797843311214726),(220,1139534415480955025),(222,139104932954293),(223,157240565883023),(224,107214464712872),(227,100617327837352),(229,824252201572737178),(231,100616723734642),(232,136349642858526),(233,12282290311),(236,54979071401994),(237,12282126450),(238,623978908260229530410198089862),(239,1017933376915955826),(240,1400975),(241,1400999),(242,139104932823154),(246,103366375325810),(247,101167352037490),(249,833265998031339654),(250,139100369076378),(252,7674750837912398561415),(256,68727597850684),(257,7674696810110234247304),(258,136354274082849),(259,27202085459553152103759887),(261,93469830946951),(266,1121514516997644435),(267,9298276030114297864306),(268,76171477045021203363840114),(270,8302030246898474434674),(275,118209782366343),(277,1135006074090520730),(280,100616723710066),(281,873799495061782666),(282,846776797584769139),(283,14698078355),(285,819754100241612915),(286,103366375194738),(287,1139544862049927371),(288,130305819590771),(289,139103321694241),(293,11437526309087281037343),(295,123709823361177),(297,247615514129579599920585850886),(298,14698299531),(302,118211795402866),(303,815239503753166984),(305,833260500540514458),(310,8080619713534993096718),(312,819748601005752435),(318,139100905734177),(319,124259243548786),(321,139103321825395),(331,1139534411253096476),(334,9150125523854927757336),(340,1121498023584948377),(343,106664104706182),(344,873801692138750066),(345,123709756686493),(347,14351814606019314769930),(350,873798945037435014),(354,8782565635006296249892509514383366),(380,9039940543890756362327),(384,13873091075089707622461),(389,995415378645115026),(397,123708078530705),(399,8389353514),(402,16980385825),(405,9298140915523843317790),(407,203417369485362),(408,13873068562593222656030),(411,563013181447528479),(420,62870083174197565844455560),(421,126458200129735),(422,126457260597382),(424,8302003190656093577248),(444,76473708689102436239024185),(445,13691871370),(456,139103321718941),(460,139104597016748),(463,123707272380444),(471,183623408467982),(475,7018421890459121506004899593445402),(489,104584702257691367991140371),(494,37783359595000189130391584),(496,118211795902578),(500,120410953375858),(504,8486484175187554664563),(507,981901281160478835),(508,1017933926738837618),(521,1035951623783448776),(522,1441218405239021600),(526,409868250168680467),(527,48384350765078),(528,1540278906820018198),(529,1558295504352788506),(532,124258908258418),(558,17594266599438),(561,126458267320529),(576,123709823328401),(578,5755947167478973161532),(580,190221619183642),(584,100617260679225),(597,1116992773347049504),(598,108208011476517646498685018),(601,30790016974870),(602,413),(605,968389380820852888),(606,120410952876146),(612,190221686366234),(619,227),(623,203417369329699),(625,432),(626,420),(627,428),(636,139104932905173),(637,1013430325701976209),(643,1013424278791012509),(644,11409866894),(645,1013426478418247825),(652,1277985),(669,136355080093896),(670,128108541313192),(675,1035947768781045802),(685,15906472108),(687,138553901031526),(693,9335169497371130560627),(701,424),(702,134704335839346),(703,134155586912370),(704,134155586650226),(706,8043591158639566749851),(714,98967590625448),(720,139104933027954),(721,136905641074802),(728,9335169497370795016307),(738,1013431426891710658),(748,16617195862012035563948715911994892294),(750,8302016733896340799603),(760,17594266632214),(762,13651153631026661179442),(764,1139534413803233425),(773,3514655),(775,916151800548384049514618216498),(780,12766128746953533800474),(781,118207701319704),(787,3547423),(797,10201727009),(800,1135044009322422387),(803,116010826260627),(807,3547447),(808,1121514518809747640),(814,80273610948638),(819,1630366293939675178),(820,3547457),(829,1884387),(834,3514703),(841,3514711),(853,9731956875),(855,3514721),(856,136355885244595),(857,56630956449872),(861,3449191),(862,3481959),(866,3416427),(867,3481963),(872,101167352135815),(873,139103322153074),(875,3416435),(876,3449203),(878,7416487435122425118868),(880,10551929453568162258970),(883,98967590600871),(892,6510280736),(894,1630371792303218779),(896,130306826453197),(906,111834124798475051578310686),(922,1035948325248606362),(932,1013393482733314071),(938,136905573933257),(947,9335043393282626437235),(949,139103322202307),(957,1612355194770481239),(968,8389558364),(990,1135006073687965820),(992,9003029041347177382002),(998,1396207697397170198),(1003,14315123814493904920665),(1010,247614305093047990154204168202),(1072,981902930495455347),(1076,124259646742642),(1077,124255217016946),(1094,11807033199946923212832),(1095,123709823754443),(1096,124259109585010),(1107,100617260548153),(1108,990912328974811250),(1114,101167352135703),(1118,981902930294153331),(1123,118211527385238),(1130,32989040082969),(1131,6752269527285920596103),(1138,138553565610017),(1139,139103322202272),(1147,118210990121095),(1149,14765744323),(1156,3416445),(1162,14430003350),(1163,1139547610090455154),(1166,3416411),(1168,64078972100324597892792456),(1176,1035891693687554078),(1178,416),(1179,9297978734809966936118),(1184,1116992767172804638),(1189,1103501769634365555),(1191,1135043453391888414),(1194,12618036865013211652127),(1196,208915598835804),(1197,199019994038346),(1199,9298280535914895179891),(1204,85771570913311),(1207,8389361724),(1209,10551929453568162258958),(1213,1135044010866090099),(1220,136905574105288),(1221,9298276030114096889970),(1223,120410952753266),(1233,1139544861244612796),(1236,851278746333962378),(1243,6174761042),(1245,1441220603993653277),(1252,1585320401255899168),(1258,1139534962821079154),(1261,64987585052536518210691208),(1263,8338910223695174844530),(1266,1396217593001820182),(1283,851280397144834163),(1288,14430126215),(1290,8080637759277235257459),(1291,7674606722724322705543),(1293,123708548259985),(1297,86441553801710807428620317),(1299,15906644173),(1300,17044175241230),(1303,1139547610090717298),(1309,136902688047273),(1318,3514715),(1319,11437373169657520209951),(1324,1135043461982617789),(1331,68725583880218),(1334,1558314196654088221),(1346,12765664862997775466522),(1348,4026990624),(1349,123707273224246),(1359,1013430876397346969),(1362,68727195099178),(1364,1597526),(1386,47834259308566),(1396,136351656902713),(1414,231),(1423,12618090917005437362198),(1424,873796744135131270),(1432,183624549400590),(1433,63779392602162),(1434,53332488618016),(1450,98967590600734),(1453,100063678767134),(1456,15906472107),(1466,120410617364618),(1468,9298172442926768193692),(1471,51989713904173907562283144),(1484,14630346782),(1494,14295900304),(1503,123709756276893),(1505,120960977617100),(1509,1135033558256771143),(1510,1035946125218201734),(1514,981870491076845706),(1516,968375087236792473),(1518,1139540463198101692),(1524,6715263409007521685530),(1530,208915598639133),(1537,101167351849095),(1538,136903225057464),(1543,968389379008577566),(1565,1035926881885814886),(1573,7932973744041330139274),(1575,7158165463545855164550),(1580,12282306727),(1582,138553095848011),(1599,13873068562588792979486),(1608,16712007737),(1614,9150553435097082044446),(1620,8043744286519219970071),(1625,119857237680263),(1649,981883686357368922),(1651,139104932520117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575824 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1de237888f06f5 0x29642c040898936 0x193c12587108117 0x1c9c017870909c6) (w 0x234285808e811b 0x12642e28079007e 0xc0328077093a 0x784061812b0422)) (q (w 0x19406080890052 0x144001806d0002 0x8fc237403f809a 0x12aa028c49b0bca) (w 0x84416b808d09f6 0x1b401f81310252 0x16c201fc001009a 0xde4184404d827e))) (q (q (w 0x4ac16b8065911a 0x464046c4b50cbe 0x23e0608001055e 0x140468a0702ad) (w 0x2360608001011e 0x23e41b8aa51079 0x23c2a386670abd 0x15ec363808d03d6)) (q (w 0x199c3c0408d807e 0x197c03240998f12 0x28e16b8065896a 0x48c000808d0252) (w 0x23401984b50cbe 0x29e05182b0811b 0x28c2f58a2716c1 0x92c39340b98046)))) (q (q (q (w 0xbc271864f0e22 0x35452781508177 0x84405d85f915d2 0x193c05c802f13be) (w 0x19ec053800509c6 0x29e0468001007e 0xc042fc802302b1 0x1e343848b5b1512)) (q (w 0x2e625a86e30f12 0x23401f8001014e 0x3840bd82c4814f 0xa64488028818f) (w 0x3363ef831f0fd9 0x4e415880bf0051 0x33e09f808a8053 0x13a419a83b10125))) (q (q (w 0x24e2408c4b085e 0x24c57487490965 0x84406681390002 0x28441f080cf0256) (w 0x29c01481eb0046 0x24e01f808d0cf6 0x2ba40f48a1b0a75 0x293c2ca8039051a)) (q (w 0x277c10880b10176 0x19ec06080c70386 0x138c32784e70c16 0x24c066802f000a) (w 0x7ac04680010052 0xa601f80a70cf6 0xe63c7831f0f01 0x7ac01f80a70052))))) (q (q (q (q (w 0x32a408e839e8053 0xbc22e817712e6 0x1fb2046c4e70c16 0x1f7c545875714da) (w 0x197c00084150127 0xb5c2738a4d096a 0x405189410252 0x4a416b8033007e)) (q (w 0x289c12040298052 0x29e24d85eb007f 0x2ee3948aa50e45 0x65c49080711421) (w 0x32c3a480bb006e 0x254370802f0be2 0x139c30580a70156 0x34c053c2af00e3))) (q (q (w 0x7ac08a800101b6 0x252a063c0290292 0x6dc02240b5816a 0x16c42fc8267016a) (w 0x2f32022c3990ad6 0x2d618d8a1b1966 0xedc01780450176 0x32c2738a4d0c16)) (q (w 0x4542f8803d0e92 0x31c2bd86c70132 0x40f580c10292 0x19400040458052) (w 0x1d9c08d806585ae 0x11406980010936 0x105439340c78052 0x1d2427d80cd85ae)))) (q (q (q (w 0x34449b87ea81a3 0x28403840d185ae 0x6406882350366 0x40bb85f1013e) (w 0x197c06980c5022a 0x1b64273860b096a 0x36c063804509ca 0x743c640718052)) (q (w 0x1b8c0638071003b 0x1940af4071896a 0x19602280010506 0x3340ca85dd0855) (w 0xbc0658749016a 0x41db80930be2 0x197c0228029022a 0x139c526860b096a))) (q (q (w 0x19400e806500e2 0x35200ec4b50dc6 0xbc5f485f10372 0x1963708710808b) (w 0x114038c5890661 0x27e25a86e31346 0x3540cb803716fd 0xbc032815b0106)) (q (w 0x1e3c4dd874e806f 0x27c01b878d16b6 0x139c271860b0cd2 0x3040a48069055e) (w 0x19ec00e81150002 0xa406980c501b6 0x22a41c78bc2806f 0x2744d4849b0bd6)))))) (q (q (q (q (q (w 0x31406d83e907f2 0x15f43808bc280cb 0x36c4d489a30bd6 0x6b2034c49b018a) (w 0xb5c3c4878d16b6 0x126c034811b008a 0x13ec06a4045822a 0x454034cbe90be2)) (q (w 0x1a4017409d805e 0x19ec032809c80d3 0x27e0008029003a 0x1e3c3a782e71511) (w 0x11404f878d16b6 0x19ec03280db006e 0xde0008029003a 0x9c1c8825f1315))) (q (q (w 0x32c3a4842f0326 0x2e6421140278be2 0xf2454580270f02 0x9fc2148141055e) (w 0x4e408a84e7149a 0x17e4049402781e2 0x2fa42f886e101aa 0xbc2738a4d0c16)) (q (w 0x7ac05c8038808b 0x7433d8027008a 0x40148115006e 0x196051811a804f) (w 0x3ec2f4857d0855 0x17c4065802300ca 0x22c08d4065822a 0xd340f986dc8117)))) (q (q (q (w 0x2c41278cb30192 0x1d24217825d0116 0x32c03d80650126 0x182c00085f102ee) (w 0xa408a84e7149a 0x9fc01b8023004e 0x15fa013c01d0cf6 0x2e6421183c900e2)) (q (w 0x19ec00e80270f02 0x12d437184e7149a 0x9e0148115006e 0xdc022801d0171) (w 0x9c0008029022a 0x299c54f874e803b 0x11d41d8801d0f1e 0x1e0426486b302b2))) (q (q (w 0xbc02287890f1a 0xdc2738a4d004e 0x760008029022a 0x13c2012c0250e11) (w 0x9e0be8bbf0202 0x9f2014c33710bd 0x36c0b140378086 0xc6c10284ec8087)) (q (w 0x74000851902fa 0x1961958788803b 0x1ec38887cd0a11 0x1c6271864f08ba) (w 0x1c204fc3e90205 0x139c52680930e92 0x17c43a4871080e3 0x245c0548a2e8143))))) (q (q (q (q (w 0x11403580a08147 0x2a647b801e8143 0x2a401789550e45 0x1dc24d85c50156) (w 0xf24273869309f6 0x2440f5806716ea 0x7e400f40a98002 0x2f2c5fa82068163)) (q (w 0xbc50a8421012e 0x1ec05d850b0162 0x2a43a485f102ea 0x137c305890908a6) (w 0x171423a89350dae 0x7ac24d80ab092e 0x244060849d00f2 0x2dd41e480770932))) (q (q (w 0x403384e70d26 0x7ac03b849b012a 0x24603380010122 0x4540f58149014d) (w 0x404880d301b6 0x142c27a8722814f 0x17404e84e90136 0x400e80910936)) (q (w 0x1c24105865c80bb 0x57c059805d16aa 0x24406280d30506 0x257a02ec0a70002) (w 0x119c1ef84e90c82 0x1a42f880cb0856 0x15c0ec409b822a 0x13d44dd895b051e)))) (q (q (q (w 0x1ddc04a878f0e9e 0x17404d87850f12 0x24d427186c50cd2 0x24406d801d0002) (w 0x22f41f8846280af 0x1e4154834880bb 0xd7c1b084b10ba2 0x104c27484f1064e)) (q (w 0x13e40f0886100ba 0xbe41cc40918506 0x288c38d409b8256 0x235401882970bf2) (w 0x38404d82d7025a 0xf404c8091005e 0x24d4362801d03d6 0x15c27386930c16))) (q (q (w 0xc603380010506 0x2340b980d902a1 0x10ac0178715008a 0x4c410880af016e) (w 0x138c000803104e2 0xc602b89350dae 0x118c02e840d1311 0xd7c430403d917a)) (q (w 0x104c274832912f6 0x2c7c014405d807a 0x17c0984029811e 0x38401481eb09c6) (w 0x139c349891d0126 0x74018805d005e 0x19402b89350002 0x74000803100ba))))))) (q (q (q (q (q (q (w 0x1cc607403180ae 0xfdc11d865116aa 0x2b420981bd0be2 0xf401f84f90196) (w 0xf61418115009e 0xfe01780450c31 0x247400e8001007a 0xc408a8057126a)) (q (w 0xf402e803e807b 0x24d448e8031022a 0xc602b801d0002 0x135c2d080a300a1) (w 0x13c408384ba807b 0x12f41fc809f043a 0x1d5201fc04707d2 0xe2c12a83c70afa))) (q (q (w 0x13e236846f00ee 0x4e403181dd0561 0x15f42398b750006 0x171411583630b92) (w 0x68c285804f093a 0xe01e84d702c2 0x842ca8079142d 0x8626b80c10272)) (q (w 0x77417f803b0405 0x8611580210252 0x843558083017d 0x28ec2ca40218456) (w 0x1c4201dc0c10552 0x3d410884e301b2 0x66401d812905ae 0x12642e2822b0042)))) (q (q (q (w 0xc27484f1093a 0xbc01e81a30b72 0x7401884d7007e 0x2fa438440038002) (w 0x11c274802f0a16 0x2fc4c780688043 0x45401084670852 0xc06284d702c2)) (q (w 0xee000801d0062 0x162401d87910f1d 0x8423a84670afe 0xc401e84d702c2) (w 0xc08a8001003a 0x7940c5830a8007 0x135c0038a2f0da6 0xb5c0c98350800f))) (q (q (w 0x2622010c12b0456 0x84545403b8eaa 0x118c01d857d0456 0x8601184ed09d2) (w 0x142c1e185a31311 0x2b540828bca8077 0x10a409583c905ae 0x1c401a82ae807b)) (q (w 0x79c0c9834b010e 0x17443838c050a7a 0x9dc13981c3051a 0x162401e82110276) (w 0x13a401d8bad0f82 0x138c327807b09da 0x139c30581091446 0x234022817302a2))))) (q (q (q (q (w 0xc0038021005e 0x7401884d70346 0x279460240358002 0xe4c01e83c70422) (w 0x1624271864f0076 0x1dba01dc8690f82 0x3244139403f92b2 0xf406182110a72)) (q (w 0x13c401f850702ba 0x21a43e085890076 0x424511803508ea 0x2424305864f02a2) (w 0x24d427384e302e6 0x84017808d008a 0xc00384d70346 0x86000801d0062))) (q (q (w 0xe416b81eb0251 0x1dc43c2878f07ba 0xc2dc80070042 0x1e00e80010062) (w 0x28bc369830b03c9 0x64c659834c8043 0x13b4274842f118e 0x2842f880230196)) (q (w 0x1c22011c115008a 0x1e3c533874f0636 0x21ac01080230f02 0x135c0018007022a) (w 0xe000801d0062 0x5f42768497004d 0x2394182896e800f 0x5f42768475064a)))) (q (q (q (w 0xe0008003003b 0x338c61d86fd0f79 0xa6c5ec861a8043 0x4cc16b8a89051a) (w 0x15e407e8b328047 0x2dd411383c90422 0x409c801f00aa 0x1b427286d90e6a)) (q (w 0x344ed401f8006 0xa241a68c5906c2 0x186c03080ef085e 0xb5c544828d0536) (w 0x1cd400f80330252 0xc00084d90016 0x4e40448000801b 0xa741008728803f))) (q (q (w 0xa2a013c0ff09f6 0xaf411b864704c6 0x2dd40608003055e 0x285410b402f8272) (w 0x4e400f802f000a 0x16006867b0006 0x3608786b100a1 0xa6401382010e99)) (q (w 0x340038a890536 0xcc094813105ae 0x9a400080050462 0x13409b40058006) (w 0x1244544400d814a 0x9f42fc8968803f 0x15ec3638099003e 0x165462c814303be)))))) (q (q (q (q (q (w 0x4ac0fa801505ae 0xc33d8001001a 0x4e406081eb000a 0x53418d80ba801b) (w 0x6c119828d1376 0x2c000801701e6 0x138c3348095011e 0x44c15740158006)) (q (w 0x3040f58005002a 0x56001800d0272 0x4dc11e8891019d 0x3433d8003002a) (w 0xf440b68488802b 0x2934349814f0052 0x7a013c08f09ce 0x77c0f5802703c6))) (q (q (w 0xc09582d70cf6 0xc63078718805f 0x19400d854f0a8d 0xd633d800303be) (w 0x19201cc1d30349 0x5433d81df005e 0xbe0018005001a 0xbc15e80170069)) (q (w 0x77c032808f004e 0x7ac09c800d002a 0x3600280030cf6 0x5d400ac07b0a11) (w 0x5c0e88a88802f 0x2c16b80cb01de 0xbc01680e6805f 0x5c04c402d98b2)))) (q (q (q (w 0xa6414481d90196 0x138c3138a89051a 0x5e16b857b0d8e 0xbe09680370001) (w 0xa2460180491641 0x2a241468509002e 0x71c1978c59005e 0x4a409882d70422)) (q (w 0xcc002800100b2 0x3411884e50db2 0x3bc07340178006 0xa3414d861b00c2) (w 0xde08f8a88806b 0x2c011813d006a 0x20ba011c2310066 0x31640e584850096))) (q (q (w 0x4a416b82310386 0x20c35582bc806b 0x84401880350a12 0x5c01184ad0262) (w 0x15ec27286bd0db2 0x1400682310066 0x16001800109b2 0x23c0a780111051)) (q (w 0x1a1434986c70052 0x15ec06582370c16 0x854142809509ce 0x25c0ed82a119ce) (w 0x30403a8595038e 0x36001804103d6 0x4602c81c70261 0xda00bc01d0001))))) (q (q (q (q (w 0x5c09880f9051a 0x10400682310022 0x160018001000a 0x3045ee8a270ab5) (w 0x4600080050292 0x32c5ea82430be1 0x642f8401d822a 0x66273860b02ee)) (q (w 0x26400e81e30515 0x4e40f5857b0d8e 0x4002800301e2 0x78c0a1401d8022) (w 0xc008801d03be 0x1407881390cf6 0x17c4065828a8023 0x34c15781d30086))) (q (q (w 0x1407881150002 0xc0f58011012a 0x5341738484803b 0xabc0e9828a8047) (w 0x32c00d8023021a 0x14c01385f10032 0x45404a801d011e 0xc00280f103d6)) (q (w 0x21ac10c401d8022 0xc008801d042e 0x4600281390cf6 0xc2414686d1189d) (w 0x19a4008811b05ae 0x314069800309c6 0x3ec2d8401d800a 0x5f400e4023814a)))) (q (q (q (w 0x402c802311ce 0x7a013c003000a 0x9c2c28c59005e 0x46c16b80b3025a) (w 0x16400880050046 0x31fa011c0010006 0x59c14680cb0be2 0x9e25a86e303de)) (q (w 0x14640138c590dcd 0x16040e789d50b12 0x402c8023026e 0x4400281150cf6) (w 0x10c00e40238006 0x19200ec0050002 0x22d42f84027993a 0x19a4184828d004e))) (q (q (w 0xb5c08d402789c6 0x440028115004e 0x9e0018023003a 0x6bc10588d70c75) (w 0x55405e81470042 0x42c086817d0006 0x6040a6811b000a 0x4400e8027004a)) (q (w 0x762bd86c70046 0x5da010c94f1261 0x56273860b002a 0x39c2568a670035) (w 0xaf4062810b029a 0x17c400c80cb0222 0x15ec35e8011022a 0x8440108005027a)))))))) (q (q (q (q (q (w 0x660018023003a 0x2a1407485f518b9 0x53c02184ad00b6 0x84401080190016) (w 0x293435e86d9003a 0x4273857b09ca 0x2e0118005022a 0x2c09b88910115)) (q (w 0x4433d80030046 0x2cc373801e8017 0x4602c811b05ae 0x42006c00d0015) (w 0x1422008c041064a 0x31401c828b037e 0x204453401981a6 0x6402e80651512))) (q (q (w 0x34008800505ae 0x139c30580010016 0x5c006811b0006 0x1ac0cc8b788023) (w 0xac12a81df010a 0x22440e7886b05fe 0x440f681a3122e 0x2c00080050cf6)) (q (w 0xaf2008c00d0006 0x454062800701d6 0x3e413c8005001a 0x4dc02081c700b2) (w 0x4400180010016 0x19400b8014800f 0x3e413c800700ba 0x4409b81c700b2)))) (q (q (q (w 0x40028115001a 0x2c34001800b0082 0x2001c0090003 0x3c0004005862e) (w 0x260098000800f 0x2005c3150001 0x203c000400d8f3a 0xc00481a6801f)) (q (w 0x60c1364011800e 0x1423980db1016 0x400380090006 0x100420f40138016) (w 0xcfc3f285d9136e 0xebc09383b9076a 0x3841b78a291662 0x1a4c30583d30d0a))) (q (q (w 0x3c00684e7149a 0x4c5988808802b 0x4e000880b0776 0x36c23a81831669) (w 0xc405847311f6 0x2c00080070012 0xadc07b4003800a 0x1bc0ad841d0fae)) (q (w 0x53c37c8b351392 0xc404836f0d66 0x1abc009807d00fe 0xeec273860b0d0a) (w 0x1df458688151016 0xe000800f001a 0x1d7440f847517e9 0x4159876b11f6))))) (q (q (q (w 0x32c48a4007800a 0x540a7880508ba 0x2aa4000400b8002 0x1acc1298ad48027) (w 0x1fc00980e1067a 0x1c404800b00fa 0x3c3be89351212 0x2012005c001001a)) (q (w 0x20742d8877b005a 0x153409781c10082 0x13d440f854500b2 0x2c3ed81650dfa) (w 0x2424003880906de 0x24d430586bb0d8a 0x205400184e709ca 0x440048001161a))) (w 0x509ae 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h31 h32 h39 h53 h55 h56 h59 h61 h79 h95 h108 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u117 := (R u53 Z2700 53)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575824 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4064,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1109 82),(R u34 Z2128 34),Z3327⟩,⟨Z329,(R Z1388 u95 95),Z2336,Z3682⟩,⟨Z568,(R u32 (R u24 Z1617 24) 32),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨(R u32 Z780 32),(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1259,(R Z2195 u59 59),Z3462⟩,⟨(R u1 Z421 1),Z1424,Z2362,Z3745⟩,⟨Z630,(R u98 Z1730 98),(R u119 Z2633 119),(R Z3911 u8 8)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1959 39),Z2992,Z3995⟩⟩,⟨⟨⟨Z184,Z4134,Z184,Z184⟩,Z1288,Z2233,Z3525⟩,⟨Z489,(R (R Z1473 u31 31) u61 61),Z2381,Z3800⟩,⟨(R Z666 u79 79),(R u39 Z1765 39),(R u53 Z2707 53),Z3931⟩,⟨(R u82 (R Z916 u66 66) 82),Z2052,(R (R Z3092 u59 59) u64 64),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1329 82),(R Z2300 u61 61),Z3615⟩,⟨Z531,Z1510,(R Z2456 u64 64),Z3854⟩,⟨Z718,(R u98 Z1829 98),(R u56 Z2871 56),Z3951⟩,⟨(R u82 Z1000 82),Z2093,Z3220,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1126 u88 88),(R u34 Z2137 34),Z3335⟩,⟨(R (R Z352 u79 79) u103 103),(R (R Z1392 u95 95) u123 123),Z2342,Z3697⟩,⟨Z612,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),(R (R Z3897 u8 8) u79 79)⟩,⟨(R u32 Z787 32),(R u34 Z1922 34),Z2965,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4118,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1265,(R (R Z2218 u108 108) u111 111),Z3488⟩,⟨(R u65 Z440 65),Z1436,Z2367,Z3759⟩,⟨Z634,(R u98 Z1736 98),Z2647,(R Z3917 u8 8)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u39 Z1979 39) u55 55),Z2998,Z3999⟩⟩,⟨⟨⟨Z194,Z4140,Z194,Z194⟩,(R u18 Z1297 18),Z2240,Z3564⟩,⟨(R Z510 u66 66),Z1490,(R u63 (R u39 Z2390 39) 63),Z3823⟩,⟨Z671,Z1792,(R (R (R u53 Z2724 53) u55 55) u61 61),Z3937⟩,⟨(R (R Z940 u20 20) u23 23),Z2064,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4024 u23 23)⟩⟩,⟨⟨(R u65 Z239 65),Z1341,(R (R Z2323 u111 111) u125 125),Z3619⟩,⟨Z542,Z1519,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3866⟩,⟨Z722,Z1852,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3955⟩,⟨(R Z1021 u88 88),Z2102,(R (R Z3226 u125 125) u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4090,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1235,(R u98 Z2160 98),Z3422⟩,⟨(R Z403 u88 88),Z1398,Z2349,Z3719⟩,⟨(R Z616 u108 108),(R u34 (R u1 Z1669 1) 34),Z2597,(R Z3901 u8 8)⟩,⟨Z814,(R u98 Z1938 98),Z2971,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1274,(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨(R u65 Z447 65),Z1447,Z2371,Z3763⟩,⟨Z650,(R u98 Z1742 98),(R u56 Z2664 56),Z3921⟩,⟨(R u82 Z902 82),Z2011,Z3013,Z4006⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4148,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1306 18),Z2247,Z3582⟩,⟨Z518,(R (R Z1497 u95 95) u125 125),(R u63 Z2398 63),Z3830⟩,⟨Z701,(R u34 Z1800 34),(R u56 (R u53 Z2756 53) 56),Z3941⟩,⟨Z952,Z2076,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4028 u23 23)⟩⟩,⟨⟨Z281,(R (R Z1363 u31 31) u59 59),(R Z2327 u125 125),Z3635⟩,⟨Z554,Z1534,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3875⟩,⟨Z729,(R u39 Z1867 39),Z2922,(R Z3961 u79 79)⟩,⟨Z1051,Z2111,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4098,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1247,Z2174,Z3447⟩,⟨(R u1 Z408 1),(R u32 Z1407 32),Z2357,Z3733⟩,⟨Z620,(R u98 (R u65 Z1695 65) 98),(R (R Z2620 u55 55) u59 59),(R Z3907 u8 8)⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1948 98),Z2981,Z3985⟩⟩,⟨⟨⟨Z173,Z4130,Z173,Z173⟩,Z1283,Z2229,Z3517⟩,⟨Z455,Z1464,Z2377,Z3784⟩,⟨Z654,(R u39 Z1752 39),Z2693,Z3926⟩,⟨(R u82 Z909 82),(R u56 (R u39 Z2017 39) 56),Z3071,Z4014⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4152,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1322 82),Z2285,Z3596⟩,⟨Z525,(R u32 Z1501 32),Z2435,Z3837⟩,⟨Z706,(R u34 Z1811 34),(R (R Z2801 u117 117) u120 120),Z3945⟩,⟨Z964,Z2086,(R (R Z3198 u61 61) u64 64),Z4034⟩⟩,⟨⟨(R Z298 u66 66),Z1369,Z2331,Z3644⟩,⟨(R Z561 u79 79),Z1546,(R Z2537 u117 117),Z3881⟩,⟨(R Z749 u31 31),(R (R Z1899 u103 103) u117 117),(R (R Z2938 u59 59) u61 61),(R Z3965 u79 79)⟩,⟨(R Z1072 u117 117),Z2117,Z3321,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4081,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1119 82),(R u34 Z2131 34),Z3328⟩,⟨Z332,(R (R Z1389 u95 95) u123 123),Z2337,Z3684⟩,⟨Z593,(R u32 Z1618 32),(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨Z781,(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4115,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1260,(R Z2196 u59 59),Z3463⟩,⟨(R u1 Z423 1),Z1428,Z2363,Z3749⟩,⟨Z631,(R u98 Z1731 98),Z2636,(R Z3912 u8 8)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1962 39),Z2994,Z3996⟩⟩,⟨⟨⟨Z185,Z4135,Z185,Z185⟩,(R u18 Z1290 18),Z2235,Z3553⟩,⟨Z497,Z1478,(R u39 Z2384 39),Z3801⟩,⟨(R Z667 u79 79),Z1770,(R u53 Z2719 53),Z3932⟩,⟨Z917,Z2055,(R (R Z3093 u59 59) u64 64),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1331 82),(R Z2302 u61 61),Z3616⟩,⟨Z532,(R u32 Z1512 32),(R Z2458 u64 64),Z3858⟩,⟨Z719,(R u98 Z1837 98),(R u56 (R u24 Z2872 24) 56),Z3952⟩,⟨(R u82 Z1010 82),Z2094,Z3222,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4086,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u119 Z1168 119),(R u98 Z2148 98),Z3337⟩,⟨(R Z400 u88 88),(R (R Z1393 u95 95) u123 123),Z2343,Z3703⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),(R Z3898 u8 8)⟩,⟨(R u32 Z789 32),(R u98 Z1932 98),Z2966,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4121,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1267,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3489⟩,⟨(R u65 Z441 65),Z1440,Z2368,Z3760⟩,⟨Z637,(R u98 Z1737 98),(R u56 Z2652 56),Z3918⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R u39 Z1982 39) u55 55),Z3003,Z4000⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4141,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1299 18),Z2241,Z3572⟩,⟨Z512,(R Z1494 u95 95),(R u63 Z2392 63),Z3826⟩,⟨Z675,(R Z1793 u103 103),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3938⟩,⟨Z948,Z2065,(R (R Z3119 u123 123) u128 128),(R Z4025 u23 23)⟩⟩,⟨⟨Z244,Z1343,(R Z2324 u111 111),Z3620⟩,⟨Z546,(R Z1525 u22 22),(R (R Z2483 u108 108) u111 111),Z3868⟩,⟨Z723,(R u39 Z1854 39),Z2912,Z3958⟩,⟨Z1023,Z2103,(R (R Z3227 u125 125) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4091,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1236,(R u98 Z2161 98),Z3424⟩,⟨(R Z404 u88 88),(R u32 Z1400 32),Z2351,Z3722⟩,⟨(R Z617 u108 108),(R u98 (R u65 Z1689 65) 98),(R (R Z2615 u55 55) u59 59),(R Z3902 u8 8)⟩,⟨Z816,(R u98 Z1942 98),Z2972,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1277,Z2224,Z3498⟩,⟨(R u65 Z449 65),Z1452,Z2374,Z3764⟩,⟨Z651,(R u98 (R Z1745 u66 66) 98),(R Z2671 u20 20),(R Z3922 u23 23)⟩,⟨(R u82 Z903 82),(R u39 Z2013 39),Z3015,Z4011⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4149,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1311,Z2276,Z3589⟩,⟨Z519,(R Z1498 u125 125),(R u63 (R u39 Z2399 39) 63),Z3831⟩,⟨Z702,(R u34 Z1801 34),(R u56 Z2767 56),Z3942⟩,⟨Z960,Z2077,(R (R Z3123 u108 108) u128 128),(R Z4031 u23 23)⟩⟩,⟨⟨Z287,(R (R Z1364 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨Z558,Z1535,Z2488,Z3876⟩,⟨Z735,(R u53 (R u39 Z1868 39) 53),(R (R Z2933 u59 59) u61 61),(R Z3962 u79 79)⟩,⟨Z1052,Z2112,Z3317,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1248,Z2179,Z3456⟩,⟨(R u1 Z414 1),(R u32 Z1413 32),Z2358,Z3735⟩,⟨Z621,(R u34 Z1719 34),Z2623,(R Z3908 u8 8)⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1949 98),Z2989,Z3986⟩⟩,⟨⟨⟨Z174,Z4131,Z174,Z174⟩,Z1285,Z2230,Z3519⟩,⟨Z469,(R (R Z1469 u31 31) u61 61),Z2378,Z3787⟩,⟨Z663,Z1754,(R Z2694 u120 120),Z3927⟩,⟨(R u82 Z910 82),(R u56 (R u39 Z2019 39) 56),Z3085,Z4015⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4155,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1323 82),Z2294,Z3602⟩,⟨Z528,(R u32 Z1503 32),Z2446,Z3842⟩,⟨Z707,(R u34 Z1813 34),(R (R Z2802 u117 117) u120 120),Z3947⟩,⟨Z966,Z2088,(R (R Z3199 u61 61) u64 64),Z4037⟩⟩,⟨⟨Z300,Z1370,Z2332,Z3649⟩,⟨(R Z563 u79 79),(R Z1547 u96 96),(R Z2539 u117 117),Z3882⟩,⟨(R Z750 u31 31),(R (R Z1901 u103 103) u117 117),Z2947,(R Z3967 u79 79)⟩,⟨(R Z1074 u117 117),(R u34 Z2119 34),Z3323,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1120 82),(R u34 Z2132 34),Z3331⟩,⟨(R (R Z350 u79 79) u103 103),(R (R Z1390 u95 95) u123 123),Z2339,Z3686⟩,⟨Z594,(R u32 (R u24 Z1620 24) 32),(R u34 (R u18 Z2561 18) 34),(R Z3895 u8 8)⟩,⟨(R u32 Z783 32),(R u34 Z1917 34),(R Z2963 u125 125),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1262,Z2211,Z3465⟩,⟨(R u1 Z424 1),Z1429,Z2364,Z3756⟩,⟨Z632,(R u98 Z1732 98),(R u119 Z2639 119),(R Z3915 u8 8)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1965 39),Z2995,Z3997⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4138,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1293 18),Z2236,Z3559⟩,⟨Z498,Z1479,(R u63 Z2385 63),Z3803⟩,⟨(R Z668 u79 79),Z1780,(R (R (R u53 Z2721 53) u55 55) u61 61),Z3933⟩,⟨Z937,(R (R Z2058 u103 103) u120 120),(R (R Z3094 u59 59) u64 64),(R Z4021 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4167,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1332 82),Z2307,Z3617⟩,⟨Z536,(R u32 Z1513 32),(R Z2459 u64 64),Z3860⟩,⟨Z720,(R u98 Z1838 98),(R u56 (R u24 Z2875 24) 56),Z3953⟩,⟨(R u82 Z1011 82),Z2096,(R (R Z3224 u125 125) u128 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4088,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u119 Z1171 119),(R u98 Z2151 98),Z3339⟩,⟨Z401,Z1394,Z2344,Z3706⟩,⟨(R Z614 u108 108),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),(R Z3899 u8 8)⟩,⟨(R u32 Z793 32),(R u98 Z1936 98),Z2968,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1268,(R (R Z2220 u108 108) u123 123),Z3493⟩,⟨(R u65 Z443 65),(R Z1441 u96 96),Z2369,Z3761⟩,⟨Z640,(R u98 Z1739 98),(R u56 Z2653 56),(R Z3919 u79 79)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R u39 Z1983 39) u55 55),Z3004,Z4002⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4142,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1302 18),Z2242,Z3575⟩,⟨Z513,(R (R Z1495 u95 95) u125 125),(R u63 Z2394 63),Z3827⟩,⟨Z694,(R Z1795 u103 103),Z2753,Z3939⟩,⟨Z949,Z2067,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4026 u23 23)⟩⟩,⟨⟨Z275,Z1344,(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨Z547,Z1532,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3873⟩,⟨Z725,(R u53 (R u39 Z1855 39) 53),Z2920,Z3959⟩,⟨(R u53 Z1043 53),Z2106,(R Z3228 u125 125),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4092,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1241,(R u98 Z2163 98),Z3445⟩,⟨(R Z405 u88 88),(R u32 Z1401 32),Z2354,Z3724⟩,⟨Z618,(R u98 (R u65 Z1692 65) 98),(R (R Z2616 u55 55) u59 59),(R Z3904 u8 8)⟩,⟨Z818,(R u98 Z1943 98),Z2977,Z3983⟩⟩,⟨⟨⟨Z139,Z4126,Z139,Z139⟩,Z1280,Z2226,Z3500⟩,⟨(R u65 Z450 65),Z1453,Z2375,Z3773⟩,⟨Z652,Z1746,Z2681,Z3923⟩,⟨(R u82 Z906 82),(R u56 (R u39 Z2014 39) 56),Z3016,Z4012⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4150,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1316 82),Z2281,Z3591⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),(R u63 Z2401 63),Z3833⟩,⟨Z703,(R u34 Z1802 34),Z2799,(R Z3943 u23 23)⟩,⟨Z961,Z2080,Z3177,(R Z4032 u23 23)⟩⟩,⟨⟨Z288,(R (R Z1366 u31 31) u59 59),Z2329,Z3641⟩,⟨(R Z559 u79 79),Z1536,(R u53 Z2499 53),Z3879⟩,⟨(R Z747 u31 31),(R u53 Z1872 53),(R (R Z2934 u59 59) u61 61),(R (R Z3963 u23 23) u79 79)⟩,⟨Z1057,Z2114,Z3318,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4100,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1251,(R Z2191 u59 59),Z3458⟩,⟨(R u1 Z417 1),(R Z1418 u20 20),Z2359,Z3739⟩,⟨Z622,(R u34 Z1720 34),(R u119 Z2626 119),(R Z3909 u8 8)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),Z2990,Z3990⟩⟩,⟨⟨⟨Z175,Z4132,Z175,Z175⟩,Z1286,Z2231,Z3521⟩,⟨Z486,(R (R Z1470 u31 31) u61 61),Z2379,Z3789⟩,⟨Z664,(R u39 Z1763 39),(R Z2696 u120 120),Z3929⟩,⟨(R u82 Z912 82),(R u56 Z2025 56),Z3087,Z4016⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4156,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1325 82),(R Z2297 u61 61),Z3613⟩,⟨Z529,(R u32 Z1504 32),Z2448,Z3848⟩,⟨Z713,(R u98 Z1826 98),(R u127 (R u119 Z2850 119) 127),Z3948⟩,⟨Z967,Z2089,(R (R Z3200 u61 61) u64 64),Z4039⟩⟩,⟨⟨(R u39 Z315 39),Z1375,Z2333,Z3651⟩,⟨(R Z564 u79 79),(R Z1548 u96 96),Z2541,Z3883⟩,⟨Z777,Z1905,Z2948,(R Z3968 u79 79)⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3324,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1121 82),(R u34 Z2134 34),Z3333⟩,⟨(R (R Z351 u79 79) u103 103),(R Z1391 u123 123),Z2341,Z3688⟩,⟨Z597,(R u32 (R u24 Z1623 24) 32),(R u98 (R u82 Z2577 82) 98),(R Z3896 u8 8)⟩,⟨Z784,(R u34 Z1918 34),(R (R Z2964 u123 123) u125 125),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4117,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1264,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3467⟩,⟨(R u1 Z426 1),Z1430,Z2365,Z3758⟩,⟨Z633,(R u98 Z1735 98),(R Z2644 u123 123),(R Z3916 u8 8)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1971 39),Z2997,Z3998⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4139,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1296 18),Z2239,Z3560⟩,⟨(R Z509 u66 66),Z1481,(R u63 Z2388 63),Z3806⟩,⟨(R Z670 u79 79),Z1781,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3934⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z2060 u103 103) u120 120),(R (R Z3096 u59 59) u64 64),(R Z4023 u23 23)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1334 82),Z2309,Z3618⟩,⟨Z541,(R u32 Z1516 32),(R Z2460 u64 64),Z3861⟩,⟨Z721,(R u98 Z1841 98),(R u56 (R u24 Z2878 24) 56),Z3954⟩,⟨(R u82 Z1012 82),Z2097,(R (R Z3225 u125 125) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4089,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1176 u88 88) u95 95),(R u98 Z2152 98),Z3341⟩,⟨(R Z402 u88 88),(R u32 Z1395 32),Z2345,Z3716⟩,⟨(R Z615 u108 108),(R u34 (R u1 Z1668 1) 34),Z2594,(R (R Z3900 u8 8) u23 23)⟩,⟨(R u32 Z796 32),(R u98 Z1937 98),Z2969,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1273,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3495⟩,⟨(R u65 Z446 65),(R Z1446 u96 96),Z2370,Z3762⟩,⟨Z643,(R u98 Z1740 98),Z2655,Z3920⟩,⟨(R u82 Z901 82),(R (R u39 Z1984 39) u55 55),Z3010,Z4005⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4147,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1303 18),Z2243,Z3579⟩,⟨Z517,(R (R Z1496 u95 95) u125 125),(R u63 (R u39 Z2396 39) 63),Z3829⟩,⟨Z695,Z1799,(R u56 (R u53 Z2755 53) 56),(R Z3940 u79 79)⟩,⟨Z951,Z2070,(R (R Z3121 u108 108) u123 123),(R Z4027 u23 23)⟩⟩,⟨⟨Z276,Z1355,(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨Z548,Z1533,(R (R Z2485 u111 111) u128 128),Z3874⟩,⟨Z726,(R u53 (R u39 Z1866 39) 53),Z2921,Z3960⟩,⟨(R (R Z1044 u22 22) u23 23),Z2109,(R Z3229 u128 128),Z4052⟩⟩⟩,⟨⟨⟨⟨Z88,Z4097,Z88,Z88⟩,Z1242,Z2170,Z3446⟩,⟨Z406,(R u32 Z1406 32),Z2356,Z3726⟩,⟨Z619,(R u98 (R u65 Z1694 65) 98),(R (R Z2619 u55 55) u59 59),(R Z3905 u8 8)⟩,⟨Z821,(R u98 Z1944 98),Z2978,Z3984⟩⟩,⟨⟨⟨Z172,Z4127,Z172,Z172⟩,Z1282,Z2228,Z3505⟩,⟨(R u65 Z452 65),Z1455,Z2376,Z3774⟩,⟨Z653,(R u39 Z1751 39),Z2682,Z3924⟩,⟨(R u82 Z907 82),(R u39 Z2016 39),Z3017,Z4013⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4151,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1319 82),Z2283,Z3595⟩,⟨Z524,Z1500,(R u63 (R u39 Z2402 39) 63),Z3835⟩,⟨Z705,(R u34 Z1810 34),(R (R Z2800 u117 117) u120 120),Z3944⟩,⟨Z963,Z2083,Z3194,(R Z4033 u23 23)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1367 u31 31) u59 59),Z2330,Z3642⟩,⟨(R Z560 u79 79),Z1545,Z2512,Z3880⟩,⟨(R Z748 u31 31),Z1887,(R (R Z2935 u59 59) u61 61),(R Z3964 u79 79)⟩,⟨Z1063,Z2115,Z3319,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4102,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1254,(R Z2193 u59 59),Z3460⟩,⟨(R u1 Z420 1),Z1423,Z2361,Z3741⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),Z2630,(R Z3910 u8 8)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1955,Z2991,Z3992⟩⟩,⟨⟨⟨Z177,Z4133,Z177,Z177⟩,Z1287,Z2232,Z3524⟩,⟨Z488,(R (R Z1471 u31 31) u61 61),Z2380,Z3799⟩,⟨(R Z665 u79 79),(R u39 Z1764 39),(R u53 Z2706 53),Z3930⟩,⟨(R u82 Z914 82),(R u56 Z2028 56),Z3091,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4157,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1328 82),(R Z2299 u61 61),Z3614⟩,⟨Z530,Z1507,Z2453,Z3849⟩,⟨Z716,(R u98 Z1828 98),(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120),Z3950⟩,⟨(R u82 Z998 82),Z2091,(R (R Z3201 u61 61) u64 64),Z4040⟩⟩,⟨⟨(R u39 Z318 39),Z1381,Z2335,Z3680⟩,⟨Z565,(R Z1552 u96 96),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨Z778,(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),(R Z3970 u79 79)⟩,⟨(R u82 Z1108 82),(R u34 Z2125 34),Z3325,Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
