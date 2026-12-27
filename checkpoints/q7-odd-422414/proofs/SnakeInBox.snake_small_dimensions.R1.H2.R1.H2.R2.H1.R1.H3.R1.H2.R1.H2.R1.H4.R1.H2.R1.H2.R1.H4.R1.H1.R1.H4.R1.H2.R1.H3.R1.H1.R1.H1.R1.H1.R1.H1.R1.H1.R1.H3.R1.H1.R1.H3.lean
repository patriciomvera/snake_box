import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2452349 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (lf 1008894837687255184) (lf 119860459298954) (lf 16712016041)) (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 133605092909203) (lf 68727597867093)) (node (node (lf 116558434312338) (lf 15704899690) (lf 116558434312338) (lf 116558434312338)) (lf 66524816023607) (lf 119311441666201) (lf 3547567)) (node (node (lf 981870491076804746) (lf 138552827412566) (lf 981870491076804746) (lf 981870491076804746)) (lf 1135012671898615964) (lf 139103053717661) (lf 3408193))) (node (node (node (lf 4764852231) (lf 3441021) (lf 4764852231) (lf 4764852231)) (lf 1876141) (lf 13758980237) (lf 129758144512202)) (node (node (lf 79174434898054) (lf 12482723870) (lf 79174434898054) (lf 79174434898054)) (lf 96218677297294) (lf 14832804051) (lf 2023667)) (node (node (lf 100615582834823) (lf 138550679928886) (lf 100615582834823) (lf 100615582834823)) (lf 106115288604825) (lf 1558296054712647754) (lf 3522841)) (node (node (lf 121506840682651) (lf 16241279077) (lf 121506840682651) (lf 121506840682651)) (lf 680003) (lf 1585320401323098192) (lf 3342667))) (node (node (node (lf 9740205152083120300038) (lf 119856431841296) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288670247) (lf 53331750412365) (lf 139104127393965)) (node (node (lf 936836693155233928) (lf 12215148598) (lf 936836693155233928) (lf 936836693155233928)) (lf 133602945163411) (lf 122610110882003) (lf 1121531563521933496)) (node (node (lf 101715094446217) (lf 119859653066816) (lf 101715094446217) (lf 101715094446217)) (lf 103366643826858) (lf 999919527894007962) (lf 3309861)) (node (lf 1318945) (lf 12027628456416746422278) (lf 1013430876934635680) (lf 3440987))) (node (node (node (lf 9597722763) (lf 10201096216) (lf 9597722763) (lf 9597722763)) (lf 129204361732267) (lf 1728595) (lf 1666395090623021106)) (node (node (lf 14161191059) (lf 16241279011) (lf 14161191059) (lf 14161191059)) (lf 1396146674501828646) (lf 66526963769431) (lf 139104060407996)) (node (node (lf 32437539397643) (lf 14362001486) (lf 32437539397643) (lf 32437539397643)) (lf 68723839311917) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 53330676293661) (lf 13490512009) (lf 16577798343) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (lf 811043) (lf 6241755211) (lf 15638012073)) (node (node (lf 918828892453707914) (lf 119857237147676) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992683) (lf 1089990970819895442) (lf 136905641320661)) (node (node (lf 17044108140551) (lf 102266795671606) (lf 17044108140551) (lf 17044108140551)) (lf 66524816023605) (lf 136903762026649) (lf 3178765)) (node (node (lf 1286173) (lf 128657491050586) (lf 1286173) (lf 1286173)) (lf 1441187618913452080) (lf 9298167940976811344028) (lf 3522881))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 100617059377319) (lf 15906611405) (lf 129207784521898)) (node (node (lf 44533509398543) (lf 14362001438) (lf 44533509398543) (lf 44533509398543)) (lf 1369121227708629008) (lf 14564368533) (lf 2023607)) (node (node (lf 118209782145159) (lf 117660227125306) (lf 118209782145159) (lf 118209782145159)) (lf 864792845495894168) (lf 122610379350227) (lf 3490077)) (node (node (lf 6936696433977169445004) (lf 16912449637) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11953940565911115726914) (lf 123710025212121) (lf 3211601))) (node (node (node (lf 110511187435657) (lf 128652524994576) (lf 110511187435657) (lf 110511187435657)) (lf 7046832169) (lf 53331750412305) (lf 15906709713)) (node (node (lf 1812111379) (lf 12886237248) (lf 1812111379) (lf 1812111379)) (lf 1089971177395601554) (lf 135804250415303) (lf 68727329235005)) (node (node (lf 7969714099905612644488) (lf 128655746220096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 68725987057755) (lf 3309863)) (node (lf 53328528793629) (lf 117661167575174) (lf 1089999767986790562) (lf 3244381))) (node (node (node (lf 10403045515) (lf 123155503644696) (lf 10403045515) (lf 10403045515)) (lf 129205167055019) (lf 50033618214931) (lf 134706483585203)) (node (node (lf 12013756563) (lf 16912449571) (lf 12013756563) (lf 12013756563)) (lf 101717107957927) (lf 66526963769429) (lf 3162371)) (node (node (lf 32437673615371) (lf 1876046) (lf 32437673615371) (lf 32437673615371)) (lf 106115557187741) (lf 139103322218715) (lf 3178809)) (node (lf 53330676293649) (lf 15638143177) (lf 15235342503) (lf 3244397)))) (node (node (node (node (lf 89070240874630) (lf 3473785) (lf 89070240874630) (lf 89070240874630)) (lf 1859747) (lf 7315529805) (lf 7315742763)) (node (node (lf 17043571204103) (lf 128653330300956) (lf 17043571204103) (lf 17043571204103)) (lf 15906349229) (lf 6241820755) (lf 1135043461982863588)) (node (node (lf 30238650327059) (lf 117659958689846) (lf 30238650327059) (lf 30238650327059)) (lf 66524279021593) (lf 136903761928345) (lf 3522833)) (node (node (lf 51129237069837) (lf 15033213024) (lf 51129237069837) (lf 51129237069837)) (lf 106115490054304) (lf 15101321431) (lf 3227973))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 13355835527) (lf 13355835527)) (lf 12282306727) (lf 44535523106831) (lf 15906726093)) (node (node (lf 82209907429036952849072140) (lf 1875998) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225878470707) (lf 9003002018649834406036) (lf 1693419988130267224)) (node (node (lf 1253401) (lf 15369453626) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 121510733439131) (lf 3440927)) (node (node (lf 8117414155484147122316) (lf 138554169589866) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1745101) (lf 123710025179297) (lf 3359063))) (node (node (node (lf 1138699) (lf 85772107743256) (lf 1138699) (lf 1138699)) (lf 15637749927) (lf 15101206733) (lf 1933520)) (node (node (lf 3422740499) (lf 14362001443) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 9076798002144061571222) (lf 1711436585126035516)) (node (node (lf 7969822190145161560200) (lf 639043) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311931) (lf 68725718605853) (lf 3326251)) (node (lf 35736342749201) (lf 7047094345) (lf 958565) (lf 3440993))) (node (node (node (lf 13624369291) (lf 136349643374616) (lf 13624369291) (lf 13624369291)) (lf 8633859947400709554314) (lf 102158438002440724053245970) (lf 1108019665060905138)) (node (node (lf 1220629) (lf 12886327360) (lf 1220629) (lf 1220629)) (lf 1107986675685277846) (lf 103972048106303450790821912) (lf 3260675)) (node (node (lf 102814874558611) (lf 16912449614) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021021) (lf 139103053766861) (lf 3359035)) (node (lf 106113677893777) (lf 50033081294923) (lf 135255501095078) (lf 3285391)))) (node (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (lf 1384611) (lf 7315496973) (lf 130307900334283)) (node (node (lf 43432789794823) (lf 286750) (lf 43432789794823) (lf 43432789794823)) (lf 11745444006) (lf 5973385237) (lf 16712130803)) (node (node (lf 47832447049751) (lf 15369420854) (lf 47832447049751) (lf 47832447049751)) (lf 136902151184567) (lf 9150593986187708924056) (lf 3211543)) (node (node (lf 85837127663781805736280084) (lf 136354475212896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953518240) (lf 53332555800657) (lf 3162439))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (lf 11745419399) (lf 5302214671) (lf 130307900154029)) (node (node (lf 720655664502898824) (lf 16912449566) (lf 720655664502898824) (lf 720655664502898824)) (lf 92487031301390908245950482) (lf 1540279456911474758) (lf 136905775456473)) (node (node (lf 101715094462613) (lf 138550948364346) (lf 101715094462613) (lf 101715094462613)) (lf 1414162721943142426) (lf 999920078253867210) (lf 3178789)) (node (lf 1288047087694594070) (lf 1630279) (lf 1013431976714764496) (lf 3539287))) (node (node (node (lf 2885804043) (lf 11678187544) (lf 2885804043) (lf 2885804043)) (lf 1400875) (lf 123709085524113) (lf 64329148424243)) (node (node (lf 5570453523) (lf 15033172003) (lf 5570453523) (lf 5570453523)) (lf 4094074901) (lf 1777753) (lf 139104127525053)) (node (node (lf 32437673631771) (lf 15704342595) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860061) (lf 53332555702301) (lf 3277107)) (node (lf 35736342732825) (lf 99135754527527676485877768) (lf 2007269) (lf 3162467))) (node (node (node (lf 42333143965709) (lf 10940022812) (lf 42333143965709) (lf 42333143965709)) (lf 4094009387) (lf 133605361361107) (lf 66528306159701)) (node (node (lf 10182981059645553156114) (lf 14631157850) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737953558581) (lf 123709622509769) (lf 3350935)) (node (node (lf 120409073885339) (lf 15369683030) (lf 120409073885339) (lf 120409073885339)) (lf 139100905906333) (lf 123709890928797) (lf 3506491)) (node (lf 123705863905425) (lf 99740291179273090748661770) (lf 2040041) (lf 3391859))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3309941) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 319523) (lf 128656552321162) (lf 15638012073)) (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 133605361344659) (lf 112434528969722038816768052)) (node (node (lf 116558702747794) (lf 16241770610) (lf 116558702747794) (lf 116558702747794)) (lf 66524279136297) (lf 136903762043033) (lf 3383707)) (node (node (lf 981886983818403986) (lf 123159932829786) (lf 981886983818403986) (lf 981886983818403986)) (lf 1581121) (lf 139103053652125) (lf 3440961))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (lf 125355869667490) (lf 14832771277) (lf 129758144512170)) (node (node (lf 95667176464522) (lf 12885426206) (lf 95667176464522) (lf 95667176464522)) (lf 35737416605713) (lf 16443416787) (lf 16577880279)) (node (node (lf 118207768879239) (lf 105565599039546) (lf 118207768879239) (lf 118207768879239)) (lf 136902151184553) (lf 1558296054712647706) (lf 3244315)) (node (node (lf 121506572230805) (lf 16242221170) (lf 121506572230805) (lf 121506572230805)) (lf 811075) (lf 1585320401323098144) (lf 3359055))) (node (node (node (lf 9740205152083657170950) (lf 123154966773776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3825541159) (lf 44535523155985) (lf 9298226494919463764140)) (node (node (lf 936836693155217544) (lf 12482723875) (lf 936836693155217544) (lf 936836693155217544)) (lf 133603213598867) (lf 119311441748167) (lf 1121531563521802424)) (node (node (lf 119309428007061) (lf 123158187999296) (lf 119309428007061) (lf 119309428007061)) (lf 103366643826842) (lf 1810525) (lf 3326245)) (node (lf 18144022470681) (lf 14430052551) (lf 1859683) (lf 3490139))) (node (node (node (lf 10403029131) (lf 10201186328) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 63227757764691) (lf 135806129692883)) (node (node (lf 10403111059) (lf 16241680498) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828630) (lf 53332287348761) (lf 1139544861982818492)) (node (node (lf 50031738724379) (lf 14630469710) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311901) (lf 105181121531399715324264476) (lf 3424567)) (node (lf 35736342700049) (lf 14564335817) (lf 16577798311) (lf 3228009)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (lf 1368227) (lf 7315497035) (lf 1925227)) (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (lf 11611234445) (lf 1089990970954113170) (lf 139104664576213)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 35737953443865) (lf 136904298930377) (lf 3326221)) (node (node (lf 33537319477275) (lf 133055537627226) (lf 33537319477275) (lf 33537319477275)) (lf 1441187618913452064) (lf 9298167940976811278492) (lf 3547567))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 96218610196615) (lf 15906480269) (lf 1941613)) (node (node (lf 44533509398541) (lf 14630469662) (lf 44533509398541) (lf 44533509398541)) (lf 1466419) (lf 16443482325) (lf 16577650871)) (node (node (lf 819738705199775878) (lf 119859250413626) (lf 819738705199775878) (lf 819738705199775878)) (lf 1116998273120780456) (lf 122610379350219) (lf 3522845)) (node (node (lf 8117288054694580748428) (lf 16913309820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1679561) (lf 123710025212113) (lf 3162451))) (node (node (node (lf 110512261243017) (lf 133050571571216) (lf 110512261243017) (lf 110512261243017)) (lf 7046897705) (lf 53331750395921) (lf 15839592656)) (node (node (lf 3422724115) (lf 1335363) (lf 3422724115) (lf 3422724115)) (lf 1089973376418857106) (lf 122609976631495) (lf 1711436585663037532)) (node (node (lf 7969822190145161576596) (lf 133053792796736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738222026805) (lf 53332555816989) (lf 3326247)) (node (lf 18144022437905) (lf 1646665) (lf 827491) (lf 3318163))) (node (node (node (lf 11476787339) (lf 15369175064) (lf 11476787339) (lf 11476787339)) (lf 129204361715851) (lf 63227757748243) (lf 133605898215603)) (node (node (lf 14161240211) (lf 16912769148) (lf 14161240211) (lf 14161240211)) (lf 101717107957911) (lf 66526963769417) (lf 3187075)) (node (node (lf 50029859659787) (lf 15704342606) (lf 50029859659787) (lf 50029859659787)) (lf 139101174472891) (lf 123709890977949) (lf 3211577)) (node (lf 88521223381137) (lf 14564270217) (lf 135255501324486) (lf 3309933)))) (node (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (lf 368675) (lf 5436448781) (lf 7181459531)) (node (node (lf 43431850270727) (lf 133051376877596) (lf 43431850270727) (lf 43431850270727)) (lf 15906218125) (lf 7852433491) (lf 1117027414004498644)) (node (node (lf 47830836371475) (lf 119858981978166) (lf 47830836371475) (lf 47830836371475)) (lf 94300641436780481642561560) (lf 9150593986187843240136) (lf 3178773)) (node (node (lf 51131384569869) (lf 15369764960) (lf 51131384569869) (lf 51131384569869)) (lf 12953551032) (lf 14967070935) (lf 3260741))) (node (node (node (lf 11208417415) (lf 11678122000) (lf 11208417415) (lf 11208417415)) (lf 11342766215) (lf 5436465167) (lf 15906726061)) (node (node (lf 82209907429036952849072136) (lf 15704342558) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 63225610002451) (lf 1761367) (lf 1693419988130267192)) (node (node (lf 31338296188951) (lf 128655343566906) (lf 31338296188951) (lf 31338296188951)) (lf 1414163272303001642) (lf 122610245066955) (lf 3473695)) (node (node (lf 8117414157133615890572) (lf 136355683172466) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1876173) (lf 123710025113761) (lf 3408215))) (node (node (node (lf 1006739467) (lf 10200793112) (lf 1006739467) (lf 1006739467)) (lf 15637881001) (lf 123709085556881) (lf 1900752)) (node (node (lf 5570224147) (lf 14362632278) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 9076770979996205891734) (lf 139104664527069)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 68725987057749) (lf 3211569)) (node (lf 53328528793617) (lf 5436416009) (lf 1876195) (lf 3490145))) (node (node (node (lf 13624500363) (lf 138548666662936) (lf 13624500363) (lf 13624500363)) (lf 8633913990596238000266) (lf 102158438020455122562727954) (lf 1108019114164240562)) (node (node (lf 15944596496403) (lf 1425475) (lf 15944596496403) (lf 15944596496403)) (lf 1107986675685179542) (lf 123709622509781) (lf 3285391)) (node (node (lf 120407060603027) (lf 119861129461846) (lf 120407060603027) (lf 120407060603027)) (lf 106115557073053) (lf 121510733389981) (lf 3391803)) (node (lf 123705863938193) (lf 58829979623499) (lf 135255098441894) (lf 3309935)))) (node (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (lf 1417379) (lf 14027432139) (lf 130307900334251)) (node (node (lf 9961593089371192508422) (lf 1335326) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 96218677297294) (lf 6241820693) (lf 2040055)) (node (node (lf 84023517546404981246148614) (lf 128655075131446) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101717107875993) (lf 1794139) (lf 3375385)) (node (node (lf 85837127663781805736280076) (lf 138553498501216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115490054304) (lf 53332555800609) (lf 3211591))) (node (node (node (lf 13745036271623) (lf 9664225296) (lf 13745036271623) (lf 13745036271623)) (lf 12282290311) (lf 5302181903) (lf 16980484301)) (node (node (lf 7674566190327676371080) (lf 1425443) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92487031319405306755432466) (lf 1540279456911474710) (lf 136905641238745)) (node (node (lf 101715631349911) (lf 12885450816) (lf 101715631349911) (lf 101715631349911)) (lf 103916399648939) (lf 999920078253867162) (lf 3195173)) (node (lf 1288047087694594062) (lf 47834058006599) (lf 1013431976714764448) (lf 3293529))) (node (node (node (lf 5033287691) (lf 100065759117336) (lf 5033287691) (lf 5033287691)) (lf 10994736873683535806474) (lf 14027399313) (lf 1666395641519816786)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 53332287348821) (lf 139104597410012)) (node (node (lf 50029859676187) (lf 16241279043) (lf 50029859676187) (lf 50029859676187)) (lf 35738221977629) (lf 68725987057693) (lf 3309875)) (node (lf 53328528777241) (lf 14027399367) (lf 16577798371) (lf 3260771))) (node (node (node (lf 9887797121270329483274) (lf 11678220316) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3020251149) (lf 120410819158163) (lf 66528306159669)) (node (node (lf 86321931657363) (lf 15033811040) (lf 86321931657363) (lf 86321931657363)) (lf 66524279136309) (lf 136904298930391) (lf 3416479)) (node (node (lf 120409073868947) (lf 128657222615126) (lf 120409073868947) (lf 120409073868947)) (lf 864795044787617948) (lf 139103322218701) (lf 3522875)) (node (lf 123708011454617) (lf 129207314784459) (lf 1908937) (lf 3424627))))) (node (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (lf 352291) (lf 1679437) (lf 16712016073)) (node (node (lf 112711552966797) (lf 10469621788) (lf 112711552966797) (lf 112711552966797)) (lf 7315365933) (lf 981902380739747986) (lf 112434676543674628493180980)) (node (node (lf 1237015) (lf 16644423800) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 136904298930389) (lf 3211529)) (node (node (lf 981886983818403978) (lf 14630559834) (lf 981886983818403978) (lf 981886983818403978)) (lf 35738222010417) (lf 9298167940976811344076) (lf 3473729))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 15906513101) (lf 129758144315562)) (node (node (lf 95667176464518) (lf 548894) (lf 95667176464518) (lf 95667176464518)) (lf 35737416572945) (lf 14832836821) (lf 16577880247)) (node (node (lf 118209782161559) (lf 12482797626) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184537) (lf 1558296054712582170) (lf 3375389)) (node (node (lf 121508719763613) (lf 16643981413) (lf 121508719763613) (lf 121508719763613)) (lf 630857) (lf 1585320401323032608) (lf 3440975))) (node (node (node (lf 84122371432583) (lf 9664503824) (lf 84122371432583) (lf 84122371432583)) (lf 3825606697) (lf 53331750412361) (lf 876623)) (node (node (lf 1204243) (lf 12483584058) (lf 1204243) (lf 1204243)) (lf 837769598262853778) (lf 135804250415315) (lf 1121531562716496056)) (node (node (lf 119309428007049) (lf 12885729344) (lf 119309428007049) (lf 119309428007049)) (lf 103366643761306) (lf 53332555817045) (lf 3162407)) (node (lf 18144022470673) (lf 13490512007) (lf 13060772240729089523746) (lf 3539291))) (node (node (node (lf 11476770955) (lf 117657945423896) (lf 11476770955) (lf 11476770955)) (lf 129204227498123) (lf 63228026200147) (lf 134706483716307)) (node (node (lf 12013723795) (lf 16643981347) (lf 12013723795) (lf 12013723795)) (lf 1396146674501730326) (lf 66526426882121) (lf 2023647)) (node (node (lf 32437673615379) (lf 15033172046) (lf 32437673615379) (lf 32437673615379)) (lf 68723570745373) (lf 123709890978005) (lf 3506487)) (node (lf 53328528744465) (lf 15638077641) (lf 15637995687) (lf 3309929)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (lf 1400995) (lf 5167996941) (lf 7315742819)) (node (node (lf 17043571204107) (lf 10469810204) (lf 17043571204107) (lf 17043571204107)) (lf 15906218155) (lf 1744981) (lf 139104933028053)) (node (node (lf 47830836387863) (lf 12214362166) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023593) (lf 123709622395033) (lf 3244303)) (node (node (lf 51129505521691) (lf 136354072559706) (lf 51129505521691) (lf 51129505521691)) (lf 1441187618913386528) (lf 9298154428528259072156) (lf 3178821))) (node (node (node (lf 10134610055) (lf 9663922192) (lf 10134610055) (lf 10134610055)) (lf 11745435815) (lf 5436465227) (lf 13429720636300764741676)) (node (node (lf 44533509398537) (lf 15033171998) (lf 44533509398537) (lf 44533509398537)) (lf 63225610018867) (lf 14832803989) (lf 2039929)) (node (node (lf 963853893275631750) (lf 123157785346106) (lf 963853893275631750) (lf 963853893275631750)) (lf 1116994424628641944) (lf 122610379350171) (lf 3359007)) (node (node (lf 8117414157133615939732) (lf 133056611369066) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1745097) (lf 123710025212065) (lf 3277139))) (node (node (node (lf 900812294115631238) (lf 136349106503696) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416524455) (lf 53331750363153) (lf 1933544)) (node (node (lf 5570207763) (lf 639011) (lf 5570207763) (lf 5570207763)) (lf 3825639475) (lf 122609976533143) (lf 1711436585663037500)) (node (node (lf 7969822186296669536392) (lf 136352327729216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738222026797) (lf 68725718605909) (lf 3244331)) (node (lf 35736342749209) (lf 5436416071) (lf 860261) (lf 3375457))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 63228026183699) (lf 1108019665061036242)) (node (node (lf 14161436819) (lf 12215238710) (lf 14161436819) (lf 14161436819)) (lf 101717107859607) (lf 66526963769369) (lf 3195139)) (node (node (lf 50031738740763) (lf 16241279054) (lf 50031738740763) (lf 50031738740763)) (lf 103916399599773) (lf 139103053766869) (lf 3309881)) (node (lf 106113677893785) (lf 15638012041) (lf 135255501324454) (lf 3342701)))) (node (node (node (node (lf 1006706695) (lf 3539321) (lf 1006706695) (lf 1006706695)) (lf 368681) (lf 7315628109) (lf 7181459499)) (node (node (lf 43432789811215) (lf 136349911810076) (lf 43432789811215) (lf 43432789811215)) (lf 96218744414351) (lf 6241853525) (lf 1135041812513980628)) (node (node (lf 30238650327047) (lf 123157516910646) (lf 30238650327047) (lf 30238650327047)) (lf 106115288719529) (lf 8265118743802991411352) (lf 3277077)) (node (node (lf 85835946946058649289785356) (lf 128657893703776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115490054304) (lf 123160269373654) (lf 3293509))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 100617059360903) (lf 5302214727) (lf 139104127639757)) (node (node (lf 114908697059465) (lf 16241279006) (lf 114908697059465) (lf 114908697059465)) (lf 63225878437907) (lf 48934106488855) (lf 1693419988130136120)) (node (node (lf 84628054252200188107210772) (lf 133053390143546) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1414163272303001626) (lf 122610245066907) (lf 3490079)) (node (node (lf 18144022421519) (lf 138554706460786) (lf 18144022421519) (lf 18144022421519)) (lf 1876181) (lf 123709890896033) (lf 3424599))) (node (node (node (lf 2885787659) (lf 10200834072) (lf 2885787659) (lf 2885787659)) (lf 15637749897) (lf 14027432081) (lf 15839592656)) (node (node (lf 3422773267) (lf 14630469667) (lf 3422773267) (lf 3422773267)) (lf 3825639445) (lf 9076798002144061472918) (lf 139104664527037)) (node (node (lf 17044376608787) (lf 14630469699) (lf 17044376608787) (lf 17044376608787)) (lf 33539064438813) (lf 53332555767837) (lf 3244337)) (node (lf 53330676293663) (lf 7047159881) (lf 1908965) (lf 3514795))) (node (node (node (lf 15944059559947) (lf 10469228572) (lf 15944059559947) (lf 15944059559947)) (lf 1417261) (lf 120410953392339) (lf 2007157)) (node (node (lf 46731190542357) (lf 1425486) (lf 46731190542357) (lf 46731190542357)) (lf 1107986125593821334) (lf 136903762043093) (lf 3293443)) (node (node (lf 102814874558603) (lf 123159664394326) (lf 102814874558603) (lf 102814874558603)) (lf 139101174472877) (lf 139103053766813) (lf 3440955)) (node (lf 123708011454621) (lf 58829979639883) (lf 1908841) (lf 3482023)))) (node (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (lf 1417385) (lf 14832738507) (lf 130307900137643)) (node (node (lf 96216999387275) (lf 1425438) (lf 96216999387275) (lf 96216999387275)) (lf 11745443982) (lf 7852433429) (lf 16712130775)) (node (node (lf 100615582834835) (lf 133053121708086) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297257) (lf 51133398212635) (lf 3424537)) (node (node (lf 85837127663781805736230924) (lf 15704342629) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 581699) (lf 53332555735073) (lf 3457353))) (node (node (node (lf 22541129293831) (lf 9664315408) (lf 22541129293831) (lf 22541129293831)) (lf 6715398561535624495238) (lf 12322785372643846045710) (lf 16980484269)) (node (node (lf 936828446616682632) (lf 1425571) (lf 936828446616682632) (lf 936828446616682632)) (lf 102816619585683) (lf 1540279456911376406) (lf 136905641238713)) (node (node (lf 101715094462601) (lf 12885540928) (lf 101715094462601) (lf 101715094462601)) (lf 103916399583387) (lf 999920078253801626) (lf 3227941)) (node (lf 1288047087694561294) (lf 43435608825863) (lf 1013431976714698912) (lf 3359067))) (node (node (node (lf 2885902347) (lf 102264782405656) (lf 2885902347) (lf 2885902347)) (lf 102816082665643) (lf 15101206673) (lf 1666395641519816754)) (node (node (lf 10403094675) (lf 15704342563) (lf 10403094675) (lf 10403094675)) (lf 31339772796951) (lf 66526426882133) (lf 139104597409980)) (node (node (lf 32437539397651) (lf 16643981379) (lf 32437539397651) (lf 32437539397651)) (lf 68723839311925) (lf 68725718491165) (lf 3326259)) (node (lf 35736342732817) (lf 14564270279) (lf 15638225095) (lf 3309923))) (node (node (node (lf 9887797121271134789642) (lf 100066027552796) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315234859) (lf 133605361377491) (lf 68727329415253)) (node (node (lf 117108257235091) (lf 1425509) (lf 117108257235091) (lf 117108257235091)) (lf 35737953558569) (lf 123709622509721) (lf 3449251)) (node (node (lf 120409073868939) (lf 133055269191766) (lf 120409073868939) (lf 120409073868939)) (lf 1135012671898730668) (lf 123709890863261) (lf 3350935)) (node (lf 123708011454609) (lf 129206375243915) (lf 1908905) (lf 3473779))))) (node (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 417827) (lf 5436448843) (lf 16712016041)) (node (node (lf 918828891648401546) (lf 117658213859356) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234829) (lf 1089988771796639890) (lf 139104933028083)) (node (node (lf 17044108140563) (lf 16912859260) (lf 17044108140563) (lf 17044108140563)) (lf 35737953542169) (lf 123709622493337) (lf 3260681)) (node (node (lf 981886983751221386) (lf 15369715802) (lf 981886983751221386) (lf 981886983751221386)) (lf 35738222010401) (lf 8265136760400524181660) (lf 3506497))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 1324080283297005574) (lf 14027432077) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 639006) (lf 1187857) (lf 1187857)) (lf 1369129474381414440) (lf 16443449557) (lf 2023639)) (node (node (lf 118209782145171) (lf 12482887738) (lf 118209782145171) (lf 118209782145171)) (lf 136901614182553) (lf 1558295504352788506) (lf 3391773)) (node (node (lf 121508719730837) (lf 16644874360) (lf 121508719730837) (lf 121508719730837)) (lf 696393) (lf 1585320401054597152) (lf 3457359))) (node (node (node (lf 92919001391241) (lf 15369109520) (lf 92919001391241) (lf 92919001391241)) (lf 3288670217) (lf 44535523123217) (lf 24562712654)) (node (node (lf 1543675923) (lf 12885426211) (lf 1543675923) (lf 1543675923)) (lf 1089973376620322978) (lf 122610110881991) (lf 2072701)) (node (node (lf 6789122479188201341064) (lf 15369502784) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 102816283967642) (lf 53332555817037) (lf 3211559)) (node (lf 35736342749213) (lf 14430036103) (lf 16309379299) (lf 3178845))) (node (node (node (lf 13624254603) (lf 119856968712216) (lf 13624254603) (lf 13624254603)) (lf 102816082649227) (lf 63228026216531) (lf 134706483716275)) (node (node (lf 14161207443) (lf 16644333688) (lf 14161207443) (lf 14161207443)) (lf 1396146124410372118) (lf 66526426882073) (lf 2015454)) (node (node (lf 50029859659795) (lf 827470) (lf 50029859659795) (lf 50029859659795)) (lf 106115557187757) (lf 123709890977997) (lf 3522871)) (node (lf 53330676293657) (lf 14027399305) (lf 16577749159) (lf 3342697)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 6241787981) (lf 7315742795)) (node (node (lf 43431850270731) (lf 15369207836) (lf 43431850270731) (lf 43431850270731)) (lf 12684992653) (lf 5973385299) (lf 9298276040563618513108)) (node (node (lf 47832447000599) (lf 12214452278) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023577) (lf 136904298930329) (lf 3457297)) (node (node (lf 51129237069845) (lf 138553095848026) (lf 51129237069845) (lf 51129237069845)) (lf 1441187618644951072) (lf 15101321435) (lf 3195205))) (node (node (node (lf 11208351879) (lf 9663963152) (lf 11208351879) (lf 11208351879)) (lf 100616656707719) (lf 5436465223) (lf 16980484331)) (node (node (lf 82209907356971112272592904) (lf 827422) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 63225878454323) (lf 16443416725) (lf 66528305946681)) (node (node (lf 963870385950048390) (lf 12483076154) (lf 963870385950048390) (lf 963870385950048390)) (lf 1116998273120665752) (lf 121510733439179) (lf 3408159)) (node (node (lf 8117414157133615939724) (lf 136355146301546) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1876169) (lf 123710025179345) (lf 3342675))) (node (node (node (lf 900812294652502150) (lf 138548129792016) (lf 900812294652502150) (lf 900812294652502150)) (lf 11342766217) (lf 12396576851988690042896) (lf 15839592656)) (node (node (lf 1812127763) (lf 1335374) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 9076798002144061571270) (lf 1711436585662906428)) (node (node (lf 7969822190145161576584) (lf 138551351017536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738222026781) (lf 68725718605901) (lf 3309867)) (node (lf 53328528793625) (lf 5973352521) (lf 893029) (lf 3408225))) (node (node (node (lf 11476885643) (lf 133051108442136) (lf 11476885643) (lf 11476885643)) (lf 6862972516324592599178) (lf 102157552558725185994768402) (lf 1108019665061036210)) (node (node (lf 7748434236364146507923) (lf 12483674170) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107986675685277862) (lf 66526426767385) (lf 3227907)) (node (node (lf 85232590957988797898440714) (lf 16643981390) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 139100906021037) (lf 121510733455517) (lf 3326265)) (node (lf 123705863938201) (lf 1663051) (lf 127558517047462) (lf 3211631)))) (node (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (lf 10773348927599370633250) (lf 6241755149) (lf 7181262891)) (node (node (lf 43432789794827) (lf 138548935098396) (lf 43432789794827) (lf 43432789794827)) (lf 96218677297294) (lf 7852466261) (lf 1135043461982748884)) (node (node (lf 47830836371463) (lf 12214640694) (lf 47830836371463) (lf 47830836371463)) (lf 106115288719513) (lf 9150562459341049888920) (lf 3326229)) (node (node (lf 85837127537679366701088780) (lf 133055940280416) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12953551008) (lf 1843297) (lf 3342661))) (node (node (node (lf 13356032135) (lf 102264245534736) (lf 13356032135) (lf 13356032135)) (lf 12282355879) (lf 43435743043599) (lf 139104127639725)) (node (node (lf 114909770817679) (lf 16643981342) (lf 114909770817679) (lf 114909770817679)) (lf 92484965266054652776169490) (lf 47834326425623) (lf 1693419987324829752)) (node (node (lf 84628054252200188107210760) (lf 136351925076026) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1414163272302936090) (lf 122610245001371) (lf 3522847)) (node (node (lf 17044242358287) (lf 138555109113976) (lf 17044242358287) (lf 17044242358287)) (lf 125358554317000) (lf 123709622460577) (lf 3490135))) (node (node (node (lf 1812062219) (lf 10939990040) (lf 1812062219) (lf 1812062219)) (lf 1044936279962468488) (lf 15101206729) (lf 1990771)) (node (node (lf 5570256915) (lf 14631067738) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 9076798001593970114710) (lf 139104664395965)) (node (node (lf 17044376608779) (lf 15033172035) (lf 17044376608779) (lf 17044376608779)) (lf 68723570860077) (lf 68725987057741) (lf 3162419)) (node (lf 18143888220177) (lf 7047028745) (lf 1941733) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 10469269532) (lf 24740957921293) (lf 24740957921293)) (lf 3288703019) (lf 133605092925651) (lf 68727597867123)) (node (node (lf 10182981059645284720658) (lf 14362722390) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1515577) (lf 119311441764505) (lf 3326211)) (node (node (lf 120407060603019) (lf 14362124374) (lf 120407060603019) (lf 120407060603019)) (lf 139101174472861) (lf 139103322218709) (lf 3473723)) (node (lf 106113677861009) (lf 50033081278475) (lf 1621353596925313064) (lf 3359091)))) (node (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (lf 1876137) (lf 15906480331) (lf 129207851638955)) (node (node (lf 96216999387271) (lf 12214255646) (lf 96216999387271) (lf 96216999387271)) (lf 11745411214) (lf 14564368595) (lf 16712130743)) (node (node (lf 118207768879251) (lf 136351656640566) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297241) (lf 50033349713947) (lf 3490073)) (node (node (lf 103914654638235) (lf 15705350250) (lf 103914654638235) (lf 103914654638235)) (lf 614467) (lf 53332287299617) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 117657408552976) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 1712209) (lf 15906480301)) (node (node (lf 936836693155233932) (lf 12214255651) (lf 936836693155233932) (lf 936836693155233932)) (lf 133603213631667) (lf 1540278906820018198) (lf 1121531563521933528)) (node (node (lf 119309428007063) (lf 117660629778496) (lf 119309428007063) (lf 119309428007063)) (lf 102816351084699) (lf 990912328639266970) (lf 3260709)) (node (lf 1288046537603203086) (lf 47834057990151) (lf 1013431976446263456) (lf 3391835))) (node (node (node (lf 5033517067) (lf 105563317338136) (lf 5033517067) (lf 5033517067)) (lf 96218878664843) (lf 1008921229187940496) (lf 1666395641519685682)) (node (node (lf 12013707411) (lf 15704809578) (lf 12013707411) (lf 12013707411)) (lf 11437233557518980268054) (lf 53332287348809) (lf 139104597278908)) (node (node (lf 50029725442067) (lf 16912449603) (lf 50029725442067) (lf 50029725442067)) (lf 35738221912093) (lf 105180088500219139439820828) (lf 3359031)) (node (lf 53328528777233) (lf 15638012103) (lf 15638225063) (lf 3342691))) (node (node (node (lf 86321394720907) (lf 102265050841116) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 120410953375891) (lf 68727329415221)) (node (node (lf 117108525703317) (lf 1876142) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558553) (lf 136903762043081) (lf 3514795)) (node (node (lf 837755303000948874) (lf 136353804124246) (lf 837755303000948874) (lf 837755303000948874)) (lf 1135011022429847708) (lf 139103322218653) (lf 3375425)) (node (lf 864779649611399312) (lf 129207314768011) (lf 16712016073) (lf 3506547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb24dcc3e3076d 0x26ee3bf872d904e 0x5b40dc49bd8372 0x1e263808788937f) (w 0x1bfc3c349c1871e 0xd0a4e1c735071e 0x203c40649c582a6 0x17aa4e4c783138f)) (q (w 0x14041db49cb8b8e 0x273640787d08a03 0x1ad42d389cf901a 0x274e0ea85a693a3) (w 0x6f44eac72d0f99 0x2766413880893af 0x1d023b8c8270ee1 0xea410b87950f96))) (q (q (w 0x27664ec875e93b7 0x26e24eec2f705e1 0x1bfc40949df8836 0x1cde380873693c3) (w 0xd024f1c2690541 0x4644df49e5857e 0xe2c1a7888893cf 0x227413488a093d3)) (q (w 0x27b60b681ba93d7 0x74442149ef83aa 0xb0c00849f183aa 0x205c3ab49f3841e) (w 0x85c15c87390eaf 0x27de18082e093eb 0x18921c4c3510711 0x18cc4fcc29d00da)))) (q (q (q (w 0xd244e249fb84c2 0x73c08581bc938b 0xa2414686dc93fb 0x28063b8877e93ff) (w 0x7541a8838b0666 0x250c2b4894e9407 0x18bc3254a059282 0x28262fc864c940f)) (q (w 0x16ec2de849f13bd 0x277e2c7853d0a76 0xea43e488070f21 0x8dc2f6455f8abe) (w 0x19c2506c5f91417 0x26ec0de4a0f8d0e 0x1e4a509c38d1423 0x1f3a50ac7150fe2))) (q (q (w 0x1b9a50bc81d103e 0x234c0084a198d4e 0x287617b81509437 0x22e2381c7031035) (w 0x1f4a50fc8a306ee 0x288e3c38a218faa 0x1fd43d34a258b4a 0x289e22b85be8f4f)) (q (w 0x16923b1c6fd0ec5 0x207c3c04a2993aa 0x5dc0084a2b903a 0x209c3de4a2d82e6) (w 0x1de2518c7cd145f 0x207c3b94a338dfe 0x1f0a51bc72f146b 0x28b44954a339466))))) (q (q (q (q (w 0x235c0084a2d918a 0x5e40b8817511af 0x28bc40d4a2d945a 0x28ee47580109473) (w 0x42464c8c90021 0x231400848db91b6 0xea450a80f6918b 0x15ec2bb83b6942b)) (q (w 0x28fe1ba8396947b 0x1402520c3210445 0x8dc14c450189ee 0x2916511838c9487) (w 0x60e0c2800b0305 0xb920c2c8270ebd 0x278435a475f93b2 0x291e4e486b493c3))) (q (q (w 0xbc2524c1850efd 0xaac19a4a4b8d56 0x293e37f8764949b 0x1b6a528c73505ca) (w 0x1ed2529c5d70bb2 0x295e3988a55901e 0x209c3d84a59897a 0x1cc252dc8090f63)) (q (w 0x293c1734a5d8ec6 0x29861588a5f8e6a 0x42531c0e3025d 0x27843db48c19182) (w 0x2444180897e93c3 0x8dc17a4a65927e 0x29a62b883b694cf 0x245448884e1123d)))) (q (q (q (w 0x29b63d887cc94d7 0x1cd2537c81f1039 0xc044cc46ff8dfe 0x1cea39ac9151286) (w 0x1dae10b876b1032 0xdac4d588eb1481 0x1bcc3ac4a7186ce 0x88a379c73f0576)) (q (w 0xea239fc97911a6 0x83c1a048d38f1a 0x176436e4a73841a 0x29cc5208a758bae) (w 0x26ac475822294e7 0x29de1908a7311d7 0x1be610b86f90e85 0x1b0a3a1c6a50dcd))) (q (q (w 0x16443734a798d0e 0x29f61b3839294f7 0xd0a53fc5d90cdd 0x1bc1a04a8186d6) (w 0x9a414c4a838686 0x2a1e1348624950b 0xcd4544ca350ec1 0x2a36343866e9517)) (q (w 0x1e8a547c5c70c45 0x115c51e47a3904e 0x2a4e40f87be9523 0x171c3394a958f66) (w 0x2a662338522952f 0x2a6e34c86870d7d 0x17c254ec7a70e65 0xe6254fc22d0bfa)))))) (q (q (q (q (q (w 0x69c0814aa183f6 0x29640de4aa3895a 0x2a8e06d8aa2954b 0xa82553c2370be1) (w 0x19144594aa9846e 0xd3c44b4aab914e 0xd3c49a4aad86a2 0xd8c4834aaf9126)) (q (w 0xd8c4d84ab190f6 0x270c0de4ab39122 0x2ade45e8010956b 0x37425681a30205) (w 0x233e46780109573 0x2aee2e985d90cd9 0xa7a55ec2670539 0x17643604abf8452))) (q (q (w 0xfa43294ac18baa 0x18942e44ac387c6 0x13844824ac580e2 0x15444c14ac791ee) (w 0x1892564c88b1336 0xcb2565c2890522 0x1dcc1994acd843a 0x1fee40787fa8ee7)) (q (w 0x1ac05c4acf8eea 0x209c3fb4ad180ca 0x2b5610e832a95a7 0x2b5e3678a2b0715) (w 0x1d8256cca2b0d9d 0x1fda56dc7f9103e 0x1bf441047038e06 0x190a37ec80d0d9e)))) (q (q (q (w 0x1a844be47f78bae 0x29bc4054add8d4e 0xe2a56fc6b30d96 0x280419a4ae18efe) (w 0x1ba2572c38b15c7 0xc39c8ae7902e 0x17d43594ae9842e 0x19e633c86b495d7)) (q (w 0x22da576c4ed0d69 0x207c3fc4aef8cee 0x1a6c353897e8ff3 0x26bc180894895e3) (w 0x2bbe57788b895e7 0x1ba637586e90005 0x1ada375c6770cbd 0x21c257ac2e513b2))) (q (q (w 0x23c257bc2ff0602 0x1dea57cc8ed0602 0x18ac36847018e02 0x2bee33b86ce8ef7) (w 0x206a576c30515d9 0x1c43144afd8ee2 0xf9422f4aff80de 0x18a2580c64d0ca2)) (q (w 0x1ada581c06b00da 0x18bc3114b05939e 0x2c2601b829e960f 0x1b7a585c2690539) (w 0xb82586c6750692 0x18bc36d4b0f9512 0x2c4e18088a29623 0x29a258ac2b10cc1))))) (q (q (q (q (w 0x129c3494a698ada 0x2c66146829c962f 0xcd258dc2890539 0xc541c94b1d8562) (w 0x2c862fd864a963f 0x1b82591c62b0c95 0x205c3d54b258956 0x1ad2593c78d0f57)) (q (w 0x205c3cf4b298cea 0x2cae33b89708f3f 0x1b7a596c5f50d6d 0x8941724b2f86d6) (w 0x2cce182894c9663 0xeda59ac47d0a81 0xd644404b378ace 0x1d7e3af86b29673))) (q (q (w 0x2cee019803709ad 0x14e259ec4a5076d 0x1bec3b94b3f8ace 0xeda37dc76104b2) (w 0x13e41db4773894e 0x142c1db4b4189e6 0x2d1610e832e9687 0x2cda5a3c6950d7d)) (q (w 0x139c35a4b378aca 0x2d2e15583469693 0x425a6c291072d 0x2b9c3c6485790ae) (w 0x1a5a3c6c3a90006 0x86400846d78dae 0x2b9e22b83b68433 0x2d3e35f85d9168d)))) (q (q (q (w 0x2d462df84230b75 0x2d4e1d583b10a2e 0x16ea5aac2bf068d 0x1b825abc5bd07c6) (w 0x129c36d4b598692 0x25cc0b1888696b7 0x2d7e1ee83c896bb 0x162a522ca450b45)) (q (w 0xbd22c4c5890762 0x88a2c5c2bf0d4a 0xbc417a8263049a 0x2d8615f86a5068e) (w 0x19b25b1c6a30dcd 0x11e429d8b658956 0x29e634c8a7896cf 0x1b0a5b4c5690dbd))) (q (q (w 0x85a5b5c6bf04a6 0xa1c4ed46f38de6 0xc24186849d0832 0x6640cd86cf0da2) (w 0x1dfc392881b0716 0x2dbe4ea85a296db 0x107429d4b718372 0x4340dc4b738a82)) (q (w 0x2dde15f867296eb 0x6ea5bcc81f0e5d 0xd440e88335146e 0xfc188813696f7) (w 0xfc41fb878c807f 0xd8c0ad8b6c8623 0xf6c2f84b6d838e 0x28dc19b4b7d87ca))))))) (q (q (q (q (q (q (w 0x2e060ac8b7516ff 0x14ec29c80710805 0xb8c52e81bc9707 0x2e1e1b1838a970b) (w 0x20d25c4ca470715 0x78c48a8b8b88ba 0x10a43214b8d83ce 0x2e3e2fc86528c87)) (q (w 0x2e4625e8a6d0b4d 0x1efa5c9c1ed0729 0x14944df8b7996f2 0x1a6c3604b9582da) (w 0x143428383b6972f 0x2e6e2fa86529733 0x2e7e1878b9d8d6e 0x2b9a5a1c5051685))) (q (q (w 0x97c1114ae788a2 0x2e8611c822d0022 0x2b0c326863f076d 0x2e964ea85a69747) (w 0x2542248ba78376 0x2eae0ac81b89753 0x2dd408684e314b1 0xedc23a8400975b)) (q (w 0x20a40e28850975f 0x2ece2a485249763 0x28c62918a310b45 0x1f0c32d87d50ffd) (w 0x1bdc3be87a0976b 0x19ba3d0c00307f2 0xf6c3294bb7857e 0x88a5dcc3c907be)))) (q (q (q (w 0x17cc1288bbb8c66 0x23fc45e8bbd8bd6 0xe2a5dfc5c70dca 0x23c457c8bc18382) (w 0xd141b481ab0692 0x56c477887b16c2 0x1e043de8bb302da 0x207440d881f104e)) (q (w 0x241448385490d96 0x1a2434584af0956 0x19b447d83b70cea 0x16441e184cd113a) (w 0x23e45df8bb90996 0xff403380710c56 0x18a431183ef07fe 0x171c37288ff117a))) (q (q (w 0x19cc13682c480cf 0x1b9445e85c700ce 0xaac33844cb8016 0x207652787b6899b) (w 0x23ba266c6750999 0x29741714a4f8686 0x168a5dcc1b916c3 0x6f23dac7b5139a)) (q (w 0x6e24e6c4bb14ae 0x29640dc4bbf974a 0x2d525e1c11914b3 0x17f42f64bc584da) (w 0x88c5e4c231178f 0x22f42e3806704ca 0x169a033c6e511fe 0x19c2654bcb888a))))) (q (q (q (q (w 0x132e0868bbe80cf 0x18a44f9828d04dd 0x19c2e386e50ce6 0xf245de4bcd917a) (w 0x2f3430c84010b26 0xec447f88bd00ce 0xdc443d40678dca 0x15242a58907177b)) (q (w 0x2f3e18d82f2979b 0x1e5c1d44bd1845e 0x2f4e0a588588f2f 0x10025eac3771725) (w 0x8cc5e34bd78762 0x8745dd4bd98446 0x1b9403385c717b2 0x2162033c8ff117a))) (q (q (w 0x19c3734bbb824a 0x28ae51586d080cf 0x1b2a5edc6990dcd 0x2f7e2d08bdd942e) (w 0x27ca3dbc7d50f6d 0x7e42df426d84da 0xb14005826e97c3 0x2906520839897c7)) (q (w 0x2f963eb8789170d 0x22723b3c78b0ecd 0xd42684be782b6 0xc7c3614be9899e) (w 0x2fb617b86b297d7 0xcd25f7c35111e1 0x75444e4bf186b2 0x1f5441186d097e7)))) (q (q (q (w 0x1a8403347d38fa6 0x2fd63b382e680cf 0x2fde2d289d50375 0x2f8a5fcc4fb0b71) (w 0x17b401b823104da 0x88c34b86010bd6 0x1a8433686730c52 0x107c31a86390b8e)) (q (w 0x23fc45e8067076e 0x18e60d6887a80cf 0x23c25f1c1190371 0x7040ea8bfb872e) (w 0x1e543e5880297fb 0x21625ffc3a90d0a 0x7540e788f11482 0x290647f88bd0382))) (q (q (w 0x1f44600ca550975 0x17cc01a82f49807 0x17b412686c4980b 0x8c42f64c078c02) (w 0xf22605c6011813 0xea2606c401000a 0x2ff444e47918f22 0x17b401b83c8981f)) (q (w 0x17d4609c5eb1823 0x305e2fc86be982b 0x171c60985fd0445 0x18cc31883b708ee) (w 0x19e03388ff117a 0xc1460cc1fb10b1 0x18e260dc8ed15f2 0x19a31cc34902a6)))))) (q (q (q (q (q (w 0x1a1c36d40678d42 0x2cfe1fd8b3e983b 0xea260fc16d0a49 0x1a5c33647958f2a) (w 0x308e4e786b09843 0x23ba612c4550ca1 0x2ef60b6815b177a 0x1f0a593cb270751)) (q (w 0xdd447847c38faa 0x30a608c82e2984f 0x1b6a615c0ff0961 0x2f942d14c2d8ada) (w 0x1884039840097cb 0xc3c5dd4c2f8c46 0xe2a5ddc8f115f2 0x15dc36d49c99392))) (q (q (w 0x1b6c4834c318d16 0x30d62a185491867 0x16fa61bc3490725 0x1b9461cc5bd094a) (w 0x30f61b483429877 0x9ba61fc5f50c99 0x1b9a620c33b0512 0x1cc2008c438b1e)) (q (w 0x304a622c6a10762 0x311e5fc85b90d76 0x1644624c5f91825 0x106c3708c21188e) (w 0x23fc62283b7083a 0x18840398c410cda 0x2a3c35085c70ce6 0x1ac2622c8bd00ce)))) (q (q (q (w 0x304c5638c478bea 0x1a843734c4b920a 0x313e21f85a6989b 0x1f445fe8c518ca2) (w 0x312c44e880d101e 0x10046268593158e 0x1a2445e80731882 0x19b433a88fb0762)) (q (w 0x188454786a10ce6 0x203662280670b8e 0xd441998afd0d9d 0x98c1c988ef11e2) (w 0x22f430086bd0446 0xaac33a825911fe 0x301c160823c97fb 0x304c01b84c70022))) (q (q (w 0x15245fe85eb0bda 0x19b437089071842 0x1a8433980731882 0x311447d88bd151e) (w 0xedc1fd88f9083a 0x171c31088ff101a 0x192a406cc4d00ce 0x7f441948bd8bf2)) (q (w 0x6ec558809511e2 0x207c40d872f0d9e 0x148c3de87bf104e 0x704483887b02b6) (w 0x1efe04a81ba8f7b 0x209e178803305dd 0x40a5fec0710801 0x83c1654c4181be))))) (q (q (q (q (w 0x8f6105823c8597 0x1a4a347c5d90d1d 0x176434a46938bb2 0x172610885c88d2b) (w 0x9ba164c20f0591 0x834139426f841a 0x9c6106827084e7 0xb1a348c5d90d21)) (q (w 0x83c16242c7841e 0x1a5e2ec8696858b 0x2cd2553c6a9154d 0x176458b4b358b26) (w 0x2dde3528b76962f 0x305a36bc4ab0dad 0x16445fc4c458d36 0x96e102825a97f3))) (q (q (w 0x1a122fbc5cd0bed 0xe7c1fc46858ba2 0x1a0e2e8868287f3 0xae215dc2070575) (w 0x81c15b42b9840e 0x18b62e7862c856f 0x11ba239c3a108e5 0xe84238446f8742)) (q (w 0x89e101822688e3 0x17121e0c39d0781 0x4845e842098412 0x2f4634f8c0a8b8b) (w 0x301a538ca7114ed 0x81c4fa4a778d36 0x2e861068ba093eb 0x2b123d0c39f0f41)))) (q (q (q (w 0xe7c1884ac58422 0x2f660048bd88623 0xa37ac6f50005 0x1bb400146f78dee) (w 0x1bbe37780028ddb 0x85a001c6f10005 0x1cec10b46f18e72 0x1cee39e82168e73)) (q (w 0xea210bc741042d 0x1e4c1d4473d8f1e 0xf663ce83d88753 0x191a3a0c7ef0c8d) (w 0x207c39346478fe6 0x1c76407871c8e4f 0xf62387c7f50e1d 0x1f5438f43d98fea))) (q (q (w 0x1ca63ea87288e3f 0x1c82388c78b0e21 0x1e2c39547218f16 0x1e2e40b87d88e57) (w 0x1d123c7c8170f31 0x20643764745902e 0x1ce640c87388ddb 0x1f8a39ec8190e79)) (q (w 0x201c3774793900e 0x1cee403873a8ddf 0x1f6a3c8c8070f21 0x1fc438347998fe2) (w 0xe3f880028e0f 0x1eea1d4c7f10751 0x1f2c37a479d8f96 0x1e563e587948deb)))))))) (q (q (q (q (q (q (q (w 0x1c5a385c77d0e15 0x1df43a547178efa 0x1d463be87508e97 0x1dba3aec77d0eb9) (w 0x1df437b476f8efa 0x82e10580108def 0x42108c2110021 0x83c008420d841a)) (q (w 0x86e10d8010841f 0x423bec8cb0021 0x238c00847bb9136 0x1f5643c80108f97) (w 0x423ecc8e70021 0x20c400847db91be 0x2600482228023 0x88a006c00d0445))) (q (q (w 0xe8c104400f801e 0x174c2e442098b96 0x17262ec86d68447 0x2b1236bc36b14e5) (w 0x70c5c047e380de 0x1fc60e98ba88fdf 0x2f623f9c1cf1759 0x13743ca47f58bae)) (q (w 0xf1c242480789ca 0x3a407c0ed041e 0x1af434b86e10512 0x17cc128823d05e2) (w 0x39c07683c90cde 0xec420e8485000e 0x16442c78c130802 0x1a843108073189a)))) (q (q (q (w 0x19c40685c7151e 0x28d419a481791fe 0x207e0b18bf09033 0x20c60068009041d) (w 0x194243cc34f0715 0x3b4337489b8852 0xe5447848cb890a 0x9c6037827091bf)) (q (w 0x238e1a1806f0301 0x1d6a473cb790375 0x296c25d4a738dea 0x306c08c8ac58d6a) (w 0x20643974b8191da 0x2ea60ad8be29033 0x19ca5b2c4a116c9 0x22725d6c66f0946))) (q (q (w 0x1940d54bd98376 0x45c08986f697e3 0xd8437c4c07837a 0x314e3448c449817) (w 0xe2a62ac373072d 0x23d262bc351061e 0x205c62cc9010c8a 0x30562e18c14902f)) (q (w 0x15f422981f30b79 0x3c0048ab698b7 0x11843384c5d801a 0x17c2630c2ab18bf) (w 0x56c5ba4c63844a 0x7d442c887b18cb 0x2772633c1c103f6 0x139c60049dd8556))))) (q (q (q (q (w 0xbdc61b4c018e62 0xd440bc88ee986f 0x31a65c3838b10f6 0xc3c63481cd1139) (w 0x31b633a866c98d7 0xc42637c50518a5 0x148c2928c7188da 0x31d631586ca98e7)) (q (w 0x148a63bc7890715 0x2a5425d4c799472 0x119c273810d0a46 0x28bc5f3852298f7) (w 0x139c5c04be79036 0x2e060fd889d10b2 0x2ac456ccad9170d 0x7042338b8111e2))) (q (q (w 0x1aa461d88f71836 0x15e443d85430d4e 0x241c33b856511f2 0x18ac6174b818aee) (w 0x206c32d86cb0b86 0x148c3e08a2f0ff6 0x2b160878ac49877 0xe5c1a48be70d9d)) (q (w 0x2b625f3c4670cee 0x23c457c8ab103ba 0x1a9c35488f717ce 0x16d422e88330dce) (w 0x23e443d85430b56 0x240256cc9070cee 0x56c61d8be78c8a 0x23dc47a889d08ce)))) (q (q (q (w 0x2b645c086e70b22 0x241c2a189050cee 0x23e42bc887b0aee 0x240c47f83b70aca) (w 0x1a6c3734ad9902e 0x12ac2528c449703 0x2b6656c88ff076e 0x30ee47f832318b9)) (q (w 0x1b9a63ecb790a45 0x31e4367469d8d3a 0x31fe1ac816318f3 0x1b7c43d84af0359) (w 0x32060a98bbd02b6 0x320e2e1862b0c41 0x1b7a642c2b11771 0xc3c5e94c8786e2))) (q (q (w 0x2eee47882f71776 0x319c5e9c10d1801 0x7ec42c889d08ce 0x319e08784ba9803) (w 0x2b12644c02f0415 0x43444e4ac5860a 0x1ec4646c4bb1917 0x1bf435a4c8f9012)) (q (w 0xefc2a7878c8dfb 0x12fc367816b02ce 0x1cdc3db8821037e 0x119c40087ff0ff6) (w 0x30bc3248c1282cf 0x44c188843c877f 0x59c3d38117096a 0xefc2e1865b0ffa)))))) (q (q (q (q (q (w 0x23f433b86451202 0xedc24688bb11e6 0x119c21f851b11fe 0x20cc04a88171206) (w 0x23dc27288f508ba 0x170c33a865a82cf 0x1fe431783bf0db6 0x6ec322872f1202)) (q (w 0xddc43d81c5096b 0x146c47f83b71902 0x23d404a88f708ce 0x153c3ca87e48ffb) (w 0x1b3c1dd824b0bee 0x208425c86b50d62 0x1fe43fd87b71016 0xefc2e1865b0ffe))) (q (q (w 0x19dc0b386451202 0x23f41a487fd120e 0x2274372851b11e6 0x23dc233845d1066) (w 0x16ec2e088f50b22 0x123440b890315b2 0x27323fec8ff076e 0x3246273810d0396)) (q (w 0x12c23fec7fd072d 0x5c4649c48b0d22 0xd4407f88ef035a 0x1b1c0b383491562) (w 0x324442c86e50a36 0x23d404a88ff076e 0x170422e883308ce 0x16ec2c888f7113a)))) (q (q (q (w 0x23c440b890315b2 0x12d20b3c9050ffa 0x146c47f83b71902 0x12d647b846711ea) (w 0xc342fb86f70fcd 0x45c089816b0776 0x6ec25c86b50d62 0x1cdc3db880b037a)) (q (w 0x196c40087ff0ff2 0x191448083bf0b86 0x12d4483867702ce 0x2543fe88f103a2) (w 0x23dc44e883308ce 0x23d4372859108ba 0x22ec47985bb0b82 0x240c28d890515b2))) (q (q (w 0x30543584167902e 0x2c4448344b58cb6 0x191448084b50cee 0x1ecc3d887f91012) (w 0x23d444e810d0976 0x240c47b846709b2 0x18bc5f344b5902e 0x305648386db0ffb)) (q (w 0x19dc56286a911d9 0x119c25a88f5182a 0x141c25388f710b2 0xedc0b384d909e6) (w 0x240c4828ad911fe 0x18bc6174167902e 0x45c0898310896b 0x29542938435097e))))) (q (q (q (q (w 0x6ec39787311526 0x227443d809502b6 0x21640fc81ef1066 0x22ec47e84e709ca) (w 0x10d425c4c818382 0x1cc45498a550a4e 0x2540ad81bb0e5e 0x7bc419889d10f6)) (q (w 0x325664081c103f2 0xc3c33b8c8f0d69 0xe2c58686b4991f 0x1ee43d887891012) (w 0x326635486e6992f 0x323c4838c971919 0x320464a8859061e 0x7042338c0111e2))) (q (q (w 0x164450c4c8191ea 0x18b43ca87ea991b 0x320464688f6992b 0x205c4818ad9091a) (w 0x17da640c8ff076e 0x327639c8c9b8fc2 0x59a64fcc8f1829 0x2ada0b3c9051902)) (q (w 0x14e429d80e300e2 0x320623a84d117d2 0x328617186590d69 0x271c64c88ed1836) (w 0x2dd464887310ec6 0x2274273810d012a 0x328e0e081fb10b2 0x31a4652c6a91835)))) (q (q (q (w 0x329e0e0872d0efe 0x70465387bf1139 0x32941c54ca782a6 0x7043df872d0efe) (w 0xd2444e845d1066 0x329c483862f0dc2 0x54c65188f11886 0x205c481853b1706)) (q (w 0x117441985bb11ea 0x32962c78ad90b72 0x2274653c0951921 0x327a654c1fb10b2) (w 0x2e1a655c85909ce 0x23b460d81191422 0x23c40e086e70d52 0x2540f7887b1952))) (q (q (w 0x117441988f5113a 0x23c465588f5182a 0x329423084a31952 0x205c48188ff076e) (w 0x117441985bb11ea 0x28462c78ad90b72 0x284447b86a71901 0x241456c88ff076e)) (q (w 0x28460b388f90b1e 0x2dd260acc9911d9 0x1cdc44e8c818396 0x23b418286b5102a) (w 0x163c22e88331932 0x328c4194ca582a6 0x163c65285bd03fa 0x291c6354ca382a6))))))) (q (q (q (q (q (q (w 0x19dc65188f1061e 0x23d45c18b11120e 0x2e7a523c58f0a76 0x2162635c731138e) (w 0x129c47b8a47948e 0x1364279849f0a0e 0xedc0b388f91422 0x240c4828ad911fe)) (q (w 0x154463f4167902e 0x31fe1b383969423 0x328e63f8c3b0731 0x200442c87371901) (w 0x1b142e1865b064a 0x31142fc83bf0cea 0x20cc47b88f908ce 0x328c477816d08ba))) (q (q (w 0x163c47c889d0b82 0x1b9440b89030b22 0x59c2828ad90b76 0x1efa651c8ff076e) (w 0x1cdc5c3838b0c72 0xbdc32d88010f12 0x19d425786c50b86 0x74462285f9077e)) (q (w 0x328c478845d1066 0x119c44e88f50b82 0x164447b858f11f2 0x16ec37288171206) (w 0xedc0b3850515b2 0x1a3458843bf91fe 0x59c56c83bf120e 0x23d45f388ff076e)))) (q (q (q (w 0x1b9c2d98b8e877f 0x59c34d83bf02ce 0xefe319864c82cf 0x1b3c1a48ab117f5) (w 0x19dc2918a2f1036 0x28f443d890702b6 0x59c47f85430afa 0x18e640b890308ce)) (q (w 0x2ac60ad85510a45 0x2b6633a86771865 0x227431c84510b81 0x59c5a8859111ee) (w 0x16b43734639920a 0x328e22881669867 0x7bc4198ca710b1 0x15443de4ca583e6))) (q (q (w 0x1ef643d86c70cee 0x191448086931621 0x119c65287bd120e 0x16e42c888f7113a) (w 0x59c1d88c331946 0x205c481890511ea 0x16e231cc8f90c72 0x59c37284511136)) (q (w 0xaac1a146398c72 0x329e3fd87c09867 0x135a5dacbb50a41 0x17d43254cab8062) (w 0x1f044e386b1195b 0x32c62d486e6995f 0x59c65884510b79 0x32ce31886509963))))) (q (q (q (q (w 0x59c65885af17ce 0x32bc2904cb191ea 0x150c21483f5196b 0x114465985bd1202) (w 0x240c33b816708ce 0x32de3728905102e 0x136465b86a711ed 0x59a658c8f51962)) (q (w 0x1a4c36d4cb78c76 0x205c1d88cb71973 0x32c448381670af6 0x2272658c63911f2) (w 0x10743104cb7977a 0xde413786229977 0x1b8443d8665179a 0x2f362a1854b186a))) (q (q (w 0x2f341f7841b1969 0x171c617862107fa 0x3164033880d08c2 0x2f3648188f9120a) (w 0x171c5888cbb185d 0x19d4322890100ce 0x240c48388f5179a 0x316647f8c5c979b)) (q (w 0x316462ec5fd0c99 0x18ec65ac6e106f2 0x32ee2a5887b0a86 0x194265ecb2708e1) (w 0x32fe61786210836 0x10bc2d04cc180ce 0x29543e784b91987 0x12e2662c7c11526)))) (q (q (q (w 0x10b421a85a114da 0x32d2662ccc50a42 0x21ec32289010c5e 0x23ec2a1854b196b) (w 0x92c2fb4cc791ea 0x332e21f86509993 0x2a4c3e78ccd8b42 0x19d465b86dc999f)) (q (w 0x1f34569865b196f 0x10b431085a10b86 0x2404290852307de 0x30fc3584cd18c8a) (w 0x3356317890519a7 0x18bc3e889c7196e 0x23c40f08bd8996f 0x23bc1b8836b10f6))) (q (q (w 0x189436e82590672 0xfbc21c86750cb2 0x1c044e3852519aa 0x1f5c3e88cb70e6e) (w 0x18bc6678cd1199a 0x23ec66386451202 0x33125ecc90711ea 0x2f645e64cb788ce)) (q (w 0x23c25e6c8f911f6 0xd241bb8bbb0716 0x30d465c86e1095e 0x152c43d8543120a) (w 0x8fc2fb86b297b3 0x1e0c62c8bbb138e 0x2f64257837706f2 0x2c4465c8ad90dc2)))))) (q (q (q (q (q (w 0x1f8432289010c5e 0x166c2a5873d10f6 0x23cc47e85430a8e 0x195c27484eb158e) (w 0x160c1db459b920a 0x2eee3708ad98b02 0x75443d88f106ee 0x22745ecc8ff0392)) (q (w 0x331e66585a4986b 0x333e1cc832118b1 0x21ea668c62f1869 0x23fc0ad8bbd1776) (w 0x335621c81ba9777 0x24043178bbb0a4a 0x28bc3eb87370c8a 0x331c5ddc89d0f9a))) (q (q (w 0x1914480862f19a2 0x166e47c88f50b36 0x118431083ef0a41 0x3302668c80d0b8e) (w 0x23d432289010b8e 0x2f342cd8cc19206 0x2f3a2cdc90711f6 0x1ff44834bcd8462)) (q (w 0x2d6e2528b5a8ffb 0x32e45e7c4230ca1 0x195c3fe8b5b076e 0x23d4660890711fe) (w 0x79c1c5459b8b36 0x330634986dc8ffb 0x22740ea88f106ee 0x122266bccb90b0e)))) (q (q (q (w 0x122626a84cf01ce 0x18bc1d583ad19ad 0x335e2cb89070b36 0x19341cd85f517d9) (w 0x2fea1cdc1d511e2 0xa143164bed97e6 0x31ca5f9c6cb0d9e 0x18b25fdc1bb003a)) (q (w 0x17ec2f54c738fd2 0x336e1e186a719b3 0x1ac436585f51645 0x1efc5de8cc09647) (w 0x1cdc22d8833113a 0xeb42fd87d70c96 0x165c66b859b0b4a 0x2ef6483862f0a36))) (q (q (w 0x32e42c381a51981 0x16945dd83ab075a 0x146c2cb8bbd0382 0x2404483862f0cae) (w 0x239c2924bbd8c8a 0x7ac43d889d02b6 0x192c41985fb0b36 0x167c21684330892)) (q (w 0x241c3178bbd087e 0x1914480851b0b2e 0x2ef648284ed10b2 0x18cc660ca411139) (w 0xdcc43d4cd79202 0x7540e4839b11e2 0x20844e38cc1113a 0x2fb21cdc67719ae))))) (q (q (q (q (w 0xe6c3678bed8692 0x2fec4df439b8cee 0x33545d94bfb82da 0x1f74202879499ab) (w 0x19742e18209185e 0x33540a983430556 0xd2444e8bfb11de 0x29bc36586cf0c56)) (q (w 0x1f3c39b8a2f15a6 0xe6c2d287d70f9a 0x146c45d88f311fa 0xe6e33b86451202) (w 0x292c1b6831b18b1 0x1bdc08a88ed0686 0x41447782ab10f6 0x19740a9815b02d6))) (q (q (w 0x2b4c0dd81bd17f6 0x209440d8737145e 0x2ed4236889d17e6 0x1e5c3f487dd0412) (w 0x10cc22087910f2a 0x23cc47e859f085a 0x10f22cfc6451176 0x118428f84d30772)) (q (w 0xaac0de865f020a 0x7ac4198343012a 0x23bc0a9815b10f6 0xd2444e8bfb19aa) (w 0x28bc5698a6f0d9e 0x1f343e787370f46 0xe6c0e085a50fae 0x23f45de86770b3e)))) (q (q (q (w 0x13a427584d91176 0x13b442c8ac70d4e 0x18bc326439b920a 0x167e32289010a3f) (w 0x167c2fd8bd91775 0x1914480862f113a 0xddc1cb459f920e 0x76c478887b176b)) (q (w 0x166a5ddc1c103ce 0x10fc0e0864b0bf6 0x18bc2cb85a10b46 0x240428d89070b3e) (w 0x326a2cdc39b0c8a 0x1ad4232824b0e7a 0x28bc4e385210d62 0x14822cfc81b1042))) (q (q (w 0x1fa4657879108ca 0x167c3658bf30c56 0x10fc21684450882 0x2fca2cfc6770c8a) (w 0x1f9c3f685f7074a 0xa1412582d30df2 0x1b2c36786b10d6a 0x1f3c3e88a6f138e)) (q (w 0x19dc2cf8bbd8b42 0x22ec47988fd0b36 0xe6e1cd8645120a 0x241a2cdc2090cb9) (w 0x150c2a4854b196a 0x171c66d439b8736 0x240448180670b3f 0xf6c3254bd98c8a))))))))) (q (q (q (q (q (q (q (q (w 0xf943264bfb87be 0x171c65f4c9b8ca2 0x146c322890117b2 0x32be1cd8903158e) (w 0x20cc01780290175 0xf1c22481c10be6 0x1f3c55b85a10b46 0x2a4c1fe84210836)) (q (w 0xedc2e38cd10c42 0x23fc40684770902 0x240c6578bd90d46 0xe6c481859f0736) (w 0x171c61043fd97ce 0x19c1d68bd98d42 0xe6c48188ff0c5e 0xff447b8cc508c2))) (q (q (w 0x30ba65acbe7195e 0x146c40683ab0b8e 0x2f9c66284611206 0xe6c1fe88f7196a) (w 0x171c31043fd995e 0x1a2c23b866c995f 0x171c25a4cb58d46 0x146c65d86451202)) (q (w 0x1524483839b1206 0xf0c2f8439b87fa 0x2e4c645885887fb 0x1b6c33a8cd29727) (w 0x34c2394c8b920a 0x23c265dc4b9097a 0x21640e081e1199e 0x6d444e4cc59776)))) (q (q (q (w 0x19c2fd89ca836b 0xe1c46f4ccf8d42 0x237e20f8402870f 0xedc2fe8bfb1395) (w 0xa2434583fb18b2 0x1b8436d8a8f195e 0x334635088ff0c5e 0x29042d38433180d)) (q (w 0x14439b87d1113a 0x12e455b87b914aa 0x30843cb84610906 0xeb41e583b9078a) (w 0x23fc0338633199e 0x23dc45d88f311fa 0x33442e386a1158e 0x32ea66ac6451202))) (q (q (w 0x335e2178445164e 0x23fc1db84791019 0x120c1e28ab699bb 0xeb42fd8c211396) (w 0x32bc03983fb19ba 0x241c2ab8cd5151e 0x23fc35085c719a2 0x335632289010a86)) (q (w 0x169c0f08c271989 0x1e443e485611996 0x309e48388f311fa 0x52401c8c3f07b1) (w 0x21641dd84bd020a 0x11142d381c11776 0x103c61a85a68073 0x1ec45108039184e))))) (q (q (q (q (w 0xeb440488111026 0x32e464584a7095e 0x241c31786e10db6 0xe656388f70a86) (w 0xf663588cc90d69 0xb745c98bef056d 0xb3e167834905ee 0xd241a88c69149d)) (q (w 0x20460f8839685bb 0xaac16782dd11e2 0x12e425e846b0692 0x10bc224859d1066) (w 0x169a167c55b10f6 0x1b3416782dd9982 0x2b4c5378a210cba 0x202c40987890f62))) (q (q (w 0x8241ec88151012 0x1e543f087dd0eb6 0x155c47988fd0e7a 0x2404319862b0cee) (w 0x186429f42cf8c8a 0x1aa44778c4b02f2 0x2e4c4788af906a2 0x1b3435a834905ee)) (q (w 0x1f3c3e88a6f138e 0x18ac56388f7120a 0x11843198ac705ba 0x2b1c47b84b9097a) (w 0x70417b838685bb 0x1b342d386b50692 0x1ec453787d11012 0xeec16e87b314aa)))) (q (q (q (w 0x18ac16783cb088a 0x19dc56388f70a86 0x156c43d89051206 0x240447c8cd50072) (w 0x10f2167c39b0c8a 0x1b320dac4bd036a 0x330413a862d17da 0x29bc51085a70382)) (q (w 0x1fa41ec880b1026 0x23f439e87910fc2 0x9d633b864511e6 0x1f4416ec9c719a5) (w 0x241433b8ac70b4e 0x33041448c0e870f 0xb743d2459d8c4a 0xe1c2ce83ef036a))) (q (q (w 0x23dc66582750776 0x240c33b8557158e 0x23e466a8039120a 0xb3c1cd86451202) (w 0x1cf43f083d8836b 0x1ec44048cd284eb 0xe433b82cf036a 0x2b1c4828cd51206)) (q (w 0xe6c47c86451202 0x18bc6688cb88073 0xe42468553120e 0xe6c47c86451202) (w 0x1f242b040398a86 0x36423741b58f22 0x203206cc65d0cb6 0x1882167c47d0b3e)))))) (q (q (q (q (q (w 0x1b9a16ec63107f6 0x158635383878b26 0xe41cd875b91f2 0x1e960f883988073) (w 0x1fa44058a6f17e5 0x1e4633b879104ea 0x2fcc1ec87930fd1 0x1ecc3d88a6f1012)) (q (w 0x11043c884630972 0x19dc322842f088a 0x1e463228677177a 0x322c4098a211999) (w 0x24043c889070c5e 0x22ec47988fd0c8a 0x1e4e01c88f7120a 0x18bc3e4cc9b14d1))) (q (q (w 0x19143c88901120e 0x22ec47988fd11fe 0x23dc1cd88f9120a 0x335a3c8c7930072) (w 0x1104222827514b6 0x92c37c87e684eb 0x1ad41ec828505a6 0x202436586cf0d62)) (q (w 0x12e43d987b114de 0x9d42468bd908c2 0x32ba13ac445085e 0x1b9c2998cc10c66) (w 0x1914480839b11f2 0x29543e885a30d42 0x19d4340866d19ae 0x23f447f844104ea)))) (q (q (q (w 0x23dc48288bb11e6 0x334448385c70d42 0x240c01c86451202 0x9d61cd88f90f22) (w 0xb4c12583cb1939 0x1ac435a8c4b050a 0x22ec47e86cb0d9e 0xfec66e424b920a)) (q (w 0x272c66785fb195e 0x118463646818d42 0x29bc4e384b90496 0x1f343e787d10f62) (w 0x334413a89070b42 0xee42e386a111ee 0x240c32289010d02 0xe6c47c80390f22))) (q (q (w 0x1ac05d88328497 0x2adc22481c100ca 0xf6c1e285a10b46 0x295403387d107c2) (w 0x14bc25c8caf0c52 0xee42e384610906 0x20343178bfa80cb 0x92c5b2806517b2)) (q (w 0x240435085c70d02 0xe447b88ff0c8a 0xe6c47c87911206 0x196c64186ca8073) (w 0x20244058ad314de 0x92e351838680cb 0xe61cd875b0071 0x203213acc770fad))))) (q (q (q (q (w 0xe1e47f8bd9075a 0x2b1a340cb2701b1 0xe601c839b0eb6 0x17aa12bc04704ad) (w 0xf7c2f6439b8c36 0xdac1a2475b8be6 0x1e4e60185a28f23 0x171c657841d185d)) (q (w 0x1a9c1e384d48fd3 0x2b1e1648346949f 0x281a57cca290371 0xd12593c3e307d2) (w 0x3ac2434b9382ea 0xfec59f8bbb8a7a 0x2cfe2c783b10ace 0x16e426c850d148d))) (q (q (w 0xeb42c788ff15ce 0x7f46548832948f 0x143442c8c8f11e2 0x2b9c4ef85b909b2) (w 0x163c47b890511fe 0x20ce1d6803911f6 0x23ec0b384511965 0x329444e4bbd8072)) (q (w 0x2fbe57385bc97db 0x118424380eb1065 0x2fce2fd86529067 0x300e200800b0909) (w 0x291a5decbbd17cd 0xe447d89051066 0xeb41d5890311ee 0x21641828c149067)))) (q (q (q (w 0x291e26c850d0d6a 0x1ad447884e71831 0x70464c8c1b170e 0x1e244e38a470b7e) (w 0x18ac36588251042 0x21ec22b85fb0c96 0x23dc41985430ad6 0x240c33b803911f6)) (q (w 0x2ef41d6868f120a 0x327c42c4833920e 0x300426c850d11e2 0x241447f8bef0b72) (w 0xe447d8457075a 0x2b1460a487b88ce 0x16fc26c850d10b2 0x119c43d858d17da))) (q (q (w 0x19dc47b883311f2 0x115c1d589051206 0xeb4347803911f6 0x18e2419c907177a) (w 0x16c62c78cb10b62 0x1fe432d85c30bd5 0x216408684bb0f66 0x136428683dd07d2)) (q (w 0x24145f687bc8c73 0x23dc233803911f6 0x34408b83108f7b 0x10d425c84bf09ba) (w 0x28bc56985210cbe 0x18ac365881b0f62 0x17042a185fb0c96 0xf2c22b86390f7a))))))) (q (q (q (q (q (q (w 0x227447c84670b62 0x19dc41986e50b1e 0x241445d88fd1206 0xe447d88f7120e) (w 0x18e62a88b6c89bb 0x205c3dec45717e5 0x137601c88fb09ba 0x542419c6a11395)) (q (w 0x21ee1ca814f1546 0xd9c45dc2630689 0x2fbc27985ba91fb 0x115c65144f38b22) (w 0xf6c24449058b72 0xf0c2444a47875a 0x2c8a244c3ad0d4e 0x1372551ca6f138e))) (q (q (w 0x137601c88fb191a 0x59c21283b11971 0x289a591cb570b7a 0x23ec3228901164e) (w 0x2c8c51e84dd0072 0xe447d84dd11fe 0x2db631d8cb89647 0x23ec0b383b109ba)) (q (w 0x100c29e4bbd8072 0x2e0c243800b01d6 0x24145938be6890f 0x2ef401c88fb09ba) (w 0x2fb62fd8a06977b 0x16d4600c6451202 0x23fc5918bbd147a 0x2c8e01c88fb09ba)))) (q (q (q (w 0x16c45dec4571801 0xe447d8b2309ba 0x1a9415f82ee8b63 0x16c45de88169647) (w 0xe626e803911f6 0x53c0a880db0205 0x13762ad85a481b7 0x16c62b9856f076d)) (q (w 0x1b3c17b8675172d 0x1f3c3c48a6f0716 0x2e3c21f85a50fae 0x1cec3a6825a977b) (w 0x2ef62fc8bbc9803 0xe4a607cb810071 0x1f4c2d24c158632 0x30662ad83590fa7))) (q (q (w 0x17b42f580370479 0x309e16582f49837 0xeda61ac605076d 0x1fca27ac4ff09ea) (w 0x54c42c85f10772 0x316429f8327049a 0x304c32686330c32 0x2d1c36283ad0946)) (q (w 0x23ec47f85f9188a 0x23ba27fc8f70d36 0x30ec47688fd0562 0x13fc44e48fd8632) (w 0x23e460785930072 0x17ac1ee8c1289ff 0x31a630c864c9897 0x31b62888509076d))))) (q (q (q (q (w 0x132a63bc43f171d 0x14fc42c8153039e 0x132e26c849f0a12 0x23b418f8695172d) (w 0x320e086811910b2 0x2efc52086330b39 0x1b022cec53f02a6 0x274c33a88f111fa)) (q (w 0x1fe43e8865b0cc2 0x14d425d87b314aa 0x132c641859d08c2 0x240c2c988f70d36) (w 0x31a463b85f909b2 0x23ec2fc8c4b0b86 0x13fc2c980390d36 0x132e44e88f9181e))) (q (q (w 0x194a27fc3250731 0x12ac5a3459d887e 0x23f62fc869b188a 0x26e625284231371) (w 0x23fc2fc88fd0ca6 0x18145a34a418072 0x192a641c3ad18d3 0x29042654c8b8c62)) (q (w 0x29063178a088997 0x1b825ddcbbb0a71 0xe2647c6371596 0x18d41db4c9f9482) (w 0x132e64f84ca9947 0xe32652c3510715 0x132c5f34ca986a2 0x18dc1b786e08997)))) (q (q (q (w 0xd1407482c89963 0x4345c84cc18682 0xf945a34cc5839e 0x163c48243e5875a) (w 0x31a2664c4cb11f2 0x15942b381670d36 0xe426588f91992 0x15a44824c6991fe)) (q (w 0x23e4265858f18d2 0x2d0c59f8be6920b 0x241427d88f911fe 0x17aa265c4cb0072) (w 0x18cc62c49058bea 0x17e4362864d064e 0x31d43264b3f8d36 0x241c2fc8c450cea))) (q (q (w 0x31d615e82f498d3 0x208c5108c770b49 0x2cfc42c81cf18d2 0x152401c889d11f6) (w 0x2cfe47d84cb120e 0x18dc634c3790dc1 0x2cfe64f8b3e9993 0x333631786070c99)) (q (w 0x2d1a667c5f5140d 0x320c0b383b10bf2 0x2d1e01c8b3f11fe 0x59e1d683b102cd) (w 0x2d1e01c869b168d 0x281a668c5f90071 0x2d1c6688cd395ce 0x2f9c47f8b3f02ce)))))) (q (q (q (q (q (w 0x2d1e2328c70967f 0x2404638c6310c99 0x23fc27a85f90c8a 0x152426c8cb711ee) (w 0x2cfc01c89030996 0x132c64f89068997 0x327e01a8b5e8997 0x88c62584c70bd5)) (q (w 0x1a6c6688c0f0996 0x132e47d8b3f0072 0x59c607cae71915 0xe426588ff1686) (w 0x132e5f38cd1167e 0xf7462584c31019 0xd02406c9cb0b8e 0x23bc59fc2bf04c6))) (q (q (w 0x79c56b834906a2 0xc7c4788c5910b2 0xc6617b8319063a 0x18a242cca771835) (w 0x120c2998ab704ca 0x1b9c1748c590ce6 0x19ca477c6990d8a 0xd445de4ab78906)) (q (w 0x335e14886de99ab 0x14e266ec10b0371 0xd0a66fc429083e 0x1a644064ce1857e) (w 0x33445f380390996 0x216433a8318901b 0x24042e38c450d8a 0x1a642a48cd10c8a)))) (q (q (q (w 0x203447d80390996 0xf144774319920e 0x304c53b85ed1836 0x24044e585c7059e) (w 0x23e434c86450bf2 0xe4265880d0632 0xc6604080b8859f 0x307436e83710b0d)) (q (w 0x1a1c60b48ef8d0e 0x132c34c880d11f3 0x1b72167c039059e 0x232c336480d8c7a) (w 0x2b9c30286529197 0x132c40b816711fe 0xeda01cc039059e 0xa3413741678c62))) (q (q (w 0x132e12089da859f 0x205e15487390ea5 0xfe6469879f07f1 0x19423cfc6370db9) (w 0x138c63348fb8c66 0x6ec0ab8c06920f 0x2f9e2d8853c9397 0x168c3e78aa30fa1)) (q (w 0x305e4e785a29547 0xd02633c3ad0b0d 0x19641714cd186d6 0x339608c81bc99c7) (w 0x2f12673c2cd13e9 0x49c2684bc582fa 0x1a243364ce98902 0x2c9c5ad83b699d7))))) (q (q (q (q (w 0x27043eb4b278c5e 0xeac1d885129383 0xa6014804c96b7 0x1942676c3e90a25) (w 0x239c2914b4d969a 0x2ca617b8b2891cf 0x169a677c4e10b4d 0x1edc3ff4c239846)) (q (w 0x2db61d88b6c99e3 0x33ce30083270d89 0x119c25d4cf58d36 0x33e623384b899ef) (w 0xd0a67dc6771711 0x119c4e64cfd93e6 0x28cc19b4cff821a 0xe601c88f49a03))) (q (q (w 0x16fc2de850b1479 0x340e0858b848a17 0x34161db84290c95 0x18ec32586bb0db5) (w 0x1ae635c86e69a0f 0x148a684c4a70d29 0x1a7c3624d0b82c6 0xcc073820a9a1b)) (q (w 0x34460e3889e9a1f 0x344e48d8645121d 0x27042d34d1587fe 0x2f962ad8be49383) (w 0xd1a68bc30f123d 0x171c3144d1984d2 0x34761ac86d09a37 0x32a268fc2590539)))) (q (q (q (w 0x5a437b4a2b9456 0xd741c54d2182ca 0xb5c3674d238612 0x34961ae838b05af) (w 0x349e2be8579076d 0x34a61a583070715 0x2464007800d1181 0x34b633b865a9a57)) (q (w 0x169c086809513ad 0x34c635085f09a5f 0x2a8e33b85491545 0xc84699c0091a55) (w 0xe5c32883990522 0x73c0ea885b1216 0x227c69ac1c11232 0x170c4824aa39546))) (q (q (w 0x2024482c65b0d62 0x12ec3d987b10ff2 0x32cc5cc885b021a 0x1644488889f08ce) (w 0x247c33b8aa3122a 0x1b9468984d91232 0x2d0c2fc8c0e9547 0x13d269bc9190a0a)) (q (w 0x32dc48885f91916 0x152448784d91232 0x344c5518d37122a 0x18745a54aa3923a) (w 0x14fc328865d1212 0x301c0a9820902d2 0x234c3cb81bb0f16 0x169c2ab84450866)))))))) (q (q (q (q (q (q (q (w 0x1cdc5698a210b46 0x1ac440a88091026 0x129424f86530bea 0x247c2898677091a) (w 0x244444f8d35171e 0x163c2c9890f122a 0x22fc4868aa31226 0x182c56184d9122e)) (q (w 0x19423c5c91d1a26 0x1e2c4908aa38c5e 0x17e4503478b9a26 0x1ae635c864a9697) (w 0x243a645c1cf113d 0x24544888549196e 0x1ae43188b4309ea 0x136448c8b4b1242))) (q (q (w 0x1ae63c5891d1a26 0x20844e38b9b0d61 0x19dc26c85490d96 0x148421a890e9697) (w 0x206c3d88a2f19f2 0x243a69ac4670d96 0x227c67f8d37812a 0x154443e81f3106a)) (q (w 0x216c48881c11a6a 0x24545cc8b410b7a 0x248425286771696 0x18ac318862f076e) (w 0x344c56184d91232 0x247c328878b123a 0x178c14c46b98d72 0x187469ac6e71697)))) (q (q (q (w 0xedc2a1849f0a72 0x194431586310d96 0x19dc358880b14de 0x23b456184d91232) (w 0x29a45b64d398bea 0x34e43294d3b964e 0x34ec490878b123a 0x344c35c89130d5a)) (q (w 0x2e0448f89191586 0x127c33646b98f16 0xb741db878b894e 0xa6269cc6a10b8e) (w 0x32cc1db4d3b84a2 0x1ae435085c70f16 0x1ae66898ac31232 0x1b9a69ec09f053d))) (q (q (w 0x34e429c8bbb098a 0x1fc2262cac31232 0x2eee489889f02da 0x24644dc83b1098a) (w 0x109420d8a871212 0x115441a8451122a 0x131647684d90d72 0x17e428985931775)) (q (w 0x2a1c48484c50c9a 0x106c2288835122a 0x13641d88455084a 0x131647686b91586) (w 0x177c14f809f1a55 0x23b4310864d0bfa 0x2eec324839a9777 0x14fa1cdc8ed04c2))))) (q (q (q (q (w 0x156c489887d02e6 0x230433b8bdf0a92 0x171c04e809f123a 0x1894314829d0c56) (w 0xe6e476843f0736 0x8b411c86331a55 0x247c2fc85f10c9a 0x245422f89210736)) (q (w 0x136437285af1622 0x129c47686b91372 0x2b0c26283b7093e 0xd4457d439b9232) (w 0x1a9c65b89109777 0x152462686e7123a 0x129c588892109b2 0x26e456184c5076e))) (q (q (w 0x242a5efc9190d72 0x1ad417b830f0732 0x19dc2338065196f 0x227a032c6a1123a) (w 0x6b439b81530f7e 0x2e2435a8349102a 0x17ba5c6cb8d061e 0x8b432682990c36)) (q (w 0x242c1cc832d0bfa 0x19dc2a8887d171a 0x3134373891d00ca 0x247c488885b106a) (w 0x2d045cc85b708ba 0x244c5ef89150a0a 0x136458885391242 0x12a447686b91372)))) (q (q (q (w 0x13141db849f094e 0x1961cd89191586 0x21f448481c91831 0x230444f817302f6) (w 0x18ac30c85ef0472 0x21f21cdcd150c9a 0x23040dd81730392 0x22c04f8737113e)) (q (w 0x178c358829f102a 0x247c33b839b0bea 0x54c68a86e71702 0x311a1cdc8ed0a76) (w 0x187448f864d0cee 0x22c42d829d0a12 0x2e3626c81bb16ea 0x2f7e21d81b71721))) (q (q (w 0x142448f86771209 0x10f408684b710b6 0x271c5c68bdf037a 0x1f4439b87a315a6) (w 0xfbc2d387d70f9a 0x164c48886e511da 0x245422f839b113e 0x24742538b111242)) (q (w 0xedc24f80651a72 0x24644dc8ac3098a 0x12de26c86b9087e 0x242c0d683731a65) (w 0x7040e481d510fa 0x14dc54f889f096e 0x245422f839b0dca 0x12a4476843f09b2)))))) (q (q (q (q (q (w 0x34e448e8065093e 0xedc2538b111242 0x1ae44dc8ac3098a 0x271c65b439b9232) (w 0x19dc44f8c810e62 0x244442d883502a6 0x16dc22e853b123e 0x163c2828b411732)) (q (w 0x2c4448e89210736 0x1ae44dc84d91a72 0x13141db849f094e 0xa721cdc9191586) (w 0x1b447684b784d6 0x194262839b0802 0xe6e134834480cb 0x1e2a032c065121d))) (q (q (w 0x2c6432644c58b8e 0x1960328d128b6f 0x131235cc1d3113d 0x15242d044c58d42) (w 0x216c62b890a920b 0x17743254b19923e 0x2e3630886cc8c97 0x2a925efc2730531)) (q (w 0x303c5a14aa5821a 0x17e46384c0f8a0a 0x311e48786451236 0x2c261e480311611) (w 0x2b0c48c8c4709ea 0x2c22623c8ed00ca 0x1ad4187885b0a02 0x1364262891d0cee)))) (q (q (q (w 0x247c322891b00ca 0x246456183b7188e 0x274c4e7890f11da 0x129c588892109b2) (w 0x246c48c83b7094a 0x2b0c21f890f0c8a 0x31c60e0839698af 0x288436685a70692)) (q (w 0x202e405881314de 0xd242d38a170d99 0xbdc1cc83930382 0x1934315880b0d6a) (w 0x247433b8c571216 0x311c48f84d9098a 0x12942538b111242 0x191448d8919076e))) (q (q (w 0x243c5618653087e 0x315e11685ec9017 0x1b9a405c80b113d 0xc45af8c81898e) (w 0x202c2f085e5053e 0x3202405c8ed00ca 0x1942cb8b5b0992 0x1932264cc471016)) (q (w 0x178603286e70bc2 0x24542f085af0ca1 0x2d0458445e18992 0x132448a85e10c62) (w 0x243c322891b11da 0x19648c8ac300ca 0x18a4311841f0801 0x178648c8d328993))))) (q (q (q (q (w 0xe62405c1d5113d 0x72444f4b098642 0x2d7e1b985e096b7 0x311e0d780dd0365) (w 0x320646089f3156d 0x178265bc22d0531 0x3a41a04d1586ce 0xc842f04d2b868a)) (q (w 0x34e60ad81ba9a67 0x198e33184a30d25 0x197269fc1df10e9 0x89457a4d418562) (w 0x350e2f585f30bea 0x14ea6a2c41b08bd 0x83a6a3c3b7094a 0xb143394d4981ca))) (q (q (w 0x353623e86729a97 0x351a563c267158d 0x8dc1794b7396e6 0x83410582a09a8f) (w 0x17cc128823c9a9f 0x7741c6423d8bd6 0x2c3c19a4d51869e 0x18a41678620961f)) (q (w 0x354e2ba8886859f 0x1b7c36e84290b0d 0x355e567865e9aab 0x269a6acc2b10cbd) (w 0xac41704ac19582 0xfa41ef84d49ab7 0xbc01885f29abb 0x13441e18b729abf)))) (q (q (q (w 0x17e42f64b7389ae 0x19dc27686fc9ac3 0x190632086e08dfb 0x2ba20b3cac302cd) (w 0x66203bc07500ee 0x2eda079c15f01e6 0xcec162415f8d0e 0x1b6c36e841d0c4e)) (q (w 0xcec3134bb78c6a 0x14be36d86dd0a5e 0x1b7a313c5330dcd 0x18a419d86e70a52) (w 0x13d446582c50c4e 0x19bc33680ed176e 0x14a634c878b0d0e 0x232c47784fd0651))) (q (q (w 0xb1436e852f06d6 0x14a410f85d71582 0x3b45db86ad0f16 0x1a1c34c866f0cda) (w 0x18dc1b786dc8a53 0x1afc16285d51062 0x19b4076852916d6 0x14a634c86870cde)) (q (w 0x14be311841f0c51 0x12ea477c2690071 0x74c41c4ac18232 0x22125dbc9431146) (w 0x358e49388a702b2 0xeda6b2c55b0b45 0x18842eb8d679586 0x130446582dd0a66))))))) (q (q (q (q (q (q (w 0x1a64336878b0dce 0x35ae31986229ad3 0x83c6af829d00cd 0xa44314834500e2) (w 0x2dac41882630c46 0x175433780ed058a 0x1a643368d690d7e 0x35b608c8b8480cf)) (q (w 0x189e33686271195 0x189c23e8bfd0689 0x188c1488067075a 0xb14131852f0c52) (w 0x1afc2ea8b6b1062 0x19bc33680ed1ad2 0x243e540678d32 0x3a313c9a3001a))) (q (q (w 0x83414c4bfd9162 0x24105800d0012 0x244624d69801a 0x1eea6b7c931001a) (w 0x2ff4458800d0012 0x1a469587ba97fb 0xd1414e8299005e 0x1a46444d7184ba)) (q (w 0x974644c29d0532 0x9741a2825d1a56 0x35be0078d6e9ae7 0x32226bac2670419) (w 0x3c6b44d779a56 0x35de6bb83449ad3 0x1b8436e84ab0d25 0x3400788c89af3)))) (q (q (q (w 0xbd26bdc9470012 0x1a5a6bec2350242 0x1fda6bfc66f175a 0x19343298d81884a) (w 0x284633b8a109b07 0xd0a60bcc170d69 0x17ca6c2c3470512 0x1d6c1e44d878d52)) (q (w 0x362e2e385f29b13 0xa626c6c5c70bd9 0xee42f94d8f849a 0x364e1b78cc09b23) (w 0x1b6a592cb250d25 0x18dc3114cd799ae 0xd126cbc2611b2b 0x1a426ccc25d1636))) (q (q (w 0x152c44b4b25964a 0x13b44334d9b8a92 0x2b9c3294d9d931a 0x24b42a5887e9b3f) (w 0x16f421381b29b43 0x8d417a4da38afa 0x156c4c74da58d56 0x25b26cdcd9b1112)) (q (w 0x1a1c36e4b2b9656 0x1ed63da8cf69b4f 0x2e406084270111 0x1dee537877a884f) (w 0x317a6d4c2690991 0x88c2f74c5f8cea 0x363c6b44dab8d42 0x17546094dad86ce))))) (q (q (q (q (w 0x36c62e98daf875e 0xe62564cd9b1591 0x13642dd4db38646 0x360a6dac6b50a86) (w 0x36e614c8db784d2 0x36ee2c785910909 0xa7a6dec55b10e9 0x34f26dfcd5f0472)) (q (w 0x8345fe822b8456 0x82a6e0c25d04ce 0xa7414c809f013a 0x2743dd4dc19b82) (w 0x11641db4dc3813e 0xcc14f445388a6 0xa345fe4dc5805a 0x37266e28d489b8f))) (q (q (w 0x372e37282f305de 0x108c51e8a690b0d 0x35c26e6c4ab15b2 0x9846b54d718522) (w 0xffc0bb853c9b9f 0x374e1d8845e9ba3 0x9ca6eac28d0531 0x363c6ebc29f00d6)) (q (w 0xe4a6ecc24d043a 0x2b9c5f94ddb86d6 0x1b746e686e09bbb 0x377e31e8c9a9b9b) (w 0x35ac6f0c5df0531 0x37346f1c64d0512 0x22c431e889d1bbe 0x379e2c78b829bcb)))) (q (q (q (w 0x308a6f2cde51555 0x1c40bf4de989c2 0x2dac369864c9bd7 0x181c3294ded8c0e) (w 0x22c46f8c9b91bdf 0x16e26f6c69b1bda 0x16742d34df395ce 0x79c1c587871442)) (q (w 0xc9c1a488a310a6 0x1b0436f82f70646 0x359a2cec4d90c0e 0x1a34326863b1162) (w 0x181c6f6869b0b3a 0x2d0c2288d068b3b 0x37b4458859d115a 0x93411185ec8b3b))) (q (q (w 0x33345b586c50d0e 0x2ff4303869b0b3a 0x359e18e8d0c8b3b 0xeda6f6c3f50a49) (w 0x98444e4df588b6 0x37e62a488aa9bef 0xfa61f483dd1065 0x8b4162800b059d)) (q (w 0x9b45fe8dfb8462 0x37f62e386a10ce6 0x37fe2f6822d1139 0x2272700c6010bd9) (w 0x38163148e0384d6 0x2ff42fe8dfb0bd9 0x32bc314828d04da 0x2dca6fdc5c70d42)))))) (q (q (q (w 0x8b45e34e078b26 0x1a845fe826f178f 0x3082704c0730b8e 0x1fa420086e10762) (w 0x306c1ef83c91c0e 0x382410e828904c2 0x3b416080e901ca 0x171c35088b1000e)) (q (w 0xbca704c0730c3a 0x37dc5fe4e0b84a6 0x304c1628e0b1bef 0xf1c1e28037006a) (w 0x171c3508e090f76 0xcc44f54e0980e6 0x1c2424e099c12 0x12043dd4e0b8792))) (w 0xfec7054e0d878e 0xe0f876e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125355869667463),(6,125355869667467),(7,125355869667475),(8,657604719695413264),(20,900812295659192457),(28,174),(31,693282995252667918627511648273),(50,14564114486),(51,9187577560622870315190),(59,16616688715103144019930474951534026758),(108,916177787583101432530488442964),(109,65289816507427531120648328),(121,703177750965524787600633831443),(175,76473745677193116820922551),(179,1067482319605670100),(193,119859250954395),(194,3383607),(218,2515266406971510306941989988876316),(260,23757406307),(261,91819019944070),(262,94018043199622),(263,98416089710726),(264,124804368777350),(267,14905419600110310195234),(268,92918531571846),(269,95117554827398),(273,16242262243),(275,161630893957126),(277,96218610016391),(286,9076816006644751515782),(293,16309248215),(299,8560118005452541993105),(301,1342130966025822218),(310,8966176068551625236614),(311,837765199746654346),(312,1053937981860438171),(313,1053944578930204810),(314,1589806406616678432),(347,11289668611578937106450),(348,11289920813158069854226),(349,11289920815357093109778),(354,102266796662930),(355,133053390700723),(356,133053122240658),(357,133053390676114),(359,8670987639222433071242),(363,14020088496554242416693),(366,129207784661197),(392,2028466290842674116885172300431366),(396,6383294111765278867592),(451,9298276039463636975790),(452,11806479192865622130736),(461,1058449279075868826),(468,14794739153262386675778),(479,15772483757),(480,1468216364308684806),(492,13873572905823675023432),(498,623997044508990749949029916873),(500,133606435135689),(508,2150183031385254387290908018622474),(510,1108013066112016550),(531,51989713904173907562283144),(553,1026944424327389329),(567,12470404365078758055954),(568,12470512451469814947858),(569,12470512453668838203410),(579,599233709365916789913845137612),(580,8929224050653963935945),(602,1139539913509388492),(603,129204361478283),(610,133606435135701),(612,1058470171877130378),(613,16617053857906804222948496783695994914),(614,1108019113089736755),(622,12987070831176628568093),(633,1026944424864309408),(634,1121521666105204940),(639,136902150979737),(640,1026940026482163865),(645,76473745596118427655340192),(655,16980467944),(660,9335174031210683580598),(663,129207784546474),(687,2028478672963555933725056765018140),(688,1794263),(708,1135030266232520860),(709,1094477526070509718),(717,13652184952592550150194),(718,139104932429854),(719,133606435119305),(728,1026942225773822109),(731,127555094290574),(738,1107986124989735047),(740,136355885326525),(752,100067102228534),(763,197919140020264),(787,1089965679099134066),(790,1639370194860736556),(796,560806112327559904653583697038207839625245),(800,1139531665762648237),(801,9298226494919463903404),(803,27112849486),(805,129757607493831),(817,136356019740883),(828,13872496542212319518776),(832,503637179181652529255754080857739783372866),(833,13724918087124272185396),(834,13724936101522781667380),(839,1135043461982863572),(840,138555110105330),(841,136355885498580),(842,138554908754132),(843,138555110105300),(846,16711925975),(860,819708462119526417),(875,9334921798841869369497),(884,14351864145614343323654),(885,13651153631026661179442),(886,14499438098204019736582),(887,14647012050793696149510),(888,14315123789751604543522),(889,2312442300355490579888528234397714),(890,14942159955973048975366),(891,15089733908562725388294),(892,15089887040847405711394),(893,1400713496383414322),(894,309521584070576447955929595929),(895,3514655),(896,3547451),(897,3121523),(899,3285257),(901,3350797),(903,3481873),(904,3547409),(907,3350805),(910,3449113),(911,3514649),(912,3547417),(915,3416349),(916,3514653),(917,3547421),(918,3383583),(922,9150593972441799458873),(923,3547423),(924,14499591230488700059682),(925,14647165183078376472610),(926,14499591248083033849922),(927,117659288272982),(928,26307543118),(929,16309272759),(930,3186983),(933,3350823),(936,3350827),(939,3186995),(941,135255098466470),(942,3350835),(943,36574286156372784414244886),(945,3449143),(947,3547447),(949,11548112178695171801122),(951,3350841),(952,3383611),(953,1103507267595632840),(957,1878131345130750012),(958,80273610948675),(964,3547457),(965,1108019114164297941),(966,2028448957264014187361744988487686),(967,3187015),(968,1139516821147566234),(969,29319845722928921511723030),(970,14942313105852063088706),(971,15052993570294320398402),(972,3285347),(974,3318105),(975,1139544861915447469),(976,262466865186225991416331452422),(977,3383631),(978,106115221397649),(979,3481935),(981,3187027),(984,3383639),(986,284755528881373903497283764246),(987,3514711),(989,80273610948638),(990,1843401),(991,10551893412126692425745),(993,3514715),(996,1139540463399444699),(997,1089951383434608754),(1001,37782916796576829731733536),(1002,702641815480746012),(1004,1116972981198831736),(1005,1053922586415644778),(1009,8929287106547042967691),(1012,1094504467595501786),(1015,26296350451642499535708185),(1016,3579064710499651502097),(1017,3579060201952221806617),(1018,1108015815629045895),(1019,1135037413930401964),(1020,3416435),(1021,3449203),(1022,11806353092076122865689),(1027,122408203798455938494070850),(1029,819708462857895969),(1030,139104597016749),(1031,8043735295270199910538),(1032,106115489833105),(1035,30225064172449968842620944),(1036,1292566082363998234),(1038,2810167),(1039,11585118278274758623261),(1043,1107986675685277831),(1048,1026919132875260050),(1049,133606435258566),(1067,684627416971264024),(1068,75264709114054304085754030),(1084,11806208973589243494429),(1085,66801121396443998319747208),(1101,14832763085),(1117,1058449279075852442),(1118,16712040656),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,74357941011906633402073300),(1127,80273610948686),(1129,14315123807345938333762),(1131,981864992377716826),(1133,1008886590141939808),(1135,130307833028746),(1137,65893393987040003142942866),(1139,27808651527870649867649038),(1141,138550009200764),(1143,15772115115),(1148,1139547611433165016),(1149,15772287149),(1150,9298280542513038860504),(1154,12987070831177367224400),(1155,12618009843415447429145),(1244,125359158403281),(1245,2629919),(1246,1445673074652561430),(1247,10551947470165694996502),(1248,29319698112935438443741216),(1249,1292568830941724704),(1250,102816283074587),(1251,3449209),(1252,1697892797673570336),(1253,8296213655892576140887563882962958),(1254,26599578134303431016497166),(1255,3088737),(1256,36574286124865180886564896),(1257,12986944725439260139551),(1258,2892063),(1259,1589788262728384526),(1260,3088695),(1261,2028448957264014187371642338213922),(1262,1107986123713880115),(1263,8412728728488691105946),(1264,1544801200426909752),(1265,1058448728514674830),(1266,1094478076094898346),(1267,86441553801713007995387935),(1268,792347517355601883927392223264),(1269,129204092354590),(1270,10551947470165694996494),(1271,86441775180659589822799886),(1272,1008885485730537503),(1273,1094477525801844870),(1274,282280554095039643588122443794),(1275,11437526296992653131814),(1276,1062978716421144715),(1277,129204361732235),(1278,10551974489564368805902),(1279,139104596893867),(1280,2629947),(1281,309514328670813196232205615135),(1282,8154325639884241059904),(1283,139103993397456),(1284,2040044),(1285,1108013066850066607),(1286,1121531562313572527),(1287,9335174032860487762098),(1288,37783396492986989851140125),(1289,19647258394216945615552526),(1290,2028448957264014187371640995880978),(1291,3121505),(1292,1818839),(1293,963850593868234838),(1294,7969714099905478328377),(1295,851266649557827614),(1296,3514721),(1297,2892097),(1298,1445708812874547232),(1299,1013431976446206112),(1300,1292586425543950368),(1301,309517654212968340240143351840),(1302,707150362641645626),(1303,3383643),(1304,29319845736440270149648410),(1305,2842939),(1306,3416379),(1307,2580767),(1308,3121499),(1309,1134987379708313724),(1310,1139536065151606984),(1311,139101174341792),(1312,16980582635),(1313,12282355882),(1314,29319845722916825407553568),(1315,609139647531830052522932445385),(1316,2629943),(1317,968375087236792470),(1318,1414228693312036890),(1319,999917878961684615),(1320,1292563883072208918),(1321,16980418780),(1322,3449175),(1323,2810143),(1324,26599578080260235488083990),(1325,3088727),(1326,2547999),(1327,1292563332980850710),(1328,10588949044705714552854),(1329,963870386218524806),(1330,9150548936445525671993),(1331,1107986125593895062),(1332,1139536064883155144),(1333,9150593984536427307062),(1334,2892119),(1335,3416445),(1336,7121285487298574753916),(1337,11326598117525976858630),(1338,16980418748),(1339,136904366031017),(1340,1139547611231617208),(1341,16510623959),(1342,106115422945453),(1343,1108019114365698226),(1344,1139516821147631770),(1345,103366643826827),(1346,129205167055014),(1347,1062978718233223343),(1348,2580791),(1349,1400652473420890138),(1350,9335174032860487893170),(1351,133606502391978),(1352,1139536065151606993),(1353,3416411),(1354,2842967),(1355,1108019114768220338),(1356,12765664863547799822362),(1357,1139547611231748312),(1358,2744607),(1359,135253219205289),(1360,123708011643033),(1361,16980467920),(1362,26599578080260235488075790),(1363,127556637876399),(1364,100617059385486),(1365,1916958),(1366,1134992872366907451),(1367,8929061886975671803965),(1368,12765709898993713274909),(1369,9298212941231439749181),(1370,19647110820264355939139598),(1371,9076892583234062663827),(1372,14832328853),(1373,135256239546578),(1374,102816082411659),(1375,100617059377294),(1376,12617969311018801094687),(1377,1777865),(1378,36574286084332234618626073),(1379,73146911988719982226849931),(1380,1135030266030686301),(1381,129206173802669),(1382,1116994424628682904),(1383,3039547),(1384,770203506942501000),(1385,3383667),(1386,1116998273120780461),(1387,37783211921949166198521888),(1388,1139536064882999453),(1389,3039543),(1390,16576823382),(1391,37783396497499936804012088),(1392,1855518784631537696),(1393,1445688469694595098),(1394,19647258443769736931311642),(1395,125359426797777),(1396,2028404384168011861222355525255174),(1397,1693481561117065272),(1398,13872496542762679066649),(1399,1135043453391888414),(1400,16576872534),(1401,9150639008432972570679),(1402,36573843362457421347078166),(1403,1116976274834137143),(1404,29319845686869884500394006),(1405,14020088512500852293692),(1406,3121467),(1407,129207784136843),(1408,129757406134416),(1409,129207784038539),(1410,1589837195895308344),(1411,139103993348266),(1412,106114214789273),(1413,129205167054990),(1414,139102985822269),(1415,18136064262251954405949466),(1416,139104597401820),(1417,864757652734271518),(1418,13651108582383788974135),(1419,136355885498585),(1420,6490985149463174725240367836741664),(1421,103915594293390),(1422,11585073225236054728730),(1423,106115490046121),(1424,15839396041),(1425,1094477526137757862),(1426,1117027414004564156),(1427,1139539913643598028),(1428,1693488162481840216),(1429,1135040155125456974),(1430,1693481561116835896),(1431,1139544860908855483),(1432,1396207697464320022),(1433,9150449786876590481433),(1434,1094495120404332698),(1435,1026944424931451080),(1436,7084252354570109820987),(1437,9076798001593969860743),(1438,1026942225639637192),(1439,8966176069101918019757),(1440,1026944424662982860),(1441,1121521666642092236),(1442,1116998273120706712),(1443,2332724719933924086383570313297926),(1444,13872496542762007986201),(1445,135805323829418),(1446,114362162716832),(1447,76171514222288910174322900),(1448,1013431976446238880),(1449,74961702850856956909060248),(1450,1094477526070542490),(1451,1013431976714641568),(1452,139104060407869),(1453,819708462119526429),(1454,8043744272225300602907),(1455,7121294492848293650486),(1456,1292563883072307222),(1457,16309272791),(1458,1108019114164330709),(1459,74357904041855093361516698),(1460,1139544861244612796),(1461,1121531563521802409),(1462,1139547061408727245),(1463,1292586425544015904),(1464,29319845722898681519357974),(1465,609135416291465904370356535446),(1466,10551929440923711389721),(1467,1094498968359362743),(1468,2842911),(1469,309504657042854804172140847118),(1470,135253957615782),(1471,1292566082363932698),(1472,2040030),(1473,8634076146574324023500),(1474,16926990841650492131688462),(1475,11806479192865420607517),(1476,36574286084320138514333728),(1477,1013424827337719824),(1478,14020088509751536091179),(1479,2040016),(1480,29319698144468883111936022),(1481,846779545692643467),(1482,27808651491856696322809878),(1483,136905574121656),(1484,1026944424662892697),(1485,1704041),(1486,1693467817221488696),(1487,13872888358678435471385),(1488,1026916933784887442),(1489,1044960472439881901),(1490,1292586425275514912),(1491,29319698112917294823981070),(1492,86441553801710807428620317),(1493,10551803340134145040406),(1494,1108019114164265138),(1495,68916704768357243251392650),(1496,5756068777307792465944),(1497,12765709902292852490266),(1498,139101174235293),(1499,1008911879311458337),(1500,16926990841650492131721238),(1501,114852565094406981989965883),(1502,75260244393928839265746976),(1503,29319698112917294823981078),(1504,1441240395807162424),(1505,26599578080272879938953242),(1506,8966176086144348250251),(1507,135255098253481),(1508,135255098319017),(1509,12986944725439193096224),(1510,1107986124989735062),(1511,15839502541),(1512,136904365760681),(1513,10588976081698453446681),(1514,1139516820946133145),(1515,119861063278730),(1516,76171477315286115313942738),(1517,16712098014),(1518,1589839395724034140),(1519,8633913992245572583562),(1520,8302034751047790174353),(1521,10551929453568162258970),(1522,37782510927659966457446429),(1523,68916963058801972490772634),(1524,9076798002144061571207),(1525,9187586568370605449369),(1526,139103993200841),(1527,8412728729588270268576),(1528,66497229585940075653529739),(1529,1704137),(1530,1950088878576943126),(1531,29319845686869884500393998),(1532,1121520017039089872),(1533,15839338695),(1534,11544100894),(1535,2515308503280075497729613917339700),(1536,262473513392650549699564290058),(1537,8043744303020015976651),(1538,9076815998398145806471),(1539,8296213655892576140887563882840074),(1540,1108013066850066601),(1541,1012672734756945604285477224482),(1542,8043744298621432561863),(1543,9187537022178440257753),(1544,9076843043637826224327),(1545,1108013066850320584),(1546,136902151209143),(1547,36574286124867380446691360),(1548,37782916796570231252451357),(1549,9076843043635678527656),(1550,1139547611231781084),(1551,12765561280205473407007),(1552,623996742277540349892034724050),(1553,36574286156395326617550880),(1554,15839371409),(1555,74357866968201516813566098),(1556,11437373169657520209951),(1557,73752592536779443454320793),(1558,1139544861982810325),(1559,1062978719844090060),(1560,1139544312227045589),(1561,103366643630131),(1562,1121524415622447308),(1563,12952510521),(1564,1013431976244936864),(1565,1121502422503899308),(1566,869297544366366874),(1567,1933417),(1568,116560246309013),(1569,16510623963),(1570,16712106200),(1571,8117414157133615882380),(1572,1121531562313826504),(1573,1108013066850345174),(1574,1990878),(1575,1585381974309797920),(1576,1585396817716772896),(1577,136905506881749),(1578,106114483224733),(1579,1108013066850001065),(1580,11678351528),(1581,1013431975707648145),(1582,1933481),(1583,1108019110942253139),(1584,1108019665059864627),(1585,135255501094951),(1586,86441553801698162977775641),(1587,8265136760399987286172),(1588,1139540462862180509),(1589,10589367913558135283737),(1590,1121521666105114777),(1591,136905506955477),(1592,12953550881),(1593,1783485382936592428),(1594,9076640358011872919699),(1595,2039889),(1596,37783211921963461326110746),(1597,299616249518986732073845473305),(1598,1292583676697788442),(1599,106115422855328),(1600,4990074469669792943508653083770934),(1601,76171514222288909905887433),(1602,284744042757759830836367278102),(1603,1139544860908806301),(1604,96218677207186),(1605,819708462119526425),(1606,1843415),(1607,1139539913106604205),(1608,36573216146123571549315086),(1609,41875712504036033588691230291850854546),(1610,269902968788159846498022473772),(1611,849303339624973870246088081440),(1612,1818807),(1613,1933513),(1614,31737992437986521172475938),(1615,119311374540951),(1616,7626953570371634206016490371997718),(1617,9335119983616638746824),(1618,11806479192865622130720),(1619,3039579),(1620,11806479192865622065184),(1621,74357129229057799958421639),(1622,15839395945),(1623,133606502392010),(1624,1139539913106481325),(1625,15772287181),(1626,1139544311555875029),(1627,11745444009),(1628,9335169527061367455956),(1629,846853145309220565352855535686),(1630,2312442308819152052944432278290450),(1631,129758144512218),(1632,1089974476467519658),(1633,12986944727638820380743),(1634,29319698144468883111927833),(1635,1585396817716805664),(1636,1139539913106366621),(1637,1933393),(1638,139104932946089),(1639,139103993200745),(1640,1139516821147631786),(1641,9335110974768116670676),(1642,75260244393928839265738784),(1643,139104597278893),(1644,135255098466502),(1645,15168364745),(1646,10551785325735635533849),(1647,1067475172176052429),(1648,1094478076094898330),(1649,93696068076206599713513494),(1650,10551929453568162258958),(1651,282280554205729115229634494482),(1652,74357904023837396048470163),(1653,9187586567821520969938),(1654,9150634522432981614804),(1655,12987052816778589241376),(1656,3039575),(1657,1121531561642369177),(1658,136903694557337),(1659,12618090910408166268950),(1660,12618090910408166268998),(1661,309521584070535900715876286496),(1662,8965964399367460831366),(1663,284753715345052483775252078606),(1664,1562782060006162458),(1665,16926990841650492131713038),(1666,8560316192426536075464),(1667,9335174018565091754189),(1668,138554908754137),(1669,12765561280206010277917),(1670,1121523865061097655),(1671,116009685147786),(1672,819690869933482013),(1673,15704965174),(1674,7121294495598012334134),(1675,9150404751430072582169),(1676,1058448728716075162),(1677,133606435012778),(1678,14020088505352482938909),(1679,11745214507),(1680,123615100291544634567647238),(1681,11806479223652350337056),(1682,114859759342597481028821024),(1683,1026944424931295389),(1684,11806208973589042167833),(1685,103366643761299),(1686,13651153631026661310546),(1687,1967611635298214669523208527618065),(1688,133606233653414),(1689,7121276478450052571190),(1690,128108004237482),(1691,819684821075894287),(1692,10551947455322220896270),(1693,128104850079913),(1694,96218408689799),(1695,702614870398582801),(1696,13651113095330338922551),(1697,609134810942670958924904456214),(1698,1008921229120831632),(1699,1107986675685253270),(1700,98416425255046),(1701,74357904041848494076903570),(1702,9076892583234062966962),(1703,788210208669253766),(1704,11806208973588706598929),(1705,9335047917225567240220),(1706,76473561110659443088392348),(1707,1418697662014308402),(1708,13651113095329265180727),(1709,11437499272096421175334),(1710,9076847545038497456278),(1711,135255097991303),(1712,136905708290214),(1713,102265051004955),(1714,12987070831177165439005),(1715,1121523865061089449),(1716,125356071026856),(1717,129207784284330),(1718,26296202859679909463449614),(1719,1026922981165957178),(1720,1067455927769473054),(1721,103366643802285),(1722,842269349062525062),(1723,103366643802282),(1724,1139547061408858300),(1725,105564660367424),(1726,9076622340865188372615),(1727,9298276041113441419442),(1728,1135037413930442924),(1729,138554170474668),(1730,102816283992218),(1731,124258102993062),(1732,9076816015441985323142),(1733,1108019114768122022),(1734,1108019114768400550),(1735,101716571013289),(1736,135255098179655),(1737,9335142475223409205418),(1738,1139539913509019818),(1739,1139539913509036205),(1740,842269349196808334),(1741,1135026963334570077),(1742,9150566928848098377817),(1743,127558651486420),(1744,8264979100320718872634),(1745,68010268631032906560807060),(1746,7932924208295196147847),(1747,1139547611231781052),(1748,8670987648018593210506),(1749,1112517766391840934),(1750,68915893012529461171970218),(1751,135255299997910),(1752,16510656726),(1753,136902151053472),(1754,930998919811034300810877706296),(1755,9298203951079246626987),(1756,9298203951079246626982),(1757,1013432525933666450),(1758,702630267856855070),(1759,135255098253447),(1760,842269347384795166),(1761,788210208870621214),(1762,11745288327),(1763,130303604883486),(1764,98418035974282),(1765,8228076619822955544714),(1766,9335115476167445512380),(1767,129207784300717),(1768,8670969634721742692491),(1769,1008923428546740368),(1770,130303873360038),(1771,8633913992245572624550),(1772,1053944579802652841),(1773,139101174456504),(1774,125359426797769),(1775,16980189357),(1776,128108339781802),(1777,1062978717360709805),(1778,139102248083486),(1779,8634089657373206134988),(1780,36574286156395326550442016),(1781,914332989407846546),(1782,12765628834750780792858),(1783,16711811241),(1784,1121521666373656745),(1785,8412728729588270301396),(1786,1026937277300441233),(1787,129204093255710),(1788,981853444753825822),(1789,8966176076797962141726),(1790,4929207428981878830835350341992478),(1791,1108013066849951774),(1792,1121531562313457830),(1793,129204093018142),(1794,1058470170803134494),(1795,74357350608003835788214422),(1796,614091710399974259853595336734),(1797,8043744303020015943879),(1798,8966086009754559266846),(1799,581900735132008105746338742471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452349,get4 s2452349 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452349 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1461784830f75 0x2eb47068e0f0756 0x18740398e090ce6 0x38262e386a11162) (w 0x300c24183ff0f75 0x38466b58bfc9807 0x17f46ff4e138b8e 0x171c3508e091c26)) (q (w 0x1a846fd8bac9bff 0x37fc7024dfb8b8e 0x328c6104e058b8e 0x22c41e38e0d1bf6) (w 0x37fc65785c70d42 0x32bc14687f49bf7 0xf2435085c70c52 0x1fd66ff8e051bf6))) (q (q (w 0x308407486d30a7d 0x37ee241866d0ce6 0x214c562c4e71589 0x118468780e1029a) (w 0x227c16782c30ce6 0x2ff41268231045a 0x18a4657828d0d42 0x37ec46586750b8e)) (q (w 0x1d6c4548e050f76 0xf741e183c507c2 0x37fc65787f5075a 0x171c35088b1116e) (w 0x37ee53b8bfc8feb 0x300c6578629051a 0x171c1d583dd078a 0x371a6ffc7f50d12)))) (q (q (q (w 0x304c2978caf0c02 0x38346ff83b71c1e 0x1a242e386a11162 0xdc6fe4dc78fea) (w 0xa345fe86010bda 0x1fd42e386a1195e 0xdc16087ba9bfb 0x306e35085ed1836)) (q (w 0x22f26ffc2f30589 0x14bc6fe841b083e 0x1fd434488b1076e 0x373c60d441f8b8e) (w 0x17fc6fd85c7043a 0x371c339841f07ba 0x107e3fa85c70d42 0xb3c707853317ad))) (q (q (w 0x1a84336829f1702 0xafc0334bd78b8e 0xf146af803717ae 0x19bc70680ed0f76) (w 0x1a84458841f0cda 0x22721e2c7f50b8e 0xf141328b03053a 0x1fd45e88bfd0b8e)) (q (w 0x35c45fe42658b8e 0xf742ff8a7710b2 0x9b4311852f076e 0x1a844588689058a) (w 0xf1400580050b8e 0x99403382650fea 0x300a132c7f50b8e 0x18a429783b70786))))) (q (q (q (q (w 0x19cc1e280051162 0x1a842e38265175a 0xeda132c3c51c06 0x1942136c6310bf6) (w 0x9446fb43c59bca 0x20cc2e386a10be6 0x944708441f84ca 0x99441986a10be6)) (q (w 0x1b8a132c5c7083e 0x217220fcad906f2 0x216a3fac93709ce 0x21a242cc91f09ce) (w 0x26625e8c4e109ce 0x2f465e8887109c6 0x2f5e4ba84ed10c9 0xe62601c4ed10a5))) (q (q (w 0x2f5c4bf4c1b862a 0x138c4b04bd797a2 0x1c0c3664d7190c6 0x2654271886c8e07) (w 0x37961ba83929b8f 0xb2a6fbc06b0531 0xb2e17982ef01ca 0xa5e12c808b052d)) (q (w 0x2ff26fdc2891485 0x9ac4fc4dfd86e6 0x37de6fb829e93f3 0x1b84031842b010d) (w 0x289a701c1ad0366 0x2ff2702c3ab1732 0x99445a4e098646 0x1b0425381669c1b)))) (q (q (q (w 0x19820b3c6c51b06 0x33c62338cf719e2 0x19ca707c251053d 0x181c6c14e118d32) (w 0x35363518d4c9c27 0x35a266ec1c319b9 0x35a26d7c22d1b5e 0x352270ac5d3045a)) (q (w 0x385e1a1834504ce 0x386619283690729 0x27c441681e91159 0x386e2b589de93e3) (w 0x1b8270ecb410b7d 0x175c3214e1f86f6 0x34ce18b8d328c87 0x2c225dbc9f1176d))) (q (q (w 0x1a645464e2183ee 0x38660f68e18951b 0x33a2616c68b1859 0x1a940af4ce98d56) (w 0x20c6007883082bf 0x3692711c2610539 0x174c3f14da58252 0x291e1f18a468fc7)) (q (w 0x3192641c3af1905 0x175c1364c658386 0x308655d8c2084db 0x331265ec3a11979) (w 0xe7c1fc4cc589c6 0x107e110841e87f3 0x2e8a709c21d1c25 0x140524ba38442)))))) (q (q (q (q (q (w 0x2c56340a38146 0x1bbc386809a814b 0x266c0e48896958f 0x24c64988d6e9c4b) (w 0x5fa655c02d1955 0x2b5a6b7c005000e 0x19dc4f04e2786c6 0x171c60849e199f2)) (q (w 0xe4a608c8330d42 0x11244274e29959a 0x11244424e2b92e2 0xa341394e2d9056) (w 0x38c630e80731c5f 0x38be14c8df71c5d 0x1002719c3151ad1 0x38bc3264e358836))) (q (q (w 0x38e62eb8c2e9c6f 0x38f62e98e3b8766 0x193271fc31518b1 0x22b2720c5d50bae) (w 0x1bc6444e438b4e 0x391e51c8afa9c8b 0x188c310807304dd 0x276e07a89da9c93)) (q (w 0x351a059c0930165 0x37f41ca4d478d52 0x39361ac8afa9c97 0x1f626a7c00f1a9d) (w 0x269c004800d001e 0x36266c485f29c9f 0x265c4c18cf712e9 0x394e1fa85269ca3)))) (q (q (q (w 0x39564be86771301 0xf1272bc2691aed 0x98414c43c58c7a 0x2ac451c86ce9cb3) (w 0x396e21580889473 0x35a272ec47b0a7d 0x38c1a14e5f86ce 0x9c613883429cc3)) (q (w 0x35fa731c61b0c99 0x18f43704e65857e 0x18f4592880c9ccf 0x39ae2be8b409cd3) (w 0x31ee0ad855118f5 0x188a1b2c365042d 0x3c1084e6d84d2 0x39be2e98009001a))) (q (q (w 0x1a52738c00f0415 0x15444c646958946 0x15444c54e73912a 0x19dc48f4e759126) (w 0xd1403881809cef 0x43467b40719a56 0x39ee42c89109cf3 0x39f6351847d0cd9)) (q (w 0x39fe351847d17d1 0x3a060ab81550ded 0x19c2741c1c10731 0x3a0c4514e858d4a) (w 0xcc1784e8783c2 0x2cf2019c2bf1646 0xf7626884d707ba 0x2ff2744c4e719ed))))) (q (q (q (q (w 0xf1c2f84e8b86de 0xbc01682f29d1b 0x2c0e58189e29d1f 0x292a748c58f1155) (w 0x8dc1774a4b824e 0x362274ac6a91d27 0x3a444564e978462 0x1b3a748c55b0aa2)) (q (w 0x2bea62fc52318be 0x214a74cc5a3142e 0x21d40ed8e870642 0x3a1e1b38bfd06d2) (w 0x194c315843f0fa5 0xd2474385fd0c9a 0x22b42ad836717fa 0xda443a836b1172))) (q (q (w 0x3a1e0bd8c888fa7 0x1b1274dc2651165 0x18045cb8d099a12 0x32da74ec3230d36) (w 0xc845504e9f84d2 0x139c0878af49d43 0xc8c5cb4af5860a 0x3a9615882e29d47)) (q (w 0x39ba381c7030cb9 0xc747374ea79b1e 0x1bc0398b349d53 0x3ab619486c29d57) (w 0x21ac006800f10ad 0xce242bc86b0012 0x14e40a984611aae 0x1b946df4d578a7a)))) (q (q (q (w 0x3400487da9b7f 0xbca3edc99f001e 0x3abe372831b0452 0x832758c25d1a55) (w 0x35fa759c00f0012 0x164c4b14eb59cde 0x3400488ce9d6f 0x222275cc969001e)) (q (w 0x6ec4f68ebb82b2 0x83414c8c589d7b 0x2275fc3750416 0xe4c1ba8ec19c82) (w 0x3b16720800c9d87 0x3b0c1c983751d7e 0x3b0e720800e9d7f 0x3afe1c983751d7e))) (q (q (w 0x1932763c7fb0e61 0x1a1c3604ec98daa 0x11541db46c18d32 0x181c76483929d97) (w 0x3afc3038ea31d7e 0x3aee0b68eba9d47 0x82c10682991875 0x18f4006800f0012)) (q (w 0x30ee75183230bae 0x35a275fc36b0db9 0x316662c8ec99c82 0xa62766cea30646) (w 0x2032767c22504b2 0xdd4751864d0d7a 0x244261dcc3b1d9a 0x2192751c8651a06))))))) (q (q (q (q (q (q (w 0x236a766c1190216 0x3b46006800f0012 0x6cc0d68063010d 0x58c0b688749da7) (w 0x3b5e0ad887e9dab 0x2174450810d1251 0x216c08689109db3 0x73c4214edb9d9a)) (q (w 0x340084edd8396 0x3b464c98ed09dbf 0x2dca313c00f0c4d 0xb925b9c59308fa) (w 0x56466e4ee18232 0x3b9608c8a5e9dc7 0xe2a6cac2631b29 0x96a773c2ff039a))) (q (q (w 0x3ba6199833500ba 0x2ac2749c6e51d25 0xf542fb4eeb96f2 0x35662338d589ddb) (w 0x96c3a887ed0c59 0x17413e84151ddf 0x206c19a83330d9e 0x1c0c4008ad30e02)) (q (w 0x2012778c3510cba 0xb4415c86830eba 0xf9c05a804c8573 0x17642ea86be816b) (w 0xd0417482988ebb 0xd8c2a88a389de7 0x3a1615f8e849473 0x3212680cd010a49)))) (q (q (q (w 0x3752642c9111db6 0x19144b04ef5846e 0x18b277cc97b1def 0x154c3ca47eb8fd6) (w 0x1ff618787fc9df7 0x35da605c35d1815 0x154c3cb4efd8522 0xffc3144eff8aae)) (q (w 0x2f2e2758bca9e03 0x89a77dc5571df5 0x356c0118ee9042a 0x1dc40c28ea50562) (w 0x3c1601182269e07 0xbee18182fb0df1 0xeda181c1711435 0x39546a04f078eb6))) (q (q (w 0x27455e4d4192fa 0x3c266af8d88957b 0x15242ab8ad30d01 0x2b5c3bf84e909d6) (w 0x19ba340c38b19f6 0x5a43744f0b8b8e 0x2e5e2fc8b969e1b 0x31b44e9843f1965)) (q (w 0x280c53286c309b2 0x21943bc8a2112f2 0xccc3b8877f1dce 0x1b0e488893f06a2) (w 0x153c14183d51929 0x1b3435a86b30a9a 0x299472a8afb0712 0x163c4b98b9712fe))))) (q (q (q (q (w 0x254c37386c312ea 0x1dd44e386c712ee 0xccc3b8881b0efe 0xd44488897d0562) (w 0x2bea659c97b127e 0x25fc5328e551b6a 0x29926dac97d0d8e 0x1b9449f8a031702)) (q (w 0x3c2e785897a9e1f 0x454172801f0379 0x6143b883371a42 0x13ac3bf8eff0e5a) (w 0x29945c4838b15ae 0x23444bb895312fe 0x24fc0ea83511222 0x171c1168e009e23))) (q (q (w 0x19d4788873f1c03 0x25ec13082591e16 0x31ce39d8c729e17 0x1b3436782830aae) (w 0x206c361838d0cea 0xbdc17e82f90efe 0xac41998a030ee2 0x25dc0ea8f0b12fa)) (q (w 0x24fc1a8891111a2 0x1942361c97b04b2 0x35fa785cae704da 0x1cfc788c5c71c02) (w 0x3c4e4bd82610d8e 0x24fc5328bc11b69 0x25fc2e18d409783 0x32cc12983270bda)))) (q (q (q (w 0x1dd43fd86c7045a 0x1dc43bf8ee710ca 0xd444be82b10666 0x32ce39f8911127e) (w 0x30bc1d885f90d1d 0xf2c373858f1826 0x18ac20a87dd0f2a 0x1b3c2e182090922)) (q (w 0x19d432e865f0d9a 0x1dc43fd881b1966 0x25f415883330eea 0x254c36189751e26) (w 0xd44363891112ee 0x98412c88a9127e 0x1b0e350868f92f6 0x24fc1a8869b1781))) (q (q (w 0x3c3c4ba4bc18dca 0x271c3bf881b1782 0xac419987750ee2 0x244434786c312fa) (w 0x964454893f06a2 0x28241468d828d1f 0x2f0622e86508d87 0x1a3e4948ef70d1d)) (q (w 0x32ce36385c71afd 0x2a3c70086330e7d 0x194a659c97b1966 0x1a846594db588ba) (w 0x82469087de9967 0x3a9419a8d410046 0x6143b88ad313ee 0xd4436388d112a6)))))) (q (q (q (q (q (w 0x32526a0c97d0562 0xa0c24a83d5082a 0x1ad43598afb0d9a 0x1dfc404881b0712) (w 0x25fc5328e551a82 0xd44363897712a6 0x3506488897d127e 0x1ebc237c46f0cc1)) (q (w 0x4442f68d210b86 0x3a9419a82250046 0x6143b88ad305c2 0xe2c2a985490efe) (w 0xac41a881d5177a 0x170c7784f0f8bf2 0x311464186751826 0x17e47878975181e))) (q (q (w 0x1b1c468897912a6 0x303e4be82b112f6 0x1bd43a4874f1e05 0xfec3124ef180ba) (w 0x31b44b98f038c62 0x17e45de86c50a92 0x2ef61a881d512f2 0x143c787c5f90d89)) (q (w 0xbfc4328bbd12ea 0x24fc6a08c0f05ee 0x2ef6454891112f6 0x32cc5de869b1a81) (w 0x15e42294bbd9152 0x2e64607c5bf0b76 0x20fc4438cb398b6 0x1a3c77b8bbc9a83)))) (q (q (q (w 0x1534238468f9252 0x1bdc29285270f5e 0x44408a80590c2e 0x28bc4df89ed066e) (w 0x11c60b6872d0ee2 0x7440e38d4112e9 0x21944bc81c103aa 0x8c778454d839a)) (q (w 0x356c19a8333019e 0x1dfc0c287711d4a 0x2c25dec2b10716 0x2eb4242407780ee) (w 0x8941734d418ce6 0x2ef63228bbc9de3 0x367a789c3cf1979 0x171c5478bad04da))) (q (q (w 0x25842ca864512f6 0x1cbc51a833704b2 0x1b944bc808b13da 0x3c56454897302da) (w 0x19bc230867518f1 0x177c3294c798ce6 0x1f342d2829f087e 0x31e42e3897b08e2)) (q (w 0x195c46889530a92 0x3c2c6cf447182da 0x19144bd85c7175a 0x3c54238897512c2) (w 0x1b94454897912e6 0x286c135862888e3 0x19cc6df84830a66 0x2584322897b0b8e))))) (q (q (q (q (w 0x24a462686e508e2 0x7d41cb44719222 0x3c2e626859518f3 0x14cc6c48ba10c51) (w 0x171c3398dbf0906 0x3c2c4b0864512f6 0xd644438c4d0dca 0x24a44bc84710692)) (q (w 0x7b41cb44718d1e 0x2b9a78acedb1e17 0x2a4c62f4f1798de 0xdcc39f4c5f94de) (w 0x3c5678a89be9e33 0x347e19b808b1a3d 0xc8439f4f1b8376 0x7b41cb839906e6))) (q (q (w 0x3c7e045829e9e3b 0x221c2b581f513bd 0x3c864bc815302b2 0xe641b9824d0e7d) (w 0xa7c41f81f1072e 0x32da791c08b012a 0x89414c4dd79bae 0xcdc76782e49e4b)) (q (w 0x1cbc3988a350ec6 0x1cdc3808f1a9e4f 0x101c30787a09e53 0x44408a843900b6) (w 0x27b45d985a50da2 0x1f0c510881b137e 0xcd43bc87710dfe 0xfe2795c54902da)))) (q (q (q (w 0x10b42038465079e 0x168c2d2805f0c2e 0x1f3419c8bb30a46 0x1cbc3968a351526) (w 0xd241ac88871e2a 0x23444bb85491e56 0xfe60b689110562 0xe5c78e8b1b06fd)) (q (w 0x2ece76d808b03f6 0x1de437f89bf13da 0x244415886c7066a 0x24a41fc897502da) (w 0xd6463c88869e2b 0xfe44ba8f150692 0x31c50a43f99252 0xf3c33e867f0822))) (q (q (w 0x1b3c36881990372 0x1ca437f85a50b46 0x3ca43bc87d7104a 0x221c0ac855b066a) (w 0x25dc4a981311e3a 0x27f479188868823 0x3b3c173467d9756 0x1cc451a87630666)) (q (w 0x3b6c4b0867d0e5e 0x2444158841110ca 0x6e45d981ba8823 0x3c8419a87790dfe) (w 0xac4363841112ea 0xfe44b989291222 0x2544b043f992fa 0x7c417b883f1d46)))))))) (q (q (q (q (q (q (q (w 0xac41cb83931e3a 0x221c494891112fa 0x24a41fc834906b2 0x376478c43f99152) (w 0x10460fa83970732 0xdfc17082891e49 0x19f61cb839905ee 0xfe6347847107f1)) (q (w 0x73c4438f1d10c9 0x19144bd44718392 0xa241488961151e 0x7041cb8f1d06fe) (w 0x285651b81be8cff 0x3c6420886a11e21 0x19fc43281c3110e 0x11c44ba81c1072e))) (q (q (w 0x19f40ac8a8a8823 0xd2449486c7110e 0x1bec752467d872e 0x3c7478c8edb1b1e) (w 0x10444be82b10cfa 0xd2449486c71222 0x22a41cc82f7072e 0xfe634783f90382)) (q (w 0x373c6df8daf1b11 0x2584322897b0b8e 0xfe41638c4d0dca 0x104608a86e887f3) (w 0x31c00e83cf0f19 0x1b3c2098053093a 0x6ec0dc85a30b4a 0x288440d819b0332)))) (q (q (q (w 0x1de43b887290dfe 0xd640ac855b066a 0x5b42a48af8879f 0x19f61bc873e8827) (w 0x19fe39687711e35 0x3be2347c5fd0a3d 0x326c56c46fb8c5e 0x25e4545c63d0dc2)) (q (w 0x31e61168e2e9767 0x19d45754daf8c5e 0x3a8e6d78c5c9b7f 0x3a8c33e8bb30e7d) (w 0x16ea33ec3f91302 0x2b9c3284bb39732 0x19fe33f877e9d47 0xbdc53285f90d81))) (q (q (w 0x3c4433f838a9e23 0x5641a783f91302 0x19f449f8929110e 0x124060467d9152) (w 0x3c462a58d0a8cff 0x342c20680f51979 0x2a4c0cd819901e6 0x1d1437840f38e4e)) (q (w 0x2994520897a81eb 0x254c4b08bbd0c8a 0x24fc1fc898111a2 0x1036494897d1222) (w 0x1b841fc86fb1301 0xd243a2c3f91302 0x1cfa206c67d081a 0x3b3c1994a418c7a))))) (q (q (q (q (w 0xac433e897c977b 0x14ea33ec9111252 0x101c3c64cbd8b1e 0x45402d8f15891e) (w 0x148c2d185a50222 0x28844df89ed183e 0xcd43bc86ff0f86 0x25cc1e5897502da)) (q (w 0x254c2ba8ad90afe 0x22a4468897912ee 0x5645714f198a86 0x45402986e895c7) (w 0x5645d581bb0222 0x1bfc0cd82810de2 0xbe419a87790e52 0x254c1c6838b05fa))) (q (q (w 0x24fc48888d112ee 0x221c57181590a86 0x14e45489111e32 0x44408a80591e29) (w 0x307c29185a30b4a 0x28840dc81bb0672 0x1e1c3968771145e 0x307a571c16d0efe)) (q (w 0x16402d83391466 0x6ec08881150dd2 0x13c278ac16d0372 0x1f3429185a308ca) (w 0x3c54397872d1526 0x85c3ce8a7912fa 0xc0417e85110de2 0x25dc4a982f714ca)))) (q (q (q (w 0xf2c098891111a2 0x19fa278c93f02da 0xa9441f81eb08b6 0x6ec78a808b0de2) (w 0x5b4468897712a6 0xa941fa844e8cff 0x1d3c10b87a904b6 0x123c20387950e7a)) (q (w 0x148c2d185a500be 0x2a4c3e68339183e 0x19fc397872d146a 0x5b457184f1071e) (w 0x15fc4b983cb12ea 0xd2c443857515b2 0x254c029834d069e 0x2444468897912ee))) (q (q (w 0x14e2a188a9127e 0x168c1a6848f0995 0xe3c203852305be 0x1d8c3e68ee71a52) (w 0x1cb45718af91526 0x26fc5ca872f0e62 0x25cc1e5897502da 0x254c2ba8ad90afe)) (q (w 0x150c468897912ee 0x2064771405f85fe 0x17c443834f02b2 0x103402988651db6) (w 0x260448889290cfa 0x14e454893f07f2 0x25ec664868f0e7d 0x71c443857f0c8a)))))) (q (q (q (q (q (w 0x25d44b083f91302 0x24fc454805303aa 0x2fbc28285ba80a7 0xb7e33a8b1080bf) (w 0x16ec2de850708a5 0x113e144837a881b 0x2c72265c6870dbd 0x2192278c77f0ee2)) (q (w 0xbdc182839503f6 0x94c28f8dd88a0b 0xe4c566873f0cfb 0xfe44c083771e3a) (w 0x1f5c663467f80a6 0x5642a58f291b5e 0x36bc36d479d9252 0x106c05b8b008f53))) (q (q (w 0x193432885391c1e 0x25cc3d486d50cc6 0x19f437383990f3a 0x1cfc1a4897508e2) (w 0x14c33f888706ea 0x2902331c3f91302 0x198c3a2467f8cfa 0x1f5c3808b1c8cc7)) (q (w 0x198e33188a89033 0x29066428c4d12f9 0x221c0e1892902b2 0x3a84432830506ee) (w 0xfe44c083750e7e 0x24444bf80530cc6 0x14145204ae39152 0x7ec0e0891112fe)))) (q (q (q (w 0xe5c0fa888702b2 0x22a4331805315c6 0x29a44b946639252 0x1e764bc8c9b0f3a) (w 0xddc36c873f110e 0xfe44c0834906ea 0x14c4ba84710cc6 0x3b8c6a9897295c7)) (q (w 0x168c3eb8737137e 0x24444328edb17ae 0x19426a9c9750a86 0x25e431e8c9b1b9a) (w 0x354c6d7c3210e7e 0x24a42388ae30726 0x198c02983f91302 0x3ca571c8a912ea))) (q (q (w 0x70c3978b95190a 0x25dc4548cdd1db6 0xc1443285431222 0xdd439f8ea110ca) (w 0x25fc02989110692 0x25e451e83cb110e 0x24a42b48b5d12e6 0xfe44c08ae30afe)) (q (w 0x290445440f38cc6 0xe5c28281c103f6 0x15fc2b48b5d01e6 0x2444494866315c6) (w 0x25fc02983f91302 0x1ea436a8c5c81e7 0x1d144c083750e7e 0x3b8a282c3f900a6))))) (q (q (q (q (w 0x219476d83051e4e 0xddc39f88871d42 0x198e488834906ea 0xdd436c879d0e7d) (w 0x3c7444384710692 0x1d146d783928e8b 0x14c28284711aa6 0x25d449483f91302)) (q (w 0x198c1cb44719152 0x15fc2d688a916ba 0x3cc28284710b1e 0xfe44c0892912fe) (w 0xfe44c08c3b00a6 0x1364622405380a6 0x10fc36689d30cea 0x17e450486530c56))) (q (q (w 0x1b142538ba281e7 0x17e45048b9702ce 0xfe63568af112f2 0x19445618429076d) (w 0x14164e38aea88e3 0x1042331c1651e19 0x2d0c51344118222 0x16fc2be8b428e8b)) (q (w 0x14c47b479d8b7a 0x1ea60ea88a880a7 0x17b2294c5c70a51 0x1a842e3866f1b7e) (w 0x2b8e5be8b209483 0x85c104867b0cb9 0x3b41624aeb8fba 0x2d7634586de95e3)))) (q (q (q (w 0x3c1a5cac45d1545 0x2e8e35085c70d16 0x11c2642cedb1151 0x10443784471894a) (w 0x36be51e85ba9aa7 0x317e2a4816d18bd 0x290602982371481 0x8dc2e38f091551)) (q (w 0x29041558a0304b2 0xe2c3c189c70d4a 0x24a44ba835103aa 0x22a44bf8ef900a6) (w 0x822520c98111ee 0x3bec36687dd0c1a 0x1a043c084eb14de 0x7541c58ad719f6))) (q (q (w 0x25d41a8897d1152 0x39544a989771252 0x18364bf89811482 0x484340c5c71b11) (w 0x191411b8d4712f6 0xbdc02986a512c2 0x23dc4bf830f10ca 0x3ca44124a418c1a)) (q (w 0xd442a4816d15f6 0x32640294dbf83aa 0x189431587029c1f 0xffc6c4826b0b86) (w 0x25ec09082ab1a92 0x191411b8d471d26 0x36fc372897312c2 0xd444ba80531c1e))))))) (q (q (q (q (q (q (w 0x23dc4bf897d1252 0x21945208e551152 0x25fc30682f7061e 0x293462f460d9302) (w 0xc7439f470382da 0x293613086249483 0x1944329863f1869 0x317e22a8df4986b)) (q (w 0x28840794c35986a 0x25d43c0878714de 0xbdc1fc40f386a2 0x26041a880f30716) (w 0x3ce454860d1252 0xfe604582591551 0x3722306c081017d 0x8dc6a382ef1bee))) (q (q (w 0x1ea4079893e9b7f 0x1cfa079c975127e 0x171c5058dcf04a6 0xcda6e4cef900a6) (w 0xfe60b689ed07f2 0xc6c39f8dfb1cd1 0x19d43e486da9beb 0x1654328843f13a2)) (q (w 0x1b9c3178df517ae 0x25fc029897512f2 0x36fc6e48ef905ee 0x372602986a900a6) (w 0x8a46e5cdf71b95 0x2f7e6fb8bde9beb 0x37240794e558452 0x16942a18cd69b93)))) (q (q (q (w 0xd3c1c587871442 0x1af421f841f110e 0x19fc32686511936 0x14c49482f71482) (w 0x14c34f8dbe8cff 0x24fc4ba8dc90cfe 0x2c42079c8f701e6 0x94c604467f8a86)) (q (w 0x116c5904a418d52 0x2e8e31a8ba29813 0x1acc35b84970d09 0x17ec22d86529b93) (w 0x2f263548bc89e0f 0x24fc4ba87a901e5 0x24a41fc88a881e7 0x1dfc3b8872d00a6))) (q (q (w 0x3c362c78c9887f3 0xd441c582f71b7d 0xfe44b94f158d52 0x3cc78a80531e1a) (w 0x24fc494898106a2 0x94c32643f980a6 0xfe61fc88f69e1b 0xa7a78ac609076d)) (q (w 0x22c47b8f19846e 0x25cc029872d13da 0x36fc0294f1b9252 0x1dfc1c582f711ee) (w 0x163c454893f1e36 0x383e70786e501e6 0x221c2bf86fb0dc1 0x3cc49f8929069e))))) (q (q (q (q (w 0xfe6707834907f2 0x16ea37dc2290595 0x7e42064e0f9686 0xfe42a688a8881b) (w 0x5146df454d927e 0x2e6404188f70186 0x1b940e0805312f2 0x73443281c7110e)) (q (w 0x22a40e8883f08ba 0x51607983f9127e 0x15e42be8f07076d 0x11740a28f1b8b82) (w 0x71c0e88887107e 0x3cc4bc854d1152 0x3ce49f83f90382 0x221c0a2c1c71151))) (q (q (w 0x59e0b3864c87f3 0x15364d7864512dd 0x25b2790c3010715 0x21f2791c9ad0c8a) (w 0x29cc15d4f258602 0x26dc2a4898c94e7 0xe2c36486b49e4f 0x19144a44f299012)) (q (w 0x9746c14f2b927a 0x197e233865e9e5b 0x17c25c9c2671725 0x1b242d14f2f8772) (w 0x297652e8ee08d93 0x24006820b05e9 0x3cc63728831001e 0x1694270844912dd)))) (q (q (q (w 0x1c8c0b74f338b46 0x97401c416f8dde 0x3cd611b8d888e47 0x3cde1ce83a1097d) (w 0x89479cc29f0071 0x3545394f3b8116 0x322401c4207840e 0x3cf614c803894e7)) (q (w 0xbf479fc2a5071d 0x3d06150803885fb 0x3d0e08c8b6117c5 0x22127a2ce870071) (w 0x9945554f4786c6 0x9a41c0834484cb 0x3d2e21985a69e93 0x28227a6c22513c5))) (q (q (w 0x11145c84f4f8522 0x3bc27a8c3bb09be 0x3392778c7310ec6 0x13842d14f538116) (w 0x168c270884c9eab 0x38b46774f339e66 0x38ac6774f57912a 0x3ccc7ab855b136e)) (q (w 0x3d5e1f6804c9e67 0x2dc27acc4671561 0x18042f84b7182b6 0x6940d083429eb7) (w 0x152422489629ebb 0xa727afc5a30b4e 0x27414e4f6184ba 0x2bdc68b885a9ec7)))))) (q (q (q (q (q (w 0x2bdc599885e9a2f 0x3b6c087885295ef 0x19144364b338966 0x209a7b3c8631ecb) (w 0x3475948278dca 0x3da6372875c9d67 0x2dbe5d4854b16dd 0x3dae007800d0301)) (q (w 0x3cc27b6c62f135d 0x3cc637282f10636 0x33925b8c54b16e1 0x9c41a04f6f94ae) (w 0x3dc64d1862684e3 0x3dce7378eb30c45 0x2a8a45dc36f1175 0xdbc7334f75887e))) (q (q (w 0x3dde30486529ccf 0x237e039861d11bd 0x347bcc20b05dd 0x161c5294f7b8012) (w 0x21021d9c3b3076a 0x22e27bec84f0a92 0x1a40c04df99bf2 0x3acc7b583469eff)) (q (w 0x15642aa87969ed7 0x3e0e32289589f03 0x1ac27c2c2310595 0x244a2e8c5d10b9a) (w 0x1ee27c3c9730232 0x5d41814bf597ea 0x3e2604081ae8607 0x3e2e00280070301)))) (q (q (q (w 0x3bfa7b5c8311ed5 0x3c76f4f8d9816 0x1cb46724edf8012 0x283e3728a0e9f1f) (w 0x3e460028007030d 0x3e227c9c16d1211 0x3fc0d54f8986f2 0x160c320456f8ade)) (q (w 0x944165464186f2 0xb2e3728d0d14f2 0x343637288311ef5 0xbca107c20f1ef1) (w 0x1c6408d424f849e 0x1c6615f8f308237 0x3a5e37285c71d2d 0x1b94129824d0bd9))) (q (q (w 0x3c263728f089e63 0x3de60f081e91055 0x148a38ccb3f0e31 0x33ca59fc525168e) (w 0x18c46124b478dca 0xc0427086b699e7 0x129425681489ef7 0x3e5e1b68bfc9f2b)) (q (w 0x25ba792cf251129 0x1f527ccc90f0602 0x3e6e0068009001e 0x3e7615884670cc1) (w 0x3e7e32682911b05 0x3e864d885491311 0x3e8e1be828f0355 0x3e9631182891c91))))) (q (q (q (q (w 0x1b943368af10cdd 0x17162e28e9695e3 0x3a5e1a086670db9 0x53e18d824f029d) (w 0xc4a127c2910c45 0x8946c8476b8ed6 0x3e9e0e488809b23 0x19327d4c63b1179)) (q (w 0x1b945e64fab8522 0x3eb60e4887e979b 0x26ba7d7c3751cd1 0x376a7d8c9b11876) (w 0xdd47374fb38dae 0x152c5148d389f6b 0x7240e9882a9f6f 0x3eee1ba8e4e9f73))) (q (q (w 0x35027dec1f7072d 0x27b445c4fbf9062 0x20c475a4fc19272 0x3dac2c9873e9d6b) (w 0x3ad63728eb49f87 0xe62686c00f1a19 0x34fc4164fc583ee 0x7245d54d3f9f72)) (q (w 0x1dee3bd86509f73 0x3aca785c3691e15 0x38ee73784c91c76 0x2dba7e3c1c51115) (w 0x2a0c0c04b6f8392 0x73c42f41818686 0x79c4294a8383aa 0x39bc7df4fc983aa)))) (q (q (q (w 0x2446b4fbf801e 0x21427e5c00f001a 0x21d27e6c1cf0392 0x3f367e6885303b6) (w 0x3f3e43184ed12dd 0x3f464c6816d126d 0x20a27e5c9871f95 0x3f3c224884d09da)) (q (w 0x3b7a7e9c5a30b4a 0x37c0804edf908e 0x21cc27689b68203 0x3f5e75b89609fab) (w 0x165c5eb85931b39 0x218c6b18b749fb3 0x3f762ad88949fb7 0x3f7e442855b12e1))) (q (q (w 0x169c2d185491c55 0x3f4c2a48fd49fc3 0x3f767ee89b69fc7 0x36ca7f1cfe31fc1) (w 0x7944294fe583e2 0x73c4144fe783a6 0x189a7f3cfe7105a 0x20c454646279d6a)) (q (w 0x132c66b8fb5151b 0x18bc7244fe98d0e 0x33dc52b89be9c93 0x3fb6016858a9fd7) (w 0x3d7a7c2c6a91f09 0x3f8c7be898f1b3a 0x3f044c74d9d9fa6 0x24e40b6898e9ebf))))))))) (q (q (q (q (q (q (q (q (w 0x3f0621185849efb 0x212a7f1c1f118a9 0x39c27f7c96d0892 0x1e7a738c00d0012) (w 0xdd431b8b2506ea 0x8742fe8d828f3f 0x3fce0e98ede9fe3 0x21fc7fac15b1255)) (q (w 0x2eac4df88889fef 0x3e6e4478f9a9ff3 0x3fee715855b1c59 0xe5a6e3cdc712f5) (w 0xf9c0274fab9f56 0x2e72027c0b9017e 0xa4c72d4b9d887e 0x2d601380b49cb7))) (q (q (w 0x2cca73fc5931cfd 0x1a6c7004b3385b6 0x3ebe61d8fae9c03 0x3a32730c0e51cc1) (w 0x1a8c5b94e8d8d4e 0xf961d783e496e7 0x31ca64ac5cf1929 0x17645d14c738b9e)) (q (w 0x32ce0f58cb29747 0x381a165c31d0595 0x7241e74e078d4e 0x30d61108c34879f) (w 0x59a545c2211515 0x1a8433641679c82 0x1a940194ffd8b8e 0x282e3548a0a8067)))) (q (q (q (w 0x36fa1d7c3af1c09 0xf8c1f24dbf8d52 0xf963528e6487c7 0x2dc2238ce4108e1) (w 0x7845f24b718392 0x38160e48fb697cb 0x374a545c3791515 0xa347594dd3875a)) (q (w 0x3ede31e86509ccb 0x20a27ffc27d0665 0x15a4465500189ce 0x40160868baaa007) (w 0x145e2df8c390a2d 0x21fa803c7f51251 0x20aa804c92b0aa2 0x2ec4429500b8396))) (q (q (w 0x40361b38e4e9763 0x16fa807c1c31755 0x159c22990119732 0x402a809c40d0aca) (w 0x2fba805cbb10386 0x405e2dd90158a0e 0x362280ccf3712a5 0x24006800f0416)) (q (w 0x21b280ece6f2037 0xe5a80fc97b09ce 0x15a42de502186d6 0xed48018a52a047) (w 0x138449650038bb2 0x36fc01c49299252 0x409e5378d1ca04b 0x22b2814c29106fd))))) (q (q (q (q (w 0x3f1e69f88431f8e 0xe2815cc1b18b1 0x40b681583971bf6 0x40be4cd84e11301) (w 0x1cdc51081bd1c85 0x222a721c8151026 0x72c42650318386 0xcd46308d0aa067)) (q (w 0xe4a630c771145e 0xc546df503586e6 0x40e623e8538a06f 0xd6481dc1590669) (w 0x21bc0e18892a07b 0x39362a88e4ca07f 0x20b2820c3170731 0x402c5d8887503ae))) (q (q (w 0x393c2708ed083af 0x23437b4bb18e7e 0x3f6c453408d9f02 0x3f6e49489369f03) (w 0x402e76a8ebb1155 0x3aca15ec2bd1495 0x27425b4a4b84ba 0xa74145804e896f)) (q (w 0x2a0c7e488a2809f 0x248c0f3885c9507 0x411610883e4a087 0x1e4a823c54b0f69) (w 0x150429e84610a86 0x3ec0f581468f27 0x3e9e7d388a2a093 0x3c02825c0470019)))) (q (q (q (w 0x11dc3384f0184d6 0x413e0f581a8a09b 0x3e9c0f081d510e9 0x3e9e0ea87ba83c3) (w 0x414649e81d5114d 0x22527d3cfa71191 0xb0455b50538aea 0x75445b4ab78d4a)) (q (w 0x415e14e8038a0ab 0x39a2186c30d1e7d 0x2c1e7248b070512 0xa62724c30f1691) (w 0x1b643e44f3f8452 0x253c2ad88808f93 0x3a661ac8e98a0b3 0x416e07480eb0ce5))) (q (q (w 0x229a3d4c7a9127d 0x161282ec8b31bda 0x77c41c505f96ca 0x251a7bccf791102) (w 0x3b2a830c8b103aa 0x2b442b780bf0092 0x2b467b1807f013a 0x1c0e51a83510e05)) (q (w 0x1de41c589dd0669 0x7d45da49dd8f0e 0x418e0e688629d97 0x4132832c267068d) (w 0x1204339504d8d16 0x194a833c6a50582 0x2b3c58e50698baa 0x32165998c84959f)))))) (q (q (q (q (q (w 0x18a24ecc9d91d49 0x139c431407180e2 0x7640f1882aa0d7 0x41be33b8ad6a0db) (w 0x13f42dd507186c6 0x17e419486c4a0e7 0x1a84338507594ee 0x40e0818148a0ef)) (q (w 0x2b8283ccaf71215 0x1942570c3370ee2 0x254415507b9c5e 0x7440e3882aa0fb) (w 0x42060b68522a0ff 0x4202841c095109d 0x3f02842c9bf16f2 0x3b7445650879ba6))) (q (q (w 0x25927f3cfe710d2 0x7544a45051a0a2 0x7544a05089932a 0x4224459508b9156) (w 0x22ac0e38888a11b 0x217c0e188a2a11f 0x73442850919102 0x58c1ac8d00a127)) (q (w 0x425e04a89fca12b 0x26f284cc6a314f5 0x38e24decee70216 0x19144b14e398ba6) (w 0x1dec3e7509b9312 0x21041a884490b4a 0x1dee75b89831282 0x1c0c75bc7811949)))) (q (q (q (w 0x1efa84ec9651f32 0x265442487030e5e 0x41ea84fc16d0c8a 0x427c84e90a1846e) (w 0x1dec1328f2b171e 0x421c5db803916c6 0x426419886a30a86 0x108c25085848ef7)) (q (w 0x19d431586510ce2 0xcd436786d10556 0x1f1451787011036 0x150c844816d1bda) (w 0x314c61a8d829bdb 0x422c4c1509f8bf2 0x1c0c1808eb6a147 0x19144ca891b135e))) (q (q (w 0x9645704703a13a 0x36fc11b82f70532 0x5b41a880390e06 0x1c0c6f690508e07) (w 0x426c795835104ca 0x4264351877b213e 0x171c214905e8e07 0x372c01c477b8fd2)) (q (w 0x112451487be95c3 0x3ade211889a9bdb 0x4264351877b0e05 0x417e32290888e07) (w 0x3f065c78c531f81 0x42765af88111069 0x7b484390a11599 0x39bc62a90351fc6))))) (q (q (q (q (w 0x3adc7e0858516ca 0x1dec2c480391fe2 0x426419887030d46 0x25c432289b08e07) (w 0x4264351877b1f83 0x420455547038e06 0x429622c85bea13f 0x19b23bdd0990ef5)) (q (w 0x424a853c6bf0bba 0x26e42385093838e 0x13043518abb2153 0x1c0e38184c196c6) (w 0x7b462a8b091cdd 0x2f8622c8be09577 0x24f445381d11079 0x222c0e388aca157))) (q (q (w 0x2652856c1e11286 0x3c4a857c9650c8a 0x16942d180c70932 0x1bfc51081991ff2) (w 0xfcc19b87790e52 0x3b5484f85250c2e 0x1c0468f8ebc818f 0xd3c06387c50e6e)) (q (w 0x3b544b3888512d6 0x36fc48d40c78072 0x1dfc1c582f70602 0x3adc1db84ab18c2) (w 0x26bc424834f1e0e 0x31c3228ded1122 0x3cac1328039215e 0x12cc76a86570a86)))) (q (q (q (w 0x164438183b30d46 0x126652881b8818f 0x169438680a90135 0x1f34377838f13da) (w 0x28bc02887890e6e 0x120484088cf0f8a 0x44408a84d308c2 0xe411c8499020a)) (q (w 0x25443518f99121e 0x894453816d119a 0x17ec35185f1154e 0x164401c89650786) (w 0x150c4b4893d15b2 0x26e5b180c70e06 0x267c4248f0715b1 0x994322816d1bda))) (q (q (w 0x42bc04d80c70e06 0x26e2a18b630b22 0x1644063cf07176d 0x3ec08f81488ddf) (w 0x41843778ad88e1b 0x26c8568703215e 0x26e84d8b630b22 0x161a377c62f1935)) (q (w 0x1fa42e38429196a 0x2b62528c7030e53 0x16444c98a510b3e 0x318604d870316c6) (w 0x1bc2633c3ab18cd 0x165c5284cb58612 0x19bc128883094a3 0x18dc369875b1066))))))) (q (q (q (q (q (q (w 0x1a8c3f485c70786 0x160c71c8581076e 0x1c0c04d8c6114a2 0x19be04e8fa68137) (w 0x294635190a709a5 0x161a47cc6a311f1 0x23e404d4c619d6e 0x7f4852409b8e06)) (q (w 0x17742f48e3691f3 0x413416280e509a6 0x1a8c75b858716ca 0x347e19880390b22) (w 0x1c0c68f84a118c1 0x1c0c3948b630b22 0x35a268fcb630b22 0xe4c7208a8b0cfa))) (q (q (w 0x1c0c04d8d1f06ee 0x1b4c3384d1f8662 0x347e68f80389c6f 0x427e71c86ef15b1) (w 0x20c46ea8dcd20f5 0x413481b82371f6a 0x1a8c75b858716ca 0xe42c88c670766)) (q (w 0xcd281bc7030662 0x94457050a59daa 0x37347da851f062a 0x3adc3178651185e) (w 0x319c38183b3206e 0x347c5b1809b0b22 0x39045458d6895c3 0x427a7dac377163e)))) (q (q (q (w 0x3ed401c50378b06 0x2b8468f809b0e06 0x13e627c8a3c8137 0x1c0e4b48645133d) (w 0x21d204dc4c10135 0x4244849885303b2 0x1a8c53d858883b3 0x16267a389708983)) (q (w 0x2b8644281c310c5 0x229a68fc15b19b9 0x24ca7a3c8851562 0x20c27dac9270c8a) (w 0x3d741a2909184ba 0x6867da81a1034a 0x421c83486530bfa 0x39047f881a0834b))) (q (q (w 0x33f65c98cfc8343 0xe4260809b0341 0x41a60ea88a08343 0x2c12849c09b1f69) (w 0x2c164b78d9d1f9e 0x48c0a48027053d 0x5c40d188cf0472 0x42441a141a382ea)) (q (w 0xdb475c48cf868a 0x17f458281a3119e 0x3cec0de41a38bea 0x42c39b876705ca) (w 0x2c166ce88630fae 0x421c7cc81a30ca5 0x1a8c38184c114f6 0x6f41518d528347))))) (q (q (q (q (w 0x29bc69282fd071e 0x1f5c3e787890e6e 0x2546f685a502d6 0x212448d83010892) (w 0x3e0c46e899d135e 0x32b435b42fd8c8a 0x3f8421487d1138e 0x68c58284d90a02)) (q (w 0xbf44b78f99121e 0x3cac13290af0e06 0x421c0d090930a86 0x3a9a0d0c6a314f6) (w 0xf948228b4504ce 0xbd45918127024a 0x1a8c15f82371b4a 0x68c0d08fc08347))) (q (q (w 0x29ec8438b8f2126 0x8e469e41a18d46 0x5c41068c888347 0x120433842fd82ea) (w 0x32dc6fb833b041a 0x1f6a1f2c6a3045a 0x2c8e75c8b058c8a 0x33f41b685c907ca)) (q (w 0xdb43218a0905fa 0x6840d182fd19fa 0x3b420d0c4c12126 0x17241f28d6920c2) (w 0x33f41b686431412 0x6845db81a305fa 0x1a8c2608a7b2126 0x162a0d0c0392136)))) (q (q (q (w 0x83217ec23b0252 0x2794670806f02e2 0x3f8c0d28c5487cb 0x12946298ff11d6a) (w 0x16447208eb70b0a 0xe404d86a30dce 0x84204dc4c10342 0x8b47ad41a182e2)) (q (w 0xf1c11c85f2834b 0x5c410683408983 0x16165c98cfd13e6 0xbba0d0c1750341) (w 0x172615f8ea90462 0x26e04d86a30ef5 0x190e1c583491aed 0x1dee214841d150d))) (q (q (w 0x32b625084ab1d09 0x33f62558b6b1d59 0x424c6a9c7290135 0x424c04d90372132) (w 0x4441f98f129b3b 0x148c29285a50b46 0x1cb45178a210372 0x27ca1f9c77f0f0e)) (q (w 0x99c5d085fd1d1a 0xd2436e8d771cca 0x413416183f30716 0x3adc2c3848d0956) (w 0x3e64453815b11ea 0x258c49e888512d6 0x195c259896512ce 0x42b42a186a30e06)))))) (q (q (q (q (q (w 0xb0e84c8d9d0136 0x161c8268abd13e5 0x37b442481a31d6e 0x1914480889102b6) (w 0x1a8c2a18265215e 0x42646ce90ad0136 0x37dc4f942c38586 0x4142698039078e)) (q (w 0x6144fb82e3044a 0x263418086a30efe 0x17dc6e443f38556 0x27443e884eb138e) (w 0x201421f86850b4a 0x17f437c86530fce 0xd6c4068fcb047e 0xfcc1c5834906be))) (q (q (w 0x1284255904d094a 0xc0475b8587091a 0x22244c689411306 0x42b4161898511aa) (w 0x1b1c35186570a86 0x344c84c8d9d0136 0x26c64687288587 0x21d40ee882c86b7)) (q (w 0xb0e1ad82c286bf 0x24521add0551331 0x375474b43f39016 0x3a34301800904ba) (w 0x1a8c2c282390982 0xe4260c37114ea 0xb0c1b88a7515b2 0x3342161c09b1b3a)))) (q (q (q (w 0x19a42c2c36b11c6 0x2dc79c46038902 0x20c42fe824d0ca6 0x80475b8587209a) (w 0xe4c5668a750d46 0x16441b5839706d6 0x2d8c04d8d9d0586 0x376c6b986d68cd3)) (q (w 0xb0c1b586690072 0x2b62334c09b1b3a 0xdac53a86690982 0xe404d8d9d0586) (w 0x13062528cfc8587 0xe2334ce6f1519 0x3f0c5b584c7034a 0x12cc2608d5506de))) (q (q (w 0x16441d986870d46 0x131e1b78d728983 0x140c01c8b6b1ed6 0x2d8c2c883b30982) (w 0xb0c3438d9d0d46 0x4ac6ae43b38136 0x13062c88a3d1f16 0x12845288f8b0255)) (q (w 0x1e4469584c11aaa 0x1afc5b583251cca 0x29d421484f514f2 0x1a8c1d9836b1d7e) (w 0x26c16186871b3a 0x13d430286be8257 0x1a1c351837114ea 0xdc453a8ad90b06))))) (q (q (q (q (w 0x26c6ce82c30256 0x338403789e48257 0xb0e3a1812a80df 0x32b4161859118c1) (w 0xe21d9c12b2126 0xecc1b883e51b4a 0x4ac04d9093057e 0x13062c88d528767)) (q (w 0x162c38c822f065d 0x38e41f281290066 0xb0c260858306e2 0x4ac04d83b31b3a) (w 0x17a428c84d28067 0x49c8338c75062e 0x319c2c28603057a 0x32b415f86a31aaa))) (q (q (w 0x3d74810422f86d6 0xcc5b18591045e 0x4ac6ce82bf0136 0xdbc2e48e6e8067) (w 0x1a8c17e821100de 0x1a1c742848102be 0x26c09580331b3a 0x1be83f835e8067)) (q (w 0x26e0e085bf08ba 0x207a095cb2b12dd 0x12220afce4d15fa 0x2bea117cd271cd6) (w 0x2fda15ec33515fa 0x1692161c439085a 0x1cdc3e681bb0866 0xb0c29287c5145e)))) (q (q (q (w 0x3694093820c8587 0x2b9217ec6ab05ea 0x351c17a82f70556 0x18f4684435f846e) (w 0xece5048b970bf2 0x22d2240cd071685 0x22c82b4489a07e 0x3b6c642889e8983)) (q (w 0x14662a8909489a7 0x229a2c2ca57097d 0x17264b0890f1ada 0x30ba301c1f518a9) (w 0x35a2324c4510c92 0x119c7a343238646 0x1a164b0897112c6 0x1aae0dc89bf1dad))) (q (q (w 0xc8a36bc36b1981 0x9746ed836b14ea 0x2540de46d78dae 0x1c613480708e07) (w 0x367a117c56b045d 0x11447d447198d1a 0x1e464dd8ca48e53 0x98411147e793da)) (q (w 0x20160d182991b12 0x5646a889bb0375 0x207e23885be9017 0x238e22085470b49) (w 0x6ea47ac2930361 0x28842d3490182b2 0x14005812c94a3 0x124406b878c951b)))))))) (q (q (q (q (q (q (q (w 0x126c064878c957b 0x17f418d82568937 0x1a3462242578462 0x2b963198a088f1b) (w 0x41c09a80c90371 0x41e0ea88b48193 0xe6457ec3211ee1 0x724595c89318aa)) (q (w 0x41c4a581c1116a 0x5244dc80c2820f 0x21bc0e788b497ef 0x23e46934107820e) (w 0x11c42de4c618b76 0x265c4d18c6108ba 0x22d2238c1c1020e 0x21bc238884b0396))) (q (q (w 0x226c5cc44718912 0x268c2df85bd0913 0x11c408389970382 0x224c0e288b49137) (w 0x212c28385bb1a4e 0xebc44d845d15ce 0x41c4cb81c11346 0x74445a447188e2)) (q (w 0x141e42584711296 0x22d40e38cb31125 0x252c08389971346 0x3912083c50708e2) (w 0x73445a45078016 0x11c44a5810710de 0x7e45cc85c0820f 0xe2c1208c0a88e3)))) (q (q (q (w 0x14b4200489b871e 0x22ec543877b0fc6 0x1f8e31b8cb11b2a 0x3d82605ccf71281) (w 0x11847424c61813a 0x32160e5885e98eb 0x3a2433b8a5b1691 0x31d633a8c74995b)) (q (w 0x2d22658c2371b0d 0x5ec2ca4cd18cee 0x36a45c9807099fb 0x8ec60240718b1e) (w 0x16140df4c058dca 0xb9c6c884be9a13 0x354e372876314aa 0x3d0a6aac6e51e5d))) (q (q (w 0x12f26c3c2b102b2 0x1c6435f4d91903a 0x16bc24046bf8c0e 0x1b9435f85a90903) (w 0x1c6678a8cd28d7f 0x149a304c6091b3d 0x18241db4cd388ce 0x35626cac68b0c13)) (q (w 0x167445b4acf959e 0x36765bc85268b3b 0x37262fc869b1895 0x2faa20ec41d0801) (w 0x246a74beb8d3e 0x376e7118d4f801a 0x388e0ad8d9d1751 0x38e642f810f1215))))) (q (q (q (q (w 0x2db2722cd1720f1 0xac45874e6b8af6 0x15fc0f985ba961f 0x3a3650580389d0b) (w 0x2b9a6d7ca271b5d 0x2fb274bc8bd0bb2 0x3122753ca3d0b6a 0x18f46344c498d36)) (q (w 0x2a0c0e6894298d3 0x29dc66682229d5b 0x30d2666c6071536 0x3afe31e841f0d1a) (w 0x3b5e0b68d9d13d9 0x3a5e622878d1d2d 0x3ae476dc63d1411 0x21e44454ccd999a))) (q (q (w 0x24aa789c943125a 0x3732355cff90d56 0x106c6174f158c5e 0x7344de4f2f8c42) (w 0x3cee1348642937b 0x3d1e60983db0bd5 0xf6c1e4803113c5 0x3e6449e45e98bd2)) (q (w 0x139c08684ba9eb7 0x2c6c116800c9ebb 0x1324038806d1606 0x9a42c785c71a36) (w 0x2c0e1348a4280e3 0x243a7c1cf09053d 0x7345ba4f8b8562 0x1cdc1c589c51f53)))) (q (q (q (w 0x22124e2c1cd0f12 0xba43624fe1838e 0x3fe637285ff0eb6 0x1c0a127c261049d) (w 0xe2810c851021a 0x327c36250379a8e 0x36b41cc4c9f85e6 0xe26d6c2691aee)) (q (w 0xefc39f50459e76 0x9a414c8cb70bbe 0x27c02280c0877f 0x11c1299048a0ab) (w 0x35cc70b8a1b1d66 0x194c4bc8b931aee 0xfe40e090550606 0xc0e0e08397127e))) (q (q (w 0x1fda1fccb091cbd 0x30c14c842b04d2 0xdc439f804704a2 0xfe449f8145110e) (w 0x7044bc83030522 0x14a0a2c6530ca2 0xe5a181c0f32082 0x25d43d483f987f2)) (q (w 0x25e4181814508ba 0x73445441458382 0x363c1298db68607 0xd9c1b583990f53) (w 0xc0c49f83971cbe 0x51443281c112f2 0xe5c6fd902a828b 0x7040a280f300a6)))))) (q (q (q (q (q (w 0x3c7449f41458072 0x51441f88a903a2 0x221c0e288a88607 0xc0e0a2883f0606) (w 0xc0c43281cb1151 0x405a0a2c145107e 0x168a181c3af1a4e 0x270c0dd47f78a92)) (q (w 0x36de1b6873e9387 0x30a70bc5fd0ca5 0x6aa22ac08308aa 0xefc3114f1d81f6) (w 0xe44bd863304ba 0x313a833c9610c8a 0x1cfc54d8def09b2 0x35da627c1451cce))) (q (q (w 0xf226f7c25d06ce 0xd9c39f4e678062 0x41fe7a78d72a0f3 0xb940458225053d) (w 0x5143968185037a 0x42461488e56a10f 0x2f82076c0ed0591 0x103451e850d8a1a)) (q (w 0x29c40fb8c7e97c3 0x18d41fd8a86a127 0x28f42bb8ddc8c6b 0x32761248c9ca12b) (w 0xa7c2f783db1ccd 0x427e2fe822d1c2e 0x373c1348cb70e7d 0x3bf46c150a780a6)))) (q (q (q (w 0x429c77c4efd8c9a 0xc0e0f78302a14f 0x14c85383bf0445 0x429e0bc853e877f) (w 0x23da282c5050f05 0x27f445443bf877e 0x2f5c2d387d70e6e 0x22c432814512ea)) (q (w 0x367c2da8b5ca163 0xa7c329843f2162 0xc841cb8c3b12f2 0xdac1c9824d04a6) (w 0xefc488873f11ee 0x35cc47b50b180a6 0x42c4029836b2167 0x35dc1348ef8a163))) (q (q (w 0x2daa85bc053216b 0x9d46274df19be2 0x1afc6f882f712ea 0x1a6430386e70d82) (w 0x9d649f8979028a 0x6ec0de81151d01 0x25c20890868d7f 0x234c45489610d7e)) (q (w 0x15642aa84eb0f2e 0x23444bb85a50b4e 0x1afe396814512a6 0x25cc454815b0f7d) (w 0x11742c78961107e 0x385c21f86bf12ea 0x14c1b888871222 0x28843bf872d12fe))))) (q (q (q (q (w 0xd24532838b0f0e 0x3134858893f028a 0xd2402983bf04ea 0x14141c54275a162) (w 0x1b544bf8a650c9a 0x1cfc13a86750d0e 0xefc0a290b70692 0x9d647b90b1127e)) (q (w 0x14c13a836f2165 0x14c4075848484eb 0x1e643ac45058942 0x14c2fe90788a63) (w 0x1b4430785248d7f 0x171c12783808d83 0xe413a83bf1b6e 0x3bdc4bd86bf00a6))) (q (q (w 0x3bdc4bd82691a76 0xe235fc0530072 0x1afe35f8053216a 0x3d1a39fcf2d1df9) (w 0x194c39f86a10b8e 0xefc13a86bf11ee 0x2df4733405380a6 0x35a470a8a9f053e)) (q (w 0xefe1b68d6884eb 0x243c48d84671ca5 0x356235fc91d1226 0x4645608ea50d5e) (w 0x1fec52a87c50ece 0x16ea3acc4670f82 0x27a44a04799966e 0x136c26f879691ef)))) (q (q (q (w 0x27a64048b9e9223 0x2ba2532c62f1c3d 0x91c00a827f05b2 0x4dc1c780c9026a) (w 0x18bc543427f837a 0xa8c1528cb485b3 0x14ea543c38d0716 0x299a29cc5391bd6)) (q (w 0x71c43c4a678d52 0x2df66f78e3295d3 0x2f4a13fc27f0715 0xd446804b9f88ce) (w 0x313e847894097a7 0x32d64d885511121 0x340649b83011245 0x34ee45a8bc31239))) (q (q (w 0x23da6dbc15b1121 0x225247bc92b189e 0x33926f5c94d038e 0x37c648e88b5020e) (w 0x31ca70fcd190071 0x1a6c7874e33882a 0x29bc5c683329ccf 0x3bac68f4b8d946a)) (q (w 0x3a0651b903c9a3f 0x3bca020c2470081 0x3bae53e825d06ce 0x3a926c6c6a11b19) (w 0x43c40ec4bd103a 0x285277bc4e71de7 0x329250ad03d02b2 0x11ca524cea51492))))))) (q (q (q (q (q (q (w 0x123e25e84bf091e 0x399a77ec43b0979 0xc0443789b318da 0x3c3e4d182f705fe) (w 0x222796c119097d 0x1d3c12d406180c2 0x3dfe0748f7ea0f3 0x421e17f81cd1a05)) (q (w 0x51c0a583eb1679 0x2cf60368e3487d7 0x241a847c1710351 0x7dc06150b18f62) (w 0x4642c28ce4a167 0x19763fd865ca16b 0x2a0c4348ead1159 0x42e62718828a16f))) (q (q (w 0x383a85dc6f71221 0x383e6938c5b03e6 0x302e4a58c0b127d 0x264a6fccdf91159) (w 0x2e45db50bda0c2 0x3bac01c50bf8382 0x430e7208e5ea183 0xe4c19d80391e7e)) (q (w 0x39bc2ea85eca18b 0xba418a85ed9062 0xba686086e5218a 0x29f401c82291a19) (w 0x430617486e505de 0xba48608e9311fd 0x17545058e3e85d3 0x23fe17485d30442)))) (q (q (q (w 0xba447f8b7d0071 0x23fe6f28d0c85d3 0x305a5bec24b0065 0x31c447f82f70cea) (w 0x23fc18b8b7d17ae 0x1b743708543164a 0x372a47fca75163e 0x3b2218ac229062a)) (q (w 0x23fe47f831506ea 0x175c1ba83151ad1 0x175c58f8d689a1b 0x23fc77a88ff1a1a) (w 0x1654802905291ff 0x1f5c39b897f116e 0x70417489370b46 0x23fc2a18871147e))) (q (q (w 0x1b745928b7d17ae 0xc5c1ba8ef50dc2 0xc547dd4b259bca 0x343458f8e4e9a1b) (w 0x359247fc8ff164a 0x21c47ec900513aa 0x22dc0e4859312fe 0x7dc82049d5931a)) (q (w 0x7246f6884d13aa 0x25bc45b855b02b2 0x306c62a8e4e93ab 0x3f642248d2e963f) (w 0x7c40f6884d10e2 0x275444a8b1f0382 0x164c45b896f12fe 0x37b44b749d5931a))))) (q (q (q (q (w 0x7c442688b702da 0x27542a48b1f0382 0x23fc4db82e9126e 0x22dc161896e963f) (w 0x22540b189b70a92 0x22da592c2e9126e 0x2c7c44a8b250392 0xba449b89b713aa)) (q (w 0x70482049d591fe 0x31548154b1f9f9a 0x3b22592c1c1163e 0x19dc32f4c1b862a) (w 0x306e60d80388cbf 0x24cc686c2611485 0xe460d89270c8a 0x34345554d2f85d2))) (q (q (w 0x10fc77a86509c7f 0x27b439687cd0b4a 0x38fe78c808b1c7e 0x1f345cecb9d0b4d) (w 0x1cb417b8fd5138e 0x3d7c81a81ed0e62 0xba471f85491592 0x22c28d89d511fe)) (q (w 0x366c71f42e99e32 0x306c69782e918aa 0xe447f851b164a 0x70462a8b1e85d3) (w 0x271c61f86b6963f 0xc5c7ec85a30fa2 0x3bd411b8dcb05ee 0x100a592cb1f13aa)))) (q (q (q (w 0x38c34b853f0762 0x120c16082f520ee 0x1f4462844838dca 0x2a9c2fa86b7138e) (w 0x8dc6e582f70062 0x164c2418804954f 0x86c0508fe31b36 0x37dc77a8543154e)) (q (w 0xa7c14c82610dca 0xc5c7ec8b1f046e 0x23fc59282371b96 0x3052174c9d505d2) (w 0x22e2174c2e91bf6 0xc5e49c88971202 0xba61748d0d215d 0x188412c83ef0a31))) (q (q (w 0x13846b244838c46 0xba61748c1a8a33 0x1b9418a8db11ad1 0xba61748038862b) (w 0xca247fd025123d 0x1a246298b970a12 0x2e3a4eac21d186a 0x3aca553c2211e2e)) (q (w 0x357c14f4b1f849a 0xe62592c2371b12 0x2b9c28a4c1583fa 0x399c5c784a71586) (w 0x12cc253ce41172e 0xbdc47f82f70262 0x36aa28ac2ff061e 0x2a7c65b85ef0c36)))))) (q (q (q (q (q (w 0x23fe62e822d0bfa 0xa9e39c8753054d 0x1d4e271810f0979 0x1b1260dc7b1097d) (w 0x39546b44c359686 0x31467408baa987f 0x314e045843f1c09 0x1cba697c8850ca2)) (q (w 0xa343284daba04e 0x38166e280389bf7 0x229a71fc02f1fd9 0x39bc53f4e55a0c6) (w 0x1a945aa8289163e 0xbd4670824d057e 0x29fe15f86a505e2 0x26ba670c2390eb5))) (q (q (w 0x35cc01c4e8189c2 0x175e2eb8e649d27 0x6fa174c2e91931 0xe42732c7b90e6e) (w 0x71441c4f178642 0x3d7e03788811146 0x6927ddc5932071 0x4c475641a58d36)) (q (w 0x3f661318d6a9d5b 0x2db278bc1f71e2d 0x163c81145718ae2 0x400e2e990029fdb) (w 0x42a2802d0911cd9 0x29d46e650239c82 0x37b60e98dec9b9b 0xeca38cc21f0e31)))) (q (q (q (w 0x81460043b38d36 0x38762c88e1c9803 0x3272405c1c71015 0xc1477b4c9d8b9a) (w 0x2c963548b249def 0x13a55ec3a11579 0x7ac568404f843a 0x409e34d907495a3)) (q (w 0x327a44dc2031135 0x1a8c8264c9f8d3e 0x5de0bb8ad0a057 0x221afc6a906bd) (w 0x15c6724ad18642 0xee425f503982de 0x41362fc8166a083 0x28245c789d51b01))) (q (q (w 0x2cbc282907693ab 0x305a282c36b0686 0xdbc7374d8189c2 0x418e0be9064a0a7) (w 0x3d52589cb13113d 0x7d42dd50659446 0x42460b1888aa0eb 0x379a854cb250071)) (q (w 0x2fbc228849f164e 0x11467f6858f14a6 0x326401c85910629 0x3434850431585d2) (w 0x16cc01c83151dd6 0x2ff2174c2e91932 0xe5a18acedf012a 0x4b417a449f9636))))) (w 0x3c73880091062 0x1bcf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125355869667463),(6,125355869667467),(7,125355869667475),(8,657604719695413264),(20,900812295659192457),(25,133605495619799),(28,174),(31,693282995252667918627511648273),(32,9740205157030922625030),(39,52896887902249042893193350),(41,14362787926),(47,9187505493132355272864),(48,918828892453724301),(50,14564114486),(51,9187577560622870315190),(55,85771571175457),(56,73450914538247790918066351),(59,203543699298603833271004418297796624095009789440016390),(70,1115169304938632429110081844723050369817632774),(77,8302034751044299792417),(81,11678122127),(82,8929066404873044705419),(89,673463562802440916150167601159),(90,114910240563337),(99,123158792765473),(100,708186330525489717430808944659),(108,916177787583101432530488442964),(109,65289816507427531120648328),(118,133055068422323),(121,117660630597718),(122,10884029392041627942946),(128,116560246276245),(129,534854175943384603354314457224),(131,133055806062625),(141,118477903405421912725274630),(149,1135043461780512846),(162,14362001441),(167,74356907723991188050747542),(175,37783396492986988307562525),(179,9298280544712330248364),(183,1825580289944514897476308764278790),(187,68916852180154404463321227),(192,8043627195683594010770),(193,119859250954395),(194,3383607),(208,1022419930287661190),(209,11745239175),(210,136902486646953),(218,2515266406971510306941989988876316),(235,85772108693537),(236,105563586494497),(240,105563586043937),(259,282270278373146871828672757766),(260,23757406307),(261,91819019944070),(262,94018043199622),(263,9076626847211648532614),(264,124804368777350),(267,14905419600110310195234),(268,92918531571846),(269,95117554827398),(273,16242262243),(275,161630893957126),(277,96218610016391),(279,73148424815414653407125661),(286,9076816006644751515782),(293,16309248215),(295,1058470169931014317),(299,100616656593041),(301,1342130966025822218),(306,1990686),(310,130307900383444),(311,837765199746654346),(312,8633923006042299809964),(313,1053944578930204810),(314,74357350644032082984427692),(319,239478555724302879372056982676053456799775627191435274),(331,96218407854095),(339,30225506907821285801525282),(347,11289668611578937106450),(348,36272091640008663909163026),(349,11289920815357093109778),(350,309521584070553912365539541018),(353,29319845736435318991872026),(354,102266796662930),(355,133053390700723),(356,133053122240658),(357,76473745573595479300038825),(359,8670987639222433071242),(363,14020088496554242416693),(364,1139539911898521775),(366,129207784661197),(367,139103993299061),(372,12953510049),(381,123617129618052973334986786),(382,64986515114354248252702858),(385,1026944424998051993),(390,11806461178465904492561),(392,2028466290842674116885172300431366),(394,774711504548782095),(395,86447494099214436525146126),(396,6383294111765278867592),(401,9187505475537685831852),(429,1117015860943790113),(431,453138950417373309717425946650),(434,1000293334364073782189368819741),(451,9298276039463636975790),(452,11806479192865622130736),(461,1058449279075868826),(468,14794739153262386675778),(471,1013431975439237273),(473,136905439510701),(479,8412566580757211185309),(480,1468216364308684806),(482,16979959838),(487,2535548817783202240660741470543901),(492,13873572905823675023432),(494,609135416291474911569611686038),(497,9298280544713001541833),(498,8965964399369407144070),(500,133606435135689),(501,564567458592767445992035500180),(505,1008906376451637281),(508,8412584595155720601753),(510,1108013066112016550),(518,8412728729588269785233),(520,117570471175457090184601610),(521,309514329630138465305336471574),(526,121510666264714),(527,9335151509361906786461),(531,51989713904173907562283144),(551,864795044787609756),(552,9335065932174169153696),(553,1026944424327389329),(554,923325895078453384),(567,7505328435577908255056601729613842),(568,68917073743773313178738833),(569,12470512453668838203410),(576,76473745596118427722547417),(577,71335294344860006166781981),(579,599233709365916789913845137612),(580,8412728729038313095321),(583,846853145309220564801958363154),(588,16926990787607296603275286),(589,16617236399593237087901235419493253126),(591,869290946961080462),(595,136903560462488),(602,1139539913509388492),(603,129204361502859),(608,1392655),(610,133606435135701),(611,139100771705005),(612,1058470171877130378),(613,1139547611231649980),(614,1108019113089736755),(617,117659959230487),(622,12987070831176628568093),(632,11843327642267988451354),(633,1026944424864309408),(634,1121521666105204940),(636,9335079445721964552407),(639,136902150979737),(640,1026940026482163865),(642,76473561196225635710099634),(643,11745321099),(645,76473745596118427655340192),(646,1013431975439179921),(650,47833118351385),(651,614086269754220192650973413528),(652,106390084357094681826557981),(655,16980467944),(660,1139547611231772854),(663,129207784546474),(664,2908467),(668,67103500542408130997485714),(678,16644915320),(687,2028478672963555933725056765018140),(688,1794263),(695,66196547657538609962229900),(696,1139547061408719053),(706,1292580927314640918),(708,1134992873239355453),(709,1094477526070509718),(717,13652184952592550150194),(718,139099764621342),(719,133606435119305),(728,1026942225773822109),(731,127555094290574),(738,609139950242922818993151877273),(740,64684246315537051739750414),(744,206716307021912),(747,15906201768),(752,100067102228534),(756,71032767688054160729006255),(758,1107983926167928998),(763,197919140020264),(769,123708011552925),(772,1026944424327348393),(774,7674624745370176069774),(787,76171477247725520075161714),(790,1639370194860736556),(794,9335110967619747274927),(796,560806112327559904653583697038207839625245),(800,139101979648157),(801,96720965439677298989531168),(803,27112849486),(804,8671019177616581804241),(805,129757607493831),(814,1896079222515712050),(815,111830250545370408986271794),(817,117570471193471488694116358),(820,9335174031210213376168),(823,475421870977296535680889659425),(828,13872496542212319518776),(830,1139512972722692265),(831,139104597401693),(832,9076892588181529346182),(833,13724918087124272185396),(834,104581381537580950206963790),(839,16980467881),(840,138555110105330),(841,136355885498580),(842,138554908754131),(843,138555110105300),(846,16711925975),(853,86446239720617418101612566),(860,819708462119526417),(863,856727655831627946571497652250),(864,940939006552453628518105317402),(865,1135044011000397995),(868,106390084339080283384422432),(875,76473745659151227903459503),(884,14351864145614343323654),(885,13651153631026661179442),(886,14499438098204019736582),(887,16980467913),(888,14315123789751604543522),(889,2312442300355490579888528234397714),(890,14942159955973048975366),(891,15089733908562725388294),(892,15089887040847405711394),(893,74357866968202067710435497),(894,309521584070576447955929595929),(895,3514655),(896,3547451),(897,10551893412126692392977),(899,3285257),(901,3350797),(902,65289927079803932852248712),(903,3481873),(904,3547409),(907,3350805),(908,9335110970918752059561),(910,3449113),(911,3514649),(912,3547417),(913,12550774955),(915,3416349),(916,139104932864205),(917,3547421),(918,3383583),(922,9150593972441799458873),(923,3547423),(924,14499591230488700059682),(925,14647165183078376472610),(926,14499591248083033849922),(927,1135035764528603311),(928,26307543118),(929,16309272759),(930,75264044999740253321896096),(933,3350823),(936,3350827),(937,12618009843414642122777),(939,3186995),(940,859166961513258265664530341919),(941,135255098466470),(942,136905708314840),(943,36574286156372784414244886),(945,3449143),(947,3547447),(949,2434136759790973803798492227059736),(951,3350841),(952,3383611),(953,1103507267595632840),(957,1058467422225785007),(958,80273610948675),(964,3547457),(965,1108019114164297941),(966,139104932790485),(967,3187015),(968,10588994084000791724064),(969,4503237210804313755287719671758870),(970,14942313105852063088706),(971,15052993570294320398402),(972,68917073752786560553124000),(974,75264044999740253589995677),(975,9335169527061300125869),(976,262466865186225991416331452422),(977,3383631),(978,106115221397649),(979,3481935),(980,9298001287996503326889),(981,3187027),(984,3383639),(986,284755528881373903497283764246),(987,3514711),(989,80273610948638),(990,1843401),(991,10551893412126692425745),(993,3514715),(996,1139536064883155133),(997,1089951383434608754),(1001,1008912432088178718),(1002,702641815480746012),(1004,1116972981198831736),(1005,128654404550762),(1009,76473487373225491252502701),(1011,309512515282083774287235506190),(1012,1094504467595501786),(1013,1819514179955556396),(1015,26296350451642499535708185),(1016,3579064710499651502097),(1017,3579060201952221806617),(1018,9150422813659485626426),(1019,12987070831177367224352),(1020,3416435),(1021,3449203),(1022,11806461196059701379097),(1026,74357867094297908803322001),(1027,122408203798455938494070850),(1029,19647221500728248306376718),(1030,139104597016749),(1031,8043735295270199910538),(1032,106115489833105),(1035,30225064172449968842620944),(1036,13023919262985399754778),(1038,284752808613717738307371589654),(1039,1013431976781807776),(1043,1004403884255756423),(1048,125356339462312),(1049,133606435258566),(1067,94569275523096),(1068,9150404799260976144438),(1084,11806208973589243494429),(1085,66801121396443998319747208),(1101,1012731670813146649329471381536),(1117,1139539910891774106),(1118,16712040656),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,74357941011906633402073300),(1127,8412562077157583814810),(1129,14315123807345938333762),(1131,981864992377716826),(1133,1008886590141939808),(1135,15906463915),(1137,12986944727088460570656),(1139,27808651527870649867649038),(1141,138550009200764),(1143,15772115115),(1146,71636972226331059042861204),(1147,96722109214379864847237176),(1148,8302034751047320739985),(1149,15772287149),(1150,9298280542513038860504),(1151,13288988841),(1152,10551803340134145040398),(1154,12987070831177367224400),(1155,12618009843415447429145),(1160,123314123386405015691821122),(1172,8265105217604838694970),(1176,102266125484090),(1244,125359158403281),(1245,2629919),(1246,2398346975798534291481),(1247,10551947470165694996502),(1248,29319698112935438443741216),(1249,19647110820264355939172366),(1250,1072112597870639041122626953241),(1251,3449209),(1252,1697892797673570336),(1253,8296213655892576140887563882962958),(1254,26599578134303431016497166),(1255,3088737),(1256,36574286124865180886564896),(1257,12986944725439260139551),(1258,76171514208773710561067153),(1259,1589788262728384526),(1260,13909362977973501091862),(1261,136125575894832257351907518491613175422997),(1262,8681480432176133911903036615426074),(1263,8412728728488691105946),(1264,309521584070549424160954171448),(1265,1058448728514674830),(1266,1094478076094898346),(1267,86441553801713007995387935),(1268,15201053931985523187737),(1269,129204092354590),(1270,10551947470165694996494),(1271,86441775180659589822799886),(1272,123154966519841),(1273,1094477525801844870),(1274,282280554095039643588122443794),(1275,11437526296992653131814),(1276,129758144094347),(1277,129204361732235),(1278,10551974489564368805902),(1279,139104596893867),(1280,2629947),(1281,309514328670813196232205615135),(1282,8154325639884241059904),(1283,139103993397456),(1284,2040044),(1285,127558516924591),(1286,1121531562313572527),(1287,9335174031209878143154),(1288,37783396492986989851140125),(1289,19647258394216945615552526),(1290,37781108803954885181751310),(1291,3121505),(1292,1818839),(1293,963850593868234838),(1294,7969714099905478328377),(1295,851266649557827614),(1296,3514721),(1297,2892097),(1298,1445708812874547232),(1299,1013431976446206112),(1300,1292586425543950368),(1301,309517654212968340240143351840),(1302,707150362641645626),(1303,3383643),(1304,29319845736440270149648410),(1305,2842939),(1306,3416379),(1307,2580767),(1308,37783211917454912755327005),(1309,1134987379708313724),(1310,1139536065151606984),(1311,139101174341792),(1312,124257230577833),(1313,12282355882),(1314,29319845722916825407553568),(1315,74357867130350348141207753),(1316,309519768837001462063827255318),(1317,1026923531123122344),(1318,1062978718233125037),(1319,999917878961684615),(1320,1932097572362125344),(1321,16980418780),(1322,3449175),(1323,2810143),(1324,26599578080260235488083990),(1325,3088727),(1326,10588822942266880737311),(1327,1292563332980850710),(1328,10588949044705714552854),(1329,963870386218524806),(1330,76473229051237422410858652),(1331,100617260753046),(1332,1139536064883155144),(1333,9150593984536427307062),(1334,2892119),(1335,3416445),(1336,7121285487298574753916),(1337,11409776786),(1338,16980418748),(1339,136904366031017),(1340,1139547611231617208),(1341,16510623959),(1342,106115422945453),(1343,1094477526070411414),(1344,1139516821147631770),(1345,105563317608481),(1346,129205167055014),(1347,7870367244415686452791706793541649),(1348,2580791),(1349,16979959965),(1350,117657945956491),(1351,133606502391978),(1352,1139536065151606993),(1353,3416411),(1354,2842967),(1355,1108019114768220338),(1356,12765664863547799822362),(1357,1139547611231748312),(1358,2744607),(1359,135253219205289),(1360,123708011643033),(1361,16980467920),(1362,26599578080260235488075790),(1363,136905506955437),(1364,100617059385486),(1365,1916958),(1366,1134992872366907451),(1367,8929061886975671803965),(1368,12765709898993713274909),(1369,9298212941231439749181),(1370,19647110820264355939139598),(1371,1094498968963309715),(1372,14832328853),(1373,124807523049625),(1374,2028471242300489109506482273075206),(1375,100617059377294),(1376,12617969311018801094687),(1377,1777865),(1378,4464634531228745654297),(1379,193138594659002634868287946758),(1380,1135030266030686301),(1381,129206173802669),(1382,1116994424628682904),(1383,287236849089221411937397956634),(1384,8412584594056007590023),(1385,3383667),(1386,1116998273120780461),(1387,37783211921949166198521888),(1388,1139536064882999453),(1389,3039543),(1390,16576823382),(1391,37783396497499936804012088),(1392,702645109988270111),(1393,135255769555110),(1394,16712032429),(1395,125359426797777),(1396,11806208973589243486237),(1397,67133518578307852735235195221399896098),(1398,13872496542762679066649),(1399,1135043453391888414),(1400,9003105606939492958390),(1401,9150639008432972570679),(1402,4464580488031405129753),(1403,1116998270905163831),(1404,29319845686869884500394006),(1405,14020088512500852293692),(1406,8929093428119875035250),(1407,129207784136843),(1408,129757406134416),(1409,129205167120559),(1410,128654404550735),(1411,76473708765686172845818030),(1412,106114214789273),(1413,129205167054990),(1414,139102985822269),(1415,34758831188952601950732314),(1416,139104597401820),(1417,864791192133902366),(1418,13651108582383788974135),(1419,136355885498585),(1420,6490985149463174725240367836741664),(1421,103915594293390),(1422,11585073225236054728730),(1423,1026922431410167975),(1424,15839396041),(1425,15704883368),(1426,124259176734895),(1427,1139539913643598028),(1428,1693488162481840216),(1429,8929093414374704300060),(1430,1693481561116835896),(1431,1139544860908855483),(1432,1396207697464320022),(1433,83568722632727),(1434,1094495120404332698),(1435,1026944424931451080),(1436,7084252354570109820987),(1437,9076798001593969860743),(1438,119860794843279),(1439,57491443542417847953778846112267059206),(1440,1026944424662982860),(1441,1121521666642092236),(1442,1116998273120706712),(1443,1121518917258649753),(1444,13872496542762007986201),(1445,135805323829418),(1446,114362162716832),(1447,76171514222288910174322900),(1448,1013431976446238880),(1449,74961702850856956909060248),(1450,1094477526070542490),(1451,1013431976714641568),(1452,139104060407869),(1453,819708462119526429),(1454,1139544311153205436),(1455,7121294492848293650486),(1456,1292563883072307222),(1457,16309272791),(1458,1108019114164330709),(1459,74357904041855093361516698),(1460,1139544861244612796),(1461,1121531563521802409),(1462,1139547061408727245),(1463,29319808829440772280672285),(1464,3579078226246335963158),(1465,8966144560948835467414),(1466,10551929440923711389721),(1467,1094498968359362743),(1468,2842911),(1469,309504657042854804172140847118),(1470,16309264599),(1471,1292566082363932698),(1472,2040030),(1473,8634076146574324023500),(1474,16926990841650492131688462),(1475,11806479192865420607517),(1476,36574286084320138514333728),(1477,1013424827337719824),(1478,126035128903319903525101618),(1479,2040016),(1480,29319698144468883111936022),(1481,846779546028187787),(1482,139103993340049),(1483,16712106168),(1484,1026944424662892697),(1485,1704041),(1486,113652014096591921078534176),(1487,86744892187379471762055193),(1488,1026916933784887442),(1489,9335156016812308390054),(1490,1292586425275514912),(1491,29319698112917294823981070),(1492,86441553801710807428620317),(1493,10551803340134145040406),(1494,1108019114164265138),(1495,68916704768357243251392650),(1496,9150593984535756865625),(1497,68917073752787109503303833),(1498,139101174235293),(1499,123158188392481),(1500,16926990841650492131721238),(1501,114852565094406981989965883),(1502,11585343441213696917543),(1503,29319698112917294823981078),(1504,15839535249),(1505,26599578080272879938953242),(1506,8966176086144348250251),(1507,135255098253481),(1508,15168102569),(1509,12987052816778052313120),(1510,1004403333560213654),(1511,15839502541),(1512,1117015863091470423),(1513,309512818472836928721450778650),(1514,1139516820946133145),(1515,1117015867252736089),(1516,76171477315286115313942738),(1517,16712098014),(1518,1589839395724034140),(1519,1053944579131539622),(1520,9335079445722031136913),(1521,10551929453568162258970),(1522,4612122915974116999197),(1523,68916963058801972490772634),(1524,9076798002144061571207),(1525,1121530462130856089),(1526,139103993200841),(1527,8412728729588270268576),(1528,66497229585940075653529739),(1529,1704137),(1530,1544764912113598486),(1531,4624936607492623158634518515122312),(1532,1121520017039089872),(1533,15839338695),(1534,11544100894),(1535,2515308503280075497729613917339700),(1536,32040223802813787805122570),(1537,684613670324084766),(1538,1017936123614609543),(1539,8296213655892576140887563882840074),(1540,15839338641),(1541,846824134927031085112714854422),(1542,8043744298621432561863),(1543,68917073752784907527233681),(1544,1094503917638303944),(1545,1108013066850320584),(1546,123708011643025),(1547,36574286124867380446691360),(1548,37782916796570231252451357),(1549,1860034480363323414),(1550,1139547611231781084),(1551,12765561280205473407007),(1552,76171477328801312108347602),(1553,36574286156395326617550880),(1554,15839371409),(1555,74357866968201516813566098),(1556,11437373169657520209951),(1557,73752592536779443454320793),(1558,1139544312226996437),(1559,1062978719844090060),(1560,1139544312227045589),(1561,103366643630131),(1562,75264709114055404201541816),(1563,12952510521),(1564,1013431976244936864),(1565,16980582593),(1566,869297544366366874),(1567,8634103149477974368428),(1568,116560246309013),(1569,16510623963),(1570,16712106200),(1571,8117414157133615882380),(1572,136904366014664),(1573,1108013066850345174),(1574,1990878),(1575,981890282352754721),(1576,37781108803955435071840278),(1577,7711383090889727664157),(1578,106114483224733),(1579,1108013066850001065),(1580,1409192),(1581,1013431975707648145),(1582,1933481),(1583,125358554357905),(1584,842269349196734603),(1585,135255501094951),(1586,10551947485558790660121),(1587,1008927827197239452),(1588,139102986281117),(1589,10589367913558135283737),(1590,1121521666105114777),(1591,136905506955477),(1592,12953550881),(1593,32947139636544433371283490),(1594,1094477526070108243),(1595,2039889),(1596,1067481767030939817),(1597,309521584070549423607439925273),(1598,1292583676697788442),(1599,106115422855328),(1600,4990074469669792943508653083770934),(1601,9298280544713001599177),(1602,7084234306634415071249),(1603,1139544860908806301),(1604,96218677207186),(1605,819708462119526425),(1606,1843415),(1607,1139539913106604205),(1608,36573216146123571549315086),(1609,41875712504036033588691230291850854546),(1610,32947139672586426409041964),(1611,849303339624973870246088081440),(1612,1818807),(1613,1933513),(1614,3874140543242767532066),(1615,75264192524140601371189414),(1616,7626953570371634206016490371997718),(1617,9335119983616638746824),(1618,11806479192865622130720),(1619,3039579),(1620,11806479192865622065184),(1621,9076798001593969664135),(1622,309521584070549423609117614102),(1623,133606502392010),(1624,124258102993071),(1625,8412728729584041926801),(1626,9298212941231439978587),(1627,11745444009),(1628,9335169527061367455956),(1629,846853145309220565352855535686),(1630,1013430877135978650),(1631,129758144512218),(1632,1089974476467519658),(1633,12986944727638820380743),(1634,3579060207452397232153),(1635,1585396817716805664),(1636,1139539913106366621),(1637,1933393),(1638,139104932790350),(1639,139103993200745),(1640,113643639274792352479641625),(1641,12765664862997775466522),(1642,75260244393928839265738784),(1643,139104597278893),(1644,135255098466502),(1645,15168364745),(1646,10551785325185745502233),(1647,1067475172176052429),(1648,1108009766637396103),(1649,93696068076206599713513494),(1650,10551929453568162258958),(1651,282280554205729115229634494482),(1652,8966117537701804040339),(1653,9187586567821520969938),(1654,9150634522432981614804),(1655,12987052816778589241376),(1656,34760233285634986286137366),(1657,15772262545),(1658,136903694557337),(1659,12618090910408166268950),(1660,12618090910408166268998),(1661,309521584070535900715876286496),(1662,8265145765399077544083),(1663,284753715345052483775252078606),(1664,9150449853946866901047),(1665,16926990841650492131713038),(1666,8560316192426536075464),(1667,9335174018565091754189),(1668,26297162157915291007500302),(1669,12765561280206010277917),(1670,129204898619565),(1671,116009685147786),(1672,819690869933482013),(1673,15704965174),(1674,7121294495598012334134),(1675,1116992773347090489),(1676,1058448728716075162),(1677,133606435012778),(1678,14020088505352482938909),(1679,37782289539703984942719001),(1680,123615100291544634567647238),(1681,11806479223652350337056),(1682,114859759342597481028821024),(1683,1026944424931295389),(1684,11806208973589042167833),(1685,103366643761299),(1686,13651153631026661310546),(1687,71332379385482197823242271),(1688,133606233653414),(1689,869296444452053046),(1690,128108004237482),(1691,819684821075894287),(1692,10551947455322220896270),(1693,599217989345170532085065318426),(1694,96218408689799),(1695,85771571437601),(1696,74357904041852894002430098),(1697,609134810942670958924904456214),(1698,1008921229120831632),(1699,101167352111254),(1700,98416425255046),(1701,74357904041848494076903570),(1702,1094498968963571890),(1703,1026916933852004494),(1704,11806208973588706598929),(1705,1042413825614738133139142885398),(1706,127558315458631),(1707,4503239691824098032424754027577386),(1708,111829918476942290041921591),(1709,11437499272096421175334),(1710,9076847545038497456278),(1711,135255097991303),(1712,136905708290214),(1713,102265051004955),(1714,12987070831177165439005),(1715,1121523865061089449),(1716,125356071026856),(1717,129207784284330),(1718,26296202859679909463449614),(1719,102265051635847),(1720,963853889651286094),(1721,103366643802285),(1722,842269349062525062),(1723,103366643802282),(1724,1139547061408858300),(1725,105564660367424),(1726,9076622340865188372615),(1727,9298276041113441419442),(1728,36574286124867380379582496),(1729,138554170474668),(1730,102816283992218),(1731,284752505349182113926925770781),(1732,1108009767509737606),(1733,1108019114768122022),(1734,133606435258534),(1735,101716571013289),(1736,1400667868462891030),(1737,9335142475223409205418),(1738,76473598089721481858220201),(1739,1139539913509036205),(1740,842269349196808334),(1741,1135026963334570077),(1742,1292583126337929242),(1743,127558651486420),(1744,8264979100320718872634),(1745,68010268631032906560807060),(1746,968374537145409671),(1747,1139547611231781052),(1748,8670987648018593210506),(1749,10588994107642506338333),(1750,8670996641473952604320),(1751,9335079445722031653024),(1752,16510656726),(1753,136902151053472),(1754,15571099793),(1755,8633778846318163386395),(1756,9298203951079246626982),(1757,1013432525933666450),(1758,702630267856855070),(1759,12349530287),(1760,842269347384795166),(1761,788210208870621214),(1762,11745288327),(1763,8634085150470546735193),(1764,136904366039254),(1765,1004403884255731878),(1766,1139540462124204220),(1767,129207784300717),(1768,8670969634721742692491),(1769,123159598211216),(1770,130303873360038),(1771,8633913992245572608166),(1772,1053944579802652841),(1773,1058471268503060622),(1774,125359426797769),(1775,16980189357),(1776,128108339781802),(1777,1062978717360709805),(1778,139101174431917),(1779,74357350585468242915295384),(1780,36574286156395326550442016),(1781,9150449837458353037343),(1782,3579082724898160984081),(1783,106115422871725),(1784,86447125326476841899974670),(1785,8412728729588270301396),(1786,1004403884255731881),(1787,11745411211),(1788,1135030266030170142),(1789,13960061099),(1790,869298643206905886),(1791,74355800923855863065788562),(1792,1121529913650045097),(1793,626464157735231702525732356240),(1794,1237127),(1795,8412701704141543784598),(1796,1121502422503882782),(1797,8043744303020015943879),(1798,15771516958),(1799,75264044999740253053100177),(1800,1121529913046352050),(1801,138555177124009),(1802,124806315212967),(1803,1704105),(1804,1121502422637977753),(1805,8412728727934975844506),(1806,8412728725739174199456),(1807,129205167079578),(1808,106114214731921),(1809,225331384312115152915699851293),(1810,9298167905236373741599),(1811,37783211921949165929889821),(1812,9150454358654328348824),(1813,1134986279256858705),(1814,702640713217220636),(1815,1067481767030939814),(1816,130305752514731),(1817,32947139713105627036581922),(1818,119860794843274),(1819,76473634983214576811262130),(1820,7084369463005371957271),(1821,1058465770743595146),(1822,15772459226),(1823,1094477526070321287),(1824,229),(1825,113949523036384571416559630),(1826,1116998272919207993),(1827,12802603403636021887036),(1828,13872496542762008059929),(1829,7121271967153038532638),(1830,114852565094406981922807837),(1831,136350985945208),(1832,846824135148410040490903928854),(1833,12765628834200420999194),(1834,83568118734881),(1835,129205234262191),(1836,129204361732262),(1837,130302598029450),(1838,8117553797862142460051),(1839,8412584596256037658792),(1840,103366643605651),(1841,129208187379883),(1842,1544751716363321358),(1843,16711876792),(1844,1139547061408465069),(1845,1139547061408768205),(1846,1062978719843836079),(1847,15235121320),(1848,125355869667495),(1849,9150566931049000927325),(1850,8929206002164486258781),(1851,9150404784419448447030),(1852,103367400738063698075312153),(1853,9150548930945954291766),(1854,1099011914909573335),(1855,1094495120471548039),(1856,9150638961153368858711),(1857,12953518113),(1858,9335065933273478963345),(1859,986391134476779675),(1860,103367622207080622914215958),(1861,1139514622124294174),(1862,15571108023),(1863,1107986675684991111),(1864,1004371442621726749),(1865,12617998509),(1866,101167352135855),(1867,1139547610761928920),(1868,2535600816706162261670368614023197),(1869,16308322334),(1870,1135044011536949417),(1871,129205167055017),(1872,123708011520153),(1873,129757674741972),(1874,11437499272096421175318),(1875,9335110972568892055713),(1876,1121521114201645228),(1877,1094495120404078731),(1878,1008911871862104089),(1879,8228072111824878903446),(1880,846779546028318867),(1881,125355869692072),(1882,76171477315282266687373480),(1883,1810637),(1884,11544100942),(1885,981870484633411611),(1886,86446239585456102966550542),(1887,9335174007567022268561),(1888,11544100999),(1889,11544101011),(1890,11544101003),(1891,3039519),(1892,11745460392),(1893,139103321989277),(1894,963853886832238615),(1895,11744403495),(1896,123156846411872),(1897,544755279439118145865691332752),(1898,85768014356507),(1899,27506087995559712257204238),(1900,963872585039691799),(1901,16980582573),(1902,1008885483583037465),(1903,94569275457552),(1904,11437373169657520111647),(1905,10551803352778528759833),(1906,10588822941716789379103),(1907,11806208974138932191257),(1908,94911671576630870917136428),(1910,197919140159528),(1911,4021867631413578522634),(1912,1292624905967648790),(1913,284752808613717738307371589657),(1914,130304410247341),(1915,36574249186331140179812377),(1916,15705227350),(1917,122408351372412926619615298),(1918,12617969311018599497743),(1919,123315045737123898500644930),(1920,1058470171944280203),(1921,129207314784426),(1922,161630893957143),(1923,1646737),(1924,1017936125694886031),(1925,106115422724249),(1926,15839207593),(1927,8929142928675931889719),(1928,12765583798204147130397),(1929,792349332072929274772731658272),(1930,9335110972567818141884),(1931,869298093518168209),(1932,12282355854),(1933,68917073725758911716499601),(1934,66496823744058005826723980),(1935,11745411087),(1936,11806461178467179749408),(1937,16242262130),(1938,9150404801458388541468),(1939,9298276025712023183453),(1940,8357145076113027251948350610014240),(1941,15705047104),(1942,12617964804669589348383),(1943,1062978719844090065),(1944,124259780731049),(1945,871585959133831136440144814112),(1946,9076816015440911655046),(1947,188022327369750),(1948,1360014),(1949,96722736381154319414001696),(1950,1392806),(1951,100617059385513),(1952,11409866894),(1953,26296202859679909463449626),(1954,120409073991835),(1955,1108013066850320593),(1956,623992811276126011666770133146),(1957,12986944725439192760335),(1958,1058448728514478119),(1959,16711655597),(1960,3579060206902842753046),(1961,10552181672741024563231),(1962,12987052816778924843040),(1963,1049431081818857606),(1964,104576695600647841765384221),(1965,1116998272918601785),(1966,12618117929806504124441),(1967,105563586428961),(1968,102816082665614),(1969,96218677125259),(1970,128653061644312),(1971,15704719384),(1972,136904567415000),(1973,8412697185146203603100),(1974,1139547061072363626),(1975,12654858277971051143182),(1976,133052451061874),(1977,1062978719977930920),(1978,16980467793),(1979,13960290473),(1980,864776900026572833),(1981,113643491624268673533354039),(1982,9298140900131283918875),(1983,981883135527706767),(1984,86445058993886516537311264),(1985,1017936125694959782),(1986,1089973376754573481),(1987,8043744286519219970071),(1988,76472675437228434505547921),(1989,819718359335002163),(1990,20771215915288153484462613428554760226),(1991,15237402448290388369422),(1992,119859250946183),(1993,6863008500583537827867),(1994,8154420235271450837128),(1995,851283145185796126),(1996,1116992768381034553),(1997,94569275555868),(1998,111829881506892948957519927),(1999,138554170474685),(2000,9298212975316300472413),(2001,5111711971772919562675227693629588),(2002,8707921672960839467182),(2003,7084207325725359611937),(2004,10551929459065653248025),(2005,127556302250144),(2006,6862891410292029530143),(2007,139104462839981),(2008,1053948423999258730),(2009,1139516821147582617),(2010,15704997946),(2011,16980246701),(2012,10551974491763392094230),(2013,1094495670428688586),(2014,106115489800337),(2015,74357904050860093257121960),(2016,16913350780),(2017,68916999808158437012111446),(2018,106115221364881),(2019,123155772473377),(2020,83569393803297),(2021,119858311528538),(2022,85772108308513),(2023,1116976276981882958),(2024,9150566947541339070491),(2025,106394622395774242019573792),(2026,9298275989428407902297),(2027,122601586999374),(2028,129207784399021),(2029,9150593984536695742522),(2030,9298275991627162722397),(2031,1134992874514653262),(2032,702604427185627167),(2033,106114483200145),(2034,1121502421430018193),(2035,123155504037921),(2036,76473745663674071198998696),(2037,284753715345052498618726211606),(2039,1089950282312065105),(2040,16913350825),(2041,6346436645264831029279),(2042,8043618117555973234715),(2043,8043618171433854951451),(2044,75263971203753460492591283),(2045,9297861653862831333457),(2046,134156727967954),(2047,11585046203638290464813),(2048,5608458783280471924752),(2049,9335160520411398807766),(2050,1058470169796796589),(2051,9150548933144977547322),(2052,8043618171438351753274),(2053,119857236893723),(2054,9150454359204419666040),(2055,10551803339584254976022),(2056,68917073752780512433537177),(2057,68917073752786556794642577),(2058,68917073752787110375719065),(2059,8412728729588269842585),(2060,188030850195478),(2061,9076825029239316512936),(2062,1108010867021414568),(2063,8634040080387332194393),(2064,5801155429879026014521381324292113),(2065,1810649),(2066,1507511),(2067,9187496480983284629656),(2068,1135037410910355612),(2069,1139544310817661106),(2070,12953510048),(2071,9298167937122211668057),(2072,8264843959342521901081),(2073,9150233644879191466009),(2074,106115221528733),(2075,12349530262),(2076,26125345419253054536899987026500122338348511674374),(2077,11584825526706189361181),(2078,11585118260681968443421),(2079,8928926776787827171359),(2080,1540340479806816278),(2081,7084387477404552478753),(2082,11806974655895244832800),(2083,284755528844466903997535723542),(2084,55616380669045303061651592),(2085,8412490000869834711177),(2086,1135044011805311148),(2087,56825306493165181198278796),(2088,123158187851809),(2089,1139535512979595432),(2090,7674633752569162375303),(2091,1392782),(2092,9298023790046486437952),(2093,1108019114163789971),(2094,12766200791903456444442),(2095,8634085138371019284511),(2096,125906967076897),(2097,986391134678147211),(2098,11843354684208932642848),(2099,117660294946902),(2100,837722861367410721),(2101,684613669787197518),(2102,702640711069343769),(2103,309521584070553915114385768480),(2104,309521584070553915114117136413),(2105,8302034753247283249305),(2106,8302034753247350628509),(2107,134156727763122),(2108,1819512526527094794),(2109,1053956674497667238),(2110,5756032712776511356943),(2111,136901748449453),(2112,12765561280206010277919),(2113,9297807599670978142223),(2114,27808651527885493341773846),(2115,2398324455051618361358),(2116,8634085138372831223839),(2117,981890278393331745),(2118,1053965470992777249),(2119,56826413324833400558870668),(2120,8264843959346414444571),(2121,7121285487297299619964),(2122,139103523578077),(2123,86441775126610894857117713),(2124,16309297367),(2125,15705260122),(2126,7121262959953581621264),(2127,124259176669353),(2129,1008926176184057889),(2130,11585257889863274291250),(2131,8117553796212875288733),(2132,15168356535),(2133,105562780581921),(2134,123158188490785),(2135,15705309280),(2136,15237447501882203758617),(2137,7674714813513627435144),(2138,26297162157928485549760526),(2139,123158188458017),(2140,5608458770086332391440),(2141,16617317561422626556905373725637033990),(2142,125909115338785),(2143,8265006114225056186401),(2145,869298644482121896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452349 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38ee71d8e3d0019 0x22da174c2e92059 0x3fd232fc8ab0cbe 0x420c45c4e3d9d76) (w 0x14f4516887e9dd7 0x28b628d85430ab6 0x24b27f6cf4f2099 0x40c44344ff5a086)) (q (w 0xba444f502d9f9a 0xb0c3228db6a063 0x56c1614db7a136 0x373c5e38e3aa087) (w 0x1a8c826c5c7178f 0x428601c90838b26 0x27ec3288e350c49 0x22424fdc63304c2))) (q (q (w 0x70484481c918aa 0x24cc1b68d72a113 0x426c1618db702da 0x22426dbc0390c8a) (w 0x36dc7d0854b1516 0x42bc322909b2112 0x27cc81583b69b6f 0xf1c7178df70c76)) (q (w 0x8b43268ff10786 0x38be35185fd153e 0x1f6a815c54b2085 0x42844cf8db71c5e) (w 0x16442c986450072 0x38bc75c499f84ca 0x38be01c899f12d2 0x1b843288c531635)))) (q (q (q (w 0x314e545863d110a 0x22c21f8dfb0539 0x1cbc3e789ed0b4a 0xce426686caa087) (w 0x307c23086170c1e 0x28d45498a6f2102 0x13362a4816d2086 0xa741b682911a5d)) (q (w 0x2212307c25d1ae6 0x70482881c918aa 0x3f043078927099a 0x25ac01c8e2f18a6) (w 0x258c1328b7d0d46 0x16444cf89650b26 0x183e1298830899b 0x38ea4cfc22d053d))) (q (q (w 0x13325bec269196e 0x18c465f44cda106 0x1336266803898a7 0x32fe2648aff0689) (w 0x61c0c180630365 0x60e7d181ac80c7 0x34be42e830f126d 0xe2717c1ed18a9)) (q (w 0x5b44934fa39ec2 0x394a821c8a712c6 0x10843104e5382da 0x3fdc0dd50838856) (w 0x1a40c34ebd9d7a 0x1c00580a0a113 0xe40928eaea143 0x7040d790aca183))))) (q (q (q (q (w 0xd6e1ad894ca18b 0x2422863cb13116d 0x314c25a4d019a02 0x317c1ed845ea193) (w 0x432e32686530c76 0x3072866c1c118a9 0x329260ec4cb0522 0x42c20950cf8602)) (q (w 0x1c36280870c8827 0x3cfc6e5861b1e19 0x1dfc79d4dcb8452 0x3cfe2a489709e1b) (w 0x375e10e8e151bad 0x210a70ac08b13f9 0x24e276ecedd0e06 0x2ab6556887f06c6))) (q (q (w 0x258a031c0630359 0xd445154f3f9e7e 0xd9616983649457 0x175e31085d70c51) (w 0x170c33082ab14cd 0xd4415889b48c43 0x1932314c3370672 0x39d44da50d19c62)) (q (w 0x12e02580da9ceb 0x341625289b91a09 0x3ce07982e900a5 0x222c4a181dd1085) (w 0x29dc2eb41dd9ef2 0x2c245db4f798b8e 0x84433950d38382 0x134429d8d4901c6)))) (q (q (q (w 0x3eec23e8be907fe 0x9dc60050d5899a 0x435e19a833300ba 0x4366429830f116d) (w 0x436e43a834f2149 0x762869d0d31fcd 0x40286ec36b06e2 0x4060d68343095e)) (q (w 0x321c08081711b81 0xe5c85b81d90afe 0x1b82080c1c121ba 0x363c061833d1cb6) (w 0x5240a385a90b5e 0x11c0b880e301ba 0x395c55540dd8016 0xcec6c78146867b))) (q (q (w 0x2aaa0a3c0e501be 0xcf40a3833b9a32 0x22c45f08dc101ba 0xdc419e40dd808e) (w 0x70408080dd215a 0x37610e81011f66 0xe040a381710675 0x2c24023821d067a)) (q (w 0x37606e81c11b82 0x22b485b83691f99 0x30543d48bfc8203 0x27ac65b414786ce) (w 0x10542af433b8662 0x3e5c19d8aaa86e3 0x4374080814703b2 0x1e7422c8e0e8203)))))) (q (q (q (q (q (w 0x406080833c828f 0x2c241cb836717f9 0x2ff41488bc08677 0x704080833b215a) (w 0x374080433b867a 0xc6219dc33b01bb 0x1eec18cc09f008a 0x3e5c5c98bfd1d62)) (q (w 0x70408080dd0676 0x3a145ab877281bb 0x117470e433b8afe 0x15e4304445998b6) (w 0x11c22e845508e2 0x21d40ec8b868abf 0x359c5fe47739146 0x22c42fc8aa71a0a))) (q (q (w 0x17e468288fc8f3b 0x22c451e879d0f53 0x214c18787728f3b 0x49481b47739146) (w 0x82429882b693d7 0x148432d80d50c26 0x119c32f8a110a46 0x22a215bc8b71156)) (q (w 0xbdc18482b713d6 0x206c5698a2f05b6 0x228c1b188b715f6 0x36d403742b785d2) (w 0x1be359838b0bea 0x1e244e38773056e 0x2bbc57d88251042 0x21d417488a306c6)))) (q (q (q (w 0x22d215bc8b71172 0x1e7415b853184ca 0x22c459b8a3d1a4e 0xac40af42b78a86) (w 0x16d46d68aaa82bf 0x17d401c88b10ca6 0x2bbc03786b31146 0xadc44f815f1142)) (q (w 0x2cdc4558d2710ea 0x20844e388250f12 0x22dc2a188b515f6 0x28f445c82650f52) (w 0x2a84429406f9162 0x227c17b90c7060a 0x18ac56f4613916e 0x197e32986510bea))) (q (q (w 0x197a3b9c4671589 0xd8c45183970b6a 0x2bbc309806f0692 0x99445a87a9116e) (w 0x28f445c8543056e 0x1be4588d2710ea 0x28f215bcb7918c9 0x87c1908b990096)) (q (w 0x12e2bd85770afe 0x42522dac1fb147d 0x182309c58f130e 0x2f0406080c30c7a) (w 0x96471b86248cbf 0xcdc15583ef116a 0x1494230846720ba 0x342c0b1834f21b6))))) (q (q (q (q (w 0x150c43a88a11146 0x25b2312ca2f0ee2 0x149469c84670872 0x1cb40ad81c70a46) (w 0x1914448479d945e 0x2b7e2bf89eb910a 0x6025abcbed1555 0x15fc32f41819cc2)) (q (w 0x197e2d685ab0af6 0x30561a28f7f0681 0xd0a643cdb11479 0x2ae60a48c411572) (w 0x6041758e05025d 0x60606d8ab91cc2 0x604745824d1e71 0x3c450e418181b6))) (q (q (w 0x1dfc39281990716 0x22843128163069e 0x22a443a88a30302 0x150c2c785910dca) (w 0x184c2d485ad0aee 0x3c62bf865f1ebe 0x16a42d6857701b5 0x37ec73841818afe)) (q (w 0x16ac14f829d049a 0xe414e844f14ea 0x3ae20c0c1810afe 0x1cb456f8d39062a) (w 0xa7c1268b0b1ebe 0x36c01c829d04ba 0x15fc2bb85ad0b52 0x184c32f80f10302)))) (q (q (q (w 0xbae53a8b1e81e3 0xe2c6bd431581b6 0x3c43bf83150692 0xa7c14e824d04ba) (w 0x60406d82f70072 0x3d7c2d485ad0aee 0x2c8a06dc57f0cbe 0x310474a40f19c76)) (q (w 0xb409780a302a2 0x197c06d90a10206 0x15fc2bb85ad0b52 0xbb414c41818b22) (w 0x4bc050806b0302 0x28c8508103005a 0x15fc2c8865f01b6 0x1ae2d485ad0aee))) (q (q (w 0x36e0ad8ed510fd 0x1ac1f685ab0ca5 0x1ae2c886e5190e 0x6062c886e51b61) (w 0xf842f58b4d1cdd 0x1ac2d685ab0dca 0x2b44097810285db 0x21ec51f82e9001e)) (q (w 0x15fc2c882ed0207 0x1ac02585a90aee 0x40a176ca3d0b5a 0x15fc2c882ed07da) (w 0x1ac02585a90aee 0x3fda025ca3d0b5a 0x604025406b9d76 0xe5c36c86508097))))))) (q (q (q (q (q (q (w 0x302081c5ab0b5a 0x145443c406180c2 0x252c4378893126a 0x2a4c3bf852308ce) (w 0x36c355872f0e5a 0x7642a1859101e6 0x163c2bf804b0206 0xe43f18f228183)) (q (w 0x31f40dc40db9ee2 0x191445d889085db 0x54c0ad88851f36 0x36e06d846705da) (w 0x36c4bc90671f85 0x7642a185910182 0x3062bf804b0206 0x1cdc0dd808b1f45))) (q (q (w 0x4241e58b3f0f8a 0x25f44328a3d02b6 0x23444b080f31f86 0x16444bc888712ee) (w 0x12c08181d90a86 0x21b206dc0c10afe 0x218c51e864517da 0x30406d810d10d6)) (q (w 0x1ba025c04b0b56 0x12e2d5804b16ae 0x261c51e8bed2135 0x12e2c785ab0096) (w 0x28f43ad87190445 0x15dc3728039045a 0x12e025821f0af6 0x400c7df85ab1f6d)))) (q (q (q (w 0x163c2c8804b0dca 0x15ec2bb86088183 0x304372804b2006 0x1a1c5b5404b8b22) (w 0x209c062820e8183 0x9dc54682ab13ea 0x1fbc4ee838d214a 0x26944c68895069e)) (q (w 0x1bfc3728e451a5e 0x1cb43bf872f146a 0x76403580f316ea 0xc2c18382ff05ee) (w 0x26844fa40db861e 0x4b468780c5141e 0x2a34155882705de 0x27741c690a504ee))) (q (q (w 0x1bfc372834f0fde 0x1cb43bf872f146a 0x132a062c0f316ea 0x24d4081cc1d06f6) (w 0x40c44941098096 0x1ac0258109018a 0xc2c18382ff03b2 0xbdc2c8858f01b6)) (q (w 0x24742408a78818b 0x262a084c04b14a6 0x36c08480c50206 0x164402582f705fe) (w 0x2ba449b40c58b1e 0x132c33a8b49112a 0xe2c1a48aaf0dbe 0x1cc44e3804b018a))))) (q (q (q (q (w 0x3cc5ba872d0efe 0x7642c7806b0b22 0x10d4666896e818b 0x3a2429384bf09b2) (w 0x244a06dc46719ee 0xbdc17f80391b7e 0x43406280db11ee 0x1cc452a872f1526)) (q (w 0x3cc5ba872d0efe 0x7642c7806b0b22 0x2a4c08680da818b 0x2dd43988a550e5e) (w 0x4322081c59101e6 0x40c4a58f2b0b8e 0x163c03580c51282 0x27ec53240c583b2))) (q (q (w 0x191401c886d0213 0x163c02580c510c6 0x88c84f87da818b 0x1644096c6450c5e) (w 0x83e02586e10072 0x2b3c6ec8f85121d 0x258c4b68eb90c5e 0x1644079858f041e)) (q (w 0x1b8401c86df0cea 0xd3c49e420f8096 0x83c096821f910a 0xe42c7806b0b22) (w 0x24ca096c04b0dc2 0x4b449386450c5e 0x1b8431e804b0dc2 0x185c3d0412d8096)))) (q (q (q (w 0x102408b811300b2 0x1aac75e83370a4e 0x1cb43b88a2f0f3a 0x119c44281c7119a) (w 0x399a02cc96312da 0xe46df8f990a1e 0x1643bf8ae905ee 0x1ac2c880f3110a)) (q (w 0x27ec1bd40598b1e 0xac46a98774841f 0x3622177c119163a 0x246c11b835f0242) (w 0x119c44882ef038e 0x83c111909b1e46 0xe41a480f30dca 0x1ac2c880590c8a))) (q (q (w 0x4b41a480c50b1e 0xe4107893280b3 0x163c02c89270c8a 0x83c4784059825a) (w 0x163c09680591e56 0x316229847080b3 0x17f462b82750ca5 0x3652096c21d0072)) (q (w 0xdec37086df0c76 0x1640258a53043a 0x9d622e8470841f 0x294c372863d1f7d) (w 0x1642c785910096 0x30c4751420f841e 0x12c5298059041e 0x163c0848aaa80b3)))))) (q (q (q (q (q (w 0x27a2084c0590096 0x42444e420f89ce 0x317471d405980b2 0x9945558faf0c5e) (w 0xe2084c0590b1e 0x37641c943079bae 0x16d4714430b8072 0x2e8c185431585d2)) (q (w 0x3efc3708393049a 0x163c3728687062a 0x12c02c8a530b22 0xc2c36a8ea28617) (w 0xc2e0258a530d16 0xba457885c7060d 0x1b941858cd71f7e 0x16452985910b1e))) (q (q (w 0xc144b743078096 0x2b844318c3b1b0e 0x2214493896d121e 0x164174859101e6) (w 0x2c72185c3070212 0x1cbc51a8ea5186e 0x247a18ac7310ec6 0xba418a89131d12)) (q (w 0x318a1e5c73114aa 0x34ec77083b90bfa 0x24744d984e7060a 0x403c39887630796) (w 0x6fa1f0c2e90386 0x1d6477b8527086e 0x225443e84670796 0xba41f088891126)))) (q (q (q (w 0x21b45ca81d68797 0xc543ac8e530d56 0x216c438886f08ce 0x3cc37283cb10ce) (w 0x163c183810900d6 0xc2c2c882e909a6 0x75e02c8c3b1d42 0x33fc5e184371c45)) (q (w 0x1fd448484670386 0x2174495893510fe 0x16440798c3b03ae 0xc1c084806b05d2) (w 0x164750830b0b1e 0x1b942da901c83af 0x1642c8804b14a6 0x191418543cb83ae))) (q (q (w 0x354c39843e18796 0x262466e82b108ce 0xf8443689ad1122 0x3cc2c7810900d6) (w 0x164402c82e909a6 0xf8618382230796 0x244c43e82b70d7d 0x164407983e110b6)) (q (w 0x424035805905d2 0xade1e583070b1e 0x149c1f78c8f1c75 0x3194233872f1526) (w 0x216c48e891310fa 0x2c745868d5887c3 0x1b821f6c7f9146a 0xdd47b844098c5e))))) (q (q (q (q (w 0x102639783ed0812 0x1ac0df808b1e71 0x1b8431b8e3a886f 0x10244c58b1d0692) (w 0x3cc02582b707c2 0x28d40eb830700d6 0xba426984370e5e 0x16408483cb0b22)) (q (w 0x323c49942b78b1e 0x388c1f783f51262 0x21fc48481c308ce 0xadc42e892b126a) (w 0xc1c08480f30096 0x16417481d70b1e 0xade1e5830b0b22 0xfd44998c8f1ce1))) (q (q (w 0x70c2338e2307de 0x24ac49a887f1212 0x4240258a5310ba 0x75c07983070b1e) (w 0xc2c2c8805905d2 0xb9a185c2b70796 0xfd615883ed0ec2 0x12641828c3b1365)) (q (w 0x12c1fa886f207e 0xc1c2c7810900d6 0x16417484d301e6 0xadc11283cb0b22) (w 0x298480743f58616 0xfd444488671316 0x134c18381090b1e 0x164402c82e90796)))) (q (q (q (w 0xade18582b7044a 0xf848078b790d7d 0xc2c15b885b10fa 0xc1c0eb83cb09a6) (w 0x164174810900d6 0x1644079804b0b1e 0x3c8c06d909a80b3 0x2a4c2c880f30b1e)) (q (w 0x4263988a550e5e 0xe48648dcb1ee1 0x43246e58fca83af 0x75c06d82b78072) (w 0x2a4c2c880f30b1e 0x33243988a550e5e 0x24720ebc0590096 0x163c0eb891301b6))) (q (q (w 0x1cbc549859101e6 0x36e084873114aa 0x244c84d8cc9056d 0x16402580db02da) (w 0x3e247e540db8b1e 0x210404581f3157e 0x73438181bd0072 0x5b448982e91282)) (q (w 0x12c2c781532086 0xba42f0410980b2 0x332479541d79af6 0x2afc01c42b7947e) (w 0x75c5da808b1216 0x6e40df81c1056e 0x12c06d81091f52 0x36e02c859101e6)))))))) (q (q (q (q (q (q (q (w 0x215c7c48f91009d 0x22c4148039157e 0x26fc0df81c103a2 0xba442f886702da) (w 0x149c21a84be809f 0x1cbc3988a9314aa 0x21bc0b68467009e 0x36c431886710b6)) (q (w 0x3cc2c780590096 0x1884864404f8b22 0x1ffc322886d0072 0x10d467c40db90c6) (w 0x1ba43e38563092a 0x149c84083f107ee 0x119c06d87b70f86 0x2154430886f02da))) (q (q (w 0x434089886310ce 0x13c08284d3022e 0x1640c485970d8e 0x13e2c880f30b1e) (w 0x31a444e8dcb1c75 0x13c44f8aab2192 0x13e02c804b0b1e 0x36e2c886e50259)) (q (w 0x3efa084c04b14a6 0x13c084c10918d2 0x294c2c785910dca 0x422027c0590096) (w 0x12c529858f0dca 0x20e2084c59100b2 0x7340e58f2b172a 0x3a941f6876083af)))) (q (q (q (w 0xade433886f02da 0x5b421d8ef71319 0xc1e1588f431a06 0x5b43178b591379) (w 0xc1c4c5894b1e46 0x75e025858f03ae 0x410c4b681cd0205 0xadc0eb8963127a)) (q (w 0x2ccc0848af70096 0x163c027859101e6 0x2aac16f87728207 0x22ac42988b5116e) (w 0x13c025858f0206 0x3b2c084859101e6 0x186c784410380b2 0xe46ec8d8f053e))) (q (q (w 0x75e16d8329049a 0x40c3468a531945 0x312215bc04b0dc2 0x164415b82df8446) (w 0x30d2084c1030212 0x75c08483ab0bfe 0x12c52986e50dc2 0x164765804f0b22)) (q (w 0x2d0c74b41098206 0x294c08486d50e52 0x2e5a084c1030096 0x12c08486db03ae) (w 0x13c02c81031d96 0x2c9c74b404f8b22 0x191449987290c5e 0x13c493804b14a6))))) (q (q (q (q (w 0x24cc82680388207 0x249c2c786e50c8a 0x34bc64b8cf7126a 0x73408187f5126e) (w 0x2174079804b1246 0x3b642c7892b1142 0x1647658591009e 0x524023800e809f)) (q (w 0x2c0718293010e 0x3fc03181ad0366 0x21e3498b170762 0xa340d78c4714e5) (w 0x16402781ef0526 0xe2081c04b0dc2 0x42602586e118f2 0x1b942e385c51a95))) (q (q (w 0x3ec6dd85910212 0x16402781ef1c06 0x3efc02586df0d16 0x21c2c886e50206) (w 0x13c0f786e10dbe 0x163c0258a5300b2 0x6bc62390888213 0x314212842b0176)) (q (w 0x40c7df8109008e 0x1b8436f80870d16 0x12c529858f0dca 0x16402781ef0b22) (w 0x242c0e88834810f 0x25040e888408177 0x40e71d8b04818b 0x1644372812d01e1)))) (q (q (q (w 0x4260258a530b1e 0x21e02c808706f2 0x122a0ebc2530be1 0x3fc0a484b101ce) (w 0xa4e7c98912851b 0x143c2e08a5315cd 0x1a3402c804f03de 0xade043804b0dbe)) (q (w 0x24346804d0519 0x2d1c573845d08ae 0x1704529858f0b22 0x7bc02580870a1e) (w 0x16415b8379009e 0x2406086688013 0x21c28782b706f2 0x294c3728059009e))) (q (q (w 0x392443340098096 0x12e4b98941131a 0x2ea2026cdf50071 0x3a6c448891b038e) (w 0x34e4672887c809f 0xd043338cbe80b3 0x4242638008810f 0x139c42940098072)) (q (w 0x395449e4109916e 0xa3c14589e4851b 0x12f421789d2851f 0x1cb43e6873114aa) (w 0x19346f08622856f 0x33dc54a8d0a860f 0x195c641430b88ce 0x61467184ba8797)))))) (q (q (q (q (q (w 0x226c17243e18f62 0x28242128b8e87db 0x3043ae866887e3 0x11dc27b84d08183) (w 0x16045ae43f5899a 0x24547a188ac87ef 0x10ae2b88b268813 0x10de0458f4d1245)) (q (w 0x1d9c4fe89bf05ca 0x333c4a7444f8e6e 0x169c3fb86b7087e 0x13b422787d7102a) (w 0x165c7568e45129a 0x113e42f890b0216 0x3a9400f805702dd 0x27f40dc80c905ca))) (q (q (w 0x205439b87210ece 0x253c33b8d650d6a 0x24ec2d3843f140e 0x165c75684ed118e) (w 0x3a9421b44718216 0x1cdc3b389fd05ca 0x17d423844378216 0x10dc3eb88150d6e)) (q (w 0x242c4a684ed089e 0x126a21bc85f1c8a 0x10dc01c444f87a6 0x47c09188c8886f) (w 0x12063508d8a88e3 0x32aa263c4cd16c5 0x143e2c9847d0d46 0x2cda28acc071221)))) (q (q (q (w 0x307406045238a1a 0x95612a8f568183 0x321205dc0bb113d 0x158e4a388390606) (w 0x74441488470605 0x42022b1c563039a 0xeda2bbc4670eb2 0x149a1f4c4c507d2)) (q (w 0x15ee23384c582da 0x22aa2d4c4e10971 0x183c17a40c5818a 0x265a2d6c5d505e6) (w 0x16b22dac8b5177e 0xbce17482f3168a 0x26344388e79116d 0x22da2d6c97f1366))) (q (q (w 0x26fa2e2c871039a 0x2dd22eacca51376 0x17ae43988b91efa 0x9be1378dcb1ee5) (w 0x350407580e714fd 0x183e15f86a516ee 0x251c45881c7111d 0x163c28687988c27)) (q (w 0x185e0048be08a1b 0x3ca2312c6451109 0x18de3dc87b10f12 0x358232fc54f0f2d) (w 0x26fa333ce711cde 0xdcc00746698216 0x1a3662a89308d0f 0x305201dc03b0165))))) (q (q (q (q (w 0xa7483f8acd03da 0x97463f8a7d06ce 0xa72059c2e91b06 0x7b412e8367182a) (w 0x1afe28d8e4107f2 0x1b1c35f8ff11d91 0x94c174832d0d7f 0x146c05983690726)) (q (w 0x17e435f82010d8e 0x806363851b0166 0xe6463f82531ad1 0x94c76446bf9c82) (w 0x1b56363851b0166 0xba436a85f91599 0x2cc35f820103ee 0x397a059c6c70a36))) (q (q (w 0x1b1c05983931fe2 0x24433140b39c82 0x1162100c1bd0372 0xc145b0445983e6) (w 0x30f236ac10b19ba 0x2cdc80b46d982f2 0x2cda38cc58f075e 0x163c02f85670e8a)) (q (w 0x2b7427089b28acf 0x1ca640f85bc8e4b 0xb923a2c5e70dcd 0x1d146e7475d860a) (w 0x40f451b89008e8b 0x7e426e89968f33 0x25b421980951096 0x28844808ee310de)))) (q (q (q (w 0xcdc48e87790dfe 0xa7414f8259046e 0x5641ac81c11206 0x24d44da8893116a) (w 0x1e43088eee89bb 0x66c368827b00aa 0x1b9c2f38f0080f3 0x265c0fe858f0142)) (q (w 0x26d44818e750ab6 0x1fb2308c02f1126 0x106403d862d0e16 0x1b4403c827b00aa) (w 0x3c8c32286110336 0xa64537872712da 0x1cbc51a833704b2 0x24044da835902b2))) (q (q (w 0x224c45a81c10116 0x14405040559206 0x1914154825b014e 0x1d343aa827712da) (w 0x9dc16682450e76 0x1544a5838d0716 0xcdc12c8299005e 0x1cbc3968a350efe)) (q (w 0x137404589010f32 0x268447088b502b2 0x224c1ac81c11206 0x25b202ac9b5126a) (w 0x1b2203cc10b0e06 0x7d44cb8aed09da 0x2bf41cb89b310de 0xba41c9891d0646))))))) (q (q (q (q (q (q (w 0xd441ac894b1126 0x271c3e683370692 0x1cbc398872d146a 0x22d203dc9031346) (w 0x1ee045807b0376 0x2f8c4be8add14f5 0x1bfc174891d116a 0x152154c3370ef2)) (q (w 0xd241cb42cd83ea 0x1b1c19882cd0552 0xc041f889b28553 0xbdc6df891d1e1e) (w 0x1dc43bf82cd8716 0x252c26ec351066e 0x240a154c9030552 0x1efc42544dd89ba))) (q (q (w 0x1540f88611916a 0x1846308896c8d93 0x1a1c126807b053d 0xe641cb89a318aa) (w 0xa44663407b9206 0x1ec449837f0ab6 0x184425b81a30f96 0x1bfc51086c9072e)) (q (w 0x240c19b87791e46 0xaa44cb86c70662 0x1ee4b684dd1296 0x138c4c5856112f9) (w 0x22d443784130fe2 0x24744b6839703da 0x20447f7884b05d2 0x1ec1a483591126)))) (q (q (q (w 0xaa44cb84dd1296 0x104e5518f2280f7 0x3dc2166c2cd1205 0x3c8c3cf84dd8d1e) (w 0x1dfc166894b1876 0x1ec4da83370ee2 0x18463778f14859b 0xd244d184131e46)) (q (w 0x1ee03d89b5059a 0x326c166cdcd0ca1 0xc7c34f82f08827 0x21bc595894a85e3) (w 0x7040e781d50392 0x1b2618d8f708d3f 0x5b444983bf1269 0x1c2e48189a302b6))) (q (q (w 0x1cee1308633060d 0x1c2a3a6c9031e46 0x3c8c1cd8269196e 0x54c481816d126a) (w 0x240c65b8f708737 0x1d562fe8e628e17 0x1c2c7b8879da13e 0x3c8c3a689030e17)) (q (w 0xe6e1cd898b0b26 0x1d5684f8755196d 0x21bc48e86c91a8d 0x240c082810d0232) (w 0x1e862178bbe8d93 0x3c8c48184b30e15 0x1a3c7b9470b8e9a 0xb0c2a489b50c5e))))) (q (q (q (q (w 0x1c2c4be85931316 0x3c8c1cd89a30d3e 0x24d21cdc96d0e9a 0x240c12c82690552) (w 0x1a7e3aa80f08553 0x265c2c7870b8b22 0x240c791874d0736 0x24741308aa88737)) (q (w 0x2e9c08c86c90116 0x16d64cb89030b6a 0x1b265c785f91e8d 0x1b9c1cdc39b1169) (w 0x1f160458df08e9b 0x1b0a392c69b0e49 0x12bc47a46c38bf2 0x25f41cd8a188f8f))) (q (q (w 0x1f8e0f68b088f97 0xd24308c6111545 0x1d163a282988fdf 0x103c248873d0e81) (w 0x169c7aa83cd085e 0x29543e684bd0976 0x26844ad87310e5a 0x1d0656e839b020e)) (q (w 0x262c3c988df0c99 0x2c2c2f1893502da 0x6f4045829f053a 0x247408c874117c6) (w 0x1aa43928add1366 0xe6c08389030d36 0x1d34791860b116a 0x207e2178bc28e83)))) (q (q (q (w 0x1c9456e891d0b6a 0x165c1cd81070d52 0x25b43a08153116a 0x1f9a2dac74d1e46) (w 0x1d147b84725812a 0x240c1cd8269196e 0x89477088b48e83 0x1d343e282a08e9b)) (q (w 0x1dfc0c2872d0f96 0x2e044d983010716 0x252c1a48107123a 0x212a150c9030736) (w 0x224c04a8e1b03e6 0x5b40ac898b12da 0x1f2c4d188b51be2 0xc041c5877f0e5a))) (q (q (w 0x16d44cb8b811366 0x54c4a58349123a 0x41c150825900f6 0x32643a089350736) (w 0x1e746c7407b8736 0x180c0fa8f710732 0x16d44cb87cb0966 0xdfa03dc90300f6)) (q (w 0x1ee03d874109ba 0x1ec150c2610e89 0x188a03dc9030736 0x37c226ec64d0bbe) (w 0x3c3c1c5877f0e5a 0x22c48e84dd0c62 0x41c14c829d046e 0x26d41ac87cb0736)))))) (q (q (q (q (q (w 0xe5c4a58893126a 0x1d044d1861100aa 0x289a318c90300f6 0x262c4ef8b372046) (w 0x18c4154815302c6 0x268c30889b500aa 0x16d44cb839b020e 0x224c03d8741126a)) (q (w 0x408c5138d2680ab 0x117439d8ed28553 0x16f42dd83b10952 0xe6c4d182a917de) (w 0x1ec2da89971206 0x26ec03c42a980aa 0x3264187891d0716 0x26d41a88b811366))) (q (q (w 0x22d4425894b0c22 0x21bc15481f303ea 0x24d403d80550606 0xe6c08389a30e82) (w 0x1b2202ac5b5132e 0x15479140798d36 0x1ee3d7848e80ab 0x3992083c1fb2021)) (q (w 0xaa64a08c0b02da 0x250c85b89d71ea9 0x14fc2a085430b1e 0x3624754861f129a) (w 0x9840828e950d52 0x39c11b82fd127e 0x228c464811d01c6 0xba45338a4304d6)))) (q (q (q (w 0x2e047548f088737 0x24fc11b84e7129a 0x2a5c154448f85d2 0x248c354839b091e) (w 0x9840828e951606 0x228c073823705fa 0x9ac464811d10be 0x22c1748a671486)) (q (w 0x299c6e28237053e 0x186c1378c988553 0x37dc13088311482 0x2c0c1548dbf0532) (w 0xba44788237128e 0xaa61748f2b04df 0x9cc10d811d1689 0x58c440427385d2))) (q (q (w 0x123e81c81b88737 0x62e0c6818b15f5 0x360a0c6c1f510a1 0x12a61748f9f1c52) (w 0x1d9c3808bbd1ab5 0x2c9c7b345418562 0x16d64358b531b5e 0x2f4a240c48100a9)) (q (w 0x151c46946318a92 0x3f2443447418a8a 0x1d366a680548e8b 0x215a3cec3e921a9) (w 0x427a3e2cfe51fc6 0x88c1968f311432 0x367c86588fe8f97 0x1414345832d04a6))))) (q (q (q (q (w 0x37bc19182e9098e 0x35dc19f839314ea 0xc4698433f86d6 0x2a0446789f304a6) (w 0x35dc1338295067e 0xa561b5839314ea 0xa7a175c36b05d5 0x37bc6bb82eb052a)) (q (w 0x20d214ac36b0726 0x2544b742eb9a6e 0x29c414a433f909a 0xdac1c986c71bde) (w 0x1b1c53887ca852b 0xba436b8cc104d2 0x14161b582950726 0xa54282825d1b25))) (q (q (w 0x394214ac03905d2 0x2662282c869021e 0x1f342fa85a30d6e 0x1cb411285ef138e) (w 0x2f8c24c83b90e62 0x13ca24cd02d1786 0x13e60048daf09f2 0x15a400484511b5d)) (q (w 0x36bc51e901488a3 0x313402a4569875e 0x17662ec88308bdf 0x6e2339c67300a9) (w 0x384402a468b862a 0xd4c15783348daf 0x1f2e3f4805486a7 0x5b47ce8ec7037d)))) (q (q (q (w 0x297c67247e98232 0x21066468ecc904f 0x3e7a423c1591129 0x152425c3970d7e) (w 0x2f6c02a4855975a 0x38d42ef865490d7 0x153456589f91cda 0x21be1a282910532)) (q (w 0xe0416c8e351545 0x9a47438e5713f6 0x395c74f900c85b3 0x3b9467242d985b2) (w 0x22dc7038deb12fe 0x8dc6a4891f01da 0xa645478225005e 0xa441b6886f00da))) (q (q (w 0x269c727900d1596 0x9a41a382ab068a 0x9a465b8b0b0116 0x3b48508c8881db) (w 0x5c416c438184d2 0x1a41c0809f0fb2 0xe062a682d981da 0x13f428680330819)) (q (w 0x3d7c30981c10b22 0x404a286d0ad03b2 0x3d7c30981c10b1e 0x2d9413a47d983b2) (w 0x304c3288cf304da 0x3cac35085c71e0e 0x3d7c309850d08ba 0x2532286d0ad03b2))))))))) (q (q (q (q (q (q (q (q (w 0xaa45c7890b02be 0x250422e8617129e 0x3d7c30981c10e32 0x15444090ad03b2) (w 0x94c0a8450d8a1a 0x21ee7f0893c90df 0xebe1d7806f0819 0xeda449c5c718a5)) (q (w 0x171c449827516ca 0x21ec32288911e0e 0x99438c81c70dca 0x184c7af81d9215a) (w 0x122404d41c78382 0x76430981c7081a 0x26e7af90ad08ba 0x117420684890b7d))) (q (q (w 0x7647af86130382 0x1c447841c7a15a 0x248c0e381d99e56 0x184c856809b0a1a) (w 0x279c3158daa8137 0x9bc4918c2f1216 0x24fc4a381d90b8e 0x163c4a08551099a)) (q (w 0x228c7958009129e 0x33d46e78d7a838f 0x1384271894d10be 0x12262e384cd127e) (w 0x1cdc3d88efd19c9 0x16fe08c87d70f9a 0x168c2d38f7520b1 0x1222309c93d0b7e)))) (q (q (q (w 0x242c309803909b2 0x9bc2668943127e 0x26c0e384899e56 0x12220e3c8811146) (w 0x120a244c8a30136 0x248c2e38c1104da 0x25044a384cd03b2 0x3cac004894f0b1e)) (q (w 0x71c1d583b10912 0x22c78c41c79102 0x224469c804f03b3 0xa041228c72809f) (w 0x34943688b87071a 0x1c9c537877f0336 0x56c027872f0e5a 0x23744488ab3196a))) (q (q (w 0x29bc36042818c8a 0x4146a344839526 0x6e417b890f0913 0x1e043978b871752) (w 0x25ac2a8815b0906 0x3be41408589110a 0x10147e0909b0072 0x163c0e384cd0136)) (q (w 0x12247cc44058012 0x1cbc5c381b905ee 0x15440ad84830f02 0x3f042c4888512d6) (w 0x1cb431c44838072 0x2564448804f074a 0x1914140899d11ba 0xedc637854d0906))))) (q (q (q (q (w 0x426c77c80390f7a 0x26c2028db11f82 0x163c0e384cd0dca 0x4132027c2650012) (w 0x9962c780390dca 0x1b947ec85fd1f7d 0x13a140c5c7099a 0x3bc4672426584ca)) (q (w 0xe9608c808b1e12 0x101608787451c71 0x392a080c1011fcd 0x3f943e281cf1c12) (w 0x7047e68fe7219a 0x122654184838b2e 0x1224309c31f2049 0x43347f98bfc8c73))) (q (q (w 0x165c5db8d3f21a6 0x13fc31c89d48d83 0x12260e084890d82 0xa7458d828b0365) (w 0xb418f812e8517 0x428405a814902a2 0xe41458d68816b 0xb7a05ac0ff016a)) (q (w 0x13a097c3ad0b22 0x16ac2c8812f016a 0x13fc2d78b471ed2 0x27ec01c40b58b66) (w 0x163c05a8e3b025f 0x2b9a05ac5af168e 0x2d4145c5af1ed2 0xb7e2868922816b)))) (q (q (q (w 0x99205ac45d0169 0x21c286c36d06ce 0xa2a043c58f04c6 0x1b9480e426398de) (w 0x1644854428b8b22 0x1f162d78c448c73 0x1af47a3812f0445 0x98c2c786e50f8a)) (q (w 0x379c19442638b22 0xe23e2c5910dca 0x98c3e28e130eaa 0x2d42d78f690b22) (w 0x18cc11140b58012 0x3c23e2cc491412 0x163c05a8db304c6 0x163c08140b58b66))) (q (q (w 0x2d42d78e668207 0x20b40e68828816b 0x78c0e8885284c7 0x60457341e384c6) (w 0x224e21a8d0884c7 0xe43aa89fb17f9 0x226e2c8858f1556 0x88c48d835105dd)) (q (w 0x40c81a89fb1e56 0xe4322858f01b6 0x180c56a40db80aa 0x3c43aa8dd885df) (w 0x2d42c780db05de 0x226c0b68263076a 0x3cc02a84670072 0x224c66940db8b22)))))) (q (q (q (q (q (w 0x20ac3ac8119012a 0x119c0b68a1110fa 0x4641588a1485df 0xbbc48f8895067e) (w 0x3cc05a805501b6 0x350206dc89b0b22 0xa248508de1058a 0xe5c1bf8b1b1f56)) (q (w 0x242c786e504ca 0x1c92162c5b30b22 0x246c42481d10602 0x180c4fd8f2b0a9a) (w 0xbbe01c86450b1e 0x24372812d1d69 0x98c1da8591016a 0x171c3248c1086ff))) (q (q (w 0xb14177837e876b 0x226c05a803901b6 0x24f43c881b881b7 0xdfa177d0ab1eb6) (w 0xb1401c437f8c06 0x243c08c82ef06fe 0x5b406d859101e6 0x3b4a162c0b51136)) (q (w 0x218c1a4860301fe 0x28443b98acf110a 0xb1402a812b08ce 0x25bc487811905de) (w 0x16ac004816d01b6 0x164407980b50b66 0x36e44d82630762 0xb164fd87551f95)))) (q (q (q (w 0x36c84d82ef8072 0x354a06dc5910b1e 0x119c15887e90b86 0x2540df80550e62) (w 0x263c7be83b50232 0x24844b8884f1f82 0x3cc004858f01b6 0x226c13183ad0b22)) (q (w 0x27ec3aa893081b7 0x249c32280391266 0x1c2a1bfc58f0b22 0xe4301c58f13f6) (w 0x19241118b248c93 0xe41bf80db0b22 0x74417b87248e17 0xba44248f2b1b7e))) (q (q (w 0x163c38583b50c8a 0x226c13183ad0b22 0x98e01c837f01b6 0xe413182c52135) (w 0x1f9a131c58f0b22 0x8a414f82f70116 0x371413942299bea 0x36fc521835f04be)) (q (w 0x8a4078858f13f6 0x42ac49e83510072 0x163c13189632086 0x36c174889b016a) (w 0x27ec08140db86fe 0x3f0401c82298eaa 0x242c780db12e2 0xa417a40db8b22))))) (q (q (q (q (w 0xa6372814f0292 0x31fc6d686bf1b05 0x1d544fd8ede84bf 0x20f432280391092) (w 0x1a7a131c5910b1e 0xfb432f42c593f6 0x2a4c3b1877f0a42 0x1cc439684350776)) (q (w 0xc0467290b50e5e 0x464246894903a2 0x26744ac8ae704be 0x16cc3018fc11236) (w 0x98c04a805301b6 0x19142c886e51b62 0x1bca17ac0090072 0xa8c152877f1a46))) (q (q (w 0x339455a8d6d0e5a 0x4644a481d10602 0x246c46e899d04be 0x14c19880091f82) (w 0x1c42c886e51b62 0xbd4233846900aa 0x25402980db0b66 0x16443728db104c6)) (q (w 0x353a0e8c0390c8a 0xe044d7875513f6 0x36c4322803903a2 0x2d42c8858f0dca) (w 0x163c84d41d181b6 0x163c2c882ee84c7 0x226c0e8826305df 0x2439f803883a3)))) (q (q (q (w 0x292c14c426381b6 0x177c01c896901b6 0x98e0e882630bfa 0xbd675c850d1d25) (w 0x1d7c1128f830071 0x243c08c896f1eb6 0xdfe453859100a6 0xdfc63f8f0b1ed5)) (q (w 0x154095877310c6 0x3d1c2fa85fd05ea 0x16cc00486e504c6 0x25a42c8805301b6) (w 0x2d44b7858f12c6 0x3e3a131c1d1121e 0x190c585877f0116 0x97c8558f5b127a))) (q (q (w 0x2d42d9800904d2 0x229c2c8805301b6 0x98c0e88969121e 0xc6c02641d18072) (w 0x2d22026c1d11d72 0x1ee440a8f5d18ea 0x97e02a82bf138a 0x98e086830f195a)) (q (w 0x15409584671471 0x25c44538265110a 0x25842c789630012 0x324a17ac93d0b22) (w 0x6b40d98171051e 0xbd402680ff06da 0x24f4573826310c6 0x25c44b1896112de))))))) (q (q (q (q (q (q (w 0x242c78969114e 0x16cc2d785ab0b22 0x74417480db016a 0x6b4075848a809b) (w 0xdb457380ff1856 0x36c2d985af0b56 0x2d434885910b1e 0x4bc448428f8012)) (q (w 0x239a17ac58f1472 0xcfc44a8e7302b6 0x3d7c17a867706ff 0x163c0e882e9051e) (w 0x19142338181016a 0x2242147c04d00aa 0xdfc33b8a390c92 0x163c0e882e91ebe))) (q (q (w 0x1543228467016a 0x47424542f5809a 0x40c34884b1029e 0x242c786e501fe) (w 0x16cc2d785ab0b22 0x2b9c02681d1016a 0x53e147818105ea 0x53c32286491361)) (q (w 0x2d520a7c04d0012 0x47410881a117e2 0x2b9c07f80290242 0x16cc2d785ab08ae) (w 0x174c15f82e904ca 0x164406d858f0c1e 0xbbc84d402983a2 0xa6014858f029e)))) (q (q (q (w 0xa4322864912f5 0x7441548591009a 0x1914301886c8053 0x88a0a7c04d0052) (w 0xbcc50585f10bd2 0x2d42c886e50b16 0x6060e8823701b6 0x98c4d783811615)) (q (w 0xaa406d8645029e 0x53e02680b503a2 0x191402a80711361 0x26dc43984e719fe) (w 0x78c06d814f1356 0x2405a81d10552 0x1c602680950052 0x25ec0a7c72d1e19))) (q (q (w 0x60408286450e06 0x1c44bf8865061e 0xaa40f180db0072 0x164405a81d1009a) (w 0x98c414404d8052 0x2441f884d109e 0xaa406d804d0b22 0x13601480b503a2)) (q (w 0xa7c6e290a111ad 0xe411b81811bee 0x7442c78029009a 0x435a014c45d1136) (w 0x13612282b105f2 0x6f421d84331721 0x4342718071856e 0x11245148702816b))))) (q (q (q (q (w 0x606547805481b7 0x305a131ca890671 0x22da147c12b1fbe 0x11f402a42ef9806) (w 0xbd6352805485e7 0x1521bfc6a300a9 0x19b402a43b58d32 0xfb633880548777)) (q (w 0x1a4a234c5c700a9 0x27cc02a447d8cae 0x88e32b82228917 0x152258c66b00a9) (w 0x195c164450d8cca 0x11de23b80548593 0x15223cc47900a9 0xafc02a45ab8d42))) (q (q (w 0xb1e32b82c6857f 0x1522d7c68900a9 0x2cd402a42c18582 0x171e32b8b4e8b67) (w 0x1522e9cb7700a9 0x308402a45e996ce 0x197e3a180548c93 0x1522c5c58b00a9)) (q (w 0x2f6402a46659862 0x19b632b8cb88cd7 0x152338cc6f00a9 0x20cc02a459f8b3e) (w 0xe1e1c380548d13 0x152348cb6500a9 0x195c47e4693985a 0x1a7e65780548d33)))) (q (q (q (w 0xf8a243c657090d 0x195c52343e38cae 0x1a8e46580548d43 0x2db2352cce900a9) (w 0x1e2c02a46bf8cae 0x1c2e32b8c268de7 0x292033c06700a9 0x320402a40a58cae)) (q (w 0x1cfe6bf80548e4b 0x1523a1cc1100a9 0x39f402a478b9cfe 0x1fa632b8e688f23) (w 0x35e2419cda700a9 0x195c74e483f8cae 0x22766a580549137 0x15245aceab00a9))) (q (q (w 0x2dcc02a424b8496 0x132e26580549177 0x152294c52900a9 0x380402a48cb9a36) (w 0x235e32b8cc091a3 0x1e7a46fcaf100a9 0x3ff402a479f8cae 0x239e32b8fae91c3)) (q (w 0x1bea478cfe900a9 0x2adc02a46fb8cae 0x23f632b8b0691ef 0x1522b8c6570ae1) (w 0xcc02a4903a0b6 0x24767dd80548067 0x4aa1f2c3e500a9 0x195c1d9412b8cae)))))) (q (q (q (q (q (w 0x24d632b8e6a8767 0x15249fcb5500a9 0x41dc02a49479f7e 0x256e54d80549297) (w 0x1a52402c6571009 0x363402a46958cae 0x25b64ea805492d3 0x1524b9caa700a9)) (q (w 0x38fc02a497794fe 0x25f632b8d9292f3 0x1524c3cceb00a9 0x435402a498b983a) (w 0x26867bc8054932f 0x152314c6570c51 0x131c02a44cd899a 0xfde1fb8054898f))) (q (q (w 0x1523d4c6570f51 0x195c2d643e987d2 0x30606080548b5b 0x1524d1cbc500a9) (w 0x183c02a43f587ea 0x10ae32b842a8c1f 0x8ba287c50f00a9 0x1a0402a422f8cae)) (q (w 0x269e84c80548d03 0x14123cec79d00a9 0x26c02a45058cae 0x71e0e380548137) (w 0x152027c04f00a9 0x99402a42818502 0x1226244805484cb 0x1f1202ac08700a9)))) (q (q (q (w 0x195c14740878cae 0x1036291840c851f 0x7462dd81d10b81 0xe4a291c6e50bd9) (w 0x41c22f6cc3b1fda 0x61475246578602 0x26ae7da87c58efe 0x33e24d6c9c719a1)) (q (w 0x61c0d749b394da 0x7ec4204187988e 0x22440e488b2835f 0x27165cf8b74936b) (w 0x8ce1e382330be1 0x1b324e9c6171069 0xdc633b8afb06e2 0x106c5c18b27132d))) (q (q (w 0x265e1bf891d05e6 0x21f44eac3771021 0x7940ed890b106a 0x70c44f41db83ce) (w 0x24542bf81e590fa 0x24520edc85b03b6 0x24640e481c513a6 0x275e0ed89d3913e)) (q (w 0x15fc35cc6b91229 0x34ca4efc9d710fa 0xddc1ca89e59fc6 0x277c41a83f31216) (w 0x76c4eb887d0afe 0x275448541db8382 0x185e48c861707e6 0x185e30b89d310f9))))) (q (q (q (q (w 0x79630b81e510b5 0x316c1bb833b0dbd 0x73448a890b0012 0x216c0f2889f039e) (w 0x76c0e089190c2e 0x2e640a18da283cb 0x24540e883950012 0x72c0e9837710b6)) (q (w 0x70448c889f0176 0x76e0f2883503b6 0x76c43e81c5113d 0x3daa0edc1e5106a) (w 0x1942e041e598fe 0x21f45ad89148677 0x274e0e28b8a8c2f 0x35a20f2ce2103c9))) (q (q (w 0x191448d803911f6 0x24644e98e21121e 0x70c42d81c5106a 0x185e44f887d0c2e) (w 0x21f430b8d111215 0x23ee1f9890a8c2f 0x242c1c88e2116bd 0x70430b8cb307e6)) (q (w 0xb446049d39232 0x275e03480e313ab 0x277e4858cb307e5 0xc845af8bf70365) (w 0x4fc30b81c11232 0x114c061413f8286 0xec40e0891908a7 0xfca4f9c90b07e6)))) (q (q (q (w 0x24644f989f59732 0x20c4fa49f39216 0x185c48c890b13e6 0x34cc040813e93e7) (w 0x4fe4e9861713e6 0x24640408d3313bd 0x2e24efc9d30c2e 0x38c1be817513aa)) (q (w 0x15e456a81ab0366 0x76c0e08919028e 0x277c1c183f30c2e 0x6a20a3c9d30272) (w 0xc845af80b913ae 0x4e609c86170382 0x5d648c845307e5 0x4e448581470382))) (q (q (w 0x5d209cc9d313be 0x4e40a480ff13be 0x4e630b813f0382 0x242c1908b5f1f79) (w 0x4e630b89d30272 0x185a09fcb5f11f5 0x185a0a3c9191966 0x51c09c8047027e)) (q (w 0x242c09e8390827f 0x4fc0e0814707e6 0x27940a5413d8272 0x51c1f9890b00ca) (w 0x4f60e08617027a 0x4f40e081410721 0x51c09f83f31216 0x2c245af41398272)))))))) (q (q (q (q (q (q (w 0x185c0e0813d872a 0x74c5d98914827f 0xdcc0d98085113e 0x70448c813f1a66) (w 0x2ec09c88350c2e 0x4e405d40858272 0x5067178d32827f 0xc0c22f83e702a2)) (q (w 0x4fc09c86170382 0x21421189191372 0x1ae42be8106828f 0x2464042813f028e) (w 0x21609c88350c2e 0x7440d381410729 0x74c48a80bb0382 0x21409c8835113e))) (q (q (w 0x50c09e41078c2e 0x4e40e080bb020e 0x1782042c617010a 0x185c0e08c551612) (w 0x157c09cc8fb020f 0x4f648c81c10c2e 0x70409e8b090175 0x2ee08380ba827b)) (q (w 0x30c0248d270675 0x4f405d85e10102 0x246404281390052 0x4272042c6170382) (w 0x17042be85790c12 0x72c485883508ba 0x185c0e08919039a 0x19444f808510b6)))) (q (q (q (w 0x2ec64589148177 0x3c6a042c08510b6 0xa40f9891900ca 0x1940f98c0e8177) (w 0x2c6205dc9190176 0x2ec41a4139810a 0xbdc6528920827b 0x4fe0428e670f1a)) (q (w 0x4e41c587ef1241 0x21448c813f1c8a 0x2e04722413f9216 0x242c09f8909208a) (w 0x19404290751be6 0x246418186451236 0x244c73d8cfe8283 0x5042bf856b0d32))) (q (q (w 0x134c381872d0efe 0xc0c42d8a1900a6 0x20d403280851232 0x227c48780bb05d6) (w 0x50e4fd80f08283 0x246c47686030281 0x1b320a0c90f0c8a 0xca0a3c78114de)) (q (w 0x23442f041758ad6 0x191448d88ed12e6 0xbaa0d3c141121e 0x2144f681ab8176) (w 0x4f219dc909113e 0xbcc29d81530f7e 0x15ac44f808500a6 0x227a09ec1410b1e))))) (q (q (q (q (w 0xc0c26941ab8356 0x4f425981ab037a 0x246419d89130b1e 0x4f6487889f010a) (w 0x16ac0d5c469178d 0x246c47687190677 0x243c0a089190c8a 0x1cb43bf813903de)) (q (w 0x4e648481a7027a 0x16440ba806520e9 0x3a84078413d8282 0xc0c38c8029169a) (w 0x19ac48d417583ea 0x74432284610af2 0x5d442d80651922 0x20d4175813d00a6))) (q (q (w 0x1b1c09c81f50176 0x247c0a0889f1232 0x16ea09cc90f034e 0x24842bf800900ca) (w 0x4fc48d413d8272 0x1cb43bf86451be6 0x7bc03284d30e06 0x242404284b3027a)) (q (w 0x2ec41a8009121e 0x24842bf8ecb113e 0xe2a09ec9190272 0x1cb448d877f0fde) (w 0x265c48989ed0c8a 0x2140328e450b72 0xbac004890f1212 0x3b2c485889f0176)))) (q (q (q (w 0x4e449081410afe 0x4f40298919034e 0x4fc0f79072827f 0x242bf813d00a6) (w 0x377209cc1391242 0x74469385791232 0x4fe05d891900ca 0x1cb44768f0d1235)) (q (w 0x21426987030c8a 0x39144878c8d113e 0x242c05d88350272 0x2ee09f81ef03ea) (w 0x2ea09cc029171d 0x152c4f540bb834e 0x1f24419413fa136 0x18f411081759316))) (q (q (w 0x8846ef8a68834f 0x42bc6f4854c83a3 0x17d40ee891d00a6 0x10fc62f8ae71a8a) (w 0x60464d8fb70c9a 0x335c1ba82890cea 0xb6c0e886e118d2 0x5d431e86930442)) (q (w 0x19520bac63d0442 0x3d3c370439188b6 0x42b20e8c1d10c7a 0x14a1f3c1c108a2) (w 0x2e0c2c98b1b074a 0x19b425183e7078a 0x88416d8a6919ae 0x326c1bc857111ce)))))) (q (q (q (q (q (w 0x88c0e887e90c7a 0x3ed401c81750562 0x5d40e887e906de 0xe9431e8de2874b) (w 0x7460ba81d10fd2 0xe21d2c593099d 0x2b6c75241d183a2 0x41484d8fb51ab2)) (q (w 0xb6c19580530296 0x33dc025414b843a 0x1d940c287b71012 0x3fd45eb84051d4a) (w 0xb6c02981c10296 0x8846d78a3f03a2 0x30940ee404b8382 0x88423e83b7083e))) (q (q (w 0x52e0e08a3f0c7a 0x12bc0eec41f2159 0x18f40258ddf0296 0x7041108daf147e) (w 0x28fc31e81dc8097 0x19d40e082211b5e 0x1fa2025cddf0096 0x2b9c67641dd86f2)) (q (w 0x70451f90ac8657 0x3cac83685b487cf 0xec41f3845d1732 0x7743268fb70656) (w 0x28fc31e82210096 0xdbc41f404b8382 0x2cf42ef8f4083bb 0x2b2c7db851f0c46)))) (q (q (q (w 0x74402587e90512 0x42b2025c63d03ba 0x243f4832b86f2 0x12e0e08a3f0096) (w 0x70451f80090655 0xf9c31e841287cf 0x12e02585ef07cf 0x88427c83750655)) (q (w 0x88427c432b8382 0x18a1f9c04b0382 0x374c8568081188e 0x18e0e086e3095e) (w 0x52c03185812159 0x131c0ee8fb71936 0xcac1f98a3f0c7a 0x12e0e081d10096))) (q (q (w 0x431c0ea86111e55 0x28fc02587350442 0xf9c2b482db0382 0x7041108a3f15ee) (w 0x15a485640638096 0x2bdc1bc81c10442 0x12e031804b06ea 0xdd402580092159)) (q (w 0x142a025c06306f2 0x18e0e0805f1522 0x52e0258c3b2159 0x18f475f86050721) (w 0x12c61d814b176e 0x52c00480628297 0x3362031c2210096 0x319c166414b97f6))))) (w 0x1b846f2832d03f6 0x28fc61d863d043a 0x361c44a42cd86ea 0x195c8b7126e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,16980386015),(6,125355869667467),(7,125355869667475),(8,657604719695413264),(20,15101321425),(25,121510666362994),(28,174),(29,673463562802440916150704545799),(31,693282995252667918627511648273),(32,9740205157030922625030),(37,1139547056776863777),(38,52174531574135881825911143057186021425),(39,8634089659020661194866),(41,14362787926),(42,74055377434543204695646322),(44,708156714351824009264122552334),(47,9187505493132355272864),(48,515044717905919163514049634440),(49,139099831197729),(50,14564114486),(51,9187577556224219463794),(53,981886983817388059),(55,123709890822174),(56,240186967199484584104573526038),(59,203543699298603833271004418297796624095009789440016390),(60,16711958742),(61,1010262439420710375717817466898),(66,12214255649),(67,1121513968382615667),(70,1115169304938632429110081844723050369817632774),(77,105563586183201),(81,11678122127),(82,6899902034917157068915),(89,70730425458098372764213339),(90,29319661214943689786515481),(93,123707273224246),(96,9335174032858944307314),(98,981890281547448353),(99,123158792765473),(100,708186330525489717430808944659),(108,916177787583101432530488442964),(109,29319845682366284872990737),(110,842269347316768798),(118,9150643509288452178040),(120,14631141544),(121,14362820694),(122,10884029392041627942946),(128,8264983614369665654814),(129,1013432523248959567),(131,869294793908731937),(132,1116976276444995614),(141,118477903405421912725274630),(149,1135043453391888462),(150,135255232790697),(151,15772369069),(156,16711950559),(158,8301872602766084071478),(159,1053962170041901149),(160,1013409982253522998),(161,129207247429800),(162,14362001441),(163,1445724207648178236),(165,135255769759945),(167,86749098369333628722675744),(175,37783396492986988307603485),(179,9298280544712330248364),(183,1825580289944514897476308764278790),(186,1139531113858744375),(187,68916852180154404463321227),(192,129758144053362),(193,623988277804297944960393756820),(194,3383607),(195,544759510679549847462585925770),(197,114852565094406978030247963),(198,8301904116418267545624),(208,1022419930287661190),(209,11745239175),(210,136902486646953),(211,1139547609620652146),(213,1108014715580571762),(215,8301904116411758010391),(218,2515266406971510306941989988876316),(227,1004408280489803840),(232,139102919172151),(235,1107994372400816294),(236,12282355727),(237,139100435169313),(238,9335169523759543853171),(240,105563586043937),(241,83572547919905),(242,564566551492587876197627797649),(256,7890565457472423925014783756255249),(259,282270278373146871828672757766),(260,23757406307),(261,91819019944070),(262,94018043199622),(263,15201053931985456078873),(264,124804368777350),(267,14905419600110310195234),(268,92918531571846),(269,95117554827398),(271,864776895597092923),(273,15705333875),(275,161630893957126),(276,71032693941615211345993807),(277,96218610016391),(279,68917073752787659997290611),(281,1108013066111754375),(286,9076816006644751515782),(293,14698602610),(295,1058470169931014317),(298,128102769434758),(299,100616656593041),(301,1342130966025822218),(303,3793263718511453111298992850067481),(305,1400651923061030938),(306,1013432524591038578),(310,130307900383444),(311,15772082240),(312,8633923006042299809964),(313,5030616993865876554747850454548614),(314,8412728728487684415633),(319,239478555724302879372056982676053456799775627191435274),(320,71032989112041137883275378),(325,1026944425065283752),(326,105563317452833),(327,41875712291080422117005084119009787936),(329,8043618185727237677083),(330,16980123835),(331,96218407854095),(336,129207515865261),(339,30225506907821285801525282),(340,1499200),(347,710606902247952746125117874198),(348,36272091640008663909163026),(349,11289920815357093109778),(350,309521584070553912365539541018),(351,102816619585650),(352,100617327632498),(353,29319845736435318991872026),(354,129207247749295),(355,102266796662899),(356,100067571810419),(357,76473745573595479300038825),(358,9335034392130887196828),(359,8670987639222433071242),(363,14020088496554242416693),(364,9150643509288452087928),(366,129207784661197),(367,864793393506025505),(372,1581239),(373,819734300642762767),(374,27808651527870649867649046),(375,1116976276981882910),(376,1121496924475826326),(377,120410953375858),(378,16577388658),(381,123617129618052973334986786),(382,64986515114354248252702858),(385,1026944424998051993),(387,129758144094378),(389,284754017687192385712879280150),(390,11806461178465904492561),(392,2028466290842674116885172300431366),(394,86747548518508491603918870),(395,86447494099214436525146126),(396,52896887902251792209158279),(401,9187505475537685831852),(405,5030498142552763128111198561034272),(413,129207247429746),(414,103366643802142),(415,1116971880478400527),(425,11585073224685896048666),(429,1117015865776078881),(431,453138950417373309717425946650),(434,1000293334364073784938147889181),(440,4237311749011185027091816076414821594164592668),(447,16577650802),(448,1116995523670302840),(451,9298276035063912448114),(452,11806479192865622130736),(461,7084252335878412132379),(466,9076784491345179459782),(468,14794739153262386675778),(471,68917073752754120731795486),(473,136901547106419),(474,16712130674),(477,1108019663920054386),(479,8412566580757211185309),(480,1468216364308684806),(482,16979959838),(485,9298280544711256645747),(487,2535548817783202240660741470543901),(492,13873572905823675023432),(494,609135416291474911569611686038),(496,1022573837773095336522956595222),(497,9298280544710786883699),(498,6936818045460960821362),(500,1058471271321927794),(501,564567458592767445992035500180),(502,1108019662846050418),(504,2040013),(506,9076766475293241294962),(507,1139527816330846322),(508,8412584595155720601753),(510,1108013066112016550),(516,554652147266809534891753209882),(518,8412728729588202676369),(520,117570471175457090184601610),(521,16980476092),(526,121510666264714),(531,51989713904173907562283144),(533,76473708734157126694019187),(539,5030619471559233034823523358998559),(551,136128400686889749762659555718424179056646),(552,1139536065151590560),(554,923325895078453384),(556,8412728729587934273681),(564,15772442738),(567,7505328435577908255056601729613842),(568,7932964726946336424000),(569,12470512453668838203410),(571,118211795902578),(572,120410819158130),(574,136355885252723),(576,129205905178738),(577,1121502420288675873),(579,579423041886100378984556101747),(580,9298280538107340922913),(581,842271545871089778),(583,26125345419253054536899987026500122338348176130054),(588,22655795667755352982804844887832900199105637335062),(589,16617236399593237087901235419493253126),(591,869290946961080462),(595,136903560462488),(596,9298276034515633184920),(600,124808731189362),(602,1139539913509388492),(603,129204361502859),(608,1392655),(610,12765556771658043711519),(611,1761394),(612,1058470171877130378),(613,1139547609687883890),(614,14967038066),(617,117659959230487),(622,129758144053415),(632,11843327642267988451354),(633,1026944424864309408),(634,1121521666105204940),(639,136902150979737),(640,1026940026482163865),(642,56829040619362911808916063675453464631),(643,11745321099),(646,134705409843314),(647,986406525491798130),(650,3189142692455342283396361881810283811928391690),(651,614086269754220192650973413528),(652,106390084357094681826557981),(655,16980467944),(657,1004401134738407590),(660,1139547610694467698),(663,129207784546474),(664,933918),(668,67103500542408130997485714),(672,130872676851656352961331255),(678,16644915320),(688,1794263),(689,68010268572469067900002335),(691,1121521666642108576),(695,66196547657538609962229900),(696,1139547059865100403),(699,299616249518986732075724759071),(701,104576326557677776622018591),(706,1292580927314640918),(708,1134992873239355453),(709,842273746773524594),(717,13652184952592550150194),(718,139099764621342),(719,129207046316146),(724,12618117935304398225478),(725,2023538),(726,846825948315760485068392259672),(727,136905641074802),(728,1026942225773822109),(729,986406529451376754),(731,127555094290574),(735,106690950599804599530684447),(738,1116976278525190177),(739,76171514222283411542409331),(740,64684246315537051739750414),(744,206716307021912),(745,1017928977057505394),(746,309512515282083774287235506198),(747,129207784521896),(748,134702188298408),(752,100067102228534),(756,74357276834540539056701554),(757,708177872841491408119566884896),(758,136905708019896),(759,1818738),(763,197919140020264),(769,129207717585071),(774,7674624745370176069774),(775,8338910223695779127410),(776,139103993364668),(777,16711606425),(784,111834013960417611940257874),(786,10469859356),(787,76171477247725520075161714),(788,777502511240898437642916806682),(790,1639370194860736556),(792,309514329630111447007919161370),(794,9335110967619747274927),(795,849264650346164774728439889952),(796,124259915260087),(800,139101979648157),(801,96720965439677298989531168),(803,27112849486),(804,76171477328791965319970930),(805,129757607493831),(811,309521584070553915114050027549),(814,1896079222515712050),(815,14899667058),(817,117570471193471488694116358),(818,1139540463198052466),(819,1121531562447700136),(820,86441553675610017862246425),(821,76171477279253468930523250),(822,9335169523761758765171),(823,475421870977296535680889659425),(824,136904298897522),(825,1108009767241400434),(828,13872496542212319518776),(830,1139512972722692265),(831,139104597401693),(832,9076856547836416802930),(833,13724918087124272185396),(834,104581381537580950206963790),(835,8412584596254762442899),(836,129208187142258),(837,477879613958434222971333853206),(838,7121280974352293273658),(839,16980467881),(840,1108009767979884658),(841,1139540462795399282),(842,138554908500083),(843,138555110105300),(844,9298280534815987662963),(846,16711925975),(847,129758144315506),(848,74357129242571351579500659),(849,74357940935341041421811826),(850,8191327264456335057010),(853,86446239720617418101612566),(863,1139547059932209267),(864,9664471073),(865,138555177124011),(868,136905708290262),(874,36572035410387666330664985),(875,1121520566123511922),(876,986394433817034909),(884,14351864145614343323654),(885,13651153631026661179442),(886,14499438098204019736582),(887,16980467913),(888,14315123789751604543522),(889,1108009767711449202),(890,14942159955973048975366),(891,15089733908562725388294),(892,15089887040847405711394),(893,74355800923858062693179507),(894,309521584070576447955929595929),(895,3514655),(896,3547451),(897,10551893412126692392977),(899,3285257),(901,74355800919345115539062899),(902,564565645203929936007949082760),(903,3481873),(904,3547409),(907,3350805),(908,1026944424796749977),(910,3449113),(911,3514649),(912,3547417),(913,12550774955),(914,4990032377591656442090800385245238),(915,3416349),(916,123709957996704),(917,3547421),(918,3383583),(922,9150593972441799458873),(923,3547423),(924,14499591230488700059682),(925,15772016813),(926,14499591248083033849922),(927,9298276041112300175474),(928,117269494288334069109948482),(929,1058473470143823986),(930,1008889883777048600),(933,3350823),(934,1017933926738837618),(936,3350827),(937,12618009843414642122777),(938,129206978994345),(939,3186995),(940,859166961513258265664530341919),(941,135255098466470),(942,11437526291493953937430),(943,36574286156372784414244886),(945,3449143),(947,3547447),(949,2434136759790973803798492227059736),(951,3350841),(952,3383611),(953,36574286205931623916429337),(957,1058467422225785007),(958,80273610948675),(964,3547457),(965,986407080079450226),(967,3187015),(968,1099002568590942322),(969,4503237210804313755287719671758870),(970,14942313105852063088706),(971,15052993570294320398402),(972,37781108803955435071840270),(974,609137532133015664654913470578),(975,9335169523210190692467),(976,240186966904300631986192728086),(977,3383631),(978,106115221397649),(979,3481935),(980,9298280534815987531891),(981,3187027),(984,3383639),(986,284755528881373903497283764246),(987,3514711),(989,80273610948638),(990,1843401),(991,10551893412126692425745),(993,3514715),(994,11843327641718031310870),(995,606662256222175263997708968090),(997,1062978719508545650),(1001,1008912432088178718),(1002,702641815480746012),(1004,1013430325567782945),(1005,128654404550762),(1009,106114214764697),(1011,309512515282083774287235506190),(1012,1139547057784463475),(1013,1819514179955556396),(1016,3579064710499651502097),(1017,3579060201952221806617),(1018,9150422813659485626426),(1019,12987070831177367224352),(1020,3416435),(1021,3449203),(1022,11806461196059701379097),(1026,74356833900988295619420275),(1027,122408203798455938494070850),(1029,19647221500728248306376718),(1030,139104597016749),(1031,8043735295270199910538),(1032,106115489833105),(1035,30225064172449968842620944),(1036,13023919262985399754778),(1038,284752808613717738307371589654),(1039,217903744039531901117022855194),(1043,215418191410521430734661664782),(1048,125356339462312),(1056,1013393482733314071),(1059,9150287688076464742427),(1061,9298212961577841582240),(1066,1108009767442727026),(1067,94569275523096),(1068,9150404799260976144438),(1077,16711925874),(1079,70427898747188300177637512),(1084,11806208973589243494429),(1085,864776895596863519),(1097,215426352729881618392866275342),(1101,1135044008248418419),(1102,74357276780479199505956978),(1114,986406527370879090),(1117,8412701704137785655410),(1118,16712040656),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1125,129206173646962),(1127,8412562077157583814810),(1129,14315123807345938333762),(1131,846779546498056307),(1133,1008886590141939808),(1135,9003029044094077157490),(1136,134156190892146),(1137,12986944727088460570656),(1139,139101174341747),(1141,138550009200764),(1143,15772115115),(1144,76473745596115676929785970),(1146,71636972226331059042861204),(1147,1017933924591100018),(1148,8302034751047320739985),(1150,76473708734156024967446643),(1151,13288988841),(1152,10551803340134145040398),(1153,1108009763550158962),(1154,12987070831177367224400),(1155,12618009843415447429145),(1160,123314123386405015691821122),(1166,990912328974811250),(1172,8265105217604838694970),(1176,102266125484090),(1178,1139547060267753587),(1183,842273747041992818),(1187,74357350603499683855007858),(1189,134154512908402),(1197,1139547610493419634),(1204,129208186880114),(1206,76171514168218223499157618),(1209,136904298569842),(1211,842273745968218226),(1212,842273745229897842),(1214,9334894774494520754291),(1219,9187586558474799693938),(1221,1139547609687761010),(1231,11745435790),(1232,1121525514328686706),(1233,8670956105778502656114),(1235,15101255794),(1237,97024930938033243708383254),(1238,127244054745456930695086105),(1241,13023919280029776404550),(1242,1053928081825996833),(1245,2629919),(1246,2398346975798534291481),(1247,10551947470165694996502),(1248,29319698112935438443741216),(1249,19647110820264355939172366),(1250,299616249482075199291347124249),(1251,3449209),(1252,1697892797673570336),(1253,8296213655892576140887563882962958),(1254,26599578134303431016497166),(1255,3088737),(1256,36574286124865180886564896),(1260,13909362977973501091862),(1261,136125575894832257351907518491613175422997),(1262,8681480432176133911903036615426074),(1264,309521584070549424160954171448),(1265,1058448728514674830),(1267,86441553801713007995387935),(1268,15201053931985523187737),(1270,10551947470165694996494),(1271,86441775180659589822799886),(1272,123154966519841),(1275,11437526296992653131814),(1277,129207247429805),(1278,10551974489564368805902),(1279,139104596893867),(1280,2629947),(1281,309514328670813196232205615135),(1282,8154325639884241059904),(1284,2040044),(1286,1121531562313572527),(1288,37783396492986989851140125),(1289,19647258394216945615552526),(1291,3121505),(1292,1818839),(1293,963850593868234838),(1295,851266649557827614),(1296,3514721),(1297,2892097),(1298,1445708812874547232),(1299,1013431976446206112),(1301,37782916774043986778521632),(1302,4503237210805494513561964932472890),(1303,3383643),(1304,29319845736440270149648410),(1305,2842939),(1306,3416379),(1309,1134987379708313724),(1310,1139536065151606984),(1311,139101174341792),(1313,12282355882),(1314,29319845722916825407553568),(1316,309519768837001462063827255318),(1318,1062978718233125037),(1319,999917878961684615),(1320,1932097572362125344),(1322,3449175),(1323,2810143),(1324,26599578080260235488083990),(1325,3088727),(1326,10588822942266880737311),(1329,963870386218524806),(1331,100617260753046),(1332,1139536064883155144),(1333,9150593984536427307062),(1335,3416445),(1337,11409776786),(1338,16980418748),(1339,136904366031017),(1342,106115422945453),(1345,105563317608481),(1346,129205167055014),(1347,7870367244415686452791706793541649),(1349,16979959965),(1353,3416411),(1356,12765664863547799822362),(1358,2744607),(1359,135253219205289),(1360,123708011643033),(1361,16980467920),(1362,26599578080260235488075790),(1365,1916958),(1366,1135009371148263485),(1368,12765709898993713274909),(1369,9298212941231439749181),(1370,19647110820264355939139598),(1373,124807523049625),(1374,2028471242300489109506482273075206),(1376,12617969311018801094687),(1377,1777865),(1378,4464634531228745654297),(1379,193138594659002634868287946758),(1380,1135030266030686301),(1381,129206173802669),(1382,1116994424628682904),(1384,8412584594056007590023),(1385,3383667),(1386,1116998273120780461),(1387,37783211921949166198521888),(1388,1139536064882999453),(1389,3039543),(1393,135255769555110),(1394,16712032429),(1395,125359426797777),(1396,11806208973589243486237),(1397,67133518578307852735235195221399896098),(1398,13872496542762679066649),(1399,1135043453391888414),(1401,9150639008432972570679),(1402,4464580488031405129753),(1404,29319845686869884500394006),(1405,14020088512500852293692),(1407,129207784136843),(1408,129757406134416),(1409,129205167120559),(1412,106114214789273),(1413,129205167054990),(1415,34758831188952601950732314),(1416,139104597401820),(1417,864791192133902366),(1418,13651108582383788974135),(1422,11585073225236054728730),(1424,15839396041),(1426,124259176734895),(1427,1139539913643598028),(1428,1693488162481840216),(1430,1693481561116835896),(1431,1139544860908855483),(1432,1396207697464320022),(1435,1026944424931451080),(1436,7084252354570109820987),(1437,9076798001593969860743),(1440,1026944424662982860),(1442,1116998273120706712),(1443,1121518917258649753),(1444,13872496542762007986201),(1445,135805323829418),(1446,114362162716832),(1448,1013431976446238880),(1455,7121294492848293650486),(1460,1139544861244612796),(1463,29319808829440772280672285),(1464,3579078226246335963158),(1466,10551929440923711389721),(1469,309504657042854804172140847118),(1470,1058465771750285484),(1471,1292566082363932698),(1472,2040030),(1473,8634076146574324023500),(1474,16926990841650492131688462),(1476,36574286084320138514333728),(1478,126035128903319903525101618),(1479,2040016),(1481,846779546028187787),(1484,1026944424662892697),(1485,1704041),(1486,113652014096591921078534176),(1488,1026916933784887442),(1490,1292586425275514912),(1491,29319698112917294823981070),(1493,10551803340134145040406),(1495,68916704768357243251392650),(1496,9150593984535756865625),(1498,139101174235293),(1499,123158188392481),(1500,16926990841650492131721238),(1501,114852565094406981989965883),(1503,29319698112917294823981078),(1504,15839535249),(1505,26599578080272879938953242),(1508,15168102569),(1509,12987052816778052313120),(1510,1004403333560213654),(1511,15839502541),(1512,1117015863091470423),(1514,1139516820946133145),(1515,1117015867252736089),(1518,1589839395724034140),(1519,1053944579131539622),(1521,10551929453568162258970),(1522,4612122915974116999197),(1523,68916963058801972490772634),(1524,9076798002144061571207),(1525,1121530462130856089),(1526,139103993200841),(1527,8412728729588270268576),(1529,1704137),(1530,1544764912113598486),(1531,4624936607492623158634518515122312),(1532,1121520017039089872),(1534,11544100894),(1535,2515308503280075497729613917339700),(1536,32040223802813787805122570),(1538,1017936123614609543),(1539,8296213655892576140887563882840074),(1540,15839338641),(1542,8043744298621432561863),(1545,1108013066850320584),(1547,36574286124867380446691360),(1548,37782916796570231252451357),(1549,1860034480363323414),(1551,12765561280205473407007),(1553,36574286156395326617550880),(1556,11437373169657520209951),(1559,1062978719844090060),(1561,103366643630131),(1564,1013431976244936864),(1565,16980582593),(1567,8634103149477974368428),(1569,16510623963),(1570,16712106200),(1572,136904366014664),(1573,1108013066850345174),(1575,981890282352754721),(1576,37781108803955435071840278),(1579,1108013066850001065),(1580,1409192),(1582,1933481),(1583,125358554357905),(1584,842269349196734603),(1588,139102986281117),(1589,10589367913558135283737),(1590,1121521666105114777),(1592,12953550881),(1595,2039889),(1597,309521584070549423607439925273),(1604,96218677207186),(1610,32947139672586426409041964),(1612,1818807),(1614,3874140543242767532066),(1615,75264192524140601371189414),(1616,7626953570371634206016490371997718),(1618,11806479192865622130720),(1619,3039579),(1620,11806479192865622065184),(1622,309521584070549423609117614102),(1624,124258102993071),(1626,9298212941231439978587),(1627,11745444009),(1629,846853145309220565352855535686),(1630,1013430877135978650),(1633,12986944727638820380743),(1634,3579060207452397232153),(1637,1933393),(1638,139104932790350),(1640,113643639274792352479641625),(1642,75260244393928839265738784),(1643,139104597278893),(1645,15168364745),(1647,1067475172176052429),(1648,1108009766637396103),(1650,10551929453568162258958),(1651,282280554205729115229634494482),(1655,12987052816778589241376),(1656,34760233285634986286137366),(1657,15772262545),(1658,136903694557337),(1659,12618090910408166268950),(1660,12618090910408166268998),(1661,309521584070535900715876286496),(1662,8265145765399077544083),(1664,9150449853955188408377),(1665,16926990841650492131713038),(1667,9335174018565091754189),(1670,129204898619565),(1671,116009685147786),(1673,15704965174),(1674,7121294495598012334134),(1675,1116992773347090489),(1676,1058448728716075162),(1678,14020088505352482938909),(1679,37782289539703984942719001),(1680,123615100291544634567647238),(1681,11806479223652350337056),(1683,1026944424931295389),(1684,11806208973589042167833),(1685,103366643761299),(1686,13651153631026661310546),(1689,869296444452053046),(1690,128108004237482),(1694,96218408689799),(1697,609134810942670958924904456214),(1698,1008921229120831632),(1699,101167352111254),(1700,98416425255046),(1703,1026916933852004494),(1704,11806208973588706598929),(1706,127558315458631),(1707,4503239691824098032424754027577386),(1708,111829918476942290041921591),(1709,11437499272096421175334),(1710,9076847545038497456278),(1711,135255097991303),(1712,136905708290214),(1713,102265051004955),(1714,12987070831177165439005),(1716,125356071026856),(1717,129207784284330),(1718,26296202859679909463449614),(1719,102265051635847),(1720,963853889651286094),(1721,103366643802285),(1722,842269349062525062),(1725,105564660367424),(1726,9076622340865188372615),(1728,36574286124867380379582496),(1729,138554170474668),(1730,102816283992218),(1731,284752505349182113926925770781),(1732,1108009767509737606),(1736,1400667868462891030),(1739,1139539913509036205),(1740,842269349196808334),(1741,1135026963334570077),(1742,1292583126337929242),(1743,127558651486420),(1744,8264979100320718872634),(1746,968374537145409671),(1748,8670987648018593210506),(1750,8670996641473952604320),(1751,9335079445722031653024),(1752,16510656726),(1754,15571099793),(1755,8634085152670979055647),(1756,9298203951079246626982),(1758,702630267856855070),(1759,12349530287),(1761,788210208870621214),(1763,8634085150470546735193),(1764,136904366039254),(1767,129207784300717),(1768,8670969634721742692491),(1769,123159598211216),(1770,130303873360038),(1773,1058471268503060622),(1778,139101174431917),(1782,3579082724898160984081),(1783,106115422871725),(1787,11745411211),(1788,1135030266030170142),(1790,869298643206905886),(1791,74355800923855863065788562),(1795,8412701704141543784598),(1796,1121502422503882782),(1797,8043744303020015943879),(1798,15771516958),(1802,10552181678238582693913),(1803,1704105),(1804,1121502422637977753),(1805,8412728727934975844506),(1806,8412728725739174199456),(1807,129205167079578),(1808,106114214731921),(1810,9298167905236373741599),(1811,37783211921949165929889821),(1813,1134986279256858705),(1814,702640713217220636),(1815,106114483200153),(1816,130305752514731),(1817,32947139713105627036581922),(1822,8043618171432042995739),(1824,229),(1825,113949523036384571416559630),(1826,1116998272919207993),(1827,12802603403636021887036),(1830,114852565094406981922807837),(1831,136350985945208),(1835,129205234262191),(1836,129204361732262),(1838,8117553797862142460051),(1841,129208187379883),(1843,16711876792),(1847,15235121320),(1848,125355869667495),(1849,9150566931049000927325),(1851,9150404784419448447030),(1853,9150548930945954291766),(1856,9150638961153368858711),(1857,12953518113),(1859,986391134476779675),(1862,15571108023),(1863,1107986675684991111),(1864,1004371442621726749),(1865,12617998509),(1866,101167352135855),(1868,2535600816706162261670368614023197),(1873,129757674741972),(1874,11437499272096421175318),(1875,9335110972568892055713),(1876,1121521114201645228),(1879,8228072111824878903446),(1880,846779546028318867),(1881,125355869692072),(1883,1810637),(1884,11544100942),(1888,11544100999),(1889,11544101011),(1890,11544101003),(1892,11745460392),(1894,963853886832238615),(1895,11744403495),(1896,123156846411872),(1899,27506087995559712257204238),(1900,963872585039691799),(1901,16980582573),(1902,708169407630230618701450911766),(1903,94569275457552),(1904,11437373169657520111647),(1907,11806208974138932191257),(1908,94911671576630870917136428),(1909,1134986279256711183),(1910,197919140159528),(1913,284752808613717738307371589657),(1914,130304410247341),(1915,36574249186331140179812377),(1916,15705227350),(1917,122408351372412926619615298),(1919,123315045737123898500644930),(1920,1058470171944280203),(1921,129207314784426),(1922,161630893957143),(1923,1646737),(1924,1017936125694886031),(1925,106115422724249),(1928,12765583798204147130397),(1929,792349332072929274772731658272),(1931,869298093518168209),(1932,12282355854),(1934,66496823744058005826723980),(1935,11745411087),(1936,11806461178467179749408),(1938,9150404801458388541468),(1939,9298276025712023183453),(1941,15705047104),(1942,12617964804669589348383),(1943,1062978719844090065),(1944,124259780731049),(1945,871585959133831136440144814112),(1946,9076816015440911655046),(1947,188022327369750),(1949,96722736381154319414001696),(1950,1392806),(1951,1135026959375114318),(1953,26296202859679909463449626),(1954,120409073991835),(1955,1108013066850320593),(1956,623992811276126011666770133146),(1957,12986944725439192760335),(1959,16711655597),(1960,3579060206902842753046),(1961,10552181672741024563231),(1962,12987052816778924843040),(1964,104576695600647841765384221),(1965,1116998272918601785),(1966,12618117929806504124441),(1967,105563586428961),(1968,102816082665614),(1969,96218677125259),(1970,128653061644312),(1971,15704719384),(1974,1139547061072363626),(1975,12654858277971051143182),(1977,1062978719977930920),(1979,13960290473),(1981,113643491624268673533354039),(1984,86445058993886516537311264),(1985,1017936125694959782),(1987,8043744286519219970071),(1989,819718359335002163),(1990,20771215915288153484462613428554760226),(1994,8154420235271450837128),(1997,94569275555868),(1999,138554170474685),(2000,9298212975316300472413),(2002,8707921672960839467182),(2003,7084207325725359611937),(2004,10551929459065653248025),(2005,127556302250144),(2006,6862891410292029530143),(2008,1053948423999258730),(2010,15704997946),(2011,16980246701),(2012,10551974491763392094230),(2016,16913350780),(2018,106115221364881),(2019,123155772473377),(2021,119858311528538),(2022,85772108308513),(2023,1116976276981882958),(2024,9150566947541339070491),(2025,106394622395774242019573792),(2026,9298275989428407902297),(2027,122601586999374),(2029,9150593984536695742522),(2030,9298275991627162722397),(2031,1134992874514653262),(2033,106114483200145),(2035,123155504037921),(2037,284753715345052498618726211606),(2044,75263971203753460492591283),(2045,9297861653862831333457),(2047,11585046203638290464813),(2048,5608458783280471924752),(2050,1058470169796796589),(2051,9150548933144977547322),(2052,8043618171438351753274),(2053,119857236893723),(2060,188030850195478),(2061,9076825029239316512936),(2063,8634040080387332194393),(2064,5801155429879026014521381324292113),(2065,1810649),(2067,9187496480983284629656),(2068,1135037410910355612),(2069,3579078221298600763421),(2070,1008892088638775327),(2071,9298167937122211668057),(2072,12952453150),(2073,9150233644879191466009),(2074,106115221528733),(2075,12349530262),(2077,11584825526706189361181),(2078,11585118260681968443421),(2080,1540340479806816278),(2081,119859250315291),(2083,284755528844466903997535723542),(2084,55616380669045303061651592),(2085,8412490000869834711177),(2087,56825306493165181198278796),(2088,123158187851809),(2089,1139535512979595432),(2090,7674633752569162375303),(2091,1392782),(2095,8634085138371019284511),(2096,125906967076897),(2097,986391134678147211),(2098,11843354684208932642848),(2099,117660294946902),(2100,837722861367410721),(2101,684613669787197518),(2103,309521584070553915114385768480),(2108,1819512526527094794),(2109,1053956674497667238),(2110,5756032712776511356943),(2111,136901748449453),(2113,129207784546445),(2114,27808651527885493341773846),(2115,2398324455051618361358),(2117,981890278393331745),(2118,1053965470992777249),(2119,56826413324833400558870668),(2120,8264843959346414444571),(2121,7121285487297299619964),(2122,139103523578077),(2123,86441775126610894857117713),(2125,15705260122),(2126,7121262959953581621264),(2127,124259176669353),(2128,9866182799),(2129,1008926176184057889),(2131,8117553796212875288733),(2134,123158188490785),(2135,15705309280),(2136,15237447501882203758617),(2137,7674714813513627435144),(2138,26297162157928485549760526),(2139,123158188458017),(2140,5608458770086332391440),(2141,16617317561422626556905373725637033990),(2142,125909115338785),(2143,8265006114225056186401),(2144,1004420926685913241),(2145,869298644482121896),(2146,67707963330606158870315041),(2147,1116998272918429726),(2148,139103993348314),(2149,9335097461769942761671),(2150,106114483200033),(2151,96718677800160054364004384),(2152,127556973445291),(2156,1116976274834137118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452349 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b44948b6f1141 0xb6c029887f1256 0x74416d82cc86eb 0x9540a642cd9516) (w 0x205435b854c829b 0x21e41a784f084ab 0x22444a4893302c6 0x1cd478943799312)) (q (w 0xe6e1cd89408723 0x150c84a85a51259 0x288435986750db6 0xe2c3c18787138e) (w 0x17d449b8d011246 0x42444c143e78c9a 0x288458e85a507e7 0x10163bf87870ee2))) (q (q (w 0x22042d281631031 0x10141c58f131282 0xc040b1898c880b 0x1c0458e839b1e4a) (w 0x101439a85a50fae 0xf9c2a1909505b6 0x1fa41a48fb7087e 0x7445458edb03ba)) (q (w 0x88431e8063059a 0x2724359416385b6 0x3d6c4b7893d080b 0x2469a8038883f) (w 0x3b6c3f4864d0512 0x170c32e44538c7a 0x36dc58e84b50eea 0xf9c15883c52016)))) (q (q (q (w 0x1fa41a48fb7087e 0x88403182cd03ba 0x2a2c76d86bf0c7a 0x335c33a82db03a2) (w 0x19d420f845302c6 0x19342fa816319ae 0xb6c76d87e90692 0x58e16680630c7a)) (q (w 0x3cac0eec3010809 0x17d416680630a9a 0x104c14481810c9a 0x18f450481630c7a) (w 0xe2c21f8a24878b 0x24b47a78d010ca2 0xdbe1b7863d1246 0x271c19a8f7b0735))) (q (q (w 0x1f5c3e8854d0e02 0xb342a1836f0b4a 0xfb4155843f00c6 0x60432685f50942) (w 0x161c019805313fe 0x16ac54586510846 0x74431e86db101a 0xb6c0b183c50cea)) (q (w 0x1cd41f984088737 0xaac01980530736 0x108c2c384a107da 0x7441b785ab0ca2) (w 0x18f436d85431516 0x58c1e28675101a 0x3d3c16d8063059a 0x18e1e28675101a))))) (q (q (q (q (w 0x18f433282211d45 0x2c82031c16300c6 0x12ac1108a3d15ce 0x18c1a486e10dba) (w 0x2f3c2c341638c7a 0x1b8436e84ab02c6 0x74454580630692 0x3c1417040638c7a)) (q (w 0x417c555416385c6 0x2040614221a0a2 0x30c7bb800e8187 0x42dc56c8c5f0092) (w 0x16040e08bb7217a 0xfac190800e859b 0x7045da82cc801f 0x22c40e4888e859b))) (q (q (w 0x124859436f9326 0x252a1cdcc5f076e 0xa5443f83c58aee 0x352408f80e7110e) (w 0x30ec44a800b000e 0x39c07e800e81cf 0xe6c255856d1112 0x39e00585430112)) (q (w 0xdd21f3c63b179d 0x47c0a28295078a 0x260c4cc800f1a92 0x3f425084ab0ada) (w 0x40b4073839b0392 0x2241b780070a86 0x2c0e08fc707ce 0xba40ed8c3b0096)))) (q (q (q (w 0x252a073c2cd215a 0xa541ba84e10616 0x4146a4811f028a 0x12ac2b6800f1156) (w 0x3f341cd80fd0942 0x39c2ce88ad10ea 0x12c1b783e70112 0x3f1c1748c3b03b6)) (q (w 0x1c00582cd215a 0x542007c5430382 0x32073cad1008a 0x412c0a8400d8642) (w 0x12b407387bb001a 0x12403040e7894a 0x39c62f83b70736 0xdbc00788ad1f9a))) (q (q (w 0x12c0e08fc707ce 0x42b417481db1876 0x36006839880c3 0x39e46d81c90fa9) (w 0xe6c7ca802d084d 0x3404480e7008a 0x76c0258061205a 0xdbc1748c3b07ce)) (q (w 0x3c0e090ad1f8e 0x236c0e98010801b 0x341bb8c70801f 0x160c06383b68023) (w 0x46008800d0b02 0x264c830837714e9 0x256a006c00d0022 0x2c245fe40118bfe)))))) (q (q (q (q (q (w 0x12e7e688ac808b 0x19ca030ca3f0089 0x16ac364408981c2 0x32ec52b81ba818f) (w 0x348437b87ab012e 0x44c08b879711a6 0xedc5f6892081c3 0x10fc070848d0aa6)) (q (w 0x3d545e585a7081e 0x21448688bf122e 0x92c029851b1232 0xeda070c46905ba) (w 0x16ac31786930296 0x1d0a073c46905ba 0x1ac432485f5075a 0x1184470867501ce))) (q (q (w 0x1f443d889c70972 0x247c53580e10f9a 0x24642d58469018e 0x24242cb824b00a6) (w 0x2484673903c818f 0x28d43bf8ae901ce 0x1cbc39682a3054a 0xbac48587bf1016)) (q (w 0x1c6420681fb106a 0x134c48c8085122e 0x163c12580530226 0x242405d887d02b2) (w 0x8f2063c0c7122a 0x22742ec80071b9e 0xedc23c885511c2 0x1a2412882dd0bf6)))) (q (q (q (w 0xee42d584690902 0xf62063c919018e 0x245c77d8e770fca 0xb22070c91f121a) (w 0x3f61a181ad01be 0x25ba0a5c6771589 0x77c2d241db851e 0x77e4cd884f1c56)) (q (w 0x21cc4db8ef71271 0x330c67c428f9242 0x1f045178a550f9a 0x10d44d989048593) (w 0x119c1648521085a 0x2e3c1118f468593 0x88a166c5f90c22 0xa7c14c8f0904c2))) (q (q (w 0xb347a786668617 0xc2c6b442cd9c82 0xc6e18d836f846e 0x427a164c5490591) (w 0x278a1cdc7550446 0xccc7da43c58472 0xf9e1738761146a 0x19467b82b117e9)) (q (w 0x13842a643f389b2 0xfc41db4405a15e 0x35c44b244098a26 0x104e85c8842881b) (w 0xdbe3728db106dd 0xa7c13482231e11 0x374c204441f8532 0x1412213cac3171e))))) (q (q (q (q (w 0x10b63db8a210b46 0x406a229cf271331 0x117e6d8831d1d52 0x3f0465a85510c49) (w 0x2acc322858888f3 0x31246e483ca891b 0x11242d343cb8d36 0x2ab459c894e895b)) (q (w 0x133e8328f20896b 0x13e625d8a5b0d6d 0x14164df816d1b39 0x248a285d02f136d) (w 0x30225ac4b5155a 0x3c3dd40c1876a 0x22840e7885c801f 0x2c7451985268a27))) (q (q (w 0x1414484452182da 0x390422c455f9226 0x39047178d6888b3 0x1adc33b850a8ad3) (w 0x39041db45778d66 0x14067208500876f 0x2d022bcce4114d1 0x39045d7457d9c82)) (q (w 0x16067208ba08aff 0x19aa2c1ce411731 0x390434c45879c82 0x13d672084f48b13) (w 0x13ca2cece41164d 0x39045f744f39c82 0x16c672085b08b6b 0x2b622e1ce4118d9)))) (q (q (q (w 0x390441846059c82 0x185e7208e068c13 0xf7231dce411b3d 0x390445d43dd9c82) (w 0x19567208f728c93 0x189a32ece411d65 0x39045f346279c82 0x19ae72088f08ccb)) (q (w 0x233a0bbce4102ed 0x390459b46999c82 0x1afe7208d268d73 0x317a36dce411bb5) (w 0x39045fb46dd9c82 0x1e367208d4e8dc7 0xc8a3e0ce41128d 0x390413a43239c82))) (q (q (w 0x1f267208dae84eb 0xefa3f7ce411d4d 0x390418143bf9c82 0x20367208e1c8607) (w 0x36b240cce411c35 0x39041f548319c82 0x20ce7208c3e87d7 0x432a41fce411ce1)) (q (w 0x390409648879c82 0x1ea672087a8825b 0xfe21f4ce4107d1 0x390433343f99c82) (w 0x1a1e72086868ccf 0x159a38cce410e31 0x390421545679c82 0x17e720805e8857))))))) (q (q (q (q (q (q (w 0x1e72140ce410501 0x3904145479d9c82 0x8be720822e8517 0x11421d7ce41075d) (w 0x390430844519c82 0x79672081e48c23 0x39a386ce410e19 0x390418d40e79c82)) (q (w 0x102672084088637 0x16d2213ce41084d 0x16d61d883ab0d7e 0x271c2a684050d6d) (w 0x43c3ae488f8fa2 0xe5c1b5884a8ebb 0xfb633a83ec86d7 0x1cb4425cf53053d))) (q (q (w 0xd0c1a48f210efe 0x30a477082ab044a 0x4d42278136913b 0x38bc022444f881e) (w 0x3744f8404583da 0xe841d18d2c81bb 0x22ee32289509163 0x2184467cb090ad1)) (q (w 0x7040ea81cf1276 0x15a63f1856891a3 0x2b943f1cacd2069 0x425c54e843c91c3) (w 0xe7c1ce80950892 0x32dc30d8f3091e3 0x1e9476485fd0c9a 0x218447088f11076)))) (q (q (q (w 0x22ec4ac82db0ad2 0x398c62b461b92a2 0x1b942fe88e1996e 0x23ee1df8e5691e3) (w 0x25543d885932031 0x26f4773816d0efe 0x18444af49058216 0x2494482834906a2)) (q (w 0x22ec4ac88f111f6 0x254a482c61b1276 0x3b5c85a89550b26 0x24661d0839f073a) (w 0x24a62d881730359 0x2552318c16d0c61 0x1df431880fb1252 0x9ac11c81eb1e0e))) (q (q (w 0x130414f883b04b2 0xe7c48c808b012a 0x186c49d88d112a2 0x18444af890510c2) (w 0x249230dc8bb12b2 0x22ec4ac861b1cae 0x18c64fd8b7c8c37 0x133431885211249)) (q (w 0xe841cf851b0b2a 0x186c1a488bb12b2 0x22c36d452192ae 0x164c4a98755216a) (w 0xe74468852112aa 0x255c45d89590742 0x2eac58589248a43 0x3cdc04587b90e6e))))) (q (q (q (q (w 0xe841ce8119216a 0x164c81589548c37 0x220c0e4861b12a6 0x254445d89590a42) (w 0x23ca290c8f312ae 0x14842c8858f058a 0x1ca2162c8bb12b2 0x254a0f9c45d03e6)) (q (w 0x72c290d0b51432 0x21840f9883b012a 0xb141d0839d0606 0x2540e2852083e7) (w 0x32f2290c3a1073a 0x254c0a986b908ea 0x347c30d89bd12aa 0x257c49d886106c6))) (q (q (w 0x7040fe81f904da 0x1ca45e086531546 0x148441d845d1e0e 0x25641d081f31106) (w 0x28620f9c2c51176 0x186c4a981f9858a 0x22ec4ac88830392 0x2492136c1f312ae)) (q (w 0xc8a290cf3b194a 0x1842191c5ed15ca 0x2c522f6cf210692 0x17bc49283a10746) (w 0x1ecc04587f91616 0x254c08c8f37216a 0x255c13688d103f2 0x25641d0839d03e6)))) (q (q (q (w 0x7ce4a882c51176 0x13120fcd0c31cad 0x1e72136c3a1073e 0xb743c883b70956) (w 0xb1635384690b3e 0x7ce45281f311e5 0x2e7216ec43f1735 0x12e43d887cd1012)) (q (w 0xe7e1d0839d09c2 0x12ae1d0839d0b51 0x310a262c0090bdd 0x167e0f9890d05ea) (w 0x1a42d4c29d11e5 0x16cc03685a880d3 0x20ea034c8b500d2 0xac20d8421017a))) (q (q (w 0x135c4a884030fe2 0x143c3c5812909b2 0x255c0f9890d05ea 0x247445280690b3e) (w 0x1334179853b02a6 0x106c325402b858a 0x23dc20184d719be 0xb14015877d024e)) (q (w 0x7cc48682f5123a 0xae03482f3099a 0x7cc48690230d49 0x15cc0bf40bd899a) (w 0x4a4324858b07ba 0x243417a877d1676 0x1a417984cd03e6 0xae01580bd0056)))))) (q (q (q (q (q (w 0x2832034c6331499 0x243447982f508d2 0x22ec4ac40bd83e6 0xbdc6df40bd817a) (w 0xac4a981d5073e 0x24ec2cf8957114a 0x23cc0f9890d05d2 0xac05e895c8057)) (q (w 0x25640d588f28057 0x7cc48682f50c8a 0x1b9a015c9510056 0x150c2d040bd8052) (w 0x5fe00486e68253 0x218418f8d4711e5 0x12ac08284e312ba 0xe744a990190972))) (q (q (w 0x6ae0f9890d0742 0x14ea179c34f2075 0x182217ac3fb0afe 0x22ec4ac8e590bfa) (w 0x7cc48688f3046e 0x7cc6df890c873b 0x148428f895e873f 0x7541ce839f05ee)) (q (w 0x2434174893b114a 0x2564479895703e6 0x198440087891176 0xac1d083a30556) (w 0x1cdc78f81bc873b 0x49c6fb877c873f 0xe7c3dc81ab1b4a 0x7541ce8a67020a)))) (q (q (q (w 0x255c174893b114a 0x23cc0f9890d046e 0x7cc64c890c824f 0x191431889588357) (w 0x49c0d5858f12a2 0x329c458439d91e6 0x22944aa895f04da 0xac093858f0012)) (q (w 0x1aa41ce89250dce 0xae0f9890d12ba 0xac09381390355 0x266c14a89428057) (w 0x6ae11c8038824f 0xcec11e41f38902 0x8f60f984690b56 0xb0448180890361))) (q (q (w 0x187410690831f4a 0xb3c2648401083a 0x35aa044c4cd0c1e 0x2242eb883f00e6) (w 0x94423485ab04ca 0x8dc17481f30d12 0x2262f78481047a 0x6c600486d30b71)) (q (w 0x12140d88b8f0b0d 0xf0c20086a30016 0x6042d583b707b6 0x11a429783e91196) (w 0x7ce33881b18112 0x14bc46584771819 0x11a40d883ad0112 0x17f462b8386847b))))) (q (q (q (q (w 0x6c442a8d6b0bb2 0x8f423485ab0776 0x5fe2d5817f03e6 0x1d0a0d8c4c31c15) (w 0xeec2c38bf90d76 0x22423485ab0362 0x1af46ff41b1898a 0x19cc0038037006a)) (q (w 0x382c1e4874300aa 0x2fe42dc87c10d46 0x22423485ab14ee 0x203c39f40358362) (w 0x1f2c1d580350b0e 0x11a42d58f2f185e 0x1a7c03984c50112 0xec4617405582fe))) (q (q (w 0xb3a02ac46900aa 0x357c01b8281053e 0x13341e48743000a 0x18741d680890b72) (w 0x1bcc348817f00aa 0x16ac05e85ab08d2 0x382c26685b8800b 0x10940d880350b0e)) (q (w 0x131404483b70852 0x18ea01ac00500aa 0xd4002808907be 0x35437b807a800b) (w 0x10ec04b80990406 0x3b8461481191ac6 0xac2988be319ca 0x34426d82b8806b)))) (q (q (q (w 0x35942ad8e271756 0x242448a887d079e 0xd448b88bf1242 0x1ec4510802b0a62) (w 0x1dfc3c3872d030a 0x12d40e3809b0716 0x176446f403581e6 0x1d542348dcf0e7e)) (q (w 0x191448d80e70646 0x23b4174890f0dca 0x28201bc24b05d2 0xffc11c839703ee) (w 0x232c14c829d0522 0x2b3401c82610302 0x5ac0dd405585d2 0x1b743284073812e))) (q (q (w 0x226266859480f7 0x2f60dc89bb0715 0x1adc35a867b1939 0x15fc2fd85f081a3) (w 0x2fa41e38a4f1a1e 0x11d41db40d58d4e 0x894045882682ff 0x606130830b053a)) (q (w 0x22aa0d8cb7f0371 0x7ce4a08867039a 0x217c41c81cb1145 0x327c2f8423d83c6) (w 0x1804372831d0462 0x92e372812c8463 0x2ffa128c46914ed 0x9b601585470a8a)))))))) (q (q (q (q (q (q (q (w 0xa061a18d990c11 0x37c31188f50069 0x86c130824f05ee 0x33842ec86c50916) (w 0x16bc1db86d70bfe 0xfec29585330a6e 0x11a44d080671e02 0xd626686e50a52)) (q (w 0x1b941f2836d0f81 0x109c3624067899a 0xc8c2fc8f1305ee 0xe42c986e5215e) (w 0x5643df872d0efe 0x210c456888b125a 0x3b4206fc58f12ca 0xe4c18a8469049e))) (q (q (w 0x36fc48a83910232 0x222c496815901e6 0x1d54396877f115a 0xae62c790af0b26) (w 0x24547688d8700a9 0xbdc43c8f1304de 0x222c49688ad01e6 0x42bc2c980390eaa)) (q (w 0x1dfc01c82b90b1e 0x24b40ac87bf0e5a 0x163c4b288ad1116 0x163c7e3884301be) (w 0x1b9418d86fa81bf 0x3eda137c0390b26 0x1d5432a847d1ba6 0x10147b68b1101ce)))) (q (q (q (w 0x3f742c785930c8a 0x5646f687f10a86 0x24dc45b8895109a 0x37c01c859301e6) (w 0x15c45778c228573 0x163c3268b010bea 0x18bc60c88b8859f 0x22cc29882cf0c56)) (q (w 0x163c7e388a110ea 0x37c2c980f309c2 0xc6e2918a668617 0x224411b8d0d179a) (w 0x343418d431d90fa 0x3ed44848755046e 0x1c0c082831d1202 0x191401c8593012a))) (q (q (w 0x4141a7835e8637 0x3ee40ac831d8552 0xc6c41b882b106a 0x1cdc322830b0b7e) (w 0xe47e385a70fae 0xae406f84e10b1e 0x20d2185c59301e6 0x10bc5e18a59063a)) (q (w 0x112441b882d02b2 0x1384185831b9c5a 0x3f1c2c980f30572 0xae606f858f0072) (w 0x2884480808d1ea9 0x24f410f89dd0dfe 0x45c089890f05d2 0x3cc37281050232))))) (q (q (q (q (w 0x229c46689670b26 0xac6b18885124e 0x19641a48334811b 0x433a84730dbe) (w 0x1eb43cd83c107b2 0x1e541d4873d0fca 0x3ccc7aa85430aaa 0x271c52a87cd0976)) (q (w 0x1cbc398872d146a 0x113404681b914b2 0x259c2c78fc70896 0x2214493851b114e) (w 0x25bc270883d1ac6 0x164c07980df0572 0x87c4ee408d8056 0x46448782e9127a))) (q (q (w 0x169c5df8a21020a 0x358c4b784e1011a 0x1b9415c88a7124e 0x163c7e3859301e6) (w 0xbcc49e408d81be 0x243c17882e90556 0x1c047dc8be3020a 0x33347ef42b98e6e)) (q (w 0xc2e2d385a509b2 0xb445f58f8b0d05 0xd6436783cf0cea 0x33343ca81df1006) (w 0x1ab426c84db0b32 0x113422588cd12ce 0x170a18ec02b107a 0x25c42a18ccd1a0e)))) (q (q (q (w 0x10fc18e8d650b46 0x1f5c41288850616 0x249c4428d630572 0x3f1c2c980f3114e) (w 0xae604680df0b1e 0x3bac2ad907d1b79 0xc765728ec88617 0x224219dcb471f82)) (q (w 0x2d1c19d855b063a 0x3fec2d3864509b2 0x164c37282cc86bf 0x169a166cb470182) (w 0x3cc16684d90636 0x163c01c8fc70b26 0xd7c15c808d01be 0x163c01c8fc70a86))) (q (q (w 0xb3606f808d0572 0xc6e5a38fb71dbd 0x77c68e862b1179 0x38b422488370636) (w 0x168c2d284d9087e 0x163c7e38825059a 0x77e15c808d01be 0x2f8c08282f105d5)) (q (w 0x5647dc89010556 0x20b44178845079e 0x38b42248e2b106e 0x14542d342cd8056) (w 0x21fc43b81bb02d2 0x156c6de8557111a 0xb342d2830b062e 0x163c7e3859301e6)))))) (q (q (q (q (q (w 0x1cdc15c808d01be 0x10a166c02b03be 0x2bc37682470e0a 0x33c0b481170162) (w 0x2543df8703082e 0x21fc43b882b036a 0x4c428d8875111a 0x77c38887370572)) (q (w 0x137c2d282cd0d8e 0x163c7e385a709b6 0xac2c980f301be 0x20bc42290ba8087) (w 0x1efc08b8113012e 0xac0ac8fb91202 0x244404a89ca819f 0x33c49788371186))) (q (q (w 0xa8c45140cf8056 0xabc44f86f905d2 0x44e45788990562 0xb9c44f82cb06dd) (w 0x5c01e80190226 0x64437b80b1015e 0x30401c815d02c2 0x226445085930a86)) (q (w 0x9e419c40178056 0x226408986f9066a 0x239c451403d915e 0xf411f82a517fa) (w 0x228c58e9030807b 0xf40588d510326 0x150c060801706a6 0x191412d40179142)))) (q (q (q (w 0xad419a833906aa 0x23c04986f702ba 0x20b44888751002e 0x33c4508899115e) (w 0x150c06080430ab2 0x3cc2d385a509b2 0x37c2c78fc70b26 0x1cdc3c482b9011a)) (q (w 0x77c38087670e22 0x341a00bc02b059a 0xc6c28885c30af2 0xb3400b843f0892) (w 0x5e15c808d01be 0xbc441c82ab05e5 0x2f8c08282eb05d2 0x20ac0ac8fb91202))) (q (q (w 0x351a01ec837105a 0x4144848043863e 0x2543818ce51202 0x2e3c6e985c6811f) (w 0x14c428f84270127 0x164c3728aab0bf2 0xae401c808f0b1e 0x1f5c39b8701007a)) (q (w 0x3f1c06f808d002e 0x23e2c980f30b1e 0x3394082804310f9 0x23c43a80950e06) (w 0x1f5c39b8701007a 0x37c04682b9002e 0x3f1c2c980f30072 0x408443a40178b1e))))) (q (q (q (q (w 0x1c0c4808ed8807b 0xbdc2534043812a 0xe2047c879011b 0x228c55580af8646) (w 0x169c3eb8789011e 0x2284429844909c6 0x3e0401e8043115a 0x3f1c2c980f30dca)) (q (w 0x169a047c58f002e 0x214c22480c189c6 0x42ba067c8ad114e 0x23478940af815e) (w 0x23607980c1015e 0xa8c15289db0329 0xd3c6a88d290156 0x1cb43bf872f0e4e))) (q (q (w 0x2bc4a140ab8056 0x264449681590156 0x1124223844311b2 0x1cb43e6877f011a) (w 0x2b9422f8328811b 0x21b473383230eaa 0x169c32284d90072 0x1b9404688690892)) (q (w 0x23c39687cd019e 0x164c0798fc7002e 0x30ec49e408d8b1e 0x112c22689710156) (w 0x249c6b180c11aca 0x35c44318967119a 0x164c079808d12ca 0x1f3400b858f1f8e)))) (q (q (q (w 0x2142046c08f0e5a 0x2344458e2d0182 0x3cc047872d0f9a 0x5c2c78fc70b26) (w 0x250c1878f12811b 0xac41f68b48811f 0x245436a83050556 0x1dfc230808f05d2)) (q (w 0x56439689cd1c86 0x222c76e8999012a 0x1b940608965125a 0x33c086808d17ae) (w 0x3cc2c78fc7002e 0x10bc52c408f8b26 0x24b44458159015f 0x37e079810d12ca))) (q (q (w 0x243c3ae80250781 0x24f43b1878f05d2 0x2ac3988a5911a6 0x358c7c0896f0aaa) (w 0x11344b388cd124e 0x11247e98e2d0896 0x33c086808f01be 0x2345eb8fc701e6)) (q (w 0xac2c9858f002e 0x14c431782ce811f 0x22b422488b71556 0x156c74c40ab8b1e) (w 0x33c05588b8819f 0x22dc2c788ad0a62 0x3e0401e80431142 0x3f1c07987d70e6e))))))) (q (q (q (q (q (q (w 0x163c00b808d17ae 0x12b4431403d8b26 0x2f5c01e808f10d2 0x163c7e38593011a) (w 0x2bc079403d802e 0x20ac0ac810d177e 0x104c4148837105a 0x5c01e8843107a)) (q (w 0x164c079858f1f8e 0x10e0fb84fe807b 0x2366d48aff0149 0x1c943a688f71435) (w 0x22c585408f8916 0x35741fe40a599ca 0x1bd43f540ab8d4e 0x74205805b050e))) (q (q (w 0x14940cd86d101a6 0x1c9c53781b91562 0x1dfc3c0872d145e 0x1a2a00ec02b0aa2) (w 0x73452440af8232 0x12f2069c2ff0216 0x37e21784331ede 0x118421781290a75)) (q (w 0x1da089c4bb097a 0x21e201dc02b0076 0x26ec67240778f8a 0x1fe46ac41299e42) (w 0x64e2c884588323 0x168c3fb82d104d9 0xf344e387cd0d6a 0x2efc7a187310e5a)))) (q (q (q (w 0x65608c8be31786 0x1fdc16883d104d9 0x1f3435a86b70b46 0x2ee4398872d138e) (w 0x13420cdc1b9177e 0xac40341b5823e 0xe015800283bf 0x1bda123c02b0de9)) (q (w 0xac603425b8056 0xa1e01583a884db 0x234a157c02b0f29 0xac3cb42b58056) (w 0xb2e01586e88573 0x3482166c02b0dd9 0xac64a42cf8056 0xc2e0158efa85e3))) (q (q (w 0xf3a18bc02b1dfd 0xac208431b8056 0xe1e015866286bf 0x81a0b7c02b02dd) (w 0xac24d42078056 0x9fe015827e8723 0x2b1a1cec02b1221 0xac10043a18056)) (q (w 0xe8e015848e8403 0x1d021d4c02b1f19 0xac1b843ab8056 0xae015844e86e3) (w 0x3ca1ddc2ab05c5 0xba45af43c78662 0xf6e1748d14879f 0x38f21eed06701e5))))) (q (q (q (q (w 0x1a6c6b043df8312 0xdfe1bf83f487cb 0x1f22025d02d0095 0xed44c343ed8012) (w 0xfd634d8666876b 0xc8a06dc1d301b5 0xba484e43238d36 0x100e2d5868087fb)) (q (w 0x2d2117c591045d 0x12cc21640b5839e 0x2edc2b18f5e8823 0x4642c28be28827) (w 0x24cc86789ae8837 0x10764d8891b1292 0x1d9c1c582e31215 0x108625f87b90f12))) (q (q (w 0x6f43d884310979 0x4344db8c6b041e 0xc7c6df4425887e 0x26042df8920863f) (w 0x25c42d386130853 0x163c4cd88b90b26 0x2d4439833b09b2 0x3f0463b8323129e)) (q (w 0x25c445c85931302 0x253a19dc58f1336 0x75442788730086 0x266c19d81d3039e) (w 0xcee01c88b90b1e 0x3043eb8237073d 0x434174894f03aa 0x25c44c08873084a)))) (q (q (q (w 0x1096174894f03aa 0x4740908df71475 0x23ac72c8fc08243 0x109411b81211d5e) (w 0x142c4cd88b90072 0x4862c785930676 0x169c15b843319c9 0x7544c081190852)) (q (w 0x142c4cd89711242 0x22e4090858f0676 0x10a42d344258b26 0xe5c84990288853) (w 0x38ac3288fc503ee 0x15a47128429087e 0x212a216c99b12e2 0x2bd440a82250e6e))) (q (q (w 0x10fc32985f50d6e 0x21cc0e783050852 0x2604212894f085a 0x26dc4cd89711172) (w 0x163c2c9833b0a16 0x48601c81211242 0xad219dc3050055 0x19e415984258596)) (q (w 0xbdc81b442985c6 0x10c61808ca0885b 0x110e15c874b044d 0x29c71581e91381) (w 0x17e434d809283d3 0x30c83d80a28127 0x9c014832f03de 0xbc38582651d1e)))))) (q (q (q (q (q (w 0xba43728007005a 0xc42f885f9043a 0x163c00286e5005e 0x1c016802f0e16) (w 0x75c3e040278dca 0xb4747870b004e 0x1b94003802f0062 0x1b6a003c5910b1e)) (q (w 0x8d414f4027933e 0xe2003c0070072 0x8ec0038591083e 0x8ec4bc829e805b) (w 0x1e01c802d000e 0xb6199805d0669 0xe8a017c4f10719 0x4dc06484bd0036))) (q (q (w 0x1d9438f86ff0f6e 0x5ba018c10b1852 0x15c09b80c9002a 0x542a3839080bb) (w 0x4d42d185a707a6 0x1d9438f8a21026e 0x340c1718bb900ae 0xaa051c10b039e)) (q (w 0x168c2d3801502d6 0x288409b81b913fa 0x42c0e7871f0dfe 0x151c32c8a30802b) (w 0xb2c14382bb02d6 0x3e438987150eae 0xf5c00c80cb093a 0xb440e78137026a)))) (q (q (q (w 0xf4421482068187 0x169c0b5801f0a8e 0x1f5c0dc89fd0b46 0x30c38d87210e5a) (w 0x2bb435b82e505a2 0x28c00a88130eca 0x28e27681cf0216 0x1061e980ad0081)) (q (w 0x2b64b7830510c5 0xe64196825311c1 0x191401c886d0d4e 0x194c129832c8187) (w 0x163c2de40c98732 0x37e47188d568197 0x23c462e8aef0a86 0x287c17b88b70dfa))) (q (q (w 0xc8c1a4868706ee 0x2aac15888110f4a 0xa646e182590a62 0x37f20ebc597053e) (w 0x2140eb8811045a 0x3f9c025851305d2 0x4c42cb90b70202 0x40601c81cf03ce)) (q (w 0x19ba0ebc5410071 0x12dc7d341e7813e 0xe40d180390d82 0x41a449142078d82) (w 0x22e40ea894e846b 0xc9c2e181508477 0x31240d28e6e84a7 0x1fc7d341a5875a))))) (q (q (q (q (w 0x70405f90550577 0x2edc0f381e11506 0x39bc2eb40bf8b2e 0xa6a034c06905a3) (w 0x8cc0f3821904d6 0x11c11685fd0e1a 0x2a0c0e086a700d2 0x165c5db83b103c2)) (q (w 0x5cc2d88e5c80d3 0x81c82882c92116 0x51411d896909c2 0x1a4116868f0bfa) (w 0x3fc129835b075a 0x2edc0f0804708aa 0x1a62cb81c11506 0x298c0728d190305))) (q (q (w 0x4124252859d023a 0x147a072c0ff02a2 0xdf20a8c59d10de 0xeb410e89291b72) (w 0x86420080688433 0x2740f380e5049a 0x115407f8151013e 0x2a0c5db81e1008e)) (q (w 0x267c2fe85970382 0x48c15d80b880d3 0x13dc386814903ce 0x11c22a80ff00d2) (w 0x165c5db81e11506 0x3ddc1db40698382 0x11c22a80690dba 0x7045db8a8303c2)))) (q (q (q (w 0x13845d240698b2e 0x3964ec86b48173 0x2aaa091c12f1555 0x13d4622412f8c5e) (w 0x23c45fe414987e2 0x164c55581230072 0x17e41d9816682a3 0xfc427a8e6682cf)) (q (w 0x79e478803883c3 0x20fa10ccae507ea 0x3f041f28f310c7a 0x29bc36582190446) (w 0x18ac33a85a50f9e 0x2e3c5048149087e 0x164c2c8808903c2 0x8660858bb883c3))) (q (q (w 0x23c4119c22318ad 0x22407886e50c0e 0x3cfa126c5910b26 0x27ec09f8db71516) (w 0x78401c824d0072 0x7860a885910b26 0xe44fd88f11da1 0x164c0f0824da15e)) (q (w 0xc1410c41e18b22 0x27ec47880f08433 0x16442c9824c84a7 0x8661588218849b) (w 0x2e9c4f7843f18d5 0x25bc4318fcf03b2 0x3c2135c2e9127a 0xd4410f89711516))))))))) (q (q (q (q (q (q (q (q (w 0x22c4f786ff13ba 0x9ac09290c11e32 0xe43728fd7127a 0x164c0a881e1049a) (w 0x20ca092c2e90966 0x43040a1421f9b6e 0xcc401c8125043e 0x9ae2c9859102a2)) (q (w 0x2d1415dc8f10cb9 0x87c1358dbf1486 0x78401c8331024a 0xba42c9859102a2) (w 0x27ec15d8a42824b 0xe4092816d2136 0x3f2a092c59302a2 0x87e84d89fb11e2))) (q (q (w 0x2804790426b82da 0x15a443642bb963a 0xb8e1298f2b1122 0x36dc5ef822d01e1) (w 0xeaa193c5910b26 0x28840398bcb06be 0x152447489a90dfe 0x27dc7678338865b)) (q (w 0xcb219ac7650ef2 0xd2419383350c22 0xb8c18082bb1772 0x191419882b10432) (w 0x9ac10f82c30a96 0x164404481510072 0x178210fc24d0b26 0xb8e48d89fb11e2)))) (q (q (q (w 0xb8c10f82530a99 0x78401c81250c8a 0x98c6ad421f8b26 0xa7c14e822504b2) (w 0xcd437f81bb0116 0xac44b78f5b127a 0x13ac2124263921e 0x1694203805b08ca)) (q (w 0x6ec60f8f110b46 0x152c37f87c31442 0xbdc11282e085c7 0xd2412c83930532) (w 0x1d943bc8b1d0672 0x2c243c642e18562 0x221404581ed1c5e 0xb8437f82e30376))) (q (q (w 0x98c34581150222 0x25bc487821910c6 0x87c7eb8967119a 0x12cc01c812504d6) (w 0x5442c885930112 0x3c2092c24d03c2 0xa7c14e822d04ba 0x164c37f81bb0116)) (q (w 0x87e092892702a2 0x32dc13485fd0465 0x3d6c321893c8467 0x8ca135c25d1bde) (w 0x9ac07842338dca 0x8cc0f0821f0f0e 0x16440448125124e 0x3c210fc2db0b26))))) (q (q (q (q (w 0x56c44283bf1ae6 0x22411984b31fae 0xbf2135c5930b22 0x8dc12e82670c12) (w 0x87c48782679486 0x164c044823304d6 0x49449381510b22 0x27ec7a4421f8072)) (q (w 0x430c47d82c302a6 0x263a135c0391cae 0x244c44489410cae 0x430c8298ac904d6) (w 0x2c2c16c88fb011a 0x9ae01c82331cae 0x99c1358db701e1 0x8cc12681e102a2))) (q (q (w 0x1644044821f0072 0xd7c0de41518b26 0x238c2d282b50866 0x1aca0f0c6ff1442) (w 0x1e1c409838f193a 0x94c7da41e183c2 0x4942c9803902a2 0x25040b68922824b)) (q (w 0x264166811a82a3 0x1ce03989ed137e 0x3ec84780830e19 0x19748568bb7008e) (w 0x7046958eb1072e 0x46e2c88039024a 0x3e9c11583191d81 0xe40e090ad176e)))) (q (q (q (w 0x4940e08397043f 0x46e08d8591049a 0x2e4c85681e51f8d 0x4940e085930236) (w 0x1c3208dc5910072 0x2040418ec9008e 0x87c5db90ad0382 0x494126803918e2)) (q (w 0x162456a40838b22 0x22428083eb14ce 0x11c761904f01d2 0x47c37180490c0a) (w 0x20c0c38bb701f6 0x87c2c981c10236 0x93401c8c71215a 0x61c75b8591024a))) (q (q (w 0x42b40e085930106 0x49408d859118e2 0x12407f83b6808f 0x42fc0d490c50846) (w 0x1fc04e8507017e 0x42b45db80470016 0x93409281c118e2 0x2282005c5910072)) (q (w 0x402c58740479f5a 0xa2414c8225008e 0xe6476482f706e6 0x704584834907f2) (w 0x12601c82e9020e 0x191484680690285 0xe4005804920a2 0x4942c885930112)))))) (q (q (q (q (q (w 0x30c431400b849a 0x93424181c1039e 0x49400590b705d2 0x40442940498b22) (w 0x494126800b0092 0x1267f18ed08017 0x1b9a03fd033116d 0xe2041c6a70016)) (q (w 0x724768409d8ad2 0x265205fcf9b17fa 0x72431240c3936a 0x30e06190af01d3) (w 0x3a083c4d90d69 0x24b2007cec11d8a 0x8ec4cd411b846a 0xcc35086be823f))) (q (q (w 0xce005857d0b76 0x1daa092c2071e55 0x17144a641438486 0x6a67b18038830f) (w 0x1f6a019c0331019 0x165c84641c99c42 0x7941b981c883cb 0x3c5c7f187da8393)) (q (w 0x22ca0e4c1e50392 0x7260e4886d039e 0x72442481d31165 0x3a044bd41c9936a) (w 0x1aca0e9c6a70d36 0x2c34e41e585f6 0x87e1239078840f 0x26245b88f0b1121)))) (q (q (q (w 0x246c041897b0232 0xf62119c8b305d2 0x132c36f89af0cea 0x151c15783770fca) (w 0x168c24885431f42 0x29543e683cd0976 0x1cb45df8bc3138e 0x24cc4f3816d0e62)) (q (w 0x26745b888910466 0x20c4bd81190392 0x262445982e91236 0x26bc1928e668467) (w 0x25ec11984d909c2 0x386444842338106 0xbb4270815b135e 0x72414a8fa10f6a))) (q (q (w 0x22cc174891b0232 0x25ec4c4823308ce 0x2f5444842358106 0x3d0c7d0854b05ee) (w 0x24cc158816d210a 0x26241198467046a 0x20c4bd81190392 0x8ce45982e91236)) (q (w 0x20c4bd81c9015d 0xba448d89331166 0x3fc61d847c815f 0x7b41bb81ad0dbe) (w 0x2bc0a981591122 0x50a057c9331166 0xd4c1738f5506aa 0x28d43b187cd163a))))) (q (q (q (q (w 0x361c39787310e5a 0x15d444881591f72 0x267446e80af0a86 0x46409883830392) (w 0x8cc459808312f6 0xba448d89330562 0x3fe0218848815f 0x169c1e680211579)) (q (w 0x15c08c881d1582 0x28843db8f431ada 0x50e1588c290eca 0xc6c04ec09d1121) (w 0xac44ce88dd1166 0x26c4174891b1266 0x150c7aa40af815e 0xda40bc89af01fa))) (q (q (w 0xba40e481ed1c32 0x8cc057808312f6 0xb541698198835b 0x3d0c17382430626) (w 0x1d8c39787270232 0x212211acbe30e62 0xd2403a839503ee 0x96c07b8199032e)) (q (w 0x1dbc11a82b3055a 0x4c41c188dd0e2e 0x246c5f1872f0e4e 0x1d64d7832505d2) (w 0x65e2258fc51091 0xd04138817b1ae9 0x3dc0cc83490686 0x415582ad14fa)))) (q (q (q (w 0x1c5403a82350026 0xabc143839d0eda 0x2be426d8325032e 0x14642ad84df135e) (w 0x1f340d688911aca 0x2f8c397872d0e4e 0x4c41c181c9133a 0xba448d897b0232)) (q (w 0xa544d882331166 0x1f6a000c083015e 0x4e4d78a7d19ea 0x90c189836505ad) (w 0x1d608c8c2905ce 0x4a048c09101fd 0x2bc4bd84d909c2 0x8412d40138106))) (q (q (w 0x2b0425e805708d6 0x1f3439b87b119ca 0x3fe08c85a30fae 0x13840098325135d) (w 0x246c0e488dd01fe 0x20c4bd88b305d2 0x19dc6c040138002 0x72417b8325135e)) (q (w 0x2bc14a89b112f6 0x16fc4b540ff8106 0x7242708f550333 0x25ec45982e91236) (w 0x6642d141ad8106 0x25ec174891b0392 0x1b420ccc8b30106 0x3dc1a4819d0832))))))) (q (q (q (q (q (q (w 0x1d415582ad0686 0xb2c12387130ed2 0x1d9c5378ce50122 0x1f5c3e787370e56) (w 0x136c1ce81970b4a 0x22440ab81550332 0x3fc0d689af1c32 0x7244ce88dd0026)) (q (w 0x4c4174891b0706 0xa544d8897b1166 0x40a98083015e 0x7b41b480fc8027) (w 0x4c2a1855b1122 0xa544d8800102a6 0x272000c2e9015e 0x2c243ed40138ab6))) (q (q (w 0x4c4d881ed147e 0x335c2708b2880eb 0x19ac3ed89af1bca 0x1cc44e385430002) (w 0x24cc03a88911f72 0x46400989b1052a 0xba448d808312f6 0x5c2f740919166)) (q (w 0x404883211f8a 0x26c414a80750466 0x36c4b540138026 0x13844d780431092) (w 0x1e6c21d83c080eb 0x1eb423983a7059a 0x8446e80570006 0x35c00084bd19ca)))) (q (q (q (w 0x146c3eb873717c6 0x1f343d884bb0466 0x46400981c90b46 0x25ec45982e91236) (w 0x46400980750106 0x246c459808312f6 0x1a746e3400185d2 0x21b427689af0b2e)) (q (w 0x288406040038002 0x252a02bc43f0027 0x1f5c33a87670776 0x22ca03ac5a31b02) (w 0x2460a989330432 0x2cbc3b38ea51265 0x52c33a87b91362 0x43c1828ac5120e))) (q (q (w 0xba448d800110da 0x12642ad8890813b 0xa540bc89b11166 0x118429d81530122) (w 0xc140e48597013a 0x88c50c897b021e 0xc5c089af0bde 0xba448d800110da)) (q (w 0x36041f087cc8123 0x17bc04885430b46 0x26bc18280030392 0x28644bd810f1702) (w 0xba448d800110da 0x10bc2198aa48007 0x25ac048c5bf0182 0x164c4bd8dc71166))))) (q (q (q (q (w 0x246c0e485970006 0xe000886d05d2 0x24cc39b86691165 0x3ec43fb80b30fae) (w 0xc4c481c90b2e 0xba448d800110da 0x3a940b68194813b 0x2dbc00a80a30eca)) (q (w 0x237404e83051166 0xc4c481c9133a 0x4436897b021e 0xe04182e91236) (w 0x21b42768207135d 0x165c00180011b8e 0xd2479040038072 0x1f5c33a87890dbe))) (q (q (w 0x169a00ac5a713a2 0x28845ce409d85ba 0x7243c18787138e 0x18c749841c815f) (w 0x2bc79083490fb6 0xc4a481c90d5a 0x544d840af85b6 0x385c21f89d10cee)) (q (w 0x25240e48543015e 0x5e461940af8006 0x2f9449388850062 0x146c46682ff1492) (w 0x4342c78965039e 0x304a059c00b12c2 0x2c37282230f7a 0x36e15882e681af)))) (q (q (q (w 0xc7207bc00b0b29 0x191401c8dc70eaa 0x3f60058bd7081a 0x106a07fd0cd0095) (w 0x119c0b68505086a 0x682098c98d12de 0x23407682d9078a 0x119c68f88950072)) (q (w 0x139c4c689b70a9a 0xe2046c00b00a6 0x2c1ee80f10736 0x1d5408140f18b1e) (w 0x25bc01c81039a1a 0x407a0aac00b0a9a 0x218c32280390206 0x3c4005815509ce))) (q (q (w 0x4c4803410381fa 0x242c784e7011a 0x134c73d80f10212 0x23607e800b0206) (w 0x407c3aa89fb0515 0x21c443186450072 0x3f42c7800b011a 0x40e13b81b0811b)) (q (w 0x3f20aac5f901ad 0x1afa046c08d0272 0x1fc0e188951e0e 0x242c484e70212) (w 0x7042e0800b028a 0x3f426c8029011a 0xe4114886c80ff 0x2c03f88630c8a)))))) (q (q (q (q (q (w 0x153203fc0fd0b1e 0x1477c408d800a 0x6565c7808c8213 0x163c084802909ce) (w 0x1443641978016 0x163c0cb88630c8a 0x3b203fc07f01fa 0x3f65ba803902a6)) (q (w 0x65e4a184371145 0x3cc77c8b030071 0x1c8413f41998016 0x1f5c0b487890e6e) (w 0x33ea0cec0c1177e 0x2d445b41a186a2 0x32c20d6c94d12de 0x12f401c82230772))) (q (q (w 0x83c32887b10c5e 0x15d436e803c8363 0x1ff41a486df0ada 0x27443eb86750f12) (w 0xc3c0d8843f0182 0x228405a8926807b 0xf40908cfb06a2 0x18241a1403d861e)) (q (w 0x1fa436f852d025a 0x19d43c487fd0692 0x10fc06089d10fae 0xf418786e50362) (w 0xf600582e9035a 0x6c02087070e29 0x12ec25e80cd01f2 0x154c1c78135026e)))) (q (q (q (w 0xd743c487210f62 0x20544048c1713a2 0x334433b8cfb17ca 0x6b4187803d0242) (w 0xe6c5fe401b85d2 0x2aac01c803d9a1a 0x3dc005801b021a 0x355200dc07f0332)) (q (w 0x205425e86b70bea 0xe411b839f0f72 0x22b44cc810d061e 0x1fc0cc82a90036) (w 0x61421f820e8037 0x2712020cea5033a 0x28a066c94102a2 0x5b42e6855f1186))) (q (q (w 0x411c4e284f90a3a 0x50a051c4670f6a 0x288420880c1081e 0x244c4958ea50eca) (w 0x28e05188d5130a 0x247c45b809112dd 0x5643d087f281f3 0xf3c1ed887d1212)) (q (w 0x227c01c839b0726 0xbdc1828e45121e 0x6c02980f909a6 0x249a0a1c07f0016) (w 0x259c466890f0082 0x134c029807f016a 0x24449340418016 0x239c2f041519212))))) (q (q (q (q (w 0x21f422483fc8333 0x48473b80cf13a2 0x242c01c839b0332 0x168a0d8c00b121e) (w 0x288401080c10056 0x1d945c281690e3e 0xac410c8967119a 0x6c40488ef31d4a)) (q (w 0x3e4269804102a2 0x2c00d805301ee 0x1e1a020c14300fe 0x18bc2f6865100ae) (w 0x7440968eb880af 0x2ca0d8c00b0dca 0x6c40908cfb0692 0x3dc07c80b5121e))) (q (q (w 0x1fc005801b00a6 0xe6c0fc40b38286 0x242c32280391236 0xc20d8c00b121e) (w 0x76c0c486d90556 0x244466893d052a 0x10419880b30362 0x2c00d805300fe)) (q (w 0xc60a180f70a36 0x3a9421780130ec9 0x26b43c140139de6 0x10602b8f3b0242) (w 0x10445187d31cad 0x2aac01c80131142 0x50c018889f114e 0x134c029807f01f2)))) (q (q (q (w 0x4e00d800b01ee 0x3bcc158843b1709 0x334479d81268063 0x1cc439689c70efe) (w 0xe4018892d014a 0x24548578965060a 0x134c00988ad1332 0x2c03f801b00a6)) (q (w 0xe447880488027 0x42dc0258fe7215e 0x4e009801b8202 0xc3c12f40418112) (w 0x2f2468686268093 0x11a47c1405788d2 0x23a059c2370016 0xb6c3728469180a))) (q (q (w 0x2c07989a3057e 0x49e0d6897e811f 0x23e005808f1df1 0x11cc24884931b01) (w 0x12f4010825b0f5e 0x1ec40b481651eba 0x31ac1078b75037a 0x2334493819d087e)) (q (w 0x43405a804912ce 0x14c4093830f011e 0x2c020851b0552 0x23e174801300fe) (w 0x1a22024c0491159 0x1cc41dc89c7165a 0x4340b689bf14b2 0xc3c0058975115a)))))))) (q (q (q (q (q (w 0x260c17489431332 0x4c03f892d215e 0x25d40098049011e 0x23c4a189990016) (w 0x39c02b404985d2 0x23c02490af0072 0x12617490b70026 0x432202bc4691a85)) (q (w 0x1184858408f88d2 0x1d62d180750f9a 0xb942d180190675 0x1c843b387cd026e) (w 0x33143dc87b102d2 0x15a00cc7531786 0x373c2f040578dca 0x344c01c875508d2))) (q (q (w 0xee402b40b58016 0x63c2d14057860a 0x1c843e6813500ba 0x643dc87b10e6e) (w 0xc143a98bc3154a 0x8455e89068033 0x2f8c67287b102d2 0xf342078c6b13d2)) (q (w 0x176182819d087e 0x2f7a093c1751d91 0x12a47ef85df0fc6 0x54402e8f2b024e) (w 0x1b941dc8d43025a 0x6402b80750072 0x24428d8967119a 0x2d407c83050a62)))) (q (q (q (w 0x124029804109a6 0x15e03f80130016 0x1a6202ec1751d71 0x3f7c0bc8e6f06da) (w 0x350c01c805700ba 0x641dc812d00ea 0x2441828967119a 0x1b9429880f9016a)) (q (w 0x146c029801300fe 0x124005804109a6 0x427c6e78ed08083 0x10485784690072) (w 0x404009c00b0026 0xe43aa8ec88083 0x2c85b804b219a 0x4e02090af0026))) (q (q (w 0x163c00580f10211 0x26fc07e89368083 0x22dc3dc810d0e6e 0x228a024c98d0b5a) (w 0xaa47224057819a 0x248463d887c80bb 0x1d605d8913113e 0x263a02ec30f00b9)) (q (w 0x1ee440a8cf719a2 0x2d6656892a8123 0x15c1c585eb06a2 0xe479d82a880af) (w 0x2443c4873700ae 0x104024800900ba 0x2c03f80130b1e 0x3cec450405785d2))))) (q (q (q (q (w 0x20541a880390f12 0x228c86c8cd119f6 0xba402b810d1172 0x163c005804900ea) (w 0x1fc00980410012 0x15e009858f000a 0x89454280b50bd5 0x1cdc3b38ea50eba)) (q (w 0x12401c83050122 0x43c004858f0016 0x1fc009804100ae 0x106009858f000a) (w 0xa40c382e90191 0x22e2024c1c10026 0x32b202bc94f039a 0x1884658409180ba))) (q (q (w 0x20241dc803915a6 0x4cc66889e1016b 0x119c02b8091020a 0x2403f82e903e6) (w 0x4c2c7800b028a 0x24402b40cd8092 0x514004858f03e6 0x2c06684d30092)) (q (w 0xa406680c90026 0x10400281c10026 0x3be2020c0130b1e 0x2447e040498016) (w 0x2aaa02bc54d2136 0x15e02b8091821a 0x426c7e083051959 0x15c17484d300ea)))) (q (q (q (w 0x242c7800b0a9a 0x15e00980410092 0x15c009858f0119 0x19c2ea8fb480eb) (w 0x1b940968fc11e56 0x1c84d8aab0016 0x19e027858f0012 0x6147da81531139)) (q (w 0x83c01c85d51f52 0x3f042988f2b18d6 0x17403380bb2136 0x1d4004858f0052) (w 0x15c027807f0092 0x3caa027c0410026 0x15c0278531039a 0x10402480910082))) (w 0x9f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1053948425945301089),(1,128655813328993),(2,129207717544050),(3,123710024900743),(4,16980386015),(5,1827031),(6,139103255109665),(7,8264916056526562656289),(8,1139547609419554930),(9,1117015867856715801),(10,42041297796421577053251128640680681504),(11,8228234247457905778832),(12,11053721301619393815416615307103829986468274839574),(13,1008928922278305817),(14,436943330464079867606855939024829863378959),(19,15772016782),(20,15101321425),(21,25577393817150391245278141298661327990851740188678),(22,1414163272303001611),(23,284745856294081232413839851546),(24,156544512056350575145378800630730953269270),(25,74357239923035793500930205),(26,22747239873453061446689894781026884247078971523162),(27,8228234251308209422390),(28,174),(29,203543699298621527954084307097896719574600089744842766),(30,8670933585580805480478),(31,693282995252667918627511648273),(32,1117021915170668569),(33,136902150922385),(34,106113409425438),(35,837755299107913761),(36,15705301078),(37,123155772538913),(38,52174531574135881825911143057186021425),(39,1117015316020527129),(41,14362787926),(42,74962071772216086003818610),(44,708156714351824009264122552334),(47,1121520017173348512),(48,1139516819335487518),(49,16979959863),(50,14564114486),(52,8670834501990554017825),(53,981886983817388059),(55,123709890822174),(56,240186967199484584104573526038),(57,389298149470488493894053819065873750753298),(58,1117015313335910425),(59,284745856257174233466464870422),(60,16711958742),(61,15839428753),(63,14966521945),(65,215),(66,12214255649),(67,1121513968382615667),(68,123160269373554),(71,139103993282674),(73,9298280532616628273267),(77,105563586183201),(78,1585324799705153568),(81,1373279148574574851845795863720805445308424411847330045974),(82,708172733763010338040922243103),(85,999917328266477718),(86,1116976275706552375),(87,4746383463504526401794694638403639),(89,1058468520260919410),(90,13909669272779900993607),(92,10588976087196347531296),(93,123707273224246),(94,19647258430245742634549270),(95,1008900885806546977),(96,12986944724889504055321),(97,1053965468576260127),(98,981890281547448353),(99,4766908530817115286564888622915607),(100,9150521915397517869208),(101,1013430877135962272),(103,309521584070576445756839034909),(104,7626485627222399406598216510439458),(105,37783174906860529969782809),(106,67103352950437845417410695),(107,1053969871254839411),(108,916177787583101432530488442964),(109,11437499272096353927190),(110,8264983614363827183646),(111,217903744039531901117022855190),(112,62478746290120709115673485226734583862),(114,299616552598978336931411582998),(115,139103993290866),(116,702620372251713567),(118,9150643509288452178040),(120,123710024343638),(121,14362820694),(122,10884029392041627942946),(123,15034212570),(127,1008912431014150177),(128,6509830169),(129,148570638178068547569256185878),(131,1693472765024043064),(137,58492968948332319092419315865548873750),(141,1008911882129981473),(143,1135030264285593633),(144,138553432170620),(145,14631149598),(146,864771399314047009),(148,299607786041985620508739362830),(149,1135043453391888462),(150,16510533801),(151,16980484126),(152,41210489731766357379974837376227991574),(156,16711950559),(158,8301872602766084071478),(159,1053962170041901149),(160,1013409982253522998),(162,14362001441),(163,1445724207648178236),(164,16712106199),(165,37783396492984790827851801),(166,576945347090337350419834077318),(167,86749098369333628722675744),(170,1121524965177024627),(175,37783396492986988307603485),(177,11438305414780385902632),(179,1135044011805311091),(183,222846737750257574251306500102),(187,8080462120541505069195),(191,986406530055766216),(192,2620641128259040433529008289723731244447162390),(193,623988277804297944960393756820),(194,3383607),(197,114852565094406978030247963),(198,8301904116418267545624),(200,126034796857414182844719159),(201,123709487816849),(202,1013429776885416050),(203,614089292142457112030073479232),(204,9334921796091948982326),(205,1349350269887736214376938461898709597021224982),(208,309521584070535900715809177632),(209,11745239175),(210,9187442436138891337900),(211,1139547609620652146),(212,11409694859),(213,1368199),(215,8301904116411758010391),(218,74357129233564152391475347),(227,1004408280489803840),(232,139102919172151),(233,1112517757935296601),(235,15975398314778928021559),(236,12282355727),(238,36574286156377732552253472),(239,14942407690241203429452),(240,407816917995091807299648025379150754333373432673884357343122643214346),(241,83572547919905),(242,8296436495377361965758123587502114),(243,15772410025),(244,623959260079304414858322509841),(252,1058452027854938280),(256,963203790936997240536834424849),(260,23757406307),(261,91819019944070),(262,94018043199622),(264,124804368777350),(267,14905419600110310195234),(268,299616248301339463385859964953),(269,95117554827398),(271,32038157726939636452900870),(272,128657894408225),(273,15705333875),(275,161630893957126),(277,96218610016391),(279,1013431426622922867),(280,1121518917124546729),(286,105563317993505),(291,1823976541990764550),(293,14967029929),(295,1058470169931014317),(296,1121525514328416370),(298,15939103901042480971832),(299,100616656593041),(301,1841990940500246534),(305,41209962542639362228328426992484737050),(306,1013432524591038578),(310,1012721393541430119660534218762),(311,67405694955190008620982387),(313,5030616993865876554747850454548614),(314,1013430876128878737),(320,6936818041063652671630),(323,1805998431794724936),(325,123710024810664),(326,105563317452833),(327,5111781294601472406989464989786182),(329,8043618185727237677083),(331,96218407854095),(336,129207515865261),(339,30225506907821285801525282),(340,1499200),(343,1824012830304206920),(346,1747451636638908488),(347,710606902247952746125117874198),(348,1837523629186318408),(349,299616248522722925113529073690),(350,309521584070553912365539541018),(351,102816619585650),(352,100617327632498),(353,29319845736435318991872026),(354,129207314866290),(355,102266796662899),(356,37783175050993312446734415),(357,1751918947952836614),(358,1769933346462318598),(359,15089702383366206349318),(360,129206173663400),(367,864793393506025505),(368,129362183930170934248792090),(372,1581239),(373,819734300642762767),(374,27808651527870649867649046),(375,1116976276981882910),(376,4021867635813772754988),(377,11584848044704326213661),(378,4766915968734585979564082393727114),(381,123617129618052973334986786),(385,123709957578905),(387,129758144094378),(389,14942425704640249831496),(390,11806461178465904492561),(392,2028466290842674116885172300431366),(394,86747548518508491603918870),(395,15053106169082507141192),(396,52896887902251792209158279),(399,136901480013977),(401,136904969822383),(405,5030498142552763128111198561034272),(406,583966414772609378673503750622413647503383),(414,103366643802142),(415,1116971880478400527),(425,11585073224685896048666),(429,1117015865776078881),(431,14351814606019314769930),(437,1053948428227567776),(439,8228211727811776675955),(440,517249969361716922252418954640481151582236),(442,554663031953063579293235757111),(444,38884340917427581238689006064270499872),(447,968391028141899890),(448,1116995523670302840),(451,14351832620417824284678),(452,11806479192865622130736),(461,117659489607795),(463,15975668589028874379286),(464,23575307942155871548686342),(466,9076784491345179459782),(468,2535548817784198423395765091368994),(469,14315123814493904920648),(471,8302034720257773543454),(474,1121520566325100658),(475,14228750536),(483,14362001467),(485,1135044010463379571),(495,981886975428763675),(497,9298280544710786883699),(498,16711958694),(499,579412155650027063224675123222),(500,129207180558450),(502,139103322177696),(504,2040013),(505,537320987417808517285672173590),(506,16711516328),(507,1139527816330846322),(510,869287097595772944),(513,1058463571317407858),(514,1117021365481447511),(516,1008925627905638600),(521,999904680056463391),(526,6490995069910369124448569723273248),(527,8228211730010799915123),(528,31905163512812197951481212663652155414),(531,1121519467081941136),(533,9335169523211935883379),(534,12282150969),(536,7626953570371634206016490975977494),(545,30226244885683269355757574),(552,139103322202272),(553,9298276029017134923869),(564,15772442738),(567,7505328435577908255056601729613842),(568,7932964726946336424000),(572,1135035759427559515),(579,579423041886100378984556101747),(580,9298280538107340922913),(581,842271545871089778),(582,1135035759427330109),(591,869290946961080462),(595,136903560462488),(596,9298276034515633184920),(600,124808731189362),(602,1135012671697158205),(608,1392655),(611,1761394),(615,299610809352780439751368302624),(617,117659959230487),(622,129758144053415),(633,123709823836320),(634,136903762043084),(640,119311441690777),(646,134705409843314),(649,837753100084658209),(651,614086269754220192650973413528),(652,106390084357094681826557981),(655,16980467944),(664,933918),(668,67103500542408130997485714),(672,130872676851656352961331255),(678,16644915320),(688,1794263),(691,136904298946720),(692,106114617417881),(695,66196547657538609962229900),(696,1139547059865100403),(699,7626810007714493832351594782195768),(700,139103053766856),(701,104576326557677776622018591),(704,96218744414354),(705,123709622419609),(707,9298276035064046960754),(717,13652184952592550150194),(718,139103993274572),(725,2023538),(728,121510733349021),(730,1013431975707672733),(731,127555094290574),(735,106690950599804599530684447),(737,136903761952921),(739,76171514222283411542409331),(740,64684246315537051739750414),(744,206716307021912),(745,1017928977057505394),(746,309512515282083774287235506198),(747,129207784521896),(752,100067102228534),(756,74357276834540539056701554),(758,96723400680084068257685536),(759,1818738),(763,197919140020264),(769,129207717585071),(770,139103053611165),(772,12013895848),(774,7674624745370176069774),(779,986406529988247702),(788,777502511240898437642916806682),(790,1639370194860736556),(794,9335110967619747274927),(795,849264650346164774728439889952),(796,124259915260087),(797,15571099860),(800,139101979648157),(803,27112849486),(811,309521584070553915114050027549),(814,11544125608),(815,14899667058),(818,8191340768109532520602),(822,9335169523761758765171),(825,1108009767241400434),(830,1139512972722692265),(831,139104597401693),(834,104581381537580950206963790),(837,477879613958434222971333853206),(838,7121280974352293273658),(839,16980467881),(841,1139540462795399282),(842,138554908500083),(843,138555110105300),(853,86446239720617418101612566),(860,123709890977992),(863,123709890822301),(865,138555177124011),(868,136905708290262),(878,14228791441),(885,13651153631026661179442),(887,16980467913),(888,14315123789751604543522),(895,3514655),(896,3547451),(897,10551893412126692392977),(903,3481873),(908,123709756276889),(910,3449113),(911,3514649),(913,12550774955),(916,123709957996704),(918,3383583),(922,9150593972441799458873),(923,3547423),(924,14499591230488700059682),(925,15772016813),(929,1058473470143823986),(930,1008889883777048600),(938,129206978994345),(940,859166961513258265664530341919),(941,135255098466470),(943,36574286156372784414244886),(945,3449143),(947,3547447),(952,3383611),(953,36574286205931623916429337),(957,1058467422225785007),(964,3547457),(969,4503237210804313755287719671758870),(972,37781108803955435071840270),(975,9335169523210190692467),(977,3383631),(979,3481935),(980,1135044010127720563),(981,3187027),(984,3383639),(987,3514711),(989,80273610948638),(990,1843401),(992,9076779986643154436210),(993,3514715),(995,606662256222175263997708968090),(1001,1008912432088178718),(1002,702641815480746012),(1004,1013430325567782945),(1005,128654404550762),(1011,309512515282083774287235506190),(1015,1139539913442304161),(1016,3579064710499651502097),(1018,9150422813659485626426),(1020,3416435),(1021,3449203),(1026,74356833900988295619420275),(1029,19647221500728248306376718),(1032,106115489833105),(1035,30225064172449968842620944),(1036,1013430323420307610),(1038,284752808613717738307371589654),(1039,217903744039531901117022855194),(1048,1058452027854938272),(1049,1053944579668435116),(1055,11544101031),(1056,1013393482733314071),(1059,9150287688076464742427),(1067,94569275523096),(1068,9150404799260976144438),(1077,16711925874),(1084,11806208973589243494429),(1085,864776895596863519),(1091,1139538264107679943),(1095,106696854220017049692463160),(1097,215426352729881618392866275342),(1101,1135044008248418419),(1120,819735405792378934),(1122,837749804301860922),(1124,864771402066083904),(1127,869290946088640665),(1131,846779546498056307),(1133,1008886590141939808),(1135,9003029044094077157490),(1141,138550009200764),(1143,15772115115),(1144,129207582974121),(1148,8302034751047320739985),(1150,76473708734156024967446643),(1151,13288988841),(1152,10551803340134145040398),(1176,102266125484090),(1178,1139547060267753587),(1183,842273747041992818),(1206,76171514168218223499157618),(1209,136904298569842),(1211,842273745968218226),(1214,9334894774494520754291),(1221,1139547609687761010),(1235,15101255794),(1237,97024930938033243708383254),(1246,2398346975798534291481),(1249,19647110820264355939172366),(1250,299616249482075199291347124249),(1251,3449209),(1254,26599578134303431016497166),(1255,3088737),(1256,36574286124865180886564896),(1260,13909362977973501091862),(1264,309521584070549424160954171448),(1265,1058448728514674830),(1267,86441553801713007995387935),(1270,10551947470165694996494),(1275,11437526296992653131814),(1281,309514328670813196232205615135),(1282,8154325639884241059904),(1288,37783396492986989851140125),(1289,19647258394216945615552526),(1291,3121505),(1292,1818839),(1296,3514721),(1297,2892097),(1299,1013431976446206112),(1301,37782916774043986778521632),(1302,4503237210805494513561964932472890),(1304,29319845736440270149648410),(1306,3416379),(1309,1134987379708313724),(1313,12282355882),(1314,29319845722916825407553568),(1316,309519768837001462063827255318),(1319,999917878961684615),(1320,1932097572362125344),(1322,3449175),(1324,26599578080260235488083990),(1326,10588822942266880737311),(1331,100617260753046),(1333,9150593984536427307062),(1335,3416445),(1337,11409776786),(1347,7870367244415686452791706793541649),(1349,16979959965),(1353,3416411),(1356,12765664863547799822362),(1359,135253219205289),(1360,123708011643033),(1361,16980467920),(1365,1916958),(1368,12765709898993713274909),(1370,19647110820264355939139598),(1373,124807523049625),(1374,2028471242300489109506482273075206),(1376,12617969311018801094687),(1381,129206173802669),(1385,3383667),(1386,1116998273120780461),(1387,37783211921949166198521888),(1389,3039543),(1393,135255769555110),(1394,16712032429),(1396,11806208973589243486237),(1397,67133518578307852735235195221399896098),(1398,13872496542762679066649),(1399,1135043453391888414),(1401,9150639008432972570679),(1402,4464580488031405129753),(1405,14020088512500852293692),(1407,129207784136843),(1408,129757406134416),(1412,106114214789273),(1416,139104597401820),(1417,864791192133902366),(1422,11585073225236054728730),(1426,124259176734895),(1432,1396207697464320022),(1444,13872496542762007986201),(1445,135805323829418),(1446,114362162716832),(1448,1013431976446238880),(1460,1139544861244612796),(1469,309504657042854804172140847118),(1472,2040030),(1473,8634076146574324023500),(1474,16926990841650492131688462),(1476,36574286084320138514333728),(1478,126035128903319903525101618),(1479,2040016),(1496,9150593984535756865625),(1499,123158188392481),(1500,16926990841650492131721238),(1501,114852565094406981989965883),(1503,29319698112917294823981078),(1505,26599578080272879938953242),(1509,12987052816778052313120),(1512,1117015863091470423),(1515,1117015867252736089),(1518,1589839395724034140),(1519,1053944579131539622),(1521,10551929453568162258970),(1529,1704137),(1534,11544100894),(1536,32040223802813787805122570),(1540,15839338641),(1545,1108013066850320584),(1547,36574286124867380446691360),(1549,1860034480363323414),(1553,36574286156395326617550880),(1556,11437373169657520209951),(1564,1013431976244936864),(1565,16980582593),(1570,16712106200),(1572,136904366014664),(1573,1108013066850345174),(1575,981890282352754721),(1576,37781108803955435071840278),(1579,1108013066850001065),(1580,1409192),(1584,842269349196734603),(1588,139102986281117),(1592,12953550881),(1595,2039889),(1604,96218677207186),(1612,1818807),(1614,3874140543242767532066),(1618,11806479192865622130720),(1620,11806479192865622065184),(1627,11745444009),(1630,1013430877135978650),(1637,1933393),(1642,75260244393928839265738784),(1645,15168364745),(1650,10551929453568162258958),(1655,12987052816778589241376),(1656,34760233285634986286137366),(1657,15772262545),(1658,136903694557337),(1659,12618090910408166268950),(1661,309521584070535900715876286496),(1662,8265145765399077544083),(1664,9150449853955188408377),(1670,129204898619565),(1673,15704965174),(1675,1116992773347090489),(1681,11806479223652350337056),(1689,869296444452053046),(1694,96218408689799),(1697,609134810942670958924904456214),(1698,1008921229120831632),(1709,11437499272096421175334),(1713,102265051004955),(1714,12987070831177165439005),(1718,26296202859679909463449614),(1719,102265051635847),(1725,105564660367424),(1726,9076622340865188372615),(1729,138554170474668),(1730,102816283992218),(1732,1108009767509737606),(1736,1400667868462891030),(1739,1139539913509036205),(1741,1135026963334570077),(1744,8264979100320718872634),(1748,8670987648018593210506),(1754,15571099793),(1755,8634085152670979055647),(1759,12349530287),(1767,129207784300717),(1768,8670969634721742692491),(1770,130303873360038),(1783,106115422871725),(1787,11745411211),(1796,1121502422503882782),(1798,15771516958),(1802,10552181678238582693913),(1803,1704105),(1807,129205167079578),(1808,106114214731921),(1813,1134986279256858705),(1815,106114483200153),(1817,32947139713105627036581922),(1826,1116998272919207993),(1827,12802603403636021887036),(1830,114852565094406981922807837),(1831,136350985945208),(1836,129204361732262),(1847,15235121320),(1849,9150566931049000927325),(1857,12953518113),(1859,986391134476779675),(1862,15571108023),(1864,1004371442621726749),(1866,101167352135855),(1874,11437499272096421175318),(1888,11544100999),(1889,11544101011),(1892,11745460392),(1894,963853886832238615),(1896,123156846411872),(1899,27506087995559712257204238),(1908,94911671576630870917136428),(1909,1134986279256711183),(1910,197919140159528),(1914,130304410247341),(1915,36574249186331140179812377),(1921,129207314784426),(1923,1646737),(1928,12765583798204147130397),(1934,66496823744058005826723980),(1936,11806461178467179749408),(1938,9150404801458388541468),(1941,15705047104),(1942,12617964804669589348383),(1946,9076816015440911655046),(1949,96722736381154319414001696),(1950,1392806),(1953,26296202859679909463449626),(1954,120409073991835),(1957,12986944725439192760335),(1959,16711655597),(1960,3579060206902842753046),(1962,12987052816778924843040),(1964,104576695600647841765384221),(1965,1116998272918601785),(1967,105563586428961),(1968,102816082665614),(1970,128653061644312),(1971,15704719384),(1987,8043744286519219970071),(1997,94569275555868),(1999,138554170474685),(2003,7084207325725359611937),(2005,127556302250144),(2010,15704997946),(2016,16913350780),(2018,106115221364881),(2019,123155772473377),(2024,9150566947541339070491),(2025,106394622395774242019573792),(2026,9298275989428407902297),(2029,9150593984536695742522),(2031,1134992874514653262),(2037,284753715345052498618726211606),(2044,75263971203753460492591283),(2047,11585046203638290464813),(2048,5608458783280471924752),(2050,1058470169796796589),(2052,8043618171438351753274),(2053,119857236893723),(2067,9187496480983284629656),(2071,9298167937122211668057),(2075,12349530262),(2080,1540340479806816278),(2081,119859250315291),(2088,123158187851809),(2090,7674633752569162375303),(2091,1392782),(2097,986391134678147211),(2101,684613669787197518),(2103,309521584070553915114385768480),(2109,1053956674497667238),(2111,136901748449453),(2115,2398324455051618361358),(2118,1053965470992777249),(2125,15705260122),(2127,124259176669353),(2128,9866182799),(2129,1008926176184057889),(2131,8117553796212875288733),(2134,123158188490785),(2135,15705309280),(2139,123158188458017),(2145,869298644482121896),(2147,1116998272918429726),(2148,139103993348314),(2150,106114483200033),(2151,96718677800160054364004384),(2152,127556973445291)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452349 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bd412a8225073d 0xc1401c84a90bea 0x12403a80091a26 0xba4269807f0082) (w 0x126009800b009e 0x2aac02481c10191 0xa4020804f05d2 0x3a5468b40138026)) (q (w 0x1bac35a82ab05ee 0x1ec401c87f91012 0x119c67b86770f66 0x1064338871000a) (w 0xbdc4f080b50d69 0x1fc2338677206e 0x21cc005886510e2 0x41426980050026))) (q (q (w 0x3dc00488730082 0x2c432807f10ce 0x6f2020c01310be 0x1fc15b803903b2) (w 0x1d14434800b10ca 0x3d2c0de40498026 0x12ea027c2b70b7e 0x271c3b18a550862)) (q (w 0x13c024885a80af 0x214c005886500fe 0x163c3a2886910c6 0x126009885f0082) (w 0x2c2698105206d 0x174347832e80bb 0x1e2479d405d8092 0xd4440a803910ba)))) (q (q (q (w 0x19dc2168cfb0d6a 0x4c3a2887100fe 0x19c059803880cf 0x414269805d0242) (w 0x2c020858f0092 0x2942020c01310be 0x17b43288787087e 0x17600480f68093)) (q (w 0x39c3cf868f10ad 0x176009804100ba 0x2a4c0648ab10319 0x142338cf70f66) (w 0x214c26985950052 0xba4005886500fe 0x17443388730082 0x7c441440678026))) (q (q (w 0x10fc22488510192 0x21c42df85a70a32 0x1d642982e910b6 0x12c86681e710ad) (w 0x21cc2c7886900ea 0x4c005886500ba 0x218c020806700fe 0x218c0098f650026)) (q (w 0x3fe41db40138026 0x4c00584a68083 0x11a462582508097 0x17600586e50c02) (w 0x19e0148b8f0025 0x11844e6407581ee 0x236598839e80ff 0x246005823106dd))))) (q (q (q (q (w 0x2441cd83290095 0x2ce01c800b0026 0xd205ad07f07e9 0xfa41da86730082) (w 0x11a42eb83fb0a66 0x146c35686e500ba 0x1b0c52140358b1e 0xfd40d3804b0652)) (q (w 0x2c3728035025a 0x2cc03a80390026 0x12e005824a8083 0x30ec5c783e3010d) (w 0xfd402ec00b0dca 0x1d602080130096 0x1f5c2db87371c29 0x42bc68980c10072))) (q (q (w 0x2e3c364843f08d2 0x2c02986e50bf2 0x1d4298804b07ea 0x21e02082e90026) (w 0x4c44d805d0515 0x65402080870012 0x1ab4043858f0052 0x4c09c801b0026)) (q (w 0x10603a80888037 0x191443680350071 0x1d402088630026 0xc8c43640418036) (w 0x4c43186450072 0x4e033801b0082 0x5ec0be82390415 0x6e1c080ed13c6)))) (q (q (q (w 0x10613484c10379 0x17611382470e91 0x19e00586e50d91 0x33d40338ae51cdd) (w 0xe1402640758026 0x9bc4028bfc809b 0x4c00586e5046e 0x9bc6868930810f)) (q (w 0xe400585951f6a 0x138400d40898026 0x107c044401b880a 0x22601c82370016) (w 0x2c198826f06dd 0xe404480b38026 0x2a1a044c00b0b2a 0x91c1658217069a))) (q (q (w 0x1cdc18681bd022e 0x5940b487d70f12 0x20d422487f10b4e 0x243c45f891705d6) (w 0xe6c39d85e08183 0x2c04480391a26 0x249c02789228193 0xa02066c1191fb6)) (q (w 0xe6c1a481530116 0x1cc41c581b9037a 0x25bc7ad80570f06 0x2c0298119009e) (w 0x295421784bc81db 0x1042df873119de 0x3b44a6893d1e56 0x4642ca80390036)))))) (q (q (q (q (q (w 0x2c04480530192 0xe6c0c08bb081db 0xac408c8039080a 0x22402980ed019a) (w 0xe8207cc0c90016 0x5a41c78cef0152 0x1e0c3e8802102ca 0x172402b881d1772)) (q (w 0x13c466896f1eb6 0x2a615880530232 0x3f62df80df19dd 0x3e4054894d127a) (w 0x32408c80ed019a 0x3b6005808900a6 0x17b2020c14f0081 0x3a9409081850efe))) (q (q (w 0x42bc020892d1492 0x3b44cc89430e6a 0x22402980c90232 0x10600585950072) (w 0x46403884d900e9 0x24247da89271246 0x344a038c00b00a6 0x88c033408980ea)) (q (w 0x429a064c07500cf 0x359425d888508c2 0x1cb40908a550f9a 0x18d43bd83fb0e62) (w 0x88c62440a5814a 0x19402785c3014a 0x4c06484d90a22 0x322052c00b00a6)))) (q (q (q (w 0x9a478140ed80ca 0x3240528f2b0b86 0x14c03880ed0232 0x1c6009800b0122) (w 0x2c2ca80b30071 0x33d40c083f48123 0x2c1e381190026 0x19c03880a58562)) (q (w 0x222059c4d90112 0x31dc2d3408980ca 0xf1c05980890b7e 0x19a044c00b00e2) (w 0x2c2044067814a 0x19c00985090a22 0x244044890f0072 0x2c2ca803900e2))) (q (q (w 0x142420440678082 0x42bc038c0750a22 0x2c009804100ce 0x19e6868bfc8083) (w 0x3d5433a867f15dd 0x1e1c4e38a210d6a 0x19c8638f3b0f06 0x22a445b84e11146)) (q (w 0x2c01e40678016 0x2aac0978048807b 0x12600588a909c2 0x2bbc09083511711) (w 0xf4863889f0092 0x22dc27080671142 0xe6c4548aab1146 0x2aac45680710016))))) (q (q (q (q (w 0xe400585950082 0x56c176403d8026 0x186430f83068083 0x15bc0408ec88093) (w 0x2324033c3b702e6 0x3c1c0bb81a319e6 0x4c01c81d50736 0x42b400585950382)) (q (w 0x236a038c03d176e 0x5dc0d18cf300ce 0x1654038839b1e0e 0x2c0e080130072) (w 0x88401e8bb7215a 0x13846a14067807a 0x3bc1ad90c7020a 0x2041638049034a))) (q (q (w 0x5cc23d856f0a7e 0x16c43dd83b701f6 0x2140d18cf30792 0x16540438f0702ee) (w 0x2c0a281c10dca 0x3744568bb7215a 0xe403388a3007a 0xf60338aab0026)) (q (w 0x24e2024c11901b5 0x24ac4938fdb0592 0x4647f5406781e6 0x1d6111863880e3) (w 0x2ec4898f5910f9 0x33cc35f8274810f 0xf2044c0131e0e 0x1d54145409181e2)))) (q (q (q (w 0x2ce301803c814b 0x46402040c98072 0x10648f88951ce6 0x164043843b1e59) (w 0x1ffc39b87b70f86 0x10433b865b1002 0x1c443e405988ce 0x153c2a8900903be)) (q (w 0x21c7238a98810f 0x12d42e582090fba 0x119c020805900d6 0x46409889368083) (w 0x1b940038f3480b3 0x89420f40078016 0xc04524875f1f6a 0x17d40038d130232))) (q (q (w 0x153401c80d70cee 0x88c0aa8fc11e56 0xf4004800b0192 0x2ec43e40078122) (w 0x21e1a88a110576 0x1d601e80c900e9 0x8943d890410be5 0x17d4359875f1012)) (q (w 0x153406b86770602 0x88c0aa8fc11e56 0x2437280390166 0x1d40428119007a) (w 0x260488467000e 0x313c06280892135 0xf42c780070012 0x2aac0528038800f))))))) (q (q (q (q (q (q (w 0xf42c780070246 0x98418340078016 0x7dc1cb8ec90522 0x28c2004c8f10026) (w 0x245453581991b36 0x1c174805308ce 0x3684176403d8016 0x119c01e81190d16)) (q (w 0x2c00382e900a6 0x1a2c495403d80d6 0x1ac01e89131f0e 0x23c400481f9002e) (w 0x4c00585690646 0x362201ec00705d2 0x2c2403acec1107e 0x1b9471781ed1576))) (q (q (w 0x3f1a044c0130016 0x2600985690012 0x3f1c7178ec3001d 0x3e00981c11612) (w 0x2600380090079 0x2c240148b4d1d91 0x1c01ec01303f6 0x97446b40098012)) (q (w 0x24600382e906ce 0x169c677832b14d5 0x17d45a6888f087e 0x10c17b8c131d92) (w 0x5c7e28f0703ee 0xba402980130dca 0x1c04490af0446 0x3b22052c00b0736)))) (q (q (q (w 0x2c1cd80a50122 0x2c37280748123 0x2404880f680eb 0x24404480c28123) (w 0x1c01e8009000e 0x1f0c17040098072 0x21d4233900b1e22 0x22ac44f80451142)) (q (w 0x1c1748053115a 0x4c01c80090016 0x13847488c168123 0x22dc57782f71172) (w 0x7dc021839900c2 0x22b40228875002e 0x1c17480530122 0x24600980090016))) (q (q (w 0x2bec6658a170b41 0x22e414884e11d22 0x1841a48ec9116e 0x21d40078c710086) (w 0x70458488ad008a 0x1c17480530122 0x4c01c80090016 0x2443e9833c8123)) (q (w 0xf400480070072 0x24da003c039000e 0x232004c90906ea 0x9455e408d8ece) (w 0x2b0417285a7079a 0x5a40c28a21097a 0x1dfc3c386370aae 0xd4486784cf017a))))) (q (q (q (q (w 0x170c00840918602 0x4c4c586410c0a 0x12342674011800e 0x296795854d1a26) (w 0x1c2348dcf00e9 0xb0453340b38072 0x37dc521821b04e6 0x1c6df8d3d1066)) (q (w 0x1a4c03d40c3846e 0x1ee07b80070c7a 0x29408c804f1fbd 0x26c29884051a26) (w 0x2c0798007038e 0xe403d8ec8814b 0x3267378074818b 0x2cc06180c50149))) (q (q (w 0x3dc00980170072 0x1c03d896c814b 0x1ee0098039063e 0xe406480a5006a) (w 0x3dc0038013002e 0x8ac2018bde814b 0x1c005821d045a 0x2cc85740c58072)) (q (w 0x4c00b80c5014a 0x30448f40a581ee 0x3cc485890914d6 0x14ac3e386968167) (w 0x93c6cb86230a6e 0x175c1308b2511be 0xe4003800b08d2 0x2132060c0f70192)))) (q (q (q (w 0x31649b88b716f6 0x54c062888f19dd 0x35f415584b10a7e 0x10fc6a281210142) (w 0x2a2c6fb85730bea 0x19343288ae305ee 0x3cc0038dbf1602 0x3dc0058b250552)) (q (w 0xa7c04586e51dea 0x2edc0098039046e 0x30406480390186 0x15d463440c3814a) (w 0x10fc5f940d781ee 0x36e2a185b10b4a 0x13c4b388cd0121 0x15346898fb50232))) (q (q (w 0x13e29884051e56 0x13a06ec1731e39 0x48400580f3000e 0x16c406e404f81ee) (w 0x2040bb8f071f4e 0x13c0e08bb70632 0x29407b80130072 0x30406480c301ae)) (q (w 0x29406090af014a 0x150c5ee80da809f 0x1434050806d0a7e 0x311464482390cea) (w 0x1b0c850862b1baa 0x17e42db864d084e 0xe400586e50d92 0x1c24480f70242)))))) (q (q (q (q (q (w 0x1c01c80350022 0x13c07b80c9014a 0x1c01c803500f6 0x42bc07b804f0192) (w 0xe4003804f006a 0x19ca008c04b01ee 0x39bc30482d10a66 0x14c201ac0070dca)) (q (w 0x31c487404f800e 0x1384048407b8232 0x174c29a893e8123 0x2860038211041a) (w 0x28408e8cfd12ed 0x1b9415f90631afa 0x4c01c80070016 0x401401a40a181ee))) (q (q (w 0x1c795846903ce 0xd600880f70072 0x11a40f3900500e9 0x95203ac039000e) (w 0xc0404687d7013a 0xd4689854d0232 0x14c07b80390036 0x4403a80a10016)) (q (w 0x112405c87028037 0x23648f8835006b 0x13a04ec0f502c5 0x4403a90af0036) (w 0x3a1c2458d848037 0x9746308f61013e 0x13e07b8039000e 0x6c01c804b0169)))) (q (q (q (w 0x4b4064401b8022 0x2edc027800b0dca 0x3392008c0110036 0x894298801b94ba) (w 0xa240458299006e 0xe6476482f7093e 0x5c71081f7072e 0x3dc0098039000e)) (q (w 0x44174800b00a6 0x37bc0968ec8802f 0xe404486e5002e 0x14c200bc0110016) (w 0x154857800101d2 0x10c0448399017e 0x5c0e0800f1612 0x1c00980f70022))) (q (q (w 0x401e80388003 0x194431f87c0801f 0x4b435f85c10b06 0x7bc01486e517e6) (w 0x163c00782650026 0x600580070002 0x197a003c5d11349 0x464c400b8002)) (q (w 0x466348e6e801f 0x2c72009c68f2192 0x253448f89b706a2 0xa61818840802f) (w 0x3ca01bc0010bdd 0x219a01ec9e7134e 0x250462781cd0606 0x114c16140438002))))) (q (q (q (q (w 0x1a3c498404b9332 0x13e322893300c6 0x5ac27584e903c1 0xb0c60b835d06c2) (w 0x24e433b854915ae 0x24dc4848d01009e 0x24b449788c31246 0x1a3c0318e4e809f)) (q (w 0x21f202ac54d123e 0x152c0088f9b00c6 0x39ba008c2c30a86 0x4448a807580c6) (w 0x460b690c90d1e 0xd7c23080971dad 0x74c18883ab09a2 0x45407984d909d6))) (q (q (w 0x3d0c05781050222 0xac418085451772 0x23744ce8d130586 0x5b43228011215e) (w 0x1a3c6bd40118002 0x242c79580630113 0x3c02780550022 0x356c120809c8023)) (q (w 0xcb43c38765071e 0xaec5dc834d0696 0x26a449082b10602 0x5b4161854911d2) (w 0x27e1a882ba813b 0x5b404e899b122a 0x2862a482c2813b 0x274052c943129e)))) (q (q (q (w 0x13c0b680110096 0x201432e4011801e 0x1aa411b82570532 0x149c21c8892809f) (w 0x13c04281190eb2 0x46c1ad846702da 0x20c0a28413216e 0x4600080390022)) (q (w 0x1d6864868f00e9 0x1acc35a87e11dd9 0xa8c15289c70e72 0x421c55a8731055a) (w 0x64c41b80950e06 0x2174420877301e6 0x4461892f0606 0x21fc8048656813b))) (q (q (w 0x1d449c8677013a 0x24dc49989091a02 0x3c00886451246 0x153403a891e813b) (w 0x1b42ef829a815f 0xa24565851f0802 0xfb43f786e10bc2 0x1a3c49a859d00ea)) (q (w 0x21b2036c62f2192 0x2bcc10c83790606 0x1914057806d1a26 0x1492036c0010072) (w 0xc0c4f68e730872 0x1de443886ff0f86 0x247c4db801701a6 0x2be000816d129a)))))))) (q (q (q (q (q (q (q (w 0x11b4412873700e5 0x21f402080871c9a 0xc0405d88bf1242 0x1060b68645061e) (w 0x248443e801d0fcd 0x12d415d838b117e 0xa45dc407382da 0x10403980bb0562)) (q (w 0x4057816d0c8a 0x217c18188808053 0x242c4a7821902be 0x5b403680af0052) (w 0x4008800f013a 0x10622e87288053 0x4401481c10826 0x33407940118002))) (q (q (w 0x24242638029925a 0xdfa036c0110016 0x2f4079886d020a 0x541a4840509da) (w 0x385c443843f07ee 0x4fc3ed85fd153e 0x344c1618af30a86 0x1546db90af1e56)) (q (w 0x16ac01c8645011e 0x1b40b680110016 0x24540508920802b 0x66c263902e80ab) (w 0x3ca039c9a91336 0x27608c8087898e 0x5b404e85d500e5 0x12c02a80a50602)))) (q (q (q (w 0x2c036816d002a 0x1cb401e40158022 0x18ea01ecae90efe 0x26f42fe834907ee) (w 0x2244181886d0fb6 0x3ed40b68063007a 0xc0c448403d8002 0x17543f38841003a)) (q (w 0xf47e0841d06a2 0x23746898af302da 0x540028f2b1f6a 0x400886450016) (w 0x1d6c62b883e802b 0x11a46e785ab0bf6 0x1d0c2fe87c0803b 0x42342348dcf003a))) (q (q (w 0xeda00ec0830b56 0x16d422e87bd1872 0x704209809b003a 0xe43228011002a) (w 0x1d448940118002 0xb3c18b8370802b 0xf5424a8a6f07be 0x2b5c3c081150576)) (q (w 0x29241a881dd1712 0x544c78677219e 0x235400789130602 0x564c6892b130a) (w 0x21a00ec0432145 0x2c489809d0122 0x140478983131e 0x426c4c6801d002a))))) (q (q (q (q (w 0x23544c2892b1282 0x433c4b840058022 0x24f4493896f121e 0x4600086e68017) (w 0x249c82182630071 0x42f7800f000a 0x4144181887a802b 0x1400a8001051a)) (q (w 0x1cbc3578190800b 0x5603889e71e86 0x7622085570b49 0x204306856f0db9) (w 0xb3c18b403d83d6 0x20bc42281b91796 0x2543968a210b4a 0x1dfc3c384330132))) (q (q (w 0x10e1a88ca91426 0x38ca025c20901b1 0x1dfc36686cf1a46 0x1b6397872d14de) (w 0x1c634781d11261 0x169421e83ef1459 0x13543d18a210772 0x4143bf8787149e)) (q (w 0x43538ab5071e 0x16944e786b280e7 0x13ac1ae83a9193a 0xc2c3f2408793a2) (w 0x77456b808f8bee 0x1cc15182a5010e 0x274401484d909d6 0x24bc00289390cee)))) (q (q (q (w 0x340448489371186 0x24b44938449012a 0x14484883700e2 0x4541234073801e) (w 0x15c43178b00810f 0x9ec03e4091800a 0xccc058801d0e12 0x1dc43878a2106be)) (q (w 0x1dfc3c2878702d2 0xd4465480c51426 0x26dc15884491016 0x239448f884d067e) (w 0x2c420b85a480fb 0xb3c3878a210572 0x1e143c384eb09d2 0x2ad41c781e9022a))) (q (q (w 0x213c71583011386 0x26e49088e91352 0x1eb413687dd0095 0xa1c15c82af0426) (w 0x5a42a985cf05e2 0x2bec366801d1796 0x2b4c5378a210376 0x1dfc3c087870e5a)) (q (w 0x26c1a886771952 0x27c0db80428137 0x1f404d82eb1dd6 0x1f60b280868087) (w 0xd443238771005a 0x1dfc158809f1492 0x2c4878f5b12e2 0x146c02188cd12de)))))) (q (q (q (q (q (w 0xd7c1004043800a 0xbe43bc86f10dfe 0x21e15282a3009a 0x280c04dc115043d) (w 0x5a40b280871492 0x26dc15882a3018a 0x239448f884d067e 0x2b6c0b14087934a)) (q (w 0x28ea04ec74915d6 0x136452784d108fe 0x91c02881690fe2 0x44408a86a7013a) (w 0x35b45c280f3020a 0xac418082a3054a 0x248447489a9109e 0x374446040a18002))) (q (q (w 0x13441e1847f0b62 0x435384d5149e 0x29ac1848cfa814b 0x41443e80a50166) (w 0xa9403687031202 0x22fc03288350546 0xd44007860b000a 0x272057c67700e6)) (q (w 0xf5410282770616 0x33ec56b85cd0492 0xac418081dd1406 0x2841a88677015e) (w 0x2440218087000a 0x286305800f00e6 0xc0404f81b71491 0x21c05082eb1dd6)))) (q (q (q (w 0x3c03980910086 0x5a403e40a18c16 0x25c404f8a490c8e 0x284466890f1eb6) (w 0x3c3058043010e 0xdc2021c09100e6 0x1e0424a83d514de 0x33ec56b81dd00fb)) (q (w 0x19dc15890cf0f32 0x245439a809506a2 0x26644b288431336 0x1cc04880431322) (w 0x10e00780050a36 0xad43ee87ab0095 0x745e584e9055e 0x2b4c4e38a210d6a))) (q (q (w 0x1dfc3c187870966 0x1428d838f0052 0x19dc4968927125e 0x1b7482a4073926e) (w 0x185c23f8475118a 0xd8c0f5816f00a2 0x24e4461851b096a 0x924047405182a6)) (q (w 0x33ec56b81dd09d6 0xc5c2d240878cee 0x25c219825b011f 0x2f2c42e80510376) (w 0x41408881150216 0x271c3af87310fa2 0x205c12482410d66 0x230c49780a70072))))) (q (q (q (q (w 0x21c49c836106ba 0x24e433b80730052 0x2424680892d00e2 0x182c4978927126e) (w 0xa6021800f000a 0x1460e8868f1c9d 0x29ac6114073923e 0x17742ed83a5122a)) (q (w 0x178421f85f51b2e 0xe43478aa30a3e 0x14ec0a980730576 0x1b8433a84a30692) (w 0x30242bc83b71622 0x42b8862f0856 0x11141de843c80e7 0x1f74123830b0132))) (q (q (w 0x11841f786610412 0x182c2a1853b0a7a 0x111417840878002 0x28ac2d2849704fa) (w 0x740438a450d9e 0x2b4c5378a210666 0x5a40b287710f46 0x1dfc3c0878702a6)) (q (w 0xac43058ca9005e 0x21c368402f86a2 0x1e9c3fd881b0506 0x1ddc3ba8771102e) (w 0x182c122804d05f2 0x5a40a983510562 0x9dc04d404d82ca 0x5940268a031492)))) (q (q (q (w 0xbc158860b02d2 0x154c104846e805f 0x96c2d287df0f5e 0x25c04c84330222) (w 0x1fec0dd81b917c6 0x1de43ba86ff1442 0x182c28d802f002e 0xac44db88e5134a)) (q (w 0x12a00bc96f123e 0xa1c27087dd0f5a 0x2f2c2a980e10616 0x271c5108afb003a) (w 0x1e0c3c38ad314de 0x19dc48b877f0f02 0x10cc167808e805f 0x3847aa404b8132))) (q (q (w 0x41405280f314d6 0x56443e804b037a 0x28844e383371796 0x208c41087370e02) (w 0xa0c13b86cd104a 0x32a46528245102e 0xd4433b802f1a46 0x245c45f80651242)) (q (w 0x1992017c60b0a36 0x12e0008dd105ea 0x54c4e182970c51 0x225c05585b10096) (w 0xbcc112810501e6 0x1dc44fb8ea51852 0xac41c7877f030a 0x23aa026c0010602))))))) (q (q (q (q (q (q (w 0x12a01ec08b007a 0x41426a83c30b62 0x3f54353803d170a 0x2f2c068857709b2) (w 0x1d940c28a211012 0x8fc12482411ab6 0x29c1a6834b102e 0x26a447483010562)) (q (w 0x40ac889702a6 0x9dc123809c807b 0x3a9419980230482 0x1dfc0c2877113ee) (w 0x5a40b2803d1e42 0x23a418082b10c16 0x25c10f403d9352 0x1bfc51a81bb0c52))) (q (q (w 0x9046ad87650ec2 0xd2c0888115102e 0xf415d8bb9069a 0x182c47489a9009a) (w 0xc041588039014e 0x173412d8316807b 0x594102811509d6 0x33ec0ee8ad702d2)) (q (w 0x19dc04f8a031492 0xc0401e804b86a2 0x1cc00b802f0562 0x3c02180a70052) (w 0x155c55e402f800a 0x5a408a86eb09d6 0x29245698cfb15ae 0x1dfc1588351013e)))) (q (q (q (w 0x243c7ad812b12e2 0xbc4b388cd0016 0xa403980a7002e 0x2e002800f0086) (w 0x77456b815900f9 0x19dc04f90cf19f6 0x266c48a873506a2 0x1cc00589911332)) (q (w 0x146c00780430052 0x161a005c037000a 0xe1c2f4811700fe 0x423485ab02a6) (w 0xa608c8a48802f 0x19b2017c11900ad 0x207c5df403d8c5e 0x138408c879302a6))) (q (q (w 0xaa4485808301e6 0x24f44a1894d000a 0x2322021c0010016 0x11c406a84d108fe) (w 0x13600086a70a02 0x3cc270811901f9 0xaa44858197009a 0x1402183fb07fe)) (q (w 0x2c49e8943129a 0xad400b8bc28087 0x742a9842f0866 0x3d442df8f5519de) (w 0x1384154890b00f6 0x39c162894f01e6 0x251446380050086 0x24f44a1894d1246))))) (q (q (q (q (w 0x1584002400b8016 0x15942fd863a802f 0xc0c44a401d8d72 0x26dc0698c5110e2) (w 0x247c08c82b100a2 0x10e00080f3126e 0x13942ae8abd1835 0x55c04c843b0efe)) (q (w 0x3c8405e8cfb15ae 0x24bc25a887f0252 0x24e433b81191186 0x2f8c0a98cbc809b) (w 0xbc0a5873108c2 0x13418187f510ba 0x340403880011272 0x7407989271212))) (q (q (w 0x2c00785610086 0x38c0a6402f800a 0x14e46b7864d15aa 0x32f40cf81ff06f6) (w 0x16e425184af08ba 0x10ac01e8b110dc2 0xf600084510c5e 0x21f47928029112d)) (q (w 0xa8c152806c8053 0xbac41a81bb1016 0x24842dc867708ba 0x56415d88bf00ca) (w 0xa600084b50052 0x35b44b8843b051d 0x391476682b11492 0xf401483030282)))) (q (q (q (w 0x3cc021801d005e 0x14005860b0ac2 0xa601b8001001e 0x2814017cc511101) (w 0x10e2cb851b0ad6 0x217c72284e70061 0xc64858119129a 0xf4181802f129d)) (q (w 0x248c48582b10086 0x3cc08c80310002 0x14154890b002e 0xa449e89230016) (w 0x2eec08f400b806e 0xe2006c543001a 0x20c5db90b7009e 0x1a3c76840178016))) (q (q (w 0x10540ef402998d2 0x1b3435a8277013a 0xe241248afb0666 0x47c2bb83510cee) (w 0x1dfc404800d0052 0x1d840c28a3514de 0x21439a82b11852 0x46c0a2860b002e)) (q (w 0x236404190ad06b6 0x17bc00581d51322 0x1174065400d8002 0x15ac00081c10826) (w 0x1400580178fb2 0x44a006c00d0053 0x206c41187b11442 0x5cc327862b0d96)))))) (q (q (q (q (q (w 0xaa40428119024a 0x253c33b85fb08b6 0x2edc2a185b10aea 0x20c0a2894309c2) (w 0x222017c001127a 0x3ec0c1403198d2 0x704018812502e6 0xb7c0178943216e)) (q (w 0x14005800d129a 0x2a2005c029006e 0x3668990af080a 0xc04837402981e6) (w 0x12d4689854d1f82 0x3ed40148cdb0af2 0x142a1800b0446 0x17ec7464029801e))) (q (q (w 0x347da402f8446 0x88c66d802f01e6 0x1401485b10016 0x2e0a006c00b0442) (w 0x336c000857102fe 0x138405440298446 0x12c7e0402f81e6 0xac4180802f0052)) (q (w 0x42bc7da800f1a26 0x3400580050a9a 0x2c795800b0442 0x12006c0010bde) (w 0x108200ec00d003a 0x4a408c8d630876 0x344c15883010576 0x2da41a4854d1f6a)))) (q (q (q (w 0x121c07984610946 0x142b880291706 0x74006800f0016 0x2e34448402f8002) (w 0xaec33b878102b2 0x344c7e082b11e42 0xbc25a854d1f6a 0xe2a017c00f0016)) (q (w 0x128c24340319356 0x15c40148b691706 0x29247e040298002 0xc41a480291f6a) (w 0x5041818e451082 0x2c0068005005e 0x17bc000801d001e 0x5c0058f2b0002))) (q (q (w 0xe2a002c005001a 0x4181400d828e 0x760008b80802f 0x52427a869509a1) (w 0x21aa014c00107e2 0x12842c6402f8002 0x13442dd8b510066 0xc60008105035e)) (q (w 0xce121820300b9 0xf62dd88f90d71 0xf2021c1f51031 0x3ca01ec00103fa) (w 0x2864079404b8106 0x59401982e6809b 0x21f2019c2b11d4a 0x6f448084d30ad2))))) (q (q (q (q (w 0x103c221404f85d2 0x168c23183cd004a 0x273400384bd0b4e 0xb9c32c86b080a3) (w 0x41ec32982250bea 0x1d8c3e68cef087e 0x2734398872d138e 0x15e270811919ca)) (q (w 0x28847e9802b0b4d 0x1d9401088110e3e 0xf9c17380190692 0x9641128863015a) (w 0x358c14e829f0ad2 0x19140458967119a 0x153400184e100ae 0x46434581690562))) (q (q (w 0x3ed41748d130072 0xe64550818c8007 0x358a00cc2f7060a 0x54c40e843b0086) (w 0xe5c0fd818c8057 0xac19984e70692 0x1d8414e8a3504b2 0x646b68ea50116)) (q (w 0x1a2c0ac8003215e 0x344c15881190072 0x146c174854d1f6a 0x20d40ac87f08007) (w 0x15a46998fc510fa 0x33c43e402b85d2 0x23fc0cc83fd1242 0x23478381a30792)))) (q (q (q (w 0xa8401584d3006a 0xba4487891f14d6 0x142015c0010b2e 0x29543e680490486) (w 0x1cc439689c70ec6 0xac408c8ce5170a 0x846c882e6806b 0x43443c9401f803e)) (q (w 0xa7c14e81530bc6 0x408c86e70d16 0x8601c80350116 0x13842b488470d15) (w 0xac08c802117a2 0x165c07980030072 0x46406f85a68007 0x249c4848fdb0b7e))) (q (q (w 0x3cc17485970006 0x860fd87188007 0xec15383550205 0x296401f846b085e) (w 0x216c42c8159139a 0x1c3c1a9802109a6 0x1cc43998a350e3a 0x21f402781590e5e)) (q (w 0x4f417588350072 0x22fc48f8915007a 0xe0c032890f122e 0x1ce2015c0f305d2) (w 0xb419c82d304f2 0x89c3a382cd02d2 0x12f410180250486 0x1d8c52a80070092))))))))) (q (q (q (q (q (q (q (w 0x1cc42358a35138e 0x33944e68b850e5e 0x358a003c2b10232 0x118421d853b0ad6) (w 0x1d943db8ac1097a 0x7c0a981690066 0x7e00081190562 0x46400f831517c5)) (q (w 0xbdc7e2401f800e 0x3bdc40e884310d2 0x25944cc843b012a 0x1e08c8007003e) (w 0x7e5e885691115 0x2252012d06b12dd 0xbdc00c839903ea 0xcfc04a90008033))) (q (q (w 0x8401280191ada 0x1a2c0ac801f007a 0xac401c800709b2 0x1e079802b0232) (w 0x1cc432c89c71691 0x46467289cd170a 0x178c6da4019860a 0x22c04a829f106e)) (q (w 0x843fa885d0032 0x242449680390dce 0xc0038937124e 0x286400080f305d2) (w 0x1b32001c001006e 0x28d453783571ffe 0x6f45c2872f05f6 0x1f7c3fc859a800f)))) (q (q (q (w 0xac40de80070e5e 0x8bc0fa84f2800f 0x219c18280a28033 0x1ac0b684e10ad2) (w 0x165c174868b1fa2 0x2764576401f8232 0x21f2015c677060a 0x1542a1854b0026)) (q (w 0x243c48982930586 0xb62cb82e91a26 0xc016801f0099 0x4a00fc0010072) (w 0x19c00486ef0c0a 0x7c7da8a190b2e 0xdc000800305d2 0xac400a80588013))) (q (q (w 0x13f4420401382da 0x4c02640158062 0xc17489151306 0xfb200fc0010012) (w 0x284442d892103f6 0x50443e8467138a 0x244c149804d05d2 0xc1748065123e)) (q (w 0x9a00fc001003e 0x263c33b80070116 0x426c01c864500ea 0x4c46a898512c6) (w 0x7c001811900b2 0xbb2003c001009a 0x21742b4806b2012 0x24ac08c84670ee6))))) (q (q (q (q (w 0x4e33b82e91212 0x19343f685f503c9 0x102c31582850c5a 0x271c29286cb0d9e) (w 0x1cbc3988a9314de 0x6403590090d56 0x4c07986a7002a 0xe403a89390cee)) (q (w 0x24244968fb50c8a 0x230c49b892b124e 0xc1748007125e 0x45c080370012) (w 0x1e19180388007 0x3002004c1c1119d 0x90c16982790c2a 0x2c7419c857b00b6))) (q (q (w 0x1c0454981bf1d4a 0x1ecc2e587370ece 0xfcc67b8cf10f72 0x20c0a2811909b2) (w 0x4e0b680850562 0x217443f8b090d19 0x560e081cb038a 0xdcc2fa85771129)) (q (w 0x3b240318fab1e9e 0xccc0ac8259196e 0x1d8440a8a35163a 0xbdc1a48ea50a82) (w 0xac401c8e83072e 0xba404281190382 0x660018083028a 0x11c28980090071)))) (q (q (q (w 0x260018019125a 0x4ac056802501c9 0x11442b3802112de 0xa4426e88908033) (w 0x32dc14c8ec906e6 0x2c74199815904b2 0xbdc7528761146a 0xe41cb83990692)) (q (w 0x6200fc2b10c8a 0x21404181450382 0x1f0c342401985d2 0x16ec1f682e10d7e) (w 0x410c01c8013144e 0x70400f801912c6 0x51417480850232 0x400480030106))) (q (q (w 0x1ca422e88368027 0x7040048013002a 0x42f780010006 0x2600080408007) (w 0x23f41cc867d1d91 0x1a3c73780631876 0x134c015401380c6 0x33c43a804510a6)) (q (w 0x228445b84e11172 0x2e04079800305d2 0x22b400080131432 0x11fc0da40138006) (w 0xc55540158002 0x14c2009c0130033 0x227a009c0130006 0x4e17480130006)))))) (q (q (q (q (q (w 0x7e031868f17f9 0x112445340218006 0x2bbc177830513a2 0x1c4298e0d116e) (w 0x4c0f681f1105a 0x12a009c0030042 0x383445b80cf09c2 0x22e4450801310ea)) (q (w 0x1e00380030042 0x16ea009c00109ad 0x428b40258002 0xae000805e804f) (w 0x1ca2016c001075d 0x1c00c40018002 0xe2003c003115a 0x2d2c01c40318b02))) (q (q (w 0xd665b80388067 0xe201dcda90071 0x427c01c403d9062 0x10662b8038807f) (w 0xe2021d0c30071 0x396401c40478702 0x12e1b580388093 0x51201cc0690071)) (q (w 0x156c15e404d8106 0x21d445c88250316 0xd24022806103ae 0x704080839710a6) (w 0x3fc70440458562 0xbdc02288b7064a 0xc45088ad1d06 0x1ad2003c037000e)))) (q (q (q (w 0x227a022c1d7102a 0x1e00182e9000e 0x1bc40a81070049 0xbdc1a4845703ae) (w 0x1c1cc83970002 0x14a000c0031142 0x75c04188151692 0x21d44298359060a)) (q (w 0x2bbc00081f503f6 0x1c17480211172 0x14c400188b71142 0x227c00e80030032) (w 0x33ba000c2e90006 0x1dc47ff40039996 0x288c001400785e2 0x68445c862f0bda))) (q (q (w 0x20c029400389c2 0xb6c45b8b130006 0x2ff2001c8ad1146 0xd44022401980c6) (w 0x138400c88b915de 0x22b4001804d0072 0x228c16d88b71626 0x13bc20a80068007)) (q (w 0x3456b877f092a 0x2bbc86783510342 0x5c429801f1172 0x1e15888b70c16) (w 0x1d3c0b182151dd1 0x27dc01182470e92 0x5840ae81850ee2 0x21e403b82bb0efe))))) (q (q (q (q (w 0x182c0038875069e 0x1e1588899116e 0x78c22e8f07004d 0x3d7a006c0830382) (w 0x7040068017005a 0x22844518003000e 0x2c16d88b71626 0xe00e80370002)) (q (w 0xfd2003c54919a9 0x171a005c5c319ea 0x1a6c00585030762 0x140c00a400b8bf2) (w 0x40028aaa801b 0x1041fa40158006 0x1a6c03180030446 0x6601b80150bf2))) (q (q (w 0xa200bc0171ebd 0x59c27d90270276 0x6ca00fc69b00f2 0x3d3c04084af03d6) (w 0x2c62280930b8e 0x2e2fc869b0a06 0x24c3ea80310351 0x3d9c281800d0016)) (q (w 0x34c1f283cb0356 0x3f0400a869b0446 0x47958aab0032 0x156c01780031f6a) (w 0x1c66a909b0a86 0x3f0479590af1f6a 0x5400c80030002 0x1e00180010442)))) (q (q (q (w 0x88c3d4801f0055 0x25cc6c1400b8f7a 0x542fc80070016 0x416d80030032) (w 0xc007889e8007 0x600e8001000a 0x5c4000400391de 0x1e1a28000800b)) (q (w 0x2005c3470001 0xec000400d8e46 0x667a28000802b 0x200fce1f0001) (w 0x25f40004021807a 0x9602180008047 0x2013c0470001 0x2bfc00a40018096))) (q (q (w 0x2400b823c802b 0x179c00840098382 0x8c30440179e7a 0x20c01f865c8053) (w 0x11e457d400d801a 0x1e04537909b1f82 0x32015cf2b1e42 0x2a001c0030446)) (q (w 0x18cc26e400b8052 0xd400f86090092 0xcc7cf400d8006 0xd400580070022) (w 0x2e180801a800f 0xdc0068003000d 0x36246802a800f 0x1a001c003006d))))))) (q (q (q (w 0x4a008c0030032 0x52009c0e301d6 0x1c0018011002e 0xd40118c58802b) (w 0x2dc32940178006 0x3479540198002 0x1a9c00985e50032 0x29cc00290571e7a)) (q (w 0x134c5eb8d42801b 0x7f417b80330bca 0x941c9801903ee 0x9c79e80350002) (w 0x2c5554013a0ae 0x3402980131e56 0x22c01390a11a26 0x3cf482b8a73044a))) (q (q (w 0x541118003000e 0x29ca005c0170022 0x840004005800a 0x2400290ac8003) (w 0x1c00581c10002 0x7400780370006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h79 h88 h90 h95 h97 h103 h115 h119 h120 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2452349 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z825 u79 79),(R (R Z1900 u97 97) u103 103),(R u115 Z2682 115)⟩,⟨⟨Z287,Z3946,Z287,Z287⟩,(R u18 Z1088 18),Z2106,Z2977⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R Z4029 u23 23),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1401,Z2258,Z3339⟩,⟨⟨(R Z666 u79 79),Z4123,(R Z666 u79 79),(R Z666 u79 79)⟩,(R Z1552 u90 90),Z2374,Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z912 82),(R u98 Z1938 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z3965 u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),(R u127 (R u115 Z3055 115) 127)⟩,⟨⟨Z546,Z4049,Z546,Z546⟩,Z1437,(R (R Z2297 u47 47) u61 61),Z3439⟩,⟨⟨Z701,Z4147,Z701,Z701⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2456 u47 47) u64 64),Z3670⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3908,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z971 18),Z2013,Z2799⟩,⟨⟨(R Z404 u88 88),Z3984,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1277,Z2197,(R Z3119 u128 128)⟩,⟨⟨Z605,Z4069,Z605,Z605⟩,(R (R Z1495 u95 95) u125 125),(R Z2328 u125 125),Z3495⟩,⟨Z777,(R Z1769 u51 51),(R Z2487 u128 128),Z3737⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3926,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1053,Z2064,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4011,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1363 u31 31) u59 59),Z2229,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z626,(R Z4103 u103 103),Z626,Z626⟩,Z1515,Z2354,Z3574⟩,⟨Z793,(R u98 Z1829 98),(R u115 Z2628 115),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R u120 Z2692 120)⟩,⟨⟨(R Z298 u66 66),Z3951,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1107 82),(R Z2115 u97 97),Z2994⟩,⟨⟨Z517,Z4034,Z517,Z517⟩,Z1407,Z2265,Z3372⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,(R (R Z1628 u31 31) u64 64),Z2378,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,Z948,(R u98 Z1948 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z363,(R Z3970 u79 79),Z363,Z363⟩,(R (R Z1205 u23 23) u56 56),(R u98 Z2158 98),(R u127 (R u115 Z3062 115) 127)⟩,⟨⟨Z558,Z4054,Z558,Z558⟩,(R Z1441 u90 90),Z2303,Z3456⟩,⟨⟨Z718,Z4151,Z718,Z718⟩,(R u34 (R Z1729 u2 2) 34),Z2462,Z3690⟩⟩,⟨⟨⟨Z185,Z3913,Z185,Z185⟩,(R u18 Z983 18),Z2020,(R u120 Z2897 120)⟩,⟨⟨(R u1 Z411 1),Z3988,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1285 u90 90),Z2204,Z3196⟩,⟨⟨Z613,Z4074,Z613,Z613⟩,Z1500,Z2332,Z3505⟩,⟨Z781,(R (R Z1794 u97 97) u103 103),(R Z2539 u97 97),Z3745⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3931,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1064,Z2077,Z2948⟩,⟨⟨(R u65 Z449 65),Z4015,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1369,Z2235,Z3317⟩,⟨⟨Z632,(R Z4107 u103 103),Z632,Z632⟩,Z1529,Z2358,Z3581⟩,⟨Z797,(R u98 Z1839 98),(R u115 Z2636 115),Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3862,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),(R u55 Z2704 55)⟩,⟨⟨Z305,Z3956,Z305,Z305⟩,(R u82 Z1120 82),(R u34 Z2122 34),(R Z3013 u90 90)⟩,⟨⟨Z524,Z4039,Z524,Z524⟩,Z1414,Z2269,Z3399⟩,⟨⟨Z680,Z4133,Z680,Z680⟩,(R (R Z1653 u88 88) u95 95),(R u127 Z2414 127),Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3899,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u115 Z952 115),Z1965,(R u120 Z2782 120)⟩,⟨⟨Z377,(R Z3974 u79 79),Z377,Z377⟩,Z1248,Z2166,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z565,Z4058,Z565,Z565⟩,Z1447,Z2309,Z3463⟩,⟨⟨Z722,Z4161,Z722,Z722⟩,(R u98 Z1739 98),Z2468,Z3716⟩⟩,⟨⟨⟨Z194,Z3918,Z194,Z194⟩,(R u82 Z1000 82),(R u120 Z2051 120),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z420 1),Z3995,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),Z2219,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z617,(R Z4079 u103 103),Z617,Z617⟩,Z1504,Z2339,Z3525⟩,⟨Z785,(R u34 Z1811 34),(R u34 (R u18 Z2561 18) 34),Z3760⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3938,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1072,Z2088,(R Z2961 u125 125)⟩,⟨⟨Z459,(R Z4019 u23 23),Z459,Z459⟩,(R Z1390 u95 95),Z2247,Z3323⟩,⟨⟨Z650,(R Z4113 u103 103),Z650,Z650⟩,Z1536,Z2363,Z3589⟩,⟨Z817,Z1854,(R (R u115 Z2645 115) u119 119),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z901 82),(R u34 Z1924 34),Z2732⟩,⟨⟨Z318,(R Z3961 u79 79),Z318,Z318⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u34 Z2132 34),(R u127 Z3045 127)⟩,⟨⟨Z531,Z4043,Z531,Z531⟩,Z1427,Z2275,Z3424⟩,⟨⟨Z694,Z4139,Z694,Z694⟩,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2446,Z3642⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,(R u115 Z962 115),(R u55 Z1974 55),Z2789⟩,⟨⟨(R Z400 u88 88),(R Z3980 u79 79),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1259,(R (R Z2191 u47 47) u59 59),Z3105⟩,⟨⟨Z594,Z4064,Z594,Z594⟩,(R (R Z1473 u31 31) u61 61),(R Z2323 u125 125),Z3488⟩,⟨(R (R Z747 u31 31) u47 47),Z1746,(R Z2482 u128 128),Z3724⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3922 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1023,Z2055,Z2922⟩,⟨⟨(R u1 Z426 1),Z3999,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1305 18),Z2223,Z3223⟩,⟨⟨Z621,Z4093,Z621,Z621⟩,Z1510,Z2344,Z3559⟩,⟨Z789,Z1824,(R u98 (R u82 Z2587 82) 98),Z3765⟩⟩,⟨⟨⟨Z262,Z3942,Z262,Z262⟩,(R u18 Z1081 18),Z2096,Z2968⟩,⟨⟨(R Z484 u2 2),(R Z4024 u23 23),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1395,Z2254,Z3328⟩,⟨⟨Z654,Z4117,Z654,Z654⟩,Z1546,Z2368,Z3595⟩,⟨Z821,Z1875,(R u120 (R u115 Z2678 115) 120),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3848,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1901 u97 97) u103 103),(R u115 Z2683 115)⟩,⟨⟨Z288,Z3947,Z288,Z288⟩,(R u18 Z1089 18),Z2109,Z2989⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4031 u23 23),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1403,Z2259,Z3341⟩,⟨⟨(R Z667 u79 79),Z4124,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1606,Z2375,Z3616⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u82 (R Z916 u66 66) 82) u90 90),(R u98 Z1942 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z3966 u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1196,(R u98 Z2151 98),(R u127 Z3056 127)⟩,⟨⟨Z547,Z4050,Z547,Z547⟩,Z1438,(R (R Z2299 u47 47) u61 61),Z3445⟩,⟨⟨Z704,Z4148,Z704,Z704⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2458 u47 47) u64 64),Z3680⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3909,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z972 18),Z2015,Z2804⟩,⟨⟨(R Z405 u88 88),Z3985,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1280,Z2198,(R Z3120 u128 128)⟩,⟨⟨Z607,Z4070,Z607,Z607⟩,(R (R Z1496 u95 95) u125 125),Z2329,Z3496⟩,⟨Z778,(R u115 Z1780 115),Z2488,Z3739⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3928 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z2067,Z2941⟩,⟨⟨(R u65 Z443 65),Z4012,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1364 u31 31) u59 59),Z2230,(R Z3229 u128 128)⟩,⟨⟨Z628,(R Z4104 u103 103),Z628,Z628⟩,Z1516,Z2355,Z3575⟩,⟨Z794,(R u98 Z1836 98),(R u115 Z2629 115),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z2700⟩,⟨⟨Z300,Z3952,Z300,Z300⟩,(R u82 Z1108 82),(R Z2116 u97 97),Z2997⟩,⟨⟨Z518,Z4035,Z518,Z518⟩,Z1411,Z2266,Z3380⟩,⟨⟨Z674,Z4130,Z674,Z674⟩,(R (R Z1629 u31 31) u64 64),Z2379,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,Z949,(R u98 Z1950 98),Z2753⟩,⟨⟨Z369,(R Z3971 u79 79),Z369,Z369⟩,Z1235,(R u98 Z2160 98),(R u127 Z3063 127)⟩,⟨⟨(R Z559 u79 79),Z4055,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1442 u90 90),Z2304,Z3458⟩,⟨⟨Z719,Z4152,Z719,Z719⟩,(R u98 Z1735 98),Z2463,Z3697⟩⟩,⟨⟨⟨Z187,Z3915,Z187,Z187⟩,(R u18 Z985 18),Z2026,(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z414 1),Z3991,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1286 u90 90),Z2207,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z614,Z4076,Z614,Z614⟩,Z1501,Z2333,Z3506⟩,⟨Z782,Z1799,(R u34 (R u18 Z2551 18) 34),Z3756⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3933,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1065,Z2080,Z2958⟩,⟨⟨(R u65 Z450 65),Z4016,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1370,Z2240,Z3318⟩,⟨⟨Z633,(R Z4109 u103 103),Z633,Z633⟩,Z1530,Z2359,Z3582⟩,⟨Z814,(R u98 Z1840 98),(R (R u115 Z2641 115) u119 119),Z3816⟩⟩⟩,⟨⟨⟨⟨Z88,Z3863,Z88,Z88⟩,(R u18 Z886 18),(R u34 Z1918 34),(R u55 Z2712 55)⟩,⟨⟨Z307,Z3958,Z307,Z307⟩,(R u82 Z1121 82),(R u34 Z2125 34),(R Z3015 u90 90)⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,Z1420,Z2270,Z3412⟩,⟨⟨Z691,Z4134,Z691,Z691⟩,(R (R (R Z1654 u88 88) u95 95) u128 128),(R u127 Z2420 127),Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3900 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u115 Z953 115),(R u55 Z1968 55),(R u120 Z2783 120)⟩,⟨⟨Z378,(R Z3976 u79 79),Z378,Z378⟩,Z1251,Z2170,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z571,Z4060,Z571,Z571⟩,(R (R Z1469 u31 31) u61 61),Z2313,Z3464⟩,⟨⟨Z723,Z4165,Z723,Z723⟩,(R u98 Z1740 98),Z2470,Z3718⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3919 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1011 82),Z2052,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z421 1),Z3996,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),Z2220,Z3220⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,Z1506,Z2341,Z3546⟩,⟨Z786,(R u34 Z1812 34),(R u98 (R u82 Z2577 82) 98),Z3762⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3939,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1074,Z2089,(R Z2964 u125 125)⟩,⟨⟨Z460,(R Z4020 u23 23),Z460,Z460⟩,(R Z1392 u95 95),Z2250,Z3324⟩,⟨⟨Z651,Z4114,Z651,Z651⟩,Z1540,Z2364,Z3591⟩,⟨Z818,Z1860,(R (R u115 Z2646 115) u119 119),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z902 82),(R u98 Z1932 98),Z2733⟩,⟨⟨(R Z323 u23 23),(R Z3962 u79 79),(R Z323 u23 23),(R Z323 u23 23)⟩,(R (R Z1178 u88 88) u119 119),(R u34 Z2135 34),(R u127 (R u115 Z3049 115) 127)⟩,⟨⟨Z536,Z4045,Z536,Z536⟩,Z1428,Z2276,Z3432⟩,⟨⟨Z695,Z4140,Z695,Z695⟩,(R (R Z1658 u88 88) u128 128),Z2448,Z3644⟩⟩,⟨⟨⟨Z146,Z3904,Z146,Z146⟩,(R u115 Z963 115),(R u55 Z1977 55),(R u120 Z2793 120)⟩,⟨⟨Z401,(R Z3981 u23 23),Z401,Z401⟩,Z1260,(R (R Z2193 u47 47) u59 59),Z3111⟩,⟨⟨Z597,Z4065,Z597,Z597⟩,Z1478,(R Z2325 u125 125),Z3489⟩,⟨(R (R Z748 u31 31) u47 47),Z1751,(R Z2484 u128 128),Z3730⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3923,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1046 u23 23),(R u120 Z2056 120),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4000,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,Z2224,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z622,Z4097,Z622,Z622⟩,Z1512,Z2345,Z3560⟩,⟨Z790,(R u98 Z1826 98),(R u115 Z2622 115),Z3771⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3943 u23 23),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1082 18),Z2097,Z2969⟩,⟨⟨Z486,(R Z4025 u23 23),Z486,Z486⟩,Z1398,Z2255,Z3331⟩,⟨⟨Z663,Z4119,Z663,Z663⟩,(R Z1547 u90 90),Z2369,Z3596⟩,⟨Z822,Z1886,(R u120 (R u115 Z2679 115) 120),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z836 1) 18),Z1905,(R u120 Z2690 120)⟩,⟨⟨Z293,(R Z3949 u103 103),Z293,Z293⟩,(R u18 Z1094 18),(R Z2112 u97 97),Z2990⟩,⟨⟨Z512,(R Z4032 u23 23),Z512,Z512⟩,Z1404,Z2261,Z3352⟩,⟨⟨(R Z668 u79 79),Z4125,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1617,Z2376,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,Z917,(R u98 Z1943 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z3967 u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1199,(R u98 Z2154 98),(R u127 Z3057 127)⟩,⟨⟨Z548,Z4051,Z548,Z548⟩,Z1439,(R (R Z2300 u47 47) u61 61),Z3451⟩,⟨⟨Z713,Z4149,Z713,Z713⟩,(R u34 Z1719 34),(R (R Z2459 u47 47) u64 64),Z3683⟩⟩,⟨⟨⟨Z172,Z3910,Z172,Z172⟩,(R u18 Z981 18),Z2016,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z406,Z3986,Z406,Z406⟩,(R Z1282 u90 90),Z2199,(R Z3122 u128 128)⟩,⟨⟨Z611,Z4071,Z611,Z611⟩,(R (R Z1497 u95 95) u125 125),Z2330,Z3498⟩,⟨Z779,(R u115 Z1782 115),(R Z2511 u51 51),Z3741⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3929,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1059,Z2070,Z2946⟩,⟨⟨(R u65 Z446 65),Z4013,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1366 u31 31) u59 59),Z2231,(R u127 Z3258 127)⟩,⟨⟨Z630,(R Z4105 u103 103),Z630,Z630⟩,Z1520,Z2356,Z3578⟩,⟨Z795,(R u98 Z1837 98),(R u115 Z2630 115),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1912 34),(R u55 Z2701 55)⟩,⟨⟨Z302,Z3953,Z302,Z302⟩,(R u82 Z1109 82),Z2117,Z3003⟩,⟨⟨Z519,Z4036,Z519,Z519⟩,Z1412,Z2267,Z3385⟩,⟨⟨Z675,Z4131,Z675,Z675⟩,(R (R Z1630 u31 31) u64 64),Z2380,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3897 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u115 Z950 115),(R u55 Z1961 55),(R Z2776 u56 56)⟩,⟨⟨Z372,(R Z3972 u79 79),Z372,Z372⟩,Z1239,(R u98 Z2161 98),Z3071⟩,⟨⟨(R Z560 u79 79),Z4056,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1444 u90 90),Z2306,Z3460⟩,⟨⟨Z720,Z4159,Z720,Z720⟩,(R u98 Z1736 98),Z2465,Z3703⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3916,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z998 82),Z2029,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128)⟩,⟨⟨(R u1 Z415 1),(R Z3993 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1290 18),Z2214,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z615,Z4077,Z615,Z615⟩,Z1502,Z2335,Z3521⟩,⟨Z783,(R u34 Z1800 34),(R u34 (R u18 Z2557 18) 34),Z3758⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,Z2083,(R Z2959 u125 125)⟩,⟨⟨(R u65 Z452 65),(R Z4017 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1375,Z2242,Z3319⟩,⟨⟨Z634,(R Z4111 u103 103),Z634,Z634⟩,Z1534,Z2361,Z3586⟩,⟨Z815,(R u98 Z1841 98),(R (R u115 Z2642 115) u119 119),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3864,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z890 18),(R u34 Z1922 34),(R u55 Z2713 55)⟩,⟨⟨Z309,Z3959,Z309,Z309⟩,Z1167,(R u34 Z2128 34),(R Z3016 u90 90)⟩,⟨⟨Z529,Z4041,Z529,Z529⟩,Z1425,Z2271,Z3417⟩,⟨⟨Z692,Z4136,Z692,Z692⟩,(R (R Z1655 u95 95) u128 128),(R (R Z2430 u79 79) u103 103),Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,Z960,(R u55 Z1970 55),Z2787⟩,⟨⟨Z386,(R Z3978 u79 79),Z386,Z386⟩,Z1254,Z2179,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z588,Z4062,Z588,Z588⟩,(R (R Z1470 u31 31) u61 61),Z2315,Z3465⟩,⟨⟨Z729,Z4166,Z729,Z729⟩,(R u98 Z1742 98),Z2476,Z3719⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3920,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1012 82),(R u120 Z2053 120),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨(R u1 Z423 1),Z3997,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1302 18),Z2221,Z3221⟩,⟨⟨Z619,Z4083,Z619,Z619⟩,Z1508,Z2342,Z3547⟩,⟨Z787,(R u34 Z1813 34),(R u98 (R u82 Z2583 82) 98),Z3763⟩⟩,⟨⟨⟨Z249,(R Z3940 u79 79),Z249,Z249⟩,Z1076,Z2091,Z2965⟩,⟨⟨Z472,(R (R Z4022 u23 23) u103 103),Z472,Z472⟩,(R Z1393 u95 95),Z2252,Z3325⟩,⟨⟨Z652,Z4115,Z652,Z652⟩,Z1541,Z2365,Z3593⟩,⟨Z819,Z1866,Z2647,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z906 82),(R u98 Z1936 98),Z2736⟩,⟨⟨Z329,(R (R Z3963 u23 23) u79 79),Z329,Z329⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u34 Z2137 34),(R u127 Z3050 127)⟩,⟨⟨Z541,Z4047,Z541,Z541⟩,Z1429,Z2285,Z3434⟩,⟨⟨Z697,Z4143,Z697,Z697⟩,(R u34 (R u1 Z1663 1) 34),Z2450,Z3656⟩⟩,⟨⟨⟨Z147,(R Z3906 u103 103),Z147,Z147⟩,Z964,(R Z1980 u47 47),(R u120 Z2794 120)⟩,⟨⟨(R Z402 u88 88),(R Z3982 u23 23),(R Z402 u88 88),(R Z402 u88 88)⟩,Z1273,(R (R Z2195 u47 47) u59 59),Z3112⟩,⟨⟨Z599,(R Z4067 u103 103),Z599,Z599⟩,Z1481,(R Z2326 u125 125),Z3491⟩,⟨(R (R Z749 u31 31) u47 47),Z1753,(R Z2485 u128 128),Z3733⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3924,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1051,(R u120 Z2057 120),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4007,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1344,Z2226,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z624,Z4099,Z624,Z624⟩,Z1513,Z2349,Z3561⟩,⟨Z791,(R u98 Z1827 98),(R u115 Z2623 115),Z3773⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3944,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1083 18),Z2102,Z2971⟩,⟨⟨Z489,(R Z4026 u23 23),Z489,Z489⟩,Z1399,Z2256,Z3333⟩,⟨⟨Z664,Z4121,Z664,Z664⟩,(R Z1548 u90 90),Z2370,Z3613⟩,⟨Z823,Z1888,(R u120 (R u115 Z2680 115) 120),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R u120 Z2691 120)⟩,⟨⟨(R Z296 u66 66),Z3950,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1095 18),(R Z2114 u97 97),Z2992⟩,⟨⟨Z513,(R Z4033 u23 23),Z513,Z513⟩,Z1406,Z2262,Z3355⟩,⟨⟨(R Z670 u79 79),Z4126,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1618,Z2377,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z940 u23 23) u51 51),(R u98 Z1944 98),(R Z2751 u125 125)⟩,⟨⟨Z353,(R (R Z3969 u79 79) u103 103),Z353,Z353⟩,(R (R Z1204 u23 23) u56 56),(R u98 Z2157 98),(R u127 (R u115 Z3061 115) 127)⟩,⟨⟨Z554,(R Z4053 u103 103),Z554,Z554⟩,Z1440,(R (R Z2302 u47 47) u61 61),Z3452⟩,⟨⟨Z716,Z4150,Z716,Z716⟩,(R u34 Z1720 34),(R (R Z2460 u47 47) u64 64),Z3684⟩⟩,⟨⟨⟨Z184,Z3911,Z184,Z184⟩,(R u18 Z982 18),Z2018,(R (R u55 (R (R Z2829 u23 23) u51 51) 55) u56 56)⟩,⟨⟨(R u1 Z408 1),Z3987,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1283 u90 90),Z2201,Z3177⟩,⟨⟨Z612,Z4072,Z612,Z612⟩,(R (R Z1499 u95 95) u125 125),Z2331,Z3500⟩,⟨Z780,(R u115 Z1792 115),(R u115 Z2525 115),Z3742⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3930,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1063,Z2076,Z2947⟩,⟨⟨(R u65 Z447 65),Z4014,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1367 u31 31) u59 59),Z2233,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z631,(R Z4106 u103 103),Z631,Z631⟩,Z1528,Z2357,Z3579⟩,⟨Z796,(R u98 Z1838 98),(R u115 Z2635 115),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),(R u55 Z2703 55)⟩,⟨⟨Z304,Z3954,Z304,Z304⟩,(R u82 Z1119 82),(R u34 Z2119 34),Z3012⟩,⟨⟨Z522,(R Z4038 u103 103),Z522,Z522⟩,Z1413,Z2268,Z3395⟩,⟨⟨Z678,Z4132,Z678,Z678⟩,(R (R Z1631 u31 31) u64 64),(R u127 Z2411 127),Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3898,(R u65 Z126 65),(R u65 Z126 65)⟩,Z951,(R u55 Z1964 55),(R u120 Z2781 120)⟩,⟨⟨Z375,(R Z3973 u79 79),Z375,Z375⟩,Z1242,(R u98 Z2163 98),Z3087⟩,⟨⟨(R Z564 u79 79),Z4057,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1446 u90 90),Z2307,Z3462⟩,⟨⟨Z721,Z4160,Z721,Z721⟩,(R u98 Z1737 98),Z2466,Z3706⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3917,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z999 82),(R Z2034 u56 56),(R u120 (R (R Z2908 u88 88) u119 119) 120)⟩,⟨⟨(R u1 Z417 1),(R Z3994 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),Z2217,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z616,Z4078,Z616,Z616⟩,Z1503,Z2337,Z3524⟩,⟨Z784,(R u34 Z1810 34),(R u34 (R u18 Z2560 18) 34),Z3759⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3937,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1070,Z2086,(R Z2960 u125 125)⟩,⟨⟨Z455,(R Z4018 u23 23),Z455,Z455⟩,(R Z1389 u95 95),Z2243,Z3321⟩,⟨⟨Z643,(R Z4112 u103 103),Z643,Z643⟩,Z1535,Z2362,Z3587⟩,⟨Z816,Z1852,(R (R u115 Z2643 115) u119 119),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1923 34),(R u55 Z2716 55)⟩,⟨⟨Z315,Z3960,Z315,Z315⟩,(R (R Z1176 u88 88) u95 95),(R u34 Z2131 34),(R Z3017 u90 90)⟩,⟨⟨Z530,Z4042,Z530,Z530⟩,Z1426,Z2273,Z3420⟩,⟨⟨Z693,Z4138,Z693,Z693⟩,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2435,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u115 Z961 115),Z1971,Z2788⟩,⟨⟨Z388,(R Z3979 u79 79),Z388,Z388⟩,Z1256,Z2185,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z590,Z4063,Z590,Z590⟩,(R (R Z1471 u31 31) u61 61),Z2317,Z3467⟩,⟨⟨Z735,Z4167,Z735,Z735⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2479,Z3722⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3921,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1021 u88 88),(R u120 Z2054 120),Z2912⟩,⟨⟨(R u1 Z424 1),Z3998,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2222,Z3222⟩,⟨⟨Z620,Z4085,Z620,Z620⟩,Z1509,Z2343,Z3553⟩,⟨Z788,(R u34 Z1815 34),(R u98 (R u82 Z2586 82) 98),Z3764⟩⟩,⟨⟨⟨Z261,Z3941,Z261,Z261⟩,(R u18 Z1077 18),Z2093,Z2966⟩,⟨⟨(R Z483 u2 2),(R Z4023 u23 23),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1394,Z2253,Z3327⟩,⟨⟨Z653,Z4116,Z653,Z653⟩,Z1542,Z2367,Z3594⟩,⟨Z820,Z1867,(R (R Z2670 u51 51) u56 56),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z909 82),(R u98 Z1937 98),Z2745⟩,⟨⟨Z332,(R Z3964 u79 79),Z332,Z332⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2145 98),(R u127 Z3051 127)⟩,⟨⟨Z542,Z4048,Z542,Z542⟩,Z1430,Z2294,Z3437⟩,⟨⟨Z700,Z4144,Z700,Z700⟩,(R u34 (R u1 Z1666 1) 34),Z2453,Z3661⟩⟩,⟨⟨⟨Z158,Z3907,Z158,Z158⟩,Z970,Z2011,(R u120 Z2795 120)⟩,⟨⟨(R Z403 u88 88),Z3983,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1274,(R (R Z2196 u47 47) u59 59),(R Z3118 u128 128)⟩,⟨⟨Z601,Z4068,Z601,Z601⟩,Z1490,(R Z2327 u125 125),Z3493⟩,⟨(R (R Z750 u31 31) u47 47),Z1764,(R Z2486 u128 128),Z3735⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3925,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1052,(R Z2059 u103 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4008,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1362 u31 31),Z2228,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z625,Z4101,Z625,Z625⟩,Z1514,Z2351,Z3572⟩,⟨Z792,(R u98 Z1828 98),(R u115 Z2624 115),Z3774⟩⟩,⟨⟨⟨Z275,Z3945,Z275,Z275⟩,(R u18 Z1087 18),Z2103,Z2972⟩,⟨⟨Z498,(R Z4027 u23 23),Z498,Z498⟩,Z1400,Z2257,Z3337⟩,⟨⟨(R Z665 u79 79),Z4122,(R Z665 u79 79),(R Z665 u79 79)⟩,(R Z1551 u90 90),Z2371,Z3614⟩,⟨(R Z824 u79 79),Z1898,(R u115 Z2681 115),Z3840⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
