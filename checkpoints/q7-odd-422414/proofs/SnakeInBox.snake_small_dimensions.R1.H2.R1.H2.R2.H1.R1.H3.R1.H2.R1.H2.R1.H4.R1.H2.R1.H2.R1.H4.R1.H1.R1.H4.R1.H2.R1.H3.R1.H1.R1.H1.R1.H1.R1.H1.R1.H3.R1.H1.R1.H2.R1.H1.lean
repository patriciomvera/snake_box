import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s1585105 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12685058205) (lf 130307900334251) (lf 1523770)) (node (lf 954862087519248530) (lf 1504253957957566478) (lf 68727597867061) (lf 954862087519248530)) (node (lf 18143888220177) (lf 972895731106496662) (lf 3547567) (lf 18143888220177)) (node (lf 133603213598867) (lf 139103053766861) (lf 3162467) (lf 133603213598867))) (node (node (lf 84122371432583) (lf 1745097) (lf 13429788193594314162220) (lf 136351656640566)) (node (lf 12282159239) (lf 123709085524113) (lf 1990839) (lf 12282159239)) (node (lf 7046766631) (lf 136904298930391) (lf 3359031) (lf 7046766631)) (node (lf 31339772796951) (lf 106390194929471084095537232) (lf 3244397) (lf 31339772796951))) (node (node (lf 11476885643) (lf 14027399367) (lf 13577380161132188991536) (lf 136355146301546)) (node (lf 50029725442067) (lf 133605361361107) (lf 1121530463204868280) (lf 50029725442067)) (node (lf 128654404575370) (lf 51133398212635) (lf 3162443) (lf 128654404575370)) (node (lf 12416524441) (lf 133606435250403) (lf 3424633) (lf 12416524441))) (node (node (lf 114910844559503) (lf 128656552321162) (lf 1666395641519685682) (lf 114910844559503)) (node (lf 120409073868939) (lf 14295916693) (lf 1056831) (lf 120409073868939)) (node (lf 11879686289) (lf 68725987057755) (lf 3359067) (lf 11879686289)) (node (lf 103366643826858) (lf 66528037642281) (lf 3441023) (lf 103366643826858)))) (node (node (node (lf 9799024774) (lf 16980091037) (lf 1062978719843958954) (lf 1884262)) (node (lf 47832447000599) (lf 6510223437) (lf 139104933028053) (lf 47832447000599)) (node (lf 160532187676712) (lf 53332287348809) (lf 3522833) (lf 160532187676712)) (node (lf 1482805) (lf 139103322218701) (lf 3408231) (lf 1482805))) (node (node (lf 900812294652502150) (lf 5839069255) (lf 139104127639757) (lf 131953878499386)) (node (lf 31337759301653) (lf 1080978823225868432) (lf 1117025763931635894) (lf 31337759301653)) (node (lf 12416589993) (lf 136903762043033) (lf 3244349) (lf 12416589993)) (node (lf 11437260579666835947542) (lf 106390194929471083827036192) (lf 3408241) (lf 11437260579666835947542))) (node (node (lf 24740957921293) (lf 14027399305) (lf 132507057856689) (lf 138555109113976)) (node (lf 10537361547) (lf 981902380739747986) (lf 14020102025498824900668) (lf 10537361547)) (node (lf 4094042157) (lf 12765570287405265141786) (lf 3440975) (lf 4094042157)) (node (lf 1531963) (lf 57731273482311) (lf 3539321) (lf 1531963))) (node (node (lf 3422740499) (lf 6241787981) (lf 16443662515) (lf 3422740499)) (node (lf 103914386186389) (lf 16443482325) (lf 8658067569) (lf 103914386186389)) (node (lf 16174686377) (lf 68725987057749) (lf 3490139) (lf 16174686377)) (node (lf 1548349) (lf 132506789404873) (lf 1179664) (lf 1548349)))) (node (node (node (lf 2617368583) (lf 12617973936) (lf 68727060930667) (lf 2031736)) (node (lf 118207768879251) (lf 7584096337) (lf 1117027414004367540) (lf 118207768879251)) (node (lf 12081004712) (lf 66526426882073) (lf 3309861) (lf 12081004712)) (node (lf 12416622771) (lf 6510338139) (lf 3211625) (lf 12416622771))) (node (node (lf 5033287691) (lf 6912794631) (lf 139104127393965) (lf 128657491050586)) (node (lf 119307280507029) (lf 63228026200147) (lf 66528305946681) (lf 119307280507029)) (node (lf 15637881001) (lf 123709622395033) (lf 3195205) (lf 15637881001)) (node (lf 66524279136281) (lf 15101296856) (lf 3506545) (lf 66524279136281))) (node (node (lf 1140973575) (lf 7181279307) (lf 132506990543024) (lf 1140973575)) (node (lf 120407060603019) (lf 5973385299) (lf 139104664527037) (lf 120407060603019)) (node (lf 12684992683) (lf 120960977617098) (lf 3162451) (lf 12684992683)) (node (lf 11584834534455804051498) (lf 1612345298024710182) (lf 3391869) (lf 11584834534455804051498))) (node (node (lf 10403094675) (lf 14832738507) (lf 1099011914909499570) (lf 10403094675)) (node (lf 990895282651873428) (lf 1761367) (lf 8657969249) (lf 990895282651873428)) (node (lf 1466419) (lf 68725987057693) (lf 3318163) (lf 1466419)) (node (lf 68723570810909) (lf 1117020816129196200) (lf 117657945423896) (lf 68723570810909)))) (node (node (node (lf 10134610055) (lf 12617973936) (lf 68727060930637) (lf 119858981978166)) (node (lf 100615582834823) (lf 62128917192721) (lf 2040023) (lf 100615582834823)) (node (lf 1324087979945549830) (lf 123709622509781) (lf 3162411) (lf 1324087979945549830)) (node (lf 16443187381) (lf 778327) (lf 3359083) (lf 16443187381))) (node (node (lf 13624254603) (lf 7047028807) (lf 1974385) (lf 138553095848026)) (node (lf 972878684850667668) (lf 63228026183699) (lf 13872528070709319761976) (lf 972878684850667668)) (node (lf 1342104577746755594) (lf 9150593986187843141784) (lf 3342661) (lf 1342104577746755594)) (node (lf 12416639129) (lf 63229100089443) (lf 3506547) (lf 12416639129))) (node (node (lf 82209907429036952849072136) (lf 12175328519691929477130) (lf 64329148555347) (lf 82209907429036952849072136)) (node (lf 12550627467) (lf 7852433429) (lf 139104597409980) (lf 12550627467)) (node (lf 15906250925) (lf 120410617757850) (lf 3408215) (lf 15906250925)) (node (lf 103916399648939) (lf 62129454243881) (lf 3539325) (lf 103916399648939))) (node (node (lf 12013756563) (lf 14027432077) (lf 66528306159669) (lf 12013756563)) (node (lf 10335993998) (lf 12617996333166656798742) (lf 3326211) (lf 10335993998)) (node (lf 63225878437907) (lf 139103322218715) (lf 3473761) (lf 63225878437907)) (node (lf 12685107373) (lf 1630362445917470762) (lf 119857237147676) (lf 12685107373))))) (node (node (node (node (lf 1138823) (lf 16980091061) (lf 129207851638955) (lf 1753174)) (node (lf 1237015) (lf 1504253957957533710) (lf 139104933028083) (lf 1237015)) (node (lf 53328528777241) (lf 1777753) (lf 3383707) (lf 53328528777241)) (node (lf 837769598330101906) (lf 139103053766813) (lf 3309923) (lf 837769598330101906))) (node (node (lf 110510650499207) (lf 1745101) (lf 139104396091627) (lf 138550679928886)) (node (lf 14429642887) (lf 132505178546321) (lf 1892567) (lf 14429642887)) (node (lf 3825606697) (lf 123709622509721) (lf 3522871) (lf 3825606697)) (node (lf 34638441930775) (lf 106389051217826615441096736) (lf 3309933) (lf 34638441930775))) (node (node (lf 13624369291) (lf 15638012103) (lf 13577380161132188794928) (lf 133057014022256)) (node (lf 50029725442059) (lf 133605361377491) (lf 2072701) (lf 50029725442059)) (node (lf 1417261) (lf 12765570287955625001034) (lf 3244363) (lf 1417261)) (node (lf 16711622825) (lf 15705358563) (lf 3449251) (lf 16711622825))) (node (node (lf 936845489248256140) (lf 1679437) (lf 1666395090623021106) (lf 936845489248256140)) (node (lf 33537319477275) (lf 14832836821) (lf 778303) (lf 33537319477275)) (node (lf 16174686381) (lf 53332555816989) (lf 3391835) (lf 16174686381)) (node (lf 103366643826842) (lf 13282160193960348811304) (lf 3473791) (lf 103366643826842)))) (node (node (node (lf 1105927) (lf 9298010295745849426076) (lf 129758144315562) (lf 1917034)) (node (lf 47832446984211) (lf 7583965261) (lf 139104933028021) (lf 47832446984211)) (node (lf 1417385) (lf 66526963769431) (lf 3522841) (lf 1417385)) (node (lf 3825639475) (lf 123709890863261) (lf 3424615) (lf 3825639475))) (node (node (lf 1138699) (lf 6912811079) (lf 139104127639725) (lf 119861129461846)) (node (lf 31338296188951) (lf 1728595) (lf 2039929) (lf 31338296188951)) (node (lf 11879653513) (lf 136904298930389) (lf 3350935) (lf 11879653513)) (node (lf 828762948696850582) (lf 106390194929469984315408416) (lf 3441009) (lf 828762948696850582))) (node (node (lf 918828892453707914) (lf 15638143177) (lf 132507057660081) (lf 918828892453707914)) (node (lf 12550643867) (lf 1089988771796639890) (lf 14020102025498824769596) (lf 12550643867)) (node (lf 7315267629) (lf 121510733439179) (lf 3457359) (lf 7315267629)) (node (lf 33539064487963) (lf 1612345848116297798) (lf 3187075) (lf 33539064487963))) (node (node (lf 5570224147) (lf 7315529805) (lf 16309313747) (lf 5570224147)) (node (lf 121508719730837) (lf 14832803989) (lf 8658067553) (lf 121508719730837)) (node (lf 132503030800529) (lf 53332555767837) (lf 3539291) (lf 132503030800529)) (node (lf 68723570860085) (lf 132506789404841) (lf 100065222246416) (lf 68723570860085)))) (node (node (node (lf 4764852231) (lf 1540280) (lf 68726792478797) (lf 2064508)) (node (lf 10268893319) (lf 6510223377) (lf 1135043461982617780) (lf 10268893319)) (node (lf 1368103) (lf 66526963769429) (lf 3326245) (lf 1368103)) (node (lf 12685058227) (lf 6510338135) (lf 3228009) (lf 12685058227))) (node (node (lf 2885902347) (lf 12027736550504451858438) (lf 1080994218401956012) (lf 131956025983066)) (node (lf 119309428007061) (lf 63228026216531) (lf 13872528070710125199448) (lf 119309428007061)) (node (lf 1400875) (lf 136903761928345) (lf 3227973) (lf 1400875)) (node (lf 66524279021593) (lf 15101296848) (lf 3359091) (lf 66524279021593))) (node (node (lf 9731956875) (lf 7181393995) (lf 132506722107568) (lf 9731956875)) (node (lf 120409073885339) (lf 6241820755) (lf 139104664395965) (lf 120409073885339)) (node (lf 15906218155) (lf 990912328639266970) (lf 3277139) (lf 15906218155)) (node (lf 11584834534455804051482) (lf 1908841) (lf 3416479) (lf 11584834534455804051482))) (node (node (lf 10403111059) (lf 15906480331) (lf 2007157) (lf 10403111059)) (node (lf 990895282651873420) (lf 48934106587207) (lf 3162371) (lf 990895282651873420)) (node (lf 63225878454323) (lf 105181121517887267174711324) (lf 3375457) (lf 63225878454323)) (node (lf 68723570745373) (lf 1925227) (lf 119856968712216) (lf 68723570745373)))) (node (node (node (lf 13355835527) (lf 630857) (lf 68727060930605) (lf 128655075131446)) (node (lf 118207768879239) (lf 132506252353741) (lf 2039991) (lf 118207768879239)) (node (lf 1384489) (lf 136903762043093) (lf 3244331) (lf 1384489)) (node (lf 12685058197) (lf 1843297) (lf 3391851) (lf 12685058197))) (node (node (lf 10403045515) (lf 4899528713) (lf 62129722695761) (lf 128658296356966)) (node (lf 972878684850667656) (lf 12470404365078758055954) (lf 16712114393) (lf 972878684850667656)) (node (lf 129205167038635) (lf 1794139) (lf 3211591) (lf 129205167038635)) (node (lf 16711622839) (lf 194620672491619) (lf 3252619) (lf 16711622839))) (node (node (lf 97316511015053) (lf 129207314784459) (lf 64329148424243) (lf 97316511015053)) (node (lf 14698111115) (lf 14564368595) (lf 139104597278908) (lf 14698111115)) (node (lf 12684992653) (lf 1810525) (lf 3424599) (lf 12684992653)) (node (lf 103916399648923) (lf 66527500755017) (lf 3359103) (lf 103916399648923))) (node (node (lf 14161240211) (lf 15906611405) (lf 68727329415253) (lf 14161240211)) (node (lf 1261718) (lf 12617996332616565440534) (lf 3350935) (lf 1261718)) (node (lf 102816619602099) (lf 123709890977949) (lf 3490145) (lf 102816619602099)) (node (lf 12685107357) (lf 1630362445917274154) (lf 131951865233436) (lf 12685107357))))) (node (node (node (node (lf 1204359) (lf 12684992669) (lf 129758144512202) (lf 1785946)) (node (lf 47830433718291) (lf 1504253957554880526) (lf 139104664576213) (lf 47830433718291)) (node (lf 53328528777233) (lf 53332287348821) (lf 3375377) (lf 53328528777233)) (node (lf 1089971177462849682) (lf 139103322218709) (lf 3342691) (lf 1089971177462849682))) (node (node (lf 110511187435657) (lf 14228750536) (lf 132507057873101) (lf 119859250413626)) (node (lf 14429905047) (lf 132506252353681) (lf 1892535) (lf 14429905047)) (node (lf 7046897705) (lf 136903762043081) (lf 3391803) (lf 7046897705)) (node (lf 31339772698647) (lf 106390194929471084095537184) (lf 3285391) (lf 31339772698647))) (node (node (lf 13624500363) (lf 14564335817) (lf 13577380161131920359472) (lf 136355548954736)) (node (lf 50031738724379) (lf 120410953375891) (lf 68727329366109) (lf 50031738724379)) (node (lf 3288703019) (lf 12765570287955625000986) (lf 3359055) (lf 3288703019)) (node (lf 16711622809) (lf 16242229475) (lf 3473785) (lf 16711622809))) (node (node (lf 936845489248239752) (lf 6241755211) (lf 16443662563) (lf 936845489248239752)) (node (lf 85837127663781805736280084) (lf 16443449557) (lf 210015311609918) (lf 85837127663781805736280084)) (node (lf 132503030833297) (lf 68725718605901) (lf 3440987) (lf 132503030833297)) (node (lf 103366643761306) (lf 13282196226605859799080) (lf 3506559) (lf 103366643761306)))) (node (node (node (lf 1006706695) (lf 4228341815) (lf 129207784521898) (lf 1966192)) (node (lf 47832446984199) (lf 6510223433) (lf 1135043461982863572) (lf 47832446984199)) (node (lf 1482921) (lf 53332287348761) (lf 3522845) (lf 1482921)) (node (lf 4094074931) (lf 139103322218653) (lf 3457383) (lf 4094074931))) (node (node (lf 1812062219) (lf 6912925767) (lf 139104396091597) (lf 133055269191766)) (node (lf 31337759301641) (lf 50033618231379) (lf 66528306077785) (lf 31337759301641)) (node (lf 15637815465) (lf 123709622493337) (lf 3547567) (lf 15637815465)) (node (lf 1515577) (lf 123709890961617) (lf 3457393) (lf 1515577))) (node (node (lf 1171471) (lf 1663051) (lf 132506990739664) (lf 1171471)) (node (lf 14698127515) (lf 1089990970819895442) (lf 14020102025498287898684) (lf 14698127515)) (node (lf 7315365933) (lf 121510733439131) (lf 3490127) (lf 7315365933)) (node (lf 33539064422427) (lf 1612345848116297766) (lf 3219847) (lf 33539064422427))) (node (node (lf 5570453523) (lf 7315628109) (lf 16309313715) (lf 5570453523)) (node (lf 846763051944411276) (lf 16443416725) (lf 8658034801) (lf 846763051944411276)) (node (lf 16174686353) (lf 68725987057741) (lf 3244381) (lf 16174686353)) (node (lf 68723570860077) (lf 136905372803273) (lf 1245208) (lf 68723570860077)))) (node (node (node (lf 2617434119) (lf 1540272) (lf 68726792478765) (lf 102266795671606)) (node (lf 12282175639) (lf 7583965201) (lf 2040051) (lf 12282175639)) (node (lf 56628540153895) (lf 66526963769417) (lf 3260711) (lf 56628540153895)) (node (lf 12148170901) (lf 794719) (lf 3309929) (lf 12148170901))) (node (node (lf 5033517067) (lf 118210990497927) (lf 1135037413930401964) (lf 133055537627226)) (node (lf 828746454143238280) (lf 50033618214931) (lf 13872528070710125199416) (lf 828746454143238280)) (node (lf 58827831877675) (lf 9150593986187843240088) (lf 3260741) (lf 58827831877675)) (node (lf 12416639157) (lf 15101264080) (lf 3391859) (lf 12416639157))) (node (node (lf 9731956871) (lf 6107521035) (lf 1085497268139327664) (lf 9731956871)) (node (lf 12550627475) (lf 6241853525) (lf 139104127525053) (lf 12550627475)) (node (lf 12685025453) (lf 120960977617050) (lf 3342675) (lf 12685025453)) (node (lf 11584834534455803985946) (lf 66528037642343) (lf 3441021) (lf 11584834534455803985946))) (node (node (lf 12013723795) (lf 14832771277) (lf 68727597867123) (lf 12013723795)) (node (lf 8117414155484147122316) (lf 12617996333166656897094) (lf 3187075) (lf 8117414155484147122316)) (node (lf 63225878470707) (lf 123709890978005) (lf 3408225) (lf 63225878470707)) (node (lf 11658617006051033448476) (lf 59930565173323) (lf 1277980) (lf 11658617006051033448476)))) (node (node (node (lf 7305658333200028598407) (lf 178126521466952) (lf 13429734148749316948012) (lf 131953610063926)) (node (lf 12282159251) (lf 123709085556881) (lf 1990887) (lf 12282159251)) (node (lf 3288670247) (lf 119311441764505) (lf 3260715) (lf 3288670247)) (node (lf 16443220149) (lf 53332555800657) (lf 3457387) (lf 16443220149))) (node (node (lf 11476787339) (lf 7047094345) (lf 62129722499121) (lf 131956831289446)) (node (lf 972878684850651272) (lf 12470512453668838203410) (lf 16711884985) (lf 972878684850651272)) (node (lf 129205167022219) (lf 51133398278219) (lf 3342663) (lf 129205167022219)) (node (lf 12416622745) (lf 194621209362531) (lf 3375481) (lf 12416622745))) (node (node (lf 97316511015049) (lf 129207314768011) (lf 1666395641519816786) (lf 97316511015049)) (node (lf 14698373275) (lf 14832804051) (lf 139104060407996) (lf 14698373275)) (node (lf 15906349229) (lf 53332555817045) (lf 3473751) (lf 15906349229)) (node (lf 103916399583387) (lf 66527500754985) (lf 3383707) (lf 103916399583387))) (node (node (lf 15944596496403) (lf 5436432455) (lf 68727329415221) (lf 15944596496403)) (node (lf 1261710) (lf 14564384979) (lf 3449251) (lf 1261710)) (node (lf 133603213615283) (lf 139103053766869) (lf 3514795) (lf 133603213615283)) (node (lf 16980091067) (lf 1630361895557480490) (lf 138548935098396) (lf 16980091067))))) (node (node (node (node (lf 1204363) (lf 16980091053) (lf 129758144512170) (lf 1835104)) (node (lf 47830433718279) (lf 1712209) (lf 134706483601589) (lf 47830433718279)) (node (lf 53328528744465) (lf 66526426882133) (lf 3490065) (lf 53328528744465)) (node (lf 1089973376486105234) (lf 123709890928797) (lf 3359079) (lf 1089973376486105234))) (node (node (lf 900812294115631238) (lf 1630279) (lf 132507057873069) (lf 128655343566906)) (node (lf 7896026202252887867526) (lf 1008921229187940496) (lf 1761463) (lf 7896026202252887867526)) (node (lf 11879653543) (lf 119311441666201) (lf 3522875) (lf 11879653543)) (node (lf 34638307581975) (lf 106390194929471084095471648) (lf 3375473) (lf 34638307581975))) (node (node (lf 15944059559947) (lf 15638077641) (lf 132507057856721) (lf 138554572243056)) (node (lf 10537361555) (lf 133605361344659) (lf 14020102025498824900700) (lf 10537361555)) (node (lf 7315234859) (lf 12765570287955624935450) (lf 3408207) (lf 7315234859)) (node (lf 9150418326558640242840) (lf 1892455) (lf 3506553) (lf 9150418326558640242840))) (node (node (lf 1812127763) (lf 7315497035) (lf 16443662547) (lf 1812127763)) (node (lf 85837127663781805736230924) (lf 14564368533) (lf 8658067577) (lf 85837127663781805736230924)) (node (lf 11879653521) (lf 68725718605853) (lf 3473755) (lf 11879653521)) (node (lf 102816283967642) (lf 136905372803303) (lf 3539327) (lf 102816283967642)))) (node (node (node (lf 1543626759) (lf 12685090993) (lf 1941613) (lf 1982578)) (node (lf 10268893331) (lf 7583965257) (lf 1135043461982863540) (lf 10268893331)) (node (lf 1482925) (lf 66526426882121) (lf 3178789) (lf 1482925)) (node (lf 4094107701) (lf 9298154428528259072156) (lf 3506535) (lf 4094107701))) (node (node (lf 2885804043) (lf 5839052807) (lf 139104396091565) (lf 126458467762266)) (node (lf 84628054252200188107210760) (lf 63227757764691) (lf 66528306077753) (lf 84628054252200188107210760)) (node (lf 12416524425) (lf 136904298930377) (lf 3178821) (lf 12416524425)) (node (lf 66524279136309) (lf 123709823844560) (lf 3482023) (lf 66524279136309))) (node (node (lf 1140973579) (lf 6107537483) (lf 132506990739632) (lf 1140973579)) (node (lf 120407060603027) (lf 1744981) (lf 139104664527069) (lf 120407060603027)) (node (lf 11879686315) (lf 121510733373595) (lf 3539279) (lf 11879686315)) (node (lf 32439015923739) (lf 1612345848116068390) (lf 3375485) (lf 32439015923739))) (node (node (lf 10134659219) (lf 14027432139) (lf 16309182643) (lf 10134659219)) (node (lf 990878240020267148) (lf 9003002018649834406036) (lf 8658034785) (lf 990878240020267148)) (node (lf 1080961228892078224) (lf 53332555702301) (lf 3342685) (lf 1080961228892078224)) (node (lf 68723570860061) (lf 136905372803241) (lf 100065759117336) (lf 68723570860061)))) (node (node (node (lf 9597689991) (lf 1507504) (lf 59930564993069) (lf 117659958689846)) (node (lf 14429659287) (lf 62128917192777) (lf 2040039) (lf 14429659287)) (node (lf 56628540137479) (lf 66526963769369) (lf 3326247) (lf 56628540137479)) (node (lf 12685090997) (lf 778331) (lf 3342697) (lf 12685090997))) (node (node (lf 9597722763) (lf 1646665) (lf 1135039063399170220) (lf 136354072559706)) (node (lf 972861642219094152) (lf 63227757748243) (lf 13872528070710125068344) (lf 972861642219094152)) (node (lf 58827831861259) (lf 9150562459341049888920) (lf 3293509) (lf 58827831861259)) (node (lf 12416639145) (lf 1859683) (lf 3424627) (lf 12416639145))) (node (node (lf 79174434898054) (lf 7181262859) (lf 1990771) (lf 79174434898054)) (node (lf 14698111123) (lf 7852499029) (lf 139104597410012) (lf 14698111123)) (node (lf 11879686285) (lf 120960977551514) (lf 3359063) (lf 11879686285)) (node (lf 11584834533905444192282) (lf 62129454243913) (lf 3506557) (lf 11584834533905444192282))) (node (node (lf 14161207443) (lf 15906513101) (lf 66528306159701) (lf 14161207443)) (node (lf 990895282651824268) (lf 12617996333166656897046) (lf 3293443) (lf 990895282651824268)) (node (lf 63225610002451) (lf 123709890977997) (lf 3440993) (lf 63225610002451)) (node (lf 12685107381) (lf 1630362445917470794) (lf 100066027552796) (lf 12685107381)))) (node (node (node (lf 40133852274697) (lf 1679561) (lf 13429788191944845393964) (lf 133053121708086)) (node (lf 14429642899) (lf 132506252353737) (lf 1990871) (lf 14429642899)) (node (lf 2751782921) (lf 123709622509769) (lf 3326251) (lf 2751782921)) (node (lf 9002857885867424759956) (lf 53332287299617) (lf 3178861) (lf 9002857885867424759956))) (node (node (lf 13624270987) (lf 99135754527527676485877768) (lf 13577380161132188991568) (lf 131957099724906)) (node (lf 1269787) (lf 120410953392339) (lf 136905641238745) (lf 1269787)) (node (lf 102266125508746) (lf 51133398278171) (lf 3424585) (lf 102266125508746)) (node (lf 16711622837) (lf 194621209395299) (lf 3408249) (lf 16711622837))) (node (node (lf 114908697059465) (lf 119860459298954) (lf 1666395641519816754) (lf 114908697059465)) (node (lf 120409073868947) (lf 16443416787) (lf 1056863) (lf 120409073868947)) (node (lf 1450033) (lf 53332555817037) (lf 3490135) (lf 1450033)) (node (lf 102816351084699) (lf 66528037642313) (lf 3408255) (lf 102816351084699))) (node (node (lf 954862087250813074) (lf 1504253957957566534) (lf 68727597867093) (lf 954862087250813074)) (node (lf 1228942) (lf 14430134423) (lf 3482023) (lf 1228942)) (node (lf 133603213631667) (lf 121510733455517) (lf 3539297) (lf 133603213631667)) (node (lf 139100906021021) (lf 130307900334283) (lf 1490998) (lf 139100906021021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192e148839504fd 0x161a326c2450449 0x2fc0f1464f8bba 0x194e2e185c08ca3) (w 0x17042d5c5c30b55 0x89232bc4450cab 0x170c2bb4659864e 0xea432ec5c10cb7)) (q (w 0x19861ea84b28cbf 0x198e28185db09c9 0x15ca332c5dd0b79 0x17742ed46678bba) (w 0x19ae27285730cd3 0x1442327c64f0b79 0x87408485370ae2 0x19a633485bc8cdb))) (q (q (w 0x19c6330866f89ca 0x1932290c6650a41 0x17742d3466584de 0x168233ac5db0ce7) (w 0x87420f85330b76 0x141e2be85068cef 0x139232bc6570cc1 0x14042f346798bca)) (q (w 0x41c1d4467b89ca 0x604004467d8532 0x12040f584c88cff 0x19cc2c341eb89ce) (w 0x19542204673887e 0x139c20883d50972 0x19460f486508d03 0x1a0e0a8815309b1)))) (q (q (q (w 0x1992342c4230899 0xd541d883b305b6 0x6f4088468786ae 0x17442e985748d13) (w 0x1a3604b80fe8d17 0x1a3e301809701f5 0x1a461918097016d 0x15ea281c5030b9d)) (q (w 0x16bc2a546938afa 0x1a5e0b482168d2b 0x153234cc29f0769 0x17742b0469b8afa) (w 0x149234ec5730ac3 0x15842e745258ba6 0x1a862f084e48d3f 0x89233dc67b0a45))) (q (q (w 0x852351c389070a 0x81c26e86a582b2 0x1a260e086888d4f 0x18aa18ec31d0cb1) (w 0x22315c3970732 0x1aa606b865981b6 0x155a355c5c30ab5 0x1abe2de86ad8bba)) (q (w 0x894248827709ad 0x1ace2d785e28d63 0x1ad60dc80950169 0xbe435bc6ab0a91) (w 0xe061c082248d73 0xbe435dc6ad0ae5 0x1afe2e985d08d7b 0x852360c52f0439))))) (q (q (q (q (w 0x13ec28946c3840e 0x23c07d44fb8212 0x22362c0d50a27 0x3ea363c0d901aa) (w 0xe4c1d346c981ae 0x1b362ee85448d97 0x174c2b146cf8ae6 0x202369c5590da3)) (q (w 0x1bc0cd82eb01d6 0x2f405d83b101d7 0x1c407480808dab 0x1b5407d82e70336) (w 0x6e410980950d6a 0x17962be85e480e3 0x184227fc4ff0b59 0x10da2d6c6030616))) (q (q (w 0x17742cc46b584ee 0x23c32c45998b7a 0x196607f80fd0126 0x42e085810f038d) (w 0x16ca2dbc5c30b6d 0x9c413046d58bba 0x3ea36bc35506b2 0x140c2d946d9813e)) (q (w 0x7bc22f85038996 0xeaa2d9c4df02ea 0x65c10543ab8cba 0x132c27e85d48db7) (w 0x27c00444fd8b82 0x71a36fc0a30dbb 0x65c0f146e1894e 0x1afc2df46e38322)))) (q (q (q (w 0x3f405186c68dcb 0x27c36446e781fe 0x1ba604180fe8d93 0x143c375c5cb09e5) (w 0x12da376c1090002 0xc5c25b46ef88ee 0x16d62e985b48de3 0x18b21cac3950c0d)) (q (w 0x187a316c6170942 0x187e31684a7093e 0x13ce27a84f30001 0x16a227ac0cd01f9) (w 0x7a410945a98d7e 0x138c0ba81d68c5b 0x1406280852683af 0x3ea379c4750995))) (q (q (w 0x6c437846f58106 0xeae18b83ab0de3 0x103237bc371098d 0x103237cc0410086) (w 0x135a37dc03d007e 0x7a426d46fd88e6 0x108c26b46ff88e6 0x125c24a83c48e03)) (q (w 0x128425283c48e07 0xe061be83808e0b 0x1a0a383c6a906b1 0x1242341c10f0922) (w 0x244180470985ca 0x103c37e470b863a 0x1a0c0a046fd88ba 0x1c3606f83548d07)))))) (q (q (q (q (q (w 0x135a2cec5af0b39 0x1242387c4dd033a 0x1c4626e84d7033a 0x166a389c17503a5) (w 0xb041a8459b8ba6 0x23c004471586fa 0x103c22647178126 0x1c6e17484dc8e33)) (q (w 0x14bc2a8c5cb0aa1 0x15062e585408e3b 0x110a38fc1fd09b5 0x1044266472182be) (w 0x1c9635685a68e47 0x162a393c4110885 0xddc11247298b86 0x1cb618c83b08e57))) (q (q (w 0x892397c04101f9 0xdd41d8473185c6 0x114409683f08e67 0xb941d84735889a) (w 0xc6418f82248e6f 0x1cee19782248e73 0xeca39ec7390601 0x1caa39fc27104de)) (q (w 0x174c2ac474186ea 0x1bf637e83f68e87 0x1a9635a815d0d49 0x1ad610b81970429) (w 0x14ba3a2c3970c09 0x1bae10e80010dd6 0x134e269819d0925 0xe3a31bc3970c6d)))) (q (q (q (w 0x8923a3c1fd03f6 0xe5c30c4749853e 0x17ce1cb85f28c33 0x1d2e1da82750761) (w 0x1d3610f8223066e 0xec23a7c3990c05 0x135a3a8c3b3048a 0xa641d4475385ca)) (q (w 0x22425085fe8eab 0x1d662be85b08eaf 0x184a3adc37909b5 0x9c41aa475d89b6) (w 0x19a425b475f86b2 0x1d8623a866989ca 0x177a335c66b0749 0x1d8e27283430da2))) (q (q (w 0x1d9624f84a30789 0x1d9e12782550dd5 0xd541a8804304c1 0x10d613d84348ed3) (w 0x73e1fe81cf08c5 0x3741ac840303cd 0x1db60b4844e8ed7 0xfda3b7c6cf0741)) (q (w 0xab437547718822 0xcb41124773856a 0xcac39d47758662 0x1d2614d87488e77) (w 0x114c22681590869 0x89413b8408886b 0x12e2204c2450cca 0x197e1ea83170cbe))))) (q (q (q (q (w 0x19403180170051 0x1961b083468053 0x1a761a2869d0749 0x10fa3acc7590af5) (w 0x15a3bbc3d7052e 0x19ec0d446fb8df6 0x1b3e367827e8cf7 0x16bc3bcc5e309c9)) (q (w 0x108c309477b8a96 0x13b4273877d8c1a 0x156c32d83a48eff 0x1e060b382168cb7) (w 0x1e0e2c183bf0795 0xbe23c2c2090425 0x3d42fa47878346 0x131c264836703d2))) (q (q (w 0x13942f2855e81eb 0x1e262ef84e48bcb 0x1e2e33f8153027d 0xd8c30981ff0be9) (w 0xd843ae878d86c2 0x1e461b0866a8f1f 0x177a3c7c35b0f1d 0x13943c9c5d10ba6)) (q (w 0x14e629c821c8f2b 0x6b405580b90bd9 0x156425b83a505f2 0x17442e985bf0aea) (w 0xbb43098361098e 0x2ae23982e5090a 0xea41b082910ef9 0x1d0c17c477d874a)))) (q (q (q (w 0x2ac26380830ba2 0x11cc242861306c2 0xf440d382f88157 0x17742c785570e87) (w 0x1e5e2bd85730afa 0x16323ccc3b70819 0xf541e584e50d66 0x54c3cc46b38c1a)) (q (w 0x1e6e14383ae8f33 0xf541e5864f0971 0xf2a327c6090c1a 0x15f42eb46738ce6) (w 0xe8434584c68f3b 0x11cc242861306c2 0x103401e878a8f3f 0x199c1d0478b88da))) (q (q (w 0xa4433946678bb6 0x15f42af467387aa 0x13943c984cc8f43 0x156c04182f88f27) (w 0x1e8e2f085c301fe 0x19fa3d2c39709ca 0x83430087a7827a 0x11c4206878b0f4a)) (q (w 0x1dca3d4c4a10bfe 0xa241468255011a 0xa0c14282f905ea 0x1342be854d0abe) (w 0x1e9611687a50cf2 0x1b1c0f347ab872e 0x1eac3d6c20d0c02 0x17fc3d4846d0802))))))) (q (q (q (q (q (q (w 0x103c2d680ab0942 0x1844301822d072e 0x1ea61b385f48157 0x169c21f82870769) (w 0xf541e585870bba 0xba41d847af8606 0x1c09f47b185ca 0x136c0c981d90306)) (q (w 0x10340a984370d46 0x135435247b388e2 0xcb41da82130762 0x193c0d681b10bda) (w 0x17fc11187b3076e 0x4fc37c80fc89ab 0x11c4206878b0f4e 0xed4143827e8f17))) (q (q (w 0xf6c19687670f4f 0x22404683cb0bda 0x170c17c858b0116 0x15f42f0854d0abe) (w 0x8b4167867909ca 0x10043d6808d872e 0x109c3c583b708da 0x184411687b109aa)) (q (w 0x180c24a80ab0c0e 0x17fc3048605093e 0xedc3d7478b8942 0x88c207860d0f66) (w 0x1ebe15a87668f5b 0xed42258689042d 0xec417487ad084e 0x1e2c18183110bda)))) (q (q (q (w 0x184405586070942 0x127c301822d092a 0x2ae38386090c0a 0x2f4383c12b0221) (w 0xf4c2f6842708a6 0x12cc378860d035a 0x174c2df8661096e 0xd8414384c70ba2)) (q (w 0x121c239840f0f3e 0x121430982ed05ca 0x198432a843e890f 0x1956304860d07aa) (w 0xe42a6879d01e9 0x97c116827f0df2 0x121c30383af050e 0x9343048223081e))) (q (q (w 0x180c25085ff07fe 0x18ac30284950c22 0xbb41728473093e 0xe6242861305d2) (w 0x16b407ac3b10c0d 0xb94174803905db 0x3ea01cc495093e 0x1536004807900ea)) (q (w 0x1be4378c03f01f9 0x7f4300478b8a9a 0x11c23cfc20d0f3b 0x2ac1ff80390f16) (w 0x148e29685228073 0x1e2e04481b10cf5 0x1e9a3d6c1ef0be9 0x1a8c1d847a7845a))))) (q (q (q (q (w 0x8340f787928f67 0x17d4238867f0c02 0x1ed61ad837f05d2 0xd52176c30305d9) (w 0x1ed63a787b50d52 0x12141aa807908e1 0x243da861306fa 0x127c2ff803904ba)) (q (w 0x103c05583ff0942 0x183411686728073 0x7bc0e940ab8c0e 0x18442d6848686fb) (w 0x182407a862b0c0a 0x125424f84a10bfe 0x17d2243c2e905ca 0x177406685cf0dee))) (q (q (w 0x180410684e50bb6 0x19ce309840f01ba 0x1bde17c85af0ab9 0xd543a7867301e9) (w 0xb9424282e9090e 0x127c25085ff08e6 0x19ce3ac83a0890f 0x1e3c3dac291087e)) (q (w 0xedc2068153027e 0x103c30680ab07aa 0x1ede30380030c12 0x8523dcc09301f5) (w 0x5f40ec811102d2 0x11b4206813f03b3 0x18a3ddc4270006 0x7ec0b680550096)))) (q (q (q (w 0xa1c14981e10bd2 0x1e5c10683a10c02 0x11c41db84010f56 0xc304822d0f76) (w 0xd8421384a10bfe 0x16b43db84230c26 0x125430884870c56 0x88c01c849f0c06)) (q (w 0x85a025c6050c0e 0x97c0254063835a 0x12e01c80030446 0x1284304822d09a9) (w 0x121c24a86110c06 0x103226ac04b093e 0x1d0a0ecc47103b2 0x13322c4c5590b12))) (q (q (w 0x16241b385d30ba2 0x79c0f480cb0bea 0x11b4200808d03c2 0x184420781d9076e) (w 0x184c1168427092a 0x180c25085ff0846 0xedc04641d9893e 0x180409f820d081a)) (q (w 0x182426a842703b2 0x180c25085ff0006 0xe424384950c22 0x12c24f862b0c0a) (w 0x3fc00b80b6811b 0x17b41d882eb0126 0x180c04683030622 0x127c01c84950c22)))))) (q (q (q (q (q (w 0xc111825f0096 0x1e6421b404b8072 0x236304840f0156 0x11b420681df027d) (w 0x7bc0f086008157 0x162427241d983d2 0x13342e885d30bbe 0xedc20081d9045a)) (q (w 0x23421380ab08e2 0x17d430383950b5a 0xd6c1bf83750c26 0x103c1ac83510e2a) (w 0x17fc00186090446 0x184424f86030942 0x12c01c8487092a 0x2ae18183b0811b))) (q (q (w 0x224081865b05f1 0xdfc3dc85f50bda 0x17fc06e835506b6 0x77e026865883b3) (w 0x178c2d7854b050a 0x8343c584e50bda 0x17fc2d681d90c02 0x17b20ecc6110c06)) (q (w 0x6543c582ef065a 0x3743008183041a 0x764303837506aa 0x11c43a78171045a) (w 0x12c046824d07fe 0x17fc3018611090e 0x14250849f092a 0xe624e86090072)))) (q (q (q (w 0xe43bf84950c21 0xd842d687b48073 0xecc303404b89d2 0x184430283d50096) (w 0x127c24a83510c56 0x9ec139840f0c12 0x184c212860d04ee 0x127401c82250852)) (q (w 0x10fc39282f48073 0x12e2788291045a 0x2fc07180f10be9 0x1df4266834503d2) (w 0x170c2b985cf0aca 0xbd42ab855b0bba 0x9dc1d7408d845a 0x37430040e384f6))) (q (q (w 0x9ce33a84e4832b 0x14ba177c0550d8d 0xefc10e85810b96 0x19841e5828f08fe) (w 0x169c2de858f087e 0x155c2af85dd0afa 0xdfe11683d505ea 0x10fa243c3d50795)) (q (w 0xbd4145855b0b56 0xdfe1ea822d06fe 0x87226ac44b042d 0x16a4263452f8a66) (w 0xbb41bf4533887e 0x10a413d86130e9e 0x180c304840f07e6 0xbb630686110efe))))) (q (q (q (q (w 0x180c20785ad0095 0x1824308860d07aa 0xb6c16e862b01ea 0x115c17682250582) (w 0x127c24e80390556 0xd84046404b892a 0x180c304840f0b5a 0x18ac07a86110efe)) (q (w 0xb8416d82dd0c0a 0x109430982250582 0x127c24a804b0846 0xe601c82ab093a) (w 0x652025c48309ad 0x1a8c025408d841a 0x13a427886130c0e 0x1d9c04582fa8097))) (q (q (w 0xbbc07f40f58ee6 0xddc1a8419581f6 0x15c43c142ed84b6 0x43b984f707ae) (w 0xbe412a82b5001e 0x155c325828305ea 0x15f42ee858f0a8a 0xe4c1d0857b0ae6)) (q (w 0x1e8a177c291045a 0x16bc2a58283009a 0xeca1bfc22d0bc6 0x1aec1d04393850e) (w 0x14dc10e44f785f2 0x157e0a586768a6f 0xf2c1e8812107c9 0x16ae33384e487cb)))) (q (q (q (w 0x5415a82ad0ecd 0xf4413f82f507b6 0x163c2a285570796 0x15ec2b9857d0bba) (w 0x8b427783a109ee 0x155e38e821c89ef 0x15f42b4457b857a 0x38607083588ad3)) (q (w 0x18322bec76f0c95 0x1acc304458f8ce2 0x163e2c786088ba3 0x17fc2efc20d0c01) (w 0x1014022825e8cb3 0x121c306465b880e 0xa242bd44878c12 0xf2c13f806b07b6))) (q (q (w 0x162c2a582f905ea 0x178c2e185af0ab6 0x135a2bdc22d0bc2 0x19d62428667870a) (w 0x139c27786130c0e 0x1ace26b86128cef 0x13dc35dc35b06c2 0x1c5c397840a89ef)) (q (w 0xa0c0ca824d009a 0x17b414382a90f4e 0x88c1818311076a 0x1e1c25c4195845a) (w 0x15742a481950d8f 0x16bc2e186010b7a 0x16342c5820d0bba 0xedc24385d10b0e)))))))) (q (q (q (q (q (q (q (w 0x88c2ff833b0cb6 0x182430683d5045a 0x4cc0b881d0832b 0x14b420384710a4e) (w 0x13942e885e7076e 0x3742fa860103de 0xdd41aa808d019a 0x12842ff81950c0a)) (q (w 0x199c30984950c22 0x127c301822d0072 0x2fc1a241958c12 0x1443b980fd03a3) (w 0xa0c12a824f009a 0x170c2b3854904fe 0x149e2c6858b0b5e 0x44434481f7033d))) (q (q (w 0xf4c227876d02c6 0xd6c17585270796 0xc3c18880ab0bda 0x1574363419f845a) (w 0x16342ee85af0b7a 0x161e11683cb0b0e 0x45c1a387af0689 0x149e116852707a2)) (q (w 0x2fc29380cb0f51 0x58c08881f703c6 0xf4c1ed844f0eda 0x16242e985630b0e) (w 0xb3c1068601033e 0x3d20cfc5ff045a 0xf6c08b8255049e 0x152c1e583d104fe)))) (q (q (q (w 0x170c2d7855b0b16 0x67c27285e10bc6 0xcec32d83b708da 0x125430884a10bfe) (w 0x199c30982cf0446 0x3d624f8603045a 0x934046877b04fd 0x18141ba835106aa)) (q (w 0xa9414385e901ea 0x182411681950e6a 0x127c30184a10bfe 0x1bda07ac039092a) (w 0x121c327858d0346 0xecc17183b4832b 0x68e1db84f6833f 0x11b619d865b0522))) (q (q (w 0x1832243c79f0bfd 0x180c304803908da 0x181c2d682230c22 0x11b624f849501ea) (w 0x68e19d81a30cb5 0x149e06581fb03c5 0x68a2a5c3d3089d 0xe42368735050e)) (q (w 0x88c30886030c12 0x125407a86070b5a 0xa442be41a3893e 0xd54126835b045a) (w 0x1744308446d86b2 0x127c301822d092a 0x764004455b8c12 0x1be4126817100f2))))) (q (q (q (q (w 0x156c1db840508e2 0x1834236808d045a 0x127c30184950b5a 0xe425085ff0c12) (w 0x68c30280f50c0e 0xe8411686ce80f3 0xd641aa824d06b6 0xd6c1d0446d811a)) (q (w 0x1774126857306a2 0xedc27285db0af6 0x11b4167861108ae 0x180c24a85ad0c0a) (w 0x11b625085ff093e 0x9340b881d90a99 0x101c2028471008a 0x181424a84a108da))) (q (q (w 0x182424f8603045a 0x68c03c8735050e 0x125401c80f50c0e 0x2ac13a83b480f3) (w 0x1cfc20240f58606 0x6562ff8195076e 0xdfc2e5828f0d81 0x174423f83bf0b02)) (q (w 0x182411684e50b1e 0x1a8c26b41a38c1a 0x68e0ca81a283b3 0x8b413183f301ea) (w 0x1d2439a437f8c12 0x764309837f08db 0x180c250803908ae 0x89424a8611093e)))) (q (q (q (w 0x1aec177437f80f2 0x1834131860307e6 0x8b42e842ef8c12 0x101404683b70a9b) (w 0xbbc302825b0ebe 0x1812177c6030c12 0x10141a883b709ee 0x1cd4143826f04ea)) (q (w 0xdfc30385ad05de 0xe422b8079044a 0x180c25085ff0c12 0x1e624a8611093e) (w 0x19c2177c22d04fd 0x89411680f5032a 0x1284304860d0f62 0x11cc24a86110c06))) (q (q (w 0xe424f874f00f2 0x1cd43d8874881eb 0x1d3c03c849501ea 0x192a07ac039093e) (w 0x170c2a48195845a 0x93423986610b82 0x17d41b883a086ff 0x15142ee80cd0ae6)) (q (w 0x97c116835504fe 0x12141748613049a 0x1cd4143826f044a 0x181c2d6837f0c1a) (w 0x101c202804501ea 0x182401c807908ca 0x1d3c24a86110c06 0x11b43034079893e)))))) (q (q (q (q (q (w 0x13b427786770c1a 0xe424a861100f2 0x6ec2ff4079893a 0xdfe35782f481eb) (w 0x1842232c1d50c01 0x134a025c04b09da 0x13b4330446d85d2 0x1961c8806489a7)) (q (w 0x1d5227bc4f10cf9 0x13bc1d5454589e2 0x156e1c887908757 0x197a1c8c3910d39) (w 0x138c3cb456389de 0x627c80008af7 0x42227cc50f0211 0x14c410e41098a22))) (q (q (w 0x87629a821c8a1f 0x139211fc53f047d 0x170c11f44e58bce 0x14262968508847f) (w 0x1432285c52d0a15 0x172c2c0450d8a5a 0x14662e585188a23 0x164a287c5cd0a1d)) (q (w 0x16ec297452d8b76 0x14562d285148a5f 0x87228ec5a50a39 0x15c429b421d8b4a) (w 0x145e29585168a63 0x228fc52b0a3d 0x13ac2ad40018a56 0xb7416d83b08a57)))) (q (q (q (w 0x14c229ac079044a 0x134a187c30f060e 0x2ac0d1437f86fe 0x9bc138822d0e6a) (w 0x1014309874f09ce 0x11ac0ec86030c22 0x1284233849f092a 0x115c304853504c6)) (q (w 0x127403c803907e6 0x68e12982ee8157 0x103c20881d90c25 0x2ac30583d5087e) (w 0xbbe368854683b3 0xa1c12981a3068e 0x3141da80ab0c16 0xd6c17183870bea))) (q (q (w 0x14d614381a288d7 0x183207ac20d01e9 0x14de143829b03b2 0xe2c1a280c50be9) (w 0x14d41d9453f86b6 0x15c612987628ab7 0x134a2bec42d0e69 0x1eb426545818dca)) (q (w 0x43c02081408b0f 0x11b424981e303c2 0x19441a240418d46 0x173c36885898996) (w 0xfea2c5c6630f12 0x13241a481cd839a 0x1e242e786d10b36 0x1abc17b458d8cc6))))) (q (q (q (q (w 0x12c3064593896e 0x422025c2770536 0x1054209811b061e 0x132c26681110902) (w 0xf40f281e903f2 0x20c00c805705f2 0x183407d80fd054a 0x169c1a381d9017e)) (q (w 0x1b3436886bf0d56 0x8b40d185470a92 0x1254308860304a6 0x182c302849f0c56) (w 0x8940cf82870156 0x14d4305417d82fa 0x18ac30286030156 0x5f430041d9893e))) (q (q (w 0xba4309847108d6 0xf0c1ad838505ba 0x18ac11286030c12 0x11ae0558605093e) (w 0x3c60fd80cb01e1 0x1804302836702f9 0x5f625085ff041a 0x17d40be871f0c25)) (q (w 0xb6c172847101e2 0x8341d8860105ce 0x17fc05583c30c12 0x3c623582250942) (w 0x11c42f681710f15 0x7641d782db065a 0x3c43bc86950e6e 0x17fc30483c308d6)))) (q (q (q (w 0x125430886030942 0x2ac24f862b044a 0x5c4155847081e3 0x1b4412981d30692) (w 0x14d42a785470a02 0x3140cf849f0c06 0x7f410486010bea 0x1a8c24284db03d2)) (q (w 0x3c427084e70c26 0x182430586050c56 0x184424f80ab0786 0x12e2078c225092a) (w 0x2ac3b4417d8ca6 0x3c411283750582 0x15940d6817c81e3 0x2fc0ed83470426))) (q (q (w 0xbe435b828482fb 0x3ec07e8083009a 0x5f4020847083b3 0xc0c36282c903b2) (w 0x8343a5874d0c02 0x88c25085ff0786 0x18341ea835b0c56 0x1254308827b0e6a)) (q (w 0x2ac305860504a6 0x180c0788275045a 0x1dca020c609093e 0xd0c08b828f005a) (w 0xf3c21f8285068e 0x1ca42d386950ad2 0x1a8433187790cf2 0xf54129822d0082))))))) (q (q (q (q (q (q (w 0x1cd4309860d0822 0xd6c13d86a304ea 0x180c25085ff0c12 0x3c413184950c22) (w 0x182c302849f0c56 0x69c1e740418156 0x8b4355872905f2 0x14d4306854907aa)) (q (w 0x1d2c1d983030536 0x1a542ad41178bfe 0x182402081170ef2 0x125430886030942) (w 0x181424f862b01e2 0x1832020c0ab0c16 0x139c27686130afa 0x3c424a86110096))) (q (q (w 0x17fc04686868097 0x119c13985368157 0x127c13783510e9e 0xddc05584950c22) (w 0x1041bb83b30942 0x10630480f10096 0xd1c02680bf01f9 0x19e434a85690502)) (q (w 0x1de2025c2530ef2 0x182c30687710b3a 0x3f401b80ee81e3 0xd943b940c98192) (w 0x3f405f83470692 0x8bc114804d009e 0xa9413f82810bd2 0x1fa027c3b3050e)))) (q (q (q (w 0x3bc079806f0336 0xf40a0406f81f6 0x78c0f3811783f2 0x58c088417d81fa) (w 0x84c10a81c1037a 0x7660d88668834f 0x182c30684110f25 0x98e208860c83b7)) (q (w 0xd42139c59b07ed 0x1274020428f84de 0x182c207865a85cf 0x18341ea85330822) (w 0x183c23a837506b6 0x182411283850c26 0xd9614382e7078a 0x17b2233c5b70a91))) (q (q (w 0x180c25483110372 0x8c4141446b8c22 0x1d9a2adc0510a6f 0xd141a3857d8572) (w 0x28c37d45a5872e 0x169405f80fb01fa 0x12dc1ed846b0ab6 0x1b342b08653096a)) (q (w 0x85c2e785d5035a 0x196c207844b098e 0xf14307861108ea 0x182415285e9050e) (w 0xd0a235c605072e 0xacc29a855b85de 0xa022d7c253072e 0x5c4026845f08ce))))) (q (q (q (q (w 0x9fa233c17d01fa 0x28c34a873d044e 0x3641a380090ace 0x180423380bf01aa) (w 0x180c25385ff041a 0xee402582530b5e 0xd6c167846b0c16 0xb9c307847505ba)) (q (w 0x182414383850c26 0x18143088365072e 0x8921b2c22506ea 0x1a7c1a24467833e) (w 0x16ee36982f688d7 0xd9423345c1868a 0x16e42b4834486cb 0xedc07e845d017e))) (q (q (w 0x854154865b00c2 0x132c20881e90c16 0x180c159835b098e 0xd9430686a50946) (w 0x1814308861308ea 0x183c112838506ea 0x196c0be406185ce 0x3141db81710c02)) (q (w 0xd1422e8461017e 0x1842e785610daa 0xacc2fa835b0d4a 0x184c23a84a30c06) (w 0xd941c283870c22 0x183c11283750c0a 0x1e54265406185ce 0x170e04182fa88cf)))) (q (q (q (w 0x1861128061033d 0xc442c9c0890b25 0x84c0d381ad0bda 0x3f400c86fa8b97) (w 0x94c1db860b01f6 0xd141a1845d017e 0x132c2e785610daa 0xacc23a85cb03d2)) (q (w 0x128c25286030bfe 0x184c302835b054a 0x1d14030819f0e8a 0xdd41c2861106ca) (w 0x186173860f044a 0x68c12982730a8d 0x196c30583b90822 0x184c35282738c0a))) (q (q (w 0x183c24c86030c1a 0x18241e2819f050e 0xb9c1128375070a 0x1d14030849700c2) (w 0x4421b2c22506ea 0x13042a3c1bf0386 0x196c22384270b97 0x182430285af0c16)) (q (w 0x1264301819f092e 0x125c1e2837506b6 0x89417482e306ca 0x186173860f00c2) (w 0x7bc062846b0995 0x11741fa84c686cb 0x158436a86bf0686 0xfd623a85bd0b7e)))))) (q (q (q (q (q (w 0x14ca07ac0f50c01 0xf141ea865b081e 0x183c23a833b0c12 0x16d40b8846088d7) (w 0x10da2c5c7890b16 0x1841d8415382a6 0x173636883488b6b 0x135c2e9c40f087d)) (q (w 0x11d42ae861309fe 0xf54116837f05ea 0xf840a4866c8bb7 0x110c26481eb07be) (w 0x17762d385cf087e 0x178623a84110ca9 0x178e140802d0691 0x18222c9c1b10b25))) (q (q (w 0x17fc252870504e6 0x130c23a86a50b26 0x1822139c2870c1a 0x136c24384a50bb6) (w 0x183419d82730c26 0x17fa139c2870566 0x164c2c785db894a 0x1a404386ec8bcf)) (q (w 0xbdc1f08035028a 0x10fc0ea81d30692 0x149436887a10886 0x198c3c486790b4e) (w 0x7f42fa8601018a 0x184c23c860d0412 0x7a415985e708ea 0x184c26d84d7081e)))) (q (q (q (w 0xa1c13985e708ea 0xc0c3088061033e 0xacc19685ed05ca 0x8942da83190c06) (w 0x12da01ac2e70c1e 0x42cb406989fa 0x6b426a865a84e7 0x16f429a84b70c16)) (q (w 0xbd42ae86ad0d2a 0x12943828609045a 0x135619d85930bfe 0x80c10b81b70221) (w 0x135c26d844b090e 0x135423a86130d4e 0xb941818061033e 0x180c159832d0bda))) (q (q (w 0xb9c30782250632 0x11d43808612890f 0x3142e6878889fb 0x182c2fa860104a6) (w 0x136c211820903fa 0x135423a861309ae 0xb941818061033e 0x180c159832d0bda)) (q (w 0xb9c30782250632 0xd430885b5090e 0x67e2518608806b 0xbd41fb859d0ab9) (w 0xacc129822d0772 0x13562f0860c890f 0x284154805501fd 0x10c1d980d70012))))) (q (q (q (q (w 0xd5404685ff06a2 0x18411285b505b6 0x134c2cc87708553 0x181229ac4750772) (w 0x162154c0350552 0x6b4056821702be 0x2b427e84b6815b 0x28408080ff009a)) (q (w 0x194c00485f505f2 0x35c06685090d56 0x8b413f854f0a92 0xa1c15287690bd2) (w 0x2ac25286090766 0xd541a88043049a 0xcb417286030bda 0xec4181831905b6))) (q (q (w 0x184403082250552 0xd430282e70c1e 0x17fc04c80b68087 0x180400481750042) (w 0x182a010c0d301a2 0x7642ed4099880a 0x1bb2050c4750b1e 0x5cc0a2802f0026)) (q (w 0xa0413f83e102f2 0x10fc22181d303aa 0x19e42d385010d36 0x103c300866309ca) (w 0x1d6c26b81e903fa 0xe4c30680a10c26 0xd5405f8351049a 0x17fc0ba878a8157)))) (q (q (q (w 0x18041168609094a 0x19e434d80dd04fe 0x9341aa83b3050e 0x180c056c5ed06a2) (w 0x16d418c82db065a 0x89401a86050086 0xb9c307861100c2 0x1c2c04d8008806b)) (q (w 0xec418c874e8087 0xd60308225006a 0x1ba2030c36706c9 0x1aac14082f7009a) (w 0x3462b385650d2a 0x106433640d38692 0x57c22241798836 0xa960d684af042e))) (q (q (w 0x85c109815502dd 0x16f415284b88553 0xa962de84b30b4e 0x852196c0bf0de9) (w 0x16d21b2c16303f2 0x12be11280350656 0x4fa27ec24d06a1 0x11d4359450983ba)) (q (w 0x1d2c257454988e6 0x157638786b08a9f 0x2c607d80b101dd 0x85c0aa812b02dd) (w 0x3be03881b90426 0x159e300820d0bfe 0x2c62b380cb0161 0x16e407d856903a1))))))))) (q (q (q (q (q (q (q (q (w 0x4f4004845d0126 0x102e202840b076e 0x175c21a8263098d 0xd0c259856907a6) (w 0x102c305825307ea 0xacc03086010d8a 0x11d426186030e9a 0xd6c30882e70c1e)) (q (w 0x17d413a827104f6 0x14d2131c4af0716 0x1014306860b04a6 0x128c3b286090e6a) (w 0x9ec138827504c6 0x184425782e70c1e 0x94c068834284c7 0x1804362840b0c16))) (q (q (w 0x2c42fa836700c2 0xc0c301874d0566 0xa74143861108ea 0xa6c13c827704de) (w 0x135404c40618766 0xa6c03084a30eca 0xecc143826f04ee 0x12bc173860f04c6)) (q (w 0x1572030c3030c22 0x184c1c483b304ee 0x12bc11182e700c2 0x1132030c54f0c0a) (w 0x194c259809987a6 0x2842f640b18aca 0xf4c33784b28143 0x34623a8425089a)))) (q (q (q (w 0x16dc17b81a108c1 0x1a843b085ff0d56 0x98e23a858f094a 0x9ec12980b10685) (w 0x3441d9860b06b6 0x12bc15982630536 0x1844173860f08ea 0x17b40ec85fe8163)) (q (w 0x2c43018323094e 0xb9c30784750606 0x9dc38840b18c22 0x2c430983890766) (w 0x12bc11182e700c2 0x17d2030c54f0c0a 0xd8c26e80b18412 0x13414241d986b6))) (q (q (w 0x51c210426381fa 0x137213cc3fd07ee 0x80c08843f58412 0xd6c3c684dc8817) (w 0x18243d2860289ab 0x128424e849f0bfe 0x229ac6050c1e 0xfec1a4803300ce)) (q (w 0x178c000455d84a6 0x157429c45658ece 0xd0c114822f06be 0x1b442cd82f505ee) (w 0x94c35087890d56 0x108c112860b059e 0xacc0ec840f085a 0x9f41d045678c0e))))) (q (q (q (q (w 0x1b4434982f50686 0x1a843c486790d56 0x8ce00982328b2f 0x166614882810c96) (w 0x18040f4814503a9 0x11e43c784db0212 0x11720eac35b08e6 0xd041dd81d5067a)) (q (w 0x14ec2c1859904a6 0xf841ef850f0a62 0xd7c21f844307aa 0x1394280829106ba) (w 0x19e434d86a10b6e 0xfd20eac6630b4e 0xbc430881d5081e 0xd061b185f506b6))) (q (q (w 0xf8a1fac2910b55 0x167625983e3824a 0xee422c85ab8cd2 0x9e42dac6a10ca6) (w 0x143c29785910b42 0x166c12985710562 0x5b42f442798f12 0x16e6143829308a2)) (q (w 0x22c2b245cd8742 0x182429c84a50bfe 0xbdc1168229045e 0xd0430182b305ea) (w 0x1aac1ae835f0522 0x1a6c3c486d10d42 0xee41fb43418cf2 0x103c211860b04a6)))) (q (q (q (w 0x128c0ec86090acb 0xd0430685670c06 0xd0630387890b36 0x108c2b3c16d08a1) (w 0x9e42f4860b0baf 0xa1c14682890526 0x184c33c86930742 0x178630883f50c1a)) (q (w 0x17822f1c2b30b2d 0x181430385350682 0xee411943418c26 0x94c1fb828104fe) (w 0x75430684230c16 0x166c34d81d9081e 0x14ec30887890cf2 0xc541af839d0a1e))) (q (q (w 0x75630883130616 0xb400980010a79 0x192c14085990572 0x4e1488343068e) (w 0x44229ac5b9074d 0x14f610182170382 0x11140af8215040e 0x16922ccc29107aa)) (q (w 0x1a3405f804d0a6e 0x159429a839f0d1e 0x128c30485990c1a 0x166c34d86930b4e) (w 0x1e2433c86630da2 0x17b4189830b062a 0x16b430281d5062e 0x127c2d641d58c22)))))) (q (q (q (q (q (w 0x184c0ea85358c1e 0x17320eac6070682 0x1d4a1a0c6790d26 0x594088453785c6) (w 0x15940cf416b82d6 0x173629b87108b4b 0x8ca0e7c1cf0691 0x143c140827f0a76)) (q (w 0x9e2119c315073a 0x9e61d0828d0512 0x12d21a4c2870e69 0x14ee1f084450246) (w 0x117c25a83d50775 0x14ec084818d031e 0x106c20c85310b06 0xc5418984c70996))) (q (q (w 0x16dc32986bf09fe 0x1a843c4877907ea 0x131a0c6c29108ea 0x11d40c685e18822) (w 0x179e3c486bf06c2 0x179c19d839b03a9 0xf540cf464f8c22 0x196a328c291087e)) (q (w 0xcec30586558eca 0x197e20785ad043e 0x197c12985990025 0x179c30985690d36) (w 0xc2c33c864f046e 0x16b432883170bda 0x18443bc84ff07ea 0x57c10482148027)))) (q (q (q (w 0x115c388840f0886 0x193c110877909fe 0xd8c2fa835b0522 0x18442f386130026) (w 0x108c10f86548027 0x16b41cd861303aa 0x132c0f481a68bcf 0x1e2435f85e708ea)) (q (w 0x179e30883170bda 0x131c265814d0839 0x182c2f3860c883b 0x193e05f868e8bcf) (w 0xd1a328c4a30e69 0x17b42f382530c9e 0x4c19d830b062e 0x179e30886790ad2))) (q (q (w 0xd0630984230681 0x12cc26383d30e31 0x1a84329834108ea 0xe8414387890d7e) (w 0x4221a0c6790d26 0x132c0c78125082a 0x1d8429884b3098e 0x15c413c82b108ea)) (q (w 0xa3414483410c16 0x194c35f85e70742 0x19e435087890d26 0x496009860d0c22) (w 0x17d4104816d0429 0x9e608381030bd2 0x159430582530465 0x184c1ae835f0846))))) (q (q (q (q (w 0x184a119c30b06c2 0x166c119836103b2 0x184433c87890d36 0x766009860d024a) (w 0x69a119c5a50c25 0xea21a0c6130412 0xd042f682790b72 0x19e434986130466)) (q (w 0x108c2ae860a8467 0x8843884341881e 0x8a429c834103aa 0xacc17b82f5045e) (w 0x15a42cd82330c06 0xe6c33c87890f42 0xd7c1ad84570676 0x184c1b185f506ba))) (q (q (w 0x4c306812506c2 0x1664304401383b2 0x75624f860e824b 0x76612182410899) (w 0x113a119c0130a69 0x114a121c451048e 0x4c0ea434182da 0xd1c0168284882b)) (q (w 0xf4400a876709e6 0x1b042c183bf05f2 0x1a4c1d082890a62 0x1aac39486d10d36) (w 0xad435087890cf2 0x14d61168597055a 0xe411b849d0c12 0x180c009860f07e6)))) (q (q (q (w 0xa1201cc233082a 0x157611782f9001e 0xcc14682890ee6 0x1a4c1a383fb0742) (w 0x1aac368859b0d36 0x94c35087890cf2 0x165c20780390c16 0xe611984150c06)) (q (w 0x196c29a83c10c11 0xfcc03c821f046e 0x165c155860f0676 0xff411683bc8a6b) (w 0x13cc0168033050a 0x14c436085830aba 0xd1c1d0828d0512 0x1b442cd869b0d26))) (q (q (w 0x1a843c486790d56 0xe429a860b04a6 0x180c2cb82b5055a 0xb61198013082a) (w 0x86201cc3c10809 0xcf432543c18412 0x1274304453585ea 0x8b42cbc60f0acb)) (q (w 0x19e4355869b0a6a 0x127430745358d42 0x169600985968b33 0x103c21183fb0c15) (w 0x13540f484648b73 0x1dcc01785b909ba 0x157413f8285051a 0x1a6c17a833d067e))))))) (q (q (q (q (q (q (w 0x19e428086ab0b36 0x8b427286a10f12 0x180c29a860d0b4a 0x184c1af835b082a) (w 0x8cc009802d06c2 0xb621687688027 0x69408c42338846 0xf3c25c811f001a)) (q (w 0xa341ed823f0506 0x194c3948515043a 0x13240d6862c801b 0xaf408fc4750ec2) (w 0x184c1b6800d0aa6 0xd6c302840f0466 0x19e434d87890d7e 0xbe403582d30556))) (q (q (w 0x8b435086ab05ea 0x9a4132827e834b 0x113c0b582a6847f 0x1c441108223089a) (w 0x11cc0ce84b307a6 0x5ae30884dd09ae 0x17a401880510001 0xa1c151828304fe)) (q (w 0xf1c1a44051889a 0xc4007800084d3 0x9a2007c28304fe 0xbd4035800f00a2) (w 0x180c11685ad05f2 0x12cc1e983db0a72 0x115c0b5861308ea 0x8fc0068553057a)))) (q (q (q (w 0xbe4169806b034a 0x1aac329869b05ea 0x184411686a10cf2 0x180c1ad80130736) (w 0x80c26d400d8b5a 0xfac259811108e6 0xd6c0b6845307a6 0x6842ed40518bd2)) (q (w 0x69623082f70343 0x8fe23b82d30dde 0x194c304842f00a1 0xaf2028c2870d42) (w 0x9a617a82f900d6 0x165c23a859d0ec1 0x184c1b4850f0b22 0xa34144829300a2))) (q (q (w 0x3421c85ad0c22 0x176a028c6a10ca6 0x14f40d342a38116 0x17b408285e902da) (w 0xadc00742a784f2 0x14bc11482f505f2 0xb4e1b9856d0ade 0x1aac3048597047e)) (q (w 0x1a6c35086530b6e 0xea421782a70986 0x16d211fc6790d26 0x3e2139c2b704e6) (w 0xbdc04180f9819a 0x134017859704e6 0xa042ae85b907ee 0x17d411f821b04ca))))) (q (q (q (q (w 0x10bc211860b054e 0x1a8435584390c0a 0x103c34d87890b36 0x86e33c86930752) (w 0x1ac15e800f0aa9 0x165a035c2f505f2 0x14410d8613023e 0x16b430180130c22)) (q (w 0x103c3c486bf001a 0x1a8432985aa80a3 0x20c02680f8823f 0x143c2c8811e81f3) (w 0xbe407c8282823f 0x17d408f828d0452 0x184c1b8836d08ea 0x18442cb845702d6))) (q (q (w 0xd6c00986050736 0x3421c85ad0c06 0x1a6c35086530d56 0x5aa10dc0510cf2) (w 0x86c1b48613093a 0xe6c350865300a2 0x3430485ad06b6 0x1462ab8268801b)) (q (w 0x86e11282c100f1 0x12da114c0cd06a9 0x44211fc4b307c6 0x164411f42698402) (w 0x1dc004423f8a1e 0xd5c07d803f00aa 0x1322139c0fd06aa 0x42420d84430292)))) (q (q (q (w 0x160c1dd845f0316 0x14ec25983df0a62 0x194c2db84750ec2 0x13fc3c486bf0d42) (w 0x1314259418b8ef2 0x62c2cc42b7887e 0x7d215ec60907e6 0x13242ee818f0292)) (q (w 0x4e20a4c4750ec2 0x95c0a2810903d6 0x5241de80f107f2 0xaf430584110886) (w 0x1e2435f859b0cc6 0x160c306877909fe 0x14c428d852907aa 0xadc1f083df0a5e))) (q (q (w 0x194c1b8836d06d2 0xa443bc84ff0d42 0x59c088418f8c1a 0x1a9c10982170406) (w 0xf020fac1050bd2 0x9b415bc44302be 0x7d42fa82d3057b 0x184c148835b035a)) (q (w 0x17b40a18688867b 0x14c408181f50212 0xb4e309835b05a6 0xbdc22d81a90bb5) (w 0x9942fa828101f2 0xf7c169433f86de 0x12e423c83e1067e 0x148c302833d0cd2)))))) (q (q (q (q (q (w 0x1a8432986ab09ca 0xea43bc84ff0d36 0x166414886790d26 0x16b4006818f0c1a) (w 0xb4e00986110c06 0xcf6297856d06e5 0xaf60fa85f5057a 0x1aa169c2d30c11)) (q (w 0x134c2e882f508b2 0x184416983c7045a 0xa442d686030026 0x1a6c35086530d56) (w 0x1ae006860d0cf2 0x1e120d0c1a108c1 0xb5c2fa8669035a 0x63c309806b06d6))) (q (q (w 0x3630885ad001a 0x117c22e806d0575 0x1b6251800c80d7 0x17a40c7c16d042d) (w 0x96215dc1ad0526 0xc6141827f0062 0xaec03583c90772 0x14bc36085430aa2)) (q (w 0x1d8423a84b307b6 0x1a6c35086530b6e 0x9661b4836d0cf2 0x17d41ad82c30451) (w 0x964306422986e2 0xdb41468291023e 0x182208fc47506d2 0xbc4308806d04b2)))) (q (q (q (w 0x181400682290c1e 0x524221406d8026 0x62c29784110a52 0x1b430684d307be) (w 0x183c23a84b3023e 0xdc41b683690452 0xbc400986050c22 0x1a843298663001a)) (q (w 0x1de427f87890d7e 0x8d4011801c80db 0x44c35480a300aa 0xa4c13e85e907a2) (w 0xd5c19e82a70752 0xfdc23b824d04a2 0x128c30483b908ba 0xaac15f8225046e))) (q (q (w 0x10bc216860b0ed2 0x18440b5840f0846 0x1ca4006835b0736 0x166c35086530b6e) (w 0x184c33c86930f12 0x115c009860500da 0x6b41ef82bc803b 0x194c1ad86690966)) (q (w 0x184c3bc84ff0d42 0x8e33c86930752 0x40c0fa86890bd9 0x136c0ae80b10227) (w 0xd6c01184730a92 0x1a4c14883a90c26 0x103c15b40238cf2 0x1bbc38885f5035a))))) (q (q (q (q (w 0xa4401182cf06d6 0x184422b801d0c1a 0x13fc350865306b6 0x4c03686130ef2) (w 0x8e0b68454803b 0x76006801d03a9 0x5a40b18269034d 0xf2425a81ad042e)) (q (w 0xe740cf83b90062 0xc54189852f0a86 0x11d41b683170bda 0x17fa036c3710bea) (w 0x4240d780b1894e 0xf5421f84b50836 0x1b4306853b033e 0x194c34d84ff00d6))) (q (q (w 0x1a8433c87790b6e 0x11d429886c10aa2 0xc4c18a82f106da 0x67c006406d873a) (w 0x1114136855e823f 0xd520a4c3d5087e 0xb7c0a8825d0a12 0x1c4426e8405080e)) (q (w 0x52430684230e02 0x184c1ad861107e6 0x1e720a4c3c7078a 0x4541fc8109026a) (w 0x152426d83cd081e 0x1ac2398479095a 0xee429886c10aa2 0x9b413283f6826b)))) (q (q (q (w 0x184409a80b08317 0x1a842db872905e2 0x62c30587890b36 0x47c0a4860b0772) (w 0x1e243bc859b09fe 0xd6c22b806d0c26 0xc540098605001a 0x184400e839d0626)) (q (w 0x36006849f0c1e 0x86200ec52d0b41 0x132c0d681e902da 0x47e3b0847500db) (w 0x136c09b81ff0c01 0x8fc29c84730002 0x11dc0d086ee826b 0x18241fd82a3026a))) (q (q (w 0xbdc116822f04fa 0x1da42fa82ab05ea 0x10bc216860b054e 0x184c0b5840f0846) (w 0xa2414985e9023e 0x1afc34983a1051a 0x1aac2db86530b36 0x1a843c486790cd6)) (q (w 0x4c302839b0c22 0x341fa860d0c06 0x594361413588ae 0x184c1c185f5054e) (w 0xe8414985e9023e 0x19e433586bf0d26 0x181430881350f12 0x341fa860d0026)))))))) (q (q (q (q (q (q (w 0x19a209ac597023f 0x1b63c486bf00da 0x8b4036847f00a1 0x180c0098611026a) (w 0x1aac08f83f50c1a 0x17a4144828d0d42 0x19e434983a10526 0x13f41424051801a)) (q (w 0x3e60fa85f501f2 0x19a4239823309ad 0xbe415580f9035a 0x19ac2cb822d05ea) (w 0x19e434d86a10d56 0x3e61fa860d0c26 0x17d41538207034d 0x9e42f680f90706))) (q (q (w 0x47c33580510c26 0x184430183f50c1a 0x14600680130c0a 0x1b6036847503a9) (w 0x2ea016c02d02d5 0xe040128327012e 0xee422e82ab005a 0x6b41e986850c16)) (q (w 0xe6c30886690966 0x17b435086530b6e 0x115c251860904f2 0xd5c074802081f3) (w 0xc74231824d0bea 0xaac16283f7054e 0x136c207842f085a 0x17b41cd816b005a)))) (q (q (q (w 0x86305845704f2 0xa9c217820709b1 0xee401083830bea 0x3e423985d70c16) (w 0x194c2db84a30c12 0x7543c4859b0d42 0xa4c2f4806d0c26 0x19ac34983a1050e)) (q (w 0x18441fa860d0cf2 0x4c3028051001a 0x132c34583a48043 0x14c42d1841c805b) (w 0xc5c0d385ec80a3 0x1afc23a84cb03d2 0x3424f860f0f12 0x1b630880210b5a))) (q (q (w 0x13740ee8151027d 0x10c18040e986aa 0x10e074838103b2 0x10c15f834b0e21) (w 0x1014203825b04ba 0x10e21184a3078a 0x13e4128841707ed 0x105c017813881d3)) (q (w 0x94414083f707fa 0x154c28e821d0512 0xbe22f806b02ea 0x13ca035c0e90d81) (w 0x19ec00481770056 0x24604180910136 0x79c207834d0e21 0xac12b868307ee))))) (q (q (q (q (w 0x5dc0ba84f30c02 0xaac15f846302e2 0x45403580910602 0xf2c1e682270462) (w 0xbc25684b108f2 0x18241dc84a70bfe 0x16dc2cd869b0946 0x1a843c486790e52)) (q (w 0xc0c30780430c16 0x16b4189830b062a 0x184401083170bda 0x1b430980130c0a) (w 0x4e01085ad093e 0x494015c4a30b59 0x17b41f9818d0c26 0x13fc3088021062e))) (q (q (w 0x4c306800d0ef2 0x11d42f0402f8c1e 0x49401580208087 0xbc30580430c26) (w 0x8418b85ed0c1e 0x13fc3c486bf0c22 0x4c306800d0ef2 0x3601085ad093e)) (q (w 0xf2a009c2210925 0x64c0c240218132 0xbe0f381e50057 0x1ae122824b0d09) (w 0x1b61ab807b0595 0x88c1bb825b05da 0xebc19880ac8123 0xec204cc2210e92)))) (q (q (q (w 0x26405585ed0eea 0x343038603006a 0x7b4264409b8c22 0x161418784fb0832) (w 0x11841dd81730b06 0x14ec11682f308ba 0x11d4181879b04fe 0x1afc34d84ff0136)) (q (w 0x19e43bc85b70ca6 0x26430686a10f12 0x18443018351049a 0x34303803507e6) (w 0x17d40f784668137 0x184423a835b06f6 0x181a055c00d0c0e 0xb2c03d800d0d0e))) (q (q (w 0x1234055809b015b 0x181c04880350442 0x26e309860f001a 0xa6c2a7830301a1) (w 0x3430384af0c22 0x3403086068157 0x3a63a483b281a3 0x34303875101a1)) (q (w 0xd140e584ca81a3 0x16dc36886bf08c2 0x3441ad86a10f12 0x180c04d86050566) (w 0x1844309860f08ea 0x34611180e88137 0x2b207cc00d0c0e 0x3e401a87690442)))))) (q (q (q (w 0xd4201ac00d0c0e 0x9bc06782230596 0x1d441d98687095e 0x104426481ef0bea) (w 0x183c23a80350c1a 0x182c3c486bf0c22 0x161a01ac00d0c0e 0x181c01a835b06f6)) (q (w 0x18443078475001a 0x183201ac7890d7e 0x16341ad8411009e 0x181415982530ae2) (w 0x19e4368869b006a 0x181c04d860b0f12 0x183c23a8603001a 0x85201ac6110c26))) (q (q (w 0xd4300404f8e42 0x26e3a882e6806b 0x181a067c00d0c0e 0x3e6110800d01d2) (w 0x103c226824b0769 0x7bc3c486bf099a 0xd6c17382210e92 0xd4067837b0bea)) (w 0x1804309800d0c0e 0x22b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(6,1116963082842390590),(7,123624987904019421229932562),(9,1135043461982527668),(14,2990441),(16,108207753249116707321823302),(17,1085497268139327633),(20,62871522110316104501043340),(21,1089975025887764626),(22,2596457949339663019897467078934560),(23,8929066404872709161106),(24,827043686533885362014318592070),(26,623996742129835769816842747966),(28,1094504467595583690),(32,133606099656904),(33,940873120095347694268727517276),(37,38689574254288856049909822),(39,13577650385356504006736),(40,63140926257732844179407098236941992008),(48,9150598490336286212190),(49,1441849),(50,12765709902292852490266),(52,316950433453554841513812787256),(53,1139543212648243401),(54,73148129640483477639553226),(55,8117522241875204046988),(56,123707340300424),(60,133606435078344),(70,120406925631543),(72,8929282601297611768013),(76,2687546087111381184956127054885186985047810110),(77,16309297372),(80,4868154677338582116036253760290878),(85,5030634339836320994949847029891134),(86,41210976757216289634613178682189791294),(88,1761334),(100,120956816359563),(103,9150679556224258392126),(104,132506252443853),(105,232760233695066539720568291354),(112,986403780672577675),(113,130307229155533),(116,132506252443860),(117,121508719681685),(119,1080987617909219472),(120,594281945740359474463745065022),(122,136901681422399),(124,74962293137652964366467134),(132,222104838832168),(133,1116994424628682904),(137,9335043387779564445725),(138,5111781311225567765009333278720062),(139,1053946229204279439),(169,1135039063399170219),(188,37783101318056363772248104),(190,128655411265690),(199,16174743697),(202,12322934004627232448586),(209,100949254004975754705297488),(210,61483731961100169234875101449888088121),(211,16174776473),(230,109411771653769707727052827),(231,503678057627796674783938580335646133010491),(232,12765845008632473411666),(234,1761394),(235,94904920018759747295854618),(237,594281945740359472264587493436),(239,14698094607),(245,14020088512500382261301),(269,1094503916765806792),(289,132506990485680),(305,1504286944245923910),(313,120960977158289),(316,1139543203385712665),(327,990912328639324365),(338,124524082331787358938792016),(340,131953744740496),(371,16309297352),(374,1058469622188753101),(375,2842959),(391,1824024375511933004),(406,221207),(416,132506722107537),(434,16174768301),(446,94905288805022433448009754),(447,2454458798286921186300601679102022),(448,139103053766856),(456,316941969902793790644325449754),(457,15101296721),(458,1835103),(469,299616551934913576221182001177),(498,891425031574052344718489616454),(506,38689795628729639025442878),(516,8670987647470515396778),(517,139100905898152),(538,9298244509318241820880),(565,329432381917303941602464260670618474340432),(566,136355885326525),(579,284758853980834212433132978263),(599,123708749971584),(617,13872496542763753201752),(618,9335115453619940073563),(634,14698127502),(635,106389641527148872540037137),(636,213308745809960),(637,224853617901608),(639,3481969),(640,3547451),(641,13688060632172052840508),(643,3514641),(645,3547417),(646,3547421),(648,3187043),(649,10336018579),(651,3350823),(652,3186987),(655,3350827),(656,3088695),(657,3547447),(658,3416379),(659,12550815901),(661,4612122917624927993888),(664,222656742391880),(665,316950433269073898775002185808),(667,139104060383445),(668,224306009833544),(669,931042135440921994812029796393),(671,856722517417220643307658035259),(672,3187019),(674,106389641527148872540094481),(675,16711622828),(677,132506990280809),(678,4868347795984562980332409205743678),(685,12359741918334014865482),(686,103375480425478781741383687),(688,3383643),(689,2454451367624149564049094705676313),(690,1990758),(691,132506990542993),(692,3514715),(696,38689574254288856049926206),(701,874016801191291753827765051447),(702,34759974999690007376625670),(704,14056963983500848717912),(708,517286690623895503302918893763445859770450),(709,31073300859421748856229174154877354046),(711,594280736814521855331665641534),(713,2596448045819238029366478682644505),(715,933990),(717,3416427),(724,3121521),(726,136353803935833),(727,63170617307943118727503959),(729,2535588437305806314868764947439645),(731,3449203),(733,12802463773903752413206),(736,232760536037206414168659542038),(737,12618253041643951898694),(741,1121530463204868268),(742,9335169527061367455961),(745,13577871061738245128272),(749,1892406),(751,12482764855),(753,2596433184796368979650289248952382),(754,188574834868286),(761,119856968753176),(780,119858982019126),(783,7651115062),(789,14631485535),(795,136354072559711),(806,119311240405196),(808,9150670557826936078536),(809,3449209),(810,1062978719307194572),(811,2596448045819939077707670179414064),(812,12483739711),(813,1062978719844090060),(814,3088737),(817,227057741840446),(818,119311240405195),(820,38690090862203211029659704),(821,38689205319407381657403424),(825,111528129662833258088038480),(826,1139544312227045589),(828,235304079048766),(831,1094477525801844870),(832,309521583996834513706558095408),(834,1139543212648366288),(835,123709823869082),(838,14429659278),(839,10336018518),(840,1013428123927216264),(841,3514721),(842,3481935),(843,16174743721),(844,132506252411081),(845,3514703),(848,230906032537662),(849,139103322218696),(850,138554573168849),(851,16980345005),(852,14698111110),(853,3449175),(854,3383639),(856,626472622208433566263493066932),(858,1482928),(860,12359741916134723076118),(861,1099008057960800347),(862,13023824702788266934294),(863,3416445),(864,213310893555784),(866,12550611091),(868,14698602643),(869,106390194929469984248299552),(870,3383631),(872,3416411),(874,3383667),(875,1053962723422060682),(876,14429667475),(877,9298010295746184970396),(878,118207634555014),(879,14429642890),(880,9150553436196728799384),(881,102816753819802),(883,14429937806),(885,3099395317538511470598),(886,1918659564040838266886),(887,113643749955256794804297784),(888,13624361099),(889,114852675792889122835365948),(890,1261591),(894,7505387898412235848170025041674314),(895,139102985822269),(896,1139544862318485724),(897,2040035),(899,98967926177929),(900,1117027414004408500),(902,990912328639144083),(904,9335169527061367455956),(905,94904919870141509616984090),(906,1139544311086096586),(909,1139545411738575036),(913,114852675792884724251983932),(915,111225898334040836727767088),(916,3449191),(917,1013431426891808968),(918,123709823836373),(920,121510599164104),(921,123709756735701),(924,123709622509772),(925,136904298930380),(926,8302003222551595630742),(928,123709890977992),(930,1785951),(931,8154442781860312883387),(932,132506252378321),(933,15101264077),(934,1117016417008984216),(935,1753183),(936,15101296841),(939,133596501450775),(940,3023201),(941,1139544861244612796),(942,134155184078972),(943,120410617782426),(944,316950433453550339013697060920),(946,1859799),(947,3357685765020355543046),(948,1053963273782313164),(949,8670992152169519997106),(950,132506990739625),(953,27506272503542194532073478),(954,123709622419609),(955,111225898279994892151955529),(956,233105055793214),(960,12349415569),(962,16980050077),(964,228707009282110),(976,3514711),(985,139103322177736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1585105,get4 s1585105 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1585105 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127408fc54d0c11 0x11fc2988583077e 0x1afc26684cb0832 0x18340ed83f30f12) (w 0xdec2fa81ef022a 0x184c30880cf06b6 0x8dc22b86010c06 0x34303803505ce)) (q (w 0xbe43ab85ec819f 0x1aac1da83030662 0x1274304822d0d42 0x8843a481158c06) (w 0x34303812585ce 0x47427d4135806a 0x10dc0f584410286 0xf3c2c2865b081e))) (q (q (w 0x8b41ea83b7077e 0xfcc24e8609023e 0x180430186130c22 0xd4173821f08ae) (w 0x1ca4067800d0c0e 0x13fc3c486bf0d42 0x47609a860d0ef2 0x94c20881cd068d)) (q (w 0x184c08e860b03b6 0x1b4406786050c02 0x4d430687890b36 0x33c1ad8750819f) (w 0x34303803505ce 0x2ae055860e806b 0x15c2067c0d1095d 0xd6c1bb86050566)))) (q (q (q (w 0x12bc055860b019e 0x183c301800d0c0e 0x184405680988157 0x183c301800d0c0e) (w 0x6c42ed40998442 0xc0c19884b70bda 0x131c2ea8653076a 0xa7c1f4844d081e)) (q (w 0x4440bd84a8815b 0x58c0b4834f03c6 0x7a420784050486 0x1e2435f84cb098e) (w 0x2641ad80ad078a 0x183c23a800d0c0e 0xd430980ab0c22 0x3e41ad858a815b))) (q (q (w 0x180c05686050566 0x2ac308860f08ea 0x19a2056c613006a 0xed41098303035a) (w 0x2641ad84cb03d2 0xa7c308860f08ea 0x184c055800d0c0e 0x3a204cc7890d7e)) (q (w 0xacc2b880cf86b6 0x2b430580990c0a 0x3430380ab0442 0x26630786030c26) (w 0x262055c22d05e9 0x2660068607024a 0xd441ab80df0595 0x88c1bb83b304de))))) (q (q (q (q (w 0x343038061095e 0xcc405040ad806a 0x34630983b50606 0xabc37781a50b1d) (w 0x10640848179061e 0x131c2fa814d03e2 0x1d441ad837b0996 0x180c06882870a76)) (q (w 0x194c2db86ab0c1a 0x13fc3c486bf0d42 0x184c30784750ef2 0xd6c2c440d1846e) (w 0xacc23081710ea2 0x181c05680d10c0a 0x16dc01a8603001a 0x1e2435f86d10d42))) (q (q (w 0x184c30784750132 0x181c04d80358c22 0x8b417c409b801a 0xd408a82e6815b) (w 0x13a068c00d0c0e 0x182c0ed841103d2 0x13e3bc84ff0c1a 0xa942c18267061d)) (q (w 0xf541df827f087e 0x1274304811f045a 0x344143804f07e6 0x198c30186130c22) (w 0x1de427f86790d36 0xd422b80990c1a 0x2f201ac09b06b6 0x26610980bb01d6)))) (q (q (q (w 0x26e0fc813b03c9 0xd405ec72d01d1 0x1a62068c00d0c0e 0x3e603080eb863e) (w 0xd425780d106ee 0xd4075800d0c0e 0x282068c00d0c0e 0xd41d883030646)) (q (w 0x183c308800d0c0e 0x182050c0d10c26 0x181c25780a106ee 0xeec22e4061801a) (w 0x13ec1ea82d10b0a 0x14ec222876102f2 0x84c143815f035a 0x16dc23a83b5042a))) (q (q (w 0x1de427f86a10ca6 0xdec2fa81f10836 0xd4030831f046e 0x10c263800d0c0e) (w 0x2841ad84cb03d2 0x34430687890d7e 0x184c307861108ea 0xed4143846a81d7)) (q (w 0x182c07586050946 0xc7c050835b0086 0x1e2435f8061043e 0x184430780d10c1a) (w 0x3430380350c26 0x1c4201ac035093e 0xecc25782770446 0x1ac34c40618ea2)))))) (q (q (q (q (q (w 0xc1c11787668143 0x3ec04182f705f6 0xd141a180bf0182 0x1a843c486ab0da2) (w 0x34611b86110566 0x13fc30585d30cb5 0xa1c1ea87790096 0xed43068609078a)) (q (w 0x180c18f80f90946 0xde42fa860501a2 0xd6c3518389071a 0x34303803500c2) (w 0xd5a030c6110c1e 0xb2c003807b04c2 0x20c05640d18ed2 0x127407d8609015b))) (q (q (w 0x1aac3688347017e 0x182c12986a10f12 0x3e405083030c06 0xde4302835b0d32) (w 0x181c03082e70ea2 0x107a050c035001a 0x9fc288824f0b3e 0x184408f822d077e)) (q (w 0x18422b80350986 0x127c30140eb8c12 0x10fc222814b01d6 0x12c24e860907aa) (w 0xd6c30883b5050e 0xb9c3a883790c0a 0xd4006860700c2 0x18343bc84ff0d2a)))) (q (q (q (w 0x145c08c40eb8142 0x16140d981b1010e 0xefc25c83cf05f2 0x182408f83d5045a) (w 0x115c30883f3093a 0x194c39486ab00c2 0x1dca07cc60d0d42 0x15741a3828b0186)) (q (w 0x182c12985710096 0xcc430185ed01f2 0x1a540758303063e 0x1e243bc86ab0da2) (w 0x17d41ad82370d42 0x1d441bc8605071a 0x34303806105ce 0x36050860d006a))) (q (q (w 0x170a01ac6930d95 0x12e1aa80fb0556 0x18042fa817506f9 0x12c05f80dd019a) (w 0x1aac292849b0bfe 0x3411686a10f12 0x18624b86088097 0x184c307800d0096)) (q (w 0x3fc02a86a88097 0x116417d808301f6 0x1442f4859507ca 0xe9c14482930a62) (w 0x1afc34983050612 0x19e433586ab0e52 0x182411686a10f12 0x342558439092e))))) (q (q (q (q (w 0xd433c405187e6 0xd6028860d0522 0x17a42f681c5031d 0xbe2028c1050206) (w 0x1340418283073e 0x17d406680fd01f6 0x1de4355869500a2 0x125c304822d0d42)) (q (w 0x184c1ad8035001a 0x9ec0a940358c1e 0xa0a050c405081a 0x125c304822d03be) (w 0x1de418686950bda 0xd4306829107ea 0x181c006804b06b6 0x180c24c800c806b))) (q (q (w 0x41c2f44035806a 0x3f436f85ed00a6 0x12e30180fb0d1e 0x1db2061c4970019) (w 0x544112811107da 0x101c244848b04b6 0x108c38084dd080a 0xc42a086c081d7)) (q (w 0x654184822d04ca 0x180a018c2d50522 0xea401880f98932 0x3ac3068291074e) (w 0x1de433c86950d26 0x18140618609078a 0x17d2018c00d07e6 0x1a9c08985470f0a)))) (q (q (q (w 0x1a12018c00d0062 0xa1c148860d07da 0x940e2809881d7 0x40c18185e90bda) (w 0xe9c012c3a1020a 0x17d433c869301d6 0xc41ad83810706 0x1814303800d006a)) (q (w 0xd626283f68063 0xa2075c0cd04e5 0x5740ad845507da 0x8540e18547038a) (w 0xa4c2f4816d042e 0x1172014c00d050e 0xd5c155824d006a 0xdc42fa80cd06aa))) (q (q (w 0xa44014860c806b 0x166c3498035074e 0x1a843c486790b6e 0x181406186090772) (w 0x180a014c6130c16 0x14c1168009013e 0x3ec07e83e50032 0xa341b485310b2a)) (q (w 0xa4c2f482890522 0x180c18685ec8213 0x14c004809f011e 0x14e07d80fd0032) (w 0x3425581090cd6 0x17a435087290c26 0xb84037408f8526 0xdc064868f06a6))))))) (q (q (q (q (q (q (w 0xa0402b822d049a 0x14c02680190506 0x14e06680fb01fa 0xc430380290c1d) (w 0x14407585f48053 0xa44149860d0bd2 0x144027409f801a 0xd41d080530bea)) (q (w 0x16dc2cd86950d26 0x1a843c487790cf2 0x27c06186090772 0xd6309860b001a) (w 0xa2027c04d0505 0x181c302860f006a 0x93437e40298062 0xd61aa83570556))) (q (q (w 0x5d4029c49b0bfd 0x74c37f845e813f 0x2fc06e8601013e 0x16dc292859b006a) (w 0x18241dc86a10f12 0x34305860f0186 0xa601880290c0a 0x18042fa809f06f9)) (q (w 0xd605f80dd019a 0x184c00683a7011e 0x19e434987890a4a 0x12c05680fa811f) (w 0x183402885f5019a 0x13a028c39f0522 0xd402580fd045a 0x149434a808f00a2)))) (q (q (q (w 0x1a843c487790d56 0x184c06186090772 0xd61ad860b001a 0x18342f483ed0681) (w 0xe9c14382910526 0x19e4349800d06b6 0x12c02880248097 0x1a8433c86ab0d26)) (q (w 0xe0c2fa80c30c12 0xa41ad80350702 0x181c307800d0062 0xc6c11240258c0a) (w 0x9d43264029864a 0x1094226403185c6 0x12e0368350806b 0x4e423e817308bd))) (q (q (w 0x131a027c51f09f6 0x13c29c836908f6 0x10fc221814507b2 0x95c128877707f2) (w 0x183407882910822 0x198c2e785a70772 0x1e242cd86a10b6e 0xec4012404f8c16)) (q (w 0x9341a7826280a3 0x12bc11686990142 0x3e433c869b06ee 0x14424b8609078a) (w 0x1b600680250c0a 0xfe427c85190271 0x7c40f781f304ae 0x18340ed80f10822))))) (q (q (q (q (w 0xf2c1e881210d32 0x17d41ad8613045a 0x166c350872906f6 0x183c30583b90f12) (w 0xddc25784970c12 0x34012860500a2 0x146036800d01f2 0x144036c3790761)) (q (w 0xeca028c0250c0a 0xddc195804b0cca 0x14419086050e76 0xbea012c025001a) (w 0x125c304822d0dea 0x1e842b48345017e 0xd84159800d0cf2 0x181c309860f004a))) (q (q (w 0x14a028c00d01f2 0xc2429c800f0116 0x8b417a82fb073a 0x3e41ae835f0566) (w 0x1e8434d800d0c0e 0x182430780250cf2 0xf4c342408b8186 0xa1c14883cf0c1a)) (q (w 0x14e43b3800f002a 0xc241828067049e 0x178c1a2834305f6 0x1e8434d82b3045a) (w 0x1a8439486790ad2 0x442007c60f004a 0x3c07c40158916 0x14406186090116)))) (q (q (q (w 0x12ba007c00d0c0e 0x742028c2210446 0x20c1d880fb06b6 0x19e43d0856905f6) (w 0xacc24b8609045a 0x34007860f004a 0x14ca033c00d01f2 0x3c4148841108b2)) (q (w 0xd842b882530c1a 0x22e305860f004a 0x8ac01984130dd5 0xf2c1fe83f70462) (w 0x22c1f386090772 0x15a4394859b00ca 0x1a843c482b10572 0x183c00685710cf2))) (q (q (w 0x941b0860b04a6 0xacc07c403387a6 0x34045c57100cb 0x941b0860b0c1e) (w 0x23e03386070c26 0x73c09b82b90001 0xd7426a85390c02 0xfdc20783fd06be)) (q (w 0x27e11680f88003 0x13543008065039d 0x18241dc83f7081e 0x15a42db859b092e) (w 0x183c33c86a10f12 0x94033860b04a6 0x22c006808f0c0e 0x19c305860f001a)))))) (q (q (q (q (q (w 0x27c0104065804a 0x166c3a483f7081e 0x1a843c480f10e52 0x184c06186090772) (w 0x19c30582530c1e 0x194028800d004a 0xf9400e84208043 0x8f4135843b028e)) (q (w 0x9fc1e583f707fa 0x1e2434d87290b36 0xee404f86790d42 0x8426180c30c12) (w 0x12ac033860b04a6 0x763078025001a 0x159a010c2b10af9 0xa4c01485e9084a))) (q (q (w 0xe843068603050e 0x341b083f50bc6 0x15cc303801d0606 0x19630780250cc6) (w 0xe941fa82790c19 0x10a42f686bb00cf 0x181c18180290652 0x12fc01286630ae6)) (q (w 0x3400e80650c26 0x22e15980aa80cb 0x8c4115800100cd 0x94c1dc86130796) (w 0xf4c032860b0066 0x15a433185730c0e 0x166c35085b70e52 0x180c19485ed0f12)))) (q (q (q (w 0x182433c87a10116 0x183c01283030186 0x17a2019c01d001a 0xe8408382870046) (w 0x181c1b0804f0a56 0xca42f686630ae6 0x19e43d0808b0c06 0xcc00e800d0606)) (q (w 0x166c1dc83f7081e 0x30c304860f0f12 0x94007860b04a6 0x15cc03386068047) (w 0x180c19485ed0cc6 0x182433c87a10116 0x183c01283030186 0x340118613003a))) (q (q (w 0x8c411580008067 0x2027c3b904a6 0xa141e8828d0022 0x184c019804f04fe) (w 0x182c12983b90046 0x1ca42db859b001e 0x1a843c4869b0ad2 0x181c06186090cf2)) (q (w 0xd2000c60f004a 0x1794045400f8e92 0x4190860300c2 0x183c012801d0606) (w 0x60068495001a 0x110a006c4890449 0x19741d240118eb2 0x8e103840a803b))))) (q (q (q (q (w 0x9c4398402589b6 0xb1c06f83588067 0x1ac29b8224806b 0x804109404f8846) (w 0x19e0c9818280cb 0x3ea035c18103cd 0xacc2c9408f813a 0x1a8c1d9409d88ea)) (q (w 0xeca055c32f013f 0x8c10940ad86f2 0x12fc01184d88187 0x37e342842307de) (w 0x961f784bf0049 0x444011848b09b5 0x1134229842f02d2 0x9ec26c4025804a))) (q (q (w 0xfbc25f82250046 0x1822075c2e30496 0xa43018497090e 0x3ac226840f085a) (w 0xc0c06f860b004a 0x13c430684ef0c22 0x3206fc4eb0c26 0x8c26e84db085a)) (q (w 0x1302006c3ed07de 0x5a42a381110916 0x3c62268453085e 0x114426c81630029) (w 0x151c10840158046 0x8c00a842f0892 0x183a00ac0f107de 0x184400a80df092a)))) (q (q (q (w 0x184c278860d09de 0x1db401140df89d6 0x121c30740f189ba 0x180c24b8609092a) (w 0x10b421180290c16 0xc400680f1081e 0x183427786110606 0x37c275861309e2)) (q (w 0x136417482248053 0xfbc006802304ea 0x1362006c247088e 0x58c01181110916) (w 0x842084c44f0eda 0x10bc2a384c109a2 0xa400681090896 0x1834277861101be))) (q (q (w 0x181c275861309e2 0x7dc30040298c0a 0xecc109853f01bf 0xacc04585590da2) (w 0xc0c39d83210c06 0xf9c020860f0c12 0xfbc088854707da 0x13a430684e70c22)) (q (w 0x13a430681630002 0x182a089c3b50002 0xc842128603090e 0x13a430683030e76) (w 0x45620784e70c22 0x183c0898451076a 0xf9c1f686090082 0x139c30884e90c1a)))))))) (q (q (q (q (q (q (q (w 0x45403040418002 0x184419782e70c1e 0x10422683b509ce 0x13a430680290c0a) (w 0x3e2020c0010c26 0xd6c32d860b0b5e 0xf9c30483c50762 0x1d241958605088e)) (q (w 0xb9c30784e70c22 0xa4020829f0536 0x430984e90c1a 0x151c213865a80c3) (w 0xba42d784c10c16 0x182430183b106b6 0x18424b84990e06 0xa7c19582e70c1e))) (q (q (w 0x184402087490536 0x184c27484e70c1a 0x10600080290c0a 0x10401480ab0769) (w 0x18600084ed0c22 0xc413b84bb09ad 0x18443d980ab8e76 0x44e000860d09da)) (q (w 0x456129855b0345 0x10ac08cc4cf0b95 0xacc08a860b0cb6 0x1c0c30786090c06) (w 0xd6c24a84970932 0x44c10f82470762 0x184403082870156 0xa4302860d09da)))) (q (q (q (w 0x27a030c0410002 0x16ec1a1409f8496 0x12741e184708157 0x2ac15582b30c1e) (w 0x6d40c885ff0112 0xecc1ad84cf0426 0x8c08886030bda 0x5a412987390eea)) (q (w 0x114c305842d085e 0xc0c04f8685089a 0x40148605076a 0x34a04fc0610082) (w 0x17d43008253018a 0x13c10481fd0c16 0xc6430182b309b6 0xa6c143830305ca))) (q (q (w 0xb9c3078749070a 0x1d241c283b1053e 0x18140208061013e 0x8a014c0010052) (w 0x3426d84c10386 0x8b404486bc8083 0xa4c30485ff0746 0xd042f484970936)) (q (w 0x9e419286030606 0x13bc30883330bda 0x13c430684eb0c26 0x941ad838101d6) (w 0x13c430684ef0c22 0x1da2012c4eb0c26 0x10b4211822505b6 0xc40068109009f))))) (q (q (q (q (w 0x18343098025048a 0x13bc27884eb0c22 0x3a2012c0290002 0x184439d832b06ee) (w 0xc627484e70c1a 0xde4173804f0b99 0xc40568612809f 0xa400080250c0e)) (q (w 0xcac137804a80c3 0x183204fc73b0642 0x27c308804f09da 0xde4030824505ce) (w 0x9430380310c26 0x184a012c0290002 0x13ac308860d002a 0x181a00ac4ef09e2))) (q (q (w 0x940008015076a 0x18343998748802b 0x184c27584e90c0e 0x5401280290002) (w 0x108c24c80d08063 0x120c24480f1085a 0x462020c00d0082 0x340208109085e)) (q (w 0x430384f10c1a 0xa40188015004a 0xa40368030801b 0x184a006c00d004a) (w 0x9401484e700da 0x3430884ef0c0e 0x56426c40018002 0x563398444801b)))) (q (q (q (w 0x4614c80110a89 0x96300820d00a5 0x4142fa402983ee 0x18241eb81788063) (w 0x132c24b847d08f6 0x15d427f86bf088a 0x4141d280110af2 0x7ec14c85f506e2)) (q (w 0x46c0b380250bd2 0x85c0af81550222 0x184c30684e10c1e 0x401481e90606) (w 0xdc4082802c8053 0x84c24a8028805b 0xe82014c4bd0c0e 0xf5432b40418522))) (q (q (w 0x17a425282990c12 0x44410681670bfe 0x13840fd82010c02 0x17fa027c15502be) (w 0x1862528053841a 0x134c0fb86090c02 0x17540b386530222 0xdc401684cb0bd2)) (q (w 0x138423a804f0bea 0x13e0aa81e90002 0xdc42f482990029 0x7ec08885f502ce) (w 0xf54106860103ee 0x127425086090bfe 0x4270804f0c1e 0xc0c10b815502be)))))) (q (q (q (q (q (w 0x183430886070426 0x8342938600802b 0x13e0da81910bfe 0x17b41ad80b301ed) (w 0x17a414c84f70742 0x13c088816102ae 0x854094830309c2 0xdc4020404f8002)) (q (w 0x171c349804f0bea 0xc0c2708475096e 0x1592027c001035a 0xa44222406d87aa) (w 0x12e42e284ff013f 0x6b4181800109c2 0x13c307806d0157 0x17fa027c21502be))) (q (q (w 0x1804088820d036e 0x2b60cb81fb040a 0x2ce270847500d1 0x1a4c266843d0741) (w 0x2ac2df85c70d7e 0xc0c00084e10972 0x183c0368371035a 0x2b42fa83710166)) (q (w 0xc0c000804f03d2 0xa43088015035a 0x5630386130c1a 0xa6240847f02f1) (w 0x12e409184e1013d 0x37a027c4e107c2 0x4b42ff8111041a 0x85c0aa84c10936)))) (q (q (q (w 0xf7c222406d8426 0xa204fc4e1052e 0x1b4308809f009e 0x194c26584cd08e6) (w 0x15d42bb84ff0d7e 0x85c0af84e10af2 0x104000821303d2 0xd4a027c00109c2)) (q (w 0x32401f807f05c2 0x23c04a80190012 0x13d406685ff01f6 0x7ec1008601041a) (w 0xd841b886050bea 0x66c05c40ab86b6 0x46c2f68111012e 0x16b404f8029062e))) (q (q (w 0x1334239806d0c22 0x15d427f86bf0996 0x5540af84e10af2 0x84c05581e9042e) (w 0xe9c0fd80308053 0x59c2f48299004a 0x1384036819d0222 0x4109821702aa)) (q (w 0x4ac02e82a8804b 0x17b404b80bb01fe 0x9430885ad062e 0x84c055804f0052) (w 0x184c3068001042e 0x612012c0150c0e 0x26c0f080d5092a 0x41c00884110c16))))) (q (q (q (q (w 0x5840a785ed0bd2 0x6ec2a381bf038a 0x57c00084e101ea 0xf5423a85968023) (w 0x15dc32984b9096e 0x1844020800109c2 0x138410a80110053 0x151a008c1ad0002)) (q (w 0xa4018c0f503f2 0x6b400084e10022 0x55c02d816e8023 0x4a406684f501e6) (w 0x2ac30285f5042a 0x441ad836106e2 0x3e2008c60d0002 0xa60e285ed061a))) (q (q (w 0xc0405b82e10101 0x364004801b002e 0x1a3c36280ff0196 0x17fc1068601012e) (w 0xc2c2f681bd0372 0xa430885ad062e 0x184c01280010022 0x892008c0150c0e)) (q (w 0xe4200ac38b070e 0xb8c395402586c6 0xcd411083388053 0xc0c35c827e8083) (w 0x8b41d983b1050e 0x1d400c8008809f 0x17609981d680b7 0x17c2036c0750011)))) (q (q (q (w 0xb741ab40758dba 0x29a04dc0e10596 0x18e204fc003000e 0x61a055c63508ea) (w 0x12437640ad8326 0x1f40724047808e 0xee422f40498182 0x30606b851280fb)) (q (w 0xa02062c1b90cb1 0x326271834705de 0x44410a81f90189 0x442062c1c1037a) (w 0x6e402940d183f2 0x5c19880b681a7 0x14407f82e70102 0x11a426c40b78126))) (q (q (w 0x7840c280b70022 0x79406c80cb0012 0x1b140d384e309c2 0x1804088814f02b2) (w 0x6e4062820f01a6 0xb3205bc1c1037a 0x12da062c34d05ba 0x65c0f0401d803a)) (q (w 0x37e0c281e081a7 0x34a075c71b0921 0x3ac24740d38322 0xd841b185fc81d7) (w 0x17d408185ec81e3 0xc5c270802481eb 0x184430285f50bda 0x41c14c8562804b))))))) (q (q (q (q (q (q (w 0x17a430486070c1a 0x2c207bc6110bda 0x177c30a40b1841a 0x1b62058c4a70162) (w 0x11d41d540f981aa 0x22081c3710526 0xdc431c4045808a 0x72078c0f10bf2)) (q (w 0x7623a84e309c2 0x36407e803d03c9 0x127c0cc80ea820f 0x5040b7842309b2) (w 0x1b82084c129029e 0x3fc02a810901a6 0x4a408380090146 0x126405b81fd042a))) (q (q (w 0x1b82084c0b101f2 0x2dc06982150252 0x92089c0b10932 0xec4303802581ea) (w 0x2fc15582fd018a 0x40400e4115893e 0x17dc31086230c3e 0x2dc0d685eb0bde)) (q (w 0x183c07a8102803b 0x17a42fa86130c22 0x2dc078801d0bda 0x1ce41f8800e803b) (w 0x743038319063e 0x128c08a83010606 0xbc405b84a7093e 0x5bc0a082150252)))) (q (q (q (w 0x44c10a8129029e 0xc08480f90932 0x37407f801b00aa 0x2c405180fb0196) (w 0x4418f82e68007 0x183c1b380b2801f 0x762fa86130c22 0x45430283010606)) (q (w 0x32c00181e9093e 0x3fc07d801b01ba 0x126405b81ad0146 0xe08480b101f2) (w 0x127c371818503cd 0xec43a5838e81e3 0x3f401e80f08207 0x2406c80fb014a))) (q (q (w 0xe05880f90006 0xc4427184e10139 0x3d42bd83a4813b 0x8840818607045a) (w 0x127403c83b70c12 0xd9c27184e108e2 0x27430783110bea 0x17b430986110bfe)) (q (w 0x144303409d8c0a 0x27415582c9004a 0x1702012c4e10c06 0x11c4307409d89c6) (w 0x2c615582b3014b 0x1d9c012804f0081 0x88411b84d9071e 0xe403c8609043e))))) (q (q (q (q (w 0xad420084030c1e 0xaac05882b3055a 0x96302860309c6 0x2741ad83670eb9) (w 0x17d43088311004a 0x50430286030bda 0x32c05f809f0106 0x1cc053800b01ba)) (q (w 0x6640df86e303c2 0xc05b810f0322 0xd9c181809c804b 0x2fc06585f50206) (w 0x138402886130676 0x3f402d81e28073 0xc3401c86068083 0x184c1b380bf013a))) (q (q (w 0x40a027c0cb0bea 0x4402882e7065e 0x4a40e3811106ca 0x2dc27184e1042a) (w 0x120c006405b8676 0x85409481c70222 0x442006c0b700b6 0x85402dc129029e)) (q (w 0x32c006818503c2 0xc04f804100e6 0x102012c0b7004a 0x27c012860501ba) (w 0x37a012c003016e 0x1ce2a381bf029e 0xbe41a3823b0ecd 0x142c3568561015e)))) (q (q (q (w 0xad4156857f0ae6 0xc3407a809d074a 0x2240d684e309c2 0xc30180b70bda) (w 0x23430280cb017e 0x17fc06c80090016 0x108c0a040af81aa 0x664069816f09b2)) (q (w 0x4a402a800d021e 0x1d1c012821501fe 0xb9c10f8751071e 0x35406c80090196) (w 0x1384028808d0c0a 0x1cc308400d8bfe 0x2740fe8311042a 0x3430782b30072))) (q (q (w 0x180c05b85ed0112 0x181406a80bf0006 0x2bc30385ff011a 0x151c0cc87088073) (w 0x1a9c26d83b1001a 0xd8c309860703fa 0x17d401c835b06ce 0x17fc04680cb0c0a)) (q (w 0xe3c3a88010801b 0x100410f82210eda 0x11cc0be847100f2 0x4c400e806900d6) (w 0x44403b831106ce 0x1b430885f50c26 0x7f40fc81f7014e 0x640f4803103f6)))))) (q (q (q (q (q (w 0x3ec07e809f004a 0x180c0d684e309c2 0x3405b85ed0006 0x2cc052401d8676) (w 0x1c343b5835b08da 0x184c03b817d0622 0x7f4053806d0c22 0x9400c81e90062)) (q (w 0x181407d80fd013e 0x180c2f6800d003a 0x360d680b70006 0x76004803d005d) (w 0x74003878100ad 0x3ec07e8019001a 0x760fb81f90222 0x86c23884950025))) (q (q (w 0x1ac3af817d0806 0x3ec03b8181006a 0x79c23780e08027 0x4c004803d007e) (w 0x3f400c81f7003a 0x41c020401381f6 0x740fe8012803b 0x7dc068401381f6)) (q (w 0x940b38056804b 0x3ec006801d042e 0x6407e402f81fa 0xcc4053403181f6) (w 0x79c0c282e7001e 0xf400880510206 0x138410b816901fa 0x1c009800d09c6)))) (q (q (q (w 0x7f40fd8031005e 0x34109802503ee 0x8e4222401381f6 0x141c36685b10506) (w 0x138400f80590a0a 0x180a00fc29509c6 0x843b9860f001e 0x3e127825509c6)) (q (w 0x39426582d90ecd 0x158428685cf0092 0x7c00783450ad6 0x32405a85ed0202) (w 0x14414a80810206 0x17d400885e906ce 0x138c27080ff009a 0x184c0af800b0c0a))) (q (q (w 0x183a005c60d042e 0x17b402782e70566 0x37430284e30022 0xe3c3a8400f8026) (w 0x440078051043e 0x37406584e309c2 0x28c04986030026 0x5a40b3800b0106)) (q (w 0x2fc00682170256 0x36406a80090196 0x7dc0fe81e901ba 0x3410980250026) (w 0x360fb82128017 0x1d4410f8221071d 0xa741508224801f 0x7e05b80b88027))))) (q (q (q (q (w 0x129c30883110c05 0x8342ff85ed0936 0xbe0db82168043 0x85c0aa819b0e0d) (w 0x25400f80bb0426 0x83405b83030bfe 0x4c0b7401f8042 0xc7c01440218e92)) (q (w 0xe6430c86170053 0x1ec0624031872a 0xe62748726806b 0x1c8a01ec4e70de5) (w 0xe5c045404189d2 0x461ca80108093 0xb2026c4990ca1 0xe5407b402d89d6))) (q (q (w 0x15627682a4809f 0x442021c4ed0085 0x6dc02cc45102ba 0x14c10b82150d6a) (w 0x12e43084069850e 0x442036c1ad0376 0x12e2039c1b7036a 0xea42bb86530a96)) (q (w 0x1cc0ae80f50c22 0x8540d680b70376 0x7c27184e1042e 0x1ca034c06900a6) (w 0x1de10b8215040a 0x1a203cc1bb042d 0x12ba034c05300ee 0x6ec02c874d053e)))) (q (q (q (w 0x1ad405b8003036e 0x14c2708217042a 0x164034860680b3 0x6ac25080ac80b3) (w 0x23a002c0050032 0x1e40294069818e 0x1e61ad839280ef 0x138c0f784750059)) (q (w 0x1284307402d803e 0x1d441ad803d00f7 0xc0f4874d095e 0x14c10b8215016e) (w 0xf5425c85bf0d7e 0x1dc30880590c1a 0x164008801f09c2 0x129430440598986))) (q (q (w 0x1ca02cc05300b2 0x184c10b8215040e 0x166031805300b2 0x8c031c0730425) (w 0x1b2011c16702c2 0x1b6029801f09c2 0x39a03bc05101d1 0x2140548087008e)) (q (w 0x17b4080822d05f2 0x113421a84250eea 0xf7403b8021076a 0x1ab432984b307a6) (w 0x17642e785d50a1a 0x11d406784cb0166 0x129c30786110c06 0x184c0f484a10936))))))))) (q (q (q (q (q (q (q (w 0x138402880c30426 0x184304801f09c6 0x17d40c4816d0bd2 0x1cc0b4811100ca) (w 0x11e029805902c6 0x126c307802d0c21 0x17a406186130942 0x44403285f502da)) (q (w 0x1640b1807302d2 0xb6023860700a6 0x11d403680c30c25 0x17a41bf85bd02ce) (w 0x12414a822d0d5a 0xacc02c801f09c6 0x180c30284a10c1e 0x126c30883d5094e))) (q (q (w 0x1834030860900a6 0x1ab40244047805a 0x181400f804700aa 0x129c30184a10c1e) (w 0x14c24d861107aa 0xb430680610c12 0x2dc0dd804e808f 0x1260308053035a)) (q (w 0x11141ea849b0c21 0x4142a2857909fe 0xa6402487850bea 0x181c00880230bd2) (w 0x14c00f84e309c2 0x184304805902be 0x12a011c02d0c1a 0x199417386b10642)))) (q (q (q (w 0x80c1d987510762 0xdc02b404986f2 0x13d4038806f000a 0x4ac093837b019a) (w 0x554088820b02ce 0x11d42c0803c800b 0x12841d9860f06b6 0x1844002810d0042)) (q (w 0x55402486130936 0x1834304821303d2 0x7bc059807a800b 0xdec1bc85f50c26) (w 0x1844257875106b6 0x2dc0dd80030e9a 0x8c0288005035a 0x7c270802d008e))) (q (q (w 0x1840e4805900a6 0x191c23a86428007 0x7e1ea84b4800b 0x782010c5a90071) (w 0x3ac26c402382fe 0xde0ba81a8805b 0xd6201cc3b50729 0x28c03a80db0de2)) (q (w 0x3ea023c5f10e7a 0x904023834d05fe 0xe541bb8375044a 0xe41cc85f10be6) (w 0xe542f983770e72 0x1802023c3990be2 0x9a024c0010006 0x3ea013c24900be))))) (q (q (q (q (w 0x100c1ac401d803a 0x1dd2025c2c708e2 0xecc1ca404f84ee 0x14e001871280a3) (w 0xecc1d8804f0b99 0xb7c3b4404f86f2 0x16639d83b080ab 0x18ec31f801f0c81)) (q (w 0x2e0058048803f 0x1fa02fc1b70d2d 0x18607680f305d6 0x1374248843100a9) (w 0x5c013405589b6 0x2e271800a802f 0x26a001c003006d 0x23c00c8009007e))) (q (q (w 0x9e06e80fd01f6 0x18410a815702dd 0x6dc06581fb00d2 0xba01bc1b9036a) (w 0x6d4006402f82ce 0x860108042801b 0x3a012c0250091 0x443a684af004e)) (q (w 0x9401780ee801f 0x3c0dc82130022 0x4440b08036801f 0x7ec1098129036a) (w 0x7e4039400f801e 0x1240078215042e 0x17c0128062801f 0x441b280488023)))) (q (q (q (w 0x1e421f400f801e 0x1afc27f81e90082 0x57c2df85c5042a 0xf5420886810972) (w 0x129c250800e804f 0xbe253874e801f 0x18ca01bc3970c5d 0xe5c0554041872e)) (q (w 0x43c0ae80548087 0x1da415f87110866 0x1f202ac39506f2 0x7940b881e90a06) (w 0x1892030c4df03ce 0xe5c31c4063872e 0x1a61cb85f880cb 0xc8439c82770b99))) (q (q (w 0xe52037c3b100db 0xa3c3b440718762 0x1c44071805480e7 0xbb202ac749072a) (w 0x11a03ac73905fa 0xeb40d681b10132 0xdd41bb82250492 0x14840014077872a)) (q (w 0x7606e801c80f3 0xe52018c02f0061 0xe5c31840298052 0x101401b8041004e) (w 0x9ec3b284a3009a 0x6c4351873900ca 0xc401486370066 0xc0c1918051008e)))))) (q (q (q (q (q (w 0x9e01c839509be 0xeca014c03501f5 0x9c31580318e82 0xe5c31a4027872a) (w 0xe5418f83b48067 0x12c0354027804e 0x9e013874e806b 0xe541da83210c55)) (q (w 0xcbc0184037804e 0xdc1ca8027076a 0x2e40978016804f 0xeb404b868d0d22) (w 0xc0200bc027072a 0x9c1ca83ad0052 0xe5419183b08053 0xde19083b08063))) (q (q (w 0xe5414f87410179 0x1063238039804e 0x182025c2fd00e5 0x37400e86e7022e) (w 0xdec2fd85b30c52 0xee4017861d06b6 0x127c32184a30c7a 0x1d141ca80390c7e)) (q (w 0x12e0258070809b 0xe43228005009a 0x1043a2849f004e 0x42c36d40058e8a) (w 0x7a01cc217042a 0x8430d862700f2 0xbc26f803902be 0x11d421c8027050e)))) (q (q (q (w 0xd6401f86d6803f 0xfe3a280dd0dce 0x7c03b80210c35 0x57c1ad8027050e) (w 0xe543a2837b0072 0x75401f8611005e 0xa4041809705fe 0x1401387410482)) (q (w 0x127c2518745072a 0x184c3a280270096 0xafc0368054800b 0x141bc80730586) (w 0x12643a28027072a 0x127c31540058e9e 0xc1968052803f 0xf42ec85230a02))) (q (q (w 0x1a400f81ef0066 0xbc30c806506b6 0xa7c35286548043 0x18c0d88021002a) (w 0xbc31586190c6e 0x9c13a8395000a 0x860518044802b 0x28201cc49f0e9d)) (q (w 0x1d9401484070042 0x90435280050d92 0xdd401387410e92 0x5401c874f072a) (w 0x12643154015808e 0x3f400c80568043 0x2841a7825d01f6 0xdd43a480130e06))))) (q (q (q (q (w 0x9c1ca80150042 0x2fc02e4015800a 0x20c1db80fb0812 0x140436a800308be) (w 0x12dc2e485bd0a46 0x5d403883030632 0x6c400f80330086 0x9c1ca84df0c6e)) (q (w 0x18ac2f98015000a 0xdc031802f0c32 0xe00a83950c56 0xe543a7807500e1) (w 0xe00a8003000a 0xd200ac09100b1 0x127c04f80a70cfe 0x3ec07e846d0032))) (q (q (w 0x1406e802f003a 0xb0433280708053 0x374014835506ae 0x7e0018027003e) (w 0xac0f3813d0011 0x15a014c005005e 0x6401480070026 0xdd400e80fb01fa)) (q (w 0x1a1c06e8027072a 0x7c3a2800781ba 0x1254009c003072a 0x6400380208033) (w 0xe1ca80030026 0x1d2405e82eb002d 0x282003c395004e 0x1d94018874b04be)))) (q (q (q (w 0x1407f80fb0076 0x1c04b83950646 0xa003c0030c56 0x6c00440138062) (w 0x3ec01d834d0602 0xc8c04b80c101fe 0x1d3c0018013072a 0x1bc0134003800e)) (q (w 0x11c2003c003072a 0x1c541ff875b00ce 0xcdc33a84850582 0x1a1c06e80d7092a) (w 0xbc24f87510762 0xc002874506f2 0xde40034009872a 0x1d1400483950006))) (q (q (w 0x5402740078e9e 0xde401c80070062 0x1400183950e8a 0x13b427386468007) (w 0x139c2748644800b 0x260018010800f 0x1600380050c91 0x2003c0030091)) (q (w 0xc01240018006 0x126c001800e8023 0x16c1094003800a 0x2c0004005842a) (w 0x58c00882148003 0xa004c00900be 0x8540118159005a 0x3400481f9000a))))))) (q (w 0x84c0fe8002800b 0x340028111036e 0x424d80070012 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h79 h80 h87 h95 h96 h97 h103 h111 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u39 := (R (R (R Z4022 u23 23) u87 87) u103 103)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have good : Claims4 f s1585105 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 Z1538 96),Z2733,(R (R Z4018 u23 23) u87 87)⟩,⟨(R Z510 u66 66),(R (R u39 Z1982 39) u55 55),Z2978,(R Z510 u66 66)⟩,⟨Z788,(R Z2218 u111 111),Z3339,Z788⟩,⟨Z1280,Z2363,Z3765,Z1280⟩⟩,⟨⟨Z172,(R u98 Z1736 98),(R Z2779 u50 50),Z4048⟩,⟨(R u79 Z555 79),Z2055,(R u127 (R u123 Z3057 123) 127),(R u79 Z555 79)⟩,⟨(R u18 Z974 18),Z2255,Z3572,(R u18 Z974 18)⟩,⟨Z1344,Z2456,Z3813,Z1344⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1826 98),(R Z2881 u55 55),Z4160⟩,⟨Z625,Z2096,(R Z3123 u128 128),Z625⟩,⟨(R (R Z1072 u81 81) u87 87),Z2285,Z3661,(R (R Z1072 u81 81) u87 87)⟩,⟨(R u96 Z1437 96),Z2525,Z3860,(R u96 Z1437 96)⟩⟩,⟨⟨Z389,(R (R Z1901 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),Z389⟩,⟨Z664,(R u98 Z2152 98),(R u63 Z3236 63),Z664⟩,⟨(R u96 Z1222 96),Z2332,Z3733,(R u96 Z1222 96)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2665,Z3883,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z1542 96),(R Z2749 u119 119),(R (R Z4028 u23 23) u87 87)⟩,⟨Z522,(R u39 Z2013 39),Z3003,Z522⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2228,Z3399,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1288,Z2369,Z3786,Z1288⟩⟩,⟨⟨(R Z191 u66 66),(R u39 Z1751 39),Z2787,Z4061⟩,⟨Z568,(R Z2060 u103 103),(R u123 Z3068 123),Z568⟩,⟨(R u82 Z1007 82),Z2259,Z3601,(R u82 Z1007 82)⟩,⟨(R Z1364 u59 59),Z2460,Z3827,(R Z1364 u59 59)⟩⟩,⟨⟨Z261,(R u98 Z1838 98),Z2898,Z4167⟩,⟨(R u79 Z646 79),(R Z2112 u97 97),(R Z3199 u61 61),(R u79 Z646 79)⟩,⟨(R u18 Z1087 18),(R Z2302 u61 61),Z3683,(R u18 Z1087 18)⟩,⟨Z1447,Z2597,Z3864,Z1447⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1916 34),(R u123 Z2942 123),(R u1 Z420 1)⟩,⟨Z703,(R u98 Z2160 98),(R u63 Z3266 63),Z703⟩,⟨(R u96 Z1226 96),Z2341,Z3739,(R u96 Z1226 96)⟩,⟨Z1500,Z2679,(R (R Z3900 u23 23) u87 87),Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2755,(R (R Z4032 u23 23) u87 87)⟩,⟨Z542,(R u39 Z2019 39),(R Z3015 u114 114),Z542⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2233,Z3495,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1316 82),(R u63 Z2385 63),Z3794,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u39 Z1765 39),Z2799,Z4128⟩,⟨Z595,Z2070,Z3087,Z595⟩,⟨(R u82 Z1011 82),Z2267,Z3633,(R u82 Z1011 82)⟩,⟨Z1404,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3831,Z1404⟩⟩,⟨⟨(R u39 Z307 39),(R u39 Z1855 39),(R (R Z2909 u119 119) u128 128),(R u39 Z307 39)⟩,⟨Z653,(R u34 Z2119 34),Z3221,Z653⟩,⟨(R u82 Z1107 82),(R (R Z2323 u111 111) u125 125),Z3697,(R u82 Z1107 82)⟩,⟨(R Z1469 u61 61),(R (R Z2620 u55 55) u59 59),Z3874,(R Z1469 u61 61)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1936 98),(R Z2963 u125 125),(R u65 Z437 65)⟩,⟨(R Z720 u80 80),Z2170,(R u63 Z3272 63),(R Z720 u80 80)⟩,⟨Z1235,Z2345,Z3756,Z1235⟩,⟨Z1519,(R Z2697 u114 114),Z3929,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2767,Z4040⟩,⟨Z546,Z2031,(R u127 (R u123 Z3050 123) 127),Z546⟩,⟨(R (R Z938 u17 17) u23 23),Z2250,Z3517,(R (R Z938 u17 17) u23 23)⟩,⟨(R u82 Z1329 82),(R u63 (R u39 Z2399 39) 63),Z3801,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 Z1802 34),Z2859,Z4132⟩,⟨(R Z614 u80 80),Z2083,(R Z3096 u59 59),(R Z614 u80 80)⟩,⟨(R (R Z1044 u17 17) u23 23),Z2274,Z3641,(R (R Z1044 u17 17) u23 23)⟩,⟨(R u96 Z1426 96),Z2499,Z3840,(R u96 Z1426 96)⟩⟩,⟨⟨Z378,(R Z1877 u33 33),Z2920,Z378⟩,⟨(R u79 Z658 79),(R u34 Z2137 34),(R (R Z3225 u125 125) u128 128),(R u79 Z658 79)⟩,⟨(R u82 Z1115 82),(R (R Z2328 u111 111) u125 125),Z3718,(R u82 Z1115 82)⟩,⟨Z1478,Z2654,Z3879,Z1478⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1944 98),Z2969,(R u65 Z449 65)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z2195 u59 59),Z3327,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1254,Z2358,Z3761,Z1254⟩,⟨(R u96 Z1528 96),(R (R Z2722 u55 55) u61 61),Z3951,(R u96 Z1528 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1539 96),Z2745,(R (R Z4023 u23 23) u87 87)⟩,⟨Z512,(R (R u39 Z1983 39) u55 55),Z2992,Z512⟩,⟨Z790,Z2223,Z3341,Z790⟩,⟨(R Z1282 u81 81),Z2365,Z3773,(R Z1282 u81 81)⟩⟩,⟨⟨Z174,(R u98 Z1739 98),Z2781,Z4049⟩,⟨(R u79 Z556 79),Z2056,(R u127 (R u123 Z3061 123) 127),(R u79 Z556 79)⟩,⟨(R u18 Z981 18),Z2256,Z3579,(R u18 Z981 18)⟩,⟨Z1347,Z2457,Z3816,Z1347⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1828 98),(R Z2883 u55 55),Z4162⟩,⟨Z627,Z2102,Z3177,Z627⟩,⟨Z1076,(R Z2297 u61 61),Z3665,Z1076⟩,⟨(R u96 Z1438 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3861,(R u96 Z1438 96)⟩⟩,⟨⟨(R Z403 u80 80),Z1905,(R (R Z2938 u59 59) u61 61),(R Z403 u80 80)⟩,⟨Z674,(R u98 Z2154 98),(R u63 Z3246 63),Z674⟩,⟨(R u96 Z1223 96),Z2333,Z3735,(R u96 Z1223 96)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2670 u50 50),Z3884,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z1551,(R (R Z2750 u119 119) u125 125),(R (R Z4029 u23 23) u87 87)⟩,⟨Z528,(R u39 Z2014 39),Z3004,Z528⟩,⟨(R u82 Z906 82),Z2229,Z3439,(R u82 Z906 82)⟩,⟨(R u18 Z1290 18),Z2370,Z3787,(R u18 Z1290 18)⟩⟩,⟨⟨Z194,(R u39 Z1752 39),Z2788,Z4114⟩,⟨Z571,Z2064,Z3071,Z571⟩,⟨(R u82 Z1008 82),Z2261,Z3613,(R u82 Z1008 82)⟩,⟨(R Z1388 u95 95),Z2461,Z3828,(R Z1388 u95 95)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1839 98),Z2901,(R Z298 u66 66)⟩,⟨(R u79 Z647 79),(R Z2114 u97 97),(R Z3200 u61 61),(R u79 Z647 79)⟩,⟨(R u18 Z1089 18),Z2307,Z3684,(R u18 Z1089 18)⟩,⟨Z1453,(R (R Z2615 u55 55) u59 59),Z3866,Z1453⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1917 34),(R u123 Z2952 123),(R u1 Z421 1)⟩,⟨Z716,(R u98 Z2161 98),(R u63 Z3267 63),Z716⟩,⟨Z1227,Z2342,Z3741,Z1227⟩,⟨Z1507,Z2680,Z3901,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2761,(R (R Z4033 u23 23) u87 87)⟩,⟨(R u79 Z543 79),(R u39 Z2020 39),(R Z3017 u114 114),(R u79 Z543 79)⟩,⟨Z917,Z2235,Z3496,Z917⟩,⟨(R u82 Z1319 82),(R u63 Z2388 63),Z3795,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1770 u33 33),(R Z2802 u114 114),Z4129⟩,⟨Z607,Z2076,(R Z3092 u59 59),Z607⟩,⟨Z1023,Z2269,Z3635,Z1023⟩,⟨Z1414,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3833,Z1414⟩⟩,⟨⟨(R u79 Z328 79),(R u39 Z1866 39),(R (R Z2910 u119 119) u128 128),(R u79 Z328 79)⟩,⟨Z654,(R u34 Z2122 34),Z3222,Z654⟩,⟨(R u82 Z1109 82),(R Z2324 u111 111),Z3703,(R u82 Z1109 82)⟩,⟨(R Z1470 u61 61),Z2647,Z3875,(R Z1470 u61 61)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1937 98),Z2965,(R u65 Z443 65)⟩,⟨(R Z721 u80 80),Z2172,Z3317,(R Z721 u80 80)⟩,⟨Z1242,Z2354,Z3758,Z1242⟩,⟨Z1520,Z2700,Z3930,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 Z1719 34),Z2768,Z4045⟩,⟨Z547,Z2051,(R u127 (R u123 Z3051 123) 127),Z547⟩,⟨Z970,Z2252,Z3521,Z970⟩,⟨(R u82 Z1331 82),Z2435,Z3803,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1803 34),Z2871,Z4153⟩,⟨(R Z616 u80 80),(R Z2086 u33 33),(R u123 Z3100 123),(R Z616 u80 80)⟩,⟨Z1058,Z2276,Z3644,Z1058⟩,⟨(R u96 Z1427 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3854,(R u96 Z1427 96)⟩⟩,⟨⟨Z382,Z1886,Z2922,Z382⟩,⟨(R u79 Z659 79),(R u98 Z2145 98),(R (R Z3226 u125 125) u128 128),(R u79 Z659 79)⟩,⟨(R u82 Z1119 82),Z2329,Z3719,(R u82 Z1119 82)⟩,⟨Z1479,Z2655,Z3880,Z1479⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1948 98),Z2971,(R u65 Z450 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z2196 u59 59),Z3328,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1262,Z2359,Z3762,Z1262⟩,⟨(R u96 Z1529 96),(R (R Z2724 u55 55) u61 61),Z3957,(R u96 Z1529 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1540 96),(R (R Z2747 u119 119) u125 125),(R (R Z4024 u23 23) u87 87)⟩,⟨Z516,(R (R u39 Z1984 39) u55 55),Z2997,Z516⟩,⟨Z792,Z2224,Z3392,Z792⟩,⟨(R Z1285 u81 81),Z2367,Z3774,(R Z1285 u81 81)⟩⟩,⟨⟨Z185,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2782,Z4055⟩,⟨(R u79 Z557 79),Z2057,(R u127 (R u123 Z3062 123) 127),(R u79 Z557 79)⟩,⟨(R u18 Z985 18),Z2257,Z3591,(R u18 Z985 18)⟩,⟨Z1349,Z2458,Z3823,Z1349⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1836 98),(R Z2884 u55 55),Z4163⟩,⟨Z628,Z2103,Z3194,Z628⟩,⟨(R u18 Z1077 18),(R Z2299 u61 61),Z3680,(R u18 Z1077 18)⟩,⟨(R u96 Z1439 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3862,(R u96 Z1439 96)⟩⟩,⟨⟨(R Z405 u80 80),(R u34 Z1910 34),(R u123 Z2940 123),(R Z405 u80 80)⟩,⟨Z694,(R u98 Z2157 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z694⟩,⟨Z1224,Z2337,Z3737,Z1224⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2673 u50 50),Z3885,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z1566 63),(R (R Z2752 u119 119) u125 125),(R (R Z4030 u23 23) u87 87)⟩,⟨Z532,(R u39 Z2016 39),(R Z3012 u114 114),Z532⟩,⟨(R u82 Z907 82),Z2230,Z3458,(R u82 Z907 82)⟩,⟨(R u18 Z1293 18),Z2371,Z3789,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u39 Z1763 39),Z2793,Z4121⟩,⟨Z573,Z2065,Z3085,Z573⟩,⟨(R u82 Z1009 82),Z2262,Z3620,(R u82 Z1009 82)⟩,⟨Z1394,Z2472,Z3829,Z1394⟩⟩,⟨⟨Z300,Z1852,(R (R Z2906 u119 119) u128 128),Z300⟩,⟨(R u79 Z648 79),(R Z2115 u97 97),(R Z3201 u61 61),(R u79 Z648 79)⟩,⟨(R u18 Z1094 18),Z2309,Z3686,(R u18 Z1094 18)⟩,⟨Z1455,(R (R Z2616 u55 55) u59 59),Z3868,Z1455⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1922 34),(R u123 Z2953 123),(R u1 Z426 1)⟩,⟨(R Z718 u80 80),(R u98 Z2163 98),(R u63 Z3269 63),(R Z718 u80 80)⟩,⟨(R u96 Z1228 96),Z2343,Z3745,(R u96 Z1228 96)⟩,⟨Z1509,Z2690,(R (R Z3922 u23 23) u87 87),Z1509⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2762,Z4034⟩,⟨(R u79 Z544 79),(R u39 Z2021 39),(R u127 (R u123 Z3045 123) 127),(R u79 Z544 79)⟩,⟨Z926,Z2240,Z3503,Z926⟩,⟨(R u82 Z1322 82),(R u63 (R u39 Z2390 39) 63),Z3799,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1781,(R Z2804 u114 114),Z4130⟩,⟨(R Z612 u80 80),Z2077,(R Z3093 u59 59),(R Z612 u80 80)⟩,⟨Z1032,Z2272,Z3637,Z1032⟩,⟨(R u96 Z1421 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3835,(R u96 Z1421 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u39 Z1867 39),(R Z2911 u128 128),(R u79 Z331 79)⟩,⟨(R u79 Z656 79),(R u34 Z2128 34),Z3223,(R u79 Z656 79)⟩,⟨(R u82 Z1113 82),(R (R Z2325 u111 111) u125 125),Z3706,(R u82 Z1113 82)⟩,⟨(R Z1471 u61 61),Z2652,Z3876,(R Z1471 u61 61)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1942 98),Z2966,(R u65 Z446 65)⟩,⟨Z722,(R Z2191 u59 59),Z3318,Z722⟩,⟨Z1248,Z2356,Z3759,Z1248⟩,⟨(R Z1521 u32 32),Z2706,(R (R Z3943 u23 23) u87 87),(R Z1521 u32 32)⟩⟩⟩,⟨⟨⟨Z139,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2776 u50 50),Z4046⟩,⟨(R u79 Z550 79),Z2052,(R u127 (R u123 Z3055 123) 127),(R u79 Z550 79)⟩,⟨(R u18 Z971 18),Z2253,Z3522,(R u18 Z971 18)⟩,⟨(R u82 Z1332 82),Z2446,Z3806,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1811 34),Z2875,Z4154⟩,⟨(R Z617 u80 80),(R Z2089 u33 33),(R u123 Z3107 123),(R Z617 u80 80)⟩,⟨Z1069,Z2281,Z3651,Z1069⟩,⟨(R u96 Z1432 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3858,(R u96 Z1432 96)⟩⟩,⟨⟨Z385,Z1898,(R (R Z2933 u59 59) u61 61),Z385⟩,⟨(R u79 Z660 79),(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128),(R u79 Z660 79)⟩,⟨(R u82 Z1120 82),Z2330,Z3721,(R u82 Z1120 82)⟩,⟨Z1481,Z2656,Z3881,Z1481⟩⟩,⟨⟨Z460,(R u39 Z1959 39),Z2972,Z460⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u123 Z2199 123),Z3333,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1268,Z2361,Z3763,Z1268⟩,⟨(R u96 Z1530 96),(R (R Z2726 u55 55) u61 61),Z3960,(R u96 Z1530 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1541 96),(R (R Z2748 u119 119) u125 125),(R (R Z4025 u23 23) u87 87)⟩,⟨Z521,Z2011,Z3001,Z521⟩,⟨Z795,Z2226,Z3397,Z795⟩,⟨(R Z1286 u81 81),Z2368,Z3784,(R Z1286 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),Z1746,Z2783,Z4060⟩,⟨Z562,(R Z2059 u103 103),(R u127 (R u123 Z3063 123) 127),Z562⟩,⟨(R u82 Z997 82),Z2258,Z3596,(R u82 Z997 82)⟩,⟨Z1358,Z2459,Z3826,Z1358⟩⟩,⟨⟨Z249,(R u98 Z1837 98),Z2897,Z4164⟩,⟨(R u79 Z645 79),Z2109,(R Z3198 u61 61),(R u79 Z645 79)⟩,⟨(R u18 Z1083 18),(R Z2300 u61 61),Z3682,(R u18 Z1083 18)⟩,⟨Z1444,Z2594,Z3863,Z1444⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1911 34),(R u123 Z2941 123),(R u1 Z417 1)⟩,⟨Z697,(R u98 Z2158 98),(R u63 Z3265 63),Z697⟩,⟨(R u96 Z1225 96),Z2339,Z3738,(R u96 Z1225 96)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2678,Z3886,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1643 96),Z2753,(R (R Z4031 u23 23) u87 87)⟩,⟨(R u79 Z539 79),(R u39 Z2017 39),(R Z3013 u114 114),(R u79 Z539 79)⟩,⟨(R u82 Z910 82),Z2231,Z3488,(R u82 Z910 82)⟩,⟨(R u18 Z1299 18),Z2380,Z3791,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u39 Z1764 39),Z2794,Z4127⟩,⟨Z590,Z2067,Z3086,Z590⟩,⟨(R u82 Z1010 82),Z2266,Z3632,(R u82 Z1010 82)⟩,⟨Z1398,(R (R Z2482 u111 111) u128 128),Z3830,Z1398⟩⟩,⟨⟨(R u39 Z304 39),(R u39 Z1854 39),(R (R Z2907 u119 119) u128 128),(R u39 Z304 39)⟩,⟨Z651,Z2117,Z3220,Z651⟩,⟨(R u82 Z1103 82),Z2311,Z3688,(R u82 Z1103 82)⟩,⟨Z1464,(R (R Z2619 u55 55) u59 59),Z3873,Z1464⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1932 98),(R u123 Z2954 123),(R u65 Z434 65)⟩,⟨(R Z719 u80 80),Z2166,(R u63 Z3270 63),(R Z719 u80 80)⟩,⟨(R Z1231 u87 87),Z2344,Z3749,(R Z1231 u87 87)⟩,⟨Z1510,Z2691,Z3923,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2763,Z4039⟩,⟨(R u79 Z545 79),Z2028,(R u127 (R u123 Z3049 123) 127),(R u79 Z545 79)⟩,⟨Z937,Z2242,Z3506,Z937⟩,⟨(R u82 Z1325 82),(R u63 (R u39 Z2396 39) 63),Z3800,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1799,(R Z2805 u114 114),Z4131⟩,⟨(R Z613 u80 80),Z2080,(R Z3094 u59 59),(R Z613 u80 80)⟩,⟨Z1043,Z2273,Z3639,Z1043⟩,⟨(R u96 Z1425 96),Z2488,Z3837,(R u96 Z1425 96)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u39 Z1868 39),Z2912,(R (R Z349 u87 87) u103 103)⟩,⟨(R u79 Z657 79),(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128),(R u79 Z657 79)⟩,⟨(R u82 Z1114 82),(R (R Z2326 u111 111) u125 125),Z3716,(R u82 Z1114 82)⟩,⟨(R Z1473 u61 61),Z2653,Z3878,(R Z1473 u61 61)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1943 98),Z2968,(R u65 Z447 65)⟩,⟨(R Z723 u80 80),(R Z2193 u59 59),Z3325,(R Z723 u80 80)⟩,⟨Z1251,Z2357,Z3760,Z1251⟩,⟨(R u96 Z1527 96),(R (R Z2721 u55 55) u61 61),Z3944,(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨Z159,(R u98 Z1735 98),(R Z2778 u50 50),Z4047⟩,⟨(R u79 Z551 79),Z2054,(R u127 (R u123 Z3056 123) 127),(R u79 Z551 79)⟩,⟨(R u18 Z973 18),Z2254,Z3525,(R u18 Z973 18)⟩,⟨Z1337,Z2453,Z3810,Z1337⟩⟩,⟨⟨(R u65 Z233 65),Z1824,(R Z2880 u55 55),Z4158⟩,⟨Z618,Z2091,Z3111,Z618⟩,⟨(R (R Z1070 u81 81) u87 87),Z2283,Z3654,(R (R Z1070 u81 81) u87 87)⟩,⟨(R u96 Z1433 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3859,(R u96 Z1433 96)⟩⟩,⟨⟨Z386,(R (R Z1900 u97 97) u103 103),(R (R Z2934 u59 59) u61 61),Z386⟩,⟨Z663,(R u98 Z2151 98),(R u63 Z3235 63),Z663⟩,⟨Z1182,Z2331,Z3722,Z1182⟩,⟨Z1490,Z2664,Z3882,Z1490⟩⟩,⟨⟨(R Z509 u66 66),(R (R u39 Z1979 39) u55 55),Z2977,(R Z509 u66 66)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u123 Z2212 123),Z3335,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1274,Z2362,Z3764,Z1274⟩,⟨Z1536,Z2732,(R (R Z4017 u23 23) u87 87),Z1536⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
