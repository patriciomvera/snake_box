import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2563650 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 102264782405656) (lf 141838208024582) (lf 141838208024582)) (lf 11879653543) (lf 14027399367) (lf 62129722499121)) (node (node (lf 1140973575) (lf 138554169589866) (lf 1140973575) (lf 1140973575)) (lf 131403384971407) (lf 981902380739747986) (lf 16712106168)) (node (lf 100615582834823) (lf 12685058227) (lf 139103053766861) (lf 3162407)) (node (lf 8117414157133615939732) (lf 103366643826858) (lf 132506789404841) (lf 3359079))) (node (node (node (lf 10134610055) (lf 133051376877596) (lf 10134610055) (lf 10134610055)) (lf 58827026554891) (lf 128656552321162) (lf 1990771)) (node (lf 114908697043081) (lf 7583703085) (lf 14832803989) (lf 139104597409980)) (node (lf 828746454143238280) (lf 1396146674501730326) (lf 1827031) (lf 3359031)) (node (lf 2214797329) (lf 4094009373) (lf 1630362445917470794) (lf 3375473))) (node (node (node (lf 900812294652502150) (lf 117660227125306) (lf 900812294652502150) (lf 900812294652502150)) (lf 1053944578930204810) (lf 15906480269) (lf 66528306159669)) (node (lf 12013707411) (lf 32439284441139) (lf 66526426882121) (lf 3187075)) (node (lf 50031738707987) (lf 8120639543) (lf 15705358563) (lf 3440961)) (node (lf 12081004712) (lf 4094107697) (lf 62129722712141) (lf 3424633))) (node (node (node (lf 11476885643) (lf 119861129461846) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 63227623530515) (lf 139104664330421)) (node (lf 954862087519248530) (lf 133602810945683) (lf 999920078253867210) (lf 3178773)) (node (lf 85835946946058649289785356) (lf 833265998702641304) (lf 8781695141208057757862) (lf 3162451)) (node (lf 127005875314855) (lf 56630687883271) (lf 139104396091565) (lf 3539327)))) (node (node (node (node (lf 9799024774) (lf 126454038577176) (lf 9799024774) (lf 9799024774)) (lf 12416589993) (lf 14027399305) (lf 13577380161132188794928)) (node (node (lf 9961448974183116652550) (lf 136355683172466) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1071953480082866318) (lf 1744981) (lf 2072701)) (node (lf 118209782145159) (lf 12416622741) (lf 14832803997) (lf 3244331)) (node (lf 2214813711) (lf 102816283967642) (lf 136905372803241) (lf 3178857))) (node (node (node (lf 13355901063) (lf 131953073193006) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 5167996941) (lf 1666395090623021106)) (node (lf 7674638247921714299016) (lf 7583703057) (lf 48934106587159) (lf 1139544861982818492)) (node (lf 1946378259) (lf 101717107859607) (lf 14966988961) (lf 3506487)) (node (lf 2214830097) (lf 103916399665309) (lf 131407546245323) (lf 3482023))) (node (node (node (lf 2885804043) (lf 131953878499386) (lf 2885804043) (lf 2885804043)) (lf 3020251149) (lf 1513254010118275088) (lf 13724918087124272185396)) (node (lf 14161207443) (lf 32439284424723) (lf 51133398212635) (lf 3285391)) (node (lf 102814874558603) (lf 8120639541) (lf 57731273482279) (lf 3547567)) (node (lf 56628540153895) (lf 1441222253529727024) (lf 68727060930637) (lf 3219847))) (node (node (node (lf 42333143965709) (lf 131956025983066) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 12470404365078758055954) (lf 1135043461982617780)) (node (lf 3691192343) (lf 133603213598867) (lf 999919527894007962) (lf 3359007)) (node (lf 88521223397525) (lf 33539064487979) (lf 1908841) (lf 3490135)) (node (lf 127005338427527) (lf 118210990497927) (lf 1080994218401956012) (lf 100065222246416)))) (node (node (node (node (lf 4764852231) (lf 138548666662936) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 58829979623499) (lf 132507057856689)) (node (lf 95667176464522) (lf 3288719405) (lf 6241853525) (lf 14020102025498824900668)) (node (lf 963870386017198214) (lf 16443154581) (lf 139103053717661) (lf 3408175)) (node (lf 1288081172622163990) (lf 4094124061) (lf 1117024664621465768) (lf 3359083))) (node (node (node (lf 92918464454791) (lf 117659958689846) (lf 92918464454791) (lf 92918464454791)) (lf 129205167038635) (lf 14832738507) (lf 133605898215603)) (node (lf 1812127763) (lf 97318524493969) (lf 12617996333166656798742) (lf 1949918)) (node (lf 50029725442067) (lf 101167352135830) (lf 14899970208) (lf 3391803)) (node (lf 10805813393) (lf 139100906021021) (lf 131407411962027) (lf 3424627))) (node (node (node (lf 5033517067) (lf 1753174) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 16174948553) (lf 136905641320661)) (node (lf 10182981059645284720658) (lf 11289668611578937106450) (lf 12765570287405265141786) (lf 3449251)) (node (lf 120409073868939) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 3342661)) (node (lf 56628540137479) (lf 696397) (lf 13429788193594314162220) (lf 3441021))) (node (node (node (lf 95118293049483) (lf 128658296356966) (lf 95118293049483) (lf 95118293049483)) (lf 25841409253391) (lf 133605361361107) (lf 66527500640313)) (node (lf 5838659603) (lf 1482805) (lf 68725718605853) (lf 3490079)) (node (lf 121506572230805) (lf 1414163272303001642) (lf 66527500754985) (lf 3440987)) (node (lf 1035927981128999046) (lf 126457260597382) (lf 16175194343) (lf 119856431841296)))) (node (node (node (node (lf 9597689991) (lf 119857237147676) (lf 9597689991) (lf 9597689991)) (lf 32438747504683) (lf 120410282221707) (lf 1085498367919587504)) (node (lf 97316511015053) (lf 3288719377) (lf 14832804051) (lf 139104664527037)) (node (lf 101715094462601) (lf 31339772698647) (lf 6376087639) (lf 3211569)) (node (lf 1318945) (lf 68723570860077) (lf 1925227) (lf 3178861))) (node (node (node (lf 92919001391241) (lf 131953610063926) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 15906513101) (lf 133605831098546)) (node (lf 5570256915) (lf 132503030800529) (lf 122060220809366) (lf 8658034801)) (node (lf 6107127827) (lf 3825655861) (lf 1859683) (lf 3277117)) (node (lf 160532187676712) (lf 1135011022429913260) (lf 1062978719843958954) (lf 3277173))) (node (node (node (lf 13624254603) (lf 1966192) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 1080978823225868432) (lf 134706483601589)) (node (lf 99516339658901) (lf 100617462112403) (lf 121510733373595) (lf 3383707)) (node (lf 981886983818403978) (lf 136901614297257) (lf 128108608413863) (lf 3162443)) (node (lf 100617059377319) (lf 1745101) (lf 139104127639757) (lf 3408255))) (node (node (node (lf 918828891648401546) (lf 138553901154406) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360112928808026126) (lf 120410953375891) (lf 13872528070709319761976)) (node (lf 5838921751) (lf 4094107701) (lf 16980353243) (lf 3227941)) (node (lf 121508719763613) (lf 103916399648939) (lf 13282196222757367775272) (lf 3514795)) (node (lf 7046766631) (lf 5973286983) (lf 16040911023) (lf 136349106503696))))) (node (node (node (node (node (lf 1138823) (lf 1245208) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 15638012103) (lf 62129454063665)) (node (node (lf 3154255887) (lf 133057014022256) (lf 3154255887) (lf 3154255887)) (lf 792729753094504590) (lf 1089988771796639890) (lf 136905574121656)) (node (lf 118207768879239) (lf 12148170901) (lf 121510733389981) (lf 3211559)) (node (lf 8117414157133615939724) (lf 103366643826842) (lf 136904835915977) (lf 3424615))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (lf 10994520702001000833034) (lf 5436448843) (lf 1666395641519816786)) (node (lf 114910844559497) (lf 62125695672337) (lf 16443416725) (lf 139104597278908)) (node (lf 828750302635278472) (lf 1396146124410372118) (lf 14967070935) (lf 3408183)) (node (lf 270361) (lf 8389107757) (lf 1630362445917470762) (lf 3408241))) (node (node (node (lf 1138699) (lf 119859250413626) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 1712209) (lf 68727329415221)) (node (lf 14161191059) (lf 63225610018867) (lf 66526426882073) (lf 3195139)) (node (lf 50031738707979) (lf 66524279136297) (lf 16242229475) (lf 3473729)) (node (lf 1368103) (lf 4094107681) (lf 62129722712109) (lf 3449251))) (node (node (node (lf 13624369291) (lf 128657222615126) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 63228026216531) (lf 1135043461982863540)) (node (lf 1237015) (lf 102816619585683) (lf 999920078253867162) (lf 3227925)) (node (lf 85837127537679366701088780) (lf 1116994424628740264) (lf 1044962122311188646) (lf 3293523)) (node (lf 127004935774343) (lf 1468220762355195910) (lf 132507057627309) (lf 83572547584016)))) (node (node (node (node (lf 1105927) (lf 128653061865496) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 15638012041) (lf 13577380161131920359472)) (node (node (lf 96216999387275) (lf 138555109113976) (lf 96216999387275) (lf 96216999387275)) (lf 1071953480082833550) (lf 5973385299) (lf 68727329366109)) (node (lf 819738705199775878) (lf 16443187381) (lf 16980353229) (lf 3309867)) (node (lf 2214780943) (lf 1548349) (lf 132506789159081) (lf 3211625))) (node (node (node (lf 13356032135) (lf 136351119769646) (lf 13356032135) (lf 13356032135)) (lf 96218878664843) (lf 7315529805) (lf 134706483716307)) (node (lf 7674638256168252850316) (lf 91882494582086001678942224) (lf 47834326425623) (lf 1056863)) (node (lf 1946378251) (lf 100617327796375) (lf 14832771233) (lf 3522871)) (node (lf 2214797329) (lf 139100906021045) (lf 130307900334283) (lf 3539313))) (node (node (node (lf 5033287691) (lf 133053390143546) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 16174948557) (lf 13724936101522781667380)) (node (lf 12013756563) (lf 63225878470707) (lf 12765570287955625001034) (lf 3293443)) (node (lf 120407060603019) (lf 3825541145) (lf 1612345848116297798) (lf 3178821)) (node (lf 30239724199943) (lf 1441222253529727008) (lf 68727060930605) (lf 3375485))) (node (node (node (lf 9887797121270329483274) (lf 133055537627226) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189349415) (lf 120410953392339) (lf 2039929)) (node (lf 5838675991) (lf 837769598330101906) (lf 1810525) (lf 3408159)) (node (lf 103914654638235) (lf 33539064487963) (lf 66528037642343) (lf 3539287)) (node (lf 127005875298439) (lf 127008023044231) (lf 1135037413930401964) (lf 102264245534736)))) (node (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 58829979607051) (lf 132507057660081)) (node (lf 95667176464518) (lf 62125695688749) (lf 7852466261) (lf 14020102025498824769596)) (node (lf 963870385950048390) (lf 1499191) (lf 139103053652125) (lf 3440943)) (node (lf 1288081172622163982) (lf 8389107771) (lf 1080992019110232232) (lf 3391851))) (node (node (node (lf 110510650499207) (lf 119858981978166) (lf 110510650499207) (lf 110510650499207)) (lf 129204227498123) (lf 15906480331) (lf 134156727894226)) (node (lf 3422740499) (lf 132503030849705) (lf 12617996332616565440534) (lf 8658067577)) (node (lf 50029725442059) (lf 101167352037526) (lf 122060556337312) (lf 3440955)) (node (lf 10805780625) (lf 139100905971869) (lf 1071986469458690250) (lf 3506547))) (node (node (node (lf 9597722763) (lf 1785946) (lf 9597722763) (lf 9597722763)) (lf 11879686315) (lf 14027399313) (lf 136905641320629)) (node (lf 86321931657363) (lf 11289920813158069854226) (lf 122610379350227) (lf 3482023)) (node (lf 837755303000948874) (lf 101717107974297) (lf 131407277777123) (lf 3162439)) (node (lf 10846928735012546469894) (lf 178126521466952) (lf 139104396091627) (lf 3539325))) (node (node (node (lf 112710479093899) (lf 131956831289446) (lf 112710479093899) (lf 112710479093899)) (lf 1360113478899417126) (lf 120410819158163) (lf 13872528070710125199448)) (node (lf 47832446984211) (lf 3825639475) (lf 12839492372788570325020) (lf 3522847)) (node (lf 103914386186381) (lf 1414163272303001626) (lf 66528037642313) (lf 3490139)) (node (lf 1384489) (lf 126458200121478) (lf 16175194287) (lf 126453501706256)))) (node (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 58827026571307) (lf 129206375243915) (lf 1085498367919390896)) (node (lf 114908697059469) (lf 7583703087) (lf 16443416787) (lf 139104664395965)) (node (lf 6789122479188201341064) (lf 30239992635415) (lf 778331) (lf 3162419)) (node (lf 2214830105) (lf 68723570860061) (lf 59930565173323) (lf 3244397))) (node (node (node (lf 110511187435657) (lf 136351656640566) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 14027432077) (lf 2007157)) (node (lf 5570453523) (lf 797232803100295312) (lf 118211594469526) (lf 1056889)) (node (lf 3959644171) (lf 66524279136309) (lf 63229100089443) (lf 3350935)) (node (lf 1417385) (lf 1135011022429913244) (lf 1071985919098699946) (lf 3342709))) (node (node (node (lf 10403045515) (lf 1982578) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 1728595) (lf 139104933028053)) (node (lf 117108525703317) (lf 133602945179827) (lf 122610245066955) (lf 3244301)) (node (lf 981886983751221386) (lf 136901614297241) (lf 131407143526567) (lf 3342667)) (node (lf 96218610196615) (lf 14228750536) (lf 139104127639725) (lf 3441023))) (node (node (node (lf 918828892453707914) (lf 131957099724906) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524510375) (lf 133605092909203) (lf 136905641238713)) (node (lf 47832446984199) (lf 7852204085) (lf 14832853149) (lf 3260709)) (node (lf 121506572181645) (lf 103916399648923) (lf 13282196226605859799080) (lf 3162467)) (node (lf 3825606697) (lf 7047028807) (lf 1080995317913796782) (lf 138548129792016))))) (node (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 13490512009) (lf 13577380161132188991568)) (node (node (lf 3154239499) (lf 136355548954736) (lf 3154239499) (lf 3154239499)) (lf 1071953480082866342) (lf 1089990970819895442) (lf 16712007864)) (node (lf 118209782161559) (lf 16443154611) (lf 139103053766813) (lf 3309863)) (node (lf 8117414155484147122316) (lf 103366643761306) (lf 136904835915945) (lf 3457383))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 10994736874783114616842) (lf 6241755211) (lf 1666395641519816754)) (node (lf 6493974569610265067656) (lf 3288670225) (lf 1098999269653364884) (lf 139104060407996)) (node (lf 828750302635262088) (lf 101717107957927) (lf 14967087313) (lf 3424567)) (node (lf 270353) (lf 8389107741) (lf 1630362445917274154) (lf 3441009))) (node (node (node (lf 1006739467) (lf 126456320278586) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 62127843418129) (lf 68727597867093)) (node (lf 10403111059) (lf 63225878454323) (lf 51133398278219) (lf 3227907)) (node (lf 102814874558611) (lf 66524279136281) (lf 16242262243) (lf 3506497)) (node (lf 30239724216359) (lf 4094042145) (lf 68726792478797) (lf 3539321))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 50033618214931) (lf 1117027414004367540)) (node (lf 1677910035) (lf 133603213631667) (lf 999920078253801626) (lf 3375389)) (node (lf 85837127663781805736280084) (lf 1116994424494424216) (lf 1071984270166769830) (lf 3359063)) (node (lf 100617059360903) (lf 1468229558448218118) (lf 139104127393965) (lf 85771570872336)))) (node (node (node (node (lf 1543626759) (lf 131951596797976) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 1044949476249747592) (lf 132507192074449)) (node (lf 96216999387271) (lf 1071952929991475342) (lf 6241820755) (lf 68727329366077)) (node (lf 963853893275631750) (lf 12685058197) (lf 14832738461) (lf 3326251)) (node (lf 1812127759) (lf 4094124085) (lf 136904835670185) (lf 3309929))) (node (node (node (lf 7305658333200028598407) (lf 102266795671606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204361732267) (lf 7315628109) (lf 134706483716275)) (node (lf 7674638256168252850312) (lf 97318524526737) (lf 12617996333166656897094) (lf 25636634718)) (node (lf 3959660571) (lf 828762948696850582) (lf 14899970256) (lf 3211577)) (node (lf 88521223381137) (lf 103916399599773) (lf 130307900334251) (lf 3359091))) (node (node (node (lf 2885902347) (lf 136351925076026) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 14027432081) (lf 13724936103172250435636)) (node (lf 14161240211) (lf 63225610002451) (lf 12765570287955625000986) (lf 3326211)) (node (lf 120409073885339) (lf 8120639529) (lf 1612345848116297766) (lf 3227973)) (node (lf 56628540203047) (lf 1441222253529661472) (lf 13429734148749316948012) (lf 3391869))) (node (node (node (lf 86321394720907) (lf 136354072559706) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349391) (lf 133605092925651) (lf 66528306077785)) (node (lf 47832447000599) (lf 1089971177462849682) (lf 68725718605909) (lf 3440927)) (node (lf 121506840682651) (lf 33539064422427) (lf 62129454243881) (lf 3359067)) (node (lf 819750800968704134) (lf 126458200129735) (lf 1135039063399170220) (lf 1179664)))) (node (node (node (node (lf 4764917767) (lf 102265050841116) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123400) (lf 1486246156249423882) (lf 132506789224625)) (node (lf 1187857) (lf 3288719401) (lf 7852499029) (lf 14020102025498287898684)) (node (lf 1253401) (lf 31339772796967) (lf 9298154428528259072156) (lf 3457327)) (node (lf 1288081172622131214) (lf 33539064504349) (lf 1117020816129196200) (lf 3457387))) (node (node (node (lf 92919001325703) (lf 126456051843126) (lf 92919001325703) (lf 92919001325703)) (lf 102816082649227) (lf 13758980237) (lf 134156727894194)) (node (lf 5570224147) (lf 132503030849681) (lf 122060220809414) (lf 8658067569)) (node (lf 50031738724379) (lf 100617260679318) (lf 14899871904) (lf 3506491)) (node (lf 88521156264080) (lf 139100905906333) (lf 1071986469458690218) (lf 3539315))) (node (node (node (lf 10403029131) (lf 1884262) (lf 10403029131) (lf 10403029131)) (lf 12684992683) (lf 132505178546321) (lf 139104664576213)) (node (lf 99516071190675) (lf 11289920815357093109778) (lf 121510733439179) (lf 3514795)) (node (lf 981870491076804746) (lf 136901614297269) (lf 128108608643271) (lf 3211591)) (node (lf 10847144907794660253702) (lf 1679561) (lf 132507057873101) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 133056342933606) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417102) (lf 133604958691475) (lf 13872528070710125199416)) (node (lf 3691175943) (lf 4094074931) (lf 14832853205) (lf 3178789)) (node (lf 121506572230797) (lf 1414163272302936090) (lf 66528037642281) (lf 3178845)) (node (lf 3288670247) (lf 1646665) (lf 16040943847) (lf 128652524994576)))) (node (node (node (node (lf 11208302727) (lf 128653330300956) (lf 11208302727) (lf 11208302727)) (lf 58827831877675) (lf 129207314768011) (lf 1085498367650955440)) (node (lf 114908697059465) (lf 62125695688721) (lf 14295916693) (lf 139104127525053)) (node (lf 720660063086346376) (lf 1396146674501828646) (lf 778327) (lf 3277107)) (node (lf 2214830097) (lf 4094074909) (lf 59930564976683) (lf 3342701))) (node (node (node (lf 110512261243017) (lf 138550679928886) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654346) (lf 15906611405) (lf 68727597867123)) (node (lf 10134659219) (lf 1080961229026328744) (lf 122060220711062) (lf 1056881)) (node (lf 6107127819) (lf 3825655849) (lf 194620672491619) (lf 3375425)) (node (lf 1482921) (lf 1135011022429847708) (lf 1941613) (lf 3252619))) (node (node (node (lf 11476787339) (lf 2031736) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 50033618231379) (lf 139104933028021)) (node (lf 810733705035423890) (lf 102816485367955) (lf 122610245066907) (lf 3162383)) (node (lf 1286173) (lf 136901614280857) (lf 1071984270166999238) (lf 3244369)) (node (lf 127005338443943) (lf 1630279) (lf 130307900154029) (lf 3473791))) (node (node (node (lf 1171471) (lf 133056611369066) (lf 1171471) (lf 1171471)) (lf 131403519221931) (lf 133605361344659) (lf 16712106216)) (node (lf 100615582834835) (lf 4094074901) (lf 139103053766869) (lf 3309861)) (node (lf 6936696433977169445004) (lf 103916399583387) (lf 136905372803303) (lf 3309923)) (node (lf 7046832169) (lf 7047094345) (lf 1974385) (lf 85772107743256))))) (node (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 15638077641) (lf 13577380161132188991536)) (node (node (lf 3154239495) (lf 138554572243056) (lf 3154239495) (lf 3154239495)) (lf 8781442908838841073806) (lf 1089990970954113170) (lf 136905574121656)) (node (lf 118209782145171) (lf 12685090997) (lf 16980353237) (lf 3162411)) (node (lf 8117414157133615890572) (lf 846779546229620890) (lf 136905372803273) (lf 3539303))) (node (node (node (lf 11208417415) (lf 1425454) (lf 11208417415) (lf 11208417415)) (lf 10994736881380184383498) (lf 7315497035) (lf 1666395641519685682)) (node (lf 7674566190327676371080) (lf 7583703081) (lf 1761367) (lf 1139544861982818492)) (node (lf 1269787) (lf 101717107957911) (lf 14967087265) (lf 3473719)) (node (lf 2214830105) (lf 95509714816837451367415836) (lf 1630361895557480490) (lf 3457393))) (node (node (node (lf 1812062219) (lf 128655343566906) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 62127843385361) (lf 68727597867061)) (node (lf 12013723795) (lf 63225475784723) (lf 51133398278171) (lf 3260675)) (node (lf 120407060603027) (lf 3825639449) (lf 1892455) (lf 3522881)) (node (lf 56628003282983) (lf 3825606689) (lf 68726792478765) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 128657491050586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8707709976289488486540) (lf 63227757748243) (lf 1135041812513849524)) (node (lf 1677910023) (lf 133602945163411) (lf 990912328639266970) (lf 3490077)) (node (lf 85837127663781805736280076) (lf 1531963) (lf 1071983720075411622) (lf 3408215)) (node (lf 127005875364007) (lf 127008023060679) (lf 1135039063399416012) (lf 95667175669776)))) (node (node (node (node (lf 2617368583) (lf 136349643374616) (lf 2617368583) (lf 2617368583)) (lf 12416524425) (lf 1663051) (lf 132507057856721)) (node (lf 79174434898054) (lf 1450033) (lf 7852433491) (lf 14020102025498824900700)) (node (lf 963870386017198226) (lf 16443220149) (lf 16980353181) (lf 3359023)) (node (lf 1288047087359016974) (lf 4094124077) (lf 1117024664621465800) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 1490998) (lf 84122371432583) (lf 84122371432583)) (lf 102815948431499) (lf 14027432139) (lf 134706483585203)) (node (lf 7674638256168252833928) (lf 132503030849709) (lf 12617996333166656897046) (lf 1958111)) (node (lf 6107144219) (lf 101167352135846) (lf 122060556337312) (lf 3359035)) (node (lf 10805813401) (lf 139100906021037) (lf 130307900137643) (lf 3391859))) (node (node (node (lf 5033385995) (lf 138550948364346) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 132505178579089) (lf 139104933028083)) (node (lf 14161436819) (lf 63225878437907) (lf 12765570287955624935450) (lf 3350935)) (node (lf 120409073868947) (lf 8120639513) (lf 1612345848116068390) (lf 3293509)) (node (lf 56628003266567) (lf 1441222253261226016) (lf 13429788191944845393964) (lf 3416479))) (node (node (node (lf 95117487743115) (lf 138553095848026) (lf 95117487743115) (lf 95117487743115)) (lf 26941189316623) (lf 118211795902611) (lf 66528306077753)) (node (lf 3691175955) (lf 1089973376486105234) (lf 68725718605901) (lf 3473695)) (node (lf 103914386186389) (lf 11584825526706189451290) (lf 66527500755017) (lf 3391835)) (node (lf 1035923583082487942) (lf 117661167575174) (lf 16175194347) (lf 117657408552976)))) (node (node (node (node (lf 4765048839) (lf 1277980) (lf 4765048839) (lf 4765048839)) (lf 1400875) (lf 129207314784459) (lf 1085498367919587536)) (node (lf 26939175854093) (lf 62125695688745) (lf 6241820693) (lf 139104664527069)) (node (lf 101715631349911) (lf 31339772796951) (lf 1826911) (lf 3522863)) (node (lf 1288081172219478030) (lf 68723570860085) (lf 1117024664621220008) (lf 3539307))) (node (node (node (lf 110511187370119) (lf 128655075131446) (lf 110511187370119) (lf 110511187370119)) (lf 129205167055019) (lf 14832771277) (lf 134156727763122)) (node (lf 3422773267) (lf 132503030833297) (lf 999917328870719638) (lf 1056893)) (node (lf 3959644179) (lf 1515577) (lf 14765654176) (lf 3522875)) (node (lf 368681) (lf 851282596235411612) (lf 1071986469458493610) (lf 3178869))) (node (node (node (lf 11476770955) (lf 1917034) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 16174948497) (lf 139104664576181)) (node (lf 117108257235091) (lf 102816619602099) (lf 121510733439131) (lf 3547567)) (node (lf 981886983818403986) (lf 101717107875993) (lf 128108608643239) (lf 3342663)) (node (lf 10847144912192706764806) (lf 1745097) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 136354877866086) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899384334) (lf 133605361377491) (lf 13872528070710125068344)) (node (lf 5838659591) (lf 7852171315) (lf 14832853197) (lf 3195173)) (node (lf 121508719730843) (lf 1414162721943142426) (lf 13282160193960348811304) (lf 3318163)) (node (lf 3825541159) (lf 5436416071) (lf 16040943791) (lf 131951059927056)))) (node (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 58827831894059) (lf 119860459298954) (lf 1085497268139327664)) (node (lf 114910844559503) (lf 3288702993) (lf 16443482325) (lf 139104597410012)) (node (lf 828750302635278484) (lf 1396146674501828630) (lf 1827035) (lf 3309875)) (node (lf 270365) (lf 8389107765) (lf 58830516477995) (lf 3285391))) (node (node (node (lf 900812294115631238) (lf 1523770) (lf 900812294115631238) (lf 900812294115631238)) (lf 1053937981860438154) (lf 14832738445) (lf 66528306159701)) (node (lf 10403094675) (lf 1466419) (lf 66526426882133) (lf 3162371)) (node (lf 6107389979) (lf 3825655833) (lf 133606435250403) (lf 3408193)) (node (lf 1482925) (lf 1135011022027194524) (lf 68727060930667) (lf 3375481))) (node (node (node (lf 13624270987) (lf 2064508) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 63227757764691) (lf 136905641074869)) (node (lf 954862087250813074) (lf 133603213615283) (lf 120410684874907) (lf 3244303)) (node (lf 33537319477275) (lf 136901614182553) (lf 1071984270166999206) (lf 3342673)) (node (lf 100616656707719) (lf 56630687899719) (lf 139104396091597) (lf 3506559))) (node (node (node (lf 1140973579) (lf 136355146301546) (lf 1140973579) (lf 1140973579)) (lf 131403384971431) (lf 1089990970954121427) (lf 136905574121656)) (node (lf 118207768879251) (lf 12416622771) (lf 121510733455517) (lf 3326245)) (node (lf 8117288054694580748428) (lf 102816351084699) (lf 132506789404873) (lf 3342691)) (node (lf 7046897705) (lf 7047159881) (lf 62129722695729) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9a446c4770969 0x9d23f3c2a90536 0x1f5c3c0488f8106 0x22463eb86e88f03) (w 0x22560c888938e7a 0x64244bc7d70e79 0x3141c14899827e 0x1d1e36b87469137)) (q (w 0x1b543a2489d879e 0xe0a3a2c6f1079e 0x1f0c3e0489f824e 0xf3a450c7410f83) (w 0x14fc2ae48a38552 0x1c3e3eb870e914b 0x2112453c56b0ce5 0x1ab2454c865027e))) (q (q (w 0x1bc436a87df8fbe 0x1ab2456c1951157 0x1efc457c6d90faa 0x22ce3eb87be9163) (w 0x1cba45ac34f0ced 0x1ddc37e472f8fae 0x22de1e981b90e9e 0x1e1245cc8b10ced)) (q (w 0x22f62a888bb8da6 0xcd445fc2030661 0x230e45888a69183 0xcc2459c8b30e41) (w 0x81c2cb48c5866e 0x232623b84e0918f 0x1f54465c7d70f41 0x23362b586ad0c16)))) (q (q (q (w 0x1e6a379c6d70de5 0x6e42e786f90f7a 0x233e11b828c8b9f 0xcc2468c1cd04e5) (w 0x79419948d385ca 0x1c3c3d048d58202 0x2366172838091af 0x1f8246dc29b079d)) (q (w 0x1bba46ec6ad0dae 0x207a377c7150f52 0xe4440c48df8722 0x38c19848e18796) (w 0x1f6e3ed86ac91c7 0x64a472c1030979 0x87c13a48e7827e 0x23ae338860a91d3))) (q (q (w 0x1c6a476c2e90011 0xb4c37a871b8f8e 0xd0418e42d38372 0x23c61c983c891df) (w 0x181a479c30b0cd1 0x12f214bc2970aea 0x10041f848f58802 0xa2402f85b691ef)) (q (w 0x23e611682af0bae 0xbaa44fc38b113d 0x96435048fb85fe 0x1cbc39e48fd84aa) (w 0x1c4e38982768e5f 0x1b8a47fc5d30c2d 0x14c236dc6db0f7a 0x1ef43a646e38a3e))))) (q (q (q (q (w 0x240e0f3855e9203 0x652482c5d30b65 0x19f2483c3cd1126 0xec41c149098b0e) (w 0x1b6636c87ca9217 0x14d208dc3570235 0x1b44392490d88a2 0x1c9636c86e88da3)) (q (w 0x1cfe3e687cf0e7d 0x51e0a3814b0011 0x1cc2487c7d70ed9 0x52400449118f9e) (w 0x243c3e54913828a 0x237646e872a921f 0x2456285850707b5 0x9dc48bc6d30e29))) (q (q (w 0xcdc19049198e86 0x56400381569237 0x56628e885082af 0x19da390c7d70e41) (w 0x1c8439e491d9142 0x1ca2490c321123f 0x248e37883210daa 0x1efc3b2c7d70ec9)) (q (w 0x182c46586e8924b 0x232e36886ec8dd3 0x249e30586d70f55 0x1ab438a87a90fb9) (w 0x1c5a494c2770e2b 0x79c19a492b8dae 0x24be28083da925b 0x1bc2498c7cf0f99)))) (q (q (q (w 0x81c0e046d58daa 0x1cb43e486f68de3 0x1b2438e472d8372 0xf4a364c6fb05aa) (w 0x1b3c37f49338e96 0x16c14646cf8372 0x32c19280090dff 0x24d611483850702)) (q (w 0x1bc249bc64f0d01 0x1bc634086850ca6 0x24e61c180610701 0x12e249dc2350011) (w 0x8dc2db493d88f2 0x25063278634927f 0x1dba4a1c53f0b69 0x112c29649458f9e))) (q (q (w 0x196c2c3891507b6 0x19f24a3c6810d0a 0x16042b249498c9e 0x146c430494b83ba) (w 0x17e42b2494d8a3a 0x79c146494f83ce 0x21d4231886492a3 0xe4c1c8882492a7)) (q (w 0xf3444b87d492ab 0xe4440d47d58d5a 0x15ac2a74957908a 0x256e3a2819492b3) (w 0xe121a8c72d06a1 0x1bfe35782350dfe 0x2fc250817101c1 0xc0e18180e082e3)))))) (q (q (q (q (q (w 0x1652396c8f70c39 0x23de30d8619080e 0x2576422812d1035 0x257e07e82e30661) (w 0x17b24b0c6d30f4d 0x1f5c3c849638872 0xe6c10f83748f23 0x259e14c83ce92cb)) (q (w 0x1ccc3d8c7c30f61 0x1f5e3eb87ac8e67 0x187430c84390bd5 0x10824b5c21112d3) (w 0x25b627184e90862 0xaea4b7c6d70f69 0x1cfc1e549718412 0x73443249738d26))) (q (q (w 0x15ac30249759066 0x1ebc3e7872292ef 0x85c15f838092f3 0x1b643d6497b8716) (w 0x19e23d6c6930db3 0xc1c1c1497d8f7e 0x1cbc1b9497f85fe 0x1f1c35f49818796)) (q (w 0x6e400086f51307 0x261e10d8221130b 0x9e23d7c7cf0f5d 0xd0443f4989843e) (w 0x70c15f832c9317 0x1b0435f8000865b 0x1b0649887a28d7f 0x19e24c6c63d0c4d)))) (q (q (q (w 0x902459c3211166 0x1f3c388498f84a6 0xd0440749918e62 0x1cbc1ba4993867e) (w 0x213410f882a932b 0x265e0e683209057 0x1a4a36bc6d70e6d 0x7342a847378c7a)) (q (w 0x266e36987269333 0x267603080630b75 0x16ea4cfc9790c4d 0xf3a4d0c05d00be) (w 0x15ac4be49a38682 0x26962e985b492fb 0x1a7a369c6d30e85 0x1b4c3d349a78c76))) (q (q (w 0x18ec1c586a28da7 0x26ae2e9869e9353 0x12da497c4fd125d 0x53c27149ad81fe) (w 0x1e563d48794935f 0x26c6352830f0d3d 0x26ce12a825b0511 0x19923c2c99b0f09)) (q (w 0x266e352869f061e 0x1e4a4dac2cb06e5 0x26de39187938f9e 0x120a4dcc63b0d41) (w 0x184c2f449bb8936 0x26f636b83708c27 0x9d24dfc57f0c2d 0x127c35248d791ae))))) (q (q (q (q (w 0x1d863e387609383 0x217a3acc7c70eb1 0x15a433c49c38c7a 0x228e35588a2938b) (w 0x20a641482990fed 0x20a24e3c2690536 0x16fc34a48298fce 0x272e10b83889393)) (q (w 0x18224e6c47709d1 0x1f0c3c149cf8b7e 0x1f0e45f81ee8f07 0xf6a45fc4f709c9) (w 0x13d427049d189ee 0x275627b84e093a7 0x25be395896f0c51 0x138a4ebc02b0979))) (q (q (w 0x8342ca49d98862 0xeda4edc6170c36 0x10041ed43b784b6 0x277629684bd085e) (w 0xcd24efc5170d61 0x6ec1b249e1857e 0x27962fa854293c7 0x12641ed49e78b72)) (q (w 0x1a14185866693d3 0x13d44e849eb8cfa 0x27b6261867693a3 0x27be19b85690d09) (w 0x164a4f8c2ff06c1 0x27ce33e86810422 0x27d60a681030369 0x1c5e2b589270e2d)))) (q (q (q (w 0xcd2493c20303dd 0x260c3a549f78f86 0x15023a5c3d30002 0x26124c1c5f90bee) (w 0x19a24fcc2c10592 0x27f634d89fb861e 0x18d24ffc45107b5 0xb9419a4a018a72)) (q (w 0x14d421b85309407 0x281e1728388940b 0x209a504c38b0d49 0x19f2505c7ed0532) (w 0x11dc25c4a0d8b1a 0x140420b84e4941f 0x284e24f86329423 0x1a8a50ac47109c6))) (q (q (w 0x8443404a1789f2 0x20c3f44a198cfa 0x1b2636481b89437 0x10fe21b843f0151) (w 0x13a24a1c5f51285 0xdec0a949d993b2 0x3ac0c84a1d8196 0xb9431c4a1f8a3a)) (q (w 0xb6616c83309443 0x22e2511c7cf0dd5 0x25143ec4a258c7a 0x101c2008564944f) (w 0x28ae29f86329453 0x138c27080630841 0x1adc1d283ca945b 0xc143178664945f))))))) (q (q (q (q (q (q (w 0x1aec48e83ca9463 0x14c40d88458923b 0x28ce1ec83d70a5a 0x168251ac43d0bd5) (w 0x15f430e4a378b7e 0x1dbe511876e9473 0x11241e989010eb9 0x240635785308ebb)) (q (w 0x288e232845d0e95 0x1ea43eec7dd0d59 0xa3c2b4861c8f53 0x28ee1a783cf0cf2) (w 0x28d24ffc44b13fd 0x28f630e861704be 0x28fe182830f0701 0x1ff2520c12d0321))) (q (q (w 0x102521c7e3033a 0x291605780ab0032 0x1d6a523c7d90d59 0x420a86cd0e76) (w 0x292e2ec85b29493 0x18d2458c8b10cf1 0xafc31b4a4d85ca 0x237646e831e949f)) (q (w 0x18ec5274a51857e 0x294e4558190949f 0x281a52ac337063d 0x16042af4a578476) (w 0x291a52dc1e114b3 0x297e3e68a5d8f9e 0x8f2455c8ab1131 0x297c3474a6184b2)))) (q (q (q (w 0x77c1ab833294c7 0x1f343e787d894cb 0x1d463a883d28f9b 0x7042f681e314b1) (w 0x1f3e39f869483c7 0x1e9a3ecc60f0cf9 0x1ea630287a78f52 0x1a523b4c7790ed1)) (q (w 0x8f23e6c6ad0f9a 0x1b5c3f04a59800e 0x12d2533c6ad06ee 0x1d1c5174a6987e2) (w 0x1cae3a4872a94d7 0x1d2625a80290971 0x2a2536c0f9063d 0x1d245344a6f8062))) (q (q (w 0x29c601381ee94d3 0x29c2539c32f0662 0x29c61978331037a 0x64253ac5ef0d61) (w 0x10e42964a7781f2 0x29ee1ed8a79887a 0xcca53ec56b0a95 0x3241984a7f8412)) (q (w 0x157c10186849503 0x7842af4a838b0a 0x194c16d8634950b 0x107c00183ee950f) (w 0x2a2e2fa86b09513 0xfba3a6c74d07a5 0x1574546c55f0056 0x15744638566951f))))) (q (q (q (q (w 0x1cc652e8730918f 0xc3c1c14a5d86ea 0x2a4e2be867c9523 0x1a7a54ac49b0cf9) (w 0x105c4ea4a978c9e 0x2a66103859293ab 0xf4a54dc13f099d 0xc1433443d38e9e)) (q (w 0x15ea3a7c6330c72 0x7e62a5855103f2 0x13a23b9c7790ee5 0x225c3b64a9d82a2) (w 0x225e2f789da8edb 0x1a7a398c73106e5 0x19420f4a9f89fa 0x1a7a550c5b50b66))) (q (q (w 0x2a9632a8aa38a0e 0x182a553c1270999 0x289c2664aa98886 0x245434f4a278d5a) (w 0xde412a823c9557 0x2abe2be8616955b 0x1532558c127144d 0x9c1974ab38386)) (q (w 0x18c20f4ab58662 0x3060608302956f 0x27f2181c5231399 0x148429649cd893e) (w 0x229e35c88a693fb 0x299244cc51b1131 0x17cc47c4a658202 0xa5e35c829691f3)))) (q (q (q (w 0x28ca4e9c52113a5 0x1b2c0004a338a12 0x1b3636680008d97 0x2361c6c30001) (w 0x1b1c00046c58d8a 0x1b1e37a81b88003 0x6e237ac6f70371 0x1bec0dc46f78df2)) (q (w 0x6e637e81b88df3 0x1b9a356c7e10d59 0x1f1c3bd46e78ef2 0x1bf63e387528df7) (w 0x1c0236ec7c70db9 0x1f1c38347018f8e 0x1b0e3e486c28e0f 0x1b1237ac7c90de9))) (q (q (w 0x1ef437b46c58f7a 0x1d363de874c8def 0x1be2000c79f0001 0x1ddc3b146f98f3e) (w 0x1b2e3bb86ca8ea7 0x1c321e9c77707a5 0x1cec366470d8e76 0x1cee24d8a308d9b)) (q (w 0x23c2309c4390c25 0x11ac4e947638d6e 0x1de628e8a768eef 0x1dee26084bf07a5) (w 0x19f23cfc2550381 0x165430e47bd8c1a 0x276c2f5825f0376 0x1f2619388fa8f8f)))))) (q (q (q (q (q (w 0x1a443f0c3c10ce9 0x258449887bf0c0e 0x23c63ee8a47115e 0xf2a00ec01d03dd) (w 0x10f430d49d38722 0x120406786349463 0x15bc2b888b694ef 0x2aee030823e9573)) (q (w 0x2af600280c913ed 0x8fa55fc255077d 0x2b061c4838304aa 0x1cf2561c007019a) (w 0x227c2664ac5915e 0x282c1e64ac78d26 0x1e9e3d386089593 0x287a38fc6cb0e3d))) (q (q (w 0xdca565c7df0daa 0x6e2566c391025a 0x1cac18f4acf8ef6 0x2b4e097877895a3) (w 0x18e2509c4991425 0x1ac256ac6350936 0x97c2f54ad78be2 0x17a256cc6170c3a)) (q (w 0x2a8c56dc6a304c6 0x3dc07886cc9547 0xe8c3674add832a 0x2b863288a9295bf) (w 0x22da392c7250d29 0x2b141e74ae38ae6 0x2b9e49c823e95cb 0x14ca574c6cd0efd)))) (q (q (q (w 0x1b043484aeb8362 0x2bbe14783cc95db 0x22861e788a10cf1 0x1592578c45b0c6d) (w 0x4bc50f4af38386 0x280615f8a0095eb 0x28f23e6c5bf0f99 0x16fc3d34a3d8afa)) (q (w 0x2bde100832e8f4f 0x11dc57cc42f09c1 0x2bee27b851f13fa 0xf2a57ec52114d1) (w 0x166c3474ac5958a 0x166e49884cb0c46 0x189a57fc8930795 0x9642f64b01857e))) (q (q (w 0x12f2582c5bb1607 0x16f43024b0781c6 0x8c0044b098d3e 0x238e15f88e29617) (w 0x1e32586c63b0c45 0x174c5504b0f87a6 0x2c4e56b8a689623 0x29a2574cae90a79)) (q (w 0x3140044b1588d6 0x2c661c88ac4962f 0x2c6e2e585c9116d 0x2a5258ec2bf0c49) (w 0xf9254aca2d0c1a 0x1a7a58fc6cd0eae 0x2c8632d8adb95b6 0x1de2591c65b0d3d))))) (q (q (q (q (w 0x116c25c4b25824e 0x2ca631d8680964f 0x1f52595c693066e 0x1b4c3054b2d8726) (w 0x13c42664b2f879e 0x33c55e4b31825e 0x2cce18786a4957b 0x2cd609382bf0705)) (q (w 0x37a3b8c7b10ee1 0x2cde0c38183017e 0x1446288851307b5 0x1a3a289c6cf0f39) (w 0x3242424b398b7e 0x173259dc4bd096a 0x15fc2ae45cd8f36 0x189259ec3e70be2))) (q (q (w 0xf9c2ae4b3f8a72 0x2d0e1ea8aa09683 0x2d1620184010c2d 0x2d1e30d84070c31) (w 0xf3a5a4c3a30371 0xfac4724b4b851e 0x22962fa88a491cb 0x16ca5a6c53f0e9d)) (q (w 0x2d462fa8b4f8a7e 0x192e33c82fb0c95 0x2d4e32a846d0c65 0x12f2325c64b0ce5) (w 0x195c31a4b55820a 0x2d66219842096af 0x16ca3bec77d0a79 0x23fa5adc5d5082e)))) (q (q (q (w 0x10942d048ff8bde 0x1b3c3c74b5d885a 0x2d861f384b496bf 0x13925b1c63d1671) (w 0x8525b2c151083a 0x10742734b678072 0x30409044e782a2 0x159c201855e96d3)) (q (w 0x18dc34d838296d7 0x19a44798a7096db 0x2d3c2188aa094e3 0xfac25e4b6f8a7e) (w 0x2dce18082ec96e3 0xf6a5bac389070a 0x2d1425a4b7787d2 0x2dee15f831e96f3))) (q (q (w 0x2de62f785d316f1 0xf3a5bec62b0d41 0x5241c24b7f8e7a 0x2a825c1c23b1703) (w 0xd343b14b7d96fa 0x33c5614b85854e 0xd3415383c89587 0x1a4c32386451636)) (q (w 0x8c42f64b878d2a 0x2cea5c4c5bb0b66 0x2cea5c5c3d70802 0x2b625c6c3d707ce) (w 0x2e3e1ea85f10afe 0x2e4621c83d91335 0x3345c9c42109c9 0x2e565168483000e)))))))) (q (q (q (q (q (q (q (w 0x23fc550857f0a85 0xcba5cbc5d30bde 0x2f40704b9985ca 0x2db205ec123024a) (w 0x554240811d0182 0xfcc00180050052 0xfce1eb803b081a 0x26a645c89a90795)) (q (w 0x13fe28184ff07b5 0x16cc2dd843d1605 0x1bdc38482248a07 0x2db61f484bc9607) (w 0x157c2ae802b03d9 0xccc17f82ee9737 0x17c451e4b9d866a 0x2e7e2c383da947b))) (q (q (w 0x2dc25a0c5831681 0x127c4f54ba18212 0xf5c2c389ea9747 0x2e9e4f48a68974b) (w 0xcca5d4c3930795 0xf325d5c4bd0ab2 0xca40f64bad8726 0x12f42b180270406)) (q (w 0x19741aa867e975f 0x292e20b8a4a9763 0x2ece2ed83af0d49 0x2ed632e83ab0d45) (w 0x1764352837d0b71 0xbb2508c4171422 0x2ede1c083850196 0x284652586af1421)))) (q (q (q (w 0x279650889e50d61 0x292e1eb840713d5 0x2ee63ed87b10c45 0x2eee33e85690a9d) (w 0xe0a5dec3550d01 0x199a5dfc3a905ae 0xd643424bc1861e 0x1a125e2c5851787)) (q (w 0x2f1e2c486190412 0xaea5e4c5d30bde 0x10c44fe4bcb84a6 0x6f43334bcd885e) (w 0x27fc47f4bcf8b26 0x2f462908b3a91ff 0xe025e9c6531779 0x2e6a5eac2e50462))) (q (q (w 0x11f431c4bd79506 0x2f6e13186a297b3 0x13825eec0e90321 0xf6a5efc43d0866) (w 0xb941c14be1886e 0x2f962fd86b097c7 0x2a5a5f3c5e10d41 0x18ca5f4c3db0bbe)) (q (w 0xb945394a7794ee 0xaac37a871897d7 0xf5c32d89f28557 0x24cc3ac84148e33) (w 0x18a417b864c8eb3 0xadc30d4bed8c46 0xd6c5eb4bef8bae 0x2c841ed4bd78d0a))))) (q (q (q (q (w 0x2fc6203867c9643 0x24bc591cb2307b5 0x2fd61828a9097e7 0xf9227fc4ff09c9) (w 0x2fde25784ad002a 0x2fe61ed85d91335 0x2fee15082a70d9d 0x2ff62b881c90a99)) (q (w 0x29da5ffc0f90329 0x2c9c2664c018c76 0x11ec08384b89807 0x301e3288632980b) (w 0x2262604c2090c39 0xba41c44c0b81f2 0x27a621889e8981b 0x1292607c71d05a1))) (q (q (w 0x18ec3134c118cc6 0xf642ef899a9827 0x16141af8684982b 0x30661ec85e8982f) (w 0x2c2260dc463095d 0x118c2564b098c76 0x30764768382895b 0x2fe24bec8af12f9)) (q (w 0x1a5c33e4bf9922a 0x308634b8a76983f 0x1a82611c65d0d01 0x85c2d14c2584be) (w 0x191c3228b1a984f 0x30ae09a84cc9853 0x22616c53f118d 0x89a617c0270192)))) (q (q (q (w 0xe12618c6c70e0e 0xe443ea4c33846a 0x30de1a7883a986b 0x2261cc2370711) (w 0x14fc2dd4c3b80c2 0x30fe1d2883c987b 0x2c6a620c2170511 0x273a621c5730aea)) (q (w 0xe7c1e546d38da6 0xbec3494c458692 0x1b1a623c39f0796 0x2eb2624c291052a) (w 0x1b2a4cac393132a 0xf6a625c139027a 0x14b4626c50d0a12 0xe341a383ca989f))) (q (q (w 0xa4414a81b898a3 0x31560cf83cc98a7 0x315e1c283010711 0x14342858c3f1025) (w 0x227644e87d2987f 0x157262cc08d0515 0xabc1444c5b8a72 0x317e18086a298bb)) (q (w 0x3186145898f0519 0x107a631c1dd0abd 0x31962dd85b50866 0x2282633c2e90705) (w 0x61a450c29b0ad6 0x2912634c183017e 0x31ae05782130816 0x31b612d825f0d49)))))) (q (q (q (q (q (w 0x2c12637c20703e1 0x18d2582cb4f0a7e 0xa125a7c2df0ca6 0x32c1c04c7183ba) (w 0x96c30d4c73870a 0x259609a896498eb 0x31de097851b0325 0x138a568c0e315a1)) (q (w 0x2e8c33e4c79925e 0x27ac5e789f29747 0x31ee31d8682979f 0xc8263ec30505d9) (w 0xcdc4bcc62312f2 0x31fe33e86850c76 0x320625a8c2f0979 0x1e1619087850aa1))) (q (q (w 0x320e0dd82af11ed 0x235e4e7821f11ad 0x96c642c301077d 0x32261958388990f) (w 0x22490c921079d 0x12645f04c8b818e 0xbaa5f0c4e909ca 0x323631c8633060a)) (q (w 0x18e2647c4770c71 0x324623b8633060a 0x18e2649c2471309 0x325623b8c9105d6) (w 0x2eb264bc23516e9 0xcca369c2a90da6 0xcfc4904c9983ce 0x159c10381ec9243)))) (q (q (q (w 0x6a41e641ed8aba 0x10f42f641a98722 0x9d44c883709937 0x16ec53085b29323) (w 0xb2c1c4883e94c3 0xf9c1ed4c9d857e 0x80c1778330993f 0x32865ce81ef037a)) (q (w 0x328e0e781c71309 0x189a652c53b0c45 0xb2c31347338e66 0x18ec5768606994f) (w 0x2bb634286810ad2 0x189a654c7070d8d 0x24ac1394cab8f5e 0x32be165831c995b))) (q (q (w 0xdc2658c4030979 0xc1c1b04cb384d6 0x2f0265ac6811432 0x10f42dc4cb78d36) (w 0x17b265cc41709ca 0x942b34cbb84c6 0x130c45a4cbd8046 0xb041cb8370916b)) (q (w 0xe5e2f286a48583 0x219a4f0c1c313c1 0x14ec3124cbf8a76 0x330e3278a4c9983) (w 0x1ac2662c5870c2d 0x1a822d4c5a909b6 0x704663c5db075e 0x1a0450c88fb05fe))))) (q (q (q (q (w 0x193c31a8633019e 0x16d421985ba9993 0x333604187ec9997 0x12ba667c71504f1) (w 0x105c45f4cd181f2 0x4b440b48bf8a3e 0x4b440f4cd3907e 0x175c2da4cd59092)) (q (w 0x2adc1c24cd78bde 0x16d413185bb156f 0x8c466583db08e2 0x23ec50c82ff0382) (w 0x18cc31a80cf0d02 0x18cc2d48a7699b3 0x1adc35e88868b53 0x16a423b8ab699b7))) (q (q (w 0x16d41318cd907ae 0x23ec1188ccb0b76 0x286434082ff0382 0x16a631a8633019e) (w 0x14b429a816d0a29 0x23ec131838519b3 0xeb428a89fc99bb 0xf546648cdd04ce)) (q (w 0x27cc23b840707ae 0x23ec1188cd70bea 0x286434082ff0382 0x19f431a8633019e) (w 0x16e266ec5a90d5e 0x8c412f825b156e 0x16e402c841e956f 0x11dc55b8cdd04ca)))) (q (q (q (w 0x16a42fa89f307aa 0x70447d823119ae 0x33c50c868105fe 0x14b255bc6350c66) (w 0xa6c3034cdd89aa 0xe1426b852c99bf 0x29dc66e85b904c6 0x27cc1eb8407156e)) (q (w 0x335c2d486af0bea 0x23ec17f81c10462 0x33c3408a190cfa 0xe122d4c6350c66) (w 0x332c2da88fb9976 0x26f64de86ac956f 0x1b2c3854cbb8726 0x7c2111c22319bb))) (q (q (w 0x338614482830bf2 0xa24142805b1615 0x8a4585c38518e6 0x135c24c848499c7) (w 0x1a8424f866499cb 0xcd2674c6a519cf 0x23ca675c1e50202 0xa12676c63515aa)) (q (w 0x9541c14cef8be6 0xc941b14cf18712 0xfba679c20305fe 0x14fc2b34cf596d6) (w 0x33e6183838099ef 0xa1267dc0cd0c6d 0x2eca67ec2090406 0x339e1d785db19ce))))))) (q (q (q (q (q (q (w 0x120267fc3af176d 0x27043324d018932 0x2f6e5ed869e9383 0x1784641c5f31905) (w 0x34162ed85b49a07 0xe12683c5f7045a 0x1512684c2291366 0x342e2b285630bea)) (q (w 0x33e2686c5f70d61 0x80c1414cf985fe 0x27043314d0f8412 0x27064c186348cc7) (w 0x1ac2688c9ff0c39 0x174c30c4d138bf2 0x345e6878ce09a2b 0x319268cc1e50669))) (q (q (w 0x17d42b24d1b8bee 0x25fc17683829a3b 0x34864e1885a9a3f 0x348e2f785f10a81) (w 0x1452692c2ed0711 0x1a82693c531140a 0x14ec41a4d298c9e 0x34b621e85e89a57)) (q (w 0x233a68dc2371a35 0x18ec57848cf8bee 0xf541eb851495e3 0x319a698c5311a5f) (w 0x34b43514cfb99f6 0x8dc4b44d2d8d42 0x3402699ccef0be6 0x14842404d3589ae)))) (q (q (q (w 0x1d240854d378a3e 0x7a41454d398972 0x76c62c4d3b997a 0x76c04682829a7b) (w 0x114c1ed41db8562 0x9c1454d3f889a 0x350e3578d418042 0x3516199832f1916)) (q (w 0x1a126a3c22d19ad 0x199c1eb8a999532 0x110c29a4d498d02 0xf7462d4d4b8332) (w 0x28fc030838298b7 0xa126a6c305061e 0x353e357825904be 0x3546145805d0481))) (q (q (w 0xa6c6a9c56b0c0d 0xf5c4ff8b8e9aab 0x356629084bc9aaf 0x2cce2e98b331355) (w 0x187a4dfc5f1137d 0x24543524d5b8b0e 0x15f42f886189abb 0x358628f8a2c9abf)) (q (w 0x14b20a9c06302a5 0x11541ed4d6393fe 0x2cec00283f088ab 0x16fc3d44d65890a) (w 0x87c2d147a98d6a 0x35a62c2855e9acf 0x35ae1f780050901 0xf6a6b6c33305d5))))) (q (q (q (q (w 0xf6a2eac5d50afe 0x6fc1de4d6f8b06 0xed435443bb8776 0x22f43ee43bd8a22) (w 0xf6422c46a98a76 0x35c629688bd87ae 0xcba6b9cba313d6 0x100c1ed4d75860a)) (q (w 0x1ddc26b84f7096a 0x29a23bbc51f0a5a 0xa126bbc4b50806 0x31c1774d7980ba) (w 0xfa6bdc333065e 0x40c0914d7d8812 0x35e41454d7f806a 0x15422080789af3))) (q (q (w 0x36060c081870d4a 0xa2a6c1c4571999 0x25a26c2c20d040e 0x66c5ee4d878b12) (w 0x12d4201868497bb 0x362e16e83829b13 0x15046c6c1dd0381 0x1c36386875a9b1f)) (q (w 0xf6a3adc05900f5 0x13ec3714d918cbe 0x364e06c81248dc7 0x184a6cac66107b5) (w 0x127c65b461384be 0x33960668ce4996f 0x2d6a446c5231119 0x17dc49f4b5b8bde)))) (q (q (q (w 0x2abe2f88aae927f 0x2eb254fc655153d 0x146c54d4bad8d6e 0x252e2f8894a9537) (w 0x1cda4e7c6b5139d 0x1ad44e447378d66 0x334628e8cd09393 0x31c260dc5191835)) (q (w 0x17bc68a4c718bf2 0x34660848d189a2b 0x239a598c51b1661 0x66c57a48e78a36) (w 0x31163598c4495eb 0x339a5ffc51d17fd 0x1ae46aa4ce7837e 0x1b4e35e86d29aab))) (q (q (w 0x230a6c3c1bb1b0d 0x1acc51248c38d72 0x25ce35b8972944b 0x1ac2623c6b7188d) (w 0x147456e4d978be6 0x147628e8aca95bb 0x2bb2478c6b311e1 0x1aec51d4acb8d6a)) (q (w 0xfce1f98d2e9477 0x24604880030125 0x24e08780050221 0x12b2087c51f13a9) (w 0xba467d41118a32 0x146635c8b62895b 0x26524eac5011421 0x17d458249958d6e)))))) (q (q (q (q (q (w 0x2bb60038c969423 0x2e5a582c5f516dd 0x17d46164b6387aa 0x2cb635b8b2c96df) (w 0x27925cbc6b71975 0x1af445049e58a02 0x235e35a88d69143 0x17a24eec52113b9)) (q (w 0x1b7c0444c2d84b2 0x19a431a46df8d8a 0x7945ce4c9795aa 0x25462fc89509977) (w 0x33ee42783a512e5 0x2a36452853f1519 0x31ba6ccc53b0a99 0x902637c02b0ab2))) (q (q (w 0x9061428d7904b2 0x107a2f5c3d50bd5 0x140f74d9b885e 0xfc425e4d9d85de) (w 0x79c0ec88f69b3f 0x17ac2ca4da18be6 0x368e06686388bd7 0x36962af8b6b0b2d)) (q (w 0x369e43c856b1115 0xf6424c84590a59 0x19411e4da987ae 0x74a11ec5b50b66) (w 0x2d7c2bc4dab8e06 0x36b625180de96bf 0x17b26d7c55b0c69 0x22226d8c5b51996)))) (q (q (q (w 0x21fa43ac8750ad6 0x159a444c8710ad6 0x126c25c4cf599ea 0x36d606281549b67) (w 0x1a4a6dbc22d19dd 0x102487cb31121e 0x147c2724db98816 0x36f608283309b77)) (q (w 0x1ac26dfc5ad0c31 0xb946764dc18a42 0x370e2f086a499db 0x2e6464b81e10a81) (w 0x49c4e54dc585ca 0x371e29186b09397 0x198e2f0866317cd 0x16e26e4c4f90d49))) (q (q (w 0x372e20e88bf0bda 0x199a6e6c2d70381 0x1be439c4dcf8936 0x374631e883a8e73) (w 0x31cc1c2806302a9 0x375624f8bce9ba7 0x19d26ebc62f1a71 0x17dc5854dd98ad6)) (q (w 0x11dc3194ddb846e 0x377e23b87489bbb 0x4ae09581290d99 0x2a726f0c14d09c9) (w 0xeb41c24a9d883a 0x1b044e74de39b9a 0x378e6f183888d83 0xcca4f3c9e70b6d))))) (q (q (q (q (w 0x9c1984de58052 0xcc26f3c2e51732 0x37a601381df1b9a 0x37ae39d8ce50d45) (w 0x306a6f6c38b0701 0x30643324def8986 0xc2c60ccd2d19d2 0x37ce26c8dd29be3)) (q (w 0x37d601180210665 0x199a6fbc4070d09 0x26ca6fcc2e505ae 0xa326fdc38900b6) (w 0x37ec1c04dfd83ca 0x37fe12d8d789bf7 0x16ea700c0c50711 0x17dc4d04e038bee))) (q (q (w 0x97c6744e05919e 0x1bd46d54e079832 0x17ae2f589689c13 0xcc2705c40f09d1) (w 0x79c1974e0d820e 0xccc0f08dcc9c1f 0x78467a4e118662 0x1acc52f87369c27)) (q (w 0x133457886929c2b 0x22bc3b987cb0d27 0x13043394af18fbe 0x310e3598b1b1886) (w 0xd1426180ed1165 0x22ce165831e81db 0xd5470bc3590381 0x199c24d87489c33)))) (q (q (q (w 0x38761d583829c37 0xc0a548ca911499 0xf2270fc06100ca 0x1ccc1bb49199232) (w 0x1394270812708b6 0x34ee3578d3a8e67 0x38861ab81d90665 0x20ba711c22918e5)) (q (w 0x2062712c855039a 0x64c4738e27825a 0x38ae2be8b9a9c53 0xc72713c13f1c4d) (w 0x14ec0e68d67136e 0x123c58749b78596 0xfec0fe857b084e 0x15442d386290c4a))) (q (q (w 0x87c4db82730a9a 0x1e5445d89170a76 0xc7439187af0e4e 0x26924dbc1cd0596) (w 0x3a440249a58bde 0x15403c480581f2 0x2052587c1870302 0x3ac4204e2d825e)) (q (w 0x3ac41848419002 0x1ab2402c8050ffe 0x73443b4831995a 0x17c42af4cad9076) (w 0x38c62918a0e9c5f 0x2232719c4031119 0x15546bb4e358802 0x38cc1ed8a13111a))))))))) (q (q (q (q (q (q (q (q (w 0x11dc29184e313b2 0x38de35a87dc93b3 0x324a71cc0f90641 0x38ee13b82730092) (w 0x23bc2a6863b1401 0x1f0436887830cea 0x34161188d049403 0xf2a71ec29b0799)) (q (w 0xc8a71fc33f0346 0x11042f64e418592 0x7dc17d81b89c87 0x3fc08180089c8b) (w 0xd741aa810a9c8f 0x22724c0070006 0x9c1878d4d1136 0xc14185832f0662))) (q (q (w 0xa64041895a9c97 0x329e2318ca69c9b 0x393e204809d007d 0x1f3e3b186b70f9d) (w 0x2212728c2090579 0x359a729c6bd0d76 0x1c1754e558b7e 0x39660d188089caf)) (q (w 0x243a572c34115c9 0x243e1d284f10d6e 0xd7472dc35f0381 0x397e17286369cbb) (w 0x8fa730c0c70971 0x278a731c9830b62 0x13ac0c149e3837e 0x4fc04181929ccb)))) (q (q (q (w 0x2b7e1cf8ade9ccf 0x89a734cbfb0f75 0xac40e04e6b8092 0x39a43244e6d855a) (w 0x10742dd42fb85f6 0x9cc73582769cd3 0x30bc11d8a3e9cd7 0x28844698b99192e)) (q (w 0x234e6768a4d05ca 0x39be0f581010665 0x9cc13a800f03ad 0x362e0a28d8a83af) (w 0x37ea738c01303a9 0x5140044dfb846a 0x181c33786909ce7 0x19d434686069ceb))) (q (q (w 0x1b1c38081d69cef 0x39ee3ca85a29cf3 0x1afa73eccbd19e9 0x7746b44e7f8276) (w 0x173637b85cc9ad3 0x38da2eac5d50c35 0x70237bc5bf1cf6 0x115c30d4e3786ba)) (q (w 0x3a0e15781c09d03 0x145c6894e858566 0x3a2627585369d0f 0x14d429885091a7d) (w 0x18e456a84809d17 0x3a3e0e183229d1b 0x1a4a748cae113fd 0x3102349c931128a))))) (q (q (q (q (w 0x1f41454c4180fa 0x3a560e182829d27 0x1afa74bcd3f0a69 0x85c1434e9981ea) (w 0xecc1da81c0850f 0x3a762c08d149d37 0x17843528b470a21 0x102c204861c8a23)) (q (w 0x3a864ff861a9d3f 0x33ba751cb47125d 0x1932752c2170386 0x1c04363448f891e) (w 0x125e24b80d08c9b 0x3442380c51f09c5 0x34fc29b4ea78b0e 0x1a8a755c65b1d53))) (q (q (w 0xb2c3984ead8c9e 0x3ac635c8dd89d5f 0x15ea759c29b1659 0x15462a6855107f6) (w 0x3ad613c818d0645 0x72c75bc1c51309 0x39fe09b8e7e9d73 0x72c0e28ebb8d8e)) (q (w 0xdc41608eb50732 0x1b5c395892b14ce 0x3bc74c42c18d5a 0x26f610f89bc8733) (w 0x14f248dc0e31235 0x18a274cc6c70df6 0x14f4247c625091e 0x1b1c36786fb0f76)))) (q (q (q (w 0x21c04286ca8df7 0x3afe10c82729d7b 0x15e2760c0cf05d5 0x944304860707fa) (w 0x17bc30d4579849a 0x2baa762c5d31d87 0x143c3524aeb88ae 0x3b2648a85309d8f)) (q (w 0x16da765c53f19e9 0x97c2db4ecd845a 0x178c5cf4ecf84a6 0x11522f1c61b0c3a) (w 0x178e2f18455889e 0x2e7e15c82b70381 0xcbc6bc8d411915 0x3522768c1e71932))) (q (q (w 0x1a82769c681060a 0x351276ac30b060e 0x14ec3144d459af2 0x3b665a38d5c9daf) (w 0x1b2a76dc0fd0011 0xc046964edd802e 0x2a1276fc1bf0cba 0xb6c5ab4a858422)) (q (w 0x144e28985d096af 0x1742770c29b0fa9 0x169c36784270f3a 0x1e3c2a8479d9ace) (w 0xcba772c6cf1dc7 0x314a773c301060e 0x162c1ed4ee99d7a 0x15ac3f08d529dd7)))))) (q (q (q (q (q (w 0x7646bd47e18d76 0x3bbe0e18d7a9ddb 0x14c2778c0e30665 0xd044094ef38366) (w 0xb5638f82d49deb 0x351238fc2991345 0x8d45c049a383ca 0x3bde0a48de29703)) (q (w 0xe2277cc2290381 0x397a55fc383157e 0x9641c24efb88b6 0x2a277fc2631dfb) (w 0xa2c4134aef95de 0x1f40e1826f1e03 0x2dc16a4f03851e 0x3c160e6882685ab))) (q (q (w 0x702783c2a5079d 0x1ce41d34f09875a 0xe1402b8184874f 0x3c2e04189068e73) (w 0x205a2eec5dd0b6d 0x24ec4134f0d874a 0x3c4619c86c69e1f 0x3c4e31786310b51)) (q (w 0xf6c78ac58d0d09 0x98c12d8d5e9e2f 0x178e15b85e29e33 0x3c2a2eec2310bb9) (w 0x35340e04f0b8532 0x3c760438c4a9e37 0x37e278fc34110b9 0x32dc3404f21893e)))) (q (q (q (w 0x22bc39e89669e47 0x264c61b87fe9e4b 0x30de1188cd68fff 0x3c9e32e835d0d01) (w 0x702794c64f14ed 0x22795c64f1432 0x7344944f2d9272 0x3cbe1d086ce9253)) (q (w 0xcc41ab83530381 0x2b9e57383809e63 0x370a77ec3af1df9 0xd043f44f33875e) (w 0xf2c14c8f358ff2 0x16bc5ac4f37879a 0x3bf46744b5980ca 0xebc1c181c105ca))) (q (q (w 0x128c0704efd8376 0x128c06040bf817e 0x207c1d288869e73 0x207c09788689e77) (w 0x3cfe6e68f309e7b 0x294a7a0c3370d09 0xafc3984f4399a6 0x3d1e14c87ec9e8b)) (q (w 0x35ea6e1c3b51b85 0x9b44734f4983c2 0x1f7c5968a5d0daa 0x205a7a5c13f0726) (w 0xcdc1994f4d8722 0xdb61b682749e9f 0x3cb27a8c57d0d09 0x257c796c2e51bce))))) (q (q (q (q (w 0x247e48f8e389ea7 0x3d5662483990641 0x5527abc22f0709 0x3cea7acc003000a) (w 0x16d27adc3cb11b6 0x3d763578eff0462 0x3d7e0e08dcd1c39 0x3d860a8814f0011)) (q (w 0x23b27abc3ad1ead 0x7027b1c3831706 0xe944454f65860a 0x3ce40924f679046) (w 0xc002815a9ed3 0x3db632d86809ed7 0xcca7b7c5890d09 0x20ac43f4f71840a))) (q (q (w 0x3cfc1ab8e109057 0x3cc61728f309e7f 0x2b927b9c3910fc9 0x2fba7bac6bb0536) (w 0x1adc7a54bef8d5e 0x3dde2f685b69e97 0x384a770c6bd1dc1 0x99a709c6af0a7e)) (q (w 0x3de603a82310bae 0x157a7bdcdf90d01 0x3df635782110406 0x39f2528c0e314a1) (w 0x1abc6324e7d8d5e 0x3dfe104836298cb 0x3dba7c0cbd51e61 0x194c3404f6f86be)))) (q (q (q (w 0x101c6ae4f8386ba 0x345668a8ec50ba6 0x3b1642b85bf10b1 0x205c7c2c3a90381) (w 0x3bd677a88229f0f 0x4927c4cf1f105d 0x14143524f8b81b6 0xb2c23186289f1b)) (q (w 0x3e4603e80aa9f1f 0x5fa00ec2050039 0x8f27c9c3b904c2 0x3e5635785b504aa) (w 0x32ce1658cb3195d 0x1b2a709ca651c25 0x3dc409141438286 0xebc7c04f7186ae))) (q (q (w 0x5040a14ce799ce 0x50e3578d048283 0x2dba682c7191e2d 0x104c2684f1787aa) (w 0x94c0e04f81827a 0x3e660e68d989f2f 0x1fb2703c6631c0d 0x37644264e679cce)) (q (w 0x18d26ecc8451092 0xc061808f9b861e 0x21ea7cec0f9105d 0x36f27cfc849043e) (w 0x3b6a5b4c10516d2 0x2dea55ac331156a 0x24e40aa4b7b81f2 0xd546114edb8706))))))) (q (q (q (q (q (q (w 0x200c6698a1e9847 0x3e8e09788169f43 0x1a527d2cec510bd 0x37a7d3c85f1d8a) (w 0x3ea60be81830942 0x8f62f785d30479 0x280a469c53f11a5 0x334c0c84fab8042)) (q (w 0x213c09f886e9f5b 0x3ec603881849f5f 0x399e41f8e6710a5 0x3ece4438a251105) (w 0x3ed6427821f1101 0x2af45ce802b1941 0x3d260de8f489f6f 0x16ea7d9cfb31109))) (q (q (w 0x4fc4294fb98476 0x3ef60c88fbb907e 0x28b2612cc251a59 0x1a9433285e50936) (w 0x15ac42a45e58d46 0x36ce6d986649f7f 0x3f0640a812f1085 0x7ba16cc0fd05b1)) (q (w 0x36746bd4fc38056 0x2eac3424d9d94e6 0x226440c4bab820a 0x16fc5314fc59482) (w 0x39960368e649f8f 0x1027e4c9c910d1 0x2ae05280ab0812 0x393a204c2131b71)))) (q (q (q (w 0x9947214db98032 0x2fe18880be9c87 0x362a6efc5231bbd 0x17c452d4d8b8752) (w 0x30f62fa8c3c94b7 0x240a727c1491ead 0x1abc4d149038bf2 0x3d5e28d8f809347)) (q (w 0x226a546c5f51519 0xb5c548489b818e 0x236e35e88da9523 0x354a768c5f91da1) (w 0x1abc6a24d538d72 0x3bf60df8efc9a8b 0x2a8a7bcc2b71ef1 0x6fc3314aa38a0e))) (q (q (w 0x3a9e1eb8ea68cc7 0x3c2a7c0c1ad1d15 0x6947264f0b834a 0x2eae1ad8baa9c9b) (w 0xe120dbc1b70af1 0x6f46e245799be6 0x2e1e35e8b869b8b 0x2a8a6f9c3ad1ef1)) (q (w 0xe4c3e74aa38caa 0x38ae2f88e2a8f9f 0x2b9238fc6bb0e3d 0x1ad43d34ae58d76) (w 0x14461da85108f4f 0x120c24c83d91725 0x9640e0448392da 0x3de6129823e9727))))) (q (q (q (q (w 0x166e4a287af0b35 0x138c27082e702a5 0x1b0428c41538c72 0x3f2e20f89e68d83) (w 0x3f364588a251b4d 0x1f927e7c0eb1bdd 0x67463b4fd18342 0x1fec43788250106)) (q (w 0x66e0cd8fd09fa7 0x1b547144a439486 0x98c6d84fd18fbe 0x206c09a88649fab) (w 0x3f6617180089faf 0x3f6e0f385f91b49 0x21d2607c001181d 0x23da43ac8b11f9a))) (q (q (w 0x3a7c01f45eb8bd6 0x14d46be81249d3f 0x3f362fb85b49afb 0x2c1a43ac8751f65) (w 0x1e045594b0787ba 0x3ece29d88809567 0x34c66988e350a69 0x702776c1bd1dd9)) (q (w 0x3f7608283330402 0x1d3a5b0cb6107b5 0x3f7e23b81531426 0x29ca0a9c4f902a5) (w 0x11dc0a94af795ee 0x35466a8828482a7 0x9ca49ec1071279 0x9fc51f4fe18536)))) (q (q (q (w 0x27046768c971732 0x325a51fc2e51306 0xb9452b85411522 0xb943e18a029523) (w 0x3f8e20e85fa8f87 0x8ec4f38cb911f5 0x23ee2a181511fc6 0x32e6171810713ed)) (q (w 0x3f8e19a80cf1739 0x3f961c283af1ebd 0x7040ec8d0f1731 0xe241d583af00b6) (w 0x343e172823511b2 0x3d7e7f2822f1ebd 0x200a7f2cfd90705 0x22ac4294fe7869e))) (q (q (w 0x1d1c46d4fe9907e 0x17dc11c8e689fd7 0x3fb60d6817c9cd3 0xfc27f7c50509c5) (w 0xb9c5ec4ff191ea 0x12141eb8d9e97b3 0x3fce7d18a529b3f 0x216a76bc4631dad)) (q (w 0x367c25c4ff59836 0x3c1e1a68f069b3f 0x18e27fbc58b0381 0x198a7fcc2e7157a) (w 0x3fee11e89a504aa 0x17cc15981d90509 0x22bc39e89a89ffb 0x269412a823c9353)))))) (q (q (q (q (q (w 0x30ce6198fe49fff 0x2a02751c69d1d45 0x2af46504a81819e 0x317e1828c5e957b) (w 0x22800c4050241 0x9141694a919522 0x400e2f98ca085a7 0x2e82065c0cb1b45)) (q (w 0x35726d1c1590a2e 0x358c1ed8bcf14f2 0x145ce50058a2e 0x401c1bd8334a00f) (w 0x11ac01583e9200a 0x12e46ef84bd09ae 0x368c28b81590212 0x27ca4a6c94d200f))) (q (q (w 0x27f424d86b10f7a 0x3dac5018ce5090a 0x12e425e802b07d2 0x368c803894d0212) (w 0x36ea3dec0050a2e 0xfa41ed8bcd09ee 0x42425c84bd08d6 0x1ef63de851702b2)) (q (w 0x1ef428dc51b10a5 0x25366768de68f7b 0x266a676cddf02b1 0x11ac5bb4da394f2) (w 0x2dde28b8749097a 0x2e72803c1a31005 0x424002851713ae 0x37aa804cced02b2)))) (q (q (q (w 0x36ec2fd8d1906f6 0xf644cd8bdf0866 0x145c27c86b116ee 0x33b40ac81090f7a) (w 0x348433a4deba012 0x15ac46d87410f82 0x472805c85d0d56 0x2f840a68a430182)) (q (w 0x664297842f1a7e 0x13dc1ec83d50a2e 0x215480588268a5f 0x82477c4be190b2) (w 0x2cba805c28b051a 0x110c1bf8283051e 0x2f844ee852d1b76 0xcdc42c856b0a5e))) (q (q (w 0x9400f83350666 0xf6427b84bd0056 0x37ac42e885516ee 0x1ef435585172012) (w 0x14be67681590212 0x2ddc1ec84f71ac5 0x14bc28b81590212 0x14be0ac85171742)) (q (w 0x1ef623b810f16ed 0x2ddc0878fb70979 0x42429787bd0a2e 0x29e44f349dd82b2) (w 0x275c28b833506fe 0x27745bb88bf082e 0x42429787bd0a2e 0x8dc66548bf82b2))))) (q (q (q (q (w 0x7942fb8b77173a 0x1ef42a18005117e 0x2e840ac81090a5e 0x14be28d851702b2) (w 0xe223deccfb1029 0x36241ed48bf846a 0x13e4342874e93bb 0x145c4ec84e3142a)) (q (w 0x27747ef49d988ee 0x13840a984f709ea 0x244ec80630296 0x18e451084b9064e) (w 0x11dc297851717b2 0x1ef44aa897282a7 0x34c419b81990f7b 0x3dda4b9c5171b12))) (q (q (w 0x19a453881bf0bee 0x387c31b863b12e6 0x13ac181814b153a 0x13e427a83db10be) (w 0x3014004841d09c2 0x54c2a0810f0a5e 0x25ce0ac851708ee 0xdca4eccccd031d)) (q (w 0xc0c093883f12aa 0x11dc28b84e109f2 0x217453e87870dae 0xafc31683270d06) (w 0x2a741ee853912e6 0x215471983030296 0x138427a83db10b2 0x14bc6028009083a)))) (q (q (q (w 0x150408784b9111a 0x56428b847702a6 0x25ce32889f28d07 0x18e24eec0df0309) (w 0x1faa50ac2e708f6 0x1a0c28d4bd99ee6 0x24f429780088d07 0x2f8628d81590a2e)) (q (w 0x32941ee845b0969 0x1f2c3c087d714fa 0x1792676c53b0a2e 0x266c2f481bf04c6) (w 0x13e428b8d6108d6 0x145c2968b910bcb 0xed47d84b9189f2 0x6d406f81c10296))) (q (q (w 0x33ee0038bb11786 0x10646dd814b0369 0x34fc67d84071642 0x2e4438c89fd0a62) (w 0x2f8427c8517020a 0x6d25c8c68302b2 0x368c2f24deb8152 0x27f47f884bc9b47)) (q (w 0x14bc28b84f91722 0x33b428c4b9182b2 0x3dce20c84e099db 0x1e4451b853b10b5) (w 0x1aac2df86050f42 0x1f5c22d8ca48f23 0x181420787a109c2 0x145c2b5863d0f22)))))))) (q (q (q (q (q (q (q (w 0x216c42b85bf0d56 0x292c58a8bce8f23 0x14b4221879110ba 0x217c42c88550a2e) (w 0x1a0c5c881590f23 0x33b631e8cec9eef 0x32927d8c51717c9 0x1b66355868f0db2)) (q (w 0x704037822b00cd 0x1a040da8e490116 0x4147d886d90c76 0x14d422d8ce509aa) (w 0x292c6bb8cb10b1a 0x13ec2df85171746 0x13d45f084f707b6 0x3ddc2758ced10ba))) (q (q (w 0x217c42b868310b6 0x56442a88591722 0x14c469f81b480cf 0x380c55e81050a5a) (w 0x36ec235814b00c2 0x13e4115cb6509c2 0x1a0c2a1852f0a2e 0x5645f08067083a)) (q (w 0x14bc28b822a957b 0x19c341841d0a86 0x1ef2115c15917c2 0x14d40cc87bd869e) (w 0x41440184fb09d6 0x1c28b88fb1942 0x107411585030bee 0x217431e852f0a86)))) (q (q (q (w 0x2af442f868310b6 0x2e460ac8be100ce 0x334c4e386e9031d 0x110c69f8a43199a) (w 0x1aac42e856b1722 0x13ec27a885910aa 0x328408280e3104e 0x17dc003851711f6)) (q (w 0x2f8420e822b0a06 0x19c3418543157a 0x2a20c7c1590a5e 0x17411986e9857a) (w 0xcdc7f54b9180ae 0x6fc3038d9d0f56 0x2e444f38dcb0b7a 0x14d40cc81b50536))) (q (q (w 0x15a42c6840b0eee 0x4140c78ba31496 0x17dc41388fb1942 0x13d427d850307b6) (w 0x216455e822b09ee 0x1aac28b8067083a 0x56434185430a5e 0x19e28d8be1000e)) (q (w 0xf2a0c7ca4b08b1 0xca4342422b97b2 0x10640a884e48d07 0x23ee28b852c8eef) (w 0x400c08287bd1005 0x6642978517127a 0x54c42d885f0c7a 0x56428d80671a46))))) (q (q (q (q (w 0xe2c3d68cc08f7b 0x1aac1c48385057e 0x25c47ee81b48f5b 0x7042c5861f0572) (w 0x1cdc1c5838305ae 0x116c65287d70f96 0x19411784e9146a 0x18f43de81510f5a)) (q (w 0xf6c29a8ba510ba 0x13dc27a84fb10be 0x216c47d84eb09f2 0x17cc691885702a6) (w 0x2442a80670bde 0x145c0ac851b127a 0xfc20a9c9df0a5e 0x2c544ff47378806))) (q (q (w 0x11440ac85170a36 0x26ba033c06702a6 0x1ddc004815388f2 0xd3c46d47ad8a2e) (w 0x200c28c87d30e8e 0x12f4446810510b6 0x145c0cc83db07ce 0x215c42c815900ce)) (q (w 0x217c27a84f709d6 0x3dcc51647bd89f2 0x14d43de8826957b 0x19c28b85f90bea) (w 0x1ef642e88fb13be 0xf9c2c1888d1745 0x13e427b84f507b6 0x56403387bd13fa)))) (q (q (q (w 0x145c56b47bd8a36 0x1ef63de8b1580ce 0x2e46516841d09c1 0x70c1f384070ac5) (w 0x24ac3bb827708b2 0x182446b87ab107e 0x34fc3f68ccd053a 0x151455e85bf08d6)) (q (w 0x242fa882710ae 0x145c49e86b11a26 0x1ef422180670d56 0x2164297851b02b2) (w 0x33ea46bc85f162a 0x15a42de899b1756 0x110c355860b0c12 0x11ac69f87ed053a))) (q (q (w 0x2a2c49e8009157a 0x2c5442c852f0f7a 0x146c46b8d13104e 0x2eae033851702b2) (w 0x5442f28bc51ebd 0x24ac474883f0eee 0x333414e8bab0f56 0x2af42358d3f0fda)) (q (w 0x14bc3de893d0012 0x2a2c42b8b1510b2 0x146c46b8d13104e 0x14c4033851702b2) (w 0x24f400445e58a2e 0x11dc27184e100c6 0x146c0ac85170bca 0x2a2c42b452f8a5e)))))) (q (q (q (q (q (w 0x2174413829d0d82 0x292c203894f10b6 0xf6c3f683e71c6a 0x13dc27a885f1a7e) (w 0x216429784eb09f2 0x19c28b81590a36 0x19e58a87bd0886 0x20ba297ca851e91)) (q (w 0x70c2b145e580ce 0xfac46346c18ad2 0x1ef60ac83d50f5a 0x235e28b8af91ac1) (w 0x216442b84430da5 0x11ac69f87ed13fe 0x253e0cc815911ae 0x285a542c5171b45))) (q (q (w 0x1c441c587af1826 0x333414e88e91322 0x179416587ed043e 0xe2c09389b48e23) (w 0xf54217900509ca 0xcdc45949918a2e 0xf6c47a8df701c6 0x1ed439586d71322)) (q (w 0x3a1c42a853b0c52 0x217c5428711104e 0x145c1658531129e 0x116c42b85e510b6) (w 0x11ac4ff88591a7e 0x1c4647d815911ae 0xf6c1f384070ab9 0x1ef64ff81590f7a)))) (q (q (q (w 0x9d4313897b0d21 0x1e8c49587d71262 0xa744e787ab0f42 0x1ef42fc8827199a) (w 0x110c355885d0c7a 0x21642df8d3f0fda 0x276441347a393fe 0x159c3d585f90de6)) (q (w 0x9c302812701c6 0x15a42728b7107d6 0x63c6b9842f0f5a 0x14c43c881990f46) (w 0x1aac28b86890b7e 0x151442b844310b6 0x34fc4ff885908b6 0x23ec0ac88d708d6))) (q (q (w 0x2dc23c8c711107e 0x10bc3d684e513ea 0x1e8e28b853102b2 0xf9c2038baf1bed) (w 0x277c2fc87a307b6 0x1e8e69f81590a2e 0x40c1af80350241 0xebc05f81b50382)) (q (w 0x40144f984e50762 0x27fc1ea842f0f5a 0x56447d85311a7e 0x228a3d5cbb50a2e) (w 0x18ec65287b50e8e 0x101c6fb867d066e 0x1e8c42a87ab07b6 0x217c2988a850332))))) (q (q (q (q (w 0x145c388883f0f22 0x116c2a2885710b6 0x34fc3f689ff10b2 0x23ec0ac88d708d6) (w 0x138c5c88b168e23 0x11ac3a484b90f23 0x56428b844b13fe 0x12e408787908f47)) (q (w 0x43e0ac85170e92 0x29e4399821713cd 0x1792399c517085e 0x38c18f47918682) (w 0x1ed456888f48f57 0xb2c399898d07b6 0x21523d6c63d0a2e 0xa742fa82750e2e))) (q (q (w 0x85c41386b1199a 0x10bc53c89e7127e 0x1fb422186ab0a2e 0x19d43e087128e2f) (w 0x333414e856b039a 0x233c68e882710aa 0x101c2008c2f0042 0x2438b83db16ee)) (q (w 0x1e443d6883f16ca 0x216c355885d0c7a 0x1e8c42c85170bca 0x34fc3f6847908b6) (w 0x564388810f08d6 0x2a2c5e7471391f6 0x43c23587131496 0x23ec0ac85170f46)))) (q (q (q (w 0x3a62389c6890e22 0x7f4151856b0c82 0x182430286270c52 0x1c9c39189610f5e) (w 0x16f447a80e31166 0x21744cd8bf90f22 0x5642cc84430d56 0xb2c69f87ed0a2e)) (q (w 0x1cca151c85b0bca 0x1c5e28b8a79134e 0xcdc459863b133d 0x101c6fb80e30cfa) (w 0xa8c38b83db11ea 0x179442d85170596 0x11ac22d87a310b2 0x23ec389885f021e))) (q (q (w 0x2482151c1590e22 0x209c42a829d039a 0x40c4678d1d1006 0x10040718c2f0042) (w 0x241ed8b77080e 0xa8c41f8b6513ca 0x11e42358d3f0fda 0x1e8c087819910b2)) (q (w 0x1c44389885f0a62 0x564355851711f6 0x31469c41038bca 0x19c28b84e30972) (w 0xa8e1478284821f 0x22081c1030a35 0x377c08784b901fe 0x11dc27184e100c6))))))) (q (q (q (q (q (q (w 0x40e0ac85170206 0x43e10b8ded0d21 0xc84390873d11b5 0x40e081851a89c3) (w 0x160c2df86d910a9 0x1a1442c845b0c76 0x21745d28d890d02 0x40c27585170f22)) (q (w 0x1c4619b885f10b6 0x1f0419086c10ce9 0x38c3e987d10e56 0xf9c42c84bd0a32) (w 0x13ac35585171aae 0x18f442b85e50206 0x17cc782451990be 0x38c1ee8ad90f0a))) (q (q (w 0x145c25c84b51aee 0x40c27b85e509f2 0x2d2c30f46c190aa 0x1d1c3df86750ad2) (w 0x1b643da87d70b7a 0x2164360845b194a 0x66427586ab19da 0x217c31e85170a6a)) (q (w 0x215429d810309f2 0xf6c27c851910ae 0x1b0608184f709ea 0x20fc165896f1165) (w 0x1a0408b8cb51a3e 0x38c29d86d90c76 0x215422d847909ae 0x160c6bb8cb10b7e)))) (q (q (q (w 0x21745d289eb10b2 0x19c28b85350d82 0x217c2f2885b09d6 0xf6c42b87110a8a) (w 0x40c27c84f709ea 0xb2c4cf83228d83 0xe0c413883f039a 0x150c07185030bee)) (q (w 0x160c658830510aa 0x135c31d8bc10cce 0x1a04342845b09aa 0x1e4442e8ba51b12) (w 0x179442d84f90a2e 0x40c27a84f707b6 0x2a2a36cc3370d82 0x227434747118a2e))) (q (q (w 0x2d1439685bd051e 0x145c25a87491aee 0x1872389c1990d56 0x1f0433a85691696) (w 0x1a3c3e987d10e8e 0x1c4c26a85b30b7a 0x66427586ab0bde 0x18f438885170a6a)) (q (w 0x13d41ed84f910be 0x2562389c10309ee 0x209c0e68321160e 0x1cac3c089df0bee) (w 0x15ac33a87c50f7e 0x21542a1871310b2 0x179435585170e22 0x217c31e86d90d82))))) (q (q (q (q (w 0x1c4642d810309f2 0x17dc41381cd09c1 0x150c26a80e30a06 0x160c6bb8cb110aa) (w 0x21745d289eb10b2 0x145c29a81990e22 0x13dc1ed84f90bca 0x1b64360810309ea)) (q (w 0x362408b8d3889c3 0x19c647874f018e 0xf6c27c8d310972 0x13ec23b84f509ee) (w 0x1f3a360c5170206 0x2a7442e883f0f22 0x34e400481170d0a 0x16ac1478303018a))) (q (q (w 0x348c5a2861d0b7a 0x217c25c84eb00ce 0x13e46988e331bbe 0x1b042a0851709f6) (w 0x13dc1ed888d07ce 0x138423b810309ea 0xc7c527867480cf 0x1e1c3c0872b0f7e)) (q (w 0x1aac3c8856b14fa 0x260c6e343038bca 0xcdc3c281cd104e 0x2164181885d1b12) (w 0x38c360853900ce 0xf742f285170972 0xf6c44683e710aa 0x11dc08184f509ee)))) (q (q (q (w 0x151428c406789c2 0x14e44bc430390b6 0x17d468e85030386 0x116c2f281030606) (w 0x217c31e8517096a 0x265c413430390b6 0x140c3e285f70e56 0x33b42b588570cea)) (q (w 0xd0418188550a86 0x38c42e84d50c7a 0x145c47a8a4b096a 0x179442d84eb0d56) (w 0x27fc42c84f910be 0x13dc1ed8401080e 0xc0e033810309ea 0x19c1818e3507b5))) (q (q (w 0x56408184f509ee 0x1d3c4f4850280cf 0x37544f941039426 0x45c49b8d2e82b3) (w 0x19c28d4303835e 0x13860e688ee80cf 0x145e1ec84711459 0x1ea28cc71f0fc9)) (q (w 0xe944e4451b84ba 0x179664f888c8b57 0x1a0450c89f10c69 0x38bc1008d868d57) (w 0x2bf2360ce2b0afa 0x1a1236ccae108da 0x2a0c2be865f06c2 0x12d2388c5f11526)))))) (q (q (q (q (q (w 0x30c06f47138802 0x1c8631785a88e2f 0x474091830901c1 0x1cb603388ae8e4f) (w 0x1cce35c86b3110d 0x13343c0cfc910cd 0x19c498894510be 0x906120861a8f0b)) (q (w 0x1e1e35986b51109 0x1e460d2819f0fc9 0x21523d1c0671fd1 0x3b1442c885d12ee) (w 0x4fc26647ad8f0e 0x22643b787bd80ce 0x38c59387848edf 0x1f3e0338b2c8f0b))) (q (q (w 0x1ff23e8c19f1031 0x1db41e747d78346 0x19c7a28af08edb 0x10f45098514911b) (w 0x223244ecb050a7e 0x4fc44648a3826a 0x3a444a48d78726 0x223244ac0671c7e)) (q (w 0x194c54948fb8726 0x253e0338f4a9243 0x25be03381cd199d 0x28c246bc4eb11ad) (w 0x10f444b4977886e 0x3b3c4bb4979886e 0x16245e149778862 0xe6e1cd88a292f7)))) (q (q (q (w 0x7261a181c90641 0x14242868d6f0cf9 0x1f2606387c89147 0x235a4c8c35b1b79) (w 0x155431948d78d6e 0x3a440949978cfa 0x127c4cb84b4933f 0x214a4d3c5210932)) (q (w 0x17e45a048d791ae 0x14d24ecc685175e 0x235c42f49df88a6 0x2796399888a91af) (w 0x209a3ebc19f0fad 0x251460149f19a1a 0x389c3d18a4701c6 0x27d6033836710a6))) (q (q (w 0x205c401834f1631 0x290a518c06710ba 0x277e518819913be 0x28c622981b30a69) (w 0x27d4527c1a50fd9 0x245427589df1462 0x21724efc8d70a1e 0x277e4ef89f58d76)) (q (w 0x2a161ba828f1881 0x642568c2b50515 0x277a491c0671246 0xd2436349df8a42) (w 0x2be60848b6c95b3 0x1aaa583c29b0791 0x14d41818635064e 0x160c2038cb10a82))))) (q (q (q (q (w 0x193c33e8937122a 0x2c5e46b89df162b 0xe4435e8aff1481 0x6643b7881910d2) (w 0x101c658853501c6 0x19f427589150b0e 0x19c49b83370c9e 0x2a2c6bb850f08b6)) (q (w 0x277c327867d162e 0x7b246bc52111ae 0xf9c5b584bd004e 0xf6a4efc5f50a7e) (w 0x174c2f78b7d16f2 0x2c663ff83ce962f 0x1ff2593c0670fa9 0x13340978ff3133e))) (q (q (w 0x19c0cc8a47128a 0x1adc35d888a933f 0x29341728a70965b 0x116c2f9899f14e3) (w 0x2b5c534854113b6 0x10f421b8b2d09d6 0x148428a8d27107e 0x2b224cfc8d71a5e)) (q (w 0x2b2603386ad0e8e 0x1bcc63b85191045 0x2b243568c3f0e8e 0x17cc4138ccd14e2) (w 0x20fc56b854113b6 0x10f40cc899f0366 0x235c28a8d27086e 0x19c59685211a5e)))) (q (q (q (w 0x146424c8b128a33 0x2b1228cc5211a5e 0x3dd47b3499f80ce 0x2b160338f3b187e) (w 0x291c4a28fa30999 0x28fc5384ac980ce 0x3c3442f4a3f8d62 0x19c52f8fa69627)) (q (w 0x291c3c28a529683 0x1f3440e478580ce 0x1e1479e812f104a 0x14842758b1300ce) (w 0x205a28cc519165a 0x146628c8785833e 0x1f362908979174d 0x25e6356834114d5))) (q (q (w 0x20fa535cf910325 0x12645344b4591ae 0x1f0a5b6c5211697 0xf2a4ebca0313ae) (w 0x2b165968ac50ffe 0x85c2dc86310711 0x6cc66689c704ea 0x24ac2668127158a)) (q (w 0x291c35689450e8e 0x116c0cc8b2d09d6 0x2b16033843d0862 0x29c42d88ab1140d) (w 0x14842758ac50d62 0x10c449f8827165a 0x19c22d8515087a 0x2d143e6852114d2)))))))))) (q (q (q (q (q (q (w 0x34bc28c889d16da 0x29c42908d2694e3 0x1464697889d16da 0x29c60cf88248a33) (w 0x2db451f89791065 0x14846978ad70a82 0x235c421886f165a 0x19c28c881910da)) (q (w 0x2b5c5b68d2692f3 0x148469789790332 0x25e452f878092f3 0x20641d28b2d09d6) (w 0x1e06033851910de 0x25e603381991dc1 0x24fc413819f1dc1 0x21a428a843d0862))) (q (q (w 0x1e0444e87cd16da 0x21bc4218819074a 0x19c69788d70a32 0x1e0659888168a33) (w 0x297e0338a47128a 0x25f23c3c78713c9 0x200c42a882f068a 0x217a4f2c06710ba)) (q (w 0x297e57e845b14be 0x28bc0d9833f100d 0x22bc14c873d0fe2 0x206441983a50faa) (w 0x349c0cc8a5f10de 0x14846cb88270db2 0x102430f47d580ce 0x55402d8b9f087e)))) (q (q (q (w 0x2afc4eb8109036a 0x10f43ea82e51322 0x20fc6cb8b4f0a2a 0x28f42a08afd08f6) (w 0x235c36c8d2713fe 0x1b6669785210a32 0x21ba3eac6b710bd 0x1f5436c4a2f8d6e)) (q (w 0x1c9463b88168db3 0x333435b8ec51626 0x4bc44a472590be 0x205c401882f1626) (w 0x236244ac85f0d6e 0x16c030843f04b6 0x2afc02081550382 0x2f4c1728c051742))) (q (q (w 0x1c940d98895178a 0x13ac6898827107e 0x1b642908d2f11ae 0x14644d385150332) (w 0x209c39f8e3c8083 0x28bc68983a50b56 0x21bc40c886710d2 0x1b6429084eb0082)) (q (w 0x1a0c67040418332 0x96c0dd82830b26 0x18425e8381077e 0x3d640aa83f100b6) (w 0x2f94290883f157e 0x27cc31786530a42 0x235c0208afd08f6 0x10636c85191a5e))))) (q (q (q (q (w 0x1a3a21fc9a712e5 0x16ae76288590d6a 0x1b6421f80411a4d 0x10628c85211a5e) (w 0x1fa221fc52114ea 0x2afa341c7f3039a 0x213a347c23b02aa 0x1a3c4218815121e)) (q (w 0x18bc31585b911ae 0x10fc4f9863b0ca6 0x11ec4f48515087a 0x227457e8b6d08b6) (w 0x10669785190082 0x34e221fc2df1df1 0x2e0460e45159cc2 0x1a3e03387148a33))) (q (q (w 0xe0a36cc5211b2d 0x34f421fc385087e 0x5d453547158a32 0x31620bac067024e) (w 0x17c46e0472583d2 0x22564768ac08e7f 0x22760f581091405 0x23645f180611ce5)) (q (w 0x1cf45058b18934f 0x6640338b2d115e 0x313448681af0362 0x20fc0208521147e) (w 0x1cfc2a08a130db2 0x375c1c149e991ae 0x5e40d78be318ce 0x161c4868cd90cfa)))) (q (q (q (w 0x14842868c4d13fe 0x284c02089e9168a 0x2d824f4c73f0a82 0x282e29085090a1a) (w 0x291c1c18945154d 0x28be0338b410716 0x116c59684eb0c62 0x28f62908d128c63)) (q (w 0xa6c7ba8d4b0f4d 0x217442b8859105e 0x282a51fc06710be 0x148451f46318c62) (w 0x269a505ca3d104e 0x282c44e8a4d139a 0x39cc28c46318c62 0x18c441f45199702))) (q (q (w 0x18c64f4804111ae 0x31342c183e713b1 0x14344518b610c56 0x168a451c5210a12) (w 0x276642f88571d8a 0x159a505c3a91e11 0x28f62fc83eb03d2 0xcba51fc5f91ad1)) (q (w 0x297e1728e1903c2 0x18c2535ce4f0381 0x18c642980411146 0xfa45178a510979) (w 0x13ac7c4882f189a 0x253403385210f0e 0x1d3c22d883f0a32 0x27a431885411426)))))) (q (q (q (q (w 0x2d021f4c8d70082 0x14663c384eb0716 0x3b1442c8d5510a9 0x22bc3d0885f10ba) (w 0x14643c383e9104e 0x214c03389e90c62 0xcdc3d58cb087d3 0x18d4340867d057e)) (q (w 0x298c3ed863b0da2 0x281a28cc067105e 0x2448985fb046a 0x146457c8a150d62) (w 0x150442f8ec50d6e 0x235c41f8521189a 0x1044f4863107d2 0x148468643e989d6))) (q (q (w 0xe2c585451987d2 0xfa2318c3cb051e 0x40a3d5c52114ea 0x14842fa853f13be) (w 0xa6c2b58e769147 0x216442a8f89170e 0x1cf4523893110be 0x1e1c45787bf0f42)) (q (w 0x28023c3c85d00ce 0x13ac3c348af8682 0x228c4138c4d07ea 0x1041f485190f56) (w 0x2be44898a908f0f 0x1e1c4698c4d180a 0x2d141f480410a42 0x1eae66682748f0f)))) (q (q (w 0x126624c849f1cbd 0x1a140d885d712e1 0x161c4868cc51d4e 0x34e2451c5ef13fe) (w 0x319c1c185b10e42 0x5e40b681af070a 0x13320b6c5210d62 0x24ac4a282751396)) (q (w 0x18bc03386ad148e 0x333433e84b508b6 0x34fc2038401138e 0x1484275816d0a6a) (w 0x336c4138c4d0a12 0x14842848c4d1146 0xfa43c38b450a32 0x16d8082))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(14,126455515504777),(32,9298253509369731408028),(51,95),(72,11678122127),(73,117659959230615),(85,435805674616520401644369838214),(94,64079857652130375701569672),(95,134700644655253),(96,116560246309013),(101,133605830647955),(118,38690090808156164995727385),(129,5111781311830805546181079336722632),(135,940890953706573412557417971755),(136,12618090910408166268998),(141,55314591967526261657600136),(149,224852074258438),(160,1824007880823758854),(161,9335110971469245931693),(163,120407060603014),(169,8191345281056015605907),(171,119859250954395),(172,76171514204273412019036360),(182,76171292748756839694778459),(184,121508115734677),(186,5801316379012378473867344572719136),(199,76171514204273410609610896),(205,85771570913305),(212,11806492700365230940177),(219,911232676960712175905661231149),(220,222104838832168),(228,11437526317883373985814),(235,747804643539490373091471999016),(237,788223404620783751),(241,5111756551216299013700069774164103),(246,71939609680754869359984774),(252,891425031574052344718489616454),(273,17531121683048928624328710),(277,792337845949288195908287332368),(286,76473450479738993033724076),(288,596759038655833440422230089894),(323,8781442908838572441643),(331,13577348635934796931113),(337,1071952929991475249),(341,33851841631294956146851856),(352,316950432457173936011221524522),(361,282266651374322594358569009170),(362,34456525915544701768908806),(364,828762948898070675),(381,36272091640024608841080881),(384,133605830926517),(385,616567589962103741432240218263),(406,828762946816860199),(424,36269877760486248263516184),(438,91276150149420264703877134),(459,1139531665762648237),(460,213858702778378),(461,73446966471072129072193565),(467,37478951172067865624117276),(475,851282596235452572),(477,138551150198940),(478,9335151509361906786461),(489,222656742391880),(500,9298253516516758339799),(505,22199143316502619535245021031929130595833817014417),(516,128103306305670),(543,8965964399368870363290),(554,132505379938449),(577,599233709365912283561411625098),(583,921139219441970303187357696050),(587,10183021592041931055122),(588,1094496219781619895),(598,1099011912359174291),(624,11437526317883374059567),(627,8670960626972128403595),(639,8191340768109532520602),(641,76171182144862937690120394),(648,9335137999660925690013),(649,37480832969660159670714408),(650,8191322758107861770392),(651,8966171584196203208917),(653,918831641232777354),(654,576508583206928409),(663,73148793777319922036564137),(680,891425031574052344718489354278),(700,8154375214670621786268),(717,69288605738238080202272175032671887442),(724,9187577560622870315190),(725,14020606488581078155356),(742,33853944816841031007174696),(743,37480722275684918531293224),(746,596759038692839543301761269936),(750,8781708637711678005421),(753,9187564047073665196177),(754,8966158071747718054092),(757,5111781311226268831380319266767016),(777,130307833077937),(792,6490960389150973569765993810894880),(805,7627107077052457967525339046019156),(806,162181455118376),(817,9335169527061702738093),(833,8486322008206566809616),(839,2482304),(841,69290938346567771454956415572857290778),(852,38689869460746878073749542),(853,9187577560622265974936),(854,28992077918),(863,213856219643910),(864,5111783787106347402141422176354478),(865,216055242899462),(866,218254266155014),(867,213308745809960),(868,34456525915544702910005266),(869,222652312666118),(870,224851335921670),(871,224853617901608),(872,3449143),(873,37783101309046964621672465),(874,3514655),(875,3547451),(876,16174997679),(877,2269453),(878,3186959),(879,1697181528371671154694),(881,14698152093),(883,3514653),(884,4868293340527363209823885051658376),(887,2482463),(888,1121529910227468455),(889,3547423),(890,216057524879400),(891,4612194984015730294826),(892,220455571390504),(893,61479310120983581885907971940762877992),(894,3187015),(895,8228094636420488282251),(896,120960977617050),(899,3186987),(902,2711851),(903,3383599),(904,75264524642109967161540760),(905,999917328870809801),(906,4929214849972469150930924851118225),(907,954879131560116373),(908,1139547611030405333),(909,3186995),(911,11806461172968749006865),(914,8781690607368437637255),(915,64078972100324597892792456),(917,3547447),(918,3383424),(919,2629947),(920,4722789854223926706202),(921,138554572284025),(923,128108541304966),(924,66497856896835771717288075),(925,136355885244595),(927,16175128791),(930,1292603465557999648),(931,3547457),(932,122060220809351),(933,3099395317538511470598),(934,218258695880776),(935,9298276039463033012434),(936,224306009833544),(937,3318099),(940,3911088087781599674378),(941,918845935957803149),(942,378346904020910096),(944,3187027),(945,1441220604195176496),(946,3383639),(948,3514711),(950,1562819443200229408),(951,3394610782212584636438),(952,3039579),(953,3514715),(955,8191345281055344517259),(956,1288077325875019802),(957,1824024375511933004),(958,222108463186019),(960,1558331241366511698),(961,3449191),(962,1277985),(968,10470162465),(969,3416427),(970,3481963),(974,492749472607348385689250130003689879191592),(975,103915929821352),(977,981886981938348054),(979,4612194984015461744688),(980,4612194984016132948048),(981,1360166255524700202),(982,111230326070599012876001360),(983,3416435),(984,3449203),(990,1558296054712647739),(992,3449209),(993,73450729886136376067539078),(995,5111781311226268831380321414512840),(996,102266997989527),(998,74962293205222907937743048),(999,68723436552224),(1000,119857237147681),(1002,2064513),(1003,10470228001),(1004,1121530463809020113),(1005,28186771550),(1006,28455207006),(1007,28723642462),(1008,931042135182645058132356423741),(1011,95667176218673),(1023,136351656902713),(1026,117659959230487),(1044,131953073455153),(1045,9150639005139001606187),(1048,4722789847626051567654),(1056,963872585039691799),(1082,41875712504042078660114793304267882552),(1092,9150639029324163661929),(1094,601677549331022881359477039130),(1095,1360113478899417105),(1096,3383583),(1097,2629919),(1098,73450877460084016599351430),(1099,74962293209729256948105416),(1100,1288079525166710806),(1101,103366643605651),(1102,8966158069546815512711),(1103,102816283074587),(1104,36574175471422334782791712),(1106,1094503917638443206),(1107,13872496542763753201752),(1108,1035947773545725979),(1109,4722789871266356789270),(1110,576512431497592846),(1111,1042418960044743255793500348454),(1112,4722911475605470642232),(1113,11437499272096421175318),(1114,13872528070710125060121),(1115,3099395317540793450536),(1116,4722911482202540408888),(1117,3481959),(1118,131955691233424),(1119,842270998598467723),(1120,100617260703894),(1121,4464634545523806421080),(1122,100617260548153),(1123,74962256325246109491986630),(1124,8966117539901095993546),(1125,2547999),(1126,38690090848697360352673840),(1127,1058448728514674830),(1128,11142297321521979711530),(1130,828762948495417479),(1132,1094478076094898346),(1133,1441214006924009504),(1134,4722789852024635015190),(1135,1080949679992578107),(1136,792347517355773034457127649312),(1137,101167351095319),(1138,1040453574142926983),(1139,1288079525166710798),(1140,11142315338119512449038),(1141,911162559004888571988586995760),(1142,1094477525801844870),(1143,1396182408629731366),(1144,37783396497502685851615326),(1145,1135043461982617785),(1146,999917328803635350),(1147,74962293218737005958398120),(1148,1085496714558021771),(1149,73446966471072129072193562),(1150,139104596893867),(1151,1139543212648366292),(1152,16040820896),(1153,1044962122311065775),(1154,9335137999664885547210),(1155,38689094485796359055261710),(1156,136905574195401),(1157,1139513522008596634),(1158,132506050961568),(1159,563013731203301405),(1160,3416379),(1161,102814874558598),(1162,16980353224),(1163,3481903),(1164,38687840089184949303033870),(1165,1396217599444312102),(1166,4464634531777025081376),(1167,1445703312900284454),(1168,1121529914053157045),(1169,2066283055127843782678),(1170,3088727),(1171,1035929630799093894),(1172,38689426680315922522431502),(1173,3547439),(1174,1040432131183337622),(1175,139103053766856),(1176,3416445),(1177,213310893555784),(1178,589316285113278448538689577094),(1179,139104933011640),(1180,103366643826827),(1181,842269349062525062),(1182,999919528229396627),(1183,1062978718233223343),(1184,1139547611231699122),(1185,1094504467595583658),(1186,3416411),(1187,1139547611097448632),(1188,139104933011688),(1189,1085494517078286505),(1190,76171477315281164759916679),(1191,562999985160183840),(1192,1040432130981970062),(1193,8929260079443331440723),(1194,138548934582331),(1195,1035930179346415677),(1196,13208413754460270542886),(1197,38689094467781960545779726),(1198,1035930179346415643),(1199,842274297670213779),(1200,3481969),(1201,1135039063399211180),(1202,94905289007702009469853725),(1203,11806492698715896414225),(1204,76171219038350535755694252),(1205,623994626362167563072124059817),(1206,8634076146023963771018),(1207,4722830383870988599310),(1209,9187573055373639852232),(1210,8486484158686758821927),(1211,8892402629446767059117),(1212,88518269829167),(1213,136905372393641),(1214,38690090848697360352739384),(1215,102816753819802),(1216,38687840102700146432933914),(1217,16040878255),(1218,1918659564040838266886),(1219,32340684347767820887670790),(1220,11142315338119445266446),(1221,1117021357562339383),(1222,13651153631026661179442),(1223,1053944579265749130),(1224,1121514516997619865),(1225,136349642858551),(1226,4611951757196500664346),(1227,9187577560622601748679),(1228,13208332681418425950255),(1229,9335169527061367455956),(1230,1071985919098314891),(1231,70372771168288),(1232,1071985919098216587),(1233,8228076619823022727303),(1234,1139543212648317098),(1235,8965964399369407144070),(1236,626464155521392693811075285024),(1237,1139544862318485724),(1238,8191322758108935299219),(1239,8191345281055680061587),(1240,139104060407989),(1241,1071960626908471438),(1242,11585073225236054728730),(1243,2434173912501107104681488659439663),(1244,139104060145781),(1245,1103514963975757970),(1246,38689574254271261716135983),(1247,1085497268072218825),(1248,1099011915781652655),(1249,138546586230899),(1250,13873000952519625211960),(1251,131951059410991),(1252,14020088508102268911676),(1254,136355885326525),(1255,13577366650333239574576),(1256,14832853192),(1257,11806492700365767835677),(1258,9335110971468977643707),(1259,601708380518645400242065096854),(1260,13356577748428912345130),(1261,74962293218737005958660296),(1262,4462655056206179551408873255616652),(1263,601709892007992852447067816110),(1264,100615380688935),(1265,136351858401432),(1266,74961887138119618881527896),(1267,1090000867967975594),(1269,1135044011537268948),(1270,113643749955257344492765209),(1271,16710967353),(1272,15772401710),(1273,1121530463741853896),(1274,2031745),(1275,8486326530506415587462),(1276,17833685210871661313736710),(1277,1135043461982617789),(1278,14765711568),(1279,16174973137),(1281,1094477526070509718),(1282,14899847328),(1283,1094477526070542490),(1284,139104060407869),(1285,103916399558813),(1286,136905573867689),(1287,1094496769940316310),(1288,76171292834334579537576138),(1289,133605831188693),(1290,1094498968694874259),(1291,139104597270716),(1292,16712106153),(1293,819734300642893839),(1294,851278746333962378),(1295,1288077324331466777),(1296,1094498968359362743),(1297,27506272503542194532073478),(1298,4612231017210527285304),(1299,4722789871818260496410),(1300,1071983718934585510),(1301,1099011915513651410),(1302,8634076146574324023500),(1304,122059280818321),(1305,131956295245981),(1306,1135037413930541228),(1307,13356005721448725102666),(1308,9187564047074940551344),(1309,7626978365444732941555844298047513),(1310,1040455773166362759),(1311,1121523315976298665),(1312,10551960980964577091606),(1313,85772108693537),(1314,515043509127709532471063355532),(1315,27918336094),(1316,3911052058430999183366),(1317,1135044011537080521),(1318,1099011914909311159),(1319,1179681),(1321,576512431497625622),(1322,1396217593001820182),(1323,8966176068551893532811),(1324,837765199746654355),(1325,1085494518957400233),(1326,4722789854223926640666),(1327,75264598429064819509657769),(1328,71939757254709658328088714),(1329,4722929496601989464156),(1330,100616656593031),(1331,4722789853673566847002),(1332,1035949974516023496),(1333,842272097640358027),(1334,1396163716999209010),(1335,62870636635062723996123271),(1336,138548935098401),(1337,8486331036855090659496),(1338,16175161566),(1339,9003105606939157643476),(1340,15906619597),(1341,130307027796168),(1342,13208413754460270772294),(1343,824256049930616982),(1344,116010826260627),(1345,1121527164602957993),(1346,777498282214116557287411892239),(1347,1121529913046130869),(1348,8043744298621432561863),(1349,15772475614),(1350,8966176093294126874824),(1351,8781695141208057888968),(1353,136905574195431),(1354,41377110021326055726907674303168913612),(1355,1139547611231781084),(1356,9187559539075186098343),(1357,1558296054712582203),(1358,8670969634171383144587),(1359,1139544312226996437),(1360,8781713157805590659276),(1361,9335147007963584700620),(1362,139104530301141),(1364,13577744960948678754352),(1365,139104597409992),(1366,851278747542053002),(1367,1121528814205984976),(1369,1860078462305099874),(1370,828762948696744074),(1371,623994324130717185555184304282),(1372,36573880323514957748928556),(1373,1053937981860438171),(1374,8634076146574324023435),(1375,9298001285247925452954),(1376,8633918497494601515146),(1377,1053958323832209555),(1379,517286690623895503302918893763445859770450),(1380,702631916788736082),(1381,75262421235841874316984368),(1382,172627285393437),(1383,36573289955642605348159528),(1384,8892402596457726746766),(1385,10551947485560401297437),(1386,133605831123122),(1387,16175128798),(1388,1747463179698798632),(1389,9335151511563212128460),(1390,15090724729618744590346),(1391,224858516987944),(1392,1121529914053157077),(1393,299615645535660739432410349608),(1394,544987235649716256),(1395,8633923006042299809964),(1396,3911169165215450349574),(1397,1085489570752209041),(1398,8929066404873044705419),(1399,6490886100053677720783442755944480),(1400,4929066279031579845472555744329754),(1401,1071984270166769703),(1402,1288079527045734425),(1403,8486331036855090684078),(1404,999917328266616967),(1405,133605361377485),(1406,126458267320520),(1407,1292603465826500640),(1408,1666430276203339858),(1409,32038452888361113923944458),(1410,8966180598543021744346),(1411,11806492730052850417711),(1412,911200341589274425134576107600),(1414,1666466560019808338),(1415,544755279439118145865691332752),(1416,76473450493254742402875596),(1417,16912711741),(1418,626472924476845013961352626391),(1419,42041764588989783355287841086356684988),(1420,96723215973969597569564704),(1421,37783101318056363772248104),(1422,1666430276203339874),(1423,3763460089243790032902),(1424,76473745650166570851860680),(1425,9335174027361386070216),(1426,1288114711418036256),(1427,70372771102752),(1428,16711614581),(1429,114857139918467956908458041),(1431,38689795660247137419395104),(1432,1558314196654506013),(1433,1139543212648267957),(1434,103366642786331),(1435,544757697290793403921059741836),(1436,114852675792886373922201692),(1437,8929224050653896802502),(1438,1085494518957662409),(1439,1666456664482406450),(1441,8781713157805590659273),(1442,1094496220117393594),(1443,1085498367919333552),(1444,1819522973028483112),(1445,8486502194534135013576),(1446,76171477315286115515269330),(1447,1121529913046163637),(1448,1094504467595583690),(1449,1139544311555875029),(1450,999917328065290393),(1451,1139544311555612853),(1452,15906463915),(1453,1085496717980950733),(1454,1630361895557636173),(1455,36271648864101102147436584),(1456,8523395679382817882316),(1457,76473487400253688167137481),(1458,8670969634721742938251),(1459,70124486732194071539032209),(1460,64987585052536518210691208),(1461,1071983720075436198),(1463,74962367014719950362837190),(1465,1089975025887764626),(1466,8929066404872709161106),(1468,76473450479736795956920521),(1469,1396214296614469687),(1471,1855553418979311648),(1472,846779546028187787),(1473,1058449279075721355),(1474,11806479223655571611689),(1475,940931148534689195368192213052),(1476,623994324130717185556325417147),(1477,8929224050653896777929),(1478,8929264585249767743689),(1479,9298244509318174605513),(1481,130304208887976),(1482,599233709365916789913845137612),(1483,563001634427650090),(1484,1094477526137757862),(1485,71939646596776408078729384),(1486,8929061901822569136274),(1489,1135044011537268957),(1490,1135044011537342665),(1492,11806492736649853075488),(1494,1441220604195110944),(1496,1139547610493149365),(1497,1139539913106481325),(1498,1139547609687875765),(1499,8929070911221921120426),(1500,4722888963654916227154),(1501,13208990287230585585702),(1502,136905573720245),(1503,842273747780214938),(1504,1135041812513849533),(1505,136904768413865),(1506,136904701305001),(1507,1121528814340243625),(1508,1139547611097555113),(1509,797232803033186448),(1510,14430085323),(1511,76171514204273412018962632),(1512,1089990971021230278),(1513,136905506611381),(1514,8966176069101918019757),(1515,75264413966151874183020697),(1517,139104597278893),(1518,10551960978765352484889),(1519,1067475172176052429),(1521,1094478076094898330),(1523,1139544862318100653),(1524,76473745663681218024734920),(1525,73450729886136926427529384),(1526,921139219441970303187357958226),(1527,8892389112049942503569),(1528,136905573933257),(1529,9335174027361318961352),(1530,134702725243034),(1531,846849518089057878094811643976),(1533,224857711607857),(1534,13208413748962376736809),(1535,1288077325875019790),(1536,8966135553199758278773),(1538,1094496769671618707),(1539,1121529913046376658),(1540,8892402627796627038377),(1541,10551947485560669921312),(1542,1094477525197996179),(1543,17531416866987303042629638),(1544,623996742129862806263517577364),(1545,1666466560019677234),(1546,9335169527061703000269),(1547,136904701190297),(1548,626472622208523650349258932396),(1549,12618090910408166268950),(1551,1139547610829095133),(1552,626471110866718633786099810516),(1553,139104932520117),(1554,9335151511563211866289),(1555,1630397080600928354),(1556,37783396502006285545832488),(1557,104575551798932480008347677),(1558,1080994218401956011),(1560,32038674276311596202786826),(1561,6936818045462168944774),(1562,4722789853673432547357),(1563,1085496717980688557),(1564,1058448728716075162),(1565,94018647244934),(1566,1094503917571096746),(1568,1071953480081825807),(1569,62476251402708055010567876863376916520),(1570,1441220608355901472),(1571,14020966716625668972576),(1572,213308745850927),(1573,222657211752454),(1574,14832697501),(1575,122059750965405),(1576,11806492700365566509081),(1577,222104838873135),(1578,1441222253529661469),(1579,102816485294234),(1581,1071984270165958727),(1582,8892402596458196713614),(1583,139102986346675),(1584,71939720181062681064751242),(1585,8781695141208057569449),(1586,8670987650769452613770),(1587,1094478076094660755),(1588,8117414157133615882380),(1589,70427603630808318149271692),(1590,139102986313901),(1591,128106460790951),(1592,1040428282691272873),(1593,103366643761299),(1594,8892402629995650326701),(1595,1288079523354746894),(1596,9335052420824927109274),(1597,136904768422005),(1598,1103514961828012178),(1599,616564261504849560192244039702),(1600,999917328065159306),(1601,9150670557827942441133),(1602,1135011021960085660),(1603,1135011021960126620),(1604,6899906535768877908119),(1605,98416425255046),(1606,8966135548799832473746),(1607,1094498968963571890),(1608,1094498968963571893),(1609,18438037404183536125165574),(1610,73450582456316567458594962),(1611,9298276039463032750258),(1612,1040432681274695830),(1613,1135039063399309484),(1614,765696606766293043),(1617,31131758528153741401669642),(1619,111829918476942290041921591),(1620,164380478373928),(1621,1878064824006098994),(1622,9150620988537844391975),(1623,11437499272096421175334),(1624,1049460773398061206),(1625,6369444173129812637842476311650351),(1626,1121530460318908568),(1627,134706416558269),(1628,69521167570066619963170950),(1629,73146875099735434166681735),(1630,1071983720074961031),(1631,8634058074443668545626),(1632,13651113095330943262770),(1633,9335174031210079281335),(1634,9187564047075276095689),(1635,1139544861915439277),(1636,9335174031210683580598),(1637,1071985919098724522),(1638,9664061455),(1640,1540279456911474743),(1641,12483526683),(1642,1080966175620202523),(1643,1085496717980573866),(1646,164378196393990),(1647,13577380161132188991535),(1648,55012618834602977764950150),(1649,8781496958631842013357),(1651,626472621950030514498521211030),(1652,9335169527061367193780),(1653,824256600088977543),(1655,1085464278964977830),(1656,102816283992218),(1657,136351858450599),(1658,8781690634858845749382),(1659,8966189605742276296870),(1660,102816753819818),(1662,1071958427885191337),(1663,76473487157030168680571050),(1664,995415378779332754),(1665,9335169526511208620205),(1666,76473745650164370754699433),(1667,1139539913509036205),(1668,8781492448434943377550),(1669,1089998668676251814),(1670,15772401839),(1671,9335146978823103701131),(1672,1085498367650988208),(1673,15503966383),(1674,1139543212648005808),(1675,55919534564749182701256838),(1676,968374537145409671),(1677,8670987648018593210506),(1680,138554706436213),(1681,16175194339),(1682,73146911988722732079726738),(1684,1139547611231781052),(1685,8486321992267675230262),(1686,9335151511563211866284),(1687,1135028616763613340),(1689,623994626140594960057253593254),(1690,995413179554291858),(1691,122609775304850),(1693,8523413698176957669511),(1695,14228791441),(1696,1071953480082710663),(1697,1004399485672153223),(1698,8228076619823022727334),(1699,1085496717980590253),(1700,623997044361407791257462669479),(1702,134702725243019),(1703,1067475718978773158),(1704,71939720181063231424790694),(1705,13577348635934797389872),(1706,13577348635934797389871),(1707,1135039612953878729),(1708,14430027926),(1709,9187564045973885362352),(1710,139104060244156),(1711,1121528814205984944),(1712,1053963273782313164),(1713,132506051117268),(1714,599232500440088165886258208968),(1715,13355929156955920621615),(1717,8043744303020015943879),(1718,56221839824645732097507474),(1719,1121524415823773900),(1720,1080985971125297296),(1722,1103483076057931942),(1723,1049465171914449106),(1724,1071953480082833547),(1725,8929061902373466046630),(1726,549700994229237783826609078406),(1727,7932928706946014584967),(1728,626464157735231702525732356240),(1729,132505177284623),(1730,1071984816164249742),(1731,76171514199768713148104873),(1732,9187478466036227449016),(1733,102816485187731),(1734,1040430481714544807),(1735,8634098642579275219111),(1736,1121531011081502901),(1737,6789217058629136621704),(1738,1139545409590984885),(1739,16175055023),(1740,13208386729564038815782),(1741,119860794843274),(1742,599232499111769452597506064552),(1743,599232500440088165882096926854),(1744,74962293209700666021634215),(1746,74962256325246109491724454),(1747,9298276032309361516649),(1748,1080985970655518864),(1749,14462490573459618586630),(1750,1103480874954039442),(1751,9003105614086855344295),(1752,76171182144862937689718954),(1753,74962440810696296556298390),(1754,981870491076845706),(1755,8892389086209204658342),(1756,114910240563337),(1757,120960977551514),(1758,968375087236792473),(1759,72846562340433964538658987),(1760,1949911),(1761,1139543211641249949),(1762,623996742166819330510323900585),(1763,15973703895),(1764,139104060399804),(1766,842273747646120104),(1767,1135041812513841332),(1768,9150404784419448447030),(1769,8043694750228364476572),(1772,7626800101776549144912080545464376),(1773,1058449279075877039),(1774,1099011914909573335),(1775,133605361377415),(1776,8191345281055143190685),(1777,6899906535768945041562),(1778,896317493198766215),(1779,1094477526137757831),(1780,6899911046515666509959),(1781,515036255019335474890482483336),(1783,103367622207080622914215958),(1784,5132063722038993922395282962063532),(1785,8892389092256384262289),(1786,101167351849095),(1787,136903225057464),(1788,9298262511619103187123),(1789,8781492450084345192587),(1790,8781474434036232470663),(1791,8781501455634198216843),(1792,842270998262898835),(1793,1058470170803429546),(1794,8670987630975357599883),(1795,626472622208496603462190375085),(1796,16322417233370934451429382),(1797,999919527893614667),(1798,968375087236792467),(1799,1040432681274720431),(1800,8523238036351483216022),(1801,601709892007997355495731306649),(1802,4612231017210527318076),(1803,1121498024323219628),(1804,136901614297260),(1805,76171366630310925731004551),(1806,1139513522210095258),(1807,1094495120404078731),(1808,824254950418882710),(1809,846779546028318867),(1810,126456051392551),(1811,119857236893723),(1812,86446239585475346231984142),(1813,75264524642109965081100456),(1814,837755298705260571),(1815,1085495069049110694),(1816,133605361377430),(1818,1094495120404390089),(1819,1121498023584923801),(1820,1396163716999208998),(1821,6125438744705404038538038238920710),(1822,11806492730052850343968),(1823,1441222253529718809),(1824,11437247068317056942099),(1825,138554573168781),(1826,1819518574713471015),(1827,118207768879242),(1829,134702725259445),(1830,4722789852024097914897),(1831,102815948316811),(1832,1080965627274182828),(1833,16644964481),(1834,109412398870107956040917039),(1835,837769598330101899),(1836,126454038577185),(1837,1121498024121827481),(1838,136901614207129),(1839,1099011913835569335),(1841,1076485117055426698),(1842,56825417187140971892138077),(1843,86446239720610825192726560),(1844,1058470171944280203),(1845,747805852612901954708832616486),(1846,98967926202513),(1847,1040432681274515591),(1848,10847144907794660253719),(1850,63145794043468081231188187460934246448),(1852,6125540256393235927987932551790632),(1853,1914089222441812010),(1854,8523413698179507732623),(1855,213858971246598),(1856,1085498367919128721),(1857,1085466478122492072),(1858,132503232192687),(1860,13959954525),(1861,122056529387665),(1862,8966135553199758000274),(1863,1396207697397170198),(1864,1121529914053157073),(1865,1071953480082833423),(1866,792729753094307879),(1867,122060019073169),(1869,139100905865373),(1870,9335137998015349260457),(1871,72846562074686396581355654),(1872,1085498367919423664),(1873,76473450493247045351481520),(1874,1085464278963937319),(1876,120960507445393),(1877,9335174032309188034705),(1878,1139547611231649980),(1879,38689869402176441069002778),(1880,13872496542763753201720),(1881,4612194976866287083552),(1882,767614100285683728870908674075),(1883,136189122091238943172161781766),(1884,16624648692778191305195530),(1885,2176950012070290743302),(1886,222654258888719),(1887,11142099159290017587238),(1888,950361788171845811),(1889,1085497268340654256),(1890,131957099831405),(1891,139104060145821),(1892,139103120720032),(1893,73451025250240728497700998),(1894,8781713157803979694253),(1895,1071985917487882413),(1896,1040432681274704047),(1897,623997044361407791257462661287),(1898,139104060121269),(1899,111829881547431942942285874),(1900,9335137999664952344752),(1901,8043627195683594010770),(1902,1823996884365230090),(1903,9335174029561348661427),(1904,508958438966288416),(1905,1010267275345448851108805279782),(1906,7261399777570449922909246547361830),(1907,103916131229862),(1908,234214121812410383),(1909,1085495617529675945),(1910,8929061902373466005673),(1911,8929061902373466046503),(1912,101167352037399),(1913,122060555886737),(1914,1116992773615460380),(1915,6899906535768945041547),(1917,1099011912292032595),(1918,9335169496821240537242),(1919,130304678666394),(1920,1071953479478657070),(1921,130845172359183),(1923,11806492734449621663761),(1925,4722789854223121170449),(1927,842267148361449518),(1928,1747427995192492072),(1929,9187573052623585460403),(1930,136902688047273),(1931,74962367014719950362878150),(1932,1121528813870096557),(1933,1103484724587069579),(1934,1824007880018452495),(1935,16643465271),(1936,9298262516566905512115),(1937,1121529362954821816),(1938,4722789852024097996817),(1939,139104932503705),(1940,76473745663672971553325268),(1941,1139547611231322284),(1942,8965964399369474465938),(1943,1842005786189168669),(1944,8965959893570018287766),(1945,1139543211641364653),(1946,1116992772810154000),(1947,792356585258722914493660520480),(1948,134702188167317),(1950,1080983767806246939),(1951,8523238035800989048982),(1952,16712007737),(1953,6862891427336875671574),(1955,9664077871),(1958,10469482555),(1959,100616455241785),(1960,136905372786872),(1961,8965964399369474465945),(1962,767539751347786437475766157322),(1963,1558304301049856011),(1964,119857237680263),(1965,792357796324418884868403224608),(1966,8670987650767372263578),(1967,9334894775043940892811),(1968,120409073868934),(1969,73450914358082910672863366),(1970,134702188298408),(1972,74053495659447466765525128),(1973,119859250946183),(1974,139104932765880),(1975,136905372278937),(1976,824251651280019606),(1978,4464621024276342235168),(1980,1053939631262097546),(1981,76171514069136283052466355),(1982,1040455773703315625),(1983,1116994424628740273),(1984,122056328028305),(1985,136905506594969),(1986,851283145454321821),(1987,851283145454321692),(1988,16644489273),(1989,7859141725703172726920),(1990,1139540462795194525),(1991,111829881506892948957519927),(1993,5111711970866114490478215791067284),(1994,71335294344913888814252206),(1995,98967926169768),(1996,108203104088588605979025455),(1997,1094498966950027442),(1998,12214525975),(1999,8855491099955487432747),(2000,10552375365464662663200),(2002,138554573144173),(2003,114857251103395483231158332),(2004,465519862336850895076083253388),(2005,8965959893569615552647),(2006,10552375365460769898518),(2007,1135026965348057115),(2009,9298212923639857995875),(2010,9298212957725321977899),(2012,8781708649256550097035),(2013,14631256091),(2014,10552519497141520171030),(2015,126451958292585),(2016,981886983817609243),(2017,1035937327380496551),(2018,86446239585475346231984150),(2019,38690238436166247341867100),(2021,73148720008353628869181578),(2022,1062978719843737770),(2023,12618117945200271351833),(2024,65892213129660720711204878),(2025,86447494243329625943932975),(2026,623994324130726197704858771626),(2027,8486484144393913065499),(2028,842273747645841542),(2029,74962256293718160435437736),(2032,1360149213027319846),(2033,8929174493463661822102),(2034,6936818045460759527558),(2035,10201538617),(2038,56825306493165181198278796),(2039,9335052420824926757018),(2041,5755960663432837201942),(2042,12618662867560842321942),(2043,1085495616791281836),(2044,8966153571994233585811),(2045,626472622208528154501192302766),(2046,1085468127255675049),(2047,76473450479738993235148974),(2048,7416487435122425118868),(2051,1245217),(2053,71937986182618902122774670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563650,get4 s2563650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269c0bb8a570011 0x5b46028af9168a 0xfa40208521189a 0x25144988ac68083) (w 0x17bc4bb416d80ce 0x106020885282ef 0xc841f4c0e91005 0x1ab43f6872b0366)) (q (w 0x2b5c0cc8e251e4a 0x148436c890d104e 0xf2228cc067105e 0x3dd414d84cd02be) (w 0x344c5b0882708b6 0x10443a5415f80ce 0x133426581330262 0x18ec249863308b6))) (q (q (w 0x15ac457867503a2 0x57c2a0885512fa 0x291c3a387c1128a 0x146442c86ad0fb6) (w 0x3e24417891507ea 0x217440b885713ea 0x142c29084eb10a6 0x4c603380410a0e)) (q (w 0x2b92099c0670fb5 0x277c1ed415f80ce 0x2d4c290850b1a26 0x23fa265c0410a7e) (w 0x2c5c1d583af1fee 0x141c28585210f9a 0x22bc3a045198082 0x15ac4178e2511b6)))) (q (q (q (w 0x2aa429a472190aa 0x1c8445781990f4a 0x21542b5829b1c4a 0x21747c4882f10b2) (w 0x14644138e530a42 0x4c42908d0d0996 0x18c41e74131968a 0x18c64958fe08a33)) (q (w 0x4c6020850f0261 0x4c2390c067144d 0x1e1e2908041162a 0x42c2d68f59070d) (w 0x14d41818cb51a52 0x101c658847b1e26 0x2d1448a867d1aee 0x1e1c66484cb0c9e))) (q (q (w 0x143c29080410262 0x2be461d410b8082 0x273448a8be311b2 0x256a098ca15149a) (w 0x34fc66689c700ce 0xeac0e0820f081a 0xcdc4f187d71a5a 0x2e6441380e3020a)) (q (w 0x154c72984bd0c56 0x24541f38b610ab6 0x4c42a089831a46 0x1ac424c80410a16) (w 0x2362181cb450216 0xc0a24ccbe300c2 0xc0e020850f0a42 0x21640c888931c79))))) (q (q (q (q (w 0x209c3eb84cb80ce 0xe2c09380e3020a 0x16c446c8a0713ae 0x4c46e08a8b1a1a) (w 0xc0c0208a751ca6 0x2f52098c10b168a 0x143c0984303875e 0x702098c5210082)) (q (w 0x12641d583af14be 0x397c23d889d0012 0x386449b45538c9e 0x330c2a985410606) (w 0x1040858131168a 0x29a45a58d648083 0x348442e410b8082 0x346408380088263))) (q (q (w 0xafc4c04303866a 0x79c64c8335066e 0x64603381908aa7 0x64a0cac0670329) (w 0x19c0cb419380ce 0x133e03384ce832f 0x12c2266c0670999 0x19c25944b180ce)) (q (w 0x12be03384ae8967 0x241a268c06709a1 0x19c456478780ce 0x1f360338a248f4b) (w 0x23723edc0671481 0x19c45c489d80ce 0x22b603388f09147 0x291a356c0670d59)))) (q (q (q (w 0x19c3ef48af80ce 0x1f7603387dc8fbf 0x294a45cc06714cd 0x19c5fb48d380ce) (w 0x23760338b9691af 0x1ea2478c0671855 0x19c35447a980ce 0x241e0338bb88d53)) (q (w 0x230a4adc0671869 0x19c5ee48c380ce 0x25de0338a6292e3 0x38524c0c0671c51) (w 0x19c39849cb80ce 0x27360338af08e63 0x26f237bc0670ded 0x19c3d349bd80ce))) (q (q (w 0x275e0338eb28f4f 0xb02349c0670d25 0x19c41842c180ce 0x24a603389289063) (w 0x3c2a4efc06714b9 0x19c72649e980ce 0x28560338f749403 0x3aba512c0671dc1)) (q (w 0x19c43a4a2780ce 0x25f6033897c90eb 0x399a517c0671f8d 0x19c7e84a4180ce) (w 0x29460338fc4948f 0x3d0a458c0671161 0x19c7d64a5380ce 0x297e0338fbc94bb)))))) (q (q (q (q (q (w 0x3c922cdc0670b35 0x19c4664a6380ce 0x22ae03388aa919b 0x26a2533c0671fe5) (w 0x33e4198406780ce 0xcca4d4c1c11b9a 0x1abc4d481d919fa 0x3c6c5de81c09523)) (q (w 0x2f0c1068d78954f 0x2a9e3578aa703b2 0x1bfa554c0211bf9 0x42a558c6af1bfe) (w 0xac6f24ac593a2 0x29dc32981c0958f 0x193c4848be895cb 0xc1c7954af18faa))) (q (q (w 0x2a5c75685e11617 0x2bc432886810faa 0x2c560e18f0095e3 0x2452578caf110b5) (w 0x193c58bc67d0b0e 0x216c57887d5165b 0x14b41ec8a9495e3 0x2a5628f85ef1ac6)) (q (w 0x2a820f8c02303e1 0x1e02307c44b0c1e 0x214442f885308c6 0x2d16791852c9683) (w 0x2d4e0c888991c59 0x380a5b0c1c30aa1 0x6525b6c2371ba6 0xc2c1b04b718106)))) (q (q (q (w 0xd841048d1096ef 0x209a5bec30b0cb6 0xf2c19b828f1da2 0x1a025c8c3cd1c7a) (w 0x15125cbc3551aea 0x1c941428cf5045a 0x2cba156c5f9055a 0x15662b485591e9e)) (q (w 0x8d40a88c890505 0x2e866588592973f 0x24f25d3c12d0325 0x17cc62e493d8a46) (w 0xc003810c9757 0x123405c874a975f 0x2ee60fb82728e97 0x13400981f71925))) (q (q (w 0x64c13b82750162 0xbe4379892b032a 0x28e62f88a388027 0x2d9a5dec5e118e9) (w 0x2d9e0f0858106ae 0x28e25ecc65b1525 0x2d7a5eecaaf04be 0x2ee473c4b5f83fe)) (q (w 0xf3c00983cc9773 0x49c0cb40138e8e 0x2f9637986ac97c3 0x2ec76e4be9832e) (w 0x12bc25883210372 0x1da4395857505ee 0x1f7c35688b11146 0x1cf25fbc6b9113a))))) (q (q (q (q (w 0x300e1e48bf98e5a 0x1e82602c931115d 0x98c0c34c1d8e5a 0x22e2615c5ed1c86) (w 0x1aec0334c2f843e 0x30d60d9853680cf 0x223a61dc3a51c79 0x15e44f3429d853a)) (q (w 0x223e1718e008af3 0x2ac461fc3251bf5 0x3244b64c598d5e 0x7947ec4c5d829e) (w 0x27b263ac3330662 0x24966f7863d124a 0x2ada644c63b1df5 0x3382649cfcd0bae))) (q (q (w 0x32166428c870376 0x1a9264fc4630e41 0x147c3578aa10a16 0x346c5c08b6c9943) (w 0x244c7b14b6d8a3e 0x186c2a1860e994b 0x147c3578d5f0c32 0x309e6138bb68c1f)) (q (w 0x2f0c33e8b7d0d09 0x23fa5bec6af0b12 0x118c2684cb19dd6 0x1a0418386a2996b) (w 0x3b543404cc38cba 0x9840574cc98cba 0x1af442c4ccf84b6 0x2df67b78b7c99b3)))) (q (q (q (w 0x21fa66dc6af178d 0x330c0e04ce58a76 0x1a7434c8a1919db 0x70267dc9f504c6) (w 0x11445914cfd9992 0x33f45de85250896 0x33ec4fa86af19b6 0x149466289149647)) (q (w 0x2c5a67dc6af0d4a 0x17845be8ced0d2e 0x21644fa8b2319f6 0x3ce408f4b238d7a) (w 0x1adc591885e99db 0x33f6218841e9647 0x23c6653877111e1 0x35d268ec7990ba1))) (q (q (w 0x13e45ca4d1f8616 0x349e0d885309a43 0x35dc33e4d318a1e 0x3b2269eca931a73) (w 0x1c20f4d4b921a 0x1c0328d249ad3 0x11fe6b2847e9a4b 0x49c31387710999)) (q (w 0x27fc5574771857e 0x1a5c4df89149acb 0x14ac5b14d738a5a 0x187a5b1c4f9122a) (w 0x307c6624d75983e 0x2f242a24c1f8be6 0x16244a485f11506 0x1a7c32d8d629793))))))) (q (q (q (q (q (q (w 0x2f665ec8d64998b 0x27d43ea8b231989 0x358c32d87d919b2 0x1f5466c89f50a5a) (w 0x14ac60f47d99646 0x352c3ec89150b0e 0x33644fa87d51646 0x20fc1298cfe983f)) (q (w 0x82432e89b70382 0x209c4a3867d066e 0x1af435d882f183e 0x24542c3852b1aea) (w 0x18843ec8b6310ae 0x2c8c6a589f515e2 0x26de42a87d519b2 0x7041ad82b70369))) (q (q (w 0x26dc4bd8bb10d0a 0x352c2958d750a1e 0x1f6448a85871646 0x26de3ea8cd913ea) (w 0x14ac4db8d731525 0x27d466c8d4b0fb2 0x2f62295cb230faa 0x19745e481c10bc2)) (q (w 0x1cb45bf47d59526 0x26de04181928fb3 0x1a8a4fac4630999 0x14ac3d24a93925e) (w 0x2c8e23184b295e3 0x1cb25b1c463120d 0x14ac4cf4b7f8a56 0x29445a988429763)))) (q (q (q (w 0xf2a5eccbe514a3 0x174c6ae4c1f8a56 0x6ae0d58a62998b 0x33662d9842f1541) (w 0x69c5f3838b133d 0xd6c1de8803102e 0x19f43408587066e 0x25ec61181c10bc2)) (q (w 0x209c0d587ec877b 0x35962f78d470bc6 0x144c14a81c71061 0x87c6b385a7084e) (w 0x274a0e3c8af0f26 0x178c28888170336 0x71c41385f3055e 0x215c29d8625058a))) (q (q (w 0x4cc39e87b11aca 0x90c2fe86890e5a 0x17cc1578ce28337 0xafc33d8a728a23) (w 0xadc22a86251aea 0x6ac09987ed0f62 0x1a946b288570a76 0xebc28888270bc2)) (q (w 0x150c42d819b107e 0xef431d865b0c9e 0x25ec61181c110aa 0x5dc12a86a48337) (w 0x35720bbc5e1134a 0x25ec61181c10bc2 0x66c19b86850b0e 0x35120d5c52b0faa))))) (q (q (q (q (w 0x209c3c18d9716c2 0xebc41f81c70266 0x215c29d81ab04b6 0x161c3c783db02ee) (w 0xd2c1a386850d9e 0x1a24335819b066e 0x196c12188550bfa 0xef4327854310b6)) (q (w 0x25ec61181c10a56 0x3bbc2a6419b8faa 0x216c29d81330f06 0x18943d881328357) (w 0xebc2888a73057e 0x5dc42b853b0356 0x1a142b4858707b6 0x21540cd880306b6))) (q (q (w 0x18ec4bd8c230382 0x193c42d85430cb6 0x66e29587d5077a 0x38c25584bb10a1) (w 0xcdc2a5889d07ba 0x1e0c33e86810ad2 0x18a431d845b0266 0x1ec442a82cb0c4a)) (q (w 0x1f540cd882f0266 0x69c40141ab8a56 0x1a1c19b8e5d0796 0xec40e088170b12) (w 0x1a8c5da838b075e 0xebc5e381c0838f 0x1a6461343bd8d4a 0x2a541de44558b7a)))) (q (q (q (w 0x20fc457879308aa 0x66c295865d0356 0x3894354445590b6 0x17cc59d882707ba) (w 0x144642d88550d5e 0x1a642d182170701 0x214428883bd0b7a 0x1e4c22a885308c6)) (q (w 0x19740d5883f115e 0x189415f89070cb6 0x14ac09987b10c76 0xef60cd885b0faa) (w 0x12ea22ac6d910a1 0x15a41ee86851236 0x209c712854d0d52 0x1b4442a885108aa))) (q (q (w 0x241c22d81330f06 0x20bc3ea852b0c76 0x214a22ac85b0336 0x241c22a846309f2) (w 0xef442d852b0c76 0xef458b81c6877b 0x1cf442d81ab107e 0xbaa0d5c52b0e5a)) (q (w 0x39740678be7075e 0x1aac31986351e4e 0x71e0cd89370c9e 0x71c42d853b0355) (w 0x1f5442a85990a82 0x71e27c8cfc8357 0x174c2d980651356 0x6ac42b89a50bde)))))) (q (q (q (q (q (w 0x7042c488fe877b 0x196c0e386a504aa 0x16cc03283bd0cba 0x215c2f785d3134a) (w 0x2cb454b41c78356 0x215c2e981c70a86 0x1f620d5c7d50356 0x2a8476241c78346)) (q (w 0x18242a1885f0b7a 0x258433e86510e32 0x215446687dd10ba 0x2d8c42d43bd90b2) (w 0x115633e86510c76 0x241c31d869f0261 0x3e92288c85b08c6 0x16f42888a8d1546))) (q (q (w 0x11543ee89610c12 0x1abc1de8a8f0a72 0x214c42c85250886 0x114c29088510a3e) (w 0x182a22acd3f089a 0x11542b48687983a 0x182a22ac8590886 0x110c3ee89610536)) (q (w 0x3512355c56910b2 0x23fe1ac87d583b2 0x1f045468fbf0ce9 0x217442881330a22) (w 0x18142608b1a9237 0x191c42a856b12fa 0x14e4288891b151a 0xf5c428844319b2)))) (q (q (q (w 0x1f744b0885d0912 0x3c435f491b90a6 0x104451189330966 0x168c51b800b00a2) (w 0x14e41ee83ef0ae6 0x3b1454785650f52 0x258448d87ad10ae 0x22bc3ee87690f26)) (q (w 0x110c42f89630fbe 0xf5c428885310b2 0x6ec729885d0912 0x3df442a47ad83e6) (w 0x216c28885450a76 0x214c2f488571546 0x14841ec88510a3e 0x19d248dc1bb1ca6))) (q (q (w 0x19b44834a959612 0xf7442d811108c6 0x2a3c2b28a8d0a72 0x258454a856b10aa) (w 0x4cc3ee87690f82 0x246c42886af0fbe 0xcdc10882030f5a 0x216429284430d5e)) (q (w 0x21741eb851f10a6 0x21523d6ce530a42 0x130c2b288271142 0x200c1f7828b0346) (w 0x85401c8031013a 0xa3c22a403190a2 0x21643578031013b 0x148442e88bd07ae))))) (q (q (q (q (w 0x205a018c7ad1ca6 0x67c40188a19f16 0x4bc450491b8346 0x3e407689231006) (w 0xa6c41381d9105e 0x70c42a856b165e 0x236a076c2051236 0x784413882f123e)) (q (w 0x81448d80ed03ba 0x14a422180310386 0x214428f885310b2 0x1eb4729852110ba) (w 0x276729809c8063 0x27410a80391fcd 0xa6c1de409d90ba 0x7840ec882701db))) (q (q (w 0x1abc018809d1f12 0xf6428f88590886 0xc63d68e53117a 0x3514413829b08a9) (w 0x394c45e88591f12 0x1eb4018820d040e 0x81614d8b2e813b 0x130c40180d70249)) (q (w 0x2ffc37687c10cf2 0x3514004807d105e 0x209c6bc828b0e4a 0x83448d809d040a) (w 0x15a410382130b1e 0x110c35787ad0062 0xf5c42888590a52 0x394c290885d117a)))) (q (q (q (w 0x2a3c200855c8063 0x18240f382a2813b 0x3e3c2de85ad105e 0x14e429f885b0a22) (w 0x1f744b081330f62 0x816527819281af 0xa34142807d013e 0xe2c2de8d5c813f)) (q (w 0x85c4ef89d90b46 0x1b5441f8a29013e 0x394c45787930fbe 0xd0471c409f90ae) (w 0x8560e181e7105e 0x217442c80d7013e 0x20fc09f85390886 0x394c09986d110a6))) (q (q (w 0x16f450489de813f 0x39546b3821f10be 0x10941498ae281af 0x1824302863f05ee) (w 0x241c2688629052e 0x14442318c9f0b7a 0x35c42b853f10b6 0x1e4c4b0809f104e)) (q (w 0x1f7409f87730f62 0x20fc3ef8133115e 0x394c42e885310b2 0x182204fc5390886) (w 0xa4e2de80d78536 0xa5e3ee851112c2 0xa4e221829310b1 0x258422180d710b1)))))))) (q (q (q (q (q (q (q (w 0x38f206bce530fba 0x1a9469f838b149e 0x35c762885f154a 0x1cb44b0873d0526) (w 0x216414b853f0fba 0x14e42218e5310a6 0x147c29088510a4a 0x293c15483cc81af)) (q (w 0x1a9469f838b0fda 0x16f4762885f154a 0xa1214bc52510b2 0x168c1478217042a) (w 0x258439e82970c12 0x1f7439686d10f26 0x215c2a28133115e 0x110c729885d10b2))) (q (q (w 0x1abc29088510a72 0x70210ac0d7104e 0x2ecc1d5828f18e2 0x18ec09886090d46) (w 0x144448389610b7a 0x8dc42d84630fba 0x35c41382150a7e 0x21643578539013e)) (q (w 0x1484428851f10a6 0x27e29284431ca6 0x293c2ac8f89165d 0x34fc69d80290fce) (w 0x231c018820d07de 0x2742b484070b2e 0x216429086af013e 0x1a1a04ec4431ca6)))) (q (q (q (w 0x21542b584431ca6 0x27e42e8859013a 0x144206bc29b10b1 0x2a8c2de885b0a76) (w 0x1ea44b0885f0c0a 0x147c42988570fba 0x110c729852110a2 0x27442a856b0a4a)) (q (w 0x34fc226885d10b2 0x16f460e8604842b 0x147c357821519b2 0x21542b584431ca6) (w 0x85642e8859013a 0x85414bc2a90fd9 0x351204fc859013e 0xcdc7c487a11566))) (q (q (w 0x293c1548b2f0c16 0x21542b584431ca6 0x14e442e8859013a 0x1a1a10ac7ed013e) (w 0x110c7298215051e 0x217442c88550ad6 0x271c4664215813a 0x110c7298215104e)) (q (w 0x27442e885910aa 0x3b60768858842b 0xa14178822d0381 0x217c413828f1636) (w 0x2a94076860b03ea 0x18141ef81c30b7a 0x1e0c4b0854b0a9a 0x122401881330fba))))) (q (q (q (q (w 0x114c2268d3f0b1e 0x14e42a08543042a 0x27442a856b013e 0x216428f86af0886) (w 0x394c290885d10a2 0x130c1a788b08063 0x22204ec52110a2 0x312c0c984cf0096)) (q (w 0x70c36e895907c2 0xd246a286c70372 0x217419b83c71f12 0x2261538827051e) (w 0x205c1c5819f0795 0x30a442f850f0d42 0x19d433c863b0982 0x147c42982a70112))) (q (q (w 0x1b5442e856b10a2 0x1e0c3e087df0ee6 0x1484396873d0266 0x254275824f0b7a) (w 0x200c0d985370536 0x1f744b08605013a 0x38e2044c85d0ad6 0x79c417809f9f12)) (q (w 0x3f479f40ed8386 0x19d417b8ace842b 0x3e2407c889d17ee 0x2744018215105e) (w 0x169c2ff85c10826 0x8dc00488570b46 0x214c10b82350452 0x1e4c3e0885d0a3e)))) (q (q (q (w 0x14e415082a7115e 0x4cc36880ed19ea 0x209c392852110a2 0x276357828f0536) (w 0x4fc1ba83c511cd 0xa1410b809d107e 0x209c076828b00fa 0x147c42986af0536)) (q (w 0x1f7c36a828f10a2 0x22bc48881330da2 0x38e4417409d8a42 0x2152076c1c303ce) (w 0x2bd2044c089013a 0x200c40b873d1122 0x6640d981b1079e 0xec6268536813b))) (q (q (w 0x235a10ac075015e 0x6e41e986fd08ba 0xa8e2e185c10d8e 0x18ec34686a110bd) (w 0x30821dec38b0b7a 0x148428f8b050a0e 0x3f9c04e43d38a7e 0x2c147d2409d8366)) (q (w 0x205c2de85370a1e 0x1f644b0819f0c12 0x394c42c851f0fba 0x143c42f43df8062) (w 0x12fc17a85371636 0x15cc2ba86770c4e 0x182c3048817077a 0x1ec44b0819f0792)))))) (q (q (q (q (q (w 0x1f743ec87470f82 0x216c23186ad0266 0x147c429885907be 0x394c290885d10a2) (w 0x316c08843bd8062 0x15a43378671120e 0x1f743b489610c16 0x44635784630fbe)) (q (w 0x215c29f8b431519 0x15cc33885bd0546 0x258430586090ad2 0x216c3ef87dd0ed2) (w 0xef41a683490222 0x147c42988590d5e 0x394c290885d10a2 0xc4044809d10aa))) (q (q (w 0x214442e8e5310b2 0x27628f88530a42 0x44648a803b0179 0x205c1f98af51005) (w 0x147c429850f122a 0x205a151c52110a2 0xef61c583b118aa 0x216404488cd0139)) (q (w 0x2260188e5310ba 0x84c0de82110179 0x2bd415188030b22 0x1484428851f10a6) (w 0x205c28385270062 0x327c42d8be50a1e 0x214c2878817025e 0x394c29088510a3e)))) (q (q (q (w 0x1c5204ec54709d6 0xf14589882702ea 0x25dc1c581310536 0x13ac14786010d2a) (w 0x24c43ef86d510be 0x23cc72f4175915e 0x1471284811e5a 0x24fc2a68ca5104e)) (q (w 0x2a8467e85390a86 0x1abc28685091706 0xa8e2a385210a3e 0xfdc13a80850eb1) (w 0x24fc2a58217104e 0x40c20785390b6e 0x4bc42d845d099e 0x205c5a087811a5e))) (q (q (w 0x1dcc2b584eb10a2 0x245c09987830fbe 0x3b142df842b0b7a 0x214c3ee89611aa6) (w 0x217c42e88591ca6 0xfd41c58b868207 0x3b140818c4d0546 0x1cf40ba8d530b7a)) (q (w 0x1cb43c1893112c2 0x217c09988af0fba 0x2164357856b013a 0x394c290885d0a3e) (w 0x149c27580890062 0x216c2de8b04813b 0x21744e58fa70d2a 0x40e42f84eb1ca6))))) (q (q (q (q (w 0x4c42318b0102d9 0x20ba0b6c85f10b6 0x1334668812717c6 0xafc536882e8547) (w 0xa8c22d86371cbe 0x181c31d866d0cde 0x214442c8ec50b56 0x25da151ce5310ba)) (q (w 0x14fc2de8a131802 0xe2c0b682a3160a 0x1ec449889610206 0x5d43b487730da2) (w 0x1f7c09988af0fba 0x2144429885910be 0x1d72081c4eb1ca6 0x1dcc22e84cf0822))) (q (q (w 0xf4c42b87df0e42 0xfd40978c9f10b6 0x40c2878915102e 0x214c357809d10aa) (w 0x394c29088510a3e 0x13ac04480950062 0xe6c42f409d8a4e 0xfd46268915102e)) (q (w 0x216c22e84230eba 0x1dcc64f8721099e 0x27441f87df027e 0x214428f885309d6) (w 0x22404a8e530a42 0x200c798882e8113 0x25607180eb01f2 0x2bd440b81b10a6d)))) (q (q (q (w 0x38e204ec7df0daa 0x20bc4f2834515e6 0x40e42e88030986 0x200c28f809d10a5) (w 0x27661a852110a2 0x5d626180eb095d 0xc472980890139 0x1afc03f82048113)) (q (w 0x214c39084951266 0x3c43f68447088a 0x27636a84af01ee 0x216c42f8efd0129) (w 0x1afc499863f0c8a 0x49c09f813d107e 0x111442e8853013a 0x334441787ed088e))) (q (q (w 0x27625780f701e2 0x209c0e18ccd04ed 0xcdc3018c990666 0x230c451867310aa) (w 0x1f7448b81330f82 0x20bc42e851f013a 0x214425780e319a2 0xef204ec7df0a42)) (q (w 0x1da43ef42058552 0xef615486088547 0xef21e9c6a50b7a 0x1442128a490b3a) (w 0x4fc3de837509a2 0xf4c1c58205107e 0x1f7c3b9851f10a6 0x1f744b088af1222))))))) (q (q (q (q (q (q (w 0x235a102c72d0e7a 0x15d42b58adf0eae 0xaa43058b270ae6 0x2584102885f149e) (w 0x27407880f70fba 0x217442882a3095e 0x23aa04ec7ed0a42 0x21743ee87d912c2)) (q (w 0xbe479742058552 0x1d443ec8b27069a 0x130425f8205088a 0x66442e852110a2) (w 0x14dc15481af102e 0x2f8a04ec7ed013a 0x1ec40b681270716 0x4cc4578721164e))) (q (q (w 0x5b42878ac882db 0x1484428851f10a6 0x57c417416d89d6 0x4fc390420590ba) (w 0x8121dec853107e 0x13ac1de82a902da 0x27452787ed0a3e 0xcdc1c58f52813b)) (q (w 0xaa43ec8b27040a 0x118c42d87ed149e 0x394c0188089013a 0x214c290885110b2) (w 0xbf4068416d8a3e 0x1b84034816302ce 0x3403f86bf1446 0xfd40ce8c770f46)))) (q (q (q (w 0x11742878915102e 0x13ac290885108ca 0x1b9c429883f027e 0x1a628f87df0daa) (w 0x4fc03488fb10bd 0x1fb4275816d107e 0x200c04e846310b6 0x216472980310112)) (q (w 0x147c429852110a2 0x58e0d7853680d3 0x5b603480311006 0x205c17ec4f10735) (w 0x118c42d885f02da 0xc40448803013a 0x148442888591ca6 0x5b641f851f10a6))) (q (q (w 0x25441e983530f3d 0x24cc42a84451932 0x1ee432585730ad6 0x209c00086bf1c42) (w 0x1fc07184a9105e 0x302c520807d001a 0x1fb40ce8c770f46 0x2144232845d08c6)) (q (w 0x1b5441f88530a42 0x258409987c10fbe 0xe6e344851f0fba 0x5b41cd8163102d) (w 0x224401809d10ba 0x1a442c8e530062 0x244d98e2282db 0xb944138dfb19d6))))) (q (q (q (q (w 0x31dc417807d199a 0x234c36a80f9012a 0x1fb40ce86af0fbe 0x5b40b18817025e) (w 0x274231885b00d2 0x147c42988591006 0xc4729852110a2 0x229c42a40318112)) (q (w 0x397c510863b0a7e 0x214c097851c80d3 0xe2c1d88fa6812b 0x217442c8be300d2) (w 0xd144e240699ca6 0xf74034882f0206 0x12c422d84c710b6 0x24c409381751bde))) (q (q (w 0x234c3b487c10da2 0x205c3ef8133115e 0x130c07587a3012a 0x1fb401881150342) (w 0x214c42c86af0112 0x148442e88510a3e 0xc046c640319ca6 0x2db402f8e051366)) (q (w 0x1abc29f8c3d18ca 0x3a22034c2370a3e 0x6443de80898332 0x118c09f86d50ee6) (w 0x14e473e828c812b 0xddc31481c3042e 0x1ca439a87b30646 0x1abc23182cb012a)))) (q (q (q (w 0x3e428f8853027e 0x89204ec52110a2 0x14421284150e1a 0xdcc3de84d1048e) (w 0x1ecc36b877306ee 0x40e09f86290f6a 0x2ebc1468aa9011d 0x38641ad822d055a)) (q (w 0x151435783351c1e 0x5b4165882e82db 0x15142cc8103057e 0x214442d84630a72) (w 0x330c4b1410384d2 0x20bc04e852519b2 0x94c4c78b9d0382 0xa2c00180050052))) (q (q (w 0x39f42b38cf5051a 0x214c3578103147e 0x216c41f851f0062 0x167c3ac409d8a42) (w 0x12424883f9084a 0x1ef426883771f1e 0x1ebc0cb8cd10966 0x1b543b487731222)) (q (w 0xb2c19187290e46 0x70c0f3882f01f2 0x118c41f813f013a 0x214c290885110b6) (w 0x14ec3ac409d8a3e 0x12424883f9084a 0x1ef426883771f1e 0x1ebc0cb8cd10966)))))) (q (q (q (q (q (w 0x1b543b487731222 0xb2c19187290e46 0x40e231813f01f2 0x16ec10b852b1171) (w 0x14ac457416d8d5e 0x682156c9450343 0x14ec31483778f5e 0x1344207816d10ae)) (q (w 0x20fc231813f055a 0x147c429852110a2 0xab66fb8a9882db 0x3ac1cdc1a311a5) (w 0xd6c2958803077b 0xf7e29587de87a7 0xcc415680e3012a 0x20bc0b682bf07a6))) (q (q (w 0x4fc01881c30206 0x214428f8853107e 0x35ea081c8550a42 0xddc653416d972e) (w 0x214428f8853107e 0x20bc0188b290a42 0x150c081803102da 0x227204ec85b013a)) (q (w 0x5b616581038a56 0xcdc1e9882f01f2 0x4fc018809d055b 0x216c28f8853107e) (w 0x1a1204ec52110a2 0x214c3ef80950d56 0x216c41f851f0062 0x274413852110a2)))) (q (q (q (w 0xafc6098680812b 0x2543d880e30662 0x216c23180310266 0x147c429852110a2) (w 0x14ac04a409d8a56 0x214404e882f01f2 0x214442d82ad0a42 0x20fc09f80310a42)) (q (w 0x1a4a04ac51f10a6 0x3ab442f409d89e2 0xab61e58ba90716 0x287c417835b1005) (w 0x143c40b43778ef2 0x2ea4156839110be 0xddc448873d0796 0x143c75642ad866e))) (q (q (w 0xf243b1838b10be 0x1cac71c8f030e8e 0x3e45f281970d5a 0x200c40b835b105e) (w 0x1abc15681a3033e 0x4fc018852110a2 0xcdc28f8853107e 0x2142156c0950a56)) (q (w 0x20fc09f8521077a 0xef6295851f10a6 0x14dc14286ab104d 0x205c2758217035e) (w 0xe4c17e888d13be 0x1bc442f81c1041a 0x1a0432786530d0a 0xc435783bd1006))))) (q (q (q (q (w 0x147c429883f027e 0xfce29582ad012a 0x6bc207ca1f1005 0x205c27585370332) (w 0x217c1c982fd111a 0x1ab43278df70de6 0x148442886810b26 0x214c41f813f0062)) (q (w 0x14ac15680950a3e 0x3b1217ec3f30376 0x1a4410b85bd1286 0x22bc488893106ea) (w 0x18ec327885f0726 0x147c429883f027e 0xc417e852b012a 0x1a1415680310d02))) (q (q (w 0x287a04ac031055a 0x85440b42ad8346 0x293c0cf828f1a7e 0x397432883c90332) (w 0x1a1433e833706ee 0x148442882ad1006 0x85217ec6f30e8e 0xf24527828f1a7e)) (q (w 0xcdc72e86510796 0xdde0d786850cfa 0x23fc1f9cd090381 0x1f41478827177e) (w 0x6545938a25105e 0x200c07581a31c7e 0x49c097881706ee 0x147c42986af05fa)))) (q (q (q (w 0x214435686f30e8e 0x8a441342fd8a42 0xafc712838106ef 0x20bc07c889d1c72) (w 0x1a1419b835b1cba 0x148442886ad0e56 0xafc19f8a6c8827 0x49c5f18383105e)) (q (w 0xe2c2098803055a 0x1ab4379872b05fa 0x214442c80950062 0x1b7a17ec52b0a42) (w 0x4f409c83e10552 0x12cc0ca88db079e 0x105607581a3055a 0x200c20983af1cb9))) (q (q (w 0x147c4298337082a 0x1da435686f30e8e 0x148442888550fbe 0x30ac55088568827) (w 0x128c40181af0a76 0x2e8c5a0862307b2 0x18ec1858667082a 0x1a1433e83370826)) (q (w 0x1bcc4a287af0ed2 0x1ab445787df0e8e 0x216c2a184630a56 0x2164357885505fa) (w 0x1484428851f10a6 0x31fa17ec0950062 0x157468585390386 0x14e42af44138d5e))))))))) (q (q (q (q (q (q (q (q (w 0x1ebc71c86230386 0x12cc3b587670e56 0x18ec07c841307ba 0x1abc1ad867d105e) (w 0x214442d8463066e 0x104e28f88530a42 0x15741ee82a30965 0x241a151c8510d5e)) (q (w 0x216c31d82a30a72 0x104c40180eb0cfa 0x214c42d852b08c6 0xc429088510a3e) (w 0x227c15642a385fa 0x68c3a386f30796 0x43e08789d88827 0x217c76287970fa6))) (q (q (w 0x14842098850882b 0x14fc3168415066e 0x19f431d853905fa 0xc4151852b1292) (w 0x1da42594445812a 0x28dc1ee84c5088f 0x28bc0e187930aca 0x3e471c88af0fbe)) (q (w 0x1114401835b105e 0x18b442b84150e56 0x216435785390a7e 0x1484428851f10a6) (w 0x14ac19b82fd012a 0x252442f867d0c76 0x1ab220ac0310546 0x21445eb80ed0e56)))) (q (q (q (w 0x14ac01883370a42 0xbf435784150abe 0x3df4189836081db 0x19f432982fd082a) (w 0x3b607682a30062 0x3a340668f5d1585 0x20bc17289031442 0x10547be81c101da)) (q (w 0x147c151867d0ca6 0xbf404a80310a42 0x43a076c0310d0a 0x3b1445787931262) (w 0x43e42c885f0d6a 0x233c61c807d17c1 0x20bc71280f9104e 0x1e0c2a681c31732))) (q (q (w 0x215435681330de6 0x217c35a810f0a7e 0x1a0449b863b0c5a 0x14e42b4803110b2) (w 0x1484428809501da 0x1ab47128630821f 0x1bc441385851732 0x85c118823715ca)) (q (w 0x1a0432885210a3e 0xa8e49b885f0d6a 0xa8c55b899d18c9 0x25442c851f0d5e) (w 0xc4076810f126e 0x234c22180888547 0x20bc07c87a9145e 0x49c0658e8d05ca))))) (q (q (q (q (w 0x1ad429088510a3e 0xbf660286908113 0x234a20ac3850716 0x169429b84c90332) (w 0x28bc3c9844309d6 0x1ad407c88af0f52 0x28845408d36888b 0x105410b8445105e)) (q (w 0xa8c42b8ec50112 0x18ec328885f0d6a 0x21640878681126e 0x1484428851f10a6) (w 0x3b42b480950062 0x6bc093840e8113 0xe2c29b83830332 0x189c34884eb057e))) (q (q (w 0x2d04340863b145e 0x25143d789310daa 0x1ea445787df0886 0x216442f86b51d8a) (w 0x3b42b480950062 0x2144044885b08c6 0x215c28f88530a42 0xa8e1d78396821f)) (q (w 0x161448a8b210382 0x25401883978b06 0x14ac483440f81da 0x103c42a853b082b) (w 0x118c018863b0cba 0x1484428808910b6 0x43c42b851f10a6 0x11163b483de821f)))) (q (q (q (w 0x43e018810f0d01 0xe2c29b8979104d 0x332c3528cd9046e 0x163448a83db0bb2) (w 0x1a0432d865d0382 0x50e28f86af0286 0xe0c41786d51649 0x6641828e4b0fbe)) (q (w 0x113629b86671782 0x1abc5508cd907b2 0x43c0a1885f0d6a 0x147c044852110a2) (w 0xc40768859012a 0xf6421c844c88ab 0x43c0a1885f0d6a 0x254044852110a2))) (q (q (w 0x115401880ed10b2 0x107c4ce8f5c889b 0x11542268b890bda 0x147c08781430d5e) (w 0x2164018809501da 0x199c6a68cfc889b 0x1abc226849f0a06 0x147c044810f0286)) (q (w 0x2164018809501da 0xc20a1c0310d02 0x18ec483444d8d02 0x216442f86b5089a) (w 0x1484428885b08c6 0x22429c851f10a6 0x2ecc0e0444d8286 0x113434089150cba)))))) (q (q (q (q (q (w 0x50c2a185830b0a 0x2540188089021e 0xa6c0e3408981da 0x8dc295810f904e) (w 0x39740e0880319f2 0x50e19b8859198e 0xd7411b810f1005 0x43e19b885919f2)) (q (w 0xe2c1d687850795 0x29b41e9882e838f 0xe041c282bf024e 0x1ab43688747038e) (w 0x70411883370266 0x50c42f86b5021e 0xc442c88510cf6 0x3b404482110a42))) (q (q (w 0x337c413410f812a 0xe0442f82291d8a 0x39741ae81c7081e 0x214442c84131006) (w 0x15a404a80310a42 0x43c044833701da 0x1cb415f87a10e8e 0x22419b889d0d5a)) (q (w 0x14ac290885101f2 0x2fb42088a368287 0x435f87b91266 0x3fd4259849307c2) (w 0x1e4c3d787691eae 0x1f7c48382cd128a 0x14ec295889d115e 0xfd453b885b08c6)))) (q (q (q (w 0x21542a0859307ae 0x216441780f90286 0x19ac290885110a6 0x22433d8211066e) (w 0x215c28f80ed0062 0x34244134001821e 0x1f64093807d0536 0x14ac19b83d30f4a)) (q (w 0xd6c40180eb0346 0x84400083550382 0xc404a80ed0112 0x1484357885910a2) (w 0xc614d87d88003 0x118c044ccab115d 0x43e2958b26812b 0x50e4868c4d0a61))) (q (q (w 0xd601a81010235 0x64408dc6d507bd 0x642207c0e307eb 0x4c356444d9126) (w 0x16042f8861c88ab 0x1dc22780ae88cb 0x113e4bf81c080ef 0xaf2244c4a101c1)) (q (w 0xfba257c1bd037e 0x2ddc34244b1804a 0x1e543ee44b38cfa 0x16fc35a82fc898b) (w 0x131e15f8ac085fb 0x2b5406684dd0901 0xb7c18083830c72 0x98c12f8dda8603))))) (q (q (q (q (w 0xa240f882848993 0x13761c5810e83e3 0xbb2281c52b1251 0x28c448a4511819e) (w 0x1af4018451d9de6 0x156617a86c88063 0x146611b85f70a31 0x1a0432d81111d55)) (q (w 0x1f82088c1b31e4e 0x33a22aec63b0b7a 0x15fc68845759daa 0x12c22bfc9150a0e) (w 0x119414585610802 0x15862f9858103ba 0x15420a1c1af0285 0x174c55d458f862a))) (q (q (w 0x164676a8cf912fe 0xb7c21f8d350c6d 0x64a256c4ad037a 0x8dc2a0459d97ca) (w 0x14ac35645ab8702 0x348c7cd8ae68c03 0x180e16f81bf0bde 0x252c1458a290961)) (q (w 0x1a52258c1c11b1e 0x27442984631980a 0x191603e81928c7f 0x2612325c52b11c1) (w 0xdd4024800d043a 0x1f7c36a88d30326 0x28ea32ec8af1222 0x3e5a333c73d0f7e)))) (q (q (q (w 0xaa4593466d8412 0x14ac09946718a56 0x18c61c986308cf3 0x2b62355c63d12ed) (w 0xf341e5829f054a 0x1b9e29f8c648dbb 0x1bc62908ac513f9 0x274a386c8fd1a59)) (q (w 0x16c1414715833e 0x1c86080832b1916 0x1f62391c19f103d 0x67c4694725851e) (w 0x169a394c81f0a56 0xd0442644c5898a 0x1a3e34782768b4f 0x1cd640c8a9b1029))) (q (q (w 0x192e42187d10c95 0x192c39a812f099d 0x1ab44578747128a 0x1cd60cf88228c97) (w 0x209a22ac52b08a9 0x10b42e647599872 0x1d9e29584c48ebb 0x1afa3cac52b1379)) (q (w 0x178447b47978096 0xb2c45c479f8376 0x1eb61598c708f53 0x19223d9c52b1061) (w 0xe4c3188691092a 0x20c2318c72d0f96 0x1926425887d043e 0x239a3dac38d0371))))))) (q (q (q (q (q (q (w 0xe3436347d397ca 0x1f860c6839906e6 0x234c44e8e7f1e21 0x1ab436b89f90fc2) (w 0x93c3ae47e18a56 0x1f9e029807a8ebb 0x612425c0e91155 0x6bc298488d893a)) (q (w 0x22860aa8384913f 0x228e28781af0a65 0x17dc1448201119d 0x17c6cd48ab846e) (w 0x23360d28b709173 0x30cc5e788bd1689 0x1a14106858d11fe 0x16c010832705ca))) (q (q (w 0x235e11a8ffd0116 0x1a142c983d71ef5 0x3ff47418cee91c3 0x35c46fc48e785ae) (w 0x70455886811e42 0x8d419388e705ae 0x2f1446b48eb8656 0x3b246bc08b11d6)) (q (w 0x2aa47cb820d0566 0x1abc7ec82d71346 0x33343d240ed864e 0x1a142c3800091d7) (w 0x3ccc00048fb864e 0x7045be800091ff 0xb5c48a88ff1207 0x1eae4e387aa921b)))) (q (q (q (w 0x246e357896319b1 0x6c46fc83d900f5 0x246c05680a90d02 0x1ab410b892b0f56) (w 0x16142c4854318ca 0x1a1428f81bb041a 0x1616413852b05ca 0x31942a18f510001)) (q (w 0x37d42c281c10462 0x23ec486851f0036 0xc9c1728fd901da 0x3b5c42840ed85ae) (w 0x214c42d885710aa 0x23ee0d087af0b0b 0x147c07685450ace 0x42419582e5057e))) (q (q (w 0x3b63578fd90052 0x24362c48c370381 0x17ea48dcdcf0d01 0xa6c4e7491f84d2) (w 0x4cc3d885849253 0x252e6268d26927f 0x6e431380b90d95 0x1a341a587af008e)) (q (w 0x68446987a5073e 0x202c0d18b270fb2 0x14ac2df85cb10fa 0x258e2958c1c90fb) (w 0x21f6295887d0c0d 0x25de2fc896d0b09 0x49c4bb829b104d 0x14ac0d087af11a6))))) (q (q (q (q (w 0x25e60cc853492ef 0x14ac302844312ee 0x21f64b1887d1d8a 0x8fa3adc4350eb5) (w 0x217a4b1c0a904ae 0x38c15f885910fa 0x246c07681010016 0x1a142b48fd90212)) (q (w 0x1ac416b832705ca 0xe5c685487d81da 0xa8e28582a2872f 0x246e2858a790d49) (w 0x1f5c4bbc28f164d 0xe2c1bc83b10506 0x228248dc52b1236 0x2d140e0850f0452))) (q (q (w 0x34846fb858d0a5a 0x246c342871907b6 0x21f435883970bf6 0xcac16b82e305ca) (w 0xa408481011bea 0xe5e7ec832701da 0x1a5c67e823113cd 0x163429681c109f2)) (q (w 0x1a1438c83db1bee 0x2bbc0da487d8d02 0x1f5c2178901086a 0xde41d8874713ce) (w 0x176435286ad0716 0x1766295887d0a16 0x21f606b8b13164d 0xcac46780d7104d)))) (q (q (q (w 0x3f641cb83271bea 0x240434388589203 0x16340ac852d0886 0x176434288e10ad2) (w 0xb941cb8a8b0d62 0x6c0808df505ae 0x3f64295832701da 0x1614093848282b3)) (q (w 0x6843d7852b11a6 0x3d44358860d12f2 0xb8c17282bf0d0a 0x3f64193810901c6) (w 0x3b6076815914ea 0x6643eb8cfb1af9 0x99c15b852b11a6 0x49c02a8149017e))) (q (q (w 0xebc1178f5f0d42 0x56600181bb0bc2 0xb5c0ac897b0381 0x56619380ed01c6) (w 0x3a7a1cbc23511cd 0x14dc092860d08ae 0x214a2ecc1990fae 0x17642958d6114ce)) (q (w 0x150c66b858901c6 0x49c6668be88bb3 0x176415b8c87070a 0x37e41ec84a31dee) (w 0x38c3408dcf1e42 0x704117852b0006 0x3d4441386850b12 0xe5c17282d702b2)))))) (q (q (q (q (q (w 0x56619580ed064e 0x17664358cc110cd 0x2084435ccc11039 0x2192410c5d9025e) (w 0x1ebc410881b025e 0x208629581a111a6 0x176631384630bb1 0x3d7c497869b1419)) (q (w 0x148c02f88d709ca 0x3b40a880031866 0x704106868489cb 0x30cc2728b9f04b6) (w 0x3b400182d702a2 0x18ec41044e5864e 0x126c2424627984a 0x1a6c6898d768d37))) (q (q (w 0x139429086810d0a 0xc086832705ca 0x139641382e301da 0x54439085f90c4d) (w 0xb9415f8c330d62 0x8d4272800301c6 0x3b419586ff1a1a 0x2382313c159104e)) (q (w 0x235c4a88283041a 0x56419583270d0a 0x208246bc0ed046a 0x16346868c790332) (w 0x3d7c5538531178a 0xdec1d783b1196e 0x235c07680e3057e 0x1a044dd863b104e)))) (q (q (q (w 0x1a1417282e3020a 0x35f2473c32709ca 0x2fc313820d0332 0x30cc5c0851d0e42) (w 0x1a0434288e70dfe 0x1394413823511ae 0xc9c07680030656 0x1f5c0888a4e817f)) (q (w 0xc9c0768f5f0292 0x1a1410980bc89cb 0x6643eb86810cb6 0xe142208c2c8c4f) (w 0x143c0a486a50306 0xb5c27286271706 0xc9c0cc815901da 0x1b40c7853689cb))) (q (q (w 0x524626818300e6 0x1f5c7b4868080e7 0x6642c6821300e6 0x18943028882831f) (w 0x1cb42de87af0f42 0x33d413385390342 0x116435780a30142 0x14c41ec81250886)) (q (w 0x37e47908f390a6e 0x1f5c08286810c76 0x2384117858300e6 0x1a142b4818f0382) (w 0xb5c17282bf09ca 0x56407680030656 0x1ce19381990a56 0x103a051c23b0af1))))) (q (q (q (q (w 0x14ac475418f824e 0x15e6117826689cb 0x216442f8b131595 0x3b1427388528c4f) (w 0x64440b885f025e 0x205c61d885e89cf 0x139c448873d10b2 0x373c06b80e30c4e)) (q (w 0x56405f84e78d02 0x3b43408f2100e6 0x14ac19382e505ae 0x128c0a487388c4f) (w 0x1a046fc8f210c4e 0x37a313c0ed064e 0x15c0c28183035e 0x208237fc149070a))) (q (q (w 0x1945c98dbb178a 0xb9415f837f0476 0x18ec352807301c6 0x189c351865b0dfe) (w 0x1ce17182d701da 0x1cb43d086070e51 0x1a144e3852b0ad2 0x29ea088c0e30222)) (q (w 0x44408685211b12 0xe1409381510d36 0x196c2de86ff00e6 0xb8c17286a30d4a) (w 0xc9c076800305ae 0x1ce3138159017e 0x4462fd80010d61 0x1a1434b85830146)))) (q (q (q (w 0x1cc28789150d02 0x56407682e50c4e 0x1ce05f8269064e 0x14c220dc41b13cd) (w 0x1cc79181990002 0x189e19382e502b2 0x28ca273c52b09cd 0x189c27386ff8002)) (q (w 0x3c8c16b86811bf2 0xc9c0768159017e 0x442273c07305ca 0x2f142c683db0836) (w 0x3db434086990d0a 0xde41bd84e71ebe 0xb9405f826900e6 0x1ce0ac80ed064e))) (q (q (w 0x1be001806f0155 0x2ae1998f5103dd 0x3f4c05fc3a50fc9 0x1cf4379806f0796) (w 0x1cb43568a63051e 0x1f5c4cf406f8fb2 0x14ac1ad833714d6 0x1cc001897b0156)) (q (w 0x16c1c2838b05ae 0x14ac3ec405b80ba 0xe140a8806e80bb 0x1be15b825b036a) (w 0x3b63eb822f0a56 0x3bfc088c1270b39 0x121c252867b0c32 0x148428f85251b06)))))))) (q (q (q (q (q (w 0x3b429586af13fe 0x3743eb81c100b6 0xb8c19b882714d6 0xc4bd80ab06b6) (w 0x37616b82e500e6 0x2a4076cf4700b9 0x187430d840904ca 0x1f5c19b80030d5e)) (q (w 0x1f5c06e806f06b6 0x16c0e08a6b045e 0xcdc1ad852b104e 0x25ec00180730156) (w 0x147c47d405b85ae 0x2a440f388f90a42 0xafc02d8235072e 0x352202dc07305ca))) (q (q (w 0x2a445588c5903ce 0x1cc16b82e5046a 0xb5c70b833280df 0x384476940ab80e6) (w 0x1cc17280ab064a 0x376295887c8157 0x33b43404397904e 0x1cc1cb81990fae)) (q (w 0x1bc0558e4f064a 0x1f5c06e439780b6 0xccc1ad88271c9e 0x16c03780ab072e) (w 0x8dc7e6405b80e6 0x1abc6e3804080df 0x18cc2698a768157 0x2e9c41240dd9426)))) (q (q (q (w 0x1cf47ad4397909e 0x14ac3eb88270e5a 0x106e0f08b988813 0x2d7a269ce9117b9) (w 0x6c405643fd87fa 0x113e101844e89cf 0x35422cec35b0d09 0x5fa313c1c103b2)) (q (w 0x238c3984721824e 0x13e40aa472991a6 0x1a945f18ff90e73 0x15d611782590aea) (w 0x208640180eb10a1 0x15d243ec0730665 0x19ec4f18c97035e 0x236412c8f970c3e))) (q (q (w 0xb940dd8a730c6a 0x187c33d8c968aeb 0x15d413183af04b6 0xb9431a81bb14e6) (w 0x325c34c861e8aeb 0x18d410483590422 0x1a6451a8d629107 0x2e6457b82070c3e)) (q (w 0x15d457381c11106 0x365c56b860314ea 0x348c56a89ff0c6a 0x27fc29a86b105ca) (w 0xb943588d2315aa 0x180e4f488268aeb 0x220e01580291405 0x226a46bc0231f55))))) (q (q (q (q (w 0x2472470c88f04aa 0x312c42948e38986 0x38c5d781911c3e 0x281c12a844e91cf) (w 0x23ee44d800891d7 0x2882480c52b15fd 0x223c06488e11cc6 0x23ac5f1488f800e)) (q (w 0x23861728331066a 0x32c4c1855b0f85 0x14447833511c2 0x320442847c385ca) (w 0x1b140cf819101e2 0x3f8473580490e12 0x1cf440b88910e1e 0x24641e48243075a))) (q (q (w 0x33e414d838b0382 0x16642d8885911b2 0x15047e180030016 0x260c2ad8827124e) (w 0x1ac42ba83670a56 0xcc410183370386 0x238409382e5066a 0x16c62dc85fa8ab7)) (q (w 0x98c25e8e8d09be 0x288447087c306fa 0xc2c0e081eb1106 0xcd419882030c6a) (w 0x2f542fd44df85ca 0x1ac40f581c109be 0x18d418583350406 0x205a26fc2e50662)))) (q (w 0xebc429885f121e 0x12640a481510b73 0x15d426f80090382 0x80c47086b10f86) (w 0x18ec510845b066a 0xcc42ad86350616 0x4df85ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966303),(9,15975456854976208568334),(14,126455515504777),(24,62126165450784),(26,6752269527285920596103),(32,133605495619799),(45,76171514118675878886400139),(46,3758489632),(51,9335043359741414146080),(52,8966176092743833968815),(55,1062978719843836079),(57,1121499123834839191),(59,72845344589573134576918664),(68,576524531696025650),(72,11678122127),(73,117659959230615),(74,4722888963654446407730),(78,8458366497383761163933457907425306),(79,11438098318468906934310),(81,599234314308446429700265574539),(85,133605629862103),(94,64079857652130375701569672),(95,702640715096104976),(96,116560246309013),(101,133605830647955),(107,16106528815),(110,9003105606939493245142),(118,79168595681312),(129,30790016974870),(133,8486502194534336356552),(135,4026925088),(136,85220741349390),(141,287),(149,224852074258438),(152,138555110080629),(153,3440768),(160,1824007880823758854),(161,132506050601113),(163,120407060603014),(169,8191345281056015605907),(171,119859250954395),(172,9187564019034172579991),(175,66524144861216),(177,120960238985369),(182,517946396499173398),(184,121508115734677),(186,1540297598853333017),(187,9335137998015013953709),(199,10403110944),(200,157232310468630),(201,157232310468622),(202,157232310435854),(203,157231907782670),(205,139104932995255),(208,416),(212,11806492700365230940177),(213,16980582641),(219,911232676960712175905661231149),(220,222104838832168),(227,11806767490319634137144),(228,11437526317883373985814),(235,747804643539490373091471999016),(237,788223404620783751),(241,5111756551216299013700069774164103),(246,71939609680754869359984774),(248,71939572589096243238879400),(252,891425031574052344718489616454),(258,136351656050720),(266,62870636653085369849553041),(273,17531121683048928624328710),(277,792337845949288195908287332368),(286,76473450479738993033724076),(288,596759038655833440422230089894),(323,8781442908838572441643),(329,13577884632466953601071),(331,9664602161),(334,1360149213027319825),(337,139101979762861),(341,33851841631294956146851856),(342,157236001456153),(352,38690238179429178918953002),(361,282266651374322594358569009170),(362,34456525915544701768908806),(364,828762948898070675),(381,36272091640024608841080881),(382,563013732679901244),(384,8966135555948537143477),(385,7932924208295196278922),(406,828762946816860199),(424,36269877760486248263516184),(438,91276150149420264703877134),(443,102815948431406),(459,86447494099214436525146126),(460,213858702778378),(461,70370489212950),(467,37478951172067865624117276),(475,851282596235452572),(477,138551150198940),(478,14966800409),(489,1121498024322457626),(495,428),(500,10200997911),(505,71937986160098154736992398),(506,2147696662),(510,36271648864106050285371436),(516,9298239972728164778040),(519,10133700634),(521,130873119857278283789303833),(522,63779392733266),(525,8966158054153451397289),(543,8965964399368870363290),(546,343),(547,1932092074401251350),(550,176473763954710),(551,842274846687944858),(554,26391433445390),(562,1085494517749383337),(575,73148498588877949735952584),(577,599233709365912283561411625098),(580,995394484165582994),(583,921139219441970303187357696050),(587,10183021592041931055122),(588,1094478076094898315),(598,604188189569231917139658973359),(599,131953543487662),(600,328071750991315124192989145659971424608428),(601,1121523862779265176),(610,576519582752784426),(611,8633918495294235951155),(612,1067482316853862573),(613,72540271813602438440763414),(614,1558296054712647706),(615,1558296054712582170),(616,1558295504352788506),(617,1121529914053157037),(622,12683968544),(623,8966117521756737880214),(624,11437526317883374059567),(626,79167991578646),(627,7674638254518985408648),(639,8191340768109532520602),(641,463901001410535438),(648,1089987120515678387),(649,37480832969660159670714408),(650,8191322758107861770392),(651,8966171584196203208917),(652,96722736381154323641860128),(653,918831641232777354),(654,139103120334993),(661,129),(663,73148793777319922036564137),(680,891425031574052344718489354278),(681,4685689757393953524968308997357594),(684,34456636623030742931537938),(685,8966140058996596727958),(686,931042139757982528365619109949),(688,72846304045474636931391657),(698,1094507215501877431),(700,71333560175304735051579531),(703,9335137999664617070768),(706,111834567592453645356679218),(711,59822521210098784730594229708680224808),(712,76473450263543670596026540),(717,8458081755156015649691427482067026),(718,136904768413849),(723,1116994966062047287),(724,9187577560622870315190),(725,8486524694388450672815),(728,594283460882603661008343253162),(732,65893430880525400776015954),(742,33853944816841031007174696),(743,37480722275684918531293224),(746,596759038692839543301761269936),(748,7505090787060335931266263843266610),(750,8781708637711678005421),(753,9187564047073665196177),(754,8966158071747718054092),(757,5111781311226268831380319266767016),(768,432),(769,783696707933356049),(775,75264561580639609889218736),(777,130307833077937),(787,589330187723301519778324537516),(792,921066079466777105720622407732),(799,122060489162912),(802,157239759601690),(804,599233708037336827705537454118),(805,65893320060424626763284536),(806,162181455118376),(814,2596413366571885129873384928395282),(817,9335169527061702738093),(819,1020135438933372122259253362713),(822,101716906614955),(824,62126433763345),(828,420),(833,8486322008206566809616),(835,576522881690370096),(839,576487143736918030),(841,8458366497383761163934009743867930),(845,1103514964244193426),(852,4722884455657577693222),(853,4722929499351238410332),(854,3539072),(863,213856219643910),(864,5111783787106347402141422176354478),(865,216055242899462),(866,218254266155014),(867,213308745809960),(868,34456525915544702910005266),(869,222652312666118),(870,224851335921670),(871,224853617901608),(872,3449143),(873,37783101309046964621672465),(874,3514655),(875,3547451),(876,16174997679),(877,2269453),(878,117277610995353480843231249),(879,1697181528371671154694),(881,14698152093),(883,73450914551757489952866442),(884,4868293340527363209823885051658376),(887,2482463),(888,126458267304136),(889,3547423),(890,216057524879400),(891,563012083009732650),(892,220455571390504),(893,61479310120983581885907971940762877992),(894,3187015),(895,16107872413),(896,120960977617050),(899,3186987),(902,9335151511563211866283),(903,3383599),(904,75264524642109967161540760),(905,999917328870809801),(906,1441222253462618141),(907,954879131560116373),(908,1139547611030405333),(909,3186995),(911,11806461172968749006865),(912,8117288054694178029595),(913,131951865233441),(914,97315369451552),(915,64078972100324597892792456),(916,55617339787097661344317466),(917,3547447),(918,3383424),(919,2629947),(920,576493741612089370),(921,138554572284025),(922,136349911810081),(923,128108541304966),(924,9335047882586992033930),(925,136355885244595),(927,16175128791),(930,1292603465557999648),(931,3547457),(932,122060220809351),(933,28110587807869520008265734),(934,218258695880776),(935,9298276039463033012434),(936,224306009833544),(937,3318099),(940,1058448728715903022),(941,111611974221965),(942,33853944816850376856051752),(944,3187027),(945,1441220604195176496),(946,3383639),(947,58830449360938),(948,3514711),(950,1562819443200229408),(951,3394610782212584636438),(952,54105149440898290397438034),(953,3514715),(955,8191345281055344517259),(956,1288077325875019802),(957,1824024375511933004),(958,222108463186019),(960,1558331241366511698),(961,3449191),(962,1277985),(963,4722636725237714173966),(968,10470162465),(969,3416427),(970,481918149437308975),(971,1751941487941246982),(974,492749472607348385689250130003689879191592),(975,76473708761184222754242733),(977,981886981938348054),(978,70370891841550),(979,563012083009585200),(980,4722884429266077171738),(981,1360219038525284394),(982,1085494515534741673),(983,3416435),(984,3449203),(985,26391433527334),(986,1819487788522111016),(990,1558296054712647739),(992,3449209),(993,1094506113641406611),(995,5111781311226268831380321414512840),(996,102266997989527),(998,563016481593032760),(999,68723436552224),(1000,119857237147681),(1001,576510784042172430),(1002,8228076619823022727337),(1003,10470228001),(1004,70372502667296),(1005,1288061931168702486),(1006,3473536),(1007,3506304),(1008,146093548989188213653976989702),(1011,918828892453724301),(1023,136351656902713),(1026,117659959230487),(1040,14362542103),(1044,131953073455153),(1045,9150639005139001606187),(1048,576487143736950822),(1056,963872585039691799),(1061,4722776342875020197913),(1077,916146356987535491015058538524),(1082,5111781311528574055189794104475704),(1086,9187320823005027131558),(1092,9150639029324163661929),(1094,66498779342142890883367052),(1096,3383583),(1097,2629919),(1098,73450877460084016599351430),(1099,74962293209729256948105416),(1100,1288079525166710806),(1101,103366643605651),(1102,576491542320398358),(1103,122060555919513),(1104,65893393987035604089716874),(1105,1139532765475348633),(1106,1094503917638443206),(1107,13872496542763753201752),(1108,1035947773545725979),(1109,1058448728514699406),(1110,4612231017761558331496),(1111,3408000),(1112,576527279736946744),(1113,11437499272096421175318),(1114,13872528070710125060121),(1115,3099395317540793450536),(1116,119860794843279),(1117,3481959),(1118,131955691233424),(1119,842270998598467723),(1120,100617260703894),(1121,544999334170386520),(1122,100617260548153),(1123,74962256325246109491986630),(1124,8966117539901095993546),(1125,2547999),(1126,157233317068817),(1127,1058448728514674830),(1128,11142297321521979711530),(1129,70370891874326),(1130,828762948495417479),(1131,1094477526070321287),(1132,1094478076094898346),(1133,1441214006924009504),(1134,68723436568618),(1135,1080949679992578107),(1136,1094477526070411414),(1137,36574286079813789839261721),(1138,1040453574142926983),(1139,8215084064629950771907975916552198),(1140,11142315338119512449038),(1142,1094477525801844870),(1143,1396182408629731366),(1144,2353044268041280957057245622231069),(1145,1135043461982617785),(1146,999917328803635350),(1147,74962293218737005958398120),(1148,1085496714558021771),(1149,846779544417419398),(1150,139104596893867),(1151,1139533316036714669),(1152,157783945576480),(1153,1139547609889145004),(1154,9335137999664885547210),(1155,576524531696156754),(1156,136905574195401),(1157,1139513522008596634),(1158,75264524660128214834176180),(1160,3416379),(1161,102814874558598),(1162,16980353224),(1163,3481903),(1166,4464634531777025081376),(1167,1080995317913796655),(1168,1121529914053157045),(1169,2066283055127843782678),(1170,2596457950851484363688857282224150),(1172,13577366650333239574575),(1173,3547439),(1174,1040432131183337622),(1176,3416445),(1177,213310893555784),(1178,589316285113278448538689577094),(1179,139104933011640),(1180,103366643826827),(1181,842269349062525062),(1182,120410953146515),(1183,73148646198859336564867122),(1184,1139547611231699122),(1185,1094504467595583658),(1186,3416411),(1187,1139547611097448632),(1188,139104933011688),(1189,122059213742225),(1190,76171477315281164759916679),(1191,562999985160183840),(1192,1040432130981970062),(1193,8929260079443331440723),(1194,138548934582331),(1195,1035930179346415677),(1196,13208413754460270542886),(1197,576493191117930525),(1198,1035930179346415643),(1199,842274297670213779),(1200,3481969),(1201,4746598883509989897574609851596936),(1202,94905289007702009469853725),(1203,11806492698715896414225),(1204,76171219038350535755694252),(1205,623994626362167563072124059817),(1206,8634076146023963771018),(1207,4722830383870988599310),(1208,1288059731944095769),(1209,9187573055373639852232),(1210,8486484158686758821927),(1211,97315369484320),(1214,4722911480553876947000),(1215,102816753819802),(1216,10552519480646496944142),(1217,16040878255),(1218,1918659564040838266886),(1219,32340684347767820887670790),(1220,11142315338119445266446),(1221,1117021357562339383),(1222,13651153631026661179442),(1224,1121514516997619865),(1225,136349642858551),(1226,4611951757196500664346),(1227,9187577560622601748679),(1228,13208332681418425950255),(1229,9335169527061367455956),(1230,1071985919098314891),(1231,70372771168288),(1232,1071985919098216587),(1234,1139543212648317098),(1235,8965964399369407144070),(1236,6899906536868590977174),(1237,1139544862318485724),(1238,8191322758108935299219),(1239,8191345281055680061587),(1240,139104060407989),(1241,1071960626908471438),(1242,11585073225236054728730),(1243,1288055334098911249),(1244,139104060145781),(1246,4722848401019082522671),(1247,1085497268072218825),(1248,1099011915781652655),(1249,138546586230899),(1251,131951059410991),(1252,14020088508102268911676),(1253,563016481593065532),(1254,601692661014597148005957599258),(1256,14832853192),(1257,11806492700365767835677),(1258,9335110971468977643707),(1259,563012079788089376),(1261,74962293218737005958660296),(1262,4462655056206179551408873255616652),(1263,576493741612023834),(1264,100615380688935),(1265,136351858401432),(1267,1090000867967975594),(1268,576493740806553617),(1269,1135044011537268948),(1270,113643749955257344492765209),(1271,16710967353),(1272,15772401710),(1273,1121530463741853896),(1274,12765664863547799822362),(1275,8486326530506415587462),(1277,1135043461982617789),(1278,14765711568),(1279,16174973137),(1280,576491541783298065),(1281,1094477526070509718),(1282,14899847328),(1283,1094477526070542490),(1285,103916399558813),(1287,1094496769940316310),(1288,76171292834334579537576138),(1289,133605831188693),(1290,544997681010171936),(1291,139104597270716),(1292,16712106153),(1293,819734300642893839),(1294,851278746333962378),(1295,1288077324331466777),(1296,1094498968359362743),(1298,62126433886240),(1299,4722884429816101527578),(1301,1099011915513651410),(1302,8634076146574324023500),(1303,4722929496602325114972),(1304,122059280818321),(1308,1121528813870252208),(1310,1040455773166362759),(1312,10552519497144875737120),(1313,85772108693537),(1314,515043509127709532471063355532),(1315,8043483048051938164750),(1317,1135044011537080521),(1318,1099011914909311159),(1319,1179681),(1320,10552519497145680920598),(1321,837755301188075542),(1322,1396217593001820182),(1323,8966176068551893532811),(1324,837765199746654355),(1325,1085494518957400233),(1326,1288131758478589974),(1327,1288149352677900310),(1328,71939757254709658328088714),(1329,576491541783379985),(1330,100616656593031),(1331,702631916721143830),(1332,1035949974516023496),(1334,1396163716999209010),(1335,62870636635062723996123271),(1336,138548935098401),(1337,8486331036855090659496),(1338,16175161566),(1339,9003105606939157643476),(1340,15906619597),(1342,13208413754460270772294),(1343,824256049930616982),(1344,116010826260627),(1345,1121527164602957993),(1346,777498282214116557287411892239),(1347,1121529913046130869),(1348,8043744298621432561863),(1349,15772475614),(1350,8966176093294126874824),(1353,1139544860841803964),(1355,1139547611231781084),(1358,8670969634171383144587),(1359,1139544312226996437),(1360,8781713157805590659276),(1361,9335147007963584700620),(1362,139104530301141),(1365,139104597409992),(1366,851278747542053002),(1367,1121528814205984976),(1370,828762948696744074),(1372,36573880323514957748928556),(1374,8634076146574324023435),(1375,9298001285247925452954),(1379,109413756493959),(1382,172627285393437),(1383,36573289955642605348159528),(1384,8892402596457726746766),(1385,10551947485560401297437),(1386,133605831123122),(1387,16175128798),(1389,9335151511563212128460),(1390,15090724729618744590346),(1391,224858516987944),(1392,1121529914053157077),(1395,8633923006042299809964),(1396,3911169165215450349574),(1397,1085489570752209041),(1398,8929066404873044705419),(1400,2147663886),(1402,1288079527045734425),(1404,999917328266616967),(1405,133605361377485),(1406,126458267320520),(1409,32038452888361113923944458),(1410,8966180598543021744346),(1411,11806492730052850417711),(1413,9335174031207596236972),(1414,1666466560019808338),(1415,544755279439118145865691332752),(1416,76473450493254742402875596),(1417,16912711741),(1418,1071953477867257895),(1420,96723215973969597569564704),(1421,37783101318056363772248104),(1422,1666430276203339874),(1423,3763460089243790032902),(1424,76473745650166570851860680),(1425,12618090910408099020822),(1427,70372771102752),(1429,114857139918467956908458041),(1430,1139547611231822045),(1432,1558314196654506013),(1433,1139543212648267957),(1434,103366642786331),(1435,544757697290793403921059741836),(1436,114852675792886373922201692),(1437,8929224050653896802502),(1438,1085494518957662409),(1439,1666456664482406450),(1440,12766281925974237085811),(1442,9187568541876931240120),(1443,1085498367919333552),(1444,1819522973028483112),(1445,8486502194534135013576),(1446,76171477315286115515269330),(1447,1121529913046163637),(1448,1094504467595583690),(1449,10552375365460568571926),(1450,999917328065290393),(1451,1139544311555612853),(1452,15906463915),(1453,1085496717980950733),(1454,1630361895557636173),(1456,891425033308082321392344514600),(1458,8670969634721742938251),(1459,72846303851798961763590289),(1460,64987585052536518210691208),(1461,1071983720075436198),(1463,74962367014719950362837190),(1465,1089975025887764626),(1466,8929066404872709161106),(1468,76473450479736795956920521),(1469,1396214296614469687),(1471,413),(1473,1058449279075721355),(1474,11806479223655571611689),(1477,8929224050653896777929),(1478,8929264585249767743689),(1479,9298244509318174605513),(1480,96722588789161495926112288),(1481,130304208887976),(1482,599233709365916789913845137612),(1484,1094477526137757862),(1485,71939646596776408078729384),(1486,8929061901822569136274),(1488,72544146395566073649102998),(1489,1135044011537268957),(1490,1135044011537342665),(1491,1288061931168702478),(1492,11806492736649853075488),(1493,1085463729074946190),(1494,1441220604195110944),(1495,117657945956491),(1496,4026990624),(1497,1139539913106481325),(1498,1139547609687875765),(1499,8929070911221921120426),(1500,6125540257300004097690147737665578),(1501,13208990287230585585702),(1502,9335137999663073304749),(1503,842273747780214938),(1505,136904768413865),(1506,136904701305001),(1508,1139547611097522345),(1509,797232803033186448),(1510,14430085323),(1511,76171514204273412018962632),(1512,1089990971021230278),(1513,136905506611381),(1514,8966176069101918019757),(1516,8043618171438552580118),(1517,139104597278893),(1518,1121528813870252205),(1519,1067475172176052429),(1520,157240564826126),(1521,1094478076094898330),(1522,2351232),(1524,70370489188366),(1525,73450729886136926427529384),(1527,8892389112049942503569),(1528,136905573933257),(1529,9335174027361318961352),(1530,134702725243034),(1532,2629760),(1533,224857711607857),(1534,13208413748962376736809),(1535,1288077325875019790),(1537,70372771168304),(1539,1121529913046376658),(1540,8892402627796627038377),(1541,10551947485560669921312),(1542,1094477525197996179),(1543,17531416866987303042629638),(1544,623996742129862806263517577364),(1546,9335169527061703000269),(1547,136904701190297),(1548,626472622208523650349258932396),(1549,12618090910408166268950),(1551,175925887434784),(1553,139104932520117),(1558,1080994218401956011),(1559,4722848400468722704410),(1560,32038674276311596202786826),(1562,120960238952593),(1563,1085496717980688557),(1564,1058448728716075162),(1566,1094503917571096746),(1567,589315982808027556989122175115),(1568,1071953480081825807),(1569,62476251402708055010567876863376916520),(1570,1441220608355901472),(1571,14020966716625668972576),(1572,213308745850927),(1573,222657211752454),(1574,14832697501),(1575,122059750965405),(1576,11806492700365566509081),(1577,222104838873135),(1579,102816485294234),(1582,70730351788215666627207306),(1583,139102986346675),(1584,71939720181062681064751242),(1585,8781695141208057569449),(1586,8670987650769452613770),(1587,1094478076094660755),(1588,8117414157133615882380),(1589,70427603630808318149271692),(1590,139102986313901),(1591,128106460790951),(1593,103366643761299),(1594,6899911046515867697290),(1595,1288079523354746894),(1596,9335052420824927109274),(1597,136904768422005),(1598,1103514961828012178),(1601,9150670557827942441133),(1602,5111635216467800335646038409986182),(1603,1135011021960126620),(1604,1094477526070108243),(1606,8966135548799832473746),(1607,1094498968963571890),(1608,1094498968963571893),(1609,5111756550611651460795689235464346),(1610,73450582456316567458594962),(1611,9298276039463032750258),(1612,1040432681274695830),(1613,1135039063399309484),(1614,765696606766293043),(1615,4722884447410435317786),(1616,9335115480016877248700),(1617,31131758528153741401669642),(1620,164380478373928),(1622,9150620988537844391975),(1623,11437499272096421175334),(1624,9335137998014074421417),(1625,6369444173129812637842476311650351),(1626,12765664862997775466522),(1628,69521167570066619963170950),(1629,73146875099735434166681735),(1630,1071983720074961031),(1631,8634058074443668545626),(1634,1139543212648104124),(1636,139104932954293),(1637,1071985919098724522),(1638,9664061455),(1639,7674696810111240904840),(1641,12483526683),(1642,1080966175620202523),(1643,1085496717980573866),(1644,8781713157805590659281),(1645,1121528814205919401),(1646,164378196393990),(1648,55012618834602977764950150),(1650,9150638968851158327395),(1651,626472621950030514498521211030),(1652,9335169527061367193780),(1655,1085464278964977830),(1656,102816283992218),(1657,136351858450599),(1658,8781690634858845749382),(1659,8966189605742276296870),(1662,121510666264714),(1663,76473487157030168680571050),(1664,995415378779332754),(1665,9335169526511208620205),(1666,76473745650164370754699433),(1667,1139539913509036205),(1668,8781492448434943377550),(1670,15772401839),(1671,9335146978823103701131),(1672,1085498367650988208),(1673,15503966383),(1674,1139543212648005808),(1675,55919534564749182701256838),(1676,968374537145409671),(1677,8670987648018593210506),(1678,14315231909132372639788),(1679,134702456807590),(1680,626470808524565250188259262668),(1682,73147502307052189104947339),(1684,1139547611231781052),(1685,8486321992267675230262),(1686,9335151511563211866284),(1688,139103120367761),(1689,623994626140594960057253593254),(1691,122609775304850),(1692,9187577553475172229330),(1694,9187577559522486182098),(1695,14228791441),(1696,1071953480082710663),(1697,1004399485672153223),(1699,1085496717980590253),(1701,139104395968672),(1703,1067475718978773158),(1704,71939720181063231424790694),(1705,13577348635934797389872),(1706,13577348635934797389871),(1707,1135039612953878729),(1708,14430027926),(1709,9187564045973885362352),(1711,1121528814205984944),(1712,1053963273782313164),(1713,132506051117268),(1716,119860459298963),(1717,8043744303020015943879),(1718,56221839824645732097507474),(1719,1121524415823773900),(1723,1049465171914449106),(1727,7932928706946014584967),(1728,626464157735231702525732356240),(1729,132505177284623),(1730,1071984816164249742),(1731,76171514199768713148104873),(1732,9187478466036227449016),(1733,102816485187731),(1736,1121531011081502901),(1737,6789217058629136621704),(1738,1139545409590984885),(1739,16175055023),(1740,13208386729564038815782),(1741,119860794843274),(1742,599232499111769452597506064552),(1743,599232500440088165882096926854),(1744,74962293209700666021634215),(1746,74962256325246109491724454),(1747,9298276032309361516649),(1748,1080985970655518864),(1749,14462490573459618586630),(1750,1103480874954039442),(1751,9003105614086855344295),(1752,76171182144862937689718954),(1753,74962440810696296556298390),(1754,981870491076845706),(1755,8892389086209204658342),(1756,114910240563337),(1757,120960977551514),(1758,968375087236792473),(1759,72846562340433964538658987),(1761,1139543211641249949),(1762,623996742166819330510323900585),(1763,15973703895),(1764,139104060399804),(1766,842273747646120104),(1767,1135041812513841332),(1768,9150404784419448447030),(1772,7626800101776549144912080545464376),(1774,1099011914909573335),(1775,133605361377415),(1776,8191345281055143190685),(1777,6899906535768945041562),(1779,1094477526137757831),(1780,6899911046515666509959),(1781,515036255019335474890482483336),(1783,103367622207080622914215958),(1784,5132063722038993922395282962063532),(1785,8892389092256384262289),(1786,101167351849095),(1787,136903225057464),(1789,8781492450084345192587),(1793,1058470170803429546),(1795,626472622208496603462190375085),(1796,16322417233370934451429382),(1797,999919527893614667),(1798,968375087236792467),(1799,1040432681274720431),(1801,601709892007997355495731306649),(1805,76171366630310925731004551),(1806,1139513522210095258),(1809,846779546028318867),(1810,126456051392551),(1811,119857236893723),(1813,75264524642109965081100456),(1815,1085495069049110694),(1816,133605361377430),(1818,1094495120404390089),(1819,1121498023584923801),(1820,1396163716999208998),(1821,6125438744705404038538038238920710),(1822,11806492730052850343968),(1823,1441222253529718809),(1824,11437247068317056942099),(1825,138554573168781),(1826,1819518574713471015),(1827,118207768879242),(1832,1080965627274182828),(1835,837769598330101899),(1836,126454038577185),(1837,1121498024121827481),(1838,136901614207129),(1842,56825417187140971892138077),(1844,1058470171944280203),(1845,747805852612901954708832616486),(1846,98967926202513),(1847,1040432681274515591),(1848,10847144907794660253719),(1850,63145794043468081231188187460934246448),(1853,1914089222441812010),(1854,8523413698179507732623),(1855,213858971246598),(1856,1085498367919128721),(1858,132503232192687),(1861,122056529387665),(1862,8966135553199758000274),(1863,1396207697397170198),(1864,1121529914053157073),(1865,1071953480082833423),(1866,792729753094307879),(1867,122060019073169),(1869,139100905865373),(1870,9335137998015349260457),(1871,72846562074686396581355654),(1872,1085498367919423664),(1873,76473450493247045351481520),(1874,1085464278963937319),(1876,120960507445393),(1878,1139547611231649980),(1880,13872496542763753201720),(1882,767614100285683728870908674075),(1883,136189122091238943172161781766),(1884,16624648692778191305195530),(1885,2176950012070290743302),(1886,222654258888719),(1887,11142099159290017587238),(1888,950361788171845811),(1889,1085497268340654256),(1891,139104060145821),(1893,73451025250240728497700998),(1894,8781713157803979694253),(1895,1071985917487882413),(1897,623997044361407791257462661287),(1900,9335137999664952344752),(1901,8043627195683594010770),(1903,9335174029561348661427),(1905,1010267275345448851108805279782),(1906,7261399777570449922909246547361830),(1907,103916131229862),(1908,234214121812410383),(1909,1085495617529675945),(1910,8929061902373466005673),(1912,101167352037399),(1913,122060555886737),(1914,1116992773615460380),(1919,130304678666394),(1920,1071953479478657070),(1921,130845172359183),(1923,11806492734449621663761),(1927,842267148361449518),(1929,9187573052623585460403),(1930,136902688047273),(1931,74962367014719950362878150),(1932,1121528813870096557),(1934,1824007880018452495),(1935,16643465271),(1940,76473745663672971553325268),(1946,1116992772810154000),(1947,792356585258722914493660520480),(1950,1080983767806246939),(1952,16712007737),(1958,10469482555),(1960,136905372786872),(1962,767539751347786437475766157322),(1964,119857237680263),(1967,9334894775043940892811),(1968,120409073868934),(1970,134702188298408),(1973,119859250946183),(1974,139104932765880),(1975,136905372278937),(1976,824251651280019606),(1980,1053939631262097546),(1983,1116994424628740273),(1984,122056328028305),(1985,136905506594969),(1986,851283145454321821),(1987,851283145454321692),(1988,16644489273),(1990,1139540462795194525),(1991,111829881506892948957519927),(1993,5111711970866114490478215791067284),(1994,71335294344913888814252206),(1995,98967926169768),(1996,108203104088588605979025455),(1998,12214525975),(1999,8855491099955487432747),(2000,10552375365464662663200),(2002,138554573144173),(2004,465519862336850895076083253388),(2007,1135026965348057115),(2009,9298212923639857995875),(2010,9298212957725321977899),(2012,8781708649256550097035),(2013,14631256091),(2016,981886983817609243),(2021,73148720008353628869181578),(2023,12618117945200271351833),(2026,623994324130726197704858771626),(2027,8486484144393913065499),(2028,842273747645841542),(2029,74962256293718160435437736),(2032,1360149213027319846),(2033,8929174493463661822102),(2034,6936818045460759527558),(2038,56825306493165181198278796),(2039,9335052420824926757018),(2045,626472622208528154501192302766),(2047,76473450479738993235148974),(2048,7416487435122425118868),(2051,1245217),(2053,71937986182618902122774670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563650 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7044898f610b71 0x137c13f81e511b2 0x18d422d863b0616 0x2384101855b1442) (w 0x1ac417283350662 0x3d8419b8de689bf 0x27439e8853038e 0x67c0c886eb1122)) (q (w 0xe2c295881710be 0xb941d68abf024e 0x27607181bf075e 0x3b9c4e08daf03dd) (w 0x220e3c1bd061e 0x14743f641ef8f86 0x3a344c1882713d2 0x7bc0a48151077e))) (q (q (w 0x38c3e1852b021a 0x71c26f809d0716 0x209a0f7c2e50d62 0x132e29589830996) (w 0x18d434c8d0f0b61 0x18c1df87d70996 0x2741c580e30292 0xb9435881c70aea)) (q (w 0x7bc082837d024e 0x1ac43e1800909be 0x295c11a85fa83df 0x1f0c0f78a070012) (w 0x75a0f7c6b10aea 0x281c10b88e70e0a 0x1e1c0c88087024e 0x1cf40d188910e1e)))) (q (q (q (w 0xcdc1ab83c91006 0xa6c0f981e11732 0x209c42c81c10012 0x71c0f785470bf2) (w 0x1f0c172852b0626 0x137c04e838b01c6 0x5d20e3c5750d62 0x130c3b2891d1912)) (q (w 0x68c1e4885d0e7a 0x200c428829b06b2 0xcdc29588590382 0x21720ebcde7104e) (w 0x18ec1ac81a311c6 0x27040e0880310a2 0x42419b830703ae 0x2740e38de70202))) (q (q (w 0x1ac42ba82e50716 0xe6c401409d89be 0x2f8c09380e30a56 0x27424c88fb0202) (w 0x1d14156409d89be 0x75e0d387d8838f 0x34420f7c1bf19fd 0x7bc2f4439b9dd6)) (q (w 0x196c54944cb985a 0x21f419744df87ae 0xf5c2358c788ab7 0x16c657c83da8aeb) (w 0x16e60ef83590ab5 0x232234cc29b1f3d 0x193c319470f8a46 0x54e29181528e8b))))) (q (q (q (q (w 0x2a8a055c0ab01b9 0xd4c16c40dd87b2 0x1d960028cb885b3 0x2ea23c3c5011829) (w 0x1af471e46b78d6e 0x220e15c8b6690fb 0x3172447c5f918c5 0x1aec78348c9800e)) (q (w 0x1326264806e8d77 0x2d2a471c3d712e5 0x1acc49248e787ae 0x23ee0318d2491d7) (w 0x15fa487c5210a69 0x6fc2c8457f8be2 0x132e26585e68b23 0x9022f3c6b5145d))) (q (q (w 0x1af45c842418be6 0x158615985608d6b 0x28a35ec5f71925 0x1ccc43a40a39706) (w 0x192e295864a8e67 0x15d243ac52b0799 0x1ae44be45758a46 0x24662f78b108d73)) (q (w 0x1b02355c6b30d55 0x147c69046b38be2 0x1af611b86bc8d83 0x1cca0d6c1ad0429) (w 0x54445f42158cd6 0x22fe28f8d628e67 0x3a4a48dcf031c71 0x764413491d851e)))) (q (q (q (w 0x249614185fa83b3 0x186a493c23118c9 0x27fa497c6af0a52 0x25ce30d86810ca2) (w 0x297a4bcc26304b6 0x25e46ce497b8daa 0x25e678c81bb037e 0x2434290851f127d)) (q (w 0x25e45f585430d62 0x29cc15f81bf0a56 0x313a486cf190376 0x2d145f583bb0b0e) (w 0x18343578f190376 0x36722c3c685121a 0x6fc2c383af126e 0x25ca2c3cf190376))) (q (q (w 0x96c13185870be6 0x257c3eb8af08c1b 0x1f467781e50012 0x293c3d2490d81c6) (w 0x37ec486493f8a56 0x282c12a8bab02b2 0x161c2f9825b0376 0x365c02d8c7482b3)) (q (w 0x161c1d781590662 0x186c22b808e80b7 0x7945d5826304b6 0x161c2f9825519de) (w 0x6fc177800704b6 0x16e306833100b6 0x38c03e8457127d 0x9545d5861b00b6)))))) (q (q (q (q (q (w 0x98c12d85870be6 0x1ebc2ec895280b7 0x147c35841598112 0x69435b45878bde) (w 0x3ac42088110fc6 0x2aac5fc8851127e 0xf5c29584571b06 0x1f2431b45d99d86)) (q (w 0xcdc2ec846d0976 0xc1f886190cf6 0x17bc2db8ec31b36 0x6644cf44bb87ae) (w 0x34f4085849d02fe 0x3e541dd89f7021a 0x12ec2a182ef1ffe 0x9841c581bf0a56))) (q (q (w 0x19ec1eb835b066e 0xc134805b0c32 0x161c6cd8063000e 0x17bc2db825b1d86) (w 0x42e78c825504c6 0x42c5038543186d 0x17bc2db8d9b00c6 0x96c7618f1904aa)) (q (w 0x2eac413858704c6 0x16dc76185871172 0x98c12a825b0bde 0x42e328899680c7) (w 0x43641f811b1301 0x5fe68d89a11155 0x351c0e08581111d 0x1b9c72b8c968777)))) (q (q (q (w 0x3f6c11684c91a0e 0xeee29f83bb0382 0x186c25dcd9b0b6d 0x175c11688f9055e) (w 0x16de2f68aa08b0f 0x17660cc81810fad 0x1abc632899d0709 0x55c02a81868c1b)) (q (w 0x3e4c0c047c982b6 0x20041a7884c911f 0x8b611686e69173 0x16ca373c955107d) (w 0x10d63578441086a 0x64a220c5b90381 0x56a486c9811f82 0xba431c493f933a))) (q (q (w 0x80453f495388f6 0x214c4a7885e92ab 0x1c0474973907e 0x333422a4979800a) (w 0x200c07488d292fb 0xb524c0c52b105e 0xc8c19082d585e6 0x25ee4bd83de931f)) (q (w 0x22122d3c5a71059 0xf2a4cbc8390682 0x98c54b49a38716 0xd0435b49bb9d5a) (w 0x20fc4258802938b 0x212e2958853105e 0x1abc30d820d0c2d 0x1f263e481808c2f))))) (q (q (q (q (w 0x16ea4e7c6fd0f11 0x1ea22d9c5b31726 0xafc49647a98a56 0x188429c85430c52) (w 0xb6446a800893b3 0x3e441a48d586a6 0x27a62fb882693cb 0x194e3298a870b51)) (q (w 0x93c36349f78b66 0xf2c0fd8695188e 0x91458149f9879a 0xdcc1b8804d1413) (w 0x126411f88d8941b 0xec46f389a69447 0x1f5615987d49453 0x252a517c3b10fad))) (q (q (w 0xe6a4a5c90f08a6 0x115c03b8c350a12 0x111460d40778072 0x28ce49881a0888b) (w 0x14da51ac35b0d01 0x141c6b74a379bee 0x28fe6368a3b8a16 0x14ac23189b9120d)) (q (w 0x21124dcc25b04be 0x327c0938fd7070a 0x96c4dc853b0a56 0x13e428784eb04a6) (w 0x211a4dcca3f18da 0x29260938135070a 0x292452bc52b193d 0x143c12989b9103a)))) (q (q (q (w 0x26e663684eb04b6 0x256e40c87d112b5 0x1a845db867b0ab5 0x15340e1895b1086) (w 0xa3c29587dd1176 0x34a42b48253037e 0x14ec287825b04be 0x26e44338a3f10ca)) (q (w 0x1f724adcc6d09f2 0x34a442d49b98a56 0x292612d825f147f 0x2f44428495b92b6) (w 0x141c48a840312b6 0x13e412d825f1a52 0x118c478495b98da 0x214c41f8817105e))) (q (q (w 0x29ae45d89b891e3 0x367442888f110b5 0x32847e58b3b0146 0x160c20185431a0e) (w 0x1a8431d867b122a 0x94c0dd81bf12b6 0x142c283850f09d6 0x13e412d825f1a52)) (q (w 0xcdc60148f198da 0xe44478828f0d0a 0xb2c044495b8a56 0x256c40c881308c6) (w 0x18ec63684f90a1e 0x256e29588f10cfa 0x1ff43eb80eb0edd 0x143c275881908c6))))))) (q (q (q (q (q (q (w 0x256c2ce8c6d09f2 0x4d464f476f91e2 0x75c4034a7389d6 0x1a1419b876f14e6) (w 0xa3c295895b0b3a 0x31b427c8a4911e2 0x49c29581c683af 0x210c4038385034e)) (q (w 0x31b427c8253051e 0x1a1419b859d04b6 0x1db426641c791e2 0x118c3eb812f099b) (w 0x143c275828f038e 0xcdc295859d18da 0x1dc20e3c8f10d0a 0x20641c2838108c6))) (q (q (w 0x13ac12981c7102a 0x19f431d84f90a1e 0x71e12d8c6d11e2 0x13322cec1ef1029) (w 0xa3c275812f033e 0x97c694859d08c6 0x96c1298c6d0a1e 0x23c47a0852b038e)) (q (w 0x13340f78842899b 0x94c52481d7038e 0x13e412d825f1a52 0x1720e3c85118da) (w 0x100419b85350332 0x148459d8685122a 0xa3c69488f1038e 0x13e4283825b04be)))) (q (q (q (w 0x35476d41c798da 0x75e05e81250182 0x1f9a266c51f10a5 0x3a0405680af0bc2) (w 0x48c184811c8b3b 0x1dbe44d8eda8edb 0x1abc04c859d0001 0x149c292850b0a1e)) (q (w 0x16760cf83ce8133 0x264057828f102e 0x14ac29385250a1e 0x26619b8b7f0e7a) (w 0x70439383530225 0x97428d8003000e 0x26405380ad0412 0x142c283850f0a42))) (q (q (w 0x150a04cc5270a4a 0x174c2dd84af1c1e 0x1da459143538d5e 0x10341ee87df0c92) (w 0x17a415a8611104e 0x44c19781c306a6 0x1d6c147800300ae 0x14ac05380ad00f6)) (q (w 0x15e42881bf01c6 0x209c0e1828f0d1d 0x14c045832f015e 0x1f401080090226) (w 0x1a84240863700ae 0xc4406080d503ae 0x49409180bd061a 0x143c28f85210132))))) (q (q (q (q (w 0x149c292850b0a0e 0x14e48a84cd0a56 0xe2c1c881d7107d 0x1cf42ce83cd066e) (w 0x26663b80579122 0x1db407180570321 0x209c15982af0382 0x4bc0008099199a)) (q (w 0x14ac29385070a3e 0xa3c2878791099a 0x15e287881700a6 0x49405e830d03ad) (w 0x3040b883828133 0x2d4a05ec11d0eda 0x149c09180e317ca 0x14c3c884cd0a56))) (q (q (w 0x186c00041d78a1e 0xa2410181c104b2 0xc2429286af0516 0x147c666810c856b) (w 0x209a086c50f0f22 0x20b2086c10d056a 0xca471c881313a6 0xad619b852b0386)) (q (w 0xa2c4138a010455 0x2244368873d056a 0x4740718b530dda 0x21440eb8337021a) (w 0x14ac29385210d5e 0x143c0298791099a 0x8440e0410d80ae 0x186c30e85e10b22)))) (q (q (q (w 0x14ac35783cf138e 0x2fe441383370f22 0x75e287852b0a4a 0x26405e8db5089d) (w 0x8d45bf873d1346 0x75c14582890452 0x15c0868099066e 0x149c283851f0d5e)) (q (w 0x143c02987910a56 0x1f43c88af080af 0x15c4bc872701c6 0x143c283852700a6) (w 0xa3c5fc81a880a7 0x205c00087ed0c3a 0x14ac292850f0d5e 0x20fc029803b0816))) (q (q (w 0xec48a4057922a 0x225204cc50f0f22 0x47c3428ce902e2 0x2f2c0eb8b930462) (w 0xebc44d8e2318e6 0xec20585270382 0x245401e80370012 0x1c3205ec05300ae)) (q (w 0xa3c74f81d70a32 0xc2c396873d079e 0x226c639811f066e 0x2405e83ab01aa) (w 0x15c29585270d5e 0xdc01d803d0132 0x47a04cc053122a 0x3046e682ff0226)))))) (q (q (q (q (q (w 0x2f60df83ab1db6 0x44c46c86630001 0x1224205811f0d0a 0x2f40e0822f075e) (w 0x141c2938037000e 0x143c01e851f0a42 0x3560298057122a 0x23646738e0703ad)) (q (w 0xec357835b126a 0xf40e083af006e 0x14c08c8057122a 0x7bc4a48362821b) (w 0x70411780d5021a 0x148404c8007017a 0x149c283850f0a3e 0xdc205803d00ae))) (q (q (w 0x3f0201bc053122a 0x1f5c533403d9c4e 0x14ac266850f006e 0xde01b85211042) (w 0xe445238a850799 0x1ab436b8747033e 0x209c10f885680a7 0x3d3402985d306ea)) (q (w 0x1b5c41f88170002 0xf429586af0d5a 0xdc35280538a3e 0x20bc19b872880af) (w 0x216c64e819f0e2a 0x277c3988217102e 0x55c3568747107e 0xe2c28f803d0a56)))) (q (q (q (w 0x34fc61a403d80ae 0x26622b8c3480af 0x3a8205ecf9d11a5 0x1a944d88aa5076e) (w 0x1abc01e800100a6 0x130c333403d806e 0x35610f89de80a7 0x200a086c9ff0c2d)) (q (w 0x370c0004119877a 0x174c5528cb0823f 0x5c6309853682af 0x1e408e80390381) (w 0x61c00380c504ca 0xf6406d87c90302 0x15c6c040398cca 0xf408c81af006e))) (q (q (w 0xdc08f803c818b 0x17a421c85368353 0x27fc29b41d7835e 0x1a8c32a86a503ae) (w 0xf401b8119035e 0x14fc7098c8c83af 0x34c69b852103ae 0xf408c81af1b02)) (q (w 0x75e01b86a30caa 0x5c635781710c4d 0x209c29b89ff0525 0x34dc2a08c8d02e2) (w 0x258432a8d8101a6 0x70429581d70fba 0x1a9435180390352 0xdc01e8119035e))))) (q (q (q (q (w 0x174c00040d38a3e 0xdc35280d302e3 0x1a8c01c865500ae 0x6bc01b851f0d4a) (w 0x1ca201cc03d0232 0x3eec52780bd06ae 0x1fc202bc52b107e 0x15c08c40d3834a)) (q (w 0x214428f80390716 0xdc08c80990a42 0xf401c83b50382 0x3e4460882e8073) (w 0xe4000405781c6 0x1a8c33080c48073 0xdc0df83b301b2 0x28da062c03d0232))) (q (q (w 0x1a9421c83db1cb6 0xf408c81af0a6e 0xe401b86a30cb6 0xf401b811f018a) (w 0x47b781c0823f 0xed408c80c50072 0x240a01cc03d023e 0xf601c8037176a)) (q (w 0x2fa202bc05711a5 0x20bc14580f900fa 0xacc1ab820310a2 0x316357830b0382) (w 0x21444178a4f0ef1 0x49c0628099156a 0xe41c18ae71272 0x1f7c36a80370d46)))) (q (q (q (w 0x31629080010a56 0x2144429809510b5 0x18ec06282bf012b 0x147c29580370d46) (w 0x22d440340c58a42 0x466295886110da 0x216c42e8fcf1005 0x1da4062811910a2)) (q (w 0x14ac39687df0f7e 0x147c01b86a30c76 0x1612062c521007a 0x15c41782bf14b6) (w 0x205c097819f15a6 0x14ac2a2885110a6 0x1f5c04c879080af 0x1f7c36a80568133))) (q (q (w 0x147c0d087af0a56 0xeac1d881c10a42 0x15e0008039018a 0xec404c89771d39) (w 0x1a940e085430716 0x174c48c8b330a56 0x147c0008c1500ae 0x15e01e8039006e)) (q (w 0xe6c32a8a4d1f11 0x2c9c3a3828f0796 0x264295838b0d5a 0x15c1d581c10d5e) (w 0xdc01c83b1007a 0x209c20d8f36818b 0x119419b84570962 0x2c9c3a3828f0796)))))))) (q (q (q (q (q (q (q (w 0x26406285410d5a 0xf429086af02ae 0x7041d8838b00ae 0xe429580370756) (w 0xf642ef810c8133 0xe41d581c10132 0x1dbc46040998002 0x5c435240c585ca)) (q (w 0x1832086c0370132 0x81208cc3810c5a 0xe6c14782b9149e 0x195435280010bbe) (w 0x26435186570382 0xf402b86af006e 0x269c1048d40807b 0x230451180c51452))) (q (q (w 0x704086803d05ca 0x15c04c86a30cae 0xe401b851f0d5e 0xde01b803911fe) (w 0xc942b1807d1249 0x37dc20084070326 0x2c84298852d0332 0x1b542a280370d62)) (q (w 0x2ecc151852b0fbe 0xe1409385e104be 0xebc35282590702 0x2ecc1518d608073) (w 0x1a9412c83810e76 0xf65ed8039075e 0xafc31d852b0129 0xebc35282590702)))) (q (q (q (w 0x36ca01ec03d17b6 0x14c40cc803d081e 0x2f6c0df80370072 0x1a9412c8385024e) (w 0x28c7e54039875e 0xebc15185db0462 0x15e201ec03909f2 0x5541d78055038e)) (q (w 0x17ec7118229070a 0x6fc01b8ce90d62 0xe427c850f075e 0x38c25c403d807a) (w 0x67c64f88d310a2 0x49c40b885310b6 0x9646398385090a 0xebc2958037007a))) (q (q (w 0x13e4283850f09d6 0x18ec04a403d8072 0xe141c188fd057e 0x2e344288c9f024e) (w 0xdc429885b122a 0x15627c84eb075e 0x118c64f8b350111 0xe402a803c80af)) (q (w 0x27fc6ad403d8a56 0x17840e38507122a 0xebc01c803d0cc6 0x1a9428787388073) (w 0x12645f187c304b2 0xebc01c86b111b2 0xd6c7374039806e 0x98412b88d8807b))))) (q (q (q (q (w 0x2561a787fc80ab 0x1b1a04cc6211749 0xce419e8c491d7e 0x3160798e408147) (w 0x436211842b0b41 0x47e0ff81f70a99 0x55e7568b0b126d 0x5c6290846d0971)) (q (w 0x20c439e83150ec5 0xe4c10f872d137a 0x211c29d88448353 0x75e6958836838f) (w 0x15ea115c21f11a1 0x17d467b422f8f1e 0xa4e385822684bf 0x2742151c8ed1871))) (q (q (w 0x46c0cb42b59462 0x55e4dd81568237 0x1f8a186c1a50fed 0x68c0d283298286) (w 0x17cc6d0828a86a7 0xa64041801286c7 0x218c156880a876f 0xf2e7bc8962877b)) (q (w 0x37320acc159115d 0xf3619983350422 0x1ab2205c1a3101d 0x128c1ed440d876e) (w 0x234a20dcdf70d02 0x2262211c7311082 0x32ea232c6b71126 0x3244704489800a)))) (q (q (q (w 0xb945108e8d019a 0x8a41578cee8193 0x28c431f449983ca 0xdc28e44af8a3e) (w 0x133604688268963 0x267a283c53b0ded 0xaa43ec450b8dce 0xf242ff86908a33)) (q (w 0x14767ea85b48a37 0x27f2264c4c91b61 0xaa43fa45278886 0x162460486848ac7) (w 0x15ee3898a688af3 0x14841ed810b0969 0xb6e16d8e8c8217 0x16465fd87bb0c61))) (q (q (w 0x6540c880811cfd 0x16860d8894a8b3b 0x146629581a50a31 0x13222ddcc511d75) (w 0x26da264c2370bee 0x14146f0419d833a 0xa541a587d88bf7 0x18362958a628697)) (q (w 0x173a309c52b0819 0x2d64352442b8856 0x234c1b5831e8b9f 0x185e356872b01d2) (w 0x26aa316c5f315a1 0x14ac4ef46319d46 0x8a401c81ee8c7f 0x1eb42c08dbe83df)))))) (q (q (q (q (q (w 0x192615986af0ac2 0x227232bc2ff1259 0x14ac469899f06d6 0x1996287889e8cc3) (w 0x19e1a784c300cd 0x22c2261c4fb0a61 0x17d476546678a56 0xb1c23086288d1f)) (q (w 0x1e643cd86bf0e9a 0x7f42ff85d10a26 0xfec0258011049e 0x24ac6cc82791062) (w 0x1ebc3ee88bb0d5a 0x14ec2628427115e 0x118631e82fc858f 0x15ea262c5f3104d))) (q (q (w 0x14842968d6308da 0x1ab615f8e0e8ba3 0x1bb60ab8a3b1291 0x14c237bce3513a1) (w 0x6943e7470d8a1e 0x2cac35b47138552 0x1bdc02047278726 0x32bc75283708def)) (q (w 0x1ce6165872b0dae 0xb0212fc25f10b5 0x323c42d42c1843e 0x1d6e6f88d2c8e9b) (w 0xfa3b7c0371a95 0x12dc0909001003e 0x12de0978922807f 0x216a3b8c4f90e01)))) (q (q (q (w 0xdc35846398c72 0x676377819c8f33 0xdca377c53f0b25 0x216a1cac395058a) (w 0x4b4411479b960a 0x1f767c087f88f5b 0x2c9a3f3cc0d10b5 0x14ac42488df0e46)) (q (w 0x12bc0208ef29027 0x24840e044af8a42 0x2c6c73a482197ba 0x14ac1e48349069a) (w 0x1a12418c75117f6 0x1aa1afc35f1b0a 0x11404b80d10db6 0x1a54623845d049e))) (q (q (w 0x2cc4593816702ca 0x1b9439e83a509e2 0x22bc4a2872d0f96 0x1f7c36a8af518ee) (w 0x14ac09788d301e2 0x11420884ce808b 0x214442b84f1025e 0x251442f8853102e)) (q (w 0x147c2908785115e 0x133a035c52b006e 0x1b944a281670852 0xe9439688af008a) (w 0x205c29584f1025e 0x1e14428885f10a6 0x11628f80370a42 0x231c550861119c1))))) (q (q (q (q (w 0xf5c1ec82391342 0xc141708a770012 0x77429f86af0776 0x25e290868f18de) (w 0x14fc3578f170b6d 0x30dc2c081c081a3 0x59629f85210602 0x1a021d2c4570001)) (q (w 0x209a1aec35d0cbe 0x14845a043bb8116 0xdc28f81a1128a 0x26cc12b81868823) (w 0x44a144c6af0512 0x474092802106b6 0x702089c9791b72 0x10343f641258512))) (q (q (w 0x44c0928827149e 0x148442d841101b6 0x22f47b7835d0a4a 0x3b2144c52b0a52) (w 0x10a6413840d949e 0x36c19b8113024a 0xa24328806b0d02 0x3dbc1ae85250a42)) (q (w 0x1fca035c529117a 0xcdc2064289834a 0x209c30786510d02 0x1ac0e085870bae) (w 0x3dbc1ae851f0d5e 0x1e44076406b917a 0xaec12e825b030e 0xcdc2948525104e)))) (q (q (q (w 0x702076c6150d0a 0x128c08980ed1756 0x1ac30a8f970cfa 0x14841ae88bd1ede) (w 0x27fc000406b8a52 0x1ae1d2806b01db 0x1a1a089c52b160d 0x8cc0ad42bb8a56)) (q (w 0x56e63482670306 0x56c12b80710975 0xd84031804517aa 0x1abc45e86150bae) (w 0xe9403585290a4a 0x147c50c81c10cfa 0x29dc4ff86ee80c7 0x19f450c840700c6))) (q (q (w 0x112031c5210a3e 0x8c408c815b875a 0x194407641198a3e 0x1e400380de8467) (w 0x95e59b843b161e 0x2031c23300c5 0x704108820912d2 0x8ce01b80630d5e)) (q (w 0x150474888bd166d 0x1141b080c900aa 0x14a429285210a3e 0x6ec03183a500d6) (w 0x108a0adc23302b6 0x1f24093838b149e 0xafc173849d111e 0x2b842a08ad50c66))))))) (q (q (q (q (q (q (w 0x14a429288bd0ca2 0xdc28f8063074a 0xd84022852102b6 0x3b4295806b0376) (w 0xee4328825680c7 0x18c0e08a19008a 0x149401b83a502b6 0xf4a031c06b0a52)) (q (w 0x1484428851f1f76 0x56e03581bb06c2 0x290c29580370a15 0x70450c84a3161e) (w 0x3b41ec815b0772 0xcdc03585290a4a 0x2f841c440ed806e 0x14ac3ef86d50b5a))) (q (q (w 0x2447d8fb882b7 0x56c38883ed005a 0x201404986af05da 0x1f5a0adccdb0a42) (w 0x1e40ca81970e42 0x1f7c36a815b000e 0x361c0488827199a 0x20141ec88bd1a66)) (q (w 0x28645e189eb0946 0x8441018209041e 0x149429086af0376 0x18c525806b0a52) (w 0x1e629580ed006e 0x2eac1428c3f011d 0x8a43578499055e 0x25442a28e7c82b7)))) (q (q (q (w 0x2f3c21785dd03ce 0x8a40ad88bd08b2 0xdc52585210d5e 0x1e41b081c10852) (w 0x18c19b806b01da 0xb40044063874a 0x1b404d80a1019a 0x61c0c085570aaa)) (q (w 0x149402286350c6e 0xe0c5ec40798a52 0x121c06681810bb2 0x27cc03c8d3f094a) (w 0x14a4292851f08ae 0x24c183830905fe 0x1ac2908355100a 0x18c185867d080e))) (q (q (w 0x2c3c02240798a56 0xc1c03c80010896 0x149403181bf0612 0x49441340638a52) (w 0x14a4292807d1b06 0x1e480387a480f3 0x1944251885b0822 0x148440289ff0cbe)) (q (w 0x18542c4868100d6 0x1ae29580630d0a 0x60204dc457149d 0x14a429280790222) (w 0x70402d841b0a56 0x1a142c486150896 0x16e04d806b00c6 0x6fc188830f161d))))) (q (q (q (q (w 0x1a04294852500b6 0x114225845700c6 0x68c3f1405b8002 0x1c4c4214063834a) (w 0x3c435f86dc80d7 0xe4c39e808100fe 0x293c39687d30f46 0x2144429885d0fda)) (q (w 0xdc290805b10be 0x1e641f852b0a3e 0x3e243d2891b0fb1 0x20bc07c86af149e) (w 0x148409986d110a2 0x180a040c05b0a56 0x3dc41ab80e30faa 0x36c587838b1f0e))) (q (q (w 0x1fb403c85290a4a 0x44ff844b0102 0x27b204dc52b02ba 0x1dac3e281751912) (w 0x23ac42d82e50826 0x3b629580eb069e 0x51402a84871821 0x6fc1d68181030e)) (q (w 0x200c022809b01b6 0x214442e89ff01da 0x147c42f88530002 0x14a42928521006e) (w 0x156040807900b6 0x241a02dc88910f5 0x1e629584630c7a 0x26e09f839306e5)))) (q (q (q (w 0x4464248a7d1089 0x28aa02ac3a500a9 0x2832092cb4d0cb2 0x4ce0fd82cb0672) (w 0x216a0adc2af1b6d 0x14fc329415d9286 0x61e23b885a8303 0x216a119c62105dd)) (q (w 0xb8442d425785be 0xa1631a885a84cf 0x216a16fc63310b5 0x14fc42d42e18c6e) (w 0xc1e476885a85df 0x216a184c6210a89 0x14ac1e7430f8c56 0xd8629583c886bb))) (q (q (w 0x1212176c62105d9 0x193c42d43a58c42 0xf2632a885a8773 0x19ca1e7c52b0ced) (w 0x14ac33a43d38a56 0x1046236885a881b 0x216a209c47110b5 0x11f442d441b88ea)) (q (w 0x10a623d885a8847 0x182221dc62f10b5 0x14ac302444b8a56 0x11b6295869488bb) (w 0x1a42238c52b0c0d 0xb9442d44758a56 0x11de328885a85cb 0x216a174c2e910b5)))))) (q (q (q (q (q (w 0x14ac30542e785ce 0x11f6310854288f7 0x216a242c62113d5 0x280c42d44878e9e) (w 0x1296552885a8947 0x216a06ec0dd10b5 0x2d3442d44bb95f6 0x13c6310899a899f)) (q (w 0x216a285c6211675 0x229442d452595c2 0x14fe509885a8a53 0x216a2a1cad510b5) (w 0x2d4442d4545953e 0x16263108b948aaf 0x2e2a2dbc6211495 0x29dc42d45d98c42))) (q (q (w 0x180e5e9885a8bbb 0x3142302cb6f10b5 0x325442d46078a56 0x182e648885a8c13) (w 0x216a307c6211739 0x284442d45a98b52 0x18ae3108bce8c2b 0x2bb2317cb4f10b5)) (q (w 0x18845d146338c42 0x18de29586a88c6b 0x216a327cc6710b5 0x270442d46519282) (w 0x196664b885a8cab 0x216a32fca8d10b5 0x377442d46739bbe 0x198e31086628ceb)))) (q (q (q (w 0x216a33bcde710b5 0x236442d4687949a 0x1a465cc885a8d1f 0x386a34acdc510b5) (w 0x188467446a98c42 0x1bbe3108c188db7 0x1cc2388cc8d10b5 0x273442d47218a56)) (q (w 0x14ac71f472d8a56 0x1d3e718885a8e63 0x216a3b5c62113cd 0x24dc42d47a39d5a) (w 0x1f165ab885a8f4b 0x216a3e4ce8d10b5 0x3b4a349c52b0d26 0x14ac0db47d58c42))) (q (q (w 0x1f6661e885a836f 0x2eda3efc52b12cd 0x14ac6ec48418c42 0x218e2958a2690c3) (w 0x294a10ac6210429 0x14ac2cd48898a56 0x223e3108eec8b37 0x3fea448c8e310b5)) (q (w 0x18843c348938c42 0x22563108fe28f0f 0x216a44dc6211b3d 0x1884297489d929a) (w 0x32e065885a8a5f 0x216a2a9c52b0aa5 0x14ac4b740418082 0x22962958b18913f))))) (q (q (q (q (w 0x216a28bc51710b5 0x269c42d470f8e1e 0x10fe21f885a915f 0x216a458c62116e5) (w 0x3c4c42d45e58bca 0x4c63108130916b 0x216a009c52b0025 0x188424148c1940e)) (q (w 0x1b0631086c08907 0x216a23fc62108fd 0x1d1442d48c79e52 0x234e4a4885a8e8b) (w 0x31f246ccb2d10b5 0x18846e748e18c42 0x1c56295871491c7 0x216a180c30110b5))) (q (q (w 0x14ac32e406980d2 0x23ae29589d28cbb 0x216a36ec52b0db9 0x2f8c42d44ad895a) (w 0x132e31084ca91db 0x216a04ec09d10b5 0x14ac39440ab8156 0x161631085848e53)) (q (w 0x2dd2269c4d310b5 0x1f0c42d48f18c42 0x22629580888f87 0x1a6a46bc8d710b5) (w 0x301c42d469b8c42 0x23f64dd885a91f7 0x2f2116c22d10b5 0x194c42d40bd8a56)))) (q (q (q (w 0x23fe2958c2e8ca7 0x1f4a481c52b1671 0x254c42d47d38a56 0x246e29589f8920f) (w 0x216a02bc52b00ad 0x14ac392492193ee 0xd2e295834a8e4b 0x35216dc2db10b5)) (q (w 0x42c42d40d58a56 0x188429581588217 0x1226310848882b3 0x216a28dc52b0a35) (w 0xa8c42d415782ae 0x248e507885a8547 0xeda0b8c17110b5 0x14ac2dd43b78a56))) (q (q (w 0x144631085108b77 0x16420d4c52b0351 0x32442d45918a56 0x185e29586168193) (w 0xb1a0f7c62103dd 0x174442d42c78a56 0x1bb6376885a8ba3 0x216a393c52b0e4d)) (q (w 0x14ac16046f78dee 0x14ae310875a8583 0x216a257c4af10b5 0x3e0c42d46219042) (w 0x25e04b885a8eb7 0x216a068c0d110b5 0x46442d416582ca 0x496092885a8233))))))))) (q (q (q (q (q (q (q (q (w 0x3bca0c0c18110b5 0x20429b42b5856a 0x91443a40818a62 0xc5c363838f06de) (w 0x1b5c3a3833d0672 0x208646f884886df 0x25aa42dcda90749 0x24ec1c248df8376)) (q (w 0x18f4206464f8c9e 0x24b619f8bb0924b 0x365249ac3411761 0x177e35286a30bbe) (w 0x24de4dc853b1cf5 0x211249cc85510ae 0x366249dc8470c6e 0xff423849418ad6))) (q (q (w 0x3e6441643fd8896 0x123a225c847108a 0xb2c47f49438f72 0x30d402a8ef2928b) (w 0x36c0bd8ea89293 0x3134050853681b7 0x36c08e40a18076 0x4760d88e8a81b7)) (q (w 0x1e8a0bdc3931761 0x13245cd494b89ba 0x1e7c3578d62929b 0x13e4352825b0a8a) (w 0x3c7c60f479f8bc2 0x17c44ff8bbc92a7 0x13e435285450f3e 0x24245f945458bc2)))) (q (q (q (w 0x151447e83b90a02 0x49c43145018bc2 0x2f6c32d88be8a8b 0x6643b7465b89f2) (w 0x1e7e2d38bb10edf 0x1e5441584e110e1 0x1b5c3cf82cb06e2 0x224c41386010e56)) (q (w 0xe2c189847d1a06 0x140432d8663075e 0xd04659836089c3 0x1cac3a388271056) (w 0xd8616586d706e2 0x198c1c5825b0e71 0x1ce628086010cb6 0x1ce445fc12d1de9))) (q (q (w 0xc4c300886306c2 0x198c1da83af0716 0xc4c3cf85010cb6 0x196c33183af0716) (w 0x240452e43618a02 0xed41d7838b01f2 0x2144280865b0cc6 0x12d629184b48e73)) (q (w 0x169c28f854518f1 0x1dbc39c45458626 0xf6c24d84b50a8a 0xd842da85550c62) (w 0x13842f88b470c32 0xe2c1d7825b04aa 0x140432d87870cc6 0xebc36d43618bc2))))) (q (q (q (q (w 0x178476344b5837e 0xabc71543b5876a 0x222270c1bb1abe 0x57c42e450188c6) (w 0xe444314545851e 0x1e3c2c7848e8aab 0xcf437c86cf0f72 0xa54772458f8672)) (q (w 0x7c2318c1cd0b6b 0x7c60dd85f30452 0x1c940f88631104d 0x90c18985fd00ba) (w 0xb0c2c786790f06 0xebc350863b0c4a 0x90c34485fd107e 0x1ec43c1876f0bc2))) (q (q (w 0x5dc48c42298cf2 0x8a429d885682ef 0xd8423e81770cd6 0x169c1c58bb08453) (w 0xebe2f08663096a 0xc4c1d7822910a9 0x155440d42298ede 0x32fc2c743af9fae)) (q (w 0xd0409a8217134a 0xe4447589b506e2 0x1dbc12186890bfa 0x1b5c3a382cb08fa) (w 0x19e43d887830c02 0xd841da8229075e 0x155629d881c826b 0x1a8431d817710d5)))) (q (q (q (w 0x15542c741778bc2 0x9545d889a50682 0xebc09a81770716 0xb2c33c87830f62) (w 0x1a242fe847d0452 0xd841da876f0486 0x18ec59f84e0826b 0x5de2f086a10cc6)) (q (w 0x3c644da89350f59 0xc4c16581770716 0x1b5c09a83b50ede 0x5de33c87b10c02) (w 0x3c6418484511989 0x8a62f084e1155e 0x103431d857f0d3d 0x169c60f87410f82))) (q (q (w 0x17c430c8569109a 0x12d41c5825b02ee 0xc4c09a82290cc6 0x43a09ac76f0bc2) (w 0x236447e4177851e 0x129401b8d628453 0x184c79a42558bc2 0x2ec418989930962)) (q (w 0x27fc4df8d03104e 0x8a42f084a5122a 0x8a63b7813504aa 0x10342b487250c3d) (w 0x1dbc33c87c110ba 0x1a8424f89ff0c76 0x8a41c58a3f0d4a 0x67212ac1350bc2)))))) (q (q (q (q (q (w 0x21b46568277025e 0xc4c1a083c11dea 0x264c2588f350106 0x26fc681882704aa) (w 0xd84189891513fe 0x127c09a8a3f076a 0x8a41c586a50d42 0x39c418e412f8bc2)) (q (w 0x1d40574135863e 0xf14659419d856e 0x30e06186388453 0x18243a680c70e9d) (w 0x117c24a841484ab 0x1924184856086c3 0x33d411c8308875f 0x2f2425942398012))) (q (q (w 0x11461a08c1e876b 0x2722223c44707bd 0x1bc413445f9466 0x1296125822680df) (w 0x1ca2259c44308b9 0x42424444b5866e 0x138638b81848913 0x2122261c1b10985)) (q (w 0xcdc01845558062 0x15fe41488748ac3 0x19822f0c2610151 0xee44f946098682) (w 0x221c7da829c8c33 0xcbe19b832e853b 0x10226ac4d51a01 0x3640be461f874a)))) (q (q (q (w 0x5f646f85ea81b3 0xe2c1e18b7b0705 0x43c24a82fa8c63 0xbee17e845f1762) (w 0x6fc1aa8de90ab5 0x125618c805c86ab 0xe4c35b81331759 0x19261238c308267)) (q (w 0x3b3227ec4fd1641 0x154358465b8bae 0x1c5e159828a8d43 0x652392cb831fc9) (w 0x1d1c379835d123a 0x11061aa84408e53 0x1ce628780370a61 0xc147b2811905d5))) (q (q (w 0x107c0b28a6085d7 0x17741eb83d90c0a 0x1ac429087c905d6 0x14a410382ef0bea) (w 0x1412f81e903d6 0xbac3e441e98006 0x10bc5e684310a5a 0x160c490847707b6)) (q (w 0xbbc2fa81e90b52 0x7ac0028529040e 0xdc54541e984be 0xbbc68981ec85d7) (w 0x1484182c1e90bea 0x1f2445a80968863 0x34204bc2ef0e22 0x99c0c085430baa))))) (q (q (q (q (w 0x8b463281c104f6 0xdc0348097000e 0x7b4218830500aa 0x14a410382ef0bea) (w 0x612034c1e904be 0x3e5417380cb0186 0x33f42d78009086a 0x3245308c65083e)) (q (w 0x135444640978a42 0x6bc6d640c39a6e 0x19a2068c183030a 0x34429f8c4d0b06) (w 0x335c28e80c305be 0x16cc0e0805900ca 0x25c003899d05b6 0x17d42908037008a))) (q (q (w 0x7a4294820705de 0x2a2c12f806903ce 0x1a142ed84ce80b3 0x5740f083251eca) (w 0x17d466583db16d6 0x1a5c296406985de 0x18844a64097806e 0x1c4404b84cf1506)) (q (w 0x1c3e4848100d2 0x100c1f3841f0bba 0x1f640ae83db0802 0x16417785f51996) (w 0x1ac40c28044800f 0x12743438e43127e 0x1bb428e841b116a 0x57429288fb08ee)))) (q (q (q (w 0x1c29f85430bea 0x165c32f406985de 0x2a2204bc5ed0376 0x17d466587d90822) (w 0xbbc00383d700b2 0x78c39f83ee8187 0x17d4665815d19ae 0xbbc00383d700b2)) (q (w 0x34603480c3024a 0x165c195894d0e21 0x6ec29084b91b4a 0x57406885ed012e) (w 0x150c1eb85f51996 0x30c03482ef000e 0x17d466587d91ad2 0x35b2003c2eb05de))) (q (q (w 0x1401580290cf6 0xfbc32f81190c72 0x14b40e085dd1ad6 0x17d43298a8313fa) (w 0x22014c05905de 0x133c6b583eb0852 0x2a843cd83d50052 0x16417785f519b2)) (q (w 0x1c2ab806505d6 0x1941ec8aa080cb 0x2982032c2ef0bea 0xac30881650516) (w 0xfbc32f8003197a 0x1642fa852d0a42 0xbac1ec861507ae 0x14fc00380650b5e))))))) (q (q (q (q (q (q (w 0xae2fa86a105de 0xa426789fd1ad5 0x1641ed843d0872 0xa6015806505d6) (w 0x2e6c3e480c914b1 0x1774100827b1eca 0x100c1f386151a22 0xbbc2fa83d516d6)) (q (w 0x9642d782eb00b2 0xa4015800700ca 0x17e40ee8716800f 0xae7c2843e8053) (w 0xaf202ccd3f13f9 0x1682032ca4504b6 0x5a409140698a42 0x2ec204bc0e101be))) (q (q (w 0x82410780a500c6 0x19dc0e0833706ae 0xea41d6891311ae 0x1a3c1c5816b02e6) (w 0x200c1568850814b 0x3461ef86d50187 0x138a06fc4fb0a6d 0xf6a08cc46b11ce)) (q (w 0x317c176412388d6 0x342462b81c0824b 0x5762fb82371156 0xc8c71c804705a9) (w 0x1bcc395877917fe 0x1abc02a857882cb 0x5ae6a8882682d3 0x5ea0b4c1690001)))) (q (q (q (w 0xa542894173867e 0x21220bdc24f0536 0x221c41c8885138a 0x21647c480308303) (w 0x21c1378164830b 0x3e4578860100ba 0x65478e819083bb 0x152c1fc83d283c3)) (q (w 0x8ec4d241e38ade 0x7b65ac84f083d3 0x161a100ca0b115d 0x11dc170422d8d5e) (w 0x2d1c23e82e707b6 0x79c0f2800911ee 0xabc116841709b6 0x23e432d8d4702b6))) (q (q (w 0x56e35785d70376 0x572116c4b51761 0x2ffc3bc807d024e 0xc7c465819084bf) (w 0x9ee4108bb084cf 0x1b54156c26d174d 0x21241ef88130c7e 0xaf63918821103e)) (q (w 0x1b2a16ac78f0aed 0x29b41918e4503a2 0x3ba43d941d181f2 0xb6e4dc89171312) (w 0x36a16fc53b10f5 0xf1c11440a18142 0x8a63e186b081b7 0x2302175c40f0661))))) (q (q (q (q (w 0x148425c40a5814a 0xc1601b8d3085df 0x228a180c5210601 0xdc29a432b806e) (w 0xad628f82b487d7 0x34021f7c0370cc9 0xdc4a344178c3e 0x107e68386bc8837)) (q (w 0x4620bfc5f702fd 0x184c3f241198a46 0x64c1b688748863 0x180436a87471256) (w 0xd4c3c8443987be 0x10f6096863e86a7 0x43c60f82a91e69 0x211c4e2887e8903))) (q (q (w 0xc8a24ec881106e 0x197444044cf859a 0x136e0c384e289ab 0x366212ac90704a9) (w 0xcdc5d8451d94d6 0x24415782408a47 0xd940d78001033a 0xcd417f801900aa)) (q (w 0x8401180451bea 0x15f4000419d8376 0x1abc2a08565033a 0x3ea20cec023004a) (w 0x149603a81b1199e 0x17414782410001 0x154292809100c6 0x128447980aa8483)))) (q (q (q (w 0x1d46678fed0306 0x353c64180008943 0x6bc1ad84a10122 0x1abc0ce85670482) (w 0x147c7b5803700aa 0xbfc19b8019004a 0x183c0228df5066a 0x9600280210046)) (q (w 0x333c0c18cfd1d9d 0x1abc0018075035a 0x60e0d780550a3e 0x246048815b0001) (w 0x647b583650306 0x1146fa833505fe 0x8c012851f0376 0x149404841838042))) (q (q (w 0x154012818306b6 0xbfc00c851f1ed6 0x8c0228df5066a 0x200cc0050042) (w 0x70410482110c3a 0x37d419a82ff0032 0x15435780230042 0x6c405080a68033)) (q (w 0x1e145278101005e 0x25cc29080550186 0x1b5400c8853027e 0x9601b851f07be) (w 0x2354031899510bd 0x85c14782b31f2e 0x794146828b0c5a 0x214c09f8025104e)))))) (q (q (q (q (q (w 0xdc28f86af0006 0x1b1a00cc0010032 0x43c02e83a3069a 0x965bf873d188a) (w 0x3ea200cc019107d 0x149403a803300ca 0xbe0df80050362 0xdc42e89c30a01)) (q (w 0xf40808335057e 0x2f74220403d83d6 0x440180ed10ba 0x15401b803d10be) (w 0x214c29088510032 0x11341ae403d8a3e 0x49c25685370332 0xa3c7738bbf1a3e))) (q (q (w 0x1543578d432016 0xcdc25180e311ae 0x6429081eb0d22 0x172032c03d008a) (w 0x278c51c882900c6 0x19411f8f790796 0x29400d8101066e 0x1a4446b8045000e)) (q (w 0xc0f5803d0946 0xf600c80550a3e 0xfd409384c70b09 0x32433c87b1200e) (w 0x2172032c2690a82 0x2144429880301da 0x3194118844110be 0x38c080806508fa)))) (q (q (q (w 0x34dc17040758006 0x3e5c44b8d1f07ae 0x24602a8e510412 0x139c666806315e1) (w 0x8c42d684410122 0xb940648045014a 0x40403280750d22 0x38c00d80270042)) (q (w 0x147c01b80050006 0x9a400c852100aa 0x186c42c401b807a 0x1ecc495828f1fc2) (w 0x150410b85ad0c02 0x32402280a50386 0x15428f86af0946 0x6c01e80190a42))) (q (q (w 0x77c01186e8804f 0x6c42044075803a 0x37341078a65015e 0xccc19a83371ca2) (w 0x10d44ed87ab00ea 0xdc3578aa107aa 0x6c134801900aa 0x319410b86011256)) (q (w 0x147c01e802708fa 0x6c47d440758006 0x187420487ab1c86 0x2ab41bf895514ca) (w 0xf3419b82d71b9a 0x140018333066a 0x6402a80370d5e 0x1804495801b04d2))))) (q (q (q (q (w 0x139c6664091842e 0x9cc13c8155051e 0x746f48023089e 0x85c03a80910386) (w 0x154002800318ca 0x24ac23e82690032 0xf428f80270c02 0x35c803835c80eb)) (q (w 0x77c199833702fa 0x8fc4d4895514ca 0xdc357800300ea 0x1cf400d82690032) (w 0x161203ac03d16fe 0x6c19a8091857e 0x148401386790f62 0x29a050c03d0a3e))) (q (q (w 0xe1466681550362 0x3de412d825d04ee 0x1540028003051e 0x180449582690032) (w 0x98445040a78a3e 0x3334057c0a909ce 0xc1398277042e 0x24ac00c8055000a)) (q (w 0x24ba076c51f0c02 0x2a405680d704ca 0x2ba054c055199a 0x15428f80050006) (w 0x25c09040ad8032 0x14741eb8cf3077a 0x15a42ca8381024e 0x186c30e82631dfe)))) (q (q (q (w 0x9e410b80ad138e 0x8c05380ed0152 0x215405081c3003a 0x6402a86af000a) (w 0x1bcc495801b04d2 0xf401385210c02 0x249c03a81bb037e 0x6428f800300ea)) (q (w 0x1d601e802708fa 0xc00e80230795 0xdfc0178408812f 0xccc19a833706b6) (w 0x96430d87ab012e 0xdc35782171ef2 0x24ac00d826900aa 0x110449385b90c02))) (q (q (w 0xf4013847d00ea 0xbe001851f0032 0x99463581b102a9 0xadc30d861d1dfe) (w 0x147c35780050006 0x49c068409780aa 0x28613484091bc6 0x18343f180eb0fdd)) (q (w 0x194050809700c6 0xdc199833706b6 0x249c2dc85210036 0x9c23e80750882) (w 0xc28f8019007a 0x147442b401b805e 0x2b44e3861d0ad2 0x7401180a701da)))))))) (q (q (q (q (q (q (q (w 0x2154017801b0386 0x11f403a8441124e 0x1abc0018269004e 0xf400c80550a3e) (w 0x209c24c80008037 0x18b200ec0190036 0x18c0c74023811a 0x3b9c46a83350706)) (q (w 0xa2c15981c11b9a 0x79401186af0006 0x5f416b8e848047 0x8c0108df5066a) (w 0x1abc00e84410002 0x79401e8019006e 0x235a00ec01b104e 0x7468d88cf08fa))) (q (q (w 0xf400d882703ca 0x66001851f0032 0xaf200dcba7102d 0x38c4f0401d99aa) (w 0x2c41c68ca28043 0x8601088ff0f2a 0x8e1b8804d06e5 0xc340d18f811019)) (q (w 0xc5c1fa40278e46 0x124581402f8e42 0x19628f8532807b 0xdc203ac2bf0d25) (w 0x1b4436b88b30786 0x25e16586790c02 0x99a050c2c7126d 0x96c1c240a781d2)))) (q (q (q (w 0xd1405340a984a6 0x2b632b8c98814f 0x29a057cf8906b9 0x1cbc22840a78596) (w 0x12c36f40d1936a 0xc2c17f82e081db 0x60e361875482fb 0xa320c7c41909fd)) (q (w 0x1e420cec28b0cda 0x218a0d6c7d7056a 0x67c40a41bb9c4e 0x77e0348784837f) (w 0x7ae43183c302d9 0x1fd20efc1df149d 0x3341d2420f834a 0x8fe2908b548423))) (q (q (w 0x1032120c283104d 0x12c43c842598a36 0x9760d28f3484b7 0xcfc49686170aa9) (w 0x99614d845484c3 0x99e49986fd07c9 0x42e08583d70bc9 0x18da139c13907e9)) (q (w 0x1d9a141c00f0022 0xc8a146c04d009e 0x148442842b38596 0xaf60a88f5e856f) (w 0x287a163c3930459 0x147c1ef86d51f76 0x25fc5fa868085c3 0xc2e01b885e85ff))))) (q (q (q (q (w 0x186a186c51f12f5 0xbfc0e08eff0152 0x1abc1fa81270002 0x5a415b80eb00aa) (w 0xd161c78bb88153 0x10fa0aec15d104d 0x2015c02b075a 0x1543578b7f00a6)) (q (w 0x200c0d182b710ba 0x5a430181c080a7 0xdce20988fa86cb 0xadc02980a905c1) (w 0x8e2029c803200e 0x25447378c9901fa 0x654394807d066e 0x79c02985210d5e))) (q (q (w 0x75436587048153 0x1abc17f83f281fb 0x8e62978fda83ab 0x702159c0f90565) (w 0x3dbc34080991b22 0xade0298e5d0356 0x752170cf9d15e1 0x644578812700fa)) (q (w 0x7c20eac3df0daa 0xafc0ac41f1855e 0x1f41af41598c76 0x1abc07c8bff03aa) (w 0x7561ef86d500a6 0xf7c30086d50151 0x56c0e080ad01c6 0x1fc2054c521075e)))) (q (q (q (w 0x2035c86f00d6 0x184c3f640a98152 0x2e0a0adc0a9104e 0x244a7883f0752) (w 0xb645a0885310be 0x56c5f788830382 0x6401b805500a6 0xf7c3b980a9104e)) (q (w 0x2a600085210a3e 0x5fc6e6899d1871 0x56e28f86af1a36 0x20fc7dd82c710bd) (w 0x147c01b8d4702b6 0x1da054c0a908fa 0x56e0e080778572 0x20fc5f78913177e))) (q (q (w 0x184c0d7894f0fda 0x209c5a0885310be 0x15402986af0152 0xf7c3b98019006e) (w 0x2a600085210a3e 0x14c5a08c4d02c5 0x148401b80550a3e 0x355c1ef877302c7)) (q (w 0x4c20bfc0a9006e 0x14ec311863b146a 0x2144429885708c6 0x147c01b80530a42) (w 0x21540d087af055f 0x2a600080a902fe 0x24445bf873d0265 0x302c42741338342)))))) (q (q (q (q (q (w 0x2c7a0bfc86f107a 0x1114223801107f2 0x1de4231813d0272 0x20bc42980f917fe) (w 0x21441ef86d50a8e 0xae628f85210152 0x2641c5813100ad 0x1afc2758c4d1236)) (q (w 0xc3422383e10a6e 0x6bc231813d0272 0x214c42f80f90ef2 0x14c42a882f1682) (w 0x1f2c39e803700aa 0xf7c3b986d516fe 0x148405488510a3e 0x252202bc0010572))) (q (q (w 0x14c41f87bd09d6 0x3e1a054c51f10a6 0x2a4489872500ee 0x214c0cf8bef08c6) (w 0x6643578a4f1682 0x214400c83df0ee6 0x15401b80570a42 0x1de00080530a3e)) (q (w 0xabc42a8d5702c5 0x6843d783df0ee6 0x1de000803700ee 0x21740008bef056d) (w 0x3eec318850d1396 0x295c0938a4f1682 0x1dcc0cc853709d6 0x20bc300872b07be)))) (q (q (q (w 0x1484428807710be 0x147c02a803700ae 0x4c203bc51f10a6 0x215c626859b0132) (w 0x14dc27587810002 0xf7c3b9819908c6 0x1484428885f0342 0x1dc4298055006e)) (q (w 0x20ba02bc51f00ae 0x67464c40778ef2 0x4e61c982fa8153 0xae02b81bd0055) (w 0x58e02b875b00a5 0xc0412b83a90b55 0x3e245d8419d80ae 0xade1708850855f))) (q (q (w 0x4d215cc2fd0ac5 0x3eec11641358c9a 0xc2c41f851f0726 0x214407c830c85b3) (w 0xb6616c882f0a42 0xb9470783570401 0xb8602b80530032 0xac0e080290001)) (q (w 0xfd403e81271a12 0x214441780f915e2 0xb6429086af05c2 0xd5c34a4029808a) (w 0x244c678820106ca 0xdc029801905ca 0xae02b851f000e 0x419b8f511f11))))) (q (q (q (q (w 0xac428882f03ba 0xd9c2908029104e 0xa602b804505b2 0x8ec10083571569) (w 0x32417280a50a82 0x15c02985210032 0x3e2408140198a3e 0x97c2a08659057e)) (q (w 0x20bc07c83df0daa 0x674290801910a2 0xdc01482d9008a 0x20bc42881d500ae) (w 0x148416c80450032 0x3e240ee402b8052 0x64428882f06ce 0xb6402b80450052))) (q (q (w 0x67601588270a42 0x2bc466685e30001 0x214441780f90d5e 0xac41380290032) (w 0x58c29081690382 0x67429b850905b2 0x11402981af00aa 0x66402a85368033)) (q (w 0x2e3c00040298032 0x11402a8029189a 0xdc28f8057000e 0x9e434c82768053) (w 0x142433480aa8057 0x2ae29b803700ae 0x14dc15f84eb0d25 0x3eec42f809b0726)))) (q (q (q (w 0x66402a8853107e 0x68448880570032 0x293a01bc0370a3e 0x70428480010bc6) (w 0x1abc0ad419d8a6e 0x56e00c819900a6 0x362c6c98d0102f9 0x14dc626803b02b6)) (q (w 0x147c02985211be6 0x15c00c819900aa 0x15c18080aa8077 0x14e00c819900aa) (w 0x1504000803b149d 0x11400c802900a6 0x58c0ce4001806e 0x154357800102d2))) (q (q (w 0x602280190332 0x660f380ad0151 0x62014c00115ad 0xfd40c980e300fa) (w 0x343201bc3df0daa 0x46cb403b8002 0x14e0348850808b 0x14d202ac0e30aa5)) (q (w 0x209a02bc4570362 0xcdc35640a9808a 0x1bac48884650136 0xe4c06840ab9132) (w 0xe4c02a80aa815b 0x453a4055827e 0x56e0008a8a8157 0x217a0b1c4b10fd5))))))) (q (q (q (w 0x20fc42e882f138a 0x1aec1c787b482d3 0x5f635f86cb0dba 0x1564a78055104d) (w 0x480381430f09 0xde2fc8036833b 0x30a0eac3490689 0x209c66684b100d2)) (q (w 0x1d1c35a8f4d006e 0xf7c30087d30daa 0x216402a885f027e 0x2d4a100c029107e) (w 0x20041f48def00a6 0x199442f425f8962 0x29c0568f4d1006 0x4fc42e882f01a2))) (w 0x214c0008201107e 0x14f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(3,129208120197234),(9,1950085030084870158),(12,8781690611216728375438),(13,1288115259294613518),(14,1080966175620202543),(16,3711945907768679541531948733358090),(17,1414163272303001611),(18,1747465383017054240),(19,131956294418465),(20,1974503),(21,91282754872004453815599118),(23,2213875032562933694490),(24,62126165450784),(26,6752269527285920596103),(27,1040432130980839450),(28,139100771770541),(29,1925295),(30,32038452888361113923944463),(31,4503227309702958235910513301291152),(32,121510666362994),(34,1974447),(41,10537279574),(42,8523219989511205773344),(43,132506050601105),(44,120960709197969),(45,9150666053128802877545),(46,3758489632),(49,10201727009),(50,120960977600672),(51,9335043359741346840601),(52,14429692049),(53,9298140900132626767962),(55,1062978719843835950),(57,1121499123834839191),(58,1032479775902142136430881038362),(59,1288129554824822810),(60,4612231017210795745367),(64,120958494179472),(68,63779392602162),(72,111834272426527470155882611),(73,117659959230615),(74,702645112874147868),(75,4243016879570600337430),(76,1135044011469906035),(77,1414199008578461746),(78,122058341539954),(79,11438098318468906934310),(80,307043890308155370335036063782),(81,117276946601783268303298598),(82,842273747042017394),(83,9150625511933110804512),(84,1974318),(85,1974507),(87,1441288232414609440),(94,100061396860954),(95,702640715096104976),(96,116560246309013),(97,157244525314074),(98,11437373171306787553299),(100,8338910223695779127410),(101,124255217016946),(105,119856431841313),(106,481918149437284378),(107,16106528815),(108,56826191963904516446953612),(109,777520040665255825968759955489),(110,1139542662825287794),(111,120410483196061),(118,2767218786535970299910),(126,30829305680793252013359110),(129,30790016974870),(133,75264155653179249926963314),(134,1630361895557537869),(135,4026925088),(136,886437612163849164542370693178),(137,1441214007192518703),(140,1035948325248606362),(141,1745010702),(142,14899454097),(143,1612345298024603689),(145,986406530055766216),(146,9335043393282626437235),(149,224852074258438),(151,139104395567159),(152,138555109056627),(153,37783175091508114692096032),(154,6287799533827022899667315317899304),(156,37783359595007339110293536),(160,1824007880823758854),(161,132506050601113),(163,120407060603014),(169,990912328974688403),(171,139104932823154),(172,74055340563570306096980055),(173,1925351),(174,1058448727105191982),(175,66524144861216),(177,1139512970574250000),(178,8782565635006407006921444038983686),(180,11807051250632135983136),(181,71939720181063231223414830),(182,517946396499173398),(184,118211795402866),(185,562982392705581081),(186,1540297598853333017),(187,11878760480),(189,4575283464424284102703),(190,792318197325546644250522894342),(191,708177872841491424612241301536),(192,792357796619945124310748626976),(193,179771359182854),(194,1117024661197414432),(195,120410953375858),(199,67103463585864089290883211),(200,157232310468630),(201,157232310468622),(202,157232310435854),(203,157231907782670),(205,139104932995255),(206,1974305),(208,416),(212,4612167936026800947247),(213,16980582641),(214,14698119201),(219,111234457600773039487164461),(220,222104838832168),(221,8043483040905179914295),(223,102265050841121),(227,8634112156672665083962),(228,11437526317883373985814),(232,6287836686234260446678971253407754),(234,50180811265000822364179248883846996010),(235,8634112154473641828406),(236,100616656707630),(237,788223404620783751),(238,34457595853725325345546272),(239,1761313),(240,14943150779229098213398),(241,113652235457531251960594505),(244,9335137998015013806219),(245,4243016879569996300310),(246,76473708666594335116320883),(247,1139513521807401075),(248,8892366574258851537069),(252,891425031574052344718489616454),(258,136351656050720),(263,128652524994593),(264,981901281160552563),(266,76171182108771461058199608),(273,17531121683048928624328710),(276,999901933895573618),(277,91277847448039477437923375),(278,824191721117319194),(279,15053083657681976754216),(281,837768498751094899),(284,5030631864864080928419142255894643),(286,76473450479738993033724076),(287,118210789040281),(288,792727004046802990),(298,8338914727844826472562),(299,102816485367922),(300,7708246677015855167254775164534840),(301,139098691149857),(302,1116992772810154017),(303,465553802980603316006865143850115099189280),(304,8855274855150999830553),(306,62125561348110),(307,3763514135191721926662),(313,50029926727699),(317,8855274910680699306016),(321,517972787932028935),(322,134155586650226),(323,8781442908838572441643),(324,126453501706273),(326,58830448975883),(329,14905446625006609326090),(331,9664602161),(334,747791954910496507633370259473),(337,71031291772857637833588850),(341,33851841631294956146851856),(342,86440373038948906868932637),(343,136351656149024),(345,11437499287489785290790),(346,14698094737),(347,117659958247438),(348,70727473672762767750692913),(349,62129386946608),(350,9335038892432046751883),(352,4612167936026800963631),(355,824227455245221914),(361,282266651374322594358569009170),(362,15053047625036465766440),(365,32340942624705050115883026),(367,8855491060922825105507),(370,102816619585650),(371,100617327632498),(372,102816350888050),(373,828762948695752730),(374,819754100241612915),(375,14430126230),(385,7932924208295196278922),(386,16979828881),(387,842271545871089778),(388,15705333875),(391,134705409843314),(404,8892330528966606782480),(405,139102180843673),(406,828762946816860199),(407,100617260679225),(418,50180425797706665224329715836525076522),(421,25841274978329),(424,36269877760486248263516184),(425,132506050494497),(426,1121499123834855559),(430,175925618933792),(432,517967839459205205),(433,74962293209700666021634190),(438,91276150149420264703877134),(439,1072173342002614473207792746519),(441,1121520566727778418),(443,102815948431406),(458,11585073224685896048666),(459,86447494099214436525146126),(460,213858702778378),(461,8892402616801242251433),(466,981901281160478835),(467,37478951172067865624117276),(474,76473745654669071705620632),(475,238047421792273),(476,139104933027954),(477,79724190720046),(484,139104664330354),(487,1693419988130136120),(489,1693419988130267224),(495,428),(500,10200997911),(501,16980246688),(503,16979828889),(506,2147696662),(510,7464223873909382567510261274902572),(517,136349643374625),(518,1693419988130267192),(519,10133700634),(520,118211795902578),(521,120410819158130),(522,63779392733266),(523,995415378645115026),(525,139104932995256),(527,8670987630975357657242),(529,120410684416114),(532,118211661160562),(533,37480722275687667310362664),(536,702640709861376028),(540,265738769448304654),(541,134704335839346),(542,32989308600349),(543,6936818041063652671602),(544,1121499123834781831),(546,517963990832963606),(547,47834259308566),(549,7261682063565781206096727329161263),(551,842274846687944858),(552,1441218405239021600),(558,1657386792527921232),(559,563012083009683516),(560,4612231017211802509372),(566,1711436585126035516),(568,1657386792527921200),(570,1711436585663037500),(571,136905641074802),(573,1657386792259289136),(574,15436898419),(575,69521425964111185747443827),(576,96723215973965198516518944),(577,579423041849184339849221587059),(578,1135044010866016371),(579,9298276030116244635762),(580,7932937721842857205875),(583,921139219441970303187357696050),(586,247724370401951767),(587,10183021592041931055122),(590,792357796619918102712984354848),(593,842273746773524594),(594,10994750418568285085706),(599,968361891083722866),(600,16979796113),(601,1657439569421631592),(602,6751778579394756608026),(603,27505128679287941568372758),(605,120410953326706),(609,122060488810641),(610,16175194158),(612,9298240006267967332527),(613,72544293987523164351414387),(614,79724190687278),(615,11437499269896189689875),(616,1558295504352788506),(617,1121528813869965426),(618,41875428258099370294367663538965790738),(621,8191345281056015335538),(622,12683968544),(623,1139547609620979900),(624,4462655063157798265682611194232972),(626,79167991578646),(632,9335169523761758765171),(638,626472924366164547869290889416),(641,463901001410535438),(643,4612203994514123972650),(645,8191336271657536372851),(648,950359589014364275),(649,37480832969660159670714408),(650,8191322758107861770392),(651,8634076146574324047986),(652,7583760401),(654,517972787999858726),(657,12415631392),(659,14765711441),(661,626472622134709627167687671923),(671,124259646742642),(673,124259109585010),(674,136351320563744),(680,891425031574052344718489354278),(682,8855274856800871374880),(684,34456636623030742931537938),(685,1121499123901980838),(686,931042139757982528365619109949),(688,101712409255968),(689,1053921485226065969),(698,1139531116678127770),(701,1035949974516023505),(703,11806997166751857737760),(706,111834272426527470155358258),(708,579423041886100378984556101747),(711,503677388511116232134092336718140674596908),(712,309521281802300122541280624689),(718,14352854951277199802385),(723,1116994974383554617),(728,8191322759208849825927),(730,59485386977857125768472550465236992038),(731,1135044009322422387),(732,1121499123834757255),(733,792299458421976331781299970054),(742,33853944816841031007174696),(743,1139531665628430507),(744,1085493968799195250),(748,8191336271657335070835),(750,9003029041347177382002),(751,9335137989766931775669),(752,62871116281949231200190600),(754,8523382168583935721586),(755,563013732679901276),(757,5111781311226268831380319266767016),(765,9335052420824390131869),(768,432),(771,1441184319908610073),(772,544967994196099094),(773,1017933926738862194),(774,30789479956497),(777,3154378769),(779,2250768520160596983833),(780,9335174029561080381554),(787,589330187723301519778324537516),(789,76171514195260713998024819),(791,1121520564580032626),(793,6899902034917157068915),(794,1135044010866090099),(795,517972787932479526),(796,124258908258418),(799,32989308600346),(802,157239759601690),(804,32038784983802034270830602),(805,8043618171436137005112),(807,6936818041062712983666),(808,1139547610090455154),(810,1099009712664731762),(812,9298276030114096889970),(814,264937304471315608136763785234),(816,265743168031686678),(817,9335169526508390031475),(818,139103120367769),(819,66527433523256),(824,62126433763345),(825,120410952753266),(826,1099002568590942322),(828,420),(833,8486322008206566809616),(845,1103501769634365555),(852,76171366540235082543718515),(853,563016481593196636),(857,623997044324487282064853745838),(858,11806956639300933353504),(859,1441220604195176480),(860,544997684231733304),(863,213856219643910),(864,76473192153257771737383027),(866,218254266155014),(867,213308745809960),(868,34456525915544702910005266),(869,222652312666118),(870,224851335921670),(871,224853617901608),(872,3449143),(873,37783101309046964621672465),(874,3514655),(875,3547451),(876,16174997679),(877,9335169523759611019379),(879,1697181528371671154694),(881,14698152093),(883,138550948626493),(886,139104932913266),(887,626472622134709627167352127603),(888,126458267304136),(889,3547423),(890,216057524879400),(891,121510464987250),(892,220455571390504),(893,61479310120983581885907971940762877992),(895,16107872413),(896,120960977617050),(899,3186987),(902,139103120392349),(903,990912328974811250),(905,68727060520977),(906,175925820325917),(908,1139547611030405333),(909,3186995),(911,11806461172968749006865),(912,32989308665882),(915,114859759901061978576609312),(917,3547447),(918,53801811172330366824841242),(920,175925887426585),(921,986391134678147211),(922,136349911810081),(923,128108541304966),(924,16979853469),(925,136355885244595),(927,16175128791),(930,1139547610090717298),(931,3547457),(932,122060220809351),(933,28110587807869520008265734),(934,1017933926738837618),(935,120410952876146),(936,224306009833544),(937,3318099),(940,1058448728715903022),(941,136901345615986),(942,33853944816850376856051752),(944,3187027),(945,1441220604195176496),(946,8486470650642897944723),(947,58830449360938),(948,3514711),(949,1062978718233084019),(950,815239503753166984),(952,139102919475354),(953,3514715),(955,8191345281055344517259),(956,1288077325875019802),(957,1824024375511933004),(958,222108463186019),(961,3449191),(962,1277985),(963,9335169526510470668403),(969,3416427),(970,481918149437308975),(971,1751941487941246982),(972,2072814),(974,492749472607348385689250130003689879191592),(977,1139547609687883890),(978,139104932528242),(979,563012083009585200),(980,517946396431958042),(983,3416435),(984,3449203),(985,26391433527334),(992,3449209),(994,1139534962821079154),(995,5111781311226268831380321414512840),(996,8338910223695174844530),(998,563016481593032760),(999,68723436552224),(1000,119857237147681),(1001,50031738748942),(1002,623997044287575753677247668339),(1003,10470228001),(1005,1288061931168702486),(1006,9150584945999145271312),(1007,1441182670238515217),(1008,146093548989188213653976989702),(1011,842266599142613106),(1023,136351656902713),(1026,117659959230487),(1040,1080966175620202557),(1045,9150639005139001606187),(1048,517290348698313165347014245000251636678708),(1056,6936818044912748806259),(1061,981886985563209760),(1069,72543740513147204565860467),(1072,931005871798895159290219675704),(1073,517946946456313882),(1082,175925887369248),(1086,1441214007192444960),(1092,102265050628118),(1095,6863017558368448749683),(1096,1121528264047370354),(1097,626472622171607639805522198643),(1098,7785363769252576936051),(1101,569519521498012310903213572211),(1102,76171477238698530349047922),(1103,463901001343385614),(1106,11807033199947459985440),(1107,13872496542763753201752),(1108,1035947773545725979),(1110,4612231017761558331496),(1112,851280397144834163),(1113,11437499272096421175318),(1115,3099395317540793450536),(1116,1116994972370288697),(1117,3481959),(1118,131955691233424),(1119,9150404801457985888283),(1120,842273747041992818),(1121,544999334170386520),(1122,100617260548153),(1123,76473745587107379573063794),(1124,8634076146022420242579),(1126,157233317068817),(1128,11142297321521979711530),(1129,139104932921458),(1132,1139547611097440370),(1133,1441214006924009504),(1134,68723436568618),(1136,1103481976277581939),(1137,1135041810433212531),(1138,1040453574142926983),(1140,11142315338119512449038),(1142,846779546565034098),(1143,1396182408629731366),(1144,6899902032168378056819),(1146,999917328803635350),(1151,481917599077490714),(1153,14020088509751939129436),(1154,9335137999664885547210),(1155,1017931725836279922),(1157,1139513522008596634),(1158,10552519497145680920590),(1159,14430109856),(1161,102814874558598),(1163,3481903),(1167,1080995317913796655),(1169,999919528229126258),(1170,13872514559911175979064),(1172,13577366650333239574575),(1173,3547439),(1174,32989040082969),(1176,3416445),(1179,517973337956999210),(1180,1053968764360294442),(1181,70730646787462470421659686),(1182,120410953146515),(1184,108203325485551235583762470),(1185,990463861641951598581708652594),(1186,4243233054552609906714),(1188,14765203601),(1189,9335174018558178230304),(1191,562999985160183840),(1192,1040432130981970062),(1193,1441288224227385376),(1195,1035930179346415677),(1196,13208413754460270542886),(1198,1035930179346415643),(1199,842274297670213779),(1200,3481969),(1202,94905289007702009469853725),(1204,76171219038350535755694252),(1206,8634076146023963771018),(1208,1288059731944095769),(1209,1135026965347426336),(1210,8486484158686758821927),(1212,9866182799),(1214,79168058810400),(1216,100065758937114),(1217,16040878255),(1218,1918659564040838266886),(1219,32340684347767820887670790),(1220,11142315338119445266446),(1221,1117021357562339383),(1222,13651153631026661179442),(1223,6287829244992428595538186706436102),(1224,1121514516997619865),(1227,1117024661197946937),(1228,13208332681418425950255),(1230,1071985919098314891),(1234,1139543212648317098),(1237,1139544862318485724),(1238,8191322758108935299219),(1239,8191345281055680061587),(1244,424),(1249,138546586230899),(1250,11806479223651947700256),(1251,131951059410991),(1253,563016481593065532),(1255,2957639),(1256,14832853192),(1258,9335110971468977643707),(1259,563012079788089376),(1260,111834013960417611940257874),(1261,74962293218737005958660296),(1262,4462655056206179551408873255616652),(1266,1035927976699158551),(1268,16040943662),(1271,16710967353),(1272,15772401710),(1273,1121530463741853896),(1274,12765664863547799822362),(1277,1135043461982617789),(1278,14765711568),(1279,16174973137),(1282,14899847328),(1284,32038452901873012317683722),(1286,6368939076971017257972522568499240),(1290,544997681010171936),(1291,139104597270716),(1293,819734300642893839),(1294,851278746333962378),(1298,62126433886240),(1302,8634076146574324023500),(1303,1139514622124163105),(1304,122059280818321),(1306,136905573720217),(1310,1040455773166362759),(1311,1139547610761625714),(1312,10552519497144875737120),(1319,1179681),(1320,10552519497145680920598),(1322,1396217593001820182),(1323,517964540790104090),(1327,1288149352677900310),(1332,1035949974516023496),(1334,1396163716999209010),(1335,62870636635062723996123271),(1336,138548935098401),(1340,15906619597),(1342,13208413754460270772294),(1344,116010826260627),(1358,8670969634171383144587),(1372,36573880323514957748928556),(1374,8634076146574324023435),(1375,9298001285247925452954),(1379,109413756493959),(1382,172627285393437),(1383,36573289955642605348159528),(1385,10551947485560401297437),(1389,9335151511563212128460),(1390,15090724729618744590346),(1391,224858516987944),(1395,8633923006042299809964),(1396,3911169165215450349574),(1397,1085489570752209041),(1400,2147663886),(1406,126458267320520),(1414,1666466560019808338),(1417,16912711741),(1418,1071953477867257895),(1421,37783101318056363772248104),(1422,1666430276203339874),(1438,1085494518957662409),(1440,12766281925974237085811),(1444,1819522973028483112),(1453,1085496717980950733),(1454,1630361895557636173),(1456,891425033308082321392344514600),(1458,8670969634721742938251),(1460,64987585052536518210691208),(1468,76473450479736795956920521),(1471,413),(1473,1058449279075721355),(1474,11806479223655571611689),(1488,72544146395566073649102998),(1491,1288061931168702478),(1495,117657945956491),(1496,4026990624),(1497,1139539913106481325),(1501,13208990287230585585702),(1506,136904701305001),(1519,1067475172176052429),(1528,136905573933257),(1533,224857711607857),(1534,13208413748962376736809),(1535,1288077325875019790),(1543,17531416866987303042629638),(1547,136904701190297),(1551,175925887434784),(1553,139104932520117),(1558,1080994218401956011),(1563,1085496717980688557),(1568,1071953480081825807),(1569,62476251402708055010567876863376916520),(1570,1441220608355901472),(1572,213308745850927),(1573,222657211752454),(1575,122059750965405),(1577,222104838873135),(1579,102816485294234),(1583,139102986346675),(1584,71939720181062681064751242),(1593,103366643761299),(1597,136904768422005),(1602,5111635216467800335646038409986182),(1603,1135011021960126620),(1613,1135039063399309484),(1617,31131758528153741401669642),(1620,164380478373928),(1622,9150620988537844391975),(1623,11437499272096421175334),(1625,6369444173129812637842476311650351),(1626,12765664862997775466522),(1636,139104932954293),(1637,1071985919098724522),(1638,9664061455),(1641,12483526683),(1646,164378196393990),(1650,9150638968851158327395),(1662,121510666264714),(1664,995415378779332754),(1665,9335169526511208620205),(1666,76473745650164370754699433),(1670,15772401839),(1672,1085498367650988208),(1673,15503966383),(1674,1139543212648005808),(1675,55919534564749182701256838),(1676,968374537145409671),(1677,8670987648018593210506),(1678,14315231909132372639788),(1686,9335151511563211866284),(1692,9187577553475172229330),(1695,14228791441),(1705,13577348635934797389872),(1706,13577348635934797389871),(1707,1135039612953878729),(1708,14430027926),(1712,1053963273782313164),(1713,132506051117268),(1723,1049465171914449106),(1727,7932928706946014584967),(1729,132505177284623),(1732,9187478466036227449016),(1739,16175055023),(1740,13208386729564038815782),(1747,9298276032309361516649),(1749,14462490573459618586630),(1757,120960977551514),(1758,968375087236792473),(1763,15973703895),(1764,139104060399804),(1766,842273747646120104),(1768,9150404784419448447030),(1781,515036255019335474890482483336),(1787,136903225057464),(1793,1058470170803429546),(1796,16322417233370934451429382),(1797,999919527893614667),(1798,968375087236792467),(1806,1139513522210095258),(1810,126456051392551),(1811,119857236893723),(1813,75264524642109965081100456),(1815,1085495069049110694),(1819,1121498023584923801),(1820,1396163716999208998),(1821,6125438744705404038538038238920710),(1827,118207768879242),(1836,126454038577185),(1838,136901614207129),(1842,56825417187140971892138077),(1844,1058470171944280203),(1845,747805852612901954708832616486),(1846,98967926202513),(1847,1040432681274515591),(1855,213858971246598),(1856,1085498367919128721),(1861,122056529387665),(1863,1396207697397170198),(1866,792729753094307879),(1867,122060019073169),(1869,139100905865373),(1876,120960507445393),(1880,13872496542763753201720),(1882,767614100285683728870908674075),(1883,136189122091238943172161781766),(1884,16624648692778191305195530),(1886,222654258888719),(1888,950361788171845811),(1900,9335137999664952344752),(1903,9335174029561348661427),(1905,1010267275345448851108805279782),(1906,7261399777570449922909246547361830),(1907,103916131229862),(1908,234214121812410383),(1912,101167352037399),(1914,1116992773615460380),(1920,1071953479478657070),(1927,842267148361449518),(1930,136902688047273),(1935,16643465271),(1946,1116992772810154000),(1950,1080983767806246939),(1952,16712007737),(1958,10469482555),(1960,136905372786872),(1962,767539751347786437475766157322),(1964,119857237680263),(1974,139104932765880),(1983,1116994424628740273),(1984,122056328028305),(1988,16644489273),(1990,1139540462795194525),(1991,111829881506892948957519927),(1996,108203104088588605979025455),(1999,8855491099955487432747),(2000,10552375365464662663200),(2002,138554573144173),(2007,1135026965348057115),(2009,9298212923639857995875),(2013,14631256091),(2028,842273747645841542),(2032,1360149213027319846),(2039,9335052420824926757018),(2047,76473450479738993235148974),(2048,7416487435122425118868),(2051,1245217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563650 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40538029004d 0x34607c81ea815b 0x14f403c836109e5 0x1afc36687750efe) (w 0x1cd47c0840a8403 0x443cb42d98002 0xb3c22381970eea 0xd8431480e309e6)) (q (w 0x8e429c89d900f2 0x109430086f30bf2 0x118c1ef877309a2 0x99a03cc13f14ae) (w 0x65c1fc8011097e 0x18043798447088a 0xf7c3b984d1084a 0x80211cca5708c6))) (q (q (w 0x3c413a88e900a2 0xa6c11c818b01ee 0x293c16c8079104e 0x1dcc3d784d1084a) (w 0xf7c0d08a571256 0x118c0cf80290c02 0x2144056883f027e 0x1e62a380a703be)) (q (w 0x2b60698f81100d 0x29c0d180790fa2 0x4fc0f540798002 0x77c42880f9107e) (w 0x21b41a0816c81a7 0x20bc07c80d31086 0x29c0ef885100f2 0x29e014885880f3)))) (q (q (q (w 0x209a00cc5f90031 0xc14666403b8076 0xdc7a6885f104e 0x3eec35a87d300aa) (w 0x29c3008747107e 0x12c43f6403790a6 0x212c0b4851900ab 0xdc30087471f12)) (q (w 0x3e044004037814e 0x68c0d287850fd6 0x9a053c001006e 0x1f7420540278002) (w 0x83c7c0880a81a7 0x2ebc77380d88317 0x64736806100da 0x17e41458c6112a2))) (q (q (w 0xb9c19a401983ce 0x2340cb800901c6 0x293c00c807d0116 0x1bcc0ef819903ce) (w 0x29c09f80070c02 0x6601b80790f0a 0x293c1c984b110bd 0x209c42b80d5200e)) (q (w 0x29c09f80070032 0x1e14056803700f2 0x6600080370346 0x1e12030c079000d) (w 0x1b600081a30316 0x143c045cd3f0a65 0xa1a046c00101ba 0xe4c3b1863f051e))))) (q (q (q (q (w 0x18043a385f910be 0x217a06cc07d027e 0x364413829b0352 0x21741a08e390386) (w 0x9c0368a4f011a 0x664053813f0236 0x20bc07c80790f0a 0x77c300872b10a2)) (q (w 0xa401b801900c2 0xdc0d18785015a 0x337411240198002 0x18600086b0806f) (w 0xe3c1c682a70269 0x23625887e480f3 0x192053c0f90c11 0x40cc835308ae))) (q (q (w 0x2b61628c4280cb 0x20bc12e816d0fd5 0x46e7a6810e81b3 0x5a65bf873d02d1) (w 0x52c271818f0245 0xb2c566414b8002 0x62e426883b1046 0x43c381231459)) (q (w 0x1142091c309167a 0x4689407980f2 0xe440178714831f 0x65e5bf873d025a) (w 0xa6c51281d50061 0x215c42c892b043e 0x151c0c788270c02 0x20fc189885d02b6)))) (q (q (q (w 0x63c41341d58052 0x360c1b18826831f 0x130c66641e780fa 0xf7c36a81951112) (w 0x39fc62442018002 0x21644eb885e841f 0x13d427b85e4844b 0x427c85308473)) (q (w 0x99e6ab89d084bb 0x6640cf86e3102d 0x7560ea801904eb 0x1e14143c1990e19) (w 0x13e4133428b8002 0x169a133c15b0032 0xe2c5d880bd117e 0x1624428849b142e))) (q (q (w 0x643c38123145a 0x413381d502b6 0x3bd40cb882e8247 0x99e0ea8bb10b4e) (w 0x20fa091c1230dce 0x1ffc1f482d982da 0x48c417814305c3 0x20fa091c00103aa)) (q (w 0xb82133c2671e9a 0x974133882f035e 0x20f2133c1d50032 0x62c170c45108c2) (w 0x52c004418b8dce 0x12f425c83e708f2 0x38c07c8851147a 0x28541a0882705b2)))))) (q (q (q (q (q (w 0x62c27d882f10ba 0x1b5c1338181093a 0x48c5bf86010e7a 0x7540ad80190612) (w 0x2cc32e41238002 0x4b456687db05e6 0x2ec40878ef503f6 0x1b5c1ef86d50dce)) (q (w 0x38c3a7414b8c02 0xd04053866110a2 0x48c41f882f10ba 0x2002053c1d50032) (w 0x3c7c06c816d056a 0x3e40d281a3105e 0x75441781df10a2 0x293a06cc019014e))) (q (q (w 0x1e1427d85170116 0x64053819901b2 0x224a00cc00102b6 0x400c847d1a1a) (w 0x29e1c8843c8117 0x209a06cc28f0409 0x285403c41239d2a 0x20d4165815f0682)) (q (w 0x1b445bf873d10e6 0x36f442840798cf2 0x8742e385a282db 0x62e65182da8303) (w 0x1e5409d8137058a 0x21fc413882b01aa 0x99e24688b683ab 0x87610e824f0b45)))) (q (q (q (w 0x1b2a16cc1f50a39 0x64c3b3800d0096 0xb3c1b5836907ea 0x1b3c0dc87bb091e) (w 0xf7c36a838d071e 0x202216dc6790f62 0xb9e000881b0286 0x16ec365807f0325)) (q (w 0xaac2ce80e701ca 0x1fea155c1b90d8e 0x4152811d823a 0x184c02b87fa85f7) (w 0xd3c02e82fb0556 0xe341c781431022 0x1cf442785fd0dce 0x41ef86d516fe))) (q (q (w 0x9b40248a0880af 0x50c4128397014e 0xd241a7834d1022 0x1b5402b8bb1021e) (w 0xbee000884f07be 0xbea17ec3e91165 0x22e42e85990116 0x200c17dc143102d)) (q (w 0xbfe1c8834f0002 0x1ff4155857105b1 0x177a16cc81d1036 0x42878d6307ae) (w 0xb6441786270603 0x2dfc39e85fd05fa 0x19e436883df0daa 0x17cc134805d051e))))) (q (q (q (q (w 0xb6600082fb1a06 0xbee29d821f0f39 0x2baa185c81d1036 0xbec3f9430d8002) (w 0xc2c287830d0fea 0xb644138299052a 0xe341c782ff00ba 0x17f442e838b0722)) (q (w 0x640d087930116 0xb3c32e42d9907e 0x29c6208ba685f7 0xf7c36a85f3102e) (w 0xab405342ff851e 0xbfc41382910616 0x43c1ef86d50bfa 0xab65d8834d0692))) (q (q (w 0x340c31383b30601 0x20bc14780190be6 0x209c14c832885ff 0xab4287830d05fe) (w 0x2ec40878451069e 0x1cf43c9883f05b2 0x217400c8b7f0342 0x1352156c0010116)) (q (w 0x20940968acd059e 0xd3c1a688110286 0x1b5c02b8bb10692 0x22c156884f0c02) (w 0x10aa02bc00110ba 0x354c23d808b84a2 0x15ac1a4834d0782 0x394076864a84a3)))) (q (q (q (w 0x2434275880101ce 0x1a8c258830514a2 0x146431d87eb142e 0xe2c128855510c2) (w 0x1b545bf87bf0f42 0x217402b884907be 0x3962cc8019108a 0x43c45c82a902c5)) (q (w 0x184c70440e79762 0x12c46a987eb0b86 0xd041a4834d0782 0x39c5bf87a11172) (w 0x210c12f81d281db 0x1fac37a8a170e06 0xa84153863b0c82 0x155402e88610a32))) (q (q (w 0x2504088801701da 0xe2c0728847038e 0x2174422884901ce 0x1b545bf87bf00ae) (w 0x19e43c183df0ed2 0x94440440e58032 0x206a073c34f101a 0x2082076c0010cca)) (q (w 0x39c076866504a2 0x14a073c0010b32 0x146428787f300ce 0x14e439881b1012) (w 0x441088db13e1 0x15c44e382aa80cf 0x3ac42068305101a 0x19c28786a30c76))))))) (q (q (q (q (q (q (w 0x2dfc3df873d00a6 0xe441c583df0daa 0x14e02e838f071a 0x199441085190119) (w 0xe44073805300cf 0x14e0008b7f0f42 0x1b54053803d174d 0x16f4259403d87be)) (q (w 0xf4182809481cf 0xaa414d82a10fc6 0xd341a78349101a 0x207c154808c812b) (w 0x341678036811b 0x2b3413682450092 0x1b5405387db174e 0xde30086d707be))) (q (q (w 0x25401b86650119 0x16640298bb1021e 0x39400c805710ba 0x184c0e940538002) (w 0x29f400b87e50e06 0x14ec4a084b10dea 0x1e0c4108957103a 0xd3440183410cf2)) (q (w 0x15ac23d4095869e 0xcac221885510b2 0xd3c1e08803012a 0xe341c88b7f0f42) (w 0x5c6d54095871e 0x14ec37a854b01db 0x15ac46d82a71282 0x4464108957103a)))) (q (q (q (w 0x271c3fb82a50555 0x1fca0b1c80d060a 0x39c353425f860a 0x15ac758863b0a5a) (w 0x143c0b1851904be 0x1e8439e82fd0222 0xf7c36a8b7f0f7e 0xe2c33c87830da2)) (q (w 0x1741c7838d0722 0x2540338001012a 0x29f2033c0010722 0x87414d86f501da) (w 0x2034404853b1282 0xbec01b40959016 0x1b5c046812d159a 0x2ec41a683490c02))) (q (q (w 0xd3404a8665021e 0x43c2288349069e 0x39402980671762 0x2dfc39e805710ba) (w 0x6843c986790f06 0x472029c0010032 0x1e8437382510a32 0x1664443887916fe)) (q (w 0x3e0440b40678002 0xaa401b88110ff6 0x19c5d8810f069e 0x213c00c885d0b32) (w 0x402b8053110e 0x74c14e844880cf 0x1d7c38185c107ee 0x1b3c37a8d5308f6))))) (q (q (q (q (w 0x1e841a0834d0782 0x221c300892b16fe 0xe3c1c680171102 0x170422e4095909e) (w 0xfe43a840e5821a 0x8547588bfb0926 0x1efc1c6809500ba 0x29f44a0884f16fe)) (q (w 0x1e0c43c88810a76 0x382204ac8870cf2 0x28941a4834d0542 0x2545d8810f08a2) (w 0x250453e801701ca 0x369c03388810a76 0x1e4c0298879110e 0x68439e87a10f06))) (q (q (w 0x217400c8b7f0cf2 0x39c296401780ae 0x2584758863b0d3e 0x307c3a087430f82) (w 0xaaa029c0010ad6 0x4fc4a78375048a 0x180436b83df0daa 0x1adc3e781fb0726)) (q (w 0x15e5bf873d0c0e 0x1fe4309829f0555 0x15c43684fb061a 0x208c0a1880f0c0e) (w 0x1f3c35b81fb006e 0x2dfc39e85fd109a 0xde00083df0daa 0x272c23a81fb0eb9)))) (q (q (q (w 0x20fc1c987cf0d6e 0x1f2c01b863d188a 0x17f400b8b7f0e7a 0x40a140378b32) (w 0x7ec1a382aa80cf 0x4b41ca8350812b 0x50c0a588230626 0x7541348095101e)) (q (w 0x1cf436b8793043a 0x6845d881fb0daa 0xf7c5bf853b0c02 0x213443f83930f9e) (w 0x5c344801910ee 0x25600080370bfa 0x1c7423a85c70df1 0xd340a182d10dce))) (q (q (w 0x434488b90682 0x17145ae86aa81cb 0x10341d1848b1572 0x2ec0728bb10f9a) (w 0x1ec43c98c450c4a 0x105439e87bf0f96 0x71c5bf86790342 0x39631e8845108e)) (q (w 0x6a073c0010a59 0xf7c36a814b03ce 0x200c2e680e70286 0x11d42de842d049e) (w 0x7ec1a4834f09d6 0x2ec44e587cb051e 0x17f43448b7f0f9e 0x25407283930c7a)))))) (q (q (q (q (q (w 0x400b8019006e 0x2564196898c8037 0x8fc25c83dd08b6 0x6e43bd8851020a) (w 0x22e41a685c90b96 0x22b462283370b4e 0x1efc3c187b1081a 0x2dfc33c856b0e7a)) (q (w 0x18f442288491186 0x1dec0b640378002 0x6e450683d3057e 0xe4c43989d70bfe) (w 0x310c0b64095849e 0x229c5068491057e 0x20bc04a85cd13ae 0x7ec30086d70f7e))) (q (q (w 0x2ec41a48341066e 0x11d412789cb085a 0x18f41c98b7f0f96 0x99a04ac7cf10ba) (w 0x21cc29d841503c6 0x93c40180950b7e 0xd241a78475085a 0x1efc3e5878303f6)) (q (w 0x19e43e78bb11396 0xdc1c9863d16fe 0x5c00c801b10ba 0x1a942ae86a2802f) (w 0x12c4218401b8716 0x184c3f140378ffa 0x401b830d0286 0x21440ba84f90152)))) (q (q (q (w 0x5c3b8845b030e 0xf7c3b4812d024e 0x3eec41f885d10be 0x1ff4046811a806f) (w 0x6bc4014095825a 0x21440ba80950dc6 0x1dc422d8017030e 0x21741ef8769024e)) (q (w 0x217c01b8fbb107e 0x2562198ada806f 0x26ac352830f1ffd 0xe641b740ed8ba6) (w 0xfd4300851900fe 0xf244ff89da821b 0x174c07689ab16f2 0x40208d970bde))) (q (q (w 0xe3c059818a81db 0x35447f8085071a 0x215442b8193043e 0x3561ef83f50daa) (w 0x1b5452084b10185 0x209c06a80ed07be 0x1fca06ac0011b2e 0x2142076c8090962)) (q (w 0x5c06a4111817a 0x1fc0be40d58032 0x6c25a805280ff 0x1e843df885910aa) (w 0x35400c804116fe 0x5c01b883f10ba 0x30c03f805480a7 0x3dc07880558326))))) (q (q (q (q (w 0xf7c1fa873d0daa 0x2174029885116fe 0x2152029c037107e 0x20bc22888590036) (w 0x1efc3d0873d0082 0x1dc428401b96fe 0x14c1ef86d50036 0x217406a80170032)) (q (w 0x3b200dc037107e 0xfd441a80e9021a 0x14e1ef86d50326 0x217a03fc4b10ffd) (w 0x38c491401b8036 0x217206ac00107ea 0x345bf873d00aa 0x3c41ef86d50326))) (q (q (w 0x217c1fa80d510a2 0x6c01b8017107e 0x3e43a788508037 0x3eec163883e806f) (w 0x6c34481690036 0x1afc629802480ab 0x1cf462280851d7a 0x3aa43f6402596fe)) (q (w 0x1c0442c84130e26 0x200c27d8143035e 0xd3c06ac001102e 0x49c0968bb110ba) (w 0x20fc1c98055002e 0x2cc16940558036 0x1c8431f81fb0692 0x21743e78bb107ea)))) (q (q (q (w 0x20fc02a83930626 0x156200bc01b002e 0x1b441d180b70392 0x15633c8bb10206) (w 0x1cf442e89c5105d 0x6c00b883f16fe 0x6e7c08e58802f 0x15ac4568b850159)) (q (w 0x270c42f898d09da 0x12c42318a5710b2 0x20fc4298855033a 0x3eec42e9007149e) (w 0x2dfc3df873d10a2 0x5c0ef86790f62 0xf1c6a940ad8032 0x3de45386b90d16))) (q (q (w 0x4361a4864704b1 0xf4c1e3868b08e1 0x20c426085730cce 0x1cb427784ed021a) (w 0x1b5c1c9809b057e 0x1cf43d087bf0f96 0x2dfc300887910e6 0x219407682e71152)) (q (w 0x77c428884510ee 0x68c0cf81a50032 0x34a08dc017015a 0x400b8785034a) (w 0x2004258884e81a7 0x4143411d8fd6 0x52e3c2885f0287 0x1d61c980750135)))))))) (q (q (q (q (q (q (q (w 0x26e00b819d10b1 0x1b5c0d08075107d 0x2b47dd814b0c02 0x4344184075802e) (w 0x3dc41f84c10726 0x214403a84ef09da 0x1f2c3df87a10e7a 0x34c04d814b16fe)) (q (w 0x214c00b81df0236 0x26e0a181ac80eb 0x26c3fd8f811021 0x1d40d181a50f0a) (w 0xa2204dc001002e 0x1d400b81ad0036 0x2c6a00dc0010032 0x22b41a484c1097e))) (q (q (w 0x2e142b58eb11186 0x18f400d8859107e 0x2dfc3df873d10a2 0x6b427d806503be) (w 0x217404d8075002e 0x104c69f80de8037 0x13ec0cc812709c6 0x30a032ca4f0002)) (q (w 0x6c0328a4f1f02 0x6b40ef83df0daa 0x5e0008075002e 0x2dfc3d0829708f5) (w 0x196153835c8037 0x19203ac04102ad 0x4dc6514065867a 0x4e442f409b8276)))) (q (q (q (w 0x46404c83da815b 0x345204cc47d16b6 0x3ffc4d2823d04a6 0x37e1ac888e81a7) (w 0x34c42b80211311 0x209c300892b107e 0x2624162809a8043 0x2641c988570f2a)) (q (w 0x49c09d802110be 0x2bc421c81930522 0xf7c36a883f08fa 0x11441386011256) (w 0x83a010c01710aa 0x9b446e863f058a 0x6ac42f83930f9e 0x1144138021010e))) (q (q (w 0xcca010c017107e 0x2b74071878f16c2 0x1e0c1ef86d515e2 0x148c19840458cf2) (w 0x116c31482bf06d6 0x2bc40c980e30972 0x19e43d883df0daa 0x1c427040998002)) (q (w 0x3fbc2ba85051d36 0x40e0812719a6 0x141403889dc8137 0xe2c7a684df028e) (w 0x7044c8809b045a 0x37c41f8c230466 0x24f42448009002e 0x8b409b86de80e3))))) (q (q (q (q (w 0x1c442f83930e26 0x215c29d80990506 0x122400480431cd2 0x20fc42a847d04d2) (w 0x2202021c93d10b2 0x237443c40718266 0x21c1c787e08133 0x25141328a250276)) (q (w 0x26e5bf873d00ca 0x27cc069c45b1619 0x1a7a07bc00114d2 0x18ec22d8adb17be) (w 0x3f2086c6250c52 0x12ec08540fd83ee 0x3f4191410b830e 0x3f616588b3026e))) (q (q (w 0xdb208dc4770d01 0x389419141438312 0x3bc0c183e2828f 0x2820a5c0f901ea) (w 0xf844c341638a0e 0x15b416682c302c6 0x73422583231276 0x1b44423882d108a)) (q (w 0x263a0b1c6790f06 0x5a602381cd010e 0x13412286cb0525 0x3d40c6889f0a06) (w 0x5a40ca416d81de 0x5a6379872b0322 0x5d607d8ae91f1d 0x5f67c781410ef9)))) (q (q (q (w 0x34e20c1c00111c9 0x408641898002 0x19447608744821b 0x116c70587668317) (w 0x433c87b10c52 0x65600085348323 0x23d20d1c0010a61 0x427441c98002)) (q (w 0x75600089ac83a7 0x28120f3c0010e91 0x4285420f8002 0x8760008b64842b) (w 0x29e2119c0010bb1 0x4627423d8002 0x93e00089ae847f 0x358a129c0011aed))) (q (q (w 0x44b642598002 0x99e0008a9c84bf 0x1aa2143c0011b11 0x47c042938002) (w 0xa76000889a852f 0x1dda14fc0011579 0x428a42a58002 0xab60008a308557)) (q (w 0x2e82162c0010905 0x423f42c78002 0xb4e00088c8859f 0x3a5a04ec0010139) (w 0x42d842d98002 0xbf60008e8a85f7 0xfa17fc0010af5 0x442d403f8002)))))) (q (q (q (q (q (w 0xc1600085fa8603 0x136a114c0010451 0x380c41340018002 0x8de11b88268617) (w 0x209a0f2c1e5104d 0xa044134235846a 0xac615888268503 0x209a13fc27f104d)) (q (w 0x260c413427d84fa 0xca63198826861f 0x209a195cd17104d 0x346c41341db83b6) (w 0xcc632a8826865b 0x38aa1a3cd19104d 0x9a43b2435384d2 0xd7e13486b286af))) (q (q (w 0x209a1b0c43f104d 0xc0c41343638db2 0xd9664288268607 0x2b9a1b5c41f104d) (w 0x1ccc413436d84d2 0xa8e151882686df 0x209a1bac4c9104d 0x9a42bf41ef83de)) (q (w 0x7c60f8882684d3 0x209a1cac64f104d 0x122441340df81be 0x10e0218826872f) (w 0x38ea1d7c1df10a1 0x73419180c501f6 0x19221dec3690767 0x211428188d10092)))) (q (q (q (w 0xe3c1d986fa878f 0xc417c83c70596 0x1cf414d8a2500ca 0x1804395892b16fe) (w 0x11c21d9c6790f62 0x3d042b482bb0116 0xa6c5bf87a10d12 0x2894032803105f2)) (q (w 0x1afa045cb7f0e7a 0x22c42c43c981f6 0x22e00b803b0b32 0x91c11380b319b9) (w 0xc741908049001a 0x73428188d1195e 0xe340e286fa8797 0x2114165838f195e))) (q (q (w 0xf3614d81130796 0xf6e1b882190df5 0x44e14d83cb0225 0x86419183c90d8d) (w 0xce441f82cb018a 0x23440248113067a 0xa6c2cc81cd0a06 0xcf419c83da8793)) (q (w 0x211416583cd0786 0x5c33585990792 0x1cf442c83af0d12 0x1b5c395892b16fe) (w 0xec33c87b10c02 0x184c08e408b8116 0xce41e3411d84c2 0x155414d8a2500ca))))) (q (q (q (q (w 0x24ac5bf873d1092 0x3435f42618c02 0x73428180c50646 0xdc410c86fb0d8e) (w 0xf0c19e83390046 0xb2c1d7829b079a 0x664018827a8433 0xcdc287840707d6)) (q (w 0x1e940ab861911a6 0x22e00b803b0116 0x153c044856918f5 0x356417783dd08b6) (w 0x1804395832301c6 0x214413dc6790f06 0x21e41d981cd06e3 0x19ac01889d7066e))) (q (q (w 0x6c417e43c38596 0x20fc099885e8363 0x1faa099c08b0b32 0x6640df81a505fa) (w 0xebc7d780d0837f 0xbf409f806a81a3 0x3441c988630376 0x22c01381bf04ea)) (q (w 0x346099806b8332 0x98404583c310b1 0x3462cc801701a2 0x31407d80230d7d) (w 0x342099c0a30646 0x442a7406b80d6 0x164436f85ff10aa 0x1f3c33c87830e26)))) (q (q (q (w 0xbc09d8af10672 0xe4c5bf873d0d6e 0xb2418b831510b2 0x180436b8339141a) (w 0x1cf435b87cf03f6 0x166442f839316fe 0x1ac00b808b0cd6 0x1040d14011907e)) (q (w 0xda068c0f910a2 0x9a201bc20101c6 0x3440d981af0dce 0x1cf401b8a5f07d2) (w 0xde30086f316fe 0x46035808b0022 0x6643c282fd149d 0xef2008c01100d7))) (q (q (w 0x17446882f9067a 0x1804395892b021e 0x4605580108117 0x204419f86170e61) (w 0x42068cb7f0e7a 0x7d409a401182b6 0x174657838f071a 0xb2c300872b1762)) (q (w 0x1b5c6598762826b 0x6ee1c987470e56 0x7d607d81cb0645 0x7ee7a88c171c6d) (w 0x13f2100c4230c71 0x604247426187ae 0xce43db87e10a76 0x29b473f813b01fa))))))) (q (q (q (q (q (q (w 0x1bcc07c8bff0ef2 0x6843c986010e56 0x3f633c87b10596 0x3e40e8813b03d5) (w 0xb2c1d786010e56 0x18940d087930302 0x1ec429d862908ce 0x6061d782cb0cf2)) (q (w 0x257419f81af1011 0x215c29d813500a6 0x21ca029c0110626 0x434029813585be) (w 0x19e43d8825d09f2 0x14e41f82cb0022 0x3f2086c53b10a9 0x21445ff82b3001e))) (q (q (w 0x2dfc39e80650312 0x116c300872b0de6 0x434312863b0c52 0xb2c33c87b100e2) (w 0x4400b88590cd6 0x1612007c053107e 0x14e33c87b10596 0x116c31d80170312)) (q (w 0x215c08686290c4a 0x20fc33c87b10596 0xa2c007c011001e 0x3f60df800e80e3) (w 0xa22086c18110bd 0x1b40868e59056a 0x44007807101fa 0x77c02980fc80e3)))) (q (q (q (w 0x3e008800f00e2 0x261c37c82cd1285 0xac7f082470506 0x15ac2b6887d0672) (w 0x211c4248555039a 0xc4c42281c70896 0x18044958b7f0e7a 0x4433c87b10f06)) (q (w 0xcdc1b8402b801e 0x21c41e683b3039a 0x1cac5bf873d10f6 0x3c01587b10596) (w 0x44300892b0cf2 0x21ec50a887f0cd6 0x32ba029c011001e 0x1e540e6822b0782))) (q (q (w 0x3e344ba40718596 0x6e40e585bd0282 0xc40328fe107fa 0x21cc03c89570536) (w 0xe2c1c6838f00e2 0x14c10f89450f2a 0x1cf4189802b0596 0x1cac4958b7f0f42)) (q (w 0xae344800f0c02 0x261c31482f70829 0x3ec0798fe10956 0x58c0e689990ada) (w 0x71c22588471092 0x18044958313108a 0x4433c87b10f06 0xd040894053801e))))) (q (q (q (q (w 0x1cf443d88710432 0x1b5c395892b16fe 0x4433c87b10c02 0xebc0298689001e) (w 0x279404b40798056 0x14c03c821f00e2 0x24ac189802b075e 0xae00786010e56)) (q (w 0xc4c43d83c30939 0x3c0088b7f0e7a 0x262029c83f0056 0x1c6165821f00e2) (w 0xe4c0e68133075d 0x220443880530376 0xac41f82cb00e2 0x24ac39586d7001e))) (q (q (w 0x63c007c0110c02 0x3cc2cf81748057 0x1ea40f58cb500a2 0xebc7c783df0ee6) (w 0x1fea028c6790f62 0x66453881a505fa 0x275c04d888080a7 0x221c160887a80f3)) (q (w 0xaa03cc2cb00f2 0x26c37d4099823a 0x236c5128339071e 0x19ac5bf873d00ca) (w 0x19e43d882cb0d12 0xe341c78eb88137 0x1e5475a813b026e 0x26c43d8f9f128a)))) (q (q (q (w 0x151c34480990596 0x24ac00780190e56 0x6601580110c02 0xac00c8079107d) (w 0xe8c1fe40198022 0x3cc75b40798b7e 0x25c7f0838d071e 0x5f40284047808e)) (q (w 0xebc33c87b110ce 0x1e5402388e880a3 0x974028821f128a 0x7d40cc892b0536) (w 0x44300872b0596 0xf140a14047875e 0x11c43d89450f2a 0x3c2a3883f0596))) (q (q (w 0x4401586011256 0x6640ca400f8032 0x212442789290886 0x645bf87a1108e) (w 0x3e0158011001e 0x11e00c801100d9 0x11c4a281430f29 0xb2c300892b0032)) (q (w 0x3c06d802b001e 0x180439586d70032 0x3b7c0c5400f8056 0x3c00883130ca2) (w 0x6418780608033 0x1e841fe402b802e 0x28945bf83390746 0x11e50a829b0062)))))) (q (q (q (q (q (w 0x13ec393817f10a1 0x65404084eb0dee 0x207a028c1af052e 0x144412881d0272) (w 0x20fc0078313032e 0x1f2c39e80170cd6 0xac30086f316fe 0x4e440640518022)) (q (w 0x14406881731016 0x20fc01580170cd6 0x1502028c011001e 0x4400780190dda) (w 0x3c01b8019802e 0x83c22c400f80a2 0x46c16c40379bee 0x11b427581a280a3))) (q (q (w 0x14c03683930b7e 0x20fc0d08931004e 0x44015800f0332 0x14c0d4806c8057) (w 0x3c00c883f0536 0x21a2040c02b0022 0x69c4b2880d056a 0x6a44e382fd103e)) (q (w 0x1b5c040888710f6 0x66401580190c02 0x3e008883f001e 0x660e1828f02d5) (w 0xc32015c0a9001d 0xb0c1d340818a1e 0x17418e824d052a 0x25e300872b1762)))) (q (q (q (w 0x26610d829111a1 0x17404b839d0b69 0x17f40e3858f1762 0x7343358689001e) (w 0x26433c87b10f06 0x211400b86011256 0x3d4204bc011108e 0x17c42af83530406)) (q (w 0x6402e409b8afa 0x1cac0978011195e 0x6600784c50c02 0x22c35f83c10045) (w 0x9ec42880fb018a 0x24ac0e683230146 0xb2c30086d70e56 0x25c015408b866e))) (q (q (w 0x255a00cc019012f 0x7345d887f30102 0x3c65780190fbe 0x18043958b7f0e7a) (w 0xe443ca4019812e 0xac045887105ce 0x25c1658019067e 0x6600b800f0022)) (q (w 0x23643288c5f0315 0x4418985410032 0xed200cc017001e 0xc4c00c857d03f6) (w 0xa2c00b800f025e 0x1741cf85b48033 0x1e0c5bf873d183e 0xcf477240818cf2))))) (q (q (q (q (w 0x73404c80810672 0x211c0e38845109e 0x1804495800f0bfa 0x4400c86790f06) (w 0x21c404581ba8103 0x20433580e48117 0x4400c800f109e 0x22c24e40818056)) (q (w 0xc4c04080711102 0x1cac4958b7f0e7a 0xac00880190c02 0x8c06286be8103) (w 0x6ec1c981cd0146 0x7d4038888110e2 0x2041d7883f0596 0x24ac39586d70056))) (q (q (w 0x4600880190c02 0x8e06880671049 0x5cc0cb801101a9 0x1adc1c9802f024e) (w 0x4641f8b7f0e7a 0x4440c8067100d 0x5cc35b802f027e 0x3c0cb80230726)) (q (w 0x20fc00c8b7f0e7a 0xb52008c00f033a 0xa4008401995be 0x47c16d400f801e) (w 0x22042b187ce8023 0xae1ec82608047 0x91415382f30079 0x29c08787211762)))) (q (q (q (w 0xd12017c12d0722 0x2894018892b071a 0x1e201ec29b0c02 0x34040ab407185f2) (w 0x206007882e80f3 0xa6c01889ef0575 0xbe017881c8117 0x16dc17f80d315b5)) (q (w 0x1ec407b83d501ce 0x10c04040978cf2 0x18dc287802e8087 0x70c01d89fd1276) (w 0xb3c24283dd0802 0xa746ac889508de 0xe5c06f82ef058e 0xbe02180170102))) (q (q (w 0x1bfc18082530909 0x2942051ca5100d2 0xe9417f89fd0a1e 0x38c08380a30e32) (w 0x20430086f3005e 0xbe42a8043002e 0x10e0d882b51f41 0x43a051c6010de6)) (q (w 0xaa428c853b0022 0x22ec3f688570e26 0x20fc05180119372 0xec01788510cd6) (w 0x1ff2051c855002e 0x8b437383910962 0x6c45288e2701d6 0x204053c6010de6))))))))) (q (q (q (q (q (q (q (q (w 0xbe051802f10a2 0xbc335803b0021 0x216442a8017107e 0x1fb47a686708023) (w 0x94c1938684805f 0xc3c3a781870e9a 0x10c42840a380c2 0x217a021c6010de6)) (q (w 0x4e415484fb1296 0x19ac3f6802f10ae 0xec0518043107e 0x21640088081002e) (w 0x22440208058805f 0x1fb436988568087 0x55c293885f107e 0x4401d80410086))) (q (q (w 0xbc0534059805e 0x37446340a38102 0x2144051883e814f 0x8a051c01700b2) (w 0x29c051883f015a 0x1504335802f00b2 0x216400880170076 0x333421c883e8023)) (q (w 0x8e00881b1138e 0x7441f8f4d1449 0x27f2008c0110046 0x34fa00ec18705fe) (w 0x1b9c19b83eb1eda 0x8e0d88a250062 0x1ff2017c18f0021 0x33340d880230366)))) (q (q (q (w 0x245c1a581f704ee 0x8e018829b1372 0x8c37d8a3f0449 0x87c1b483fd0b7a) (w 0xe2c1c68391071e 0x289401887cf007a 0x151c007829b107e 0x26e44b0866b0022)) (q (w 0xbc00b86790f62 0x794199401190b2 0x127c16c40238202 0xbf43eb8a351292) (w 0x4441780170332 0xd6c01b402f801e 0x5c0cc8063032a 0xbc0078011105e))) (q (q (w 0x3a008c029001f 0x1042e8402f8152 0x1fb415a8972806f 0x106c373810f0532) (w 0xbc033808106b6 0x174201ec00f002e 0x15c27588530042 0x20fc0cd885f0e4e)) (q (w 0x1f2c39e800f0bfa 0xf4401808116fe 0x6c43f64017802e 0xf7c36a8fa10c26) (w 0xf4017801710a2 0x3e007819d0022 0x1d12008c34902f5 0xd9c007401780f2))))) (q (q (q (q (w 0x23c426c81248043 0x1a74127402f801e 0x3c0178c73019e 0x109c1ce8512805f) (w 0x24dc22883a10ece 0x207c43d813517fa 0x1cf441c8873110a 0xf64dc88bb16fe)) (q (w 0x222a02bc38b055d 0x249202cc8770a0e 0x21fc440805b1316 0x16e5bf87bf106e) (w 0x97a02cc0591109 0x315c1c483290a22 0x14ec43c4079801e 0x28e16b800e8103))) (q (q (w 0x3a053c2dd001d 0xeac00740ad84ae 0x3461d4800e818b 0x3a069c231001d) (w 0x8dc00740d58476 0x37e183800e81b7 0x3a072c151001d 0x53400740f3829e)) (q (w 0x3ee1bf800e81ef 0x3a07ec37b001d 0x51400741018292 0x4361c0800e820f) (w 0x3a089c385001d 0xe0c007411b870e 0x4b61d8800e823b 0x89a099c389001d)))) (q (q (q (w 0x8416841378042 0x4ee172800e8273 0x3a09fc377001d 0xba40074141846a) (w 0x516171800e8287 0x3a0a4c379001d 0xdf4007414d875a 0x5464af800e829f)) (q (w 0x3a0b1c4a3001d 0x2e0c007416b843a 0x5d64ea800e82e7 0x3a0bdcbb3001d) (w 0x31cc007417d8fce 0x606317800e82ff 0x88a0c4c329001d 0xcb4007418b8042))) (q (q (w 0x69e6e6800e832f 0x39aa0d4c267001d 0x387400741bb8042 0x71e1ab800e837f) (w 0x3a0e5c89d001d 0x244c00741d1854a 0x7d61b0800e83d7 0x3a0fbcabf001d)) (q (w 0x210400741fb9182 0x83e3ac800e8407 0x3a10cc36b001d 0xdb4007421d85a6) (w 0x1be037800e843f 0x3a111c8ed001d 0x54c00742258996 0x27604e800e82a7)))))) (q (q (q (q (q (w 0x3a113c36f001d 0x156c007422b8b72 0x1ce039800e845b 0x3a118c44f001d) (w 0x84364423591e2 0x8ee61b800e846f 0x3a01cc039001d 0x241c0074245945e)) (q (w 0x93e151800e849b 0x3a129c021181d 0x324007425786ea 0x7be0f7800e8193) (w 0x3a12ecc57001d 0x8425242619e1e 0x7c60f8800e84cf 0x3a134c395001d))) (q (q (w 0x3f64007427b86aa 0xa8e220800e8513 0x3a052c0a5001d 0x57400742a5860a) (w 0x596010816482bb 0x3a0eec02103b9 0x8a400741e983d2 0xa9e485800e8453)) (q (w 0x152007c2bd001d 0x840b640558042 0x86010816882db 0x4b415285050b9d) (w 0x20e433887e882d3 0x2d40eb8628854b 0x802157c0ef0166 0x152100c26101be)))) (q (q (q (w 0x221c4cb877901f2 0x1bcc41c8873110a 0x52469640558c02 0x22159c3b90ca2) (w 0x9560c3825503ce 0xaee07e84d70f45 0xa7a091c07d0245 0x61c12a86690a7e)) (q (w 0xc8a12ac60b0cea 0x1bcc07c8bff0246 0x1bcc32241238e56 0xa3c1ae429f8c02) (w 0x2dfc39e829f0482 0xd640ec822c853f 0xb063ea822c857b 0x75c41e8dd10c45))) (q (q (w 0xb26672887683af 0xb2431e8fb310f1 0xb461c5810c8597 0x29e0a480a70ddd) (w 0x20e2057c28f015d 0x44a169c2e108a2 0xb5e16982d58716 0xb660a489fb0661)) (q (w 0x65a02bc0570225 0x34b216dc9e9133a 0x5fc08682dd91c2 0xb86123887485bf) (w 0xb8e57880f90549 0x65e16d8189032d 0x84617787190421 0xe640a5878903f1))))) (q (q (q (q (w 0xb6e7d2893883f3 0x1e3a0cbc47d032d 0xa8c130412b8256 0x49c09942e5827e) (w 0x1ce071807307ea 0xace054813f0565 0xb9e068814d0381 0x36c130847904bd)) (q (w 0x326c158839a85d3 0x704047877109ea 0x1bc10c847902a6 0x9744f4815d1996) (w 0x6241748079046a 0x1b0411e84f0811f 0x114402c415389f2 0x54c0eb80a900b6))) (q (q (w 0x1cf43d8811d0716 0x19e422d80cf08e6 0x36c130825f16fe 0x11f40478189042e) (w 0x23c01d8078811f 0x13e40f68dba811f 0x6444c6808082a7 0xb4c1c5811d057e)) (q (w 0x2dfc39e805b00b2 0x54c1b186790f62 0x97c162845b08d6 0x1411a821701b6) (w 0x1c0202cc189011e 0x93a040c4f50826 0x79c24385410352 0x23e04081870ee2)))) (q (q (q (w 0x2b6a0aec1410401 0x1e640e8873b098a 0x40a0c8c4f90ee2 0x1b8c0d787ff100a) (w 0xafc0478365105e 0x4cc0be80090322 0x9a401d854102ba 0xeec171419180b2)) (q (w 0x184262819100fa 0x9a41c5808f10a2 0x15040ae817d0012 0x39a0c8c0590076) (w 0x7466dd8421085e 0x27ec14241d789f2 0x20bc1a08a6c83db 0x217442886010e56))) (q (q (w 0xb6408e8201857e 0x23c04081d700c2 0x16401d81910006 0x1a7c04a8dba8103) (w 0x4ca04ac4f90152 0x16404780810402 0x2060a486ee80b3 0x1fe240807f183d)) (q (w 0x2dfc39e811d0716 0x2a442c80a70323 0x29e09f819704c2 0x1a2415381910079) (w 0xf445882dc807b 0x65c05380050152 0xf609f821700b2 0xf4053c21705b5))))))) (q (q (q (q (q (q (w 0x3c020c8c059032e 0x13144b485eb040e 0x3a0411e87c6840f 0x81c2c5897908ae) (w 0x2bc26289690bd6 0xf409f82610322 0x1640cb8b7f0e7a 0x29e0cb80a6815f)) (q (w 0x4741c58451105d 0x17ac0de885d05da 0x29c2628205051e 0x2dfc39e80af000a) (w 0x1640cb813f007a 0x16e16b805a807b 0x1fe5bf873d00fd 0x2be42c80a78716))) (q (q (w 0x1cf402d803d0226 0x217402c819716fe 0x216201ec0a9007a 0x2bc134405b80fe) (w 0x1a9411e8c2c80ff 0x2be0208859014e 0x2bc0c8c2010f91 0x36c2a0807f000a)) (q (w 0x27a03fc03d00b2 0x150c16c409f8e56 0x27c03e8b14815f 0x2144057882f17fe) (w 0x9a406f8261049a 0x5240f6409f8282 0x21542b5801a815f 0x2524073885d0886)))) (q (q (q (w 0x1ffc1f481028037 0x47415f882f0036 0x21640f38411015e 0xf7c36a809f0082) (w 0x36c2a0807f0c02 0x64200dc059007a 0x6c00280db0a82 0x18042a0803d013e)) (q (w 0x16403f83df0daa 0x1374134401b81b6 0x4840d780c0813f 0x8244528e471afe) (w 0x2bc0fa811d0416 0xa3c0a081e70822 0x17419c8b488183 0x217c625806510ea))) (q (q (w 0x214402a877910a6 0x20bc04f800b0182 0x1cf436a801b051e 0x16403f8b7f07be) (w 0x2a406d8541007a 0x8f4112400b80ae 0x6e16d84f90d4a 0x64c03e80d9040d)) (q (w 0x6a01ec3df0daa 0x2c0a782170152 0x33434d405581b6 0x15c0de803e80af) (w 0x14ac37784b10622 0xfc46ac403f9a5a 0x15e03482ad1eb2 0x1dc428803f05b5))))) (q (q (q (q (w 0xfa407183df0daa 0xfe09383f5105e 0xfc41eb85451a21 0x55406681d50e6e) (w 0xfc03384c51eb2 0xfd4428882f07d2 0xf7c36a805500ee 0x36c09f8141029e)) (q (w 0xfe0058127042e 0x4341c580a900b5 0xfc07984f9024a 0xe2c4a940558016) (w 0x20f4230883880b3 0x16402dc83b106e 0x25c424b40678716 0x92402d816702c2))) (q (q (w 0x1afc0c586e1048e 0x80c178801b0092 0xfd4157800d00ce 0x1b9439e81270326) (w 0x1ec41ef86d516fe 0x205c01f803b0cf2 0x16e00580f700aa 0x15402d81f10079)) (q (w 0xf600581270076 0x1640bf830105dd 0x214407183e900ae 0x49c03b882f07ea) (w 0x2dfc39e803f0016 0x2a401e83df0daa 0x1c3c2198d60807b 0x95450e84f90d4a)))) (q (q (q (w 0x39407b81870e9a 0x1560938110807f 0xf401d8541007e 0x1db432c403f8016) (w 0x35640d7801f0e72 0x20bc1fa80e307d2 0x49c126815504c2 0xf408880fb0282)) (q (w 0x2c093803f0a82 0x29c086401f8076 0x1a8c21d82ee80af 0x2164020805701fa) (w 0x49c1fa80e306c6 0x1660f6810c80af 0xcaa02dc1af0345 0x3841f890011efe))) (q (q (w 0x164056805b1eb2 0x20bc1f48d5902e2 0x64c071807d00ae 0x49c1ef86d507ea) (w 0xfc020801f0016 0xf401d8541049a 0x2e00581270222 0x6b200fc25b0489)) (q (w 0xa5c803403d81ee 0x1ac005403f949e 0x20bc74782408017 0x18043958af100fa) (w 0x61c1438afc80af 0x20bc1f4805680b7 0x194415d874480af 0x1bc017825680cf)))))) (q (q (q (q (q (w 0xbe06d820f0616 0x1e410b84f905b5 0x11f4017818903a2 0x53c00d402f8152) (w 0x6e017803b042e 0x215443a853b0ac5 0x27f404b8d3f026a 0xac300874700aa)) (q (w 0x7bc16f838b09f2 0x6c005802f0076 0x27f42db862a8037 0x38c17784d708d6) (w 0x6c093811107ea 0x44200dc02f0016 0x49c00d84c51b8e 0xb3c17f401b805e))) (q (q (w 0x39746f5402b8466 0x1014287868500f6 0x27f448783d50806 0x9f410a802b0de2) (w 0x7bc03087190502 0x4740ac8d2c805f 0x12c456987f080ab 0x3cf4401808d0552)) (q (w 0xe2c096892d021e 0xbc428811100aa 0xf7c36a800b105e 0x6240f7801b0076) (w 0xa3c091882e805f 0xe2c1778851021e 0x44c15f80c7019e 0x180401782350266)))) (q (q (q (w 0xac24d89f2805f 0x852015c23305fe 0x27f41eb86350806 0x48a015c02b0de2) (w 0x44c15f838b02ee 0xb6c10b86010266 0xbc0158851105e 0xbe00d803b0016)) (q (w 0x444093840f0421 0xbc093801b0016 0x154015811080ab 0x6c005802f024e) (w 0x19c04a401b8152 0x18418789e90772 0x65408b82aa8057 0x1d3c3a6805b0dee))) (q (q (w 0x2fc2017c01d030e 0x10bc11384590876 0x2a43808dbb03a2 0x9a202ac06113d2) (w 0xc0a0805f06ca 0x19f421d81d304be 0x13ec4e881f7080e 0x6044f48d3f00aa)) (q (w 0xac030830f06e6 0x70403d8a6e80ab 0x4fc0a0815d04fa 0xcc2f0405b861e) (w 0x44c1b283bf190e 0x37a019c1f700b6 0x7dc01983bb099a 0x397478a81c08067))))) (q (q (q (q (w 0x48c152405b827e 0x321c1c582bf0c02 0xcc0da805b0226 0x13ec27b89d103ee) (w 0x2a402a80e7032a 0xbc428802b0302 0x2c00d8061061e 0xce00e81108057)) (q (w 0x18e406f86730221 0xc3c093803309ae 0x6c01580e500c2 0x55c0be84168057) (w 0x2a4159874501ba 0xce030830f13d2 0xe2c0d7892d1005 0x27ca02ac11d03ee))) (q (q (w 0x154417405b97e2 0x27f417f805b0876 0x27ca02ac0410346 0x16e69f845308ee) (w 0x216442f82b9021d 0x98202fc11d0716 0x8340498057005a 0x164c10981af07da)) (q (w 0xcdc34288171bee 0x50c191831f0386 0x177431d805f057e 0x68c073805b117a) (w 0x2b4c300872b00fa 0x20bc1ef86d510a6 0x214415b8111031a 0xac4f4803300aa)))) (q (q (q (w 0x2a4030830f0302 0x37da016c00b0036 0x17c22c82bf14aa 0x1804395805b086e) (w 0x15e29f85dd0c76 0x3cf441289031039 0x16347a0831e80cf 0x5e402f81f5057e)) (q (w 0x65403381b1047e 0x14fc2ee863b00ae 0x214c569802d09d6 0x24c436a872b105e) (w 0x6841ef8601031a 0x15442882b70222 0x27a418781810152 0x6c015803300c2))) (q (q (w 0x85c089402d8016 0x6bc7ac83f08067 0x68c4fe8d590392 0x26041fa804101c6) (w 0xac01681270222 0xf1422f401b8036 0x9c03680530f4e 0x13ac0ca84430516)) (q (w 0x674015c1990346 0xb600d8275032e 0x293a029c19d0035 0xb40cc819500b6) (w 0x2e005801b00a6 0xcdc1a78dbd1005 0x6e08d838b1762 0x222016c1a70265)))))))) (q (q (q (q (q (q (w 0x116c15f86290596 0xba40a9825f068e 0x19e43d881190282 0x2da2029c00b011e) (w 0xfc40ec840505ce 0x8c0828d590666 0x2ec419b834f1006 0x14c42e81130716)) (q (w 0x14e00581df0232 0x1fd202ac14103ad 0xad41a887fb08c2 0x8c419a4057822a) (w 0x984144821d1502 0x50412f813f0016 0xb140e5405b8076 0x50402a805b000a))) (q (q (w 0xec02985410016 0x1dc439d8094800b 0x2044230880a80a7 0xd2415082a900ae) (w 0x2ec4087834d069e 0x4cc1c5805304ea 0x140fd885d0226 0x2c42c803b0626)) (q (w 0x28c040813a800b 0x1561978bb080a7 0xe2c0e081d9003e 0x14c08e81bf054e) (w 0x14e09f803b0016 0x15e10b803b05b5 0x150c057405b80a6 0x2c02d813b0446)))) (q (q (q (w 0x14e029803b0a82 0xa7200fc12d003d 0xd3c4018023020a 0xb545d84023866e) (w 0x6c0a2802300b7 0x6e0fd885d03be 0x1ec400d80910265 0x1402981fb0cf2)) (q (w 0xb6a002c00b0076 0xb940e082291846 0xaf401d8217027e 0xe4016401b8016) (w 0xae01d802a8047 0x4cc160833700b5 0x6c0fd80230056 0x2a40058005057a))) (q (q (w 0x372411e85e8800b 0x140a7813f0076 0xd1c70680088047 0x13ac4fa8850805b) (w 0x24e2029c3df0ee6 0x341fa405b8b7a 0x361ef86d50326 0x214c02d80530d49)) (q (w 0x85c093852b005a 0xec00580fb0282 0x8c002814f027e 0x1e6413f8302805b) (w 0x2c011802d0192 0x3ec0a0803b0a82 0xb602b8023800a 0xb40e580cb0011))))) (q (q (q (q (w 0xec2a0800b0046 0x8e05480050282 0xb605180fd0ddd 0x7040ec801f00a9) (w 0xb4086838b018a 0xe401d8023000a 0x103c0b1401f8016 0xb40ec81c0805b)) (q (w 0x7c05287c50f0a 0x1409385410072 0x7e01d800b0046 0x1d1c60f833705d5) (w 0x1409382d10c02 0x18a016c00b0046 0x70400481db006a 0x2c0b780d1029a))) (q (q (w 0x1408081070332 0xb40cf8817021a 0x3bc41fa402d8046 0x79401ac29f066e) (w 0x40414e8b4080a7 0x38c029828901ca 0x1dcc011812707ea 0xb4002814507be)) (q (w 0x1612029c00b003e 0xafc02981df007a 0x1433c87b1005a 0x150c02c402d8076) (w 0x2c00f802d0276 0x7e011803b0a82 0x7a011c0c50381 0x6e00d801f8152)))) (q (q (q (w 0xe2c5d880731189 0x434005801f0036 0xd2016c02b0036 0xe416083250056) (w 0x6c016813b034e 0x7c15e8005024e 0x160c780a90016 0x2164005ce251fc1)) (q (w 0x64a00dc9b9122e 0x1200fcaf102da 0x28941c580330016 0xae00289b9122e) (w 0xb61238ca90375 0xce1258ca904cd 0x216201ace3b021d 0x245c005402b8056))) (q (q (w 0xce418e400b9372 0x85c099403b8586 0x1a0c0d8881a807b 0xf2029c005039a) (w 0x14c1918fe1057e 0xebc07c819f034a 0x1b444dc8917105e 0xac01380050cf2)) (q (w 0x3b2015c0ab004f 0x57c1378af101d2 0x1cf465681cd0e3e 0x3af201ec00516fe) (w 0x21fc62988ef059a 0x156050863680a7 0x245c44f88d100a6 0x19e4368803b1372)))))) (q (q (q (w 0x3d414a898680a7 0x2bc4281801f055e 0xec3d883df0daa 0x163a02bc6790da2) (w 0x43c0af82470592 0x14c02b826d00ba 0x1ec44dc88bb0bfa 0x3af413c40538cf2)) (q (w 0xb3462980f5130e 0x23bc0af81f30642 0x21dc43881c10682 0x4bc01e803b00a6) (w 0x1b444dc89170d12 0x307a01ec0050cf2 0x1b6c1c5810f0022 0x24dc3b385bd084e))) (q (q (w 0x465bf873d0d12 0x15e138826b0025 0x9c015803d105d 0x109c35f8d1c8057) (w 0x9e449b8767039e 0xaa01ec9b9122e 0x7a015c0270356 0x57a00fc3df0daa)) (w 0x1b447c4803b1eaa 0x73402cc0850cf2 0x21740028599003e 0xb7))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990912328974418034),(2,46),(3,129208120197234),(5,1035927977437028394),(6,2147696647),(7,1139531114530275467),(8,344406965042992402324368240153852400451616),(9,1950085030084870158),(11,76473745587107379572523122),(12,37783064406563713448386600),(13,1080990366620311594),(14,1035948875272872050),(15,3911173644627768246286),(16,130870426294833415283015702),(17,139100905898152),(18,37783396186709775301599238),(19,131956831862938),(20,1974503),(21,76473044412653300257546272),(22,6125550162029170395355732733394982),(23,75264118791218499258073202),(24,62126165450784),(25,4021867618219371855882),(26,6125416460575734157064016155000838),(27,1085493968664977522),(28,16980041901),(29,1396179110094872614),(30,1382802750809044680330089144173297673814786058),(31,1286177),(32,121510666362994),(33,75264487744113822202470514),(34,250478230578380771200092570461841156849674),(35,37783101313562658608635936),(40,1121497473023615090),(41,2765620475704093335794492169065336954530611232),(42,37480943641132245744697382),(43,1950084480060678176),(44,5030488228454163185762287910912015),(45,74962071605540013333733408),(46,3758489632),(48,238),(50,1441214006856851488),(53,33),(56,7464236255425580095622086169927728),(57,1121496923938938912),(58,1139547609553887346),(68,63779392602162),(69,1121458434991317024),(76,11142315362309238022189),(77,9187564043226314096687),(78,1499250),(81,12282405043),(85,1974507),(94,100061396860954),(95,702640715096104976),(97,157244525314074),(105,15772000427),(106,15771984011),(107,16106528815),(114,14698111115),(133,1121523315506864242),(135,4026925088),(137,12617859226),(141,103366039781530),(143,1612345298024603689),(149,198463795191814),(151,139104395567159),(152,138555109056627),(153,11946770586),(155,1342130966025822218),(156,1378131176279400466),(161,12013690994),(163,93700237342093039540494358),(165,324298209524637706),(167,12684976283),(168,101167351931027),(171,139104932823154),(173,1925351),(175,66524144861216),(178,1072090531616979522691956654086),(180,139102919155869),(181,129207382007947),(184,118211795402866),(185,129205234016395),(186,1139539913509396685),(189,139103993299117),(193,127008022667399),(194,1117024661197414432),(195,120410953375858),(201,157232310468622),(205,139104932995255),(206,1974305),(208,416),(209,1802400),(211,100617327837352),(212,129207314825355),(216,1286289),(219,111234457600773039487164461),(220,222104838832168),(227,1035946124077326383),(238,4206249492763375951904),(240,14943150779229098213398),(241,113652235457531251960594505),(244,1139543212648317067),(245,10537361542),(252,7261399777570449922920242401697802),(271,1053945678844493871),(277,136901479964807),(278,136901547188390),(279,15053083657681976754216),(283,4206091864026900660242),(284,1040453024656056434),(285,132506923581613),(296,911161350079068966706804662329),(297,1992482575180009390086),(298,623996741834741925980799418482),(300,16175038676),(302,12148097178),(306,62125561348110),(313,50029926727699),(317,136901480063111),(321,517972787932028935),(326,58830448975883),(329,9298262513267900473459),(334,69521278376613707965841523),(337,136901479989383),(343,111834272426507672301527059),(346,14698094737),(347,117659958247438),(355,8855486620552029077654),(368,1441178272057876512),(375,14430126230),(381,968390481808908423),(388,15705333875),(431,623997044324487282064853745711),(440,616549754395036704839307771942),(460,213858702778378),(475,238047421792273),(487,1693419988130136120),(489,1693419988130267224),(495,428),(500,10200997911),(503,16979828889),(506,2147696662),(518,1693419988130267192),(522,63779392733266),(532,118211661160562),(552,1441218405239021600),(570,1711436585663037500),(574,15436898419),(586,247724370401951767),(599,968361891083722866),(600,16979796113),(603,27505128679287941568372758),(615,11437499269896189689875),(617,1121528813869965426),(626,79167991578646),(641,463901001410535438),(654,517972787999858726),(680,891425031574052344718489354278),(688,101712409255968),(742,33853944816841031007174696),(744,1085493968799195250),(755,563013732679901276),(768,432),(774,30789479956497),(777,3154378769),(795,517972787932479526),(808,1139547610090455154),(817,9335169526508390031475),(828,420),(833,8486322008206566809616),(853,563016481593196636),(863,213856219643910),(866,218254266155014),(869,222652312666118),(870,224851335921670),(872,3449143),(874,3514655),(886,139104932913266),(889,3547423),(890,216057524879400),(899,3186987),(908,1139547611030405333),(909,3186995),(917,3547447),(927,16175128791),(931,3547457),(933,28110587807869520008265734),(935,120410952876146),(937,3318099),(941,136901345615986),(944,3187027),(947,58830449360938),(949,1062978718233084019),(953,3514715),(961,3449191),(962,1277985),(969,3416427),(984,3449203),(985,26391433527334),(998,563016481593032760),(1082,175925887369248),(1086,1441214007192444960),(1103,463901001343385614),(1107,13872496542763753201752),(1117,3481959),(1126,157233317068817),(1133,1441214006924009504),(1137,1135041810433212531),(1143,1396182408629731366),(1154,9335137999664885547210),(1163,3481903),(1167,1080995317913796655),(1173,3547439),(1179,517973337956999210),(1180,1053968764360294442),(1214,79168058810400),(1218,1918659564040838266886),(1219,32340684347767820887670790),(1222,13651153631026661179442),(1228,13208332681418425950255),(1234,1139543212648317098),(1244,424),(1249,138546586230899),(1251,131951059410991),(1253,563016481593065532),(1255,2957639),(1278,14765711568),(1290,544997681010171936),(1293,819734300642893839),(1298,62126433886240),(1379,109413756493959),(1383,36573289955642605348159528),(1400,2147663886),(1417,16912711741),(1422,1666430276203339874),(1440,12766281925974237085811),(1456,891425033308082321392344514600),(1471,413),(1496,4026990624),(1501,13208990287230585585702),(1506,136904701305001),(1534,13208413748962376736809),(1535,1288077325875019790),(1547,136904701190297),(1551,175925887434784),(1570,1441220608355901472),(1572,213308745850927),(1573,222657211752454),(1577,222104838873135),(1613,1135039063399309484),(1617,31131758528153741401669642),(1636,139104932954293),(1638,9664061455),(1662,121510666264714),(1666,76473745650164370754699433),(1695,14228791441),(1706,13577348635934797389871),(1708,14430027926),(1740,13208386729564038815782),(1810,126456051392551),(1815,1085495069049110694),(1820,1396163716999208998),(1821,6125438744705404038538038238920710),(1827,118207768879242),(1842,56825417187140971892138077),(1847,1040432681274515591),(1886,222654258888719),(1900,9335137999664952344752),(1905,1010267275345448851108805279782),(1908,234214121812410383),(1946,1116992772810154000),(1960,136905372786872),(1988,16644489273),(1996,108203104088588605979025455),(2002,138554573144173),(2032,1360149213027319846),(2051,1245217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563650 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x103400cc3ff0031 0xd0422881f30f9a 0x21dc43c81c10c7a 0x2dfc39e87bf00b6) (w 0x9c11d802b0bfa 0x641e7405b88fa 0x1cf43df8451081a 0x16c41740198682)) (q (w 0xb0c19d831c80b7 0x1b2c5fe81b880bf 0x3d4110821b0a76 0x2bc444f801f055e) (w 0x17c3d889b91176 0x18e33c86d1039a 0x7f411086cd1dc5 0x140c44f82af01ea))) (q (q (w 0x153433c87b115e2 0x19e4dc88bb039a 0x1e343b08c4b08d1 0x122c1ff85770f12) (w 0xc6c3e6840d0112 0x2dfc3df81c50632 0x1032034c0f50c7a 0x9e44c3834303fa)) (q (w 0x17e034805f04ee 0x21740e6805900c5 0x57c14a801880c7 0x18c43b88790c7a) (w 0x660028b7f0bfa 0xa0c2e3804b1309 0x12e44f89370ece 0x272c23a842d0e95)))) (q (q (q (w 0x18e05d825305ea 0x18c0e780150c6d 0x1b545788193051a 0x1ec431287cb07be) (w 0x26e445d81e30cf2 0x20ba031cb7f0f7e 0xac013805b0032 0xcdc07c837080b7)) (q (w 0x1b440e6831d0646 0x38e2034c0050cf2 0x15441fd83e303fe 0x1b60e689990a9a) (w 0x356447183dd1775 0x38c07c885105de 0xd2037c005039a 0x21c35f833d1892))) (q (q (w 0x166400f8917010a 0xc8403482c3059a 0x1b444dc88bb00de 0x215400281cd0cf2) (w 0x19a01ac05b0056 0x12a033c01f0a76 0x2dc179811f130e 0x7e41fa83210646)) (q (w 0x14ec7cc863707f6 0x21c042885710be 0x19ac2fe81cd00ce 0x19e436889b91176) (w 0xac01a8855000a 0x8ba015c02700b6 0x541fd81fd0d9a 0xd631b851d04ee))))) (q (q (q (q (w 0x9c0ce802b105d 0x97410b801a804f 0x3f8200dc005004e 0x289446d833d005a) (w 0xfec0a5402b8536 0x12e0e687b2805b 0xafc08d838b10e9 0x1cf4025821700d2)) (q (w 0x51a02dc00516fe 0x312475e8399059a 0x9c178805b18a6 0x7c04286790da2) (w 0x16e002859910aa 0x2172034c0ef099d 0x166400f805b00b2 0x20bc0028855039a))) (q (q (w 0x14ec1708136803f 0x1c243ab878f00da 0x1a404386c50d9a 0x12433581cd0bfa) (w 0x1cf402585030093 0x1b444dc88bb16fe 0x6400288550cf2 0x19a02dc01b003e)) (q (w 0x17f417880691dd2 0x16c0e686790da2 0x6c01380190cd6 0x660028855003e) (w 0x12c281804900a5 0x26e445d8b7f0e7a 0x1a240e686790da2 0x16f413689388093)))) (q (q (q (w 0x143358cc900ce 0x1a2402480530bfa 0x9c42a81cd0032 0x20bc002801f0036) (w 0xca00cc01b033a 0x11c0058065073e 0x166443c8873144a 0x38ea005cb7f0e7a)) (q (w 0xec43e829b00ca 0x21400581cd10b2 0xfd4006819301de 0xf7c36a8019024e) (w 0x26e448b8b7f0e7a 0x1405586790da2 0x136467e400b905e 0x7a4482814f0d4a))) (q (q (w 0x11f42f789a50ba6 0xce418c8e3a801b 0x91c09b401b80ca 0x3af43858fe110fa) (w 0x64c0428e2510b2 0x1b5439e891701de 0xf7c5bf89b907ea 0x640938005001a)) (q (w 0x2e417800b0b32 0x215c7cc802d0c6d 0x64c0428855039a 0x1804379812707ea) (w 0x6400286790f06 0x2892005c82f0016 0x216406b88db0036 0x1cf404383f501de)))))) (q (q (q (q (q (w 0x36300892b16fe 0x663c681b70371 0x214c0898169102d 0x6475e81e10252) (w 0x289403283390716 0x1cf442c88db142a 0x18043798b7f0f42 0x151c006818d024e)) (q (w 0x57a00cc0050016 0x6e42e805904de 0x6a00fc26f0641 0x2c00280190136) (w 0x35c00940198612 0x9da013c0050c02 0xbc40e0402d892a 0x16f42d2804f130a))) (q (q (w 0x307c2c0838b1db2 0x70c18c826b1c5e 0xa4414785f1025e 0x261a019c005052a) (w 0xa5401982790076 0x1cf41848027005a 0x6843c9872b16fe 0x1449580f501de)) (q (w 0x2bc430086f30326 0x20bc005801910ae 0x107406a876a8033 0x2c0ad8018804f) (w 0x24ac06b802c8033 0x2ac002860115e2 0xc5405c80888067 0x1a340dc802b1d7a)))) (q (q (q (w 0x24ac2e5833d0672 0x11c0188a250e8e 0x151c42c8601001a 0xcc00c885f0156) (w 0x3600580050b32 0x216442f8fa5008d 0x1400c800b0a8e 0x17c42e402b801a)) (q (w 0x3d442b885f0262 0x2bc45ff819301de 0x24ac1ef86d50a8e 0x2dfc3df86010e56) (w 0x14184835f0bfa 0x2c015835f0036 0x3400283090032 0x3630987e88017))) (q (q (w 0x326a005c00b105d 0x354013811304c6 0x2c4a00cc16b01ca 0x341200dc38b02e6) (w 0xbec004800f06b2 0x71c23e81750e32 0x33f43b5400f800a 0xa8c069817b0bb6)) (q (w 0xa72013c1c70012 0x9c00180d500e6 0x56c00281c7001e 0xb1c33e40038016) (w 0x8ac13d81090526 0x140e380190012 0xb1c2b0867e801f 0x8ac13d81090526))))) (q (q (q (q (w 0x2406a80728033 0x71c0078019053a 0x14005815b0006 0x94442e400390b2) (w 0xc451287a110aa 0x1664002800f96fe 0x2164344815b0006 0x1a2400788588007)) (q (w 0x3562007c599000a 0x6c0048109158e 0x1d1c43e88db066e 0x71c00188590c02) (w 0xe0ad80050016 0x49c36280f107e9 0x91c09b81130e12 0x21404387b3042e))) (q (q (w 0x8b442882650386 0x289414d83370716 0x1442c85990062 0x307a00cc0030016) (w 0x3a00dc349073a 0x2b3a007c01902b6 0x229c2e485cb069a 0x4c46aa8c4500ba)) (q (w 0x35c42c885d10a2 0x1e843df885510be 0x3c3008b7f0e8e 0x56c00280030032) (w 0x28943d080708007 0x35c42b8b7f0062 0x8c10f400f90be 0x2f140078039034e)))) (q (q (q (w 0x19ac00180050a8e 0x247c030400f8016 0x3e0018005001e 0x242f381eb1cc9) (w 0x39bc4e1885f1626 0x200c25881510366 0x1fb419b834f0716 0x215c3098031144a)) (q (w 0xc002800b10ba 0x12c44014019801e 0x35541a787ed1f4a 0xc442a885d0c26) (w 0x3c00c8b7f0f42 0x1052001c003000a 0xc42c400f80c6 0x2a00cc0290007))) (q (q (w 0xf8a011c0030336 0x36642a883fb139e 0x14ec043826f0c6e 0xcd43218b1c804f) (w 0xa3401a81c31946 0x2bc40c980e30162 0x14ec1488295004e 0x180449583df0daa)) (q (w 0x9e33c87b10f06 0x1bd4116878b16c1 0xe8c1cf8337023e 0x1e0c335810f00ba) (w 0xd6c02240298cf2 0x64c075828d1006 0xf7c36a866b15e2 0x154409580c28057))))))) (q (q (q (q (q (q (w 0x2d04043826f056a 0x9c40b84a70056 0x1fb401481b1052a 0x14ec36a87730f06) (w 0x217c1ef86790c26 0x64011885510ae 0x2c002866b0156 0x9e2011c0030bfa)) (q (w 0x2ac0014027826e 0x2e405b898c8053 0xfd45788087004a 0x222015c6790f62) (w 0x92019c0b3016a 0x19044c34025810e 0x18dc15f80150c4a 0xf410b826b0266))) (q (q (w 0x2c41468291052a 0x2bc40c98013024e 0x1ec41ef86d50c02 0x15200ac53b0cf2) (w 0x366201ac26d04de 0x1894008866f00ae 0x198c10f82bf0146 0xd4087805d0716)) (q (w 0x217c42b853b002a 0x1e0c3d8885510ba 0x2c01486010cf2 0x6400280030bfa) (w 0x173435540118046 0x263423483d1091a 0x31243a9871b0272 0x4c148829518a6)))) (q (q (q (w 0x9a00ac747188a 0xa446248ca30e0e 0xf4a013c92b0026 0x263431284a90a92) (w 0x1c6c00a82790272 0x9c624813d009a 0xf7c36a81930026 0x1ec45bf87bf1256)) (q (w 0x18043a38c450cf2 0x3a009c02b0066 0x3e31e80130a76 0x3c01580330049) (w 0x1a2442a885d0262 0x1401180190022 0xc2fe800b0626 0x2e07882728007))) (q (q (w 0xc01f87850005 0x2ec405f87fa8007 0xc04e400f8c1a 0x200c19f882e8023) (w 0x5601086008027 0xc00cc1dd105d 0x864288013000a 0x1cfc011c01510a9)) (q (w 0x4c1f4803110b2 0x840028003105e 0x2009c011200e 0xda000c0030472) (w 0xc01140218006 0x540024023800a 0x6a472340158006 0xc00981870e9e))))) (q (q (q (q (w 0x3e40ad8022804f 0x9e417802710a2 0x2144011c0f90045 0xae1db87e88053) (w 0x216414d804312f9 0x56c018c0050006 0x56c014815b0042 0x612019c82f004e)) (q (w 0xc00280410ba2 0x9c0038029006b 0x1e41780330006 0x1a0c79a84b70fc9) (w 0x3fc17740278fe2 0xa600180130852 0x1e0358011000d 0x5a004c0e50011))) (q (q (w 0xc328814300ea 0x3e2400f815e802f 0x19e43688af110ba 0x7741a08876803f) (w 0xc3764015802a 0xde1f780128067 0x55a00ec0030039 0x1cfc0c240398006)) (q (w 0x77201dc033000a 0x3e457880831e6a 0xc002803b10a2 0x3401980130962) (w 0xce00984b1000a 0x5e01c84f9002d 0x3e40ee88cd1e69 0x141ef86d50006)))) (q (q (q (w 0x180400288510056 0x7627c801c8073 0x3bc4778295046d 0x1f940af801b0132) (w 0x1fcc01386830fea 0x2dfc39e80030ff2 0x26e448b86790da2 0xb4466401b800a)) (q (w 0x245c00d80830532 0x141ef86d51372 0x180401c801d0056 0x140198541002e) (w 0xdc00984b1000e 0xad42728004802f 0x214441780f90026 0x214200dc0030216))) (q (q (w 0x14425783370032 0x4c00180050366 0xcdc7a888588033 0x6bc002800f0116) (w 0x1044fe81a30886 0x6400980170006 0x7840dc400f8036 0x63419e83390fe2)) (q (w 0x17405e86d50106 0x271c1ef82b7105e 0x21440e0824309a6 0x305c00d8019001e) (w 0xc00980050eb6 0xa40048000801f 0x4a000c0130306 0x4004c039056a)))))) (q (q (q (w 0x7c4174001801e 0x34fc0b880e3000a 0x10400781b30a6e 0x4e00180010026) (w 0x614071817104b1 0x4020800f15e2 0x140098ccd0006 0x1407c801e8003)) (q (w 0x20bc007800110a2 0x3e001802e8003 0x3c42880230019 0x1c00280010a82) (w 0x84018400d8032 0x592006c001001a 0x286c043868301f2 0x3442882b70106))) (q (q (w 0x400180190c02 0x954004400d800a 0x1c2a080170006 0xd4003c001001a) (w 0x52004c001001a 0xe001800501f2 0x20cc41e800b0049 0x214415b80031076)) (q (w 0x400680070012 0x440358017000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h55 h59 h61 h79 h95 h96 h97 h103 h108 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u32 := (R (R (R Z4067 u39 39) u96 96) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2563650 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3924,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z997 82),(R u98 Z1826 98),Z2875⟩,⟨⟨(R u15 Z305 15),Z4161,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1171,(R Z2112 u97 97),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z546,(R u82 Z1319 82),Z2363,Z3498⟩,⟨Z720,(R (R Z1495 u95 95) u125 125),Z2680,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1039,(R (R Z1901 u97 97) u103 103),Z2912⟩,⟨Z392,(R u32 Z1197 32),(R u98 Z2161 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z615 u108 108),(R (R Z1366 u31 31) u59 59),(R u127 (R u112 Z2414 112) 127),Z3572⟩,⟨(R u15 Z782 15),(R u32 Z1514 32),(R (R Z2721 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4054,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1074 u81 81),(R u98 Z1950 98),Z2969⟩,⟨(R u65 Z440 65),Z1236,Z2231,Z3318⟩,⟨Z637,(R u32 Z1401 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3616⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u32 Z1617 32),Z2756,Z3860⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4114,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),Z2074,Z3010⟩,⟨(R Z510 u66 66),Z1271,(R Z2323 u125 125),Z3412⟩,⟨Z692,(R Z1441 u96 96),Z2643,Z3697⟩,⟨Z952,Z1766,Z2794,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3934,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1007 82),(R u98 Z1838 98),(R Z2883 u55 55)⟩,⟨⟨(R Z323 u39 39),Z4165,(R Z323 u39 39),(R Z323 u39 39)⟩,(R Z1179 u95 95),Z2117,Z3177⟩,⟨Z558,(R u82 Z1328 82),(R u112 Z2368 112),Z3521⟩,⟨(R u15 Z726 15),(R (R Z1499 u95 95) u125 125),Z2691,Z3793⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,(R u34 Z1912 34),(R (R Z2938 u59 59) u61 61)⟩,⟨Z402,(R u32 Z1202 32),Z2174,(R Z3229 u128 128)⟩,⟨(R u15 Z619 15),Z1375,(R u112 Z2470 112),Z3578⟩,⟨(R u32 Z791 32),Z1532,Z2729,Z3830⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4061,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1082 18),(R (R Z2033 u39 39) u48 48),(R Z2989 u50 50)⟩,⟨(R u65 Z447 65),Z1247,Z2285,Z3324⟩,⟨Z652,(R u32 Z1407 32),Z2598,Z3620⟩,⟨Z926,(R u32 (R Z1628 u31 31) 32),Z2767,Z3868⟩⟩,⟨⟨⟨Z262,Z4129,Z262,Z262⟩,Z1129,(R Z2086 u33 33),(R Z3017 u114 114)⟩,⟨(R u15 Z518 15),Z1280,(R Z2328 u125 125),Z3460⟩,⟨Z698,Z1452,Z2647,Z3722⟩,⟨Z962,Z1781,(R Z2802 u114 114),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3939,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),Z1860,Z2898⟩,⟨(R (R Z350 u79 79) u103 103),(R u32 Z1184 32),(R u34 Z2128 34),(R Z3199 u61 61)⟩,⟨(R Z563 u79 79),(R u82 Z1334 82),Z2374,Z3538⟩,⟨(R (R u15 Z747 15) u31 31),(R u32 Z1503 32),(R Z2695 u114 114),Z3801⟩⟩,⟨⟨⟨Z173,Z4039,Z173,Z173⟩,Z1058,(R u98 Z1936 98),Z2958⟩,⟨(R u1 Z417 1),Z1214,(R Z2195 u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z625,(R (R Z1390 u95 95) u123 123),(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3591⟩,⟨(R u112 Z818 112),Z1536,Z2739,Z3837⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4103 u39 39) u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),(R u112 Z2054 112),Z2994⟩,⟨(R Z483 u2 2),(R Z1256 u17 17),(R Z2302 u61 61),Z3333⟩,⟨Z664,Z1418,(R (R Z2620 u55 55) u59 59),Z3641⟩,⟨Z937,(R u34 Z1723 34),(R Z2779 u50 50),Z3876⟩⟩,⟨⟨⟨Z281,Z4153,Z281,Z281⟩,Z1141,Z2096,Z3091⟩,⟨(R u15 Z525 15),Z1288,Z2339,Z3465⟩,⟨Z704,(R (R Z1469 u31 31) u61 61),Z2656,Z3737⟩,⟨(R Z967 u81 81),(R (R Z1795 u97 97) u103 103),(R u127 Z2837 127),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3951,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1025,Z1887,(R Z2907 u128 128)⟩,⟨Z382,(R u32 Z1190 32),(R u98 Z2148 98),Z3221⟩,⟨Z599,Z1349,(R u63 Z2394 63),Z3546⟩,⟨Z777,Z1509,Z2700,Z3810⟩⟩,⟨⟨⟨Z184,Z4046,Z184,Z184⟩,Z1065,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z424 1),Z1227,(R (R Z2219 u108 108) u123 123),(R u63 Z3269 63)⟩,⟨(R u15 Z631 15),(R u32 Z1395 32),Z2488,Z3602⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1548 u96 96),(R Z2751 u125 125),Z3847⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4110 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),(R Z2060 u103 103),Z3001⟩,⟨Z497,Z1264,Z2311,Z3341⟩,⟨(R Z668 u79 79),Z1429,Z2630,Z3661⟩,⟨Z948,(R u98 Z1739 98),Z2787,Z3882⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4157,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2103,(R Z3096 u59 59)⟩,⟨(R u15 Z531 15),(R u18 Z1299 18),(R u112 Z2358 112),Z3491⟩,⟨Z713,Z1478,(R Z2671 u50 50),Z3763⟩,⟨(R u18 Z974 18),(R u34 Z1801 34),(R u127 Z2850 127),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3928 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R u98 Z1828 98),Z2878⟩,⟨⟨(R u15 Z308 15),Z4162,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1176 u95 95),(R Z2114 u97 97),(R (R Z3121 u108 108) u123 123)⟩,⟨Z547,(R u82 Z1322 82),Z2364,Z3500⟩,⟨Z721,(R (R Z1496 u95 95) u125 125),Z2681,Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1044 u17 17),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61)⟩,⟨Z398,Z1198,(R u98 Z2163 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z616 u108 108),(R (R Z1367 u31 31) u59 59),(R u127 Z2420 127),Z3574⟩,⟨(R u32 (R u15 Z783 15) 32),(R u32 Z1515 32),(R (R Z2722 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,Z1076,Z2011,Z2972⟩,⟨(R u65 Z441 65),Z1239,Z2233,Z3319⟩,⟨Z638,Z1403,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3617⟩,⟨Z917,(R u32 Z1618 32),Z2757,Z3861⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4119,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),Z2076,(R Z3013 u114 114)⟩,⟨Z512,Z1273,(R Z2325 u125 125),Z3415⟩,⟨Z693,(R Z1442 u96 96),(R Z2644 u123 123),Z3704⟩,⟨Z953,(R (R Z1768 u33 33) u39 39),Z2795,Z3895⟩⟩⟩,⟨⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u82 Z1008 82),(R u98 Z1841 98),(R Z2884 u55 55)⟩,⟨⟨Z329,Z4167,Z329,Z329⟩,(R Z1180 u95 95),(R u34 Z2119 34),Z3194⟩,⟨(R Z559 u79 79),(R u82 Z1329 82),(R u112 Z2369 112),Z3524⟩,⟨(R u15 Z729 15),Z1500,Z2692,Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1052,(R u34 Z1917 34),Z2946⟩,⟨Z403,Z1205,Z2185,(R u63 Z3235 63)⟩,⟨(R u15 Z620 15),Z1381,(R u112 Z2476 112),Z3579⟩,⟨(R u32 Z794 32),Z1533,Z2732,Z3832⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4062,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R u112 Z2051 112),(R Z2990 u50 50)⟩,⟨(R u65 Z449 65),Z1248,(R Z2297 u61 61),Z3325⟩,⟨Z653,(R u32 Z1411 32),(R (R Z2615 u55 55) u59 59),Z3632⟩,⟨Z934,(R u32 (R Z1629 u31 31) 32),Z2768,Z3873⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4130,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1130,Z2091,Z3071⟩,⟨(R u15 Z519 15),(R Z1282 u81 81),Z2329,Z3462⟩,⟨Z700,Z1453,Z2652,Z3724⟩,⟨Z963,Z1792,(R Z2804 u114 114),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1012 82),Z1872,Z2901⟩,⟨(R (R Z351 u79 79) u103 103),Z1186,(R u34 Z2131 34),(R Z3200 u61 61)⟩,⟨(R Z564 u79 79),Z1341,Z2375,Z3539⟩,⟨(R (R u15 Z748 15) u31 31),(R u32 Z1504 32),(R Z2696 u114 114),Z3803⟩⟩,⟨⟨⟨Z174,Z4040,Z174,Z174⟩,Z1059,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z420 1),Z1215,(R Z2196 u59 59),(R u63 Z3265 63)⟩,⟨Z627,(R (R Z1392 u95 95) u123 123),(R (R u112 Z2485 112) u128 128),Z3593⟩,⟨(R u112 Z821 112),Z1545,(R Z2747 u125 125),Z3840⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4104 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1103 82),(R u112 Z2055 112),Z2995⟩,⟨Z486,(R Z1259 u17 17),Z2303,Z3335⟩,⟨(R Z665 u79 79),Z1423,Z2621,Z3642⟩,⟨(R Z938 u17 17),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2781,Z3879⟩⟩,⟨⟨⟨Z282,Z4154,Z282,Z282⟩,(R (R Z1151 u31 31) u55 55),Z2097,(R Z3092 u59 59)⟩,⟨Z528,(R u18 Z1290 18),(R Z2355 u48 48),Z3467⟩,⟨Z705,(R (R Z1470 u31 31) u61 61),Z2664,Z3739⟩,⟨Z970,(R (R Z1798 u97 97) u103 103),(R u127 Z2841 127),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3955,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1027,Z1888,(R Z2909 u128 128)⟩,⟨Z383,(R u32 Z1191 32),(R u98 Z2151 98),Z3222⟩,⟨Z612,Z1355,(R u63 (R u15 Z2398 15) 63),Z3553⟩,⟨(R u15 Z778 15),Z1510,Z2706,Z3813⟩⟩,⟨⟨⟨Z185,Z4048,Z185,Z185⟩,Z1069,(R u98 Z1944 98),Z2965⟩,⟨(R u1 Z426 1),(R Z1229 u96 96),(R (R Z2220 u108 108) u123 123),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u15 Z632 15),Z1398,Z2499,Z3613⟩,⟨(R u82 Z906 82),(R Z1549 u96 96),(R Z2752 u125 125),Z3849⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4111 u39 39) u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),Z2064,Z3003⟩,⟨Z498,Z1265,Z2313,Z3375⟩,⟨(R Z670 u79 79),Z1430,Z2633,Z3670⟩,⟨Z949,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2788,Z3883⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4158,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1156,Z2106,Z3112⟩,⟨Z532,(R u18 Z1303 18),(R u112 Z2359 112),Z3493⟩,⟨Z715,Z1479,(R Z2673 u50 50),Z3765⟩,⟨(R u18 Z981 18),(R u34 Z1802 34),(R Z2855 u103 103),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R u98 Z1829 98),(R Z2880 u55 55)⟩,⟨⟨(R u15 Z314 15),Z4163,(R u15 Z314 15),(R u15 Z314 15)⟩,(R Z1177 u95 95),(R Z2115 u97 97),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z548,(R u82 Z1323 82),Z2365,Z3505⟩,⟨Z722,(R (R Z1497 u95 95) u125 125),Z2682,Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3960,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1046 u17 17),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61)⟩,⟨Z400,(R u32 Z1199 32),(R Z2166 u108 108),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z617 u108 108),Z1369,(R u112 Z2463 112),Z3575⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 Z1516 32),(R (R Z2724 u55 55) u61 61),Z3828⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4059,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),Z2027,Z2977⟩,⟨(R u65 Z443 65),Z1242,Z2281,Z3321⟩,⟨Z650,Z1404,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3618⟩,⟨Z922,(R u32 Z1620 32),Z2761,Z3864⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z2077,(R Z3015 u114 114)⟩,⟨(R u15 Z513 15),Z1274,(R Z2326 u125 125),Z3451⟩,⟨Z694,(R Z1446 u96 96),(R Z2645 u123 123),Z3716⟩,⟨Z960,(R (R Z1769 u33 33) u39 39),Z2799,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3936,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),(R Z1850 u108 108),Z2891⟩,⟨Z332,(R Z1181 u95 95),(R u34 Z2122 34),Z3195⟩,⟨(R Z560 u79 79),(R u82 Z1331 82),(R u112 Z2370 112),Z3525⟩,⟨(R u15 Z735 15),(R u32 Z1501 32),Z2693,Z3799⟩⟩,⟨⟨⟨Z139,Z4034,Z139,Z139⟩,Z1053,(R u34 Z1922 34),Z2947⟩,⟨Z404,Z1211,(R Z2191 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z621 15),(R Z1388 u95 95),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3582⟩,⟨Z814,Z1534,Z2733,Z3833⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4063,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),(R u112 Z2052 112),(R Z2991 u50 50)⟩,⟨(R u65 Z450 65),Z1251,(R Z2299 u61 61),Z3327⟩,⟨Z654,(R u32 Z1412 32),(R (R Z2616 u55 55) u59 59),Z3635⟩,⟨Z935,(R u32 (R Z1630 u31 31) 32),(R Z2776 u50 50),Z3874⟩⟩,⟨⟨⟨Z275,Z4131,Z275,Z275⟩,Z1132,Z2093,Z3085⟩,⟨Z522,(R Z1285 u81 81),Z2335,Z3463⟩,⟨Z701,Z1455,Z2654,Z3733⟩,⟨(R Z964 u81 81),(R (R Z1793 u97 97) u103 103),(R Z2805 u114 114),(R (R Z3906 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1021,(R (R Z1875 u33 33) u39 39),Z2904⟩,⟨Z353,(R u32 Z1187 32),(R u34 Z2134 34),(R Z3201 u61 61)⟩,⟨Z565,Z1343,Z2380,Z3540⟩,⟨(R (R u15 Z749 15) u31 31),Z1506,(R Z2697 u114 114),Z3806⟩⟩,⟨⟨⟨Z175,Z4044,Z175,Z175⟩,Z1063,(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z421 1),Z1218,(R (R Z2217 u108 108) u123 123),(R u63 Z3266 63)⟩,⟨Z628,(R (R Z1393 u95 95) u123 123),(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3595⟩,⟨(R (R Z824 u79 79) u96 96),Z1546,(R Z2748 u125 125),Z3841⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4108 u39 39) u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1107 82),Z2056,Z2997⟩,⟨Z488,(R Z1260 u17 17),Z2307,Z3337⟩,⟨(R Z666 u79 79),Z1424,Z2623,Z3644⟩,⟨(R Z940 u17 17),(R u98 Z1735 98),Z2782,Z3880⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,(R (R Z1153 u31 31) u55 55),Z2100,(R Z3093 u59 59)⟩,⟨(R u15 Z529 15),(R u18 Z1293 18),(R u112 Z2356 112),Z3488⟩,⟨Z706,(R (R Z1471 u31 31) u61 61),Z2665,Z3742⟩,⟨(R u18 Z971 18),Z1799,(R u127 Z2843 127),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,Z1898,(R Z2910 u128 128)⟩,⟨Z386,Z1192,(R u98 Z2152 98),Z3223⟩,⟨(R Z613 u108 108),(R (R Z1363 u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3559⟩,⟨(R u15 Z779 15),(R u32 Z1512 32),Z2710,Z3817⟩⟩,⟨⟨⟨Z187,Z4049,Z187,Z187⟩,(R Z1070 u81 81),(R u98 Z1948 98),Z2966⟩,⟨(R u65 Z434 65),(R Z1230 u96 96),(R (R Z2221 u108 108) u123 123),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u15 Z633 15),(R u32 Z1399 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3614⟩,⟨(R u82 Z907 82),(R Z1550 u96 96),Z2753,Z3854⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4112 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),Z2065,Z3004⟩,⟨(R Z506 u66 66),Z1267,Z2315,Z3382⟩,⟨Z671,Z1436,(R Z2641 u123 123),Z3691⟩,⟨Z950,Z1746,Z2789,Z3884⟩⟩,⟨⟨⟨Z300,Z4159,Z300,Z300⟩,Z1159,Z2109,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z541,(R u18 Z1305 18),Z2361,Z3495⟩,⟨Z718,Z1481,Z2678,Z3773⟩,⟨(R u18 Z983 18),(R u34 Z1811 34),Z2859,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),(R u98 Z1837 98),(R Z2881 u55 55)⟩,⟨⟨(R u15 Z317 15),Z4164,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1178,(R Z2116 u97 97),(R (R Z3123 u108 108) u128 128)⟩,⟨Z554,(R u82 Z1325 82),(R u112 Z2367 112),Z3517⟩,⟨Z723,(R Z1498 u125 125),Z2690,Z3792⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4022 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1048 u17 17),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61)⟩,⟨Z401,(R u32 Z1200 32),Z2170,(R Z3228 u125 125)⟩,⟨Z618,Z1370,(R u112 Z2465 112),Z3577⟩,⟨(R u32 Z789 32),Z1525,(R (R Z2726 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4060,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),Z2030,Z2978⟩,⟨(R u65 Z446 65),Z1245,Z2283,Z3323⟩,⟨Z651,(R u32 Z1406 32),Z2594,Z3619⟩,⟨Z924,(R u32 Z1623 32),Z2762,Z3866⟩⟩,⟨⟨⟨Z244,Z4128,Z244,Z244⟩,Z1126,Z2080,(R Z3016 u114 114)⟩,⟨(R u15 Z517 15),Z1277,(R Z2327 u125 125),Z3456⟩,⟨Z695,Z1447,(R Z2646 u123 123),Z3718⟩,⟨Z961,Z1780,(R Z2800 u114 114),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3938,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1010 82),Z1852,Z2897⟩,⟨(R (R Z348 u79 79) u103 103),Z1182,(R u34 Z2125 34),(R Z3198 u61 61)⟩,⟨(R Z561 u79 79),(R u82 Z1332 82),(R u112 Z2371 112),Z3536⟩,⟨(R (R u15 Z745 15) u31 31),(R u32 Z1502 32),(R Z2694 u114 114),Z3800⟩⟩,⟨⟨⟨Z172,(R (R Z4038 u39 39) u103 103),Z172,Z172⟩,Z1057,(R u98 Z1932 98),Z2948⟩,⟨Z405,Z1212,(R Z2193 u59 59),(R u127 Z3260 127)⟩,⟨(R u15 Z622 15),(R (R Z1389 u95 95) u123 123),(R u112 (R Z2483 u108 108) 112),Z3589⟩,⟨(R u112 Z816 112),Z1535,Z2736,Z3835⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4064,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z2053,Z2992⟩,⟨(R u65 Z452 65),Z1254,(R Z2300 u61 61),Z3328⟩,⟨Z663,(R u32 Z1413 32),(R (R Z2619 u55 55) u59 59),Z3639⟩,⟨Z936,(R u32 (R Z1631 u31 31) 32),(R Z2778 u50 50),Z3875⟩⟩,⟨⟨⟨Z276,Z4132,Z276,Z276⟩,Z1135,Z2094,Z3086⟩,⟨(R u15 Z524 15),(R Z1286 u81 81),Z2337,Z3464⟩,⟨Z703,(R Z1468 u31 31),Z2655,Z3735⟩,⟨(R Z966 u81 81),(R (R Z1794 u97 97) u103 103),(R u127 Z2834 127),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z3949 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,Z1886,(R Z2906 u128 128)⟩,⟨Z356,Z1189,(R u34 Z2135 34),Z3220⟩,⟨Z597,Z1344,Z2382,Z3543⟩,⟨(R (R u15 Z750 15) u31 31),Z1507,(R Z2699 u114 114),Z3809⟩⟩,⟨⟨⟨Z176,Z4045,Z176,Z176⟩,Z1064,(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z423 1),Z1224,(R Z2218 u108 108),(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u15 Z630 15),Z1394,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3596⟩,⟨(R u18 Z890 18),(R Z1547 u96 96),(R Z2750 u125 125),Z3842⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4109 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),(R u112 Z2057 112),Z2998⟩,⟨Z489,Z1262,Z2309,Z3339⟩,⟨(R Z667 u79 79),Z1428,Z2624,Z3651⟩,⟨(R Z941 u17 17),(R u98 Z1736 98),Z2783,Z3881⟩⟩,⟨⟨⟨Z288,Z4156,Z288,Z288⟩,(R (R Z1154 u31 31) u55 55),Z2102,(R Z3094 u59 59)⟩,⟨(R u15 Z530 15),(R u18 Z1297 18),(R u112 Z2357 112),Z3489⟩,⟨Z707,(R (R Z1473 u31 31) u61 61),(R Z2670 u50 50),Z3756⟩,⟨(R u18 Z972 18),(R u34 Z1800 34),(R u127 Z2847 127),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,(R (R Z1900 u97 97) u103 103),(R Z2911 u128 128)⟩,⟨Z389,(R u32 Z1196 32),(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z614 u108 108),(R (R Z1364 u31 31) u59 59),(R u127 (R u112 Z2411 112) 127),Z3560⟩,⟨(R u32 (R u15 Z780 15) 32),(R u32 Z1513 32),Z2719,Z3823⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4053 u39 39) u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1072 u81 81),(R u98 Z1949 98),Z2968⟩,⟨(R u65 Z437 65),Z1235,Z2226,Z3317⟩,⟨(R u15 Z634 15),(R u32 Z1400 32),Z2525,Z3615⟩,⟨(R u82 Z910 82),(R Z1552 u96 96),Z2755,Z3858⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4113 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),Z2067,Z3007⟩,⟨(R Z509 u66 66),Z1268,Z2320,Z3385⟩,⟨Z674,Z1440,(R Z2642 u123 123),Z3696⟩,⟨Z951,Z1754,Z2793,Z3885⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4160,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1168,(R Z2111 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨Z542,(R u82 Z1316 82),Z2362,Z3496⟩,⟨Z719,Z1490,Z2679,Z3774⟩,⟨(R u18 Z985 18),(R u34 Z1813 34),Z2872,Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
