import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133055269191766) (lf 90119) (lf 90119)) (lf 6863008549520194945170) (lf 52232909840411) (lf 3326247)) (node (lf 954862087519273109) (lf 103916399648923) (lf 57731273482279) (lf 3457383)) (node (lf 103914654638229) (lf 127007486189767) (lf 9298240007368016167116) (lf 15369175064)) (node (lf 15637881001) (lf 133605361377491) (lf 13872528070710125199448) (lf 136351119769646))) (node (node (node (lf 11208351879) (lf 16241279077) (lf 11208351879) (lf 11208351879)) (lf 16443187381) (lf 1810525) (lf 3522871)) (node (lf 14429642899) (lf 68723570860061) (lf 62129454243881) (lf 3375473)) (node (lf 10805813401) (lf 50033081294923) (lf 7584194665) (lf 119857237147676)) (node (lf 8633913991695749628042) (lf 14832836821) (lf 14020102025498824900700) (lf 12482797626))) (node (node (node (lf 11476787339) (lf 136355548954736) (lf 11476787339) (lf 11476787339)) (lf 101167352037526) (lf 16980353181) (lf 3227973)) (node (lf 972878685320454294) (lf 175930450870328) (lf 1925227) (lf 3375481)) (node (lf 1482925) (lf 8634058124478159274122) (lf 134156727894226) (lf 13825064995)) (node (lf 20267261990) (lf 12617996332616565440534) (lf 8658067569) (lf 14630469699))) (node (node (lf 82814444134824463330082835) (lf 101717107875993) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 12550627475) (lf 1679555) (lf 1062978719843958954) (lf 3441023)) (node (lf 127005875314855) (lf 113813011087502) (lf 112434676557187076642734132) (lf 16643981347)) (node (lf 32439150206995) (lf 136903762043093) (lf 3547567) (lf 117661569302606)))) (node (node (node (node (lf 1335431) (lf 15369715802) (lf 1335431) (lf 1335431)) (lf 4094074931) (lf 12765570287955624935450) (lf 3408175)) (node (lf 30238247673863) (lf 103366643826858) (lf 1612345848116068390) (lf 3228009)) (node (lf 10805797015) (lf 127008023109831) (lf 1974507) (lf 133051108442136)) (node (lf 58827831877675) (lf 8043744303020015894674) (lf 13872528070709319761976) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 16912449637) (lf 13356032135) (lf 13356032135)) (lf 31339772698647) (lf 68725718491165) (lf 3506491)) (node (lf 14429905047) (lf 8389107741) (lf 13282196226605860028456) (lf 3482023)) (node (lf 811043) (lf 58829979607051) (lf 1990771) (lf 128653330300956)) (node (lf 7315365933) (lf 14832803989) (lf 139104664527069) (lf 119859250413626))) (node (node (node (lf 13624500363) (lf 138555109113976) (lf 13624500363) (lf 13624500363)) (lf 31339772813337) (lf 6376087639) (lf 3162443)) (node (lf 32437539397643) (lf 175930450870328) (lf 1630362445917470794) (lf 3539321)) (node (lf 1368103) (lf 761933) (lf 133605831098546) (lf 14630469667)) (node (lf 11745452199) (lf 118211661586583) (lf 1056881) (lf 15435874371))) (node (node (lf 12013723795) (lf 136901614182553) (lf 8929260084949279064226) (lf 3440987)) (node (lf 14698373275) (lf 1876169) (lf 62129722712109) (lf 85772107743256)) (node (lf 6715398561535624495238) (lf 925773) (lf 139104664576181) (lf 102266258800686)) (node (lf 63225610002451) (lf 14564384921) (lf 3490073) (lf 126457662455886)))) (node (node (node (node (lf 1597579) (lf 133055537627226) (lf 1597579) (lf 1597579)) (lf 7852236853) (lf 121510733439131) (lf 3522863)) (node (lf 47832446984199) (lf 102816283967642) (lf 15638257863) (lf 3441003)) (node (lf 87971266216078) (lf 8486430125394151096454) (lf 1925351) (lf 10940022812)) (node (lf 90068884478223274941366282) (lf 6241820755) (lf 136904835801273) (lf 12214640694))) (node (node (node (lf 1138699) (lf 133056342933606) (lf 1138699) (lf 1138699)) (lf 1396146124410372118) (lf 14832853149) (lf 3408193)) (node (lf 48932092846103) (lf 139100906021037) (lf 136905372803273) (lf 3424627)) (node (lf 1859747) (lf 129207314784459) (lf 1666395641519816786) (lf 138548935098396)) (node (lf 15906218155) (lf 52232641470535) (lf 139104597410012) (lf 131953878499386))) (node (node (lf 11745222795) (lf 66524279136281) (lf 1802456) (lf 3457359)) (node (lf 50031738707979) (lf 680003) (lf 15906726115) (lf 3391869)) (node (lf 30239724199943) (lf 15906611405) (lf 66528306159669) (lf 15435874339)) (node (lf 132503030849709) (lf 118761685827734) (lf 3227907) (lf 16107044931))) (node (node (lf 14161436819) (lf 33539064487979) (lf 860261) (lf 3318163)) (node (lf 1286173) (lf 1026937276964864194) (lf 110016824868412175078228012) (lf 100065759117336)) (node (lf 3825541159) (lf 63228026200147) (lf 9298276040563618513076) (lf 117659421818926)) (node (lf 102816619602099) (lf 14564368537) (lf 3178789) (lf 136353267253326)))) (node (node (node (node (lf 1105927) (lf 15704342629) (lf 1105927) (lf 1105927)) (lf 12685058227) (lf 990912328639266970) (lf 3359031)) (node (lf 14429659287) (lf 4094124061) (lf 15503777959) (lf 3178861)) (node (lf 10335993998) (lf 15638012103) (lf 1892527) (lf 10469531676)) (node (lf 102816082649227) (lf 102762974726248130400632852) (lf 136904768684216) (lf 131953610063926))) (node (node (node (lf 10403029131) (lf 133056611369066) (lf 10403029131) (lf 10403029131)) (lf 100617327796375) (lf 16980353237) (lf 3522881)) (node (lf 119309428072601) (lf 1135011022429913244) (lf 9150666052579048063144) (lf 3277173)) (node (lf 1482915) (lf 129207314768011) (lf 134706483716307) (lf 12215148598)) (node (lf 8707709976289488486540) (lf 12617996333166656897094) (lf 1139544861982818492) (lf 13825065027))) (node (node (lf 13892968591) (lf 8120639529) (lf 1769632) (lf 3359063)) (node (lf 14698127515) (lf 1728707) (lf 130307900137643) (lf 3539325)) (node (lf 88858040197222780681601030) (lf 1504253957890457670) (lf 68727597867061) (lf 16107044899)) (node (lf 131953275011240) (lf 48934106603545) (lf 3416479) (lf 16643981379))) (node (node (lf 29139004497941) (lf 1414163272303001626) (lf 1908965) (lf 3342691)) (node (lf 1279072875734867994) (lf 56630151012359) (lf 139104127639725) (lf 113259898847256)) (node (lf 12416524455) (lf 120410953392339) (lf 2039929) (lf 126455514972206)) (node (lf 102816619585683) (lf 9150562459341049888920) (lf 3309861) (lf 15369683030))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136353804124246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8929043885775664726162) (lf 50033349713947) (lf 3244331)) (node (lf 1237015) (lf 103916399583387) (lf 56631493189671) (lf 3506535)) (node (lf 121508719763613) (lf 113812943986823) (lf 9298240007368016167084) (lf 126454038577176)) (node (lf 1400875) (lf 120410953375891) (lf 13872528070710125199416) (lf 138550143057966))) (node (node (node (lf 13355835527) (lf 16242221170) (lf 13355835527) (lf 13355835527)) (lf 12685058197) (lf 51133398294557) (lf 3359035)) (node (lf 118209782145171) (lf 4094074909) (lf 66527500754985) (lf 3408241)) (node (lf 319523) (lf 58829979623499) (lf 1657395039200706664) (lf 10469810204)) (node (lf 1417261) (lf 16443449557) (lf 14020102025498824900668) (lf 13087752250))) (node (node (node (lf 13624270987) (lf 138554572243056) (lf 13624270987) (lf 13624270987)) (lf 100617260679318) (lf 139103053717661) (lf 3293509)) (node (lf 1269787) (lf 175930450870328) (lf 59930565173291) (lf 3408249)) (node (lf 1876141) (lf 1679437) (lf 134156727894194) (lf 13825761358)) (node (lf 166029410254886) (lf 119311441748167) (lf 1056893) (lf 14631329882))) (node (node (lf 10403094675) (lf 136901614297257) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 14698111123) (lf 1745091) (lf 1941613) (lf 3473791)) (node (lf 100617059360903) (lf 7583948877) (lf 139104933028083) (lf 16644333688)) (node (lf 63225878454323) (lf 119311441764505) (lf 3383707) (lf 119860592590926)))) (node (node (node (node (lf 1597575) (lf 126458467762266) (lf 1597575) (lf 1597575)) (lf 7852171315) (lf 12765561280206010400794) (lf 3440943)) (node (lf 47830433718279) (lf 103366643826842) (lf 1612345298024710182) (lf 3342697)) (node (lf 10805797007) (lf 118211393151111) (lf 1974503) (lf 136349643374616)) (node (lf 32438747488267) (lf 8929188018558074372242) (lf 136905641238745) (lf 113261912113206))) (node (node (node (lf 891803995751956615) (lf 16913309820) (lf 891803995751956615) (lf 891803995751956615)) (lf 1396146674501828646) (lf 14832853205) (lf 3522875)) (node (lf 118209782145159) (lf 103916399665309) (lf 136905372803303) (lf 3539313)) (node (lf 1368227) (lf 99739700883462732043010058) (lf 64329148555315) (lf 131951865233436)) (node (lf 1351139265865949226) (lf 1761367) (lf 139104664527037) (lf 15369453626))) (node (node (lf 95118293049483) (lf 3825655849) (lf 6376087631) (lf 3244363)) (node (lf 50029725442059) (lf 1597507) (lf 1630362445917470762) (lf 3187075)) (node (lf 30239724216359) (lf 893005) (lf 2007157) (lf 14631067738)) (node (lf 11745452175) (lf 118761685926086) (lf 3162371) (lf 15436636262))) (node (node (lf 14161207443) (lf 833265998702641304) (lf 8929278099347788546210) (lf 3473755)) (node (lf 120409073868947) (lf 1745101) (lf 68726792478765) (lf 10200834072)) (node (lf 8486285992611741450374) (lf 1728595) (lf 139104933028053) (lf 11677491246)) (node (lf 63225878437907) (lf 136903762043081) (lf 3522841) (lf 128656685744206)))) (node (node (node (node (lf 1335443) (lf 136354072559706) (lf 1335443) (lf 1335443)) (lf 7852171285) (lf 121510733373595) (lf 3162419)) (node (lf 10268893331) (lf 1548349) (lf 15504007367) (lf 3457387)) (node (lf 10738679958) (lf 8486466154191170060422) (lf 1925327) (lf 95667980976156)) (node (lf 102816082665643) (lf 7852433491) (lf 136905574121688) (lf 15369420854))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 101717107957927) (lf 139103053766869) (lf 3440961)) (node (lf 10330573028832560988180) (lf 139100906021021) (lf 136905372803241) (lf 3473779)) (node (lf 10773348927599370633250) (lf 120410282221707) (lf 1666395641519816754) (lf 11677319203)) (node (lf 12685025453) (lf 52232641470487) (lf 139104597409980) (lf 133053390143546))) (node (node (lf 13892706443) (lf 3825639449) (lf 14765719712) (lf 3490127)) (node (lf 10537361555) (lf 811075) (lf 15906726091) (lf 3416479)) (node (lf 56628540203047) (lf 1062970472097464460) (lf 68727329415253) (lf 15436374118)) (node (lf 97318457409704) (lf 118211594469526) (lf 3293443) (lf 16107724912))) (node (node (lf 7748434236364146507923) (lf 33539064422427) (lf 893029) (lf 3514795)) (node (lf 51129237069845) (lf 1630279) (lf 110016824881924623227781164) (lf 102264782405656)) (node (lf 7046766631) (lf 63228026216531) (lf 9150688575524852891828) (lf 119858445107246)) (node (lf 133602945179827) (lf 16711885001) (lf 3195173) (lf 138552290541646)))) (node (node (node (node (lf 2617434119) (lf 15705350250) (lf 2617434119) (lf 2617434119)) (lf 12148170901) (lf 120960977617050) (lf 3408183)) (node (lf 100615582834823) (lf 8389107771) (lf 1044962122311188646) (lf 3244397)) (node (lf 10805813401) (lf 15638143177) (lf 1695919) (lf 13087506460)) (node (lf 129205167055019) (lf 14564368595) (lf 1121530463204868280) (lf 133053121708086))) (node (node (node (lf 11476770955) (lf 136355146301546) (lf 11476770955) (lf 11476770955)) (lf 828762948696850582) (lf 14832803997) (lf 3547567)) (node (lf 828750302635278484) (lf 1135011022429847708) (lf 8855486620552901755048) (lf 3309941)) (node (lf 1417385) (lf 8043708269824413548682) (lf 134706483716275) (lf 12483584058)) (node (lf 1433647) (lf 12617996333166656897046) (lf 1056863) (lf 13826023502))) (node (node (lf 927837190347636870) (lf 8120639513) (lf 1859683) (lf 3408215)) (node (lf 102814874558611) (lf 1859779) (lf 15772442827) (lf 3359103)) (node (lf 88859811120682653817520134) (lf 113813078204559) (lf 66528305913909) (lf 16107462768)) (node (lf 1466419) (lf 66526426882073) (lf 3449251) (lf 16644595832))) (node (node (lf 46731190542357) (lf 1414163272302936090) (lf 1941733) (lf 3359079)) (node (lf 1279072875734867988) (lf 56630687883271) (lf 139104396091597) (lf 117657945423896)) (node (lf 15637749927) (lf 133605092925651) (lf 66528306077785) (lf 128654538260526)) (node (lf 133603213631667) (lf 1794139) (lf 3326245) (lf 126458199326806))))) (node (node (node (node (node (lf 1138823) (lf 138552827412566) (lf 1138823) (lf 1138823)) (lf 8929061900174174208146) (lf 12765570287955625001034) (lf 3391789)) (node (lf 30238247673875) (lf 102816351084699) (lf 1612345848116297798) (lf 3539303)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 8855504637150434525356) (lf 128653061865496)) (node (lf 32438747504683) (lf 133605092909203) (lf 13872528070710125068344) (lf 102266795671606))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 16443220149) (lf 68725718605853) (lf 3391803)) (node (lf 12282159239) (lf 4094009373) (lf 66528037642281) (lf 3441009)) (node (lf 352291) (lf 58829979639883) (lf 16175177905) (lf 15369207836)) (node (lf 4094009387) (lf 14564368533) (lf 14020102025498824769596) (lf 113262180548666))) (node (node (node (lf 11476885643) (lf 136355683172466) (lf 11476885643) (lf 11476885643)) (lf 1515577) (lf 139103053652125) (lf 3342661)) (node (lf 32437539397651) (lf 21475885116) (lf 59930564976683) (lf 3424633)) (node (lf 1876149) (lf 630859) (lf 134156727763122) (lf 14362001443)) (node (lf 11879702695) (lf 119311441748119) (lf 8658034801) (lf 1876035))) (node (node (lf 12013707411) (lf 136901614297241) (lf 133606435250403) (lf 3359067)) (node (lf 12550627467) (lf 1679561) (lf 68727060930667) (lf 3506559)) (node (lf 127005875364007) (lf 647245) (lf 136905641320629) (lf 16912769148)) (node (lf 32439284424723) (lf 14564384969) (lf 3522835) (lf 13825253454)))) (node (node (node (node (lf 1204363) (lf 128657491050586) (lf 1204363) (lf 1204363)) (lf 4094107701) (lf 12765570287405265141786) (lf 3457327)) (node (lf 47832447000599) (lf 103366643761306) (lf 15638257891) (lf 3359083)) (node (lf 10805764239) (lf 127008023044231) (lf 1974479) (lf 138548666662936)) (node (lf 58827831894059) (lf 8929206032956583854226) (lf 136905641238713) (lf 117659958689846))) (node (node (node (lf 204807) (lf 128658296356966) (lf 204807) (lf 204807)) (lf 1396146674501828630) (lf 14832853197) (lf 3350935)) (node (lf 7896026202252887867526) (lf 139100906021045) (lf 136904835915977) (lf 3359091)) (node (lf 1400995) (lf 120410416455883) (lf 64329148424243) (lf 133051376877596)) (node (lf 11879686315) (lf 52232775721043) (lf 139104664395965) (lf 126456320278586))) (node (node (lf 94568470126730) (lf 3825655833) (lf 6376054863) (lf 3408207)) (node (lf 50031738724379) (lf 581699) (lf 1630362445917274154) (lf 3219847)) (node (lf 56628003282983) (lf 14832738507) (lf 68727597867123) (lf 1876003)) (node (lf 11745419407) (lf 118761685926038) (lf 3187075) (lf 15704342595))) (node (node (lf 12013756563) (lf 1116994424494424216) (lf 1876069) (lf 3490139)) (node (lf 120409073868939) (lf 1876173) (lf 68727060930637) (lf 10939990040)) (node (lf 8486322021408760414342) (lf 50033618231379) (lf 139104933028021) (lf 13087653934)) (node (lf 92484965266054652776169490) (lf 119311441666201) (lf 3391773) (lf 131955220676686)))) (node (node (node (node (lf 1597587) (lf 138553095848026) (lf 1597587) (lf 1597587)) (lf 93091568025198314593337364) (lf 120410684874907) (lf 3309875)) (node (lf 10268893319) (lf 4094124085) (lf 15504007335) (lf 3506539)) (node (lf 10738679950) (lf 8486466157489704943750) (lf 1925295) (lf 100066027552796)) (node (lf 102815948431499) (lf 7852466261) (lf 136905574121656) (lf 126456051843126))) (node (node (node (lf 5033517067) (lf 138553901154406) (lf 5033517067) (lf 5033517067)) (lf 101717107957911) (lf 139103053766861) (lf 3473729)) (node (lf 101715631349911) (lf 139100905906333) (lf 136904835670185) (lf 3506547)) (node (lf 1384611) (lf 129207314800843) (lf 1666395641519685682) (lf 11678277678)) (node (lf 15906250925) (lf 47834326425623) (lf 139104597278908) (lf 136351925076026))) (node (node (lf 11745222791) (lf 8120639541) (lf 14765719712) (lf 3539279)) (node (lf 10537361547) (lf 1630403) (lf 15906726059) (lf 3441021)) (node (lf 56628003266567) (lf 1695823) (lf 68727329415221) (lf 15704342563)) (node (lf 131953275027628) (lf 1777753) (lf 3326211) (lf 16241279043))) (node (node (lf 15944596496403) (lf 32439015923739) (lf 958565) (lf 3162467)) (node (lf 1279055281468424212) (lf 56630687948871) (lf 139104396091627) (lf 10201096216)) (node (lf 7046897705) (lf 50033618214931) (lf 9298262528114529304756) (lf 11677769774)) (node (lf 133603213615283) (lf 14564270233) (lf 3227941) (lf 119861129461846)))) (node (node (node (node (lf 4764917767) (lf 16107044965) (lf 4764917767) (lf 4764917767)) (lf 16443154611) (lf 120960977551514) (lf 3424567)) (node (lf 118209782161559) (lf 68723570860085) (lf 1908841) (lf 3342701)) (node (lf 1319069) (lf 127557845983430) (lf 1080992568866095278) (lf 113260167282716)) (node (lf 129205167022219) (lf 14832804051) (lf 2072701) (lf 136351656640566))) (node (node (node (lf 13624254603) (lf 138554169589866) (lf 13624254603) (lf 13624254603)) (lf 101167352135846) (lf 16980353229) (lf 3178821)) (node (lf 972865490711134356) (lf 1135011022027194524) (lf 9150634525732254580904) (lf 3342709)) (node (lf 1482921) (lf 8634004080183119200394) (lf 134706483585203) (lf 1335363)) (node (lf 166029410254886) (lf 12617969311018801217558) (lf 25636634718) (lf 14362001475))) (node (node (lf 1204243) (lf 66524279021593) (lf 63229100089443) (lf 3424599)) (node (lf 102814874558603) (lf 1459221260487196738) (lf 15772442795) (lf 3383707)) (node (lf 100617059377319) (lf 13893197967) (lf 112434528969722038816768052) (lf 16241279011)) (node (lf 32439284441139) (lf 66526426865689) (lf 3482023) (lf 16912449603))) (node (node (lf 954862087250813074) (lf 1414162721943142426) (lf 2007269) (lf 3408231)) (node (lf 103914654638235) (lf 12027664488512300269574) (lf 139104396091565) (lf 119856968712216)) (node (lf 12416589993) (lf 118211795902611) (lf 66528305946681) (lf 131953073193006)) (node (lf 133602945163411) (lf 52233044189259) (lf 3211559) (lf 128657222615126))))) (node (node (node (node (node (lf 1204359) (lf 14630559834) (lf 1204359) (lf 1204359)) (lf 1482805) (lf 12765570287955625000986) (lf 3359023)) (node (lf 47830433718291) (lf 846779546229620890) (lf 1612345848116297766) (lf 3211625)) (node (lf 8117414157133615939724) (lf 118210990497927) (lf 9298226494919463764140) (lf 131951596797976)) (node (lf 58827026571307) (lf 133605361344659) (lf 13872496542763149099064) (lf 12214362166))) (node (node (node (lf 13355901063) (lf 16644874360) (lf 13355901063) (lf 13355901063)) (lf 1499191) (lf 68725718556701) (lf 3473723)) (node (lf 14429642887) (lf 8389107757) (lf 13282196222757368004648) (lf 3457393)) (node (lf 417827) (lf 50033081278475) (lf 132506990739632) (lf 126454307012636)) (node (lf 7315234859) (lf 16443482325) (lf 14020102025498287898684) (lf 117660227125306))) (node (node (node (lf 13624369291) (lf 138554706460786) (lf 13624369291) (lf 13624369291)) (lf 3825655861) (lf 9298154428528259072156) (lf 3211591)) (node (lf 50029725442067) (lf 21475885112) (lf 58830516477995) (lf 3449251)) (node (lf 1026919682631073954) (lf 6241755211) (lf 1099011914909499570) (lf 14362632278)) (node (lf 96218744414351) (lf 119311441649815) (lf 1056889) (lf 1876163))) (node (node (lf 10403111059) (lf 136901614280857) (lf 8634112179769926238370) (lf 3391835)) (node (lf 14698111115) (lf 1745097) (lf 62129722712141) (lf 3539327)) (node (lf 127005875298439) (lf 925775) (lf 139104664576213) (lf 100067235512366)) (node (lf 63225878470707) (lf 16711885015) (lf 3424537) (lf 15369617486)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 7852204085) (lf 121510733439179) (lf 3506479)) (node (lf 47832446984211) (lf 846779546229620890) (lf 128108608643271) (lf 3391851)) (node (lf 10403111055) (lf 7896134315035445444742) (lf 1974447) (lf 10469269532)) (node (lf 58827026554891) (lf 1744981) (lf 136905641107641) (lf 119858981978166))) (node (node (node (lf 335897) (lf 131956831289446) (lf 335897) (lf 335897)) (lf 1396146674501730326) (lf 16980353243) (lf 3375425)) (node (lf 3825410071) (lf 103916399599773) (lf 136904835915945) (lf 3391859)) (node (lf 1466531) (lf 113813212455051) (lf 63228563054643) (lf 136349911810076)) (node (lf 12684992683) (lf 52232775721031) (lf 139104127525053) (lf 128655343566906))) (node (node (lf 112160656171146) (lf 8120639543) (lf 14832836769) (lf 3440975)) (node (lf 50031738707987) (lf 614467) (lf 1630361895557480490) (lf 3375485)) (node (lf 56628540153895) (lf 15906480331) (lf 66528306159701) (lf 1876131)) (node (lf 792729753094504590) (lf 972895731106496662) (lf 3195139) (lf 15705071722))) (node (node (lf 14161240211) (lf 1531963) (lf 827491) (lf 3539291)) (node (lf 8043618171440365453450) (lf 1876181) (lf 68727060930605) (lf 95667712540696)) (node (lf 1384489) (lf 63227757764691) (lf 9298276040563618513108) (lf 113261375242286)) (node (lf 92487031319405306755432466) (lf 16711885013) (lf 3522845) (lf 133054732320846)))) (node (node (node (node (lf 873787397950750854) (lf 15436914790) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416622771) (lf 120960977617098) (lf 3391797)) (node (lf 12282175639) (lf 4094124077) (lf 127008828350631) (lf 3539307)) (node (lf 10738647182) (lf 14564270279) (lf 1892559) (lf 102265050841116)) (node (lf 129205167038635) (lf 7852499029) (lf 136905573990584) (lf 128655075131446))) (node (node (node (lf 9597722763) (lf 131957099724906) (lf 9597722763) (lf 9597722763)) (lf 101717107859607) (lf 139103053766813) (lf 3506497)) (node (lf 119307817394325) (lf 851282596235411612) (lf 9150666052579048063176) (lf 3539315)) (node (lf 1417379) (lf 120410416439435) (lf 1666395090623021106) (lf 12214255651)) (node (lf 15906349229) (lf 52232641372183) (lf 139104060407996) (lf 138550948364346))) (node (node (lf 13892706439) (lf 3825541145) (lf 1802400) (lf 3391829)) (node (lf 12550643867) (lf 1663171) (lf 130307900334251) (lf 3473789)) (node (lf 56628540137479) (lf 52232104534087) (lf 68727597867093) (lf 15704809578)) (node (lf 131953275027624) (lf 66526426882133) (lf 3350935) (lf 16241942642))) (node (node (lf 46732801122323) (lf 1414163272303001642) (lf 1876195) (lf 3309923)) (node (lf 10478164998020038606868) (lf 47834057990151) (lf 139104127639757) (lf 13087473688)) (node (lf 11879653543) (lf 63228026183699) (lf 9298276040562678857908) (lf 15369355310)) (node (lf 133602810945683) (lf 16711884953) (lf 3260709) (lf 14362124374)))) (node (node (node (node (lf 10134610055) (lf 16108003440) (lf 10134610055) (lf 10134610055)) (lf 12685090997) (lf 120410617757850) (lf 3473719)) (node (lf 12282159251) (lf 68723570860077) (lf 66528037642343) (lf 3285391)) (node (lf 1319065) (lf 1663051) (lf 1974385) (lf 117658213859356)) (node (lf 8633859947400709554314) (lf 16443416787) (lf 68727329366109) (lf 138550679928886))) (node (node (node (lf 10403045515) (lf 133057014022256) (lf 10403045515) (lf 10403045515)) (lf 101167352135830) (lf 14832738461) (lf 3195205)) (node (lf 972878684850667668) (lf 21475328056) (lf 9150666052578913616040) (lf 3252619)) (node (lf 1876137) (lf 8634058123378647646346) (lf 133605898215603) (lf 1597603)) (node (lf 20267261994) (lf 12617996333166656798742) (lf 8658067577) (lf 14362894422))) (node (node (lf 3422740499) (lf 136901614297269) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 120409073885339) (lf 1646787) (lf 129207851638955) (lf 3408255)) (node (lf 100616656707719) (lf 13893165199) (lf 112434676543674628493180980) (lf 16241680498)) (node (lf 63225610018867) (lf 14564384981) (lf 3514795) (lf 16913031292))) (node (node (lf 954862087519248530) (lf 103916399648939) (lf 1892455) (lf 3424615)) (node (lf 121506840682651) (lf 118211393167559) (lf 139104127393965) (lf 10201374744)) (node (lf 15637815465) (lf 133605361361107) (lf 66527500640313) (lf 133052584837166)) (node (lf 133603213598867) (lf 51133398278219) (lf 3309863) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1212425c3810795 0x121a426c2cd05a6 0x19ea427c1230252 0x2146317867b8dba) (w 0x18ba429c6c70c15 0x178431c48558dba 0x215e061828a8c73 0x18cc42cc6c70d89)) (q (w 0x1b1436386a490b7 0xfb61f682f08d4b 0x160242ec6dd0c0d 0x1b6c2de485f893e) (w 0x1b7436d48618bc6 0x219633d86c090c7 0xb1a433c6dd0c45 0x1b142ed88698c66))) (q (q (w 0x1774340486b8b0a 0x8fa437c48b10db 0x218c360487182f2 0x217c439c5bd10c7) (w 0x21de42a860690eb 0x105a43cc1c3058e 0x91411f487b866a 0x17d435f869a90fb)) (q (w 0x54c0de44f189e2 0x30c0c1828c8beb 0x22060fd828890ff 0x181e2f18607037d) (w 0x1caa441c6e50b79 0x54c0e048858532 0x22260c681be910f 0x222e09781ff002d)))) (q (q (q (w 0x22363fa83091015 0x462309c6cb0c25 0x93c115488f8152 0x224e14d82c09123) (w 0x148a44ac2210aed 0x1a942914897894a 0x16fc272849f0b12 0x126624c83d09133)) (q (w 0x80242bc29310ad 0x6c42d9489b842e 0x219c317489d835e 0x22861618277113f) (w 0x1162451c5630a89 0x26408b48a587ea 0x22a602c8114914f 0x22ae3df8747002d))) (q (q (w 0x2f61f480990179 0x1942456c5e30d9d 0xfdc2cd48af8d52 0x194e33986528b37) (w 0x18c2458c5db0c39 0xb14459c6d10da6 0x22de36e8664916b 0x18922efc5df0c51)) (q (w 0x177c33648b98da6 0x1f0c3a580168bbf 0x22ee45b86ce8e97 0x22f640a84491009) (w 0x22fe3b287df002d 0x1cee3d1873b002d 0x17ec16e85d70c89 0x1b8637085bc9183))))) (q (q (q (q (w 0xbc4461c43d08ad 0x231622c83f507e2 0x231e21e843905e1 0x232621a832d0839) (w 0x1fd21f1c3e307d9 0x23121f6c44b089a 0x1124465c7f90f7e 0x1d2c02987e2919b)) (q (w 0x23462178456919f 0x704469c5dd0c19 0x47c05e48d58c6a 0x11f415b85b2817b) (w 0x235e0a1814508f6 0x1e3a46cc85d0d9d 0x202246dc78d0892 0x5a46ec7f90892))) (q (q (w 0xb6420b474f8e9e 0x1b7430c48df85ae 0x238e42d858491c3 0x8bc472c8e10c5d) (w 0x11ec23e85b091cf 0x23ae363865c91d3 0x5a476c6dd0cb1 0x1b8a39cc7890e72)) (q (w 0x16f430688ef8d52 0x1842478c1c10c1b 0x23ce0e086118bc2 0x93c40148f58cc6) (w 0x10d417848f78f1a 0x23ee36986d091f3 0x196247ec17b028d 0x14c08a465990aa)))) (q (q (q (w 0x1d1c0a348ff81ca 0x18f416e47478ff2 0x11ec23e85b29203 0x20ac3b281469207) (w 0x4cc2eb85fa8ecb 0x17ee02881148baf 0x384482c0930225 0x24262b18596920f)) (q (w 0x159447e490b87ee 0x4ac2cb859908fa 0x243623e854291fb 0x462487c0410521) (w 0xe0c1e6491181d2 0x4ac09782429227 0x394070874a922b 0x14408c491781d2))) (q (q (w 0xf4a48dc0e51233 0x5a48ec2d505b2 0xb2248fc0e501c2 0x16408c492191ce) (w 0x13c627881329247 0x150a492c8b90c35 0x235416249278ac6 0x24ae36986669253)) (q (w 0x231c228492d8cb6 0x24c62cc84b1125f 0x164a499c5c71005 0x21b432f49358ac6) (w 0x214c30e49378912 0x24e611781c110a7 0xc4a49dc34d08ad 0xcdc20b431385aa)))))) (q (q (q (q (q (w 0x24fe1b9880a927b 0xa6439849419062 0x215436d49438536 0xaa44a2c5bd058a) (w 0x1eb414c8726928f 0x1cb414c87b29293 0x1c4c15487829297 0x1ca4154883c929b)) (q (w 0x254624f8488929f 0x254e39a876d002d 0x245648e8915002d 0x1d0e3dd8743002d) (w 0x150203fc21b00fd 0x5aa10dc47708fa 0x19cc372416b8256 0x11e423e85948dcb))) (q (q (w 0x255e0fc823e92ab 0x1a324acc5dd0d4d 0x256e360868d8dba 0xa844aec18d04f5) (w 0x16ec46a82c692bf 0x1ac24b1c15312c3 0x16ec16349658d8e 0x25a636e86ac92cf)) (q (w 0x5f40e9496b8c5e 0x25be45982c292db 0x54c40549718b4a 0x1a3436749738f1e) (w 0x186a4bbc4c912eb 0x76c144461b8da6 0x1ab24bdc18312f3 0x1b042c446ad915a)))) (q (q (q (w 0x16942ed86d4915b 0x87c14546c58d8a 0x23ec361497d842e 0x25fe2c185a10d87) (w 0xb0c4c0c89f04f1 0x70c429822a9307 0x67a4c2c1e7031a 0x261e1458291035e)) (q (w 0x26260298057123e 0x17c44c5c6cb0b95 0x63c4c6c1330006 0x153c2c2498f830e) (w 0x264e36986ae9323 0x26224cac9690d81 0x1b4c33e498983f2 0x21dc162467d8d5e))) (q (q (w 0x16ec14d8997837e 0x17342e580029333 0x173647d86a28b97 0x259a351c54d0a69) (w 0x266e30c85e30c5e 0x1b4c304499d845e 0xb124d0c625133f 0x22d42d249a38536)) (q (w 0x934127870a934b 0xb0c44f827a934f 0x26ae2dd829b1353 0x26b63da818d0f01) (w 0x106a4d7c24f0ecd 0x54c11749b181d2 0x17862f0862a9367 0x462315c54d0b49))))) (q (q (q (q (w 0x54c24549b58106 0x4c423b8468936f 0x26e602b811688d3 0x168a4ddc5dd0c3d) (w 0x93c16349bd89c6 0x22b624f88ac937f 0x18d24e0c49f0b11 0x152c2d849c38bba)) (q (w 0x16ec14c8982938b 0xb1c4e186a69307 0x270e14985b48d4f 0x249411549c78a96) (w 0x272e0f389829393 0x23e24e6c24f0fb5 0x1ac08944338866 0x273e1d1857291f3))) (q (q (w 0xb0c472c8e50459 0x274e10e85b493a3 0xa324e2c4e31389 0x3ac20d49d58822) (w 0x2766354869293af 0x276e2db82250b61 0x15ca4ddc9bb0d01 0x27762db85b1044a)) (q (w 0x13324efc1e704f1 0x138c2d849e1831a 0x2796369868e93c7 0xe2a4f3c54b0b65) (w 0x138c2db49e9873e 0x1ac4363869093d7 0x9da348c5310992 0x267c34746b18bc2)))) (q (q (q (w 0x27b60748290933f 0x16da4f7c1530455 0xb6420f49f1874e 0x152c2c249f385ae) (w 0x27de24e848493eb 0x27e62ec8609037d 0x1b2c32446af8d5e 0x192616e832b0c7a)) (q (w 0x254a4fdc54d0fe5 0x261a4fec05700b2 0x27fe1488987825a 0x2702500c3db0b11) (w 0x13942d34a038b76 0x15c0128118940b 0xbfc1ef82f0940f 0xf42504c3d3079a))) (q (q (w 0x1142505c3e505fe 0x122a506c39b073a 0x1a3c33f84cf06ae 0x182430585d90bb6) (w 0x70e22e818d0386 0x19fa1abc381083d 0x21c40b5467f8d8e 0x21c621684508d1f)) (q (w 0x10b41784a0f85e2 0x9401483d29423 0x28561d082f09427 0xd8250bc42d082d) (w 0xf4250cc0210052 0x38c08c4a1b8052 0x287e2078450943b 0x148a0ecc14103b1))))))) (q (q (q (q (q (q (w 0x130e0de84870986 0x28861ef83e505e1 0x115a511c30b07a5 0xfcc1784a25823a) (w 0x186e30d8666944f 0x148a4fcc9f90c49 0x9b2514c5a70b9a 0xd3420d4a2b8276)) (q (w 0x16144ca8534945b 0x219424349958a9a 0x28c61ce82f0945f 0x164c2cc82210ae9) (w 0x6f424084ca9467 0x1a8430486930a46 0x189c2f185d90bba 0x139413d86230c4a))) (q (q (w 0x17660c685bb0542 0x2842311c219056d 0xf6c2c246258856 0x75251ac54d0c4f) (w 0x11420eac1d70276 0x5f413541d79442 0x28e61e28450946f 0x8ba51dc8e10d41)) (q (w 0x164a4ddc4891376 0x166251ec49d0a96 0x1a042614a3f893a 0x176c2ee86a10c16) (w 0x186430e861f0bc6 0x16ec128849f045e 0x85c13544c382a6 0x165c0c084ba8bb7)))) (q (q (q (w 0x25dc2d345dd8b26 0x43c1b0461d8b76 0x169a4bbc2d5083e 0x63427281bf11b2) (w 0x130c3ed48d98b76 0x2641f387890dee 0x1f2c3e780830152 0x145c289891d0796)) (q (w 0x254c28687d305aa 0x1f0c22487bf0a36 0x130e0058011002a 0x29063a584491155) (w 0x90a521c17902d5 0x1bb400b4a458d1e 0xb6426146ed8dee 0x291e1f384588987))) (q (q (w 0x29263f3844b1011 0x292e2f186cf0b4d 0x18f2429c853045d 0x262e16e80031316) (w 0x2cc03d8075005a 0x146428a8466805b 0x7740f2898c949b 0x16b41128576949f)) (q (w 0x1fc4225881294a3 0x4d609a801694a7 0x29563a5844b0e85 0x295e2c9847d1465) (w 0x29663c7844b0f15 0x296e37c844b0df9 0x203a52ec45b0a85 0x7ec1214a5f86ce))))) (q (q (q (q (w 0x1f8c22487e094c3 0x14142d84a6387da 0xcfa532c2f10746 0x1f9a49dc5131276) (w 0x22aa533c7f9089a 0xb2534c743089a 0x7ec1484a6b86d2 0x2306460813294db)) (q (w 0x27e60c689f904f5 0x1eea537c3a30b61 0xbc4538c7bf089a 0x1ff2539c42b085a) (w 0x1dc253ac7eb089a 0x1fb253bc76f089a 0x1ea253cc7ff089a 0x1c7a53dc7a70892))) (q (q (w 0x1dfa53ec7f5019a 0x8bc0f3883102a6 0x18bc2f18619045a 0x130a2f1c5bb058e) (w 0x130e16b82d912ee 0x18663fd84491015 0x25de3b884490ee5 0x29fe37d84490df9)) (q (w 0x2a063b3824d0ddd 0x2a0412681530e05 0x169a541c22d0462 0x2a162dd84e5084a) (w 0x203a543c4b50b25 0xaf2544c7ff0892 0x119a545c5ad044a 0x1ac056446788ee)))) (q (q (q (w 0x2a3e20f8357151b 0x45a187c317061d 0xe041e64a9180a6 0x2a561b3877c9527) (w 0x144c2848a978ede 0x2a6e1d385409533 0xa644c0c9810589 0x247c06a87690e26)) (q (w 0x30c39a876d002e 0x241e08f89068e6b 0x164a48fc42f0b69 0x165a54ec4b507d6) (w 0x107a54fc5930302 0x7ec2a44a2d945a 0x16f443185849543 0x1b7a551c54d10c7))) (q (q (w 0x16f42028aa59256 0xc84193898a954f 0x2aae1f383cc9553 0x106c20b80470679) (w 0x170c15482c2955b 0x87429e8572955f 0x171c47182c29563 0x141e1a8850691c7)) (q (w 0x14da559c0e90515 0x199213ac4cf04ea 0xa42525c4051496 0x139426444df89be) (w 0xdd41b6898a956b 0xfd41f882f0956f 0x2aee12d82c69573 0x148a513c3ef144d)))))) (q (q (q (q (q (w 0x19aa55ec6dd0d42 0x1014349c6930d52 0xa2255fc325099e 0xf4a560c21d044a) (w 0x19cc35a4ac38612 0x150a562c66d0a62 0x36408a4ac783f6 0x2b2e0ed85449593)) (q (w 0x1974363864f06b1 0x2b360ce8a6c8cbb 0x5aa322c64505b9 0x1b943304acf82ee) (w 0x1b7c2de46e58b7a 0x1b4436986de95a3 0x1684569c5bd0da3 0x16f4477868095ab))) (q (q (w 0x1a063be849f090a 0x462477c09d0ddd 0x22cc2d34ad780a6 0x1986339866095b3) (w 0x1b462de86d10b4d 0x2b6e1d183a708a1 0x1b9a56ec11f08b1 0x16f413e8adf8bc2)) (q (w 0x1aa4328835895c3 0x1aa631c8aae8ca3 0x1b9c310c63b0c41 0x1c4a571c5bd045a) (w 0x9c1e64ae58542 0x2af436d4ae78796 0xa8413c4abd8b7a 0x2bae08f811295d3)))) (q (q (q (w 0xf2a576c3d508a1 0x1772577cae70622 0xf9c2284af187ce 0x2bd6012816a95e7) (w 0x1dba57bc23d047e 0x4f457a4af986ce 0x114257ac23d047e 0xf9c1788afb86a2)) (q (w 0x1b2c31e4afd86f6 0x121231ec2dd0cea 0x1ac11f4aff893e 0x15940f985429603) (w 0x190632082dc9607 0x164a582c2250515 0x158c2d84b078956 0x114421f894c9613))) (q (q (w 0x285e1988a169617 0x1212586c17b0975 0x190c16e4b0f88b6 0x2c4612d86ee8c87) (w 0x15042a4821d0aed 0x1b8e37185bc9627 0x121424581730951 0x2c561f38aee8953)) (q (w 0x107a336c6730cd9 0x2b7c2de4b1781da 0x199642a866495bf 0x1de242ac8750ef9) (w 0x21543bc46818d02 0x2c661ef8aee90ab 0x23ba56fcadf04f1 0x21ea477c9af04b6))))) (q (q (q (q (w 0x16c258dc9770856 0xf5422c4b1d8872 0x2c860618406963f 0x2a962de8aa5080d) (w 0x2c8e22b83a108b1 0xf2a592c8c70b61 0xfc08b4b278612 0x96c4714b298226)) (q (w 0x7ec4d782c29657 0x101c06687691616 0x1b74369862f0cce 0x10842de86db0dbe) (w 0x199e21e843f0e26 0x8f236dc24d058d 0x11a236ec23f004a 0x19403f446985b6))) (q (q (w 0x1fe098846680cb 0x5a2102c12f0409 0x11f42b741698256 0xe2616c838888cf) (w 0x15d22b7c47d0ae5 0x4c4235457388fa 0xc5616a831488d7 0xe32101c12f0405)) (q (w 0x4b40cf438d85b2 0xcee16b833a833f 0x5b21c5c2d90715 0xb54188416d8256) (w 0x15c623e85708623 0x2252100c12f0401 0x11f42bb457588fa 0x68609681a08aef)))) (q (q (q (w 0x141219fc2d7067d 0xb5c19e450588f6 0xd0616b8340867b 0x12da25cc4790971) (w 0x11e425d44b788f2 0x12fe23c84be8977 0x140a280c47b0a01 0x11e425e450388f6)) (q (w 0x1b7e097889a897b 0x27a244ac05313f9 0x11f44e7489b85b2 0x27a60988a4c939f) (w 0x2ac2187c2d5061d 0xe9c52849fd88fa 0x6460928190949b 0x157a42fc5c510bd))) (q (q (w 0xb3c195455f88ea 0x129e23884a68657 0x15722b0c4750ac1 0x49c0f7455d88ea) (w 0x7b609381ec83df 0x13ca0acc12302b1 0x48c0ad44f388e6 0xbf616682fc82b7)) (q (w 0x117a230c12908c1 0x4a4231445f8252 0x282648e8a0888c7 0x2aa24c7c125131d) (w 0xb4455b4a51859e 0x24c64aa89309553 0x2622558c5c3128d 0x174c00149898026)))))))) (q (q (q (q (q (q (q (w 0x17562ea80028ba7 0xa2e7c5cf0005 0x179403040038ba2 0x17462f8813280c3) (w 0x4ca2f2c5f30265 0x17e409945f18bee 0x6ae30281aa8267 0xb7210ac6170429)) (q (w 0x195c1cc42dd8c7e 0x16f637385bc8733 0x6aa2f6c6d30bd9 0x1b4c10a41ab8da6) (w 0xe663698398842b 0x17a22f3c6c70bcd 0x18ec2f545e98ce6 0x17be31d85ee8bd7))) (q (q (w 0x19d2030c63b00c1 0x1b342e745f38d96 0x179636685e48b9f 0x1a2216ec6cd05b9) (w 0x1afc00145f78d7e 0x17e635f86408007 0x174a2f8c69f0be1 0x19c432145d38ce2)) (q (w 0x180631686008c0b 0x5a2eac62d0ba9 0x4e400b412b8256 0x4c609880168273) (w 0x5a096c12d002d 0x4dc00b412f825e 0x185e39e8016826f 0x5a316c753002d)))) (q (q (q (w 0x1d6c00b463b8ebe 0x190638880168c7f 0x5a321c763002d 0x240a340178eae) (w 0x3e00781468013 0x51a009c013028d 0xb4c23041478e7e 0x117e169845e88c3)) (q (w 0x1182231c2d308c5 0x11bc22f446188de 0x118e237846288bf 0x1fa32bc7c70e9d) (w 0x11dc235467185b6 0x19ce23b89e888d7 0x293233ac39f13f9 0xb6c098468988fa))) (q (q (w 0x185e16586168263 0x18b20a3c7c7028d 0x1f5c31d462d8f96 0x18fe3e9863e8c77) (w 0x190a320c71b0c81 0x1f3c00b46438fb6 0x1a7e2e18892802f 0x262235fc2d71275)) (q (w 0xf5c30246c780b2 0x1b361a684508d97 0x1502369c0cd15d1 0x1b9e54c876d00fe) (w 0x1db43bb82f115b6 0x1cf64ac85228e23 0x1ddc1788a0d0e21 0x1c42a147118eda))))) (q (q (q (q (w 0x1d3e01082428e7f 0x1d4e0078009025d 0x1cfe2a0873f0711 0x1b4c389843f1449) (w 0x115a3abcad11172 0x3344c1475b887e 0x1d8e21084568ebf 0x19b408980c3080e)) (q (w 0x1afc1b047c79106 0x112c3b78a91112a 0xf143e386bf8ee6 0xdac3b984590786) (w 0x1f1e17580710712 0x462333c66708a1 0xc2c3b788950e6a 0x11441a683610792))) (q (q (w 0x199c225876f112a 0x199e03881db06d6 0x2abc16189c30f05 0x18e44d7811d0e26) (w 0xa6416147358b7a 0x474389825b1277 0x18e439a81fb0ed2 0x22643c147358b7a)) (q (w 0x1434592825b0efa 0x1dbc44a8361069e 0x113c37787350896 0x199c1ea83c307d2) (w 0x150c03883890f8e 0x1dec3b6807f0eee 0x1dcc38882eb1532 0xfe2333c6e70ef2)))) (q (q (q (w 0x199c3c04735823e 0x1f1e4958ad08ccf 0x1dbc4c4c325154d 0x27a622884210a1a) (w 0x112c4fec50d0edd 0x17741b589e9149b 0x27a654c877b0eee 0xeec0468a450ecd)) (q (w 0x1ac03888830cc2 0x25dc1c486ef000e 0xf541f383f70ee2 0x199c373836b13d2) (w 0x199e3b9871105d6 0x1e0c3be84fb1649 0x1db42df85c50dcf 0x170c3c149e98eee))) (q (q (w 0xe2457e8b25154f 0xbac3bb876d00e2 0x15042a189e90f02 0x199c54c876d00fe) (w 0x10f422846678e22 0x27a617587771626 0x169436c85ef01f1 0x10fc38982a1019a)) (q (w 0x27a255bc7830842 0x2a64388876d00fe 0x2b6e55d86ee93d3 0x25dc36483e90c72) (w 0x1de43be885510be 0x112c4a24ae987aa 0x16dc149850d0ede 0x2c4c21e8ae909f6)))))) (q (q (q (q (q (w 0xbac3b6807f0eee 0x1e042a58a990e22 0x27a63b9866713d2 0x230257ec6c310bd) (w 0x2645414b2d8946 0x21844bb83cd0106 0x1b4c3b481fb0ece 0x1b6436786210bc2)) (q (w 0x76c2b187830ee6 0x27a43b6807f0a92 0x1692369ca990cce 0x10fc38986d30552) (w 0x158c3c1854b0842 0x1144388866713d2 0xca427584c88da7 0x120c3028aa90266))) (q (q (w 0xdb40b8824902ae 0xeec5718231077e 0x18840fd8767011a 0x16f43b489e50cc2) (w 0x1bbc3ab8ad11106 0xf9c1fb877112ee 0x15240ed86d307aa 0x1fc399876b0eea)) (q (w 0x1c441a187790eda 0x1e0c54c877b0ee6 0x92633389e90ac6 0x8fc11e80a5159d) (w 0x10fc57285a48da7 0x1140cf47578842 0xa2c144814113d3 0x2a0e46386890aee)))) (q (q (q (w 0x2912521ca430485 0xaf2567c00700d6 0x1bc4ff4ae5835e 0x21843174b2f801a) (w 0x1db43bb8a829663 0x2a0c55b87689507 0xbac3bb876d118e 0x14f42a58a990ee6)) (q (w 0x1c44333824908a2 0x169442b84069507 0x218456886cf1256 0x1e0c58589a4956f) (w 0x2a0c2b184510842 0x2a0e333854b0e22 0x1614122823f135d 0x112c1e288610d82))) (q (q (w 0x1434597876f0712 0xbac57483d50ee6 0x2a0c3c082490a7a 0x1c4454c86670a96) (w 0xf0c1e286be9617 0x1b3c4308977070a 0x113c46387830eae 0x8fa35fc7770eda)) (q (w 0x1cd412289af078a 0xf5443086c10b0a 0x115c5748a4d0f02 0x1e0458587690d7e) (w 0x152c3b9871105d6 0x2a0c33382490a7a 0x23456787668d7f 0x1bbc44186610776))))) (q (q (q (q (w 0xfdc3b889770712 0x2a0c1ea86bf07ce 0xbac124836b0a7a 0x1e02124c6670e22) (w 0x158c55346bf8b8e 0x199c12486bf0eaf 0x47c59586ee8493 0x1e0458985b70526)) (q (w 0x199e2a0854b0eee 0x3a43b4829b04f1 0x1e0c53b8ad11172 0xf54333856315e6) (w 0xcb41a7845708a2 0x152420b80c303b6 0x1db403f8a2d0a82 0x1072333c42d05d6))) (q (q (w 0x1cd422848b98666 0x10b417589af88ae 0x2a6438886670702 0x22541b04a4d8492) (w 0xbd43b7832d1507 0x2ba637283b905e6 0x76c04682430ecd 0x219c4768279077a)) (q (w 0xa6450c82c50c5e 0xbcc18987130ed2 0x47406180e90212 0x225422b841d06c2) (w 0x1bbc5748a77065a 0x293443883d507ee 0xdac1c083870ee2 0x10b454c87790cce)))) (q (q (q (w 0x1afc124c7110492 0x17242e186e68ccf 0x199c3ab87770eda 0x2a6a124c7110492) (w 0xe7c2a44667873a 0x194433546e78a86 0x1c46593876e8ca3 0x1b8a3abc44b12ee)) (q (w 0x1dec3be8ab513b2 0x16d40db850490e3 0x2ad254ccb1d149b 0x2534162497592ea) (w 0x2ba617b898a9537 0x2c2e052809f0261 0x2a5a599c12115b5 0x92612485170a16))) (q (q (w 0x19e254bc06b0711 0x168a59ac4610baa 0x2cc416345cd8b9a 0x2ce631782c4966f) (w 0x2cee163885b0b11 0x76c59ec36b0a89 0x2d0600380ee967f 0x29720c4c1891181)) (q (w 0x13943684a5d83b6 0x8fa368c77b0efa 0x21f25a1c1fd013e 0xd4195487d83b6) (w 0x37c3b4432b8996 0x2abc16187130536 0x261c5364b4584b6 0xc341e9498783f6))))))) (q (q (q (q (q (q (w 0x2d261bb8a50968f 0x216408f8b110b05 0x11644a685a50daa 0x153421d83a10842) (w 0x10e43c182490efe 0x127c3b6877705e2 0xb0a36ac7790efa 0x22ec2034b118c72)) (q (w 0x1174284877a9697 0x23bc1614b4d8a62 0xdcc3b88aef1412 0x1b3c31c8969169a) (w 0xe744a685a50db2 0x1de4124877f0a9a 0x1dcc21c87830876 0x1e0436a84210856))) (q (q (w 0x1db43bb82f10742 0x168445d84048dab 0x1dec3b784e5064a 0x1dc25a6c5110a2e) (w 0x2d341b983670e22 0x1e0421087830a9a 0xe843be82490efe 0x10e42158773073a)) (q (w 0x1b543b6877705e2 0x1d5e3ab87728e23 0x1b543ab850b0e21 0xbc4215839d0742) (w 0x177236ac76d0eee 0x1ddc17883a70742 0x292a388c6d50eda 0x1dbc525c4e5064a)))) (q (q (q (w 0x253428885170ef6 0xf2a5a6c78306e6 0x164c5a687710922 0x10e41d084210e22) (w 0x1dcc21d83a7073a 0x1db43bb82f10856 0x1df436a82490efe 0x25dc3ab8af08e23)) (q (w 0xe7421583a10e22 0x1db43bb82f1074e 0x19b434147118daa 0xbd424284050eaf) (w 0x1dbc22e8b4d864a 0xdcc284850d0ef6 0x2d465988aae969f 0x1dc45a9c50d1629))) (q (q (w 0x1dfc2c9849d169e 0x1dcc1ce84210492 0x1c4458387790856 0x1ddc17883a70742) (w 0xb0a5a7c6d50eda 0x2d4c4bb4b559662 0x1b543888b07169e 0x10ac1d3839d0742)) (q (w 0x1b563b6877705e2 0xa840668b4b0b49 0x2d2e36a84508e23 0x2adc4c981db0a69) (w 0xaa44d24ab795a2 0x2d3e2a68425134b 0x16125a9c6d508ad 0x153421282a90d8a))))) (q (q (q (q (w 0x21644e087788d8b 0xb2428286330a22 0x16d42d88293036e 0x1c4c12d86c50f06) (w 0x2d52164c77d023a 0x2d662da8b578526 0xe8c37782c916a5 0xbc45a583d507e2)) (q (w 0x1e0436a876d0eee 0x14c2164c2490efe 0x2d643c14b5b9326 0x474362871296b3) (w 0x47c37783db04b6 0xf6c08f86ee8d8b 0x2d7e12d8aa296bb 0xee426489d90cbd))) (q (q (w 0xdcc19282f508ba 0x142c3bc89fd16c3 0x16c427184f50ef6 0x1dfc36a86c50f06) (w 0x1dc41d183d50492 0x1ddc1788b4b07be 0x2d7c5ac46c58eda 0x1b145a949fd84b6)) (q (w 0x2ad2164c7810592 0x153422e885f12b6 0x256e5988b448d8b 0x256c3c18b57123d) (w 0xe8c377841b04b6 0x1dcc5a5839b07e2 0x1db43bb82f10592 0x229a164c7810daa)))) (q (q (q (w 0x29408b48a7823e 0x1e0c4f184c892b7 0x14ac317854d0d1a 0xa644c182c311c6) (w 0x9243bf878104b6 0x1dec3b48713063e 0x1bbc06180e901b2 0x29dc20b841b1636)) (q (w 0xe6c1f883a312ee 0xb2422883d507be 0x1b543b6877705e2 0x1b5621287108593) (w 0x1e0a388c08714a1 0x13b446049e38a9a 0xaa45954b1b89de 0xbc41f78b4a9657))) (q (q (w 0xb26164876d0eee 0x16c25a2c3ef08a1 0x2d2e2b58a4d949a 0x2d4e18f80c30839) (w 0x2d5e15488b51509 0x1e0a567c071159d 0x10fc4638713169e 0x1dcc16487770eda)) (q (w 0x1e0422882490efe 0x2d8e112856e96b3 0x2d9606181db0515 0x19a25b3c94d0b49) (w 0x2b142024b6992ca 0x2dae01183d2958b 0x153436a8ab70ed1 0x1b5621f87130842)))))) (q (q (q (q (q (w 0xfa455bcb5f0ddd 0x1b541b9877116bf 0x1dfc164845707aa 0x16da36ac7810492) (w 0xb225b1c5b116c6 0x1dcc36a87831186 0xffc29846d596b2 0x230e04c83cc87ff)) (q (w 0x110e221844505e1 0x29ba34ec5d70d39 0x1682537cb630742 0xdac1e54b6d89ca) (w 0x1ac1c64b6f85e6 0xd625b8c3d10796 0x18f42304b7385ee 0x15a42a1463d8992))) (q (q (w 0x2dde1a7833c96eb 0xf425a3c0ab168d 0x17dc34d4b7985e6 0x1a2e2eb868a8bef) (w 0x2db234dc3050795 0x59c1214b7b8a9a 0x2fe03280be96fb 0x2dfe14882b1033d)) (q (w 0x2e062da853d0515 0x2bd62bb857515e9 0x80a5c1c30d07a1 0x2e16148828d0432) (w 0xe2a5c3c30705e1 0x285c5c4c41d00de 0x2e2e175842d0662 0x16925c6c06d047d)))) (q (q (q (w 0xfd455b4b8f95a6 0x2ade3c0845107aa 0x1a063bc82f50d01 0x148a5c8c29b1289) (w 0x2ac43894b9389c6 0x11441fc8121172b 0x2e5e16482eb08ae 0x10b43b983731311)) (q (w 0x14243bd8b970842 0x2e5e3bf87710592 0x1bba55bcab70efd 0x11441ea83f513fa) (w 0x10c45b349fd8f02 0x1dfc2a68ab70842 0x23ec3c18b970f02 0x10844fe4ab795a2))) (q (q (w 0x2adc3b983731312 0xb9c23385090ef6 0x1dfc3b88783172e 0x27f617a83b888cf) (w 0xdac370877911d6 0xf542848aad0a16 0xb941aa876d08a2 0xdac1dc4ab78492)) (q (w 0x1de403f82f51626 0x1ddc3b683d50a16 0x16925b3c2e70ee2 0xee44a68aaf0afa) (w 0x1fc17a8b1306d6 0x23ac47d850b0ef2 0x16f43708ad10c72 0x108421887130a12))))) (q (q (q (q (w 0x1e043bb876d156e 0x92417387710f06 0x4744a64ab788ce 0xfd4377825b0586) (w 0x9243c0845708a2 0x2e6608e8458972f 0x23ac5cb844716ce 0x14242de86e10c72)) (q (w 0x92417382e5156e 0x1c4597446788ce 0x2a52597c38b156f 0xbd41df446788ce) (w 0x2c6c12c82c096cf 0x169c2d285590aae 0x2a6e5998a9a972f 0x114a5afc3d516bd))) (q (q (w 0x16f431c8b5f1536 0x1e043c1877f08ce 0x10c44a68b8e88a7 0x1dfc2a684530842) (w 0x116254dc7810f06 0x1b5636a8b5f87ca 0x2e3e173830516e1 0x2e6e377825b166d)) (q (w 0xb9417384470242 0x119c36a844f16b2 0x114e54d84530f02 0x114c12483e508a1) (w 0x2d7c1244a9b88ce 0x2d425acc46708a6 0x10c41e6871311de 0xf943c187810702)))) (q (q (q (w 0x2a6c23384530492 0x119c08e844688cf 0x114c12482e705ca 0x14d2229ca9b16b2) (w 0xbdc528446786d6 0x20c1dd83c107ae 0x101406180c70226 0x2b44475892b080e)) (q (w 0x1ccc3ba83730dc2 0x2d7c3b842f78f02 0x10bc389877305ee 0x115c21088c70882) (w 0x1dfc22987770eda 0x23be27d8b6285ef 0x107254dc3e91735 0x340378b59867a))) (q (q (w 0x247a5afcaad0716 0x218c161854b0526 0x2e6e2de863904b6 0x16f431c811f15b5) (w 0xbde17b8adb8f02 0x44c3bc808316cd 0x24ac20480c30a16 0xc943708ad111d6)) (q (w 0x14241ea87710ef6 0x1dcc21084590daa 0x1b562298457085e 0x944045860102b1) (w 0x12241df867904ba 0x127c17a84630b12 0x130428887790d02 0x23ac17b85290f02))))))))) (q (q (q (q (q (q (q (q (w 0x1df437088590cfe 0xd8c0658aa884bb 0xc944c48b730812 0x1dc4377825d0ef6) (w 0x11641ea83e507ea 0x2b44371892b115e 0x1c4c21087330eea 0x115c21787730882)) (q (w 0x1df422982f70492 0x7ec11e425d8daa 0x218c4e382c285ef 0x97656d825c86c7) (w 0x28ca229c0a71705 0xc1c1e846018632 0x1b5627d85b08d03 0x90c12082170409))) (q (q (w 0x2b6e1ea8596938f 0x16525b3c245058d 0xbd41ac4b9d848a 0xfac1f082f0973f) (w 0x2e860558b8287c3 0x2c1c5d1c3a71465 0x12c45194ba58956 0x2e2420b4ba785ce)) (q (w 0x5e411b81689713 0x5a61e8849b004a 0x2ea62b6825f0b29 0x2eae2b682ad0b69) (w 0xa24146806d0405 0x2ebe2888468975b 0x2a525cac11d1729 0x114421682c9174e)))) (q (q (q (w 0x2ec63bb825d0ee6 0x2ece37089650a61 0x2ec45dac42f08a1 0x2e543c14bb18ee6) (w 0xdac5164b9588ae 0x289c2168b94976f 0x2ec43b9876d0eee 0xa4c1624b9584ba)) (q (w 0x2e545c4834f0b6e 0xf9c21688610c5e 0x1dcc5d88a2707de 0x2e5612e87770eda) (w 0x165a5d8c1f90485 0x8942b94bb984be 0x2ef613185989777 0x6b40e94bbf895e))) (q (q (w 0xb9c17582c89783 0x2f0e2848a948593 0x15ca5e2c42108a1 0x13825e3c4bb027a) (w 0x47c0604bc9863e 0x28cc2558a949797 0x2f36164825d0eee 0xbcc17a8b710ee1)) (q (w 0x121424e8a56979f 0x1174370867f179e 0x1dfc1fd8bcd0ef2 0x9745ca8bc30ef6) (w 0x142c54a4bcd8592 0x12a42fb84f2952b 0x133c1a58521034e 0x19fc4f284850992))))) (q (q (q (q (w 0x11745e786e115a2 0x2f342ce8a950ef2 0x2f0c3bd83250592 0xfec12e85790eea) (w 0x2d22290c77f172a 0xdcc4fe45f786e2 0x2a56061811293fb 0x1de2372c6e513f9)) (q (w 0xf9c3b886e50a22 0x1dfc5ca852107aa 0x108c4c54b4984ba 0x47438984238196) (w 0x20c04380c30226 0x19b45b983bb081a 0x262444186530cc2 0xdcc5a4877b064a))) (q (q (w 0xfdc1a187710dde 0x14841ea8a2707ce 0x1ddc3b6877f172a 0x974399876b0eea) (w 0x2d262b28bb88a43 0x2c225cac3870a91 0x6dc2da4bb98866 0xd441a784169787)) (q (w 0x2f3e21a8b08979b 0x2f461c08bcd07c1 0xd625e9c1fb0515 0x7d42a24bd5864a) (w 0x2f445e74bd78aca 0x3a41464bcf87c2 0x2f6627e85b297a3 0x1d9a5edc1fb15ed)))) (q (q (q (w 0x20c0ed823515c6 0x4745a8871297bb 0x12c42cc824508b2 0x9241f983670efa) (w 0x2d463c1825d0a42 0x164c18c80a907a1 0x165c1228b3697bf 0x148412483f30ac6)) (q (w 0x2e2212ecb5104ba 0x1652290c87b0736 0xd43244b518a96 0xd62d084cb0aa6) (w 0x16c2324c39b10f5 0xcb45c4487b869e 0xb9c2b585dc97c3 0x2f9627c85b297c7))) (q (q (w 0xd25a5cb4b05e1 0x1dac3ba887109ca 0x279443086cf04ba 0xd143be877b15a2) (w 0xbc427b8b62806b 0xb9c17f8b7097cf 0x19261d0864897d3 0x148a323c2dd0c8d)) (q (w 0x1aec2ae4beb893a 0xd3450a455d8c0a 0x2fbe2a5873e97db 0x2fc6441866d0811) (w 0xf32195c32b1569 0xf325f9c3850146 0x11c08a4bf5870a 0x2fe60ff829097ef)))))) (q (q (q (q (q (w 0x150a518c34d1461 0xd6c20c4bfb83b6 0xe6c1c64bfd87a6 0xf440358b2697ff) (w 0x19c5614c018612 0x12b418e4ac380de 0x1ad633086b49807 0x2252477c2eb11dd)) (q (w 0x21543c0489581c6 0x1412602c54b0ac6 0xdcc1dd4c0785d6 0x302e1b983b89813) (w 0x238a606c54d10a9 0xe141e54c0f8a9a 0x27c0894c1185fe 0x22b643088ac9827))) (q (q (w 0x3056202892d0781 0x2f822efc5df04f5 0x21c4c54be1885a 0x14c41dd801d0aa6) (w 0x1dc437783731816 0x1dd41ea83e707ee 0x295a00ec7330ed6 0xca4191801d17d6)) (q (w 0x21c4330896512b2 0x117444186e10dc6 0x145c3bc82c90efe 0x1df4289877b09ca) (w 0x1e0c12e876f0a1a 0x1da45e98a80803b 0x1b4431c829b058e 0x48407f81030b7a)))) (q (q (q (w 0x11642288421088e 0x7412482e507e6 0x1dbc289850d0592 0x763b9878304ba) (w 0x15345bd83ff10e1 0x1dcc286877d08ba 0x2b4447d86e112ca 0x145c3bc801d0f02)) (q (w 0x9743b785130ef6 0x2fbc42a43238f06 0x143416483d507ca 0x144c3b6851700fe) (w 0x743c0825d0ede 0xffe191877f0492 0x11642288b33088d 0x1dfc12482e507fe))) (q (q (w 0x1e042de86390646 0x2e2200ec2c9003a 0xc8e51383e7085a 0xf541918c0d0f01) (w 0x7416487770eda 0x1dfc22e8871063e 0x144c3bd85170ef2 0x9743b7850d0f06)) (q (w 0x1144210803487ff 0x1dfc22e887107fe 0x144c3bd85170ef2 0x1e0c12e876f0a1a) (w 0x162201ac01d07f6 0x127c370885904b6 0xfcc1fa87810dde 0x1df428b877907aa))))) (q (q (q (q (w 0x92412e876f0a1a 0xbfc1e54035806a 0x253436843ff8702 0xd422884210862) (w 0x1e0c289850d003a 0x251200ec25d0ede 0x152c2da80358526 0x1de44b2845d0a62)) (q (w 0x144c28b86e10ef6 0xf9c463877106e6 0x1ddc12e876f07e6 0x2f9a368c01d0eda) (w 0x2a6c1fc4855918e 0x231c22b8781023e 0x1db43bb82c9003a 0x2a060ed823c90e3))) (q (q (w 0xdcc12885370ece 0xf941fa87710dde 0x16240a4824510e2 0x216422e849f090e) (w 0x1dec3bc867f12ca 0x1e0428985170dc2 0x9743b7877d0da2 0x1b461ea87730efe)) (q (w 0x1b42438c8c711dd 0x1b4612e876f0a1a 0x76c3b480350515 0x101c29b80c3019a) (w 0x19b44b2845d06e6 0x1b843bd87790ee2 0x144c28b8be91106 0x1dfc46384210ee6)))) (q (q (q (w 0x1b4422884410e26 0x9743b7876d0eee 0x21cc2c44035803a 0x1fc602873e8da3) (w 0xf541f285130a2e 0xb2412e876f0eda 0x21ce01a8249003a 0x150c1228bdd1415)) (q (w 0xb242b185970e7e 0x21cc01a8249003a 0x144c3b6851700fe 0x2a0a54dc25d0ede) (w 0xf2c1b58405063e 0x3012541c2ff1822 0x2a0c3b8873f16ba 0x2a6c3c088830cda))) (q (q (w 0x1084289851700fe 0xb24439845908a2 0x1dcc3b6825d0ede 0x143401a8249003a) (w 0x247a01ac25d0ede 0x14140a081b70ade 0x1fe2178a2716c6 0x105c1e1889506c1)) (q (w 0x1fc19688c91712 0xd4217851308a2 0x1db43bb82c9003a 0x1dbc286825d0ede) (w 0xf545cd407f84ba 0xfd437783f30f02 0x10bc228807f0492 0x165a00ec01d006a))))))) (q (q (q (q (q (q (w 0xfcc46340358ada 0x7203fc45908ae 0x2d6c32d425d8b86 0x27f422e854b0593) (w 0x13ec3bc877b0b62 0x17243be850b0a12 0x9243b8877f06e6 0xfcc51383e7089e)) (q (w 0x743bb876d00fe 0x1afc1ea825d0f06 0x21ce3b9876f003a 0xf3405a80a904d5) (w 0x2b141b583730ee2 0x1dfc293845d02fa 0x152c2b1856d0b52 0x1de43bd8593064a))) (q (q (w 0x142c28489310962 0x108422c8af90efa 0x11443b68777118e 0x1dbc12e878310e6) (w 0x97600e86bf0ee6 0x1df2439c5e104f5 0x7412e85c90a1a 0xa44038838a84bb)) (q (w 0x47415b80e90836 0x1df429381b3033e 0x16c42b6858b0b92 0x2e241a783330b6e) (w 0xf9c1f782491716 0x1ddc3b683f3144e 0x170c3c1842f08ae 0x7435f801d04ba)))) (q (q (q (w 0x11442178aa68d7f 0x7635f825d003a 0x45a12ec3a30ae5 0x334203476d812e) (w 0x94035812a912b 0x2a0e18583d09193 0x6fa54dc1990519 0xfa41e84aa78306)) (q (w 0x2cce1b3878a95f3 0xe0c1e9835b083d 0x2d6e12d879c86b7 0xb125aec19b0521) (w 0x1140964b9b8532 0x2cc6598869e97bb 0x169a5f3c2a90f3d 0x129458d4beb8542))) (q (q (w 0x30160ce829097df 0xbc2606c877037d 0x1144608c43f0876 0x30661a584f2982f) (w 0xa4260dc0e9083d 0x1ce260ec28d0432 0x307e3c98013001e 0x10fc21e8be70e29)) (q (w 0x307e0048c1e97cf 0x30861d1839b0a81 0x1482611c39b0711 0xe845084521866a) (w 0x107403784169423 0x309e08e8114984b 0xe6c54b4c2981ae 0xbd432e89fc952f))))) (q (q (q (q (w 0x103449683b88cbb 0x39407087389857 0x21464288486985b 0xa2a60fc793183d) (w 0x127c59d4c2f83fe 0x162443284889677 0x6cc0da85b690cb 0x7d42b285429863)) (q (w 0xa3403682889867 0x30de30881be986b 0x70261cc4330835 0x138c1a94c3b8292) (w 0x2e8e5d18592987b 0x2f1e5198bc70bb9 0x14c261fc4e30995 0x23241e84c418cfa))) (q (q (w 0x7c09748c98796 0xe8420d4c4380d2 0x19f633e8532988b 0x258a39ec5bb0e79) (w 0x23cc3424c47849a 0x312e0a9848b1893 0x1b5a4ccc18d1331 0x311417846d78e7a)) (q (w 0x31360508a1c988b 0x27462dd824d13a1 0x6cc627c2190579 0x314e14c89d098a3) (w 0x266e126899b0459 0xb1a62ac2390521 0x2ffc1e848e791ce 0x3166034812e98af)))) (q (q (q (w 0x15242a0821d0401 0x317627585a298b7 0xc42473c24d11cd 0xf4c1e68c5f862e) (w 0x1522631c38318c3 0x8742a44c658702 0x2e12633c3810a82 0x28b46224c698332)) (q (w 0x16ec4d38920988b 0x288c1cd83d09243 0x15c4ad4c6b8616 0x27264e4827892b7) (w 0x31b60df89a104ed 0x107a4cfc99f0999 0x2840894c6f86ba 0x1bec05086ec98e3))) (q (q (w 0x31d618282f098e7 0x8fa63bc36b0a6d 0x5ac09e8179040a 0x5344c64c79938e) (w 0x144c406498d82aa 0x31f645a8a0498f7 0x11742984c7f8552 0x320e0f385349903)) (q (w 0x148a642c41506c1 0x165c24e854b0b9a 0x255441345cd8b32 0xb3432382fc990f) (w 0x191e4c9853485fb 0x2e6a644c1e70455 0x145c40b4c8b91aa 0x323e43b81bc991b)))))) (q (q (q (q (q (w 0x324618d831907a1 0x324e31788e10455 0x325628585090ce1 0x9aa64bc4930ce1) (w 0x32662cb8a9f043e 0x317a64dc5ad1775 0x317e1e983cd0046 0x327663c8021138d)) (q (w 0x6825bcc3d516f1 0x162c2d84c9f8082 0x328e1ea83d09943 0x1df441b89991085) (w 0x1ac08c4ca58f62 0x158c2a04ca781c6 0x36421b841c9953 0x29404f88aa9957))) (q (q (w 0x2dfe5bf828a995b 0x76c42e8aa70521 0x16ec36d899b0c5e 0xe2c1ce841c995f) (w 0x2b2659cb171963 0x46265ac005001a 0x5245404cb7995a 0x18442f081bd04ee)) (q (w 0x8f40528c589503 0xaa438f4cb98482 0x9dc4338b389977 0x32f6046899a9673) (w 0x9da65fc1490379 0x239a0eec1dd053a 0x29fc14ec5bb011a 0xfdc22c4cc1823e)))) (q (q (q (w 0x24c04a874a9987 0x2ae2663c0c1198b 0x1d6e3e18cc70eb6 0x1d6c39082a91251) (w 0xa7437e88c5102a 0x11243e188dd0b76 0x145c30c475b9982 0x298c3ad8cc782a6)) (q (w 0x47464587208eb7 0x7e40368a7b0226 0x322e2dd809f047e 0x15cc664c4ff0b6d) (w 0x165422783ef144e 0x127424f88130b32 0x31242434ccb8f86 0x2034544845d1996))) (q (q (w 0x204400485130a1a 0x3bc5ed828103e2 0x45c30c823f023a 0x59c0128a0702be) (w 0x524645874b00ae 0x23743ad878f1972 0x6ec22487c314c6 0x29404f8a408eb7)) (q (w 0x1d6c0dd8a42940f 0xfb4467811300da 0x281c08b80570892 0x153440a4a4194c6) (w 0x145c5204a439022 0x63463d4a4194c6 0x29ec3908299132e 0x15c467891701a6))))) (q (q (q (q (w 0xfb42dd81170226 0x331c14e4c8b94c6 0x298c6458cc514fe 0x290652088db0892) (w 0x3302629c1e718a5 0x322e5208a63198e 0x152c1d889f70b25 0x204422e85330a6e)) (q (w 0x3bc28b8a610c32 0x76c2248a6300da 0x29ea1d8ca070486 0x233c0df81f9031a) (w 0xfb41d8811900ae 0x25a433d811d14c6 0x18bc42e8c3b0486 0x1d6c12285bb058e))) (q (q (w 0x322c3c78a41140e 0x11245318c7b0892 0x233e28b8a628763 0x281c12181f914f5) (w 0x54c406878f031a 0x52446786190a26 0x217453181c1037e 0x9142dd82c70c5e)) (q (w 0x7b24fbc4490eb6 0x117429b85310416 0x3bc1378aa11022 0x1e3c2e986150232) (w 0x20c1d9808d010e 0x1f043a48807005a 0x11243a580190e42 0x7b40c781be83db)))) (q (q (q (w 0x18642898671101a 0x1d2c61180570a2e 0xf54513834313ee 0x1f0c53188dd0762) (w 0x217408f8a7f023a 0x18cc2f3862f12d2 0x9142dd8449058e 0x18620f6ca410eb6)) (q (w 0x2a2459d83b1919e 0x7b440983db0a1a 0x914520811f14fe 0x112453185bb0eb6) (w 0x61c27481aa83db 0xc4c1b041ab854a 0x185651383f3065e 0x298c029800511ba))) (q (q (w 0x1e415180fa8eb7 0xb1c31885ed0bae 0xecc53540fb8b76 0x191403d83d90732) (w 0x11442a5842101f6 0x201c1b4875b0b26 0xc43e187c10e92 0x18cc2f3811f14fe)) (q (w 0x7b4289880d0356 0x16ec163863114c6 0x1ee224811d0e42 0x3ee2b18b1d0e7d) (w 0x127c250807b1025 0x112412288cf0c32 0x1ee531850d1512 0xe661db83af0059)))))))) (q (q (q (q (q (q (q (w 0x1214289845d1019 0x280440943b394c6 0x204427288bd01f6 0x144c1d9880d0ce2) (w 0xda41cc88cf0c32 0x2a2403d852309c6 0x1f043a488070a1a 0x1c8453181ed0062)) (q (w 0x19ec08f8a7f023a 0x18cc2f388590c5e 0x914163863512b2 0x204203dc4490b76) (w 0xe6445e83b301f6 0xe6627184e709ca 0x201c28f85230972 0x1c8401887c10e92))) (q (q (w 0x19ec08f8a7f023a 0x256431985e70c5e 0x16ec12282c70c6a 0x203403d8181093a) (w 0x7b428986710892 0x2a2203dc47f14c6 0x298c03d83b38a1a 0x19162dd8a0080f7)) (q (w 0x148a03dc07b0761 0x1d2440385bb0732 0xecc01884490f82 0x1864289880d0ce2) (w 0x25643228813119e 0x18d433d88590bce 0x16ec163862f0c66 0x4743908a6303da)))) (q (q (q (w 0x1274224811f14fe 0xec618c83128733 0x16b42b681b9001d 0xbc422384b50b52) (w 0xd841978049007a 0x1d6c2288597074e 0xec4531805311ba 0x13942d1432f800a)) (q (w 0x14340ea832e93ef 0x145c08e8a630f86 0x6ec1cc825b1026 0x47c53f8a6303da) (w 0x1d6a197c07b0892 0x11243e185990a2e 0xcbc03d8a6303da 0x186424f83b280f7))) (q (q (w 0x21643228a630a2e 0x96c2dd82c70c66 0x29fc224807b1026 0xc5c189407b823e) (w 0xe6628b8459065f 0x1d6e531805317ed 0x143ad839906c1 0x1ec53181ed00a6)) (q (w 0x298c28d897680f7 0x216c501407b80f6 0x16ec12d83db058e 0x31c03a80f683db) (w 0xe6622e853281ef 0x8023adc563158d 0xd3410c84e104fe 0x216e27b85b10b66))))) (q (q (q (q (w 0x16cc207827f09c1 0x16bc4ea4a018b62 0x16d4140841c8b5f 0x280426984d50b5e) (w 0xc6c39f85950dbe 0x216c16c82f107c2 0x158c2a1854100e2 0xfa413544d59842)) (q (w 0x321c1008a010e7e 0x13540a2813f08f6 0x150403885791842 0x16ca26ac5630a86) (w 0x11e43a984f90562 0x2a7c2c986df042e 0xb6403884d50b2e 0x13562b185430a82))) (q (q (w 0x6f22d7c3670f49 0x10b420e460d8c1a 0x23c60a988f090b7 0x1afa198c33110b5) (w 0x35c08946bf93de 0x27562e4884290b7 0x114422c80ff088d 0x1fb45cf882e93df)) (q (w 0x1ac635885bc9403 0x208c00780090c75 0x3c004873a9483 0x15408b4a6b8f56) (w 0x24125cfc09514f7 0x14640b64bf781c6 0xd9c3d8416d839e 0x29ae0098a6a98f7)))) (q (q (q (w 0xa32643c3670e85 0xe741c64c8b81ca 0x25bc5024cc18822 0x15ba662c2a9084a) (w 0x331e2db85b3074e 0x332e0b1809b0485 0x33362a186e70ae9 0x45a667c11f022d)) (q (w 0x47c22b4cd18172 0x47c5fb4cd38842 0x335e038841e99ab 0x3366121806d1825) (w 0x27d266dc21f0511 0xac45d64cdd90b2 0x33861ce838899bf 0x107c51680590679))) (q (q (w 0x27c64f8856e99c7 0x67c1a8850f0a09 0x339644e85b50b66 0x6c4282850f033d) (w 0x339417583a70b6e 0x2f0e5e185b099cb 0x1fc4673c3671081 0x33ae02a811899d3)) (q (w 0x73a66dc21719b5 0x15c2676c17d02f2 0xd9c31f457193e2 0x8466888c893e3) (w 0xa1409682430052 0x25c48e804501c2 0x33be1c080ee99a3 0x16a678c3e704d9)))))) (q (q (q (q (q (w 0x33d662f8cf382ca 0x111a67bc6730a85 0x318267ccaf3126a 0x16bc3d84cfb8a36) (w 0x33fe08e80ee99fb 0x2cca67dc51919f5 0x2240164d018a2e 0x175c33c84609a07)) (q (w 0x11541ea85889a0b 0x31c60708c709a0f 0x3426509802918ad 0x342e20f8a2d0679) (w 0x3132675c0a719d5 0x33ac096838319c6 0x66c0cc80e913e6 0x338e54f826a989b))) (q (q (w 0x194620282f30ca1 0x90a686c0a91229 0x1c41484d0f82c6 0xdf61be82f09a23) (w 0x462689c3e707a1 0x80c1454d158046 0x316402d81189a2f 0x34560538d149a33)) (q (w 0x1fba68bc97d1a2d 0x10414649fb93f6 0x19c268dc0e5022a 0x310c1454d1d8a16) (w 0x158c2d94c43822a 0x348622e87949a3f 0x2aa2621cd1b1885 0x1be2554c3270642)))) (q (q (q (w 0xd442824d1b86ce 0x349615682889a47 0xa42693c3670e0d 0x152c59e4d298396) (w 0x34ae1b38836967b 0x1c74696c3670e55 0x34c61b387e29a5f 0xd9c3f34d33901e)) (q (w 0x23e46854d35903e 0xb9c22348f9801a 0x348c2da4d3785ca 0x324c1604d238b66) (w 0x165c18d8b0c9927 0x2c342cc4d398b2a 0x34e42b983a305ce 0x34ee2e08522961b))) (q (q (w 0x149a69ec49f0a45 0x142c25e4d3f8962 0x17b407c4d418a4e 0x15b42d84d438c62) (w 0x351e30886629a8b 0x106a6a4c3250811 0x31042424d4b81be 0x2dc400383109883)) (q (w 0xc6c25f4d4d871a 0xb0225fc5910302 0x353e0c68c0d981a 0x132a303c18d0c0d) (w 0x184c2e84d51831a 0x354e25682f08c27 0xaea6aac02f1181 0x1b8a15cc2b90282))))) (q (q (q (q (w 0x2fc215dc45d10de 0xf6c378486f819a 0xf6c3214bf18f3a 0x4ac65c4d578dda) (w 0x336604f8cd89ab3 0x11426adc0710409 0x39c0954d5d9746 0x87411e4d5f81c6)) (q (w 0x358e48a88aa9ac3 0x1062356c6ad0b45 0x2bba6b2c42d0666 0x15226b3c3cb0632) (w 0x1a41024d698ce2 0x11626b5c241047a 0x14da6b6c2e51572 0x1ad61b98c090d6a))) (q (q (w 0x223c07280e11ac5 0xc642cc4d6f8152 0x27c4ab4d718796 0xa340cc8c5892af) (w 0x10c422b4d738516 0x35de1f28a109aeb 0xd542268a590f1a 0x11aa6bcc7930f12)) (q (w 0xb6c339446b85b6 0x1ee1d5807a8ce7 0x326a54bc3c5152d 0x1bc6604c9b874e) (w 0x141e23d85069983 0x2fb2656c0a91959 0xb645184bed85ae 0x268e2e189a29463)))) (q (q (q (w 0x18aa3a9c0130ea5 0x1704502462b8b7e 0x30262248c08940b 0x27f2687c0ab1a1d) (w 0xba45d349fd8896 0x32de4478cb6974f 0x35c26bdc5c51a79 0x543634d7187d6)) (q (w 0x35f646f8aac8d8f 0x2f8a589c21b1625 0x11d42ae4be385de 0x1b9622586e48abb) (w 0x23e269cc9551a71 0x171443a48f981c6 0x2a8e2df8aa290eb 0x2dca55fc44b157d))) (q (q (w 0x16fc5a74b73889a 0x2d5e2e08b56969f 0x2c6a4b8c5c312e1 0x11246154b1b88e6) (w 0x30562248c149857 0x26325f7c47117dd 0x11c4596498d8246 0x33162e48cc4965b)) (q (w 0x2d7a05cc0b919e1 0xfbc1914b5f91be 0x31164f98c448647 0x2d32678c02119e9) (w 0x16fc55e4b4d889a 0x17362e085cc957b 0x302a3a9c1470ea5 0xfac5f44c0b8892))))))) (q (q (q (q (q (q (w 0x2dee2e28b7a87d7 0x1b6a634c00d18d1 0x112c4c446db8b92 0x1976226865c9313) (w 0x2d825c8c5c31721 0x172459d4b61889a 0x33d61f38cf89677 0xcfa67cc2991289)) (q (w 0x29aa6bfc0470826 0x15dc2a14a6b8f56 0x7c5b54d818dce 0x360e0b189c696d7) (w 0x1edc6c2c2a912e1 0x362622e84869b0f 0x4645a0c0051681 0x3636192865c9b17))) (q (q (w 0x8126c7c219047d 0x1c0b54d9180da 0xbd441a4205840a 0xc441e84d938fe6) (w 0x365e00f82409b2b 0x304a6ccc8fb1409 0x59469c4d9b81a6 0x8fc10e8d909b3b)) (q (w 0x27c0964d918232 0x36861b387e89b3f 0x21226d1c3670fe1 0x304a6d2c835093e) (w 0x44a5c6c09f171a 0x1a2c2534da7812e 0x1a2e24a8542894f 0x4aa6d4c16b0481)))) (q (q (q (w 0x21126d5ccb902c6 0x16d26d6c831093e 0x4c3214daf856e 0x36c64138009001e) (w 0x2c4558cad1239 0x20042a688049b67 0x36de19284ce9b6b 0xa2a6dcc0670515)) (q (w 0x27411f49e993d2 0x36f60fd8ccc9b77 0xbdc6c081610ce1 0xdcc2984dbf83f6) (w 0x13f42b88bd89b83 0x370e21f8a208ae3 0xbda17ec3dd05f9 0x20aa6e2cbdb02ee))) (q (q (w 0x371e41388230a9a 0x190c45f854d1481 0x371c004800f0026 0x372e02781b89b93) (w 0x8cc14445018a02 0xd9c3f74233839e 0x1fca6e7c83f1b9b 0x4c0984dd186ce)) (q (w 0x374e23b8009001e 0x4aa6eac1f10ea5 0xe7c2b94dd78026 0x210c2a6883e9bb3) (w 0x37762128d309bb7 0xcb46efca2708a1 0x1e6c2a6879c9bc3 0x379628c86709bc7))))) (q (q (q (q (w 0x2f1a5f8cbf10f19 0x127c2c14de7874e 0x3ac66b828a9bd3 0x37ae037854899af) (w 0x2b9a6f6c3810a81 0xce458b4def8702 0xa341578dd4962f 0x2ebc2704df18522)) (q (w 0xbdc012823e975f 0x375411f4df383f6 0x16d2012c02502be 0x28526fac6751982) (w 0xf341e9891d062e 0x37de1ed8c08942b 0x15ba6fcc3f908a1 0x301e6918cc7180e))) (q (q (w 0xd826cbc0211b2d 0x7c42b943038606 0x19f42434dfb83f6 0x37f603382908cfb) (w 0x2d326ffc9930a65 0x28c11f4e0186e6 0x9040b08dd49c07 0x2b4c3154e05847e)) (q (w 0x2cf42d24e078b7e 0x2f142d24b3d880e 0x382e2ac81329c13 0x38362ca825d0b31) (w 0x153424f86d70b45 0x2c6a36bc4e50b82 0x79c1164e0f8aaa 0x1ab635685329c23)))) (q (q (q (w 0x384e12f82631ba5 0x170c14d81e70d59 0x15cc1cf8ae69c2b 0xab4145457384ba) (w 0x2c165828ac69c2f 0x3866022804906ad 0x127c27282a91451 0x143428987070e0a)) (q (w 0x10fc28b86e90e06 0x1c0452d8a7f1442 0x28a62df84210dee 0x144c3838c7f0e09) (w 0x1ba42dd84210a1a 0x10bc38684311c37 0x103c08683609c3b 0x1c1a710c3cb1c3f))) (q (q (w 0x1ba45ab8e238a1a 0xf9c37e8459023a 0x1c12712ce1d14fe 0x386a712ce250a26) (w 0x38943858a291732 0x24244d34a299c3a 0x1bc40a9899d048a 0x282c37780830152)) (q (w 0x29fc1f2851b17d2 0x3874514870d118e 0x145c38186f70e02 0xaa44d389709453) (w 0xb14459862a9c37 0xc645d182a90e16 0x10c437485bb0842 0x10b4510842b05e2)))))) (q (q (q (q (q (w 0x10bc38686f70e02 0x1bec52d83810e12 0x387651486f9089a 0x3896385854d1c35) (w 0x1bc47128ba71a4d 0x1c2470e83d10152 0xbc421886e90702 0x2884217870d0856)) (q (w 0x1bdc3808a5b085a 0x28a437c844d0df6 0x9146c24e1d8842 0x38962c985990a96) (w 0x54c6f686730ddd 0x153415489210e12 0x38943858e1b0a96 0x20c05487030de2))) (q (q (w 0xf2c1e683050632 0xbc4510870d1c3a 0x10b421786fb0dd2 0x296c22684310856) (w 0x1bdc3808a290df2 0x29c63949218842 0x2943764a298756 0x23541604c73813e)) (q (w 0x387655b85449c37 0x389600980090259 0x4c00780090e85 0x54c3c54e278fce) (w 0x18444444e298fd2 0x38b622e8e009c57 0x267e0c6899f1111 0x1652717c5ab0a4d)))) (q (q (q (w 0x16a42284e318ac6 0x54c4c24e338b26 0x372e0d08dca930b 0x1e5a4ddc1531375) (w 0x18b271ac785031a 0x205c00780130012 0x29060098a409c6f 0x263a71cc31f0999)) (q (w 0x183271dc155029a 0x54c4194e3d82a6 0x3144c64e3f8f3a 0x28b450a841a9c83) (w 0xc6c4254e438702 0xcdc6b34e458632 0x15142478069025e 0xe9c3338def1096))) (q (q (w 0xd5c72282f117da 0x106c51689f31c86 0x110422843578702 0x391e2e086e29c8b) (w 0x2972353c6a71af5 0x160c44884870a96 0x297642c88b10cfe 0x15d2724c1971101)) (q (w 0x7c0894e4b8746 0x7960f282309c9b 0x11d40b8820f0265 0x393e04f8daa841f) (w 0x330a641c3731905 0x152c56d4cc3823e 0x11f423c859295b7 0x1e5c0a9882c9ca3))))) (q (q (q (q (w 0xb02729c1c11112 0x2b6272ac69f13aa 0x210256cc69f0b86 0x354272bc5c90b8e) (w 0x93c59b4e5989ca 0xb641718b129cb7 0x9a47134e5d85b6 0x7ec2a24e5f84ce)) (q (w 0x93447286da9cc3 0x19cc26e819e91cb 0x399608f88a49cc7 0x1022515c1411455) (w 0x310c08945df8bbe 0x399e2948d6a9887 0x34162a685591a09 0x310a734c15d0e8d))) (q (q (w 0x2412735c0d7023a 0x60c4cb490581a6 0x275e1c389d69cdb 0x132a4b7c96f0b45) (w 0x2d4c2674e6f93b2 0x2d4e433868d04f6 0x1652738c02114c1 0x170c59c4e738956)) (q (w 0xfdc2cb4b398536 0x13947378e469ceb 0x21ce43985bc9cef 0x173273cc6390d3d) (w 0x30c49145cd89ca 0x384413c80831cf7 0x39f60f388e110ce 0x23ec3ff854b13ed)))) (q (q (q (w 0xb0c318850f19ee 0x1e9c14d85c30f7e 0x1bea4fbc5150ffa 0x23dc73fc24d1986) (w 0xe224fbc78d13ee 0x31da740c5490dce 0x31de3fe8d0b08ba 0x30c08c80510a2a)) (q (w 0x384413c8a630106 0x219c4b488611cfa 0x170c161862f11c2 0x1e3440081e70536) (w 0x152c73a4e838ff6 0x1ff4272845d1c2a 0x1bec28785150ffe 0x3a0c12288f7049a))) (q (q (w 0x1fec3d3878d1002 0x10224fbc9f70a32 0x2cf2262c5a7098a 0x1ffa59ec8fb1256) (w 0xbac5f04e158a1e 0x3a0e1b387e097c3 0x44c08a805118b1 0x30c4c04e85973e)) (q (w 0x76c3df811f1d0a 0x1e9c14d85c313ee 0x169c0d381909d0b 0x106c68584210982) (w 0x15402888ab00e2 0xc08c89230c06 0x8ac116801b0106 0x1ef438f8a7d018a)))))))))) (q (q (q (q (q (w 0x30c0ed81bb0e8a 0x15405640038066 0x474089811500d2 0x9e413b80c30006) (w 0x18c4470886711f6 0x1bec12682c30c5e 0x27dc0ed878d1d0a 0xe3d3829b0b86)) (q (w 0x148a00dc5c71cb5 0x64624f8583138a 0x180e220812108ad 0x238a4e2c4fb144d) (w 0xe4c2b049f795da 0x117428c87fa8727 0x274e10c89d28ac3 0x119a311c1b70c45))) (q (q (w 0x247c20d84678a96 0x91448588f69cb7 0x3a162b18cf69217 0x45420d801f1519) (w 0x2a360618a7d0226 0x188e74286231611 0x143c3ff81911006 0x20143df85190ff6)) (q (w 0x256431988590006 0x1bec12682c30c6a 0x1c7c14c878d023e 0x1fea0c8c7a7144a) (w 0x14428c851518ee 0x20c0618a7d0232 0x79c73e8e1113be 0x219c4b481911002)))) (q (q (q (w 0x934161862f11c2 0xa643c6811f0df6 0x6463d38a250e3e 0xb0c31988591a0d) (w 0x188c40188f7093e 0x14643fd850f0ffe 0xa6400188050f7e 0x6443d38a250e3e)) (q (w 0x9344e58ade8c47 0x79c46586fb151a 0x1e340c886231002 0x1c7c14c8003100a) (w 0x27da0c8c7a7144a 0x152c2b1880311ee 0xa6400188050b6a 0x6443d38a250e3e))) (q (q (w 0x298c0618e5a8c47 0x25a44308e7d13be 0x79c161862f10ce 0x1bec08f88ca93ef) (w 0x188c40089f7049a 0xc402878d0322 0x1e9c512871f0532 0x188e2b185b48323)) (q (w 0x644465c5c91c29 0x27de0f38ade8323 0xc40284410321 0x29f46a18b9a951b) (w 0x10840018805085e 0x2a3438f82990322 0x298c43040038f4e 0x18bc43389de8323))))) (q (q (w 0xe465800294fb 0x37a2465c5a90b25 0x170c70d4a8d8b8a 0x1fea56fc1530536) (w 0x23dc56f8c778a22 0x1e340018771100a 0x181c3174d078f4e 0x1ff46a1c69f0c0f)) (w 0x20143b888f71a0e 0x683c7a70006 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,963872587053916246),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(13,8120942647),(14,11677712430),(18,68915671629080378624761991),(22,381132868086438622484051445136945460723722),(26,1139547609419415733),(48,130869245464505973024653331),(50,116560246309013),(61,14630510679),(63,1139547610224804000),(92,8006855303626736599201),(94,14429659284),(95,65289816507437976481112214),(123,85837127803408787347546131),(125,76473745663678469648367830),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,124804368777350),(153,14905419600110310195234),(154,873791246241448070),(155,873793445264703622),(156,873797843311214726),(163,107214464712872),(172,10846928735012546469894),(173,10847144912192706764806),(180,574474002033400409435051335854),(181,1035923583082487942),(182,55012618834602977764950150),(196,17780452892580513592883336991614500898),(200,1860106507234427008),(207,1053937981860438154),(208,1053944579064422538),(213,15385093523058685485085),(225,284758551601769319140658896934),(234,16107577518),(235,1026941675749605570),(236,131953543487656),(238,11585118260682304167978),(242,11437247068317056942099),(246,4464621029226829242393),(247,11289920815357093109778),(256,837769598330101906),(257,1089971177462849682),(258,599232499111751435999570624679),(263,14905496164052754554914),(266,126034796609696959604080660),(269,16309330130),(281,465521978879489530049099808910),(292,133604085973038),(302,1135041812513890484),(314,7505387856700126030729720984199195),(334,427889797047304217),(348,138551150198940),(349,38689869460746878073749542),(356,1544798451580813394),(366,1769969634775760962),(379,1094477526137757862),(382,2454419176951481875081331552231430),(385,932356187030143111),(391,977398780709625990),(392,1035941177416278150),(393,1035945575462789254),(394,1035945575865442438),(401,75264561522083467676434626),(405,60154260313955814260865013033078472780),(407,1035947225669755014),(408,129207314784410),(413,981897982156300426),(414,1053955576194228362),(415,1053962173263995018),(416,1053962173398212746),(427,8966167083895043580058),(429,66196621656182437750923407),(433,792358097817877920942008238136),(446,68916704768357243050016915),(452,981902380739747986),(453,1089988771796639890),(454,1089990970819895442),(457,13724936103172250427444),(460,13651113095330943262770),(472,1049465171377447046),(473,981902380403392607),(496,9187505488733838868674),(497,8412692696941886718105),(501,9187568539678377894089),(502,119861129502799),(511,8966104026902922125513),(529,16617236436732647192282259395556032518),(537,9335079443522806939842),(545,9335079443521531822237),(553,127008090284167),(559,194620672491619),(560,194621209362531),(561,194621209395299),(563,1666466566462398514),(564,16242229475),(565,16242262243),(588,1040450275608158358),(595,297137347494842329581366870050),(596,891425031574052344718624047174),(603,1117024664621465800),(604,1117024664621465768),(605,1080992019110232232),(606,1117020816129196200),(607,131957033476281),(609,113812540940383),(610,517286689427102108695301729244003095109658),(618,9335174031210683580598),(623,8670992143371883397274),(632,2515288693821595256373964144181282),(633,13429788193594314162220),(640,41875550224947326936498484848213852298),(641,1135039063399415980),(642,1080994218401956012),(643,1135037413930541228),(656,73148683047312037668110543),(686,36272091640008665385680948),(687,13724936101522781667380),(688,7895994656711577985110),(695,1117027414004367540),(696,76473708765689468830515373),(697,9298262528113656627335),(698,1135043461982617785),(699,1135043461982617780),(717,1121530463204606105),(727,113262180835386),(734,28992077918),(741,14351864145614343323654),(742,75263602093181567148843068),(743,14499438098204019736582),(744,14315123789751604543522),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,2535581007247903430780451551420442),(749,833265998635532440),(750,75264635363109006095352008),(751,232760536037143348928926007322),(752,3547451),(753,599232498668646706283597455382),(754,14499591230488700059682),(755,3449113),(756,3514649),(757,3547417),(758,3416349),(759,3547421),(760,14794739135668052885538),(761,3187043),(762,1360143716006092842),(763,284756435538809092576119111686),(764,1787984033285242946),(765,96218006110347),(768,623997044361353740367232049351),(769,16979828889),(770,1824012830304206914),(771,176478797389871),(774,576512432504389670),(776,3547439),(777,11326751249810657181730),(778,41376886887580596464314816938462240902),(779,80273610948675),(780,1035947775424774239),(781,2842935),(782,309517654766519300482801418300),(784,3547447),(785,1139547611231649980),(786,1026942225773822146),(787,113643749955257344492765209),(789,14020088512500852293692),(790,1035908187906162790),(796,3547457),(797,1089951383434608754),(798,60149879271389650554228627357041246274),(799,1080944184179867760),(800,702641815480746012),(801,1116972981198831736),(802,113643491624267574021652505),(803,1878064824006098994),(804,1058466323519676623),(808,60147527928094857838059594),(809,3514703),(811,125903880405126),(812,2810177),(814,34760417753075723381891146),(816,3514711),(818,2842945),(819,133605831188693),(822,3514715),(824,15705358563),(825,1859759),(826,136355885244595),(829,3383655),(830,35063091988392191935791142),(831,3449191),(832,972895730502123655),(836,136355885326525),(837,1099011915244781735),(838,3383659),(839,69519986937908557633470598),(840,35063092006408789468790858),(841,2974043),(845,1040450275608510665),(846,13466573562360965169186),(847,175930249535544),(849,13651153631026661179442),(850,3088753),(851,4722911480554212614200),(852,238052656480285),(854,316950433269082905973854011442),(855,24897773610),(856,4722789854223926706218),(858,284755831186615783449415794710),(863,767588415002580724163533004850),(865,3121529),(866,309521584070648513799190675530),(867,8634008574435555172495),(869,122408203798455938494070850),(870,14497194187),(872,4722911475605470642232),(873,8486331036855090684078),(874,1139544862318362829),(875,309521584070648513799190732860),(877,175929444196377),(878,101167352135815),(879,837771247731761298),(880,28186771550),(881,28455207006),(882,38689869442725882091987023),(883,133605831123122),(886,684627416971264024),(904,16617195862012337906097594810025304070),(922,9150562459341049888929),(924,819735405792378934),(925,837749804301860922),(926,1914091971288039519),(927,9003105606939157643476),(929,927821796849270862),(931,963869287847886934),(933,981864992377716826),(935,824256598411174023),(937,1026919683100868776),(939,2941275),(941,9335174031210079281335),(943,3505291234010257047581),(945,1310813),(946,1135006073687965820),(950,100616052613262),(995,23287824478),(1061,1094495120471548102),(1062,196819561537603),(1063,196819561537571),(1064,1445712661903589414),(1065,1364621477110136854),(1066,626472622208501129054197973186),(1067,102816283074587),(1068,3449209),(1069,102815075901590),(1070,3383599),(1071,13872496542763753201752),(1072,27717009502),(1073,4722911482202540408888),(1074,316949223900487379383126261798),(1075,3383611),(1076,28186771512),(1077,576527280542253112),(1078,3481959),(1079,38689094629935189449990173),(1080,626472622208528150651492434114),(1081,4722789854223926640666),(1082,4464634545523806421080),(1083,2629935),(1084,576491541783461926),(1085,1139544860908953803),(1086,100615380738099),(1087,103366642720795),(1088,1094478076094898346),(1089,28723642462),(1090,1080949679992578107),(1091,166033168457775),(1092,166033436925999),(1093,8965991420966902775942),(1094,8043712770668483002454),(1095,118209782169742),(1096,1396182408629731366),(1097,1441222257891827768),(1098,104575551798932480008347677),(1099,13577380165530571079721),(1100,37783396483988588098945080),(1101,1103514963975757970),(1102,139104596893867),(1103,2629947),(1104,4722636731286638968874),(1105,1139547611231568050),(1106,13490192537),(1107,14429659278),(1108,113811198836890),(1109,963850593868234838),(1110,38690090848697360352739384),(1111,3481935),(1112,3449143),(1113,3121473),(1114,25569525820),(1115,3383643),(1116,990912328303329419),(1117,3121499),(1118,1135026967227105375),(1119,1134987379708313724),(1120,247613398103490327562007412770),(1121,118761685926041),(1122,1139536063070732441),(1123,1139536064882999490),(1124,7969961822627082592394),(1125,9335174027911947329752),(1126,9335016359588489060443),(1127,127008224493663),(1128,16980336800),(1129,3481903),(1130,21542330406),(1131,139103590367388),(1132,309519165923780306318972641327),(1133,981902378725531702),(1134,125908712865887),(1135,14765744323),(1136,3383607),(1137,544999332492312632),(1138,508936997818277910),(1139,576490991423528982),(1140,16980418780),(1141,3449175),(1142,3383639),(1143,9335169527061703000269),(1144,576517383460937775),(1145,29058523174),(1146,23018725414),(1147,1117010367546572857),(1148,1053962723153674387),(1149,3416445),(1150,9187573042176412975271),(1151,113812004143243),(1152,1747451636638908482),(1153,16980418748),(1154,87971467567251),(1155,12550611091),(1156,1139547611231617208),(1157,76473524172115504226025529),(1158,133606032556210),(1159,842270997189091467),(1160,120409073827982),(1161,986407080079573139),(1162,7932924192900087103622),(1163,102814740168794),(1164,96217603424395),(1165,102816082477195),(1166,14430003350),(1167,139104597270716),(1168,121506236194840),(1169,113811198787734),(1170,2580791),(1171,1139547611231699122),(1172,70372771094566),(1173,3416411),(1174,2842967),(1175,1139536064547455170),(1176,9335174030109896622264),(1177,136353804197974),(1178,1139547611231748312),(1179,1544791853705510950),(1180,252231818856939542),(1181,1441222253462618141),(1182,990912328639307915),(1183,8486484121853924925523),(1184,8929260079443331440723),(1185,138548934582331),(1186,8590704700),(1187,70377133555741),(1188,1035930179346415677),(1189,1089973374874959933),(1190,1135002774078464046),(1191,1135035759427665981),(1192,13208413754460270542886),(1193,783706608773414958),(1194,16711983288),(1195,102816686727315),(1196,3481969),(1197,113811735707783),(1198,11585037196439035699226),(1199,94905289007684416478355482),(1200,52230560800806),(1201,463922992180027439),(1202,3449203),(1203,21475614776),(1204,3383667),(1205,3039553),(1206,101716705263788),(1207,4722929496601989185592),(1208,563013731270230072),(1209,8486484158686758821927),(1210,14056981996249688064074),(1211,981902378188660782),(1212,103366643761203),(1213,103366642786347),(1214,102816753819802),(1215,316950433453554850310979813432),(1216,576493741612089370),(1217,3505147117172510924826),(1218,34760565381055563587575855),(1219,73450877460088965743984778),(1220,4722848418613416312911),(1221,247613398103490317664657686534),(1222,2089335797133173826439968242941962),(1223,2170465435547780508135207559380998),(1224,113643749955256794804297784),(1225,3416435),(1226,316950433453550335714759475250),(1227,70372771094570),(1228,563008783669223471),(1229,427872204525608982),(1230,427872754617073686),(1231,486447588594638895),(1232,2580783),(1233,21475860539),(1234,576529479565541405),(1235,136349642858551),(1236,4722636731286638903322),(1237,4612113892831339560986),(1238,9150422825756194070571),(1239,1117013668229972168),(1240,120960977617083),(1241,11437445227251558113302),(1242,10335928343),(1243,13208332681418425950255),(1244,113810192121991),(1245,31435871654542306642878486),(1246,14020592919508079771708),(1247,175930451370039),(1248,113643749955255696299327544),(1249,139104597278781),(1250,76473745654671820283650242),(1251,8929061901822569136274),(1252,18136064262251954405949466),(1253,34760122461037761619271706),(1254,136352528539703),(1255,1117027414004408500),(1256,3505151620222382448662),(1257,139102986346675),(1258,138554572284028),(1259,1094495670428459155),(1260,3481963),(1261,139104060407989),(1262,76473708765686722736128212),(1263,11585073225236054728730),(1264,13355929156954310008879),(1265,9297942706013082640430),(1266,3416427),(1267,139104060145781),(1268,70729097265498520043225259),(1269,139102986403949),(1270,120409074057386),(1271,9298140916629865332891),(1272,1080944184179867727),(1273,14698438810),(1274,13873054995715153657912),(1275,38689869402176441069002778),(1276,481918149437284378),(1277,9298248997517256466510),(1278,103367400792108542938767439),(1279,8633918497494601515146),(1280,827016490278240978391689519178),(1281,113643491664804369251631160),(1282,14020088508102268911676),(1283,8043744287073070301279),(1284,8412683686994054316182),(1285,118211393167510),(1286,1745107),(1287,8412701704691434193090),(1288,8412710713540291920066),(1289,118211594215559),(1290,8412710711340798935190),(1291,129207314825421),(1292,113813010833543),(1293,972895728220422279),(1294,120406590775438),(1295,120411020484811),(1296,1026940026482163906),(1297,968389382498336903),(1298,1802397),(1299,1121521666105114818),(1300,968357492902936600),(1301,136351858401432),(1302,120410617782426),(1303,1697914241036337190),(1304,1026942225236975816),(1305,76171514204269013838266580),(1306,930969599781064652067789275161),(1307,833265998702715032),(1308,120960709189783),(1309,3023159),(1310,136903694131305),(1311,136903694680169),(1312,8929251051358054056050),(1313,9298249004114326233178),(1314,8486326530506415587462),(1315,16711868576),(1316,125908712800351),(1317,21270183513565901537836806884918157372),(1318,9335151511563212128460),(1319,16616688732438838669006218255830958086),(1320,247615514018881117781284241414),(1321,1117012568180719711),(1322,8043708237934213775455),(1323,9298280542513307254996),(1324,981897980679020598),(1325,981897978665754648),(1326,8539496120686536751460354921783334),(1327,131956025802831),(1328,1094477526070509718),(1329,119861130412127),(1330,42041703724427696156305433852374433964),(1331,125908444364895),(1332,7896134285344537362527),(1333,837768498281513018),(1334,1094477526070542490),(1335,9335169527061367455961),(1336,117661570195551),(1337,68916926165320422544441439),(1338,1053959974374162527),(1339,963883581632667694),(1340,1080981572138434655),(1341,96218006077575),(1342,11843327642267988451354),(1343,981902376712265752),(1344,130873009199294454394380330),(1345,972895730904776839),(1346,940872212958198064136441004061),(1347,1121530462131003561),(1348,1080983771698561119),(1349,1103503417425625244),(1350,13872496542763753201720),(1351,601705055234623060131726942342),(1352,113810192121995),(1353,1094495120471548054),(1354,10738647067),(1355,119861331779735),(1356,76473561182725833756418252),(1357,846779546028163211),(1358,1121530462063894697),(1359,136905573990569),(1360,1094498968359362743),(1361,4612231017210527285304),(1362,4722789871818260496410),(1363,20268277807),(1364,247615514129579598823825883142),(1365,136903627784342),(1366,70730278001252019864174786),(1367,175930249510941),(1368,8389378077),(1369,120409141239986),(1370,13356005721448725102666),(1371,1053958323832209555),(1372,1026940025743884441),(1373,175930451370009),(1374,4612231016111955312734),(1375,32342381650910976496230442),(1376,134702725243050),(1377,1040449725315375251),(1378,287236849347507371761057022026),(1379,1099011914909311159),(1380,120407261945998),(1381,134156727762995),(1382,8966176068551893532811),(1383,1035943925054292115),(1384,27918336094),(1385,25569525854),(1386,4722929496601989464156),(1387,113809789468811),(1388,4612172457768705810488),(1389,136901546647641),(1390,1769625),(1391,4612149921628358631471),(1392,4722789853673566847002),(1393,4722789852024635015190),(1394,1135011022027186332),(1395,118761685926023),(1396,16617114724944771795730637837180223498),(1397,10336018582),(1398,1802329),(1399,69521204589670402503540930),(1400,75264635363109006095343816),(1401,16711909591),(1402,623996742240588306150480822446),(1403,8486331036855090659496),(1404,118210788794518),(1405,15906570445),(1406,14056963983500848717912),(1407,13208413754460270772294),(1408,950360688727310483),(1409,1121529913046130869),(1410,73450582312183786861117594),(1411,1121530463808970968),(1412,1139547611231781084),(1413,124806851911818),(1414,5111783787408652626005323712725159),(1415,1612413468148555846),(1416,238052857839672),(1417,9298276039463033012434),(1418,75264118741673954950840514),(1419,1058466323049701515),(1420,69521167687175055829696706),(1421,309519165997517728723721584674),(1422,139104597410005),(1423,1310809),(1424,12765845008632473411666),(1425,1745056),(1426,9335151509363786055874),(1427,1040450275608510671),(1428,10738647179),(1429,4612231017759879962649),(1430,2454431560583041301546289728946210),(1431,73148646126798443791212718),(1432,576529478088876088),(1433,113261912399926),(1434,282281160218219458583758716934),(1435,8590704696),(1436,68723436568618),(1437,544997684231733304),(1438,69290938346567771454956415572857290778),(1439,134156726722611),(1440,981886983818403975),(1441,133603012305043),(1442,16711909589),(1443,1040449725516931207),(1444,1121529912375042229),(1445,5132066196407620016681475903127746),(1446,2170475350252355925755882562535503),(1447,563016481593057309),(1448,136904768422005),(1449,1022604971449958754996294475818),(1450,70375052902456),(1451,4612194984015528943645),(1452,70730278001249820706291850),(1453,1116992766971658265),(1454,1058448728716075162),(1455,599233709292125307270466224332),(1456,284758853980834210783664201807),(1457,9335169527061367455956),(1458,103366642786331),(1459,21476352128),(1460,3039579),(1461,118211594018951),(1462,114852675792886373922201692),(1463,118761684885575),(1464,8929206035155875692742),(1465,1504250109599760391),(1466,1139544311555596466),(1467,1067481768373346442),(1468,118207567044679),(1469,114852565094406983399596124),(1470,1040432131183132807),(1471,76473192009122789901680778),(1472,76473524199153047258488986),(1473,1040450275608019079),(1474,8929066404872709161106),(1475,68916704772860842610278535),(1476,8929215044004330766538),(1477,1090000317138518221),(1478,101167351988371),(1479,8929264583050610270409),(1480,8389378107),(1481,1657454963591094376),(1482,1094498968963268755),(1483,517282369436115811950656172826407435993122),(1484,1769629),(1485,175930450862109),(1486,136905574121529),(1487,96218006102151),(1488,1040450275608289415),(1489,76171514204269013838307544),(1490,623997044361412295409798979800),(1491,9298280542513911234761),(1492,1139547610493149365),(1493,1139547609687875765),(1494,8929070911221921120426),(1495,1090000867967975594),(1496,842273746773524627),(1497,4722888963654916227154),(1498,16980336856),(1499,120410281820243),(1500,626472924476854024459007885506),(1501,1135041812513849533),(1502,1121523865061089449),(1503,1121523315305275561),(1504,97318457401512),(1505,139104597278893),(1506,1769565),(1507,5111783787408652626005325860470984),(1508,1062978719843696715),(1509,118759605084310),(1510,130306826453197),(1511,626472924476817990714052501698),(1512,120409141239978),(1513,1094478076094898330),(1514,12322906978081263181894),(1515,1121529911972421813),(1516,1139544862318100653),(1517,73450729886136926427529384),(1518,873792346357121158),(1519,9187577545778120958135),(1520,1089991520709894349),(1521,9335174029561080512725),(1522,1139544861915447469),(1523,995408229805039670),(1524,8929206035155875651785),(1525,114852675792881974466011165),(1526,1026942225639629000),(1527,2535600816102142132265419658395682),(1528,9150548930945954291766),(1529,1094493471136735379),(1530,1094493471136465043),(1531,120407261913235),(1532,1094477525197996179),(1533,134156727894067),(1534,544759813907237043329574289551),(1535,1089990971155439762),(1536,1040450275608486035),(1537,1121523315305423046),(1538,1058448728715903115),(1539,626472622208523650349258932396),(1540,12618090910408166268950),(1541,12618090910408166268998),(1542,576493741410738218),(1543,4612231017210124402744),(1544,1026942224498704541),(1545,100616052621459),(1546,27808651550416138681237526),(1547,1026939475719635101),(1548,1639378441600868396),(1549,120410617757883),(1550,102816485294234),(1551,819754099772031030),(1552,133605831155925),(1553,981904030141407378),(1554,120960977551507),(1555,10537353358),(1556,12550643854),(1557,27506309415048039130251290),(1558,842273196279382070),(1559,1094478076094660755),(1560,139102986313901),(1561,1121529913046163637),(1562,103366643761299),(1563,29058523178),(1564,76472970792326687394119834),(1565,20268245039),(1566,990904631520493677),(1567,1630433364417462314),(1568,35063091988392191936053318),(1569,873801694353555610),(1570,8412701705241055789210),(1571,463922992112853017),(1572,24092467238),(1573,463924642386993199),(1574,986406528444915883),(1575,1135011021960085660),(1576,1135011021960126620),(1577,34760122461037210118594582),(1578,6899906535768877908119),(1579,73148055835491134084399250),(1580,873796744135131270),(1581,8966135548799832473746),(1582,114852675792886373519163437),(1583,8486470663288824971407),(1584,8486470663288824971398),(1585,69521315270132641979064454),(1586,1094498968963571890),(1587,1094498968963571893),(1588,8929066404873044705419),(1589,968391031765778567),(1590,270248416591077418),(1591,986403781007851663),(1592,118210050654355),(1593,824242304827080728),(1594,69823878766432928203858114),(1595,129206978396246),(1596,599232499111764944048062873734),(1597,131953878229050),(1598,4722929494952654897212),(1599,4722929494952654897181),(1600,13651113095330943262802),(1601,111829918476942290041921591),(1602,8080624277618901082254),(1603,927821796849270897),(1604,11437499272096421175334),(1605,103366643761291),(1606,15369625702),(1607,176474770718758),(1608,128107534688406),(1609,4722636729637304418342),(1610,1974499),(1611,15705333959),(1612,9187577545776375971992),(1613,134706416558269),(1614,599232499111764944048062873743),(1615,1053944579064422543),(1616,9335174027362258616537),(1617,118210788769881),(1618,76171182126821597655203935),(1619,120410684416142),(1620,1139547611231699154),(1621,139102919409821),(1622,100615448510550),(1623,56522964092030820783693846),(1624,73148092724475682144600210),(1625,599229175598864247485581377675),(1626,963870386017198219),(1627,824243403734728790),(1628,873799495061913738),(1629,963856090553565245),(1630,427889797047402521),(1631,166037463359530),(1632,133055739748507),(1633,2039961),(1634,4612194984015260221469),(1635,9335169527061367193780),(1636,1139531665762648237),(1637,824256600088977543),(1638,9298276039463032791218),(1639,10268885134),(1640,64986662719836433367130265),(1641,1253469),(1642,14698094739),(1643,986399381686542483),(1644,100616455323795),(1645,102816753819818),(1646,15533261962349013303352),(1647,76473487157030168680571050),(1648,995415378779332754),(1649,75264635254997872939532440),(1650,9335106460720444039306),(1651,136355548954703),(1652,136355549659256),(1653,118209245298823),(1654,833262149740863630),(1655,601703846640862854327546560650),(1656,532377693099126095157727977610),(1657,69823066965553753801965702),(1658,616567590367932118753854718108),(1659,1099011912761753775),(1660,70375052894237),(1661,968389380350853254),(1662,131955221282874),(1663,8043618174189144522890),(1664,127005807747126),(1665,3122240455364105195389350213347628507411333127),(1666,2535600817310809674953263623241762),(1667,9298276023517429809238),(1668,73148055835466941607329927),(1669,8634062630277010899082),(1670,968374534997622918),(1671,968374537145409671),(1672,950362337122140307),(1673,136903627686038),(1674,118210855911559),(1675,73146948904731627220058258),(1676,62266837853094002950226054),(1677,113259899133976),(1678,16175153379),(1679,1139547611231781052),(1680,8486321992267675230262),(1681,9335151511563211866284),(1682,1139513522210095274),(1683,131951596527640),(1684,842270998598467727),(1685,131957099675727),(1686,131951864963100),(1687,131955221037084),(1688,119860592779354),(1689,131956026753114),(1690,16108003534),(1691,1135028616763613340),(1692,9187577558973266985127),(1693,1657393389933265000),(1694,13577380165530571079783),(1695,1121528814205739184),(1696,9150670557825929183400),(1697,563008781253279791),(1698,1139547610761887925),(1699,2810159),(1700,104576031423286146071388186),(1701,990912328639144093),(1702,4908912642396202648349303235002568),(1703,4722848401019082571823),(1704,13355929156955920621615),(1705,75264229494205887253414082),(1706,247613398103490327562007363609),(1707,74959009283906837427200087),(1708,7158165463545855164550),(1709,1089987120784113843),(1710,9298280542513307353304),(1711,986394982230483078),(1712,1103483076057931942),(1713,6752183951195412414550),(1714,986403780873633931),(1715,70428415467721786926940354),(1716,1094503367748239538),(1717,8929061902373466046630),(1718,1026931228979495065),(1719,7932942225440269975638),(1720,1121514518809747640),(1721,58639839069350577686372486),(1722,14698152093),(1723,8412710713540292042946),(1724,8154438261760695328822),(1725,1657391190910009447),(1726,8634067138824709456076),(1727,1053963822531436699),(1728,9298276039463032750258),(1729,73146875099735434166681735),(1730,563013731270197277),(1731,76169189346985196162318365),(1732,13208386729564038815782),(1733,8043618171440029876359),(1734,34760565381073157921366095),(1735,851281496925184150),(1736,74055635513298410416554126),(1737,9298194954321929101383),(1738,69521204589668203077222534),(1739,101167351849095),(1740,15385147569556775731260),(1741,100616052646035),(1742,75264635363083714307678375),(1743,7158160953349493571718),(1744,126457662546022),(1745,136353267253361),(1746,9298276032309361516649),(1747,100616052621465),(1748,69520023853914703256535174),(1749,7158165463547801387146),(1750,9150675058121249792105),(1751,76473561092627450245251228),(1752,1116991675178483832),(1753,878302542450212950),(1754,9298249001915302977622),(1755,13355924648408021327914),(1756,846779546229465235),(1757,968375087236792473),(1758,76171477315281164759933111),(1759,5111781311830583955540573393682601),(1760,13651113095330339184727),(1761,8412710712440646025373),(1762,73450729886136926427553966),(1763,1135043461781430389),(1764,76171477310752275358351477),(1765,39216972464638635146480076288618102922),(1766,133054732320881),(1767,133057014775922),(1768,138552290541681),(1769,124806650757288),(1770,8412557571359201657000),(1771,564559297457987292910505246854),(1772,1135041812513841332),(1773,9298249016208954138736),(1774,8043708226387663626269),(1775,1121521666306441410),(1776,75264044977220606118944962),(1777,9150675031733708955702),(1778,15705333935),(1779,41875732793879927379801613684080050376),(1780,113643749955257346237980728),(1781,1094498966211616915),(1782,1099011914909573335),(1783,1094495120471548039),(1784,68915671624569631903293594),(1785,1094477526137757831),(1786,76473708765672976156090523),(1787,103367622207080622914215958),(1788,9150575970139932000408),(1789,9298262511619103187123),(1790,842270998262898835),(1791,1878064824006230066),(1792,2332742055024220950795652145274959),(1793,968375087236792467),(1794,69823878640316744065187990),(1795,4612231017210527318076),(1796,14020498343915904991292),(1797,1000293335139089261252850286626),(1798,9298280542513306992820),(1799,2535590913186438350997523238551586),(1800,11437499272096421175318),(1801,1121521114201645228),(1802,117659489140822),(1803,1139513522210095258),(1804,1094495120404078731),(1805,576493741410738214),(1806,73753441168057331587858579),(1807,66801232157985880803647639),(1808,547235694022723810027881373847),(1809,113809654939672),(1810,68915929865476964667949194),(1811,927840490828922958),(1812,8486430115490425069607),(1813,238051448545327),(1814,284758551638698843234070356047),(1815,9335156015712460841136),(1816,1139547611231748280),(1817,1139547610829095128),(1818,8633913996085943459883),(1819,1035926881885814886),(1820,1630414672786972714),(1821,2170472873464402218495466168180754),(1822,4722830405312002252842),(1823,9150620988537844391975),(1824,140212951860159084878737405816032685416458),(1825,8966144560948835467414),(1826,16980312221),(1827,233104854622302),(1828,8966176069101918019757),(1829,1135043461982658745),(1830,87971266158727),(1831,7158165463547801428106),(1832,16711983320),(1833,11142887389289425362991),(1834,11807051246225632747576),(1835,16644964481),(1836,109412398870107956040917039),(1838,138555110088899),(1839,9187406391946964574286),(1840,1099011913835569335),(1841,124806113878154),(1842,1646745),(1843,6863017558368784269427),(1844,64684283668457790280884310),(1845,106665245892765),(1846,94016834601007),(1847,1914089222441812010),(1848,8965959893568541810823),(1849,1121530463808970936),(1850,136905573728409),(1851,4612194984015730294826),(1852,238052656504888),(1853,113811198754843),(1855,1121513960731254839),(1856,8966135553199758000274),(1857,117661569523798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31dc4028e7f15bd 0x39fc6a14adf8f1a 0x1e346838adf0ffa 0x1e9c40280030ee2) (w 0x5440a58a4e95bf 0x1ac20a5c1850316 0x118c24546b1831a 0x31de5138458949f)) (q (w 0x31da683c457085a 0x350e22b8c77887e 0x396e3fd85110ff9 0xe4e29983930a6d) (w 0x175c2f986bd08be 0x119426a46bd8ba2 0x35ec51d88909cfb 0x15442994a3b82a6))) (q (q (w 0x39fe33b813308be 0xb9c17586671695 0x3a160c281bc9697 0x386a743c0710401) (w 0x3a2e0a98e898b8e 0x54c2e3827110f1 0x28ec3ff42719d16 0x21e62db84e309ea)) (q (w 0x1ff42fac18d0be9 0x224430f88d310f2 0xa6438f844104e2 0x9c60a98e8b0526) (w 0x1dc440188f71d11 0x52c60648798006 0x1d143fb87bd10f2 0x1dc440188f70b8e)))) (q (q (q (w 0x21e63d3878d0006 0x2282138c2711cb5 0x171c43c8271031a 0x1dc456f880311ee) (w 0x9c63d3878d0006 0x1c7c43cc4411449 0x1e9c13888a18532 0x110438f427195be)) (q (w 0x28ee14982990c46 0x1e34126890b0df5 0x39f673e87fc9217 0x1ef4606814b1c35) (w 0x52e3c687450fee 0x54c0c68e7d0ff5 0x52c6498277181b 0xb0431788670f1a))) (q (q (w 0x76c64a89268297 0x30341154c938ffe 0x23844338c9304ee 0x52c2e482bf0c5e) (w 0x1e343d38a3b1216 0xc3b8827115be 0x242e08e8d428297 0x1efc3fc82990e3e)) (q (w 0x35b44638454981b 0x396a649c3f7023e 0x322413b8153031a 0xafc31788e110ce) (w 0x30343c681e70ee2 0x93464986fa9adb 0x1fe40a588011ada 0xc3c687a70f7e))))) (q (q (q (q (w 0x8fa001c27115be 0x98c3a3414b999a 0x181c162427184be 0x9da56fc29b0c0f) (w 0x8745864c93831a 0x87c2d9421d9a72 0x117429b4d6d8442 0x39a67348d6a9cb7)) (q (w 0x15b425d831b0b2d 0x7cc5ba4e7d9752 0x13ce34e84f29d13 0x117456889e5099d) (w 0x3a2e44487a68d3b 0x38c2746c6e311a6 0x87c11e4e31893a 0x18e44d14e8f8432))) (q (q (w 0x3a4e512871e9d23 0x181a51eca3d0b45 0x1bea74ac29b0b86 0xa6412d871f0c06) (w 0x180e2e382c5058e 0x2e52745c6111d15 0xa6438f4b9583fa 0x138c71c8b889d2f)) (q (w 0x10bc48f85b70ad6 0x289c13889309c73 0x1efc3fc84fb09fa 0x3ee68e80fa9d33) (w 0x3ea4f0c32513c1 0x2d2c39f40fb8a12 0x2d2e2b187bf0ff2 0x9c600182711cd1)))) (q (q (q (w 0x34760c685bb132d 0x3a4a466c11f1199 0x273c2284e698532 0x23140908e969d27) (w 0x96c31c86fb058a 0x1fe46bd86a70d56 0x3a543fe4e978f7e 0x201428785090ee2)) (q (w 0x3a6e28d8e829d2b 0x1ff474ec5131d05 0x217474d87711112 0x3a543ff89a30c5e) (w 0x1ff274ac7a7100a 0x14243b88e9f9d1a 0x3a8640185c70a1e 0x3a8e27184410b6d))) (q (q (w 0x148c752c2930e3e 0x127c4a286a119f2 0x146428d87fb0322 0x18ba753c8030b8e) (w 0x171c28986030322 0x33e475241919006 0x145c3fd8e97128a 0x1a5a301c8030b8e)) (q (w 0x16dc27189e11d16 0xa4c14c871f0882 0x1ff430187e1128a 0x1ffc75387710322) (w 0x3a5440185c71d42 0x13220c8c7a70fea 0x2794149871f1d46 0x1584568894519f2)))))) (q (q (q (q (q (w 0x1ff42e48801064a 0x14543ff8b4b0fc2 0x1fd428786730a36 0x133c71586968ac3) (w 0xc940c6880108ba 0x1f843fd87fd01f6 0x143428585091d32 0x1e9c3fa8e950006)) (q (w 0x634606899681f7 0x1ffc2e48e9d0ffa 0x6442b0877101f6 0x34f207dce950f4e) (w 0x2514350829313d6 0x14643ff87fb10c2 0x64640185c70a1e 0x200c2e385091d3d))) (q (q (w 0x1ff42e38e8c8ac3 0x1dc42b087ff1d3a 0x3a5407d842f0322 0x1a5c26741919006) (w 0x2e242c7831f1502 0x20042b5845d08a2 0x2c242d8818d0526 0x1dc43fd87fd0b6e)) (q (w 0x143c28585091d32 0x158621780030f4e 0x2512301ce310a45 0x13fc13849e18b92) (w 0x16dc2b5856d16be 0x27841498a3b123e 0x10bc3d3851b0a2a 0x3ec0c885610ffe)))) (q (q (q (w 0x134c5c442719d2a 0x28ec48f85b70ad6 0x1e9c4f0842f0526 0x3ec0c885610ffe) (w 0x279471c49eb9d2a 0x265c30482931476 0x27ac3fe818d1112 0x1ffc2e482710ee2)) (q (w 0x3ec74a87a70ac2 0x39a44cb40fb8322 0x1ff42178191831a 0x1434284877114c6) (w 0x3472138c5bb0a1e 0x144c3b887fd1142 0x1ffa2b0ca630a36 0x1dc2450c2711d3a))) (q (q (w 0x22843fe8e9b0322 0x10bc13887ff0b76 0x3a543d380fb0ac2 0x1cb42a6873081f7) (w 0x9c612787148323 0xa422b0c1b30579 0xf02450c28b15ca 0xb1a4f5c2cd05a2)) (q (w 0xaa438e4a3b8496 0x26de17a89b69503 0x14d2572c4b50b31 0xe9c6fd4adb95b6) (w 0x2d2e64d8596874f 0x2d6e4d38b5b0de1 0x30360a3800f1c49 0x34762b682670b2d))))) (q (q (q (q (w 0x4ca69ec5630e7d 0xb1412c8255054a 0x27a414442a5858e 0x29064118a4093d3) (w 0x39b2712c3731311 0x38ae14582910526 0x136602484d916ed 0x2dde39582a91085)) (q (w 0xb443e089890f99 0x54c62484889c63 0x13ec5dc4c4985ea 0x1f8c066871c9c73) (w 0x39b628487ea9cd3 0x3a2e23a84710b01 0x902650c4fb1941 0x3a361638149048a))) (q (q (w 0x12ac2cc4e958382 0x3a660988e809d2f 0x385e0078dd51c2d 0x3a7639782a91091) (w 0x7024d6c9ad1075 0xac47244e9f9c7e 0x13e415a8d1e9d43 0x3a9633284049d47)) (q (w 0x3a9e33881670261 0x3a5631c86111d29 0x3aa600880150c59 0x3aae3f584e50fd9) (w 0x1fc2138c2710e5d 0x36c2756c78b049e 0x190260fcc1f049e 0x3abe00780090026)))) (q (q (q (w 0x18fa21bc4370b6d 0x3ac600780090026 0x201c3a487c11181 0x3ad62b28e729d67) (w 0x33e06780d10ba5 0x3032068c53b0b29 0x60c5d6453b835a 0x20dc6f4883a9d6f)) (q (w 0x63441d4eb9905a 0x1d4c7404ebb8f6a 0x3afe11285429d7b 0x3b063d288890fd5) (w 0x3b0e3d8818d106d 0x36ea762c3d5079d 0x210a05fc09d017e 0x3b1e3f98dbb86ce))) (q (q (w 0x3b2616b83390269 0x3af60098dd31d79 0x4c00780090e95 0x3ac640f8eb08027) (w 0x4a765c2f5105d 0x97c01a40139012 0xb9419f83029d9b 0x3b4675587f29d9f)) (q (w 0x169a769ce8f1ad5 0x169276ac7f31d56 0x3b5e40288031b6a 0x41408383a900f9) (w 0x4163a9892680fb 0x3182083c01f14c1 0xea612083d30052 0x20fa068c48d01a1))))))) (q (q (q (q (q (q (w 0x20f276cc8431546 0x31e276dc7b7031a 0x3b7656789c70052 0xf4276cced91081) (w 0x245224edf8612 0x246eb4ee18ea6 0x15020a3c00f028e 0x375e2b18909152e)) (q (w 0x5aa69cc5631a71 0x35aa771c2410052 0x2b52102caf7040a 0x1c947574ee589ca) (w 0x3b9e00280ee9d5f 0x3ba616b83371ab1 0x32e2775ca05101d 0x390a776cd5902ce))) (q (q (w 0x3bbe1c080e70436 0x2452778c53f0935 0x2b0e01f805b1586 0x45c779c03f01dd) (w 0x38c6094ef58226 0x3bde021805a9827 0x2a40898ac3022d 0x35fe1a68d7e9df3)) (q (w 0x31ca514c0991451 0x11e41ab4c73812e 0x83e091820e86af 0x35ba6d9c0111b65) (w 0x1a46dc4d6f8756 0x2c160f88b049b73 0x2a6277dc5c9058d 0x87c6c74a998872)))) (q (q (q (w 0x11c623884a69b1f 0x3412253c1410ae1 0x7fc70e45718252 0x13ce23984f29a0b) (w 0x2c32353c5c90d4d 0x4f46df4b0d92aa 0x8764aa821c9b7f 0x2e5a152c5c90549)) (q (w 0x546d94b978b92 0x35262258d489b67 0x15c22b3c5671531 0xa6c56c457188ea) (w 0x112622486b49533 0x147235ac0431965 0x2946cf4ad986c2 0xe741758b589b3f))) (q (q (w 0x1ef25accd0b0716 0x387616687d51816 0x21043ff8ddb0c4d 0x34246b746278e0e) (w 0x3426054810b01d2 0x315e5b5802318ad 0x317e62f8d8b18c1 0xea611f8d5b0751)) (q (w 0x24526adc0cd0e51 0x45c01f8b8d1b2e 0x22225c6c0a90226 0x3a0c3ff4efd91a6) (w 0x3c0668d87069dff 0x9e2781c2d90a81 0x11742244f0583b6 0x116459183f89e0f))))) (q (q (q (q (w 0x2ebc289833a9e13 0x3c2e06687308677 0x3c363688aa31b49 0xefc60482f51015) (w 0x3c461b486049e1f 0x20f24f5c9eb0f79 0x3344054f139112 0x1a9442f4f158e4e)) (q (w 0x7e409746a59af6 0x13941ed86a490bf 0xf6c3834f178a9a 0x1b447868dac9e33) (w 0x1ec478b87ac8da3 0x1bcc3d387b70f66 0x1b4476c47a78f5e 0x153422e86ac8da3))) (q (q (w 0x160c24f8e368d5b 0x8fa76cceb11b92 0x117441e4f0d8152 0x9e459f88949e2f) (w 0x2bba59fc867116e 0x3c6e1c08a171442 0x105a69dcb1b1a75 0x33bc5b54f1d8702)) (q (w 0x151a677c03f000e 0x7f41e984971c96 0x358c1c28cd917e6 0x44c08b803f19de) (w 0x1d0a24bc3ab0152 0x3bc41214cef93e2 0x59c1868e4b897e 0x45c6b18b6b1706)))) (q (q (q (w 0x2e346cd811301aa 0xbc25b5c3ab0152 0x2dac24b469b8d36 0x28e420b4497971a) (w 0x2dae6d0882e9473 0x380a5c1c42f082d 0x28c4894e0383f2 0x3bc612d8b3a9227)) (q (w 0x3c7e316863f0dda 0x3c8619b80e70839 0x360417b81c91581 0x7ec3398cf71b7a) (w 0x2c146c041c99cba 0x2c160fd8acd0ce2 0x3c8e0fd868f14c1 0x1472792c0e51609))) (q (q (w 0x2912793c339066e 0x2c6a794c1f90146 0x3562795c7550f9a 0x3cb672e81311b7a) (w 0x3cbe1218071138d 0x2ec2746ce8d12a1 0x16b420e468f8d1e 0x19c40248ac71d02)) (q (w 0x3cc6566828b0522 0x3cce14682b11c2d 0x385a798c1fb1e61 0x3cc270bcf33032a) (w 0x7e40964f31801a 0x3a02799c28d0516 0x35c3204f3583f6 0x323c1624f3781c2)))))) (q (q (q (q (q (w 0x394070863e991f 0x38c65689149e73 0x18e433d8e8c9e77 0x223a355c6ab0d42) (w 0x27c4914f3d80a2 0x38407286429e7f 0x3d0e17a87ee9e83 0xe34173839b1b29)) (q (w 0x1a3e0fc868e9b2b 0x18b472dc3731cb5 0xefc7a188309e8b 0x36546304f439812) (w 0x3d1e12c82c69b2b 0x3d260fe8acf0a91 0xd8e430862f06c5 0x3ccc024800d1965))) (q (q (w 0x3cca7a5c9f317a2 0xce46594a9b9536 0x1044474f33801a 0x3d3e0978b7e9e9b) (w 0x3cb2580c0711601 0x1a247304b05960a 0x7ec582828b070e 0x3d4e05483cc9ea3)) (q (w 0x14245bf8e191e61 0x275a7aac1fb14da 0x3cea4ebcb051ea2 0x143c5224f3b81ce) (w 0x3cee1d58f3a9ea3 0x36da6f5c06d1bd5 0x3d345e84f5788ba 0x3d544eb4f4d9e96)))) (q (q (q (w 0xb0c43e827893af 0x2e827aac6370c52 0x233e4678f5987ce 0x113438e89830f49) (w 0x90c07d81db1eb7 0x29406c8f5d848a 0x233c07485171dda 0x1c00281671eb2)) (q (w 0x165a467c0c30016 0xae42804f599b22 0x3d6412f8009176a 0x144c0d0800b144e) (w 0x1c4e3815f000a 0x146c052805703aa 0x20ac2ec87aa8343 0x1c9440d82b70b66))) (q (q (w 0x11ec3bb881f102e 0x6840a2847d0286 0x233c061850d17c2 0x68628980d90a36) (w 0x152412184151431 0x140646785130ce2 0x188a2ecc5bb1301 0x17641498943085e)) (q (w 0x157410980f49eb3 0x28142d18349072e 0xb1431885ed11f6 0x15e42dd82a909ca) (w 0x84e5e18dae81eb 0x1eda6d7c563085e 0x1e843d7871701ea 0x14040ed8f590f62))))) (q (q (q (q (w 0x14a4581850d1b5e 0x36428986710342 0x3d646780c3014a 0x6142e9802f0265) (w 0x323c0f181eb0316 0x1d043f782990bb2 0x1f943dc871d0f4a 0x524667844d0df2)) (q (w 0x16ec4e38c9d01f6 0x233c0618019000e 0x3d453b80d9014a 0x152c4de84e08343) (w 0x16ec2a48543082a 0x13c1a1802c8a03 0x122c0dc83af076e 0x754280845b09a2))) (q (q (w 0xae43f98a750a12 0x36bc0c1818d0316 0x97c13d8e270df2 0x5240af824504ca) (w 0x8fc433867b11f6 0x18bc31885e90486 0x3d645cd8f5503b6 0x1c743d287410532)) (q (w 0x11343f287b90fd2 0x16ec53b81a101f6 0x29446780c3000a 0x1e920d0c0f501b2) (w 0x76c07d844d1eb2 0x6840b189c70486 0x1c07a80a501b2 0x28f439e40f58186)))) (q (q (q (w 0xb14318863511f6 0x6862dd82a909ca 0x2bca07ac0e901e9 0x2ac1f383cd0822) (w 0x35fc18140f581ea 0xede0058451118e 0x90c2c7887b1431 0x9465c4501847e)) (q (w 0x16d42db858f09fe 0x113c51385010502 0x2a245ab8805076e 0x1fd446e800b0a1a) (w 0x1ff44dc811d0e3e 0x281c02b80fb0a26 0x3d403d8a63000a 0x3bc08e8116876f))) (q (q (w 0x2bca077c007000a 0x8c0778a611982 0xf9c1e683d10052 0x3d607a83b70156) (w 0x134c5f584210839 0x13c0ea81b909c6 0x60c76083310a12 0xa64636885d11f6)) (q (w 0xae43f9862f0c62 0x76c163871d0f4a 0x299c2268daf0012 0x98c4e3824314ee) (w 0x15c07d824504be 0x4746cb802100aa 0x16ec05281130232 0xae607a8007000a)))))))) (q (q (q (q (q (q (q (w 0x90c43381db1925 0x323c16281490c5e 0x289a1dbc18d0b76 0x378420e45e9865a) (w 0x16942a98e0e8e7b 0x1fa4228814d0842 0xd9c3dc87ef0fe6 0x289c6ae849d0a46)) (q (w 0x16ec284833114f2 0x2d6243dc12314ce 0x21ea467c007000a 0xa4c15888cf0a22) (w 0x25640df818317a2 0x18c431a885d11f6 0x2416389610c5e 0x98c5308a7714ce))) (q (q (w 0x15402b824504be 0x29408c8d970042 0xae407a800b0b76 0xde41838a0e8573) (w 0xf9c1e683d11ca2 0xae600582b90156 0x145318057196d 0x21ee15c807b01ea)) (q (w 0xf9c1e88023196d 0xae403d887b0156 0x333a07ac00501ea 0x176437c81db0e9e) (w 0x2942848a7903da 0xae607a844d0fe2 0x1540f68ccf0df1 0x11343f48a790a3a)))) (q (q (q (w 0x143c1db8a768e9f 0xa6415c8a750e9e 0x1fc438e87a50fd2 0x29407a80fb089a) (w 0x1d3e7ad80fa8573 0xae40b38f5d1dd9 0x1c00280c301b2 0x1fca15cc0a50016)) (q (w 0x5bc48f85d31c16 0x152c01980c5030a 0x1d3c636826d056e 0xa640ed81f311c6) (w 0x90c4e38a7707b6 0x1be4515871d048a 0x4746cb802100aa 0xae40898119023e))) (q (q (w 0x1f943dc87a50e82 0x1c07d844d0fe2 0x61605280f50032 0xe2a15cc299076d) (w 0x233e20d887b941a 0x60c5e882bd085e 0xb1c317885d037e 0x25f45158a6114ee)) (q (w 0x365c0108055048a 0x44c08c811f023a 0x1c2dd818501d2 0x17620c2c0a501ea) (w 0x26f64a1814b03b6 0x20b438281ed106d 0x7b43744a0f9076 0x252414c872f0e56))))) (q (q (q (q (w 0x7b437943b7876e 0xedc3da87b10f5a 0x333c07d850d141e 0x1df21dbc11901d2) (w 0x1de4377850d03da 0x3d428983b70f02 0x3ec4dc811d199e 0x61402b811901d2)) (q (w 0x61428d8517014a 0x21240f6870c830b 0x11745a9862e876f 0x1cbc42282991736) (w 0xebc6204a3d8b76 0x36f46f943ad875a 0x32e451582b698db 0x2f342db88d101fa))) (q (q (w 0x288450885771a16 0x284c1f483df07ca 0x37b45118aa10436 0x141c08def18ce) (w 0x61405580f50016 0xf441bc8b8698cf 0x36f60058a2115ce 0x288c02b8c85111d)) (q (w 0x37860c280ab0616 0x1544e380e9111d 0x382e055800702c6 0x319c0c28de10a3a) (w 0xaa46074e0f8ce2 0xea613683a89eb3 0x1c1438689430d59 0x1ab62dd86f30e12)))) (q (q (q (w 0x3d6e3d989830e59 0x260e3db89830e61 0x26562dd8f5b132a 0x265412d86ad0e05) (w 0x20ec4d68a3c8d5b 0x211a51ec7b51066 0x3d6e3d988391332 0x1edc41e81c30fe5)) (q (w 0x3d7615487168387 0x3d6c0e18c0f0536 0x1e0c4a68c0e8387 0x6344d54f5f8efe) (w 0x70c3d6882d106a 0x76c11f82451ebe 0x23bc2718a3d0d5a 0x5140e98dbd1a82))) (q (q (w 0xf541f283a90282 0xf44061841101b2 0xa44478ccf06d6 0x32740a4815f1426) (w 0x2ac07a8007138e 0x143c286867118ce 0x149a0e1c1851c1e 0x10740c0833d069e)) (q (w 0x25b44be844f04da 0x47c6cb83d11456 0x3a408981191a2a 0x383c286850f0386) (w 0x61405580f5000a 0x142c25f82408387 0xc341c0846b0936 0x70c0b38b471742)))))) (q (q (q (q (q (w 0x36f20e1c1850156 0xea61c08a170436 0x176225fcde11a69 0x96c4ca45d99286) (w 0x1ab62ec87b50de6 0x18bc42e81c11ebd 0x1e024cac5bb058e 0x8fc122899512c2)) (q (w 0x5241ea86ad03b6 0x3b744e38af907a2 0x30c07480d906d6 0xbac1988a1710aa) (w 0x382c25f8dbd05ca 0xea407a800b000e 0x14240c280ab0386 0x6160e185110386))) (q (q (w 0x216424282fd0b11 0xda431786330cf6 0x96c2dd849f12ce 0x200422e83b30387) (w 0x1c33886191e6a 0x3d440183ed0032 0x1ff46678a7f0fee 0x15c65b80ef0a26)) (q (w 0x1ec0028a0714c6 0x6145318517030a 0xf441bd8b8685fb 0xea60058a2115ce) (w 0x28ac5ba815f1dc1 0x37cc0fd8c6d14c2 0x146c57c888f01de 0x61407a830b00ae)))) (q (q (q (w 0x223a1d9c2fd0156 0x2ac0c280ef81de 0x112c3f443ed85fa 0x298407744bf9016) (w 0xecc28e816300aa 0x19c417e80ab030a 0x31ac1c68a2281df 0x2ac28e83b3800e)) (q (w 0x315a356c18505fa 0x33b40044961800e 0x343c51581f1050a 0x333c1f686ad1b56) (w 0x140778961111e 0x61407a800b000e 0xfb2077c2fd0156 0x292402b83b3158e))) (q (q (w 0x61433880ef08fa 0x2c92077c2fd0156 0x1fb2356c2e509ee 0x328a4cac80f0896) (w 0x298412d8b3b0052 0x2ac66783ed14b6 0x61407a8a5305fa 0xf441ea8b3a940f)) (q (w 0x281c6cb8023048a 0x144c4ca80f514a6 0x12fc0c282fd0156 0x281e07781850a26) (w 0x2b9c19d82eb0719 0x280c6bd83d509c6 0x18cc31a885912b2 0x90c1228285058e))))) (q (q (q (q (w 0x45c1f68d091972 0x294c25f8995111e 0x3bc50383b312c2 0x2c00380050b76) (w 0xbf4055818501ea 0x57c2b4800881df 0x29845638c6d1456 0x3d41f68ccf1be6)) (q (w 0x1ea22b4c2fd0156 0x112c240880d1aa2 0x216476081c10b12 0x18bc319885d0d1a) (w 0x138c240c5bb058e 0x3b844b681810a4e 0x12fc52982e50492 0x28ac0f98a61048a))) (q (q (w 0xf441ea8d9715f2 0x15a401082430046 0x2ac1d4850d0ce2 0x3bc17e818501ea) (w 0x15a6338856900aa 0x290a503c50d1491 0x1a8a509c9fb0896 0x205440882c712d6)) (q (w 0x2d3c38e46a38b76 0x1a8c22587ef0fe6 0x2884573836b1bea 0x1a8e0ed8a530016) (w 0x13ec1ea8a1310d5 0xbac1c6852715ce 0x1d4c0c0817d0d46 0x28ac12281f10502)))) (q (q (q (w 0x342408f8cb90486 0x223c08b83ed01ae 0x15a41d9896114a6 0x1c00285bb140e) (w 0x2ac0c280f50016 0x3bc28480ef05fa 0x147258eec81df 0xc340b380ab0016)) (q (w 0x6145d083df071a 0xbf40778b47000e 0xd82077c0ef0a16 0xc5c07ac33700a6) (w 0x163c13683f9026a 0x2db400b41858442 0xbf62dd863f117e 0x1c5a18bc9431925))) (q (q (w 0x3c4c3c143ed9b0e 0x21741f6894312e2 0x15a62dd82c70c5e 0x3c2b4819514d9) (w 0x98c31888fb05fa 0x10842178575058e 0x11642288109023a 0x16ec1228221030a)) (q (w 0x1b9c04b809f01de 0x19c42a1854b0986 0x113c47e8576830b 0x4ec20e8115085e) (w 0x2bdc6af8053027a 0x61411e8d591dd2 0x1b9c04f84c301de 0xc5a0c2c6710a86))))))) (q (q (q (q (q (q (w 0x21243da89a3113e 0xb1c32c83bc85fb 0x15a62dd825b07b6 0x283c2b482fd0f01) (w 0x113c1b0859705e6 0x14f421784311242 0x107c20e811506d6 0x3ec073833700a6)) (q (w 0x76c0fd812f046a 0x130c04180ef030a 0x3d20c2c097013e 0x3d617486570626) (w 0x27c07a851b0309 0x10bc2ec418581de 0x27cc46f80c301b2 0xbf60ed873b025e))) (q (q (w 0x2912189c0e715ad 0xc4c0778f2305fa 0x19c45ca81850a36 0x32b42268742830b) (w 0x3aac2d142fd81de 0x2c0c6d788fb0fe6 0xa645cd87f10c62 0x1be438e87a503da)) (q (w 0x16ec07d844d0fd2 0x25c28e85fb023a 0x19c45ca82fd01ce 0xa422bbc18514f2) (w 0x152c2bb86598332 0xbf4073851d0a86 0x1a8e0c28671172a 0x165c22788b9144d)))) (q (q (q (w 0x1fa437c81ed0fe2 0x3ec2bb844d0a96 0x17ec35181fb046a 0x147417e801101ce) (w 0x299c3388b95012e 0x14722bbc18514f2 0x39c48c46a3830a 0x6142bb86a314d2)) (q (w 0x6160778671172a 0xebc58745778a26 0x91411a802d0a86 0x13b42c98597093a) (w 0x179c2d285a70a96 0x18cc513867b11f6 0x268c3f8862f0c62 0x1fcc38e81ed1286))) (q (q (w 0x1ee43a087e90f4a 0x248407d844d0fca 0x2b34210842f0862 0xce40738331083a) (w 0x25c17e80110062 0x299c2dd8083013e 0xbf628a8a44805b 0x2faa1d7c0ef03fa)) (q (w 0x1c7427189a31166 0x113427087a50fe6 0x108421780fb0a7e 0x2b3408e8041148a) (w 0x46448c841f083a 0x29a419c80e70226 0x15dc53c802d075e 0xb607785bb030a))))) (q (q (q (q (w 0x2824097842d1279 0x86c07780a9123a 0x6161c08549172a 0x3bc0c280a918c1) (w 0x250c4b841858702 0x28847a943af87da 0x61416d8671142e 0xb601683810436)) (q (w 0x19c404f8f3501f5 0x61603d8a630a26 0x3bc28d8f2301f5 0x61603d8a63030a) (w 0x86a2bbc4b51779 0x2c4a351ca21152e 0x227e1f383df152e 0x22ce01680a90309))) (q (q (w 0x15222bac3df0ae9 0x348a47ec1fd070a 0x25864638143056e 0x1c5c3d78b570f6d) (w 0x25842ec87b10f52 0x76c0f9853d08a2 0x144c1b08a450786 0x35bc505891d0a36)) (q (w 0x223c06a80470186 0x61447e8d6300a6 0x22cc077802d00f6 0x20ec15c872e8bb3) (w 0x96c6a7496b8f6a 0x1c0c41687ad1292 0x20dc15c872a940f 0x25ac50386a50f62)))) (q (q (q (w 0xf9c227835309c6 0xf34504854b07aa 0x1764124821b0a82 0x35401c851b0a26) (w 0x35bc08b8ccf008e 0x23f46b18053111e 0x282c03d80ef0b76 0xae601681851166)) (q (w 0x2fcc5a185750a89 0x19c22bac1fd070a 0xae615c85d98a26 0x1b24352c63912cd) (w 0x296c12d86c99406 0xf541f383e914a6 0xae40c28995097e 0x33b4136496b805a))) (q (q (w 0x19ec4a881490482 0x294c12d89670c5e 0x34dc67a80451d12 0x248408e80511232) (w 0x114422c8e650a3a 0x358c1bd8995097e 0xbcc03d8c61070a 0xf441888c9105ca)) (q (w 0x61407782b912d6 0x294a4b5c8b3005a 0x281e1ea83e71de2 0xadc0a48a2b0481) (w 0x138c33d85b312a2 0x1aac1638d7b0c5e 0x324467a8a5304b6 0xbcc1888d3705ca)))))) (q (q (q (q (q (w 0x296c50383d108a2 0x47c08e81f30a7a 0x14545948f23148a 0xdec4ca84bf0b76) (w 0x61463083851ac6 0xae407788b300f6 0xbf21bdc96b005a 0x31841bd86710a7e)) (q (w 0xae407788b3030a 0x7e45bf402d805a 0xae644d8a4c830b 0xbf600680ed1965) (w 0x107a1bdc51b18f1 0xdf450446ab9962 0x2b3a1beca0b002a 0x3b41bd48b38a36))) (q (q (w 0x3bc19b8a39083a 0xc724b5c42f001a 0xf9c72844b98972 0x28261998416940f) (w 0x2fa21d7c25b075d 0xb541e54a2387ca 0x273c48f4a3985b2 0x10bc5378141036e)) (q (w 0x290c29085049487 0x14865f0842f14de 0x25ac65b835b1229 0x3bc1d580a91e76) (w 0x1484228435b805a 0x377c217835b005a 0x237c016835b17c2 0x2e221adc42f11d2)))) (q (q (q (w 0x29a24b5c2eb069e 0x2b3661286ab01ce 0x141256bc1ed0df1 0x29bc521896b09a6) (w 0xb4217835b159a 0x134e217845101de 0x200c521c44d0fe1 0xe0c021891495f3)) (q (w 0x3cec6308119083a 0x2c046854b038152 0x16c4534858f01c6 0x289c5c5834f0666) (w 0x10bc56688e911be 0x27c50e4acd81de 0x114250eca6900b6 0xd6c58184d3159a))) (q (q (w 0xd6e01680ef085e 0x4d46ac8ab904d9 0x134e07780f50272 0x134c07188b30835) (w 0xb45f08f2111be 0x90c04b826c89a7 0x4d4095812f1ab2 0x134c2284b0f8272)) (q (w 0x11741d68afc89a7 0x153427285a1093e 0x190c00b862d0c76 0x16ec45f863f1156) (w 0x2bf65678c6e875b 0x1e9c7af89430c0d 0x181e2dd83db04b6 0x1cbc3da82a911b1))))) (q (q (q (q (w 0x283c30388490f02 0x248436380fb194a 0x304c79f8119023e 0xd6c289809f01c6) (w 0x134c2188421005a 0x39c19b86aa8c0f 0x3bc30383ad0d8f 0x1084016835b0a26)) (q (w 0x113c5fe44d389a6 0x358c0898acf1226 0x3cec18989230232 0x3bc26983ab0152) (w 0x39c01688ce89a7 0x181e07784d314d2 0x1fc23d3c2e51bf1 0x233e22687e915ae))) (q (q (w 0x29e4609811f1d06 0xaf47a548d989a6 0x233c09e813b01f6 0x45404b844f0972) (w 0xc541ad802d0232 0xbc4073843114f2 0x44303842b085a 0x299c07788d914d2)) (q (w 0x10c355460789a6 0x236453480e70c0e 0x181e269802d01de 0x313c09d8a2b1b51) (w 0x3cf463c8a451e9a 0xe0c08f811d161e 0x3cec6d98c610226 0x134c30383ab0152)))) (q (q (q (w 0x134e1ad802d01de 0x4d408e81a11d5d 0x289c22b81370272 0x5c32b8be111be) (w 0x3bc45f863f0a26 0x3c84269835b005a 0x3964074873a8c0f 0x1b3c18f868d0d56)) (q (w 0x254c1548a050c3a 0x144c00b84e50a36 0x18b431d864108ba 0x144c45f863f002e) (w 0x1b1c32bc4310842 0xd6c01680ef0c0e 0x3cfc57e81188c0f 0x181e303809f01c6))) (q (q (w 0xf9c18989131ac5 0x3bc30383ab0152 0xaa430e460789a6 0x1fcc38e845d1d56) (w 0x29d41b387e90fde 0x1084218831f0672 0x39c53c841b0d56 0x3cba30eca6910f6)) (q (w 0x14540e68d0b1762 0x27c071811900b6 0xb4077861d001a 0xc4230ec60706b6) (w 0x39441e883790c02 0x187405483e718c2 0x3bc1ad84d30c0e 0x2bb4778435b805a))))))))) (q (q (q (q (q (q (q (q (w 0x18060aa892889a7 0x15bc69181c30526 0x39470b813d0276 0x134c07d89770872) (w 0x23741aa85bb0a36 0x1ff422e87f71512 0x186401688010a26 0x1fd44668a7f1006)) (q (w 0x1b5a269c35b00f6 0x186407d8c291976 0x1ff401688011512 0x1ec40180530a26) (w 0x134e1ad84d3117a 0x385c30a8577125d 0x30a438f8b57100a 0x237407780fb01ca))) (q (q (w 0x1ff43df8a890fea 0xd6c03d80530a26 0x3cfc34744d389a6 0x3bc45580fb01c2) (w 0xd6c03d84d3195a 0xd7c036888e89a7 0x22cc28d83d3148a 0x303a1afc0a901de)) (q (w 0x15de41a88311292 0x2a4077835f1229 0x35bc1bd435f89a6 0x2a41af800d00a6) (w 0xd7e01680ef09a6 0x127c2448b791405 0x18cc42c862f0cf6 0x90c0e6888e86f7)))) (q (q (q (w 0x36540388acf00de 0xd7c53180a918c2 0xb6077802d06b6 0x120c5a9435b8a1a) (w 0x2e6c0c6862f191e 0x1c743d285690532 0x20c3f487f10df2 0x10c07d8119089a)) (q (w 0x29a4073841d13ae 0xdac1cd8acf16be 0x237c07785bb155a 0x29dc2848a7514c6) (w 0xd7e1ad802d0a1e 0xd7c17282eb07f1 0x289c1f98e3886bf 0x237c533802d159a))) (q (q (w 0xd7c1ad8a63085e 0x10bc22b811f023a 0xd7a269c35b14c6 0xd7e22b811f023a) (w 0x11343f989990f49 0x1043558a6d01f6 0x29a407381150086 0x298c077844f1826)) (q (w 0x143c53b850914ea 0x22e22b4c35b005a 0x185650e860781ce 0x15a446f835f144e) (w 0x298c01680ef0a1e 0xd7e269835b14ce 0x2caa269c2a911c5 0x1fc437c871d0a9a))))) (q (q (q (q (w 0x3ec22687ef0fe6 0x323a2b4c11f023a 0x156427589ab1c82 0xebc1548a99031a) (w 0x1fc438e87a504b6 0x1f943dc87e90fe6 0xc479280fb089a 0x3bc2dd8b9514d2)) (q (w 0x298c218842f0842 0x3254228811f1242 0x142453a835f08b2 0xd6c016850f14ee) (w 0x3ec1ed8a42875f 0x18ac3f845698ad2 0x3b5c22687ef0fe6 0xa4c162863111f6))) (q (q (w 0xebc2b480e91e96 0x10bc21080ef0b76 0x114408f892114c6 0xebe1ad835f08b2) (w 0x29a22b4c4b10639 0xeba30ec011002a 0x10b421582f10ad2 0x298c016835f08a2)) (q (w 0xd6c30e8a67062a 0x28c631435f81de 0x149c18c8310875f 0x313c62883d1036e) (w 0x2914581842f089e 0x14464e811d17a2 0x223c0898d630082 0xb479d83af0702)))) (q (q (q (w 0x3bc0548c610756 0x12022b4c35b06be 0x12060218037187a 0x1a3e3d2844b0f51) (w 0x120444780c3137a 0x365456382490daa 0x3d44567867514aa 0x3184284850f192a)) (q (w 0xf5425f80ef0152 0x36cc5248a2107ca 0x296c12d811d0756 0x2bcc529845107d2) (w 0x115c1ad856906be 0x112c3f94481805a 0x10945f54675902a 0x1aae3f1871d0f4a))) (q (q (w 0x1f8c38e875f0f49 0x63414c89968d8f 0x1ea43b987210daf 0x96c363844b101a) (w 0xc4418c859314a6 0x4742278a5b07a2 0x2ca4791853d023e 0x2b3c0ed8a551b2a)) (q (w 0x16ec284850f1ea2 0x3bc0548c61005a 0x12042b4835b06be 0x3bea1adc517005b) (w 0xb5c2f4435f91aa 0x15a614c8d4e8903 0x1c743f887a504b6 0x16ec07d844d0df2)))))) (q (q (q (q (q (w 0x146453b811d023e 0x17a6016851114ea 0xcf40248a6d10f5 0x10745068ab70f4e) (w 0x14442f480e90836 0x47c531802d0a32 0x3bc28c86148bd3 0x17a45138a63005a)) (q (w 0x1874533845108ae 0x2a622f4c35b01de 0x1e943f9825b1d56 0x185607d844d0fe2) (w 0xaf4545868b1d1d 0x261c536828b032a 0x3a4288851903f6 0x3b5c2268ed48d8f))) (q (q (w 0x298c21784210b76 0x1b1c7a58293116a 0x16ec288861501d2 0x10bc210802d01de) (w 0x39944908a630862 0x10b4533842b05e2 0x3bc1ad861d14c6 0x15a438e46158bd2)) (q (w 0x29d453b844d07da 0x1b1c07d854b048a 0x164c2cc85110a32 0x18541f984ad1466) (w 0x10b4215843105e2 0x16ec2f48421085e 0x18745338a63005a 0xcaa1f6c0ef06b6)))) (q (q (q (w 0x17e433b864b08c2 0x23ec76a84291e22 0x18bc31885570d1a 0xaa44b38c0f11c6) (w 0x1be438e825b07b6 0xfec2dd811f023a 0x1ee43f28a7914c6 0x11343f98eab14ea)) (q (w 0xb428583ec8657 0x10a65048d7c87db 0x11864d18f5d0589 0x15a628c8ef70839) (w 0xd6c1f68f3b111e 0x9b22f4c0ef005a 0xbc41208145027e 0x113c1e883050932))) (q (q (w 0x47c2f4842d0856 0x2a46d98f3b0226 0xfb41d5802d01de 0x12b44258ba28bd3) (w 0x10b421582f1060a 0x39445798a39085e 0xfb401685e907ce 0x7ec5618e2a8bd3)) (q (w 0xb407785bb1ade 0x363c15b45f98152 0x18562d885b509fe 0x112c28181a31d65) (w 0x10c01b8ec106a6 0x112c759461d8686 0x138c28186ab0346 0x223c023803906a6))))) (q (q (q (q (w 0x155c2ac8a550c3a 0x17e430a86750aea 0xf9405480ef0492 0x36cc5108343023a) (w 0x21742888a490756 0x152c31888fb0c5e 0x21642c484a50b0a 0xb428c82c70c66)) (q (w 0x296c12d83d50b76 0x265422b845107d2 0x17a41f68af314a6 0x61c099457586b6) (w 0x6fc3dc87eb0c0a 0xd9c3a0876f0bf3 0x15d46e689910aa2 0x16142c48e8b094a))) (q (q (w 0x18bc319885d10b2 0x16ec28c8511058e 0x28841a183d5132a 0x292401683ab1b66) (w 0x11441f48a5b04b6 0x17a41f68af314a6 0x112c3b9457586b6 0x3aac35546158ede)) (q (w 0x33cc121461d86ce 0x7ec072890e8c97 0x16ec30e46779ade 0x1c4325461d932a) (w 0xe741c6888f001a 0x3bc22783cd1982 0xd6c2f480a9005a 0x3362325c57507da)))) (q (q (q (w 0x330401f891519e2 0x3bc3258113022e 0x15d41f6835b0152 0x91435286d88c97) (w 0x126433b82410c3a 0x2fcc52a811d0a22 0x231c33a80ef0c96 0x2a422783d1060a)) (q (w 0xb41f683ab1b66 0xd6c2f485751492 0x245463884968933 0xf9c1f2803f118e) (w 0x126422c8113022e 0x2a452480ef0c96 0xeac1ad85e91b66 0xfe2ba802d07da))) (q (q (w 0x3be38e844b0e41 0xb601f850b0059 0x288201fc5bb12dd 0x26721adc2d7065a) (w 0xbf21f6c24f02a6 0x1f6c1784499866e 0x15d61f383e5104e 0x1e7438a81a10f2d)) (q (w 0x68601687990f3e 0x1e041548e3f1251 0xb42dd88490e5e 0x3b643618b7a8bd3) (w 0x20ac41188271036 0x51409f8143103e 0x28841ff82f08c3b 0x28e21ffc3810436))))))) (q (q (q (q (q (q (w 0xc04601464b87ce 0x1aae17f88c68d4b 0x1772361c5bb12fd 0x242469b46c79bce) (w 0x1e1205ac121016a 0x15dc419475f9332 0x1e9e7af87808aef 0x1e7c3cb875f0ecd)) (q (w 0x378c595475f805a 0x1e7c3ce87150de2 0x20d243dc11d005a 0x22ce41887271eb2) (w 0x20ca45ac11d12c6 0x1e9c45a88b992c6 0x142c08e887b134e 0xf5451088ef0a1e))) (q (q (w 0x10623d3c45707d2 0xb6416b891d0212 0x350428781d2916b 0x1e9c09f814308f6) (w 0x18b20e9c457116a 0x5c31d88bf0d8a 0xc7c199863f0c86 0x1e9e59987988d8b)) (q (w 0x23666ed8b7711c5 0x79c3db490f823a 0x3d7c2c28f5b0a9a 0x24a63af811d0b76) (w 0x24a47ad854d1305 0x21646748f5f0b0a 0x1d7c4d382c70c66 0x4742dd80c301d2)))) (q (q (q (w 0x21642c48ce88ebf 0x12744d382c70c66 0x15a4010849b10f6 0x1d7c51681190786) (w 0xfa41ea85bb0a3a 0x1b24487456988d6 0x1d7e4e587b48d93 0x1b2443dc8450e5e)) (q (w 0x3a43d389a70aee 0x243e08e802d0186 0x10741c180550d89 0x14644878a2d0232) (w 0x15a61f483d50ad2 0x1b161e281091889 0x1e14487c29913f1 0x24a638a87970ece))) (q (q (w 0x7043bf8c890ed1 0x162429188408ed3 0x1da40a4849b093a 0x2174470885912b2) (w 0xb1c31786330c6a 0x16ec28e8929134e 0x1da6235811d005a 0x1ec2494c02d0f4d)) (q (w 0x47441f872b1396 0x1c9c4e587ac92a7 0x21ea4b7c11d1062 0x18cc42c896f1406) (w 0x24a44d3895312ce 0x30c07487690a32 0xd3c5e6841d0786 0x1b142b489dd09c6))))) (q (q (q (q (w 0xf7c1f483d51442 0x371a2b4c8b5023a 0x18cc42c858511d2 0x50c4138c1f12ce) (w 0x74c2b48145027e 0x115c1ea802d0b76 0xf4c64b8c5a83a7 0x311436280e901c6)) (q (w 0xb40e983810436 0x284c26941d388ae 0x5452a45698cea 0x2772362c00b0022) (w 0x272c3d2476989f6 0x26442a885f890f7 0x7046e683670246 0x12fc25285190c2a))) (q (q (w 0x280c2c485851d16 0x18bc319885d10b2 0x15a43b4899512ce 0x294c1ef83d50b76) (w 0x29644d3811d01de 0xd0c22b83e9005a 0x74c52486c51442 0x1da60a988908bf3)) (q (w 0x92425f88b583b6 0x143c2858c950a86 0x238c317854b11c2 0x296433a82a9155e) (w 0x238a4a9c0ef005a 0x1b542db854b0526 0x115c08e895309f6 0x16ec6ee85a692df)))) (q (q (q (w 0x25fc2728f2a92ff 0x25fe15485570ab2 0xff61cb83fd0c79 0x1322000c0011a05) (w 0x3e420080cb166a 0x1fac1fe80f70002 0xd9c3dc87410fc6 0x2c942da84e30526)) (q (w 0x12942a5897f0cea 0x280c2c485851d16 0x17b447d88590bce 0x18bc31886330d1a) (w 0x14a44b7899512ce 0x1b1451083430bf2 0x294c0778a5b134e 0x4740e98a591492))) (q (q (w 0xf5401685bb08ae 0x3a462141d387d2 0xa4c4a182a90f6e 0x3c6c36488b287fb) (w 0x205a200c11d05da 0x1004510881f1676 0x100646f83d50a22 0x21545108381142d)) (q (w 0x10022fcc3df11d2 0x2112200c4570a12 0xe0406180e90ebe 0x1e743978a170662) (w 0x4742fc84010aea 0x2d6c46f83df08ae 0x100601683e903a6 0x21645018511097d)))))) (q (q (q (q (q (w 0x26544b3863d8c66 0x9440e983d50a12 0xb452c83e914b6 0x2aba0e9c40114a6) (w 0x296c12883d50c7a 0x294c0168a5907d2 0x35e43c544018cea 0x134c392463d805a)) (q (w 0x1902269c82b1b8e 0x543eb87df1eb2 0x134c508800b0022 0x1d7e218842f07aa) (w 0xe0472e821b1421 0x2484128875f085e 0xf7c216857507d2 0x25be225880c8ebf))) (q (q (w 0x25fe4ca8eab09ca 0x260e2dd8e310f71 0x261e5f78a050ea9 0x260c4c389531329) (w 0x238c2ac85570ad2 0x108431888fb0b4e 0x18cc42c85890552 0x288421f80ef155e)) (q (w 0x292436288c70cea 0x294c12885bb07aa 0x18f41f489210ebe 0x14244ca456983a6) (w 0x3bc46385690802 0x29243628a21087e 0x74e0e9863d0ebe 0x2d6a200c96f0fd5)))) (q (q (q (w 0x11422b4c02d15ba 0x371c4b8463d83a6 0x1c946f689538552 0xbc423b847d1056) (w 0x1084216842b0862 0x74c51c85690c7a 0x10bc474892e92df 0x25be0e98a3912de)) (q (w 0x2c6a4c1c46517f5 0x1ee43a0802f805e 0x294c2ac8557132a 0x150a4c3c99506ce) (w 0x325430a84bf116a 0xb452c850f0a16 0x238447d85a712fe 0x18bc318854b1426))) (q (q (w 0x3bc1548aaf12e2 0x296412785bb182e 0x24bc33a8a53005a 0x25bc52481d30d8a) (w 0x261a45ac63d0842 0x18c447d85a70a12 0x47c55789711242 0x296412785bb08b2)) (q (w 0xaa42108a53005a 0x19d431e8c1101de 0x29240e986c5125e 0x115a0e9c8b512de) (w 0x18944d7463d8e6a 0x74c5338a6314e2 0x47c56b832a8e6b 0x27e245ac44d14f2))))) (q (q (q (q (w 0x2b2c3a7496f9286 0x106c5ad80c301d2 0x47408f837f0746 0xb422884570e6a) (w 0x298c5338a710c4a 0x152c4c1474f83a6 0xf6c47189d1119e 0x1c7437c82a9011a)) (q (w 0x93c226811d023e 0x261e22687f29307 0x1cd4175839b1af9 0x298c538862508a2) (w 0x1c7239ac1d314ce 0x11343f7878b10f6 0x30c0748b5b0006 0x2ae41cd811d0836))) (q (q (w 0x299c016845108ae 0x1be243dca7114c6 0x21ec178499987b6 0x18943a787351716) (w 0x74c5338a6314e2 0x1c9c662882c83a7 0x54c1e8882f111a 0xeac11688910106)) (q (w 0x16842728b768e6b 0x4742dd85a51d72 0x1d3e016811f16b6 0x1e5c38a8cc50f31) (w 0x150c0ed87350f1e 0x23ec42c874f0a96 0x18bc318863311c2 0x146c3388249058e)))) (q (q (q (w 0x74c2dd850d0a2e 0x2d6c227811d0842 0x360239ac02d023e 0x15c43dc12f0272) (w 0xe141e18a9106c2 0x145c338889f1626 0x14c088488d9cba 0xd346bf833f0d46)) (q (w 0x11645918e5d111a 0xdea088c1d30e6a 0x1e0c0a983ed0106 0x259c28b851b106a) (w 0x210c016879f049e 0x4460e981110a1a 0x146c47087690491 0x150c4b381db0c5e))) (q (q (w 0x231c23e8793191a 0x47c2278b5b1472 0x24721bdc671005a 0x2d6c55744c38986) (w 0x2236016811f0e6b 0x223422c83e90e69 0xaa450286d90c72 0x143460888410e5e)) (q (w 0x44441388491076 0x10840e984c3005a 0xa0435181128223 0x150c4b08d2308b2) (w 0x50c413837b0a1a 0x145c0a2847708fa 0x44421e8441118e 0x74a088c1d30986)))))))) (q (q (q (q (q (w 0x1da4417437b8a1a 0xaa454246a38f32 0x2cec405882d0e4e 0x152c2a181db0d46) (w 0x238447d88590b0a 0xb1c31786310c66 0x145c338851b0492 0xf540e985bb06f6)) (q (w 0xfa422b8b5b023a 0x1cd6016811108a2 0x21642c485171b49 0x143442189670c66) (w 0xf540e985bb0e6a 0x44422883e916b6 0x143440f4735805a 0x20ac3928cc50ed3))) (q (q (w 0x21024b0c8091036 0x1cbc4d5ccc50a1a 0x1cd440988491076 0x115c5ad811d03a6) (w 0xb4088845107d2 0x15c0298f4e8e6b 0xf0c10083610502 0x150c1a78219070a)) (q (w 0xb459285b50a82 0x145c33884c31442 0x26be28d845111d2 0x152c2c288b90f39) (w 0xb1c3198859135e 0x1cd428b851b0492 0x11441ea83e916b6 0x74c01685bb0222)))) (q (q (q (w 0x20e466288108223 0x6460c8854d1bb6 0x1c9c272849f0d85 0x25c41548b770e52) (w 0x55c24341918322 0x117431781c30cf6 0x210c41a89671b4a 0x211c414879f107a)) (q (w 0x143449085170322 0x4741d583550842 0x1b0e016811f16b6 0x145c459837b0d91) (w 0x2d6c361845107aa 0x74c016811d023e 0x10840c8437b8222 0x210c59d88348323))) (q (q (w 0x30440168b5b0322 0xf541f485170a1a 0x130c1bd845908ae 0x26aa0c8c11103a6) (w 0x47408f872f134e 0xb43ce881303a6 0xdee0c8883b1092 0x30444208b570e5d)) (q (w 0x20ec1bd84570a1a 0x130c0c888131092 0x269c4b0419183a6 0xb43c9811d023e) (w 0x944286861c86f7 0x115c1f484211242 0x1e4c28b837b08b2 0xb42dd8191104e))))) (q (q (q (q (w 0x1df20c8c11103a6 0xb43cc851b12c6 0x6ac099437b905e 0x12944c885510c0a) (w 0x1f243a888310ef2 0x280c74585890e4e 0x18c431988590b0a 0x20b20d5c5bb058e)) (q (w 0x6ae0d587051de2 0x2140ef84a1131d 0x239c0de822b090e 0x20cc71f800108ba) (w 0x20ec422870b0e5e 0x1e743b087d9104a 0x2174470867b0bce 0x18bc31981ab0f02))) (q (q (w 0x2d6c1bd851b058e 0x47428b83430a1a 0x115c1ea83e91442 0xb42dd88c7125e) (w 0x64408881d30986 0x55c04488e68003 0x16ec08f87010386 0x216016879308da)) (q (w 0x9440a98a2f0b11 0xfa428d89210eee 0x21422c845707aa 0x205c40f845d093e) (w 0x206c41185170a1a 0x44400088270f26 0xeac1aa802d0b76 0x2845fa400183a6)))) (q (q (q (w 0x446098887a8113 0x1c1438688990e05 0x20cc4b187808323 0x70e28981d28357) (w 0x20efc9631069 0x3bc446c40018386 0x22408841c39166 0xdee050837c8223)) (q (w 0x1e4c41589a712a5 0x189408f83ff0e4a 0x1084216842b0862 0xb45da845108b2) (w 0xdf600081d30986 0x10741e1810b06c1 0xd6c5088457082e 0xdf400081d30986))) (q (q (w 0x1174042876886b7 0x205c1d583551036 0x47426985f90a2e 0x9443af882308ae) (w 0x209c3c987011bda 0xfa41ad847708fa 0x130c016837d07aa 0x2a22000c00103a6)) (q (w 0x155c2d3850d005e 0x18c44b888fb0ab2 0x24bc402888d0552 0x1ef438f87bf1006) (w 0x16ec03d88dd0e8a 0x474210800103a6 0x47c490802d16b6 0x17c45108b2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136353871888479),(1,117660227911766),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,1053922586415644778),(13,8120942647),(14,11677712430),(18,68915671629080378624761991),(22,1499231),(23,1117012568852463711),(26,1139547609419415733),(31,4612208495364166615096),(48,130869245464505973024653331),(50,116560246309013),(61,14630510679),(62,465519862336850895076083253388),(63,1139547610224804000),(68,133605160050835),(90,5050921696969553917388897048010903),(92,8006855303626736599201),(94,14429659284),(95,65289927314005958895829145),(103,122407096840672632358789126),(104,9187573050425635963059),(119,981897978934190108),(122,69521684223032916551286918),(123,85837127803408787347546131),(125,14362820694),(130,626472924476817994559859818664),(131,8965959893569615552647),(136,623996742166738281110864740486),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,124804368777350),(153,14905419600110310195234),(154,873791246241448070),(155,873793445264703622),(156,873797843311214726),(163,1026919682631073959),(165,76171477315281164491440278),(172,10846928735012546469894),(173,10847144912192706764806),(180,574474002033400409435051335854),(181,1035923583082487942),(182,55012618834602977764950150),(194,626468388938756412872705859722),(196,17780452892580513592883336991614500898),(200,5111746645577449487840628588347416),(207,1053937981860438154),(208,623994323983057626085183971382),(213,74961887102073227461460023),(225,5111766455643270452667483605631001),(228,9298276039460415529135),(233,136353267908703),(234,16107577518),(235,1026941675749605570),(236,131953543487656),(238,11585118260682304167978),(239,76170812696494128755040303),(242,11437247068317056942099),(246,4464621029226829242393),(247,11289920815357093109778),(256,837769598330101906),(257,1089971177462849682),(258,599232499111769452597506064552),(263,1819518574713471015),(265,9335151500564874297500),(266,126034796609696959604080660),(269,16309330130),(270,623997044361407791257462661287),(281,465521978879489530049099808910),(292,133604085973038),(302,1135041812513890484),(312,1116992773615460380),(314,7505387856700126030729720984199195),(334,427889797047304217),(338,122113314242282404788322333),(348,5132048865247069985325532231336082),(349,38689869460746878073749542),(356,1544798451580813394),(366,1769969634775760962),(379,1094477526137757862),(382,8929210537655118815371),(385,932356187030143111),(391,977398780709625990),(392,1035941177416278150),(393,120410416005259),(394,1035945575865442438),(395,94909974701381909530165295),(401,75264561522083467676434626),(405,41875550224950349915062725488417693783),(407,1035947225669755014),(408,129207314784410),(413,73148720008353628869181578),(414,1053955576194228362),(415,1053962173263995018),(416,1053962173398212746),(427,1094502817254269082),(431,62126165450790),(433,76472675234545006568734776),(445,1026938926433665171),(452,981902380739747986),(453,1089988771796639890),(454,1089990970819895442),(457,921139219441970303187357696050),(460,13651113095330943262770),(467,9298262516566905512115),(468,8966144558749073981575),(470,2810231495336859317013297242256051576523972700),(471,69521315270132644193656966),(472,1049465171377447046),(473,8929206034605582499975),(475,623996738809016472448807985239),(496,9187505488733838868674),(497,8412692696941886718105),(501,9187568539678377894089),(502,4464575988829824344086),(510,76170407183412221899677725),(511,73450324183883489157415106),(512,1053962173397418079),(529,16617236436732647192282259395556032518),(532,8634067138824709456011),(537,9335079443522806939842),(539,1139540462795194525),(545,9335079443521531822237),(548,34760233285634986286137366),(553,127008090284167),(559,194620672491619),(560,1441254145809973373),(561,194621209395299),(563,1666466566462398514),(564,16242229475),(565,16242262243),(568,36271648864090106494255138),(576,9187505489833484738763),(587,5111781311830805514644884144185504),(588,8929210537655454359691),(595,9335169527061702738093),(596,891425031574052344718624047174),(603,1117024664621465800),(604,74962256289209064458076328),(605,1080992019110232232),(606,1117020816129196200),(607,1035947774887903327),(609,118211393118303),(610,517286689427102108695301729244003095109658),(617,623996742129903307318109077560),(618,9335174031210683580598),(620,130305953980587),(623,8670992143371883397274),(632,2515288693821595256373964144181282),(633,307042983687456028022492430370),(640,42041886231448482895675260791904452743),(641,1135039063399415980),(642,1080994218401956012),(643,1135037413930541228),(656,626472622208523642104868159695),(669,1026919682966642856),(686,36272091640008665385680948),(687,13724936101522781667380),(688,1135011022027235484),(691,9335147007963584700620),(692,136353938137145),(695,1117027414004367540),(696,37783396502000237560561704),(697,9298262528113656627335),(698,977399330868134008),(699,5111781311528204922165328196862008),(717,1121530463204606105),(727,113262180835386),(734,28992077918),(741,14351864145614343323654),(742,75263602093181567148843068),(743,14499438098204019736582),(744,14315123789751604543522),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,15436898511),(749,833265998635532440),(750,75264635363109006095352008),(751,232760536037143348928926007322),(752,3547451),(753,599232498668646706283597455382),(754,14499591230488700059682),(755,3449113),(756,76171477256705780220887135),(757,3547417),(758,3416349),(759,3547421),(760,14794739135668052885538),(761,3187043),(762,11142315362309506523183),(763,284756435538809092576119111686),(765,96218006110347),(768,576517381179170823),(769,911200342659703532201523945580),(770,1824012830304206914),(771,120960977576075),(774,576512432504389670),(776,3547439),(777,11326751249810657181730),(778,981897980142149678),(779,80273610948675),(780,1035947775424774239),(781,2842935),(784,3547447),(785,1139547611231649980),(786,1026942225773822146),(787,62478827583202574600462077227852234808),(789,14020088512500852293692),(790,1035908187906162790),(796,3547457),(797,1089951383434608754),(798,9150575971789333758152),(799,1080944184179867760),(800,702641815480746012),(801,1116972981198831736),(802,113643491624267574021652505),(803,1878064824006098994),(804,1058466323519676623),(805,16711868611),(808,60147527928094857838059594),(809,3514703),(811,2810223328227543359258143069186178574481145951),(812,842270998598467723),(814,34760417753075723381891146),(816,3514711),(818,2842945),(819,133605831188693),(822,3514715),(824,15705358563),(825,1859759),(826,1135026966690234463),(827,8966085996559346000006),(829,3383655),(830,35063091988392191935791142),(831,3449191),(832,972895730502123655),(836,136355885326525),(837,1099011915244781735),(838,3383659),(839,981897980947456058),(840,35063092006408789468790858),(841,2974043),(845,571997214891525551191091675330),(846,38689869460746878073782314),(847,175930249535544),(849,767595368392434643754484645935),(850,1121523315305472201),(851,544997684567400504),(852,238052656480285),(853,76472970801336635897733314),(854,9335151508814030282946),(855,24897773610),(856,38689574254271261716135983),(858,599229175598796675348692066443),(862,4125806661722910743014263376384913609589063714),(863,767588415002580724163533004850),(866,119860593451103),(867,5111783787408652626005326196048072),(868,5111766455640724644349429594914872),(869,122408203798455938494070850),(870,14497194187),(872,41875712504042078660114793304267882552),(873,8486331036855090684078),(874,1139544862318362829),(875,576519580135317533),(877,175929444196377),(878,101167352135815),(879,837771247731761298),(880,28186771550),(881,28455207006),(882,38689869442725882091987023),(883,133605831123122),(886,684627416971264024),(904,16617195862012337906097594810025304070),(924,819735405792378934),(925,837749804301860922),(926,75264044977220606118871194),(927,9003105606939157643476),(929,927821796849270862),(931,963869287847886934),(933,981864992377716826),(935,4237653414276379987429340501605237314638569564),(937,1026919683100868776),(939,2941275),(941,9335174031210079281335),(945,1310813),(946,1135006073687965820),(950,100616052613262),(979,131955221250102),(995,23287824478),(1061,1094495120471548102),(1062,196819561537603),(1063,196819561537571),(1064,1445712661903589414),(1065,1364621477110136854),(1066,626472622208501129054197973186),(1067,102816283074587),(1068,3449209),(1069,102815075901590),(1070,3383599),(1071,7158178974346951868550),(1072,27717009502),(1073,4722911482202540408888),(1074,316949223900487379383126261798),(1075,3383611),(1076,28186771512),(1077,576527280542253112),(1078,3481959),(1079,38689094629935189449990173),(1080,626472622208528150651492434114),(1081,4722789854223926640666),(1082,4464634545523806421080),(1083,2629935),(1084,2072733),(1086,100615380738099),(1087,103366642720795),(1088,1094478076094898346),(1089,28723642462),(1090,1080949679992578107),(1091,166033168457775),(1092,166033436925999),(1093,8965991420966902775942),(1094,11807033188400776339485),(1095,118209782169742),(1096,1396182408629731366),(1097,1441222257891827768),(1098,104575551798932480008347677),(1099,13577380165530571079721),(1100,37783396483988588098945080),(1101,1103514963975757970),(1102,139104596893867),(1103,76171292771274837966119063),(1104,9298001285247925452954),(1105,1139547611231568050),(1106,13490192537),(1107,14429659278),(1108,113811198836890),(1109,963850593868234838),(1110,38690090848697360352739384),(1111,3481935),(1112,3449143),(1113,623994928298123245589791178808),(1114,5111761502069134511116055357415511),(1115,3383643),(1117,3121499),(1118,1135026967227105375),(1119,1134987379708313724),(1120,247613398103490327562007412770),(1121,118761685926041),(1122,1139536063070732441),(1123,1139536064882999490),(1124,7969961822627082592394),(1125,9335174027911947329752),(1126,1139528363737342043),(1127,74961887246206008931639383),(1128,16980336800),(1129,3481903),(1130,21542330406),(1131,139103590367388),(1133,981902378725531702),(1134,125908712865887),(1135,14765744323),(1136,3383607),(1137,544999332492312632),(1138,508936997818277910),(1140,16980418780),(1141,3449175),(1142,3383639),(1143,9335169527061703000269),(1144,576517383460937775),(1145,29058523174),(1146,23018725414),(1147,1117010367546572857),(1148,1053962723153674387),(1149,3416445),(1150,1094498968694874259),(1151,113812004143243),(1152,1747451636638908482),(1153,16980418748),(1154,87971467567251),(1155,12550611091),(1156,1139547611231617208),(1157,136904500068509),(1158,133606032556210),(1159,481917598876016666),(1160,120409073827982),(1161,986407080079843475),(1162,7932924192900087103622),(1163,102814740168794),(1164,96217603424395),(1165,102816082477195),(1166,14430003350),(1167,139104597270716),(1168,121506236194840),(1169,113811198787734),(1170,2580791),(1171,1139547611231699122),(1172,131955220537398),(1173,3416411),(1174,2842967),(1175,1139536064547455170),(1176,9335174030109896622264),(1177,136353804197974),(1178,1139547611231748312),(1179,1544791853705510950),(1180,252231818856939542),(1181,1441222253462618141),(1182,990912328639307915),(1183,8486484121853924925523),(1184,8929260079443331440723),(1185,138548934582331),(1186,8590704700),(1187,70377133555741),(1188,1035930179346415677),(1189,1089973374874959933),(1190,1135002774078464046),(1191,1135035759427665981),(1192,13208413754460270542886),(1194,16711983288),(1195,102816686727315),(1196,3481969),(1197,113811735707783),(1198,11585037196439035699226),(1199,94905289007684416478355482),(1201,463922992180027439),(1202,3449203),(1203,21475614776),(1204,3383667),(1205,8929291605748087439565),(1206,101716705263788),(1207,9297861633519315705882),(1208,563013731270230072),(1209,8486484158686758821927),(1210,14056981996249688064074),(1211,981902378188660782),(1212,103366643761203),(1213,103366642786347),(1214,102816753819802),(1215,72544183235002223406456927),(1216,576493741612089370),(1217,337600488052819259393511660517567937306679),(1218,34760565381055563587575855),(1219,1135020364117303383),(1220,4722848418613416312911),(1221,247613398103490317664657686534),(1222,2089335797133173826439968242941962),(1223,2170465435547780508135207559380998),(1225,3416435),(1226,1080983771161690207),(1227,70372771094570),(1228,7600743172038122463310),(1229,427872204525608982),(1230,427872754617073686),(1231,486447588594638895),(1232,2580783),(1233,21475860539),(1234,576529479565541405),(1235,136349642858551),(1236,4722636731286638903322),(1238,9150639005139001606187),(1240,120960977617083),(1241,11437445227251558113302),(1242,10335928343),(1243,108202661326189092844003375),(1244,113810192121991),(1245,31435871654542306642878486),(1247,175930451370039),(1248,113643749955255696299327544),(1249,139104597278781),(1250,76473745654671820283650242),(1251,8929061901822569136274),(1252,18136064262251954405949466),(1254,136352528539703),(1255,1117027414004408500),(1256,3505151620222382448662),(1257,139102986346675),(1258,138554572284028),(1260,3481963),(1261,139104060407989),(1263,11585073225236054728730),(1264,7584071740),(1265,9297942706013082640430),(1266,3416427),(1267,139104060145781),(1268,8633923006042299809964),(1269,1540348726613663766),(1270,120409074057386),(1271,9298140916629865332891),(1272,1080944184179867727),(1273,14698438810),(1274,13873054995715153657912),(1275,38689869402176441069002778),(1276,481918149437284378),(1277,9298248997517256466510),(1278,103367400792108542938767439),(1279,8633918497494601515146),(1280,827016490278240978391689519178),(1281,113643491664804369251631160),(1282,14020088508102268911676),(1283,16711983319),(1285,118211393167510),(1286,1745107),(1287,614090803668837632080811384919),(1290,8412710711340798935190),(1291,129207314825421),(1292,113813010833543),(1293,972895728220422279),(1295,120411020484811),(1296,1026940026482163906),(1297,1089990971021189321),(1298,1802397),(1299,1121521666105114818),(1300,118207634554904),(1301,136351858401432),(1302,120410617782426),(1304,1026942225236975816),(1306,930969599781064652067789275161),(1307,833265998702715032),(1308,14497276099),(1309,175930450829353),(1310,337600321879096815632385695340086009200735),(1311,136903694680169),(1312,1089970077414260850),(1314,8486326530506415587462),(1315,16711868576),(1316,125908712800351),(1317,21270183513565901537836806884918157372),(1318,9335151511563212128460),(1319,108211921663782136048042022),(1320,247615514018881117781284241414),(1321,1117012568180719711),(1322,8043708237934213775455),(1323,9298280542513307254996),(1324,981897980679020598),(1325,981897978665754648),(1326,8539496120686536751460354921783334),(1327,131956025802831),(1328,1094477526070509718),(1329,119861130412127),(1330,42041703724427696156305433852374433964),(1331,125908444364895),(1333,837768498281513018),(1334,1094477526070542490),(1335,9335169527061367455961),(1336,117661570195551),(1337,68916926165320422544441439),(1338,1053959974374162527),(1339,963883581632667694),(1340,1080981572138434655),(1341,96218006077575),(1342,11843327642267988451354),(1343,981902376712265752),(1344,927827293534535741),(1345,972895730904776839),(1347,1121530462131003561),(1348,1080983771698561119),(1349,1103503417425625244),(1350,13872496542763753201720),(1351,601705055234623060131726942342),(1353,1094495120471548054),(1354,10738647067),(1355,119861331779735),(1356,563009333223710776),(1357,58639839069354977142194310),(1358,1121530462063894697),(1359,136905573990569),(1360,1094498968359362743),(1361,4612231017210527285304),(1362,4722789871818260496410),(1363,20268277807),(1364,247615514129579598823825883142),(1365,136903627784342),(1366,70730278001252019864174786),(1367,175930249510941),(1368,8389378077),(1369,120409141239986),(1370,13356005721448725102666),(1371,1053958323832209555),(1372,1026940025743884441),(1373,175930451370009),(1374,4612231016111955312734),(1375,32342381650910976496230442),(1376,134702725243050),(1378,287236849347507371761057022026),(1379,1099011914909311159),(1380,120407261945998),(1383,1035943925054292115),(1384,27918336094),(1385,25569525854),(1386,4722929496601989464156),(1388,72544183289043224811126926),(1389,111834825621627465345155122),(1390,1769625),(1391,576529478961291311),(1392,4722789853673566847002),(1393,4722789852024635015190),(1394,1121515067961442473),(1395,118761685926023),(1396,16617114724944771795730637837180223498),(1397,10336018582),(1398,1802329),(1399,69521204589670402503540930),(1400,75264635363109006095343816),(1401,16711909591),(1402,623996742240588306150480822446),(1403,8486331036855090659496),(1404,1117010369157464159),(1405,15906570445),(1407,13208413754460270772294),(1408,116010826260627),(1410,5111781311830436381587432015020166),(1411,1121530463808970968),(1412,1139547611231781084),(1413,124806851911818),(1414,623997044361407791257462669479),(1415,9150458859502760444038),(1416,238052857839672),(1417,9298276039463033012434),(1418,75264118741673954950840514),(1419,1058466323049701515),(1420,69521167687175055829696706),(1421,309519165997517728723721584674),(1422,139104597410005),(1423,1310809),(1424,12765845008632473411666),(1426,9335151509363786055874),(1427,1040450275608510671),(1430,2454431560583041301546289728946210),(1431,73148646126798443791212718),(1432,576529478088876088),(1435,8590704696),(1436,68723436568618),(1438,69290938346567771454956415572857290778),(1439,68626344792006845190309010120823250970),(1440,981886983818403975),(1442,16711909589),(1443,1040449725516931207),(1444,1121529912375042229),(1445,9187568541327712297144),(1446,2170475350252355925755882562535503),(1448,136904768422005),(1450,70375052902456),(1451,4612194984015528943645),(1452,599233709255209296722970951818),(1453,136351656902713),(1454,1058448728716075162),(1455,599233709292125307270466224332),(1456,284758853980834210783664201807),(1457,9335169527061367455956),(1458,103366642786331),(1459,21476352128),(1460,3039579),(1461,131956832059494),(1462,114852675792886373922201692),(1463,118761684885575),(1464,8929206035155875692742),(1465,1504250109599760391),(1466,1139544311555596466),(1467,1135039057962598461),(1470,1040432131183132807),(1472,76473524199153047258488986),(1473,139102919475402),(1474,8929066404872709161106),(1476,8929215044004330766538),(1477,1090000317138518221),(1478,118209849516192),(1479,8929264583050610270409),(1480,8389378107),(1481,1657454963591094376),(1482,1094498968963309715),(1483,63144820480378256494269480944104079394),(1484,1769629),(1485,175930450862109),(1486,136905574121529),(1487,96218006102151),(1488,1040450275608289415),(1489,76171514204269013838307544),(1490,623997044361412295409798979800),(1491,9298280542513911234761),(1492,1139547610493149365),(1493,1139547609687875765),(1494,8929070911221921120426),(1495,1090000867967975594),(1496,842273746773524627),(1497,4722888963654916227154),(1498,16980336856),(1499,120410281820243),(1500,626472924476854024459007885506),(1501,1135041812513849533),(1502,1121523865061089449),(1503,1121523315305275561),(1504,97318457401512),(1505,139104597278893),(1506,1769565),(1507,5111783787408652626005325860470984),(1508,1062978719843696715),(1509,118759605084310),(1510,130306826453197),(1511,626472924476817990714052501698),(1512,120409141239978),(1513,1094478076094898330),(1514,12322906978081263181894),(1515,1121529911972421813),(1516,1139544862318100653),(1517,73450729886136926427529384),(1518,873792346357121158),(1519,9187577545778120958135),(1520,1089991520709894349),(1521,9335174029561080512725),(1522,1139544861915447469),(1523,995408229805039670),(1524,8929206035155875651785),(1526,1026942225639629000),(1527,2535600816102142132265419658395682),(1528,9150548930945954291766),(1529,1094493471136735379),(1531,120407261913235),(1532,1094477525197996179),(1533,134156727894067),(1535,1089990971155439762),(1536,1040450275608486035),(1537,1121523315305423046),(1538,1058448728715903115),(1539,626472622208523650349258932396),(1540,12618090910408166268950),(1541,12618090910408166268998),(1542,1026919682631098536),(1543,4612231017210124402744),(1544,1026942224498704541),(1545,120408805474451),(1546,27808651550416138681237526),(1547,1026939475719635101),(1548,1639378441600868396),(1549,120410617757883),(1550,102816485294234),(1551,9150404814659709632569),(1552,133605831155925),(1553,981904030141407378),(1555,10537353358),(1556,12550643854),(1557,27506309415048039130251290),(1558,842273196279382070),(1559,1094478076094660755),(1560,139102986313901),(1561,1121529913046163637),(1562,103366643761299),(1563,29058523178),(1564,76472970792326687394119834),(1565,20268245039),(1567,1630433364417462314),(1568,35063091988392191936053318),(1570,8412701705241055789210),(1571,463922992112853017),(1572,3837386685927263756335),(1573,463924642386993199),(1574,986406528444915883),(1575,1135011021960085660),(1576,1135011021960126620),(1577,34760122461037210118594582),(1578,6899906535768877908119),(1580,873796744135131270),(1581,8966135548799832473746),(1582,114852675792886373519163437),(1583,569518312461489744622654816406),(1584,8486470663288824971398),(1586,1094498968963571890),(1588,8929066404873044705419),(1590,76171477315281164759916679),(1592,118210050654355),(1593,100615448510488),(1594,69823878766432928203858114),(1595,9187505490931452477597),(1596,599232499111764944048062873734),(1597,131953878229050),(1598,4722929494952654897212),(1599,4722929494952654897181),(1600,13651113095330943262802),(1601,111829918476942290041921591),(1602,8080624277618901082254),(1603,927821796849270897),(1604,11437499272096421175334),(1605,103366643761291),(1607,576493740806717478),(1608,128107534688406),(1609,11585037196439035723823),(1610,1974499),(1612,9187577545776375971992),(1613,134706416558269),(1615,1053944579064422543),(1616,76473745654669620723523789),(1618,76171182126821597655203935),(1619,120410684416142),(1620,1139547611231699154),(1621,139102919409821),(1622,100615448510550),(1623,56522964092030820783693846),(1626,963870386017198219),(1627,824243403734728790),(1628,873799495061913738),(1630,427889797047402521),(1631,166037463359530),(1633,2039961),(1634,4612194984015260221469),(1635,9335169527061367193780),(1636,1139531665762648237),(1637,824256600088977543),(1638,9298276039463032791218),(1639,10268885134),(1640,64986662719836433367130265),(1641,1253469),(1642,14698094739),(1643,986399381686542483),(1645,102816753819818),(1646,15533261962349013303352),(1647,76473487157030168680571050),(1648,995415378779332754),(1649,75264635254997872939532440),(1650,9335106460720444039306),(1651,136355548954703),(1652,136355549659256),(1653,118209245298823),(1654,833262149740863630),(1655,1080977170065604742),(1659,1099011912761753775),(1660,70375052894237),(1661,968389380350853254),(1662,131955221282874),(1663,8043618174189144522890),(1664,127005807747126),(1666,9003105611335123452051),(1667,1121521666239250592),(1668,599227965676834873488524402834),(1669,8634062630277010899082),(1670,968374534997622918),(1671,968374537145409671),(1672,950362337122140307),(1673,136903627686038),(1675,73146948904731627220058258),(1676,62266837853094002950226054),(1677,113259899133976),(1678,1139547609419391129),(1679,1139547611231781052),(1680,8486321992267675230262),(1681,9335151511563211866284),(1682,1139513522210095274),(1683,131951596527640),(1684,842270998598467727),(1685,131957099675727),(1686,131951864963100),(1687,131955221037084),(1688,119860592779354),(1689,131956026753114),(1691,1135028616763613340),(1692,76473745663680668939780263),(1693,7464236253309627766300575099322402),(1694,76473745663672971553325268),(1695,1121528814205739184),(1697,1121521664561250461),(1698,1139547610761887925),(1699,2810159),(1700,12765628834750780792858),(1701,990912328639144093),(1702,4908912642396202648349303235002568),(1705,75264229494205887253414082),(1706,247613398103490327562007363609),(1707,74959009283906837427200087),(1708,7158165463545855164550),(1709,8633778846318163615771),(1710,9298280542513307353304),(1711,986394982230483078),(1712,1103483076057931942),(1713,6752183951195412414550),(1714,986403780873633931),(1715,70428415467721786926940354),(1716,1094503367748239538),(1717,8929061902373466046630),(1718,139104060121269),(1719,968376736503939206),(1720,1121514518809747640),(1721,58639839069350577686372486),(1722,14698152093),(1723,8412710713540292042946),(1725,1657391190910009447),(1726,8634067138824709456076),(1727,128657693171867),(1728,9298276039463032750258),(1729,73146875099735434166681735),(1730,563013731270197277),(1732,13208386729564038815782),(1733,8043618171440029876359),(1734,34760565381073157921366095),(1736,74055635513298410416554126),(1737,9298194954321929101383),(1738,599232500292500697545736077446),(1739,101167351849095),(1740,15385147569556775731260),(1741,100616052646035),(1742,75264635363083714307678375),(1743,873798944500670602),(1744,126457662546022),(1745,136353267253361),(1747,100616052621465),(1749,7158165463547801387146),(1750,9150675058121249792105),(1751,76473745663669121114865820),(1752,1116991675178483832),(1753,13087727702),(1754,9298249001915302977622),(1755,13355924648408021327914),(1756,103366643605651),(1757,138554572243023),(1759,623996742166819330510323900585),(1760,13651113095330339184727),(1761,8412710712440646025373),(1762,73450729886136926427553966),(1764,76171477310752275358351477),(1765,39216972464638635146480076288618102922),(1766,133054732320881),(1767,133057014775922),(1768,138552290541681),(1769,124806650757288),(1770,8412557571359201657000),(1771,76473745663672971553079447),(1772,1135041812513841332),(1773,9298249016208954138736),(1775,1121521666306441410),(1777,9150675031733708955702),(1778,15705333935),(1780,113643749955257346237980728),(1781,133605830647955),(1782,1099011914909573335),(1783,1094495120471548039),(1784,68915671624569631903293594),(1785,1094477526137757831),(1787,103367622207080622914215958),(1789,9298262511619103187123),(1790,842270998262898835),(1791,1878064824006230066),(1792,2332742055024220950795652145274959),(1793,968376736571383955),(1794,69823878640316744065187990),(1795,4612231017210527318076),(1796,14020498343915904991292),(1798,9298280542513306992820),(1800,11437499272096421175318),(1801,1121521114201645228),(1802,117659489140822),(1803,76472970648196653763477643),(1804,1094495120404078731),(1805,576493741410738214),(1806,12618662935181008764995),(1807,66801232157985880803647639),(1808,547235694022723810027881373847),(1809,113809654939672),(1810,38689869460740830558609487),(1811,927840490828922958),(1812,8486430115490425069607),(1813,842270997188968495),(1814,284758551638698843234070356047),(1815,9335156015712460841136),(1817,1139547610829095128),(1818,8633913996085943459883),(1819,1035926881885814886),(1821,2170472873464402218495466168180754),(1822,4722830405312002252842),(1823,9150620988537844391975),(1825,8966144560948835467414),(1826,16980312221),(1827,233104854622302),(1828,8966176069101918019757),(1830,87971266158727),(1831,7158165463547801428106),(1832,16711983320),(1833,11142887389289425362991),(1834,11807051246225632747576),(1835,16644964481),(1837,111829881547431942942285874),(1838,138555110088899),(1839,9187406391946964574286),(1840,1099011913835569335),(1841,124806113878154),(1842,1646745),(1843,6863017558368784269427),(1844,8043708243427744768027),(1845,106665245892765),(1846,132504976441422),(1847,1914089222441812010),(1848,8965959893568541810823),(1849,1121530463808970936),(1850,136905573728409),(1851,4612194984015730294826),(1852,238052656504888),(1853,113811198754843),(1854,626472924366146514227314466984),(1855,549957784193497929607120731413282958934050),(1856,8966135553199758000274),(1857,117661569523798),(1858,1360119526213394470),(1859,950361788171845811),(1860,1139544311555612853),(1862,7261894975046331502267729349238854),(1863,103916131229862),(1864,29059162171),(1865,1117027414004433076),(1866,1950159254032744495),(1867,1121528813870317752),(1868,73450287285873046319087750),(1869,117659489149014),(1870,1135043456009175101),(1871,11142950439684209049647),(1872,9335147005211651268781),(1873,9335174031210683146397),(1874,11843233084270147420234),(1875,8634098644228005576842),(1876,126456924520550),(1877,8855491110951476633678),(1878,1117005969499996217),(1880,1080962878159519856),(1882,9187573055923462537397),(1883,8929070911221921120299),(1885,9150639005135377129515),(1886,73450656238788712510881960),(1887,1094498966950027442),(1889,8855491099955487432747),(1890,968389381894357081),(1891,138554572914812),(1892,8670956114573656211590),(1893,8855473044873370263623),(1894,1139547609419407541),(1895,70730204160227577399689351),(1896,9298240005716868702286),(1897,8929075414271926919334),(1898,7707939643711617773674649356976188),(1901,9298212957725321977899),(1903,1040450275608486038),(1905,69520577260745462375579798),(1906,38690238436166247341867100),(1907,8043618171440365453447),(1909,940906973449409311594649436220),(1910,8523269561548874596490),(1911,1094495120403906699),(1913,8043618171440365453455),(1914,8043618173639455850642),(1916,8523364136590689697926),(1917,21475762232),(1918,233653402034223),(1919,131955758317654),(1920,131955221004312),(1921,134156727894211),(1922,1414228693312036890),(1923,284758551601751309691830812694),(1924,1117010368755138712),(1925,9297861642867312123931),(1926,118209849516210),(1927,6937153602757642903437406078885910),(1928,1824019978203594818),(1929,11142968456277848973359),(1930,8486484144393913065499),(1931,9298212923639857995875),(1932,8855121769051915493463),(1934,1094495670428688586),(1935,594280737700078172957720911960),(1937,73450729886136376067539078),(1938,76171477315283363783172235),(1939,8855473103705027756171),(1940,69521167570066619963170950),(1942,623996742166607659126263726214),(1944,626471110608410154864590667915),(1945,73148683042805687247913099),(1947,842258351731556380),(1948,1080966725309087856),(1949,986406528176316550),(1950,968374536943911051),(1952,1116995522328051832),(1953,6937183316948720518830955654995990),(1954,61481460120781403362351713924120502322),(1955,175930451370025),(1956,8966153571994233585811),(1957,599229175598801197092744413318),(1959,5132029044302060292531397067882630),(1960,8892366572059559641222),(1961,118761685926071),(1962,129361814882706616266219546),(1963,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14346ab85171e3d 0x4400a87bf0fb6 0x21600081d30016 0xaa44e88bfb09a5) (w 0x20ac392808d07b6 0x11f43fc88270f26 0x2ed4042862508ee 0x47c5ad8921005e)) (q (w 0xb42288459023a 0x23dc44c402f8002 0x144c54486190ffa 0xf540e9850d0a2e) (w 0x1ec401802d005e 0x144c53240858002 0xe8c2da82b10a1a 0x231c46683f905d6))) (q (q (w 0xc3df8085117a 0xb403d88dd0fea 0x216017800103a6 0x397461086250c79) (w 0x19c4042802f0002 0xd6e0e985130a2e 0x3a42bb86c91479 0xfe45ad839b0836)) (q (w 0xb408e811f089e 0x441d6437d87aa 0x2ae45fb84210016 0x2f841be8f0908ae) (w 0x145c289851b06b6 0xbc00081d30a1a 0x1434526435b810a 0xfe417586490746)))) (q (q (q (w 0xd6c2178457023e 0x214017800103a6 0xdf604a89b886b7 0x47c28b8bf701ea) (w 0x2141ad82ef07f2 0x600081d3005e 0x316a017c5170ce1 0x258c30a408581d2)) (q (w 0x1fbc225881081eb 0xb9405383a883a7 0xb7c088835b85d2 0x32bc347411187ca) (w 0x185404181090dae 0x144428c83d10802 0xb452c85bb060a 0x4740778a6307ca))) (q (q (w 0x296428780f48747 0x55c11540f5805a 0x157c07b820b0b96 0x24042d986bb0526) (w 0xf742a584e31e22 0x1f8c50185831af6 0x25643f287b90e82 0xda447085ed10b2)) (q (w 0x18c4319863506ce 0x26544b3849f0c5e 0xd6c52a803101ea 0x29642dd85290112) (w 0x3bc53183e5005a 0x14543f540f78b3a 0x2bfc714845d0c2a 0x18bc1b3867b12a2))))) (q (q (q (q (w 0xbcc07a899512ce 0x12fc07b8b7103a6 0x108408e8d370746 0x3994228845914b6) (w 0x298c52983e50ad2 0x3de00082e7005a 0x1eb21d1c96312ed 0x102c0ed8f150522)) (q (w 0x1e54405882f11ca 0x82c46043a9805a 0x160c1b483dd09d2 0x127c5018d7b1336) (w 0x1d9c3b587330eea 0x2164016877d0ef6 0xb1c31a89590c66 0xa8c30043ad8b76))) (q (q (w 0x181448081330b96 0xda406383dd09d2 0x1e642058a030d4e 0x1e443c787970e2a) (w 0xeb41f687870e6e 0x216431788b7005a 0xda62dd82c70c66 0x1e743c08e3f1339)) (q (w 0xea41b483ad805a 0xc4024862f116e 0x5bc09a831f058e 0x4741b584b906c2) (w 0x42408684211242 0x11641e5835b0106 0xdec5118a0b08a2 0xb7c2dd83e505fe)))) (q (q (q (w 0x145c28682e905ca 0x2d6c07b851b0a26 0xc601680011cca 0x236c1adc3a30c31) (w 0x146c7328b5b0062 0x401680f70a2e 0x20fc62987b08063 0xda64f1877e81ef)) (q (w 0x3a0a1bdc3671bb5 0x20121d1ca79116a 0x113438e43a9930e 0x366431843ed8e3e) (w 0x11343f7440b94f2 0x11343d2444b9002 0x136c547446d8006 0x2c4c18280e70ce2))) (q (q (w 0x37bc4258111142a 0xb9c172802d0702 0x3612088c3e505d2 0x128608e871d13f6) (w 0x15341b489631061 0x25344b1872686d3 0x4741b489710552 0x1c546f18d8486d3)) (q (w 0xda225cc11d005a 0x25c21b4c50f0a16 0xda469782a906f6 0xb45ad84a10972) (w 0x77c3c14369823a 0xb43cf850f0a16 0x2d6c1b487f31b76 0x11440888421005a)))))) (q (q (q (q (q (w 0xc473283e5176a 0x142c0d541118002 0x339c016879d0a1e 0x39945ad81110fe2) (w 0x8aa088c02d0002 0x6ae016878b1c52 0x1e340efc9630ff5 0x150c0ed81ab089a)) (q (w 0x143c2858c9514ee 0x77c53b41ab805a 0x144428a88cf1252 0x152c0d58a790746) (w 0x2be40168b5b12e2 0x223431788e10552 0x77e08e83ed0752 0x1e2c3f089830655))) (q (q (w 0x6ac53c8a0306ce 0x11441ea88e30a96 0x39945ad81df0842 0xaa457c802d0002) (w 0x18cc42c862f11c2 0x4441f683a9111a 0xf545e241df823a 0x77c2258c0f0c56)) (q (w 0xaa4446863111f6 0x47328b5b0752 0x4441f68af9005a 0x27d40d541df823a) (w 0x18bc31988e110b2 0x1fea195c5bb058e 0x29341b4c511119e 0x21642c28a030a96)))) (q (q (q (w 0x16ec53c89670c66 0xdee57c802d16b6 0xdec284832b16bd 0x77c2178bb507aa) (w 0xb9c172811115f2 0x47328b5b0062 0xcac57c4111805a 0x280c1b48a7483bf)) (q (w 0x21640ef8a79140a 0x18c4319844b11f6 0xea41fe8aaf181e 0x10bc2188af907da) (w 0x115c1ea83e50842 0x39945ad811108b2 0xc400082df005a 0xf2c70f84508223))) (q (q (w 0xbfc1f280311416 0xf9422c80010222 0x145c08841df8002 0x1c7c0f687268657) (w 0x7b608e82a916ee 0xda641a83b71085 0x32bc3db437b900a 0x211c3c1808d18a6)) (q (w 0xb43cf88050e62 0xaa450243a3823a 0x21646d68644876f 0x18cc2a68db51bb6) (w 0x16ec0f682c312e2 0xdec016811f16b6 0x47c1b4437b823e 0xff6351877c86d3))))) (q (q (q (q (w 0xff2250ca0f0ff9 0x152c502854303b6 0x19c4016874f03da 0x7b41b4880483db) (w 0x47c210842f1242 0x1fec65e879483db 0x76c1fe8a030322 0x16142a58543149a)) (q (w 0xb940f6845107aa 0x238433880310002 0x216431888fb0c5e 0xb45ad82c70c66) (w 0x144c28d84a10b76 0x47c088850d0a2e 0x2341d6419183be 0x2d6c401879d0e16))) (q (q (w 0xdec49041ed805a 0x22ca1b4c11f0842 0xda422883d51406 0x2164286811d0c4e) (w 0xb45ad82c70c66 0x146c0f681910b76 0x77c08f81110a2e 0xdee2908bb486d3)) (q (w 0x146c0f6819106d2 0xc408f850d0a2e 0x4420c8c1df0222 0x15c54741ed8a1a) (w 0x104420781150226 0x115c338842f1626 0xb9c01685131cca 0xc40c881110002)))) (q (q (q (w 0x70c2f4432b8656 0xf54218892116b6 0x145c28d845908ae 0x6440888031005a) (w 0xc20c8c32b03da 0x7b40ef811106f6 0x39940c840318656 0x25fa000c0010062)) (q (w 0x298c1f38b070a22 0x177464a85428063 0x2a7c13582170062 0x23ec2a585a70b2e) (w 0x108469b863112e2 0x9341f38af30586 0x19d452c8a630552 0x16ec52480ef14b6))) (q (q (w 0x408f811d005a 0x212c51c8c748063 0x29e463f8a748223 0x144408883ed0752) (w 0x44608e85bb0a16 0x19c470c8bd118b5 0x4ec7648135057a 0x164c547856504d6)) (q (w 0x28546b38d710212 0x37bc0448a39162a 0x47c08e802d0702 0x10b42158e510222) (w 0x25c20c8c421089e 0x16642c982450a96 0x14547148a768387 0x1e2c3f08ed5053a))))))) (q (q (q (q (q (q (w 0xb1431c86d906ce 0xaa40e184b114f2 0x29c41f683a905e2 0x248472881110322) (w 0x1084227842d0856 0x47c08e802d0b76 0x64603c80b28223 0x1f842ae808d049a)) (q (w 0xd9c3dc878b0df2 0x179c2d385a3084e 0x1394318863311f6 0x144453c8a75058a) (w 0x47c01685bb0a16 0x70e08e83ed0552 0x30c074895f08d9 0x38ac00141df805a))) (q (q (w 0x35520f6c02d0b76 0x1e2c04680b300f2 0x7b422687b90e82 0xfc213847309d6) (w 0x6ac2a5853d12e2 0x18bc4708a77005a 0x143c16286330bce 0x16ec08e83ed0552)) (q (w 0x1e34226878a807f 0x113437d4079805a 0xfc62241ab8df2 0x299c2878a7703be) (w 0x2abc317886707aa 0x1e408f81ab049a 0x64201fc11d07da 0x1ee43f0855d011a)))) (q (q (q (w 0x28142d1842706ce 0x16ec01f8a7909ca 0x23ec15483d50a52 0x2abc31985e70c62) (w 0x1e408f81ab049a 0xa7201fc11d07da 0x29dc001844d1c52 0x29d4198851501d2)) (q (w 0x70c03c81ab007e 0xf5451383f30686 0x237c2288a670752 0xb4018811115e6) (w 0x4294811f0af2 0x23ec5b687288063 0x25c431882a916ee 0xfe08e85bb058e))) (q (q (w 0x1e5c38a8b570f31 0xb401f824d0f1e 0x47c4908421023a 0x1e7c62388348223) (w 0x1774124854b0222 0x143428b85130a36 0x47469b8031005a 0x113c728811f1242)) (q (w 0x331454441118002 0x93428987fd0a1a 0x1fd453f88bd0e3e 0x1ec0888af311b6) (w 0x408f811d005a 0x130c1ff41118062 0x150a0c8c42b085a 0x70e2cb8a9f0bb6))))) (q (q (q (q (w 0x1c543cc82a90b99 0xfc122824d0f2e 0xa7201fc11d005a 0x20d43c181df82a6) (w 0x152c01f879f100a 0x143428b86710386 0x108422789210322 0x146c289811f005a)) (q (w 0xfe01880010222 0x51409f826b12a9 0x1c544af87848323 0x257c37941ed8f2e) (w 0x7b404687050dd2 0xb443388ed077a 0x11820f6c11f023a 0x4742dd81ed0c5e))) (q (q (w 0x1c340ef883483db 0xdac17981ed0f3e 0x105c00183610a2e 0x120406180e90216) (w 0xf541f982490e7a 0xfc579845111be 0xc408885130a36 0xb4000811f0322)) (q (w 0x12c426885048063 0x9ac2d988c70282 0x164c64c81c30d8a 0x10f42178909153e) (w 0xb408f8191089e 0x87c301403f8ac6 0x3a431a8daf12b2 0x93453c841d0586)))) (q (q (q (w 0x138c27d834f0526 0x29c403c81ab144e 0x1144584862314c6 0x4742dd803f15e6) (w 0xb4000811f0322 0x1a942ec403f8062 0x113c0e182db118e 0x158c016811f0322)) (q (w 0x44601f80310002 0x77e39f8513005d 0xbc6d78219124d 0x144c46f873d01d2) (w 0x114431183ef03be 0x158c01f811115e6 0x401681910062 0x2dc2018c11f023a))) (q (q (w 0x1174242839d05e6 0x25fc5d284bf162a 0x19d40e986c50802 0x29245318ba3093a) (w 0x144428485dc807f 0x19ec47d85a7007e 0x25c431786310a96 0x19d469b82a9155e)) (q (w 0x292422784210b76 0x2964126811d01de 0xfe08f8921005a 0x285434781091ae5) (w 0x32041cc836b03ce 0x1b1452484010a3a 0x18bc4b484bf14c6 0xb452c824d12ce)))))) (q (q (q (q (q (w 0x1a3a077c11f1242 0x32240ed81830512 0x18540a9822b037a 0x217447080ef0a2a) (w 0x16b407a89670c5e 0xc6425f85930a96 0x231c5b88b8f060e 0x93401f843d0872)) (q (w 0x1b1452c8a6303a6 0x2484227802d1492 0xd9c76a403f823e 0x23ec6e885bb0552) (w 0x1e9c07b89670c62 0x3be08e8d2f005a 0x3ba07acbbb1931 0x14746b987a7049a))) (q (q (w 0x324404180a70212 0x28e43128ba7095a 0x6445d189210842 0xfc217842b01ea) (w 0x3be016811f089e 0x9345d3840b0585 0x1e453a86250552 0x3bc53883ed0752)) (q (w 0x113c210811d0b76 0x64401f842f1242 0x33f2077c02d023e 0x266c2f181db0516) (w 0x1e9a088c02d0f4e 0x42428a8111049a 0x2e9c2568c910106 0x2e8c4908a390c4a)))) (q (q (q (w 0x10bc21580f50322 0x3bc016811f089e 0x53c14e40ef807e 0x1d043f487e11636) (w 0x23ec1b385a70f72 0x29e42a985550c62 0x2e9c25689710586 0x112c31282a9049a)) (q (w 0x29c41f683a900f2 0x16ec0c88ba301de 0x113c210811d005a 0xfc217811f1242) (w 0x1e9201fc0310002 0xc226808d18a6 0x2ada03cc079005a 0xe2c0388ca71a52))) (q (q (w 0x2e2c03c80e90836 0x6ac22583ef144e 0x299c5318a7107da 0x401f8af308a2) (w 0xfe018811f023a 0x214416340798a1a 0x1c9c389845d02a6 0x3be2dd87290e5a)) (q (w 0x24bc03c85170d8d 0xfc01884c307d6 0x408f8191089e 0x258c30c4079805a) (w 0x93428d85170ee2 0xfc016807911b6 0x1e603d811f1242 0x189450582ff1c41))))) (q (q (q (q (w 0x1e4227803f0986 0xb4000811f0322 0x178c27287ae8223 0x329404685230746) (w 0x42c32b8cd70006 0x3d41b0805700a6 0x2f1c18c8111093a 0xb1c31a89591746)) (q (w 0x143428b81a1049a 0x10ac01681910a26 0x15e42278079085e 0x2484018811d0002) (w 0x16ec01f851b023e 0x1edc22e8ab48007 0x3dc3d787ad0f66 0x266c2f181db0516))) (q (q (w 0xd7420981190106 0x18bc3468003063e 0x68412680ef058e 0x127428685170a36) (w 0x6442898ba301ea 0x42bc802d0b76 0x113c01f8031023a 0x10ac217811f1242)) (q (w 0xedc3db400380f2 0x1e638b87af0f62 0x93428d851706b5 0x47c53f802d11b6) (w 0x40018af3007e 0x6442408b8881df 0x2bcc01f811f005a 0x4001845107de)))) (q (q (q (w 0x2a22001c0ef0062 0x1fd4531850d16ae 0x31dc45e871f00f6 0x23743df87fd00fe) (w 0x116422b83e700f6 0x29ca018c0010006 0xfcc1f3845714ce 0xfe000800308b2)) (q (w 0x115c01681910c49 0xc22c83f707e6 0x195a03dc0310002 0x143428b89f3010a) (w 0x2c16c8011002a 0xf9c016807b05b6 0xc22b842f08b2 0xb6018803f0002))) (q (q (w 0x11641f3851314c5 0x601680010006 0xb40008513007d 0xe08f84548003) (w 0xb640f87d305e1 0xb6c16c801518b5 0x384449289de8063 0x17142df8842807f)) (q (w 0x1fcc6a4881480f7 0x3c2c40a4085907a 0x2142e182c281df 0x18a4433866d0c5e) (w 0x3bac40640f584f6 0x4461268f0081ef 0x53e011801f07a1 0x6862df85c11081)))))))) (q (q (q (q (q (q (q (w 0x223c1e8814f0621 0x2d6c59841ab8152 0x22dc47d84c483a7 0x3d4449862f0c62) (w 0x1be4608825b1cd2 0xf9414d85c30fe2 0x1f9c3f183e707d2 0x421087eb0fe6)) (q (w 0x77e00087c681eb 0x406682a10bbd 0xa6c07b41ed864a 0xa760538c5884f7) (w 0x143c00e818d10e5 0x1fcc2e1829b0fd6 0x2e6428480011cd2 0x16f412786a885ff))) (q (q (w 0x225433289a28657 0xd6e0008adf0e52 0xdac1ad8adf1019 0x74210850b15de) (w 0x170c0008d370a1e 0xc944a185de86b7 0x20f440a80ef1db6 0x7417f842106b6)) (q (w 0x2e64000826f0a1e 0x3c1459e42ff8a12 0xd760008b9086b7 0x177a1b4c36b1311) (w 0xda4577437b864a 0x38f21d4c7f30747 0x219c1ad43ad8002 0x2ef21adc62f0c62)))) (q (q (q (w 0x86c34d43bd8966 0xff60008a4a87db 0x34dc0d58ee70621 0x1a7a0d5c0a907a2) (w 0x41ad4311849e 0x51423b8d8086b7 0x39446a9859287ff 0x242a200c43b087e)) (q (w 0x3b0c0f6440b9ca2 0x7b613788370e56 0x1772209cb990355 0x22ec6a444179ca2) (w 0x44304427940a 0x164c24785408897 0x144441e444d8796 0x14640b444619312))) (q (q (w 0xd7476341698b32 0x1ec42442ff85fe 0xd6c2728d5a88db 0xa6c5ad8e551532) (w 0x74285849703da 0x113c1f484210a32 0x144407a83e70b86 0x3d6000826f05fe)) (q (w 0x18c447d850b04f5 0x1bf4390825b155e 0x108428880f51026 0x3d617f83e907ce) (w 0x206c1fe850b103d 0x86c288836b0536 0x3d46e188090fce 0x3d617f85c30842))))) (q (q (q (q (w 0x9bc62f80a903a5 0xe1477a41d38002 0x170c13781d3152e 0xbfc22783e707d2) (w 0x142440f41d381ea 0x96c4c488ad1036 0x209c40b870106d6 0x370c40487e70436)) (q (w 0x10842e180f503a6 0xbfc1f483e707aa 0xc9455a40f58002 0x18cc66e8b3e83a7) (w 0x171c12d82c30c5e 0x1cc440a84211286 0x2124386800101de 0xf541f383e91b86))) (q (q (w 0x3d607a882b05fe 0xa6412d818d1351 0x39a438e86f90fd6 0x225439441ed8fe2) (w 0x316a13dc0011312 0xbfe04483cd0152 0x4568892b04f5 0x1c8436b880c84f7)) (q (w 0xbfc1b5835b84f6 0x7b4210850b0ce2 0x1104137850f003a 0x231c732800101ea) (w 0x3d4137844111ae 0x467c871c83db 0xdac1ad801c88e7 0xd6e00083ed0a32)))) (q (q (q (w 0xbfc1b5827b14bd 0x9bc239835b0ce2 0x10e421e842103da 0x1fc20f6c0f50882) (w 0xa641bd427b8b8e 0x1cbc41d89ad019a 0xbfe000826f0b8e 0xbfa1adc5c71025)) (q (w 0x395c22084210a1e 0x3d40f6827b06b6 0xdee5ad82c683db 0xf3462d80690a91) (w 0x3bec44282c280d3 0x42de863916b6 0x1cbc746872a8587 0xdac20388951e2a))) (q (q (w 0x2a41e883cd05e6 0x19fc2848e650586 0x16f4370892b0c72 0x10e446b82f115a2) (w 0x14441378421087a 0xb0e00080f503da 0x7b416185091cad 0xb0c22080f48587)) (q (w 0x11ce2848a5e8587 0x7b60f682c30fc6 0x70a161c0ab0d01 0x1fc05a8543046a) (w 0x231c2568c910ce2 0x158c2c98e511212 0x125e07a81ed091f 0x135413584d11ad9)))))) (q (q (q (q (q (w 0x324403f80b50152 0x164c72888c7016b 0x125c4848563153e 0x19c20f6c0f503da) (w 0x231a034c06907da 0xda440d449787ca 0x125a10dc7e70436 0x3d4137836991ae)) (q (w 0x3d607a844103da 0xc20f6c64b1cb9 0xeac13780f51b66 0x1286000894481eb) (w 0x12e62e185c71091 0x1e943d7850b0745 0x2bd21d1c4b90842 0x128225fcac703f6))) (q (q (w 0x262441644c38972 0x2f9c1158e2902a6 0xa2c0ed842116b6 0x24ac31084070186) (w 0xa4c2108ad10b7a 0x143c12484bf0002 0x142c577867106d6 0x34dc07a83a30986)) (q (w 0x116408f84470972 0xe8c64a86668747 0x24ac54a84068747 0x2c4c44f836b15a2) (w 0xe84227850b0ce2 0x425c84210746 0x2c4c22d81d28747 0xff4367836b0d1a)))) (q (q (q (w 0x1c5c3d882a900f2 0x12e43d287af0f6e 0x45ad8b5480f3 0x3a72262c4b90987) (w 0x13140008be70036 0x2e8433b8f2c898b 0x1e422384c517e6 0x2df2268c42101ea)) (q (w 0x13140fd8ef90152 0x3d403c8519088e 0xe8c268844f0842 0x134e5ad8b3689a3) (w 0x14740e480010972 0x7260e484be89b7 0xe8c03c84d109b5 0x1fca268c42101ea))) (q (q (w 0xaa421344db9502 0x3cdc45f80170e86 0x53c06180e51e72 0x26448388a70226) (w 0x3b52213c3e9023e 0x1342275c00115a6 0xe8c07a8079084e 0x124c57740798842)) (q (w 0xe7433383df0796 0x1e1203ccd3700f2 0x407a84130036 0x34dc2278aef070a) (w 0xcac3c243a38a22 0xe1477944138002 0x2a408b8c5f0226 0x3d43db87170826))))) (q (q (q (q (w 0x109e1ce8b188827 0x3d43da83a30825 0xe8e03c85110972 0x3c8a209c00109a5) (w 0x2a4249ca611436 0x104e08f841309a3 0x104a269c0c31549 0xe8c22785150972)) (q (w 0x2c3a209c0790a22 0x2a479281171ce2 0x31c422c83e9098a 0x144421383a3088e) (w 0x1e62098d3700f2 0x109c0e4832b0f1d 0x12e469b850b0ce2 0x204c07a87a9102a))) (q (q (w 0x72600080790e42 0x23ec00084b915a1 0xaa421081c901ee 0x11cc03c88150e42) (w 0x11b203cc0790fc6 0x91455741c98342 0x1b3c2d2854b0b2e 0x101433788b70c72)) (q (w 0x1c5c19285c30552 0x1ea43d287af0f6e 0x134c450432b8002 0xf9c08f81c30a7a) (w 0x43388c3306d6 0xea61d4883c8747 0x2c541f383a308b1 0x20544a387208747)))) (q (q (q (w 0x124a1d1c0010746 0xe8c0fd88a10212 0xdac195850f1866 0x11642858671162a) (w 0x1e421080f507ce 0x2f5441e43a39a6e 0xbcc45785c30fe6 0x42420383d10cd6)) (q (w 0x70c29e88a10186 0x30cc1b583e7023e 0x170c40a44138002 0x11b4268841288db) (w 0x1084195850f0746 0xdac338845901ea 0x34dc1f3850b162a 0x136c4b8432b80f2))) (q (q (w 0x25c41b38b768747 0x12442cc82450746 0xe8e22683cb0a96 0x1be43c5824d1989) (w 0xf2e38e87eb0fda 0x22dc20283251a55 0x415482c50c5e 0x9347528efa8827)) (q (w 0x1c5439586e9064a 0x42e184130e52 0x3b1c1d183cb06d6 0x2a433b8d628747) (w 0x33f41d183cb8756 0xf9c08f808908a6 0xe8e15482c48113 0xcac07a84210111))))))) (q (q (q (q (q (q (w 0x11b463f408980f2 0x2054390880d101e 0x22619584210112 0x104e00085c315a1) (w 0x104c42185c90751 0x228406184071256 0xdac1f3800119fa 0x105c29e8565162a)) (q (w 0x2246998b1507ce 0x1e469b80f50842 0x1e41f384590656 0x265a195c5090113) (w 0xeb439343a98552 0xea62e183a90e2a 0x1b6a0d5c4d10355 0x1e7c386815311aa))) (q (q (w 0x6ac1d488351086 0x6ae69b8249023e 0x6aa1d4c5c31349 0x14e427085150306) (w 0x11641a8832b082e 0x109c1c28a31088e 0x39440448511162a 0x1e669b807907ce)) (q (w 0xa2c0fa81930ea5 0xdac3284089851a 0x6ae00083cd07a2 0xcae0b380ab14c1) (w 0x2f4c02280db0259 0x370c5cc44139102 0x108425c80790436 0x11ce1f38b98889b)))) (q (q (q (w 0x184a248c44d00f2 0x16940f784a30352 0x152c103858315aa 0x76c02f85431b02) (w 0x1b044588891045e 0x1b84127815311f6 0x12fc3c78ad110c2 0x1084409850f0ee6)) (q (w 0x1d2440386670a52 0x11b440587a9102a 0x19c424884730002 0x17e03c80f50a16) (w 0x74c2d088970ae1 0x22dc4ac89d90d9e 0xff420282a70cd6 0x74e00084e5064a))) (q (q (w 0x10ec21f8dc307d9 0x1ed40e9836b03df 0x1e943d787b70f62 0x12e423f84210f56) (w 0xa2c4958b20840f 0x4275829315a2 0x101c42b8b96854f 0x218449588fb0c5e)) (q (w 0x206441d883715a2 0x11844c487cd0eaa 0x12e4210853f054e 0x209a153c00106d6) (w 0x74e40d881f03a6 0x43f8801b0f15 0x11dc15381ee87fb 0x6fc43b837a83df))))) (q (q (q (q (w 0x3fc090828d0306 0x7425c84590206 0x74c0008dc30a32 0x11fc21083fd08c2) (w 0x7bc589836b0972 0x1a2420940ff8876 0x7bc07f832b158e 0x36e06d813081ff)) (q (w 0x1e402f80ff040d 0xc140b440ff81ea 0x394429c8c11095a 0x10fc1f3840107da) (w 0x2b9c44541698876 0x37406d41d38a92 0x384c0b0823c81b7 0x5a407f40dd83f6))) (q (q (w 0x3fe02f8d3300f2 0x3da0b4c0d719d5 0x4210829315a6 0x1ea440a81c91cd6) (w 0x17c03c80f5089a 0x26245b7835883df 0x2752103c001064a 0x66409642a78b86)) (q (w 0xa4c4f780888803 0x23ec2a580f7153a 0xf9c6088ad11dca 0x20343338421087e) (w 0x205402f880f0b82 0x1ea407f86711012 0x1e40f780f50922 0x17c07f851d0002)))) (q (q (q (w 0x2aea07bc51500bf 0x48443086f30c5e 0x370c00087b508b2 0x1ed42df87ab00f2) (w 0x6a07fc0f50f6e 0x142402f41ef8002 0x400d87a68827 0x1b8c00dc8d31d3e)) (q (w 0x29720e4c0010392 0x18cc77d443f849e 0x72400e444d887e 0x17c07b84130a22) (w 0x36c58241c98002 0x370c6088bf30586 0x7ec28883ff097e 0x17c03c843b0392))) (q (q (w 0x102a02fc0f701fe 0x17e03c805f07ce 0x1e641781530f31 0x123c3da85c71311) (w 0xdac3d787a90842 0x125c21e843900d2 0x10fc43440698f56 0x142463d40f7893e)) (q (w 0x1a407a80ff8f4a 0x1a607a87a500be 0x86a0e4c001166d 0x86e40488270b8e) (w 0x81e37188af040d 0x231c73289a7166d 0x402f84210436 0x704041885287ff)))))) (q (q (q (q (q (w 0x20ec71f83250356 0x6ae73289a70b8e 0x741fe83ff06b6 0x142c10d8497118e) (w 0x402f84210a1e 0x1e5c2e3820687ff 0x125c1ff878f0f3a 0xff402f84210436)) (q (w 0x76c71543ff8002 0x20dc072840b91ca 0x102a209c705002e 0x262440786fd122e) (w 0x7473284530826 0xc141e880830a32 0xdea205ce570002 0xe14205437b9cca))) (q (q (w 0x231c24b83ed06d6 0x10e421e84210436 0x17c03483ff07fa 0x19bc31c837a8817) (w 0x125c1f6836b080a 0x1e4c3cb8325118e 0x10f4210840b0f1e 0x395c1fe805f0872)) (q (w 0x35ca1bdc00107fe 0x2b9c0e9868901ca 0x297a0e9ca150a82 0x74c1b58d2b1312) (w 0x19c472b843d0a3a 0x17c210821b092e 0xdec1fe83ff00d2 0x1e2c714844c80d3)))) (q (q (q (w 0x3ab43f687e9093e 0x3da0e9ce570fe2 0x205c4138c1f02a6 0xb40a2813f0286) (w 0x3de21c843d118e 0xd9c10dc887105d 0x269c163862f10ba 0x400e8e571cca)) (q (w 0x740e98e5701ee 0x1a428885090a2a 0x14243d3800100be 0x4103406980d2) (w 0x74e0008aa481ef 0x412103c3e7091d 0x81c03441059ba6 0x2a7c05a437b80be))) (q (q (w 0xf9c46389090b26 0xdec26a84770ac6 0x3da034c05f00d2 0x1e943d787b50b8e) (w 0x1ea402f842106d2 0x2d602f844101ea 0x2f4c44082c317b9 0x11f434488c7092e)) (q (w 0xc7207bc8fd158e 0x231c24b8305091a 0x17c07b84770ce2 0x220205ac0b500d2) (w 0x2d21bdcbd3008a 0xf2a05ac0f501fe 0x231c24b8bf30586 0x2d402f80f708ee))))) (q (q (q (q (w 0x17c10380b580d2 0xda45ef88c681ef 0x1a407a87ab0ac6 0x29aa07fc05f016a) (w 0x110c1f08a9d1692 0x1eac2b184451d46 0x1a407a80f701fe 0x374a07bc05f016a)) (q (w 0xdec15682b101ba 0xe143ad832b0262 0x8fa06ec5631cc2 0x384c48480ff952e) (w 0x398406e86711d42 0x3762b1875b03f6 0x3da103c5150ce1 0x17c03480b501ba))) (q (q (w 0x218c0418ec480d3 0x27342e3800115c6 0x54550873905aa 0x15240ed800b0022) (w 0xb6c16c85410a96 0x7b42a085630fb6 0x1a416d82d90f46 0x109c6a6406981ea)) (q (w 0xee205ac06915de 0x420440dd8002 0x3de000840681eb 0xefa0f6c0010809) (w 0x41e042d58002 0xda600083ba8657 0xd621dcc0010819 0x455843598002)))) (q (q (q (w 0xefe0008aa28777 0x2af21e0c00115c5 0x42de43cb8002 0xffe00086e087db) (w 0x220a202c00115a1 0x437144078002 0x102e0008ac48813 0x72206c00115c1)) (q (w 0x4500401d8002 0x10ee00086be8827 0x225221fc00110dd 0x415d44438002) (w 0x11160008bb28577 0x2b52226c00110e9 0x470344538002 0x11ce00085de88c3))) (q (q (w 0x39da248c0011c8d 0x435844938002 0x12fe000869c8947 0x23c2262c0010c19) (w 0x443944d18002 0x13ae00089e089a7 0x1b42282c00113ed 0x477245218002)) (q (w 0x14fe0008f0e8a73 0x3d0a2a8c00113d5 0x41b145538002 0xd8e06183b88003) (w 0x155617a832506b1 0x27e205ac6250169 0x1cb43d9894b019a 0xd9427984c88aaf))))))))) (q (q (q (q (q (q (q (q (w 0xd641518483029a 0x22bc4ec82bf0382 0x19bc33586390c22 0x155c14680c31a92) (w 0x5f452081a3035a 0x88464d85a90a4e 0x24c42c98325048a 0x113c25888110e5a)) (q (w 0x1084463842f0882 0x14343f7875d0a3e 0x142c41885091072 0x211c03f850f0efe) (w 0x120e41187d70b86 0x38ea2abc1871319 0xafc0df81c104a6 0xdd432a86390c22))) (q (q (w 0xbd41928c2b06b2 0x704129855686eb 0x18e430882bf037e 0xd6406380cb0caa) (w 0x26c4408832506ea 0x47439682b7165e 0xa4c0d9870905ea 0xf541f783f71002)) (q (w 0x11445798d450b6e 0x1fbc3ea88210a4a 0x20c428488390a1a 0x1fc287877f0a16) (w 0x208c3eb85c3108e 0x271429340c78906 0x3284513437588a2 0x120c063845106ea)))) (q (q (q (w 0x208c3eb85c3108e 0xb6e16d8f02818f 0x2c242b184fb05e2 0x9344dd448391d2) (w 0xb522abc08d0a4b 0x32542a045598cc2 0x15a62e188048abf 0xd3c2b8c0e90839)) (q (w 0x289c135817d0a4e 0x164410b86df0322 0x170c3cf457787ee 0x16ee2e1870c8b43) (w 0x3722dec5c31069 0x170c6c945cd926e 0x16842de81530b9a 0x15dc2ca849d0ad2))) (q (q (w 0x15de28683e707aa 0x198c2f0811d062d 0x364c3db845701ba 0x2b1c2b485c3107a) (w 0x142428782490aee 0x76c038850b0a1a 0xdac64a85430e7e 0xf9c1ea82db0abe)) (q (w 0x151a2afc3f30906 0x170c41540ff81fe 0x15de2e187de8a8f 0x267a2e6c8af06b1) (w 0x23d416a45d9864a 0x324a2eec08d02a6 0x3722efc8891342 0x23ac06180ef176e))))) (q (q (q (q (w 0x6fc4a1860b13f2 0x178e41e8edb0f6e 0x37cc6118d5f1141 0x178c55082f71bf6) (w 0x364c2ee879f1e92 0x15a433883d50b86 0x16ec22b811d0b7a 0x143c1248577144e)) (q (w 0xfdc1f3850b0a1a 0x159423e83f30906 0x926284855f0b1e 0x1142241c5c30fe5) (w 0x9260638b450492 0x149604682f50a49 0x16642afca370a4d 0x120c2d08525093a))) (q (q (w 0x3bc3db45258b76 0x21633685c3010a 0x170c41e83170f6d 0x2a840ed80850c52) (w 0x14947a483891d02 0x7422c8421023e 0x1cfc2b285690b7a 0x2bec06382490cce)) (q (w 0x142c287866705e2 0x31c2868509192a 0x9242bb85471822 0x3be2e6866a810b) (w 0x34da18bc5c31079 0x21612480851732 0x17742f18dc50b41 0xf542e1801d0b7a)))) (q (q (q (w 0x149c2de848305ea 0x143c39f858b0b1e 0x15a42868509192a 0x30441fb85bb0a16) (w 0xd4406383ef07e6 0x151c2bb8085144e 0x143402f40858492 0x31c1248577010a)) (q (w 0x5f4283852680bf 0xc5418e40858276 0x141e05480a5062b 0x14963db896f1079) (w 0x14922d0c0230639 0x46406180e90b86 0x3bbc18a45258b42 0x141c2928f51025e))) (q (q (w 0x214732826b172a 0x3254285850f003a 0x16642b2850d0a12 0x18941f984b10b26) (w 0x15dc2a3805f0862 0x1cfa02fc249018e 0x158c21c842f192a 0x164c25888c68a4b)) (q (w 0xb6c29283e71ca2 0x92402f85258ac6 0xbd42ee4249818e 0x179e5a584508b77) (w 0x165a2f4c367107d 0x126a2f6c25f1ac2 0xc3e2578bbf061e 0x73a2fcc0ab1505)))))) (q (q (q (q (q (w 0x18060cc80ed18aa 0x37c2301cc910975 0x2b3c630460b81be 0x5d4238460d800e) (w 0x184e0728c0488e3 0x103230ac8fb0809 0xa4c250440d831a 0x62e380008c33)) (q (w 0x342230ec11d10b5 0x7e46fe46279be6 0x58c0fc812a8c53 0x1072315c241047e) (w 0x3cc474082bd0206 0x18c65e981fb0ce2 0xaf421782b90851 0x98c11f42b9823a))) (q (q (w 0x18f628a8d0a8c6b 0x191632f88af0aa9 0x19261b085131afd 0x29c07086270481) (w 0x314409d816c8c4f 0x2f3c484416d989e 0xdcc0e9464b9bae 0x195e0df801c8ca3)) (q (w 0x132233ac3730771 0x117441d467b8d26 0x3ec5d587468d03 0x1a3e22e8b4c8d1b) (w 0x15dc48546938f9e 0xa9a34ec5470972 0x363423646a38a1a 0x14241918835107a)))) (q (q (q (w 0x14a42a385770a16 0x15a41ea82a700be 0x1a8c24184b907ce 0x1a9659789b08647) (w 0x7432e85e308da 0xf5402f85290a1e 0xc7c241869d07de 0x364c41a83f317da)) (q (w 0x15dc51383230a16 0xf9c2b482a70a8e 0xa9c28486a30972 0x329c1c543238b86) (w 0x1a1c0b985e48bc7 0xcaa0b9c48b0952 0x30c4da44a99a8e 0x24ac47580f70656))) (q (q (w 0x3572326c64d0c9e 0x17c19185290a8e 0x11b2343c4b9054e 0x114421086251c02) (w 0xc5c22e8687093a 0x142c2848ba70b7a 0x15dc2b486a30906 0xa9c02f85290a8e)) (q (w 0x114218bc3230972 0x11b6286850b016a 0xc5c5d385470aee 0x12e4191805f0a52) (w 0x123c5b8405f854e 0x395c228842f0a26 0x1144355805f1472 0x17c2868e571ca2))))) (q (q (q (q (w 0x145c5f142a79472 0xa9c2868e5700be 0x143472b42a787ce 0x1ed2153c2a7062f) (w 0x171c42243238b8e 0x123e2e4883e8907 0x17243ff8373101d 0x165c10f8eb08973)) (q (w 0x151e543889d1a46 0x151c2a586af0a61 0xb441b882f08ba 0x10e40c184b90b92) (w 0x7402f8451087a 0x34f424745478a36 0x10e433885470ad3 0xa9c18b850d08a2))) (q (q (w 0x11ca2a3c51700be 0x203c39587b10532 0x3343d844738b92 0x1724239880f0e56) (w 0x151e289854688e7 0xdc01e83b106c1 0x6e46e58517000a 0x165c2f385990b52)) (q (w 0x24242288441087a 0x6e401c804e806f 0xac414685970b52 0x151c15381d5006e) (w 0x14342288441087a 0x144c28d805f062e 0xf62e48eb0806f 0x15de2e48ae50059)))) (q (q (q (w 0x16f66418b690885 0x10e401b85770079 0x114402f8317087a 0x17c18b80350a1a) (w 0x740a98938806f 0x164c256882f0a36 0x97c3838799011a 0x91418b856d04ce)) (q (w 0xb415387ff006e 0x11442e48439087a 0x26ca133c50d00be 0x146c331801d0c42) (w 0x123c41784b90656 0x24d404682f30602 0x6043cc8707063a 0x99c758826304d2))) (q (q (w 0xa9c2e487ff005a 0x114421e8439062e 0xdc122805f0a1a 0x9a608f826a84cf) (w 0xa640ed82890f61 0x259415f85370526 0x172433786690c72 0x1ec4158828c8603)) (q (w 0xc0407b84430186 0x1cfc24784b908ba 0x203c21c8421054e 0x144c41b84410e56) (w 0x144c33885c900be 0xc5c2c984ad105e 0x99c01b82450a8e 0x10e421e85c9005a))))))) (q (q (q (q (q (q (w 0x15de286805f08a2 0x11743d883010885 0x20dc41780391c2e 0x6e42898517009e) (w 0x12e4134851b03aa 0x158c2d485ad091e 0x1724407872b0aee 0x99c0a0813b0286)) (q (w 0x10f42208037048a 0x17c22884590842 0x14342a38317054e 0xdc5da805e806f) (w 0x99e1f98e56806f 0x20ea134c0370a1a 0x171c6d843018b8e 0x10bc4748a26862f))) (q (q (w 0xb5c196850d1cae 0x150a196c05f006e 0x15c401782b713a6 0x188c35680fd09fe) (w 0xbc422b8bb90ac6 0x107446f88e91712 0xa9c72b842f07de 0xcb402f8269006e)) (q (w 0x171c321402f8a1a 0xb62e4802c865b 0x47439580cd121d 0x1e6227fc8370f62) (w 0x14dc0a981db0a02 0x196c43689930916 0xcbc60580270cbe 0xdcc41783d505e6)))) (q (q (q (w 0x23422445018ffe 0x27fc0c281db0f32 0x15c08580531e9e 0x117427f850106c2) (w 0x20dc00e8d3d091e 0x144c417851b0ce2 0x1ffc40787070a2e 0xb8421e807f0b92)) (q (w 0xfbc1fb802d05da 0xa9c02f850d1cae 0xbc134803707aa 0x94c0c384f2830b) (w 0x276415f84cf04ae 0x14c435b86b30c72 0x20dc1b9845d0d22 0x1d644078707105e))) (q (q (w 0x152c14985c90ffe 0xd3c1a685b10b6e 0x34f4016848f0686 0x395c33883ef07ee) (w 0x146c2868513003a 0xdc153805f0b3a 0x61418f802f04d2 0x4742e3872e805f)) (q (w 0x17243d84037819a 0x95e2e4872a830b 0xba134c5c9101d 0x1724383402f8a2e) (w 0x13fe2e487fe854f 0x13ca280c66d1a91 0x289c18045478696 0x289c13d45778f9e))))) (q (q (q (q (w 0x120a343c02f0f76 0x1f2c51340c7818e 0xcb2348c5c71066 0xcb60058011002a) (w 0x1e7234ecc951841 0x1a8e2e3870b011a 0x2d84353c50b0d21 0x1a1c1ea8a6f09c6)) (q (w 0x24cc34e80c70aee 0x14246be835b07be 0xe84175839b05de 0xe861f7805f005e) (w 0x7b234ec42f16bd 0x138c4958a6f0842 0x27f45b083730cb6 0x24cc34e835b064a))) (q (q (w 0xf5402f8a210d22 0xc04196802f04f6 0x4fc0a183168d23 0x10f447746a9828a) (w 0x1abe2e3879c8d57 0x1aac284850b0d21 0x31c1d0805f0d52 0x1f0c6c68ea88d23)) (q (w 0x15dc00587bf0a16 0x31c1ea8687144e 0x27f2343c69107ce 0xdcc40b81ed125a) (w 0x20242858421064a 0x1f9c47487f91036 0xbc02f869d0d0e 0xf9c06383a107aa)))) (q (q (q (w 0x93415f46878d22 0x1ac638187950d3b 0x1174382869d0f2d 0x14d40ed86d30d62) (w 0x196c31c89930a62 0x9043c5469d8cc6 0x389c37c8177011a 0x9043ca46b18106)) (q (w 0x38dc3818177011a 0x154c04186b113fa 0x143c01783730d3a 0x54c46a82be8aa7) (w 0x69c279469d849a 0xafc0df84c904a6 0x1acc31c861113b2 0x1b4c0ed85330d6e))) (q (q (w 0x5bc22e869d0f1a 0x1fec3fe8745064a 0x154c3f0868d0df6 0x147c017805f0b3a) (w 0x196a0d3c50f003a 0x203429f845d1bfe 0x20c51687e30fea 0x3b4c1208b2f0502)) (q (w 0x1b4c0ed875302ee 0x1e3a129c1b305da 0xada279c6fd0bba 0x154e352853f944a) (w 0x69c129801d09e6 0xfdc1a182930366 0xbb4170858b06ea 0x143c36a854b0b1e)))))) (q (q (q (q (q (w 0x13ec21e89db0b6e 0xf9c343805f0a16 0xf541d080c70d22 0x1e92279c2f5005e) (w 0x1e2c12686a5130a 0xbc3f187eb0df2 0x1a943fa45dd803a 0x13cc2ee468d81f6)) (q (w 0x69c346802f04a6 0x152c2c782930366 0xf5406383430a16 0x143c36a858b06ea) (w 0xb8427d89db0b6e 0x17c343843d05da 0xe8434883e707ee 0x94c2a9880a84a7))) (q (q (w 0xa4c1ba81b3034e 0x143c2a5858b0b1e 0x13ec36a89db0b6e 0xb841a1850b087a) (w 0xf5402f868705da 0xfdc1f380c70742 0x1e72063c5090d22 0x216445885870876)) (q (w 0x18cc15f41a787aa 0xa4c2d8854b034e 0x9245ad805f0b6e 0xd4a0d3c0c70a52) (w 0x27fc148803b0092 0x15241b583b90186 0x127433681a703b6 0x9ec192867105e2)))) (q (q (q (w 0x5ec0c082f7005e 0xcb41d0850f0a7e 0x11fc25e813b0d52 0x92418089db0636) (w 0x17c06385b70a52 0xec31b82be8077 0x276c29f82f716b6 0x60409d85b70526)) (q (w 0xc6c23f84bd02f6 0x17c06385290492 0xa0407e82b68077 0xec1ad8c6506ae) (w 0x276c22b83a107f2 0x4ec338805f0b6e 0x14a4124847f097a 0x115c08f831b018e))) (q (q (w 0x3f62e388328077 0x14a4124803b0a16 0x177c191403b818e 0x743698dc503b6) (w 0x1a7408f870a834f 0x5f42e381a70d5e 0x6cc07e801d062e 0xec293850b0a1e)) (q (w 0x17c4ed85b70526 0x14a4124830108ae 0x16ec353403b818e 0x1abc017827b07aa) (w 0xcb43548a211266 0x1c2c06385290492 0x92419686a91572 0xd6a0d3c0c70a52))))) (q (q (q (q (w 0xc8c18f83250ae2 0x1844457888906b2 0xbc13d86630cbe 0xc8c2ec835a84a7) (w 0x3741b58aa1155a 0x325407e82f504a6 0x9ec1ea81a70a16 0x24cc2718301005e)) (q (w 0x17c01d84fb1442 0x14a4124832d0d52 0x143c2e3801d018e 0x191413d403b8a12) (w 0x2a8477a41a7805e 0xdac04186a31e92 0x143c0d380dd05aa 0x142c33880fd05ea))) (q (q (w 0x14241ad85771266 0x110424b844f07ea 0xec463842f087a 0x92413d832d0d52) (w 0xbc02f80c70a52 0x91415f403b87aa 0x7b41b5854501a2 0x1a5c34a86390cda)) (q (w 0xa4c22d86710992 0x158c3118d3d09c6 0xb421e83e71612 0xec1338e5707de) (w 0xc941fd84c100be 0x56c0b7803c818f 0x174c14685ff0562 0x7040df81230306)))) (q (q (q (w 0x32e02f80c30196 0x14d2068c29301f1 0x138c2a584cd12f6 0x32c06885b70b6a) (w 0xfbc016843d1756 0x17bc308805f04ce 0x259433589d90cde 0x23ac604808d010e)) (q (w 0xf541b981ed0cd2 0xf9c27f83f7054e 0x11ca065c03b1cae 0x27f40658185031a) (w 0x22bc4758b731c3a 0xdcc0f6866b0cd2 0x47412b80c7091e 0x395c1f384ff07aa))) (q (q (w 0x115c01d832507f6 0x395c1f7802d087a 0x31e02f803b04ce 0x32e2e48519105d) (w 0x7b433488eb13fa 0x13fc1ea848f06e6 0x34601d8e5707ce 0x34407ccde51a79)) (q (w 0xfbc1f380c7003a 0x130402f803b1cae 0x3e2063c32507f6 0xec72b83ef07ce) (w 0x3461fd84c100be 0x104a07cc5c9105d 0xdcc1b4865f115e 0x1974065415b864a)))))))) (q (q (q (q (w 0x13fc1ea80d1091e 0xc9401d8e5707ce 0x37541318e048197 0x34614682910562) (w 0x3bb417985910935 0x3840728c2b02ce 0x3b0c06880c31e72 0x11ac1b983d50306)) (q (w 0x108c1dc40d18a52 0x1824512892b04ae 0x17c21e8343037e 0x395c1f78267005a) (w 0x20743cc80d10076 0x2342e487590fa2 0xa9c04180870116 0xb417082ed07ee))) (q (q (w 0x130402f826707de 0x32c00e80c7064a 0x395c1f384ff06e6 0x2e74059408b8076) (w 0xf42a580f3095e 0xacc158853504ae 0xa9c148828d03b6 0x264c33185eb07ee)) (q (w 0xf9c27f83690cb6 0x10f45d580c307aa 0x99c72b83ef005a 0x6340c2805f0076) (w 0x32c00e80c70306 0xda432d892b0772 0x13fc1b983d50116 0xc9401d8e5707ce)))) (q (q (q (w 0xda43318611037e 0x13fc1ea83730116 0x7401d8e5707ce 0x12342ca408b8196) (w 0xa4c2b182bf048a 0xb402f843d0c46 0xec72b826707de 0x116c26486970c72)) (q (w 0x123c5848d3d09c6 0xb421e83e70116 0xec1338e5707de 0x22e19283fb00be) (w 0x19c407c865d0ad1 0xf541fd83250116 0x395c1f783e709fe 0x22e260805f0076))) (q (q (w 0x614061829313f1 0x2e242b8841d0c46 0xb402f843d07ce 0xec72b83ef04ce) (w 0x1a645b985ca8167 0x3243078c190ca6 0x267c44481a3018a 0x16740c282b713f2)) (q (w 0x395c1f384ff00be 0xec12b87d10eb2 0x276c2db86a50526 0xc7c1a78a251612) (w 0x13041f381bb0166 0x17c21e808b04d2 0x395c1f78267005a 0xb38076)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139531660124684344),(1,14765719705),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,1053922586415644778),(13,128457519000105277982162991),(14,1425454),(18,68915671629080378624761991),(22,1080980472493310081),(23,1695873),(24,133603750527158),(26,1139547609419415733),(27,9150310211024551632923),(29,16175014017),(30,1080962878159519873),(31,34758831188952601950634006),(47,2064513),(48,130869245464505973024653331),(50,116560246309013),(52,1094496220117393614),(60,8855473083357954695207),(61,138554572284025),(62,465519862336850895076083253388),(63,1139547610224804000),(66,76171219020335036996460713),(68,73450656103665879947215002),(69,977352044820783183),(89,8006467953921708646447),(90,569521334997426736627015286978),(92,8006855303626736599201),(94,14429659284),(95,65289927314005958895829145),(103,122407096840672632358789126),(109,1022419930287661190),(110,1540279456911474758),(119,190770569625670),(122,1558296054712582170),(123,1558296054712647706),(124,131956831428710),(125,14362820694),(126,136354877939814),(127,604188189753717388217981264050),(130,76473745663674068514472104),(131,8965959893569615552647),(136,1080977170467594295),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,124804368777350),(153,14905419600110310195234),(154,873791246241448070),(155,873793445264703622),(156,873797843311214726),(163,1026919682631073959),(165,76171477315281164491440278),(167,118761685377159),(172,10846928735012546469894),(173,326709291727440879671336314701182283669526),(180,968376735967191175),(181,1035923583082487942),(182,5111635216467800335646038409986182),(185,487304290122610527568412657570710282403874),(194,131953878638650),(196,17780452892580513592883336991614500898),(200,136904567079064),(207,1053937981860438154),(208,136355549028477),(213,22655884878912894399430025392799659127829265047599),(225,75264635376617605148623000),(228,1048632),(233,576511335945879578),(234,16107577518),(235,1026941675749605570),(236,131953543487656),(238,11585118260682304167978),(239,2842752),(242,11437247068317056942099),(246,1558296054712647754),(247,991287),(256,837769598330101906),(257,1089971177462849682),(258,599232499111769452597506064552),(259,15436898479),(263,1819518574713471015),(265,9335151500564874297500),(266,126034796609696959604080660),(269,11142914410882491932719),(270,623997044361407791257462661287),(281,465521978879489530049099808910),(292,136905371951218),(299,131951865372700),(302,1135041812513890484),(307,131955959603329),(308,131956026122330),(312,1116992773615460380),(314,7505387856700126030729720984199195),(317,136353267327054),(334,968380584526274698),(338,122113314242282404788322333),(339,131951596937240),(348,22107888672594417707936479394599400496508985032843),(349,4722884455657577693222),(353,972895730502393991),(356,1544798451580813394),(365,16376553667),(366,1769969634775760962),(379,1094477526137757862),(382,8929210537655118815371),(383,5030616990238028941509873162117179),(384,136355146375274),(385,932356187030143111),(391,5050891987919620723782104919621766),(392,1441220608355950647),(393,120410416005259),(394,70126184012817579608973446),(395,1116991675178483841),(401,136351925149754),(405,1540278906820018198),(406,16644595841),(407,1035947225669755014),(408,129207314784410),(413,73148720008353628869181578),(414,1053955576194228362),(415,1053962173263995018),(416,1053962173398212746),(428,183623744045126),(429,136354072633434),(430,1024059),(431,62126165450790),(433,1558330689328922698),(436,1540279456911474710),(445,1094478076094898315),(446,113810192146567),(452,981902380739747986),(453,1089988771796639890),(454,1089990970819895442),(457,921139219441970303187357696050),(460,13651113095330943262770),(465,175930451402781),(467,9298262516566905512115),(468,68727262117917),(470,576517380843626538),(471,69521315270132644193656966),(472,1049465171377447046),(473,8929206034605582499975),(475,14020088508102268911645),(476,1558295504352788506),(477,1024029),(478,1121528812863414441),(479,563016481593032760),(480,576491542320398358),(485,563016481458978920),(496,9187505488733838868674),(497,8412692696941886718105),(501,9187568539678377894089),(502,3539072),(510,136353267761230),(511,3440768),(512,7158178969948368552070),(514,3408000),(515,3506304),(516,3473536),(517,35063091961364546388115530),(518,4722848400468722704410),(521,100954161410918088182521930),(523,9187577558973267247304),(531,69521389057112788866498754),(532,8634067138824709456011),(537,9335079443522806939842),(539,1139540462795194525),(543,4722780864068108902429),(545,12765561280206010277917),(546,576524531696156754),(548,34760233285634986286137366),(549,3383424),(550,544999334170386520),(553,576529479565672540),(559,194620672491619),(560,563016481593065532),(561,194621209395299),(563,1666466566462398514),(564,16242229475),(565,16242262243),(566,8892357583004730196162),(568,36271648864092855810228258),(576,9187505489833484738763),(577,136355683246194),(583,133057014145138),(584,28455182449),(585,563012083009732650),(587,9335079443522672844994),(588,8929210537655454359691),(592,1048636),(593,4722848401019082522671),(595,9335169527061702738093),(596,1364638521352568854),(603,1117024664621465800),(604,8855419057755753701459),(605,1080992019110232232),(607,4722884455657577725994),(609,1116992773347606588),(610,70371898638374),(616,70375656841263),(617,576493741612023834),(618,9335174031210683580598),(620,130305953980587),(621,1135020366264647741),(623,8670992143371883397274),(629,925756),(632,2515288693821595256373964144181282),(639,131955757686870),(640,15827788350986566361114),(641,1135039063399415980),(642,4722884429816101527578),(643,70126184012813181226770583),(656,5111781311528574055189794104475704),(658,1139547611231822045),(668,4722929496602325114972),(669,1026919682966642856),(675,37480832969646964994277410),(680,188030850195478),(682,12322906983029065572431),(683,31435871731111196889571353),(684,1932092624492609558),(686,36272091640008665385680948),(687,72846488539921029275222168),(688,1135011022027235484),(691,9335147007963584700620),(695,1117027414004367540),(696,120960977551547),(697,9298262528113656627335),(698,977399330868134008),(717,1121530463204606105),(720,1044953874295808135),(727,113262180835386),(734,2353044268041280957057245622231069),(741,14351864145614343323654),(742,233651523108934),(743,14499438098204019736582),(744,14315123789751604543522),(746,15089733908562725388294),(747,15089887040847405711394),(749,833265998635532440),(751,481918149437308975),(752,3547451),(753,8929210537655790100622),(754,14499591230488700059682),(755,1121529362619277496),(756,133057014022223),(758,1121515066753458342),(760,14794739135668052885538),(761,3187043),(762,11142315362309506523183),(763,284756435538809092576119111686),(764,972895730905047175),(765,96218006110347),(768,542274261241364605049249054859),(769,8855486620552029077654),(770,1824012830304206914),(771,120960977576075),(773,68916852234211894783967389),(774,69521167655635012883234963),(776,3547439),(777,129205167079563),(778,3121280),(779,80273610948675),(780,1548416),(781,2842935),(782,12550643862),(784,3547447),(785,1139547611231649980),(786,1026942225773822146),(787,64986662715332833068671111),(788,842273747041968275),(789,58639802162356030840946826),(790,1035908187906162790),(792,22199165617246654666786440789149271699044072308875),(794,1121496924475957398),(796,3547457),(797,1089951383434608754),(798,8080619773467974385802),(799,1080944184179867760),(800,702641815480746012),(801,1116972981198831736),(803,1878064824006098994),(804,995409330391179406),(805,5132066197314093011453614564507799),(806,101252776682423326230593606),(808,4722884447410435317786),(809,3514703),(811,20268302378),(812,842270998598467723),(816,3514711),(818,2842945),(819,133605831188693),(822,3514715),(824,15705358563),(825,1859759),(826,12765664862997775466522),(827,8966085996559346000006),(829,1562808451506913354),(830,35063091988392191935791142),(831,3449191),(832,9150638968851158327395),(836,136355885326525),(837,1099011915244781735),(839,2332742055024220923773504356761679),(841,38883874231339146265560130196045709391),(845,571997214891525551191091675330),(847,175930249535544),(849,9150404799263660498967),(853,1139547061408899277),(854,9335151508814030282946),(855,136351656714294),(858,599229175598796675348692066443),(862,4125806661722910743014263376384913609589063714),(869,122408203798455938494070850),(870,14497194187),(873,8486331036855090684078),(874,1139544862318362829),(877,175929444196377),(878,101167352135815),(882,38689869442725882091987023),(883,133605831123122),(886,684627416971264024),(904,16617195862012337906097594810025304070),(924,819735405792378934),(925,837749804301860922),(927,9003105606939157643476),(929,927821796849270862),(931,963869287847886934),(933,981864992377716826),(937,1026919683100868776),(939,2941275),(941,9335174031210079281335),(945,1310813),(946,1135006073687965820),(950,100616052613262),(979,131955221250102),(1061,1094495120471548102),(1062,196819561537603),(1063,196819561537571),(1066,626472622208501129054197973186),(1068,3449209),(1070,3383599),(1071,7158178974346951868550),(1074,316949223900487379383126261798),(1077,576527280542253112),(1078,3481959),(1080,626472622208528150651492434114),(1084,2072733),(1086,100615380738099),(1087,103366642720795),(1088,1094478076094898346),(1090,1080949679992578107),(1091,166033168457775),(1092,166033436925999),(1093,8965991420966902775942),(1095,118209782169742),(1101,1103514963975757970),(1102,139104596893867),(1104,9298001285247925452954),(1105,1139547611231568050),(1106,13490192537),(1107,14429659278),(1108,113811198836890),(1109,963850593868234838),(1111,3481935),(1112,3449143),(1115,3383643),(1119,1134987379708313724),(1121,118761685926041),(1122,1139536063070732441),(1123,1139536064882999490),(1124,7969961822627082592394),(1125,9335174027911947329752),(1128,16980336800),(1129,3481903),(1130,21542330406),(1135,14765744323),(1136,3383607),(1140,16980418780),(1141,3449175),(1143,9335169527061703000269),(1145,29058523174),(1148,1053962723153674387),(1149,3416445),(1150,1094498968694874259),(1151,113812004143243),(1152,1747451636638908482),(1153,16980418748),(1154,87971467567251),(1155,12550611091),(1156,1139547611231617208),(1158,133606032556210),(1160,120409073827982),(1161,986407080079843475),(1162,7932924192900087103622),(1163,102814740168794),(1164,96217603424395),(1165,102816082477195),(1166,14430003350),(1167,139104597270716),(1169,113811198787734),(1171,1139547611231699122),(1173,3416411),(1175,1139536064547455170),(1176,9335174030109896622264),(1177,136353804197974),(1178,1139547611231748312),(1181,1441222253462618141),(1182,990912328639307915),(1183,8486484121853924925523),(1184,8929260079443331440723),(1185,138548934582331),(1188,1035930179346415677),(1191,1135035759427665981),(1194,16711983288),(1195,102816686727315),(1196,3481969),(1197,113811735707783),(1198,11585037196439035699226),(1202,3449203),(1205,8929291605748087439565),(1206,101716705263788),(1209,8486484158686758821927),(1210,14056981996249688064074),(1212,103366643761203),(1214,102816753819802),(1216,576493741612089370),(1218,34760565381055563587575855),(1220,4722848418613416312911),(1221,247613398103490317664657686534),(1222,2089335797133173826439968242941962),(1223,2170465435547780508135207559380998),(1225,3416435),(1227,70372771094570),(1228,7600743172038122463310),(1233,21475860539),(1235,136349642858551),(1240,120960977617083),(1243,108202661326189092844003375),(1247,175930451370039),(1248,113643749955255696299327544),(1249,139104597278781),(1251,8929061901822569136274),(1252,18136064262251954405949466),(1255,1117027414004408500),(1257,139102986346675),(1260,3481963),(1261,139104060407989),(1266,3416427),(1267,139104060145781),(1268,8633923006042299809964),(1270,120409074057386),(1272,1080944184179867727),(1273,14698438810),(1278,103367400792108542938767439),(1279,8633918497494601515146),(1283,16711983319),(1285,118211393167510),(1286,1745107),(1290,8412710711340798935190),(1291,129207314825421),(1292,113813010833543),(1295,120411020484811),(1296,1026940026482163906),(1298,1802397),(1299,1121521666105114818),(1300,118207634554904),(1301,136351858401432),(1302,120410617782426),(1306,930969599781064652067789275161),(1308,14497276099),(1309,175930450829353),(1311,136903694680169),(1312,1089970077414260850),(1314,8486326530506415587462),(1315,16711868576),(1318,9335151511563212128460),(1319,108211921663782136048042022),(1320,247615514018881117781284241414),(1323,9298280542513307254996),(1327,131956025802831),(1328,1094477526070509718),(1334,1094477526070542490),(1335,9335169527061367455961),(1341,96218006077575),(1342,11843327642267988451354),(1349,1103503417425625244),(1350,13872496542763753201720),(1353,1094495120471548054),(1357,58639839069354977142194310),(1359,136905573990569),(1360,1094498968359362743),(1363,20268277807),(1364,247615514129579598823825883142),(1365,136903627784342),(1367,175930249510941),(1369,120409141239986),(1370,13356005721448725102666),(1371,1053958323832209555),(1372,1026940025743884441),(1375,32342381650910976496230442),(1376,134702725243050),(1379,1099011914909311159),(1380,120407261945998),(1388,72544183289043224811126926),(1389,111834825621627465345155122),(1390,1769625),(1395,118761685926023),(1396,16617114724944771795730637837180223498),(1397,10336018582),(1398,1802329),(1399,69521204589670402503540930),(1400,75264635363109006095343816),(1401,16711909591),(1403,8486331036855090659496),(1407,13208413754460270772294),(1408,116010826260627),(1411,1121530463808970968),(1412,1139547611231781084),(1413,124806851911818),(1414,623997044361407791257462669479),(1415,9150458859502760444038),(1416,238052857839672),(1417,9298276039463033012434),(1419,1058466323049701515),(1422,139104597410005),(1423,1310809),(1426,9335151509363786055874),(1427,1040450275608510671),(1430,2454431560583041301546289728946210),(1436,68723436568618),(1440,981886983818403975),(1443,1040449725516931207),(1444,1121529912375042229),(1446,2170475350252355925755882562535503),(1448,136904768422005),(1452,599233709255209296722970951818),(1453,136351656902713),(1454,1058448728716075162),(1455,599233709292125307270466224332),(1457,9335169527061367455956),(1458,103366642786331),(1459,21476352128),(1460,3039579),(1461,131956832059494),(1464,8929206035155875692742),(1466,1139544311555596466),(1472,76473524199153047258488986),(1473,139102919475402),(1474,8929066404872709161106),(1476,8929215044004330766538),(1477,1090000317138518221),(1478,118209849516192),(1479,8929264583050610270409),(1481,1657454963591094376),(1482,1094498968963309715),(1484,1769629),(1485,175930450862109),(1487,96218006102151),(1489,76171514204269013838307544),(1491,9298280542513911234761),(1492,1139547610493149365),(1493,1139547609687875765),(1494,8929070911221921120426),(1495,1090000867967975594),(1496,842273746773524627),(1498,16980336856),(1500,626472924476854024459007885506),(1504,97318457401512),(1505,139104597278893),(1506,1769565),(1508,1062978719843696715),(1509,118759605084310),(1510,130306826453197),(1511,626472924476817990714052501698),(1513,1094478076094898330),(1515,1121529911972421813),(1516,1139544862318100653),(1517,73450729886136926427529384),(1522,1139544861915447469),(1524,8929206035155875651785),(1527,2535600816102142132265419658395682),(1528,9150548930945954291766),(1532,1094477525197996179),(1535,1089990971155439762),(1536,1040450275608486035),(1537,1121523315305423046),(1539,626472622208523650349258932396),(1540,12618090910408166268950),(1541,12618090910408166268998),(1542,1026919682631098536),(1544,1026942224498704541),(1545,120408805474451),(1546,27808651550416138681237526),(1547,1026939475719635101),(1549,120410617757883),(1550,102816485294234),(1552,133605831155925),(1553,981904030141407378),(1555,10537353358),(1556,12550643854),(1558,842273196279382070),(1559,1094478076094660755),(1560,139102986313901),(1561,1121529913046163637),(1562,103366643761299),(1563,29058523178),(1564,76472970792326687394119834),(1565,20268245039),(1567,1630433364417462314),(1568,35063091988392191936053318),(1572,3837386685927263756335),(1573,463924642386993199),(1574,986406528444915883),(1580,873796744135131270),(1582,114852675792886373519163437),(1584,8486470663288824971398),(1586,1094498968963571890),(1588,8929066404873044705419),(1590,76171477315281164759916679),(1592,118210050654355),(1593,100615448510488),(1596,599232499111764944048062873734),(1598,4722929494952654897212),(1601,111829918476942290041921591),(1602,8080624277618901082254),(1603,927821796849270897),(1604,11437499272096421175334),(1605,103366643761291),(1607,576493740806717478),(1609,11585037196439035723823),(1610,1974499),(1612,9187577545776375971992),(1613,134706416558269),(1615,1053944579064422543),(1619,120410684416142),(1620,1139547611231699154),(1621,139102919409821),(1622,100615448510550),(1626,963870386017198219),(1627,824243403734728790),(1628,873799495061913738),(1631,166037463359530),(1633,2039961),(1635,9335169527061367193780),(1636,1139531665762648237),(1637,824256600088977543),(1638,9298276039463032791218),(1639,10268885134),(1640,64986662719836433367130265),(1641,1253469),(1642,14698094739),(1645,102816753819818),(1647,76473487157030168680571050),(1648,995415378779332754),(1649,75264635254997872939532440),(1650,9335106460720444039306),(1651,136355548954703),(1652,136355549659256),(1653,118209245298823),(1654,833262149740863630),(1655,1080977170065604742),(1659,1099011912761753775),(1661,968389380350853254),(1662,131955221282874),(1663,8043618174189144522890),(1664,127005807747126),(1666,9003105611335123452051),(1667,1121521666239250592),(1669,8634062630277010899082),(1670,968374534997622918),(1671,968374537145409671),(1672,950362337122140307),(1673,136903627686038),(1675,73146948904731627220058258),(1676,62266837853094002950226054),(1677,113259899133976),(1678,1139547609419391129),(1679,1139547611231781052),(1680,8486321992267675230262),(1681,9335151511563211866284),(1682,1139513522210095274),(1683,131951596527640),(1684,842270998598467727),(1686,131951864963100),(1688,119860592779354),(1692,76473745663680668939780263),(1693,7464236253309627766300575099322402),(1694,76473745663672971553325268),(1695,1121528814205739184),(1697,1121521664561250461),(1700,12765628834750780792858),(1701,990912328639144093),(1708,7158165463545855164550),(1713,6752183951195412414550),(1714,986403780873633931),(1715,70428415467721786926940354),(1716,1094503367748239538),(1717,8929061902373466046630),(1719,968376736503939206),(1720,1121514518809747640),(1722,14698152093),(1723,8412710713540292042946),(1725,1657391190910009447),(1726,8634067138824709456076),(1727,128657693171867),(1728,9298276039463032750258),(1729,73146875099735434166681735),(1732,13208386729564038815782),(1733,8043618171440029876359),(1736,74055635513298410416554126),(1738,599232500292500697545736077446),(1739,101167351849095),(1741,100616052646035),(1742,75264635363083714307678375),(1743,873798944500670602),(1744,126457662546022),(1745,136353267253361),(1747,100616052621465),(1749,7158165463547801387146),(1751,76473745663669121114865820),(1753,13087727702),(1755,13355924648408021327914),(1756,103366643605651),(1759,623996742166819330510323900585),(1760,13651113095330339184727),(1764,76171477310752275358351477),(1766,133054732320881),(1767,133057014775922),(1769,124806650757288),(1770,8412557571359201657000),(1772,1135041812513841332),(1775,1121521666306441410),(1780,113643749955257346237980728),(1781,133605830647955),(1782,1099011914909573335),(1785,1094477526137757831),(1787,103367622207080622914215958),(1793,968376736571383955),(1796,14020498343915904991292),(1798,9298280542513306992820),(1801,1121521114201645228),(1802,117659489140822),(1803,76472970648196653763477643),(1805,576493741410738214),(1809,113809654939672),(1810,38689869460740830558609487),(1811,927840490828922958),(1812,8486430115490425069607),(1814,284758551638698843234070356047),(1815,9335156015712460841136),(1817,1139547610829095128),(1818,8633913996085943459883),(1819,1035926881885814886),(1825,8966144560948835467414),(1826,16980312221),(1828,8966176069101918019757),(1830,87971266158727),(1831,7158165463547801428106),(1832,16711983320),(1833,11142887389289425362991),(1835,16644964481),(1837,111829881547431942942285874),(1838,138555110088899),(1839,9187406391946964574286),(1841,124806113878154),(1842,1646745),(1843,6863017558368784269427),(1844,8043708243427744768027),(1845,106665245892765),(1846,132504976441422),(1847,1914089222441812010),(1849,1121530463808970936),(1850,136905573728409),(1852,238052656504888),(1853,113811198754843),(1854,626472924366146514227314466984),(1855,549957784193497929607120731413282958934050),(1856,8966135553199758000274),(1858,1360119526213394470),(1859,950361788171845811),(1860,1139544311555612853),(1863,103916131229862),(1864,29059162171),(1865,1117027414004433076),(1866,1950159254032744495),(1867,1121528813870317752),(1868,73450287285873046319087750),(1869,117659489149014),(1872,9335147005211651268781),(1875,8634098644228005576842),(1876,126456924520550),(1877,8855491110951476633678),(1878,1117005969499996217),(1880,1080962878159519856),(1882,9187573055923462537397),(1883,8929070911221921120299),(1885,9150639005135377129515),(1886,73450656238788712510881960),(1887,1094498966950027442),(1889,8855491099955487432747),(1891,138554572914812),(1893,8855473044873370263623),(1894,1139547609419407541),(1895,70730204160227577399689351),(1896,9298240005716868702286),(1903,1040450275608486038),(1905,69520577260745462375579798),(1910,8523269561548874596490),(1917,21475762232),(1918,233653402034223),(1919,131955758317654),(1923,284758551601751309691830812694),(1926,118209849516210),(1929,11142968456277848973359),(1930,8486484144393913065499),(1931,9298212923639857995875),(1932,8855121769051915493463),(1934,1094495670428688586),(1937,73450729886136376067539078),(1939,8855473103705027756171),(1940,69521167570066619963170950),(1945,73148683042805687247913099),(1947,842258351731556380),(1948,1080966725309087856),(1949,986406528176316550),(1950,968374536943911051),(1952,1116995522328051832),(1954,61481460120781403362351713924120502322),(1955,175930451370025),(1957,599229175598801197092744413318),(1959,5132029044302060292531397067882630),(1961,118761685926071),(1962,129361814882706616266219546),(1963,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c2f180711a51 0x26c4074834f1612 0xb2406e40c58ae2 0x9340f389c8818f) (w 0x36ac0e787990292 0x28b406180e30216 0xbd422e80c706d6 0x6bc0d9851901f2)) (q (w 0xadc2a5858f0526 0x276c2d885b7091e 0xd3c03f8a251612 0xfdc15384ff07aa) (w 0x61430382e105da 0x1724059801d018a 0xb421e808b04d2 0x395c1f383ef04ce))) (q (q (w 0x33da063c03b00be 0x32ac2b18daf13a6 0x7406280c71712 0x10f417083e70166) (w 0x99c72b83ef005a 0x17c01d808b04d2 0x17243f6408b8b92 0x8f43cc40b3805e)) (q (w 0x14d4126814903b6 0x18444c982bf0382 0x1724331865b0c72 0x27f428880f8818b) (w 0xdcc28a801d018a 0x152c2c7829304d2 0x16c42db848f1716 0x172441b84f71612)))) (q (q (q (w 0xa9c1f384ff07aa 0xfbc016843d07ee 0x22c02f82671cae 0x320a016c03b0166) (w 0xb4228403b96d2 0x60c44081848117 0x6fc14982990f32 0x18e430882bf0436)) (q (w 0x1454242801d0d0a 0x12b422d867101f2 0x24d41228d3d093a 0x10bc4638e571212) (w 0xb440f87d30872 0x22c22082570b92 0xa4c5f240c580be 0x91412f82bf007a))) (q (q (w 0x20dc34285970c72 0x31045a684850a96 0xb421782690842 0x231c72b84b5093a) (w 0x207c3e9805f0116 0xf6438840c78b92 0x104c605832b02aa 0x184432986610382)) (q (w 0x20743ac86850d06 0x10c32683588193 0x1084270833b063e 0x22c2178269087a) (w 0x16346b540cb80be 0x13e4065889d032e 0x12240a485ed007a 0x20dc28a801d0192))))) (q (q (q (q (w 0x9a401780c708ba 0x3e4247802d085e 0x395c25a849d08d2 0x1f4c02f808b118e) (w 0x1e62063c5c9103e 0x1454063801d0aae 0x172424e868f106e 0x22c21782690842)) (q (w 0x31e07c848f00be 0xf40cb85a11b15 0x98c28380cb062a 0xb427f84411cae) (w 0x172440f87d3118e 0x22c217848f0972 0xf6234802f00be 0x1e6404684a90435))) (q (q (w 0x166428a801d007a 0x31c2c985a90ada 0x314217848f0972 0x1f4c4638e65054e) (w 0x395c27f85c9103e 0xf602f808b005a 0x20dc192845d0815 0x31c2c9854b007a)) (q (w 0x108472b802d01f2 0x399415384ff04d2 0x172440f87d3118e 0x10bc062848f0972) (w 0x7b201ec05f0116 0x144441b832501de 0x31424784b9007a 0x22c21782690842)))) (q (q (q (w 0x3e201ec5c900be 0xf417982f51806 0x22c4638e57005a 0x172440f87d300be) (w 0x60c5e4403d89fe 0x145400e81bf06b2 0x2594298845d106e 0x19ac3348611115e)) (q (w 0x67468c40c58cde 0xa3441b85150516 0x7b40618185064a 0x108406280f70886) (w 0x123c220825704d2 0xbcc5c7846901f2 0x16b42d4854b060e 0x1a45b883190b26))) (q (q (w 0x231c21c842f005e 0x1f4c0458e57007a 0x17c01685c9103e 0xa64066803e818b) (w 0x4243cc8d17030a 0x285404180a90142 0x16b412280c506d6 0xc6403f85930b32)) (q (w 0xf4034848f16e2 0x10f4220826904ae 0x22c463842f0872 0x395c2e487d3103e) (w 0xf6016802f00be 0x15b401fc5a90abd 0x108417f89310b26 0x114401e802d00be)))))) (q (q (q (q (q (w 0x316016802f1ace 0x1084117861b01e9 0x11441268153064a 0x1e1437987af0f5a) (w 0xf4284850b018a 0xb41e68083003a 0x230c1e680a9018b 0xf4287802d01f6)) (q (w 0x16b468b40c781e2 0x1aba064cd710b26 0x42421080c90356 0x2a4050845908a2) (w 0xbc1e68aef1ace 0x143c00e8529005a 0xf4285805f0a12 0x24ac5e28d488193))) (q (q (w 0x10846a440cb8c12 0x13f415888b70b6e 0xef415f87470c5e 0x336c4c6878d0546) (w 0x60c0c7818702a6 0x91406581bf0382 0x1fdc3fe87fb1262 0x142428580c91266)) (q (w 0xdac016805f018e 0x741bb837305a2 0x39aa063c03d0a1e 0x17c07d871f0566) (w 0x17c72280c48197 0x2a4461803d0a1e 0x32c064802d079a 0x3161b9836b018e)))) (q (q (q (w 0x314063ca390f7d 0xd62062c373005a 0x359c2c940cb8ca6 0xcb406440d1960e) (w 0x24cc22c80370646 0x163401f4037805a 0x15b4016893108a2 0x24c4671803f80be)) (q (w 0xc72064c02d00be 0x16cc01188c70b1a 0x13f4158805b0b6e 0xef470b8747196e) (w 0x24c4287897d0192 0x116408f80fb005e 0x17c01687f90f7e 0xfc0684023807a))) (q (q (w 0x2a451c88c3005e 0x8c064c02d079a 0xdcc06280c3006e 0x187a011c36b007a) (w 0x2d6c351822d0b9a 0xbfc1918aa10d5e 0xc042a4832503b6 0x391428785090ce2)) (q (w 0xbd42108459023e 0x1a4499850b01fa 0xf4016805f08a2 0x924241802f07f6) (w 0x8e01e836b0046 0xb402f8bb506b5 0x12141518172806f 0x1acc31c886d057e))))) (q (q (q (q (w 0xa240ed85330d6e 0xbd422e81191682 0x202c28385a10346 0xc540098bc10fea) (w 0x143c064850b0a4e 0xfc2d685a9077a 0x164c406854b0ada 0x114446384b10a12)) (q (w 0x2ed43a488070e42 0x24c422c8245023e 0x15e428f802f1ca2 0x92402f802d1c8a) (w 0xf41b58023006e 0xb5c5c187c28027 0x8c1b5805f0026 0x8e285803c8027))) (q (q (w 0xc9422e867b03d9 0x2c3e787c31d52 0x114421088c7085e 0x13d4271847b0962) (w 0x4c124850b1c66 0xfe02f802d007a 0x1f3a062c56b1639 0xc9420540ef8a12)) (q (w 0x18404387f481e3 0xe340ed80c30192 0x30d4144828d00ea 0xa8c0c787a9131a) (w 0xafc0df88890382 0x1f0439088070dfa 0x1adc31c861101e2 0x3914009845d0a62)))) (q (q (q (w 0xf41248529005a 0x16b42a5842f0842 0x25e44a4406180be 0x18e44b282bf0a6a) (w 0xc940f6866f0cd2 0x391400980611016 0x108401e8249005a 0x17c2d6854b085e)) (q (w 0x14d45b480f680c3 0xa2414681db0186 0x110c33282be80eb 0x203403a87af0532) (w 0x2f040d180610e52 0x47c293817d12da 0x91400e850908b2 0x391400985990a1e))) (q (q (w 0x10bc21080c50492 0xfc22885ad0a96 0x164c02f802d007a 0x18601e850b005a) (w 0xbd4620845d01dd 0x163449887cb018e 0x21e255849d0a96 0x1f0c3e58693018d)) (q (w 0x16c4210842f118e 0x12c425580870a12 0xfc030849d08f2 0xf4016805f0492) (w 0x5bc2a3403f8026 0x16cc15882ad062e 0x4940c384e30416 0x14c455f84c90a6e))))))) (q (q (q (q (q (q (w 0xbfc00e845d0646 0x1674285850f01fa 0xf40168e450a3e 0x259433589d900be) (w 0xc0419281ed0cd2 0x14242108013007e 0x114401f835b007a 0x2f140784061805a)) (q (w 0x142407e830108ba 0xd6c030854b0a16 0xfc009803d005a 0x1841fd803680c3) (w 0xbfc1ad4037807e 0x39142288421085e 0x143c02f802d007e 0x18601f803d0646))) (q (q (w 0x2a842878ab70711 0x24cc17a8c150d46 0x10e41ad8069064a 0x1840458421085e) (w 0x4c01783010ce2 0xb401e8459023e 0x3f401b848300be 0xf4284803f0046)) (q (w 0x8e46585268027 0x16c522806d0231 0xde04f800d000e 0xf6009850f0165) (w 0x389c3d281ad19bd 0x9140be856d130a 0xf400e89310b26 0x231c25880230f16)))) (q (q (q (w 0x14a404585090fd6 0xb43dd827b0492 0x1fa402f80b30fce 0x362a01ec02f0026) (w 0xc541b985a100ea 0xdc1c680c90fc2 0x16b40d681d10a0e 0x2ea42c98e270a96)) (q (w 0x924294803d077a 0x1f8c22084390842 0x231c2588023085e 0x9ec04587e70f76) (w 0xb400980b3005e 0x4c059850b00be 0x8e0728e168027 0x394c3d684d10f09))) (q (q (w 0xbe1b980f6805b 0x34f201ec3730655 0x2ee40348c950cce 0x12c471384fd1612) (w 0x1f9c3dd89351692 0x3344ae403f877a 0xad4158871d0f4a 0x3d4c3f0405f8526)) (q (w 0x389a030c36b06e6 0x165c2d9825f00be 0x178403084450a96 0x12c4219405f87da) (w 0x722030c5930b62 0x76c57b8075848a 0x1f8c030854b0a66 0x11741ff896500be))))) (q (q (q (q (w 0x142428787eb0ede 0xef43f487e70f76 0x165a01fc03f0fde 0x13f401f405f96ce) (w 0x142c1de8ecd1c4e 0x1f8201fc50d0026 0xbcc04183b5079e 0x127412284850782)) (q (w 0xffc33f85930b2e 0x14cc29b854b06d6 0xffc4b287e903ce 0x1434285803f0f16) (w 0x3adc26540618026 0x16da043c4e30b56 0x10144f280870c32 0x4c2b680610f4a))) (q (q (w 0x21e28687ef007e 0x2eb43b781830759 0x15b404385ad0a1e 0xfc3c580130fd2) (w 0x1fbc03087a50a16 0x112c317805f0a1a 0xac4100405f8026 0x347472f807117b2)) (q (w 0x158c0e185410a86 0xfe286803f1212 0xfc3f7845d00bd 0x14343f484c10ce2) (w 0xfe2868e6d0a16 0xcaa02fc9590811 0x18841f640618cc2 0x22e30a85a2810f)))) (q (q (q (w 0x1012059c2b11991 0x3261b980c58c8e 0x1282077c7bf0fae 0x2c441f640f18026) (w 0x3de00982c681e7 0x115a07cc335083d 0x102207ec8a51822 0x1704045416f93b2)) (q (w 0x145c3f0408b89ca 0x47c462417386ce 0x61e00984d0830b 0x1fea0c7c7710f1a) (w 0x80a0b9c18f02e6 0x30dc1f6418f80e2 0x54c043822a8347 0x5ce74d8172810f))) (q (q (w 0x69e0a0856d1a45 0x3f20d5c13d03b1 0x5cc70a40fd8242 0x39cc12e8e968387) (w 0x76626887fa83a3 0x762100c44b0d81 0x1ffc3c687710a16 0x5ce00981c302e6)) (q (w 0xe74208806f0711 0x76600983ec8387 0x142464a8ebf13d1 0xee2105c1f50282) (w 0x1e2c3cb8373064a 0x18542d3421b8f1e 0x17144e087948457 0xd743c242498f3a)))))) (q (q (q (q (q (w 0x4c14c84a084a7 0x97638a878504af 0xbd4133c559080d 0x8ae14d822a84d3) (w 0x2d213dc54d08a5 0x2a6a151caf307ce 0xa9e0b187d31e72 0xace15682b11d61)) (q (w 0x8fa153c15d054e 0x207c6ea8eb1043e 0xeec42142b582ba 0xad415782bf8e56) (w 0x1f4c54d42a7854e 0x58c79c82a702c6 0x4c0e442a78482 0xa9c164c245056b))) (q (q (w 0x18fc79c8658854f 0xb56153809f014a 0xae2179c2a7046a 0x6cc40782fd0666) (w 0x17ec1ed81cf02b6 0x32e438387ff00a2 0x1fb441b80970152 0x1f4c28d85190a2a)) (q (w 0x18a442082f30106 0xa04153823903e2 0x56e16a81fb107e 0x18a40ad8c8b1b55) (w 0x56e17982a70fa6 0x1f4c0ad81991b3d 0x28fc242415b854e 0xffc134867f07aa)))) (q (q (q (w 0x393a16ac2f508ba 0xbfe17982a70fa6 0x385c58682251b39 0x207c11c815d050e) (w 0x29b40ad82f3054e 0x66428c80051e72 0x10a4407428785fe 0xf5444d8c9b0892)) (q (w 0x3ac40bf85990b2a 0x146c22e828d0366 0x73c0ed81f1106e 0x20bc143823d0a2a) (w 0x1ffc5368519107e 0x20c0548f3900a2 0x140ad82f3054e 0x56e17f8199001a))) (q (q (w 0x5fe41e84250e51 0x1ed20b7c16f099d 0x3bf42044287849e 0xbce0098404854f) (w 0xb3c16984c90f99 0x2eb40238cb885ff 0xfd442a4047851a 0x674645430187e2)) (q (w 0xdcc56d8c08862b 0x264c47589f30e96 0x20c0ed840507fe 0x7e431d812f046a) (w 0xc5e0098cad03f6 0x245c08487630ca1 0x18ec65683170186 0xc5e00981fb03f2))))) (q (q (q (q (w 0x1fac3f48e5b0fc1 0x165a18dc7e30fde 0xc766ec838b0736 0x2ca01ec2f50079) (w 0x29418b40b3887a 0x20441cc880c862f 0x12c08e807c8647 0x39404b81f9055e)) (q (w 0x38342598753062e 0x7c411a895503f6 0x1de478387728097 0x1f63bf87710ef6) (w 0xcb6134894106d1 0xcd640283bb0e3d 0x23ac4b2831b065a 0xbc46b2850d07fe))) (q (q (w 0xfbc1ea80130022 0x39404181db0096 0x2a425881f9063a 0x255470683170a12) (w 0x7ec11a81f103a2 0x165c1d384508097 0x3c2025c2350096 0xcb614681d18526)) (q (w 0x142c7a581a300f9 0xcb40c1827f033a 0x8c1de801307aa 0x143c05480e50096) (w 0x20c0fd81db12aa 0x12e18b8005046a 0xa4c146804906c1 0x39402980130942)))) (q (q (q (w 0x2a418b8005065e 0x1242f3804680fb 0x14c00881f106c2 0x8e403e85990762) (w 0xc5c002823503f6 0x4c20340478152 0x11e28b804680fb 0xd9c3f18f070fd5)) (q (w 0xc8a0cecda11b9a 0x10120d1c53506e6 0x4c2a581a31326 0x672191c1fb03b6) (w 0x2dac191859707aa 0x20c11a804b008e 0x1fb20cec1db03f6 0x4c0ce883705aa))) (q (q (w 0x8d4025804716d6 0x12c0238dcf0106 0x654196419d83f6 0x140ce830f0ea6) (w 0x11c4aa80e508d6 0x8d411c83170152 0x11c77f81fb03e2 0xc52023c0a90096)) (q (w 0x11e18b804703a2 0xc7425686251361 0x3c9c18780231c1a 0x8d40f881f912aa) (w 0x12c00880050472 0xbf40728f3308d6 0x11c0fd80a90932 0x6cc15c419d862e)))))))) (q (q (q (q (q (q (q (w 0x1264199819d0c02 0x3d2c35a82fd022a 0x2a407280471e66 0x140f881f903f6) (w 0xe32023c04b062e 0x6540dc404b873e 0x5e44be8c0c832b 0x8d612f8eb4833b)) (q (w 0x7cc2b280ff1691 0x19c08b40ff84be 0x9020f9c0591152 0x18c408a42b99432) (w 0x289c2cc42d58092 0x7345d8874285fb 0xf1c19741cd80aa 0xc5e0238240861f))) (q (q (w 0x149c2c6811f1455 0x150c44081b10a76 0xc760fd813b15ee 0x6cc293858d1b01) (w 0x2bdc18e81b70562 0xc760fd85430276 0x98c0c08e2f1b01 0xaf20bec54302fa)) (q (w 0x5ec29385ab023a 0x389c0be82f70da6 0x82c284831d13d2 0x32542a1850f0a16) (w 0x5f628687e703f6 0x27a45458d430d11 0x36040598ab8863b 0x4ec57b858f1456)))) (q (q (q (w 0x5f422b8459063a 0x82c3dd87e70a86 0x143c285850d192a 0xf4a0bec1fb0a12) (w 0xc2618483850146 0xc76014802714c1 0x36e2083c021020d 0x2432191c629035e)) (q (w 0x29b40d7819d1ba6 0x67610f817903f6 0x4b409882d91541 0xcce4408db9065f) (w 0x1ac1918e631541 0x2f4a191c00d0c52 0x7ec11f8243033a 0x19cc24a8f22833b))) (q (q (w 0xc8c121819d1bd6 0x386a191c1fb000e 0x19c426e88810526 0x4c3398495003a) (w 0x90c11f82450292 0x138456c435783f6 0x163c1e88e81082a 0xa0c15881b718da)) (q (w 0xc74550819d0646 0x11f40048167020e 0x8fc0bc85430442 0x3a021adc1fb0486) (w 0xc740fd8aa1190a 0x33441364375820e 0x14741ba85f90b1e 0x241ad88811c92))))) (q (q (q (q (w 0x5e40ce832302ce 0x150c110847d0486 0x4aa1adc1fb047e 0x5f41ad837581ca) (w 0xb64121819d0646 0xd6e0fd83571542 0xb641ad816306e9 0x90c0ce83571542)) (q (w 0x3a621abc32303f6 0x39407480a50152 0x50415882af1142 0x5aa1adc32303f6) (w 0x3a3c16d8cf70d16 0xb52112c13d044a 0x29b40fd86130082 0x145c27587ec8083))) (q (q (w 0xcba16ac17d0526 0x3a62020ca6d0082 0xb5402080e501d2 0x7ec05280a9044a) (w 0x1061ab835b0646 0x1041bd80a50665 0x1eec6cf404186ae 0xb5665f8242844b)) (q (w 0xfb43088183044a 0xa2414580450026 0x145c1648af6808b 0x11609d801d008a) (w 0x337a112c42f1bbd 0x10d447743338282 0x75e21781d686af 0x46218bc3170479)))) (q (q (q (w 0x98411d435b80ae 0xc5a130c09b02be 0xe260af837584c6 0xe6608f842f08a9) (w 0x3cda1d0c3df0ae9 0x143c10543a781ca 0xbae17585668417 0xeba1d8c0071e51)) (q (w 0x172416243af800e 0xef651c88c8876b 0x25aa1e3c2ed0d59 0x24f421443cf86a2) (w 0xfee002867687bf 0x28d21d1c5c90745 0x171c7a3440b8b7e 0x105651c8aee8827))) (q (q (w 0x359a211ce511745 0xb9c21344299472 0x109e2e08c7c85cf 0xc02042c1810109) (w 0x170429c418187ee 0x73628d81cc8603 0x148205aca390169 0x4c162407b80f6)) (q (w 0xc3e013830e8867 0xb9a1e3c2e1078d 0x189c5c642e385c6 0x9ee2df827a85cf) (w 0x39f2115c5c30455 0x28c306443584be 0x73602881cc8147 0x1ea1d4c4250751)))))) (q (q (q (q (q (w 0xab46e9407b8af2 0xa7c62e443b8562 0xee42978db6853f 0x208c03485b08887) (w 0x2502224c47d08f6 0x68e06289930346 0x114e379825b0f69 0x11561c281ff0a91)) (q (w 0x2102143c2870f09 0x1bc2234c799049e 0x2c22043c703010e 0x1c2a0dbc623036e) (w 0xaa43db446b83de 0x2122239c9430e2e 0xbd406e448383de 0x114436a8a208913))) (q (q (w 0x3b2c3f6448d91d2 0x1e540468702891f 0x1522244c48906d2 0x106c62c80670262) (w 0xe045738339079a 0x35ec3ce40679e3a 0x3c3219cc7990f2a 0x67c4404499848a)) (q (w 0x37cc791449b86f6 0xe141848d688953 0x99473a44ab83fa 0x9265f88248895f) (w 0x12d63cb89bf1075 0x1eec25cc0131311 0x10bc3e184210a2e 0x1f0c06383730f9e)))) (q (q (q (w 0x6cc68f87d7085e 0x10f40da814305e2 0x12f62568c310872 0x1f2c25d8e2d007d) (w 0x1f0c3eb87cf018e 0x111201fc49d05be 0x6d4009837313ce 0xa343d644cd8366)) (q (w 0x4c32880c31e2a 0x6b40d984cd08ba 0x30c421784410842 0xa343d744cd897a) (w 0x1942270c0c3019a 0x1ca427084f38026 0x6cc22081ad099a 0x34c2266cc310842))) (q (q (w 0x12c440781d50a36 0x6d468f803f118e 0x50c09d84210366 0x30c421784cd097a) (w 0x1fbc28d81d4899b 0x6cc0da8d1f0bd2 0xfc46384b1099a 0x6cc0da8d1f097a)) (q (w 0x30c409d8421085e 0x2dc440041d58286 0x76c0a4867c899b 0x152c2c68289062e) (w 0x1ff40b985b308ba 0x2dc424e80fb0ff6 0x231c18c81d5099a 0x50c09d84bd007e))))) (q (q (q (q (w 0x347c21c8421035a 0x30c421781b3036a 0x1e2c1b985bc807f 0x7563f187a50e3a) (w 0x1e3c3c28013087d 0xec0f6443f8e2a 0x312440589410f5a 0x1e6a01dc1d5087e)) (q (w 0xec41887ef1892 0xc5410280fb003a 0x145419d851316e2 0x163446384ad0632) (w 0x16cc18f82d70a96 0x50424e803f175e 0x10840d681430276 0x347c21e84390882))) (q (q (w 0x30c421781b3036a 0xfe49582f28077 0xee01d82c90b31 0x6b617a845d15fd) (w 0x1104392871b118d 0x75625688c68367 0x1c720f6c563153d 0x6343f543198532)) (q (w 0x10fe12686fc887b 0x1fba25ec1ad0c59 0x3263f087e30192 0x1cac397844d0e4d) (w 0x13864578408899b 0x2aac6ef80ef0f85 0x2cc00981430096 0x76c61a8bc30a96)))) (q (q (q (w 0x16dc0d88289008e 0x237c11240ef8562 0x3be059814301de 0x203c41b8e5b105d) (w 0x3a4a112c7ff107e 0x3be5e1814101de 0x164c5158ee30c91 0x113c08f810b0212)) (q (w 0x3d1431d44f58276 0x256c00b874b1156 0x50c09d802309ea 0x10bc1ff89650a36) (w 0x127400980ef0a2e 0x25944ac82250a46 0x16a400983ff0812 0x30d4146828903b6))) (q (q (w 0x145c27181b10562 0x285227ac0ef085e 0x2cc0a184f50152 0xac461a8439071a) (w 0x13d6077842f0362 0x7427bc0131d29 0x5ac18b44ff8a36 0x4ec513858f0016)) (q (w 0x13fc1f645078286 0x11c02244ff8026 0x13d4663851b09fe 0x144c1aa82b10282) (w 0x65c18a833a808b 0x10bc15880b309f2 0xec0ca419781de 0x50c0088039144e))))))) (q (q (q (q (q (q (w 0xc5a01cc2b10166 0x6e401d81c50b1e 0x64c1468039009e 0x50466385b30a3a) (w 0x3bc22082b10166 0x73201cc045032e 0x1efa027c23306ce 0x6563e787d71c4a)) (q (w 0x13c6d587c30f76 0x10840098143142a 0x8e408781ce809f 0x30d428e815b009e) (w 0x202a027c28d0512 0x204c40687f5035a 0xe34011804e8373 0xe40da81b1186a))) (q (q (w 0xac405981430276 0x65c077842f0872 0x28845c74023808a 0x76c2a580c88073) (w 0x30c146828b113a 0x231c01c87e10ca2 0x50c3f187ef0f76 0x10bc21082b10166)) (q (w 0x19445b280c4809f 0x1d42cc40c986e6 0x5042b78a27095a 0x4c01184390166) (w 0x1d60778143118e 0x4c3fe81df1a91 0x227414680c30ca2 0x13c21082b100ea)))) (q (q (q (w 0x4c02281970046 0x21fc6a4407581de 0x102433688d3037e 0x1d43bf883900fa) (w 0x13c28c84210562 0x3bc02281970046 0x13c2178a5f0026 0x4c07780450046)) (q (w 0x1d40ca87c280eb 0x8c027842f0842 0x4c0778045032e 0x1d61d58db2809f) (w 0x13c03a8039118d 0x10bc05981430046 0x34fc463402381de 0x1f5c06487be8073))) (q (q (w 0xec01c87c31472 0x142c2a5850f0a0e 0x8c25384fd17b2 0x50c0778421085e) (w 0x8e15880b30026 0x41c515809b199d 0x6c41978d1f1be6 0x8c440837b0646)) (q (w 0x96c37440238562 0x92c74285d08073 0x62c1d6403b848e 0x1d604781e4809f) (w 0x132204dcab90731 0x121a064c3450696 0x412077c17502e2 0x24240f68e51043e))))) (q (q (q (q (w 0x11946f541058c46 0x188c3ad82b682e3 0x1eb20c5ce89036e 0x1e5a0cac7af08ba) (w 0x304451241979a42 0x131c33f89b68363 0x13841ac83ad07fe 0x222c5ae41b585ea)) (q (w 0x4160db8104838b 0x36dc01982f91315 0xd64064837706e2 0xc944c4845d1a92) (w 0x19b420489d9115e 0x393456441b7880e 0x2941ad41cd81b2 0x1c9a0f2c0e903bf))) (q (q (w 0xae210fc8350552 0x3b3a119c361004e 0xe2425d4239800a 0x144c6cb8239096e) (w 0x20846e087f68473 0xade23a846f100e 0xb2428b850d0471 0xeec390423983ca)) (q (w 0x101217cc675102a 0x30fc2d941a38346 0x152c1bb8335131e 0x14cc29b81df01ae) (w 0x11740778293041a 0x1fd43fe81c909d6 0x7400c87fb0f7a 0xadc20489d910da)))) (q (q (q (w 0x146c2028993044a 0x1040f285170026 0x35fc11940ef86aa 0x77c27582930b6a) (w 0x7c15c431580ae 0xd4419f82338466 0xae600285b50b66 0x18e415c82930769)) (q (w 0x8ca15cc01307da 0x35c06182f9063e 0x68c2a582b903be 0x101c33682c901de) (w 0x4c2028993044a 0xd5402081e50a2e 0x2ea40228a4081df 0x139c36540458712))) (q (q (w 0x21146bd844d054a 0x211c18a854b008a 0x77c06b872d0746 0x1f5441888011072) (w 0x8e411280ef0eba 0x1a841f686390592 0x10144c982b70896 0xd5402080130a2e)) (q (w 0x76c36e404583ca 0x143428982c9008a 0x3be0038d82808b 0x77a0f2c3e70bf1) (w 0x1c002895b19fe 0x2554240823283bf 0x4c22881c9048a 0x7260f2804503be)))))) (q (q (q (q (q (w 0x10bc21884730589 0x77c1f686390392 0x7260f280450026 0x3a04037806b0339) (w 0x11ca037c1fb1542 0x35ea0efc293051a 0x34ea02fc4e500be 0x79612a82590afe)) (q (w 0x12945f782091cfd 0x15342e285831bd2 0x13b430281e509de 0x118413d86a112ca) (w 0x1c3c391844b07fe 0x153418085c50e32 0x285c1f1869a8413 0xdc41b787210e3e))) (q (q (w 0x19e422f844506d6 0x13bc5f785d7071e 0x1c94230827b041a 0x1c6438787230e36) (w 0x153418087290b8a 0x16142c081750072 0x8042a6844d0b8a 0x15342e2851f099a)) (q (w 0x2b7437441758e5e 0x112c360820907ba 0x1cbc2e2817507aa 0x5d2100ccd302eb) (w 0xe41df83d5178a 0x1ba20bac72f0402 0x366a01cc0390816 0x91c34f4201823a)))) (q (q (q (w 0x2ce4295855c8413 0x12444ec81dd0996 0x22c1cb83ed0bc2 0x139411583490536) (w 0x1a7c12583490312 0x22c1cb83ed0c72 0x1d84272822b0536 0x147c0d088250fb2)) (q (w 0x18e410487b51076 0x1ed428f81a107da 0x1fc42878ce68117 0x1ed413980f08313) (w 0x229431284568343 0x234c44487b283bb 0x142441f42098812 0x822112c5131b9a))) (q (q (w 0x1dfc11288390026 0x4c47983ec8413 0xc5c0a4877f044b 0x9343cd82450412) (w 0xb1c384825b108a 0x82600983ed0c72 0x8243eb88230309 0x48406b8da68457)) (q (w 0x268c15487b30e5a 0x1e6c250822b108e 0x18bc1048845049e 0x330c15a80130896) (w 0xd2c27841218412 0x8ae06a85fa8413 0xcca119c265047d 0xdd211cc1930046))))) (q (q (q (q (w 0x2b046ea8c0702ba 0x482125cd230512 0x146c09042658a1e 0x96c1ed80008243) (w 0x9940908dce84e7 0x996217841c8243 0x2c9213dc5130df1 0x112c2a586a11726)) (q (w 0x17141f283d5089a 0x1be42868707093e 0xf9c38586f70e02 0x16fc02f42a58e06) (w 0x388c1f3870b0e0a 0xa9438687030df2 0x17e13d86f90a2e 0x1424383427b86ce))) (q (q (w 0x142c69342a584f6 0x39e41f6405f80be 0x9ee13d87068573 0x1692162c2810b6d) (w 0x78c596829b0722 0x25942c0829f0a66 0xffc22286c10d9e 0x1c342df854d0896)) (q (w 0x1bac090845d10e2 0xd0c37b87010dea 0xfb214fc70b0e06 0x1c2c38685bf1d22) (w 0x2d6a163c3e70de6 0x9142a483c5047e 0xf54251886b03b6 0x1bbc2a580130526)))) (q (q (q (w 0x13ec287848d0b6e 0x1bcc14f82c7118e 0x1c1451083e507aa 0x1c2c02f82a50ce2) (w 0x1c0437b827b07ce 0x2a841e284a8853f 0x4c4358b5b048a 0x21c4287848d0a96)) (q (w 0x28841f283d5118e 0x1c2c02f82a50ce2 0x1c0437b827b07ce 0x36fc5ed42c7853e) (w 0x14cc0ed849885f3 0x91417c812108ba 0x1c0c1ff886b12ca 0x1c2c38685bf0e0a))) (q (q (w 0x2d6c43542f98a1e 0x1c2c38685bf05f2 0xa7c13d805f07aa 0xbe61f382c7054a) (w 0x76c3778b5b010d 0x48456385430a1e 0x16fc17c854b0a9a 0x9ec14f82c70e1a)) (q (w 0x1c2c152805f0ce2 0x1434034405f87ce 0x4846f68451010f 0x1c2c02f854b0a9a) (w 0x17c704427b8ce2 0xaa45cc86e8853f 0x17c22586cf053e 0x1c2c38685bf04f6))))))))) (q (q (q (q (q (q (q (q (w 0xa7e579827b8a12 0x2a413585090109 0xbf403485651526 0xb942588ba70b26) (w 0x1bdc380829f016a 0x142c286827b00be 0x11442178086810b 0x6da043c05f010a)) (q (w 0x1bfc37a86eb0026 0x1bf421087030242 0x2fa428487050df2 0x11442178087118e) (w 0x21437b870100be 0x21402f8bb4816b 0x1c045c7892e836f 0x2d402f80850dee))) (q (q (w 0x346a042c087036e 0x21e04287070a36 0x1c1c1e8830b1a35 0x384376805f010a) (w 0x30041d840b59452 0xeac0a78d6300b6 0x30042688702836f 0x1bbc009800700b6)) (q (w 0x2d408c81b70de2 0x6de02f80871452 0x4640db814f0dd9 0x2d6514805f016a) (w 0x349a0a7c0531a35 0xeb438141b7810a 0x60c0db86f90a2e 0x53c6b786f1065a)))) (q (q (q (w 0x1bbc05a800501ca 0x4c0428707010e 0x391412b86e8810f 0x1bcc02f835d0e1a) (w 0x75449a405f810e 0x4c2614087820a 0x19cc6f68068816b 0x1354090414f8a36)) (q (w 0x7566328120836f 0x1e6213dc0f91a31 0x106a14fc707011a 0x333409042a5885e) (w 0xbe62a48120858f 0xbe217ec42f11bd 0xc061b5845b0a5e 0xb6416f83e70829))) (q (q (w 0xc2e451812085bf 0x48218acd810241 0x39c2fd432d8a86 0x62628d8188865f) (w 0x13244c4859f0889 0x4c192840913b2 0xcd65fc81208667 0x1112160c0130581)) (q (w 0xcee00983730a9a 0xd0e00980830781 0x4821a2c3810241 0x7dc09041f583ea) (w 0xd262a2812083ef 0x4821a5c4650241 0x14a410143519116 0xdbe294838c8407))))) (q (q (q (q (w 0x16121b8c5630241 0x4c2c443758026 0xdfe1bf812086ef 0x4821c0c5290715) (w 0xe140904387870e 0xe2e29e8120870b 0x16921c6c0130a45 0x7ec090438f8026)) (q (w 0x7fe0ff812083f7 0x273a0fec1fd0241 0x14a452b43918a52 0xe665508120872f) (w 0xf021d6cb130241 0x2c2409043b18026 0xf065308120876b 0x2d8a175c2eb0241))) (q (q (w 0x4c22543dd8a52 0xf9600983fe87c7 0x4821f6c0130811 0x1b9c09043ff8cce) (w 0x101e4258120880b 0x482204c52916bd 0x1cfc090440b979e 0x10e65c08120882b)) (q (w 0x1b92225c5291715 0x14a4537444d8026 0x117e610812088b7 0x265a1f5c52907d5) (w 0x14a463c44658026 0x123629489c6890f 0x482248c75b0241 0x14a463444a19866)))) (q (q (q (w 0x12960098b9a8947 0xaea211c5290845 0x30bc09042bb8026 0x11160098444894f) (w 0x482256c9270241 0x37cc09044b79bda 0x130e2948dc88977 0x482263cac70241)) (q (w 0xbdc09044c99102 0x132e2948d9085ef 0x482266cb750241 0x14a42b944d19cba) (w 0x13862948c0689ab 0x2602272cbd70241 0x390c09044e78026 0x13be682812089db))) (q (q (w 0x482278c6230241 0x3a2409044f59212 0x13f6740812089f3 0x48210ec5290439) (w 0x4c25f414b8296 0x131600984c4897f 0x28ea269c01309a5 0x14a45d644ff8026)) (q (w 0x147e00988648a0f 0x1ea282c0130a09 0x14a4102407b8a52 0x148669c8120840b) (w 0x482291cf230241 0x2e54090452b91fa 0x14c60098f548a5f 0xf3a29ac013191d)))))) (q (q (q (q (q (w 0x14a41ab43cf8a52 0xece29483b286af 0x48229cc5291b29 0xfec090453b98da) (w 0x1a6034812087f7 0x4821bdc37b0241 0x3a8409040898112 0x74e00981d28a7b)) (q (w 0x1aaa018c0310241 0x29b4090453f8a52 0x150e2948b588a83 0xb22a2cebd0241) (w 0x34f4090402d8026 0x152665481208a8f 0x48216dc2db0241 0x149409045538c96))) (q (q (w 0x155e009893a8a4b 0x5ba134c01304d1 0x2f4c090416f8026 0x82e10581208ab3) (w 0x482133c01304cd 0x5f409040418082 0x8d611a812082fb 0xc6a2aec5291c19)) (q (w 0x674090431b8a52 0x157e2948b84833b 0x6022b1c52917fd 0xc8c09041818a52) (w 0x31600980c48647 0x12a083c1070241 0x3fc090404b8a52 0xc26184812081ff)))) (q (q (q (w 0x48218ec31d0241 0x126c090406780ce 0x3ce00980f28937 0x482206c0130819) (w 0x12ac09041ed83da 0x115622a81208957 0x12d2254c4a90241 0x4c02744b58026)) (q (w 0x5c60b88120809f 0x68a0dac0130369 0xada0d1c5290026 0x14a407742b78a52) (w 0x416082812081df 0x4820e2c1c50241 0x14a40c745659526 0x62e0c58120831f))) (q (q (w 0x8e2037c06f0241 0x14a412542398a52 0xae600982b88497 0x482043c0870241) (w 0x4c1534121829e 0x53e44287b08027 0xf9c153cb5b0569 0x58c01483bd114e)) (q (w 0xaa294c055000a 0xdbc03484510786 0x3a428d8007141a 0x154053852919d6) (w 0xac55582a68057 0xae02a80a7114e 0xa0414289030495 0xac1e08d0f0046))))) (q (q (q (q (w 0x145428780a719d6 0x164c136402b8a52 0x135467686030172 0xf046878217050a) (w 0x14642878ceb0482 0x29c08b88a70a52 0x141a05cc02b00aa 0x6ae0e781ab0ac2)) (q (w 0xe820e7ca0d06dd 0x113c5ad807b06a6 0x73c5738aab07aa 0x6ac0c9804d0a06) (w 0x14642878169000e 0x1454002851b0682 0x45c05c88a70a52 0x3a40158055014e))) (q (q (w 0x2bcc153402b99d6 0x229c05c802b00d2 0x33ac074851b00aa 0x13619284428057) (w 0x1ee212850100f9 0xbe41b5803f0771 0x245c3a183250186 0x4c428d8515002e)) (q (w 0x384072802b025e 0x2e612680f2807f 0x14e40548a29185a 0xa4c01f80e90a36) (w 0x146401580e101ca 0x384200812f0512 0x28a201fc0e50056 0xa241498cfb0172)))) (q (q (q (w 0x3434616803f05b2 0x5a601580e101ca 0x20c514824d0761 0x5a40ed8cfb0357) (w 0x3434616803f05b2 0x5a601580e101ca 0xec433689d90099 0x28a4126807d07da)) (q (w 0xa1448e82f90106 0x1d0c06181690306 0x146c28a8017122e 0x30b401f82d90262) (w 0xac07080e51a1a 0x117428c862c807f 0xc942af818302de 0x146c3a18227007e))) (q (q (w 0x31342af41698056 0xfc01581690e96 0x6ac48e4169844e 0x4b20d5c1db025e) (w 0x6ac14882f905b2 0xac098803f02d2 0x5a428a801682d3 0x88c04041698056)) (q (w 0x1cc05b83a50202 0x344467d4073879a 0x28408c80818396 0x2de015803f02d2) (w 0x7fc253838500e5 0x1ce2039c0a118e2 0xac04041019a1a 0x40401f80a10232))))))) (q (q (q (q (q (q (w 0x482040c02b016e 0x26c4081816d0b5a 0x17ec028802b068a 0xa341488f3d0946) (w 0x2de01f80810332 0x17ec028811d02d9 0x3cf40cc828d0522 0xae015803f0102)) (q (w 0x3c67685530169 0x4428d84490ce6 0x2dc60e84a30132 0x3cf448d80510526) (w 0x664146802b0562 0x2462007c03f0102 0x2464095402b81aa 0x39ba01fcceb123a))) (q (q (w 0x1fac040c3ed08ba 0x19c407f40b78fd2 0x27641f640d5846a 0x324c10880c481ff) (w 0x40e0ec85e103c6 0xe32090c49f1b11 0x4f421a416988e2 0x9340f383b082db)) (q (w 0x10320d5c7070f32 0x33427941cf83ce 0x1e243c984968423 0x1e7c1548460842f) (w 0x10841f3879d042e 0xfa45ad42178e2a 0x88e3ce83d5077e 0x2d6c11180010f3d)))) (q (q (q (w 0x1e7410b83d507d2 0x340419c400187ce 0x14fc22d879909c6 0xfdc1fa8ab9118e) (w 0xf8c35087890f26 0x1bc405782b4842f 0x1f43308c09042e 0x40b983d50f1e)) (q (w 0xf3c55c86f0815f 0x1e4c3ce845b04e6 0x10bc00081730f12 0x7442db4217815e) (w 0x1e243c98a27079e 0x85c00080af085e 0x1e7c1dd87148003 0x2d6a000c001015f))) (q (q (w 0xfd40d84217823e 0x40d8c7890f26 0x8d608e8d748447 0x3024125c8eb07c9) (w 0xce65128000850b 0x1e7c3ce8b5b077d 0x88c19c84411a86 0x4741ea87890f26)) (q (w 0x6c415340018002 0x1e4c08e8d431732 0x68413b41b18f12 0x88e12682b48343) (w 0xfb20d9c1b30b71 0x18bc2ab433990da 0xd4e61b81d88683 0x3342ab829914f9))))) (q (q (q (q (w 0xe1640687290f5e 0x28b21c6c151131d 0xeb42168bcd058a 0x7541a283e71442) (w 0x163c1c842c588be 0xe9607284a28723 0xad21d8c2970d79 0x93c16043bf84b6)) (q (w 0xf3e47d82f28787 0x23a21fac2851011 0x794546442d885e 0x60c23241e587ae) (w 0x108425c87e687af 0x145440d88e90a36 0xccc28d87e6886b 0x11741b984350eca))) (q (q (w 0x146440d87471c6e 0x4fc0a28515001e 0x11f426388090286 0x20c1fa443588ee) (w 0xe5c02283d5148a 0xccc0ed88270fce 0x38dc22e8e5b0676 0xdcc3b2847905de)) (q (w 0x1d1c1f289651012 0x131c09f81450286 0x1c92199c47708fa 0x12e42108425144a) (w 0x10d419985170fce 0x1d1c40483730eca 0x131c09f81450286 0x792199c47708fa)))) (q (q (q (w 0xf541cb88270986 0xfb4226885912b2 0x1f9c40f8e3707ca 0x206c28985090a22) (w 0x1d3423c82ef0666 0x1d1c3b288090f8a 0x131c09f81450286 0xe5a0f2c47708fa)) (q (w 0xbbc17688270742 0x1094154846108f2 0x794054861d0e4a 0x50c0a2813f0eca) (w 0x11dc23e84c71012 0x11f40e885b283cb 0x20aa0f2c1e508f6 0xa4c14d82990366))) (q (q (w 0x3c423d847d05d2 0xba612280f28367 0x7940d9c1b30f55 0x6441fb8e5083cb) (w 0x209c0f787928323 0x146c00e42ed8322 0x7960f282ec8667 0xa2c1b581db0189)) (q (w 0x1c9421880df1a96 0x130c07882930552 0x4fc0d9842d0eca 0x12dc5038143028a) (w 0x37e23b81e508fa 0x89c0c881ef104d 0xbbc58083808323 0xbbe2188d4a85db)))))) (q (q (q (q (q (w 0x4fc21683bb0ec9 0xbbc39281450286 0x131c15a824505da 0x6443c9847708fa) (w 0x37e0d981e501be 0xeca09fc0ab01dd 0x92c1b441438156 0x186030807c828b)) (q (w 0xd820c8c371082d 0x1b3419f41b3943e 0x189461141e586c2 0x47c732845908ae) (w 0x37c03582d9015a 0xbbe10b82b485db 0x12b40f685db0aa5 0xdbc1a6844705de))) (q (q (w 0xe741b081b30ce2 0x114408e810d0a2e 0x2641e283c908b2 0x6ce06f806b05b2) (w 0xd84228840f03c9 0x7941ea814483cb 0xbb40028057004e 0xdac04181b302e6)) (q (w 0x11cc07840058a26 0xe042178041004f 0x114408e839d19c2 0x2a4035835508b2) (w 0x12045874145800a 0x1d920d9c0df066e 0x23440ef8421084e 0x4d409c80170c7e)))) (q (q (q (w 0x43464f841d026e 0x6cc1b0810f00a6 0x8d428d830f0a1a 0xe0402085170a26) (w 0xd540a28c230736 0x2a4052806b05b2 0x46c1154005800a 0x43e1b78068821b)) (q (w 0x23120a2c0df05e1 0x37c46341b381be 0x79606f8a2083bf 0x289a176c0df15e1) (w 0x37c55c42ef81be 0x2606f800885e3 0x102a187c0df07c1 0x37c03f433b81be))) (q (q (w 0xd3606f8c1680ff 0x37521b0c0df1871 0x37c012436f81be 0xe5e06f84ec804b) (w 0x30321cec0df1a85 0x37c04443b381be 0xf2606f86248113 0x11b21f0c0df0a89)) (q (w 0x37c30543f581be 0x3f606f80fc8817 0xa8a0c2c0df0309 0x37c0a342a381be) (w 0x60606f8180828f 0x26a0ebc0df03ad 0x37c0ee409b81be 0x103e06f8d0683bb))))) (q (q (q (q (w 0xb12043c0df010d 0x37c6bb42c581be 0x97c012831681bf 0x6340b741418282) (w 0x1e8416982cf003a 0x2c9c0028ede882f 0x32e065807c884b 0xee2213c2cf059a)) (q (w 0x10b616882cf1cf6 0xb3416983390915 0x312c3b5443582a6 0xb3428587c90a1e) (w 0xd9c3e8444185a6 0x1f2428b87b90882 0xce457f4435886a 0x10d621a876a8887))) (q (q (w 0x10b2223c3670f71 0x1f4030866d0106 0x10d2224c2d1059a 0x11043e884470a36) (w 0x11060348af2886b 0xb2c0f28f3b1459 0x117e21a8787068a 0x185c1e4806707bd)) (q (w 0x117c2038913060a 0x1e1c1658345168e 0x25d41db42cb886a 0x1f7428587190fa2) (w 0xb3c210842f0862 0x372182c7cd05a6 0xf5416882cd0496 0x1ef4288830508a2)))) (q (q (q (w 0x146c223424b8596 0xbfa165c50f0fa2 0x1f7421783b509c6 0x1f3416982cf156a) (w 0xb4c166844285ff 0x32c3dc43058f92 0xed616682cf0a26 0x1e1c20b842702f9)) (q (w 0xed43e682cb086a 0x1f6407f82fe82fb 0xed40be87d1060a 0x1b5418740ff8496) (w 0x1102125c371020a 0x1e1c02080ff06aa 0x30c2ac42ff886a 0x19b416083b90526))) (q (q (w 0x2ad434b86950c72 0x91470980230fba 0x1bc338849505ee 0xb4c16787cd05fe) (w 0x1f4407f87c105a2 0xbde21a878702fa 0xaf2174c29305d1 0x4f409d852101b6)) (q (w 0xba457b823d0976 0x1bc26e84c90a82 0x145428881fb01fe 0x5f421a878705ee) (w 0x1e1c0fd8f0c81b7 0x344a09dc0db086a 0x14440b58029046e 0x98c06d82f70a2a)))))))) (q (q (q (q (q (q (w 0x4ee21a87870276 0x36c09d80a90485 0x36e21a878703f6 0x20c49583630339) (w 0xb3c166806105e6 0x1f0421a878705a2 0xd2c3e6413b81fe 0x276457f8ab50f92)) (q (w 0x30c1dc866b10da 0xb3c166819d0296 0x5f43e882d105a6 0x1f6421a878703f6) (w 0x3fc3e087dd01b6 0x1e1c09d87bd0152 0x2a43c3413b886a 0x1843de413d886a))) (q (q (w 0x20c16882cd027a 0x52e24a83c0827b 0x185c0a382b106f5 0x59c0a5845509f2) (w 0x7ec11f81790276 0x10d43c3813d0782 0x127c576851e8297 0xb34034814b0f92)) (q (w 0x52406d87d901fe 0x4f411f82450782 0xd5421a878703f6 0x398a06dc17d0fa2) (w 0x10ec264837b0046 0x4ec07f80db00de 0xf040fd823f02f2 0x10421a8787027a)))) (q (q (q (w 0x1f3206dc4350f0e 0x112420b813b8a26 0x1ef407f87c101b6 0x14c3dc413d8f72) (w 0x52e28987b880a7 0x19b41dc80c3111d 0x185c26780530d2a 0x52c3e684ab031a)) (q (w 0x1e8416882d3059e 0x4f407f87c101b6 0x1ee421a87870392 0x1c6414c853080a7) (w 0x10b401580c30cda 0x36c3d080a91e7a 0x4f43dc80ff0f82 0x1dac015c4350f0e))) (q (q (w 0x1454255414b80a6 0x59c0a5861682cf 0x1e1c0e480530ed6 0x14e09e87b9086a) (w 0x1ee409d80db082d 0xc24522402b8056 0x16402b861703fa 0x1ee421a87870152)) (q (w 0x2bfa015c02b027a 0x30c3e483b90eae 0xb3c166888f0a2e 0x10d43c382d105a6) (w 0x3fc3e0817d0fa2 0x14c3ec813d0f72 0x5f43e883670056 0xb4416680608057))))) (q (q (q (q (w 0x10d427b878680a7 0x20c054855080af 0x195432788eb00ae 0x15e16782cd06b2) (w 0x1bd202cc4350f0e 0x15f405887d9095e 0x19842a580dd056a 0xb34029807d088a)) (q (w 0x1e1c01582d105a6 0xefc37a4053886a 0x10941f383e90fb2 0x1643dc80530f7a) (w 0xf9c2c940538ed6 0x14343e88aff0fb2 0x152c33f884d093a 0xb4c166844507ca))) (q (q (w 0x14c3e4802b05a2 0x1e1c02b876a80b3 0x15e02c87b9086a 0x15ec24e85930fb1) (w 0x19fc06e884d07aa 0x11141f286610a96 0xb4416982cd00fa 0x1ef402987c90056)) (q (w 0x1142015c2cb00ae 0x1a4125405380d2 0x1661c4800880af 0x2c61bc82e30835) (w 0x119206dc24d01ed 0x79206ec1830526 0x19e1a28067142e 0x210200dc01b07d9)))) (q (q (q (w 0x16207fc79903de 0x13641ee40598282 0x4f624f83768277 0x2ba20a5ca5106b1) (w 0x47c14f41678056 0x241b78d2482d7 0x3ac076863e8013 0x3b60a780f281d7)) (q (w 0x2a7c0fb8e6504d5 0xe3a0bec3490b2e 0x5f40fbc54b079e 0xf2439588430542) (w 0x5421882a505de 0x38c20d8421145a 0xa920bec7b1070e 0x210a11bc38701c6))) (q (q (w 0x1ec423482370572 0xa6c0fb4237844e 0x210c1c381fd0692 0x1e640be823683ef) (w 0x10bc0fb87b082fb 0x5f4071841b0842 0x137c17c417d870e 0x5f400a800706a2)) (q (w 0x340718387083e 0x19c428c89fe83ef 0x1c1a881f705f2 0x38c1c3817d002a) (w 0x1294395417d801a 0x34071863c83ef 0x540038d1900e2 0xcca11bc0e3001a)))))) (q (q (q (q (q (w 0x20dc41784bf1d86 0x107c18f817d01f2 0x8dc28b80e300e2 0x92e0718922846f) (w 0x54003800d18b2 0x704123838c8573 0x207415a84ff037e 0xfb446983e30c5e)) (q (w 0x20dc15c801d0056 0x7e43cc805d01f2 0x6fe0718071046e 0x7e61f688d30cad) (w 0x342c003801504f5 0x14540718071001a 0x1c400681bf1a16 0x4c41b41bf81c6))) (q (q (w 0x92e035824a846f 0x9ee03881d11565 0x92c28982370039 0x7e2125c27b0f62) (w 0x92c07c801d1d86 0x27fa13dc51b01c6 0x146c13d800d037e 0x3e6071824b01f2)) (q (w 0x27b2125c1bb0cad 0x9ee1f688d3154e 0x9ec00e8b5d1a15 0x9ee07180f9001a) (w 0x1464247816b00c1 0x34003805b02b6 0x3e41c187ff06d6 0x329c03580e30226)))) (q (q (q (w 0x20da035c1bf04f6 0x24c57540f988ba 0xf8c31781f682d7 0x4740dfc06b0f62) (w 0x20c0d541f79826 0x3354071811d0226 0x5f403587b103ee 0x34c076406b837e)) (q (w 0x8fc12280071e72 0x1b6049816b00da 0x2aa42f98157149d 0x59c0b8882f1202) (w 0x35241938321106e 0xdb4336886d01ea 0x8440e9807d07da 0x1743f680bd0ffe))) (q (q (w 0x30c407881d0eb2 0x1c79c87b100c6 0x5ac069872b00d6 0xac669806d0f32) (w 0x134c2898ec280bb 0x743d882a10186 0x1740f981b31086 0x1c79c8015023e)) (q (w 0x1760b580d30e56 0x3342ab887d09cd 0x18bc137872b029e 0x9342ab406387c6) (w 0x174111870680db 0x12b4266826c8127 0x24c1008798817b 0x27c031880e8127))))) (q (q (w 0x1b2031c06b0126 0x17438383e30c5e 0x18c3cc80930e56 0x27c31a884080c7) (w 0x2e4079879904b6 0x1c1c14582930566 0x18c3d880e100ba 0x88c3cc4093857e)) (q (w 0x1c049885f019b 0x174383800d002a 0xa12006c0630f62 0x1ffc041880f163e) (w 0x3408e861d0142 0x1ae03580630f62 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,119309226369078),(1,14765719705),(2,14161666199),(4,76471457997162163891142791),(6,131951865520240),(7,14429937839),(9,7181131823),(11,1053922586415644778),(13,9150666050928169631791),(14,1425454),(17,139100771770541),(18,6899911046515666509959),(19,16912957596),(21,67),(22,11142887389289694806063),(23,12765664863547799822362),(24,107214867447922),(26,1139547609419415733),(27,1035941176275222675),(28,930978063257944152151251673116),(29,7870322672225898957079418149060642),(30,103367400792108542871592982),(31,7932888173449453944978),(32,102816619053134),(34,963884132261617799),(35,1121499123834839191),(37,1103501769634365555),(38,7343088965789655503642497999257626),(39,463903200903553035),(41,981903480452661362),(43,626472924402985976223178965106),(44,1121499123834781831),(46,131951664193648),(47,14429650968),(48,47834259308566),(49,131951261253691),(50,116560246309013),(51,8670960626972464005234),(52,995415378846400626),(53,131951261278320),(54,1441184320042803225),(55,8338910223695779127410),(57,968376734557823090),(58,11437373171306787553299),(60,8855473083357954695207),(61,4612167953620597448730),(62,428),(63,139104932610208),(64,517973337956999210),(66,132505580797976),(67,9335174024612338483314),(68,6936818041063652671602),(69,74962034730071763123576887),(77,1139531115939774617),(81,8486470661088258408595),(87,138550680191030),(88,8486488680436583743642),(89,139101979762861),(90,136351656902716),(91,70730646877534465519370282),(92,4026982425),(94,76472896852210410891444338),(95,65289927314005958895829145),(98,63779392602162),(99,14497112150),(100,199018786078797),(101,5302206534),(102,131953610063897),(103,122407096840672632358789126),(104,616567892931419408538531381442),(106,75264524655616365983866994),(109,21475287065),(110,12684976175),(111,995415928736506050),(117,8855423546513719083120),(118,1080966175620202552),(119,6863013050369096867955),(120,60),(121,491576),(122,1558296054712582170),(123,2621496),(124,8855491060922825105507),(125,14362820694),(126,13020405913),(127,136355549462640),(128,968354193495605302),(129,4243233067197262110767),(130,1139547609688113266),(131,842273745229897842),(134,96217804775563),(135,66801195282514881545879698),(136,1080977170467594295),(144,108203325485551235583762470),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,124804368777350),(153,14905419600110310195234),(154,873791246241448070),(155,873793445264703622),(156,873797843311214726),(157,626472621396740794924316057715),(158,13872496541113814548536),(159,7932937721842857205875),(160,1121499123834855559),(161,8043748803868984664179),(162,116561924391106),(163,98967590600871),(165,6774572423133676802713414434701318),(167,1080966175620202557),(172,10846928735012546469894),(173,1080966727188471920),(180,7464223873909382567510261274869794),(182,9335174029561080242357),(183,58830449360938),(185,14362787926),(186,9150287690829002579996),(191,9298212941231439978587),(192,9335110966519497171059),(194,16980131993),(195,6912663599),(196,16644431992),(197,76473745587108477003858034),(199,950359589014364275),(200,76473745650164371560136818),(202,8634112156672665083962),(203,8634112154473641828406),(206,842273745968218226),(207,1053937981860438154),(208,777501304934764180010028122139),(209,70730646931578211273465906),(211,9335174029561348718773),(214,886401642377635721902182555727),(216,12215099446),(218,3948067150369521066031),(219,9335174026812032729202),(220,59487983428382150590640564383324520527),(225,121510397894811),(226,581890458266250536891381235826),(228,136903090692231),(230,120407261945991),(231,4243233054552609906714),(232,189),(233,50583642456090),(234,1017933926738837618),(235,1139531116678054082),(236,432),(238,120409543671961),(239,139103053611202),(242,119311441690818),(246,1139547609419292786),(247,991287),(250,102816485367922),(252,1425450),(253,102816619585650),(254,100617327632498),(255,102816350888050),(256,12282208403),(257,819754100241612915),(258,569508639911113083534869594227),(259,15436898479),(260,307042076882518938999410982946),(261,132503701987442),(263,1819518574713471015),(265,9335151500564874297500),(266,126034796609696959604080660),(267,136351656976441),(269,7018293144695921571928420030791706),(270,623997044287575753677247668339),(271,1135033560404377661),(273,450585),(274,385062),(277,96218006134923),(281,1121496924475826326),(282,1794205),(283,1080992560946044975),(284,1139513521807401075),(292,7626800098753644282063944331755574),(293,20267261994),(297,102266796220470),(299,483357),(302,102266796474422),(304,824256599686324359),(306,139102919409818),(307,48384350666774),(308,463919145969901590),(312,1116992773615460380),(313,1139531660124676121),(314,7505387856700126030729720984199195),(323,1116994974383554617),(334,968380584526274698),(335,8855256894083166822423),(337,9187514494832977969346),(338,139102919475354),(339,16644489368),(346,56),(347,1666451723256750181),(349,517972787932479526),(352,21475328056),(353,972895730502393991),(354,68312389459530162814541938),(355,9298276030114432434290),(356,185),(362,11142657677118979563562),(365,16376160370),(366,1769969634775760962),(367,1121522765482541251),(371,7932942225992777425031),(373,1139542662825287794),(374,9187577558973267239112),(375,136903761952962),(376,119310703411353),(377,416),(380,124258908258418),(382,16980336835),(384,97863179329587),(385,932356187030143111),(389,1139547609016713330),(392,1441220608355950647),(393,120410416005259),(394,9298276030114096889970),(395,1121499123901980838),(396,927827290380279867),(397,7505070978810781986970028349177906),(398,896319142465953906),(401,102816619323506),(405,1540278906820018198),(406,134155586650226),(407,120408268603531),(408,129207314784410),(409,1695790),(410,842266599142613106),(412,359),(413,76473745555581632492617842),(414,1053955576194228362),(415,1053962173263995018),(416,226503355203613),(417,83016886444082),(418,120410953375858),(422,118760679162013),(424,7158178972145177116786),(425,385066),(427,9335169526510470668403),(429,113809789468807),(430,1024059),(431,62126165450790),(432,9335038905077571535002),(436,1540279456911474710),(439,842273747646120104),(440,139104933027954),(442,1693419988130136120),(446,113810192146567),(447,120410819158130),(448,963886882650996851),(450,579421831705618386133667217463),(451,120410684416114),(453,134704335839346),(456,1103501218133999731),(457,921139219441970303187357696050),(459,986406526230118514),(460,1017928977057505394),(462,136902218088605),(464,119311441690744),(465,175930249977885),(466,842273197621600371),(467,102814740168732),(468,68727262109725),(470,9298276030116244635762),(471,8486488680436113793171),(472,33798608172834084806772845579677294219875745857570),(473,98967590625448),(477,1024029),(478,972895730300936330),(479,991257),(480,842273746773524594),(481,175929981108279),(483,139104597401805),(485,563016481458978920),(491,11476107311),(496,8043744285425212391538),(497,413),(498,420),(501,9187460451637516640371),(502,424),(506,1085486271882133698),(509,968376736503914610),(510,136353267761230),(511,124259646742642),(512,7158178969948368552070),(514,124259109585010),(516,579422437386274564424498511987),(517,8080516178031825715357),(518,481917599077490714),(519,136903896088736),(521,21475827753),(522,9003029041347177382002),(529,9298280537015010918515),(530,127008090284239),(532,8597218685024632193230),(537,2621500),(539,1139540462795194525),(540,76472675608380615521681522),(541,1139535512979595432),(542,8634004010904221769771),(543,981868287690743863),(544,1121516168412774514),(546,63779392733266),(549,1058466323318284403),(550,4243215057748501389391),(553,1116994972370288697),(557,9335169523761758806131),(561,194621209395299),(562,4026916906),(563,1666466566462398514),(564,1117024661197946937),(565,136349642842136),(569,138550948626493),(577,138555109113911),(579,569508639874179046496250413171),(580,846820506821127387566534443087),(582,6863013045421294633075),(583,8855473096552094556231),(584,9335174021861613166706),(585,563012083009732650),(588,118209782366265),(589,70729097265501268822294642),(592,1121520564580032626),(593,6899902034917157068915),(595,846779544618819698),(596,69520134538887693346193522),(598,1139547610090455154),(602,1441288235905368170),(604,481935743771099215),(606,487322567697236210098364656279447784841295),(610,3154460710),(611,1099002566443196530),(612,846779546565165170),(613,74053569468954403721560179),(616,138555109695602),(617,32989308600346),(620,130305953980587),(621,1135020366264647741),(624,626472622134709627167352127603),(626,1121511768487010418),(629,925756),(631,9003065053099081228402),(632,1139547609687883890),(633,517964540790104090),(634,1139547609419415666),(635,238056549564463),(638,8338910223695174844530),(639,21475287081),(642,517946946456313882),(643,6936818044912748806259),(657,69520134534379144305754226),(658,1139547611097440370),(661,1017931725567844466),(663,1017933924591100018),(666,32988503293990),(668,569518312461471699435135221875),(669,76171477238698530349047922),(670,9335110950026084720754),(671,1139547061341495411),(672,842273747041992818),(673,579422134970316159343226077299),(675,76473745587107379573063794),(676,1139547610090717298),(682,12322906983029065572431),(683,175925820325917),(684,846779546565034098),(686,9298280537012527595635),(687,6899902032168378056819),(689,981904029939548275),(690,986407080079573106),(717,1121530463204606105),(727,113262180835386),(741,14351864145614343323654),(743,14499438098204019736582),(746,15089733908562725388294),(751,481918149437308975),(752,3547451),(754,14499591230488700059682),(760,14794739135668052885538),(762,11142315362309506523183),(763,284756435538809092576119111686),(765,96218006110347),(770,1824012830304206914),(776,3547439),(777,129205167079563),(782,12550643862),(784,3547447),(789,58639802162356030840946826),(790,1035908187906162790),(796,3547457),(799,1080944184179867760),(800,702641815480746012),(801,1116972981198831736),(809,3514703),(816,3514711),(822,3514715),(824,15705358563),(825,1859759),(826,12765664862997775466522),(831,3449191),(832,9150638968851158327395),(836,136355885326525),(847,175930249535544),(862,4125806661722910743014263376384913609589063714),(874,1139544862318362829),(877,175929444196377),(886,684627416971264024),(924,819735405792378934),(925,837749804301860922),(929,927821796849270862),(933,981864992377716826),(950,100616052613262),(979,131955221250102),(1063,196819561537571),(1068,3449209),(1070,3383599),(1071,7158178974346951868550),(1078,3481959),(1084,2072733),(1091,166033168457775),(1092,166033436925999),(1104,9298001285247925452954),(1109,963850593868234838),(1111,3481935),(1112,3449143),(1119,1134987379708313724),(1128,16980336800),(1130,21542330406),(1136,3383607),(1141,3449175),(1148,1053962723153674387),(1151,113812004143243),(1152,1747451636638908482),(1154,87971467567251),(1155,12550611091),(1160,120409073827982),(1162,7932924192900087103622),(1163,102814740168794),(1164,96217603424395),(1165,102816082477195),(1167,139104597270716),(1176,9335174030109896622264),(1183,8486484121853924925523),(1188,1035930179346415677),(1191,1135035759427665981),(1195,102816686727315),(1196,3481969),(1202,3449203),(1209,8486484158686758821927),(1222,2089335797133173826439968242941962),(1228,7600743172038122463310),(1233,21475860539),(1235,136349642858551),(1243,108202661326189092844003375),(1249,139104597278781),(1257,139102986346675),(1260,3481963),(1266,3416427),(1268,8633923006042299809964),(1270,120409074057386),(1272,1080944184179867727),(1273,14698438810),(1279,8633918497494601515146),(1285,118211393167510),(1300,118207634554904),(1315,16711868576),(1318,9335151511563212128460),(1341,96218006077575),(1357,58639839069354977142194310),(1359,136905573990569),(1367,175930249510941),(1369,120409141239986),(1376,134702725243050),(1380,120407261945998),(1390,1769625),(1395,118761685926023),(1401,16711909591),(1407,13208413754460270772294),(1408,116010826260627),(1413,124806851911818),(1415,9150458859502760444038),(1419,1058466323049701515),(1436,68723436568618),(1448,136904768422005),(1453,136351656902713),(1487,96218006102151),(1493,1139547609687875765),(1506,1769565),(1509,118759605084310),(1510,130306826453197),(1540,12618090910408166268950),(1541,12618090910408166268998),(1549,120410617757883),(1550,102816485294234),(1555,10537353358),(1556,12550643854),(1565,20268245039),(1584,8486470663288824971398),(1593,100615448510488),(1601,111829918476942290041921591),(1603,927821796849270897),(1604,11437499272096421175334),(1610,1974499),(1612,9187577545776375971992),(1619,120410684416142),(1621,139102919409821),(1626,963870386017198219),(1633,2039961),(1637,824256600088977543),(1639,10268885134),(1648,995415378779332754),(1650,9335106460720444039306),(1652,136355549659256),(1655,1080977170065604742),(1662,131955221282874),(1669,8634062630277010899082),(1670,968374534997622918),(1671,968374537145409671),(1677,113259899133976),(1681,9335151511563211866284),(1686,131951864963100),(1708,7158165463545855164550),(1725,1657391190910009447),(1726,8634067138824709456076),(1732,13208386729564038815782),(1739,101167351849095),(1743,873798944500670602),(1745,136353267253361),(1749,7158165463547801387146),(1753,13087727702),(1756,103366643605651),(1787,103367622207080622914215958),(1793,968376736571383955),(1801,1121521114201645228),(1812,8486430115490425069607),(1818,8633913996085943459883),(1826,16980312221),(1837,111829881547431942942285874),(1843,6863017558368784269427),(1844,8043708243427744768027),(1859,950361788171845811),(1863,103916131229862),(1875,8634098644228005576842),(1877,8855491110951476633678),(1878,1117005969499996217),(1885,9150639005135377129515),(1891,138554572914812),(1896,9298240005716868702286),(1910,8523269561548874596490),(1917,21475762232),(1929,11142968456277848973359),(1931,9298212923639857995875),(1932,8855121769051915493463),(1948,1080966725309087856),(1949,986406528176316550),(1952,1116995522328051832),(1959,5132029044302060292531397067882630),(1963,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577735 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac25382930171 0x3430e809f0f32 0x1c1c03187b101c2 0xac2ea400d80ba) (w 0x18e015860480bb 0xb72035c02b1201 0xac2e540938056 0x34e01585ce8143)) (q (w 0x33a071c02b1319 0x3ac1cb402b8056 0x2640668706819f 0x19c2066c0a90133) (w 0xb1406f830d00ce 0x334067856507a6 0x2102033c7d3068a 0xf9c1f48707077e))) (q (q (w 0x3340338052819b 0x210c1d4872a80a7 0xbb40c8834d0a96 0x1094505804101fe) (w 0x203c3e9805306aa 0x264029c0cd00ce 0xe42029c0530152 0xbf404d40678442)) (q (w 0x26e0878ce08133 0x75a066c2df0545 0x7ac20640cf85fa 0xc4c002841e81d7) (w 0x20ea07fc33701ce 0x20f43cb87af0622 0x55e1a2841a821f 0x3622035c0a100d5)))) (q (q (q (w 0x14b411641678672 0x7720b5c24f06ea 0xb2411e4171823e 0x64627b81d882fb) (w 0x21220d5c2c90481 0x8520d9c70d04b6 0x9542ad807703c2 0x34c04985e5052a)) (q (w 0x9e203bc1590bfa 0x1be2019c2770066 0x7e2049c7f104a2 0xa8432040d38306) (w 0x27cc06180d909a6 0x1cec0c182fd117e 0x4b416b82d91836 0x32e17a80ca82b3))) (q (q (w 0xa720dfcc950629 0xe8406341d793e6 0x1caa063c2e10756 0xf4a0bac73102ea) (w 0x14120eec3d10ac6 0x22c42441e188e6 0x7ae31c81d88117 0x8ba0ebc1d713d9)) (q (w 0x20c51481f3849a 0x64e0c9801c83ef 0xc020fcc3250195 0x54c4db823103b6) (w 0x85660488128423 0xda2110c5150039 0x216445888eb02d6 0x8be122835e82d7))))) (q (q (q (q (w 0x5ae475816b0429 0x8562a581db0345 0x19e211ec2a90865 0x1eba02ec46300ba) (w 0x1e94128c7ad03f2 0x96c2ab426d8f52 0x9de149843284df 0x3f213cc4530569)) (q (w 0x634232427b8fbe 0xa76287801c850b 0x6c4150c2570e29 0xace18c80f08547) (w 0x212215cc5190039 0xd7441e42bf86ba 0x48e09181bc858b 0x1ec4165c35d1085))) (q (q (w 0x11a4127808a859b 0x3bc00e408b856a 0x93e12b872e81df 0x822167c1ef0f29) (w 0x95412c8d7b0352 0x1c0a12ac2b50413 0x1c1c37f86eb0412 0x1c8c104425984b6)) (q (w 0x13aa104c14f0e1e 0xd3c526425584aa 0x9ee13d870c85a3 0x342103c2070a91) (w 0x3461a283710676 0x20d2169c4290b25 0x2f342d842dd9672 0x14dc2a5836b149a)))) (q (q (q (w 0x63439442df8a66 0xb8e4cc87f085c3 0x1e6471a84930f3d 0x172174c1970f2e) (w 0x61c3d6405d8252 0x24c171813c8253 0x24e3f687e90fe2 0x78c081840304f9)) (q (w 0x3aa081c1d90bc2 0x40c09980e30056 0x20426784e90652 0x279439b8791032e) (w 0x1e540aa814d05e6 0x244047814a8103 0xf417a844d072a 0x844030408f9906))) (q (q (w 0x13c03a805d0122 0x13040a982f5136e 0xf9433f81d90c42 0x12b47438548809f) (w 0xe601c872e80bb 0x72071c06908ad 0x66c00e40eb82ba 0x4f60b1801c8207)) (q (w 0x16a02ac0550039 0x6ec0cf405b8376 0x5360cc801c8297 0x720aac1650039) (w 0x72c00e405180a2 0x58e0e3801c82bb 0x720b2c1bb0a39 0x6ec24341998ce6)))))) (q (q (q (q (q (w 0x67e251801c8337 0x720e3cb9f0039 0x343c00e41cb9996 0x9f66d5801c83c7) (w 0x81217bc1bb09dd 0x6ec29142058376 0xc062fd801c85ff 0x72182c9190039)) (q (w 0x6ec7a743099536 0xc3e48d801c861b 0x27fa044c0890039 0x6ec05143118376) (w 0xc4e315801c8147 0x27a201bc1bb006d 0x56c00e43158376 0xc860dd849a82b7))) (q (q (w 0x7219bc1bb0951 0x8ac00e41c5838a 0x8e611c801c8457 0x720c4c1890039) (w 0x43400e43398802 0xfe01f801c821b 0x72007c00f0039 0x6ec069433b874a)) (q (w 0x6ee53d801c81a7 0x72103c2070039 0xcbc00e413f827e 0xad40c289a6803b) (w 0x1ed415f81ef0fb6 0x119c214432f83de 0x1af21a4c5990b2e 0x79c14b88870ea2)))) (q (q (q (w 0x13fc15a820d0252 0x18441f1862f09d6 0x8361f2896503b2 0xd2e23a846f0a65) (w 0x8321a6c3e70691 0xf944b2834b0af2 0x1c1c1fb8bca869f 0x8c4122824d0106)) (q (w 0x79c1a780791912 0x167426082270252 0xcbc11081d90c42 0xbbc16484f4869f) (w 0xd3c1b88031078e 0x8321a7c32f044e 0x25941a5857906ba 0x17a1acc1e707ca))) (q (q (w 0x47408f84730172 0x330c386435f948e 0xd8e1ae82b5049a 0x2821b6c11d0739) (w 0x8c403a80910066 0x5cc14d869f0076 0xd7c421875900f2 0xf8c317822706b2)) (q (w 0x7642f086210c22 0x259409481e70696 0x8841a784c107ca 0x8d40134033865e) (w 0x1a4001403b869e 0x1b6c0b9870d07ce 0x20d442187f3009e 0x8841f1862f044e))))) (q (q (q (q (w 0x18bc01d85131346 0xd3c110812907c6 0xce2848033065e 0x46c0e389050c59) (w 0x1c3423980b88077 0xca027c11f023a 0x2d4422240338a22 0x1ea415a8373048a)) (q (w 0x1d60ef845080d3 0x13ac27f82470761 0xb3c4194079856a 0x30c06c81e08123) (w 0x46e1998cfc8143 0x1ca207cc0f9105d 0x1c0a036c70500da 0x117415a81e1849a))) (q (q (w 0xb7c08f811d00da 0xf8c31788d1085e 0x79c01983e512ca 0xd7441a406d8236) (w 0xcc113808a8463 0x47c00e8d0a8117 0xd74111870c848f 0x117429b836b048e)) (q (w 0xccc05082c50462 0x1b41f2896503ce 0xb4a036c11b0066 0x89c25a40a187ce) (w 0x91e01983e30c5e 0xd2472282450709 0x5ca14dc03307ce 0x2034123829b011e)))) (q (q (q (w 0x89c3aa87eb105a 0xd2c03e86610ca6 0xcc1f2896503ce 0x1ae40f78392811f) (w 0x18bc27f834b0be2 0xf944b2845d07c6 0x91e14b829503ce 0x4943a48f570e81)) (q (w 0xf0c0d085048537 0x7642f083e30c5e 0x24414d824703ce 0x24617989e5044e) (w 0x91421f849d0b35 0x396c17a82b5090a 0x152c05081730636 0x117429b853306d6))) (q (q (w 0xf944b2867f044e 0x108425c40a183ce 0x5cc1fb8003127e 0x914126834d0e06) (w 0x28415a87e91016 0x2594113808f0122 0xccc2ce81e707ca 0x23e019806d0236)) (q (w 0xb1404580a10461 0xcc047806d0666 0x23e094806d8236 0x79c1a5820d106d) (w 0xf94036808f12ca 0x25ca048c03303de 0x544271802b086e 0x13fc0de81690266))))))) (q (q (q (q (q (q (w 0x20bc1678949056a 0xa4c14a82970bea 0x6340e785df0246 0x23c0f3834b0122) (w 0xf8c350862f044e 0xf944b281d90c22 0x43a015c59d00da 0x18bc113883706b2)) (q (w 0xac036803307c6 0x17d416e4091811e 0x23c04881e7031a 0x764308806d0056) (w 0x48a036c2b90057 0x330c143408f824a 0xf8c31787b11df6 0x89c3d886db0de6))) (q (q (w 0x12d2048c3e30c5e 0xf8c31782270026 0x18bc03c88368143 0x25940f3834b07c6) (w 0x764308808f07ca 0x11fc05085791112 0xac2ce81d90c22 0xae048803300da)) (q (w 0x24401588890589 0x1b401981d90c22 0x17410c81a68057 0xac0198227095a) (w 0x1b415c867080db 0xd743088f1280f3 0x7bc127410f83b2 0xcc03c809110f2)))) (q (q (q (w 0x242045c08b00f3 0x1e6045807906c6 0xcc03c80a10121 0x77c0e884f080f3) (w 0x19c4043c08707e6 0xac113806d0062 0xe72015c03300f2 0x13ac1ae8473009e)) (q (w 0xb2c01580790122 0x1f7a018c02b0122 0xac018804f86ba 0xd5c067402b8122) (w 0x1b675d824a8063 0x15a03cc29d0055 0x43401d405781a2 0x1764e9805c8077))) (q (q (w 0xb2045c36d004d 0x7643088079044e 0x142c015402d8066 0x9d433a402b805a) (w 0xf944b2807d0cda 0xb61b982f313ca 0x1d2019c2a30f09 0x15e406383e707d6)) (q (w 0x1e61ae825480eb 0x31cc3a58df70c85 0x24604180a5013e 0xac3c280130f2d) (w 0x20b2009c5130666 0x20643d7883700f2 0x184404783e30d42 0x13da047c83b03b2))))) (q (q (q (q (w 0x222413c80a1812e 0x4c04781d90c22 0x145c28683330a26 0xce0158032811f) (w 0x31e0fe83870615 0x31c098812f0659 0xdc416d81c901fe 0x1450582ec818f)) (q (w 0xbac3388549082a 0x31c28b80cf86e2 0x3464d188be818f 0x1e3a086cc3b1ccd) (w 0x1c54040831f1956 0x1e5c12b84c502de 0x1e640cb82e91c6a 0x432040c3330056))) (q (q (w 0x2040b682b5048a 0x23c19981d90c22 0x43c199410d8a26 0x27c0c8410f8a26) (w 0x23c3d1808a813f 0xac04087848117 0x1a407d40818a26 0x66c07f817b0152)) (q (w 0x27c6ac8e67040a 0x1e8c15a8195048a 0x2040e485130666 0x2040b6810d011e) (w 0x2060458069811e 0x1a60408069021d 0xdb400880d10f45 0xb3404f84eb08e6)))) (q (q (q (w 0x72419983e30c5e 0x144c009808f018e 0xac12e401380d2 0x145c286801280d3) (w 0xa6417083528027 0x3cec01f408181e2 0x55429c80a9075e 0x4c09f80a9091a)) (q (w 0x4c21e87a4807f 0x4c1d7803e8117 0x27e0098cfc811f 0xd9c3f882730df1) (w 0x9c2178099018f 0x23c07d844b046a 0x31a04cc0130066 0x31e21788d1023e))) (q (q (w 0x6b43f98eab0795 0xafc1f6886d093e 0x2640638231058a 0x23c07d8013013e) (w 0xb2458040998066 0x4fc0548c610a72 0x31e00980990066 0x1e2068c0130b5d)) (q (w 0x21b424f884f12b2 0x1da03cc4c107da 0x3240d4832905f6 0x35ec078802d15fe) (w 0x1f8c209845d0242 0xbcc009802b0fd6 0x76431c89d912b2 0xfb4436849f109e)))))) (q (q (q (q (q (w 0x4c6d1807906ce 0x252401d8702805b 0x20cc15a80f104b6 0x3ec15b80d1005a) (w 0x2641f28965018e 0x25c78c8268805b 0xaec0a481ab0106 0x3ec2478221106e)) (q (w 0x4c3f68033011e 0xee0168841105e 0x4f40958051199d 0x20c1ed81ab0e0e) (w 0xfc07d803d089a 0x1f4330803b101e 0x343f6882f1082 0x4c019802d0fa6))) (q (q (w 0xee12b8728805b 0x321a03bc0a501dd 0x1e608e82010456 0x23e1b380130565) (w 0x1dc03c809981a2 0x3b203cc0130066 0x16640738245184e 0x99c01e83d5101e)) (q (w 0x52424e81ab0106 0x20dc07c82bb090a 0x18fc110848f00a2 0x1dc07d886d0cc2) (w 0x20bc01f83ed00fa 0x1e43cc800d0fda 0xb6009802b005a 0x151a01fc42f0315)))) (q (q (q (w 0x734587405185d6 0x27a03bc11d003a 0x19c42978077011e 0x1e601680330442) (w 0xb403c82fd09a1 0x39c04b830480f3 0x91412d827d0e0e 0x34420807701da)) (q (w 0xac03c87990fa6 0x12b4217805c80ef 0x17601582530f3e 0x8d401fc03f004d) (w 0x1dc0cc805d0332 0x2940dd405d805a 0x474100822b161e 0x1e6019809900ef))) (q (q (w 0x1dc03c814f0865 0x1e601981d90c72 0x1f2c3e185550f9d 0x22bc03c8db30f76) (w 0x174009822107da 0x14ac04d40798066 0x81c175818b00a2 0xdb401382210ce2)) (q (w 0x4c019805d005a 0x81c027405d80f2 0xb402e82d90f46 0x10c02d402d80f2) (w 0x36456481cd083a 0x1232021c11d0862 0x28c0ee85390052 0x3b1a014c0130152))))) (q (q (q (q (w 0x23c1ae801310f2 0x21e4104404f81a2 0x95c260884312b2 0xd741f682b501e2) (w 0x1ec44178841046e 0x23a016c02d009e 0xb601680d106da 0x53c1ae88791085)) (q (w 0xb6078802d0f62 0x13ac14c88790e35 0x1e8c3e9835d0fbe 0x17615c802d805a) (w 0x1ec40168511046d 0x1062016c05d009e 0xb2027c0d90862 0x12c4211405d853a))) (q (q (w 0x4c22880cd085e 0x1c1203cc3e7005a 0x23e3d7872904de 0x22c734831909a5) (w 0xd0438a408b8026 0x1e140d88b5b07c6 0xd5c6be40998056 0x27e01680130a12)) (q (w 0x247c37982930509 0x102407d839f04e6 0x142404f808f0062 0x5c411a8357085e) (w 0x18bc009805d005a 0xc611a802707c6 0xc43da8235049d 0x456e80988063)))) (q (q (q (w 0x114c07b408f8056 0x96c4d1827a8133 0x21e41f1862f056a 0x18bc07e809f8132) (w 0x4c13640c787c6 0x3ec06385090102 0x23c02e802d0052 0x28404c40318062)) (q (w 0x634288803a8133 0xc4063809906a6 0x1741f181d90c5e 0x14240364031811e) (w 0xc401681d90c22 0xf4381403180ba 0xc201dc6f90dfa 0x9443d4403d86da))) (q (q (w 0x1a601e8068811f 0xc2033c0670995 0x42c033407980f2 0xe041b086d50212) (w 0x11441f783f305de 0xc4016840f085e 0xf401b8079004e 0xc6009805d00d2)) (q (w 0xde009808b0f49 0xa407d8081011d 0xb4284803700d2 0x142c01e805d0062) (w 0x27c0364029805a 0xf8c31780fd00ee 0xb428481d90c22 0x20404c40318066)))))))) (q (q (q (q (q (q (q (w 0x1741f1862f03b2 0xb401985090062 0xc41b682a08063 0x151a019c02b0f0a) (w 0xdc41098c9507fe 0x142406a801300ae 0xcc01680310052 0xdb464a803e806f)) (q (w 0xa401680310066 0xa401b80268053 0x1c6a013c03106da 0xb5c16c804f04ae) (w 0x1f3a014c0270f46 0xa43e1850903f2 0xb43e58d0d01f6 0x1e2400a80110016))) (q (q (w 0x4c01387bb0056 0x342a009c02d0a16 0x3074148819f031e 0x7c400940278026) (w 0xae0fa80128053 0x4a016c2ad0025 0x40c00940318556 0xde1a880128067)) (q (w 0x4a01ec0e90025 0xa04009403f81ca 0x15e06b8012809f 0x4a02ec0e10025) (w 0xa3400940678512 0x1b6147801280d3 0x4a03bc28b0025 0x7ec00940798522)))) (q (q (q (w 0x22e0c980128103 0x4a047c14d0025 0x9fc009409983fe 0x2861588012813f) (w 0x4a063c2af0025 0x245c00940c98506 0x3461cc8012819b 0x4a06ac9070025)) (q (w 0x2b0400940d78782 0x3865d5801281b3 0x4a072c4390025 0xcd400940e79852) (w 0x3b6248801281d3 0x4a077c4a10025 0xdbc00940f9833e 0x40e58b801281f7))) (q (q (w 0x4a012c0250025 0x131c009410d9b72 0x46e2648012821f 0x4a090c4e50025) (w 0xbfc009412385ee 0x4a67018012824b 0x4a098c53b0025 0xc3400941338612)) (q (w 0x5361878012827f 0x4a0a7c9570025 0xe9c00941519e82 0x226044801282ab) (w 0x4a0b4c8a10025 0xc44009416d9e72 0x5ee2a0801282df 0x4a0c5c3130025))))) (q (q (q (q (w 0x184c009418d8a0e 0x6462058012831f 0x4a0c9c2e70025 0x56c0094195862a) (w 0x65e2ac801282b7 0x4a0cdc20b0025 0x306c00940b38166 0x1060208012833f)) (q (w 0x4a0d0c43b0025 0x11c00941a9862e 0x6760ce8012808f 0x4a0d6c55f0025) (w 0xc8c00941bb9566 0x41e08380128393 0x4a0e6c31d0025 0xc8400940238046))) (q (q (w 0x77619b8012839f 0x4a0e2c1c50025 0x114009406f80de 0x79e11c8012808b) (w 0x4a0f7c3fb0025 0x27b400941f18a7a 0x7e619c801283eb 0x4a039c0730025)) (q (w 0xcec009400f801e 0x7f647f801283f7 0x4a0ffc61d0025 0x217c00941418282) (w 0x16602c80128403 0x4a102c9110025 0x14c00940098012 0x4e0eb801280a7)))) (q (q (q (w 0x7e401b838705f1 0x13c20884f083af 0x2860508008840f 0x82613180eb0351) (w 0x20d2105c6811065 0x82e105854d1e2e 0x18e4106c27700ed 0x3d5c3c5421383b2)) (q (w 0x203a10cc7950f1e 0x2da0dcc7e30372 0x76c03b40b79da2 0xecc12f81a8844f) (w 0x58e104808b02c6 0x554066807b0e85 0x55602e803f0186 0x82605280550231))) (q (q (w 0x64401880c70765 0x11c0a682008063 0x58c6cf8118808f 0x53c13e40c7811e) (w 0x7e41c18d0a829f 0x4ec20e40338066 0xdfc20d413b885e 0x40c0e241638856)) (q (w 0x37c57383ad0ce2 0x58c1a28157054a 0x55e04781d681bf 0x6462d882d10839) (w 0x13820e2c42f053a 0xeec3cf41d7813e 0x1c5411e879e8457 0x8643cb41b18362)))))) (q (q (q (q (q (w 0x63406c8d228433 0x7ae0f581b081b3 0x81e25682070a91 0x348a113c293044d) (w 0x71210ac077042a 0x6641108371040e 0x150c0ae8ca68333 0x3c19980271a16)) (q (w 0x9e11081fb007a 0x85405ac2930169 0x3c110817303ce 0x2abc0ba41c5804e) (w 0x47410b81c51d8e 0x18e41998459023e 0x2f1427941c583b2 0x6e40b981c50186))) (q (q (w 0x8841f6886d0666 0x24a0e2c00f004e 0x12f43a140938912 0x71c0c481fb802e) (w 0x534049811f01aa 0x5ac6058083091e 0xdcc0e283d50002 0x1984360886d0372)) (q (w 0x1f41f183ed07ca 0x9c110833302e6 0x33ba000c29d001e 0x7408a88f900aa) (w 0x2d4072401d807a 0x11aa013c42f054a 0x5cc14f8249011a 0x87a049c3e30d82)))) (q (q (q (w 0xda417180f305ea 0xeb41b5809300c2 0x58c03e8661004e 0x85c08f82350ce2) (w 0xf41998221003a 0x9e00781730002 0x44c08a80550159 0xa740134061801e)) (q (w 0x71c1808cee804f 0x1e62056c11f01aa 0xa4c16040b58492 0x2d411681db00ee) (w 0x1b040568b5b0126 0x7641f186390c42 0x24e14e8333001e 0x4dc09c813507c1))) (q (q (w 0xfc007811f038e 0x415380b580ba 0x832000c093004e 0x3e4685854300e2) (w 0x9e00781d90c72 0xf5454f8c990111 0x154102808306d2 0x342c01b836b0716)) (q (w 0x532038c00f02e6 0x5a2044c00f196a 0x474077819900e2 0x19c4000801d004e) (w 0x1f433081710112 0x7614e82210666 0x93405c82270685 0x15408c80830076))))) (q (q (q (q (w 0x6b40c181f90432 0x276403e866102e6 0xccc007801d07da 0xd9c18d40278442) (w 0x9c006821303b6 0x7405683e512ca 0x3600783330442 0x46405781110685)) (q (w 0x4740ed803700aa 0x144044806109fa 0x433880ad001a 0x3c1108333003a) (w 0x5a40ae80e6804f 0x144013809901d2 0x74007800d01de 0xa7400082210ce2))) (q (q (w 0x136c05c86f8801b 0x108427980cc803b 0xfdc08f8003038e 0xdcc22240038186) (w 0x1fa43f187eb08ba 0xee21f82b4804f 0xc9c38283d900d5 0x19d40268489068e)) (q (w 0x9c01d837309e6 0x152c0d1812703d2 0x3240fc8d230032 0x2764330805d0306) (w 0x1f4336821b07da 0xf944b282b70186 0x8841998003007a 0x3c0b98001001a)))) (q (q (q (w 0x9dc06c402783ce 0x79c01381d90c72 0xc940bf40278442 0x2aba01dc4f30cea) (w 0x13640a8721087e 0x1f4336801d0076 0x9a02ac1d90c72 0x86c0018055053a)) (q (w 0x19b402b80c302e6 0x3401e833300fa 0xe00780010442 0x9e382894f0171) (w 0x9c763807b1a59 0x76431c801d009a 0xc14e8051016a 0x15c00086710666))) (q (q (w 0x88400680c3007a 0x1ec3cf401d801e 0x1e3c3cb87150f16 0xc14e8051003a) (w 0x30c01e80570666 0x19c4000800f001a 0x82c06240018442 0x78c1b581db0a6e)) (q (w 0x23c019813b1a16 0x37c1f289650162 0xc405f40038002 0x2741f4824101d6) (w 0x3cc122825b00be 0xc0c480690526 0xfe2001c0010162 0xb9404f81570396))))))) (q (q (q (q (q (q (w 0xcf41cd85b708b6 0x10bc20e845109b2 0x342c00186710002 0x744099400d811e) (w 0x150c098401d8002 0x23c006801d000e 0xccc00186710002 0x74403440038442)) (q (w 0x202001c003000f 0x4109802903ae 0x62a006c08b0442 0x7600080ab0592) (w 0x740fc82c90251 0x4aa00ec001011e 0xd9c05b4027827a 0x60c006801d00de))) (q (q (w 0x56c11083330ce2 0x6a2001c0030002 0x1d142fb400d843a 0xbc07a81d30fc2) (w 0x7603e866d0842 0xbe014804f09c1 0x90a001c003000d 0x7ec4554007814a)) (q (w 0xc602e803f02a2 0xccc01880a50355 0x3c11083ed10da 0x1c587403182b6) (w 0x17401380310102 0xa740008003007e 0xc02380008007 0xc10480c700f2)))) (q (q (q (w 0xb240a740038002 0xae40008003007e 0xe06980688003 0x6a2003c2110655) (w 0x8ba013c26302c2 0x9412040318292 0x65401484e0804b 0xb601681a68053)) (q (w 0xb02019c4fb0a4d 0x91402581df1386 0x14e401283cd0586 0xb52012c02303ca) (w 0x19c0c1812d021a 0x80400084eb0526 0xa60118028808f 0x454089801f00b5))) (q (q (w 0x7d406e8076803f 0x11e023863e8097 0xe07882930005 0x1c3438383a30dd1) (w 0x112026c0f7049a 0x18840fb40518286 0x18b429c81d902a6 0x1be2030c50b0202)) (q (w 0x2034ce2903e6 0xbd400340038006 0x1ae0c38702800f 0x1d0c39c81b50c59) (w 0x1de02681b080e3 0x6c403dc18703c1 0x20e0ec8639056a 0x12cc0bb803305dd))))) (q (q (q (q (w 0x98c0b281a91262 0x1bea013c001004e 0xe2019c803077e 0x6cc1f186c10776) (w 0x76431c80768073 0x22e1b384688113 0x4b409c82bd00cd 0x15c01f812f026e)) (q (w 0x19a047c00300ba 0xfc097812d03a2 0x1da049c00300ba 0x2660ec86390a12) (w 0x276001805700fe 0x29408b82c91b2d 0xd204ec093013a 0x9140c680e1089e))) (q (q (w 0x60c07882b50526 0x8c02c403586a6 0x3411f4035806a 0x142415a8245001b) (w 0x27408480350132 0x15c04980010a22 0x96467440358006 0xf8c35080f1056a)) (q (w 0x13042ce85110a12 0xeec0d94093806a 0x142402b8175056a 0xd600180350126) (w 0x3c414980d300cd 0xc02e802d0406 0x22aa049c001006a 0x18600b806100e2)))) (q (q (q (w 0xf9c1e8830707e9 0x36c0354071814e 0x18403881730436 0x76431c80930a16) (w 0x17401a807d0cda 0xc061803f007a 0x2140b940618002 0x1dc0f5805501b6)) (q (w 0x30c0ec863900c2 0xc02b8035007a 0x186095817c80ab 0x9c01180fb00b2) (w 0xd4001805d007e 0xd9c0b6402780aa 0x16602e803f0e86 0x17401f8eed0019))) (q (q (w 0x16405282c90006 0x55445f400d8006 0x9c02e803f002e 0x1fea00bc0350006) (w 0x202a02cc7fd02ce 0x16401d880d02ce 0x5240ed849d0636 0x6a40c9823f0aba)) (q (w 0xad43368965048a 0x504052807d07ca 0x142c02b803d0186 0x154013800d002e) (w 0xa9c006c0350006 0xfc0978060802f 0x90a013c00300ba 0x204a017c023005e)))))) (q (q (q (q (q (w 0xd9400e80630a9e 0x7040d285b5041e 0xc6c0d1824b0a96 0x914149823b03b6) (w 0xcc15b82b50866 0x18e43088965004a 0x142c29f81d907ca 0x294004815f005e)) (q (w 0x8c0a580270032 0x17401f80c3002e 0x340008035007a 0xe401940178006) (w 0xa9c15a82450326 0x5c153802700ae 0x1fa006c003001a 0x3200bc00d023e))) (q (q (w 0x60422c40199986 0x7aa00ec00d023e 0x10cc13882a90906 0x960ec8639056a) (w 0x2ec11d83f100c9 0x94017c2c90182 0x23c04a8ccf0042 0xc02b8019003a)) (q (w 0xad200ec00d023e 0xbc2019c3fd0116 0xd608f84590a7e 0xe600680170066) (w 0x32402d82610011 0xa4011876d009e 0x400b80350072 0x3408f8003007e)))) (q (q (q (w 0x15c0124017803a 0x16c010802e803b 0x6400e80970eda 0x4006811f002e) (w 0x360018057007e 0x88c39c40178a26 0x6602e803f0dda 0x339419f83030289)) (q (w 0x40ca818d0166 0x80c006803d007e 0x42c0e8800300ba 0xb4001807f0032) (w 0x14340064017802e 0x11430880468033 0x1d400c801703b2 0xc01e805d007e))) (q (q (w 0x9a00bc2a7001a 0xf400b801980a2 0x22200bc00d0006 0xc01e801900ae) (w 0x342868017001a 0xdf40c2808e8007 0xe0068003023e 0x48426b81c300d9)) (q (w 0x68413585b30056 0xdc427a81ed020a 0xf1c177400d836e 0x1be4126878a802f) (w 0x7646a80f68033 0x412680070e05 0x1e33f88eb1162 0x934003805f0df5))))) (q (q (q (q (w 0x4940af8146800f 0xf140df80b301ae 0x26c2288af303ca 0x66c06881d5080a) (w 0x40e4850b192a 0x412010c0030102 0xdc429286d505de 0x2c2c0ee40258006)) (q (w 0x7c407685111c26 0xc040818f0002 0x7d46cf819c804f 0xa60018081007a) (w 0x40c05381590025 0xf41a28073072e 0x8b40ed804a8027 0x346a015c03d0002))) (q (q (w 0xaa016c29f011a 0x40168069000e 0x18bc31988e10f4e 0xbbc0b9800d00ee) (w 0xf419882350026 0x4e00185090a22 0x32015c0030881 0x360018371002e)) (q (w 0x6400382290449 0x428883e5056a 0xac00681ea800f 0x1e1538013000e) (w 0xc1b8842f0321 0x8d401e80070112 0x142c03d82b4801b 0x8aa006c001001a)))) (q (q (q (w 0x3438a87a7004a 0x592006c2a7046a 0x4e0018001010e 0x7a006c00d0055) (w 0x15c08e81ff196a 0x341f1862f009a 0x1e9c00080070026 0x142c0128082800f)) (q (w 0x1e1538001000e 0x2442e81830379 0x3bec0a4815f0c5e 0x28c029891501ae) (w 0x63c00080a90932 0x144400181f10102 0x3a9c0bc80bc8013 0x5bc06b823f00ba))) (q (q (w 0x20400081ef0152 0x5ea006c003000e 0x1072009c03f07ae 0x7d40dd80490d12) (w 0x1bc076803d0052 0x142c0068671021e 0xc00380810a12 0xb1c2c783bc802f)) (q (w 0x4ac75381cd021e 0x5bc06b823f00ba 0x20400081ef0152 0x3740cb40198006) (w 0x46c0af80a0803f 0x1bc05284dd01ae 0x9c0048029161e 0xc0e48081031e))))))))) (q (q (q (q (q (w 0x7d402482648013 0xc040803d0052 0x35c0098b0a804b 0xa4c012806f092a) (w 0x240068165039e 0x400180070046 0x35c018823e8013 0x20400080a900a6)) (q (w 0x91400e400d8006 0x2c2c06b823f0292 0x63c014800d00de 0x3600180010102) (w 0xaf429a81491d1d 0x60c0d782930086 0xc04081f50376 0x7c0bd40138002))) (q (q (w 0x35a00ec0010006 0xfc02e8b0b1d4e 0x64009806f003a 0x1c0018009001a) (w 0xf411a81688013 0x5c64a819b00de 0xc00380810042 0x2628980078012)) (q (w 0x4fa006c517000d 0x401e80ff06b6 0x15240918005019e 0x1434338800106e2) (w 0xdb402640058006 0x141f1862f0a1a 0x7ac0068009000e 0x1400183550082)))) (q (q (q (w 0xa9c0048007001a 0xc00383550082 0x12003c185000b 0x6c00040099986) (w 0x3628485110012 0x4e28580090065 0x87c4a781b503d5 0x2415a84331d5a)) (q (w 0x38c0b981d90c72 0x34009817101fa 0x1408f80030002 0x15c15e4001800e) (w 0x4dc09c807900ce 0xdf40fe8037025a 0x35400180070002 0x333a000c005023e))) (q (q (w 0xfc02e8b0f020e 0x20404b819d0466 0x600280030002 0xb6400040038016) (w 0x1e0088000800b 0x2004c0150001 0x27c43dd400b85ae 0x1c00080030012)) (q (w 0x32c15c87ca801b 0x1f2a008c7c3064a 0x4042858013830e 0x240038001001a) (w 0x142c3e540158006 0xc9400a87bf0196 0x14243e7819f0f86 0x14000800d0f76))))) (q (q (q (w 0x67c00840158016 0x1f3c00a800f0f7e 0x400687bb0a12 0xd54006c00b000a) (w 0x40428b8012801f 0xc000800d0f7e 0x32001c0070012 0x24412040098a2e)) (q (w 0x10407b82450352 0x243e581870f12 0x1f433081c10292 0xc0ec86110c72) (w 0x4003800b033e 0x32000c005001e 0x10666 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h31 h32 h55 h59 h61 h79 h95 h96 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4121,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1282,Z2291,Z3506⟩,⟨(R Z511 u66 66),Z1479,Z2598,Z3789⟩,⟨Z709,Z1778,Z2800,Z3933⟩,⟨(R u82 Z1011 82),Z2102,(R Z3092 u59 59),Z4032⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1329 82),Z2329,Z3579⟩,⟨(R u79 Z551 79),Z1510,Z2654,Z3826⟩,⟨(R u112 Z816 112),Z1854,(R u40 Z2871 40),Z3951⟩,⟨Z1075,(R u98 Z2154 98),(R Z3198 u61 61),Z4051⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4163,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1392 u95 95) u123 123),(R u112 Z2371 112),Z3635⟩,⟨(R Z616 u68 68),(R u32 (R (R Z1628 u24 24) u31 31) 32),Z2700,Z3858⟩,⟨(R u82 Z910 82),Z1904,(R (R Z2959 u123 123) u125 125),Z3993⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R Z2196 u59 59),(R u63 Z3266 63),Z4083⟩⟩,⟨⟨Z429,Z1428,Z2512,Z3722⟩,⟨(R u79 Z656 79),(R u98 Z1731 98),(R Z2751 u125 125),Z3883⟩,⟨Z952,(R (R Z2006 u104 104) u111 111),Z2991,Z4013⟩,⟨Z1241,Z2252,Z3339,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1293 18),(R Z2300 u61 61),Z3538⟩,⟨Z520,(R (R Z1495 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3795⟩,⟨(R u79 Z751 79),Z1789,(R u127 (R u119 Z2834 119) 127),Z3937⟩,⟨Z1032,Z2112,(R Z3096 u59 59),Z4037⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1349,Z2349,Z3595⟩,⟨(R u79 Z557 79),(R u32 Z1516 32),(R Z2673 u36 36),Z3830⟩,⟨(R u18 (R u1 Z840 1) 18),Z1872,Z2912,Z3956⟩,⟨(R u18 Z1094 18),(R u98 Z2161 98),Z3220,Z4055⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4167,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1397,(R u63 Z2394 63),Z3661⟩,⟨Z626,(R u32 (R (R Z1632 u16 16) u24 24) 32),(R (R Z2721 u55 55) u61 61),Z3864⟩,⟨Z917,(R u40 (R u34 Z1916 34) 40),(R (R Z2964 u123 123) u125 125),Z3997⟩,⟨(R u119 Z1168 119),Z2211,(R u63 (R u32 Z3273 32) 63),Z4091⟩⟩,⟨⟨(R u65 Z446 65),Z1440,Z2538,Z3737⟩,⟨(R u79 Z660 79),(R u98 Z1737 98),Z2757,Z3918⟩,⟨Z964,(R u40 (R u8 Z2027 8) 40),Z2998,Z4018⟩,⟨Z1251,(R u112 Z2256 112),Z3437,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4130,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1306 18),Z2309,Z3543⟩,⟨Z532,(R (R Z1499 u95 95) u125 125),(R u119 Z2626 119),Z3805⟩,⟨(R (R u79 Z772 79) u111 111),Z1795,(R u127 (R u119 Z2843 119) 127),Z3942⟩,⟨Z1046,(R u34 Z2122 34),Z3117,Z4042⟩⟩,⟨⟨⟨Z194,Z4155,Z194,Z194⟩,(R (R Z1367 u31 31) u59 59),(R u112 Z2359 112),Z3615⟩,⟨Z575,Z1535,Z2690,Z3837⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,(R (R Z2933 u59 59) u61 61),Z3960⟩,⟨(R u82 Z1109 82),Z2181,(R (R Z3224 u125 125) u128 128),Z4061⟩⟩,⟨⟨(R u79 Z340 79),Z1404,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3684⟩,⟨Z638,(R u34 (R u1 Z1668 1) 34),(R u119 Z2727 119),Z3874⟩,⟨Z934,(R u98 Z1948 98),Z2969,Z4005⟩,⟨Z1212,(R (R Z2221 u111 111) u123 123),Z3321,Z4095⟩⟩,⟨⟨(R u65 Z452 65),Z1452,(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨Z671,(R u98 (R Z1745 u66 66) 98),Z2778,Z3923⟩,⟨(R u18 Z972 18),Z2070,Z3013,Z4023⟩,⟨Z1262,(R u112 Z2262 112),Z3488,Z4112⟩⟩⟩,⟨⟨⟨⟨Z88,Z4143,Z88,Z88⟩,(R u82 Z1319 82),(R Z2324 u111 111),Z3572⟩,⟨(R u79 Z545 79),(R u32 Z1503 32),(R u119 Z2639 119),Z3810⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1828 98),(R u127 (R u119 Z2850 119) 127),Z3947⟩,⟨Z1063,Z2140,(R (R Z3122 u123 123) u128 128),Z4046⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4159,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1381,(R u112 Z2367 112),Z3619⟩,⟨Z610,(R Z1549 u96 96),Z2695,Z3847⟩,⟨(R u82 Z903 82),Z1898,Z2946,Z3984⟩,⟨Z1126,(R Z2191 u59 59),(R Z3229 u128 128),Z4079⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1412 32),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3716⟩,⟨(R u79 Z648 79),(R u98 (R u65 Z1694 65) 98),Z2736,Z3879⟩,⟨Z938,(R (R Z1984 u7 7) u55 55),Z2978,Z4009⟩,⟨(R (R Z1234 u72 72) u96 96),Z2227,Z3331,Z4099⟩⟩,⟨⟨Z471,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨(R (R Z695 u6 6) u16 16),Z1765,Z2788,Z3928⟩,⟨(R u82 Z998 82),Z2091,Z3071,Z4028⟩,⟨Z1273,Z2273,Z3495,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4122,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1285,Z2294,Z3521⟩,⟨Z512,Z1481,Z2610,Z3791⟩,⟨Z713,Z1779,Z2801,Z3934⟩,⟨Z1023,Z2103,(R Z3093 u59 59),Z4033⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1331 82),Z2336,Z3589⟩,⟨Z554,(R u32 Z1512 32),Z2656,Z3827⟩,⟨(R u18 (R u1 Z833 1) 18),Z1860,(R (R Z2881 u24 24) u55 55),Z3953⟩,⟨Z1076,(R u98 Z2157 98),(R Z3199 u61 61),Z4052⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4164,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1393 u95 95) u123 123),Z2374,Z3639⟩,⟨Z618,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2707,Z3859⟩,⟨(R u82 Z912 82),Z1905,(R (R Z2960 u123 123) u125 125),Z3994⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2198,(R u63 (R u32 Z3268 32) 63),Z4084⟩⟩,⟨⟨(R u65 Z437 65),Z1429,Z2513,Z3724⟩,⟨(R u79 Z657 79),(R u98 Z1732 98),Z2753,Z3884⟩,⟨Z960,(R u40 Z2014 40),Z2992,Z4014⟩,⟨Z1242,Z2253,Z3341,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4127,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1297 18),(R Z2301 u61 61),Z3539⟩,⟨Z521,(R (R Z1496 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3800⟩,⟨(R u79 Z752 79),Z1790,(R u127 (R u119 Z2837 119) 127),Z3938⟩,⟨Z1037,Z2114,Z3111,Z4038⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4152,(R Z139 u68 68),(R Z139 u68 68)⟩,(R (R Z1363 u31 31) u59 59),(R u112 Z2356 112),Z3596⟩,⟨Z558,Z1532,Z2678,Z3832⟩,⟨(R u82 (R u65 Z859 65) 82),Z1874,Z2921,Z3957⟩,⟨(R (R Z1100 u6 6) u24 24),Z2170,Z3221,Z4058⟩⟩,⟨⟨Z281,(R u32 Z1399 32),(R u63 Z2396 63),Z3665⟩,⟨Z627,Z1659,(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨Z922,(R u40 (R u34 Z1917 34) 40),Z2965,Z3998⟩,⟨(R u119 Z1171 119),(R (R Z2217 u111 111) u123 123),Z3317,Z4092⟩⟩,⟨⟨(R u65 Z447 65),(R Z1441 u96 96),Z2539,Z3738⟩,⟨Z663,(R u98 Z1739 98),Z2762,Z3920⟩,⟨Z966,Z2064,Z3003,Z4020⟩,⟨Z1254,Z2257,Z3439,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1308 18),Z2311,Z3553⟩,⟨(R u79 Z539 79),Z1500,(R u119 Z2632 119),Z3806⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1796,(R u127 (R u119 Z2846 119) 127),Z3943⟩,⟨Z1051,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128),Z4043⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1369,Z2361,Z3616⟩,⟨(R Z588 u16 16),Z1536,Z2691,Z3839⟩,⟨(R u18 (R Z900 u2 2) 18),Z1887,(R (R Z2934 u59 59) u61 61),Z3981⟩,⟨(R u82 Z1113 82),Z2183,(R (R Z3225 u125 125) u128 128),Z4062⟩⟩,⟨⟨(R u79 Z341 79),(R u32 Z1406 32),(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3686⟩,⟨(R u79 Z645 79),(R u34 (R u1 Z1669 1) 34),(R u119 Z2729 119),Z3875⟩,⟨Z935,(R Z1955 u104 104),Z2971,Z4006⟩,⟨(R (R Z1229 u72 72) u96 96),(R (R Z2222 u111 111) u123 123),Z3325,Z4096⟩⟩,⟨⟨Z455,Z1455,(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨Z678,Z1746,Z2779,Z3924⟩,⟨(R u18 Z974 18),Z2076,Z3015,Z4024⟩,⟨Z1265,(R u112 Z2266 112),Z3489,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4144,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨Z546,(R u32 Z1504 32),(R Z2644 u123 123),Z3813⟩,⟨(R u79 Z804 79),(R u98 Z1839 98),(R u127 (R u119 Z2852 119) 127),Z3948⟩,⟨Z1064,(R u98 Z2145 98),(R Z3123 u128 128),Z4047⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4160,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1388 u95 95),(R u112 Z2368 112),Z3620⟩,⟨(R Z612 u68 68),(R Z1550 u96 96),Z2696,Z3848⟩,⟨(R u82 Z906 82),Z1900,Z2947,Z3986⟩,⟨Z1129,(R Z2193 u59 59),(R u63 Z3235 63),Z4080⟩⟩,⟨⟨(R Z349 u72 72),(R u32 Z1413 32),Z2488,Z3718⟩,⟨Z650,(R u98 (R u65 Z1695 65) 98),(R u119 Z2738 119),Z3880⟩,⟨Z941,Z1997,Z2981,Z4010⟩,⟨Z1235,Z2233,Z3333,Z4100⟩⟩,⟨⟨Z472,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3784⟩,⟨(R (R Z697 u6 6) u16 16),Z1766,Z2793,Z3929⟩,⟨(R u82 Z1000 82),Z2093,Z3085,Z4029⟩,⟨Z1274,Z2276,Z3496,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4123,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1286,(R Z2297 u61 61),Z3528⟩,⟨Z515,Z1490,(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨Z718,Z1780,Z2802,Z3935⟩,⟨Z1025,Z2106,(R Z3094 u59 59),Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1332 82),Z2339,Z3591⟩,⟨(R u79 Z555 79),(R u32 Z1514 32),Z2665,Z3828⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,(R u119 Z2889 119),Z3954⟩,⟨(R u18 Z1081 18),(R u98 Z2158 98),(R Z3200 u61 61),Z4053⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4165,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1394,Z2375,Z3641⟩,⟨Z624,(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),Z2710,Z3860⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1906 34) 40),(R (R Z2961 u123 123) u125 125),Z3995⟩,⟨(R u119 Z1162 119),Z2200,(R u63 Z3269 63),Z4088⟩⟩,⟨⟨(R u65 Z440 65),Z1430,Z2525,Z3733⟩,⟨(R u79 Z658 79),(R u98 Z1735 98),Z2755,Z3885⟩,⟨Z961,(R u40 (R u8 Z2015 8) 40),Z2995,Z4016⟩,⟨Z1247,(R u112 Z2254 112),Z3410,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1299 18),(R Z2302 u61 61),Z3540⟩,⟨Z522,(R (R Z1497 u95 95) u125 125),(R u119 Z2621 119),Z3801⟩,⟨(R u79 Z755 79),Z1792,(R u127 (R u119 Z2840 119) 127),Z3939⟩,⟨Z1038,Z2115,Z3112,Z4039⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4153,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,(R (R Z1364 u31 31) u59 59),(R u112 Z2357 112),Z3613⟩,⟨Z562,Z1533,Z2681,Z3833⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,Z2922,Z3958⟩,⟨(R u82 Z1103 82),Z2171,Z3222,Z4059⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u32 Z1400 32),(R u63 Z2399 63),Z3682⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3868⟩,⟨Z924,(R u98 Z1936 98),Z2966,Z4002⟩,⟨(R u119 Z1174 119),(R (R Z2219 u111 111) u123 123),Z3318,Z4093⟩⟩,⟨⟨(R u65 Z449 65),(R Z1446 u96 96),Z2541,Z3739⟩,⟨Z664,(R u98 Z1740 98),Z2767,Z3921⟩,⟨Z967,Z2065,Z3004,Z4021⟩,⟨Z1256,Z2258,Z3452,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1311,Z2320,Z3560⟩,⟨(R u79 Z543 79),(R u32 Z1501 32),(R u119 Z2633 119),Z3808⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1798,(R u127 (R u119 Z2847 119) 127),Z3944⟩,⟨Z1057,(R u34 Z2131 34),(R (R Z3119 u123 123) u128 128),Z4044⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4157,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1370,Z2363,Z3617⟩,⟨Z597,Z1546,Z2693,Z3840⟩,⟨(R u82 Z901 82),Z1892,(R (R Z2935 u59 59) u61 61),Z3982⟩,⟨(R u82 Z1115 82),Z2185,(R (R Z3226 u125 125) u128 128),Z4063⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1407 32),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3688⟩,⟨(R u79 Z646 79),(R u98 (R u65 Z1689 65) 98),(R u119 Z2730 119),Z3876⟩,⟨Z936,Z1958,Z2972,Z4007⟩,⟨(R (R Z1232 u72 72) u96 96),Z2223,Z3327,Z4097⟩⟩,⟨⟨Z460,Z1464,(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R (R Z692 u6 6) u16 16),Z1763,Z2781,Z3926⟩,⟨(R u18 Z985 18),Z2077,Z3016,Z4026⟩,⟨Z1268,(R u112 Z2267 112),Z3491,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨Z548,Z1507,Z2647,Z3817⟩,⟨(R u112 (R u79 Z807 79) 112),(R (R Z1850 u68 68) u104 104),(R u119 Z2855 119),Z3949⟩,⟨Z1069,(R u98 Z2148 98),Z3177,Z4048⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4161,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2369 112),Z3632⟩,⟨(R Z613 u68 68),(R Z1552 u96 96),Z2697,Z3849⟩,⟨(R u82 Z907 82),Z1901,Z2948,Z3991⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R Z2194 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4081⟩⟩,⟨⟨Z406,Z1414,Z2499,Z3719⟩,⟨Z652,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u119 Z2739 119),Z3881⟩,⟨Z948,(R u119 Z2000 119),Z2989,Z4011⟩,⟨Z1236,Z2239,Z3335,Z4101⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3786⟩,⟨Z700,(R Z1768 u36 36),Z2794,Z3930⟩,⟨(R u82 Z1007 82),Z2094,Z3087,Z4030⟩,⟨Z1277,Z2278,Z3500,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1288,(R Z2299 u61 61),Z3536⟩,⟨Z516,(R Z1494 u95 95),(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨Z721,Z1781,Z2804,Z3936⟩,⟨Z1027,Z2109,(R Z3095 u59 59),Z4036⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1341,Z2348,Z3594⟩,⟨(R u79 Z556 79),(R u32 Z1515 32),(R Z2671 u36 36),Z3829⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,(R (R Z2911 u104 104) u128 128),Z3955⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),(R Z3201 u61 61),Z4054⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4166,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1395 32),Z2380,Z3644⟩,⟨Z625,(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),Z2719,Z3861⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),(R Z2962 u123 123),Z3996⟩,⟨Z1167,Z2205,(R u63 (R u32 Z3271 32) 63),Z4090⟩⟩,⟨⟨(R u65 Z443 65),Z1436,Z2537,Z3735⟩,⟨(R u79 Z659 79),(R u98 Z1736 98),Z2756,Z3886⟩,⟨Z963,(R u40 (R u8 Z2021 8) 40),Z2997,Z4017⟩,⟨Z1248,(R u112 Z2255 112),Z3434,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1303 18),Z2307,Z3542⟩,⟨Z528,(R Z1498 u125 125),Z2623,Z3803⟩,⟨(R u79 Z761 79),Z1794,(R u127 (R u119 Z2841 119) 127),Z3941⟩,⟨Z1039,Z2117,Z3113,Z4040⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4154,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,(R (R Z1366 u31 31) u59 59),(R u112 Z2358 112),Z3614⟩,⟨(R u4 Z573 4),Z1534,Z2682,Z3835⟩,⟨(R u82 (R u65 Z864 65) 82),Z1882,Z2932,Z3959⟩,⟨(R u82 Z1107 82),Z2175,Z3223,Z4060⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R u32 Z1401 32),(R u112 Z2474 112),Z3683⟩,⟨Z637,(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3873⟩,⟨Z926,(R u98 Z1937 98),Z2968,Z4004⟩,⟨(R Z1176 u95 95),(R Z2220 u123 123),Z3319,Z4094⟩⟩,⟨⟨(R u65 Z450 65),Z1447,(R u34 (R u18 Z2551 18) 34),Z3741⟩,⟨Z669,(R u98 Z1742 98),Z2768,Z3922⟩,⟨Z970,Z2067,Z3012,Z4022⟩,⟨Z1260,(R u112 Z2261 112),Z3458,Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4142,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3564⟩,⟨(R u79 Z544 79),(R u32 Z1502 32),Z2636,Z3809⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1827 98),(R u127 (R u119 Z2849 119) 127),Z3945⟩,⟨Z1058,(R u34 Z2134 34),(R (R Z3120 u123 123) u128 128),Z4045⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4158,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1375,Z2365,Z3618⟩,⟨Z604,(R Z1547 u96 96),Z2694,Z3841⟩,⟨(R u82 Z902 82),Z1893,(R (R Z2938 u59 59) u61 61),Z3983⟩,⟨(R u82 Z1120 82),Z2188,(R (R Z3227 u125 125) u128 128),Z4064⟩⟩,⟨⟨(R u79 Z344 79),(R u32 Z1411 32),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3708⟩,⟨(R u79 Z647 79),(R u98 (R u65 Z1692 65) 98),Z2733,Z3877⟩,⟨Z937,Z1969,Z2977,Z4008⟩,⟨(R (R Z1233 u72 72) u96 96),Z2226,Z3328,Z4098⟩⟩,⟨⟨Z469,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨(R Z694 u16 16),Z1764,Z2787,Z3927⟩,⟨(R u82 Z997 82),Z2083,Z3017,Z4027⟩,⟨Z1271,(R u112 Z2268 112),Z3493,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨(R u79 Z550 79),Z1509,Z2652,Z3823⟩,⟨(R u112 (R u79 Z810 79) 112),Z1852,Z2859,Z3950⟩,⟨Z1072,(R u98 Z2151 98),Z3194,Z4049⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4162,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1390 u95 95) u123 123),(R u112 Z2370 112),Z3633⟩,⟨(R Z615 u68 68),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),Z2699,Z3854⟩,⟨(R u82 Z909 82),Z1903,Z2958,Z3992⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R Z2195 u59 59),(R u63 Z3265 63),Z4082⟩⟩,⟨⟨(R u1 Z420 1),Z1424,Z2511,Z3721⟩,⟨Z654,(R u98 Z1730 98),Z2745,Z3882⟩,⟨Z951,(R u119 Z2003 119),Z2990,Z4012⟩,⟨Z1239,(R u112 Z2250 112),Z3337,Z4102⟩⟩,⟨⟨(R Z510 u66 66),Z1478,Z2594,Z3787⟩,⟨Z701,Z1777,Z2799,Z3932⟩,⟨(R u82 Z1009 82),Z2096,Z3091,Z4031⟩,⟨Z1280,Z2281,Z3505,Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
