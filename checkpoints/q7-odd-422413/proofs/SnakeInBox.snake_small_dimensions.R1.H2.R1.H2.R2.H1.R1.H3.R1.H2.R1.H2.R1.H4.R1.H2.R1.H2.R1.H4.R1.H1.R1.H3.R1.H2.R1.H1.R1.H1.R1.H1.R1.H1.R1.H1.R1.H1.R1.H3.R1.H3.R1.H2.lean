import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2570227 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126456320278586) (lf 90119) (lf 90119)) (lf 1400875) (lf 6510223433) (lf 3195139)) (node (node (lf 2080514063) (lf 138555109113976) (lf 2080514063) (lf 2080514063)) (lf 7084346957107568115856) (lf 66526963769417) (lf 3547567)) (node (lf 100615582834835) (lf 136902151184567) (lf 128108608413863) (lf 3424633)) (node (lf 88521223381137) (lf 1876181) (lf 1085498367919587536) (lf 737310))) (node (node (node (lf 4764917767) (lf 14362001475) (lf 4764917767) (lf 4764917767)) (lf 7315234859) (lf 47834460741651) (lf 3457297)) (node (lf 10035389090457605750792) (lf 3825639475) (lf 51133398212635) (lf 3490127)) (node (lf 101715631349909) (lf 1531963) (lf 136904835915945) (lf 105562780467216)) (node (lf 434221) (lf 5973286983) (lf 2007157) (lf 12886237248))) (node (node (node (lf 110511187435657) (lf 786522) (lf 110511187435657) (lf 110511187435657)) (lf 1360112928808026126) (lf 14295916693) (lf 3490079)) (node (lf 3422773267) (lf 1396146674501828630) (lf 68725987057693) (lf 3473761)) (node (lf 50029725442067) (lf 16980074653) (lf 130857723248842) (lf 117657945423896)) (node (lf 88859811120682653817520134) (lf 8560262142083443769480) (lf 66527500640313) (lf 102266258800686))) (node (node (node (lf 11476787339) (lf 16108003440) (lf 11476787339) (lf 11476787339)) (lf 91882494649641645356941328) (lf 122610110881943) (lf 3522863)) (node (lf 86321931657363) (lf 35737953558553) (lf 1089997568963535010) (lf 3178861)) (node (lf 1279072873654468620) (lf 175926222979120) (lf 139104396091597) (lf 117658213859356)) (node (lf 1384489) (lf 15906480331) (lf 942171) (lf 117659958689846)))) (node (node (node (node (lf 1138823) (lf 138550948364346) (lf 1138823) (lf 1138823)) (lf 102816082665643) (lf 7583965201) (lf 3326211)) (node (lf 3154239499) (lf 32439284424723) (lf 136903762043093) (lf 3260741)) (node (lf 118209782161559) (lf 106115288703129) (lf 1071984270166769830) (lf 3187075)) (node (lf 88521156264080) (lf 6912925767) (lf 1990771) (lf 15435874334))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (lf 1417387) (lf 133605092925651) (lf 3211543)) (node (lf 97317584773257) (lf 7852171285) (lf 6107521051) (lf 3424599)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 132506789159081) (lf 126453501706256)) (node (lf 1482915) (lf 5973286921) (lf 139104933028083) (lf 737315))) (node (node (node (lf 1138699) (lf 16107044954) (lf 1138699) (lf 1138699)) (lf 1071953480082833550) (lf 14832803989) (lf 3260709)) (node (lf 14161191059) (lf 101717107957911) (lf 138553297895628) (lf 3162467)) (node (lf 50029859659795) (lf 16980123821) (lf 130857051963562) (lf 131951596797976)) (node (lf 100616656707719) (lf 12175256454401242972170) (lf 1693419987324829752) (lf 11677679662))) (node (node (node (lf 13624500363) (lf 16644874360) (lf 13624500363) (lf 13624500363)) (lf 106114751783081) (lf 122609976533143) (lf 3359031)) (node (lf 954862087519248530) (lf 66524279136281) (lf 958565) (lf 3285391)) (node (lf 10537361549) (lf 106115221553312) (lf 16175194343) (lf 131951865233436)) (node (lf 7046766601) (lf 15906611405) (lf 8389566557) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 12885688384) (lf 1335435) (lf 1335435)) (lf 11611234443) (lf 132505178579089) (lf 3514795)) (node (lf 3154370575) (lf 133603213615283) (lf 136903762043033) (lf 3211591)) (node (lf 963853893275631750) (lf 136902151184553) (lf 62129454243913) (lf 3383707)) (node (lf 319523) (lf 118210990497927) (lf 134706483716307) (lf 16912449566))) (node (node (node (lf 13355901063) (lf 14362083414) (lf 13355901063) (lf 13355901063)) (lf 1417357) (lf 1744981) (lf 3326235)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 53332555817037) (lf 3211609)) (node (lf 7969822190145161576584) (lf 12953542837) (lf 9150666052578913616040) (lf 138548129792016)) (node (lf 1482925) (lf 15638012103) (lf 139104664576181) (lf 16107044899))) (node (node (node (lf 2885902347) (lf 1876064) (lf 2885902347) (lf 2885902347)) (lf 62125695688749) (lf 1540279456911474758) (lf 3162411)) (node (lf 12013756563) (lf 101167352135846) (lf 1827030) (lf 3342691)) (node (lf 85232590957988797898440714) (lf 864793395117523100) (lf 13429734148748914294828) (lf 10469228572)) (node (lf 127005875364007) (lf 6241755211) (lf 136904835801273) (lf 126455514972206))) (node (node (node (lf 9887797121270329483274) (lf 133056342933606) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849681) (lf 999917878962077846) (lf 3522871)) (node (lf 17044108140551) (lf 35737953443865) (lf 2007269) (lf 3482023)) (node (lf 14832345237) (lf 811075) (lf 16040911023) (lf 286750)) (node (lf 15637749927) (lf 5033746447) (lf 139104664527069) (lf 138550679928886)))) (node (node (node (node (lf 4764803079) (lf 131954281152576) (lf 4764803079) (lf 4764803079)) (lf 12550758539) (lf 131955422757008) (lf 3227913)) (node (lf 95667176464522) (lf 133603213598867) (lf 977398781112287384) (lf 3342667)) (node (lf 84122774184073) (lf 9150449853405433594024) (lf 136905372803303) (lf 10939924496)) (node (lf 1368227) (lf 126457260597382) (lf 134156727894226) (lf 12215148598))) (node (node (node (lf 9740205152083657170950) (lf 131955757547606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189316623) (lf 7852499029) (lf 3359007)) (node (lf 1543675923) (lf 2007221) (lf 68725987057749) (lf 3318163)) (node (lf 17044376608779) (lf 12550840477) (lf 15906660523) (lf 95667712540696)) (node (lf 1368103) (lf 14027399305) (lf 9150688575524852891828) (lf 16644333688))) (node (node (node (lf 10403029131) (lf 16643981408) (lf 10403029131) (lf 10403029131)) (lf 62125695688721) (lf 122610110882003) (lf 3408175)) (node (lf 1220629) (lf 1515577) (lf 193520556769360) (lf 3506535)) (node (lf 102265051635858) (lf 1581121) (lf 16175177901) (lf 100066027552796)) (node (lf 8486322024707362447522) (lf 7315628109) (lf 136904768684216) (lf 138550143057966))) (node (node (node (lf 774704907479523466) (lf 136355548954736) (lf 774704907479523466) (lf 774704907479523466)) (lf 106114751733905) (lf 53332287348761) (lf 3440961)) (node (lf 30238650327059) (lf 101717107974297) (lf 1612345848116068390) (lf 3309941)) (node (lf 157232243359766) (lf 1745097) (lf 1657386792527724592) (lf 12482723870)) (node (lf 12416524425) (lf 183623408467982) (lf 1958111) (lf 12482986042))))) (node (node (node (node (node (lf 286731) (lf 131953878499386) (lf 286731) (lf 286731)) (lf 32438747504683) (lf 7583965257) (lf 3227907)) (node (lf 3154255887) (lf 8855234388183685070992) (lf 53332287234073) (lf 3178821)) (node (lf 118207768879251) (lf 101717107875993) (lf 131407143526567) (lf 3449251)) (node (lf 106113677893785) (lf 125358554317000) (lf 1085498367919587504) (lf 786462))) (node (node (node (lf 9597689991) (lf 737347) (lf 9597689991) (lf 9597689991)) (lf 3288702989) (lf 63228026216531) (lf 3490065)) (node (lf 88520417992841) (lf 7852171315) (lf 6241869851) (lf 3539279)) (node (lf 101715094446217) (lf 3959840811) (lf 128108608430249) (lf 117657408552976)) (node (lf 10773348927599370633250) (lf 7047028807) (lf 68727597867093) (lf 1335363))) (node (node (node (lf 110512261177481) (lf 827482) (lf 110512261177481) (lf 110512261177481)) (lf 792729753094504590) (lf 14832836821) (lf 3522847)) (node (lf 10134659219) (lf 1396146674501730326) (lf 105181121517887267174711324) (lf 3490145)) (node (lf 32437539397643) (lf 12953493661) (lf 130857723248810) (lf 10201284632)) (node (lf 100617059377319) (lf 1663051) (lf 1693419988130267224) (lf 105564793733166))) (node (node (node (lf 13624270987) (lf 16241279077) (lf 13624270987) (lf 13624270987)) (lf 106114751783085) (lf 122609976631495) (lf 3178801)) (node (lf 117108525703317) (lf 66524816023607) (lf 827491) (lf 3244397)) (node (lf 1279072873654419468) (lf 12953526449) (lf 139104396091565) (lf 10469720092)) (node (lf 2751782921) (lf 13758980237) (lf 942139) (lf 12214550582)))) (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (lf 11745468587) (lf 62128917192781) (lf 3350935)) (node (lf 25840603750407) (lf 92487031319405306755432466) (lf 119311441764505) (lf 3293509)) (node (lf 118209782145171) (lf 136902151184565) (lf 1071983720075411622) (lf 3219847)) (node (lf 105563922071704) (lf 6912794631) (lf 7852679219) (lf 16107044894))) (node (node (node (lf 11208351879) (lf 16643981379) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 133605092909203) (lf 3424537)) (node (lf 114909770817673) (lf 12416622771) (lf 12765561280206010400794) (lf 3473751)) (node (lf 7969714099905612644488) (lf 12550824107) (lf 136904835670185) (lf 131951059927056)) (node (lf 1417385) (lf 7047028745) (lf 136905641320661) (lf 1335386))) (node (node (node (lf 1812062219) (lf 16241279066) (lf 1812062219) (lf 1812062219)) (lf 1071952929991475342) (lf 16443416725) (lf 3309861)) (node (lf 10403111059) (lf 101717107859607) (lf 121510263619740) (lf 3228003)) (node (lf 32437673615371) (lf 16980123805) (lf 1941613) (lf 133051108442136)) (node (lf 127005875314855) (lf 13758980235) (lf 136905641238745) (lf 11677728814))) (node (node (node (lf 7453250302387237781643) (lf 16912449637) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524493969) (lf 999917878962176198) (lf 3424567)) (node (lf 954862087519273109) (lf 35737953542169) (lf 1876195) (lf 3375473)) (node (lf 14832345243) (lf 581699) (lf 16175194287) (lf 133051376877596)) (node (lf 11879653543) (lf 14832738445) (lf 8389501021) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 12885729344) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 132505178546321) (lf 3547567)) (node (lf 96216999387275) (lf 102816619585683) (lf 136903762026649) (lf 3342663)) (node (lf 1253401) (lf 136902151184537) (lf 66527500755017) (lf 83572547584016)) (node (lf 352291) (lf 127007083520135) (lf 134706483716275) (lf 11677319203))) (node (node (node (lf 13356032135) (lf 14362124374) (lf 13356032135) (lf 13356032135)) (lf 1941677) (lf 6241820755) (lf 3375389)) (node (lf 7674638256168252850316) (lf 1515701) (lf 68725987057755) (lf 3277145)) (node (lf 7969822190145161560200) (lf 12953542829) (lf 16040960227) (lf 85772107743256)) (node (lf 1876141) (lf 13490512009) (lf 134706483601589) (lf 16107462768))) (node (node (node (lf 5033385995) (lf 15435874400) (lf 5033385995) (lf 5033385995)) (lf 35737416622121) (lf 1540279456911474710) (lf 3244331)) (node (lf 14161240211) (lf 101167352135830) (lf 1585320401323098192) (lf 3359079)) (node (lf 102814874558611) (lf 1135012671697354924) (lf 13429788191944442740780) (lf 10469269532)) (node (lf 127005338427527) (lf 7315497035) (lf 136905574121688) (lf 131953073193006))) (node (node (node (lf 9887797121271134789642) (lf 136354877866086) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 106114751766673) (lf 999917328870719638) (lf 3391803)) (node (lf 30238650343447) (lf 66524816023577) (lf 1892455) (lf 3506545)) (node (lf 8117288054694580748428) (lf 696397) (lf 1974385) (lf 1335326)) (node (lf 12416589993) (lf 183623811153990) (lf 16980549869) (lf 105565599039546)))) (node (node (node (node (lf 1543626759) (lf 133053792796736) (lf 1543626759) (lf 1543626759)) (lf 6862972516324592599178) (lf 131955422724240) (lf 3326217)) (node (lf 95667176464518) (lf 6863008549520194945170) (lf 1117012018828214424) (lf 3359055)) (node (lf 101715094462613) (lf 9150449853405433594008) (lf 132506789404873) (lf 95667175669776)) (node (lf 1400995) (lf 126458200121478) (lf 134156727894194) (lf 12482723875))) (node (node (node (lf 84122371432583) (lf 133055269191766) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417126) (lf 14564368595) (lf 3408159)) (node (lf 1812127763) (lf 1499191) (lf 53332555767837) (lf 3375457)) (node (lf 32437673631771) (lf 16980074677) (lf 15906463915) (lf 100065759117336)) (node (lf 30239724199943) (lf 15638143177) (lf 9298262528114529304756) (lf 16912449571))) (node (node (node (lf 11476770955) (lf 16912449632) (lf 11476770955) (lf 11476770955)) (lf 62126769446957) (lf 119311441748167) (lf 3440943)) (node (lf 15944596496403) (lf 35737953558581) (lf 1859683) (lf 3539303)) (node (lf 102265051635850) (lf 175926222979120) (lf 16980484301) (lf 102265050841116)) (node (lf 8486285992611741450374) (lf 6241755149) (lf 1024115) (lf 102266795671606))) (node (node (node (lf 918828892453707914) (lf 138554572243056) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607913) (lf 66526426882073) (lf 3473729)) (node (lf 30238650327047) (lf 136901614297269) (lf 1612345298024710182) (lf 3342709)) (node (lf 157232243359758) (lf 1876169) (lf 1657386792259289136) (lf 12885426206)) (node (lf 15637881001) (lf 1712209) (lf 1949918) (lf 12483035194))))) (node (node (node (node (node (lf 286739) (lf 133053390143546) (lf 286739) (lf 286739)) (lf 32438747488267) (lf 7584096337) (lf 3285391)) (node (lf 25840603750411) (lf 1466419) (lf 66526963769369) (lf 3195205)) (node (lf 100615582834823) (lf 136901614297257) (lf 1071984270166999238) (lf 3506553)) (node (lf 106113677893777) (lf 1630279) (lf 1085498367919390896) (lf 827422))) (node (node (node (lf 11208302727) (lf 786499) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 50033618214931) (lf 3522833)) (node (lf 114909770817679) (lf 3825639445) (lf 6107586635) (lf 3342675)) (node (lf 101715631349897) (lf 3959840795) (lf 136905372803273) (lf 9664413712)) (node (lf 1384611) (lf 5973352521) (lf 68727597867061) (lf 14362001443))) (node (node (node (lf 756688309946753158) (lf 1876058) (lf 756688309946753158) (lf 756688309946753158)) (lf 1071953480082866342) (lf 16443449557) (lf 3178789)) (node (lf 10403094675) (lf 1396146124410372118) (lf 139103053717661) (lf 3514795)) (node (lf 50029725442059) (lf 16980123829) (lf 130857723052202) (lf 10201333784)) (node (lf 96218610196615) (lf 6107537483) (lf 1693419988130267192) (lf 11677491246))) (node (node (node (lf 11476885643) (lf 16242221170) (lf 11476885643) (lf 11476885643)) (lf 97318524526737) (lf 122609976631447) (lf 3277107)) (node (lf 117110136316053) (lf 31339772715033) (lf 860261) (lf 3309933)) (node (lf 10805813403) (lf 12953526433) (lf 9298240007367613317292) (lf 10469769244)) (node (lf 3825606697) (lf 14832771277) (lf 745531) (lf 12214599734)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 102815948431499) (lf 53331750395921) (lf 3449251)) (node (lf 2080497671) (lf 102816619602099) (lf 136903762043081) (lf 3342661)) (node (lf 118209782145159) (lf 136901614280857) (lf 1908841) (lf 3391869)) (node (lf 105563922071696) (lf 98531217821732469624815622) (lf 7718330451) (lf 16241279006))) (node (node (node (lf 13355835527) (lf 16912449603) (lf 13355835527) (lf 13355835527)) (lf 1450157) (lf 117661972979858) (lf 3490073)) (node (lf 6493974569610265067656) (lf 1482931) (lf 1810525) (lf 3490135)) (node (lf 7969822190145161576596) (lf 12550824091) (lf 8855486620552901755048) (lf 133050571571216)) (node (lf 1482921) (lf 14027399367) (lf 136905641320629) (lf 1335392))) (node (node (node (lf 2885804043) (lf 16643981402) (lf 2885804043) (lf 2885804043)) (lf 1450033) (lf 9003002018649834406036) (lf 3326245)) (node (lf 12013723795) (lf 100617327796375) (lf 138553297895580) (lf 3260771)) (node (lf 50029859659787) (lf 16980025501) (lf 68727060930637) (lf 136349643374616)) (node (lf 127004935774343) (lf 13691871370) (lf 136905641238713) (lf 11677769774))) (node (node (node (lf 15944059559947) (lf 16913309820) (lf 15944059559947) (lf 15944059559947)) (lf 132503030849705) (lf 999917878962176150) (lf 3473719)) (node (lf 1237015) (lf 66524816023605) (lf 1908965) (lf 3441009)) (node (lf 10805813397) (lf 614467) (lf 1958119) (lf 136349911810076)) (node (lf 12416524455) (lf 15906480269) (lf 68727329366109) (lf 131953610063926)))) (node (node (node (node (lf 89070240874630) (lf 15369502784) (lf 89070240874630) (lf 89070240874630)) (lf 12550791339) (lf 131955422757064) (lf 3383707)) (node (lf 96216999387271) (lf 133603213631667) (lf 136903761928345) (lf 3162443)) (node (lf 10330573028832560988180) (lf 136901614182553) (lf 66528037642313) (lf 85771570872336)) (node (lf 417827) (lf 127008023044231) (lf 134706483585203) (lf 11678277678))) (node (node (node (lf 7305658333200028598407) (lf 15369683030) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 6241853525) (lf 3391773)) (node (lf 7674638256168252850312) (lf 16443187381) (lf 53332555816989) (lf 3359067)) (node (lf 1269787) (lf 12953542813) (lf 16040960171) (lf 10200793112)) (node (lf 1876149) (lf 14564335817) (lf 139104933028053) (lf 16241680498))) (node (node (node (lf 5033517067) (lf 16107044960) (lf 5033517067) (lf 5033517067)) (lf 35737416622097) (lf 1540279456911376406) (lf 3309867)) (node (lf 14161436819) (lf 101167352037526) (lf 193520556802136) (lf 3424615)) (node (lf 102814874558603) (lf 1135009372759752860) (lf 16980517101) (lf 10940022812)) (node (lf 127005875298439) (lf 7315529805) (lf 136905574121656) (lf 133052584837166))) (node (node (node (lf 86321394720907) (lf 138553901154406) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607917) (lf 1777753) (lf 3350935)) (node (lf 47830836387863) (lf 66524279021593) (lf 1612345848116297798) (lf 3539313)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 1657386792527921232) (lf 11677319198)) (node (lf 11879653513) (lf 183623811153934) (lf 16980484317) (lf 12482797626)))) (node (node (node (node (lf 4764852231) (lf 136352327729216) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 1728595) (lf 3244301)) (node (lf 1187857) (lf 8929043885775664726162) (lf 6241869907) (lf 3440975)) (node (lf 101715631349911) (lf 9150449853405433495704) (lf 132506789404841) (lf 100065222246416)) (node (lf 1466531) (lf 1646665) (lf 134156727763122) (lf 12483584058))) (node (node (node (lf 110512261111943) (lf 136353804124246) (lf 110512261111943) (lf 110512261111943)) (lf 1360113478899417102) (lf 14832804051) (lf 3440927)) (node (lf 3422740499) (lf 31339772698647) (lf 68725987057741) (lf 3408225)) (node (lf 50029859676187) (lf 12550774941) (lf 16040878251) (lf 102264782405656)) (node (lf 56628540203047) (lf 14564270217) (lf 9298276040562678857908) (lf 16912769148))) (node (node (node (lf 13624254603) (lf 15435874405) (lf 13624254603) (lf 13624254603)) (lf 62126769446953) (lf 119311441748119) (lf 3457327)) (node (lf 29139004497941) (lf 31339772813337) (lf 13060808269526108487714) (lf 3228009)) (node (lf 1286173) (lf 21475369016) (lf 16980484269) (lf 105563585773596)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 1024091) (lf 105565330604086))) (node (node (node (lf 1171471) (lf 136355683172466) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 66526963769429) (lf 3506497)) (node (lf 47832447049751) (lf 106115288719529) (lf 131407277777123) (lf 3252619)) (node (lf 157232243326990) (lf 1745101) (lf 132507057856689) (lf 548894)) (node (lf 15637749897) (lf 6510223437) (lf 3162371) (lf 12483076154))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136351925076026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10994520700901422022666) (lf 6510223377) (lf 3293443)) (node (lf 2080497675) (lf 32439284441139) (lf 103972048106303450790821912) (lf 3227973)) (node (lf 118207768879239) (lf 136901614297241) (lf 1071984270166999206) (lf 3539321)) (node (lf 106113677861009) (lf 6912811079) (lf 1085498367650955440) (lf 1875998))) (node (node (node (lf 13355786375) (lf 15435874371) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 102158438020455122562727954) (lf 3178773)) (node (lf 114909770817677) (lf 7852204085) (lf 6107586587) (lf 3359063)) (node (lf 119309428072601) (lf 3959775259) (lf 136905372803241) (lf 9664462864)) (node (lf 1417379) (lf 7047159881) (lf 112434676543674628493180980) (lf 14362632278))) (node (node (node (lf 900812294652502150) (lf 15435874394) (lf 900812294652502150) (lf 900812294652502150)) (lf 1071953480082866318) (lf 16443482325) (lf 3227941)) (node (lf 12013707411) (lf 101717107957927) (lf 139103053652125) (lf 3539297)) (node (lf 32437673615379) (lf 12953428125) (lf 129757540335786) (lf 126454038577176)) (node (lf 127005338443943) (lf 6107521035) (lf 1693419988130136120) (lf 117659421818926))) (node (node (node (lf 13624369291) (lf 16643981413) (lf 13624369291) (lf 13624369291)) (lf 132503030849709) (lf 118211661586583) (lf 3309875)) (node (lf 954862087250813074) (lf 66524279136297) (lf 893029) (lf 3342701)) (node (lf 10537361557) (lf 12953460897) (lf 1974511) (lf 10469810204)) (node (lf 7046832169) (lf 15906513101) (lf 2072701) (lf 12214640694)))) (node (node (node (node (lf 1204363) (lf 12885639232) (lf 1204363) (lf 1204363)) (lf 12550774955) (lf 62128917192721) (lf 3482023)) (node (lf 3154239495) (lf 133602945179827) (lf 119311441666201) (lf 3162439)) (node (lf 819738705199775878) (lf 106115288604825) (lf 66528037642343) (lf 3416479)) (node (lf 105563922038928) (lf 127008023060679) (lf 7718330419) (lf 16643981342))) (node (node (node (lf 11208417415) (lf 14362034262) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 133055135768722) (lf 3244315)) (node (lf 7674566190327676371080) (lf 12148170901) (lf 53332555817045) (lf 3539287)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 9150634525732254580904) (lf 136349106503696)) (node (lf 1876137) (lf 14564270279) (lf 139104664576213) (lf 15436374118))) (node (node (node (lf 5033287691) (lf 16912449626) (lf 5033287691) (lf 5033287691)) (lf 35737416622125) (lf 1761367) (lf 3309863)) (node (lf 14161207443) (lf 828762948696850582) (lf 138553297830044) (lf 3309923)) (node (lf 50031738740763) (lf 16979959965) (lf 68727060930605) (lf 138548666662936)) (node (lf 100617059360903) (lf 1679437) (lf 136905641107641) (lf 15369355310))) (node (node (node (lf 24740957921293) (lf 131956831289446) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607919) (lf 972895731106496662) (lf 3506487)) (node (lf 17044108140563) (lf 66524279119897) (lf 1941733) (lf 3457393)) (node (lf 10537312397) (lf 680003) (lf 1958063) (lf 138548935098396)) (node (lf 11342766217) (lf 8707854109071898132620) (lf 1711436585663037532) (lf 136351656640566)))) (node (node (node (node (lf 2617319431) (lf 126456722931776) (lf 2617319431) (lf 2617319431)) (lf 11745452171) (lf 114912656949392) (lf 3178761)) (node (lf 79174434898054) (lf 133602945163411) (lf 1117012018962530504) (lf 3244363)) (node (lf 10330573028832560988168) (lf 7084382990303170461848) (lf 108807751488355205353373736) (lf 9663922192)) (node (lf 811043) (lf 117661167575174) (lf 133605898215603) (lf 12214255651))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 5973385237) (lf 3522845)) (node (lf 7674638256168252833928) (lf 1482901) (lf 68725718605853) (lf 3244381)) (node (lf 17044376608787) (lf 16980123835) (lf 15906660555) (lf 10939990040)) (node (lf 1026919682631073954) (lf 15638077641) (lf 139104933028021) (lf 16643981347))) (node (node (node (lf 9597722763) (lf 16241279072) (lf 9597722763) (lf 9597722763)) (lf 62126769446959) (lf 1540278906820018198) (lf 3359023)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 193520556802128) (lf 3457383)) (node (lf 85772310036618) (lf 1135012671294636188) (lf 16175177933) (lf 95667980976156)) (node (lf 6715398561535624495238) (lf 5436448781) (lf 136905573990584) (lf 136351119769646))) (node (node (node (lf 112710479126669) (lf 133057014022256) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 66526963769431) (lf 3375425)) (node (lf 47832447000599) (lf 106115288719541) (lf 1612345848116297766) (lf 3178869)) (node (lf 1288046537603203086) (lf 1679561) (lf 1657386792527921200) (lf 12214255646)) (node (lf 15637815465) (lf 183623811121166) (lf 139104597410012) (lf 117660227125306)))) (node (node (node (node (lf 2617434119) (lf 138551351017536) (lf 2617434119) (lf 2617434119)) (lf 3020251149) (lf 50033618231379) (lf 3293453)) (node (lf 10035389090457605750796) (lf 8929061900174174208146) (lf 6241869899) (lf 3457359)) (node (lf 119307817394327) (lf 9150449853405299277976) (lf 136904835915977) (lf 102264245534736)) (node (lf 1859747) (lf 5436416071) (lf 133605831098546) (lf 12885426211))) (node (node (node (lf 92919001391241) (lf 138552827412566) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899384334) (lf 16443416787) (lf 3473695)) (node (lf 5570224147) (lf 1396146674501828646) (lf 53332555702301) (lf 3440993)) (node (lf 32437539397651) (lf 16980074669) (lf 15235375275) (lf 105563317338136)) (node (lf 56628540137479) (lf 15638012041) (lf 2039929) (lf 100067235512366))) (node (node (node (lf 10403045515) (lf 16107044965) (lf 10403045515) (lf 10403045515)) (lf 62126769446929) (lf 122610110881991) (lf 3506479)) (node (lf 10182981059645284720658) (lf 66524279136309) (lf 16309346531) (lf 3309929)) (node (lf 1279072873654468628) (lf 21475369008) (lf 15906480301) (lf 10469531676)) (node (lf 8486322024707295297670) (lf 14832738507) (lf 1024059) (lf 12214362166))) (node (node (node (lf 25840603766799) (lf 138554706460786) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607889) (lf 53332287332377) (lf 3522881)) (node (lf 84023517546404981246148614) (lf 106115288719513) (lf 128108608643271) (lf 3375481)) (node (lf 1288046537603203086) (lf 1876173) (lf 132507057660081) (lf 14362001438)) (node (lf 8560118009301034123400) (lf 7583965261) (lf 3187075) (lf 15369453626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0a441c4e70aa5 0x1c82442c25904be 0x2216442871b04ae 0xe0a443c40507e5) (w 0x1c443694889876a 0x223638886389117 0x22460bc888f8cee 0x1b54449c7030cb5)) (q (w 0x214c2878858912b 0x143c2428746912f 0x226e38886769133 0x21e442a84850e91) (w 0x227e0a78178913b 0x18f233fc6130cfd 0x19f2450c6d50e06 0x228e32083610c22))) (q (q (w 0x19e4452c7030e01 0xd84454c5c5114f 0x1c0438186ec9157 0x22be26f8504915b) (w 0x195a247c48f0705 0x223437f48b18e22 0x22d638186be9167 0x22e626c88b78e02)) (q (w 0x143c2e148bb8b8e 0x22fe44686ba917b 0x1c4437f48c182fa 0x231638886ba9187) (w 0x22f427a888b0dfd 0x183c36b48c78a1e 0x23260f682d28daf 0x226c32b48cb85ae)))) (q (q (q (w 0x233646186689137 0x2222467c1f10a61 0x1c4437548d187ba 0x2356309864291a7) (w 0x8042a148d782f6 0x236e37e86e291b3 0x1a1a46ec5530c8e 0x236e1ba855311b6)) (q (w 0x92a311c6c50c45 0x6f411d48df842a 0x238e14a82d291c3 0xd82472c5910a81) (w 0x12d43b448e784ae 0x1bc431f48e99092 0x41c23848eb8cba 0x23be0a7817a91db))) (q (q (w 0xd8426c85c10af5 0x23c633b86bb0dd6 0x23ce0ce82990029 0x16f247ac2e3057d) (w 0x234c36948f7856a 0x1724456857691f3 0x23f61d6839891f7 0x23fe12380630a89)) (q (w 0x240610582670ab2 0xd72481c8eb02f5 0x185630a89058cee 0x3cc0be46578cae) (w 0x2426155829a920f 0x1762485c5550b01 0x16a42ce490d8922 0xd7c447817c921f))))) (q (q (q (q (w 0x207c19a88089223 0x245618481b69227 0x244c1a583410fe5 0x245e3d380149227) (w 0x19f448cc6c50d85 0x1a7a48ec4d71237 0x1b14350491f8de2 0x19aa490c65f0d43)) (q (w 0x22fc26b460d8c1a 0x1ad20bbc1771247 0x177440446b58e22 0x19ca493c7f9124b) (w 0x1eac00a46738e1e 0x1fe40a981550f57 0x247648e835e9253 0x52495c7bd0029))) (q (q (w 0x1eb400a47a18f42 0x1e763ce80148f5b 0x19341ba860b0d19 0x24561878914925b) (w 0xd7a247c48b091d 0x183c32e492f9236 0x24c633d823f0cbb 0x24ce0d981b506a1)) (q (w 0x5660ad800f02b1 0xb0a0adc7110cd1 0x229c2e34935919a 0x24e60ad8676926f) (w 0x1844337493b8586 0x24fe32082c3127b 0x250627784f10bed 0x18f44a1c7030d51)))) (q (q (q (w 0x1a9a4a3c455128b 0x252e37f89498e22 0x1bd24a6c60d0c79 0xb124a7c57b0c26) (w 0x5249ec641127a 0x184c33047998f32 0x11544a1869c8c27 0xb8c41e495187ee)) (q (w 0x1fba4a9c80d0fc2 0x25563f287e108ee 0x1c324abc9490d75 0x1844320470d8e1e) (w 0x19060f881b68c23 0x1f9440882e310b1 0xa2c302866492b3 0x1e9c0db46058c92))) (q (q (w 0x1a0c1ba4649906a 0x21b43de81b68f4f 0x68c305864c8f7b 0xdd4152868d0c17) (w 0x256e2d485d68c9b 0x176427885ad0c81 0x166a320c1990bae 0x22c435d495d89e2)) (q (w 0x67416b495f847e 0x85412249618332 0x259610a854492c7 0x166a46ec8dd0345) (w 0x137c2a149678b52 0x25ae498835e92d3 0x1aec4b6c7110d35 0x174a4b8c3f712df)))))) (q (q (q (q (q (w 0x247c31f49738b52 0x16124bbc3f712eb 0x224c33549798ac2 0x11240b880e88cd7) (w 0x251c0be4171856e 0x30e06181708893 0x13e2449c7030d39 0x228c0be497b8a1e)) (q (w 0x25fe3ca801492fb 0x20324b0c9610029 0xabc074495192a2 0x1d9409e88409303) (w 0x13ac27885989307 0x8fc475817c930b 0x262647e8586930f 0x14ba0edc19903b5))) (q (q (w 0x262e2c28583076e 0x263627684f10ba9 0x263e080829305a5 0x26461da83bb0b0d) (w 0x15124c9c60f0ddd 0x11dc3eb499580ce 0x12dc42049978f8e 0x151225bc76510b6)) (q (w 0x15924ccc2290466 0x17221f3c4ef07ce 0xc6a4cdc575115a 0xd8218dc31d035a) (w 0x7b40ec431d84aa 0x1f8c0de8846933b 0x26863358240933f 0x19144d1c7090bf9)))) (q (q (q (w 0x17124d2c1a3000e 0x12142e349a78a1a 0x8f444d835e9353 0x17fc2fe80069357) (w 0xb0c46685c88bfb 0xb84171874c8bff 0x7660cc81d8919b 0x26b60d581ad06a9)) (q (w 0x26be3df82e30f85 0x26a24d8c1bd0481 0x6f427d49a985d2 0x67c27584e09367) (w 0x194033854889c3 0x8042a58542936b 0x1840318548936f 0x26ee17183609373))) (q (q (w 0x1a6a4dec5550a85 0x183c33d48d391a6 0x26fe2d085f68c1f 0x1bba4e0c215048d) (w 0x1bbe1b0860f8c1e 0x1dea4e1c5550bed 0x24e416049c585c6 0x91a4e3c35d1273)) (q (w 0x7fa4e4c229045a 0x6f415f43bd877a 0x273628684f49397 0x7fa34ac7090d29) (w 0x20624e7c3b30762 0x95439549d18b0e 0x8dc12b89d38fa6 0x274e44289d293ab))))) (q (q (q (q (w 0x20724ebc9490dd5 0x1c0c36a49d985d2 0x24d649a85c493b7 0x2776017803308e5) (w 0x1a6a4efc4430705 0x7dc29748c39186 0xd42297c5810b0a 0x6ac18f49e1845a)) (q (w 0x27962a5854493c7 0x7fa4f3c43d0705 0x7ec29649e98a1a 0x19824f5c5d30bae) (w 0x7b40ed4661929e 0xb5c4f6c2d3129f 0x1cde39b801493df 0x1a0a4f8c6ed0af5))) (q (q (w 0x268e1ba80071346 0x166a0d2c1a50029 0xa5416b49f389b6 0x27de14a832e93eb) (w 0xda2496c92d0345 0x11142fb49f9845a 0x1efc170873893f7 0x6bc021838293fb)) (q (w 0x27fe1d783968087 0x133a500c92f09a9 0x1362266c4cd06fa 0x1b1437944cf881e) (w 0x83c0f681b69407 0xcbc16982d70566 0x123c4764a05852a 0x281e223859891db)))) (q (q (q (w 0x174a504c47909a9 0x175a505c52b091a 0x68a506c5d303f6 0x162e151858b0c0a) (w 0x2c2302c5e51091 0x25a2507c3e507d6 0x251422949698ada 0x43400a494582f2)) (q (w 0x22fc26a4a118216 0x167a50ac1791427 0xf1c4d14a17852a 0x137c2cc4a19878a) (w 0x287611985f69437 0xb0450fc94d02f9 0xacc11981b69443 0x288e2eb8a0d0bee))) (q (q (w 0x1362512c93706b9 0x268a513c45512ae 0x1362514c425083e 0x28b60bd8a2b917e) (w 0x5e2517c081080e 0x22e42e44a318276 0x11a45cc50f090a 0x8e05b80b30046)) (q (w 0x166a501ca030d85 0x17cc2b24a33852a 0x75c0d581eb0b0e 0x15742de4a358bf2) (w 0xb1c0db85d9146f 0x167c1588a350396 0xeb421685070b32 0xe5c4ff83790762))))))) (q (q (q (q (q (q (w 0x27fe26f85f90a86 0x6dc51ac5590a61 0x28d251cc5b30b56 0xa3c16381b70bae) (w 0x28e42cc859b0876 0x1f0251ac1f10706 0x28165028a3b8bca 0x1f3c3ca842d08ca)) (q (w 0x28dc0db4a3d8f92 0x28f42cc859f0562 0x75c51a83790a3e 0x1e54282850b03e2) (w 0x28d626f85f90f9e 0x1f0c51bc9af06b9 0x28fe2ee87d8947b 0x16641c18a418b5e))) (q (q (w 0x28d44ff8463071e 0x150c1e580670f92 0x17e43e787950a92 0xa6a4ffc00f09be) (w 0x16642cf82190b66 0x3c3ca84df13fe 0x11bc2458738946b 0xb02521c0ed01e6)) (q (w 0x167436282850cde 0x11bc08b84450c5a 0x1ce4087848505d2 0x45e3df87751486) (w 0x1132316c2850b39 0x17743ec85af0bea 0x45c245846f0232 0x28d41cc8037001e)))) (q (q (q (w 0x45e3e587c909a2 0x46626c896f07e5 0x24562fc89991229 0x1d426a84b50ead) (w 0x1c44035871b0d76 0x2884334807d0102 0x167429c82850582 0x1f2c23a84450b32)) (q (w 0x18b2522c0f308de 0x19bc2e382c10b42 0x1ab438886c50dfe 0xe2423d84550d4e) (w 0x43c0798a450f8e 0x28d43e8800f0eea 0x18b63df873905d2 0x18e4388863302bd))) (q (q (w 0x1d5c09e84b502f2 0x18e206cc0d901c6 0x18ce0bc86158c2a 0x26bc522c757027a) (w 0x4cc0c381810f86 0x15fc20a40d981b2 0x2882057c0ad015e 0x111c03e859d050a)) (q (w 0xdf403a8173015e 0x47448a87c3148a 0x1e5406c82d90236 0x1d63e587bf0f9e) (w 0x101c1fa897502f9 0x11bc03a871b0102 0x1efc521848b0f96 0x18b408b877509a2))))) (q (q (q (q (w 0x2be51a83990f92 0x101c254849f02ed 0x45c03a871b0102 0x1dd43e5846f1486) (w 0x18b405787bf0916 0x1d651a83990f92 0x1f62057c94d0581 0x1d426840d98aaa)) (q (w 0xaac2ac81b680eb 0x45e2eb8a0d13d6 0x14342ea82d90581 0x1b1433786d909ea) (w 0x1efc08dc4550d5a 0x3dc39c4177850a 0x1f1c1c481770926 0x136c08b84750912))) (q (q (w 0x1e542d585990b3a 0x5de3e887bf0f9e 0x135206cc0d90fa5 0x1f5a316c6a9116a) (w 0x1d651a817700ea 0x1a9c0bc84a708a5 0x1aec34087110c86 0x1aa607e81778d8e)) (q (w 0x167245aca2b02f1 0x24562d58489022e 0x143c4a6c4050ae9 0x17743ec85550fa6) (w 0x152c31c87110dd6 0x1f5c523c179148b 0x1f243e58a43122a 0x1f443e787950eea)))) (q (q (q (w 0x1ce407b811a9493 0xa1408b84750926 0x1f3c3ca85ab0b3a 0x5e208bc7bf0fa2) (w 0x1dd408dc0fd128e 0x251e3e38997026a 0x13d42ee850f01b1 0x251c3e540d98db2)) (q (w 0x29243e38389022e 0x152426d81350f7e 0xe642fc807500ca 0x245203aca350fa2) (w 0x281208bc5ab1436 0x24563e487cf0f2a 0x24524a3c21913ed 0x1f040a7817901da))) (q (q (w 0x1f2c4a38a450eea 0x1f5c03a87d10f92 0x24563ca87cf022e 0x72c502c51d0a0d) (w 0x16bc0db8565146b 0x27fc2cc82110b66 0xdf43e7879509be 0x100426c4a498bf2)) (q (w 0x293614a8a3a9497 0x11bc2228a4f8b3a 0x1dd452387c901da 0x245409a87cb0f92) (w 0x1e5408b87d70732 0x1d452487d10f9e 0x245613c836880eb 0x291e36784dd09e9)))))) (q (q (q (q (q (w 0x166203ac07509a1 0x14dc3e48a499482 0x17943e4407580ea 0x16ac2ce88f30f82) (w 0x14e41974a5180ea 0x1f0409a88f30b3e 0x290c522889f02f2 0x1dd41cc87c90f96)) (q (w 0x1f02521c7d100ea 0x290c2684a538bbe 0x86a521ca510fae 0x167c2a488f30456) (w 0xe642374a518bf2 0x295e2ee87c894ab 0x16742d78a598fb2 0x137c52187bf052e))) (q (q (w 0x1e5403a801514a2 0x167c4798a529487 0x14dc2cc85af0fb2 0x1d5a03ac0751486) (w 0x12d43ec85378682 0x45c2684a438966 0x289208bc7cf0f2a 0x7243e182d105b2)) (q (w 0x26640ab81b7066a 0x167419785a10b66 0x1e5450b82950a72 0x289600580090f9e) (w 0x29460e4830305a9 0x28ea354c6a909a9 0x1c6a512c7c9144a 0x8d404084150162)))) (q (q (q (w 0x6dc0bd8559045e 0x1f04147814f148a 0xb452889f505ae 0x11bc39c80270066) (w 0x28445128475090a 0x17e41be87cf0f2a 0x1f243ba80750012 0x280c2ba44158f96)) (q (w 0x143c2028a1189aa 0x1f642aa87d31486 0x17943e0854b0bba 0x2d40c0807a944b) (w 0x15640db827d0162 0x101420387d30e36 0x290c14884d707f6 0x4ba522c7cf0f2a))) (q (q (w 0x291414d890901ca 0x136c06c86c50d86 0xb452085990b3a 0x41c2378385004e) (w 0x289423a84850e72 0x1e543e487cb082a 0x1d4005800906fa 0x1056346837481cb)) (q (w 0x5e2346c12d0e71 0x3942684a25826a 0x3963e881170fae 0x24072837d0799) (w 0x73450240e580ea 0x141a08bc1b70aca 0x6ac51c85050066 0x16642d985af022e))))) (q (q (q (q (w 0x1d4072837d09be 0x1d63e787950bf2 0x19a2072c1090e71 0x26bc16084d5118a) (w 0x290c35446698f7e 0x266a354c7751476 0x43a4cdc50f080a 0x122c2ce80cd149a)) (q (w 0x2816239846b088a 0x1f3c354847513d5 0x166429985fa8d53 0x13d251cc0750b56) (w 0x101447cc57511f2 0x1b143564a458a1e 0x3f422a80d90d5b 0x3661c487bf0eea))) (q (q (w 0x1f4c529c555147d 0x29042cc84db148a 0x23ca52dc54b0712 0x296c3e34a5d8432) (w 0x281451c87cb0fae 0x1f4403a87c90732 0x28e61cc846a940b 0x143c45e88ad0ae9)) (q (w 0xd72456c7d10fa6 0x297e3638a5b8cfe 0x11b2338c6810ce1 0x11ca530c46b0062) (w 0xba41c287bf021a 0x1ce43eb899b148a 0x11d424584890f96 0x1554354499b94c2)))) (q (q (q (w 0x1f443df80d90fae 0x1f1c2ce8a4d0f96 0x16bc2cc84db1336 0x1f4450285550fa6) (w 0x265a06cc54b00ea 0x1f2c06c847513d6 0x166426d899b0f9e 0x28142aa87d30b5e)) (q (w 0x1f643e8854b00ea 0x135203ac7c914ae 0x101445640d994be 0x137c52446a98fa6) (w 0x19c4162407580ea 0x1d603a87c8915b 0x15e24cdca611471 0x101426b4a05880a))) (q (q (w 0x29262ad8a3e9473 0x1d63e780750706 0xb4c526c02f03b5 0x6b45264a6385a2) (w 0x1f22526c2d105a6 0x10fc4f5407580ea 0x1f3c52483830876 0x275c2284a6580ea)) (q (w 0x265c20283890aea 0x29241c184290f8e 0x1f4c53287d70a1e 0x1d420e854b0f9e) (w 0x275e52987cb0fa2 0x1f22524c0fd02f1 0x1c2434149d793ae 0x1be2341c3750d92)))))))) (q (q (q (q (q (q (q (w 0xdd42d3868b0d72 0x299628784f494a7 0x1762533c1f305a9 0x29a6290850703da) (w 0x141a535c21b0a91 0x166a536c5210396 0x288a537c5ad051e 0x16a41c1843b087a)) (q (w 0x1a1c1ba4a238ab6 0x29c62b685fa8d0f 0x288c51f4a7393ae 0x1f243ca87cf00ea) (w 0x141c01983969447 0x142a53bc50514eb 0x15d2467c505119e 0x1bac53b84050a1a))) (q (q (w 0x265c22886a70e22 0x152c53984630f8e 0xe143e98075083a 0x137c2b68a23119e) (w 0x288e3e587cf13ae 0x142a535c3cd14d5 0x29ac004839703ae 0x14740db828f0522)) (q (w 0x166c2b684df14ee 0x155c1c18429087e 0x1f3c3ca8a230ab2 0x1d64eb84df00ea) (w 0x15124ebc5a90bed 0x173c1694a238786 0x1ce407988b494d7 0x1d5c23a8491027a)))) (q (q (q (w 0x16a44eb84c713d6 0x29ce3e785dd0fb2 0x293a53cc4610c81 0x1efc2ee87d90b52) (w 0x1dd43e4840514e6 0x1f3c1c180750f96 0x12942284a4f8fa6 0x1c4434d86a7110e)) (q (w 0xe2420284d30d76 0x12b423a87c90f96 0x1f642d489d713d6 0x293c3e387cf14ae) (w 0x12963e880750fa6 0x181c28886b9148d 0x109400d80071452 0xfdc2288455078e))) (q (q (w 0x1b6434d86a7110e 0x1b0c35d86c50e22 0x1446202838909a6 0x1672514c1f10a59) (w 0x134a523c5ad051e 0x126a4abc45512ae 0x293e23584730212 0xe1c52bc68b06e9)) (q (w 0x136c32584f50d72 0x16940f285990346 0x17242bd85a10b46 0x1c1436c86f3117a) (w 0x134c2a786c30d8a 0x29ce202850f1422 0x11d453984b30f91 0x1e4c3e287cb1336))))) (q (q (q (q (w 0xe0c1e787d10f9a 0x12943eb87d30f9e 0x168426d859894f7 0x167c15885bc94fb) (w 0x12cc5394a7f8b32 0x1e4c3e289971503 0x1f443eb83cf0f9a 0x12943e983830f96)) (q (w 0x29ee3e48a7b0f9e 0x1a74269849f110d 0x1b5438887030d76 0x27c2541c4050da6) (w 0x154c38189f1844a 0x170c35486e10e02 0x166436485a10e12 0x1e4c3e284db09ba))) (q (q (w 0x1f4428785890f9a 0x13d22a9c7d3080a 0x1f4c3e8850f1506 0x22f425689be950b) (w 0x26fe35d86ff09a6 0x290c38186bf09a5 0x1c062d085c30e02 0x290c14283370cd1)) (q (w 0x17943e087010b3a 0xe142398a4f01da 0x101423a8553150a 0xe0c1e787cb1336) (w 0x12943eb850f0f9e 0x29ec3ec87d10fa6 0xe242a98a848cd3 0xf3c3e889970e03)))) (q (q (q (w 0x1f2c3e387c90fae 0xe0c53d87c90cd2 0x236a334c4a50f9e 0x120423e8a7b844a) (w 0x1bac4df85750af6 0x1f6428787cd0f8a 0x2a1e45b85c2937f 0x3b433e89f5146d)) (q (w 0x4f436181790d8a 0x290c3ab87c309a6 0x13dc0dc8341066e 0x18e43ec850f0aa6) (w 0x1c442f287c10da6 0x1f4c3e88405137e 0xf2c10c85448aa7 0x11bc0838103002a))) (q (q (w 0x1b3c26e84f5070a 0x1ce41ba868b0d72 0x11d4242848108fa 0x1f142f287c10aa6) (w 0x16243e687950f26 0x26fc38886d30a1e 0x1f441e787d3080a 0x1f2c3ba87c90bba)) (q (w 0x2a022a9c5f90fae 0x1f443e687930f8a 0x265c38087d7079e 0x1f5c3e983cf0fa2) (w 0x19a43e585530f8e 0x1d43e78383094a 0x159c2fd44a58f92 0x160429381b68aa7)))))) (q (q (q (q (q (w 0xf7c1f282ad1332 0x159c2d489d70b3a 0x1d41c184a5147e 0x135a334c7950f9e) (w 0x204345c3f512de 0x14dc3e04701880e 0xfd229bc14f027a 0x2a0626b8a37893e)) (q (w 0x1c4437886bb0d3e 0x5ec31cc6390c7e 0x2042ee87d90a6e 0x107c50c4a898eea) (w 0x1144289801f084a 0x1a9c27a84fb07e6 0x1b1438886d90d36 0x134c4ab86c30d76))) (q (q (w 0x2a2438d44258712 0x14bc1fd84110f96 0x1f3c1c180750cd2 0x5ea252c4a50ace) (w 0x19a634f86f10c7e 0x136234fc08107ee 0x12943e446a792e2 0x25c6244899a894b)) (q (w 0xf14388869b110d 0x12cc26985110d76 0x11d422189d70fb2 0x1f4c4f58389080a) (w 0x1f343c987c50ace 0x1f4403a85890f9e 0x1f2c3e385fb0b56 0x1a6e3e484a512e2)))) (q (q (q (w 0xaac0db833f1475 0x1224506859d0bae 0x1f3c3ca84a50b56 0x134434d4711947e) (w 0x129234dc7c90e22 0x159c29747119482 0x221c46188bc92e3 0x1c4638887c89187)) (q (w 0x29cc2a6c54d1421 0x101428787c90966 0x1e4c3e285670fa6 0x1f5c3e585fb0f9a) (w 0x1f6423a87d10d36 0x1c4425284430bee 0x265c5424a3f80ea 0x166426d87d70f96))) (q (q (w 0x1f443e383890ace 0x1c4434d899b0f92 0x38c2264711947e 0x1c4638885fa889b) (w 0x150c2a080690799 0x1f4453287d2947f 0x29cc202854c9513 0xbcc072454d8a1e)) (q (w 0x231a072c7c3135e 0xe242a68a450bda 0x17b644986d48a9b 0x166426d8a850f91) (w 0x1f6236ac7d10712 0x109425684b30bee 0x224e3e687930f8a 0x13d426c88c50da5))))) (q (q (q (q (w 0x1b4e3e885830a1a 0x289c14780fd0f7d 0x1b4c13e8277036e 0x14bc1fd84170eea) (w 0xe243e589970daa 0x1f441be87cf0f2a 0x16743e385f90fae 0x1a6c388859909b6)) (q (w 0x150236ac075094a 0x153446184db0786 0xf0c08c454d8712 0x6da461c5f90a82) (w 0x136c369827d04ee 0x14bc1fd84171186 0x1f141c4854d0fa6 0x1f3c3e687950f26))) (q (q (w 0x1f2c4cb85f90fa2 0x16842d985af0fb2 0x1f5c38887c70daa 0x1a6c03a84a506fa) (w 0xe14076846e8a9b 0x1b643218a8902f2 0x1b0c36386c50d02 0x14dc256844309ae)) (q (w 0x10142ee87d90bee 0xa5451e46438fa6 0x19f42f287c1066e 0x12b426b86c30d8a) (w 0xfec2ee87d90bee 0x1f3c2ce86430a5e 0x136c52087750fae 0x15343e587c9147e)))) (q (q (q (w 0xdf434d87110bf2 0x221a252c075094a 0x8a410d454d8712 0xfec26c46438656) (w 0x167c03486428d37 0x137c2a0879512d2 0x1296252856d00ea 0xd82361c08102f5)) (q (w 0x20438d46c585c2 0x1b5618085d68da7 0xa7a388c0c71301 0x6640eb429f833a) (w 0x77e0cc81de83af 0x16ea2dcc4f10b71 0x67414e45bb89e2 0x86e0cd821a853b))) (q (q (w 0xa6a0eec19903b9 0x13c447b429b833a 0x16f627885bc8e37 0x14c2296c4ed0a59) (w 0x13bc2b2453189da 0x1e560ce89088acb 0x2672461c35913a5 0x67432148c58332)) (q (w 0x169e27485a68c87 0xf221c6c36b0719 0x64c10343c986da 0x145e2728516840f) (w 0x1542145c1950515 0xdbc21344e789ce 0x7060c881c0884f 0x294226ec19709b9))))))) (q (q (q (q (q (q (w 0x15ac4804551820a 0x162e274858a918f 0x45a47bc36d1431 0x11dc2124117801a) (w 0x181e3038006884b 0x1a304c609000d 0x180c00346018c02 0x180e32281a2800f)) (q (w 0x68a322c6470345 0x1a141ba41a38c96 0xdd634483748c8f 0x18aa31ac70f0c69) (w 0x1bc4310462b8e06 0x189634086248c43 0x1b2231bc6810c6d 0x1c24347464b8e12))) (q (q (w 0x194638486508d03 0x191a300c70b0c01 0x1bf436546478e16 0x186637e86188d0b) (w 0x1a344c6fd0db9 0x1bf432240078dfa 0x1a1e37e86868c8b 0xdd2347c6e90d99)) (q (w 0x1ae430f43758dd2 0x181e35c86068c3f 0x186a35cc6b914ad 0x19d4318461b8cea) (w 0x182633a86088c63 0x520ccc1990029 0x67c00a41a98352 0x66e0cd8014833f)))) (q (q (q (w 0x520cec19d0029 0x1e8c00a41a7834e 0x1b263b980148ceb 0x52365c7af0029) (w 0x1ecc00a46cd8f6a 0x1ba63aa80148dbb 0x52378c7b90029 0x340db40158e32)) (q (w 0x4600881b6801b 0x1372009c013036d 0x162a0dbc4e306e2 0x13bc08b44dd832a) (w 0xb261648794822f 0x672271c02d0731 0x16122c5c011001a 0x33c4f746fd87d2))) (q (q (w 0x183c2bc47038016 0x181c333470986be 0x171c4a584528e17 0x1c6609e8a488e1f) (w 0x281a3aac5610a5d 0x10fc2cf4773887a 0x19a41fc47a38b36 0x1ece2b485fa8f5f)) (q (w 0x15e23dac385119d 0x33c21647b99326 0x242606a842c9203 0xd844a5c8a70b91) (w 0x4c006897e9303 0x23540be499d8022 0x19a633483f493a7 0x27ca503c0810812))))) (q (q (q (q (w 0xe544bf49f3850a 0x1c3e07b870e9433 0x234e2ba88d307e5 0x150251ec5590b09) (w 0x5e43ba4a418a96 0x1524115856494a3 0x394179868c94af 0x1f42346c7c305b2)) (q (w 0xac0cc4a73919e 0x1c3e174870e950b 0x29ca545c555147d 0x29ce3e783850712) (w 0xa0e1b4822d0505 0x183e1b0860f0af5 0x1c0a546c38909e9 0xae42dc470381aa))) (q (q (w 0x2a3e01684728b73 0x15022dcc5b90bed 0xfec4494a9187be 0x137c2c887d10a5e) (w 0x1d43eb87cf09b6 0x1362449c567094a 0x1f3c4ce4a939232 0x270a54ac22d133b)) (q (w 0x137c2c8852f07ca 0x15b45394a978ace 0x11441c487d109be 0x233a54cc4a5083a) (w 0x137c2b682191432 0x10ac03a87cf12d2 0x5c43464a19894a 0x16842e485f7066e)))) (q (q (q (w 0x28643e888bd0a1e 0x229454c87c70856 0x134c35d86bf1292 0x1d43eb87d3080a) (w 0x16c44ce468d894a 0x14bc2c089c30a3a 0x150c1ee83df041e 0x1d43e78a3f0a82)) (q (w 0x279c4e14a998ace 0x1a3454c8591152e 0x1f0403a84a51486 0x1f643e487cf0bca) (w 0x741c6468d8faa 0x1f2c2f0868c803b 0x131c1c1468d8f92 0x246451c4a9b898a))) (q (q (w 0x2a7e2f087c8953b 0x2a241f886b50955 0x14dc446888b02f6 0x10143e88775137e) (w 0x1f643eb87d31432 0xe0c1e7841d00ea 0x2a863e784a50852 0x6dc5508a971531)) (q (w 0xe0c1e786b90d9e 0x1f0403a84a50852 0x1f143e687cf0bca 0x11f424089970f92) (w 0x1f6454f87d50fae 0x28ee5218a3a9543 0x11362d784290899 0x1f2c3468a3b1541)))))) (q (q (q (q (q (w 0x79446e468d8f92 0x17242bd8225054e 0x237645e850f1422 0x125c1e78a190fa2) (w 0x1f04252843b0706 0x22942f087d50bca 0x134c36086bf1326 0x1f5c3c987cd0f9e)) (q (w 0x1f2c3e9840508ea 0x27ea24bc7cb1476 0x2a5c25249fb8886 0xe0c2f287c11532) (w 0x17843ea807513f6 0x1a3424b87d90f9e 0x1b8c27344978f92 0x15a428d850489cf))) (q (q (w 0xe3c282468d871e 0x2a861bb8a3e9477 0x1602346c4df0d19 0x160a551c3b1075a) (w 0xfca552c585076e 0x22ba00ec3f5003a 0x2a9e28688af8ada 0x15b4554c4df0a81)) (q (w 0xddc3da88869557 0x137c2a08a3f0786 0xa9c2d347b58ada 0x10a42cc45a78b92) (w 0x169c2e14aad8b5e 0x2abe2d8859a8b4f 0x72c16a4ab1851e 0x13c00d86089567)))) (q (q (q (w 0x1a9455ac3f707e6 0x114422a80bf084e 0x1a1c35b84c2817f 0x130e13f8368884f) (w 0xfdc1f9804f0791 0x1ade20284d88d4b 0x2942485c5671215 0xf6453d4a5181da)) (q (w 0x29ee28785750af6 0x270a55bc38508e1 0xeec2354ab98b42 0x2aee252838f115e) (w 0x2ad63528ab50d31 0x4ba55ec30305a5 0xf0c1fa4abf8e22 0x15d41c28aa69583))) (q (q (w 0x1b044a4899308a2 0xec42834aa78d76 0x14a454a4ac38a16 0x270c4858aa50b62) (w 0xfec20287d30aaa 0x16f438d8a4c952b 0x155447289c2949b 0x14a42c048e58ace)) (q (w 0x10943e84ac58a5e 0x28fc53884db084b 0x159c2aa8a43152a 0x1f243c987c50f9a) (w 0x22dc2d34ac786ee 0x178424e841f09a6 0x290c269441f8bba 0x107c22889430d7e))))) (q (q (q (q (w 0x13d40db864b0dee 0x1f441c4850f1506 0x2b1c3e9840514e2 0x1f542f287c1094a) (w 0x1f242ee87d90bc2 0x2b1c4498a98883f 0x1f044cb87c70fae 0x1f642f087d50bca)) (q (w 0x134a37bc7c90bba 0x1afc1f98893893e 0x11443558943123e 0x29c41c487d087e7) (w 0x1bdc3e9840507e6 0x1f1c3eb841f083a 0x109220fc7c9132e 0x28fc52184db09be))) (q (q (w 0x1f243c987c50f9a 0x29744ff44258bf2 0xa644ce81cd12fe 0x137c2cf8ac30522) (w 0x23e237bc4a50bf2 0x1aa41c4850f14fa 0x15743e986f70fa2 0x2a54212854b0aaa)) (q (w 0x10962fc84a506ee 0x270c2c88aa11531 0x2abc00946a98aaa 0x28fc216855d01aa) (w 0x29cc291837706f2 0xe243e884df115e 0x1f4c20283f3070a 0x17e4212841d0d52)))) (q (q (q (w 0x1f1c3eb87cf083e 0x1f542f287c1132e 0x1f242ee87d90bc2 0x1ed42f88598883f) (w 0xf142a6442589be 0x25b421287d10a22 0x1f4c20284d30d76 0x1f143e687cf0aa6)) (q (w 0x1f544cb87c70f26 0x1f242ee87d90bc2 0x28fa212c41f095a 0x144626f8aa907be) (w 0x15b4288854b154d 0x134c1f983890fa2 0x10742a987d3080a 0x1f544cb87c7084a))) (q (q (w 0x107c25687c90bc2 0x2a4c379441f89a2 0xe5423844258aea 0x1bde1c884708a9b) (w 0x169a3dacaa308d5 0x1b9c37d888306e6 0x8940f282a70c16 0x22942bd88bd0b92)) (q (w 0x284436086bf1326 0x5e2153c50f09a6 0xeec48546fb9246 0x15543da88bd876a) (w 0x1f3415347b58ace 0x1f4c3e884050f26 0x1be445285a691f3 0x12bc53d86b90dda))))))))) (q (q (q (q (q (q (q (q (w 0x1bb628782a70962 0x234c0db83c50d05 0x1a0e202850f148a 0x26bc469c8a906b9) (w 0x17dc2d083370f86 0x424341854b132f 0x11ac2368739070a 0x1bb423a847d090a)) (q (w 0x1f443e9850f080a 0x129455d839d0f6a 0x1f243c987c50f9a 0x1aa24d7c7d50fb2) (w 0x290c15346a98ace 0x1f042f087930f9a 0x27fe20285dd0bca 0x27c2522c109132d))) (q (q (w 0x27c6544888313b6 0x291423883850d06 0x1ce436786e5036e 0x120423e84850d72) (w 0xf3c28789ff08ea 0x286403a83830fa2 0x10a43e287cd0f9e 0x26bc35487d3080a)) (q (w 0x17743ec87d7083e 0x17943e085e10faa 0xa442cd49ff8f92 0x15744ce8a458b62) (w 0xe3c4578a3f0a46 0x148e1bb84df0ada 0x246426b84a314a1 0x15d437a86f311aa)))) (q (q (q (w 0x29ce08489970a96 0x1f642f287c108e2 0x1ce423a87c90bba 0x19c1974a7d890a) (w 0x8642c885950a8e 0x1a0c4bf854b0bee 0x11f453e83850722 0x148c3e8850f0dda)) (q (w 0x1f4c20289ff073a 0x1f344d7842b0d52 0x107c3eb87930f8a 0x17843ea85e50f82) (w 0x25fe3e485dd0fb2 0x3b407286d312f9 0x1f0c237824d04fa 0x22f45518aa5133a))) (q (q (w 0x12942d8833f066e 0x1f5c2aa86a91386 0x267455e818a81cb 0xcfc1a08337132e) (w 0x17dc28785950b62 0x1d424b84650fa2 0x1f643eb84a51432 0x29cc3e044978fa6)) (q (w 0x1ce42ee87d90bca 0x290c26b46a9890a 0x152c2ba86f31232 0x1b4e20285e50f82) (w 0x1b4c2fb8591147d 0x1f641bb85f908de 0x1f242f087d50bba 0xb4c0f6899c8da7))))) (q (q (q (q (w 0x16c419f859313ea 0x152c2fb8a3f132e 0x1aa436983850d06 0x143c376847508fa) (w 0xddc1ce85230fa2 0x3943e98405092e 0x1f344bf85f90eea 0x1f043eb87930f8a)) (q (w 0x1f542ee87d90bca 0x39620f87c90bc2 0x2a642148a970705 0xe762aa87cf094a) (w 0xde424bc3410995 0x1aa61ce852386ee 0x26fc09e888d14a1 0x11d43ab84710eea))) (q (q (w 0xe0c15383cf098e 0x286403a84290fa2 0x1e4c3e687cf094a 0x12b43ea87d90fae) (w 0x1aa43e485230fa6 0x27c2153c7d50fb2 0x1ae436786e5036e 0x120423e83cf0d06)) (q (w 0x1f4447c83830a1e 0x1f3c2528a190852 0x17743eb87c50f9a 0x17843ea85e50f82) (w 0x148c341c7d3080a 0x1f4c20282a7070a 0x1f642f287c10d52 0x1f242f087d50bba)))) (q (q (q (w 0xa9e07284ad083e 0x1ad40bd83f10955 0x10141e789bf111a 0x14443e983830fa2) (w 0x1a0c29b841d0852 0x1f3c2528075073a 0x1f542f287c10fae 0x1f242ee87d90bc2)) (q (w 0x1dd42fc80e5095a 0x394291841f054e 0x17942ee87c10fb2 0x3c21640e58f92) (w 0xe2422842a7879a 0x4c40618132873b 0xfc614a82d08187 0x1f2a20fc33f1339))) (q (q (w 0xb641ae40e581ca 0x1a9434a87a68957 0x141401981d68a47 0xaac14f45378a0e) (w 0xe0a341c2d705aa 0x28ea354c48d0912 0xebc53b46b58a3e 0x124c1c146d38a0a)) (q (w 0xc4c1b446e5892a 0x110c1f288888ddb 0x1e4e2ad83828eaf 0x13823e6c3130bb1) (w 0x182434c47d98ada 0x23e61e18a409113 0x11ba4bfc29305ad 0x175c16a843f0a02)))))) (q (q (q (q (q (w 0x265e18381090bb2 0x17624d7c2fb0bad 0x159c293858303e6 0x2a7c3ea49bf8aaa) (w 0x27c607b87be8fab 0xfec202890b0fa5 0x1b4c22d84a493ff 0x22bc26f856d075e)) (q (w 0x28ee535859a9433 0x14da4d7c5ad135d 0x14444eb4a4194d2 0x1d62b6851f00ea) (w 0x1672521c0f302f1 0x27f2528c5ad0522 0x1f0c1ae82d911c6 0x19fc2f287c1066e))) (q (q (w 0x117425684d50d8e 0x156c25289d70f92 0x1f3c354848d0922 0x296407284750f96) (w 0x1b5c27a47cf8faa 0x11442cd86ab09b6 0x10ec216838901aa 0x1d425287d1083a)) (q (w 0x16a423a850d0776 0xa544f840758f8e 0x12942ce84950e72 0x1f0424e8957083a) (w 0xe2423a85e507e6 0x1d450c89ff0fa2 0x296407285a90f96 0x1f243e787c70faa)))) (q (q (q (w 0x108444483c880eb 0x1144027801b06e6 0x252444383f7017e 0x134c4ab86bb12da) (w 0x125c4eb404f880a 0x1f04159841e87e7 0x175c50687c90bca 0x29643ea80750b52)) (q (w 0x24242cd407581ca 0xa5453140e58b32 0x137c2b686b4883f 0x6dc3258602892f) (w 0x1ce60fb852c894b 0x86a3e0c5570705 0x16d44f547cb8456 0x9dc2c247cf86f2))) (q (q (w 0xc1c52047d18ab2 0x6241b447d58bb2 0x22de45b84d49113 0x5f2471c3790995) (w 0xfec485490981fa 0x277e1ef89de92af 0x27c6215810b08d9 0x27f621485ab0b31)) (q (w 0x155445e89fb0705 0x27ee14c832e917b 0x1f524f3c3df13cd 0x1f562fc84df0a32) (w 0x136237cc6b90df1 0x2a1c26c49ff88ee 0xdf42b085b89433 0x290618a85d88b73))))) (q (q (q (q (w 0x280c2bd4a6b8a42 0x108e211845294e7 0x288253ec5b70bad 0xc442ec4a8381e6) (w 0x2a2615c85d4950f 0x233a549ca7309b1 0x25642e248cf89be 0xbc0678198952b)) (q (w 0xf5c21b864c952f 0x5840af81e50446 0x88e26080d883cb 0x1cea1ebc2f30fdd) (w 0x1b1c26b464d890a 0x2a7e10a832e9533 0x1efa553c4df0a91 0x85c12347bf9382))) (q (q (w 0x2aba55dc093155f 0x362557c09304e2 0x8f255ec48505e6 0x52c304489b9136) (w 0x94c3014ac7828e 0x5343034ac9849e 0x10444bc4acb8292 0x93c12981a292f3)) (q (w 0x2b3e156832e959b 0x1fa400980110f31 0x10ec2cc4ad1801a 0x2541244ad3888a) (w 0x2b5e26f8ad295ab 0x112256cc267048d 0x71c283444981ea 0x240621d890095b7)))) (q (q (q (w 0x15242a183e10799 0x2b7e4b783f495bb 0x2b422d3c6f90b4d 0xc3c1b446f98fd2) (w 0x143c4c047e984f2 0xefc011498184ae 0x772568c0b703fa 0x137c52b4ae183e2)) (q (w 0x16b42cd4a579552 0x71c1224aa98522 0x2b9609e817a95c7 0xb844ac84910e89) (w 0x2ba60dc823e95cf 0x11c2575c9db09ed 0x262a576c46b152e 0x8fa577c1ab04ce))) (q (q (w 0xf7420b46618cc2 0x8b4156835695e3 0x24ee49d836095e7 0xa6a57ac0cd0339) (w 0x2bde2cf85990562 0x11cc23683af0731 0x2bee45285c495f3 0x92a57ec1d105a9)) (q (w 0x24ea57fc19b0332 0x7c40eb493b85c2 0x2132580c5050a16 0x2b9c3f24b038a1e) (w 0x2c161c78b0095cf 0x8fa583c3950a15 0x1f2c2a04b09837a 0xe3c1c147cb8a92))))))) (q (q (q (q (q (q (w 0x7b414f82d29617 0x1a0e34181db035a 0x21a24f2c3c313c9 0x95c3624b0d931a) (w 0xeec1d884708d8b 0x2c462b387ca961f 0x2ada589c2330ac9 0xb42854ab788ea)) (q (w 0x6f44294b158056 0x2c660dc823a962f 0x76a3e0c9910f81 0x1bc4d24b1b8a02) (w 0x36c0af406d80da 0x16a4519406f8282 0x506195829a81b7 0x17dc1ef82ad0a8e))) (q (q (w 0x1aa40724b1d8ab6 0x166c2cc80d5163a 0xa6a58fcad30b52 0x2c7c0da84ef07e6) (w 0x166406a8b1d15a6 0x162a58ec5a90b36 0x1e5415584ed067e 0x2c742eb8a0d0ba6)) (q (w 0x16a42cd859901aa 0x150c1f08548963b 0x2c7e22c80e487c3 0x2c8604180910e2d) (w 0x2c8e40785dd103d 0x2c9642d85dd1081 0x15ea593c38907ed 0x17744244b29880a)))) (q (q (q (w 0x502596c87b1657 0x3541dd852d035a 0x10920a0c59b0b32 0x2cb45928425880a) (w 0x17744074b2f8a96 0x2cce58b87e49663 0x2b7e2028adf09b1 0xd403e8b2d164a)) (q (w 0x151c1e183cb033a 0x39422e845b165e 0x28a42868475163a 0x166c06a852d03fa) (w 0x166456983bb0706 0x3f4229445b89da 0x5060a0845a965f 0x1d222dc0910efd))) (q (q (w 0x1adc59649cb9396 0x272c3378919164a 0x17743f849cb88ea 0x21d259bc7e3166b) (w 0x272c59cc8470bba 0x11642fd856f166e 0x5042ea82d901ca 0x166c2cc8285163a)) (q (w 0x4ec3b4414195a6 0x216a4e5c8030f16 0x29c259dc7fb0bbe 0x5045698599163e) (w 0x2cf60f985d48283 0x2b4c0a08b1f0aa5 0x15642a141418b32 0x8cc2a14b1f8ace))))) (q (q (q (q (w 0xaac2c5820f167f 0x3542eb8795141a 0x5042e984ed0b36 0x22145944b418b32) (w 0x25f25a1c8191022 0x18fc4c98b431186 0x17743c048c382fa 0x2c844618b438f22)) (q (w 0xccc03180b100ea 0x2c741198547079a 0xddc2b7850d05b2 0x2c3c07683b7077e) (w 0x83c58f856d13d6 0x175c155858b0f2a 0x166c2cc80d5141a 0x17e40a085d309da))) (q (q (w 0x1741e643b79682 0x8b41db82350a8e 0x2d042b689eb06ee 0x162c3ca820f163e) (w 0x35450685d70556 0x174c276859b0b32 0x10141fa43b78282 0x1f40588b209187)) (q (w 0xde41db80e4961f 0x2c7c5a0856d13d6 0xaac276858b041e 0x175c50685d30f2a) (w 0x166c2cc80d50282 0xf8458985428283 0x1e56048877a876f 0x222c228858d09e9)))) (q (q (q (w 0x1b322c6c3891292 0x2c4e4328011001a 0x98e13482630b15 0x1ffc008800d0f39) (w 0x90c2b881dc8f3b 0x6641224b41848e 0x2d16008800d0336 0x325a3c7870021)) (q (w 0x2d1c3644b498f0e 0x17c5424b479692 0x1e72542c247048a 0x4c5a2479d8026) (w 0x1e1c0098b46968b 0x2d2600987a0968f 0x2d225a5c22f0a85 0x2d2640a800d0022))) (q (q (w 0x2d362cd87a30e35 0xcba5a7c56b0489 0xb1c18c4b518452 0xe5a155c1ed0556) (w 0x137c2854b539586 0x205c1c4880c96ab 0x2d6626f850696af 0x2d6e0f981ed0489)) (q (w 0x13625aec88b09ed 0x15ac577496f92de 0x150a5afc56315df 0x15bc1058b618aba) (w 0x2b064b68ac096c7 0x90e0f981ed0485 0x2d9625984b50edd 0x2d9e3b684850e65)))))) (q (q (q (q (q (w 0x2da642684850e85 0x2dae3fd84b50eb5 0x2be25b6c5550b05 0x23dc1fa4b6f8856) (w 0x2dc60e782d691ef 0x2b725b9c40709b1 0x15b42844b758ade 0x1d8c260884e96ef)) (q (w 0x18b42114b7996ca 0x18b610a8b748847 0xef246fc56f11bd 0x2de425b43bd8776) (w 0x2dd61888368896f 0x29862368a61021d 0x92256ac1c515a9 0x2dee2fc8029005e))) (q (q (w 0x2df616a82d115ea 0x2dfe2ef820f0ef1 0x28a25c0c20b163d 0x2e0e2ea85d70776) (w 0x11141bc8a290bb1 0xe2514cb830b76 0x106a00bc3a9002e 0x105a20cc41906ee)) (q (w 0x143c2bb441b86fa 0x9f45a34b8584ae 0x164c2704b8784ee 0x2e2e33f835e9713) (w 0x1e025c6c92f09b1 0xe25c7c78d0bc2 0x13641fb83a90032 0x270a00cc4070142)))) (q (q (q (w 0x15a42c143a98572 0x159c2c24b918a32 0x2e562b38aa49727 0x1e02511ca2307e9) (w 0x2e663bc8b978bca 0x255c26c4b9b867e 0x160a4abc67d1232 0xd7c1268b9d8ace)) (q (w 0x149c23a855512ae 0x2e7e23082d492af 0x1e0c4ab83370ef5 0x2e6419d8b47137e) (w 0x26fe209838292af 0x22ba5d0c4b30f01 0x2c425d1c3bb075e 0x72c0e3829b001e))) (q (q (w 0x29745a3851d0a0e 0x2aac2a48a570456 0xb52588c4df0ada 0x11dc08c4ba583f6) (w 0x2c438b8783081e 0x1e2c1e683dd07c6 0x1dfc53b851d03ee 0xe4c58a8027168e)) (q (w 0xa44479820f072a 0xe1426f856d1732 0x46603483c30f1e 0x2e9e1cb800b0859) (w 0x2ea61ca842b0d91 0x1e8c5d48aa1174d 0x14ec03481190b3e 0x8fa08cc4df0ada))))) (q (q (q (q (w 0x17cc53f453b9242 0xde41c782a70b32 0x4641f085430f0e 0x1e42153c4df0ada) (w 0xe5c5568aa18bba 0xe0c3c083cd0012 0x1e1c08c83e1054e 0x2c4208cc4df0ada)) (q (w 0x10a455685990b66 0xa9e26f837d0f46 0x14dc1478b4d05a5 0x141a2d9c1ad0a62) (w 0x166c14d81cb174a 0x119c2d985bd168e 0xe0c2ab855b14fe 0x85c10c8397054e))) (q (q (w 0x8ac3c38009001e 0x15b408c85491556 0x1e4c53f446789be 0x1e1c1ca8ba9054e) (w 0xa9e08c8aab09be 0xe0c5d3855b14fd 0x92410d45b389be 0x295c08b857d0522)) (q (w 0x2c542a48aab0456 0x137c3d1837d0ada 0x100c1ff85a6822f 0x25244c986ff0aea) (w 0x1cd423d84510d56 0x7ec20e8441025e 0x16bc3c585310b32 0x2b5c08b85e70aaa)))) (q (q (q (w 0x9c01885b30862 0x29dc1cb850d0a02 0x1e1c23382a70efe 0x15b42c487850efa) (w 0x152c3c7838509be 0x2c2018c1191556 0x90411d8b21049a 0xfdc2038782822f)) (q (w 0xa9e05887171642 0x16c41cbc5df0f21 0x2d1c29b828f0b36 0x197c35082a703d6) (w 0x16c3ba8779022e 0xe144dc82170432 0x15241008aab0456 0xecc1d883ad0232))) (q (q (w 0x15b40188ac30372 0x11ec387405b89be 0x2a5c064812f0e6a 0x1f2c14c859f083a) (w 0x7b40e581c70eee 0x2aac11585b1168e 0x168426f856d0a92 0x1c3c1698776822f)) (q (w 0x324097873508f6 0x1c6c20e80d5152e 0x3942d0811714fe 0x2b0c3bf805b0d92) (w 0xebc1c783930766 0x1e3c08c803106f2 0xc626f856d0f0e 0x157402dc22912d1)))))))) (q (q (q (q (q (q (q (w 0xa3c5368b470193 0x15b42d48b1d0b36 0xc60188b4309be 0x45e2ab851b0705) (w 0x45c298837714ad 0x166c3d185ad0b62 0x2aac5808b47051e 0x2403482170422)) (q (w 0x15b428581f10f0e 0x45e01888af09be 0xa4436481d30435 0x4662cc859b01aa) (w 0x6c408c85b11685 0x15b4018850b022e 0x2dfc5a3411789be 0x15b428581f1022e))) (q (q (w 0x46601888af09be 0x2d1c08c8b9b0f21 0x15b428581f1022e 0x45e01888af09be) (w 0x16c42cd82911731 0x142c0f8855d168e 0x45c2a18031115e 0xc65a1856d09be)) (q (w 0xd1408bc3970ef1 0x17643c741198662 0x1762153c47508ee 0x11ec3a243938602) (w 0x11e442c439788ee 0x1d02201c3970e9a 0x1cd2218c831090a 0x35414f4467890a)))) (q (q (q (w 0x20f228dc2b10b2a 0x266a201c4030862 0x13da1d8c46b0762 0x15bc2fd45a78dae) (w 0x18603082448b67 0xb5416880cd053d 0x1c6e10b88fe8e1f 0x1e32030c0610491)) (q (w 0x11143e047cb8062 0x9223e0c5d90baa 0xa6a47fc1f703e2 0x29b60638711066a) (w 0x240253bc4050fd9 0x15bc4b2490188ba 0xe5e1cb843092cb 0x162a00bc1e3002d))) (q (q (w 0x15c457141e38026 0x162e0d98b5e8863 0x2dc254bc56716d9 0xabc5364ad7821a) (w 0x1136245844c94db 0x1c6a571c35915cd 0x261453f471b8ade 0x1f3e1c087ce94ff)) (q (w 0x2e0a3eac7d50f65 0x12244cb4ae7931a 0x264004809a932f 0x26e262844c8133) (w 0x2bba226c56d14ad 0x15b42884a578366 0x233e2b688ce8a23 0x2bbe19b83310b79))))) (q (q (q (q (w 0x166a3cec7ff0f39 0x2a3a588c7a30b7a 0x15543f64a8f8052 0x22bc26f8a74962b) (w 0x2d7e48c84d494eb 0x2d125b6c4070e61 0x6da5b8c2fd05ee 0xf741e64b7f8da2)) (q (w 0x2e962778a3e9707 0x2ea62758ba786fe 0x2eae17e82f71339 0x2eb614f800b03b5) (w 0x2ebe27684ef0b05 0x262a5d8c38910e9 0x2ece2b581d10386 0x2ed616a81d115cd))) (q (q (w 0x14c62838ac30a61 0x2ede43a850f1101 0x150c2a080690435 0x1a4113821a9773) (w 0x166a034c9691556 0x1b40b14bbb8a06 0x58e204872680db 0x2ef62a183e10ac9)) (q (w 0x1bc257fc01315fd 0x21a400680110026 0x2d4e5a9850a977f 0x55a45bc8b70b91) (w 0xfb403d4bc18196 0xccc1988b4480f7 0x295e2ac8a569787 0x2d325e2c10905a5)))) (q (q (q (w 0x7ac1f84b4d852a 0x15bc5b84bc7883e 0x4c0cf4b7189d6 0x2f26275800d0022) (w 0x6625e5c28d03c5 0x143c2e24bcd8026 0x2f462a58964979f 0x2f4e09c81370c11)) (q (w 0x151a5eac1c9059d 0xcba3ecc5450fb2 0xbc1694bd78196 0xb4a5ecc29507e2) (w 0x2f6e01781c91796 0x126a15ac2b50b35 0xa342dd4bdd875e 0x15bc2a445bb852a))) (q (q (w 0x237c2b789b897bf 0x2f8e2a587d897c3 0xb4a5a5cb4b1779 0x72c5e54be58216) (w 0x2d0a5f3c2d305aa 0xe2405f4be9866e 0x11ec07b85fe817f 0x2d6c5e4447b85d2)) (q (w 0xc145e445ff8566 0xc5c2eb4beb85f6 0xd6e498835a97db 0x2fbe18181c305a9) (w 0x2fc6009800d0335 0xb5c16982b303da 0xbf45e48b1097e7 0x7141224bf58602)))))) (q (q (q (q (q (w 0x2a5a5fbc27b0ad6 0x8fa5fcc27b0a4e 0x4ec3b14bfb912a 0x2ffe0bd88ef17fb) (w 0x66c600c5671379 0x440068c039792 0xd242df8b0d0026 0x17525fccbf9068a)) (q (w 0x10441c14c058b52 0x2ff60a78bfc980f 0x300a604c5690a6d 0x300e5fc830b0622) (w 0x2f24190821b1801 0x8dc5fc830b0622 0x302c19b87fe9817 0xc441858c03001a))) (q (q (w 0xd8c54b4c0397f2 0x300c0088c0b89da 0x300e5fc830b0622 0xc446018c0b0025) (w 0x2d12601cbf90616 0x2674137856b175e 0x2fe4188830b1806 0x3f40798740933b)) (q (w 0x26761a4899c9807 0x1ba43d684b50f55 0x302e0088013001a 0x44009800d0f59) (w 0x303609e875a8f5b 0x300c39d80f50fc1 0x6f407987469807 0x8f447588ee981f)))) (q (q (q (w 0x1eb642887ac9823 0x261a609c0131625 0x24841fa4c15837a 0x6f44394921847a) (w 0x24446048738fde 0x2441fc4c179472 0x306e07e82c29833 0x1bbe12b86ef1709)) (q (w 0x27ca60ec1eb0495 0x171447a84f70b42 0x27ce452860d13b6 0x1e0a5b0c20f16c1) (w 0x80411d4c1f8122 0x308e11682449843 0xd7a612c09102f5 0x24411f4c2784ae))) (q (q (w 0x30ae170835c9853 0xb42616c3ed0ac9 0x41c0cd4c2f8602 0x148454341078206) (w 0x30c60488986950f 0x25f2619c09102f9 0x174a61ac25500fe 0x206261bc4f109da)) (q (w 0xa6a442c9d5110a 0xa542ce49d5801e 0xb8449c86c49873 0x24e6066846c8d8b) (w 0x30ee2f28215100d 0x12924f1c1b113c5 0x12e435c44a58b4a 0x30f6179835c8d73))))) (q (q (q (q (w 0x81a594c9931651 0x9ac3244c3f809a 0x12e420a4c4184ca 0x30fc11f4c43897a) (w 0x12045254c3f8476 0x1ae625e86b89497 0x94417382df0c15 0xb9e561838285bf)) (q (w 0x230a46dc3d911b5 0x17f247cc94d11f2 0x19142734c458296 0x311e09d876089cf) (w 0x312613682670c91 0x312e2cf87a30859 0x17ea626c30f0c91 0x1aec51c4c4f8ad6))) (q (q (w 0x6e41224c51911a 0x16b418585d698a7 0x315e07d85fc98ab 0x269a62cc51d152d) (w 0x103c4184c5b8b42 0x1fdc2f2882e98bb 0x31862ad86e498bf 0x132a631c47d0829)) (q (w 0xac5704c65887a 0x31a6446817a98cf 0x2234615c6771855 0x270c41c4c6b9486) (w 0x1fdc2f1883a98db 0x149c37285d898df 0x22e2638c3150ac2 0x23543614c73880a)))) (q (q (q (w 0x20fa63ac4d70d8e 0x28fa63bc7f70bbe 0xe8c28b4c798822 0xe0a1d1c4f709f6) (w 0x145e2c2899107d2 0x30224c8c8a5134d 0x1a626f80690afa 0x13da15ec2bd02f9)) (q (w 0x1b4430181b703ce 0x21404586090bfa 0x79e0de823b0482 0x315a2bec1471889) (w 0x197412049a781f2 0x31160db84f69813 0x269c0bf4c578d9e 0x79c127823a98f7))) (q (q (w 0x23d414382890646 0x19dc458815b1116 0x79e0de835d0bc6 0x181a143c4df1639) (w 0xa6a63ec08b010a 0x15545c94c7f81aa 0x137c2d782e69903 0x300c3bf42e78ada)) (q (w 0x145e22185169907 0x2d4a642c8eb0479 0x1ac42434b5389be 0x8bc2a246b18c8e) (w 0x10444df4c87844e 0x22c457482d4937f 0xd7c488867701da 0x32261478a6295d3))))))) (q (q (q (q (q (q (w 0x322e13e82770c91 0xac657382b11451 0xd425bec06116f9 0x40448b4c8d835a) (w 0x30141dd8738922f 0x137c558473992b6 0x3246076812e991f 0x297a173c55b05cd)) (q (w 0x23442a24c9385b2 0x325e2568a38992b 0x326615682b305a1 0x23ba64dc1fb0b05) (w 0x1f042c14c9d8122 0x327e171835c8f83 0x212a650c81f0fe2 0x1c2c1454ca38bb6))) (q (q (w 0x3296012812e8e17 0x26ea653c44f09a1 0x24645b949bb84aa 0x17743f14ca98cfa) (w 0x230646084d89957 0x32b644085dd1099 0x34008819905ad 0xd5a657cbcb0026)) (q (w 0x542658c32f0452 0x25f2003c0070c5e 0x244484462f8122 0x32d610c819a9967) (w 0x5f4475c8eb0481 0x3b465cc201196f 0xb44169832f0372 0x32f6447817a9977)))) (q (q (q (w 0x18c4001800502a1 0x12f435c84150346 0x115a001c4b30972 0x1d2002c36b06de) (w 0x1f40dc82390492 0x3043854151849a 0x149c2c341a3832a 0x3f40578a4886df)) (q (w 0x12e623a8a00815f 0x2442318c49d1289 0x137c1f046b980fe 0x157e2af85448e17) (w 0x26ca4a2c5dd1945 0x149c3e04ca38712 0x16542cb8140997f 0x8cc1168b909983))) (q (q (w 0x21fc2f0884e9987 0x157e107855e998b 0x20426b88bf1211 0x95435c4cc7880e) (w 0x332623b84d48d73 0x1caa65fc27b197d 0x42665c407080a 0x7c416a4ccd8572)) (q (w 0x33164a28cc4999f 0x4f450a4cd1852a 0x103620689a2942b 0x334e17080f7138d) (w 0x175422183bb0931 0x9941234cd58bae 0x2443bb42658412 0x336604a819c99af))))) (q (q (q (q (w 0xf5e46683d70e75 0x233646689d90e7d 0x1cd24ecc7a9000d 0x336e2278c0301ee) (w 0x1d2a66ec20f163d 0x3d46194cdf8bb6 0x9ac0e1824899c3 0x70c533824899c7)) (q (w 0x2fc60088bf099cb 0x339e2db830d0bad 0xa7438880cd025d 0xc54506895b0b6a) (w 0x339c0f18ce7007e 0x12d4509429d986e 0x28345e445b58e32 0x55a38cc5a912ce))) (q (q (w 0x4ba509c0130022 0x95c5004ce981d2 0xcfc19d87ac99d7 0x33be4d387a699db) (w 0x18043144cf1810a 0x9f40f14cf381fe 0x9545c54cf584ee 0x33e62aa887899ef)) (q (w 0xb4c18182f9195d 0x285625a8a1499f7 0x215267ec27d1901 0x12042064cff84ae) (w 0x135426b814d08fa 0x3e4446891902f6 0x30d433b867d01f6 0x2812206c07f1376)))) (q (q (q (w 0x95c1af867b1326 0x149c13e85829a03 0x21946094d038bf2 0x2f245f885429827) (w 0x10145c64d058bf2 0x14341534d0784ae 0x19da153c57b09b2 0xcac1af87d91582)) (q (w 0x1c9420382550106 0x342625a8a009583 0x342e12a80831355 0x340a686c3fb1901) (w 0xb8c38e4c7198e2 0x1ee431f4d0f8e5e 0x1e2a3dcc257080a 0x19dc4468d071966))) (q (q (w 0x344623b82e306ba 0xfec2c38cb3170d 0x24642e484d90a1a 0x19e433e888d114a) (w 0x17e4171835d0cee 0x95c5024cb388ee 0x34560cc82d09a27 0x250268bc00d0022)) (q (w 0x34661bf83810996 0x63265dc0911975 0x280c51c4d1b867a 0x280c4a64d1d9a26) (w 0x3140744a039472 0x1061bc8041025e 0x316062844b01d1 0x29ce2028a731471)))))) (q (q (q (q (q (w 0x161429684ff08dd 0x10409780ab0152 0x6040d581b10bf2 0x150c0ab80d30206) (w 0x83c4cc823300ce 0x6c40c080c50bf2 0x1344248890d0bae 0x12cc42440419a36)) (q (w 0x1bac26b857b10f6 0x8f432f88b11232 0x2ae03a8ccb110a 0x31639884b30e49) (w 0x2cb427fc25714e5 0x348622587109a3f 0x1d7440c8c5115c9 0x347c3bd880f0f2a))) (q (q (w 0x16145c48c7898a3 0x17e462882770a32 0x175c486850d00ea 0x12dc59281810922) (w 0x161268fc18109a2 0x8cc68f4c8b9916 0x10468d81811962 0x2e843c840418362)) (q (w 0x20e41198c8a9743 0x246426b8a3907f6 0x1d84260835d0cfa 0x6c42fc880d107e) (w 0x347e0488b429917 0x348e446817b1685 0x347c5918135120a 0x1da409e88489a4b)))) (q (q (q (w 0x28e448d88e69a4f 0x674106806a9237 0xe14237803501aa 0x2941fa83f70786) (w 0x16140ec83fb014e 0x6ac2fc82771722 0x349c0bd40a58466 0x25b448d80a50f16)) (q (w 0x32c468f8905111a 0x6c403a8c8b1a4a 0x29451c8818814f 0x18fc446891f0d76) (w 0x203c3ca875d15ca 0x349465880a70ef6 0x6c403a8c8b096e 0x24465e835c814b))) (q (q (w 0x1e0c4088983014f 0x49468d8181014a 0x10416c8127023a 0x1c92020c075194e) (w 0x47620380a58bba 0x1aec26b812596da 0x47426b4127911a 0x17744ec41d98d76)) (q (w 0xfdc1b680530042 0x7644b6811d07ea 0x2cb429387bd0176 0x5f40bd850d09fe) (w 0xcba093c075024e 0x49a0ecc1e317e2 0x2d0c0ae83210672 0x1ae2093c0751642))))) (q (q (q (w 0x78c0b681fd1922 0x5b615c8165065e 0x2ac293833917e1 0x3145d0816d0402) (w 0x175c61b8b21024e 0x1d4486850d0922 0x59419740ab9646 0xc3418a81e317e2)) (q (w 0x13442488c370156 0xaf411f40ab8082 0x19fc30988d5063a 0x2ac592412784aa) (w 0x34c52a40ab831a 0x5b60ab800b0206 0xae4106c1e31961 0x149428c8ccd02da))) (q (q (w 0x175c2868c510a4e 0x5b62488c37121a 0xc3418a8a130419 0x12dc2488c3702da) (w 0x176c41d416d89a2 0x6040b68b24841b 0x10603a80410156 0x292055c2e30819)) (q (w 0x47426b86c7024e 0x2ac39840a59956 0x1eec440884f0fe2 0x2d0c052882d10d6) (w 0xa59642 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1393932703973708212999927379366507891405324315),(2,188022327369750),(3,1825580289944514897476308764278790),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,1188999232510689289),(12,58492806812863092119915089178528981006),(14,100957333674372041076719688),(17,515043509127709532471063355532),(24,16309346334),(32,5111783781664483901724685600301209),(33,954875282531164297),(39,18943791092408440063662364318220435490),(45,133606502359213),(48,1071953480082833547),(52,601711705396560126660692000936),(54,3166841946425577580801685491585709031966253062),(55,10478165015062468829203),(58,1425454),(61,1067447680156934282),(76,11678122127),(77,9335146994218279608473),(82,623996739915911180067097026607),(83,292764765259030554),(87,3209985700644520189978),(95,465561775529117575924051373723523234676770),(97,8154433759264942268552),(98,1134986277444886544),(100,139104530260141),(108,436899747295928376),(109,9335174031210079281335),(114,1099011914909532372),(131,968367938397724810),(139,16912957470),(140,12953493534),(141,3247018808627060531226),(146,138548129570897),(147,130868618297737010512797710),(160,1121530463943147702),(168,130845172359183),(172,12483526811),(173,3383607),(177,79172421288017),(182,41875732739395452122883578545251819567),(184,14832279698),(187,13023811191989384503318),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(209,282270278373146871828672757766),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,23757471843),(224,10847144912192706764806),(235,819750800968704134),(236,8412557569709464420506),(237,1035923583082487942),(238,1035927981128999046),(239,1035927981531652230),(241,1026919683100868776),(242,3166841946426044148032764345832170247262806042),(243,164713781428584335205711195874129409753119),(259,1342104577746755594),(262,133055269281878),(269,837765199746654346),(273,4612122915974116999197),(289,833262149740863630),(305,68915892971992665942253714),(306,8781492448434943303822),(321,72542670448848202592682128),(323,1139547611231740086),(325,11289920815357093109778),(333,837769598330101906),(334,5132066189152146416907261819691153),(335,1089973376486105234),(339,7464798299546228727056715831705630),(341,1116998273120755879),(344,5111783787408652626005323712716967),(346,1094498966681591986),(356,837771247530205330),(367,8295805143538884275084386078416930),(371,76473598089726430063394982),(397,1116998273120780440),(398,1441187618644942865),(429,2398328957552807952398),(439,9187564047073396785321),(442,14794739153262386675778),(454,12027736550504451858438),(457,1121523865061171383),(459,117657945710681),(462,1540287703315832914),(465,891425031574052344718489354278),(468,139104395952309),(472,8597218688323234226386),(475,1135039063466459306),(478,8006792252681929171110),(484,1486237360156401674),(491,1116992773347090489),(496,130857051988138),(499,1135039063399211180),(504,1094477526137757862),(505,76473745663678468708729019),(513,136353804386393),(522,15052993570294320398402),(524,16107839632),(525,117112015749264),(527,73450729886136926427529384),(529,34760196396652087829258262),(530,508966138500882520),(531,2515266406971510306941989988876316),(536,1040428282691272873),(548,3247018808625449869326),(550,9298253519815964197066),(557,117653515919375),(563,684613670324084766),(573,4464580488031405129753),(583,1026940026482163865),(587,1121529913381937353),(594,2535600817311252396811032652480546),(597,21476352065),(603,16912711773),(604,977334451627892784),(609,1085473625417711761),(614,16913244316),(615,1585329197751664657),(622,4316799350066922192914),(624,16242229475),(625,126457260597391),(627,277331515718200797126260490274),(639,4169432588352093691951),(648,133606502359261),(651,72846562308902719162286256),(653,134704335896755),(657,6774572422831445352316657853841474),(662,1080992019110232232),(663,614091106047893552814687387848),(664,74962256325246109491724454),(667,71939646596776408078729384),(669,1508732266602610702),(678,8523395679932774531207),(680,100616656593031),(681,1974494),(687,1071969424813547693),(690,1135039063399170220),(702,117570471193471488694116358),(709,9335169526511208620205),(710,15237528576022754820183),(723,1914087023150120998),(729,1818799),(730,29319808829440772280672285),(732,9335169527061703000269),(733,9298262511619103187123),(734,1135043461982617780),(758,2941263),(766,14351864145614343323654),(767,8781672597917730701482),(768,14499438098204019736582),(769,14315123789751604543522),(770,16107044923),(771,14942159955973048975366),(772,15089733908562725388294),(773,15089887040847405711394),(774,3449143),(775,4169432579004432842800),(776,3514655),(777,3547439),(778,19260776504),(780,3252489),(781,3350793),(783,3318029),(784,3481873),(785,3514641),(786,3547409),(789,3449113),(790,124257364729994),(791,2398328957552807895062),(792,28110883009826141495312406),(793,292764764185247766),(794,3416349),(795,3547421),(796,1292586425476841486),(800,9187573042176412975271),(801,98417969029258),(802,14647165183078376472610),(803,14499591248083033849922),(804,963869287847886934),(805,3187043),(806,6715299456500600873014),(808,3186987),(811,20334518328),(814,3481903),(816,34155991687194967395319822),(820,360328654200455182),(821,2548015),(824,3547447),(825,3416379),(826,80273610948675),(831,3547457),(832,3187015),(833,599232499111764944048062873734),(834,3252579),(835,14647165200672710262850),(836,3252585),(837,436899746759131150),(838,1094507216106086601),(839,3285347),(842,3187019),(845,193528073035864),(847,360326455177199633),(848,3514703),(850,12323911278598405324870),(851,436897547735842830),(852,1121521666105204940),(854,3514711),(856,2434136767347830231678982132613144),(858,9187550532427432255689),(859,193521630584920),(865,157232243359761),(866,34154552728568326877552662),(868,80273610948638),(869,1035908187906162790),(870,1089951383434608754),(873,8781695141208057913558),(874,1121530462130938039),(875,3481959),(878,1080944184179867760),(882,1121521666105114777),(884,702641815480746012),(886,1121502421899804825),(887,36574175493948579860906031),(888,1116972981198831736),(891,8191327264457543041159),(892,819754099772031030),(893,3579082725447916797974),(894,8892402621749313249456),(896,436899746356125713),(897,1035943925054292115),(900,508966136890007600),(901,1094505566838562986),(902,3416445),(903,8929061902373466046630),(904,116560246309013),(908,76473745663667471444754604),(909,129754184671371),(923,684627416971264024),(924,76473745663680668939780273),(938,5132063720829920483788770644697288),(939,125359158403281),(953,133605831188693),(969,1139541013155184840),(970,105557411618831),(972,819735405792378934),(974,837768498281513018),(976,864771402066083904),(977,133605831123122),(979,14315123807345938333762),(981,80273610948698),(982,98967590600800),(983,333304857412976654),(985,16175128798),(986,9335137990867450216649),(988,10588940064447313485871),(990,1135006073687965820),(991,71937986169105902001897518),(992,75264524673638464094666928),(997,15503081502),(998,1121523865061171353),(999,9335174029561080512725),(1000,1085498366040055953),(1002,75264598474125007253782681),(1004,133056746307754),(1012,869287647553724561),(1081,9150620988537844391975),(1089,1639378441399271468),(1090,8855301942176215605295),(1091,1504264404458881094),(1092,7121271971550816567440),(1093,3383655),(1094,3383583),(1095,2629919),(1096,176473696845846),(1097,12986944727089064575051),(1098,2941231),(1099,1117019159009239136),(1100,69518842983037269615321177),(1101,1445681871819456526),(1102,1117024659184681049),(1103,1288079525166702614),(1104,2941215),(1105,157784281120816),(1106,3449209),(1107,3088705),(1108,1445722008624889912),(1109,4464634540573453647920),(1110,1950088878576943126),(1111,133606233923782),(1112,3383599),(1113,3088671),(1114,3579064711049407315990),(1115,4464580493531446706232),(1116,36574175471427284195803161),(1117,4464634536726706651192),(1118,1139543212178481356),(1119,2892063),(1120,3579064711049407283214),(1121,1504264404458881038),(1122,1035929631336022183),(1123,132502896615563),(1124,824256599686439062),(1125,100617260703894),(1126,1116998270905163831),(1127,74962367014717751138255046),(1128,1026940026280878283),(1129,544999333566095416),(1130,3547423),(1131,238046348001294),(1132,130857723248683),(1133,307042076661126502511570075692),(1134,34349391983192909070833691958862412966622522867746),(1135,102816082608270),(1136,11142297321521979711530),(1137,121509726724252),(1138,9335147008512400974026),(1139,1441214007528063023),(1140,1080949679992873053),(1141,1292558934397468686),(1142,68916963040788673358667911),(1143,1288079525166702606),(1144,124523824041332732282282032),(1145,1094477525801844870),(1146,11437526296992653131814),(1147,55497297290311080404730786395747106822),(1148,911224823001645758592762781710),(1149,36574175493949131160223792),(1150,126457864577158),(1151,1071984816164249742),(1152,14564352151),(1153,166578092195854),(1155,1288059732078305294),(1156,1288077325875011598),(1157,139104396050640),(1158,1121523864993988761),(1159,1139547611231568050),(1160,292760366138703886),(1161,86319984803898),(1162,869295894494970001),(1163,64684283546847403920375894),(1164,3514721),(1165,4169401060404111015983),(1166,436899746759057456),(1167,3481935),(1168,2951812344557387202574),(1169,157786428899408),(1170,138550948094010),(1171,16912957498),(1172,707150362641645626),(1173,1134987379708313724),(1174,2028448957264014187371642338213922),(1175,23689961520),(1176,1445681871819423758),(1177,125906967806108),(1178,36574286156372784414244886),(1179,1445722008624758840),(1180,8191327264458147258515),(1181,2398324453952576495638),(1182,1292563332980850710),(1183,1292563883072208918),(1184,16980418780),(1185,3449175),(1186,1982589),(1187,1094477526070411403),(1188,3383639),(1189,1445722007819452472),(1190,1657386792527921249),(1191,1035929630799093894),(1192,529896368500471543287483908110),(1193,9150548936445525671993),(1194,1117010367546597430),(1195,1139547611097038878),(1196,1116998272918749241),(1197,1139547611231617208),(1198,133606032556210),(1199,1589797059895279630),(1200,824241204979908742),(1201,1071959527463968934),(1202,129755929600175),(1203,1139547611231699122),(1204,133606502359210),(1205,292760367212576782),(1206,3383631),(1207,184174707933264),(1208,74962293209726508034818248),(1209,1139547611231748312),(1210,2744607),(1211,157785287868430),(1212,9335137999662871871633),(1213,13208413754460270542886),(1214,2398328957551734079502),(1215,842273746773524627),(1216,36574175471422335386845231),(1217,85768349671451),(1218,16309330130),(1219,1771099121151404851214),(1220,72846562326922064265871494),(1221,614091106047893552814687125672),(1222,16711983288),(1223,842274297670213779),(1224,1896143544348737592),(1225,3481969),(1226,1071986465096032395),(1227,9187518998433074962585),(1228,15973564589),(1229,8486502191785355919560),(1230,139104932995265),(1231,1035927975893524519),(1232,1400645325454360590),(1233,2028448957264014187361744988487686),(1234,2028404384168011861222355525255174),(1235,117570471175457090184601610),(1236,13872496542762679066649),(1237,292760367212609550),(1238,138550948733084),(1239,1121529912375042229),(1240,11142297321521912561678),(1241,13208332681418425950255),(1242,130857051578507),(1243,130857051201579),(1244,130857051480203),(1245,11806461178466844139537),(1246,1139543212849643690),(1247,1085492868750647441),(1248,1071959527463968910),(1249,139104597450972),(1250,864757652734271518),(1251,292764765796057110),(1252,130853629173902),(1253,1080966175620202523),(1254,1612416766616289350),(1255,7416487435123968778406),(1256,71939646493174924548374592),(1257,238046347968526),(1258,837769598330101899),(1259,1139547611231781084),(1260,222849156487340519047714390022),(1261,3449191),(1262,999917328870465671),(1263,1026942225639629000),(1264,864793395117564060),(1265,1116998273120706712),(1266,130853293105227),(1267,1026942225236975816),(1268,6789194545579405934697),(1269,75264635363109006095352008),(1270,69519986937908557633470598),(1271,8486326530506415587462),(1272,8966117537701804040339),(1273,8539496118570289373311757392994342),(1274,1094477526070509718),(1275,1094477526070542490),(1276,106115221528736),(1277,1094477525197996179),(1278,1121529913046393045),(1279,1585333595798167632),(1280,436899747295928368),(1281,508966138500882524),(1282,1657386792527863856),(1283,508947441903681553),(1284,1585320401323089945),(1285,1121530462063894697),(1286,136905573990569),(1287,8154384215269987958920),(1288,34156139369260889183813712),(1289,8412526040113757782171),(1290,3579078226246335963158),(1291,1094498968359362743),(1292,4464634540575601393744),(1293,134156727935186),(1294,139104597278893),(1295,170976138674190),(1296,2066283061724846407694),(1297,12323497027703075897358),(1298,157240564899862),(1299,3579064714900986707990),(1300,5111783787408652626005323712725159),(1301,157786428866640),(1302,3579064711049407315982),(1303,436897544447148049),(1304,1288061931101593622),(1305,1099011914909311159),(1306,8892402627248079167657),(1307,1504253408939999246),(1308,193521630584924),(1309,75264598406563314047271062),(1310,1085498366040080557),(1311,130857723248844),(1312,1121523865060974745),(1313,1288059732078313497),(1314,1139544311555645621),(1315,1121529911972389045),(1316,1288077325875011610),(1317,193522167455817),(1318,623996742240588306150480822446),(1319,614085362801592058547415859383),(1320,1121529911972421813),(1321,2515308503280075497729613917339700),(1322,69521204589670402100478086),(1323,1117025214175502509),(1324,16912859182),(1325,29058670648),(1326,1094477525802115206),(1327,23689961528),(1328,67103352950441142543122578),(1329,8486331036855090659496),(1330,13208413754460270772294),(1331,824256049930616982),(1332,9187550532427432263849),(1333,1121523315305160857),(1334,954869236089905301),(1335,1121529913046130869),(1336,1892574),(1337,508963939007823920),(1338,8966189604093008986312),(1339,1080963972637270070),(1340,616567590035877197583085789335),(1341,500916249596007452038377671161135122415682),(1342,1139547609419415733),(1343,9298276039463033012434),(1344,12988012083499487592462),(1345,2066283061724846432270),(1346,8781442908838840983698),(1347,1121523315305357481),(1348,136904768422069),(1349,1139543212849643724),(1350,1612345848116297815),(1351,999917328870269063),(1352,1071986468854669517),(1353,4169432588351825379376),(1354,931005870027791519697861410912),(1355,139104396050608),(1356,237501021913168),(1357,1139536064882999453),(1358,235852828254300),(1359,102816284008602),(1360,16912179230),(1361,1085498367919333575),(1362,1085498367919333552),(1363,1094505566838538410),(1364,1121529913046163637),(1365,133606502359242),(1366,1139544311555875029),(1367,1085498363825234059),(1368,1139544311555612853),(1369,1040432681274646678),(1370,6774547661008049902727911199399954),(1371,999917324843294791),(1372,139104395952245),(1373,1071953480082661515),(1374,544988887400325145),(1375,534854176828931903333271257224),(1376,4908927488306133592018967830470703),(1377,1071983720075436198),(1378,614091106047893552814687387817),(1379,123615100291544634567647238),(1380,117269494144196338226946082),(1381,122407096840658888262115334),(1382,122105197422654854925770786),(1383,102816485294234),(1384,70427603630808318149271692),(1385,133605831155925),(1386,8781442908838773792903),(1387,968374537145409671),(1388,8892402596458196713614),(1389,8781695141208057569449),(1390,130857051701386),(1391,508960090112999438),(1392,1049465169229701254),(1393,8006855301971831169081),(1394,1288079523287638030),(1395,9187577558973266985127),(1396,55617339503364286944894990),(1397,1896072624640639014),(1398,8191327264457341853834),(1399,1117027411990945979),(1400,114912589840528),(1401,1135012671227568284),(1402,98416425255046),(1403,8966135548799832473746),(1404,8486502191235264069766),(1405,1896081971361939512),(1406,1040432681274695830),(1407,4827778040735130712100415426609286),(1408,71939609680754869359984774),(1409,1116954837042126938),(1410,589329282504820461436558229638),(1411,8781690634858912858247),(1412,11142297321521979711502),(1413,8523422700980582056135),(1414,15369437304),(1415,7674638245172531814415),(1416,9298276039463032750258),(1417,8929034874177625145458),(1418,1139541010067357750),(1419,1035880694544719911),(1420,1360178899908419626),(1421,8597079050343285055622),(1422,1139547611231699126),(1423,132506319167658),(1424,9664061455),(1425,16913006656),(1426,2064480),(1427,1504258906229702670),(1428,1914091971019546672),(1429,16107151472),(1430,16913399920),(1431,12617969311018801094687),(1432,12885925952),(1433,1035927976296177703),(1434,138550679658550),(1435,16912924726),(1436,16913317990),(1437,16912957536),(1438,1121530463204548777),(1439,130857051725994),(1440,55012618834602977764950150),(1441,2064414),(1442,71939498793112749145948328),(1443,98967590600734),(1444,864790096045736000),(1445,9298240007917234692266),(1446,76171477315281164759933111),(1447,1085464278964977830),(1448,102816283992218),(1449,8966189603542111928454),(1450,1094505566838505638),(1451,1035945574924869696),(1452,1094505566905884838),(1453,1071958427885191337),(1454,1860043827621675046),(1455,235851754471512),(1456,1139541562776576173),(1457,139103388950701),(1458,1134992874514653275),(1459,9150287705671201398812),(1460,1116976276981891161),(1461,837755298839748666),(1462,1134986279256858705),(1463,73450730043779953600913542),(1464,68613661539609205741576364),(1465,193520556769297),(1466,1121502421899878560),(1467,127558852591782),(1468,138548934877277),(1469,1004399485672153223),(1470,71939314343690258917744806),(1471,27381350499),(1472,132506319184045),(1473,14027415690),(1474,111225640025577860217970735),(1475,1085466478122246174),(1476,134705611301043),(1477,29058670640),(1478,436897547735801904),(1479,1982494),(1481,132506990543024),(1482,132506990485680),(1483,483358),(1484,1523742),(1485,16979959838),(1486,132506990739632),(1487,8228225256203448934566),(1488,138544975421470),(1489,133606166700233),(1490,130857253486796),(1491,15973785826),(1492,1949925),(1493,7121276478999942758446),(1494,599232499111751435999570624679),(1495,132507124932784),(1496,1135033558256771143),(1497,614091105974070521880817033383),(1498,75264635363083714307678358),(1499,9298276032309361516649),(1500,8781713152855103619244),(1501,9003105614086855344295),(1502,9298240007917234651306),(1503,1116991675178483832),(1504,85772310077578),(1505,71939498851665591682850984),(1506,968375087236792473),(1507,73450729886136926427553966),(1508,124806650757288),(1509,8412557571359201657000),(1510,68915413320611904489603206),(1511,13872496542763753201720),(1512,111063225196653),(1513,123615100178952994481725446),(1514,6789226075724801294471),(1515,842270998262898835),(1516,1094477526137757831),(1517,68915671629080378624761991),(1518,1117012018828206232),(1519,124258371362986),(1520,1017916331868340363),(1521,133054464344173),(1522,968375087236792467),(1523,69823878640316744065187990),(1524,12953542686),(1525,1121521114201645228),(1526,616567892008974100318041473176),(1527,824254950418882710),(1528,1026919682631098536),(1529,68915524028100143802925194),(1530,623995229164649726271867469996),(1531,8892199934474763706503),(1532,1139547611097211064),(1533,1616818657659502606),(1534,85765866643483),(1535,1288115259294605326),(1536,139104396001450),(1537,963870386016215063),(1538,1139547611231748280),(1539,8892357580805304287377),(1540,1914055682974597134),(1541,8412526040113757782109),(1542,6862891406993494630427),(1543,69518842685763405895426071),(1544,27505239328232134907518990),(1545,1089970077414260850),(1546,31131869213123432016953358),(1547,4169401060402902851606),(1548,1504242962169978911),(1549,11437373169657520111647),(1550,8781447412438468468878),(1551,6442835983),(1552,1360181098931675174),(1553,1071952930192834726),(1554,157233317142554),(1555,175929444278319),(1556,1360113478899384351),(1557,226503757848601),(1558,1135039063398908045),(1559,1121502422369714342),(1560,216198623187427350),(1561,157233317142550),(1562,2398328957001978265617),(1563,16711983320),(1564,1099011913835569335),(1565,1116988926331912283),(1566,175929981149209),(1567,91284893901607603404111910),(1568,7896017208799139078230),(1569,123315045737123898500644930),(1570,13209463093723271061542),(1571,7895909072372517560347),(1572,8892294512816187367510),(1573,1094498968627724434),(1574,64684652625860011387723862),(1575,16175055023),(1577,1071953480082866215),(1578,1121529912375124149),(1579,14906581562903059292198),(1580,1139543212379472041),(1581,1693488165703065656),(1582,963832448436281361),(1583,14362820694),(1584,9335174027911678861465),(1585,1010195645752699359689353789506),(1586,121510196510876),(1587,1049465169229701263),(1588,227051231723534),(1589,292764214429433881),(1590,9335151500566752788566),(1591,133055269781590),(1592,626472924403031016615015817361),(1593,4464621029226963206169),(1594,3579082725447916797969),(1595,138552827920470),(1596,8892402629996858450065),(1597,7890565457472276351061643988418570),(1598,122406174417886809864421391),(1599,950361788171845811),(1600,139104395854000),(1601,963870386016665623),(1602,1292559484488859662),(1603,130855441146029),(1604,73450729872625577655386280),(1606,864793394580627612),(1607,1139544311891157173),(1609,23690944577),(1610,71939794157213253084258474),(1611,193528878473313),(1612,12282405030),(1613,8892402629994106716329),(1614,1288079525166833695),(1615,175929981149239),(1616,11807051219845541494905),(1617,13208332681419566800943),(1618,65288783413194361027068039),(1619,1826903),(1620,176478126538769),(1621,12214837302),(1622,16913465464),(1623,68915671624575129729958038),(1624,76169411027718040785748122),(1625,40047516796064447161978620033934745647),(1626,102815814008966),(1627,1734183115005848895502),(1628,6308998163283954548750),(1629,56524071293059637711331359),(1631,75264524673636262722601129),(1632,1121529912039489715),(1633,136905372786861),(1634,2064626),(1635,3579082729297818148881),(1636,1585333595798208599),(1637,131951059804241),(1639,1049439880529387670),(1640,138551015956659),(1641,391848905400533017),(1642,9187577548526832779416),(1643,100059182391311),(1644,6604722588596890099850),(1645,819738700904062999),(1646,132506319282349),(1647,133051108532248),(1648,1288077325338140697),(1649,8781474434036165386382),(1650,8781474434036165427342),(1651,1139547609419391129),(1652,4381525416582647045594305558364296),(1653,4169401060405654593583),(1654,139100771647584),(1655,16617053857906804222961999335368351754),(1656,136126905203972540194504757103782497804303),(1657,1744450650320982378149293051691014),(1658,8892357563211104788625),(1659,238048629874705),(1660,1139547061072363632),(1661,68915671624574030218207382),(1662,1139543210835910801),(1663,1080916691489529903),(1664,508966138030858287),(1665,9187564045974891733137),(1666,8707890146113576337576),(1667,508960090112925743),(1668,3579078226248617820189),(1669,35737282363409),(1670,139104395591761),(1671,9150404794861318774800),(1672,72540013725840585167134767),(1673,13577312604388260847663),(1674,6789226075723257692294),(1675,564556275254154755074738684050),(1676,16980418716),(1678,4169450602750603173935),(1679,16911818767),(1680,134702188167317),(1681,227066062782478),(1683,1080949679992332315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x342c0bd805513b1 0x3e407d888d07ea 0x49c61a86770d46 0x1f8c41182e31376) (w 0x2ae20384b3109a 0x49c08ec6a3146d 0x2ac42787f1057b 0x2940628ba1080e)) (q (w 0x5745928b211646 0xff44d140a5831a 0x135c09b813901f6 0x223448c817b02fa) (w 0x19dc33e847d0902 0x1d8c171822306ba 0x213442187a91046 0x2ae65580910bba))) (q (q (w 0x2b9444686771941 0x2ac440884f0ede 0x12dc5918b430122 0x1040528181164a) (w 0x2a62020c0750642 0x210a052c407024e 0x1acc1ba88630bc2 0xf4421a83a1090e)) (q (w 0xfd41fb84d906da 0x101c09386a30d8e 0x4de1a0818c8157 0x210c21343758082) (w 0x1bd46898b14881b 0x128c0bd44278a96 0x302a243c11d11aa 0x15ec26b850d1482)))) (q (q (q (w 0x19ec33e89931232 0x1ace202825706be 0x1ae642485e110ed 0x218e5f88a13065d) (w 0x241640785e11035 0x243429386b90d66 0xa7438c8863062a 0x124468c8ce7067e)) (q (w 0x33fa14ec18109a2 0x2144676835f18e2 0x260c0bd888d0cee 0x20443c180910f06) (w 0x318a14ec181053a 0x135c26a8bd307fa 0x223448c817b1496 0xf224ecc6770cfa))) (q (q (w 0x344c4618a3907b2 0x12fc25d841487b3 0x28de68684d68977 0x22cc5724a419232) (w 0x13a427288430b8a 0x90433588f489d3 0x344a335c1930322 0x25b44c988c313ca)) (q (w 0x26ac33b867b0402 0x2442fc825706be 0x24b61fe892c9167 0xa9421b824f0802) (w 0xd741af84d709aa 0x18d433b86bb02be 0x2b940f0863b111a 0x21345df84b5027a))))) (q (q (q (q (w 0x20ac43387b70eda 0x11f43d347b78122 0x269c26b84d507fa 0x1d4c3b1814d0946) (w 0x1d4e525875f0ece 0x208c30484bb13b1 0x13a457281390f52 0x292c05d80fb0ea6)) (q (w 0x223448c817b02fa 0xb8c1ae86770cfa 0x10dc127892c89d3 0x292c26b84d5054a) (w 0x1aec0af835d06be 0x18ec44686350cee 0x12d4572813d03c2 0x1f7c3f187590df2))) (q (q (w 0x1edc27487e70f2e 0x2e1c51b42a58122 0x246c33e878b1232 0x1d4417184b506ba) (w 0xa943bb878f0f02 0x20641fd8cfc854b 0x223435d8a3909ae 0x203c5a48ae5096a)) (q (w 0xa943ae877b0f2a 0xa9603a833f0676 0x2564420813d014d 0xa9440887650f06) (w 0x1041ba8181053a 0x32940ed404180ea 0x7c4248899701c6 0xc1c486810905aa)))) (q (q (q (w 0x12440c685d70b76 0x10418384d1178a 0x10bc2374137826e 0x76c4cb829d8a02) (w 0x7c4690812f0076 0x243414a85d705aa 0x13445e284910212 0xc1c4c781370302)) (q (w 0x7c11f41378082 0x244433b89d91162 0x12ea1bac09106be 0x2ec09c801f0c12) (w 0x24640bd823f1496 0x19dc33e888d1162 0x10be048835f1222 0x10de16c8cd11789))) (q (q (w 0xd6c0dc89f51989 0x10de5908109086e 0x1cc22ddc1b90481 0x95437cc7250bba) (w 0x135a21bc075086e 0x33dc3a9c6c7023a 0xd0421b4767880e 0x10de268818d0082)) (q (w 0x63421b8b311225 0x235457244378642 0x19dc09a8c688f6f 0xb6417c835d1962) (w 0x2446628295178a 0x9f45df48679686 0x33e42c2833b04ee 0x135c51c83fb10f2)))))) (q (q (q (q (q (w 0x12d4572888d0d76 0x17e442c884d0eda 0x33ea496c0750122 0x4244cbc295067e) (w 0xb540f88a9693b3 0xcfc67d8bcb0606 0xdd412682571092 0x210c3d488230ec6)) (q (w 0x17843b543759a32 0x178454b887693cb 0xc0c16a81f103d6 0xcfc4598cfb1796) (w 0x11ba1bacd1906ea 0x4bc1c183990882 0x7c42c3848f0826 0xc0c2a882d517ce))) (q (q (w 0x16e467d8bcb007e 0x93412b8849067e 0x1ea44118763085e 0xdd425685f91086) (w 0x10be0848d1913b2 0xdd421784b513c9 0xdd668c89d90212 0xdd442b85e11081)) (q (w 0x1d468c892d13b2 0x110668c89d8885f 0x1e322dccbcb19f5 0x1e04220892d8bc2) (w 0x4dc03a8867085e 0x10dc0c0804109a2 0x20641268a3c826f 0x135c51c823f07f6)))) (q (q (q (w 0x197435d8cfb0372 0x18fc446829513ea 0x178457284b51036 0x1d743bd8795101e) (w 0x60409b88151022 0x1d42688109086e 0x2c9a020c5f90082 0x255a09bc1bd0a76)) (q (w 0x10be12b878b1736 0x1e0c23b8ca91375 0xd7a21bc78f0e2e 0x177c39844418cfa) (w 0xa060fb82808a77 0x31a24ddc5df109d 0xd7c4d58677064e 0x2a9457849e58122))) (q (q (w 0x17e42aa85451902 0x28341a7879c946f 0x29251ec5a919ce 0x1c7a15ec407057a) (w 0x1d9e59087f90ece 0x1c6254cc5e51375 0x16a41a78a0d03c6 0x30dc2df80a50156)) (q (w 0x247c2138a228157 0x304431f88d50402 0x339c05587e3193a 0x17e412a84071532) (w 0x179439240ab8226 0x2c8422780ab084f 0xcc58d40ab8922 0xb5428d81f108de))))) (q (q (q (q (w 0xc1c5e2890d0bae 0x1d424880ab0212 0x103623e840c8157 0xfd452584d907a2) (w 0x29409386a30d8e 0x101c42687e31046 0x5c30c861c814b 0x8fc26b83db00e6)) (q (w 0x197435d80a1013e 0x223410282030c42 0x32746088a2f0c7e 0x2a642f380a5029e) (w 0x2c842138255080e 0x6e416c82d4802f 0x19dc11f831d00e7 0x29631f888d0cba))) (q (q (w 0x135c26c83db0819 0x188c48c809f1496 0x179c2208823080e 0x49e12a884d1376) (w 0x95409380a51939 0x8fc0398360814b 0x424052842680e7 0x44c3b380ab002e)) (q (w 0x57402080751642 0x210200bc4d1031a 0x2ae3fd80a58bca 0x249200bc041002e) (w 0x200c1af824d1902 0x1aec26b8a3907f6 0x2dac572888d0cee 0x49e3fc875b0122)))) (q (q (q (w 0x177c425895b109d 0x19dc1ae82d90bc6 0x2445ff888d0922 0x1c2101c0750bca) (w 0x135c0b0820507fa 0xa1430f84bb0652 0xbb45e28acd0c16 0x1f8c127825305b2)) (q (w 0x4ec274835f06ba 0x1ea441187631496 0x19cc31a884d1086 0x223435d86770c76) (w 0x1794038c09117fe 0x10403a81270406 0x5c0c0809d09a2 0x1ca00bc0410156))) (q (q (w 0x18fc446865d0cee 0x10400b8b9882c3 0x1fcc2f2880e802f 0x5e02080170407) (w 0x10641780fd0fc5 0x81603f825515d1 0x5dc26a84a30c61 0x24005815682ef)) (q (w 0x20bc2f0883a8653 0x103619d801087b7 0x21ba220c1e310c5 0x6f40ff85210a4e) (w 0xcfc0ec46198372 0x2bc42c241d98676 0x31842eb461d954a 0x83441f461f8be6))))))) (q (q (q (q (q (q (w 0x21ec2ef88028c63 0x161414085808ce7 0x7c438742818bf2 0x345a38cc5d912b6) (w 0x67468a476783c6 0x22c4584884690c7 0xd7c42486770faa 0x17744a287e31166)) (q (w 0x2432492c0750122 0x110442483150a4e 0x339c1a0833f1166 0x26ee2488c37109e) (w 0x26f246bc8d70239 0x15542708d05041e 0x256c43b85270a32 0x178461b85f919ce))) (q (q (w 0xe340de80fe937b 0x182430086930c52 0x28041fc83a106d6 0x52425184a9003e) (w 0x25b40bd823f029a 0x19dc0c9888d1162 0x26ec1af89ab1222 0x12442278113124a)) (q (w 0x311207fc0750122 0x2434564850d0c96 0x19dc1ae82d905b6 0x6f431e888d13b6) (w 0x11bc00483988743 0xf742cb8601879a 0x2c7c55285851962 0x8cc19e82291332)))) (q (q (q (w 0x16842f746298bf2 0xb6c27385d70006 0xd741c383fd05b2 0x1a8433b83f907ea) (w 0x196432f88b10e1a 0x1c02880530482 0x6f4129824f04ae 0x5b40d886288007)) (q (w 0x3ec09a800302ba 0x5f40bd80ed01f2 0x25143ea88470742 0x124419085e70bb6) (w 0x1ea4421824d0122 0x95c42487e31046 0xe03a84d101fe 0x5b6640855518f1))) (q (q (w 0x24344ad851909c2 0x762273c4910bf2 0xd0428cc33f1426 0x213c67384e7062a) (w 0x30dc42487250006 0x95412b824d0922 0xe03a84d101fe 0x2f241bb855d07e5)) (q (w 0x2c7450689eb0f9e 0x21dc67385a9050e 0x9021f9cc3710f6 0x81c1d184e7912a) (w 0x1b3c32a86df036e 0x5ec07d814d1596 0x21d40de83a102fa 0x21ac4168cc50faa))))) (q (q (q (q (w 0x95c24887f10f76 0x177403a8253049e 0x26f448646298bc2 0x4d40ec46598922) (w 0xd7433b888d02f6 0x18a432c82d9062a 0xc2ee85e107e6 0x30dc19080ff04ae)) (q (w 0x1d404884d10922 0x112c14e81da8007 0x4b40f88025052a 0x263c48685d70262) (w 0x42418382d505a6 0x134400b84910006 0x3fe04d83828007 0x22c44b48873047d))) (q (q (w 0x26ac67c86770402 0x1d404888b306be 0x178443e85dd1102 0xa920ecc003109a) (w 0x954397829d8682 0x1d42ee888103b2 0x33ca0ecc003109a 0x276443e444b803e)) (q (w 0x7642ee85e11102 0x13440018869109a 0x191c23e85c88007 0x211c28486910a1a) (w 0x6f41c2838d07fa 0x9041fc83f50372 0x3ec003805100a6 0x5ec0be8a4b0176)))) (q (q (q (w 0x22c44b688a51232 0x19dc33c867d111a 0xb8c274835d02ba 0x210c3d488230fc6) (w 0x244190844f0bf2 0x57603a84d10006 0x33ba0cac1950cd5 0x26ac1a0819310d6)) (q (w 0xd7433b888d02fa 0x81c4d8838c83b3 0x2b2c30486550d26 0x6541b58149029a) (w 0x11f41b581d9049e 0x12a407d84d507f2 0x292c1fe814d0946 0x24643a9817b02fa))) (q (q (w 0x19fc44688b112da 0xd742ee86770cfa 0x24419082e309d2 0x5340a4844a832b) (w 0x2234458817b047e 0x5261af89110cee 0x1c742ee829d0fe1 0x1e5c3ef814904aa)) (q (w 0x113c089815d032a 0x134400180910b7e 0xa5467d414d80ea 0x219c662815d867a) (w 0x155456041958212 0xd0419f837519f6 0x2114424819513b2 0x53445981090b7e)))))) (q (q (q (q (q (w 0x65603a84d10006 0x7660c981910481 0x219c436815d10fd 0xc0c102415d8212) (w 0xdd42dc89d90e5a 0x5741a0833f1a32 0x4240ca85dd0bc2 0x1d400185bf029a)) (q (w 0xd3c5ff400389a2 0x2f240de835b0742 0x2c7442382d9062a 0x213c143895b19ce) (w 0x1f8c2f185df1096 0x2443d488430ff2 0x11ba0a6c49100ea 0x146c0f880251636))) (q (q (w 0x2f142eb82d50262 0x5340848307121a 0x28f2012c84d0922 0x201c40288090922) (w 0x17942ee85e1024e 0xbe41478bc4829b 0x5c0a6802482bb 0x9600184d100ea)) (q (w 0x155426f834f1771 0x79c2748849108e 0xb8c425884f1166 0x1f8c2f185df0122) (w 0x1fe442187a91046 0x1d4a0a6c0750bf2 0x200c33f827d1a1a 0xd34459835d0f3a)))) (q (q (q (w 0xaf4171871f069e 0x49c3ed88090122 0x1d40a685e50bba 0xdac1b687ae829b) (w 0x79e2fc8978832b 0x320438f8aa5180d 0x200c12682550aaa 0x201404d88b30292)) (q (w 0x2442ee85e11012 0x1e6c3fa87f9024e 0x113c08985f90ffe 0xc9c0bd409b8576) (w 0x3fa093c1611356 0x2a9439280710822 0x49c12682551902 0x24445988490aaa))) (q (q (w 0x177c422884b109e 0x42404d85e50bc6 0xc01285bf029a 0xe03a85f909a2) (w 0x1f42012c3031565 0x268416240718bf2 0x16a45068cec8137 0x2b943b240ff8922)) (q (w 0xd8433b8341111a 0x24442080ff12b2 0x7ec0f6850681ff 0x73458341278bf2) (w 0x1d20a4c5f909be 0x177442d87fb01fe 0x134442085e110ae 0x5c409940ff8006))))) (q (q (q (q (w 0x270c01f81fb0532 0x10a42d78ced0b3a 0x79c552848f0706 0x21543938555152e) (w 0x17e4126825704aa 0x276407f414d90a2 0x178442d8857029a 0x1d400b87fb0bba)) (q (w 0xc268884110a2 0x2b72001c003014a 0x252405f40178bf2 0x192c56440bf92da) (w 0x2c84203813681ff 0xc5a1414d8e2e 0x5c633f875282c3 0xa9a0f3c08306be))) (q (q (w 0x1e3c4c98919062a 0xd7c688867b0cfa 0x1ddc5a3878b080a 0x1acc1f942058efe) (w 0xa762f08d190bce 0x81619f833b0409 0x10da153c33f12ad 0x1dfc3bb878f1966)) (q (w 0x1dd410282a7057b 0x1e2a102c33b0006 0x4c37442a784ae 0x1ea1bac011001a) (w 0x161405b80b500ae 0xa9c21782bc80af 0xc3ba833b040a 0x2d620381e680f7)))) (q (q (q (w 0x584001807b0ef1 0x12444ab829c80f7 0x95405a41618f02 0xcfc0b082a50e2e) (w 0x1e045a1833b0682 0x1ec3bc80030eea 0xd343ce407b8006 0xa5449640b5869e)) (q (w 0x1e045a1833f19f6 0x134408487790f0e 0x1e3203dc07b0006 0xc5cb41618bc6) (w 0x4c36e407b80f6 0x11420f3c011001a 0x1bac4a480bf0866 0x1014287804f0af6))) (q (q (w 0x5ca027c38908ee 0x187a0b9c3530462 0x8a45dc4205931a 0x166a14ec5f90a86) (w 0xa72152c59918fe 0x256c1028a6b09c2 0x143454b42058922 0xddc1ee852e854f)) (q (w 0x15542fc8a3f0a82 0xc03d8782857b 0x1ee489875c8007 0xb7e2e482df0af5) (w 0x230a1d0c5f916c1 0x101435089191126 0x13dc16f8b7e87e7 0xfcc38286d90de6)))))))) (q (q (q (q (q (q (q (w 0x143c20285e1037a 0x12a463d87a685bf 0x1a8446183c5078e 0x26dc2ba43c58c22) (w 0xf1432f86f30482 0x143c16f847d0902 0x207415e8819080a 0x204c40a85f9163a)) (q (w 0x205c0de880b0f3e 0x203c2f0881b0fba 0x283419f8b48857b 0xfce248833b0b52) (w 0x2464350889307e9 0x9345fd84f6885f 0x10ce4858c810a1a 0x8fc27b824d054d))) (q (q (w 0xfec217865f0db2 0x204c16f88190866 0x23da153c1bd0f3e 0x5f41fd80f901f6) (w 0x1a841e288190866 0x202c3cf88130c22 0x206216fc4db037a 0x934286850f152e)) (q (w 0x197c36c823f09ee 0xa9c23e848105be 0xaf426d83f3103a 0x17942f087f31036) (w 0x329c4068795101e 0x205c0de877b1022 0xc3e18b230fba 0x161413b8720854f)))) (q (q (q (w 0xaf62fc83fb080e 0xf8216fc5e1101d 0xe0c2cf83c594ba 0x524580838f08c6) (w 0x2ab41d08a451692 0x17e42f284d10fe6 0x206c40784df102a 0xa9c0018b2305be)) (q (w 0xa9e00189048293 0x1fca1d0c5930ba9 0x17742f2881f132e 0x329c4068109101e) (w 0xc0a48815054e 0x52625a875c8007 0x101440c85630579 0xaf647787f2854f))) (q (q (w 0x2fc21f9c2970339 0x10be0fb8227844e 0x5ea219cb270f11 0x2445ff44378276) (w 0x201a225c7f90f02 0x13a64008803179e 0x14261a483451791 0x142228dc36904f6)) (q (w 0x2b9228dc51b061e 0x2efa2dcc4b51246 0x1dfa30fc349068a 0x23544b6817b0866) (w 0x312a314c6c70d76 0xae42cd464783c6 0x1164096464b855a 0x2b94225465988ca))))) (q (q (q (q (w 0x1a4600987668cd7 0x1a4e0848abf1789 0x1de2261c1870985 0x130460b46b38122) (w 0x42441c883f0ec2 0x1b3e084877f01da 0xa7236fc4ef0539 0x1ef228dc5550a36)) (q (w 0xd0c374c79d0bbe 0x21d2375c27b045a 0x1fc443f813700d2 0x14ec20385df0bc6) (w 0x331a034c24d00ea 0x1c7c3ad88090982 0x9ec08c80690fb6 0x1a61b4822d06aa))) (q (q (w 0x31dc32c859d1989 0xadc15682b900d2 0x130c59086eb06aa 0x146c1b4822d00ea) (w 0xc28d8b3b0006 0xa942f186cc80d3 0x17cc00680130022 0x14243ce829d09de)) (q (w 0xda411687e90233 0x1d8a09bc003068a 0x2c843a88bff0c72 0x1e2401881608a37) (w 0x21ca0a6c777029a 0x11d423b8b770f9a 0x8fc1fb84d9070a 0x223432e891f0d76)))) (q (q (q (w 0x10dc0a6453b8c7e 0x5365908c5f0a76 0x135c10fc21f11b5 0x11f42bc809f047a) (w 0x188432e86bb0902 0x18fc4468a2f1326 0x21244218725109a 0x4ec2dc8bff032a)) (q (w 0x146c0a6890d172e 0xd2c66585e7049a 0xda40f581f71642 0x6562dc87f8829b) (w 0x332c0a6875b0ef2 0x4dc1418b210696 0x4de001807500d2 0x19745bb8b17047d))) (q (q (w 0x5ec34f863f070a 0x1c9c04187830276 0x1fa40fb81eb02c6 0x1fec3d688550eca) (w 0xd2c1a281370fca 0x1a41b4824d045a 0x249a034c00300ea 0x10142dc41379532)) (q (w 0x1a60348136829b 0x211c31f81bd1811 0x1de228dc7e30896 0x2c842f2875b0b72) (w 0xfec284851d0a36 0x28dc54b8c810402 0x155414e83671642 0x18744cc451b80ea)))))) (q (q (q (q (q (w 0x4da29dc5f90ab2 0x1a40c181870a36 0xa94589451b8006 0xa7427785f30026) (w 0x18761a283490a12 0x6625d861b0031 0x2ffc30dc66b0eb5 0x292c23e821e8c73)) (q (w 0x8f42bc8a2f09ae 0x197435d884d013e 0x96409d89930c42 0x187431f888d040a) (w 0x210c41187250ec6 0x17942f18bff1092 0x27e2f38ccb00ea 0x2e6404f81950eb5))) (q (q (w 0x1d4590818309a2 0x1a40c3851b1996 0xf0c50340698006 0x1a409b409f8276) (w 0x13bc5dc40698156 0x8162f1879c832b 0x5208cc3490231 0xdd42a486dd013e)) (q (w 0x2fc400680130022 0x2d1c5e48bb909de 0x112a00ac5f90f3a 0xc3c08c409f8bca) (w 0x4dc00180690612 0x2ebc19a844080d3 0x9fc3f483310666 0x32fa08cc5f9030e)))) (q (q (q (w 0x10ac674421f8bf2 0x2bbc083859d08b2 0x15141be832b0432 0x2a940fe8af1082e) (w 0x4642fc85850b06 0x1b21bac331066a 0x189c2d185a501be 0x1c9442689a70bde)) (q (w 0x213c42187a90fc6 0x12a402980210ec6 0x2ec1fa83f706da 0x25b4386817b02fa) (w 0x1aec35e88d50c6e 0x152c09284d70d8e 0x134425b8cc506ea 0x7845f481190226))) (q (q (w 0xcd41988441043e 0xcdc2fc8baf0666 0xcdc59281191642 0x2ebc19984408043) (w 0x8418783090bf2 0x2e9c2204021866a 0xcc4029cbc90bf2 0x8413d8275066a)) (q (w 0x86001807500d2 0x17e400b8ba717e1 0xccc029406d9792 0xc06fc3350662) (w 0x61c3f4411980d2 0x122c536832e824b 0x8f409481310402 0xc3c1b4824d03ea))))) (q (q (q (q (w 0xdc0dc89e88263 0x964050823f0af6 0x3b409883670df2 0x5ec0be81351a4e) (w 0x184c46a86251326 0x332c26b86c70d82 0x494590830f066a 0x134425b8b25066e)) (q (w 0x1d408c83350042 0x1a40018be9066e 0x2ebc29d86908043 0x1b7c0f140378bf2) (w 0xdc11680699792 0x2f142684037855a 0x8417f84c3006e 0xab403440378006))) (q (q (w 0xbfc11684d1178a 0x1c52034c0030042 0x272c12c871f0276 0x2c84665868a8233) (w 0x260c5034131830e 0x4c43c188550e4e 0x26641a483c3096e 0x13445e282ad002a)) (q (w 0x1a41b48183030e 0x1d417f85f9006e 0x1fda00ac0030042 0x37c00a4037988e) (w 0x16e439240158006 0x16e442440698e2a 0x2dac26b40df8ed2 0x184448c844b17fe)))) (q (q (q (w 0x37c12c823f0cbe 0x2c846658b9900d2 0xd5454b80ab00d3 0x7ac0f883690306) (w 0x134408482d50372 0x4940d581ad05fe 0xc0108075002a 0x1e24027878e81bf)) (q (w 0x1dc43be878b0efe 0x2bc41bc8692809f 0x15241f08587091e 0x138419b832b177a) (w 0xa540f581f103de 0x4245e282d5004a 0x4940d781ab0bf2 0x37c26882ff066a))) (q (q (w 0xe0018021002a 0x561a483450d21 0x2012010c11f05a9 0x212a012c5e10bca) (w 0x9601287f90bc6 0x1d0c39e8c9d0e69 0x1d0c2f2873c81bf 0x20e40bb88488263)) (q (w 0x1d0c2f0874a843f 0x1f8c2f287da84eb 0x3d423c817686cf 0x4c5e4864682ef) (w 0x4400687aa86eb 0x3014387448b8026 0x79a261c1cb0a42 0x101451541e790c2))))))) (q (q (q (q (q (q (w 0x9ec640451b99c2 0x168e1c4886e8a77 0x146e048851b0892 0x244202862909b1) (w 0x136420288e88bdf 0x223435d861d89aa 0xd24008806c8c4b 0x189e68c82f705fa)) (q (w 0x23a20a6c0910299 0x13641fd84050a76 0x18e444686bb09aa 0x189c00a83370122) (w 0x14ec44e46399a32 0x2442dc83fb080a 0x5431c8b6716d2 0x346411b80030c4e))) (q (q (w 0x17cc5c4829c8a77 0x118416982d515ce 0xd1400a87190986 0x14ec1808bf9066e) (w 0x5611b84d11a32 0x13e20b0c1610ef1 0x13c1c4850f0472 0x1e3401887890866)) (q (w 0x1aec2f1896d1116 0x1de43c5840509b2 0x2e62027c77f0f1e 0x122a00ac01517d2) (w 0x12144034239908a 0x2da406f8c9d0867 0x1cbc242871281bf 0x122e26a84d7080e)))) (q (q (q (w 0x2d2200ac34b0029 0x27d43f944c3869e 0x5f4477881b01da 0x13e636388d50bc2) (w 0x17e41fd840513a1 0x136427c880e8a77 0x7ec40e84850a76 0x1cfc18281f303da)) (q (w 0x130a27cc2370006 0x1dec3ca84f90566 0xaf440744c3802a 0xea440c42bd8672) (w 0x136426a8405095a 0x121453e881c89f3 0x223435d84f908ea 0x1dec3ca873f057a))) (q (q (w 0x130c11b8003002a 0x203c4778912857b 0x33f4390462791aa 0xfec20284071032) (w 0x256c482463989b2 0x18e423a8485103a 0xaf45a486270d8e 0x1cfc2f384c3069e)) (q (w 0xc00a877b0f2a 0x16e440742bd846e 0x203a153c2a70987 0x1aec27c462795ca) (w 0xaf43ae8627111a 0x13e600a877b0f2a 0x121440e82fb14f9 0x5439f84f908ea))))) (q (q (q (q (w 0x15a27cc2370006 0x1c8413e853b03fa 0xfec20284071032 0x13e45a484c30bf2) (w 0xaf43ae818b054e 0xc00a877b0f2a 0x143c40b4015846e 0x1d3c242888080af)) (q (w 0x1de4359861a854f 0x10ce219873c857b 0x130e3a78ce10f21 0x177c3bc8ce10e79) (w 0x130e36388d50986 0x136426a84b316d9 0x122c25982a689f3 0x9cc13f81e68a77))) (q (q (w 0x13e629d84f88c37 0x13c451985db10c9 0xccc34887bd1792 0x304a29dc1370662) (w 0x2f245a686278bb6 0xc0409b83330f7a 0xdba29dc53b05ee 0x2dd21b7c5f904f6)) (q (w 0x333a31cc279030a 0xbf436a85d508c2 0x191e193824088c3 0xb52335c335026d) (w 0xa54158468b8562 0x3b416a82d317ce 0x12dc65f8849182e 0x2fa417e81af0bf2)))) (q (q (q (w 0x6ac0d6866b06aa 0x2e241db42b18a76 0xdbc0f882d10656 0x11d41fd8a870726) (w 0xbf42fc84d509ae 0x2d940d581ad06aa 0xac426884610cd6 0x244572436f8a76)) (q (w 0x2354230c5dd0ede 0x2fa4158836f0d8e 0x6ac0d6866b06aa 0x177415342b18a76) (w 0x1354349cb6906df 0x32ea34fc88d0d76 0x176c09a884b052a 0xbf4230884f184a))) (q (q (w 0x6ac0d6835517d2 0x19ac25b853b0d3e 0xac611b80030562 0x135426b84051139) (w 0x541588b2288c3 0xac658681e2802b 0x230229dc0310f11 0x259a34fcb211996)) (q (w 0x14ac24c46bd83c6 0x14ae602895b15a6 0x27ec366c53d142d 0x1b7e08887030196) (w 0x2f642fd82d30396 0x29c2375c29507e2 0x1122379c359002a 0x154c28d470d8712)))))) (q (q (q (q (q (w 0xd6400a84790de6 0x146e23c851a8e27 0x1c562b385551771 0x1c9e3d9834909c2) (w 0x1c323a5c02913e9 0x542a9470d8122 0xcc57c476786b2 0x2dca3bac2d508e6)) (q (w 0x122c27c80c516d2 0x1e1e1f284c88917 0x27da3cbc2f717e9 0x1b1c29e88d5144a) (w 0x11d422e84d5142e 0x289222ec5fb01da 0x664363894711aa 0x12dc22e839308c2))) (q (q (w 0x1bac0f8810b066a 0xfc42a98a71083e 0x1e5c16980ed17b2 0x67a22ec2950666) (w 0x4da375c10b021a 0xd6400a823708ba 0x101c39647978226 0x201c2ef88808f77)) (q (w 0x1f460488ade8f9b 0x1f5604884051181 0xc044c6868b14c5 0x1e5e3cb8cc48d17) (w 0x1fa6008800d1799 0x3b41a586251865 0x256c48085988c4b 0x5343b648058b52)))) (q (q (q (w 0x200a0a6c879109a 0x27c15e48678c0a 0x101426c86c711aa 0x1e5c3b3834b10ce) (w 0x11b45ee8472813f 0x11ce2d48ae6857b 0x5f446a875316d1 0x256c44e8091080a)) (q (w 0x187a3a9c0ed08ea 0x187e3a9830105fa 0x10141c2897701bd 0x227420184710122) (w 0x1d4e23a895b01bf 0x11d43a9830101bd 0x5404f84850c3e 0x1d9c3cb811306b2))) (q (q (w 0x1c0c1a2829e813f 0x5431282d30eea 0x304a06fc23706b2 0xbdc17e8349040a) (w 0xa7a102cc6f01be 0x7c40ed8a630016 0xe4c2eb85b70e1e 0x10cc2f1887c853f)) (q (w 0x187c180829e8c3f 0x8dc1028475090a 0x1d9c3cb87130226 0x1fe204fc6f3013e) (w 0xcdc04f420596d6 0x2fa45cc809f8f2e 0x163435d409f813e 0x30ba14fc40509b2))))) (q (q (q (q (w 0x78c00680130332 0x4e1a183470022 0x16363ad813d0ff1 0x1d3a30fc98d0025) (w 0x27c312c73d0bbe 0xb54076869e8e07 0x187c376871383d6 0x46461447538306)) (q (w 0x235416a817b0372 0x1a7c36380ed0c26 0x2c843a9879789b2 0x7dc37647539996) (w 0x135a30fc1830c3e 0x30cc44686bb096e 0x34841df812f01da 0x175c6658a630a5a))) (q (q (w 0x1d4c23a83930c3e 0x8dc1ac80150aa6 0xd52434c6f30e06 0x26bc30f88690356) (w 0x154c3a984750726 0x187e1ac80150e06 0x1d4e4c68a290e1d 0x1a2c141811f0da9)) (q (w 0x187c3a981ad0572 0x5411b87030aa6 0x298a30fc6f306b2 0x9cc0098355055a) (w 0x18940c386ed04f2 0x27c11b898d0c3e 0x35434140138de6 0x11c423682d50066)))) (q (q (q (w 0xda2139c109178a 0x1d9c11b82830e26 0x1aa30fc7030306 0xe0c1e583ef0a6a) (w 0x5bc0b3839b0782 0x4cc0848af501c6 0x7d416a82d10186 0x6bc2a881f703d6)) (q (w 0xa0c1b484190132 0x187c23a81830bf6 0x1d9c3818359002a 0x1e5a035c2370de6) (w 0x1ac3b38b211996 0xb540dc80688187 0x1c0c3e684770d9e 0x30c03587670026))) (q (q (w 0x2f240ca81e28027 0x1ba2035ca63051e 0xd1c1a1836904f2 0x32241aa40c3830e) (w 0x30c1b489f904f2 0x1c0c0c386f3046e 0x2eb438740c38026 0xd0c48a80e394c6)) (q (w 0xab40714133830e 0x30c09989ad14c6 0x4c37982370e06 0xbfc3124013822e) (w 0xd2c009c09f0026 0x4ce04f81308187 0x1ce423980210dd9 0x392010c2ff12b6))))))))) (q (q (q (q (q (q (q (q (w 0x8427e84930922 0xbfc602895b0b52 0x30c2a9814d0043 0xd6400a85fb0266) (w 0x11dc4b741678026 0x9e4202861a82df 0x1aec1b484d9068a 0x30cc34f888d030e)) (q (w 0x18a43098646832b 0x78a141c4d90d8e 0x21841b489f904f2 0xa0c6658405030e) (w 0xb4c16a828f0372 0xbfc048819501da 0x1bcc3b380130266 0x18fc4c98a7a832b))) (q (q (w 0x244314817b1472 0x20844198837080a 0x120423b80371072 0x30c2f3819508fa) (w 0x4c379876702ce 0x9e401d81da806f 0x1a40c383690252 0x1dd40dc84290e22)) (q (w 0x8dc0848bc505aa 0x5bc593406985fe 0x1acc40087f7080a 0x5403480371006) (w 0x59c09980c306b2 0x1c9a01bc6f30ece 0x59e1ac8015046e 0x5be518889f0ec5)))) (q (q (q (w 0x27e41a281eb0561 0x1014593419586d2 0x21dc43880910507 0x200435982828563) (w 0xa0e15885e31006 0x2c840bd8119047d 0xb540dc8195030e 0x235461980ed05a6)) (q (w 0x31ba08cc2ff0c26 0x1bcc08c86a30506 0x30c099803702ce 0x11d406f41198026) (w 0x8dc08c80df84e6 0x59c17f8359002a 0x4c3798133006e 0x4cc17f80de8233))) (q (q (w 0x8dc01b87270de6 0x37e1ac80150026 0x20ec09d84770bdd 0x4ee2f188770ed6) (w 0x101423b896f0505 0x37c09d88030fee 0x4c39386f30186 0xd6400a80370232)) (q (w 0x842fd4037846e 0x1dfa010c2ff17f2 0x37e3c7847700d2 0x37c2f28069009d) (w 0xd6400a80210aa6 0x1de409980c30026 0xdc0b080370de6 0x1d3c22e8cde8027))))) (q (q (q (q (w 0x27c1ac8015046e 0x159c0a640218026 0x7c41b4811f0726 0x107c5e385fb05a6) (w 0x5411b829507e2 0xbfc19a86f306b2 0xde66280130042 0x1a7a027c1f70a0d)) (q (w 0x159c0c386cf08ee 0x17ec169836901da 0x5411b8295178e 0xcd4379803706b2) (w 0x3314009802105fe 0xde481823c8043 0x4a034c21910c5 0x4a010c021066e))) (q (q (w 0x1fda009c02117d2 0x11a010c73d08f2 0x11e05680b30772 0x221204fc2351859) (w 0x15a451a40b3846e 0x37e2b68aa68187 0x2d208cc2bb19b5 0x17e467240b58682)) (q (w 0x4ce2b68a74823f 0x2df209dc56f0bfd 0x2ebc4c541618bf2 0x6561148bf282cf) (w 0x1c62139c4f105cd 0x2ebc3e04283860a 0xa0e0d682828563 0x32fa173cbaf0a2d)))) (q (q (q (w 0xde420d4393835e 0x106e1158bf08737 0x200222ec3890f11 0x109c38f44fd8712) (w 0x3d607a8a30884f 0x145e16881eb14c5 0x258a29ac0051041 0x14c22f7c1c30ade)) (q (w 0x1fea2ffc1d10ae2 0x1d230dc7f708ee 0x15bc2a1461f8b66 0x1fea314c4e10c4b) (w 0x2c92323c807116e 0x16cc341ca590026 0x143c212468b866e 0x1ba600980aa8d3f))) (q (q (w 0x1bb640085e5108d 0x1a2c374c6e900e9 0x20e423b88548d17 0x186c40346f390f2) (w 0x1a2e2d9868a8c37 0x78a381c26906d1 0xa4c5f2470f8692 0x1c4e0cd8bbc8e23)) (q (w 0x42c2ce84450579 0xaf621589f1052e 0x1b7439b82f31301 0x1ada222c6cb0f42) (w 0x15c2e447199232 0x1afc33f88a511ce 0x27d202bc4d90d8e 0x1b7c393c29513da)))))) (q (q (q (q (q (w 0x1b7e66285fb0ade 0x1d433984c30d6d 0x16cc20186df18be 0xa4c08589ee8987) (w 0x23540bc8b428ce7 0x5545bc84d50d8e 0x1a4c2228947026a 0xaf44f780ed00ea)) (q (w 0x33142fd82950ade 0xaf609b84c30d16 0x4044c7894f12fd 0x130e0848960888b) (w 0x218a2f4c5e91401 0x2c8a36fc19f169a 0x55425b8b2d19d6 0x1b3c23b86df128e))) (q (q (w 0x1d436f894702aa 0x17ec2b78727088a 0x4dc15e868b198a 0x103619f840c857b) (w 0xfc2211c4b50845 0x17c50981c30486 0x84c197833b067e 0x108c4074243852a)) (q (w 0x206a211c80d1036 0x203a16fc2df128e 0x1b3e0aa875d142a 0x1cfc24287a105be) (w 0x203216fc77b01da 0x1dec16f810b0a36 0x241216fc0750e7e 0xb7e16f851b8e4e)))) (q (q (q (w 0xa7e339829f1019 0x251c21183410eb9 0x42408087a10d9e 0xf0c5f1442381da) (w 0x1e8410c87d1084a 0x206c14f88170a1e 0x1dec28784230e4e 0x146a14fc81700ea)) (q (w 0xa7c23b880d0212 0xa7e15e868b05be 0x244478888d02f9 0x1cd416fc257080a) (w 0x3b44c082f30847 0x146c16f87888a37 0xbcc13a451b81da 0x101402b46cf9302))) (q (q (w 0x1c9c367874705e6 0xa7c03a868b0a36 0x146e38c867c80af 0x1b3e42385e110e1) (w 0x108e07684850845 0x2441fb896d11e1 0x95c39a86df880a 0x100c2388385090a)) (q (w 0x1d402b842308ea 0x8044d54057853e 0xa7a38cc32f0847 0x55a3a9c0751a0e) (w 0x251c1ed47678682 0x143c59447758212 0x1c9c1af86cf0cf6 0x1d414f82570eea))))) (q (q (q (q (w 0x1b3e3a9847700ae 0x3b408482df0efd 0x1e5e08489168eeb 0x19dc16788b11631) (w 0x8045f8835f0606 0xcbc19d8835067e 0x1e5c4b082930ce6 0xa7c12b82bd0d9e)) (q (w 0x1d4c23b805700ea 0x1dd419689ee857b 0x1d4c23b82bd00ea 0x30f202bc057053e) (w 0x2440be888d0cee 0xa7e03a80ed0f16 0xa7c15ec7270d71 0x15c34588190e92))) (q (q (w 0x1bcc10f878a853f 0xa7c15e80ed0212 0xb7c5cc405780ae 0x1d434580ed0406) (w 0x1014549421f80ae 0x2e6214fc50f04ae 0x317c23883850dbe 0x95c14f847508ee)) (q (w 0x1d434582030dda 0x4a210fc057043e 0xe72094c0e10302 0x219a14fc6bb1292) (w 0x15e2d9821f00ae 0x2f7a10fc4290b39 0x19c0aa824309c2 0x13ac5ef42bd80ca)))) (q (q (q (w 0x1960328067057a 0xcba15ec4c30e6d 0xc7a167c2150526 0x218c0d281a90226) (w 0x52440742bd857a 0x201c4a3887c8293 0x2aea16fc5e50bc2 0xb7c426439d8ade)) (q (w 0x95c2018d0885bf 0xd043eb84450eda 0x17744038881059e 0xb7c378884d0bca) (w 0x1a2c02b881d10f2 0xb3e16786728987 0x201c35cc5e51099 0xb7c37882cf0d9f))) (q (q (w 0x1f5a167c0570986 0x22040328155029a 0x1112032c84d0bba 0x1d3403286f10b66) (w 0xb3c3c7883d02ee 0x19ca16fc057109a 0xb7c03286f10b66 0x1b3c02b82cf0f1e)) (q (w 0xb3e2a9806580ae 0xe0a15ec6730579 0x8a460042df8eaa 0x70c12244458e2a) (w 0x4ba261c56b04da 0xf021d7c3af0766 0x13f2021c5290086 0x167a1d9cbb10bbe))))))) (q (q (q (q (q (q (w 0x45a068c0d101a6 0x110c4cd44fd8122 0x1bc63b984c88dbf 0x87a38ac03308e1) (w 0x10ac2cf421f8b5e 0x16023aac2970ea7 0x24c23bac4ed09de 0x320a3cbc8e704ae)) (q (w 0x6f447a41198232 0x4fc0a185fc8f43 0x1fb43d0886e827f 0x69e0d387128287) (w 0x1c4e0cc81a50a61 0x1120d3c19f034d 0x1162c383c103ea 0xe0a0fac1430fa5))) (q (q (w 0x23343ee47a190c2 0x205c60a87dc8f83 0x11c23e6c77b0f2a 0x1e1a014c02d0052) (w 0x13ac5d247878736 0xddc1bc84c88fa7 0x25414b819a8faf 0x137c1f486f08fef)) (q (w 0x101c63a46f18a22 0x9f413b82389037 0x1bf61f286fc90d3 0x21ae1f283e912e1) (w 0x21c61ef8c870df9 0x21f600580cd14a9 0xb2243fc42b0535 0xc1c5e242c9819a)))) (q (q (q (w 0x224e61b89ea910b 0x21fa44ac0f3182d 0x175c2cc859b0616 0x86c2a2487f8daa) (w 0x22de20288489167 0xd1c5e4830f0e05 0x23b20c1c1830686 0x3342cf43438722)) (q (w 0x8a4611434795ee 0x2fbc0e885ff1792 0x17e4001815d0212 0x230649f81788e07) (w 0x13b44c284630a09 0x2a92276c5f909d6 0x4aa46dc5f904e2 0x2e52095c0e10206))) (q (q (w 0x2ab426548ed8aaa 0x23be28884df07d2 0x238a16fc56705bd 0xec50748e386ee) (w 0x11c45ff839900fa 0x1b1c12680ed11aa 0x28e42878a730df6 0x1d0c16f8849080a)) (q (w 0x2ff440d8abd084e 0x213440788470f02 0x132c1bf83e50bca 0x23bc471899b087a) (w 0x29454c8321095a 0x23c62f2884485bf 0x109a47bc4050f15 0x3b443489110102))))) (q (q (q (q (w 0x2a8c1268471069a 0x240e2aa856711da 0x15f41ae82ed0c05 0xe2c23880ed0df6) (w 0x28fc26d8a65070a 0x15d403a854b0ade 0x264c12b825d04b6 0x1b04539867f1116)) (q (w 0x28e428786c70d76 0x1e044818849080a 0x1ea4426880f108e 0x2a6c2f288231086) (w 0x131c19084ad11e2 0x29416f8a711532 0x15f608686f685bf 0x295c1388c8d02cd))) (q (q (w 0x2692301c5f90aaa 0xbb404680870172 0x18dc1ae8bff02be 0x97412d867f11aa) (w 0x28e448e86fb0d8e 0xc3018849080a 0x2af440d8743084e 0x203c3b1878117fa)) (q (w 0x208c42187a9109a 0x23bc19084ad0bca 0x253442440b99532 0x118436089930bca) (w 0x11940f182af025e 0x7c4155850d077e 0x2b0c4578a1b0b36 0xe3c2a5855d0be2)))) (q (q (q (w 0x12b428884df0d1a 0x17e43e984c50706 0x29416f80b9098e 0x9b4001425d9532) (w 0xd3c500823916d2 0xaae476824d069a 0xf4c56386e71105 0xe2c0a888c302f6)) (q (w 0x28fc26d84f509ee 0x264c12d894d0a96 0x29cc46a896d1116 0x143c36386bb0d82) (w 0x1e0415588491472 0x1ea4426880f108e 0xe0c12e85e51046 0x2e426384c50fa6))) (q (q (w 0x12b405282df0bf2 0x319212dca990bce 0x236a12ec99b10d6 0x26641a842ab8aaa) (w 0x224c4f382b30ace 0x30dc2d4832111c6 0x183a157c95b14e2 0xb7e408885502c6)) (q (w 0x203c424891b0c3d 0x149416c80a50bca 0x29c41d882af1536 0x174c61b895b095a) (w 0xabe54c825b0b52 0xb2623282c9121d 0x26641ef89e70c01 0x224c2aa82b31a0a)))))) (q (q (q (q (q (w 0x30dc4ad88e311de 0xbb62fc85a9141a 0x21241d8ca5f1471 0xb6405285e5101e) (w 0xbb454d852512b6 0x30dc2e982af0592 0x12b412d85a912b6 0x32da052ca990642)) (q (w 0x2ea412e425b81e6 0x15542b3851111c6 0x1014491844a84bb 0x9742f288411092) (w 0x2a642d98075095a 0x2a64052834b0642 0xd1443e829a84bb 0xabe265843d043e))) (q (q (w 0x29419088ef10d6 0xb264718a991a32 0x152c1a283491a09 0x264c3a1894d024a) (w 0x1bec39286c101e6 0x10145fe881b1472 0x1e043f188470a1e 0x179442688411092)) (q (w 0x2a6425688ef1a32 0x1f8c44a8742877f 0x29416483be87a7 0x29454c834b04ba) (w 0x179400988408593 0xbf40f8816100ea 0xe6c13f8509152e 0x15544b884cb147e)))) (q (q (q (w 0x34642fc88ef10d6 0xb4a13fc8e31532 0xbfc0ae8bef0e1e 0xbd44d242ff8212) (w 0x22e4043822505de 0x2ffc2ba80ef01e2 0xbfc46a89930262 0x1bec36386c114e6)) (q (w 0x28e45fe850f00ea 0x1e044238013080a 0x1ea442688411092 0x23bc2f288231086) (w 0xc842568d1904fe 0xb2412e80a51532 0x97654c80a50696 0x21fc18583491791))) (q (q (w 0x9742d4895b141a 0x29654c8321014a 0x97647188ef10d5 0x110c19089330996) (w 0x22f213fca99014a 0x131c164c5670fa6 0x9fe0528a9904fe 0x2bf416a81cf00ad)) (q (w 0xb6417187e30212 0x1b1c03a867f06ba 0x212450084d504ae 0x1794426880f1082) (w 0x11d425688e30936 0x15e13f80a50886 0xbbe45c8ba3108d 0x123c202874305e6))))) (q (q (q (q (w 0x203c42088491536 0x131c2f28845109a 0x29454c827f00ae 0x179405c884080af) (w 0x101417740b980ae 0xd8412682e71092 0x135417986c70cfe 0x213440788410e86)) (q (w 0x131c54d848f0bca 0x11644c287570172 0x2a6425680570bf2 0x97202bc0a508ea) (w 0x237205cc8bd098e 0x23bc2658847079e 0x264c3d488430bce 0x134c35f88a50d82))) (q (q (w 0xd2c42084ad080a 0x211442680b91092 0x11d454c80570bca 0x1d202bc0a50886) (w 0xc84173856b0896 0x280412684cb07ca 0x11d426a86c711aa 0x2942218841095a)) (q (w 0x32641a8427f901e 0xb844cc84730fc6 0x1d41ae856f05b2 0x212436382570cfe) (w 0x203c13f84d51402 0x12443a184750642 0x132c1ef85e51082 0x12b454c88ef0886)))) (q (q (q (w 0x57a13fc0a500ae 0x1a9406e838b027e 0x1b8437186950c8a 0x253453982251106) (w 0x18dc4b689930a1a 0x1b1c35d86c1180a 0x101451c81e10622 0xd241a288490472)) (q (w 0x1d8c423827f133a 0x210c3d488410e86 0x132c1e785e51046 0x110c2f384ad11de) (w 0x29402b84911532 0x1d46758814827f 0x1f4c3d0856f0696 0x131c54d82c910a2))) (q (q (w 0x110c02b848d027e 0x12b454c80a508ea 0x28cc14a8a4c80af 0x27d438a8726814b) (w 0x9fe1eb835c827f 0x1e3c3f7813d1485 0x1fb2164c74d0eda 0x96a177c74905c2)) (q (w 0x1d243c587ed0c32 0xc2e49c8a6085eb 0x28ea1c5c10d13e9 0xf5c1ad43bf9202) (w 0x112e0a9819e86b7 0xb7e4088ae305bd 0x15c41ca81d30a15 0x112e0aa844a83a7)))))))) (q (q (q (q (q (q (w 0x1e2c3a480f31865 0xefc50b44c58fda 0xf7c4b243bf852a 0x1e1c2c3457587d2) (w 0x7140cc8ae10126 0x78c1368b4f048e 0xec22e9c56f14ae 0x1fc444085f185c6)) (q (w 0x1774596881f10b6 0xa4414c85d3066a 0x10f42238c390b3a 0x1bc42ba84c90fa6) (w 0x133425682150ade 0xb8c4f94601826e 0x1a9621e86de8c33 0x1e4404886570481))) (q (q (w 0x1fc444081bd05c6 0x8042ee881f10ea 0x13241f483df0a8a 0x1d42b387d70d4a) (w 0x2a0a32bc6f10c02 0x1e443a783d70122 0xa142ee881f0fe2 0x132421e84470b3a)) (q (w 0x1d432b800310d6 0xcd437887d70c02 0x2c4232bc137099a 0x1b7e19783390a7a) (w 0x1b9e3f68a390fc9 0x216c12b8bb714e5 0x12b42ee8b2d103e 0x180403a86570de2)))) (q (q (q (w 0x1e4444a874e8caf 0x1774596885b0fe2 0x4dc19a86568def 0xe042644657899a) (w 0x5745e4438186fe 0x4fc4fa849b0392 0x151410c82bd0dd6 0x5ac36f42bd8abe)) (q (w 0x2941f483df057a 0x1f5c26686a50992 0x30e2052c2950de2 0x65215ec43d088e) (w 0x17e42a284650432 0xf7c1f48381014a 0xaf45268c390992 0xcd4052c2950de2))) (q (q (w 0x4dc30083810cae 0x9346104195899a 0xfa42b386fd0a8a 0x6f43f6460187be) (w 0x1644449465790de 0x2a7432f46df9336 0x1b7c2a382010476 0xb8448d470f84ae)) (q (w 0x1d3c248870e8e2b 0x216c3f881bd0e2a 0x1774596881f10ea 0xfa40ca84ad0aa6) (w 0x4dc2ba807507be 0x1f5c37886a50992 0x1bde37b80748e1f 0x1c3e266866b0e1d))))) (q (q (q (q (w 0x2944506833d1791 0x1aa421e84470ee6 0x1c561c085750992 0x111c5288a0d17d9) (w 0x340c5f84787887a 0xfa452882810a8a 0x1aa43ab84590abe 0x24ea140c5f913be)) (q (w 0x9340de87a181e6 0x21d43f887910e9e 0x13242ee86fd103e 0xc03a82810f0e) (w 0xe043eb84cd0e2a 0x1bc438785f9026e 0x111c4494281832a 0xe043eb84c90d52))) (q (q (w 0x15d400186f68703 0x12b409b82810702 0x19ac38786f1032a 0x159c4384281899a) (w 0x15045f58bc68703 0xfa42b386fd0702 0x151a1c0c57507be 0x1b7c4f8810d196a)) (q (w 0x5ac4fb4547827e 0x17ec2a383bf0a7a 0xf7c1f487d7099a 0xaf426483810aea) (w 0x5ae0ca86f10502 0x2fac5ec871100d1 0x17e42a085450abe 0x13241f483df02d6)))) (q (q (q (w 0xa040ca8137057a 0x1f2448d884880d3 0x1a94264857510d6 0x15c3fc8845095a) (w 0x210437887d7101e 0x8542e9416b80d2 0x2445418742832b 0xa640ca87c90006)) (q (w 0x111c2ce82850522 0x211443584c9087a 0x65637887d70fc6 0x93430c821518a5) (w 0x246c30786bf0f92 0x2124202850f1472 0x5ac2fc8781032a 0xb8c3788841108e))) (q (q (w 0x15c3fc84ad101e 0xcd4034884d0fc6 0x1a402b87f9099a 0x65627384f682d7) (w 0x196c26d850d15d5 0x159c30085410b02 0xa061ef83e907ca 0x95c3c0809112d5)) (q (w 0xa0442443bf901e 0x15d43e481bd077e 0x1c5400142818ff2 0x132435486a50f0e) (w 0x1f5c37888470502 0x15c3fc8845099a 0xcd40b580690fc6 0x15c03487f9099a)))))) (q (w 0x6e43298c3e82d7 0x153c1f886450c26 0xb6417882eb0d8e 0x95c48d8a391a3a) (w 0x503 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(2,188022327369750),(3,1825580289944514897476308764278790),(6,1026919682631073927),(8,1026919682631073931),(9,106115153797167),(10,1004403328727646255),(11,124259780608138),(12,263428182966041406194467411115144646759735649181507598),(14,100957333674372041076719688),(16,7896044216647773003834),(17,515043509127709532471063355532),(18,1982650),(20,999917878961627271),(24,16309346334),(27,1771099123350428139534),(32,963870381855465495),(33,4888595568657767060404891605606545),(34,40047821160975727666214591715507044486),(35,435805674616520401644369838214),(39,8781690634856362746022),(41,8228090128972368904348),(43,133605495595067),(45,133606502359213),(48,1071953480082833547),(50,74962256289212361784475745),(52,1135040711592960091),(53,4929214862666153399429579972903080),(54,1004401684494221450),(55,10478165015062468829203),(56,1085490119702847633),(57,792372905794208187097280798734),(58,1425454),(61,864759302471499804),(76,11678122127),(77,16624574905800796888285198),(79,138554573168781),(82,5111781311830104466299844826685614),(83,292764765259030554),(85,1523808),(87,3209985700644520189978),(89,1080969473349263407),(90,139099496489018),(92,626472622245421638799985418455),(95,68623707732133950399835851584589807650),(97,1085494518957400233),(98,1134986277444886544),(100,139104530260141),(104,133605830647955),(108,436899747295928376),(109,9335174031210079281335),(111,133606166577322),(113,599232499111769452597506064552),(114,1099011914909532372),(122,10551929455767118389273),(127,107295856132375647535620130),(131,968367938397724810),(139,16912957470),(140,963870386016411671),(141,3247018808627060531226),(142,1945606172422307854),(143,8228072111824878878862),(146,106114214731921),(147,1040455773703315625),(148,55616380669045303061651592),(149,65289927079803932852248712),(152,12483493912),(153,1094502268303753416),(155,2064570),(157,1022418831984132266),(159,4929195053208780138374133886337174),(160,1121530463943147702),(161,6288141257870824601636739226157103),(164,864776896872423488),(166,74962255955889908493967391),(168,130845172359183),(172,12483526811),(173,3383607),(174,1094492919233421465),(176,8228076619823022727334),(177,79172421288017),(179,74962293218737005958398120),(181,1135040711592960182),(182,9335137999664281157777),(183,1288115259294605334),(184,1445708812807438350),(185,5111711971772808855189187672096916),(187,436899197472727065),(193,1022423230030520473),(202,31435871780638147534438414),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(209,282270278373146871828672757766),(210,92918531571846),(211,9298240007911865663622),(212,99515601338502),(219,23757471843),(224,10847144912192706764806),(233,1040455773166362759),(235,819750800968704134),(236,166029410197518),(237,1035923583082487942),(238,1035927981128999046),(239,1035927981531652230),(241,1026919683100868776),(242,3166841946426044148032764345832170247262806042),(243,1080962878159519856),(250,6288141257870824840332470433357874),(257,12886425664),(258,102265051127866),(259,1342104577746755594),(262,133055269281878),(269,837765199746654346),(271,1139544310817661106),(273,4612122915974116999197),(275,1026919682966642856),(284,98967590600794),(289,626471110534501579180253347979),(301,16624464202816157001129998),(302,5132063721434494065049480413683868),(305,68915892971992665942253714),(306,8781492448434943303822),(313,9335156016812308357286),(314,16241590296),(319,1441288232415461441),(320,22198641485746614749203194092582828899400530804761),(321,9335174016363987919017),(323,1139547611231740086),(325,11289920815357093109778),(333,837769598330101906),(334,1062973771840176302),(335,1589827299216908370),(338,9003105606937009897652),(339,9298275989428407902297),(341,9335137991416266219665),(343,2821375060294558805784577388017559923691274396),(344,9187564047075007463600),(346,1094498966681591986),(350,1094496219781619895),(356,86447346507247450219020379),(359,9150621010532305518689),(367,4868315635840297930531573135573040),(371,8892402621749917253808),(374,5132066197313908521495430497009814),(375,8855256894083166642233),(378,2776769478865242419453027998127900671114297358),(383,626471110534627685467914887321),(389,67103352950441142543343768),(397,1116998273120780440),(398,1441187618644942865),(404,10470252679),(417,68916963040788673559994503),(419,8966135548799832473751),(429,614073271218444040752331014158),(435,12483739702),(439,9298275989426595913817),(442,8966144558197707735208),(448,616567590700027558574220075191),(453,8966085996559346221191),(454,12027736550504451858438),(457,9187564047072390217897),(459,117657945710681),(461,14295900304),(462,96768768483467),(464,9187573050975391776947),(465,891425031574052344718489354278),(468,139104395952309),(471,7416487435122425118868),(472,508960090381361208),(473,1135033562417520711),(475,1135039063466459306),(478,8006792252681929171110),(482,73451025209694036388372614),(484,1486237360156401674),(489,450656117650424836377708716063),(491,1116992773347090489),(492,500954136914577836717814940053308077883402),(493,16242098262),(496,130857051988138),(499,1135039063399211180),(504,1094477526137757862),(505,1094475326778589318),(513,136353804386393),(518,1139536062601035915),(522,15052993570294320398402),(524,16107839632),(525,1067478468093370536),(527,73450729886136926427529384),(529,770151273629868046),(530,508966138500882520),(531,12483428368),(535,1049464069583937707),(536,1040428282691272873),(537,9150422813660022513722),(539,1288061931101593614),(544,8412557569709464420508),(546,1139543212044009646),(548,3247018808625449869326),(549,1022419930287661190),(550,9298253519815964197066),(557,117653515919375),(558,126449676247070),(560,12987624852550708895836),(563,684613670324084766),(569,76473745663680668939780263),(573,4464580488031405129753),(579,418884798493483022),(581,12987642871347265273953),(583,1026940026482163865),(587,1121529913381937353),(594,2535600817311252396811032652480546),(597,21476352065),(603,16912711773),(604,977334451627892784),(605,123314123386407213708361757),(609,1085468127255675049),(610,10552618574138192035887),(615,1585329197751664657),(622,4316799350066922192914),(624,16242229475),(625,126457260597391),(628,931005871798895159290219675704),(630,1094501718413795543),(636,106394770402076797124223067),(638,138550947733519),(639,4169432588352093691951),(644,139103456207016),(648,133606502359261),(651,8486331036855090684078),(652,9335079424828491759772),(653,176479200354392),(657,6774572422831445352316657853841474),(661,626472924476808980763803721880),(662,1080992019110232232),(663,614091106047893552814687387848),(664,74962256325246109491724454),(666,188030850195478),(667,71939646596776408078729384),(669,16308289566),(678,8523395679932774531207),(680,100616656593031),(681,1974494),(690,1135039063399170220),(698,121509793718447),(702,8191327264457543311495),(709,9335169526511208620205),(710,837755296490446875),(721,1080990361923018823),(723,1914087023150120998),(729,1818799),(730,29319808829440772280672285),(732,3579078221848289452046),(733,1360178899841269774),(734,1135043461982617780),(756,4612212992916010311728),(758,2941263),(759,842273747444818089),(760,4464621025928092852279),(766,14351864145614343323654),(767,74962256293718160435437736),(769,42041866001036290493141821147850178705),(770,16107044923),(771,14942159955973048975366),(772,15089733908562725388294),(773,15089887040847405711394),(774,3449143),(775,4169432579004432842800),(776,3514655),(777,3547439),(778,19260776504),(780,1042418959786412277015595376678),(781,1117010367815032890),(782,1585399020699525208),(783,1818670),(784,3481873),(785,3514641),(786,129757540114602),(787,1089970077414260861),(788,1090000867632210090),(789,3449113),(790,124257364729994),(791,2398328957552807895062),(792,138554707198038),(793,292764764185247766),(794,3416349),(795,3547421),(796,1121502421430018193),(800,9187573042176412975271),(801,98417969029258),(802,14647165183078376472610),(803,74960263473327373472448568),(804,963869287847886934),(805,16309305525),(806,6715299456500600873014),(808,3186987),(811,8855473083357954695207),(812,67405547493827958780666004),(814,3481903),(816,34155991687194967395319822),(820,360328654200455182),(821,16913014941),(824,3547447),(825,69521167570066619963170950),(826,80273610948675),(831,3547457),(832,3187015),(833,138551418609838),(834,3252579),(835,14647165200672710262850),(836,3252585),(837,14899749047),(838,1094507216106086601),(839,3285347),(840,8412544060560386654376),(841,1135043455740551257),(842,3187019),(845,193528073035864),(847,4464621031976145264728),(848,3514703),(850,8486502194534135013576),(851,436897547735842830),(852,1121521666105204940),(854,3514711),(856,2434136767347830231678982132613144),(857,102258474082319),(858,9187550532427432255689),(859,193521630584920),(860,16643981371),(862,626472924476817994559859818664),(865,157232243359761),(866,34154552728568326877552662),(868,80273610948638),(869,1035908187906162790),(870,8966194095595055407275),(871,16644522104),(873,8781695141208057913558),(874,1121530462130938039),(875,3481959),(878,1080944184179867760),(882,1121521666105114777),(883,1585399022444314678),(884,106115355828398),(885,1022435325195247754),(886,15436562534),(887,36574175493948579860906031),(888,138554774446301),(889,1117024663345430617),(892,16912613392),(893,3579082725447916797974),(894,1085498366912733360),(896,436899746356125713),(897,614091710584567814576812777625),(900,508966136890007600),(901,1094505566838562986),(902,3800425643783286415385),(904,968376736571383955),(905,614090803816416128954730102918),(908,56523849801464234482458638),(909,129754184671371),(915,73450729886136376067539078),(923,684627416971264024),(924,76473745663680668939780273),(933,8965959893569615552647),(937,1094498968694833299),(938,1094498968694874259),(939,125359158403281),(947,1139513520465002634),(953,133605831188693),(954,132507124932816),(969,1139541013155184840),(970,105557411618831),(971,4169256925423617753102),(972,819735405792378934),(974,837768498281513018),(976,2398324453952576544793),(977,133605831123122),(979,14315123807345938333762),(981,80273610948698),(982,98967590600800),(983,333304857412976654),(985,16175128798),(986,9335137990867450216649),(987,1950108668511100942),(988,10588940064447313485871),(989,1089950282312065105),(990,1135006073687965820),(991,71937986169105902001897518),(992,9150449851754151936057),(997,15503081502),(998,69520318997255801788555286),(999,9335174029561080512725),(1000,4169401058205691666463),(1002,4169401058203879596054),(1004,133056746307754),(1012,1026919682631073959),(1019,601694174053664785226502627466),(1026,9335174031210079256727),(1037,436899743470403601),(1073,828762946549137542),(1075,16107651184),(1076,1085466478122246234),(1081,9150620988537844391975),(1086,69521204589670402100715667),(1089,1639378441399271468),(1090,1121514516997619865),(1091,1504264404458881094),(1092,7121271971550816567440),(1093,3383655),(1094,3383583),(1095,2629919),(1096,176473696845846),(1097,9187577558973267247304),(1098,34155733486824979280683033),(1099,1117019159009239136),(1100,69518842983037269615321177),(1101,1445681871819456526),(1102,1117024659184681049),(1103,1288079525166702614),(1104,2941215),(1105,157784281120816),(1106,3449209),(1107,3088705),(1108,1445722008624889912),(1109,4464634540573453647920),(1110,1950088878576943126),(1111,133606233923782),(1112,3383599),(1113,71939794040102617791955082),(1114,3579064711049407315990),(1115,131947905630289),(1116,36574175471427284195803161),(1117,4464634536726706651192),(1119,2892063),(1120,2066283055127776673814),(1121,1504264404458881038),(1122,1035929631336022183),(1123,132502896615563),(1124,824256599686439062),(1125,100617260703894),(1126,1116998270905163831),(1127,74962367014717751138255046),(1128,1026940026280878283),(1129,544999333566095416),(1130,3547423),(1131,3431504269258613014542),(1132,130857723248683),(1135,102816082608270),(1136,11142297321521979711530),(1137,14832705692),(1138,9335147008512400974026),(1139,1441214007528063023),(1140,1080949679992873053),(1141,1292558934397468686),(1142,139104395796656),(1143,9335147003014909976732),(1145,1094477525801844870),(1146,11437526296992653131814),(1147,131947905556510),(1148,911224823001645758592762781710),(1149,36574175493949131160223792),(1150,126457864577158),(1151,1071984816164249742),(1152,14564352151),(1154,16241918016),(1155,1288059732078305294),(1156,1288077325875011598),(1157,139104396050640),(1158,1121523864993988761),(1159,1139547611231568050),(1160,292760366138703886),(1161,86319984803898),(1164,3514721),(1165,4169401060404111015983),(1166,436899746759057456),(1167,3481935),(1168,2951812344557387202574),(1171,16912957498),(1172,707150362641645626),(1173,1134987379708313724),(1175,23689961520),(1176,1445681871819423758),(1178,36574286156372784414244886),(1179,1445722008624758840),(1181,2398324453952576495638),(1182,1292563332980850710),(1183,1292563883072208918),(1184,16980418780),(1185,3449175),(1187,1094477526070411403),(1188,3383639),(1189,1445722007819452472),(1190,1657386792527921249),(1192,529896368500471543287483908110),(1193,9150548936445525671993),(1194,1117010367546597430),(1195,1139547611097038878),(1197,1139547611231617208),(1198,133606032556210),(1199,1589797059895279630),(1201,1071959527463968934),(1202,129755929600175),(1203,1139547611231699122),(1204,133606502359210),(1205,292760367212576782),(1206,3383631),(1208,74962293209726508034818248),(1209,1139547611231748312),(1210,2744607),(1213,13208413754460270542886),(1214,2398328957551734079502),(1216,36574175471422335386845231),(1217,85768349671451),(1219,1771099121151404851214),(1220,72846562326922064265871494),(1224,1896143544348737592),(1225,3481969),(1226,1071986465096032395),(1228,15973564589),(1230,139104932995265),(1231,1035927975893524519),(1233,2028448957264014187361744988487686),(1235,117570471175457090184601610),(1236,13872496542762679066649),(1237,292760367212609550),(1238,138550948733084),(1239,1121529912375042229),(1241,13208332681418425950255),(1242,130857051578507),(1244,130857051480203),(1247,1085492868750647441),(1248,1071959527463968910),(1249,139104597450972),(1250,864757652734271518),(1251,292764765796057110),(1252,130853629173902),(1254,1612416766616289350),(1255,7416487435123968778406),(1257,238046347968526),(1258,837769598330101899),(1259,1139547611231781084),(1261,3449191),(1262,999917328870465671),(1263,1026942225639629000),(1264,864793395117564060),(1265,1116998273120706712),(1266,292766414593712159),(1271,8486326530506415587462),(1274,1094477526070509718),(1275,1094477526070542490),(1277,1094477525197996179),(1278,1121529913046393045),(1279,1585333595798167632),(1280,436899747295928368),(1281,508966138500882524),(1282,1657386792527863856),(1284,1585320401323089945),(1285,1121530462063894697),(1286,136905573990569),(1287,8154384215269987958920),(1288,34156139369260889183813712),(1289,8412526040113757782171),(1290,3579078226246335963158),(1291,1094498968359362743),(1292,4464634540575601393744),(1293,134156727935186),(1294,139104597278893),(1295,170976138674190),(1296,2066283061724846407694),(1299,3579064714900986707990),(1301,157786428866640),(1302,3579064711049407315982),(1305,1099011914909311159),(1307,9335137991414588457104),(1308,193521630584924),(1311,130857723248844),(1312,15828445958451483123804),(1314,1139544311555645621),(1315,1121529911972389045),(1316,1288077325875011610),(1317,193522167455817),(1318,623996742240588306150480822446),(1319,614085362801592058547415859383),(1320,1121529911972421813),(1321,2515308503280075497729613917339700),(1325,29058670648),(1327,23689961528),(1329,8486331036855090659496),(1330,13208413754460270772294),(1331,824256049930616982),(1332,9187550532427432263849),(1333,1121523315305160857),(1335,1121529913046130869),(1336,1892574),(1337,508963939007823920),(1339,1080963972637270070),(1340,616567590035877197583085789335),(1341,500916249596007452038377671161135122415682),(1343,9298276039463033012434),(1344,12988012083499487592462),(1345,2066283061724846432270),(1346,8781442908838840983698),(1348,136904768422069),(1349,1139543212849643724),(1350,1612345848116297815),(1351,999917328870269063),(1352,1071986468854669517),(1354,931005870027791519697861410912),(1355,139104396050608),(1357,1139536064882999453),(1358,235852828254300),(1359,102816284008602),(1360,16912179230),(1361,1085498367919333575),(1364,1121529913046163637),(1365,133606502359242),(1366,1139544311555875029),(1367,1085498363825234059),(1368,1139544311555612853),(1370,6774547661008049902727911199399954),(1371,999917324843294791),(1372,139104395952245),(1374,544988887400325145),(1377,1071983720075436198),(1378,614091106047893552814687387817),(1383,102816485294234),(1384,70427603630808318149271692),(1385,133605831155925),(1386,8781442908838773792903),(1387,968374537145409671),(1388,8892402596458196713614),(1389,8781695141208057569449),(1391,508960090112999438),(1394,1288079523287638030),(1395,9187577558973266985127),(1398,8191327264457341853834),(1401,1135012671227568284),(1403,8966135548799832473746),(1405,1896081971361939512),(1406,1040432681274695830),(1407,4827778040735130712100415426609286),(1408,71939609680754869359984774),(1409,1116954837042126938),(1410,589329282504820461436558229638),(1413,8523422700980582056135),(1415,7674638245172531814415),(1416,9298276039463032750258),(1422,1139547611231699126),(1423,132506319167658),(1424,9664061455),(1425,16913006656),(1426,2064480),(1427,1504258906229702670),(1429,16107151472),(1430,16913399920),(1431,12617969311018801094687),(1432,12885925952),(1433,1035927976296177703),(1434,138550679658550),(1435,16912924726),(1436,16913317990),(1438,1121530463204548777),(1439,130857051725994),(1440,55012618834602977764950150),(1441,2064414),(1442,71939498793112749145948328),(1445,9298240007917234692266),(1446,76171477315281164759933111),(1447,1085464278964977830),(1448,102816283992218),(1449,8966189603542111928454),(1450,1094505566838505638),(1451,1035945574924869696),(1452,1094505566905884838),(1453,1071958427885191337),(1454,1860043827621675046),(1455,235851754471512),(1456,1139541562776576173),(1457,139103388950701),(1460,1116976276981891161),(1461,837755298839748666),(1463,73450730043779953600913542),(1464,68613661539609205741576364),(1466,1121502421899878560),(1467,127558852591782),(1469,1004399485672153223),(1472,132506319184045),(1473,14027415690),(1474,111225640025577860217970735),(1476,134705611301043),(1477,29058670640),(1478,436897547735801904),(1479,1982494),(1481,132506990543024),(1484,1523742),(1486,132506990739632),(1487,8228225256203448934566),(1488,138544975421470),(1489,133606166700233),(1492,1949925),(1493,7121276478999942758446),(1495,132507124932784),(1497,614091105974070521880817033383),(1498,75264635363083714307678358),(1500,8781713152855103619244),(1501,9003105614086855344295),(1502,9298240007917234651306),(1504,85772310077578),(1505,71939498851665591682850984),(1506,968375087236792473),(1507,73450729886136926427553966),(1508,124806650757288),(1509,8412557571359201657000),(1511,13872496542763753201720),(1512,111063225196653),(1513,123615100178952994481725446),(1514,6789226075724801294471),(1515,842270998262898835),(1516,1094477526137757831),(1517,68915671629080378624761991),(1520,1017916331868340363),(1523,69823878640316744065187990),(1524,12953542686),(1525,1121521114201645228),(1527,824254950418882710),(1528,1026919682631098536),(1531,8892199934474763706503),(1533,1616818657659502606),(1534,85765866643483),(1535,1288115259294605326),(1536,139104396001450),(1537,963870386016215063),(1538,1139547611231748280),(1542,6862891406993494630427),(1543,69518842685763405895426071),(1545,1089970077414260850),(1546,31131869213123432016953358),(1547,4169401060402902851606),(1548,1504242962169978911),(1549,11437373169657520111647),(1550,8781447412438468468878),(1551,6442835983),(1555,175929444278319),(1557,226503757848601),(1560,216198623187427350),(1561,157233317142550),(1562,2398328957001978265617),(1563,16711983320),(1564,1099011913835569335),(1565,1116988926331912283),(1566,175929981149209),(1567,91284893901607603404111910),(1568,7896017208799139078230),(1569,123315045737123898500644930),(1572,8892294512816187367510),(1573,1094498968627724434),(1574,64684652625860011387723862),(1575,16175055023),(1578,1121529912375124149),(1579,14906581562903059292198),(1580,1139543212379472041),(1581,1693488165703065656),(1582,963832448436281361),(1583,14362820694),(1587,1049465169229701263),(1589,292764214429433881),(1590,9335151500566752788566),(1593,4464621029226963206169),(1598,122406174417886809864421391),(1600,139104395854000),(1602,1292559484488859662),(1606,864793394580627612),(1607,1139544311891157173),(1609,23690944577),(1610,71939794157213253084258474),(1611,193528878473313),(1613,8892402629994106716329),(1614,1288079525166833695),(1615,175929981149239),(1617,13208332681419566800943),(1622,16913465464),(1623,68915671624575129729958038),(1624,76169411027718040785748122),(1627,1734183115005848895502),(1628,6308998163283954548750),(1632,1121529912039489715),(1633,136905372786861),(1634,2064626),(1636,1585333595798208599),(1637,131951059804241),(1641,391848905400533017),(1642,9187577548526832779416),(1643,100059182391311),(1644,6604722588596890099850),(1646,132506319282349),(1648,1288077325338140697),(1649,8781474434036165386382),(1651,1139547609419391129),(1656,136126905203972540194504757103782497804303),(1658,8892357563211104788625),(1664,508966138030858287),(1665,9187564045974891733137),(1667,508960090112925743),(1669,35737282363409),(1670,139104395591761),(1671,9150404794861318774800),(1676,16980418716),(1679,16911818767),(1680,134702188167317),(1681,227066062782478),(1683,1080949679992332315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0c14083811091 0x12b440780a5110a 0xa5442787a91086 0x15d43e486f11082) (w 0x1fe40b582bd0992 0x1f24009806900ae 0xaf442084c90aea 0x15c03487f902d6)) (q (w 0x1b1c1708a5a80d3 0x11d424884d50e7a 0x200a052c7fb095a 0x12b412e816b8762) (w 0x15c03487fb0ffe 0x21f4156829a8503 0x132c21e821f0886 0x1a447188ef0502))) (q (q (w 0x201c3ed87f305c6 0x1434501428180ae 0x1a342a588af1006 0x2a6c2568511071e) (w 0xbc603480570ffe 0x1fcc171855302d5 0x1fec25688070fb6 0xaac001438180ae)) (q (w 0x135420384330e3e 0xd8433e891909ae 0xaae3fd88ed049a 0xa0454d838102d6) (w 0x1a425687f305c6 0x1fec40387db0ffe 0x1acc2dc416b80ae 0x200c20287790503)))) (q (q (q (w 0x16cc265807504ba 0x1fec3fc87ff0d4a 0x1a4477875b11c6 0x2e4157438180ae) (w 0x23bc47187ff04ba 0xabe02b816b00d2 0x3e4445860718ad 0x1aec043808d02a2)) (q (w 0x28e42dc86fb14e6 0xabc40184050a1e 0xe042fc8779027a 0x12b43ad88ef1002) (w 0x1fe43cd80690b12 0x1fec40387db0fea 0x12a440d408780ae 0xd2c04342af8e02))) (q (q (w 0x19f2043c06902d6 0xd74116816b9482 0x224c16c82b306a2 0x12b447180a512b6) (w 0x2963f985a90ff6 0x282c5e482b312b5 0x131c54d834f0d52 0x16a43ed87ff014a)) (q (w 0x57a052c287163a 0x17f4322814501ba 0x220c0df86e10dc6 0x29cc21284f7044a) (w 0x7841888c050a1a 0x142431b888b00de 0x1cf41e786c70d76 0x11d424886a909a6))))) (q (q (q (q (w 0x12b4471875b1126 0x1fe43cd87ff0bce 0x136c2d487f50ffa 0x267440184051002) (w 0xa1c052834b0ff6 0x15c3ed8087163a 0x24fc619406f80d2 0x2963158678810f)) (q (w 0x268a06ec0f31429 0x23c04480bd08fa 0x23d4161851309aa 0x56c30c8919047e) (w 0x19dc33c867d1162 0x22617181bd06c2 0x1862047c8ef00d1 0x21a0a2c6790a1e))) (q (q (w 0x19e41ae415f81e6 0x9c0148a0e837f 0x171a013c4710732 0x2f4013847509ba) (w 0x18340a182c301da 0x94c12781bf114a 0x6f4044824d0166 0x20a4437885505c6)) (q (w 0x12b443c885f0f62 0x6f430c4027879e 0x214c44b86790053 0x226171891b11ce) (w 0x22442c814d0f1d 0x238c02b84ad004e 0x50e28784fe804f 0x1fbc3f287eb0fda)))) (q (q (q (w 0x1d41bf825d004e 0x12b435285b30996 0x9e471808f00d2 0x25941cd8aaf0799) (w 0x2b20a6c55512e2 0x7f41e6805d00c6 0xc54b85450316 0x53467a80530656)) (q (w 0xe6c19d833f043e 0x155412e89710996 0x1a468c85f911c6 0x237c271846e80bb) (w 0x23d416081b901da 0xb8c1ae867702b6 0x91c1358052829b 0x206c03e872f04ca))) (q (q (w 0x2164202813d0b72 0x21343b688790f1e 0x110c1428291029a 0x15d4265843d043e) (w 0x238c03484ad042a 0x3743a440538bf2 0x1da442a878b113a 0x246c42c40dd9092)) (q (w 0xc46680dd0112 0x14e256805300ea 0x1f4048824d0f7d 0x101428785b914e6) (w 0x1f943f587ed0eee 0x14c3f187ef0eb2 0x12b401385f900ba 0x1b8a013c08f00de)))))) (q (q (q (q (q (w 0x25340db88830d0a 0x944445899309ee 0x28e453986bb0d82 0x9740de88190a1e) (w 0x16cc2658075079e 0x179c2c484ad0d4a 0x205c40a88e300d2 0x1f0a029c811103a)) (q (w 0x93403e80911382 0x143c2028a730b72 0x17e402e877b1032 0x1d7440784ad00a6) (w 0x1f74408881d102e 0x9e047806f004e 0x9a029c1bd02bd 0xcdc034806f0682))) (q (q (w 0x1502013c06900de 0x2ab426583df07d2 0x2260f9873880bb 0x206206ecbc90d79) (w 0x2cc16f8a0114e6 0x6f44b5414d88ea 0x2cc3f2881110a6 0x159c2938580837f)) (q (w 0x1434568814c844b 0x1d743db877a829b 0x135450086c7101e 0x2dc0598b21037e) (w 0x2240a68c0503f2 0x11d4248818b044a 0xf941f58bc9141a 0x132c2fa833b067e)))) (q (q (q (w 0x16cc03a88e30d4a 0x23c2d4806f095a 0x2260348027163a 0x2834047c459121d) (w 0xf7c2a284410656 0x132c2fa833b067e 0x1462059c5f90b52 0x10f42218a51141a)) (q (w 0x2c7427580890166 0x1a401385a900de 0xd04034806f066e 0x200a013c06900de) (w 0x1a94265825d0286 0x1fec47188ef1002 0x1a425685b300ea 0x15c3f988070ffe))) (q (q (w 0xbcc287864680df 0x11d405c873d1006 0xb3c400857d0686 0x131c54d87fb05e2) (w 0x9c03484ad00de 0x15c40387f30ffe 0xfec140807480df 0x1ffc2aa89710c06)) (q (w 0x2d72044c75b0ef2 0x16e435d8a7302a2 0x200c2028a390a1e 0x200440d871f0112) (w 0x238c477813d09b6 0x1a4256875b00ba 0x1de42fc88070ff2 0x22602b806f0ff6))))) (q (q (q (q (w 0x200c219850d0849 0x1a3438188af0a96 0x1fec013838f0a22 0x165c23740b380ae) (w 0xbcc39e8109178a 0x2e45518a3f05b2 0x1a425685550556 0x17e440387ff004e)) (q (w 0xa5c66c40b980ae 0x13dc0dc82d70492 0x1c6c51f86eb09b6 0x95c4a680750a96) (w 0x1c7c4458993049a 0xabc35d86c114e6 0x2e44018a390a1e 0x131c54d80b31002))) (q (q (w 0x17e43fd87790112 0x1fe440387f300de 0x1a402b84ad0ffe 0x223c613406f804e) (w 0x2ce04889108113 0x21543c180b984ae 0x3b408680651022 0x4fe03a849b027e)) (q (w 0x2f14181800d0e4d 0x15d409f810902ba 0x238c47784cb06fe 0x154c19f82bd052a) (w 0xd04013806f00d2 0x1c9a09fc06900de 0x110437589f50392 0x15d42a2833b0432)))) (q (q (q (w 0x23bc26583e907be 0xcfc15e8d1900ba 0xd042fc8069004e 0x1be034806f027e) (w 0x162c5d98b7102c1 0x58209fc55504de 0x13dc16c824d0372 0x101428788b90af6)) (q (w 0x136c400813f1006 0x222c2fc805d11de 0x135436089930d76 0x1d417f873d0866) (w 0x1ffc1ac8807002a 0x1bc034868b0ff6 0xd2c2568057004e 0x1bc19b806f00d2))) (q (q (w 0x1acc211406f80d2 0x159c37e8545049a 0x95c25c413f87be 0x17d409f88031126) (w 0x238c47786a50996 0x1fcc2d484ad0ff6 0x1bc2d9807500ae 0x26bc3ce413f80d2)) (q (w 0xd3c54d86a91416 0x50e3ff85a9098e 0x1c6c3ab86eb05d9 0x1bc01382711902) (w 0x1a42aa85f900ba 0x1c45f5806a829b 0x1d435985b907f6 0x1ffc2aa8d03029a))))))) (q (q (q (q (q (q (w 0x17e402e875b0ff2 0x1bc0a188ef0ff6 0x15c3bc8069004e 0x2664523835080bb) (w 0x17444989df08b2 0x1de409e881b0e3e 0x17e43fd88e311de 0x1fe40a1875b027e)) (q (w 0x9c02b84ad0ffe 0x176034806f0b52 0x2fac4ad890105a5 0x36c14a8c39067e) (w 0x1c6c375406b8b52 0x1e745da8269100a 0x4c1a2834900ea 0x1b5435487fb07d2))) (q (q (w 0x1ffc02e8301133a 0x9c03785a900d6 0x1b6a013c05700d2 0x4643bb4057915a) (w 0x6f404d405d9806 0x1ae2d58a0c80d3 0x91a037c02b03b9 0x3032038cb4f18ce)) (q (w 0x20da04dc179113e 0x36e3bf87e1182a 0x215a08cc1b9130d 0x120c20a413f880a) (w 0x7cc2f7414388fe 0x54604883f6829b 0x5761fe84b109ad 0x21da050c40f0141)))) (q (q (q (w 0x25d446141bf880a 0x9762b789c8844b 0x5f2137c56b15b1 0x29408a4281990a) (w 0x14430440a591ce 0x8fc11e80bb003e 0x22344588c3302f6 0x184c039401f8122)) (q (w 0x146c47340738cfe 0x223433b835e8177 0x45612b809102f6 0x10e4154840b14a5) (w 0x136426a85150bd2 0x229448c85c90b8e 0x239c05286790cfa 0x1a9a052c25705e6))) (q (q (w 0x31642704297880a 0xcfc51f8c130553 0x155464084110676 0x95c39688770ace) (w 0x94662824d04aa 0xaf61a0876a8557 0xfec16fc4d7096a 0xbc624284d485db)) (q (w 0x9f413b833b1825 0xf32176c2ed1902 0x183460d42ff87c6 0x252422943018c7a) (w 0xa4c5eb437f883a 0xec6270862c8703 0xb4c0e782930331 0x1b5c532429385aa))))) (q (q (q (q (w 0xf3e2b8850a877f 0x20421f2c30505a5 0x3cc3e64015802a 0x149c59e858687d3) (w 0x4f403d43eb8bf2 0xacc2eb407b829e 0x2da208c5b70817 0x192205bc22d0462)) (q (w 0x2bfa20acc5f0676 0x2fc2211c011001a 0x175c1598a0d0452 0xc541868bf08873) (w 0xf5e1eb87c0887b 0x1b0a223cb5712a1 0x204223fc3f512ea 0x26c3fc448386ba))) (q (q (w 0x260c635409b82de 0x5be40887e50e8a 0x12e6241835d0291 0x131e2a083dd147d) (w 0x132604289a702f1 0x133618281c302c1 0x1672269c5f90e15 0x20c2271c2b9055a)) (q (w 0x177441f44e789ae 0x14461a084ff905e 0x20ba289c4b309a9 0x144462f45158bba) (w 0x146e451817a8a33 0x161a2a3c61502f9 0x2a222afc51d0ad2 0x11d434d45698566)))) (q (q (q (w 0x16a420a897307d6 0xccc3244575867e 0xc24c457d8662 0x14843698a688b17) (w 0x2aa22e9c5f90b6f 0x16a2f4cc5f09be 0x29c42e986490466 0x226a02dc5e909be)) (q (w 0x174e12b88e70122 0x2a0c2f4c0030e81 0xcdc26f8b11050a 0x29c432587c70122) (w 0x17405245fd89be 0x20c400184030e82 0x1f1c41e88211066 0x1f843bf85fd101a))) (q (q (w 0x317c538805b0b12 0x29417485e8814b 0x29c402d883d0fc2 0x71c027843080b7) (w 0x8544b482330c92 0x137c2b6864b00b6 0x3174307404f98be 0x203441e89530a1e)) (q (w 0x91202dc80d04be 0x13fa037c24700de 0x1922052cc5f0676 0x14441ab45e9845a) (w 0x9a40fb805b180a 0x1c8c2f481ab16b6 0x17e441b80a51882 0x16e62f804f042a)))))) (q (q (q (q (q (w 0x20f4052c14506b9 0xcdc239880d12a6 0x15cc3f08515107e 0x9140f681b9106e) (w 0x317c10a805b00de 0x1e8202dc04f0bf2 0x116c3e3414584ae 0x9e613c857c88b7)) (q (w 0x30fc15f81a10515 0x239c33b88b102b6 0x1b944ad41a184ae 0x9e613c83688a23) (w 0x181c32a86670341 0x5ec09c89a68343 0x20843d2877f01b6 0x95c4b545158fc2))) (q (q (w 0x1f1c3f081bd101a 0x20fc26088948bd3 0x1dfc3b08741066e 0x9e44188185030e) (w 0x1f1c3f08c5f0bd2 0xeac01c418588b6 0x103c050866103d2 0x96411f865f0c46)) (q (w 0x184428a86171062 0x3ec0de823f0cbe 0x96422d80db01e6 0x13cc3e381850e46) (w 0x203201cc77f0fc2 0xe43b0833512d6 0x614391825918be 0x116c3e387e1037a)))) (q (q (q (w 0x20dc027820c8073 0x20fa06dc0390143 0x36e62f80db066e 0x1d0402e82e10c5d) (w 0x29c441b41858fc2 0xc0c240398072 0x95c01c877f0f8e 0xe63e380db101a)) (q (w 0xf6206dc40f09ad 0x3ec0288bd30d32 0x25f40bd823d15ca 0x223412b88210f4a) (w 0x264c33b896d1162 0x239c33e89190cf6 0x1f843b088310122 0x1dfc3e3803905b2))) (q (q (w 0xcdc40641858a32 0x31320c2cc5f030a 0x13c31841e98612 0x1f840de8185106e) (w 0x174161420d8f8e 0x13dc25285c484f3 0x19b40ad86d70dfe 0x13c41b850f04f2)) (q (w 0x1e9441986310bb6 0x61441f82d90fc2 0x20f40f0833303d2 0x317c2be836516ea) (w 0x23ea13cc03906c6 0x153c41b850f072e 0x18c413c804f04a2 0x61441f82d90f8e))))) (q (q (q (q (w 0x2dd441e833303d2 0xd8c62f857d06ca 0x6f4050404f8072 0x20fc3e387e1009e) (w 0x6c0d0404f830a 0xafc161804d017a 0x56c10687970476 0x239c33b85db1162)) (q (w 0x20fc027880d04ae 0x1f1c01c82d9030a 0xc843f088210f4a 0x16c2d9401b98be) (w 0x20ba00dc01b1076 0x126200dc01b0bc2 0x143445540398886 0x1362c28581049a))) (q (q (w 0x317a027c9910cf1 0x1d5c1f5405b866e 0x297c2ba40a1941a 0x313c60282d91062) (w 0x2f4a0c2c80d0a4e 0x6860bd817d01f6 0x139a0f4c01b18d9 0x12b42fa858507f6)) (q (w 0xd7433e891903d2 0x20341ed818512a6 0xcec624856b00b6 0x61600d883918be) (w 0x254c2c1804f06b9 0x16842d485f3107a 0xcec3248c49030a 0x6c41c8c5f0ad6)))) (q (q (q (w 0x13e02d880d07b6 0x95426b89a90031 0x1c8c41880831496 0x25b445286211232) (w 0x19ec33e83fb137e 0x1d8402686770cf2 0x20cc1a085f306ba 0x662d088351042)) (q (w 0x62026c9bf0b0d 0x16a42d7883d12a6 0xf6c00d88390fc2 0x1f1c02d880d18be) (w 0x1d0200cc1e1009e 0x20e4188003157a 0x135c3d983fb1589 0x12b42fa88310106))) (q (q (w 0x24644e185bf106a 0x6c41c835d0cfa 0x20c2041c05b101a 0x20f429385fb0aea) (w 0xd7433e89190106 0x20e41ed805b101a 0x3012041cc5f0036 0x20c16c89530a4e)) (q (w 0x6c41c86490032 0x66027805b07b6 0x159c00c81ad0829 0x317c19f801b1072) (w 0x1a3c332401989fe 0x13dc05e828b036e 0x16940de82bf0586 0x229430689db0b8a)))))))) (q (q (q (q (q (q (q (w 0x13e040847e8037 0x2ad202dc1f3044d 0x2fc22883730842 0x1aec2f2896d1292) (w 0x5a041c38909b2 0xacc16940bd89be 0x21845e581e7017f 0x1f412e41858386)) (q (w 0xd7433b888d02f6 0xcb43c582d305b2 0x6141998819026a 0x7a44fb862883d3) (w 0x7440c282330452 0x54c0aa86dc830b 0x2bf42708be083d3 0x79a106c18513ea))) (q (q (w 0xacc1228b5b045a 0x61412ec56f04a3 0x836149820d0426 0x854106818504a1) (w 0xc0c0f341858ade 0x5340f3420d85f2 0x82412e414d8566 0xb440c282cb029a)) (q (w 0x2064448835e829b 0x2a14211824d0662 0x4d43c588611392 0x73c36e805f0ade) (w 0x3b4197814d0386 0x1e2a0a6c1850702 0x93413188191222 0x15bc125824500fa)))) (q (q (q (w 0x21840a6828d059a 0x8540c2838101da 0x42c08686dc829b 0x79e2b78246830b) (w 0x82640382e30fe5 0x53e424814f1005 0x84e0d5856302cd 0x2f0a11dc2570475)) (q (w 0xc944e342518bf2 0x97607982e11182 0x242a131c25713c9 0x187a13ccc8103ee) (w 0xddc1a1428b8122 0xa4e21986b6851b 0xc2660985e10471 0xcb62f087bb1501))) (q (q (w 0xd0e12b892f1471 0x1a8c36382ed0659 0x178401282ab1716 0x2412176ccc50122) (w 0x94176832d866e 0x12a446142ed998a 0x1aec46a896d02f6 0xbb443b8a390d8e)) (q (w 0x25f2176c0910bc2 0x2f421b2c2e101e6 0x237a1b9c5790786 0x8542b7824703d6) (w 0x7c454b81be872f 0xcfc3b584410b72 0x219466282450682 0x8542b788571096))))) (q (q (q (q (w 0x16e415e41bf804a 0x9ac43b872d081e 0x212c6628c1304da 0x6fc19f802510ae) (w 0x331419d8025198a 0xcec66241bf804a 0xcfc21142bd804a 0x6fc03e8397057a)) (q (w 0x942b78865198a 0x12d448e41bf8f1a 0xd0413c876b07f6 0x3314012833f1826) (w 0x1d415588571096 0x4fc43b42bd837e 0x33141d482bc827f 0x1b1c16f413f827e))) (q (q (w 0x215c4258cc5004a 0x1d41558b8b027e 0x3314012832d037e 0x215c176884a827f) (w 0x1e3409f8075095a 0xcec184413f837e 0x33141368267037f 0x10c41d84267804a)) (q (w 0xe5c10a826b0126 0x13844dc862c8557 0xe5c10a856f0862 0x331419d833f0612) (w 0xdcc1fa42bd804a 0x19ec4b689930812 0x99c1af88490cee 0xaac39282bd049a)))) (q (q (q (w 0xcfc184839700fa 0x178419b89050676 0x99e0128cc5027e 0x9419d833f0611) (w 0x2a5c42442ab998a 0x81c1108b84857b 0x181c32786550382 0x22c40bd823d00a2)) (q (w 0x1bd407880ef111a 0x1e5c039897d0cee 0x2a5c424825711ce 0xc140f981fb109a) (w 0xb643d4882303c2 0xb8454140738576 0x4bc051812c8383 0xde10080368147))) (q (q (w 0x2e0a16fc3ff0791 0x2240bd406380c6 0x95c38c81350113 0x15542bc884885db) (w 0xfd41e187d90a96 0xcb609f85e1198a 0x95c42482a91801 0xbe411c42a9849a)) (q (w 0xcdc01243738606 0x3cc36243ab998a 0xf0c03f83f48763 0x9e43ec872507f6) (w 0x1784662855510d2 0x2e3c1338075027e 0x212416f8c1887b7 0xcb45bb83db070a)))))) (q (q (q (q (q (w 0x6f41008051108e 0x25ac4d5817b0d32 0x1ea44118091003e 0x1f8c5c7826700ea) (w 0xaac0f581f70676 0x264c33b896d111a 0x94662835f0cf6 0x2414126813f0bc2)) (q (w 0x2fec651401f8756 0xb142c781bd0122 0xc54486882f0082 0x95c0a282750556) (w 0x24145c78a971092 0x1d40de801f0756 0x4fc2f087e304ce 0xb841614145998a))) (q (q (w 0x274c36d42df81e6 0x6f4162858f09ee 0x12440018470865b 0xcb4076804107b7) (w 0x143416f82750122 0xeac4828b8f028a 0x1f8c1338075037a 0x9d20a2c13f0bc2)) (q (w 0x3b402080f307b6 0x17843f18b8f04ce 0x30cc03a4041827e 0x18445c7826705bf) (w 0x1040a2832d8cde 0x6f419682c28083 0x2414171826700ea 0x4fc2f087e30756)))) (q (q (q (w 0x1fc498831c828b 0x143c15e407f84aa 0x159c0b642558a1a 0x11f41ea8cf082db) (w 0x1bbc3cb860f0902 0x5b442482571302 0x1ea441188431082 0x6f4171807f0e4a)) (q (w 0x104426814504aa 0x1d466284f309c2 0xeac4828b8f04ce 0x7c09f85e10fc6) (w 0x1e9c5e984c88083 0x12ec0d084bf0116 0xd041d3888d0ec6 0x210c473860f0cee))) (q (q (w 0x10d412b87a91046 0x213453581be80ff 0x1fc17082e304ea 0x1d46628025067e) (w 0xeac4828b8f04ce 0x1fe23a813f0bc2 0x135c363867f184d 0x1d4482884700fe)) (q (w 0x4fc2f083ab04ce 0x241412b8405171a 0x10413380750756 0x210409f85e10fc6) (w 0xaaa03fc13f0bc2 0x211c03f884918b2 0x4fc2f08cc50082 0x13842634041803e))))) (q (q (q (q (w 0x155464082ab18b2 0x7e00f8cc50ace 0x1a8c0a884051081 0x1041c28b8f1716) (w 0x1d400f884904ae 0x17841d5890504ce 0x24414b401f827e 0x154c42388490712)) (q (w 0x162c420882f14e2 0x11d42498491092a 0x99c03a813f0bc2 0x1bd42bd4041971e) (w 0x95c202807f9716 0xc2a98849028b 0x1d409f85e11082 0x14341d5890504ce))) (q (q (w 0x7c18380410bb2 0x54600187b28083 0x5420b6c26709c2 0xcac5ea415184ce) (w 0x414012801f0556 0x99c4208003059e 0x7c020833f06e6 0x5b4600813f0bc2)) (q (w 0x4160a88025198a 0x29c4423850f0289 0x10442688410006 0x4fc2f081051092) (w 0x99c03a83ab120a 0x1d8c09c80888083 0x2102082c0910682 0x414304869907b2)))) (q (q (q (w 0x1bd436386a3198a 0x3bc07888231716 0x241412b80911222 0x1ea413380750756) (w 0x10413a8b8f004a 0xc22077c13f0bc2 0x13641fd833f04f2 0x9d4662802508f2)) (q (w 0x178407788490082 0xcfc11c40f1827e 0x3c4420410584f2 0x4fc2f080250676) (w 0x5f444686bb198a 0x24403a40f1971e 0x5165c782670273 0x244410c82a90819))) (q (q (w 0x20bc086810b0f56 0x1d442280ed01e2 0x2e3c012801f04ce 0x4fc2f083ab120a) (w 0x2f9a078c145198a 0x138419f8caf00e6 0xc8419d8105098e 0x7c1338075108a)) (q (w 0x2e3c0208275004a 0x15542b383ab120a 0x4fc2f080ef1092 0x7e0788145198a) (w 0xb9a012c25f06bd 0x10943c140418eae 0x17e41f384c680e7 0x149c66e800c81df))))))) (q (q (q (q (q (q (w 0x41614a801e81e3 0x1e2a09fc4690a15 0x95c40f407380e6 0x2e843c1414590f6) (w 0x30cc4ba8c1882a3 0x686048878882db 0x58e665816310a9 0x6fe2fc8219076d)) (q (w 0x1a4212ac2150c49 0x32da133c3310386 0x1a0a13ac2010122 0xb441998267066e) (w 0x28cc3134267820a 0x6bc19981b509d6 0xa5e278833710da 0xd8c128426784ce))) (q (q (w 0x4c5d5425185fa 0xccc17e82f70f5a 0x4e133829704a2 0x582072c77301c9) (w 0x94613481c305fa 0x17e45a283630d21 0xd2c1a282511a32 0x94600981370692)) (q (w 0x21d2133c8b90e79 0x1ba214bc8010bbe 0x1fea009c01304a2 0x15c413242518bca) (w 0x24404080750e3a 0x1f41cb426580fa 0x7b41598bf08553 0x11e407b84548557)))) (q (q (q (w 0xae015874a857b 0x8a41558bc912b9 0xacc0f6829513ee 0xb9e69186768557) (w 0xb9e173835d1645 0xbde1c080cf0d99 0xa5416982ab05ad 0x15bc28187268557)) (q (w 0xbdc16b82ab01a2 0xad2068c2950016 0x239a15ac31f0a7a 0x24417642f79152) (w 0xc2608282d085fb 0x106a18ec1c9060a 0x2824241431f89de 0xd8e2d48598865b))) (q (q (w 0x3921b9c56d16b1 0x2c33940e5804e 0xf562b88ada8757 0x10212ac23304a9) (w 0x1dd42974041975e 0xe4e188839287b3 0x21f2038c56b00e1 0xde402140d581aa)) (q (w 0x79e10a81e68087 0xa321edc5bf059d 0x159c545428d86f6 0xfae61b843887cf) (w 0x2f22021c4130085 0x5f21ffc33f0676 0x27143bb4225844a 0x4e009868a8813))))) (q (q (q (q (w 0x13bc43280270bed 0x3b408c440d89e2 0x4208cc2d305a2 0x462fc806d1752) (w 0x298c1148b89163d 0x162a036ccc30356 0x103e2cc8ad308b2 0x13f436c86a107e9)) (q (w 0x317c14b83b309ea 0x15141e188d10912 0x1d41fd840f09b6 0x143411481b30bf6) (w 0x38c119822d0b0a 0x175c66181ab0362 0x3c2036c52500da 0xc2420f81db09c2))) (q (q (w 0x6ac0d981b100da 0x8b45ce85671986 0x159c020406d8466 0xcfc071895b13ae) (w 0x8b40d581b100da 0x3252036c2331986 0x15ac2c282290366 0xfca071c233045a)) (q (w 0x10ec1cd859d0126 0x160c2e5858501c6 0x73c119822d0ad6 0x1b4114826f169e) (w 0x26fc04b4093845a 0x231c0e785d70b56 0x9bc5a781b30126 0x1b42b585850452)))) (q (q (q (w 0x1b4314822d0466 0x1b611982291986 0x11c0c5834f026d 0xdf41bc81ab082e) (w 0x2e0c00480631726 0x8c42b385451726 0x8b4009806d060e 0x3372023c2290466)) (q (w 0x19c02389f709c2 0x8a42b385451706 0x8cc1168b931986 0x1e0c178878e808f) (w 0x275c2b1895680db 0x1e0c51c806d0f16 0x1dec2558c0480db 0x1de44a683370a1a))) (q (q (w 0x8cc4ab85e50f16 0x1b1c33f89d70a96 0x14ea049c6c11326 0x1e2c3c780730a1e) (w 0x1dec009877680e7 0x17dc2d08c3d1352 0x152c2aa807281c7 0x24c3c7848501c6)) (q (w 0x1b1c35f867f114a 0x1e0c3a884b500da 0x1e040138aa10f02 0x26e41cb406d8e6a) (w 0x8bc15681e280e7 0x85c4dc89691682 0xf3c0ce81d1038e 0x10ac231859b03a6)))))) (q (q (q (q (q (w 0x17e45d48a1b09be 0x1ce039862c8127 0x2e04008851d07a9 0x2f44ea8b1081c7) (w 0x17fc105825516c6 0x3c626f80e30022 0x8be2c1853916b5 0x28fa118c1bf0c59)) (q (w 0x10bc2c042558aca 0xf842ab84c70b0a 0x198c13f826084df 0x2bdc19082070ca2) (w 0x87405e800f0092 0x184c120823f0402 0x2441fb86a30cfe 0x157c1fd8417013a))) (q (q (w 0x22bc0dc81eb070a 0x78428e80c306e6 0x156400180750022 0x27f41bc857301c6) (w 0x17e41be8a3f0852 0x6fc09b409d8062 0x27422683cd0187 0x5a04ec37d155a)) (q (w 0x2ab42b2822b0186 0x30e2fc837d147e 0x4da071c02d08dd 0x1e8c556822b852a) (w 0x2445108b3684c3 0x1d0c07987e284ff 0x1d3c07987f0852f 0x11ba178c2970bba)))) (q (q (q (w 0x5c0048399021e 0x2bdc03980030656 0x30c2ac801104c2 0x17e451f809d01aa) (w 0x1e8c569837d06f2 0xbcc403409d8852 0x24c58040c38e7a 0x17e453f85bd08c6)) (q (w 0xf12049c295013a 0x9861c180d58bf2 0x441c180731609 0x2742fc8b6101aa) (w 0x24e049829509da 0x3562cc85cb08dd 0x17e404986b504c1 0x10c2049c4ed013a))) (q (q (w 0x30ca130c3d503ee 0x6e40798285127a 0x2f21d9c5f90a16 0x18fc32e82410402) (w 0x2b9419e8758878b 0xecc3f18265078a 0x17e428581b9052a 0xcf4572873284cb)) (q (w 0x9943a18091078a 0x13b40e681e30012 0x17e41ca850b0372 0x24c0e9800300ea) (w 0x83c05e40938062 0x1fa45a885f9136a 0x118c282850b03e2 0x13b42fc80930b3e))))) (q (q (q (q (w 0xe0c11484d28127 0x7c43f4809d0d6a 0x118c28584ed0a0a 0xa720e9c5f90b3e) (w 0x74c58880f10aba 0x141428581f10fd2 0x13b42fc859f08c6 0x157409b40f18126)) (q (w 0xb1c431821112d2 0x13b40e581e303aa 0x118c215829b0a16 0x74e2fc809301e2) (w 0x142c2e6846905a9 0x1762108c5f90a0e 0x1412132c45f0a02 0xb34163826501aa))) (q (q (w 0x3562cc85f90422 0x49c0e5813f05a9 0x3542de80c903c6 0x3c4276809d0bf2) (w 0x2b7a064c1d30b32 0x213206ac8030866 0x17941b38a8305d2 0x3543fd41278262)) (q (w 0x23fc1e1807d024e 0xc428e8bb91556 0x78c0fe812f04e6 0xc628385a9050a) (w 0xc40d5826f0a61 0xc656183830b52 0x7ec0f183490631 0x141c285845f0062)))) (q (q (q (w 0x31c276809d0bf2 0x24c0648af7019a 0x74c2cc85a901e2 0x71c10d80bc8063) (w 0x2d8c0eb40bd8356 0x13b401880bd03c6 0x32457b800f0016 0x4dc078809303a6)) (q (w 0x8cc51f40318126 0x17e40d5852d06ee 0x1d8c2ee876e8127 0x260c09e83d2817b) (w 0x177451c885a818f 0x197435d8241133e 0x31c0bd863f111a 0xd403e82f5017a))) (q (q (w 0x11942158463034e 0xd540df832b0b3e 0x1d400184b700da 0x2ef410085cb0c82) (w 0x440fb81fd0bf2 0xc40a085cd0126 0x25b44c988f8817b 0x17e451c86bb0d82)) (q (w 0x28fa063cb2505ea 0x2c840588077013e 0x964490407780fa 0x51204fcccb018a) (w 0x89449082970966 0x27e202809f0c72 0x9040bd84a1133d 0x253437a861311aa))))))))) (q (q (q (q (q (q (q (q (w 0x27c1e185410a96 0x1dc17a80c702a2 0x7f40fb80bd164a 0x2ef407780110402) (w 0x17e400180750126 0x5042e6850d0062 0x44105806e80ef 0x1d4c07440938bf2)) (q (w 0x8c409b40b19a42 0x150203bc077017b 0x3162fc83ed07c6 0x16e2fc805b1695) (w 0x203a063c40510cd 0x12dc2e9809f093e 0x27e5968b2502a2 0x2cb404f891b1645))) (q (q (w 0x16c1888b0f164a 0x3bc5d482d903f2 0x9540628bbd0402 0x86a02dc5f90356) (w 0x11642cf832b13aa 0x6ac5de805b0bb2 0x2f403a80030bf2 0x44107813680b7)) (q (w 0x1dc02d8011167e 0x190c00b405b8bf2 0x16f415281bf0462 0x16e04e805b1622) (w 0x2934107831d17e1 0xa5451980170336 0x4dc2fc8ba9037e 0x16c3aa8031013a)))) (q (q (q (w 0x2ffc2c6817a80b7 0x16e05e805a80ef 0x28cc0cd831d0b79 0x190c2cf409f8eaa) (w 0x231404c803508ca 0xf41c885d90086 0x27c01883830d52 0x149c04e80170436)) (q (w 0x9bc51f85590022 0x2f602d85f91752 0x1cdc0de809104b5 0x3163cc86cb0d92) (w 0x32621582990b3d 0x1b1c01a86130b75 0x10c24580991642 0xe4422c8465164a))) (q (q (w 0x2f41c18a7f007a 0x80404f80c9018a 0xc404e80170436 0x9bc51f85590022) (w 0x1d400185f91752 0x86409b401780b6 0x251c09b4035802e 0xf600b85f9136a)) (q (w 0x25b44c186bb09f1 0xcd41fa8669052e 0x2d0c142829b04fe 0xb645908b110636) (w 0x1b45fe86688133 0x63c1978173124e 0x7fc04c83931982 0x1141fd857f0772))))) (q (q (q (q (w 0x116423180431642 0x39c4da8075004e 0xe0c2948003001e 0x28fc2ac8011013a) (w 0xf0c02d8ba904de 0x77c2fc80350a92 0x5c0048031007a 0x11bc0f98988806b)) (q (w 0xd453f86a90bb2 0xe0c294803d021e 0xc00b8009001e 0x15640088031013a) (w 0x17e45d4826f147e 0x1cc09b401780b6 0x28fc2ac8011002e 0x17e402d8ba904de))) (q (q (w 0xd60f58a66802f 0x3e005800f012d 0x3a01ec2a10345 0x9b41238071009a) (w 0xc0848bee8087 0x13622c8282808b 0x259c4eb823303c5 0x266232834680b7)) (q (w 0x215442c88971529 0x21340ae86b0813f 0x13942e083a71056 0x316204878e817b) (w 0x21e2066c2090fb5 0x3563f6881905c6 0x1e043928bfd009d 0x17cc2a083c30bca)))) (q (q (q (w 0x2d8c00881251996 0x22d2027c5f90006 0x1794073c29716d2 0x3be03680c717fa) (w 0x13e00b82a5009e 0x11d421981870259 0x10141578a190e3e 0x20044018b6b0a1e)) (q (w 0x2c402787790ff2 0xa942d08099013a 0xd2c02788070062 0x2a74382404f802e) (w 0x1fe44018b6b09d2 0xc3c5b180108133 0x3bc04c40b18006 0x1bb445c86ce8133))) (q (q (w 0x2c443380c70262 0xc400b804f05b2 0x2c661d884c809f 0x1c1c33f835d0405) (w 0x3be5e7884c818f 0x211a078c6ed0bca 0x3c427440ef81de 0xd9a078c867018e)) (q (w 0x33435c820305c6 0x13c15285a101e2 0xf9a027c0ab0062 0x2da434f40f184de) (w 0x31c2e441279092 0x1fcc06184330a1e 0x4c09385e51006 0x49e17988b8818f)))))) (q (q (q (q (q (w 0x31e05580c70dd9 0x1b3a096c7b91939 0x15740088045018e 0x17e40788a3f0a96) (w 0x1654071811e818f 0x11456b810d0936 0x8a41e58011034a 0x156c2fb8541053a)) (q (w 0x1d54063837707c2 0xc404e8027009e 0x5c2c4840d01e2 0x13402d404f8bf2) (w 0x9c0278363163a 0x1362c48017081a 0xd8c02d84591419 0x5c20680270b52))) (q (q (w 0xec43a6404f8b12 0x16e3f78879103a 0x1f7439f87951505 0x19dc0ad81f4813b) (w 0x16c04e835d1a02 0x1d41eb806d02de 0x17e407880730006 0x166c1428589081a)) (q (w 0x152c018804f1466 0x9c19b83410bee 0x2a12018c017009a 0xcbc0ab805f183a) (w 0x134039800280b7 0x174c474409d8bf2 0xd7433e891908c2 0x1ec2028668818f)))) (q (q (q (w 0x31c40787951032 0x5bc07885410786 0x23641eb85e70be6 0x1b403980750be6) (w 0x5c20685f9066e 0x13e027804d0b12 0x207439f8c731031 0x13a039c811102e)) (q (w 0x13400b809d0682 0x23244fa404f8062 0x11940188595009e 0x17cc2a14031809a) (w 0x167c00b85f90656 0xc602680310b32 0x134018833f0021 0xbfc2a24011802e))) (q (q (w 0x1ca00bc23500b2 0x59c1eb846114be 0x23442c2852c8063 0x175c2ea8489091a) (w 0xc5c036816f0062 0x137c4cc80930006 0xcf45798233096e 0x164c14a83ff0666)) (q (w 0x445e484eb0bf2 0x2c8466586688063 0x5bc049802300ea 0x1244169818b00da) (w 0xe642de846f0b9e 0x16141bb837d0b3a 0x2e0c1e68bc10856 0xca41e18067033e))))) (q (q (q (q (w 0xcf411682331332 0x83c26f80170666 0x2d4409a833f0bf2 0x5e0088bc90062) (w 0x4da011c4df0125 0x2f241a48031802e 0x8cc4eb404d8022 0xc1168022809f)) (q (w 0x1d12011c0111792 0x84c04c405986ca 0x15742fb822d0b42 0x9c02785f9069e) (w 0x13c1eb80ab09be 0xc40088bc9004e 0x8e00b804d0046 0x8b426f871b14c5))) (q (q (w 0x164c16986eb0aba 0x9c02789e3143a 0x48405b4093826e 0x66404b80d70246) (w 0x8b44e4871b00c6 0x5641698ad705ae 0xd3c2ae85930b22 0x4240188a1d1332)) (q (w 0x13401180930006 0x9c2fc8bc9002e 0x1fdc12240178022 0x70c67186eb05ae) (w 0x5c13580110bf2 0x9ac2fc8ad48047 0x1364e783988063 0x13423783bd0935)))) (q (q (q (w 0x28b405540938636 0x5a45cc83ef07f6 0x35c23a848f026a 0xfc0c080e10256) (w 0x92403e80310126 0x4c201fc5f904d6 0x22341b382031856 0x3b40818b9902fa)) (q (w 0xd442c985af007e 0x14fc03e89d70bee 0x91412482150a72 0x6ac27580270bf2) (w 0x694215802309be 0x9ac1ce80110062 0x22e4403403f802e 0xf5c433813104ba))) (q (q (w 0x1bb410183670156 0x26608181288127 0x2ac43384050125 0x24c04c83508127) (w 0xc40d281ab1732 0x301454b81ef0372 0x137c01f81f103da 0x9ac1ce80230022)) (q (w 0x2b7c3c54093802e 0x187404f40998f06 0x18f444688a50d76 0x11bc23a809902f6) (w 0xf0c1e683770732 0x2f042d085f312ca 0xd044fd859d026a 0x79c10a88f300fa))))))) (q (q (q (q (q (q (w 0x7c46028a970126 0x8c26f803f03da 0x4401881a50856 0x8e00b826b073a) (w 0x4dc10a844b13f5 0xc40d281ab06ae 0x5c135839d0022 0x14e403840238046)) (q (w 0xfe2fc8b930b0e 0x4da035c48900d5 0x143c3074093953e 0x2663bd80c50f1e) (w 0x275c0358a0b0f25 0x2d0c04c809d8b52 0x1c5c47b878b04be 0x9c3c1877b0f12))) (q (q (w 0x4426f801709d6 0x13ac013809c816f 0x29204ec0170022 0x1cbc3948d0f0372) (w 0x93412f82450e3a 0x121c15740a58e12 0x2154424872b0102 0x235c15740a5814a)) (q (w 0x203c390807b0102 0x152c29c80a51022 0x1ee26f85e70bee 0x343c1ae88a7179d) (w 0x29639787290e56 0x31e07784a30d85 0x31c1eb81130179 0x15ec26c84d7086a)))) (q (q (q (w 0x22944c98919013e 0x19e433d867d111a 0x2f612f835f0cee 0x179447483411005) (w 0x2f442a8849055e 0xd040a440a5814a 0x203c3908203055e 0x1ec2d080a51022)) (q (w 0x9c2fc844f013a 0x8c05b801109be 0x2040b8802480f7 0x2c942ee887b0e62) (w 0x246406d40258046 0xd7c384867d0bd6 0x213c424872504be 0x1ec5918b25004a))) (q (q (w 0xfc2012c023016e 0x1ee0e185ef03e6 0x133416881f70741 0x2960e181ab17d6) (w 0x211c3a181271099 0x4426f85e5016f 0x200a05ec1630c0a 0x201c061880104ce)) (q (w 0x2ac0528203017a 0x58c012804500f6 0x8c00884df002e 0x58429c8c9a804b) (w 0x9b42fc81c30986 0x11d450c80b0808b 0x270c47285a108de 0x2ac10a8027026e))))) (q (q (q (q (w 0x160c5bd802d0a1a 0x85429c853f012e 0x17e45a780610492 0x3b450f82c480c3) (w 0x1ee142859708de 0x1f41da8b370126 0x10c1238417150a 0x26245a185390aae)) (q (w 0x7c40e28a970b06 0x13ac2fc80610372 0x9b4022803f0736 0x4426f8017004a) (w 0x8bc15840238046 0x9b400885f90a4e 0xfec0114043802e 0x9b4022803f0086))) (q (q (w 0x4426f8017004a 0x9652f848a8047 0x10e073836f1459 0x128c48c82a709a9) (w 0xd7414b867d0bba 0x4d4197828504fe 0xf5c03a80910086 0x2d0c59181370006)) (q (w 0x1d14599815e808b 0x14e402280618fca 0x17e454b85831686 0xc1eb84df00ea) (w 0x137457d88728127 0x32dc127863d0182 0x2441408c3304fe 0x80417880910086)))) (q (q (q (w 0x18409b80450642 0xf5c03a8b431646 0xa439440438006 0x342c33c871d0e5e) (w 0x3cc49a402986ba 0x205c39f881d037a 0x1161eb80290fba 0x80402280290ef5)) (q (w 0x9e2014c3d7146e 0x16842d78029137e 0x24c28680431386 0x5c0f084eb004e) (w 0x1d4001801109be 0x164c4e140298046 0x7ec1f882d106a6 0xe2a021c1ab03e2))) (q (q (w 0x14e44fb844b0392 0x2a5c2c1835706a6 0x4401385f90086 0xa4021c0170356) (w 0x164c4e181368053 0x7cc26f8bc70a2e 0x2c8c178897c808b 0x193445d40939686)) (q (w 0xd6c4be8873181e 0x1f741f4873e8163 0x2c61eb80610162 0x1dec3c481bd06b5) (w 0x270c2d080b10eee 0x2c8402283d70126 0x9c014824d04fa 0xc00884df002e)))))) (q (q (q (q (q (w 0x1512014c02300ea 0x1c644688135006e 0x1aa42ab81370b02 0x17542ec8b210b26) (w 0x17e412681f304fa 0x1ac293801109d6 0x1be201bc09d002e 0x164423780ed186a)) (q (w 0x1aa41c18a0d075a 0x160c16c89bf0aae 0x2c8c01b82b10b0e 0x4427585f91686) (w 0x1ac293802300ea 0xa6014809d002e 0x2c840768911022d 0x7cc13e8035178e))) (q (q (w 0x9e426f8043049a 0xfec0118075002a 0xd600880170052 0x17e42c281f70b01) (w 0x207400d881e806f 0x151c59c863d0fba 0xf5c04883211866 0x2d0c09b82f11686)) (q (w 0x137c2c4850d0a4e 0x9e4011800300ea 0xa41fd80350022 0x94390401b802e) (w 0xf5c5a18061080e 0x9435485d8804b 0x6c2c381f304fa 0x9e401b8557006a)))) (q (q (q (w 0x13ac2fc802907f6 0x1d400884df002e 0x2caa00dc0230006 0x96591814504ae) (w 0xa63f883650e9d 0x1d0a01ac0590fc9 0x1b9a01bc3650bba 0x1f8c2598b8b0d8e)) (q (w 0x940148035006e 0x9668f8b431646 0x23dc3c582570131 0x452014c7830f12) (w 0x101405b891b0946 0xd430a84c4806b 0xf5c039802900c2 0x4426f8025013a))) (q (q (w 0x6c011800300ea 0x3b409a82aa804b 0x200c30a8c3302f6 0x1d2443c85e505e6) (w 0x4b2014c0911092 0xa542fb80c30a96 0xd416c81190b26 0xa412b8405016e)) (q (w 0xa600a80270122 0x2ac60f829505d9 0x4426f802910aa 0x9400a801b0006) (w 0xa604e802300ea 0x1e2c39a81270f1d 0xa43c1878911ee 0xc00884df013a))))) (q (q (q (q (w 0x1d401280150036 0x2b9c5cf40158046 0x29e41684023941a 0x2fac011859307ca) (w 0x8e00b81ab0022 0x4dc4a382191329 0x16742de837d0aca 0x6ac2fc84650dd6)) (q (w 0x940118017002a 0x232c00884df0036 0x541158025002e 0x2443c54015804a) (w 0x1b41a58b428037 0x19ac00a4023802a 0x5f41548074804b 0x1b1c46a82f11866))) (q (q (w 0xd5425b869309aa 0xe4c01180250356 0x5c00a80130bf2 0x26fc4444023964a) (w 0x2a5c1a585af03f6 0x9c01182791386 0x5c13d801109d6 0x136442c4023802a)) (q (w 0x223445286bb0b86 0x11d45cc80770c7a 0x25c03e802d08de 0x164428688ff020e) (w 0x2a5c51b871b0b42 0x9c19b85551386 0x60c09285f90726 0x4c001803f07f6)))) (q (q (q (w 0x9ec011801109be 0x2cda012c015002e 0x26242ab848f00f6 0x2fdc4b2805b0372) (w 0x18c0078071169e 0x2d0c1cb821500fa 0x60c01f8025135a 0x137c0118003024a)) (q (w 0x4427585f904f6 0x8e00a8013002e 0x11d42548b031421 0x1be403d881b0e02) (w 0x58c59b8b39165a 0x6e403e8be9096e 0x152c00981f1121a 0x1c6c2b283770732))) (q (q (w 0xe5c007805b11e6 0x9140e28023024a 0x60c0d58355042a 0x5413485f9061e) (w 0x4426f8003002e 0x228403b4025964a 0x109c376808109f6 0xe144e781b91732)) (q (w 0x16bc247846f0706 0x1e42fb83ef0b22 0x85c29c853f020e 0x6ac27584db004e) (w 0x8c09284190306 0xc3c012833709be 0x4400b800304d2 0x11941d74029802a)))))))) (q (q (q (q (q (w 0x3a4247859d0782 0x87c2ad85f30706 0x3c04b829b0e36 0x91c0f881ef038a) (w 0x9419b8029048a 0xc3c13481830832 0x13ac2fc8003024a 0x5400980170022)) (q (w 0x2a045b4400f8046 0x223448f86bb0d6e 0x9620280770c7e 0x1adc14985e516d1) (w 0x35a014c88d0d76 0x16bc04d80eb01da 0x14e42fb85930052 0x10ac012807d048e))) (q (q (w 0x2ac1ce8031034a 0x624036815910ce 0x9c2fc83690696 0x9a404e8023001e) (w 0x5c00a8011066e 0x219c01280aa8053 0x92403e834b00da 0x9a419b802903da)) (q (w 0x8c00780170bf2 0x92014c015013a 0x1b443380ab0122 0x2741a58023001e) (w 0xcdc014801500ea 0xa65a18025802a 0x12dc44a896300e9 0x19042ec81f7066a)))) (q (q (q (w 0x241a016c3110356 0x235413481e700fa 0x13643ea86c700ea 0x1f8c09b802d08ea) (w 0xc63a18013052e 0x213401ac2e918e5 0x212445b87430062 0xc600987e3108e)) (q (w 0x11d450a89130edd 0x202401a8881005a 0x1d3c43a80f30bca 0xc42ee87f110f6) (w 0x3c01183590bf2 0x5c01280150026 0x2c94014801109be 0xffc128400f804a))) (q (q (w 0x2c942d882ad0b36 0x46420800f035a 0x3c156808f0821 0x17941988808802b) (w 0x5e0078345109e 0x4da011c2b9001d 0x5c00785e70662 0xacc15b8658802f)) (q (w 0x3c15680258b3a 0xb600782b90053 0x8e14880230049 0x9622c8465025d) (w 0x92018c4e3001d 0xacc0078031056e 0xb601680a9001e 0x5c016818d0051))))) (q (q (w 0x3a016c00f0572 0x5c0c681370046 0x8c2d880288047 0x8e00b800f031a) (w 0xec12382170351 0x119421580250146 0x167415982b708b2 0xc00785f9055a)) (w 0x3c15c8023005a 0x47 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14966702233),(2,188022327369750),(3,1825580289944514897476308764278790),(6,1026919682631073927),(7,133605629812916),(8,133605629812832),(9,1581239),(10,1139547611231674583),(11,133605629812929),(12,14362787926),(13,131948911910927),(14,100957333674372041076719688),(15,242),(16,7896044216647773003834),(17,1094497319427211417),(19,16309264599),(21,1094477526070321287),(26,4464621029226963197977),(28,995414829023428760),(30,282270278373169389826809610246),(32,1085498366912831664),(35,1121528812662087853),(38,69520577260741613749321862),(39,1139547611231649965),(41,3800281511003024515097),(43,1616822506151526422),(46,117659959230487),(50,74962256289212361784475745),(52,31131869222130632009891854),(54,1094492917421244446),(55,71939572589096243238879400),(57,74962256289195867029110840),(58,1425454),(63,508963937866752048),(65,18943588268311194510422005431646044183),(67,2066283060076048801814),(68,4169256920474741587982),(79,931005871798895162593184219232),(80,75264635367611505875591337),(82,75264598411070212209500329),(83,292764765259030554),(85,1523808),(87,3209985700644520189978),(89,292760367212519446),(90,139099496489018),(92,508942495175139350),(93,4169401058205087760431),(95,100617462104214),(98,1116998272918429726),(100,1094498968694907027),(102,9150449853955188408377),(104,1094506113641406611),(106,9150666030035837517881),(108,436899747295928376),(109,1585329197751697425),(110,76473745663674068514472104),(111,133606166577322),(114,134156727894237),(120,9335137999664415785140),(122,10551929455767118389273),(127,107295856132375647535620130),(130,12550856883),(131,968367938397724810),(141,3247018808627060531226),(142,1945606172422307854),(146,106114214731921),(152,12483493912),(153,1094502268303753416),(155,2064570),(156,11677196303),(157,1022418831984132266),(160,1121530463943147702),(161,123314123386405014953541657),(164,864776896872423488),(166,1080966727188471920),(167,1080966172666748955),(173,3383607),(175,2066283060076048801817),(179,74962293218737005958398120),(181,11843949238530219974748),(182,333304858486759446),(187,436899197472727065),(194,8855405529915917942896),(202,31435871780638147534438414),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,126450682683407),(209,282270278373146871828672757766),(211,9298240007911865663622),(219,23757471843),(224,2398324455051618361358),(236,166029410197518),(237,1035923583082487942),(238,1035927981128999046),(239,1035927981531652230),(242,3166841946426044148032764345832170247262806042),(243,102816149790862),(244,8855279414832968810608),(257,12886425664),(258,102265051127866),(259,1342104577746755594),(262,8855270421928506237040),(265,76473708761184222754242733),(273,4612122915974116999197),(274,4169401050506224386062),(275,1026919682966642856),(284,98967590600794),(285,11142342363015744405542),(289,626471110534501579180253347979),(298,9298240007917234913452),(304,1040455770481967273),(305,508942495980576799),(314,770141377353998358),(316,139104395853993),(323,1139547611231740086),(325,14898421775),(326,999917328266371207),(331,819738701105192983),(335,1589827299216908370),(341,1094477526070411414),(346,5030639292805109064914716025225368),(350,12618009843414642122777),(356,86447346507247450219020379),(359,9150621010532305518689),(367,157241839968278),(371,1135012662971940878),(375,8855256894083166642233),(379,36574286196931570010882095),(382,6899883986427813683231),(384,10588822942266880737311),(388,102816686727334),(389,67103352950441142543343768),(398,1121499123834757255),(399,130304208887976),(404,10470252679),(406,106397278907036253316120601),(417,508960090381361199),(435,12483739702),(441,133606233923750),(442,8966144558197707735208),(447,1860102650487037974),(448,842273747041968275),(454,12027736550504451858438),(459,102816082632846),(465,891425031574052344718489354278),(468,139104395952309),(469,8486470650642897944723),(475,1135039063466459306),(479,15680277460337350688838),(484,1486237360156401674),(491,1116998272919207993),(492,74962293218737005958660296),(493,8486502173637977514081),(496,130857051988138),(499,139104396001484),(501,136905573990571),(511,139103456157864),(513,136353804386393),(517,136905573990581),(520,139104932790453),(527,73450729886136926427529384),(529,71939498793112199188775054),(531,12483428368),(539,1288061931101593614),(542,9187505471138766872729),(544,8412557569709464420508),(546,1139543212044009646),(547,569517102686570394170880606222),(548,3247018808625449869326),(549,1022419930287661190),(558,126449676247070),(563,684613670324084766),(569,76473745663680668939780263),(573,4464580488031405129753),(577,175934746132536),(583,1026940026482163865),(587,1121529913381937353),(603,16912711773),(604,1441257444344569912),(615,1585329197751664657),(625,16309174453),(644,139103456207016),(648,76473745663674070125183129),(649,1585335794821455960),(653,2398328957551734112270),(657,6774572422831445352316657853841474),(661,626472924476808980763803721880),(662,1080992019110232232),(664,74962256325246109491724454),(666,188030850195478),(667,71939646596776408078729384),(678,8523395679932774531207),(680,100616656593031),(681,1974494),(692,16712007861),(709,8228225255655572308142),(710,837755296490446875),(721,1080990361923018823),(723,1914087023150120998),(729,1818799),(730,29319808829440772280672285),(731,9187550532427432247465),(732,3579078221848289452046),(745,4169256925423617785887),(758,2941263),(760,4464621025928092852279),(772,15089733908562725388294),(773,15089887040847405711394),(774,3449143),(775,4169432579004432842800),(778,19260776504),(780,1042418959786412277015595376678),(781,1117010367815032890),(783,1818670),(790,124257364729994),(791,2398328957552807895062),(793,292764764185247766),(794,3416349),(800,9187573042176412975271),(811,8855473083357954695207),(814,3481903),(824,3547447),(826,80273610948675),(831,3547457),(832,3187015),(834,3252579),(835,14647165200672710262850),(836,3252585),(841,1135043455740551257),(842,3187019),(848,3514703),(852,1121521666105204940),(854,3514711),(857,102258474082319),(859,193521630584920),(871,16644522104),(878,1080944184179867760),(882,1121521666105114777),(886,15436562534),(889,1117024663345430617),(892,16912613392),(896,436899746356125713),(902,3800425643783286415385),(904,968376736571383955),(905,614090803816416128954730102918),(915,73450729886136376067539078),(947,1139513520465002634),(970,105557411618831),(971,4169256925423617753102),(974,837768498281513018),(979,14315123807345938333762),(983,333304857412976654),(985,16175128798),(986,9335137990867450216649),(990,1135006073687965820),(997,15503081502),(998,69520318997255801788555286),(999,9335174029561080512725),(1000,4169401058205691666463),(1002,4169401058203879596054),(1012,1026919682631073959),(1075,16107651184),(1081,9150620988537844391975),(1090,1121514516997619865),(1091,1504264404458881094),(1094,3383583),(1097,9187577558973267247304),(1099,1117019159009239136),(1100,69518842983037269615321177),(1104,2941215),(1106,3449209),(1111,133606233923782),(1112,3383599),(1113,71939794040102617791955082),(1114,3579064711049407315990),(1115,131947905630289),(1119,2892063),(1127,74962367014717751138255046),(1129,544999333566095416),(1130,3547423),(1135,102816082608270),(1136,11142297321521979711530),(1137,14832705692),(1139,1441214007528063023),(1140,1080949679992873053),(1141,1292558934397468686),(1142,139104395796656),(1147,131947905556510),(1150,126457864577158),(1151,1071984816164249742),(1152,14564352151),(1155,1288059732078305294),(1156,1288077325875011598),(1157,139104396050640),(1159,1139547611231568050),(1160,292760366138703886),(1164,3514721),(1167,3481935),(1172,707150362641645626),(1173,1134987379708313724),(1179,1445722008624758840),(1181,2398324453952576495638),(1182,1292563332980850710),(1184,16980418780),(1185,3449175),(1187,1094477526070411403),(1188,3383639),(1189,1445722007819452472),(1194,1117010367546597430),(1197,1139547611231617208),(1199,1589797059895279630),(1204,133606502359210),(1205,292760367212576782),(1206,3383631),(1213,13208413754460270542886),(1214,2398328957551734079502),(1219,1771099121151404851214),(1225,3481969),(1228,15973564589),(1230,139104932995265),(1231,1035927975893524519),(1241,13208332681418425950255),(1247,1085492868750647441),(1249,139104597450972),(1251,292764765796057110),(1252,130853629173902),(1254,1612416766616289350),(1259,1139547611231781084),(1261,3449191),(1262,999917328870465671),(1263,1026942225639629000),(1264,864793395117564060),(1271,8486326530506415587462),(1274,1094477526070509718),(1275,1094477526070542490),(1279,1585333595798167632),(1280,436899747295928368),(1282,1657386792527863856),(1286,136905573990569),(1289,8412526040113757782171),(1291,1094498968359362743),(1299,3579064714900986707990),(1301,157786428866640),(1302,3579064711049407315982),(1308,193521630584924),(1314,1139544311555645621),(1316,1288077325875011610),(1317,193522167455817),(1319,614085362801592058547415859383),(1320,1121529911972421813),(1321,2515308503280075497729613917339700),(1327,23689961528),(1329,8486331036855090659496),(1330,13208413754460270772294),(1333,1121523315305160857),(1335,1121529913046130869),(1336,1892574),(1339,1080963972637270070),(1341,500916249596007452038377671161135122415682),(1344,12988012083499487592462),(1350,1612345848116297815),(1351,999917328870269063),(1352,1071986468854669517),(1357,1139536064882999453),(1359,102816284008602),(1364,1121529913046163637),(1366,1139544311555875029),(1368,1139544311555612853),(1371,999917324843294791),(1372,139104395952245),(1374,544988887400325145),(1377,1071983720075436198),(1383,102816485294234),(1394,1288079523287638030),(1398,8191327264457341853834),(1408,71939609680754869359984774),(1413,8523422700980582056135),(1422,1139547611231699126),(1424,9664061455),(1425,16913006656),(1426,2064480),(1427,1504258906229702670),(1430,16913399920),(1431,12617969311018801094687),(1432,12885925952),(1433,1035927976296177703),(1434,138550679658550),(1435,16912924726),(1436,16913317990),(1441,2064414),(1446,76171477315281164759933111),(1449,8966189603542111928454),(1450,1094505566838505638),(1451,1035945574924869696),(1455,235851754471512),(1456,1139541562776576173),(1463,73450730043779953600913542),(1477,29058670640),(1484,1523742),(1489,133606166700233),(1501,9003105614086855344295),(1508,124806650757288),(1516,1094477526137757831),(1517,68915671629080378624761991),(1528,1026919682631098536),(1534,85765866643483),(1538,1139547611231748280),(1547,4169401060402902851606),(1548,1504242962169978911),(1549,11437373169657520111647),(1551,6442835983),(1555,175929444278319),(1560,216198623187427350),(1561,157233317142550),(1562,2398328957001978265617),(1563,16711983320),(1569,123315045737123898500644930),(1573,1094498968627724434),(1575,16175055023),(1578,1121529912375124149),(1581,1693488165703065656),(1583,14362820694),(1589,292764214429433881),(1598,122406174417886809864421391),(1606,864793394580627612),(1607,1139544311891157173),(1609,23690944577),(1611,193528878473313),(1615,175929981149239),(1617,13208332681419566800943),(1622,16913465464),(1624,76169411027718040785748122),(1627,1734183115005848895502),(1628,6308998163283954548750),(1632,1121529912039489715),(1636,1585333595798208599),(1641,391848905400533017),(1642,9187577548526832779416),(1643,100059182391311),(1648,1288077325338140697),(1651,1139547609419391129),(1664,508966138030858287),(1667,508960090112925743),(1670,139104395591761),(1683,1080949679992332315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a4c26a8a5f1645 0x8c00b83d70022 0x2ff44034025896e 0x4c41018abd18d6) (w 0x179414b402986ce 0x2ff433b888d02f2 0xcec01482050972 0x4400783d7004a)) (q (w 0x46011806d002e 0x4dc52884590815 0x3c00885ad002a 0x6f459a899e8023) (w 0xce409b40159672 0x441a68011001e 0x119405f4011801e 0x138c008800f051e))) (q (q (w 0xc7c2a4400f801e 0x17b44bd40118a82 0x17943ff401787ee 0x2d7c36c4023908a) (w 0x3014012c50d09ee 0x136c0de831108ea 0x1d45e488930dda 0xd141438b1d06ce)) (q (w 0x154c25680130b66 0xa600f85a91082 0x15a42968c8f050d 0xa41a8402d835a) (w 0x154c01680231536 0x15bc03a4029803e 0x277c500899904ae 0x25a4101889308ea)))) (q (q (q (w 0x210401482290692 0x154c25685e51092 0x17d400f85a90046 0x301464984d48053) (w 0x80c449852d08ea 0x6ac114834912d2 0x92018c01f0b52 0x11d437684db037a)) (q (w 0x2c741b38075180a 0x16cc1888a0d050e 0xc41a8879d0026 0x17d401680290ff6) (w 0x8c54d8553095a 0x372011c01f0b52 0xdec24a8ce7062a 0x19dc1bf859c804b))) (q (q (w 0x3dc4e3835d050a 0xc4409883670406 0x7c2d480dd060a 0x1e0a014c2b305b2) (w 0x13543fd876501ea 0x19dc33e888d1232 0xc62468c5f08ea 0x2d5c202808308a9)) (q (w 0x1aec5388949102e 0x206440587f30f3e 0xc41ae8483065a 0x11d416c801f0b12) (w 0x1d12018c48d18be 0xd24018873f01b2 0x123462f8029069e 0x154c2568475092a))))) (q (q (q (q (w 0xc616c802306f6 0x283406e834f11c5 0x7c2d482b30062 0x256a018c02306f6) (w 0xc460280378776 0x8e09b801f0046 0x92018c4051031 0xddc4718511069e)) (q (w 0x11d42da8366804b 0x3c62f8a0d014a 0x28043f9403b803e 0x14b4020899d049a) (w 0x11d424a8c050ff6 0x17e42568ce7061a 0x4dc2d480e509be 0xfe0d6801f0046))) (q (q (w 0x3352021c4051005 0x4dc2d4800f0566 0x11601f801f0046 0x317c09881771731) (w 0x16600f8023001e 0x2a6c3ad803b1731 0x1fec02c84950006 0x266402280dd141a)) (q (w 0x3943ff85f90ff2 0x7c01181370b52 0x278403780028077 0x28341898307016a) (w 0x17e401f86e50a22 0x137c29f83df0ffe 0xec01185a901ca 0x1f3a01fc01f026e)))) (q (q (q (w 0x14242658317008e 0x137c5068375016a 0x1162d48cd50566 0x110c265834f0051) (w 0x1fec66a8021008a 0x39401d83df007e 0x317c3ff81370b52 0x8600f8023001e)) (q (w 0xd3c012802919a9 0x11d40078c5f1536 0x16a401180e509d6 0x9345004025803e) (w 0xb41a280410406 0x7c01185f9095a 0x22fc267402988ea 0x1f42138b99086e))) (q (q (w 0x28447f81251092 0x3014014823906a2 0x162c2a28999087a 0x1d8c2fa83df0932) (w 0x110c01284cb11c6 0x13ac00785f908ea 0x7c01185a901ca 0x9601085e51082)) (q (w 0x132c3e7816b06b9 0x80c1ef834f045a 0xacc28485450472 0x17e425685f507d6) (w 0x179442080e509be 0x16a40118a0d0042 0x7c012895b05b2 0x29bc0a04021826e)))))) (q (q (q (q (q (w 0xb2008c0110b5a 0x10442b483bb0aaa 0x15c27b402393ae 0x1bb41b380f7037a) (w 0x1152012c2850262 0x2a3436c86ad0712 0xb5407684750dda 0x14e41228075004a)) (q (w 0x136c48781f70bf2 0xeec24c843b0a56 0x275c2ad86e50a1a 0x7c42e8800f18be) (w 0x8c06e8a0d0a42 0x16a40108941009e 0x80a012c01f026e 0xa14098836719a6))) (q (q (w 0x1b940078c5f121e 0xc442d48a0d0ab6 0x9460289d7060a 0x2504027802301ba) (w 0xa600f81370042 0x20440188795088d 0x114c357867f06ba 0x1d4014841d00ba)) (q (w 0xdcc58e8539048a 0x7cc0f68311060a 0x1b940128c0505b2 0x17e44eb85550ab6) (w 0x283423a800f18be 0x2504027802301ba 0x7c09b85a90042 0x19dc1bf890e8047)))) (q (q (q (w 0x3dc669835d050a 0xc1409883670406 0x1b9423a82d90622 0x156c50686a918be) (w 0x250400f85a913ae 0x2e62012c1370042 0x1bb42d980750e1a 0x9460285210262)) (q (w 0x11d437286a918be 0x8c2d48941141a 0x7c09b89d70ab6 0xdc01640238042) (w 0x8c06e82b30ad2 0x13c4eb89410aaa 0x8600f8021026e 0x1ada011c3bf0d55))) (q (q (w 0x843674025853e 0x13642008c428053 0xbcc3c7402d89aa 0xe940f240378e6a) (w 0xfe5ec87268077 0x2832020cbfd0b19 0x11e06e80458b52 0x2dba01dc03b09a9)) (q (w 0x37202bc00b001e 0x256c0228c370566 0x2e8c5768ac280b3 0x15b426f800f071e) (w 0x1862b68b5480b7 0xf9a027c04f00b1 0x1662b385551522 0x22ca007c00f003d))))) (q (q (q (q (w 0x33c15540639332 0xa5450b8c4b01a6 0x1d0c2ee874e80d7 0x1d1423d885880db) (w 0x15bc1db406f8fca 0x257c06d4071842a 0xc1c169407784b2 0x1ee00785fa80f3)) (q (w 0x20e0e781d107b5 0xe3400e80010791 0x1e9c29186810d2a 0x292c23e84bf14f6) (w 0x264c48c84d909ae 0x19dc33d867d12da 0x15841ec4001880a 0x15b45a9401d86ee))) (q (q (w 0x186030801e811f 0x1ba049cb1d003d 0x2ccc42988550a1e 0x1f542d1406f90b2) (w 0x2661b9801e812f 0x136c04dc59f003d 0x243c00f409d883a 0x28e01389d68143)) (q (w 0x7a052c9dd0495 0x25a400f405780ae 0x2c6233878e8153 0x7a05ac59b003d) (w 0x165c00f40b789be 0x2fe2c8801e817b 0x7a060c5af003d 0x16ac00f40c38856)))) (q (q (q (w 0x34e14c801e818f 0x7a06bc641003d 0x275c00f40d9928e 0x3764fa801e81b7) (w 0x7a070caad003d 0x125c00f40e3915e 0x3a620f801e81cf 0x7a075c8cf003d)) (q (w 0x2aa400f40ef8282 0x3de5a6801e81eb 0x7a081c133003d 0x291400f411397b2) (w 0x45e558801e822b 0x7a08cc287003d 0x11cc00f40df81be 0x4865dd801e823f))) (q (q (w 0x7a091c727003d 0x9c00f41278486 0x4a630c801e804f 0x7a095ccc1003d) (w 0x315400f412d93ee 0x396072801e825f 0x7a098c2b5003d 0x162400f41338556)) (q (w 0x346068801e827b 0x7a015c02b003d 0x11400f4047808e 0x326064801e808b) (w 0x7a01fc03f003d 0x16c00f40118022 0x13e027801e80b7 0x7a035c06b003d))))))) (q (q (q (q (q (q (w 0x28c00f408f811e 0xd9c1718028803f 0x4fe49e817e8147 0x28aa0a0c00f14e1) (w 0x1c20a2cce108f2 0x159c1094071816e 0x55e17188d282a3 0x8b40a882290151)) (q (w 0x54619f80210ac6 0x5660048b0b1601 0x95c33d89930aed 0x3944a0415d984e) (w 0x2112072c4eb09e2 0x6d407287bd0bba 0x224a072c1b3035e 0x24042168379087e))) (q (q (w 0x3941c140cf819e 0x58e072848e82c3 0x1aa2006c0e50019 0x394372416b81ca) (w 0x3ae07280ea82df 0x2f6a0b8c0e51535 0x394509417381ca 0x6060728bf082ef)) (q (w 0x108a0c1c0e5137d 0x394220418781ca 0x62e07282268313 0x11a0c6c0e50fd1) (w 0x394078404781ca 0x49e072812681e3 0x16ca072c0e502b1 0x5cc1844159801e)))) (q (q (q (w 0x14d20c7c1b105f6 0x208a0d2c82101fa 0x3c26841a98bca 0x5c455c8156835f) (w 0x15542c188ed0a1a 0x5c60d7855282af 0x1b643508c190ef9 0xdc41b589b28367)) (q (w 0xdac2b688270366 0x1740b641b386da 0xdb41b580030efa 0x6cc2fd40038f8a) (w 0xe15d87c50006 0x1f1400181b300f5 0x6ce0d2877c8007 0x247c0dac8871049))) (q (q (w 0x6d635081b4837f 0x20ac0e1ca650db2 0xdc41b6836b0042 0x7160b88829104e) (w 0x71e00785b30005 0x20a41b6836b0369 0x250c0d941b582e2 0x237c03e83f90d3a)) (q (w 0x71c0e2800306da 0x6d436c84fb0372 0xe413836b06e2 0x1df40d281bf0d55) (w 0x5c4414836d06d6 0x14c2001c0030282 0x4545b08261031a 0x15c403882150232))))) (q (q (q (q (w 0x4ec07b4071816e 0x6962ee882c8277 0xc3ef830507fe 0x47c22583568367) (w 0xb4408981ad0356 0x14f409681b314c6 0x29c4082882300d6 0x1f7c009856f0bf2)) (q (w 0x1df20d9c1710006 0xb4407681b91862 0x1f1412b810505a6 0x1f7c009880b0ade) (w 0x6d60b888290006 0x1d7c23a82231049 0xcfc19e8471105a 0x76c019818d0596))) (q (q (w 0x15bc2fc8a711016 0xc1416c81b30026 0xc3ef81b505f6 0x3b40b6877c8067) (w 0x15bc3e2803305ae 0x1f7c082836d06d6 0x6ce03d80338006 0x1342019c0330bf5)) (q (w 0x208a019c0330366 0x5b43e241a5834a 0x19d43be8341024e 0xdb41b5810d0216) (w 0x3b40d280030fbe 0x209c01180048217 0x2084415837106d6 0x3b4085806b016e)))) (q (q (q (w 0x5c441480030fbe 0xcfc0c640058066 0x7b40d280b7022e 0x1406e810505a6) (w 0x209a001c0030fbe 0xdb41b580030386 0x20a4019882b06e2 0x6a43fa400382e2)) (q (w 0xc740c040038006 0xc740064005831e 0x24a42ee892a8047 0xce0aa81530642) (w 0x6bc035853d0bf5 0x72409885fa80d7 0x6bc035810d05ae 0x66c0028113020a))) (q (q (w 0x602002c013041e 0x44c002855105f2 0x2c8a002c19b041e 0x1d437c80ed186a) (w 0x7e405682d901ba 0x44c0e4839703e6 0x2d0c019800d0056 0x5940b48339067a)) (q (w 0x66a015c0130682 0xce10c820f02e6 0x1ae46f839703b9 0xe5c4e48acf030d) (w 0xb52056c56f042a 0x1c4410c8033030a 0x14e407081608217 0xeac00241178ab6)))))) (q (q (q (q (q (w 0x11b4061819a800b 0xddc0b18107051a 0x80400d8cb6820f 0x1d243c580f30f16) (w 0x195c3f6800f020e 0x86402d821500ea 0x85410c805b000a 0x1fb416c810a800b)) (q (w 0x223433b8c9f06ba 0x1d43c5801b15ca 0xd043b48819042a 0x212400f833710f2) (w 0x160028b2d022e 0xb1460d804b0079 0x23543388a491212 0x12bc529401f8006))) (q (q (w 0x2d201ec0030962 0x6e405b809918b6 0x229416082c3050a 0x1ecc07540998c1a) (w 0x2d42e580ee816b 0x16c071806103aa 0x3c004854d072a 0x1641d4405b816e)) (q (w 0x8e0c7802280b3 0x2b202cc05901e1 0x2424524807d026a 0x2d619d800c815b) (w 0x18cc08f82f310f1 0x206406c8135165a 0x19442a40e38026 0x3c16580e30042)))) (q (q (q (w 0x1e2c0c2810d01da 0x18ca071c1090e92 0xc2406c82d9026a 0x1e2c0c280ed10ce) (w 0x38a06cc0131032 0x36600780d914e2 0x724596833f0169 0x4140a680dd13de)) (q (w 0x2d643380d90282 0x32405b85b303bd 0x36605a800f0332 0x19c06f806b03bd) (w 0x36410c832f00be 0x1d9c197406b816a 0x2c0048b2d000a 0xec1ae406b80d6))) (q (q (w 0x18d433b86bb06be 0x2b942dc863b111a 0x349c42a88e90036 0x2a7c03a83410ed2) (w 0x1e2c424885f0f62 0xee00183371032 0x1a240db8c9f0745 0x93c10386530d0a)) (q (w 0x19dc11f824104a6 0x18fc44689db0cba 0x6c06ccae50c7a 0x1d443780dd8cae) (w 0x19c3b488df01be 0x206401d81e900be 0x1402483370f16 0x30c36e8b2d1092))))) (q (q (q (q (w 0x19e19080b50fda 0x1da446f80dd00e9 0xec40c81e900be 0x1e2c5968849066e) (w 0xc8405a87ed0092 0x32e4197403b90de 0x2a7c03a86570036 0x15c07680cb0f16)) (q (w 0x26c05b803b0dba 0x1ac05a813d00ce 0x15e002832e8077 0x1d9a033c39500c1) (w 0x2cb401d800b0012 0x384072400b80ae 0x1c405480b70ab6 0x3643b4403b8ada))) (q (q (w 0xc8419b88190682 0x1fb400d80578f16 0x21bc069819d0092 0x15bc03a80b50cae) (w 0x21240ce803b00f6 0x34c00280b5165a 0x29201dc13d0016 0x15bc31680bd151e)) (q (w 0x124406a40498012 0xe143068471057e 0x1ebc3a480ed0c7a 0xf1c0e0813f15ca) (w 0x15c40c87691a4e 0x195c00d83370682 0x2cb4424886f0f16 0x1d414280b50fda)))) (q (q (q (w 0x14005803b0092 0x19a002c00f027a 0x14005c05b005e 0x3442fd40058076) (w 0x144c151803c801f 0x229435d85c709aa 0x2bc31e888d073e 0x3f4524811b116a)) (q (w 0x21e43f6885f01aa 0x160028866805f 0x29ea01dc0030c11 0xc343403d8006) (w 0x15e0018c7c8093 0x68a003c003000d 0xc0a1405b8006 0xb6001802c80cf))) (q (q (w 0x4b2000c0030001 0x11e438640038056 0x1ae18287bc8057 0x41417e817110f5) (w 0x1c64048013103e 0x4d44e4807d05cd 0x15bc10a8a9f0276 0x414009807100ea)) (q (w 0x1c63c882d91012 0x5ec03e81e70271 0xd7433b888d0f22 0x83c096822d026a) (w 0x29a03dc013103e 0x4c40f80e905b2 0x32c409a80a900ea 0x6ac19e82290466)))))))) (q (q (q (q (q (q (q (w 0x1f600981050362 0x48404dc1af0bf5 0xc240e587bd0572 0xacc03540a5820a) (w 0x9d4001406b80e2 0x76c07681ad06ae 0x44c16980a50372 0x41403e806b0612)) (q (w 0x1ae19080750026 0x19dc1af824d03cd 0x24ac0bc805f111a 0x8540968381026a) (w 0x41408982d301da 0x17e0358013103e 0xbec182807b0f79 0xc8402f82d900e2))) (q (q (w 0x11e4224405f8f22 0x24dc1b0406b8712 0x1ee076891080e3 0x1f62b680b70a6d) (w 0x92412581f30315 0x29e2ad80da814b 0x273201ec03d1471 0xa1404e40a989b6)) (q (w 0x2760de8ca3058a 0x2422056c0ad05bd 0xec36840af8602 0x6bc3d9403b836e) (w 0x32e0d785b2817b 0x3461a7834d1791 0x135a069c1af14e1 0xb206cc3fd097a)))) (q (q (q (w 0xbac305802d80ce 0x32c03a406781b2 0x448c89fe81bb 0x5f2000c4050cfa) (w 0x8ec3d840df81f6 0x159c02c40e38322 0x6bc04182d481cb 0x9e4060818281d7)) (q (w 0x1c0406889c3084e 0x4dc2b38059004e 0x186c14f8cc880b3 0x1bb4014805918be) (w 0x29202cc7fb01a6 0x20c2b780eb069a 0xd0c2138075012a 0x4dc167810d0e02))) (q (q (w 0x1f6a041c1af0052 0x1640a780830be2 0x1fe425184a70952 0x20e06980290082) (w 0x20c62f861b0049 0x1640a780d30dda 0x1fe425184a70952 0x187a012c7fb0082)) (q (w 0x5c4424805984c6 0x9601281af0bca 0x1112041c6bb1991 0xd7204ac9c3017e) (w 0x9dc45940a59296 0x742c28427079a 0x2a0400483fb080e 0x6bc2aa856707b6))))) (q (q (q (q (w 0x223448f86bb0ff6 0x1d4359817b0c7e 0x6bc3fc8807189e 0x1d43598088803b) (w 0x202400e88030b66 0x246401e401d835e 0x19f423e84811326 0x143c64f80a50cf6)) (q (w 0x1f6c3fe803d880a 0x20044038803003a 0x7406681710ff6 0x23f200ec0d3004a) (w 0xf7452780630012 0x1ed406083d902c2 0x159c2aa80951386 0x260d78027189e))) (q (q (w 0x2d4131815900e9 0x242a004c1370012 0x219a031c0e50152 0x2c9c1fd806300b2) (w 0x18f431f89db123e 0x1bb41c4813702f6 0x2462f828b035e 0x19dc64f4009835e)) (q (w 0x166014817b111a 0x9c40b381571919 0x18e2b781510aaa 0x2ac2f288430079) (w 0x1d4213806310ce 0xa409b80910102 0x241b380a300b2 0x9400e80d30dda)))) (q (q (q (w 0x242f381368013 0x29c0b540098406 0x23406f401d809e 0xfdc1c38048804b) (w 0x18fc1e4891f0d2e 0x58201ec17d044a 0x30c08740498a3e 0x13e0d7847108d6)) (q (w 0x4fc0bf832311d5 0xee0cb803a80b3 0xa44cf850f0329 0x5d401d86ed10ce) (w 0xec2d3406381f6 0x143c162808b0cda 0x219c014899f00d2 0xc9419380630dda))) (q (q (w 0x17942f1814b028e 0x5c55b8a2c80c7 0x267c0d788b70122 0x1bb443380ab0052) (w 0x179407680fd18be 0x34c065807500c6 0xa2401d40698026 0xb1427b808b010a)) (q (w 0xa44cf850f00b2 0x18344ed86ed10ce 0x18c03481790c7a 0x34c06580750026) (w 0x4c1b385e50bc6 0x102014c1af0aa6 0x16a01dc1370696 0x22c16282c30542)))))) (q (q (q (q (q (w 0x1fe2020c04b037a 0x11d43e88a2d0952 0x1acc00b838508e2 0x3b407e8c5f0086) (w 0x200c01088070ff6 0x1f6c0658075037a 0x34c01488010026 0x1040be404b835e)) (q (w 0x16646a867102f2 0xf4402a849f0079 0x1f5465b8225086a 0x12c02186b3182e) (w 0x6f440187fb0ffa 0x4c3ed80cb00ea 0xf606980291002 0x1fe409b8d0d1501))) (q (q (w 0x247c35d823f049a 0x5ec31f888d0cba 0x313c03a81bd0d66 0x1f6c06988010076) (w 0xa401e87fb0026 0x11c2014cb99035e 0x6bc1ed403b835e 0x10e0d78064807b)) (q (w 0xb3a025c1af0615 0x6bc0074055835e 0x16e0cf8712801f 0x2c02031c23701d1) (w 0x8dc5314065846e 0x1d611b812280d3 0x1f201fc237007d 0x245cc407d846e)))) (q (q (q (w 0x9c00e40098052 0x260108008803b 0x152c48c8c9701b5 0x1e2c6138d010cfa) (w 0xb2010c77b0f06 0xc84004402981b2 0x2061988008805b 0x22044c33b0011)) (q (w 0x864004408b841e 0x25619a8008811b 0x22051c3410011 0xb410340a5865e) (w 0x2ae08280088153 0x2205ac3370011 0xcfc00440bf8666 0x30e19e80088183))) (q (q (w 0x22031c0630011 0x3dc00440cb81ea 0x3461848008819b 0x1a06cc1150011) (w 0x1d40044007805a 0x37e096800880eb 0x22072c1890011 0x2d8400440e987fe)) (q (w 0x3c6099800881d7 0x22064c0c90011 0x44c004403f807e 0x8e011800881eb) (w 0x22001c0030011 0xb400f40338066 0x3e0078008803f 0x2202fc05f0011))))) (q (q (q (q (w 0xb40204009815a 0xb601680588083 0x7e07e8025003d 0x682012c2c91099) (w 0x16612b823d11c2 0x1c42e800110a5 0x6f40dd80f900a2 0x239c3cb897d0a36)) (q (w 0x95c0c985e705c6 0x27422b400181ba 0x64c071879e800f 0x27632a80a880a3) (w 0x93c129806706b9 0x2a633b86bb00cf 0x15600980551021 0x28e2056c30701a1))) (q (q (w 0x289a071c8110292 0x38c40c40f788f2 0x3ee1c4800681c7 0x36c02388e30071) (w 0x22429980c10146 0xe6049801d0136 0x74011811100e9 0x37406980c1001e)) (q (w 0x7602280e8801f 0x192007c00f0071 0x3742b680b7071e 0x57450288968047) (w 0x2264038403984ae 0x17dc2d0809f05ee 0x28c01280390a96 0x19dc4468257004e)))) (q (q (q (w 0x19ec4c98679114a 0x140a0807311ce 0x9606e800f07ae 0x235400f8cd702f9) (w 0x6e41c284550d5e 0x2dc3e5808f00ca 0x6409e80dd0ada 0x1fb432b80ae803f)) (q (w 0x1bc05d878b0036 0x30ca013c3d700e6 0xe1422a86af11aa 0x3ac00681cd00c2) (w 0x2dc3e5801f01b2 0x17420180270ada 0x4f406e80250032 0x205a006c171001e))) (q (q (w 0x1cfc3bd87dd00a6 0x9612b862e803f 0x15403982d901e9 0x1e0c05880ba804f) (w 0x80409a80de8073 0xe404885d30a36 0x1ea01cc0dd04ae 0xb6401b803f0122)) (q (w 0xde06e82570072 0x1d2441c806b10dd 0x143c5801b10aa 0x9e06e8027006e) (w 0x5ec076813501e1 0x37404880dd1866 0x5c40698026806f 0x512006c00f001a))))))) (q (q (q (q (q (q (w 0x3e408873f0062 0x2a2012c05d0049 0x1fb4484897d111a 0x1d2442f87b110f6) (w 0x64012801b10aa 0x2e406e402580ba 0x3c01282ef004f 0x643e5800d01ba)) (q (w 0x2f409e814100ba 0x2404c863c801f 0x4f43e587dd103a 0x21e404c87ec8013) (w 0x30cc4be863d04ae 0x1f2c00480dd0122 0x543cb4009827a 0x3400f8b430122))) (q (q (w 0x9600280dd001e 0xe606e80151861 0x1b414b82e11669 0x1406e82570072) (w 0x1cd41708776807f 0x94591803f008b 0xa2012c00f001a 0x32dc35d821d0c16)) (q (w 0x3cc0de888d0f9a 0x7c48382e505ba 0x1cfc40f8795102e 0x1e7c40988110fba) (w 0x19c43a401f8ef6 0x2ccc0de874710ba 0x19dc048897d010e 0xa6619888d0d76)))) (q (q (q (w 0x1f9439d80670fe1 0x1aec0ec80290fce 0x18fc446865d0cee 0xa6048897d1866) (w 0x24ec161815b0151 0x960b88024807f 0xfa014c02901b9 0x1ddc3c48791037a)) (q (w 0x1dc43c287350f06 0x1d1a014c0dd0052 0x183406e82e101f6 0x1faa01fc9db1286) (w 0xae3f2873b0056 0x374619863d007e 0x6402e8029008a 0x3406e801f004a))) (q (q (w 0x2cc402f400f801e 0xda00fc00d001e 0x80400140258c2a 0x6ac0dc83570482) (w 0x37403180d1035a 0xa416c80248053 0x24401b863f0cba 0x7c5a180d301ba)) (q (w 0x342006c00d001e 0x239c11f82d90372 0x197433b80dd04ae 0xdc048863f111a) (w 0x1484081400f81ba 0x22c12a818106ee 0x7e05b80cb0ada 0x214c42c88970251))))) (q (q (q (q (w 0x9606e87e51666 0x28b201fc0b50019 0x13a022c7d10952 0x2940bb8329009a) (w 0x80404a80bf01ae 0x57c65b824d05b2 0x4c00a80910072 0x4bc06e80d3007e)) (q (w 0x12a01cc0f3001a 0x3400980390256 0x11d43ea8b248073 0x1406e80f30072) (w 0x1b401f81711686 0xfc0098b37007e 0xba40434039801a 0x3740798015195a))) (q (q (w 0x34c01c803f00da 0x1e0a023c00d0026 0x1cd43c4878f006a 0x5c400280d3008e) (w 0x340098b370072 0x25c15e4035807e 0x338431e894308f2 0xe407d88528073)) (q (w 0x18f4306894313b6 0x6403680dd19c2 0x3da01cc00d0026 0x1cd422e878311ee) (w 0x11c01c802a808f 0x6401f80dd02e2 0x34009803500ba 0x95c4c3400d81a6)))) (q (q (q (w 0x20445998c1f10aa 0x22844d9402b8f06 0x6c2d1886f1212 0xb6c07f40358f16) (w 0x3f40578987036e 0x1ec432b885f006a 0x4f43c588190036 0x1834003401b81ba)) (q (w 0xb431e86af0db6 0x1e5440b8b571212 0x1e07e813d01ba 0x18bc17188731861) (w 0x3f4059403584ae 0x104524403984ae 0x4f406e888d02b6 0xe4003403f81fa))) (q (q (w 0xe600c80dd0036 0x5840d383cb0021 0x39c00580c914d6 0x15b405b800d0922) (w 0xf84024807c8023 0x15b406e801f0b6e 0x2dc07780c70022 0x280401540118232)) (q (w 0x6c00380fd04ae 0x1fb2003c01901ba 0x1c3ee87e50686 0x5bc0538021095a) (w 0x24c00e84750922 0x1e008800d01ba 0x95c048801512d5 0x2d0c0028b2301ba)))))) (q (q (q (q (q (w 0x6c01c8b368037 0x1e00380111686 0x4660b849f0449 0x6407e84770fa9) (w 0x4f43e580dd0282 0x204440c881d0fba 0x2341f0401b800e 0x384011805b02c2)) (q (w 0x15b405b800b0192 0x1f2c07e80268017 0x760058019027a 0x743f289551a0d) (w 0x1c005801b01ba 0x35407e8008803b 0x2c00c801d0fda 0x2e09e87cb000e))) (q (q (w 0x3f400482e31959 0x6c00581410032 0x2cdc003813d0f96 0x11d402240098016) (w 0xe1400880ed0076 0x6f43ca8031002e 0x3322005c0dd102e 0x1abc3638b2f093a)) (q (w 0x6407e8477005a 0x207440b880f0016 0x37409e87dd1022 0x372005c0070012) (w 0x4741a14011806a 0x213404884051716 0x200bc25710b2 0xd0a000c0dd0122)))) (q (q (q (w 0x6e12b851b0946 0x6c04280570139 0x16450282210002 0x22c4012899300a2) (w 0x239c33b86790cf6 0x37412b801705c6 0x24003801101f2 0x29dc03f40018016)) (q (w 0x1fac3f7850f04ae 0x37400580010fca 0x19e2000c0070012 0x6f4005c50f0252) (w 0x3143c4878f11ce 0x1c000877b0eee 0x20a000c0dd0012 0xbc05784a3007e))) (q (q (w 0x35443786570032 0x21e4379884910aa 0x4f43c580050fda 0x2c59c400581ba) (w 0x32b417188e7002a 0x459b8b2301ba 0x60038009000a 0x221406980cf0141)) (q (w 0x16055800d00f2 0x204440780311501 0x247c06e8091001e 0xdc44686bb0c7e) (w 0x83407a803c800f 0x26006887910aa 0x143c07a82d90c1d 0x1e3c47b82570086))))) (q (q (q (w 0x1c3bd87830f12 0x30400280d30012 0xd5a002c0dd0002 0xcc0d681ab0006) (w 0xc1c056810100d2 0x2ac00680dd00f2 0xd74071400381a6 0xbe40668bc90186)) (q (w 0x1aec01482d90606 0x18fc446865d0cee 0x3406e80370122 0x145a1800301a6) (w 0x2d4000c1710002 0x2fc04080e48007 0x2540068001024a 0x1dc59640058002))) (q (w 0x12dc59286f9002a 0x37400180010026 0x1406e8b21012a 0xb8800101a6) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h55 h59 h61 h64 h79 h94 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4059,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1023,(R u39 Z2016 39),Z3319⟩,⟨⟨(R u39 Z309 39),Z4167,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1229,Z2240,Z3620⟩,⟨Z541,Z1427,Z2630,Z3860⟩,⟨Z814,(R u98 Z1742 98),(R Z2906 u128 128),(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4081,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1083 18),Z2068,Z3395⟩,⟨(R Z378 u16 16),(R u18 Z1290 18),Z2285,Z3686⟩,⟨Z603,Z1447,Z2682,Z3903⟩,⟨(R u18 Z894 18),(R u34 Z1801 34),Z2965,Z3988⟩⟩,⟨⟨⟨Z185,(R (R Z4124 u109 109) u112 112),Z185,Z185⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3465⟩,⟨(R u1 Z423 1),(R (R Z1364 u31 31) u59 59),Z2345,Z3761⟩,⟨Z625,(R u94 Z1536 94),(R (R u117 Z2747 117) u125 125),Z3929⟩,⟨Z941,Z1850,Z3091,Z4018⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4146,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1208,Z2203,Z3543⟩,⟨Z486,Z1400,(R Z2538 u97 97),Z3810⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2793,Z3950⟩,⟨Z970,(R u98 Z1937 98),(R u63 (R u61 Z3136 61) 63),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4064,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1051,(R u39 Z2021 39),Z3327⟩,⟨(R u39 Z316 39),Z1247,Z2252,Z3637⟩,⟨Z548,Z1432,(R Z2645 u123 123),Z3866⟩,⟨(R (R Z825 u79 79) u112 112),(R u39 Z1763 39),Z2912,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2093,Z3424⟩,⟨Z396,(R u18 Z1308 18),(R u61 Z2296 61),Z3719⟩,⟨Z612,(R (R Z1468 u30 30) u31 31),Z2692,Z3912⟩,⟨(R u82 Z903 82),(R u34 Z1814 34),Z2992,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z194,(R Z4129 u109 109),Z194,Z194⟩,(R Z1180 u95 95),(R u98 Z2161 98),Z3493⟩,⟨(R u65 Z441 65),Z1370,(R (R Z2376 u109 109) u112 112),Z3765⟩,⟨Z631,(R u94 Z1541 94),(R (R u117 Z2752 117) u125 125),Z3936⟩,⟨Z951,(R Z1877 u53 53),(R (R Z3096 u59 59) u64 64),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4150,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1213,Z2214,Z3572⟩,⟨(R Z510 u66 66),Z1404,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R u94 Z705 94),(R (R Z1657 u95 95) u128 128),(R u127 Z2837 127),Z3957⟩,⟨(R u18 Z986 18),(R u98 Z1948 98),(R u61 Z3183 61),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4070 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u117 Z1059 117),Z2053,Z3337⟩,⟨(R u39 Z320 39),Z1268,Z2259,Z3644⟩,⟨(R Z560 u79 79),Z1438,Z2653,Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,Z2946,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4115 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u82 Z1119 82) 94),Z2117,Z3449⟩,⟨Z402,(R u82 Z1323 82),Z2331,Z3726⟩,⟨Z616,(R u94 Z1527 94),Z2699,Z3917⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2998,Z4009⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4134 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1186,(R (R Z2191 u47 47) u59 59),Z3517⟩,⟨(R u65 Z449 65),(R (R Z1389 u95 95) u123 123),(R (R (R (R Z2430 u79 79) u103 103) u109 109) u112 112),Z3774⟩,⟨Z643,(R u94 Z1547 94),(R Z2776 u53 53),(R Z3940 u79 79)⟩,⟨Z961,(R u34 Z1910 34),Z3117,Z4028⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4155,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1218,(R Z2221 u123 123),Z3579⟩,⟨Z517,Z1411,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u94 Z716 94),(R u34 (R u1 Z1669 1) 34),(R u127 Z2850 127),(R Z3961 u79 79)⟩,⟨(R u82 Z1000 82),(R u39 Z1971 39),Z3220,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4075,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u117 Z1069 117),(R (R Z2061 u103 103) u112 112),Z3353⟩,⟨(R (R Z350 u79 79) u103 103),Z1280,(R Z2271 u112 112),Z3670⟩,⟨Z593,Z1442,Z2678,Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1795 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4120,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1135,(R u34 Z2134 34),Z3460⟩,⟨(R u1 Z408 1),(R u94 (R u82 Z1332 82) 94),Z2341,Z3756⟩,⟨Z620,(R u94 Z1532 94),(R u117 Z2733 117),Z3922⟩,⟨Z917,(R u98 Z1838 98),Z3015,Z4014⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4139 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1192,Z2197,Z3538⟩,⟨Z459,Z1394,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3791⟩,⟨(R (R Z667 u79 79) u109 109),Z1606,(R u117 Z2783 117),Z3944⟩,⟨Z965,(R u34 Z1922 34),(R (R Z3122 u123 123) u128 128),Z4033⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4163,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1225,Z2230,Z3616⟩,⟨Z524,Z1423,(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64),(R Z3965 u79 79)⟩,⟨(R u82 Z1010 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u127 Z3260 127),(R Z4055 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4061,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1025,(R u39 Z2017 39),Z3321⟩,⟨(R u39 Z310 39),Z1231,Z2241,Z3632⟩,⟨Z542,Z1428,Z2633,Z3861⟩,⟨Z815,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2907 u128 128),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4083 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1088 18),Z2076,Z3397⟩,⟨Z384,(R u18 Z1297 18),(R u61 Z2286 61),Z3688⟩,⟨Z605,(R u61 Z1465 61),Z2683,Z3907⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),Z2977,Z3991⟩⟩,⟨⟨⟨Z186,(R Z4125 u109 109),Z186,Z186⟩,(R Z1176 u95 95),(R u98 Z2154 98),Z3467⟩,⟨(R u65 Z434 65),(R (R Z1366 u31 31) u59 59),Z2354,Z3762⟩,⟨Z626,(R u94 Z1538 94),(R (R u117 Z2748 117) u125 125),(R Z3930 u109 109)⟩,⟨Z948,Z1852,(R (R Z3092 u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4147,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1210,Z2207,Z3545⟩,⟨Z498,Z1401,(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R (R Z697 u16 16) u30 30),(R u94 Z1643 94),Z2794,(R Z3951 u109 109)⟩,⟨(R u18 Z973 18),(R u98 Z1938 98),(R u63 (R u61 Z3137 61) 63),(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4065,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1053 117),Z2025,Z3328⟩,⟨Z317,Z1260,Z2253,Z3639⟩,⟨Z554,Z1433,(R Z2646 u123 123),Z3868⟩,⟨(R (R Z826 u79 79) u112 112),(R u39 Z1765 39),(R u61 Z2919 61),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),Z2106,Z3434⟩,⟨Z397,(R u82 Z1316 82),(R Z2298 u47 47),Z3721⟩,⟨Z613,(R u94 Z1478 94),Z2693,Z3914⟩,⟨(R u82 Z906 82),(R u34 Z1815 34),Z2994,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4130 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1181 u95 95),(R u98 Z2163 98),Z3495⟩,⟨(R u65 Z443 65),Z1375,(R (R Z2377 u109 109) u112 112),Z3769⟩,⟨Z632,(R u94 Z1542 94),Z2753,Z3937⟩,⟨Z952,(R u117 Z1888 117),Z3111,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z244,Z4151,Z244,Z244⟩,Z1214,(R Z2217 u123 123),Z3575⟩,⟨(R Z511 u66 66),Z1406,(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R u94 Z707 94),(R u34 (R u1 Z1663 1) 34),(R u127 Z2841 127),Z3958⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),(R u61 Z3185 61),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,Z2056,Z3339⟩,⟨Z329,Z1273,Z2265,Z3651⟩,⟨Z565,Z1439,Z2655,Z3895⟩,⟨(R u18 (R u1 Z836 1) 18),Z1782,Z2947,Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u94 (R u82 Z1120 82) 94),(R u34 Z2122 34),Z3451⟩,⟨Z403,(R u94 (R u82 Z1325 82) 94),Z2332,Z3729⟩,⟨Z617,(R u94 Z1528 94),(R u117 Z2727 117),Z3918⟩,⟨(R u82 Z912 82),(R u98 Z1829 98),Z3001,Z4010⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4135 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1187,(R (R Z2193 u47 47) u59 59),Z3521⟩,⟨(R u65 Z450 65),(R (R Z1390 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3784⟩,⟨Z650,(R u94 Z1548 94),(R Z2778 u53 53),Z3941⟩,⟨Z962,(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128),Z4030⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4156,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1222,(R Z2222 u123 123),Z3591⟩,⟨Z518,Z1413,Z2594,Z3831⟩,⟨Z719,(R u34 Z1723 34),Z2859,(R Z3962 u79 79)⟩,⟨(R u82 Z1007 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u94 Z3221 94),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4076,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1070,(R (R Z2062 u103 103) u112 112),Z3359⟩,⟨(R (R Z351 u79 79) u103 103),Z1282,(R Z2275 u112 112),Z3680⟩,⟨Z594,Z1443,Z2679,Z3900⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1798 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨Z172,Z4121,Z172,Z172⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3462⟩,⟨(R u1 Z417 1),Z1341,Z2342,Z3758⟩,⟨Z621,(R u94 Z1533 94),(R u117 Z2736 117),Z3923⟩,⟨Z934,(R u98 Z1839 98),Z3016,Z4015⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4140 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1197,Z2198,Z3539⟩,⟨Z460,Z1395,Z2488,Z3792⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R Z1628 u30 30) u31 31) u64 64),(R u117 Z2787 117),Z3945⟩,⟨Z966,(R u34 Z1923 34),(R u63 (R u61 Z3125 61) 63),Z4034⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4164,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1226,Z2233,Z3617⟩,⟨Z529,Z1424,(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1737 98),(R (R Z2884 u55 55) u64 64),(R Z3966 u79 79)⟩,⟨(R u82 Z1011 82),Z2011,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4056 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4062,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,(R u39 Z2019 39),Z3324⟩,⟨Z314,Z1235,Z2242,Z3633⟩,⟨Z546,Z1429,(R Z2641 u123 123),Z3863⟩,⟨Z817,Z1746,(R Z2909 u128 128),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4085 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),Z2077,Z3399⟩,⟨Z388,(R u18 Z1302 18),(R u61 Z2293 61),Z3706⟩,⟨Z608,(R u61 Z1466 61),Z2690,(R Z3908 u109 109)⟩,⟨(R u82 Z901 82),(R u34 Z1810 34),Z2978,Z3995⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4126 u109 109),(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1177 u95 95),(R u98 Z2157 98),Z3488⟩,⟨(R u65 Z437 65),(R (R Z1367 u31 31) u59 59),Z2374,Z3763⟩,⟨Z627,(R u94 Z1539 94),(R (R u117 Z2750 117) u125 125),(R Z3931 u112 112)⟩,⟨Z949,(R u39 Z1854 39),(R (R Z3093 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4148,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1211,Z2209,Z3559⟩,⟨Z501,Z1402,(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨(R u94 Z700 94),(R u94 Z1644 94),Z2805,(R Z3952 u112 112)⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),(R u63 (R u61 Z3140 61) 63),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,Z2026,Z3333⟩,⟨(R u39 Z318 39),Z1262,Z2257,Z3641⟩,⟨Z558,Z1436,Z2647,Z3874⟩,⟨(R (R Z827 u79 79) u112 112),Z1770,(R u61 Z2929 61),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4101,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 (R u82 Z1113 82) 94),(R (R Z2112 u97 97) u109 109),Z3437⟩,⟨Z400,(R u94 (R u82 Z1319 82) 94),Z2329,Z3722⟩,⟨Z614,(R u94 Z1479 94),Z2696,Z3915⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),Z2995,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4131 u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1182,Z2166,Z3496⟩,⟨(R u65 Z446 65),Z1381,(R (R Z2378 u109 109) u112 112),Z3771⟩,⟨Z633,(R u94 Z1545 94),Z2767,Z3938⟩,⟨Z953,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3112,Z4026⟩⟩,⟨⟨⟨Z249,Z4152,Z249,Z249⟩,Z1215,(R Z2219 u123 123),Z3577⟩,⟨Z512,Z1407,(R u98 (R u82 Z2583 82) 98),Z3828⟩,⟨(R u94 Z709 94),(R u34 (R u1 Z1666 1) 34),(R u127 (R u117 Z2843 117) 127),Z3959⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),Z3194,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4072,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u117 Z1064 117),(R (R Z2058 u103 103) u112 112),Z3341⟩,⟨Z332,Z1274,Z2269,Z3661⟩,⟨(R Z588 u16 16),Z1440,Z2664,Z3896⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,Z2948,Z3982⟩⟩,⟨⟨⟨Z139,Z4117,Z139,Z139⟩,(R u82 Z1121 82),(R u34 Z2128 34),Z3452⟩,⟨Z404,(R u82 Z1329 82),Z2333,Z3733⟩,⟨Z618,(R u94 Z1529 94),(R u117 Z2730 117),(R Z3919 u79 79)⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),Z3003,Z4012⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4137 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1190,(R (R Z2195 u47 47) u59 59),Z3524⟩,⟨(R u65 Z452 65),(R (R Z1392 u95 95) u123 123),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3787⟩,⟨Z652,(R u94 Z1551 94),(R u117 Z2781 117),Z3942⟩,⟨Z963,(R u34 Z1917 34),(R (R Z3119 u123 123) u128 128),Z4031⟩⟩,⟨⟨⟨Z275,Z4157,Z275,Z275⟩,Z1223,Z2223,Z3613⟩,⟨Z519,Z1414,(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u64 64),(R Z3963 u79 79)⟩,⟨(R u82 Z1008 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u94 Z3223 94),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4077,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),Z2064,Z3375⟩,⟨Z353,Z1285,(R u61 Z2282 61),Z3683⟩,⟨Z597,Z1445,Z2680,Z3901⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,(R (R Z2961 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨Z177,Z4122,Z177,Z177⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3463⟩,⟨(R u1 Z420 1),Z1349,Z2343,Z3759⟩,⟨Z622,(R u94 Z1534 94),(R u117 Z2739 117),Z3924⟩,⟨Z935,(R u98 Z1840 98),Z3017,Z4016⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4141,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1200,Z2200,Z3540⟩,⟨Z471,Z1397,(R Z2513 u53 53),Z3795⟩,⟨Z671,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R u117 Z2788 117),Z3946⟩,⟨Z967,(R u98 Z1932 98),(R u63 (R u61 Z3127 61) 63),Z4035⟩⟩,⟨⟨⟨Z300,Z4165,Z300,Z300⟩,Z1227,Z2235,Z3618⟩,⟨Z531,Z1425,Z2621,Z3854⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1739 98),Z2898,(R Z3967 u79 79)⟩,⟨(R u82 Z1012 82),(R u39 Z2013 39),Z3317,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4063,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1048 u53 53),(R u39 Z2020 39),Z3325⟩,⟨(R u39 Z315 39),Z1236,Z2247,Z3635⟩,⟨Z547,Z1430,(R Z2642 u123 123),Z3864⟩,⟨Z820,(R u39 Z1752 39),(R Z2910 u128 128),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4091,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),Z2089,Z3412⟩,⟨Z394,(R u18 Z1303 18),(R u61 Z2295 61),Z3716⟩,⟨Z610,(R u61 Z1467 61),Z2691,(R Z3909 u112 112)⟩,⟨(R u82 Z902 82),(R u34 Z1813 34),Z2990,Z3996⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4127 u109 109),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1179 u95 95),(R u98 Z2160 98),Z3491⟩,⟨(R u65 Z440 65),Z1369,Z2375,Z3764⟩,⟨Z630,(R u94 Z1540 94),(R (R u117 Z2751 117) u125 125),Z3934⟩,⟨Z950,(R u39 Z1867 39),(R (R Z3094 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4149,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1212,Z2211,Z3560⟩,⟨(R Z509 u66 66),Z1403,(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨(R u94 Z703 94),(R u94 Z1646 94),(R u127 (R u117 Z2834 117) 127),Z3953⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z3177,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4069 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1058 117),Z2031,Z3335⟩,⟨(R u39 Z319 39),Z1265,Z2258,Z3642⟩,⟨(R Z559 u79 79),Z1437,Z2652,Z3875⟩,⟨(R (R Z828 u79 79) u112 112),Z1780,(R u61 Z2930 61),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4114 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),(R (R Z2115 u97 97) u109 109),Z3445⟩,⟨Z401,(R u82 Z1322 82),Z2330,Z3724⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),Z2697,Z3916⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),Z2997,Z4006⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4132 u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1184,Z2170,Z3505⟩,⟨(R u65 Z447 65),(R Z1388 u95 95),(R (R Z2379 u109 109) u112 112),Z3773⟩,⟨Z634,(R u94 Z1546 94),Z2768,Z3939⟩,⟨Z960,Z1905,Z3113,Z4027⟩⟩,⟨⟨⟨Z261,Z4154,Z261,Z261⟩,Z1217,(R Z2220 u123 123),Z3578⟩,⟨Z513,Z1410,(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R u94 Z714 94),(R u34 (R u1 Z1668 1) 34),(R u127 (R u117 Z2847 117) 127),Z3960⟩,⟨(R u82 Z999 82),Z1955,(R (R Z3203 u30 30) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4073,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u117 Z1065 117),(R (R Z2059 u103 103) u112 112),Z3351⟩,⟨(R (R Z348 u79 79) u103 103),Z1277,(R Z2270 u112 112),Z3665⟩,⟨(R Z590 u16 16),Z1441,Z2673,(R Z3897 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1794 u97 97) u103 103),Z2958,Z3983⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,Z1129,(R u34 Z2132 34),Z3458⟩,⟨Z405,(R u94 (R u82 Z1331 82) 94),Z2339,Z3745⟩,⟨Z619,(R u94 Z1530 94),(R u117 Z2732 117),Z3921⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),Z3004,Z4013⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4138 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1191,(R (R Z2196 u47 47) u59 59),Z3536⟩,⟨Z455,(R (R Z1393 u95 95) u123 123),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3789⟩,⟨(R (R Z666 u79 79) u109 109),(R u94 Z1552 94),(R u117 Z2782 117),Z3943⟩,⟨Z964,(R u34 Z1918 34),(R (R Z3120 u123 123) u128 128),Z4032⟩⟩,⟨⟨⟨Z288,Z4162,Z288,Z288⟩,Z1224,Z2229,Z3614⟩,⟨Z522,Z1421,(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨(R (R Z746 u16 16) u47 47),(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),(R Z3964 u79 79)⟩,⟨(R u82 Z1009 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3224 u125 125) u128 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4078,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1082 18),Z2065,Z3378⟩,⟨(R Z377 u16 16),Z1286,(R u61 Z2284 61),Z3684⟩,⟨Z598,Z1446,Z2681,Z3902⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1800 34),(R (R Z2964 u123 123) u125 125),Z3987⟩⟩,⟨⟨⟨Z184,Z4123,Z184,Z184⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3464⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),Z2344,Z3760⟩,⟨Z624,(R u94 Z1535 94),(R u117 Z2745 117),Z3925⟩,⟨Z937,(R u98 Z1841 98),Z3071,Z4017⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4145,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1202,Z2201,Z3542⟩,⟨(R Z483 u2 2),Z1398,(R u117 Z2525 117),Z3799⟩,⟨(R (R Z694 u16 16) u30 30),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R u117 Z2789 117),Z3947⟩,⟨Z969,(R u98 Z1936 98),(R u63 (R u61 Z3128 61) 63),Z4036⟩⟩,⟨⟨⟨Z308,Z4166,Z308,Z308⟩,Z1228,Z2236,Z3619⟩,⟨Z536,Z1426,Z2623,Z3858⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1740 98),Z2901,(R Z3970 u79 79)⟩,⟨Z1021,(R u39 Z2014 39),Z3318,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
