import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s1768377 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68727060930605) (lf 141838208024582) (lf 141838208024582)) (node (lf 120409073885339) (lf 3178789) (lf 120409073885339) (lf 120409073885339)) (node (lf 100617260679318) (lf 1245208) (lf 100617260679318) (lf 100617260679318)) (lf 1728595)) (node (node (lf 11476787339) (lf 13577380161131920359472) (lf 11476787339) (lf 11476787339)) (node (lf 2214830105) (lf 3293509) (lf 2214830105) (lf 2214830105)) (node (lf 11584834534455804051482) (lf 119858981978166) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 118761685926038)) (node (node (lf 14161207443) (lf 13872528070710125199448) (lf 14161207443) (lf 14161207443)) (node (lf 128654538793098) (lf 3424615) (lf 128654538793098) (lf 128654538793098)) (node (lf 516143) (lf 138552290541646) (lf 516143) (lf 516143)) (lf 120960977617098)) (node (node (lf 14429642887) (lf 1056863) (lf 14429642887) (lf 14429642887)) (node (lf 63225878470707) (lf 3359103) (lf 63225878470707) (lf 63225878470707)) (node (lf 128656686538890) (lf 138554169589866) (lf 128656686538890) (lf 128656686538890)) (lf 1769680))) (node (node (node (lf 9799024774) (lf 1974447) (lf 9799024774) (lf 9799024774)) (node (lf 14698111115) (lf 3522863) (lf 14698111115) (lf 14698111115)) (node (lf 8120639543) (lf 1277980) (lf 8120639543) (lf 8120639543)) (lf 133605361344659)) (node (node (lf 43433863553039) (lf 1666395641519685682) (lf 43433863553039) (lf 43433863553039)) (node (lf 1368103) (lf 3408215) (lf 1368103) (lf 1368103)) (node (lf 102816283967642) (lf 136351656640566) (lf 102816283967642) (lf 102816283967642)) (lf 66526426882133)) (node (node (lf 10201768082) (lf 2040024) (lf 10201768082) (lf 10201768082)) (node (lf 11142112670088899674150) (lf 3408241) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 11806492702015303843872) (lf 1785946) (lf 11806492702015303843872) (lf 11806492702015303843872)) (lf 1810525)) (node (node (lf 972861642219094152) (lf 8658067569) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 133603213598867) (lf 3473791) (lf 133603213598867) (lf 133603213598867)) (lf 12322848423588720623686) (lf 1892455))) (node (node (node (lf 11208351879) (lf 1892559) (lf 11208351879) (lf 11208351879)) (node (lf 121506572230805) (lf 3391803) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120639529) (lf 113261375242286) (lf 8120639529) (lf 8120639529)) (lf 48934106488855)) (node (node (lf 11745222795) (lf 16309174450) (lf 11745222795) (lf 11745222795)) (node (lf 127005875298439) (lf 3391835) (lf 127005875298439) (lf 127005875298439)) (node (lf 8389107757) (lf 128655343566906) (lf 8389107757) (lf 8389107757)) (lf 14564384921)) (node (node (lf 10268893331) (lf 68727329366109) (lf 10268893331) (lf 10268893331)) (node (lf 11745419407) (lf 3424627) (lf 11745419407) (lf 11745419407)) (node (lf 56630151028807) (lf 136354072559706) (lf 56630151028807) (lf 56630151028807)) (lf 16980353181)) (node (node (lf 1269787) (lf 1056881) (lf 1269787) (lf 1269787)) (node (lf 4094107701) (lf 85771570872336) (lf 4094107701) (lf 4094107701)) (lf 13893165199) (lf 15503769766))) (node (node (node (lf 13356032135) (lf 1974385) (lf 13356032135) (lf 13356032135)) (node (lf 1261718) (lf 3440961) (lf 1261718) (lf 1261718)) (node (lf 16644513974) (lf 131953073193006) (lf 16644513974) (lf 16644513974)) (lf 12617996332616565440534)) (node (node (lf 114908697059465) (lf 68727597867093) (lf 114908697059465) (lf 114908697059465)) (node (lf 1400875) (lf 3318163) (lf 1400875) (lf 1400875)) (node (lf 16912982202) (lf 119860592590926) (lf 16912982202) (lf 16912982202)) (lf 12765570287955625001034)) (node (node (lf 12282159251) (lf 14020102025498287898684) (lf 12282159251) (lf 12282159251)) (node (lf 62125695688721) (lf 3187075) (lf 62125695688721) (lf 62125695688721)) (node (lf 126457663250566) (lf 1966192) (lf 126457663250566) (lf 126457663250566)) (lf 6376054863)) (node (node (lf 10537361547) (lf 3482023) (lf 10537361547) (lf 10537361547)) (node (lf 11437260579666835849238) (lf 1179664) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16174948559) (lf 1630362445917470794)))) (node (node (node (node (lf 1138823) (lf 1974507) (lf 1138823) (lf 1138823)) (node (lf 12550627475) (lf 3309861) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 136349643374616) (lf 1515577) (lf 1515577)) (lf 63228026216531)) (node (node (lf 13624270987) (lf 16174940336) (lf 13624270987) (lf 13624270987)) (node (lf 2214830097) (lf 3408207) (lf 2214830097) (lf 2214830097)) (node (lf 103916399648923) (lf 1490998) (lf 103916399648923) (lf 103916399648923)) (lf 118761685827734)) (node (node (lf 12013756563) (lf 13872528070710125199416) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 3391851) (lf 3288703019) (lf 3288703019)) (node (lf 4228309039) (lf 119861129461846) (lf 4228309039) (lf 4228309039)) (lf 120960977617050)) (node (node (lf 14429905047) (lf 778303) (lf 14429905047) (lf 14429905047)) (node (lf 102816619585683) (lf 3383707) (lf 102816619585683) (lf 102816619585683)) (node (lf 128657491845258) (lf 136355548954736) (lf 128657491845258) (lf 128657491845258)) (lf 63229100089443))) (node (node (node (lf 9597689991) (lf 1925351) (lf 9597689991) (lf 9597689991)) (node (lf 14698373275) (lf 3424567) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136297) (lf 138548935098396) (lf 66524279136297) (lf 66524279136297)) (lf 119861130453138)) (node (node (lf 9731956875) (lf 1666395090623021106) (lf 9731956875) (lf 9731956875)) (node (lf 56628540153895) (lf 3424599) (lf 56628540153895) (lf 56628540153895)) (node (lf 1548349) (lf 113262180548666) (lf 1548349) (lf 1548349)) (lf 66526426882121)) (node (node (lf 10470203538) (lf 2039992) (lf 10470203538) (lf 10470203538)) (node (lf 11142112670088899674126) (lf 3457393) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 11806492702015035408416) (lf 126458467762266) (lf 11806492702015035408416) (lf 11806492702015035408416)) (lf 68725718605853)) (node (node (lf 972878684850667668) (lf 1056893) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 102266796662930) (lf 3506559) (lf 102266796662930) (lf 102266796662930)) (lf 12322848423038629232654) (lf 1612345848116297798))) (node (node (node (lf 13355835527) (lf 1892527) (lf 13355835527) (lf 13355835527)) (node (lf 990895282651873428) (lf 3522875) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8120639513) (lf 117659421818926) (lf 8120639513) (lf 8120639513)) (lf 12617996333166656897094)) (node (node (lf 13892706443) (lf 16309174450) (lf 13892706443) (lf 13892706443)) (node (lf 126455515504774) (lf 3440987) (lf 126455515504774) (lf 126455515504774)) (node (lf 8389107741) (lf 131953878499386) (lf 8389107741) (lf 8389107741)) (lf 16711884953)) (node (node (lf 10268893319) (lf 14020102025498824900700) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 3375481) (lf 1450033) (lf 1450033)) (node (lf 56630687948871) (lf 138553095848026) (lf 56630687948871) (lf 56630687948871)) (lf 138553297944732)) (node (node (lf 50031738707987) (lf 3162371) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 95667175669776) (lf 1499191) (lf 1499191)) (lf 936862535504150670) (lf 66528037642343))) (node (node (node (lf 9664798854) (lf 13577380161132188991568) (lf 9664798854) (lf 9664798854)) (node (lf 1261710) (lf 3473729) (lf 1261710) (lf 1261710)) (node (lf 16644513944) (lf 102266795671606) (lf 16644513944) (lf 16644513944)) (lf 119311441748167)) (node (node (lf 10403094675) (lf 68727597867061) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 3514795) (lf 58827831894059) (lf 58827831894059)) (node (lf 16912982172) (lf 1687630) (lf 16912982172) (lf 16912982172)) (lf 12765570287955625000986)) (node (node (lf 14429642899) (lf 2072796) (lf 14429642899) (lf 14429642899)) (node (lf 7583703081) (lf 3375485) (lf 7583703081) (lf 7583703081)) (node (lf 5973352521) (lf 1982578) (lf 5973352521) (lf 5973352521)) (lf 14832836817)) (node (node (lf 12550643867) (lf 3547567) (lf 12550643867) (lf 12550643867)) (node (lf 101167352135846) (lf 131951059927056) (lf 101167352135846) (lf 101167352135846)) (lf 14027448465) (lf 1630362445917470762)))) (node (node (node (node (lf 1204359) (lf 1974503) (lf 1204359) (lf 1204359)) (node (lf 14698111123) (lf 3326245) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136309) (lf 102265050841116) (lf 66524279136309) (lf 66524279136309)) (lf 133605361377491)) (node (node (lf 13624369291) (lf 1990771) (lf 13624369291) (lf 13624369291)) (node (lf 2214797329) (lf 3440975) (lf 2214797329) (lf 2214797329)) (node (lf 103366643826842) (lf 126456051843126) (lf 103366643826842) (lf 103366643826842)) (lf 118211594469526)) (node (node (lf 14161240211) (lf 13872528070710125068344) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 3457387) (lf 4094042157) (lf 4094042157)) (node (lf 11806492702015303909424) (lf 1753174) (lf 11806492702015303909424) (lf 11806492702015303909424)) (lf 120960977551514)) (node (node (lf 118209782145159) (lf 210015311609918) (lf 118209782145159) (lf 118209782145159)) (node (lf 133603213631667) (lf 3408255) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241787981) (lf 138554572243056) (lf 6241787981) (lf 6241787981)) (lf 194621209362531))) (node (node (node (lf 13355786375) (lf 1925327) (lf 13355786375) (lf 13355786375)) (node (lf 51129505521691) (lf 3522871) (lf 51129505521691) (lf 51129505521691)) (node (lf 66524279136281) (lf 100067235512366) (lf 66524279136281) (lf 66524279136281)) (lf 133055269986450)) (node (node (lf 9731956871) (lf 1990866) (lf 9731956871) (lf 9731956871)) (node (lf 56628540203047) (lf 3490135) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094124061) (lf 119859250413626) (lf 4094124061) (lf 4094124061)) (lf 66526426882073)) (node (node (lf 1237015) (lf 16711876792) (lf 1237015) (lf 1237015)) (node (lf 11142112670088899641358) (lf 3482023) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 178126521466952) (lf 128657491050586) (lf 178126521466952) (lf 178126521466952)) (lf 16980353243)) (node (node (lf 972878684850667656) (lf 8658034801) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 133053122240658) (lf 3539327) (lf 133053122240658) (lf 133053122240658)) (lf 14027448523) (lf 1612345848116297766))) (node (node (node (lf 11208417415) (lf 1695919) (lf 11208417415) (lf 11208417415)) (node (lf 990895282651873420) (lf 3375425) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 136901614297241) (lf 119858445107246) (lf 136901614297241) (lf 136901614297241)) (lf 12617996333166656897046)) (node (node (lf 11745222791) (lf 68727597867123) (lf 11745222791) (lf 11745222791)) (node (lf 3288670247) (lf 3473755) (lf 3288670247) (lf 3288670247)) (node (lf 139100906021021) (lf 138550948364346) (lf 139100906021021) (lf 139100906021021)) (lf 136354006220952)) (node (node (lf 12282175639) (lf 14020102025498824900668) (lf 12282175639) (lf 12282175639)) (node (lf 3288719377) (lf 3424633) (lf 3288719377) (lf 3288719377)) (node (lf 118211393151111) (lf 1884262) (lf 118211393151111) (lf 118211393151111)) (lf 6376087639)) (node (node (lf 50031738707979) (lf 3350935) (lf 50031738707979) (lf 50031738707979)) (node (lf 11437260579666835947558) (lf 113259361976336) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1712209) (lf 66528037642281))) (node (node (node (lf 13624254603) (lf 13577380161132188991536) (lf 13624254603) (lf 13624254603)) (node (lf 1228942) (lf 3522881) (lf 1228942) (lf 1228942)) (node (lf 1531963) (lf 113261912113206) (lf 1531963) (lf 1531963)) (lf 119311441748119)) (node (node (lf 14161191059) (lf 2039929) (lf 14161191059) (lf 14161191059)) (node (lf 102816082649227) (lf 3342691) (lf 102816082649227) (lf 102816082649227)) (node (lf 516155) (lf 128656685744206) (lf 516155) (lf 516155)) (lf 12765570287955624935450)) (node (node (lf 118209782145171) (lf 2072764) (lf 118209782145171) (lf 118209782145171)) (node (lf 7583703057) (lf 3391869) (lf 7583703057) (lf 7583703057)) (node (lf 1663051) (lf 2031736) (lf 1663051) (lf 1663051)) (lf 1802456)) (node (node (lf 14698127515) (lf 3383707) (lf 14698127515) (lf 14698127515)) (node (lf 101167352135830) (lf 85772107743256) (lf 101167352135830) (lf 101167352135830)) (lf 16174948497) (lf 68727060930667)))) (node (node (node (node (lf 1204363) (lf 1974479) (lf 1204363) (lf 1204363)) (node (lf 12550627467) (lf 3359023) (lf 12550627467) (lf 12550627467)) (node (lf 3825655833) (lf 113260167282716) (lf 3825655833) (lf 3825655833)) (lf 133605092909203)) (node (node (lf 1171471) (lf 1666395641519816786) (lf 1171471) (lf 1171471)) (node (lf 160532187676712) (lf 3457359) (lf 160532187676712) (lf 160532187676712)) (node (lf 103366643761306) (lf 128655075131446) (lf 103366643761306) (lf 103366643761306)) (lf 1777753)) (node (node (lf 14161436819) (lf 13872528070709319761976) (lf 14161436819) (lf 14161436819)) (node (lf 1433647) (lf 3375473) (lf 1433647) (lf 1433647)) (node (lf 11806492702015303909408) (lf 128657222615126) (lf 11806492702015303909408) (lf 11806492702015303909408)) (lf 120410617757850)) (node (node (lf 48929945346069) (lf 8658067577) (lf 48929945346069) (lf 48929945346069)) (node (lf 133602945163411) (lf 3441023) (lf 133602945163411) (lf 133602945163411)) (node (lf 1695823) (lf 138555109113976) (lf 1695823) (lf 1695823)) (lf 194621209395299))) (node (node (node (lf 10134610055) (lf 1925295) (lf 10134610055) (lf 10134610055)) (node (lf 85837127663781805736280084) (lf 3359035) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8120639541) (lf 102266258800686) (lf 8120639541) (lf 8120639541)) (lf 133055538421906)) (node (node (lf 11745239183) (lf 1990834) (lf 11745239183) (lf 11745239183)) (node (lf 100617059360903) (lf 3359067) (lf 100617059360903) (lf 100617059360903)) (node (lf 8389107771) (lf 1523770) (lf 8389107771) (lf 8389107771)) (lf 16711885015)) (node (node (lf 47832446984199) (lf 2072701) (lf 47832446984199) (lf 47832446984199)) (node (lf 11745452175) (lf 3539313) (lf 11745452175) (lf 11745452175)) (node (lf 1630279) (lf 131956025983066) (lf 1630279) (lf 1630279)) (lf 14832853149)) (node (node (lf 972878684850651272) (lf 1056889) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 133053390676114) (lf 83572547584016) (lf 133053390676114) (lf 133053390676114)) (lf 114912858267791) (lf 1612345848116068390))) (node (node (node (lf 13355901063) (lf 1080992568866095278) (lf 13355901063) (lf 13355901063)) (node (lf 10335993998) (lf 3408193) (lf 10335993998) (lf 10335993998)) (node (lf 12416630936) (lf 1425454) (lf 12416630936) (lf 12416630936)) (lf 12617996333166656798742)) (node (node (lf 13892706439) (lf 66528306159669) (lf 13892706439) (lf 13892706439)) (node (lf 3825606697) (lf 3539291) (lf 3825606697) (lf 3825606697)) (node (lf 12685099164) (lf 117661569302606) (lf 12685099164) (lf 12685099164)) (lf 1794139)) (node (node (lf 14429659287) (lf 14020102025498824769596) (lf 14429659287) (lf 14429659287)) (node (lf 7583703087) (lf 3449251) (lf 7583703087) (lf 7583703087)) (node (lf 127008023044231) (lf 1917034) (lf 127008023044231) (lf 127008023044231)) (lf 6376087631)) (node (node (lf 10537361555) (lf 3449251) (lf 10537361555) (lf 10537361555)) (node (lf 11437260579666835947542) (lf 117657408552976) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62127843434513) (lf 1925227))) (node (node (node (lf 10403045515) (lf 13577380161132188794928) (lf 10403045515) (lf 10403045515)) (node (lf 10335993998) (lf 3547567) (lf 10335993998) (lf 10335993998)) (node (lf 11584834534455804051498) (lf 117659958689846) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 118761685926086)) (node (node (lf 12013723795) (lf 66527500640313) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022219) (lf 3359079) (lf 129205167022219) (lf 129205167022219)) (node (lf 516151) (lf 131955220676686) (lf 516151) (lf 516151)) (lf 121510733373595)) (node (node (lf 12282159239) (lf 16980345020) (lf 12282159239) (lf 12282159239)) (node (lf 1466419) (lf 3416479) (lf 1466419) (lf 1466419)) (node (lf 58829979639883) (lf 2064508) (lf 58829979639883) (lf 58829979639883)) (lf 1802448)) (node (node (lf 120407060603019) (lf 3522845) (lf 120407060603019) (lf 120407060603019)) (node (lf 101167352037526) (lf 100065759117336) (lf 101167352037526) (lf 101167352037526)) (lf 131955422773392) (lf 68727060930637)))))
set_option maxRecDepth 65536 in
private def p1768377 : Prog := (q (q (q (q (q (q (q (q (w 0xbce06e80d705e5 0x6821b4c2e3057d 0xb8c14a436b80ae 0xa7613d829c86db) (w 0xa6416ac2d705a9 0xdc606e814a86df 0xdce0a0813f0619 0x68a120c1f30481)) (q (w 0xbac132437580c2 0x9f4170826486ef 0xb4a1bdc2d306f3 0xb8c147437d86d2) (w 0xa8415c8282851f 0x9120a6c14d014e 0xdec120428386f6 0xa1e1b682868483))) (q (q (w 0xbb2150c2e3058d 0xc6a15cc26504f6 0xc3a1bfc13d027e 0x221c0c141027a) (w 0x18c04f40e981d2 0xe1608480f48707 0xafa1c3c12f0289 0xa3c14a42a18542)) (q (w 0x9360d9824c857f 0x2621c4c0570139 0xc4004438b80ae 0x6c402b8068871b) (w 0xe3e1c6830c80d3 0xa9a1c8c13d0291 0x9dc14542a7859a 0xb7416f829684ef)))) (q (q (q (w 0xa5e17182ae8517 0x1e400442e385b6 0xb9c132439380ee 0xae615c828c85cf) (w 0xd0e0eb81d90685 0xd221cac13704b9 0x221cbc34503aa 0x9121ccc0850112)) (q (w 0x73412d436f86de 0xaae16b82aa8737 0xa92144c27b0511 0xb72152c1970556) (w 0xcc04d439d85be 0x29c13a8284873f 0xa16018809a84eb 0x20c1d0c0510131))) (q (q (w 0x21c04180088747 0xe9e018809e874b 0x21404c43a9810e 0xac616f82b08757) (w 0xeb60dd82a98552 0xc2e097812d0615 0x9940a4836d05c1 0x7ba1b6c13305c3)) (q (w 0xa8411041ef83e6 0xec048804a8543 0xbae15d82ea8077 0xb421d7c2790595) (w 0xa2c0a342d185ae 0xb4c123428b84ae 0xafe15f812085a7 0xb6413943b1828e))))) (q (q (q (q (w 0x605380010502 0x8a2053c39d0591 0x4241814273846a 0x22c0e14281820e) (w 0x9ee13d82928593 0x27a149c23504ad 0xdc04e42d9809a 0xb4e0f982d28607)) (q (w 0xec213cc2790535 0xec61318261025a 0xb1213cc2790595 0xb7c16142c5859a) (w 0xb2e01b80088587 0xb36131826106e1 0xbcc18c80d505f5 0xbee0fe825885e7))) (q (q (w 0x87a18cc1590349 0xb5c160421f83fa 0xb5e1be81ec8583 0x6b611a81ad0489) (w 0xd22122c0b30201 0x9621b8c33b03ae 0x7b213ec27d05b6 0x9840f980ad0542)) (q (w 0xa86015809a83db 0xd0c19c81d5066d 0xd140ec833a866f 0xd0e00780088673) (w 0xd1e19e81d9068d 0xbd617b81d905e9 0xbde18881d90625 0xbcc10382f501aa)))) (q (q (q (w 0xdf6019809c8627 0xa0a15fc2bf0721 0xac41724283846a 0xece13281b90723) (w 0x70c0e0802502c1 0x9ac09981468383 0x9bc1b78146876b 0x6e413e82ae86df)) (q (w 0xabe0fe81f884fb 0x872172c2e504c9 0x39411743b781b6 0xee603d809a81cb) (w 0x26a0fac1f5076d 0xae407b43b780fa 0xba617482648573 0xbae13282eb0559))) (q (q (w 0xb7416fc2df05c9 0xeee019809e85bb 0xa32156c2bb0559 0x5c0d0428d853e) (w 0x5640cf4017833e 0x540594017802e 0x7aa00ac0fb01fa 0x10407e41eb83e6)) (q (w 0xa4616f82908577 0x48216fc17503bd 0xe440dd41218522 0x54c0b4429184ca) (w 0xef603880988723 0xefe04c801f0139 0xe1a1e0c0330595 0x4fc1c24387827a)))))) (q (q (q (q (q (w 0xdb6135836c870b 0x9fa132c2ed04c9 0x9ac1c3427f853e 0xbb60af8390853f) (w 0x8ba151c2b10545 0x5321c3c18b008e 0x104122415b82b6 0xde414a4391800a)) (q (w 0x62a1e2c14b0787 0x84060418b8082 0xf1e06f822e8183 0x9f2151c2a30371) (w 0x51a13ec1fd02be 0x16400441478786 0xb404e43c380be 0xf2e02f809c8793))) (q (q (w 0x53610081ff0299 0x7fe089812f06dd 0xf360a582790441 0x6921c8c0470721) (w 0x57c1d940138026 0x67c020818e8767 0x22c04c40418346 0xf3e0768128833f)) (q (w 0xa7a1e8c2950295 0x64a14fc0db0222 0x36c0a243d382a6 0x8ec11c814d0222) (w 0x71206dc25904ae 0x634003804502c2 0x37411041c18382 0xf5607781008473)))) (q (q (q (w 0x89e17382d1044d 0x8e21ebc0e30201 0x60c1e94239858e 0xef2175c2eb07a7) (w 0x62411943bd809a 0xe1e1c3822c8467 0x91a0d0c1870341 0x60c0ca437b86f6)) (q (w 0x64e0c18192832b 0x2621ecc23506dd 0xde416943db80b2 0x6e4154819885a7) (w 0xf7e05e812687bb 0xca20d1c1b10345 0x2fc09443298226 0x64c0c183ac87c3))) (q (q (w 0xd0e01f83428327 0xeaa1d6c03f0011 0x2f41e743ab80b6 0xb3605282cc817b) (w 0x26201bc0370795 0x22404d43e380b6 0xf9e05983d487cb 0xd72114c0e10451)) (q (w 0x3640f643e98496 0x3d607080f481b3 0x3220f6c21106a9 0x441ea40c9850e) (w 0x17c1d6428787ce 0x2621f5c0ff01f6 0x3f602c80fd0086 0x2620bbc1770441))))) (q (q (q (q (w 0x22c093422180f6 0xe8e1d1832e87db 0x14c1f7c0350139 0xe8604283a087e3) (w 0x14c028838f0135 0x4fc0a0809900aa 0xc6c1f883a480a3 0x14409f813d06e6)) (q (w 0xfc6041832e8637 0xfba1f9c0350011 0x240a0831700aa 0x4f41f8832f010e) (w 0x272028c31b00a2 0xcba18dc1010022 0x84c18c43f1827a 0x9d415e81e487eb))) (q (q (w 0x26c03083a483cb 0xfe61f883f7813a 0xe321f1c08307c5 0xfc41f183f9006a) (w 0xc9e09f8326871b 0x31c01a813f071d 0xe3e1f183f7018f 0xc5a1f8c0470251)) (q (w 0xb400443f78282 0xe341fb43f98056 0x98c151816a871b 0x26c010812682d7) (w 0xd0c09242a3810e 0x26a151c2a30136 0xc921a1c373018e 0x4fc1914325827e)))) (q (q (q (w 0x5d40d381e087f7 0xa9c1558169032e 0x57c0de82b50566 0x854192831d02a6) (w 0xc9c02682630426 0x22c190809d041e 0xdcc038838f063e 0x54c15282ec82d3)) (q (w 0x854109831d064a 0x7740ef81a702ea 0x83c19381690392 0xc7c190809d009a) (w 0xdcc1c7808b04c6 0xd0c1b980c7027e 0x31c041809a818f 0x20c067812882d3))) (q (q (w 0x5a61b98169018e 0x20c0b4803f0131 0x5940ad40c7818e 0x86c06280b701e2) (w 0x9a410e825504a6 0x3160af81bc816f 0x562078c0810385 0x5660c78041000a)) (q (w 0x3fc07d803f01dd 0x3ee1d28382807f 0x56e10a813f0639 0x87a0b2c19d0315) (w 0x99c149416984d2 0x65e13482fa8317 0xf4a0cac1d50329 0x75c175419d83ae))))))) (q (q (q (q (q (q (w 0x86e1368240837b 0xa2a10ec2670505 0x7541ee421f84d6 0xa0e10a83f48483) (w 0xeca05ec0070179 0x7540c9428b83ae 0x940df81628327 0x4e0078012804b)) (q (w 0xcd40dfc133043d 0x9e01382d883ab 0x2ce07780050165 0x262077c07707b5) (w 0x2bc004405580aa 0xbc04e429387d6 0xa9e02c809e854b 0xd741ad823506bd))) (q (q (w 0x90e0f9824285b3 0x5a20c2c1850459 0x5a2053c197014e 0x3c07f42eb875e) (w 0xb740c540118022 0x38407b418b84ce 0x3d609e80f481ef 0xe12090c13d0241)) (q (w 0x26213bc277078e 0x60c11442ed801e 0xe601c801a8453 0xbee138826f06c5) (w 0x26218ec1090789 0xc7e03d82a38546 0x792192c225007d 0x26a0f2c2350476)))) (q (q (q (w 0x1e4150402f805e 0x5de06e8176864f 0x90a1a1c0e10241 0x2ec08f424384da) (w 0x8ae0f1822a870b 0x49214dc2eb0535 0xca417f42eb8276 0x8b41ad42818502)) (q (w 0x1ae025806a85ff 0xca619e81fd067d 0xcf6191810906b9 0xca61a0832904b1) (w 0x3fc0d280190631 0x54059803e8033 0xfe0cb834e802b 0xfaa015c02b07c9))) (q (q (w 0xf22059c0090162 0x2141ed433f80be 0x2e0058038810b 0xcba01cc15b06e5) (w 0x4f408f4135826a 0x56e1388176823f 0x36a0bbc13f0639 0x4f407b40db84e2)) (q (w 0x3160eb80c481ef 0x5da0ebc13d0709 0x63c009417784de 0x3f400880088027) (w 0x18c04c809d003e 0xcb40e58304803f 0xc76071800881fb 0x2da037c01b00dd))))) (q (q (q (q (w 0x39c11840b7829a 0x55c0f8414d830e 0xc7409241578162 0x3260648148824b) (w 0x22073c0e70465 0x60c11541f1864e 0x8c60c783188457 0xaea092c3df0249)) (q (w 0x98415f4233808e 0xa1c04e42bb84c6 0xdc19c4287800a 0xd060d78248857f) (w 0x37c0eb434f857e 0x2a414a8101051e 0x98c13080c90292 0x37c18d40bb8176))) (q (q (w 0x17c10783130576 0xfbc10b40c9867e 0xbdc18980ba8293 0x3241a381490412) (w 0xc1c195812d0146 0xbd402f834503b2 0x28c1d840bb867e 0xd140ec83070656)) (q (w 0x2cc080810301be 0x1c403e80bb0162 0xbd402f80050006 0x67c02f8099067e) (w 0x2c602f830300be 0x19418140b3830a 0xe0a064c0b10177 0x2bc01a83d50116)))) (q (q (q (w 0x85c0ebc065000a 0x76605980b10192 0x8240598065050d 0x1940cf80b103b2) (w 0x2ce05881570162 0xfb4081812b0289 0x2a405c83d501fe 0xa7414480cd0196)) (q (w 0x7cc014815b059e 0xd541ac82f90676 0x98c130835d062e 0xbcc064834f000a) (w 0x2c4032818503ae 0x82c0598203067e 0x2ec15f40298166 0x19615f80650292))) (q (q (w 0xdc2009c0050025 0x1960328029041a 0x194014820706e1 0xc12014c2bf02ae) (w 0xe7a032c26303aa 0x164058c0090112 0x2241dd40b38052 0x2ec01480088177)) (q (w 0xa12059c0e70166 0x2cc10b83c30112 0x2ce05982168177 0x2cc0048089074d) (w 0x83401480e70176 0xc2c10f40b38672 0x614059406580ca 0x2ee0b2822c8167)))))) (q (q (q (q (q (w 0x3260f981130799 0x32e0598063072d 0x32613182610191 0xa40a6837d0011) (w 0x33605983970196 0x61c073c3bf0011 0xa406583970632 0xf9a059c0b3019a)) (q (w 0x6340e340cb842a 0x3fe10a8390819b 0x196131811300c9 0x52603183990131) (w 0xa404283e50011 0x53401180cc829b 0xa404280090112 0x8e01481490166))) (q (q (w 0x10c1c14089872e 0x8540d2824502e2 0x24031802901fe 0x32a021c0890052) (w 0x10c003803301f6 0x2cc014808900c6 0x4040688382800f 0x8c40238391008a)) (q (w 0x1c19b80630632 0x1e01480b30046 0xce19c8023840e 0x39a021c0290291) (w 0xc6400382090722 0x8c019802900c6 0x10c19c80078422 0x7fa003c00706e2)))) (q (q (q (w 0x6bc1ae402384c6 0xce09981968053 0xbba021c08b0545 0x1841e440458146) (w 0x2260038322808f 0xc2409980a106dd 0x2ce131835f05b2 0x6140e781cd034e)) (q (w 0xa40d88301021a 0x77c04483710197 0xeac004408983c2 0x2260448338819b) (w 0x39e05080a505e1 0x66c1be82cb02e5 0x3ee05d822d030e 0x940b180bb0775))) (q (q (w 0x77c04481e101f6 0x2b416b8246804b 0x8541808317021a 0x7cc0f081a70362) (w 0x81c1aa835903c6 0xc8c1ab835b0422 0x1c130802506ba 0x16c0d040258112)) (q (w 0x11602282fc8177 0x96012820d0111 0x78419180cb03bd 0xe5c012c025000e) (w 0x2c402983028197 0x78406581b50742 0x29a012c0250112 0x374064408981ba))))) (q (q (q (q (w 0x2c60aa8374814f 0x1c065c1170495 0x940f081b301f7 0x3fe13181be804b) (w 0x941c4800b00d1 0x940ba80a68017 0x37414d82cc814f 0x772086c02502ea)) (q (w 0x29c1ac41178362 0x5e4052835d03da 0x5ec17c4149804a 0x5261b88149004a) (w 0x25c048811900dd 0x15c0d1816f03a6 0x5ec00381490602 0xdc401281db0162))) (q (q (w 0xc0407380c880df 0x12c10a806905e6 0x7b40e881750176 0x5ec00d817906b2) (w 0x12e01281db0162 0x53c0f583690471 0x12c1ad804103c6 0xd5c1ac82f903e6)) (q (w 0x76c037835d03da 0x5ec0bc817504c2 0x29a020c371004a 0xd6417c8301014a) (w 0x5e40ee802903da 0x45c1b8802502f6 0x362020c3970082 0x102025c02502ea)))) (q (q (q (w 0xd52020c3970682 0x3fa034c1e3040a 0x7240e783090146 0x10e021832e80df) (w 0x2941ec80230256 0x77408b81a70602 0x5f416c82f900de 0xd6419e818506b6)) (q (w 0x94003826306ba 0x332011c35f0082 0x8640bf802b008e 0xe6c02080250046) (w 0x85418b40238082 0x8441aa81e30096 0xd6417c818506b6 0x5ec1ae832306ae))) (q (q (w 0x94003802302f2 0x222011c3410082 0x8c19c404b8266 0xd7c02583088047) (w 0x5d4025c35705f2 0x5ec0e781cd0392 0x104011817906b2 0x5e41ac406f804a)) (q (w 0x24601280230113 0x4bc0b482790289 0x98c130810901ba 0xcbc191802502ea) (w 0x5ec003835705f2 0xd7404880250046 0x5b40e2409186be 0x1bc02080910116)))))))) (q (q (q (q (q (q (q (w 0x1bc12d80250046 0x246083810c80df 0xc02044c0890049 0xd5c17c835f0122) (w 0x8c0bd80890646 0x1041cd8025000e 0x5ec02580888123 0x7240e681cf0046)) (q (w 0x1bc04881b303ba 0x8e01281750082 0x192012c1850671 0xd7c16c83090142) (w 0x73c0e4802506ba 0xce2020c30106e2 0xdc2020c0410682 0xf40244025804a))) (q (q (w 0x2cc03e80930386 0xd7409c81dd034e 0xdc401280070502 0xf607d83010082) (w 0xa82014c0290491 0x2fc0044041810e 0x8c00380ed0252 0x1c02d8338800f)) (q (w 0x22c04c809b001e 0x1e01e802506e2 0x1c007c20d0045 0x2a012c117000f) (w 0x9402b80990076 0x8c1068339000e 0x1c1cd8370800f 0x39c0224007801e)))) (q (q (q (w 0x3e00383788017 0x8e136826706c9 0xd8a012c03f0699 0xa2a01dc26704d2) (w 0xa2a01ec18104d6 0x4bc012403f8302 0x11603083ac804b 0xd5c1af803d0459)) (q (w 0xcec09e81c90692 0x4bc194403d8406 0x12e003827c8093 0x6e4024815f06ad) (w 0x72417282b1073a 0x604003803b027a 0x92024c03d045a 0x4f40e4804905ba))) (q (q (w 0x96003803d0076 0x7aa024c03d06b1 0x9d40a882bd03ce 0x72414f835501b6) (w 0x8ec1058201027a 0x8940e4825904ae 0xe74132829d03ee 0x4f417382c105ca)) (q (w 0x9419d812f000e 0xd74024803d0076 0x42c05580f8804b 0x961248024807b) (w 0x1260cb82e30189 0x196145820b06c1 0xd9a012c02506bd 0x8141ac40238046))))) (q (q (q (q (w 0x60409783570096 0xd2419d822d0416 0xd62037c26b0392 0xa2c16983570406) (w 0xd5418081810226 0xd2419d822d06ba 0x4f40e4826b00de 0x940d881af034e)) (q (w 0x57c1574025800e 0x96012835e80df 0x9408e81d10729 0x22606b8144804b) (w 0xcec116803f06ad 0x24600382e0807f 0x24e135826f06cd 0x51a04bc3810515))) (q (q (w 0x10417740a7800e 0x10605080a30012 0x2404382a101cd 0x2a020c04105fa) (w 0x104030809d005a 0xec011400b87c6 0xb613583528047 0xee19580970661)) (q (w 0xec0728373007d 0x24c11681810412 0xee1a081c9004a 0xc8417380ad04ed) (w 0x82418a80e50282 0xb41a5832d06a2 0x81401d8341000e 0x7d40f2402d804a)))) (q (q (q (w 0xb1416d806f04a6 0x4c415a8297075e 0x7f40af804b0372 0xd5c1ac835d000e) (w 0x7241b9833b00ca 0x604109809303d2 0x26a01dc0e5045a 0xec19740418182)) (q (w 0xd241a0802d004a 0x33c07481288077 0x1ec1dc8285006a 0xec012832f042e) (w 0x83c016c1d3005a 0x96012832e8077 0xb9a025c2030059 0xd74056814304ee))) (q (q (w 0x82c1aa8323062e 0x12c011803b005a 0xd0401280e5000e 0xd74137803e8047) (w 0x1c173402d8692 0xb60e4802c8077 0xb201fc00702ed 0xa62016c025018e)) (q (w 0xcf4056814b04ee 0xd641aa835d01ae 0x80c107831705f6 0x12e191802d0416) (w 0x284091838b0601 0x8c184825d045e 0x83c1b980250096 0x8e01181d1005a)))))) (q (q (q (q (q (w 0x8a016c0070521 0x8e01280e50682 0x5e0118159002d 0x6e2011c0070375) (w 0x1c0cc4025800e 0x196003836c8097 0xae2037c0070439 0x1c1324093800e)) (q (w 0x2b600382e4812f 0xba2058c00706ed 0x1c11340b3800e 0x306003821a817f) (w 0x482062c0070315 0x1c1a140c9800e 0x1e003837a819b 0x96c06cc26b06bd))) (q (q (w 0x39e104831681b7 0x3641a081cd070d 0x65a06dc35b01b6 0xe4418c40e98392) (w 0x21c1f04005800a 0x514007829481db 0x3ee1ce80ac81f3 0x4ea074c12b01d1)) (q (w 0x60c01640ff839e 0x41e1388358805b 0x9bc1ae410d840e 0x4860e681c0822f) (w 0xd5401282a90339 0x8140e4815f0306 0x96c1a283570692 0x43406c81210676)))) (q (q (q (w 0x45c0d7835b034e 0x36c08b40258406 0x9240838025044a 0x3c1e84025822e) (w 0x2b601280ac81b3 0x24a058c0250161 0x3ec12a4093804a 0x2c615680b081b7)) (q (w 0x36a048c0250121 0x3a06dc1fd04d2 0x9404b400f804a 0x3ee07d8258820f) (w 0x436051812d0121 0x3ea01dc0250075 0x9406c40fb825e 0x45e0c881ee81b3))) (q (q (w 0x932090c0d702d1 0xf0404e4115822a 0xc3404380830786 0x26a091c13d061e) (w 0x26418680590782 0x50409f83110246 0x22091c2150133 0x27401a80d107ae)) (q (w 0xe404c813d0656 0xcac04c83a90246 0xa12068c13d0246 0x2409e832b010e) (w 0xe4068805f00b2 0x3e201cc1230132 0x940534059804a 0x29e02f809e8133))))) (q (q (q (q (w 0xe2068c08b006a 0x99c0d640f982d6 0x43609e810c8247 0x3ee135813d01f5) (w 0xcd2002c05d0009 0x17618583050266 0xa2a058c0b10329 0x940164129804a)) (q (w 0x4c601280b2805b 0xeda09fc1d10611 0x2da03ec07d05da 0x43e0878111047e) (w 0xf40558117000d 0x25c14681f30216 0xa141f9400784da 0xd41e5403d8136))) (q (q (w 0x1de03b80790012 0x1dc15380a70011 0xd40778008812f 0xa141bf80970137) (w 0xee203bc37f00ee 0x31c03b40318062 0xc404d83b8812f 0x902018c077012e)) (q (w 0xd62013c0f9004e 0x2bc1d240778412 0x4ec09240978202 0x93c1e1805f010e) (w 0xc74175405f8062 0x26c18e80968137 0xfbc02f824f0062 0x31c02f83a900be)))) (q (q (q (w 0x25e107833080bf 0x25a01ec3db0079 0x1c401c83330092 0x12a01ec13d007a) (w 0x9fc155808f00ce 0x64c01182b70566 0x82401e40238306 0xc402e81b701fa)) (q (w 0x4f402f837f049e 0x3a4093403187ee 0x7ec0ae80b9038a 0x7a01ec1fd055e) (w 0x8d406d401f8206 0x36006801a8093 0x7e41458251017d 0x57c01880b3058a))) (q (q (w 0x94044401b804a 0x60c11a80be8097 0x8bc1ad405d804a 0x19e112818e80bf) (w 0xd6a044c2250319 0x8940e0408f8312 0x26e1c3835a812f 0xd6a053c0250379)) (q (w 0x89405e40ab81ca 0x2ce0c2835a815f 0x32205cc22505b1 0x9406640bd804a) (w 0x561128014804b 0xd6a009c2250025 0x8941e740bb8176 0xd4030809c817f))))))) (q (q (q (q (q (q (w 0x21c030c009006b 0xfc414140838106 0x18402d809f019e 0x20c14280350106) (w 0x16e03c83a6806b 0x97a030c00f0529 0x2841844079827e 0x27e0e880838602)) (q (w 0x2bc0768041017d 0x28c1844041810e 0xe74056408785f2 0x2c41a440a1832e) (w 0x6ac08280b68147 0x7cc06082430352 0xebc056839d05aa 0xec16080070262))) (q (q (w 0x6ac0878242800f 0x3fc09240af8352 0x22058c0d1012e 0x22c058402b8056) (w 0x2ac01c81670736 0x4f4197820f071a 0x8a058c3fb07ee 0x724095802700e2)) (q (w 0x96c09f809f04ba 0xc40c1815f06be 0x14418080b10692 0xd541a2835702a6) (w 0x2ac109838d041e 0xe41fd83f7065e 0x4a419d4023827a 0xd5c12d82150392)))) (q (q (q (w 0x85419d4027841e 0x9c1af801b0063 0xd141aa81e30306 0x83c01a821306ae) (w 0x28a013c0ab0692 0xdc0d38245009a 0x37c1ae833b0492 0x78c115805d0036)) (q (w 0xd240c1835f06aa 0x2ac1a2803b05a2 0xd6416f81208037 0xcec09482050392) (w 0x3c163801b0422 0xd7c0118027062e 0x2ac1a283490306 0xd7405c80ae8037))) (q (q (w 0xe741d781a70492 0x2b409880a705aa 0xcec1ac83550076 0xd5c10682030416) (w 0xd7c1a480230036 0x12a00dc0ab068a 0xa41ae4037803e 0x72c09980c50053)) (q (w 0x6c03182210612 0x8c055834906be 0x6c408d80188037 0x81c002801700ce) (w 0xa7401b8359040a 0xc5c055823d020e 0x4ac12d8023004e 0xa4031801b04ba))))) (q (q (q (q (w 0x40c08983e8800b 0x154180809f0132 0x141a2802d00e2 0x96c12e81c90256) (w 0xd2401180ab0036 0x3bc1fc82f8800b 0x13404180a5013a 0xc0401180a30132)) (q (w 0x3bc0f882f8802f 0x661808083014a 0x69c08a80170689 0x5e12581030492) (w 0x4bc096807906bd 0x5c04d401b8256 0x5e002832f0036 0x97412d81d1026d))) (q (q (w 0x1740348358804f 0x8c013835f0092 0x26c1a2801b0692 0x14197801706ba) (w 0xa54081804a802f 0x3c18b801506b2 0x8c10782030416 0x26c00d801706ae)) (q (w 0xda00ac005065e 0x16c149401780c2 0x164184810301de 0xa9417c80dd021a) (w 0x6c0118017062e 0x5f417c401780c6 0x9e06980d50446 0x8c013801f00b1)))) (q (q (q (w 0x6c00b835901ce 0x1400a8017865e 0x35c0138358800b 0xcf200fc0e7002b) (w 0x922013c1030496 0x3da014c0cb0366 0x9c00d8025077a 0x141918107051a)) (q (w 0x88403540378046 0xe8c020800900a6 0x9cc0d3830101be 0xe608e806f0246) (w 0x21c038802f062d 0x16404c802d002a 0x96c09581350392 0x47401c835f04ba))) (q (q (w 0xb4416a8119004e 0x14014835d0076 0xd1404d81830046 0x30c000402d8692) (w 0x2d408f804f046e 0x8a402c807300ea 0x9407a80e101ee 0x26c016832f0036)) (q (w 0xa340138349068a 0xec168810704f6 0x14191802906ba 0xdc19740018046) (w 0xb60d8836a804b 0xbe415080130011 0x2c052807b0772 0xf8c033802d0602)))))) (q (q (q (q (q (w 0xd418b8015007e 0xa41ae8323004a 0x17a005c001000a 0x4e1108327008a) (w 0xc5c01780470725 0xcbc00d8059002a 0x1401380230026 0x1b2009c00b0002)) (q (w 0x6c402b81a3001a 0x7c06e8358801b 0x3418080a501b2 0x9c011801305f2) (w 0x400280290232 0x4ac12e835e801b 0xa740138099076a 0xc240118005020e))) (q (q (w 0x2ec0354013801a 0x4c04181b100ae 0x464000800b001a 0x262000c0050052) (w 0x16011832f0036 0x2e1a0835d0212 0xd418b8015007d 0x2e1a0835d0016)) (q (w 0xfb400880210011 0xbac09d811b01c6 0x8841cd838300aa 0x18c1a080010116) (w 0x2e0058323002e 0x1607980270009 0xc22006c0230131 0x340958133063e)))) (q (q (q (w 0x9c002839b06be 0xf2002c00101e6 0xb0c18483590102 0x2b416d8133003e) (w 0x78c007809901b2 0x84c107835506ae 0x41cd835f0046 0x3600283230156)) (q (w 0x3418b801501b1 0x8cc044400d8046 0x460e780f0801f 0x4e055800f0591) (w 0xd7c011801500c9 0x3c00883090736 0xc8c055800d0206 0x86000800b000a))) (q (q (w 0x284048801f06b1 0x8418b820f06ae 0xc2409980130392 0x34081800f0022) (w 0x8c055839b06be 0x14191800b0002 0x7bc0a98030801b 0xc941ac80a907d2)) (q (w 0x24408182c1003e 0x84c1aa80990076 0x6c00283230046 0x340058345065e) (w 0xc5c00a8090800b 0xcbc00d8023000a 0x8c0484005801a 0x2e006832f0036))))) (q (q (q (q (w 0xbe405e8071005d 0x7c18b835901ba 0x17c06f800b002a 0x34197801b000a) (w 0x7410a8160800b 0x2340e28309012a 0x3ec05e80710392 0xcbc09c80df0036)) (q (w 0x7f400280ab00be 0xd641cd835f06ae 0xc22005c0010412 0x25c0e481cf0066) (w 0x85410783570016 0xd7c01180ad073a 0x410483590736 0x73c0be80868017))) (q (q (w 0x69c1ac81dd03c2 0x8c11a806f000e 0x67a003c0050002 0x37c0758093009a) (w 0xc8c02f82ff011e 0x9c014835d000e 0xd7c011800b0646 0x1e1a280010736)) (q (w 0x1c005c21306a9 0x2c1218076800f 0x8c01d82d5004e 0x41cd80b30172) (w 0x2e003834106ba 0x1c0058035002d 0x4ac00d8042800f 0x54000802700b2)))) (q (w 0x1e0118007062e 0x21c042833f0055 0x22005c0050002 0x1c005808500fa) (w 0x15400c40098002 0x2c002800300fe 0x380090002 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1768377 : (runProg 5 (evenMask 217) (s1768377,get4 s1768377 0) p1768377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h79 h80 h95 h96 h97 h111 h112 h114 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have good : Claims4 f s1768377 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2768,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z654,Z3488,Z654,Z654⟩,⟨(R (R Z1393 u95 95) u123 123),(R u114 Z3933 114),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2064⟩,⟨⟨(R u65 Z232 65),(R Z2884 u55 55),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z789 32),Z3639,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R Z1470 u61 61),Z4040,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨(R u65 Z447 65),(R Z3092 u59 59),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z3787,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z4113,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R u79 Z556 79),(R u63 Z3235 63),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1248,Z3880,Z1248,Z1248⟩,⟨(R (R Z1901 u97 97) u102 102),Z4161,(R (R Z1901 u97 97) u102 102),(R (R Z1901 u97 97) u102 102)⟩,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u127 (R u119 Z2841 119) 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z659 79),Z3543,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1401 32),(R u114 Z3954 114),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2109⟩,⟨⟨Z310,(R (R Z2935 u59 59) u61 61),Z310,Z310⟩,⟨Z917,Z3718,Z917,Z917⟩,⟨(R (R Z1499 u95 95) u125 125),Z4048,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2226⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨(R Z1151 u55 55),Z3827,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u32 Z1630 32),(R u114 Z4126 114),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z2329⟩,⟨⟨(R Z613 u80 80),(R u63 Z3266 63),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1280,Z3884,Z1280,Z1280⟩,(R Z1979 u55 55),Z2594⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 (R u119 Z2849 119) 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z704,Z3591,Z704,Z704⟩,⟨(R u32 Z1412 32),Z4022,(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2179⟩,⟨⟨(R u79 Z340 79),(R (R (R Z2962 u113 113) u122 122) u123 123),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z963,Z3735,Z963,Z963⟩,⟨(R u32 Z1515 32),Z4060,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u112 Z2256 112)⟩,⟨⟨(R u79 Z539 79),Z3194,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u119 Z1174 119),Z3837,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z1752,Z4131,Z1752,Z1752⟩,(R u112 Z2371 112)⟩,⟨⟨Z618,(R u63 (R u32 Z3273 32) 63),Z618,Z618⟩,⟨(R u18 Z1299 18),Z3896,(R u18 Z1299 18),(R u18 Z1299 18)⟩,(R u119 Z2003 119),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z3616,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z4030,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,(R Z2196 u59 59)⟩,⟨⟨Z386,Z2977,Z386,Z386⟩,⟨Z1023,Z3756,Z1023,Z1023⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z4104,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,(R Z2297 u61 61)⟩,⟨⟨(R u79 Z550 79),(R Z3201 u61 61),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1192,Z3866,Z1192,Z1192⟩,⟨(R (R Z1795 u97 97) u100 100),(R u114 Z4146 114),(R (R Z1795 u97 97) u100 100),(R (R Z1795 u97 97) u100 100)⟩,(R u63 Z2399 63)⟩,⟨⟨(R u79 Z646 79),Z3335,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1366 u59 59),(R u114 Z3911 114),(R Z1366 u59 59),(R Z1366 u59 59)⟩,(R u112 Z2045 112),(R (R Z2721 u55 55) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u119 Z2834 119) 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z656 79),Z3495,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1394,Z3938,Z1394,Z1394⟩,Z2076⟩,⟨⟨(R u65 Z233 65),(R (R (R Z2911 u116 116) u118 118) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z791 32),Z3682,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1479,(R u114 Z4043 114),Z1479,Z1479⟩,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R u65 Z449 65),(R Z3093 u59 59),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u18 Z1077 18),Z3803,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u63 Z1571 63),Z4114,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u79 Z557 79),(R u63 Z3246 63),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1273,Z3881,Z1273,Z1273⟩,⟨(R (R Z1903 u97 97) u102 102),Z4163,(R (R Z1903 u97 97) u102 102),(R (R Z1903 u97 97) u102 102)⟩,Z2499⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 (R u119 Z2843 119) 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z660 79),Z3575,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1403,Z3960,Z1403,Z1403⟩,(R (R Z2112 u97 97) u106 106)⟩,⟨⟨(R u79 Z328 79),(R (R Z2938 u59 59) u61 61),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z926,Z3719,Z926,Z926⟩,⟨Z1500,Z4053,Z1500,Z1500⟩,Z2231⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨(R Z1153 u55 55),Z3829,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u32 Z1631 32),Z4127,(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2339⟩,⟨⟨(R Z614 u80 80),(R u63 (R u32 Z3268 32) 63),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3885,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R Z1984 u55 55),(R (R Z2615 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R u119 Z2850 119) 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z720 u80 80),Z3596,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u32 Z1413 32),Z4023,(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R Z2191 u59 59)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z2964 u113 113) u123 123) u125 125),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z966 u81 81) u84 84),Z3737,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u32 Z1516 32),Z4061,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u112 Z2268 112)⟩,⟨⟨(R u79 Z543 79),(R Z3198 u61 61),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1182,Z3858,Z1182,Z1182⟩,⟨Z1763,Z4132,Z1763,Z1763⟩,(R (R Z2380 u102 102) u106 106)⟩,⟨⟨Z637,Z3317,Z637,Z637⟩,⟨Z1341,Z3900,Z1341,Z1341⟩,(R Z2006 u111 111),Z2652⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R Z2880 u55 55),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z3617,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z4034,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,Z2198⟩,⟨⟨(R u65 Z437 65),Z2978,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1038,Z3763,Z1038,Z1038⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R u114 Z4107 114),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,(R Z2299 u61 61)⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1200 32),Z3873,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u34 Z1810 34),(R u114 Z4148 114),(R u34 Z1810 34),(R u34 Z1810 34)⟩,(R u112 Z2472 112)⟩,⟨⟨(R u79 Z647 79),Z3339,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3914,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u112 Z2046 112),(R (R Z2722 u55 55) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u119 Z2837 119) 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z657 79),Z3496,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1398,Z3945,Z1398,Z1398⟩,Z2102⟩,⟨⟨(R u65 Z238 65),Z2912,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z794 32),Z3683,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4044,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨(R u65 Z450 65),(R Z3094 u59 59),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u18 Z1087 18),Z3806,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u32 Z1628 32),(R u114 Z4117 114),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z558,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z558,Z558⟩,⟨Z1274,Z3882,Z1274,Z1274⟩,⟨(R u34 Z1916 34),Z4164,(R u34 Z1916 34),(R u34 Z1916 34)⟩,(R (R (R Z2512 u17 17) u33 33) u50 50)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 (R u119 Z2846 119) 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z675,Z3579,Z675,Z675⟩,⟨Z1404,Z4017,Z1404,Z1404⟩,(R (R Z2114 u97 97) u106 106)⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z2959 u113 113) u122 122) u123 123) u125 125),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z935,Z3722,Z935,Z935⟩,⟨(R u32 Z1503 32),Z4055,(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2233⟩,⟨⟨Z512,(R (R (R Z3122 u116 116) u123 123) u128 128),Z512,Z512⟩,⟨(R Z1154 u55 55),Z3830,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4128,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R u112 Z2358 112)⟩,⟨⟨(R Z616 u80 80),(R u63 Z3269 63),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1285 u81 81) u90 90),Z3886,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u119 Z1987 119),(R (R Z2616 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 (R u119 Z2852 119) 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z721 u80 80),Z3614,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1430,Z4024,Z1430,Z1430⟩,(R Z2193 u59 59)⟩,⟨⟨(R u79 Z343 79),Z2966,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z971 18),Z3738,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1536,Z4064,Z1536,Z1536⟩,(R (R Z2273 u100 100) u106 106)⟩,⟨⟨(R u79 Z544 79),(R Z3199 u61 61),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 Z1190 32),Z3860,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1790,(R u114 Z4142 114),Z1790,Z1790⟩,(R u63 Z2394 63)⟩,⟨⟨Z638,Z3328,Z638,Z638⟩,⟨(R Z1363 u59 59),Z3906,(R Z1363 u59 59),(R Z1363 u59 59)⟩,Z2011,Z2665⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z2881 u55 55),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z3619,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1447,Z4038,Z1447,Z1447⟩,Z2200⟩,⟨⟨(R u65 Z441 65),Z3071,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1063,Z3774,Z1063,Z1063⟩,⟨(R u63 (R u32 Z1557 32) 63),Z4109,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R Z2300 u61 61)⟩,⟨⟨Z554,(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128),Z554,Z554⟩,⟨(R u32 Z1202 32),Z3874,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1852,(R u114 Z4150 114),Z1852,Z1852⟩,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩,⟨⟨(R u79 Z648 79),Z3341,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3918,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u112 Z2057 112),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 (R u119 Z2840 119) 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z658 79),Z3536,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1400 32),Z3949,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2106⟩,⟨⟨Z300,(R (R Z2933 u59 59) u61 61),Z300,Z300⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3684,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1497 u95 95) u125 125),Z4045,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2223⟩,⟨⟨(R u65 Z452 65),(R Z3096 u59 59),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1129,Z3826,Z1129,Z1129⟩,⟨(R u32 Z1629 32),Z4119,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z569,(R u63 Z3265 63),Z569,Z569⟩,⟨Z1277,Z3883,Z1277,Z1277⟩,⟨Z1958,Z4167,Z1958,Z1958⟩,(R (R (R Z2513 u17 17) u33 33) u50 50)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 (R u119 Z2847 119) 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z694,Z3589,Z694,Z694⟩,⟨(R u32 Z1407 32),Z4018,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R (R Z2115 u97 97) u106 106)⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z2960 u113 113) u122 122) u123 123) u125 125),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z960,Z3733,Z960,Z960⟩,⟨(R u32 Z1504 32),(R u114 Z4058 114),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u112 Z2255 112)⟩,⟨⟨Z532,Z3177,Z532,Z532⟩,⟨(R u119 Z1171 119),Z3832,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨Z1746,Z4129,Z1746,Z1746⟩,(R u112 Z2359 112)⟩,⟨⟨(R Z617 u80 80),(R u63 (R u32 Z3271 32) 63),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1286 u81 81) u90 90),Z3895,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z1991,(R (R Z2619 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u119 Z2855 119),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z3615,(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R u114 Z4027 114),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,(R Z2195 u59 59)⟩,⟨⟨(R u79 Z344 79),Z2969,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u18 Z981 18),Z3741,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z4103,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,Z2276⟩,⟨⟨(R u79 Z545 79),(R Z3200 u61 61),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u32 Z1191 32),Z3861,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1792,(R u114 Z4144 114),Z1792,Z1792⟩,(R u63 Z2396 63)⟩,⟨⟨(R u79 Z645 79),Z3333,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1364 u59 59),Z3907,(R Z1364 u59 59),(R Z1364 u59 59)⟩,Z2021,Z2700⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z2883 u55 55),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z3620,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1469 u61 61),Z4039,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2217 u111 111) u123 123)⟩,⟨⟨(R u65 Z446 65),Z3091,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1069,Z3784,Z1069,Z1069⟩,⟨(R u63 (R u32 Z1560 32) 63),Z4110,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2311⟩,⟨⟨(R u79 Z555 79),(R (R (R Z3228 u118 118) u122 122) u125 125),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1235,Z3875,Z1235,Z1235⟩,⟨Z1866,(R u114 Z4152 114),Z1866,Z1866⟩,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩,⟨⟨Z653,Z3458,Z653,Z653⟩,⟨(R (R Z1392 u95 95) u123 123),Z3923,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R (R Z2060 u100 100) u102 102),Z2767⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1768377 ok1768377)
