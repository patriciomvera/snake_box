import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2457753 : Store4 := (node (node (node (node (node (lf 90119) (lf 11409866894) (lf 16443482325) (lf 139105067049149)) (node (lf 13892706443) (lf 66524279136281) (lf 8389402717) (lf 3440955)) (node (lf 118209782145159) (lf 56630151012359) (lf 66528037642313) (lf 3482023)) (node (lf 1368103) (lf 12322848423588720623630) (lf 132507057856689) (lf 123155772080156))) (node (node (lf 10134610055) (lf 102816619602099) (lf 118211661586583) (lf 8658067569)) (node (lf 3422740499) (lf 33539064422427) (lf 794719) (lf 3408207)) (node (lf 7969822186296669536392) (lf 1646665) (lf 1630362445917470794) (lf 3449251)) (node (lf 3825606697) (lf 44535523123217) (lf 2007157) (lf 113262180548666))) (node (node (lf 2885902347) (lf 16443154611) (lf 66526963769417) (lf 3547567)) (node (lf 15944596496403) (lf 1126003273486450858) (lf 12986944728738600517712) (lf 3490139)) (node (lf 1286173) (lf 1663051) (lf 1126029114627145898) (lf 3473791)) (node (lf 12550774955) (lf 132506252353741) (lf 66528305946681) (lf 117661569302606))) (node (node (lf 918820095555379338) (lf 11437260579666835849238) (lf 136904298930377) (lf 3162411)) (node (lf 47832446984199) (lf 851282596235411612) (lf 1612345848116297766) (lf 3342697)) (node (lf 14966546583) (lf 5436448843) (lf 139104127639725) (lf 100065759117336)) (node (lf 11879686315) (lf 118211795902611) (lf 1121530463204868280) (lf 136354475212896)))) (node (node (node (lf 1204363) (lf 16174686381) (lf 1761367) (lf 1139548161054703836)) (node (lf 1695887) (lf 136901614297269) (lf 8389369885) (lf 3162431)) (node (lf 31337759301641) (lf 127007486189767) (lf 132506789404873) (lf 3424627)) (node (lf 12282306727) (lf 114912858300559) (lf 132506990739632) (lf 136349911810076))) (node (node (lf 13355901063) (lf 837769598330101906) (lf 999917878962077846) (lf 8657969249)) (node (lf 82814444134824463330082835) (lf 11584834534455803985946) (lf 778319) (lf 3539279)) (node (lf 3959660571) (lf 4899528713) (lf 138004616012003) (lf 3187075)) (node (lf 12416524455) (lf 53331750395921) (lf 8389566517) (lf 128655343566906))) (node (node (lf 10403045515) (lf 12685058197) (lf 123709622509781) (lf 3522835)) (node (lf 810733705035423890) (lf 1548349) (lf 12987084341976316444752) (lf 3408225)) (node (lf 51131384569869) (lf 7181295691) (lf 62129722712109) (lf 85771570872336)) (node (lf 129205167038635) (lf 8855446076609906966728) (lf 13872528070710125199416) (lf 131955220676686))) (node (node (lf 1171471) (lf 101717107859607) (lf 8265118743802991411352) (lf 3277107)) (node (lf 10268893319) (lf 4228341815) (lf 128108608643239) (lf 3457387)) (node (lf 1286289) (lf 7315628109) (lf 132507057627309) (lf 117657945423896)) (node (lf 12685025453) (lf 1744981) (lf 138555311341754) (lf 136354877866086)))) (node (node (node (lf 2617368583) (lf 132503030833297) (lf 12617996333166656897046) (lf 1139544861982818492)) (node (lf 10035389073414974177288) (lf 136901614280857) (lf 139103322218653) (lf 3195205)) (node (lf 10330573028832560988168) (lf 118211393151111) (lf 136905372803273) (lf 3228021)) (node (lf 12282290311) (lf 936862535504150670) (lf 1085497268139327664) (lf 113261912113206))) (node (node (lf 22541666230281) (lf 3825639475) (lf 48934106603545) (lf 3260675)) (node (lf 14161191059) (lf 138001394393267) (lf 1843423) (lf 3473751)) (node (lf 10537361555) (lf 14564270279) (lf 130307900137643) (lf 3416479)) (node (lf 15637815465) (lf 132505178595533) (lf 139104933028021) (lf 1687630))) (node (node (lf 13624369291) (lf 1499191) (lf 136904298930391) (lf 3244315)) (node (lf 954862087519273109) (lf 68723570745373) (lf 1859683) (lf 3539297)) (node (lf 14832607389) (lf 129206509478091) (lf 68727060930605) (lf 113259361976336)) (node (lf 129205167022219) (lf 1728595) (lf 136905641238745) (lf 126458199326806))) (node (node (lf 113809185431691) (lf 101167352135830) (lf 5570650139) (lf 3408183)) (node (lf 118207768879239) (lf 1745097) (lf 127558852821158) (lf 3244397)) (node (lf 1843345) (lf 13758980237) (lf 1135039063399170220) (lf 131951596797976)) (node (lf 11879669927) (lf 7852499029) (lf 14020102025498824900700) (lf 138554169589866)))) (node (node (node (lf 4765048839) (lf 3959873587) (lf 119311441748167) (lf 210015311609918)) (node (lf 14027202705) (lf 1116994424628740248) (lf 1135030266232471708) (lf 3342661)) (node (lf 14563877015) (lf 963883583378350214) (lf 1117024664621220008) (lf 3252619)) (node (lf 1035927981128999046) (lf 1712209) (lf 203417436569682) (lf 128655075131446))) (node (node (lf 900812294652559497) (lf 7852236853) (lf 48934106505241) (lf 3416479)) (node (lf 12013756563) (lf 138001260109995) (lf 1843297) (lf 3359067)) (node (lf 102814874558603) (lf 15638077641) (lf 1126029664987136202) (lf 3359103)) (node (lf 1400875) (lf 114912858284177) (lf 136355885252788) (lf 1917034))) (node (node (lf 24740957921293) (lf 34638307581975) (lf 136903762043033) (lf 3260709)) (node (lf 30238247673863) (lf 139100906021037) (lf 1917155) (lf 3424615)) (node (lf 1826971) (lf 113263389532298) (lf 139104396091627) (lf 131951059927056)) (node (lf 7315234859) (lf 5704933395) (lf 136905574121688) (lf 138552827412566))) (node (node (lf 13892722831) (lf 31339772813337) (lf 1558297153620230170) (lf 3522871)) (node (lf 118209782145171) (lf 47834058006599) (lf 1908841) (lf 3375473)) (node (lf 1417385) (lf 15906611405) (lf 13577380161132188991536) (lf 102265050841116)) (node (lf 96768433111182) (lf 14295916693) (lf 139105067245805) (lf 96768433111182))))) (node (node (node (node (lf 141838208024582) (lf 1450033) (lf 14832803989) (lf 139104664527069)) (node (lf 1171591) (lf 66524279021593) (lf 6510321693) (lf 3473723)) (node (lf 7896026202252887867526) (lf 12027736546106405347334) (lf 66528037642281) (lf 3506545)) (node (lf 56628540153895) (lf 12322848423588720590862) (lf 132507057660081) (lf 126454307012636))) (node (node (lf 11208351879) (lf 100617462112403) (lf 999917878962176198) (lf 8658067553)) (node (lf 5570224147) (lf 32439015923739) (lf 6510338135) (lf 3440975)) (node (lf 1269787) (lf 5436416071) (lf 1630362445917470762) (lf 3473785)) (node (lf 7046832169) (lf 62128917192783) (lf 8389599349) (lf 117660227125306))) (node (node (lf 5033385995) (lf 12685090997) (lf 53332287234073) (lf 3383707)) (node (lf 46731190542357) (lf 1126003273486450842) (lf 12987084341976450695256) (lf 3539291)) (node (lf 33537051025429) (lf 5302231115) (lf 1941613) (lf 3506559)) (node (lf 11611234443) (lf 132505178579089) (lf 70926621024345) (lf 123159127523406))) (node (node (lf 918828891648401546) (lf 11437260579116744491030) (lf 123709622395033) (lf 3309867)) (node (lf 10256632912558071889926) (lf 1135011022429913244) (lf 1612345848116068390) (lf 3359083)) (node (lf 14966546575) (lf 6241755211) (lf 130307900154029) (lf 102264782405656)) (node (lf 12684992683) (lf 14363033811) (lf 16980599019) (lf 138553498501216)))) (node (node (node (lf 9799024774) (lf 11879653521) (lf 48934106587159) (lf 1139548161054703804)) (node (lf 1187857) (lf 101717107875993) (lf 68725987057693) (lf 3350935)) (node (lf 48929945346057) (lf 113812943986823) (lf 132506789404841) (lf 3473779)) (node (lf 15503532199) (lf 114912858267791) (lf 1085497268139327664) (lf 138548935098396))) (node (node (lf 13356032135) (lf 100067639189650) (lf 999917328870719638) (lf 3162371)) (node (lf 10134659219) (lf 11584834533905444192282) (lf 6376054863) (lf 3359063)) (node (lf 3959644179) (lf 5973352521) (lf 130307900334251) (lf 3219847)) (node (lf 11342766217) (lf 53331750363153) (lf 68727597867093) (lf 131953878499386))) (node (node (lf 11476787339) (lf 16443220149) (lf 136903762043093) (lf 3326231)) (node (lf 954848893111279762) (lf 33539064438813) (lf 15101305041) (lf 3440993)) (node (lf 10478164980977407000588) (lf 5302214667) (lf 68726792478797) (lf 100065222246416)) (node (lf 12550758539) (lf 8265082710607389065360) (lf 13872528070710125068344) (lf 136353267253326))) (node (node (lf 43431850270731) (lf 100617327796375) (lf 9150562459341049888920) (lf 3309875)) (node (lf 12282175639) (lf 174826577150006) (lf 128108608413863) (lf 3506539)) (node (lf 1843357) (lf 14027432139) (lf 1135039063399415980) (lf 123155503644696)) (node (lf 15906250925) (lf 6241820755) (lf 2072701) (lf 138553901154406)))) (node (node (node (lf 4764852231) (lf 132503030800529) (lf 12617996333166656798742) (lf 1056863)) (node (lf 10035389090457605750792) (lf 136901614182553) (lf 139103053717661) (lf 3227973)) (node (lf 10330573028832560971784) (lf 127007486173319) (lf 136905372803241) (lf 3277173)) (node (lf 15503646887) (lf 999913480378728590) (lf 7852548179) (lf 117659958689846))) (node (node (lf 40133852274697) (lf 7852171315) (lf 53332287348809) (lf 3293443)) (node (lf 10403111059) (lf 103916399583387) (lf 14967038159) (lf 3490135)) (node (lf 10537361547) (lf 15638012103) (lf 138004481728683) (lf 3441021)) (node (lf 12416524425) (lf 114912858316945) (lf 136905641074869) (lf 1753174))) (node (node (lf 13624500363) (lf 34638441930803) (lf 123709622509721) (lf 3522845)) (node (lf 1237015) (lf 103916399665309) (lf 7181492323) (lf 3342691)) (node (lf 8117414155484147122316) (lf 113813212455051) (lf 13429734148749316948012) (lf 123154966773776)) (node (lf 1053944578930204810) (lf 5839167571) (lf 136905641238713) (lf 128657222615126))) (node (node (lf 9731956871) (lf 101167352037526) (lf 1558297154291384394) (lf 3424567)) (node (lf 118209782161559) (lf 1745101) (lf 1044962122311188646) (lf 3309933)) (node (lf 15100780689) (lf 14832771277) (lf 1974385) (lf 136349643374616)) (node (lf 11879669903) (lf 14564368595) (lf 14020102025498824900668) (lf 136355548954736)))) (node (node (node (lf 9597689991) (lf 3691405331) (lf 119311441748119) (lf 2056415)) (node (lf 7674638247921714299016) (lf 1116994424628641944) (lf 1135030266232406172) (lf 3162439)) (node (lf 12416393353) (lf 1035941177416278150) (lf 1925227) (lf 3375481)) (node (lf 1384489) (lf 53331750412365) (lf 203417436569650) (lf 136351656640566))) (node (node (lf 1138699) (lf 12416622771) (lf 66526426882073) (lf 3449251)) (node (lf 14161240211) (lf 138001260109979) (lf 53332555800657) (lf 3391835)) (node (lf 12550627475) (lf 14027399305) (lf 1126029664987136170) (lf 3383707)) (node (lf 58827831877675) (lf 132506252353743) (lf 138554908508340) (lf 1966192))) (node (node (lf 112709673787531) (lf 11437260579666835947558) (lf 136904298930389) (lf 3309861)) (node (lf 47830433718279) (lf 139100906021021) (lf 1892455) (lf 3457383)) (node (lf 1237135) (lf 128656552321162) (lf 132507057873101) (lf 136349106503696)) (node (lf 4094042157) (lf 712787) (lf 136905574121656) (lf 126458870415456))) (node (node (lf 13892722831) (lf 66524279136309) (lf 1810525) (lf 3211577)) (node (lf 12282159239) (lf 56630151028807) (lf 66528037642343) (lf 3408241)) (node (lf 1482921) (lf 1695823) (lf 13577380161132188794928) (lf 1277980)) (node (lf 11812552870) (lf 14832836821) (lf 139105067245789) (lf 11812552870))))) (node (node (node (node (lf 1138823) (lf 1369155862660481064) (lf 16443416725) (lf 139104664395965)) (node (lf 13892706439) (lf 11511308765289616048152) (lf 6241820701) (lf 3506491)) (node (lf 1253401) (lf 12027736550504451858438) (lf 13282196226605859799080) (lf 3359091)) (node (lf 56628540137479) (lf 12322848423038629232654) (lf 132506789224625) (lf 128653330300956))) (node (node (lf 13355835527) (lf 102816485367955) (lf 8191327264458147414166) (lf 8658034801)) (node (lf 3422773267) (lf 11584834534455804051498) (lf 6510338127) (lf 3457359)) (node (lf 1946378259) (lf 5973286983) (lf 1630362445917274154) (lf 3506553)) (node (lf 7046897705) (lf 53331750412305) (lf 8121131093) (lf 123157785346106))) (node (node (lf 11476770955) (lf 12416622741) (lf 66526963769369) (lf 3375377)) (node (lf 117110136316053) (lf 1126003273486385306) (lf 12987084341976450695248) (lf 3318163)) (node (lf 51129237069837) (lf 58829174317131) (lf 68727060930667) (lf 3539327)) (node (lf 15772000427) (lf 132506252353737) (lf 66527500640313) (lf 126457662455886))) (node (node (lf 918828892453707914) (lf 101717107957927) (lf 136904298930329) (lf 3211569)) (node (lf 10268893331) (lf 1135011022429847708) (lf 1612345298024710182) (lf 3391851)) (node (lf 122056126677134) (lf 6241787981) (lf 139104396091597) (lf 1245208)) (node (lf 11611234445) (lf 14228807826) (lf 16980598971) (lf 128658296356966)))) (node (node (node (lf 1105927) (lf 16174686377) (lf 48934106488855) (lf 1139548161054572732)) (node (lf 44531361898509) (lf 136901614297257) (lf 139103322218709) (lf 3547567)) (node (lf 10330428896601853558792) (lf 127008023060679) (lf 136904835915977) (lf 3506547)) (node (lf 100616656707719) (lf 113813078204559) (lf 132506990543024) (lf 102266795671606))) (node (node (lf 7305658333200028598407) (lf 102266662445202) (lf 1777753) (lf 3187075)) (node (lf 10403094675) (lf 103916399648939) (lf 15101321431) (lf 3408215)) (node (lf 3959644171) (lf 7047159881) (lf 138004616011979) (lf 3375485)) (node (lf 15637749927) (lf 62128917192721) (lf 13724936103172250435636) (lf 136351925076026))) (node (node (lf 13624270987) (lf 16443154581) (lf 119311441764505) (lf 3490073)) (node (lf 954862087250813074) (lf 68723570860061) (lf 15101272273) (lf 3490145)) (node (lf 10478164998020038606868) (lf 58829174300683) (lf 68726792478765) (lf 102264245534736)) (node (lf 15772115115) (lf 8855378520966094717072) (lf 13872496542763149099064) (lf 138552290541646))) (node (node (lf 43431850270727) (lf 828762948696850582) (lf 9150593986187708924056) (lf 3326259)) (node (lf 14429659287) (lf 178126521466952) (lf 127008828350631) (lf 3539307)) (node (lf 1253521) (lf 14832738507) (lf 1080994218401956012) (lf 126454038577176)) (node (lf 15906349229) (lf 7852433491) (lf 68727329366109) (lf 131957099724906)))) (node (node (node (lf 2617434119) (lf 1080961228892078224) (lf 12617996332616565440534) (lf 1056831)) (node (lf 114908697059465) (lf 833265998702641304) (lf 139103053652125) (lf 3260741)) (node (lf 101715094462613) (lf 127008023044231) (lf 1080992019110232232) (lf 3309941)) (node (lf 15503515783) (lf 999913480378695822) (lf 7852548147) (lf 123157516910646))) (node (node (lf 900812294115631238) (lf 4094107701) (lf 66526963769431) (lf 3326211)) (node (lf 12013723795) (lf 138001394393259) (lf 1827031) (lf 3539287)) (node (lf 12550643867) (lf 13490512009) (lf 129207851638955) (lf 3473789)) (node (lf 15637881001) (lf 123709085573321) (lf 138555110105300) (lf 1835104))) (node (node (lf 7453250302387237781643) (lf 31339772796951) (lf 136903762043081) (lf 3178789)) (node (lf 30238247673875) (lf 139100906021045) (lf 194620672491619) (lf 3359079)) (node (lf 1269911) (lf 129206509461643) (lf 13429788191944845393964) (lf 126453501706256)) (node (lf 1417261) (lf 5839167571) (lf 136905641107641) (lf 131955757547606))) (node (node (lf 113809185431687) (lf 100617260679318) (lf 1558297154291384346) (lf 3473719)) (node (lf 12282159251) (lf 14228750536) (lf 127558852591782) (lf 3342701)) (node (lf 123155772539024) (lf 15906513101) (lf 70926084186217) (lf 138548666662936)) (node (lf 11879637135) (lf 14832804051) (lf 14020102025498824769596) (lf 138554572243056)))) (node (node (node (lf 11208302727) (lf 3959840787) (lf 122610110881943) (lf 2048222)) (node (lf 1204243) (lf 1116994424494424216) (lf 1135028616360984732) (lf 3211591)) (node (lf 14563877001) (lf 1035945575462789254) (lf 59930565173323) (lf 3408249)) (node (lf 3825541159) (lf 44535523155985) (lf 203417436438578) (lf 138550679928886))) (node (node (lf 1812062219) (lf 12685058227) (lf 66526963769429) (lf 3482023)) (node (lf 14161436819) (lf 138001260044443) (lf 70925010313297) (lf 3440987)) (node (lf 12550627467) (lf 15638143177) (lf 1062978719843958954) (lf 3408255)) (node (lf 58827831861259) (lf 123709085573265) (lf 2039929) (lf 2031736))) (node (node (lf 112711552868493) (lf 11437260579666835947542) (lf 123709622493337) (lf 3326245)) (node (lf 47832447000599) (lf 139100905971869) (lf 57731273482279) (lf 3506535)) (node (lf 1826967) (lf 128656686538890) (lf 132507057873069) (lf 138548129792016)) (node (lf 7315267629) (lf 5839151123) (lf 136905573990584) (lf 128657893703776))) (node (node (lf 1171595) (lf 31339772715033) (lf 6510321749) (lf 3359035)) (node (lf 14429642887) (lf 56630687948871) (lf 62129454243881) (lf 3441009)) (node (lf 1482925) (lf 12322848423588720623686) (lf 13577380161131920359472) (lf 113260167282716)) (node (lf 11812552846) (lf 16443449557) (lf 139105067180253) (lf 11812552846))))) (node (node (node (node (lf 1204359) (lf 11879686289) (lf 9003002018649834406036) (lf 139104127525053)) (node (lf 13892706439) (lf 101717107974297) (lf 6241755165) (lf 3522875)) (node (lf 48929945346069) (lf 118211393167559) (lf 136905372803303) (lf 3391859)) (node (lf 1324087979945549830) (lf 114912858300615) (lf 132506990739664) (lf 131951865233436))) (node (node (lf 11208417415) (lf 102816619585683) (lf 999917878962176150) (lf 8658034785)) (node (lf 5570256915) (lf 11584834534455804051482) (lf 778327) (lf 3490127)) (node (lf 1946378251) (lf 7047028807) (lf 1630361895557480490) (lf 3539321)) (node (lf 11879653543) (lf 62127843434513) (lf 8121131061) (lf 126456320278586))) (node (node (lf 13624254603) (lf 16443187381) (lf 103972048137830297449857048) (lf 3522833)) (node (lf 117110136348821) (lf 1126002723126591642) (lf 12987084341976450662480) (lf 3375457)) (node (lf 51131384569877) (lf 7181279307) (lf 62129722712141) (lf 83572547584016)) (node (lf 102815948431499) (lf 132505178546321) (lf 13872528070710125199448) (lf 128656685744206))) (node (node (lf 918828892453732493) (lf 101717107957911) (lf 136903761928345) (lf 3162419)) (node (lf 100615582834835) (lf 1135011022027194524) (lf 128108608643271) (lf 3441003)) (node (lf 1286297) (lf 7315529805) (lf 139104396091565) (lf 113259898847256)) (node (lf 15906218155) (lf 14363025554) (lf 16846250171) (lf 131956831289446)))) (node (node (node (lf 1543626759) (lf 16174686353) (lf 12617996333166656897094) (lf 1139548160517701820)) (node (lf 10035244958226898321416) (lf 136901614297241) (lf 139103322218701) (lf 3178821)) (node (lf 10330573028832560988180) (lf 127008023109831) (lf 136904835915945) (lf 3178869)) (node (lf 127005875314855) (lf 999913480378728646) (lf 132506722107568) (lf 1490998))) (node (node (lf 13745036271623) (lf 1482805) (lf 53332287348821) (lf 3227907)) (node (lf 12013707411) (lf 103916399648923) (lf 15101321423) (lf 3424599)) (node (lf 10404224881745549475850) (lf 14027399367) (lf 138004616011947) (lf 3391869)) (node (lf 12416589993) (lf 123709085573325) (lf 139104933028053) (lf 138550948364346))) (node (node (lf 11476885643) (lf 9002857885867424759956) (lf 123709622509769) (lf 3522841)) (node (lf 954862087519248530) (lf 68723570810909) (lf 1013431976714764496) (lf 3514795)) (node (lf 14832345243) (lf 7181262859) (lf 68727060930637) (lf 1179664)) (node (lf 15771984011) (lf 8855446076609772716176) (lf 13872528070709319761976) (lf 123159664394326))) (node (node (lf 9731956875) (lf 101167352135846) (lf 6241804315) (lf 3359031)) (node (lf 100615582834823) (lf 1679561) (lf 127558852821190) (lf 3178861)) (node (lf 1843353) (lf 15906480331) (lf 1135037413930401964) (lf 128653061865496)) (node (lf 8707709976289488486540) (lf 6241853525) (lf 68727329235005) (lf 136355146301546)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 122610110882003) (lf 778303)) (node (lf 11879456905) (lf 1116994424628740264) (lf 1008927826794610844) (lf 3293509)) (node (lf 12416393367) (lf 1035945575865450695) (lf 1117020816129196200) (lf 3342709)) (node (lf 127005875298439) (lf 999912930287337614) (lf 7852417075) (lf 126456051843126))) (node (node (lf 900812294652502150) (lf 7852204085) (lf 53332287348761) (lf 3350935)) (node (lf 14161207443) (lf 102816351084699) (lf 1827023) (lf 3178841)) (node (lf 102814874558611) (lf 14564335817) (lf 138004481532075) (lf 3506557)) (node (lf 15637749897) (lf 132505178595529) (lf 138555110105268) (lf 1884262))) (node (node (lf 15944059559947) (lf 30239992635415) (lf 119311441666201) (lf 3195173)) (node (lf 47830433718291) (lf 103916399599773) (lf 1884387) (lf 3408231)) (node (lf 1269903) (lf 128656686547147) (lf 13429788193594314162220) (lf 128652524994576)) (node (lf 4094009387) (lf 696403) (lf 136904835801273) (lf 136353804124246))) (node (node (lf 1187983) (lf 1515577) (lf 1558297154291318810) (lf 3506487)) (node (lf 14429642899) (lf 1630279) (lf 127008761233574) (lf 3285391)) (node (lf 160532187676712) (lf 14027432077) (lf 13577380161132188991568) (lf 100066027552796)) (node (lf 11476983951) (lf 16443416787) (lf 14020102025498287898684) (lf 138555109113976)))) (node (node (node (lf 13355786375) (lf 11289668611578937106450) (lf 119311441649815) (lf 8658067577)) (node (lf 1812127763) (lf 1531963) (lf 1826911) (lf 3359055)) (node (lf 14564139161) (lf 1035945575865442438) (lf 59930564976683) (lf 3424633)) (node (lf 7046766631) (lf 53331750412361) (lf 203416228479026) (lf 1523770))) (node (node (lf 5033287691) (lf 12148170901) (lf 53332287332377) (lf 3514795)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 106390194929471084095537232) (lf 3473755)) (node (lf 837755303000948874) (lf 15638012041) (lf 1126029664986939562) (lf 3441023)) (node (lf 1342104577746755594) (lf 132505178595473) (lf 66528306077785) (lf 2064508))) (node (node (lf 112711552966797) (lf 11437233557518980268054) (lf 136903762026649) (lf 3326247)) (node (lf 47832446984211) (lf 139100905906333) (lf 1612345848116297798) (lf 3211625)) (node (lf 1826959) (lf 1679437) (lf 139104127639757) (lf 85772107743256)) (node (lf 7315365933) (lf 679955) (lf 136904768684216) (lf 131956428636256))) (node (node (lf 13892706443) (lf 66524279136297) (lf 6510321741) (lf 3391803)) (node (lf 14429905047) (lf 47834057990151) (lf 66527500754985) (lf 3457393)) (node (lf 12081004712) (lf 100948774286038799349235726) (lf 132507057856721) (lf 117658213859356)) (node (lf 11812520078) (lf 14564368533) (lf 139105067180221) (lf 11812520078))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe61d184a506f9 0xe4a3fdc33705e9 0x1b523fec397065e 0x13ec3f047ff8e76) (w 0x11143b648018fb6 0x1f7c22287709007 0xecc1c948058fe6 0x200c3ed480780f6)) (q (w 0x1c8438f48038fd2 0x1c7c39086fc9013 0xbd2406c57d1017 0x1c84365445788ae) (w 0x131c408c71f101f 0x171a40ac5cb1027 0x1ce430c481789f6 0x1cec38d48198c86))) (q (q (w 0x207639d86c69037 0x1b1c40fc73b0e71 0x208e26388218c32 0x19f2412c7ff0e35) (w 0xeb43aa467d8e76 0x18f436d48278fce 0x1c6a415c4e51053 0x20b630c881f903e)) (q (w 0x1462417c81b0cdd 0x841ca4831835a 0x20d61b587fa9067 0xd4c0054837872a) (w 0x20e6183831105ea 0x1ce441dc73b0df1 0xecc1dc82f4907b 0x20fe40885ca8773)))) (q (q (q (w 0x155434987190de1 0x734100455585da 0x203640688169083 0x131a421c7430c31) (w 0x20dc1cb4845875a 0x120c0b3877e906f 0x131421a84450ed2 0x1ca43334847898e)) (q (w 0x212607f81648ccf 0x212e19984eb0a2d 0x21362c783750b11 0x10a2427c01d006d) (w 0xbd2428c32f066e 0x214e197831b0762 0x182a114c23b0451 0x161a42ac1e303ce))) (q (q (w 0x141c2c448578ab2 0x20d61f9883490b3 0x141c42dc19309e1 0x1ef43dd878f0f6e) (w 0x1efc16d879e90bb 0x1cbc39886c890bf 0x218e2f282c290c3 0x104a432c07d0015)) (q (w 0x1b3c36648678d56 0x1a9638086a490d3 0x19ca353c6cf0d4d 0x1cec35c46738c76) (w 0x1a12436c6c710d7 0x1cc433f486f8c7e 0x21be43786c08cff 0x1a62438c86b0e59))))) (q (q (q (q (w 0x21ce32e82ed0c6e 0x186243ac30f071d 0x123417a473f8e7e 0x113422b4877891e) (w 0x115e0c981fa889b 0x1ec443cc3af05e9 0x19be39d866e90f7 0x19da43ec82f04c1)) (q (w 0x1c84357487f8c7e 0x1aae39d86aa9103 0x220435148838e36 0x221e1c18413110b) (w 0x98a444c19304e9 0x10d43cd488b8432 0x1b1a446c7950f26 0x1cc4397488f8d56))) (q (q (w 0x224e22c85dc9123 0x195a44ac3d108e9 0x19ee0bb867b0e56 0x18fe31f86cd0989) (w 0xbb244bc08903f9 0x12c430e48998d1e 0x5dc31b865c9137 0x18e4383859c8c6f)) (q (w 0x22762f2861c8cbb 0x59244fc07f0015 0x228e09e88a180fa 0x1ec244fc89f0f61) (w 0x4ec00548a58112 0x14fa454c13d114f 0x592455c5e7039a 0x19c2456c089096e)))) (q (q (q (w 0x86415348af8cfe 0x22ce257861c9163 0x1a7a45ac4a30989 0x22e636388b78e76) (w 0x1cc435d48bb8706 0x11d445ec6ad0d77 0x230630f87bc917f 0x21dc17a83c1099d)) (q (w 0x177c461c5af0a22 0x141c3fa48c58bba 0xf6c23a48c78fd6 0x232e31287bc9193) (w 0x23363da86270f79 0x138c467c8290d61 0x1872469c41311a3 0x1c8435148d58bfe))) (q (q (w 0xd4c1d7839291af 0x236600582f50102 0x80246dc19309e9 0xc7402988dd8326) (w 0x237e04083950726 0x138a470c1cb0401 0x129c3d948e389f6 0x1ecc44387b091cb)) (q (w 0x239e26987dc910f 0x7f2474c23f019d 0x23b604088eb8396 0x54a2b1c5630a79) (w 0x109a477c49505be 0xce428b48f187c2 0x1d0a479c58d0b12 0x89c13847438d9e)))))) (q (q (q (q (q (w 0x163a47bc0e711eb 0xf3a47cc337067a 0xe541cb833706d6 0x1bfe31e86fe91f7) (w 0x23f63c084890fc5 0x23fe0f181ed0a7d 0xf3a480c3750ae1 0x172a481c2f105e6)) (q (w 0x18ec38f89058b46 0x1b8e39d86e2920f 0xe52405c80b0b9d 0x5ec14c49098626) (w 0x1c6c48242998536 0x242e39087088537 0xdac1ad490d8d02 0x1c1639d8704921f))) (q (q (w 0x24460bc817d052d 0x1cbc489c5a30be9 0x1c09f46398c72 0x245e188802c922b) (w 0x246638387310ce1 0x173a264c8110991 0x18ec399491b8e36 0x2a399c71f0bea)) (q (w 0x247e07e891d81ee 0x248611d82430585 0x18aa491c8910e39 0xc32a89258e52) (w 0x16942e5492782ee 0x24ae22285ca9253 0x1b5a496c7310e0d 0x9b2383c7070e62)))) (q (q (q (w 0x18ac001492f842e 0xcbc18e462b8c5a 0x1bee44886fa8c5b 0x173a498c0290729) (w 0xe4a417c261105e 0x74a316c3970c5a 0x24ce10081ff03c2 0xbd249ac21904b9)) (q (w 0x8641554937876e 0x190434349398c2e 0x1324140892a8c83 0x34c0b244c9888a) (w 0x19f633e872c8d0f 0x150231ec63d0ce9 0x1502495c04f00a2 0x14ea49dc04b009a))) (q (q (w 0x20ec34f493d8ab2 0x24fe2d086089077 0x15f24a0c1cd03f9 0x22bc12d480b9016) (w 0x250e2ac8608915f 0x18324a2c3fd0b71 0x1c0437449478b42 0x24e429386831293)) (q (w 0x183c12586089273 0x79c0f581fc9297 0x78c0f481fc929b 0x25460d381fc929f) (w 0x9042dc49538332 0x255e027820092ab 0x18f436d49599266 0x1b6e39886e48c7b))))) (q (q (q (q (w 0x5d2372c4d309c9 0x160c2b6495b877e 0x257e2a1860e92bb 0x148438487210dcd) (w 0x14242c347098b32 0x258e200860e92c3 0x17da4b2c3bb099d 0x13e42ec49678a8a)) (q (w 0x25ae14087bc92d3 0x25b6042802702c9 0x2fc12283ff01a1 0x17a40fb82be92df) (w 0x6a414e80bb0486 0xbd4138842b06a2 0x1144224844f01f2 0x133c30e800b08a6))) (q (q (w 0x25c61c4838d009a 0x109c183844905e9 0x127c0b249738856 0xd4445485e892eb) (w 0xc1c224861d05ea 0x2c05d842b084e 0x127c4b8897500a2 0xc6a4b8c8e501fe)) (q (w 0x10ac21389778662 0x25ee25487b092f3 0x2f44ba838d0855 0x25d24bec49f0172) (w 0x25f4005889f00a2 0x25ec1bd80ff12e2 0x2ec005497191ca 0x10a24bfc05112eb)))) (q (q (q (w 0x10a24c0c44f060e 0xfcc1fa84cf070e 0x260e4c0897305ea 0xa7412182470c21) (w 0x11444be82710352 0x133c4b8800b08a6 0xebc1b6836f06a6 0x25ec07f849f1306)) (q (w 0x114e47284a10f6a 0x10ac1f9800707c9 0x239424f802b0852 0x114e2298971804e) (w 0x15ea4bec4a10f69 0x1c8436c49858a8a 0x261e04481648e43 0x25cc1d788a50725))) (q (q (w 0x12a43d88453093e 0x12843da88e501fe 0xa7411682709313 0x145410a85d902fa) (w 0xe4c22483f70776 0x114c0c488d903fa 0x13c45487b11302 0x227c0b781710016)) (q (w 0x12a44b889890176 0x1ed424f88e501fe 0xc3c1cb48d98942 0x2ec44f88d91303) (w 0x25c422988e5093e 0x261c4c484a90f62 0x1ec4472849f01fe 0xed443d44538952))))))) (q (q (q (q (q (q (w 0xb343bd487b8f62 0x13ec43e85c891b3 0x101c3de85a10502 0x6a40d680c90bbe) (w 0x1d943db819902f6 0x5ac06980f7061e 0x127c4b9842302de 0x1e3c0c086170c26)) (q (w 0x21f6472844908a6 0x21f24b8c04f12a1 0x21ec1dd87bb0996 0x109243ec3af06f6) (w 0x112443e80270056 0xdec472849f10f6 0x9c015842a90fb 0x26261fd82f4930f))) (q (q (w 0xe4a43ec87d12f9 0x127c43e898b8112 0x2636269882a90fb 0x262a43ec87d12f5) (w 0x127c25487b110f6 0x1ec4042889e931f 0x6644b88164913f 0xac18784210016)) (q (w 0x12a43d8889f072e 0x239424f898f07c2 0x21f64be887d08a6 0xd4425089730f69) (w 0x5944bf88a903a6 0x127c0fe8053123e 0x5e40d3887d11ca 0x114c472830f0332)))) (q (q (q (w 0x17643de49718056 0x25ea4bfc5a10b46 0x206c34f497192e2 0x25c41c6897a8d3f) (w 0x1364277481b90fa 0x263e25488a492e3 0x21ec1f084490849 0x12843d887b5072a)) (q (w 0x239424f891f0952 0x2646005898f1036 0x1ec41ca83b512f9 0x263c40d849f0952) (w 0x26560be82149327 0x14642ee81fd052a 0xfdc26c84ef035a 0x254c0b2842301da))) (q (q (w 0x21ec1dd83bd0892 0x127c1bd839506aa 0x263c40d845311ca 0x1ed44c9805100a6) (w 0x1ec443e89910942 0x20d421444538952 0x239424f8987106b 0x114c013881b10fa)) (q (w 0x8c40d849f072a 0x145a229c97b08a6 0x206e2c3858d0362 0x129c05d842b0f65) (w 0x21f6028849f027e 0x9d43c784d31271 0x2e43d9830f0f6e 0xd04229813f094e))))) (q (q (q (q (w 0xd743cf80510246 0x21f602887b910fa 0xbd249cc35112f5 0xd624a9c449089e) (w 0x260c3da498f80a2 0x263c25384a10f66 0x80249cc49f1272 0x24e4229887d0372)) (q (w 0xa04139878e90fb 0x1441ae498f84ee 0x264e188842a9323 0x265e250816b0f69) (w 0x1ecc09d88390729 0xd6c25382f306d6 0x24e44cb887d1322 0xbd241cc051093e))) (q (q (w 0x20e40b2487d88c2 0x109241cc089093e 0x5e414e442592a6 0x20e641c897a9273) (w 0xe3a4bdc53f0f71 0xe5c44f83e110f6 0x129c3d984a10f6a 0x12a43d8849f1072)) (q (w 0x10941d7838e9323 0x1ec43d987b51322 0x127c25484a70942 0xfd417a44259072) (w 0x177c12385ba9323 0x262c3d849978bb2 0x20e624f88390952 0x1eea4ccc2c30f3d)))) (q (q (q (w 0x255c005499b8a8a 0x20e422984250716 0xc444b983e102ca 0x10941c5887b093e) (w 0x239441c87b1075e 0x1ee2212c97d0952 0x1ef241cc7b709a6 0x6bc14a49578bba)) (q (w 0x2676029820092fb 0x3dc44f84530726 0x1ec424f8425123e 0x16842ec499f8952) (w 0xf924d1c4f91343 0x6d428a49a587ea 0x26724d3c5d90bba 0x247c24f839708a6))) (q (q (w 0x1ec421280f7113e 0x6c42ef449f8952 0x8040e18215035e 0x26a6229899d83fe) (w 0x101c38f85a10b91 0x132c0b580c90c76 0x8542be817b0dfa 0x7fc10081c30406)) (q (w 0x26a43de828109f6 0x1d9444f84530c26 0x1eec1de887b0732 0x1ed425487b10776) (w 0x73c10044538942 0xc3c22987b68c27 0x21ec224849f0842 0x3dc076878f133e)))))) (q (q (q (q (q (w 0x1ec43da80ff123e 0x109621284a90942 0x2392229c9490a49 0xed443c4425884a) (w 0x127e0448396876b 0x17da31dc5e70a71 0x1a3a321c6430e5a 0x1a3e1768003124a)) (q (w 0x30c0608033005e 0xbd2061c10f0222 0xfcc1f2410f878a 0x10ac38fc4290223) (w 0x239627c85da90f3 0x1822439c87302ed 0x188c3df492587fa 0x26a61988318933f))) (q (q (w 0x126624c82f30935 0x177224dc6cf0e05 0x135a4d5c5d9036a 0x88c13844ed89da) (w 0x186440f85ca935b 0x2084261481f8b46 0x26c635d873c935f 0x12044d9c61908e6)) (q (w 0x1a3a4dac4a10c46 0x109a4dbc3430696 0xde42b749b988a2 0x149c151859e9377) (w 0x11cc32186b8937b 0x108420f84068c87 0x12d41ed87928d73 0x27062a28520937f)))) (q (q (q (w 0x6cc00f8335006d 0x6ce283858e803f 0x223e209888f098d 0xf4e1ee83d30d1d) (w 0xf76231845d05e9 0x21f2231c4f90b1d 0xf04087487d88b6 0x161c0f589ba821f)) (q (w 0x1c0435f49bb8b1e 0x1ba629384730dd2 0x70c0bf47018692 0x270e0ca818b0016) (w 0x23e42c4856905e9 0x90412582c0938b 0x111440985ce938f 0xc3c215481389f6))) (q (q (w 0x120423b49c98966 0x25464a882009397 0x273602880490725 0x273e23a886d0985) (w 0x1b042cc86cf0e19 0xd442af853893a3 0x126e24d86cc93a7 0x1b3626388b906f9)) (q (w 0x130a43fc87f0d65 0x15da357c6af101e 0x120c4d7480f8746 0x63c28584f093ab) (w 0x276622284c293af 0x1d0e30c87430d65 0x26ba4edc73d0c31 0x1cec43349dd8916))))) (q (q (q (q (w 0x219e24089ae8e77 0x186439787310e79 0x1a6634c82ec8e5f 0x1762398c72d0be5) (w 0x207425f473d8afe 0x1b3c35947398e72 0x277e32087448d67 0x19e24f0c6190556)) (q (w 0x9743a286798d1a 0x374140825d8c32 0x108c014842693c7 0xe4c012838e93cb) (w 0x27a616682a693cf 0x108a4f5c3bb13cd 0xc724f6c9e50636 0x133a4f7c38f13ce))) (q (q (w 0x20b440b49f188a2 0x27ce43684c4905b 0x27d61bc8375099d 0x18624fbc3f7134d) (w 0x13ec26f483d907a 0x27ee0d7827293f3 0x177a4fec0b704e1 0x27fe28784f10352)) (q (w 0x143c500c18f09e1 0x1a4e34982ec9407 0x1bee2bb86fb0be1 0x13bc278802b0631) (w 0x281e18984f6940b 0x20c6277883109ed 0x1762504c4f90aed 0xd444f74a0b8a0e)))) (q (q (q (w 0x283e17a83b5141b 0xbb2508c1ad0a29 0x7742aa46978d2e 0x155640885c683bb) (w 0x137c272819f0a09 0x284e22889ec833f 0x131239cc7390c31 0x131a50ac3811172)) (q (w 0x1b3c36048bb9176 0x277e4ef86188d83 0x14ec29c805306b1 0x1c7638e85c6942f) (w 0x1b624efc9df054d 0x207436a46d991ae 0x20761a085388dab 0x235e30c89b108e9))) (q (q (w 0x1fe24d8c2fd06f9 0x12bc4b24a1985fa 0x286e187842292cb 0x138250ec5070b0d) (w 0xbdc1c14a1f8302 0x9c4013826e9443 0x213e0d5884e9447 0x262a474c0af11d1)) (q (w 0x12cc43a4a25896e 0x127e25b849e90eb 0x205a4f8c4ad13e1 0x17c47748178c4a) (w 0x23be259899280bf 0x184a4b6c4b712d9 0x12bc4f5461380fa 0x272e25089ca9327)))))))) (q (q (q (q (q (q (q (w 0x211a422c6291089 0x189c26448478942 0x223e251888e8993 0x219a366c4a50d99) (w 0x12844e748678942 0x22562128894939f 0x221a409c6271025 0x1f44ce4887884a)) (q (w 0x18ce3198002933b 0xa31ac6350005 0x18c4001462f8c5e 0x2a632480a88007) (w 0x5da318c65502ed 0x19640bb46498cae 0x5de32d81768cab 0xbb2175c68905d5))) (q (q (w 0x1a5417646578d22 0x19663a2861885db 0x193230cc7410c31 0x1a34323464d8d9e) (w 0x193e346864e8c8f 0x2a2329c68d0ca5 0x1ca434d40a98d1a 0x198639486608cb7)) (q (w 0x1922175c72905d5 0x1cac32b46498e56 0x1a2638c87108caf 0x1a4a317c7190c5d) (w 0x1bdc001468d8e32 0x195637b86548007 0x18ca176c6f705d9 0x1b1434b46338d8a)))) (q (q (q (w 0x192e345864a8d23 0x19b232fc68b0cbd 0x1a2c31a466d8d16 0x1a2e0d6884a8c6b) (w 0x2572349c3f712a9 0x189c423469586ea 0x1a6e00288de8d2f 0x219a362c4ad12e5)) (q (w 0x48c44a46cf8c46 0x1c4625789828def 0x26c238cc02b0015 0x1aec35047298692) (w 0x1d0609489e88e57 0x1632114c2670451 0xcac439474586f2 0x20f641e857a908f))) (q (q (w 0x1042150c2a10a49 0x11aa425c5cb1106 0x22141c2486782de 0x237e2b2881a912b) (w 0xd6a4aac8bd08f1 0xe541c7895d809a 0x163c0f5856e92e7 0x4d416149838b0e)) (q (w 0x17dc43884769363 0x27a616684890252 0x3ec4f5c0f50015 0x28a635d89da944f) (w 0x20f2515c6db0a41 0x404005483d8a8a 0x1a8a517c0f9145b 0xe0a518c5991216))))) (q (q (q (q (w 0x26da519c06d0602 0x1cac2394a3587be 0x28e644886d6946f 0x212a438c87108e9) (w 0x4ec115484b81ba 0x1b7251dc2c50582 0xbf426f84730d82 0x21c42fa4a3d8692)) (q (w 0x17c2438c2cd0252 0x224423985990a3a 0x29063528384947f 0x134002831d0729) (w 0x27bc522c35b1487 0x1d042cb8474948f 0x20ec1be45978bea 0x15742c64a498aee))) (q (q (w 0x293606e84109497 0x212a527c0230015 0x1ccc2e5484b8502 0x294617c89b68e67) (w 0x285a370c6350dc1 0x1a443794a538ab2 0x1ac22a9c1df0aa6 0x134c20785211292)) (q (w 0x1a461ed834905fa 0x21c2379c0350241 0x153c43948718912 0x15142bb454f8aa2) (w 0x2956121817e8aa3 0x162252bc5071409 0x16842ee4a598aba 0x4a42cb4a5b84ee)))) (q (q (q (w 0x92c30745978912 0x297e12585b894bb 0x1af2530c4b1099d 0x27442394a639216) (w 0x299627c858693a3 0x183a4d9c3491365 0x14e252fc60914be 0x4c1824a6786da)) (q (w 0x29a625a861c860b 0x109a39cc3a30e71 0xbd2535c4b501da 0x167a536c493092a) (w 0x18dc37a4a6f89a2 0x29c61a486cc8deb 0x297c492c3fb1249 0x29d62a285f094e7))) (q (q (w 0x11cc17b83d10845 0x108c05b83e494ef 0x14242774a798852 0x29f62f3861c94f7) (w 0x161a53fc30d09dd 0x1622540c333065e 0x10a2541c58d0672 0xc141be4a8581da)) (q (w 0x3c1c243058702 0xdf2543c2ff0826 0x18d2544c36506c6 0xe0c1be803f001e) (w 0xfe12a821e801f 0x15dc2be836903b9 0xbdc21441dd89f6 0xda41b1852084ab)))))) (q (q (q (q (q (w 0x29d62d18a7486c7 0x13c2545c8e90241 0x137a546c4f70666 0xc542144a6594ca) (w 0x2a4611e822a951f 0x215a549c2c7058a 0xb1254ac337067a 0x2a660e88a978272)) (q (w 0x103a54dc0b904e1 0xcbc53c4a9d85fa 0xc3453c4a9f85e2 0x14244c14aa185e2) (w 0xb640bf4aa385de 0x2a9e07e8a8e954b 0x17da554c8210989 0x8ec116486190c2))) (q (q (w 0x65c555c27504e6 0x10b42ee4aad81f6 0x2882558c277155f 0x28860b2842900d2) (w 0xbd2559c55b0a71 0x112c17a4ab58a22 0x14342774ab788aa 0x29fe2868a7e9573)) (q (w 0x2aee27783311409 0x117e233845f05e9 0x282c233c401132d 0xdcc3fd4abd8a0e) (w 0x14444cb47fb87f6 0x156c2c34abf85e2 0x2b0e0d7817e9583 0x24ba562c29302fd)))) (q (q (q (w 0xa242ed492f84ee 0xb543064ac78b62 0xce44cb4ac98b62 0x19840df4acb85e2) (w 0x242c2cc46618c62 0x2b3e2698acd8e7e 0x1312568c4f909dd 0x89c13a4ad38746)) (q (w 0x16ea56bc0f915ab 0xb7c3074ad98496 0x187256dc5e30ac2 0xa340bf4add8bc6) (w 0x2b8614685de95bf 0x144c2c481af0bbd 0x16c40bf4ae38ab2 0xdac1b689f095cb))) (q (q (w 0x2ba625a842295cf 0x2982575c4ad14f1 0xf5c51a4aed8732 0x130c4368476946b) (w 0x2bc61d184c695df 0x2a72579c3990b1d 0x43c5604a9d87b6 0x1d0e3a18a9c9583)) (q (w 0x177257ac4850d1d 0xe8c2a84af7851e 0x2be62b3860a8aa3 0x13ba2cbc2cd0b2d) (w 0x134c26f4afb861e 0x177257fc2f715fb 0x20cc2144b018b66 0x16bc4d348338622))))) (q (q (q (q (w 0x269a581c2f5134f 0xfdc17a49a785e2 0x2c1e26b8538960b 0x16642cf82330b59) (w 0x2c2e2d782f49613 0xb0a526c4371499 0x5c1814b0d816a 0x297a00bc411081e)) (q (w 0xc0e2f182f50abe 0x29e22afc5e31285 0xe4a587c2f1060e 0xd445594b118096) (w 0x204640884c29567 0x1a72589c3d10855 0xbc424b46578cae 0x13fc0c184e08d3b))) (q (q (w 0x2c5e17b84de962b 0x13d24c4c36d1311 0xd541c94b1989f2 0x2c761b785869637) (w 0x2c7e1d8850710ea 0x283249bc3b1126d 0x2943154a0d85de 0x2a5449282f49643)) (q (w 0x6bc2c749258ab2 0x21d44ae83949647 0xc1c4b9495d861e 0x2c7658e8982964b) (w 0x87a4c8c36d1321 0x14342ec46698cd2 0x15dc24d84c6964f 0x2cae21a84c69653)))) (q (q (q (w 0x149a590c03d1641 0x65c5034b2d837a 0x10a405b8a1a965f 0x13d2598c30f0966) (w 0xcf44184b33834e 0x15542634b3589de 0x2cde359870c8aab 0x297a03cc0790725)) (q (w 0x5fa52fc2f30aca 0xa4c2ef4b398ace 0xc2455c4b3b8a1e 0x2cf61ba82f49573) (w 0x15b20c3c4fd030d 0x126c2be44fd85e6 0x2cfe1d688450937 0x2a125a0c3db0821))) (q (q (w 0xf6c2074a85889a 0x2d1627d857c9687 0x212a5a3c3db08e5 0x1052425c5a307b6) (w 0xf6c5a4c473117a 0xc0e43b83029697 0xbbc1988a9512e5 0x87c3368698952b)) (q (w 0x2d3630185d88cdb 0x176a5a7c5b10bb9 0x28dc3944b5187fa 0x19041544b538692) (w 0xbd41bc858696ab 0x18f631e84de96af 0x21f25acc50709dd 0x18cc38a4b5b875e))))))) (q (q (q (q (q (q (w 0x2d7e2e8858696bb 0x182a5b0c5650c12 0x21842614b6383d6 0x18e436448618916) (w 0xff42dd46398986 0x2d9e12585da96cb 0x9bc13980f50459 0x179c0e48a3a96d3)) (q (w 0x203627d880c96d7 0x166c1ec8253043d 0x1b4c33384d50b32 0x87e2a786370c62) (w 0x94e30a85a30e65 0x87a031c37100c5 0xb3c16685030a02 0x172c2e3881705a2))) (q (q (w 0x168c2fa8a750be2 0x224436387050c2a 0x87e36588090d92 0x185428182830b9d) (w 0xdc609484748507 0xf6601380b70015 0x20da26ac1cd058d 0x23bc188842907e6)) (q (w 0x140e0e882c68a03 0x201a2a7c5a30f35 0x8f4163466786a2 0x120c4e746d3858a) (w 0x29d62688ad0900f 0x7f25b6c07303fd 0x7341624b6f841e 0x2dce2c181fc96e3)))) (q (q (q (w 0x13a45bac58503fd 0x2de610481fc96ef 0xe5a4b8c50712e1 0x6641004b7b8102) (w 0x8f43064b7d92a2 0x2d0c1ed88be96ff 0x2e062f2860e917f 0x2b0622d8ac110f9)) (q (w 0x13c25c1c20f03fd 0x14bc30e4b858316 0x2241ca4b878b1a 0x2e2e1d286cc9713) (w 0x21b6261886d08e5 0x225617e88951539 0x25561ed89551539 0x22f623c88bd081d))) (q (q (w 0x150429d836f06b1 0x22e645c8380971b 0x2e3e42186b31681 0x20962e7882509c5) (w 0x6b40cc4b9189f6 0x2e560c581fa9727 0x2e5e16280b90581 0x1cda5ccc1e90b19)) (q (w 0xb342d185f50c7e 0x136427b463f8916 0x29964148a648e6f 0x1b9c5cdc72109c1) (w 0x119e23385d8973b 0x1394383c7070b31 0x2e86120822a973f 0x10a22bdc5430af5))))) (q (q (q (q (w 0x23ca1ecc42307b2 0x2e725d1c1790412 0xdac1e54b9d8302 0x7a411e82e6974b) (w 0x2ea605a800a974f 0x2df40cc817903a5 0x2eae5be804f1266 0x243e24f890f0729)) (q (w 0x4825d6c28f02e9 0xe52062c0c5050e 0x72c5494835906a 0x2ebe0c982729527) (w 0x140604480fd0a01 0x2df25d8c11f02e9 0xe541c9830f00a6 0x2ed62c285d89767))) (q (q (w 0x214c40d836f0725 0x2ee610c825a976f 0xc4447783f30851 0x22be45782a69777) (w 0x13925dec30f09ed 0xde424b4bbf85ee 0x16725e0c60d0c16 0x135c29e4bc38432)) (q (w 0x260441a89c8978b 0x106441b4835861e 0xccc214441987e6 0x1b6c36b4bc7867a) (w 0xa525e4c4e50a4e 0x2f2e2ee89ab0486 0x16725e6c60515b1 0x944bb4a5b94b6)))) (q (q (q (w 0x9525e7c42b084e 0x9427b4255885a 0x168c2e44bd18046 0xbbc4288b2497a7) (w 0x2f5602f817e964b 0x40e00280090205 0x2ea25ebca2702c9 0x2f66139826f01f6)) (q (w 0x13c2491c9230be5 0xedc18e4bdb8a0e 0x168c222873297bb 0x118e1cc84628e67) (w 0x18225efc0851211 0xc2443b4be18bca 0x2f9611582c097c7 0xc725f3c36d06b5))) (q (q (w 0xcc418e4be98666 0x2fb626685de97d7 0x15e02b8059124d 0x161a02cc5e31165) (w 0xdbc2a04bef8a22 0xbf41c14bf18a76 0x2fd61d3857c97e7 0x2ca631483a31651)) (q (w 0x18a41d188b9098d 0x2bc63148af09173 0x14ea5fbc1af0bb5 0x53c24e4bf98aba) (w 0xe8c1c0414f899e 0x203e314880e97f7 0x185424189f308ed 0x18cc33149f38c2e)))))) (q (q (q (q (q (w 0x1cac1c041bf837e 0x1cae21a89ce8cc7 0x7f40fd8049149d 0x2ff611582be949f) (w 0xb125ffc1cb0015 0x2e5c5274c01827a 0x30160e08c03858a 0xd244c2883b0701)) (q (w 0x10042dc4c07874e 0x14ea604c60f0c16 0x248c2e44c0b89ae 0x7040bf49238c2a) (w 0x185c30a8c06981b 0x151427d8922980f 0x303e47987bb1247 0x248e3dd85a31245))) (q (q (w 0x303a608c0830015 0x1ef416487b70b46 0xa2c0bf81ed03d2 0x15ba607c24304ee) (w 0x304e2c4858f06ea 0x24440d781b51246 0x17ac13b8c0f052e 0x90c164851b0f6e)) (q (w 0x20c4a749238f7a 0x303c0cc81fa981f 0xa4c0bf81e303d2 0x248e1218923051e) (w 0x22943a78c070f75 0x80c103820900d2 0x5fc60681fb0402 0x301e3c782e90f3e)))) (q (q (q (w 0xd3417d85ab0d1d 0xe0c51985c9068a 0x1bf445b880917f6 0x151427d880f0df2) (w 0xd161d286170c2a 0x1ed41a28c130f75 0x2c3a7809d02de 0x1a40418077114a)) (q (w 0x9dc0fd81ff0396 0xba43cf851b0bd6 0x6d40d781790f1e 0x5921a2c2930f7a) (w 0x1eda2d5c0e50276 0x5b410a4345868a 0xd241d289f28dfb 0x1ecc21a88be97f7))) (q (q (w 0xbdc5fd87b1122e 0x5bc08d87b5005a 0x48c09a877b0912 0x83c3a780e90c2e) (w 0x7fc0be87bd0dfa 0x1e7c1a28c070522 0xb0a08dc78f05d2 0x46c48bc1650c36)) (q (w 0x8040e5800b01d2 0x248c1a28c070476 0x46e3c782e90f3e 0x46c607c07d1821) (w 0x134c24087008237 0x6e430d8165114a 0x1ed415f82c307a2 0x5bc072813b017e))))) (q (q (q (q (w 0x301c11d82450236 0x1e3c174879f068a 0x46e49187b70c2e 0x8240fd81e711e5) (w 0x1c6c2e484fb0f76 0x168c269859b0e0a 0x1edc13b8615042e 0x1ef4145828702fe)) (q (w 0x3ac13a811b051e 0x70c608411b8236 0xd1610481fb03fe 0x303c10081e103fd) (w 0x1ec41d28696980f 0x12d425b874f0f6a 0x30460b2816d02de 0x12c43d984350f69))) (q (q (w 0x2fec3d84c15896a 0x1d3c3da890f182f 0x5b40b781230ef6 0x1428d816502ce) (w 0x255260cc0e90106 0x1ecc3d881230692 0x12d425b8c150586 0x8ec3cf8c190c36)) (q (w 0x66414b82e90056 0x248c3db86170f1e 0x306e2de811b0352 0x1ec42e588831539) (w 0x12d425b8c150f66 0x220e13b86170c2a 0x2e7e17e83db173d 0x2744240816f0f69)))) (q (q (q (w 0x25dc5354c1d8c2e 0x30741e8842b130e 0x1edc2698b9f0f66 0x25de1a4837b0302) (w 0x1d3c3da812917f5 0x59c0b6816f0ef6 0x220c0758976973f 0x1edc2d1811b1836)) (q (w 0x204640885ca92ef 0x29ac24487b3086a 0x5bc08f877b0f6a 0x9dc30b861502ce) (w 0xea41678872983b 0x172426285f509fe 0x10f440486c70e5a 0x273c35e886b0882))) (q (q (w 0x2240b2812308ea 0x1d3c3da83d10912 0x5b40b78c1d0ef6 0x18544bb87b102ce) (w 0x75407582770c2e 0x220c0d4828702fe 0x1edc2d1811b1836 0x13fe21a87b283ab)) (q (w 0x1dec3a78c170f69 0x4d410384b1096e 0x2ff45278c190246 0x1c015879f181a) (w 0x1e3c0cc817f05d2 0x7543de828f0522 0x46e491811b0352 0x1dc3a783a51429))))))))) (q (q (q (q (q (q (q (q (w 0x22a4162894f00d2 0x654174879f181a 0xa3c148878f02fe 0x7560d486170c2a) (w 0xba411d82431331 0x64c441c78f052e 0x241c35e49238352 0x305449181231396)) (q (w 0x12041a481d50f7a 0x12c425b87b50f62 0x46c13b86150c36 0x8ec13282969247) (w 0x22a43cf49778352 0x64c3c7819505d2 0x22dc1a483809333 0x272e1d284c50d8e))) (q (q (w 0x5942458069114a 0x45c3bd874f0f6a 0x18540b3816d02de 0x46c4cc89230c2e) (w 0x185c30a89ca9247 0x28561ed87b29397 0x21ac23a83d11392 0x48c24586170d8e)) (q (w 0x1ec425b88a502ca 0x27344548932982f 0x13125efc4b717be 0x5945ef8399182e) (w 0x18543d884b7114a 0x2f7e245851b0c2e 0x2d1a60bc12317f5 0x59425a87b30692)))) (q (q (q (w 0x1314363886b182e 0x5b43a78bdf074a 0x59c3bd848b0c2e 0x2d1e30a816f0f6a) (w 0x2f7c5a380691395 0x1dec3a787b50916 0x59c0b6816f022e 0xc6208dc9230236)) (q (w 0x305441f4923951a 0x20fe30a81651822 0x1eca5a3c1670ef5 0x1e7a5efc7b705fa) (w 0x17c416685431156 0xe041a085a31226 0x1b1c36488b71122 0x1ed424483a5098a))) (q (q (w 0x18540b3816f0ef6 0x1a408d87b90c2e 0x1dc3a780890f62 0x12240ea81989823) (w 0x23fc3bd81fb0682 0x2e5c3da82d703d2 0x7143cf85e702de 0xa4c3c7817f05d2)) (q (w 0x30443de828f0522 0x2240418c0f0f62 0x2ff20eac11b0f72 0x7144a7879f172e) (w 0xa4c3c7817f05d2 0x20fa608c28f0522 0x186c60887bd0b46 0x1ee413b81d502ca))))) (q (q (q (q (w 0xa1c3c741d58236 0x20fe3cf817f05d2 0x7fc0e681c5035e 0x122423b4c178402) (w 0x1b7409886c10ef6 0xd0402884e10016 0x14ec29f84fb09a2 0x5fc10481eb0f76)) (q (w 0x1ee430b82870322 0x6a40c081230236 0x7c40ea89990f6e 0x90c160879e9837) (w 0x306c3c7829705d2 0x25dc3de81a903e2 0x7340e2883e9837 0x1ecc17e87b0907f))) (q (q (w 0x302a60ec4b5096e 0xa4460fc17f03d6 0x7f40ea89991836 0x1ee460b81a9107e) (w 0xeb431f4c1b8236 0x5fc3de82090f76 0x1ed43c78287051e 0x5bc174877b0e9e)) (q (w 0x179c3cf816702da 0x6a441f81fd1836 0x1ee430b8615182e 0x7560ea81570236) (w 0x22a431fcc111105 0x305c3cf81a90bce 0x3943c78c0f05d2 0x1ee40ea80eb01d2)))) (q (q (q (w 0x178c31f411b8236 0x305c0d4811b0f7e 0x5fc16c8be483ab 0x90c160463f8522) (w 0x18fc4bb82971107 0xba43cf81d50276 0x46c3df85e30f1e 0x75660b81a9107e)) (q (w 0x7541438193183d 0x305c0d4883f03fa 0x75608d87bf0bc6 0xd642e5836d127d) (w 0x1a8c404861d182a 0x185c30a83a70702 0x2e8a31fc3410f62 0x18fc3dd820908ae))) (q (q (w 0x1ef441f85610a7e 0xa1c147828b02fe 0x46c3df85e304ee 0x1d3c044807d00d2) (w 0x7ea31fc1d500ee 0x5fc41fc1af0352 0x2e5c12182d9127f 0x1e3c174879f039a)) (q (w 0x178c0ea8c0f0c7e 0x30220eac11b0f7e 0x46c3df82d9051e 0x18fe143828b02fe) (w 0x1edc4bbc2f709ed 0xf6c3488349117a 0x12dc60a87b30f62 0x136430e8617096a)))))) (q (q (q (q (q (w 0xb14160812304ca 0xb6431f854303ce 0x7543dc811b0f7e 0xa2c0bf828f0f7a) (w 0x1ffc270463f850e 0x1edc491873697cb 0x2e7e5cf87b09823 0x18fc3cf861d096e)) (q (w 0x1caa31fc1d50f72 0x1afa395c61507b6 0x1bdc17b8c179056 0x1cac3d98a6b0852) (w 0x48c3bd87b50906 0x5940b3816f023e 0x1bde0ea87b909a6 0x1bdc5cfc089173d))) (q (q (w 0x1ee40c081930f6e 0xa3c3de80eb03aa 0x245cf89328def 0x17943cf86f7180e) (w 0xa2c0bf863f0c36 0x1ee408d87bf050e 0x272c452463f83aa 0xc443d946f780d2)) (q (w 0x2fec3958c190f62 0x1ef409188a902b2 0x8ec14882430586 0x1e7c2f281d50f72) (w 0x1efc31f878f05d2 0x120c0b6874f0236 0x59c3bd816f0f6a 0x7fc0d78c0c973f)))) (q (q (q (w 0xb6451d4c078402 0x6a40bf8c0d1833 0x120c37b8b9f180e 0x5bc3bd874f0f6a) (w 0x7543dc816702da 0x1e3c174879f0bca 0x46e08d87bf0c7e 0x24ca0eac9630b71)) (q (w 0x272a31fc201038a 0x159c5d146f78906 0x7142b0853a92c7 0xe9445d45618bc6) (w 0x7044a782c49177 0xc6c17883e4973f 0x220a60fc4291837 0xaf430e48838476))) (q (q (w 0x6bc0d481f89843 0x7560ea85b683f3 0x16de1d283ad0f91 0x1e2e24084830f15) (w 0x1e843a68bfb0ef1 0x48c09e8c238f52 0x48c09d8c22984b 0x1e92611cc250016)) (q (w 0x114414e4c259152 0x9d40d48c2782ea 0x2ada614c17d01fe 0x30a404d829d0766) (w 0x7c0d4817d03ca 0x9d40c9831b03e2 0x1eea1d9c33101fe 0x1ef41cc83bf1026))))) (q (q (q (q (w 0x19455b87b50136 0x199c0b887650f6e 0xd445124667896a 0x109c0ba86c5099a) (w 0x74c33384b501fe 0x64c0f8831b0766 0xcc409882770c2e 0x2ec215801f084e)) (q (w 0x2c05c827502ae 0x7e25a80ff0236 0x2ec43628449176d 0x109c198831b041e) (w 0x2e443dd43b38856 0x5fc14487bd0766 0x4c413b86150f6e 0x109c21681a90302))) (q (q (w 0x64c05d842b05ee 0x12d407f80b904ea 0x5f41038c268767 0x4c408d81fd0766) (w 0x109c05c82750352 0x3fc00f800b0176 0x64c5e7401f896a 0x7e0ab801e8767)) (q (w 0x5fa333c615100d 0x44460f4b918512 0x25e400f80091763 0x2ede25a80ff0326) (w 0x5f414e89f70769 0x13341dd8427042a 0x1ff4527809902ea 0x46c0c98bb7139a)))) (q (q (q (w 0x4cc028804f0012 0x12d407f801f0092 0x7c0048aab0352 0x17ec4cb401f81fe) (w 0x2a7c5e384cf0bb2 0x5d461384290636 0xe9c40949f7853a 0x307e5e38516976f)) (q (w 0x22ea613c10f0b1d 0x5fa45dc6170c2a 0x134c14487b915b6 0x120427287bd0f7e) (w 0x46c3b287b7088a 0x1b1c262817508f6 0x288435188b70e42 0x185c30a83a51176))) (q (q (w 0xbdc42480690236 0x9d40d481810852 0x3fc25a8427017a 0x64c3a787b10f6a) (w 0x1dc21380bd04ea 0x212403e800b0112 0x1d3a614c4b501fe 0x12d44248c2b80ee)) (q (w 0x22ec3d84c2d803e 0x9d405e842b05ee 0x1eea617c42d0326 0x1edc3de8bb711f2) (w 0x185c23687650f62 0x2f3c1f0811b04ee 0x11b607f84b51092 0x22e42f483410ac5))))))) (q (q (q (q (q (q (w 0x271417a87bb00be 0x5d43d8817f0c3a 0x11b414485d708aa 0x9d40d481f703ea) (w 0xf8405e80b109ae 0x46c30b8c2f179e 0x22403b80ff00d2 0x1ed421684b51092)) (q (w 0x1f40058c29185a 0x11b625a801f1092 0x2e54278853303a5 0xa740bc81af036a) (w 0x64c13a861d0476 0x121424481dc8ac7 0xe0c23a834905f6 0x22dc43586ff0702))) (q (q (w 0x13ec2e7871b0e46 0x307c61387bb074e 0x9d409481a903ea 0x2f3c3db83d1017a) (w 0x112422887bd0ac6 0x9dc30b8615085a 0x1ec403e80690236 0x212403b874f0112)) (q (w 0x3fc25a816b0ef6 0x1afc41484e283bb 0x11ec3dd847509f6 0x4a430b84cf184e) (w 0xa244fb861c8e47 0x2a7c5e387230f7a 0x64c0fa87b70636 0xbdc13a81810352)))) (q (q (q (w 0x10a41e883e1017a 0x5ac3bd81dd084e 0x1f4005879f08da 0x212408d80770112) (w 0x7e07f84b5003e 0x204a0eec0bd0459 0x1c556446d875a 0x22e611d82748e47)) (q (w 0x2ab608d829d0322 0x2ede00381911555 0x1e3a00fc0ff003e 0x307e3cf82e985d2) (w 0x1de2613c4d909e1 0x22ea614c7a50906 0x10ac2168c2d85ee 0x15642c44c2f884e))) (q (q (w 0x20c0d481989863 0x30a619c1fd03f6 0xd241be40c381b2 0x30d600f8c1e81b3) (w 0xa5411d8243057d 0x55400581cb03f2 0x30d408d80fd01fe 0xac38f41f9981e)) (q (w 0x12d41008c37930e 0x59409e800b1842 0x30d460784b503f2 0x308615e8a6883f3) (w 0x27dc61cc2d702fd 0xafc16383e10486 0x6a40c981f70766 0x27de003822704ea))))) (q (q (q (q (w 0x5924b7c96f084d 0x7e409d80f71856 0x592615cc35096a 0x12d407e8c3b8106) (w 0x29a415c896e987b 0x2c07b84b50236 0x25be61a81cb187a 0xa5261fc11b0531)) (q (w 0x5d42288c419356 0x22c08d85bb187e 0x292261fcc350bca 0x1eec1a483a70a8a) (w 0x1ee430b86150f7e 0x2f1c17b831b1416 0x11442ec842909f2 0x12d408d88a502ea))) (q (q (w 0x1afa524c2470116 0x11cc17b8a419482 0x13262d184c89887 0x179461f8a490531) (w 0x30d40e68c2b0236 0x9d430e808901ee 0x12d407b816503ee 0x2c4b783e1017a)) (q (w 0x25be61a81cb187a 0x25ba524c19104e9 0x13924b7cc351842 0x2f22610c6c70ffe) (w 0x24740b24bc989a6 0x272a622c4b5187f 0x1ed445287bf0902 0x1ee430e80690bca)))) (q (q (q (w 0x5ac09a8c3d188a 0x72c61584b512de 0x2e3261ecc35039a 0x30bc3da4c458bce) (w 0x30be03484b5114a 0x30ba623c3b315a9 0x109c623829908a2 0x4ec0b280891856)) (q (w 0x7e407b84b5186a 0x27dc14a4c2f8236 0x2f415f8243107e 0x3dc0b28089185e) (w 0x22c61e81f90276 0x30d425a811b1856 0x4f461b800a8117 0x27de15d861c83f3))) (q (q (w 0x592615c15302e9 0x30be25a80fd004a 0x28de30b8a370709 0x204261ac5a30eb9) (w 0x11142d186170c2a 0x185c30a884a986f 0x2d45fe484b8876 0x1abc5a04bfd857e)) (q (w 0x30f626987968d5f 0x290630b8a4108ed 0xf4a623c3db0ccd 0x802624c34b0686) (w 0x15b2625c61d057a 0x7346224c4d86f2 0x313e0e68540988b 0x127617782f10939)))))) (q (q (q (q (q (w 0x23f2628c3a70f75 0x1aac14d478b8f16 0x23f6626860c8537 0x6540ff4c4d8c16) (w 0x179c6134c5397a2 0xce42bf83c898ab 0x9c0ff43c986ea 0x31665d48c578042)) (q (w 0x125a62dc27304de 0x1004536837310ee 0x2fe60e28bf8892f 0x176c2ee833d1421) (w 0xbc450885de98bb 0x317e62e85bb07fa 0x68411a8365108d 0x17cc2f8857703b6))) (q (q (w 0x7ea0d0c6210af2 0x74a0edc1e703d6 0x20fc11ac1ff0096 0x17ce0d781a902f2) (w 0x211e207888506f9 0xfe11880a1007d 0x8c6178810f1545 0x250e2ac8a5d1285)) (q (w 0x125e30584970c1d 0x17942d882d50c15 0x2a8e08784ce94bb 0x176a630c5590c15) (w 0x318e2d886110486 0xbd2632c34908ed 0x12b45094c67878e 0x1c1e38384de9427)))) (q (q (q (w 0xf9453c80070635 0x6d419e851898d3 0x143c2784c6b8bae 0x31be28682f498db) (w 0x1e625783bd00f1 0xb92638c04500c9 0x25ca171c2e302fa 0x186c4f7831d06da)) (q (w 0x267e4cf87b485cb 0x31ce53682df0c21 0x20ae269882b0c31 0x31d63cd843b0ec1) (w 0xf6263bc3db06e1 0x146263cc0050056 0x6440164c7b8672 0x1daa63ec08301f6))) (q (q (w 0x1f8263fc4350876 0x1dce63f8773086e 0x1da63e784450ed1 0x8b20eec24103b9) (w 0x320e1208c81853e 0x24b4642c3db0b39 0x1ec417e84e30dae 0x320c05c81650112)) (q (w 0x85c0c081930f6e 0x320e2d0827104e6 0x2842640c0f51901 0x28462678aa30672) (w 0x16ec643c5fb0c39 0x7f2644c5dd0802 0x322e19c85150b0a 0x64c6458c89099d))))) (q (q (q (q (w 0x5fc0e18c8104de 0x3ec07a800b02b6 0x17742ef84f91906 0x1ec2640c7b30962) (w 0x134c17e87b91636 0x1cb43ff84e109c6 0x284423d84cb0bea 0xb340c081930f6e)) (q (w 0x9042d987bf04de 0x56c0058c810b62 0x185464180f501f6 0x5ac3bd84b10f66) (w 0x177c27c85dd0b42 0x5ec0c48b689903 0x320614f8c811907 0x3ec00583451339))) (q (q (w 0xa34144817f01ea 0x59405c8aaa868b 0xe121a2c34504ea 0x137c36e86a70692) (w 0x2902644c4f909a6 0x12240948bc50682 0x178c0fd87bf03d6 0x187464487b9038a)) (q (w 0x1a404487b105fa 0x185c14f87b7068a 0x5ac3bd84b10f66 0xa34144817f02e2) (w 0x1bfc5fa43459902 0x7ec2cf82030e16 0x85c0e283db09a2 0xc6413a873709ee)))) (q (q (q (w 0x20c044815b114a 0x14344ce87bb0c7e 0xa7c27c83450a0e 0x5c43a787b30c2a) (w 0x3204146828902fe 0xf6c43887be868b 0x187426c8a418bc6 0x168430b861509e2)) (q (w 0x1854520861c9913 0xd2443d4a418c2e 0x17ec2d78479099e 0x185c14f85e90252) (w 0x1c3436087b90962 0x18741ed85a10b32 0x168452087b909a6 0x1dec2ec8c890f6e))) (q (q (w 0xf32644c4b102d6 0x1ca2646c2f105e6 0x134c30b83db1462 0x1ecc64487b4991f) (w 0xd163da83451913 0x1ecc14f8a410bd1 0x29062d084b10c3a 0x1ee41cc8c8f10f5)) (q (w 0x17ec2d785e3099e 0x1edc3d985a11482 0x1ec2520c4b10c3a 0xd041a48c91893e) (w 0x138436e86c108f2 0x1ee4269812907b6 0x1452649c6170bc6 0x2241ca83390776)))))))) (q (q (q (q (q (q (q (w 0x2b42034c958962 0x5940e1800b0176 0xe0c50880691916 0x12c430b83990996) (w 0x11ec09188c89423 0xe0c2c68c509193 0x23240b2806903ea 0x133c23d85f70a86)) (q (w 0x1a9c36088911422 0xbf427186dd0dae 0x1efc1668c950f62 0x176427c8be91926) (w 0x185c30a861d1482 0x1dec25887bd0f66 0x6040b8874f02d6 0x9a40c888c98f6e))) (q (q (w 0xa240bf83450326 0x1ef43da8c81051a 0x10b43d9843b086e 0xc6a1a2c76505d2) (w 0x5f4178821512ca 0x293c4d2822d07ca 0x13c22287b502e2 0x303c00587bd1092)) (q (w 0x6240c981910bba 0x9c413981dd017a 0x7c25a8429084e 0x10b43b2834501fe) (w 0x1f5a00fc2e9053e 0x1fc21a2c7730ed2 0x10dc3e047698692 0x90413747738ece)))) (q (q (q (w 0x108c19989ec8faf 0x28e651c84e09423 0xf92628c04b03f5 0xe642674c9587ee) (w 0x12342b68610992f 0x2a143d94c9985e6 0x177c3de8c15086a 0xd4177833f066a)) (q (w 0x10b413981890322 0x13fc3de433581d6 0xfe42028a6b0bba 0x59c19a812111d2) (w 0x3ac138842d02da 0xa7c08d8c1f0f6a 0x7e00f816f003e 0x7fa19ac0811765))) (q (q (w 0x2cdc2cf48e998a2 0x7fa542c3db1682 0x30fa0d6c1b1035a 0x22a44244b378396) (w 0x2fa464583949767 0x2df415e8b36987f 0x22430e85e91766 0x11340ba4b37896e)) (q (w 0x184459b4c518132 0xfdc10a894f03d6 0xebc26583b50d8a 0x1b1604480990776) (w 0x2cde177835b0ff9 0x23d264dc5131825 0x1f447548f581ea 0x59430d8920993b))))) (q (q (q (q (w 0x4ec1128916993f 0x59430d82c4922f 0x223a650c13d0396 0x177c1a24ca385fa) (w 0x62c0bf4ca5885a 0x1ec41a48bc8994f 0x6e40e687b9183a 0x69c0c581fd0f6e)) (q (w 0x12dc0c0822502fe 0x30745e44ca98016 0x1ec41a481810f6e 0x244c3de4bc9896e) (w 0xfcc43585dd0e5a 0x1e2c1e883e308e6 0x92416987bf017e 0x2f2465382d50496))) (q (q (w 0x185c30a87b10692 0xb2425b84b50962 0x7343dc81b90586 0x2c654861b058e) (w 0x2f260ac861b173e 0xb1c11e81a702fd 0x2f240e58ca1193a 0x2f2630d8159173e)) (q (w 0xd242698c1708f1 0x327c0bf4c178c2e 0x186c5e48b9f0352 0x10525e4c8a902ca) (w 0x134c1ed84e5119e 0x72c5d448cf8c2e 0x1a5264fc2c3058a 0x10045e6469583d6)))) (q (q (q (w 0x269605d89a4979b 0x2b22023c04700c5 0x12d442440638bca 0x260625989809093) (w 0x2a6250dc4b31435 0x18844c24a998bce 0x2b261db8bee930b 0x244a5ddc4b31775)) (q (w 0x18844b349138c3e 0x2d062538b4092cf 0x250a650c1c516f1 0x40452449438bc6) (w 0x1ca625487289493 0x2a7254fc337153d 0x12cc4194a9d8952 0x2c3e2598b0e9067))) (q (q (w 0x140254ac3371529 0x129459445018966 0x21e630d88789653 0x2572569c62915a5) (w 0x178c492495d8966 0x15463148550924b 0xcd23a1c4a90e85 0x12cc5924335800a)) (q (w 0x20d62598834964b 0x20b264dc1791935 0x187c40f482d8c4a 0x12be2578a0e903f) (w 0x1bea380c4a90e01 0x12ac54346fb8c42 0x1ce63148738941f 0x22f24aac4a912a9)))))) (q (q (q (q (q (w 0x129c5a448bd894e 0x2d2625b890e950f 0x1552423c4ab108d 0x12ac51e45558c4e) (w 0x288625a8a20947b 0x2932578c4a515e1 0x129c5a14a4d8946 0x329e22a8b0e9687)) (q (w 0xcd2569c4a515a5 0x2454943358966 0x105e20b84189527 0x1ce220cc4b51765) (w 0x12a44d944a5894a 0x22fe25388be8e73 0x2d4a44ac4ab1129 0x2245a449b38956))) (q (q (w 0x1cce30f87329693 0x1a425a5c4a71695 0x254461f46918956 0x15b60f3856c96a7) (w 0x15f214dc29b1685 0x185410181f51632 0x223c03486869633 0x2d0a343c6151176)) (q (w 0x134c2704bb38d56 0x24560028914987f 0x32a601584eb1725 0x218630b861510c1) (w 0x32ae3e683a50eb9 0x32b63a483a50ef9 0x14c657c1e703a5 0x28940fe85318a62)))) (q (q (q (w 0x23a46574cb18112 0xd244f44caf83f6 0x22c34887b293d3 0x88c174801f04e2) (w 0x1ee4174800b01ea 0x324c30e4cb38f62 0x13c424831f0f66 0x6440c0807d03fa)) (q (w 0x1dec17481930f6e 0x150c258816b1966 0x1edc2c784f91962 0x159c0c4817f0326) (w 0xe642c68caf0322 0x213a18fc29f05d2 0x26c19f884f82da 0x1dc0fe81d3008a))) (q (q (w 0xc7c3da83a50e9e 0x32c465785670f62 0xa7c1cc858d0b1e 0x26c177884e863f) (w 0x79c0e980450ade 0x213e657807703fa 0x32c2e882e3049d 0x5ac134826b0a2e)) (q (w 0xbbc17989f502de 0x13c2b7817f02ca 0x2403e81fd03ce 0x12c465781890326) (w 0x145c14482708197 0x15bc0bf82ef0446 0x21f41ec88c885c7 0x64c28b831b0b7a))))) (q (q (q (q (w 0x2c07a84b10312 0x244a649c2e90322 0x1dec16684d31472 0x2a8c3de816b08f6) (w 0x324c178833d0a22 0x2c07a82e30ad2 0xe943da84b10196 0x6443db884f0e9e)) (q (w 0x1ec40c081930312 0x163427c8cb1195e 0xa7c1cc82e90b1e 0x32e18f87bf0f72) (w 0xb8e3d883a50e9d 0xbbc0f2816918e1 0x7f428b833f0136 0x1ec41d2874f00ee))) (q (q (w 0x64c0c4868b1712 0x1dc17141e58732 0x7960f281ff0112 0x32c1cc8b8703f5) (w 0xc7e17e84e285c7 0x23e4551816b0939 0x64c0c4851705e2 0x1ed42c6855905c6)) (q (w 0x32c1cc82e903ca 0x26c0b4806483cb 0x64c0e78517067e 0x1dc0ff81fd035a) (w 0x15742ad83a50e9e 0x12dc2c687b50f62 0xe6417481e50962 0x3d44d640658196)))) (q (q (q (w 0x6440e7800a83cb 0xb8e60781ff03fa 0x624427ca4b02fd 0x28e600481e517b2) (w 0x163451c855d1721 0xb8c57980650a26 0x19617483990196 0x163c2898b911471)) (q (w 0x1eda065c58d0aba 0x9d40c08193063e 0x1ecc38d82230ffe 0x22c0da85cf109e) (w 0x7c30a8a3904ee 0x1ec42c784f901ea 0x32c3de858d1962 0x7fa065c2e9053e))) (q (q (w 0xa6a18fc0690302 0x13c430e87b7183a 0x1ef43df852b0a5e 0x6d41468c310b12) (w 0x22c11d87b302fe 0x2f6413a81c504ee 0x2400f861503f6 0x2a72427c2e901ea)) (q (w 0x185425f86c70d56 0x174c4794a398c2e 0x1efc2ac855f1862 0x1ec451c847b0902) (w 0x7c25884b70f6a 0x64c3db818900ca 0x28e604587b305d2 0x138c0bf84f914b1))))))) (q (q (q (q (q (q (w 0x1ac43de88290512 0x185c30a840f0536 0x1edc0c48181003e 0x1ecc13b82e90326) (w 0x14dc0fe4a4b8116 0xbf43d88089072e 0x1efc1ed8a4b05ee 0x1ecc51c8add0c3a)) (q (w 0xba40c987b70116 0x292e1b583589473 0x7140fe8bc50112 0x28e40f2817f0aba) (w 0x2442781930312 0x2a72065c0cb05d2 0xe0c427c6a31102 0xd2444a4a3985fa))) (q (q (w 0x1a404487b114b3 0x2e463dc816515e7 0x1ec4638c6a70e51 0x2fa42708b490dba) (w 0x1edc20487b909f2 0x2400384d30b12 0x1edc0ff81810f72 0x7f40c981d303ce)) (q (w 0x2414f806503fe 0x1622649c0cb05d2 0x137c0c084f9195e 0x32c3dc84d309ca) (w 0x1a41c186a30e42 0x2243d882fd00ca 0x1edc30b829f1926 0xc6426c8a8c9963)))) (q (q (q (w 0x32c40c98cb38e6e 0x1c2048c930112 0x25e2065c0cb05d2 0x2e40c981650112) (w 0x12d41388bd9017a 0x3d406587b30116 0x32e17480070012 0x5942588a710f69)) (q (w 0x1ca2538c01f0c2a 0x34c20986b10d4a 0x7c30b82fd14e2 0x1edc17187b900ca) (w 0x13c42487b30326 0x7f40ff81910016 0x1960658c0f05d2 0x2f765128bdd093d))) (q (q (w 0x21245ee80650f61 0x644005804f00a6 0x303c0ff81fd0326 0x25e2032c2e90196) (w 0x22c138800b017a 0x324e05c822c8197 0x1faa658c1c509b1 0x9ca65ac7cd05fa)) (q (w 0x6244794cb782b6 0x64c62e4cb98326 0x32de65b81fe9977 0x28e43d94cbd9976) (w 0x9c40c9808b0f6e 0x1a400f861704ea 0xe9c1748c0f01ea 0x2243d880770e9e))))) (q (q (q (q (w 0x304400f8af29473 0x7ec0e287b909b2 0xa3413287b302fe 0x20c0448cbd0116) (w 0x1eec51c82e90446 0x2d0a579cc0f00ca 0x30743d98383110a 0x221600f8617096a)) (q (w 0x1ecc647cc8f0f71 0x221430e83b30bc6 0x64c13287b718be 0x1d3c1d380f500d2) (w 0x88c04487b100ee 0x1eec51c80bd05d2 0x22145c843b3981e 0x71426c84f10f6e))) (q (q (w 0xa342e987b302fe 0x7c0fd8b690116 0x1d3c1d380f500d2 0x88c04487b100ee) (w 0x1eec51c80b905d2 0x2bcc14f8c0f00ca 0x19457985a10766 0x1854069888e8767)) (q (w 0x5fa51cc7b3003e 0x1ee41448af3838a 0x2e41ed8c1704e2 0x594091804f0016) (w 0xbf40c881890302 0x32f617481930f6e 0xb8c358898d0f71 0x32f406980f50826)))) (q (q (q (w 0x7f400f861705fa 0x7fc0c987b70302 0x32a171c2e90766 0x1ecc07f8849009e) (w 0x64c0fe837b05c6 0xba41d981ff0322 0x2d2459b831c85c7 0xa240bf81c5131b)) (q (w 0x2e4098827112de 0x64c0b2804f0016 0x25be17481910312 0x2c65ec0530c59) (w 0x1ec44b780f501fe 0x6440c981fd05c6 0xb8e17483b303fe 0x1efc4b7cac702fd))) (q (q (w 0x1ee427c8481038a 0x1b1c1a484e3097e 0x1ac435588471052 0x1ec45a183a307b6) (w 0x12dc60e87b50f66 0x1edc17184b1096a 0x7f40c081930312 0x18543dd83b303fe)) (q (w 0x194174801f0c2e 0x303c05c8b9085c7 0x12fe027800a8767 0x2e40c88b91949e) (w 0x32fe045827104e6 0x7fc0fe8191097d 0x22ca25fc0b9181e 0x1441ad87b50a6e)))))) (q (q (q (q (w 0x7f41cc836b0d2e 0x1ec40448b89093e 0x21a427182f705fa 0x173c38d87250ffe) (w 0x266413b87b709f6 0x185413a82710302 0x1ecc25f87bd003e 0xb8c03287bb197e)) (q (w 0xd0445e472585d2 0x1edc4098764997f 0x266413b811b0746 0x9d413887b10f6a) (w 0x185c39284b70962 0x1943dd84bf0f7a 0x293a25fc2e905c6 0x3d45c84725809e))) (q (q (w 0x12fe17484bf01f6 0x3242469c61711a5 0x13ec46982f705fa 0x6040c980530f6e) (w 0x303c00581ff03fa 0x3ec07f80f50f66 0x1ef4174801f01a6 0x2e4617180650f76)) (q (w 0xbf426386d509c5 0x1ed43db83a309f6 0x12c43d981810326 0x18540b2884903fe) (w 0x1ef4174801f0c2e 0x1ec417180650f76 0x1b5625f8b91115a 0xbf427186d90705)))) (q (q (q (w 0x6040c987b709f6 0x236a648c2e90c2e 0xa743db81b5185a 0x9d408d823b110a) (w 0x1ecc3da8c9118b6 0xba400f84b50962 0x1f403482e30f7a 0x1b5403b874f074e)) (q (w 0x12fc5c888ad0f62 0x158a442c0650f76 0x1f417482730236 0xb8c4428b910daa) (w 0x15c0484563853e 0xa0c06d82370212 0x1dec3b285c70b9e 0x5ac0b786471012))) (q (q (w 0x221c3da86a90d46 0x1ecc17e86870706 0x18543db80cb09f6 0xe9c174801f0c2e) (w 0x158a02bc8ad0f62 0x1d3c44280570326 0x1dc041807d013a 0x2e4436a8069181e)) (w 0xba43dd87bd097e 0x2bc2e300ca 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,1012735900909727103666564030482),(11,6937391252185562137352696987500616),(15,5973205051),(31,1378133375638200343),(35,111611974123661),(43,11811676219),(44,139103993340111),(47,9334975834338937225364),(49,1139547609687875765),(60,123708951314577),(69,14429921343),(84,130869245464505973024653331),(97,46524764892700989860755427303318700039),(98,65289853396423623583121544),(101,4665503919204690593435813925666879),(108,12322906978080524984390),(129,963870386017198219),(135,132506252378321),(136,14564352146),(141,12416393279),(167,623989790068512244248981635227),(187,222104838832168),(195,88860217178770492046499846),(207,891425031574052344718489616454),(208,63145794036037720617211347521329856569),(214,15637749902),(217,1121528813870252208),(223,2140020494574620327942),(234,9224489064268377325748),(237,15906218150),(238,134704335896755),(242,101167352160403),(252,67103315930828564245692562),(271,874023451131962454419536601117),(276,837771247530205330),(280,9298244509318174744777),(282,8633913992795328438438),(297,37783396389402547879116856),(298,999917324843294791),(302,38689094494807957900247062),(332,136351858475160),(333,38690238458670500240998456),(336,109411771653769707727052827),(370,5091464235976343886985853390094470),(372,12214329403),(373,213859239936054),(374,220457719136328),(385,9335169523212338495688),(386,6775131975356348764950071230414920),(399,11811479567),(410,968388282986971275),(418,1117015867252736089),(433,1630361895557636173),(440,12765570287955020832797),(473,579423040373156577526105702487),(474,123709286916303),(476,116562259992721),(484,1067481219825541326),(489,3210107309380807507974),(492,8191327264457341853834),(494,123709622419609),(523,977399330801049742),(524,968376736503939206),(530,95),(550,119311441690777),(553,1914089222441615402),(555,127005875372202),(559,136903761952921),(561,132502963167313),(563,1135044010866090200),(566,299615645461932319828600889361),(587,9335178530960275210428),(588,138553499295900),(589,13023977838920633810992),(590,138553297805468),(591,13893189830),(594,4169401060405654708286),(599,71032878418060948539039944),(612,37783396411922746180034585),(618,1126029112009703578),(630,15235342503),(638,1080994218402029740),(639,117655865139289),(640,14430101639),(641,9224430485583491711115),(664,130305752514731),(679,1116992771535577142),(680,111225787599529900205940815),(681,33853944816845430664527933),(682,36574286156395327020269648),(687,1139544862318485724),(688,139103993348269),(694,1080994218401956011),(701,13577871061738244931632),(715,7708172398800220013483080171347997),(725,999901931882307726),(731,1080977166776803345),(761,128655344214185),(777,15771943051),(780,233105055793214),(789,213856219643910),(790,69521425946094037854437510),(791,218254266155014),(792,213308745809960),(793,222652312666118),(794,224851335921670),(795,224853617901608),(796,316950433453469274220673040444),(797,1062978719843958971),(798,1400676665629884486),(799,837764649587949706),(800,3547451),(801,316950432973840416405159755836),(803,3547409),(804,216057524879400),(805,3350807),(806,3514649),(807,3547417),(809,3547421),(810,220455571390504),(811,179775788908616),(812,237503102304318),(813,3187015),(814,229255959691314),(815,3350823),(816,2140056523923073073162),(817,12802463769505168965646),(819,3579064712151066451994),(820,14757656497436332810258),(822,207996898847108949220239237138),(823,3383607),(825,3449143),(828,3547447),(829,172077059768360),(830,3121467),(831,3416379),(836,3252597),(837,136355079839911),(838,218258695880776),(839,3099395317538511470598),(840,3984978661712146915407),(841,136355885244595),(842,130307833077937),(843,1585384724699553872),(844,224306009833544),(845,67103279131938002254094475),(846,1008927826257715356),(847,3088719),(850,3481935),(851,3514703),(853,3383639),(855,38689205319407381657608214),(857,3514711),(860,73752592532275843088703636),(861,3416411),(864,3514715),(866,38884584388055634319530639655255064710),(870,38689205292379186219532358),(871,68725987016766),(873,1126002723327918234),(876,2941263),(877,3416427),(880,198463056855046),(881,3383659),(882,1612347497383510054),(884,32342381659918725506744362),(889,4381495706021261461097490666356870),(890,200664362090536),(891,32342344698860637201244174),(893,37783212016548400826384464),(894,1080961228892078233),(895,3481969),(896,3948044635120364806186),(898,3383667),(899,4280113056093288677446),(900,4280131072690821414986),(904,8302003220902328230038),(908,109412615340170),(910,15348267596606889328728),(911,8191322758658691088530),(912,3449191),(913,127006076756103),(914,96767426314379),(916,12322906983028797079631),(917,4464548965584940294170),(919,209465555796030),(920,15200693646216236204092),(921,37783396411922744837865497),(923,128658364219558),(924,4722848418612812308542),(925,15237433991633413128214),(926,9187577559523492823249),(927,230906032537662),(928,11585118262331840020509),(929,4722830402015615115326),(930,1085489020191482032),(948,1135035757279961163),(953,7896134288640320413774),(965,138553498763357),(1003,1103483076057931942),(1020,12322934001327489499206),(1021,14832836817),(1022,999912930287362190),(1023,3383655),(1024,9150621011627119288416),(1025,9150621011629736509529),(1026,9150666047626010296409),(1027,4722803380417514938394),(1028,3449209),(1029,316949224232533276310196650032),(1030,316949224343254281395974570032),(1031,13577312604388730871887),(1032,316949224343182218854402818104),(1033,299615645461932319830211756057),(1034,316949224343182218854134317112),(1035,13872496542763753201752),(1036,227057741840446),(1037,9150670557827942711496),(1038,1126029664987136075),(1039,4612231005665252327480),(1040,194072393007166),(1041,4722803383716452892734),(1042,316949223900487379383126261798),(1043,8855473062466563088465),(1044,3481959),(1045,38689574294822350798438438),(1046,36574286196931022201487422),(1047,2596448042192239092483072089964566),(1048,9150666051479267770566),(1049,972895730972352647),(1050,1040449725315334286),(1051,8191331766408306016398),(1052,15705358435),(1053,3023183),(1054,316950433158366405036788400176),(1055,12416532649),(1056,129205166981262),(1057,235304079048766),(1058,12987016787982040104977),(1059,26599578134329822517215302),(1060,118209782169742),(1061,4612231001815283851289),(1062,132506722082992),(1063,1508762505924239439),(1064,999917328803635350),(1065,8892366588004559020166),(1066,1139548161054187691),(1067,1139543212648366288),(1068,1121528814205984944),(1069,127558852821175),(1070,1017879494000427062),(1071,103914385932346),(1072,37782916796574629567627293),(1073,1139514072368562330),(1074,9799065734),(1075,9150598489787470610632),(1076,3514721),(1077,3383643),(1078,38689205319407381657567306),(1079,2842939),(1080,38690238436155800303394845),(1081,3099395317540793450536),(1082,1040449725382910154),(1083,139103322218696),(1084,1130521717258764434),(1085,123709286916174),(1086,136904298930380),(1087,2810167),(1088,3449175),(1089,1126002723596443818),(1092,127005875388566),(1093,11437260581316103290902),(1094,9150593984536427307062),(1095,38689205292383034577305622),(1096,3416445),(1097,1121530462063755417),(1098,3800425643785434251278),(1099,13892976810),(1100,213310893555784),(1101,2048225),(1102,16980361403),(1103,9799065678),(1104,122056126677131),(1105,122058341269643),(1106,1171534),(1107,102814740201606),(1108,12550627462),(1109,129758144315579),(1110,13892796566),(1111,153522700935649406041897353242),(1112,11584834534455804092442),(1113,16779059407),(1114,12987084341976316436560),(1115,3383631),(1116,833266548525547670),(1117,29319698108434588064948238),(1118,3247018815225405685786),(1119,414379550068752410),(1120,16644055165),(1121,626472924550663521501164847320),(1122,76473745654665222811222200),(1123,9298280537558256320614),(1124,2564891987854747256119669303428289282785665083),(1125,16644055153),(1126,16644833409),(1127,32342566095822169307398166),(1128,1544791853705510950),(1129,257522661258232982507863982102),(1130,139104127533245),(1131,4722789871817656352794),(1132,85770296074299),(1133,127558852591799),(1134,127005875323022),(1135,76473708761179823231574216),(1136,102815478431883),(1137,13208413754460270542886),(1138,136905573728361),(1139,1053965465020031072),(1140,11812520075),(1141,102816149520523),(1142,113812004274315),(1143,968389382498336903),(1144,8191327264458348347539),(1145,9150670557827942449320),(1146,102816686727315),(1147,842274297670213779),(1148,132505715417264),(1149,594278926894212714844285698190),(1150,626473226745220435611039006892),(1151,1126029113016426669),(1152,1135039063399211180),(1153,1080987070167130256),(1154,13872528072909483868216),(1155,15532735039543343513656),(1156,8523395675534191083655),(1157,3449203),(1158,3039547),(1159,8634076139426088599690),(1160,136351858475181),(1161,1711436585998450748),(1162,102265051635847),(1163,6936818044360979538062),(1164,3039543),(1165,15200693644016407478328),(1166,118207634555014),(1167,14429642890),(1168,1126002723596443802),(1169,69823804974949734867583110),(1170,1139543212648243404),(1171,1918659564040838266886),(1172,13872528070708245995576),(1173,1126029114626760843),(1174,3416435),(1175,824250001340702771),(1176,8191291231259122057351),(1177,1053944578527314058),(1178,11437260581316170539030),(1179,132505379938511),(1180,1116994424494465176),(1181,1126029114626662539),(1182,9335178533710799323306),(1183,101716906573994),(1184,129205167063182),(1185,1139543212648267957),(1186,136355885293748),(1187,1139548159443697781),(1188,3481963),(1189,1139548160517701813),(1190,15906218126),(1191,12684992654),(1192,11409891470),(1193,123709622509772),(1194,3800425643785434251290),(1195,134154915610744),(1196,1053944578527420558),(1197,8892339564757392785560),(1198,8634116676221453066444),(1199,1139548159443697773),(1200,1085497268072218825),(1201,1139547061341700269),(1202,1085491220020134095),(1203,14020088508102268911676),(1204,136905573990505),(1205,136343267500057),(1206,113810661916807),(1207,9335174025159879524520),(1208,1121528814071767238),(1209,8634076139976448901318),(1210,116008879734918),(1211,127008760971335),(1212,69521425950599287017750662),(1213,1126029662772084842),(1214,833265998702715032),(1215,127557845360757),(1216,1040449725315760270),(1217,9298244509318241714380),(1218,13577366650333239574576),(1219,999917328870465671),(1220,121510599155912),(1221,122059751022794),(1222,579425459811504062686618009734),(1223,747680009636225049),(1224,121510196502728),(1225,1085491219147604103),(1226,1080963428250878096),(1227,1135044010866049236),(1228,127004801458239),(1229,131949784834155),(1230,9187559531376322674827),(1231,16913268865),(1232,136904768684149),(1233,136903694131305),(1234,14832787611),(1235,9335174029561080512725),(1236,977398780709625990),(1237,136905573990569),(1238,828762948898046099),(1239,4722803383716721393726),(1240,1126003273486450845),(1241,32342566118349514568499279),(1242,563003285238792254),(1243,3099408829990284967942),(1244,9187491980683735875734),(1245,9298244509318241820880),(1246,916185040805901156987932467227),(1247,122607760990262),(1248,13356005721448725102666),(1249,1040430481446068370),(1250,8892375597952793968813),(1251,1126034609567867050),(1252,1040449725517127830),(1253,32342344757416230731784206),(1254,999913480378343563),(1255,4722803382616941281306),(1256,4280086029547319476298),(1257,9335178530411660304589),(1258,4722803383716452745245),(1259,1085494518957400233),(1260,106390195037559124554121241),(1261,228707009282110),(1262,38690238350587407786033181),(1263,38689094494810157191938074),(1264,38689094494809606832078874),(1265,316949223531480426020239458329),(1266,999917878962176135),(1267,999913480378728583),(1268,316950432973898964299625750557),(1269,100615448510598),(1270,69521425955105635693084872),(1271,69521425946094587946287304),(1272,1121520017039089872),(1273,3579028678956000976922),(1274,1067476821644869837),(1275,122058341507227),(1276,13208413754460270772294),(1277,824256049930616982),(1278,950360688727310483),(1279,1121523315976634537),(1280,1044962122311065769),(1281,1121523315976364201),(1282,8560329705974331457736),(1283,1040455772629418119),(1284,13577853047339735679056),(1285,1121530463808970968),(1286,71032878404550149388493005),(1287,103375480398456633684475911),(1288,70428415494743934782554318),(1289,75264118786712700272099528),(1290,1753171),(1291,9224435015574619799756),(1292,100949475365906288218857546),(1293,1040450275608510671),(1294,1121528814205984976),(1295,1612380482799722594),(1296,827009236169686802115452338255),(1297,101167352135815),(1298,13960339658),(1299,12282159242),(1300,190773858123838),(1301,1878060425422848074),(1302,968374535333232778),(1303,118209782145162),(1304,184175983083602),(1305,100949106390483070995275783),(1306,373842204814802950),(1307,27808319472989616575340558),(1308,64683102702986070149554235),(1309,9224218816401273946282),(1310,264950604278852041717978906703),(1311,69293514628535288417087116678217302098),(1312,5050926651450052407467084469461021),(1313,569519521350406864456052703371),(1314,4746653366775841286068112920764616),(1315,579425459811504063240736440520),(1316,118209782366343),(1317,114912791191690),(1318,12618009843415447429145),(1319,96768433021074),(1320,26297235985448174767718406),(1321,76473782548158868056817868),(1322,103916265373864),(1323,75264524642109967228846280),(1324,3948067150919813947406),(1325,13651712129605042642994),(1326,1139547610761617589),(1327,9335178537559492624589),(1328,123709823844560),(1329,3039579),(1330,128457260727661745998151750),(1331,9224435015574619922637),(1332,2048215),(1333,118761685926041),(1334,139103053611165),(1335,203424885522482),(1336,3123862503894957419252861578502203),(1337,9335178537559157080281),(1338,127006881423459),(1339,856721610538433527595022237767),(1340,999917878962192582),(1341,1085494518957547718),(1342,15772401851),(1343,1121523315976626377),(1344,132506990485703),(1345,132506990485680),(1346,3615985225196395446294),(1347,3394592767815082098710),(1348,12322848430735546228806),(1349,534854176828931903333271257224),(1350,127008761258150),(1351,8523395679932774531207),(1352,103916064104594),(1353,1126002723394896011),(1354,9335137990867584409801),(1355,9224218816400468451467),(1356,1058449279075721355),(1357,828762947153215635),(1358,1540287703315832911),(1359,122060220801225),(1360,1040453574210543817),(1361,8892344075504718643412),(1362,1139514622124392616),(1363,1040453574210543751),(1364,4722803383716721328190),(1365,837770147146154130),(1366,74960226935665382218850367),(1367,136905573728345),(1368,136905572950073),(1369,9224457533572756660429),(1370,1121528814004502732),(1371,136903762043084),(1372,1121523315976560841),(1373,8560329705974532849870),(1374,9298280541963484373208),(1375,1135044011470029001),(1376,9187564045425740357849),(1377,101716906614956),(1378,1121498024121827481),(1379,1139547610493149365),(1380,1121528814205788361),(1381,1135044009792250057),(1382,4722888954308798857278),(1383,38689906354235025492951102),(1384,127008761233513),(1385,1585329197751697487),(1386,842273746773524627),(1387,968376736504135827),(1388,138554908508349),(1389,1139539913106366621),(1390,16980467934),(1391,1121498024323219628),(1392,1121523865061089449),(1393,9335174030111171870889),(1394,1139547611365474472),(1395,1121520016703463627),(1396,118761685926086),(1397,1013428677844304070),(1398,123709823844433),(1399,38689205319407381657501722),(1400,1585329197751664719),(1401,129204697260200),(1402,28110329535414449461084166),(1403,1121530462130856089),(1404,9335178535360469106861),(1405,1044962122311327951),(1406,1612347497450889286),(1407,1612398075187101799),(1408,1121515068766748853),(1409,76473745650164371560169672),(1410,134704336044232),(1411,1126029664987168970),(1412,112443752373287389384835154),(1413,1139547611365736648),(1414,9224218816399394660499),(1415,118761685901513),(1416,8191291231262544846987),(1417,999917328065019987),(1418,13208413748962376736809),(1419,1612398074985767010),(1420,911193691685830496106287071295),(1421,8670969628123867496587),(1422,9298244509318241714379),(1423,9187564043225576104141),(1424,1751928294405693446),(1425,1085495067505270953),(1426,1053960524197863574),(1427,1121530463137759433),(1428,4169450606599229603919),(1429,106390195037559124554080336),(1430,13355924648406880313355),(1431,1040455772629557383),(1432,1040450275608486035),(1433,1044962120431968425),(1434,9150666051479267909830),(1435,8634076139426289926282),(1436,1139543212782157992),(1437,1121523315305160857),(1438,130306356682952),(1439,316946806048821131826755403793),(1440,188022394642454),(1441,188022394642502),(1442,111225898316026437949849648),(1443,1253404),(1444,128656753606794),(1445,414378999440523286),(1446,9335174027911947329752),(1447,1139547609419415733),(1448,1121523865128444088),(1449,576949579732933302138698842246),(1450,15975159623998677270554),(1451,8892375600151817486536),(1452,1121528813870399686),(1453,1121520016837714127),(1454,205060126621702),(1455,9187582063123053093072),(1456,626473226929692370600772370637),(1457,9335178535356912246957),(1458,138554908549300),(1459,1121523863249158325),(1460,837770698043064486),(1461,8670816494189987397805),(1462,96768164503687),(1463,132502560841870),(1464,1126029112076886170),(1465,1085497816351326350),(1466,1085495617328038030),(1467,8892380109250009637006),(1468,132502762373262),(1469,999912930287337611),(1470,1035927981263011974),(1471,9335178535359059763379),(1472,1139540462862303419),(1473,132502292406414),(1474,127558852821161),(1475,8892389111500186714283),(1476,122059751022790),(1477,38689205292378636128141329),(1478,9224430507025847632010),(1479,4722789869618968641558),(1481,1049465169229701254),(1482,127005405561001),(1483,1126003273486385299),(1484,1085497266528559277),(1485,1896072624640639014),(1486,1634898480936575074),(1487,1126002722790916238),(1488,134702389682322),(1489,1117025214578606253),(1490,8265082710607321956496),(1491,1135011021960126620),(1492,98416425255046),(1493,70730646787499309766131846),(1494,9187487456740995465360),(1495,127005942538390),(1496,569519521387313862849040892038),(1497,227055057428550),(1498,9187577559522083479729),(1499,102266863534215),(1500,11437260581316170539046),(1501,968391031765778567),(1502,1040455773166624934),(1503,1612398074918617126),(1504,76473782561663618685304988),(1505,1666395639304904759),(1506,1062978720112394410),(1507,1049460773398061206),(1508,6899834467178045816895),(1509,9187577545776375971992),(1510,16443482301),(1511,69521425950599287017750671),(1512,127008760782983),(1513,13872528072909483999288),(1514,76472122066435818657104020),(1515,999899732926120074),(1516,101167352037514),(1517,1121528813870399654),(1518,8892366589103936454790),(1519,126458199138375),(1520,1139544861982818491),(1521,9335092956520846581959),(1522,1860043827621675046),(1523,128657693171850),(1524,1049465171377447046),(1525,1035947225669755014),(1526,1121523865665282232),(1527,1121528814205796553),(1528,1126029114627170474),(1529,100949106390486919353589774),(1530,111225898279992691517685777),(1531,1121530463204548777),(1532,1126032413766205613),(1533,32342344698860637201317905),(1534,56826413423925238221193367),(1535,102815814008966),(1536,1126003273486385291),(1537,1126003273486434474),(1538,1126003273486434477),(1539,842274847224807566),(1540,9335178537559156818100),(1541,1126029664987168938),(1542,102816418193576),(1543,1196175),(1544,70730499339660704533758054),(1545,9298244509318241452204),(1546,14966267993),(1547,264950301272548306475725144090),(1548,76473782304935348033396906),(1549,8486452646690822439046),(1550,14966120519),(1551,12483739711),(1552,1589827299887857702),(1553,4746593925704502560102323145138234),(1554,1008891537675518010),(1555,128658431598758),(1556,1008908581582118970),(1557,554663635456598577389639958668),(1559,118210855911559),(1560,1139543212648366256),(1561,1035929631336038570),(1562,1134986279055695888),(1563,37783396411922745039192089),(1564,851283145991192733),(1565,122056126677127),(1566,1035927977034801206),(1567,1612347497450889254),(1568,75264635254997872939532440),(1569,60147527928089909834366990),(1570,1058470171071963274),(1571,3579064714899845521434),(1572,3210107311030276784134),(1573,999901932754788494),(1574,76473782561672416254722220),(1575,1126029114627145915),(1576,67707852753736056270364828),(1577,127008761053319),(1578,1130531065322496166),(1579,11812397191),(1580,98418103083146),(1582,9187577558973266985127),(1583,76171514195260712118812839),(1584,9335178535360469491900),(1585,9335174027362191507637),(1586,12765628835850359529498),(1587,1085484072456257681),(1588,569519521424225368697598492872),(1589,131957033476281),(1590,1121523315976249510),(1591,1121524415823773900),(1592,15827788357033611886671),(1593,9335151509361906786461),(1594,9150404799260976144438),(1595,12765570287955356377117),(1596,999917878961823879),(1597,1117024664621293736),(1598,108863933186183),(1599,1008889887535603799),(1600,616562149611430011120975863867),(1601,102266930913449),(1602,203417436479538),(1603,139104664404189),(1604,616564265231614326820588478523),(1605,8597218681173321253006),(1606,1080981022584717456),(1607,70726440555999503080611903),(1609,102266662445211),(1610,16443400338),(1611,1013431976714764369),(1612,626471413208890032881357258924),(1613,9298280541963685331113),(1614,12550799499),(1615,9224218816399394660486),(1616,132506923147406),(1617,316943783475977141976411267094),(1618,8560298174177856389209),(1619,136903627759817),(1620,128106460790951),(1621,9298086833846011830353),(1622,7600761199081552486428),(1623,1067481767030948006),(1624,15235129515),(1625,8634116675671562698886),(1626,9298194954321929101383),(1627,101167352119462),(1628,9150670557824788332711),(1629,9187577558970179969191),(1630,569519521350402341061121892486),(1631,7489774458527545868314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457753,get4 s2457753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1462032c53309b1 0x328a084c4f1151a 0xb8e1d182838c2a 0x1fda0f2c1e502fd) (w 0xc7225fc7eb09f6 0x13c1cb87fd1092 0x32a299c4b700a6 0x1c7c4bc40cb896a)) (q (w 0x64c0c884b501fe 0x63c5b445639836 0x1a1e03680928b8f 0x176a36ac5e90c39) (w 0x88c136471f8a0e 0x221e0c8800a910b 0x120c5774b9197b2 0x5a43bd812915df))) (q (q (w 0xd0400f86170c2a 0x30b613482009837 0x28944e68053115a 0xba407d8aac98b7) (w 0x1ec460d8a24955b 0xe641d683a30e9e 0xa742de88c89837 0x85418e817d0662)) (q (w 0x9d40d4808b0326 0x4fc00380b904e2 0x289c456816f02d6 0x1ec43da84b71712) (w 0xba414f874f074e 0x306c1cc857300ae 0x23240b887b49193 0x177c3de48c99836)))) (q (q (q (w 0x60419888d309f6 0x1ecc34d87b716a6 0x212446e820101a6 0x273417b8053115a) (w 0x1ec45c48a2518b6 0x12c40b8874f074e 0xe64174801f0f6a 0x232403e80051836)) (q (w 0x1d4c1d387c29193 0x316e1ed88bc9837 0x24c2648c22d04d9 0x1aac5a04931810e) (w 0xb344894ca38d8e 0x14ec5f885709983 0x330e23d8c768ae3 0x80c00f86151019))) (q (q (w 0x202a406c8c900ae 0x15c101801f0c2a 0x3ec555480b9192 0xba414f800b0322) (w 0x1dec2448c76998b 0x31de37c886b0266 0x331e1748c2d02c9 0x330c30885d51481)) (q (w 0x4cc63b877b0f7e 0x21143da84b1198e 0x1be4381886b10d2 0x7ac0f4801f0c2e) (w 0x237466282070e9e 0xa240bf81e1181e 0x1ecc02b81af05d2 0xbf460b45d58116))))) (q (q (q (q (w 0x18b43dc83db0f62 0x187409180510bc6 0x1edc6628005198e 0x60404587b311ba) (w 0x5fc60781e10402 0x15c0d782e90512 0x1ec42d08c8e9483 0x186c25b860b0a76)) (q (w 0x1ecc46484d71482 0x1edc0f581e90116 0x5fc0f08c0f11ba 0xba402b81af0512) (w 0x12c436687b49483 0x1443d8816505fa 0x1ee45e283550682 0x185452087bf130a))) (q (q (w 0x7ac4648203003e 0x303c46e87b7198a 0xba4144817f03c2 0x22c3d98057035e) (w 0x7846078c2d0baa 0x6bc174828902fe 0x7c1d945d580ae 0x9d43d984d91822)) (q (w 0x13da1d9c08905d2 0xf6c2cf49239246 0x2c6437c87051483 0x9d410b87b31192) (w 0x22449184d101ea 0x5fc14f80090c7e 0xba402b81af0512 0x2c6604585d5000e)))) (q (q (q (w 0x139c4d488bb1911 0x7c4918b1905ee 0x1c103874f0116 0x18fc04487b100d2) (w 0xa240bf829f0012 0xba42ea8057035e 0x22ee1ed884689cf 0x1edc5e282fd0682)) (q (w 0x232400f83b309ce 0x7ac0f0808b0f66 0x2243d880f5000e 0x5fc14f80090c7e) (w 0x15c2ea81af0512 0xa7c31f815f05d2 0x240d7828902fe 0xece17480570baa))) (q (q (w 0x1b341a0834912f5 0x12c460e87b10f6a 0x7c30a861b096e 0xd2462d44e79192) (w 0x32fa366c2fd003e 0x1b343dc8bc507b6 0x25fa366c01f05fa 0xd443df887110fa)) (q (w 0x2d4c4c6805907b6 0x2eb436687b10c5a 0x59409181310ef6 0x7d40c987b709ce) (w 0x1c00480f50766 0x78410381eb0baa 0x1ef43d9828902fe 0x185c30a808b035e)))))) (q (q (q (q (q (w 0x2a6a1d9c05705d2 0xd5431644e781ea 0x139c45645d5800a 0x25ba366cb91144e) (w 0x28940f589011916 0x14cc4a88355178a 0x2a2a438c089000a 0x5d4481803508b2)) (q (w 0x273409986c50132 0x3fc1388849164a 0x142998951096e 0x1b1636688710112) (w 0x2242b988fb0bbd 0x2fb402b8099096e 0xcc42ef48fb870e 0xd4c47d89731486))) (q (q (w 0x21c4362862d16a6 0x22436680050a66 0x15c17487b1096e 0xbf445d43318ae6) (w 0x1b161a488c9003e 0x6444bc81dd1975 0x12d407f827104e6 0x21c62b982e9053e)) (q (w 0x2f6245dcbb30d8d 0x15ea47dc1f1039e 0xd04358853d0dfe 0xf6c26b8847081e) (w 0xbf436287b911f6 0xcc41bd88710f66 0x7c30b861509b6 0x232402b820305d2)))) (q (q (q (w 0x64c1bd8cb28663 0x1334640457b85d2 0xe5c17b8a390f6a 0x15ec3d884b7144a) (w 0x1f430988dd00a6 0x2ebc5ec80fb01fe 0xba419887b70326 0x280c10a43319192)) (q (w 0xecc19887bc8af7 0xece5a087ce8663 0xf44362c34908f1 0x1ecc5e2842b0f72) (w 0x1ec410a82fd03d6 0x1443da849f02e2 0x48c2738b91098e 0x238c17b8c1d02ca))) (q (q (w 0x1c0c43587ff10d2 0x7c427d857d0df2 0x1edc0c081f50312 0x185c30a8baf04e6) (w 0x15c10182e9003e 0x139e19888c90ae6 0x13ec13a81930f6d 0x6bc14e880b0476)) (q (w 0xba427382770236 0x139e19885bd00ae 0x236c3da82f7111d 0x13ec10a87b702e2) (w 0xa74405817d09f2 0x7c30a8277035e 0x34c464857300ae 0x1ecc07583310b7a))))) (q (q (q (q (w 0x1c0e17484e701fe 0x8b2405c4d90211 0x15cc14f880b02f6 0xcc42de870304de) (w 0x3d407d800b0c26 0x1be2381c2e909ce 0x1ec42be82fd0e76 0x1c0c3db853309f6)) (q (w 0x7c30b86150402 0x34c46480570406 0x3ec0058c0f0662 0x139c07f87b301ea) (w 0x164c270453385d2 0x1be435587ff0822 0x1edc40684fb0afa 0x1ecc29981810326))) (q (q (w 0x80c00f86170c2a 0x34c19888c900ae 0xcc617484e701fe 0xa2413a8aad13d5) (w 0x5fc1748bd90476 0xcc43dd820d0412 0x161451244e780ae 0x149a299c4f11246)) (q (w 0x136429945938692 0x804029804f1092 0x139c002807d0c26 0x15c17481930f76) (w 0xe9414147038662 0x156c033816b0f6a 0x1c0c3db801f178a 0x1eec107874f0412)))) (q (q (q (w 0x21243d980570662 0x289c442428385d2 0x1cee0f881cf0016 0x34c513828300a9) (w 0x1cec2a0861b02ca 0x15c106820902fe 0xba44248bdd0f62 0x1c0c26b83310f76)) (q (w 0x8040dc85928507 0x20a44a484e50302 0x7c30b84130d62 0xba442487b305fa) (w 0x1cee38187b709a6 0x29c425883a50f69 0x1cec069880b82ca 0x83c3a782830f72))) (q (q (w 0x2f743d882fd00ae 0x1c0c3db83310f76 0xa0e17488490f66 0x1eec107880b0e9d) (w 0x1cea405c0570662 0x1ee4405873b81a6 0x1edc5ee87b105fa 0xba442487b30e06)) (q (w 0x184a405c3310f76 0x3082406ca2704d2 0xe942a0869709a2 0x9d43da818103e2) (w 0x20340b2861b0962 0x8ec14487bd1016 0x2f743d882fd0506 0x83c3a787030f6e))))))) (q (q (q (q (q (q (w 0x1eec106820902fe 0x21243d980570662 0x2e2c3da428385d2 0x5943d884b1183a) (w 0x1d3c00f8615115a 0x15c19887bb041e 0x1ed4296889a9017 0xdf41cc83a50b0e)) (q (w 0x234c35884f90d4a 0x6043d882fd0826 0x7c30b861306aa 0xcc43dd820f0e9e) (w 0xba442487b300ae 0x1edc1a0880b01a6 0x1cec3dc480d8e06 0xd044058a27101a))) (q (q (w 0xba438187b70506 0x21c646787b28e77 0xeec3da8ca3098d 0x21c417b8b890732) (w 0x60439d87b1096e 0x203402987b90402 0xd0440580d3144e 0x185442487b30506)) (q (w 0x1edc174801f0c2e 0xa0e19887bb0e06 0x1ed409889f30ef5 0x1441cc83bb0016) (w 0x1eec24f8b890682 0x12dc14181230662 0x5d462881208e77 0x9c4366823f0266)))) (q (q (q (w 0x2f7401a808b01fe 0xeec1c3832f0762 0x5fc107870305d2 0xcc43dd820d0412) (w 0x8fe39d828300ae 0x202e30b861515dd 0x1eca406c08b04e1 0xd04111880d18b6)) (q (w 0x2734512800b144e 0x12dc39d82f7047e 0x5fc174801f0f62 0xcc43dd820d0412) (w 0x8fe141812300ae 0x1ee439dc9430f7d 0x22fc1a4847b0912 0x8240bf801f18b6))) (q (q (w 0x15c19887bb041a 0x21c63bd801f85fa 0x2c06581310f66 0x48c38187b705d2) (w 0x221611f837b0506 0x158e174856307cd 0x1ecc464c4b512f1 0x8043bd8563003e)) (q (w 0x2214004804f0266 0xa0c09187030f6e 0x21c200fc23f06f6 0x3fc51387b30266) (w 0xa0c091823f003e 0x7e38187b705d2 0x7d407a822304e9 0x5fc174801f181e))))) (q (q (q (q (w 0xcc43dd820d0412 0x644273401f80ae 0x7e174801f000a 0x109a02bc1cd1805) (w 0x7140fd423f87ee 0x26e03d809a8507 0xba62c683890a71 0x1622198c0f304e1)) (q (w 0x179460444e78a56 0x1c0e2b3860e8ac7 0x21c62b381d515f1 0x16ea442c22102fd) (w 0x168c3fa45bb87ee 0x234e1d386fa919f 0x1e4a0ebc1d70cc1 0x13ec2e4466198ea))) (q (q (w 0x15e2f380568f27 0x135a47dc4710b3d 0xb5c442490391ba 0x8024bdc2c7058a) (w 0x87c26149eb80e6 0x6344428270843f 0x64c26b4a03804e 0x29c62f2860a9473)) (q (w 0x29c2545c5e70a75 0x18544ec41d583aa 0x269430646178c2e 0x10ec5a046938d26) (w 0x23f647e8a7093b3 0x23f251dc8831475 0x13f42dc48fd8bca 0x91c47e85e503aa)))) (q (q (q (w 0xfec2ee41d591fa 0xcdc2ef44fd8b5e 0x24ec42048fd8672 0x15c40f5853a9537) (w 0x2ab61ed8a3c8ae3 0x9ba577c0f904e1 0x63c4914af98326 0x187c39789129633)) (q (w 0x176c5b285de8e5f 0x10ec06e882e96cb 0x3fc5d742818502 0x24cc0298532905f) (w 0x248c04488dd03fe 0x14ce26c87230326 0xb0a49fc883127d 0xe125c5c5e505aa))) (q (q (w 0x2a5d6c8430d4e 0x6241394b319662 0x88c1374bb38516 0x2ab62698aac97db) (w 0x1e8a49ec5e31279 0x29663d487a714b2 0x300e005819911d1 0x30460c081b903f5)) (q (w 0x2ee260bc6271045 0x186c63c4bb9803e 0x277e00f89de9843 0x30b64cf85b11199) (w 0x222a628c4b70f85 0xf6c5e1488b8ce6 0x2abe2d08aae9787 0x25619d80950069)))))) (q (q (q (q (q (w 0xe0417e83490fc9 0xa44562433b8706 0x316e03b8b6e958b 0x76a49cc17d1271) (w 0x168c4164c758326 0x281e0ca8a06905b 0x42263bc1811771 0xb0a63cc4f1035a)) (q (w 0x73c0fe4c81826e 0x2da2647c93b1913 0x1bc4754cb397da 0x32ee4a4852291d7) (w 0x7f265fc4810989 0x2f444914cc38102 0x21c0c881fe998b 0x31b60c58c6c998f))) (q (q (w 0x332642c81e71825 0x5fa5aacb550cb1 0x33361068ccb8412 0x22b2667c6791771) (w 0x48c0b24cd18246 0x17dc28f847699a7 0x18841d68cbe8a3f 0x32fe2858c308bef)) (q (w 0x206266ac0231725 0x120c1b84cd7803e 0x336e1f685ac99b3 0x277a458c01f1161) (w 0x30c42f94cdd8432 0xe8c4094c31836a 0x1e4e312879299bf 0x338600f84831551)))) (q (q (q (w 0x138427283270a09 0x14162a28578864f 0xbd22bcc01f115d 0x16bc49b48af8aca) (w 0x166c66d859e99c7 0x33962ac858c99b7 0x14fa673c3bb0b1d 0x2ad2674c1e103d6)) (q (w 0x15a62c6858f0ad2 0x316255ac3c318cd 0x64c5d7826f11d2 0x319e121860a98b3) (w 0x319a618c20d1861 0x134c2cf4c67848e 0x33b626b893c99d7 0x33be23d82c90c21))) (q (q (w 0x16c428a833d0bb9 0x6d45004ac7958e 0x1bd637a85569403 0xf1e28483c70b1d) (w 0x149a284c4b70c39 0x33c626989db0db6 0x33ce11e824304dd 0x321267ac2fb09bd)) (q (w 0x1b3c3df4cf78b46 0x33ee0f482e699f3 0x2a5a67ec4810fed 0xbdc27a4a978396) (w 0x10d41d287ca99ff 0xb12680c4c3098a 0x130a681c1ed03ce 0xc7a410c8210f16))))) (q (q (q (q (w 0x10b44e74d058406 0x341e0408950939f 0x21624f5c1cd13d5 0x223a684c1ed03d2) (w 0xe7e17c8433073e 0x1672685c0870401 0x10d43ad4aaf955e 0x2caa680cd010986)) (q (w 0x2caa686c789195a 0x343424587f71956 0xcfc01a4b2b9a02 0x1d441d187589a03) (w 0x143c27a4d0d8b6e 0x344631087de9a1f 0x130a689c4370ec9 0xcf42344d158902))) (q (q (w 0x345e2ee85db07f6 0x5fa68cc1ad02fd 0x84c2c74d1b92a2 0x7f2109c3bf0a26) (w 0x347e0e08d1d840e 0x32aa4b5c96b0ec9 0x7fa68ac4c71a2a 0x2d02690c20b0312)) (q (w 0x2f943634d239102 0x349621a89d497cb 0xa2c693c28702fd 0xe8c4114d2984e2) (w 0x34b616c87029a57 0x1ec43dc87290f6d 0x2b420280ce9a5f 0xe8c24d8ad29a63)))) (q (q (q (w 0x340e30d8d028937 0x1eca699c62b0ddd 0x22146944d35896a 0x1c0e16f87029a53) (w 0x2e9269bc1290ef9 0x156429f8ce51506 0x141c2ef4ba58c36 0x17d41b385529a73)) (q (w 0x22145c545538be2 0xb545524d3b82fe 0x34fe120817e9a7b 0xc6a6a0c5130bbd) (w 0x89c6404d43800a 0x6d40d484f09903 0x18bc328812e9a8b 0x186c5c6412f814e))) (q (q (w 0x19461498d408c5f 0x29025c6c2d302fd 0x12043f84a418432 0x4ac09686329a83) (w 0xbdc568880e9a8f 0x2b4642f877a901f 0x25da142c67b0509 0x2434155467b8302)) (q (w 0x1bea486c6150b3e 0x120c3bd46fb8a8a 0x352e2b28a1c9a93 0x6c46a6c1e102fd) (w 0x34de69b87a09a9f 0x354631486230fe9 0x354e3b384450f95 0x1d1a6aac4450f59)))))))) (q (q (q (q (q (q (q (w 0x354c1d2875b088a 0x2d3a6a9c4c3098a 0x27543bd4d578512 0x32162d08c8493ab) (w 0x1fda6accc470ef5 0x20826adc775088a 0x35543b148218972 0x354c2408d5a9aab)) (q (w 0x10dc3b64d159a2a 0x9a421084f69aa7 0x357e40f87f49abb 0xc3c59a8aa11061) (w 0x171e0bd85c69ac3 0x205a589c2f71625 0x1d6c4138759186a 0x205e18784288eb3))) (q (q (w 0x3132413c8191235 0x13ec413491b96c6 0x358e187883696c7 0x8fe4a2823f0b71) (w 0x3596014841f1351 0x2da24d6c0e71359 0x6c42784c5f98be 0xfe4090418f831e)) (q (w 0x1dc421b87d49acf 0x1d241d687868ee3 0xe641ca8d0c8e93 0x1d8c21b87a29ad3) (w 0x1d7c21b877e9ad7 0x2c0cb8bd89adb 0x35be03f8834832f 0x2526b8c07f02c9)))) (q (q (q (w 0x934698401b8036 0x93607f880c812b 0xaa2153c01f054d 0x7c15542a9803e) (w 0xa9600f82a48557 0x1d02175c01f05d5 0x12dc5c44741803e 0x2a6e2f38a9a901b)) (q (w 0x362255c4ab17e5 0x128466c40d98952 0x17de25085f697e7 0x32a66cc4b31ac5) (w 0x5f443840cb81fe 0x278600f89e090e3 0x2cfa40ac6271029 0x129c19d4b3f8c52))) (q (q (w 0x2d5600f8b548677 0x165a250c4a10d5d 0x7c6114597803e 0x308e0bc8c028d5f) (w 0x2caa5d6c4a91759 0x12dc4c644a38946 0x2cae2598d60931b 0x319249ac01f1269)) (q (w 0xcdc56544a98952 0x126e314849a9597 0x2a1214dc61f0535 0x188441e44a7894e) (w 0x2a161d28380907b 0x7e23acc3ad0eb1 0x79c0bf41f981fe 0x208c241874898cb))))) (q (q (q (q (w 0x4a44034749935e 0x34c66238778900f 0x28fa6b0c5450fb9 0x325a51fc6bb125a) (w 0x207c25f4c9788f6 0x1e2c3974d63904e 0x12aa6b9c7e10fc6 0x89c0054d75874e)) (q (w 0x357e6b18d5e9aef 0x20242e785a3097d 0x21141d686cb102a 0x358e0c98108897f) (w 0x1e8e3d184350f49 0x1722001c0030cd1 0x2042ea46698342 0x64403e84188bab))) (q (q (w 0x22c11382731722 0xe4a20cc0ff049a 0x15526bccbc503e6 0x168c27d8445075a) (w 0x1e9c3b187a50e9a 0x33062448cc0875b 0x1f7a11ac23503f5 0x35ee3f987d5086a)) (q (w 0x238a6bec7a30f59 0x2bba6bfc2f70302 0x122c10f4d81844e 0x20243ac8822843f) (w 0xeb43d547598e7e 0x23a26c1c7ad0f5e 0x13ec5e94d858312 0x200c6ad88050e36)))) (q (q (q (w 0x12aa401cd5f1032 0x87c3bd4bd38746 0x357e0b487bb0f7e 0x1edc3dd882d0f7d) (w 0x9ac16b82be905b 0x32744a88201042a 0x5d409e807d0396 0x2c03e813d02ca)) (q (w 0xd146af4d878972 0x233a6afcd870972 0x343440a8c35097e 0x9dc0b288ad00ee) (w 0x357c47a80f50276 0x20b225fc4b9068a 0x12fe25f84b9068a 0x87e10f81690ef1))) (q (q (w 0x7c3d787ab1b06 0x20b425f84b9068a 0x12fe20c84b9068a 0x20143b785450341) (w 0x1704222843d1ab6 0x20b437c872d0b8a 0x29f425c88191006 0x87c1d641a1897e)) (q (w 0x7c3d787ab1aaa 0x7ac480421f8972 0x2040fe8bc50726 0x1d921d6c1cf06aa) (w 0x68410f882d088a 0x23d4451800a8343 0x87e0d0811b01d6 0x1d6225fcb410f65)))))) (q (q (q (q (q (w 0x171610f81a102da 0x17143acc6cf0fe9 0x151433445c5843e 0x1efc3dc84fb0b46) (w 0x1be421e8a7d0f6e 0x19a640c872d0e36 0x109c3f683d1159d 0x233c6bd8a7d01e6)) (q (w 0x171421686690fce 0x87e0d084b9043e 0x16742e48181125d 0x1efc27d88e30b46) (w 0x7c3cf45c58f6e 0x200e10f882d0cd3 0x201613a80bd1555 0x1c6c49687210b89))) (q (q (w 0xf4440c89db0e7e 0x10b4213842905ee 0x19a421a87b301e6 0x1eec10f88030342) (w 0x1ffc67a86988343 0x1b1c11b85a50c6e 0x204c2aa85470a92 0x134c1d18b29098e)) (q (w 0x66c68387b90f62 0xb6413588851536 0x13ec2f28c9f058e 0x287c100419b8396) (w 0x185c26986c70ffe 0x1dec2a084830f72 0x66c09c804900a2 0x66e27d85e50396)))) (q (q (q (w 0x11b40ff807b0e9d 0x6241378277035e 0xb1c1718c0d0f62 0x3e40598b8b0f66) (w 0x34c0cd800b1752 0x337c3d8419b8bca 0x87e0c48d07131e 0x179416282d91a75)) (q (w 0x10ac3ff8b1688db 0x1ecc1e884d30d8e 0x311c33387b90c2e 0x1443bd85410906) (w 0x87c23681230272 0x87e27d85e50396 0xe8c0fb83950f61 0x204c44182f70732))) (q (q (w 0x62413b829d104a 0x89c56a82710302 0x17940cd821f0016 0x12820cdc76509f6) (w 0x144236421f8906 0x1ec40408d070c5a 0xb1c5c58c0c8aab 0x4dc6ac45c58bca)) (q (w 0x1eda09bc5c50246 0x72c2aa419b8336 0x39c3d9800b05c6 0xb8e3db80d301e6) (w 0x1ee426184d317c9 0x1443bd85410906 0x6040c4846d0272 0x1d3a09cc1cb0bca))))) (q (q (q (q (w 0x804101806f167e 0x4e60e5813911d2 0x9b43d98189026d 0x4e400582271b02) (w 0x4de08d87b705c6 0xb6c54b8c810015 0x4dc0cd41398bca 0x1a4a09bc7b709f6)) (q (w 0x30340bf846d05b2 0x9c413982210312 0x1d9407984270236 0x10b421a84450f66) (w 0x4de26b81370bca 0xcc20cdc07702e9 0x11143d987650236 0x4dc0d042e3886a))) (q (q (w 0x4de3dd801f0f3e 0x11b623681c71a75 0x2c6a2aacd770585 0x2bfc3dc461780e2) (w 0xe643d886170722 0x1c8427d8c171a56 0x109c3d943918e7e 0x2a30bc42d086a)) (q (w 0x2e3c3d946938166 0x1f40b280d31092 0x59442480eb068a 0x200e09b84b900fa) (w 0xe463db83910e91 0x1e7c3bd8a2917e5 0x1ecc07f861707a2 0x4f40998391086a)))) (q (q (q (w 0x200c09b804900a2 0x10d456b87b28723 0x1d3c03d8d208e93 0x1d2469588450f62) (w 0x2c11385c50312 0x5fa3a4c8190d8e 0x238c0c0863f17da 0x1ec690839505ee)) (q (w 0x9dc1cc87b10e9e 0x2d8c60b8d2b108a 0x1cfc39088190d8e 0x10a46bf88049007) (w 0x10d43d980f90c2e 0x1c840058803085a 0x1d24401c7b70e7e 0x6861c881370342))) (q (q (w 0x1d260e68227058d 0x200c0d08391114d 0x155209bc391026e 0x15020d0c5e505b6) (w 0x1b143d843918bc6 0x4dc3dd45558f72 0x1f442441378f7a 0x200e07a88ac8d8b)) (q (w 0x204e10f80d31145 0x85c240885f057d 0x14c06984a70942 0xa7c03f862d02ca) (w 0xe941a488468943 0x134c25087b117be 0x1d3c3d983db0f6e 0x120432144a182d2))))))) (q (q (q (q (q (q (w 0x150c164885f0682 0x74429d8a990a82 0x1ee2253c29f0bce 0x204c3bd84a70942) (w 0x135c3d983db086a 0x1fc5d88bce8943 0x1284004884901fe 0x1ecc692877a8943)) (q (w 0x19e1d88066894f 0x2dba321c0531621 0x28fc364481380de 0xb8c1ed85a30986) (w 0xb8e3d987b90f7e 0x19b240ac3db10d9 0x2b342cf83230b4e 0x134c1ed840f013a))) (q (q (w 0x35043ec87eb0016 0x305c367847d08fe 0x242c42186b3135e 0xf6c675466d8e7e) (w 0x12042a98aa8904b 0x89c24082e2905b 0x2a171c00b0f7e 0x1dc0ba811b11ea)) (q (w 0x68425c8a2702ca 0x68620c84a105c6 0xb8e2f387490015 0x129a27fc4ff0cd9) (w 0xa7c12884ff0272 0x4e625082e30342 0x1ee2253c81f0f7d 0xbdc27fc7b71056)))) (q (q (q (w 0x604253842d0852 0x360413b80f915aa 0x68409c800b113a 0x25e209cc4a105c6) (w 0x34c45041a19762 0x210c3598b4105c7 0x19a436287b3086a 0x349c09044a18272)) (q (w 0x204c0fe80350412 0xe4c5b9853c894f 0x19b60e783550102 0x36123a4c8df05e9) (w 0x10d467c48cf841a 0x263e0b3878a925f 0x1a452c4a1f8972 0x200c07a81650f42))) (q (q (w 0x1ec2514c01f0016 0xdbc40d4a979006 0xe3e4b9838f05de 0x2c3db8743152d) (w 0x12843d984351452 0x200c65a4a298272 0x1b3c359800b1686 0x128433484351086)) (q (w 0x7fa54bc1390f66 0xd64106818905d2 0x14e44a18a5f02fe 0x2052174c5e30ab2) (w 0x14e41a082e908f6 0x2a5c4b185e30ab2 0x12843d984351452 0x33e2174c4d7026e))))) (q (q (q (q (w 0x200c06548158cd2 0xd244de85548197 0x200c4bc87b107a2 0x1b0407c87b909a6) (w 0x1b6c39f890b1086 0x2b743db801f13b6 0xba400588150f3e 0x1d2240ac1390942)) (q (w 0x162a514c2f30762 0x1ea40bf82090aba 0x32c429882b050e 0x32e17b87a71aaa) (w 0x20b2429c01f09fd 0x16fc3df88190e5a 0x1c84220843d09c6 0x146c3db801f0e7e))) (q (q (w 0x10a417b857310a6 0x20b609b80f9085a 0x7c4168add09fd 0x6040c4868b0196) (w 0x2f440282f715de 0x10b430b842907c2 0xba400580f9102a 0x32e09b84a10272)) (q (w 0x8b4120823d0c21 0xba614382708273 0x2dfa250c0bd13f9 0x2f7c3d8468b8482) (w 0x229c09e80ca902b 0x1b5636a882d8196 0x2082429c0ff0341 0x208600586690262)))) (q (q (q (w 0x1eca4feca7d0da9 0x19a64fe8669125e 0x24334866d10a5 0x19a626b86d5026e) (w 0x19b606589fd1042 0x19b434989750c2d 0x2efa334c0cb0cd2 0x6043638b7b0ffe)) (q (w 0x80426984c30d5e 0x1e9c3d48c291026 0x12402884b9003e 0x32c09f89d5009e) (w 0x2a336c82d026e 0x19b6065866d0266 0x204c1fc84a702e9 0x4cc1f281890ffa))) (q (q (w 0x6840288049009e 0x3fc00586171556 0x10d43d9842d0972 0x20b409b80cb0cda) (w 0x275400f8d3087f3 0x2dbc0ba44a78f66 0x22408f81d30cdb 0x2bbc4bc842712c6)) (q (w 0x2ec05980b90012 0x12e409884a70262 0x185c3348123026e 0x32c1fc80b30176) (w 0x32e3348add105a 0x12602880490c59 0x47e3d884d30b25 0x32c3de43f98f72)))))) (q (q (q (q (q (w 0x185e2168426894f 0xe5c1ca83af06b5 0x24ca334c2750056 0x23ba349c191010e) (w 0x1abe5dd800707ca 0x2c3a36ac877099d 0x31ac5d747ff889e 0x2cac6ae85dc9043)) (q (w 0x28042e3482d9436 0x214e1a889528b8f 0x21d440d855b12a5 0x214e4b2844f10a6) (w 0x21d643a836d12b9 0x30a183c30710ed 0x141c55d40018002 0x23be0d38c9a8187))) (q (q (w 0x141c2d982950bbd 0x1842497ca0b13fe 0x72c5be49758e7a 0x27f654882c693ab) (w 0x1e3a40cc4251031 0xdb41ab4a9792d6 0xf6665483d89533 0x8601280210851)) (q (w 0x1efc2a2862113d1 0x1eec3bd87b90f62 0x8418d49e9884a 0x8607f88490852) (w 0x22dc4358a7701b1 0x29de21283490c36 0x21ac1a482a10951 0x3f45d442a18dc6)))) (q (q (q (w 0xdce1b987449537 0x29d23a2c51315c1 0x364290855105ee 0x1cd445b86e30dfe) (w 0x259c2a283a30e5a 0x2d411445518692 0xcc614783308453 0x2a9a371c6210f75)) (q (w 0x35843ef4735896a 0x2a9e1a489c094eb 0x1e3a465c8cb0f75 0x2b3e2128a9704ba) (w 0x3fc09f8d430851 0x83c1e340218042 0x2b5e2ac8a82878f 0x1eea34ec2ef0d39))) (q (q (w 0x10944d74ae18c52 0x230646087be935f 0x12a401e806d025d 0x22dc435838108e6) (w 0xd241d284c50d8e 0x6545b6412f884a 0x10a41e88c4295ff 0x343a588c425084e)) (q (w 0x29d43f14b178316 0x1b8e37187be94eb 0xde61bc836d1155 0x2c6e1fa83fb13d9) (w 0x2ca66a88d110fc5 0x59246bc42511ad 0x144c2c3419b8336 0xd243318472967f))))) (q (q (q (q (w 0x2c6c6344663884a 0x19f43a04b1b93da 0x1094408467d9982 0x292407c800a9023) (w 0x10942074a4984ea 0x131e21284c6881f 0x2112261c4250985 0x109423b4845884a)) (q (w 0x11d6212847488ef 0x1312239c42508e5 0x109426044c5884a 0x104e21284128983) (w 0x104220ac4250829 0x109423c4411884a 0xe06212838088f3 0xdfa1c1c4250705))) (q (q (w 0x10941be437f884a 0xe16212838486fb 0x97240fc425103d 0x10944f1425d884a) (w 0x1966212865893c7 0x276a39fc4250e7d 0x109442149db884a 0x186621286189087)) (q (w 0xc124e8c42513a1 0x10940074305884a 0x278621289e0801f 0x28ca2cbc4250b2d) (w 0x10945444a33884a 0x28862128a209513 0x1ba25b6c42519ad 0x109400b46e9884a)))) (q (q (q (w 0x208e2128822802f 0x20aa1b8c42506e1 0x1094566482b884a 0x2aa62128aa8959b) (w 0x277a397c4250e5d 0x109428f49df884a 0x20f6212883c8a3f 0x33c25b7c42519c1)) (q (w 0x10945aa4b73884a 0x2dfe2128cdc96ab 0x35ca5b1c42516c5 0x10945424b8f884a) (w 0x2ec62128d14950b 0x2772413c425104d 0x109451f49dd884a 0x18e62128638947f))) (q (q (w 0x13fa065c4250195 0x10942aa44ff884a 0x4de21281368aab 0x21b25ddc4251a55) (w 0x1094253486d884a 0x129e3608842884b 0xe74035806d07a5 0xbf41a48729070a)) (q (w 0x2efe03481fc87a7 0x103a209c6b30825 0x5ac3bd48d191a2 0x16464be859097cb) (w 0xb944f7800517cd 0x7f4011819885cb 0xf042bf8a1692fb 0x21be437837097cf))))))))) (q (q (q (q (q (q (q (q (w 0x2fb60fd8cd503f9 0x43613e80310219 0x16ea60bc5e51831 0x30665058d39048e) (w 0x10fe21f84430d31 0x3152221c2470529 0x23be28385e711de 0x6bc26c852910b1)) (q (w 0x14a630e8295125e 0x2892497c3c11a95 0x264607f84271322 0x15ee0f080650af5) (w 0x30d614487d70bb9 0x64c474857b11b9 0x310e03883948af7 0x23c2577c22315dd))) (q (q (w 0x144458240f981f2 0x1312478c5df0bba 0x14521cdc39b08fe 0x6bc6414b05978e) (w 0xa243eb871e978f 0x2e662b38b9898ab 0x6ca635c5af1415 0x205a640ca1d03d6)) (q (w 0x1f45bc44b38966 0x4f42f38502902f 0x1c9600487248a07 0x2ae40d48b5105e9) (w 0x24925a8c50f09e2 0x326e2ac8a1d0762 0x10b409080950bb9 0x7e400e87b3188e)))) (q (q (q (w 0x227c0b281231152 0x7c3cf88f704e6 0x76075811b0ef6 0x6bc1a089930429) (w 0xadc17b8a23117a 0x342c0ff8b490382 0x48c45481911082 0x1ecc0b888a3115a)) (q (w 0x22400f879f0832 0x7e60b78764812b 0x23de3bd84830f69 0x1d924c9c16902e2) (w 0x1ed421b8a2382da 0xd244c98a86996b 0x49457a4cd785fa 0x1b43da816b0ef6))) (q (q (w 0x335c3a783a50742 0xe145448555007a 0x1ab435286bb01b2 0xdec20a8a870d62) (w 0x2a1e17e851b0692 0x37421c82eb1131 0x5bc0918765117a 0xbae25880d302ca)) (q (w 0xe643b2810b0121 0x51421684cf02de 0x1aec4408555081e 0x1aa435086a30c8e) (w 0x12141758069070a 0x12c423d837b090e 0x6e41fc410b97ca 0x1a8416286db15eb))))) (q (q (q (q (w 0x1ca42f282db026a 0x120c1d287bf0ef6 0x1e7c08587b50902 0x146c1a4837b003e) (w 0x1d3a085ca8705fa 0x1ed2085c10b1326 0x5c465a49939a26 0x11cc35e8881081e)) (q (w 0x32d617e83490216 0x5bc17584310ec9 0x1d3c1ce83a50f6a 0x1a4440840f196a) (w 0x11cc51b89b30d7a 0xbf41a48a870216 0x28dc046837c8217 0x35c08389b70296))) (q (q (w 0x194c3528881082a 0x11d436186bf0d7a 0xdf2046c4390862 0x9ac30940d795da) (w 0x3d407d800b0a06 0xbae39587bc8297 0x10c63b28437188d 0x2a72281c1911081)) (q (w 0x11d435e8881011a 0x1ec43db881507b6 0x312c3cf408d8f66 0x340468999003e) (w 0x2360ab81590246 0x1ed4395c3a50989 0x1ec4046876502de 0x11d443586c70c2a)))) (q (q (q (w 0x23609187b307b6 0x5c40b684310f69 0x1ecc091808d0e9e 0x1a8435d8478811b) (w 0x26661ed810a8863 0xe024d9c4d30f6d 0x298c23c4a878692 0x152576c59f14c7)) (q (w 0x35da033c39300ce 0x32d613982710322 0x335e1ed810b0f71 0x337600f879f0bce) (w 0xf6c0858c450f71 0x42e3d8801f0f3e 0x2df266fc5a30f7d 0x1edc085898d039a))) (q (q (w 0x3386204801f0f3e 0x13e428385050f75 0x18540ff84f10406 0x2d6c24087b48a0b) (w 0xd042ca8393147e 0x1eec2a285250a46 0x7c412f85d91826 0x2524282818109d6)) (q (w 0x1ac435686790dfe 0x243c17b84150d6a 0x6e43df83db0c2a 0x12245f245058f72) (w 0x11cc678c7b519d7 0x1bac44086c1149a 0x21643dd4cf58dce 0x33d429285430a8a)))))) (q (q (q (q (q (w 0x1ec4491834903e2 0x179c0dc87b90a0a 0x91c49087bf057e 0xa542e2817d0486) (w 0x1e3c2048ce118da 0x9dc3b2801f0f3e 0x1362282c3db0532 0x1e7c28285c594fa)) (q (w 0x2400380d3003e 0x57407280b50276 0x7c3cf80f502b6 0x2184107899a8a0b) (w 0x1d943da8175086e 0x179c26a48618ef6 0x21840b8821489ab 0x1ef412582d30e3e))) (q (q (w 0x7f4670884b02fe 0x253c26c87bf12a2 0xb2430e85e5056a 0x1d943c78009000e) (w 0x1e7c09d84d50f72 0x12046784861803e 0x1d3c2a288d29337 0x5c427c87bb0f62)) (q (w 0x1ed42ef8d391692 0x1054526842d05ee 0x266c51f86ad0822 0x31b40bf824f0b42) (w 0x33843df884b0f7a 0x70403285e507b6 0x1ee443082bf0586 0x5740ad850509aa)))) (q (q (q (w 0x2ac072878f0eca 0x2409d80f5016a 0x7c3cf8615000e 0x13dc3db450581a6) (w 0x1ec401384d91332 0x141400580291692 0x35a437d48618f72 0x13e465485a10f76)) (q (w 0x6642ef85dd1a72 0x8044a887bf0f7a 0x2a4c10f85e5086a 0x4643bd87b50906) (w 0x46c0b6816702de 0x218400281cb0206 0x303c06984090c2a 0x1e7c0aa815d0a0a))) (q (q (w 0x346a37dc7b9003e 0x1352430c1cb173e 0x1bec2f38b711522 0x141400f879f02aa) (w 0xe4c1dd857a8df7 0x57428280fb0016 0x1ef444d817102b6 0x1d9421b87b50876)) (q (w 0x248a2bdc6fb01d6 0x3ec204857b0326 0x1e7c37d814b09b2 0x33743d8457b803e) (w 0x226c2bd87b70c5a 0x3ec20484370f6a 0x57437d80eb0eca 0x52c66b457b82b6))))) (q (q (q (q (w 0x234e00f879f0df6 0xd2435686bb08e5 0x34c5a0899b07b6 0x1e7c37d814b0f72) (w 0x2c642364cd7803e 0x234c66b87b70f7e 0x52c26c88a90f62 0x1bec07d800b0af6)) (q (w 0x7c3cf84090a0a 0x1514504897e91a7 0x17943df899b147e 0x13341dd861d0f76) (w 0xbdc1cc888f0f6a 0x1bfc46983970726 0x2d041ed86b10d5a 0x1ee406986150af6))) (q (q (w 0x7c3cf86fb0296 0x1efa2bdc15b02ba 0x11cc4cd888f913a 0x34c5a086ad0d76) (w 0xd040ae801f0f3e 0x75a469c3db0af6 0x14942bb82cf0346 0x1eec2a28967130a)) (q (w 0x1cb41ca83990776 0x21ac17b86ff1292 0x266c2398b4b0d7e 0x18743bd85e50f7e) (w 0x234c21b87b502d6 0x3ac3b280d30c2a 0x7c3cf814b0f72 0x1bec07d800b0076)))) (q (q (q (w 0xd040ad815d0a0a 0x255a01dc3db0af6 0x335c56c842d0876 0x9a413587bf057e) (w 0x1edc58c892308da 0x1ec41ab899905e6 0x1d9445484090076 0x52c26c87b901d6)) (q (w 0x15ec029801f0f3e 0x141437d80fb0016 0x1ed418187be8077 0x1b1c23986971336) (w 0xe0435088b70d76 0x52e2de83db0812 0x1eec3da88671545 0xbcc0a583a7074a))) (q (q (w 0x1341ac835d05de 0x16f401d840902ca 0x2320a5c34106f6 0x1ed418187bf1336) (w 0xbbc17986a5150a 0xd641ae877b0d7e 0x4f4454813508f2 0x7c3cf814b0246)) (q (w 0xdec2de83db0812 0x1b1c34b414b8682 0x1ed41d28a85116e 0xd040a581a38962) (w 0x10240d1414b8812 0x36c194868e8347 0x10ec4ec8091108e 0x5140928487090a))))))) (q (q (q (q (q (q (w 0x5bc3bd8765024e 0x11e434b87b502d6 0x1aec44086c708e6 0x1a8435188b70c8e) (w 0xf6c20483810d52 0x49406d868e8123 0x11e45a08485024e 0x1a8c35d888108e6)) (q (w 0x1c72093c3db0d42 0x266c2d184f9147e 0x1ee426c87bf09de 0xe1417b8a7d113a) (w 0x1d9444a87b7024e 0x5ac0b7842d0ef6 0xe841d287b5099e 0x68c0488399073a))) (q (q (w 0xf6c00f879f0c2a 0x7c53e879e8123 0x51642784aa824f 0x2441a481270f71) (w 0x19ac01f859c824f 0x26dc31989290b4a 0xfe1a58615003e 0x340c4a8823d02fd)) (q (w 0x57c0ac82c7058a 0x52c09381cd1156 0x2441a487b90bce 0x2762048c01f0f3e) (w 0x13da093c76501ba 0xbdc40a814b8326 0x2d0c17c803e8347 0x1b2c35587051012)))) (q (q (q (w 0x36c43684c30d8e 0x87c6238483024a 0x1ed43b28c7f0ef6 0x18540b8816d02d2) (w 0x2f24309403f87b6 0x266408580050f72 0x7c3cf87b709ae 0x2f22092c37b0076)) (q (w 0x102449141d7832a 0xb3e6258164843f 0x30543da83a5108d 0x13dc17b82cf0962) (w 0x21043dc84d90692 0x244034812503ae 0x7c3cf803f0e9e 0x2d22048c3db0076))) (q (q (w 0x2240eb83131082 0x199a181c4b71146 0x212c4474329886a 0x1d9421d80950f1e) (w 0x1dec19487b502de 0x1e7c4568123026a 0x12dc1ed803b003e 0x232048c0910f62)) (q (w 0x22a4046c40906f6 0x7c3cf81350ef6 0x96437287b8812b 0xd043c78b4b1082) (w 0x289400e82f70056 0x10dc1cc8765101a 0xc0c3db8c47116a 0x1b1c04a87b1096e))))) (q (q (q (q (w 0x11d435f886b1052 0x4d4607877b0906 0x1854091813b1152 0xf6c01d801f0f3e) (w 0x1f4085401d8f6a 0x1ec43db84d7024a 0x217c2f28b96812b 0x198c3bd899b0f7e)) (q (w 0x31140fb87b90dee 0x102400f879f1246 0x1f40418c0f00d2 0x1ec403b874f074a) (w 0x179c0af861c8217 0x7c3cf810b09b2 0x22b404a87b507b6 0x126a085c03b003a))) (q (q (w 0x18c3dd87bf0902 0x13c40bf84f90a0e 0x2e7c26c820318da 0x75c30d884103fe) (w 0x1ec404a810b02ca 0x1e7c3da801d115a 0x2443de803b003e 0x4960eb82ce8217)) (q (w 0xbdc1d38b590f75 0xd244cd8a370cc6 0x49403480890f62 0x179c3df87b909b2) (w 0x7c3cf861d0bca 0xac48741258076 0x2244548a7d1896 0x1d3c0928095115a)))) (q (q (q (w 0x7c3cf81711146 0x42c25883db0076 0x1ec2048c0910f7a 0x29f466e82bb0cd2) (w 0x594454813d0c3a 0x7c3cf803b0962 0xf8c06880be8217 0x266c2418ad081a3)) (q (w 0x202c3bd41d7803e 0x7c3cf8123026a 0x90c0d4817e84b3 0xb1c161827103c6) (w 0x1ec215dc01f0f3e 0x2c3db896d1332 0x7240e387b9032e 0x22120cbc01f0f3e))) (q (q (w 0x1e7c11381970312 0xec15d8265003e 0x12c46078164832f 0x22144bd82d90932) (w 0x89c0cb82c50312 0x24400f879f0576 0x303c60341978076 0x2b5413982750476)) (q (w 0xec00f879f032e 0x68c1a48a36832f 0x11ec20488ad0f62 0x13643dc83db0122) (w 0x1a400f879f0bce 0x65c01d861b02ca 0x1ed41a4886c832f 0x21042588c150f72)))))) (q (q (q (q (q (w 0x1854041819502ca 0x7c3cf809108f6 0x22b404a83db0f62 0x136410f41a38076) (w 0x7c3cf8bc91082 0x71e01d88ad012a 0x1af40b78881024d 0xd244e584730f6a)) (q (w 0xf6c3c7809108f6 0x22b43d8803f0e9e 0xb9a01fc03b032e 0xd6445588ff0c0e) (w 0x2c5b8822502a2 0x49e2f383791526 0x1a401f87b909aa 0x1e7c04881a3038e))) (q (q (w 0x65c01d88ad003e 0x49c0038a90807f 0x2442f384d516e2 0xec456801f0f3e) (w 0x1fe43dd4127832e 0x12c417b85070f6a 0x6540b284f709e2 0x54645687b10106)) (q (w 0x57c03b81250e9d 0x1afc3528151038e 0x1ee426c834908e6 0x25401f87bd024e) (w 0x1ec4048847b07b6 0x23201dc03b115a 0x1dec454809108f6 0x7c3cf803b026a)))) (q (q (q (w 0x1ed400e82ea807f 0xec091809108f6 0x374085878e803b 0x1edc1ca82f7082a) (w 0x132c0b789090eca 0x1ec444f84b7003a 0x11d435e8881007e 0x48c09d88a907b6)) (q (w 0x1e7c048847b0076 0x12d41ca401d803e 0x29a201dc31102ae 0x1ecc45480fd10f2) (w 0x7c3cf813b003a 0x3f425a82ce807f 0x22a40ab803f0056 0x7c3cf801d0f66))) (q (q (w 0x7420c87b2807f 0x1eca046c01f0f3e 0x1eca048c01d123e 0x241204ac01d14d2) (w 0x114440487bd152e 0x11cc58886bd085a 0x2542f287bf1336 0x59403488a50692)) (q (w 0x1ee40b784b50c2a 0x743d9803f09aa 0xf4400f879f011a 0x13bc2c284ce812b) (w 0xf9410a819907ea 0x253c100895109b2 0x10840e582bf03fa 0x3dc0ad80910836))))) (q (q (q (q (w 0x5c425a809501fa 0x743d9803f09aa 0x25600f879f011a 0x29dc06b83991375) (w 0x1ec417b84eb0692 0x10b445b8a1b0846 0x2a5c48982530e5a 0x266c125871f0f7a)) (q (w 0x1efc17382150332 0x7f44a7820112a2 0xb1c15f85e50592 0x3f40ad80910396) (w 0x5bc0b5808b096a 0xfc26a87b902e2 0x1e7c046801d0f66 0x1efa06bc095003e))) (q (q (w 0x2a5c44e86a3120e 0x11441a483850f7a 0x1a445282f7085a 0x35c0b2842b084e) (w 0x185426a87b9012a 0x1ecc01f816f096a 0x23400f879f003a 0x172c34f8384812b)) (q (w 0x1efc3dc85a30692 0x2a5c30e889d0bce 0xbdc21684510f7a 0x10ac2138069114a) (w 0x5bc25a861502ca 0x1e7c00e87b3007e 0x18da06bc08d003e 0x11dc34c8143021a)))) (q (q (q (w 0xb4428e854b065a 0x17c41eb85c90b96 0x28fc38d859b1226 0x1934360892d1122) (w 0x97c33b86710cde 0x1c7c3de8a970b46 0x5f4117899b042a 0x1efc3dc81810332)) (q (w 0x8044a88ba10456 0x18542f285e703fa 0x1d3c0b5877b0116 0x1e3c0b7876502e2) (w 0x3dc07e80d3042e 0x25454d81cb02b6 0x7c3cf801d0f66 0x42e54d8a93011a))) (q (q (w 0x743d9803f01ae 0x254046801f0f3e 0x303c085816481af 0x23404a80d7017a) (w 0x743d984b5007e 0x2a4a01fc01f0f3e 0x7c3cf8a9b02aa 0x23600e87b301fe)) (q (w 0x1ed43de8a97186d 0x1ec204ac765007e 0x32a404c849b1886 0x176c3dd821509f2) (w 0x5f424080950e3e 0x8ac3df82030332 0x7f410089511742 0x2a6c0e5808d0bca)))))))) (q (q (q (q (q (q (w 0x3f407b80ed02b6 0x1ecc04584b501fe 0x1ed400f879f003a 0x29f43dc408b807e) (w 0x1ecc25a84811396 0x1ed400f879f003a 0x229403b874f007e 0x27dc0b2408d80d2)) (q (w 0x743d984b5011a 0x1efc045801f0f3e 0x10a41e889ce8117 0x22a046c02b130e) (w 0x743d984b5113a 0x27ca045c01f0f3e 0x1dec24f83990682 0x22a409a83110076))) (q (q (w 0x1ed400f879f0246 0xee00e87b3007e 0x2640bf82d302e9 0x23b419a82bf03d2) (w 0x3b404881cb1a0e 0x1ec4452803b02ca 0xfc00f879f096a 0x743d9808b049a)) (q (w 0x75c43187be8077 0x1ed430a812f1336 0x13543dc803b007e 0x5a43a781410116) (w 0x1d3a04ac01f0f3e 0x1ed403480770dee 0x13543dc803b007e 0x1e7c04580950ef6)))) (q (q (q (w 0x15440cc40d7803e 0xb244a882010f7e 0xb1c15f87bb0bca 0x2440ba81cb1026) (w 0x35c0b280fd01da 0x1ee404a877b0906 0x7c3cf84b509aa 0x22c126803f0f6a)) (q (w 0x22e01d801d0f66 0x1eec3db8af518b5 0x10b41d189490e6a 0x1d3c12c89f30d7e) (w 0x146c5fd83490952 0x22a4091803b06f6 0x1dec241801d0f66 0x7c3cf808b026a))) (q (q (w 0x210201dc03f0f6a 0x120c01d87b9011a 0x4d40aa81570ef6 0x1ed404581231152) (w 0x743d984b5007e 0x7600f86150f3e 0x233201dc3db11ad 0x332a01fcae10e3e)) (q (w 0x22e2c685870a26 0x23f4046c1af1995 0x182c2d884971506 0x1ed4570808b0c36) (w 0x267c30d860b0b62 0xfe43db408b919a 0xf7c1a78b5c8123 0x2fcc23b8cdb030a))))) (q (q (q (q (w 0x20a4360890b09c2 0x134c34186850d02 0x16f43dc82191162 0xb243da85eb119a) (w 0x1dec094822f0f6e 0x2624583899f05ba 0x90c4a585dd08f6 0x13e4289817f0496)) (q (w 0x28742c38bef1732 0x2b844cf88cd0c36 0x177204ac08b0f6a 0x92c121894b0ff6) (w 0x8342c440d78c36 0x1ed457088cd0a26 0x2de466a81fa8217 0x7a42c481e304a2))) (q (q (w 0x23343da8ae11a12 0x10dc45f410d8116 0x4a425a8c1d0f66 0x1fec2ee828f0eca) (w 0x1e7c30d860908f6 0x2b8468487b705b2 0xb7c3bd88cd0f6a 0x4343c7899f0116)) (q (w 0x1b743538a86824b 0x2efc3dc84d309c2 0x2da43d88ba50302 0x16bc2e98ab5126e) (w 0x13e4086878f024a 0xb6468485890f6e 0x1ed457081e303d2 0x267c04580d70732)))) (q (q (q (w 0x42c0bf410d919a 0x267c46680d7021a 0x3ac68b40d78116 0x2543c78271083a) (w 0x8f44a5879f0bba 0x5fc16a824b0486 0x35c2c38b990a26 0x186c3da8ae10116)) (q (w 0x163a045c99f119a 0x1af204ac51317ee 0xf6c23940d79a46 0x10dc06e834901ae) (w 0x12d425b87b30f62 0x1d94306878f08f6 0x186c14882430512 0x2b842ac87b9119a))) (q (q (w 0x30b43da899f0116 0x42e25b87b081af 0x2adc3db87b30d22 0x35c2ee803f085a) (w 0x15942a188cd185a 0x22c57085590f72 0x2f7a01fc7b5133e 0x42a06bc2f709de)) (q (w 0x15643dc839901b2 0x1a94045899f15c2 0x1ed421b8b430d62 0x166427889b2821b) (w 0x2542c785a1034e 0x2d0c356892d021a 0xfc0bf85130f72 0x136421b88cd0ace)))))) (q (q (q (q (q (w 0x267c0458ae10ab2 0x42a04ac7b507b6 0x156426c809501ae 0x159c01f817f0a26) (w 0x2334570808b133e 0x194204ac7b50f66 0x12d404a40d788be 0xfc0bf80d70eca)) (q (w 0x1ed457085670aca 0xfe466899f0116 0x1832045c3db08f1 0x134c51e40958486) (w 0xfe258803e821b 0x155a092c4d91575 0x33ac23941279a66 0x2a7435686bb07b6))) (q (q (w 0x118422d84af0f62 0x2b0428387b7085a 0x11443d986e30f7e 0x2f92097c99f1182) (w 0x18ec3cf8ceb06e2 0x1ab435d812f0682 0x135c25787b1153a 0x156c28383db0f6e)) (q (w 0x116c230842d1582 0x230443e84510f66 0x4be3df899f0dc6 0xd041a48a250f61) (w 0x50e1e0880c8283 0xbdc0a180c31029 0x136443e842d081e 0x11443d983db025e)))) (q (q (q (w 0x50e4cf88c10dc6 0x1ab435d814108e5 0x21f41e08ceb0286 0xf6c09787bf0f72) (w 0x230437184510f66 0x119c4b2412f933e 0x267c46086e3025e 0x1e3c53e8aaa8283)) (q (w 0xa40b7876501ba 0x2fa45a580070056 0xd6c1a0847b05ee 0x2af44f78a4306da) (w 0x267c1dd812f12ca 0x1ecc0a08511007e 0x1e7a0a0c6e31182 0x50e3df877b0e82))) (q (q (w 0xfc1dd81411711 0x267a0a0c6e3133e 0xdb41ac41519136 0x267c06e81f8832f) (w 0x71e094877a8347 0x1ab435d84750f3e 0x30d43c781a3082a 0x2f140f0817f03e2)) (q (w 0x27d41b98b3f0c76 0x133c55e84d708f6 0x1b8c1ed812f007e 0x1d920ebc99f1182) (w 0x1054083878f15ee 0x1904440814d1162 0x22fc36186bd0ca6 0x1dec0948371059a))))) (q (q (w 0x23041ed812f0f7e 0x1e7c2f38150820f 0x75c17a8401020e 0x1edc17e847b032e) (w 0x12740a087b1157a 0x1ecc097803f099e 0x5364cf88c10dc6 0x27d41b681cf1789)) (q (w 0x1e7c083840105ea 0x11ec24e814d14fa 0x133c55e87b705fa 0x1b8c097899f007e) (w 0x1ecc0a087b11182 0x83c99f02d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(1,17531416866987303042629638),(7,123624987840968476690931730),(11,846849518089030855946956030024),(13,114910240563337),(14,63),(15,516155),(16,38219808108603426351866514908080472210),(29,576511335677280282),(31,1826945),(35,111611974123661),(36,69521425946094034700296326),(43,129205234262192),(44,139103993340111),(47,9334975834338937225364),(49,1139547609687875765),(50,16846184619),(51,328069091987626677916016112658617287688331),(60,123708951314577),(69,190221350682650),(70,132503567761585),(72,1630431723405295658),(74,9335178535359059796149),(77,7674777876552794341512),(84,130869245464505973024653331),(97,75264524642109967430238414),(98,65289853396423623583121544),(101,614087780911355058662230925409),(104,4340960596166344098156036932944019),(107,1121528812057993369),(108,1504261104783188038),(124,8191327264458348617875),(129,963870386017198219),(131,1135036313076629633),(132,9150666051479267508390),(133,1826894),(134,32342603061380007003308111),(135,132506252378321),(136,14564352146),(141,12416393279),(143,1630416321987272746),(146,8634121188617777496270),(147,307042983687456023622700843014),(151,16913211521),(155,614090803521227667738425557089),(156,9335115471767855325330),(160,138552828092545),(161,1414268833942962226),(162,3800425643785501401102),(165,127008761233591),(167,623989790068512244248981635227),(187,222104838832168),(195,88860217178770492046499846),(199,1040455771018895529),(203,121509860958346),(205,8265141229911398350998),(207,891425031574052344718489616454),(208,69521425950597084236365958),(209,1134978030436278295),(214,15637749902),(217,1121528813870252208),(223,2140020494574620327942),(227,10469466139),(234,626472622134709627167821996204),(237,15906218150),(238,134704335896755),(242,828762948294213779),(252,1843224),(265,1121528812259319953),(276,102266997989527),(280,9298244509318174744777),(282,1053944579198648486),(287,9150688564528863936662),(298,999917324843294791),(302,4722645736836559159318),(320,316949223900415307494430392345),(321,129204428841126),(322,4427475311459307946008),(332,136351858475160),(333,4612231002366650400824),(336,124825575853866126517182523),(338,1414163272303001642),(339,1414163272303001626),(340,1414163272302936090),(341,1414162721943142426),(359,999901932754747534),(369,122056126586903),(370,5091464235976380812002496802840776),(372,824258249557745814),(374,220457719136328),(386,827042477460455760500823244872),(387,9335065932723656450247),(399,11811479567),(403,891425031574052344718489354278),(408,1121514516997619865),(410,968388282986971275),(413,100953940049923780578500622),(418,1117015867252736089),(433,1630361895557636173),(440,1558296054108479517),(446,1504246261309063238),(447,12322785372643846045710),(448,1504246261309063182),(449,1504246261309030414),(450,1504245711217672206),(455,614091105900292574227858055366),(456,1139539913509257386),(461,1585337444088799309),(463,4722803379867558158358),(470,76171182131349389760389259),(473,12618581870388051640342),(474,123709286916303),(476,116562259992721),(483,132506654941329),(484,1067481219825541326),(489,826976288808729852949821980689),(492,70428120319816605694746762),(494,123709622419609),(519,1540279456911474758),(520,1540279456911474710),(521,1932092624492609558),(522,1540278906820018198),(523,977399330801049742),(530,74961887318280646809354337),(536,184173701185562),(543,1837521980254421017),(545,1103483625746530456),(550,119311441690777),(553,1914089222441615402),(555,127005875372202),(559,136903761952921),(561,132502963167313),(569,190221686292554),(570,190221686292506),(572,190221015138330),(587,9335178530960275210428),(591,13893189830),(592,116010826260627),(593,7140032177226189398194074076061783),(594,4169401060405654708286),(595,23287824446),(596,1558304301116940314),(597,12322888959833724805134),(601,1040450275608486038),(607,188030850367510),(608,1585320401323098192),(609,1585337444088905816),(610,1585337444088905808),(611,1585337444088873040),(612,37783396411922746180034585),(618,129205167079578),(627,8892389116999019921579),(630,15235342503),(638,1139547609755197624),(639,8634112124783807676454),(640,14430101639),(641,1058448729051349127),(644,2048207),(655,7708172342585058639872488351555610),(660,41377110001515388099490273241574310040),(664,130305752514731),(665,8892384612848764403895),(679,1116992771535577142),(681,63140926257732844179407098236942032968),(682,1558374127755739162),(687,1139544862318485724),(688,139103993348269),(689,9335169523759611076788),(692,9187564032779745624237),(694,1080994218401956011),(696,76171551088751611135533226),(700,18136064262251954405949466),(712,596758434119136656263451410584),(713,1630361895557521450),(715,114860719424489438734409757),(725,999901931882307726),(731,1080977166776803345),(733,138554908500148),(738,15235530939),(739,1040455771220271273),(746,8671005664617938149515),(761,128655344214185),(763,1585335795895246865),(777,15771943051),(779,999917328870326361),(780,28455206974),(789,213856219643910),(790,69521425946094037854437510),(791,8670987650768647307402),(792,213308745809960),(793,222652312666118),(794,224851335921670),(795,224853617901608),(796,38690238458675448379015228),(798,1400676665629884486),(799,837764649587949706),(800,3547451),(801,999913480378474635),(803,3547409),(804,216057524879400),(805,3350807),(807,3547417),(810,220455571390504),(811,179775788908616),(812,28992077886),(813,3187015),(814,229255959691314),(815,3350823),(816,9150548930945954291766),(822,8892339543313493459086),(825,3449143),(828,3547447),(829,127008760193063),(830,563016477834625053),(831,3416379),(835,82209907568657337390530567),(836,3252597),(837,1139548159443640499),(838,218258695880776),(840,3984978661712146915407),(841,8634008573885799284871),(842,130307833077937),(844,224306009833544),(845,67103279131938002254094475),(846,123160135016604),(850,3481935),(851,3514703),(855,118211392749703),(857,3514711),(860,73752592532275843088703636),(861,3416411),(864,3514715),(866,118209782169739),(870,113811803005066),(871,68725987016766),(873,1126002723327918234),(874,9335065933273479381192),(876,2941263),(877,3416427),(880,198463056855046),(881,16913399937),(884,3948044635120364765226),(889,4381495706021261461097490666356870),(890,37480832969660159670714408),(894,1080961228892078233),(895,3481969),(896,3948044635120364806186),(897,9335178533709792256157),(898,3383667),(899,4280113056093288677446),(900,4280131072690821414986),(904,8302003220902328230038),(908,109412615340170),(911,1121530463808970936),(912,3449191),(913,127006076756103),(914,11812429963),(916,12322906983028797079631),(917,12987084341976316370961),(919,563016480049315900),(920,15200693646216236204092),(921,37783396411922744837865497),(922,127008090284167),(923,128658364219558),(924,4722848418612812308542),(925,1085496717577986172),(926,9187577559523492823249),(927,28186771518),(928,1414199006430904349),(929,4722830402015615115326),(930,1121528812863414441),(932,76473708761179823500034248),(940,9298239938639344369726),(948,1135035757279961163),(952,8855401009271242760281),(953,7896134288640320413774),(965,138553498763357),(969,13872496542763753201720),(977,8265105217604838694970),(1003,1103483076057931942),(1021,14832836817),(1022,999912930287362190),(1023,123709488226505),(1024,9150621011627119288416),(1025,113811735658643),(1026,950361788238839958),(1027,4722803380417515184157),(1028,3449209),(1030,13960339654),(1031,911193692718559914615343013959),(1032,38690090862204860565749816),(1034,126458200178759),(1035,132502762373259),(1036,27717009470),(1037,9150670557827942711496),(1038,1126029664987136075),(1039,563016479780880440),(1040,8855486621101919232150),(1041,576514084523606078),(1042,1666390692912095282),(1043,4722911475605067776056),(1044,3481959),(1045,4722848424659320815654),(1046,4949502224333669549936963355074711),(1047,127008022921399),(1048,9150666051479267770566),(1049,972895730972352647),(1050,1040449725315334286),(1051,8191331766408306016398),(1052,15705358435),(1053,3023183),(1054,4612194984014522073136),(1055,12416532649),(1056,129205166981262),(1057,28723642430),(1058,1585329197751664657),(1059,26599578134329822517215302),(1060,118209782169742),(1062,132506722082992),(1064,999917328803635350),(1065,614091105937163543278098448591),(1066,1139548161054187691),(1067,1139543212648366288),(1068,1121528814205984944),(1069,127558852821175),(1070,1017879494000427062),(1072,9224214308951476519051),(1074,9799065734),(1076,3514721),(1077,3383643),(1078,4722803382616941281354),(1079,1418684465659994141),(1080,9335178537559492362413),(1081,3099395317540793450536),(1082,8634116679520457720015),(1083,139103322218696),(1084,1130521717258764434),(1085,123709286916174),(1086,136904298930380),(1087,2810167),(1088,3449175),(1089,1126002723596443818),(1090,842273747646120104),(1091,100616522317962),(1092,127005875388566),(1093,15532437765679623749654),(1094,9150593984536427307062),(1096,3416445),(1097,1121530462063755417),(1098,3800425643785434251278),(1099,13892976810),(1100,213310893555784),(1101,2048225),(1102,16980361403),(1104,122056126677131),(1105,122058341269643),(1106,1171534),(1107,102814740201606),(1108,12550627462),(1110,13892796566),(1111,1139543212782420168),(1112,1414163272303042586),(1113,16779059407),(1115,3383631),(1116,833266548525547670),(1117,194069708595270),(1118,3247018815225405685786),(1119,414379550068752410),(1120,16913465473),(1121,626472924550663521501164847320),(1122,76473745654665222811222200),(1123,9298280537558256320614),(1124,8486470663288824971398),(1125,16644964481),(1126,16644833409),(1127,132503433453707),(1128,31435871735624144177905702),(1130,139104127533245),(1132,85770296074299),(1133,127558852591799),(1134,127005875323022),(1135,76473708761179823231574216),(1136,102815478431883),(1137,13208413754460270542886),(1138,136905573728361),(1139,1053965465020031072),(1140,11812520075),(1141,102816149545099),(1143,76171588022775454071480489),(1144,9187564034978970435768),(1145,9150670557827942449320),(1146,102816686727315),(1147,15033663581),(1148,132505715417264),(1149,1666385743230418971),(1150,136903225057464),(1151,1126029113016426669),(1152,1135039063399211180),(1153,124806852067470),(1157,3449203),(1158,38991473613737846349578266),(1159,8634076139426088599690),(1160,136351858475181),(1162,102265051635847),(1163,6936818044360979538062),(1164,3039543),(1165,76473782561672416254722225),(1166,118207634555014),(1167,14429642890),(1168,1126002723596443802),(1169,8523413693231168536710),(1170,1139543212648243404),(1171,1918659564040838266886),(1173,1126029114626760843),(1174,3416435),(1175,9335174030110903509197),(1176,999913480378310791),(1177,1053944578527314058),(1178,1396148323836420118),(1179,132505379938511),(1180,136351858401432),(1181,1126029114626662539),(1182,1139543212648317098),(1183,1126002723596370090),(1184,129205167063182),(1185,1139543212648267957),(1186,136355885293748),(1187,1139548159443697781),(1188,3481963),(1189,1139548160517701813),(1190,15906218126),(1191,12684992654),(1192,11409891470),(1193,123709622509772),(1194,3800425643785434251290),(1196,1053944578527420558),(1197,8892339564757392785560),(1198,8634116676221453066444),(1199,1139548159443697773),(1200,1085497268072218825),(1201,1139547061341700269),(1202,1085491220020134095),(1204,136905573990505),(1205,136349642858551),(1207,9335174025159879524520),(1208,1121528814071767238),(1209,8634076139976448901318),(1210,626472924513770026206316077244),(1211,127008760971335),(1212,69521425950599287017750662),(1214,8486322025807008301223),(1216,1040449725315760270),(1217,9298244509318241714380),(1220,121510599155912),(1221,122059751022794),(1222,70730646913613842355404934),(1223,138553498738781),(1224,549712178564204378442627088567),(1225,123155503587415),(1226,1080963428250878096),(1227,1135044010866049236),(1229,1024093),(1230,9187559531376322674827),(1231,16913268865),(1232,136904768684149),(1233,136903694131305),(1234,14832787611),(1235,9335174029561080512725),(1236,977398780709625990),(1237,136905573990569),(1238,828762948898070675),(1239,576514084792107070),(1240,1126003273486450845),(1242,563003285238792254),(1243,3099408829990284967942),(1244,9187491980683735875734),(1245,9298244509318241820880),(1246,916185040805901156987932467227),(1247,122607760990262),(1248,13356005721448725102666),(1249,1040430481446068370),(1250,8892375597952793968813),(1251,1126034609567867050),(1252,1040449725517127830),(1254,999913480378343563),(1256,522471439019425866),(1257,9335178530411660304589),(1258,8486344547101800751238),(1259,1085494518957400233),(1261,27918336062),(1262,4722929486155286560797),(1263,576493741612089370),(1264,576493191252230170),(1265,38690090731581227435180057),(1266,999917878962176135),(1267,999913480378728583),(1268,9298240005716869087291),(1269,1058448727910523015),(1270,69521425955105635693084872),(1271,69521425946094587946287304),(1272,1121520017039089872),(1274,1067476821644869837),(1276,13208413754460270772294),(1277,824256049930616982),(1278,75564837437447382915825810),(1279,1121523315976634537),(1280,1040455771153162409),(1281,6899911046515666509959),(1282,8560329705974331457736),(1283,127008761307271),(1285,1121530463808970968),(1286,71032878404550149388493005),(1287,103375480398456633684475911),(1288,70428415494743934782554318),(1289,75264118786712700272099528),(1290,1753171),(1291,9224435015574619799756),(1292,100949475365906288218857546),(1293,1040450275608510671),(1294,1121528814205984976),(1295,138548733550685),(1296,100953275899619970961244239),(1297,1187864),(1298,13960339658),(1299,12282159242),(1300,76473708761179823164465352),(1301,1878060425422848074),(1302,968374535333232778),(1303,118209782145162),(1304,184175983083602),(1305,12322888955985366491143),(1306,373842204814802950),(1308,15235211431),(1309,9224218816401475289258),(1310,264950604278852041717978906703),(1312,1666385744035799095),(1314,4746653366775841286068112920764616),(1315,579425459811504063240736440520),(1316,968374537145335946),(1317,114912791191690),(1318,12618009843415447429145),(1319,96768433021074),(1320,26297235985448174767718406),(1321,76473782548158868056817868),(1322,103916265373864),(1323,75264524642109967228846280),(1324,579425459516229991292528443406),(1325,13651712129605042642994),(1326,1139547610761617589),(1327,9335178537559492624589),(1328,123709823844560),(1329,203964910485530),(1330,128457260727661745998151750),(1331,9224435015574619922637),(1333,118761685926041),(1334,139103053611165),(1335,203424885522482),(1336,1139544861982556347),(1337,9335178537559157080281),(1338,9298240005718076661856),(1340,999917878962192582),(1341,1085494518957547718),(1342,15772401851),(1343,1121523315976626377),(1344,132506990485703),(1345,132506990485680),(1347,1504261104783187982),(1348,1504253408134668358),(1349,1062978719843836074),(1350,127008761258150),(1351,8523395679932774531207),(1353,1126002723394896011),(1354,9335137990867584409801),(1355,136351656902713),(1356,128657693196491),(1358,1540287703315832911),(1359,122060220801225),(1360,1040453574210543817),(1361,8892344075504718643412),(1362,1139514622124392616),(1363,13356005721448725102671),(1364,576514084792041534),(1365,837770147146154130),(1366,3948071662766114136143),(1367,13651712112013326565426),(1368,136905572950073),(1369,9224457533572756660429),(1370,132505379938449),(1371,136903762043084),(1372,1121523315976560841),(1373,8560329705974532849870),(1374,9298280541963484373208),(1375,1135044011470029001),(1377,101716906614956),(1378,136901614207129),(1379,626472924366146514227314466984),(1380,1121528814205788361),(1381,138555176919241),(1382,576524530555174974),(1383,74960116115567355374223382),(1385,1585329197751697487),(1386,842273746773524627),(1387,1139543212648112304),(1388,138554908508349),(1389,1139539913106366621),(1390,16980467934),(1391,1121498024323219628),(1392,16107184225),(1393,9335174030111171870889),(1394,1139547611365474472),(1395,1121520016703463627),(1396,118761685926086),(1397,1013428677844304070),(1398,441397848425512986),(1399,968375087236817043),(1400,1585329197751664719),(1401,129204697260200),(1403,1121530462130856089),(1404,127005942538418),(1405,1044962122311327951),(1406,1612347497450889286),(1407,127005405356167),(1408,1121515068766748853),(1409,76473745650164371560169672),(1410,72544146395566073649102998),(1411,1126029664987168970),(1412,112443752373287389384835154),(1413,1139547611365736648),(1414,9224218816399394660499),(1415,118761685901513),(1417,999917324843245639),(1418,13208413748962376736809),(1419,136904701427881),(1421,69521425977624183921295560),(1422,9298244509318241714379),(1423,9187564043225576104141),(1424,1751928294405693446),(1425,1085495067505270953),(1426,1053960524197863574),(1427,1121530463137759433),(1428,138554573062273),(1429,9150666051479267893455),(1430,13355924648406880313355),(1431,1040455772629557383),(1432,8523368657784717525126),(1433,1044962120431968425),(1434,9150666051479267909830),(1435,8634076139426289926282),(1436,1139543212782157992),(1437,1121523315305160857),(1438,130306356682952),(1439,1121528814205796521),(1440,188022394642454),(1441,188022394642502),(1442,111225898316026437949849648),(1443,1253404),(1444,128656753606794),(1445,414378999440523286),(1446,9335174027911947329752),(1447,1139547609419415733),(1448,75264155684705546628858025),(1449,576949579732933302138698842246),(1450,576493741612023834),(1451,8892375600151817486536),(1452,1121528813870399686),(1453,1121520016837714127),(1455,9187582063123053093072),(1456,626473226929692370600772370637),(1457,38690090848697359949873208),(1458,1135044010865787060),(1459,1121523863249158325),(1460,837770698043064486),(1461,8670816494189987397805),(1462,27717009467),(1463,576514083986563101),(1465,4722848424659589251114),(1466,1085495617328038030),(1467,8892380109250009637006),(1468,132502762373262),(1469,999912930287337611),(1470,1035927981263011974),(1471,576493741612130330),(1472,1139540462862303419),(1473,132502292406414),(1474,127558852821161),(1475,8892389111500186714283),(1477,1139513522210095258),(1478,851283145454321821),(1479,76171477229674282825007164),(1480,101167351873674),(1481,1049465169229701254),(1482,127005405561001),(1483,1126003273486385299),(1484,1139543210836074669),(1485,1896072624640639014),(1486,1634898480936575074),(1487,1126002722790916238),(1489,1117025214578606253),(1491,1135011021960126620),(1492,98416425255046),(1493,70730646787499309766131846),(1494,4722722307926835838990),(1495,127005942538390),(1496,871585959134056320822714302561),(1497,100616656593046),(1498,9187577559522083479729),(1499,102266863534215),(1500,1396148323836420134),(1501,4722875442959758254142),(1502,1040455773166624934),(1503,11812552719),(1504,76473782561663618685304988),(1505,1666395639640449079),(1506,1062978720112394410),(1507,102266863755433),(1508,6899834467178045816895),(1509,9187577545776375971992),(1510,16443482301),(1511,69521425950599287017750671),(1512,127008760782983),(1513,100949475365906288218857486),(1514,76472122066435818657104020),(1515,999899732926120074),(1516,101167352037514),(1517,1121528813870399654),(1518,8892366589103936454790),(1519,126458199138375),(1520,1139544861982818491),(1521,9335092956520846581959),(1522,1843228),(1523,619042866094341096473919889614),(1524,1049465171377447046),(1525,1035947225669755014),(1526,1049465169229775018),(1527,1121528814205796553),(1528,1126029114627170474),(1529,1558298802887548957),(1530,111225898279992691517685777),(1532,1126032413766205613),(1534,56826413423925238221193367),(1535,102815814008966),(1536,1126003273486385291),(1537,8486322025806873903238),(1538,1126003273486434477),(1540,9335178537559156818100),(1541,1126029664987168938),(1542,102816418193576),(1543,1196175),(1544,11811512359),(1545,9298244509318241452204),(1547,9334894774494990540970),(1548,9298280541963484332243),(1549,8265069165717538734161),(1551,12483739711),(1552,1130522268155568263),(1553,8486322025807209447558),(1554,1008891537675518010),(1555,128658431598758),(1556,1008908581582118970),(1557,554663635456598577389639958668),(1558,134705208270977),(1559,118210855911559),(1560,1139543209359646889),(1561,1035929631336038570),(1562,1121515066753458342),(1564,851283145991192733),(1565,122056126677127),(1566,1035927977034801206),(1567,1612347497450889254),(1568,75264635254997872939532440),(1570,1058470171071963274),(1572,3210107311030276784134),(1573,999901932754788494),(1574,76473782561672416254722220),(1575,1126029114627145915),(1576,123160268374094),(1577,127008761053319),(1578,9187564043223428407462),(1579,11812397191),(1580,127005942538416),(1581,16174629009),(1582,9187577558973266985127),(1583,623997044287575754777094971572),(1584,9335178535360469491900),(1585,9335174027362191507637),(1586,130304208887976),(1587,1139548160517415093),(1588,569519521424225368697598492872),(1589,9335174030110903435477),(1590,136904701657257),(1591,1121524415823773900),(1592,15827788357033611886671),(1593,9335151509361906786461),(1594,130307631538349),(1595,1396207697665654839),(1596,9150666051479267491982),(1597,1117024664621293736),(1598,108863933186183),(1600,1121528813870252205),(1601,102266930913449),(1602,203426093522994),(1603,139104664404189),(1604,129204428587147),(1605,8597218681173321253006),(1606,1080981022584717456),(1607,1126029114626932875),(1608,56221839838157080735432850),(1609,102266662445211),(1610,16443400338),(1611,1013431976445321297),(1612,626471413208890032881357258924),(1613,76473745654670720973349071),(1614,12550799499),(1615,9224218816399394660486),(1616,132506923147406),(1617,194069708595222),(1618,8560298174177856389209),(1619,136903627759817),(1620,128106460790951),(1621,9298086833846011830353),(1622,7600761199081552486428),(1623,1067481767030948006),(1624,15235129515),(1625,837770698042949779),(1626,842274297670189194),(1627,101167352119462),(1628,9150670557824788332711),(1629,1914089222441812010),(1630,569519521350402341061121892486),(1631,9335137998015349260457),(1632,1711436585998180381),(1633,113811266027659),(1634,8523413693231168536719),(1635,113811735838855),(1636,623997044324487282614945054891),(1637,132503232192680),(1638,16174710961),(1639,1950091078002991142),(1640,13892763675),(1641,122055858176027),(1644,8523373161384681005198),(1645,112443752373287389384572978),(1647,16912425077),(1649,9335174032310597722319),(1650,1139543212648169648),(1651,1085495068646301872),(1652,1126029113016328365),(1654,1139543212648349866),(1655,1139544861981777981),(1657,103916131229862),(1659,1666400589724704818),(1660,138544975380542),(1661,1135011022027235484),(1662,1135043453593067613),(1663,127558852329543),(1664,1049431081818857606),(1666,3288653839),(1668,1121528813870096557),(1669,113810863341703),(1670,1080977169931051089),(1673,83569393999959),(1676,128105185640590),(1678,95119165497486),(1679,102815948218510),(1680,100616656527502),(1681,231453103939606),(1684,6899906536868456636566),(1686,9335178533709792370861),(1687,12323479010008447508560),(1690,1826902),(1691,927843788289327131),(1692,1121528813870317752),(1694,139100906021032),(1695,134702188298408),(1698,127008761127081),(1699,222655064268806),(1700,10469777501),(1701,9335174030110903369933),(1702,98967926169768),(1703,128105185681579),(1705,8486186877131357364311),(1707,1139547609419407541),(1713,9150666051479267631272),(1714,119310837670039),(1715,65289853522526062416937096),(1717,7896044216647773003834),(1718,7895909108658951888924),(1719,1040449725315334283),(1720,999912927065718923),(1722,100949475365900790123339790),(1723,842273747645841542),(1724,584378731421104036603173093553),(1725,9150666047630171045977),(1726,9150593984536695742522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457753 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e41ed810d0f71 0x5043d887b31376 0x133c55e87b708f6 0x1b8c097899f007e) (w 0x2192083c1071182 0x55c10b80bf18fa 0x16842dd84050b3a 0x177c2ec801b0512)) (q (w 0x34c0d1878f0e8a 0x1a8c4968881082a 0xc5c17e84ab0d42 0x1ec43d988c10f6e) (w 0x43c1e283990282 0x267c09780690dc6 0x157410485888037 0xbdc27a81a902fe))) (q (q (w 0x166438586a50706 0x16cc2ef8a0509a2 0x230400d8a0b0b42 0xe640a087b1025e) (w 0x1b8c083810f078a 0x1ecc1ed8069133e 0x174c05784068037 0x9cc4028aab04ea)) (q (w 0x230426581a30f1e 0x267c371810f025e 0xf6c2f3841501a6 0x1c84271818117ce) (w 0xbf425586a31102 0x13e428387b709ae 0x1ecc46080690036 0x41c1cc81410f62)))) (q (q (q (w 0x187200dc99f0dc6 0x296c49a414d807e 0x1ad43568679125a 0x23040d18219082a) (w 0x32840bf4151825e 0x1d142ee85b302af 0x68c14481568347 0x43c0a8878f0e8a)) (q (w 0x1e7c097801b020e 0x1ecc0a683db0bce 0x5464cf88c10dc6 0x13d42d981a902ad) (w 0x1edc2838a0b1a72 0x6c0a882f705fa 0x1ec43d9812f1182 0x1b8c083810f0282))) (q (q (w 0x2d643db401b933e 0x1b8c0a8c2f705fa 0x5043d887b31182 0xf6c51880d88347) (w 0x1ecc09785d90b42 0x134c0d183990f62 0xf1426c8a570f6e 0x6c3dc8141020e)) (q (w 0x75e4cf88c10dc6 0x137c36e86a701b1 0xe643d881d709f2 0x295c3db84d30346) (w 0x50408383c509b2 0x2304371801b0f72 0x2ffc2f4401b933e 0x7fc30e8bbf1842))))) (q (q (q (q (w 0x16141f0803f00d2 0x267c08783f70bb2 0x1b8c09788c10036 0x29418081be820f) (w 0x137c4de804103b2 0x11e42c985210b3e 0x1aec36d892d0e42 0xd2426986a10d46)) (q (w 0x50408383808283 0x1ec41cc851b0692 0x176427c83d10f6e 0xeec55f8a1307ee) (w 0x6c4cf86e3021e 0x7fa083c12f1182 0x30cc60781cf07b2 0x23c41f0816b0042))) (q (q (w 0x285c2f385d90b0a 0x43c50983f70e7a 0x2afc1dd84d70782 0x1b8c460812f0036) (w 0x41c3dc803f133e 0x45c07f8528820f 0x306469c85b3084e 0x4bc00d81071416)) (q (w 0x1b8c087803f1182 0xcd40054107933e 0x2c6c419899101ee 0x109c3718abf157a) (w 0x267c08384cf07ea 0x4bc460801b007e 0x6fe0b782948347 0x68c17a8ae71315)))) (q (q (q (w 0x41c2678abd1636 0x267c00d8abf007e 0x6e37188c1025e 0x3b409080b1019d) (w 0x109a067c17514d6 0x5fc07b805f0162 0x5545ea405f8262 0x17c06683e5084e)) (q (w 0xfc00d80cf02ce 0x20cc17a8035185a 0x177449b85110a26 0xfc00d88c50bbe) (w 0x25943ff887680bf 0x33e00d88cd019b 0x159c2ec8c2d02fd 0x6c5648511020f))) (q (q (w 0x68e0448932825f 0x178c0cc81d7866a 0x5fc52e8c670512 0xbd42b28b1f1066) (w 0x6c06681af025e 0x824067805f126e 0x163428888ae80bf 0x33c49b805f0b1e)) (q (w 0x2b843da405f8036 0xc1c01f8a78819b 0x17c06683b5099e 0x326202fc03f0036) (w 0x76614a8bcb02fa 0x45c4d584d9105a 0x12cc06685af0bba 0x2b74465801b134e)))))) (q (q (q (q (q (w 0x23fa10fc03f0036 0x5fc2118b99070e 0x178c63383f50c16 0x26ac01f85590abe) (w 0x33c00d85af0bba 0x180430e422b843e 0x322126c01b007e 0x109c20381150156)) (q (w 0x94e1c581fc822b 0x5fc14a80f11845 0xf84129842901fe 0x7a40f1824d022a) (w 0x5fc2b38c731732 0x26ac01f82f10486 0x33c63585af0bba 0x3c600d805f043e))) (q (q (w 0x5fc41982891805 0x18442b385810afe 0x26ac2ec83e107ea 0x33c63585af0bba) (w 0x24d208ac01b043e 0x1ee43c784d30c7a 0x22743cf424d8f6e 0x13e400d803f049a)) (q (w 0x34c2ee82770bb2 0x109c21182f701fe 0x31ac11580f1022a 0x17c10f80cf0b5e) (w 0x5fa02fc01b007e 0x6c3088b9915de 0x5d424a8139019a 0x17442eb851304e2)))) (q (q (q (w 0x112c55b89370b0e 0x33400d80ff08b2 0x107c0b240cf88a2 0x140440680891756) (w 0x4e6639817481e3 0x159458f80cf01e1 0x6c01f8ab7126e 0x17c22880cd0896)) (q (w 0x2a9453840cf853e 0x35e2078c01b14ba 0x3c43cf80cf06a2 0x16342c385d10a26) (w 0x2adc49b8565163e 0xfc228844b019a 0x1cda067c05f0036 0x15942c6821f83ea))) (q (q (w 0xbd41878cd910a6 0x1124227874910ee 0x33c46688cb0776 0x33b202fc01b00be) (w 0xe3c1ca8a8303e6 0x259443b89611502 0x232c46683bb007e 0x170c57e40cf8036)) (q (w 0x1af44148881081e 0x1edc3bd83710d7e 0x124423d87b90f7a 0x123c4b9830905ee) (w 0xfc00d896510ee 0x1ecc46588cd0776 0xb12115c7b307b6 0x17c115879f1152))))) (q (q (q (q (w 0x25cc18585fd0c0e 0x21dc24780cf0ab2 0xeec01f801b12ca 0x2cda115c8cb119a) (w 0x339c115864303e6 0x33c2ac89730666 0xeec4b2848f10ee 0x6c01f88cd1196)) (q (w 0x8ae2d785d8819f 0x74a126c585126e 0x6c01f8643113a 0x93400d425383c2) (w 0x17842d7887a849b 0x8540f981ad035e 0x784129824d019a 0x936067837b0036))) (q (q (w 0x5fa129c87b0199 0x177412189ab03c6 0x16bc246856d0c22 0x6c06683af04a6) (w 0xa3c689425986f6 0x864363878f0982 0xf6c1b8890d10d6 0x1edc3bd84d30252)) (q (w 0x1e7c27e87b50f72 0x6e40bc856701e2 0x97e23d801b0b5e 0x74c00280811979) (w 0xb0e28980f08577 0xaec39e82d18b12 0xe6401f8a6d04be 0x16bc02f87b3076e)))) (q (q (q (w 0x9341dd893718d6 0x97e06782590036 0xbae2b381e30c21 0x97c175889d0575) (w 0x96449b85af18d6 0x33c02f801b007e 0x14441ad89ee84b3 0x16342c786430aca)) (q (w 0x1764067425f8366 0x105400a86e08607 0x20a435984e5033e 0x1ba4385870d069e) (w 0x1fb43f384d30b32 0x15d465d419f8faa 0x134c2cc87070e16 0x28540cf87b90f6e))) (q (q (w 0xc8404e83030b42 0x279c4f78be90016 0x190c4b9835b05ee 0x123c23d81b90b7a) (w 0x96412f80cd099e 0xfc02f80cf049a 0x29542ee419f8036 0x67c5f189728607)) (q (w 0x97c06684cf091e 0x6c01f824d04b2 0x6a0cfc0cf00be 0xa440bf424d80b2) (w 0x334126819e84b3 0x182c4d58302849b 0x2874506425f90aa 0xc0e564893705ea))))))) (q (q (q (q (q (q (w 0xfc18185af04bd 0x9342ac805f019e 0x67e0cf801b0bc6 0x20a4270818103f5) (w 0xf6c2698bf30d7e 0x7ea126c7b50ef6 0x2ed444b425f92fa 0xec417a85af033e)) (q (w 0x67e00d80cf076e 0x291a181c5131645 0x6cc2c785650a22 0x2952183cce50b1a) (w 0xb92184c01b1732 0x174c30586110bc6 0xc1c28885070b02 0xb94083858685cb))) (q (q (w 0xfc00d805f0612 0x41e067819f0606 0x21dc56485111699 0x6c067810712ca) (w 0xc2e2c085de820f 0x183c4a58b9902fd 0x16c466543118036 0xc2c2c385130bba)) (q (w 0xfc0cf8307020e 0x41e067805f0036 0x25ca0cfc28915bd 0x133c24785d90666) (w 0xfc00d8add019a 0x3342678877190e 0xfc067801b020e 0x26ac0ec85dc8643)))) (q (q (q (w 0x16bc066803f15ba 0x5ac06641d98036 0x5bc0ec4329820e 0x2ec40141d9819a) (w 0x22b2196c05f07ce 0x101c06480ab015a 0x764144828f065a 0x16bc2ee8329091a)) (q (w 0xdec12980cf0036 0x2b608380cd0642 0x33e46584610199 0x41e46683030611) (w 0x6c01f8a95019d 0xfc4c540cf815a 0xbd20ecc8cd0776 0xeec22d89ef125e))) (q (q (w 0x326c0fa8c268643 0x27bc1c983070a0e 0x17c05680cf03b2 0x2172194c03f0036) (w 0x6c031879f1772 0x9dc26d85bd0ae6 0x159c6848610865b 0x1ad433c832d02fe)) (q (w 0x2d442788b430302 0x1c7c4b882f709b2 0x17c3d9842d0a0e 0x6c1d889250ff6) (w 0xcb6056893707fa 0x1e7c2c484f90499 0x184463980f103d2 0x6c0bc856705d6))))) (q (q (q (q (w 0xff402f87b3019e 0xd2e3db87b9015a 0xb743cf82bb0499 0x16140bf861101e2) (w 0x176c27c85130afe 0x1ee43d9801b007e 0x23542c4424d8f6e 0xfc121817f035e)) (q (w 0xa240cc435d8036 0x32bc0fe817f0046 0x179415d801b1862 0xd74308860d0b06) (w 0x1fec1a5824d0bae 0x24dc1fe83b1124a 0x33c1908329065a 0xfc00d805f015a))) (q (q (w 0xdec129402383b2 0x232c056845b144a 0x2912011c023019a 0x23344658a290776) (w 0x232c22d80cc83b3 0x6c1a8892505ea 0x93601180cf015a 0x2fac45e802919a1)) (q (w 0xf6c216880d05ee 0xd040668b5b04a7 0x2b4011805f0f66 0x1ecc1a082528643) (w 0x94e056802300be 0x322c40b896f16f9 0xd6c002805312a2 0xc8412983b10712)))) (q (q (q (w 0x76412680230036 0x17c00d803f049a 0x30aa0ecc023019e 0xff41ff871f020e) (w 0xd6c17a845f00a2 0x32044c48565008e 0x3341968c9b143a 0x33c056801b119a)) (q (w 0x2f92023c1d90046 0x275c4fe42538252 0x18342b382d502fe 0x232c00d85e50c12) (w 0xf6c12988bc8643 0xc843d9879f0653 0xeec1ca82f709b2 0x24029804d00a2))) (q (q (w 0x116c126835b1196 0xfc17983fd07f6 0xd04056842d00be 0xcb602381d90046) (w 0xbdc48781f509ed 0x13641ed8253117a 0x252c2f287b30f3e 0x161c285820902fe)) (q (w 0x9341b783530b1a 0x11ac1dd83dd1312 0x17c00d803f1196 0xd0406780ad085a) (w 0xcb402381d90046 0x74c10a8896849b 0xd2e2f185e502fa 0x5fc0f181e9112d)))))) (q (q (q (q (q (w 0x174428786110696 0x178c26c838d09de 0x21f4497835306de 0x7640238023015a) (w 0xca20ecc01b049a 0x1e7c0ec883705ee 0x8c1a080ad085a 0x6c2f287b3065a)) (q (w 0x22cc023803f00be 0x33c01180471312 0x11e0b88023815a 0x8c1df83bd0199) (w 0x11e02380cc80bf 0x17f4056c20f0b19 0x17c0a6801b0046 0x41c30840cf808e))) (q (q (w 0x8440bf8c2d0bba 0x2334109801b0b1a 0xfc02f80cf099e 0x101a083c0470046) (w 0x17741728245022a 0x17e40bf82f50bb2 0x41c2b385650bfe 0x133c4668213025e)) (q (w 0x53400d8023019e 0x33e023803f00be 0x159455b820f060d 0x6c067803f00be) (w 0x2b40238023119a 0x5c4023805f0046 0x1b0425440238046 0x17e01187b0808f)))) (q (q (q (w 0x2a742a18a650d61 0x2b626982fd0d22 0x12f434683a10ea5 0xa8c254847907d6) (w 0x1a240bf822f19b6 0x155c378820f0412 0x24b406c85930376 0x1b5c35386c10db6)) (q (w 0x6c2f584df0dba 0x3342b988cd0b7a 0x33e269805f0692 0x41e1ef821d15d9) (w 0x4560de81bb024d 0x49e1548cef0951 0x1bb437586410d82 0x17ac08381150b26))) (q (q (w 0xfc42cc412f8692 0xf5c37387011216 0x18ac08a88990b26 0xc04097812d0256) (w 0x6c2f580cf05f6 0x134c02f80cd0ae6 0x2c241f88708822b 0x1484373890b08de)) (q (w 0x4b40de8126825f 0x41e0958106824f 0xf5c23c812f08e5 0x41c31a87170d32) (w 0x137c00c82fb024e 0x190439086c109c2 0x148437686e70dd6 0x13e42e88513022a))))) (q (q (q (q (w 0xd7c2b2858d0b0e 0x134c05687b3156e 0x334216801b0bd6 0x17c1a488cd0b7a) (w 0x2c1a00cc7b70f72 0x24942ac8b6106da 0x233400d80190bc6 0x17440784019819a)) (q (w 0x6c2ac8857167e 0xb0a078c0cd119a 0x33446685870ba2 0x17c2168690820f) (w 0x150c2b28ab70f66 0x1e7c07887b9020e 0x233400d87b70032 0x2adc0924019819a))) (q (q (w 0x141c50e88570aca 0x2334011801b0032 0x17444264019819a 0x54442340f18c22) (w 0x1ecc1cc842d07b6 0x2ad41a488cd0896 0x641e189250f72 0x136402f80cd0036)) (q (w 0x6400d83c3124a 0x2b7426c4107819a 0x31b46318cca822b 0x233400d850710b2) (w 0x318c0bf4125819a 0x6c2c28209041a 0x1382093c0cd119a 0x1a40c083810db2)))) (q (q (q (w 0xbac4a7812f83f6 0x4be09781fc82a3 0x74c2c98b9d11d1 0xd240a8812f0372) (w 0x157c16887b909a6 0x3c42c484f90ba2 0x45409287b7024e 0xcdc08383cb06ea)) (q (w 0x17c00c83990ff6 0x6c01f88cd019a 0xc7c1c040198046 0x1bac39086a709c2) (w 0xd2426985930dce 0x3c40dc812e81e3 0x62078c34909a6 0x3743c74107899a))) (q (q (w 0x1c18c41158eca 0x163c0d3832109e6 0x5fc3db81b90a16 0x159c16a86910a4a) (w 0x1794539860d0a86 0x11e409182530f3e 0x1ac435689490d76 0x41c1fe82f1085a)) (q (w 0x13643dc805f0692 0x249422487b307b6 0x6c01183fb05e6 0x52a097c01908b6) (w 0x2d0c3db811505ee 0x13640978a9d1682 0x117402f89250f66 0x10b400d82f30892)))))))) (q (q (q (q (q (q (q (w 0x91c3eb412f8032 0x5460c98cf30c22 0x1a9427b82f70709 0x22c42bc86830302) (w 0x52425441d98432 0x1c6c323886b011e 0x168401885cd0e4e 0xb240ef86110dea)) (q (w 0x8461a485eb03b2 0x3541ef80c10151 0x1bbc2e6862b0e4e 0x77c30885570b42) (w 0x2282054c5eb0592 0x24cc100841f009e 0x15e40c080c189ee 0x1a4036806b0152))) (q (q (w 0x1dec3c782190422 0x11ac54b87bd0eca 0x15cc216816b02de 0x1ee43cf80230f62) (w 0x258417a835f09f2 0x8240bf822f025e 0x83c3a785870362 0xfc00d858d0406)) (q (w 0x302035c019020e 0x15e40ec818100d2 0xc4089406d8432 0x51c06a81bd124e) (w 0xa8400089350556 0x1c6c32786790c82 0x18442d085cd0e4e 0x1dec03682c90596)))) (q (q (q (w 0x1d943c7821902d6 0x10b400d803f0f7a 0x1ec41a4879f0032 0x11ac54b87b90046) (w 0x258417a835f09f2 0x8240bf822f025e 0x83c3a785870362 0x5bc03581070b1a)) (q (w 0x6c4104817f02a2 0x178c2f2858d0b0e 0x600c81070036 0xbd44a9833d1575) (w 0x1594129800080d7 0x64011806b091e 0x6c2f2879f025e 0x1edc05687b28003))) (q (q (w 0x13640008749089e 0x10b400d85e30f72 0x1ec400c812f020e 0x11ec23940018046) (w 0x1ab42a186bb14e6 0xd2454e869107b6 0x6c4a987b70f66 0x8c3d88019085a)) (q (w 0x123c52f406d8f72 0x1b426c806a8153 0x6c00080a9124a 0x600c812f0046) (w 0x2d82035c01910fa 0x41c00d806b091e 0x1e62036c0190002 0x6043208cf31162))))) (q (q (q (q (w 0x1e1446886b50252 0x2b41ed8a9d0f52 0x6c16e82fd0592 0x1edc0bf80230f62) (w 0x6c42e886111732 0x15942c6858709f2 0x136403580c3091e 0x1b42f285e30f66)) (q (w 0x8c00d800108a2 0x60838019085a 0x1dec2f281290f3d 0x6c01f816b0c3a) (w 0x1aec23c801900d7 0xf6c21684110d5a 0x232c22887b30692 0x334a036c0010032))) (q (q (w 0x2a644a895500d2 0x1edc08a88211575 0x136403680d30152 0x1ecc2168023007e) (w 0x64465846508a2 0x61a4851b0002 0x6c00cc03f15b9 0x17c00087b900db)) (q (w 0x2a61ed84148003 0x14fc35280d90f71 0xb8415381e30d06 0x6c4a5860f0592) (w 0x55402a800a815b 0x109c4f280f702b6 0xaac23c81b907a2 0x1aa435086410d76)))) (q (q (q (w 0x178c3dc834901b2 0x1e7c0948219015a 0x5ac3bd83990036 0xddc4fa8a7905ee) (w 0x5c46468a9f05ea 0xfc06684cf0046 0x6c01f889d0002 0x17ec0a640ad8f1e)) (q (w 0x29e419980c18bb2 0x6c01f8877091a 0x41e46580cd0002 0x1c05e88890635) (w 0x10a4428842707ca 0x2b40b880ff191a 0x8c01f8107099e 0x183a056c0cd0002))) (q (q (w 0x59413a85e5055e 0x3ec012802b0e46 0x41e1978319062e 0xfc00d8add0e6d) (w 0x134c51841138326 0x502097c3db0e52 0x1ee4394812f1346 0x232c00087b700da)) (q (w 0xf6c3dd874f074e 0x44a036c0ad0f66 0x6c01f84cf020e 0x41e06680010046) (w 0x41c43b850d10b5 0x6c01f8add09b2 0x302083c0cd1196 0x400d88770a1a)))))) (q (q (q (q (q (w 0x1552060c0cd1196 0x298c5e141138246 0x5342f2879f0252 0x5ac3bd83db0b42) (w 0x2b743dc8349019a 0x4be01f801b0f1e 0x5bc0978bcb0c21 0x6c03681070182)) (q (w 0x1ecc06688cb0002 0x6a427a406d815a 0x2b446d8294815b 0xcbc47e85d90b62) (w 0x133c1e6816f0a1a 0x27d446580230036 0x2b6000803f019a 0x2b443b8603164d))) (q (q (w 0x33446580010036 0x6c2fc814c815b 0x133c2fe814c8183 0xbd406085d90672) (w 0x1b44fa80ad134e 0x232c000801b007e 0x1b60668171019a 0x8c00d80191531)) (q (w 0x2b741ab401980da 0x133c011806d06d6 0x401f80cd0032 0x36c4db40198036) (w 0x2b6301859080db 0x282c060ca110bb1 0x2a8c09289ec819b 0x16bc2fc85fb1502)))) (q (q (q (w 0x108c011801b019a 0x12a206dc001007e 0x1a9436080d9192e 0x2a5c49a86750cee) (w 0x23343c7879f0f72 0xbdc06980ff01b6 0x13642118a6b084e 0x5342f285e30f66)) (q (w 0x64000801b007e 0x2332083c3db07a2 0x174c056406b80d6 0xfc462810f1546) (w 0x6c2d785b10002 0x6c01f88c51882 0x321c00d40ad8002 0x401f8023019a))) (q (q (w 0x178c26c80da824b 0x1ac3d9814d0036 0xf4400c83db020e 0x161c540849680d7) (w 0x176453c85fb0c0a 0x401f83f507c6 0x162206dc01b119a 0x36c2c38107824e)) (q (w 0x31a41f140db8032 0xe642c280f0824f 0x16bc47886110612 0x178c3dc812705e6) (w 0x13e40008023007e 0x141c3db85130a22 0x6c466801901b6 0x4be2d7812681e3))))) (q (q (q (q (w 0xfc09780f10c11 0x144400080230036 0x233400c80db0a0e 0x3c41fa812681e3) (w 0xfc06d85110a0e 0x233400c80010046 0x11e41808d4681b7 0x1c84360871509be)) (q (w 0x1c2437386eb0b5a 0x18c3cf84d30a42 0x1edc1f483f5045e 0x144c28382f502fe) (w 0x6c2f584f90a22 0xd2446685bd0032 0x268438440f18f72 0x2334000834909a6))) (q (q (w 0xbd418683e2825f 0x4bc3db8c6b09de 0x15643dc80f109b2 0x36c2a185670aca) (w 0x1ac00c80010036 0x17e430e40db919a 0x2342ef40f19416 0x216450585b10a0e)) (q (w 0x6c466803f01e2 0xc42046c0190002 0x294c1b5836d167e 0x8c00d85e30a72) (w 0x28ac36b40f1919a 0x28f41b284df019e 0x5043d9872905fa 0x16343cf84f91422)))) (q (q (q (w 0xfc0a685e50b0e 0x1ac00080230036 0x3c43dc84d30692 0x36c04687b709ae) (w 0x1ca43d940cf8032 0xfc27c8a110282 0x41c3db80010046 0x1ac06783990032)) (q (w 0x23426b80f10f72 0x177a067c01901b6 0x400d85e50be6 0x33c289814d119a) (w 0x233404684d701e2 0x25a408640cf8032 0x4944e887b30b42 0xd2426980cf08f6))) (q (q (w 0x1ac00080f10f72 0x36c04684d70f6e 0x1eca067c019119a 0x1c8426f82fd019a) (w 0x148427c85a10dce 0xd24269812f0e12 0x33c2a185590f72 0x233406d808d0f6e)) (q (w 0x4011801b007e 0x1b52046c06b0032 0x18aa066c5110afe 0x2d3455140cf807a) (w 0x6c0008019019a 0x334115808d007e 0x6c0008019011a 0x43c2c340cd807e))))))) (q (q (q (q (q (q (w 0x6404680cd0456 0x101a06dc01b0002 0x8601080c907ce 0xbf426f8c710db9) (w 0x10c419d40c989a6 0x1e9c0948bbf0692 0x1052064c0c90f06 0x1aec440847900da)) (q (w 0x51435086a30872 0x4a417e8bbf0956 0x1e143f2876f0f52 0x27407c87b30192) (w 0x2b417082eb0042 0x16141f485e50486 0x1824308816f0732 0x21dc2678aa30abe))) (q (q (w 0x13e40b580230bba 0x36c46185070a22 0x64035808d019a 0x8601f801b0002) (w 0x29e427c810d0f65 0x258454085870f6e 0x12342fe88770996 0xfc000806b08f6)) (q (w 0x6c0a685e30f72 0x982011c08d0032 0x18543c78a97022a 0x1edc27b81810a66) (w 0x13640b787b305fa 0x36417b86c30cf2 0x1a9401184cf0732 0x94c1a484790d7e)))) (q (q (q (w 0x400c85e50f3e 0x1ee4035808d007e 0x8400d814d0bc6 0x1e3c54b89348033) (w 0x6421480d301fe 0x133c1cc80d905ee 0x1afc33c86a50046 0x94c1a484790d86)) (q (w 0x17942f1879f0f72 0x234010816f029a 0x400d803f00d6 0x27fc57184d88003) (w 0x6000805e8033 0x1ec449b8c8102fd 0x282c63580190b62 0x159c1818ae48033))) (q (q (w 0x6e2c385df0bb2 0x8600d85131671 0x5fa011c5e50a11 0x163201fc01b0a26) (w 0x8401f805f8412 0xfe1ed84748043 0x2c035c9cd1ae1 0x25cc20386b907c2)) (q (w 0x91430e85fd060e 0x14442b282f50b02 0x842d885dd0ab2 0x75a036c4b70036) (w 0x6640368c670bc6 0xa2428982e51066 0x842d885dd0486 0x6425b80230036))))) (q (q (q (q (w 0x6e55487b48033 0x156424b40218002 0x5fc16f88f68047 0xe641218c1f0042) (w 0x11ec00d40218bca 0x17744d5802112ea 0xeec1cc800119c6 0x6e28485e5183e)) (q (w 0xa243a2813902fd 0xeec1df85dd051e 0x338c00d873d076e 0xdac50b40198032) (w 0x824602401b8a72 0x166c485873e8043 0x23600c87b080db 0x13ba04ec189196d))) (q (q (w 0x5a056ca05065e 0x1224397401787b6 0x33140d684f08193 0x71468e40cd8212) (w 0x3c6359841481b7 0xf6c083c65d13b5 0x4963528618821b 0x1862097c4d90159)) (q (w 0x1204261413988a6 0x51616b8b8c8283 0x2d9a0a3c50b0b1d 0x9418c414d8486) (w 0x176422185de804b 0x556684802082a3 0x1cc20adc9490c31 0x6a62a286211032)))) (q (q (q (w 0x15e0f681eb00ad 0x20620ebc4831551 0x65468541d98002 0x5f42d88c4c83bf) (w 0x8462c084f083db 0x7fc279832f0049 0x96285818b028e 0x4e20a3c3991045)) (q (w 0xf6c2aa41398692 0x10bc21986988427 0x94e0928728849b 0x210426a80271751) (w 0x10dc65184c6804f 0xa8e20988428543 0x5fa157c4d31599 0x1bc10a42c383d2))) (q (q (w 0x149a037c8e90402 0x14c0fe415b82b6 0xcd457d89810b0a 0x23ca168c07d01fe) (w 0x2782172c1790ace 0x188442142eb8432 0xc0e1068b948603 0x232183c87f1269)) (q (w 0x13c6454309924a 0xc3604484b7139a 0x17545a981cb0575 0x1b34002830d1092) (w 0x5ec04484b70512 0x2e4c5ba42bb82fa 0x22425b80050c86 0x74c07b82ce861b)))))) (q (q (q (q (q (w 0xe4c406853717d2 0x2e4c00581ff0b0a 0xc3425b861d0112 0x32a416781d28623) (w 0xe4c40689310a6e 0xc5e25b861d0112 0x32a41cb853706b5 0xc5c1d8858503fe)) (q (w 0x1874044830d0622 0x32a4406430d896e 0xaec18682011916 0x5f40bd80890a0e) (w 0x1d8c06e82a08577 0x178c1ad42a18f4a 0xd540e78540861b 0xc5e0598b0c8623))) (q (q (w 0x7340fe81a71081 0xc7e16d89b08637 0x1cfa0e8c1d11801 0x134c03643219736) (w 0x1f1441287c080db 0x239c3ed43298f8e 0xcee31a824c865b 0x23821a5c2fd0151)) (q (w 0x74421407f80fe 0x1dc43ef43578002 0xd7e2be87ba86bb 0x1acc4858aaf097d) (w 0x1ecc1ed83570e7e 0x34c10b8001003a 0x1772133c0ff04ce 0x1f7a088c111192a)))) (q (q (q (w 0x2a2a1b2cd0d1836 0xe8c3b9436d839a 0xe9c1c1435d86ba 0x145e8863e86e3) (w 0x11a21b9c1931246 0x6cc1fe88f9021e 0xe521bbc71f1a72 0x19941024147828e)) (q (w 0x73c46e42058c92 0x12dc07f8a270baa 0x21f42ef43798112 0x12600280488703) (w 0xe2639280991399 0xe521c6c41f17d5 0x9ca1b5c39706d6 0x20943d9439d84ce))) (q (q (w 0x242c1d0c7b90f6e 0x1b43db43bd8e7e 0x305a036c0010f72 0x10d426143bf82fa) (w 0xf0e107858e8783 0x592137c39d04dd 0x144c2c74085810a 0x634146826e873b)) (q (w 0xdec55b8018831b 0xc5e18b81648033 0xc7a1e2c5e318c1 0x179c0e8431f8bca) (w 0xf2e2f38c4e83a3 0x205a1e6c2871359 0x188c0a043d78386 0x21625b80848283))))) (q (q (q (q (w 0x8aa065c6270195 0x1794477422b88b6 0x15e02b836c87b3 0x20421b6c01d09fd) (w 0x178c52943dd8c4e 0xf86000842487bf 0x26321f4c01d0cb1 0x188c4ee43eb8112)) (q (w 0xffe30f863887f3 0x92200c13d10c1 0x740364025841a 0x10160008ace80db) (w 0x2f142c484e90a79 0x7ec2ae8b79009a 0xe32203c209038a 0x16f4065438d8052))) (q (q (w 0x10263128b628197 0x2b1a1b6c00106d9 0x18a45dd440f8512 0x8e2f180228823) (w 0x1012200c07d0801 0x3a461d4405803a 0xf7621a83dc81d3 0x104e3fe8b3d0725)) (q (w 0x1e1a20cc06509ed 0x35d220dc7810822 0xcb4190441d824a 0x20541b643218fb6) (w 0x10c6345817e884b 0x8242c68a4b0a7d 0x101e2ae81c5080e 0x10e649d857103f9)))) (q (q (q (w 0x6c2c68d4f0b0d 0x2e5200dcbf10ab6 0x18ba221cb850362 0x27ea21cc61b0872) (w 0x29d409c41a7834e 0x112659487c30fba 0x1f3200dc01b07bd 0xccc40d444f8902)) (q (w 0x2acc1ca830908a7 0x33942ac85e303e6 0x7ce1bd893d10ae 0x117629c8c650a81) (w 0x1052230c3bb0c85 0x1312232c26310fe 0x2fcc6a4886b0d8e 0x59c0b7877b0f6a))) (q (q (w 0x1ecc1ed8465022a 0x32a4276819915f6 0xbdc1cc81810056 0xe5c512820112a2) (w 0x86400e80010112 0x1c62232c4b70f1e 0x852233c8410276 0x2244a88bc503d6)) (q (w 0x6bc649826c88d3 0x7140f8821502f6 0x11a6456809908d2 0x80208cc1191159) (w 0x1fec5ab446b8302 0xe8c3d843fb87f6 0x8341ce446d8f76 0xcfe19f8120873b))))))))) (q (q (q (q (q (q (q (q (w 0x272037c1cf00dd 0x168c0d4409d841a 0x161c2fe89ba8353 0x11d610c867c88df) (w 0x11de19c85850a29 0x179410a817305c1 0x174c30886090486 0x2d3c0bf41738362)) (q (w 0x141c0d8887702e6 0x1bfc1af41738a1a 0x54427c80010c32 0x20bc1b9435f983e) (w 0x12160bc84770ba6 0x7430c86a51a5d 0x49c50984878f66 0x5bc1af848510b6))) (q (q (w 0x2e040bc82030002 0x16e4177839909b2 0xebc0be861105e6 0x183c2f1861b099e) (w 0x31ea1afc1e903d6 0xce60bc83391616 0xe1c1d7c4650f3d 0x13645c081e11062)) (q (w 0xce411582f10bc6 0x264646861106be 0x7ac307861b099e 0x14487446583d2) (w 0x2df4002830c890b 0x2e040f08089075e 0x133c04c8c8d06be 0x7a40f5860f0c36)))) (q (q (q (w 0x6fc1c0430d88ca 0x5e40be830d0b72 0x186c267835f0672 0x7a40f586110c1e) (w 0xed454f8486837f 0xc36000839905ea 0x1eec3db8b450f79 0x186437f83818002)) (q (w 0x216c186822b003a 0xd7c19c81bf0002 0x178c26c86110406 0x183c30d84cf0732) (w 0x6fe10481e903d6 0x6fc247848d18dd 0x29c44b98d368457 0xf6c01d8acd0b42))) (q (q (w 0x7a40f58001003a 0x25cc3e2430d8962 0x11ec258830d09a6 0xc360df848f0922) (w 0x80c5fa81710ea9 0x1afc37f87e70002 0xc341a48aad08e6 0xccc288847709f2)) (q (w 0x5e423d822b10ee 0xea115c3db037e 0x8ac3dc430d8002 0x8ac57587b28457) (w 0x6fc24688770666 0x21dc2868c0a8457 0x7ac0f0822b0bc6 0x17ec44d41e1837e))))) (q (q (q (q (w 0x7860f081bf0bb2 0x1d3c3d883a70701 0x186437f81710f76 0x182c19985e308de) (w 0x29e454f8aa1161e 0x12b443b82030b72 0x6fc24681e10002 0x6fe0be81eb03d2)) (q (w 0x320a026c04d032d 0x129c109422b8516 0x2dc1f342138002 0xd7e1068cbe8673) (w 0x14821c0c10d0f81 0x1ee41a486191292 0x12c444e43af8002 0x186c1238094876b))) (q (q (w 0x208c2418cac812b 0x2ecc6944465935e 0xd841b3852088ef 0x6940ce84e086c3) (w 0x21641ba81b2833b 0xd9e61e8798834b 0x1212243c4351045 0x2241008b7d0056)) (q (w 0x2c4c1c24485896e 0x266c35d86a708e6 0x1efc1a489db1086 0x42f385e50f72) (w 0x12d40b28069003a 0x12d4456861d0f62 0x45ef8bac891b 0x123e3dc8349003a)))) (q (q (q (w 0x178c2ac8a6707bd 0x6de0db8d0087bf 0xc3c24bc35516f5 0x32e40ff44999662) (w 0x12761d288228937 0x48c17b8d49117d 0x1ecc0b68765086e 0x1d943da8437028e)) (q (w 0x5a40b6808502e2 0x1d4000801d01f6 0x1d63d9800b096e 0x2120a3c6930015) (w 0x7ca042c12301f6 0x1efc3dd83991112 0x50442284c7042e 0x21ac32086c70556))) (q (q (w 0x1ed421b808b0d86 0x4fc0b3816b0eca 0x425b80fb115a 0x14d41a081b90e9e) (w 0x1e7c04281911a16 0x1cea0f9c1470016 0x10dc45f847b0902 0x8343b287b51a9a)) (q (w 0x4fc234816702d6 0x289445682f70626 0x7fc68580fb093e 0x51c00580870322) (w 0x216005808503e6 0x21400580870a05 0x1efa043c7b300ea 0xec23d85ed17c2)))))) (q (q (q (q (q (w 0xc29180a50a86 0x2dcc30c834f1292 0x13642ca8b2f0f6e 0x1ecc0008251003a) (w 0x16843dc829f001a 0x64468581b90466 0x136459783bc8007 0xe000801d0006)) (q (w 0x136459782af0f6d 0xc3dc8001003a 0x21404387b307b6 0xe3d9800b00ea) (w 0x9cc13a81b51109 0x2214143826c801b 0x1c001403b9a9a 0x28bc3574003800a))) (q (q (w 0xfa203ac003000a 0x21143dd40858002 0x1a4a043c7b50e9e 0x2044ea40a5800a) (w 0x8240fd413f800a 0x1520a3c1910382 0x27341a9805b0c86 0x5ec4ca405580e2)) (q (w 0x1c62ae853e80b7 0x7ce5e8819518f1 0x8ce27881b50211 0x22a077c0ef176d) (w 0xaae3b183490252 0x177a157c36b05e9 0xaba189c5131646 0xae413a42af861e)))) (q (q (q (w 0x248c00380291556 0x1f6a032c0650832 0x8ec6a6434f9aa6 0xef65c88275034e) (w 0xef21f4c8e509c5 0x1cac3a643bd83e2 0x10660b7816d0f4a 0x1a40fa8cff0705)) (q (w 0x11a641d8bf48707 0x78e0f18d0917d9 0x1f82017c02f0d0d 0xa063ca876b0502) (w 0x176a253c1f11825 0x186c0e68883138e 0x8e56b80228957 0x139a257c28f04e1))) (q (q (w 0xc0e01283030a16 0x2b664085070159 0x2222181c20d0605 0x3ac5d744bd8476) (w 0xe5c029890e8983 0x18b40298b368997 0x141c66444e1863a 0x13ce0c98ad489cb)) (q (w 0x2402011c02319c9 0xe4429e81eb0b06 0xe4624f8a2509da 0x6cc283838b09dd) (w 0x13b60d88b328717 0x5ca27ec19513d5 0x11441ca81e10d2a 0xc3c57d8b2b043e))))) (q (q (q (q (w 0x7a449f417389b2 0x87e17788de83c3 0x7ec57c81e10581 0x89c60741e18326) (w 0x179c0f081931082 0x13e41c141e1839a 0x3d460788dc844f 0x289a160c88901eb)) (q (w 0xb0644482c1039e 0x162c3dd812506e1 0xbdc18c874f065e 0x7fc46d806900ee) (w 0x6d441f87b10a56 0xa744568a01034e 0x2f64005823b0172 0x16f439186131752))) (q (q (w 0xb040c9801d0002 0x15f205cc10503c2 0x186437c86a5044e 0x69e10183a716da) (w 0x1eec113c74f114a 0x18fc0fd8ccd040e 0x2da4146817f038a 0x7400080090446)) (q (w 0x784160879f0326 0x2e4214ec0b90f7a 0x5f41448c5500de 0x1ef414e822d02f6) (w 0x78416081930172 0x2374103822680df 0x33346a6817f0f76 0x1e7c00e80010446)))) (q (q (q (w 0x2e60f08bc70582 0x64c05c80eb1555 0x2e60f0806f0eca 0x7ec11d828b15e5) (w 0x1bc3b280b918b2 0x303a037c2c10326 0x2e6160817f0446 0x2f44e481a70f61)) (q (w 0x8b43dd874f0452 0x5f4104820716d2 0x7400088dd0172 0x2f1c160879f0326) (w 0x28b455540b983c2 0x2e40e78d4d0446 0xb040f08193178e 0x2eb449688fa8173))) (q (q (w 0x236c17b89db13c2 0x28040da87b109a2 0x1a4402817f1392 0x8a411d81b9038a) (w 0x2e462c81fb03fe 0x1e7c160821700de 0x64c00e800103c2 0x1ec41a4838480df)) (q (w 0x52c17b806f0f72 0x430c86a50112 0x1bc26c8069003a 0x64c6b28c348173) (w 0x10b461a40bd8296 0x2f45de87b30546 0x52c17b801d0002 0x34c0c9806f09b2))))))) (q (q (q (q (q (q (w 0x28944248922817b 0x2f40848585034f 0x2402780531556 0x7fc4998d4d000a) (w 0x216c0c985c70172 0x315a05cc06f09b2 0x22140068c9f031e 0x70415c82ad056e)) (q (w 0x136442d81930172 0xa6c3df400d80de 0x1ef43b28b8b0876 0xa2414387b30166) (w 0x72c6068a490016 0x39c49c40b984ee 0x69a05ec1d30016 0x23a402985850096))) (q (q (w 0x2e442d8233017a 0x222457c80291402 0x13640a582f7001a 0x289a073c19300de) (w 0x64c1448d4d11d2 0x3457c8a011112 0x39a0c7c06f09b2 0x2e40c780bd009e)) (q (w 0x222457c80291402 0x52c17b8193001a 0x3d4006c06f09b2 0x229423483708173) (w 0x333410387bb0e9e 0x2ebc444823b02fe 0x110c03482030172 0xbdc00688dd03f6)))) (q (q (q (w 0x136442d814b09f2 0x3603781930002 0x2a9a037c12501b1 0xb6c4af40b989a6) (w 0x2ee460882a4817b 0xf245bb8a1681b3 0x39c2738a0481cf 0x3d64db847281cf)) (q (w 0x49623e847f1131 0xefa0c7c1591241 0x3741d941a78382 0x77421341b58ed6) (w 0x7861dd839283bb 0xedc1c742238962 0x2b72113c5170666 0x114425f4229896a))) (q (q (w 0x161463d4233885a 0x1eea14dc4ef072a 0x6a63df87b90352 0x34a214ec4750f79) (w 0x71421c42ad9a3e 0x82c103817e8583 0x21642ae84d885b7 0x4421431994ae)) (q (w 0x5f447f8b6a8667 0x82414143718c36 0xe0e00084c68507 0x173a1c7c0010985) (w 0x42e443958002 0xede00085768767 0x17d21e4c0010989 0x42be44438002))))) (q (q (q (q (w 0x11fe00089ae88d3 0x278a12ec00104b9 0x432c44bf8002 0x1316000873e8987) (w 0x1862263c00113b5 0x439c44e78002 0x140e000859689ff 0x2db2282c0010e85)) (q (w 0x441145098002 0x1446000882a8a1b 0x2aa2289c0011599 0x44ef45158002) (w 0x1476000851e8a2f 0x154a28fc00116dd 0x45aa45218002 0xe7e000839e8a4b))) (q (q (w 0x2dfa251c0010945 0x440345278002 0x14ce0008bb08a53 0x4da29ac001104d) (w 0x443641378002 0xe6e000839a8a73 0xa82175c00105d5 0x40ad42a18002)) (q (w 0x4e6000813882b7 0xf02129c00104a5 0x415143c18002 0xc8600083208547) (w 0x1072083c001020d 0x4232441d8002 0xe06000838088cb 0xa0220cc0010831)))) (q (q (q (w 0x408642818002 0x1276000849c821b 0x121a0ebc00103ad 0x403744878002) (w 0x7140af82008003 0x5b401a406f8326 0x2bc00381210356 0x77205ac265016a)) (q (w 0x224c19880f308b2 0xcfa079c61b051e 0x177c11680b5015e 0x10a2057c28f1aae) (w 0x22441a40b5896a 0x77633984c48357 0x1874167802b10f1 0x20c07e8007096a))) (q (q (w 0x99624187e0845b 0x2e3a08fc11f0f6d 0x120428a42cf803a 0x122402383328663) (w 0x8b40054047803a 0xcfe09d813d045b 0x8b419f80f70919 0x764363808681ef)) (q (w 0xcfc3628a92845b 0x2a5c399445981ee 0xfe2246c7650f7a 0xb4c2ee877b085a) (w 0xafc4a7817f0496 0x98c130821704ee 0x1ed44cd848d03ba 0x228c07680d30f7e)))))) (q (q (q (q (q (w 0x179400e8951096a 0x8040c0833f0d8a 0x3dc03e81cb08b2 0x3dc19f86c50f1e) (w 0x32a4088842287f3 0x1144130815104ee 0x1ef2088c18103ba 0x1efc4cd81110e5e)) (q (w 0x34c00483f90f1e 0x254425a88a301da 0xcfc36285e5003a 0x1f40e584590402) (w 0x1b143c7411181ee 0x98a1fcc0f7067e 0xafc10b83f903ba 0x740c081110592))) (q (q (w 0x1f445180d30402 0x12d419f80f70396 0x27a402a895c81ef 0x85441e81690732) (w 0x1e7c3df84b50f76 0x5ec10187b901ee 0x1474154405582fa 0x4460948489059a)) (q (w 0xe641d283350f61 0x5ac4cd87b50792 0x1b0433f81110ef6 0xccc26386c70e5a) (w 0x3dc3cf8c1f03b2 0x15410782a98e9e 0x1ee43df80f7183e 0x15416d82a880ab)))) (q (q (q (w 0x131202ac7b90f7e 0x1540ff81811116 0x3dc3cf8c1f01a6 0x11c3bd405580fa) (w 0x35bc09181330f62 0x1efc25a80551142 0xe9428a40558f72 0x1d3c19fc7b50553)) (q (w 0x1dec0b4899b02d6 0x1b040ec872d0222 0x1e7c263867f0666 0x247c0d587b101ee) (w 0x1efc60f87b900aa 0x13243b2405581ee 0x1dea1fcc7bd0f6a 0x28d453744238a06))) (q (q (w 0x24c01784f10066 0x2adc426820303ea 0x59c3b283f90a0e 0x2244281837f0ef6) (w 0x190445b886b0e0a 0x1b1c36487bb0c8e 0xe3c1d284110da2 0x1a40d587b10f6a)) (q (w 0x59403b874f1336 0x109c216842b05ee 0x3dc3cf8219096a 0x114414e877a805f) (w 0x1efc213802f02d6 0xbe25a80f70f3e 0xcfa019c86f0e81 0x864019877b02d6))))) (q (q (q (q (w 0x266c3a7802f07a2 0x1efc25a816500ee 0x6ac3d880f70f3e 0x26e40a087b4805f) (w 0x10b434287bd10d2 0x864213874108ea 0xbc09880bb0ef6 0x3dc3cf87bf096a)) (q (w 0x25c01c402f923e 0x13d419e84ed023a 0xc5439a81ff005a 0xbc0058c0f032a) (w 0xb34293402d923e 0x228409181330ef6 0xbe07b879f096a 0x1ec201cc0f70285))) (q (q (w 0xf2421683a50932 0x1d3c3da899b0282 0x12d401c816902d6 0x21a433f80050f7e) (w 0x34c13186770ce2 0x1e7c3df8219005e 0xb4309818101ee 0xb607b8c1f00aa)) (q (w 0x1403e81cf16f9 0xe615487b0805f 0x1dea02ac1331141 0x7745dc40938222) (w 0x2c0298896812f 0xf3a088c0891302 0xd5454f809902e6 0x20341b5811105a2)))) (q (q (q (w 0x12d418789811ade 0x44603e8009000a 0x260408ec1390f21 0x1e4434a83348287) (w 0x50c0cc813903fe 0x1e64002854302f6 0x78424187948287 0x1ecc09c8791061a)) (q (w 0x1e6400f81290286 0x50e2a1878d0eee 0x32ea032c19300c9 0x1f143e384e709a6) (w 0x7409c4173803a 0x14bc0b981b90a86 0x27b20b9c5430372 0x1ee20eec61b024e))) (q (q (w 0x358a0b9c52f02e6 0x107c6328581186a 0x52c2e381ff1556 0x2426c819310b6) (w 0x1ee20a5c52f0096 0x292403241e18a5e 0x7c427240658326 0x129c27841f197b6)) (q (w 0xa7609c87b083eb 0x1e82063c0c702a5 0xb8c13141538272 0x130c33c811d0432) (w 0x64c60f861b02a6 0x5cc0dc85430302 0xa7208ec04f03c2 0x474491814b183e)))))))) (q (q (q (q (q (q (w 0x5cc26c81b90a86 0x72c297800503c2 0x248c30b8394823b 0x59430d81f70f7a) (w 0x2a5c12780b10156 0x314c15c861b0532 0x248a0a5c2bd056a 0x52c07b85ab03ee)) (q (w 0x16d430d84c51012 0xae403281f105e6 0x1604629800b09f2 0x13640fa850b18ca) (w 0x17942b7856b02e6 0x79c297811d03a6 0xdbc4c54065803a 0x14bc30d856f0762))) (q (q (w 0xf0208ec06503ce 0x1ed424184351176 0xa820a5c7bd0ef6 0x2d0c0a186b5199e) (w 0x1c7c216845f04ee 0x1ecc063814b011a 0x6e44c081931386 0x17e42fe85ff06f6)) (q (w 0x11402780090aca 0xbdc1cc841308c2 0x604298804b072e 0x186c321869511d2) (w 0x4742f281d300ca 0x6041b6852f03ce 0xe5c34a82f711d2 0x74c298804b0c86)))) (q (q (q (w 0x14bc30d811d0bca 0x74a022c06503ce 0x15ac1ba85e50c86 0x79c03280450ada) (w 0x1e22022c61b0a5e 0x30fa025c7e117e6 0x5ec207404f89f6 0x4763fd8610818f)) (q (w 0x50e3c7821900d9 0x52e3d28c2908fd 0x1eac3d284110f41 0x5ce094830c82a7) (w 0x2a5a0d3c1a702fd 0x220426241e182de 0x184214ecb4103eb 0x1dc0ff42a196be))) (q (q (w 0x1452105c18b0416 0x2fba154c7a51852 0x179469642b58ace 0xaf610c81068573) (w 0xcdc438846f0c21 0x159c63982df067a 0x158a168c17d128a 0x2a8a171c17d05b2)) (q (w 0x18442d7810f0542 0xb7c2b384b10922 0x174410489c48543 0xc562b386110b5e) (w 0x77630d8a9f03b9 0x8643d482530f4d 0xdec0ee87b3021a 0x82442c41dd8732))))) (q (q (q (q (w 0xcdc0ee805e866f 0x16842d78315011a 0xae4308870315b6 0x17e16f8567003a) (w 0x77602f82b514d9 0x1ecc15ac4b514f1 0x1f6c000872905ee 0x139c28a86a50fba)) (q (w 0x124c23d84d707be 0xe6419b808d06f6 0xa8400e856703ba 0x22040da41dd80be) (w 0x117c3d984c508fe 0x12540ee842d156e 0x74150805f08f6 0x21c42f182d080bf))) (q (q (w 0x29ea0dac05f05be 0x178c26c8a6d1502 0x159c02f82df10e2 0x974535896a83bb) (w 0x1e7c0698219003a 0xaf43cf42a1884e 0x168400e82e307b6 0xb7c0ee861100be)) (q (w 0xa843d942b98ace 0x21c430d82e30572 0x5f42dc83f7036a 0xb7c0ee861100be) (w 0x17e02f89630ace 0x6dc30d8d67084d 0x4820dac61b151e 0x6d41f280b1036e)))) (q (q (q (w 0x4860768a6b0e6a 0x484216850d0f69 0xb942c685890732 0x94414b801d0ace) (w 0x1ed2090c17d02f2 0x1fec40d887508ca 0x1bca0dac69d085a 0xf9405889a5185e)) (q (w 0x6d453580b507ea 0x4840f486110d3a 0x5bc0b680ed047e 0x186c00e805f0ace) (w 0x9440be82970bc6 0x1e8c0a540b182f2 0x352423f41218f5a 0x10d4205804a836b))) (q (q (w 0x1ed40908935036a 0x130c26386790d76 0x1432090c7b3003a 0x9943c441b5885a) (w 0xe640dbc515090e 0x2c43d982090b1a 0x17c2b3816f0f6a 0xaac3af40b1803a)) (q (w 0x2a433d826083bb 0xeec3d881dd01ba 0x1aec10482e50b1a 0x131c09086791102) (w 0x159c3d984c3098a 0x13642f2801d00be 0x9440588a970bc6 0x19e449a879e8243)))))) (w 0xeec01d0986 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,481929145895927870),(1,117661637206151),(6,1892535),(7,123624987840968476690931730),(11,103375185313602399407554632),(12,9335174030109829619916),(13,76473782548158868056817844),(14,63),(15,516155),(16,1126032410611769517),(17,1139543212648005808),(18,8892371099301103386793),(19,8670811972446337482890),(22,1135034114120269879),(23,129208052793483),(25,4612100394677042561053),(28,927794855726792721),(29,3793263735438554786575352534868118),(31,190221686333466),(34,16846266539),(35,563008782595235866),(36,8486502190685306970251),(37,104581233990618070041378875),(38,121509860958351),(39,13208413754460539248678),(42,122056328003723),(43,129207784399021),(44,139103993340111),(45,131953543487632),(47,1139543208487002167),(49,1139547609687875765),(50,138004615774379),(51,328069091987626677916016112658617287688331),(53,999913480378302603),(54,128658296438834),(55,1058472920991850669),(56,9224457533571145769130),(58,13893034119),(60,123708951314577),(63,113812004192395),(66,432),(67,1585399025263312984),(69,190221350682650),(70,1139547611097399374),(72,1630431723405295658),(73,114860719424504831897591867),(74,1139533316036698293),(75,279255616248537126),(77,7674777876552794341512),(78,132503500677289),(82,1053956124741918855),(84,188022327394326),(86,75264524642109967228846253),(87,5132066189152294008878099034480790),(88,76473819473175507845193783),(90,118761685827734),(92,13356005721448725143631),(94,9335178522162705440877),(96,616567892525618061064776859854),(97,75264524642109967430238414),(98,65289853396423623583121544),(99,9335174029561080242357),(100,563016478036033565),(101,8486502173637977514081),(102,74962256293718162516066470),(103,1751915099662180358),(104,4340960596166344098156036932944019),(107,1121528812057993369),(108,777520042915763108760445706290),(109,129204227285134),(115,22838650642995591944871228395409374713283916161166),(116,122056126701703),(119,102266863558791),(120,1932092074401251350),(121,9261387039519393898649),(122,856682315578756629689402540038),(123,1761467),(124,8191327264458348617875),(129,963870386017198219),(131,63777177845810),(132,9150666051479267508390),(133,1826894),(134,63777513390130),(135,132506252378321),(136,9335092957070199742603),(137,1558374127756337234),(138,100065759387671),(140,119310904410265),(141,12416393279),(142,9335151509363047932092),(143,1630429522770616362),(144,626473529124253782809158443063),(146,213311766110280),(147,69521425955103986492752072),(151,8634121188617576128718),(155,74962256289212361784475745),(156,486447588930207786),(159,1035941726299537547),(160,193522435891288),(161,1053968768856653883),(162,103916399558813),(163,1085470326815826055),(165,8264979100320383090746),(166,136904768463029),(167,623989790068512244248981635227),(168,9187523502580377649304),(169,72543814246066556087287866),(170,9224493565668645888173),(171,1085496714893525134),(173,481939041164967978),(185,414378998635126813),(187,222104838832168),(195,88860217178770492046499846),(198,136901479964807),(199,1126022514939994293),(203,121509860958346),(205,8265141229911398350998),(206,1612345298024603689),(207,136901614297260),(208,69521425950597084236365958),(209,1053956124741779594),(210,1121528813870227632),(211,1139513522277220520),(212,9298240005711164063804),(213,127008023109782),(214,15637749902),(217,1121528813870252208),(218,119303521828926),(219,74961665660066904733777982),(223,76472860098354193490092094),(227,10469466139),(232,129205234262155),(234,626472622134709627167821996204),(235,53331683164189),(236,3383358),(237,15906218150),(238,102258339930134),(239,127007485935751),(240,136354542829625),(241,75264524651096823370743981),(242,828762948294213779),(246,76473782584190414391574709),(248,76171514199766513923932331),(249,1117024664487215239),(250,2809918),(252,1843224),(258,504431748856512552),(261,15503532177),(264,8892398123648451748006),(265,1053955568341336090),(271,9335169526511208890573),(273,1085491219147604110),(275,614091105900306089425726202024),(276,16980467927),(277,102266863689881),(278,1080987065535627326),(280,9298244509318174744777),(281,1540367976859639830),(282,1053944579198648486),(294,1837521980254511180),(297,3948067150369588371518),(298,999917324843294791),(300,1121498023584923801),(302,279253966913945622),(303,1035927981665894568),(307,136901480046743),(311,136901547188390),(320,5030592233854947186593251923050534),(321,132506923147430),(322,4427475311459307946008),(332,136351858475160),(333,5030609578316264205775183522627726),(334,48384350601238),(337,396364600662540310),(338,1414163272303001642),(339,1414163272303001626),(340,8264979100319846219834),(342,56524034332003751718690958),(343,69823657405504043890573454),(346,118761685942470),(349,1121528814004461749),(352,76171182131347190804234413),(353,103915929870504),(359,9298276029012973977660),(365,12081045649),(369,1139547061005803693),(370,9335169526511208628397),(372,824258249557745814),(373,32439284351002),(374,220457719136328),(384,235303877877822),(385,8892389116448391938217),(386,827042477460455760500823244872),(387,1544767111539646486),(388,9335174030111171772494),(389,9187564046524177907889),(390,50583373856794),(392,1126029114627186827),(393,1121528812863619241),(395,75566054927062595078873230),(396,616566985868110803944730919085),(397,129205167005838),(399,139100771729565),(400,70730646958593210692648998),(403,891425031574052344718489354278),(404,111834272426525270594928690),(406,1053968771675086944),(408,68725986951230),(409,3506238),(410,968388282986971275),(411,1121528814205984941),(412,14363025559),(413,29319735037954828017942534),(418,1117015867252736089),(421,1540287703248658454),(423,8486511163792654278743),(427,428),(430,594278926599015239825683587153),(431,1139543212648358057),(432,1630361895557537869),(433,1630361895557636173),(434,1080987069696835665),(435,1053968768856514614),(438,128658296061990),(440,8670974128423618134189),(441,69823804974949733995307181),(443,75264524642103368145567896),(444,129206509297815),(446,1504246261309063238),(448,7896134268847835824178),(449,193520556769360),(450,1504245711217672206),(452,999912927132786827),(453,75264524642109966758838415),(454,126458401448087),(455,193520556802136),(456,8670902070828909019303),(461,193520556695629),(462,136905372598441),(463,436896997912944662),(464,1666460520424325170),(470,76171182131349389760389259),(471,1053901693009911870),(473,1693419988130267192),(474,16980385979),(475,1657386792527921232),(476,116562259992721),(478,6752305562130052169866),(479,1139513522277163178),(480,1585333595798208599),(481,132506722107537),(482,1139544862318485692),(483,132506654941329),(484,193520556802128),(485,129207784521915),(486,100617461899411),(489,826976288808729852949821980689),(491,16174653579),(492,9261387053816064991401),(494,4464634536726975143992),(495,9335137998015014084814),(496,9150621010532305518689),(500,108208048433037489553850406),(501,8634112172072002207878),(509,1085495068377948360),(511,4612231007314788417596),(512,137451504304267),(514,1116992773346967574),(515,1126032413766041773),(516,4464621029226359275576),(520,508960090113040446),(522,1540278906820018198),(523,977399330801049742),(524,12987345581541029437498),(525,72543814020832698045022236),(526,34155954825249060804501518),(529,14021083914124124987451),(530,1053968771004874790),(536,9335178522162168692904),(540,76171182131347190804234410),(543,1837521980254421017),(545,1711436585662906428),(548,623994323983093682368382746666),(550,119311441690777),(551,1135020362305347662),(553,74962293209728157436477639),(555,127005875372202),(558,9224430507025579278504),(559,136903761952921),(561,132502963167313),(562,7600761199081552543806),(563,8670866033784076222602),(564,1657386792259289136),(565,11409670183),(566,131955220553809),(569,190221686292554),(570,563016477834666013),(571,842273747176202390),(572,190221015138330),(575,53332488683582),(578,1053968770534916266),(579,544988887064903742),(582,74960116115565708455936060),(583,1053968771003834382),(587,1058467972115906699),(589,9150670557824788332686),(590,436897547668668433),(591,13893189830),(592,116010826260627),(593,871585959134056323021737304151),(594,4169401060405654708286),(596,1558304301116940314),(597,9187537022178104402101),(599,1121496924475826326),(601,1040450275608486038),(606,1040433231030558870),(607,4464503913093844582425),(608,127005942538393),(609,3539006),(610,3440702),(611,3407934),(613,8634076139426088837262),(618,129205167079578),(624,4746653366775841281560113031790726),(627,3473470),(633,1040434330541932691),(638,1058472918575620231),(639,481935743167094846),(640,14430101639),(641,14021083914122044071965),(642,463919145969901630),(644,3383355),(646,53332220182590),(648,481941789675601958),(649,63778251751486),(650,53332488618046),(651,32989308665882),(655,53331683139613),(656,7707625169460437423097580949741640),(658,32989308600346),(659,32989308706842),(660,436897547869970461),(665,106394770402106484475428961),(666,544992735422562360),(668,436899747296067658),(679,1116992771535577142),(682,1558374127755739162),(688,139103993348269),(692,9187564032779745624237),(725,999901931882307726),(731,1080977166776803345),(733,138554908500148),(738,15235530939),(739,1040455771220271273),(761,128655344214185),(763,1585335795895246865),(777,15771943051),(789,213856219643910),(790,69521425946094037854437510),(791,8670987650768647307402),(792,213308745809960),(793,222652312666118),(795,224853617901608),(799,837764649587949706),(800,3547451),(801,999913480378474635),(804,216057524879400),(805,3350807),(810,220455571390504),(811,179775788908616),(813,3187015),(815,3350823),(816,9150548930945954291766),(822,8892339543313493459086),(825,3449143),(828,3547447),(831,3416379),(844,224306009833544),(845,67103279131938002254094475),(846,123160135016604),(850,3481935),(851,3514703),(857,3514711),(861,3416411),(864,3514715),(870,113811803005066),(871,68725987016766),(873,1126002723327918234),(877,3416427),(894,1080961228892078233),(898,3383667),(904,8302003220902328230038),(911,1121530463808970936),(912,3449191),(913,127006076756103),(919,563016480049315900),(928,1414199006430904349),(940,9298239938639344369726),(948,1135035757279961163),(953,7896134288640320413774),(965,138553498763357),(969,13872496542763753201720),(1024,9150621011627119288416),(1025,113811735658643),(1026,950361788238839958),(1028,3449209),(1030,13960339654),(1031,911193692718559914615343013959),(1034,126458200178759),(1038,1126029664987136075),(1039,563016479780880440),(1042,1666390692912095282),(1044,3481959),(1052,15705358435),(1056,129205166981262),(1058,1585329197751664657),(1060,118209782169742),(1066,1139548161054187691),(1067,1139543212648366288),(1068,1121528814205984944),(1069,127558852821175),(1074,9799065734),(1076,3514721),(1080,9335178537559492362413),(1081,3099395317540793450536),(1083,139103322218696),(1088,3449175),(1091,100616522317962),(1092,127005875388566),(1094,9150593984536427307062),(1099,13892976810),(1100,213310893555784),(1102,16980361403),(1105,122058341269643),(1107,102814740201606),(1108,12550627462),(1110,13892796566),(1112,1414163272303042586),(1116,833266548525547670),(1123,9298280537558256320614),(1124,8486470663288824971398),(1127,132503433453707),(1132,85770296074299),(1134,127005875323022),(1137,13208413754460270542886),(1140,11812520075),(1141,102816149545099),(1146,102816686727315),(1153,124806852067470),(1157,3449203),(1159,8634076139426088599690),(1160,136351858475181),(1162,102265051635847),(1163,6936818044360979538062),(1164,3039543),(1165,76473782561672416254722225),(1166,118207634555014),(1169,8523413693231168536710),(1171,1918659564040838266886),(1173,1126029114626760843),(1174,3416435),(1177,1053944578527314058),(1178,1396148323836420118),(1181,1126029114626662539),(1182,1139543212648317098),(1184,129205167063182),(1185,1139543212648267957),(1187,1139548159443697781),(1188,3481963),(1190,15906218126),(1191,12684992654),(1192,11409891470),(1196,1053944578527420558),(1197,8892339564757392785560),(1201,1139547061341700269),(1202,1085491220020134095),(1207,9335174025159879524520),(1211,127008760971335),(1212,69521425950599287017750662),(1217,9298244509318241714380),(1222,70730646913613842355404934),(1223,138553498738781),(1225,123155503587415),(1227,1135044010866049236),(1229,1024093),(1230,9187559531376322674827),(1236,977398780709625990),(1242,563003285238792254),(1243,3099408829990284967942),(1244,9187491980683735875734),(1246,916185040805901156987932467227),(1247,122607760990262),(1248,13356005721448725102666),(1257,9335178530411660304589),(1272,1121520017039089872),(1276,13208413754460270772294),(1281,6899911046515666509959),(1282,8560329705974331457736),(1283,127008761307271),(1285,1121530463808970968),(1287,103375480398456633684475911),(1292,100949475365906288218857546),(1293,1040450275608510671),(1295,138548733550685),(1296,100953275899619970961244239),(1297,1187864),(1298,13960339658),(1299,12282159242),(1300,76473708761179823164465352),(1305,12322888955985366491143),(1308,15235211431),(1309,9224218816401475289258),(1312,1666385744035799095),(1317,114912791191690),(1318,12618009843415447429145),(1319,96768433021074),(1320,26297235985448174767718406),(1323,75264524642109967228846280),(1324,579425459516229991292528443406),(1328,123709823844560),(1336,1139544861982556347),(1342,15772401851),(1343,1121523315976626377),(1347,1504261104783187982),(1348,1504253408134668358),(1350,127008761258150),(1353,1126002723394896011),(1355,136351656902713),(1365,837770147146154130),(1368,136905572950073),(1371,136903762043084),(1372,1121523315976560841),(1375,1135044011470029001),(1377,101716906614956),(1378,136901614207129),(1380,1121528814205788361),(1381,138555176919241),(1385,1585329197751697487),(1386,842273746773524627),(1388,138554908508349),(1390,16980467934),(1396,118761685926086),(1399,968375087236817043),(1400,1585329197751664719),(1403,1121530462130856089),(1407,127005405356167),(1408,1121515068766748853),(1409,76473745650164371560169672),(1410,72544146395566073649102998),(1418,13208413748962376736809),(1419,136904701427881),(1422,9298244509318241714379),(1424,1751928294405693446),(1426,1053960524197863574),(1429,9150666051479267893455),(1430,13355924648406880313355),(1434,9150666051479267909830),(1437,1121523315305160857),(1440,188022394642454),(1441,188022394642502),(1443,1253404),(1444,128656753606794),(1445,414378999440523286),(1449,576949579732933302138698842246),(1458,1135044010865787060),(1460,837770698043064486),(1468,132502762373262),(1470,1035927981263011974),(1473,132502292406414),(1474,127558852821161),(1475,8892389111500186714283),(1477,1139513522210095258),(1480,101167351873674),(1482,127005405561001),(1483,1126003273486385299),(1487,1126002722790916238),(1489,1117025214578606253),(1491,1135011021960126620),(1495,127005942538390),(1497,100616656593046),(1499,102266863534215),(1500,1396148323836420134),(1502,1040455773166624934),(1504,76473782561663618685304988),(1507,102266863755433),(1508,6899834467178045816895),(1510,16443482301),(1511,69521425950599287017750671),(1513,100949475365906288218857486),(1515,999899732926120074),(1518,8892366589103936454790),(1525,1035947225669755014),(1528,1126029114627170474),(1529,1558298802887548957),(1532,1126032413766205613),(1534,56826413423925238221193367),(1535,102815814008966),(1540,9335178537559156818100),(1542,102816418193576),(1543,1196175),(1551,12483739711),(1554,1008891537675518010),(1560,1139543209359646889),(1561,1035929631336038570),(1564,851283145991192733),(1567,1612347497450889254),(1570,1058470171071963274),(1572,3210107311030276784134),(1573,999901932754788494),(1574,76473782561672416254722220),(1576,123160268374094),(1577,127008761053319),(1578,9187564043223428407462),(1581,16174629009),(1582,9187577558973266985127),(1583,623997044287575754777094971572),(1586,130304208887976),(1587,1139548160517415093),(1590,136904701657257),(1594,130307631538349),(1595,1396207697665654839),(1600,1121528813870252205),(1601,102266930913449),(1602,203426093522994),(1604,129204428587147),(1606,1080981022584717456),(1607,1126029114626932875),(1608,56221839838157080735432850),(1614,12550799499),(1618,8560298174177856389209),(1619,136903627759817),(1621,9298086833846011830353),(1624,15235129515),(1625,837770698042949779),(1626,842274297670189194),(1632,1711436585998180381),(1633,113811266027659),(1634,8523413693231168536719),(1635,113811735838855),(1637,132503232192680),(1645,112443752373287389384572978),(1647,16912425077),(1652,1126029113016328365),(1659,1666400589724704818),(1660,138544975380542),(1661,1135011022027235484),(1662,1135043453593067613),(1666,3288653839),(1668,1121528813870096557),(1669,113810863341703),(1676,128105185640590),(1679,102815948218510),(1680,100616656527502),(1681,231453103939606),(1690,1826902),(1692,1121528813870317752),(1694,139100906021032),(1695,134702188298408),(1698,127008761127081),(1700,10469777501),(1701,9335174030110903369933),(1702,98967926169768),(1713,9150666051479267631272),(1717,7896044216647773003834),(1718,7895909108658951888924),(1723,842273747645841542),(1724,584378731421104036603173093553),(1725,9150666047630171045977),(1726,9150593984536695742522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457753 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60427b82f70001 0x133417b80b4847f 0x8fc5dc82a90002 0x2a5c26c81dd01a6) (w 0x74261867904a2 0xeec4ad41dd8732 0xb942c681dd0f62 0x179402f85670412)) (q (w 0x1ee409080b10bc6 0x178c3dc40b18bc6 0x139c4a4811e8243 0x47208fc01d06f6) (w 0x6e408f808d0ba2 0xcdc0bc825f03c6 0x163409082510162 0x2c610485670b12))) (q (q (w 0x2c43cf82d90041 0x182c2d081428043 0x149c0dc82c9127a 0x159c128812905d6) (w 0x1dec01084d70162 0xcdc438402180be 0x71c458411d8ace 0x2c402f811d0592)) (q (w 0x7426186410042 0x2c62b3833680bf 0x2c4171805f0f3d 0x3222010c5670042) (w 0x144a02fc00b181e 0x16b2058c3d507e2 0x4ac2ce85170472 0x83c0d2411d843a)))) (q (q (q (w 0x86418f87a0823f 0xfcc1f14121842e 0x1e54294877683bb 0xd7423f41e3937e) (w 0xf6c27f421d8a2a 0x1d8c24181728473 0x1de211fc75f0ed6 0x1eac1d181d702ce)) (q (w 0x12dc3d0817f0042 0x75e3c684b10f4a 0xa4c1b284870f59 0x46c3d28c310416) (w 0x1ea41e287aa84bf 0x35f423d84ff094a 0xa441218095048e 0x1eaa132c11b0f4a))) (q (q (w 0x35f426c82830822 0x5fc147819306e6 0x1e8412f826503ae 0x1ecc1ed87a5096e) (w 0x75e08d84b1096a 0x207a12fc3a30661 0x962132c7ad1afa 0x1eac20382650606)) (q (w 0x120427f87a904be 0xf6c08d81d70f5e 0x186c3d087a50ec6 0x1ecc13b84b1096e) (w 0x10d440f41d7896a 0x9663da801f0f7a 0x97e13b84b10522 0x248c0bf806f09b1))))) (q (q (q (q (w 0x12d4391828b0326 0x12c412c406f896e 0x14fc1a089b484b3 0x7141ed801f03b6) (w 0x246452042658c36 0x9940c0878f1772 0x714203843909a2 0x1ecc25b861b02fe)) (q (w 0x7c27f87b9096a 0x99625a87b307b6 0x1344520890b0989 0x5fc0e284070872) (w 0xa4c13287dd0f2a 0x186c12f806f04b2 0x13fc2588277096e 0x12d43d983db003e))) (q (q (w 0x4ac07080f484b3 0x974219842f0d76 0x7c25284c7061a 0x11ca07ac21907b6) (w 0x3842d28b4314a2 0x41c44086bb0256 0x1314263830d04ba 0x10d410c83db003e)) (q (w 0xc0c0bf82910fee 0x186c07a87f5080e 0x7c27f87f104ee 0xa1c037412b87b6) (w 0x1e74240825880df 0x97e03784b10f2a 0x966258898f04b1 0x12d425b8a1f0255)))) (q (q (q (w 0x97c12c84b10fc6 0x1df2095c4b50f66 0xf6c10c803302ce 0x1f0c3c887cd089e) (w 0x12c425b806f0256 0x75c3b284b50f66 0x8c09781b28067 0x32c4662406f8a0e)) (q (w 0x1dda095c1ff03f6 0x2ee44df879517e6 0x1aec0b3812b0302 0x5fc26284c70ce6) (w 0x12c400f84b5096e 0x2ee45698794825f 0x7643dd86730d8e 0x96600f84b1098a))) (q (q (w 0x13c40268ce909b1 0x11ec12c81810402 0x7ac305860f0ba6 0xa3c0978d4d096e) (w 0xb24149829104ee 0xa4c148817f0c36 0x1ed407a87ba809b 0x7a4307847b0f1e)) (q (w 0x12c430d86fd03d6 0x1e3c10c80d881eb 0x131426386730cfe 0x1ecc13b804d01ea) (w 0xa4c147801f096a 0x1bc684817e809b 0xa44149804d1996 0x75c25b84b50eca)))))) (q (q (q (q (q (w 0x59c34e404d8066 0xf142c084d9140a 0x90c04a824718ce 0x12d430d820902fe) (w 0x1be0d784b1096e 0x302206cc16d00b5 0xa5c0bf8c7503d2 0x186c0d7806f01b2)) (q (w 0x64c095817e80df 0x14ac60440d98516 0xa5c6a28b950be6 0xb8207ac61b01b2) (w 0x3d406c891102ce 0x33206cc4b7096a 0xf8a07ac1fb0a56 0x1464502412f87ea))) (q (q (w 0x4c40fe869d0a56 0x12dc25a80bf02c6 0x65402f80e50962 0x12d430d8c4d01ea) (w 0x17e0be817b096e 0x1ecc07ac2390f71 0x8c23d801f096a 0x319c122812f00be)) (q (w 0x90c04a82470476 0x12d430d806f01b2 0xcc0eb804d0eca 0x136200fc4b70f62) (w 0x35145ca8023839a 0x186c0c74033835e 0x222415b88dc809b 0x7f467d8a3a80bf)))) (q (q (q (w 0x17c0d3806f981a 0x186c09a816102c6 0x1f7202fc04d0066 0xd941ed84ff0a2a) (w 0x19dc434808681b3 0x265c216878f04b6 0xdc4274835905e6 0x5540c080d9188a)) (q (w 0x2e9c17380770256 0x12dc69e878b00de 0x85c162811b04ee 0x1340198297058e) (w 0x17c30d84b11526 0xcc61c84b50f66 0x186c02f82c5009a 0x1bc161845680df))) (q (q (w 0x134019861b058a 0xcc0268c0d00be 0x72452580708067 0x2b468484d903a2) (w 0x12dc25a861b1902 0x42c0198764809b 0x143c0bf401f803e 0x17e00e81d88067)) (q (w 0x1c61c7806f8d8e 0x32ac46383c30fe9 0x82c1b240ad8732 0x177c22f8d4b02fe) (w 0xcc1cc84b1096e 0x2bc41c180ad00c6 0x11ec240805f0d8e 0xce25b84db00e2))))) (q (q (q (q (w 0xefc00e84110eb1 0x130401981c1009a 0x12ac181817e8067 0x34e428380c309b2) (w 0x13625b84b5009a 0xce25880330f69 0x85c6a4831f0f7d 0x18e1988515020e)) (q (w 0x18a056c5b1034d 0x12dc1b283db0b42 0x7425a87b30962 0x10b42ee816d0f6a) (w 0xce258804d0066 0x26a426c80830635 0x12d459d8b1718da 0x2b43e64063896e))) (q (q (w 0x2b62db801d0662 0x16dc05681b50bb9 0x5b43a840ad803a 0xcc3e18063015a) (w 0x12c426084b7009a 0xc0c26c80248067 0x34fc0ac8b8a809b 0x100c5e0406382fa)) (q (w 0x1834258831f049e 0x2a4a056c2d50c36 0x1e2c07a40c3827a 0x7425a87b302ce) (w 0x314a07ac10b0962 0x89400581950422 0xb540318a71015a 0x186c26080c301ea)))) (q (q (q (w 0x136425a84b7009a 0x2b60af8b7880c7 0x134031817f0382 0x2102031c4b5096e) (w 0x58c09d800b032a 0x101c0e6817f0da6 0x12dc25a804d00c6 0x13630d84c10186)) (q (w 0x7cc0ca884109b1 0x57c42040638106 0x5fc0af8b9e81eb 0x4ec36980f50316) (w 0x3d630d81cd0016 0x5fc3c582d5122d 0x2e7c0b68bc901b2 0x4ec072815f02ce))) (q (q (w 0x1364066818b0016 0x42c026806301ea 0x12d43d984b70066 0x186c25884c10186) (w 0x1e82019c01f0eca 0x7640b986c70832 0x307c25b877b0906 0xcc3d9801f0982)) (q (w 0x1ed40b384b5020a 0x307c0a5401f8962 0x20c0ca82008067 0x18e29487b4809b) (w 0x307c031841b0ef9 0x35b4241821c80c7 0xf6c60f80630f6a 0x35ac0a940638f66))))))) (q (q (q (q (q (q (w 0x18e60f80630f4a 0x1432066c7730f85 0x195c00b40d9803a 0xe941d583a908fa) (w 0xd5c286847f0d66 0x1d1c526874a81eb 0xf6c1ab80f50d66 0x3d626d87b5001a)) (q (w 0x12d425889930f65 0x3d208dc01f0217 0x1ecc08d84b1003e 0x2a07ac01d096a) (w 0x7cc005411b89fa 0x245c08d84d903da 0xb6c30d80c305aa 0x46e07a820f00ee))) (q (q (w 0x12dc25a816900c5 0x83c00f811b0962 0x5a407a411b81ea 0x1e2c10e87b48257) (w 0x12dc107811b0256 0x12d407a801f0962 0x874224411b803a 0x245c005412b8f16)) (q (w 0x25040bf812b05aa 0x12d403188eb1a3e 0x7f40dc84b1096e 0x25c019406380ee) (w 0x54204bc345152e 0x15bc632809507f6 0xddc283831901ce 0x186c08f81b310b2)))) (q (q (q (w 0xca04ac3c703fa 0x6041a2809703c6 0x5a4258807703fe 0x7c07a801d0236) (w 0x12343df4033896a 0x245c5c582c90f16 0x13e4140800b044a 0x5fc26c8159140a)) (q (w 0xcc4758d1f1282 0x5a403183c7012a 0x46c57f81ff0302 0x7c25b84b1003a) (w 0x82c03b84b50f66 0x293200fc15d01ea 0x33f43f0403387b6 0x7e006801e80c7))) (q (q (w 0x7c30e4095913a 0x39e026800a812f 0x4ec5cb81f7062d 0xbdc0fa80a881eb) (w 0x1e2c5a5411b9692 0x5a404c8a250682 0x1ef208fc21502e2 0x594069811f0a0e)) (q (w 0x2c0d882f70276 0x1fc0ff84f109ee 0x13645038089003e 0x54421682a2823f) (w 0x3c4199412b8316 0x594069812a81e3 0x22400f813b0b56 0x4ae27582f7003a))))) (q (q (q (q (w 0x40c08c81170bbd 0x4ac00588a3027a 0x281c00f84eb0f7a 0x16a08bc11f09b2) (w 0x203464e85850132 0x45c2778d19121e 0x29f4044801f09b2 0x13cc5ff4117803e)) (q (w 0xc46e807f144e 0x46a001c0890326 0x2401380d3003a 0x22400f813b02ca) (w 0x8c50340278f66 0x13ac4c1402383be 0x19c14d8353070e 0x5b40b384d9042a))) (q (q (w 0x4f44a881030bce 0x1fc64e88a30186 0x9c011800b17fe 0x22400f81170b7a) (w 0x592001c0030f66 0x248a011c01f114e 0x20c001801f0b8a 0x8940054027812a)) (q (w 0x1f404188a7057e 0x34c14e406783ee 0x10b40ee800b017e 0x9243d988a70bba) (w 0x90c125823d003a 0x1efc064877a817f 0x7405f87bd0193 0x5fc03382c9028a)))) (q (q (q (w 0x20c03e80270316 0x16ac0054027812a 0xb240644067952e 0x2fe16987bd003a) (w 0x4ec09e82b301cd 0x1364012822c822f 0x59c0bf83450636 0x2fc173816b02d2)) (q (w 0x1ef2012c01d0006 0x3d407340bf8352 0x179c0e6884103a2 0xecc130879a81eb) (w 0x13e426288090ce6 0x16842da82f1140a 0x8940558299049e 0x19c069800b0b56))) (q (q (w 0x3d426c801d0046 0x8e0ca8181003e 0x1b1c13184a30f29 0x85c26281d90ce6) (w 0x34c0b3816f02da 0x228c09e8103057e 0x1ecc0c080230396 0x2a2011c01f003a)) (q (w 0x1ecc262888112ee 0x7c07a84d9003a 0x594091821280cf 0x2a406980668153) (w 0x7c07a801d0f66 0x6b45c240238046 0x3d426c802302fe 0x2540138003004a)))))) (q (q (q (q (q (w 0x266c27f4023803e 0x1ec43df87b907b6 0xe001801d0f66 0x3d40bf81170da5) (w 0x7c2f381cd0636 0xe01380950006 0xfa012c8d90f7d 0x4045db40278912)) (q (w 0x96012879e807f 0x17a2033c4cb0401 0x13645be861d0222 0x2c24f849700a6) (w 0x2dc07e80f70842 0x2dc1f38089096e 0x2ae07f83388153 0x2a205bcbc70429))) (q (q (w 0x12c3d640a98156 0x2ae0dc85248097 0x5f41448a0304dd 0x286c05484b281eb) (w 0x12ba07ec4510153 0x6340bf41019a7e 0x180c26740f581ea 0x168455841038962)) (q (w 0x41e083825d053a 0x146c00e883902b5 0x45e10987b28223 0x5fa08cc5b305e9) (w 0x73418d8b9f0da6 0x7c28287e68237 0x250a08fc4b70f92 0xa34641412b87be)))) (q (q (q (w 0x41c5908124825f 0x1e5c3f48479150e 0x1aec35282ff081a 0x131c273800104a6) (w 0x10d427f83490976 0x51600e83db0866 0x8642ee85a10219 0x31140e287a7158a)) (q (w 0x1f943f4802f0c5e 0x7c26b84b70eda 0x52e00e84b50f66 0x55623984bb06f9) (w 0x38435d86a5136e 0x3c426384e701be 0x10d4216814b05fa 0xf6c21784370866))) (q (q (w 0x12d43d9801f028a 0x284071414b803a 0x192c08683a51466 0x5b434c85a10e96) (w 0x1b1c562839b0bba 0x139c0ec81c50d4a 0xbf4017862f01e2 0x22343b087970f32)) (q (w 0x7c26b81450296 0x12c425b842d07b6 0x1ecc21784370866 0x1ada050c01d096a) (w 0x111c1c28479019e 0x2843da40cf936e 0x30c62240a18962 0x134c3d087c70187))))) (q (q (q (q (w 0x1f141c085130432 0x186c1ed801f09ae 0x12d43d984b70f22 0x1764071c5a1003a) (w 0x30cc0f4891a828b 0x186c01088550ac2 0xcea0a5c01f09ae 0x30fc1a3821b030a)) (q (w 0x10c22e87c70652 0x113c4da830d0682 0x24b4390814b0f9a 0x174c56284c7098a) (w 0x1e4430d82930522 0x1f0c21a87cb019a 0x1ecc1ed84f90962 0x7c3e284d7096a))) (q (q (w 0x1772021c01d096e 0x1f2c0a2804301c6 0x10b405087c3086a 0x12d43d984b1096e) (w 0x2861a787d08087 0x186c5fc8a390505 0x38e21b8382819b 0x51624582cd07fd)) (q (w 0x4e2061c61b0185 0x4b40208a59017a 0x1fac3c1862b007a 0x186c4da8483024a) (w 0x22c1ed84ff08f6 0xd243538a0f0d82 0xccc3598b4305f2 0xf600e87d10fca)))) (q (q (q (w 0x27c01e840d02a9 0x1b0404586a707b6 0x12c43ed83490666 0xf600e87e50fa2) (w 0xf45a081670141 0x12c43ed84830f06 0xf6c19984ff0d66 0x743f287c50fa2)) (q (w 0x6e095801a807b 0x7428882570829 0x28600e84c6813f 0x96a05ec01d0619) (w 0x74131412b803a 0x4e600e89b4825b 0x12fa0a5c01d0d9d 0x742624155803a))) (q (q (w 0x56e00e84e682b3 0x14120aec01d09fd 0x74288415f803a 0x58e00e851282c3) (w 0x1cba0b9c01d0a29 0x74204417b803a 0x63600e85348317 0x33e20c7c01d0821)) (q (w 0x741804195803a 0x6a600e8252834f 0x10720d6c01d0641 0x7423241b1803a) (w 0x6d600e82128367 0xe020e2c01d075d 0x740df41c9803a 0x43600e810c837f)))))))) (q (q (q (q (q (q (q (w 0x20e8c01d0939 0x742434001803a 0x32600e80c883af 0xe20dbc01d036d) (w 0x740784039803a 0x76600e829c81e3 0xcc20a9c01d02a5 0x7411f41dd803a)) (q (w 0x2fe00e80be83bf 0x41a058c01d0161 0x7408b4107803a 0x7600e811e822f) (w 0x46a08fc4ad1371 0x12dc035411b8bce 0x78e233811a80d7 0xb200dc5e30035))) (q (q (w 0x3dc011402d84a2 0x6660bc81988047 0x7a63cf85270f1d 0x238a0f5c6a706ad) (w 0x240a0c5c18b04aa 0x2060e783110102 0x7f20f6c19318a9 0x24ec29d842d0616)) (q (w 0x73c04087cd02be 0x7b426b87eb0c36 0x2e4404e80cd02fe 0x27406687d903ca) (w 0x206066819f096a 0xdf41a083cb0ed1 0x136c1d284d703d6 0x47204ec7d905fa)))) (q (q (q (w 0x102c00782ed0e26 0x9344858433085e 0xd0c0ac81d701b2 0x2743d781eb06fa) (w 0x2763ec82fd074a 0x3c45198c4906f9 0xbf404e839f03d6 0x93204ec3a50fb2)) (q (w 0x37c206800f1512 0x1ce0398b82801f 0x3360ff8ac31921 0x20c42080071555) (w 0x2cb208ec0fb0322 0x104153419f869a 0x2243a84041854a 0x66449941eb80ee))) (q (q (w 0x13742cd419983a6 0x69455b8a0a83db 0x7d630d8c8e83e7 0xb02105c4bd175d) (w 0x22e413942118ac2 0x5ee240817a8427 0x7fc10081af1a99 0x86e21680a8835f)) (q (w 0x12d421484170855 0x181422187f0843b 0x896164847b0b42 0x8b606c84630319) (w 0x46008801302c1 0x1f0c009c15f0fb5 0x12dc40a8b428473 0x34d400f83570d66))))) (q (q (q (q (w 0x1e5a085c10b096a 0x2d0211dc79102be 0x196c092423d860e 0x1acc5a18323002e) (w 0x5e1ab807101b2 0x8ec0ac80dd1a45 0x8fe2e38d62824b 0x177455f811902fd)) (q (w 0x2b1418480d708be 0x1bc25140d78216 0x1ecc085816d02ce 0x135c00d87b5096a) (w 0x73c5f8406f803e 0x186c5fc80d70016 0x4640a580128233 0x7941208af7085a))) (q (q (w 0x204641827102fe 0x2fe414780ef01d6 0x12d43d9861b0216 0x1eda009c4d70036) (w 0x20625a87b302be 0xf6c2ad881d0a71 0x186c04080d7089e 0x12d43d984d70036)) (q (w 0x2fe400980430472 0x1ecc30d801f09ae 0x11da009c06f096a 0x42c061806f81d6) (w 0x186c5fc80130103 0x7d2009c01f09ae 0x42c0758bb30dfa 0x2ecc0bf83cd0016)))) (q (q (q (w 0x844077810b01d6 0x30e085801f09ae 0x72423d8947089d 0x12d430d8af100e2) (w 0xb2411c805f0d8e 0x18bc10c81b9054a 0xbc0a9823b003a 0x28433f80c30086)) (q (w 0x1ecc00f801309ae 0x15c0404013896a 0x4e00f84d70026 0x4a00ec22b0215) (w 0x85c4124013896e 0x10d40bf87ef05d2 0x42c00e84b50f66 0x5fc21882e880af))) (q (q (w 0x1c40af847b089e 0x2bda040c10b0c36 0x20421680570202 0x284496801d0f66) (w 0x15e08584b501d6 0x2065d181e70159 0x43417e85a107d1 0x2da410b81810652)) (q (w 0x5f4040828f095e 0x1ecc01e80eb00ae 0x1c84050892d0216 0x7c00984b502b2) (w 0x5fc0758212815b 0x76c2c440c38216 0x13e40c080c30412 0xcb417e84df02c2)))))) (q (q (q (q (q (w 0x2b43e187dd0fb6 0x4c00f81590e42 0x12dc00e84b50f66 0x1be037810a803b) (w 0x1f4056c28f1969 0x8240fe808101d6 0x1be085806f0382 0x72040c0eb0215)) (q (w 0x113a00ec01f00de 0x6cc0af83290242 0x5b403880a1125a 0x42c01e80430476) (w 0x1be3d98013003e 0x30e25b84b5003a 0x1f0c021c04302bd 0x1f6c25a801d0f66))) (q (q (w 0x7625b801f0186 0x1f2c3f783491431 0x317a061c4351af6 0xa3c2578b69015e) (w 0x1a9c085842d0186 0x12d43d9803d06ae 0x3640b6836481af 0x3ac02b817d01ae)) (q (w 0x15e25a803d0216 0x42c25a80ad0185 0xd940f582ac815b 0x2b406c818f108a) (w 0x11dc0be84011a6a 0xf45d980570f76 0x1b1c085861b01d6 0x741ab86a700be)))) (q (q (q (w 0x12dc00984b5003e 0x15e0408274807b 0x6b4400828f18b9 0x85c2d080570302) (w 0xcb41ed882502c6 0x1f3c3ee87db0fbe 0x284496810b007a 0x4c25a801f003a)) (q (w 0x12dc25a806f0027 0x12d402187b2803b 0x4c00e801f0fb6 0x4e258801d18a2) (w 0x130200ec1af175d 0xf043e5401f851e 0x82c00e403d95a6 0x4c56e401d8326))) (q (q (w 0x15e10d87b28087 0xf61e0803d0fe5 0x1be46e80531265 0x2061b4880f1511) (w 0x2b60c98cb30015 0x6a061c01307c1 0xfc06540d789ae 0x9dc0c540cb8026)) (q (w 0x68440284a10302 0x366009803f12f2 0x19a077c5e313a5 0x110429040678026) (w 0x12040ee814b087a 0x148a080c05f0e5a 0x50a085c1bb0a9a 0xf042e087b30196))))) (q (q (q (q (w 0x17c363879f00e2 0x156422988568197 0x4660ee87ae821b 0x5fa090c28915dd) (w 0x109a06dc0db1a42 0x6940f98ab70b76 0x4c30e41538026 0x69622a8abe8317)) (q (w 0x4c054844b055d 0x1c41e08056835b 0x40202bc35710d2 0x10d40a241018b46) (w 0x5040c787f4828b 0xf42278063086a 0x18e00980c0807b 0x3063e5844f0781))) (q (q (w 0x1dd20a0c3d100c5 0x4c1c940338066 0x5960098164835f 0x22720e4c0130d35) (w 0x4c5c341db8026 0x79e0098bce83cb 0x29f20f5c01317ad 0x4c0a741f38026)) (q (w 0x7d60098c4a829f 0x18b20fec01316a5 0x4c6bc420b8026 0x4de00981368423) (w 0x682109c0130759 0x4c32141a18026 0x8ae00988a28437 0x2c120cdc0130335)))) (q (q (q (w 0x4c09342398026 0x3e600980f8824f 0x12211dc0130711 0x4c07440498026) (w 0x89e009822681d3 0x132a120c01309c1 0x4c24b42438026 0x4e0098054848b)) (q (w 0x168c5dc81ed0765 0xf4c3ad40558432 0x91e59a8ae883db 0x2032083c3db020d) (w 0x288c3a7410d821a 0x1efc0ca85f7088a 0x1ed43dd805f0d8e 0x402124c7bd0086))) (q (q (w 0x9242b987bf0a36 0x9263de80430f6a 0x11aa086c3bb0219 0x71c5dc82eb0372) (w 0x14fa125c16b0112 0x65c16481290156 0xedc2a186090c16 0x1d3c12587b1074e)) (q (w 0x16840b581710ef6 0x1c6c37c85e30f26 0x13ec042867900be 0xbc3db87bb03c2) (w 0xbe3cf824904a2 0x924017810d01ad 0x17c38d8054805f 0x56448580850cf2))))))) (q (q (q (q (q (q (w 0x1edc0f087bf0f3e 0x1ef401782510492 0x1560b38764805f 0x2ae6538ab71605) (w 0x35e3bd81690e9d 0x1efc281810d8bee 0x1b1c02187b50f76 0x214320805f0e5a)) (q (w 0x65e3cf83570d82 0x1ed43df846d03b9 0x92e0b584228493 0x65a127c7bf0f3e) (w 0x69c360879f0496 0x1cb402187bf0f76 0x69e042864100be 0xe740a882bb02ad))) (q (q (w 0x10b43bd839902ce 0x1efc0ca850303ba 0x94e12880890086 0x1ed202ac0550ef5) (w 0x1cb40d3879f04a6 0x1b04042864100be 0xc22129c02f06ae 0x1632077c37b01de)) (q (w 0x156c1d883510422 0x1e7c0e385268423 0x3bc12ac16b004a 0xbc0d3825309ae) (w 0x83c0f28c5a805f 0x4641cc83a50e9a 0x135c00d87a50f42 0x35a08cc02f034e)))) (q (q (q (w 0x1efc24085030072 0x190402f872d0f6a 0xe61ab86c1010a 0x135c017801b0232) (w 0x92c3df40d7834e 0x1cb432086c10036 0x1e7c02f808506ae 0x135c06b802f034e)) (q (w 0x140448e81aa805f 0x5a06bc30f048a 0x4663de87b5086a 0x1ecc1bd802f09b6) (w 0x15206bc02f01ae 0x1ec40c7851f088a 0x1ef43da87bb08da 0x35e06b879f00ab))) (q (q (w 0x69e01782290059 0x8643d9815503f1 0x69c06b879f0f7a 0x184c1c88cc281af) (w 0xf72028c051039e 0xb7423d83c50b42 0x8a40bf87b31286 0xf720d3c02106be)) (q (w 0x1efc3d985a30902 0x2a5a0d3c1a7005a 0x1ef412881a702ce 0xb240e382a6834f) (w 0x6ac64283c48357 0x1b4436386410e0a 0x250c21a847b071e 0xd7c114817f0f66))))) (q (q (q (q (w 0x6ae10c802f0042 0xb43df81450f65 0x1ed40d3877b0356 0x1e7c06b802f0f7a) (w 0x45421d823c805b 0x5bc0f082510eca 0x35e12882290f66 0x35c3bd84750f7d)) (q (w 0x1ef4016879f02d6 0x1eec3a0810c805b 0x21436386410f7e 0x1ed43cf821900be) (w 0x10c3df40d78086 0x5fc1488150821b 0xe6421683131a72 0x141c3da81dd0296))) (q (q (w 0xb40178251021a 0x157419b40d781ae 0x35c017802d032e 0xb40218254805b) (w 0x2a5c04c899c805b 0x604076833511d2 0x24d409682410332 0x22b4069838d0052)) (q (w 0x6e412182eb0246 0x19e41288089090a 0xbe10c802d010a 0x167c2d0842d0281) (w 0x20e40a183a115e2 0x1ed402a87bb0f62 0x564485805f0d8e 0x8640168251005e)))) (q (q (q (w 0xbc3cf40d78f3e 0x18e2288062805f 0x2c542d382fb10e5 0xfb403187bd13f2) (w 0x16842a4854707a2 0x50c0e283a10b3e 0x1eec3d887b91072 0x86439082510f6e)) (q (w 0x35c01681591216 0x1ee2017c02f0f3e 0x1efc3dd87b10172 0x4643d940638f6e) (w 0x15426d837b1656 0x1ecc08a840480ab 0x91a05ccb2b02de 0xdf42aa82f707a2))) (q (q (w 0x1d3c1a48129074e 0x1ee40b581710ef6 0x45a06bc7b10f76 0x1d940b380ed838e) (w 0x2e406b87b302aa 0x136412887bd00aa 0x1a9c3cf8219005e 0x15601683570d82)) (q (w 0x6b4216807b010d 0x2d1c08a407b8152 0x1ecc1ed810717e6 0x8641288ab900f6) (w 0xd5c360805f0d8e 0xc94000407b8f6a 0x136c1a48304810f 0x2a400781068153)))))) (q (q (q (q (q (w 0x20404388990cb6 0x11b45788ad307de 0x8643da807b0f62 0x1a9c02f86f90d8e) (w 0x41a007c7bb06ae 0x1ee3d9816f022a 0x20610c825101fa 0x323415a82f70001)) (q (w 0x21dc530839902e2 0x2043d88a7f08a2 0x154007807b001e 0x86401784d904a2) (w 0x3e01687b90f3e 0xb402ac5e9012d 0x24a007c00f005e 0x2a5c63b402f82d6))) (q (q (w 0x944107816d046a 0x1ee007879f005a 0x2060dd82cb0549 0x9ec0b382050ef6) (w 0x6045dc8a9704fe 0x15cc1288203046a 0x3c3de802d0f72 0x190433c879f0432)) (q (w 0x2244ac88ac810f 0xe946a481728127 0x34c04980a98f62 0x1e7c5dc89350302) (w 0x2e601680850cf2 0x2a46a480570195 0x1ec3a787bd0172 0x8401680850cf2)))) (q (q (q (w 0x24c3d84057801e 0x1114069818103a2 0x2a5c3b284051772 0x1ec3a7805702ce) (w 0x8412880850cf2 0x86400787bd005a 0x23a02bc7b50f3e 0x18ac03486310062)) (q (w 0x5240dc81bd0402 0x149c17584a90596 0x1ec40bf822f038e 0x1dec11a8093041a) (w 0x5ac00a80d50302 0x1d3c2028bb901a6 0x19e404386c100f6 0x142404283570c8a))) (q (q (w 0x2a5c10c87b90042 0x15c0b7876504a2 0x56016800f0f3e 0x4c3d981e71265) (w 0x60406981150126 0xb41288bb9126a 0x11c4175403182ce 0x1c4c32a81bb0222)) (q (w 0xc413c827d19b6 0x16f42f581670eca 0xf443dc80850cf2 0x86401688390b3e) (w 0xc600a81591216 0x8bc315870f19b5 0x8343d8817f033e 0x34c05182350126))))) (q (q (q (q (w 0x2ee449a8181030a 0x19e42de80210bd6 0x1ee405086db010a 0x242c10c859f005a) (w 0x15e00a800f02b2 0x336c38980810ca9 0x1dec02b8237033a 0x1b43db88390062)) (q (w 0x16f42f5802d0f72 0x86439080850c82 0x1e7c00a81591216 0x2ee413b871e8063) (w 0x13c40bf81810b62 0x141c01084d918da 0x21433c802d0062 0x5600a800f0f3e))) (q (q (w 0x24d40c080d30125 0x1b2010c02d1772 0x1e7c10c87bd19be 0x249a018c02d002a) (w 0x6140c180a3033e 0x845dc89350f62 0x543dc87bf0216 0x29c3194021805a)) (q (w 0x86412881e90082 0xf241b0843e8083 0x61402085ef00e2 0x192431b86df064e) (w 0x840ce828502ee 0x1efc2d4810b0b3e 0x1ed403687b71072 0x17c36385730f72)))) (q (q (q (w 0x1c8404286410cf2 0x8642de80a10db6 0xc43cf81591216 0x3e016800f002a) (w 0x1e7c3dc802f0f7d 0x190402f872d001e 0x541ab86c1010a 0x8242b4400f805a)) (q (w 0x1d9421b81948043 0xb400a8054805f 0x2454061400f801e 0x3c3c740158f6a) (w 0x18fc02d80cc805b 0x4c40058191198e 0xc6456808902d2 0x9448a8137059d))) (q (q (w 0xb41bc88ad0062 0x19a020c0430426 0x13c26f818105ee 0x1f8419687dd1002) (w 0x29409b87df0fb6 0x5643908089005a 0xef468540418082 0x140038191198e)) (q (w 0x4e0098030809f 0x22401683790039 0x5a018c041003b 0x2cac3ca87b3111a) (w 0x3c01884d9047e 0x5e02084db06f6 0xa3c14480db02e9 0x10c00982130d9a))))))))) (q (q (q (q (q (q (q (w 0x5c044802d06f2 0x1b044de808a8063 0x1b6c0ac890b06ae 0x2702020c3db0142) (w 0x1563dc87bf1072 0x8740c082f706d9 0x15e04480ff0126 0x1ecc10583410081)) (q (w 0x2243dc883900ae 0xee402e809a80cf 0xbcc01b8175040e 0x2ac0798ca70026) (w 0x31c0bf807501fe 0x762009c18b025e 0x34c0758269194a 0x14c456820103fa))) (q (q (w 0x1ecc1f5820b0092 0x4e04480750026 0x82c1a080550f75 0x22405086db00ae) (w 0x5c03a80310026 0xa240564013805a 0x23740ff81cf1a9a 0x2da018c193025e)) (q (w 0x24cc0e1821b0132 0x64c46e803103fe 0x4c044802d00ea 0x1641274013802e) (w 0x1904360872d0026 0x5e042835700be 0xb405280670f3d 0x1e405b4031802e)))) (q (q (q (w 0x24cc0ff806f0386 0x64c00b80890402 0x4e0188013005a 0x69455b8b0105e9) (w 0x177c1fe82f4802f 0x14b40fe8ac90bb6 0xa2400b820b0a6e 0x844021807502ae)) (q (w 0x7f44b740178316 0x82c4c6805316f2 0x2a018c013014a 0x6bc0bf83530242) (w 0x6422583b10042 0x6605280130062 0xd40ba844d0189 0x3fc424823b0266))) (q (q (w 0x19b2018c2f50112 0x2c0e982870262 0x6240bf80310d9a 0x3fc4248b250126) (w 0xc605280890026 0x1e9419680410fb9 0x1ecc10583410186 0x28a40184035814a)) (q (w 0x22401a80ff164a 0x2592018c01312c6 0xe342c3818b0bfa 0xd6c467806b044e) (w 0xeec111880d043e 0xb400980430062 0x4c400a40318112 0xde445680510016))))) (q (q (q (q (w 0xb41bc804f005a 0xc74178814e802b 0x20341a8871117d6 0x541dd811d0446) (w 0xb40098379115a 0x62a00ac0310112 0x5601880150bd2 0x5c2f480190119)) (q (w 0x22400a818b025e 0x56016801306f6 0x16140e44017803a 0x2ef454681a311d2) (w 0x4c00b84d910b6 0x4e01680150326 0x44a00ac5030f7d 0x3fc4648a2107a2))) (q (q (w 0x1a9c00987b1007e 0x1e3c00683570d82 0x440c34017801e 0x2f4c1b684df0cbe) (w 0x5c3d98815049a 0x65c3dc883906c6 0x1a9c39086db085a 0x564050818f02e6)) (q (w 0x11b400687b706ae 0x3c3dd87b10f1e 0x5b43ae40118026 0x663f58775013a) (w 0x3fc55581930341 0x1ed200ec013007e 0x341427140118022 0x6c437c882908d2)))) (q (q (q (w 0x14240ad84fb074e 0x1edc3de874f102a 0x1ecc009879f0f62 0x1edc06c87bc8063) (w 0x20a401680ff0026 0x5c4018403582b6 0xc63dd8011006a 0x4201ac34b0f61)) (q (w 0x8940f7403782e2 0x40c0b081f700c2 0x60442482ef13e2 0xbdc1978043037e) (w 0x201405d81270bb2 0x47c11c80b5132e 0x5ac090817f01f2 0x114400e80ff0012))) (q (q (w 0x4bc009805f0e5a 0x10c00a877a8013 0xe9c0d487b902d6 0x5600987b10e9e) (w 0x1e7a020c0fb176d 0xdc00487b3002a 0x1cb432086c1005a 0xc402f808506ae)) (q (w 0x263dd87b70022 0x24008c00d0059 0x1d84222822c8013 0x3c3ca879b152e) (w 0x1140c5400f8012 0x83c00780090936 0x2462d807702da 0x24009801a801f)))))) (q (q (q (q (q (w 0x1b1c25187b4802b 0x30a018c01300be 0xb3c3d98037807e 0xb40b380250062) (w 0x1b1c29987b48063 0xc402f803f8026 0x5600784d7002a 0x1f1c3ab83a503ad)) (q (w 0x7b402540318fde 0x10d421987cb0fd2 0x6cc01b87b30062 0xd5c360815b0d4a) (w 0x74c10040318026 0x1600281910106 0x258c00280c30f69 0xde00a802d0012))) (q (q (w 0x59c0128031059d 0x5402f8037007e 0x5ac008800f005a 0x3fc1e888c8801f) (w 0x6c00281170aaa 0x71c66087bf12c6 0x24009879f0ef6 0xd5c360800f09ae)) (q (w 0x34016805f0e5a 0x1eca002c7bd005a 0x38c2168043002e 0xe940e880390d8e) (w 0x1ed43b2874f0a12 0x5a4009879f0f62 0x1db2007c16b02ce 0x1ec200ac7670696)))) (q (q (q (w 0x110c00c40178026 0x2bc2d0878b004a 0x1cb40d9842d15ee 0x5b4082801300be) (w 0x3ac257801704e6 0x62c0b7801f01e6 0x14007802d051e 0x66a00bc16f0f6a)) (q (w 0x3fc00e88c90176 0x163200cc0410026 0xe6462d820f00ca 0x77c21b80e30366) (w 0x1b1c25c80090026 0x643d9818b00be 0x5c007802d0972 0x43c01040178f6a))) (q (q (w 0x114409080f902fe 0xb40978009003a 0x9c3df4005800a 0x3c3cf877b038e) (w 0x141ab86c10f66 0x3b43cf4009802e 0x3c00480430026 0x160088017000a)) (q (w 0x261eb88cf02fd 0x12007c29f0009 0x179c00240118442 0x5e0e680048027) (w 0x1200cc13d0009 0x4d4002401b856e 0x7e09d8004803b 0x12010c5e50009))))) (q (q (q (q (w 0xafc0024025858e 0xb60e08004804f 0x12018c1cb0009 0xb5c00240378562) (w 0xfe15980048073 0x12020c1db0009 0x7cc00240439152 0x1265498004808b)) (q (w 0x3092025cad50009 0x7d4002400f801e 0x1465fe8004809f 0x12029cc450009) (w 0x347c00240559082 0x166115800480af 0x1202ec8f50009 0x13540024061812a))) (q (q (w 0x19e1ec800480cb 0x12035c31b0009 0x1fc002406d9282 0x1c61df800480df) (w 0x1203cc3b50009 0x4fc002407b83c6 0xee01d800480ff 0x12040c1470009)) (q (w 0x2ffc002408783aa 0x23607b80048117 0x12011c0230009 0x35dc00240038006) (w 0x24e07a8004811f 0x9b2002c11b0009 0x6241374087810e 0x153c2cc4095851a)))) (q (q (q (w 0x14a04dc3670f3a 0x14a04ec0131256 0x4c26b809d0092 0x14e03a80c28093) (w 0x7dc0bf828904dd 0x22a04ec095005a 0x2f2049c02d0126 0x13c45640a18906)) (q (w 0x2d244c6802b0052 0x114051c08900fe 0x4043f840a5811a 0x59c01940a78fde) (w 0xd240ae81390f16 0x15cc1ed809b014e 0x1ecc02080c1007a 0x242c02f86c71102))) (q (q (w 0xce046804502b2 0xbf441283db013d 0x1e543ed87dd0f86 0x564440890b0066) (w 0x23402287b3014a 0x17e24184a88067 0x34c075834503b1 0x14c3e7800f115a)) (q (w 0x592007c08d00ea 0x30c029c0fb0106 0x1f0402f877e8137 0x2843be405f8fa6) (w 0x5d4106803a813f 0x204039820103fe 0x6dc04f83a30f76 0x1541ab86c100be))))))) (q (q (q (q (q (q (w 0x2c07d80830322 0x48c00e8019003e 0xee007808d0136 0x194041807d011d) (w 0x16fc0b14055800a 0x20a41ed815f09be 0xbf43ee815b09a6 0x1f0c02287cf0fb6)) (q (w 0x234007803b0fc2 0xa44c6400f8066 0x1fc45680051692 0x124002c08d0112) (w 0xce21b81248053 0xee034848f0f61 0x234002802902ca 0x22c4328b7c8053))) (q (q (w 0xa4069801501ca 0xd5c35987b30066 0x52014c005011a 0x3a40b280d30066) (w 0xd5c01486b30106 0x5604687b3000a 0x14ec4a685830429 0x1ac00b801309ae)) (q (w 0x1b4406809900da 0x13a009c08900f6 0x2c5a4802b0112 0x4c014c019003e) (w 0x124009c0150032 0xac09181b48057 0x2343d980150026 0x563c580bc8027)))) (q (q (q (w 0x158440680990429 0x1ec035806d01de 0x1fc00780290112 0x1ecc26b8015000a) (w 0x1400e8123011a 0xcac05880ce802b 0x1b0407080dd01be 0x3c4000815d0d4e)) (q (w 0x57c3ee8357065a 0xbf43ca804907b6 0x4c00a87db0f86 0x2343d9800f0b7a) (w 0x99c02c808e8003 0x9a40a68b648027 0x99c03781fd004e 0x22b40208a270126))) (q (q (w 0x3c04480751006 0x7aa00ac08d0002 0x2e42014c031013a 0xbc3d9402b80ba) (w 0xbe046802b051e 0x1f410081810849 0xbc3da4033811a 0x5402080290066)) (q (w 0x3e007800100aa 0x56046807507d5 0x48c0468045022e 0x4007802f8032) (w 0x3e04680a28003 0x3c020c123022d 0x1260dc8090801f 0x59406980350f6d))))) (q (q (q (q (w 0x141ab86b30f66 0x2df201acc0f011a 0xec0ad89490092 0x2340028035000e) (w 0x234022800f008a 0x1dec02387be800b 0x12a003c7b90f62 0x289c045816503ee)) (q (w 0x3e00280530062 0x9c01082c9017d 0x3c0028055004a 0x1f413582008043) (w 0x3c010808f00b2 0x1a010c00500a6 0x289c0458075010e 0x5c016801b007e))) (q (q (w 0x7c443801d0246 0x1e00280210032 0x80200ac0190029 0x221c00380430106) (w 0x140108019003e 0xb240b580c8800f 0x403c87bd004e 0x24047400f801e)) (q (w 0x14029800f0022 0x540204007800e 0x1401780068013 0x253c02d817e800f) (w 0x9c0318089112e 0x254014807902e2 0x4022815b1292 0x12007c005000e)))) (q (q (q (w 0x2c72008c0070026 0x2245ee83bb03fa 0xec5bc4013811a 0x234015828905ce) (w 0x3c009816b004e 0x14c01480790022 0x40038005008a 0x4400780130066)) (q (w 0x114029802900f2 0x2400280070002 0x6002808d008a 0x163df817b0f69) (w 0x293a003ccf70f7d 0x295c0a980510166 0x8245bc8acb0716 0x19c0bf8c811a12))) (q (q (w 0x62c03084d903e2 0x8a004c001008a 0x8a007c001005a 0x253c028401182fa) (w 0x1ed2009c089115a 0x1ecc1ab8869007a 0x234001801300e2 0x2a5c095878e802b)) (q (w 0xb24013821702de 0x19cc0848181017e 0x5402284d902b2 0x234001807102f2) (w 0x40088001001e 0x401680e6801f 0x8c008c01f0032 0x15a007c001001e)))))) (q (q (q (w 0x2f34530401580ee 0x5e646845b0bba 0x3442ee80d30465 0x5bc14a801715b2) (w 0xdc4a7807d0016 0x5ac04b83570d66 0x18402680130492 0xb40088015001e)) (q (w 0x234001817d02f2 0x454096400b8002 0x9c10b816f0f1e 0x60433982490016) (w 0x11426c892302b2 0x4c02687b300c2 0xc0be802d0022 0x12005c001011a))) (q (q (w 0x85c00340058592 0x242c0388005004e 0x322002c7b302b2 0x632003c2c90072) (w 0x281409584f90cc2 0x2a5c0038027042e 0x19e4002823102de 0x11426c8071010a)) (q (w 0x6043de817d0026 0xc016820903f6 0x5f40088009011a 0x2c04680010006) (w 0x1001a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h79 h80 h87 h95 h96 h97 h109 h119 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2457753 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 Z2160 98),Z3213⟩,⟨(R u87 Z342 87),Z1404,(R u45 Z2332 45),Z3593⟩,⟨Z558,Z1765,Z2664,Z3830⟩,⟨Z917,(R Z1982 u55 55),Z2898,Z3952⟩⟩,⟨⟨(R u65 Z125 65),Z1262,Z2211,(R u63 Z3266 63)⟩,⟨(R u1 Z420 1),Z1455,(R u63 (R u45 Z2385 45) 63),Z3682⟩,⟨Z615,Z1799,(R (R Z2721 u55 55) u61 61),Z3861⟩,⟨(R u18 Z981 18),Z2018,Z2965,Z4053⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1323 82),Z2240,Z3339⟩,⟨Z460,(R Z1495 u95 95),(R Z2457 u16 16),Z3739⟩,⟨Z671,Z1852,(R Z2752 u119 119),Z3884⟩,⟨(R u87 Z1051 87),Z2051,Z3087,Z4103⟩⟩,⟨⟨(R Z295 u66 66),(R Z1366 u59 59),Z2266,Z3517⟩,⟨Z532,(R Z1547 u96 96),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨(R u79 Z763 79),(R u34 Z1906 34),Z2788,Z3923⟩,⟨(R u82 Z1103 82),Z2094,(R Z3123 u128 128),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u87 Z1212 87),Z2170,(R Z3224 u128 128)⟩,⟨(R u87 (R u79 Z346 79) 87),Z1424,(R u45 Z2339 45),Z3606⟩,⟨Z573,Z1778,Z2679,Z3837⟩,⟨(R u87 Z948 87),Z1988,(R (R Z2907 u119 119) u128 128),Z3959⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u81 81),(R Z2221 u123 123),(R u63 Z3272 63)⟩,⟨Z429,(R Z1471 u61 61),(R u63 (R u45 Z2396 45) 63),Z3688⟩,⟨(R u45 Z628 45),(R u34 Z1803 34),Z2731,Z3866⟩,⟨(R u82 Z998 82),Z2026,(R u57 Z2972 57),Z4060⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1331 82),Z2250,Z3410⟩,⟨(R Z506 u66 66),Z1500,(R Z2461 u16 16),Z3759⟩,⟨Z691,(R u45 Z1866 45),Z2757,Z3896⟩,⟨Z1058,Z2058,(R Z3093 u59 59),Z4110⟩⟩,⟨⟨Z300,Z1375,Z2271,Z3559⟩,⟨(R u79 Z543 79),(R u63 Z1566 63),Z2624,Z3806⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 Z1922 34),Z2795,Z3929⟩,⟨(R u82 Z1113 82),Z2117,(R (R Z3175 u109 109) u121 121),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1224,(R Z2193 u59 59),(R Z3229 u128 128)⟩,⟨(R Z375 u16 16),Z1436,Z2371,Z3633⟩,⟨(R Z590 u16 16),Z1790,Z2690,Z3845⟩,⟨(R u87 Z960 87),(R Z2007 u119 119),(R Z2911 u128 128),Z4038⟩⟩,⟨⟨Z158,(R u18 Z1290 18),Z2227,Z3323⟩,⟨(R u65 Z441 65),Z1480,(R u127 (R u79 Z2418 79) 127),Z3721⟩,⟨(R u79 Z645 79),(R u98 Z1827 98),Z2736,Z3875⟩,⟨(R u82 Z1009 82),Z2040,Z3004,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2255,Z3445⟩,⟨(R Z511 u66 66),Z1520,Z2488,Z3764⟩,⟨(R u80 Z713 80),Z1881,Z2768,Z3906⟩,⟨Z1069,Z2064,Z3111,Z4118⟩⟩,⟨⟨Z330,(R (R Z1390 u95 95) u123 123),(R u45 Z2294 45),Z3574⟩,⟨Z547,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3813⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z1938 98),(R Z2805 u114 114),Z3936⟩,⟨(R u87 Z1156 87),(R u34 Z2134 34),(R Z3198 u61 61),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u57 Z1248 57),Z2198,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u80 Z399 80),(R Z1443 u96 96),(R Z2378 u109 109),Z3641⟩,⟨(R u80 Z598 80),(R Z1794 u97 97),(R Z2699 u114 114),Z3854⟩,⟨(R Z967 u81 81),Z2011,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4045⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1306 18),Z2232,Z3331⟩,⟨(R u65 Z449 65),Z1491,Z2435,Z3733⟩,⟨Z652,(R u98 Z1837 98),(R Z2747 u119 119),Z3880⟩,⟨Z1023,Z2044,(R (R Z3015 u114 114) u121 121),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨Z261,Z1358,Z2259,Z3493⟩,⟨Z520,Z1535,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3787⟩,⟨(R u80 (R u79 Z754 79) 80),(R (R Z1900 u97 97) u109 109),Z2781,Z3914⟩,⟨(R u18 Z1083 18),(R u57 Z2074 57),(R (R Z3118 u123 123) u128 128),Z4123⟩⟩,⟨⟨(R u79 Z335 79),Z1397,(R (R u45 Z2302 45) u61 61),Z3579⟩,⟨Z554,Z1751,Z2647,Z3826⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R Z2881 u55 55),Z3945⟩,⟨(R (R u87 Z1176 87) u95 95),(R u98 Z2152 98),Z3208,(R (R u87 Z1176 87) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1182,(R u98 Z2161 98),Z3220⟩,⟨(R u87 (R u79 Z343 79) 87),Z1414,(R u45 Z2333 45),Z3594⟩,⟨Z562,(R Z1769 u33 33),Z2665,Z3831⟩,⟨Z926,(R Z1983 u55 55),Z2901,Z3955⟩⟩,⟨⟨(R u65 Z126 65),Z1264,(R Z2217 u123 123),(R u63 Z3267 63)⟩,⟨(R u1 Z421 1),Z1464,(R u63 Z2388 63),Z3683⟩,⟨Z618,(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3862⟩,⟨(R u18 Z983 18),Z2019,(R u57 Z2966 57),Z4054⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1325 82),Z2241,Z3341⟩,⟨Z472,(R Z1496 u95 95),(R Z2458 u16 16),Z3741⟩,⟨Z677,(R u45 Z1854 45),Z2753,Z3885⟩,⟨(R u87 Z1052 87),Z2053,Z3088,Z4105⟩⟩,⟨⟨(R Z296 u66 66),(R Z1367 u59 59),Z2267,Z3524⟩,⟨(R Z533 u15 15),(R Z1549 u96 96),(R (R Z2619 u55 55) u59 59),Z3801⟩,⟨(R u79 Z765 79),(R u34 Z1910 34),Z2789,Z3924⟩,⟨(R u82 Z1107 82),(R (R (R Z2111 u97 97) u109 109) u121 121),(R u127 Z3152 127),Z4140⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u87 Z1214 87),Z2174,(R Z3225 u128 128)⟩,⟨Z353,Z1428,Z2345,Z3613⟩,⟨Z574,Z1779,Z2680,Z3839⟩,⟨(R u87 Z950 87),Z1991,(R Z2908 u119 119),Z3960⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1285 u81 81) u121 121),(R Z2222 u123 123),Z3317⟩,⟨(R u65 Z434 65),(R Z1473 u61 61),(R u63 Z2399 63),Z3716⟩,⟨(R u45 Z637 45),(R u34 Z1810 34),Z2733,Z3868⟩,⟨(R u82 Z999 82),Z2029,Z2977,Z4061⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),Z2252,Z3430⟩,⟨(R Z507 u66 66),Z1508,(R u80 Z2476 80),Z3760⟩,⟨(R Z693 u16 16),(R u45 Z1867 45),Z2761,Z3901⟩,⟨(R u87 Z1063 87),Z2059,(R Z3094 u59 59),Z4112⟩⟩,⟨⟨Z304,Z1381,Z2273,Z3560⟩,⟨(R u79 Z544 79),(R (R (R Z1574 u15 15) u23 23) u32 32),Z2630,Z3808⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1932 98),(R Z2801 u114 114),Z3931⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),Z3177,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1227,(R Z2195 u59 59),(R u63 Z3235 63)⟩,⟨(R Z378 u16 16),Z1440,Z2374,Z3635⟩,⟨(R Z591 u16 16),Z1791,Z2691,Z3847⟩,⟨(R u87 Z961 87),(R Z2008 u119 119),(R u57 Z2920 57),Z4039⟩⟩,⟨⟨Z159,(R u18 Z1297 18),Z2228,Z3325⟩,⟨(R u65 Z443 65),Z1481,(R u127 Z2425 127),Z3722⟩,⟨(R u79 Z646 79),(R u98 Z1828 98),Z2744,Z3876⟩,⟨(R u82 Z1010 82),Z2041,Z3007,(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1342,Z2256,Z3458⟩,⟨Z512,Z1532,(R u57 Z2499 57),Z3774⟩,⟨Z722,Z1882,(R Z2776 u50 50),Z3909⟩,⟨(R Z1074 u81 81),(R u45 Z2065 45),Z3112,Z4119⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z1392 u95 95) u123 123),(R (R u45 Z2297 45) u61 61),Z3575⟩,⟨Z548,(R u98 Z1739 98),(R Z2643 u119 119),Z3816⟩,⟨(R u80 Z818 80),(R u98 Z1942 98),Z2859,Z3938⟩,⟨(R u87 Z1158 87),(R u98 Z2145 98),(R Z3199 u61 61),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u57 Z1251 57),Z2200,(R u127 Z3255 127)⟩,⟨Z402,(R Z1445 u96 96),(R Z2379 u109 109),Z3642⟩,⟨(R u80 Z608 80),(R Z1795 u97 97),Z2700,Z3858⟩,⟨Z970,Z2013,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4048⟩⟩,⟨⟨Z194,(R u82 Z1316 82),Z2233,Z3333⟩,⟨(R u65 Z450 65),Z1492,Z2446,Z3735⟩,⟨(R u79 Z656 79),(R u98 Z1838 98),(R Z2748 u119 119),Z3881⟩,⟨Z1032,Z2045,(R (R Z3016 u114 114) u121 121),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z277,(R Z1363 u59 59),Z2261,Z3495⟩,⟨Z521,Z1536,Z2594,Z3789⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z1903 u97 97) u109 109),Z2782,Z3916⟩,⟨(R u18 Z1087 18),(R u57 (R u45 Z2076 45) 57),(R (R Z3119 u123 123) u128 128),Z4135⟩⟩,⟨⟨(R u87 Z336 87),Z1398,Z2329,Z3582⟩,⟨(R u79 Z555 79),Z1752,Z2652,Z3827⟩,⟨(R u82 Z907 82),Z1958,(R Z2883 u55 55),(R (R Z3946 u32 32) u96 96)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u98 Z2154 98),Z3209,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1204 u23 23) u32 32),(R u98 Z2163 98),Z3222⟩,⟨(R u79 Z344 79),(R Z1420 u32 32),(R u45 Z2336 45),Z3595⟩,⟨Z565,(R Z1770 u33 33),(R Z2673 u50 50),Z3833⟩,⟨Z937,(R Z1984 u55 55),Z2904,Z3956⟩⟩,⟨⟨(R u65 Z127 65),Z1267,Z2218,(R u63 Z3269 63)⟩,⟨(R u1 Z423 1),(R Z1469 u61 61),(R u63 Z2390 63),Z3684⟩,⟨(R u45 Z625 45),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3863⟩,⟨(R u18 Z985 18),Z2020,(R u57 Z2968 57),Z4056⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1328 82),Z2242,Z3392⟩,⟨Z501,(R Z1497 u95 95),(R Z2459 u16 16),Z3756⟩,⟨Z680,Z1855,Z2755,Z3886⟩,⟨(R u87 Z1053 87),Z2054,Z3091,Z4108⟩⟩,⟨⟨(R Z298 u66 66),Z1369,Z2268,Z3546⟩,⟨(R u79 Z539 79),(R Z1550 u96 96),(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨(R (R u79 Z776 79) u95 95),(R u34 Z1916 34),Z2793,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u82 Z1108 82),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u127 Z3154 127),Z4153⟩⟩⟩,⟨⟨⟨Z88,(R u87 Z1215 87),Z2179,(R Z3226 u128 128)⟩,⟨Z357,Z1429,Z2367,Z3620⟩,⟨(R Z586 u16 16),Z1780,Z2681,Z3840⟩,⟨Z951,Z1997,(R (R Z2909 u119 119) u128 128),Z4034⟩⟩,⟨⟨Z139,(R (R Z1286 u81 81) u121 121),Z2223,Z3318⟩,⟨(R u65 Z437 65),Z1478,(R u127 Z2414 127),Z3718⟩,⟨(R u45 Z638 45),(R u34 Z1813 34),Z2734,Z3873⟩,⟨(R u82 Z1000 82),Z2031,(R Z2991 u50 50),Z4063⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1334 82),Z2253,Z3437⟩,⟨(R Z509 u66 66),Z1510,(R u80 Z2479 80),Z3762⟩,⟨(R Z694 u16 16),Z1868,Z2762,Z3902⟩,⟨(R u87 Z1064 87),Z2060,(R Z3095 u59 59),Z4113⟩⟩,⟨⟨Z307,(R Z1388 u95 95),Z2275,Z3561⟩,⟨(R u79 Z545 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2636,Z3809⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1936 98),(R Z2802 u114 114),Z3934⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),Z3194,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1234 u96 96),(R Z2196 u59 59),(R u63 Z3236 63)⟩,⟨Z386,(R Z1441 u96 96),Z2375,Z3637⟩,⟨Z594,Z1792,(R Z2696 u114 114),Z3848⟩,⟨(R u87 Z962 87),(R Z2009 u119 119),(R u57 Z2921 57),Z4041⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1299 18),Z2229,Z3327⟩,⟨(R u65 Z446 65),Z1482,(R u127 (R u79 Z2427 79) 127),Z3724⟩,⟨(R u79 Z647 79),(R u98 Z1829 98),Z2745,Z3877⟩,⟨(R u82 Z1011 82),Z2042,(R (R Z3012 u114 114) u121 121),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z244,Z1344,Z2257,Z3488⟩,⟨Z515,Z1533,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3784⟩,⟨(R u80 (R u79 Z751 79) 80),Z1894,(R Z2778 u50 50),Z3912⟩,⟨Z1076,(R u57 Z2067 57),Z3113,Z4120⟩⟩,⟨⟨Z333,(R (R Z1393 u95 95) u123 123),(R (R u45 Z2299 45) u61 61),Z3577⟩,⟨(R u79 Z550 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2645 u119 119) u123 123),Z3817⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1943 98),Z2870,Z3939⟩,⟨(R u87 Z1161 87),(R u98 Z2148 98),(R Z3200 u61 61),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u57 Z1254 57),Z2203,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z406,(R Z1446 u96 96),(R Z2380 u109 109),Z3644⟩,⟨(R u80 Z609 80),(R Z1796 u97 97),Z2706,Z3859⟩,⟨(R u18 Z972 18),Z2015,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4049⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1319 82),Z2235,Z3335⟩,⟨(R u65 Z452 65),Z1493,Z2449,Z3737⟩,⟨(R u79 Z658 79),(R u98 Z1839 98),(R Z2749 u119 119),Z3882⟩,⟨Z1043,Z2046,Z3071,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z289,(R Z1364 u59 59),Z2262,Z3496⟩,⟨Z522,Z1545,Z2598,Z3791⟩,⟨(R u80 (R u79 Z757 79) 80),(R (R Z1904 u97 97) u109 109),Z2783,Z3917⟩,⟨(R u18 Z1089 18),(R u45 Z2077 45),(R (R Z3120 u123 123) u128 128),Z4136⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1402,(R u45 Z2330 45),Z3589⟩,⟨(R u79 Z556 79),Z1763,Z2654,Z3828⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),(R Z2884 u55 55),Z3949⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u98 Z2157 98),Z3211,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u87 Z1211 87),Z2166,Z3223⟩,⟨(R u87 Z345 87),Z1423,(R u45 Z2338 45),Z3596⟩,⟨Z569,Z1777,Z2678,Z3835⟩,⟨(R (R Z938 u17 17) u23 23),Z1985,(R (R Z2906 u119 119) u128 128),Z3957⟩⟩,⟨⟨(R u65 Z128 65),Z1273,(R Z2219 u123 123),(R u63 Z3270 63)⟩,⟨(R u1 Z424 1),(R Z1470 u61 61),(R u63 (R u45 Z2394 45) 63),Z3686⟩,⟨(R u45 Z627 45),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3864⟩,⟨(R u82 Z997 82),Z2021,(R u57 Z2969 57),Z4059⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1329 82),Z2249,Z3399⟩,⟨Z504,(R Z1499 u95 95),(R Z2460 u16 16),Z3758⟩,⟨Z690,(R u45 Z1860 45),Z2756,Z3895⟩,⟨Z1057,Z2056,(R Z3092 u59 59),Z4109⟩⟩,⟨⟨(R Z299 u66 66),Z1370,Z2269,Z3553⟩,⟨Z541,(R Z1552 u96 96),Z2623,Z3805⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 Z1917 34),Z2794,Z3928⟩,⟨(R u82 Z1109 82),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u127 Z3165 127),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u87 Z1218 87),(R Z2191 u59 59),(R Z3227 u128 128)⟩,⟨(R Z374 u16 16),Z1430,Z2369,Z3632⟩,⟨(R Z588 u16 16),Z1789,Z2682,Z3842⟩,⟨Z952,(R Z2005 u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z146,Z1288,Z2224,Z3321⟩,⟨(R u65 Z440 65),Z1479,(R u127 Z2416 127),Z3719⟩,⟨(R Z639 u15 15),(R u98 Z1826 98),Z2735,Z3874⟩,⟨(R u82 Z1007 82),Z2039,Z3003,Z4064⟩⟩,⟨⟨(R u65 Z237 65),Z1337,Z2254,Z3439⟩,⟨(R Z510 u66 66),Z1519,(R Z2482 u128 128),Z3763⟩,⟨(R u80 Z701 80),(R u45 Z1872 45),Z2767,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u87 Z1065 87),Z2063,(R Z3096 u59 59),Z4115⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1389 u95 95) u123 123),(R u45 Z2283 45),Z3572⟩,⟨Z546,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3810⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z1937 98),(R Z2804 u114 114),Z3935⟩,⟨Z1126,(R u34 Z2128 34),Z3196,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,Z2197,(R u63 Z3246 63)⟩,⟨(R u80 Z396 80),(R Z1442 u96 96),(R Z2377 u109 109),Z3639⟩,⟨(R u80 Z597 80),(R Z1793 u97 97),(R Z2697 u114 114),Z3849⟩,⟨Z963,(R Z2010 u119 119),(R u57 Z2922 57),Z4044⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1303 18),Z2230,Z3328⟩,⟨(R u65 Z447 65),Z1490,(R u127 (R u79 Z2428 79) 127),Z3725⟩,⟨Z650,(R u98 Z1836 98),Z2746,Z3878⟩,⟨(R u82 Z1012 82),Z2043,(R (R Z3013 u114 114) u121 121),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨Z249,Z1355,Z2258,Z3489⟩,⟨Z516,Z1534,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3786⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z1899 u97 97) u109 109),(R Z2779 u50 50),Z3913⟩,⟨(R u18 Z1081 18),(R u57 (R u45 Z2070 45) 57),Z3117,Z4122⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z1394,(R (R u45 Z2300 45) u61 61),Z3578⟩,⟨(R u79 Z551 79),Z1746,(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1944 98),(R Z2880 u55 55),Z3944⟩,⟨(R u87 Z1167 87),(R u98 Z2151 98),(R Z3201 u61 61),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1256 u17 17),Z2205,(R u63 Z3265 63)⟩,⟨(R u1 Z417 1),Z1447,Z2382,Z3680⟩,⟨(R u80 Z610 80),(R Z1798 u97 97),Z2710,Z3860⟩,⟨(R u18 Z974 18),Z2016,(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1322 82),Z2236,Z3337⟩,⟨Z455,(R Z1494 u95 95),Z2456,Z3738⟩,⟨(R Z669 u109 109),(R u98 Z1841 98),(R Z2750 u119 119),Z3883⟩,⟨(R (R Z1044 u17 17) u23 23),Z2047,Z3085,(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z293,(R Z1365 u59 59),Z2265,Z3506⟩,⟨Z528,Z1546,(R (R Z2615 u55 55) u59 59),Z3794⟩,⟨(R u80 (R u79 Z759 79) 80),Z1905,Z2787,Z3918⟩,⟨(R u18 Z1094 18),(R u57 (R u45 Z2083 45) 57),(R (R Z3122 u123 123) u128 128),Z4137⟩⟩,⟨⟨(R u79 Z341 79),Z1403,(R u45 Z2331 45),Z3591⟩,⟨(R u79 Z557 79),Z1764,Z2656,Z3829⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1980,Z2897,Z3950⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u98 Z2158 98),Z3212,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
