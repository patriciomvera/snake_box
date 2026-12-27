import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8486285992611741450374) (lf 53332287348809) (lf 3408183)) (node (lf 25840603750407) (lf 102816485367955) (lf 106390194929471084095537184) (lf 3482023)) (node (lf 47830836371463) (lf 1876181) (lf 68727060930667) (lf 126454307012636)) (node (lf 10478164982626875817996) (lf 12322848423588720623686) (lf 1711438235534524524) (lf 12482887738))) (node (node (lf 11208302727) (lf 32438747488267) (lf 15101272265) (lf 3227973)) (node (lf 10035389081661512728588) (lf 30239992635415) (lf 893029) (lf 3359103)) (node (lf 118208171532423) (lf 126457260597382) (lf 16175194343) (lf 128653464518686)) (node (lf 87421577519247) (lf 123709085556881) (lf 3195139) (lf 15033172046))) (node (node (lf 900812294652502150) (lf 25841409253391) (lf 53332555767837) (lf 3342675)) (node (lf 10134659219) (lf 32439015923739) (lf 9076870068535266394310) (lf 117657408552976)) (node (lf 119307280507029) (lf 8560262142083443769480) (lf 1085498367919587536) (lf 15435874339)) (node (lf 1335331) (lf 6241820755) (lf 3522833) (lf 128657893703776))) (node (node (lf 15944059559947) (lf 16174669969) (lf 139103322218709) (lf 3309923)) (node (lf 99516339658901) (lf 4228341815) (lf 16175145129) (lf 15369175064)) (node (lf 87421711769739) (lf 7315529805) (lf 2023607) (lf 126455514972206)) (node (lf 1368103) (lf 48934106488855) (lf 3490079) (lf 138554572243056)))) (node (node (node (lf 1204363) (lf 7046766631) (lf 123709622509781) (lf 3211577)) (node (lf 81605370723237347941498886) (lf 837768498751226002) (lf 123709823844560) (lf 3391859)) (node (lf 100615582834835) (lf 56630151028807) (lf 68727060930637) (lf 10603487262)) (node (lf 121506572181645) (lf 12322848423038629232654) (lf 139104597410012) (lf 15369453626))) (node (node (lf 13355835527) (lf 90067113590792198824411146) (lf 8265118743802991411352) (lf 3211591)) (node (lf 9731956873) (lf 11437260579116744491030) (lf 1941733) (lf 3473791)) (node (lf 7895918115861830975622) (lf 7047028807) (lf 16040911023) (lf 11678277678)) (node (lf 10671538318) (lf 1008921229187940496) (lf 3326211) (lf 15704342606))) (node (node (lf 2885902347) (lf 11142112669538808283150) (lf 68725718556701) (lf 3424599)) (node (lf 10403111059) (lf 11584834533905444192282) (lf 9076870067985174806694) (lf 128652524994576)) (node (lf 972861642219094152) (lf 12175202411205714526218) (lf 203417436569650) (lf 16107044899)) (node (lf 811043) (lf 14564368595) (lf 3375385) (lf 15436914790))) (node (node (lf 112710479126669) (lf 1974417) (lf 139103322218653) (lf 3457383)) (node (lf 1237015) (lf 4228309023) (lf 59930564976683) (lf 138548666662936)) (node (lf 10537361547) (lf 14832738507) (lf 16577798361) (lf 102266795671606)) (node (lf 56628540203047) (lf 12617996333166656798742) (lf 3309861) (lf 56628540203047)))) (node (node (node (lf 1105927) (lf 15637749927) (lf 15101272279) (lf 3391803)) (node (lf 96217938911371) (lf 7852204085) (lf 123709823844560) (lf 3252619)) (node (lf 118208171548823) (lf 56630151012359) (lf 139104396091627) (lf 102265185058846)) (node (lf 18144022454295) (lf 62128917192783) (lf 210015311609918) (lf 138550948364346))) (node (node (lf 13745036271623) (lf 129204361715851) (lf 14765670602) (lf 3342667)) (node (lf 14026940553) (lf 135252212596886) (lf 56631493189671) (lf 85771570872336)) (node (lf 31338296188951) (lf 14564270279) (lf 13577380161132188991568) (lf 12483584058)) (node (lf 53328528793629) (lf 1728595) (lf 3482023) (lf 14362124374))) (node (node (lf 13624254603) (lf 16040452263) (lf 15101305037) (lf 3342685)) (node (lf 14161240211) (lf 102816283967642) (lf 13282128667113555558440) (lf 86871619387416)) (node (lf 17044376608787) (lf 129206375243915) (lf 8389566549) (lf 100067235512366)) (node (lf 1859747) (lf 14832836821) (lf 3244315) (lf 16108003440))) (node (node (lf 17043571204103) (lf 3691421747) (lf 6510338079) (lf 3359083)) (node (lf 30238650343447) (lf 680003) (lf 1630361895557480490) (lf 95667980976156)) (node (lf 102815008776331) (lf 15906513101) (lf 16510779608) (lf 123157516910646)) (node (lf 88859811084653856798556166) (lf 119311441649815) (lf 3326251) (lf 88859811084653856798556166)))) (node (node (node (lf 2617434119) (lf 1400875) (lf 14564384921) (lf 3350935)) (node (lf 783713206245908618) (lf 1482901) (lf 126459139874978) (lf 3375485)) (node (lf 100615985488019) (lf 127008023060679) (lf 1080994218402152652) (lf 123155906297886)) (node (lf 86441664369572614550798358) (lf 53331750395921) (lf 8658067553) (lf 15704342595))) (node (node (lf 92919001325703) (lf 1053937981793255562) (lf 120960373571738) (lf 3490127)) (node (lf 3422740499) (lf 31339772715033) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 84628054144109948558278664) (lf 14027399305) (lf 1657395039200673872) (lf 14362632278)) (node (lf 18143888220177) (lf 12470386349580669698066) (lf 3244303) (lf 131955757547606))) (node (node (lf 11476885643) (lf 1433769) (lf 14832803997) (lf 3473761)) (node (lf 29139004497941) (lf 1482909) (lf 15638257865) (lf 102264782405656)) (node (lf 32437673615379) (lf 5436448843) (lf 16980549813) (lf 117659421818926)) (node (lf 1482921) (lf 14832803989) (lf 3359007) (lf 131956831289446))) (node (node (lf 43433863553039) (lf 3691405331) (lf 1843297) (lf 3285391)) (node (lf 30238650327059) (lf 1745097) (lf 1071986469458493610) (lf 117658213859356)) (node (lf 12550627467) (lf 44535523139655) (lf 2072701) (lf 128655075131446)) (node (lf 100617059360903) (lf 1108004270018969750) (lf 3457327) (lf 100617059360903))))) (node (node (node (node (lf 1138823) (lf 8486322021408760414342) (lf 53332287348761) (lf 3424567)) (node (lf 43432789794823) (lf 102816619585683) (lf 106390194929471084095471648) (lf 3506545)) (node (lf 47832447049751) (lf 125358554317000) (lf 62129722712141) (lf 128653330300956)) (node (lf 10478164982626875768844) (lf 100948774286038799349235726) (lf 1711438235534524508) (lf 117660227125306))) (node (node (lf 13355786375) (lf 58827831894059) (lf 123709622395033) (lf 3260741)) (node (lf 10035389081661512728584) (lf 11437260579666835947558) (lf 958565) (lf 3383707)) (node (lf 118209782210711) (lf 1646665) (lf 16175194287) (lf 131951999451166)) (node (lf 87421510402190) (lf 132506252353737) (lf 3227907) (lf 827470))) (node (node (lf 1812062219) (lf 1360121175480811558) (lf 68725987057741) (lf 3375445)) (node (lf 10403094675) (lf 1414164371814629418) (lf 9076870068535266394278) (lf 123154966773776)) (node (lf 84122707067016) (lf 1663051) (lf 7852548179) (lf 15436374118)) (node (lf 319523) (lf 7852433491) (lf 3178773) (lf 131956428636256))) (node (node (lf 24740957921293) (lf 1384593) (lf 123709890928797) (lf 3342691)) (node (lf 117108525703317) (lf 4228341807) (lf 15638012073) (lf 126454038577176)) (node (lf 102815008792731) (lf 7315628109) (lf 16577781975) (lf 128654538260526)) (node (lf 30239724216359) (lf 47834326425623) (lf 3522847) (lf 30239724216359)))) (node (node (node (lf 1335435) (lf 7046897705) (lf 14564384981) (lf 3277113)) (node (lf 87420906365067) (lf 1482805) (lf 15101296856) (lf 3424627)) (node (lf 118207768879251) (lf 43435608825863) (lf 68727060930605) (lf 10940039198)) (node (lf 14832345237) (lf 1712209) (lf 1056863) (lf 126456320278586))) (node (node (lf 11208417415) (lf 90068884478223274941366282) (lf 14832787611) (lf 3490121)) (node (lf 114908697059465) (lf 135801968320663) (lf 2007269) (lf 3506559)) (node (lf 7896026202252887867526) (lf 7047159881) (lf 1080995317913796782) (lf 12214255651)) (node (lf 87421510402190) (lf 1080978823225868432) (lf 3350935) (lf 16107044942))) (node (node (lf 5033385995) (lf 11745452199) (lf 68725718491165) (lf 3473751)) (node (lf 12013723795) (lf 12550824107) (lf 1908841) (lf 131951059927056)) (node (lf 118757524684936) (lf 12175328511995280900106) (lf 203417436438578) (lf 16107462768)) (node (lf 1368227) (lf 14832804051) (lf 3408153) (lf 15704342629))) (node (node (lf 112159850864778) (lf 131953073651856) (lf 9298167940976408625308) (lf 3178857)) (node (lf 17044108140563) (lf 4228243487) (lf 1630362445917470794) (lf 86871887822876)) (node (lf 12550643867) (lf 15906480331) (lf 16443580633) (lf 12214362166)) (node (lf 56628003266567) (lf 12617996332616565440534) (lf 3326245) (lf 56628003266567)))) (node (node (node (lf 1543626759) (lf 1384585) (lf 123709622509721) (lf 3440955)) (node (lf 96217938911367) (lf 1482931) (lf 1859683) (lf 3449251)) (node (lf 100615582834823) (lf 56630687883271) (lf 132507057873101) (lf 10603749406)) (node (lf 18144022454287) (lf 53331750412305) (lf 2023663) (lf 639043))) (node (node (lf 22541666230281) (lf 129205167022219) (lf 120960373571738) (lf 3359055)) (node (lf 936828446616682632) (lf 135252212498582) (lf 1612345848116297798) (lf 86871082516496)) (node (lf 31337759301641) (lf 15638012103) (lf 1657395039200706664) (lf 639011)) (node (lf 18144022437905) (lf 5839167571) (lf 3514795) (lf 15369683030))) (node (node (lf 10403045515) (lf 16040452239) (lf 16980386013) (lf 3318163)) (node (lf 14161436819) (lf 1532085) (lf 13282160193960214593576) (lf 10939990040)) (node (lf 17044376608779) (lf 15772246155) (lf 8389566517) (lf 102266258800686)) (node (lf 10773348927599370633250) (lf 16443449557) (lf 3391773) (lf 16912449637))) (node (node (lf 43431850270727) (lf 3959857203) (lf 6376054863) (lf 3391851)) (node (lf 47830836387863) (lf 811075) (lf 1071986469458690250) (lf 100066027552796)) (node (lf 10671579275) (lf 14027432077) (lf 135256306680024) (lf 12214640694)) (node (lf 100617059377319) (lf 1108004270019068102) (lf 3359023) (lf 100617059377319)))) (node (node (node (lf 4765048839) (lf 32438747504683) (lf 15101272277) (lf 3547567)) (node (lf 783713206245908614) (lf 2007221) (lf 128658163130530) (lf 3391869)) (node (lf 118208171532435) (lf 118210990497927) (lf 1135037413930598604) (lf 10604027934)) (node (lf 86441664369572614550798350) (lf 62128917192777) (lf 8657969249) (lf 16107044931))) (node (node (lf 110511187435657) (lf 1053944578863022218) (lf 14094516378) (lf 3539279)) (node (lf 3422773267) (lf 1405154423445291048) (lf 131407277777063) (lf 102264245534736)) (node (lf 84628054252200188107210772) (lf 15638143177) (lf 132507192074449) (lf 15033172003)) (node (lf 53328528777241) (lf 14430150867) (lf 3375377) (lf 138552827412566))) (node (node (lf 13624369291) (lf 11745435793) (lf 16980353229) (lf 3490145)) (node (lf 46731190542357) (lf 2072757) (lf 15638257833) (lf 10201186328)) (node (lf 32437673615371) (lf 6241755211) (lf 1135041811574325428) (lf 123156980039726)) (node (lf 1876137) (lf 1761367) (lf 3408159) (lf 138553901154406))) (node (node (lf 25840603750411) (lf 3959840787) (lf 53332555800609) (lf 3375473)) (node (lf 47830836371475) (lf 1876169) (lf 1062978719843958954) (lf 123155772080156)) (node (lf 1286173) (lf 44535523139599) (lf 70926889492573) (lf 131953610063926)) (node (lf 127005875364007) (lf 1108003719927611542) (lf 3506479) (lf 127005875364007))))) (node (node (node (node (lf 1204359) (lf 1384489) (lf 53332287332377) (lf 3522871)) (node (lf 43433863536647) (lf 837769598330101922) (lf 106390194929471083827036192) (lf 3539313)) (node (lf 84023517546404981246148614) (lf 1630279) (lf 62129722712109) (lf 131951865233436)) (node (lf 10537361557) (lf 12322848423588720623630) (lf 1711438235534458972) (lf 123157785346106))) (node (node (lf 10134610055) (lf 58827026554891) (lf 15101272217) (lf 3293509)) (node (lf 10035389081661512712200) (lf 11437260579666835947542) (lf 1876195) (lf 3408255)) (node (lf 118209782145159) (lf 5436416071) (lf 16040943847) (lf 138549069316126)) (node (lf 10671571094) (lf 123709085524113) (lf 3260675) (lf 1876046))) (node (node (lf 2885804043) (lf 1360121175480811534) (lf 53332555702301) (lf 3359063)) (node (lf 12013707411) (lf 1414164371814629402) (lf 9076843046387410583718) (lf 15369109520)) (node (lf 972861642219094152) (lf 58829174317131) (lf 7852548147) (lf 15704342563)) (node (lf 352291) (lf 6241853525) (lf 3326229) (lf 138553498501216))) (node (node (lf 42333143965709) (lf 1974441) (lf 139103322218701) (lf 3359079)) (node (lf 954862087250813074) (lf 4228341791) (lf 8855486620552901755048) (lf 128653061865496)) (node (lf 10671595675) (lf 7315496973) (lf 16577781943) (lf 131953073193006)) (node (lf 56628003282983) (lf 12617996333166656897094) (lf 3178789) (lf 56628003282983)))) (node (node (node (lf 1335443) (lf 1384615) (lf 119311441764505) (lf 3326265)) (node (lf 87420906365063) (lf 3825639475) (lf 15101296848) (lf 3178869)) (node (lf 87421443301511) (lf 56630687948871) (lf 68726792233005) (lf 95668115193886)) (node (lf 990878240020267148) (lf 53331750412365) (lf 1056831) (lf 128655343566906))) (node (node (lf 13355901063) (lf 102816082649227) (lf 14832722075) (lf 3162443)) (node (lf 14026940559) (lf 100617260679318) (lf 1892455) (lf 3539327)) (node (lf 7896026205551422750854) (lf 99135754527527676485877768) (lf 1974385) (lf 12215148598)) (node (lf 18144022470681) (lf 1080987069898653840) (lf 3416479) (lf 16912449614))) (node (node (lf 9597722763) (lf 11745452175) (lf 12839492372788570325020) (lf 3490135)) (node (lf 14161207443) (lf 12550824091) (lf 62129454243913) (lf 138548129792016)) (node (lf 118757524668552) (lf 15772262603) (lf 203416228479026) (lf 16912449571)) (node (lf 1400995) (lf 16443416787) (lf 3473689) (lf 15705350250))) (node (node (lf 1171471) (lf 1466419) (lf 6510338135) (lf 3309929)) (node (lf 30238247673875) (lf 581699) (lf 1630362445917470762) (lf 10469269532)) (node (lf 102815008776339) (lf 13758980237) (lf 135256306680024) (lf 12214452278)) (node (lf 56628540137479) (lf 119311441748167) (lf 3309863) (lf 56628540137479)))) (node (node (node (lf 2617368583) (lf 1908905) (lf 14564384969) (lf 3473723)) (node (lf 711647915559436422) (lf 12148170901) (lf 7181492323) (lf 3187075)) (node (lf 118207768879239) (lf 98530627489893313900199942) (lf 139104127639757) (lf 10603839518)) (node (lf 18144022421519) (lf 62127843434513) (lf 2015470) (lf 14362001475))) (node (node (lf 40133852274697) (lf 837765199679471754) (lf 14765670554) (lf 3440975)) (node (lf 1204243) (lf 1107986125593821334) (lf 1612345848116297766) (lf 10939924496)) (node (lf 48932092846103) (lf 14564335817) (lf 1657386792527921232) (lf 1335374)) (node (lf 53328528793625) (lf 47834460741651) (lf 3547567) (lf 126458199326806))) (node (node (lf 11476787339) (lf 131403384971431) (lf 15101304989) (lf 3375457)) (node (lf 7748434236364146507923) (lf 1532061) (lf 16175145191) (lf 95667712540696)) (node (lf 32437673631771) (lf 128656552321162) (lf 13724936101521842143284) (lf 11677491246)) (node (lf 1384611) (lf 14564368533) (lf 3440925) (lf 16913309820))) (node (node (lf 25840603766799) (lf 32439284424723) (lf 6376054815) (lf 3457387)) (node (lf 30238247673863) (lf 11953940565911115726914) (lf 1071986469458690218) (lf 102265050841116)) (node (lf 12550660251) (lf 15906611405) (lf 16510681304) (lf 15369420854)) (node (lf 127005338443943) (lf 972895731106496662) (lf 3408175) (lf 127005338443943)))) (node (node (node (lf 9597689991) (lf 58827026571307) (lf 123709622493337) (lf 3178821)) (node (lf 1187857) (lf 1499191) (lf 827491) (lf 3416479)) (node (lf 118209782145171) (lf 127008023044231) (lf 1135039063399366860) (lf 15369224222)) (node (lf 86441664369572614550765582) (lf 62128917192721) (lf 3162371) (lf 16912449603))) (node (node (lf 110512261243017) (lf 7315234859) (lf 1810525) (lf 3162451)) (node (lf 5570256915) (lf 1405154423310975000) (lf 128108608413863) (lf 9664225296)) (node (lf 84628054252200188107210760) (lf 14564270217) (lf 16175177961) (lf 15033720928)) (node (lf 53328528777233) (lf 14430134419) (lf 3457297) (lf 15369764960))) (node (node (lf 13624500363) (lf 1433745) (lf 14832738461) (lf 3514795)) (node (lf 10182981059645284720658) (lf 2072733) (lf 128108608430249) (lf 117657945423896)) (node (lf 10404224881745549475850) (lf 7315497035) (lf 2023655) (lf 11677769774)) (node (lf 1876149) (lf 48934106587207) (lf 3440927) (lf 131957099724906))) (node (node (lf 43432789794827) (lf 102816619602099) (lf 53332287299617) (lf 3408241)) (node (lf 47832446984211) (lf 1745101) (lf 1071985919098699946) (lf 10469810204)) (node (lf 10477894764999764770828) (lf 44535523106831) (lf 68727329366109) (lf 138550679928886)) (node (lf 127005875298439) (lf 1777753) (lf 3522863) (lf 127005875298439))))) (node (node (node (node (lf 1335431) (lf 3825541159) (lf 53332287234073) (lf 3178809)) (node (lf 43433863667727) (lf 819754100241744018) (lf 123709890961617) (lf 3359091)) (node (lf 87421443301523) (lf 47834058006599) (lf 68726792478765) (lf 138548935098396)) (node (lf 10537312397) (lf 12322848423588720590862) (lf 16980549853) (lf 12483076154))) (node (node (lf 11208351879) (lf 58827831861259) (lf 14564270233) (lf 3342661)) (node (lf 114908697059469) (lf 11437260579666835849238) (lf 1908965) (lf 3441023)) (node (lf 6715326495144419672198) (lf 5973286983) (lf 16040943791) (lf 11677319203)) (node (lf 10671571086) (lf 132506252353681) (lf 3293443) (lf 15435874382))) (node (node (lf 5033287691) (lf 1360121175480778766) (lf 68725987057693) (lf 3408215)) (node (lf 14161191059) (lf 1414164371814563866) (lf 9076870068535266164902) (lf 126453501706256)) (node (lf 118757524684948) (lf 58829174300683) (lf 203417436569682) (lf 15704809578)) (node (lf 417827) (lf 102762974726248130400632852) (lf 3211543) (lf 15435874405))) (node (node (lf 112710479093899) (lf 16174620817) (lf 123709890863261) (lf 3424615)) (node (lf 954862087519248530) (lf 4228309039) (lf 1925227) (lf 131951596797976)) (node (lf 10537361555) (lf 14027432139) (lf 16577650871) (lf 138550143057966)) (node (lf 30239724199943) (lf 12617996333166656897046) (lf 3195173) (lf 30239724199943)))) (node (node (node (lf 89070240874630) (lf 11342766217) (lf 123709622509769) (lf 3359035)) (node (lf 96217938927759) (lf 7852171315) (lf 15101264080) (lf 3277173)) (node (lf 100615985504407) (lf 47834057990151) (lf 110016824868412175078228012) (lf 100066161770526)) (node (lf 1302559) (lf 53331750412361) (lf 778303) (lf 131953878499386))) (node (node (lf 13356032135) (lf 129205167055019) (lf 14161633435) (lf 3244363)) (node (lf 114908697043081) (lf 135252212596902) (lf 57731273482279) (lf 83572547584016)) (node (lf 1253401) (lf 14027399367) (lf 62129722695761) (lf 12482723875)) (node (lf 18144022470673) (lf 1080987069898621072) (lf 3449251) (lf 123159664394326))) (node (node (lf 10403029131) (lf 11745419407) (lf 15101305045) (lf 3539287)) (node (lf 12013756563) (lf 12550758555) (lf 62129454243881) (lf 85772107743256)) (node (lf 1269787) (lf 13758980235) (lf 2007157) (lf 16912769148)) (node (lf 1466531) (lf 14295916693) (lf 3522841) (lf 16107044965))) (node (node (lf 43431850270731) (lf 32439284441139) (lf 6510338127) (lf 3342697)) (node (lf 17044108140551) (lf 614467) (lf 1630362445917274154) (lf 10940022812)) (node (lf 10671579283) (lf 14832771277) (lf 16510779624) (lf 117659958689846)) (node (lf 88858040197222780681601030) (lf 119311441748119) (lf 3309867) (lf 88858040197222780681601030)))) (node (node (node (lf 4764852231) (lf 15637749897) (lf 119311441666201) (lf 3522875)) (node (lf 783705509597364358) (lf 16443154611) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 118209782161559) (lf 98531217821732469624815622) (lf 139104396091597) (lf 117658348077086)) (node (lf 17044242358287) (lf 62128917192781) (lf 8658067569) (lf 15435874371))) (node (node (lf 84122371432583) (lf 1053944579064422562) (lf 14765605018) (lf 3457359)) (node (lf 1812127763) (lf 31339772813337) (lf 1612345848116068390) (lf 95667175669776)) (node (lf 31337759285257) (lf 15638077641) (lf 1657395039200706640) (lf 14362001443)) (node (lf 53328528793617) (lf 5839151123) (lf 3383707) (lf 128657222615126))) (node (node (lf 13624270987) (lf 1071952929991475342) (lf 16980353237) (lf 3408225)) (node (lf 15944596496403) (lf 2072763) (lf 132506789404873) (lf 100065759117336)) (node (lf 32437539397651) (lf 1679437) (lf 16980549845) (lf 11677581358)) (node (lf 1482915) (lf 16443482325) (lf 3522845) (lf 128658296356966))) (node (node (lf 43432789811215) (lf 3959873587) (lf 6375989279) (lf 3244397)) (node (lf 47832447000599) (lf 1679561) (lf 8781713157805590528170) (lf 10469621788)) (node (lf 12550627475) (lf 14832738445) (lf 16376463576) (lf 126456051843126)) (node (lf 127005875314855) (lf 1108004270019068054) (lf 3440943) (lf 127005875314855)))) (node (node (node (lf 10134560903) (lf 58827831877675) (lf 14564368537) (lf 3195205)) (node (lf 9346855575561) (lf 31339772796967) (lf 860261) (lf 3506557)) (node (lf 100615985488007) (lf 117661167575174) (lf 16175194347) (lf 126454441230366)) (node (lf 86441664369572064459407374) (lf 132506252353741) (lf 3187075) (lf 14362001486))) (node (node (lf 900812294115631238) (lf 1433647) (lf 68725987057749) (lf 3277139)) (node (lf 5570453523) (lf 1531963) (lf 131407143297191) (lf 9664315408)) (node (lf 84122774184073) (lf 15638012041) (lf 16175145169) (lf 1876131)) (node (lf 53328528744465) (lf 117661972979858) (lf 3490065) (lf 126458870415456))) (node (node (lf 7453250302387237781643) (lf 1974447) (lf 16980353181) (lf 3539297)) (node (lf 86321931657363) (lf 138550948823196) (lf 16175145161) (lf 123155503644696)) (node (lf 87421711769747) (lf 6241787981) (lf 2023639) (lf 15369355310)) (node (lf 125356406538402) (lf 48934106587159) (lf 3473695) (lf 138554169589866))) (node (node (lf 43433863536651) (lf 100617462112403) (lf 106390194929471084095537232) (lf 3457393)) (node (lf 30238650327047) (lf 1876173) (lf 1941613) (lf 15369207836)) (node (lf 10478164982626875818004) (lf 43435743043599) (lf 14020102025498824900700) (lf 12482797626)) (node (lf 6715398561535624495238) (lf 53332287348821) (lf 3359031) (lf 6715398561535624495238))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8e1c8846f0701 0x19923f2c3350605 0x1a8c2ec46658d46 0x1f9e34985f68bb3) (w 0x105c18147e98cce 0x17ce35185f28fd7 0x16de2db86a10b21 0x1a823f6c6a30ca9)) (q (w 0x1fbe2c886550d46 0x1a8c30747f1890a 0x19a62d886688c1f 0xd9c3f247f38972) (w 0x1a84351867a8feb 0x1fe62c885390fef 0x19da3fdc5b50bc5 0xbd428786210d22))) (q (q (w 0x16fe32e85be8a1f 0x90a310c22f04ad 0x17cc33d467783d2 0x1ffe35585908ffb) (w 0x178c2c885b50d59 0x17e434085de8bc7 0x200e08681a89003 0x20161ce81bf0909)) (q (w 0x102403c2230489 0xcd41fc48098042 0x3c40ce480b865e 0x1502406c2e9036a) (w 0xf243fa480f8a22 0x10d4408c48b091a 0x20562298813886e 0x1e4240bc4190ae9)))) (q (q (q (w 0x165240cc2dd05aa 0x4440d2481b8ac6 0x207e08881a8903b 0x2086386881d0eb1) (w 0x69408781110edd 0x209639c800e9047 0x1d443968091001d 0x20a632e865a904f)) (q (w 0x15da415c6810c6d 0x20b625384ab084a 0x18e2417c3a3091d 0x20c62fd86398cba) (w 0x1c42419c5af0c05 0x1a74308483585c2 0x3a41cc5db106f 0x1cf4007483b8e9e))) (q (q (w 0x20f6398800e8e7b 0x17ac17a85ab0c4d 0x1a9e3538590907f 0x210623284610605) (w 0x17e2206c40d0fd5 0x210e12387eb8b62 0x21163d0846d0f3d 0x211423784730f5d)) (q (w 0x1c5423a879e908b 0x11dc2398716908f 0x1cfc0074847908e 0x3a425c3031093) (w 0x213e0b7884d82e6 0x17fa428c4730e72 0x159c15845ff8d46 0x12a4255858890a7))))) (q (q (q (q (w 0x123421887f510ab 0x1a4c324485788a6 0x1916351864490b3 0x1aa242dc72d001d) (w 0x17e62c885f90d02 0x43c0a1485d848e 0x17f62da85fc90bf 0x18d2327c64f048e)) (q (w 0xe1c1f4886190b2 0x219622d830290c7 0x1952433c2770551 0x1a7434d48698c8a) (w 0x16ce2d985e090d7 0x219a2f0c4190ae1 0x1a5c2f3486785c2 0x77a436c1d30c12))) (q (q (w 0x21c6169886f84b2 0x1d42439c44f0605 0x1da43ba872d10e2 0x1ce443887588e5b) (w 0x77a438c7830f66 0xbd243ac7b30e72 0x1d3c0ef48778c3a 0x16ac2f5474f8faa)) (q (w 0x1a242a545ab83a6 0x191e32385eb8b5a 0x69243cc091034d 0x21f60b6887b820e) (w 0x21fe0e581cf0569 0x1802440c0910355 0x180615482c5106e 0x9dc162488384ee)))) (q (q (q (w 0x221e0b781a4910b 0x11b424148898232 0x18ce35186329117 0x22363dc84d50f69) (w 0x91c301c7e70c05 0xa6c10a81de8fcf 0xaba447c5710aea 0x223c448c1cb039e)) (q (w 0x20b62128561105a 0xa641ec818b01cd 0x224e14982ae911f 0x2256448886f04a2) (w 0x122c44bc0c1111d 0x1d4a44cc14d0296 0x1c4244dc70d05ca 0x226e44d82eb05c6))) (q (q (w 0x218e38b88630e29 0x22440fd889310dd 0x30c0c280e690df 0x22640d283d50532) (w 0x131a448c10f10be 0x95a44cc1fb0a52 0xe1c3cf489d83f6 0x16c4324863707d2)) (q (w 0x6742ee85df0b5e 0x1ca400745af90c6 0x159c43f800e8bbf 0x192639a800e8c6f) (w 0x63239ac4950e41 0x20040ce486388ba 0x802400c2eb048e 0x55438042018396)))))) (q (q (q (q (q (w 0x1aaa43fc78b0e3e 0x178c0ce46ab8cba 0x129c255856e913f 0x16c62d8867e9143) (w 0xdc428e467f8a72 0x1a8c33848a38952 0x229611182c68ce3 0x1a1a345c6930d15)) (q (w 0xda41aa46878d46 0xc0a351c4350876 0x5d40d348a78776 0x48408d800e9153) (w 0x22b6254851a9157 0x69c06481211099 0x46c443484d8352 0x22c63018248915f))) (q (q (w 0x1672459c23905a1 0x42f288b58d2a 0x87411288b783a6 0x22ee34e86889173) (w 0x69245ec11b0349 0x15743da48bf81d2 0x88c12448c18abe 0x231608c81a49187)) (q (w 0x39a463c55f1089 0xcf401f48c987aa 0x167c2ce8000867b 0x167e0b281a68b3b) (w 0x220a465c23b04ad 0x21ac33e488383d2 0x233613b82c28cfb 0x7a430a87eb0485)))) (q (q (q (w 0x5bc39e48cf8586 0x234e34e85f491a3 0x9dc15248d58c22 0x72c0e6825691af) (w 0x164c46548d98b26 0x1c42648cb91b2 0x1dc4237876c91b7 0x163c13b82c891bb)) (q (w 0x16d62da861691bf 0x126230bc1e90971 0x1a62470c1d1094a 0x239616288e38c1e) (w 0x9b413b82d10f09 0x15402b84fc91cf 0x1c6423b87a091d3 0x23b628884f491d7))) (q (q (w 0x1c52477c54f0a91 0x23ae475846f08e2 0x237a478c54f0b11 0x84c0a548f38c22) (w 0x23de288858891eb 0x1dba47cc33f0aed 0x153247dc5610abe 0x1540d348fd84ee)) (q (w 0x157424c48ff80b2 0x115e22b88648933 0x1a22432c25f0e45 0x13fc478468991a6) (w 0x5dc21a48d38a8e 0x19d6340867491e3 0x95c106802b0405 0x16412b42038b26))))) (q (q (q (q (w 0x240e2c988cb1203 0x19ca398c7311099 0x11bc32446738d3a 0x16d4161484d8e7a) (w 0x1ff63fe8244920b 0x23ca483c17505a1 0x1e9a479c5f50b5a 0x18f2484c7bf08de)) (q (w 0x1a54316463d8d2a 0x1d5c04986488c5b 0x6a40d2805302de 0xb440e688b28d2b) (w 0x242e28085849167 0xfec1fb83310641 0x243e2808536921b 0xc0a333c6930ccd))) (q (q (w 0x1144218469388a2 0x244e1e883029223 0x10d248ac16f0355 0x103c181491786d2) (w 0x180c12149198812 0x246e21083028c07 0x247627d852511c1 0x1a4a48fc3cb0605)) (q (w 0x234c2754921889e 0x132c2a7856c91a7 0x249610a85749247 0x9aa369c6d3001d) (w 0x104059492783b2 0x1872020c08b04c6 0x187617a8001116a 0x36c06b80350062)))) (q (q (q (w 0x22d60dc813b027a 0x9be1378275116d 0x122a0eac1d5001d 0x24ae21589298822) (w 0x15d2496c3a30605 0xcdc181492f8b26 0x122c228892f094e 0x24ac0d283ef091e)) (q (w 0x22c0d343ef8776 0x14840b983ab1257 0x46c19783211096 0x164c1fb848f07e6) (w 0x22aa498c451089e 0x10ec0d281a700ae 0x24c448c873f109e 0x212a39fc3ef08a2))) (q (q (w 0x16c0b783350812 0x10d4246848b06ce 0xfbe1f7873f0862 0x6a4014841107f1) (w 0xfbe2c983ef0242 0x1cfe247836f0915 0x12d4425c4cb0add 0x69c06481a8909f)) (q (w 0x1ecc23987a49263 0x2b4247891b1267 0x113c1aa8527012e 0x33421d843506d2) (w 0x240b781a5034e 0x74a056c3ef000a 0x17d41224369907e 0xb1c30885ad107f))))))) (q (q (q (q (q (q (w 0xcdc2ba49358446 0x108449cc48f126f 0x9dc3b6493b8b26 0x1844162826d056a) (w 0x164c2c785f50b5a 0x7a4159876c8b5b 0x88c3d485250f4e 0x163c2d68245048e)) (q (w 0x6840a7806d0b26 0x1d5c01381750f02 0x5cc05686490126 0xcd424545ad88e6) (w 0xf4c2c44611891a 0xd9c1df8430927b 0x12341d5893f85fa 0x250e1e484309283))) (q (q (w 0xe7c28f830306aa 0x20940468940928b 0x204c0b98945015a 0x24cc49d848d0916) (w 0x24cc40985ad07de 0x24cc49d892107de 0x11cc3db45ad87de 0x11cc3ac493b8f52)) (q (w 0x11cc3d549418eae 0x2b449f49458f72 0x1dba49fc3ef091a 0x1e0c3da811f1106) (w 0x53c2c7847310a2 0x106c181488381d2 0x12342458335127e 0x24ba49fc3ef1266)))) (q (q (q (w 0x7a43d3842109b2 0xc0c3b682770c02 0x163c3248781023e 0x5d40b9814f015a) (w 0x16b40d480e9034e 0x114422783ef1266 0xcdc247492f927e 0xc0c24d84c50676)) (q (w 0x1ce4015802d0a4a 0x24bc23988511106 0x69c0ba81a90b26 0x113c1f789330b5a) (w 0x239239cc93f08a2 0x1dbc441c58504ee 0x1eec3c1811f0a02 0x163c2c5847310a2))) (q (q (w 0x220c3b648e5829e 0x1e043d6811f0a02 0x251449d88e50c92 0x1ce44a085230a4e) (w 0x5d449f843d08a6 0x69c0d4814f02e6 0x162c1f780ad0b5a 0x180c15440ad8b1e)) (q (w 0x1ea423787c087df 0x180e198831e8b5b 0x1a0a39cc39d0909 0xd3421b48838cba) (w 0x1d435c445b88b6 0x245c21d48e58ea2 0x24be13f82b0922f 0x120249fc3a10919))))) (q (q (q (q (w 0x10441fb49418fde 0x10c402d8354928f 0xdd428d4949886a 0x252e28084ea8a37) (w 0x21a61f488690909 0xc0a4a6c55d0add 0x246a4a7c423083a 0xe7c496491b8836)) (q (w 0x146e28d8540925b 0x254617281550331 0x254e35781af0d9d 0x196a4aac51509e5) (w 0xe6c298465b9106 0xe442984883899a 0x12141c8876492af 0x256e106820092b3))) (q (q (w 0x19324aec1b50da9 0x1aae1f485910d56 0x25024afc6a50b21 0x1a743524961888e) (w 0x1a962c8869b8d36 0x50a313c62705e9 0xba43a84037806e 0x1a843f6847e92c7)) (q (w 0x193632e864c8d43 0x1a6e2c8869b0b09 0x1aae08182e90d55 0x1ab23f6c0e907d1) (w 0x164416489658b6a 0x181630d860492cf 0x25a62c882a50d5a 0x25ae1f9802d07ed)))) (q (q (q (w 0xaa24b6c08d0d6d 0xc841f9496f8c0a 0x1044244432192d6 0xac4015820092e3) (w 0x40c0cc4973855e 0x1fde3fb859092eb 0x15d24bbc2d71135 0xbc18f497989b6)) (q (w 0x15b24bdc4c10986 0x2574386497d879a 0x3c455810b12bb 0xd3448847298e52) (w 0x244610884e49157 0x134a312c62505e9 0x134e25984b90412 0x16424bfc4110641))) (q (q (w 0x9a435b46a18d42 0x10ea4c1c1b71303 0x25942c8498582f2 0x261e08182a492cb) (w 0xb124c4c2e10ea5 0x258c386496592ca 0x262e18687e292c7 0x20224c6c0770335)) (q (w 0x73c144420f841e 0x7fe0e581fe8513 0x126a2adc4ab0ab5 0x73c143449b83a2) (w 0x8d60e68234850f 0x8ea11bc1cd046d 0x73411c423b839a 0xa160e782848473)))))) (q (q (q (q (q (w 0x139228cc4a90a31 0x12a428e44e5894e 0x20262b288988a3b 0x8aa24cc1d10931) (w 0xbb418b422b838a 0xd2e177834a862f 0x13421a4c2ef0691 0x128c2aa44d1893e)) (q (w 0x7be0e181ee8aab 0x8a21dcc2f10771 0x70c0f84229838a 0xc56176831483e3) (w 0x203224bc1c9092d 0x166c402480d88e2 0x80e46c8202900b 0x25e239cc59b0e71))) (q (q (w 0xba44ba48998aba 0x22562c9889491b3 0x22e2300c2e10c01 0x11b443448b9838a) (w 0x16be42385ae90d3 0x22d3c5a70001 0x168400045a98b52 0x168e2d180008b43)) (q (w 0x74a000c5a50001 0x179c0e945a58bca 0x74e2f481d28bcb 0xbd22f3c61f05e9) (w 0x18ac19642f58c46 0xf1e32183c6865b 0x16422f4c6ad0b21 0x1a742e945918d52)))) (q (q (q (w 0x16f634085bc8ba7 0x1702196c65d0659 0x186c2e745c18c36 0x175e30d85d68b9f) (w 0x17922d0c6970b41 0x1a5c2f345e58d2e 0x168e34885a28bcf 0xbd2000c6790001)) (q (w 0x194c2d342f58cf2 0x186e32986248b4f 0x17c22e2c6190b89 0x186430645f18c32) (w 0x16a630c85a88c1b 0x3a0e5c1cb001d 0x74400741d783ae 0x7060e0800e83a3))) (q (q (w 0x3a0e6c1cd001d 0x1c2c00741cf839e 0x187e3a1800e8c33 0x3a311c74b001d) (w 0x1d1c00746258dde 0x3e35a800e8c57 0x77a003c00703bd 0x340ef400b8016)) (q (w 0x12741798496801b 0x125e252849a83bf 0x21ba24dc47511b1 0xb8c452449d8aca) (w 0x194e23a86aa8c87 0x19760058007039d 0x22ca33cc0cd0561 0x14da340c00901a2))))) (q (q (q (q (w 0xd3c11c46918fee 0x69a34bc43705a2 0x14842ca469d829e 0x1aae45685408d53) (w 0x67408080fb0b51 0xa401681a88d5b 0x1340c646b58c06 0x392377c161034e)) (q (w 0x6940c680c10532 0x1d0e233893e8e17 0x16023a3c0550471 0x177a3a5c5370cfa) (w 0x21be005800d000e 0x1d8c3b285010d35 0x146e26a851a8d37 0x10d2348c5010d21))) (q (q (w 0x22961f3814f0762 0x662456c3670861 0x165246cc7ff0b66 0x1a942c149758a4a) (w 0x263e07483ea8d4b 0x177a439c75f10e5 0xfe24c8c11f0232 0x15942ca499381d2)) (q (w 0x122a4cbc521132b 0x14944ca487390e6 0x266e04681a89333 0x28a4cec175086d) (w 0x16c2ef41338266 0x25ac21884350192 0x26324cfc3bb07ee 0x47c0d445e38bc6)))) (q (q (q (w 0x1b407481a89343 0x142c28483689347 0x22fe0a788be8a13 0x26960b9816f0bbd) (w 0x21ca3fbc7f70a61 0x21ce3af83030836 0x14ee4a4853b12f9 0x25f62ab85190b11)) (q (w 0x10da4d3c14f0869 0xd0c21849a9829e 0x18e41f583810762 0x26ae35387ff10b2) (w 0x19e24d6c14f0935 0x18a418b467981a6 0x21be3af886e862f 0x1a824d7c0830c39))) (q (q (w 0x4441fb49b18722 0x26d616e86f09367 0x85c0a549b78362 0x24f61e8893c9373) (w 0xe224ddc1df0a91 0x26f618783e90026 0x26fe1af835b0701 0xe0402380130b51)) (q (w 0x6f44c049c1870e 0x23406685de9387 0x10d421b81a500ae 0x98c43749c5834e) (w 0x6f435b89c785b6 0x151c05f83b89393 0xd3427940bf8a92 0x5a42ef49cb8a26)))))))) (q (q (q (q (q (q (q (w 0x27362188437077a 0xd2a4e7c2d90015 0x27461c38381008e 0x2572407c51f101d) (w 0x1ca63948121022a 0x25761b1835b09d5 0x692337c5ab0cdd 0xd4c21b49d382ea)) (q (w 0x132419984c293ab 0x276603e861c93af 0xfe24edc56312e9 0xa1a4eec563063a) (w 0x278616889df8526 0x278e19a833b101d 0x279621b80d1077d 0xbf4228834d1156))) (q (q (w 0x279e4a7848a9157 0x12324f4c0cf0561 0x34c34049eb925a 0x27b618683e88d03) (w 0x225e0a588970299 0x27be4f584090915 0xbdc29084d70d55 0x1aae1d8854a89af)) (q (w 0x10da4f8c343086d 0x2406889f386aa 0x27b2068c949077e 0x30407349f581d2) (w 0x222a060c14b029a 0x15742ca488b9052 0x26024fcc51f13ef 0xec44c749818726)))) (q (q (q (w 0x1d4a4c7c435034a 0x263c0a78175110a 0x20dc2ca85610ea2 0xc34353895f10b2) (w 0x27dc3b0498f8e1a 0x25d24c7c51f131e 0x268c1c349fb8aba 0x27ec3b0830d1356)) (q (w 0x1d941c885911056 0x263e386875b131e 0x6940d4808d1349 0x134c2a183eb01d2) (w 0x186c2c186b70cda 0x1004241838d0726 0x199c435882907fe 0x257c3ff894110b2))) (q (q (w 0x27e43b0830d0d4e 0x1c343aa875d0a5a 0xe4444587fe9347 0xc0a445c9a30eca) (w 0xfa222cc45d08b2 0x1b4074838708fa 0x1bc40b281a7034a 0x164442c882b1386)) (q (w 0x27e43b0830d0d4e 0x1d9c21e888b0e1a 0x13cc1ba851c88bb 0x6a408689a49117) (w 0xc341c3806d034e 0x20ac36a89fb0ec2 0xe444d885910806 0x263c21e845d0eca))))) (q (q (q (q (w 0x165222ec70d0eb6 0x268e2af898f8a3e 0xfe24fcc12113b9 0x229c2ef831b0242) (w 0xef41a6831b86a6 0x1bc40b28435086e 0x120c242844707fa 0x1d941c887ff1052)) (q (w 0x1d9c386875f1346 0xd4c39448a78abe 0x25b24fec437034a 0x48437881a9037a) (w 0x229c4fe89a502ca 0x1fbc24148a78e1a 0x263c3b283910fdf 0x1d64453843d0abe))) (q (q (w 0x1ada4b6c75b08ba 0x1ca436a808b037e 0x1c340d28821034e 0x25ac4d249fd8eb2) (w 0x26c41fe89fd0856 0x10f44b6898f0eca 0x11743ac855f114e 0x21ba22ec70d0eb6)) (q (w 0x229e47b855904ca 0x23de4e8862d10ed 0x262c200830d06b6 0xc6a4b6c3c50722) (w 0x10d421b845b077a 0x9ec2a5431b8ebe 0x11c317854f0b46 0x1f8c1c389d10ae2)))) (q (q (q (w 0x1d4c1fc83b1060a 0x5d4090896b088a 0x26940b280110de2 0x25b43ac855f0636) (w 0xe44241848507fa 0x20ac41488a70eca 0x1a9c2c887ff0d16 0x1d543ae89fb0ec2)) (q (w 0xc6e273870d0e4e 0xc6e18d89c91369 0xe443b284df101d 0xec44b454b8716) (w 0xff435b86d50c5f 0x203e23f81bd0376 0x1ffc414854b0906 0x10f422b845f0de2))) (q (q (w 0x1d6c3af845d0636 0x11762ae86a88637 0x1a422a5c1650349 0x1174453c7650722) (w 0x13aa4dac7670ec6 0x5944e2457d8afa 0xd0c2be8546938b 0x59421a84370762)) (q (w 0x1d924ffc4470de2 0x280624183911302 0x1a2c339882913fe 0x1254353895f0ffe) (w 0x1d8c38689b50ec2 0x46c3ac49b58ece 0x94045830d0bbe 0x19b40d281a709a6)))))) (q (q (q (q (q (w 0x1d543ae843f0c36 0x1adc1c68391071e 0x100c36a4a038726 0x177c08d81070eb2) (w 0x6940d380250116 0x1d9c5018941140b 0xe4c35b86a70cce 0x10cc1e7870a9407)) (q (w 0xd0c02686ef1042 0xe1c1c28097061a 0x69c502806d004a 0x20863868165034a) (w 0x26d618d89b50eb5 0x1adc4e189c50de1 0x1c341c883930eca 0x28163488764938b))) (q (q (w 0x27143b3845d0ec6 0x1bc44e1869a940f 0x20a44ff847f1042 0x1ffc34586731056) (w 0x1254353895f0b22 0x1c344e28a070ec2 0xe1a410c7670ec6 0xc140d389c580da)) (q (w 0x135437884c102ca 0x1b40d349ff9386 0xbc1c389a5140f 0x132c26184c1060a) (w 0x27fc3b285010a62 0x26d24ffc82b0b62 0x208618d875b1042 0x16224dac02f03fd)))) (q (q (q (w 0xec42a789490a2e 0x234a504c54d0a92 0x10d421b83b10686 0x9dc4d0875091a7) (w 0x5d44d28753011a 0x1a2c3398a0911a6 0x1d8424a86a712be 0xe4c3b286b708ba)) (q (w 0x13024d0c7630722 0xe124dac4c3136a 0x281e21b8343140e 0x282608f81fd0565) (w 0x1d4c50488850ea1 0x281c0a78175134a 0x257c2c888371056 0xc343ac4a098aba))) (q (q (w 0x78401784b907f2 0x1d442b0811f056a 0x1d4c162826d04ee 0x5d44d283fd1417) (w 0x234c2428a0d829e 0x1a2c41b86731052 0x1a9c4af87ff0cce 0x26845048761092a)) (q (w 0x272437849a18ec6 0xe4450389c982ca 0x20ac2ca85210eca 0x281e2ae870d0b22) (w 0x1a2c33989c911a5 0x1d8424a86a712be 0x1d6c41089a1140e 0x208618d87630e1a))))) (q (q (q (q (w 0xe443b285210a35 0x1a6a28dc75f0716 0x20a424189ff0a42 0x1d8c38685910ffe) (w 0x1d9c21e851b0aba 0x5d450589a49343 0x283450149a5829e 0x1a9c33384831282)) (q (w 0x1ffc414895f106e 0x27f44fa81a49393 0x1d944e186f102ca 0x270e386847d0722) (w 0x27f40d3830d1389 0x11fc1fe89a50e1a 0x20ac41489c91386 0x1ffc42c8667106e))) (q (q (w 0x1254353895f0b22 0x1d8c38689a10ec2 0xff42ba470d887a 0x165429087651362) (w 0x28024d0c55d09b2 0x26963ff8829087a 0x20a44d289c3101d 0x1d8435387ff10b2)) (q (w 0x115c22f86f11342 0x125c410843d0e1a 0xc6e3ad875f0636 0xfaa386c3b10861) (w 0x2762407c3b701f6 0xe241d9838f071a 0x26f440783e50702 0x102c1814821861a)))) (q (q (q (w 0x25b424149a1882a 0x26ac1c38195090a 0x164441584e7061a 0x6561c887ff1052) (w 0xff436a81b50909 0x16411a496d8832 0x10fc1ff847e937b 0x1304198897a9387)) (q (w 0x109c20f830292f7 0xec44d3849a883f 0x194c4d583eb08fa 0x16542b087510206) (w 0xc340ca87650a3e 0x1a9c42c87550eba 0x14e20cac7ff0b66 0x16442d885750996))) (q (q (w 0x157c4c787650722 0x263c3b2839112da 0x1d6c0ca87590abe 0x1d843ff88290636) (w 0x1f44d7419593f6 0x203c410838907fe 0x20861c6838f061a 0x25b626a855d0ae9)) (q (w 0x15fc4d3c54f0add 0x1f922bfc43d09fe 0x15023f2c3d106de 0x195c43587e50afe) (w 0x26044b683fd08fe 0x1d9c3af855d09aa 0x15d22bfc51f087a 0x11f444f498189be))))))) (q (q (q (q (q (q (w 0x20841f4837b86f6 0x1d443ac8103061a 0x1d744c785610abe 0x1a9c42c87270eaa) (w 0x15fc3b085911056 0x11f44c1848288fb 0x11f63ff8829087a 0x15d2289c5130a81)) (q (w 0x156c2b8457f89b2 0x1b543178458935f 0x6dc0da86f10d6e 0xff441484830362) (w 0x1d941c889b10ffe 0x10f43ad875f08fa 0x10c223ec31b032a 0x26dc242462f93ca))) (q (q (w 0xff41c887ff1052 0x27262658574938b 0x117c37881b11349 0x1d6c23e8195134b) (w 0x59c21a41958636 0x27341a785df077a 0x1d9c4b688a682cf 0x59e0b386f088fb)) (q (w 0xc743b38941088e 0x148424b84d50982 0x106436a81b50aba 0x148426a897b1342) (w 0x11f41fe855d0ebe 0x1d8c4538763092e 0x1f42ce431d8ece 0x11f644f88d90176)))) (q (q (q (w 0x1ca40d8800302cd 0xd5c2a8887708fa 0xc0c07485470a9a 0xfcc4cf83f90762) (w 0xc3418883090eb2 0x15d426584b3060a 0x1d543ae875f1302 0x199c24a87670e4e)) (q (w 0xc743b086a70d16 0x20820b3c7630eb6 0xc341f489ab06f6 0x157c3a887590206) (w 0x1d543ae81670ac2 0x1ffc32686390e4e 0x59e3ad831d0ec2 0x2fa184c8a70ec5))) (q (q (w 0x134c18683790afa 0x186c43b866d0c7a 0x25041c7838d087e 0x16dc32a8495090a) (w 0x19cc353868b0cce 0x59c1fe898312be 0xc743b083090a5a 0x1d6c3aa875d0ece)) (q (w 0x59e0ca87630636 0x135444c89971369 0xe0218ec55d0a42 0xc3432686391042) (w 0xc344e484b286f3 0x151c49184b286f7 0xfdc1fc83b1060a 0x234c0a788d901d2))))) (q (q (q (q (w 0x1a2c333837b0eb2 0x12544af86730d4e 0x1d444d6875886f7 0xdec2b0855f11a6) (w 0x1a9c34587ff0b66 0xdee24a895f0ce6 0xc7618e87611306 0x13fc2c4855910dd)) (q (w 0xe4426584db0a62 0x19ec3ad855d0aea 0x125c0b3831d0eca 0x6543b185b70636) (w 0x26dc1bd431d8eb6 0xc6c3ad831d0ec2 0xc760b381950ec6 0x10c428b87f50a81))) (q (q (w 0x25ec1f689a10816 0x157429084d50982 0xfb62ac856e86f7 0x1d7c1bd89c50ec9) (w 0x7bc2d385ec86f7 0xfa41a382090032 0x12cc25c880f0ca6 0x1d543ae830d06f2)) (q (w 0x6632684950e4e 0xe3c2d483c10c4d 0x3bc075807d0a8e 0x66c2a784851282) (w 0x1d742c489b711b2 0x16dc32a87270eaa 0x1a9c34587ff0b66 0x6d428b895881df)))) (q (q (q (w 0xd5c36a814f01de 0x1d644d0841911a6 0x199c34586730032 0x1ffc353895f0caa) (w 0xdec3b084950b6e 0x1d7c0b3831d07fa 0x1d8c24b831b0eb6 0x25b450240ef832a)) (q (w 0x59e3b387630a36 0xffc30d866d09a5 0xde400c83450802 0x1c9c3aa875d061a) (w 0x3a423e4019892a 0x21dc182831107f2 0x132c1ab838f0966 0x15d418184830aa2))) (q (q (w 0xf2c0d885470a9a 0x116419086f10762 0x643ac855f1302 0x14b432a86670d16) (w 0xc242db87ff0d4e 0x1d7c0b38761092a 0x1d8c39387550eba 0x1a820b3c767087a)) (q (w 0x7be1fe843d0a36 0x6436a84190eb1 0x25044d88667036a 0x7bc3b087ff0d4e) (w 0x10f43b1816707fa 0x1d6c0ca80ef134a 0xd344aa40198636 0x145416784fa81df)))))) (q (q (q (q (q (w 0x620b3c34d08b6 0x15742bf41958916 0x20c2d4863083df 0x203c1c389d100fa) (w 0x24e44394209861a 0xc2600c819508a2 0xd0c1c0838b091d 0x1d64186882f1116)) (q (w 0x238418485930abe 0x7bc3b087ff0c72 0x640ca845110e6 0x1d9c417869a83df) (w 0x6542288873087a 0x122a0cac1ef0032 0x640ca81ef88a6 0x18bc3fa848c832b))) (q (q (w 0x1144188c41b0613 0x10443af831b9236 0x156a00cc019032a 0xbf443941958536) (w 0x7642ad431d85f2 0xd0c27d437989ca 0x102e496851286f7 0x15c223ec0f10331)) (q (w 0x135410045138aae 0xa3c2aa451789c2 0x15c2147c5470a9a 0xc0a28dc5470a9e) (w 0x6f4241454792fa 0x153c2bb4555873a 0x15f632d85368aaf 0x1ada22cc459086d)))) (q (q (q (w 0x179c314457f837a 0x1a6e16d886e8bcf 0xc0a350c1030339 0x144628889e3127a) (w 0x13f2054c0a9007d 0x89c2784729846a 0x7fe10681fe901f 0x146a410c5610ea1)) (q (w 0xdc428c451b8762 0x196c29c43718b12 0x68a28cc39d0e72 0x114424641a382be) (w 0x21ce228891a8cb7 0x18ba00cc0190ead 0x229e48d841108a2 0x1232469c26d055d))) (q (q (w 0x15642b8492388a6 0x2556270869a927b 0x15da4acc2650d35 0x2554132886f0ab2) (w 0x25ee169875292ab 0x123c24684211081 0x260e2da82c692fb 0x1d924cfc55f0b29)) (q (w 0x16643b3859b12b2 0x11444f549598032 0x1d944d2c91b0836 0x1d9a4d5c75f0b2e) (w 0x25643ad89ab1246 0xd9c31749ad8032 0x26de48d84110836 0x26ac3b38453135a))))) (q (q (q (q (w 0x643af89590eb6 0x1d944aa87669357 0x1d6a4aac59b0b32 0x26ac00c8955091e) (w 0x24b4227848a92ab 0x16642cb875b0eca 0x26ac00c875f0ece 0x25643ad401992aa)) (q (w 0x26ac0f7801892ab 0xf5c0ca401992aa 0x5cc0d341ef8ae2 0x177c4acc08b12ab) (w 0xabc15881fd0232 0x1d4c44d82e10ea2 0x21bc13582d30526 0x15a419d821509ca))) (q (q (w 0xf4c2ad49ab8032 0x16524e2c56f135b 0x15f439c49c98ac2 0xd0c4c5457d873a) (w 0x15bc1708820939b 0x2766169829b0ea6 0xabc15981190511 0x226c17087510ac2)) (q (w 0x6f437849e38ea6 0x1d84266850893cb 0x160c4fd85530aa2 0x16c443587630a72) (w 0x15f432c86570a02 0x1bc422381bd0902 0x278c35b82d5073a 0x21bc102820d04c6)))) (q (q (q (w 0x163439387550eba 0x27641fe87670eca 0x16343a547278032 0x26ac393875a8e97) (w 0xdb61b6806a8e4f 0x25ea3aec2150aed 0x8543a8886f05c2 0x1d862b885770ac2)) (q (w 0x195c43585830a9e 0xf3c21947638b1a 0x177c377805701ca 0x694462810f004a) (w 0xb842cf81650ea2 0xb5416c87531136 0xf3e21e84470de2 0x1d8a4bdc299028d))) (q (q (w 0xb544f24763879e 0x1adc1ce89e30906 0xa6c437820d04c6 0x1d8c00c858d0ec2) (w 0xf3e3b28019079e 0x1d9a3b0c5610ae9 0xf3e393875b079e 0x1bca393c41307f1)) (q (w 0x8bc1684763837a 0x8ce11982d08ecf 0x46c36b84030edd 0x56c2d449ab820e) (w 0x118c18149d982b2 0xa4c16849e388ce 0x34005885a93cb 0x93c0ff49f58eea))))))))) (q (q (q (q (q (q (q (q (w 0x1c4fa41ff804e 0x1a4e1e8869293fb 0x246a4ffc23b04ad 0x69a205c41b0816) (w 0x8bc1aa4a0182c6 0x280e16889170876 0x27d24fec77513f9 0x100c47d49f585b2)) (q (w 0x281e16c89fc940b 0x632504c2d313f9 0xe5435c406b80d6 0x78412b4a0b8ef6) (w 0x283e24b84c8941b 0x1baa508c8c70b29 0xf5c2b84a13837a 0x190c471890a942b))) (q (q (w 0x115e22b84348c87 0xde62ba83790ae1 0x1c42471c4ff0a6d 0xf4421a4a1785ae) (w 0x286e2fe82449433 0x1ff648782230ff9 0xc0a50ec16f0875 0x46c48a4a199432)) (q (w 0x287e090873c922b 0x2132510c0cb039d 0x6a40d3812102e6 0x245642288eb122a) (w 0x24404988af1099 0x288e42288eb122a 0x2132512c22d13c1 0x289e475817302de)))) (q (q (q (w 0x165250cc9171431 0x7ec1594a298a46 0x7340e582569457 0xa8e13b82a2945b) (w 0x2342517c2230f81 0x28bc3c248d182e6 0xec424988fc945f 0x2372518c43b09fa)) (q (w 0x14943df4a33856a 0x1a1c1238a3103d2 0x288c3ad858f0be6 0x13ec1ca88e28be7) (w 0x149428f88e10f86 0x17cc33d85950b16 0xb0a2c5c7a1118e 0x88c2f9c24511aa))) (q (q (w 0x163c2c585ad0d0f 0x1e144738a230eb6 0x15404586c313c2 0x48408d884d00ae) (w 0x21140d2812311ba 0x22e475891500da 0xb2446f826d1465 0x88c12285f5106e)) (q (w 0x1b4511875b0b1e 0x9c0ba8785029e 0x22c0d088c7144e 0x912164c8eb122a) (w 0x91a2c5c58f11e6 0x163c292890903d2 0x124c3948a230eb6 0x184c3f5868b0a9a))))) (q (q (q (q (w 0x237413b82c50c2a 0x10bc16487c10566 0x9c01483fb0762 0x5cc51381a10f0a) (w 0x1b4045814f02ea 0x231c2c78845122a 0x1a1a045c8eb1446 0x11bc51187570b1e)) (q (w 0x1f9c15442c98116 0x16b4292890903d2 0x27843c082770592 0x23743ab864900aa) (w 0x10ec06688450246 0x22c2378a230b1e 0x69401280e900da 0x46c42642c991d6))) (q (q (w 0x9416480570f3e 0x11bc23688eb034a 0x210c30a42c98116 0x149448482c503d2) (w 0x11bc51187570b1e 0x88c2c546878116 0x237413b86870b5a 0x289c3c080270566)) (q (w 0x11bc51188c70eae 0x5d40a7806d0116 0x284447582c90342 0x1b7408d86d28117) (w 0x22e04589148593 0x22da2c5c2890561 0x1de20f2c1eb03ca 0x179c18a45ad84ee)))) (q (q (q (w 0x17f412145e785da 0x1ca628f87288d0f 0x13ea3abc5870329 0xdd61a6843706ea) (w 0x1f9e01380290991 0xfec1fb83191431 0x14ce26585329087 0x21160b2845f086d)) (q (w 0x213608f81191049 0x231e21b83cb077d 0x2409548d5930a 0x15142c048dd8006) (w 0x1606463843a8a8b 0x162e002811f0b15 0x90c16181e111a5 0x2882463c5fd0b6a))) (q (q (w 0x234e15982af023e 0x256a46fc1e90f7d 0x238e15882af023e 0x69a473c2930511) (w 0x18c45b48eb82c2 0xdac27e406180c2 0x21c359436b89ea 0x1d435f48f380f2)) (q (w 0xe1a479c8f30e2a 0xe5429c4909861a 0xbac173870e922b 0x2846043889e930b) (w 0x200246fc8df0ee1 0x40c1f34a238206 0x1c540aa86f6944f 0x5543824a318f02)))))) (q (q (q (q (q (w 0xe12519c78f0e46 0x166c4ab4a358722 0xdac28e84f492af 0xcd419b8572946f) (w 0x241648285e88ae7 0x8a611485a70bdd 0x19722f7c259000d 0x1c41e4a3984b2)) (q (w 0x20f251dc7890016 0x2444138a3d85c2 0x8fc0d281a7021a 0x43404981a8947f) (w 0x28f651e885a9483 0x28fc5208a4382e6 0x20d641a870e947f 0x28fc522c16f10f5))) (q (q (w 0x26261738988948f 0x292617482e50ed1 0x258a525c00d1475 0x8b40e64963930a) (w 0x29265248834930b 0x1c74003800b0c31 0x75a526c71d001a 0x283a527c0910126)) (q (w 0x275c18f4a0f8a52 0xad406788c4863f 0x275e04981aa856b 0x131c2628525092d) (w 0xe4c1ce87aa94a3 0x29560b9883c94a7 0x18de091816f0c6d 0x295e36c81bb0de9)))) (q (q (q (w 0x165231bc1730c6d 0x34c1444a598a52 0x48c31b81a494b7 0x48c2b382b28c6f) (w 0x297401381a894bb 0x28f231bc6370246 0x27f252ec0930122 0x1e2251dca3b05c2)) (q (w 0x297e00689fd05c2 0x69c08d81211485 0xe12521c6370352 0x22bc4134a618c66) (w 0xb8c3a88a430126 0x69a521c2e10c6e 0x16410149039206 0x69c08d8121147a))) (q (q (w 0x22bc52e4a3d8352 0x22f60af88bc94c7 0x1da44c48a630e61 0x3a31bca430c6e) (w 0x1cc6049808f0122 0x1a8a4ebc12113ad 0x5d44eb81cd077a 0x275a116c22f045a)) (q (w 0xb9c42d4a4382ea 0xa1c16845df8bbe 0x2996186876c94c7 0x258a533c4950eed) (w 0x1544f04a6982ea 0x98c04b45df8bbe 0x942efc5df0012 0x21bc4b181a5034e))))) (q (q (q (q (w 0x177c5044a6b85a6 0x69c0128a6b05ce 0x177e5348963034a 0xe40a588c90285) (w 0xb4c52648c9821a 0x29a62ef82591413 0xafc53482e90e59 0x50a396c5df047e)) (q (w 0x73c1684a698426 0x29b6048824d14d7 0x29be0d280cd0d45 0x27f2538c2d1045e) (w 0x29b2539ca4d05d2 0x29b60d385df0126 0x29b2310c5270c41 0xdcc2464a6d82ea))) (q (q (w 0x29c60048a7094eb 0x177e2ef8a6d02da 0x692537c00914dd 0x5b42ef8a778196) (w 0xba439145df94da 0xff42454a6d8ef6 0x177e2ef872c94f3 0xe861d083a50605)) (q (w 0x15bc2b8833b1221 0xbe448885748e5b 0x29ee396855b07a6 0x29f61a98169086d) (w 0xeb61d682f7075d 0x29321d7c3910905 0x24b426b4a7f84ce 0x1a2c2a644d785f2)))) (q (q (q (w 0x2a0e49684889503 0x2a1613282db1499 0x1a92543c2651499 0x14043fb46a58a9e) (w 0x88c27647f78b2e 0x2a2e41882469513 0x1fce24a87f30b21 0x97c16d842d1115)) (q (w 0x28b401589030bde 0x6a40d388dd0192 0x1574470855f0b26 0x13d2546c5610eea) (w 0x1a8c49688a3049a 0x684066844f08a6 0x2974048848b0eea 0x221c15f8a4905c2))) (q (q (w 0x123c2458a8d14ba 0x1b5c5248a050ee2 0x20842ae856111c2 0xb8c15f83fd0b26) (w 0x2854181482185c2 0x24e639f848b1272 0x18dc3b74a158eea 0xff450a87710806)) (q (w 0x1b5c17082bf1492 0x165231bc82105c2 0x1d82546c2fb112a 0x72c4694a8f866e) (w 0x17bc526800b001a 0xff445085710536 0x96431b882105ca 0xad608c82b49523))))))) (q (q (q (q (q (q (w 0x244252dc29714b5 0x2a4e2448a83066e 0xeaa54ac5270b29 0x1e7a54bc2f905fa) (w 0xaba54cc6db0806 0x296c4294a9b852e 0x14a444e4a9d87ee 0x2a7e1288594913b)) (q (w 0xfdc4b5811d0c31 0x7e409282b29543 0x2a8655083bd0c32 0x10ca551ca590e3d) (w 0x25fa552c451069e 0x10cc02e8057113a 0x2a941998303089e 0x2a4a4bfc76107e6))) (q (q (w 0x296c15781fb0eae 0x1c74550897f0776 0xc824bfc7610ae2 0x1b92549c3f30666) (w 0xa22550c7c10806 0x2a9615982af0196 0x1cfc2478a8f0605 0x2a3e3af83fd063a)) (q (w 0x1d642b881231539 0x1b54547875b0806 0x208431b8a911136 0x18de17182bf07fa) (w 0x52c14c821310dd 0xff43a8810f028e 0x53447c803e9043 0xff44fe82990536)))) (q (q (q (w 0x61417c80e691f3 0x69414c803f0186 0x23e408781470296 0x208412c825d1482) (w 0x18dc17082e307fa 0x97419c803e81cf 0x123c245889704b2 0xcfc3b048219482)) (q (w 0x51c0a68113007e 0x96412e8a4d0532 0xb9441a863707fa 0x39e15f80e71136) (w 0x20ba089c2d91499 0x6aa17bc2f7129e 0x6b423e46378236 0xfcc199857488fb))) (q (q (w 0x10f421a43338abe 0x23e613289fc906b 0x204a547c26313f9 0x24642474a9188aa) (w 0x24b41d0826a953b 0x2aa6043876c954f 0x2aae083810d10b5 0x22a24cc4a50931)) (q (w 0xf5c3ab40ad815a 0x146028836c8eaf 0x272a1b6c4a71221 0x15841f649118a3e) (w 0x2136091884c87db 0x243a4e5c10f1555 0x4644d5490f8b2e 0x1976006865c9357))))) (q (q (q (q (w 0x289a485c5971215 0x15842b84a2788ea 0x2ab6086899a9557 0x28ea52eca5d1491) (w 0x11dc4c64a3b94be 0x270e23689c2931b 0x1a821e7c08b079d 0x166c1d746a188ea)) (q (w 0xcce20a8332875f 0x190a205c51f0815 0x71411446438b2e 0x1cb6450872c8453) (w 0x29ba464c1d91191 0x149c4a44a5f82de 0x106001804094df 0x14224d8c59b1361))) (q (q (w 0x166c2be45098942 0x7960e181e48afb 0x1ab251eca3d1491 0x1f944db447588ea) (w 0x229e20d88a68d5b 0x231a099c1310265 0x11dc10448c785c6 0x264001809a8413)) (q (w 0x26e2cd88828133 0x1a82441c5991385 0x11bc51a46a185d2 0xebe23783ae936f) (w 0x23224e1c0091449 0x11bc4d848c9800a 0x26c62b18a3c88df 0x1db23fec5970ff9)))) (q (q (q (w 0x27b6294877713da 0xc341c98079070d 0x16e4044446d88da 0x1e245254a258b46) (w 0xf9c1d88a1c946b 0x221a50eca490b1e 0x18d442c83e901d2 0x28f6524858f070e)) (q (w 0x157447d8777061a 0x29743b6806d01ce 0x292e17082e30ea2 0x28f41868a590eed) (w 0x29743b6806d01ce 0xafc17082e30ea2 0x28562088a14947b 0x28f61708a3d0ede))) (q (q (w 0x6f4379825913e9 0x39c2c7858d090a 0x1d4404786b90126 0xb8415f8a4905c6) (w 0x1dc45258a3c93eb 0xafc32a82e113ea 0x15dc455891a93eb 0x80c02c823b0536)) (q (w 0x14e451d84cb0aba 0x19ec3ba858d04b2 0x29244d881a9034e 0xb84171875113ea) (w 0x1d4412f877b057e 0x15ba101c2e105c6 0x28ec265823b8536 0x97c3bd82590a72)))))) (q (q (q (q (q (w 0xb8c3a8858d0406 0x80e15f867b05c2 0x96435c8a070ec5 0x80c3b8848504ba) (w 0x39c2c7858d0caa 0x80e17082e30ea2 0xb8c3a88a471491 0x1db23b1c2bf05c2)) (q (w 0x23ec3bb84f3139a 0x15bc4a685270932 0xb6c3be85010ef2 0x13fc12c8a3b0536) (w 0x39c36b81bf0afa 0x1dec12e86b90b1e 0xafc171875104be 0x16c429c84cb05c2))) (q (q (w 0x1d8c36b88050cb2 0x97412f86b90ef6 0x1d44073858f0b1a 0x80c31982e105c6) (w 0x28723b1c2e10ee2 0xe141a1864501ce 0x3a410186330b1e 0xafc524811b0ede)) (q (w 0xafc524888705c2 0xafc524893100da 0x21dc1ab83aa910f 0x10f406d8611091a) (w 0x2940c0817d006a 0x26c60dc85c10bae 0x142c4e6c2db0ef9 0x1844d886850a6e)))) (q (q (q (w 0x1cac3b5858d0b4a 0x1dec12e86b90ee6 0x96451d828b04be 0x221c52e81a7029e) (w 0x1d8c17082e30ea2 0x25324d8c2bf1492 0x132c26787770536 0x1dec2c686850a72)) (q (w 0x1d4412c8a3b04be 0x27d615f82e105c6 0x28563b788fb1429 0x21dc341832d060e) (w 0x19410580db122a 0x173c052813d0272 0x26c401989f50b82 0x1dac073858d0b3a))) (q (q (w 0x97c3bd87730e56 0x221c52e81a901d2 0x1bc03987631492 0xafc12e86b90372) (w 0x1be17082e30ea2 0xcc4fa85cf0271 0x1d4412e86b901ce 0x5f2019c2e105c6)) (q (w 0x173c2eb8139013e 0x182415d40db8372 0xb6c3be850b0bca 0x97c3bd87730e56) (w 0x1d4412c8a3b0516 0x4f615f82e105c6 0x4ec2e585d302f9 0x1ae40dc809f027a))))) (q (q (q (q (w 0xb84171875104ba 0xca4313409f81ce 0x1df4487844913a2 0x16ac31682db02fe) (w 0x29403280630b4a 0x17342e585bd0ba6 0x14dc29c809f0272 0x35c01980db0d0a)) (q (w 0x163c2c681b900de 0x1dcc395876b01ce 0x97435c82030c66 0x28ec145825f0ef6) (w 0x53c0d480e904b2 0x1d444438a5d034e 0xafc52482e105c6 0xafc2cf8a488067))) (q (q (w 0xc344fb877680cb 0xcc1c38a1513da 0x6a407480650de6 0x39c2c7888714ba) (w 0x191431982e30ea2 0xafc52487630406 0xb843b682e10dae 0x50c0838a3e8067)) (q (w 0x2904211803f0532 0x96451d80331042 0xb84171875104ba 0xce15f8a490ec6) (w 0x12d2032c5291035 0x97c505406f892a 0x1d443b6809f84ba 0xce01982e105c6)))) (q (q (q (w 0x2963d683930d99 0x36e35883930ded 0x2aaa09cc3b10865 0xc3425b413b9236) (w 0x5f608c892e827b 0x80e14480050401 0xaee3d6830d0fb5 0x1401288e70559)) (q (w 0xabc0fd836c85c3 0xa6c149856f0ae6 0x57c462432d8ac2 0x15840fd872c86db) (w 0x15ce06588e6896f 0x2a922dec2b3055e 0x12dc15945cb8ac2 0x159452c45cd8ac2))) (q (q (w 0x5f60be800c8b9f 0x179608c89e91189 0x692304c09111d5 0x7dc552462d821e) (w 0x13cc02e82348ec7 0x1cc051481b89ea 0x19be33784d080e7 0xfb455281f70d35)) (q (w 0x159417182bf079e 0x11e429684cb0066 0x221e4e383ce9043 0x11e4296839d0d6e) (w 0x221e23c8886925f 0xb6c4d8c20d1549 0xafc01985650d36 0x6544a649d185c6)))))))) (q (q (q (q (q (q (q (w 0x27a617189d1063a 0x132c17188210eb6 0x27b64cb80329043 0x208617188210eca) (w 0xcec027c04f0081 0xb7a4fac9e91256 0x14e24e8c2bf13a2 0x2084171858d125e)) (q (w 0x1214443857e9043 0x24bc41086831052 0x39c2c7858d0eca 0x1bc43ad86a905c6) (w 0x15fe17180330aca 0x123c4f689f504d5 0xac44c8810f154e 0x7642bf831d0526))) (q (q (w 0x1d7c15f889b13a2 0x15fe019856505c6 0xb8c2bf82dd079d 0x21bc10a89e88d53) (w 0xb8c354857f05b2 0x99416c886e8d53 0x15fe171857f0d52 0x15fc149856111c5)) (q (w 0x226c019826510de 0x238a354c2e3057e 0x162c10048218526 0x15841f68aa5041a) (w 0x19642d885390996 0xb7437881bd0e72 0xf3c4e386b7073a 0x39c2c7858d0eb6)))) (q (q (q (w 0x15fc15f889b0066 0x162e17186a90eca 0x1aa63fa84110c5d 0x114c24686b78916) (w 0x1bbc46946f18ebe 0xb7c072820d08aa 0x20b441085e510de 0x162c18e86f10ac2)) (q (w 0x15fc15f889b0066 0x7e40e540e585c6 0x47c51642e391a6 0x3a18ec1a90232) (w 0x15fe0d48931023e 0x15fc398824f0569 0x93c15a86488b17 0x47c32442b58126))) (q (q (w 0xb8a378c1a91262 0xad4378473982fa 0x394019858b072a 0x8ea15ac0e504ba) (w 0x162e12c8a8d09ca 0x2c3d283950d89 0x69c02c889d0b16 0x974048852d0066)) (q (w 0xad607282b504b2 0x162e36183950f41 0x6a40d382ab1201 0x164c07280330122) (w 0xe5437842ab856a 0x222400742b58afe 0x33c156457f872a 0x1924067c119118a))))) (q (q (q (q (w 0xad4049824f0afe 0x39412e82ab0066 0xad604781a88557 0x1c522bfc5610065) (w 0xaac12e86b3072a 0xac2155c0e505ca 0x1bc62b0856f052e 0x1cb23b2c5651455)) (q (w 0x14b415982b1052e 0xb9412c8a4d0eca 0x1584410c03301ca 0x44c37548878066) (w 0x39c2c68869037a 0x39412c825d0d66 0x1c7a434c0e905ca 0x221c434830d093a))) (q (q (w 0xb94072871d0556 0xd4427b48698066 0xabc390824b04a2 0xa5c4d0850111c2) (w 0xfb42b787610e4a 0x13fc29c84cb1012 0x6fc32c857d0b62 0x45c30c86d1100a)) (q (w 0x163c2c68125023a 0x1acc38e82ab01ce 0x39412c8a4d04ba 0x496019856705ca) (w 0x51c206816906e9 0x1cd40de86d10dd6 0x20a425a8485100a 0x14e433d86830cca)))) (q (q (q (w 0x92c47086191096 0x9fc14a81e103f2 0x214c159871f052e 0x39c2c7858d0eca) (w 0x974359871d0556 0xb940728259149a 0x1d82125c0330ace 0x19642d885390996)) (q (w 0x49436883f1100a 0x21a438b824b022e 0xaac073858f0b1a 0xb94072825d0d66) (w 0x2a7c15741178066 0x964526884b052e 0x1584172803301ca 0x1fb441041258066))) (q (q (w 0xccc215897e8497 0x25c4208876109ca 0x1c5c186824a852b 0xafc2c784ad052a) (w 0x964296803301ce 0x1c5408b871901ca 0x14e433d864505ca 0x15fc2c682ab024a)) (q (w 0xb94072857f1546 0x2934296832c81cf 0xcc17280e504b2 0x8c418e40e781ce) (w 0x28b208bc593049a 0x9642f7800b001a 0x92e18f84c8824b 0x39414ac09112a9)))))) (q (q (q (q (q (w 0x228439c42ab81ce 0x15fc07380330556 0x392073c0e504b2 0x9fc15642ab90f2) (w 0x33c311431d801a 0xaac0d38093049e 0x39c072825f0066 0x68418e8622819f)) (q (w 0x1f4412c8093049e 0x5bc31141a184be 0x394073825f019e 0x95c08b89fe8557) (w 0xaac00281f905c6 0x39401982bf0342 0x33c0b980cf01ce 0xcc3e88894819f))) (q (q (w 0x394067852301ce 0xb9407280e710ca 0x33e4e287608067 0x39654382eb10dd) (w 0x39e12f82d31135 0x39c12f826501c9 0x2c00681d081cb 0x1972073c4a5000e)) (q (w 0x340e5411784fa 0x156a155c00b0343 0x132c2bb42e3879a 0xc761eb837885cb) (w 0x5fc06b80d900c1 0x5442d440d78302 0x177c52440d982a6 0x163c2c6855482ff)))) (q (q (q (w 0xc7e1318a4c8303 0x6f4359832d85a6 0xd462b0817e8667 0xdd6485867d121d) (w 0xde601982d50e21 0xab41ebc27d1471 0x132648e84f88857 0x16341a889a70b05)) (q (w 0x1acc0c0865710d6 0xb4c526832d042a 0xcc38883790dd6 0xd4607287230e32) (w 0x32615880c905a1 0x16521bcc2d50dd5 0x39439684f78976 0x27ec39044f98ade))) (q (q (w 0xcc2ef87108aab 0xfec19889128afb 0x94159433187ee 0xcc50b457f804e) (w 0x104421281288ccb 0xd4422383788253 0xd4601987110e32 0x15bc14d86651359)) (q (w 0x1cb21bcc57d0ac2 0x19f62b081fd01ca 0xabc13e82151499 0x15f42b0856b0cfa) (w 0x19f61bc80330e22 0xd42341c21509c9 0x15f42b082b30252 0x4a633e86650e4a))))) (q (q (q (q (w 0x15ac2be856109f1 0x1d82094c3790252 0x2824094857d042a 0x2932094c0330e22) (w 0x3941698a7b03ee 0x158401987110e3a 0xa0c06443518afa 0xcc38885610252)) (q (w 0x149c47440c98afa 0x25dc1a841298c42 0x164c15780c904aa 0x1c4406482cb0afa) (w 0xec441a40c98066 0x15f406489c884ab 0xb2e27080ce8193 0xcce16a83330dd5))) (q (q (w 0x15da1a8c30d0e29 0x25021bcc0c90d4a 0xde227cc5990192 0x166427c83fd042a) (w 0x22c1698a4d0666 0xb5c3928719088e 0x15d2199c2d50dd6 0x157426d894d135a)) (q (w 0x122c109889686f3 0x16142a9850889f3 0x1b62284c5970b06 0x16522bec0330bbe) (w 0x4841644665815a 0x3436942c987b6 0x1b8400386e10016 0x2c003862a8cfb)))) (q (q (q (w 0x732352c7cd001a 0x192239cc00d000e 0x1e94006800b000e 0x1e9c0f4876c8ecb) (w 0x6401987528fdb 0x201626a89b48ea7 0x1a262a486890485 0x92425c837f09e1)) (q (w 0x18543f586690cea 0x12540f482230586 0x21bc30f86a50eca 0xcc29185210a3e) (w 0x132c4d3437f84ee 0x19a434584b50a92 0x1854309849503d2 0x88c40282c30c3e))) (q (q (w 0x9dc14e8033047e 0x202412f886e9013 0x28d41bf88ed0d4a 0x1c07381cd05ae) (w 0xb6c450800d0016 0xdfc15789fc86ff 0x197400680070396 0xdfe16d88a10016)) (q (w 0x12e415483e30a99 0x184c33488330d16 0x88c0f482c30c2a 0x1a9424a825f10de) (w 0x39c0e6861f11da 0x28d413b85930066 0x288a309c2db05ae 0xea2404ca8500ea))))))) (q (q (q (q (q (q (w 0x15dc2a08269090e 0xbfc25384a910aa 0x1c410c2fb0956 0x20d616d837f0b26) (w 0x164c30988210015 0x27f42af88750aba 0x20d416d837f0ac2 0x6f452288088c27)) (q (w 0x22c3de842903d2 0x97c24386c50d36 0x1bfc2bb854104d2 0x129c25488550f92) (w 0x3417d84ab0602 0x157443a89fd0c26 0xdfc2c9855f0ac2 0x1eda1bfc2db05ba))) (q (q (w 0xb9c3b4442988da 0x9941bf46138066 0x1a6e420848a86ff 0x202608180f10db9) (w 0x20863b482230ef1 0x2c00680070e79 0x18940de800e906b 0x6f40dd86ae9097)) (q (w 0xa8e01982a290a7 0x202436b80f30edd 0x6cc0da86c290cb 0x221e005800e90d3) (w 0x187a41ac7bd1069 0x1f24005800d000e 0x9144188384912b 0x1a1e34385e89063)))) (q (q (q (w 0x130a44ec0bd0a99 0x165c2c848ed8a42 0x40c15349018066 0x11f60aa847c9227) (w 0x69248ec03312c9 0x9d4154492f804a 0x81c14881d284eb 0x21c3d049658946)) (q (w 0x25fe043880092ef 0xfa4c8c2eb0191 0x15b2055c3390156 0x1f5a4d3c4ab094e) (w 0x201c3bc89ad83d2 0x140454449c5848e 0x59c29389bc938f 0x1e020b3c4f309f6))) (q (q (w 0x1a4227dc0330bbe 0x1c5a4dec597072a 0x10fc30d49c980ea 0x69c0b0882493a3) (w 0x110c21f862693d3 0x13f61a984fc887f 0x21ea4e8c44313a1 0x23c0d3415f82be)) (q (w 0xd8e1b1850e93db 0x92a287c67509d9 0x584495424b8fce 0x27d60ad859c8fcf) (w 0x24024ffc4d51299 0x17a2504c5010a1e 0x118c1d049839306 0x253c2478a0b8916))))) (q (q (q (q (w 0x1840504a158e86 0x28608381a280c3 0x24c0488a451049 0x55454886f8820f) (w 0x8aa0d1c7b3029e 0xcac28586270be2 0x14dc16183c50886 0x1fc43f7890f0a72)) (q (w 0xe740ad85b10b6a 0x1ebc48e89010bd2 0xcc3d887950116 0x211c48e422b8b2e) (w 0x1b042cb822b0346 0x8fc12f825d0f72 0x1e0c3b7871704ee 0x142e16c88748457))) (q (q (w 0x6bc2f8c2d90df1 0x96412e86c110ea 0x69a115c7170456 0x285e0a78107820e) (w 0x1ebc1ce84470fdd 0x41a50ec5970116 0x24743cf8a4110a2 0x41e2cb8783142e)) (q (w 0x14222f8ca1d0be1 0xc0c15c85510646 0x114422789690b06 0x69440980e9087a) (w 0x24742db814f0d32 0xcc39b87b30f2a 0x28da284c2770b2e 0x9345278a5f0932)))) (q (q (q (w 0x96443a825f0af2 0x15da428c665015a 0x2454265829b1236 0x240c2d888ab0f3e) (w 0x4ac162802b0c2a 0x6a40d38931029e 0x17c4284866510a2 0xcc3d981070dba)) (q (w 0x21d412e86c10456 0x97c3dc859704b2 0x41e3c1876f04ee 0x2832095ca45149d) (w 0x3a4412860100b2 0x69c0d48931029e 0x1be202cca410256 0x1b0436e81b90a16))) (q (q (w 0x94c34e891c8257 0x9dc0958059015a 0x9743dc88750b2e 0x1e0c3b7825f04b2) (w 0x167202cc1070456 0x8419e410781fe 0x8614c81470286 0x1aaa095c0330b6d)) (q (w 0xe84248422b8a9e 0x27ac20d848a84a7 0x142601988848923 0x122c246841d0741) (w 0x1aae13b891c8be3 0x161c43a84e30aed 0x1ecc420842105b6 0xb6c12c887490a3)))))) (q (q (q (q (w 0x167a02cc0590f76 0x113c496488580da 0x233601988cc9207 0x74c0ef85530a91) (w 0x2dc2d485a70cc6 0xa8c46b81e703c6 0xaa205bc2770066 0x1e7a2a9c249032e)) (q (w 0x5644fa4a0d810e 0x285e019890493eb 0x26ea50ec03310b9 0x27642d3866312ca) (w 0x28740f481e7016e 0x18142848159141a 0x1a9c34585e90b6a 0x88c10d82210066))) (q (q (w 0x1c5c2cc8277142e 0x1ebc3ca87b10e6e 0x1643ac876f0116 0x41a05bc7830f76) (w 0x78c137410781f2 0x9be10d822103ce 0x55437c84550921 0x68c48e47378f66)) (q (w 0x68e3b782770e2e 0x122c24783d91259 0x3a44328425028e 0xb121ecc7b3033e) (w 0x1cdc1ec85db106e 0xcc0d185970f72 0x1dbc50682770f76 0x2dc42387590e2e)))) (q (q (w 0x253205bc0590f06 0x160c485854f111a 0x88c48241a38f6a 0x25bc2f443d98066) (w 0x27ec07487b503d2 0x1edc019814f034a 0x1ebc2cc827707b2 0x1664045891d0116)) (w 0x1dbc3c182770f5e 0x2dc3dd80590eb2 0x1ec603682468e6f 0x905834e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406538375),(5,125356406538379),(6,125356406538387),(7,657604719695413264),(12,95663820357678),(16,6678478051239745732752),(25,516155),(27,689133216293068935),(32,62871522033746114272919691),(39,62871522033747764010164363),(40,13624279181),(44,963872587053916246),(48,24846642980786600741069597676401655965239625236486),(50,15503909039),(53,66498447057536491931697290),(55,1612347497450889254),(57,82209907568648541297508359),(69,1835103),(76,95668115996815),(77,13577312604388663763017),(79,819751344885325878),(80,716158662683549838),(82,1134986279256858705),(84,900812294048522374),(85,941344690694856838),(86,16040321119),(91,9298122885736667791446),(95,13652112894997371207764),(96,7969948301930045579400),(100,10603716638),(103,1135042361598337204),(104,1053963273446785228),(107,3166841946425577551089311086220187494791651334),(108,123615100178952994481725446),(109,702640713217220636),(114,16174530623),(115,15235186856),(119,1139541563380875469),(131,117570471175457090184601610),(137,92369581219870),(139,1026923531660058792),(146,1071982067720773774),(148,8670987630975357599883),(149,227057741840443),(153,82209907469565501607387150),(156,120959836307539),(157,1099003668505133239),(158,13208337187767973437478),(175,87421711753363),(179,76473266012298257213505691),(190,9076825005596729401491),(191,12215107647),(192,106389641527147771350720529),(202,16913440980),(208,8412526037914667270278),(209,940899112111167883237965660246),(224,80273610948643),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(233,14905419600110310195234),(234,92918531571846),(235,99515601338502),(239,194620672491619),(242,2089335797133173826439968242941962),(247,138554975690968),(248,10847144907794660253702),(255,12215181455),(256,1035923583082487942),(257,69520097627382948394500263),(260,465561775366858298187848461682597985271839),(263,109962371203209),(276,163425616307353245215308726278),(277,203426094538802),(278,968376735967305887),(281,1058448728715903115),(282,102266259726474),(283,128655344124075),(284,128654538793098),(285,16510681269),(293,74357719596934553090179215),(297,8412728728488490205329),(298,10335526995),(311,2028404386284037923464322595741730),(314,93694038682141518159069203),(322,102266796671155),(323,100067639189650),(324,102266662445202),(327,13726043990878331764818),(330,11745353867),(337,1396148323836420134),(341,1026919682362630278),(346,96217938968721),(349,1135033558256771143),(356,7932816107608877383704),(357,9298267031161380700329),(368,837770147146096775),(369,138554908500148),(370,16376332393),(378,14794739153262386675778),(379,1085492869622997145),(388,8412728728488557330644),(392,1026944424864325846),(394,12027664488512367419398),(395,14462706768234112671750),(397,125359426838742),(398,623996137777723544730322272456),(399,98966650888222),(400,9076834030941080535240),(406,102814941585438),(408,74357350617011035043365014),(409,123157852962846),(414,977373487780929670),(420,1486230763086635018),(421,1486246156249423882),(424,711625371812421662),(433,2515288693821595332952751874785324),(436,2028448957264014187371642338213922),(437,1071985919098724522),(438,100615985537171),(440,9335151511563212128465),(442,563012083009683536),(444,138553968722089),(445,1062978719843696715),(447,2072817),(464,1026944424327389329),(470,131956429430928),(471,12987016787981905813536),(476,1522263958689046546),(483,124523639479311455545344020),(487,1135039062526509102),(491,8412557571359201681554),(492,4722848419710780194863),(502,139103791669429),(503,18740379571080682969284630),(517,8892389116999087431897),(518,1026940026482163865),(527,125358889861273),(532,6774904228239486002617415226482705),(533,68915671624572380548087954),(543,123315045737123898500644930),(555,1139536064144801946),(556,1026931779137937562),(557,139103993176218),(558,1974503),(566,100949106403997718168330257),(567,4169401060405654708286),(570,67962582269071984779177599206112215050),(574,708130114515660468784554287129),(584,132506453811420),(587,1917155),(588,2023651),(589,10551929453568162258970),(590,127008895328431),(603,1099010262756090023),(612,129758144315562),(616,1621353597059530792),(617,891425031278863905493223014470),(619,76171219020334487710736585),(626,1080992019110232232),(635,135255568474279),(636,123709555024025),(637,12214452287),(638,1071985919098437771),(644,172627285434394),(645,117659019747414),(647,1914089222441812010),(648,9335137998015148269772),(649,139104731463893),(651,1085495614979235974),(652,316946806048821131826755272721),(653,1666467116554543202),(654,138554573168844),(665,1657452764567838828),(669,4990069521839198266694794026295500),(674,14020102025498287956019),(675,76473413581748347780825288),(677,10671595670),(681,51513710277886982325783510540131491867),(682,127004197077022),(683,15571026037),(685,138554908508340),(697,12483715223),(702,100065759191064),(703,135252212310151),(704,117661301424274),(709,1008885488952279121),(712,233105055793214),(718,14351864145614343323654),(719,10671595662),(720,14499438098204019736582),(721,14647012050793696149510),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,1053942375476846643),(727,4340826870833191476751276194316302),(728,3481969),(729,3514655),(730,3547451),(731,227057741840446),(734,135252413964454),(735,3514641),(736,3547409),(738,3350805),(741,102266863780006),(742,1099010262756090006),(743,15503646895),(745,3416349),(747,3547421),(748,3383583),(751,12550848575),(752,135256306540697),(753,316941062728683098577054154769),(754,135252212441235),(755,247614002861602096447494873094),(756,237503102304318),(757,229255959691314),(759,125356406595719),(760,1026944424863801489),(761,2287662005008944414734),(764,166584602312766),(766,3547439),(767,3383607),(768,2176963526167573512214),(769,119311374540934),(770,3547447),(772,96217939026059),(774,3350841),(775,3383611),(776,15101296841),(777,102266795712559),(779,13208332681418425950255),(780,711649014735487006),(781,14942313105852063088706),(782,2028448957264014187361744988487686),(783,1035908187906162790),(784,1058448728514674830),(785,1080944184179867760),(786,702641815480746012),(787,15052993570294320398402),(789,1053922586415644778),(790,100615985512601),(791,120960642089162),(793,3383631),(795,968361341395034254),(796,3514703),(798,3187027),(801,37783101309053561691562010),(802,3383639),(803,188574029463602),(804,80273610948686),(806,3514711),(807,1544768760202969102),(809,4722762847470307696671),(813,15101198541),(814,125356406628520),(818,16510083167),(819,3449191),(820,3481959),(823,259998239548003133278107533346),(824,3383659),(825,3416427),(826,3481963),(827,11142297325370740170794),(828,135254091686035),(830,98967322034200),(831,1914100217960792144),(832,1053958323832209555),(833,131957033582792),(835,4722789855322632962086),(836,35062464609913360980721702),(837,3449203),(840,38690238422652149052342334),(841,1026944424931434696),(842,87421241376814),(843,70730277938188978817974426),(845,1139536065151566024),(846,10671472667),(848,10551929453568162258958),(849,128656954572938),(850,128654941421674),(851,230906032537662),(852,8412728728488557314257),(853,576512433309802522),(854,125359426838737),(858,119311374540959),(859,1026944424864284881),(873,684627416971264024),(887,990879339733221515),(888,127555631227030),(901,66498742214450520209424524),(902,14765604947),(915,9076811512392046551190),(916,72846451619420630209118346),(918,1108019664859742375),(920,788217355763310608),(922,1053929181136314398),(923,9298167937126372917334),(924,1026919682563965066),(926,1008886590141939808),(927,15101264077),(929,123708816728209),(931,128654538793103),(933,4612208498113818263615),(935,138550546071676),(937,102266259095598),(939,2007261),(942,16376332457),(944,15571026103),(945,9076838518045885759657),(946,12080971854),(947,1058448728716075162),(984,1360165706708410406),(1009,12322934001327489499206),(1010,125359158403281),(1011,87421711687819),(1012,2941231),(1013,3481903),(1014,1035927975088218151),(1015,38689205319407381120532512),(1016,38689205319405182097276960),(1017,38689574294822350798438438),(1018,1026940026280878283),(1019,37783101309060161110409278),(1020,4722875446808451612734),(1021,3547423),(1022,309519165923712735831820460046),(1023,235304079048766),(1024,28411490926041094410125326),(1025,87421443227783),(1026,609139345890729511514843496616),(1027,11142315339769518088206),(1028,963853886832238615),(1029,1108003719860527254),(1030,10551974489564368805902),(1031,13355924648406880313355),(1032,1026944424864276683),(1033,125359426863258),(1034,139103523578010),(1035,135255501234329),(1036,10537107514),(1037,8781713157805590397102),(1038,118208171557017),(1039,118208171548814),(1040,8633913996085943459883),(1041,716157013415608374),(1042,963850593868234838),(1043,55011991514685236757053486),(1044,3514721),(1045,3481935),(1046,15100993689),(1047,132506252411081),(1048,232756908816962648371078971406),(1049,3449143),(1050,123157383282784),(1051,3416379),(1052,2580767),(1053,1134987379708313724),(1054,837749804301860922),(1055,1873531533001048078),(1056,1139536065151606984),(1057,74357461329000674691858582),(1058,139101778206877),(1059,14362591327),(1060,125903880405126),(1061,47153494062834282639663137),(1062,824246153117778006),(1063,13208976776431703703590),(1064,1139534415615672406),(1065,684626314707345437),(1066,16980418780),(1067,1139534415347220690),(1068,3449175),(1069,819735405792378934),(1070,4722789855322632929294),(1071,824246153252077704),(1072,2810191),(1073,923324245609709708),(1074,963870386016215063),(1075,1396148323769171990),(1076,1008885483583037465),(1077,3416445),(1078,11548112178695171801122),(1079,98967724818478),(1080,117653516009518),(1081,125359426871513),(1082,117659825143894),(1083,14315123807345938333762),(1084,96217939001483),(1085,87421510426771),(1086,102815008759955),(1087,8486340030308973068315),(1088,788217356300238987),(1089,12987070831177098764368),(1090,10671595535),(1091,68915413302585409808678928),(1092,12282224787),(1093,76171182144862937690120394),(1094,1049456368438526038),(1095,14832279698),(1096,1013410532143865992),(1097,135252212621478),(1098,126455918166118),(1099,121510531637384),(1100,15503917225),(1101,102266259619903),(1102,1666385741552508947),(1103,38689094494794762149871630),(1104,2015461),(1105,138554573168849),(1106,103371274567829975963230230),(1107,125359426838730),(1108,12550660238),(1109,129207717511373),(1110,120960373629133),(1111,14429708435),(1112,11474154062865580212238),(1113,8633918497494601515146),(1114,3122240455364105195389349438561857214248787978),(1115,2028404384168011861222355525255174),(1116,2170465435547780508135207559380998),(1117,3416435),(1118,118208171581587),(1119,10670530583),(1120,16576725078),(1121,91277847263391892178780174),(1122,100615985512595),(1123,15975988353950078591018),(1124,761195758670258311),(1125,74659803275195596707840138),(1126,172627285434410),(1127,31132127517084459173535786),(1128,1008893738108371040),(1129,1107986124788457610),(1130,7896116293487090090123),(1131,11437260581316170539030),(1132,38689094494794762149904406),(1133,118208171458695),(1134,963870386017198219),(1135,8486511180284925698087),(1136,1884387),(1137,9076834012796655354015),(1138,6715398548333900587023),(1139,12483715218),(1140,1071985919098216587),(1141,87421711663243),(1142,9076883579334148505766),(1143,203426093613106),(1144,120960373448851),(1145,86871082655759),(1146,118758598451350),(1147,454634856505791655805331191643960242651202),(1148,132503366434870),(1149,16576593974),(1150,1666385743700254775),(1151,11476918411),(1152,1909594969065898043),(1153,1085492869623161041),(1154,11142549577527877558310),(1155,102816283967647),(1156,100949106390486919353589774),(1157,1711436585461702748),(1158,9076834030390988685446),(1159,1657393389933256784),(1160,132506923581645),(1161,93694961032856553415557151),(1162,13577380161131920351249),(1163,14094540954),(1164,1026944424662982860),(1165,125359426838732),(1166,576512433309761562),(1167,1026942225236984008),(1168,125359426871496),(1169,16980386000),(1170,16510550185),(1171,131953543463056),(1172,15101296855),(1173,87421510361227),(1174,1085492869623087313),(1175,87421510344839),(1176,10671513742),(1177,15369683039),(1178,3947882487389488365582),(1179,135254427443401),(1180,135255232880856),(1181,128657222615135),(1182,139104731463861),(1183,123709823754385),(1184,38689205319407381657403424),(1185,120960843423946),(1186,131955757547615),(1187,1108009217821393046),(1188,128657626120396),(1189,13356005721448725102666),(1190,16376463591),(1191,1026944424662892697),(1192,86441664356061815668711446),(1193,5756068777307792465944),(1194,10671472779),(1195,13577312604388730871887),(1196,10671497355),(1197,126455515504774),(1198,1630361895557636173),(1199,228707009282110),(1200,316950432568012044583183843357),(1201,100067236364351),(1202,14905496164052754554914),(1203,38689094494809606832078874),(1204,38689094494807957900247062),(1205,1108004270019068039),(1206,16175128792),(1207,15975159621249294188566),(1208,123709823836368),(1209,9076834012796655354024),(1210,16510705895),(1211,1008859096243494927),(1212,135255434133673),(1213,118759403757718),(1214,139103523578064),(1215,28412671558197507069829142),(1216,135256105222345),(1217,4722789855323438268442),(1218,842269349062525062),(1219,93694961032856553415655455),(1220,102266258841655),(1221,100949475365906288218857546),(1222,86441110967250403264249873),(1223,16510755051),(1224,10603716655),(1225,1108004270018969623),(1226,15973802167),(1227,16175128759),(1228,15772475575),(1229,87421241925767),(1230,120959836577951),(1231,1949911),(1232,125358889951436),(1233,16175161559),(1234,132506453811417),(1235,16510656728),(1236,14765604891),(1237,5866744739803985289270),(1238,8634112112688173015079),(1239,1135042360524832948),(1240,1107987775196922025),(1241,9076770979996205572249),(1242,609138438975003871658447847592),(1243,12322934001327489499150),(1244,1049457471775776918),(1246,37783101309054662545489937),(1247,12322848430735546228806),(1248,67963555842068352477073370509482319890),(1249,842273197621723275),(1250,747786514375139104973186785294),(1251,109412398870107956040917039),(1252,7895918079570966880271),(1253,716156463526002742),(1254,100067705847862),(1255,125355601141899),(1256,122408351372412926619615298),(1257,12550660246),(1258,129207381475467),(1259,968370137823658119),(1260,123615100291544634567647238),(1261,15772475607),(1262,1040450275608019079),(1263,12215279762),(1264,842273197286178962),(1265,1026944424931295389),(1266,102816485294234),(1267,1026944424864219289),(1268,64683398121143515860746326),(1269,1085492869623152852),(1270,96217939001489),(1271,1085492869623152855),(1272,14765211723),(1273,1053963272775221386),(1274,117570471193471488694116358),(1275,1949927),(1276,1040450275608092807),(1277,1925351),(1278,100067639099446),(1279,16376537319),(1280,102815008792718),(1281,7748474781956610146442),(1282,1112442440247590937),(1283,100066833702966),(1284,37783101309056862575353898),(1285,8412728726288996737169),(1287,9076852053584786088102),(1288,316941062728683106823458512918),(1289,5829873742162616893457),(1290,1026944420635943057),(1292,1026940026146586778),(1293,1950092726666346510),(1295,67707778714526292569571424),(1296,98416425255046),(1298,1582191371073917348503010435743750),(1299,12617969311018801094687),(1300,16510754991),(1303,8634085135073625366571),(1304,837756402579128347),(1305,8855274911783164182555),(1306,102266662355002),(1307,9298240007917839073450),(1308,1026919683100893330),(1309,837769598330011711),(1312,96217938993287),(1313,968376735967207559),(1314,10671562899),(1316,102266796490815),(1318,98967322083358),(1320,1108013067185733798),(1321,131947905556497),(1322,6862904952982655254586),(1323,6862891440531216744481),(1324,16510673071),(1325,134704335896755),(1327,15704776851),(1328,15237433987234829778958),(1329,6899902037667010003090),(1330,819711762869313590),(1331,1035927977034801206),(1332,92919001432212),(1333,6899847980176219652230),(1334,1080963976731164735),(1335,1076481271315136687),(1336,6899884020518983254163),(1337,819754099503513663),(1338,123709823754381),(1339,98416962257043),(1340,15101296729),(1341,76171403514796272814293159),(1342,129207381500043),(1343,1085466476847177758),(1344,231453774987314),(1345,8892357587952868196564),(1347,132503232036894),(1349,1508739963184005134),(1351,100067638911030),(1352,125359426347162),(1353,9076847549436611190994),(1354,16510705839),(1355,131955691233424),(1356,963853889651286094),(1357,1108020210789949606),(1358,1026944424528707788),(1360,8634085116382599127127),(1362,1107987775196922022),(1363,8412728724089973620904),(1364,819684822149750799),(1365,16376332471),(1366,87421443252359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ee11180330485 0x1ee2506c91b091d 0x246c1c5839f121e 0x68c21e848b091a) (w 0x185430785b10d32 0x119c48d41a38f66 0x233a307c48d091e 0x53c48248cf8066)) (q (w 0x24160f48033123a 0x20cc28488bf0551 0x22fe2fa85f7106e 0x180407487b10351) (w 0xcc2fc89048c03 0x123c48188a28f63 0x13d41b5891b0916 0xcc45f436b8f66))) (q (q (w 0x2b41b548bf84ee 0x1edc46787b10432 0x123a056c1e91376 0x9448d8097074e) (w 0x69c0d288ab11d2 0x180428f87b3029e 0x1edc05685970f72 0x7a447088bf1376)) (q (w 0x9dc3dd8033095a 0x1cdc3c187590ede 0x1eda056c059016e 0x22fc4dd836b93f6) (w 0x2b41b587b48c03 0x88c0d182c286d7 0x9dc3dd803306d6 0x1d6439b80ad0ede)))) (q (q (q (w 0x15d20d1c78300b2 0x148426184970816 0x68c2cb87b9111a 0x1ed4460860103c2) (w 0x1dbc3dd87b3015a 0x2dc39b87830eb2 0x6ac38b40ad80b2 0x1b40a780e9032e)) (q (w 0x68e16d8874816f 0x2de15480b7048d 0x17f430282770a12 0x7a44af85e9106e) (w 0x1ee42cd876f0066 0x136c4a6436b86fe 0x2dc48e41a38346 0x166c2f486050bfa))) (q (q (w 0x68a05bc2770066 0x68e24985490a9e 0x13d426184ff0a65 0x86405b81e10346) (w 0x19ec3db82c30a4a 0x16dc1ec88371176 0x1ed4460827712be 0x1dbc3c1803306d6)) (q (w 0x166c02c87590116 0x1ebc056837f0f72 0x2de432871680b3 0x122a0d1c4691025) (w 0x1ecc4be88510d5a 0xb0a02cc059015a 0xa5c53d40ad8446 0x10f44a0436b8e5a))))) (q (q (q (q (w 0x139419d85708817 0xfb62b083ed0ab2 0x1232299c1f31549 0x253c244460188aa) (w 0x1cde2b0898e8d5b 0x122a3d8c5591549 0xe9442048519236 0x76401082ac911b)) (q (w 0x98c28540218526 0x135412f8972917f 0x17440ae49058ac2 0xbc41f5415d8b46) (w 0x138c2ba45d185da 0x1dc44f49bb8606 0xcfe19f803e942f 0x294c35f83910d95))) (q (q (w 0x131e26d84c6943b 0x1c3a511c5970f85 0x3dc3684a2b9552 0x672516c3db10ca) (w 0x2c39c4a3d810e 0x21760f4885c8e73 0x28fe0f4830d0fe5 0x1c8c523c3910fe1)) (q (w 0x293e0e582ae9497 0x110622284410c4d 0x294e0f48a8b1211 0x29765088a3111b1) (w 0x221a542c11712e5 0x293a443c007001a 0x171c08241cf839e 0x171e2fc8248820b)))) (q (q (q (w 0x4f22fcc8b10551 0xc3425c413d83d2 0x2a263f2818c9163 0x2c003800d0c49) (w 0x1c00686229517 0x1e6c1b44a8d8016 0x26ea1b4c7490f9e 0x21b415e49bb8a26)) (q (w 0xd0c21e843890db 0x2a7e1d9861c8873 0x1ba551c1b10de9 0xdfc3ee4aa983d2) (w 0x11b435d4aaf8fbe 0x6c40db86b09563 0x166c2cc87e09567 0x1e3c11187dc956b))) (q (q (w 0x2acc50986b2956f 0x1c0c0d8897e9427 0x1c4255cc7a90e42 0x1d4a55dc781010e) (w 0x2542309c5df0c26 0x6bc37d4abd8362 0x1aec0aa86b0957f 0x2b0e10a80ce9583)) (q (w 0x2b160da81b10d9d 0x2b1436881bb0dd5 0x2a363e88a8c958b 0x1b02563c30d0fb1) (w 0x221a564c6dd037e 0x6fc3584acb8d8a 0x2a2a429c8530d9e 0x1eb2566c67d0376)))))) (q (q (q (q (q (w 0x1c12567c6f7088e 0x1eea568c7e1088e 0x2a32569c6e90806 0x7645614ad584d2) (w 0x6dc0df86d09587 0x1acc0da86ae95af 0x100c3714ad995ae 0x19f40dd86fe95b7)) (q (w 0x228432e4acd959a 0x236442c88a495bb 0x102c0da80f30d4e 0x264452e440b836a) (w 0x135414d80ce914b 0x102a52ec56113fe 0x2432205c9910806 0xbe15983fb005e))) (q (q (w 0xfee15984bf07f5 0x130225fc1d905bd 0x15ba260c3f30ad6 0x8ec067456b94b6) (w 0x8fc4b985950976 0x28c43214adf855e 0x1e043d687ab159e 0x2b7a321cab912fe)) (q (w 0x5a421945738ae6 0x1bc637880ce92ff 0x8fc28b800511cd 0x145c27b836a8a2f) (w 0x228415882b30de2 0x145e111868689ef 0x12042428391159d 0x1e4411187de8de3)))) (q (q (q (w 0x15842b984f691cf 0x7642b2876289ef 0x1d8e13284f68ae7 0x15cc3b181db14f5) (w 0x158427b81d9154a 0x1d8e4508a8489ef 0x2a1611f84f7132e 0x165416984bb019d)) (q (w 0x2ae64508117055e 0xcec4d74acf89ee 0x9f406784e505f2 0x2b3c11f89af92e6) (w 0xb2a27bc4f7150a 0x2b0c27b42cb83b2 0xe4c53044f78ac2 0x1c0d04a618caa))) (q (q (w 0xb6c14441a18016 0x2b3e1bf84f6950b 0xe442428a1b0cbd 0x1edc3cf8223010e) (w 0x2b7e0da87b90f06 0x1d842b884bb0f61 0xb7445247b18aca 0x2b8627b81b501d2)) (q (w 0x26541fd84bb0ad5 0x102c4c889fb15be 0x2b8415982b1159e 0x291c3cf43fb8aca) (w 0x1ec42ca456b8f72 0xfec1fe85650f63 0x8344b943fb89ee 0x8fc08e8a85055e))))) (q (q (q (q (w 0x19e454249958ace 0x159c4ca82b1005e 0xa22017c9910ad6 0x8441008973000a) (w 0x1d842b88559154a 0xbc1fe85610403 0x13dc20581b5047e 0x13dc16b83fb159e)) (q (w 0xe4c13486b2805f 0xbc38a89910fe2 0xbc38a89911496 0xfee13181128423) (w 0x8445628ad70d66 0xc82108c02f025e 0x137c26a897314b6 0x26443fc440b89c2))) (q (q (w 0x102c39183910996 0x100c38b87610ae2 0x8fc10883fd0ac2 0x1c52108c02f0e2a) (w 0xff43d8440b948e 0x102e1fe840a89bf 0x1d8a27bc4790665 0x13dc10842cb8596)) (q (w 0xb64352402f805e 0x1c0068a4e8423 0xb642acc00b0cba 0xb41f886028ad7) (w 0x1b1416c8886805b 0x1a940f0851687e3 0x145e16c8aa5146a 0x190a301c8a10ad5)))) (q (q (q (w 0xa4c0f082b101d2 0x265c30182df1126 0x190e2b285731332 0x1bd411188c70bd1) (w 0x180c32181b10e06 0x26442b989990aca 0x158410a86028c87 0x180e2b082d9019e)) (q (w 0x15844508a7b1549 0x1cdc3d8c9270ec7 0x25ca39bc643047e 0x98c2b582df0526) (w 0x8fc2b088a10e6e 0x80c552456b8c86 0x1cde149820392e6 0x7644d847f992e6))) (q (q (w 0x145e2b589910a2e 0x190c11f84bf0ff1 0x44c25fc5610a2e 0x242c2aa45178ae6) (w 0x297439185b70d32 0x1bac22387251322 0x145e25f87250a2e 0x284c134826309c9)) (q (w 0x15bc1fe84270902 0x160c2a785611556 0x1a6430186eb088e 0x1c9428b85b70caa) (w 0xbc4c884bf0da2 0x2a2a213c2dd005f 0x2b7225fc2db04c6 0xac415982db041a))))))) (q (q (q (q (q (q (w 0xbc21388a501d2 0x1bfc25f45178ac2 0xbc28b81b11566 0x137c3f844bf884e) (w 0x26441bf87230722 0x1c5425f802f0aca 0x102c39144df897e 0x137c2b0837f0402)) (q (w 0xc7e16d831e8403 0x12fc18f8a130401 0x264411f802f084e 0xb2c56189ae805f) (w 0x1bc456889408403 0x2ae2165c5b70caa 0xff44bc802f0aca 0xb542b289910596))) (q (q (w 0x802165ca5d005e 0xb2c017823f0ac2 0xb4c5618a8a8403 0x6c42b082d51142) (w 0x2a2a100c02f0402 0x222c31742cb8dfe 0xba205c2fd069a 0xbc27b820105ae)) (q (w 0x29422380da805f 0x238c1328736814b 0x15844cb802f047e 0x1b9c20187b881b7) (w 0x109e55087b68403 0x12fe36c84030f05 0x137e36784030df1 0x1d8a11ac8ff0469)))) (q (q (q (w 0x8fc16c826b0ae6 0x26643d844f781b6 0x33a28bc0db047e 0x132c2b08555924e) (w 0x60432c85b10a72 0x1bd43c78447073a 0x8fc01987910d76 0x1ac428c87048303)) (q (w 0x1b3428c87e08ad7 0x1b022b5c56b12c2 0x120c1ce86af0806 0x111c2c1869f1052) (w 0x1304569820109be 0x156c25d84bd079a 0x15c42a78927154a 0x1554265856b07fa))) (q (q (w 0x145c24b8853047e 0x159406d84f70302 0x36e11f80db0f62 0x234a0c0c57f039d) (w 0x266a1e6c1cf03fa 0x25640e744bb823e 0xbc06d85e50976 0x14c0c040db8ac2)) (q (w 0xdb408781a50352 0xab4013895a8303 0x6042b282d90512 0x60608781a906da) (w 0x43c0c0802105bd 0x20f4136891c8043 0x14c0a785e50562 0x2ab42b081a50352))))) (q (q (q (q (w 0x8fc06d810f0042 0x740554021805e 0x36e2b082ae8157 0x2592087c1110591) (w 0xa7451641818386 0xa261318ad4839f 0xb1a156c0330589 0xcc16142c58066)) (q (w 0xb1e17d84d68587 0x205a164c033100d 0x11cc48444bd8abe 0x11c62388abc8983) (w 0xde2013c02705c1 0xba423e42e183b2 0x11f6270890486f3 0x19ba26bc0331269))) (q (q (w 0xcc3fe44f7893e 0x15562ae88048a2f 0x9ba1b1c4a106c5 0xb9c42e426f838e) (w 0x15ce01989668ad7 0x27122bfc5631085 0x166c28c45b18066 0x180e23b8a108a33)) (q (w 0x28fa321c0331305 0xb9c2fc465988e6 0x19be4508a7a8bf3 0x178a1b5c8a106d5) (w 0xbac2a945e388ee 0x35e0dc80d68aa7 0xbda2c7c58f0c25 0xba448942f785f6)))) (q (q (q (w 0x184e01988d685f7 0x2b234fc2e9130d 0xcd449b40ad8066 0x15562908554866b) (w 0x180a348c5970d21 0xb9c32c460385d6 0x1b3e2b08ac28cb3 0x294a0b3c51502cd)) (q (w 0x2444205451585ce 0x1bc61c983848817 0x73239bc05711a9 0x27ca08fc11f0232) (w 0x1a8c1df83cb05fa 0x1ec600583cc8f07 0x9439b811f14d5 0x5d40d381a5118a))) (q (q (w 0x8208fc02f0042 0xbc08f812313a6 0x1b6208fc2d70043 0x1ec2091c6bb037e) (w 0x2a94106820302fa 0x47c2b088a105b6 0x86010802f047e 0x1c7a017c5010f81)) (q (w 0x3cc4a8411f86a2 0x80e41584c082fb 0xd462b285e50799 0x1ac22b2c7e70e79) (w 0x254c36847378366 0x1c8c0d687048f63 0x1ff616c88348ff3 0xe84402c94f091d)))))) (q (q (q (q (q (w 0x201e2f8844f08a2 0x1cde3d881ad0e6d 0x205e245841d13d5 0x228416986cf0ab1) (w 0x11f42b748438ac2 0x11f62b082930536 0x686552820d0341 0x145a42ec3950981)) (q (w 0x17443ca4887872a 0x1d4c169886e8ba3 0x1b0c55f871890df 0x149c27a48c59426) (w 0x1fe63fc86e6918f 0x179a46bc4550915 0x1bea2f3c4b50036 0xc144c948e3835a))) (q (q (w 0x14ce0ec853291ff 0x1aca482c1550559 0x1cdc3d886eb0372 0x1ec610c82c28e6f) (w 0x1302484c1cd146d 0x8c427e49138722 0x117c21a42318a4e 0x51c19e814289fb)) (q (w 0x24d61db8a9e867b 0x11de38e84770f49 0x5e6004817911a9 0x22a46ac34f0861) (w 0xcd418149378822 0x259619a83aa92a7 0x259e25384a90a81 0x25224bcc48d0115)))) (q (q (q (w 0x24143c048d591aa 0x22a4c1c7150dee 0x264e42389879252 0x254e228844f12a5) (w 0x11de04584771326 0x2da456c8ad1291 0x24dc24740b7839e 0x211c2af84770116)) (q (w 0xc7618e8570839f 0x266a23bc079110d 0x19940e748478242 0x11ce23987ac8ccb) (w 0x221e499892112f1 0x242249bc9210919 0x5cc4ea490983a2 0x11ce23987ba92f3))) (q (q (w 0x155426a820d11d9 0x108420888868aab 0x22a443c08b091e 0x5c431148ed8916) (w 0xcbc1f9499382da 0xfce1b38354865f 0x10444d38953110d 0x23b44a9c55f0116)) (q (w 0xc0a4cac08b0822 0xdd44a249978fa2 0xe2c21e844f125a 0x24cc49d808b110e) (w 0xc44245493b932a 0x265449984731276 0x10bc45343118116 0x221c45688130916))))) (q (q (q (q (w 0x22c188845310aa 0x9412680968623 0x228c0d281a709ea 0x1264445842d06a6) (w 0x24b41d086650b26 0x22c22789531266 0x73e1888887039e 0x261c455891b11d9)) (q (w 0x11ce045831106a7 0x24cc208855f0ad9 0x11cc04584ab094e 0x23a40d341cf839e) (w 0x114c42a835288e7 0x22e04581cf0622 0x941fc41cf8b6e 0x1dc36643118052))) (q (q (w 0x1b7c434871886a7 0x1dc40645b795b2 0x1e453084828ccb 0x171a409c08b0726) (w 0x1ff22e3c08b03d2 0xbc3e147fd84ca 0xb641318894805f 0x221e1d2848e90d3)) (q (w 0x12940ed84a71369 0x1c541c887229147 0x103e2078840914f 0x1ae2456c0870b8d) (w 0x1eb2474c6c703d2 0x131a476c7a10b32 0x28f20fac52903ea 0x1dec39186e701e2)))) (q (q (q (w 0xf4419044c78116 0x7a43bd43cb8796 0x22b439143d18fb2 0x1f12456c7d90ef6) (w 0x662499cab51446 0x22c0ce41998116 0xf9604583e4833b 0x1202242c08b0909)) (q (w 0x22c0cd44818116 0x67e045819e8337 0x11fa241c08b0905 0x22c1f4447f8116) (w 0xfae04583ea87d3 0xe121f3c08b07cd 0x22c1c343858116 0xe0e0458382870f))) (q (q (w 0xe221c0c08b0701 0x22c44f43898116 0x20060458800913f 0x254249dc08b1281) (w 0x22c4b449418116 0x17a604585e8928b 0x257a353c08b0d4d 0x22c3ff49518116)) (q (w 0x164604585908fff 0x15ca4a9c08b1381 0x22c46c45738116 0x257e04589be91b3) (w 0x4aa47bc08b11ed 0x22c00c412b8116 0x1fc604587f08033 0x1fca3fbc08b0fed)))))))) (q (q (q (q (q (q (q (w 0x22c3f747f38116 0x20c604588308fdf 0x14623a9c08b0ea5 0x22c48e45198116) (w 0xde60458378923b 0x24024b4c08b1379 0x22c50449018116 0xf6604583d8930f)) (q (w 0x1a1a348c08b0d21 0x22c2b546878116 0x145604585148ad7 0x285a321c08b0c85) (w 0x22c35549958116 0x8604580208d57 0x5f2378c08b0de1 0x22c437417d8116))) (q (q (w 0x229604588a490df 0x17424b0c08b12c1 0x22c52345d18116 0x22e0458a3c9337) (w 0x10944d7c1ef0915 0x26fe32683e8937b 0x2de43280b70e1d 0x3dc0f4864f07d1)) (q (w 0x1e4362464f8b1a 0xc343ba82690c9e 0x1ecc37087a5019e 0xdfc0ee84a70f92) (w 0xff420884210d26 0x164c1bf89bd0a42 0x33e2c685230032 0x269c291c9811241)))) (q (q (q (w 0x14ea067c593019e 0x269c541848905fa 0xc2229dc51f0b26 0x106c20880d105fe) (w 0x33e28f80cf0a76 0x14fc2bb40d18b2a 0x2694248848f0eae 0x14ee03c85148923)) (q (w 0xe2c36280190f4a 0x1ecc3ba826904be 0x157424887c912ce 0x33c06885610abe) (w 0x1e432740cf8b1a 0x272436040d1861a 0x2a342cb874e8b2b 0x1a4e03b819c8c9f))) (q (q (w 0x672362ca5909c9 0x23fc1c349a580ea 0x1014203862691ff 0x270654d8570937b) (w 0xe1a421c2d71085 0x5540cd49c5810e 0x3ae07585a89393 0x2f61e080bd0c39)) (q (w 0xf0600286791219 0x17a227bc20b09ed 0x19e60cf861d8ff6 0x15ca119c1710465) (w 0xa0c0e5490d8446 0x72e15982b103f2 0x27120fcc52913ed 0xd0c4ce49d3860a))))) (q (q (q (q (w 0x27ce13b878e93ab 0x5e611c805d02f1 0x16340f482770d11 0xf2428889488d13) (w 0x14461d0848c8793 0x1a6a1e6c55d0799 0xcdc2bb4a09910e 0x284e549856c9423)) (q (w 0x298a34dc82f0d35 0x8da02ec00900ba 0x1d40cd417982f2 0x14e40e7867a905f) (w 0x288e2cb87ac942f 0x25421f5c64d07d5 0xc1452845eb8bd6 0x28f64158590945b))) (q (q (w 0x24824efc9df0465 0x20b436e4a3f874a 0x6c40d687af148f 0x2092525c6f900b2) (w 0x12ec47d85e512b2 0x22fc14e8a4b0e2e 0x21d225dc2d300b2 0x27a225dc4bb04c6)) (q (w 0x1be40db87170142 0x1ebc56486c1037a 0xb5402c40a18976 0x28441280530c5a) (w 0x1be40db871702be 0x1ebc56486c1037a 0x61442f40a18976 0x6a40b1801d00b2)))) (q (q (q (w 0x1c5c050810d034a 0x6f456481b70df2 0x28625d86c10f5e 0x28446b85e5884a) (w 0x22440ba80588c5b 0x4340d481a5003a 0x18b437c81af0e2e 0x18b605084bb0d82)) (q (w 0x58e0b1892f1401 0x16442680270351 0x6cc37c871702c6 0xc31686dd0372) (w 0x1c2a013c4bb0d82 0x183c3b08487152e 0x20944758053009a 0x1b740dc86f906da))) (q (q (w 0x12ec36087b31122 0x84c13280270142 0x179427c404d842a 0x13438b81b30dba) (w 0x13605084bb0d82 0x142c37c81b9148d 0x28425d86c1009a 0x25a44ef87b6809b)) (q (w 0x209413287b90f3e 0x6e438b86dd10fa 0x1be443a87bb035e 0x177c16a82d305ae) (w 0x12ec360804d00b2 0x278c40b4027804e 0x29c544404d85ee 0x29e16988748143)))))) (q (q (q (q (q (w 0x29a0b1c6750b21 0x22a402c436d84c6 0xdb42ca448780da 0x121e3ac8059090e) (w 0x165c25dc2d70f75 0x1dbc02c84870ad6 0xdb413544878eb2 0x14b42bc805905c2)) (q (w 0x16425d84870f6a 0x121e069828686db 0x221a25dc39d0905 0x17c4420850b8846) (w 0x17961c884848b2b 0x21c209cc43d0271 0x16415f836d047e 0x16413280a686db))) (q (q (w 0x122a02cc36d0f72 0x177c3b440a79242 0x87c45b436d8066 0x66c16280450026) (w 0x20dc3ff85b311b2 0x189a316c03312a2 0x1df2360c3ff0802 0x1b762cc877b06fe)) (q (w 0x1fba30ec61d0335 0x216a37cc599088e 0x255442d475982de 0x1e0a3b7c9310ec3) (w 0x190a3cfc0050006 0x1da44e6814f0b2e 0x17bc12f877b05a6 0x1dd401582570432)))) (q (q (q (w 0x6a40d3876f0b26 0x24c04887588bdf 0x26fc3ff47598bde 0x29c23d7c30d0edf) (w 0x24442d81a51442 0x27c26047b38126 0x27e3b6864b1056 0xe1c3bd882b1201)) (q (w 0x24841c583a30efa 0xff4245848f08a6 0x1ecc3b4809f07d2 0x1642ae8777061a) (w 0x1dd40d280e90236 0x24442d806d0eda 0x2463ac85ef0126 0x1dea04fc59b0db9))) (q (q (w 0x6ec50282611336 0x167c4e586f30dae 0x1db404789590352 0xdb40488771013e) (w 0xdb404f87f0811f 0x1db404786b90726 0x167a04fc0910ee2 0x1bcc5228a41104e)) (q (w 0x8fc0df81bd0dae 0x1d82130c0910ee2 0x1b5c5228a41104e 0x1ae4130809f140a) (w 0x2443b8823f011e 0x24604988da811f 0x123c21087d11241 0x1f0c1c5809f891a))))) (q (q (q (q (w 0x17be1698a8c84c3 0x1f4421546dd83e6 0x72a215c0090dba 0x2a320e5c42b0ac2) (w 0x10ae0f984b70536 0x15840e58a21055e 0xac1eb82ae8dbb 0x72c3e886dd000a)) (q (w 0xb8c46a43d78ac2 0xf5c470812905ae 0x1d5c2b082af04fa 0x226401681f48253) (w 0x8542b741f58ac2 0x15840e581f50252 0x158415787d1022e 0x58c27841178856))) (q (q (w 0x91c2fe85e88253 0x72e4b785e882c7 0x24120fac2770ae5 0x20e40cf427d9072) (w 0x1e62157c90502aa 0xf5e17782f309d6 0x322215c33b09c9 0x1a0435140c985d2)) (q (w 0xd02174c00902ee 0x21c1c444dd89ba 0x1b7603a88008ae7 0xf9a3acc3910d21) (w 0x180c3d046478c8e 0x100c35747618e32 0x132621684c88f67 0x216449d825507cd)))) (q (q (q (w 0x1d0c42842558d4e 0x8043e1480193c6 0x144e20d85128403 0x209650e858b0f85) (w 0x1b72413c22f118d 0x1b760c786c30b6e 0xe1a41cc37f11d9 0x32433c484d872a)) (q (w 0x3dc1f440c9831e 0xa742ef46798806 0xcc421878090a3 0x246c2ba44fb89f6) (w 0x21c60b8887890bf 0x17340f9829715b9 0x17362b082b30562 0x7cc25b829b0ec9))) (q (q (w 0x15bc19d86c490eb 0x96451c89c1052e 0x36c06585611142 0x1a1a2e6c5cd10ea) (w 0x98c15546c58446 0x9f613e894090eb 0x224613182db15b9 0x1b12454c20d04d5)) (q (w 0xa4c56e46c583c2 0x22a42de48b784c6 0x24fa45fc5cd0ac2 0x1d9414d813b08a2) (w 0x843d088bf04c6 0x158445085cd0032 0xb6c43a45cd89f6 0x1eac2cb87ad117f))))))) (q (q (q (q (q (q (w 0x22fa463c5611142 0x231a45fc5611142 0x158406d82b10056 0xae2b088b70b9a) (w 0x2a9401581f31151 0x1eaa0f9c56103b2 0xac13548a99446 0xb6c552402b83e6)) (q (w 0x2a9245bc56103f6 0x22dc1f680070556 0x158445081f30056 0x1d92015c5cd1152) (w 0x210c015826508fa 0x7ce2af85e08057 0xf4c155c4110611 0x256431543098916))) (q (q (w 0x17365228aad07a7 0x5f2072c0e514d9 0xbac045417d835a 0xbae17386768117) (w 0x272225dc59b0975 0x166c2f245e18066 0x19de2b089c08bcb 0x59a2dec8430b79)) (q (w 0x3bc2054167869a 0xbe617c83ca81df 0xaba02dc05b00b9 0x16644b0405d8066) (w 0xd362ae8554855f 0xf02072c0e5098d 0xbc405e43c18ace 0xf2e1788934817b)))) (q (q (q (w 0x16f2205c00913bd 0xb9c2e344c78ac2 0x159e45f84c68aab 0xf022dec59b1335) (w 0x264445643c1823a 0x27ac1cf83c88b8f 0x26c21e4c92310aa 0x682456c1d90ac2)) (q (w 0x1584450884305b6 0xa6c39688928343 0x12b40d0884305be 0xf3245bc17b0ac2) (w 0x5f4392888912b2 0x78412385fb0b66 0x12744498019124e 0x2284421879105be))) (q (q (w 0x1ba40bd858d0ac2 0x166c3e287db105a 0x15620bec8b70b2e 0x22b41e6c5611142) (w 0x6840be449d85b6 0x104414d8aaa82fb 0x210c3e287bb05be 0x5ec0be8843093a)) (q (w 0x1c920bec5970b36 0xddc288435386a6 0x9ac553820f0166 0x4ec25b833b0836) (w 0x224c14d823b1556 0x1f1416f882d03b2 0x166c2b088a1093a 0x5f4421806d0b2e))))) (q (q (q (q (w 0x2a9c04f40b382f6 0xa6c55584b70836 0x24cc16f81d91126 0x5ec0598843093a) (w 0x1c1204fc5611142 0xb64059c7070b2e 0x210c106849d079a 0x210c2e5413b813e)) (q (w 0xfb40168a0e82f7 0x158415981d9127a 0x217443083e8805b 0x1eec3ed80790576) (w 0x2a920bec5970d9a 0x684059820f85b2 0x4ec2b08843013e 0x4ee1e583e6813f))) (q (q (w 0x1dbc2c8837d0cfd 0xd44553804e8343 0x21c0d08717034e 0x20b404f88a100da) (w 0x3a419d802b0996 0x10441fe82930562 0x12dc135886f0836 0x158411d88930e5a)) (q (w 0x58c1e6829b1556 0x78414d84b710de 0x27c1e685611126 0x246c1bb8040809f) (w 0x226c2888351154e 0xcec421882d1142 0x2aac20d85610476 0x4ea020c3cd0536)))) (q (q (q (w 0xc3c183864d0442 0xd5c3b787ff0d0e 0x1d243c789970f72 0x9ac020804f0f9e) (w 0xff4208841b10de 0x1cb425b833b01d2 0x8ec0f082b11556 0xf3444982930536)) (q (w 0x210c04f85610056 0xfb41e640418d9e 0x104421804f915a 0x7f42b3826a8277) (w 0x10442188ad0276 0x36c448826a82c7 0x210c456856102c6 0x27ec01641638082))) (q (q (w 0x58c016c1fb079a 0x4ec0208843115a 0x13c456802c8083 0x5ec36287c0805b) (w 0x1e1401982db12ea 0x13c01687530042 0x210c020809f0ac2 0x15841b58972805b)) (q (w 0x764337404f805a 0x131c0168561009e 0x17410786fa809f 0x1e140748719010e) (w 0x210c15988d304da 0x842b0802b01b6 0xb4020809f079e 0x228413f800c8057)))))) (q (q (q (q (q (w 0xb6443a405d8ac2 0x158445081ad0df6 0x1b7c38c86dd0ec2 0xac407481090232) (w 0x7dc0fe873d00ba 0x84027802b03c2 0x10404f8561079e 0x10ac2b7402b805a)) (q (w 0x1d8c29982970cee 0xac2e7802d0ac2 0x1cb2027c84301b6 0xac2e7866f0536) (w 0xae2b0802d009e 0x1fc456986f909bd 0x17651e885c809f 0x944127829b0249))) (q (q (w 0xc450872d12b6 0xae0158561098e 0x15144e340db9332 0x20dc339886b015a) (w 0x4242fa82428213 0x36c01787c10446 0x1f0c0f087850066 0x7ec1e780210f8a)) (q (w 0x10404f802b098e 0xf32010c843005a 0x86010826508fa 0xae3f880a51275) (w 0xb656288e30dbd 0x2922017c02102fd 0x26dc2c540418042 0x25dc38c409f870a)))) (q (q (q (w 0x1c8c04387aa814b 0x35608580d481b7 0x2312084c30d07c9 0x2b1c3d5411985b2) (w 0x1ddc081871e8277 0xf601e80c082c7 0xf9a060c02100b1 0xe443c7417b8762)) (q (w 0x43400e81a88343 0xd6c17788f683ef 0x1f620fec38103f7 0x58a107c7ab0a2a) (w 0xf9c1f28a2714ca 0x10fa0b1c3e5023e 0x93e2408485071e 0x2002128c16b1521))) (q (q (w 0x24da13fc60f074a 0x246450542978a16 0x2102158c743153a 0x7640ed894f007a) (w 0xf6232846108d2 0xace19b853f09c9 0x16cc3b6898d0d71 0xaee46c87ff0206)) (q (w 0x12ca19bc0210bbd 0x1fc2aa433b8bce 0x3f413a43518442 0xd641b084ea84eb) (w 0x82c10384b486b3 0x1e3424a878a86d7 0xf36533877886ef 0x12321e7c22305d5))))) (q (q (q (q (w 0x18e41c443e593c6 0x85e10b833e87db 0xcfe1c981bf0fe1 0x10ae0b2892f0b3d) (w 0x29a230c599155d 0x256431240a78a16 0x43c0df800e88cb 0x123a087c11b0242)) (q (w 0xcbc19044698822 0x11f616c800c865f 0x20f224ecadb0f7d 0x24e0d388790126) (w 0x15da25ac98906d9 0xc403944b7842e 0x66403889f48063 0x2a72039c033033a))) (q (q (w 0x28da0ccc9ef1206 0x246a263c22f0a4e 0x13e226fc48b127e 0x248440b44e5884a) (w 0x3c404542f785ee 0x10f44f889b68a17 0x14561c886f88a23 0xfe2075c0eb1379)) (q (w 0x6cc34945338b26 0x2a0c1dd832e8a7f 0x157c20886e112e2 0x157c20886e10a46) (w 0x24844ed82c6865f 0x104419786e10912 0xeec4ed8948858f 0x1b84496832f1242)))) (q (q (q (w 0xb1e163839f0746 0x104416386e10d35 0x157c20881ee858f 0x23fc349432f85ae) (w 0xcbc245439f80ee 0x157c4b2432f8822 0x221c49043a386de 0x104437089290746)) (q (w 0xb1e208848f058e 0x1b9a244c27707b1 0x19f2291c59b06fe 0x11622a2c2d904c6) (w 0x1b8c2b18a5109b2 0xe1c0f081e9060a 0x9dc30286390552 0x166436c85e90ffe))) (q (q (w 0xb741c986e913c2 0x15c36d80e90daa 0x1b402a81a510f2 0x22bc2cf81650da6) (w 0x15142db86af0856 0x15f436b86df0dc2 0x22bc36944598042 0x2b144298959108e)) (q (w 0x1ba222cc6df08b2 0x1db2291c5990a46 0x1dc22a2c6b900ee 0x1b7a2acc77b0b36) (w 0x157426145238a46 0x1b0c29d87a08987 0x20943ad87bf0ee2 0x1b9c07b877a8acf))))))))) (q (q (q (q (q (q (q (q (w 0x2adc2cd8a2e8afb 0x1c0a2c5c75306fe 0x67c0a781550346 0x21c3d441a38f9a) (w 0x176c41b82ac8b97 0x7142d289f5033e 0x79c0f182410436 0x88c3cc87cb04de)) (q (w 0x163400c82bf1042 0x166c230419f8042 0x9bc06787c084df 0x114c1e444618fba) (w 0xadc0cf43c98d36 0x1e3401085ac833f 0x11842cb87df05ae 0xaa40cf82a48b5b))) (q (q (w 0x68c2ee88330b5a 0x8fc2c685cb01e2 0xb5c3c680210ef2 0x1f0423085970fbe) (w 0x104435a419f84de 0x68e2ae889914a2 0x163415181330551 0x17ec2df883304ee)) (q (w 0x1f5c2d881e90bee 0x85436480790346 0xb6c3528263041a 0xe2c3d480210ef2) (w 0x165c3ef87cd12fa 0x67c390826f0f82 0x1f7c16b878d0dca 0x9aa099c4610b2e)))) (q (q (q (w 0x10942ca848b007a 0x14b42cb87df0266 0x1f3413787c108c2 0x1664473403d847e) (w 0x88c11f858b0f0a 0x9404b4133807a 0x840d281a711ba 0x122c54b86a8833f)) (q (w 0x68e4be845309be 0xf4111878906fe 0x76c490420d85ae 0x83421080cf0c9e) (w 0x1e410742a585a6 0x1ba2107c77b0d96 0x165c0be877d01ee 0x83a0bec02100b2))) (q (q (w 0x8402c817d04c2 0xe144ea872482fb 0x22e2ec86330116 0xed41c2886107cd) (w 0x22e429a861b09d2 0xd415b84f703a6 0x19ec01880a3116a 0xd5c04585bb0b92)) (q (w 0x3dc03c83950372 0x1df437486cd10be 0x842cb87d30f3a 0x22e112821d038a) (w 0xda422483b5078d 0x28c45c8137006a 0x1f3c10e85bb0062 0xd60dc80790f36))))) (q (q (q (q (w 0x17640728175033d 0xd2051c23f0042 0x28c2e488b5056e 0x1b2c2be83570372) (w 0x1e6c3bd86e704c2 0x22c3f089970f9e 0x12b42ae894d0a9e 0x85413188a902fa)) (q (w 0x193c05981db040a 0xff423c8225038a 0x1084212802100b2 0x3443b240358836) (w 0x19f4565834d112a 0x99413488f901ce 0xf411f8425006a 0x16415282d307fa))) (q (q (w 0xb5410680210822 0x15dc159848e806b 0x269c490408b8eae 0x1d5c3ae41378abe) (w 0x7bc10ec55d0116 0x1b342cb86ca83df 0x1df42cb877a844b 0x7bc24542a58042)) (q (w 0x1e3a01ac20d006a 0x1e2447385970922 0xf4111820d006a 0x20d42cc874e806b) (w 0x9940f7c2d3007b 0xb5c499420d86fe 0xd601a8133041a 0x4ce3e785970fa5)))) (q (q (q (w 0xda639285970e45 0x1f6a197c32f016d 0xd321dac7bf0b32 0x1b0a1e3c021092e) (w 0x1f02224c6cd0b32 0x1fa4554426f84de 0x16643be446185d6 0x162274c0210ee2)) (q (w 0x153425c855f07c6 0x125423084cb0ade 0x199c2fa88bb0042 0xbac2fb88330552) (w 0xfba175c1e90b1a 0x165c37443e38b1a 0x118607882c687df 0xa1227bc0210509))) (q (q (w 0xa4c010828585ae 0x1f6c2cb87d88a6b 0x13de14984f68b17 0x6940f4832f07c5) (w 0x32c062858b0286 0x13dc166828705c2 0x14d4152864f0426 0xa4c13680350042)) (q (w 0x16643c842cd819e 0x99401e432f8f0a 0xb341498535007b 0x84142893287c7) (w 0xa1616683e30526 0x13a401a8277119d 0xa4e13281ef065e 0x157426a823b0079)))))) (q (q (q (q (q (w 0xa4e0678293076a 0xa4a166c8550791 0x114c166429386fe 0x1e3c2cd8784859b) (w 0x1f7c2cb87dc865f 0xe8e1d1848a8793 0x35a1f1c411091e 0x28c2e440d78af6)) (q (w 0x6e41fe8411116a 0xb5454680b31132 0x894499813305a6 0xd141a386e70f36) (w 0x70c14f82a113e6 0x28e15281e90b16 0xc142be899d0b5d 0x108426280591242))) (q (q (w 0x136c0dc83fd0822 0xb5454680b31132 0x28c161878f05a6 0x13bc27683430926) (w 0x24cc01a80210b1a 0x7a42c581e10792 0x20dc11288a9054a 0x98437387d10ce6)) (q (w 0x1a5a051c293156a 0x108448d814f1242 0x2a34059889901ae 0xa1411f82d305aa) (w 0x79c0f181c30266 0x24cc15281e90b16 0x1b9c3cd87d1044a 0x1e3a06bc2930fc2)))) (q (q (q (w 0xd405180d7119a 0x174c2c98293054a 0x24844ce40a3906e 0x2264285842106d2) (w 0xb4c059874f0372 0x24cc15287911032 0x2a4416f40b38faa 0xafc162814f124e)) (q (w 0x17ec1a185b30166 0x1f5437482451062 0x20dc0518597072a 0x22a401a823f0b1a) (w 0x24cc15281e90b16 0x163441f8293044a 0x136449040a3806a 0x228432784df0476))) (q (q (w 0xa4c499859304c6 0xa940f4858b0146 0x228449040a38526 0x123c210848d0b26) (w 0xfba059c2931266 0xa94010857d01ee 0x1fd438683e681af 0x24cc1fe841b0fca)) (q (w 0x8ee2c989ae8267 0x8ec208813300b1 0x24cc2c980211142 0x1cfc4d3891e8267) (w 0x10444a3880b0916 0x4cc07480d700b2 0x9242fb88590166 0xd4010858d0146))))) (q (q (q (q (w 0x28e14989330b26 0x24cc05184250475 0x166c41a40a38526 0x9dc2f940b3951a) (w 0x16342ac832f0267 0xb5c14980350042 0x161c184423b8146 0x28c0ed856f04c3)) (q (w 0x27f2142c5930476 0x16341428a350266 0xb6c16b80350042 0x8fc29541338146) (w 0x24fc13542858526 0x136c26c88410a8e 0x8ec09984a7050a 0x28e0518293047e))) (q (q (w 0x22a2099c14f1029 0x15bc130822500f2 0x164c149821504c6 0x15c211dc1db0146) (w 0x9ac14d84df10e6 0x25f2130c64f1142 0x2284289826b0742 0xa4c11f823b04c2)) (q (w 0x98c059423b8b26 0x1b0c03c87a084c3 0xb6c13080a30b36 0xa16149823b1266) (w 0xa1436580790f55 0x8ec49982db04c2 0xbaa051c2930146 0x9dc24a86890a9e)))) (q (q (q (w 0x1efc2cd87d88477 0x25f444684de850b 0x1e409984d6853f 0x1da414f86b90eda) (w 0x843ba85590ef2 0x1ada099c2d70526 0xa4c4be8a9708a6 0x1f242ae88a28543)) (q (w 0x843e687890476 0xb5c0518035047e 0x90a150c2a10266 0x163426d84c303c2) (w 0xa12121c0a3006a 0xa4c01a82430476 0xb0c30a87eb04de 0xa8419780b304ee))) (q (q (w 0xb6c1498035092e 0x982121c13305ae 0x9be12182db0526 0x1f343c4823b0f91) (w 0x4cc16b8035053e 0xa7a01ac26f0486 0x8401a855d1146 0x9bc12180a3047e)) (q (w 0x15dc231855a806b 0x5f2099c2150916 0x2ad405188a913ee 0x27411f826b09ca) (w 0xd4499841107fa 0x87449240a38526 0xa4c13589330146 0x27601a809d047e))))))) (q (q (q (q (q (q (w 0x24cc04e80a30915 0x193a04ec293006a 0x137a051c1dd03b6 0x89449980a310e6) (w 0x5f601a8293013a 0x15c4045c55d0115 0x137c327829b02fa 0x24cc04e82250146)) (q (w 0x8941318293006a 0xd61498035013a 0x2762af84111271 0x12a405184530b11) (w 0x68e0d1817d8956 0xfa403c82030c95 0xff41c5830d044a 0x122c24688a909be))) (q (q (w 0xe2c29d88a88407 0x10844438a0d044a 0x35c101892108a2 0xa942c5809d00b2) (w 0x844fd817d0346 0x1dda04ec0cf006a 0x263c01a40cf93f6 0x7c447814681af)) (q (w 0x2c419c803f000a 0x13e4245848f112e 0xf200fc09d084a 0xf600f837f0536) (w 0x206a04ec51f01dd 0x147c11f826503de 0xdfc01e856f0932 0x20e2058c035003e)))) (q (q (q (w 0x148c134844901a2 0x27405884a9083e 0xff42af849900b2 0xd401085770ade) (w 0x13a401e89ff076a 0x35a04ec01f06fe 0x206a058c09d0ad2 0x147c11f820d0a7a)) (q (w 0x15c424c809d006a 0xf601e801f0162 0x26ea04ec16708b5 0x2c62af88a11342) (w 0x2cc05888e10139 0x7c01e893305b6 0x1eaa068c03513f6 0x20942b3859b041e))) (q (q (w 0x16411f82db04c2 0xf449980d10042 0x7e01a89fb003e 0x24f201ac4611011) (w 0x217201ec55f1342 0x68c05940d180ee 0x7c00c825f04b2 0x122a059c2db0b1a)) (q (w 0x22e14d85710116 0x106c21089210555 0x24cc051864f0116 0x7c00c825f04b2) (w 0x252a00fc0b30b1a 0x241a045c90b0872 0x1872051c6a301a6 0x1ffa059c01f010e))))) (q (q (q (q (w 0x7c50b40d7803e 0x5f600f85e282cf 0x7140e381c30bf1 0x9dc12081ca8347) (w 0x71e00f82e703ea 0x72e47480790fd9 0x6a40a780e9038d 0x1aec0f7c06d034e)) (q (w 0x80e0f7878083eb 0x11bc50b83fd05c9 0x83600f84470722 0x16143c684ff0991) (w 0x1e1426f843d1216 0x1e4437a878f041a 0x163c0e786990f02 0x83e00f823f0042))) (q (q (w 0x11442278aa71419 0x1df4106877109be 0x71c3b6877b0de6 0x8d40a780e9041e) (w 0x76403681a70352 0xb6c14d82d903ba 0x842c7826905a6 0x9dc4c1420d847e)) (q (w 0x28aa107ca2b1576 0x841698abb0d56 0xe44052421d803e 0x82c3688167100e) (w 0x86c15181d30572 0x55c2d382c30482 0x1c4c38486eb043a 0x21404387230e36)))) (q (q (q (w 0x16d416c820f00fe 0x9dc35385e91066 0xa2c0ee82d31576 0x84515823f12c6) (w 0x1fe134820d003e 0x55e01081f50d71 0x55c03c82030ed9 0x1fc16988f30042)) (q (w 0x55e00f848480ff 0x14da0e9c01f0901 0x7c29841f5803e 0x83600f85848407) (w 0x11fa107c01f0905 0x7c2c1421d803e 0x8ee00f8538844b 0x24ea121c01f113d))) (q (q (w 0x7c4a24261803e 0xa1600f865284df 0x17a20e7c01f039d 0x7c3534293803e) (w 0xa9600f89508543 0x2362155c01f0b21 0x7c09542c5803e 0xb9600f87f08257)) (q (w 0x2452175c01f0fe5 0x7c3f7432f803e 0xda600f891c868b 0x1a1a1d0c01f07b1) (w 0x7c2b543b5803e 0xf6600f86028793 0x26521f7c01f0c85 0x7c32c4439803e)))))) (q (q (q (q (q (w 0x113e00f86aa8893 0x204a22dc01f1149 0x7c2aa4461803e 0x11fe00f85c688c7) (w 0x1eba240c01f0c59 0x7c0944483803e 0x95600f82548253 0x1dba064c01f0191)) (q (w 0x7c0274485803e 0xae00f802a809f 0x172249c01f0bd5 0x7c15d405d803e) (w 0x130e00f890c8577 0xd42127c01f049d 0x7c19f4351803e 0x7e00f8488867f))) (q (q (w 0x131a244c8330541 0x5c40e8825f05ae 0x964073416d82da 0x5b6117816d13ca) (w 0xb5c0b6825f098d 0x270c051416d9486 0x5b4010822d13c2 0x122415440a382ea)) (q (w 0xaac24a850e82db 0x1e34175878a83a3 0x1e2c5548768845b 0x211c2b244898f1a) (w 0x1e142de8780898b 0x16f43b644c98f1e 0x1c0c0d8872089ab 0x136613b84c289af)))) (q (q (q (w 0xaba26dc4530ee1 0x16f43bd44e98376 0xdfc26a877a89df 0xdb41fe84e90efa) (w 0x1bcc20887710376 0x13e420c86d689f3 0xff41b684d489f3 0x143e4a1862e89ab)) (q (w 0x135626a837f0ef5 0x2ab4522895910b5 0x1b5c291c6b90a27 0x6c40dd81bd0e1e) (w 0x135637984d50a63 0x114c28787751021 0x14d627c84d50ee2 0x1dc429a841b10ad))) (q (q (w 0x1dd418d44d589aa 0x148c387431b89f2 0xabc36b81b1037a 0xff418d877109d2) (w 0xdb426a877d0de6 0x1ae429f876c855f 0x1b5c06b85b31002 0x1044210842510ca)) (q (w 0x1c3c157877502fe 0x63406383be82ff 0xd9c1b981650866 0x253c20e89e307ca) (w 0x5fc3ba84130846 0xdcc38540c7855e 0x284035431b8606 0xbf420483d511ba))))) (q (q (q (q (w 0x12340d381a50636 0x31c0b284550c22 0x2860bf82af0eea 0x1bca063c2d9151d) (w 0xb6c547417f85ba 0x1ae40de84da8637 0x122a1b9c17f0636 0x1bcc0de877109aa)) (q (w 0xdcc18d86b905ba 0xdce050873e8637 0xdcc1dfc5310ee1 0x137c3b843738de6) (w 0x1dd428986d70376 0x279c3b843d58de6 0x1ae40dc81bd0dae 0xdcc379877507aa))) (q (q (w 0x1dc42f886b887ab 0x6b40d881af0dae 0x1bcc3ba83d50e1e 0xefe1df86f287ab) (w 0x1dd41b98a3f1419 0x200a1b9c3bf07aa 0x225c19c803f0156 0xfe2728425091e)) (q (w 0x6e436b83d5077e 0x2ae37983730d72 0x1ae43ba87e5014d 0xa5c0d686d7035e) (w 0x6bc35c877507aa 0x1bcc1df81ad0dae 0x31c053c0ab0e1e 0x38c0c482528157)))) (q (q (q (w 0x1a405786ac818f 0x50a01dc03b13c6 0x2be37782131396 0x1dc40c4c0a10915) (w 0x281c057870f036e 0x2be05586b9014e 0x2ac05384550759 0xce40a64253815e)) (q (w 0x29c129804d0752 0xdbc3ba87e50156 0x119c402404d815e 0x174170877684a7) (w 0x1b450382650ef6 0xdb40b088eb1046 0x1db40db870f0636 0x2bc02682530ee2))) (q (q (w 0x2ac35c8775014e 0x6a400e8142852f 0x57c14b89cb10b6 0x94c3b881b70e1e) (w 0x29c3ba80af009a 0x152a00ec0ab0d72 0x1de2026c0a71396 0x9943bd847714fa)) (q (w 0x225c16a8a070ed2 0x1d440d2813f0282 0x1df4026860902c2 0x2ac35c80a70636) (w 0x1dc200ec76d003a 0x7438781b711ae 0x28405586b9014e 0x7438781b70ee2)))))))) (q (q (q (q (q (q (q (w 0x51200ec0ab0d72 0x136034894f018e 0x29c18d813313f9 0x2a3c35c40698142) (w 0x1b5c0348771037e 0xb64053401d803a 0x11540c4401d803a 0x29e03c83c880d3)) (q (w 0x1bfa055c50d0419 0x2be3de871d0362 0x3e39e81b7001d 0x2932057c45f015d) (w 0x71c06440c784b2 0x48e09187848267 0x1c620a2c11b143d 0xb6c41a4161958a))) (q (q (w 0x2564457873c8313 0x6f416541c7908e 0x6f435d42539596 0x1d1c0d342978dea) (w 0x5c44e1823313c2 0x62612c818882e3 0x8ce0ef81810a91 0x198416183a10436)) (q (w 0x5640f481e70b4e 0x4cc13782a902b6 0xa4c2da860504ee 0x113a18dc2a10d16) (w 0x1dea0c8c31b0322 0xe4c35c839104d2 0x74172831b8eda 0xdb4050877107fa)))) (q (q (q (w 0x1db4277877086db 0x1a2c150436f803a 0xe601c814286e7 0x35a1d4c7b30d85) (w 0x121c35143bf87d6 0xf9601089e087ab 0x641f5c0210b1d 0x24e52280928813)) (q (w 0x290420ec16f14a9 0x242c43582a48847 0x12ac253857688bf 0x77419b8a3a88cf) (w 0x120c3d2433783b6 0xff421286e101ee 0x1643ba833708ce 0x15742af8561112a))) (q (q (w 0x212219bc1db03ba 0x94c5228959155a 0x76c0ee8acd015e 0x215419b82dd0f7a) (w 0x1f441d787a4815f 0xd1432a838b12ce 0xcdc3de85930256 0x1e240578855087a)) (q (w 0x14040e840af85ae 0xb941fe846688ef 0x1e92233c3370f7a 0xcdc3de87d10722) (w 0x119c1c5896709ab 0x135410e44678b26 0x1bfc129844704d2 0x119c3a783370f7a))))) (q (q (q (q (w 0x77405781cf0caa 0x129c2bb83fd03b6 0x22c3e842538956 0x153400c83b104be) (w 0x13d43e68495079e 0x113c161814f0432 0x94c16a878904ee 0x1d3c2c984a9094a)) (q (w 0x15843ba855d112a 0x1a2c14985b50bfa 0xa9443586730542 0x22e0ed81dd015e) (w 0x209c43883551339 0xb9c16a875f08d6 0x8416b877514e6 0xbfc0ed84a503ba))) (q (q (w 0x1e2419b84a90602 0x22e450808b0066 0xad2057c14f089d 0x132c11d41db81d2) (w 0x1c844d286c883bb 0x3e007861884a7 0x125415082771501 0xad6315861f107a)) (q (w 0x22c206806710c5 0x49c096814102d2 0x532033c0210006 0x22c4e741418426) (w 0x49c0a6821305ff 0x84e03380210006 0x17f41c387ed048d 0xc1406b82930c72)))) (q (q (q (w 0xbfc01082150682 0xb54020801911e6 0x1062458825075a 0xbfc020831909b9) (w 0x17a020c48b075a 0xc0c53e834f046e 0x22c16a80990082 0x4fc033812d04b2)) (q (w 0x84001812701c6 0x84c0c3818b05fe 0x502020c2ff04c6 0xac202fc2ff030a) (w 0x17c02040998116 0x84001812700ce 0x10627084bc8007 0xe001826505fd))) (q (q (w 0xed414981cb1435 0x19e045830280bf 0x2462071c08b0fe9 0x22c48d41278116) (w 0x4fe045894e825b 0x2a006c08b0019 0x22c003400b8116 0x50604589a0800f)) (q (w 0x19720c2c08b083d 0x22c50c41878116 0x72e04584568317 0x492109c08b0afd) (w 0x22c19841258116 0xac60458a14846f 0x103a180c08b0e71 0x22c49043038116)))))) (q (q (q (q (q (w 0xcde0458a088663 0x20021a0c08b1521 0x22c18443558116 0x94604582508613) (w 0x11f213fc08b04fd 0x22c17b43ad8116 0xf3e045849085ef 0x137a0ccc08b0331)) (q (w 0x22c14f440d8116 0x103e0458806853f 0xf220fc08b1419 0x22c01d403d8116) (w 0x136045804c8077 0x914036869d09b1 0x6411182930bfa 0x1dc401987c104be))) (q (q (w 0x1e12045c7850042 0x1a4222bc0330bbe 0x1f0c22b825d104a 0x1f040c487c504be) (w 0x1dc04f44578042 0x31a04fc7a10d86 0xccc38840c785b2 0x1e5408185d08667)) (q (w 0xbc417988fc88cf 0xdce01982f186e6 0xaaa235c9fb0f31 0x1d540f484b90cd2) (w 0x1e5c17982ed04be 0x97c3aa447d88ba 0x185a23ec47d05ce 0x1e5a248c2f305da)))) (q (q (q (w 0x19d4248894b08d6 0xbbc15082ab0cce 0x11f43cd82e705e6 0x11ae3aa82d70f3a) (w 0x1dfc3aa82e705e1 0x76c38942e788d6 0x76e17384670ba2 0xf5a178c3730efd)) (q (w 0x784036852f0c42 0x12cc25c83890702 0xaac333882b0cea 0xbcc17782ed0542) (w 0x11f43cd879705ce 0xbc442882f10f26 0xcc428877e85e3 0x1940ed42f381ae))) (q (q (w 0x1e4c1c083950d7a 0x11f43cd82ef05da 0x193431c82e705e2 0x843b541db85e6) (w 0x47410941db83b6 0x10d208ec3c1077a 0x6aa173c3bb05f2 0x2360ba8121011a)) (q (w 0x1a0d5c55f046d 0x49a01ec03d0162 0x7b442740b1927e 0x8412f858e824f) (w 0xfac051802e85db 0xbc6229892885df 0xb6c179c2591475 0xbbc17cc3eb0042))))) (q (q (q (q (w 0xeec537899e85df 0x15ba0cac19505fa 0x157c2b884150d06 0x65217ec06505da) (w 0xfac17782fd0eae 0x8417984b4832b 0xbce16b82f885df 0xc1c4a583470795)) (q (w 0xff41f383e90a86 0x19c43c280310916 0x112c22385c10c8a 0x1d2c342867b087a) (w 0x1cbc280890f06ea 0x3dc17987910f0e 0x843b4819500b2 0xcc3c784fb072a))) (q (q (w 0x1e1217cc1b905da 0x216433c83e914f2 0xd0c21683810c6a 0x147412684f3034e) (w 0x1e2c0778a37061a 0x1e3429389fb11c2 0xb641ca86f505f2 0x13ec12e82ef0d76)) (q (w 0xbcc176878f096a 0x16436c80f7005e 0x840198769032a 0x3bc211809281df) (w 0xbc0108033096a 0x1d02017c0210bbe 0xce0e181c91162 0x1aca049c49d0f69)))) (q (q (q (w 0xe4c1d440ef88da 0x13e017804f0056 0x16cc0cac02f01ad 0xa4e0178292849b) (w 0xb920e7c02f039d 0xe3c18b42ed805e 0x3fc1c283890b42 0x76c06b82430c72)) (q (w 0x264c31b42ef805e 0x1dea179c06d01b6 0x2bc3c742f98042 0x5de010877b02ee) (w 0x6bc3e1840f0d95 0x1c1439187f90362 0x45e08b88b285fb 0xb9218bc02f04dd))) (q (q (w 0xb96017848506fa 0x9f21b9c02f0df1 0x169a13ec70505fa 0x1a7c154818103da) (w 0xdd601781db0206 0x118a13ec27d0e45 0x28dc00c821905e6 0x23842c982d7098e)) (q (w 0x288410982370fb2 0x1dec48b88f1000a 0x34c00486a30506 0x34e01784f702ee) (w 0xbf411bc1030485 0x6453b872301b6 0xb5412c802f02ee 0xa0c3bd8281151a))))))) (q (q (q (q (q (q (w 0x1c8c06d82368503 0xa0427b4237805e 0xbf2069c0d30f72 0xa0c08b428185aa) (w 0xbc15241178012 0xa9612c83ac8507 0x474168821908fd 0x4763d581770426)) (q (w 0x4743dc810305f1 0x1eac39183d901d2 0xbc0368244823b 0x1fac4838219034e) (w 0x5dc08e802f0556 0x6e413186ca823b 0xb4c16a8a8d0e0a 0x21f414042138dce))) (q (q (w 0x6208ec11d0426 0x5dc004811d1406 0xbf4350411d805e 0x1c8c01082d50ef6) (w 0x1ee43b3801901b6 0x35c2d9811d077a 0x1b2a109c02f02ee 0x8dc349801904b6)) (q (w 0x40c06b85b30f56 0x17bc140802f0e46 0x1ee410981170ef6 0x6940bb811d077a) (w 0x34c0bb811d019a 0xee01d804c822f 0x63401d8a7500d5 0xee00480df08aa)))) (q (q (q (w 0x33421982b100a1 0x37c22a803b031a 0x45c3c7817704fa 0x14fc13f86ca8077) (w 0xbc08180d70b66 0xb12026c77b0f56 0x1b9c02682fd1466 0x1dec13b81030076)) (q (w 0x1c8c08b878f0042 0x203201dc02f0f72 0x843bd824d05ca 0x1b9c10080f3036a) (w 0x1f0c3dc87230f56 0x36c1528018809b 0x10fc10e4051805e 0xf2c27e838d0fc2))) (q (q (w 0x12141f383070762 0x35c32687cf0e92 0x2a32035c02f03b6 0xff444c82bd0516) (w 0x27d44ec860700d6 0xa9400c81e707a2 0x81c02880c902b6 0x20cc23882a90e0a)) (q (w 0xa8413786550b66 0x5dc3a4812b01ae 0x13409787c30f56 0x1e3c13b829d0076) (w 0x1c8c3dc8103022e 0xee17c802f03b6 0x6d4072825d0031 0x1c1436580990f86))))) (q (q (q (q (w 0x1b9c07883790a7e 0x1dec06b85b30e46 0x28cc1b4404d805e 0x9dc02680d501be) (w 0x1eac0bb80210ef6 0xef406981170f1e 0x5dc43d803b8076 0x1eac02787c2809b)) (q (w 0xc4030404f8f72 0x196c20f403183b6 0xb6c02780310716 0xae415b8259151a) (w 0x3a403686cb04de 0x6940d388af13da 0x5dc3e78749016a 0x1b9c09585bb0f56))) (q (q (w 0x843bd8277009a 0x1c1401d81170f1e 0x1b2a018c02f054a 0x1c1401881b913da) (w 0x1b9c01d8177054a 0x27ec3514031809a 0x3a406682a907a2 0xec0bb8009034a)) (q (w 0x1dec13b82a11066 0x6408b878f0042 0x98200cc02f0062 0xbc1234031805e) (w 0x13e0178244809b 0x672028c02f0491 0xbc0cd4061805e 0x2d601782a680d7)))) (q (q (q (w 0x90a066c02f0551 0x76c45c40d3805e 0x35e017846e81ab 0xaaa06dc02f0541) (w 0x76c2d140e5805e 0x60ed800081e7 0x16a208bc1db0b4d 0x76c23a411d83b6)) (q (w 0x76c17a4177805e 0x66e0ed861a831b 0x189a0cec1db10ed 0x76c2ce420183b6) (w 0x8de0ed85a08427 0xb12121c1db12a5 0xbc4c64245805e 0x8260ed8208848f))) (q (q (w 0x2762124c1db11ed 0x76c114425b83b6 0x7960ed81e48453 0xbaa130c02f0fed) (w 0xbc1a2426f805e 0x3660ed80d884fb 0x10fa13fc1db13a1 0xbc4b4428183b6)) (q (w 0xa860178690853b 0x27d2083c1db020d 0xbc0be42a583b6 0xa9e0ed836282fb) (w 0x1102154c02f0769 0x76c0ae42ab83b6 0xac6017843882bb 0x1a4a15bc02f0b79)))))) (q (q (q (w 0x76c24042b9805e 0xbae0178482858b 0x4a2179c1db0d81 0xbc12a4129805e) (w 0xbd6017848484ab 0xaa17cc1db1449 0xbc249402b805e 0x176017805c85fb)) (q (w 0x9d215dc02f0575 0x76c1274275805e 0xd16017882e849f 0xcfa0b3c02f02cd) (w 0x76c039433f805e 0xd8e017851480e7 0x2ca1bcc02f0eb1 0x76c07540b3805e))) (q (w 0xdf6017839e81d7 0x11da02fc02f00bd 0xbc15a4381805e 0xe2601783be856b) (w 0x117a1cfc02f0991 0xbc0e843a9805e 0xeb601788c283a3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,711655062921953419),(3,12080971911),(5,12080971915),(6,12080971923),(7,67705675727151245697269793),(12,16107331696),(14,12214255649),(15,58827831959599),(16,183),(19,14362001441),(21,9297861653862831292448),(22,8264852999535111446559),(23,63),(24,53332488683552),(25,1612415116274950179),(26,1013393482733314071),(27,689133216293068935),(28,761192459732680839),(29,131951999737968),(30,139102650990727),(31,1013431422864793744),(32,132505580937369),(38,166029410222094),(39,166029410254862),(40,1360112928808026126),(44,14362787926),(45,914333540908695691),(46,4169428079254035374094),(47,1035927979517403178),(48,1288047087694561294),(50,15503909039),(51,14228750536),(52,123707273224246),(53,1288047087694594062),(55,1612347497450889254),(57,963203790936997240536834424849),(63,12147089423),(69,8892384608998594437216),(70,968376734893351047),(71,1112489175263993910),(72,118209245339783),(73,8486511197880870289497),(76,123709487816849),(77,13577312604388663763017),(78,139103993348301),(79,100953570727747033158467615),(80,123709622239286),(81,118210050777247),(82,1008893184392421391),(83,463914196019830801),(84,900812294048522374),(85,1711436584052170797),(86,1414189110826254383),(87,10402357303),(88,1013430877001801873),(89,355810211233259546),(90,1396146674501730326),(91,963870386419859479),(94,2028471242300489109506482273075206),(95,13652112894997371207764),(96,1753174),(99,96217871917086),(100,247715023680618510),(102,1396146124410372118),(103,129204830912566),(104,100949475365900790123454481),(105,17594266599438),(106,264949393471234821048244518918),(107,508960090381549647),(108,15089589791726120427526),(109,420),(113,119311240405195),(114,424),(115,15235186856),(117,16617317561419300461217300369379508230),(119,6774716040197202074068082422571038),(121,1787947744971800582),(130,118477903405421912725274630),(131,14351814606019314769930),(132,12618036865563303231567),(135,64985629549024475609833505),(137,92369581219870),(139,1823976541990764550),(140,1008905832937685025),(142,1841990940500246534),(143,1035914781552861214),(145,8264979098125117898785),(146,130853964734606),(147,108207937752528516739948551),(148,58830449360938),(149,3383355),(150,15101272268),(153,2176963524517836308502),(155,1013431426690506952),(156,111061009932371),(157,1080990361923018823),(158,108202698242195238399959087),(159,123709622419609),(160,14564384972),(162,8265109706363072757856),(171,1585320401054597152),(174,17530678889124769464139782),(175,87421711753363),(176,8264852999535111446558),(177,103371643899066700337438802),(179,7584153680),(182,279253416822489110),(184,6899902036566760112267),(187,1012721393541430119660534218762),(188,128657223172267),(189,1540347076943732758),(190,355801964828901393),(191,139100435169308),(192,1819518574713471015),(194,14564294809),(195,12081062056),(196,139103254732896),(197,119311106113690),(198,1805998431794724936),(200,163426825712837747556930035743),(202,428),(204,132506252402892),(205,1824012830304206920),(206,1747451636638908488),(207,7895990177304360976528),(208,8855274878243026100282),(209,247723820377620494),(213,995413729243398294),(224,80273610948643),(227,1008924524702474336),(229,139102315413658),(230,94018043199622),(231,413),(232,59380809392170),(233,1585320401323098144),(234,92918531571846),(235,99515601338502),(237,67),(238,202325776801872),(239,194620672491619),(242,255045873156951779398740230154),(247,716104780036300815),(248,10847144907794660253702),(249,16376324249),(250,202317723697232),(251,87421443186823),(252,1892527),(253,55497419007054343252594314072614830150),(254,6774587281134563385326454354542662),(255,12215181455),(256,1837523629186318408),(257,1657386792527921232),(260,56831271407087194603008845420238749727),(262,208915598770268),(263,1585320401323032608),(264,128654136025194),(265,1751918947952836614),(267,128102769434758),(270,1585320401323098192),(274,208915598835804),(276,17531121683048928624328710),(277,203426094538802),(278,70730646787437730873163814),(280,129207784300683),(281,8195009662498192237714924686901287),(282,102266259726495),(283,1769933346462318598),(284,128654538793098),(285,202317723664464),(289,1012735900393213761052850970642),(290,17594266632214),(291,10551893412126692425745),(292,6774587281134231325918179115991110),(293,74357719596934553090179215),(294,287),(295,1010265462141132823407404638240),(296,15101026461),(297,5801348550340646313704295925809174),(298,5682034072250747191318),(301,15089702383366206349318),(304,563012083009781840),(311,58830784872486),(314,11437373171306787553299),(318,53332488618016),(319,14942425704640249831496),(320,15053106169082507141192),(321,416),(322,396364600662482975),(323,100067639189650),(324,12080783472),(327,13726043990878331764818),(329,432),(330,11745353867),(331,6862891436133170233377),(334,563012083009576977),(335,16980385937),(336,68727060914256),(337,1396148323836420134),(338,14351832620417824284678),(339,37480722275694266527842348),(340,3154460710),(341,15052993577442286829597),(342,172627285393434),(343,119309226704950),(344,355801964828868625),(345,128108541386920),(346,579425458483032206671180611639),(347,508960090113040416),(348,10551893412126692392977),(349,6715263409007521685530),(353,172627285393450),(354,17780452830676257114353342652107407378),(355,123709487775768),(356,1360145915297783822),(357,98967322066972),(358,16980517089),(368,16913326249),(369,138554908500148),(370,29319698144468330805903375),(371,1108011966600487066),(372,128655411232915),(373,463919145969901590),(374,53332220182560),(375,1137470048974230552620429335710878773922611210),(376,16980386007),(377,15052993577442018517068),(378,48384350666774),(379,16175079577),(380,193132550029904561722414415878),(381,11437373169657520111647),(382,7785300018),(383,11275575435),(384,12080996520),(385,1139534415615697111),(388,16443515100),(392,1108004270018519175),(394,12027664488512367419398),(395,30790016974870),(397,100062068351030),(398,76171403514796272344826056),(399,139098825302046),(400,9076834030941080535240),(406,102814941585438),(407,1657386792259280913),(408,15101305032),(409,123155905986590),(410,16510492873),(411,139103322177681),(413,59485062437019639940397353020015870024),(414,6198795141982702403718),(415,436897547668365329),(416,15100780698),(418,10551749296938616569873),(420,1486230763086635018),(421,1486246156249423882),(422,1085494518957392046),(424,3800385095994014294027),(425,9297870661063897899023),(426,123708481183889),(428,1630361895557537869),(433,4612194978516896579613),(436,3959832602),(437,1612345298024603689),(438,14564114486),(439,8855446061758579982390),(440,9335151511563212128465),(441,563003285104230429),(442,421969577030705656456758333513648002187274),(443,1053968769124950074),(444,563012083009724495),(445,1062978719843696715),(446,55501070202298671326601762004529307665),(447,2072817),(448,563012083009773610),(449,12322785372643846045710),(450,1504246261309063182),(451,1504246261309030414),(452,47834259308566),(463,8855446063957603205152),(464,58827831918639),(465,8855450584058429055120),(468,68727060914268),(470,11142315338119445266446),(471,12987016787981905813536),(476,1522263958689046546),(483,132506856513710),(484,56628540203022),(485,247614305056154502556540813318),(486,1053968768856514614),(487,1974497),(488,8855473083357954695207),(489,8633792379110902775914),(490,8633895980596311834762),(492,355810211233259542),(497,131956496588944),(498,102815746965650),(499,1540279456911474710),(500,1540279456911376406),(502,1932087675817869326),(503,3959767066),(504,92369514004496),(505,128656887865482),(509,86871955873822),(516,1425454),(517,1058448728984379531),(518,15101296785),(519,15100747921),(526,837756952268292154),(527,15101198540),(531,8634085150470546735193),(532,6774904228239486002617415226482705),(533,10671595655),(548,3948067150369521066031),(551,3959873562),(555,128657894269024),(556,1008924524231794712),(557,56220880485794931382935574),(558,1974503),(560,29319845682389375690997777),(561,463901001343385614),(562,5866767257255587921948),(564,15101255888),(566,100949106403997718168330257),(569,8781708649253664145547),(579,116010692018355),(580,886435798775119776134115835951),(587,1917155),(588,2023651),(589,10551929453568162258970),(603,1098997065998999686),(605,12987016787981905428497),(606,15571017881),(607,7896044216647773003834),(608,12322888959833724805134),(609,481917599077490714),(610,67707778714529591104512096),(611,9298240006267967332527),(616,1621353597059530792),(617,891425031278863905493223014470),(619,8633787881006215995425),(620,481917599413035034),(638,139102315061402),(644,172627285434394),(645,86441110935733452277014553),(647,120960843432138),(648,100950988043956329078448142),(651,37783101309046964621795342),(652,4169432588351824986129),(653,1666467116554543202),(665,1076479072627376278),(674,819734300642762767),(677,10671595670),(681,6288294709540321106910483858055195),(683,15571026037),(691,594280740356571468950361866327),(697,12322780866295170981919),(704,117661301424274),(719,10671595662),(722,14315123789751604543522),(725,15089887040847405711394),(729,3514655),(730,3547451),(731,1008893188151312417),(738,3350805),(742,1053929734247948394),(747,3547421),(748,3383583),(752,10551803340134145040398),(754,12987016787981637378080),(766,3547439),(767,3383607),(768,15101198493),(770,3547447),(772,96217939026059),(774,3350841),(776,15101296841),(777,1396148323836420118),(783,1035908187906162790),(785,1080944184179867760),(789,1053922586415644778),(793,3383631),(796,3514703),(798,3187027),(802,3383639),(803,4280040989702083723286),(804,80273610948686),(806,3514711),(818,86441775126610894857117713),(819,3449191),(820,3481959),(825,3416427),(828,12618009843414642122777),(832,1053958323832209555),(837,3449203),(842,87421241376814),(847,11437373169657520209951),(848,10551929453568162258958),(850,128654941421674),(888,12322861933837510909966),(902,14765604947),(915,9076811512392046551190),(916,72846451619420630209118346),(920,788217355763310608),(922,1053929181136314398),(923,711654513233231905),(927,15101264077),(939,2007261),(946,12080971854),(947,1058448728716075162),(961,1053959970884829322),(975,128657223008391),(984,172634801659954),(1009,12322934001327489499206),(1011,87421711687819),(1013,3481903),(1014,1035927975088218151),(1021,3547423),(1022,132506184818784),(1031,13355924648406880313355),(1038,118208171557017),(1039,118208171548814),(1040,8633913996085943459883),(1042,131956428898385),(1044,3514721),(1045,3481935),(1049,3449143),(1050,123157383282784),(1051,3416379),(1053,1134987379708313724),(1054,837749804301860922),(1058,139101778206877),(1059,118208171483271),(1061,47153494062834282639663137),(1062,12322933991431280402446),(1065,702645114417979425),(1068,3449175),(1069,819735405792378934),(1075,1396148323769171990),(1076,126454374473830),(1077,3416445),(1078,30225248653401504820248600),(1084,96217939001483),(1086,102815008759955),(1087,8486340030308973068315),(1088,788217356300238987),(1089,12987070831177098764368),(1090,10671595535),(1091,123709555286161),(1093,76171182144862937690120394),(1098,126455918166118),(1099,121510531637384),(1100,15503917225),(1102,1666385741552508947),(1107,1080950778497736734),(1109,129207717511373),(1111,14429708435),(1117,3416435),(1118,118208171581587),(1120,16576725078),(1122,1008893188419747873),(1124,761195758670258311),(1125,74659803275195596707840138),(1126,172627285434410),(1128,1008893738108371040),(1130,128657626120331),(1131,15101264029),(1135,8486511180284925698087),(1136,1884387),(1138,6715398548333900587023),(1140,8486322008206566809616),(1141,87421711663243),(1143,203426093613106),(1144,120960373448851),(1145,86871082655759),(1146,118758598451350),(1148,132503366434870),(1149,16576593974),(1151,827018303150502081075037265934),(1155,102816283967647),(1156,76171182144862932320731270),(1157,1711436585461702748),(1159,1657393389933256784),(1160,132506923581645),(1161,100949475365906288218857486),(1163,14094540954),(1169,16980386000),(1170,16510550185),(1172,15101296855),(1173,87421510361227),(1182,139104731463861),(1183,123709823754385),(1184,10551803340134145040406),(1189,13356005721448725102666),(1195,13577312604388730871887),(1196,10671497355),(1198,1630361895557636173),(1199,1504253408134668358),(1205,1108004270019068039),(1206,16175128792),(1212,129207381516427),(1213,118759403757718),(1215,990907380299702411),(1216,135256105222345),(1218,842269349062525062),(1219,4612194984015730008106),(1221,100949475365906288218857546),(1223,16510755051),(1231,1949911),(1233,16175161559),(1236,14765604891),(1237,5866744739803985289270),(1238,8634112112688173015079),(1241,9076770979996205572249),(1242,609138438975003871658447847592),(1243,12322934001327489499150),(1244,1049457471775776918),(1249,842273197621723275),(1250,12322785372643577421855),(1257,12323321301549594304543),(1259,968370137823658119),(1261,15772475607),(1262,1040450275608019079),(1264,842273197286178962),(1266,102816485294234),(1270,96217939001489),(1276,1040450275608092807),(1277,1925351),(1278,100067639099446),(1288,134154915815625),(1289,9076897089032512266450),(1296,98416425255046),(1299,12617969311018801094687),(1300,16510754991),(1301,819741997224288271),(1302,1108013067185471559),(1304,837756402579128347),(1305,8855274911783164182555),(1306,102266662355002),(1307,9298240007917839073450),(1312,96217938993287),(1314,10671562899),(1318,98967322083358),(1323,6862891440531216744481),(1324,16510673071),(1327,15704776851),(1332,92919001432212),(1339,98416962257043),(1343,1085466476847177758),(1347,132503232036894),(1354,16510705839),(1356,963853889651286094),(1361,6862891410292029530143),(1364,13208350699117684908079),(1366,87421443252359),(1367,128651182866538),(1368,6774785364839402055363476773617711),(1373,837756396002205711),(1376,6862891436128740794384),(1378,711654513232846881),(1381,98967321968656),(1382,6641584557044945133601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b2116c02f0459 0xbc129416d805e 0xdbe017836e84a7 0xbe0ed802f0321) (w 0xb20c8c02111f1 0x24001402d831e 0x2601681608007 0x1c92016c18f08b5)) (q (w 0x58638c86eb06e6 0x239436484d90d75 0x6542d9806b068a 0x8f411441db8812) (w 0x1bc33480e48453 0xed60a7824480df 0xf84121895f05e5 0x66c33640fd81fa))) (q (q (w 0x7d4105850309a2 0xd7c05e419b8476 0xb94069420b864a 0xd7e0a7834085cb) (w 0xab21dfc347101d 0x1b8a1e0c2c30092 0x16921ebc6c7037e 0xfb40ca43eb8426)) (q (w 0x86446643ed861a 0x108e3028292882b 0xe341c2835b04f9 0x412216c1950c72) (w 0x2a8c3884105846e 0x211c45784648867 0xa8c09880cc8873 0x974204413184ee)))) (q (q (q (w 0xa4c3028130887f 0x1bd41698acc8263 0xb5451a444184c6 0x98c0dd844105b2) (w 0x112e26581668883 0x145c3158525136a 0xa241e4839110d2 0xb6407387e70042)) (q (w 0x1b416e883b0812 0x98c2af81a713da 0x59442388bd0fce 0x8400e82d90eca) (w 0x10e2073c44104c6 0x43a073c0e70376 0x332087c1a911d6 0xa4c13b88e90c0a))) (q (q (w 0xb741f8812305c2 0x5940d280e905aa 0x22f408787310812 0x8400e80e710a6) (w 0x2b12073c1bf08f2 0x6d407385b707f6 0xbc00e40e788f2 0x39c22c402f8042)) (q (w 0xb1c36f40e788f2 0x6d645e84c4821f 0x8400e88df0261 0xb8413541318812) (w 0x43c3c281310ffa 0x51430482dd036a 0xb540738165034a 0x6e40e386c28263))))) (q (q (q (q (w 0x39c08781310df6 0xcdc18180b08263 0x84c25185a48163 0x9dc10d82210a92) (w 0x24941f84145838a 0x4da0dac4110abe 0x123c09bc55f066a 0x104409881b98916)) (q (w 0x221c19841318262 0x88620881c7881a 0x39c08781b30369 0x31c09882210e6e) (w 0x43e09882210e6e 0x4c4087825d0b6d 0x6d646f816c821f 0x98c04c82d31069))) (q (q (w 0x1c6439d802e84d7 0x1e1408784090262 0x39c04c826b01ce 0x39c110800881cf) (w 0x115439b40098262 0x39e09880090b6e 0x24a2087c2370c51 0x4c400485b701ce)) (q (w 0x2420981b88013 0x4cc55d80c881cf 0x45400181d48193 0xde08a80368263) (w 0x42c099c419028d 0xc09941b981c2 0x38401b81b903ae 0x7040178a34806f)))) (q (q (q (w 0x2934003800d0016 0x98c00482d5006e 0x20d2017c25d0812 0xde1658a4d0362) (w 0xbe073802f04c6 0x24017829b03e5 0x3860738119005f 0xe608a8039000d)) (q (w 0x240858003001d 0x456073802f118a 0xe408a8a690679 0xe6070802f0012) (w 0x2e003800b001d 0x26e2007c31900cd 0x10642af85750262 0xfe40118216822b))) (q (q (w 0x45400540238296 0x2401c80df01c2 0xbe073802f118a 0xe60618a690019) (w 0x1c061c2dd1191 0x207440f8053012e 0x1e004802f05b6 0x152c42582f111a1)) (q (w 0x4440038a410072 0xb6c40e881f00a6 0x20f2003c009005e 0x211c16b8039089e) (w 0x8400e82db000e 0x53c40f80530222 0x1e004802f103a 0x50c20b81f70151)))))) (q (q (q (q (q (w 0x44440f8299028e 0xe600481d9005e 0x20740ba816505bd 0x2401780070072) (w 0x264358282800f 0xbe16c82630d49 0x3a402b817b12fd 0x167c215854b0c56)) (q (w 0x1f741ce821d087a 0x9c16c86a504ca 0x1c0ca88290c9a 0x1c840df86e502be) (w 0xbe01786c9036e 0x84410a85570449 0x1f7c01783fd08f6 0xbe141886b05ba))) (q (q (w 0x1b240dd85cd0dc9 0xbc38184d7037a 0x99416d86a4805f 0xbb41c987a88073) (w 0x14e2e686c9005e 0x13fc08682170a81 0x8340a3814d0716 0x1c0c14c8373088e)) (q (w 0x173401786a505b2 0x1a6401c87df04ca 0x10a43eb4039839e 0x164c29089b30f52) (w 0x18e412f84090072 0xff42e686c9032a 0x12bc066409780a6 0x153c13b87d70a92)))) (q (q (q (w 0x132c2ba85770aba 0x843bc83df0476 0x1f741ce805307fa 0x173436483b1012e) (w 0xa0c45d81cf0cf6 0x26ca04bc2930c0a 0xff404b87b70abe 0x1a9204bc3b100a6)) (q (w 0x2a62b889250536 0x132c2ab40df87fa 0xe7413b823b05fa 0x37c2c980390fba) (w 0x73c029867b07fa 0x1b240108779012e 0x232431540398b9a 0xb4c14381710d4a))) (q (q (w 0x1e3416a887d0042 0x111c11240398072 0x73c34c854f0fbe 0x7cc16a870305ae) (w 0x18ac001870280a7 0x25ac074810b1282 0x9dc17e83b107ee 0x6542d980530f1a)) (q (w 0x157c20c81f30a9e 0x1c840108779005e 0xbc12240038072 0x1c8400187b70206) (w 0x14e01087790072 0x14c0aa82dd0e05 0x25e3c680390e42 0x21b430580ab0319))))) (q (q (q (q (w 0xa4411240ab857a 0x191a055c0ab01bf 0x3861d9855107fe 0x1edc01784010061) (w 0x81c0b640e78006 0x4bc00480e70156 0x9dc04b87df01c2 0xc3db81030f1a)) (q (w 0x843bc80390e42 0x9dc18b87450f96 0x843bc81030f1a 0xc3db80390e42) (w 0x39e21f86c88013 0x67412d80730102 0x1f2c3a2840105e6 0xc3db8103005e))) (q (q (w 0xe439080210ef2 0xc9400b80bc80e7 0x1cc24d410b82ae 0x1c840108779005e) (w 0x93400187b70072 0x40c3c6827701c2 0xe439080210ef2 0x2422180030f6e)) (q (w 0xfa2039c0970fbe 0x19344148a270216 0x93424d815b032a 0x1edc081802f00e6) (w 0x1d1401c87210006 0x843bc878d0f96 0x25c3ef80090886 0xfa4192815680e7)))) (q (q (q (w 0x386221828105e6 0x1f5c1fe855d0151 0x40c00d81ed07d2 0x843bc80030f6e) (w 0x1422054c0390e42 0x33407080a904b6 0x20dc41988590caa 0x1a842ed85dd0bb2)) (q (w 0x25c3ef800900e6 0x1f2c3a2878d04ee 0xc3db8103005e 0xe439080210ef2) (w 0x1f7413486c88013 0x1752039c3970732 0x7b40c182fb1066 0x16ac3eb86c900c6))) (q (q (w 0x81444c8263057a 0x9c406e82d30d4a 0x843bc87cb0e8a 0x1c0c30685c5025e) (w 0x54066406385aa 0x40c2ec85ff0d42 0x81c06f82bc812f 0x2a6081869f019a)) (q (w 0x1c6040807101cd 0x1a842ee88330151 0x18c04b869900e2 0xb54381815101b2) (w 0xbc3a283fd07fe 0x1c8409780210ef2 0xb5c3ef87b70072 0x183402980030012))))))) (q (q (q (q (q (q (w 0xedc00b811c80c7 0x1a8451383e90086 0x197c32a87fb0c8a 0x1d14031810303a6) (w 0x1c840108779005e 0x14c00187b70072 0x25e017803080c7 0x3740c183650419)) (q (w 0x170c30380a904e2 0x21ac35080710426 0x195c3fd85d70c0a 0xbcc039820f0cbe) (w 0x54c0a8809707fe 0x1d1403182d50e06 0x843bc802f0f96 0x1edc01c8721025e))) (q (q (w 0xc00482d70fbe 0xb54381400380a6 0x1f7c0018039888e 0x1f8a001c00905ae) (w 0x15341a180cd0962 0x22041d8843701d2 0x922004c8d502e6 0xfe43818305088a)) (q (w 0x1f2c4eb812102ca 0xef408d83f680a7 0x9dc00480530c56 0x65431c80a30f1a) (w 0xa4c30282831176 0xe44017827d087a 0x199412e86c88013 0x6542d980090e42)))) (q (q (q (w 0x28a43eb87dd0f52 0xff4010877900ca 0x109c2af8407080a 0x2600186e508f2) (w 0x1f72029c08304b5 0x2401782b704be 0xf1c3ee40098f52 0x3dc17582b70fae)) (q (w 0xbc23c87b7084e 0xc37280210ef2 0x2aba031c0090f52 0xbc15b80310072) (w 0xb6c02d40398f52 0xd8c21e87df086e 0x27e43ee862b075e 0x73c32a899f0a42))) (q (q (w 0x1c8416a870302ea 0xff40ca85b30a16 0x843bc82e90072 0xc372802f0f52) (w 0xe603180090812 0xe4c364808d07a5 0x14ac2968aaf06e6 0x1c8416a87030072)) (q (w 0xba40ca85b30a16 0x843bc802f133e 0x10243d480030dca 0x2aba01cc0630012) (w 0x4d408e82b7049e 0xa8c06680f501da 0x1f5c0f4835104ee 0x1de401787cb0e8a))))) (q (q (q (q (w 0x1ea400186e50042 0x73c32a80390f1a 0x2420482930c0a 0xff422585748007) (w 0xf1c3ee85e50722 0xbc0e786550006 0x18c2af80090f52 0x5400b826e8007)) (q (w 0x12402581288013 0x3ec1f08242805f 0x1e8c399820a8073 0x5c172803105da) (w 0xf9c12280d30086 0x1e841f481950c9a 0x5e0ca82eb0c9a 0x5c3d382e50f7d))) (q (q (w 0x5c08f82f4802f 0xe00187c0802f 0x1f4035804b07d9 0x257c1c781090796) (w 0x4043fd88591056 0x36c072803105da 0x12618682eb0526 0x16e0f881170bd9)) (q (w 0x822031c10310cd 0xebc1c8830d12be 0xffc20081fa80e3 0x262c18683af0722) (w 0x1e2c3c08787073e 0x1243b640738f1e 0x40c3b981030e56 0x1e9c15b87d8811b)))) (q (q (q (w 0x5e0468016812f 0x1460e281c300a1 0x2a046c0690de5 0xf2c1c4400b801a) (w 0x36654a84088153 0x3761c68443041d 0x1fec31c83fd06f9 0x37e149819505da)) (q (w 0x20c1c7830b0705 0x77c330811704fe 0x10dc1d883430a9a 0x386273843d086a) (w 0x195412d80dd05e5 0xb940e782450106 0xbcc12740e781a6 0x37e1c980de81db))) (q (q (w 0x3d624f84a112ad 0x18207bc5290811 0x53c12a410981fe 0x14c122410b848a) (w 0x3e408e405381a6 0x23ca029c05301fe 0x63c030802d0132 0xb204cc1950b66)) (q (w 0xdc4491411191ae 0x45622982cd0612 0xd04287816907e5 0x4be22a848d0916) (w 0x4c610f850709d9 0x4ce1ac85030405 0x50e328842d0899 0x4220a3c1a10f01)))))) (q (q (q (q (q (w 0x23fc03041098106 0x1954319865f0ff6 0x536445843680c3 0x374080825b01d9) (w 0x1d243e787e101ce 0x5044c0806681bb 0x19e470891105ce 0x1022024c2f30091)) (q (w 0x146c19040e783f2 0xf140a140ed8abe 0x1d144c3874c8203 0xcc20a1c1c50392) (w 0xd4393848b0632 0x16a0a8c56301d2 0x102202dc2070386 0x158c04c815394b2))) (q (q (w 0x2620a8c1510133 0x2660a88413006a 0x5462f081c70a89 0x1da40ca86f30b66) (w 0xb20abc0690142 0xd520afc24506be 0x44401688f30842 0x40c3508153031e)) (q (w 0x6542d980990182 0xb601081570aba 0x1ae204cc4570811 0xc6a088c39304d2) (w 0xe841a541578042 0x96c0ad863105de 0x21c02880b3085a 0xfe41dd800e82d3)))) (q (q (q (w 0xfda007c56307ee 0x5b620c81f30456 0x5c63c286df04ee 0x9dc0fc81690811) (w 0x42414985fd095a 0x274a084c1950b66 0x25b41fc8409028e 0x1b6435d841904ba)) (q (w 0x3040b880df0212 0x3a408180f901e2 0x65431c855d005a 0x33206fc0db0d16) (w 0x9dc309815900b6 0x37c1ec815280b7 0x5b436d40df8aba 0x3a408180f10182))) (q (q (w 0xb0a084c78104ee 0x10c00a805b0482 0x4240698245019a 0x16d406f878104ee) (w 0x36c14988330d16 0x1aa021c55d095a 0x83c3fd843d1352 0x28ac4e280610c76)) (q (w 0x216c1a780650812 0xfe41fb8305077a 0x1db40c789dd001e 0x3e0ab855d0042) (w 0xf8401c895f0401 0xbb431c83ff0802 0x3c060819504fa 0x1cac3b9876d01d2))))) (q (q (q (q (w 0xb43b8815706da 0x1ae2007c0430042 0x3c15883d9087e 0x3e01080430eda) (w 0x2a016c01f0811 0x2e12c825d0232 0x10e0078039831e 0x13c16481df0289)) (q (w 0xa4c2fe80db0d16 0x77c148854880c3 0x96c33182c900c2 0x68c03181e703c6) (w 0x564419868b0bfa 0x36c14983170326 0x12b40c782770192 0x9c010801d0206))) (q (q (w 0x2f2030c00f000e 0xc1c1878a2706b6 0x654326828501ae 0x153c17e40658096) (w 0x15740ae857104f2 0x27141fe83dd061e 0x18e44db804b00ca 0xe440d880c9032a)) (q (w 0x1e043c78abb0f0a 0x63c03087870e5e 0x9c010801d0206 0x1022032c00f000e) (w 0xcc2021c0650086 0x1960e3840d0842 0x21340f084cb1459 0x1e3c35d804d065e)))) (q (q (q (w 0x19ec31c85fd00ca 0x15740e781950526 0x63c03087811576 0xbfc37b40618086) (w 0x95c1c58095070e 0xb0c1fe8219091e 0x4400d825905ea 0x18c02d825d03c2)) (q (w 0x16d40c9815502b6 0xa4c22786391066 0x40c0c7819501b6 0x9dc2048007004e) (w 0xeaa008c021003a 0x4200dc48d0c22 0x14a4021800f095a 0x28d2008c0610812))) (q (q (w 0x6bc37a825905b2 0x25403286ba812b 0x10c03084090022 0x198c1194011801e) (w 0x56412d821b022e 0x113c05683c10586 0x16d406d868b04ee 0x10e0f381c30526)) (q (w 0x20cc031800b0812 0x40c0c780db062e 0x7413b8007004e 0x186256800f0042) (w 0x6dc04ac2690d75 0x1843c280110193 0x10c18b4061801e 0x20cc03182770206)))))))) (q (q (q (q (q (q (q (w 0x74003802701b6 0x97c20440438042 0x3c256804301af 0xe9c30040df8022) (w 0x6cc0d686bb0dea 0x4403082f70db2 0x28d2007c00f01be 0x1df2008c2d904c6)) (q (w 0x1de43bd8821130e 0x5fa030c01f079a 0x63c0108a2b0bc2 0xebc043810081bf) (w 0x7a43f68053012e 0x56c0e188df07a2 0x9dc26c855302aa 0x4ac32a822301be))) (q (q (w 0x36c41981950b66 0x1842bc82930bfa 0x14e010800f0006 0x7402181e900c5) (w 0x10e0108007004e 0x102406d883300a6 0x153409c890a80a7 0xe044a582c10686)) (q (w 0xc0a78777079a 0x1a2c0e786990ef6 0x3c141867301b6 0x1512030c0210efa) (w 0x1ac010805304ba 0x1860ca85b300c2 0x37e010815502fd 0x124179851905f1)))) (q (q (q (w 0x9cc2d284cf0266 0x87c109811d055a 0x19ec07d83ef044e 0x19cc14985b5039e) (w 0x16cc03580130506 0x95a07dc245032a 0x12cc0f083050a66 0x9cc16284cf00de)) (q (w 0xfbc10c83690172 0xf341b680fb0182 0x1dcc0078777047e 0x36c33380210e56) (w 0x16cc035806d01d2 0x18406f8245032a 0x1dec02984570006 0x8c25e40618042))) (q (q (w 0x1b8c460825d0832 0xee2011c0c1001e 0x1be2a685490786 0x96c3208023092a) (w 0x3a408180ff01e2 0x9dc0ac80db0d16 0x87c0e840238286 0x12542a481810a0a)) (q (w 0x33400a811700b6 0x50c01180d30c26 0x36c3458833047e 0x8e13b815902b6) (w 0x157c31f81270001 0x153c1e180c10772 0x4c42a6854906ea 0x1f643a487e1092a))))) (q (q (q (q (w 0x199c41982770046 0xa0c33980db0d16 0xc0ac815b001e 0x222000c06100a6) (w 0x16e414083af0976 0x113a011c0f3023a 0x21fa000c0610002 0x16e007818f05ba)) (q (w 0xd8429783750675 0x13ac13e83af043e 0xc8c1a1843d09e2 0x72c21d84350dda) (w 0xec425183c309fa 0x9dc24a854d0a92 0x199c41981cf0caa 0xa0c33980db0d16))) (q (q (w 0x53c0aa815902b6 0x22416e8a328113 0x225202dc18f00b6 0x9643b2408984b2) (w 0x402d844e8173 0x14c22b800300c2 0x401c80528003 0x1e9c07083ae8003)) (q (w 0x5640ad814f04ee 0x19543ec87410f8e 0x1a2c0ca8639039e 0x21fc16e87db01b6) (w 0x3c0108777031e 0x14e000800f0f7e 0x1eb43d184010045 0x262c00b81c3002a)))) (q (q (q (w 0x267c06086a100c6 0x5640ad823f031e 0x16cc095865500a6 0x36c41981950c72) (w 0x53c0a683430042 0x400788e10a4e 0x14e4cf80c0802f 0x149c00b87ab01ba)) (q (w 0x5e09586550002 0x20c3f183270045 0xd0c3b6836f136e 0x1cac3bd877d029a) (w 0x195431c80170ee6 0x84470812b032a 0x4293823f001e 0x5e0ac815b029e))) (q (q (w 0x16e000852700a5 0x494303828b0579 0x541038403054a 0x1a7c085806d0386) (w 0x16c08186a100c6 0x6542d9852704ee 0x5fc00080db1066 0x5600b81550042)) (q (w 0x149c00bc7b1146d 0x843b8827700b7 0x55437d88e105ba 0x3c00a82930b6a) (w 0x1c43b640158002 0x1cac3bd8a9511f6 0x18e4326844f0eee 0x8409581950caa)))))) (q (q (q (q (q (w 0x5400084e7001e 0x184227877080c3 0xfe200ac0150042 0x26dc18286e70832) (w 0x96c318834b0ae6 0x3c40848051085a 0x18e4074819701fe 0x17f406d868b032a)) (q (w 0x1862af815b0526 0x18e1ec87ed0199 0x40c06084e700c1 0x20cc13b800100c6) (w 0x3c00a840901b6 0xf22030c44f0042 0x6d43df8071832e 0x3c010840904ee))) (q (q (w 0x20c05987a08107 0x18600a840900c2 0x1db45158511075d 0x20e204818f029e) (w 0x20c06ec0b30ed9 0x4ac0ca86550c72 0x1dc4010877b0812 0x5600a802100c2)) (q (w 0x96412e83f11189 0x10a030c1b7031e 0x184041c4090846 0xd0c04f4061802a) (w 0x6240a7825d029a 0x10c2048527089e 0x18e43e1801d11c2 0x8406d8833032a)))) (q (q (q (w 0x54007800100c2 0xe8200ac25f0003 0x9a4472406184e6 0x27e2048021075a) (w 0x93c02480eb0209 0xb741a4877d07b2 0x56412d86f30c62 0x1cac3b9815502b6)) (q (w 0x7441ae812b0caa 0x3c01082230eee 0x37c13481da81bf 0x4a42fe809f03d6) (w 0x102411183cd0526 0x84007802d0eee 0xb60008003002a 0x408189a30181))) (q (q (w 0xf240ef409f805a 0x96c331864100de 0x9dc07f819700a2 0x17f406d868b02b2) (w 0x18c20440518526 0x18c081805080c7 0x102427380db1066 0x27c122405184ee)) (q (w 0x54016802100a2 0x23ec0334051801e 0x5dc024406387b6 0x28ac21680630182) (w 0x63c0a7815b0eda 0x6542d9872b0ee6 0x102406e84090eee 0x84016801500a2))))) (q (q (q (q (w 0xf2200ac001001e 0x63c12f8409014a 0x843b8800f0f7e 0x20a00ac001002a) (w 0x6000801504be 0x5741c383270555 0x1e040a3839f075e 0x73c32a87850f0e)) (q (w 0x65c3c781950c72 0x1da407c80ff023a 0x1cbc3c68377005e 0x13ac13c8228802b) (w 0xec41a1854d0252 0xebc21e8435086e 0x19543c287690f02 0x19cc06d868b039e))) (q (q (w 0x241bb878f0506 0x1e2c3c6802101a6 0xbc00a800f0002 0x3c010878d06ee) (w 0x560a7823f0002 0x5f4016c25d0d75 0x5600080150f02 0x3fc07c810f0629)) (q (w 0x9c406a40498206 0x34c066808104f2 0x1b62028c0db1066 0x40c07880c1097a) (w 0x132c26782a900a2 0x199c3c687870912 0x843b481e901b6 0x54204800f0f16)))) (q (q (q (w 0x35200ac0010f1e 0x9e413882a90626 0x1224066822d099e 0x1da43c5878703d2) (w 0x36c33388330f1a 0x6dc08186bb087e 0x1e3c00a8007004e 0x43c280210ed2)) (q (w 0x2aec1e44015801e 0x1da4007878b031e 0x5406b80210002 0x14603a8094802b) (w 0x63c0388abb00d5 0x3c0ca85b30f16 0x18e00080210ed2 0x843b4810300a5))) (q (q (w 0x18c20485270002 0x12c4db4063802a 0x14a025c07d00d6 0x2aec204852700e6) (w 0x1e140c7806301a6 0x73c32a801509ce 0x3c00081950c72 0x6dc00886ba80a7)) (q (w 0x63c3c280530866 0x268c00a40118002 0x1da408180c10022 0x2ca00ac0010042) (w 0x42029c40900e2 0x144204406384be 0x400a80d300c6 0x1e1400880c90022))))))) (q (q (q (q (q (q (w 0x25ec51a40018002 0x30420980e904b2 0x843b480350206 0x3c3c580530002) (w 0x1022008c0210ed2 0x441ec82b9005a 0x460ca85b30f02 0x1cfc1d583390295)) (q (w 0x3042078413091e 0x3a40008103006a 0x1a40a886f2802b 0x401080150142) (w 0xb60ca85b30022 0x3340f087b104ad 0x16d406d883304ee 0x234069806d0526))) (q (q (w 0x91420481550a4e 0xd6000802102be 0x2da016c011005a 0xbdc0c780210332) (w 0x23844888011006a 0x46000802d001e 0x3441fe81c70d75 0x1e2c3c7878105d6)) (q (w 0x7401381030002 0x8400381950c72 0xacc2bb402d801e 0x6c3ab812d083e) (w 0x10c204825d04b2 0x181400088ab005a 0x3c00880070526 0x441e780008023)))) (q (q (q (w 0xb644b87368023 0x1cfc1d584550672 0xd60c7848f0916 0x1a41a080150769) (w 0x2b02021c0210002 0x34c518807700ca 0x10c000818f048a 0x1784032854480a3)) (q (w 0x14400a87690de6 0x40ca85b30086 0x4409740158042 0x4600a80070002) (w 0x58a021c0650001 0x6c1fe83670e1a 0x146010848b091a 0x144228813f0069))) (q (q (w 0x9c00880430e6e 0x6543268015000e 0xf3c0078001031e 0x10f413e40018002) (w 0x4613b80ac801f 0x33407480af0349 0x88c154401584ee 0x8f419582a6806b)) (q (w 0x15e4161816703ea 0x9f41e282930b6a 0x40634043856e 0x1b4447a811280a3) (w 0x33415180e9026a 0x9dc028840903d2 0x414986050e22 0x19ec021816107fa))))) (q (q (q (q (w 0x9dc09588a7056e 0x1c6438a871f0e46 0x10e27380010e22 0x157c492893d1469) (w 0xe7c03983fd0182 0x1460ca88290c72 0x14e3248a451531 0xebc18680f503f9)) (q (w 0x18e20083ff0722 0x1a5454c810d00a5 0x188c52086e680cf 0x290430f406f8032) (w 0x1bc03186e3148a 0x19e11f840300ce 0x19c176825d1049 0x8c4293899f0182))) (q (q (w 0x20a431c88e109ce 0x19e0e7867b032a 0x4840d488c10621 0xff41ed88af0c3e) (w 0x30c44a4077856e 0x24c52282db0c3e 0xebc21e897900ee 0x1fb41e881e9056e)) (q (w 0x14400a80670812 0x65414988290c0a 0x14602184e70042 0x5446f81890811) (w 0x1443c282930c0a 0x2422028c0430042 0x19e29388af0122 0x19c06088cd00e5)))) (q (q (q (w 0x8c42938a370432 0x18e402188e109ce 0xa4c2da81951052 0x7a400a407780a2) (w 0xc4203ec61f107a 0x211c0d4802b07fa 0x3a041c42b0242 0x3e4ac8979104a)) (q (w 0x22bc03e855f0105 0x14400782930c0a 0x23603b84090086 0x2914380842b00f9) (w 0x1f6c04b809306c6 0x540f487ed07a2 0x102404680c100e6 0x18e4273802100ee))) (q (q (w 0xa4c30281951052 0x1ce0218051001e 0x5446f805b0811 0x16d430288e10042) (w 0x1cc3c282770526 0x1022021c04300a2 0x30412f826901de 0x1c7c0ca86391346)) (q (w 0x14600087190e2a 0xff4217802907e9 0x211c01581a50352 0x1ca403e842b0242) (w 0x1814457825f0812 0xa6470837f0526 0xa402dc17308e5 0x1aea014c8e10a3e)))))) (q (q (q (q (q (w 0x1e2c25f846d155a 0x23a2039c0c10f02 0x1c04556844708c2 0x7a43f687db0126) (w 0x18e40108073002a 0x1ce1498605032a 0x10ac03982690055 0x14c1f680928057)) (q (w 0x69c074806d04aa 0x1f4522816f034a 0x30414986050056 0x97c20487290686) (w 0x14402d837f0052 0x35a014c8e10a3e 0xa4c302801511be 0x10c02880290f0a))) (q (q (w 0x21e2014c9fb0042 0x44204402b815e 0x14e2af8a128087 0x244c20080090795) (w 0x153c1d880530182 0xefc4ae85490a9a 0xadc1d7873507fa 0x1c5438f872304ee)) (q (w 0x18e438d87090e22 0x36c34581951052 0x2f2039c2830ce6 0xd5c227839b005e) (w 0xff40a082ed0062 0x15342a783b100a6 0x5424a81ed0a92 0x1e8c39987ab04ee)))) (q (q (q (w 0xa4c30287810f4e 0x403980db0d16 0x132c130828e805f 0x157c029856d0762) (w 0xc42a780be8063 0x6740c6863d0d1e 0xf144ae80ed0646 0xe7c0a383af07fa)) (q (w 0x20a43c3878f06ee 0x19cc06d868b032a 0x14a018c3db0506 0x187c1d8849511de) (w 0x2444578295056a 0x36c34582b707fa 0x188a029c00100e6 0x24402980190056))) (q (q (w 0xc413b80110812 0x1cc14985b5005e 0x6600080290006 0xa5452f80af0f05) (w 0x1e04008802b8812 0x2a2017c2930b6a 0x3f44af83470012 0x262c48983af0802)) (q (w 0x1e3c1cf8147061a 0x20a431c87870f16 0x36c3338033032a 0x1b4260819a8063) (w 0x184c227814f034e 0xebc1e2840101fa 0x18e415b839101ea 0xa4c30281951052))))) (q (q (q (q (w 0x1ba029c1cf0cf6 0x14c09d8679052a 0xcc01880110812 0x1cc00c80c1005e) (w 0x65432680030002 0x36c33382930b6a 0x237c01a40198052 0x843c284570812)) (q (w 0x6601480190006 0x51c1fe81dd0ae9 0x73c33d878f073e 0x2b420440318aba) (w 0x16d400181f90067 0xa401882770526 0x115c02140198032 0xa4c2da80190f0a))) (q (q (w 0xca00cc0290006 0x4388827704be 0x1b6419f86ba8063 0x15d440e895907fa) (w 0x20c457841d107a 0x304265855f0f02 0x1e043c584490912 0x10241bf86670042)) (q (w 0x16d406d803104be 0x97c20480110526 0xa4c2da80310116 0x64014845d0006) (w 0xa616d80b88033 0xd2018c2db0111 0xce01087810fda 0x10e010808f1529)))) (q (q (q (w 0x238442d809d0079 0xf601089db115e 0xf40608063019d 0x3c31c88290cf6) (w 0x1db41b78195039e 0x1dec27380010e1e 0xf601080190ee2 0x59442d89ab0349)) (q (w 0xd8c00786f30856 0x1dec3b6877106de 0x1c3c01e877d0042 0x3e00c80210002) (w 0xdcc1c288850de5 0x4440ca86390042 0x147c02d87290686 0x4387898f011e))) (q (q (w 0x1dc44c784990042 0x1df4010876d0042 0x8400c800f06fe 0x23ec2368408801f) (w 0x98c49282590d72 0x1db43bb82db13fa 0x1dc40ca863906da 0x22644fe403d8042)) (q (w 0x841b6803d05b6 0xde43b6403d8032 0xc01087710ef6 0x6401e877d001e) (w 0x227426140538042 0xd403081e504f6 0xf342048131077e 0x1dcc22e825f0eee))))))))) (q (q (q (q (q (q (q (w 0x19cc06d868b0042 0xf43be80530506 0x3c001876d0ed2 0x132007c0210032) (w 0x1ac4380807903d2 0xe8420440198dee 0xd613b855d14b2 0x181400889ad0029)) (q (w 0xf2201ec2930b6a 0x22ac00d404d91e6 0x14e032845305e2 0x11a420880b10745) (w 0x109401f848a80b7 0x14e0298114807f 0x2422030c29500cd 0xa542938a451482))) (q (q (w 0x126413b801680c7 0x1342048527152a 0x16d4388871f00ca 0x284200bc0010526) (w 0x107c00d83ab0eae 0x19403088ab025a 0x1e0405386ba8037 0x10240f4801500c3)) (q (w 0x19414986050036 0x13fc1bd4067802e 0x8d40f781f5070a 0x18e4470801b0812) (w 0x1e2c0e7867b032a 0x19436387a7072a 0x5e03387d9002e 0x19e391829d0d65)))) (q (q (q (w 0x1c84032806f8e2a 0x5c039c0010e4a 0x1aec1ca890e80ef 0x1e3c3c887810f1a) (w 0xbe01787a880fb 0x123420d80e30a1d 0x1b446540838916 0x107c1c583350982)) (q (w 0xbc041833108a2 0x10240f080c1052a 0x18e401e801507c6 0x1f41498605032a) (w 0x73c33d807700ca 0xa74363403d802e 0xbc3ec87d70fb6 0x5c03283e3007a))) (q (q (w 0x149c204402f80ee 0x1de1178408807b 0x1a0203ec23f0471 0x270c2044083847e) (w 0x22e52084088113 0xd32046c1250811 0x8fc0bc408f847e 0x24e3b384088123)) (q (w 0x102204ac23f05d1 0x8fc2b34097898e 0x27e11f819e813b 0x1022050c9850811) (w 0x10c20440a38146 0xa601484088087 0x102201cc0390811 0xa54204400b8016))))) (q (q (q (q (w 0xc60188408814b 0x1022031c0630811 0x964204401b8036 0x9e0038026814f) (w 0x438f831f0099 0x2aa054c00f0016 0x133c266811d0502 0x4f404282a304ea)) (q (w 0x220c023800b03d2 0x229c489898b0cf2 0x1c6c3848715023e 0x73c34c86550e3e) (w 0x199c42c82930c0a 0x1c640ca863901b6 0x2a43928723004e 0x14400780010e22))) (q (q (w 0x1c8400f800a80a3 0x4007871100a2 0x1843028014803f 0x187a028c1e90526) (w 0x1864ac8a45155a 0x1e0451a807f1225 0xa4c30280150f1e 0x7a41bf81950c72)) (q (w 0x1fc00a878480ff 0xa4c302801f03d2 0x1b8a03fc00f004e 0x21a403087010376) (w 0x10fc03f80618f7e 0x1fe00f800f04c6 0x130403682db0119 0xf401880270052)))) (q (q (q (w 0x62014c37f104a 0x14436381bd05ba 0x8403f8029013a 0x18e414985fd003e) (w 0x3c013837f032a 0x48c2da84148033 0x12640318293146e 0xf406b80d9087e)) (q (w 0x6600f800f0032 0x6a436c810d0839 0xc340368679034e 0x1e143c787811226) (w 0xa4c30280150053 0x65431c80db10b2 0x9a40f4800f004e 0x7c007801900c2))) (q (q (w 0x1e1455887808063 0xa4c30281e9002a 0x7c00c81950c72 0x56018800f004e) (w 0x1c041a181650b01 0x1e40de8a450de2 0x1efc3d386c707ae 0x65431c8031002a)) (q (w 0x7c00780070032 0x66014878a802b 0xa6429808b1095 0xa601481650f05) (w 0x216431c802b0031 0x1c06d819501ae 0x54007801f004e 0x1124008878a8033)))))) (q (q (q (q (q (w 0x6401982930b6a 0x3c01380150006 0x2e005800e802b 0xa200cc9fb0029) (w 0x10fc052800714be 0x3c00c80990016 0x1c4401a8014800f 0x2e00c80010006)) (q (w 0x20f200fcaad1079 0x21142cf842b00ae 0xa5c4ac801e804f 0x9c52b8a45004e) (w 0xc0088a5f0f0a 0x6414985b50016 0x243a005c00f000e 0x1e143c8878f028e))) (q (q (w 0x1174001800b0022 0x16d40e7867b002a 0x1e00380190526 0x84003801d001d) (w 0xf3c0298016800f 0x1a005c9fb000e 0x2c039400f80a6 0x1e32008c007001e)) (q (w 0x1aec1ca800b0542 0x1c03287810f1e 0x92a00ac00f0f22 0x27c0d380f703fe) (w 0x125c1f1844f029e 0x2c01f855d0042 0x19400a800f005e 0x1c1e780070022)))) (q (q (q (w 0x16403c805c8017 0x1db402d800f8d72 0x4387829f0086 0x843bd8777000e) (w 0x4dc00740118016 0x123c032801b0eda 0x1c3c03482af0916 0x1dec3bb80070002)) (q (w 0xf3c010800b0022 0x4540034001800e 0x10f41d4400f8002 0x8403482af0916) (w 0x1de43bd800f0efa 0x1c010800b0002 0x27ec000c007079e 0x8416d89fc801f))) (q (q (w 0xea43be40119132 0xabc245843d0022 0x1de422e877b00d2 0x2c000800f0042) (w 0xcd418e4001800e 0x10442af84690916 0x2e0f480cc800f 0x2007c2bf0001)) (q (w 0x238404b801185ae 0xb5400040158002 0xd0c1678436802f 0xebc24a843d0252) (w 0x73c32a87ad0fb6 0x1c0200cc0010432 0x6e1c087a706c6 0x209200cc2190032))))) (q (q (q (q (w 0x1f843828373087e 0xc00880170032 0xccc00a80990072 0x41c3464019801e) (w 0x53c1d88245051e 0x4a41a184370862 0x12c24a843d078a 0x1eb43ed82b7075e)) (q (w 0x73c32a877d0e9a 0x39441582930ff6 0x6e00d80db0d16 0x2794168808907a9) (w 0x10fc1a9401f8002 0x3e401140278f5a 0x4c37986fd0047 0x1db43d180228053))) (q (q (w 0x4e009802906c6 0x26c1cd83730e01 0x71402285010026 0x73c33d86550036) (w 0x91c21f86ca8027 0x91401380130f56 0x4400f814f00d6 0x26401c8019002e)) (q (w 0xa4c3fd83330006 0x2001c00f002a 0x1dc000400f85a6 0x660b580008027) (w 0x200dc1750001 0x20c000402385a2 0xa64788000804f 0x2015c3e50001)))) (q (q (q (w 0x24c000402f865a 0xce04a80008063 0x201ac40b0001 0x944000403993c2) (w 0xfe4838000807b 0x2021c0a10001 0x8400140018146 0x19ac269400381ae)) (q (w 0xe2022c1070092 0x6c009803114ee 0x297c02140138006 0x4c001801b003e) (w 0x6c00080130f3e 0x12dc0a440018006 0x601080008007 0xaec122840f016d))) (q (q (w 0x35c00a401380b2 0x3c0538300802b 0x1c9200fc015003e 0x194009872100de) (w 0x440a78001000e 0x1e06b801f002a 0xcc419c83a50059 0x4e01e848f0916)) (q (w 0x4b4198893f0e6d 0x4e0098421084a 0x60008007007a 0x84000801b003d) (w 0x98c02f400181ce 0x1e10c80010602 0x15bc2b884e30315 0x61c24380290eae))))))) (q (q (q (q (q (w 0x28dc01c80230b26 0x2a00ac01111c2 0x6ac3be87db016e 0xec01489171216) (w 0xe0c280028017 0x1cdc00580b704a5 0x10f43ab81ab0006 0x6542d98029122e)) (q (w 0x36c41981cf0d32 0x32c13180050002 0x61c013826d018a 0x4400b80390046) (w 0xe0008007002a 0x16069807100d5 0x1e371804100b1 0x160ca85b30009))) (q (q (w 0x24283804707d5 0x2623181d10252 0x9b401182650601 0x267c02c8103019a) (w 0x147c06d883303d2 0x3c4003400b8002 0x6542d980d30d42 0x1d413386c6800f)) (q (w 0x2c44a8007002b 0x23ca003c0030002 0x1c543400b94fe 0x35400440078006) (w 0x33405d828d06d6 0xca40228245016a 0x1ccc24a8aa904de 0x1ec3d487ad0f46)))) (q (q (q (w 0x7a40028081010e 0x20cc07286690a5a 0x15c2002c00101b6 0x1b8c20c83f705c6) (w 0x3a407880591182 0x6542d980d30d42 0x5444a4009800a 0x1600080050012)) (q (w 0x1438f800b0791 0xc0088001000e 0x2b2a002c0030322 0xf2403a826904ca) (w 0x2252003c001003a 0x14001800704ca 0xe0078003150e 0x1607287eb009d))) (q (q (w 0x1afc003c2630ec9 0x16cc1a280b3001e 0x4001814f032a 0x2934131804c8007) (w 0x3c001871f0e1e 0x264fd80038002 0xcc01582190009 0x16cc035814f000b)) (q (w 0x2e0008009032a 0x23cc043800f000d 0x1c62003c0010016 0x64375836300ca) (w 0x1c540338723000a 0x439080110e4a 0xc04780070012 0xe0048001092e))))) (q (q (q (w 0x1c001802f11e5 0xda001c0210002 0x2314131800f002e 0x5c0018013002e) (w 0x160e680388007 0x12003c07d0071 0xe2002c003006a 0x98c006400980aa)) (q (w 0x244015400b801e 0x24003400d8002 0x940058004800f 0x8400181a5034e) (w 0x400288af013e 0x6940d380250042 0x1f401f40098006 0x94000892b1442))) (q (q (w 0x2400181a5034e 0x69408d80068017 0xc0008021034e 0x4005809f0012) (w 0x1400640018006 0x940008a45103a 0xc01081a5034e 0x30036)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h57 h59 h61 h80 h92 h95 h96 h97 h103 h109 h111 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z966,Z2228,Z3574⟩,⟨Z317,Z1267,Z2458,Z3830⟩,⟨Z530,(R u98 Z1742 98),Z2755,Z3955⟩,⟨(R Z695 u30 30),(R Z1979 u55 55),(R (R Z3199 u30 30) u61 61),(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z117 65),Z1037,(R u124 Z2266 124),Z3635⟩,⟨(R Z377 u24 24),Z1355,(R u34 (R u18 Z2560 18) 34),Z3880⟩,⟨Z556,(R (R Z1795 u97 97) u103 103),(R u127 Z2837 127),Z3976⟩,⟨Z761,Z2052,Z3319,(R Z4105 u103 103)⟩⟩,⟨⟨(R Z191 u66 66),Z1141,Z2342,Z3706⟩,⟨(R u65 Z434 65),Z1464,Z2641,Z3907⟩,⟨Z595,Z1850,(R Z2906 u128 128),Z4005⟩,⟨Z830,(R u34 Z2122 34),Z3399,Z4136⟩⟩,⟨⟨Z249,(R u88 Z1218 88),Z2367,Z3773⟩,⟨Z497,(R u63 Z1566 63),(R u124 Z2691 124),Z3933⟩,⟨Z646,(R u34 Z1917 34),(R u127 (R u124 Z3051 124) 127),Z4028⟩,⟨Z917,Z2179,Z3465,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z974 18),Z2250,Z3582⟩,⟨Z323,(R Z1286 u121 121),(R (R Z2482 u111 111) u128 128),Z3835⟩,⟨Z541,Z1752,Z2767,Z3961⟩,⟨Z715,(R Z1984 u55 55),(R (R Z3224 u125 125) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z127 65),Z1044,Z2271,Z3644⟩,⟨(R u88 Z385 88),(R Z1367 u59 59),(R u98 (R u82 Z2586 82) 98),Z3884⟩,⟨Z560,(R u34 Z1802 34),(R u127 Z2850 127),Z3982⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z2059 u103 103),Z3327,(R Z4109 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1155 u55 55),Z2348,Z3719⟩,⟨(R u65 Z443 65),(R Z1473 u61 61),Z2646,Z3913⟩,⟨(R Z615 u92 92),(R Z1874 u45 45),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4009⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2145 98),Z3432,Z4142⟩⟩,⟨⟨Z288,(R u96 (R u88 Z1228 88) 96),Z2371,Z3789⟩,⟨Z512,(R u63 Z1572 63),Z2710,Z3939⟩,⟨(R u109 Z653 109),(R u98 Z1936 98),(R u124 Z3105 124),Z4034⟩,⟨Z935,(R Z2195 u59 59),Z3495,Z935⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1000 82),(R u124 Z2255 124),Z3591⟩,⟨Z340,(R u18 Z1303 18),(R (R Z2487 u80 80) u128 128),Z3854⟩,⟨Z545,Z1765,Z2781,Z3965⟩,⟨Z725,Z2019,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4064⟩⟩,⟨⟨Z146,Z1065,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3670⟩,⟨(R u88 Z398 88),(R (R Z1390 u92 92) u95 95),Z2610,Z3896⟩,⟨Z571,(R u98 Z1827 98),(R Z2880 u55 55),Z3986⟩,⟨Z781,Z2064,Z3335,Z4116⟩⟩,⟨⟨(R u65 Z227 65),(R u88 Z1162 88),(R u109 Z2357 109),Z3749⟩,⟨(R u65 Z450 65),(R (R Z1499 u95 95) u125 125),(R Z2671 u60 60),Z3919⟩,⟨Z619,Z1888,(R u57 Z2971 57),Z4017⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2154 98),Z3445,Z4146⟩⟩,⟨⟨Z305,(R u57 Z1239 57),(R u63 Z2392 63),Z3801⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3943⟩,⟨Z658,(R u98 Z1943 98),(R (R u124 (R Z3120 u92 92) 124) u128 128),Z4041⟩,⟨Z940,Z2205,Z3525,Z940⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1023,(R u124 Z2259 124),Z3613⟩,⟨(R Z350 u103 103),(R u94 (R u82 Z1331 82) 94),(R (R Z2538 u97 97) u121 121),Z3873⟩,⟨Z550,Z1780,(R Z2802 u86 86),Z3972⟩,⟨Z747,Z2026,(R u63 Z3267 63),Z4093⟩⟩,⟨⟨Z175,(R Z1072 u86 86),(R (R u109 Z2327 109) u125 125),Z3686⟩,⟨(R u1 Z420 1),Z1402,(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨Z587,(R u98 Z1838 98),(R (R Z2884 u24 24) u55 55),Z3996⟩,⟨Z788,(R Z2086 u45 45),Z3385,Z4120⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u88 Z1213 88) 96),(R u109 Z2362 109),Z3761⟩,⟨Z471,(R u96 (R u94 Z1538 94) 96),(R u124 Z2681 124),Z3924⟩,⟨Z630,(R u34 Z1906 34),(R u124 Z3004 124),Z4023⟩,⟨(R u82 Z907 82),(R u98 Z2161 98),Z3460,Z4154⟩⟩,⟨⟨Z310,(R u57 Z1251 57),Z2435,Z3823⟩,⟨Z524,(R u98 Z1736 98),(R Z2750 u125 125),Z3950⟩,⟨(R u109 Z664 109),Z1959,Z3177,Z4045⟩,⟨Z960,(R Z2221 u111 111),Z3540,Z960⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z967,Z2230,Z3575⟩,⟨Z318,Z1273,Z2459,Z3831⟩,⟨Z531,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2756,Z3956⟩,⟨(R Z697 u30 30),Z1980,(R (R Z3200 u30 30) u61 61),Z4054⟩⟩,⟨⟨(R u65 Z118 65),Z1038,Z2267,Z3637⟩,⟨(R Z378 u24 24),(R Z1363 u59 59),(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z557,Z1799,(R u127 Z2841 127),Z3977⟩,⟨(R (R Z772 u80 80) u111 111),Z2054,Z3321,(R Z4106 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1151 u24 24) u55 55),Z2343,Z3707⟩,⟨(R u65 Z437 65),(R (R Z1469 u30 30) u61 61),Z2642,Z3909⟩,⟨(R (R Z612 u80 80) u92 92),Z1852,(R u57 Z2920 57),Z4006⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2125 34),Z3412,Z4137⟩⟩,⟨⟨Z261,(R u96 (R u88 Z1225 88) 96),Z2368,Z3774⟩,⟨Z498,(R u63 Z1568 63),(R u124 Z2693 124),Z3934⟩,⟨Z647,(R u34 Z1922 34),(R u127 Z3061 127),Z4029⟩,⟨Z922,Z2185,Z3467,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z985 18),(R u124 Z2252 124),Z3585⟩,⟨Z328,Z1288,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3837⟩,⟨Z542,Z1753,Z2768,Z3962⟩,⟨(R u94 Z716 94),Z2011,(R u63 Z3235 63),Z4059⟩⟩,⟨⟨(R u65 Z128 65),Z1046,(R u109 Z2309 109),Z3658⟩,⟨Z386,Z1387,(R u98 (R u82 Z2587 82) 98),Z3885⟩,⟨Z562,(R u34 Z1813 34),(R Z2855 u103 103),Z3983⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2060 u103 103),Z3328,(R Z4110 u103 103)⟩⟩,⟨⟨(R u1 Z212 1),(R u88 Z1156 88),Z2349,Z3721⟩,⟨(R u65 Z446 65),(R u94 Z1478 94),Z2647,Z3914⟩,⟨(R (R Z616 u80 80) u92 92),(R Z1877 u45 45),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4010⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2148 98),Z3433,Z4143⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u88 (R Z1231 u86 86) 88),Z2381,Z3793⟩,⟨Z513,(R u63 Z1573 63),(R (R Z2721 u55 55) u61 61),Z3940⟩,⟨(R u109 Z654 109),(R u98 Z1937 98),(R u124 Z3111 124),Z4036⟩,⟨Z936,(R Z2196 u59 59),Z3496,Z936⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 (R u82 Z1008 82) 88),Z2256,Z3593⟩,⟨Z343,(R u94 (R u82 Z1319 82) 94),Z2488,Z3861⟩,⟨Z546,Z1766,Z2782,Z3967⟩,⟨Z726,Z2020,(R u127 Z3257 127),(R Z4079 u103 103)⟩⟩,⟨⟨Z158,Z1069,(R (R u109 Z2324 109) u111 111),Z3680⟩,⟨(R Z401 u80 80),(R (R Z1392 u92 92) u95 95),(R (R Z2615 u55 55) u59 59),Z3897⟩,⟨Z573,(R u98 Z1828 98),(R (R Z2881 u24 24) u55 55),(R Z3993 u103 103)⟩,⟨Z782,(R u57 Z2067 57),Z3337,Z4117⟩⟩,⟨⟨(R u65 Z231 65),(R u88 Z1165 88),(R u109 Z2358 109),Z3756⟩,⟨(R u65 Z452 65),(R u96 (R u94 Z1527 94) 96),(R Z2673 u60 60),Z3921⟩,⟨Z620,(R u109 Z1898 109),(R u57 Z2972 57),Z4018⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2157 98),Z3452,Z4151⟩⟩,⟨⟨Z307,(R u57 Z1242 57),(R u63 Z2399 63),Z3803⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),(R Z2747 u125 125),Z3944⟩,⟨(R u109 Z659 109),(R u98 Z1944 98),(R u124 (R Z3121 u92 92) 124),Z4042⟩,⟨Z948,(R Z2217 u111 111),Z3536,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1025,(R u124 Z2261 124),Z3620⟩,⟨(R Z351 u103 103),(R u94 (R u82 Z1332 82) 94),(R (R Z2539 u97 97) u121 121),Z3874⟩,⟨Z551,Z1781,(R Z2804 u86 86),Z3973⟩,⟨Z748,Z2028,(R u63 Z3272 63),Z4095⟩⟩,⟨⟨Z185,(R Z1074 u86 86),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3688⟩,⟨(R u1 Z423 1),(R (R Z1416 u32 32) u60 60),Z2627,Z3902⟩,⟨Z588,(R u98 Z1839 98),Z2891,Z3999⟩,⟨Z790,(R u109 Z2091 109),Z3392,Z4123⟩⟩,⟨⟨(R u65 Z238 65),(R u88 Z1214 88),(R u109 Z2363 109),Z3762⟩,⟨Z472,(R u96 (R u94 Z1539 94) 96),(R u124 Z2682 124),(R Z3928 u103 103)⟩,⟨Z632,(R u34 Z1910 34),(R Z3016 u121 121),Z4025⟩,⟨(R u82 Z909 82),Z2170,Z3462,Z4157⟩⟩,⟨⟨Z314,(R u57 Z1254 57),Z2448,Z3826⟩,⟨Z525,(R u98 Z1737 98),(R Z2751 u125 125),Z3952⟩,⟨Z671,Z1962,Z3191,Z4046⟩,⟨Z961,(R Z2222 u111 111),Z3542,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z970,Z2236,Z3579⟩,⟨Z319,(R Z1283 u121 121),Z2460,Z3832⟩,⟨Z536,Z1746,Z2757,Z3957⟩,⟨(R u94 Z703 94),(R Z1982 u55 55),(R (R Z3201 u30 30) u61 61),Z4056⟩⟩,⟨⟨(R u65 Z125 65),Z1039,(R u124 Z2268 124),Z3639⟩,⟨(R Z379 u24 24),(R Z1364 u59 59),(R u98 (R u82 Z2577 82) 98),Z3882⟩,⟨Z558,(R u34 Z1800 34),(R u127 Z2843 127),Z3980⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2055,Z3323,(R Z4107 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1153 u24 24) u55 55),Z2344,Z3716⟩,⟨(R u65 Z440 65),(R (R Z1470 u30 30) u61 61),Z2644,Z3911⟩,⟨(R Z613 u80 80),Z1855,(R u57 Z2921 57),Z4007⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2128 34),Z3420,Z4140⟩⟩,⟨⟨Z262,(R u96 (R u88 Z1226 88) 96),Z2369,Z3784⟩,⟨(R Z509 u66 66),(R u63 Z1569 63),Z2696,Z3935⟩,⟨(R u109 Z648 109),(R u34 Z1924 34),(R u127 Z3062 127),Z4030⟩,⟨Z924,(R Z2191 u59 59),Z3488,Z924⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u88 (R u82 Z997 82) 88),Z2253,Z3587⟩,⟨Z331,(R u18 Z1290 18),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3842⟩,⟨Z543,Z1763,Z2773,Z3963⟩,⟨(R Z719 u80 80),Z2013,(R u63 Z3236 63),Z4060⟩⟩,⟨⟨(R u65 Z129 65),Z1063,(R u109 Z2311 109),Z3661⟩,⟨(R u88 Z389 88),(R (R Z1388 u92 92) u95 95),Z2594,Z3886⟩,⟨Z564,Z1824,Z2859,Z3984⟩,⟨Z778,(R Z2061 u103 103),Z3331,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),(R u88 Z1158 88),(R Z2354 u45 45),Z3722⟩,⟨(R u65 Z447 65),(R u94 Z1479 94),Z2653,Z3917⟩,⟨(R (R Z617 u80 80) u92 92),(R u109 Z1886 109),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4015⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2151 98),Z3436,Z4144⟩⟩,⟨⟨Z300,Z1235,(R u63 Z2388 63),Z3799⟩,⟨Z515,(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3941⟩,⟨Z656,(R u98 Z1938 98),(R (R u124 Z3118 124) u128 128),(R Z4038 u103 103)⟩,⟨Z937,Z2198,Z3505,Z937⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u88 (R u82 Z1009 82) 88),(R u124 Z2257 124),Z3594⟩,⟨(R Z348 u103 103),(R u82 Z1322 82),(R u57 Z2499 57),Z3866⟩,⟨Z547,Z1768,Z2787,(R Z3969 u103 103)⟩,⟨Z729,Z2021,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z4081⟩⟩,⟨⟨Z159,(R Z1070 u86 86),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3683⟩,⟨Z406,(R Z1393 u95 95),(R (R Z2616 u55 55) u59 59),Z3899⟩,⟨Z575,(R u98 Z1836 98),(R (R Z2882 u24 24) u55 55),(R Z3994 u103 103)⟩,⟨Z784,Z2068,Z3339,Z4118⟩⟩,⟨⟨(R u65 Z232 65),Z1168,(R u109 Z2359 109),Z3758⟩,⟨Z455,(R u96 (R u94 Z1529 94) 96),(R u124 Z2678 124),Z3922⟩,⟨Z621,(R (R Z1901 u97 97) u103 103),(R Z2991 u60 60),Z4020⟩,⟨(R u82 Z901 82),(R u98 Z2158 98),Z3454,Z4152⟩⟩,⟨⟨Z308,Z1247,(R u63 Z2401 63),Z3806⟩,⟨Z520,(R u34 (R Z1729 u2 2) 34),(R Z2748 u125 125),Z3945⟩,⟨(R u109 Z660 109),(R u98 Z1948 98),(R (R u124 (R Z3122 u92 92) 124) u128 128),Z4043⟩,⟨Z950,(R Z2218 u111 111),Z3538,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1027,Z2262,Z3632⟩,⟨Z353,Z1341,(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨Z554,Z1792,(R Z2805 u86 86),Z3974⟩,⟨Z749,Z2031,Z3317,Z4101⟩⟩,⟨⟨Z187,(R u18 Z1083 18),Z2329,Z3697⟩,⟨(R u1 Z424 1),(R (R Z1420 u32 32) u60 60),Z2630,Z3904⟩,⟨Z590,(R u98 Z1840 98),(R u88 Z2898 88),Z4000⟩,⟨Z792,(R u109 Z2103 109),Z3395,Z4134⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u88 Z1216 88) 96),(R u109 Z2364 109),Z3763⟩,⟨(R Z483 u2 2),(R u96 (R u94 Z1542 94) 96),Z2683,Z3929⟩,⟨(R Z643 u45 45),(R u34 Z1911 34),(R u127 (R u124 Z3049 124) 127),Z4026⟩,⟨(R u82 Z914 82),Z2172,Z3463,Z4158⟩⟩,⟨⟨Z315,Z1262,Z2453,Z3827⟩,⟨Z528,(R u98 Z1739 98),(R Z2752 u125 125),Z3953⟩,⟨(R Z692 u30 30),Z1965,Z3194,Z4049⟩,⟨Z963,Z2223,Z3543,Z963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z972 18),Z2241,Z3581⟩,⟨Z320,(R Z1285 u121 121),Z2472,Z3833⟩,⟨Z539,Z1751,Z2762,Z3960⟩,⟨(R u94 Z714 94),(R Z1983 u55 55),(R u94 Z3222 94),Z4057⟩⟩,⟨⟨(R u65 Z126 65),Z1043,(R u124 Z2269 124),Z3641⟩,⟨Z383,(R Z1366 u59 59),(R u98 (R u82 Z2583 82) 98),Z3883⟩,⟨Z559,(R u34 Z1801 34),(R u127 Z2847 127),Z3981⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2057,Z3325,(R Z4108 u103 103)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1154 u24 24) u55 55),Z2345,Z3718⟩,⟨(R u65 Z441 65),(R (R Z1471 u30 30) u61 61),Z2645,Z3912⟩,⟨(R (R Z614 u80 80) u92 92),Z1868,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4008⟩,⟨(R u18 (R u1 Z838 1) 18),Z2140,Z3424,Z4141⟩⟩,⟨⟨Z282,(R u88 Z1227 88),Z2370,Z3787⟩,⟨(R Z510 u66 66),(R u63 Z1571 63),Z2700,Z3936⟩,⟨(R u109 Z651 109),(R u98 Z1932 98),(R u127 Z3063 127),Z4033⟩,⟨Z934,(R Z2193 u59 59),Z3489,Z934⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z999 82),Z2254,Z3589⟩,⟨Z334,(R u18 Z1297 18),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3847⟩,⟨Z544,Z1764,Z2778,Z3964⟩,⟨Z724,Z2016,(R u63 Z3246 63),Z4061⟩⟩,⟨⟨(R u65 Z130 65),Z1064,(R u109 Z2320 109),Z3665⟩,⟨Z392,(R (R Z1389 u92 92) u95 95),Z2598,Z3895⟩,⟨Z565,(R u98 Z1826 98),Z2871,Z3985⟩,⟨Z779,(R Z2062 u103 103),Z3333,Z4115⟩⟩,⟨⟨(R u65 Z225 65),(R u88 Z1161 88),(R u109 Z2356 109),Z3724⟩,⟨(R u65 Z449 65),(R u94 Z1481 94),Z2654,Z3918⟩,⟨Z618,(R u109 Z1887 109),Z2965,Z4016⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2152 98),Z3439,Z4145⟩⟩,⟨⟨Z304,Z1236,(R u63 Z2390 63),Z3800⟩,⟨Z517,(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3942⟩,⟨(R u109 Z657 109),(R u98 Z1942 98),(R (R u124 (R Z3119 u92 92) 124) u128 128),Z4039⟩,⟨Z938,Z2200,Z3524,Z938⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1012 82),Z2258,Z3596⟩,⟨(R Z349 u103 103),(R u82 Z1323 82),Z2511,Z3868⟩,⟨Z548,Z1770,Z2793,Z3970⟩,⟨Z735,Z2025,(R u63 Z3266 63),Z4091⟩⟩,⟨⟨Z172,(R Z1071 u86 86),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3684⟩,⟨(R u1 Z417 1),Z1397,(R (R Z2619 u55 55) u59 59),Z3900⟩,⟨Z579,(R u98 Z1837 98),(R (R Z2883 u24 24) u55 55),Z3995⟩,⟨Z786,(R u57 Z2080 57),Z3341,Z4119⟩⟩,⟨⟨(R u65 Z233 65),(R Z1181 u95 95),(R u109 Z2361 109),Z3759⟩,⟨Z460,(R u96 (R u94 Z1530 94) 96),Z2679,Z3923⟩,⟨Z624,Z1905,(R u124 Z3003 124),(R Z4022 u103 103)⟩,⟨(R u82 Z903 82),(R u98 Z2160 98),Z3458,Z4153⟩⟩,⟨⟨Z309,(R u57 Z1248 57),(R u63 Z2402 63),Z3813⟩,⟨Z522,(R u98 Z1735 98),Z2749,(R Z3949 u103 103)⟩,⟨(R u109 Z663 109),(R u98 Z1949 98),(R (R u124 (R Z3123 u92 92) 124) u128 128),Z4044⟩,⟨Z952,(R Z2219 u111 111),Z3539,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1032,(R u124 Z2265 124),Z3633⟩,⟨Z354,Z1343,(R u34 (R u18 Z2557 18) 34),Z3878⟩,⟨Z555,(R (R Z1794 u97 97) u103 103),(R u127 Z2834 127),Z3975⟩,⟨Z750,Z2051,Z3318,(R Z4103 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),Z1129,Z2341,Z3703⟩,⟨(R u1 Z426 1),Z1447,Z2639,(R Z3906 u103 103)⟩,⟨Z593,(R u98 Z1841 98),(R u88 Z2904 88),Z4004⟩,⟨Z795,(R (R Z2114 u97 97) u121 121),Z3397,Z4135⟩⟩,⟨⟨Z244,(R u96 (R u88 Z1217 88) 96),(R u109 Z2365 109),Z3764⟩,⟨Z486,(R u94 (R Z1551 u86 86) 94),(R u124 Z2690 124),Z3931⟩,⟨Z645,(R u34 Z1916 34),(R u127 (R u124 Z3050 124) 127),Z4027⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2174,Z3464,Z4161⟩⟩,⟨⟨Z316,Z1264,Z2456,Z3829⟩,⟨Z529,(R u98 Z1740 98),Z2753,Z3954⟩,⟨(R Z694 u30 30),Z1971,(R Z3198 u61 61),Z4051⟩,⟨Z964,Z2224,Z3572,Z964⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
