import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2469397 : Store4 := (node (node (node (node (node (lf 155655) (lf 1396146674501828646) (lf 958565) (lf 12214681654)) (node (lf 86321931657363) (lf 175926223011872) (lf 1693419988130267224) (lf 86321931657363)) (node (lf 981886983818403986) (lf 53331750363153) (lf 3424567) (lf 981886983818403986)) (node (lf 1384489) (lf 123709622509721) (lf 15369109520) (lf 1384489))) (node (node (lf 11208417415) (lf 66524816023577) (lf 1080992018976014504) (lf 835651)) (node (lf 47832447049751) (lf 12027736542807803314182) (lf 16980598971) (lf 47832447049751)) (node (lf 10671571086) (lf 132505178546321) (lf 3293509) (lf 10671571086)) (node (lf 102266125508770) (lf 121510733439179) (lf 10201415704) (lf 102266125508770))) (node (node (lf 112710479126669) (lf 1414162721943142426) (lf 925799) (lf 1876070)) (node (lf 118209782210711) (lf 14564335817) (lf 1139544861982818492) (lf 118209782210711)) (node (lf 35736342732817) (lf 14832804051) (lf 3539291) (lf 35736342732817)) (node (lf 16174669993) (lf 68725987057749) (lf 100066161770526) (lf 16174669993))) (node (node (lf 14026940553) (lf 68723570860061) (lf 2007157) (lf 14026940553)) (node (lf 50031738724379) (lf 15906480331) (lf 3277079) (lf 50031738724379)) (node (lf 1417385) (lf 1108003719927611542) (lf 3424633) (lf 1417385)) (node (lf 102816485367955) (lf 123709890863261) (lf 15033720928) (lf 102816485367955)))) (node (node (node (lf 1335443) (lf 828762948696850582) (lf 7047274595) (lf 15369453626)) (node (lf 99516339658901) (lf 614467) (lf 136905775554793) (lf 99516339658901)) (node (lf 846763051944411276) (lf 14027432081) (lf 3506491) (lf 846763051944411276)) (node (lf 1384615) (lf 136904298930389) (lf 138548129792016) (lf 1384615))) (node (node (lf 40134926016521) (lf 136901614297241) (lf 59930565173323) (lf 14362165334)) (node (lf 118207768879251) (lf 14430036103) (lf 1711436585663037532) (lf 118207768879251)) (node (lf 18144022470673) (lf 6107586579) (lf 3342663) (lf 18144022470673)) (node (lf 1941677) (lf 138003407790235) (lf 86871887822876) (lf 1941677))) (node (node (lf 17043571204103) (lf 138001260109995) (lf 843823) (lf 16644874360)) (node (lf 1253401) (lf 14564270217) (lf 3187075) (lf 1253401)) (node (lf 53328528744465) (lf 14832803989) (lf 3408225) (lf 53328528744465)) (node (lf 12953428113) (lf 123709890978005) (lf 15369224222) (lf 12953428113))) (node (node (lf 10134659219) (lf 139100906021045) (lf 8389566549) (lf 10134659219)) (node (lf 50031738740763) (lf 14027432077) (lf 3408159) (lf 50031738740763)) (node (lf 1876141) (lf 66526963769431) (lf 3219847) (lf 1876141)) (node (lf 7852204085) (lf 8265136760400524181660) (lf 1335402) (lf 7852204085)))) (node (node (node (lf 4764917767) (lf 1107986125593821334) (lf 1908841) (lf 123158187999296)) (node (lf 1237015) (lf 1679561) (lf 136905641238713) (lf 1237015)) (node (lf 8117414155484147122316) (lf 16175079633) (lf 3440961) (lf 8117414155484147122316)) (node (lf 1384585) (lf 123709622395033) (lf 95667712540696) (lf 1384585))) (node (node (lf 92919001391241) (lf 136902151184553) (lf 1941613) (lf 131956025983066)) (node (lf 100615582834823) (lf 5973352521) (lf 139105067180253) (lf 100615582834823)) (node (lf 35736342749209) (lf 120410819158163) (lf 3162451) (lf 35736342749209)) (node (lf 11745452175) (lf 1126020867820175514) (lf 119857237147676) (lf 11745452175))) (node (node (lf 10671497359) (lf 1126003273486450842) (lf 16175177961) (lf 16643981414)) (node (lf 972878684850667668) (lf 58829979607051) (lf 3350935) (lf 972878684850667668)) (node (lf 352291) (lf 1540279456911474710) (lf 3539297) (lf 352291)) (node (lf 16174817425) (lf 139103053766869) (lf 136350046027806) (lf 16174817425))) (node (node (lf 12013723795) (lf 106115557138589) (lf 139104664330421) (lf 12013723795)) (node (lf 102814874558611) (lf 13624729743) (lf 3178789) (lf 102814874558611)) (node (lf 56628540153895) (lf 66526963769417) (lf 3539325) (lf 56628540153895)) (node (lf 16443154611) (lf 1585320401054597152) (lf 15369355310) (lf 16443154611)))) (node (node (node (lf 13355786375) (lf 35737953558553) (lf 108807456308923179341512744) (lf 131954281152576)) (node (lf 30238650327059) (lf 1876173) (lf 1121531563521802424) (lf 30238650327059)) (node (lf 1288047087694594062) (lf 123709085556881) (lf 3178821) (lf 1288047087694594062)) (node (lf 58827831877675) (lf 1558296054712647754) (lf 119856968712216) (lf 58827831877675))) (node (node (lf 2885804043) (lf 9150449853405299277976) (lf 139104396091565) (lf 131956428636256)) (node (lf 118208171532435) (lf 14027399367) (lf 1139548161054703836) (lf 118208171532435)) (node (lf 53330676293663) (lf 119861130453138) (lf 3539287) (lf 53330676293663)) (node (lf 12953444525) (lf 53332555817037) (lf 131951865233436) (lf 12953444525))) (node (node (lf 11745222791) (lf 35738222026805) (lf 7852417075) (lf 16912449642)) (node (lf 32437673631771) (lf 6241787981) (lf 3547567) (lf 32437673631771)) (node (lf 1466531) (lf 1108004270019068102) (lf 3359091) (lf 1466531)) (node (lf 3959873587) (lf 139103053766813) (lf 12483584058) (lf 3959873587))) (node (node (lf 14161436819) (lf 139100905906333) (lf 16712130743) (lf 14161436819)) (node (lf 120407194820755) (lf 13960265870) (lf 3309863) (lf 120407194820755)) (node (lf 100616656707719) (lf 136903762043093) (lf 86871082516496) (lf 100616656707719)) (node (lf 12685058197) (lf 15101264080) (lf 105565330604086) (lf 12685058197))))) (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828630) (lf 1908965) (lf 136351656640566)) (node (lf 117108257235091) (lf 175926222979104) (lf 1693419988130267192) (lf 117108257235091)) (node (lf 85837127663781805736280084) (lf 12396716465226405969936) (lf 3359035) (lf 85837127663781805736280084)) (node (lf 3825541159) (lf 136903762043081) (lf 9664512016) (lf 3825541159))) (node (node (lf 13355901063) (lf 101717107974297) (lf 1117020815994978472) (lf 868419)) (node (lf 84022336846697872777953286) (lf 14430052551) (lf 16846119099) (lf 84022336846697872777953286)) (node (lf 10671538318) (lf 8855446076609772716176) (lf 3342661) (lf 10671538318)) (node (lf 7315365933) (lf 138003542139083) (lf 131951596797976) (lf 7315365933))) (node (node (lf 112161729937549) (lf 103916399648939) (lf 925743) (lf 868453)) (node (lf 118209782145159) (lf 15638077641) (lf 2056439) (lf 118209782145159)) (node (lf 53328528777233) (lf 14832836821) (lf 3244381) (lf 53328528777233)) (node (lf 12953444497) (lf 68725987057741) (lf 105563719991326) (lf 12953444497))) (node (node (lf 936828446616682632) (lf 68723839311925) (lf 8389599349) (lf 936828446616682632)) (node (lf 32437673615379) (lf 13758980237) (lf 3522841) (lf 32437673615379)) (node (lf 1482921) (lf 1777753) (lf 3449251) (lf 1482921)) (node (lf 102816619585683) (lf 139103322218653) (lf 835619) (lf 102816619585683)))) (node (node (node (lf 10872832134) (lf 1107986675685277862) (lf 7047274567) (lf 12483084346)) (node (lf 117108525703317) (lf 680003) (lf 136905775554777) (lf 117108525703317)) (node (lf 990878240020267148) (lf 15101206729) (lf 3350935) (lf 990878240020267148)) (node (lf 12416524455) (lf 123709622493337) (lf 85772107743256) (lf 12416524455))) (node (node (lf 9740205152083120300038) (lf 106115288703129) (lf 7181459531) (lf 15369715802)) (node (lf 87421443301511) (lf 117661167575174) (lf 1711436585663037500) (lf 87421443301511)) (node (lf 35736342749213) (lf 102157552558725185994768402) (lf 3424585) (lf 35736342749213)) (node (lf 12684992653) (lf 1126020867820241098) (lf 10940022812) (lf 12684992653))) (node (node (lf 87420906365063) (lf 138001260044443) (lf 1974385) (lf 16913309820)) (node (lf 84628054252200188107194376) (lf 15638012041) (lf 3260675) (lf 84628054252200188107194376)) (node (lf 53330676293657) (lf 9003002018649834406036) (lf 3440993) (lf 53330676293657)) (node (lf 16174817453) (lf 123709890977997) (lf 10604036126) (lf 16174817453))) (node (node (lf 10403094675) (lf 103916399599773) (lf 139104933028053) (lf 10403094675)) (node (lf 87421711769747) (lf 15906611405) (lf 3440927) (lf 87421711769747)) (node (lf 1876149) (lf 53332287348761) (lf 3375485) (lf 1876149)) (node (lf 12416622771) (lf 1843297) (lf 16644333688) (lf 12416622771)))) (node (node (node (lf 4765048839) (lf 1515577) (lf 66527500755017) (lf 15369502784)) (node (lf 30238650343447) (lf 1745097) (lf 136904835801273) (lf 30238650343447)) (node (lf 990895282651824268) (lf 15101206673) (lf 3506497) (lf 990895282651824268)) (node (lf 1908905) (lf 136904298930329) (lf 100065759117336) (lf 1908905))) (node (node (lf 110511187435657) (lf 136901614182553) (lf 68726792478765) (lf 15369764960)) (node (lf 118207768879239) (lf 7047094345) (lf 139105067180221) (lf 118207768879239)) (node (lf 53328528793625) (lf 120410953375891) (lf 3359063) (lf 53328528793625)) (node (lf 11745419407) (lf 1126020317460381850) (lf 123155772080156) (lf 11745419407))) (node (node (lf 11745239183) (lf 1126003273486385306) (lf 16175177937) (lf 16912449638)) (node (lf 7969822186296669536392) (lf 12175328511995280900106) (lf 3416479) (lf 7969822186296669536392)) (node (lf 417827) (lf 1540279456911376406) (lf 3309929) (lf 417827)) (node (lf 864786797510852752) (lf 121510733455517) (lf 138549069316126) (lf 864786797510852752))) (node (node (lf 14161207443) (lf 139101174472885) (lf 1117027413064843444) (lf 14161207443)) (node (lf 120407060603027) (lf 13960298694) (lf 3227941) (lf 120407060603027)) (node (lf 56628540203047) (lf 66526963769369) (lf 3383707) (lf 56628540203047)) (node (lf 12685090997) (lf 123709823844560) (lf 11677777966) (lf 12685090997)))) (node (node (node (lf 10134610055) (lf 66524816023607) (lf 136905372803273) (lf 136352327729216)) (node (lf 47830836371475) (lf 1876181) (lf 1121531562716496056) (lf 47830836371475)) (node (lf 1288047087694561294) (lf 132505178579089) (lf 3195205) (lf 1288047087694561294)) (node (lf 90068884478223274941366282) (lf 1558296054712647706) (lf 123155503644696) (lf 90068884478223274941366282))) (node (node (lf 5033287691) (lf 1531963) (lf 1080994217999302828) (lf 136354475212896)) (node (lf 118209782145171) (lf 14564270279) (lf 1139548161054703804) (lf 118209782145171)) (node (lf 18143888220177) (lf 7852433491) (lf 3211609) (lf 18143888220177)) (node (lf 11745468561) (lf 68725987057755) (lf 138548935098396) (lf 11745468561))) (node (node (lf 11745353871) (lf 35738222026797) (lf 203417436569682) (lf 11745353871)) (node (lf 50029859676187) (lf 7315529805) (lf 3383707) (lf 50029859676187)) (node (lf 10773348927599370633250) (lf 972895731106496662) (lf 3391859) (lf 10773348927599370633250)) (node (lf 92484965266054652776169490) (lf 139103322218709) (lf 12886237248) (lf 92484965266054652776169490))) (node (node (lf 7748434236364146507923) (lf 9298023808194401697964) (lf 16577650871) (lf 7748434236364146507923)) (node (lf 120409073901723) (lf 13557612686) (lf 3244331) (lf 120409073901723)) (node (lf 100617059360903) (lf 119311441764505) (lf 10939924496) (lf 100617059360903)) (node (lf 16443220149) (lf 123709823844560) (lf 117659958689846) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 1396146124410372118) (lf 1941733) (lf 105565599039546)) (node (lf 99516339626131) (lf 12953551032) (lf 1693419988130136120) (lf 99516339626131)) (node (lf 121506572230805) (lf 15101206733) (lf 3391803) (lf 121506572230805)) (node (lf 7046766631) (lf 119311441666201) (lf 9664544784) (lf 7046766631))) (node (node (lf 13356032135) (lf 136901614297269) (lf 7315742819) (lf 15369683030)) (node (lf 87421443301523) (lf 13490512007) (lf 138555311210682) (lf 87421443301523)) (node (lf 87421510402190) (lf 1728595) (lf 3211591) (lf 87421510402190)) (node (lf 1417387) (lf 121510733373595) (lf 136349643374616) (lf 1417387))) (node (node (lf 1171471) (lf 103916399583387) (lf 876647) (lf 1876074)) (node (lf 7896026205551489900690) (lf 14027399305) (lf 2048246) (lf 7896026205551489900690)) (node (lf 53330676293661) (lf 14564368533) (lf 3318163) (lf 53330676293661)) (node (lf 16174817455) (lf 68725987057693) (lf 117658348077086) (lf 16174817455))) (node (node (lf 1204243) (lf 68723839311901) (lf 8121131093) (lf 1204243)) (node (lf 32437673615371) (lf 14832771277) (lf 3490077) (lf 32437673615371)) (node (lf 1876137) (lf 53332287348821) (lf 3539321) (lf 1876137)) (node (lf 819754100241744018) (lf 139103053717661) (lf 1335398) (lf 819754100241744018)))) (node (node (node (lf 1543626759) (lf 1107986675685277846) (lf 7047274535) (lf 12483117114)) (node (lf 954862087250813074) (lf 630857) (lf 136905775554745) (lf 954862087250813074)) (node (lf 990895282651873428) (lf 16174948553) (lf 3375425) (lf 990895282651873428)) (node (lf 15637749927) (lf 136903762026649) (lf 86871619387416) (lf 15637749927))) (node (node (lf 84122371432583) (lf 136902151184565) (lf 7181459499) (lf 14630568026)) (node (lf 100615985504407) (lf 1646665) (lf 1711436585662906428) (lf 100615985504407)) (node (lf 53328528793629) (lf 120410953392339) (lf 3342667) (lf 53328528793629)) (node (lf 1433647) (lf 990912328639266970) (lf 102265050841116) (lf 1433647))) (node (node (lf 9731956871) (lf 846779546229620890) (lf 7584161873) (lf 868454)) (node (lf 828746454143238280) (lf 8560262142083443769480) (lf 3293443) (lf 828746454143238280)) (node (lf 53330676293649) (lf 1761367) (lf 3490145) (lf 53330676293649)) (node (lf 12953395345) (lf 139103322218715) (lf 10604068894) (lf 12953395345))) (node (node (lf 14161191059) (lf 139100906021037) (lf 139104933028021) (lf 14161191059)) (node (lf 102815008792731) (lf 14832738445) (lf 3490079) (lf 102815008792731)) (node (lf 1026919682631073954) (lf 66526426882073) (lf 3391869) (lf 1026919682631073954)) (node (lf 12685058227) (lf 1585320401323098144) (lf 16912769148) (lf 12685058227)))) (node (node (node (lf 9597689991) (lf 35737953558581) (lf 66527500754985) (lf 12885737536)) (node (lf 47830836387863) (lf 1876169) (lf 1121531563521933528) (lf 47830836387863)) (node (lf 1302559) (lf 16174948497) (lf 3522881) (lf 1302559)) (node (lf 15637881001) (lf 136903761928345) (lf 105563317338136) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 7084382990303170461848) (lf 110016382146554406048989228) (lf 15033221216)) (node (lf 118209782161559) (lf 7047159881) (lf 139104664527069) (lf 118209782161559)) (node (lf 35736342749201) (lf 117661972979858) (lf 3408215) (lf 35736342749201)) (node (lf 96218744414351) (lf 1810525) (lf 10469818396) (lf 96218744414351))) (node (node (lf 96217938911367) (lf 1126002723126591642) (lf 16175145169) (lf 16107044970)) (node (lf 972878684850667656) (lf 14698520779) (lf 3449251) (lf 972878684850667656)) (node (lf 1368227) (lf 1540278906820018198) (lf 3309933) (lf 1368227)) (node (lf 1080969475229286544) (lf 139103053766861) (lf 11678277678) (lf 1080969475229286544))) (node (node (lf 12013756563) (lf 139101174472877) (lf 1135041811574325428) (lf 12013756563)) (node (lf 120409073885339) (lf 114362766901390) (lf 3326245) (lf 120409073885339)) (node (lf 88859811084653856798556166) (lf 103972048106303450790821912) (lf 83572547584016) (lf 88859811084653856798556166)) (node (lf 12416622741) (lf 15101296856) (lf 11677810734) (lf 12416622741)))) (node (node (node (lf 11208351879) (lf 66524279136281) (lf 136905372803241) (lf 138551351017536)) (node (lf 30238650327047) (lf 125358554317000) (lf 1121530463204868280) (lf 30238650327047)) (node (lf 87421510402190) (lf 132506252353737) (lf 3227973) (lf 87421510402190)) (node (lf 102816082665643) (lf 1558296054712582170) (lf 15369175064) (lf 102816082665643))) (node (node (lf 5033385995) (lf 1414163272303001642) (lf 1135037413527748780) (lf 138553498501216)) (node (lf 100615985488007) (lf 15638012103) (lf 1139548161054572732) (lf 100615985488007)) (node (lf 35736342732825) (lf 7852499029) (lf 3359067) (lf 35736342732825)) (node (lf 16174669997) (lf 53332555816989) (lf 10603487262) (lf 16174669997))) (node (node (lf 114908697059469) (lf 35738222026781) (lf 203417436569650) (lf 114908697059469)) (node (lf 50029725442067) (lf 14027432139) (lf 3211529) (lf 50029725442067)) (node (lf 1384611) (lf 1108004270019068054) (lf 3252619) (lf 1384611)) (node (lf 102816619602099) (lf 123709890928797) (lf 14362632278) (lf 102816619602099))) (node (node (lf 1220629) (lf 1581121) (lf 136356019486902) (lf 1220629)) (node (lf 120409073868947) (lf 1712209) (lf 3277107) (lf 120409073868947)) (node (lf 783718705347707014) (lf 123709622509769) (lf 105562780467216) (lf 783718705347707014)) (node (lf 1499191) (lf 860261) (lf 15369420854) (lf 1499191))))) (node (node (node (node (lf 1335431) (lf 101717107957911) (lf 2007269) (lf 119859250413626)) (node (lf 117108525670547) (lf 581699) (lf 1693419987324829752) (lf 117108525670547)) (node (lf 121506572181645) (lf 16174948557) (lf 3440955) (lf 121506572181645)) (node (lf 7046897705) (lf 136903762043033) (lf 131951059927056) (lf 7046897705))) (node (node (lf 7305658333200028598407) (lf 136901614297257) (lf 7315742763) (lf 14362132566)) (node (lf 100615582834835) (lf 118210990497927) (lf 2072701) (lf 100615582834835)) (node (lf 18144022470681) (lf 6107619411) (lf 3293511) (lf 18144022470681)) (node (lf 1548461) (lf 120410684874907) (lf 138548666662936) (lf 1548461))) (node (node (lf 17043571204107) (lf 102816351084699) (lf 876591) (lf 16108003440)) (node (lf 7896026205551489900678) (lf 15638143177) (lf 3162371) (lf 7896026205551489900678)) (node (lf 35736342700049) (lf 16443482325) (lf 3375457) (lf 35736342700049)) (node (lf 16174669969) (lf 105181121517887267174711324) (lf 123155906297886) (lf 16174669969))) (node (node (lf 1812127763) (lf 103916399665309) (lf 8121131061) (lf 1812127763)) (node (lf 50029859659787) (lf 15906513101) (lf 3359007) (lf 50029859659787)) (node (lf 1482925) (lf 53332287348809) (lf 3187075) (lf 1482925)) (node (lf 837768498751226002) (lf 139103053652125) (lf 868387) (lf 837768498751226002)))) (node (node (node (lf 2617368583) (lf 1107986675685179542) (lf 6913024071) (lf 138550948364346)) (node (lf 954862087519248530) (lf 11953940565911115726914) (lf 136905775456473) (lf 954862087519248530)) (node (lf 990895282651873420) (lf 14027399313) (lf 3408193) (lf 990895282651873420)) (node (lf 1515689) (lf 136904298930377) (lf 10939990040) (lf 1515689))) (node (node (lf 110511187370119) (lf 136901614280857) (lf 7181262891) (lf 14630600794)) (node (lf 118208171548823) (lf 5436416071) (lf 1711436585126035516) (lf 118208171548823)) (node (lf 18144022437905) (lf 118211795902611) (lf 3244369) (lf 18144022437905)) (node (lf 11745452199) (lf 1126020867820241050) (lf 105563585773596) (lf 11745452199))) (node (node (lf 96217938927759) (lf 1126003273486450858) (lf 132507057856721) (lf 16107044966)) (node (lf 972861642219094152) (lf 1663051) (lf 3326211) (lf 972861642219094152)) (node (lf 319523) (lf 1540279456911474758) (lf 3514795) (lf 319523)) (node (lf 16174817449) (lf 123709890977949) (lf 131951999451166) (lf 16174817449))) (node (node (lf 10403111059) (lf 139100906021021) (lf 136905641074869) (lf 10403111059)) (node (lf 120407194837147) (lf 14027382927) (lf 3522847) (lf 120407194837147)) (node (lf 1368103) (lf 66526963769429) (lf 3416479) (lf 1368103)) (node (lf 12148170901) (lf 1585320401323032608) (lf 123156980039726) (lf 12148170901)))) (node (node (node (lf 11208302727) (lf 35737953558569) (lf 66527500509225) (lf 12885770304)) (node (lf 47832447000599) (lf 1745101) (lf 1121531563521933496) (lf 47832447000599)) (node (lf 1288047087694594070) (lf 132506252353741) (lf 3547567) (lf 1288047087694594070)) (node (lf 1400875) (lf 1794139) (lf 117657945423896) (lf 1400875))) (node (node (lf 900812294652502150) (lf 9150449853405433594024) (lf 139104396091597) (lf 15033253984)) (node (lf 100615985488019) (lf 99135754527527676485877768) (lf 139104664395965) (lf 100615985488019)) (node (lf 53328528793617) (lf 119860996235410) (lf 3424599) (lf 53328528793617)) (node (lf 96218677297294) (lf 53332555817045) (lf 10469851164) (lf 96218677297294))) (node (node (lf 10671480967) (lf 1548349) (lf 132506990739664) (lf 16643981418)) (node (lf 1269787) (lf 14631403723) (lf 3514795) (lf 1269787)) (node (lf 1400995) (lf 119311441649815) (lf 3285391) (lf 1400995)) (node (lf 1466419) (lf 121510733389981) (lf 12215148598) (lf 1466419))) (node (node (lf 14161240211) (lf 139100905971869) (lf 16712130775) (lf 14161240211)) (node (lf 102815008776339) (lf 13960298638) (lf 3162407) (lf 102815008776339)) (node (lf 100617059377319) (lf 123709622509781) (lf 85771570872336) (lf 100617059377319)) (node (lf 16443187381) (lf 15101296848) (lf 131953073193006) (lf 16443187381)))) (node (node (node (lf 13355835527) (lf 66524816023593) (lf 1117024664621449384) (lf 14362001475)) (node (lf 47830836371463) (lf 1630279) (lf 16980599003) (lf 47830836371463)) (node (lf 10671571094) (lf 123709085524113) (lf 3260741) (lf 10671571094)) (node (lf 95669055742114) (lf 1558295504352788506) (lf 10201382936) (lf 95669055742114))) (node (node (lf 95118293082253) (lf 1414163272303001626) (lf 925803) (lf 835685)) (node (lf 118208171532423) (lf 13490512009) (lf 1139548160517701820) (lf 118208171532423)) (node (lf 53328528777241) (lf 14564368595) (lf 3391835) (lf 53328528777241)) (node (lf 12953444521) (lf 68725718605853) (lf 10940039198) (lf 12953444521))) (node (node (lf 114908697059465) (lf 68723839311931) (lf 203416228479026) (lf 114908697059465)) (node (lf 50029725442059) (lf 14832738507) (lf 3277077) (lf 50029725442059)) (node (lf 1482915) (lf 1108004270018969750) (lf 3375481) (lf 1482915)) (node (lf 100617462112403) (lf 139103322218701) (lf 14631067738) (lf 100617462112403))) (node (node (lf 10182981059645553156114) (lf 1441187618913452064) (lf 2039929) (lf 10182981059645553156114)) (node (lf 981886983952629915) (lf 53331750395921) (lf 3359031) (lf 981886983952629915)) (node (lf 819747502366670982) (lf 136904298930391) (lf 123154966773776) (lf 819747502366670982)) (node (lf 31339772698647) (lf 893029) (lf 12214648886) (lf 31339772698647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbda32dc2c10539 0x17ca32ec2fb0572 0x17da32fc64f0886 0x17de32f84410892) (w 0x1434273c57309cd 0x19861b9859e8cbf 0x45a331c65f0501 0x136428a466581d2)) (q (w 0x18d2333c2830a2b 0x144a330c6510cc2 0x19a6276828309ae 0x1444335c5630ac1) (w 0x19be14184830cdb 0x152a338c3850539 0xfc42b086738ac6 0x139c2a34675890a))) (q (q (w 0x140e2b985028cef 0xbe233cc2130419 0xb7432d467b8036 0xa7233fc2f90cfb) (w 0x13ba184c309061e 0x284332430f89b2 0x13be048820c89b3 0x193a340c0ab0245)) (q (w 0x462327c43f088a 0x1a1609c868381d2 0x15fa33fc67f05f5 0x802343c139026a) (w 0xb041af46898436 0x24c08d468b8572 0x140c286468d8266 0x9fc348c23d0d1f)))) (q (q (q (w 0x19f2349c13904be 0x11ec262467d867e 0x1a5e1c883f88d2b 0x1a662b6856f0a91) (w 0x48a34dc0af023d 0x16c090469d815e 0x1a862ee800a8d3f 0x144c2a6c54f0a99)) (q (w 0xfe2352c3ef0d47 0x135428046a7863a 0x19de33b83ee8a03 0x1aa62b6856f0a1d) (w 0x15cc29e46ab8502 0x1412356c5470a7b 0x1abe27485058ade 0xa022efc5df0015))) (q (q (w 0x17b400546a58d4a 0x176e2ed800a8d63 0x2a2f0c5e10015 0xc2c14e45d98bb2) (w 0xfe41ef83db0d67 0xf2c35946b587ea 0xf7c18283f68d67 0x1ad41c8838b053a)) (q (w 0xf7c1ed829c8d6f 0x1aee0d484be8d73 0x127c1ea82d50761 0x19c61bd86708d7b) (w 0xa7235fc6a30501 0x15cc27f46c1860a 0x1b1633684848d87 0x12e2363c47b0419))))) (q (q (q (q (w 0x14da364c405080e 0x1b3627586cb8ac6 0x15cc29946cf86a6 0x1b4628084ea8a67) (w 0xa722ebc5d70015 0x76410246d387aa 0x1b5e2b7856c8dab 0x126226bc4d709d9)) (q (w 0x17740b644ed870e 0x146414745dd8c4a 0x101420384ba8a33 0x192c2f6816c8c4b) (w 0x110c22484188bdb 0x56c26884f48c97 0x13d625084c489a3 0x47a36cc073075d))) (q (q (w 0xccc1ae46db814a 0x5540ac82108dbb 0x1b8602d81248dbf 0x1312371c1d9047d) (w 0x3e408f46e5893e 0x1ba62b7853e8dcf 0x1bae1cd85358a6a 0x1bb612f825d0b75)) (q (w 0x1bbe305825d0b69 0x2a334c6690235 0x1b7c00545d58baa 0x41404746df88f6) (w 0xd72082c06b0692 0x1bce1bd86f1865e 0x19520bec15502f9 0x79a37ac4450882)))) (q (q (q (w 0x3642da46f783e2 0x125a37cc60b0b96 0x83237dc403080e 0xc8a37ec0a703c6) (w 0xbe417d82c105ba 0x17bc22386368647 0x158423184848bdf 0xb7416b44d589aa)) (q (w 0x15662b985588ac3 0x15b42b9c4630959 0x1aa413f44d389a6 0x654166456d895a) (w 0x1bfe2af84868d53 0x942380c4050879 0x130c381c1eb03e6 0x13c42b384c68e0b))) (q (q (w 0x1212383c15b0006 0x15bc2ad446588ca 0xb2616480348ab7 0x1c2632884770c4d) (w 0x131e26484c70005 0xbe2264c2b90555 0x1b64092470b8046 0xbda36cc4c301f2)) (q (w 0x682264c2fb0992 0x80a386c1b7034a 0x136c27f870f83b2 0x136e12f827f0a1a) (w 0x1c340aa8157036d 0x86410d85a489ff 0x1c46186829c8e1b 0xa0a389c0570245)))))) (q (q (q (q (q (w 0x65c0db47158436 0x95c25e471782de 0xf44369471988c2 0x1b4e07e83ae87a3) (w 0x10ea38dc30d05f1 0x159c298443b88a6 0x1ace1e486b28a63 0x1a0238ec31107e5)) (q (w 0x87430d468180ae 0xe9e1d38124843b 0x16ba30dc3cb0539 0xd0c14e426184c2) (w 0xb94345835d0e3f 0x1c8e02d82f68e43 0x108a33ec67d06bd 0xa72392c4570326))) (q (q (w 0xd82393c37706fa 0xe3c14e47298552 0x1cae15d829c871f 0x125424d81f708e9) (w 0x11d61e4861a83ef 0x1b02396c4a30989 0x16c17d46c18616 0x62e0c5817c8e5f)) (q (w 0x2a2c7c58f0015 0xc7414e415d82ba 0xfe417283f4863b 0x1cce03781228e63) (w 0x1cd61fb82c107e9 0x126235fc6bf07d9 0x45a39bc495032a 0x77c1064739812a)))) (q (q (q (w 0x15be2b784e88e77 0x4d411f86af0231 0x1b1413f473d84be 0x10f6175843c8d8b) (w 0xa7229fc56f0a7d 0xa0a2b7c3910716 0xe241c7473f8442 0xc5e18b831c871f)) (q (w 0xc7622b81a90879 0x7c60f881fb049d 0x1b3a21ec0d9022d 0x1d0639c809506d6) (w 0x1d0e2ba81290b15 0x6da3a2c3bb0739 0x1ab41f641898312 0x142c29647478736))) (q (q (w 0xb4e00182d3099e 0x14b608b86d10405 0x14de29b867307d9 0x19ce05086cf022d) (w 0x1252291c523051d 0x7c17946cf889e 0x1d2e188874985ee 0x1d3617987490555)) (q (w 0xfba3a7c37f07e5 0x28408b46ad8d5a 0x147628e828e8ea3 0x10823a9c2cf0e99) (w 0x3a41ce4755831a 0x1486290828e8eaf 0x9fa101c0a10405 0xbf41f847598cda))))) (q (q (q (q (w 0x79e0ac81e68eb7 0x792239c40708e5 0x55c0d041e582b2 0x67e0ab819e8343) (w 0x107a0bfc15502fd 0x100c210441f8806 0x108e20184228843 0x66a37bc1590ded)) (q (w 0xff420c419b82a2 0x54e0a981da8833 0xcaa0edc3ff0869 0x53c0ba428b8516) (w 0xa8614382a082eb 0x1bca195c3fd0c95 0x101421d43fd8152 0xa2614482d2886b))) (q (q (w 0xa169c4cd0005 0x132c001443b899e 0x132e278815a8007 0xa3a0adc4f302b5) (w 0x147c14744cd8a36 0x158c29582b6851f 0x133e2a784e4856f 0x13da271c51709c5)) (q (w 0x15a426644e58ace 0x56e2ae815a899b 0xa278c55d0a39 0x155c14740038aae) (w 0x13ce2a28526851f 0x1482169c54505a5 0x142c21d44f78a8a 0x5560aa800a8877)))) (q (q (q (w 0x2a0afc15f0015 0x564005415782ae 0x142e2df800a82b3 0x2a28bc5e50015) (w 0x17ac005451b8b56 0x147e2f4800a8a3b 0x5b2005c57b0015 0x240b64007800e)) (q (w 0x5b617384348013 0xbca173c1330e81 0x6a43804435853e 0x149e00381588a43) (w 0x4620c5c18b0421 0xb543a6452b8a7e 0x153e33584868a8b 0x1c922abc0db0ea1))) (q (q (w 0xb5c179455d886e 0x159e29084568ac7 0x43c03481f90119 0xfda034c11f0216) (w 0x121a046c3e10632 0x1044087c2830cda 0x1c2ea456988ae 0x75c33c457b8012)) (q (w 0x16fe16a82f68b57 0x175619387530731 0xe6a2f2c4450be9 0x17942f9453f8a7e) (w 0x116c21484a88bcb 0x12b2214c6d70732 0x118c1df82650d56 0x17a613784bc877f))))))) (q (q (q (q (q (q (w 0x1212277c1d709dd 0x14542af827f0e32 0x15522afc5390a66 0x68e0d181db09ee) (w 0x1cfa0edc04b0245 0x17ae27385558a1a 0x12622f9c46b0971 0x17d6256821308c2)) (q (w 0x12e425f81fb08e5 0x11ce2f8857a83f7 0x10622bdc1450d7d 0xf9c14e4187830e) (w 0x52c13f43e587ca 0x1cc19b43e78442 0xe721acc35f06b2 0x12122f8c0db0a56))) (q (q (w 0xf1a0c3c481030e 0xfb21e3c4f10a86 0x192e25685438d32 0x19e613f86a307d9) (w 0x45a2bdc25d0af5 0x1dc19a46778cee 0x1d410643358762 0x1a8e18b83f68d33)) (q (w 0x1aae351837707e9 0xf4e1eb83d30539 0x56e0ad84fb0335 0x79a0cdc4370971) (w 0x13ee108820f03d6 0xde61c183790539 0x1bce1ca838d0539 0x196e1a182e50cb5)))) (q (q (q (w 0x7de149841b03ed 0x9fa19ac3350755 0x97c14043ab84be 0x11b411284968e03) (w 0x1c6613484bc892f 0x1d40f2473f88da 0xa723a0c24f04a6 0xb3c21a475385ca)) (q (w 0x1d760288120886b 0x14f41a784350731 0xaec3a644358a66 0xb5419a475f85e6) (w 0x14a414682a0866b 0xf4033843b0512 0xd3c1cc839b0022 0x19ec1af403d86a2))) (q (q (w 0x10740be40678552 0xa2614b833482fb 0x127c1e885f30539 0xd3c00882a0851b) (w 0xc9c01e42a186a2 0xa4c1518358807b 0x11740eb86c6866b 0x20e041807a86b3)) (q (w 0x10d22f9c0a10235 0xb7c38f4435864e 0x1c7e15e82f28cf7 0x1c423b0c2e108ad) (w 0x106c2b34711860e 0x15423b1c29d061a 0xa8c2b146678cce 0x148617085208ecb))))) (q (q (q (q (w 0x1c923b0c7610acd 0x14f401e45218a42 0xf61f685470a66 0x54a295c52b0735) (w 0xda41f8415389fa 0xd8417883ac89fb 0xeb619883ae86c3 0xcda3b3c0b7023d)) (q (w 0xb5c17b4769867e 0xa5c21b81fa8ed7 0x1db6193835083f7 0xd3a08ec0eb0239) (w 0x118c362476f864e 0xe6429a83548d8b 0xcdc1ad4771864e 0xa4415d85628ee7))) (q (q (w 0x1dde1e683f68eeb 0x1de614e82eb08ad 0x15223bdc305071d 0x1df61f684d389a6) (w 0x192a3bfc4790989 0x144091464b878a 0xfb426a854a8f03 0x1e0e171804289ab)) (q (w 0xd7a3c2c4790935 0xeec01e47878552 0x1e2e33383f08f13 0xf1435f478d8442) (w 0xc9c3a3478f84ca 0x180e11086028f23 0xaa41af833f0cfd 0x88433c47938e52)))) (q (q (q (w 0x39421d467986e6 0x7a4256479581c6 0xa720f4c26304fe 0x15ea131c3e107ba) (w 0x7b412a4797877a 0x11142ff479984a6 0x1114300479b8c02 0x17f400485d68f3b)) (q (w 0x5fc0db45d7800e 0xc9c375479f8312 0x109c25546eb8ede 0x186e1a1861a884f) (w 0x12fa369c4a30da5 0x97c36247a18942 0xd0c19f83ae8f47 0x16c17c433f8986))) (q (q (w 0xe7c29a834e8f4b 0x175e2fe85d68a6b 0xa122fec31307ed 0x1caa115c2710456) (w 0x9c617b82f905be 0x432395c08d0add 0x5fa3d3c08501e2 0x1d4127418d831a)) (q (w 0x6ac02147a984a6 0x4623d5c10b021a 0x50c2d447ad81b6 0x127c1e883ae8f5f) (w 0x1ece18682f28f63 0x1d4a3dac07102b1 0xece1d983b10682 0x1e7c0bf81610341)))))) (q (q (q (q (q (w 0x158417c416189fe 0xbe23a9c72f0ac3 0xaa4394872f0cfa 0x1b9e05c86e68cfb) (w 0x1cbe0ab8155036d 0x19f602d80bf0cf9 0x802383c4150e0d 0x62c363420183b2)) (q (w 0x1ede05c811e8317 0x1ee62cb80b90b1d 0xbec17b82b90765 0xa4434587648767) (w 0x2f405b86a08d17 0x82c05e87b48ecb 0xa9438d47b5841e 0x159c15e82f88e37))) (q (q (w 0xf7436047bb861a 0x19ee33d83f68f7b 0xaaa3dfc2df05ad 0xaec15547c1857a) (w 0x1f1620d84568f87 0x18442e181370af9 0x1f26076811e8f8f 0x1f2e05580550245)) (q (w 0x242e480070a15 0x242ed47cd8b92 0x176a3e7c613000e 0x3dc2ed47d180aa) (w 0xbe01780ce8fa7 0x1eda3eac17b09f5 0x3dc3db47d781d6 0x154027800a8f6f)))) (q (q (q (w 0x2fc02a81248fb3 0x11ec0bd82108fb7 0x14de29b876c8fbb 0x1f7e262824b036d) (w 0x10a3f0c269049d 0xc7c14e42ed85da 0x6f43e643198632 0xf441f447e38382)) (q (w 0xd1c1f282e50d72 0xce01980ce85cb 0xb9625d82e5097d 0x128423682690975) (w 0x173422285ca868f 0x12ee113878487d3 0xa723c2c44f0971 0x14c17b43218642))) (q (q (w 0xdb42cd47e58626 0xdac31d436d86d2 0x10821b6c36d0b4a 0xe7a2d2c2c308aa) (w 0x1b7c350463b864e 0x18dc1b585a08fcf 0x82c03881e68fd3 0x15bc35341e7841e)) (q (w 0xa443dd46a78522 0xa4416b865c8f77 0x4940da82548cbb 0x2dc0f1820d0986) (w 0x15e40a685c68fd7 0x1c9c1fc46878d0e 0x1fbe238829c8fdb 0x5b23f8c37d0c35))))) (q (q (q (q (w 0x100c3aa416d8352 0x125e23c84968353 0x1d9239fc4a10e7d 0x1a1c3e340c18182) (w 0x1d96012817e8eab 0x149a3d3c2670f4d 0xc343e245278012 0x1f1e06187dc8f8b)) (q (w 0x1dd20fbc29503ed 0x11ec0c542c18582 0x9c61a182708317 0x15123bac1450f1d) (w 0x1406345458522 0x52c33c40c5818a 0x19e602d8752818f 0x16ea1d2c3a505ad))) (q (q (w 0x15b23a9c63d025a 0x84091478f84ca 0xef407087908fbb 0x1e46012818c81c3) (w 0x19e43f9c65d0555 0x1fde09f85ae8feb 0x5523fcc0570e35 0x1cba3dac7b502f6)) (q (w 0x1c2a3fdc0b7017a 0x24397470b80b2 0x1c004851c8ffb 0x2dc34c451d8c92) (w 0x16c3da87fb0dc2 0x1a660ee85268c93 0x108621082c30e3d 0x1c7e13381dd0499)))) (q (q (q (w 0x83a3dac0f10499 0x6da00ec01d0036 0x2ec36347ff82f6 0x200602d84fe8d8f) (w 0x1ee61a680bf0f71 0x1c2ce80090b1d 0x127c25e48038b3a 0x24003851e900b)) (q (w 0x1c0ab48078c8a 0x111c28f48098012 0x20360ef820a9017 0x203e22484470c99) (w 0x3642d848118bca 0x182a409c1190d06 0x11ca40ac60d088a 0x201c2238473838a))) (q (q (w 0x9ce142827304ea 0x127213ac445100d 0x73c13942858de6 0x205e224864084e7) (w 0x8c4116880b000e 0x205c004480b84e6 0x9cc11682311016 0x9cc118822d08e6)) (q (w 0x24c2cb422d8396 0xef42ef42318142 0x24003851b0bc2 0x2400385e084e7) (w 0x50c09f857488e7 0x44e0218112827f 0x17ea2cbc0db0b59 0x8c61188593012a)))))))) (q (q (q (q (q (q (q (w 0x17ee09781330afd 0x145a239c63308e5 0x202e3208009000e 0x205e31b843f0c71) (w 0xd6162805f0069 0x17e20384030929 0x4c42e548198986 0x1fc065481b8b3e)) (q (w 0xf0c1e0852280ff 0x2076076875c8197 0x48236dc0eb0db5 0x20340f3481f809e) (w 0x208602c84fe901b 0x131a3cac7950231 0xe4c24c482381ca 0x209e18983f8904b))) (q (q (w 0xf7418c472b8e56 0x189a414c3f907ea 0x1a22415c629088a 0x274263482d82de) (w 0xc16182856e898f 0xb22417c76505f1 0x7e406880cd002e 0x10b422e40d183e6)) (q (w 0x1a8c1c483f48593 0x20c606b86e28713 0xfd41fb838b0631 0x143428186e29067) (w 0x38c41148358502 0x26604c84c69047 0xfe2263c3bb0959 0xf741f086c1071e)))) (q (q (q (w 0xfe41f0838e906f 0x11ac388483987ee 0x171611885c49077 0xdd241ec36307e5) (w 0xc821bac4cd0a76 0x13bc11f431b8636 0x143427385030cca 0x1a82190c0e90502)) (q (w 0x5dc0f344ef814e 0x14ee18f869683cf 0x193e32786f50c99 0x147a34bc21b04fd) (w 0x6da350c517088a 0x10fc2dc46f580b2 0x1434141483f8b6e 0x194422286569083))) (q (q (w 0x211636188409087 0x197e141865f0231 0x1792423c4470bc9 0xda41f64849838a) (w 0x213622386169097 0x164e38686030b25 0x876386821d0b29 0xd3411880970b19)) (q (w 0x11b411784988c07 0x213e0aa820a8e1b 0x21462dc80db0c61 0x12a425682db0345) (w 0x1c004800a8347 0x213e0ac884e895b 0x214e0a2814d0aed 0x42a42ac0a70a15))))) (q (q (q (q (w 0xeec31748578cb6 0x6ac08548598cb2 0x4b42d7410b84f6 0x39c168839e8357) (w 0x9ee0d2880881cf 0x15da42dc0d90231 0x174a42ec12d026e 0x1ebc2bc47538ea6)) (q (w 0x4a42d947af90ba 0x4e4099859490bf 0x4e40a5858c90c3 0x21962c084ac90c7) (w 0x4fc2c581490aed 0x4dc0a4858c827f 0x15e4099857490cf 0xdac2cf486790ce))) (q (q (w 0x1db4366866486d7 0x178c31087888d9b 0x13023b6c62d0ca6 0x8ac256478987ca) (w 0x12b609b885d0b02 0x1cea42ec4470b41 0x19942d840a7814e 0xb7c1d245b1887a)) (q (w 0xd600a8034874b 0x180a39dc0af0f71 0x58c068460383fa 0x1ee607b87ea81a3) (w 0x187a353c2950d4d 0x1fba30fc2870ede 0x127c1e884bd03f6 0x156c21447eb82d6)))) (q (q (q (w 0x25421e44298dd2 0x1c4e05e8712887b 0x15da18bc3c9062d 0x1d0c2c64869825e) (w 0x174c09385ba8e87 0x21b62b783f890d7 0x21a63a1812710d1 0xe2e1fa838b0d45)) (q (w 0x54a351c1e302b1 0x212432741538006 0x194a438c80f10df 0x171a329c659088a) (w 0x1ebe3d7857f10be 0x167c2da843d0b95 0x16da21ec6270c16 0x18ba42fc5b5088a))) (q (q (w 0xbda439c62d088a 0x58c0f348758362 0x21de06c823e83cf 0x1d0c2d4813b0af1) (w 0xda4239474390d2 0x1b1a239c5dd0a3a 0x674404451d83c6 0x13ac205854e8bbb)) (q (w 0x1b7605d86dc8a9f 0x21a643088630b85 0x18620a4c1490af9 0x82243cc6150882) (w 0x1ee60f180b70f72 0x1f463e8814d0fb1 0x62a3ecc14b0b1d 0x48a43dc1e30176)))))) (q (q (q (q (q (w 0x1f9a43ec0ad0fa2 0x150c26347e7816a 0x1e427d45438776 0x3c42ed44fb8422) (w 0x1f4c2e1812d0b5e 0xa8c35e829c825b 0x9440f181568d7b 0x2d4277425384a6)) (q (w 0x2b60568854816b 0x13be07b80ed0a35 0x16523e9c6ef0d7d 0x20406641498292) (w 0x142c056811e819b 0x6ac2e148558b1e 0x21fe23d835c8357 0x22061b183691056))) (q (q (w 0x2d603780b50b1d 0x2b603780ad0b1d 0x1d6a3f3c7e70b1d 0xa7c29e82f90a8e) (w 0x13241678535073e 0xfc4226810e873f 0x32411c444d8cce 0x1f9c427815d02be)) (q (w 0x16a211cc34d08f6 0x6ae0d581450272 0x172a29ac3d9075d 0x21523adc6150272) (w 0x9bc12948558296 0x16c09148838942 0x4e428540c18182 0x6ac09680f1110b)))) (q (q (q (w 0x221644285da910f 0x1f662ed887d0fb1 0xb9a05bc0b70dc1 0x1c1a173c7390a9e) (w 0xe74243800d0076 0x14f433586850cca 0x152c12d8259061e 0xfb406385510a8e)) (q (w 0x1fa063c22101d2 0x19d42a8846709c6 0x11c015830307e2 0x14bc26e84df0876) (w 0x13c4266828f0a46 0x3408784150826 0xee411086850cca 0xa72006c0c7076e))) (q (q (w 0x11ec1fe8671066a 0x185422286168057 0x43e1de885e80ff 0x16d2147c87b0471) (w 0x1db401e8883077a 0x178c310862706d2 0x17941478449088e 0x103c326403d90e2)) (q (w 0x1564214876f08b6 0xfb42a385490a66 0x194c1dd8463064e 0xda4415428f9056) (w 0xa147c28f0607 0x84c27087b90b7a 0x95c1f3827f0146 0x37400886a104a6))))) (q (q (q (q (w 0x187c3b780df01b6 0xc9c28a85330e8e 0x217c2a885470a6e 0x43c0fe83ed1056) (w 0xf4147807f0942 0xc0c147888310e2 0x194c1dd84d48007 0x190c31181a2807b)) (q (w 0xeec231842907de 0x144c36b854d0ca6 0xc9403f82830a1e 0xd8c1b7837106ba) (w 0x2ec23d844b007a 0x8e427a851d0426 0x193c438800308f6 0x87c141400390e6))) (q (q (w 0x31c33885a08147 0x1d1c192832906ba 0x191432185e701d2 0x157414e40c78c46) (w 0x37e22285a081bb 0x97c2a1410f8cc2 0x1fc32981a388c6 0xa641708724843f)) (q (w 0xa662b182f30522 0xfc417e876f053e 0x13ac27386cb0a8e 0x3a41cf80450d06) (w 0x111405b85cd0653 0x20541b4864f1022 0xc41583270d42 0x2dc19485ca866b)))) (q (q (q (w 0x20543508327066a 0x20ac1b4864f1022 0x68c35843298006 0xd620d1c5db0bb2) (w 0x120424284090426 0x151c2a585590cd6 0x183c1dd846307da 0x2ec438821f0c16)) (q (w 0xa5c18380dc843f 0x16842f5800c866b 0xcd4063802b077a 0x188c05b868b0b9a) (w 0x11142f386430c8a 0x1fc05d80650896 0x79a006c87108f6 0x1ec0ef880b031e))) (q (q (w 0xa74197835d068a 0x34320868b066a 0xc10f81bd102a 0x8e405d847b0c9e) (w 0x3619488711022 0x88c015c2751015 0x1b1c0bb81bd021e 0xdcc440807909f6)) (q (w 0x11ec11c80bb001a 0xc1f588710652 0xb9a001c64f1022 0xc439400d8442) (w 0x19622485e48007 0x822063c87100fd 0x1b1412a8213035e 0xebc35081e300e6))))))) (q (q (q (q (q (q (w 0x128c1298257018e 0xed43be410f8006 0x128c1298257021e 0x43e40886530006) (w 0x1b7210fc77d0ca5 0x20ac11c827588f6 0xd8c001887105cf 0x1f3a087c10f06d2)) (q (w 0xed435f43298382 0x704004435984ae 0xd64364836f8d42 0x6f412982690652) (w 0x21c4251810f1022 0x11ec181864f0006 0x43e001810f0dca 0x159c16582c701a5))) (q (q (w 0xcc4036829d0e22 0xb5428f82c780e6 0xb2e22286450b42 0x167c16a82c70d41) (w 0xebc1d882cb0c82 0x1b141da82130442 0x194c40a825f043e 0x6f4403421f80fe)) (q (w 0x11142d0884f014e 0x6f400442c78986 0x19042cf884f014e 0x84c11081e7058e) (w 0x1fc40a825f0d8a 0x43c408821f0986 0x194c438864f0006 0xd8c1b482e6814f)))) (q (q (q (w 0x29e0018871014e 0xa8402287950a51 0x182c2e5821f85f2 0x4414f82870bc6) (w 0xb1e1928351069e 0x201c17c805301a1 0x82419881c10e22 0x84c2d086a1097a)) (q (w 0x121c04a846103ae 0x102c2e6845b08be 0x11ec4158445081e 0xc9424f86c90dca) (w 0x87a068c29f0122 0xcc414e8711055a 0x3442f185cb0d42 0xa1c14f80110dc2))) (q (q (w 0x19ac1a8834f0122 0x152c18785330ab2 0x11ec41585510a8e 0xebc19286c90dca) (w 0xf1a008c815093e 0xcf4187811901b2 0xbe422d8565008a 0xd3c14f840f01a2)) (q (w 0x20ac253839706a2 0x205419286e508f6 0x11142e686230c86 0xaec15f80d281a3) (w 0x87e0d982f88233 0x8242d082878232 0x1bfa15fc2130442 0xd3c068840b0ab2))))) (q (q (q (q (w 0xa7415682bf0abe 0x1cc198806d016e 0x20ac22286a100f2 0xc9436486e508f6) (w 0x34603f849f075e 0x154c335833d030d 0x149427984eb099a 0x188419282a1058e)) (q (w 0xa1c2cf41878c7e 0x157c10982210412 0x2dc14e82ad030e 0x1e4039833100da) (w 0xbf416c80d10d42 0x1fc00883ed07e2 0x11ec41583690896 0x127c36483af0dca))) (q (q (w 0x127c087887103f6 0x193c40880a7037a 0x15ec42f40118006 0xed41ec807f102a) (w 0x11ec41583690022 0x21c408780a70dca 0x99442f40038006 0xa3c43940118ca6)) (q (w 0x84c01e887280db 0x21c403682390a3a 0x1b405a887e80e7 0xdcc1b483630006) (w 0xefc42f406d80e6 0x1dc3f38338814f 0x1cc1b4837300da 0x68c2ef406d8006)))) (q (q (q (w 0xa3c10986c680e7 0x1cc03a8873007a 0xf6036800310e2 0x1f9c05a80771101) (w 0xf41b483731056 0x3f4350403d8006 0x118c376864a80db 0x194c40a807f10be)) (q (w 0x1ce03686a101e6 0xda441582750d41 0x21c401e807306c6 0x1143d6403d8006) (w 0x1d1c193882a80e7 0x217c26283bd08f6 0x1a8407884a110e6 0x2d601e800301ae))) (q (q (w 0xf425086951055 0x82205ac0b506d2 0x1b405a40b78426 0x3040c5406d8006) (w 0x2d60378075069a 0x21cc40a80e110bd 0x220407580b51056 0xc350806f00ee)) (q (w 0x2dc14140b580da 0xd3c29c81b30a2a 0xfa205bc299053e 0xfc42a8830f0d06) (w 0xe7c02280b705fa 0x205403f85e5064e 0x35c4158873101e 0x1b405a80771102)))))) (q (q (q (q (q (w 0x1a8403a806f10e2 0x44a05bc64f0006 0x10dc25884b3038e 0x30623d84c50ad2) (w 0x84c06082fd0f15 0x1fc2f281bd0d8e 0x2d407f80b7101e 0x1bc03580771102)) (q (w 0x193c43886a100ea 0x2d6036803d0006 0x82410f81190555 0x342d040b78446) (w 0x17ac21e400d888a 0x20ac05b800d0b3e 0x24035806f00ea 0x217c2bd83b50d92))) (q (q (w 0x2054438807f01e6 0x6f40e0849f01ae 0x1b440785e5007a 0x1a8407c83e90c9e) (w 0x12e2006c0b50006 0x34388847102da 0x15ec1da86c90012 0x1a8407981c110be)) (q (w 0x205403f85e5037a 0x193c0018871101e 0xf405a849f00da 0x3623d86e48007) (w 0xe05a803d0006 0xc1b4800d1055 0x15d2001c03d016a 0x176a006c14d0296)))) (q (q (q (w 0xf608a876710aa 0xf4035c4490eb5 0x1b600188710bca 0x1d6096814509dd) (w 0x52c00580ad0f01 0x2b608a85db029a 0x5140a680510aed 0x1bc0758123109a)) (q (w 0x17944388003015a 0x1ac2f2406d80da 0x1ae001887100da 0x14d2036c1450a35) (w 0x4e41f440ad893e 0x21c4001803d018e 0x16bc0a1857c807b 0x48c02780b590a6))) (q (q (w 0x2de3ec806f01d6 0xf405b81c70ea9 0x1ac00183eb10e2 0xf642180038c9e) (w 0x142413f85ab047d 0xb541c7406b8a26 0x3060bd8820816f 0x3460db818f0bb9)) (q (w 0xeb2070c05b0e5d 0xdf406e40ff81f2 0x100c3b040dd86ee 0xdfc06e410f8a42) (w 0x101422b40dd8622 0xccc36941138806 0x4b616a87268233 0xbd20c3c6030b89))))) (q (q (q (q (w 0x5042ba418b8742 0x76e05f81da8347 0x87e09e81470aed 0xd6a0d1c1a30b15) (w 0x51c0054221854e 0x9d608987628473 0x1d02143c2d705f5 0x191c14e428f8986)) (q (w 0x68e10f81a28543 0xd7a10ec21d0bf1 0x15da10fc01f0036 0xe6a156c1350256) (w 0x17ec2e342bf81d2 0x185a163c8670b36 0x166a165c6370272 0x1612173c6110262))) (q (q (w 0xb2c2e642f5829a 0xc0e28a87008597 0x16bc2ca81270b85 0xca6098858a824f) (w 0xce630b814b0b41 0x15fa17ac2f50c6d 0x36006859b028e 0x1d5a19ec41d0975)) (q (w 0x17b21a7c1390d5a 0xca20e6c1cd0456 0xc7c1fc43298256 0xce619c8636863f) (w 0x18442d9812b0b8d 0x2a406741ab8356 0x52430843598102 0x70c1634149801a)))) (q (q (q (w 0x146c09e858e86e7 0x163409e85a8871f 0x48c02581a2872f 0x12e3db838f017e) (w 0x49e0938329072d 0xca62dd812b0c39 0xfe21c7c0ed0d35 0x5042bc43978702)) (q (w 0x55a156c2ad0b52 0x11ec10887c70176 0x6e00d87fe8737 0x61e11881870b81) (w 0xc443af8113016d 0x1efc3a640b786fe 0x7c00a82cc8463 0xb3623a83f2802b))) (q (q (w 0xe7e08b86650b2d 0x1bc20efc1df0d8d 0x30c3c340bb8176 0x78e0f187b4875b) (w 0x4161fa8105019d 0x16521d8c6f502b1 0x158417d43bd825e 0x78e13581e2878f)) (q (w 0xf1a135c7df0249 0x7042f243e7804a 0x101600387fc87fb 0x69416b8875033d) (w 0x130c22782e4833f 0x13020d2c499093a 0x106c22884910462 0x102e0c7849c8813))))))))) (q (q (q (q (q (q (q (q (w 0x5438d440f883a 0x104e0db85e4802b 0x1d7a20ac2bd0ac5 0x872214c37905ae) (w 0xf7c0fd421d8b26 0x10f618c83f683f7 0x1b3a225c8190d91 0x113e26084bd0986)) (q (w 0x116e24e84c30f09 0x119e00480070d41 0x125421c818f08da 0x11c608984570936) (w 0x11c420e811308cd 0x12ce0de88108923 0x112430544918922 0x11c422883468977))) (q (q (w 0x114423844cd8922 0x13761e8880489ab 0x139c409804509fd 0x1fc2f282830a1a) (w 0xfa4093880f102a 0x137c400881089bf 0x5fc26a84c107ca 0x1c3420e840900ce)) (q (w 0x7cc26e82250426 0x106c248846d0932 0x5fe266811308e2 0x11443a687bf0971) (w 0x11dc261841b0912 0x6dc408440982fe 0x19a403f42f185e2 0x21a435a82e688e3)))) (q (q (q (w 0x11417882f685cf 0xfa40c382e708e2 0x158c0b187650226 0x67c23c822f0426) (w 0x127423b8457086e 0xbc6236817f0812 0x1dac02d805103a5 0x10dc21c816305e2)) (q (w 0x20420e9c40908ae 0x1e7c40842f180b6 0x124600486a08913 0xdbe407836f0bc9) (w 0x158c21c8113003e 0x74c21b876b086e 0x103a00fc40908ae 0x44c00486d9096a))) (q (q (w 0xa74235840e83a7 0x1a84089871b000e 0x5fc23b854503a6 0x3fa0e9c01f05e2) (w 0x122207fc29d07a2 0x127438181a105e2 0x57c07c80ff0836 0x151423c84c30226)) (q (w 0x11b40bf8477003e 0xe9c1a540ff83a6 0x137417c81f90046 0x1d2402b829d07a2) (w 0x74c23680ff0ff2 0x7c23b85450226 0x1f1414640ff82fe 0x7cc228849c83a7))))) (q (q (q (q (w 0x103c4028113000e 0xd2a146c43908d6 0x12440fc815f0662 0x11ac402840f051a) (w 0x74c21c829d07a2 0x44c0bf84770a8a 0x10e4089836e851b 0xe841d2807a85e3)) (q (w 0xbdc02284708663 0x314173815f0662 0x7cc11784bd030e 0x127410981eb03ea) (w 0x106c00a82f108da 0x10e407f83e9051a 0x11dc00f854503a6 0x44c0bf84c308f2))) (q (q (w 0x18d42228636802b 0x144c2a683ef003f 0x3fe13f807e818b 0x1f3a0bfc2790055) (w 0xc5418887550502 0x154428a81a704ae 0xc543aa82fd07de 0x54188801f0622)) (q (w 0x1fc12e885e83d7 0x314109881501fe 0xb9423584a1034a 0xbf40b484390e22) (w 0xc541888755061a 0x11ac22740c58056 0x9e6186871107ca 0x31413c88190c49)))) (q (q (q (w 0x102a062c01503d6 0x59420e871108d6 0x181a062c015018a 0x115424e41eb873e) (w 0xa36236827f83e6 0x1b3a0f5c5b103d5 0x35c0f583470e0a 0x1544187846d0cee)) (q (w 0x1c82173c2fd07de 0xbc6048818708ee 0x89417882e7003d 0x113c0d28341045e) (w 0x1c44146827909ba 0x3140b5846d07d2 0xc541888755061a 0x101c41d40c5802a))) (q (q (w 0x9e622d8498834b 0x8d60f9818f0469 0x7ac273850d01fd 0x8cc0bf827304da) (w 0x7cc1098257046a 0x5fc0d3827281ff 0x8cc23b818682ff 0x1d5407f817f0e6e)) (q (w 0x74a07fc3e903e6 0xc4418380ff08a6 0x6942278279062a 0x69c01540ff876a) (w 0x9e40f980ff067a 0x112c1da81a5089e 0x31600a80c5076a 0xed412b814d0d49)))))) (q (q (q (q (q (w 0x1b2431986250b02 0x9fc23340ff8c26 0xbf418a831101fe 0x5fe0d384b7081e) (w 0x3fc186845305c9 0x5fc17e83150622 0x123422984b881ff 0x3fc0d28279098a)) (q (w 0x69422a849481ff 0xa1a07fc0ff0986 0x520bec17d004a 0x64c20f401581fe) (w 0x5fe098873881ff 0x6961fc87bd07e9 0x69e35382630715 0x215a0e9c3bb07d9))) (q (q (w 0xd24047405d80ba 0x115c208866e811f 0xbac228828483d7 0x7ce39f846d068e) (w 0x148a119c2910829 0x1c7211ac36506ce 0xc0428c42738e4e 0x21441ce427985fe)) (q (w 0x1ba41da83cd0c62 0x9c4413427f89d2 0xc4c1fb831300a6 0xc4c1c8867a850b) (w 0x14ec30d4287904e 0xefa146c8271066 0x173432b85b70256 0x111c31786170cb2)))) (q (q (q (w 0xe4c395828d0d6e 0xa1402885e5104e 0xb9e143831305ee 0x173c42886eb0c61) (w 0x144179829f0886 0xe0441585e505ee 0x74441383b506c6 0xa3439582e70bfa)) (q (w 0xa161898285050e 0x8f2173c8610c21 0xbae28286d7084e 0x9aa178c2250c91) (w 0x1e943e081a10172 0x16c0c6815708aa 0x1e4413581a08173 0x115402d87a50e16))) (q (q (w 0x1e443d240b98172 0xbc405c81b70b4a 0x2e60b3816300b6 0x6360e081bd0a4d) (w 0x9240db426b83ba 0x7043274249898a 0x77400d827b05e3 0x81c23c86fb0d46)) (q (w 0x171c09882e68037 0x2042103c8690b36 0x1104320401b8036 0x16c399869e85cf) (w 0xc061ab87c285ff 0xb7617d82dd05f1 0x6a4210829105ad 0xfdc16086b88353))))) (q (q (q (q (w 0xc4408986b50eee 0xafc22c84c68663 0x141437486d7047e 0xeec34180e909d2) (w 0x6e00d820e857f 0x82a107c3d50511 0x1ec200dc4790036 0x13b2105c293065a)) (q (w 0x2f4092428988ee 0x6a05ec0fb00aa 0x52092c179044e 0x2b40d5417986f2) (w 0x170c094857c867b 0xeb21a0c2ad0b5e 0x8b400a434988f6 0x2ee23d80ba802b))) (q (q (w 0x83a119c2c30465 0x11e4147420f893e 0x82e14d820a851f 0x1c9214dc1130639) (w 0x189417242c38226 0x5460a8815a85cb 0x1fd203cc07906b9 0x14417b415b80b6)) (q (w 0x8c180431d8626 0xe23f80028603 0x7ca038c07100f1 0x3bc08f4079845e) (w 0x8be2af835083e7 0x4321a5c0950b31 0x86c1d5410b8216 0x33605480cc86af)))) (q (q (q (w 0x1ea1b2c67106b1 0x994307407b8152 0x1eba1b3c6ed0b5a 0x176a1b7c2c70456) (w 0x8427f438b81f2 0x17fc05085ca873b 0x5bc0b98412873f 0xd0c32d877882e7)) (q (w 0x18440a0857e8687 0x1f9205ac0b50b66 0xc4c3f64287850e 0x2dc166408d811a) (w 0x115c258829a859b 0x1ae417382a08743 0xc7a150c3df07b6 0xa542fb805304e2))) (q (q (w 0x167a173c2a10616 0xaec35a40df81be 0xaee19882a1052a 0x18b42da85f10b95) (w 0xf7c1888562863f 0x1eb21d2c2bb079a 0x16e431885cf04fe 0xf8c1da831f0882)) (q (w 0xb3c2fb87a5079a 0xc2c17c804505e6 0x9fe1d282bb0542 0x1e9413f86b70e85) (w 0xa8417382950616 0xf8c15d83a50bee 0x180438a865684ff 0x7d406742958c2e))))))) (q (q (q (q (q (q (w 0x44c0ea41f581aa 0x45a0b2c16502d2 0x4ac2dc41698a7e 0x128435d412b8b9e) (w 0x198a136c27f04da 0x5142ca42a184ba 0x16ca15dc58b0b36 0xf9c3cf42e7827a)) (q (w 0x17920dbc05b036e 0xf3413a42f380b2 0x9d61e583c90d82 0x18642c381350b9d) (w 0x15f40d383bc8617 0x16040d3431f8c26 0xc7c09881350aea 0xe960e385e4863f))) (q (q (w 0xe9e4388713040d 0x1434273817f01bd 0x3d4156828307d2 0x344381822301ae) (w 0x18d2068c4a30426 0x88e2cf86510f1a 0x195c2d0878d0c6d 0x1a1c1b68223088a)) (q (w 0x2c438582fd0622 0x58c0ee81d50412 0x6c37a819d10e2 0xbc4202416382f6) (w 0x16437a819d02c6 0x5ec05e80d102f6 0x111432240bd80b2 0x2f441540d18c82)))) (q (q (q (w 0x2f6063881101a2 0x172c313817f0b3d 0x193c0e3881082ff 0x1eca05ec0bd03ab) (w 0x77614882a505ae 0x108c11284b3000d 0x65420180bd03ba 0x6a400d41958c9e)) (q (w 0x5f207fc0ff024a 0x740bd802505ba 0x108a00ec4790036 0x3fc00e865d0326) (w 0x204200ec0bd032a 0x1d5200ec01d00b2 0xfd207fc8710e26 0x49641c88370ef6))) (q (q (w 0x189c32884fd0c69 0xc44198876082fb 0x1d2207fc0ff0e96 0x58c2394193821e) (w 0x14cc141876f0426 0xa7c2a885470a2a 0x7407f831110e6 0x193c02c81c1078e)) (q (w 0x31c0bd86f5033a 0x212a0b1c0bd1022 0x111432b863710b2 0xbf4188816302fa) (w 0x7407f871b0326 0x2f4408864f00b2 0xaa00ec82b0e26 0x12840b682e504d2))))) (q (q (q (q (w 0x59419a819e8057 0x1c6c438801d0056 0x5ec0e086f5033a 0x193c4088059017a) (w 0x11e41248210803b 0x5ec1e38023003a 0x75405e881100b2 0xae0bd8821003b)) (q (w 0x11e411480b10419 0x1411488250dee 0xd8c36640b188f2 0x17c3158131012a) (w 0x2f6304859d0b92 0x1d2c17d80590bed 0x18ec1aa82cf053e 0x13a4374882b064e))) (q (q (w 0x1d2a07fc4eb0d96 0x110431d85a3059e 0x1ba407f80950b3e 0x1f5207fc82b09d2) (w 0x45c0488065000a 0x11e407480ff02fe 0x2c42e5862d018e 0x12ec06085e50892)) (q (w 0x49a07fc0c10bca 0x20ac05e80ff024a 0x2c423c8871018e 0x2f61bf83488163) (w 0x2c605e87130161 0x7405880b70c9d 0x9d438e40ff817a 0x11e407f805f0c9e)))) (q (q (q (w 0x7605e801d0162 0x18b202fc02b1021 0xb543b440b18642 0x30c394874906f2) (w 0x14089805f0692 0x84c33340bd88f2 0x18cc37d83a707e2 0xd8c1bc83870c26)) (q (w 0x7423c88710692 0x17c05e830705fa 0x9c03082f8817b 0xd2406182a90646) (w 0x7402c817b0056 0x7605e85f7017a 0x9e1fb830507e9 0x18d2015c37f07f1))) (q (q (w 0x2fc091406186d6 0x45c0248822817b 0xc5c3f640498236 0x15c05e40bf8d56) (w 0x2f613a838880af 0xfc207fc27107f1 0x1afc2a683c104f2 0x44e380825f0a26)) (q (w 0xb0a08bc47d0989 0x1792092c291086e 0x17d41d541638366 0x21742c8416584be) (w 0x3b41ce858e82f7 0x207c027812300de 0xee428c417b82f6 0x5ec15d417d876e)))))) (q (q (q (q (q (w 0x342cd886304fa 0x5ee04980de801b 0xbda0bfc3cd075d 0xc3414c41938622) (w 0x1e9a0cac423057a 0x99c042810905da 0x16520b3c16701e2 0x12b43e6400d801a)) (q (w 0x160c09a8614833f 0x15e409885748353 0x51c09a858c8367 0x97c11f41358366) (w 0x3ac05a41b381d2 0x756091811f00a2 0x1f6c07d82a90cf1 0x3de34f80f701c2))) (q (q (w 0x12fc25e84370fdd 0x214088416b82d6 0x7760ed85e0810b 0x7460e181d10bed) (w 0x1a614e82e900d1 0xa5c1a2805d0f55 0x1cd41fb812100d2 0x2a02ec0ef079e)) (q (w 0x1f2c2f240698282 0x8360de85e48413 0x88e10d87590905 0x18d43ad82ff0a2d) (w 0x1a042cf423f8662 0x18d43ad814b0493 0x8fe13e823f0662 0x172c33e805b02c1)))) (q (q (q (w 0x25c049882b0e12 0x211c38781fd0c82 0x25e305847f0c9a 0x2c624f82570161) (w 0x2e425c84c10b96 0x11e424b822508a2 0x1cfc30580970bfe 0x1b0c2a683ed076a)) (q (w 0xd8c141850d0a26 0x202c236823f002a 0x8b430a81bd0382 0x130204bc64d108e) (w 0x18d2058c4b90162 0xed413f83e50fa6 0xd1c2e5860b0162 0x125c228841b0172))) (q (q (w 0x84c10c85ff08f2 0x8fc00a83630c82 0x6f40e0880b08da 0x211c327822d0c2a) (w 0xcc431a40b18c9a 0x25e32780b1012e 0x1e5c2da82770f11 0x10dc2a2860b0c5a)) (q (w 0xe1c03c87110c6a 0xe341c983950de6 0x202c23680970b3e 0x18541b181c1037a) (w 0x193c320822d002a 0x1d5203cc64d108e 0x4dc005409786de 0x6fc3e640b18bc2))))) (q (q (q (q (w 0x9c60ea85da847f 0x9d63eb81db0bb5 0x184213bc14b05cd 0x9de00682770fee) (w 0xcf213cc381104d 0x1f442f0427d82fe 0x1b42ed405580aa 0x17840a685da80db)) (q (w 0xbfc07042a58016 0xd9c130861c855b 0xd601a810484c3 0x1782082c0c10005) (w 0xf400f42bb910a 0xaf639785e4807b 0x2042161c3f9040d 0x62c1f942e78182))) (q (q (w 0x9841b386048317 0x2c6058850a84c3 0x34419686c10315 0xba634f85e48317) (w 0xbb607080650a2d 0xa72046c0d10119 0x344338429d81a2 0xc16068872685e3)) (q (w 0x15ba186c0d10cfd 0x344004431781a2 0x1e06880068013 0xde2190c0d10ec5) (w 0x3441e9432381a2 0xd1606886f2867b 0xeca1a3c0d10f25 0x34418c434981a2)))) (q (q (q (w 0xd9e06886b28633 0x1a621b5c0d10e21 0x34441b436d81a2 0xde6068872a86df) (w 0x3721c6c0d11011 0x34419a40dd81a2 0xe4e06886bc866b 0x11d2096c0d10259)) (q (w 0x344131439581a2 0xc6e068831a84c7 0x10a21cec0d10809 0x34421e43a781a2) (w 0x69e06881a6875b 0xa121d9c0d10fd9 0x34413d428581a2 0xc26068830884f7))) (q (q (w 0x5e2135c0d104d5 0x344166417981a2 0xd0e0688342859b 0xa1a0c6c0d10319) (w 0x34407f428781a2 0x9e068802681ff 0x2fa05ec0d10179 0x3441c440bf81a2)) (q (w 0xa36068828c8713 0x1721dbc0d110d9 0x344414405d81a2 0x69606881a48773) (w 0xd92139c0d104e5 0x3443f8436581a2 0x6e4115823e81a3 0xef623b84c4847f)))))))) (q (q (q (q (q (q (q (w 0xefe31084450c45 0xc3602c82a90619 0x20a1e0c25d10ed 0x4bc2e14083865e) (w 0xcbe09a85950afa 0x16220e4c1c90399 0x4cc097863d011a 0x79a097c5d310d6)) (q (w 0x189a0e6c479044e 0xdb43f041e780c2 0xe041fa43cb800e 0xf4e0e1861887a3) (w 0x694013839104c5 0x21e04387aa804f 0x10ea169c3bf05a5 0xefc27b4391877e))) (q (q (w 0x32e1df80ca87ab 0x208a04cc3bf0131 0xefc1ba43db877e 0x8d61df823486eb) (w 0x1220a9c3bf02a5 0xefc0894049877e 0x5f61df817c8227 0x17a20bfc49f02fd)) (q (w 0x1d444343bf8942 0x5e6116817880eb 0x9f21e5c4a10795 0xc7c1a0427d893e) (w 0xa1c093431f8eaa 0x1872143c1ab0682 0x4cc2d381390392 0x18f43a981370b12)))) (q (q (q (w 0xe0439841338ba6 0x4ce099812f0b4e 0xbc441381c90ea5 0xee431e41c98266) (w 0x72430e83290272 0x4bc2d382f10ba6 0xd643b941c98266 0x98c1ee82c50572)) (q (w 0x18f41fa83b7079e 0x162409481370b76 0x4bc2d382f10392 0xd1a094c5d30266) (w 0x1a44380412f80b2 0x30e06183468267 0x4c431c83790b45 0x173c095830b0272))) (q (q (w 0xe40a8412b8c32 0x5463ee80e08073 0xf4a0e4c05b05fe 0x10fc19c42b9838e) (w 0x13fa15cc1c30572 0x4fc02d869f01da 0xfac0a581c90572 0xdcc103413f8192)) (q (w 0x4fe06483eb027e 0x211c06488710671 0x147a09fc3eb027e 0x211c09f85a10db6) (w 0x4fc2f284490492 0x3b401088208393 0xbfc34f812301c2 0x67a070c1c900b6))))) (q (q (q (q (w 0xb1c0e5822b039e 0x4dc2e740ed87d6 0x6fc432419f8b0e 0xb1c09b822b0372) (w 0x67c22185e507d6 0x179411f80e101da 0xb1c076819f0886 0x1612070c3eb01c2)) (q (w 0x71442385b70286 0x10fc2c240ed81c2 0x20fa09bc0ed0b0e 0x38407681370286) (w 0x3b634082ac81c3 0x1a0400580a503a9 0x38409f800d0eaa 0x1a04138413787d6))) (q (q (w 0x2942ed41438eaa 0x4dc0a681430156 0xfac070800d0eaa 0x1c5c12040e1827e) (w 0x11432f41378d12 0x1b8c34786968287 0x2cc01681f4829b 0x7163eb81dc833f)) (q (w 0x7260ed87b70bc1 0xbe1c280b3005d 0x87a058c0070161 0x16ba0e5c477070e) (w 0x4ee0d1857d0276 0x18a0e7c4ff0bc9 0x6ac1788041009a 0x1aa2026c755005a)))) (q (q (q (w 0xfc14e8007054e 0x11ec11b403f8082 0x18c0e5821f031e 0x21c4016819f01aa) (w 0xfe43aa41cb8166 0xb0c02b88710396 0xb0a0e5c05710e2 0xba0eac05710e2)) (q (w 0xbe1fd8263020e 0x354067808b007d 0xbc3aa802d033e 0x21c40e581d50166) (w 0xfe40d5402f80ae 0xbe02b8871005e 0x13201fc75b0c69 0xbc02b88710702))) (q (q (w 0x136046832e805f 0xbc10380d5824e 0xfd2017c05710e2 0x1d541a0838104c6) (w 0xb1402b8871065e 0x2340934107805e 0x41c016808d840e 0x352016c05710e2)) (q (w 0x882083c05710e2 0xfd41e78263066e 0x2cc06780050116 0x67e01681070702) (w 0x33c0cf808f07e9 0x41c059838103ea 0xb2a047c02d000a 0xc6c083c12b087e)))))) (q (q (q (q (q (w 0xb405980cf0116 0x1d5401781ab040e 0xb602b808f10e2 0x1d54016837b0611) (w 0x15c017808f040e 0x10fc095402d90e2 0xcf41788032805f 0x4a202bc0a90102)) (q (w 0x2a419980f304fa 0xaec43881ab040e 0x15a045c871005a 0x7b4085405787ae) (w 0xccc03d8057021a 0x81c01682bb0102 0x129c43887550356 0x15c07982ba80af))) (q (q (w 0xb443881ab0116 0x15c1e783d080af 0x13602b8871009a 0x21c4093828d0681) (w 0xfd2026c057009a 0x21e202bc3cf00ba 0xf2405f83190346 0x21c41fa873107f2)) (q (w 0xeb40d185da80bb 0xb402e837701a2 0x47c05780570dce 0x9e406f405790e2) (w 0x146c0a0813d0016 0x21c402b80ef0716 0x7ca02bc6e7005a 0x17842ed814b0e76)))) (q (q (q (w 0x15c373802d10e2 0x1b42f0405d809a 0x1b9c016887100ba 0x2d2026c04d00ae) (w 0x2bc091887100a2 0x71402bc87104ee 0x2bc09f800c80bb 0xbb202ec05d10e2)) (q (w 0xb4028805d023a 0x64401b405d80ae 0x1f5c152403780c6 0x15c02e8871005a) (w 0x17609d80de80af 0xe0406f82390bb5 0x21c41f087d707f6 0xe0402e4063805a))) (q (q (w 0x21c402e406d90e2 0x1ee03683f880bb 0x18e03d80630765 0xe0434d80350d39) (w 0x5740a380df0e76 0x21c42ed800b02be 0x2e03187d7005a 0x40403b82ef06b5)) (q (w 0x174057869d023e 0x134031800b00da 0xb8c01b400b80ae 0xfe4016837d060a) (w 0xc4c13c8051063a 0x41a005c00b00ae 0x2c4388755062a 0xcbc0138340806b))))) (q (q (q (q (w 0x21c401a8313006f 0xe5c3aa40358016 0xfe2026c871065e 0x14c2f24051806a) (w 0x11241d2812a80a7 0xfc01a804d0882 0x146438800b00a2 0xe044388065007d)) (q (w 0xba02bc00b00a2 0x13402b82cb038e 0x21c40288381006a 0x1114165402f8016) (w 0x134017808c80a3 0x2e01a800b10e2 0x422017c051007d 0x211a01ac08904ce))) (q (q (w 0x21c43aa82cb0376 0xc40c780cc809b 0xaec07880350012 0x6ac103800b005a) (w 0xd602688710eaa 0xa7400481e10105 0x2a404080330062 0xaec178836501e2)) (q (w 0x1d5402680350082 0xb443882070356 0x32406a40318016 0x37a019c8710062) (w 0xc4c0188033072e 0x6941a040358062 0xcc06f8381006a 0x1cea018c03110e2)))) (q (q (q (w 0x176c3e4881d0472 0x21c400580310f6e 0x9e40344033805a 0x176c019804b0a36) (w 0xc43db802d10e2 0x1d408f40338016 0x9dc05a80af0392 0x2c018802d10e2)) (q (w 0x52c13a402d8066 0xe3c0068149038a 0x2c0188033005a 0x3ac28f400b90e2) (w 0x5142db86810eba 0x185c165833905ea 0x3607081d107d6 0x8d41a982af07e1))) (q (q (w 0x147a016c3c30196 0xd741af83330552 0x1b0c28682948063 0x3423f81fd0e1e) (w 0xcac2f2403390e2 0x1c6201ac1810382 0x103420c40418942 0x1043068201030a)) (q (w 0x12cc2a98035100e 0xacc16c865907aa 0x11941f8846108c6 0x19ac2a68485090e) (w 0x143428885130d86 0x113432a83b50c86 0xd64388617001a 0xd423f81fd0529))))))) (q (q (q (q (q (q (w 0x1aa01ac871001a 0x6742f240418122 0x5d416984f88097 0x14605086d4809b) (w 0x1e7202bc0a10d99 0x1761f4839f0142 0x25c0dc80090161 0x532031c1c3037e)) (q (w 0x19b4240406584be 0x118c22b84110e02 0x1ae181857080d3 0x97c03484310956) (w 0x134411a406988c6 0x1d604c804880db 0x190c2f383910195 0x1ee406884e80ef))) (q (q (w 0x12bc16d843300d9 0x1b62b8855107de 0x18dc30080a10065 0x9c2fe832e8067) (w 0xe1738002804f 0x20600f879b1086 0x3a4041c21b0285 0x264023865e8113)) (q (w 0x161401a837102fa 0xbdc17e8315069e 0x76410d852d0112 0xd607485e70c86) (w 0x1a2412081710071 0xb5a01cc6c30a06 0x224045c65d066a 0xadc2884035806a)))) (q (q (q (w 0xdc401480a3082e 0x11c04c817d0996 0xc5414f834f0b06 0x11417b82fb05fa) (w 0x178c32f80450116 0x14b401a84450c7e 0x96c12c81d90436 0xa643980e9029a)) (q (w 0x132a01ac0e90cbd 0xec28680990146 0x179c32680350072 0x96410d81d90c86) (w 0xd6074814d04b6 0x140c265850d0145 0x18fc2f182410132 0xd4222842f05a2))) (q (q (w 0x14b412c825b0052 0x21cc40780e9029a 0x2040ec88430436 0x30a014c01f102a) (w 0x164350403588f6 0xe4c05682f90666 0x364105885f06d6 0x20ba01cc81101ae)) (q (w 0x50c27f818908a6 0x97442f83d9097e 0x20ac01c814d04ae 0x86c408849f0066) (w 0xb2412040338f36 0xa0a01dc5050ab6 0x12f4230803b0a1e 0x53412b86ef07b2))))) (q (q (q (q (w 0x111410d81d9093e 0x2841b4822e8077 0x2b441583d9064a 0xec06b80390df2) (w 0x1e6c10d8033088a 0x20440de81a1020a 0xa4421849f022a 0x4da014c01f102a)) (q (w 0x193a019c6c30a06 0x1792014c6530052 0xbac03b4039820a 0x39407182b5013a) (w 0x1e8c26d856d0a1e 0x86c1ab80650446 0x118c001879b03b2 0x2054014825f1086))) (q (q (w 0xc940bf4003803e 0x35c074835110e6 0x17ac39c80950a66 0x9fc38e83630aaa) (w 0x37418b882b01be 0x9fc188871d024a 0x194c4218003102a 0x20f403440298c9e)) (q (w 0xed403585728077 0x205412f83110076 0x193c01480031086 0x4bc2f2400380fe) (w 0xee06085e48053 0xc443dd810f0325 0x10041ff84aa80b3 0x11241d2881680cb)))) (q (q (q (w 0x4e408a803f0eaa 0xa1440d40698006 0x168a035c1150352 0xc7a03bc32f038e) (w 0x1dc3278115050a 0x1ac22084490bca 0xc098811500d2 0x11241d2831e80d3)) (q (w 0xc034861510f2 0x8940ef4003822a 0x1062a6804080d3 0xa22035c38303ed) (w 0x53c026407788c2 0x1c3c07182050306 0xf1433b404d83b2 0x342f7408181b2))) (q (q (w 0x3431b4089908e 0x117419d828a801b 0x54427f408b88be 0x1792046c05b05fe) (w 0x106c14d408f8e46 0xc4405b82cd07e6 0x25e0118122812b 0x1792051c1770bc9)) (q (w 0x6d42f2404f809e 0x16e02d85e48153 0x1792056c1b10bc9 0x6242f240af835e) (w 0x2ce3cf85e48163 0x179205fc6790bc9 0x1f7c2f240c182c2 0x3263f185e48187)))))) (q (q (q (q (q (w 0x1792065c6e10bc9 0x56c2f240cd8ff6 0x3461cd85e4819f 0x179206ac39d0bc9) (w 0x9ac2f240b98172 0x37e1d885e481bb 0x1792071c18d0bc9 0x3dc2f240eb836e)) (q (w 0x15602a85e481df 0x179207bc30d0bc9 0x3b42f24101850e 0x2260d6808881db) (w 0x1792082c1cd0bc9 0x18c2f2408d811a 0xce01985e480c7 0xcc04880d70195))) (q (q (w 0x1b6c05a40338e1e 0x3fe07f83f6816b 0x32a083c31100b6 0x143404885031062) (w 0x42e12f83ab09b6 0xbea013c36f004d 0xe64022829f059e 0x14cc29e811b06aa)) (q (w 0x4362a88547061e 0x43e26c86af0365 0xd8c1a281870a6d 0x1b6c28b41159056) (w 0xe9409a411d8412 0x49e17e82f6823f 0x40207cc0f90195 0xccc3504027804e)))) (q (q (q (w 0x394007804c8253 0x14405085f30ea2 0x15405a8148809b 0x3b42d0404f809e) (w 0x2d602d81ce80ab 0x3b6438800307d1 0x86c0ec86c30065 0x210c10d884100b6)) (q (w 0xce0768815018e 0x1bc0e7802102a9 0xcc02781230242 0x193a010c87101da) (w 0x8640780210662 0x24c41583870b41 0x21140ec870f0406 0x5440a887100fe))) (q (q (w 0x193c0108079088a 0x8040b780b48067 0x1fc01983e9108a 0xce40a880f10e2) (w 0x123c02b80b907d1 0xff422b862f100e 0x20ac21b8307041e 0x8642d08387068a)) (q (w 0x111400a83630066 0x1fc4078079102a 0x8432784b310e2 0x3422280788067) (w 0xe22019c0330042 0x193c019804f84fe 0xd0c0cd40218042 0x86c08540338522))))) (q (q (q (q (w 0x194c001884307d2 0x203c438807f0042 0xd842094057902a 0x5bc06b8129067a) (w 0x65c23b806b0052 0x804371885f10e6 0xf040d986931056 0xfa402e86c30a06)) (q (w 0x136c085850d0122 0x203c32781fd0756 0x1fc010865304be 0x15c40a81d910e2) (w 0xd8c23b80308053 0x814089882b0122 0x1b0c03a887300a2 0x143407280e909ce))) (q (q (w 0x76412f8701106a 0x5ca018c5e70c86 0x46c11e8045032e 0x14340ff84e70a06) (w 0x19342c287010062 0x20aa018c1d904be 0x15ac02684ab00ee 0x141c28184d70a02)) (q (w 0x1094216823d0a12 0xd4a026c44503b2 0xafc045802d00da 0x4c2ad86cb0a8e) (w 0x139c1878001001e 0x1240ba84e909d6 0x132c26884e50a62 0x97c0cc81328003)))) (q (q (q (w 0x7640ff8000801f 0xf6c023873c8003 0x122009c09d0132 0x400982050da2) (w 0x160c026800f0996 0x11142f1863f0b3e 0x76412f880f0062 0x85c10c82150426)) (q (w 0xfa410c80548003 0x193c1d280290002 0x21c403f881500ae 0x3e40780210ca6) (w 0x34c267807d0205 0x1b8c00b83630a12 0x32c06b80c10d7e 0x4e05a805b03fa))) (q (q (w 0x4c05580a50a2d 0x167c08e885f078a 0x41f4800f088a 0xe9401482130432) (w 0x203c40a825f00ae 0x21c4329801f00fe 0x382000c0210c9e 0x4044801f074a)) (q (w 0xed40b240018c9e 0x15ac23b837f0e9e 0x43c281882b0a1a 0x2341f4400f8366) (w 0x15c04a8873001e 0x21c403f80210ca6 0xc4440a81d9101e 0xfa2007c64f0002)))))))))) (q (q (q (w 0xe940078107063e 0x193c4388001101e 0xdac2a283208003 0x4e0d38340801f) (w 0x170c08f81a70201 0x174401c85c6802f 0x21c400180010b82 0x33407c82bc8043)) (q (w 0x1fcc1e3402980b6 0x46c341834a805b 0x6000879a8063 0x1ac19180bb0539) (w 0xec016403988f2 0x1b7a023c4790dca 0x83418080d500d2 0x193c023817905ba))) (q (w 0xfc400f40478076 0xfa2024c4e70a8e 0x20ac17e80490062 0x1b940bc83a7068a) (w 0x11440a836308f2 0x193c43880c5008e 0xc600080ed020a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1523894),(1,136352328269855),(3,98967590600839),(4,98967590600851),(5,1761313),(6,15033253921),(7,9298280541962679009492),(8,138548934615101),(9,72846082531392577216839713),(10,139104932995288),(11,72846082531392570035281950),(13,1121499123901980838),(14,16711606407),(15,1835104),(16,1117015865373737006),(19,9187491964187234910241),(20,986388934379487278),(21,136904298914000),(22,119861129887878),(23,123158188507169),(24,76472823150806906347831328),(25,76473782561672965876555981),(26,118209782071431),(27,1013415479879008289),(28,76171514199756066751176851),(29,102266863411246),(30,136354475729030),(31,1008911880251293729),(32,7160299711899122661095912440545303),(35,626472923517398127902308024366),(36,1292656244263878688),(37,102815948431406),(39,139104932995297),(41,9731956782),(44,1135043461714288782),(45,10671480878),(47,14362796167),(48,1008889886260535383),(49,1008912430006648865),(50,208915598712892),(51,1108004270019051655),(52,1121514516997644435),(56,1108004270018814099),(57,10552181674938504306717),(61,9076635854963142344838),(63,1572928),(64,309514329224215505248077455382),(65,43223562456053045203820570),(66,66497856869814173953056908),(67,66498779310600650860159120),(70,12483551278),(71,114362766581806),(74,1135044011470102747),(75,109412078436487),(81,100616656707630),(83,5755947167477362335776),(84,94019452526638),(86,11476787246),(87,11476983854),(88,93469830922286),(89,819748600200347694),(91,1121528813467689177),(94,136905372737755),(95,119860056285230),(97,9076640348665285820462),(98,9335174030109896605854),(100,1085466476846366750),(101,87421510402094),(103,981902377182347310),(104,7932924208294927843374),(106,810742502202130478),(110,1085470326815875118),(111,806237802928947246),(113,132503232208942),(115,12765628834200420605963),(117,981884785734705198),(118,16644522142),(119,118210050646062),(123,977399330867568686),(127,15101198478),(130,1121498574078943278),(134,874013476387028890214644047894),(138,41376623181589497702882559953380007968),(139,137455598223542),(140,990912328974688403),(146,1139547061341520077),(147,13557153873),(150,1013430327245988043),(169,143617366974359995321851920390),(171,11476811910),(172,12013682822),(175,12147900550),(177,11208351790),(179,842272646657892496),(180,27808651527870649867649046),(181,76473782548150619974631605),(182,1941713),(189,83566574952471),(197,68010158000122907034435726),(201,132506252296334),(202,1117025214377181352),(233,12987070831177367224352),(241,6899906537418346700947),(242,100067639189650),(243,1008923974476546137),(244,114859759342597481028821024),(245,596758433233301089616807788576),(248,1126034609567867050),(251,9298280544712934490313),(253,9335178537559492665549),(257,11437373169657520209951),(261,1139531116678127770),(262,16174653486),(270,1116998272919207993),(278,139104932995265),(280,995415378779308232),(281,15638151369),(297,9224218816401340842118),(304,1135012671697158205),(310,139103321940141),(313,1085491220020125900),(317,12080996520),(319,16980386013),(327,9187591041181961060522),(332,1117025213370466502),(333,1135039612819579088),(334,14228750536),(336,1292568831142920221),(350,80273879384110),(352,14631510217),(358,9187564039927309664456),(370,9335178530960275210428),(372,10671570990),(377,9597673518),(384,14564253847),(400,1135044011469996236),(401,136903762043084),(407,864778000075456545),(410,1139547061341495496),(414,121510733349021),(415,1112509519048122522),(417,1085495068377948360),(420,1126020316923117710),(435,123709890978001),(437,16174973137),(438,842273747646120104),(442,297135835857889432578000748568),(452,136905372737756),(454,98967590625448),(458,123709890977992),(464,1130536013192208592),(466,16174424110),(467,1121516168547008716),(478,16779256023),(479,1139544860908806301),(483,14631354510),(485,76471457997162163891142791),(500,1294366),(510,16174620718),(521,93469629595694),(538,15237947404190225203287),(611,14020088509750865256508),(612,117661301325958),(617,1589839396059447356),(627,3383583),(634,16980558011),(650,3547457),(655,9798991978),(661,27808651527870649867649038),(670,3383643),(674,120410886242509),(678,3514721),(683,86441553801710807428620317),(684,3383667),(694,37783211921949166198521888),(711,83572682702872),(735,120410483564686),(746,104579979539987651130777687),(747,819754099772031030),(807,240),(809,2064508),(814,14631379086),(817,157784281153568),(820,2398328948755641057294),(825,26599578080272879938953242),(838,10551974489564368805902),(848,1196166),(849,102816619585670),(865,3383607),(866,37783396371375504784556064),(875,3416445),(882,16980558043),(894,9076640358562769608851),(897,1126002723596443802),(906,1441218405574565920),(909,132504641192071),(910,132506252443864),(911,6899906541816393212058),(918,16510574779),(930,12765709902292852490266),(934,117661704470728),(936,10551929453568162258970),(938,1008911880251637793),(943,119311374614730),(944,1135039612819472587),(952,3394610784962370650134),(954,563003285641371677),(959,16779255991),(961,111611974123661),(967,37783211921949165929889821),(972,1126002723327918234),(973,1490998),(976,1139540462862303419),(980,1126003273486385299),(989,138554639982734),(992,128107467563142),(993,119311374540934),(994,136905372827849),(999,864790096045736000),(1012,1008889886528970839),(1013,76473708761173775380611253),(1025,810742502202212376),(1027,98967590600810),(1029,98967590600806),(1031,47),(1034,1523770),(1045,1753174),(1046,11437733493362508881970),(1057,2031736),(1060,16174817326),(1063,1107986675685015686),(1068,1135026959979126877),(1069,10551803340134145040398),(1071,1277980),(1079,1581102),(1080,193),(1081,1785946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2469397,get4 s2469397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2469397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x115c0b1849300f5 0xc421b8307009b 0x41423c803b008e 0x193c43880c50002) (w 0x10dc026403181da 0xc418883a7008e 0xec43880c50dca 0x3b408284790c9e)) (q (w 0x1041f740318002 0x217c06c83c50102 0xfa400f865300fe 0xc5440a808704c2) (w 0xe8c1d482f905fa 0xc8401c84c90556 0xaf43dd847910e2 0x3b43bf8031094a))) (q (q (w 0xe6000803b0c9e 0x129401c83070b7d 0x193c076877f0062 0xec35040398002) (w 0xcf404340418002 0x216a026c29301e6 0x21c403f885f0542 0xc84026881507d2)) (q (w 0x8340348008809b 0x1040268297001e 0x41401c804500a6 0x3b43bf8031094a) (w 0x129404a80010c9e 0x193c076877f0062 0xec01e40318002 0x64c09282d68073)))) (q (q (q (w 0xec01480390622 0xc402d80010c9e 0xec02c80388077 0xc402d80010c9e) (w 0x129402380148073 0x743bf81050052 0x193c018805b0072 0xc4407f40018002)) (q (w 0x23400b80208053 0x21c400180010c9e 0x234013802e8007 0x203c000800310e2) (w 0xb3400a81f68003 0xe1888479016e 0x200bc23b0001 0x9a4000402183c2))) (q (q (w 0xbe1338000804f 0x2018c0fd0001 0x3ec000403981ea 0x10612380008077) (w 0x2023c24b0001 0x93c000404d81e2 0x156128800080a3 0x202bc4a10001)) (q (w 0x954000405d84de 0x1b6126800080d7 0x2037c4a30001 0x90c000404b8096) (w 0x1de122800080eb 0x203cc6fd0001 0x13d4000407b83e2 0x2063d4800080fb))))) (q (q (q (q (w 0x2043c0c30001 0xdb400040898e06 0x23638f80008117 0x2048c2530001) (w 0x78c00040938e5a 0x2663d08000812b 0x204ec28f0001 0x6c00040a58232)) (q (w 0x2ae06e80008037 0x205ac26d0001 0x5c0a940b7877e 0x2e60b38000802f) (w 0x205dc7990001 0x1a8c00040c181de 0x61e580008187 0xd2058c0b101a9))) (q (q (w 0x6a01ac05f05e6 0x2202fc2270146 0x28e106802707fa 0xda41da80a51055) (w 0x86c23186c50ada 0x1e6c03f88430ca6 0x193c0ab88490146 0x31e037805504ae)) (q (w 0x33603e820b08f9 0xfbc42184d30ca5 0xbe41d782fd076a 0x35603782a9065a) (w 0xb5414e80cd022e 0x31c179871b0692 0x1bc02a82570c9e 0x86c3c740c7803e)))) (q (q (q (w 0x217c03f8463078a 0x21243cd88430ca6 0x1fac00f80cd8c9e 0xbcc1fe871b000e) (w 0x55c003c64f041a 0x31c03b80390062 0x1c6c2a2829c818f 0x38a06cc2f306d6)) (q (w 0x31c32781570042 0xebc19e80108043 0xb5414e832d01aa 0x1fc08b806f0692) (w 0x1d438d87eb1092 0x84179800503ca 0x193c063804100de 0x38c0354005803e))) (q (q (w 0x175a008c06f0176 0x2c406487cf0106 0x332010c3fd1092 0x8344218021004e) (w 0x14008803901ae 0x562020c01f0c9e 0xc40208051000e 0x193c03780110072)) (q (w 0x111401f4005800a 0x193c002800d1092 0x2b43e182f8800b 0x31419f80d906d6) (w 0x1bc26283bd045a 0x1fa42228060800f 0x1fc42f86530eea 0x7e4069801f001b)))))) (q (q (q (q (q (w 0x424006403f805e 0x1540f7801f01a6 0x1f040118019007e 0x11bc24e845505f2) (w 0xff4056827b0112 0xa5c19f80431092 0x8340088007001e 0x1bc26283bd1056)) (q (w 0x1e3278005074a 0x194c3a882650cc5 0xfa43cd807f10be 0x1a8417982f8801b) (w 0x1d4414f804905fa 0x3141b1879b0ce6 0xc4424800d07d2 0x20ac00380d70072))) (q (q (w 0x14037864f077a 0x140318754800b 0xf2002c64f074a 0x1bc3bf8007806a) (w 0xff41c64005800a 0xfba006c20d004e 0xcd41da82d7024e 0x2b41c6865d02d6)) (q (w 0x144c2a6800d07fa 0x15c106807f0e2a 0x1cc058400d9086 0x3e02e802710be) (w 0x2040eb882d01bd 0x139c361800f00a2 0x1fc10d82830a1a 0x834439800d1086)))) (q (q (q (w 0x141f4879b00ae 0x217a006c64f10de 0xbf402488730aae 0xcc41580b7074e) (w 0xb04245848f0686 0x5423b83630f36 0x7a007c05707d2 0x1403e800f001a)) (q (w 0xaa4350400d8c9e 0x10c417e81ea801f 0x1b5c2a684a907de 0x86c141850f0a26) (w 0x212423183bb00fe 0x193c42188730ca6 0x563cd8005001a 0x3a00cc04d00d9))) (q (q (w 0x217c415802f010a 0xb7c06b80db064e 0xb5c3c187450732 0x2b41e382f7059e) (w 0x3e43983bb071a 0x1a3403380450165 0x11fc415837508ee 0x1752017c3630f36)) (q (w 0xb6c3e2802f069a 0x12bc03284690862 0xac417e83bb098e 0x1a840388018805f) (w 0x1b200cc47700ce 0x1d4410180d703ae 0x99442f80191056 0xbf4007802f04ae))))) (q (q (q (q (w 0x14f436b854d07de 0x143c28984e70d86 0xe941fe82830a1a 0x834424807f0f36) (w 0xd8c43986530776 0x1154237849c8067 0xff41c6800f06d6 0x130c03d809c8073)) (q (w 0x43201ec49b093a 0x6441580a1064e 0x217c01c803d08aa 0x14f4140825704ca) (w 0xe942a885470a2a 0x21cc1dd879b041a 0x21c04286a08073 0x1dc201fc4770552))) (q (q (w 0x217c01f882b0142 0xb7c140825704ca 0xb3c16b87830a2a 0xf1c17b8541053e) (w 0xe3405680af001e 0x3e43983bb0f36 0x139c29e86d7005d 0xbe140850d0a1e)) (q (w 0x1b408881ef01c5 0x1e0c0b482df01ae 0x1d34050832705ae 0x217c20d80191056) (w 0xbc12b8265007a 0xe41f782fd001e 0xd8c019821307fa 0x212403f879b074a)))) (q (q (q (w 0x21cc32983bb041a 0x661918114801f 0x3dc40180b90b1d 0xc1c21a882b070e) (w 0x217c01c8019052e 0xa0c3ba82130432 0x15442a3851507fa 0x1fc1dd800f03a6)) (q (w 0xfa43cd88730ca6 0x8341d280151092 0x7c002800d0c9e 0x344248754801b) (w 0x1c006c64f074a 0x3e23c807c800f 0x1d5400e80530059 0x201a00ac8710016))) (q (q (w 0x1a8402f8069041a 0x740164019803a 0xbe002800d000e 0x2a41c682250035) (w 0x201a00dc05f0096 0x217c00d8095011a 0x14ac28f80d701b6 0x18a4193802f008a)) (q (w 0x173431788590032 0x193c007801d00be 0x140068007002a 0x6e00e86a08033) (w 0x6c034820d1015 0x6e327805f088a 0xe6400b842b08bd 0x26c04f81e901ce))))))) (q (q (q (q (q (w 0x145429e85590dae 0x15442a38549021a 0x1e44274017864e 0x5c0e981e70452) (w 0x111441583bb0bc6 0xfa4439865300fe 0x21c40fe80190036 0x54007801d08f2)) (q (w 0x7c002800d000e 0x1e23e8092800b 0x21c065400d8182 0x2fc01680250046) (w 0x25c016401580b6 0x5e060805b017e 0x8c416b82e10131 0x16c32e80c1011e))) (q (q (w 0x640b682e48033 0xba200cc05b0cba 0x1400b80050076 0xa8c05682f8800b) (w 0x140528367072a 0x5e0378157022e 0x4600b80110c9d 0xbe40c58367075d)) (q (w 0x1bc1a4812d0552 0x1400882f3022e 0x9fc139401180de 0x16200bc05703f6) (w 0x5c23e401b815a 0x19a200ec00500fa 0x8741f4807f02f6 0x1c743cd875f0702)))) (q (q (q (w 0x65414d80450ec2 0x741fe831100b2 0x76002864f1092 0x5c00d40118022) (w 0x1432784c508fa 0x11f200fc011008e 0x193c26281fb04e6 0x8e0378005079a)) (q (w 0x16401082f302bd 0x14421864f041a 0x4400f803101ae 0x9420940118046) (w 0x7200fc0b3078e 0x2c00340118022 0x193c0568028800f 0x14c01b400b800a))) (q (q (w 0x1c437800b003e 0xcba003c0050022 0x193a005c3a50026 0x460028007017a) (w 0x193c002804f000d 0x14188802a8027 0x7e3278007003b 0xe2411882330535)) (q (w 0x4c00880218622 0x7c3278005000e 0x52006c00d000f 0x11f400680118182) (w 0x1a006c0070182 0x84327401385d2 0x3ac26180770032 0xec00280c10022))))) (q (q (q (w 0x1e009800d000e 0x1ac0ab80a30035 0xd403780910186 0x162006c005000e) (w 0x1406880170152 0x4600380350186 0xd400880ad0059 0xc041084011800e)) (q (w 0xe8402c871d02c6 0x22c03584c300ae 0x441fe8195041a 0xc44003800d0532) (w 0x3c010400d800a 0x7400380050006 0x36327800d0007 0x34018803502ad))) (q (q (w 0x3e3278011000e 0x14401380090d41 0x602b80b50002 0xc402680a710e5) (w 0x1fc32980350d42 0x2c00680011086 0x193c00783fd10e2 0x193c0558007000a)) (q (w 0x63278003000e 0xec0608035019d 0x203c0038001001a 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h55 h57 h59 h61 h69 h80 h88 h95 h97 h103 h111 h115 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2469397 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),(R Z4045 u117 117)⟩,⟨Z486,(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z486⟩,⟨(R Z669 u69 69),Z2029,Z3575,(R Z669 u69 69)⟩,⟨Z970,Z2256,Z3911,Z970⟩⟩,⟨⟨(R u65 Z128 65),Z1413,(R Z2696 u115 115),(R Z4091 u115 115)⟩,⟨Z531,(R Z1769 u39 39),(R u127 Z3154 127),Z531⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2056,Z3639,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u117 117),Z2307,(R Z3935 u117 117),(R (R Z1074 u69 69) u117 117)⟩⟩,⟨⟨Z288,(R (R Z1473 u31 31) u61 61),(R u63 (R u55 Z2811 55) 63),(R Z4142 u115 115)⟩,⟨Z557,(R u98 Z1836 98),(R Z3229 u128 128),Z557⟩,⟨Z791,(R u98 Z2148 98),Z3741,Z791⟩,⟨(R u88 Z1215 88),Z2341,Z3964,(R u88 Z1215 88)⟩⟩,⟨⟨(R u88 Z398 88),Z1510,Z2965,(R u88 Z398 88)⟩,⟨Z628,(R u98 Z1937 98),Z3427,Z628⟩,⟨(R u82 Z906 82),(R Z2222 u111 111),Z3860,(R u82 Z906 82)⟩,⟨Z1267,Z2370,Z4000,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1388 u95 95),(R u55 Z2595 55),Z4058⟩,⟨Z497,(R u34 (R u1 Z1666 1) 34),Z3099,Z497⟩,⟨(R Z718 u80 80),(R u103 Z2041 103),Z3595,(R Z718 u80 80)⟩,⟨(R u88 (R u82 Z997 82) 88),Z2261,Z3917,(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨Z160,Z1430,Z2706,(R Z4119 u117 117)⟩,⟨Z542,(R u103 Z1790 103),(R (R Z3198 u61 61) u64 64),Z542⟩,⟨Z779,(R u57 Z2083 57),Z3651,Z779⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2322,Z3940,(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨Z305,Z1491,(R u63 (R u55 Z2824 55) 63),Z4150⟩,⟨Z565,(R u98 Z1840 98),Z3318,Z565⟩,⟨Z795,(R u98 Z2161 98),Z3759,Z795⟩,⟨(R u88 Z1222 88),Z2356,Z3974,(R u88 Z1222 88)⟩⟩,⟨⟨(R u65 Z434 65),Z1533,(R u57 Z2971 57),(R u65 Z434 65)⟩,⟨Z634,(R u98 Z1944 98),Z3462,Z634⟩,⟨(R u82 Z912 82),Z2229,Z3868,(R u82 Z912 82)⟩,⟨(R u18 Z1303 18),Z2377,(R Z4008 u117 117),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1393 u95 95),Z2647,Z4070⟩,⟨Z512,(R u98 Z1735 98),Z3112,Z512⟩,⟨Z722,(R u103 Z2045 103),Z3616,Z722⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2267,Z3922,(R u88 (R u82 Z1008 82) 88)⟩⟩,⟨⟨Z184,Z1438,Z2753,Z4129⟩,⟨Z546,(R u34 Z1810 34),Z3211,Z546⟩,⟨Z783,Z2097,Z3697,Z783⟩,⟨(R u88 Z1158 88),(R Z2326 u111 111),Z3951,(R u88 Z1158 88)⟩⟩,⟨⟨(R u103 Z335 103),(R Z1496 u95 95),(R u88 Z2898 88),(R Z4156 u115 115)⟩,⟨(R Z614 u80 80),Z1872,Z3328,(R Z614 u80 80)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2193 u47 47) u59 59),Z3764,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u88 Z1228 88),Z2361,Z3979,(R u88 Z1228 88)⟩⟩,⟨⟨(R u65 Z446 65),Z1538,Z3010,(R u65 Z446 65)⟩,⟨Z650,(R u103 Z1997 103),Z3488,Z650⟩,⟨Z926,Z2240,Z3879,Z926⟩,⟨(R u82 Z1323 82),(R (R Z2460 u47 47) u64 64),Z4027,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1400,Z2670,Z4075⟩,⟨Z524,(R u98 Z1740 98),(R Z3120 u128 128),Z524⟩,⟨(R (R Z748 u31 31) u47 47),Z2052,Z3632,(R (R Z748 u31 31) u47 47)⟩,⟨Z1032,(R (R Z2297 u47 47) u61 61),Z3930,Z1032⟩⟩,⟨⟨(R u1 Z206 1),Z1446,Z2794,Z4137⟩,⟨Z551,(R u98 Z1826 98),(R Z3224 u128 128),Z551⟩,⟨Z787,(R (R Z2116 u97 97) u121 121),Z3724,Z787⟩,⟨(R u88 Z1210 88),Z2331,Z3957,(R u88 Z1210 88)⟩⟩,⟨⟨(R u103 Z345 103),Z1501,(R u57 Z2922 57),(R Z4161 u117 117)⟩,⟨Z621,(R u34 Z1916 34),Z3339,Z621⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2217 u111 111),Z3833,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u57 Z1248 57),Z2365,Z3986,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z452 65),Z1546,(R u127 Z3051 127),(R u65 Z452 65)⟩,⟨Z657,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3505,Z657⟩,⟨Z951,Z2252,Z3897,Z951⟩,⟨(R u82 Z1331 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4035,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z4048⟩,⟨Z489,(R (R (R Z1631 u24 24) u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z489⟩,⟨Z694,(R Z2034 u39 39),Z3589,Z694⟩,⟨(R u18 Z972 18),Z2257,(R Z3912 u115 115),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1423,(R Z2697 u115 115),(R Z4093 u117 117)⟩,⟨Z533,(R u103 Z1777 103),(R u127 Z3166 127),Z533⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2063,Z3641,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1094 18),Z2310,Z3936,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1478,(R u63 (R u55 Z2815 55) 63),(R Z4143 u117 117)⟩,⟨Z558,(R u98 Z1837 98),(R u127 Z3253 127),Z558⟩,⟨Z792,(R u98 Z2154 98),Z3745,Z792⟩,⟨(R u88 Z1216 88),Z2343,Z3966,(R u88 Z1216 88)⟩⟩,⟨⟨(R Z401 u80 80),Z1513,(R u57 Z2966 57),(R Z401 u80 80)⟩,⟨Z630,(R u98 Z1938 98),Z3439,Z630⟩,⟨(R u82 Z907 82),Z2223,Z3861,(R u82 Z907 82)⟩,⟨Z1273,Z2371,(R Z4005 u115 115),Z1273⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R Z1389 u95 95),(R u55 Z2600 55),(R Z4059 u115 115)⟩,⟨Z498,(R u34 (R u1 Z1668 1) 34),Z3100,Z498⟩,⟨(R Z719 u80 80),(R u103 Z2042 103),Z3613,(R Z719 u80 80)⟩,⟨(R u82 Z998 82),Z2262,Z3918,(R u82 Z998 82)⟩⟩,⟨⟨(R Z164 u2 2),Z1432,(R u55 Z2712 55),Z4126⟩,⟨Z543,(R (R Z1796 u97 97) u115 115),(R (R Z3199 u61 61) u64 64),Z543⟩,⟨Z780,Z2086,Z3654,Z780⟩,⟨(R u82 Z1119 82),(R Z2323 u111 111),Z3942,(R u82 Z1119 82)⟩⟩,⟨⟨Z331,Z1493,Z2859,Z4152⟩,⟨Z591,(R u98 Z1841 98),Z3323,Z591⟩,⟨Z796,Z2166,Z3760,Z796⟩,⟨(R u88 Z1223 88),Z2357,(R Z3975 u115 115),(R u88 Z1223 88)⟩⟩,⟨⟨(R u65 Z437 65),Z1534,Z3003,(R u65 Z437 65)⟩,⟨Z645,(R u98 Z1948 98),Z3463,Z645⟩,⟨(R u82 Z914 82),Z2230,Z3873,(R u82 Z914 82)⟩,⟨(R u82 Z1316 82),Z2435,Z4014,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1394,Z2655,Z4072⟩,⟨Z518,(R u98 Z1736 98),Z3117,Z518⟩,⟨(R Z723 u80 80),(R u103 Z2046 103),Z3618,(R Z723 u80 80)⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2268,Z3923,(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨Z185,Z1440,Z2762,Z4134⟩,⟨Z547,(R u34 Z1811 34),Z3212,Z547⟩,⟨Z784,Z2103,Z3716,Z784⟩,⟨(R u88 Z1161 88),(R Z2328 u111 111),Z3952,(R u88 Z1161 88)⟩⟩,⟨⟨(R u103 Z336 103),(R Z1497 u95 95),(R u88 Z2901 88),(R Z4157 u115 115)⟩,⟨Z615,(R Z1875 u39 39),Z3331,Z615⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2195 u47 47) u59 59),Z3799,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u88 Z1229 88),Z2362,Z3980,(R u88 Z1229 88)⟩⟩,⟨⟨(R u65 Z447 65),Z1539,(R Z3015 u121 121),(R u65 Z447 65)⟩,⟨Z651,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3491,Z651⟩,⟨Z935,Z2242,Z3881,Z935⟩,⟨(R u82 Z1325 82),(R (R Z2482 u111 111) u128 128),(R Z4028 u115 115),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1401,Z2690,Z4077⟩,⟨Z525,(R u98 Z1742 98),(R Z3122 u128 128),Z525⟩,⟨(R (R Z749 u31 31) u47 47),Z2053,Z3633,(R (R Z749 u31 31) u47 47)⟩,⟨Z1046,(R (R Z2299 u47 47) u61 61),Z3931,Z1046⟩⟩,⟨⟨(R u1 Z207 1),Z1447,(R Z2802 u117 117),Z4139⟩,⟨Z554,(R u98 Z1827 98),(R Z3225 u128 128),Z554⟩,⟨Z788,(R u34 Z2125 34),Z3726,Z788⟩,⟨(R u88 Z1211 88),Z2332,Z3960,(R u88 Z1211 88)⟩⟩,⟨⟨(R u103 Z346 103),Z1502,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u103 Z346 103)⟩,⟨Z622,(R u34 Z1917 34),Z3341,Z622⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2218 u111 111),Z3835,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1256,Z2367,Z3988,Z1256⟩⟩,⟨⟨Z455,Z1548,(R u127 Z3063 127),Z455⟩,⟨Z660,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3521,Z660⟩,⟨Z960,Z2253,Z3899,Z960⟩,⟨(R u82 Z1332 82),(R (R Z2487 u80 80) u128 128),Z4039,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z4050⟩,⟨Z491,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z3094 u59 59) u64 64),Z491⟩,⟨Z704,(R u103 Z2039 103),Z3591,Z704⟩,⟨(R u18 Z974 18),Z2258,(R Z3913 u117 117),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1424,(R u55 Z2701 55),Z4117⟩,⟨Z539,(R u103 Z1779 103),(R (R Z3175 u117 117) u121 121),Z539⟩,⟨(R (R Z776 u95 95) u111 111),Z2064,Z3644,(R (R Z776 u95 95) u111 111)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2311,Z3938,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨Z300,Z1481,(R u63 (R u55 Z2817 55) 63),(R Z4144 u117 117)⟩,⟨Z561,(R u98 Z1838 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z561⟩,⟨Z793,(R u98 Z2158 98),Z3756,Z793⟩,⟨(R u88 Z1217 88),Z2345,Z3970,(R u88 Z1217 88)⟩⟩,⟨⟨Z406,Z1516,(R u57 Z2968 57),Z406⟩,⟨Z632,(R u98 Z1942 98),Z3456,Z632⟩,⟨(R u82 Z909 82),Z2224,Z3864,(R u82 Z909 82)⟩,⟨(R Z1285 u121 121),Z2374,(R Z4006 u115 115),(R Z1285 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1390 u95 95),(R u55 Z2601 55),(R Z4060 u117 117)⟩,⟨(R Z509 u66 66),(R u34 Z1719 34),Z3101,(R Z509 u66 66)⟩,⟨(R Z720 u80 80),(R u103 Z2043 103),Z3614,(R Z720 u80 80)⟩,⟨(R u82 Z1000 82),Z2265,Z3919,(R u82 Z1000 82)⟩⟩,⟨⟨Z172,Z1433,(R u55 Z2713 55),(R Z4127 u115 115)⟩,⟨Z544,Z1799,(R (R Z3200 u61 61) u64 64),Z544⟩,⟨Z781,Z2091,Z3670,Z781⟩,⟨Z1129,(R Z2324 u111 111),Z3945,Z1129⟩⟩,⟨⟨(R u103 Z333 103),(R Z1494 u95 95),(R u55 Z2865 55),(R (R Z4153 u115 115) u117 117)⟩,⟨(R Z612 u80 80),Z1850,Z3325,(R Z612 u80 80)⟩,⟨Z797,Z2170,Z3762,Z797⟩,⟨(R u88 Z1225 88),Z2358,(R Z3976 u117 117),(R u88 Z1225 88)⟩⟩,⟨⟨(R u65 Z441 65),Z1535,Z3004,(R u65 Z441 65)⟩,⟨Z647,(R u98 Z1949 98),Z3465,Z647⟩,⟨(R u82 (R Z916 u66 66) 82),Z2233,Z3874,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1319 82),(R (R Z2458 u47 47) u64 64),Z4016,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1395,Z2656,(R Z4073 u115 115)⟩,⟨Z519,(R u98 Z1737 98),(R Z3118 u128 128),Z519⟩,⟨Z724,(R u103 Z2047 103),Z3619,Z724⟩,⟨(R u82 Z1011 82),Z2269,Z3925,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1441,Z2776,(R Z4135 u115 115)⟩,⟨Z548,(R u34 Z1813 34),Z3220,Z548⟩,⟨Z785,(R (R Z2114 u97 97) u121 121),Z3718,Z785⟩,⟨Z1167,Z2329,(R Z3955 u115 115),Z1167⟩⟩,⟨⟨Z343,(R Z1499 u95 95),(R u88 Z2904 88),(R Z4158 u117 117)⟩,⟨(R Z616 u80 80),(R u103 Z1880 103),Z3333,(R Z616 u80 80)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2196 u47 47) u59 59),Z3816,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u88 Z1234 88),Z2363,Z3982,(R u88 Z1234 88)⟩⟩,⟨⟨(R u65 Z449 65),Z1541,(R Z3016 u121 121),(R u65 Z449 65)⟩,⟨Z654,(R (R u103 Z2007 103) u119 119),Z3496,Z654⟩,⟨Z940,Z2247,Z3895,Z940⟩,⟨(R u82 Z1328 82),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4029 u117 117),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1404,Z2691,Z4078⟩,⟨Z529,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3123 u128 128),Z529⟩,⟨(R (R Z772 u80 80) u111 111),Z2054,Z3635,(R (R Z772 u80 80) u111 111)⟩,⟨Z1051,(R (R Z2300 u47 47) u61 61),Z3933,Z1051⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1469 u31 31) u61 61),(R Z2804 u117 117),Z4140⟩,⟨Z555,(R u98 Z1828 98),(R Z3226 u128 128),Z555⟩,⟨Z789,(R u34 Z2134 34),Z3733,Z789⟩,⟨(R u88 Z1212 88),Z2333,Z3961,(R u88 Z1212 88)⟩⟩,⟨⟨Z383,Z1503,(R (R (R u57 Z2934 57) u59 59) u61 61),Z383⟩,⟨Z625,(R u98 Z1932 98),Z3352,Z625⟩,⟨(R u82 Z901 82),(R Z2219 u111 111),Z3854,(R u82 Z901 82)⟩,⟨Z1262,Z2368,Z3996,Z1262⟩⟩,⟨⟨Z459,Z1606,(R (R Z3068 u115 115) u121 121),Z459⟩,⟨Z663,Z2011,Z3559,Z663⟩,⟨(R Z966 u115 115),Z2254,Z3903,(R Z966 u115 115)⟩,⟨Z1341,(R u34 (R u18 Z2557 18) 34),Z4043,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1370,(R u98 (R u82 Z2587 82) 98),Z4055⟩,⟨Z492,(R u34 (R u1 Z1663 1) 34),(R (R Z3096 u59 59) u64 64),Z492⟩,⟨Z715,(R u103 Z2040 103),Z3593,Z715⟩,⟨(R u18 Z985 18),Z2259,Z3914,(R u18 Z985 18)⟩⟩,⟨⟨Z139,Z1429,(R u55 Z2704 55),(R Z4118 u115 115)⟩,⟨Z541,Z1781,Z3177,Z541⟩,⟨Z778,(R u57 Z2076 57),Z3649,Z778⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2320,Z3939,(R u88 (R u82 Z1113 82) 88)⟩⟩,⟨⟨Z302,Z1490,(R u63 (R u55 Z2821 55) 63),Z4146⟩,⟨Z563,(R u98 Z1839 98),Z3317,Z563⟩,⟨Z794,(R u98 Z2160 98),Z3758,Z794⟩,⟨(R u88 Z1218 88),Z2354,Z3972,(R u88 Z1218 88)⟩⟩,⟨⟨(R u1 Z417 1),Z1532,(R u57 Z2969 57),(R u1 Z417 1)⟩,⟨Z633,(R u98 Z1943 98),Z3460,Z633⟩,⟨(R u82 Z910 82),Z2228,Z3866,(R u82 Z910 82)⟩,⟨(R Z1286 u121 121),Z2375,(R Z4007 u117 117),(R Z1286 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1392 u95 95),(R u55 Z2606 55),Z4064⟩,⟨(R Z510 u66 66),(R u34 (R Z1729 u2 2) 34),Z3105,(R Z510 u66 66)⟩,⟨(R Z721 u80 80),(R u103 Z2044 103),Z3615,(R Z721 u80 80)⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2266,Z3921,(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨Z176,Z1436,(R u55 Z2716 55),(R Z4128 u117 117)⟩,⟨Z545,(R u34 Z1800 34),(R (R Z3201 u61 61) u64 64),Z545⟩,⟨Z782,Z2094,Z3691,Z782⟩,⟨(R u88 Z1156 88),(R Z2325 u111 111),Z3946,(R u88 Z1156 88)⟩⟩,⟨⟨Z334,(R Z1495 u95 95),Z2897,(R Z4154 u115 115)⟩,⟨(R Z613 u80 80),Z1852,Z3327,(R Z613 u80 80)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2191 u47 47) u59 59),Z3763,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u88 Z1226 88),Z2359,Z3977,(R u88 Z1226 88)⟩⟩,⟨⟨(R u65 Z443 65),Z1536,Z3007,(R u65 Z443 65)⟩,⟨Z648,(R u103 Z1991 103),Z3467,Z648⟩,⟨Z917,Z2235,Z3875,Z917⟩,⟨(R u82 Z1322 82),(R (R Z2459 u47 47) u64 64),Z4025,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1399,Z2667,(R Z4074 u117 117)⟩,⟨Z522,(R u98 Z1739 98),(R Z3119 u128 128),Z522⟩,⟨(R (R Z747 u31 31) u47 47),Z2051,Z3620,(R (R Z747 u31 31) u47 47)⟩,⟨Z1023,Z2276,Z3929,Z1023⟩⟩,⟨⟨(R Z191 u66 66),Z1442,Z2793,(R Z4136 u117 117)⟩,⟨Z550,Z1824,Z3222,Z550⟩,⟨Z786,(R (R Z2115 u97 97) u121 121),Z3719,Z786⟩,⟨(R (R Z1181 u95 95) u119 119),Z2330,(R Z3956 u117 117),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z344 103),Z1500,(R (R Z2906 u119 119) u128 128),(R Z4160 u117 117)⟩,⟨Z618,(R (R (R Z1903 u69 69) u97 97) u117 117),Z3337,Z618⟩,⟨(R u82 (R u65 Z862 65) 82),Z2205,Z3823,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1235,Z2364,Z3984,Z1235⟩⟩,⟨⟨(R u65 Z450 65),Z1545,(R u127 Z3050 127),(R u65 Z450 65)⟩,⟨Z656,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3498,Z656⟩,⟨Z948,Z2250,Z3896,Z948⟩,⟨(R u82 Z1329 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4030,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1412,(R Z2695 u115 115),Z4081⟩,⟨Z530,Z1746,(R u127 Z3153 127),Z530⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2055,Z3637,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z2302 u47 47) u61 61),(R Z3934 u115 115),(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨Z287,(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2808 55) 63),(R Z4141 u115 115)⟩,⟨Z556,(R u98 Z1829 98),(R Z3227 u128 128),Z556⟩,⟨Z790,(R u98 Z2145 98),Z3735,Z790⟩,⟨(R u88 Z1213 88),Z2339,Z3962,(R u88 Z1213 88)⟩⟩,⟨⟨Z386,Z1504,(R (R (R u57 Z2938 57) u59 59) u61 61),Z386⟩,⟨Z627,(R u98 Z1936 98),Z3417,Z627⟩,⟨(R u82 Z903 82),(R Z2221 u111 111),Z3858,(R u82 Z903 82)⟩,⟨Z1264,Z2369,Z3998,Z1264⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z1629 u31 31) u64 64),Z3071,(R Z484 u2 2)⟩,⟨(R Z668 u69 69),Z2026,Z3572,(R Z668 u69 69)⟩,⟨(R Z967 u115 115),Z2255,Z3909,(R Z967 u115 115)⟩,⟨Z1349,(R u34 (R u18 Z2560 18) 34),(R Z4044 u115 115),Z1349⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
