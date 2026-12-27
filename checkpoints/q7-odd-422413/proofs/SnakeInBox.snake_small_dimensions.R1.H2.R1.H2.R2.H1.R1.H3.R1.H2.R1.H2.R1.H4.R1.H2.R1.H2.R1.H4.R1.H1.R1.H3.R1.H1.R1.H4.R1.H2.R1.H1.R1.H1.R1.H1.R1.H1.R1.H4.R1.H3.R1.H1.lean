import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2569663 : Store4 := (node (node (node (node (node (lf 155659) (lf 696397) (lf 3350935) (lf 155659)) (node (lf 14161436819) (lf 133605092925651) (lf 3342701) (lf 14161436819)) (node (lf 100617059360903) (lf 122059885199514) (lf 136351925076026) (lf 100617059360903)) (node (lf 3557187605) (lf 1974511) (lf 3557187605) (lf 3557187605))) (node (node (lf 7305658333200028598407) (lf 14027399367) (lf 3522863) (lf 7305658333200028598407)) (node (lf 963853893275631750) (lf 16443482325) (lf 3244411) (lf 963853893275631750)) (node (lf 102816082649227) (lf 193520221225040) (lf 136355683172466) (lf 102816082649227)) (node (lf 35737953558553) (lf 1085497268139327664) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 1207006482650996746) (lf 5436448781) (lf 3260741) (lf 1207006482650996746)) (node (lf 102814874558611) (lf 8120901719) (lf 117657945423896) (lf 102814874558611)) (node (lf 26941189316623) (lf 1908841) (lf 26941189316623) (lf 26941189316623)) (node (lf 102816351084699) (lf 138554908754132) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 6493974569610265067656) (lf 7583965261) (lf 3375457) (lf 6493974569610265067656)) (node (lf 1318945) (lf 1117012018962530456) (lf 1884262) (lf 1318945)) (node (lf 16174686383) (lf 130857723248810) (lf 16174686383) (lf 16174686383)) (node (lf 139100906021021) (lf 2072701) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1204363) (lf 14228750536) (lf 3547567) (lf 1204363)) (node (lf 116558702747794) (lf 14430134419) (lf 3457393) (lf 116558702747794)) (node (lf 100067236438150) (lf 8389369933) (lf 131954281152576) (lf 100067236438150)) (node (lf 1396146674501828646) (lf 1958063) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 83572548509830) (lf 15638077641) (lf 3506487) (lf 83572548509830)) (node (lf 101715094462613) (lf 1540279456911474758) (lf 85771570872336) (lf 101715094462613)) (node (lf 1450155) (lf 1859683) (lf 1450155) (lf 1450155)) (node (lf 35737953542169) (lf 134156727894226) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 1171471) (lf 15906480331) (lf 3342667) (lf 1171471)) (node (lf 12550643867) (lf 5973385241) (lf 1277980) (lf 12550643867)) (node (lf 1071953480082866342) (lf 136904835915977) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 846779546229620890) (lf 1693419988130136120) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 7674638256168252850312) (lf 7583965201) (lf 3514795) (lf 7674638256168252850312)) (node (lf 2214797329) (lf 14967087307) (lf 2064508) (lf 2214797329)) (node (lf 16174817457) (lf 1941613) (lf 16174817457) (lf 16174817457)) (node (lf 16980091037) (lf 8389501021) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 11208302727) (lf 127008023060679) (lf 3391773) (lf 11208302727)) (node (lf 47832446984199) (lf 6241820755) (lf 3309941) (lf 47832446984199)) (node (lf 1400875) (lf 14832803997) (lf 131955757547606) (lf 1400875)) (node (lf 101717107957927) (lf 1657386792527724592) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 2885804043) (lf 15638012041) (lf 3408193) (lf 2885804043)) (node (lf 101715631349897) (lf 999917878962176198) (lf 102264245534736) (lf 101715631349897)) (node (lf 1548465) (lf 1612345848116297798) (lf 1548465) (lf 1548465)) (node (lf 136901614297241) (lf 2007157) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 96216999387275) (lf 14027432077) (lf 3490127) (lf 96216999387275)) (node (lf 85837127663781805736280084) (lf 136903762043093) (lf 126454307012636) (lf 85837127663781805736280084)) (node (lf 1450033) (lf 136355080093896) (lf 1450033) (lf 1450033)) (node (lf 68723839311931) (lf 136905574121688) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10134659219) (lf 131955422757064) (lf 3309923) (lf 10134659219)) (node (lf 106113677893785) (lf 14832722075) (lf 131953610063926) (lf 106113677893785)) (node (lf 11289920815357093109778) (lf 1974509) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1441187618913386528) (lf 139104597410012) (lf 1441187618913386528) (lf 1441187618913386528)))) (node (node (node (lf 13355835527) (lf 117661167575174) (lf 3309867) (lf 13355835527)) (node (lf 118207768879239) (lf 16443416787) (lf 3424633) (lf 118207768879239)) (node (lf 1433771) (lf 139103053717661) (lf 133056342933606) (lf 1433771)) (node (lf 101167352037526) (lf 1085498367919587536) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13624270987) (lf 1679563) (lf 3522881) (lf 13624270987)) (node (lf 7969822186296669536392) (lf 999917328870719638) (lf 85772107743256) (lf 7969822186296669536392)) (node (lf 1941693) (lf 1071984270166999238) (lf 1941693) (lf 1941693)) (node (lf 136351858475160) (lf 139104664576213) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 95667176464518) (lf 183623811121166) (lf 3473751) (lf 95667176464518)) (node (lf 6936696433977169445004) (lf 136903762043033) (lf 1490998) (lf 6936696433977169445004)) (node (lf 62125695688721) (lf 15906463915) (lf 62125695688721) (lf 62125695688721)) (node (lf 106115557187741) (lf 1024115) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 12013723795) (lf 1728595) (lf 3457383) (lf 12013723795)) (node (lf 105563922071696) (lf 122060556353738) (lf 117660227125306) (lf 105563922071696)) (node (lf 133603213598867) (lf 139104396091597) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115490054320) (lf 1958111) (lf 106115490054320) (lf 106115490054320))))) (node (node (node (node (lf 141838208024582) (lf 178126521466952) (lf 3449251) (lf 141838208024582)) (node (lf 10182981059645284720658) (lf 118211795902611) (lf 3285391) (lf 10182981059645284720658)) (node (lf 127005875364007) (lf 1810525) (lf 138550948364346) (lf 127005875364007)) (node (lf 7852171315) (lf 16175194343) (lf 7852171315) (lf 7852171315))) (node (node (lf 84122371432583) (lf 14564270279) (lf 3326259) (lf 84122371432583)) (node (lf 963870386017198226) (lf 16443416725) (lf 3416479) (lf 963870386017198226)) (node (lf 12550791339) (lf 193520221224992) (lf 138554706460786) (lf 12550791339)) (node (lf 66524816023607) (lf 1990771) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 10537246859) (lf 7315628109) (lf 3293509) (lf 10537246859)) (node (lf 10537361555) (lf 5973401625) (lf 126454038577176) (lf 10537361555)) (node (lf 1360113478899417126) (lf 66528037642343) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 103366643826858) (lf 138555110105300) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 7674566190327676371080) (lf 663625) (lf 3440993) (lf 7674566190327676371080)) (node (lf 2214830105) (lf 1117012018962432152) (lf 1966192) (lf 2214830105)) (node (lf 106114751783057) (lf 130857723052202) (lf 106114751783057) (lf 106114751783057)) (node (lf 12953559197) (lf 8389566573) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 9799024774) (lf 1630279) (lf 3244301) (lf 9799024774)) (node (lf 1237015) (lf 133605092909203) (lf 3482023) (lf 1237015)) (node (lf 126456052433063) (lf 6241755165) (lf 136352327729216) (lf 126456052433063)) (node (lf 1396146674501828630) (lf 16040911023) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 109960827576454) (lf 14027399305) (lf 3522871) (lf 109960827576454)) (node (lf 101715631349911) (lf 1540279456911474710) (lf 1179664) (lf 101715631349911)) (node (lf 1548459) (lf 23757471843) (lf 1548459) (lf 1548459)) (node (lf 66524816023577) (lf 134156727894194) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 3154255887) (lf 13758980237) (lf 3359055) (lf 3154255887)) (node (lf 12550627475) (lf 8120901705) (lf 102265050841116) (lf 12550627475)) (node (lf 1071953480082866318) (lf 136905372803273) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 102816283967642) (lf 1693419987324829752) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7674638256168252833928) (lf 7583965201) (lf 3539297) (lf 7674638256168252833928)) (node (lf 4362346521) (lf 14967087259) (lf 105564793733166) (lf 4362346521)) (node (lf 16174686353) (lf 200119438647372) (lf 16174686353) (lf 16174686353)) (node (lf 1581121) (lf 8389369917) (lf 1581121) (lf 1581121)))) (node (node (node (lf 13355786375) (lf 118210990497927) (lf 3178789) (lf 13355786375)) (node (lf 100615582834835) (lf 7852433491) (lf 3342709) (lf 100615582834835)) (node (lf 163831125205002) (lf 16980353229) (lf 136353804124246) (lf 163831125205002)) (node (lf 100617327796375) (lf 1657386792259289136) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 5033287691) (lf 8560262142083443769480) (lf 3440961) (lf 5033287691)) (node (lf 6789122479188201341064) (lf 8191327264458147414166) (lf 105562780467216) (lf 6789122479188201341064)) (node (lf 1450125) (lf 1612345848116297766) (lf 1450125) (lf 1450125)) (node (lf 136902151184537) (lf 13724936101522781667380) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 96216999387271) (lf 15906611405) (lf 3539279) (lf 96216999387271)) (node (lf 85837127663781805736280076) (lf 119311441764505) (lf 136349911810076) (lf 85837127663781805736280076)) (node (lf 35737416622121) (lf 136355549880520) (lf 35737416622121) (lf 35737416622121)) (node (lf 68723839311925) (lf 136905574121656) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 12013707411) (lf 114912656949392) (lf 3342691) (lf 12013707411)) (node (lf 106113677893777) (lf 14967005387) (lf 136351656640566) (lf 106113677893777)) (node (lf 102816619585683) (lf 16980484301) (lf 102816619585683) (lf 102816619585683)) (node (lf 1441187618644951072) (lf 139104597409980) (lf 1441187618644951072) (lf 1441187618644951072)))) (node (node (node (lf 11208417415) (lf 126457260597382) (lf 3359023) (lf 11208417415)) (node (lf 118209782161559) (lf 14832836821) (lf 3449251) (lf 118209782161559)) (node (lf 12550758539) (lf 139103053652125) (lf 136354877866086) (lf 12550758539)) (node (lf 100617260679318) (lf 1085498367919587504) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 11476885643) (lf 1663115) (lf 3547567) (lf 11476885643)) (node (lf 7969822190145161576584) (lf 1777753) (lf 1245208) (lf 7969822190145161576584)) (node (lf 1941645) (lf 1071984270166999206) (lf 1941645) (lf 1941645)) (node (lf 1531963) (lf 139104933028053) (lf 1531963) (lf 1531963))) (node (node (lf 95667109314694) (lf 183623408467982) (lf 3490135) (lf 95667109314694)) (node (lf 8117414157133615939732) (lf 136903762026649) (lf 1523770) (lf 8117414157133615939732)) (node (lf 62126769446929) (lf 16040878283) (lf 62126769446929) (lf 62126769446929)) (node (lf 139101174472891) (lf 1024059) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 14161207443) (lf 47834460741651) (lf 3506535) (lf 14161207443)) (node (lf 19596214312) (lf 122060556353690) (lf 126456320278586) (lf 19596214312)) (node (lf 102266796662930) (lf 16980517101) (lf 102266796662930) (lf 102266796662930)) (node (lf 106115490054304) (lf 1949918) (lf 106115490054304) (lf 106115490054304))))) (node (node (node (node (lf 1138823) (lf 1679561) (lf 3482023) (lf 1138823)) (node (lf 86321931657363) (lf 16309199059) (lf 3375473) (lf 86321931657363)) (node (lf 127005338427527) (lf 8389369941) (lf 117660629778496) (lf 127005338427527)) (node (lf 7852204085) (lf 16175194287) (lf 7852204085) (lf 7852204085))) (node (node (lf 110511187370119) (lf 15638012103) (lf 3359031) (lf 110511187370119)) (node (lf 1253401) (lf 1761367) (lf 3383707) (lf 1253401)) (node (lf 11745452171) (lf 193520221159456) (lf 138555109113976) (lf 11745452171)) (node (lf 66524279136297) (lf 134706483716307) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 10537279629) (lf 14027432139) (lf 3342661) (lf 10537279629)) (node (lf 102814874558603) (lf 66526426882073) (lf 131951596797976) (lf 102814874558603)) (node (lf 1360113478899417102) (lf 136905372803303) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 103366643826842) (lf 2039929) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 7674638247921714299016) (lf 925777) (lf 3473761) (lf 7674638247921714299016)) (node (lf 2214830097) (lf 1117012018828214424) (lf 1982578) (lf 2214830097)) (node (lf 132504104607919) (lf 129757540335786) (lf 132504104607919) (lf 132504104607919)) (node (lf 16980123837) (lf 8389566557) (lf 16980123837) (lf 16980123837)))) (node (node (node (lf 1543626759) (lf 5839069255) (lf 3277077) (lf 1543626759)) (node (lf 47832447000599) (lf 16309182611) (lf 3506545) (lf 47832447000599)) (node (lf 126455515504774) (lf 8389369885) (lf 138551351017536) (lf 126455515504774)) (node (lf 1396146674501730326) (lf 1657386792527921232) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 1006739467) (lf 15638143177) (lf 3350935) (lf 1006739467)) (node (lf 101715631349909) (lf 1540279456911376406) (lf 95667175669776) (lf 101715631349909)) (node (lf 1400973) (lf 16309346531) (lf 1400973) (lf 1400973)) (node (lf 106115288719513) (lf 134156727763122) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 3154239499) (lf 14832771277) (lf 3440975) (lf 3154239499)) (node (lf 12550627467) (lf 5973286937) (lf 105563585773596) (lf 12550627467)) (node (lf 1071953480082833550) (lf 136355549880550) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1548349) (lf 136905641238713) (lf 1548349) (lf 1548349))) (node (node (lf 3422724115) (lf 132505178579089) (lf 3162467) (lf 3422724115)) (node (lf 4362346513) (lf 14832787659) (lf 105565330604086) (lf 4362346513)) (node (lf 132504104607889) (lf 16980517101) (lf 132504104607889) (lf 132504104607889)) (node (lf 1441187618913452080) (lf 139104664395965) (lf 1441187618913452080) (lf 1441187618913452080)))) (node (node (node (lf 10134610055) (lf 127007083520135) (lf 3326245) (lf 10134610055)) (node (lf 118207768879251) (lf 7852433429) (lf 3252619) (lf 118207768879251)) (node (lf 12550791339) (lf 14832738461) (lf 138552827412566) (lf 12550791339)) (node (lf 101167352135846) (lf 132507191877809) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10403045515) (lf 1663051) (lf 3473729) (lf 10403045515)) (node (lf 7969714099905612644488) (lf 999917878962176150) (lf 136349106503696) (lf 7969714099905612644488)) (node (lf 1941681) (lf 1612345848116068390) (lf 1941681) (lf 1941681)) (node (lf 105565532897432) (lf 139104933028083) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 79174434898054) (lf 183623811153990) (lf 3342675) (lf 79174434898054)) (node (lf 121506840682651) (lf 136903762043081) (lf 138548935098396) (lf 121506840682651)) (node (lf 35737416622097) (lf 16040960203) (lf 35737416622097) (lf 35737416622097)) (node (lf 68723839311901) (lf 136905573990584) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 14161191059) (lf 131955422757008) (lf 3359079) (lf 14161191059)) (node (lf 106113677861009) (lf 14966939803) (lf 138550679928886) (lf 106113677861009)) (node (lf 133603213631667) (lf 2072813) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115557105825) (lf 139104597278908) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 13355901063) (lf 126458200121478) (lf 3440943) (lf 13355901063)) (node (lf 118209782145171) (lf 16443449557) (lf 3506553) (lf 118209782145171)) (node (lf 1532075) (lf 1135028616360984732) (lf 138553901154406) (lf 1532075)) (node (lf 1515577) (lf 1085498367919390896) (lf 1515577) (lf 1515577))) (node (node (lf 13624369291) (lf 6241755211) (lf 3178821) (lf 13624369291)) (node (lf 7969822190145161560200) (lf 5973401685) (lf 100065759117336) (lf 7969822190145161560200)) (node (lf 1062952877965000844) (lf 1071984270166769830) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 103916399648939) (lf 138555110105330) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1187857) (lf 1712209) (lf 3539287) (lf 1187857)) (node (lf 8117414155484147122316) (lf 136903761928345) (lf 1572928) (lf 8117414155484147122316)) (node (lf 12953460911) (lf 15235375275) (lf 12953460911) (lf 12953460911)) (node (lf 12685107357) (lf 942139) (lf 12685107357) (lf 12685107357))) (node (node (lf 12013756563) (lf 1522279351851835410) (lf 3539303) (lf 12013756563)) (node (lf 1368103) (lf 122060556288154) (lf 131953878499386) (lf 1368103)) (node (lf 133053122240658) (lf 16175177933) (lf 133053122240658) (lf 133053122240658)) (node (lf 106115489988768) (lf 3293443) (lf 106115489988768) (lf 106115489988768))))) (node (node (node (node (lf 1204359) (lf 1745097) (lf 3514795) (lf 1204359)) (node (lf 117108525703317) (lf 16309215443) (lf 3441009) (lf 117108525703317)) (node (lf 127005875298439) (lf 6241820701) (lf 126456722931776) (lf 127005875298439)) (node (lf 1499191) (lf 1958119) (lf 1499191) (lf 1499191))) (node (node (lf 110511187435657) (lf 14564335817) (lf 3473719) (lf 110511187435657)) (node (lf 84628054252200188107210772) (lf 48934106488855) (lf 83572547584016) (lf 84628054252200188107210772)) (node (lf 12550758539) (lf 193519952724000) (lf 12550758539) (lf 12550758539)) (node (lf 66524279136281) (lf 134706483716275) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 13758603405) (lf 14832738507) (lf 3162443) (lf 13758603405)) (node (lf 10537361547) (lf 8120901717) (lf 136349643374616) (lf 10537361547)) (node (lf 1360113478899384334) (lf 132506789404873) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 103366643761306) (lf 1693419988130267224) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 7674638256168252850316) (lf 663569) (lf 3490145) (lf 7674638256168252850316)) (node (lf 4362346525) (lf 14967087315) (lf 2031736) (lf 4362346525)) (node (lf 12953460881) (lf 130857051963562) (lf 12953460881) (lf 12953460881)) (node (lf 139101174472861) (lf 8389566525) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 9597689991) (lf 6912925767) (lf 3522841) (lf 9597689991)) (node (lf 47832446984211) (lf 1089988771796639890) (lf 3539313) (lf 47832446984211)) (node (lf 126456052375686) (lf 16980353237) (lf 126458199326806) (lf 126456052375686)) (node (lf 1396146124410372118) (lf 1657386792527921200) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 5033271307) (lf 14564270217) (lf 3375425) (lf 5033271307)) (node (lf 119309428007061) (lf 1540278906820018198) (lf 100065222246416) (lf 119309428007061)) (node (lf 1941675) (lf 16242229475) (lf 1941675) (lf 1941675)) (node (lf 136902151184567) (lf 133605831098546) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 3154239495) (lf 15906513101) (lf 3457359) (lf 3154239495)) (node (lf 837755303000948874) (lf 8120901657) (lf 117658213859356) (lf 837755303000948874)) (node (lf 1071952929991475342) (lf 131957033582792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 35738222026781) (lf 136905641107641) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 5570224147) (lf 132505178546321) (lf 3228003) (lf 5570224147)) (node (lf 88521223381137) (lf 14832787611) (lf 126456051843126) (lf 88521223381137)) (node (lf 1466419) (lf 16175177933) (lf 1466419) (lf 1466419)) (node (lf 1441187618913452064) (lf 139104127525053) (lf 1441187618913452064) (lf 1441187618913452064)))) (node (node (node (lf 11208351879) (lf 127008023044231) (lf 3162411) (lf 11208351879)) (node (lf 100615582834823) (lf 14564368595) (lf 3375481) (lf 100615582834823)) (node (lf 11745452171) (lf 16980353181) (lf 131956831289446) (lf 11745452171)) (node (lf 101167352135830) (lf 132507057856689) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 11476787339) (lf 181424519471114) (lf 3506497) (lf 11476787339)) (node (lf 7969822190145161576596) (lf 999917878962077846) (lf 138548129792016) (lf 7969822190145161576596)) (node (lf 1548429) (lf 1612345298024710182) (lf 1548429) (lf 1548429)) (node (lf 136352328261814) (lf 136905641320661) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 95667176464522) (lf 183623811153934) (lf 3359063) (lf 95667176464522)) (node (lf 121508719763613) (lf 119311441666201) (lf 1425454) (lf 121508719763613)) (node (lf 62126769446959) (lf 16040960171) (lf 62126769446959) (lf 62126769446959)) (node (lf 12953559227) (lf 136904768684216) (lf 12953559227) (lf 12953559227))) (node (node (lf 10403111059) (lf 131955422724240) (lf 3424615) (lf 10403111059)) (node (lf 88521156264080) (lf 14161633435) (lf 105565599039546) (lf 88521156264080)) (node (lf 133602945163411) (lf 1941709) (lf 133602945163411) (lf 133602945163411)) (node (lf 106115288670369) (lf 139104060407996) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 13356032135) (lf 1646665) (lf 3506479) (lf 13356032135)) (node (lf 819738705199775878) (lf 14564368533) (lf 3187075) (lf 819738705199775878)) (node (lf 1400971) (lf 1827031) (lf 138554572243056) (lf 1400971)) (node (lf 66524279136309) (lf 1085498367650955440) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 13624500363) (lf 7315497035) (lf 3227973) (lf 13624500363)) (node (lf 1269787) (lf 5973401673) (lf 105563317338136) (lf 1269787)) (node (lf 1433647) (lf 1071983720075411622) (lf 1433647) (lf 1433647)) (node (lf 103916399648923) (lf 136355885498580) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 88520417992841) (lf 663629) (lf 3318163) (lf 88520417992841)) (node (lf 8117414157133615890572) (lf 977398781112287384) (lf 1753174) (lf 8117414157133615890572)) (node (lf 11879702673) (lf 130857723248842) (lf 11879702673) (lf 11879702673)) (node (lf 16980091067) (lf 207816020082746) (lf 16980091067) (lf 16980091067))) (node (node (lf 14161240211) (lf 14430150867) (lf 3244397) (lf 14161240211)) (node (lf 56628540203047) (lf 120960373571738) (lf 133053390143546) (lf 56628540203047)) (node (lf 133053390676114) (lf 16980484301) (lf 133053390676114) (lf 133053390676114)) (node (lf 106115221553312) (lf 3326211) (lf 106115221553312) (lf 106115221553312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa293c2870561 0x12ca0adc15902b6 0x56e0ad84ad02ae 0x822256c26504a9) (w 0x129423a44eb844e 0x10e2295c42f0a53 0x126c24c44398812 0x121a297c4330a5b)) (q (w 0xce2298c4990936 0xb5c1044533865a 0x106e252841a8a6b 0x126624c849b08c5) (w 0x14e61e48537864e 0x118229dc343078d 0x14a424b453d894a 0x138c13584aa8a7f))) (q (q (w 0x11e620284788a83 0x12122a1c24509d5 0x12641e44545894a 0x10fc24a847e8a8f) (w 0x121223fc20306d6 0x5d40e145498836 0x15360ab81f28a97 0x153e26b812309b5)) (q (w 0x2a2a8c099056d 0x151423a455382f2 0x52c01c83628aab 0x4ac09783f28aaf) (w 0x156e1b683988ab3 0x10dc2aec46908cd 0x113a2b0c3250abf 0x11a4228444f8916)))) (q (q (q (w 0x2a245c41f08a3 0x7fa2b1c0c3018e 0x7f22b2c1fb0262 0x159e0f283f7026a) (w 0x7c229ac2d30a69 0x129421245698abe 0x15ae29783c8884b 0x6342b6c425085d)) (q (w 0x101e20384288adf 0x108222bc4a508ad 0x45c0a544098812 0x10860ae81fc822f) (w 0xc4c104457183ca 0x15d622b84608ae7 0x10522bbc43d0405 0xf52200c0fb0802))) (q (q (w 0x3340e34415876a 0x7e409481c28af3 0xec0e1457b83ae 0x484005457d838a) (w 0x160614482b48aff 0x112a2c1c32d06c1 0x161623084a5894a 0xaec156458784b2)) (q (w 0x162e23b83348b13 0x162a2c6c3b507a1 0xde41ce44038806 0x7940b481fc86f3) (w 0x13940ba84da8b17 0x163e27483d907b6 0x7460e881cf09a9 0x134627d81cf09a1))))) (q (q (q (q (w 0xad226ac3430669 0xd42141c2d30506 0x16461ce839b0452 0x164e0498173032d) (w 0xd8a2cac4050911 0xe3a2cbc12b0272 0x9fc15945498a92 0xace1ce84e284ff)) (q (w 0x16660d081a3098d 0xcda2cdc1a70791 0xe41b3459d81fe 0x68c0f94037806e) (w 0x16861b683608b3f 0x112e1c985450895 0x101624484050869 0x1372244c36d07e1))) (q (q (w 0xc3c2b945458346 0x62a2d1c2f90ae7 0x71a2b6c1ef0ada 0xec41fa42ef85de) (w 0x32c17d45a58606 0x4ac098814a8b4f 0xa3e14c828e8b53 0x16ae0e6836907ed)) (q (w 0x6222d6c3470731 0xa841fb45af81fe 0x111e24f84468b63 0xc022d9c1a70a15) (w 0x126c23b45b5850e 0x126e2a4814688ef 0xe622a4c29b0411 0xb141e4435186a2)))) (q (q (q (w 0x16e61a083d68b6f 0xc022ddc34f07a1 0x4340cd45bd8476 0xfb61f683c28b7f) (w 0x10e02181e301b1 0x66a2e0c1b903f5 0x5d40e545c382ea 0x171e0eb81c68b8b)) (q (w 0xc9a2b4c5690645 0x11a424645c984d6 0x173614382b48b97 0xc8a2a8c5350aa1) (w 0xe1c2c145cf8586 0xfd409c83f08b07 0xc0412382fa8ba3 0x8a4110833c848f))) (q (q (w 0x17560ea81ee8ba7 0xc9a2b5c56b03dd 0x7ea2ebc2ad0aea 0x14dc1e545d981e2) (w 0x119a29bc343059e 0x8ec1b344678b96 0x62c203845a8b97 0x176e132838c880f)) (q (w 0xc9a2eec1270b89 0x7642ec45df84c6 0x178e2cb81c28bc3 0x175a222c4450405) (w 0xcc22f2c08d01d6 0xd0c132838d0aaa 0x116e234845a8aab 0x1752234c21b0561)))))) (q (q (q (q (q (w 0x10aa2f3c46b0872 0x7415a442b8876 0x119c19045e98562 0x17a423445eb871a) (w 0x17b6132839088d3 0x6540cb801b0219 0x11b424f843c8bdf 0xa14104443d8406)) (q (w 0x10fe21f820288db 0xce419d801f0431 0x17ce1a983388be3 0xd8a2fac3b507e1) (w 0x17e608885f7846a 0xc822fdc5730be9 0x80a2bac2ad0aea 0x8e417c44438886))) (q (q (w 0x17fe1e183a88bfb 0xfea300c499078d 0x161c19346038702 0xd461c083508b0f) (w 0xc8a302c30f07e1 0x14bc0f745e78bce 0x14f423a46078796 0x14f612682f888eb)) (q (w 0x2a304c20f0959 0x8e4104460b80f2 0x183e1a283988c1b 0x18460cb801b0329) (w 0x16d2039c0730111 0xa841f645b5863e 0xa0e04a828287db 0xa2f2c2c30bc9)))) (q (q (q (w 0xffc00143fd87fa 0x3ee20980fa8007 0xf7a101c4410405 0x128c20843df8942) (w 0x103e21d840e87ff 0x11ba208c49f082d 0x125421f4413892a 0x80e2418202882f)) (q (w 0x110a1fec45f07f9 0x10b4211443b88be 0xe21680028847 0x16fa216c10702f5) (w 0x71203dc00700f6 0x11060e5843f8256 0x110e1d58299075d 0xeb222fc1e303f9))) (q (q (w 0xc239446f8786 0x7cc29783ca88e7 0xe640a883410907 0x76c1fb4495873a) (w 0x5d421f85c4893f 0x12860978366887f 0x2a155c08d0555 0xf400544a3802e)) (q (w 0x17a417c82fb00ee 0x264005452f856a 0x185622882548c27 0x185e0b481d703f9) (w 0xfc230cc3bb0ba1 0xdc41cd461b8776 0x1ee040807a8c3b 0x15a230fc0190571))))) (q (q (q (q (w 0xc6c104462181ce 0x10e422943198632 0x3ac0f7445383de 0xd1e1a383388c47) (w 0x189611282210731 0x189e1ce82290735 0xd7a299c3870a65 0x18ae1c38629865a)) (q (w 0xf1c1e581850765 0xcc0068002830b 0x11541e3c25904aa 0xaa4156806f04fa) (w 0xdbc11c835e80df 0x11560b681fe84fb 0x96412a8033046d 0x92e12580628c5b))) (q (q (w 0x11fa2adc3810ab5 0x90e1a1838d0486 0x14ba23fc12b06c1 0xc8a297c31f050e) (w 0x18c60f7862f8abe 0x16d2319c31f07f5 0x3342de4635818e 0x18de1c383fa8b7b)) (q (w 0x112231cc23b05f9 0x18a21e3c62d078e 0x18f6196863b8942 0x89419d463f870e) (w 0x77c1fb4641867e 0x19160ed81c68c87 0xc82323c1df0389 0x4bc0e345478a8e)))) (q (q (q (w 0x18860e786208c93 0x156a325c6250561 0x180a326c227045a 0x1934325464f863e) (w 0x71a325c38106da 0xd9a062c127018a 0x4740e3464d823a 0x652329c1d70ca3)) (q (w 0x1c4044465582ea 0xc92038c0bb017a 0xc4410440bd861a 0x12841af4311862a) (w 0x18b4223857686bf 0x42211ec23d088f 0xce619d8339003e 0x822250c17f0335))) (q (q (w 0xb4410445778696 0xaf419042d185aa 0xb6c104462d860a 0x6cc0ff465785ba) (w 0xa6c12684ea8cb3 0xdd42cb83f689d7 0x19760d983d68cb7 0x190a32fc0c305f5)) (q (w 0x1f40be464386ea 0x198e0e18661838e 0xcba332c11d06c9 0xc2244667870e) (w 0x11260b9819a8007 0x19a61ba81e907ed 0x70a335c3410ab5 0xeba336c175023a))))))) (q (q (q (q (q (q (w 0x5ac1d0466f851a 0x94c12482f88ce3 0x19d618985f48ce7 0xa1c18f867305a1) (w 0x19de1ba85f48ce7 0x19ce16886730ce9 0x8da21ec43d0655 0x34100827b0006)) (q (w 0x96403782a90066 0x11842528457095a 0xe13283210aea 0xfca006c04500c1) (w 0x75c0fc403386f6 0x15d60ba85ee846f 0xe7233ac37507e5 0xaaa33cc37102d6))) (q (q (w 0x186410442ab8586 0x15cc30d82088c33 0x19ee23383908c37 0x7ea33ec4990645) (w 0x59c0fe467f835e 0x177606685dc8d03 0x1a0e145809d0569 0x1242342c2850751)) (q (w 0x119c19344918876 0xb041934687871a 0x197e146865e8d13 0xe4a300c601064d) (w 0x9ac2e4868b88ce 0xfc427583d08d1b 0x1a4614e83c08d1f 0x1726135867b0b91)))) (q (q (q (w 0x17ca33dc68b064d 0xc342f345f3865a 0x75418685688bcf 0x1a560d584f28d27) (w 0xd9a34bc03b0015 0x6ac3184699865a 0x9b41bc469b859e 0x1a7606481c686f3)) (q (w 0xa5e14e82970751 0xa5a34fc123038d 0x4a40a746a1865a 0xc0c19146a3829a) (w 0x1a9e2c282568d4b 0xb86170820705c5 0x117a0c2c4910309 0x5e40e242e382ce))) (q (q (w 0x55c1a184828923 0xf2c29f83348907 0x14ee296853a8a7f 0xc842f5846307c6) (w 0x1f40e143e38686 0x8fc1c64463838e 0x11ec228826104aa 0x132211fc529090a)) (q (w 0x15cc17d426181ca 0x17ae0b08590871b 0xbea354c24504e5 0x7ca355c2090536) (w 0x5ec1d7456f8ade 0xad4111821a8d5b 0xa1c1d7421b8572 0x1ab614386ac8d5f))))) (q (q (q (q (w 0x15ba355c2470d55 0x42419f456f8342 0x1ace08684a08d63 0xcfa07dc41101f5) (w 0x1aaa208c0170032 0x1aae15c82b50422 0xd9235ac211056d 0xfc41f982ed037a)) (q (w 0xbbe1f782ee85db 0x1ade1b383f905f9 0xd561aa82f307f5 0xbbc1fa81bf0d6d) (w 0xfec17383f4837f 0xd540df8357037a 0xea4040817b05da 0xd9a0dec3b50756))) (q (q (w 0x12aa0dfc3610492 0x83c12c42498096 0xbb6134839285cf 0x1a1a177c22d069d) (w 0x1a9c193435784ca 0xddc332468784ca 0x2040bd82090472 0x12405180208ccb)) (q (w 0xaa422c844f04b6 0x28e26f82bb041e 0x130c04684070555 0x28c155c50f09de) (w 0xfec00583890216 0x5bc11a82f30476 0x28e040819d04f2 0x111a203c5af09ad)))) (q (q (q (w 0x994001862d0612 0x118420384f109ea 0x116422b842b089e 0xaec10782a908ba) (w 0x19341c482ab09be 0x88c16e822f0146 0xe8c1438665043e 0xa5c13c816f037a)) (q (w 0xbbc1e9817b033a 0x28e1d583a90102 0x18dc1c382f30c79 0x28e051821f8752) (w 0xe04179864d02f5 0xea404080a30c06 0xdc41b040a38756 0xd541d444078702))) (q (q (w 0x5ec08e836706c2 0xd561d583a90102 0x71a223c2870751 0x4ec09b836505ee) (w 0x56c2254459823a 0x138c270860904ca 0x56e00a806509be 0x138426e84530c11)) (q (w 0x2d407084df09c6 0x774098807302b6 0x71c00581b5039a 0x8d417b823b0ca6) (w 0x5ec08e8341033a 0x1754264415b8102 0x123c21c84e909ba 0x132217bc4e30bb6)))))) (q (q (q (q (q (w 0x114e26e844b81ce 0x83c26f42f785ee 0x176c24284a504b2 0x6cc15584e304ca) (w 0x922155c19d05ee 0x135c155804900ca 0x4e409a81c70192 0x11640ad836506d2)) (q (w 0x81c1188229088e 0xd541c483870b76 0x5ec1a0811d080e 0x6f405183d507a2) (w 0xea4040827902de 0x4e40e340a38756 0x1132155c36102b7 0xbde10786090806))) (q (q (w 0x52c0a480350945 0xd560e38463006b 0x32c01a4403822a 0x113618f84de888f) (w 0x11661f982a1077d 0x25c0cd44a387ee 0x110c1e1419b8202 0x19f41e444c38756)) (q (w 0x16be320821889df 0x14122ddc32d067d 0x190a282c507041e 0x11660ef837508b2) (w 0x198a199c5290665 0x16c41df460983be 0x16c601280b4877f 0x17aa316c12f07ed)))) (q (q (q (w 0x17ae1bd8385870a 0x46431ec37506c1 0xefc1de464d8712 0xefe145821a877b) (w 0xcf2332c267064d 0xed41f9433d870e 0xad42f4809e8cfb 0x1ade2b983f68d4f)) (q (w 0x1ae61ed811d09b5 0x4d435dc3890805 0x46420346bd8272 0x9d410282768d7f) (w 0x9de132832484eb 0x7e2360c1e10d39 0x16ac1c846c383b6 0x119421c859503e2))) (q (q (w 0x16b2232c32708d6 0xe0c1cd45ab8706 0xe043134345868a 0x12942fb82568b5b) (w 0x135c124832508c2 0x16b40b08129072a 0xc0c18b84c901ca 0x12ac12e837b07ee)) (q (w 0x4c42d6439584de 0x3da1cac37b072a 0xe0432d45f7862e 0xe5413986a9049a) (w 0xe3401e80ce849b 0x12ec18f828305f2 0x180416082cf09be 0xec4273839b0682))))) (q (q (q (q (w 0xe0418783f10532 0x9b410480e70c36 0x79426484dd049a 0x1adc0ef81e90262) (w 0xf61bd825d072a 0x15ca067c3dd09c9 0x9bc104424d84de 0x8b411185328507)) (q (w 0x86418f86aa8533 0x46419c82250433 0x2040bb807d00f2 0xc3e1968387000e) (w 0xea41dc858f02f5 0x85411c8209050a 0xfc196830f0016 0xa34005430f823a))) (q (q (w 0xebc221860d042a 0xc3e196803f061e 0xe36146823b0015 0x17fa1cac48b028d) (w 0x81c10a838d06ea 0xcb41c3830f06c2 0x1f403c82188737 0x101c1a94219800e)) (q (w 0x86400582170be2 0x824221823b050a 0xe1c18781bf0736 0x18aa10cc63f065a) (w 0xf6c2744285825e 0x8541c6863a861f 0x6fa1c6c32d070e 0xa16104860d050a)))) (q (q (q (w 0xedc1968387071a 0xe1c142438d8432 0xa161968219076e 0x154c1cdc3db09b5) (w 0xe341d78285042a 0x87a10ac4e9065a 0x160a10ac215065a 0x87e1da83750ab2)) (q (w 0x85408f83870b95 0x8561968219043e 0x20410cc42d0015 0xf0c1a4860c843f) (w 0x47c10f83ab0886 0xf8408e812f0c52 0x14cc1968387067e 0x5dc358421f842a))) (q (q (w 0x86619f8219000e 0x19ba142c30307ed 0x47408f81190432 0xe3610a832d070e) (w 0xbb201ec03d0739 0x5640a1841b090a 0x2c20880650956 0xd4c1c682290462)) (q (w 0x13a41da803d09c6 0x8641d583af043e 0x4b408c811d09ae 0x44408f812f0252) (w 0xe1c19f80fd0682 0x47e10a8533065a 0x87e1c3832d0c7a 0xbb608186bd02f5)))))))) (q (q (q (q (q (q (q (w 0x12ac12481590935 0xd0410c803700ca 0x85419f80fd0a66 0xcb408f836106d2) (w 0x3ea01bc4d7070e 0xc4089819f034a 0x10ac0a181470312 0x5641c7848f0812)) (q (w 0x1ac420880650956 0xdc0dd817509b2 0xeac0b782ed09ae 0x81c11482310786) (w 0x3f41a084e706a6 0xda410a8533067e 0x87c09d813509c6 0xe1c196811f06c2))) (q (q (w 0x8241db8684806f 0x85429980370692 0xcb41c3811f037e 0xde196811f080e) (w 0x3ee196811f080d 0xe1c10383b70be5 0x17fc1a482088433 0x2041d483750432)) (q (w 0x6fc1b082150a66 0xdc1968387023e 0xdd41e1403781f6 0xeac22182090692) (w 0x47c1b081bf006e 0xe1c19682150a66 0x3ee18784da806f 0x131a08fc22906a5)))) (q (q (q (w 0x130210ac2c10586 0xb3c25d4219859e 0x85410c8512843f 0x8661188064842b) (w 0xac6158822508d1 0xbb60ae81e503f1 0x6640ca807902fd 0x6561c483fa82ff)) (q (w 0x12ac264826b0179 0x2f607080f501e2 0x95a1c6c1250aad 0x92413381450bf2) (w 0x13920a2c4d70956 0x3b4255438f806e 0x10b6132832687e3 0x9f2221c31f0a4d))) (q (q (w 0xe0c307427d8702 0xfc61f884dc88d3 0xe321dcc3b90c09 0x39c349438d8712) (w 0x15c00280588917 0x166075869a80af 0x83c133804b04b1 0x126e00a861e891f)) (q (w 0x12da260c1b903f1 0x99c25444c784ce 0x14ce10783348a4f 0x6622abc3db0a29) (w 0xec01a45f1802a 0xcec3208352806b 0x14741a185248677 0x17ce094858286a7))))) (q (q (q (q (w 0xd041a183d309cd 0xcfe2d7833e8bf3 0x27a01ec37b0079 0x35407b45af80ee) (w 0x18361bd83f68c0b 0xef61bd83bd0065 0x8da307c12f0385 0x76434e461f82ba)) (q (w 0x18ee14385e88c53 0xaba31fc0c905f9 0x3340e542af88b6 0x19060ee81c68397) (w 0xd920a7c053029d 0x65a32dc3630cce 0x19560ba86550036 0xae2333c2f506c5))) (q (q (w 0x88c2a4466f863e 0x1162342c2b50572 0x1a4e0eb811d0a96 0x1322111c22305c9) (w 0x25c05c42e5862e 0x17c600b85f08d37 0x1a76114822707ad 0xd821e0c1750781)) (q (w 0x56425546ab826a 0x1b161ec84e48d63 0x137a037c20f00dd 0xcd4105820f0886) (w 0xe3a363c3d70682 0xfc2da46c987b2 0x25c07b403b8076 0x5a40fc403f8332)))) (q (q (q (w 0xf4a366c1e50d97 0x9b410446cf876a 0xce61c183388da3 0xfca2d0c3810b41) (w 0x9342fb46d383b6 0xfcc1e683a103fa 0x7940b486cd0366 0xdec0f283f706f6)) (q (w 0x39407184a6849b 0x91c34282fa81cb 0x110a123c31f050e 0x110a112c225045a) (w 0x18f2110c221044e 0x55c0f843cd823a 0x129e04a86128887 0x7f2211c4230925))) (q (q (w 0x6440a4449382c6 0x5b41ce45f78386 0x10ea31ec38106da 0x6ac311443b860a) (w 0x74e0e984008c47 0x2a121c2430649 0xc40894685819a 0xc2418284448063)) (q (w 0x50c01881468227 0xc1616585de8063 0x100221dc3090875 0xc920cfc1a5033e) (w 0x10d42ca839107d2 0x15e20d2c4370aba 0xa342d343e9824e 0x133e18684ce8af3)))))) (q (q (q (q (q (w 0x169e0ae80f108bd 0xe4419283690509 0x10d421b85950aba 0x4ce09980d8850b) (w 0xe4618b813507ed 0x372087c017021d 0xed41fa45df8276 0x1b5e13285368dab)) (q (w 0xce236cc3750cf9 0xce619685f3072e 0xb7432b83730bf5 0x17ce19681bc872f) (w 0x174e1c185d30b55 0xe7431383b90da1 0x1642368c36d0702 0x5ea36dc36d0702))) (q (q (w 0xc5c33440818102 0xdb41c0839c8cd3 0x4a409a83628dbb 0xe7c1be85768dbf) (w 0x9b4141437d873a 0xfda141c37d04db 0x189c35b437d862e 0x1b86049800a8aef)) (q (w 0xbbe20a82ef0d9d 0x1b3c36a822d0631 0xaec2dc4319882a 0x1b8e18184888b73) (w 0x1ada372c12b0779 0x822373c6270256 0xc0c13b46e98772 0xd2416e83d68dd7)))) (q (q (q (w 0xda42fd46ed8362 0x68c0f7435786ae 0x1bbe1f2856a8bf7 0x1a7a378c1230c81) (w 0x1bce0d181ef039a 0x1bc607c80c90de1 0x19922cfc1550b3d 0x1372332c4370aba)) (q (w 0x13642cfc6650b3e 0xb04273466589ce 0x1bc426b86650deb 0x1b24270466581c2) (w 0xc9c23084a505ce 0x4042bf46f184ce 0x92426b814d0296 0x13a42c986f10092))) (q (q (w 0x3240948640829b 0x3e433286f5029a 0x3720a6c4ab01c2 0x3240ee8641025a) (w 0x99c19240dd81f2 0x53405680dc825b 0x376065800a815b 0x136426481a30bcd)) (q (w 0x137427384e90582 0x53605680ef01c2 0x1442bfc15f0295 0x8ec2cb46418242) (w 0xaaa332c127038e 0x664083811d065e 0x10fc332800b012e 0xcbc1b346f18b26))))) (q (q (q (q (w 0x65c0cc81c1020e 0xbd40058655012e 0x1bc62c986f1019a 0x532290c3d90a41) (w 0x179c264414d8de2 0x13a426e82c1033a 0x3bc0a684e70deb 0x1a12056c0e1015a)) (q (w 0x5362c98197012e 0x19420d2c1a503e1 0x1ca37bc0c903ba 0xede1ea80b9076e) (w 0x165a37cc37706c5 0x83c2ce46fb85ea 0xc1b784e28dfb 0xe9c1ea82bb0cae))) (q (q (w 0xe8c0e0836706c6 0x70408e85e28383 0xc3436484e1041e 0xbd436284e90992) (w 0xa9c12d436f89d2 0xbc04181810ada 0x10340208001005a 0x90420b82030816)) (q (w 0x157406880d3064a 0x10c421b84a507fe 0x175415f82bd085e 0x7541b7819d0bce) (w 0x13a4264830d09b2 0x38405f80f900ba 0x637b80ad014a 0xaaa016c13906c1)))) (q (q (q (w 0x48c0a7402f823a 0xe9c32b83d48083 0x4e42cb83610472 0x1ae402ec441038e) (w 0x405683d909ca 0x2c02084d68107 0x19940bc80fd01fe 0x1b24272818909c2)) (q (w 0x175407c842f084a 0x11040b783d90992 0x1bdc0708083033a 0xc3426440018002) (w 0x600084d88083 0x83415f82630bad 0x2fe11c86568107 0x1a6a000c00109d1))) (q (q (w 0xf04151800b0046 0x3460d8859307aa 0x165a069c0970015 0x47406881c7017e) (w 0x2fe22080f90cca 0x41c1a7816b0505 0xb6c348819907a6 0x2c068809705ba)) (q (w 0x6c42c98175019a 0x3440d8814c81a3 0x47437c40d181f2 0x406880be820f) (w 0x626e80ad0dee 0x52a056c685087d 0xc8a05fc1c703ea 0xb0425a40d18582))))))) (q (q (q (q (q (q (w 0x1a22096c12d0646 0x1a220a6c4d30a4e 0x5341868525098e 0x594201412d825a) (w 0xae118802a829b 0x8d40e181c1017d 0x95402484d70a9e 0x118425282e7091e)) (q (w 0x1394133820f064a 0x12ac36483d909c2 0x6cc27481d70082 0x3d407880e10376) (w 0x135c0a684e2817f 0x1294133848f07c6 0xb04270832308c2 0x139c02084ab0d92))) (q (q (w 0x38405f84e903ae 0x1a5a020c0f501e2 0x65c0e281c3012e 0x6b42c981d70b1e) (w 0x60208000817f 0x53606b80d50ca1 0x35c06a86b9038d 0x53e27480f901af)) (q (w 0x11e422d85890d8d 0x83c0c784270852 0x94c0a882b282cb 0x13ac32b848b0006) (w 0x59404583b70576 0x2c2a7802301fe 0x83c0bc805d0cca 0xf6436484e509c2)))) (q (q (q (w 0x53c077836f0992 0x5bc00083030376 0x17626c84dd09d2 0x12ac2cf86f309ad) (w 0x132421c80ef01aa 0x68c19185e708d6 0x136402e84e70582 0xc0c07084e909ba)) (q (w 0xf64274405d8002 0x11020a7c4e501ab 0x402e816585d6 0x35e06b84e880bb) (w 0x138a0c0c3710739 0xc9413b825d0cf2 0x13242ea84370aba 0x13a426e80d701f2))) (q (q (w 0xc0c070805d033a 0xa841e0405d8002 0x5360a6800081af 0xf5414d81070639) (w 0xba402e80d70362 0x17206bc001029a 0x148429241078de2 0x5d407081070dea)) (q (w 0x59406b814d00ba 0xb7a000c0410002 0xf541e9829b045a 0x17608a857e8083) (w 0x194206bc69d0431 0x1a5425e41078192 0x16cc25f414d8b32 0x23425d41658b32))))) (q (q (q (q (w 0x70608e84068313 0xc8a0e1c33308c1 0x14b42ae83c90b4a 0x183a101c433086e) (w 0xc0c277420d83be 0xfcc10cc3f70762 0xc5c0f0862c8483 0xbac0e342538d82)) (q (w 0xed40ef812f0ba2 0x77c09786608507 0xa0e1fc80010506 0x194214dc1df0cf9) (w 0x5f406582a783be 0xfe400082830536 0xfe410680008507 0xbac0e2429b8506))) (q (q (w 0xa6c0ef82ab87ee 0xa0e1fc80010506 0xa6e0ab826508c9 0x1832159c1df0c91) (w 0x68c25742db83be 0xa6c27142df896a 0xa142a6431d8582 0x68c271815704ca)) (q (w 0xfbc18e428589b2 0xe7a199c4e7050a 0xd0412e834f82d6 0x14b42ae83cb064e) (w 0x68c0f78433086e 0xcca1b7c2c107f2 0x18ba199c4d706f6 0x68c18e81ef0606)))) (q (q (q (w 0xc0c232431d8582 0x13c40ab82650ad2 0xb0414281cd063a 0x7341b7428589ce) (w 0x136416081a30482 0x384199828509ce 0x94c07c84dd09ae 0x9061fc80010506)) (q (w 0xfdc147835905fd 0x78406483f50daa 0x17b20f0c6c1062e 0x46c305428382ae) (w 0x82401380b9012e 0x71c04481b10cae 0xaac17583130542 0xd8a142c3f707e6))) (q (q (w 0x16e4193428f8476 0x10dc2ca855d0726 0x55c13281f1086a 0xa3e1fc828e8543) (w 0x2c1eb85f101ad 0xbac06686570c32 0xacc09d837f026a 0x71a06bc1b10b26)) (q (w 0x35c142413b824e 0x3e40ef81b10b26 0x9040d8859303c2 0x35e1fc8001054a) (w 0x7140ba82b30945 0xa16308800a838b 0x77c0e282eb0c85 0xfe4000824101ae)))))) (q (q (q (q (q (w 0xa0c233827681af 0x9943458276838b 0x35e06b844c8483 0x1532152c2a300e5) (w 0x15da159c2770abe 0x19a407c433387f2 0xb9a1acc0d701f6 0x138a1b7c0ff072a)) (q (w 0xfe40a88157007a 0x138419486fc872b 0x139429485f3037a 0xe540f883dd085e) (w 0x136c26c84c9039e 0x3bc26b80e101f6 0xe7e06b84df06b2 0xc742ae86e30645))) (q (q (w 0x15ac27484370762 0xb040d185e703de 0x139c26c84db039e 0xe7c1ac80ef0992) (w 0x35c26f84d701c2 0x35c26d431d89ba 0xe7e1ed84b686b3 0x1b3c15d83410d19)) (q (w 0x122427143b7882a 0x139418b83b5076e 0x38407c84ab072a 0xd640d8830f07ba) (w 0xf21dbc4d7063a 0x73c15084e302d6 0xc3c1db80ef0992 0x135c07083f906b2)))) (q (q (q (w 0x51218ec31d0362 0x138c20484a506da 0xc9c232846b08c2 0xc3c1608267062e) (w 0x3841fc84e70956 0x137c18e84db01f2 0x974335414581ae 0xc1419384e3030a)) (q (w 0xc1c296855d0536 0x10cc21b83030616 0x7c42b484e907ba 0x139c0e782c107b6) (w 0x3840a280ef0992 0x135c26f831d09b6 0x1b4427240ef81ae 0x138c1ed84e907ba))) (q (q (w 0x5440ab81550956 0x35c26b84db01de 0x3be1cb841481af 0x1aa206bc0d709b9) (w 0xdb41b186dd0c4e 0xc7c06b414587f2 0x2c011806081af 0x71c248811b0252)) (q (w 0x1bba08dc1dd008a 0x5f4106418587d6 0x4ea0bec6d507ee 0xfe4017413b83be) (w 0x2cc14f8072805f 0x33406e40738176 0x836186856081bb 0x18440cc801100e5))))) (q (q (q (q (w 0x1aa41ce4011812e 0x73409e40738c4e 0xfe40b5861c8537 0x17bc0c980ba853f) (w 0xeec10486ed0462 0x6c432b83d707aa 0xc6c1bf83f68327 0xc640bf430583d2)) (q (w 0x6c40f483050326 0x64e1cf84b082ff 0x7ca182c3d909fd 0xc5c30642038406) (w 0xc2e1fc8378860f 0x19e2142c57d0509 0xdec199431987f2 0x441f4800a8637))) (q (q (w 0xdb431386e88023 0xdc409e430b8616 0x69209ec045023a 0x46a0d2c0e703aa) (w 0x694264811b8192 0x13a41ec84e504ca 0x4441948406863b 0x106c2948143066e)) (q (w 0x39c0ea81f1085e 0xc74271811b0992 0x139427080ff041e 0x13a412483d90d92) (w 0x12426f84db09b2 0xcd41a0834e8223 0x107425584e308ee 0x51c12e826704ca)))) (q (q (q (w 0x138407f820f06de 0x137c26c84e90d92 0x35c26b811107f2 0xbac065817c8223) (w 0x132407382028237 0x139c12982c10346 0x50c08d82a68287 0x12a208dc4d909be)) (q (w 0x136a076c0e701da 0xa12088c1110236 0x46e0d885930b1e 0xb0424581070991) (w 0x46c26f84e909ce 0x164c0f08010820f 0x39c19340118362 0x94c24684c90aba))) (q (q (w 0xdb427182650506 0xb0433684a306d2 0x41c26f801109ce 0x44426d80d709ae) (w 0xd0414f4011863e 0x138407f820f066a 0x199c0e34107806e 0x13a41fc86b906e2)) (q (w 0x129422b806e8223 0x55c08884e28237 0x9bc35b411189ae 0x12ac08886dd06da) (w 0x55c0a884db09c6 0x4626b801102aa 0x1b12088c0ff0a65 0x5f627481438cda))))))))) (q (q (q (q (q (q (q (q (w 0x9940d281dd0991 0xdba0d2c4e309d2 0x786255824904ce 0x10e40ee844b03e1) (w 0x13840f0810708fa 0x7341ec86c909ca 0x69426b84df09d2 0x97430a41a589b2)) (q (w 0x165c18c847b046a 0x13942708107041e 0x13a41fc83d90d92 0x55425584df09b2) (w 0x69426b815709c6 0x136a083c01109b6 0xc7c083801103be 0x163c36485ee820f))) (q (q (w 0x69608381b109d2 0x39c2f3819d0de1 0xb0427483f90992 0x69426f81dd09ce) (w 0x440ef81070022 0x1392008c31f09b6 0x6961ee81078db2 0xda41e485310505)) (q (w 0xc5c1fa83f70762 0x138a0f8c2c10346 0x137c26c81f1060e 0x1a941fa41f189ce) (w 0x15ac21b83b10aba 0x132407381cf03de 0x139c0d182c103e2 0x135c26c830f034a)))) (q (q (q (w 0x420d2c01109be 0xdb427141f1861e 0xf7427282a10cfa 0x5fc26480e7039e) (w 0xaa20bfc1bb0362 0x121422b811b0522 0x9941a180030726 0x1322001c20f0582)) (q (w 0xfdc18183170c42 0xb0400184e306da 0x80e272803709c2 0x5440ab831b09c5) (w 0x5fc27383dd0406 0x4426f80d709ae 0x3ba06bc1f1034a 0x11f421c81ed033a))) (q (q (w 0x6f427083290dfa 0x13641ee84e5006e 0x4426f80d7039a 0x5fe26b81f1072a) (w 0x6c41ee80ef09c9 0x3be00881f102fe 0xc27181310079 0x139401b84e107f2)) (q (w 0x138c18584aa82ff 0x5fc0a8815702aa 0x3bc27383dd09ca 0x4426f84d707f2) (w 0x11fa008c1f101ae 0x2041d540d787f2 0xc7c00840818752 0x3be15784288023))))) (q (q (q (q (w 0xfda008c01109b9 0x15cc33b415585d2 0x6961ed84f682ff 0x13820f6c3dd09ed) (w 0x7941de41f185ce 0x94e0f281fa8407 0x138a142c1e50d01 0x10240a3829f8d62)) (q (w 0xabe2b280108543 0x12aa183c0f508a9 0xce428e426184c2 0xf7427a852306de) (w 0x135c1cf826707b6 0xdc067430b82a2 0x7e20f0c1e109c2 0xc6e0b481450256))) (q (q (w 0xfe41b880730b2d 0x7d607a81f500e7 0x92426f830b09b5 0xc7c00880f509ae) (w 0x3d418d81f503f2 0x7820fac011055e 0x78626c84db053e 0x4422684d701ea)) (q (w 0x137a0fac2af03ea 0x5120f0c31f03c2 0x162c07a81f70dce 0x148a0a2c3f906da) (w 0x140a157c3dd07b6 0xcb4157c2af060a 0xdc409584070b22 0xfe407a816d03fa)))) (q (q (q (w 0x18ac157416d8366 0xe7431385910d52 0x6cc0b683f906e2 0x5a400881f5028a) (w 0x9c13841458022 0x9e0338061048a 0xcbc179820708dd 0x47c122833d04e2)) (q (w 0x3c00c817b00d6 0xe402d8007002e 0x4dc2cb80d7004e 0x3d40fe81e50272) (w 0x7d40d9814507f2 0x51426b81e10022 0x3ec1748566801f 0x7d400781f70dbe))) (q (q (w 0x1642007c01107f2 0xdc417a86630d32 0x75c1fc8653023a 0x440b482370366) (w 0xbd436f4017801e 0xfe40eb81f90ca6 0x1552013c00f0022 0x1444289850f0416)) (q (w 0x2c400080570042 0x2c1b480f50156 0xd8c0fe810b0652 0x190c36f869906ce) (w 0xc7c17582f5019a 0x194c08e866308c6 0xfe401381b303ae 0x600b800f0022)))))) (q (q (q (q (q (w 0x6b4183813100e5 0x2f2007c0110002 0x13a427182570b0a 0x1b8200bc0f50a82) (w 0x182a010c1970c22 0x5a013c199007e 0x3c1fc8597046a 0x4c40ff80f50492)) (q (w 0x40d681e509ae 0x6b4365800f8022 0x95a00bc0110002 0x114407a82490a82) (w 0x9c07e8147083e 0x1b7c14782350042 0x92400b8129026a 0x17640fc80f502a2))) (q (q (w 0xfe426b800f03f6 0x60088001035a 0x137c270800309cd 0x75c340400389c6) (w 0x4602083f4801f 0x3da00bc0eb0975 0x38c264402782ce 0x9c0fc403f8976)) (q (w 0x40f2802783f6 0x16e107851680af 0x16da033c1af0d25 0xc0c1d883230932) (w 0x137c1ba83f707e6 0x139c16781e5033a 0x1ce18f84bb035e 0xcd2055c0cf09b5)))) (q (q (q (w 0xc10783430282 0x139401b84e103e2 0x11841ee84a50a52 0x136c2718265064e) (w 0x15a001c4df09ce 0xfc09f800100e6 0x1374334813f0002 0x12e407484a8806f)) (q (w 0xc7c10a405781ca 0xc7c267851480e7 0x2f60be80fa8163 0x2f605e81d701f5) (w 0x12ac06bc0e90975 0xdc05e84dc81cb 0x2f60ba857a806f 0x1de0508077087d))) (q (q (w 0x2860f580370c6d 0x59c09a837d01ed 0x80a074c1fb03f2 0x76c07440eb849a) (w 0xae400f821a81ef 0xa5c2ff410b8332 0x78c0fb8132823f 0x50607982e28267)) (q (w 0x1ec250801f0d65 0xdec10c803280f7 0x51636681e5033a 0x3a2085c2870215) (w 0x79433a40e983ca 0xad411182b8828f 0x3cc0f1867e82db 0x5ee01f80d70956))))) (q (q (q (q (w 0x17e415d822d06ad 0x5ec1da86cf082a 0x13840d786cd09c6 0x136c05280a1019e) (w 0x50425540cf81f6 0x138a06bc03f01ae 0x3a407d417b84ca 0x1b5c27140e9814a)) (q (w 0x67406b82cf028a 0x139c07d80a501d2 0x33e05084e1019e 0x33c27481d70285) (w 0x29406780f701d3 0x19e06780e900ce 0xe4a052c1e30bb1 0x33e1a1826b02b2))) (q (q (w 0x12ea074c66901f5 0x6b417740f780ce 0x42e04d810a8287 0x1b3c0a1834902fd) (w 0x6b40854143835a 0x6b436681428217 0xb0408584de8287 0x42c001414589ce)) (q (w 0xdc0a18603028a 0x28407b80fb03d6 0x3d412940378156 0x33e06784e68143) (w 0x6b40508261006d 0xde07d80e901ee 0x127c32282f10cb5 0x12ea050c1350252)))) (q (q (q (w 0x2fe01b8067017e 0x2f405f80a10d85 0x19c01b84bb035a 0x19e02584b4806f) (w 0x1a62050c31f0c75 0x5ac09e40bd870e 0x3a617881c6817f 0xb9a05fc1dd017d)) (q (w 0x83c27040f784ce 0x4f61ee84b08217 0x13e20a1c12903f9 0xb0429d41458582) (w 0x5fe1c4836082fb 0x135a0f0c1e30841 0x7ae0ca8037806e 0x7c60f1815d03f1))) (q (q (w 0x14020fac28705f1 0x14408b4145828a 0xeb414e816c822f 0xa2c3418177013a) (w 0x7de04e858082db 0x170a00bc01709b9 0xfec1c48077021a 0x196a03bc0fb029e)) (q (w 0x33411d812702b6 0x5cc04e85be819b 0x336066800a813b 0x2760ca8077013a) (w 0x1dc04e816d0159 0x13740e88058813b 0x31c18184db0976 0x2c11d85b505f2))))))) (q (q (q (q (q (q (w 0xabc0f5828702da 0x112203bc09d00ee 0x334049c093021a 0x2b204ec19500ee) (w 0x2741fd83890126 0x72a03bc0fb00ee 0x6ac25d40938242 0x5cc323409d8906)) (q (w 0x4340cc40ad8016 0x2b409d8076819b 0x19ea056c0dd00ee 0x3761a1815704ca) (w 0x8ec17e83030481 0x43626b81570686 0xc0c18b84d10ad1 0x137408684e08243))) (q (q (w 0xc5c31c410d83d6 0x43426e80e70992 0x1372086c07703d6 0x37426b412783d6) (w 0x137c0fb800a81bb 0x37606e82bb0582 0xaec160868309bd 0x146414682fb0242)) (q (w 0x37427d800b07ba 0x55c08680ad00ee 0x197a06ec4d7024e 0x2c26480ab062e) (w 0x43409380dd01ce 0xa03bc0ad00ee 0x674066809d0136 0x135c05684dd0906)))) (q (q (q (w 0x12ea001c4e103d6 0xa1c03d409b8136 0x137c04d82b5056e 0xc15d82c1059e) (w 0x31c2644003815a 0x1dc26e800301ce 0x30c264407b83d6 0xc073807b0016)) (q (w 0xe0f5807709ba 0x138a03bc20f0551 0x4942e540038006 0xa04dc38900f7) (w 0xc5c17d4003832a 0x2b61c48116813b 0x1682001c00309cd 0xdc41c240cd8dca))) (q (q (w 0x43609585a081bb 0x45e286830d0999 0x1fe03e807f075d 0x137a090c6030005) (w 0x22405a41258312 0x4ee095865a824f 0xada0a7c16509d9 0x60200ac019002a)) (q (w 0x84c2a840198702 0x5b61b685ac82b7 0x5ce070849301c9 0x7bc0a881cd06a9) (w 0xca40e1418183e6 0x6661b686b68313 0x13620e1c1df0cd9 0xb342224125824a))))) (q (q (q (q (w 0x157c19341cb8592 0x7de08c814883a3 0xd2101c24f0cb5 0x9940e840358012) (w 0x4ec1fb41d18a9a 0x84e13285868277 0x5c61d9842302e1 0xa9a0eac1d50885)) (q (w 0x4c40aa421985d6 0x5561fc83750dbe 0x1ae098813700d5 0xf420a7c14d029d) (w 0x4642bf42238562 0xfe408c802c846f 0x9060ce82b2805b 0x49e1038227024d))) (q (q (w 0x4540eb815d06a9 0x9360da83d6840f 0xed420a86570081 0x52c08781488083) (w 0x4d433e8662821f 0xe240c0424f8252 0x3e409341818246 0x8e431f41278456)) (q (w 0x80413d83c684a7 0x129422b811b0552 0x806107832708c2 0x17da103c3f9040d) (w 0x187c0ae811503ae 0x1014141425787f2 0x92e122824a84d7 0x56a135c26b0885)))) (q (q (q (w 0x8bc2a4415b840a 0x2da059c0b3016e 0x36202fc0b900be 0xec427740b78182) (w 0x97c21e83308173 0x113c23c825904c6 0x36612282028183 0x5fa101c257006d)) (q (w 0xfe431941238246 0xbb40ce80b882ff 0x6b40bf821502e6 0xfcc1fb830305da) (w 0x2e6273837503ca 0x6b40ff816304c1 0xbda0b9c03f01c2 0x8d428f851d06a6))) (q (q (w 0x5fe1ed85970a2a 0x51427e820f0425 0x1240bf84fb09f2 0x5cc09c85a90b22) (w 0x2e41fc81f103f2 0x51618f815d0406 0xcdc27283290985 0x1184294820f07ba)) (q (w 0x5ca0bfc4e10646 0x7da0b9c0e103c2 0x6440bf41f187f2 0xb040f880fd028a) (w 0x2e4273817302ba 0x136c05c831f0aae 0x40c0fb41458406 0x5160ae83f9028a)))))) (q (q (q (q (q (w 0x5fe081815d03e1 0x8cc1bb846d05fd 0xa401a838d0072 0xa61fc805504ea) (w 0x14e201ac68709c5 0x165c0fc819d02f6 0xeb41d88035046a 0x1440058177051a)) (q (w 0x5cc03982e10052 0xd3419780490606 0x524080821d01ba 0xc7c0ae83f90232) (w 0xa6273814502fe 0x3d409c838d00a9 0xa40d681ff03f2 0xfe408c81490202))) (q (q (w 0x40402a402982ba 0xfe408c807b0292 0xd201cc02902ba 0xa41608367046a) (w 0x139c0b981450162 0x3740a080490172 0xfe408c81490206 0x4640a5803902ba)) (q (w 0x3ea014c15d07f2 0xa410181af05da 0x10443514029806e 0xd6081838b067e) (w 0xde161808d0559 0x7aa01cc07d0015 0x742e140298052 0x77c1fa401d803e)))) (q (q (q (w 0x14604e8452803f 0x7d2039c0ed09b9 0x1af4091407b863e 0x276098824e80fb) (w 0x12b2058c3c50241 0x1b40b840b9846a 0x29c0c58183052a 0xb1404681a70b36)) (q (w 0x125c22e842b081e 0xb04277406d88ae 0x29e2a284d8811b 0x13740f7855f01a1) (w 0x138408584d481bb 0x3b626f84e709c6 0x43a080c6ab0295 0x5e41d741038232))) (q (q (w 0x407241238516 0x29e05384e6828b 0x14220b8c1ab0a6d 0x141c28584bf0dae) (w 0x5e614e83c282e7 0x3840a081e10289 0x2b60af80ac8283 0x63a0a2c1a70dad)) (q (w 0xc4c09d40ef81de 0x175a09dc23906e6 0x60e107817f8402 0xaba09dc13b055d) (w 0xf7426d418b8cd2 0x69e36c80aa8323 0xab20d6c2bb0c5d 0x14140d7c2650402))))) (q (q (q (q (w 0x118431b84570a0e 0x6b40f785cf0a12 0xaec0ce80ab0746 0x15a0d6c2d509be) (w 0x12fa02bc0e100d6 0x79402b81ad0c62 0xb74113822f03d2 0x15cc30183030576)) (q (w 0x6b60d3819d039a 0x12fc0ca82b309ad 0x15742e741e1898a 0x6ba0f5c1ef086e) (w 0xb0c230850508ae 0x7ac28485070b9e 0xc0c1d1805703c2 0xd240ce81cd0c06))) (q (q (w 0x7940f482310452 0x15cc11284df034e 0x15e05581ad0b1a 0x141413b84750661) (w 0x142428381bd0652 0x2ac2c683410606 0x16c02480c0835f 0x150413280650a2e)) (q (w 0x15741918325057a 0x6bc0f78435086e 0x16341a083030746 0x1ca02dc0ab09be) (w 0x6c402d80e100d6 0x734301822500ae 0x8c41148349033a 0x4dc09881e90b1a)))) (q (q (q (w 0x2ac2b981ad03ca 0x8b420a4057834e 0x2ac2b980570d9e 0x8ec31a405781f6) (w 0xdd42cb867c80b7 0x2ac07d805707f2 0x95202bc05705d2 0x19dc07d4065847a)) (q (w 0x44a02bc0ab00ae 0x1ae191832704c6 0x2ae25d81ab09cd 0xaec16080a109bd) (w 0x2de04280b68183 0x3602980230019 0x12e025815906dd 0x44e01481e70b81))) (q (q (w 0x566003831f077d 0x16ea0a1c143038d 0xa1c24d41a7870e 0xa6410441ad863e) (w 0x1aa429e41af8d42 0x6f6110828704e6 0x7cc0f781510535 0x47e08f85e8838f)) (q (w 0x6620f0c1050675 0x6c40cb419982da 0x6c615185de832f 0x13920d3c1a709c9) (w 0x76c35d41e58d5e 0x47430441e982ba 0xed426041eb8052 0x76c01485590252)))))))) (q (q (q (q (q (q (q (w 0x7f404e85c083e3 0x130204ec1db0052 0xa424f86d5026a 0x23427341f583b6) (w 0x1504160854683ef 0xc0c1f983b109ce 0x159c0ce81b3026a 0x7ec0fe8617001e)) (q (w 0x15020fcc1db09be 0xb04181853905b6 0x3d407084df03ee 0x7de0d9819d03f2) (w 0xa7c25585c909c5 0x1b4c01983690582 0x76c26f81f70762 0x3d407081e909ae))) (q (q (w 0xce0d984e703f2 0xfcc07483a706c9 0x1b0c0948135093e 0x7ac0ed80330af6) (w 0x59c30281f48067 0x7c42e3809d0d86 0x51a04ec1eb0066 0xcc04e81b9076a)) (q (w 0x175a019c02903d6 0x146a04ec20f04ce 0x19e279806706de 0x12a0a3c3af09c9) (w 0x564272404b84d2 0x10400081b482b3 0xfcc09a837f0806 0xcc1fc81df003e)))) (q (q (q (w 0x50401f401f863e 0x1060b18658807f 0x139a09ac58309c9 0xa1c2724141843e) (w 0x7a61d684e483b7 0x13920f5c32d09c9 0xe9427241f18aa6 0x7de1da84e483eb)) (q (w 0x13920fcc28109c9 0x5d427241fb851a 0x5de0bb84e482eb 0xcba101c5b509c9) (w 0x17d427242058746 0x8762e184e48427 0x139210fc3b909c9 0x15d427242278ce6))) (q (q (w 0x8b635684e48453 0x1162051c0a309c9 0x284272422f8746 0x8c61d183bc8143) (w 0x1392119c65509c9 0x19f4272423d8a96 0xee01d84e4848b 0x1392127c66d09c9)) (q (w 0x91c27242218442 0x9561d1865a848f 0x1392112c22509c9 0x17cc27242578daa) (w 0x2f605e84e484c7 0x1392134c57909c9 0xe8c07540818102 0x9c633b84e481d7))))) (q (q (q (q (w 0x1392066c3a30199 0x1ec272407f80fe 0x70e0e184e480f7 0x1392139c5c509c9) (w 0xe8c06c4275887e 0x7600e84e481b3 0x139209dc3a30275 0xe8c0c5427b8a5e)) (q (w 0x30606084e48317 0x139202dc05b09c9 0x6bc27241238246 0xa062ee84e4835f) (w 0x1392141c5cd09c9 0x47c27241bd837a 0x6b60d684e4823f 0x12ca00fc01f09c9))) (q (q (w 0x8e403d428785be 0x1f60f5807c8517 0x3ce07981d90285 0x50e11282210731) (w 0x2343008267050d 0x7661cc83410582 0x76425a826700cd 0xe0431381510b56)) (q (w 0x19e0f5806683b3 0x2340b280f900e1 0x13ac115806700e6 0x50c26f81d904ba) (w 0x1cc26b83f30762 0x5a40b08131036e 0xe04313815102d6 0xc0c1bd821f030e)))) (q (q (q (w 0x1682033c573062e 0x19c2b9816d0252 0xfdc09886da80cf 0x4ac09a837b00ce) (w 0x19e1bd806707ee 0x186c1a5868f0741 0x7dc12283130262 0x19e1bd806704e2)) (q (w 0x15a038c26f0ce1 0x1ce03382050382 0x424003801b024d 0x174c2758161049a) (w 0x61c0398469068a 0xdec2b9834b00e2 0x1e03380eb062e 0x1e00382db00ad))) (q (q (w 0x19c00382050199 0x1c41c1803c80e3 0x19c00382310262 0xf607384ca800f) (w 0x51a033c625068d 0xa8c152808900ea 0x46c149807680e3 0x91a039c45704ca)) (q (w 0x1d60f2807f00f2 0x19c104407f845a 0x7ac13e836d043e 0x1de148807680cf) (w 0x1404f80f10085 0x2a405240438052 0xa4002809f0086 0xfb40f44005818e)))))) (q (q (q (q (q (w 0x5440e681988087 0x2260d181f30bf6 0x4140fe80f500a9 0x5240a581390476) (w 0x4640878135017a 0xa40dc800102ba 0x2a6136839c814b 0x31e1b5819f0901)) (q (w 0xc7c10481af0d69 0x85c0ed82b8819b 0x7e415a40e7863e 0x33618f81af019a) (w 0xec123803903c9 0xe1c07380cd037e 0x1a7c02b403983d6 0x40c36f813105ea))) (q (q (w 0x40201dc00107f2 0x78404d80550232 0x27202ac3f903d6 0x12ac16080cd8402) (w 0xc7c26f84e109ce 0x402a854104c2 0x33427040558322 0xb040c884ab071e)) (q (w 0x137c2738261019b 0x19c0c940eb863e 0x64a078c3f9027a 0x3ac13380f10bd6) (w 0x15602b80550002 0x332075c2c3064d 0x98426f84e704ce 0x336255831f00ae)))) (q (q (q (w 0x2f2020c0f50081 0x69a05ec63705ea 0x6e073801b042e 0x135a073c0c904e5) (w 0xc7c14140f182be 0x16004800481f3 0x40a004c389046d 0xe2c0f041018712)) (q (w 0x41618f81bc8207 0x37605380dd09cd 0x137427481d50991 0x12ac06784e08213) (w 0x48c03f40cf89c6 0x46e011824a821f 0x3ca091c10b04b5 0x3ea079c0fb0192))) (q (q (w 0x384007c285001e 0x254002800a824f 0x4ae093826101ae 0x982098c1e304c1) (w 0x49c09841358ac6 0x4c13f82088273 0x11c29a80b5004a 0x36c06f81350132)) (q (w 0x35c070831f0272 0x16c2012c12704c2 0x7f2023c2d70132 0x4d405981310266) (w 0xc4418a80470256 0x49c13080d701c2 0x38422f4025804a 0x11e093826102d2))))) (q (q (q (q (w 0x2ec15b80130055 0x143094013863e 0xb640d9865d0026 0x35c012808501c2) (w 0x4aa002c12704c2 0xe6a009c0d70132 0x35c09382610bc2 0x354188828a8057)) (q (w 0x216130820907c2 0x9642528485019d 0x21410885410492 0x21c18f82b70416) (w 0x11c0578013000a 0x9401585a709ae 0x16093826101ae 0x79c070839103f9))) (q (q (w 0x49c00284e904c2 0x1a41288060800b 0xfc408d85348027 0x14070807b002e) (w 0x5a012c1ad0142 0x284012831105ae 0xc42012c00508a6 0xc7c00b845302b6)) (q (w 0xc7c129402b800a 0x14d40c5800508a6 0x5c229802b004a 0x540314025800a) (w 0xfc40118025008a 0x38418f801708a6 0x141f84025800a 0xac01180168057)))) (q (q (q (w 0x3640504023800a 0x56c10480130252 0x26405a8087002a 0x9422980170046) (w 0x38400283f1063e 0x150c27582f88027 0x9400b801305a6 0x76a00ac31f000a)) (q (w 0x5c00985350276 0x114c31f8015000a 0x4c169854309d6 0xc7c0028025002e) (w 0x30c02884e88027 0x14229831f0512 0x8e04a8158802b 0x62c1ee803d03d9))) (q (q (w 0x5402d800a804b 0x9422984db07b6 0x2a00ac013000a 0x1140ee80b7018a) (w 0x5c00a801301c2 0x1600283f108a6 0x3aa009c10f013d 0x166a00ac25d0aba)) (q (w 0x190c02b402b87ca 0x7c097823c807b 0x137a00fc1df07e6 0x11625d831f0586) (w 0xf74274822f09b5 0x97424a404787b2 0x125400a843680a3 0x561fc836d0112))))))) (q (q (q (q (q (q (w 0x73423584390c45 0xc5c244405b81d6 0x9b429c80cd0762 0xdb410f849504ba) (w 0x5c4270406187f2 0x6ac03084e302f6 0x11c273838f008a 0x232030c02909ba)) (q (w 0x61402c806387ce 0x13a40d280598356 0x139c014804500c2 0x97402d4061889a) (w 0x138c1b684950556 0x13a41c784e10dae 0x5d41fc81ab00b2 0x11c022806109ba))) (q (q (w 0x5c22684e70052 0x18626c805b8052 0xe3c085817b0bad 0x139c02c84e9002a) (w 0x137c0238045029a 0x18402d831f024a 0x5ec31e84aa802b 0x13842eb809d04ba)) (q (w 0x3ec1c7810b09ba 0x49426f8045002a 0x5602d8047063e 0x118424b802b0645) (w 0x42c01b845700da 0x11c02284e7071e 0x540dd831f09be 0x44c079401580c2)))) (q (q (q (w 0x384264801701ca 0x5625d801501c6 0x86401e402b80ae 0x3540158015007b) (w 0xf6401e84e88057 0xac1c7403d80ae 0x7dc00f805680b3 0x1bec139401f802a)) (q (w 0x13a402b86b9049e 0xac00a83f9003e 0x5ec18c84aa803f 0x4942f2809d04ba) (w 0x136426e84e10216 0x11418f801f09be 0x15a00fc01700b2 0x35418f80150066))) (q (q (w 0x2f4017402b803e 0xac02b81eb023a 0x59c00c4015802a 0x175c255825d02f6) (w 0x114270810b013a 0xa418f812509be 0x7a00ac01f002a 0x5625d8015007e)) (q (w 0x17a00cc03d008d 0x5e4005814700f2 0x240db864d00e2 0x20404d810305e6) (w 0x7ac1af80350d7e 0x400c831f07f2 0x7e02b801500aa 0xbd417481b10785))))) (q (q (q (q (w 0x204016864d06c2 0x7ac1af8119006a 0x400c831f07f2 0x7e02b801f002a) (w 0x71c21784a50245 0xfdc0108137033a 0x2c11a82e902ee 0x2b41b1804900a6)) (q (w 0x137408c83750012 0x641fc805508a6 0xc7c26f80150002 0x2607d8669003e) (w 0x5400081550201 0x2607d8009003e 0x2c00fc0cb04e9 0x640ba80930336))) (q (q (w 0x1f2010c0150002 0x2400a80010032 0x111c0f884408057 0x190402e815f00a6) (w 0x400c83f9022a 0x156c274402d802a 0xd041f2825d02f6 0xf2c1e4868901a2)) (q (w 0x10cc21b852d0aba 0xb0400a80010302 0x139c053831f09be 0xbe004802109ba) (w 0x84015803b0029 0xfc2010c02f0012 0x260048021005a 0x58c07a80a503fd)))) (q (q (q (w 0x400c83f900aa 0x200cc009002a 0x6400480150b4e 0x1042d380cc8033) (w 0x2400a80010032 0x410380088033 0xcaa000c019002a 0x40ca400988e6)) (q (w 0x660008602802b 0x8612f83090649 0x1004015c1cb00d5 0x135a016c0210352) (w 0x41fd4015802a 0x43201ac387005f 0xdb424483f703ea 0x16542ae82428077))) (q (q (w 0x10d421b82c70596 0x9941a185fb0c0e 0xdb43258350807b 0xec17c403f8002) (w 0x1b7405485730d52 0xdb410f838102da 0x41401f403b8002 0xc0c13d404183b6)) (q (w 0x11621682770576 0x1214243807302f9 0x89c11140478582 0x12600081db03ee) (w 0x192029c0010bf9 0xaf41328277041e 0x62403f4055857e 0xb040bf4059808a)))))) (q (q (q (q (q (w 0x16602c84df0216 0x16202dc05709cd 0xe3c27080290686 0x3fc02d817b09c6) (w 0x65426b838f09c2 0x430180010322 0x16e000830080b3 0x1a9a02ec0010b45)) (q (w 0x410d405f8002 0x19600085bc80c3 0x2c2034c00104d1 0x4001406b8002) (w 0x1c600081208007 0x94a039c001023d 0x4fc11440018002 0x3600684d680f3))) (q (q (w 0x137a03dc57109ad 0x8fc0634005800a 0x1ec07f81110a7e 0xf8408580470bb6) (w 0xd0c00282c101c2 0x64427084e709c6 0x3ea02cc0fb00b2 0xd402b8059000e)) (q (w 0x1ba02cc02909b2 0x10b4190800500ee 0x127425284570aba 0x1be1a183cb092e) (w 0xf413d81cf05c9 0xaec160800509be 0x138c0c8817b00de 0x137427084e709b6)))) (q (q (q (w 0xf840c38059014e 0x1a22003c0fb000e 0xfa01ec2c100a2 0x87c02081db04da) (w 0x22c337403f86da 0x14a40c6859d0416 0x1a028c0ff084a 0xf2003c03500ae)) (q (w 0x84a01ec0890abe 0x10dc1b4855d0dd6 0x71203bc44304d6 0x95c122830306d2) (w 0x13742718077039a 0x3040c184de80ef 0x1f600384d880f7 0x19ea03fc05909b9))) (q (q (w 0x139c00183430182 0x20627084e304ca 0x21621b855d0089 0x55c0408077061d) (w 0x1fc26d84e3071e 0x16400a819100fa 0x1f60c8838e80ef 0x3607080f10019)) (q (w 0x55c1c98025008d 0xfc40bd8003001a 0x1364002801708a6 0xd0c26e8077000e) (w 0xe02c84e709c2 0x1dc02c8025071d 0xe02b84e30006 0x1ea006c03b01f5))))) (q (q (q (q (w 0x99c03581910082 0x1c26c84e70006 0x12ac1ed84e909c2 0x3ec01d816b09b6) (w 0x1e03e80030322 0xfc40b580250019 0xe02c80070006 0xa003c0210055)) (q (w 0x360dd800380ae 0xa010c6290005 0x3240014025823a 0xee0e480028057) (w 0xa020c1750005 0x77c001404783ae 0x1660ee800280af 0xf7a035c21d0005))) (q (q (w 0x1e40014077801a 0x1ee321800280f3 0xc2032c0650005 0x93c0014031801a) (w 0x1a6034800280fb 0xa03fc0bf0005 0xf34001408181d2 0x22613a8002810f)) (q (w 0xa006c00d00d9 0xa04001401d803a 0xce019800280db 0xa045c1c30005) (w 0x4001408d8466 0x24e07380028003 0x2a001c01f0005 0x7e0ed810f00e6)))) (w 0x5ec05382c100dd 0x1be27184e109ce 0x2ac0550859 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14765629597),(1,12282126450),(2,704545),(3,1837662170402521113),(4,513464784553852934),(6,849264348114804446112893894681),(7,12953321617),(8,76473745668169972097417368),(9,68312241727916948677771378),(10,46),(11,12886147105),(12,241),(13,127008022519922),(14,109413688991858),(15,76171477238713923444752498),(16,12953403549),(17,1035946122064060530),(18,171),(19,869298094524825752),(20,1581239),(21,1286299),(22,106390084104871109307138073),(23,238),(24,1360250917920038950),(25,16980295873),(26,231),(27,1540278906014588953),(28,127008022642802),(29,103366039781530),(30,42041724016743234320857258285395796000),(31,9335169526511208947826),(32,12282388594),(33,9150580471538992431218),(34,1585385273985736736),(35,1581245),(36,1139547610359193714),(37,4169428079252425007121),(40,1022603459960624828984276213807),(41,14765670605),(42,12988012092296385978400),(43,2072765),(44,1548445),(45,14094516378),(46,139102315430088),(47,7969961829223346929810),(48,1035946125889290374),(49,37783396389401997989052448),(50,1720459),(51,1139543212849684594),(52,14765154418),(53,100616455241842),(54,12282060914),(55,74962256289195869042786391),(56,136354878382214),(58,124259243548786),(59,26576126066),(60,1035929081646825519),(61,2072796),(62,12617965682),(63,16174522513),(64,121509659508906),(65,47833655017494),(66,1445773685537251360),(67,16980492514),(68,12282183794),(69,16980041842),(70,101167351783538),(73,100616723734642),(80,118761685311602),(81,1121530462801936498),(83,136352328237113),(85,136349642924089),(92,183632065863750),(105,824242854582960266),(106,2064499),(107,12953255969),(110,74960485185537028854874144),(118,13208985781440458965030),(119,26297162157928486757777430),(123,1504258906229186574),(124,118761685434482),(131,139104932561010),(132,96723363592960381536296992),(133,15435751495),(136,13208337187767973240879),(139,1135012669683376192),(146,117659959230487),(150,106394770402078996147396640),(160,16644243545),(162,4464621029224144437273),(167,1116998272919207993),(185,614090803521092542702476001312),(189,1966161),(194,37783396393906147640672288),(203,1121496924475826326),(232,4169360513163453653024),(233,1842040971433844776),(237,14430134386),(245,15504007282),(251,139104933027954),(253,14161174642),(257,118211057238130),(262,1445724205231636509),(266,136353804386393),(288,6825804264612324302880),(291,118207835979890),(292,9664061455),(298,129755929460851),(304,10470162465),(305,1139547610426032242),(315,193521630543904),(336,15975961310911032246286),(360,136903762043084),(439,31133049948863736691679246),(455,1892466),(504,12886081569),(510,222652312666118),(516,3547439),(521,3252579),(530,3383607),(534,193521630511136),(541,222659493994568),(551,3481935),(552,3514703),(553,12886179873),(594,3383631),(595,118207768879242),(660,3383655),(661,2941249),(666,119311441690777),(678,11806425149669892284448),(686,3514721),(695,19647073926779507122053142),(718,13208332681418425950255),(727,819740354534367366),(747,3247018814125625311254),(773,98416425255046),(807,1974487),(811,136903761952921),(823,118211594469526),(894,13208332681419566800943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569663,get4 s2569663 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569663 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x10e0fd804300d1 0x156228855d00a9 0x952034c2bb0859 0x15c1ba807b0102) (w 0x7ba039c0d5004a 0x1c0a9802d03a6 0xea003c42f08c2 0x16401d402d86ba)) (q (w 0xb0c2eb403b804a 0x7dc0da801080b3 0x98c024805700e6 0x1cc045401180e6) (w 0x10c01640118022 0x19404f860b00ea 0x1cc0ed8203048e 0x7ac0098038805b))) (q (q (w 0xb6008802c8027 0x157403980690141 0x6c0b9854d086e 0x440a78015005a) (w 0xb603984e3002e 0x4c2d781db00c1 0x1382016c02d00e6 0x1dc209832b00a2)) (q (w 0x1cc00a81db09b2 0x6c0b9854d085e 0xf8403984e3005a 0x5400b8011029e) (w 0x5cc0e884e2805b 0x21a01cc017029e 0x85401c838703d6 0x440398015005a)))) (q (q (q (w 0xe6039803e805b 0x1cc01c801b0025 0xe0403980668027 0x139c00680368037) (w 0xf8425d84d90216 0xb400984df0036 0x360088073002e 0x1c40b9819d0119)) (q (w 0x540a081d08027 0x5c00984e30156 0x3400c803500e6 0x2142a6400d8022) (w 0x5c00a84dd0023 0x1362009c07309c6 0x137400dc4bb0342 0x109400340138026))) (q (q (w 0x4a003c56f031a 0x3fc00340138032 0x12ec26c84e109d2 0x4c092801b002a) (w 0xd4006801709ba 0x1cc0088014800f 0x4600c84e2801b 0x744008400d801a)) (q (w 0x137a008c0150586 0x3625d8011001a 0x1374006819d00f1 0xd400a8073002e) (w 0x1340044007800e 0x136401e84e6801b 0xd6c03a401186da 0x28402f85af0406))))) (q (q (q (q (w 0x76c003802901f2 0xca4051401380e6 0x9c0ce83cf00a2 0xa4023804508c2) (w 0xd400c84e309c2 0xb440298315002a 0x76c003802f0026 0x1c01484d900e6)) (q (w 0x13840a284e68027 0x6427180350976 0x1c01484d90026 0x42c0bd80588027) (w 0x49426f80190976 0xd400380290026 0x41a003c00701ae 0x129a009c07300ae))) (q (q (w 0xb640ed80f900ca 0x167200bc073000e 0x83200dc1090a56 0x13a4264810902f6) (w 0x9e009801509c6 0x902016c05508f5 0xd0423883d70876 0xb437e81110656)) (q (w 0x137427484e10106 0x5c26f801500e6 0x1bf2009c0350026 0x55c016836f001a) (w 0x23c04884dd02f6 0x54039801309c2 0x3600b84df006a 0x138a000c3150001)))) (q (q (q (w 0x9c0008657001a 0x34a006c4d9000e 0x1040cb806d0006 0x32009c073000e) (w 0x3e2006c0130032 0x76c0328007094e 0x82c00d401380e6 0x2c19480990cde)) (q (w 0x8e4000805d003e 0x1384009853505ae 0x76c271802300ca 0x54006800700e6) (w 0x1bc26f4001806a 0x3401a80730002 0x18c06e400189b2 0x4416084e9030a))) (q (q (w 0xe0426e80a709ce 0x34000864f09be 0x142408b82768003 0x46217846103de) (w 0x14a407681db0cdd 0x22c03e81cd0022 0x1ac04480fd0056 0x740468097033a)) (q (w 0x1b400180190016 0x1cc01a800d0002 0xc4c0294001800e 0x1cc0ed80130a6a) (w 0x2e402d4003800e 0x3bc2138279089e 0x5bc01d400d831e 0x5427080ff001a)))))) (q (q (q (q (w 0x1cc1c7810b0056 0x11f42048030801b 0x241fe86fd0832 0x134027800d011e) (w 0x138c0bd815706de 0x138407f84dd000a 0x114c00a84d9071e 0x114c03f80730002)) (q (w 0x24a002c00107e2 0x114c0028073004a 0xc01940018002 0x3d400740038002) (w 0xcd2002c0070002 0x42c07f8343005a 0x136427084e709c6 0x40148035002a))) (q (q (w 0x138402584e28013 0x5c26f84d90956 0xd400080290032 0x1672006c015000a) (w 0x19bc10582a108fa 0x2c07f83290132 0x8c03284e1003e 0x1c03984d903b6)) (q (w 0x5400282490006 0x40148035001a 0x137c0068008800f 0x940104007800e) (w 0x1400382610013 0x3dc27040078002 0x2e23084a50956 0x4b2000c0090001)))) (q (w 0x1412480030016 0xd432784df002a 0x9840038001001a 0x50002) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h79 h86 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2569663 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u34 Z1723 34),Z3328,(R u1 Z12 1)⟩,⟨(R u65 Z452 65),Z2093,Z3817,(R u65 Z452 65)⟩,⟨Z960,(R (R u109 Z2328 109) u125 125),Z4063,Z960⟩,⟨(R u18 Z1296 18),(R u127 (R u117 Z2834 117) 127),(R u18 Z1296 18),(R u18 Z1296 18)⟩⟩,⟨⟨Z139,(R u98 Z1826 98),Z3543,Z139⟩,⟨(R Z560 u79 79),(R u98 Z2160 98),Z3869,(R Z560 u79 79)⟩,⟨Z1063,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z4165,Z1063⟩,⟨Z1400,(R Z2911 u128 128),Z1400,Z1400⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R u34 Z1918 34),Z3637,(R (R Z270 u2 2) u22 22)⟩,⟨Z650,(R u48 Z2229 48),Z3929,Z650⟩,⟨Z1135,Z2647,Z1135,Z1135⟩,⟨Z1490,(R (R Z3016 u90 90) u114 114),Z1490,Z1490⟩⟩,⟨⟨Z400,(R u39 Z2014 39),Z3758,Z400⟩,⟨Z777,(R Z2272 u112 112),(R (R Z3975 u15 15) u79 79),Z777⟩,⟨(R u86 Z1212 86),(R (R u117 Z2748 117) u125 125),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z1536,Z3177,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3339,(R u65 Z28 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u109 Z2103 109),Z3829,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z964 u81 81) u84 84),(R u48 Z2343 48),Z4075,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u127 (R u117 Z2847 117) 127),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u98 Z1837 98),Z3578,(R (R Z188 u66 66) u84 84)⟩,⟨Z594,(R (R Z2191 u47 47) u59 59),Z3896,Z594⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2488,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1406,(R (R Z2959 u123 123) u125 125),Z1406,Z1406⟩⟩,⟨⟨Z300,(R u98 Z1937 98),Z3670,Z300⟩,⟨(R u109 Z654 109),(R u48 Z2236 48),(R (R Z3940 u15 15) u79 79),(R u109 Z654 109)⟩,⟨(R Z1177 u95 95),Z2681,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z1498 u125 125),(R (R Z3094 u59 59) u64 64),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨Z404,(R u39 Z2021 39),Z3763,Z404⟩,⟨(R u48 Z795 48),(R u109 Z2304 109),(R (R Z3980 u15 15) u79 79),(R u48 Z795 48)⟩,⟨(R u86 Z1223 86),Z2753,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u86 Z1546 86),(R u61 Z3185 61),(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1780,Z3452,(R u65 Z117 65)⟩,⟨Z532,(R u34 Z2122 34),Z3848,Z532⟩,⟨Z1023,(R u109 Z2362 109),Z4120,Z1023⟩,⟨Z1369,(R (R Z2883 u55 55) u64 64),Z1369,Z1369⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1841 98),Z3615,(R u1 Z206 1)⟩,⟨Z608,(R Z2217 u123 123),Z3902,Z608⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2615 u55 55) u59 59),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1430,Z2965,Z1430,Z1430⟩⟩,⟨⟨Z329,(R u98 Z1944 98),Z3686,Z329⟩,⟨Z694,Z2252,Z3955,Z694⟩,⟨Z1182,(R (R Z2697 u84 84) u114 114),Z1182,Z1182⟩,⟨Z1504,(R (R Z3118 u123 123) u128 128),Z1504,Z1504⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2058 u103 103) u112 112),Z3773,(R u65 Z434 65)⟩,⟨Z815,(R u109 Z2311 109),Z4046,Z815⟩,⟨(R Z1260 u17 17),(R u117 (R u86 Z2783 86) 117),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z1630 u31 31) u64 64),(R (R Z3224 u125 125) u128 128),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1794 u97 97) u103 103),Z3524,(R u65 Z127 65)⟩,⟨Z547,(R u98 Z2151 98),Z3860,Z547⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2374,Z4155,(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2906 u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),(R u117 (R u109 Z1886 109) 117),Z3619,(R u65 Z233 65)⟩,⟨Z615,(R Z2222 u123 123),Z3918,Z615⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z2641 u123 123),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),Z2997,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3721,(R (R Z351 u79 79) u103 103)⟩,⟨Z718,Z2259,(R (R Z3964 u15 15) u79 79),Z718⟩,⟨Z1192,(R u117 Z2736 117),Z1192,Z1192⟩,⟨Z1529,(R u63 (R u61 Z3125 61) 63),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z446 65),Z2064,Z3789,(R u65 Z446 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R u109 Z2323 109) u125 125),Z4054,(R (R Z827 u79 79) u112 112)⟩,⟨Z1280,Z2793,Z1280,Z1280⟩,⟨(R (R Z1654 u95 95) u128 128),(R u127 Z3260 127),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3333,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z483 u2 2),Z2094,Z3823,(R Z483 u2 2)⟩,⟨Z961,Z2329,Z4064,Z961⟩,⟨(R u18 Z1297 18),(R u127 Z2837 127),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z172,(R u98 Z1827 98),Z3561,Z172⟩,⟨(R Z561 u79 79),(R u98 Z2163 98),Z3875,(R Z561 u79 79)⟩,⟨(R u117 Z1064 117),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z4166,(R u117 Z1064 117)⟩,⟨Z1401,Z2912,Z1401,Z1401⟩⟩,⟨⟨(R u86 Z281 86),(R u34 Z1922 34),Z3639,(R u86 Z281 86)⟩,⟨(R u109 Z651 109),(R u48 Z2230 48),Z3934,(R u109 Z651 109)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2652,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3017 u90 90) u114 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z401,(R u48 (R u39 Z2016 39) 48),Z3760,Z401⟩,⟨(R u48 Z790 48),(R Z2274 u112 112),(R (R Z3977 u15 15) u79 79),(R u48 Z790 48)⟩,⟨Z1216,(R (R u117 Z2750 117) u125 125),Z1216,Z1216⟩,⟨(R u86 Z1540 86),(R u61 Z3182 61),(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1746,Z3375,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z512,Z2106,Z3830,Z512⟩,⟨(R (R Z965 u81 81) u84 84),(R u48 Z2344 48),Z4077,(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u127 Z2850 127),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1838 98),Z3579,(R (R Z190 u66 66) u84 84)⟩,⟨Z597,(R (R Z2193 u47 47) u59 59),(R (R Z3897 u15 15) u79 79),Z597⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1413,(R (R Z2960 u123 123) u125 125),Z1413,Z1413⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1938 98),Z3680,(R u39 Z310 39)⟩,⟨(R u109 Z663 109),(R u48 Z2240 48),Z3945,(R u109 Z663 109)⟩,⟨(R Z1179 u95 95),Z2690,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3096 u59 59) u64 64),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z405,(R u48 Z2031 48),Z3764,Z405⟩,⟨(R u48 Z796 48),(R u109 Z2306 109),Z4019,(R u48 Z796 48)⟩,⟨(R u86 Z1224 86),(R (R (R Z2778 u22 22) u50 50) u53 53),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z1606,(R u61 Z3187 61),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1781,Z3488,(R u65 Z118 65)⟩,⟨Z541,(R u34 Z2125 34),Z3849,Z541⟩,⟨(R (R (R Z1048 u17 17) u22 22) u53 53),(R u109 Z2363 109),Z4122,(R (R (R Z1048 u17 17) u22 22) u53 53)⟩,⟨Z1381,(R (R Z2884 u55 55) u64 64),Z1381,Z1381⟩⟩,⟨⟨(R u1 Z207 1),Z1850,Z3616,(R u1 Z207 1)⟩,⟨Z612,Z2218,Z3903,Z612⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2616 u55 55) u59 59),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1439,(R Z2990 u50 50),Z1439,Z1439⟩⟩,⟨⟨Z332,(R u98 Z1948 98),Z3688,Z332⟩,⟨Z695,Z2253,Z3959,Z695⟩,⟨Z1187,(R (R Z2699 u84 84) u114 114),Z1187,Z1187⟩,⟨Z1513,(R (R Z3119 u123 123) u128 128),Z1513,Z1513⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2059 u103 103) u112 112),Z3774,(R u65 Z440 65)⟩,⟨Z817,(R u109 Z2313 109),Z4048,Z817⟩,⟨Z1273,(R u117 Z2787 117),Z1273,Z1273⟩,⟨(R (R Z1631 u31 31) u64 64),(R (R Z3225 u125 125) u128 128),(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1795 u97 97) u103 103),Z3536,(R u65 Z128 65)⟩,⟨Z548,(R u98 Z2154 98),Z3861,Z548⟩,⟨(R u86 Z1057 86),Z2375,Z4156,(R u86 Z1057 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2907 u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),(R u117 (R u109 Z1898 109) 117),Z3620,(R u65 Z237 65)⟩,⟨Z616,Z2223,(R (R Z3919 u15 15) u79 79),Z616⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z2642 u123 123),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1447,Z3003,Z1447,Z1447⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3722,(R (R Z352 u79 79) u103 103)⟩,⟨Z720,Z2265,(R (R Z3965 u15 15) u79 79),Z720⟩,⟨Z1202,(R u117 Z2738 117),Z1202,Z1202⟩,⟨Z1530,(R u63 (R u61 Z3128 61) 63),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z447 65),Z2068,Z3791,(R u65 Z447 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R u109 Z2325 109) u125 125),Z4059,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u86 Z2794 86),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1735 98),Z3335,(R u65 Z24 65)⟩,⟨Z486,(R u109 Z2096 109),Z3826,Z486⟩,⟨Z962,(R u48 Z2341 48),Z4068,Z962⟩,⟨(R u18 Z1303 18),(R u127 Z2841 127),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z176,(R u98 Z1828 98),Z3572,Z176⟩,⟨Z565,Z2170,Z3881,Z565⟩,⟨(R u117 Z1065 117),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4167,(R u117 Z1065 117)⟩,⟨Z1403,Z2946,Z1403,Z1403⟩⟩,⟨⟨(R u86 Z287 86),(R u98 Z1932 98),Z3641,(R u86 Z287 86)⟩,⟨Z652,Z2233,Z3936,Z652⟩,⟨(R (R Z1153 u31 31) u55 55),Z2678,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3071,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z402,(R u48 (R u39 Z2019 39) 48),Z3761,Z402⟩,⟨(R u48 Z792 48),(R Z2275 u112 112),(R (R Z3978 u15 15) u79 79),(R u48 Z792 48)⟩,⟨Z1217,(R (R u117 Z2751 117) u125 125),Z1217,Z1217⟩,⟨(R u86 Z1541 86),(R u61 Z3183 61),(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u39 Z1751 39),Z3417,(R u1 Z99 1)⟩,⟨Z522,(R u109 Z2109 109),Z3831,Z522⟩,⟨(R (R Z966 u81 81) u84 84),(R u48 Z2345 48),Z4078,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2880 u55 55) u64 64),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z195 1),(R u98 Z1839 98),Z3613,(R u1 Z195 1)⟩,⟨Z603,(R (R Z2195 u47 47) u59 59),Z3900,Z603⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u117 Z2525 117),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1426,(R (R Z2961 u123 123) u125 125),Z1426,Z1426⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z1942 98),Z3683,(R u39 Z316 39)⟩,⟨(R u109 Z664 109),(R u48 Z2241 48),Z3946,(R u109 Z664 109)⟩,⟨(R Z1180 u95 95),(R (R Z2695 u84 84) u114 114),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1500,Z3112,Z1500,Z1500⟩⟩,⟨⟨(R u1 Z414 1),Z2053,Z3765,(R u1 Z414 1)⟩,⟨(R u48 Z797 48),(R u109 Z2307 109),Z4035,(R u48 Z797 48)⟩,⟨Z1228,(R u117 Z2781 117),Z1228,Z1228⟩,⟨(R (R Z1628 u31 31) u64 64),Z3222,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1782,Z3496,(R u65 Z125 65)⟩,⟨Z542,(R u34 Z2137 34),Z3854,Z542⟩,⟨(R u86 Z1051 86),(R u109 Z2364 109),Z4123,(R u86 Z1051 86)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2895,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z231 65),Z1852,Z3617,(R u65 Z231 65)⟩,⟨Z613,(R Z2219 u123 123),Z3916,Z613⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2619 u55 55) u59 59),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),Z2992,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3706,(R (R Z348 u79 79) u103 103)⟩,⟨Z701,Z2257,Z3960,Z701⟩,⟨Z1190,(R u117 Z2729 117),Z1190,Z1190⟩,⟨Z1516,(R (R Z3120 u123 123) u128 128),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z2061 u103 103) u112 112),Z3784,(R u65 Z441 65)⟩,⟨Z820,(R u109 Z2317 109),Z4049,Z820⟩,⟨Z1274,(R u117 (R u86 Z2788 86) 117),Z1274,Z1274⟩,⟨Z1646,(R (R Z3226 u125 125) u128 128),Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1798 u97 97) u103 103),Z3539,(R u65 Z129 65)⟩,⟨Z554,(R u98 Z2157 98),Z3863,Z554⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z2381 u112 112),Z4157,(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1394,(R Z2909 u128 128),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1910 34),Z3632,(R u65 Z238 65)⟩,⟨Z617,(R u48 Z2224 48),Z3923,Z617⟩,⟨(R u86 Z1126 86),(R Z2645 u123 123),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1478,(R (R Z3013 u90 90) u114 114),Z1478,Z1478⟩⟩,⟨⟨Z353,Z2011,Z3724,Z353⟩,⟨Z722,Z2269,(R (R Z3966 u15 15) u79 79),Z722⟩,⟨(R u86 Z1210 86),(R u117 Z2745 117),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u86 Z1534 86),(R u63 (R u61 Z3137 61) 63),(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2089 u33 33) u45 45),Z3792,(R u65 Z449 65)⟩,⟨Z917,(R (R u109 Z2326 109) u125 125),Z4061,Z917⟩,⟨(R (R Z1285 u81 81) u90 90),(R u86 Z2795 86),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3325,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1736 98),Z3337,(R u65 Z25 65)⟩,⟨Z498,(R u109 Z2102 109),Z3828,Z498⟩,⟨Z963,(R u48 Z2342 48),Z4073,Z963⟩,⟨Z1341,(R u127 (R u117 Z2843 117) 127),Z1341,Z1341⟩⟩,⟨⟨Z185,(R u98 Z1836 98),Z3577,Z185⟩,⟨Z588,Z2179,Z3895,Z588⟩,⟨(R u117 Z1069 117),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1404,Z2947,Z1404,Z1404⟩⟩,⟨⟨(R u86 Z293 86),(R u98 Z1936 98),Z3661,(R u86 Z293 86)⟩,⟨(R u109 Z653 109),(R u48 Z2235 48),Z3938,(R u109 Z653 109)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2679,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3092 u59 59) u64 64),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z403,(R u48 (R u39 Z2020 39) 48),Z3762,Z403⟩,⟨(R u48 Z793 48),(R u109 Z2303 109),(R (R Z3979 u15 15) u79 79),(R u48 Z793 48)⟩,⟨(R u86 Z1222 86),(R (R u117 Z2752 117) u125 125),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z1542,(R u61 Z3184 61),Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u39 Z1763 39),Z3439,(R u65 Z115 65)⟩,⟨Z528,(R Z2114 u97 97),Z3832,Z528⟩,⟨(R (R Z967 u81 81) u84 84),(R u109 Z2361 109),Z4118,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2881 u55 55) u64 64),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z201 1),(R u98 Z1840 98),Z3614,(R u1 Z201 1)⟩,⟨Z607,(R (R Z2196 u47 47) u59 59),Z3901,Z607⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1427,(R (R Z2964 u123 123) u125 125),Z1427,Z1427⟩⟩,⟨⟨(R u39 Z319 39),(R u98 Z1943 98),Z3684,(R u39 Z319 39)⟩,⟨(R Z665 u79 79),(R u48 Z2242 48),Z3950,(R Z665 u79 79)⟩,⟨(R Z1181 u95 95),(R (R Z2696 u84 84) u114 114),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1503,Z3113,Z1503,Z1503⟩⟩,⟨⟨(R u1 Z421 1),Z2056,Z3769,(R u1 Z421 1)⟩,⟨Z814,(R u109 Z2309 109),Z4044,Z814⟩,⟨Z1235,(R u117 Z2782 117),Z1235,Z1235⟩,⟨(R (R Z1629 u31 31) u64 64),Z3223,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1792,Z3517,(R u65 Z126 65)⟩,⟨Z546,(R u98 Z2145 98),Z3858,Z546⟩,⟨(R u86 Z1052 86),(R u109 Z2365 109),Z4154,(R u86 Z1052 86)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2898,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1877 u33 33) u45 45) u53 53),Z3618,(R u65 Z232 65)⟩,⟨Z614,(R Z2221 u123 123),Z3917,Z614⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2620 u55 55) u59 59),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z1442 u84 84) u90 90),Z2994,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3716,(R (R Z350 u79 79) u103 103)⟩,⟨Z713,Z2258,(R (R Z3963 u15 15) u79 79),Z713⟩,⟨Z1191,(R u117 Z2730 117),Z1191,Z1191⟩,⟨(R u86 Z1528 86),(R (R Z3122 u123 123) u128 128),(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2062 u103 103) u112 112),Z3787,(R u65 Z443 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R u109 Z2320 109),Z4050,(R (R Z825 u79 79) u112 112)⟩,⟨Z1277,(R u117 (R u86 Z2789 86) 117),Z1277,Z1277⟩,⟨Z1649,(R (R Z3227 u125 125) u128 128),Z1649,Z1649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1799,Z3542,(R u65 Z130 65)⟩,⟨(R Z559 u79 79),(R u98 Z2158 98),Z3866,(R Z559 u79 79)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u127 (R u109 Z2420 109) 127),Z4164,(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1398,(R Z2910 u128 128),Z1398,Z1398⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1911 34),Z3635,(R u65 Z239 65)⟩,⟨Z618,(R u48 Z2228 48),Z3925,Z618⟩,⟨Z1129,(R Z2646 u123 123),Z1129,Z1129⟩,⟨Z1479,(R (R Z3015 u90 90) u114 114),Z1479,Z1479⟩⟩,⟨⟨Z384,(R u48 (R u39 Z2013 39) 48),Z3756,Z384⟩,⟨Z723,(R Z2271 u112 112),(R (R Z3970 u15 15) u79 79),Z723⟩,⟨(R u86 Z1211 86),(R (R u117 Z2747 117) u125 125),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u86 Z1535 86),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨(R u65 Z450 65),(R u109 Z2091 109),Z3813,(R u65 Z450 65)⟩,⟨Z935,(R (R u109 Z2327 109) u125 125),Z4062,Z935⟩,⟨(R (R Z1286 u81 81) u90 90),(R u86 Z2799 86),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3327,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
