import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2457737 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369683030) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7084346957107568115856) (lf 972895731106496662) (lf 3522845)) (node (lf 14027202705) (lf 102816351084699) (lf 23623073880) (lf 3514795)) (node (lf 14698111123) (lf 56630687883271) (lf 129758144315562) (lf 113259898847256)) (node (lf 89464347826477860678582280) (lf 114363102478534) (lf 139104933028083) (lf 15704899690))) (node (node (node (lf 13355835527) (lf 15704342629) (lf 13355835527) (lf 13355835527)) (lf 7852171315) (lf 136903762043033) (lf 3359031)) (node (lf 14161436819) (lf 106115557187765) (lf 1908965) (lf 3285391)) (node (lf 1237135) (lf 5436416009) (lf 9298226494919463764140) (lf 10469531676)) (node (lf 129205167055019) (lf 132505178595529) (lf 1892567) (lf 16241279030))) (node (node (node (lf 13624254603) (lf 136355146301546) (lf 13624254603) (lf 13624254603)) (lf 1396146674501828630) (lf 120960977617050) (lf 3522881)) (node (lf 10268893331) (lf 9298010295745849426076) (lf 15504007335) (lf 3506553)) (node (lf 1466531) (lf 129206509478091) (lf 132507057856721) (lf 12483584058)) (node (lf 11879686315) (lf 102158438020455122562727954) (lf 1711436585663037532) (lf 12885450816))) (node (node (lf 113809185431687) (lf 136902151184565) (lf 105181121517887267174711324) (lf 3424599)) (node (lf 7969822186296669536392) (lf 680003) (lf 9150634525732254580904) (lf 105562780467216)) (node (lf 56628540153895) (lf 7315496973) (lf 16443662515) (lf 16241279011)) (node (lf 35737416572945) (lf 14832804051) (lf 3293443) (lf 16107044931)))) (node (node (node (node (lf 1204363) (lf 133055269191766) (lf 1204363) (lf 1204363)) (lf 63225878470707) (lf 8120901719) (lf 3260709)) (node (lf 3422740499) (lf 102816283967642) (lf 1859683) (lf 3228003)) (node (lf 120409073868947) (lf 113812943986823) (lf 68726792478797) (lf 126454038577176)) (node (lf 12416589993) (lf 113813011087502) (lf 139104933028053) (lf 16912859260))) (node (node (node (lf 7305658333200028598407) (lf 16241279077) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7852171285) (lf 1117012018962432152) (lf 3522871)) (node (lf 117108257235091) (lf 103916399665309) (lf 7047274595) (lf 3391859)) (node (lf 1581213) (lf 15638012103) (lf 925775) (lf 15369207836)) (node (lf 8633913991695816810658) (lf 941365585509941392) (lf 1693419988130267192) (lf 12482797626))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (lf 35737953558581) (lf 6241869909) (lf 3227973)) (node (lf 118207768879239) (lf 1441187618913452080) (lf 1908841) (lf 3375485)) (node (lf 10773348927599370633250) (lf 129206509461643) (lf 132506990739664) (lf 13825064995)) (node (lf 15906250925) (lf 120410953375891) (lf 139104664527069) (lf 15369502784))) (node (node (lf 11745222795) (lf 136901614182553) (lf 121510733389981) (lf 3359067)) (node (lf 50031738724379) (lf 1679561) (lf 7315742795) (lf 126453501706256)) (node (lf 127005338427527) (lf 15906480331) (lf 16309313715) (lf 16912449571)) (node (lf 97318524526737) (lf 16443449557) (lf 3514795) (lf 117661569302606)))) (node (node (node (node (lf 1105927) (lf 126458467762266) (lf 1105927) (lf 1105927)) (lf 102816485367955) (lf 8120901717) (lf 3309863)) (node (lf 10134659219) (lf 35738222026781) (lf 1053968771944571042) (lf 3211625)) (node (lf 10478164998020038606868) (lf 127007486173319) (lf 139104396091627) (lf 136349643374616)) (node (lf 8560118009301034123400) (lf 7583965263) (lf 9150688575524852891828) (lf 13825065014))) (node (node (node (lf 40134926016521) (lf 16913309820) (lf 40134926016521) (lf 40134926016521)) (lf 16443154611) (lf 1558296054712647706) (lf 3506491)) (node (lf 954848893111279762) (lf 139100906021021) (lf 6913024071) (lf 3277173)) (node (lf 12953297049) (lf 1663051) (lf 1648379043383132238) (lf 133051376877596)) (node (lf 3288703019) (lf 1728595) (lf 16712114361) (lf 12483076154))) (node (node (lf 24740957921293) (lf 66524279136281) (lf 68725718605853) (lf 3162439)) (node (lf 1253401) (lf 1441187618913452080) (lf 66528037642313) (lf 3506557)) (node (lf 1417385) (lf 1053962173263995018) (lf 1990771) (lf 14631067738)) (node (lf 97318524477583) (lf 1089990970954113170) (lf 139104597410012) (lf 133053792796736))) (node (node (lf 13892706439) (lf 33539064422427) (lf 1135028616763703500) (lf 3539291)) (node (lf 12550643867) (lf 1876173) (lf 7181459499) (lf 138548129792016)) (node (lf 1035923583015338118) (lf 15906611405) (lf 68727597867123) (lf 12886327360)) (node (lf 106114751783057) (lf 1540279456911474758) (lf 3522833) (lf 126457662455886)))) (node (node (node (node (lf 11208302727) (lf 136354072559706) (lf 11208302727) (lf 11208302727)) (lf 1089973376486105250) (lf 136903762043093) (lf 3326251)) (node (lf 12013723795) (lf 68723839311925) (lf 860261) (lf 3244397)) (node (lf 14832607389) (lf 1646665) (lf 139104127639725) (lf 11678220316)) (node (lf 96218878664843) (lf 5436416017) (lf 2040039) (lf 1876022))) (node (node (node (lf 2885787659) (lf 136354877866086) (lf 2885787659) (lf 2885787659)) (lf 16443220149) (lf 121510733439131) (lf 3408193)) (node (lf 30238247673863) (lf 139101174472861) (lf 15638257863) (lf 3375481)) (node (lf 417827) (lf 50033081278475) (lf 7584194609) (lf 1425571)) (node (lf 3288702989) (lf 63228026216531) (lf 1121530463204868280) (lf 131953878499386))) (node (node (lf 1171471) (lf 66524816023593) (lf 6241755165) (lf 3457357)) (node (lf 10330573028832560988180) (lf 12953526449) (lf 132506789404841) (lf 85771570872336)) (node (lf 1876141) (lf 6241787981) (lf 1666395641519685682) (lf 15704342563)) (node (lf 96768768655502) (lf 7852466261) (lf 1139544861982818492) (lf 14362001475))) (node (node (lf 44533509398537) (lf 1414163272302936090) (lf 1135028616360984732) (lf 3408225)) (node (lf 102814874558603) (lf 47834058006599) (lf 129207851638955) (lf 10200989720)) (node (lf 3825606697) (lf 5302214727) (lf 68727597867061) (lf 14631157850)) (node (lf 132503030833297) (lf 14430134471) (lf 3490073) (lf 136353267253326))))) (node (node (node (node (node (lf 1138823) (lf 126458199326806) (lf 1138823) (lf 1138823)) (lf 8855234388183685070992) (lf 1777753) (lf 3178789)) (node (lf 1204243) (lf 103366643826858) (lf 23623073872) (lf 3539297)) (node (lf 12550627467) (lf 98531217785703672605851654) (lf 129207784521898) (lf 117657945423896)) (node (lf 11879653543) (lf 936862535504150670) (lf 139104664576213) (lf 16107552880))) (node (node (node (lf 11208417415) (lf 15705350250) (lf 11208417415) (lf 11208417415)) (lf 4094107701) (lf 136903762026649) (lf 3408183)) (node (lf 7748434236364146507923) (lf 106115557187757) (lf 1941733) (lf 3342703)) (node (lf 10335993998) (lf 7047159881) (lf 9298240007367613317292) (lf 113260167282716)) (node (lf 129204361715851) (lf 114912858284177) (lf 136355684073686) (lf 16643981366))) (node (node (node (lf 10403045515) (lf 138554169589866) (lf 10403045515) (lf 10403045515)) (lf 1396146674501730326) (lf 120960977551514) (lf 3547567)) (node (lf 118207768879251) (lf 9298023808193998979228) (lf 127008828350631) (lf 3539321)) (node (lf 1859747) (lf 129207314784459) (lf 132507057856689) (lf 12885426211)) (node (lf 12684992683) (lf 120410953392339) (lf 1711436585663037500) (lf 113262583201856))) (node (node (lf 11745239183) (lf 136901614280857) (lf 139103053766869) (lf 3490135)) (node (lf 1269787) (lf 811075) (lf 9150666052578913616040) (lf 113259361976336)) (node (lf 10847144904496058220550) (lf 100344827939109294114947084) (lf 134706483716307) (lf 16241680498)) (node (lf 62126769446929) (lf 16443416787) (lf 3326211) (lf 16241279043)))) (node (node (node (node (lf 1335435) (lf 136353804124246) (lf 1335435) (lf 1335435)) (lf 63225610002451) (lf 5973401625) (lf 3309861)) (node (lf 5570224147) (lf 1548349) (lf 63229100089443) (lf 3309923)) (node (lf 120409073868939) (lf 127007083520135) (lf 68726792478765) (lf 128653061865496)) (node (lf 11879653513) (lf 1712209) (lf 139104933028021) (lf 12482723894))) (node (node (node (lf 13745036271623) (lf 16242221170) (lf 13745036271623) (lf 13745036271623)) (lf 12416622771) (lf 1794139) (lf 3359035)) (node (lf 117110136283283) (lf 139100906021045) (lf 57731273482279) (lf 3424627)) (node (lf 1253521) (lf 14564335817) (lf 876647) (lf 126454307012636)) (node (lf 8633859947400709554314) (lf 1080978823360118928) (lf 1693419988130136120) (lf 113262180548666))) (node (node (node (lf 13624369291) (lf 136355683172466) (lf 13624369291) (lf 13624369291)) (lf 35737953558569) (lf 6241869901) (lf 3260741)) (node (lf 14429642899) (lf 175926223011896) (lf 66528037642343) (lf 3391869)) (node (lf 1384611) (lf 129207314768011) (lf 132506990739632) (lf 13825761358)) (node (lf 15906349229) (lf 133605361344659) (lf 139104664527037) (lf 126456722931776))) (node (node (lf 13892706443) (lf 1116998273120764072) (lf 139103053766813) (lf 3391835)) (node (lf 50031738707979) (lf 1745097) (lf 7315742763) (lf 131951059927056)) (node (lf 783718705347707014) (lf 13758980237) (lf 16309182643) (lf 16912769148)) (node (lf 132503030849709) (lf 16443482325) (lf 3547567) (lf 119860592590926)))) (node (node (node (node (lf 2617319431) (lf 128657491050586) (lf 2617319431) (lf 2617319431)) (lf 133603213615283) (lf 8120901705) (lf 3457321)) (node (lf 10403094675) (lf 68723839311931) (lf 1089997568963535010) (lf 3228009)) (node (lf 10478164998020038606860) (lf 963883583378350214) (lf 132507057873101) (lf 138548666662936)) (node (lf 1400875) (lf 5436465169) (lf 9298262528114529304756) (lf 14362001462))) (node (node (node (lf 900803498022609030) (lf 128658296356966) (lf 900803498022609030) (lf 900803498022609030)) (lf 12685090997) (lf 1558296054712582170) (lf 3522875)) (node (lf 1237015) (lf 106115557138589) (lf 6912794663) (lf 3309941)) (node (lf 105563586494608) (lf 50033081294923) (lf 1974385) (lf 136349911810076)) (node (lf 3020251149) (lf 50033618231379) (lf 16712016089) (lf 15369453626))) (node (node (lf 42333143965709) (lf 35737953542169) (lf 8389369941) (lf 3342663)) (node (lf 48929945346057) (lf 106115557171377) (lf 108807456308923179341512744) (lf 3539325)) (node (lf 1482921) (lf 5436448843) (lf 64329148424243) (lf 1876131)) (node (lf 96218744414351) (lf 1744981) (lf 139104597409980) (lf 136352327729216))) (node (node (lf 113811198697607) (lf 32439015923739) (lf 995415378645057692) (lf 3244381)) (node (lf 14698127515) (lf 1876181) (lf 130307900334283) (lf 85772107743256)) (node (lf 3288670247) (lf 1695823) (lf 66528306159701) (lf 1425475)) (node (lf 132504104607919) (lf 1540279456911474710) (lf 3178773) (lf 128656685744206)))) (node (node (node (node (lf 13355786375) (lf 138553095848026) (lf 13355786375) (lf 13355786375)) (lf 1089970077883973778) (lf 119311441764505) (lf 3211569)) (node (lf 14161207443) (lf 35738221912093) (lf 893029) (lf 3309933)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 139104396091597) (lf 10469425180)) (node (lf 129204361732267) (lf 7583965201) (lf 2040023) (lf 15435874358))) (node (node (node (lf 5033271307) (lf 138553901154406) (lf 5033271307) (lf 5033271307)) (lf 9002857885867424759956) (lf 121510733373595) (lf 3440961)) (node (lf 47832447000599) (lf 139100905971869) (lf 15638257831) (lf 3408249)) (node (lf 811043) (lf 58829979607051) (lf 7584161873) (lf 442403)) (node (lf 7315267629) (lf 50033618214931) (lf 2072701) (lf 133053390143546))) (node (node (lf 43431850270731) (lf 66524816023577) (lf 8389369885) (lf 3162451)) (node (lf 10330573028832560988168) (lf 106115490054320) (lf 136905372803273) (lf 11678122000)) (node (lf 1876149) (lf 7315529805) (lf 1666395090623021106) (lf 15704809578)) (node (lf 96218677297294) (lf 5973385237) (lf 1139544861982818492) (lf 14630469699))) (node (node (lf 10035389090457605750796) (lf 1414162721943142426) (lf 6241853521) (lf 3440993)) (node (lf 120407060603019) (lf 56630687899719) (lf 129758144512202) (lf 102264782405656)) (node (lf 7046832169) (lf 114912858300615) (lf 112434528969722038816768052) (lf 1425509)) (node (lf 132504104607913) (lf 118211661586583) (lf 3522841) (lf 138552290541646))))) (node (node (node (node (node (lf 1204359) (lf 128657222615126) (lf 1204359) (lf 1204359)) (lf 8855301943827363070096) (lf 5973401685) (lf 3195173)) (node (lf 5570207763) (lf 103366643826842) (lf 23623041104) (lf 3162467)) (node (lf 14698111115) (lf 118211393167559) (lf 1941613) (lf 119856968712216)) (node (lf 12416524455) (lf 114363102478478) (lf 139104664576181) (lf 16241770610))) (node (node (node (lf 13355901063) (lf 16107044965) (lf 13355901063) (lf 13355901063)) (lf 3825639445) (lf 136903761928345) (lf 3424567)) (node (lf 1220629) (lf 106115557187741) (lf 2007269) (lf 3482023)) (node (lf 1286297) (lf 14027399367) (lf 925803) (lf 117658213859356)) (node (lf 129205167022219) (lf 132505178595473) (lf 2039929) (lf 16912449590))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 1396146124410372118) (lf 120410617757850) (lf 3178821)) (node (lf 10268893319) (lf 1581121) (lf 15503777959) (lf 3187075)) (node (lf 368681) (lf 129207314800843) (lf 132507057660081) (lf 12886237248)) (node (lf 15906218155) (lf 133605361361107) (lf 1711436585662906428) (lf 117660629778496))) (node (node (lf 13892722831) (lf 106115288604825) (lf 121510733455517) (lf 3539287)) (node (lf 32437539397643) (lf 630857) (lf 1925227) (lf 117657408552976)) (node (lf 96218610196615) (lf 14027432139) (lf 134706483716275) (lf 16643981347)) (node (lf 11216124826914660876304) (lf 14295916693) (lf 3350935) (lf 16643981379)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 92484965266054652776169490) (lf 66526426882121) (lf 3326245)) (node (lf 3422773267) (lf 35738222026805) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 8043618171440365453450) (lf 127008023109831) (lf 68726792233005) (lf 131951596797976)) (node (lf 15637815465) (lf 5436465229) (lf 139104664330421) (lf 12885426230))) (node (node (node (lf 22541666230281) (lf 16643981413) (lf 22541666230281) (lf 22541666230281)) (lf 12685058227) (lf 1558296054712647754) (lf 3391803)) (node (lf 117108525703317) (lf 103916399599773) (lf 7047274567) (lf 3506547)) (node (lf 1581209) (lf 15638077641) (lf 876623) (lf 128653330300956)) (node (lf 8633913990596238000266) (lf 1080978823360086160) (lf 1693419987324829752) (lf 117660227125306))) (node (node (node (lf 13624500363) (lf 138554706460786) (lf 13624500363) (lf 13624500363)) (lf 35737953558553) (lf 8389369947) (lf 3293509)) (node (lf 14429642887) (lf 175926223011888) (lf 66527500755017) (lf 3416479)) (node (lf 1417379) (lf 981897982156300426) (lf 132506990543024) (lf 14362001443)) (node (lf 97318524510375) (lf 981902380739747986) (lf 139104664395965) (lf 128655746220096))) (node (node (lf 113811198697611) (lf 1116994424494424216) (lf 139103053717661) (lf 3440987)) (node (lf 10537361555) (lf 1876169) (lf 59930564976683) (lf 133050571571216)) (node (lf 1035923583082487970) (lf 14832771277) (lf 1099011914909499570) (lf 1425462)) (node (lf 106114751783081) (lf 9003002018649834406036) (lf 3383707) (lf 13825253454)))) (node (node (node (node (lf 2617434119) (lf 131956025983066) (lf 2617434119) (lf 2617434119)) (lf 133603213598867) (lf 8120901657) (lf 3244331)) (node (lf 12013707411) (lf 68723570860077) (lf 1089999767986790562) (lf 3309929)) (node (lf 12684861595) (lf 1035941177416278150) (lf 132507057873069) (lf 10469269532)) (node (lf 10994736873683535806474) (lf 5436448785) (lf 9298276040562678857908) (lf 14630469686))) (node (node (node (lf 900812294652559497) (lf 131956831289446) (lf 900812294652559497) (lf 900812294652559497)) (lf 16443187381) (lf 1558295504352788506) (lf 3350935)) (node (lf 30238247673875) (lf 139101174472885) (lf 15638257891) (lf 3342709)) (node (lf 319523) (lf 58829979623499) (lf 7584194665) (lf 138548935098396)) (node (lf 7315234859) (lf 63227757764691) (lf 16712016057) (lf 126456320278586))) (node (node (lf 918828891648401546) (lf 66524816023605) (lf 6241820701) (lf 3162443)) (node (lf 48932092846103) (lf 12953559225) (lf 136905372803303) (lf 3383707)) (node (lf 1876137) (lf 7315497035) (lf 1666395641519816786) (lf 15435874339)) (node (lf 96768768688294) (lf 6241820755) (lf 139104597278908) (lf 138551351017536))) (node (node (lf 13892968591) (lf 1414163272303001642) (lf 1135028616763703452) (lf 3318163)) (node (lf 102814874558611) (lf 125358554317000) (lf 130307900334251) (lf 10939990040)) (node (lf 3825541159) (lf 5436465227) (lf 66528306159669) (lf 13825851470)) (node (lf 132503030849681) (lf 1540279456911376406) (lf 3277077) (lf 131955220676686)))) (node (node (node (node (lf 10134610055) (lf 15435874405) (lf 10134610055) (lf 10134610055)) (lf 1482805) (lf 136903762043081) (lf 3162419)) (node (lf 12013756563) (lf 68723839311917) (lf 958565) (lf 3342701)) (node (lf 1269911) (lf 5973352521) (lf 139104396091565) (lf 102265050841116)) (node (lf 129205167038635) (lf 132505178595533) (lf 1990887) (lf 15704342582))) (node (node (node (lf 2885902347) (lf 131957099724906) (lf 2885902347) (lf 2885902347)) (lf 31339772796951) (lf 120410684874907) (lf 3473729)) (node (lf 47832446984211) (lf 139100905906333) (lf 128108608413863) (lf 3424633)) (node (lf 1368227) (lf 99740291179273090748661770) (lf 7584161841) (lf 1335350)) (node (lf 7315365933) (lf 63227757748243) (lf 68727329366077) (lf 136351925076026))) (node (node (lf 43431850270727) (lf 66524279021593) (lf 68725718556701) (lf 3359063)) (node (lf 12416393367) (lf 581699) (lf 136905372803241) (lf 9664118800)) (node (lf 1026919682631073954) (lf 5436448781) (lf 16443662563) (lf 16107044899)) (node (lf 1450033) (lf 7852499029) (lf 3162371) (lf 15435874371))) (node (node (lf 10035389090457605750792) (lf 103916399648939) (lf 193520221225040) (lf 3473761)) (node (lf 120409073885339) (lf 56630687948871) (lf 129758144512170) (lf 105563317338136)) (node (lf 7046897705) (lf 114912858300559) (lf 112434676543674628493180980) (lf 1876142)) (node (lf 132503030800529) (lf 14430134423) (lf 3391773) (lf 119861129461846))))) (node (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 5973401673) (lf 3227941)) (node (lf 1812127763) (lf 103366643761306) (lf 193520221225040) (lf 3195235)) (node (lf 14698373275) (lf 127007486189767) (lf 68727060930667) (lf 15369175064)) (node (lf 15637749927) (lf 114363102445710) (lf 134706483601589) (lf 16644423800))) (node (node (node (lf 13356032135) (lf 16108003440) (lf 13356032135) (lf 13356032135)) (lf 7852204085) (lf 977398781112287384) (lf 3506487)) (node (lf 10182981059645284720658) (lf 139101174472891) (lf 1892455) (lf 3359091)) (node (lf 1286289) (lf 14564270279) (lf 925799) (lf 119857237147676)) (node (lf 6862972516324592599178) (lf 132505178546321) (lf 1693419988130267224) (lf 105565599039546))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 1515577) (lf 1810525) (lf 3195205)) (node (lf 14429659287) (lf 35738222010417) (lf 1044962122311188646) (lf 3219847)) (node (lf 434221) (lf 120410416439435) (lf 132506789224625) (lf 1335363)) (node (lf 12685025453) (lf 120410819158163) (lf 1711436585126035516) (lf 119859653066816))) (node (node (lf 113811198713999) (lf 136902151184553) (lf 139103053766861) (lf 3211609)) (node (lf 50029725442059) (lf 11953940565911115726914) (lf 7315742819) (lf 119856431841296)) (node (lf 127005338443943) (lf 14832738507) (lf 16309313747) (lf 16644333688)) (node (lf 106114751783085) (lf 14832836821) (lf 3449251) (lf 16912449603)))) (node (node (node (node (lf 89070240874630) (lf 15369715802) (lf 89070240874630) (lf 89070240874630)) (lf 92487031301390908245950482) (lf 66526426882073) (lf 3162407)) (node (lf 5570256915) (lf 35738222026797) (lf 133606435250403) (lf 3178857)) (node (lf 1286173) (lf 118211393151111) (lf 110016382146554406048989228) (lf 133051108442136)) (node (lf 15637881001) (lf 5436465225) (lf 9298276040563618513076) (lf 548918))) (node (node (node (lf 40133852274697) (lf 16644874360) (lf 40133852274697) (lf 40133852274697)) (lf 12148170901) (lf 12765561280206010400794) (lf 3440955)) (node (lf 117110136316053) (lf 139100906021037) (lf 7047274535) (lf 3539315)) (node (lf 1581201) (lf 15638143177) (lf 843855) (lf 131951865233436)) (node (lf 1417261) (lf 1080978823225868432) (lf 16712114409) (lf 119859250413626))) (node (node (node (lf 15944059559947) (lf 138555109113976) (lf 15944059559947) (lf 15944059559947)) (lf 66524816023607) (lf 6241869853) (lf 3342661)) (node (lf 963853893275631750) (lf 175926222979120) (lf 66527500754985) (lf 3441021)) (node (lf 1482915) (lf 1053955576194228362) (lf 132506722107568) (lf 14362632278)) (node (lf 97318524510351) (lf 1089988771796639890) (lf 139104127525053) (lf 131954281152576))) (node (node (lf 11745222791) (lf 1531963) (lf 139103053652125) (lf 3490139)) (node (lf 10537361547) (lf 1745101) (lf 7181459531) (lf 136349106503696)) (node (lf 1035920284480454790) (lf 15906513101) (lf 2007157) (lf 12483674170)) (node (lf 132503030849705) (lf 1761367) (lf 3457297) (lf 15369617486)))) (node (node (node (node (lf 4764917767) (lf 133055537627226) (lf 4764917767) (lf 4764917767)) (lf 837768498751226002) (lf 103972048106303450790821912) (lf 3309867)) (node (lf 10403111059) (lf 68723570860061) (lf 827491) (lf 3342697)) (node (lf 14832345243) (lf 1035945575462789254) (lf 139104127639757) (lf 10940022812)) (node (lf 102816082665643) (lf 7583965257) (lf 2040051) (lf 827446))) (node (node (node (lf 1812045835) (lf 133056342933606) (lf 1812045835) (lf 1812045835)) (lf 12685058197) (lf 121510733439179) (lf 3375425)) (node (lf 47830433718291) (lf 139101174472877) (lf 128108608643239) (lf 3252619)) (node (lf 352291) (lf 58829979639883) (lf 7584194641) (lf 1425443)) (node (lf 4094042157) (lf 63228026200147) (lf 136905641238745) (lf 128655343566906))) (node (node (lf 918828892453707914) (lf 66524279119897) (lf 8389369933) (lf 3342667)) (node (lf 48932092846101) (lf 12953559217) (lf 132506789404873) (lf 83572547584016)) (node (lf 1482925) (lf 5167996941) (lf 1666395641519816754) (lf 15436374118)) (node (lf 96768768688270) (lf 7852433491) (lf 139104060407996) (lf 13825065027))) (node (node (lf 44533509398541) (lf 1414163272303001626) (lf 1135028616763637916) (lf 3375457)) (node (lf 120407060603027) (lf 1630279) (lf 130307900137643) (lf 11678187544)) (node (lf 7046766631) (lf 5436465223) (lf 68727597867093) (lf 14362722390)) (node (lf 132504104607917) (lf 1540278906820018198) (lf 3293461) (lf 133054732320846)))) (node (node (node (node (lf 11208351879) (lf 15436914790) (lf 11208351879) (lf 11208351879)) (lf 3825639475) (lf 119311441666201) (lf 3326259)) (node (lf 14161240211) (lf 68723839311901) (lf 1876195) (lf 3211631)) (node (lf 1269903) (lf 7047094345) (lf 8855504637150434525356) (lf 105563585773596)) (node (lf 102816082649227) (lf 114912858316945) (lf 1990871) (lf 16107044918))) (node (node (node (lf 5033385995) (lf 133056611369066) (lf 5033385995) (lf 5033385995)) (lf 1396146674501828646) (lf 120960977617098) (lf 3506497)) (node (lf 47832446984199) (lf 7084401006900703232156) (lf 15504007367) (lf 3449251)) (node (lf 1400995) (lf 120410416455883) (lf 7583965233) (lf 12482723875)) (node (lf 7315234829) (lf 102157552558725185994768402) (lf 68727329235005) (lf 138550948364346))) (node (node (lf 113809185431691) (lf 106115288703129) (lf 68725718491165) (lf 3408215)) (node (lf 14563877015) (lf 614467) (lf 132506789159081) (lf 102264245534736)) (node (lf 1368103) (lf 7315628109) (lf 16443662547) (lf 16107462768)) (node (lf 35737416605713) (lf 14564368595) (lf 3187075) (lf 15704342595))) (node (node (lf 11879456911) (lf 103916399583387) (lf 193520221225040) (lf 3490145)) (node (lf 12550627475) (lf 47834057990151) (lf 1062978719843958954) (lf 10201096216)) (node (lf 7046766601) (lf 114912858267791) (lf 112434676557187076642734132) (lf 15436464230)) (node (lf 132504104607889) (lf 14430036119) (lf 3490077) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214636d81e30ee1 0x214e29385290fe1 0xe1242ac32b05e9 0x1e0a42bc389064a) (w 0x1c2242cc77f0a4e 0x1b5431b485b882a 0x211c20a870c90bb 0x21861cf838490bf)) (q (w 0x20e2320c5eb0c81 0x1afc35e485b90b6 0x16a4432c63b10c7 0x107c17a4867859e) (w 0x21a635f867a883f 0x21b6242886b8d7a 0x132c2d3486f8b56 0x21ce36a86b890e3))) (q (q (w 0x18aa43ac6d50ced 0x21de33b862b8daa 0x21e641a839b0dd1 0x52432686750c15) (w 0x188243ec2e710f7 0xd1421f487390e6 0xe7c1d182f490ff 0x22060d081da873f)) (q (w 0x1cba441c0e3050d 0x1212442c815089e 0xe22443c2cf0a7e 0xa44397488985ee) (w 0x22361cd84849117 0x20d2447c07503b1 0x1c92448c5250a56 0x1ff4381844f024a)))) (q (q (q (w 0x12142418409082a 0x50410a800e9127 0x180c362861c912b 0x8fa107c149041e) (w 0x12f4270461d849e 0xa4c16448978652 0xc541ce82f49133 0x7142e94315864a)) (q (w 0x18ac31b489b8386 0x227e2888548913b 0x13ea450c4d50a95 0x97c0ae48a38a22) (w 0x1b2c3668678914b 0x22a63a7800e914f 0x22ae3b680750f21 0x1cf4456c069001d))) (q (q (w 0x22b43c448af8eda 0x1a0433f48ad8ed6 0x120c459c63f1163 0x179e2f38624916b) (w 0x189636586cd0c71 0x3ec00748b7859a 0x1b5433448b981ee 0x18c245ec6771177)) (q (w 0x1b3431648bf8bd2 0x22fe45f866e8c5b 0x22e63a088b90f5d 0x3e43a8c751001d) (w 0x22e645c80fd01ea 0xb32460c8bb0d91 0x1dac00748c3916a 0x231e3a2800e918b))))) (q (q (q (q (w 0x18223a0c741001d 0x29c0a485f50d42 0x182613288a48beb 0x2296233833f0885) (w 0x3a20dc41b083d 0x414007441f8ea6 0x1b5431047538202 0x232e43285aa9193)) (q (w 0x90c466c8c90c6d 0x17a62f48626919f 0x234625184a50ba1 0x1972469c6bf0cc1) (w 0x235e35c88d58daa 0x202a39ec73d001d 0x23663e28793049e 0x1e8a46dc46705e9))) (q (q (w 0x19da46ec7930812 0x1b3436548df91aa 0x238e03a812291c3 0x1ddc15081ed02b9) (w 0x71c3d688010e9e 0x20c43b5860891cb 0x75a473c2a3054e 0x1d3c0ae48e980ea)) (q (w 0x1914173474f9002 0x4fc0a0828291d7 0x128c25285d291db 0x1826476860911df) (w 0x1dae418876b02b9 0x182612f82650c12 0x17960a485e50c19 0x1836173822510f5)))) (q (q (q (w 0x110243dc3470885 0xa9c14248ed8136 0x23ce45982cc91e3 0x1d4247ac1070245) (w 0x23de083810301fe 0x48a47cc1a103a9 0x23f608188fb80d2 0xb6a47fc1a10a01)) (q (w 0x18b4311490183e6 0x241624784fc9207 0xe1a335c6cd0cd5 0x7cc4244907860a) (w 0x135440149098f12 0x146c2a6490b900e 0x243e1a3843e921b 0x1cd2488c3b91021))) (q (q (w 0x1caa489c2930522 0x1eea48ac7b50522 0x1e2248bc7310522 0x210a48cc719053e) (w 0x3a48dc72d053e 0x14bc401491d8e72 0x1d2c007491f8fd2 0x1b40cf81d68e97)) (q (w 0xc5618a854e9243 0x15342a5832d09c1 0x14ac293883c9247 0xcac197854e924b) (w 0x1e0c2928780924f 0x1ddc20487869253 0x70c0e585009257 0x128c1b78522925b)))))) (q (q (q (q (q (w 0xbac17783ae925f 0x24ce18883869263 0x24d60a8815704d9 0xd42355c6bf0d55) (w 0xe1c49bc38906ca 0x24ee36a86a69273 0x153c2a5836f0a41 0x9aa49ec155031e)) (q (w 0xd3a135c15102ae 0x24fe220844506ce 0x6140b6494180ea 0x171431282ca82db) (w 0x251610382829287 0x121a4a3c30f0711 0x4b4136448790d6 0x334065800e9293))) (q (q (w 0x148625185209297 0x25362d0859f106d 0x200c4a7c59d1011 0x8cc1424951929a) (w 0x238435d49538456 0x255e198888892ab 0x17724acc6370595 0x13242d4495b8d8a)) (q (w 0x257e2b985aa92bb 0x153a4b0c4150b55 0x1b34354496386fa 0x15c42cc880a8d53) (w 0x25964a8880d1006 0x1a9e2f686a70aad 0x1c0a4b3c637040e 0x16844054969825a)))) (q (q (q (w 0x166c401496b9072 0x1f324b5c96b0b32 0x20224b6c841049e 0x202a4b7c5970b36) (w 0x25c64b7884b0b3e 0x25ce3c9859f0f41 0x17762ef85dd0001 0x33a2efc325062d)) (q (w 0x48c4bac0030012 0x25e6012838692ef 0x23b608088ed0245 0x9124bdc5710ab1) (w 0x16b24bec2751206 0xe12439c24310e6 0x6b22efc3890bbe 0x76c0ec897f8382))) (q (q (w 0x260e1f084789303 0x261609e813f03b5 0x93c38849819302 0x227413c4987849a) (w 0x7ec16082da9313 0x1dc24c5c15102a6 0x11024c6c76d049e 0xe8417a498f820e)) (q (w 0xdc41c085231323 0x111422183f90786 0x17ae2f586329327 0x1fe2319c5710b89) (w 0x25824cac7e90b36 0x1054243896184a2 0x265e0598122890f 0x124a4a3c075128d))))) (q (q (q (q (w 0x1b224ccc143093e 0x12c281499b8c56 0x141427e499d8092 0x26861a28388933f) (w 0x140c27d81c51325 0x16842cf8999068a 0x153419683a89327 0x11c28149a38a96)) (q (w 0x93c16749a5808a 0x26a643585ac934f 0x76a4d5c51109f9 0x7624d6c15f0326) (w 0xfac23949af804e 0x75a4d9c5d71363 0x26cc2e949b58342 0x240e481823e9367))) (q (q (w 0x1e4a4dbc5110ba1 0x26ee3d189b98b36 0x124a4dec2090ab5 0xeba4dfc5990b2e) (w 0x27061c48385060a 0x10fc46dc46311b5 0x27163a984449387 0x271e08483c90889)) (q (w 0x272620d80c30801 0x11024e5c56f0ba9 0xc1446d49cd8212 0x75a4e7c389087e) (w 0x75a4e8c1c50392 0x175c4e9c1c3038e 0x60c0eb49d593a2 0x60c011816e93af)))) (q (q (q (w 0x273a4ecc1d703b6 0xfe40828101083e 0xfe618783ff0246 0x107e4c0804903b5) (w 0x273e00789850e71 0x25a24edc20904ed 0x10fa4b4c8d904a2 0x85a4eec463078a)) (q (w 0x85e2ea856d045a 0xe1a4efc3e3079d 0x151428f49e18742 0x279626b854893c7) (w 0x153a4f3c5050a91 0xfac2eb49e983ba 0x196e362865a93d7 0xefe17383bf0c8a))) (q (q (w 0x1fea32ac6c50ca9 0x1d448e49ed8ae2 0x132426349ef80e2 0x27ce15385d493e3) (w 0x1f4a4fac8510f05 0x8c09149f784a2 0x12c09149f980e2 0x27f621e812293f7)) (q (w 0x1c7a4ffc30d0711 0x1d41c24a01852e 0x281601383889407 0x1382503c1010245) (w 0x28262a4854d031a 0x1f4a505c32705e9 0xf8417a4a0d8b32 0x284620785aa941f))))))) (q (q (q (q (q (q (w 0x76a3a2c7451295 0x1d41c4494b8346 0x1bd637a800e9427 0x17b62f686c90b8d) (w 0xb9c000895b0c89 0x173411c85948c8b 0x52e0a5800e8b2b 0x1c921f4c3e90ba1)) (q (w 0x12424adc7fd01d2 0x23cc2404491893e 0x11d4177847691e7 0x119c1a1844288eb) (w 0x28561a2838088ef 0x110250bc5d50f11 0x9e250cc44506ce 0x130c4cc4a1b852e))) (q (q (w 0xb412e80da943b 0x167c2d08492805b 0xccc19c864484bb 0x124e0e585d08673) (w 0xb2a50fc29f0595 0x41c14248cb9196 0x10b42f686689443 0x111427c82888bdb)) (q (w 0x7ec2a54a23820e 0x289e26a854e944b 0xfd4514c8df0909 0xeec1d986449457) (w 0x28b6264854e8767 0x96c16785ad03ba 0x8c411c8282945f 0x105443685ac9463)))) (q (q (q (w 0x1134219486d8996 0x275e4eb81da9467 0x28d602580430709 0x10c451bc8bd0901) (w 0x155434086ac9473 0x18d432b4a3b8cde 0x28f6000833d0bc6 0xd0451fc51709f5)) (q (w 0x17a62f486629483 0x1bda521c5110f11 0x1e0a522c4230176 0x21a42404a439486) (w 0xe3c24248698cc2 0x292608d8718948f 0x292e44a81c5034d 0x113c3c482b10e31))) (q (q (w 0x113450b8a4d889a 0x193c1734a17888e 0x1b3433c84808c9f 0x11342e08a4f8d96) (w 0x11341c88a4294a3 0x2922521c481090a 0x12bc1214a49852e 0x21d43104a538b52)) (q (w 0x21d603581228c43 0xb2c312c6250b8d 0x229c2e04a558526 0x160c3c4844d08fa) (w 0x1145254a578ade 0x1dc2525c5690a06 0xa4c38c8a598252 0x296e141876f052e))))) (q (q (q (q (w 0x1a0436885c70516 0x1e24226847d0cfe 0x13d403283af0a22 0x24ac52b8a4b0ada) (w 0xe2417785050e72 0x165c18b83810716 0x198a525c7790b3e 0x14bc3ba46638d02)) (q (w 0x27143bf8a4b14af 0x141452849c58e72 0x1de42c187890ade 0x292e2cb859f1256) (w 0x29463418641143d 0x12043b8898d0e32 0x113452ec12d024a 0x29862cb878714bf))) (q (q (w 0x298e3c4851110b1 0x165c2cf842914c2 0x298609687708853 0x94452a8a5908e9) (w 0x2543b786f707da 0xd24007889514be 0x16ec226852f0eea 0x1db43bf85050e72)) (q (w 0x15b43bc85970f0e 0x10a453184f31496 0x18a2214c9c50ef2 0x24ac21446298c86) (w 0x1d4a214c5970b3e 0xd1452b47538e72 0x1dfc4e2842914ab 0xe1401083808853)))) (q (q (q (w 0x296614b8276938b 0x1dd452fc52f0efd 0xfac525843f068a 0x48c01283889497) (w 0x140c0d3828113de 0x1400187390ad2 0x15b427a8a5a94c7 0x1b442e3828b14c6)) (q (w 0xe2c23e867f0d02 0x11342978775138a 0x216428885150f12 0x10a4525877f0a0a) (w 0x167c2cb892b0ef2 0x285c10b878894b7 0x85e39c8447089a 0x171c519828b1105))) (q (q (w 0x1a0436a86d10cd2 0x1de4240867f0cee 0x220e2cf85971256 0x19a438c80e91465) (w 0x120433b86d50252 0x16b4257861c94c7 0x1b2c36686bb0c46 0x1dc44c682930b8e)) (q (w 0x1e24441876f14c6 0x81c10b88590a22 0xcc427984f70ada 0x1dfc282892b14b6) (w 0x165c3c3876d000a 0x167c3bc84291496 0x140c14081a6842f 0xa0c3b746cb8ad2)))))) (q (q (q (q (q (w 0x296e14582971107 0x19fc34086d10b8d 0x27141c5847d14c7 0x296c52b843f088e) (w 0x1454365856d09ea 0x1e2438c892b10b2 0x111421f89dd08ca 0xc3bf85050e72)) (q (w 0x10a452585970b3e 0x1dfc10b8a55042e 0x271418b42178b3a 0x144c42c44298702) (w 0x16743be821705ea 0xa2c1498882842f 0x1b5433b8a428d97 0x1dd417e83f10cba))) (q (q (w 0x193433a86b29107 0xfca2bec2e70afa 0xb9a4eec67b11a6 0x8e414246498c92) (w 0x292e2ce88589487 0x10b41c583310851 0x1afc33b866d08fa 0x198632e86610daa)) (q (w 0xfcc05d8a5d0ded 0x11343bb876d0cc2 0x1ddc3bf892b1106 0xbd41e287790f0e) (w 0x292c28885130f12 0xec42ce859f0b2e 0x10ca10bc77d042e 0x24643b8488381c6)))) (q (q (q (w 0x296e46f847c94ab 0x19341734a5d87ea 0x299643585a68c9b 0x174c223856f08fa) (w 0x26341654a678bae 0x29ae166877094d3 0x19a2337c6810cdd 0x29a43b8466990ba)) (q (w 0x29a623185d090bb 0xd32528ca510901 0x29b627e84fb009a 0x29be226867b0901) (w 0x572538c5d10f11 0x29ce512854b03ee 0x77453ac4c90a95 0x1dc44c682cf0b5a))) (q (q (w 0x29e609686f694ef 0x29e253dc76d0176 0x12b453ec5ad04a2 0x19743b68a7b07ea) (w 0x1b0453b86770daa 0x11f433f86810c7e 0x1dfc3bb838b089a 0x24ac42c877d1412)) (q (w 0x85c2cb87870b3e 0x1b562648a7c8cbb 0xadc15a815d144a 0x1a0431f86c114ee) (w 0x1744223847d0cfe 0xe2c32e87890ba6 0x1df439c88591412 0x24ac3c3876d042e))))) (q (q (q (q (w 0x1dba32ec59f0b2e 0x1a043188a231436 0x64c2b480e30cfe 0x13ec222847d0e32) (w 0xd1422384650a02 0x1e2452f877510fe 0x2164504838b14d2 0x1df4495865d0ef2)) (q (w 0x19762cf8597042e 0x2164504839d14ad 0x85c3be865d05ea 0x1e2232ec5970efe) (w 0xbd43bc858314de 0x14a43ba8341068a 0x1df443886bd0d7e 0x29cc4c6467f8ade))) (q (q (w 0x1af42d385ab0992 0xd143bc8a6f0d7e 0x161c2c1878914ae 0x1e0c504836505ea) (w 0x157427d892b0cfe 0x1df439c865d0ade 0x165c3c3877f042e 0x13242d3465d8b3e)) (q (w 0x19762ce865c8cff 0x232a35ec4d50a91 0x93416746bf84b6 0x12460a184908e73) (w 0x5c20b5c13d02d5 0x12942c84171827a 0x164e25285928b23 0x86a24ac1430929)))) (q (q (q (w 0x4fc0d3421b8282 0x6a609f81a8834f 0x6aa0d6c13f0359 0x4f40b741ab827e) (w 0x21c6250889682df 0x8622c7c4a50b1d 0x128c28f42198282 0x138e25084e28a3f)) (q (w 0x1382291c4a30a45 0xb144fa44e18942 0x27be03589ee912f 0x26fa0b6c13d02d9) (w 0x4fc4bf49bf8286 0x16561f5859492ff 0x65212ec14304b9 0x12642694195826e))) (q (q (w 0xcf616f833c89a7 0x15ea2bfc49d0afd 0x4e4106457b893a 0x143e24d850e841b) (w 0x58a1e0c2e10781 0xb741814163826a 0x123609d848c8607 0x252a4f1c4a313c5)) (q (w 0x239c304494b80d2 0x239e4b4880a8c13 0x83a4b4c98513b1 0xb7c51e420f8272) (w 0xce616f8338930b 0x21d9c2e10765 0x178c00045e18bc2 0x178e30181488003)))))))) (q (q (q (q (q (q (q (w 0x522301c6050291 0x182c0a446058c0e 0x60630981808293 0xb9a303c64705cd) (w 0x19641b142e78c96 0x182e34f853086c7 0x17f2298c6a30a61 0x1a942f745fd8d9a)) (q (w 0x60635281808bdf 0x17e21b1c6a506c5 0x1a042ff45f98d02 0x17c632185f08bff) (w 0x18022fdc6430bf5 0x1b1434246018c86 0x190e36286508c27 0x1a1a307c6c50c1d))) (q (q (w 0x1b1c30146478d8e 0x181e36386068c07 0x1a4a325c6b70d11 0x1adc30246518d6e) (w 0x192635b86488c0b 0x17da173c6a105cd 0x19d42f045f78cea 0x193633a864c8bc3)) (q (w 0x187a30cc6350c31 0x18d4000461f8c6a 0x4f609e800e8003 0x3a0a7c14f001d) (w 0x4fc00741438286 0x5060a0800e827f 0x3a0a6c14d001d 0x1d5c00746358e8e)))) (q (q (q (w 0x19d63b1800e8cb3 0x3a340c75f001d 0x1d9c00746858e2e 0x3e3ad800e8d0f) (w 0x572003c00702b9 0x340ae400b8016 0x125c171848c801b 0x123624f849482bb)) (q (w 0x165224ac18710e1 0xdbc4f14595894a 0x1a4e17b83808d13 0x296234fc0270279) (w 0x266c2e146a181d2 0x2c00381408d47 0x1ade14882ca8d4b 0x1b1626684cf10f9))) (q (q (w 0xa2414281c30355 0x1b36004809f0d8f 0x1c5e2d588d707e5 0xd423a3c33f0851) (w 0x1d5e1c38381008e 0x15242a781c90a41 0x1d7e07882848eb7 0x1d8e2e388c10865)) (q (w 0x1d9e14b845101d2 0x16b2438c0450355 0x2306167887d90ca 0x15342a481dd0992) (w 0x34003891c91af 0x1408649d98016 0x27d615385d693c7 0x1c6414980fd0edd))))) (q (q (q (q (w 0x170250dca1f0596 0x2ec38b4a238a0a 0xa0c07f821a8e2f 0x99c4ec4a3d850e) (w 0xe1a52bc77d04c2 0x29660238003062e 0x10c2537c42906a2 0x17143508a738aa6)) (q (w 0xa7c45b85c494f7 0x148a45bc57108a2 0x13ec2818a7d838a 0x2a0605d83f294ff) (w 0x1c5a541c01f0279 0x2a163b6871784a2 0x1dfa543c51114d9 0x193434d4a898b42))) (q (q (w 0x2a360de8a8b8a1e 0x2a3e301869109a5 0x2a461f884b10aa9 0x10f451a89c51239) (w 0x2724064891c946b 0x2a4e14988ca9393 0x29fa54ac5890ba1 0x14542a54a7f868a)) (q (w 0x11440748a7a952f 0x15bc2b88a7094f7 0x2a6611c85d694e3 0x10b254dc2390b21) (w 0x13242a44a3b9476 0x174454d85d6953b 0x2a7e1b384fa9537 0x2762550c1dd0599)))) (q (q (q (w 0x29342eb49d98efa 0x7f41d44a4d888e 0x2a8e26c854b0a92 0x19e41f8837708f9) (w 0x2a96336866b11a6 0xde423e88df07e1 0x2a96552842d06ea 0xbbc15e8aa313b1)) (q (w 0x5f42694aa38b1a 0x2aa651289d8954f 0xbd2552c3b91549 0x2a22555c46d08de) (w 0xf9c1f44a898a5e 0x2ab60fc89d887d3 0x141c2e04aaf83fa 0x17140de850e8a0f))) (q (q (w 0x1a642874ab18b82 0x2ad62d08a089567 0x169c2e084c913cd 0x2ae6544892a956f) (w 0x2956092812d14a9 0x2ae45528a890eed 0x134c1728ab0954b 0x88c2f286970d3a)) (q (w 0x169c2d581bd02fa 0x238443185c10b8a 0x2aee23e86790cf6 0x2af622781250e31) (w 0x17442eb82eb1545 0x1dfc3c085111536 0x1e2438c852f0a5a 0x2a94223844d089e)))))) (q (q (q (q (q (w 0xdcc2a885290f06 0xca419285489547 0x1534196854a954b 0x1e142ce8a5e957f) (w 0xea2551caa31583 0xbbc2a4854b155e 0x169c2648a9b05d6 0x175c2e8856f0472)) (q (w 0x9640a44aaf8f0e 0xb34167821d0536 0x7fc0fe877113b2 0x7f639b877b03ba) (w 0x15641f9823d0ed9 0xfd404583c083ff 0xda41a7408b87e2 0xf0607984428537))) (q (q (w 0x2b0e07d834b0885 0x1df417a83c50cb9 0x1b6c0fc81fc958b 0x12141c583930a9a) (w 0x1924326867308c2 0x11020fcc7730ef6 0x116438c81fd81e6 0x19044588a4703f2)) (q (w 0x2abc1f186c30d82 0x1e2428885d11536 0x24ac223878706e6 0x2a9c2d541f98ef2) (w 0x8243b644618b4e 0xec422080fd0ede 0x1ae449d85570aaa 0x1a44345815d08c2)))) (q (q (q (w 0x1dcc3bd86070c9a 0x15c422b8533088e 0x19ce296845b0e32 0x1ddc1f883b103f9) (w 0xe3c17c8a291256 0x24ac3bb84470ce6 0x116c38c87870f0a 0x1e043bc859d03f2)) (q (w 0x2a8c297877f0a5a 0x181c348846083f3 0x14442ce8a9a83fb 0x7e41e984530f12) (w 0x14bc3bf852d0f02 0x14a43c141f9888e 0xd0c27d41f983f2 0x2a240fc46738a26))) (q (q (w 0xf2407d891c83f3 0x2632348c43f0886 0x4c43b84a478262 0x1aec4708ab08263) (w 0x15c432481fd0d32 0x118432886988c93 0x235447086b91562 0x19241da83f10cbe)) (q (w 0x14bc1bb838f071a 0x15c455d85710a5a 0x2ab21dac52d0a5e 0x227c2a686db09b2) (w 0x22c423e838b0726 0x2abc54d858d0d82 0xed43c48511136e 0x14bc296877f0f02))))) (q (q (q (q (w 0xdcc39b87730ef6 0x1ddc2a887830f0e 0x2aa2324c1f90a52 0x71c4798771056a) (w 0x2328c1dd0516 0xef403d805d00b6 0x1a5c2f281ff00a2 0x16ac230821d02fa)) (q (w 0x299c2e9856f0b22 0x235449d88630ca2 0x1a0c33b867b0be2 0xe2c1d3847d0db6) (w 0x2afc38c889f03ba 0x236c235831909ae 0x1e043c4851108c6 0x14bc29683b50efe))) (q (q (w 0x1cdc3b9877b0efa 0x1ddc55187790f0e 0x15440fc85290f06 0x1465448ac10c92) (w 0x120202dca4f0b89 0x7fe16581f99166 0xe9e326869b1561 0x69a028cab900a1)) (q (w 0x11042eb827f0386 0x2a944e48400876b 0xed63be83b511b6 0xed41e184371535) (w 0x13ec27e83430696 0xed628885a11332 0x232a283c5710a0d 0xa2c1538771131a)))) (q (q (q (w 0xa1a2f8c5d714e2 0x27742404649854e 0x1a5e14888f28ca3 0xa1c34dc22d0435) (w 0xcbc44f49c98512 0x3e4143432f8656 0x324061891c93bb 0x110c04f83ce8187)) (q (w 0x293e17e83f08193 0x299e151819d050d 0x2a264708863156d 0x2a6a551c15d0aa9) (w 0xd3c2214aa78a36 0x29b426b89989553 0x297a556c511113e 0xbd2028c0510b32))) (q (q (w 0x29f2234c46908ca 0x297e27d850306e2 0x185630286150329 0xa5c531ca630905) (w 0x49c38c4a7d88b6 0x2ac628984fa955f 0x106620e841905e9 0x1076212842305e9)) (q (w 0x21561f3836d10a9 0x10fa55bc18913b1 0x24b42eb40c98192 0x9a44ec492d8a32) (w 0x2aee14982ca9573 0x28fa560c2930599 0xaac2ea4a3f8686 0x8e42c94ac78b16))))))) (q (q (q (q (q (q (w 0x146415e85d69593 0xaec15e89d89597 0x2b3e14988f2959b 0x111c2278acb0e31) (w 0x293e1dc8a4e95a3 0x1532569c67908f9 0x2b3438c4ad58716 0x2b5e223844f0baa)) (q (w 0xbd256cc59d0921 0xe2c4f34adb86da 0x19dc364847d0b82 0x145455b49e7889a) (w 0x11ca55bc5490a9e 0x14742e94add8562 0x2b8615182da95bf 0x29ea349c3310d25))) (q (q (w 0x3a45574a7b852e 0xfc4349842c955f 0x1202349c8d51176 0x322571c6930cee) (w 0x2b9653f8a5f05de 0xfca571c40315c5 0xe7433082f5148a 0xee442c8ae30656)) (q (w 0x100c02887750efa 0xc9c21446618eee 0xf7c43f43278702 0xc9c195885505ea) (w 0x21643c08673068a 0x1db433087790a56 0x16642cd89bf0efe 0x1e1402887750efa)))) (q (q (q (w 0xcae42a85d0864f 0x261432982e50605 0x5c01f80870002 0xfcc1f8842d0862) (w 0xec43a9844485cb 0xe044e282f707e2 0x19860e281a68ca7 0x7960f286030c35)) (q (w 0x17e030805f1239 0xcf2030c0e30245 0x186e47586038caa 0x15fa4c2c99909f5) (w 0x8862aa855b0442 0x882522c5190ba5 0x1934358868b02ba 0x28dc216422185ce))) (q (q (w 0xfac1f1887e85cf 0x1ac62058a808d17 0x28de46d8a9505e9 0x186a540c0990509) (w 0x10c42038405007e 0x186e45d8693085a 0x290a349c34515c9 0x16e44ec80ff0462)) (q (w 0x290e48e8a5703f6 0x91c54ac56f0b71 0x2384571c2cf0b82 0x2b9634186790c82) (w 0x22ec30d83530859 0x18dc3648ae28c37 0x1dc457284830c36 0xc540d381dd1486))))) (q (q (q (q (w 0x136c2828515008a 0xe041c289c505d6 0x1df421484fb0a06 0x1443ba87730ef6) (w 0xb3218ac4e50eee 0x15341d381dd0b7a 0x16f6299850506b6 0xc5c012801b01c1)) (q (w 0x276410889ee8037 0x1dbc27b85150d96 0x84402f461b8526 0x6744ec82010476) (w 0xe1c30d84fd0a9a 0x137417a80ad0036 0x16642da85af09b6 0xd043be89bf0b36))) (q (q (w 0x1dc4149876f0516 0x16e41318ab6815b 0x170448c80ad0ade 0x4b43b885bd0bda) (w 0x120c37b8407080a 0x19e436486b10902 0x19ac45d864111a6 0xcc421686710cda)) (q (w 0x1dd43b9877b062a 0x1db43be89bf00a2 0x1ddc27288590772 0x2b63c485990b36) (w 0x174c0d382ab13b1 0x16bc26e83491136 0x144444f84fb09fa 0x1443ba8859015a)))) (q (q (q (w 0x2b63be89bf0b32 0x15bc2dc82631571 0x14442a087890b82 0xcc427d85050a2a) (w 0x2384358842d0dee 0x19dc33c88d51176 0x2b41c588590906 0x1db43be89bf0b32)) (q (w 0x2b62cd87770772 0x2b4100c52b0f01 0x16e2056c5990efe 0x11e41548ab70b26) (w 0x28414285cf14fe 0x3240d38109088a 0xbac1948045123a 0xe041c289c505d2))) (q (q (w 0x140c27d81c50852 0x166442c4315868a 0x246423484428b27 0x1a0c32082cb1436) (w 0x91c52b87710906 0xbd43c4868b0b72 0x164c1d085110a82 0x71418a838b06de)) (q (w 0x1dd41a284fb0a06 0x26fc2cd859900a2 0xc9c05687790efa 0x16643bf82010f0a) (w 0xfc400b8302815b 0x14d42e0430387e6 0xb9218ac5710b4e 0x19fc4f342e58772)))))) (q (q (q (q (q (w 0x19e4544867a864f 0x16f602283848a6b 0xc9a30dc3490a06 0x24ec54843278d72) (w 0xee42b8832711aa 0x24ec3238aa28d97 0x15c436583270c16 0x2612193c3b90a66)) (q (w 0xc52323c331094e 0x19e433d88e110c6 0x14f4167431588fa 0x26342d546cb8b5a) (w 0x2466240867b10c6 0x27ba4c2c3411561 0x24724f3c87f0792 0x186c4e281a7138e))) (q (q (w 0xd1427d8503038a 0x110c04f8a34938f 0x222250dc34510fe 0xec404f83f113de) (w 0x22261a2887f0886 0x11ca435c86b0901 0x291c55a8a3585d6 0x1e2437b8511136e)) (q (w 0x16b42b7857104a2 0x1db43c3877d0b4e 0x1e242b885349487 0x218c52184c9113e) (w 0x271c24087870cf6 0x271e3be825d130a 0xa2c1aa88830509 0x220e2e285c1074e)))) (q (q (q (w 0xa9c2f883eb0ba5 0x1dbc44187890a22 0x13342ab82070412 0x1dec48c85a70952) (w 0x14cc272876d0ee6 0xa9c0d345f187a6 0x29dc2e9889b0692 0x1e2428884fd09f6)) (q (w 0x1e22441c56f0ae2 0xed427d89199446 0x106c2f88779068a 0x218c44189610dee) (w 0x190445d893b11c2 0x1a0c33b86790cf6 0xe2c1d0847d05ea 0x26143bf876d138e))) (q (q (w 0x2b43c385a110b2 0x1dd43be825d0f0a 0x168442c441b80a2 0xe9c1ad84828be3) (w 0x1dec33b86c90b82 0x2822441c5330ee6 0xec4200830506f6 0xd243bc80c3085a)) (q (w 0x14141aa84fb068a 0x1dec3be85c1074e 0x15c429984e50ee6 0x4b44c643558f0e) (w 0x2a407f80a2874f 0x120c1c5861b123a 0xc3c17a80510eea 0x824200876f060a))))) (q (q (q (q (w 0x15542ab83b1040e 0x16a452984a90166 0x16843bf876d074e 0x1dd43be825d130a) (w 0x220c49d88c900a2 0x22c443184e50ae2 0x22ec1aa86d10d9e 0x1dd43c485711106)) (q (w 0x1df412e878700a2 0x2ad2054c4e50b42 0x26ca1aac30506f6 0x1dbc4c68a47054e) (w 0x156425482090b52 0x16843bf876d1476 0x10b433688630d56 0x2b740d3461b8ef2))) (q (q (w 0x29c42e9889b07c2 0x10041d8861b0ade 0xcc41a480c306aa 0x14441da84fd09f6) (w 0x104420984030152 0x17c44c284150dee 0x1e1405687870836 0x1443ba877d04ba)) (q (w 0x30e15382828153 0x16843bf80a90401 0x17044aa85a68153 0x15c418a85370a76) (w 0xd564358960862b 0x19ec43183a70b55 0x24ac3b683550dee 0xed605687870152)))) (q (q (q (w 0x286c1c0830711b5 0x22ec1728779068a 0x14ec2d386b911aa 0x1df41da847d0716) (w 0x1443ba87370ee6 0x1e24293885909ca 0x24ac3c18777062a 0x1e1405687870152)) (q (w 0x10062a98240876b 0x18a405d82510d62 0x106e33b88d50d06 0x29822a9c3a70f0d) (w 0x16b429e861b859e 0x218c20d86f70aa6 0x1e1c341867b0c82 0x2a449587770f0a))) (q (q (w 0x12043b68783015a 0x2b4054892b076a 0x227c48c8548876b 0x11f42d3838b0992) (w 0x14f633b86b90d92 0x17944cc84a70a61 0x6f4111834509f6 0x17042e287790a0a)) (q (w 0x1dd439b877b064e 0x19e4470853309ca 0x218c2d585a702fa 0x26da0bec7850cf6) (w 0x1552111c8db0d16 0x1de41dc82e50952 0xe741d082f50446 0x13240be8789113e))))))))) (q (q (q (q (q (q (q (q (w 0x1df433d88630b4e 0x13943ba87370ee6 0x14f449d88bb11aa 0x5f602884810f0a) (w 0xee417286470859 0xc9e45d88d509ca 0xd1446d83a10ca5 0x19dc46a83270ef2)) (q (w 0x1dd439b87730efa 0x26dc24085110f0a 0x5f42b785710f12 0x1e143c38051076a) (w 0x2b4054892b0eee 0x8f418d8a5c82fb 0xf4c2ab81fd0eda 0x16ac17a84e70a12))) (q (q (w 0xe8429585c10b4e 0x2384431838b073a 0x19e433d85351276 0x1dcc3bd877d0cee) (w 0x15c429980510eea 0x24a43c087890902 0x2632193c7850eee 0x218c2d5896114f2)) (q (w 0x16b21dac76d0cf6 0x177411e88eb0636 0x13bc19a833b0ab6 0xfcc2168017017a) (w 0x186a00bc3b907e2 0x156a11ec54f03ba 0xb2c530433589e2 0xe8446d85d50516)))) (q (q (q (w 0xe9c2d684c9047a 0x1de402887750efa 0x15cc20d86f7002e 0x218c3b683b50ade) (w 0x190446a88bb1276 0x1dec34186770cf6 0x24a43c087370ee6 0x1e140be83270902)) (q (w 0x2a449587770f0e 0x87c1074017815a 0x1934359857a8153 0x5f64c682ce815b) (w 0x247410fc3490709 0xe8c1c3830900be 0x424222423d80be 0xd0443043278796))) (q (q (w 0x1df411e805f05ea 0x8f61b4854880bf 0x1dc219dc39d1321 0xfa417a43a391e6) (w 0x153a197c511065e 0x8f43ad43a78312 0x106e26c8a24847b 0x2b14198842d0ef1)) (q (w 0xec42b3898509f6 0x2b4a254c65d042e 0x12a4504866b0716 0x24ac2ce877d042e) (w 0x1dd410085970b3e 0x167442c877f00a2 0x142636a85488953 0x1dbc02a80951491))))) (q (q (q (q (w 0xa2c143806513de 0x13cc27b85c70ada 0x1dd402385050a2a 0x5f43b8406580a2) (w 0x19455f850903ba 0x14d41d880e30ade 0x1de4238842d1466 0xe1c1c08331068a)) (q (w 0xe8417582e90eda 0x216402887750952 0x19042ce87870f12 0x238433b88bb0d06) (w 0x120433d88630cf2 0x5c2cb859f1256 0x4b452a83a280cb 0x153c05d81dd0dee))) (q (q (w 0x19417b832907ea 0x1db4240867711aa 0x1443ba84a90742 0x1ddc2cb892b10b2) (w 0x80400b859d0b3e 0x19600b859d0efe 0x174427d8367141d 0x197410b855f0ace)) (q (w 0x14244c6417d8efa 0x120433d88630b5a 0x5f41d085490992 0x167c495876d0a22) (w 0x6aa0bec5970f0e 0xa1414385611136 0xa2c153885c842f 0x292c0be82008747)))) (q (q (q (w 0x16743bf80510eea 0xb9200bc01700ca 0x120433b88d51176 0x5f629b85c680cb) (w 0xe22172c4090909 0xd14348830f13ce 0x1de422d8719088e 0x1443ba8017089a)) (q (w 0xe22238c7891252 0x235444444a98622 0x286c1c584850cee 0x1443ba8017088e) (w 0x169c18f81fc8a13 0x7f633b86b9090a 0x241a298c3c70881 0xf2417a89ef0742))) (q (q (w 0x11043be84710786 0x1c640798443067e 0x1443ba844708b6 0x5c3c4844d0ef2) (w 0x96c549876e88e3 0x27bc3b886f70d9a 0x81c0918129024a 0x24ec1f985590166)) (q (w 0x1e1c2b881fd11aa 0x1dcc3bd84a70b32 0x11c43bb89290a66 0x110c1a284410762) (w 0x1dd43bc844701e6 0x116c38c878500a2 0x5c226845308ae 0xd1410045358f12)))))) (q (q (q (q (q (w 0x116c38c80f30886 0x5c2268779088e 0x24aa29ec0510eea 0x1dfc29a85538b32) (w 0x14d63c484710a7a 0x1424100453d8b3a 0x1ddc29e877f0acf 0x1e24226877908e2)) (q (w 0x165c495453d802e 0x14d4238853d0af7 0x14d62d0877688e3 0x13ec27e8349034d) (w 0x14f62888ad1149a 0x1dfc4cc88590402 0x5c23887790a6a 0x216229ac0510eea))) (q (q (w 0x1dfa30dc9990a7a 0x2abc42846478a56 0x190445d82cd086a 0x194e3b886830cee) (w 0x2341068aaf0db5 0x156c4468255049e 0x1aa433d8887086a 0x197c46986410cd6)) (q (w 0x190c0ae83030cca 0x193c475861f0c26 0xee402887730ef6 0x8341cb8484841b) (w 0xae43b787710ca6 0x111c2ea8a170516 0x113c38c84490896 0x11c427283b9002e)))) (q (q (q (w 0x1344532848484ab 0x834098461f872e 0x15bc54286f70c3e 0xcc42cc878704aa) (w 0x1c64224844b0702 0x14d41dc8017089e 0x1dd427287790f0a 0x4c63c184a700a2)) (q (w 0x83647586430605 0x1c6412ac1291319 0x83426885ad089e 0x112c22484a711aa) (w 0x1dec3b98051002e 0x19dc2cc87870f06 0x1e143bc85350772 0xe2c242867b10c6))) (q (q (w 0xae453541318262 0x15bc2ea83038516 0x14ec29f82210b4e 0x19ec35c8485072e) (w 0x234c46a86410d52 0xbdc1f886650cbe 0x111c3b9877b0262 0x1c64224844b0b76)) (q (w 0x14d41dc8017089e 0x11c427287790f0a 0x1ab2098c783094e 0x77418142218cc6) (w 0x1364357854b0c82 0x175c2b78acd0aaa 0x14f428889b70912 0x113c38c84470262))))) (q (q (q (q (w 0x1e1429a83b9002e 0x11c402887750ef2 0x11c402887750c36 0x2a9a098c779002e) (w 0x13644f4439785de 0x15bc2ea8ad70606 0x199446a864103fa 0xe5c3ab82f707e2)) (q (w 0x1c6422387730ef6 0x16643c38533089e 0x112c22484a71252 0x1de41dc8131002e) (w 0x1dd423885350f0a 0x9542d6430380a2 0x218c1f8820d0636 0x121433b867b11aa))) (q (q (w 0x129c3b9877b0716 0x14418185990f0e 0x113c38c84490896 0x1e1429a83b9002e) (w 0x4c43c086470ef2 0x1bdc55e80168263 0x1de429a81310816 0x4c42a985088263)) (q (w 0x27ba106c5a10eee 0x272c1da42558202 0x1a0c2f582770516 0xe1c104838b090a) (w 0x1d4c08383110ede 0x16643c3876d04aa 0xec422080e30f0a 0x1443ba8017088e)))) (q (q (q (w 0x5aa181c4710262 0x135c263854f0306 0x27bc03883c705ea 0xe1c3be82550882) (w 0x9d20b5c381067e 0xe8c3b78209066a 0x24a212ac76d0516 0x4c400b844702d6)) (q (w 0x83424680510eea 0x15bc12a85d482d7 0xbd41e981fd04ab 0xd642cc8787072e) (w 0x19ec24289290a4a 0x235432085eb0d52 0xfc4332865f11a6 0x1df40b582f7060e))) (q (q (w 0x5c22387730ef6 0x1443ba84a708e2 0x8343c085a10eee 0xed20b5c3030f0a) (w 0x24ec2cc878704aa 0x1a0c33b86410bd6 0x111c0b5838b090a 0x8343c08471002e)) (q (w 0x16842a983030f0a 0x17c4f389c082d7 0x9fc2ea868b13be 0x267404f8511034e) (w 0x24b4221850309f6 0x111c43f8345147e 0x11c409880510eea 0x80400b816b1332))))))) (q (q (q (q (q (q (w 0x227a02fc16b0efe 0x2b3432e84df0742 0x14444db85d70ac6 0x113c38c84470a7a) (w 0x17c02887751496 0x5e00b877908e2 0x5c3c0859d0c8d 0xbbc28f401780be)) (q (w 0x4c62cf805e80a3 0x1dda0b5c59d00bd 0x1dfc00b81310ace 0x17c098857b02d6) (w 0x17e1dc83f2802f 0x232a098c3b907e1 0x22fc13c416b8ae2 0x8062c285d483fb))) (q (q (w 0x174a106c5410ba1 0x116c02d42558392 0x1561b580548607 0x4f218dc0e90861) (w 0x1b7219ac0230136 0x1e421d1c71b024e 0xd2c1a3879d0a5a 0x11c62268ace876b)) (q (w 0x17d2268c1a30a01 0x35c1ed8225010a 0x44421881790372 0x22ec16582cd0226) (w 0x1a0c33b86410c02 0xf6c30640d78522 0x4440bc81b906ba 0x3b439e41b98226)))) (q (q (q (w 0xf6e22d8a5086bb 0x142614f845b11e5 0xa2229ac25b0f45 0x22d4560453d8342) (w 0xa5c2e34553889a 0xd76077835c8ac7 0x1db22b3c6251581 0x694144457b833e)) (q (w 0x113c093871a8beb 0x102c3c9460d8dba 0x186e06080cb0df2 0x7fe20a825b03fd) (w 0xa6416582270b89 0xa4c4c48ac08c3f 0x120c45e842e8c4b 0x190e2278696885f))) (q (q (w 0x94e14682530595 0xa22323c1070889 0x19761438653845a 0x1cf2336c545070d) (w 0x1a2e3cc800d0016 0x1e8a348c5710aa9 0x7cc0ea46cd8b32 0x1b6e2278a388dab)) (q (w 0x1522345c0070d15 0x12ec0ea46f78b66 0x1cde0c381d48e33 0x175a3a9c1cf0a01) (w 0x7d40eb476f8562 0x1dee0d082868ef3 0x7623bec54503ad 0x7ac0eb477f8a8e))))) (q (q (q (q (w 0x334065873c8f03 0x40406081228f07 0x1dfe25d877e8f13 0x76a428c4c503b5) (w 0x68c42ec9d702de 0x220e11685d490c3 0x280a443c44d08f9 0x9c0ed48898682)) (q (w 0x24660808440920f 0x2476221809f087d 0x762495c1ad03a9 0x3c4143492d83ea) (w 0xe1a4c8c1a1131b 0x15b42d149c180ea 0x24dc4e049c78922 0x279e1098282926f))) (q (q (w 0x27a608180ff0e79 0x140c27e83690699 0x27ee03489fa941f 0xa12345c7990d15) (w 0xd9c5054a17842a 0x2372505c385070e 0x26ea50dc5990b42 0x5ba4ddc4150816)) (q (w 0xffc0674a23898a 0x61c0b74a39804a 0x290e0b381d49477 0x291e15182a10d15) (w 0x2926143809d0505 0x2822525c1c70a99 0xc1c17a4a4d86e2 0x1642529c8a514a3)))) (q (q (q (w 0x11021f1c55f07c6 0x8242ab4a5591b6 0x29961d0838094c3 0x502535c2310435) (w 0x248a538c099003a 0x281a53bc15103d6 0x26241664a078196 0x2a1611682c294f3)) (q (w 0x233c1674a89838e 0x2a4604c8140919f 0x111422183e115b5 0x5bc0a881ac9527) (w 0x124551c98110ba 0x67c4e44aa790ba 0x4fc09e81da9393 0x2ac60f98132955f))) (q (q (w 0x1340b7830d1425 0x1d40ec81d7030a 0x233e12688ce956b 0x9da55bc2910599) (w 0x198427d49039206 0xc9454946618a06 0x140a55cc389070a 0xdc42394abd868a)) (q (w 0xeba562c5d50ba6 0x82411f4acd86da 0x2b460fb8ae0959f 0x2b22569c20904e9) (w 0x72c2914ac98b9a 0x2b6e2b885a895af 0x48a56ec39b1089 0x170a571c1010136)))))) (q (q (q (q (q (w 0xf841e7495592aa 0x2b9e1e588a895cb 0xe1a184c30913c1 0x1d6e1d0875b0652) (w 0x28b2574c3a1062d 0x3143a84a2d8716 0x1c44994aeb8182 0x2bbe1b3835095db)) (q (w 0x155a578c329062d 0x136c2a4448b8916 0x13f41b4850295e7 0x2bde22d848095eb) (w 0xa1a57cc51509f9 0x2b5e57a84fd15ae 0x1f4257dc5e10c2d 0x19d257ec6ed03e2))) (q (q (w 0x2bfe415800b000e 0x2c060f681e7000d 0x2c003813f03a9 0x2c0e0058007027a) (w 0x75a582c1070511 0x2a0a583c19f00d2 0x2a0e0eb81d50086 0x111c22885d70f49)) (q (w 0x2c2e0cf813e9613 0x2a0a586c103050d 0x345814b0f9492 0x2c3e58782869607) (w 0xfac2c84b11832e 0x16a2589c5d70ba6 0x34463495592aa 0x65c0cf8007162b)))) (q (q (q (w 0x2c58a4b178f92 0x148258ac7c9000e 0x2c662a5854f06de 0x30458dc0ff0245) (w 0x1a4037814e963b 0x664037813e963f 0x2c860f581d503b2 0x231a435c86b0b55)) (q (w 0xa0a591c0ff0206 0x6140ea4b258466 0xabc51e4b278312 0x2cae1f083cc9653) (w 0x29da4f5c9eb0b21 0x146427e4b2d8a3a 0x274c1434b2f8336 0x8ac5924b31832e))) (q (q (w 0x163e4f5858e964b 0x27ae1c9839b0fe9 0x2cce226844f0e69 0x2cd639984150de5) (w 0x2cde40c84150e09 0x1c72436c39b10d9 0x113c38d4b39889e 0x2cf6288854a9677)) (q (w 0x754037818502dd 0x6140ec4b3f83ae 0x2d0e03781229683 0x25045034b45819a) (w 0x41c5a2813f0792 0x121a4a0c1a1033e 0x2d1e22d83930ae2 0xa1a5a4c11f050d))))) (q (q (q (q (w 0x86c1424b4b820e 0x116c40d4b4d92a6 0x1bba599cb330e4e 0x27b43fb4b4f8726) (w 0x21a6434805e93db 0x147a347c60f0d1d 0x174c0d08b5186e2 0x6845074b538baa)) (q (w 0x2d560d08502941f 0x2aba5abc0231101 0x1bc0ed4b5993de 0x271e2ce89c696b7) (w 0x2d762ce848d098d 0x29242b681a115b1 0x175250bca17013e 0x2c6256cc5d316a2))) (q (q (w 0x2caa5a8c1d50342 0x15b42cf84398872 0x2d860b481d896bf 0x2d8e00e802303b1) (w 0x2aac1b688db08e5 0x66c57c4b6587d6 0xeac17483ac95f3 0xeb617783a88757)) (q (w 0x6b25b3c1890a95 0x54459381d9008a 0xb6a593c189030a 0x2a644db4b69854e) (w 0x2d942eb4a998a22 0xaac2e94b658ba6 0x13741d34b6b8b16 0x2db628885d2874f)))) (q (q (q (w 0x11025b7c58b0ba1 0xa2c08d4b7181fa 0x1c5e207871696e7 0x1d5a5bac3450709) (w 0x1d5e214831706ce 0x2dde3d1840f0df1 0x1c42196c32d09c5 0x1c0a271c4090816)) (q (w 0x41409e4b79882a 0x2de44054b7b8202 0x102c3f44b7d89c6 0x102c3854b7f8e02) (w 0x2e0e205870e9703 0x1160ec804503a9 0xee402f82210ab5 0x6340c381d88443))) (q (q (w 0x2e1e0658aae970b 0x215a3adc2e90eb5 0x2c625c4c2e906a2 0x40c0914b8b89ba) (w 0x4f258dcb1b027a 0x67c5484b8d81fe 0x195a5c7c285050e 0x10402b46578c32)) (q (w 0x2e462c682f480af 0x1cf25c9c2911185 0x109a5cac0c1018a 0x25d41a882e905de) (w 0x26fe24f89be972f 0x1a2212ec49f04b9 0xfac56446898392 0x10602080549593)))))))) (q (q (q (q (q (q (q (w 0x2de202ac0271445 0x160c5344a238812 0x1a9600686a494d3 0x2cb2579c3a115e5) (w 0x66c3c04b2d82b2 0x2b624e80ac96f3 0x282a55ac0031569 0x5445c543e787ce)) (q (w 0x1d1e17487469417 0x285a362c4990d89 0x21541f34a17842a 0x21560ac8a7687cf) (w 0x2ab24e4c0091391 0x1d449b4a7785d2 0x35e07480d6926f 0x2662556c1c50a3d))) (q (q (w 0xd425c5c4c10ad2 0x250a5ccc04b0876 0x47c0eb4b9b853e 0x278e00189e2973b) (w 0xb6a5cfc3451571 0x12f451d4ba1926a 0xe4c3784ba3804e 0xe4c3914ba58ff6)) (q (w 0x7140d64ba78db2 0x2eae27b804d1753 0x2ea60ea80451751 0x284a290c2e90a41) (w 0x152a574ca0315d2 0x13825d6c4a10946 0x2e2418b45218a42 0x177a5d8c937175f)))) (q (q (q (w 0x1245414bb3809a 0x13ec02681a6976b 0x17403e4bb789fa 0xb4e16985d280bb) (w 0xeca5dcc0710611 0x1cc4bc42fb85f6 0x2eee14b86328767 0xebc5dec34510ad)) (q (w 0x13f457a8522977f 0x2f0e0068aae9783 0x79c0f68b010016 0x2c0068686978b) (w 0x177a5e3c82f000e 0x28aa5e4c0030692 0x15c44064bcb85ee 0x10ec27d4bcd9012))) (q (q (w 0x2f462a284fa979f 0xe1a5e9c1a1161d 0x2c0a5eac1d9092a 0x13ea5ebc2a30542) (w 0x2b7a5ecc54d06fa 0x21ba5edc51d0b1e 0x15c44184ad595aa 0x2bfa418c82f1056)) (q (w 0x3434388c50ae2 0x20c641880070016 0x50a5eec1a109f9 0x127c003800b001a) (w 0x2f86006813c97bf 0x205a570c1e715c1 0xe225f1c73108a2 0x1e8a4d7c073135e))))) (q (q (q (q (w 0xb6a5f2c7a10ae2 0x1e4a5f3c26703da 0x1cc2544b7796ee 0x24bc26183828953) (w 0x130e01383868707 0xfe01f804f0225 0x1642027cb850b71 0x14656c8b1300a2)) (q (w 0x27c2497c39b10dd 0x10c4e949f185ee 0x2c4a5f4c2830512 0x13f25f5c0510392) (w 0x2c625f6cbc10392 0x229c31945218a42 0x7b452148a78902 0x2fc60848a8297df))) (q (q (w 0x21ca5f7c1a117dd 0x21ce128840f0176 0xa125f9c2090481 0x1d45ea4bf58556) (w 0x2c00686f497ab 0x2fde38380070e0e 0x3a249c4930ba9 0x208c006800b000e)) (q (w 0x34003813e97f3 0x2c003874a97f7 0xea25fec7ef001a 0x2ffe2a5854f0a36) (w 0x2762600c901002d 0xadc09e813f0daa 0xb5c5d649d9856a 0xadc15a80071807)))) (q (q (q (w 0x300c0054c059802 0x300415b82b513b2 0x300c00649d9980a 0x300415a82b713b2) (w 0x5c403a8aa293b3 0x2cf45ff80330322 0x10740978009000a 0x172c28d85b9124e)) (q (w 0x55415385990a96 0x27640fd8c0109ba 0x5c62e58a248067 0xe220c8c41d0b71) (w 0x43403881231472 0x1ac2ef414b8296 0x48a0a5c14b0006 0xd44025837d172e))) (q (q (w 0x2a0c00b414b8296 0x243c22081ad144b 0x166c21383df0296 0x172c2e785990b72) (w 0x153c1ce83a10a96 0x2cf415c82b7054e 0x300426e812d0066 0x2ffa019c9d903f6)) (q (w 0xcc0b885b9124e 0x276426e81fb1802 0x1b5452b4033825e 0x34003813d027e) (w 0x984251851d0016 0x152a0a5c03304ce 0x16d42d8814b05a6 0xa9c2e940338066)))))) (q (q (q (q (q (w 0x5c603a83a88297 0xb4e0af819303a9 0x2ec2058a5b00bd 0x7c0d681d68753) (w 0x5b40b783df8006 0x105423e416d830a 0x340038658884f 0x2bfa23ec81f0016)) (q (w 0xf40ca490f801a 0x5224ecc27504ee 0x5d624e8175044e 0x10ca113c0630ef1) (w 0x149440341fd83fa 0x2b2c28e8a57900a 0x2aac560880c94b7 0x2e4c34187250c82))) (q (q (w 0x2a8e40084470906 0x193257fc16503b1 0x72c587464d88a6 0x115c229864e972f) (w 0x193622b864c97ff 0x58a600c2110509 0x2b3c00a89d9028a 0x18ac4648bf30412)) (q (w 0x301600a81629807 0x22a25f4c19f17d1 0x64c13d40f581ea 0x20245e68a60980f) (w 0x3026307816294c3 0x66c4824c0b8bc6 0x303e0b488a8981b 0x2602608c00117fd)))) (q (q (q (w 0x1b44544c1380e6 0x305e1a289c4982b 0x22a260cc3470709 0x18145594c1b80de) (w 0x22840e28b188c0b 0x7bc0f5874e9567 0x28245528386983b 0x144c1a08500983f)) (q (w 0x308e3148ace9843 0x178430886171805 0x141460f4c03807a 0x113424185c70716) (w 0x247c03a88010ffa 0x307e4018527100e 0xf140ee8aa310fd 0x215c1c5833b135e))) (q (q (w 0x307c1a28b7515d2 0x18e431f88e11162 0x1d414988010596 0x165c4018527100e) (w 0x2362551c59d123e 0x1f145518c1f8b2e 0x309607188e29547 0x18ac5f982770166)) (q (w 0x2564613c2091192 0x4944ad49598526 0xcc41c58a029853 0x19bc4588a330906) (w 0x113461482770c62 0x15144d74c298ffa 0xd145ba8ae909f6 0x9343818c2900ea))))) (q (q (q (q (w 0x247c293880712b2 0x82414988031332 0x300a4acc7931012 0x9dc13a8087002a) (w 0x23243158bf3159e 0x300e10482cb0c6e 0x1f64601859911b1 0x1f1414987930e9a)) (q (w 0x1a3c2694c29894e 0x5cc191801502c6 0x16a42d58bf3159e 0x18e435d86231132) (w 0x2024614895882c7 0x134e3e288051546 0x1aa413a84f114c1 0x82412781630c5a))) (q (q (w 0x16744a8896b12ca 0x134c292852b1006 0x1f1414985bb0f26 0xc013893682c7) (w 0x182269c1db10ba 0x60c0b740618166 0x58e0b187ac8d1f 0x13b62e384ed0865)) (q (w 0x1aee296852f1805 0x25f244cc1a30a05 0x75c0ec819302be 0x149c2ce880292b3) (w 0x24be5be892e92fb 0x2986096870304a2 0x1e4c2cc896b12ca 0x201c29388030b76)))) (q (q (q (w 0x58c0f886e503e6 0x300e22887fc9547 0x1d4614c59d123d 0x30b627b83de9857) (w 0x1540b789231426 0x764614859d0b2e 0x54c0ab8c2b03ae 0x30a64be88071002)) (q (w 0x152c136852b1215 0x66c0e28901100a 0x242e403874f0386 0x5440c282c11201) (w 0x30ac0eb81d91216 0x4b44be88070252 0xb060b185bb1852 0xe4c4b58965090d))) (q (q (w 0x121e03a87e90a5e 0x179c24080d5159d 0x9d4318862f1162 0x7644ac819302be) (w 0x116c14b848703ae 0x4b437287250e06 0x8242dd812f0252 0x1e4c3d682c11012)) (q (w 0x201a06acaa302c6 0x8ac48041638a52 0x149c4a8422b845a 0x15440f782c1900e) (w 0xaec15e874e890f 0x256626c8b3c9217 0x25962eb8abf1555 0x14646064aa38a3a))))))) (q (q (q (q (q (q (w 0x149429388051006 0x30364008aa3100e 0x2ea429581671005 0x2594614c511100a) (w 0x25f440349659002 0x17442c1833a985f 0x2afc26c8aab123e 0x2004614854d0a96)) (q (w 0x2afc46d4c2f985e 0x30ce00f8a3a9863 0x30d640684871215 0x15bc2c089611015) (w 0x201261acc350baa 0x201c59e8c378a56 0x59c0c388030a4e 0x30ee29388029873))) (q (q (w 0x80648582010e9d 0x15fa61ec44f0635 0x2b2c52b43d787ae 0x2a643a7457f83d6) (w 0x14b4403880503de 0x152a2bfc57f0a52 0x295e48585cb09ba 0x295c55189650e9d)) (q (w 0x200a4b2c58b1002 0xe842a74a578a56 0xbd43f4880309ae 0x20142c6852d0a56) (w 0x30a428d85110e9e 0x5cc60544d79002 0x82430e8bf3002a 0xe220b9c28d051e)))) (q (q (q (w 0x15448f816f185a 0x76461c81d70b32 0x9d2565c0d5101a 0x30bc10042d385a6) (w 0x30bc4854201981a 0x30d440642018402 0x1fa2485c63b10c6 0xb2c35d8637184e)) (q (w 0x202435dc74d0fb2 0x354100880c9817 0x30360e4874e8403 0x9340ee890b059d) (w 0x38c603490b8e06 0x1d447181db180f 0x2cc0af857f0fd2 0x20241048bf3159e))) (q (q (w 0x18dc464862b1216 0x93440681dd059e 0x15bc4db457f8e06 0x21bc40388051217) (w 0x30b61c985290a5a 0x1214403838b145d 0x22c431b86b9111a 0x57c56786271192)) (q (w 0x30b43f4807503b2 0x1c0c126880b16fa 0x30b62cc891e945f 0x22844db8a5b0359) (w 0x201c4ba816f12ca 0x38c0f1812313f2 0x18b431b827b059e 0x30e456786231192))))) (q (q (q (q (w 0x75c0ec819302be 0x28bc1048c2d00ea 0x80440481270dca 0x4942bf8703049a) (w 0x1e4c06a880d0f8a 0x1aec4a742018f5a 0x14ac401859911b2 0x26dc40287c50f26)) (q (w 0xafc0a98239040a 0xa4406a880d038e 0x1f143d682010e4a 0x175c2c28c0c8aff) (w 0x277a243c4870baa 0x175447184410182 0x2364071895b185a 0x202410486bb04ee))) (q (q (w 0x18ac1488793090e 0x1f140ee8ab70c6e 0x354406857f0e4a 0x253e10087ad0256) (w 0x1aec2bf81f50581 0x1e4c12687ad0522 0x1c943e2894f0e06 0x121c60542c18402)) (q (w 0x93406a880d0582 0xa444a787030f26 0x1f143d682010e4a 0x201454c82be8583) (w 0x30ac29589d3100e 0x20342ce880312fa 0xafa243c20101aa 0x1d44e98acb16de)))) (q (q (q (w 0x203435d88d9185a 0x804392829101aa 0x20243c982c10f8a 0x2b3a243c4870f5a) (w 0x135a169c20905a6 0x16a426588070a3a 0x2364165863b10c6 0x200c2b785811016)) (q (w 0x20342ce85d50bae 0x804392829101aa 0x121c16087c50f5a 0x175c4ea8aca8997) (w 0x1aec46c8c2d00ea 0x1c9414880d5101a 0x121c16087c50402 0x1eb426588090f26))) (q (q (w 0x2a9425c8a088403 0xe4c2a487e91382 0xb064008b930716 0xb2c4ed824f12e1) (w 0x120c34186410bd6 0x2afc1c588db12b6 0x121e22388010a9a 0x120c1cd812b0dc9)) (q (w 0xb2c381863f1162 0x1f1440588d903fe 0x1694293896a8997 0x20142cc8a5689af) (w 0x1b922bfc4db113e 0x15fc403839b024e 0x12042418b7d0716 0x774167863f1162)))))) (q (q (q (q (w 0x4944008aab088e 0x1a0c61189508aff 0x16e235dc4810a56 0x2df426d859902da) (w 0x20145d4815f0d76 0x2afc2e485110a3a 0x20045558447124e 0x494381824d0afe)) (q (w 0x20343e282010f26 0xb3a0b6c7ad01aa 0x2024320862902e6 0x12044be85270d06) (w 0x1ffc40584cb16fa 0x1f14381824d0e9a 0x5b440384d70f26 0x80422387ad024a))) (q (q (w 0x76c026898082db 0x203416080550a22 0xe4c3f4807501aa 0x111c3d687c51726) (w 0x64c56941738402 0x1540b981db12de 0x1fa403a89c1070a 0x7d40f786e50726)) (q (w 0x111c5c9838b0f26 0xb3431b862b0402 0x1eb40b687250522 0x25ba0b9c1dd0f8a) (w 0x1c0c5be824d184e 0xe4437287e90256 0x18dc0b988070736 0x1e4c5c98697059a)))) (q (q (q (w 0x1c941488201088e 0x7743e287ad02da 0xf7c25d8a3a82e7 0x144428e8ba90a9e) (w 0x22c424184870716 0x132c16588070c7e 0x111c06a880d0f26 0x5b439282910402)) (q (w 0x23640b987c50f5a 0x121c2888c368583 0x1e4c26b880712d6 0xa4410080d5101a) (w 0xb042d281730f5a 0x5b60b687250f8a 0x5ce31b862b13b5 0x80642b8acd0709))) (q (w 0x202c2ea856f14c1 0x802160c6e5056a 0xcc43f4848780ea 0x1ff44ad84330a52) (w 0x111c24186771176 0x132e40386e50736 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(11,174),(13,569517707961641409315949715604),(22,84629271881429188815798289),(25,139104932995265),(31,85837127731351193309552651),(32,111611974123661),(34,96768768655499),(39,75264635254997322713866382),(40,626472622208523650349258932396),(42,13356040359),(43,918845935957803149),(45,563013731270459452),(46,82209907568657337390530567),(47,12618090910408166268950),(48,9529679895),(50,19109802627393729415829663466943692834),(69,846853145309220565352855535686),(84,282280554205729115229634494482),(86,297140974714950986839901093940),(97,1139516821147631786),(100,8929215044004330766538),(106,963872586583744598),(107,7159938205905548295122350609023005),(122,64684431138816591129526358),(152,12618090910408166268998),(158,91819019944070),(159,94018043199622),(160,98416089710726),(161,124804368777350),(164,14905419600110310195234),(165,1139544861982597307),(166,95117554827398),(167,99515601338502),(174,194620672491619),(177,131955757334607),(181,37783396492985339442855992),(182,963875885857235030),(183,126455112851590),(184,7711657867097484165263),(185,11843327642267988451354),(186,14905496164052754554914),(190,14020088508101262188604),(192,128452205509049651562856456),(200,75264635327079107953885337),(202,1342130966025822218),(211,837765199746654346),(212,1053944579064430763),(213,1053937981860438154),(214,1053944578930204810),(220,25942769225122153660684405521167855167062856146970),(242,277328793864097631546246447120),(252,21542699096),(254,27808651491857247890653210),(255,544986136809275417),(256,8855432564711244300430),(262,9335151512112900833489),(263,282280554095039643588122443794),(267,626471110755867013863351468170),(268,133053390684339),(269,133052988022930),(271,1058460275534053515),(272,34760233285634986286137366),(273,626470506330030856276081762504),(275,132502896590993),(277,1085473625216540847),(286,9298244509318241714379),(297,1441187618846318617),(298,1139544858761240749),(302,1859799),(309,136352328261805),(333,1067481768373346442),(352,42041865949037972033023183973008457783),(361,6369444191570174390306302847287351),(370,193522167373904),(371,414381199403401290),(381,17115838912022541379696567684838801414),(385,563013731001794589),(388,1085481323139809415),(394,4612231017211802386520),(397,12765561280206010277917),(403,1094495119531794579),(405,9335151509363786195153),(406,1117024664621293736),(407,9335137998015148269772),(410,116009685147786),(412,2028466290842674116885172300431366),(413,1085492868750647503),(414,12175328513094859710474),(426,4464634533977927376921),(430,86322065752118),(433,128452353245149422426865676),(449,41875550232383128860478830525384286350),(459,9335169527061703000269),(463,1026937277300465809),(465,3624108048),(467,1121528812326559913),(468,34760011924705551545983001),(469,131955422773392),(470,959381633421082768),(473,936862533691826311),(474,120410147479606),(479,2028463815567242959403672777801746),(480,120960977551517),(491,13724936103172250427444),(493,562998336295469085),(495,70729023428980979902242951),(497,136355885244596),(499,1026942225639661710),(500,139104060383445),(508,76472638732917312979525774),(512,93696068076206599713513494),(524,1121521666105204940),(525,1085497268072095913),(526,1121521666105114777),(527,8633913992245169840270),(531,1585333595462565913),(532,8486466158589753508040),(535,3394610782213994266650),(540,995413179554291858),(560,931039717331005828323848421448),(564,1026942225773822109),(568,4612095894376352800816),(570,138553297944732),(571,1139539913039519898),(574,1035926881885814886),(579,8855432564711244554384),(581,13651113095330943262770),(582,16242262243),(584,15705358563),(585,139104597278893),(586,136355079839911),(596,1040445326933483655),(609,936862533154881671),(613,4868325540268118203505389792313403),(616,1062978718233125003),(617,70730646931628243079741582),(619,16711032918),(624,1117020816129196200),(625,136349643120727),(630,7708172341677700124820318760296474),(643,114852565094406983399596124),(644,562998336295403549),(647,13429734148749316948012),(655,1080994218401956012),(656,5111781311226231937892171847663784),(657,1135039063399170220),(664,990912328840200339),(666,1116928445541433369),(670,1058448728716075162),(681,4612095889978306289712),(689,14020088505352482938909),(691,37782916774043986845720624),(701,102815813951542),(702,2515308503280075497729613917339700),(711,9150688575525389566132),(712,1117027414004367540),(713,16712073390),(714,136355885326525),(734,936862535503929483),(750,14351864145614343323654),(751,8486466158039661658246),(752,14942159955973048975366),(753,14315123789751604543522),(754,15089887040847405711394),(755,3449143),(756,2810167),(757,3547451),(758,37782916774058281973399612),(759,3481873),(760,16107888814),(762,1058448728715903115),(763,3318037),(764,3514649),(765,3547417),(766,3416349),(767,3514653),(768,3547421),(769,14352044313792586801162),(770,2271899778577775211286597128749090),(771,14499591248083033849922),(772,7121285487298574753916),(773,1765472633694765134),(774,51133398040592),(775,3186983),(777,3187043),(778,262473513392650549699564290058),(780,3350827),(781,83022993629238),(782,11437526296992653131814),(783,14020966716625669070901),(784,2892087),(786,4611978784841981575194),(788,3547447),(789,3383611),(790,3416379),(793,14020088512500852293692),(794,80273610948675),(800,3547457),(801,3357703773920434716701),(802,2028448957264014187361744988487686),(803,120410617757883),(804,1139516821147566234),(805,3252579),(806,14942425704639981224002),(807,15052993570294320398402),(808,414379550068850710),(809,851283146058317978),(810,3187019),(811,2711851),(812,1035908187906162790),(813,3187027),(814,102816485294234),(816,8670987639222433071242),(817,3514711),(820,2842945),(821,3416411),(822,8892398110452433166478),(823,3514715),(825,1085496717980950733),(826,1089951383434608754),(831,1693481561117065304),(832,1080944184179867760),(834,702641815480746012),(835,1116972981198831736),(836,130307833077937),(837,98967590600758),(839,126455716831366),(840,13651153631026661310546),(841,623994928667413969166757707983),(845,133053592002706),(847,109412615340170),(848,11585118278274758623261),(849,1418702609883955260),(850,1026919683100868776),(851,1860050425496748082),(852,3416435),(853,3449203),(856,1540278906819895321),(859,1441187618846343197),(861,264946976947936814279617339430),(862,1121528814205984976),(863,4464634531777360658457),(866,2454431560583041301546289728946210),(867,8633918497494601515146),(869,113650833504979999760326712),(870,15503130678),(874,1085473624813813926),(877,409875950105501722),(890,684627416971264024),(891,1121528814205870288),(907,4464634531228745654297),(908,1049465718582927530),(923,1049435481946013865),(924,1441187618577842201),(926,80273610948662),(928,837749804301860922),(930,968379483135492160),(931,8486488679886492393677),(933,927821796849270862),(935,963869287847886934),(936,981864992377716826),(937,8707921659765894537359),(939,4746653366473757432139193024839814),(941,9298244509316563935374),(943,103366643826845),(945,37782916774058281436413978),(947,4612172457219889520669),(949,1135006073687965820),(951,1139540462862295197),(956,1085463728873414798),(957,1058449279075868826),(958,8892398111550401233038),(959,8892380109248801398926),(960,1085463729074946190),(961,118207634554934),(964,120406792102030),(1048,76171477310752275358351477),(1064,1040440927074992270),(1065,15436726385),(1066,9150670557827942441133),(1067,113813011112078),(1068,16108011694),(1069,1117019161626460249),(1070,1035924132972314758),(1071,1117024659184681049),(1072,8671005638774582501510),(1073,3449209),(1074,3088705),(1075,4464634540573453647920),(1076,4243165518152600313878),(1077,544999332760977464),(1078,4464621029224211488785),(1079,544999332492476472),(1080,1053937981860438159),(1081,4464580488031405129753),(1082,113809789468811),(1083,2892091),(1084,1080990364070625361),(1085,990912328437547147),(1086,1445722007819452472),(1087,1058466873409683663),(1088,1058448728514674830),(1089,1139544860908757171),(1090,1080983767806247005),(1091,1585335794418778192),(1092,1058460275534569647),(1093,8855139778499468304443),(1094,193521630511121),(1095,113811266068646),(1096,16108011627),(1097,1585386929964130384),(1098,1094477525801844870),(1099,1080959577744744497),(1100,1058470170803429515),(1101,139104596893867),(1102,2629947),(1103,1139543212648366288),(1104,1121528814205984944),(1105,1139543212648317130),(1106,1139531116141191322),(1107,4612231017210393067580),(1108,963850593868234838),(1109,9597206582),(1110,1134987380043858044),(1111,80273946492982),(1112,3514721),(1113,2892097),(1114,21542699088),(1115,37783396492986988710199325),(1116,707150362641645626),(1117,3383643),(1118,2892123),(1119,2842939),(1120,4464580488581832179760),(1121,414375150545764400),(1122,1134987379708313724),(1123,864771402066083904),(1124,3383607),(1125,4464634531777360658488),(1126,2629943),(1127,2398324453952576495638),(1128,16980418780),(1129,3449175),(1130,3383639),(1131,72846488431799447537066040),(1132,1117010368217661497),(1133,1139536064883155144),(1134,136353803870262),(1135,2892119),(1136,3416445),(1137,113811198787734),(1138,7896075762191498395706),(1139,1117010361103884343),(1140,113811266068650),(1141,14315123807345938333762),(1142,120960977100942),(1143,16980418748),(1144,1139516821147631770),(1145,414379548592275504),(1146,120409073827982),(1147,102814740168794),(1148,1058448728581857446),(1149,96217603424395),(1150,102816082477195),(1151,1062978718233223343),(1152,1085473625686343855),(1153,18136064262251954405949466),(1154,1094504467595583658),(1155,896312544523829383),(1156,1135013220848730224),(1157,1139543212648267893),(1158,1139543210836205744),(1159,8929251051358054056050),(1160,8486484121853924925523),(1161,1134992872366907451),(1162,8486340029205837258813),(1163,8929061886975671803965),(1164,120960977617043),(1165,9298212941231439749181),(1166,120960977551507),(1167,126458200178774),(1168,932347939015483531),(1169,74962293209726508034556072),(1170,16108044391),(1171,132505715417264),(1172,16108044462),(1173,70729023428980979902234762),(1174,1085463728604979342),(1175,614082942625253196752686088209),(1176,131955691233424),(1177,1040445877024571527),(1178,136351858401432),(1179,8634058125027579388042),(1180,8634058125027579117706),(1181,3383667),(1182,76171219020309195453202601),(1183,8634062630277010899082),(1184,986406528444915883),(1185,4612208486566060326968),(1186,103366643761203),(1187,968387732895555719),(1188,1116998822876577960),(1189,129204361674891),(1190,14429339750),(1192,7651246166),(1193,102816753819802),(1194,37783396497499936803749944),(1195,113808983547975),(1196,9335137998015349260457),(1197,8043744272225300602907),(1198,1693481561117065272),(1199,13872496542212319518776),(1200,1693419988129865753),(1201,8892375592454631850127),(1203,1445753894462185570),(1204,1035924132972388494),(1205,8053899350),(1206,9150639008432972570679),(1208,8053997654),(1209,7651115062),(1210,117657945956491),(1211,963854992854335627),(1212,936862532081139847),(1213,13651153631026661179442),(1214,133605024997462),(1215,1053944579265749130),(1216,8633913992245169733770),(1217,1135028616293875868),(1218,1085496717980852429),(1219,1116976274834137143),(1220,1445688469694529562),(1221,76171218835662161023672476),(1222,103366643761309),(1223,120960977617083),(1224,1058449279075868829),(1225,76170997632377407489564826),(1226,113257751429198),(1227,10335928343),(1228,16242229475),(1229,3121467),(1230,129207784136843),(1231,129207784259693),(1232,1058466322848465038),(1233,8892393606303452627088),(1234,129207784038539),(1235,1441218405574565936),(1236,1589837195895308344),(1237,1139543212648317098),(1238,96216797241383),(1239,932356185352691847),(1240,1103503419372044444),(1241,9335115470669551730844),(1242,1058448728581857422),(1243,1139544862318485724),(1244,16710811702),(1245,5973131289),(1246,13651108582383788974135),(1247,2040035),(1248,114363102445743),(1249,9335079442422691348680),(1250,114363102478471),(1251,74962403921718345767469234),(1252,1089973925906169995),(1253,139102986403957),(1254,990912328639144083),(1255,80273879416966),(1256,130303873360014),(1257,103915594293390),(1259,96218677321870),(1260,94911671576630870917136428),(1261,11585073225236054728730),(1262,846779545692643467),(1264,1085481323140268174),(1265,981886983818403975),(1266,1085497268072218825),(1267,1094478076094881962),(1268,102814740168758),(1269,131955220422673),(1270,9298248997517256466510),(1271,13892731023),(1272,1040455769877454919),(1273,1139544860908855483),(1274,1139540462862344379),(1275,9150449786876590481433),(1276,113810661916807),(1277,111612175499403),(1278,986404330495197326),(1279,1040449725315760270),(1280,7084252354570109820987),(1281,114363102478511),(1282,932356184748441735),(1283,120410952851598),(1284,74962293209726508034818248),(1285,9298280541963685331113),(1286,127006478893120),(1287,71032730812578761746538634),(1288,13872496542762007986201),(1289,113813011087535),(1290,1058466322915647686),(1291,9003105586046356021395),(1292,120410617782426),(1293,15502876726),(1294,133056142303399),(1295,1441220604597829661),(1296,120409141239986),(1297,117657945710681),(1298,96768433021074),(1299,1121528813870252208),(1300,23019061328),(1301,396364601333694486),(1302,132502963167313),(1304,134702725243050),(1305,1558314196654440474),(1306,995415378108162204),(1307,76473745632148873740386504),(1308,109411608748178),(1309,128108541042822),(1310,1089974476467503274),(1311,1139539913509396685),(1312,1139539913509298381),(1313,1040428282691272873),(1314,1139544861915447469),(1315,869298644482064438),(1316,103366643761299),(1317,1085497266528559277),(1318,614091105752709613889171071176),(1319,103367400792108542938767439),(1320,8523422699330979070151),(1321,626467483757186866425871523994),(1322,9335079442422691332250),(1323,126458199367766),(1324,69521130771167260804972683),(1326,3394597274163891191830),(1327,9298240006267967611082),(1329,563009333223882812),(1330,1085481323207401670),(1331,1058452027854921882),(1332,1139544312226996437),(1333,134706416214162),(1334,8707921672962785788108),(1335,579425459663930110651060027592),(1336,98416425296010),(1337,104576400452743212436971546),(1338,132506990280809),(1339,626470808782878213465190285513),(1340,2398346977998698528794),(1341,940939013525403965817992208413),(1342,563009332418404381),(1343,76171182131347190535807180),(1344,846779544618852499),(1345,792729753094414482),(1346,9298023808193931870364),(1347,76473450479738995181469900),(1348,9298023808193931911324),(1349,2271899778577775247328590166507564),(1350,2271899778577775247328590166507581),(1351,2271889873848535090615370251567138),(1352,98416425255046),(1353,8412701700842472407194),(1354,1121523865061097589),(1355,1085496718383251629),(1356,1139543212648267957),(1357,9335169527061367455956),(1358,132506990542953),(1359,1062978719844114637),(1360,175933739245628),(1361,76473450448192904250106013),(1362,132506990485703),(1363,70730646787495461475434630),(1364,70730278001249820706291850),(1365,1139536064882999453),(1366,1080994218401956011),(1367,788210208669253766),(1368,8892127876879786115216),(1369,623997044324487282614945054891),(1370,7933032298534611050635),(1371,1441187618846277661),(1372,8412701699742960402574),(1373,1441220604597854264),(1374,1058470171944542378),(1375,132506990485680),(1376,1441220604597854256),(1377,1058466873409249419),(1378,9335151499467107565724),(1379,1139547609687875765),(1380,134706416558269),(1383,11437499272096421175334),(1384,1085473625619234989),(1386,72846488287684261340446776),(1387,76171182131347188388020378),(1388,9335151511563211866284),(1389,13872514559911175979064),(1390,1090003058870067217),(1391,1139544862318100653),(1392,869297544769167533),(1393,120410684416142),(1394,1089992620221554834),(1395,73450324179379335143145558),(1396,72846267097939447437975686),(1397,981868841540862042),(1398,127007553347719),(1399,1053963823470960778),(1400,1049465171377447046),(1401,1121528814205788361),(1402,129207784546474),(1403,193522435817501),(1404,1085496717980590253),(1405,11031450212346624032774),(1406,8929021365024385925136),(1407,792729753027199111),(1408,8412584591307564245127),(1409,8412526042313250930856),(1410,120409074057386),(1411,102816149790859),(1412,8707709930654252056605),(1413,842269349062525062),(1414,103366643761291),(1415,846779546095444138),(1416,846779546095444141),(1417,9335169527061367193780),(1418,864790096045736000),(1419,58035339234529919429312576),(1420,9298244509318241452204),(1421,842264949606695046),(1422,102814606057614),(1423,99517547561103),(1424,1085463729074913426),(1425,864793943195304000),(1426,102816753819818),(1427,1053944579802652841),(1428,9335142475223274987690),(1429,995415378779332754),(1430,9335169526511208620205),(1431,1139539913509036205),(1432,842269349196808334),(1433,138553096110173),(1434,1116978479696125980),(1435,1117012564556595289),(1436,837755298839748666),(1437,85768148836406),(1438,1139543212648366256),(1439,1035929630933377194),(1440,833262699832221838),(1441,96217603424391),(1442,118209245298823),(1443,309521584070495362819591184401),(1444,103366643761295),(1445,120409141239978),(1446,8929070911222122234002),(1447,1116971880478810191),(1448,623994626140594960057253593254),(1449,626471413208682846405227020459),(1450,1058470170803527855),(1451,8670811983991209574535),(1452,932341339932147846),(1453,96218677297287),(1454,1053969871657287846),(1455,73753441132047226266411154),(1456,1040428282691043463),(1457,96768768532615),(1458,9335115476167445512380),(1459,1085497268139139241),(1460,1139516821147680944),(1461,1139547610761617589),(1462,1139544862318485692),(1464,990912328639144093),(1465,8117274542246028476477),(1466,1058466322915647630),(1467,1117010365533331510),(1468,1085496714558021774),(1469,120407731691654),(1470,136353804386393),(1471,963883580156223566),(1472,1053925882802675799),(1473,1089954680358510679),(1474,128104850071694),(1475,7932888164652555518086),(1476,8634058125027780444298),(1477,15235178663),(1478,842264949942206598),(1479,6936818041062713122950),(1480,9335156008563756302517),(1481,3394561233270834855965),(1482,84122774093878),(1483,8744598960837414461610),(1484,1053963822531436699),(1485,4612208486566060294173),(1486,96768768688283),(1487,8670996655768945770638),(1488,9150454358653925695640),(1489,15637995687),(1490,1135020365459718225),(1491,927827294809628700),(1492,8744810635517526139046),(1493,130305752514731),(1494,16175112368),(1495,4746653365566915461945481910894726),(1496,4746653365566915461932287771361414),(1497,69521130766643865874161798),(1498,792729752087707787),(1499,8707921672960638042284),(1500,132505044328583),(1501,114852565094406981989916701),(1502,1058466322848489614),(1503,594282251329500161835642519694),(1504,9298240006267967209642),(1505,564555066033151200969620537478),(1506,8412584591307564245134),(1507,1116991675178483832),(1508,8671005660219421343883),(1509,896264710197477398),(1510,9298249001915302977622),(1511,8707921672962987221147),(1512,8892389113699277291697),(1513,1058449279075877039),(1514,9150634513636217192623),(1515,68915893012529460567990440),(1516,72846488553454369823391887),(1517,76473708765689468830515373),(1518,1062978719843836079),(1519,124806650757288),(1520,68915413320611904489603206),(1521,8929206002164486258781),(1522,1117025756884410422),(1523,1121502422705234089),(1524,842270998598623371),(1525,626472622208523650349258932401),(1526,9298240006267967250602),(1527,8671010152272834715817),(1528,8080516174183870578843),(1529,11437499272096421175318),(1530,1139513522210095258),(1531,810742502202212376),(1532,1053941280395296874),(1533,8412526040113959207050),(1534,927840490828922958),(1535,15053106169082238533698),(1536,846779546430816403),(1537,8043744255183340355613),(1538,1324114368224616471),(1539,1414224301640867890),(1540,1751956332824813574),(1543,69823362077430136337154134),(1544,2535548816574497813491397035114502),(1545,70729798237268071574225031),(1546,64685169089639385337479254),(1547,1058466322915647623),(1548,986402681496125579),(1549,7895994673756424454230),(1550,8892294512816187367510),(1551,1094492370080809017),(1552,1085496716705767594),(1554,113811198754843),(1556,5132046388459559026947781702262870),(1560,76473450484243694521901232),(1561,128108541042831),(1565,126458199416918),(1566,1558295504352665629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457737,get4 s2457737 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457737 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20143f48345090d 0x132c40385250a52 0x1d3c1608129090f 0x201c0f881e703da) (w 0x20343c987ad03e6 0x2c9a160c16d01aa 0x1752265c18f167a 0x15fe15a82db046a)) (q (w 0x3544068c290ba1 0x15bc2e58ad48d2f 0x4b44738b7d0d2e 0x15fc15b874f1016) (w 0x1e4c06a880d02da 0x168c0b28ae68d2f 0xd2c27b8a4303aa 0xf8c2e883690a3e))) (q (q (w 0x38c4ad84430882 0x17ac4ed43e38e9e 0x21b444689510d06 0x239c372870316fa) (w 0xf8c405812f025a 0xadc15c828b0f26 0x15fc3d68697100e 0x5b406a880d0582)) (q (w 0x201c4e5892e87c7 0x239c372826d0996 0xf8c16d812f025a 0x35440687930afe) (w 0xf8e160880b02da 0x20145d4815f0d75 0x121c3d68b3d0a96 0x19ec43185ad0992)))) (q (q (q (w 0x4b44738b7d0902 0x1e4c3d6812f0252 0x202c0b680d5101a 0xb061f184470582) (w 0xf8e01984d7100d 0x121e29385991005 0x20340b683e30581 0x218c4ae40d581aa)) (q (w 0x35606a877682db 0x156a160c5890675 0x5741ebc55707ae 0x179430983e38d6a) (w 0x1a341f144cb8bc6 0x135e288854c87c7 0x15fe2b6809f16bd 0x140c4d280491571))) (q (q (w 0x181c33384168c27 0x7040e48500882f 0x9d404680a88ccf 0x193434a408d84f2) (w 0x8d411985d28153 0x1a36022892a8c9b 0x1a562a68abf16c9 0x152a34bc673146d)) (q (w 0x249441946b5831e 0x14b43fb46bb9122 0x113440c48e7907e 0x16fc2d54925909e) (w 0x3822dfc6b90596 0x65c58c492b8032 0x15661dc8558925f 0x1fe24a7c19f13b9))))) (q (q (q (q (w 0x120424184090726 0x257603981d892b7 0x259616e82e107ed 0x2d824b7c4dd0a9d) (w 0x78416749cb80e6 0x275a4eec24b13ab 0x11342e249df80da 0x296e14f8722945f)) (q (w 0x29860e581c71141 0x1bba565c07303b5 0x256e4ad84810812 0x2b3629685250fe9) (w 0x2b4e3998ba705c9 0x116c4278ba505c9 0x1e7a4adc95b15a6 0x1baa569c79b09aa))) (q (q (w 0x27ae4f586e30722 0x121422683930fd5 0x7a40eb4ad58902 0x14d437c41e9832e) (w 0x27dc37e4535930e 0x2c5fd49f7930e 0x243e415890e95cf 0xa6e02684f70535)) (q (w 0x2c9e378844d0dcd 0x422c84550c9d 0x127424c85a688ab 0x17141ad8a8c88b3) (w 0x3e407a4a8d8b82 0x3e62238a9881eb 0x16b25afc2ad0d49 0x1d3a5b0c24f0812)))) (q (q (q (w 0x93c3fc4b6f8552 0x93c5e34bfb8f22 0x9242f2468b8d16 0x1c00686849817) (w 0x343404c0d8016 0x156a611c00b000e 0x2c62613c2090772 0x204a614c54b0396)) (q (w 0xfd2615c843089a 0x1c7a17dc3f305f6 0x7045734c2d889e 0x2f6a61ac18d185f) (w 0xcc4204c37856e 0x2f7a61cc843107a 0x80a61fc2b7056a 0xb6a101c15302ae))) (q (q (w 0x1c3a841f783ee 0x106a3a8c00d0016 0x209c611441b8a22 0x1c0420a87f89847) (w 0x1d4640787509883 0x1b5a621c4150f79 0x31041c986ef082a 0x30a622c4810906)) (q (w 0x10544274c4795ce 0x310c37d4c498e26 0x312e22d87329887 0x3136391845b0ff5) (w 0x1214240844d1749 0x31142268c48989f 0x1c4c205880c98a3 0x312e625884e98a7)))))) (q (q (q (q (q (w 0x1c22627cc51189d 0x2f342e24c518816 0x30da62ac80d1016 0x14445db4c3782ae) (w 0x206c59b8ad4976f 0x2b566228c4f164e 0x2c9e3fb83930dd9 0x7da25ec4bd0a9d)) (q (w 0x1c5f041f7856e 0x95456c4b378016 0x163c15b8a4484ab 0x1eba15bc2b70a32) (w 0x136458c458f9672 0x2ce60a881fb148b 0x140a330c3450cc1 0x1ca46064be1827e))) (q (q (w 0xd0c52f80c88e53 0x116c5d34c0d85de 0x102c4034ba5974a 0xe1c4f54c578e1a) (w 0x2e044024c598716 0x1bec20587ac9703 0x1bcc205872498b7 0x2e661b38b9898bb)) (q (w 0x30da0bac13502e9 0x55c15b4c378066 0x248e5d68922856f 0x2a2a5edc15717b5) (w 0x126c3024a8b8936 0xaf40ac8aa28c0b 0x2a8e3398c0c857b 0x2aa21d6c2eb0759)))) (q (q (q (w 0x24fc1e783e105de 0x1b9c22786d887c3 0x30360e28ae69553 0x1b6a623c6a5188d) (w 0xcec54e46db81d2 0x19c42f58276953b 0x141e470850698bf 0x2f1a630c0e90e69)) (q (w 0x243a631c2a30542 0x1f62632c2a30542 0x3a44084c6792ca 0x10243d64c698e56) (w 0x20d429787f48f5b 0x14ac41b485390a6 0x14ac41d4c6b907e 0x295c4024c6d9086))) (q (q (w 0x1486290892294af 0x2f22637c52f0ff5 0x10244064bc980da 0x31ce0c3868c98e3) (w 0x31d63db852b0f69 0x31de395852b0e59 0x31e6408852b1025 0x31ee0eb819304f1)) (q (w 0x140463ec1cf0709 0x2eee2288bba98ff 0x20ea640c52d0fe1 0x149c3da4c6f98de) (w 0x10245e34c838f72 0x10244034c858e9e 0x1eb43de4c87908e 0x322e22788189913))))) (q (q (q (q (w 0x20e2646c15f1301 0x75a647c8470a4e 0x4fc5e04c91809a 0x1a0429386589927) (w 0x325e1a2891c992b 0x4ca64cc44f10d1 0x3c43424c9b80c6 0x111c328468581fe)) (q (w 0x194622284430762 0x19ec32088630d95 0x14ec46046cb8d06 0x1b2e36584850a7e) (w 0x23060a0813f0511 0x1102616cc2d0f8d 0x17ac63d4c9d88d6 0x327e1a38ab898f7))) (q (q (w 0x328607f81030d0d 0x4e609c813b0ab5 0x4ee3e5852b0f99 0x3a2dec04d0b79) (w 0x2752651c6590a56 0x1df427f425984b2 0x68c1a4806d070a 0x1df6092870e89ff)) (q (w 0x27564d581c3176d 0x1eaa618c5cf1861 0x220a652c7b50a5e 0x238c1a748838462) (w 0x32044194ca791f6 0x32a619d83809903 0x32ae3ea845b0e3d 0x1fca656c87704f1)))) (q (q (q (w 0x3206640852b0a5e 0x10e02580430bbd 0x1f52657c37d0699 0x262455b4cb1993a) (w 0x32d60cf82889967 0x21ea298c1010a61 0x128c2a4487b820a 0x1ac10f4cb78942)) (q (w 0x32e61e489cc843f 0xa2265dc0e313b5 0x103c3804cbd9282 0x324e0a68c92997f) (w 0x330614f85711285 0x152649c1431925 0x330e4c081ad02a2 0x331607f81030d01))) (q (q (w 0xbd2663c19f10b9 0x1c40914cc9904e 0x2fb44da4ccb819a 0x27dc3c64ccd8342) (w 0x26260c9898893ef 0x20f2630cc611035 0x1532667cacd0a52 0xa5c0fe4cd19752)) (q (w 0x3345484cd381d2 0x1f0c29687cc99ab 0x204c29687ea99af 0x1f0c29787ca99b3) (w 0x1fac297881099b7 0x29361b68a4c99bb 0x337e5668ccf0fe5 0x1ba2670c2930f9d))))))) (q (q (q (q (q (q (w 0x144455f4ce383c6 0x28d61748a3499cb 0x1f3a673c153057d 0x14d4167488b9116) (w 0x296e52d87fa99d3 0x33ae10981970d49 0xa12522c1511489 0x2bfa675c28719d6)) (q (w 0x3c45a24ced83de 0x7741458b0e99df 0xd9c47f4cf18596 0x33c41674cf386e2) (w 0x192e325869899e3 0x23bc2888b651411 0x84c0f686a48d33 0x23bc0d080c3161e))) (q (q (w 0x326c0914cf5854e 0x27b64f687f89937 0x33de3fc852d1081 0x33e63fd852d1085) (w 0x266e5dd899b0d41 0x5a5ddc1d7002d 0x33f65d68cfb83e6 0x5a669c45119a5)) (q (w 0x199c2a64cff80ea 0xc5774d018a2a 0x7f23abc7570852 0xa5c3da4aef81d2) (w 0x7c0b74d038e56 0x22fc18d4d0583ae 0x99c1308b029a0f 0x75461981d684cf)))) (q (q (q (w 0xa9c1308a3c9867 0x23bc133426196d2 0x9840cb8b69054e 0x342603a878484c3) (w 0xe1449983470ce9 0xf5404786449a17 0xf5628e8a4a811f 0x19d2322c5991095)) (q (w 0x1e02525c0c50182 0x40c2fa4d0d80d2 0x343e12787a08beb 0x275a5dac0091769) (w 0xd946574d118342 0x22f645e8432995f 0x24fa689c0bb0f19 0x217268ac1090136))) (q (q (w 0x2cc40054d178342 0xfd268cc19f13ae 0x19dc4494d1b91be 0x347e08f88809a3b) (w 0x24e258dc1691635 0x15c45084d21804e 0x13f428a8ad69a47 0x2b5e12e8a0e8a2b)) (q (w 0x5a692c3b90869 0x2b8c1e74d278342 0x34a61b3834c879f 0x2f0e00580071785) (w 0x31f40d54b7996f2 0x31f60e085bd06a2 0x16e40c4864d15cd 0x151c2a2833b0b12))))) (q (q (q (q (w 0x1b45d94d2b8382 0x6a60d481ad0006 0x9a6134826315cd 0x5a5d9cc33002d) (w 0x2c9451e4d2d91d2 0x16e42a08b649a5f 0x341668281d48a83 0x153c28d84db14dd)) (q (w 0x29be26b854d144e 0x5a698c9bf09f9 0x8243dc4d339406 0x34de04c869a9a6b) (w 0x16e269cc8e3002d 0x2eca1d3c4dd074e 0x1b400b4bb38352 0x34f60fa80169a77))) (q (q (w 0x9e2689cd130df9 0x27da0dec1bd036a 0x82448149f78a6a 0x34fe4b480169207) (w 0x17926a0c1ef1785 0x4542eb45e583be 0x2d065a08b029a87 0x1a5a6a2c4db0a9d)) (q (w 0x8342dc46978a22 0x351e0f58016841b 0xee42184d498a9a 0x353646d85d49a97) (w 0x2bc401289e311c5 0x2dac4ea81cf070e 0xf541a889ab15ce 0x174c52c83671556)))) (q (q (q (w 0x16bc2a184290ba2 0x26fc65b84db09ba 0x5a1eac59b14de 0xd4400185af90ba) (w 0x146c63e8cff070a 0x29bc1ea889f0a92 0xe9a1eac5990b36 0x32dc00688ed0b92)) (q (w 0xbd42c483a68b93 0x273c65b8309000e 0x1d1c1c283470b92 0xf542cc8cff0b36) (w 0xbd446d8530874f 0x6b467f85ae8a63 0x14c426d85b912a6 0x1d1c65b814f0202))) (q (q (w 0x14442cc859b07aa 0x30620a7c3a70b16 0x27f41f645c980d6 0x35341c38237004a) (w 0x271403882f511b6 0xe9c2c5814f1772 0x17242cd8747196e 0x28da0a7c59907aa)) (q (w 0x14740a743a795e6 0x166c1ea8747074e 0x2eca0a7ccb70b32 0x129416043a78a8e) (w 0xa2c0ee88c28583 0x23444778bad088e 0x2d9c2dc43d58f92 0x26ac65148c389ba)))))) (q (q (q (q (q (w 0x1c005800d15ce 0x278c4fc400797be 0x27545ec81d91476 0x236c2a38999074e) (w 0x173c1c583d50742 0xaac2cb85b90b36 0xf5400382330576 0x173c2e688c30716)) (q (w 0x70c0e38d2c800f 0x3744ba4007800e 0x2e001804310ea 0xe84474854516c9) (w 0x1c1c583d5002e 0x10e2888b64801b 0x2c0c280551271 0x236c695854103b2))) (q (q (w 0x10c03a859b0582 0x1c00680170742 0x1752003c38b07aa 0x15145a0400b8582) (w 0x8cc2d885d10a3a 0x5c03a82c1041a 0xe2c1ea80070016 0x29b2003c599029e)) (q (w 0x1dd2005c4fb06ca 0x2c42006cc8115f2 0x136c2dc40dd83d6 0x34a45fe86970c9a) (w 0x13ec3f789b71186 0x7bc59e414f8a22 0x53c2c58bfd09ba 0x26fc00689ab0346)))) (q (q (q (w 0x16640038c810eea 0x360d08cf0800f 0x6520a7cbfb0f85 0x2662106c33d0cae) (w 0xcc43b142338982 0x8cc27e85030a0a 0xa2440680e308a2 0x7445e1822d0556)) (q (w 0x68414588010306 0x30740b14183838e 0x3fc144822d02c7 0x1d403787e91152) (w 0x6840c181db1296 0x8b40b181d48307 0x3fc03a87e90512 0x1a403788a901aa))) (q (q (w 0x1a403788a91492 0xe942a6416381aa 0xb0600680168467 0x117c191820b077d) (w 0x16a42ab855508ba 0x2f340c18c5502d6 0x202c3ec87ff1012 0x238431b893b101a)) (q (w 0xb2431d88630c72 0x2e6a105c1dd0516 0x116c40643a788b6 0x5840188180877f) (w 0x6fc3028a8b0d8a 0xefc2e3811300a6 0x123c40183a70aee 0x18f42fe88e10416))))) (q (q (q (q (w 0xb24392880d0c72 0x38c14582a90556 0x13940d0853d0506 0x122429987d90e9a) (w 0x1b940f987c503ba 0x202c60e821d03ea 0x6061a284448063 0x290c25b8a970e9d)) (q (w 0x82e0d08c1d03aa 0xefe45480f51801 0x2dba1eac44d0901 0x13642a7445d855a) (w 0x12de0fa823288bf 0x136e0d5887112ed 0x65c15181e7161d 0x86010831289bb))) (q (q (w 0xa8e15082a30e9d 0x72e0e581c917a5 0xe141c3833f14a1 0x28410d4313873e) (w 0x15de1cd84828a83 0x16c669781c51625 0x20122e6c97d1011 0x121c46c45d18a4a)) (q (w 0x2014295896a890f 0x8fc0d089448caf 0x174234bc8c90ba2 0x1a5c372c637001a) (w 0x113c219474d8562 0x1f1424386e48ec7 0x30ea372c0d50eee 0x17440d081831486)))) (q (q (q (w 0x41c3fe41838aa2 0x81c3a7853d0306 0x1a5c11f82af0556 0x1c9437288c90ba2) (w 0x3543bb87930e9a 0x60e24385cd0f8a 0x42c1a284a91151 0x5a456546978212)) (q (w 0x11445398b9a8dcb 0x1ff437280f50e4a 0x200c29e80e30d2e 0x14a429382070fd2) (w 0x18dc46488bb047e 0x20342e881a1001a 0x1f142e684870306 0x3d606a87770f26))) (q (q (w 0x14f414188e51739 0x9bc67a8bc10ad2 0x174426e81a10a66 0x60e06a80f50eee) (w 0xa8c5e08bef1331 0x121e26e81a1054e 0x29242608b1f1101 0x13740d085331782)) (q (w 0x28f426e8bc11332 0x17440c184870342 0x3d406a85330eee 0x47c60781da8b9b) (w 0x6843bd8a490206 0x1d361d789c08d2f 0x47c0ed8a35004e 0x140c454843b1a52)))))))) (q (q (q (q (q (q (q (w 0x33cc34b8999133a 0x7c42e68883022e 0xa0c5248b0f147a 0x6840c184870ef6) (w 0x1ddc29980f50ba2 0x2f9c57340f581aa 0x65c56c823100a2 0x6840b188808307)) (q (w 0x201407a815f01aa 0x14f207ac7770a4a 0xdfc263416381fe 0x59c1bfc1d90a9e) (w 0x121e3a78c1d09b2 0x17360ec854518f9 0x121c10880ff17e9 0x1444402852d0fd2))) (q (q (w 0x67c14145d18a3a 0x5a430e88a9040e 0x2b2c60a469782be 0x150c0ec477583b6) (w 0x22a41888073098e 0x174434b8775033e 0x14b43f484870556 0x1746288851d100a)) (q (w 0x15bc2c68a9d0b51 0x1fa424382ab0ba6 0x6840cb88050a5a 0x174431d88631002) (w 0x93c16786371192 0xaac51885d28fff 0x2ca424387e890e3 0x26ac40288710a5a)))) (q (q (q (w 0x3d440385d10ffe 0xb3c31b88c901aa 0x26aa2e8c793049e 0x174452b47ff8342) (w 0x35407a88070ffe 0x220e3268b128ba3 0x1732461c5a50b45 0x1d45098107098a)) (q (w 0x8d44f98b990b9b 0x14b43f4848712a6 0x2c3c441851b1186 0x7cc441c2a705b6) (w 0x20142e887c5186e 0x35407a88070ffe 0x30dc44145d18b4a 0x3d440387ff100a))) (q (q (w 0x17440ee85a501aa 0x146c3ff85cc9107 0x254c11a85d51732 0x121c155864d164a) (w 0x3d440387ff04d6 0x2ac11d426b81aa 0x121c15582110b1a 0x153c2a5833b0a3a)) (q (w 0x20040b484bb1152 0x1694135888f1242 0x77406a80f5100e 0x2a3a055c8830ba2) (w 0xc94010417b82f6 0x59c22f81d9098e 0x14b43f4402189b2 0x1ffc40280ab04d7))))) (q (q (q (q (w 0x295c06a80f5100e 0x35407a88070ffe 0x201c06a87ff0cae 0x129c4b540ab81ea) (w 0xa8c46c895488bf 0x13242a18b0f0516 0x169407a880701aa 0x10ec4e644878a0a)) (q (w 0x22a41a6853d013e 0x7c4d2837d045a 0x15144da88f9161e 0x68427e8af50a06) (w 0x3f43ba8a0e813f 0x2924392899d0d2e 0x170c145829f0ef6 0x18dc31c88c911c2))) (q (q (w 0x7cc3e288d9059e 0x14142d2879303ba 0x201c06a81a109fa 0x27c2a740fd81ea) (w 0x3f4521874f090e 0x35457c81a109fa 0x2c6204fc0f5100e 0xefa07ec54b172e)) (q (w 0x1c921dfc45d129e 0x1b941d3c3bf074e 0x1f1446c852d0fd2 0x201c60e81ef03e6) (w 0x121e2d280d501ea 0x23642d4886519e1 0x3f415184c90f8a 0x3542438b0f1486)))) (q (q (q (w 0x20342d280f5100e 0x3fc5414487900a 0x203404f84868b9b 0x131c18883a6890f) (w 0x1fa443185a90992 0x2364167852d0c76 0x7bc0f981cd0f8a 0x201c06a81dd183a)) (q (w 0x27c40285a501ea 0x1d425d81d8874f 0x24dc24a81d88ba3 0x174458c449580ea) (w 0x3540cb80f5100e 0x201424383a704d6 0x203422f8bcd013e 0x68452b409f8156))) (q (q (w 0x230a22fc0d5074f 0x130c5654487813e 0x1c941df891f00e6 0x150c2dc84030a12) (w 0x13f45928a310a8a 0x6840f78c1d03ba 0xefe405880714ae 0x153c281837d123d)) (q (w 0x341461981d71416 0xe9c07a880706fb 0x3d406a87c5077e 0x202c04f80ab101a) (w 0xa8c16d43bf890e 0x6840cb8a0b04ce 0x7cc1be81f31002 0x354243880b077e)))))) (q (q (q (q (q (w 0x27c05580f5100e 0xb3c4b38030813f 0x7740f987c511b2 0x122407a88070f26) (w 0x2fc460140ab81aa 0x2364392853d1286 0xa8c22e822d0f8a 0x2f340558b0f0516)) (q (w 0x202c0a98809101a 0x201c4cc820b0b32 0x27c24681a101ea 0x144443840ab81aa) (w 0x266410581a10156 0x201c06a809f091a 0x1324433409f81ea 0x2ae2a6854903ba))) (q (q (w 0x1dda105c16d0c75 0x11d41f6409f813e 0xdc42a1819086fb 0x646563858b16d6) (w 0x21bc2b78a171835 0x153c1c5880b16fa 0x91c01981d9008a 0xb6c0c2818f04ca)) (q (w 0x1d3c3bb82a703f6 0x3d440380d5013e 0x7ee06e8776808b 0x3d440380d5054e) (w 0x271c50b843884cb 0x27cc02485110356 0x16140618bf50296 0xa9c13280450426)))) (q (q (q (w 0x27c07a88070066 0x10e44e3404581aa 0x285c0a9821319d6 0x22a40378afe8357) (w 0x1d3c60e8b0f033e 0x174c50b85110356 0x9aa0d5c8010baa 0xbd426f854f0676)) (q (w 0x20142c188010a36 0x161460e8b0f0342 0x16143a78c1d0d2a 0x35404f88010356) (w 0x27c2cb80f5100e 0x9962ce8a568357 0x3d4403809f136e 0xdc61c5848284d7))) (q (q (w 0x9ac22385cf0a9a 0x2364165863f1162 0x1143e2809f0b2e 0x3541558c1d0516) (w 0xb2a135c0f5100e 0x202c46c854b0416 0x9ac2b785810b96 0x6ac14582ab183a)) (q (w 0x27c07a880701aa 0x1163bb80450f8a 0x201c02282af03f5 0x30ca022c0d501ea) (w 0x239415184d9074e 0x5c07a880704de 0x139413241ab81aa 0x27a105c09f03f7))))) (q (q (q (q (w 0x165c018426b983e 0x150c54484fd04d6 0x11404f87931a0a 0x6840d580f5100e) (w 0x117400b820b100a 0x6ae04f859d01aa 0x6840d581ef0e6d 0x35400b820b100a)) (q (w 0x14820d5c0f5100e 0x2bda105c1a10b3a 0x82c58742a39352 0x11404f801701ba) (w 0x6ac06a80f5100e 0x35422f8b0e81bb 0x3d440384d90356 0x27c2cb877701ba))) (q (q (w 0xa0c0d0826481bb 0x37400b8c1d0426 0x3d4403809f0356 0x167404f40dd81aa) (w 0x171c018899e8357 0x165c08387fd08a2 0x201413581a10a7a 0x1c9431c81fb11c2)) (q (w 0x1e4c14582a9059a 0x84c0ee8045101a 0x1f1404f80d5183a 0xc607a880703e6) (w 0x6ac01883a70505 0x3d44038c1d0426 0xc63bb80d5013e 0x225207ec92f01f9)))) (q (q (q (w 0x7c2e6853d160e 0x3f40d081d503ae 0x201c04f804501ba 0x3543bb803101ea) (w 0x1160d088e88063 0x229a04fc25f1201 0x1e8c06ec8dd08b6 0x3d638d87a10f4a)) (q (w 0x3f615682a91605 0x6ae38d829701e9 0x124450484f30851 0x7ee12e89bf093e) (w 0x82e20284070c9d 0x7740f988f30f19 0x174c223828b1862 0x1db43ce8511136e))) (q (q (w 0x1e64294852d0f3e 0x7fc366879a84bf 0x3d2132c78d0a56 0xa9c16a8a47009e) (w 0x2504145811904ca 0x10ec223856f050a 0x1e942cc8be4809f 0x2d8c0a8889b02de)) (q (w 0x15bc4bf81ad1302 0x16e42958ad284cb 0x174c3d28be50a4a 0xecc5b18b4d0d12) (w 0x13c13e8a910132 0x2e5437c83e704ca 0x15bc3cc8ca700ea 0x1341a7879d0876))))))) (q (q (q (q (q (q (w 0x131a027c76d06ce 0x2d2c011804f0cfe 0x12343d1843b171e 0x120433d88630b3a) (w 0x16842cc8b9516ee 0xe7c0994265888e 0x46407a8463054e 0x1e641c382650516)) (q (w 0xd3c2ce85a10b32 0x1e7a132cb9506ce 0x8f432f87a50a0e 0xc1c25c83f511b6) (w 0x111c3cc82f706f6 0x16643d1859d0f42 0x9ae3ce85a10062 0x11943c581ab0f49))) (q (q (w 0x1db419d826508c6 0x9ac1c385250f3e 0x48c0598b9516ee 0x16642d0843b0f32) (w 0xd9c1a7859d0f3a 0xd9c1a783731156 0x8c54841ab876a 0x1db4132c8810a7a)) (q (w 0x16b40db817a84d7 0x27dc0ff8ce904a6 0x1be439d87970f1a 0x218c34186410f46) (w 0x268a129c4810cf6 0x4bc0f981d709ee 0xbe4294879f04a6 0x23541a283f50f22)))) (q (q (q (w 0x120443486770f2a 0x16843d08b770062 0xd9c223859d0b32 0x1a245b14253894e) (w 0xe1c1c484f7042e 0x23541fa82fd0f22 0x27cc22384810cee 0x16742b0879b0ba6)) (q (w 0x102c01286490166 0x33540188a91003a 0x2e5437c82a7050a 0x136c1158254842f) (w 0x1444101425582ae 0x2da42e9825504ca 0x33545a6821b14d6 0xa1404c8649042e))) (q (q (w 0x484324857b054e 0x1e72101c12d025e 0xa140d282070916 0x2f94319828b050e) (w 0x166c4b9879b0f46 0x25d41f785a10b3e 0x24fc115874c842f 0x9ac50c815709b6)) (q (w 0x28644c7847905d6 0x21a41f987950762 0x86c66a8a390062 0x4bc09080b30132) (w 0x19e4470821711aa 0x26ec57b86771276 0x4a438d845b0df2 0x1e8409682030f4a))))) (q (q (q (q (w 0x1e444d0804e842f 0xbdc17e8445131e 0xfd43cd87950762 0x26e42cc886907e6) (w 0xa2c45385c50f46 0x4840598217050a 0x238433b88d508b6 0x1be44dd8af70cf2)) (q (w 0x1e84094871b025a 0xa1a027c2030f4a 0x13e02782891a6e 0x284210bc52b0f39) (w 0x14340a482570af2 0x178417d805306c6 0x1e5451983bb01ce 0xe2c1988217068a))) (q (q (w 0xbdc3c883870712 0xfd418082fd005a 0x25cc3cd87a307e6 0x13c2a8859d0b2e) (w 0x17ec46a88bb10c6 0x1a0c33b867d0cf6 0x80c3d2845b15ee 0x2cc39d878f0f2e)) (q (w 0x1c6c09786dd0242 0x4b437c89bb0252 0x1e540748432805b 0xbdc1c489a10662) (w 0x1e2c46a88bb07ea 0x5264dd8480809f 0xffc39e804d0711 0x13c01880cd0196)))) (q (q (q (w 0x14bc3cd42038166 0x86e01885a1042f 0x111422082530ed9 0x16743d088690f2a) (w 0xfd41d882fd0f36 0x1be44dd821b07e6 0x140c1a4873c8457 0xc412e80cd0196)) (q (w 0x8ac3c88203009e 0x4a438d81210166 0x2354016878b1376 0x4b437c81490cee) (w 0x2f943518278809f 0x141428887a50526 0x167c28184fb0326 0x5264dc803104ba))) (q (q (w 0xe84101c1cf070d 0x168434c830519ca 0x240435a89228457 0x1e94149878d03e6) (w 0x13dc13c828b0456 0xc42d089b90326 0x7cc59f89008457 0x94e14582930f1a)) (q (w 0x170c36488bb1465 0x14143d28be504a6 0x167c2d084fd1356 0xcc44dc803104ba) (w 0x2e1a129c3450f2a 0x1db445588e3019a 0x95601883730692 0x1541ae81851315)))))) (q (q (q (q (q (w 0x284c06581d911c6 0x7cc4d783731156 0x1e340f989af0e7a 0x13fc27d81490a22) (w 0x526137803104ba 0x113c3d28d430e35 0x19bc21984471466 0x1e5427b822b0c62)) (q (w 0xcc41a2825504a6 0x1e0c47141498292 0x97427f814901c6 0x272439e41498062) (w 0x8ae2cf80cd0196 0x67c4e4859d12d1 0x2ec42ca898e84a7 0x1d42ce8597138e))) (q (q (w 0x95e295879a84ab 0x1d412982650f3a 0x2ae2135c9e911c6 0x1e5213ec7990356) (w 0x46438d827d1932 0x19040ee82d085ab 0x17c262866503b2 0xb544c78795126e)) (q (w 0x9ac2cc8b7713ee 0x1e3404d82550f42 0x2e5439e8a910516 0x2e3c016803104ca) (w 0x238c059822b04a6 0x812115c07513d2 0x95a12ac547170a 0xb43ce825516ba)))) (q (q (q (w 0x1d404088e304ca 0x18fc4588892805b 0x1e341c587a319d2 0x121446f805e84ab) (w 0x165c3d0826b8816 0x77437c803104aa 0x1c6a12ac7950716 0x4a416b804f1612)) (q (w 0x268427b879504aa 0xe240e0802d1302 0x945b183b31596 0x27e405980cd018a) (w 0xb6001807511c6 0x131c2a38b850659 0xebc50142558b32 0x145c27b851110ae))) (q (q (w 0x26ec23887a50bae 0x454092878d0df2 0x43408b8129024e 0xb400280030f2a) (w 0x1e2c0ec81dd1596 0x32ca16ac0751102 0xbf63c682fb8522 0x2c42af856b0475)) (q (w 0x804498843f079e 0xb5c0968b0105b2 0xc3c04082fd03e6 0x3cc4d08b750e36) (w 0x7743c582d5068a 0x2b2c0ec88810326 0xb407180050f32 0x24c456240b180ea))))) (q (q (q (q (w 0x113c45e848285ab 0xe2c19880e305fb 0x1c6c4d083890f2a 0x9c4e0802d01e2) (w 0x1e92180c0750162 0x1e7c51983090086 0x121433b85271176 0x45409286f91376)) (q (w 0xe2c3ca8301021a 0xe244e089a10662 0x2c40b480270f36 0x38c00280030f32) (w 0x95a058c075005a 0x1d4001898102d2 0x95a180c0b10f3a 0xc0408389370622))) (q (q (w 0xc01680b10f3a 0x1d4428885c805b 0x2c40268cc28163 0x95e03a8387070a) (w 0x1c6c50d844f14b9 0x6a43ca8031024a 0x2a4c05983ff1472 0x2402488750332)) (q (w 0xc94058837b1986 0xe2c03a879905ee 0x126016822b04ae 0x2dec476827d02dd) (w 0x1cf44c0835102a2 0xe241b2804d035a 0x8ac12b80750092 0x6ac476427d805a)))) (q (q (q (w 0x1b6a0d5c73d06a2 0x4941dc871b1436 0x21d41a389750f2a 0x1e8401881ab0096) (w 0x9f442e859d0b42 0x95c024838906ca 0xb4115878b00ea 0x2e5413586f88093)) (q (w 0x16743d088e30166 0x1e541c585a10062 0xd244e0885d1342 0x12403a80b10712) (w 0x22ec68e404b805a 0xee402580e3086a 0xc4198838b0f2a 0x27044d087a10f46))) (q (q (w 0x16742cc85a10712 0xb403a885d0162 0x19dc241404b8092 0x1e5422781ab9176) (w 0x1e842ce85de84af 0x10c421983b90662 0x1e5422783ef04ae 0x1e7c293879a84af)) (q (w 0x95c01881490b42 0x8ac08080e30f16 0x68c39e835d0e36 0x1d401680490096) (w 0x12b42d641498716 0x218c3cd87a313ee 0x1e8433d859d0b2e 0x1be413584851456))))))))) (q (q (q (q (q (q (q (q (w 0x4a459d804e84af 0x13e059879504ae 0x32c018861b173e 0xe2c0a488e3172a) (w 0x68c39e80750f32 0x52601680490096 0x2bc212bc0e90ec5 0x1e7c3d2889f0972)) (q (w 0x49c36e839b07aa 0x19ac33b82570e36 0xfd4027865f11aa 0x2e54065861b0062) (w 0x1cf43c580b3023a 0x26ca027c79505ee 0x334c57787a50516 0x9f63ca871b089e))) (q (q (w 0x9f4076804f11c5 0x1cf40c9822b0f16 0x2dd41c3802d0346 0xe1427b83410662) (w 0x12402580750292 0x1265c581d4805b 0x121464c83930745 0xb9a025c05f11be)) (q (w 0x13e38d844f06f2 0xb2a0a4c3b90252 0x111c2ea822b8516 0x1e9419c856f085a) (w 0x2dc691895f1422 0x1cec3cb86f913ee 0x2de3c687a30772 0x52405b8125009d)))) (q (q (q (w 0x1e6c17c82ff0b32 0x22ec4318a4f0262 0x19dc33d864111aa 0x12e02583b90d06) (w 0x121424083930c19 0x286c10b404b8096 0xb43c8804b009f 0xb402787908097)) (q (w 0x2b2412f80f4809f 0x1a6c05084410232 0x41c3bd853d0516 0xb43c8852d0f3a) (w 0x91c480878c816f 0x18cc437828b0526 0x5263d1855117ca 0x7740f98b930f19))) (q (q (w 0x327452a871b19ca 0x110422381490f4a 0x121433c88e10f32 0x14443a98ce484fb) (w 0x5243d284770a62 0x23843cc8447086e 0x22bc13e84850cf2 0x144454d430180de)) (q (w 0x5240548460860b 0xc0418287a517ca 0x48c03788af078e 0xfcc1f880b305f2) (w 0x1e3c3cb827d0762 0x218c33c88e111aa 0x14b43ce87a30cf6 0x2dc3c585290f3e))))) (q (q (q (q (w 0x19dc297879b0b32 0xb43c88393090a 0xfbc0258795009e 0x2adc3c640a98aa2) (w 0x5a40ec81dd03e6 0x3cc080871b0e7a 0x1e2c0548105023e 0x1664294879f016e)) (q (w 0x1a0c320852f0f36 0xb43c88393090a 0x12c3ca83ef0aa2 0x15bc12f40a9809e) (w 0x154414880f51196 0xf8205bc7a30e36 0x23d44e482651a2a 0x27dc05b40f5820e))) (q (q (w 0x166410b40b78f1a 0x49c07a878b016e 0x1b74095812f00c6 0x12c3ca804f0152) (w 0xfbc2a8802d0f22 0x12e01687910436 0x1e443d0859d042d 0x23fa016c04b005a)) (q (w 0xa4c0fe404b8a22 0x210c228872c809f 0x1ef412787a68153 0x3d629e8016816f) (w 0x157c14285950881 0x248a0a4c5970ac2 0x131a0fec1510a3a 0x7bc521421b8616)))) (q (q (q (w 0x9f62f48bf284bf 0xc1605d830187ea 0x14f44e34309881e 0x42608483cb0292) (w 0x12440a584f50185 0x52e2ce855d0ad2 0x2aea185c32f000d 0x2022192cbf3119a)) (q (w 0x93c322432f8b42 0xd3e1a488988673 0x88e1d082230675 0x20fa1aec3450c25) (w 0x26ac42243638a4a 0x20dc4cc8c6b0a4e 0x25e04b8a80873f 0x227a1d1c41512e1))) (q (q (w 0x2e521d3c4d7031a 0xac44c643b5849e 0xefe45884828777 0x32ba1f3c6e50ce9) (w 0xac43af43ed808e 0x6960d28b0c87ff 0x10e622189830889 0x205202bc36b00ad)) (q (w 0x254c573436b90d2 0x2ec1fa443f830a 0x263a22fc40b08bb 0x33ac1e7818308f2) (w 0x7cc0f68931050a 0x9940ed893906ca 0x27e401283b316c6 0x1d45c78003019a)))))) (q (q (q (q (q (w 0x60e08e8129025e 0x7644908b630279 0xbc41d743cf80ea 0x2e3c0c183b305da) (w 0x4bc1e781f305ae 0x4a44f14183823a 0x11865d1854e875f 0xe7465484bf03f5)) (q (w 0xba417789850682 0x11d62a2820483f7 0x215c1c2868916c9 0x27d41b48aac890f) (w 0x8c414284871732 0x68456c81d9178a 0xe1a243c2a709ba 0xfc21b2c38906ca))) (q (q (w 0x41c65e448b8762 0xe8418389c08973 0x13160ab8b288987 0xc0028bb907c1) (w 0x137e157890e89b7 0x295227ac4090901 0x5a27fc2eb0786 0x25c091450780e6)) (q (w 0x14362518c0c812f 0x1a1228bc373199d 0xcc003455f8206 0xe5e2338396800f) (w 0x34520ccc1991a19 0x72c5ee45698012 0x13fe17984fe8397 0x2d922b5ccb71411)))) (q (q (q (w 0x28fc551457b91de 0x16561748a4c8b03 0x5ea09bc1370c29 0x167c084417b8932) (w 0xc2612883088213 0x7ea185c0330615 0xb8404741fb85e2 0x12660818d18811f)) (q (w 0x16c2010c1ef0041 0xbc42ca45b1855e 0x42610a81088b2b 0x145210ac0690931) (w 0x55c2d844998342 0x64613181908a2b 0x2bfa0a4c1490ad9 0x3145a1426380e6))) (q (q (w 0x27cc0a5857e8b63 0x21aa0a5c2a7050a 0xaac5ef457f8812 0x42c65a45b9855e) (w 0x172e07182788217 0x311a2e8c1c51245 0x1c722f4c2a711de 0x111c22d84431172)) (q (w 0x2694688460d8856 0x26a41ea4613941e 0x186e5f681d68c2b 0x2c2a68c350a91) (w 0x1e92005caf50a26 0x1936427871312c2 0x3412327c41510d5 0x2dc3c546578336))))) (q (q (q (q (w 0x1f3c1278846816f 0x2c543465f8f3e 0x19fe29488468cfb 0x93c55d46858ff2) (w 0x1a5e22687fa8d2b 0x244c38e829f0f7d 0x1a5e34b87ea8d33 0x1a6e3fc852f1071)) (q (w 0x1ad62218ae50889 0x140a2b3c2930acd 0x231a286c4fb0a1a 0xdf2366c1050202) (w 0x161c057812501be 0x275c3e88bc312ea 0x66402683b10772 0x1f241988351085a))) (q (q (w 0x10ac3e2801700ea 0x37e2048a0c815f 0x2bc1c482f707ea 0x120c33b88d51176) (w 0x16ec00b8075089a 0x90a057c7c50166 0x27dc2328b71191a 0x1e24463437d8266)) (q (w 0x16641be45878b62 0xd1c1d8878d0b0e 0x18a446a8a1307e6 0x28ac341867705ee) (w 0x2bc3e380df090a 0xe941ce85a10f8a 0x4ec29287cf0676 0xe2c3e488e30166)))) (q (q (q (w 0x2be272801700ea 0x37e07984650881 0x102c22f88df15ed 0xbdc4638a070f8a) (w 0x1f5405789c10766 0x1d43e488e314aa 0x26040b4813a86fb 0x1d408386cd08cb)) (q (w 0xdf406f871e8dbb 0xbac37e87cd0dba 0x4ec1c58aec81bf 0x1ac446a8677090a) (w 0xf0c46387c50816 0x1bf406f83b1078e 0xe141d989fc81bf 0x1dbc099437d80ea))) (q (q (w 0x284c0408689086e 0x945b189810faa 0x1f3447189f9015e 0x1d457188c706fa) (w 0x10f450289808787 0x2b8c46383c3020e 0x2bc65843c380ea 0x2d8c3e680810266)) (q (w 0x238c2c381810766 0x1d423240af80ea 0x120a232c0af020e 0xa5c0c986dd995a) (w 0x9c22387d503b6 0x21fc42b89c30716 0x11941a28b751342 0x1e9c07180750f92))))))) (q (q (q (q (q (q (w 0x2bc079871f020e 0xc1c4f087ce815f 0x286417a813b0a4a 0x6043e6878d01be) (w 0x1f2405786cd0b0e 0x26841e140af80ea 0x231c4718587004a 0x37e057807515c6)) (q (w 0xf0e3e585270f9d 0xcec27d83c51331 0x7644c083c30a8a 0xdf41c48311004e) (w 0x1b3408280af087a 0x2be03a87c9020e 0x1f240578c9f01bd 0x26dc3ea40af80ea))) (q (q (w 0x1a7a06fc447089a 0x152a1bec88101fe 0x1d44da88e91756 0x13e40e6825488cb) (w 0x76c26084fc8b0f 0x284c23285450b0e 0x119603a89c10efe 0x21321bdc37b17a1)) (q (w 0x7bc4b7469f97c6 0x12141c78bfe8d9b 0x6ec2f146f98902 0xb2c0bc85c70c3e) (w 0x6c409b4725859a 0x6c613b8275007a 0x175a0dcc31d0371 0x1cde55582f50a36)))) (q (q (q (w 0x266a39dc8bf13b5 0x2f7400b473d8412 0x1d4e2938ce28e9b 0x1eda3afc527103d) (w 0x21023b1c7b90a4a 0x1dbe3e6879d134e 0x1e72055c24f0155 0x14b43964775849e)) (q (w 0x1e0e0238d288eef 0x1f1a3bbc7770e45 0x2fe23c5c705049a 0x7bc4ac478d8a5a) (w 0x1bcc128871a8f27 0x1e5e67d8a268f2b 0x2354464840107e5 0xbd419d8d448f8b))) (q (q (w 0x2e339800a8fd3 0x16b2269c07509a5 0x14f229dc4850a76 0x2a7c54347fd912a) (w 0xaa45af47ff8a22 0x1dec29e81a104be 0x1dc63e48cdb0ee2 0x227a406c2a113cd)) (q (w 0x21dc13d48518086 0x21d6057801690cf 0x220e40182e51071 0x1afa00ec01d12f1) (w 0xd2426846bf9446 0xd242de850089a3 0xc0368cc68b7b 0x14f4542877a911f))))) (q (q (q (q (w 0x223e44780169133 0x15fa44dc52d0e45 0x12bc60448a98ade 0x235432085be9157) (w 0x348c37945bf8cca 0x72c5e048af8f2a 0x14fc53141cb8342 0x32c34345398a72)) (q (w 0x22cc55d48b9819a 0x8540cf8652917b 0x31fc0d34653971e 0xd042898d010a9a) (w 0x2f5a0d3c39d1842 0xebc09148c385ae 0x20344cc43af819a 0x26d40f98bc50c36))) (q (q (w 0x1664682461b8342 0x2e042cd884091b3 0xac02e48dd882a 0x5440cb88d88057) (w 0x174096893480bb 0x2c0a02ecb1915c2 0x27e5d688c3013e 0x239a30ac4150c29)) (q (w 0x19ec4318cf715b6 0x91c2ce85bb189e 0x16ec59c88c31202 0x2eb458384951902) (w 0x16ec215805d0992 0x65c1334495825a 0x13544618d051202 0x1745d684951416)))) (q (q (q (w 0x1c6202ec12f0b76 0xe2c5ea44958386 0x17462e88c3291b3 0x33da472c5a101a9) (w 0x1e1c0c988f591d2 0x247e292884691ff 0x1e1c42088ff03e6 0xb34466824491ff)) (q (w 0x76c471815f0166 0x1d467b48cd99ee 0x248446687a29243 0x23fc3e988f503ba) (w 0x9cc07187870326 0x1a1a138c7bd04e2 0x5a45ad427380da 0x1e1e07f86748d0f))) (q (q (w 0x238c466c5290fed 0x23d4538826491eb 0x14f43bd822d042a 0x1a433a48f59056) (w 0x102457b48ff80de 0x24d61888674925f 0x12124a2c2511095 0x1c41d7494f9706)) (q (w 0xd761ae866092c3 0x212a330c07901b5 0x2324b3c9510812 0xcc4519408d858e) (w 0x2c74092891692d3 0x1d410f8aed0cea 0x14a429387f7106e 0x87e09687d10f0a)))))) (q (q (q (q (q (w 0x68458e83e7073d 0xeac48b8075034a 0x4b43e88785024a 0x4ac422821f0516) (w 0x96c20a86ca843f 0x149c41b85991096 0x96e10f870f108a 0xeae3c280751199)) (q (w 0x15bc4d082d51381 0x28ac128886f05ee 0x166405d8b831096 0x149c3fb883712a2) (w 0x1bb41cd83ab0a52 0x1f4409781290f42 0x1e1410f870f04b6 0xcba10fc8450516))) (q (q (w 0x13e412a425b8812 0x5a437289330712 0x95603989cb0622 0x24dc1ea82f71a35) (w 0x288216ac785102e 0xeae04c89cd0232 0x263c33a84db08d1 0x484132882b0756)) (q (w 0x2d721d5c0f10f0a 0x342c1e783110a8e 0xeac57183350cea 0x3c43c2812104ca) (w 0x213454883fe8757 0xeac49b82d50622 0x239c6358525108a 0x1e140908265107e)))) (q (q (q (w 0x48607883ef0166 0x1e1433a8a9102c5 0x9940378b5684cb 0x48409942658f0a) (w 0x284c4ae81830102 0x20245c188e7003a 0x1406680250046 0x60e1328a4b0f0a)) (q (w 0xeae0ec892d1561 0x23c451082d51099 0x2fd448742d598ca 0x9341ed81e9109a) (w 0x59c16a87d10266 0x149439888450756 0x1c3c059812118d6 0x1e845488265107e))) (q (q (w 0x292c06588091706 0x19d407f878500ea 0x48613288e70306 0x1e1408180030ca5) (w 0x1f42090c1211056 0x7bc1bf4183859a 0x1720f4c4d902ce 0x7d4422405d83e6)) (q (w 0x131c2a3884484cb 0x239c6358525003a 0x8c012883f091a 0x90a16ac78516c6) (w 0x130457c437f84a2 0xf9e22d8482879f 0x65428786190d39 0x6cc01c805309d6))))) (q (q (q (q (w 0x21321f7c1130b8e 0xfba1ffc73108b6 0x18e42fe84d991c2 0x64c0eb81dd059a) (w 0x44c03b848289b7 0xbec31885ff1162 0x1e1414b84db04f2 0xe145d5823280ef)) (q (w 0x1d43bc81f5074a 0x10241ed42338f0a 0x31c4258809049e 0xb1439881330b32) (w 0x205c5cf8c6b0f42 0x1dc07180e911c6 0x20ac1ff82330dda 0x1d442687bb0e62))) (q (q (w 0x90a03bc8450f0a 0x141431488a1128a 0x21342418a7d0d06 0xbee25e83868467) (w 0x8cc197c0bb065d 0x57c3d082fb0716 0x12f63c281f303b2 0x9e451d80e313f1)) (q (w 0x1a0c28285eb0a96 0x136e14b848314fa 0x136c1c58461070d 0x1c3c0c983ff097a) (w 0x7cc09681d703b2 0x21343dd80770fa2 0x21143c280750e62 0x7740f9818280ef)))) (q (q (q (w 0x10cc29b81aa8307 0x205c34f80e90ece 0x1d41c2833116ea 0x1cc4292883f0f0a) (w 0x2e7c40b41ab909a 0xe1641580e301d2 0x6cc01c80530419 0x19ac08982790866)) (q (w 0x120a01cc5fd0c5a 0x1b945bd40538cf2 0x205c0c98b9f03b6 0x14c316803904f2) (w 0x20fc1c283731056 0x24d20d9c78500ea 0x2e7c4d08ae3020a 0x6cc223869f10fe))) (q (q (w 0x6ac1c580810dda 0x149c2928837107e 0x213439882971056 0x14a0d5c78500ea) (w 0x18ac31686c902fa 0xe141b1405384f2 0x75c0c9845b00a6 0x1e1403a80770356)) (q (w 0x21343dd8731052e 0x2a2c0a380ac80a7 0xe3c1c683d9082a 0x120c57b85c50b8e) (w 0x1de22d86770d92 0x4bc42581ff0fa1 0x2b61c58b270d7a 0x1f442d681f314e9)))))))) (q (q (q (q (q (q (w 0x1e1412881ff082a 0x120c33d88630c8a 0x116c2e38505015a 0x289c42540ad8e62) (w 0xe2c593841503ea 0x1b44458848315ee 0x14bc41b87a1015a 0x116c3fb8785108a)) (q (w 0x2320a3c70f0e62 0x18fc50f408d849e 0x1664425862b011a 0x22c40eb88370326) (w 0x77c0f0852f0cee 0x2c9c5c9848303ba 0x4b409587d10dda 0x20a422d8529028e))) (q (q (w 0x1fdc39882970f0a 0x51e207845c811b 0x4b43d080ad0e1d 0x2b63fb8529108a) (w 0x964127820f0361 0x19140ef88290af2 0x2b43e88b930596 0x19042f588e10b8a)) (q (w 0x14bc3418679106e 0x1bb459380830906 0x23422d806311fe 0x14c3fb88e709ca) (w 0x1eec3c28731052e 0x22457d408d909a 0x9e413b81bd032a 0x3dc07d86748113)))) (q (q (q (w 0x3de0d08a30815b 0x54415f811f1a21 0x3ee08a878502a6 0x283a0bec2ab09bd) (w 0x26640e58bdd0cda 0x75c33a802702d2 0x3fc083810303b6 0x1e140d0817d023e)) (q (w 0x26241cf40fb81f6 0x5bc0ec4195859a 0x1e144f1819503ba 0x26da0cac7bb01c6) (w 0x21120d5c511179e 0x8e40d581b38a4e 0x4540468999106e 0x6ce0d988368357))) (q (q (w 0xad40d581950fa1 0x454046828b02a6 0x2e1416b8b3c82a7 0x54c48782bf0366) (w 0x2343c28999165e 0xd9c4d84153822a 0x54c2eb8b6d0876 0x266428884fb023e)) (q (w 0x45408b85d682a7 0x54e2888153032b 0xb2c0d5c3390f41 0x18ac2978637106e) (w 0x2320f0c29304f2 0x7fe2dd826f0252 0x7863fb81e10fa2 0x113440b83450781))))) (q (q (q (q (w 0x116c41f8731088e 0x83642285390a4a 0x83e4508d0f1095 0x1e140cd81c518d6) (w 0x6ae0d58c6a8473 0x2e7c4d080270159 0x1812056c82b0356 0x171c1a981bb09d2)) (q (w 0x28cc226861f0906 0xf9a12cc2cb02f2 0x2b45ba87310716 0x14cc12c88170356) (w 0x342416581d9041a 0x19bc45886370d92 0x77413c86310c56 0x7fc3e886250526))) (q (q (w 0x2b63c2876103c2 0x153c66884bb18d5 0x20da0f0c78509ae 0x239c2978511041e) (w 0x3e424141ff8fee 0x135c0c3838b121e 0x75c11c81ab167a 0xb2c0ff8d0903b2)) (q (w 0x96c24240f98f0a 0x34240ec82fb0716 0x22c43c288e718d6 0x205c0a984fe830f) (w 0x113c4ac8a9b1012 0x1cc448784470812 0xae415a8483090a 0x339415b857b0716)))) (q (q (q (w 0x212c0c3851109ae 0x22c407c87d10066 0x3e40c1878481f3 0x9e4318862b0c6e) (w 0x3e6056884d04de 0x10c425825b18d5 0x20ac1b983a1000e 0x339402141538806)) (q (w 0x12140a988e70087 0x20ac45881e10716 0x60e05d880882a7 0x90c09285a10e1e) (w 0x7640af87a10672 0x10c4738c6b1a12 0x6ae3c2882b03c2 0x1c42584150ef9))) (q (q (w 0x20fc29684850806 0x7fe415838b0086 0x245c0a986270355 0xcbc12141538516) (w 0x764096815f0e1e 0x240412387a11a12 0x239c0c3862718d6 0x1e1402180331096)) (q (w 0x54c3e881e11056 0x16342ed41538516 0x61e1d0833b1556 0x1e8419c88b5059d) (w 0x14bc54c8837088e 0x15140c387f711ce 0x1f440ee882b0716 0x7bc0f5890f03e6)))))) (q (q (q (q (q (w 0x163439b41878f0a 0x14445b6883713ca 0x20ac3fb88e70a5e 0x212c05587a08357) (w 0x2ae2ed856f0b16 0x27945528203073d 0x1f4441580ab1556 0x7ac48781ab03e6)) (q (w 0x1c3a055c78503de 0x270409282f708be 0xce4167863711aa 0x31ac2d087a11012) (w 0x61c0d580ab0a22 0x7bc3e8890f122e 0x54c0ee81f303d6 0x9bc3c280f90516))) (q (q (w 0x176a07cc0ad109a 0x15ec2a641539556 0x54463941ab957e 0x213410f8a788407) (w 0xd8c3e880f9015a 0x8360ee80f9108a 0x83e07c83631089 0x21bc128812d0e1d)) (q (w 0x212c293883704b6 0x1e842ea856f0b16 0x7b40f3890f056a 0x21141cd80ad109a) (w 0x8341628afd01f2 0x87c13c42398f0a 0x17ac056884d041e 0x8e422385770d06)))) (q (q (q (w 0xb1457e80f9108a 0x6ca106c785041a 0x65c26241b381f2 0x2bf40f98adc841f) (w 0x243a11cc7850fa2 0x68429e8a43045a 0x102432242598f0a 0xe24026893884b7)) (q (w 0xbee5c183a2856f 0x16644b3432f8e1e 0x2aec3dd4339894e 0x2aca006c785001a) (w 0x2e8c1c3436389aa 0x10c26b436783b2 0x2c9c1c882648087 0x251a132c3730f0a))) (q (q (w 0x2874281438f868a 0x245c16643919426 0x190433b84830472 0x95c22786711176) (w 0xe441988345102e 0x7743c2807503b6 0x213211cc10f04de 0x2e4c223845b1532)) (q (w 0x7bc0f587d1121e 0x994294884503e6 0x7743c282390fee 0x21ec47686748473) (w 0x23cc3218447102e 0x1f44404891704b6 0x1b9442281f30b42 0x239c635852500ea))))) (q (q (q (q (w 0x1e140878239107e 0x233a087c26f03ba 0x1e842d087d10306 0x21140ed81f302be) (w 0x239c635852500ea 0x60e0ee8785107e 0x8e656086691465 0xe6e4d584bf08c9)) (q (w 0x211442585350d95 0xe7c197839b0b32 0x8e63c28239109a 0x8e41cdc1290fa1) (w 0xe441988345102e 0x7743c2807503b6 0x1cc4092870f0306 0x8e61068193021e))) (q (q (w 0x144415d81870155 0x1e140f781eb121e 0x22c417d84848157 0x2ac4268ac10c7e) (w 0x14a442281f30fa2 0x60c11c87f704ca 0x43c39881250e1e 0x7743c2820d0326)) (q (w 0x8361548990830f 0x142444084031255 0x213433a88ff0266 0xa0c5b68a49045e) (w 0x3dc3e8812111fa 0x83439881a1164a 0x3ec44c422f8f0a 0x243c106822f02fa)))) (q (q (q (w 0x7cc0f781eb03ea 0x1e1a07dc1dd0f0a 0x1fdc41b88e30dca 0x3ec42285290a4e) (w 0x1e1409088fd0342 0x3fc49a893881f7 0x31ac03a88e3020e 0x48447e80fb11ce)) (q (w 0x4944ba40fb8f0a 0x238c2d080e90e62 0x3ec3dd818701c6 0x5f663588e70f0a) (w 0xd1c1c58bcb1425 0x96c0be88171a16 0x1d433a85a11012 0x238c16a80b318d6))) (w 0x1eec0c380e311ce 0xbec78501f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1139547611097399374),(5,72846451628441024945823924),(6,96722994851716648959221816),(7,1053922586415644778),(11,174),(13,569517707961641409315949715604),(14,114363102060679),(16,72846304045474638944657577),(21,82209907568657337927475207),(22,1433654),(24,1753174),(25,139104932995265),(28,69288159443515200121044408734784372753),(31,85837127731351193309552651),(32,111611974123661),(33,9335137998015148032176),(34,1058459724436340911),(36,1022415533516382378),(37,9335137998013403193519),(39,309512818472836928721450778650),(40,626472622208523650349258932396),(41,9298248998071374676082),(42,13356040359),(43,111611974221965),(45,563013731270459452),(46,72846414577305448010981467),(47,12618090910408166268950),(48,9529679895),(50,19109802627393729415829663466943692834),(59,68457777366407806704430533589638291481),(68,427412765734240123797093719597010387025926),(69,846853145309220565352855535686),(70,1135040159487852658),(71,2028471242300489109506482273075206),(75,846779544618819726),(79,596745436506224711679658492057),(84,9298212941231439978587),(85,76473487400253685415256178),(86,8928787144304966844442),(87,986402130733948992),(88,932354536018100358),(91,1116998273186873401),(97,1139516821147631786),(100,8929215044004330766538),(106,14362820694),(107,7159938205905548295122350609023005),(110,614082941629129016219057700893),(111,73753367385587379451158592),(122,129205167079578),(123,1103511113872875695),(124,8929309561861741821978),(125,133053457768562),(126,68915745429563624255717533),(132,9150679555678462664851),(133,986391134678147211),(135,8929021362275606814749),(144,133053457555570),(152,12618090910408166268998),(155,32040223802813787805122570),(156,203417369329699),(157,128658297061440),(158,91819019944070),(159,94018043199622),(160,98416089710726),(161,124804368777350),(163,12618117929805699014681),(164,73450582456313818746601626),(165,9335151513209727836338),(166,95117554827398),(167,1117005970171084857),(169,76473561164708135369670813),(174,194620672491619),(177,1058448728716075155),(181,37783396492985339442855992),(182,1896143544348737592),(183,126455112851590),(184,7711657867097484165263),(185,11843327642267988451354),(186,1819518574713471015),(189,277330306866150144393750085666),(190,1089999764563574898),(192,1058466323049865370),(193,8929278071306416177177),(195,1089968424253612058),(200,626472924403030996824612020377),(202,139104059891867),(204,132502896615563),(210,129205234262155),(211,8892389103253648261258),(212,70730646913613845308473515),(213,1139543212715114672),(214,1053944578930204810),(216,6368939089060312379133258705018920),(217,8929260022265840746522),(220,3166841946426044148030950735741819418986127386),(222,1414190210337841178),(229,9298240006267967332527),(240,76473487400238842612416626),(242,277328793864097631546246447120),(244,8892371099300633370793),(251,1139543209829400749),(252,21542699096),(253,132506923425997),(254,9335169526511208628397),(255,7140034651294170750332812509028466),(256,8855432564711244300430),(257,8634125667475641458857),(261,15052993573043837698114),(263,1139543759182487725),(266,1026923531458699403),(267,15435685942),(268,133053390684339),(269,8560329705973458714759),(271,9335142504364023627837),(272,34760233285634986286137366),(273,76473450479740094760231119),(275,132502896590993),(277,175934544551992),(281,188590895154801294600253428052888160278021899349598230),(286,9298244509318241714379),(297,6899870498174692081803),(298,1058472919918043271),(299,1558295503815794717),(300,4908925025724608165599033334906994),(302,1859799),(303,1085494515534741673),(304,76473745659151227903410351),(305,932341891634372743),(306,1089968424253792335),(307,75264044855604722401665196),(308,9187505471138766872729),(309,4243161012353412309014),(312,9150639005135377096731),(313,74961038556363733322481784),(318,12654984380961251581974),(333,130305953980587),(337,4612231011162810417181),(347,8634058125027579355278),(350,1139543208688459933),(352,1441281085924712504),(361,6369444191570174390306302847287351),(370,193522167373904),(371,414381199403401290),(382,409871551522119706),(384,284752808613717738307371589654),(385,563013731001794589),(386,284752808613717738307371589657),(388,36574249186331140179812377),(389,76473745654670720771915854),(393,69823878784447326914224270),(394,4612231017211802386520),(397,12765561280206010277917),(402,37783174906860530037088278),(403,1094495119531794579),(405,9335151509363786195153),(406,1117024664621293736),(407,133051108442201),(410,116009685147786),(412,133056410042457),(413,1085492868750647503),(414,12175328513094859710474),(423,1058470171138973835),(426,4464634533977927376921),(430,71032804635591001771557038),(433,76171514199766513923522731),(434,113813212414094),(435,8597119600882410184846),(437,594277109557407119936504651798),(440,23624032348),(445,72846451619424479909306545),(446,71031734548770148404281482),(447,11437526291493953937430),(449,41875550232383128860478830525384286350),(450,599234011043618032854153535515),(455,8670956121173276352647),(456,73148682988755893844525223),(459,9335169527061702992077),(461,133051443986496),(467,1139543212648169641),(468,34760011924705551545983001),(469,8892118864732729049230),(470,117112015798416),(471,8043748796172604653703),(473,936862533691826311),(474,5645383805973278761017),(477,139100771664029),(479,28790456400),(481,131956831944768),(487,8892389116445774422183),(490,193522435842136),(491,921139219441970303187357696050),(493,562998336295469085),(495,70729023428980979902242951),(496,599233709255209296722970951818),(497,8276139231400080858977336694308914),(500,139104060383445),(502,119860794843279),(503,63144090313629804176096663906000519185),(508,76472638732917312979525774),(512,93696068076206599713513494),(523,2434136767347830231678982132613144),(524,1121521666105204940),(525,9335137998015349399721),(526,1121521666105114777),(527,8633913992245169840270),(531,1585333595462565913),(532,8486466158589753508040),(535,3394610782213994266650),(540,9298145413631751454874),(543,68915671633577930871070874),(554,2028471238975573999545242628472838),(556,206716307021912),(559,1540278906014588953),(562,8892389116447922110639),(564,1026942225773822109),(568,4612095894376352800816),(570,71636566415978035972210832),(571,1139539913039519898),(574,1035926881885814886),(579,42041703709566067828068589836415844494),(581,1540347076943732806),(582,16242262243),(584,15705358563),(585,139104597278893),(586,8597223173778235056301),(588,76170997623352613364146330),(596,1040445326933483655),(603,1085497266461335697),(604,986406528444940463),(609,1085494517682479279),(610,1139543759182471338),(613,4125806661722910743014263376384913609589063714),(616,1062978718568669323),(617,8634112174271025766570),(619,1139543212648169648),(620,69291769794135040088276771559797112849),(622,106115422871725),(624,1117020816129196200),(625,136349643120727),(630,7708172341677700124820318760296474),(634,193522167414871),(639,1139531116678127770),(643,13892706439),(644,562998336295403549),(646,1058470170803470504),(647,13429734148749316948012),(650,9335169527058078834861),(651,16108044367),(655,1080994218401956012),(656,623996742093032377854448730280),(657,1135039063399170220),(664,9335079442422288679059),(668,563012082002788401),(669,13873536877026454732856),(670,1058448728716075162),(672,133055068405939),(681,4612095889978306289712),(684,13651113095329869389874),(687,102814740168732),(689,14020088505352482938909),(691,4612172457769041354800),(692,8634062628076712550547),(693,9150670557827942711496),(699,193521630543889),(701,1139540462124204220),(702,2515308503280075497729613917339700),(703,544999332760969272),(704,8929282601847367581901),(707,4766938248330156740082952647827598),(711,981886983817895994),(712,1117027414004367540),(713,16712073390),(714,1117025214175879373),(727,126455246864518),(728,96217603448967),(732,1139535512979595432),(734,1062978718636040331),(735,103670001262959567227592760),(740,120410483581067),(741,1414215499172503594),(742,842269899086971035),(744,614091105863399060789456642216),(750,14351864145614343323654),(751,8486466158039661658246),(752,14942159955973048975366),(753,14315123789751604543522),(754,1012665177679242374300435759121),(755,3449143),(756,9334921798841533825192),(757,3547451),(758,37782916774058281973399612),(759,3481873),(760,16107888814),(762,129205167079563),(763,3318037),(764,3514649),(765,3547417),(767,3514653),(768,3547421),(769,14352044313792586801162),(771,14499591248083033849922),(772,7121285487298574753916),(773,1765472633694765134),(774,66196141946249932333359162),(775,3186983),(777,71032730812578761746538665),(778,4612231011163011743769),(781,623992812678263218750029684878),(782,11437526296992653131814),(784,2892087),(788,3547447),(789,3383611),(790,3416379),(793,14020088512500852293692),(794,80273610948675),(800,3547457),(801,3357703773920434716701),(803,120410617757883),(804,1139516821147566234),(805,2990435),(806,13873086586885323587700),(807,544999332760715289),(808,8080583716077814079510),(810,3187019),(811,8671005639326553186472),(812,1035908187906162790),(813,3187027),(814,102816485294234),(815,1117024661869035577),(816,693273021356469244245145993233),(817,3514711),(819,129206173704365),(823,3514715),(825,1085496717980950733),(826,1089951383434608754),(830,626470506330030860124707995828),(831,136355548954703),(832,1080944184179867760),(834,136355549659256),(835,127005338452103),(836,130307833077937),(837,9150395803062139101241),(838,8633913992795529773222),(839,126455716831366),(840,13651153631026661310546),(841,623994928667413969166757707983),(842,11806479223652350386231),(843,1135026966689980494),(844,1135009371148263485),(845,136354878570616),(847,9298249004116675018845),(848,11585118278274758623261),(849,1418702609883955260),(850,1026919683100868776),(851,1860050425496748082),(852,3416435),(853,3449203),(856,1540278906819895321),(858,8929210537655118545042),(859,1441187618846343197),(861,16108044518),(863,64683139704580399499280409),(866,2454431560583041301546289728946210),(867,8633918497494601515146),(869,544997683224911928),(870,1121528812326477993),(874,1085473624813813926),(877,409875950105747485),(878,3394561230522055737370),(882,1040445325121503367),(890,684627416971264024),(891,1121528814205870288),(892,123323420671525002253295682),(907,4464634531228745654297),(908,1049465718582927530),(914,7870515857365382719099762832277538),(916,810742502202245148),(924,1441187618577842201),(925,12802558334100885135386),(926,37783396492986988307603485),(928,837749804301860922),(930,968379483135492160),(931,8486488679886492393677),(933,927821796849270862),(934,129758144512187),(935,963869287847886934),(936,981883686357368922),(937,1035907086716248113),(939,579425459774628592790428836040),(941,9298244509316563935374),(943,15436914801),(945,131957100331066),(947,4612172457219889520669),(949,1135006073687965820),(951,11807033228537447137328),(952,596758130928379004277056815168),(954,1053908840372248633),(955,128656686153756),(957,1058449279075868826),(959,8892380109248801398926),(960,1085463729074946190),(961,995415378242396303),(963,8929066390027154538610),(964,120406792102030),(965,8043645190834743615543),(966,1053941280395296847),(969,9335137998015349252265),(970,702645112874147868),(971,1121528813870252225),(982,963872582959571002),(994,1022573837773095336522956595222),(1012,75264524628591471295561904),(1022,73450914353572713774268550),(1023,76473450479738995382894798),(1030,1094480824873951402),(1048,76171477310752275358351477),(1064,76473450479742294387392700),(1065,16108011726),(1066,9150670557827942441133),(1067,113813011112078),(1068,16108011694),(1069,1117019161626460249),(1070,1035924132972314758),(1071,1117024659184681049),(1072,8671005638774582501510),(1073,3449209),(1074,3088705),(1075,1589803107410591770),(1076,4243165518152600313878),(1077,544999332760977464),(1078,4464621029224211488785),(1079,544999332492476472),(1080,1139540460647653546),(1081,4464580488031405129753),(1082,120410416349248),(1083,2892091),(1084,1080990364070625361),(1086,1445722007819452472),(1087,1058466873409683663),(1088,1058448728514674830),(1089,12987624847057311547472),(1090,1080983767806247005),(1091,1585335794418778192),(1092,1058460275534569647),(1093,8855301932278463569979),(1094,193521630511121),(1095,126457730261131),(1096,16108011627),(1097,1585386929964130384),(1098,1094477525801844870),(1099,1080959577744744497),(1100,623992811276126011666770133146),(1101,113260167520284),(1102,2629947),(1103,1139543212648366288),(1104,1121528814205984944),(1105,1139543212648317130),(1106,1139531116141191322),(1107,4612231017210393067580),(1108,1103448435333980216),(1109,1751957982092255238),(1110,1134987380043858044),(1111,930978063257944152151251673116),(1112,3514721),(1113,2892097),(1114,21542699088),(1115,37783396492986988710199325),(1116,1117010915222438008),(1117,3383643),(1118,1589839392301080632),(1119,2842939),(1120,842257802512646278),(1121,8412584596256037658792),(1122,1134987379708313724),(1123,864771402066083904),(1124,3383607),(1125,4464634531777360658488),(1127,2398324453952576495638),(1128,16980418780),(1129,3449175),(1130,3383639),(1131,72846488431799447537066040),(1132,9150634513084380995665),(1133,1139536064883155144),(1134,1053925882802675737),(1135,2892119),(1136,3416445),(1137,113811198787734),(1138,15503671382),(1139,133056612122738),(1140,113811266068650),(1141,14315123807345938333762),(1142,120960977100942),(1143,16980418748),(1144,1139516821147631770),(1145,414379548592275504),(1146,73148682898669056480395377),(1147,102814740168794),(1148,1058448728581857446),(1149,96217603424395),(1150,102816082477195),(1151,1089967326890156146),(1152,1085473625686343855),(1153,34758831188952601950732314),(1154,1094504467595583658),(1155,896312544523829383),(1156,1135013220848730224),(1157,1139543212648267893),(1158,1139543210836205744),(1160,8486484121853924925523),(1161,1134992872366907451),(1162,8486340029205837258813),(1164,120960977617043),(1165,9298212941231439749181),(1166,120960977551507),(1167,136355548954731),(1168,1117021362193555576),(1169,9150670557827942449320),(1170,1135043460169924701),(1171,132505715417264),(1172,16108044462),(1175,1585335796432035869),(1176,131955691233424),(1179,8634058125027579388042),(1180,8634058125027579117706),(1181,3383667),(1182,76171219020309195453202601),(1183,8634062630277010899082),(1184,986406528444915883),(1185,4612208486566060326968),(1188,1116998822876577960),(1189,129204361674891),(1190,14429339750),(1191,12987597782571882831952),(1192,7651246166),(1193,102816753819802),(1194,37783396497499936803749944),(1195,113808983547975),(1197,106394770402106484743864407),(1198,932341891634348167),(1199,13872496542212319518776),(1200,8043748803869656170631),(1201,8892375592454631850127),(1202,188022327369750),(1204,1558357079889764378),(1205,8053899350),(1206,9150639008432972570679),(1208,8053997654),(1210,117657945956491),(1213,13651153631026661179442),(1215,1053944579265749130),(1216,8633913992245169733770),(1218,1085496717980852429),(1219,1116976274834137143),(1221,76171218835662161023672476),(1225,76170997632377407489564826),(1226,113257751429198),(1227,10335928343),(1228,16242229475),(1230,129207784136843),(1232,1058466322848465038),(1233,8892393606303452627088),(1237,1139543212648317098),(1238,96216797241383),(1239,932356185352691847),(1242,1058448728581857422),(1243,1139544862318485724),(1246,13651108582383788974135),(1247,2040035),(1248,114363102445743),(1249,9335079442422691348680),(1252,1089973925906169995),(1253,1040445325188653191),(1254,990912328639144083),(1256,130303873360014),(1257,103915594293390),(1258,76473450479738993235148974),(1259,96218677321870),(1260,94911671576630870917136428),(1261,11585073225236054728730),(1262,1441187618577784849),(1263,932341341543014539),(1265,981886983818403975),(1269,131955220938833),(1270,9298276038911934242894),(1271,13892731023),(1272,1040455769877454919),(1273,1139544860908855483),(1274,1139540462862344379),(1275,136352327991353),(1276,113810661916807),(1277,111612175499403),(1279,1040449725315760270),(1280,7084252354570109820987),(1281,114363102478511),(1285,9298280541963685331113),(1287,71032730812578761746538634),(1288,13872496542762007986201),(1289,113813011087535),(1290,1058466322915647686),(1292,120410617782426),(1296,120409141239986),(1298,96768433021074),(1299,1121528813870252208),(1300,23019061328),(1301,396364601333694486),(1302,132502963167313),(1303,1711436585662898236),(1304,134702725243050),(1305,1558314196654440474),(1306,121510666248348),(1307,76473745632148873740386504),(1308,109411608748178),(1309,128108541042822),(1310,1089974476467503274),(1312,1139539913509298381),(1313,1040428282691272873),(1314,9298244509318174343337),(1315,869298644482064438),(1316,103366643761299),(1317,1089955232597753970),(1321,626467483757186866425871523994),(1323,128658297241686),(1325,9298086840439994327101),(1326,3394597274163891191830),(1327,9298240006267967611082),(1328,1121528813870096557),(1330,1085481323207401670),(1331,1058452027854921882),(1332,1139544312226996437),(1333,134706416214162),(1338,132506990280809),(1339,626470808782878213465190285513),(1340,2398346977998698528794),(1341,940939013525403965817992208413),(1342,563009332418404381),(1343,76171182131347190535807180),(1345,792729753094414482),(1346,9298023808193931870364),(1347,76473450479738995181469900),(1349,277331515939597768003812868140),(1350,517249969260297448407461202620828797698114),(1352,98416425255046),(1353,8412701700842472407194),(1354,1121523865061097589),(1356,1139543212648267957),(1357,9335169527061367455956),(1360,175933739245628),(1362,132506990485703),(1363,70730646787495461475434630),(1364,981870490338172944),(1365,1139536064882999453),(1367,788210208669253766),(1370,7933032298534611050635),(1372,8412701699742960402574),(1373,1441220604597854264),(1374,1058470171944542378),(1375,132506990485680),(1376,1441220604597854256),(1377,1058466873409249419),(1378,9335151499467107565724),(1379,1139547609687875765),(1381,932341341542989959),(1382,16107815019),(1383,11437499272096421175334),(1384,1085473625619234989),(1386,106394770402113085169139856),(1387,71032435651162783511601290),(1388,9335151511563211866284),(1391,1139544862318100653),(1395,1026919682631098536),(1396,72846267097939447437975686),(1397,981868841540862042),(1398,127007553347719),(1399,27808651491857247890653213),(1401,1121528814205788361),(1402,129207784546474),(1403,193522435817501),(1404,1085496717980590253),(1409,8412526042313250930856),(1410,120409074057386),(1411,102816149790859),(1413,842269349062525062),(1415,846779546095444138),(1418,864790096045736000),(1419,58035339234529919429312576),(1420,9298244509318241452204),(1421,8523238031402606968974),(1422,102814606057614),(1424,1085463729074913426),(1425,864793943195304000),(1427,1089984369185931345),(1429,995415378779332754),(1430,9335169526511208620205),(1431,1139539913509036205),(1432,842269349196808334),(1433,138553096110173),(1434,1116978479696125980),(1435,1026919682631073959),(1436,9298244509318174482601),(1438,1139543212648366256),(1441,96217603424391),(1442,118209245298823),(1443,309521584070495362819591184401),(1444,103366643761295),(1445,120409141239978),(1446,8929070911222122234002),(1447,1116971880478810191),(1448,623994626140594960057253593254),(1449,626471413208682846405227020459),(1450,1058470170803527855),(1452,932341339932147846),(1454,1053969871657287846),(1456,13872496536164938293303),(1457,96768768532615),(1460,1139516821147680944),(1462,1139544862318485692),(1465,8117274542246028476477),(1466,1058466322915647630),(1468,72846451628415734097707150),(1470,136353804386393),(1471,963883580156223566),(1473,1089954680358510679),(1474,128104850071694),(1476,8634058125027780444298),(1478,842264949942206598),(1479,6936818041062713122950),(1480,9335156008563756302517),(1481,3394561233270834855965),(1484,128657693171867),(1487,8670996655768945770638),(1488,9150454358653925695640),(1489,15637995687),(1490,9298086840444423741521),(1491,927827294809628700),(1492,8744810635517526139046),(1493,130305752514731),(1494,16175112368),(1495,4746653365566915461945481910894726),(1498,96768768565387),(1499,76473450479738993033724076),(1501,11812552846),(1502,1058466322848489614),(1503,594282251329500161835642519694),(1504,9298240006267967209642),(1505,8412526041763293757582),(1506,8412584591307564245134),(1507,1116991675178483832),(1508,8671005660219421614219),(1509,896264710197477398),(1513,1058449279075877039),(1515,68915893012529460567990440),(1517,9335169527061702738093),(1518,1062978719843836079),(1519,124806650757288),(1520,8670987639219748421766),(1524,842270998598623371),(1525,626472622208523650349258932401),(1527,8671010152272834715817),(1529,11437499272096421175318),(1531,810742502202212376),(1532,1053941280395296874),(1533,1117005962520567865),(1534,927840490828922958),(1538,1324114368224616471),(1539,1414224301640867890),(1541,1012665177679264895597375979554),(1544,2535548816574497813491397035114502),(1545,70729798237268071574225031),(1547,1058466322915647623),(1553,1080962878159519856),(1554,113811198754843),(1555,111829881506892948957519927),(1556,9298244509318241558704),(1557,1135035763588415581),(1558,981890282352779328),(1559,1026919682966642856),(1561,1049465168827113642),(1564,8633945489401927565418),(1566,1558295504352665629),(1567,1139535513248047272),(1568,1117005967486820430),(1569,1116994972370542650),(1570,12987624833859011608668),(1572,1135043455740772441),(1573,1135043456009175133),(1574,1135020366264770638),(1576,1035911484024758359),(1577,1135024764043100249),(1579,1080981568514555993),(1580,1080972771884908625),(1581,963872585039945786),(1582,963856092365529116),(1583,1562782060006227994),(1584,9298140883638609731611),(1585,9150454359204419666040),(1587,188030850195478),(1588,8486484144393913065499),(1589,133056612319346),(1590,138554170458236),(1591,138553901826172),(1592,1135024762164027481),(1594,128658297012282),(1595,128658296766492),(1596,128658297274458),(1597,130872714015405558066536474),(1600,15705358542),(1601,131956831895610),(1602,9150548929847785488473),(1603,1117024663345430617),(1604,1117010367815032890),(1605,1117012562409136157),(1607,136355549855864),(1608,914327493124669579),(1609,9298240006262598221958),(1610,1080990364205138054),(1611,1058466873409659027),(1613,7084337940011500634262),(1614,1139531116342124698),(1616,1116995522328051832),(1618,126457663143994),(1621,1135012669683376192),(1628,990912328974688403),(1629,11585253399457786454071),(1631,7600743172038122463310),(1632,37783396492987538466078749),(1634,1080966725309087856),(1636,1080980472493310064),(1637,118211392782471),(1638,76171182131347188388061326),(1641,4612095886679368613917),(1643,128656686448704),(1644,128657491869786),(1645,126457663193152),(1646,126458468614234),(1647,16108044494),(1648,8855301915236033339451),(1650,1139543212648112304),(1651,7084401006900166336668),(1652,1441288230401482800),(1654,1085463728806281351),(1655,968376735967191175),(1659,136355147006072),(1660,138554170261628),(1661,16174817457),(1662,16175112385),(1663,1695887),(1665,8486340029207381065789),(1666,1035924683063902376),(1667,11621863147636018077725),(1672,1058448728514699406),(1673,864774697177841687),(1675,8671005645373866885254),(1679,1058448728514674843),(1680,70730204160208885702017159),(1682,12765664862997775466522),(1683,15772115115),(1684,995415378242396298),(1686,13892976810),(1687,1089974476467544234),(1688,136905037275306),(1689,13960339658),(1690,8855274888140710928435),(1692,13892796566),(1693,13892706443),(1694,16174686353),(1695,126455246938254),(1696,72846193157824270782791822),(1697,1139540462862049435),(1699,16174686381),(1700,132506990543021),(1701,12765664863547799822362),(1702,9335151504965135564988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457737 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3044bf81830e1d 0x239c471817d0012 0x1eec0c380e30f0a 0x2234422417d81f6) (w 0x213431f80ab1162 0x1f441268471059e 0x1cc409381290dda 0x1d40c08385102e)) (q (w 0x61c07181dd0f0a 0x60e0be80fb0f76 0x7cc32087390fa1 0x14a424288450d06) (w 0x2e0c0c187f704ca 0x32c3d0870f1012 0x7743c2809b0182 0xdc0178c108307))) (q (q (w 0xac03d807d0906 0x18f431f85ef1162 0x1f44387884d1582 0x1cc40f981250156) (w 0x14a408786ed108a 0x1640e7807f04ca 0x60c47181230fee 0x20a43f187610106)) (q (w 0x61c07181dd0f0a 0xae0be80fb0f76 0x18fc45883390909 0x4cc055884d1582) (w 0x14bc41b826503ba 0x21140f987d103ea 0x1cc2017c7850a52 0x292c09281a3021e)))) (q (q (q (w 0xac47f812302fa 0x3ec3dd818701c6 0x253c40440378f0a 0x19d41d98b450716) (w 0x57c31f894b1162 0x1f4412688cf059e 0xe143d087310252 0xdc387802f0fee)) (q (w 0xac47f81230166 0x1eec0c380e302fa 0xae3c281dd01f6 0x22c406d80790909) (w 0x90c5c186270bf2 0x32c467824d1012 0x2cc5b186750f42 0x1d40ec815f0e1e))) (q (q (w 0x1e1401588e90346 0x6cc4e58674805f 0x68c0c980e301da 0x1e1447481a10f76) (w 0x1bb401787d0806f 0xdc47181270252 0x14ea017c02b0f0a 0x18bc12888b110c6)) (q (w 0x1e8413c884b0c62 0x2114197821f0b32 0x2b40d980f9109a 0x1eec0178731070a) (w 0x23a40c9870f0342 0xbe015878500ea 0xe844a68531019d 0x205c02981e1114a))))) (q (q (q (q (w 0x3e407180e911c6 0x23a40c9882b04de 0x238a01bc7310f0a 0x1e140908b070f0e) (w 0x1ee1b3854e80f3 0x2aec145884d03fe 0x232445886370596 0x1f4412682430c4e)) (q (w 0xdc07189970252 0x1e8403c87bb01f2 0x149429589cb108a 0x57c017883f18d6) (w 0x23a403a819303b2 0xbe387802b0f0a 0xe6a01bc4bb1679 0x2c9a03cc6411576))) (q (q (w 0x202203fc483024e 0x19d41d883c90d62 0x113440b8ac30882 0x1994341807f088e) (w 0x1fe01788e70e1e 0x1fc03c824d0735 0x1c3c0158037109a 0x20dc294884511ce)) (q (w 0x1e601787f70a5e 0x18fc458832f0909 0x2134145804280ff 0x93403f800d0596) (w 0x18c59381290fa2 0x1e14415807903b2 0x2114473870f0056 0x3601787f70a52)))) (q (q (q (w 0x19441a1829b1345 0x16845be89510176 0x3e407488170b32 0x7540ec819300c6) (w 0x239c387802b0f0a 0x34398852f106e 0x1fdc29488450f42 0xdc0464079805e)) (q (w 0xac006807900ff 0x20dc294884511ce 0x1e8413787f70a5e 0x2d8c5a1400d805e) (w 0x360158785001a 0x28cc0448601007d 0x18ac45d80b90d06 0x1dc53e82330906))) (q (q (w 0x1cc440b869f052e 0x2c9c0768101109a 0x2a0c0af80370dda 0x3e40c981d5044e) (w 0x1d843d0800d01c6 0x1c3c01587850fc6 0x14a4422852d11ce 0xbc3fb852f106e)) (q (w 0x2f5c07e8c9a801b 0x2f4c0d08a430b9a 0x20dc00687bb0242 0xbc3fb88e70a5e) (w 0x3601587851056 0x964017c3cf03a9 0x2f4c0d08845106e 0x1fdc47388f50a5e)))))) (q (q (q (q (q (w 0x1e14015812111c6 0x9c49c88e6807f 0x23fc33a81a103b2 0xfc08380ff1506) (w 0xfe0158785160e 0x23a4422819301f1 0x1e1441f88e70a4a 0x1de01f87bb0056)) (q (w 0x87c3e881e314f1 0x3e4029812d108a 0x1eec09288e90326 0xac09586ed007e) (w 0x38c03b800d0f0a 0x19e430084d880a7 0x1a7c14b84830d06 0x2a0c01b8101109a))) (q (q (w 0x20dc07c819303aa 0x2c9c294852f108a 0x1bb403b80530fee 0xac3c280e30256) (w 0x1eec00681250e62 0x1fc0ea4037807e 0x268a029c1250f0a 0x205c04684770a22)) (q (w 0x64c07c80e90256 0x14bc422883700a6 0x1cc401587f70a52 0xfc3dd800d024a) (w 0x68c5254053806e 0x1e1402988e911c6 0x14e01b800d0056 0x292c40b804d1571)))) (q (q (q (w 0x23a403a88e301d2 0xdc02988e700ee 0x494398803f0f76 0x1e14415802b001a) (w 0x7c51d8962801b 0x7e47c89b516aa 0xba015c543098d 0x30ca017c19b03d6)) (q (w 0x3a438f40378a86 0x15343208aa0807f 0x3a421985050ce2 0x14e14984510ece) (w 0x2c6203bc59f0019 0x1e60f98c291742 0x13a03fc59d0019 0x112c475404f889a))) (q (q (w 0x168401040898892 0x1454136805103d2 0x14943854051891a 0x16842938708811b) (w 0x1c12055c1f30e1a 0x19dc08388bb1a96 0x38c36b800d0aee 0x1dec07b89f3088e)) (q (w 0x17a438681f1054e 0x1c0c0f981e703da 0x7cc386808d0156 0x26bc2968700811b) (w 0x2f4c38580ff0dea 0x254c11a89f31732 0xb6c5e98d2f033e 0x1c22055c2a7011a))))) (q (q (q (q (w 0x1c2c05580510a56 0x23416d8bd304c2 0x2254478408d854e 0x52a055c11f00de) (w 0x61414085e90b0a 0x2b615388ef087e 0x67c05680ab03b1 0xa9c16d84dd161e)) (q (w 0x20342c28b528157 0x7cc0f681e70bd2 0xe1a055c2a70156 0x47c562893106fa) (w 0x26745aa843b1a52 0x27cc153877b022e 0xa9c081877a815b 0x5040b48d1e8173))) (q (q (w 0x292405689990172 0x2b643bd81a10506 0x7cc0f880ab054e 0xa405d8bca8173) (w 0xa601a802d155e 0x3fc0468b7d146a 0x45c0968107023a 0xa201ac0310156)) (q (w 0x47407f808d16fa 0xba401880ab025a 0x27ac01a89f50a3e 0x73c0cf858b03e2) (w 0x8c41428a31039a 0x2e407b81f3054e 0x121a014c1ed0bd2 0x73401482a711de)))) (q (q (q (w 0x17a405c8a31039e 0x2aba014c1f303da 0x47c07f81d902d2 0x18240cf805112a6) (w 0x98469781a10b76 0xa9c055802905b6 0x2ac01482610b46 0xa600b80ab041e)) (q (w 0xd638680bb0f3d 0xee4382840f1031 0x1202028c3f507ee 0xdaa046c88d1552) (w 0x29aa055c035110a 0x3204ec09d0ac2 0x157400640b98b2e 0x3e62da854a81ef))) (q (q (w 0x68407dc52b1081 0x41c49c410f9072 0x1cc18780030243 0x151429388468297) (w 0x2a0c12e814b17ba 0xe1c0028839021e 0x11d2087c30f00e6 0x97404084fd0392)) (q (w 0x268447489d7075e 0x52e1878073070e 0x213a07dc0fb1071 0x45c3e985d7009e) (w 0x64c5d583af022a 0x26840a5881913c6 0xcc407187bd01f6 0x43c18780730712))))))) (q (q (q (q (q (q (w 0x43e3728ca0809f 0xe1c4588b3306e1 0x1a2c013863f0556 0x3c408381db059a) (w 0x1d40ee81c71942 0x1f4c14580ff1506 0x2324121828918c6 0x2f1c166822d0c6e)) (q (w 0x76c4e981dd02be 0x318c3e9828b03ae 0xa1c08ac0750f46 0x84c5bc8846822f) (w 0x20bc692800d0a4e 0x81c12286270cde 0x268419882831032 0x1e8c08a81210712))) (q (q (w 0x2a0c0e8815f01c6 0x20e4013800301fe 0x1b9408b804f1016 0x2a0c0e8810f10ba) (w 0x76a027c11701fe 0x3fc0278acb04e6 0x1d44eb404f822e 0x48c059804e821f)) (q (w 0xbf2027c10f00ea 0xe1c40c83310716 0x76c01387330712 0x1d465080f1020e) (w 0x1a6c027c04f01c6 0xa1c1578bc6821f 0x97c33f41158cba 0x43c02787f9022f)))) (q (q (q (w 0x71c02441218342 0x19741448287178e 0x2f1c24c81210342 0x1260d0865d022a) (w 0x1fe40248117021d 0x3282024c1a1009e 0x2484024c04900de 0x82412481b0821f)) (q (w 0x2414006411582f2 0x27b434b886a822f 0x52e109800c8243 0x320bcc5850019) (w 0x123c006417d8ada 0x61e2a885908307 0x12320d8c8950019 0x159400641b38aa2))) (q (q (w 0x7862c1800c8393 0xf420f1c3c50019 0xf2c00641f18aa2 0x8362a885a283ff) (w 0x2662107c5510431 0x154454d42138aa2 0x87e534800c8433 0x32064c5510191)) (q (w 0x154453b422f864e 0x8d62a886928467 0x2d3211cc5511391 0x15445ed42598aa2) (w 0x97e2a8883084b7 0x1602130c55117d5 0x15441cb42658aa2 0xa062a889ec84e7))))) (q (q (q (q (w 0x28f214dc55107c1 0x42400642af8aa2 0x5260a4800c8213 0x1ad216ac5510989) (w 0x1ff400642e98aa2 0xbee2a88540801b 0x48217ec5510721 0x222c3dc41218aa2)) (q (w 0x33243af82f4864f 0x1aec429850d0682 0xc1878936865f 0x22041b3cc810673) (w 0x2d1408385a100de 0x2744040847486d7 0x26d45078bdd1382 0xdac013816506ce))) (q (q (w 0x41c00185a104ba 0xeaa0b2c06f168a 0xce466f8c8102d2 0x4b45a2810719de) (w 0x2b219cc06f02ca 0xa0c12e8ccd013a 0x6844da82d703e6 0x1bc0b2812f0672)) (q (w 0x30c0e5409d968a 0x2a0c0a0814303e6 0x2b60d080ff0206 0x8545f782130019) (w 0x197426e849f17be 0x11e2061c1a1015a 0x283c2a78cb9075a 0x23a42d0813d1476)))) (q (q (q (w 0x7cc11386d5042a 0x2f7457a81cb0946 0x2b4324865d0186 0x2b604e81a10252) (w 0x2ce45c280751901 0x7cc5d68bd71852 0x54449e4165815a 0x4b42cd8078842b)) (q (w 0x65c6194227815a 0x7cc5d684d504ce 0x9744a9826c84bb 0x5944808215044e) (w 0x5960f980ad025a 0x153c1d681871589 0x2b9c065818f11c6 0x254c12c812f1282))) (q (q (w 0x19241538b6903fa 0x1dc2d081290066 0x5960f98bad02ca 0x16840b280ad0d75) (w 0x2b4296800e82cb 0x2740818b590e96 0x1d2a056c16501fe 0x283c0b2c00f0a5a)) (q (w 0x3fc0a1810716b2 0x23040c3c103013a 0x26ac542409d813a 0x1684109885315f2) (w 0x2b456b8cb90232 0x61c1448a4911c6 0x32020c7c09d0196 0x97647182278b42)))))) (q (q (q (q (q (w 0x2740c780cb030e 0x274065825c831f 0x1dc0c781a1030e 0x63e1278cc0813b) (w 0x97666f84d51901 0x1f0c5fd82810b51 0x23f4034825284db 0x9e204ec187013a)) (q (w 0x3a4228829709da 0x94e68386a0830f 0xa06001806910c1 0x2e4a077c0ef11f5) (w 0x1a0a153c39303ba 0x23cc24081dd18f6 0x1eac29687b68673 0x18dc4648bf286cf))) (q (q (w 0x175428d8b9086d7 0x9d21c2c15b0bae 0x21dc24143918d46 0xe6e4588ad4872f) (w 0x113c36d80d70905 0x20b43b287d30e66 0x237c098439f8f7a 0xe8e227840909ea)) (q (w 0x3a4148844f0db9 0xf06016876c875f 0xbbc1a184670191 0xd0e19882568193) (w 0xf1631c88e10b85 0xf2666c844f0eed 0x236c28e8d47157d 0x1fc0fe43cb82b2)))) (q (q (q (w 0xf3e596801683fb 0x1a1e8c0b900fe 0x32042a583730b6e 0x70c10989ab07b3) (w 0x14742eb8a61038e 0xf2e1e5849307a2 0x12542a543e1879e 0x96c1f081c70a3a)) (q (w 0xf2e00b83d10796 0x7da15ecd470579 0x5440ab80331292 0x1b0c2d68cf683ef) (w 0x5440cb8d0487a3 0x7ac57c8c7507c3 0x1a1f3c213002e 0x2be41ec854d0656))) (q (q (w 0x14bc00b81eb10aa 0xcea195c51d02b2 0x14b4003825d07d2 0x20e42a5854d09ca) (w 0x92c12781dd0996 0x18dc35b82cd0492 0x276c317862b0d56 0x1f2c3aa881d0522)) (q (w 0x16ec1958c690e56 0xaf428e81af02b2 0x82410983cb03ee 0xfc3e341af87ce) (w 0x9760748818807f 0xcae2d488650595 0x152c0e18719002d 0x6bc2cc825b038e))))) (q (q (q (q (w 0x93c19541af8a3a 0x97612e873284b7 0x335a195cd2d19ed 0x7dc195825b1a5a) (w 0x70c08b854b0992 0x6bc28e83cf0356 0x45e6a381af0172 0x15bc56f81c703f9)) (q (w 0x6bc05c81af022e 0x11cc1b68d48822f 0xa2c2eb85d307d6 0x14741e582bd022e) (w 0xcf427783d6822f 0x17cc2fb86550d66 0xedc127824d014e 0xd5c01d8225010a))) (q (q (w 0x44418d84330d6e 0x19bc35586370226 0x18c4317862b0bfe 0x824074829104ee) (w 0x2160f980428077 0x8fa053c0ad0051 0x2432056c241180a 0x1c211841d0676)) (q (w 0x93c12688390e12 0xe742a641ab903e 0x6ac3cd41af8a36 0x19041158d4c8357) (w 0x121413586831022 0x16cc2a741f7903e 0x1e6c05d81f70716 0x200c2c481ab0172)))) (q (q (q (w 0x107420c87e90e12 0x320440f81af124e 0x20cc29680070806 0x6be05d896a8357) (w 0x16940d78bf30171 0x111c563879b0f6a 0x18fc46488b10902 0x1c20182cf0c6e)) (q (w 0x7bc23e81dd0a5a 0xcc3e581ab03d6 0x1e6a0d7c833002e 0x1aec01987cb049a) (w 0x54a0d7c6bb035e 0x2044321872b0576 0xcec28d87470f6a 0x109420e84210322))) (q (q (w 0x162c0d787090846 0x7740f781eb08fa 0x1c3e584030356 0x1aec640881f0066) (w 0x54e41980170a5a 0x22c402f888d0dcd 0x173c4e641918cc6 0x6be5c28bc28357)) (q (w 0x1ee20fbc22d041d 0x1f5c03241fd8a52 0x2ac29487eb0e92 0x14a45bf420f959a) (w 0x83e018820f18ae 0x1bea112c3b90db5 0x1c743d586df168e 0x1c5a115c7bd0f7e)))))))) (q (q (q (q (q (q (q (w 0x7f43d542bd8ae2 0xc6e05d8bf283fb 0x1ab2195c1030471 0x1b6c397433d877e) (w 0x102467b43578f72 0xefe39d8c3c86db 0x1ee4397879f064e 0xf3e05d826a8797)) (q (w 0xf5e1c58a2713d5 0xe4c1bb81310dcd 0x18fc46a88b1090a 0x83a1ecc2cf0c6e) (w 0x22c4240420f9666 0xfa61dc86b087cf 0x3fc52481d3012d 0x2eb42928cc887d7))) (q (q (w 0xbcc17882ed039a 0x238c2968bfc839b 0x2fe40e682891522 0x3fc1f582ab166e) (w 0x2cda0e6c32b027a 0x4f425180ff0cba 0x13040e681a117ba 0x736195816702d2)) (q (w 0xbc610285b91355 0x6ae30981ab17b9 0xee43f585291029 0x1f3a1ffc93b0ab6) (w 0x18da20ac7c30a52 0x105412782c907fe 0xbbc10c43ff8c8e 0x105210cc34d0f06)))) (q (q (q (w 0x38420181f9059a 0x8644e684470266 0x6ac24483ff09e6 0xbc40c481ef0316) (w 0x81c54880950142 0x3fc524853d0516 0x6841dd81dd0656 0x126024806300ea)) (q (w 0x5040a18b05141d 0x220434380750092 0x166419588f90342 0x2ff2024c1cd005a) (w 0x337c0f780958f1a 0xa1410881648283 0x3fc0b241898556 0x6ae0108cde8317))) (q (q (w 0x7e603a81b317f2 0x7e429681ab17f9 0x1d40c581b30312 0xb2a0fcc32b00de) (w 0xaac0a04219849e 0xbc60e681d90092 0x9864778d4104c1 0x6242e980250055)) (q (w 0x6cc09182850462 0xe142a1821a8057 0x22ec21884470bae 0xb3c66c86370772) (w 0x41c0c58cd7049e 0x6cc014802b01c6 0xbc41308cdf03ba 0x1240fc81d90656))))) (q (q (q (q (w 0xc40e68599005a 0x16640248cf70052 0x24da015c0290062 0x6260838ca10622) (w 0x2c74332864119d1 0xc441dc8b0b07ee 0x2cc49b881905ee 0x4ca10dc1890246)) (q (w 0x2c7447684630626 0x151c0c6832c8463 0x6365768311098e 0x2e3c10d82b10461) (w 0x20bc3e981890246 0x86e58585990656 0x208c1d585251845 0xaac58e823102aa))) (q (q (w 0x8c607f80970562 0x149458b81e90f9d 0x199432082190ede 0x8c449b82f700a2) (w 0x48c14582ab0166 0x2c7410d80ff012e 0x774015818d1616 0x6cc0fc81db03b2)) (q (w 0x166401681cd0092 0xa400b80310656 0x1f541dc82bc8057 0x190410c87c70dfa) (w 0x24dc17b80510cca 0x1463e28a108093 0x218c3198713081e 0x18dc31c863b11c2)))) (q (q (q (w 0x2bc47684470596 0x27dc14580b30092 0x3fc58e80970246 0x126195802d00ea) (w 0x2be4e581690319 0x16640d9804916b2 0x11940e540498656 0x220434380b10982)) (q (w 0xeaa058c0750342 0x90c5e3815f0552 0x18dc42388c903d2 0xa2c4fb82cb0a4a) (w 0xb45578b8f163a 0x2cc42087d30366 0xcac2cc81890246 0x6cc02480af00ea))) (q (q (w 0x2be2cc80310162 0x2c647e812d12e9 0x6845ae85990659 0xc440b481ed03e6) (w 0x6264e58aed0dca 0x97c3b583030e51 0xa8416b81d902ce 0x166404b8b7d0516)) (q (w 0x3fc03a8129163a 0x2bc058818916b2 0xfac3438c92812f 0xb5c66f81a11102) (w 0x2c4015809703e6 0x2c6c1f580ce815f 0x62609681d902d2 0x2ccc3a883a917ed)))))) (q (q (q (q (q (w 0xa84523812f13d6 0x33c2b48189054a 0x5a458d8167025a 0x26d404b803103b2) (w 0x16b443488188313 0xe6c59982470d82 0x230c26485691202 0x2df45d68b19019e)) (q (w 0xd8c04f8129025e 0x5a458d80b30312 0x7644da81d702ce 0xc40158097015e) (w 0x29144a98b02813f 0x2eb4480811f0ef6 0x2fbc59c40af83e6 0x7cc5d680af17ae))) (q (q (w 0x6265f78cde815f 0x6245fe85291845 0x27c15080af012e 0x30c0d941898056) (w 0x28449f820e831b 0x4b408f828504b2 0x2d240e782db0252 0x2bc0c4818d0396)) (q (w 0x129c058809f00de 0x6aa04fc02b012e 0x59410880950366 0x7540d0818b050a) (w 0x1a4037802b012e 0x157c45b88ac815f 0x43c058cb2311ee 0x1bc2cc82871492)))) (q (q (q (w 0xac05781dd039e 0x1dc43e740af813e 0x4841ec85290282 0x4645be89f70882) (w 0xa2416182fb024a 0x48601881dd0cba 0x43c09080ff0161 0x25c0ea81dd0b32)) (q (w 0x18c037809f0056 0x15c40b640b1815e 0x337c67c863b16a2 0x43c66b824f0432) (w 0x6840e78599005a 0x25c057828b0162 0x2262016c09f0056 0x72c2e68bad01fa))) (q (q (w 0x308c2928bf8815f 0x2bc0c58b190cba 0xa1c507818a815f 0x130425d80af1696) (w 0x74c0b3806900de 0x114444d406983a2 0x1dd2054ccf90152 0x10b413685a9066e)) (q (w 0x1b2436788bb10c6 0xee426480a90c66 0x33e466c8c290ae2 0x2be1458cd719be) (w 0xac04b80690059 0x2bc67b402d813e 0x2c6c13f8335127e 0x76458389b503ae))))) (q (q (q (q (w 0x1a1c5c640698552 0x68444085f51132 0x1a1c55740af99ae 0x2c607f810304fe) (w 0x336408585690535 0x18e447086330152 0x14f467b8cf9059a 0x8b403481dd015e)) (q (w 0x2c4091828b0552 0x1c1a034c0970062 0x97c5e38bc30d7e 0x5040ec40a9962a) (w 0x2a4057cd1102ce 0xa2c03482c3024a 0x25c0574069812e 0x128c5ee878c8153))) (q (q (w 0x2a45fe8bdf1786 0x288466c40a9812e 0x155c2aa82070772 0x16ac191817a815f) (w 0x190435c82c904da 0x139c05786af1276 0x337c2998cd70a16 0x1d2467b8cf90ae2)) (q (w 0x2c62058c52d029e 0x132432082c903ba 0x3f62e189550da6 0x337c296814f0162) (w 0x33dc67c857119ae 0x337c07e8cf68163 0xdb42d540fd99f2 0x143a085ccf70ae2)))) (q (q (q (w 0x2bc0dd815d0c96 0x1ae4320893b0592 0x14cc1af810b0d86 0x2be67b857119be) (w 0x16a40dd840d02f5 0x190443182c90b56 0x2bc31986d30d9e 0x1e743ac896d01fa)) (q (w 0x335c29985710162 0x129c67b8cdf19f2 0x1a1c09e40af843a 0x68444081a507d6) (w 0x25c05780a88163 0x2a603480b10062 0x2be0b483eb0279 0x2ccc66c836d10d1))) (q (q (w 0x25d45a580b3024a 0xc4057819f11fa 0x27c42d440af8162 0x18ec46a886307ee) (w 0x27da07ec2cf0c6e 0x24fc66c410b876a 0x47407e83b10772 0x14b452d40fd8366)) (q (w 0x2cc07e411d9236 0x47407881230216 0x33dc67c8cd70ae2 0x76c0ec819f03ba) (w 0x2be0588031015e 0x8666f80210129 0x25c03480af0151 0x1a6015809f005a))))))) (q (q (q (q (q (q (w 0x1d0204ac0170b32 0x1f5204bc101020a 0x352a04fc6991402 0x1e5c66f40a988a2) (w 0x1d3441140af99ee 0x127c67e832e8163 0x56c0aa82f305da 0x23a2085c07f01fb)) (q (w 0x13f400b802105ae 0x1a0c2f582750326 0x1684417874f09ea 0x42c10480fd0b32) (w 0x55424f815b0f32 0x12942e9828b02b2 0x1ecc46884470946 0x8408c82be8043))) (q (q (w 0x12942e9815902b6 0x13d2010c8d10946 0x11f2085c2191166 0x56c0aa85990a56) (w 0x168440f411d82b2 0x1e6408588010a56 0x174c46884470516 0x17a458a84a3094a)) (q (w 0x5640ad81550042 0x84058811d105e 0x1eca010c4a3093e 0x7745ee880f0aa6) (w 0x5c28683450716 0x208c3f78549175a 0x127c295852f065e 0x128c25082f305da)))) (q (q (q (w 0x56423e80210ed6 0x1664058c15b02aa 0x47407e87c8823b 0x1134407411d8b32) (w 0x1fbc6428235062a 0x14a403f85a11046 0x127c413832f0a4a 0x5543b582f305da)) (q (w 0x486417815b02b2 0x21bc3458cfb0f91 0x32145d6807f04be 0xe2c0aa815902b6) (w 0x128c25081210a92 0x2c458a4121905e 0x5640aa815b01fa 0x2c42d081208163))) (q (q (w 0x1b2a010c021023a 0x213a058c24f0812 0x1a643d340fd98e2 0x149c408409f813e) (w 0xcec00e411d902a 0x2d6400b41218042 0x5a0a0c09b027b 0x49c020414f9382)) (q (w 0x10dc595405780ae 0xfcc1c58a2882ab 0xc40678b7d003a 0x56604d83b10166) (w 0x15c1d582a90235 0x76c5908ced15ce 0xd4421e80171826 0x94090836507ca))))) (q (q (q (q (w 0x25d40aa802300e2 0x8404d83fd019e 0x7c405c81588047 0x8c1a2809b00af) (w 0x1c4066813c80e3 0x8e04d80230692 0x16ba038c0cd0281 0x1684038806b019a)) (q (w 0x562038c071009a 0x8c35d80710b32 0xbbc19f83cc8047 0x8c1a280568237) (w 0x4f2011c09b00e2 0x8c062809b0692 0x7c403f8d3e80af 0x46c1a8804d00d6))) (q (q (w 0x8c02b809b018e 0x15c1a3813c80af 0x8e04d8023018a 0x26c4f780211572) (w 0x1ae509801680af 0x9409e40718046 0x26c02b810500e2 0xc5c0f8807e80af)) (q (w 0x26c02b83cd05d6 0x8c035802507f6 0x11e0238c908047 0x2e4c280210015) (w 0x264a02bc02105e9 0x8446d406b8042 0x46e0108a3680e3 0x1072090c02108d1)))) (q (q (q (w 0x8455541418042 0x5660108a9282ab 0x1a920adc0211571 0x844e1415d8042) (w 0x5b60108a5282cb 0x2c0a0c4c0210675 0x845e2418b8042 0x67e0108bd6831b)) (q (w 0x2f0a0d2c02104d1 0x8413341ab8042 0x6ee01085308367 0x88a0e6c021185d) (w 0x8418541d18042 0x7a60108b3683a7 0x19f20f6c021173d 0x8442841f18042))) (q (q (w 0x83e010861a83f3 0x10a10dc02106b9 0x8404240438042 0x8601081ae810b) (w 0x33a0d7c0bb06fd 0x245da88fb156a 0x23a40ec81ad07be 0x1dc01840cf80ea)) (q (w 0x282c1b1816e8447 0xb8c348422d8066 0x16643f2423185c2 0x102451483f0846b) (w 0x1ec116838b0fca 0xb7403a88e903b2 0xa8a121c1f305c2 0x16843ec42598992)))))) (q (q (q (q (q (w 0x7cc4e5824304bf 0x98629687d68487 0x90e27280170486 0x1f943ec85bb0091) (w 0x45c01540498b32 0x13942d080490fce 0x5c03f82610486 0x276c14887208057)) (q (w 0x1bfc47180e3024a 0x198c4b280b30176 0x156c35786ad0bd6 0x12617082e30412) (w 0x90c3e087a900fe 0x97c130802b002e 0x77414580428057 0x90e12782cf0432))) (q (q (w 0xa2c0aa890b04b5 0x152c0218ce50992 0xb8c4de425b8a22 0x102411a426185c2) (w 0x198c17082dd07e2 0x97c03f82610d5a 0x19943208242846b 0x1f9417082dd07e2)) (q (w 0xa43e087d90b32 0x1f7c11a87a90b42 0x16643f284090056 0xfc2015c5a10fb2) (w 0x8c435686630812 0x1f943ec802b0fce 0xb8416e85990b42 0xb3c3e0402b80fe)))) (q (q (q (w 0x13242a781dd03e6 0x1ae424285ad0716 0x199446a86410cee 0xb8416e840907e2) (w 0x1dc3ec80b90fca 0x8d61a28a028463 0x1f6c12fcc250869 0x14bc05987d7046a)) (q (w 0x1ab4314866f17e6 0xb8416f82610d5e 0x8d601582310fba 0x1d44e080551101) (w 0x10ac1408a0f04cf 0x2f7401b854f03de 0x68401582310426 0x1f5a134c2350f52))) (q (q (w 0x1f6c1a2826d8a5e 0x8d43d48b5504d2 0xac11882130fba 0x151400f826c846b) (w 0x7e10987dd17ba 0xd140ac8c070a05 0xb8416f825e82b3 0x97c0ac87da84bf)) (q (w 0x14bc05987d70742 0x18a42f5866f17e6 0x82413086af0d5a 0x84c11a801f0f52) (w 0x1dcc01587dd0462 0x99c2a28d30803f 0x7bc3e0824f0fca 0x1dcc0d0804503e6))))) (q (q (q (q (w 0x14bc3ee4045803e 0x11602287d70056 0x166c05c80490fb1 0x93c09687c08093) (w 0x1f020acc01f0fca 0x1ea40ac812d0092 0x2682024c7d7008a 0x1d43ed81d900aa)) (q (w 0x62c159872119a6 0xb7c68281930336 0x564094898a82b3 0x7cc3f389010f52) (w 0x9343f287c103a6 0xac02486ff04a2 0x1f5c022801f048e 0x7c1ce8888803f))) (q (q (w 0xac3ee852f0fae 0x14ac3ef401f8ee6 0x7e01587dd003e 0x7c3f085270fb9) (w 0x1ab4130807f0057 0x156c1038162808b 0xb8c356802b00fe 0x1f8429287df05c2)) (q (w 0x1dcc02287a9003e 0x22042dc83828093 0x13441a7834913be 0x12431a806d17d2) (w 0x1b942ad82070506 0x1143d481a100fe 0x149429487df0fae 0x1f8417082e30d5a)))) (q (q (q (w 0x1163b9802b003e 0x1b41a482fd03b5 0x319a024c7730346 0x1f6c12f80b3019a) (w 0x1f7c03983111342 0x1b4024863480db 0x7c3f085250fbe 0x19bc331802b0ee6)) (q (w 0x10d43ed4049808a 0x2cc47180e30202 0x1dcc17082df18ce 0x1684022866f0cc6) (w 0x1f5a022c0490056 0x7c3f080450a52 0x11fa00fc02b00fe 0x7c3c7402b888e))) (q (q (w 0xc1c1a08056803f 0x16ac2ba817a808b 0x32c46240498b5a 0xfe41c44057819a) (w 0x19740d5406d868a 0x1ce0d08d111662 0x15f2066c1510cad 0x56600f844b0892)) (q (w 0x1e7c42386950f71 0x30a0b1c8490f9e 0x29c0e5820f00de 0x62e3ff8a988187) (w 0x12120d1cc511005 0xa5c45342318816 0x62c0f8423588b6 0xab40ce82ae8317))))))))) (q (q (q (q (q (q (q (q (w 0x7c62d086ba833b 0x97e423885f10d5 0x98669c812b13d5 0x99e35d818110a5) (w 0x58c0858c9d064d 0x1a0c320879f0f9e 0x99a134c84709ea 0x7fe08081ff00fe)) (q (w 0x111c429859904d1 0x284080812d0882 0x22c42134267900e 0xc2412083770c4e) (w 0x111c2cc884704a2 0x1fd43dc88530882 0x1e7c01a870d100e 0x7fc05082070202))) (q (q (w 0x214a103c267100e 0x81e10382678b42 0x140048a911a71 0x81e10382698202) (w 0x99a136c10111c5 0x349c49f429b84d2 0xa8608080a10012 0x5c27e8bef0425)) (q (w 0x299c61185230542 0x24fc50c821103fe 0xa8608080a10012 0x1cbc0c78599108d) (w 0x1f3c424879f088e 0x674016418f8426 0x1cc0e58213031e 0x8444e681ff002e)))) (q (q (q (w 0x9a414d82a1127e 0x40400480a1040e 0x13f44df8846805b 0x68414585cf0216) (w 0xa43e780170ef6 0x1e7c4e68447005a 0x2840048269127e 0xa6c40382070202)) (q (w 0x63e07a8516805b 0x676080802d01e9 0x6740d0c5990d75 0xa240cb8094833b) (w 0x81e01681ff0202 0xfc452f89bf190d 0xdc41c082f702da 0x28422380750d8e))) (q (q (w 0x110c0ad83b1078e 0x201c0808009088a 0x1b1a050c8b10cc6 0x2841a2820704d2) (w 0x9b2050c1010012 0x8ea0b6c0170136 0x1f3c16b818d05b2 0x155c0ee856f059a)) (q (w 0x9d40c984f103ae 0x8c417b8c58831b 0x201c193812f08be 0x4a46708848840f) (w 0x18dc0c68207193a 0x198c458862d0d52 0x91431386231192 0x2644c0870d02be))))) (q (q (q (q (w 0x2cc06580910182 0x20f400488e300ea 0x5c080816d0302 0x1e7c0ff87b90412) (w 0x1b443198846831b 0x14ac41a80a10b32 0x111c0c081ff107a 0x2124145816d139a)) (q (w 0x404134828511e2 0x63413484b9031a 0x18fc2d080a0840f 0x6340c082cb0d76) (w 0x81c3e7816d0202 0x2840ce865e8143 0x63408082850516 0x28600b8269040e))) (q (q (w 0x404050818f0fe9 0xac220402d805a 0xfcc1fa83b106ee 0xd42d088068057) (w 0x1220b6c0a110a6 0xb2c0db831910be 0x11dc4238ce90376 0x1d7419288490b32)) (q (w 0x14bc66f88530202 0x18dc35c80a10fea 0x3440b68bf31192 0x1ee43cf824d03fe) (w 0xdac35b4049805a 0x6362cc865e8303 0x120c072840708a9 0x18ac45889db090a)))) (q (q (q (w 0x60431b863f017e 0x201c4f5818d0d6e 0x4942d0872f064e 0x1e7c024870d0256) (w 0x1ee4412875d0106 0x28442981ff005a 0x201a024c01f0f9e 0x4042d08c570056)) (q (w 0x189c45886630fea 0xb43dc816d17e6 0x1664423870d04a2 0x1e7c0ff80a110a6) (w 0x120a015c049025a 0x304015888504c2 0x1fc41a402d824a 0x30447187f50a5e))) (q (q (w 0x238c2c94049802e 0x221421683790fea 0x17c1fb8125190e 0x235445d80490772) (w 0xac40a802d0cee 0x4c2016c8070182 0xde419980010416 0xee46a5842d01ce)) (q (w 0x19dc02488d51176 0x1cbc4f588850906 0x238c09587f5024a 0x201c01680bf002e) (w 0x2054412875d0106 0x7c3cf80c10056 0x3044718266805b 0x2212016c017005a)))))) (q (q (q (q (q (w 0x12601680ed0056 0x105a041c3b904a5 0xe641ca803b0e7a 0x1dc24183cb076e) (w 0x2054412875d01ae 0x1e7c397802b0f72 0xee00f87cf100e 0x28642c80750671)) (q (w 0x28401d812b0dd5 0x34409687cf064e 0x1466287b901c6 0x168407683730092) (w 0xf2a01dc807005a 0x42c42380b90772 0x38c40a87cf064e 0x1e7c0158005198a))) (q (q (w 0xb402480ed0076 0x1fc429403b825a 0x95c1ba84828143 0x276c318866f1162) (w 0x1fd409683270142 0x1cbc3cf80490076 0x38c66280ed0f72 0xac40a8005005a)) (q (w 0x201c62b8a2a805b 0xcc403b85de8077 0x120433b88bb04ae 0x345c3dc80b910be) (w 0x1cbc35d885300ea 0x2dca024c815110a 0x211c12f88cb088e 0x1040be80b90ade)))) (q (q (q (w 0x93462b85df09f2 0x26c04880990196 0x4a409388e30f9e 0x21740cd804901da) (w 0x214c35d80750f3e 0x1c34015800500fe 0x22142404041805a 0x10602080168093)) (q (w 0x49c4f5803504d5 0xb3a048c8070e1a 0x93432085fb0cc2 0x17c13587cf0cca) (w 0x238c059879f0252 0xb4386802b102a 0x315c375801701da 0xb40208091100e))) (q (q (w 0x246093802b102a 0xac4038c570155 0x2460208091005a 0x26622688b51575) (w 0x225a04dc2670121 0x1cbc076812711c6 0x24406586b7059e 0x1c343cf824d0136)) (q (w 0xc9c4ed40e5805a 0x17c447180e301da 0x1f3c07286370c56 0x9bc04d80910196) (w 0x122072c79f0082 0x9ec42f86311162 0x168442e81930b36 0x205439780e900ea))))) (q (q (q (q (w 0x39409480498be2 0xb401580050412 0x26c3cf80910082 0x24404e85f0800b) (w 0xb400287b8805b 0xb60f380cc800b 0x2020c01f0bc1 0x7c4754001803e)) (q (w 0x26e00f86068123 0x192072c01f0bb9 0x7c3624065803e 0x5b600f8a8a81cf) (w 0x82a0bec01f1519 0x7c0dc418d803e 0x66e00f86f8831f 0x5a00fc01f0111))) (q (q (w 0x2e40844089813a 0x6761ef868c8213 0x1ca0dbcb2f0931 0x27403441b986fa) (w 0x21645e486ba80d3 0x34ec1a3815a8377 0x5440b7415b820a 0x7fe22d894283cf)) (q (w 0x2f82103c2151315 0x56c0a1815b192e 0x274c00b420b923a 0x8564c080168423) (w 0xe7428985bd034d 0x8ee4da8016834f 0x16aa12fc06f002d 0x10a2130c24f0802)))) (q (q (q (w 0x76c00b426794ca 0x32942b38c6e83b7 0x2d4092870c84d3 0xc9c14685e301ca) (w 0xb143ae88250f72 0x9d401e8276816b 0x3960b982cc807b 0x5ce14a81bd0b8d)) (q (w 0x6f63fc82510e01 0x9b660b83450415 0x352a137c44d10d1 0x2602142c279117e) (w 0x1e7a0f3c1ad03ce 0x12ac2ab42959a6a 0x18744d6827a8537 0x276c44e82188543))) (q (q (w 0x91c0af823e854b 0xa2c0c982db03aa 0x189c31889db04f6 0xd5437d423f8412) (w 0x1efa154c7bd1886 0xaae223844d1532 0xac615d81550709 0x5a159c44d0c65)) (q (w 0xb4c00b406380c6 0x7560ea8016857f 0x5a161cd11002d 0xfbc13c42398472) (w 0xe1c17b830084f3 0x15fa162c38b08f6 0x5a460942c98ae2 0x4b446e870a85a7))))))) (q (q (q (q (q (q (w 0x2ed402382e885b3 0x20f441981f300fe 0x1fcc00485290a5e 0x11e0ad822702b6) (w 0x1aea16ec8b10461 0x6cc16d42df83e6 0x24020cfc4dd033e 0x6b40e181c501f2)) (q (w 0x282c0cf8d0501f3 0x166416f86bb0066 0x8fc3db419f808e 0x22c42b780e313e6) (w 0x1214437846309fe 0x1e42a7838b0312 0x149c41e8c8100ee 0x1c2c12882df1066))) (q (q (w 0x67c420879d025a 0x236424241c385b2 0x13242d686c11162 0x94416f8c810386) (w 0x1e74096870b1082 0x70e2d082d9033e 0x27cc3148bf30f6d 0xaf42b786651086)) (q (w 0x2ec12887170d62 0x7163ce812d0e16 0x5a4083806f083d 0xec42208919001e) (w 0x70c4028047038a 0x1be0cf884100fe 0x12042bf87c50ced 0xb6403f806f088e)))) (q (q (q (w 0x2ec0cf884104a2 0x4b438581c3100a 0x17440d4406f8f3a 0x21ca0b4cc330406) (w 0xe2c0af8a2b095a 0x152c2a78ba9038b 0x14820b4c0bb02d2 0x42426e800f04c6)) (q (w 0x1fcc10681690052 0xb7c293852f107a 0x70c402806f1066 0x67c420804705b2) (w 0x3e3ce812d0e16 0x57c2408621035d 0x45c094868d0792 0x1852014c1f30052))) (q (q (w 0xa442180790992 0xdcc40985a504a2 0x20140078529107a 0xa63ce812d0e16) (w 0x1edc0948a7d0e59 0x228402e838b0a0a 0xa44208c39015e 0x14a4419883d03e6)) (q (w 0x3c40983730a5e 0x30ac43480b88053 0x2ec00788130066 0x21043ce812d0e16) (w 0x284c4ba89fa808f 0x68202ec2f7126e 0x11e4028841008e 0x4c0bf88ab003d))))) (q (q (q (q (w 0x6bc27a85ad0642 0x18a433b86b901b6 0x28ac33288d50bf6 0x17412880bb028e) (w 0x3c4098821008e 0x1e74096870b100a 0x2402009c0290fe6 0x5bc03c81850572)) (q (w 0xc3c1868ba3045a 0x7cc0ec81d7056e 0x3c096807503e2 0x1da00fc7f30026) (w 0xcc44ff82df047e 0x2743db80e904ae 0x19dc45888bb00ea 0x7c396844f0902))) (q (q (w 0x3c409879d0fe6 0xdcc113400f8026 0x3e16c800f0026 0x5a009c6290481) (w 0x7bc00b400f801e 0xa61ca81e4803f 0x1c9c3e385091035 0x17629781a2808f)) (q (w 0x5a037cb31002d 0x1dec00b409d832e 0x4261c588d6815f 0x17a0b4c29302d5) (w 0xb74313405f84fa 0x5ae1828bf306ee 0x21ca0b7c8bd07a9 0x5620bfc4ad0966)))) (q (q (q (w 0x116450882290642 0x36406d848107aa 0x23542fd86770d72 0x2ec22f8a2b0cca) (w 0x1ce039801681b3 0x179c469826107e5 0x1b3400b40db90c6 0x1ebc13787be82b3)) (q (w 0x22c32d8090830b 0x67e3c08016832f 0x18420d0cb55002d 0xb1c08a41a38082) (w 0x20520e1cbf3022b 0x70c56041d78162 0x70e32086290bd6 0x2db20f2c1eb07c1))) (q (q (w 0x276a0bcc1790576 0x1f4c3d1884f0526 0x7c614982a483d7 0x1fe43c886950ff5) (w 0xb32101c7c30f56 0x168464442278c82 0x90620488e48453 0x1b2a022c3d30089)) (q (w 0x1ee411487bd016e 0xe3422b848284c3 0x2e9c45a824284df 0x175c223846b0e36) (w 0x9f6288828b0522 0xae60e8807104d9 0x66a15ec4a9002d 0x247c42042c7831a)))))) (q (q (q (q (q (w 0x113c1488aee85b3 0xb76307809085b7 0xa86464862b0541 0x93c32082170405) (w 0x15c431989430da6 0x329463782930d36 0x218c53a85a88407 0x5f428284830cf6)) (q (w 0x104c20885330b82 0x39a10bc44d10d6 0x120c2d484cf0052 0x1b4436788b110c6) (w 0x104429981dd042e 0x120a014c44d10d6 0x18fc47088b102fa 0x104c01482cf0c72))) (q (q (w 0x21ac14c829d0822 0x14cc22680b71286 0x1ed42b8873f0f62 0x5f61e282ca8053) (w 0x5b20ecc1d9002d 0x6241c34217863a 0xa7643e82ca8533 0x144444f83290ad5)) (q (w 0x248c12d8ce685bf 0x45c28881f50086 0x111c1c5826c83eb 0x170a170c4f505ca) (w 0x26da171c49d0936 0x33940c4815503c2 0x5e45e381ef074e 0x222c293891482ab)))) (q (q (q (w 0x744552826682f3 0xd1403b85110572 0x99e297872283df 0x26ac5db81c10085) (w 0xb1c41d41c193aa 0x32fc3fc42c7903a 0xbb6228825285d7 0xbbe1c4890710b9)) (q (w 0xbdc45d89690711 0x11344438a5d0cee 0xe94033807a85e3 0x24040d987bc80cf) (w 0x171c2e0828b0ae2 0x26bc28287bf0c1a 0x7cc1a284fb1146 0x6bc259814685e7))) (q (q (w 0x51a17ac5270e1a 0x6f417585ad095a 0xbae34d87f10e02 0x285217ec1af0e09) (w 0x74415c8511154a 0xd840df821683a3 0x44c24084830ac6 0xedc2ff88b10d92)) (q (w 0x1a8412986310c56 0x1ed43958d0318d2 0x5a089c811089a 0xd2c17441bf8502) (w 0x8d2082c009020a 0x158c39142178812 0x1b2129c7fb189a 0x84c106821b00ea))))) (q (q (q (q (w 0x1d45df8a0280db 0x26fc064821b0573 0x280a174c3450b36 0x86c27d8a7f06de) (w 0xd1415c4301868a 0x1b42d080c9002e 0x80410540c985d2 0x5c1a280750952)) (q (w 0x4bc06483010426 0x168403280d48193 0x320c3d7858f1886 0x232100c4e50e7e) (w 0x216c634819310ce 0x1d44b085a110ba 0x1c14128831a8417 0x30f437942b99032))) (q (q (w 0x22ec15c83b90d62 0x1a0c33b862911aa 0x82c06a8b7d011a 0x149c00b82010412) (w 0x4a4097812d06e6 0x3544b08048811b 0x1ee414a885f0156 0x126094812d011a)) (q (w 0x2363848879079d 0x2342938c5706ad 0x166c08e80d50772 0x4bc09680490b32) (w 0x168442d40498252 0x314c0418704811b 0x20e5998c5d0816 0x806393871500c9)))) (q (q (q (w 0x158a024c0c90091 0xb4c34040c988b6 0x168405580d48417 0x82c0ad859910be) (w 0x24a44488525000a 0x4a40968049001e 0x6f405d80508093 0x9440b540518e02)) (q (w 0x14a438680350157 0x19dc33d886300a2 0x3545be8685090a 0x214c0fe85990b42) (w 0x12409789eb025a 0x1ccc3ca886c8093 0x14636c86f30e56 0x194417b811f1341))) (q (q (w 0xa561a280bb08be 0xa541c483430239 0x28ac46a88bb05ee 0x1c2444180bb0cee) (w 0x2df4293805110f2 0x6ba028c85900ea 0xec34184b30c52 0x48a01dc70d090a)) (q (w 0xe2c1d98b75021a 0x20d401a86810076 0x2df403a8051000a 0x21646478c8301aa) (w 0x1fc03b80b90376 0x124096812f0252 0xee35d80490142 0xee01d804900fd)))))))) (q (q (q (q (q (q (w 0x2cf4010800b02e1 0x7cc15a84d719ca 0x82005c1c1010a 0x268c59e801700ea) (w 0x2db42ca82d7056a 0x2c10980f7136e 0xec08b80330a22 0xe2c1cb4021825e)) (q (w 0x64c03d82750093 0x5c0f988e900ea 0x2cd4104845b052e 0x4b401d8c431892) (w 0x15c415440518252 0x1efc38e87bd08b6 0xe3c080813e810b 0x56c035821b157a))) (q (q (w 0x16b42578ace80d7 0x1c4c41d884f04a2 0x19ec43186830c52 0x38c06588e28143) (w 0xa04474823f027e 0x214458801703e6 0x32e109806b12c2 0x1ac0658b330901)) (q (w 0xec028820d0426 0x14609681290042 0x32e42d852f1881 0x8d407bc2670e55) (w 0x144637869b0196 0x84094812d010a 0x12b446a845e80a3 0x94449782a30cee)))) (q (q (q (w 0x1bec38e87bd0f6a 0x71403d40cb8f7e 0x5c48480750756 0x1c4c41d884f0176) (w 0x48e094812d0a66 0x10e414b80e304f1 0xa541a286d70de6 0x235434185eb0c02)) (q (w 0x120433c88e10cee 0xa5c0748038827f 0x3a636b86f30e0a 0x6bc40c825d05e1) (w 0x57c1c580e90176 0x7cc03a83ab00f6 0x19e4314813f002e 0x139429984810d06))) (q (q (w 0xdcc09480cb025e 0x4b45be8123034e 0x84028807701aa 0x78c0c440e98076) (w 0x111c599826d10fe 0x84094803b01d2 0x29d415140e980a2 0x1c2406482510a0a)) (q (w 0x218c175852f0e56 0x19ec0f988d511c2 0x256c00b86770cf2 0x32c0748c6f0d36) (w 0x14403b80d516fa 0x4a4097812d0076 0x166c62d40518042 0x1bcc53d87048193))))) (q (q (q (q (w 0x3a603a83aa8197 0x4b40644123802e 0x2ba401380e88193 0x4fe1a2821b1426) (w 0x8242cd80d50106 0x4a4096803b0192 0x20e10980510042 0xbca064c59b00a1)) (q (w 0x19e400b88e1005a 0x1c7405d8af7030a 0x5c610987bf0df6 0x69e38983e91035) (w 0x2ec22f84b30489 0x22ec0d381130196 0x189c31886d111aa 0x2ccc24083e70cee))) (q (q (w 0x3540b88209027e 0xec29980830192 0x84094812d09ca 0x1745bf40838426) (w 0x12045d2848480bb 0x9d431888b100ba 0x262c1458d050326 0x7cc01681b31202)) (q (w 0x32465280170412 0x4bc096803b0106 0x2e402880210252 0x28d40fc402180a2) (w 0x30fc25a81d10bae 0x45c288841b0016 0x12fc557821a805b 0x40408f89a10622)))) (q (q (q (w 0xd140ad81fb0872 0x189c11282b880a3 0x3545be820107ce 0x4b427280850b42) (w 0x2ccc1b9807f094e 0x4a4010802d00a2 0x842cc803b025e 0x19dc10486a6805b)) (q (w 0x111c2b78c450552 0x30fc2448a9916da 0xcc20d800b17be 0x1fc097812d022e) (w 0x2e016803b0042 0x213c3fd80bb0155 0x22bc39940518e26 0xef4020817480bb))) (q (q (w 0x91417f803d02d6 0x2ec358845f036a 0x1c443fc805b04ea 0x8d414b85630eca) (w 0x218c028805d08b6 0x18a42f588d511c2 0x1a0c33b86790cf6 0x168406a8b7d12b6)) (q (w 0x4bc096822b0412 0x1fc005802d0252 0x2e01085990042 0x5c010c1f311d1) (w 0x7cc03a807a805b 0xa2c634890280b7 0x79c0af890102b6 0x33c0ce802104a2)))))) (w 0x1c240f9807501d2 0x14ac00b80fb18ea 0x4a4096800b001e 0x17601d8033022e))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(2,16107331696),(3,1139547611097399374),(5,129205569798199),(6,71031291772857637833588850),(7,15705055338),(9,1950089428668399638),(11,174),(13,569517707961641409315949715604),(14,114363102060679),(15,16174686377),(16,1085481322603208874),(17,14161666199),(20,2765620475038708616240918236290269405870825530),(21,131956093378672),(22,132505044263082),(23,1085496718316134573),(24,1753174),(25,139104932995265),(26,1080947480969535511),(27,8892398124748231794858),(28,69288159443515200121044408734784372753),(29,131954348867639),(30,1414163272303001611),(31,8043645193032022056987),(32,1823976541990764550),(33,1139543212648005808),(34,8671010159970490048597),(35,76170370280914671773614128),(36,21141004380),(37,9335137998013403193519),(39,9150517408498885935224),(40,41875712414883795552767583105694785591),(41,596749967690269139898234003485),(42,13356040359),(43,1135025313731919996),(45,1085481873298694319),(46,76473044525250439914872887),(47,284753715345052498620337020950),(48,9529679895),(49,1187983),(50,2332739578539273610330769466179618),(51,1085481321462358161),(52,9150625494889942843507),(53,76170997623370208234823866),(54,626472621950224189075989414003),(55,102815948292238),(56,139103053766856),(57,129205166882958),(59,1761394),(60,623996742093032378955101233304),(61,8892267506061763010702),(63,1892466),(68,1761467),(69,846853145309220565352855535686),(70,1117010915289251929),(71,2028471242300489109506482273075206),(72,1747451636638908488),(74,1040449174217523315),(75,986390583378493498),(76,4612095889978306289720),(77,1769969634775760968),(78,12550774955),(79,1135012671697158205),(80,58657297095317311441372486759027793975),(83,139101174456495),(84,104576695600647841765367834),(86,93702598165047054264844328),(87,129205234262170),(88,544997683157803063),(90,326701979066793750471126912718056376582150),(91,1116998273186873401),(92,2039922),(97,8855495627749807579311),(102,1058472368081854637),(103,579418507159745083832366629016),(107,7159938205905548295122350609023005),(108,2454453839877118603041735258333209),(109,1042382087327481035551121268758),(110,614082941629129016219057700893),(111,73753367385587379451158592),(114,34759015660898587941142554),(115,299613227610234533879222730786),(116,8892262984869278351512),(119,96217804750987),(122,129205167079578),(123,126457662898204),(124,5050916749137483217289925014937738),(125,136355147202680),(126,1135043459901522009),(130,1058466323317743731),(132,72846488039968137544212536),(133,4464526444836547952695),(135,1116995523670302840),(137,38219726904670774743467300248429051954),(138,6368961373795884011951493940174897),(139,139104395567159),(141,9335174027361318961352),(142,131956832157786),(144,121510733349021),(145,1085481320791113880),(152,12618090910408166268998),(155,32040223802813787805122570),(156,203417369329699),(157,128658297061440),(158,113809252499590),(160,136903761952921),(161,124804368777350),(163,12618117929805699014681),(164,68312389427989571186147442),(165,102816485367922),(166,95117554827398),(167,13960339654),(169,1139547610627752038),(170,42041866001037801060043960184157962354),(172,136905372598441),(173,14698537099),(174,98968060395688),(177,96723363845208145460150384),(178,1139531116342493384),(180,37783396492985339442847800),(182,33853944816845430664527916),(183,4612095894376352800824),(185,114859537981668596111482906),(188,594280739175997852730553507899),(189,277330306866150144393750085666),(190,4612208495362153349176),(191,4464575984432851640345),(192,34759015656393339046174742),(193,129208120270962),(194,623987673119707413600631472150),(195,940939013525403961419945697309),(196,132505379938511),(197,9335137998015014060238),(198,1837523629521952844),(199,386577386038335467288713041540026365878298),(200,1062218445477205542467281805334),(202,139104059891867),(203,56826809262115181792102282274938617926),(204,132502896615563),(205,15054128499942016876623),(207,132502762373262),(208,129207784521915),(209,1328580582980009990),(210,1121498023584948377),(211,846827157241300861127171432503),(212,70730646913613845308473515),(213,810744151738220686),(214,1053944578930204810),(215,11437526309087280939033),(216,842271545871089778),(219,8670987630975357657242),(220,8670866033785418399882),(222,9150512885651294593079),(223,15772467339),(225,8782592878151523112697800610471958),(228,134705409581170),(229,9298240006267967332527),(230,98967926169768),(232,1139543212648259791),(233,9335174030111171772494),(234,11812552870),(235,72543592502278926620958775),(236,11812520078),(237,11409866894),(240,139104664330354),(242,1085493966584275117),(244,98967590600871),(245,777502516148304351941464907802),(246,1058466322848104590),(247,76473450479741194271842418),(248,37783396492972694656442394),(250,2821381867769869707147926216470839071009677367),(251,103916332540019),(253,132506923425997),(254,131955221282874),(255,4612208471722317774877),(257,5111781307900542046643993925353537),(259,623994626214408963447481245852),(261,4868357730637890332273091449798768),(262,136354878636147),(263,76170997641370311213834382),(264,12684992654),(265,15436898419),(266,1053944578527314058),(267,4612231017210057285661),(268,1441218405574606903),(271,1139540462795399282),(272,34760233285634986286137366),(273,933974),(274,4243161012903638163485),(275,238048629981232),(276,1117019713663868986),(278,616566985978696676300192800902),(279,986399381619105906),(280,193519885615129),(281,626470506329985814232024293491),(284,102814673100915),(285,129205167063182),(286,9298244509318241714379),(288,127006076248153),(289,96723400707168341942870071),(297,114857250950230213604786235),(298,1058472919918043271),(299,1558295503815794717),(300,8596745754828431884317),(301,626470506329796635004422856759),(302,9150566931048664883227),(303,1171591),(304,74962256293699468938190906),(305,932341891634372743),(306,8670987648570161209459),(308,623991300635355787005532839984),(309,4243161012353412309014),(310,1058466873409667279),(311,193522435743821),(312,9150639005135377096731),(313,9335169526510470668403),(316,517281375679174868712554043560742462111761),(318,42041724009310459286614842958322049083),(322,284754017687187867269845041178),(332,1085484072321990798),(333,111829918476949987696984103),(334,4464580488581832212536),(336,8377068488243220769338017951662106),(338,36574249087246450819522586),(339,53498362074677012188078097),(340,74960263689513349994201143),(341,72846451439265094000402490),(343,846779546363838579),(344,1139543210299138205),(345,14020088512500852285500),(347,8634058125027579355278),(350,127007486197895),(351,777520042916010807289908232247),(352,1441281085924712504),(353,129205167005838),(354,34396654777852736519628004384177578006),(355,1010265466827191288829900873804),(356,4612231017210393059384),(361,70730683775565249725415559),(362,1139513521673158771),(364,136355549888632),(365,3357640723525651480605),(366,1328616871293452360),(367,76473708761182573487063239),(368,12987566294214372171863),(369,208915598712892),(370,193522167373904),(371,414381199403401290),(372,5132066196407656869630078641897587),(374,4612095891077415190557),(375,8486434630091679285390),(378,846844687477342010843352195127),(381,116010557792371),(382,767588716422459951173956198438),(384,76171182131347190535807162),(386,284752808613717738307371589657),(402,37783174906860530037088278),(412,433321934011076677618316566554),(414,24898142288),(427,72542412068296291064152146),(433,76171514199766513923522731),(435,128656686399546),(438,1117021364273487959),(445,72846451619424479909306545),(456,37783211994004011390222378),(463,614076294787781541488979755088),(465,4464630029828477206557),(467,1139543212648169641),(470,117112015798416),(471,3357667745123415703581),(479,284753715123569972545816076314),(480,54),(481,131956831944768),(488,130573139157396080288268344),(490,193522435842136),(491,9187518993482789290065),(493,562998336295469085),(497,8276139231400080858977336694308914),(502,119860794843279),(522,131955221332032),(527,8633913992245169840270),(535,3394610782213994266650),(581,1540347076943732806),(584,15705358563),(603,1085497266461335697),(609,1085494517682479279),(617,8634112174271025766570),(624,1117020816129196200),(625,136349643120727),(634,193522167414871),(643,13892706439),(644,562998336295403549),(668,563012082002788401),(681,4612095889978306289712),(684,13651113095329869389874),(691,4612172457769041354800),(701,1139540462124204220),(703,544999332760969272),(707,4766938248330156740082952647827598),(711,981886983817895994),(727,126455246864518),(728,96217603448967),(732,1139535512979595432),(735,103670001262959567227592760),(740,120410483581067),(741,1414215499172503594),(754,1012665177679242374300435759121),(757,3547451),(758,37782916774058281973399612),(759,3481873),(767,3514653),(768,3547421),(769,14352044313792586801162),(773,1765472633694765134),(778,4612231011163011743769),(782,11437526296992653131814),(788,3547447),(789,3383611),(793,14020088512500852293692),(800,3547457),(806,13873086586885323587700),(807,544999332760715289),(812,1035908187906162790),(813,3187027),(814,102816485294234),(817,3514711),(819,129206173704365),(823,3514715),(825,1085496717980950733),(832,1080944184179867760),(834,136355549659256),(835,127005338452103),(836,130307833077937),(838,8633913992795529773222),(839,126455716831366),(842,11806479223652350386231),(845,136354878570616),(853,3449203),(856,1540278906819895321),(859,1441187618846343197),(861,16108044518),(869,544997683224911928),(877,409875950105747485),(891,1121528814205870288),(914,7870515857365382719099762832277538),(925,12802558334100885135386),(926,37783396492986988307603485),(930,968379483135492160),(934,129758144512187),(937,1035907086716248113),(939,579425459774628592790428836040),(941,9298244509316563935374),(945,131957100331066),(959,8892380109248801398926),(964,120406792102030),(965,8043645190834743615543),(969,9335137998015349252265),(982,963872582959571002),(994,1022573837773095336522956595222),(1065,16108011726),(1067,113813011112078),(1069,1117019161626460249),(1071,1117024659184681049),(1073,3449209),(1076,4243165518152600313878),(1077,544999332760977464),(1079,544999332492476472),(1080,1139540460647653546),(1082,120410416349248),(1083,2892091),(1089,12987624847057311547472),(1093,8855301932278463569979),(1095,126457730261131),(1097,1585386929964130384),(1102,2629947),(1103,1139543212648366288),(1104,1121528814205984944),(1105,1139543212648317130),(1108,1103448435333980216),(1112,3514721),(1116,1117010915222438008),(1117,3383643),(1123,864771402066083904),(1124,3383607),(1125,4464634531777360658488),(1127,2398324453952576495638),(1130,3383639),(1136,3416445),(1152,1085473625686343855),(1160,8486484121853924925523),(1161,1134992872366907451),(1170,1135043460169924701),(1179,8634058125027579388042),(1180,8634058125027579117706),(1181,3383667),(1183,8634062630277010899082),(1188,1116998822876577960),(1195,113808983547975),(1198,932341891634348167),(1199,13872496542212319518776),(1205,8053899350),(1208,8053997654),(1210,117657945956491),(1213,13651153631026661179442),(1219,1116976274834137143),(1226,113257751429198),(1230,129207784136843),(1232,1058466322848465038),(1233,8892393606303452627088),(1237,1139543212648317098),(1239,932356185352691847),(1243,1139544862318485724),(1256,130303873360014),(1259,96218677321870),(1260,94911671576630870917136428),(1261,11585073225236054728730),(1262,1441187618577784849),(1265,981886983818403975),(1269,131955220938833),(1275,136352327991353),(1276,113810661916807),(1287,71032730812578761746538634),(1298,96768433021074),(1302,132502963167313),(1303,1711436585662898236),(1308,109411608748178),(1312,1139539913509298381),(1323,128658297241686),(1342,563009332418404381),(1347,76473450479738995181469900),(1354,1121523865061097589),(1356,1139543212648267957),(1362,132506990485703),(1363,70730646787495461475434630),(1373,1441220604597854264),(1376,1441220604597854256),(1383,11437499272096421175334),(1384,1085473625619234989),(1396,72846267097939447437975686),(1397,981868841540862042),(1401,1121528814205788361),(1418,864790096045736000),(1433,138553096110173),(1447,1116971880478810191),(1456,13872496536164938293303),(1457,96768768532615),(1462,1139544862318485692),(1466,1058466322915647630),(1470,136353804386393),(1476,8634058125027780444298),(1479,6936818041062713122950),(1481,3394561233270834855965),(1489,15637995687),(1495,4746653365566915461945481910894726),(1501,11812552846),(1502,1058466322848489614),(1504,9298240006267967209642),(1507,1116991675178483832),(1519,124806650757288),(1529,11437499272096421175318),(1541,1012665177679264895597375979554),(1555,111829881506892948957519927),(1557,1135035763588415581),(1558,981890282352779328),(1568,1117005967486820430),(1569,1116994972370542650),(1572,1135043455740772441),(1573,1135043456009175133),(1574,1135020366264770638),(1576,1035911484024758359),(1579,1080981568514555993),(1580,1080972771884908625),(1581,963872585039945786),(1583,1562782060006227994),(1584,9298140883638609731611),(1588,8486484144393913065499),(1590,138554170458236),(1591,138553901826172),(1594,128658297012282),(1595,128658296766492),(1596,128658297274458),(1600,15705358542),(1601,131956831895610),(1603,1117024663345430617),(1605,1117012562409136157),(1607,136355549855864),(1610,1080990364205138054),(1618,126457663143994),(1621,1135012669683376192),(1629,11585253399457786454071),(1637,118211392782471),(1643,128656686448704),(1644,128657491869786),(1645,126457663193152),(1646,126458468614234),(1647,16108044494),(1650,1139543212648112304),(1659,136355147006072),(1660,138554170261628),(1661,16174817457),(1663,1695887),(1673,864774697177841687),(1680,70730204160208885702017159),(1683,15772115115),(1684,995415378242396298),(1686,13892976810),(1688,136905037275306),(1689,13960339658),(1692,13892796566),(1694,16174686353),(1697,1139540462862049435),(1699,16174686381),(1701,12765664863547799822362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457737 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x17403b81a90059 0xb601d800b022e 0x1e4103875b09c1 0x17600b81f300ea) (w 0x84116800301f1 0x4a409681f301d2 0x4b401d805d002e 0x3204005802d0252)) (q (w 0x2345be40038016 0xf445168484805b 0x2b3c31386291162 0x91c06783671882) (w 0x59c0f482b51202 0x5c0f9868d02be 0x3c096807f0a5a 0xcc08b80030016))) (q (q (w 0x1dfc03c40338076 0x1d4010805b06c6 0x5c0f9812d0066 0x86001803b0016) (w 0x1e467b81bd04b1 0x29f202dccf91882 0x16c45083d70a0a 0x841b38cf90e46)) (q (w 0x4a4296801703e6 0xc019812d025e 0xe01d800b001e 0x15c4567829b0b51) (w 0x73c00b400b8412 0x8620f8016801f 0x5a019c9d1002d 0x24dc00b403b93ae)))) (q (q (q (w 0x176553801680b7 0x5a03aca0f002d 0x2d8c00b4079971e 0x2164d780168107) (w 0x5a046cae9002d 0x6dc00b40ab8356 0x32e0cc80168193 0x5a025c04b002d)) (q (w 0x130c00b40cf8b62 0x3a6131801681ab 0x5a07cc587002d 0xbc00b411f8372) (w 0x4a612a8016805f 0x5a096c4d3002d 0x72c00b400d801a 0x4fe1078016825f))) (q (q (w 0x5a0b3c95d002d 0x43c00b4037806e 0x13e0278016821f 0x5a03dc07b002d) (w 0x79400b416b8672 0x5d6343801682e3 0x5a034c069002d 0x29c00b40ef81de)) (q (w 0x6663468016814f 0x5a066c0cd002d 0x1e4c00b40c38186 0x19e0338016833b) (w 0x5a0d5c1f5002d 0xb4c00b41b38416 0x6e61778016836f 0x5a0aac155002d))))) (q (q (q (q (w 0xa8400b41bb896e 0x12246138182802f 0xe00183c08307 0xe420dec5a10061) (w 0x140c27d81930a0a 0x9c0b341c1868a 0x72e0ee8d2c838b 0xc20e7c0030785)) (q (w 0x33c46488d505ea 0xb2c07186371996 0x12120f1c24f054a 0x4940938c5910be) (w 0xb3c0ee81d9004e 0x2d2013c6370cee 0x18745f980eb02c2 0xa3c01388c9002e))) (q (q (w 0x325400881e302f2 0x93c0018527000a 0xa92008ccff0412 0x34e409280e302f2) (w 0x1b2c018885b018e 0x6fc00888350162 0x93c0018c83023a 0x9e03681cf0023)) (q (w 0x323a036c125130d 0x350a013c853004e 0x95c219871f088e 0x38c13d86310cde) (w 0x1d143e382091a72 0x74428880030f4e 0x7341558480816b 0x96c092801f1886)))) (q (q (q (w 0x1ebc121863f1162 0x38c69c416183a2 0x4cc21980c703c7 0xc3d781610b1e) (w 0x22ec0e885110376 0x64c05a82430c6e 0x6fc45183311356 0x5860138213041a)) (q (w 0x5c0f1c0b303c5 0x58410481e597e6 0x93c12186371192 0x64c10680b519fe) (w 0x6fc45183311356 0x1cca0b0c0270426 0x206469c82db032a 0x2d40b087bd1172))) (q (q (w 0xcc40df851103a2 0x8344d581931146 0x336a05ac0270426 0x2d465241618006) (w 0x18ac13e8274832b 0xc12181ab0c6e 0x84c0c589ab0326 0x82401380b502c2)) (q (w 0x9e05a869b032a 0x122a05ac0b10445 0x19dc0b282f711aa 0xd141708bbd1342) (w 0x49417a41658812 0x1ae40bc862911aa 0xc5b0829d0d86 0x278c0674195849e)))))) (q (q (q (q (q (w 0x12b406c870d024a 0x321c0b28815032a 0x20d464a80770062 0x320c01380b5000a) (w 0x33fc0df81cf049e 0x53a05ac853191e 0xfc01c416585be 0xb9433c80df0e3e)) (q (w 0xc3d387c70dc2 0x111c08540df89ca 0xa2c4db846d01be 0x6241d0857b03c2) (w 0x7bc0dd81650716 0x1dc018851106e6 0xb9206fc027016a 0x18fc45884090212))) (q (q (w 0x58412782430213 0x1dc018851101be 0x72a06fc027016a 0xebc6458b930326) (w 0x59440c87330716 0x1f4c3de81ef02aa 0x9c06f869b0006 0x42013c0b5022e)) (q (w 0x9c0e782130602 0x2d645882e08023 0x21240b7863f023a 0x93c058840902c6) (w 0x1dc0188c83039e 0x214c01380030022 0x27dc3274011991e 0x1cf438f81250dfa)))) (q (q (q (w 0xe206fc44d0ae2 0x1b8438f803f013e 0x6bc37e812b024a 0xdcc3d385ad095e) (w 0x55600188750f8e 0xfc04f82790dc1 0x27dc092812b0e3e 0x17ac470886302aa)) (q (w 0x19e433d86010c52 0xc420484f50d06 0x1f1c22680df00ee 0x4429984e510ea) (w 0x1e9c01387d50f96 0x4944fb40df8006 0xc06f8cda82ab 0x16b41ca80e681bf))) (q (q (w 0x31243788573090a 0x1ae409281270c9a 0x27c147828d0cee 0x34e407182a5002e) (w 0x33fc127800300ae 0x5e3df82090ed2 0x244c0c081e30549 0x13d202bc24f0e6a)) (q (w 0x28405d8231058a 0x3f402b81250e26 0x33fc12780170062 0x2cca00bc83b0f7e) (w 0x1adc085863f016a 0x28612787351226 0x2d667f80f303d9 0x2d440d817f01b1))))) (q (q (q (q (w 0x3f405081250e26 0x20ec00b80770062 0x37c12780270f7e 0xdec0e24017837e) (w 0x7b45ba89a1012e 0xc10980290f5e 0x362014ccff09ca 0x1bec3d78615095a)) (q (w 0xf6c38e8125016a 0xa403b80310f5a 0x37c12780110f6a 0x28bc4084029802e) (w 0x8242b8800b0382 0x12bc17e40978426 0x5bc5998811024a 0x10240858b6105c2))) (q (q (w 0x22c404b80770062 0x232449d88e110c6 0x18dc31c863b0c7e 0x5c01486950526) (w 0x5e06f824f004e 0x23a014c02718de 0x115c2098755002a 0x2c567803d12f6)) (q (w 0x80c0f88169064a 0x232412780030412 0x218c31b893b0c56 0x18e447082e30c76) (w 0x1ba2005c2930d2a 0x1fc204bc393024e 0x196c04584ad06ee 0x115c229831f0122)))) (q (q (q (w 0x13d41728b6102de 0x2c03b80310812 0x238443188b105c6 0x18e431d863f11aa) (w 0xa434a82930c6e 0x37c00b8ca5049e 0x23540cb400b804e 0x42c465863707ba)) (q (w 0x172a00bc24f0432 0xd140f681b90326 0x1dc07181ea8053 0x18dc34d862b1a72) (w 0x1f4c42782930596 0x120a045c1bf1172 0x18c42ff88b1031e 0x1ccc62581eb01ca))) (q (q (w 0x1a6c69c812501c6 0xa4c416876512e2 0x261c0df88b9109e 0x9c3de80310116) (w 0x246001800b0fa6 0x4940718c4b02d5 0x24434d8cff1a72 0xc445c808b130e)) (q (w 0x9c42787bd0526 0xc00587d3037e 0x5b412e81728117 0x1014271835b024a) (w 0x2641ea85c7063a 0x33fc0148819124a 0x1a6c31588e11162 0xb2c31b86390c7e))))))) (q (q (q (q (q (q (w 0x246427829309ca 0xa65ba80490051 0xe5456085e50319 0x35c01c84830c72) (w 0x1bbc014881904ba 0x4943998c4b0256 0x139434d852f19fe 0xa4c41c882d0eca)) (q (w 0xa412e4039909e 0x33fc0928c4b02d6 0x92c12480390d36 0x14cc0458091130e) (w 0x213c3de82930022 0xc00587d3004e 0xba463480e48017 0x4940bc812b0ea6))) (q (q (w 0xf0c641800b0172 0x4629388530006 0x268433189110d61 0xc145f982f70c4e) (w 0x1c24628824d0176 0xc405c85270022 0xf0c641800b0b36 0x464298cff0006)) (q (w 0x33c09582e913c5 0x472013c0b9024a 0xbdc25889a10442 0x315c01a824d060a) (w 0x20d464a80270e1a 0x82467f8011000a 0xc64183c310a6 0x166c01880b9037e)))) (q (q (q (w 0x125c2ab40118016 0x14dc2a94027893a 0xa4c22685390ace 0x34e2014c5271076) (w 0x18dc059862b1976 0xe61498abb064a 0x1c34092810d019d 0x1464a8039049a)) (q (w 0xc0408e80291092 0x320c0df83c310a6 0x2e410980110006 0x29040e940118016) (w 0x3c1c3402986e6 0x14141c58d310a9a 0x2a52024c5c70906 0x12201bc5c3006e))) (q (q (w 0x18c431588b10d92 0x64c0d282750036 0xcc428285ec8037 0x332024c50309fa) (w 0x1514042408b9a8e 0x1ac5ba808d09f6 0x10ba035ccff068a 0x2340a783310716)) (q (w 0x21607189e3062e 0x34e406780c10279 0x612042c125010a 0xc437d8c5b0176) (w 0x215c27b80488123 0x494042809f15e6 0x1ebc1dc844d0122 0x6fc67f80030f7e))))) (q (q (q (q (w 0x44109802900d6 0x216005859b0062 0x199412680bb0025 0xefa009c1a70e26) (w 0x49404f873518c2 0x1f5440d83b90026 0x6a048c2090006 0x16bc04984f715e6)) (q (w 0x34e44f1810d011a 0x4940a08aeb1666 0x1f1c14980390f16 0x7ec0df8cff0006) (w 0x21404882090116 0xa4035859b0062 0x6e00580110426 0x1bf4689840b10d1))) (q (q (w 0x180a045c71f024a 0x9c09c872506a6 0x18dc364842d0906 0x3ac33788b10d56) (w 0xa14318862f0c56 0xa4c024819304ea 0xdcc272844d0116 0x24400d83b905da)) (q (w 0x166c01880850412 0x84c014806b0006 0x2c05c80110016 0xa669e80668037) (w 0x126145858b16d9 0x339413a801f039a 0x14444d5811b0326 0x6d401b40678ce6)))) (q (q (q (w 0x9d40c9813709fa 0x50436984e5007a 0x13943f687010386 0xa4c10482130ce6) (w 0xc94124824b048e 0x1ae00d8ca4806f 0x7c0e680490599 0x18ac672863703ba)) (q (w 0x14444d580670236 0x77c4ec40498ce6 0x1414626861704d2 0x2fc27e81250082) (w 0x9d401b80870326 0xc427289db007a 0x12463782930b36 0x336c00582130412))) (q (q (w 0x1b8c06887490006 0xde00d80110256 0x268c282812504a5 0x18dc3648ac103ba) (w 0x19cc09580370c56 0x84c104804918de 0xc005801119b6 0xc9201bc01b00d6)) (q (w 0x1c02033c24d0176 0x1246378067006e 0x6c66d82130412 0x166c018806b0006) (w 0x1caa01bc0110016 0x13f42828a7d024a 0x82410982750326 0xb1c0ef8c0a810b)))))) (q (q (q (q (q (w 0x9bc5608abb13ba 0x18c431588b10c6e 0x4ac3748393010a 0x14bc3aa881d0e12) (w 0x31bc1498067006e 0x1ac1048cdb0092 0x2c001859b0062 0xde109801b0022)) (q (w 0x1c8a024c5a51329 0x1241dc82ed024a 0x1c0403389948093 0x12610485a50092) (w 0x1c2412680970131 0x1242978113024a 0x82466d8cdd18de 0xc01b818b00d6))) (q (q (w 0x6c299800b09ca 0x2c05c80110426 0xc13087a68017 0x4f408081ec8023) (w 0x56c1a282bd19fe 0x344c162826a8037 0x30b409289f70dfa 0x1f4c3e3840900ca)) (q (w 0xde67f83730e86 0x3ba024c1d71031 0x644313406592ea 0x3b469c80b317e6) (w 0x19409e8127000a 0xc409289f716fa 0x14fc07240678252 0x1ccc12e839f0522)))) (q (q (q (w 0xee40018241190e 0x1cca035c0310092 0x1ac1ab86db0162 0x1ae01880490772) (w 0x1394018803700ce 0x2c008801b094e 0x4600585a10006 0xd200dc5a10015)) (q (w 0xac3e28681019e 0xb94058886f0cee 0x27ac342824f0812 0x4420a80f3024e) (w 0x97c03040358006 0x1cbc34082a50302 0x93c058802b1116 0x105408280350d0a))) (q (q (w 0xc00881fd0062 0xa3c17c817a8057 0x864167813116c2 0x15d432088d510c6) (w 0x21bc34186770cf6 0x1fd409389eb05ca 0x93c20480b10eba 0xac02484a70d0a)) (q (w 0x440fe8031082a 0xd5a01ac00b0006 0xd434284090162 0x105401580490772) (w 0x6c00180110062 0x9d444e82d08023 0x76c0ec819303ba 0xae08480308037))))) (q (q (q (q (w 0x185c056814513b1 0xaa01ac0410c22 0xae28882430b42 0xe4c3d7826d0f55) (w 0x21bc223844d0716 0x1b7c0928c430552 0xc05b87bd024e 0x27c0ff871c806f)) (q (w 0xac3df8571006e 0x2c3de87a7016e 0x2db201bc0110006 0x2a6415d84471152) (w 0x6742d08b150062 0x4946894041822e 0x16ac361862917e6 0x1f5401885710812))) (q (q (w 0x1f4c0aa80410b42 0xf40d180ac8083 0x2b3c2d6828b02ee 0x218c5b680bf017a) (w 0x15bc3e286290bd6 0x15fc34186770cf6 0x2a6420484470902 0x6742d08b150062)) (q (w 0x1d0c10484a7022e 0x32ac16480308093 0x12602485a10faa 0x231c21b80c10145) (w 0x64c06781050a02 0x9dc13a80e3007e 0xc14581f7046e 0x2a9400780f8807f)))) (q (q (q (w 0x1c445189ab113e 0x169c3e384890992 0x10c2b785590aae 0x24ec431803f16da) (w 0x1a0c33b867b0bd6 0x2a6420484470902 0x6742d08b150062 0x2c00181170a22)) (q (w 0x85c018400f8412 0x27dc00785a10faa 0x1f4c020871f0092 0xdc00880030016) (w 0xae127802a801f 0x49402880b50025 0x93c104840902d2 0x4e01585a10062))) (q (q (w 0x4d400a80870069 0x18ac5678bf3007a 0x86415286371192 0x93c009802b013e) (w 0xc00584a709ca 0x3c01b82090022 0xe2c19e81828027 0x3541198819150e)) (q (w 0xac4223846b08de 0x6745e3896b1532 0x1c42015c4a7022e 0x4940cd807d01a6) (w 0x1bbc00080590726 0x77469e80870036 0xf40f5815f002a 0x17bc4588acf057e)))))))) (q (q (q (q (q (q (q (w 0x18f431f88c90c56 0x2aec19287f90c6e 0x20b43b282090072 0xac036884f0526) (w 0xf400083e2802b 0x2fc05e862b1276 0x82416581810c6e 0xa9c4d140018522)) (q (w 0x14440e882730ff2 0x1cec6a5401b8dde 0x4ac00d881904ba 0x2a642238001130e) (w 0x6745e3896b043a 0x129c27285bb022e 0x639982910eca 0xafc2418d3d169d))) (q (q (w 0x18fc464862b1162 0xe455d87f90c6e 0x120c43b81148037 0x11404d402b9726) (w 0x1fe43058d33029e 0xe2c1ca83930732 0x261c09586ef0056 0x44278c4b0036)) (q (w 0x20b400a87330522 0x139401b800f0026 0x14cc001800b094e 0x1fc00540018022) (w 0x166400540018002 0x2e35d80018002 0xc3e785250f99 0x494032400f8002)))) (q (q (q (w 0x6cc0ad806b0023 0xb643b180b1000a 0x466f85a10062 0x2c2cc800f0016) (w 0x1403f800a800b 0x33fc0108d38800b 0x1c7c11280308017 0x17a007c1250b42)) (q (w 0x27dc2d080311a26 0x90443a87c7001e 0x1f4c3d3813b19ae 0x4ea007c0010006) (w 0xc000800f00fe 0x1e240db813c8027 0xb9a00accff02b6 0x163c1dc83a312ae))) (q (q (w 0x1c7401880150f5e 0x33fc00081250b42 0x2eec0ee88ce8037 0x410a81ad02be) (w 0x440ad858e8043 0x36c33d80210902 0x1bec2d080310176 0xd9c1148cff0036)) (q (w 0x4c002811718ea 0xada01ac7bd0002 0x240ad80ef1472 0x45c0008d2d035a) (w 0x792004ccff000a 0x33fc12782091192 0x31dc0928008806f 0x18dc16786b703ba))))) (q (q (q (q (w 0x3ec640824f006e 0x2601a80010026 0x77403d838b05c9 0xc431b8677059e) (w 0x142d08cff006e 0x28b4172403f849e 0x189c31488b107a2 0x45c0cc815f159e)) (q (w 0x93c01a8001000a 0xb7405640418026 0xb940bb831f06b2 0x1874013895f0902) (w 0x24ec43188b107a2 0x18ec31f86411192 0x1040ee82cf0c6e 0x93c253820906da))) (q (q (w 0x4c01a8009007e 0xfe00481bd0002 0x9741488c5f1a95 0x543998c8b1032) (w 0x443994015824a 0x1c4405d81810042 0x1684018801513ee 0x2401f8cf719fe)) (q (w 0x4c00281170006 0x2601a82090002 0x53c14c8689043d 0xec0ed812d00aa) (w 0x467f81a91776 0x1403b807f022e 0x24000807f1902 0x57c059800a8013)))) (q (q (q (w 0x460008acf17e6 0xb3c1c581dd00f5 0x23244588637090a 0x4ec67f80110c4e) (w 0x100c6408c750006 0x54c05c852f000e 0x4600280090002 0x50428d839d0ded)) (q (w 0x1c008824d0e16 0x54c640852f0a56 0x1400080030276 0x166400440078012) (w 0xe46404007800e 0xc09d800718da 0x31e2004c00118ea 0x2e8c02982150b92))) (q (q (w 0x34cc0a78331047a 0x31dc22d802b0716 0x934410870b024a 0x31d4002800919fe) (w 0x1c63680030276 0x6a2008c0011902 0x8540ed80c70196 0x33fc00280010016)) (q (w 0x17fc05281108017 0x64201863101c2 0x38c02e816b13b6 0x2c67f80011a72) (w 0x16bc02686588017 0x31c06280c1011a 0x49463b845b0016 0x33fc008852b0e12)))))) (q (q (q (q (q (w 0xa4c0048247049a 0x31b409d8c751902 0x400380050006 0x12b42668016800b) (w 0x42c5b0840908ae 0x1421580770062 0x2384171863b10c6 0xa4c07d86950c72)) (q (w 0x31b4001813b18ea 0x88a004c001000e 0x20cc0048c2b09ea 0x1a5431f88b1000a) (w 0xc09d800718da 0x2600080fb18ea 0x5c005c2f7029d 0x10241c58457063e))) (q (q (w 0xc4441810b16c2 0x218c002842b00ee 0xb8c31f88b10c76 0x320434a863911c2) (w 0x4ec63a829301f6 0x40038c6d0006 0x31da008c0090a56 0xf540c3802d024a)) (q (w 0x24295801118f2 0x18ac45d88e11162 0x1a5431b86390c7e 0x4ec0038c6d01f6) (w 0x2e40008c750006 0x2c0a34005800a 0xc437d85bf0716 0x6c2b8886b10de)))) (q (q (q (w 0x1ef405b82290b42 0x1400383670f7e 0xe00780010006 0x13d438980bb0589) (w 0xc4092867705ca 0x15c67f824f006e 0x2667c884f0b42 0x23a005c5a10009)) (q (w 0x25ec0be835f081a 0x9c42b8863302d2 0x9d401e8027026a 0x24ec4708acf13b6) (w 0x18e405f88c90c56 0x455d83250c6e 0x33da008c2930412 0x441278987002a))) (q (q (w 0x1c004800b0062 0x82400780050002 0x1664002807f0006 0x24e2000c3c1000a) (w 0x141c0a14003975e 0xd140dc822f0342 0x84c0008d27111e 0x1600083450342)) (q (w 0xa2411c82fb127d 0x2003c0010cba 0x349c00040098296 0x3e0d880008017) (w 0x2008c1070001 0x3c400040138206 0x5e07f8000802b 0x200cc2830001))))) (q (q (q (q (w 0x274000401b850e 0x9e15680008043 0x2015c27f0001 0x1d4000402d8472) (w 0xde0378000806b 0x201cc0790001 0xabc000403d95a2 0x1060578000807f)) (q (w 0x2021c0f50001 0x21c400040458192 0x1363a680008093 0x2025c04b0001) (w 0xb0400040518586 0x1562dc800080a7 0x202bc23b0001 0xb5400040598292))) (q (q (w 0x17e08f800080bb 0x2006c00d0001 0x4bc0004061911e 0x19e09f800080cb) (w 0x2035c65d0001 0x13c000406d821e 0x1be0b88000809f 0x2038c0890001)) (q (w 0x254000406980d2 0x1e6053800080eb 0x2039c0730001 0xec05540018186) (w 0x7e00f80e88077 0x1ee2838d2102cd 0xd203ec99d0069 0xe9a016c07d005a)))) (q (q (q (w 0x1245ef803b07da 0x2c4d585110096 0xb6109802c806b 0x3ec204807714ad) (w 0x126038820c8077 0x6fc006825f00e5 0x2ac00f86ba801b 0x8c02c8009001e)) (q (w 0x33fc0ad8d39006e 0x124008800d0922 0x440068c80801f 0x14a007c00f0092) (w 0x1bc01a401f849e 0x11a01ac0790786 0xd459980670866 0x33fc00581b90662))) (q (q (w 0x19dc320801f1176 0xc420488930d06 0x38c1e0800f00e2 0x5c51281dd002a) (w 0x2c0278049001a 0x33fc02f814f0716 0x34a42ec401f837e 0x7245ef85190cce)) (q (w 0x2602a80190012 0x1a6c07b84090a11 0x240338c6f19b6 0x1f40a1825f00a2) (w 0x5c51281dd003e 0x2c0df800d002a 0x3c02480710062 0xd441b485d68013))))))) (q (q (q (q (q (w 0x2e240388d330eae 0x1a242bd401999fe 0xc03d8b890032 0x4ea00cc07119fe) (w 0xec6368cfb0a12 0x1ec0ee86bb18ee 0x34e40158019002a 0x1c467f8003004a)) (q (w 0x24030812d00b6 0x246408049001e 0x4cc347822c8013 0x1e2435d80290246) (w 0x16bc01c813d0232 0x33fc002815b0012 0x4469c80230882 0x2bcc0908122801f))) (q (q (w 0x7404186890d76 0x110400789f9019e 0x240028d390046 0xeb40ac40058022) (w 0x173c08c84791782 0x114026844102ba 0x84c132806305f6 0x1cc021804100d6)) (q (w 0x24038800b001a 0x160028c810022 0x1cc02d80250005 0x1c467f80611a72) (w 0xc016800c8007 0xe00280031902 0xcc2a280010409 0x144005821309fa)))) (q (q (q (w 0x53c04080b900ae 0x667f805f00ae 0x89a005c0130031 0x2a409d8671053e) (w 0x31e46368c7719f6 0x77403880310d76 0x1ec015800b0172 0x140048001025a)) (q (w 0x5c09e801501c6 0x2e2000c0030026 0x40028009005a 0x752000c0011902) (w 0x1c6a001c1c70982 0x163d187a501ba 0x238466c82b319f1 0x2666b82190c72))) (q (q (w 0x1fa005c5990001 0x4010800d80d2 0x33fc108801a801f 0x194001803e8023) (w 0x3c038807500ba 0x1d40088cdf0002 0x1fc000800f00e2 0x55c00640038002)) (q (w 0x532001c0010006 0x4c000802102ea 0xc006800f802e 0xe00085990002) (w 0x2c0a889490079 0x1d2006c00302ae 0x12009c071005e 0x6c14580270012))))) (q (q (w 0x44009800700ba 0x1d4010819f00da 0x3c005800d00e2 0xc038800100ea) (w 0x100fe 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h79 h80 h91 h95 h97 h111 h112 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457737 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4117,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1229,(R Z2218 u111 111),Z3458⟩,⟨(R u80 Z399 80),Z1490,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3763⟩,⟨(R u79 Z657 79),Z1766,(R (R Z2750 u119 119) u125 125),Z3928⟩,⟨Z995,(R (R Z2005 u111 111) u119 119),Z2992,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4143,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1297 18),Z2259,Z3572⟩,⟨(R u65 Z452 65),Z1527,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 Z1812 34),Z2804,Z3947⟩,⟨Z1064,Z2043,(R u127 (R u123 Z3061 123) 127),(R Z4047 u91 91)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3619⟩,⟨(R u79 Z539 79),Z1551,(R u123 Z2635 123),Z3863⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,Z2897,Z3986⟩,⟨(R u82 Z1103 82),Z2089,(R (R Z3198 u61 61) u64 64),Z4065⟩⟩,⟨⟨Z333,Z1433,Z2354,Z3719⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),Z2697,Z3903⟩,⟨Z926,(R u34 Z1924 34),(R u123 Z2942 123),Z4011⟩,⟨Z1199,(R u98 Z2148 98),Z3325,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4121,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1248,(R u48 Z2229 48),Z3493⟩,⟨(R u1 Z420 1),(R (R Z1499 u95 95) u125 125),Z2488,Z3769⟩,⟨Z663,Z1779,Z2761,Z3934⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),Z3003,(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z139,Z4147,Z139,Z139⟩,(R u18 Z1308 18),(R Z2274 u112 112),Z3579⟩,⟨Z489,Z1532,(R u55 Z2595 55),Z3835⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1828 98),(R u63 (R u55 Z2814 55) 63),Z3954⟩,⟨Z1071,(R Z2059 u112 112),(R (R Z3093 u59 59) u64 64),Z4051⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1395,(R u48 Z2330 48),Z3635⟩,⟨Z547,(R (R Z1628 u31 31) u64 64),Z2647,Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),Z1894,(R (R Z2906 u119 119) u128 128),Z3993⟩,⟨(R u82 Z1115 82),Z2103,Z3220,Z4072⟩⟩,⟨⟨(R u79 Z340 79),Z1440,Z2364,Z3733⟩,⟨Z628,(R u98 Z1735 98),(R u55 Z2703 55),Z3912⟩,⟨Z962,(R u98 Z1937 98),(R u123 Z2953 123),Z4015⟩,⟨Z1211,(R u98 Z2157 98),Z3337,Z4103⟩⟩⟩,⟨⟨⟨⟨Z88,Z4127,Z88,Z88⟩,Z1267,(R u48 Z2235 48),Z3505⟩,⟨(R u65 Z434 65),Z1503,(R Z2537 u97 97),Z3794⟩,⟨(R Z694 u16 16),Z1791,Z2781,Z3938⟩,⟨Z1021,(R u48 Z2019 48),Z3015,(R Z4038 u91 91)⟩⟩,⟨⟨⟨Z160,Z4152,Z160,Z160⟩,(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨(R Z507 u66 66),Z1536,(R u55 Z2606 55),Z3847⟩,⟨(R u80 Z815 80),Z1852,(R u55 (R Z2829 u23 23) 55),Z3958⟩,⟨(R u18 Z1077 18),Z2064,(R u123 Z3101 123),Z4057⟩⟩,⟨⟨Z261,Z1404,Z2339,Z3642⟩,⟨Z565,(R (R Z1632 u16 16) u64 64),Z2664,Z3878⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),Z2912,Z3998⟩,⟨Z1161,(R Z2116 u97 97),(R (R Z3224 u125 125) u128 128),Z4076⟩⟩,⟨⟨(R u79 Z344 79),Z1455,(R Z2376 u112 112),Z3741⟩,⟨(R u79 Z647 79),(R u98 Z1740 98),(R u55 Z2713 55),Z3917⟩,⟨(R Z969 u91 91),(R u98 Z1948 98),Z2966,(R Z4019 u23 23)⟩,⟨Z1216,(R (R Z2191 u47 47) u59 59),Z3399,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1283 u91 91),Z2252,Z3525⟩,⟨(R u65 Z446 65),Z1513,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u80 Z713 80),Z1799,Z2788,(R Z3943 u23 23)⟩,⟨Z1052,(R u48 Z2029 48),(R u127 (R u123 Z3049 123) 127),(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4156,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1332 82),Z2309,Z3615⟩,⟨Z520,Z1542,(R u123 Z2628 123),Z3858⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,(R u55 Z2863 55),(R Z3982 u23 23)⟩,⟨(R u18 Z1088 18),Z2076,(R Z3123 u128 128),Z4061⟩⟩,⟨⟨Z300,Z1412,(R u48 Z2344 48),Z3675⟩,⟨(R Z588 u16 16),(R u80 Z1649 80),Z2680,Z3896⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),Z4007⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),(R Z3228 u125 125),Z4081⟩⟩,⟨⟨Z372,(R (R Z1471 u31 31) u61 61),(R Z2381 u112 112),Z3759⟩,⟨Z652,Z1751,Z2745,(R Z3923 u91 91)⟩,⟨(R u18 Z981 18),(R u55 Z1970 55),Z2978,(R Z4024 u23 23)⟩,⟨Z1224,(R u123 Z2210 123),Z3437,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4118,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1231,Z2223,Z3488⟩,⟨Z406,(R (R Z1495 u95 95) u125 125),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3764⟩,⟨(R u79 Z658 79),Z1769,(R (R Z2752 u119 119) u125 125),Z3929⟩,⟨(R u82 Z997 82),(R Z2007 u119 119),Z2997,(R Z4030 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1299 18),Z2265,Z3574⟩,⟨Z455,Z1528,(R u98 (R u82 Z2586 82) 98),Z3825⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1813 34),Z2805,Z3949⟩,⟨Z1065,Z2044,(R u123 (R Z3068 u91 91) 123),(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4161,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨Z542,Z1552,Z2636,Z3864⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,Z2898,Z3987⟩,⟨(R u82 Z1107 82),Z2091,(R (R Z3199 u61 61) u64 64),Z4067⟩⟩,⟨⟨(R u79 Z334 79),Z1436,Z2361,Z3722⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),Z2699,Z3906⟩,⟨(R Z940 u23 23),Z1929,Z2946,Z4012⟩,⟨Z1202,(R u98 Z2151 98),Z3327,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4122,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1251,(R u48 Z2230 48),Z3495⟩,⟨(R u1 Z421 1),Z1500,Z2499,Z3773⟩,⟨Z664,Z1782,Z2762,Z3935⟩,⟨(R u82 Z1008 82),Z2011,Z3004,(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z146,Z4148,Z146,Z146⟩,(R u82 Z1316 82),Z2276,Z3589⟩,⟨Z495,Z1533,Z2598,Z3837⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1836 98),(R u63 (R u55 Z2817 55) 63),Z3955⟩,⟨Z1072,(R Z2061 u112 112),(R (R Z3094 u59 59) u64 64),Z4053⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4165,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1399,(R u48 Z2331 48),Z3637⟩,⟨(R u79 Z551 79),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2652,Z3874⟩,⟨(R u82 Z901 82),Z1898,(R (R Z2907 u119 119) u128 128),Z3994⟩,⟨(R u82 Z1120 82),Z2109,Z3221,Z4073⟩⟩,⟨⟨(R u79 Z341 79),(R Z1442 u91 91),Z2365,Z3735⟩,⟨Z638,(R u98 Z1736 98),(R u55 Z2704 55),Z3914⟩,⟨(R Z964 u91 91),(R u98 Z1938 98),(R u123 Z2954 123),Z4016⟩,⟨Z1212,(R u98 Z2160 98),Z3339,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1268,(R u48 Z2240 48),Z3512⟩,⟨(R u65 Z437 65),Z1504,(R Z2538 u97 97),Z3795⟩,⟨(R Z695 u16 16),(R Z1794 u97 97),Z2782,Z3939⟩,⟨Z1023,(R u48 Z2020 48),Z3016,(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4153,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z512,Z1538,(R u55 Z2613 55),Z3848⟩,⟨(R (R u80 Z829 80) u112 112),Z1854,Z2859,Z3959⟩,⟨(R u18 Z1082 18),Z2065,(R u123 Z3105 123),Z4058⟩⟩,⟨⟨Z262,Z1406,(R u48 Z2341 48),Z3651⟩,⟨Z574,Z1643,Z2670,Z3879⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),Z2922,Z4004⟩,⟨Z1167,Z2117,(R (R Z3225 u125 125) u128 128),Z4077⟩⟩,⟨⟨Z345,Z1464,(R Z2377 u112 112),Z3745⟩,⟨(R u79 Z648 79),(R u98 Z1742 98),Z2732,Z3918⟩,⟨(R u18 Z971 18),Z1958,Z2968,(R Z4020 u23 23)⟩,⟨Z1217,(R (R Z2193 u47 47) u59 59),Z3412,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1285 u91 91),Z2253,Z3546⟩,⟨(R u65 Z447 65),Z1514,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z722,(R u34 Z1802 34),Z2793,(R Z3944 u91 91)⟩,⟨Z1053,(R u48 Z2031 48),(R u127 (R u123 Z3050 123) 127),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4157,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1337,Z2311,Z3616⟩,⟨Z522,Z1545,(R u123 Z2629 123),Z3859⟩,⟨(R u18 (R u1 Z840 1) 18),Z1872,(R u55 Z2865 55),(R Z3983 u91 91)⟩,⟨(R u18 Z1089 18),Z2077,Z3177,Z4062⟩⟩,⟨⟨Z304,Z1413,(R u48 Z2345 48),Z3697⟩,⟨(R Z590 u16 16),(R (R Z1654 u95 95) u128 128),Z2690,(R Z3900 u23 23)⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),Z4008⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2132 34),(R Z3229 u128 128),Z4083⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z1473 u31 31) u61 61),(R u48 Z2446 48),Z3760⟩,⟨Z653,Z1754,(R (R Z2747 u119 119) u125 125),Z3924⟩,⟨(R u18 Z983 18),Z1985,Z2989,(R Z4026 u23 23)⟩,⟨Z1226,Z2211,Z3439,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1234,(R u48 Z2224 48),Z3489⟩,⟨(R u1 Z415 1),(R (R Z1496 u95 95) u125 125),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3765⟩,⟨(R u79 Z659 79),Z1777,Z2753,Z3930⟩,⟨(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),Z2998,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1302 18),Z2269,Z3575⟩,⟨Z459,Z1529,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1826 98),(R u63 (R u55 Z2808 55) 63),Z3950⟩,⟨Z1069,Z2047,Z3071,(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨(R u79 Z543 79),Z1606,(R u123 Z2640 123),Z3866⟩,⟨(R u18 Z890 18),Z1892,Z2901,Z3988⟩,⟨(R u82 Z1109 82),Z2096,(R (R Z3200 u61 61) u64 64),Z4068⟩⟩,⟨⟨(R u79 Z335 79),Z1437,Z2362,Z3724⟩,⟨Z626,(R u34 Z1719 34),Z2700,Z3907⟩,⟨Z949,(R u98 Z1932 98),Z2947,Z4013⟩,⟨(R Z1205 u23 23),(R u98 Z2152 98),Z3328,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1256,Z2231,Z3496⟩,⟨(R u1 Z423 1),Z1501,Z2511,Z3774⟩,⟨Z669,Z1789,Z2773,Z3936⟩,⟨(R u82 Z1009 82),(R u48 Z2013 48),Z3010,(R Z4035 u91 91)⟩⟩,⟨⟨⟨Z158,Z4149,Z158,Z158⟩,(R u82 Z1319 82),(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨Z498,Z1534,(R u55 Z2600 55),Z3840⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1837 98),(R u63 (R u55 Z2820 55) 63),Z3956⟩,⟨Z1074,(R Z2062 u112 112),(R (R Z3096 u59 59) u64 64),Z4054⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4166,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1400,(R u48 Z2332 48),Z3639⟩,⟨(R u79 Z556 79),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2655,Z3875⟩,⟨(R u82 Z902 82),(R Z1900 u97 97),(R (R Z2909 u119 119) u128 128),Z3995⟩,⟨Z1156,(R Z2112 u97 97),Z3222,Z4074⟩⟩,⟨⟨Z342,(R Z1444 u91 91),Z2374,Z3737⟩,⟨(R u79 Z645 79),(R u98 Z1737 98),Z2710,Z3915⟩,⟨(R Z965 u91 91),(R u98 Z1942 98),(R Z2963 u125 125),(R (R Z4017 u23 23) u91 91)⟩,⟨Z1213,Z2166,Z3341,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4129,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1280,(R u48 Z2242 48),Z3521⟩,⟨(R u65 Z440 65),Z1509,(R Z2539 u97 97),Z3799⟩,⟨(R u80 Z700 80),(R Z1795 u97 97),Z2783,Z3941⟩,⟨(R Z1046 u23 23),(R u48 Z2026 48),Z3017,(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4154,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3613⟩,⟨Z515,Z1539,(R u123 Z2622 123),Z3849⟩,⟨(R u18 (R u1 Z833 1) 18),Z1860,(R u55 Z2860 55),Z3960⟩,⟨(R u18 Z1083 18),Z2067,(R u123 Z3106 123),Z4059⟩⟩,⟨⟨(R Z296 u66 66),Z1407,(R u48 Z2342 48),Z3661⟩,⟨Z575,(R u80 Z1644 80),Z2678,Z3881⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61),Z4005⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128),Z4078⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1469 u31 31) u61 61),(R Z2378 u112 112),Z3756⟩,⟨Z650,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2733,Z3921⟩,⟨(R u18 Z972 18),(R u55 Z1961 55),Z2969,(R Z4022 u23 23)⟩,⟨Z1218,(R (R Z2195 u47 47) u59 59),Z3417,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1288,Z2257,Z3553⟩,⟨(R u65 Z449 65),Z1515,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z1810 34),Z2794,Z3945⟩,⟨Z1058,Z2040,(R u127 (R u123 Z3055 123) 127),(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4158,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1344,Z2320,Z3617⟩,⟨Z528,Z1546,Z2630,Z3860⟩,⟨(R u82 (R u65 Z859 65) 82),Z1875,(R u55 Z2866 55),(R Z3984 u91 91)⟩,⟨(R u18 Z1094 18),Z2080,Z3195,Z4063⟩⟩,⟨⟨Z307,Z1414,Z2348,Z3716⟩,⟨(R u80 Z597 80),(R u34 (R u1 Z1663 1) 34),Z2691,(R Z3901 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1918 34),(R u123 Z2940 123),Z4009⟩,⟨Z1182,(R u34 Z2134 34),Z3317,Z4091⟩⟩,⟨⟨(R Z378 u16 16),Z1478,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3761⟩,⟨Z654,Z1763,(R (R Z2748 u119 119) u125 125),Z3925⟩,⟨(R u18 Z985 18),Z1988,Z2990,(R Z4027 u23 23)⟩,⟨Z1227,(R u123 Z2212 123),Z3452,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1235,(R u48 Z2228 48),Z3491⟩,⟨(R u1 Z417 1),(R (R Z1497 u95 95) u125 125),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3767⟩,⟨(R u79 Z660 79),Z1778,Z2755,Z3933⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z3001,(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1303 18),(R Z2271 u112 112),Z3578⟩,⟨(R Z483 u2 2),Z1530,Z2594,Z3833⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1827 98),(R u63 (R u55 Z2811 55) 63),Z3951⟩,⟨Z1070,Z2056,(R (R Z3092 u59 59) u64 64),Z4050⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1394,Z2329,Z3633⟩,⟨(R u79 Z545 79),Z1617,(R Z2643 u119 119),Z3868⟩,⟨(R u18 Z894 18),Z1893,Z2904,Z3991⟩,⟨(R u82 Z1113 82),Z2097,(R (R Z3201 u61 61) u64 64),Z4069⟩⟩,⟨⟨Z336,Z1438,Z2363,Z3726⟩,⟨Z627,(R u34 (R Z1729 u2 2) 34),(R u55 Z2701 55),Z3908⟩,⟨Z950,(R u98 Z1936 98),(R u123 Z2952 123),Z4014⟩,⟨Z1210,(R u98 Z2154 98),Z3333,Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4126,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1259,Z2233,Z3498⟩,⟨(R u1 Z424 1),Z1502,Z2525,Z3793⟩,⟨Z671,Z1790,Z2776,Z3937⟩,⟨(R u82 Z1011 82),(R u48 Z2016 48),Z3013,(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z159,Z4150,Z159,Z159⟩,(R u82 Z1322 82),(R Z2298 u47 47),Z3593⟩,⟨Z501,Z1535,(R u55 Z2601 55),Z3841⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1839 98),(R u63 (R u55 Z2823 55) 63),Z3957⟩,⟨Z1076,(R Z2063 u112 112),(R u123 Z3099 123),Z4055⟩⟩,⟨⟨⟨Z249,Z4167,Z249,Z249⟩,Z1401,(R u48 Z2333 48),Z3641⟩,⟨(R Z562 u91 91),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2656,Z3876⟩,⟨(R u82 Z903 82),(R Z1901 u97 97),(R (R Z2910 u119 119) u128 128),Z3996⟩,⟨Z1158,(R Z2114 u97 97),Z3223,Z4075⟩⟩,⟨⟨(R u79 Z343 79),Z1447,Z2375,Z3739⟩,⟨(R u79 Z646 79),(R u98 Z1739 98),(R u55 Z2712 55),Z3916⟩,⟨(R Z967 u91 91),(R u98 Z1943 98),Z2965,(R Z4018 u23 23)⟩,⟨Z1215,Z2170,Z3395,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1282 u91 91),Z2247,Z3524⟩,⟨(R u65 Z443 65),Z1510,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R u80 Z701 80),(R Z1796 u97 97),Z2787,Z3942⟩,⟨Z1051,(R u48 Z2028 48),(R u127 (R u123 Z3045 123) 127),(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4155,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1331 82),Z2307,Z3614⟩,⟨Z516,Z1541,Z2624,Z3854⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,(R u55 Z2862 55),(R Z3981 u23 23)⟩,⟨(R u18 Z1087 18),Z2070,Z3111,Z4060⟩⟩,⟨⟨(R Z298 u66 66),Z1410,(R u48 Z2343 48),Z3670⟩,⟨Z581,(R u80 Z1646 80),Z2679,Z3895⟩,⟨(R u82 Z910 82),(R u34 Z1912 34),(R (R Z2934 u59 59) u61 61),Z4006⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128),Z4079⟩⟩,⟨⟨Z369,(R (R Z1470 u31 31) u61 61),(R Z2379 u112 112),Z3758⟩,⟨Z651,Z1746,Z2736,(R Z3922 u23 23)⟩,⟨(R u18 Z974 18),(R u55 Z1964 55),Z2977,(R Z4023 u23 23)⟩,⟨Z1223,(R (R Z2196 u47 47) u59 59),Z3418,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1290 18),Z2258,Z3561⟩,⟨(R u65 Z450 65),Z1516,(R u98 (R u82 Z2577 82) 98),Z3820⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 Z1811 34),Z2802,Z3946⟩,⟨Z1063,Z2041,(R u127 (R u123 Z3056 123) 127),(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4159,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨Z532,Z1547,(R u123 Z2634 123),Z3861⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,(R u55 Z2869 55),Z3985⟩,⟨(R u18 Z1095 18),Z2086,Z3196,Z4064⟩⟩,⟨⟨Z330,Z1432,Z2349,Z3718⟩,⟨(R u80 Z598 80),(R u34 (R u1 Z1666 1) 34),Z2692,Z3902⟩,⟨Z917,(R u34 Z1922 34),(R u123 Z2941 123),Z4010⟩,⟨Z1196,(R u98 Z2145 98),Z3318,Z4093⟩⟩,⟨⟨(R u80 Z387 80),Z1481,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3762⟩,⟨(R u79 Z656 79),Z1764,(R Z2749 u119 119),Z3926⟩,⟨(R u18 Z986 18),Z1991,Z2991,(R Z4028 u23 23)⟩,⟨Z1228,(R u123 Z2216 123),Z3456,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
