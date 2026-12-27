import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (lf 127005875364007) (lf 7047159881) (lf 136905372803241)) (node (node (lf 5301739535) (lf 133053390143546) (lf 5301739535) (lf 5301739535)) (lf 26941189349415) (lf 53331750412365) (lf 1675405039931916340)) (node (lf 954862087519273109) (lf 3825639475) (lf 7852433429) (lf 3440927)) (node (lf 981886983818403978) (lf 1414163272303001642) (lf 123709890863261) (lf 3359063))) (node (node (node (lf 11208302727) (lf 136349106503696) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 12175256455500821782538) (lf 129207851638955)) (node (node (lf 927820697673220230) (lf 131955757547606) (lf 927820697673220230) (lf 927820697673220230)) (lf 96768768655502) (lf 114912858316945) (lf 16712106216)) (node (lf 118207768879251) (lf 9002857885867424759956) (lf 14430126278) (lf 3359023)) (node (lf 1288081172622163982) (lf 11658617006051033448476) (lf 53332555800657) (lf 3375457))) (node (node (node (lf 1812062219) (lf 102265050841116) (lf 1812062219) (lf 1812062219)) (lf 10994520702001000833034) (lf 7315497035) (lf 62129454063665)) (node (node (lf 7674638256168252850312) (lf 1835104) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 8855446076609772716176) (lf 8658034785)) (node (lf 84628054252200188107210772) (lf 101167352037526) (lf 66526963769417) (lf 3522875)) (node (lf 6509830173) (lf 1745097) (lf 133606435250403) (lf 3457387))) (node (node (node (lf 7453250302387237781643) (lf 113261912113206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 44535523139599) (lf 1666395641519816754)) (node (lf 12013756563) (lf 63225878470707) (lf 133605361377491) (lf 3514795)) (node (lf 6107144219) (lf 101717107875993) (lf 14698504347) (lf 3211591)) (node (lf 1482921) (lf 113812943986823) (lf 127008761233574) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 85771570872336) (lf 1204363) (lf 1204363)) (lf 1035923583082487942) (lf 13490512009) (lf 1080992019110232232)) (node (node (lf 3154239495) (lf 119860592590926) (lf 3154239495) (lf 3154239495)) (lf 1360113478899417126) (lf 44535523123217) (lf 136355885498580)) (node (lf 1677910023) (lf 7852204085) (lf 16443482325) (lf 3178789)) (node (lf 6936696433977169445004) (lf 12685107379) (lf 995415378645057692) (lf 3490135))) (node (node (node (lf 13355835527) (lf 102264782405656) (lf 13355835527) (lf 13355835527)) (lf 11879653513) (lf 129206509478091) (lf 62129722712109)) (node (node (lf 88520417992841) (lf 123159932829786) (lf 88520417992841) (lf 88520417992841)) (lf 3288719401) (lf 132506252353743) (lf 16712007864)) (node (lf 118209782145171) (lf 1396146674501828646) (lf 118211594469526) (lf 3162419)) (node (lf 2214830105) (lf 103916332548252) (lf 106390194929471084095471648) (lf 3539297))) (node (node (node (lf 5033385995) (lf 123155772080156) (lf 5033385995) (lf 5033385995)) (lf 96218878664843) (lf 14027432139) (lf 13577380161131920359472)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 63228026200147) (lf 1056865)) (node (lf 101715094446217) (lf 3825655849) (lf 1794139) (lf 3440961)) (node (lf 88521223381137) (lf 47834058006599) (lf 1892455) (lf 3285391))) (node (node (node (lf 95118293049483) (lf 126456051843126) (lf 95118293049483) (lf 95118293049483)) (lf 7315267629) (lf 12322848423588720623630) (lf 16443662547)) (node (lf 10182981059645553156114) (lf 11289920813158069854226) (lf 981902380739747986) (lf 3244303)) (node (lf 3959644171) (lf 136901614182553) (lf 53332555817037) (lf 3293515)) (node (lf 56628003282983) (lf 127007486173319) (lf 62129454243881) (lf 3375481)))) (node (node (node (node (lf 2617319431) (lf 113259361976336) (lf 2617319431) (lf 2617319431)) (lf 3288670247) (lf 1044949476249747592) (lf 59930565173291)) (node (node (lf 96216999387275) (lf 131955220676686) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 62128917192781) (lf 66528306077785)) (node (lf 3691175955) (lf 12148170901) (lf 1761367) (lf 3309861)) (node (lf 8117414155484147122316) (lf 12550758555) (lf 794719) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749897) (lf 129206509461643) (lf 132507057873069)) (node (node (lf 114910844559501) (lf 133055537627226) (lf 114910844559501) (lf 114910844559501)) (lf 3288702993) (lf 123709085556881) (lf 1990843)) (node (lf 963870386017198226) (lf 101717107957927) (lf 53332287348809) (lf 3424567)) (node (lf 2214797329) (lf 4094042145) (lf 15101296800) (lf 3424615))) (node (node (node (lf 11476770955) (lf 133051376877596) (lf 11476770955) (lf 11476770955)) (lf 129205167055019) (lf 14832771277) (lf 132506789224625)) (node (node (lf 5570256915) (lf 1917034) (lf 5570256915) (lf 5570256915)) (lf 1080961229026295952) (lf 63227757748243) (lf 3227907)) (node (lf 828750302635278484) (lf 3825639449) (lf 12765570287955625000986) (lf 3547567)) (node (lf 88521156264080) (lf 47834057990151) (lf 1612345848116068390) (lf 3506545))) (node (node (node (lf 918820095555379338) (lf 1490998) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906218155) (lf 114912858267791) (lf 16309313747)) (node (lf 99516339626131) (lf 133602945179827) (lf 1744981) (lf 3211543)) (node (lf 102814874558611) (lf 1116994424628641944) (lf 12839352759550854397980) (lf 3440975)) (node (lf 10846928735012546469894) (lf 1035945575462789254) (lf 13282196222757367775272) (lf 3539321)))) (node (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 3288670217) (lf 58829979623499) (lf 1630361895557480490)) (node (node (lf 113811198713999) (lf 119861129461846) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 101553310987325458780586000) (lf 13872528070710125199416)) (node (lf 5838921751) (lf 16443187381) (lf 12617996333166656897046) (lf 3309863)) (node (lf 2214780943) (lf 4094124077) (lf 6376054863) (lf 3539291))) (node (node (node (lf 756688309946753158) (lf 133051108442136) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831877675) (lf 1053962173398212746) (lf 130307833036972)) (node (node (lf 6493974569610265067656) (lf 128657893703776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703057) (lf 132505178546321) (lf 133056612221114)) (node (lf 48929945346069) (lf 828762948696850582) (lf 48934106505241) (lf 3211577)) (node (lf 6509830161) (lf 1441222253529661472) (lf 1859683) (lf 3211625))) (node (node (node (lf 13624270987) (lf 131953073193006) (lf 13624270987) (lf 13624270987)) (lf 1053937981860438154) (lf 14832738445) (lf 132506722107568)) (node (node (lf 14161191059) (lf 136355683172466) (lf 14161191059) (lf 14161191059)) (lf 63225610018867) (lf 120410953392339) (lf 3326211)) (node (lf 1269787) (lf 8120639513) (lf 14832853203) (lf 3260741)) (node (lf 368681) (lf 12027736546106405347334) (lf 127558852821190) (lf 3473779))) (node (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 114363102478478) (lf 2007157)) (node (lf 117110136316053) (lf 133602945163411) (lf 6241853525) (lf 3244315)) (node (lf 120409073868947) (lf 33539064487963) (lf 123709890977949) (lf 3244369)) (node (lf 127005338443943) (lf 7047028807) (lf 132506789404841) (lf 3359103))))) (node (node (node (node (node (lf 141838208024582) (lf 3506559) (lf 141838208024582) (lf 141838208024582)) (lf 127005338427527) (lf 7047028745) (lf 136904835670185)) (node (node (lf 43433863553039) (lf 136351925076026) (lf 43433863553039) (lf 43433863553039)) (lf 26941189349391) (lf 62127843434573) (lf 136905641320661)) (node (lf 1237015) (lf 4094074931) (lf 14832804051) (lf 3473695)) (node (lf 981886983751221386) (lf 1414163272303001626) (lf 1008927827197329612) (lf 3408215))) (node (node (node (lf 13355786375) (lf 1179664) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 12175328513094859710474) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 96218677297294) (lf 123709085573321) (lf 136905574121656)) (node (lf 100615582834823) (lf 1499191) (lf 14430126230) (lf 3457327)) (node (lf 1288081172622131214) (lf 103916399665309) (lf 53332555800609) (lf 3440993))) (node (node (node (lf 2885804043) (lf 113260167282716) (lf 2885804043) (lf 2885804043)) (lf 10994736874783114616842) (lf 6241787981) (lf 13577380161132188991568)) (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 1728595) (lf 1056889)) (node (lf 84628054252200188107210760) (lf 100617260679318) (lf 53332287234073) (lf 3277117)) (node (lf 53328528744465) (lf 1745101) (lf 15705358563) (lf 3178861))) (node (node (node (lf 86321394720907) (lf 117659958689846) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 44535523106831) (lf 1666395641519685682)) (node (lf 14161240211) (lf 63225610002451) (lf 120410953375891) (lf 3547567)) (node (lf 50031738724379) (lf 136901614297257) (lf 990912328639266970) (lf 3293511)) (node (lf 1482925) (lf 127008023060679) (lf 1908841) (lf 3309941)))) (node (node (node (node (lf 9799024774) (lf 95667175669776) (lf 9799024774) (lf 9799024774)) (lf 1035927981128999046) (lf 15638077641) (lf 1117020816129196200)) (node (node (lf 5301723143) (lf 123159127523406) (lf 5301723143) (lf 5301723143)) (lf 1360113478899417102) (lf 62128917192783) (lf 134706416484532)) (node (lf 3691192343) (lf 4094074901) (lf 14832803989) (lf 3195173)) (node (lf 8117288054694580748428) (lf 12685107371) (lf 6510338139) (lf 3539287))) (node (node (node (lf 11208417415) (lf 113259898847256) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 113813212455051) (lf 1639370194860736556)) (node (node (lf 114908697059465) (lf 126458467762266) (lf 114908697059465) (lf 114908697059465)) (lf 3288719377) (lf 123709085573265) (lf 136905574121656)) (node (lf 118209782145159) (lf 1396146674501828630) (lf 53332287348821) (lf 3277107)) (node (lf 2214830097) (lf 103916332482716) (lf 106390194929471083827036192) (lf 3162467))) (node (node (node (lf 5033517067) (lf 126454307012636) (lf 5033517067) (lf 5033517067)) (lf 129204361732267) (lf 14832738507) (lf 132507057856721)) (node (node (lf 3422740499) (lf 1884262) (lf 3422740499) (lf 3422740499)) (lf 797232803100295312) (lf 63227623530515) (lf 3162371)) (node (lf 101715631349897) (lf 3825655833) (lf 51133398278171) (lf 3473729)) (node (lf 123705863938201) (lf 56630151028807) (lf 56631493189671) (lf 3375473))) (node (node (node (lf 95118293082253) (lf 128655075131446) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 12322848423588720590862) (lf 16443662515)) (node (lf 86321931657363) (lf 11289920815357093109778) (lf 1089988771796639890) (lf 3522833)) (node (lf 6107127819) (lf 833265998702641304) (lf 53332555816989) (lf 3342667)) (node (lf 56628540153895) (lf 127008023044231) (lf 66527500755017) (lf 3424633)))) (node (node (node (node (lf 1543626759) (lf 117657408552976) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 1663051) (lf 1630362445917470794)) (node (node (lf 113809185431691) (lf 133054732320846) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510351) (lf 62128917192777) (lf 66528305946681)) (node (lf 5838659603) (lf 16443154611) (lf 48934106587159) (lf 3326245)) (node (lf 8117414157133615890572) (lf 846779546229620890) (lf 6376087639) (lf 3440987))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 1400875) (lf 981897982156300426) (lf 132507057627309)) (node (node (lf 114909770817673) (lf 136354072559706) (lf 114909770817673) (lf 114909770817673)) (lf 7583703085) (lf 132505178579089) (lf 1925339)) (node (lf 963870386017198214) (lf 101717107957911) (lf 66526963769431) (lf 3473719)) (node (lf 270361) (lf 3825606689) (lf 123709823778976) (lf 3457383))) (node (node (node (lf 13624254603) (lf 136349911810076) (lf 13624254603) (lf 13624254603)) (lf 129204361715851) (lf 15906513101) (lf 132506990739664)) (node (node (lf 10134659219) (lf 133057014022256) (lf 10134659219) (lf 10134659219)) (lf 1080961228892078224) (lf 63228026183699) (lf 3260675)) (node (lf 828746454143238280) (lf 8120639541) (lf 12765570287955624935450) (lf 3178821)) (node (lf 123156108116120) (lf 56630151012359) (lf 1612345298024710182) (lf 3539313))) (node (node (node (lf 918828891648401546) (lf 113262180548666) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 113813078204559) (lf 16309313715)) (node (lf 117108525670547) (lf 102816485367955) (lf 5973385299) (lf 3375385)) (node (lf 120407060603027) (lf 1116994424494424216) (lf 12839366271999003951132) (lf 3457359)) (node (lf 10847144907794660253702) (lf 1646665) (lf 13282196226605859799080) (lf 3187075)))) (node (node (node (node (lf 4764917767) (lf 128652524994576) (lf 4764917767) (lf 4764917767)) (lf 7046832169) (lf 58829979639883) (lf 15906726115)) (node (node (lf 113811198697611) (lf 123159664394326) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688294) (lf 101553901283135817486237712) (lf 13872528070710125068344)) (node (lf 47832446984199) (lf 12685058197) (lf 12617996333166656798742) (lf 3162411)) (node (lf 1812127759) (lf 4094124061) (lf 778327) (lf 3244381))) (node (node (node (lf 900812294115631238) (lf 136349643374616) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831894059) (lf 1679437) (lf 131957301805228)) (node (node (lf 7674566190327676371080) (lf 131956428636256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91882494582086001678942224) (lf 132506252353681) (lf 1056863)) (node (lf 48930482233367) (lf 101167352135846) (lf 66526426882073) (lf 3359035)) (node (lf 794657) (lf 1441222253261226016) (lf 63229100089443) (lf 3309929))) (node (node (node (lf 11476885643) (lf 136351119769646) (lf 11476885643) (lf 11476885643)) (lf 1053944578930204810) (lf 15906480269) (lf 1990771)) (node (node (lf 10403111059) (lf 1982578) (lf 10403111059) (lf 10403111059)) (lf 63225878454323) (lf 133605092925651) (lf 3350935)) (node (lf 1946378259) (lf 94300641405253634983526424) (lf 121510733439131) (lf 3293509)) (node (lf 434217) (lf 12027736550504451858438) (lf 127558852821158) (lf 3539315))) (node (node (node (lf 1140973579) (lf 126456320278586) (lf 1140973579) (lf 1140973579)) (lf 15906349229) (lf 114363102445710) (lf 66528306159701)) (node (lf 117110136348821) (lf 1089971177462849682) (lf 7852466261) (lf 3522845)) (node (lf 120409073868939) (lf 33539064422427) (lf 121510733455517) (lf 3342673)) (node (lf 100616656707719) (lf 5973352521) (lf 136904835915977) (lf 3383707))))) (node (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (lf 127005875298439) (lf 14027399367) (lf 1117024664621465800)) (node (node (lf 3154239499) (lf 1523770) (lf 3154239499) (lf 3154239499)) (lf 26941189316623) (lf 53331750412361) (lf 136905641320629)) (node (lf 1677910035) (lf 7852171315) (lf 16443416787) (lf 3490079)) (node (lf 1286173) (lf 1414163272302936090) (lf 1008927827197329564) (lf 3424599))) (node (node (node (lf 10134610055) (lf 85772107743256) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 12175328519691929477130) (lf 1941613)) (node (node (lf 44533509398543) (lf 136353804124246) (lf 44533509398543) (lf 44533509398543)) (lf 1450033) (lf 132505178595529) (lf 16712106168)) (node (lf 118207768879239) (lf 31339772796967) (lf 118211594469526) (lf 3522863)) (node (lf 1288081172219478030) (lf 103916399599773) (lf 106390194929471084095537232) (lf 3490145))) (node (node (node (lf 5033287691) (lf 117658213859356) (lf 5033287691) (lf 5033287691)) (lf 10994736881380184383498) (lf 7315529805) (lf 13577380161132188991536)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 132503030849681) (lf 50033618231379) (lf 8657969249)) (node (lf 101715631349911) (lf 1515577) (lf 66526963769369) (lf 3350935)) (node (lf 6509830169) (lf 14228750536) (lf 16242229475) (lf 3244397))) (node (node (node (lf 95117487743115) (lf 119858981978166) (lf 95117487743115) (lf 95117487743115)) (lf 7315234859) (lf 43435743043599) (lf 1666395090623021106)) (node (lf 14161436819) (lf 63225878437907) (lf 133605092909203) (lf 3383707)) (node (lf 3959644179) (lf 136901614297241) (lf 1810525) (lf 3342663)) (node (lf 12081004712) (lf 127008023109831) (lf 66528037642343) (lf 3342709)))) (node (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 1035927981531652230) (lf 14027399305) (lf 1117024664621220008)) (node (node (lf 5301985295) (lf 126457662455886) (lf 5301985295) (lf 5301985295)) (lf 1360113478899384334) (lf 53331750412305) (lf 136355885252788)) (node (lf 5838675991) (lf 7852236853) (lf 16443416725) (lf 3227941)) (node (lf 8117414157133615939732) (lf 12550824107) (lf 6510338135) (lf 3211609))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 12416524425) (lf 129207314800843) (lf 1639371844329504812)) (node (node (lf 97317584773263) (lf 128657491050586) (lf 97317584773263) (lf 97317584773263)) (lf 7583703087) (lf 132505178595473) (lf 1990891)) (node (lf 819738705199775878) (lf 1396146674501730326) (lf 66526426882133) (lf 3309875)) (node (lf 270365) (lf 103915929829532) (lf 123709890896033) (lf 3309923))) (node (node (node (lf 9597722763) (lf 128653330300956) (lf 9597722763) (lf 9597722763)) (lf 102815948431499) (lf 15906480331) (lf 132507057856689)) (node (node (lf 5570224147) (lf 131957099724906) (lf 5570224147) (lf 5570224147)) (lf 1080961229026328744) (lf 63228026216531) (lf 3187075)) (node (lf 6789122479188201341064) (lf 8120639543) (lf 51133398212635) (lf 3506497)) (node (lf 123705863938193) (lf 56630687899719) (lf 1612345848116297798) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 12322848423038629232654) (lf 134706483716307)) (node (lf 99516071190675) (lf 102816619602099) (lf 1089990970819895442) (lf 3178773)) (node (lf 6107389979) (lf 1116994424628740264) (lf 53332555767837) (lf 3359055)) (node (lf 56628540203047) (lf 963883583378350214) (lf 66527500754985) (lf 3449251)))) (node (node (node (node (lf 2617368583) (lf 119856431841296) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 50033081294923) (lf 1630362445917470762)) (node (node (lf 96216999387271) (lf 136353267253326) (lf 96216999387271) (lf 96216999387271)) (lf 97318524477583) (lf 53331750363153) (lf 66527500640313)) (node (lf 3691175943) (lf 12685090997) (lf 48934106488855) (lf 3162407)) (node (lf 2214813719) (lf 1548349) (lf 6376087631) (lf 3473755))) (node (node (node (lf 92919001391241) (lf 128653061865496) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 1053955576194228362) (lf 131957302051020)) (node (node (lf 114910844559497) (lf 1785946) (lf 114910844559497) (lf 114910844559497)) (lf 3288670225) (lf 132506252353737) (lf 1925307)) (node (lf 963870385950048390) (lf 101717107859607) (lf 53332287348761) (lf 3506487)) (node (lf 6509830169) (lf 1441184869865881632) (lf 15101198496) (lf 3506535))) (node (node (node (lf 10403045515) (lf 1277980) (lf 10403045515) (lf 10403045515)) (lf 837765199746654346) (lf 14027432077) (lf 132506990739632)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 12470404365078758055954) (lf 3285391)) (node (lf 828750302635278472) (lf 3825541145) (lf 12765570287405265141786) (lf 3195205)) (node (lf 123156108116112) (lf 56630687883271) (lf 128108608643271) (lf 3391859))) (node (node (node (lf 918828892453707914) (lf 117660227125306) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686285) (lf 114363102478534) (lf 16309182643)) (node (lf 99516339658901) (lf 102816619585683) (lf 6241820755) (lf 3490073)) (node (lf 102814874558603) (lf 1531963) (lf 123709890978005) (lf 3490127)) (node (lf 10847144912192706764806) (lf 5436416071) (lf 136905372803303) (lf 3219847)))) (node (node (node (node (lf 4765048839) (lf 131951059927056) (lf 4765048839) (lf 4765048839)) (lf 7046897705) (lf 50033081278475) (lf 15906726091)) (node (node (lf 113811198697607) (lf 126458199326806) (lf 113811198697607) (lf 113811198697607)) (lf 792729753094504590) (lf 123709085573325) (lf 13872528070709319761976)) (node (lf 84023517546404981246148614) (lf 16443220149) (lf 12617996332616565440534) (lf 3244331)) (node (lf 1288047087359016974) (lf 4094074909) (lf 778319) (lf 3342685))) (node (node (node (lf 900812294652502150) (lf 1245208) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827026554891) (lf 5436448843) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 133055940280416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 8265082710607389065360) (lf 25636634718)) (node (lf 48929945346057) (lf 101167352135830) (lf 66526963769429) (lf 3391803)) (node (lf 2214830105) (lf 178126521466952) (lf 194620672491619) (lf 3342697))) (node (node (node (lf 13624369291) (lf 1425454) (lf 13624369291) (lf 13624369291)) (lf 1053944579064422538) (lf 8707854109071898132620) (lf 64329148424243)) (node (node (lf 12013723795) (lf 2031736) (lf 12013723795) (lf 12013723795)) (lf 63225475784723) (lf 118211795902611) (lf 3449251)) (node (lf 1946378251) (lf 101717107974297) (lf 14832853195) (lf 3342661)) (node (lf 160532187676712) (lf 118211393167559) (lf 1044962122311188646) (lf 3178869))) (node (node (node (lf 1140973575) (lf 128655343566906) (lf 1140973575) (lf 1140973575)) (lf 8707709976289488486540) (lf 113813011087502) (lf 66528306159669)) (node (lf 954862087250813074) (lf 1089973376486105234) (lf 7852499029) (lf 3359007)) (node (lf 981870491076804746) (lf 32439015923739) (lf 121510733389981) (lf 3277139)) (node (lf 127005875314855) (lf 7047094345) (lf 136904835915945) (lf 3408255))))) (node (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 819750800968704134) (lf 15638012103) (lf 1117024664621465768)) (node (node (lf 5301723147) (lf 117661569302606) (lf 5301723147) (lf 5301723147)) (lf 25841409253391) (lf 62127843434569) (lf 136905641074869)) (node (lf 47830433718291) (lf 4094107701) (lf 14295916693) (lf 3522847)) (node (lf 85837127663781805736280084) (lf 1414162721943142426) (lf 1008927827197264028) (lf 3473751))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 12416589993) (lf 120410416455883) (lf 62129722712141)) (node (node (lf 82209907429036952849072136) (lf 1753174) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288719405) (lf 114912858284177) (lf 136905574121656)) (node (lf 118209782161559) (lf 31339772796951) (lf 14430027926) (lf 3211569)) (node (lf 1318945) (lf 103916332548268) (lf 106390194929471084095537184) (lf 3514795))) (node (node (node (lf 2885902347) (lf 119857237147676) (lf 2885902347) (lf 2885902347)) (lf 102816082665643) (lf 7315628109) (lf 13577380161132188794928)) (node (node (lf 3422724115) (lf 133056342933606) (lf 3422724115) (lf 3422724115)) (lf 132503030833297) (lf 63227757764691) (lf 1056881)) (node (lf 101715631349909) (lf 3825655861) (lf 103972048106303450790821912) (lf 3375425)) (node (lf 6509830161) (lf 1630279) (lf 16242262243) (lf 3342701))) (node (node (node (lf 112709673787531) (lf 123157516910646) (lf 112709673787531) (lf 112709673787531)) (lf 4094042157) (lf 12322848423588720623686) (lf 16443662563)) (node (lf 7748434236364146507923) (lf 11289668611578937106450) (lf 1089990970954121427) (lf 3162383)) (node (lf 6107127827) (lf 136901614280857) (lf 53332555817045) (lf 3244363)) (node (lf 1368103) (lf 118211393151111) (lf 62129454243913) (lf 3252619)))) (node (node (node (node (lf 1006706695) (lf 102264245534736) (lf 1006706695) (lf 1006706695)) (lf 1384489) (lf 15638012041) (lf 1925227)) (node (node (lf 81605370723237347941498886) (lf 128656685744206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360112928808026126) (lf 62127843434513) (lf 2039929)) (node (lf 47832447000599) (lf 12416622771) (lf 1098999269653364884) (lf 3260709)) (node (lf 8117414157133615939724) (lf 12550824091) (lf 6510338127) (lf 3359067))) (node (node (node (lf 13356032135) (lf 119856968712216) (lf 13356032135) (lf 13356032135)) (lf 15637881001) (lf 120410416439435) (lf 132507057873101)) (node (node (lf 114909770817677) (lf 131956025983066) (lf 114909770817677) (lf 114909770817677)) (lf 62125695688721) (lf 132506252353741) (lf 1990875)) (node (lf 963853893275631750) (lf 1396146124410372118) (lf 48934106603545) (lf 3326259)) (node (lf 6509830173) (lf 4094107697) (lf 15101296848) (lf 3342691))) (node (node (node (lf 10403029131) (lf 131951865233436) (lf 10403029131) (lf 10403029131)) (lf 102816082649227) (lf 13758980237) (lf 132507057660081)) (node (node (lf 3422773267) (lf 136355146301546) (lf 3422773267) (lf 3422773267)) (lf 1080961229026328720) (lf 50033618214931) (lf 3195139)) (node (lf 720660063086346376) (lf 66524279136281) (lf 12765570287955625001034) (lf 3522881)) (node (lf 123705863905425) (lf 56630687948871) (lf 1612345848116297766) (lf 3482023))) (node (node (node (lf 112711552868493) (lf 136351656640566) (lf 112711552868493) (lf 112711552868493)) (lf 12684992683) (lf 114912858300615) (lf 134706483585203)) (node (lf 117108257235091) (lf 100617462112403) (lf 1089990970954113170) (lf 3277077)) (node (lf 85232590957988797898440714) (lf 1116994424628740248) (lf 53332555702301) (lf 3408207)) (node (lf 56628003266567) (lf 1035941177416278150) (lf 13282160193960348811304) (lf 3506553)))) (node (node (node (node (lf 4764852231) (lf 123154966773776) (lf 4764852231) (lf 4764852231)) (lf 3825606697) (lf 58829174317131) (lf 1630362445917274154)) (node (node (lf 113809185431687) (lf 1687630) (lf 113809185431687) (lf 113809185431687)) (lf 96218744414351) (lf 62128917192721) (lf 13872528070710125199448)) (node (lf 5838659591) (lf 12416622741) (lf 12617996333166656897094) (lf 3211559)) (node (lf 2214813711) (lf 4094124085) (lf 778331) (lf 3490139))) (node (node (node (lf 110511187435657) (lf 131951596797976) (lf 110511187435657) (lf 110511187435657)) (lf 58827026571307) (lf 1053962173263995018) (lf 131957302050988)) (node (node (lf 114910844690577) (lf 126458870415456) (lf 114910844690577) (lf 114910844690577)) (lf 7583703081) (lf 123709085524113) (lf 1794235)) (node (lf 1253401) (lf 100617327796375) (lf 66526426882121) (lf 3522871)) (node (lf 270353) (lf 1441222253529727008) (lf 123709823778976) (lf 3178857))) (node (node (node (lf 11476787339) (lf 100067235512366) (lf 11476787339) (lf 11476787339)) (lf 1053944579064430763) (lf 15906611405) (lf 132506990543024)) (node (node (lf 12013707411) (lf 1966192) (lf 12013707411) (lf 12013707411)) (lf 32439284441139) (lf 12470512451469814947858) (lf 3293443)) (node (lf 828750302635262088) (lf 8120639529) (lf 121510733439179) (lf 3227973)) (node (lf 123156108083344) (lf 12027664488512367419398) (lf 128108608413863) (lf 3424627))) (node (node (node (lf 918828892453732493) (lf 119859250413626) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906250925) (lf 936862535504150670) (lf 1099011914909499570)) (node (lf 117108525703317) (lf 133603213631667) (lf 7852433491) (lf 3522841)) (node (lf 120407060603019) (lf 33539064487979) (lf 123709890977997) (lf 3539279)) (node (lf 100617059377319) (lf 5973286983) (lf 132506789404873) (lf 3416479)))) (node (node (node (node (lf 9597689991) (lf 133050571571216) (lf 9597689991) (lf 9597689991)) (lf 11879653543) (lf 58829174300683) (lf 15906726059)) (node (node (lf 783705509597364358) (lf 128657222615126) (lf 783705509597364358) (lf 783705509597364358)) (lf 96768768688270) (lf 132505178595533) (lf 136905641238713)) (node (lf 100615582834835) (lf 16443154581) (lf 118211661586583) (lf 3309867)) (node (lf 1288081172622163990) (lf 4094009373) (lf 1843297) (lf 3318163))) (node (node (node (lf 1138699) (lf 100066027552796) (lf 1138699) (lf 1138699)) (lf 58827831861259) (lf 6241755211) (lf 62129722695729)) (node (node (lf 7674638256168252850316) (lf 136354475212896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849709) (lf 8855378520966094717072) (lf 8658034801)) (node (lf 48932092846103) (lf 828762948696850582) (lf 53332287332377) (lf 3506491)) (node (lf 2214830097) (lf 1679561) (lf 194621209395299) (lf 3391851))) (node (node (node (lf 13624500363) (lf 102266795671606) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 1695823) (lf 1666395641519816786)) (node (lf 14161207443) (lf 32439284424723) (lf 133604958691475) (lf 3482023)) (node (lf 3959660571) (lf 136901614297269) (lf 14698569931) (lf 3162439)) (node (lf 1417385) (lf 127007486189767) (lf 127558852591782) (lf 3228021))) (node (node (node (lf 3154255887) (lf 131953878499386) (lf 3154255887) (lf 3154255887)) (lf 1433647) (lf 1712209) (lf 1675403390463148084)) (node (lf 954862087519248530) (lf 1482805) (lf 6241820693) (lf 3408159)) (node (lf 981886983818403986) (lf 11584825526706189451290) (lf 123709890928797) (lf 3342675)) (node (lf 100617059360903) (lf 5436416009) (lf 136905372803273) (lf 3441023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x202a46fc4e10a41 0x119a405c2b9055a 0x11e2470c48b0b1e 0x1732471c47d080a) (w 0x1fc14548e5878e 0x1bf63fd86fc91cf 0x179445f48e98e8e 0x151441948eb916e)) (q (w 0x23be3fd874691db 0x11e2478c16d033d 0x23d604c88f38942 0x22da3a7c6e30e9d) (w 0x1d32476c8c911da 0x23de38283bb0dc2 0x1d2447cc7ed0fd5 0x23f60b6887891f7))) (q (q (w 0x1e8a390c7fb0e41 0x1a6c2d587eb0fda 0x1fae2c885aa8f47 0x179434b48ff8376) (w 0x22ac0b6887a9203 0x241637e87a09207 0x200c35e49078346 0x1c14485c6e11213)) (q (w 0x1af2487c1a3121b 0x1fa4372c6e50ff2 0x1e843fd87f89223 0x24562d589138d7a) (w 0x1c4239dc7fb0e75 0xef40ee875b0f3e 0x2466488869a922f 0x174c48dc6df0f65)))) (q (q (q (w 0x247e110833c923b 0xcf2490c9111201 0x8943064923868a 0x249e012847a924b) (w 0x19243fc87fb0f95 0x10da494c5e50d7a 0x129c1e2492b877e 0x1b8c38344a18942)) (q (w 0x24b63f387c48e0f 0x24be0ee862b0e1a 0xef4315892d0ead 0x24c612882a2925b) (w 0xeea499c1ed0511 0x1b8c4024935855a 0x1f3c38149378d7a 0xe6c42749398e46))) (q (q (w 0x24f61e3847a9277 0x16aa49fc1030679 0x6820e1c4970386 0x8ec145494182da) (w 0x6ec0db88169287 0x251e34a8648928b 0x1e843e583bb0b56 0xf9445549498e8e)) (q (w 0x12ac23d494b9132 0x1ca63f98728929b 0x253e0ee82e90e12 0x182a4a8c34d0651) (w 0x1a324a9c4070bae 0x127c1e2468d8632 0x68a4aac40507de 0x1d1a4abc1b50216))))) (q (q (q (q (w 0x1f9c3ab473b8e76 0x256e1de879b12b3 0x68a4aec2010bb5 0x16d24afc3b911d2) (w 0x1e9c3d249618952 0x16a43a6c74d12c7 0x259e3e7877292cb 0x1dd24b4c4b50b69)) (q (w 0x1b7439847758f4e 0x1cc648285a88dbb 0x1e843c7c7fb0f1d 0x25b6370873e92d7) (w 0x1bfc4b7c7f70e79 0x25b64b6879692e3 0x25ce0b881750015 0xf124b2c9650771))) (q (q (w 0xf9423a49758946 0x25d62bb897492ef 0x1cda3ffc7ff0d79 0x1b7c3914937926e) (w 0x25ee1a2832c92f3 0x5fe0c0800902fd 0x229a0c0c49d0789 0x1fb43c2497d8b36)) (q (w 0x1e024bfc7010f0b 0x1b7438047818ff6 0x1c8c3e788009303 0x260e14687238d7a) (w 0xa34392c6e30e49 0x261e3c28770930b 0x21ba4c4c2010685 0x262e43388630a66)))) (q (q (q (w 0x22fa370c6e10e09 0x1c2a382c867069a 0x1ce60ee87390fea 0x1caa4c6c3650679) (w 0x1b5638782eb0daa 0x1c4a4c7c7530779 0xee236dc1dd0db6 0x138c29147138e9a)) (q (w 0x1db63fd876c9323 0x1e0c3fdc7f70f21 0x235a4cac5511327 0x266646589978bea) (w 0x266e44b84a911ad 0x11ac4cec9670e05 0x26860908152933f 0x11ec23a8059013d))) (q (q (w 0x15dc0bf80609347 0x8042ef417f8896 0x269e10082a2934b 0x11ec23c83f100be) (w 0xe6c42a49a98136 0xee447787f89357 0x9c414d47f98d7a 0x23be25482bf0cae)) (q (w 0x68a4d6c5e50ba1 0x1ce41ad48f791ee 0x1ce62dd88b886b7 0x22a207fc31101fd) (w 0xa7a4d7c84902c2 0x26ce04d89b1849e 0x26d614689390345 0x148a4aac9550cb1)))))) (q (q (q (q (q (w 0x102c30549b789ba 0xbf24dcc6570caa 0x212a335c3130cd6 0x200a4ddc87b02be) (w 0xbd419e48038f4e 0x1b7c3e649bd823e 0x18ee229863a937f 0x27061e083c30981)) (q (w 0xdba4e1c3e908f5 0xeea1b7c37103c2 0x1fb43eb43718556 0x11f422484368faf) (w 0xf9c23d49c588f6 0x1cee39d8382938f 0x1c244e4c7f30d95 0x8f44e5c1dd0006))) (q (q (w 0x19ec34d49cd846e 0x27462a2869a939f 0xa3a3eac7f70fa9 0x104c30949d38476) (w 0x275e16a833893ab 0x1b2e36686cb0005 0x11ea366c40507e1 0x1b3423c49d9805a)) (q (w 0x9b412d46cd88fa 0xd2c1a6883a93b7 0x220c11d885a93bb 0x277e25283c490b7) (w 0x1d024f0c2e1070d 0xd3c4e846e38dc6 0x1d060f685d2869f 0x11f2399c6df0e65)))) (q (q (q (w 0xd341dd49d1885a 0x1f3436f874a93c7 0x1d2e3e787c08dbf 0x1f061378273053d) (w 0x1eca3e6c21f053d 0xb841c147338e66 0x1efe3fb87be8f67 0x11ea4f2c50509d5)) (q (w 0x16ec30c49e7894a 0x27ae371838093d3 0x16ba4bac57512e9 0xa9415049ed8952) (w 0x2164155881c93df 0x27c613f82ad10b3 0xcf2405c80b10b1 0xf74293485985aa))) (q (q (w 0x16bc237852693e7 0x27cc29183c50a06 0x27de013847a93eb 0x8223d8c7ed0f61) (w 0xf9423e47ed923e 0x27e602a8478923f 0x11da4fdc5770789 0x11d24fec027005e)) (q (w 0xbc29349ff87ba 0x78c1694a018056 0x195c115860a9407 0xb541a14a058ca6) (w 0x282628183c4940f 0x1a8435483190d15 0x27ee2ba89fa9417 0xb3e16881df059d))))) (q (q (q (q (w 0xb462e887330659 0x1a84352822f0c11 0x28363a586168e67 0x11d20c0c4a30301) (w 0x1fb41a14a0f8952 0xc4e487528fdb 0xb7c4e54753877a 0x12d41e242d785ae)) (q (w 0x16d422885b085bf 0x1c4e38985a69393 0x16162c283c30b0d 0x11f22c3c4970b55) (w 0x1e9c3e84a1180ba 0x1cee39d83b89427 0x2856350822f0d49 0x215e42b807f1019))) (q (q (w 0x202a36ac6d503b9 0x67a50bc2a5053e 0xcf250cc59b021a 0x1fdc37f4a1b85de) (w 0x287e48985a6943b 0x153c510c7fb0ff9 0x10743a94a238d7a 0x10142ef4415882a)) (q (w 0x25c41c2441d8816 0xcac4c081a2944b 0x16c40e684be944f 0x28a61e183c10b5e) (w 0x1992515c4570c71 0xf2516c61906fa 0x8b4011c0230812 0x28be2fa86588813)))) (q (q (q (w 0x23c43c8ca1d0f21 0x1de250ec16d0aa6 0x256624c83bd12b2 0x131626784c50ea5) (w 0x1a7415285e30cb1 0xb7a518c3590776 0x5842a942df895e 0x9dc5154a338836)) (q (w 0x79251ac6590ca6 0x80c0fc800b0492 0x241648285aa946f 0x14a251cc15f033d) (w 0x1f341514a3b87ca 0x27e602e89f88f9b 0x169a3fec7fd0d79 0x1e5a51ec55112d6))) (q (q (w 0x1d143b5490b9216 0x108e00184230db2 0xcaa3d2ca130f49 0x200435e4937926e) (w 0x11b43b987cf1003 0x1f3e486819e8ee7 0x243a509c9810655 0x25fc0d14a3f8102)) (q (w 0x24140cf4a418a32 0x290e2458642920b 0x29160fe85f90bb5 0x822523c4850b55) (w 0x200c3c44a49843e 0x243447848038d7a 0x1fde3fb87fc921b 0x1a823aec75d0779))))))) (q (q (q (q (q (q (w 0x1e9c3c44a4b8c96 0xe1c37188048f13 0x1d4439b4a4d8d7a 0x148401685228e6f) (w 0x11e40148474949f 0x294e012847c94a3 0xcba52ac4a914a1 0xfbc2904a578e6e)) (q (w 0x29441f84a59949e 0xac1044a5b88ea 0x16a252ec33b067a 0x4640cf4a5f92d6) (w 0x115c22985ae94c3 0x1d6c3cf87e294c7 0x1732532c3bd0cfe 0x8843544a678bca))) (q (q (w 0x176a534c5fd0bb6 0x29b62fe8a6b83fa 0xfb23abc7570779 0x29be2ec85db005e) (w 0x1782538c3e90bc1 0x1cf2492c5d9124a 0x1fde1c2873d8fee 0x16a2539c5f50d41)) (q (w 0x5b41c34a758f42 0x29e61e3852494ef 0x154a53dc2250c11 0x1d6c1de4a7d82da) (w 0x24b6134892c8eb7 0x17ca53fc4b30cad 0x8562e685d3042a 0xcaa3cbc7a70f2d)))) (q (q (q (w 0x1cc0c84a818232 0x1cf639e83829507 0x1542489c9130b51 0x119a510c6bd1442) (w 0xf3c4704a85879e 0x2a1e1f2852091c3 0x682544c5f50ca5 0xf1c2354a8b8102)) (q (w 0xcf4015833a951b 0x2044cf81a0951f 0x3fe06b80fe933f 0x23fa480c6bf1201) (w 0x16444ab48ff8d92 0x2a4609089b692af 0x23c21a7c6c1069d 0x1b140e148f18b2e))) (q (q (w 0x161e36285868387 0x5fa514c57f1451 0x1b24389417f8b02 0x24162c889048e27) (w 0x267a2c5c58b1479 0x1b0c4a4499f8b3a 0x1b5e36b80029293 0xa36cc6d90005)) (q (w 0x1b4400146cf8d9e 0xe36980028da3 0x772369c70903b9 0x1c340ee47098e16) (w 0x1c3638781dc8e17 0xef20eec71103b9 0x1d641de470f8eaa 0x1af640286bc877b))))) (q (q (q (q (w 0x1baa37ac7a70de9 0x1d4437b46eb8ea2 0x1bee3a886fa8def 0x1d7a388c7f30f55) (w 0x1fcc37347518fe6 0x1c563f987148dcf 0x1b3a38dc7f30e35 0x1fd438446cf8fea)) (q (w 0x1c3e3fa870e8e13 0x1b423aac7e70fbd 0x1f9c38546d18fce 0x1d5e3f387568e17) (w 0x1c32001c7c90005 0x1f241de470d8f92 0x1d663cf8762877b 0x1b5a3afc79f0ed1))) (q (q (w 0x1e7c3ad46d78f3e 0x1cbe3a2872e8eb7 0x254a36cc7450db1 0x166c5304745844a) (w 0x1da62cb8a1c8ec7 0x26a20bfc45902fd 0x66c236479f800a 0x1e144b385550a3a)) (q (w 0x1ff43ff88010ff6 0x1eae20d8a848f4f 0x19623e4c7fb0edd 0x18e413b81df0c16) (w 0xeda3f3ca050fbf 0x115c32b47f38736 0x17ac2f689168feb 0x1c06f87ec900b)))) (q (q (q (w 0x26a6372874692a7 0x296a50ec6d70e59 0x1cdc1954a3d884e 0x2a160b0876294c3) (w 0x10da549c99d0341 0x2a5623d847500b2 0x194c32c82770c71 0x2a6608986d8952f)) (q (w 0x2a760d18a9b822e 0x1d4a54fc68314e5 0xeea1e4c3d10792 0x7342d943d19352) (w 0x22c24384c49543 0x23ec34e4487810e 0x2a4c2344aa38776 0x28d2549c081091e))) (q (q (w 0xb544914aa58bea 0x12e02584209247 0x1dc2553c21f0675 0x1ed2554c65f0fae) (w 0xf3c2e6854f0f2e 0x26a41db4aab8836 0x141f8847a955b 0x40c2934aaf80b2)) (q (w 0x2ace08785189563 0x24fa55ac0270015 0x19e432f493f85aa 0x1ee63dc85ee956f) (w 0x1640054ab98e12 0x2af626c8a589577 0x2afe36c876507b1 0x148a560c5f514dd)))))) (q (q (q (q (q (w 0x19e43524ac38986 0x1b7c3244ac5868a 0xf3c2e646df8776 0x254e0728952958f) (w 0x64c0c780d501f9 0x288e20d8a2281ab 0x1d4a564c01707b5 0x1b6c3e34acb8116)) (q (w 0x2b3e0e283b6959b 0x153c1e384c30a41 0x148406f84ec95a3 0x17dc2ec4ad38a4e) (w 0x176256bc3e315ab 0x10143294ad987c6 0x2b242334adb880e 0xc2433f4ac988d2))) (q (q (w 0x149a184c6970d3a 0x10fc2334add824e 0x4c36c4adf8886 0x2b862358467008a) (w 0x15c2571c3c70bb1 0x1092572c7570f36 0x2b9e2358467008a 0x24b2574c44f0175)) (q (w 0x17943218649088e 0x2bae1e38526925b 0x2bb6223843f0c25 0x176a577c6db0f79) (w 0x302578c5e1080e 0xfac2934af3854a 0x1cc6398819e95eb 0x2a57bc7470775)))) (q (q (q (w 0x16ca57cc1250242 0xf3c28b4afb85be 0xf042028ad295fb 0xf041f18ad295ff) (w 0xefc2fb8a9687c7 0x2c0e0818ac29603 0xcea582c4c30cc5 0x15ec1e24b0785ee)) (q (w 0x1c74121457d8afa 0xb94331470b8e16 0x176401782069613 0xc3c17e4b0b8bb6) (w 0xeea586c3430682 0x44c28e4b0f868a 0x17fc1e24b1189a2 0x2c562fd85d89627))) (q (q (w 0x241256cc5fb15b1 0x14245054b17821a 0x2c6e2fa8a731633 0x2c761e085ff1415) (w 0x1a9258fc62f0ca5 0x89c0f24b218d16 0x2c961a289d69647 0x282a593c6d70e31)) (q (w 0x1daa594c3c10816 0x2b9c043808b0db2 0x2b9e1e78b1108d6 0x2cae369871b0481) (w 0x2cb63ff87d70cbd 0xd0a597c5e30bb1 0x178c2e84b3185ea 0xd7c3524b338d42))))) (q (q (q (q (w 0x14962618524966b 0x55259bc3630d51 0x112c2d74035806a 0x7843454b398892) (w 0x133457e4b3b8c12 0x2c7e16f8b1e95fb 0x2cd2401c80315f9 0x29a45854b358d0a)) (q (w 0x2cf6085819e94d3 0x2b6259fc3650d49 0xf942ec4ad98b82 0x2d0e2dd85cc9683) (w 0x1c9a5a2c6870d49 0x149a15dc2bb0e12 0x11f2393c3e7124e 0x17d410449278126))) (q (q (w 0x14d45594b478c02 0x1aa41b28a689567 0x2d2615b86da94d3 0x25dc3938abb08f5) (w 0x6c1ec4b4b87ca 0x149a5a6c5190a2e 0x2a1c1f28b4b01be 0xf041ee8ad29697)) (q (w 0x2d4602b8478969f 0x2d225a9c0ef01cd 0x7ac2e74b498566 0x4640d145ed8bda) (w 0x2d5e180894e96ab 0x11e25acc40708e9 0x4a42914b5b8862 0x10a44794b5d89ca)))) (q (q (q (w 0x2d7e226865291e7 0x277a5b0c42908e9 0x17fc54b49df893e 0x27fa5b1c3c5094a) (w 0x139429149ff894a 0x2d9e113865896cb 0x1f7a5b4c11911e1 0x2d7c54b47df889a)) (q (w 0x1f7e3ef8a0496bf 0x1ab454a8407152d 0x2dae25283bf0d5e 0x1a72504c44b1411) (w 0x1cac17349119222 0x2dbe3ad87e296db 0x109c2e685e3152d 0x2dc623d8479078e))) (q (q (w 0x177a5b9c20514e1 0x2a1a5bac20507d2 0x2dde1f2852701be 0x2de62fe83690d51) (w 0x81a58ac3df1629 0xd8c3514b7b843e 0x19041dd4b7d8bfa 0x23e43a385ab0d3a)) (q (w 0x24243ff86e512c6 0x1e963d286488c83 0x145a5bfc4cd0a31 0x13345204b81899a) (w 0x264c28e4a41821a 0x25b41c249938a9e 0xb9c397875c92db 0x2e0e28483c48e5f)))))))) (q (q (q (q (q (q (q (w 0x1762513c10b144d 0x113c0394b858bea 0x2e260b18550970f 0xac5c5c0df0015) (w 0x2e3e1f38526971b 0x2e46369871b0489 0x21ba5c9c39b0ff1 0xc1c0ee4b9586b2)) (q (w 0x149a5cbc26b06ae 0x1b62546c76d151a 0x1b4a5ccc16502d2 0x1b5a5cdc2a70552) (w 0xf125cec16702d6 0x16bc2c0c5810afe 0xe5c1a883b6973f 0xa9c15481dc9743))) (q (q (w 0x9c14a8b7a9747 0x193e327829e96f7 0x11f25d2c2bf053d 0x82c1514ba78136) (w 0x13344ca4ba98f9a 0x11421149959702 0xa844ed82a29757 0x2eb60fc85da93b7)) (q (w 0x16ca5b7cb6f0611 0x5c40c64baf8956 0x2ece36489089763 0x2a8a5d8c0f11761) (w 0x82a551c2ad0bca 0x7e414d4bb5844a 0x63413c8072976f 0x165c0d04bb98316)))) (q (q (q (w 0xf7c1e24bbb82c2 0x2efe06d800a977b 0x2f061f3809708f5 0x2a5e1c1e70519) (w 0x2f1e0948bc58256 0x1cca58ccb190d41 0x2a59dca0b1676 0x11d25e4c09b013a)) (q (w 0x19e43534bcb894a 0x2f0e3928bc2979b 0x149a5e7c31305f5 0x171a5e8c521171a) (w 0x16444604bd38d66 0x2f5e328829e97ab 0x2a5ecc1e70545 0x77c12d4bdb81ba))) (q (q (w 0x16c4ed8ba90416 0x98c4e54bdd9752 0x2f8621a856297bf 0x19525f1c2010681) (w 0x8941034be584e2 0xee25f3c5d90bc2 0x205a5f4c39b037e 0xaac45d8beb895a)) (q (w 0xf942f04bed855a 0x2fc61f28be697df 0x78411082fd0679 0x272a5f9cb0d0412) (w 0x203a0f4c1ef03d2 0xb843314bf5855e 0x2fe622884c097ef 0xa225fdc7d50cc5))))) (q (q (q (q (w 0xb841944bfd8e4a 0x30061f2852697ff 0x149a601c42b08f1 0x9c5864c05880e) (w 0x15c12e4c0797e6 0x9c01485e084bb 0x279e1f089e69813 0x129454b840708f5)) (q (w 0x30362fa85da9817 0x16c42da857f0301 0x30460c085b4981f 0x10da503c1e7140d) (w 0x101c1f84c138896 0x305e13e81e4982b 0x306635285090b5d 0x194a60dc5bb0cc1))) (q (q (w 0x1fc4084c1d8bfe 0xf3c2354c1f811a 0x308e24786489843 0x243a391c723051d) (w 0x46428c4c25811a 0x21cc0af8842984f 0x21fc0af884e9853 0x30b60af88489857)) (q (w 0x11a2617c6c711ad 0x1b145214c318916 0x27ae4f586bc9487 0x904619c6d70e3d) (w 0xa6c02a8ab48483 0x2a343d04ab5853e 0xe4c35882fa951b 0x156c28184ec986b)))) (q (q (q (w 0x30de15f8ab48ab7 0x196461cc4530c71 0xe441514c3b8caa 0xc3c198836c987b) (w 0xfa4018436d8442 0x310657883ec987f 0xa6a621c5c10bc1 0x1782622c2270442)) (q (w 0x140c2744c47878e 0xa8c12589da9893 0x123424b88909897 0x313e2b58854989b) (w 0x314642985451049 0x314e4598545105d 0x196262acc050c15 0xc3c1a14c5785be))) (q (q (w 0x21e42b5884098b3 0x317620d846698b7 0xd0a62fc41b08d1 0x175c3504c6183fe) (w 0x313e62788b498c7 0x319633e88051195 0x319e2d889c90b11 0x31a61c980dd1869)) (q (w 0x3112635c5bb10d1 0x11640394c6d8716 0xefc1e0858888b3 0x31c662788c098df) (w 0x4b2639cc6f0b61 0xa8263ac523149e 0x176a63bcc090406 0x31e635a86b10b8e)))))) (q (q (q (q (q (w 0x12c625884b70789 0x31ee012802b0541 0x31f631186ad0b89 0x1a2c1e08a7b0d51) (w 0xf0c25e4c7f8d4a 0x320624585a8897b 0x3114150805704b5 0x3116113822103be)) (q (w 0xab4641c5e50c89 0xf0416f8b00990b 0x32262fa8654990f 0x154a645c2df0b5d) (w 0x12e41e24c8d8836 0x2b4c00383ee8973 0x8ec30a4c8f89da 0x324e2fe85da9923))) (q (q (w 0x11e264ac05d0305 0x26423c4c97885a 0x78c1d54c998956 0x112c54a43a98752) (w 0x23021d5ca5b07e2 0x24744004c9b8d92 0x13344c9491d8b76 0x327e205860c993b)) (q (w 0x20c2650c27b1371 0x22fa651c5330a76 0x328e651883b0a6a 0x329644d85451059) (w 0x19bc653c0e505f9 0xcdc151466f8626 0x102c5eb86089953 0xf041e184be97af)))) (q (q (q (w 0x32944524cab8b5e 0x106c4684ca59946 0x32be189833a995b 0x32c6290840714b1) (w 0xbf2659c0570535 0x32d61a0833b01ba 0x307a659ccb30541 0xcea65bc4a90976)) (q (w 0xa8265cccb50712 0x11ea65dc22b044a 0x302a65ecc1517ae 0x10dc4714c0b877e) (w 0x180461d4cbf877e 0x2cf60d48b3c9983 0x2592661c05300e9 0x156a4b2c39b0382))) (q (q (w 0x14c5c3455b81c6 0x29f62cb8a7c970f 0x30725d8c3a31761 0x166c61344a5894a) (w 0x2dfe2c98b7e984f 0x3182662c24b1749 0x16545194c618256 0x1eae2ca87aa9467)) (q (w 0x2502545c59d1515 0x165457e49418b2e 0x2c462cd8b1095fb 0x2eca5aac59b16a9) (w 0x1b146404bb38b22 0x321635f8c849903 0x200a567c6c9159d 0x77c66048038b2a))))) (q (q (q (q (w 0x248635f89209983 0x2a4a51ec3bf1479 0x164c4c94a938b3a 0x29062cb8a409327) (w 0x2a72632c67b18c9 0x1664555459b8b36 0x1e9e2ce87a6953b 0x2b9a518c6c31461)) (q (w 0x1c0994aab8b3a 0x163455941318262 0x16362c98b808267 0x3202559c58f1861) (w 0x16545114ae78b1e 0x26562c989949447 0x2a8a5c0c5931939 0x1f3465e4aa38d8e))) (q (q (w 0x24b635f892c9863 0x320636886e9011d 0x173a64ec1ff1619 0x175c5da4cbd8b76) (w 0x12344114cc7805e 0x9c412d4cc9912e 0x18e2665c29b1966 0xf3c2e84ccd877e)) (q (w 0xbf40038208999f 0x225c1e788ca99a3 0x335623885e099a7 0x26e266bc3ef0a4d) (w 0x182a66cc20103ee 0x32fc1f84ccd999a 0x337602d8ab499b7 0x18362ed8af10c19)))) (q (q (q (w 0x337e46585e511b9 0xf0c28184bf0b5d 0x1c5c0f84ce18782 0x2bbe57785f099c7) (w 0x1a8a672c3cd0989 0x123c4454ce7863a 0x2744ec4ce9902e 0x1a8c189833c99d7)) (q (w 0x310662085e099db 0x33be00284310d99 0x22f44548b7f1135 0x33ce20d861899e3) (w 0x5f267ac47f0fcd 0x940504cf781b6 0xa6a67cc2a11966 0x26405e4cfb8496))) (q (q (w 0x33fe093833c99fb 0x1c631a807104f9 0x1a2a680c2ed03c9 0x98c5954d038a0a) (w 0x1d0e38687429a0b 0x2cea683c10d16fd 0x16ec5634d098a12 0x18242058b58958f)) (q (w 0x342e2f2869896b3 0x5760ae815b0db1 0xa7a686c1090db1 0xbb41c94d0f858a) (w 0xb41a04d118746 0x2c1c015833c9a27 0x340419e4d1585ee 0x1d7268bc02b03f6))))))) (q (q (q (q (q (q (w 0x1ad42e34d199692 0xd0268ec5e11a37 0x1aa268fc027004a 0xbb43454d218816) (w 0x5d46884d2385ee 0xe4c06d833c9a23 0x1c246714d2585ea 0x33366668c3a99c7)) (q (w 0xcea693c1290679 0xb841954d298402 0xd7c1b181e49a57 0x1a2c2828a4e9a5b) (w 0x14842ab84749a5f 0x34c6177833a8aaf 0x2504699c15f108d 0x17d45854d358342))) (q (q (w 0x34de2dd88aa9617 0x34e6445841b1151 0x20b2699c16d1a65 0xb4269dc1190216) (w 0x8ec43542d183da 0x40c2914d3d90be 0x350636089129a7f 0x21026a1c6c11229)) (q (w 0x43443a4d4582c2 0x4344314d479052 0x2182431cd3b104e 0x205a62fc86b18be) (w 0x25020d8c1b1036a 0x1fc49cc28b1272 0x2ff65fe86bc9a77 0x237a6a4c4ad0cb1)))) (q (q (q (w 0x23448348df880a 0x464196490795ce 0xa240218bde9a97 0xab41dc4d4d851a) (w 0xd2c0d983b69a9f 0x354e092800a9aa3 0x141b3835f0259 0x2344454d558012)) (q (w 0x33c63c48cf09aaf 0x3566155807f11ed 0xea5fbc4cd17ed 0x305a055c40d0156) (w 0x230a60bc057009a 0x11ac23483cf0836 0x21ac0f688c29ab7 0x20ca6aec28d1286))) (q (q (w 0xd341e84d5f8366 0x25b64b6855287a3 0x6826b0c565031d 0x34ea6b1c16d00fe) (w 0x1cdc4a84d3b8476 0x2b3e1ac8ace9acb 0xd02523c541148d 0x196c65a4d678246)) (q (w 0x29c61018a709ad3 0xa24145801503e9 0x35b600c81f29ad7 0x35be2ed8cbb0c19) (w 0x35ae36987151ad5 0x26c26b8c0971385 0x1d2c30a49b18122 0x35d604d829e9ae7))))) (q (q (q (q (w 0x2746bbc1ff0541 0x35ee2178b8c9af3 0x35f6049842f08f1 0x29526bfc1690d95) (w 0x17d43514d81885a 0x324e0fc8c929b07 0x361664482711875 0x2ab26c3c4bb0cad)) (q (w 0x16d26c4c5910376 0x15fc2584d8b8956 0x21146c6c5b50b62 0x6dc0d6889b1026) (w 0x308a6c7c1a70376 0x79c1974c238572 0x364e54f82de9b23 0x28f26cac0790541))) (q (q (w 0x79c14c4d97893a 0x366e25885b49b33 0xa726cec1150d95 0x103432c4d9f8466) (w 0x124468c4da1881e 0x2ed60138bb49a33 0x1a026d1c1810b5d 0x1c54369468189ee)) (q (w 0xda430086aa9b4b 0x2c1633c8b049b4f 0x1cf262bc5ff18ad 0x2fe423c4da985c2) (w 0x1afc6854bf991c6 0x36ae0e785b49a17 0x173c2e983f90be5 0x115e22b83c49b5b)))) (q (q (q (w 0x1b4c6bfc1651afd 0x36760888d9c9b5f 0x19924f5c23b13d5 0x16f4340c6610d02) (w 0x1b4c36d87110fca 0x36c627e867e8e23 0x7742de867d0cc1 0x21436b45bd8f5a)) (q (w 0x8d414447ad8112 0x36d602285549b67 0x191c32283fd0be1 0x16ca2f8c26704d6) (w 0x1b246c44db78976 0x1c3c3c685469b13 0x19643198b128a8f 0x12cc25c478d8cae))) (q (q (w 0x23c2589c78d0973 0x1ac05f4db98206 0x32cc63d8bda80d7 0x31ee1008be30676) (w 0x36ee352831318fd 0xa6a6dec5bb0cc9 0x2a6dfccb304b6 0x8bc5354dc1823e)) (q (w 0x370e0f385d094d7 0x1a6434e84fb0cfd 0x2b36566862c8cff 0x1fe26e2c4410c59) (w 0x104c23b4dc7855a 0x372e3e3862c9b93 0x16ec3fe87bf0c31 0x373e3de8dac9b9b)))))) (q (q (q (q (q (w 0x2502550c5791541 0x7342da4dd1811a 0x2e8a6eac4ab1ba7 0x7dc65a4dd78f5a) (w 0x24e604689389bb3 0x20fa6edc1cf0b61 0x28741754ddd869a 0x377e0408b54943b)) (q (w 0x37861d183a503c9 0x5be36886f902dd 0x217237cc09d0541 0x79c1428de38542) (w 0x28726f2c2a500f2 0xad41dd4a1d819e 0x1d8a6f4c3491bcf 0xe82509c1191426))) (q (q (w 0x26c3e643a18e86 0x257e03f895e8e87 0x1b4a6f5c3cf0e81 0x22c0b74ded868e) (w 0x9cc6444def810e 0x2741514df184f6 0x257e155895e9be7 0x2072207c40f0075)) (q (w 0x313662688110916 0xdc26fac5091a45 0xa7a6fbc6e50e8e 0x37ee1238df9857a) (w 0x2e564ee8b95104d 0x4346fec08d0345 0xb040fb82a09bff 0x380e1b386a49c03)))) (q (q (q (w 0x38163cb85130aa1 0x260a211c43f0845 0xb240f2498383da 0xdc2704c2c71c0f) (w 0xf1c2c64e0b868a 0x242470287ce9c1b 0x152c28c4e05943e 0x242450f87cf0f12)) (q (w 0x383e24589148a97 0x3846410834d1019 0x384e1dc83b70556 0x1e9624587a515cd) (w 0x22ba70ac50d01fd 0x1f0a70bc84f02c2 0x15b43ae4e198d96 0x2f0c1a0456f8ade))) (q (q (w 0x38160b68e049787 0x386e6128c290f9d 0x2f0a70ec59b0eb9 0x2f0e48786bd0206) (w 0x382a70fc1fd1969 0x2f0e3728bc30e8e 0xd4c1ab839903b9 0xd141a04e0b8eb6)) (q (w 0x388614683bb03ce 0x2192711c5f50d51 0x2eea712c8990232 0xb1c0354e278dc2) (w 0xf661fb83d880d7 0x1fec714c43d0aa5 0x38ae2b487fd1226 0x48c04b8205187d))))) (q (q (q (q (w 0x1c0be4c3f8066 0x1c0c1417d800a 0x5b442f4e2d800a 0x38c6036818a9c5f) (w 0x62a5e1c07f1785 0x5322bdc57b01ee 0xaac69d4e3381ea 0x1d5c3bc849a9a77)) (q (w 0x1de642d88ce8937 0xd242dc1130f9d 0x1bc408e403586c2 0xd741788cfe823b) (w 0x1b0c15683d08de3 0x2f0e1558bc29c6b 0x2243d68b9d10b5 0x2e6c38a81f490b7))) (q (q (w 0x371e3638dc69c6f 0x1a9211ac2350515 0x71c4044e399a46 0x1a143524e3b8382) (w 0xd9c0f24e3d86ce 0x39063438e029c7f 0x214a721c0430dad 0xd3444a4ddd9bba)) (q (w 0x7045c94e4590c2 0xd9c1b481e49727 0x391e3e2862c86d3 0x392629884851229) (w 0x392e17084cd0cc9 0x2e4a5fbc67917ed 0x9ec61d4b938d92 0x9e40c5427b8caa)))) (q (q (q (w 0x2cbc5214279874e 0x1f2453e4a43878e 0x311e0f38c46965f 0x1d72726c4c70ea5) (w 0x6640cd86d91c56 0x146a727c0850112 0xc22672c51919ca 0x159c3f1875d0bd6)) (q (w 0x44c50f885b0db2 0x2240428ce50332 0x1e1437287e90a66 0x65c71441998ffe) (w 0x6642b48a1f0b4a 0x1b943fe87a10ff6 0x8ec53b41998a66 0x169613681e48613))) (q (q (w 0x6822f5c1ed1979 0x584549485b82be 0x358c40d4a778836 0x358c4084ce590fa) (w 0x38a636288d69ac7 0x394643f823b1199 0x21ca729c9411109 0x2fd443f4e55811a)) (q (w 0x395e0d5884897eb 0x3966407815f1011 0x152a672cce51159 0x22522a5c535021a) (w 0x220a72dc82b0a8a 0x151446e4e5d8a8a 0x39744144e5f907a 0x20ac6148a189cbb))))))))) (q (q (q (q (q (q (q (q (w 0x16ae66485aa9cc3 0x398e41e8535114d 0x2eea2d5ce5f0b55 0x399642a8897011a) (w 0x399e0dc81b5100d 0x39a60d087911919 0x6240c7850b01f9 0x2dbe27e8b6e81fb)) (q (w 0x22d2735ce531169 0x208a736c88502da 0x19405e4e6f80fe 0x20540b6880e9ce3) (w 0x39ce0d1819f00fe 0x222273ac1770ac5 0x23426b1c8731ac6 0x249a73bc8850476))) (q (q (w 0x35ec4bb49278862 0x249464f8a8707c6 0x25de30683e51682 0x254c586802f17e5) (w 0x387e0f08e1e9af7 0x21da73ccc25112d 0x17e461d4c5b98b6 0x12442498b6e9cf7)) (q (w 0x350c50f89210fd2 0x21da5b7c5e50dca 0x286a73ec84102c2 0x141c07f4a1b823e) (w 0x49c67f852302a2 0x39fe63f8cb481ff 0x32d2740c02f0411 0x211a65aca5d19a2)))) (q (q (q (w 0x176a668ca3911e2 0x2452741c1fd0456 0x14d44504e859992 0x14d443a4e87906e) (w 0x103401e4e899052 0x16aa05cc0b9017e 0x7c055440d8f42 0x30862cc8c208157)) (q (w 0x308a62ec59518b9 0xd7c6764c238d8e 0x24d6363893499db 0x320a523c58f148d) (w 0xf0462b4c838d7e 0x3a2e0e48d8c98af 0x257a2ccc5991bfd 0x6dc6ac495f836e))) (q (q (w 0x29de0d58a769ab3 0x25923d1c6c10f45 0x164439849658d92 0x164e2c98d5a8b23) (w 0x17c22c7c58f120d 0x167461241d983b2 0x1cc62ca87728be3 0x291a3b9cc9716e1)) (q (w 0x165464649078d82 0x1e9636287a48b2b 0x2c4a1e8c6c307a1 0x12342344a47858e) (w 0x12f61e084bc9627 0x149a5b8c4971045 0x9c40f240298052 0xcf46538522984b))))) (q (q (q (q (w 0x208429d8806991b 0x329e0868a38992f 0x206a6adcd1f1385 0x37fe11d8e51055e) (w 0x2eea746ccdf1221 0x22d442a807f0356 0x6a442a41ab9046 0x3a3e1e788aa8353)) (q (w 0x3082748c51b16fe 0xbd40054e93891e 0x3a5e100860c9d2b 0x21d643a853310f1) (w 0x20ca5b6c00316d9 0x26e274cc89d0a76 0x368401d49b9999a 0x38ec72b8816999b))) (q (q (w 0x38ee04d8cee9b43 0x212a72bce8d11ad 0x227443d8833194e 0x3a6e29988a69d1b) (w 0x32844dc4e9d9182 0x26e41128dbe9943 0x6a441e4e9f9876 0x3a861e38ab08353)) (q (w 0x2122751c76507ad 0xa4c23c4c5198a2 0x7846ec4ea598fa 0x300411289769bb3) (w 0xe0a4bbcb4117de 0x216c42a4ea782be 0x40fa485b910a 0x844384894f0e2e)))) (q (q (q (w 0xe1414782670606 0x25e411d89430612 0x5b437f870312de 0x253e5538a5c8003) (w 0x235445085331175 0x21d643a8882954f 0x1732754c67d1009 0x28e42dd810315d6)) (q (w 0x31466288839106a 0xf1c3328a070ba5 0x281e29185270986 0x349a755c1e713b5) (w 0x6e42c34ead85ea 0x2dc65b889148b0f 0x32ca757c5bb140d 0x397c72b4eb183ee))) (q (q (w 0x264609489909d67 0x287a75ac3591545 0x18c0e94eb798e2 0x82275cc0c1017a) (w 0xab414442238446 0x3ade2cf8eb69d77 0x3acc75ec3591079 0x3afe0e288289d67)) (q (w 0x3b0617a81290fd9 0x31f423c82770c75 0x94c218809b053e 0x19ec31489168c77) (w 0x236c46889211906 0x124424986b51196 0x350c3e5835706a6 0x217415686e51cae)))))) (q (q (q (q (q (w 0xe4a761c8d70376 0xa9468087f9072a 0x26cc4fc87431bf6 0x383c23f8091112e) (w 0x2dc61278d4316e2 0x2c4de83451cad 0x6ec7598ec316e2 0x49c7574b7191ae)) (q (w 0x236c74e88d11d5f 0x1f542cf86b51196 0x2dc43ff87b10ffa 0x1fe25b8c6b11d66) (w 0x1d740ee8b490732 0x232c49084fd0eb6 0xd5c1a984910926 0x6ec72b8d43143e))) (q (q (w 0x248646b8b71110a 0x3b0e1a180e51619 0x1ffc3d889ad1195 0x3b0c0f38527078e) (w 0x14cc45381270a46 0x235c5b889211d66 0x79c33a834296e3 0x232c3ff87b1135a)) (q (w 0x49c2918527078e 0x2dc44908533114e 0x22aa490c8d71d66 0x22225b8c87b121a) (w 0x2fca759c873121a 0x24c5ad4ec58cb6 0x3ac0e4814c96b7 0x14cc29188a6829b)))) (q (q (q (w 0x292411180bc9d8f 0x39744788c529493 0x1f3a764c103024e 0x7240c44ecb8206) (w 0x392424a808e9d9b 0x1b64368875d0dd2 0x2012374c0130226 0x2b3c5d089110732)) (q (w 0x3926372874706b2 0x12543fc8e0b0775 0x2963728747014a 0x390a705c0370175) (w 0x2372721c1dd0026 0x17a41ad49219242 0x3b3e17f81e486b7 0x15420e9c1d30171))) (q (q (w 0x40c48487971586 0x1f2462e4ac38f9e 0x1cf408189228f93 0x642491c7cf1b12) (w 0xf3c4494ed18a1a 0x13b41e08cd69da7 0x44c1e687529dab 0x3b5e5bf858d022e)) (q (w 0x15a42b3878911b6 0x3b6648489630b4e 0x45c08983f50ea5 0x3b644638b7f0b1a) (w 0x15a42b38d430f12 0x229c48489630b4e 0x3b6601f859f1d3a 0x1da76dc8b50d62))))) (q (q (q (q (w 0x3abc4264077893e 0x584412884b10a2 0x313c50f8ac30a8a 0x1ad43ff87b10fae) (w 0x17c5a84edd9db6 0x11e41ee87de96a3 0x208c0498edf88f6 0x1d5c11b8e469dc3)) (q (w 0x106c48386130c32 0x18f42dd8ee1112e 0x1ff43df890912c6 0x2f0c46888db1196) (w 0x350c2b3856908fe 0x3b7a723c85d143e 0x201c03c8e5b095a 0x40c093890f0be2))) (q (q (w 0x1f5c3d885bb140e 0x15144688bc30ffe 0xe942818190940f 0xd468084ed0a0e) (w 0x49c0e487ed0a46 0x207c41c8e5b80c6 0x396c40c4edf8012 0x2f0c76f8a0711da)) (q (w 0x167c42e8e470a8a 0x3b7476d80091242 0x2f0e0488d0e940f 0x1d0c723c2bf03c9) (w 0x7dc7234e5b9366 0x243c03c82a3053e 0x396c1f74edf8206 0x148c29384ed0782)))) (q (q (q (w 0x3b6c00489211dbe 0x3b74503824f1a22 0x281e45a86b10d6a 0x1cba688cec10015) (w 0x2cb433283f50cfa 0x16ec26685170186 0x229c46d88cb0016 0x350c2b3856911a2)) (q (w 0x1f5c4848789143e 0x167c1918e9d0ffe 0x36f62668dbc8e5f 0x3444397c3750e5d) (w 0x1cba688c6b5140e 0xeda397ca070d6a 0x236c63283bb04ce 0x244448c87470ad2))) (q (q (w 0x255272dc6e5143e 0x25564d483bb054a 0x4a4291852709ba 0x7dc62a8ead068a) (w 0x1cbc00581291662 0x1ac450389211a22 0x3b4c463472f916a 0x1fda4d4cb7f0a36)) (q (w 0x1864566826b0a9a 0xd4c1ab85bb1922 0x236c72d88d11196 0x1ff43df88851cee) (w 0x20a2503ca1f0ad2 0x49c5188ecb02da 0x1b943a387ff11f2 0x2fcc62acd4308fe))))))) (q (q (q (q (q (q (w 0x2fca688c0091242 0x3b64688cd111d92 0x1cbc00489090dc2 0xf541fa84c49d83) (w 0x2dfc463851b0a32 0x131676a852287ab 0x2448486e11a21 0x1ba63748940918f)) (q (w 0x1e243708ed71102 0x287c2b485671212 0x21ea440c27f007e 0x15a41ea88810dd2) (w 0x350c37087890ace 0x9fc01f8909143e 0x212a1eac8a70a66 0x6444268851123a))) (q (q (w 0xd1419e82fd0622 0xa943fc83bb072a 0x11ec14f8053078e 0x26c5a881e708f2) (w 0x11fc62a84c5161a 0x287c6a185650ad6 0x1b943a383d50012 0x35042b488048dd3)) (q (w 0x2d440f2847f05fe 0xa94133829f0492 0x174434a8d890776 0x1b943a387ff0f62) (w 0x379a34ac09b0a7a 0x1b6c047888186ae 0x1d741cc83970dce 0x38ac4918013131e)))) (q (q (q (w 0x21ec5b8816d1282 0x117c0f381f70d2a 0x149c2628b0d078e 0x1ba429e85411d92) (w 0x242437286e10e8e 0xf5413f803f0012 0x23e76089210e5e 0x229c2998e3b1d09)) (q (w 0x159c2b480a487ab 0x1b8444288231cd6 0x2964848a1f1a86 0x26c23c864f0c45) (w 0x292311c2530862 0x188c26281271cbe 0x23c1298bc307aa 0x1cbc49085c51d82))) (q (q (w 0x664735408f8012 0x2424370865b0333 0xf56465885d114e 0xb54327c30911a1) (w 0x392441e81270fda 0x287c44285690ace 0x1cbc42e86bd0dc6 0x3b1c33a87ec8d2b)) (q (w 0x1b8404783d51d92 0x232a373c72f1212 0x23c1ea86e70d2a 0x32c72746958e5e) (w 0x1b843278e6b121a 0x193e35e86e31212 0x392405f81c91079 0x11fc04882c500c6))))) (q (q (q (q (w 0x2942b3856918e2 0x167c4658a1f1a86 0x1b6c1ab867e8dcf 0xe641cb87e1100a) (w 0x38ac49183bd0eba 0x232c3ff816d11f2 0x2214373853d0a82 0x1cbc49086950cb6)) (q (w 0x23e04786ad011e 0x281a33fc2c31d61 0x1cbc42e89210c7a 0x149c6bd8ec68d2b) (w 0x14cc45386e79d92 0x1cbc48486e10d2a 0xf5639783d50d2b 0xf54374cb5d0015))) (q (q (w 0x8d21eac695011e 0x1d6c5d186db00f2 0xd4c1ab847b0eba 0x396c1e383f519a6) (w 0x11fc46d88850b1a 0x1e2439285670ad2 0x242435e8a1f122a 0x53405242358a66)) (q (w 0x167c63883410446 0x15a44428e49107a 0xd144658a1f0ace 0x229c00581291cb6) (w 0x1b9a0a6c85d046a 0x8d445389090dc2 0x1cbc047814d10ba 0x28120a6c3d50d5a)))) (q (q (q (w 0x2a5423a83bf089a 0x11ec04c80a48447 0x236c2c683c719a6 0x242448a878908fe) (w 0x1cbc0a688a70a66 0xd1450d8c8c829b 0x232c7248e5b107a 0x221450f85670ad2)) (q (w 0xd5c34e43d58252 0x1a5633e8c650db6 0x23c0a683d50015 0xd144aa43d58e5e) (w 0x3947618d270e8a 0xf54763852709ba 0x1cbc0a6800b0252 0x7920a6c921011e))) (q (q (w 0xd840e4807900d6 0xcf40528e6b06ba 0x11fc724883d023e 0x1b842b3856918e2) (w 0x242450f89151196 0x248400582f90b3e 0x1cbc047814d110a 0x53437488a70a66)) (q (w 0x7dc14d408f811e 0x23c45a414d8586 0xd8628c88a6811f 0x236c4688eaf1cbd) (w 0x1adc04743d59196 0x1cbe0818e788dcf 0x236c73b89e911a1 0x11d439747459196)))))) (q (q (q (q (q (w 0x2fcc08183610a3e 0x21742b184c312a6 0x287c2b289090f12 0x1d121b0c91508fe) (w 0x1ff43df83610826 0x1b9c42e808f0d66 0x1cbe0938e5e86c3 0x14cc453899117e6)) (q (w 0xd86373808f06c2 0x1b3423c84d913bd 0x145c27188a68e8b 0x11d404d83c70016) (w 0x1a523a2c4c30e8a 0xb143ae8e9f04be 0x1d1444b8cc9090a 0x158c2618b2d09fa))) (q (q (w 0x1fa446588d10b76 0x159448487890dca 0x372a3a2c44308fe 0x178c13286970d2a) (w 0x104c5af86130c32 0x1efc23f84430e8a 0x287c48a85bb0fd2 0x236c46886e50ffa)) (q (w 0xd8431e86b31196 0xd86490808f0dce 0x1ffc3d887d707a9 0xd8429988a70d66) (w 0x254c5f94361811e 0x16ec3488b2c87ab 0x23b441c883518a2 0x2424370859f1cba)))) (q (q (q (w 0x1a462a287ff0f62 0xd8234ac39b0709 0x11d2047c08f0d5e 0x5c475b436193be) (w 0x5d475b46978016 0x1a5e0478697011e 0x1a5c74d872f0a45 0x313c56188b48d2f)) (q (w 0x38c277800b02ea 0x1a5e04781590d2e 0x3b2409386fd0819 0x1a5c35c440d898a) (w 0x1b9e1a28d268d2f 0x5e60bc817b0015 0x22144d58e770fed 0x3a1423f89f88e5f))) (q (q (w 0x1cbc42e8bc3122a 0x1d160ac805b02ee 0x8cc14f807910b5 0x26ac3fc87f7054a) (w 0x217448488850dc2 0x1d1400581730e5e 0x3fa3a2c17902b2 0x2ad40ea82a5161e)) (q (w 0x1a44397885d1786 0x3b2c3a38ec70986 0x14cc45381590dca 0x26440bb805b0b3e) (w 0x26440058533114e 0x5e43a28533114e 0x3fe04789210d2e 0x2f0c74241798d6a))))) (q (q (q (q (w 0x22d4677823510ba 0x248402d8055114e 0x8d60bc808f01fe 0x5e4348c8c71169) (w 0x29445a4235846a 0x5e411a8bc30d2f 0x8d6047892100b6 0x8d42998691114d)) (q (w 0x188c206469182f2 0x14cc45386911786 0x23c004805b046a 0x5e449080ff0b8a) (w 0x3b5c2668db482f3 0x22d42b388cb11b6 0x1e243cb84430342 0x242450f89150dc2))) (q (q (w 0x8d604788a702b2 0x8d407086e71cb5 0x22d404781790016 0x3b1c071800a846b) (w 0x23c0bc8235177e 0x1b3207fc0ff0d66 0x3fa0bcc05d00aa 0x66446542358d62)) (q (w 0x22d435e87070cb6 0x3a120ccc8a710ba 0x2c02d8bc302f2 0xf041e18cf4881b) (w 0x19e41a2868d0f46 0x36c0718677067a 0x14cc0cc840d01c2 0x3fc0478921114e)))) (q (q (q (w 0xcfa070c2350b86 0x292405d81930292 0x3b2c1ca82d50392 0xe1452680a5107a) (w 0x39dc2b285671c92 0x13c02a88851196 0x287c39786e308fe 0x1af448a8e2b0016)) (q (w 0x8d445a885d02b2 0x193c442404f811e 0x14f411a885d116a 0x1ba2027c04f0a82) (w 0x38407f804f0012 0x7943788e5e809f 0x19fc5e18c370d2e 0x384047800b00b6))) (q (q (w 0x8d449080ff009e 0x1abc07f80e116ba 0x6ec07f86ad01fe 0x23e2568b5a809f) (w 0x24f2052c5bb19e5 0x12b423d40e1895a 0x5262688e4c81ff 0x23720c9c4ad1af9)) (q (w 0x944ed4199809e 0x1abc35b86b3161a 0x1c211ac007000a 0x1aec39d40718752) (w 0xea611382d2867f 0x25f4206c12b171d 0x7fc04e89da8b8b 0x16762ce88968c47)))))))) (q (q (q (q (q (q (q (w 0x26ac19f45c58b8a 0x165e2cb88b4867f 0x2a327c6830e65 0x5dc0e845c58b8a) (w 0x49c23785630b8a 0x264426c85230a42 0x16c42d784ab12fa 0x2f542d7818117aa)) (q (w 0x1a361ee83c48b8b 0x15dc2ba85590a42 0x16744be85c517aa 0x2ca425f45c58b2e) (w 0x7941638e708d23 0x2ddc00546978126 0x1ba61ac89348dcf 0x602378c5590a41))) (q (q (w 0x16c2b1472f89b2 0x29ac70f473b93b6 0x2406d8be08e8b 0x215c37e819c8f47) (w 0xcfc1dc82e10e8e 0x236c2e286bb1356 0x21740e589f1110a 0x56406d8bdd18ea)) (q (w 0x40c238846f0ac6 0x293c54385230a42 0x1adc2e2818109b2 0x16bc25589ed0d66) (w 0x2f542d881a70b3a 0xa9414d419d92fa 0x6760ce8596867f 0x672237c1450259)))) (q (q (q (w 0x155a0cec5970d5e 0x15d42bb83c507ba 0x155e5ea819d0b3a 0x15dc1e284050de1) (w 0x155c5ea819d0aea 0x1cca0cec59712fa 0xab414645579a12 0x165e16c89508aef)) (q (w 0x22122cec53b1055 0x1ad454a45c59356 0x104411480388d77 0x9d403a42298cb2) (w 0x3302378c0bb0182 0x17d42ed87ed843e 0x136c52c48059616 0x19da463ca9f10b7))) (q (q (w 0x2ea2491c5030a12 0x10dc23e493d849e 0x2556202852092a7 0x235a4bec3d110d5) (w 0x6743724a07855a 0x21f43e485948dcb 0x235a524c87710e6 0x165445a4a4f8d7e)) (q (w 0x2372535c8d1112e 0x1d1c390894312fa 0x25f60ce89ab076a 0x25f442f83d11105) (w 0x9d4169497d833a 0x2c3e6638bd09587 0x17845adca631409 0x148428186710b12))))) (q (q (q (q (w 0x23444b467198de 0x69c5ca897d16e3 0x2c09086b110ba 0x195c152802d0d5a) (w 0x1754491858914c6 0x31bc0168bdb07de 0x16b451a8b0f0ce2 0x2bd400545d58d5a)) (q (w 0x140c2c48a63140a 0x248e637852309ca 0x2b44becccb0cad 0xb42ea89db0142) (w 0x2c3c35886711246 0x17562d686ad146a 0x225c45a8e771271 0x38fc0e84671910a))) (q (q (w 0x19c442e82bf058a 0x19a432b86a5054a 0x18042c48a5914c6 0x28d42ea88c7154a) (w 0x69c63786b10d5a 0x1b1c48545d58b5a 0x67446b8d3314d6 0x2cf441446718d5a)) (q (w 0x203c3cc81cf0e0e 0x21fc0b08a771466 0x21dc439887d1082 0x15942ea867110be) (w 0x17560ce86b10d5a 0x34cc53586c31215 0x674356856511ba 0x149c23786a48ce3)))) (q (q (q (w 0x2a9452c83ef0cd2 0x19c4442446f8d5a 0x1ac42d68c6f08de 0x11be2ea8009000a) (w 0x20f22eac0811011 0x208c0858669839e 0x235c20d8a770ed2 0x234444b88b510aa)) (q (w 0x69c356856510e2 0x11be358846f110a 0x2c33a8a010685 0x19c65ae8bc50a46) (w 0x217433a898907dd 0x40c73285230a4e 0x106c3cc87690e0e 0x225c45a8d3314d6))) (q (q (w 0x1594338800511a2 0x11bc0d38c6f0d5a 0x2022237c6b1110a 0x29aa338c1b7035a) (w 0x225c45a8d330f92 0x11fc356856511a2 0x140c29083c70b6a 0x292233ac46f18ce)) (q (w 0x19d443b884102c2 0x11fc2818521078e 0x159423785b518ce 0x2052237c6b10d5a) (w 0x674486890f0102 0x154233ac19d1d66 0x208a3e4c19d02da 0x21060d381cd1526)))))) (q (q (q (q (q (w 0x11a4485c0811045 0x21042da847f0962 0x5b42a9879512ce 0x225c45a88d70836) (w 0x1e443e4484191a2 0x40c261892391e2 0x101c60288b50a42 0x16d451a81a70b02)) (q (w 0x21042bf856505be 0x11bc2bf86ad0aca 0x11be3588885033a 0x1db43c78ad118b9) (w 0x20c2420c19d0836 0x2c4a0d8ce670362 0x208c20d8081165e 0x23044688897116a))) (q (q (w 0x67423786ad0aca 0x29260dd88b89273 0x11fc2c182c50fe9 0x37442d4850310ba) (w 0x40c38387a10a46 0x29f43b487990f1e 0x225c45a841b0376 0x24e464d88c111a2)) (q (w 0x67423786ad0aca 0x6744208a748b07 0x22d446b848b0376 0x326c46088d1112e) (w 0x160c23786ad0aca 0x287a237c6b1110a 0x1a145394583833a 0x6740f687228ed3)))) (q (q (q (w 0x1e3e22887f48e47 0x33fa3fac601166d 0x297c53e484186ca 0x22ba49cc19d0376) (w 0x36aa50fc8890916 0x6b442444b7896e 0xb141504a5f8376 0x29de1a986d294eb)) (q (w 0xeea549c16d0705 0x6743fc4ad1972a 0x2c3e36188dc8ff3 0x2152556c19d1559) (w 0x28cc4684b13835a 0x2032519c89710aa 0x39ea597c81903da 0x6747344b3783be))) (q (q (w 0x29e62618a78967b 0x17825bbc48b1199 0x2dda5d1c3eb0406 0x674236846b0836) (w 0x2efe127800a96ef 0x2a2a5e1c50314b1 0x7b44364bc5836e 0x38a44604bd5918a)) (q (w 0x2f76284873297b7 0x2a325f0c081101d 0x122c2c78ae70206 0x6743ff458f833a) (w 0xf460ce83d08fff 0x2882546c1bb10cd 0x18043294a21833a 0x29645e18c8e97e7))))) (q (q (q (q (w 0x1e46cc4c3788de 0xeec0d1832d054a 0x6743a787070e6e 0x3184094800a989f) (w 0x6740cf4c518686 0x68e0ce81a2833f 0x169a28bc19d0a2d 0x6740d045a7833a)) (q (w 0x6960ce81a48343 0x154a0e1c19d0385 0x6742a84553833a 0x153e0ce854e8aa3) (w 0x146a2d4c19d0b51 0x67428e451b833a 0x14660ce85188a3b 0x25222aac19d0aa9))) (q (q (w 0x6742344949833a 0x11ae0ce846a88d3 0x11b2233c19d08cd 0x674487446d833a) (w 0x26d60ce89b4921f 0x1c4a47bc19d11ed 0x67451c4713833a 0x24de0ce89369473)) (q (w 0x1af248cc19d1231 0x6743fe46bd833a 0x24260ce89088ffb 0x2b22400c19d1001) (w 0x6745704ac9833a 0x29360ce8a4c95c3 0x2b7a3e7c19d0f9d 0x6745a64adf833a)))) (q (q (q (w 0x24560ce8914969b 0x24725c4c19d1711 0x674596491d833a 0x25960ce8964965b) (w 0x317a489c19d1225 0x67469a4c55833a 0x1cf60ce873c98bf 0x350a4b6c19d12d9)) (q (w 0x6744f54c65833a 0x319e0ce8dcc93d7 0x38125fec19d17f9 0x6744c14c75833a) (w 0x32360ce8e2a9307 0x257a3fbc19d0fed 0x6746ac495f833a 0x28fe0ce8a3e9993))) (q (q (w 0x152a5c9c19d1725 0x67471a454b833a 0x289e0ce8a2699df 0x36a267ac19d1b8d) (w 0x6745b74d09833a 0x33960ce8ce496df 0x358a688c19d1cad 0x6747484d35833a)) (q (w 0x33460ce8cd09a83 0x3a326a1c19d1ce5 0x6746534d59833a 0x16ae0ce85aa994f) (w 0x386a488c19d1221 0x6740274d63833a 0x35ee0ce8df6809f 0x24824d4c19d1351))))))) (q (q (q (q (q (q (w 0x6747074921833a 0x19060ce86409afb 0x2432494c19d1251 0x6746fe490d833a) (w 0x161e0ce85869b53 0x24220ccc19d0331 0x1c1c0cf419d9c4e 0x154c08187991b57)) (q (w 0x36d62098b3913ea 0x217261bc9fb186d 0x1e40418dc7853e 0x372e3c4851a8107) (w 0x11ec689c02f1a25 0x379e11d89329b9b 0x43443883651079 0x2a142ea4df78232))) (q (q (w 0x14743c587070346 0x7440a3850f0986 0x22c50e4147834e 0x23c40cf8a81010e) (w 0x1e2c38387370346 0xc5c28784c30a3a 0x51c0e5836b05fe 0x69c1e7834510e2)) (q (w 0x68c4788be0828f 0x14e400a84148bab 0x17446108467099e 0x1ec44b3851d0a36) (w 0x175438087030f0a 0x51c1b286b1107a 0x1a9450a84f11bee 0xf3c34186a10bc6)))) (q (q (q (w 0x12ec23f85b1034e 0x229c44b8a9f1196 0xf044f688c70b5e 0x22d20a3c8db1916) (w 0x51e46d81470d5e 0x1e465b81e71bc5 0x259c48d8c210ba2 0x115a2eac3cf08fe)) (q (w 0x115e35086530d06 0x304a1dac5c50769 0x37f61d58a5b000a 0x11b42e8807917b1) (w 0x39dc4b3891b10ba 0x29ac4b687950466 0x2214699841b0736 0x225c1e788d110aa))) (q (q (w 0x2a942f188cb1bfa 0x160435686b108ae 0x22d40a3856511b6 0x1ab451a4457914e) (w 0x51c46d84570bfe 0x1b8403c8e5288af 0xe14209873f08f2 0x39dc4d5816312da)) (q (w 0x61435686b1110a 0x51c46d846f0aca 0x115c2da81a7116a 0x17fc1ee82288e7f) (w 0x8a62c081cd0396 0x25b65078a090a41 0x69c2b281611b69 0x16d4393822910aa))))) (q (q (q (q (w 0x115c45a88db08de 0x4845b24bd9828e 0x326404d81d10016 0x1cfc42e8bd908f2) (w 0x16d4393822910aa 0x51c22b88db08de 0x28cc2ea87948453 0x232c2f186510d5a)) (q (w 0x1a0c54f88a70d42 0xb7c2c088c7112e 0x22d411484b50952 0x8a60a3856511b6) (w 0x79222bc97f0a39 0x315c60e822704ee 0x1a843548685096a 0x236c11489fb0bfe))) (q (q (w 0x1e1c28e4147828e 0x82a114c5d5079e 0x27ec2d745d5804e 0x32cc05082a08e7f) (w 0x8a446547878416 0x8a643188a7112e 0x1e5614d8bb5053d 0x164e20d8593113d)) (q (w 0x231e0cf88f11a89 0x1626645878f0b11 0x68a5b2c07f1025 0x9ac5774bb58102) (w 0x68a5ecc6490c8e 0x940144c1d80fe 0x3516750846a8053 0x29cc71183191a05)))) (q (q (q (w 0x3816031818a9b6b 0x14fe29f85430eb9 0x31e2707c31906d5 0x1fb62fa86b50fda) (w 0xa9470dcc7b10b9 0xee46a783b7068a 0x389e65786a49c3f 0xfa468e4e2986be)) (q (w 0x23a40d04d1d840a 0x11ea5f4c15f17d2 0xbbc6934e2b8126 0x26de09489b685df) (w 0x1f2c2d484470c8d 0x11aa693c4910f42 0x15a42d44e35811a 0x2c41694e3b8902))) (q (q (w 0x39364ce846a9c93 0x682602cc050c11 0x41436c4e4f82be 0x395e1138dd89ca7) (w 0x32be1af8caf1b05 0x396e0028009025d 0x399637e87a10fd5 0x399e27a80d10ea5)) (q (w 0x1d4a144c2130511 0x2f7a27fc4ff018a 0x32402380190426 0x68c0d0828d0516) (w 0x2f7e18387070e4a 0x28ba734c4e31475 0x322213bca8904ee 0x8745774a898c62)))))) (q (q (q (q (q (w 0x35ae1448d6a9ce3 0xee2739c72b05d1 0x2f7e3a783bb17be 0x4140a080c5033d) (w 0x1d3c3928e20818b 0x101c53d83409c43 0x39e61b285270d52 0x1af273dc1590349)) (q (w 0x6dc40f4e858e0e 0x6b474588509d1b 0x3a3674681bb117a 0x352a66ec00919b9) (w 0x6cc41c4e918e6e 0x8ec5264e8d9d1a 0x1c0436e8d4a9d37 0x239e15788e69d3f))) (q (q (w 0x37ea750c1ff1261 0x26c0054eaf8122 0xa5c4e24eb19be6 0x11e403b80609d67) (w 0xcf40ff8e9480ef 0x261c57e4eb78682 0x8042f049879842 0x3b0601789c495fb)) (q (w 0x39a763c4a904ed 0x2882080c4e70202 0x1e242c64ec9899a 0x3b4e26685549d97) (w 0x155276ac5bb119d 0x16ec54e47918f22 0x2d0e48d8b42953b 0x221270cce190c59)))) (q (q (q (w 0x2c644f64ed78d6a 0x2c3c61781470cb6 0xd141da4ed99936 0x25840d386b50d4a) (w 0xa9464d8b0f185e 0x14245578437173e 0x1e643a7844b078a 0x12a452d84130a9e)) (q (w 0x13342b2865b1636 0x17fc4fd88b5028e 0x27b458788a71db2 0x195a1dacc2f1936) (w 0x112c21b83b50c3a 0x17fc4fd8a5b155e 0x12a44f68b1b1db2 0x2c3c61781470cb6))) (q (q (w 0x112c21943b59936 0x187669988848867 0x14743c187fb0aa2 0xa4471488710232) (w 0x31f413681e504aa 0x298c3c78bf30d6a 0x196c2d78b1b0aca 0x30bc0a388b5099a)) (q (w 0x20f212acc9b161e 0x147409c8871167e 0x1b8c3c281870f66 0x26543cc87930df6) (w 0x26ac42a8d331712 0x30bc0a388b5099a 0x3b5c09ccc9b161e 0x10cc12a83c50a12))))) (q (q (q (q (w 0xf3c2b285b5034e 0x225c32d8b1b1196 0x229c2d78c6f076a 0x326c5878c2f028e) (w 0x22145fb8138830f 0x14743c187d50d6a 0x22d426681a70232 0x326c5878c2f028e)) (q (w 0x31f4129894e84ab 0x298c3c7844b0626 0x142434f83c50d16 0x1ad458c88850272) (w 0x31bc0c3825510e2 0xf3c2b285b5034e 0x196c2d78b1b1196 0x2c3c6178c9b028e))) (q (q (w 0x61e45383b5112e 0x16bc0c38b1d13f5 0x30bc64d81470cb6 0x2c742c04187961e) (w 0x51c32d85af030e 0x61e5878c2f1936 0x22d42668a9d11a1 0x28d42f185ff13f6)) (q (w 0x15941da8897114e 0x196c2d78b1b1196 0x2c3c6178c9b028e 0x196c58c4187830e) (w 0x326c587814704ab 0x37dc354426d985e 0x30843b887850a3a 0x229c58788cb079e)))) (q (q (q (w 0x1e423f83b5112e 0xafc146885c8867 0x7943188655054a 0xf1c2ef81e70442) (w 0x1f64392896708d6 0x29bc2dc865f0fb6 0x29cc33c86870d52 0x225c58781470866)) (q (w 0xb7c25a847f076a 0x1e464d8c2f030e 0x1ddc38381a08867 0x133435988b48df7) (w 0x2c3c61781470866 0x143a219c8a71936 0x2c341a1869f01ae 0x46443883411d86))) (q (q (w 0x2c3c0a3865b0b5a 0x40c64d8c2f05be 0x53c09d883c81af 0x1604284850b0272) (w 0x40c06b85b10aca 0x261c35a851d110a 0x79c35988b5099a 0x1dc43c287b10ba2)) (q (w 0x232c05583cf1842 0x10cc2f185f50c02 0x229c587814700f2 0x12d423f83b5112e) (w 0x326c617818705be 0x1dbc3fd87c88157 0xd7c1b3822881af 0x307c42e8cc503ca)))))))))) (q (q (q (q (q (q (w 0x178c32880d71842 0x2c6450a86a5110a 0x2ac25d847f0d6a 0x232c16f85090aca) (w 0xed444b865b1636 0x12d44fd88b5099a 0x30bc0a388a7030e 0x198a06bcc9b161e)) (q (w 0x1cdc3ea8d2b158a 0xb8428e878b0f06 0x2c3c61781470232 0x33140f241399936) (w 0x1a943438cb50277 0x8a63fa86b51c46 0x163409e82ab014d 0x1dc437587850a3a))) (q (q (w 0x217460f846b0eee 0xd7c1b2883d0276 0x4e443887f50452 0x11fc1da88970cb6) (w 0x61c25d882305be 0x35c2d881a70156 0x22d426686b5110a 0x30bc0a388a70d66)) (q (w 0x2612053cc9b161e 0x21743ed82a5183e 0x88409d865f0caa 0x1a1c2dc861b03ce) (w 0x29bc71185df0cf2 0xf3c46585f514e6 0x22d426680a7078e 0x2c3c0a380ab0d66)))) (q (q (q (w 0x12ec1da8897114e 0x30bc0c382df096a 0x2e1446540a79936 0x2c3c61783c7079e) (w 0x2ae1da8897114e 0x16c441e81a70b31 0x178c438826d06ca 0x229c2dd85cd1bd6)) (q (w 0x1ec43bb870711a2 0x171c055846b0ee2 0x2c3c0a3865b014e 0x30bc25d8c1f112e) (w 0x61c23f83b51936 0xd0c3d1812e81af 0x79c438823506ca 0x19842e982d505c2))) (q (q (w 0x1dbc3b887d50f62 0x23442dd80ab095e 0x1a8428286791632 0x217435b888505be) (w 0x171c56088cb01ae 0x12d40a3865b014e 0x2c3c1da8c9b030e 0x2f945d24139985e)) (q (w 0x11ac03c81e5057e 0x225c35b8c450272 0x35c42e80ab08fe 0x29c2e38ac11196) (w 0xed425a81470cb6 0xb7c58786a10d0e 0x35e64d8c2f030e 0x22d42668aa918b9))))) (q (q (q (q (w 0x229c350867901ae 0x16ec055847f112e 0x196c2e38ac11196 0x23441da8187096a) (w 0x2c3c6178147014e 0x20423540d79936 0x178c2e687b50eea 0x11fc44b80d70273)) (q (w 0x16ec05584bb1046 0x196c2e38ac11196 0x23441da8187096a 0x2c3c6178147014e) (w 0x4e435440d79936 0x2b0446585bb01ae 0x11fc1da88970156 0x61c25d8823096a))) (q (q (w 0x30bc0a3865b0b8e 0x29c4688c9b161e 0x28045df86b8814f 0x307c42e82a10106) (w 0x208c0a3865b00f2 0x136425488970976 0x1414350865109ba 0x2c3c0538c9b05be)) (q (w 0x7a41204083985e 0x994067830507a6 0x17342e78a2d008e 0x33cc309865f0cca) (w 0x1efc3ea87b10aaa 0x16ec3b787710ff6 0x20c23440ab8836 0x11fc307841b0156)))) (q (q (q (w 0x22d426188cb112e 0x141435085e309b2 0x51c32d8b1d14b2 0x326c61782df0952) (w 0x242a041cb0f014e 0x30bc25488970976 0xb9420a40ab9936 0x104c63e8233070e)) (q (w 0x1fec1e583d30aaa 0x5b437f899f12de 0x1ad444280ab1282 0x22d4525808311a2) (w 0x296426184d90a0a 0x51c32d8b1d1196 0x208c23f8b0f014e 0x13c425488970976))) (q (q (w 0x69c64d8c2f05be 0x2047268bb48107 0x148c2908103078e 0x196c0d380831b6a) (w 0x11fc58780a7028e 0x12a444b84bb1046 0x2f0a041cc9b185e 0xb7c04185b11636)) (q (w 0x196c0538b1d0952 0x30bc5878c9b028e 0x30dc393800a8107 0x196c58e85af1636) (w 0x2c3c64d8c2f028e 0x1a5c055c083014e 0x2c6430089b706be 0x2c6c61b896d0812)))))) (q (w 0x140c291814503a2 0x16bc28486a50b6a 0x29c58e8083173e 0x30bc58781470cb6) (w 0xd79936 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599327758),(1,220453289410566),(17,109412682498185),(20,14429577351),(26,6752269527285920612497),(37,12175256455500821782571),(39,74961887142613322904313953),(53,72845455256526777952116878),(56,39881586462530488251073778030933573770),(59,40047192331988312521137636160897663115),(65,1712257),(71,1085496716705276043),(82,109412029908202684592807978),(83,1753217),(85,9799024769),(92,435805674616520401644369838214),(98,86448526675474819022266387),(106,544757697290793403921059741836),(107,14295687297),(112,1085481319381712967),(126,465519862336850895076083253388),(127,1085481322938507406),(128,329429556983314167756427346892381201023123),(142,118477903405421912725274630),(152,117659959230615),(153,12618009843415447429145),(157,8892389088408227872910),(163,136905372737650),(164,34759827421229969580310534),(166,1085468127255675049),(174,224852074258438),(183,27202970889757340920266758),(188,8486466158036507517062),(190,119857237680263),(191,68010231737543660301041803),(192,123709286916303),(201,1085487920612253835),(204,9150620989088540393569),(206,576510782230208526),(207,157232310468630),(208,157232310468622),(209,157232310435854),(210,157231907782670),(212,10470228001),(213,1288149350665551919),(216,123155504037921),(225,12987016787981636935697),(233,4543695556892443121413238981492870),(236,911232676960712175905661231149),(238,222104838832168),(244,31131758528153741401669642),(266,891425031574052344718489616454),(273,614091105900292572028834799814),(288,17531121683048928624328710),(298,136904768725107),(302,1053944579064422543),(315,1121528813870252205),(316,544750745893543643508466991252),(317,1085496168627544240),(324,11142090152090762821673),(349,33851841631294956146851856),(359,131953275027600),(360,31435871654542306642878486),(363,17833685210871661313736710),(367,132506252378321),(375,968375087236817043),(388,11585037213481465954351),(415,96218677297201),(423,13872496542762679066649),(429,2434168958625181997713866424156184),(432,1085484072322023622),(436,136901614207129),(438,136351858450599),(439,136351858475160),(440,11806492698715896414225),(464,2250764014361208225820),(468,1080965627274166416),(469,4746653366473757432139193024839814),(478,220457719136328),(484,26297235985448724523532298),(488,66524144861216),(490,599232500034115663481835536518),(492,12027736552154121953286),(497,1089998118048161993),(516,109413823348873),(518,118211393020039),(519,1049431081818857606),(522,27506161805062804009533446),(526,127007620407462),(529,32039965665507386935296006),(555,1292580927314640918),(556,995390085313699978),(563,1504246261309063238),(564,1504246261309063182),(565,1504246261309030414),(566,1504245711217672206),(567,1094496220117393614),(579,279801955150999487070983520271),(589,33853022367048455967801360),(592,116562259992721),(594,1121528814205788361),(600,123709286916241),(603,123708548259985),(604,132505379938449),(606,1008923428546789520),(610,599232500292500697545736077446),(639,28110329535413350150782982),(651,1540279456911474758),(652,1540279456911474710),(653,1540279456911376406),(654,1540278906820018198),(658,118210788769875),(671,1837521980254421017),(675,36271058496239748084465688),(677,4722803382067117948953),(679,1558296054712647754),(680,1558296054712647706),(681,1558296054712582170),(682,1558295504352788506),(683,9187568551774012547272),(685,133055739748507),(695,1837521980522823709),(699,1360149213027287054),(701,66196547657538609962229900),(702,121510733349021),(704,123709890822301),(705,576514084792107040),(706,123160135155868),(707,1585329197751664657),(708,8892344073305158189212),(709,316941969902793790644325449754),(710,12618090910408166268998),(711,532348372626200356380043640846),(712,38689205310393581574504470),(713,6774904233079173723743311811403790),(714,12765628834750780792858),(715,11437526324480443850790),(716,10551929466763308433433),(717,15090724729618744590346),(718,7600743172038122463310),(722,98967926169768),(723,12987084341976316444704),(724,12987084341976316379168),(725,871584748658467005222938746912),(734,8195009592078595304595239553302568),(738,12483526717),(746,1035927981128999055),(757,108203104088588605979025455),(758,13208413748962376736809),(760,576504186167099414),(774,9150666051479267508390),(782,119859250954267),(785,70729798237272470224715911),(797,8855495627750747005067),(800,38690090848694061414940704),(807,9187573055373639852232),(820,123705863839768),(821,134702658117778),(823,134704335896755),(824,10470162465),(826,539804123670973337397513945110),(831,1085468127255666827),(832,112443752355270242096021554),(838,968390482010407111),(840,75264561576121164908560528),(842,1414162721406165018),(861,8043717278673002873019),(862,3539072),(869,213856219643910),(870,8486466158039661658246),(871,216055242899462),(872,218254266155014),(873,213308745809960),(874,34456525915544702910005266),(875,222652312666118),(876,224851335921670),(877,224853617901608),(878,3449143),(879,38689795660247137419395104),(880,3514655),(881,3547451),(882,3383424),(883,1040449725315235974),(884,11806461204854586212377),(888,515044717463179285298995609736),(890,3514649),(891,3547417),(892,932341891634348167),(893,184170345349134),(894,3383583),(898,1117015865104793657),(899,3547423),(900,216057524879400),(901,32038452888361113923944458),(902,220455571390504),(903,216059672625224),(904,7504788693721075031186426613301288),(905,3579082729847909646368),(906,3186983),(909,3186987),(912,3383599),(913,4722830383870988599310),(914,3547439),(915,118211460325511),(916,3186995),(919,8302021239699354034383),(920,4722776353871411855374),(921,1121530463741853896),(923,3547447),(924,8634085096041432768608),(925,38884381549102805915778324874065657998),(926,576493741612089370),(927,123709756670152),(928,13208332681418425950255),(929,932341341543014539),(930,8929264587446643253417),(933,3481963),(934,2892097),(935,3547457),(936,3187015),(937,3099395317538511470598),(938,3252597),(939,218258695880776),(940,3318087),(941,222656742391880),(942,224306009833544),(943,3318091),(945,1288077325875019802),(948,1121529914053157045),(950,3383631),(953,886437913989574825051809439842),(954,3514703),(956,9150639005139001606187),(960,3383639),(962,3449175),(963,569514684466392652439331405958),(964,3514711),(966,9187564032779745624237),(967,132505983885488),(968,1292583126337929242),(970,8597218666330316988586),(971,3514715),(975,64685206127272410331078795),(978,34155991763780352463994912),(979,38688983926947801589170246),(981,100949254004974105169363023),(982,222654258888719),(984,3449191),(985,11585073225236054728730),(988,14462751814677760114728),(991,3416427),(992,103915594293390),(998,96218677321870),(999,70370891874326),(1002,3416435),(1003,3449203),(1007,74962293200719307437859016),(1011,74962293200719307437867208),(1013,12987084341976047943712),(1014,1121528813870080169),(1017,11806492700365767835677),(1018,136905372393641),(1019,576493741612023834),(1020,70372771102752),(1021,3416411),(1022,3408000),(1023,3440768),(1024,3473536),(1025,38689869442725882091987023),(1026,75264524655623515695136942),(1029,131953073455153),(1056,1121514516997619865),(1067,819750799357165583),(1068,101167351906355),(1069,8966153565948933161160),(1073,117659959230487),(1082,9150593984536695742522),(1088,11806492734449621663761),(1123,10552375365460568571926),(1135,1094495120404390089),(1136,100949475365906288218857546),(1137,113813011112078),(1138,1612398074985767010),(1139,1360149213027319825),(1140,2629919),(1141,9150621011627119288416),(1142,9150621011629736509529),(1143,8892344067255361183910),(1144,1288079525166710806),(1145,1058459725644046478),(1146,932357836364963985),(1147,4722618710839204691982),(1148,3449209),(1149,3088705),(1150,1008908577555570715),(1151,193520556769360),(1152,13872496542763753201752),(1153,1035947773545725979),(1154,38689205292379183065022486),(1155,12987052816778052313120),(1156,3506304),(1157,9664323599),(1158,576510784042172438),(1159,70370891841550),(1160,576527279736946744),(1161,576514084792041504),(1162,576514084523606048),(1163,3099395317540793450536),(1164,576527280542253112),(1165,3481959),(1166,4722884455657577693222),(1167,1040449725315760270),(1168,74962256289190918019350625),(1169,3394610782212584636438),(1170,9150666051479267770566),(1171,1058459725174284427),(1172,4722911480553876881456),(1173,1053962173196869770),(1174,7464226349789387355817909219360840),(1175,4021867631414115401768),(1176,1058448728514674830),(1177,11142297321521979711530),(1178,1441214006924009504),(1179,576491542320398358),(1180,38689205310399632110075963),(1181,1080949679992578107),(1182,69520134529876093897367686),(1183,101167351095319),(1184,1288079525166710798),(1185,11142315338119512449038),(1186,15033565217),(1187,911162559004888571988586995760),(1188,124523824041332732282142752),(1189,8043712770668483002454),(1190,1013423728900579470),(1192,1396182408629731366),(1193,70730204160229230425260170),(1194,118211594559689),(1195,1288082823433101326),(1196,29017319088589939268976656),(1197,191870416814152),(1198,1044962122311065775),(1199,576493740806553617),(1200,132506252337312),(1201,3514721),(1202,3579082725449796026397),(1203,3481935),(1204,132506252288160),(1205,2892123),(1206,72846082662028306116313286),(1207,3416379),(1208,2580767),(1209,102814874558598),(1210,1013431426891784399),(1211,74962330121229603585056975),(1212,3481903),(1213,1396217593001721878),(1214,72846414644858892733243558),(1215,2810143),(1216,2547999),(1217,4722830383871055749134),(1220,1040432131183337622),(1221,9150593984536427307062),(1222,1121496924475826326),(1223,213310893555784),(1224,120410953146515),(1225,27808651550416138681237526),(1227,136904835915888),(1228,136904834941030),(1229,123709084794958),(1230,2744607),(1232,7932928698149116207240),(1233,7674777888649368436870),(1234,1044962120432017583),(1235,1040432130981970062),(1236,846824135369716858559388114966),(1238,13208413754460270542886),(1239,1008926173768187931),(1240,842269899086766219),(1241,932347939015483531),(1242,1771099121151471960078),(1243,118211795673235),(1244,74962293200719305290121384),(1245,1035930179346415643),(1246,842274297670213779),(1247,3481969),(1248,1080987070167130256),(1249,1040445877024571527),(1250,8634058125027579117706),(1251,968388282986643591),(1252,15101173920),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1255,113643749955256794804297784),(1256,1058466322848465038),(1257,11142315338119445266446),(1258,1630414672786972770),(1259,828762947891413043),(1260,936862532081139847),(1261,8633913992245169733770),(1262,136349642858551),(1263,132505379938511),(1264,11585073224686030372890),(1265,11806492734450561318944),(1266,1103514963975757970),(1267,1085481323139809415),(1268,13355960682153647882282),(1269,4722848401019082522671),(1270,132506252443855),(1271,96218408665137),(1272,131951059410991),(1273,118211393167510),(1274,8302003220902328230038),(1275,936862535235461255),(1276,114363102093451),(1277,123709890977992),(1278,936862535503896711),(1279,1085485721589465289),(1281,1080963428250878096),(1282,9150670557827942711496),(1283,16106528815),(1284,121510196502728),(1285,136905439903956),(1286,1914089222441615402),(1287,1085491219147604166),(1288,932353984919879819),(1289,3209985700644520198170),(1290,16712106153),(1291,1080957378722119729),(1292,1288077324331466777),(1293,828762948898070675),(1294,34456525915544701768908806),(1295,8855419053355559501905),(1296,576511335945879578),(1297,4722848418613416312911),(1298,1292566082363932698),(1299,2066283061724913541134),(1300,1080987619922919581),(1301,130307833176236),(1303,1121528813870252208),(1304,931027632500442595834974175257),(1305,12766200854579981811803),(1306,1085496168627806416),(1307,8523206506205483950226),(1308,1288061931168702486),(1309,1040449725517127830),(1310,8486488679886492393677),(1311,576504185160384529),(1312,34759975017706602023297038),(1313,911193692718559914615343013959),(1314,1085494518957400233),(1315,1121528812594897041),(1316,128657893703713),(1318,576493191252230170),(1319,16107184249),(1320,114363102478471),(1321,932356186828890247),(1322,1085491219147604103),(1323,1950088878576943126),(1324,1035946125889749192),(1325,8486466158589753508040),(1326,8486331036855090659496),(1327,15033663521),(1328,1950089428668399638),(1329,15906644173),(1330,4317051569790144544820),(1331,13208413754460270772294),(1332,9187523510829667696793),(1333,12766200861180407021594),(1334,1121523315976364201),(1335,8560329705974331457736),(1336,1040455772629491847),(1337,136905574195431),(1338,1085463728604979342),(1339,1747463179698798632),(1340,118207566995527),(1341,1080992019110232231),(1342,1558296054712582203),(1343,1085497266327126161),(1344,1396163716999209010),(1345,4462635249165255837419295248351370),(1346,10551947485560401297437),(1347,127008023134415),(1348,9187564045425672847533),(1349,1288072926284955665),(1350,123157516566561),(1351,101167352135815),(1352,118211795427475),(1353,1414180314800414770),(1354,8634058125577939419334),(1355,1085496168627699916),(1356,1842020077893926918),(1357,224855966539786),(1359,1121529914053157077),(1360,1013430326641533073),(1361,36574175471422334782791712),(1362,9187564044875917402320),(1363,9150666047630171045977),(1365,56831271429371022594851252093598687308),(1366,70372771168288),(1368,14430027799),(1369,12322934001327489499150),(1370,792729753094414482),(1371,1666466560019808338),(1372,33853797224871843798024232),(1373,111610229284998),(1374,8486488680436583743688),(1375,30830486416546749686562822),(1376,75264524642109967228846280),(1377,1080961228623446157),(1379,108203104088588605979287631),(1380,827042477460455760500823244872),(1381,25390357139784014084825098),(1382,4132561606655254822952),(1383,1441218407722090521),(1384,96723215973969597569564704),(1385,1089990971021230278),(1386,1085494518957547718),(1387,1085494518957662409),(1388,9187573052624927908041),(1389,132506990485703),(1390,118210789040281),(1391,1504253408134668358),(1392,123624987840968476690931730),(1393,127558852821063),(1394,3431499767861029175324),(1395,12987016787981905813536),(1396,62871706699349633019265160),(1397,14429634631),(1398,1630361895557636173),(1399,36271648864101102147436584),(1400,127008761258150),(1401,7674566190327676338225),(1402,127008022642823),(1403,1855553418979311648),(1404,118207768879242),(1405,1085491220020101280),(1406,1040455772025577647),(1407,1089990971021205705),(1408,1085496168560591049),(1409,14429085719),(1410,1666466566462398514),(1411,1094477526137757862),(1412,13651113095329265180691),(1413,75264524642109965081100456),(1414,8929061901822569136274),(1415,2031745),(1416,1540294300318351379),(1417,1277985),(1418,1121523315976560841),(1419,316941969755201819254737551385),(1420,136905439903965),(1421,1121529364297343197),(1422,136905439977673),(1423,8892389116998885998797),(1424,1121529362350801076),(1425,101716906614956),(1426,824250001340702771),(1427,162179173138438),(1428,136905439715529),(1429,17531343052985563827470346),(1430,576524531696156754),(1431,8486322008206566809616),(1432,842273746773524627),(1433,13208990287230585585702),(1434,136905506611381),(1435,1085496168560328873),(1436,15101173963),(1437,9187568551774012473544),(1438,32342160285471891928596494),(1439,136905573720217),(1440,1044962122311327951),(1441,15680250435441118732358),(1442,136903493353653),(1443,9187564044322335940742),(1444,224857711607857),(1445,127008023118031),(1446,846849518089030855946956030024),(1447,1089990971021189321),(1448,114363102224523),(1449,64383048328715367900954771),(1450,1288077325875019790),(1451,34456489031063754745643026),(1452,8855486620551492485288),(1453,74962293182702160149323976),(1454,133605092679827),(1455,1085496168627699915),(1456,1058460275534569670),(1457,9187564044874642219212),(1458,963849490866233359),(1459,1085495067505270953),(1460,10551947485560669921312),(1461,133606837706953),(1462,17531416866987303042629638),(1463,316949224269467305101740408864),(1464,13824811023),(1465,1040455772629557383),(1466,1044962121035997319),(1467,827016490425324027076103684110),(1468,136904701190297),(1469,100067437764751),(1470,1121530463137489065),(1471,12618090910408166268950),(1472,34760011924705551143452694),(1473,134705007132872),(1475,111611974123661),(1476,12765561280206010277917),(1477,116008611299462),(1478,116009685147786),(1479,118211392749703),(1480,32038674276311596202786826),(1481,53330273763357),(1482,136351656902713),(1483,1819520777226526777),(1484,224854087524358),(1485,213308745850927),(1486,222657211752454),(1487,123709018407069),(1488,11806492700365566509081),(1489,1040455773166362759),(1490,1085463729074946190),(1491,932356186829086859),(1492,8486322025257252274310),(1493,32039412254177976394047494),(1494,1044962122311000233),(1495,1013430876330262673),(1496,8117409665079062012051),(1497,3506273),(1498,1288072926284922897),(1499,1040428282691272873),(1500,544755278406032920444406988938),(1501,1288079523354746894),(1502,1040448076048335047),(1503,842269349062525062),(1504,968388282986668167),(1506,157235464585233),(1507,118209782145162),(1508,113811198722191),(1509,1085481323207401670),(1510,136904768422005),(1511,1103514961828012178),(1512,118210788909194),(1513,16242204891),(1514,8855473083357954695207),(1515,70428415436174596618125454),(1516,500916914189722934589693033385873897816104),(1517,16107962497),(1518,9187559539076595622088),(1519,15975456854976208568334),(1520,837748700830187535),(1521,1040432681274695830),(1523,8523413684433464967302),(1524,38687803159659207563812878),(1525,8892339564757392293904),(1526,8265082711149895884847),(1527,1040455773166624934),(1528,69823804979453883109982342),(1530,8855274904080005603375),(1532,72543814313632103021019278),(1533,1878064824006098994),(1534,576487143736950822),(1535,11437499272096421175334),(1536,127008023109782),(1537,936862535705018507),(1538,8855486620552029077654),(1539,599232499111764944048062873743),(1540,127008760782983),(1541,1085496166949920910),(1542,1121528813870399654),(1543,123708950970525),(1544,123709286899872),(1545,1053963823470960778),(1546,1049465171377447046),(1547,71333560143779537324466315),(1548,1121520016569270456),(1549,13651113095330943262770),(1550,1288055334098878481),(1551,113259361722383),(1552,12322888959833724805134),(1553,1657386792259280913),(1554,130304208887976),(1555,1540279456911474743),(1556,927843788289327131),(1557,1080966175620202523),(1558,1008892084880891931),(1559,1966209),(1560,576949579437753854169768378502),(1561,164378196393990),(1562,56826413423925238221193362),(1563,8486515705333017067720),(1564,130307833077932),(1565,1085496168627437740),(1566,842269348727054478),(1567,8523328107792261324935),(1568,8523413693231168536710),(1569,1094503917571063974),(1570,1053944579802652841),(1571,127008760193063),(1572,995415378779332754),(1573,6862977020473640075402),(1574,1080977169931051089),(1575,1072108970798216934692602773526),(1576,7932924208295196278922),(1577,9150566928848098377817),(1578,827014676003959742973000204302),(1579,1121528813467541680),(1580,833266548525547670),(1581,8265123232005697019962),(1582,12322906976431257542726),(1583,10552519480646496944142),(1584,968374537145409671),(1585,1121530463137620135),(1586,544988887132012576),(1587,4722884455657577725994),(1588,56826413423925238221193367),(1589,8486321992267675230262),(1590,851283146326794409),(1592,123159933321309),(1593,1013429776415981724),(1594,38689205310399632579715104),(1595,1040455770549117063),(1596,127558852501670),(1597,1040432681274704047),(1599,75264561576132708304060583),(1600,23575750664013640577925126),(1601,13577348635934797389872),(1602,13577348635934797389871),(1603,1085496168560730313),(1604,1121528814205984944),(1605,132506252443860),(1606,4722803382066446860314),(1607,599232500292500700848365093064),(1608,13355929156955920621615),(1609,1121523315976298665),(1610,981896331680506002),(1611,9150269686874108518416),(1612,1013423729169260689),(1613,1835137),(1614,73146875099735434166681735),(1615,1117024664621293736),(1616,74962293200719306162569384),(1617,1117015863091470423),(1618,1117015867252736089),(1619,10551929455767185498137),(1620,6752314571529672384654),(1621,8855450586257318068368),(1622,128648968003659),(1623,9187564043223428407462),(1624,1049465171444646094),(1625,96768768655499),(1627,1085491219280551951),(1628,8929075413172348158118),(1629,128104850071694),(1630,13208386729564038815782),(1631,8634058125027780444298),(1632,1121528814071316649),(1633,918845935957803149),(1635,128106460790951),(1636,576491541783298065),(1637,8744810635517526139046),(1638,8892123369431062618246),(1639,13208337187767973437478),(1640,10552519480646496944150),(1641,126457662332999),(1642,8523413690482456576143),(1643,8486470661089399062662),(1644,74962293209700666021634215),(1645,4746653365566915461945481910894726),(1646,96768768565387),(1647,136354877808745),(1648,8855450582408893153424),(1649,16322417233370934451429382),(1650,708172432675303137889025908768),(1651,1121523863249158325),(1652,8265069165717538734161),(1653,936862533691826311),(1654,1121523862846480534),(1655,544997681010171936),(1656,1062225701984066208323351543830),(1657,13355924648408021327914),(1658,62126433886240),(1659,981870491076845706),(1660,7600851288121161212048),(1661,1058442681200779430),(1662,62871780364736984255660168),(1663,968375087236792473),(1664,842273747646120104),(1665,134706416476340),(1666,18438258805648117498970122),(1667,12618090910408166268953),(1668,4722884429816101527578),(1669,13872496542763753201720),(1670,1841985993033531402),(1671,1085463728873414798),(1672,74962256289160680576843832),(1673,109413756493959),(1674,1094477526137757831),(1675,6899911046515666509959),(1676,34155733450810477590773809),(1677,16242204859),(1678,8929264577001349898375),(1679,101167351849095),(1680,136903225057464),(1681,1103498469489172659),(1682,6936818046012461760659),(1683,124524082295749764014538784),(1684,1040432681274720431),(1685,11437499272096421175318),(1686,136901614297260),(1687,1103514964042612871),(1688,828762948898177171),(1689,119857236893723),(1690,708167596529302821601418797088),(1691,8486484121854260568154),(1692,8265123242997524987979),(1693,3948013091778682159121),(1694,8633913996085943459883),(1695,14430126103),(1696,846820508149126327687409426454),(1697,86446239720610822038487062),(1698,12323393359143632035854),(1699,963872585039691799),(1700,1085495067438088337),(1701,1396163716999208998),(1702,6125438744705404038538038238920710),(1703,11806492730052850343968),(1704,1441222253529718809),(1705,968358042658816138),(1706,1121498024188764299),(1707,1008919572671488015),(1708,708171223601909577270332014624),(1709,8523332624588108914823),(1710,747786514375139103323181146126),(1711,126454038577185),(1712,6936696433977169379421),(1713,62266542601580736218923030),(1714,1950125162796302374),(1715,828762947891437703),(1716,6863017558368784269427),(1717,6125540257300004097690147737665578),(1718,10847144907794660253719),(1719,74962256293718159898493070),(1720,1040445877024596103),(1721,1914089222441812010),(1722,932341891634380939),(1723,824255500577259655),(1724,932345739992227975),(1725,576491541783379985),(1726,4722875442959758254112),(1727,213858971246598),(1728,8892389113150192607367),(1729,1121530463808970936),(1730,75264524655624065786445995),(1731,1085497267669303441),(1732,6510051384),(1733,123708950970513),(1734,123705796829329),(1735,14362001441),(1736,1396207697397170198),(1737,9187573055923462873297),(1738,96768768655375),(1739,8486515704233438339277),(1740,792729753094307879),(1741,123709286514833),(1742,213858702778378),(1743,792729752825872427),(1744,123155772473377),(1745,123709823811791),(1746,162181455118376),(1747,1121530463808463001),(1748,1288072927291637782),(1749,238046415110166),(1750,891425031574052344718489354278),(1751,2176950012070290743302),(1752,1675403390463221812),(1753,11142099159290017587238),(1754,1121529364297343187),(1755,1085491220019675281),(1756,1288112512663248928),(1757,75264561576132708304052391),(1758,111829881547431942942285874),(1759,8633913992795529773222),(1760,824242854582894726),(1761,1612380482799722566),(1762,1639371844329496620),(1763,96768432914478),(1764,936862535235256395),(1765,1932092624492609558),(1766,7674777880953391005831),(1767,1010267275345448851108805279782),(1768,10551947481162623344672),(1769,123709018054801),(1770,123708950945937),(1771,234214121812410383),(1772,8929061902373466005673),(1773,123709823328401),(1774,1116992773615460380),(1775,10551929466763845304337),(1776,103916399558813),(1777,96768164479022),(1778,3288653839),(1779,91277847448039477437923375),(1780,11806492698165737947153),(1782,1747427995192492072),(1783,27203745788116975902408719),(1784,1121528813870096557),(1785,932341341542989959),(1786,1103503417291497651),(1788,788225053955334286),(1789,842269349196734606),(1790,579425459774628592790428836040),(1791,594281947880267333963476230187),(1792,824254950418817166),(1793,136905573703833),(1794,66496823744058005491163275),(1795,1085466478122467473),(1796,132503232192657),(1797,62871558931738411075223692),(1798,12618469225971206258775),(1799,1103483625746530456),(1800,1116992772810154000),(1801,792356585258722914493660520480),(1802,134702188167317),(1803,1080983767806246939),(1804,33853944681715447718035462),(1805,1040432681274703918),(1806,708127999707209452966299942922),(1807,96722588789161495926112288),(1808,1072111387911986396603986739214),(1809,136905372786872),(1810,981902378725490711),(1811,1121497474567413926),(1812,136901480063142),(1813,936862535235281035),(1814,119859250946183),(1815,837769592356388891),(1816,66498483964537087903039633),(1817,55617266144289887205113992),(1818,1504246261309030447),(1819,252556090431464459462022324230),(1820,9187433414645045977267),(1821,106390194929469433955590176),(1822,136905506594969),(1823,1121498023584923801),(1824,136903493329049),(1825,15717659162145441464860687),(1826,1117005969499996217),(1827,1085466478122492072),(1828,8855378505021028368525),(1829,111829881506892948957519927),(1831,1288061931168702478),(1832,8855491099955487432747),(1833,1841985993033465862),(1834,927843781712404495),(1835,8929061901823307538601),(1836,837755302261776400),(1837,117657945956491),(1838,9150422813660022513722),(1839,136349643186265),(1840,708163969013839111175342243872),(1841,117657945514073),(1842,10589007612393806233632),(1843,28110587807869520008265734),(1844,8523382168583599734931),(1845,1288149352677900302),(1846,14631256091),(1847,9664061455),(1848,36271648864101102483046444),(1849,14757908699015465558034),(1850,8117553796212875042955),(1851,128655343083563),(1852,75264487744112170787610774),(1853,157240564826126),(1854,981886983817609243),(1855,616567288431679147526644490420),(1856,1035937327380496551),(1857,1040455771018895529),(1858,2351232),(1859,8855401009271242760281),(1860,7896044216647773003834),(1861,123705595469969),(1862,16241279009),(1863,8486484108109022879815),(1864,1950106471165780006),(1865,100949475365900790123339790),(1866,842273747645841542),(1867,74962256293718160435437736),(1868,8486466127797655748697),(1869,4722848400468722704410),(1870,123159664599129),(1871,1292580925569687590),(1872,8670811988390866698375),(1873,15052930516600733884422),(1874,584378731421040985658298343599),(1875,1414163272303001629),(1876,299616854830509825973505589292),(1877,8633913992243559088167),(1878,968376736571383955),(1879,842269349196734603),(1880,7637740269920173834383),(1881,579421832480570821403529765002),(1882,36574175471422334178689049),(1883,6899911046515867697290),(1884,554660008236408864685138469000),(1885,1360149213027319846),(1886,10201538617),(1887,837753100084658209),(1888,70730204160208885702017159),(1889,8929174493463661822102),(1890,569508639874179046496250413171),(1891,9187564043226247192749),(1892,4722884447410435317786),(1893,15827824379233628250182),(1894,56825306493165181198278796),(1895,11544100917),(1896,74054823978158554413744268),(1897,12765664862997775466522),(1898,9150638968851158327395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217403a82c519f9 0xdac16881e31aaa 0x10240e880d710e2 0x1a940818145068a) (w 0xf0c28185090a46 0x178c4658b9f0b6a 0x25b41e38b190c02 0x29c58e8b1b186e)) (q (w 0x30bc58781470cb6 0x1d664d80830b5e 0x35e056836703a1 0x35c0f282bf013d) (w 0x26840e840d7815a 0x2b4352868b063e 0x2b401d80ab01ae 0x16241e28b3908f2))) (q (q (w 0x16d45cf89fb00ea 0x180458d8c370e4e 0x2c7404185af1632 0x326c0a3865b014e) (w 0x2c82055cc2f161e 0xb2c29181e3028a 0x2404d84ed03a2 0x2ce423c80ad0156)) (q (w 0x180403a83c50b12 0x2c6c4fd8b19186e 0x20c2da85af173e 0x51c32d80a7163a) (w 0x1d664d8c2f161e 0xc5450a826f03c9 0xa6c42e40838d4a 0x2ae170887e814f)))) (q (q (q (w 0x35e29c895b0ae5 0x146209cc3670d55 0xf44410413d92fe 0x6cc2cc4147901a) (w 0x8a665886a0830f 0x2a2a11acc8f09cd 0x11a2136c469133a 0x1e444a0426f8df6)) (q (w 0x1b9457b42d182da 0xe1e03f81a086cf 0x217a1dac1a706cd 0xf2e6ae887b1306) (w 0x243a204c07506cd 0x133428e443380ea 0x142e1a28366895f 0x2ab22c4c0790865))) (q (q (w 0x1d437245ad80ea 0x334446388768ba7 0x19561ca85ac8c37 0x244a331c075076d) (w 0x144a9469780ea 0x1f2a34fcb47005e 0x1762355c6490dca 0x2242375ca6f080a)) (q (w 0x43428c46fb855a 0x26fc4a3476f8a76 0x29323b8c80106ce 0x1d43fe478380ea) (w 0x24223ccc7fb0f27 0x1d449b47a380ea 0x37e23e4c2e10f6b 0x6cc50c47d98496))))) (q (q (q (q (w 0x251e3c4851c918f 0x1e8a4a7c0751659 0xab41b349538f12 0x164e2c9846892b7) (w 0x14724b6cbfb0ff9 0x25fe2aa81a508ca 0x20024c2c0750ff1 0x12b432b498792ce)) (q (w 0x267e5068800932b 0x25a44d0c5810b61 0x280637087a29357 0x24d44504a0d833e) (w 0x292e2fc8658945b 0x339a54ec0750b05 0x383c3544aa9862a 0x1d2c4004aaf8d42))) (q (q (w 0xa7c2ea829a958b 0x173c48d88008bab 0x260e03a898295ef 0x11e423d84271779) (w 0x39417d4b0f8942 0x2c8624b85a89633 0x1b524adc6c712b5 0x122c3f546d58606)) (q (w 0x196423885dc965b 0x86c55c45dd8542 0x2e160e589aa9573 0x11ea192c3251b59) (w 0x106c4cf4b7b96f6 0x68c08a815c933f 0x3a140d0415d8342 0x2f9603a86bc9787)))) (q (q (q (w 0x13345f9c41b0aa9 0x2fde432886110d6 0xa341478dff17e9 0x13cc022875297eb) (w 0x32345c48a7d019a 0x1b840d080130f2e 0xfec0af87cf1212 0x272a1fdc9130b06)) (q (w 0xe1402180130472 0x242437087cf0342 0x1d72279c7fd12de 0x9b25c4c52b0a62) (w 0x261c3d5426d8102 0x1d1c3f48a308f57 0x2fee03a89149463 0x58e0b1839b0fed))) (q (q (w 0x2612617c2b90ff1 0x24220dfc1bf0736 0x1ffa637c3cf1b96 0xc2c4e54c7d80ea) (w 0x50410c800f04ce 0x68c0a183bb018a 0xac415a8a76818b 0x16ba10cc3b9076e)) (q (w 0x52c01c430b986e 0x11ec11080a9003e 0x16d435484110bbe 0x22ea00fc5fb07be) (w 0x6b43f940398376 0x10460d6884e8297 0x269a61bc2a506cd 0x3141db4c8f9812)))))) (q (q (q (q (q (w 0x18665628618818b 0x2b162c68e250a35 0x1af264dc34d1105 0x21fa65ac07517be) (w 0x1af2662c8af02da 0x1d430c4a5794ae 0x27ae03a89ea99a3 0x2ff2673c2e11499)) (q (w 0xe5c0ee4cfd80ea 0x37ae74289409abb 0xd241cc8daf0341 0x1fe43838115068e) (w 0x1d435e890f06ce 0xe0c1cb86d29bef 0x37b26fcc19b1b3a 0x37e43e789371afe))) (q (q (w 0x1d435e86e305ae 0x37b6043808b05af 0xeec6fb83990692 0x1d437287470772) (w 0xca41bb83b69bef 0x37e603a8211042e 0x3702574c44915d1 0x2a40a84dc18246)) (q (w 0x23423640a982a6 0x26d603f89b49bff 0x2d5260ec1b71839 0x225a707c11908ae) (w 0x32ca726c8c11566 0xcdc19986a90456 0x19246268ce89d0b 0x178c0d18703137e)))) (q (q (q (w 0x388c15288d718f2 0x26c03c810318f6 0x3b5e048894500ea 0x1aa430483c11c71) (w 0xa6a76dc3331db3 0x3b5c76d8edd9c8e 0xcdc19982ed1d0a 0x53476e4e85849e)) (q (w 0x32ac6914ed785da 0xccc76b86a51bea 0x26c7428337049e 0xe341514cab8122) (w 0x17c603a85f09d0b 0x223c4468dbd110d 0x20c2449c8891126 0x31ba76dc1bb0366))) (q (q (w 0x1ce445b4c6f80ea 0x1f5c4e288928e73 0x171c2f085f10ffe 0xb5476ec0750d6a) (w 0x4ac68f83370206 0x3b6c17b86b7005a 0x3b7e1998e950246 0xcdc76f8e8510b9)) (q (w 0x3b7e74a83331a3e 0x3b862c081cd0b61 0x330a257c3cf095d 0x11540394cc3889e) (w 0x6a407e85b51dc2 0x3b740ef8603034e 0xe3c65c885d1db2 0x1aa435b8e850bc2))))) (q (q (q (q (w 0x40c17682f505aa 0x4ac0918d1f066e 0x3a541998edf005a 0x3b8635a82f70b8e) (w 0x3b740d389a10351 0x17fc35b8e8510ba 0x40c17b82d50d52 0x4ac0918d1f066e)) (q (w 0x3b8474a8333005a 0x93c76b49a19dbe 0x55c25d8ccc9dbb 0x69c0d48a5f0b6e) (w 0x1af438381aa8b6f 0x22b20d5c075058e 0x2132666c8b11836 0x33340b088511836))) (q (q (w 0x212c0b088aa90a3 0x1e4c3e787d510a2 0x6ac2db885180ea 0x1a9433c8df51c2a) (w 0x1ad4002810305aa 0x2174354860103ca 0x3b7417b82ed1c46 0x1adc19b89a10666)) (q (w 0x37d47688d228357 0x1a460dc6a50b6f 0xe3c65c81ab199b 0xbdc354860103ca) (w 0xcdc4d0833305da 0xe9403485b68357 0x16de74388ba80d3 0x229c691cdcb0f45)))) (q (q (q (w 0x26841278ca89b97 0x244e2b589129953 0x32a64d08cab1951 0x2172655c50509d9) (w 0x37d42d84e879952 0x3b4619981a70d4a 0x18c0c480f71c71 0x3b6c52f894502ea)) (q (w 0xccc4d081a71da2 0x233459e88ae9c73 0x22e459e88a89da3 0x1e960468ed10f4a) (w 0x243a126c24d04f9 0x5d460d8063183e 0x2f6c71c8e870206 0x9f619989a10356))) (q (q (w 0x1adc352867910a1 0x40c16a85fd04fa 0xbdc19986a91c72 0x385c2c789ae84fb) (w 0x1e941568ed08b1f 0x31c444b808d0b1e 0x1aa462085e30d6e 0x33322c7c0050b8e)) (q (w 0x79476c858f02ea 0xcdc17682f704fa 0x3a1c19981ab1342 0x225a13ec6b51c72) (w 0x11fc2d7458f9b52 0x1c0c4df88d70c92 0x17c22c7c1030b1e 0x178c2c786fb0206))))))) (q (q (q (q (q (q (w 0x38e40d58e870d52 0xccc13e86a51bea 0x32ac352427d80ea 0x9f61c4827c8b1f) (w 0x297c4a281751c09 0x33a445d46fb834e 0x19244694703989a 0x17442e682850b76)) (q (w 0x1f2c3d888d11196 0xf1c37287ff121e 0x1ffe1c48e388f4b 0x2fbc48f84310b8d) (w 0x2f6e22a8476967b 0x1ffc0818079121d 0x16bc75c4c1b80ea 0x313423f87a4989b))) (q (q (w 0x178c08181270a42 0x1e962c780750d52 0x14340ab81c910a1 0x4bc3528b3b0cf2) (w 0x1408185570f4a 0x1e94737890e8f4b 0x8ac30182310d6e 0x40c17a82d51db2)) (q (w 0x1aa403a87ff1342 0x1ad417b885d0666 0x180e60d81ab1952 0x1fc40f84cd1029) (w 0x243c3c48b650a3a 0x2e223d2c0750f46 0x147469380d10db2 0x235c3c48089135e)))) (q (q (q (w 0x1e8c372890f0f9e 0x1a46ed8dcb114e 0x9343528509054a 0x1842158635078a) (w 0x32e41e387a500ca 0x794097838d071e 0x17ec59e86b70bc2 0x171c60d86030bfa)) (q (w 0xcdc08182f50d6a 0x6ac4d0803f000a 0x1aa403a87ff04fa 0x2174176833305ee) (w 0x393c42a40659952 0x25c45494069910a 0x226c42488a9194e 0x1922068c8791062))) (q (q (w 0x6820d5c075055a 0x291a000c16d0002 0x123c235424d953e 0xbde1fe8e7084fb) (w 0x360a199c33f10b9 0x1aa219fc35f0d0a 0x27f41a0460386ca 0x1e9600281788c6b)) (q (w 0x5e602d89a702f1 0x1ffe0f281f71b7d 0x112623e844908f5 0x214653d892b16b1) (w 0x226e1048e8113ed 0x25c603f8c9716c9 0x24fe3e7893f0e79 0xd024d0c5d714f5))))) (q (q (q (q (w 0x130c28b49f780ca 0x1394094852893fb 0x14cc2d344e587ca 0x2a4e29987ea8a53) (w 0x19624fbc9f70675 0xd8c4fb4b598c02 0x38ac4d14b6583f6 0x306e1568e509347)) (q (w 0x2302626c1fb1135 0xf0c58f4c978376 0x7e251801e963f 0x353a50dc35d1435) (w 0x1b145904ca78d8e 0x2cb63628b2c9643 0x349a027c6c1009d 0x73c6c54ca98d8a))) (q (q (w 0x1b0e36188809973 0x24e2327c3c10c9d 0x39429148818d92 0x24e60d68be881cb) (w 0x268a0bcc05502f1 0x6d42a549a3800a 0x1b7e36386de8a97 0x387a35fc6bf1251)) (q (w 0x144456246c78d8e 0x190636486409253 0xee2364ca4f1a21 0x1a3c0274a4f80ea) (w 0x37606e80e4809f 0x35f2072c00502f1 0x49c73c41798d8a 0x1b2634786c88d8b)))) (q (q (q (w 0x3224517824d1871 0x2b162268436849b 0x2f025f4c2a51b29 0x19b42904c398942) (w 0x333625d88228cdb 0x164c2358e8f1131 0x33a6086882e8b27 0x15542a781591ac1)) (q (w 0x268620389a09a23 0x2bda693ce631229 0x2bde45b88bd0e72 0x353e2888e630fd5) (w 0x21926b0cebf10f1 0x22d26bec82f0216 0x39b45354a339466 0x9e613c818c94d7))) (q (q (w 0x365641483591105 0x81e103821f166d 0x2eb65d6822b176d 0x36fe444816d10e5) (w 0x1aa25f9c16d17e5 0x39f40d04dcb8bae 0x240504df598be 0x31544324e1f800e)) (q (w 0x32b665688b498ab 0x38ae44b88d71c9a 0x235264dcc9b10bd 0x68271cc86d069a) (w 0x2344484e4d9cca 0x39be09080e69ccb 0x145a723c2c31c8d 0x3ac41514e79879e)))))) (q (q (q (q (q (w 0x192424588969cfb 0x2f40e480229d03 0x1d46734023817e 0x7c5c185ae9d0f) (w 0x17d42548b1f14e6 0x2e0e03c846c963f 0x2d62747c48b10fd 0x178c6e14b598586)) (q (w 0x3ac640587f89b87 0x11c75fc2610e15 0x16ca768c3830702 0x74276cc4b713f6) (w 0x254c5bf4edd9082 0x69c6c5867092a7 0x163409f851c96ff 0xd14204413f899a))) (q (q (w 0x2b42770c6a91dbf 0x278c4674ad180ea 0x1d451149e390d6 0x3b2603a8ec89447) (w 0x299a771c0751001 0x53a772c3cf0b76 0x210a0a7c155062e 0x8ec4474ee78736)) (q (w 0x3bae2668bf29dd3 0x1fda776c53b1461 0x261c2c94eef8476 0x3bc60db880c8b27) (w 0x2192779c1b71029 0x6dc5ef4e2f9c5e 0x3bd603a89f1103a 0x7f4583822f0bbd)))) (q (q (q (w 0x2eec5aa883e83fb 0x23346de88c4960f 0x3bde45088d3115e 0x22aa77cc2ad0c8d) (w 0x22cc45688991dca 0x9d405d82ce9dcb 0x15ac03a83fa8177 0x23fc298856e87f7)) (q (w 0x196c58e4efb8b52 0x2e6c6d986d2963b 0x184a6d9c3470692 0x173a77ec43d088a) (w 0x28ba77fc21d0426 0x2512780cc8908a6 0x148a57dc1a715f6 0x16ec43d4f0389b6))) (q (q (w 0x31ac4354f0590fa 0x3c1e299891498d7 0x17ca784c3ff09fd 0x1dd423645f38f7a) (w 0x261e03a89869e17 0x27ea38fc71f0489 0x12a44f84f0d896e 0x34041a14f0f8956)) (q (w 0x8c6118840e9e23 0x201a207c3651acd 0x359e0d981b7170a 0xf94789c431174d) (w 0x1d47834f158dce 0x336666c82a09e0f 0x5ac2b4819b1c39 0x153c28e85a30a62))))) (q (q (q (q (w 0x168e266858d0aaa 0x1552472c5e311c9 0x3a8270ec4cd02da 0x1fc5ef4ea1813a) (w 0x2a6240fc81f1e2f 0xaac78b4a99810a 0x8b417683729e33 0xc41a183410066)) (q (w 0x22ec5538c64845b 0x231c41c4f1b91aa 0xb431a48a39146 0xd146894f1d88ee) (w 0x34763588d1c9e3f 0x69c4a28c0f0ce1 0xf842058a949e43 0x27b2791c609077e))) (q (q (w 0x3c8c25485ff1bfa 0x347411786b70d6a 0x3c9635a84369bfb 0x181c3058a55077e) (w 0x347435b80051bfa 0x3c945e54607845e 0x2f2e00283bf07c2 0x294432b8633086d)) (q (w 0x353c4094dfd800a 0xd9c6bd896317da 0x2172793c47f1212 0x30dc6fe8f271af2) (w 0xd941af86b503ca 0x1adc03a8bcb0c16 0x3474790822f068a 0x1ad479146078c0e)))) (q (q (q (w 0x347411786b70c0e 0x27dc35a88508c0f 0x1aea428c00516ca 0x18141df83e10816) (w 0x112434f43e190a2 0x1ad468f81ff005e 0x3074411440b93ee 0x242437083410206)) (q (w 0x182c1128cbb10ba 0xf842058075197e 0x1adc30380051a3a 0xf8635a86071a3e) (w 0x303a205c1b71045 0x102c1b34605834e 0x181e1a2807513e2 0x37cc15082470751))) (q (q (w 0x181c42e809d03fe 0x3a8468989c48753 0xea435b8005013a 0x204c6c78f188c0f) (w 0x1d430386bd10ba 0x3c7401286348d3f 0x20646de881a8c6b 0x214677981b70d77)) (q (w 0x205235dcf170d75 0x1d442886bb1e32 0x1af4405885d0d3e 0x1d430387fd0faa) (w 0x207a34fc6b71a3a 0x202c42e869f1d1a 0x1ac403a86070d7a 0x181c16a8a8e8c0f)))))))) (q (q (q (q (q (q (q (w 0x20721d4c6b50752 0x2454678460780fe 0x3c9423e469f9212 0x14012802d0892) (w 0x2a4c45b46bb8d6e 0x205a40fc89d1192 0x1af423f89151e32 0x1d41d484a9128a)) (q (w 0xd1442c896c90a3 0x22fc6bd84cd0d26 0x1d440b88a9117a 0x14cc78c88208d27) (w 0x1af435d88510d26 0x1d41d484a9128a 0x204a349c6b70d62 0x1d435e86931e32))) (q (q (w 0x1a4e1d484a9128a 0x1aa41a283651e4d 0x1d425489450d26 0x3c92349c3a907c2) (w 0x294432986bb889a 0x1adc002885d0d26 0xd0a1d4c3a907c2 0x3a844e2802d1d0a)) (q (w 0x141d4809d03fe 0x8bc68043a98d6e 0x22ea1f0c3410686 0x20c2329c8bf1546) (w 0x3c6c45b88bf1d6a 0x12ac76d8ca5122a 0xea403a847f095a 0xd64329469390ba)))) (q (q (q (w 0x3aa2329c8bf1062 0x1a6c469826709fa 0x1a7475a8acf06ce 0x1fa435e874f06b2) (w 0x24542c184430dca 0x22942a588b29027 0x204e35b80751026 0x1904249875b172d)) (q (w 0x20dc2b38cf5190a 0x110c409882f1076 0x1f2c32989150b06 0x3b6c35b80750dca) (w 0xd643204653994a 0x232446288b71066 0x194e76d8ca50ca6 0x232446286e91065))) (q (q (w 0x1ba475a88d68dd3 0x1d6e03a86bd0e9e 0x23644598d071075 0x19ec4ac4813914a) (w 0x321448083cd088a 0x205e2c682ad0d7e 0x20bc4168839106e 0x1e2405188130eb6)) (q (w 0x1b943f487cb0f46 0x1ba41d486530b3e 0x1d435b86bd0e9e 0x11144ac475b88be) (w 0x14b415686bf190a 0x204e41688370a6e 0x204c29d83591459 0x2db42e5866490a3))))) (q (q (q (q (w 0x4fc02081671a9a 0x231c5ef830706aa 0x13341568cf5126a 0x2364459883b11aa) (w 0x1ba43ad8851114a 0x28c1ba800d0646 0x1d3c3d187890dc2 0x1b943e586bd0e4a)) (q (w 0x1d422f87fd0faa 0xea4329859f0d6e 0x172e0d9883a827f 0x20bc41b8813102d) (w 0x3a346af85cb0366 0x194c2cf813f1b1e 0x1b943c487cb0fd2 0xea405180750f46))) (q (q (w 0x1adc358845f10ba 0x69c4b08eda827f 0x7340b088248b97 0x295420985b51da6) (w 0x20b435b882f0752 0x110c2b3849a8ca7 0x163448a8583079a 0x172c3298ca51062)) (q (w 0x20e43d187890f2e 0x117c417882d1066 0x1adc1d480a300ea 0x1b94518449b8c7a) (w 0xaa433e89168b97 0x13f41fe844304ce 0x2ab41b389191222 0x22c4454858318ca)))) (q (q (q (w 0x3b6c65285ca89fb 0x28122c1c49b00ea 0x1452a89e70d76 0x172e1d480970d6e) (w 0x2294459854b117d 0x4fc24d85cb0b06 0x1ac435b80750d26 0x163429585a2827f)) (q (w 0x2ecc37087890f2e 0x229446c88b3117e 0x2f7c0e48af28937 0x14740cd89af032a) (w 0x65645e84cd1da6 0x654299858d11b5 0x1e8c35e87890f2e 0xf1c209849b00ea))) (q (q (w 0x294401984ad08f6 0x1adc1d48097095a 0x14cc78f84fc832b 0x1d40ca88a90376) (w 0xf1c52884130936 0xea404b84ad08f6 0x1ac442e88a70d6e 0x2ba43784195827e)) (q (w 0x6540e78a55170a 0xcc04b8005095a 0xb320cac3a9027e 0x48c06080bb006a) (w 0x112201ac0970066 0x1435a84371a26 0xa941dd83450c6a 0x1d435b86bd0e9e)))))) (q (q (q (q (q (w 0x65401a81a7012e 0x294205dc13f0752 0x10dc52842cd9986 0x2f4166806f0d6a) (w 0x1401a81c90176 0x25c01981950d6e 0xd6a01ac13f0752 0x24d435f86ab060e)) (q (w 0x207c78d82ad19ea 0x1d3c3d189630646 0x23aa05dc0750d7a 0x1d415686ab0376) (w 0x9ac77c40398072 0xe478d80bb19ea 0x1f2c65c803508fe 0x4fc09b81950dca))) (q (q (w 0xd642e83a900ea 0x3b6c65281fd0d3d 0x11fc25684ab193e 0x30fc5ba86b700ea) (w 0x25c102822d0206 0x270c1d4803507d2 0xd61d48097006a 0xd9c1a28d010675)) (q (w 0xa841528dfb1db6 0xd40ff8e0100ea 0x3c4201cc3a9012e 0x7fc70084ab19d6) (w 0xe405dc0971bf6 0xce201cc0350752 0x48c2d28d0106ba 0x38041508dfb0072)))) (q (q (q (w 0x25c01a81ff1be6 0x385435240358752 0xcc0aa81530392 0xd94091833d0752) (w 0x38246fe4039806a 0xbb46dd84ad0d6a 0x34544fb8a5d1a2e 0xd45b283a90d6e)) (q (w 0x3b6c6c681a8826f 0x18c46fe413f834e 0x55625682c7132a 0xb9c06781071b55) (w 0x3bdc1818b9b0e52 0x1f5435e8aad0646 0xd9c15688a10ffa 0xab441b86b500ea))) (q (q (w 0x7940aa86b106ce 0x1d409b834506be 0x21745b286b706ea 0xea401a8039027e) (w 0x4de3588d1a820f 0x142a083cd1d020d 0x2ec4fb82a51db6 0xe408381ff0542)) (q (w 0x1d41d48097006a 0xd462581e4806b 0xe604e81ff000a 0x31c42e2871301a1) (w 0x2ec61785b68177 0x2ee03a88230b8a 0x3f45c38bdb00e5 0x27441d38e2d0176))))) (q (q (q (q (w 0xcec68981d705aa 0xe411382c31c02 0xd44ed8c4b000e 0x7fc15082a5000a) (w 0x62201ccedb013a 0x389a058c0b70162 0x103c01c835f03fe 0x112c528403983fe)) (q (w 0x22d40b68a4c8177 0x3c6435e40d19cee 0x2514068880f020f 0xb5403a86571c12) (w 0x2ee22880ba81a3 0x3484352850d0789 0x48c44d844902a6 0x814013803906ca))) (q (q (w 0x103c010802f03f6 0x2e6c6bf88c68043 0x20dc43f80279742 0xd9c370874f055a) (w 0x3403a87a30d7a 0x25c6e6413f90ba 0x24540e1847f101e 0x21fc41488791d12)) (q (w 0x1e8c4b1802100ea 0x231c41b4155806a 0x35fc50c4195998a 0x33d41cc86d30387) (w 0x20c445d8ba106aa 0x2f7a0fdc00d00ea 0x32a43ae87cf1532 0x1af429585310b6e)))) (q (q (q (w 0x11fc6e641fd8dca 0x2e22116c075122a 0x16dc0fe8ca91732 0x347c11641fd8dca) (w 0x3403a83af03fa 0x8401c885d114e 0x1fe4013883683fb 0x7f435e874f19ea)) (q (w 0x340aa813f03f6 0x1e8c3708021114e 0x1af43a7803910ba 0x4fa013c03500ea) (w 0x844538027068a 0x2dd2013c0350072 0x70c5cd413f8bea 0x3120aac397107a))) (q (q (w 0x3a246a3890f010a 0x1af43a7882910f2 0x2ab41b38155018b 0x84453800d068a) (w 0x21743d186e10dea 0x70e01a80750072 0x21e45d986f50189 0x1d41dd83b702aa)) (q (w 0x217401a88a7001a 0x8b2062c0210072 0x3a246a381a300f2 0xd14010803510f2) (w 0x2c5c41b40c5818a 0x1abc5e941559176 0x2f1c57a41fb96e6 0x353c46041fd800a))))))) (q (q (q (q (q (q (w 0xab432487d112c6 0x229c5ba85e300ea 0x8476d803910ba 0x33140aa422d83fa) (w 0x3b6c11681558b6e 0x8401a88a700ea 0x8b609f81fb03fa 0xb36116847f1385)) (q (w 0x68c672823b1a8d 0xb3403c80970516 0x24d43a386fd0e42 0x8b423f8d5b068a) (w 0x8146218035055a 0x3b6c01c885d07d2 0x8b60fd81fd0042 0x22ec41b854b115d))) (q (q (w 0x229c03a8021045a 0x8b609f81fb03fa 0xb362d780bb1529 0x1c42bf83b50b61) (w 0x27412e82cf1016 0x10dc352847d068a 0x12ac0c0849d0d06 0x8b459a81e5059a)) (q (w 0xfa410280751886 0xd40028b750bfa 0x1c609f81fb03fa 0x178c40586ab1331) (w 0x97671481e4845b 0x17f41028df30496 0x2dcc03885c716ea 0x172403a84ab045a)))) (q (q (q (w 0x8b623f813f16ea 0x1aaa0aac155114d 0x21740aac155055a 0x8b401c80211db6) (w 0x2dd42f1807508fe 0x4fc0fd81fd006a 0x1a0408189d6845b 0x39b434788a3033e)) (q (w 0x111431587c50eaa 0x1f5406286450732 0xc1c370874f0f96 0x1b943fe83670386) (w 0xab467a87a30d7a 0x2dcc2e3860f0b72 0x3b6c01c885d02aa 0xd410280710042))) (q (q (w 0x2dd42f181fb03fa 0x4f2062c075027e 0x20dc0ca84cd021a 0x3142db88d3115e) (w 0xd445380710042 0x31609f81fb03fa 0x4f62848b3f03a1 0xf142da85af173e)) (q (w 0x8b40628b611ae2 0x2dcc2fd80710b8e 0xcf2038c3e916ea 0x1a9433583650246) (w 0x3272062c00706ca 0x7346c6413f800e 0x20f47368a1882ab 0x229c3d186e103f7))))) (q (q (q (q (w 0x303c0d441fd818a 0x103406281fd034e 0xa946bb880a818b 0x69c76c81a883fb) (w 0x12ac2e280750772 0x39fa116c4ab1542 0x1a0c3438367068a 0xf142d88733034e)) (q (w 0x25d424e84a300ea 0x171433883b8859b 0x8b416685af0af2 0x1c406286bd0e9e) (w 0x8b6206803500ea 0x2ab41a2855d0c69 0x171403a85b5034e 0x103401a80c50af2))) (q (q (w 0x27440542cd8b5e 0x8b416684ab03fa 0x365c2ba8b6283fb 0x3140fe8d8113da) (w 0x316038840d006a 0xd040fec02513b1 0x10b45af86011136 0x31401c807114a2)) (q (w 0x3140108edb0386 0x1ab456280d08387 0xd8c44d8b0d0686 0x14003807106be) (w 0x31401c885d006a 0x1e0fe8a510386 0x7f40038c4d0681 0x1034062803900e2)))) (q (q (q (w 0xe673188c0800f 0x3b6c01c89151181 0x1c23f840d0042 0x9a003c0c500ea) (w 0x1e2068007018a 0x1c76d840d0041 0xd747194007818a 0x9e4ef82228043)) (q (w 0x24f201cc0050c45 0xa6a038c0050136 0x3160ff8247057e 0x10ac0338b5100c1) (w 0xd9a033c09313f2 0x78450140d18572 0xab43b88c648387 0x30241018d6e845b))) (q (q (w 0x176c117860c8537 0x11fc2d78702845f 0x10143368ad6859b 0xf1456c8a97078a) (w 0x17d47808a9f14e6 0x2fbc3288b7a859f 0x2e3a19cc3e51682 0xd6e5f78bf10056)) (q (w 0x1aa21aec4490789 0x216a1d4c60116ce 0x29621dac2df096a 0xf941ae43b792aa) (w 0xee64b5854e86bb 0xd7654384db06b9 0xfa65f783e51d65 0x68c0cf807d1afd)))))) (q (q (q (q (q (w 0x1d40db80d0880b 0x103e5d08dae81a3 0x10b62d8896913f5 0x37418989f705f9) (w 0x388c52e86a50412 0xaa41aa836685fb 0x126e03a8d7a86cf 0x59c3e780cd0aa9)) (q (w 0x41a24ec9090f2e 0x1114497410780ea 0x1f3c1bc832a888b 0x12d635e87370216) (w 0x17e40fc82c30bb9 0x142e1488c3a89fb 0x152e01580251261 0x25fa2bfc0750fed))) (q (q (w 0x11aa267c4cf0226 0xc3c4c445838a2a 0x7060e089128b47 0x16de23e805f1389) (w 0x36122e5ce530a7d 0xff455c45dd8bea 0x188e1008b308c03 0x18ae0ff8201009d)) (q (w 0x19641508cc708f5 0x17d423885d88c6b 0x87c2ef4653945e 0x261c62e421f8456) (w 0x2ab41bc89368457 0x2442335c0750f9e 0xbc4723466d80ea 0xe9a349cd2918f6)))) (q (q (q (w 0x132c33246bb9be2 0x1f14365875705ba 0x18fc3168acd0f86 0x11400b82690436) (w 0x32f41478bfd07f2 0x200448d86bd0e4a 0x186422087fd0faa 0x1ab446d42698b76)) (q (w 0x132e35788da85bb 0x201a30cc6b111b5 0x136c1db46ad8556 0x1abe4f685af1916) (w 0x28d2358c4a91695 0x237c4fd46bd880e 0x1ba61008cb28dcb 0x2ed2372c6e508dd))) (q (q (w 0x1a42378c0811a8a 0x2abc651445188a2 0x1fdc1d88bfc8d23 0x33e06786648e27) (w 0x1d562b38569131d 0xe023adc1bb1061 0x1f161708bff0502 0x1f3e406808110c1)) (q (w 0x1f4641080811129 0x22ca360c6c10fd5 0x1474266882f0a76 0x42c41e453b8a36) (w 0x1ede3db8dac8fef 0x1ff603c847b183d 0x11e2400c66f0a45 0x101c013480b8952))))) (q (q (q (q (w 0x229a013c60b0782 0x204749460b8232 0xcbc39b8be49027 0x207e5c287f6902f) (w 0x3c40c484591761 0x19c40f181710746 0x10443fc4459834e 0x1fe603a887f1276)) (q (w 0x1da613b876903c9 0x20b603a808d1785 0x1d43554839912e 0x20ee03a8a3e8d57) (w 0x21460db81b3100d 0x3b42267c167099d 0x216610b82e1068e 0x39d242dc2bf19f5))) (q (q (w 0x295a44dc42f0afa 0x1d467382e1050e 0x138627088da9147 0x236a178c2f111b5) (w 0x19dc46d46858d0a 0x17062e088da8cef 0x1a2a344c65b0d11 0x196c2e3468b8cb6)) (q (w 0x19ce33988da8b8f 0xeea333c66711b5 0x196c17d43bb80ea 0x13b632d84ec85f7) (w 0x169a3f5c0750fd5 0x1d434d45a780ea 0x1a7603a869c8d37 0x236a34cc0750d31)))) (q (q (q (w 0x137c46d44db89b6 0x139e32d84e689bf 0x13ba275c65b09d5 0x1d432344ef8cb6) (w 0x190e03a86428c8f 0x16a2322c0750c89 0x196c35c45a980ea 0x1a0e34188da8d73)) (q (w 0x192217cc2f911b5 0x1d447b464980ea 0x22f632d89e49163 0x282a463c075139d) (w 0x1d448248d38cb6 0x162e03a858a91b3 0x236a46fc65b15a5 0x1d43d348eb953e))) (q (q (w 0x23de03a89188f4f 0xf8a480c65b1635 0x196c59443e38cb6 0x242632d8afe920b) (w 0x200a487c65b169d 0x1d45d0480380ea 0x244e5b588da9223 0x2cea48ac65b1619)) (q (w 0x196c60349198cb6 0x156e32d855a925f 0x31fa48ec0751239 0x1d42c849378cb6) (w 0x24f632d8d2e8b23 0x354239ec0750e79 0x1d4398495580ea 0x256632d8dba8e63))))))))) (q (q (q (q (q (q (q (q (w 0x319a0ecc07503b1 0x1d463a496180ea 0xdc603a837092d3 0x37a24b5c0751919) (w 0x1d44af497580ea 0x25fe03a8cc892bf 0x2dba4ccc0751a11 0x196c4bb49af80ea)) (q (w 0x16ae03a85aa92ef 0x37624e1c0751ac5 0x196c4d449cf8cb6 0x193e32788da9353) (w 0xf52490c0751241 0x1d448643d58cb6 0x275e32d8ec2921b 0x662262c65b0989))) (q (q (w 0x196c3a2419980ea 0x11be23788da8e8b 0x313a391c0750e45 0x1d451049d980ea) (w 0x19d603a867493cb 0x36d22abc65b0aad 0x1d471d49e78cb6 0x280e03a8bde93f3)) (q (w 0x395a502c07517b1 0x1d47104a0b8cb6 0xf2e03a83ca9433 0x40211ac65b0469) (w 0x196c5e741018cb6 0x28b632d8d029443 0x24e20a5c0750295 0x1d4279493980ea)))) (q (q (q (w 0x1fce03a87f289e7 0x1dc2518c0751c25 0x1d410c477180ea 0x67603a819c8433) (w 0x1eaa4cfc075133d 0x1d429447ab80ea 0x28fe03a8d4e8a53 0x236a19fc33f11b5)) (q (w 0x196c2c7424d849a 0x24fe03a893e8b1f 0x349a449c65b1125 0x196c57b4a4d80ea) (w 0x1d44b64a5580ea 0x295e32d8b3c92db 0x236a52ec65b1955 0x139446d4a8f966a))) (q (q (w 0x2a4e03a8e4c89cb 0x3ac22c9c0750b25 0x1d40b14a9780ea 0x2a6603a8e9a82c7) (w 0x3bea54fc0751bd5 0x2d7446d4aa380ea 0x2b1603a8e80955b 0xd9a4f1c07513c5)) (q (w 0x1d4777436780ea 0x8b603a822c959f 0x4fa1dac3b511b5 0x364c46d413f8cb6) (w 0xd761ae88da95a7 0x236a17ec65b05f9 0x1d478c4ad99e06 0x103e03a840e95d3))))) (q (q (q (q (w 0x236a579c65b1631 0x196c34f42cf859e 0x1d425a469f80ea 0x127603a849c896b) (w 0x236a0e0c0750381 0x1d413446938d26 0x1abe35788da84d3 0x1142372c6e511b5)) (q (w 0x1d438944518cb6 0x196e3b488da80eb 0x376a389ce3d11b5 0x98452747699e1a) (w 0x1b4c1cc837f11b7 0x1d3c1a48347064e 0x24ec43f437f8dc6 0x210409388009277))) (q (q (w 0x13b2400c3650d4a 0x397c4604af599c2 0x2bfe34b88c095ef 0x16b2586c4dd11a5) (w 0xaf40f24b17869a 0x2e542044b198582 0x3b8c2dd8d729637 0x2cd6446888f1653)) (q (w 0x1d2c4cf8d370c29 0x14cc4594b3b9dc6 0x16ec4654b3d9152 0x1894771874b0c2a) (w 0x8d452c4b418466 0x187c5a088d0846b 0x19347148e969683 0x25743a282a1184a)))) (q (q (q (w 0x95c02b85c70402 0x23425a5c61f04e2 0x3c40c84b4f8c3e 0x303414885dc96bb) (w 0x142e28585da8bbb 0x23741708d6517c9 0x32cc0f3888510e2 0x2d2c2ee850b0c9a)) (q (w 0x95c5a085c70c6e 0x176a12bc61f04e2 0x2ffa5a5cccb0c9a 0x1e5c5194b61869a) (w 0x16bc519cc710f46 0x16ac2d78d3896cf 0x64407a8023034e 0x258c35b8b67031e))) (q (q (w 0x3b8c3a586170f46 0x176c2fc864d184a 0x1894402820717ce 0x2d3c5a085c70466) (w 0x15c028805b000a 0x114c515824f0716 0x187c12b86370c72 0x28ac2d7402384e2)) (q (w 0x9c430f863908a6 0x16ac35b8a328b57 0x1ff22d5c61f04ae 0x30ec05e828f0bae) (w 0x33f45f282a50e4a 0xf419d885d03ce 0x16ac0c880f5062e 0x114c0118a45184a)))))) (q (q (q (q (q (w 0x28ac31c8637077e 0x95c1c5838d049e 0x1402d805100ae 0x187c2e382710466) (w 0x1adc5b340239682 0x31dc0058b5d08a6 0x142c2fc8c250c9a 0x18dc5a085c704b2)) (q (w 0xe2c515863908b6 0x187c011825b0722 0x267c44b402384e2 0x187c119862511a2) (w 0x8e01184cb116a 0x22b44a58b431dc5 0x2eec4254057878e 0x16ec0ce884c817b))) (q (q (w 0x1c1c48d80bd0b9a 0x148a05ecbe51dc6 0x2f40c880d901a6 0xfc4288805715f6) (w 0xf1c22d83bf1456 0x26403c83c306c2 0x1adc1c88a510016 0x178c12d838b0c32)) (q (w 0x113423c82931876 0x18e424f8b5104b2 0x15e138861f0046 0x21140818989160d) (w 0x219a05ecbbb0346 0x40c29989890b5e 0x133428e858d1c1e 0x2f43808785114e)))) (q (q (q (w 0x262471240bd8c32 0x2f445a40f58206 0x23746128b5d08b2 0x15c1f485dd166e) (w 0x18641c5838d0b8e 0xa4c00583910d6e 0x9641e380790132 0xd8423c8a5104b6)) (q (w 0x127c226845b16a2 0x187c51586390786 0x212a02bc02304e2 0x21ea05ec84d123a) (w 0x18da12bc87d123a 0x15e30f827100ae 0x191212cc5e51979 0x217a12dc64705ee))) (q (q (w 0x9c643e887b0bd6 0x2a6217bc4931a31 0x11476943e985c2 0x1b2c0b581a1089b) (w 0x319454e83f50eaa 0x1b844a98113022e 0x20fa229c7a30f2e 0x3a2c5464459835a)) (q (w 0x9cc1d3445988b2 0x116622c8ef0874f 0x116622c81b3104d 0x11ba22dc1591419) (w 0x72c60745ab8af2 0x187e0e585b08bf3 0x2c2a31bc9090469 0x18e60ef8c89057e))))) (q (q (q (q (w 0x25b2322cadb15a9 0x379c464464d899a 0x1fc4c147fd9106 0x211608c8a0c904f) (w 0x35d24a5cc470659 0xe6c4cc499f8492 0x2a360f68cfc9457 0x1f843de83250d01)) (q (w 0xd1c1a4870d0db6 0x77c12385d4864b 0x1a6447d866283bf 0x35b4194470d869a) (w 0xec43e247e18656 0x211c0d788a88f8b 0x2b5636c853e91f7 0x31ac594804b0c25))) (q (q (w 0x2d32025c86b10d2 0x32ec0f24adb899a 0x2c1e28184e695f7 0x2862388c3990e21) (w 0xc640f24b0b8206 0xb0c15f8e2314e6 0x4ce26681329683 0x198a5a1c95b1175)) (q (w 0x251c3d14b4d869a 0x2d3e1e18688928f 0x24fa5b3cb1d1581 0xe40274b6b868a) (w 0x2dd61a28d6896df 0x2dee1a685330c81 0x1a5a5c3c12b027d 0xae43234b9785ee)))) (q (q (q (w 0xabc4134647892e 0x1e40818e7a855f 0x2e86049800a904f 0x1adc2774bb1928a) (w 0xcd452b4bbb8c32 0x16a25e1c7330d4a 0x128423b43b98772 0x2e8423e44778126)) (q (w 0x16222d4c40d01be 0x49c08181811db6 0x30444a2458988ea 0x40c2194ba1834e) (w 0x19c25e5c079178f 0x2f2c5e7c1a70316 0x141c2d48055009a 0x37c00585890a06))) (q (q (w 0x1fc2194589881a 0x16262c4847c8b53 0x350c3c8c16d0f21 0xeea5e5c815101e) (w 0x1d1c4e6828306a2 0xd9c24e8cd10112 0x18642dd84330ba6 0x10c440a8bcb1036)) (q (w 0x201c0058819085e 0xd9e26185a90826 0xd7652b841d06b9 0x16b220ec2ab1369) (w 0xe542c7882106b2 0x201c5e586190726 0x79c19b841d066a 0x10bc02f805d06ba))))))) (q (q (q (q (q (q (w 0x104c26183670dce 0x49c2c4847b10a2 0xd9e08180df081a 0x203c20ec79111e1) (w 0x20544c283950726 0x75c28381808dcf 0x18742b28d110322 0x1e6426185550a9e)) (q (w 0xd5403e840e8f23 0x1c1c1dd81a3033e 0x21dc1cc8be50e9e 0xe541c98791105e) (w 0x21444c2407d90a2 0x1b9c23d805300fa 0xa7c15282a3066e 0x2c217805f00ba))) (q (q (w 0xd9c42e80df081a 0x1624209812710a2 0x37c55d81030986 0x2e2a03ec589081a) (w 0x256c43f4367881a 0x1ccc0cc8b428dcf 0xd7442e8edb0a0a 0x12ac25084ad094e)) (q (w 0x49c206847b0546 0x1f40498335068a 0x16241b3805f06ce 0x6ae2f181aa86cf) (w 0x248403286a7198a 0x1f2c3eb86650e72 0xb542e98c7d141a 0xa8c1ae833b10ba)))) (q (q (q (w 0x11fc20684c30206 0x29521aec50509b6 0x22fc45d88b70bca 0x79c53d86a70332) (w 0x1e445e189768f23 0x171c282840d06ba 0x12b42538edb09b6 0x49c23d84ab0942)) (q (w 0x10bc03e809306ce 0x1f62c4805f0862 0x2a1aec61d1419 0x1f606f840d00fa) (w 0x14644b884ab1949 0x21742198c7d0f0a 0x7f445389d10072 0x4bc0038035004a))) (q (q (w 0x1f406f84c30206 0x12ac2d743679b82 0x1b8428c8d43194a 0x229c63e87a30f0a) (w 0xb7401c44a790ba 0x4bc0038035094e 0x13bc62484c30206 0x4be03e836701be)) (q (w 0x4bc1b3c1230015 0x554428412f81be 0x162676d81a9094f 0x4be06f812f06ce) (w 0x11f21b3c5790b61 0x10bc58983671762 0x62a3c8c1a7000a 0x2ec44a280631422))))) (q (q (q (q (w 0x25c658981a7000a 0x26d602a804d179d 0x2aee029805d0315 0x141c0d385b112e1) (w 0x1e463c88c4909d2 0x25c6454841d10f1 0x25c42d881cb06b9 0x2f5c19a86a70332)) (q (w 0x1e7c4d382a30e86 0x1e4400284c30206 0x14141e08c491cb6 0x37c03e8bbb09d2) (w 0x4bc02c805f0826 0x2d0e0e58aba8e87 0x21dc423823b0d29 0x25bc3fd8555115a))) (q (q (w 0x1bfe30d861d0dfe 0x7241ca895f1795 0x217437f8abb0322 0x10c4029805d0e86) (w 0x1e4426181030826 0x13a42838c491cb6 0x37c03e812f1776 0x21745008d428dff)) (q (w 0x116c0c54743974e 0xd743a181c900c6 0x13a42838bbb0dfe 0x396c3c881031892) (w 0x18e06f807d025e 0x116e219807908f9 0x10bc3c886ff8206 0x1f406f812f00c6)))) (q (q (q (w 0xf1c261894680c7 0x18c28f8103114e 0x1f60e48e0480c7 0x12ac787807f028d) (w 0xb42af847c825f 0x18c06f8135004a 0x20642f5881a828f 0x3a7446e4743901a)) (q (w 0x174c3a38a308f23 0xb7421b484790ba 0x94016800508fa 0xf0c2778063026a) (w 0x51e06f814709d2 0x11f423f84130771 0x7f6012802d03fa 0x16421dcce6d1419))) (q (q (w 0x2ee463889710c3a 0x40c2a5818303ae 0x4b400281b10986 0x22c22c8c0df0826) (w 0x208c03f82ab0696 0x164442e883d10e2 0x94393847d08fe 0x18c081812d0362)) (q (w 0x140c28383c301be 0x51c28f82dd11be 0x2c218845a8b23 0x40c2c88125128a) (w 0x10c60a3851f01be 0x116e0a380df1aa5 0x2fec629841d1cb9 0x164635a873312e2)))))) (q (q (q (q (q (w 0x2fec2b48ad51079 0x243c08185908e4f 0x2f04256847f14ba 0x9423e84130862) (w 0x18c22d812d0a3e 0x130c0a382dd01be 0x127402087268b23 0x340fe8433141a)) (q (w 0x2fb435541fd8206 0x22ec4b8854b10ba 0x22d423f810303fa 0x130c2c885df0bc6) (w 0x10c45e084ad171a 0x4b4012847d0826 0x147c06f806308b6 0x354c76d41fd828e))) (q (q (w 0x7f422d8eda8a97 0x51c28f8431124e 0x9400541fd8d66 0x147c23e843181be) (w 0x2f34410445b828e 0x16ec12c85e3129e 0x1ec4157881b0e86 0x68a157c1ed18fa)) (q (w 0x207445d86070372 0x7b44bd82ae8b23 0x16a2157cbe50e6e 0x6e640c88b70372) (w 0xabc22c88570865 0x1e8c37085910372 0x11dc5d3885d17e2 0x40c1b0845b000a)))) (q (q (q (w 0x136428f80630986 0x7f40a384e10b8e 0x107442f41b98abe 0x16dc6ba42af90ca) (w 0x171c5f883390136 0x22cc1a6866a8673 0x27645f2445b883a 0xabe157845b1936)) (q (w 0x16dc6d38413128a 0x82c038809b174e 0x2f442568339041a 0xce646f83c3152a) (w 0x1a9222dcbf10419 0x3abc4bb81e51aaa 0xac22d807103f2 0x116c52f835c88b7))) (q (q (w 0x24c23e805d00fa 0x4b454a83391382 0x130c0818bd10056 0x171c06f8a5d00c6) (w 0x140c28383c303fa 0x6e40a3851f11be 0x26c2db82a28057 0x350c03e861a80bb)) (q (w 0x2aec026847c8673 0x228c62d404d8316 0x187447d81a50aa2 0xce40d38459009a) (w 0x62c02a8a108317 0x21743d186e10f2e 0x40c002812d00ba 0x140c28380df0986))))) (q (q (q (q (w 0xac0dc851f11be 0x17603181fd028e 0x17421b8a530015 0x147c46f83c301be) (w 0x1760fe81470372 0x237c1e184370dfd 0x7f40dc81470a3e 0x62e0a380df0a96)) (q (w 0x1e5c638854f1169 0x1e423e84130f46 0x1a9c70841a58866 0x1d0c0a2832d0bc6) (w 0x1f40268857165e 0x10cc0ac807f034a 0x1cdc3d886fb141a 0x4b442e8be518fa))) (q (q (w 0x1740c5800500e2 0x141c281802b17de 0x40c46f8a5d0b8e 0x147c03180df0986) (w 0xae0fe81470372 0x39dc473404d8c32 0x1341dc405d91ae 0xf12026c1b90206)) (q (w 0x11dc21580531c16 0x69c4a284a10126 0x37c002812d009a 0xac26d851f00c6) (w 0x4940d8404d828e 0x1e44e2418b8016 0x37c081818b0866 0x1340fe81b90a3e)))) (q (q (q (w 0xac26d8c39028e 0x13406f800b028e 0x136397847a8057 0x51c28f8431138a) (w 0x19540c8418b8056 0x16c40d381d1172a 0x1ccc151824b00e6 0x128c50484a90956)) (q (w 0x6960c085050a0e 0x87c1b586a5193d 0x2fbc310829d0386 0x24c40c181a50bbe) (w 0x12ac224847d13a2 0x11ec0c085050952 0x1aac4bf881c8307 0x11fc1a28f0f034b))) (q (q (w 0x6920d8c4a90956 0x12ac23f8f0f172a 0x178c0d886a50952 0x214456841a58bbe) (w 0x174c3a384ab1e1e 0x60c42e81a50e66 0x12a42828b8b024a 0x10c423d84a30302)) (q (w 0x37c0818b8d0316 0xac0a3851f00c6 0x21740978432824b 0x60428185b1034e) (w 0x49428f81031346 0x4be0a3802b00c6 0x51c092851f1345 0x163c0a285b08307)))))))) (q (q (q (q (q (q (q (w 0x60426c84db0a06 0xac0a3812f0306 0x18c0928005025a 0x2d0c23e412f81be) (w 0xaba0c1c9b50ce2 0x514352897700e2 0x14142e381830b62 0x12a450484db0a0e)) (q (w 0x17c25184ab0302 0x2e9c026847b0826 0x4b40978f130136 0x147c0158125000a) (w 0x130c0818063028e 0x13ac265402b81be 0x170c33b404d89d2 0xa04473406385ba))) (q (q (w 0x1e4434e40df97aa 0x5047848142824b 0x345c4fb412d8886 0x3002097c1e306be) (w 0x2e420a2ca870056 0xb0c150414784c6 0x62e1cd8ea68307 0x1c1c1dd8be90345)) (q (w 0x1e445841a58e9e 0x6e608688b08363 0x4be0978b6503c9 0x7f6043816b0341) (w 0x60a10fc1051a19 0x12c42d7418383f2 0xabe25c8656853b 0xce60cf88e90cc5)))) (q (q (q (w 0xd764468bc51031 0xdae2e68a790cc9 0xee60d088e90775 0xf12218c27305a5) (w 0x13745a9444989b2 0x1126224852288b7 0x146223bca25033d 0x5b423b44b19cce)) (q (w 0x15ac1d88b9688ef 0xec615982b70742 0x136e2b4856714c9 0x1fca274c1291cd1) (w 0x39144ad41bd837a 0x234501454b9122 0x163e156855197ca 0x164641680471b39))) (q (q (w 0x40c2d4cc01114d 0x177e0818c008b87 0x181e181830d0c99 0x1040b38017157d) (w 0x10cc50689470a62 0x158a326c4cd12a6 0x2b7c3a9465593ae 0x1cc42a785550082)) (q (w 0x133429b852d082a 0x14de29986c08a5b 0x1faa2a7cb6b0b59 0x57c2a746778a6a) (w 0x1bee6ce87548d83 0x2a74370848503fa 0x8aa37fc7a317f6 0x16862d0875507ee))))) (q (q (q (q (w 0x67a393cd311ad1 0x38d2397c32b1302 0x24ec2d64743930e 0x1b841418e4e90af) (w 0x21fc3d187f90afe 0x228e208893b109e 0x98410b8e431c9d 0x215c3fc86e105b6)) (q (w 0x1e8c506873d0afe 0x104449d884f10fe 0x10460368ecc85b7 0x1fe6691846317f5) (w 0x276a16dcc2b05b5 0x11ce57e820108e6 0x25e44e98dd719f9 0x16ec46648579dc6))) (q (q (w 0x23a635985c691cf 0x12041e78adf0d2d 0x1b6438c8b8903e6 0x5a404587f90dae) (w 0x1dd42f88a0d0866 0xecc3e248fb8f46 0x146429780d68767 0x248c20e8785087e)) (q (w 0x13340ca810d0e02 0x35e41b887f115e 0x1cba079c0f31771 0x65643f8cc505c2) (w 0x169c18283fd09b5 0x23e43d0869b0d3a 0x236439787010dfa 0x48429147c5833e)))) (q (q (q (w 0xf444f7885c906f 0x81e103820c91b3 0xed20d7c1af07f5 0xdd433a420d8952) (w 0xfee1a283ba876b 0xa2a33ac1071011 0x249e527880986f6 0x1b843a787250342)) (q (w 0x217249dc7a317ca 0x11e24afc1b7020e 0x26c4ae8cb30ca2 0x257c40749718402) (w 0x132c2e389710326 0x27f444d495f885e 0x202c4538791078e 0x295c2f08af1181a))) (q (q (w 0x250c42a81e700f2 0x1c9415581bf19fa 0x8ec3d18be50f12 0x10bc4b8885d0996) (w 0x257c26585c711a2 0x6fe35b81931046 0x283c4afcbb10345 0x25c63d186e100f2)) (q (w 0x25c423886bd07e1 0x3b14081802b0ac6 0x14443d286cd0136 0x132c2178009000a) (w 0x25146b386708d7b 0x68c081892e8f4b 0x26c3d186e10f4a 0x64c265800900f2)))))) (q (q (q (q (q (w 0x30b443c4971837e 0x337417e497b941a 0x198c3fa82a5068a 0x159446e8563130a) (w 0x1d3c002804f0d2e 0x148c081897b17ca 0x226c6d085c509b2 0x11e423f89df09b2)) (q (w 0x27fc0c984cb1016 0x10bc0df86bd114e 0x6fe35986b712e2 0x337417ec2a51309) (w 0x6fc67a88a28d7b 0x171435e885d02b2 0x1fd65bf8a5e8d7b 0x24e440e46bd8d7a))) (q (q (w 0x27c467a887f109e 0x1e4049809b10ba 0x20762e28b13037e 0x29b412482d31965) (w 0x213e4d382011ade 0x1aa24b8ca0b05a5 0x57c2bf498186be 0x79c05e82570aff)) (q (w 0x8cc12489711966 0x2b0c6ba40bd878e 0x213c05e80610f9a 0x1acc2e3842f174e) (w 0x2c4c0df8a970996 0x2f635e881d0b8a 0x17145898cf511ad 0x1b32427c1bf10ba)))) (q (q (q (w 0x25ea4d1c42f000a 0x148c0818bdd1242 0x144d184d90ac6 0x32ca4dac3c5085e) (w 0x238c4da820105fa 0x2f442788f51932 0x171435e8b13103a 0x230205ec1bf085e)) (q (w 0x13646d189191242 0xac4eb82011346 0x26c471889b0afa 0x6fc265842f000a) (w 0xf7429042fd817a 0xac1ea46bd9136 0x1af626580050d7a 0x396c08185f912bd))) (q (q (w 0x1e8c03c892f0dc2 0x2400286bd1346 0x327c2ec46bd8996 0xf7e1ef8b1508ea) (w 0x207603c809317e9 0x17e442887710ef1 0x21744f889c119fa 0x1f4651477188fe)) (q (w 0x145c350877102aa 0x11f423c83c70bae 0x275c28381e7103a 0x130c01584eb117a) (w 0x1c941ef889b0afa 0x235c3d18be50f12 0x229c35985c70e8a 0x5dc265842f0012))))) (q (q (q (q (w 0x2f417e86bd10ba 0xbf435e8145037e 0x2ea205ec6b7017a 0x10bc48f800500b6) (w 0x2bfa02dc0bd0136 0x251426c85630aca 0x11e423f819313be 0x6fe04d842f00b6)) (q (w 0x1fd417ec5c51309 0x10bc471857d07bf 0x2f4038809b054a 0x235c4a488dc89d7) (w 0x128448c8ba11182 0x174c275856309b2 0x11e423f88e3037e 0x10bc02d891f0996))) (q (q (w 0x158a0dfc2a50136 0x238c4fd818109b2 0x13ae217809b08f2 0x261433182b91c21) (w 0x21c45b088dc8d7b 0x24dc5f2873704ae 0x331c11081e11876 0x6fc65981e70416)) (q (w 0x1acc5d4824909d6 0xf1c002805b0996 0x10bc48f8071174e 0x1d8a02dc0bd0136) (w 0x251a0dfc11908ae 0x5dc1ef42218232 0xf7e66e82a502f6 0x27045fc804d0ac5)))) (q (q (q (w 0x26c026c4790012 0x115e1ef805b085e 0x13ae6598cc71875 0x145a3b8c74f0775) (w 0x213e453878b0f22 0x1dc41a281531729 0x130c01589e7109e 0x142c03b889b01f6)) (q (w 0x79427582a50ca2 0x171c05e8ba7078e 0x11e44ef86b30996 0x16c36681830076) (w 0x202c4a2800511c6 0x26c21783df0326 0x1dc15f899e80ef 0x92413a806080ef))) (q (q (w 0x1843e68e488307 0xbf2030c09b0306 0x53c18b81890352 0x1a1c09a80830d4a) (w 0xb4c25080b7016a 0x176c6b785fd15f6 0x60c03080510522 0x1b3423c8009054a)) (q (w 0x2f402d86b7000a 0x1acc21784cb0b8e 0x18603b809b07be 0x69c05c857b14bd) (w 0x218c3488d228107 0x229c2be80fb00fa 0x54c05981508173 0xd1409a81d301f2))))))) (q (q (q (q (q (w 0x20c05c85c50b5a 0xf1c4718c990942 0x2f466386b708f2 0x32cc51b81f9174e) (w 0x1402d86cd0012 0xf7c030829f00a2 0x21c2028c09b085e 0x158c26180618442)) (q (w 0x1dc028845713f6 0xf1c02d88a707be 0x10bc04d8ba711c6 0xf1c0304051817a) (w 0x130c26c88a708fa 0x10bc05e85750ac6 0x16c0c0847880b7 0x10bc026405b885e))) (q (q (w 0x278a026c05b0a22 0x21c41e889190ffa 0x238c23c89c10d6e 0x132c5f2874f0e4a) (w 0x10bc02688a7123e 0x1acc02d8945017a 0x136028885d13e2 0x186081869712f5)) (q (w 0x11244d18a73108d 0x15f428485c500c2 0x251402880bd0aca 0x127c23f88e300b6) (w 0x13423c89df0d6e 0x4944104061885e 0xd142e987e90936 0x17140c681d702a6)))) (q (q (q (w 0x178c1188847072a 0x13644d185db13ce 0x1842b1802b0a0e 0x1adc26582070b8e) (w 0x2514026847913be 0x217405e842f000a 0x13602d86b300a2 0x11fc4608a5f0d2d)) (q (w 0x226c2b289fb08f2 0x1564030c42f0ac6 0x218c03e8a5e80ef 0x141c26c88a70a3a) (w 0x11f423c83c70942 0x10bc3d1878900ee 0x184261804d017a 0x23740d58a6880ef))) (q (q (w 0x171c42e8f0711ae 0x219a03ec5d30f96 0x1474431807d0232 0x13643c488a71346) (w 0xf1c23f84a10f46 0x2f4217847d08f2 0x1acc028804d0326 0x16c03b80610986)) (q (w 0x136265842f11c6 0x13400480051761 0x16c0d3836680b7 0x16e02680930ce2) (w 0x7b4030c6171185 0x1b643b5804b0842 0x230a025c2810032 0x32402589d30ba2))))) (w 0x1b8413884330342 0x1efc63e87b10f46 0x2f9439283cb0f26 0x97)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135779342),(1,220453289410566),(3,136903090692231),(15,1121523315909451977),(16,55315034689386229911437448),(17,15906488491),(19,614091105900306089425457766568),(20,14429577351),(21,14161666199),(26,963884132261617799),(28,8634008573885799587975),(37,1434587949675270116883708665330547117184451821587855949834),(38,986402128183541899),(39,1035928528602734689),(40,120410416210059),(43,1941675),(45,986402128183517217),(46,11142914413086481178641),(48,109416420787237731149889578),(49,1099004767009914994),(50,1121499123834839191),(51,936862535705043083),(52,1288131758478589966),(53,72845455256526777952116878),(56,8486434621845811880075),(58,2176927492972508094490),(71,1085496716705276043),(82,109412029908202684592807978),(83,96768433111086),(84,6789090952341408063631),(85,8855274888140710928435),(88,63173310847859545213141137),(93,121509928083591),(94,120410416275595),(98,8892172917275381571719),(103,13651108582383788711955),(104,7583760401),(106,544757697290793403921059741836),(107,39881261899400710289829043374162968604),(110,14429872275),(111,747788327763868519769317892113),(112,1085481319381712967),(114,7896138809287613046923),(121,4462657536921223530864991035064458),(122,69823509827029160740732951),(126,465519862336850895076083253388),(127,1085481322938507406),(128,296761785104262134830914751935056557793395),(131,3154378769),(142,118477903405421912725274630),(146,113648177637759674756169784),(150,381131705011954687059855483829009095147526),(151,1121499123834781831),(152,117659959230615),(153,103367400765086945107173401),(155,1859771),(156,1121530463204581529),(157,8892389088408227872910),(158,75263786691258582496936080),(159,6863013050369096867955),(162,15503909071),(163,32038784983802034270830602),(164,34759827421229969580310534),(165,175925820325917),(166,1085468127255675049),(167,815239503753166984),(170,15100780689),(174,15090724712026558668814),(177,50031738830877),(183,27202970889757340920266758),(188,508960090113040416),(190,119857237680263),(191,68010231737543660301041803),(192,123709286916303),(193,61057284826165919385501835),(195,1288077327485755417),(197,172627285393437),(201,1085487920612253835),(202,4868318102952823195198354429837334),(204,1117019163707097185),(206,50029926785038),(207,157232310468630),(208,157232310468622),(209,157232310435854),(210,15975668589030485000214),(212,10470228001),(215,53332421337117),(216,644045536261046294),(220,3209985696795021484046),(222,1441184320109912089),(223,3210102802481504583706),(224,53332421509149),(225,131953543487632),(236,111234457600773039487164461),(238,222104838832168),(239,8486344547104082747565),(244,31131758528153741401669642),(253,10552519497145412935712),(254,1288079526508888075),(262,8892366595151787335794),(266,891425031574052344718489616454),(268,14316114619603850887185),(271,224851805790218),(272,47834259308599),(273,614091105900292572028834799814),(276,9187577553474702426318),(277,481935193277063238),(278,4464621025927287398432),(279,9150666051479267647654),(280,128102769434758),(282,69521278376647796853375091),(288,17531121683048928624328710),(294,75264524655623512339390578),(298,136904768725107),(299,70730646787462470421659686),(300,108203325485551235583762470),(301,7464223873909382567510261274902572),(302,1121496924073296038),(308,284759156212289103443089768486),(310,2951834876848168452113),(311,2951834876848168452110),(312,7261682063565781206096727329161263),(315,1121528813870252205),(316,66497783078335928956305556),(317,1085496168627544240),(318,12322933991431280402446),(324,11142090152090762821673),(333,9150666051479267565703),(334,123709823811729),(343,1085497266796888209),(349,33851841631294956146851856),(358,1080984870673580113),(359,9187564043225575850098),(360,3357676757270472687630),(363,146093548989188213653976989702),(365,8855274910680901091346),(366,1925234),(367,132506252378321),(375,968375087236817043),(376,100617462112370),(379,4169401056007138213937),(380,100617327632498),(381,819754100241612915),(388,11585037213481465954351),(389,8486515702034012422344),(402,61484056204830836598152633370943086636),(409,93469628833838),(412,270246766115504150),(415,9187564043223428407410),(423,13872496542762679066649),(429,8523413693780991590574),(430,10552573551335520911386),(432,1085484072322023622),(436,136901614207129),(437,7505377983404543734616880419979314),(438,136351858450599),(439,136351858475160),(440,1441182670238515217),(447,1072173342002614473207792746519),(451,1288055334098911249),(464,2250764014361208225820),(467,103916332548273),(468,136905372598441),(469,4746653366473757432139193024839814),(472,279803768687307354207523602481),(473,777520040665255825968759955489),(474,8043708236829399711766),(475,1035946125889773774),(476,252227969559511054),(477,175925618933792),(478,220457719136328),(484,26297235985448724523532298),(485,747786514375157185341655736334),(488,66524144861216),(490,569516195771272647961903939699),(492,12027736552154121953286),(496,8597025012095827361942),(497,1040451375120064627),(500,4243233054552609906714),(509,175934275977248),(514,14352854951277199802385),(516,3758489632),(517,1179681),(518,118211393020039),(519,792299458421976331781299970054),(520,61964384938171274156474513),(522,27506161805062804009533446),(526,3357676757270472687638),(529,32039965665507386935296006),(534,132506252435616),(536,1080967826297389200),(537,2147663886),(546,4021867634162894471208),(550,104576326557677773400432651),(552,75264487703576477149823091),(553,299616249703454173364455268384),(556,12214255649),(557,64987621918987124745617555),(563,1504246261309063238),(564,1504246261309063182),(565,1504246261309030414),(566,1504245711217672206),(567,995415378846400626),(569,4746655843864587399496715541536906),(571,3357577669831192477718),(579,279801955150999487070983520271),(589,30789479956497),(590,50032745381907),(592,116562259992721),(594,1121528814205788361),(595,123705595461665),(599,103367400792108542871592982),(600,56826383301802037027020098710056026118),(602,2250768520160596983833),(603,123708548259985),(604,132505379938449),(606,1008923428546789520),(610,569518312461471699435135221875),(613,1794162),(615,104584702257691367991533587),(621,35365286518277006391050292),(623,117112149532786),(624,120410953375858),(626,8523364149785433104498),(627,981902380739747955),(628,8523382168583600005267),(630,981901281160478835),(631,981902380672106611),(633,264937304471315608136763785234),(638,8892371099300633370793),(639,28110329535413350150782982),(651,1540279456911474758),(652,1540279456911474710),(653,1540279456911376406),(654,1540278906820018198),(658,118210788769875),(660,12987052816778924843040),(662,471006293541859169428238257925715126272006),(667,12987052816778589241376),(669,846825948315481241548315213846),(671,1837521980254421017),(675,36271058496239748084465688),(677,74962256181103973447884832),(679,824191721117319194),(680,43433930907680),(681,1558296054712582170),(682,1558295504352788506),(683,9187559539076595515507),(685,121510196109427),(695,1837521980522823709),(699,1360149213027287054),(702,121510733349021),(703,32989308600349),(704,123709890822301),(705,100948589850123809736286222),(706,123160135155868),(707,1585329197751664657),(708,1245217),(709,29319845736440270149648410),(710,12618090910408166268998),(711,62127708954656),(712,117570950790810154263904279),(713,70730646931632084994351118),(714,12765628834750780792858),(715,11437526324480443850790),(716,10551929466763308433433),(717,15090724729618744590346),(718,7600743172038122463310),(720,117269752542751101043810383),(721,8523229028602338467990),(722,98967926169768),(723,1585320401323098144),(724,127007485771862),(725,8302030246898272804978),(726,4026990624),(731,8634058125027579355278),(734,8195009592078595304595239553302568),(736,129208120270962),(737,127007485247511),(738,12483526717),(739,15705333875),(741,29319734988387194905903110),(745,413),(746,8486322025807343861928),(750,75264524655623515695079595),(751,127008023109655),(757,108203104088588605979025455),(758,13208413748962376736809),(760,43433863675926),(761,15053083657681976754216),(764,123708950945945),(768,33853797224876791600390188),(769,136904768413849),(770,123708950945825),(771,517963990765641781),(773,14361747479),(774,9150666051479267508390),(780,1532018),(781,10552519497145680920598),(782,119859250954267),(783,123709823361177),(785,8523238035801190350995),(789,824254950284402785),(794,72845455409661261185933454),(795,69521278376647797054750835),(796,75264524664630714949877933),(797,8855495627750747005067),(800,4464621025927824343072),(801,1657386792527921232),(802,1085497268072366281),(803,1657386792527863825),(804,1657386792259289136),(806,284757040223115861970487869462),(807,1121528264047370354),(809,75264524642109966758838415),(810,4462672391598191393412995985096819),(813,9187564043225106022514),(817,175925887434784),(819,16443531378),(820,123705863839768),(821,265743168031686678),(822,66527433523256),(823,134704335896755),(825,15235178610),(826,702640709861376028),(827,12986944724889504055321),(831,1085468127255666827),(832,112443752355270242096021554),(833,136905641074802),(834,136905640812658),(836,136355885252723),(837,134704402956403),(838,968390482010407111),(841,8892371076209278574706),(842,1414162721406165018),(843,53332488618016),(844,1693419988130267192),(845,1693419988130136120),(846,1693419987324829752),(847,554663031952743786333545431062),(853,62129386946608),(854,684626311486234648),(855,8892366595152122929266),(856,1085494518890553551),(860,128657491705971),(861,9187564043223831101620),(862,96723215973965198516518944),(863,544997684231667760),(864,824191721117319197),(865,1441218403963764753),(866,9187559539076192723097),(867,11806956639300933353504),(868,1080990362527006776),(869,213856219643910),(870,8486466158039661658246),(871,216055242899462),(872,218254266155014),(873,213308745809960),(874,34456636623030742931537938),(875,222652312666118),(876,224851335921670),(877,224853617901608),(878,3449143),(879,4169432579003828797472),(880,3514655),(881,3547451),(882,8302030246898474532978),(883,8855274856800871374880),(884,1040432131049119883),(885,8560329705974331482318),(888,100955858443749603603120145),(890,3514649),(891,3547417),(892,932341891634348167),(893,29319882629919619663716362),(894,3383583),(895,29319808829436374234169367),(897,1080987069696835665),(898,1117015865104793657),(899,3547423),(900,216057524879400),(901,32038452888361113923944458),(902,4464634540573118095392),(903,216059672625224),(904,61479228978963046655519744161149763624),(905,136901345615986),(906,3186983),(909,3186987),(911,14905446625006609326090),(912,3383599),(913,463901001343385614),(914,3547439),(915,6863017558367844589683),(916,3186995),(919,2066283061724913549334),(920,409871001766641678),(921,1121530463741853896),(923,3547447),(924,8634112177563386011744),(925,38884381549102805915778324874065657998),(926,32989308665882),(927,123709756670152),(928,13208332681418425950255),(929,43985767284783),(930,8523413677836462268531),(933,3481963),(934,2892097),(935,3547457),(936,3187015),(937,3099395317538511470598),(938,1747449987975569480),(939,218258695880776),(940,3318087),(941,123155503128600),(942,224306009833544),(943,3318091),(945,1288077325875019802),(948,123709756219537),(950,3383631),(951,1540297598853333017),(953,886437913989574825051809439842),(954,3514703),(956,9150639005139001606187),(960,3383639),(961,32438948806682),(962,3449175),(963,569514684466392652439331405958),(964,3514711),(966,9187564032779745624237),(967,132505983885488),(968,136354475982937),(969,416),(970,8597218666330316988586),(971,3514715),(972,347),(975,64685206127272410331078795),(977,428),(978,16174415905),(979,3357699279667998572614),(981,3948067152569081397327),(982,222654258888719),(984,3449191),(985,11585073225236054728730),(986,30790016974870),(987,960749673774033640112840310822),(988,14462751814677760114728),(991,3416427),(992,103915594293390),(994,20106885871129542798737606708272775190),(996,517946396499173398),(998,96218677321870),(999,927841588460568591),(1000,1117005966950203407),(1002,3416435),(1003,3449203),(1004,1058442131310518414),(1007,74962293200719307437859016),(1008,767611684168065468537604784168),(1011,74962293200719307437867208),(1013,1585320401054597152),(1014,1121528813870080169),(1017,1441184320109936669),(1018,13892812833),(1019,10200997911),(1020,29319698144468330805903375),(1021,3416411),(1023,70729023460508926341406892),(1024,1121514517198987417),(1025,4243215057748501389391),(1026,75264524655623515695136942),(1028,91276150149420264703877134),(1029,1085491219147604110),(1033,12322934004626561294353),(1035,30239925518358),(1038,6125881982251459687814499043500070),(1039,1085491215790956567),(1043,157240565883023),(1046,43433863675930),(1051,118211594100883),(1052,113252852039706),(1053,43432856961041),(1056,1121514516997619865),(1058,47832447057946),(1064,10201727009),(1067,32340942624705050115883026),(1068,6368961373794408245402899765927982),(1069,1085496714558021798),(1073,117659959230487),(1082,9150593984536695742522),(1088,3579082731498519478331),(1097,7505070978810781986970028349177906),(1105,8855274910680699232282),(1112,252227969559478286),(1123,13872496542212319518776),(1129,136904768651379),(1132,6124958610142802591776),(1133,1441184869127643168),(1135,981902930495455347),(1136,100949475365906288218857546),(1137,113813011112078),(1138,1612416773058781282),(1139,8855491060922825105507),(1140,15235506291),(1141,1121528813870293106),(1142,9150621011629736509529),(1143,8892344067255361183910),(1144,1288079525166710806),(1145,1058459725644046478),(1147,66528238829624),(1148,3449209),(1149,1967609156999509520645767469121554),(1150,1008908577555570715),(1151,193520556769360),(1152,1121528813870358643),(1153,1035947773545725979),(1154,136903225057395),(1155,12987052816778052313120),(1156,981902930294153331),(1157,9664323599),(1158,50031738748950),(1159,981902930159935603),(1160,1441184319908610073),(1161,132505044328562),(1162,6863013045421294633075),(1163,3099395317540793450536),(1164,9187559539075991535731),(1165,3481959),(1166,517972787932479526),(1167,1040449725315760270),(1168,9150666050926625734753),(1169,3394610782212584636438),(1170,9150666051479267770566),(1171,792372901218956279758641651726),(1172,103371201177185291808202822),(1173,1053962173196869770),(1174,7464226349789387355817909219360840),(1176,1058448728514674830),(1177,11142297321521979711530),(1178,1441214006924009504),(1179,75264487744095128156168307),(1180,265738768240222222),(1181,265738769448304654),(1182,1103500118286458995),(1183,6789226010846232313882),(1184,1288079525166710798),(1185,11142315338119512449038),(1186,15033565217),(1187,47834259308566),(1188,124523824041332732282142752),(1189,93700274433748367059640342),(1190,1013423728900579470),(1191,63779392733266),(1192,1396182408629731366),(1193,517963990832963606),(1194,175925887426585),(1195,1288082823433101326),(1196,75264487744095128089059443),(1197,62126165450784),(1198,1044962122311065775),(1200,517972787932512298),(1201,3514721),(1202,3579082725449796026397),(1203,3481935),(1204,3579082731498989117472),(1205,436899196801646618),(1206,63779392602162),(1207,3416379),(1208,594267440659900176538755268723),(1209,102814874558598),(1210,1441182120080048145),(1211,74962256293718162583183475),(1212,3481903),(1214,72846414644858892733243558),(1215,30789479874577),(1216,136904768413877),(1217,463901001410535438),(1218,4026925088),(1219,335),(1220,1040432131183337622),(1221,9150593984536427307062),(1222,1121496924475826326),(1223,213310893555784),(1224,120410953146515),(1225,27808651550416138681237526),(1226,1085497266461343889),(1227,136904835915888),(1228,517946946456313882),(1229,123709084794958),(1230,2744607),(1231,932341891634405515),(1232,131957033328807),(1234,1044962120432017583),(1235,1040432130981970062),(1236,846820507706404471567714803734),(1237,132506251952285),(1238,13208413754460270542886),(1239,36574212409954727564607520),(1240,842269899086766219),(1241,932347939015483531),(1243,118211795673235),(1244,74962293200719305290121384),(1245,1035930179346415643),(1246,842274297670213779),(1247,3481969),(1248,1080987070167130256),(1249,7600896313664087523350),(1250,8634058125027579117706),(1251,968388282986643591),(1252,15101173920),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1255,6863017558368448749683),(1257,11142315338119445266446),(1258,1630414672786972770),(1259,7785363769252576936051),(1261,8633913992245169733770),(1262,136349642858551),(1263,132505379938511),(1264,11585073224686030372890),(1266,50583642456090),(1267,1121528813870276723),(1268,13355960682153647882282),(1269,481918149437308975),(1270,132506252443855),(1272,131951059410991),(1273,118211393167510),(1274,8302003220902328230038),(1275,1121499123901980838),(1276,12986944727088460570656),(1277,123709890977992),(1278,1540347076943732806),(1279,1085485721589465289),(1280,287),(1281,1950085030084870158),(1282,61146921975063847792725458119500890152),(1283,16106528815),(1284,121510196502728),(1286,2147696662),(1289,3209985700644520198170),(1290,16712106153),(1291,1080957378722119729),(1292,130872972157180921396854798),(1293,100617461899411),(1294,34456525915544701768908806),(1295,8855419053355559501905),(1296,1103481976277581939),(1297,481935743771099215),(1299,2066283061724913541134),(1300,1080987619922919581),(1301,517946396431851546),(1302,134704335847539),(1303,1121528813870252208),(1305,1053965472738427036),(1306,1085496168627806416),(1308,1288061931168702486),(1309,1040449725517127830),(1310,8486488679886492393677),(1311,12987192428367037726752),(1312,34759975017706602023297038),(1313,911193692718559914615343013959),(1314,1085494518957400233),(1315,1121528812594897041),(1316,128657893703713),(1317,1085494517749383337),(1318,963853889651212320),(1319,175925887369248),(1320,114363102478471),(1322,70730646958599258543751206),(1324,1035946125889749192),(1325,8486466158589753508040),(1326,1103501769634365555),(1327,15033663521),(1328,1950089428668399638),(1329,15906644173),(1331,13208413754460270772294),(1333,12766200861180407791708),(1335,8560329705974331457736),(1336,1040455772629491847),(1337,136905574195431),(1338,1085463728604979342),(1339,1747463179698798632),(1341,1080992019110232231),(1342,1558296054712582203),(1343,1085497266327126161),(1344,1396163716999209010),(1345,4462635249165255837419295248351370),(1346,10551947485560401297437),(1348,9187564045425672847533),(1349,1288072926284955665),(1350,463901001410535466),(1351,136901480063090),(1352,118211795427475),(1353,3579064711049474424846),(1356,481917599077490714),(1357,224855966539786),(1358,53332488683552),(1359,50031738748942),(1360,1013430326641533073),(1361,123323420545417065324085277),(1362,9187564044875917402320),(1363,9150666047630171045977),(1364,136904768463029),(1365,56831271429371022594851252093598687308),(1366,118209782112370),(1367,1121523862779265176),(1368,14430027799),(1369,12322934001327489499150),(1370,792729753094414482),(1371,1666466560019808338),(1372,33853797224871843798065196),(1374,8486488680436583743688),(1375,30830486416546749686562822),(1376,75264524642109967228846280),(1378,13577731441902855397424),(1379,108203104088588605979287631),(1380,827042477460455760500823244872),(1381,25390357139784014084825098),(1382,4132561606655254822952),(1383,481918149437284378),(1384,11807033199947459985440),(1385,9187564043226247209074),(1387,1085494518957662409),(1388,118211795402866),(1389,6937391256114866212516770131591240),(1390,118210789040281),(1391,1504253408134668358),(1392,123624987840968476690931730),(1393,127558852821063),(1394,3431499767861029175324),(1395,12987016787981905813536),(1396,238047421792273),(1397,14429634631),(1398,1630361895557636173),(1399,36271648864101102147436584),(1400,127008761258150),(1401,950359589014364275),(1402,594279228978066643760893263987),(1403,136354475475033),(1404,118207768879242),(1406,1040455772025577647),(1408,1085496168560591049),(1409,14429085719),(1410,1666466566462398514),(1411,995415378779332723),(1412,13651113095329265180691),(1413,130872971697813208642543630),(1414,9187523502032567820403),(1415,8523382166934332252302),(1416,1540294300318351379),(1417,1277985),(1419,66524480462880),(1420,98967926202513),(1421,1116992773346951200),(1422,136905372541043),(1423,9187564045425673248975),(1424,12987016787981905428497),(1425,101716906614956),(1426,824250001340702771),(1427,162179173138438),(1428,517973337956999210),(1429,17531343052985563827470346),(1430,12987016787981637378080),(1431,8486322008206566809616),(1432,842273746773524627),(1433,13208990287230585585702),(1434,70730646877534465519370282),(1435,1085496168560328873),(1436,15101173963),(1437,69521277926230652866912298),(1438,9150593986729276547159),(1439,136905573720217),(1440,1121528813869998255),(1442,136903493353653),(1443,9187564044322335940742),(1444,224857711607857),(1445,596758736424482141547269578918),(1446,1441218405239021600),(1447,136355885195379),(1448,114363102224523),(1450,1288077325875019790),(1451,34456489031063754745643026),(1452,1121528812326477993),(1453,74962293182702160149323976),(1454,66497856869814173953056908),(1455,1085496168627699915),(1457,9187564044874642219212),(1459,75264524642109967228846195),(1460,10551947485560669921312),(1462,17531416866987303042629638),(1463,579425459257975626493840007265),(1464,13824811023),(1465,1040455772629557383),(1466,6863013053118949515321),(1467,827016490425324027076103684110),(1468,136904701190297),(1469,4464621025927757226016),(1470,1121530463137489065),(1472,34760011924705551143452694),(1473,1504280895925338182),(1474,132506251927705),(1475,7932937721842857205875),(1476,1837521980254511180),(1479,118211392749703),(1481,53330273763357),(1482,136351656902713),(1484,224854087524358),(1485,213308745850927),(1486,222657211752454),(1487,123709018407069),(1489,1040455773166362759),(1490,1085463729074946190),(1492,8486322025257252274310),(1493,32039412254177976394047494),(1494,1040455770481967273),(1495,1013430876330262673),(1497,3506273),(1498,1288072926284922897),(1499,1040428282691272873),(1502,1040448076048335047),(1503,842269349062525062),(1506,157235464585233),(1507,10133700622),(1508,113811198722191),(1510,136904768422005),(1512,118210788909194),(1518,9187559539076595622088),(1520,837748700830187535),(1521,1040432681274695830),(1522,432),(1525,8892339564757392293904),(1527,1040455773166624934),(1528,69823804979453883109982342),(1529,12765628834200420999227),(1531,7018293144695921571928420030791706),(1532,72543814313632103021019278),(1533,53332220182560),(1535,11437499272096421175334),(1536,127008023109782),(1537,936862535705018507),(1538,8855486620552029077654),(1540,127008760782983),(1541,1085496166949920910),(1542,1121528813870399654),(1545,1053963823470960778),(1546,1049465171377447046),(1547,71333560143779537324466315),(1548,1121520016569270456),(1549,8855491099951259574315),(1551,113259361722383),(1552,12322888959833724805134),(1553,1657386792259280913),(1555,1540279456911474743),(1556,927843788289327131),(1557,1080966175620202523),(1560,576949579437753854169768378502),(1561,164378196393990),(1562,56826413423925238221193362),(1564,968390482009923719),(1565,1085496168627437740),(1566,842269348727054478),(1568,8523413693231168536710),(1570,1053944579802652841),(1573,6862977020473640075402),(1576,7932924208295196278922),(1578,827014676446789737160865398798),(1579,1121528813467541680),(1580,833266548525547670),(1583,10552519480646496944142),(1584,968374537145409671),(1585,1121530463137620135),(1588,56826413423925238221193367),(1589,8634112154473641828406),(1590,851283146326794409),(1591,463919145969901590),(1592,123159933321309),(1593,1013429776415981724),(1596,127558852501670),(1597,1040432681274704047),(1598,420),(1600,23575750664013640577925126),(1601,13577348635934797389872),(1603,1085496168560730313),(1604,1121528814205984944),(1605,132506252443860),(1607,8523413676186657964167),(1608,13355929156955920621615),(1609,1121523315976298665),(1610,981896331680506002),(1611,1835041),(1612,1013423729169260689),(1613,1116994974383554617),(1616,74962293200719306162569384),(1618,1117015867252736089),(1619,1441214007192444960),(1620,15200626076826045120544),(1622,128657490829387),(1623,9187564043223428407462),(1624,1049465171444646094),(1625,96768768655499),(1626,26391433445390),(1627,1085491219280551951),(1628,123708950913169),(1629,128104850071694),(1630,13208386729564038815782),(1631,8634058125027780444298),(1632,1121528814071316649),(1634,1080983769819512859),(1638,132506252353552),(1639,13208337187767973437478),(1640,58830449360938),(1641,126457662332999),(1642,8523413690482456576143),(1643,8486470661089399062662),(1644,74962293209700666021634190),(1645,4746653365566915461945481910894726),(1647,136354877808745),(1649,16322417233370934451429382),(1652,981868287690989591),(1654,1121523862846480534),(1655,544997681010171936),(1657,13355924648408021327914),(1658,62126433886240),(1659,981870491076845706),(1660,7600851288121161212048),(1662,26391433527334),(1663,968375087236792473),(1664,842273747646120104),(1666,18438258805648117498970122),(1669,13872496542763753201720),(1671,1085463728873414798),(1673,109413756493959),(1680,136903225057464),(1681,48384350666774),(1682,6936818046012461760659),(1684,1040432681274720431),(1685,11437499272096421175318),(1686,136901614297260),(1689,119857236893723),(1690,708167596529302821601418797088),(1692,8265123242997524987979),(1693,3948013091778682159121),(1694,8633913996085943459883),(1695,14430126103),(1696,846820508149126327687409426454),(1699,963872585039691799),(1700,1085495067438088337),(1701,1396163716999208998),(1702,6125438744705404038538038238920710),(1707,1008919572671488015),(1708,708171223601909577270332014624),(1710,1819487788522111016),(1712,1008908581313396769),(1716,6863017558368784269427),(1717,6125540257300004097690147737665578),(1719,74962256293718159898493070),(1722,932341891634380939),(1726,981884784526180375),(1727,213858971246598),(1729,1121530463808970936),(1731,1085497267669303441),(1732,6510051384),(1733,123708950970513),(1734,123705796829329),(1736,1396207697397170198),(1738,1116994972370288697),(1740,792729753094307879),(1741,123709286514833),(1742,213858702778378),(1743,792729752825872427),(1744,123155772473377),(1745,123709823811791),(1746,162181455118376),(1748,1288072927291637782),(1750,891425031574052344718489354278),(1752,1675403390463221812),(1753,117276946601783268303298598),(1755,1085491220019675281),(1756,1288112512663248928),(1758,111829881547431942942285874),(1759,981897980947316763),(1761,1612416770911297606),(1762,1639371844329496620),(1763,96768432914478),(1764,936862535235256395),(1765,1121523314164433063),(1767,1010267275345448851108805279782),(1768,10551947481162623344672),(1769,123709018054801),(1770,123708950945937),(1771,234214121812410383),(1773,123709823328401),(1774,1116992773615460380),(1775,10551929466763845304337),(1776,103916399558813),(1777,96768164479022),(1778,3288653839),(1779,91277847448039477437923375),(1782,23878461900911795373342735),(1783,27203745788116975902408719),(1784,1121528813870096557),(1786,10552519497145680920590),(1787,355816809846669344),(1788,792375319070627035314632597536),(1789,842269349196734606),(1791,1504245711217672239),(1792,824254950418817166),(1793,136905573703833),(1795,1085466478122467473),(1796,132503232192657),(1798,12618469225971206258775),(1803,1080983767806246939),(1804,33853944681715447718035462),(1805,1040432681274703918),(1806,12765664862997775466555),(1807,113259563843727),(1809,136905372786872),(1810,981902378725490711),(1813,100954161428942389411168270),(1815,981886985562406939),(1816,66498483964537087903039633),(1818,1504246261309030447),(1819,252556090431464459462022324230),(1820,1117024661197946937),(1823,1121498023584923801),(1824,136903493329049),(1826,1117005969499996217),(1827,132503232192687),(1829,111829881506892948957519927),(1831,1288061931168702478),(1832,8855491099955487432747),(1834,927843781712404495),(1836,837755302261776400),(1837,117657945956491),(1840,708163969013839111175342243872),(1841,117657945514073),(1842,1080977167783157775),(1843,28110587807869520008265734),(1845,1288149352677900302),(1846,14631256091),(1847,64987511238522682488291475),(1848,36271648864101102483046444),(1849,14757908699015465558034),(1851,128655343083563),(1852,12618036865563303231567),(1854,932341341542989970),(1857,1040455771018895529),(1859,517946396431958042),(1860,7896044216647773003834),(1861,123705595469969),(1863,8855274878243026100282),(1864,1950106471165780006),(1866,842273747645841542),(1867,74962256293718160435437736),(1868,8486466127797655748697),(1870,123159664599129),(1871,1292580925569687590),(1873,15052930516600733884422),(1874,584378731421040985658298343599),(1877,8633913992243559088167),(1878,968376736571383955),(1883,6899911046515867697290),(1884,554660008236408864685138469000),(1885,1360149213027319846),(1886,10201538617),(1887,32038452901873012317683722),(1888,70730204160208885702017159),(1890,569508639874179046496250413171),(1891,9187564043226247192749),(1892,517964540790104090),(1893,15827824379233628250182),(1895,11544100917),(1897,12765664862997775466522),(1898,9150638968851158327395),(1899,72844680538322124993282214),(1901,15033630753),(1902,75263565195218960382132368),(1903,12415533088),(1904,136904767307808),(1905,424),(1906,59487983428382150590640564383324520527),(1907,927827290380279867),(1908,8634004010904221769771),(1909,104576326629737570555781179),(1910,124528251687765581783891993),(1914,15975961310915394396174),(1918,1630361895557537869),(1919,1612345298024603689),(1922,8634112156672665083962),(1923,544988887064903712),(1925,1932087675817869326),(1930,8671010164368804798598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c40e80df165d 0x178c21d804a80ef 0x19641e383c50c4a 0x277c1b089ff0cae) (w 0x1c941e582a500ee 0x1adc2e38bf117ca 0x152422f84d90d66 0x217405e803f000a)) (q (w 0x16c026807900a2 0x68a025c42f0996 0x1b8429180778206 0x1e4025807d8f46) (w 0x21c2025c05b009a 0x1e8c370808396aa 0x229c02d804d00f2 0x2062025c0bd0096))) (q (q (w 0xe1c40d8b2f123a 0xf1c26587a30dc2 0x64c23e880b1b42 0x5dc0ac80bd085e) (w 0x2174359804b00aa 0x189c210404d80a2 0x1b646488cd10ed6 0x21ac4368d3d10be)) (q (w 0x1efc08c811318d6 0x1a5442f405b8f26 0x5dc0ac8d3d107e 0x12c0bd8be50dc6) (w 0x14442e86b3017a 0x179c751891c8127 0x21ec13881ed0db2 0x2132059c3e910fe)))) (q (q (q (w 0x444059887d1456 0x684009805b0126 0x31f450686e10f62 0x152422f84cb0f46) (w 0x21740bb8159007e 0x5ec359804d00a2 0x2c4a026c0bd0096 0x12c026805182ee)) (q (w 0x16e171832e809b 0x21c2028c0510095 0x1440ac8093908a 0x10bc026891f114e) (w 0x12e05e804b00aa 0x1c9c2f181e71979 0x13cc468404d8d52 0x14c42958ae480a3))) (q (q (w 0x259c34b88ff15be 0x1562e987a11dc6 0x2ae2059c07900ed 0x1024242830d04ce) (w 0x3c1c47b866d1b12 0x5e446b40b98376 0x231c1718752817b 0x261c71540df8656)) (q (w 0x4d6575846a81f7 0x2c4c0dd81551181 0x99412041778816 0x5ee20d8cf30c26) (w 0x3b8a0c4c201195d 0x30820c6ccbd1236 0x1234051890b130e 0x2b7c5c44193914e))))) (q (q (q (q (w 0x8741cb8a048357 0x1aac20489850f96 0x110c73341d38ba6 0x1974195420787ea) (w 0x10ca132c34d0d36 0x266c2da42718ff2 0x2a7c45a42fd88be 0x22d454f888486c3)) (q (w 0x20f40d9861906cf 0x9845ab43879972 0x12740b1873d042e 0x21542e289850b5a) (w 0x202c17e8413039a 0x2214191838700f2 0x186473688b50c7a 0x58e65c883d0366))) (q (q (w 0xbf6100809914e9 0x11ec1f88b3913e9 0x1e401c89131016 0x68408188971336) (w 0x39b40db88f1178a 0x22d431e8619110a 0x1aba1c3c7a30dc2 0xb741c343cb88de)) (q (w 0xf2c66988a6870f 0x79c2f185d102c6 0xb1448d897d0cb2 0xe1c4118ee30976) (w 0xe1e16e88cb0c32 0xd842b281a70b61 0x32b4046879914fa 0x217445a8885112e)))) (q (q (q (w 0xf7e30c82dd070e 0x58c3d28d3b1045 0x22d430c888507be 0xe1c42e82dd11a2) (w 0x21cc0c3882882c7 0x20f45008186870f 0x25453a4187912e 0xf7e0868806812b)) (q (w 0x21cc43d8d47095d 0x1ad409f440b90ee 0xe0a012c2dd004a 0xd02210c663164a) (w 0x312c62c82a11646 0x24c41a081ff000a 0x103a217c1ff004a 0xe6441e819f06aa))) (q (q (w 0xf3c5888dee8877 0x10ec4424449895e 0x1d1c38389850812 0xa9400685d317ca) (w 0x10bc09181030542 0x16240ff80251262 0x228a012c42f0246 0xc9c506442f9856)) (q (w 0x284c2e143278e7a 0x331443f82e1032a 0x10ee021870a832b 0x1cf47438a9f0732) (w 0x115e1a3834905c2 0xffc007856909fd 0x50c0a085a70fd6 0x10439a86f512c6)))))) (q (q (q (q (q (w 0x6d4513832b0e5e 0x5ac096432b8216 0x255c2d387eb001e 0x1b844b18143033e) (w 0x3e08581b50dea 0x5ac2b4865d0b15 0x1ca436583bd05d6 0x140407486ed0dde)) (q (w 0x5042018011018e 0x4618281b50286 0x15a41fe80df1439 0x169c3f5816b002a) (w 0x1bf43d4819f12ae 0xc1400886f30dee 0x1cd41a7869d065a 0x42c195800f0fde))) (q (q (w 0x2ca2007c545036a 0x14ac20a401184d2 0x133426787a70a62 0x1e2437083cf1006) (w 0x1e8a063c7a30f2e 0x21b206fc3cf1e16 0x100473840ab8156 0x293c1dd8b2d060e)) (q (w 0x29ca074c7470f42 0x2f8a096ce230632 0x241c37d41418b46 0x50e370896303fa) (w 0x1204234843f0d2d 0x292a0dac7a30eea 0xc0c33142698592 0x2172164c2e706a2)))) (q (q (q (w 0xf4c23642e7934a 0x287c23542eb8116 0x1b3c08e430596ee 0x2504478808b023b) (w 0x14f44c7432b83fa 0x1b840fe8d9d0dfe 0x84415d434f8f46 0xf444a883970732)) (q (w 0x20b442e4351969a 0x8141f585e0877b 0xfae3678760840b 0x16921ffc9db10b9) (w 0x89e15082a3044e 0x2662200c99d1c69 0x272425f44039a66 0x12fe08187c8882b))) (q (q (w 0x18a14cc29910b9 0xac29040638d06 0x13ae4f983dd0057 0x38c2279c09910b9) (w 0x2a4429183c501c6 0x2452075c12101d6 0x2b741b286a91342 0xb1442e4121824e)) (q (w 0x14061568cb489ff 0x141e5068b0313c9 0x142e36887670849 0x1e8448689f9069d) (w 0x22c5cc434f8ba6 0x1e4755832e8a8b 0x15665f284330e6e 0x24722bac1671419))))) (q (q (q (q (w 0x33422bdc015002e 0xcba2c4c0470092 0xb84197458b8232 0xa2610b82888b47) (w 0x179e089851515c1 0x21722fec2bf10b9 0x31442e4247848e 0xd540de8572818b)) (q (w 0x1d5c48886db0f36 0x1bf421f87470eba 0x43420e88f11246 0x1d1c46d8476837b) (w 0x23c40de86fd0732 0x14bc29c810d1db6 0xd561cc8d6a837b 0x217220ec399149d))) (q (q (w 0x1d34363429b8536 0x1e14132851888ef 0x3b2a132c8f90dba 0x682229cbb308a6) (w 0x110c258452f8b12 0x1e241fa80170082 0x348c5068433153a 0x254c34f88a90f46)) (q (w 0x2a741038bfa8963 0x28342198041002e 0x146c3d187890a32 0x1e8c63787891116) (w 0x223413888b6802f 0x1d443aa4017802e 0x1e242c683f515b6 0x81e3d18a9d17f6)))) (q (q (q (w 0x217228ccba510b9 0x12406f451b96b2 0x39e40a480870342 0x1e144b38adf090a) (w 0x2a745fd81170e0e 0x31bc5f28c7d1dc6 0x2c9c0f94485879e 0x14e647e88a883e7)) (q (w 0x25ac7698bab0341 0x15ce3d187970dc2 0x197669583af10b1 0x168a338c7451d2d) (w 0x2b7c55545a38232 0x1a46573848b079e 0x1a564348ddf1031 0x1b6234fc53308a5))) (q (q (w 0x2a6c5c446af822e 0x81e103864d12d6 0x1bb608c848510c1 0x5220efc2bf03bd) (w 0xf3c045894715be 0x1e84553889515ce 0x14cc3d187750ba6 0x10cc50680410a62)) (q (w 0x22340bc88c4857f 0x179c0d58ae68ddf 0xafc44a848b0a2a 0x1dd42e987a1154e) (w 0x253a0d5c5330f46 0x1bb400b42bf8cf2 0x107c5658c20802f 0x122c3488adf1622))))))) (q (q (q (q (q (q (w 0x1a4657383cf11c2 0x2fea376cca90291 0x2da444246f38926 0x2a7a37ac8b510e2) (w 0x217c7178207089a 0x11363d1879710ce 0x4643b1864d0a71 0x229c3d186e1089a)) (q (w 0x14e63b18bf6889b 0x26ba37bc22717c5 0xd343e246fb8a66 0x36943f0470b8232) (w 0x1dd42f38b888e53 0x1cbe74f8b548bcf 0x1cd61478c1b0519 0x1bda3a6c5ff0b01))) (q (q (w 0x154a37bc2010282 0x1bda230c69708c2 0x28340d0810300f2 0x22122a9c7a30dc2) (w 0x1d4e45a855302da 0x1d5e37f8d9d0b41 0x21c21a8c2e106a1 0x283423088dd0286)) (q (w 0x50e3d186e10342 0x1e4c3fd8e6d1182 0x6c39844618ea6 0x217404683668ecf) (w 0xe5c38681f486cf 0x2e6c38b85ef0cf6 0x1b2c36787bd0eba 0x17be15480190db2)))) (q (q (q (w 0x1b5c212801b1bfd 0xa3c1be85bd0ebe 0x325c230836686fb 0x207c4384367916a) (w 0x17142018870884b 0x217437b890d084a 0x2a7c416810300f2 0xd9c442816d121a)) (q (w 0x1e9425d85b4884b 0xd9c2128461834e 0x1df437a84d6884b 0x165424e84f50006) (w 0x1bdc468841b17e6 0x40c03c808b10ba 0x5b44868a9f1ba2 0x1fec37081fd110a))) (q (q (w 0x109416e87930f46 0x374a1b3c36708c2 0xd9c45a44258976 0x16f670f891486cf) (w 0x3b2408984231da5 0x2140448c01114e 0x243454f87970206 0x11e2211c16d0f46)) (q (w 0x3b4c209820717d6 0x21403f8c01114e 0x2a7c3fd810300f2 0x5b42e48793121a) (w 0x154c41c885c8e1b 0x22123afc3671b7e 0xd9c3a9885d0e1a 0x32e4414476b8ebe))))) (q (q (q (q (w 0x220c083876f101e 0x217421187a30f12 0x1ac445384cd0ea6 0x1d7c1b3860f0ed6) (w 0x1d4e0a288a68d63 0x2432358c6b10d71 0x229a2efc8850bbe 0x225c2ef875f8dea)) (q (w 0xd9c35887a30dc2 0x1e1470684748bbf 0x2a4c380841308fe 0x13340b6894105a2) (w 0x1b0c1cc8d5c85a3 0x86636586d70432 0xba617487ad0e59 0xd9c44b44758606))) (q (q (w 0x26c2db89a686cf 0x32cc17c800a8d63 0xeec08182a51312 0x1b0e100874f034a) (w 0x1e7c15281b113b5 0x1ac400541b192fa 0x5141b346b18072 0x1c3c0ed87b88e03)) (q (w 0x159c2b4849509b6 0x1a6c34e85a70a6e 0x76e46e87911182 0x6c40f281030281) (w 0x76c2548c8711de 0x1b0c41187a90fe2 0xe43498345188a 0x18f42e482fd0402)))) (q (q (q (w 0x11d45674141914e 0x104c0b68a99093a 0x34ec41184ad08f2 0x1724191800100f2) (w 0x1c040a0885d11a2 0x177c1b382dd110a 0x18742e283388003 0x230438588708283)) (q (w 0x6c60b688dd0f22 0x5040edcb851079 0x1bf41a681191dda 0x6c446e86f510e2) (w 0x1c044428001114e 0x12a40d841418bbe 0x1c0445388850282 0x600083670bbe))) (q (q (w 0x11ec0f3807913a5 0x139435841418bc2 0x445a41b187ca 0x6cc0ed8c968003) (w 0x600081db9626 0x5b41de816d0aa5 0xd9e2a9885c8673 0xd9a1dec16d1059)) (q (w 0x36743694475905a 0xe5c02182b7092b 0x37dc54f890d0732 0x2354170873d0f06) (w 0x1bfa26dc16d10de 0x50a1a7c34f0a82 0x50e0b687a30f2e 0x225a272c2b705ad)))))) (q (q (q (q (q (w 0x235a19cc8850672 0x13941e845a78002 0x21c2272c39910e2 0x21c04584e51332) (w 0x5b426d85a7153e 0x225c0008339110a 0x125c4a444db916a 0x19343a944e58572)) (q (w 0x1bda2efc45f0b92 0x66c280885d0132 0x139440785df0206 0x229a2efc8830ba6) (w 0x40c0428c01040e 0x28340d0869b90ba 0x1e8c37085df0aa6 0x21d22efc45f0b92))) (q (q (w 0x177c43c46b1828a 0x70c6b445df90fe 0x21741a2820118f6 0x21fc407810701a2) (w 0x171c31089a68d87 0x188664c86710132 0x21744ad8cb91b29 0x177c43f86c30c42)) (q (w 0x177e26d800110ee 0x2a7c48685530d35 0x18860b6845f0b92 0x1e437e8db90ded) (w 0x5b41dd83b90e8e 0x1bfe11d8d6a8d37 0xab421183530732 0x1c9442e8935194e)))) (q (q (q (w 0x17245f285530e9e 0x108e0b6832308be 0x23720e6c1cd175d 0x136c2ef88d70846) (w 0x652211c8b50002 0x136c000886d1c72 0x190443c41958846 0x11322efc8831936)) (q (w 0x136c22f85c9028a 0x1ac42ef47018846 0x21945bd87528bbf 0x1c0445988af1152) (w 0x1c0621184db0002 0x264c30e85650399 0x229c2668119037e 0x11ec0a28413078e))) (q (q (w 0x203c25580991932 0x326c677885d01a2 0x1c040ca88dd10be 0x21c20cac4db0846) (w 0x1c1c0a288a716d2 0x136c0ca81bf97ca 0x6560bb88b50846 0x19220e6c34f1219)) (q (w 0x2172074c48b01d2 0xce445a434f8dee 0x1f8408a8b268673 0xadc24e86d50f6a) (w 0x2d34677841b0566 0x217c64d887d07a2 0x7f439b874f1106 0x21c2211cbe50e0e))))) (q (q (q (q (w 0x1b643bf84d70232 0x2fcc2ca849d09ea 0x243404588d10836 0x7f4211816d153e) (w 0x1e8c3cb8be50e0e 0xb7419c88b5112e 0x108e0ca85c90b4e 0x300445381131395)) (q (w 0xd4c1ab83990206 0x24ec0448085121a 0x21744ad8cf5055a 0x22140b688dd0aa6) (w 0x22d4211800111ae 0x136e2ef887e89af 0x13d6433898b0c81 0x127445386d51501))) (q (q (w 0x203c64c8413028a 0x217439b82b3056e 0x2f941e885ad01a2 0x326c43f8cef0bbe) (w 0x654000888310be 0x16a2000c4d70846 0x20cac1030232 0x626b8423037e)) (q (w 0x19ac0818c011c49 0x21dc4598865069a 0x621184d70002 0x6fe4078e8b1051) (w 0x2c4a000c1770001 0x6fe0d981b7037e 0x1bda211c2a51b3d 0xdf226bc2010b7a)))) (q (q (q (w 0x1dd40b481650bde 0x2f9439284330f46 0x6d441682a70552 0x174c3d08897120e) (w 0x2f94392874f124e 0x21c21becb711182 0x30cc12145a787a2 0x1c1c3ba86f08487)) (q (w 0xdf22d4cbe50f46 0xdf641687930faa 0x2c22074c7cb01d1 0x1d7450680cd0cf6) (w 0x1b4c36d8d7f0d96 0x22404283990faa 0xd4c1ab84910926 0x8b42808cf50f26))) (q (q (w 0x122c116449192b6 0xe5c15b8728845b 0x35fc53b45bd8732 0x45c15482a70172) (w 0x234138882d1276 0x9c629981790a66 0x10cc15982b71bd9 0x107407445df9bee)) (q (w 0x46413240e98e8e 0x20ac1ac81b884cb 0xaac49c8843170a 0x6e665b84bb1022) (w 0x220ec2e31bdd 0x4643e4467b8d66 0x36dc3d246d58e0a 0x23403446f7834e)))))))) (q (q (q (q (q (q (q (w 0xd1463d885d112e 0x26142d686e1054a 0x21c2380c5c50f46 0x1b8c6ee815f0f66) (w 0x22142e28be50b5a 0x2302387c7010e17 0x174c3d088dd0a52 0x19ec2e38ad7114e)) (q (w 0x1d4e57e885c8e5b 0x225c46b8ae71181 0x15f439685d30f42 0x325c2b280010e1e) (w 0x147e28f89d68e1f 0x1cb64d3805f13b5 0x28421a82c514fd 0x158c5a5872d00b2))) (q (q (w 0x2bf431581590a3e 0x1662e382050aa6 0x84400c8b2703e9 0x274c0b481651286) (w 0xdf423a808d0be2 0x2f9439283230b92 0x2e0c3964019912e 0x147c44585630826)) (q (w 0x80402c8159078e 0x6442e855315fa 0x171c31e854911ba 0x1e8c3ba80010e1e) (w 0x344c1f640598cf6 0x49442e834515fa 0x29bc2f188dd0032 0x15242e987e900b2)))) (q (q (q (w 0x19ec44285c70c7a 0x1bac58040198002 0x171c00c8ad70bee 0xb840c540198cf6) (w 0x166441886f10a6 0x16a21becb4d10e1 0xd444384435891a 0x5a40b285ee86a3)) (q (w 0x17c44e9882d036a 0x241c21a8351011a 0x1b742e987a10e8e 0x169c5f2872518fa) (w 0x234446e88851182 0x6431e85c9112e 0x12341a845a98cf6 0x174c3a382711e0e))) (q (q (w 0x22144608c7d0dba 0x16a4453889711ba 0x662e4863d0032 0xab407487210515) (w 0x22fc46a8779011a 0x9c642e88951106 0x21cc43c822d10fd 0x23342f789d2845b)) (q (w 0x6d40b48165055a 0x11d42f889071276 0x2f9439285c9011a 0x2242145c5d30f42) (w 0x1402145c28b0922 0x8b414588bb1aae 0x1724338885d04e2 0x8b600c867b0b8e))))) (q (q (q (q (w 0x1c546bf882d0fc1 0xe5c08a82110da6 0x2d343358bff0732 0x21b471c80ab07a2) (w 0x1b742e987471122 0x290c56f40ab98fa 0x6145724271888e 0x5e427c82710e16)) (q (w 0x42a4890715ce 0x174c3e587a10b8e 0x19ec05587a30eea 0xb842de42718b92) (w 0x21842a58d890776 0x174c3a382711c8a 0x17240558c7d0dba 0xa2e2de8b4c84e3))) (q (q (w 0x1c1467783d105c2 0x2214055827110ce 0x31f43a386dd11ba 0x172400c822d0ba6) (w 0x8e41c0401982ee 0x353438c81f48157 0x2a116c0890f5a 0x9c65b9804b09d2)) (q (w 0x8b649d822d1309 0xf1c0ac89fd0ac5 0x12c57e855308e6 0x215a1a8c7a30f12) (w 0xd5c1a9822d1c6e 0xff4572422d8476 0x8b422187f3024a 0x348c28b8117098e)))) (q (q (q (w 0x21740a083c71622 0x11fc2b288d106a2 0x17242998f070a52 0x2f94392874f0a92) (w 0x1e242e987e90f42 0x237444283230f46 0x171c00c8271114e 0x50646080010cf6)) (q (w 0x19b4133867d0c01 0x2fec1e88b4d11ee 0x21e4358885f1936 0x994438422d8b92) (w 0x5144538c7d0a66 0x9c436a886684e3 0x5041168145114e 0x18f446e8be50e9e))) (q (q (w 0x131c28b422d8032 0x124c23d8ae5078e 0x14a42998ca908fe 0x1e242e987a11e0e) (w 0xbdc5c982718f46 0x3c1c2a48b0f09e2 0x264280885c85ef 0xd4c40682f700f2)) (q (w 0x99443684f509ca 0x9962e98c7d0a66 0x219c38282e11501 0x50426d88dd04ca) (w 0x25dc4538c7d0dba 0x19ec2e38001045a 0x1c9c00540198032 0x325c00c41418402)))))) (q (q (q (q (q (w 0xe6c193814a8033 0x52e2e9874702be 0x6600080190995 0x2832116c1150345) (w 0x1c02132c4330a8a 0xbde00080190af2 0x16bc29184d905bd 0x1ba442e4327824e)) (q (w 0x40c0d18cb70016 0x264464584d90a46 0xd6420482a50b5e 0x171c1028327107a) (w 0x20ea102c7a30dc2 0x21cc40780810b06 0x2172193c7a30eea 0xd4603c8cb719b2))) (q (q (w 0x135c23581b910b9 0xd4421981030a2a 0x12ec3258651064e 0x1e8c3ba85af08fe) (w 0x2e140af88548373 0x225c442883d08ea 0x178c0dc866d06b2 0xbdc10288a714de)) (q (w 0x642e388dd190e 0x14020dcc0010cf6 0x307a102c87f1caa 0x1b840d189c302aa) (w 0x281c49342f78f46 0x21741028b710342 0x1b8439281b90ce2 0x174c3d18be50e8e)))) (q (q (q (w 0x4265867b0b8e 0x1bdc64389fa8373 0x21fc72a8576864f 0x234774807486a3) (w 0x1c941a88735032e 0x1d14306407597ca 0x19c442e807503ce 0x19ec00083270b8e)) (q (w 0x426581b90032 0x321c4fd89ec80eb 0x6403a867b0373 0x17441143278002) (w 0x2a821a8cbe50e4a 0x33d42e283510956 0x217400088d70032 0x19ec03a85c70ce2))) (q (q (w 0x12ac4114327864e 0x2c4c2bc81b70b66 0x400c8327034e 0x1d600084cb00ea) (w 0x10cc506841d10e5 0xc9e0c287c90f6a 0x1662e2837d00b1 0xd34193861f0fed)) (q (w 0x1642bc887111ba 0x174c5f287470dc6 0x1d400c80010a92 0x202cc0010996) (w 0x16400c867b0372 0x1d603a88708033 0x2214335834d11b9 0x25dc45380750232))))) (q (q (q (q (w 0x19ec02c85c70032 0x60bb80010996 0x2cd200ccb87009d 0xe6c2bf40599676) (w 0x1e46cf885c80eb 0x5b454f83091d0e 0x6e65f286e305c2 0xd02184c40d009d)) (q (w 0x26b40f38de51dbe 0x31f43d88527078e 0x44c21f8baa864f 0xd460098ec91c3a) (w 0x2b9c483853d1259 0x32021c0c48b02f2 0x11f401f8413093a 0x1e422f827f138a))) (q (q (w 0x107637f88c287fb 0xf441a68cef0515 0x1d1c462886905c2 0xa2e63e86dd0ba6) (w 0x2174162862b0541 0x2a7c6e880791216 0x225c45a87a30dc2 0x22d2150c88511ba)) (q (w 0x221415088970286 0x64c41141439182 0x13c3158019012a 0x50e35981428033) (w 0xe640218df90929 0x21c45a689e1072e 0x1a7c45383090b4e 0x22d47368e6b121a)))) (q (q (q (w 0x1e8c37085d30e8e 0x2f943718c7d0dba 0x237444281938d66 0x50e0a188c10002) (w 0x1f2c1c08193112d 0x237446b85d30f42 0x4442860f1196 0x225a0a1c8c10286)) (q (w 0x664658b6f0032 0x24ec3e182a70c59 0x64e416808d1afe 0x64c44b84ad14a1) (w 0x334441184410826 0x217473b81071922 0x18f4027800d0032 0x1efc46588d10b76))) (q (q (w 0x1dfc26a40198f26 0x44427b86db0372 0x19841cb839903ce 0xa943da8a810cca) (w 0xd345a68bff0bda 0x6443885a705c2 0x1d3c39b87b10fae 0x23445f285bb18fa)) (q (w 0x50c44288cb11ba 0x2b7457b40198002 0x48c01841938f22 0x225c41e80970066) (w 0x64c34e817906b2 0xc666f88dd009e 0x199409281030a49 0x21c4170834d0f6a))))))) (q (q (q (q (q (q (w 0x208c0f383c70062 0x337c272825914ce 0x237446888d70b76 0x1ec42e987e91196) (w 0x221400c8c7d0fae 0x6646081430002 0xddc30a8dc519a1 0x1b6c3e387e50d02)) (q (w 0x31f43eb83970732 0x86c108818c8063 0x16ec2d684090062 0x4c02286d6812f) (w 0xddc50681a119a2 0x1f9434082e506f2 0xe5c1cc86db03ba 0x31f43eb87a30dc2))) (q (q (w 0x1b5c03d81a08287 0x10140848105081e 0x4260ee86d30576 0xad40c9c1551045) (w 0x41c21288228373 0xd6420481b90212 0xe5c1cc8b85107a 0x1d1c442863d0b8a)) (q (w 0x4263d186e10ba6 0x1d414180431d7d 0x20f45c2885500d2 0x26141a9835906ae) (w 0x1e8c37081090b5a 0x6446e860f110a 0x62c172805080d3 0x20f45c2885502be)))) (q (q (q (w 0x16b41a9835906ae 0x22145f286e30212 0x14646e801900d2 0x320c324826b0889) (w 0x17941a98357075e 0x1d421d8e4e80d3 0x90a084c7a30dc2 0x984021801305ca)) (q (w 0x28e4727818b0506 0x1b8c3d186e100ea 0x3440c9418b97ca 0x174c3e585c500d2) (w 0x1a630788d71196 0x20f44118e8b10a9 0x26141ac82b90316 0x6430780690b5a))) (q (q (w 0x235c442800111ba 0x17424c406980a2 0x189c1fa81f1105a 0x19243bd87171afe) (w 0x1b6c38486d31906 0x1f2c1a68357075e 0x235c5f287250ba6 0xe641cb801d11a2)) (q (w 0x189c321405d910a 0xfdc3ae418b9dfa 0x1b246858b4909f6 0x1fa41cb805d0812) (w 0x299c12c88850ba6 0x1ec446588d10b76 0x338a02ec8d718fa 0x33d41a983570566))))) (q (q (q (q (w 0x1742d68985169a 0x964533801d0316 0x337c03488d10b76 0x1ec43df88cb11ae) (w 0x31f43c987470f96 0x642cf80010ba6 0x217200cc05111ba 0x464335401d8546)) (q (w 0x176315834080a3 0x1a600c84cb1cd9 0xb5a0c5c12b009d 0x37dc04382b70566) (w 0x1ec6ce837e8327 0x6e65068be501a2 0x1e0a10cc07b0431 0xd1416a84090846))) (q (q (w 0x13c02e862b18c2 0xd5c0f889ac80bb 0x24aa0f8cd0b079e 0x320436683f1007e) (w 0x117c13f803907fa 0xc2441c42a180f2 0x2834081805d10ba 0x3040108e0680bb)) (q (w 0x11fc0e4803300d6 0x44c29b82191046 0x215402e88a703f6 0x58c460804f035e) (w 0x22d454f801300f2 0x1b842e987a10e8e 0x8650681030f46 0x40c45a8327153d)))) (q (q (q (w 0x8446b88cb141a 0x64034888511ba 0x36c42ca40338002 0x10842df81f1072e) (w 0x79c3d787e50e2e 0x26b453386d90d9e 0x20e444b8cd3010e 0x362c19188cb116a)) (q (w 0x8644608823039e 0x229c0fd81130df6 0x6401088d70066 0x221445a8a9f0026) (w 0x1b842e987e90e8e 0x31f43d887a30f2e 0x28340818be50dc6 0x1a446e80011196))) (q (q (w 0x7342d888c08043 0xce45a889708de 0x30403680370789 0x72401984a1017e) (w 0x86441e882315b2 0x42c15288a710aa 0x169c37a814b0222 0x1b84081802110e2)) (q (w 0x283403c80130e8e 0x22d454f85d30f46 0x2214034801911ba 0x217200cc0190996) (w 0x1f7c40540218072 0x142a019c4a91816 0x3084236843d0092 0xe61628994806f)))))) (q (q (q (q (q (w 0x40c2938ad90d19 0xf1202ece6d033e 0x45c296406993e6 0x200c1e784cf095e) (w 0x1e5c3c487750dc2 0x12bc459406b8f46 0x110c321406d9192 0x325c00c40bf8c4e)) (q (w 0x37c24384668183 0x1d720d7c3cf0aaa 0x3a2c58940bf817e 0x6cc0db8823107a) (w 0x6606080190367 0x3062fa84bd11a5 0x30451782a51dc1 0x20e2060c0190bea))) (q (q (w 0x28bc162885d1cda 0x9e40578190836f 0x283430d86bb02b2 0x29cc08183190a1a) (w 0x1b844f385231c46 0x6448084b90f46 0x73626688b4815f 0x1f5c53986790cbe)) (q (w 0x229c37585b918fa 0x17d406081b7015e 0xea432d40af8032 0x6de34281388183) (w 0x208a0f8c0c10031 0x1bf43b68d350de2 0x2d041dd885d0e8e 0x388c1a282cf054a)))) (q (q (q (w 0x86433386ea8433 0x7c423f85f514e6 0x1a8a0f8c019015e 0xa940f286851dbe) (w 0x17d413b8a2f04d2 0x8660f88019015e 0x7c410c88eb0971 0x64a057c019015e)) (q (w 0x15c20f8ca9f0026 0xeea10cc79d036a 0x22c0d14269856e 0x39b40f88a0c84f3) (w 0x225c44288b510e2 0x2be057833911ae 0x9a20f8ce8f10e5 0x22c11642698692))) (q (q (w 0xa8e08c85de845b 0x131415ac35f05dd 0x229c70086b90276 0x22c42e80c7027e) (w 0x20b408180791216 0x225c465890d153e 0x31e00c888502da 0x8cc0018e730f05)) (q (w 0x153c14f849d072e 0x217416e82c5195a 0x4c03c80871216 0x225c4868a9f1072) (w 0x31c442816d0646 0xfba063c8b5015e 0x172c293854707e6 0x7f42b381030026))))) (q (q (q (q (w 0x1a5c4868a9f12d6 0x1e8c24586e117f6 0x14443478b8711ae 0x22141de885d02da) (w 0x7f4365413f912e 0x1b842d083d3093a 0x2fec11586970836 0x21cc0f8887d0f46)) (q (w 0x2bc09f429f90f6 0x163209fc0c70032 0xd441e486d91712 0x159c02280130226) (w 0x38744868a9f12d6 0x183c442816d12d2 0xbbe3d187970f12 0x2e2437783cd0b19))) (q (q (w 0x4c08986d90eba 0x2a7c4b58567008a 0x5b44b48e1d121a 0x1e243cb82ef053e) (w 0x2bc09f88a70f46 0x14c4348413f818e 0x4fc45a429f914e 0x24342f38178827f)) (q (w 0x15a446b848b0f46 0x4fc16e42ef92d2 0x1b842e5832a827f 0x1e8c4868179093a) (w 0x9bc2b480870116 0x32b446b848b1102 0x2214191851102da 0xbbc44b426f912e)))) (q (q (q (w 0x4fc442826f114e 0x38040f240c7818e 0x31c45a413f8fb2 0x15c32b40c79182) (w 0xa941198d9884df 0x115c6fb89e10652 0x21c444b885d05c2 0x2a7c0b680791072)) (q (w 0x2f943718c7d0dba 0x31c3078885116a 0x7f43ab42ef85ba 0x2344438889714d6) (w 0x1e8c48686e10f2e 0xbbc184c8b5110a 0x148a063c8c1018e 0xcd4177ca73145a))) (q (q (w 0x303418cc9810d52 0x31a193c5f50b8e 0x1acc193432b8d66 0xc9c4748b66864f) (w 0x11da193c019018e 0x15942be8ae70b8a 0x192450187d28673 0x1da1bbc08d055a)) (q (w 0x11ac3bb85230e0e 0x1cb439d43798916 0xce41bc8079134e 0x2bf41e3851f132e) (w 0x642fd85c70402 0xde64cb80188673 0x21741bc848b06ed 0xcac06385e30672))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc5718e348673 0x235c24582ad1406 0x171c4ae885d011a 0xce6193832b0672) (w 0x234420b84470c2d 0x14ac298837b15ca 0x235c0bc86c715ce 0x174c3d087470a92)) (q (w 0xcac453847502be 0x31c19c87930f7e 0x132c44b8327110a 0x178c0c64327818e) (w 0xce655884328657 0x208c25c82c51d71 0x1e4005867f007a 0x20041f784350672))) (q (q (w 0x2c7455e8991170e 0xf600c80c7064e 0x3b14006840f0239 0x59408182a9054e) (w 0x17c449d874702d2 0x217404685d3105a 0xc8c2888991007a 0xf60638327110a)) (q (w 0x195219ccb891539 0xdc48e841303ce 0x159446583cf01be 0x45c0ac8b990672) (w 0x10cc0d081030226 0x1dd43708549036a 0x2c4436c40378f46 0x1a5c24084630672)))) (q (q (q (w 0x21c04587a30f12 0xce65c4848481bf 0xf3c56f8b110db2 0x22c04380df1196) (w 0x1e8c3c48775006e 0x31c442803d114e 0x33c36c4037864e 0x68c506808b1cce)) (q (w 0x3c14576853f043e 0xfc359854310fa 0x2e1c090800b1052 0x7c45fd86971322) (w 0x31f43eb87a30dc2 0x1dd43c487bf053e 0x1e4c42e84f90f42 0x1a5c5fd85d30f46))) (q (q (w 0x21ec43f81f1040a 0x273a01ec5490032 0x2bbc05f40cf86c6 0x24442a188c31692) (w 0xacc09088330d66 0x3a457384f9056e 0x264434788c50dde 0x174c3e587a10e8e)) (q (w 0x235c2458134817f 0x1e8c3ba84330206 0x1e8457388d681bf 0x99429f40e98ba6) (w 0x16ec576883d0b96 0x235c0bc812111a2 0x22c04386b301d2 0x1e4c3df899101be))))) (q (q (q (q (w 0xc9c01b803d017e 0xce205fc019018e 0x10cc0d081171732 0x37e3d186e1036a) (w 0xce40c2848100a9 0x1e241e78b1105b6 0x2a8c02a40e98f46 0x174c3d080e90916)) (q (w 0x22c04386d9079e 0x1e241e78b1101be 0x2fc45388cb0f46 0x31c2a48037007a) (w 0x140201bc897064e 0xdc265403d96e2 0x12fa01bc8c1018e 0x388c09682ef068a))) (q (q (w 0x156442801910e2 0x4646fb8da90cb9 0x171c43888970c1e 0x1b8436e86e316ce) (w 0x229c3d18c7d17ca 0x15600c888500aa 0x1b640a484811545 0x2c444a380870892)) (q (w 0x2d543b1822d0a62 0x217c00b83cf0232 0x174c3d0887b10e6 0x5e3d187890dc2) (w 0x2a040b2821311f5 0xb8408c87630b46 0x31f436e87a30dc2 0x2cac1308984817f)))) (q (q (q (w 0x63420f81eb1a0a 0x178c17f8b290c26 0x291c32c81e50c4a 0x9fc1628b59055e) (w 0x16443db40df8972 0x1c8c2a885f10552 0x37c42e8e5503da 0x1acc407887d1e0a)) (q (w 0x21ec439885f086a 0x31f43d8863d0d1e 0x8e419240df957a 0x232c59485bb012e) (w 0x234463e87d70f62 0x208c16282af0c4a 0x18f434786b310e2 0x8ec39188ca81d3))) (q (q (w 0x2174046887111a2 0x1acc06f843501d2 0x37e44b8b1d157a 0x5c44b80bf10e1) (w 0x1e4c3df80df114e 0xdc063801900aa 0x64c5cc81a0802f 0x1563d186e1045a)) (q (w 0x5a4044839905ad 0x9a41f4850119ea 0x2ada05fc5d30e8e 0x37e52c87330986) (w 0x862074cdb317fd 0x2b9c0c9805509f2 0x52c2e987a102f2 0x1563d186e1045a)))))) (q (q (q (q (q (w 0x235a090c03710e1 0x1562a4888500aa 0x225c06380170242 0x225c02a8870802f) (w 0x48626580c680ab 0x594197821303e5 0x642096c2e11a56 0x32a45c44135889e)) (q (w 0x64e34186a48293 0x22520cac1950865 0x65c40441b58b3a 0xc342f489ca832f) (w 0x1994330836b019a 0x31f43eb87b10706 0x8fc0818be50dc6 0xb8474385bb04c6))) (q (q (w 0x7ae50681151332 0x44402182630485 0x7c600989991d0e 0x18d20f9c5410de5) (w 0x68204cc4ad0132 0x1b84065830305d2 0x1e8c54c8acf141a 0x2c841fc856e8427)) (q (w 0x1b640b78257197a 0x276c17181e71902 0x1e842a4804b0ab2 0x9fc63e87b10ba6) (w 0x15ec03c8f050b12 0x117c43d887d0866 0x4441f583d682df 0x273210cc119022a)))) (q (q (q (w 0xcbc04482e305b2 0x87e63e86dd0866 0x11c13086d70e3d 0x4540cd87231306) (w 0x12455940478222 0x1a2024c0870342 0x1a61e283dd0056 0x21ec43b84af10e5)) (q (w 0x30a45da8e58810f 0x8fe3d186e1141a 0x225c46e85330179 0x90e2718836817b) (w 0x95e2d087511591 0x22d2132c14511d9 0x3292099c83d0266 0x123c115426584ca))) (q (q (w 0x208c44b8cd3116a 0x17fc51a429f91ae 0xabe254873f0b5e 0x2172162c5f910a9) (w 0x94c42e41f783ee 0x92e125885c84a7 0x2172128c25110b9 0x27442e41ff83fe)) (q (w 0x80e101885c813b 0x217204fc27f013d 0x9fc16542c38586 0x93e127885c8597) (w 0x2172100c20110b9 0xa5442e4297852e 0x26e04d885c852b 0x2172149c29310b9))))) (q (q (q (q (w 0x7e442e40918122 0xb06160885c83f3 0x217215ec2bd10b9 0x92442e42918522) (w 0xb6e4d9885c8493 0x2172104c27f0411 0x1f0442e42e98f3e 0xc9e3e6885c8607)) (q (w 0x21721bbcba910b9 0x30f442e4379976e 0xe0655a885c86ff 0x21721c1cc6110b9) (w 0x9fc5a343a998da 0xf26687885c877b 0x21721e6c9a710b9 0x30c442e43dd9976))) (q (q (w 0xfce4ae885c87df 0x2172202cdfb10b9 0x3a9442e440f9d2e 0xf5613f83d4882f) (w 0x21720a6c14d10b9 0x19fc42e441f8c76 0x108e13f88048843 0x2172212c97d10b9)) (q (w 0x2e8c42e443b9926 0x10fe628885c887b 0x217209dc13b10b9 0x1e1c42e44438f2a) (w 0x112675b885c888b 0x217222bc98910b9 0x175442e4463991e 0x396072885c88cf)))) (q (q (q (w 0x2172235cd7510b9 0x34a442e446d8ffe 0x11d676b885c88e7 0x217223bc9b110b9) (w 0x391c42e447d9cfa 0x12165d6885c8903 0x217213fc27f06b5 0x3c5442e435b89fa)) (q (w 0x1c6038885c890f 0x2172248c6f910b9 0x1a4c42e44938c46 0x12fe42d885c8933) (w 0x2172263c62b10b9 0x3d442e44d5977e 0x136e6b7885c81eb 0x2172271cb4110b9))) (q (q (w 0x2c6442e44e994e2 0x77e0ef885c89e3 0x217227ac99f10b9 0x69442e44f78bba) (w 0x13e64b8885c834b 0x217217ec2fd10b9 0x60c42e41898312 0x89e113885c8307)) (q (w 0x217227dc55910b9 0x9442e4095812a 0x5be0b7885c804b 0x217204cc09910b9) (w 0x2f2442e44d789ae 0x4fe09f885c89fb 0x2172067c0cf10b9 0xff442e42a18542))))))) (q (q (q (q (q (q (w 0x142e67c885c87fb 0x21720a0c14110b9 0x2e1c42e41b18362 0xe601c885c8a2b) (w 0x170228bc69b10b9 0x7228fc5b91c96 0x2c14658452583ce 0x51a295c6a90d4a)) (q (w 0x21ec4c189330086 0xab467a8269068e 0x174c3a3887f0dce 0x2f320a3cbe50e4a) (w 0x130c2e8896d0bc6 0x40c2938523078e 0x1ec45f28737065e 0x22416b452d98fa))) (q (q (w 0xe647358537810a 0x174c3a38ca704d2 0x14fe46b8be50e0e 0x51e30781470d66) (w 0x16d42d889050aad 0x39b40f88a0c8a83 0x7c65f287071cd6 0x148c39985051231)) (q (w 0x183c35981f08a87 0x5dc2a3c8850a8b 0x51e16e8177028e 0x15261a5810b0349) (w 0x7b40428d9d01d1 0x232c73588b5121a 0x1c9444285450d66 0xb745f287370e0e)))) (q (q (q (w 0x10a420b865681d3 0x298220bc62f093e 0x20f43c5834b021e 0x13fc04c410f8266) (w 0x4ce64b80e88133 0x10a60e8874d155d 0x151658e8abd0789 0x20f41a584b512a9)) (q (w 0x203a25ac5d30e8e 0xc2c23f84bb0de2 0x208a2a5c873163a 0x6fc099449b8936) (w 0x171420141bf81d2 0x3a40d3842d037e 0x69c4d581470266 0xb740a3813301d2))) (q (q (w 0x1ca2099c67b01d3 0x2ffc1cc83970422 0x2f9439b85ad0812 0x514057414785c2) (w 0x183c0f841bf81d2 0x20bc72081e483e3 0x43e08788c08423 0x151a0f8c1f11109)) (q (w 0x6fc2264403992e 0x3a42e4832310ee 0x1c420dfc45f0a7e 0x256c67a8269068e) (w 0x6fa226c2e111ae 0x113444241bf992e 0x1a3c07485c90c1e 0x31f43eb85d30e8e))))) (q (q (q (q (w 0x100c64b844d8266 0x388c5bc8e3e8807 0x229c170810f0a7f 0x100c3598145110a) (w 0x3a2087c0e90266 0x5dc08786b3015e 0x151c35981be815f 0x388c3a783fa821f)) (q (w 0x221445a851f0fb6 0x51431c82a5114e 0x43c35986311512 0x2bc07481330646) (w 0x1acc22681f0821f 0x1a2c76f8d82837f 0x2a2415282c7097a 0x4cc08781bf04ee))) (q (q (w 0x325c05781e301d2 0x43e30287f4815f 0x12ec1a2849b0a8d 0x17d471182550b5e) (w 0x3a40df8133015e 0x1d8a057c2dd02ee 0x21fc43c811902de 0x229c0578be50e0e)) (q (w 0x2e3c1f3802a81d3 0x2c12184b48057 0xae025802b110a 0x8e44f440e981d2) (w 0x1b3416b812d0826 0x168c03c8169002a 0x1c1c08c8b550ec6 0x1e4c3df8be50e6e)))) (q (q (q (w 0x16ec3404133914e 0x5a409683470fba 0x4643b18a811afe 0xb845f287370e0e) (w 0x23440b7cc7d0fae 0x6fc08d84fa837f 0xac45380e905c2 0x6434780af0096)) (q (w 0xc8c02a88c08057 0x39b40f5402b8056 0x340df40559196 0x9a402a88a70266) (w 0x174c3a388d111ae 0xac00c868f015e 0x325c01580c7110a 0x15614588c88057))) (q (q (w 0x212a063c8e71189 0xd2c0a588330bf2 0xd1435240e9828e 0x1da42e285ad0d7a) (w 0x174c3a383230bf2 0x16ec3308679096a 0x235c1708c7d0fae 0x2bc468802b01d2)) (q (w 0x14ac305411b910a 0x223402a83450bbe 0xc8c06385bb028e 0x15663e87d705c2) (w 0x2d542d1801502dd 0x1cdc3838229114e 0x19e433284c317ca 0x1f5c46880550cc2)))))) (q (q (q (q (q (w 0x6434782e118fa 0x46e08d8885015e 0x19e4453890f0e65 0x6445a86611b7a) (w 0x31f43eb80e90b76 0xac08d82e111a2 0x224a015c885015e 0x1f5c17088a70546)) (q (w 0x8a400c40e998fa 0x199433084c30cf2 0x31f43eb805501d2 0x46c01588d105c2) (w 0x5dc46b8885015e 0x379c1d78bfe8057 0x232c17089eb03da 0xac02ac88511a2))) (q (q (w 0x2bc5f287250e6e 0x5a400a812c8057 0x4645aa8763002b 0x2832074c8a70b46) (w 0xb841978433002a 0x148c0818be50e6e 0x1a9433c896d0986 0x3a40a3834505c2)) (q (w 0xac2e488850002 0x65f287370e0e 0x600081b3192e 0x221446b80bf11a1) (w 0x234200ac0af0002 0x65c4f5402b815e 0x1c9400a802b07d2 0x444282e117ca)))) (q (q (q (w 0x1b8c00a88850766 0x60008be50e6e 0x2a00acbdd0b61 0x30e40e4806701d6) (w 0xf0c41185650942 0x1740dc8507077e 0x132c73688b51cd6 0x235c5f287070002)) (q (w 0x221425a814b10aa 0x229c26586f48057 0x1c1c00083230056 0x325c000812117ca) (w 0x1b942bc875e8057 0x17e40e585b50b62 0x4191814b10aa 0x2f94383802b110a))) (q (q (w 0x9b2000c885096a 0x17644b8823195a 0x348420a40bf9cda 0x40d9802a81d3) (w 0x8dc15389328003 0xc405583248057 0x1ec45f286e30b76 0x1f5c17087930f7e)) (q (w 0x14ba018c34918fa 0x1ee5f2870700f6 0x51a018c0311195 0xc43c987bf012e) (w 0x431e888511a2 0xc600c868f015e 0x2f94392873700aa 0xc40d98c97015e))))) (q (q (q (q (w 0x1cdc39280548063 0xc601880af17ca 0x1a9202ac5fd0f19 0x146c02a81e50d0a) (w 0xc22055c19313be 0x9bc23340eb8996 0x1540f2411b8a36 0x2b6418489df0e26)) (q (w 0x229c0818cc10996 0x1024028866b054a 0x221401880af0646 0x2ac000412d8002) (w 0x4b41a280eb0062 0x2bc19188c1096a 0xc644280190062 0x52c25a8b8510a9))) (q (q (w 0xc601888850002 0x1c8c01582a90a6d 0x234473b88cb1266 0x22140578be50e4a) (w 0x28f45b1402b8062 0x325c015403193be 0x2ac230802a8157 0x33342da402b8002)) (q (w 0x109c23c40ab8556 0x4b61a28e2281d7 0x42e48885028e 0x4ce0bb80190056) (w 0xa941678051114d 0x6401580010812 0x6409688850266 0x1460bb802b0002)))) (q (q (q (w 0xdc4152824d1045 0x1d1c21185c70812 0x4028812d0ba6 0x2bc00c83230056) (w 0x203c704824c825b 0x21e46b081c7036e 0x14421185c70bea 0x64191802b0002)) (q (w 0x1d6a099c12d015e 0x25140e282c70a7e 0x32443128c891182 0x29243c987bf0266) (w 0x14421185b9025a 0xac05780010646 0x240456940518032 0x4b40d385b1154a))) (q (q (w 0xac057801900a2 0xae43880018002 0xd141258a170811 0x33b4354813f03ca) (w 0x146003800b0252 0x142057c07906c1 0x107c359890f0c12 0x104c70e88b480a3)) (q (w 0x2bc02888a70d9a 0x1c3c987fb110a 0xac00c86b3019e 0x18fc0a1898480a3) (w 0x2a096c6130bd2 0x64003804b1322 0x3bfc0a141338056 0x14409986b8827f)))))))) (q (q (q (q (q (q (w 0x32f42dd812c8267 0xffc0f388d11196 0x1ec4347804b11ae 0x1ae43c987bf18fa) (w 0x221400386cd0826 0x4cc00c80510056 0xae40a48586825b 0x174c2cd87a11046)) (q (w 0x2f9438381a102d2 0x1e427988c111ae 0x221409988a7025a 0x11b2099c2dd025b) (w 0x259442a414789ea 0x3dc034414998e2 0x15940c7819103ae 0x3254029842b1102))) (q (q (w 0x19bc35340538826 0x49c1a0852314f6 0x352034c84106ca 0x130422a806903ae) (w 0x238c23c8bf91382 0x208c24b814900a6 0x221446088d7116a 0x51c15283a709e2)) (q (w 0x132c5478aad0016 0x640968133000e 0x161c15040538056 0x155424e80130a26) (w 0x39b445a8e6b141a 0x1c1c2e987a1114e 0x235c3d1879717ca 0x14c36684131182)))) (q (q (q (w 0xac00381330996 0x2212009c019025a 0x4b400984cb015e 0x16941af81408027) (w 0x33c1e68de304a6 0x275c51d40538402 0xae445881031a8e 0x121a034c87f101e)) (q (w 0x145c67440d5800e 0x92c05382a51162 0x1acc03c820103ca 0xd7c03480d5114e) (w 0x26c0a0834506ca 0x1c029807909e6 0x4c0158201019e 0x2dc0ab40d58032))) (q (q (w 0x12841b280f9016a 0x2d4472d85a509f2 0xf341ff8de30492 0x171c5f780cf069e) (w 0x34441140b58402 0x26c0a0834511ae 0x1c06a80b509e6 0x2de00c80130056)) (q (w 0xbc40f286730875 0x92472d836508e6 0x3561a783cd07fe 0x80416e84cb0362) (w 0x6405b80130056 0x40c0d28be481ef 0xbe42398457068a 0x80405b80f709fa))))) (q (q (q (q (w 0x4e0bb80130056 0x98415b83010211 0x1d44c2873d0b5a 0x3b8205bc15f0736) (w 0x246207bc2a507de 0xb7207cc90f136e 0x146009810f00a2 0x1434198833501cd)) (q (w 0x241430487330d52 0x157c2ae85af1b46 0x2c4c886cd0ac2 0x8435c804b07fe) (w 0x42600980cf00a2 0x20f2096c09b0015 0x10cc1b28133821a 0x1ec446588d1009a))) (q (q (w 0x4b44c888a718fa 0x6408480790d72 0x136028802b0042 0x6041e28b5102fd) (w 0x193c275800b1b46 0x1340288021155a 0x42600980190056 0x3da0a4ccdb1389)) (q (w 0x1b340a4814700be 0x132c54780210212 0xac026801900a2 0x84556800a80bf) (w 0x17e46a340f78136 0x2f9438384331bea 0x17c03c80f7015e 0xac02680510996)))) (q (q (q (w 0x136009810f0026 0x1460d1894119d1 0xeec41182b901ad 0x1bf4735405f8fe6) (w 0xd94034805f0e8e 0x13cc04d8141068a 0x1acc16e805300f2 0x229c012859f0032)) (q (w 0xac1008013028a 0x7442da4025809a 0x11c40a08365173e 0x2d43a984f30136) (w 0xac01280210b8e 0x1340098019003e 0x14e10080d4803f 0xbe428b834508e5))) (q (q (w 0x22d4411800b0572 0x14c279809b11ae 0x51400f84cb110a 0x94010804d0032) (w 0x43c009401f8056 0x2d141e24013803e 0x26dc1e2401f963a 0xd7c00f4025963a)) (q (w 0x2a026c4170276 0x26c0038053804a 0x54a02fc02b0026 0x1aa4345823101de) (w 0xd9459f8a1b023e 0x14d4005883d00d3 0x229c00388b505a2 0x1e4359841700be)))))) (q (q (q (w 0x33c026809b09e6 0x2214009802b0032 0x13340de8a40815f 0x17c03488a71062) (w 0x2214057800b1152 0x1e43598417000e 0x33c026809b09e6 0x17e009802b0032)) (q (w 0x27b45cf813d0789 0x17c25485b5163a 0x105c067804d09e6 0x13601580130032) (w 0x17e43c8e8917f5 0x171452686c11091 0x1a40eb805f01e6 0x158423d847f095a))) (q (w 0x9436683f10aba 0x12c0058c0b16c6 0x8400980190d72 0x3aa02fc02b009a) (w 0x13435c805f093e 0x84005405f8026 0xac02686b90096 0x15f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,220453289410566),(3,136903090692231),(7,299610809315756342266617364505),(8,34760565381062160053256230),(9,131955288391726),(10,75264487744117670359400608),(11,8265069188807417143328),(12,2031802),(14,93469629595694),(15,9187564028380088541299),(16,8634008573885799260206),(17,15906488491),(18,75264524570040276482154611),(19,614091105900306089425457766568),(20,14429577351),(21,1523894),(24,616566985978863333128791556303),(25,74962293200719308578742414),(26,963884132261617799),(27,1008919578712399904),(28,1085497266461089838),(30,113257281347616),(35,32040334510305875408936983),(36,100955857984391787460165643),(37,14698537099),(38,71032878336980755572703264),(39,1035928528602734689),(40,86446239567457099431804942),(41,616566985277769944941206749299),(42,9187564032779745599534),(43,1941675),(44,579425459663894030720105799722),(45,11437499269896189689875),(46,70730204155692637529309210),(47,569520125554963139806869438496),(48,109416420787237731149889578),(49,9187514493733734596722),(50,1121499123834839191),(51,936862535705043083),(52,75262384468473210578452595),(53,4464630036425815547983),(54,6937198172229634782358807857717270),(56,8486434621845811585070),(58,3959767069),(59,157240296472590),(61,481939038346027019),(62,118211593109518),(65,1288129554824822798),(67,6937153602761000625204830342168598),(71,1085496716705276043),(72,79724190720046),(73,100061396860954),(74,1085458779393286190),(75,7342529416892083051269769405071392),(76,1085481321864765486),(77,113809051181102),(78,113809051148334),(79,648596970684858415),(82,109412029908202684592807978),(83,96768433111086),(84,6789090952341408063631),(85,1085491215992234031),(87,69520872417637496057610272),(88,63173310847859545213141137),(89,157240297381920),(91,4169441574657540227101),(92,299615343193583924727434043448),(93,121509928083591),(94,9150666037726714454048),(95,70730204155715731568853024),(96,1121528813870252146),(98,8892172917275247042606),(99,8855491124144945102947),(103,9187316318854703898670),(104,7583760401),(110,14429872275),(111,7505108120034717823776222620835938),(112,1085481319381712967),(114,7896138809286270738478),(116,616566683415272453403711897744),(121,4462657536921223530864991035064458),(122,69823509827029155036119063),(124,5050914272049401294739863680213107),(125,8855491120853323202574),(126,465519862336850895076083253388),(127,1085481322938507406),(128,296761785104262134830914751935056557793395),(131,3154378769),(135,15101190177),(141,75264524637596469849096238),(142,25993897478173524536410118),(144,1008919578711834656),(146,113648177637759674756169784),(150,932325396812185646),(151,1121499123834781831),(152,117659959230615),(153,10201260055),(154,66498484158208914511577236),(155,1859771),(156,1121530463204581529),(159,59485386985285975114679059661636182048),(161,297140369993849804640953368608),(162,15503909071),(163,579418507159736078832201981998),(164,579425459663930110096941596806),(166,1085468126920122414),(167,815239503753166984),(170,15100780689),(174,15090724712026558668814),(177,8892366595151988449394),(187,33),(188,508960090113040416),(189,60149737269758787654810196241998233606),(190,119857237680263),(192,123709286916303),(193,61057284817148273964965934),(195,113259898921007),(196,9187564043223428407342),(197,8486470648441726771297),(198,517972787999858726),(202,1040445317067309070),(204,1117019163707097185),(206,50029926785038),(207,157232310468630),(208,157232310468622),(209,157232310435854),(210,15975627996160028049430),(212,10470228001),(213,337599989369234155050565967720413190086688),(215,57495885422310813237061550586034995226),(217,1843233),(218,9150512885652033036366),(224,53332421509149),(225,131953543487632),(230,119854485659731),(233,297139765346391497843291848736),(236,111234457600773039487164461),(237,1974305),(238,222104838832168),(239,8892366574258851520558),(244,31131758528153741401669642),(249,544997683828957216),(251,100616656707630),(252,127004935774254),(253,10552519497145412935712),(254,1288079526508888075),(255,100616522227758),(256,127005875298350),(257,127004801294382),(258,8855364999162297180192),(259,2332729673507765141262236626665482),(260,1035920284480225327),(262,8892366595151787335794),(264,75263676010788093394894872),(265,34458333727990773306359834),(266,891425031574052344718489616454),(268,2878016373708214689802),(271,2332742040212813377453618920423446),(272,47834259308599),(273,614091105900292572028834799814),(275,833264898251276334),(277,481935193277063238),(278,1288072927828508679),(279,9150666051479267647654),(282,69521278376647796853375091),(287,7600896313670597083158),(288,17531121683048928624328710),(291,102815948431406),(295,102815813951534),(296,129205167022126),(298,136904768725107),(299,3724370105957280796572412520803682689225408584),(300,108203325485551235583762470),(301,7464223873909382567510261274902572),(302,1121496924073296038),(306,9150593980686123450457),(308,1441214006856851488),(311,132505111232683),(312,281777396061918552411039454125040538484764),(315,1121528813870252205),(316,1288072926284922887),(317,1085496168627544240),(318,12322933991431280402446),(319,8523413693780991590447),(324,1360118426701742121),(328,97318256042030),(329,97318255845422),(330,97317987409966),(331,94019452526638),(332,792727004046802990),(333,9150666051479267237934),(334,123709823811729),(335,72544035661049635005096023),(343,9187564044875514732751),(346,1121514516997644435),(349,33851841631294956146851856),(350,97318390079534),(351,134697892724818),(352,97318121644078),(353,132503030800430),(354,123708950913052),(356,792374110107909430037184716818),(357,797231703320035375),(358,1080984870673580113),(365,932347939015188526),(366,1925234),(367,132506252378321),(371,1044962120432017454),(372,64685206127272410330783790),(373,1504258905692782599),(375,75264524642103917632733299),(379,8301962676950272311318),(380,100617327632498),(381,819754100241612915),(382,8892371088853662048302),(385,103915459821614),(386,6774919089568719059797132448415758),(389,8486515702034012422344),(396,616566985905080858232476721267),(402,61484056204830836598152633370943086636),(403,93469830922286),(405,1049401942277414950),(409,93469628833838),(412,1010193832474650401088538771488),(415,9187564043223428407410),(424,57491443557272826046170042417096613903),(426,50180425797706665224329715836525076522),(429,8892371099300633321518),(430,10552573551335520911386),(435,1040432122323795994),(436,136901614207129),(437,7505377983404543734616880419979314),(438,136351858450599),(439,136351858475160),(443,8486322022506594091054),(444,1040428282355720238),(446,1441251944437350432),(447,842264400186425390),(448,792727003308638254),(449,968374537145081902),(451,86445796998757453740326959),(464,2250764014361208225820),(468,851283146326745134),(469,4746653366473757432139193024839814),(472,279803768687307354207523602481),(474,8043708236829399711766),(475,1035946125889773774),(476,252227969559511054),(477,175925618933792),(478,9187564044321865908271),(484,1085460978416599086),(485,72846267147485091525673074),(486,1040432130646196270),(488,66524144861216),(490,569516195771272634766690508847),(492,12027736552154121953286),(494,128104447197230),(495,684626314036174864),(496,8597025012095827361942),(497,1040451375120064627),(501,179771359182854),(503,576949579437753851419110195246),(505,1044962122311065646),(509,175934275977248),(510,38884340954569406796321739557623160838),(512,1292577078822617135),(514,842268247806033966),(516,3758489632),(517,56829162313820535711506753681273577530),(518,118211393020039),(519,74962256293718160435380270),(520,61964384938171274156474513),(526,411099983824577139094696388581190034382892),(528,1085468126852767790),(529,75264524655623515695136815),(530,72846414644858892733169710),(532,5050916746418433122806339611066512),(534,132506252435616),(535,1080966175620202543),(536,1080967826297389200),(537,2147663886),(538,968327251500466193),(541,1121523315976249390),(542,1040455773166034990),(543,7932924208294592069678),(545,8597218666330316947502),(546,569514684466392648589430013998),(548,6899911046514189877294),(552,75264487703576477149823091),(553,36574249231378683272028192),(555,1040432131183132718),(556,12214255649),(557,64987621918987124745617555),(560,16175079457),(561,8523413676186322133038),(564,1504246261309063182),(565,932341891298582574),(567,995415378846400626),(569,1040432681274720302),(570,72844680538322124657705006),(571,842269897073451054),(574,932338592495321134),(576,132503232192558),(578,1040455770146414638),(584,932341891030114350),(585,8523238035799512604718),(586,2029376059480614297610),(588,8892371076209278074926),(590,50032745381907),(592,116562259992721),(594,1121528814205788361),(595,123705595461665),(599,103367400792108542871592982),(600,554663031952743786334015193110),(603,123708548259985),(604,132505379938449),(607,1085496714423746606),(610,569518312461471699435135221875),(611,824250549150687278),(613,1794162),(615,104584702257691367991533587),(618,842267148361449518),(619,571990564692568877030691463214),(621,74962256293718159294316590),(623,117112149532786),(624,120410953375858),(625,1121528813869998126),(626,15200662114420499152913),(627,981902380739747955),(628,1040455772629164078),(630,981901281160478835),(631,981902380672106611),(633,113809185431598),(635,75264524655623515695046702),(639,132503030603822),(640,62125561348110),(645,7600851283172352196654),(650,7932937721840172687406),(652,1085462629361762350),(653,1121528812326428718),(654,1540278906820018198),(658,93468018196519),(660,12987052816778924843040),(662,616559126115843452928707149862),(668,57494912166266088324436146942078353434),(669,846825948315481241548315213846),(672,9187559539076863623283),(673,75264487744112171928436851),(674,616566985831239838743653875827),(676,15975627995610272235545),(677,3724613772559481617279081730442389178437550112),(679,824191721117319194),(683,9187559539076595515507),(685,121510196109427),(695,1837521980522823709),(697,19109802615014026643901938234648838150),(698,50029926727699),(701,517972787932028935),(702,121510733349021),(704,123709890822301),(706,123160135155868),(707,1585329197751664657),(708,58830448975883),(709,1396163716932059174),(710,12618090910408166268998),(711,62127708954656),(713,70730646931632084994351118),(715,11437526324480443850790),(716,10551929466763308433433),(717,15090724729618744590346),(723,100063678693408),(725,8302030246898272804978),(726,4026990624),(731,8634058125027579355278),(737,127007485247511),(738,12483526717),(739,15705333875),(745,413),(757,108203104088588605979025455),(758,13208413748962376736809),(760,43433863675926),(761,15053083657681976754216),(764,123708950945945),(766,132503030833198),(769,136904768413849),(770,123708950945825),(771,517963990765641781),(774,9150666051479267508390),(780,1532018),(781,10552519497145680920598),(782,119859250954267),(784,571990866813037042330451271712),(795,69521278376647797054750835),(800,4464621025927824343072),(802,1085497268072366281),(803,1657386792527863825),(804,1657386792259289136),(806,284757040223115861970487869462),(807,1121528264047370354),(809,75264524642109966758838415),(817,175925887434784),(819,16443531378),(820,123705863839768),(826,702640709861376028),(827,12986944724889504055321),(832,112443752355270242096021554),(836,136355885252723),(842,708171222421128775677394935840),(844,1693419988130267192),(847,4464630033127280664608),(853,62129386946608),(854,684626311486234648),(855,1842020077893992458),(860,128657491705971),(863,544997684231667760),(865,594281041186078310110736105504),(866,9187559539076192723097),(867,11806956639300933353504),(869,213856219643910),(870,8486466158039661658246),(871,216055242899462),(872,218254266155014),(873,213308745809960),(875,222652312666118),(876,224851335921670),(878,3449143),(879,4169432579003828797472),(880,3514655),(883,8855274856800871374880),(886,560804450630298467830773527373399300587526),(887,72544035606949261717733408),(888,100955858443749603603120145),(897,1080987069696835665),(898,1117015865104793657),(899,3547423),(902,40047679164298737961271547124792025120),(906,3186983),(909,3186987),(913,463901001343385614),(914,3547439),(919,3209985700643714891790),(920,409871001766641678),(921,1121530463741853896),(923,3547447),(924,8634112177563386011744),(926,32989308665882),(927,123709756670152),(928,13208332681418425950255),(929,43985767284783),(933,3481963),(935,3547457),(937,1040455772025577518),(938,1747449987975569480),(940,3318087),(942,224306009833544),(945,1288077325875019802),(947,3357663246469174509575),(948,123709756219537),(953,886437913989574825051809439842),(954,3514703),(960,3383639),(964,3514711),(967,132505983885488),(968,136354475982937),(969,416),(971,3514715),(977,428),(978,16174415905),(981,3948067152569081397327),(982,222654258888719),(984,3449191),(991,3416427),(999,927841588460568591),(1000,1117005966950203407),(1002,3416435),(1003,3449203),(1011,74962293200719307437867208),(1014,1121528813870080169),(1019,10200997911),(1021,3416411),(1024,1121514517198987417),(1029,1085491219147604110),(1033,12322934004626561294353),(1035,30239925518358),(1043,157240565883023),(1046,43433863675930),(1052,113252852039706),(1053,43432856961041),(1064,10201727009),(1073,117659959230487),(1097,7505070978810781986970028349177906),(1112,252227969559478286),(1129,136904768651379),(1132,6124958610142802591776),(1135,981902930495455347),(1138,1612416773058781282),(1141,1121528813870293106),(1145,1058459725644046478),(1148,3449209),(1152,1121528813870358643),(1153,1035947773545725979),(1154,136903225057395),(1155,12987052816778052313120),(1156,981902930294153331),(1157,9664323599),(1158,50031738748950),(1159,981902930159935603),(1163,3099395317540793450536),(1164,9187559539075991535731),(1165,3481959),(1166,517972787932479526),(1168,9150666050926625734753),(1170,9150666051479267770566),(1172,103371201177185291808202822),(1177,11142297321521979711530),(1178,1441214006924009504),(1179,75264487744095128156168307),(1181,265738769448304654),(1182,1103500118286458995),(1183,6789226010846232313882),(1184,1288079525166710798),(1186,15033565217),(1187,47834259308566),(1188,124523824041332732282142752),(1189,93700274433748367059640342),(1190,1013423728900579470),(1192,1396182408629731366),(1195,1288082823433101326),(1196,75264487744095128089059443),(1197,62126165450784),(1200,517972787932512298),(1201,3514721),(1203,3481935),(1205,436899196801646618),(1206,63779392602162),(1207,3416379),(1209,102814874558598),(1210,1441182120080048145),(1211,74962256293718162583183475),(1212,3481903),(1215,30789479874577),(1217,463901001410535438),(1218,4026925088),(1221,9150593984536427307062),(1222,1121496924475826326),(1224,120410953146515),(1226,1085497266461343889),(1236,846820507706404471567714803734),(1243,118211795673235),(1244,74962293200719305290121384),(1245,1035930179346415643),(1246,842274297670213779),(1247,3481969),(1250,8634058125027579117706),(1251,968388282986643591),(1254,32340684347767820887670790),(1258,1630414672786972770),(1262,136349642858551),(1263,132505379938511),(1267,1121528813870276723),(1270,132506252443855),(1272,131951059410991),(1274,8302003220902328230038),(1275,1121499123901980838),(1276,12986944727088460570656),(1281,1950085030084870158),(1283,16106528815),(1284,121510196502728),(1286,2147696662),(1290,16712106153),(1291,1080957378722119729),(1292,130872972157180921396854798),(1293,100617461899411),(1296,1103481976277581939),(1297,481935743771099215),(1300,1080987619922919581),(1302,134704335847539),(1303,1121528813870252208),(1305,1053965472738427036),(1306,1085496168627806416),(1308,1288061931168702486),(1311,12987192428367037726752),(1314,1085494518957400233),(1319,175925887369248),(1322,70730646958599258543751206),(1324,1035946125889749192),(1325,8486466158589753508040),(1326,1103501769634365555),(1327,15033663521),(1329,15906644173),(1331,13208413754460270772294),(1345,4462635249165255837419295248351370),(1346,10551947485560401297437),(1348,9187564045425672847533),(1349,1288072926284955665),(1350,463901001410535466),(1351,136901480063090),(1352,118211795427475),(1356,481917599077490714),(1359,50031738748942),(1364,136904768463029),(1367,1121523862779265176),(1375,30830486416546749686562822),(1376,75264524642109967228846280),(1378,13577731441902855397424),(1379,108203104088588605979287631),(1382,4132561606655254822952),(1383,481918149437284378),(1384,11807033199947459985440),(1394,3431499767861029175324),(1395,12987016787981905813536),(1396,238047421792273),(1400,127008761258150),(1401,950359589014364275),(1402,594279228978066643760893263987),(1404,118207768879242),(1411,995415378779332723),(1413,130872971697813208642543630),(1414,9187523502032567820403),(1416,1540294300318351379),(1417,1277985),(1419,66524480462880),(1421,1116992773346951200),(1422,136905372541043),(1423,9187564045425673248975),(1424,12987016787981905428497),(1428,517973337956999210),(1429,17531343052985563827470346),(1432,842273746773524627),(1433,13208990287230585585702),(1435,1085496168560328873),(1437,69521277926230652866912298),(1438,9150593986729276547159),(1439,136905573720217),(1446,1441218405239021600),(1447,136355885195379),(1450,1288077325875019790),(1453,74962293182702160149323976),(1454,66497856869814173953056908),(1455,1085496168627699915),(1457,9187564044874642219212),(1459,75264524642109967228846195),(1462,17531416866987303042629638),(1464,13824811023),(1465,1040455772629557383),(1466,6863013053118949515321),(1467,827016490425324027076103684110),(1470,1121530463137489065),(1472,34760011924705551143452694),(1474,132506251927705),(1476,1837521980254511180),(1479,118211392749703),(1482,136351656902713),(1485,213308745850927),(1486,222657211752454),(1487,123709018407069),(1498,1288072926284922897),(1502,1040448076048335047),(1506,157235464585233),(1507,10133700622),(1512,118210788909194),(1520,837748700830187535),(1522,432),(1527,1040455773166624934),(1533,53332220182560),(1537,936862535705018507),(1538,8855486620552029077654),(1540,127008760782983),(1541,1085496166949920910),(1542,1121528813870399654),(1545,1053963823470960778),(1546,1049465171377447046),(1547,71333560143779537324466315),(1548,1121520016569270456),(1551,113259361722383),(1552,12322888959833724805134),(1553,1657386792259280913),(1555,1540279456911474743),(1556,927843788289327131),(1557,1080966175620202523),(1562,56826413423925238221193362),(1565,1085496168627437740),(1568,8523413693231168536710),(1578,827014676446789737160865398798),(1579,1121528813467541680),(1583,10552519480646496944142),(1585,1121530463137620135),(1588,56826413423925238221193367),(1589,8634112154473641828406),(1592,123159933321309),(1593,1013429776415981724),(1596,127558852501670),(1598,420),(1600,23575750664013640577925126),(1605,132506252443860),(1611,1835041),(1616,74962293200719306162569384),(1620,15200626076826045120544),(1622,128657490829387),(1624,1049465171444646094),(1626,26391433445390),(1627,1085491219280551951),(1628,123708950913169),(1631,8634058125027780444298),(1632,1121528814071316649),(1634,1080983769819512859),(1639,13208337187767973437478),(1640,58830449360938),(1641,126457662332999),(1642,8523413690482456576143),(1643,8486470661089399062662),(1655,544997681010171936),(1658,62126433886240),(1659,981870491076845706),(1662,26391433527334),(1663,968375087236792473),(1664,842273747646120104),(1666,18438258805648117498970122),(1682,6936818046012461760659),(1686,136901614297260),(1689,119857236893723),(1692,8265123242997524987979),(1695,14430126103),(1696,846820508149126327687409426454),(1699,963872585039691799),(1700,1085495067438088337),(1701,1396163716999208998),(1702,6125438744705404038538038238920710),(1708,708171223601909577270332014624),(1726,981884784526180375),(1731,1085497267669303441),(1732,6510051384),(1734,123705796829329),(1736,1396207697397170198),(1741,123709286514833),(1742,213858702778378),(1745,123709823811791),(1750,891425031574052344718489354278),(1761,1612416770911297606),(1763,96768432914478),(1764,936862535235256395),(1765,1121523314164433063),(1767,1010267275345448851108805279782),(1770,123708950945937),(1771,234214121812410383),(1773,123709823328401),(1776,103916399558813),(1777,96768164479022),(1778,3288653839),(1784,1121528813870096557),(1786,10552519497145680920590),(1791,1504245711217672239),(1793,136905573703833),(1803,1080983767806246939),(1804,33853944681715447718035462),(1805,1040432681274703918),(1807,113259563843727),(1809,136905372786872),(1810,981902378725490711),(1820,1117024661197946937),(1824,136903493329049),(1826,1117005969499996217),(1831,1288061931168702478),(1832,8855491099955487432747),(1834,927843781712404495),(1840,708163969013839111175342243872),(1841,117657945514073),(1842,1080977167783157775),(1845,1288149352677900302),(1846,14631256091),(1847,64987511238522682488291475),(1851,128655343083563),(1857,1040455771018895529),(1864,1950106471165780006),(1866,842273747645841542),(1868,8486466127797655748697),(1870,123159664599129),(1878,968376736571383955),(1885,1360149213027319846),(1886,10201538617),(1888,70730204160208885702017159),(1891,9187564043226247192749),(1892,517964540790104090),(1895,11544100917),(1897,12765664862997775466522),(1898,9150638968851158327395),(1901,15033630753),(1902,75263565195218960382132368),(1904,136904767307808),(1905,424),(1906,59487983428382150590640564383324520527),(1907,927827290380279867),(1909,104576326629737570555781179),(1910,124528251687765581783891993),(1914,15975961310915394396174),(1919,1612345298024603689),(1922,8634112156672665083962),(1923,544988887064903712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf040b9857d01e5 0x3566a38432816b 0x43406bce4f1049 0x3543d184330dc2) (w 0x940eb88a7016a 0x2d60258b6300d2 0xc402a82b503c9 0x2bc05a83c3093e)) (q (w 0x8402f807909e6 0x6402686b9019e 0x1ae4157802b0026 0x86009804d0032) (w 0x10840f285fd028d 0x137c03140318026 0x15428d81e4809b 0x2a3c17c804d13be))) (q (q (w 0xb7454780310016 0x4c0108019000e 0x17f454440218056 0x33c60681e50b8e) (w 0x80400980190312 0x9da018c02b0042 0x34b4173822708e2 0x126400c85f50312)) (q (w 0xac01082010062 0xd52009c1770026 0x33d44ad8725072e 0x11ea010c2ad17ca) (w 0x148a018c9250946 0x40c1a888a707aa 0x39ac73688b5141a 0x1e4c3d187fb0dc2)))) (q (q (q (w 0x64015800708be 0x13600986b30c1e 0x22d202fc2dd110a 0x17c01588c10c42) (w 0x17e16e88850d66 0x203c031cdd50b89 0xab45f28ae9130a 0x134057c01310fe)) (q (w 0x1b0a026c2dd00be 0x4c43f8cf500c6 0x1fec1a840638056 0x22d42808a0d0f26) (w 0x117c03188d71cda 0x514453860f0026 0xb7402f804d0d66 0x1340878c97009b))) (q (q (w 0x2db43f18680809b 0x2d604480850f5a 0x21473b81e919f9 0x24ec1cc841d0186) (w 0x1c9418388850016 0x45f28cf512b6 0x235c0268013055a 0x12c0158019000e)) (q (w 0x134c065866481d7 0x1f5418380b50aea 0x21dc3c98cf50a02 0x443f8f050dce) (w 0x4c02680190d1e 0x15cc1fa83d681df 0x29542e886ab115a 0x33f42f4823b06f6))))) (q (q (q (q (w 0x31f43d881e903ba 0x2243d686cf0ec2 0x1b1441a40f3810a 0x28340898105114e) (w 0x6417281651532 0x3cc20e40f78026 0x256c49d83070732 0x117c00082ad19ea)) (q (w 0x3ce5f287250026 0x25c14481430709 0x394446680c7198a 0x1c9407b80f3118a) (w 0x1e4c5f2896f0f7e 0x13401580190d1e 0x3ae07580ef0026 0x3be736821311a1))) (q (q (w 0x4c00084cb110a 0x1932075c0eb009a 0x82079c2070336 0x446b80219cee) (w 0x3ac44280130b92 0x19c5de40eb809a 0x50a033c4a108f6 0x1c9411d85bb0512)) (q (w 0x234446580f797ca 0x643478cf512b6 0x235c0578013009a 0x84031410581d6) (w 0x446b81050b92 0x860758013009a 0x39b410940638996 0x407780ae820b)))) (q (q (q (w 0x13407580210026 0x181464b802180c6 0x229a010c0211626 0xd4404788f300a6) (w 0x2a7c3fd882300f2 0x22d44868793020e 0xac003845f1cda 0x8400986b30c1e)) (q (w 0x2b3a026c8850032 0x296a029c09701ee 0x26442ff862513aa 0x280c1528d49132a) (w 0x203c256877300f2 0x21ec782800b020e 0x84015800710fa 0x1e4c3df8be50096))) (q (q (w 0x13400c8c7d0f62 0x9436640638026 0x1c256849f013e 0x104c4b088ca811f) (w 0x8ec003800b011e 0x195c152893a811f 0x2ca43b9862500f2 0x8ec63e87b10b76)) (q (w 0x18c468808f1196 0x13400c80210056 0x232a031c04b0026 0x1a3c0098e6d00a6) (w 0x1efc44288d10032 0x18c010863d0f26 0xa946a4404d809a 0x39dc0838cfd1046)))))) (q (q (q (q (q (w 0x171c60681e70026 0x13435980190bea 0x1c3445a40538042 0x4c029888508be) (w 0x412029c021009a 0x132c46880130002 0x14e442805300be 0x1cfa02fcb5f08f1)) (q (w 0xb2a031c4a9163a 0x3a0c40585b1015a 0x28bc5af8a350b8e 0x1342fa8ec7163e) (w 0x12a400c80130056 0x58a009c02100a6 0x6401582dd055e 0x136009802100a6))) (q (q (w 0x794522866716f9 0x4c0268ec7067e 0x8402980190056 0x104c2528a5a8027) (w 0x8659489610c4a 0x219a009c1770025 0x5e0098001002e 0x5e00b8013006d)) (q (w 0x5e00b80130241 0xde44481b51351 0xf3c0368e991a81 0x234a01bc53b006e) (w 0x1362918c0509b2 0x2132029c013112d 0x28e442a406d816e 0x23e5f2870702aa)))) (q (q (q (w 0x16ba04bcbb51035 0x31f43eb80df120a 0x27c2bc823e813f 0x14c04780970b76) (w 0x40c5f28707110a 0xac35980cf009a 0x23e00c80170026 0x20ec4dd81551031)) (q (w 0x5c009888d141a 0x33c0268103011e 0x1312026c0190056 0x33c2918c05161a) (w 0x4c00c802b0a2a 0x32c4469408f809a 0x186c0aa8a2915ea 0x40c0948013002e))) (q (q (w 0xac5f28707011e 0x3982026c04d0032 0x16b2047c0130ed2 0x17a435483450286) (w 0x23c1e785cd0bc6 0x1a3c0aa806d0b76 0x2f943838ee31236 0x4fc4c2406d8d66)) (q (w 0x223c15c80d10b76 0x23e771891b1022 0x4c04788131045 0x1b43478ee312ce) (w 0x1acc02688a7110a 0x3562036c0170032 0x74a04fc1550ed2 0x123c611827d07f2))))) (q (q (q (q (w 0x27c40c82b90102 0x5c036887b111a 0x3b8c4b389bf0d1e 0x640268be50e0e) (w 0x25641a0406d8026 0x40c6a38365131a 0x1e8c3c488a7010e 0x17142a740878026)) (q (w 0x5c0aa80ad9a66 0x2de036802b015f 0x25040b6890b06a1 0x2f94383860f116a) (w 0x4c1da87a30f2e 0x2054775881a81bf 0x4c06f808f1026 0x1e5c77189670d1e))) (q (q (w 0xac04380b70f46 0x1b400c804d114e 0x240c057835c809b 0x1c1c036804d10f6) (w 0x235c009802b17ca 0xa72036c4cb009b 0x2fa043c64f08de 0x4c2378087059a)) (q (w 0x1b4026801705ba 0x187424181ae810f 0x21f40aa841b0f56 0x259c009887310ee) (w 0x23e3d187971dc6 0x23c015806d015d 0x6416e8087114e 0x23e00b804d00da)))) (q (q (q (w 0x229c047829f11a1 0xb740368013010e 0x232c46b804d0032 0x1b60098204809b) (w 0x5544f88c1f1276 0x21e009804d002e 0x1b467a858f1dcd 0x1340098087085e)) (q (w 0x5c0aa85c4809b 0x70c5ba840880db 0x4c26b850b054a 0x21e026802b0402) (w 0x132c44b890b1cd5 0x1d1c363806d010e 0x4c3d185d30dc2 0x21a036c04d0056))) (q (q (w 0x331461584cb02aa 0xac00b804d06ce 0x4c01e804d80da 0x10bc0aa8ef4807b) (w 0xf40098be51cca 0x16c201ec017009a 0x35a026c5b508a2 0xd02036c599011a)) (q (w 0xf2043c12303fe 0x14246cd408f992e 0x36340d48b3f1bb6 0x116400c81a7011e) (w 0x3a2047c001007a 0x251442885b506ca 0x116400c81a70026 0xf60478001007a))))))) (q (q (q (q (q (q (w 0x23e02784c70129 0x85c1808a8b0575 0x261439e870704c2 0xe6c5f280750b5a) (w 0x217c430883f02be 0xf431e80130002 0x37945e383408003 0x333c43d407583ce)) (q (w 0x26ea04ac01310e6 0x25449f8c29199e 0x3b8c4c2891b00ea 0x178c2e288a70026) (w 0x41b286031002 0x6400b803d170a 0x203c3b48df48003 0xf45c280131caa))) (q (q (w 0x4c614883880eb 0x19d204ac03d170a 0x2347278c5f0ed2 0x1c1c1558075012a) (w 0x2e142e28be5130a 0x601e8001002e 0x16ac03ac5ff04a9 0xf400985af0616)) (q (w 0xed408184c4812b 0x13644db8515101e 0xb7c10683b70de2 0x4c0aa809508fe) (w 0x259c5f28707007a 0x4c2a540af9dc6 0x2de00b8019007a 0x151427f8a631b0d)))) (q (q (q (w 0xf4009842d03a2 0x1c1c05b80ad0032 0x2bc771896717ca 0x5c015800100a6) (w 0x132c1e540ad8032 0x5c01e8013015a 0x2be5f080d4815b 0x1ef42dd84890429)) (q (w 0x166c41a8c21079e 0x2ed40b4810d1066 0x2bc4118081178a 0x2f94383803d0c7a) (w 0x229c771891b12ce 0xf3c6e18424815f 0x13fc04f84bb0cb2 0x3b8c48d86b3015e))) (q (q (w 0x229c5f2870700a6 0x102a04fc68f007a 0xed2057c8a70026 0x8c6c340b787be) (w 0x20405b83c909fe 0x27c057805100f2 0x1e8c3c4801300a6 0xf44538be50e0e)) (q (w 0x8c26581fa8047 0x400c8be50e0e 0x8e05688a7002e 0xb7c64580750615) (w 0x14601e801309b2 0x1d0c6fa847f0129 0x1e8c3708053011a 0xbdc0818527078e))))) (q (q (q (q (w 0x6400b80230026 0x14c02884e080a7 0x6417b81030a46 0x14600b80130046) (w 0x166449d81550d59 0x1e8c370808d00da 0x41c0aa881080a7 0x1b841c380531cc2)) (q (w 0x14e45380130f46 0x4011801700a2 0x171c25f81e48003 0xfcc0c48201019e) (w 0x8e01e85f50056 0x25fc0d184011021 0x148c2908103078e 0x11fc25d8cb7068a))) (q (q (w 0x24042d78e2313ce 0x400b80230026 0x180c029803d0032 0x642fa80230056) (w 0x4e00b803d0002 0x4c47582df0181 0xf40008019002e 0x3c1a000c03d03b6)) (q (w 0x223c40d8013891a 0x12bc4194017919e 0x247200cc82b105e 0x8e46588d119a6) (w 0x2015c3750001 0x1adc000403d8d6a 0x11940ae856e80a3 0x3344533887115ce)))) (q (q (q (w 0x174c3d085bb112e 0x3b8c48d8be50e0e 0x14e46b88cb03e6 0x2036c2ed0001) (w 0xe8c000407585e6 0x27e1288000812b 0x2056c38f0001 0xe4400040af82ea)) (q (w 0x2fe0b88000816f 0x912060c3930001 0x186400040cf8056 0x35e1c5800081ab) (w 0x206fc2470001 0xe3400040e9849e 0x3be17a800081d7 0x207bc3890001))) (q (q (w 0x26f40004105874a 0x48616d80008213 0x2091c02b0481 0xdfc000413b9662) (w 0x4fe6348000827b 0x20a0cc350001 0xea4000414398f2 0x52e6808000828f)) (q (w 0x34120abc02b1655 0x3494000415d8056 0x4de09b800082bf 0x20b1c02b0741) (w 0x3ab40004165880a 0x5b64b9800082d3 0x20b7c4490001 0x378400041718fda)))))) (q (q (q (q (q (w 0x5d64fb800082e7 0x2032c0650001 0x11dc000417f88ea 0x63e1f080008313) (w 0x2038c0710001 0x3140004035806a 0x6462498000818b 0x20c9c4d50001)) (q (w 0x3a54000419783be 0x60978000834f 0x5ea097c02b0761 0xac164417b8056) (w 0x3e015800e835f 0x2d2023c02b008d 0xc9c0f2402b8056 0x9841318984816b))) (q (q (w 0x33463586648363 0x48a0dac1110196 0x103401a41b18362 0x1c1c03c81a0836f) (w 0x7dc0ba41b997ca 0x3b5446441bd86c6 0x2747608490837f 0x378c0178bd0838b)) (q (w 0x254443441c78052 0x96446541c984b2 0x13cc6f181e70397 0x169a0e9c4e51046) (w 0x235c0e981df854a 0x246c2e988d111ba 0x74e01e88c11dc6 0x29446541e982ee)))) (q (q (q (w 0x14f42238ae503d7 0x5e457381f31676 0x174c3d088d7112e 0x5e646e8ee30e96) (w 0x5e2097c12f1169 0x14e46888dd00a6 0x8cc46081e90376 0x7220bcc051007a)) (q (w 0x208c16a84f30a4a 0x235c1ca84e50182 0x2f9439b874f06fa 0x2374771891b0ba6) (w 0x23040dd803d11a2 0x79c199894883d3 0xb5444b81c90916 0xdf446b83950182))) (q (q (w 0x2f9439b874f0ba6 0x234477188dd1236 0x23040f481bb007a 0x3520bcc0d502f2) (w 0x293a0e9c17703a6 0x48c13081e984c6 0x68408a8043036a 0xf44388053141a)) (q (w 0x31f43a787070fae 0x5e40ac805117ca 0x22ba029c0d503a6 0x14a091c8891dca) (w 0x3892029c8c102ee 0x1e8c50687971da6 0x1bb44574179914e 0xf1c1528947099a))))) (q (q (q (q (w 0x5244e2800d038a 0x12c403c80410a62 0x1c1c2e9811916aa 0x2e242c341c597ca) (w 0x21b464086d912d6 0x1147128113022e 0x5e40cf87630342 0x1e845f28707114e)) (q (w 0x2a4448c40458ba6 0x2e3c0bcc83d0016 0x1c1c21989570206 0x153459041d397ca) (w 0x16ec2bd8cd11902 0x8cc2e987a111a2 0x1e44e283e706ee 0xf4038845f03a6))) (q (q (w 0x22d40b58167121e 0x59e46b88cb10e2 0x21c45c7810b02f1 0x243c0b3819f0206) (w 0x59e5f2870700e2 0x229c02281c510e1 0xf4038845f02ce 0x11606a805300a2)) (q (w 0x8b4029c49d02f5 0x225c65685bb0092 0x235c45a88cb11a2 0x1dd45f28707007a) (w 0x21c4771874b0f46 0x6ec028804501aa 0xac44c240459182 0x5ae0ce816282cf)))) (q (q (q (w 0x83c34c8079061a 0x30ec4dc85e307ba 0xf445a682a504ce 0x1fa45f2874f069a) (w 0x23740cb88b50ba6 0x65c2218c3a82f3 0xf40bc8044833f 0x3b3a0bcc87100a2)) (q (w 0x9ac1528acd1982 0x6ee31e8d890812 0x6ec192826b02cd 0x18f45948cd10832) (w 0x1f5c771891b0d1e 0x25d446885bb18fa 0x5720b3cbe50e9e 0xa944c28409068e))) (q (q (w 0x1ec0b38233033e 0x234441185bb12ea 0x2f943a781971196 0x5e402888b50132) (w 0x3544388045007a 0x11404c89451182 0x32b42dd8052808b 0x3b8c3a588cb11a2)) (q (w 0x1ee5f2870703fa 0x2f943838897045a 0x14443888b501aa 0x1160bb803d008a) (w 0x11446081b70331 0xe0c16a836a82bb 0x3b942dd85e50316 0x246c44488b31156)))))))) (q (q (q (q (q (q (q (w 0x235c63e87d71dc6 0x62c29341679242 0x221c0d5845282f3 0x12424e81b08317) (w 0x5e40c5841b014a 0x1c1c2dd8a67078e 0x246c3d1877517ca 0x3446b8ee30e96)) (q (w 0x14cc12b40a59242 0x1bbc20d8ae70916 0x1e840f980a5111a 0x174c46b87a30eea) (w 0x106c0248052814b 0x1c1c0528895037e 0x1d2c3d1877517ca 0x248400688d71dc6))) (q (q (w 0x1260bb88d102ce 0x226200bc017113d 0x4e44488150026 0x288a029c69f110d) (w 0x1b2c3ae87550992 0x7f4483849d0db2 0x4c029841b13f2 0x1e845f28707002e)) (q (w 0xb0c0a540138ba6 0x3140028383038e 0x23c0068013000b 0x23740478945009e) (w 0xf402280510092 0xf4c398401382ba 0x12740fe817b0116 0x1ce469c888b02ee)))) (q (q (q (w 0x4c45b88a91172 0x2f9477187070e96 0x354028803d02ba 0x5e01e88d08027) (w 0x10cc1e3857b07f9 0xcf40f38103123a 0x7940a5835f02ea 0x6f405184f302ca)) (q (w 0x3bfc18381628093 0x3444c281c10c52 0x208c15c84970c8e 0x3b8c48d85d30f96) (w 0x2aa2024c0490b76 0x3a407280c107de 0x5940f281490296 0x14e00381bd09e6))) (q (q (w 0xf446b80491169 0x371a024c8cb002e 0x13fc279803900ae 0xf0c24f80548073) (w 0x7c24f8c0280ab 0x6f428c81e506be 0x23e0c9801f8136 0x6f406f829704b9)) (q (w 0x17c472847a8147 0x1c047800a814b 0x9402a81e4811f 0x1560de808f056a) (w 0x122047c5bb0149 0x11ac005405580aa 0x84403480df0bfa 0x11fc4ef8677147e))))) (q (q (q (q (w 0x1a601c8007037a 0x40c086898d105d 0x1e404d8433034e 0x1c44c8069011e) (w 0x3b8c48d85d30f42 0x2cfc26682be80d3 0x2965fd8e63114e 0x79c14a832b04f5)) (q (w 0x40c0ac83430182 0x2f9438384330342 0x8cc04d81a700f2 0x29423f8021011e) (w 0x1c01e85bb00d2 0x154771891b0092 0x4c0bb80171196 0x5e4608051008a))) (q (q (w 0x606f80010325 0x122c11583d300f5 0x232c46888b5112e 0xf400b805111ae) (w 0x1bc3c7845c8043 0x940f284b30c66 0x62421c800b056a 0x222421a881509fe)) (q (w 0x5ea012c005037a 0x12620d85bb05d6 0x106c24e80559196 0x225c0fe88d100d3) (w 0x1dd45f28707004a 0xf4771874b0f46 0x133c3578338804b 0x7f4461889f095e)))) (q (q (q (w 0x225c0fe89f900d2 0x1e5c3a58025116a 0x1c1c3d087750f12 0x2f942e987a31dc6) (w 0x4c0288021007a 0x122009c017008a 0x1dd43a5802183fa 0x1e8c24e8ee30dc2)) (q (w 0x22a445c8d391116 0x5c0bb8013116e 0x4e06a8051007a 0x35f200bc56b1d91) (w 0x1e8c37081a3033a 0x368c5048478804b 0x72a022c4dd0302 0x2362034cee31236))) (q (q (w 0x21c446e806903ce 0xb143fb406991a2 0x1a403c81a3033a 0x22d43d186e110e2) (w 0x672034c01311ae 0xf4034406f80f2 0x218c29d406980a2 0x169c46e408f914e)) (q (w 0xa4c13740a5854a 0xf403484a90066 0x1fdc41f40698026 0x22d40f588d0818b) (w 0x3b8c3a58233112e 0x1a6028803d00d2 0x30ec4dc82251bc5 0xc8422d868881cb)))))) (q (q (q (q (q (w 0x3b41a2839500ea 0xeec4c281e515f2 0x37c15282c315a2 0x4362e9874701d2) (w 0x1b840d180250189 0x77c05340258f46 0xb5446b81c903ce 0x23441be83950182)) (q (w 0x1cdc2e9874711ba 0x1a4771891b17ca 0x77c0cf40c5807a 0xf403488dd018a) (w 0x1b8404188a680d3 0x1a406a40838f46 0x27604e89c680d3 0x335a062c0e314b9))) (q (q (w 0x5760aa84b702fa 0x720b3c0b700d1 0x1c41bb89c5005e 0x56401e81b9005f) (w 0x5e6028816700d2 0xf420bdcaf50a45 0x1e40ae87d1142e 0x68445381030fee)) (q (w 0x4c29c8871141a 0x1b840b3806902b2 0x5e401e87a30f2e 0x2e140be415d80a2) (w 0x1f3c16187f70416 0x1e41e4801d1b8e 0x5640098a0d0342 0x5e40ae87a30dc2)))) (q (q (q (w 0x1a6034816700a2 0x352049c093114d 0xf1c4e2406980d2 0x5dc034415d8a3a) (w 0x1f3c6c8829880d3 0x2f9439b843300f2 0x46403c815c82cf 0x22d443884cd0106)) (q (w 0x229c03887a30f12 0x12ac54181d082bb 0x14142d781931cde 0x1a1c286893d0786) (w 0x150439989190aae 0x3ac06b815d121e 0x14401e807101be 0x150a0bcc01300d2))) (q (q (w 0x20c219890f0206 0x1a40bc802f00f2 0x1cca0bcc051007a 0x24241db86370a0a) (w 0x95420388de82fb 0x5f418585af0782 0x225c25788ca82fb 0x21c408c8181916a)) (q (w 0x5f445387a30f12 0x144009806902f2 0xbc238852082f3 0x155c05b80c50b5e) (w 0x5760ae890f0e66 0x5640ae817d0125 0x1a4009803d02f2 0x114737415d80a2))))) (q (q (q (q (w 0x7940c980eb01da 0xc540a941798526 0x3740f280d90182 0x2f1c291850309da) (w 0x4c0bc802f00f2 0x33dc291402f807a 0xec08d802f0ab6 0x16d404e8429173e)) (q (w 0x65c028890f0b5e 0x12a428d809900e2 0xbe0ae80690026 0xeac52d80bb086d) (w 0x1442548b1d13da 0x4c0348071013b 0xbe01e802f02ba 0x110c22280e9038d))) (q (q (w 0x14143508a150ca2 0xc2c52c82350976 0x4e400c4071963a 0xa440f285490d0e) (w 0x2aba05dc2c30ca2 0xb0c32881e51c82 0x352a06cc197033e 0x39040f380190696)) (q (w 0x2ec66081e51bc6 0x65c00982df01b2 0x2f9439b87a30f12 0x2b1c04b4019807a) (w 0x13fc44b85e30d2a 0x642d7811b04aa 0x3b8c48d87a30dc2 0x24c0cd807910e2)))) (q (q (q (w 0x1c4453803d0106 0x4c034805102ba 0x4c0d980d5005e 0x7dc0d3833a8033) (w 0xd1415281e50242 0x25408285ad130a 0x39a017c1b7072a 0xa5c1b9804501e2)) (q (w 0x5a4094890f03ee 0x4c2fc80d5087e 0x640db819301d2 0x68c081813a80d3) (w 0x1a40a48079052e 0x14407480eb0326 0x6dc01e87a30dc2 0x3af41dd40698032))) (q (q (w 0x3040d38121054a 0xbc2fc806911ba 0x2f943a781b70026 0xc5c0f2402f8032) (w 0x5a402281f701ce 0x52465f8103087e 0x6740b08079141a 0x3a40758193116a)) (q (w 0xf40db801301be 0x64017885500a2 0xd6467f883c805f 0x3041ca85ad068a) (w 0x60c21589f4808b 0x48404d8337016a 0x1b407781a708fa 0x640db8013008a))))))) (q (q (q (q (q (q (w 0x2cc6e3406991ba 0x26141a282a5067a 0x1b8406083950b5a 0x55c4b040718f46) (w 0xc1c46888cb06ae 0x26141dd825f0826 0x26c15280b50d9a 0x1b40d3803f0242)) (q (w 0xbc46e806900e2 0x3540db8be50e9e 0x522017c03d0032 0x3a40c980a301f2) (w 0xfe00c80d5036e 0x148419a8471044d 0x16bc35486870a46 0x155c304891914ba))) (q (q (w 0x35407c890f0e66 0x540804069837a 0x744005835f18e6 0x68c081898d02de) (w 0x1b840db814900f2 0x3040b980d50f46 0x4c0348053007e 0xbc0de803d00a2)) (q (w 0x10c409040158032 0xfc0de80c1002a 0x144009806900a6 0x5600c802f007a) (w 0x3bc23e833112b1 0xf4017803f002a 0x43c028801901aa 0xa5c01940158026)))) (q (q (q (w 0x3a40d38013087e 0x1962017c019036e 0xbc0a48c150526 0x88c00c81b701d2) (w 0x27b2017c0130952 0x5340138033946a 0x12a400c8051005e 0xad40a440278026)) (q (w 0x3a40c980a303ca 0x640de81b701be 0x2e7c0d38edc805f 0x6dc487801f0b6a) (w 0x18c01780390952 0xf400c80d50026 0x35404e8012803f 0x26c60582e8805f))) (q (q (w 0x12a4013801f005e 0xf400c8013002a 0x1b4113816e802b 0x7fc01483830256) (w 0x154468401f8032 0x7f400f81930186 0x3b8c37087750e96 0x5445a88970f46)) (q (w 0x5dc0748051007a 0x123c2c9401f81aa 0x1ec06a40278102 0x40c13c8029807a) (w 0x1b842d6834502de 0x692017c0190f46 0xcec1a183450206 0xa4045816a8073))))) (q (q (q (q (w 0x227201fc267056e 0x40c01b889f0092 0xfc1dd834502de 0x1dd4061802f1436) (w 0x1d2c5f2874f0f12 0x1e8c37081fd1dc6 0xbfc01e801901aa 0xde0ff800a805f)) (q (w 0xe40fb81e5005e 0x225c45a80e901be 0x14400f817717ca 0x7e00c801511ae) (w 0x7c0d3800d0051 0x3a445a889702ee 0x360288019002a 0x20f404381270989))) (q (q (w 0x131200fc34506b2 0xa9405381ff066e 0x114077801f0812 0x7e06a88dd02ee) (w 0x5cc6e3806f10a9 0xe44c281f7054a 0x51c19d4029872a 0x25408281e503ee)) (q (w 0x30401481ad10aa 0x8c453402997ca 0xb0415e814a805f 0x29c0ff81a6807f) (w 0x208c01fc03f0312 0xa416a8893004e 0x246c3eb801f0246 0x3406a8ee318fa)))) (q (q (q (w 0x235c01e801500a2 0x8444e400d8032 0x60445a8177113e 0x1b843ba87890e96) (w 0x1e8c771810300a2 0xd7c15a833d112e 0x7940a580c301aa 0x6f401e80df0002)) (q (w 0xc7449b401f8032 0x16b401c83450d4a 0x4a010c39517ca 0x8406040278366) (w 0x25640ba402181aa 0xcc419984088053 0x9c0108029068a 0x64006801f01aa))) (q (q (w 0xa444dc400d802a 0x2f9200fc0df03ee 0x1ac44f40218072 0x189402c88c3115a) (w 0x224c2c9847f0cae 0x394002807911ba 0xb540368481034e 0x3a4028801f0042)) (q (w 0x1f5c230823301be 0x4c00680d518fa 0x1601e80150032 0xe544c282a51941) (w 0xcdc262802e803f 0x3bc0bf81e703fe 0x534028801f0182 0x118401e8015000a)))))) (q (q (q (q (q (w 0x64009800d01aa 0xc8434382de800b 0xcf414880d30cae 0x3ac06b835f02ea) (w 0x37c00081e500ae 0x600c81bd0026 0x64009846100e1 0x5600680050002)) (q (w 0x18cc3258c190789 0x371c354800b182e 0x3dc0ff833118ae 0x3bc0bf84810296) (w 0x6f4000801500da 0x64009800d000a 0x1615283fa8003 0x4f2006c0b70001))) (q (q (w 0x371a009c343104e 0x40c03c833d000a 0x40ac8a0d0342 0x1d3c3d186e1001a) (w 0x4a002c01917ca 0x215405f80af006e 0x1b840008005035a 0x405680190f46)) (q (w 0x262c26682208003 0x1e244538929167a 0xa5c2f040058f46 0x25dc00283c70b6e) (w 0x4028803d0b8e 0x21c454288b4801b 0x252c047401390aa 0x21c42fc8863172a)))) (q (q (q (w 0x1b843c487370026 0x25dc45387a317ca 0x14401e85c70002 0x354006810f001a) (w 0x414d8192801b 0x2372009c03d0b8e 0x565f2874f169a 0xc1444b401990e2)) (q (w 0x14400084db00f2 0x79417f812e803f 0x24941e3801f03f2 0x4320853d07c6) (w 0x1443d187750b8e 0x235c00fc3d1069a 0x21c4453801911ba 0x3406f88c1017a))) (q (q (w 0x7f436b4019807a 0xe7411688b503ba 0x208c0aa8855112e 0xd341e880d104ce) (w 0x1d3c13487a30dc2 0x21c400a88dd17ca 0x3400c88d700a2 0x3540bb80130186)) (q (w 0x540b98b12801b 0x4dc1ca848510e2 0x4e000800d0182 0x25dc4538119102d) (w 0x18340f388710b8e 0x4c16a8001090a 0x5601e85c7001a 0x38e4438801f11b9))))) (q (q (q (q (w 0x1d3c4c283bb0e0a 0x254462a401997ca 0x62403c88dd0e06 0x1dd400c82a51b8e) (w 0x79c5f287370f46 0x662e380010c1a 0x2e5408181cf02a1 0x7e4388329065e)) (q (w 0x70c0b38af51a7d 0x78c1888019003e 0x1cdc16a800b05f6 0xdb40f3829b17ca) (w 0x3742e380010c1a 0x7e2c588708033 0x18340f38019114e 0x171c00982d50002))) (q (q (w 0x2f9439b800d00a2 0x387a00cc03d002a 0xde417d801d0582 0x5400c81e103f2) (w 0x5dc00680130002 0xa5c2db400d81aa 0x4e04f83e517de 0x27c6f185d70b6d)) (q (w 0x5414b8cd4802b 0x37c04f8c3b0cae 0x40c0a788628033 0x75463888b51702) (w 0x112c5ae8c8b114e 0x104c21b844f0786 0x50c1e3865108f2 0x6414982910b6e)))) (q (q (q (w 0x35c32280130076 0x264074805100ae 0x64c06f835b03ca 0x3404f85c709d2) (w 0xb0c59b40218002 0xc845a78072804f 0x2e142c0836f16ba 0x21c2014c0f102aa)) (q (w 0x2a4425c402f962e 0x43441e88230cae 0x22d4460800f086a 0x421e8193112e) (w 0x6141a6809f0b8e 0x35c02b86450052 0x37c01381e501d2 0x171c028843d0326))) (q (q (w 0x27c0108001001a 0x28cc007c87111ba 0x9e04f802100a2 0x174014c1611169) (w 0x195c6c3885508fe 0x10f40c98057021a 0x342e38051001e 0x9c04f80210002)) (q (w 0x22d434f88c0801f 0x352c6f280828043 0xd345f283d10e6e 0x3c45388dd10e2) (w 0x3e00681db01d6 0x30446e8395005d 0x79c0534027801e 0xf4439b82a50652))))))))) (q (q (q (q (q (q (q (w 0x21c446e834d17ca 0x3e007802705aa 0x3a013c34d0e5d 0x3606a800d03b6) (w 0x5c433400f816e 0x283408c80f5107e 0x8446e4017914e 0x2f942a488708043)) (q (w 0x38c06d8522805f 0x9c45340378702 0x1e446e8871006e 0x340538dc703ce) (w 0x2c4a013c0a5001e 0xf42e3829b02da 0xde013800d0002 0x297c27f80bf0701))) (q (q (w 0x9c01b84610f4a 0x3606a800f001a 0x103c1178e831c35 0x400681370402) (w 0x322c09288a4801f 0x23e41e1844b0a76 0x1d1c3a484370f02 0xa4c32883bb08f2)) (q (w 0x15c3d28019054a 0x47c1a282fd00a2 0x11cc21f81031882 0x63c1e3802d0016) (w 0x176c3a9814b0bc6 0x37c07485c7148a 0x340078201013e 0xd1445840198002)))) (q (q (q (w 0x115c23987a50206 0x5fc03c82a509fe 0x80400c83cd014e 0x354000800d001e) (w 0x1aa41b48aae801b 0x14406f843b002a 0x27c2e38001001a 0x39c34384e6801f)) (q (w 0x3b400ac0750642 0x10cc081886306d2 0x144009800f00f2 0x171c21d81e501ae) (w 0x3406f8001013e 0x5418f86a4801f 0x171c21d81e50a4e 0x35c02880df013e))) (q (q (w 0x346e58001001a 0x20444b40138002 0x9e20880199046 0x7740ec82b31309) (w 0x22c36c86d70f7a 0xd240138e17112e 0x1cdc3e58041065a 0x174c4388a0d0866)) (q (w 0xf1446f813117ca 0x1a3c2e485d90bf6 0x35c02880c305fe 0x1a1c0698103001e) (w 0x27c2e3843b03ca 0x372c00680df0002 0x1d400980d30642 0x171c21d81e501ae))))) (q (q (q (q (w 0x27c00680df0002 0x3a44438401383ce 0x175c557402797ca 0xda401388a717a2) (w 0x3a40f38013068a 0x404f85c70876 0x20aa009c00d01be 0x21c44ab8d7d16ee)) (q (w 0x230421986e10eea 0x940aa809f0f46 0x1a9418f80a9004b 0x27c2e3843b03ca) (w 0x4006805101be 0x2be4012402780f2 0x1e402880e9004e 0x9c1b48024804f))) (q (q (w 0x31041e380790142 0x3c00985e11bc6 0x171c0c980e900a2 0x37c000800d013e) (w 0xf1420881c2801f 0x5419081310d0e 0x10da009c0f100ea 0x39c23c8b07026a)) (q (w 0xda40e181310162 0x14403a80f10026 0xa442a401381ae 0x16ba00ac051002e) (w 0x192423f84791826 0x5446b85d30f96 0x1d407480510026 0x37c21d81e50326)))) (q (q (q (w 0x176c2f18af1054a 0x51404f85c70522 0x40078293001a 0x1f2c56288d68027) (w 0x5615285d31182 0x16d40e1802f0cd1 0x174c3e5864908fe 0x4c00a88d7054a)) (q (w 0x3c14885db0bc6 0x27c2e3843b03ca 0x3e06f8001001a 0x21c408c81cd128d) (w 0x178402888a7078e 0x171c0008203087a 0x5dc0074013813e 0xc0a007c0b70026))) (q (q (w 0x12140a081e5025a 0x4e000800f026e 0x288400ac30f0d49 0x4dc24281730182) (w 0x9618d850e802f 0x9406083110a1d 0x2532012c6870b0a 0x19c343802518c6)) (q (w 0x26c00e801705a6 0x4c0f1800b0242 0x4dc242814509de 0x1440078001001a) (w 0x5e0a280008027 0x744e285d71dc1 0x9e03c8082804b 0x9c01240299b8e)))))) (q (q (q (q (q (w 0xf400b8029054a 0x1440078001001a 0x1a92009c0130012 0x7a00bc315063a) (w 0x31040f38be50e6e 0xb545798523114e 0x79408280c1027e 0x401e85c7090a)) (q (w 0x3ea012c013001e 0x9e0f2830300f2 0x30409f8af30a45 0x171c2428027005b) (w 0x4c01e800f0002 0x2bd403e402780a2 0x2c181809100f2 0xd146e5402f875a))) (q (q (w 0x9cc053866317a2 0xe54017800903ca 0x1d3c00085c7090a 0x9c016800d17ca) (w 0x940098051001e 0x9cc0144009807a 0x121400481e50182 0x3c000803d0b8e)) (q (w 0x9416a801e804b 0x1cdc4538c4103ce 0xf42e38be50012 0x52004c0130002) (w 0x2400b80c10626 0x24a004c00f001a 0x240ac8001028a 0x1e40b280188027)))) (q (q (q (w 0x7943d186e10342 0x401e85c7090a 0x3c004801302b2 0x20f40628e028027) (w 0x2834081810b0a46 0x1b843b188a702b2 0x4c0ac88710f46 0x26006800900a2)) (q (w 0x80c00e81371811 0x4c0bb80088027 0x2606a8001001e 0xbbc09f80db0701) (w 0x146448286531582 0x79413b8df10bfa 0x3542e384f702e2 0x30ea007c001007a))) (q (q (w 0xf400781e309c6 0x400680090bea 0xfb40bd81d68013 0x3dc23e827501fa) (w 0x6441a1818f007e 0x2bc43a9846306ca 0xf42e383f300a2 0x89c05180d5014e)) (q (w 0x34100817506be 0x302007c0090002 0x6f4007806502e6 0x5d41af82270146) (w 0x24000800d0402 0x1b7c0268702801f 0xd0c01f847d03a2 0x6a445881030322))))) (q (q (q (q (w 0x171c1f985e3001e 0xd941a280d5007a 0x28c05382a500f2 0x340ba835f044e) (w 0x2446b80010402 0x4e03c83b8801f 0xd1400984a71db5 0x28c05382a506ca)) (q (w 0xd7c113800f02b2 0x24100800d02ea 0x6a41dc40138002 0xd1400781590026) (w 0x29c152807906ca 0x5d41af82270146 0x40048201001a 0x3c2fe81e4801f))) (q (q (w 0xd7c11380a3014e 0x2410081bd02ea 0x682000c001001a 0x33a004c433008e) (w 0x30c0a0400d8e36 0x7b44998d4d0466 0xe541a380891196 0x33d44ad82691406)) (q (w 0x174c3a38be5055a 0x3e4388ee312f2 0x4e16c83470651 0x5dc000800f11ad) (w 0x45415489cc801f 0x10cc4c18009036a 0x4c3eb87a30dc2 0x198200acc7d0dba)))) (q (q (q (w 0x47433e872b035e 0x3862001c9cd0006 0x2ca466881ef0882 0x5e7718979051e) (w 0x263d186e10011 0xf445cd8d9d0659 0x31f436e8e450026 0x87a00cc085011a)) (q (w 0x4411e8237092a 0x23442dd891d0bda 0x7b42cb8ee31236 0x373a008cc7d0dba) (w 0x45410d823d0db2 0x10cc4c18723036a 0x7b42e78c7d0fae 0x225200ecee31236))) (q (q (w 0xf1c03c808d01fe 0x41c3a0801d1042 0x18f400881bf119e 0x232c008cee31236) (w 0x9ec060401f8002 0xf400f8870804b 0x14b44534027801e 0xca419783450232)) (q (w 0x463e86dd03da 0xf5c10e8d4a8053 0x1d042e78dad07f2 0xf1c599402d83da) (w 0x229c2918527145a 0x40f681030232 0xde2568822805f 0x246c2e885e30d51))))))) (q (q (q (q (q (q (w 0xdc23d40399dc6 0x16ec00e403b80f2 0x38401c40098012 0x1d9401685bb1036) (w 0xd143d686d90f76 0xbc014832d05c6 0x3b8c48d868f0c7a 0x1e40f68c7d0dba)) (q (w 0x1fc042808d0112 0x2404688970002 0x76000868f0c7a 0x3c013803d1196) (w 0x86c36c85f2801f 0x634146801b07f2 0x3c438401b923a 0x34369400f82ee))) (q (q (w 0x9e1fc8218801b 0x17a42c78219043d 0x246c2f583f9047a 0xa60f6891d1dc6) (w 0x98c01480850019 0x24d41a48ebb002a 0x25e42e9874719ea 0x235c006c1ed1dc6)) (q (w 0x334200ac8cb05fe 0xa1c1e3847f1b92 0x246c12c8a670d7e 0x21c2014c0791dc6) (w 0x3c000803d002a 0xbe088805a802b 0xb42dd81e9019d 0x1b6438e87650f7a)))) (q (q (q (w 0xbc044808d0da2 0x10c34781ed0c7a 0x1d1c5468983005b 0x1b74771891b0ba6) (w 0x7c00088cb18fa 0x2201cc015007a 0x18f417f802f1bae 0x260f68c7d0dba)) (q (w 0x3c00f868f0072 0x4465803d002a 0x173a007c17710e2 0x246c0638741004e) (w 0x2a3200ac1ed1dc6 0x1a3c00e8009005a 0x246c2e987470022 0x232c0d086dd1dc6))) (q (q (w 0x31f40ac87a30dc2 0x260078001007a 0x2400a80130019 0x68404288cb03da) (w 0x3c0ac882d141a 0x31f436e87a30dc2 0x264388001007a 0x363dd81d903b9)) (q (w 0x1c1c50687630b85 0xa141e8400f97ca 0x4604688950032 0x309a009c2850659) (w 0x1eb42688b1107b2 0x1e243e5800d0eb2 0x1e8c2e98349068e 0x33bc044895b19ea))))) (q (q (q (q (w 0x2c6c39b8012801b 0x235a009c9dd17ca 0x45b880010a02 0xfd41f583da802b) (w 0x22d46ff846903fa 0x17240288019995a 0x4440008b550eea 0x1e8c3708433022a)) (q (w 0x7e4e6828e803b 0x108c008801d112d 0x42e38009002a 0x345aa4011807a) (w 0x229c46b87a30dc2 0x117c2e48001028a 0x240a28010801b 0x240068010802b))) (q (q (w 0xfdc2ba8abe801b 0x229c2588005167a 0x240ca8010800b 0x229c0e6851c803b) (w 0xec3598015078e 0x1e8c00787890336 0x1fc0048011001a 0x4a007c001003a)) (q (w 0x4e00088231972 0x229c08c845f0009 0x1440098089010a 0x108c2e4843300fe) (w 0x9fc4538119001a 0x24008800f0b8e 0x17c2002c8710002 0x260468be51616)))) (q (q (q (w 0x40028897055a 0x1dc50c400d91ae 0xc645b3400f8e0e 0xf42e385f5181a) (w 0x6a008c00d000a 0x16ec2c480170502 0x4e5f287250192 0x17c434782a711a2)) (q (w 0x232c0468009105a 0x7a00ac03d0c7a 0xaa45cd871503ea 0x4400a88968037) (w 0x4600680050002 0x32b445a87670031 0x17240288015811a 0x3243d187750dc2))) (q (q (w 0x144400085f1105a 0xd4c00d4019807a 0x229c74e80b9022e 0x1c9446088dd11a2) (w 0x2400c808d17ca 0xf42f8882d0192 0x1724008863d0646 0x660008005001a)) (q (w 0x2ac00a81cf030d 0x1dd437085c91046 0x17c441680c90f46 0xf402880090556) (w 0x1400680010032 0x32c066896c8013 0x260048896802b 0x232450182a70025)))))) (q (q (q (q (q (w 0x23441685f1119e 0xf4c001401997ca 0x5c140891d0046 0x16ec15382a90b12) (w 0x6446588d11406 0x2342f8882d0192 0x2f943a7863d0646 0x225c0008c7d0fae)) (q (w 0x240068005007a 0x3cc45740038022 0x4c46640099176 0x3c15382ad118a) (w 0x2f9434784330342 0x2832006c7a30dc2 0x35340b1815b002a 0x3aec33c820f04c6))) (q (q (w 0x5d40f386a50412 0x33d41568345060e 0x465f2872512b6 0x45f28a07001d) (w 0x22d40898574802b 0x2c308804b0056 0x8cc11b815f04b6 0xe540ba81e71d76)) (q (w 0x256c67a8345060e 0x235c4688a07114e 0x1f2c003868f0646 0x1c9463e87d70ba6) (w 0x400a814517ca 0xcc401240158b92 0x56415282331c46 0x1c940d0800f051e)))) (q (q (q (w 0x171c60681e70bea 0x1fc01b805e802f 0x542fa801700f2 0x1b845f2803d0002) (w 0x5600280030f46 0x34044801111ad 0x232a006c001000e 0x3c15388d10026)) (q (w 0x1a3c00084330342 0x18f45f287a30dc2 0x17443128060801f 0xa9414282830cae) (w 0x104c0ba83450812 0x11e42f183bd078e 0x1fc01b805f08f6 0x54006800f00f2))) (q (q (w 0x31f43c987b10f7e 0x1400180070002 0x15b448b4007807a 0x7cc6548529073e) (w 0x22cc454827106ae 0xc1c3d189630ba6 0xd4c30385ac801b 0xaa408b8b9d03ba)) (q (w 0x235445088af054e 0x6840288501196a 0x43d186e10866 0x99408184b0801f) (w 0x2c0d38109067a 0x344ad400b8b92 0x1632006c2ad19ea 0xf0449283c70f22))))) (q (q (q (w 0x1e8c3c4882300ce 0x2c006807912ee 0x117c004895b068a 0x1fc453808500f2) (w 0x17245b9800f00a2 0x2600085c712ee 0x16d40e781330a75 0xc41e388230956)) (q (w 0x1e8c3c480790012 0x3c028807f114e 0xf400085c712ee 0x2600380050006) (w 0x237446885bb0051 0x428082ad1196 0x1c00488d7007a 0x8445340098006))) (q (q (w 0x3bb465c883c8017 0x2c25488a71046 0x51402888dd020e 0x2400380010ba6) (w 0x13c46040018006 0x2d6c3f3400d91ba 0x103400684a9121e 0x1c000800900a2)) (q (w 0x3601e80050006 0x12a41118c150065 0x3401a80510016 0x140048001007a) (w 0x3540bb80070006 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h108 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,Z961,(R u34 Z1813 34),Z2691⟩,⟨⟨(R u15 Z309 15),Z4062,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1130,Z2013,(R (R Z2991 u50 50) u62 62)⟩,⟨(R Z511 u66 66),(R u18 Z1290 18),(R u34 Z2137 34),Z3463⟩,⟨(R Z668 u79 79),(R (R Z1469 u31 31) u61 61),Z2370,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3916,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),(R Z1874 u33 33),Z2745⟩,⟨⟨(R Z348 u79 79),Z4120,(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R Z1180 u95 95) u119 119),Z2041,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z542,Z1337,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3536⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1525 u62 62),Z2446,Z3758⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3945,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1044 u17 17),(R u34 Z1911 34),Z2878⟩,⟨⟨Z404,(R (R Z4140 u62 62) u126 126),Z404,Z404⟩,Z1214,Z2063,(R u63 Z3270 63)⟩,⟨Z588,(R (R Z1392 u95 95) u123 123),Z2240,Z3596⟩,⟨(R u32 Z793 32),(R u98 Z1736 98),Z2525,Z3806⟩⟩,⟨⟨⟨Z244,Z4038,Z244,Z244⟩,(R u18 Z1077 18),Z1962,(R (R Z2934 u59 59) u61 61)⟩,⟨(R u65 Z449 65),Z1248,Z2102,Z3337⟩,⟨(R u15 Z622 15),Z1428,(R u125 Z2322 125),Z3644⟩,⟨(R u82 Z907 82),Z1779,(R (R Z2646 u119 119) u123 123),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3896,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z966 u81 81),(R u98 Z1829 98),(R Z2696 u114 114)⟩,⟨⟨(R u15 Z317 15),Z4104,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1151 u31 31) u55 55),Z2018,(R (R Z3012 u114 114) u126 126)⟩,⟨(R u15 Z517 15),(R u18 Z1303 18),(R u98 Z2160 98),Z3488⟩,⟨Z718,(R u125 Z1480 125),(R Z2380 u126 126),Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3924,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1008 82),Z1881,Z2757⟩,⟨⟨Z384,Z4124,Z384,Z384⟩,(R u32 Z1187 32),Z2045,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z554,(R (R Z1363 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨(R u15 Z778 15),(R (R Z1549 u96 96) u126 126),Z2459,Z3764⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3952,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1052,(R u98 Z1932 98),(R Z2884 u55 55)⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,Z2070,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z605,(R u32 Z1399 32),Z2276,Z3616⟩,⟨Z814,Z1751,Z2594,Z3823⟩⟩,⟨⟨⟨Z281,Z4044,Z281,Z281⟩,(R u18 Z1089 18),(R Z1982 u55 55),(R u125 Z2944 125)⟩,⟨(R Z484 u2 2),(R Z1259 u17 17),(R Z2112 u97 97),Z3385⟩,⟨(R u15 Z632 15),Z1440,Z2331,Z3668⟩,⟨Z924,Z1791,Z2654,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3906,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z971 18),(R Z1850 u108 108),Z2707⟩,⟨⟨Z329,Z4110,Z329,Z329⟩,Z1156,Z2025,Z3085⟩,⟨(R u15 Z524 15),(R u82 Z1322 82),Z2170,Z3495⟩,⟨Z722,(R u125 Z1493 125),(R u63 (R u15 Z2392 15) 63),Z3735⟩⟩,⟨⟨⟨Z139,Z3931,Z139,Z139⟩,(R u82 Z1012 82),Z1894,Z2783⟩,⟨⟨Z395,Z4130,Z395,Z395⟩,(R u32 Z1196 32),Z2052,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R Z561 u79 79),Z1369,Z2228,Z3575⟩,⟨(R u15 Z782 15),(R u32 Z1620 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3787⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3958,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1064,(R u98 Z1942 98),Z2904⟩,⟨⟨(R u1 Z424 1),(R (R Z4161 u62 62) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1233 u96 96),Z2080,Z3321⟩,⟨(R Z614 u108 108),(R u32 Z1406 32),(R Z2299 u61 61),Z3620⟩,⟨(R (R Z824 u79 79) u96 96),Z1764,(R (R Z2619 u55 55) u59 59),Z3831⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4049 u62 62) u126 126),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1109 82),Z1991,(R u125 Z2955 125)⟩,⟨Z491,Z1265,Z2117,Z3424⟩,⟨Z650,(R Z1445 u96 96),(R Z2354 u62 62),Z3683⟩,⟨(R Z938 u17 17),(R Z1796 u97 97),(R Z2671 u50 50),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3912,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z982 18),Z1860,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z336,Z4114,Z336,Z336⟩,(R Z1176 u95 95),Z2033,(R Z3093 u59 59)⟩,⟨(R u15 Z531 15),(R u82 Z1329 82),(R Z2193 u59 59),Z3505⟩,⟨(R u15 Z729 15),(R u32 Z1502 32),(R u63 Z2399 63),Z3741⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3937,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1032,(R Z1904 u97 97),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z400,Z4136,Z400,Z400⟩,(R u32 Z1202 32),Z2056,(R (R u125 Z3175 125) u126 126)⟩,⟨Z569,(R Z1388 u95 95),Z2232,Z3582⟩,⟨(R u15 Z786 15),(R u32 (R Z1630 u31 31) 32),Z2488,Z3794⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1072 u81 81),(R u98 Z1949 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4165,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1239,Z2091,Z3327⟩,⟨Z618,(R u32 Z1413 32),(R u125 Z2308 125),Z3637⟩,⟨(R u18 Z890 18),(R Z1769 u33 33),(R (R Z2641 u119 119) u123 123),Z3839⟩⟩,⟨⟨⟨Z300,Z4056,Z300,Z300⟩,(R u82 Z1119 82),(R (R Z2008 u111 111) u119 119),Z2965⟩,⟨Z501,Z1277,(R u34 Z2128 34),Z3445⟩,⟨Z663,Z1453,Z2359,Z3691⟩,⟨Z950,(R u34 Z1802 34),Z2680,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3885,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z962,(R u34 Z1815 34),Z2693⟩,⟨⟨Z310,Z4063,Z310,Z310⟩,Z1132,Z2014,Z2994⟩,⟨Z512,(R u18 Z1293 18),(R u98 Z2148 98),Z3464⟩,⟨(R Z670 u79 79),(R (R Z1470 u31 31) u61 61),(R Z2376 u126 126),Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3917 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),(R Z1875 u33 33),(R Z2749 u119 119)⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,(R (R Z1181 u95 95) u119 119),Z2042,(R (R Z3119 u123 123) u128 128)⟩,⟨Z546,Z1341,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3540⟩,⟨(R (R u15 Z749 15) u31 31),Z1532,Z2448,Z3760⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3949,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1046 u17 17),(R u34 Z1916 34),(R Z2880 u55 55)⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,Z1215,Z2064,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z590,(R (R Z1393 u95 95) u123 123),Z2241,Z3602⟩,⟨Z795,(R u98 Z1739 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3810⟩⟩,⟨⟨⟨Z275,Z4039,Z275,Z275⟩,(R u18 Z1081 18),Z1965,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u65 Z450 65),Z1251,Z2103,Z3339⟩,⟨Z628,Z1429,(R Z2324 u111 111),Z3649⟩,⟨(R u82 Z910 82),Z1780,Z2647,Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3900,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z967 u81 81),(R u98 Z1837 98),(R Z2697 u114 114)⟩,⟨⟨(R u15 Z318 15),Z4105,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R Z1153 u31 31) u55 55),Z2019,(R (R Z3016 u114 114) u126 126)⟩,⟨(R u15 Z518 15),(R u18 Z1305 18),(R u98 Z2161 98),Z3489⟩,⟨Z719,(R u125 Z1482 125),(R u63 Z2385 63),Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3928,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1009 82),Z1882,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z386,Z4127,Z386,Z386⟩,(R u32 Z1190 32),Z2046,(R (R Z3123 u108 108) u128 128)⟩,⟨Z558,(R (R Z1364 u31 31) u59 59),Z2224,Z3559⟩,⟨(R u15 Z779 15),(R (R Z1550 u96 96) u126 126),Z2460,Z3765⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3955,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1053,(R u98 Z1936 98),Z2897⟩,⟨⟨(R u1 Z420 1),(R (R Z4157 u62 62) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1229 u96 96),Z2074,Z3317⟩,⟨Z608,(R u32 Z1400 32),Z2283,Z3617⟩,⟨Z816,Z1752,Z2610,Z3826⟩⟩,⟨⟨⟨Z287,Z4045,Z287,Z287⟩,(R u18 Z1094 18),(R Z1983 u55 55),(R u125 Z2945 125)⟩,⟨Z486,(R Z1260 u17 17),(R Z2114 u97 97),Z3399⟩,⟨(R u15 Z633 15),(R Z1441 u96 96),Z2333,Z3670⟩,⟨Z926,Z1792,Z2655,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3907,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),Z1852,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z330,Z4111,Z330,Z330⟩,Z1158,Z2028,Z3087⟩,⟨(R u15 Z525 15),(R u82 Z1323 82),Z2174,Z3496⟩,⟨Z723,(R Z1494 u95 95),(R u63 Z2394 63),Z3737⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,Z1023,(R Z1900 u97 97),Z2795⟩,⟨⟨Z397,Z4131,Z397,Z397⟩,(R u32 Z1197 32),Z2053,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R Z563 u79 79),Z1370,Z2229,Z3577⟩,⟨(R u32 (R u15 Z783 15) 32),(R u32 Z1623 32),(R (R Z2485 u111 111) u128 128),Z3789⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3959,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1065,(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4162,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1234 u96 96),Z2083,Z3323⟩,⟨(R Z615 u108 108),(R u32 Z1407 32),(R Z2300 u61 61),Z3632⟩,⟨(R (R Z826 u79 79) u96 96),Z1765,(R (R Z2620 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4053,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),Z1997,(R u125 Z2956 125)⟩,⟨Z492,Z1267,(R u34 Z2119 34),Z3432⟩,⟨Z651,(R Z1446 u96 96),(R Z2355 u62 62),Z3684⟩,⟨(R Z940 u17 17),Z1799,(R Z2673 u50 50),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3913,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z983 18),Z1866,(R u125 Z2731 125)⟩,⟨⟨Z342,Z4115,Z342,Z342⟩,(R (R Z1177 u95 95) u119 119),Z2034,(R Z3094 u59 59)⟩,⟨Z532,(R u82 Z1331 82),(R Z2195 u59 59),Z3517⟩,⟨(R u15 Z735 15),(R u32 Z1503 32),(R u63 (R u15 Z2401 15) 63),Z3745⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3938,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1038,Z1905,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z401,Z4137,Z401,Z401⟩,Z1205,Z2057,(R u63 Z3235 63)⟩,⟨Z572,(R (R Z1389 u95 95) u123 123),Z2233,Z3589⟩,⟨(R u32 (R u15 Z787 15) 32),(R u32 (R Z1631 u31 31) 32),Z2499,Z3799⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4032,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1074 u81 81),(R u98 Z1950 98),Z2912⟩,⟨⟨(R u65 Z443 65),(R (R Z4166 u62 62) u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1242,Z2093,Z3328⟩,⟨(R u15 Z619 15),Z1418,Z2309,Z3639⟩,⟨(R u18 Z891 18),(R Z1770 u33 33),(R (R Z2642 u119 119) u123 123),Z3841⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4059,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1120 82),(R (R Z2009 u111 111) u119 119),Z2968⟩,⟨Z504,(R Z1285 u81 81),(R u34 Z2131 34),Z3458⟩,⟨Z664,Z1455,Z2362,Z3696⟩,⟨Z951,(R u34 Z1810 34),Z2681,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,Z963,(R u98 Z1826 98),(R Z2694 u114 114)⟩,⟨⟨(R u15 Z314 15),(R (R Z4064 u62 62) u126 126),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1135,Z2016,Z2995⟩,⟨(R u15 Z513 15),(R u18 Z1297 18),(R u98 Z2151 98),Z3465⟩,⟨Z671,(R (R Z1471 u31 31) u61 61),(R Z2378 u126 126),Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3918,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),(R Z1877 u33 33),Z2753⟩,⟨⟨Z363,Z4122,Z363,Z363⟩,Z1182,Z2043,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z547,Z1343,(R (R Z2220 u108 108) u123 123),Z3543⟩,⟨(R (R u15 Z750 15) u31 31),Z1534,Z2456,Z3762⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3950,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1048 u17 17),(R u34 Z1917 34),(R Z2881 u55 55)⟩,⟨⟨(R u1 Z411 1),Z4154,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1218,Z2065,(R u63 Z3272 63)⟩,⟨Z597,Z1394,Z2242,Z3613⟩,⟨(R u32 Z796 32),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3813⟩⟩,⟨⟨⟨Z276,Z4040,Z276,Z276⟩,(R u18 Z1083 18),Z1971,(R (R Z2938 u59 59) u61 61)⟩,⟨(R u65 Z452 65),Z1254,Z2106,Z3341⟩,⟨(R u15 Z630 15),Z1430,Z2329,Z3651⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1789,Z2652,Z3849⟩⟩⟩,⟨⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R Z969 u81 81),(R u98 Z1838 98),(R Z2699 u114 114)⟩,⟨⟨(R u15 Z320 15),Z4108,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1154 u31 31) u55 55),Z2020,(R (R Z3017 u114 114) u126 126)⟩,⟨(R u15 Z519 15),(R u18 Z1306 18),(R u98 Z2163 98),Z3491⟩,⟨Z720,(R u125 Z1491 125),(R u63 Z2388 63),Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3929,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1010 82),Z1892,(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z387,Z4128,Z387,Z387⟩,(R u32 Z1191 32),Z2047,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R Z559 u79 79),(R (R Z1366 u31 31) u59 59),Z2226,Z3560⟩,⟨(R u32 (R u15 Z780 15) 32),(R (R Z1552 u96 96) u126 126),Z2476,Z3773⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3956,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1057,(R u98 Z1937 98),Z2898⟩,⟨⟨(R u1 Z421 1),Z4158,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1230 u96 96),Z2076,Z3318⟩,⟨Z612,(R u32 Z1401 32),Z2285,Z3618⟩,⟨Z818,Z1754,(R (R Z2615 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨Z288,Z4046,Z288,Z288⟩,(R u82 Z1103 82),(R Z1984 u55 55),Z2946⟩,⟨Z488,Z1262,(R Z2115 u97 97),Z3412⟩,⟨(R u15 Z634 15),(R Z1442 u96 96),Z2342,Z3680⟩,⟨Z935,(R Z1794 u97 97),Z2656,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3908,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),Z1854,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z332,Z4112,Z332,Z332⟩,Z1161,Z2029,Z3091⟩,⟨(R u15 Z529 15),(R u82 Z1325 82),Z2179,Z3498⟩,⟨(R u15 Z725 15),Z1500,(R u63 Z2396 63),Z3738⟩⟩,⟨⟨⟨Z184,Z3935,Z184,Z184⟩,Z1025,(R Z1901 u97 97),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z398,(R (R Z4132 u62 62) u126 126),Z398,Z398⟩,(R u32 Z1199 32),Z2054,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R Z564 u79 79),Z1375,Z2230,Z3578⟩,⟨(R u15 Z784 15),(R u32 (R Z1627 u31 31) 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3791⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3960 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1070 u81 81),(R u98 Z1944 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4163,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,(R Z2086 u33 33),Z3324⟩,⟨(R Z616 u108 108),(R u32 Z1411 32),(R Z2302 u61 61),Z3633⟩,⟨(R (R Z827 u79 79) u96 96),Z1766,Z2623,Z3835⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4054,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),(R u125 Z2957 125)⟩,⟨Z497,Z1273,(R u34 Z2122 34),Z3437⟩,⟨Z652,Z1447,Z2356,Z3686⟩,⟨(R Z941 u17 17),(R u34 Z1800 34),Z2678,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3914,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z985 18),Z1867,(R u125 Z2734 125)⟩,⟨⟨Z345,Z4118,Z345,Z345⟩,(R Z1178 u119 119),Z2039,(R Z3096 u59 59)⟩,⟨Z536,(R u82 Z1332 82),(R Z2196 u59 59),Z3521⟩,⟨(R (R u15 Z745 15) u31 31),(R u32 Z1512 32),(R u63 (R u15 Z2402 15) 63),Z3749⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3939 u62 62) u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1039,(R u34 Z1906 34),Z2859⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,Z1211,Z2059,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z574,(R (R Z1390 u95 95) u123 123),Z2235,Z3591⟩,⟨(R u32 Z789 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3800⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4033 u62 62) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1075 u81 81),Z1955,Z2922⟩,⟨⟨(R u65 Z446 65),(R (R Z4167 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1245,Z2094,Z3333⟩,⟨(R u15 Z620 15),Z1423,(R u125 Z2310 125),Z3641⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1777,(R Z2643 u119 119),Z3842⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4060,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1126,(R (R Z2010 u111 111) u119 119),Z2969⟩,⟨(R Z509 u66 66),(R Z1286 u81 81),(R u34 Z2134 34),Z3460⟩,⟨(R Z666 u79 79),Z1464,Z2364,Z3703⟩,⟨Z952,(R u34 Z1811 34),Z2682,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z964 u81 81),(R u98 Z1828 98),(R Z2695 u114 114)⟩,⟨⟨(R u15 Z315 15),Z4103,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1141,Z2017,Z3007⟩,⟨Z516,(R u18 Z1299 18),(R u98 Z2152 98),Z3467⟩,⟨Z694,(R (R Z1473 u31 31) u61 61),(R Z2379 u126 126),Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1007 82),Z1880,Z2756⟩,⟨⟨Z378,(R (R Z4123 u62 62) u126 126),Z378,Z378⟩,(R u32 Z1184 32),Z2044,(R (R Z3121 u108 108) u123 123)⟩,⟨Z548,Z1344,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3546⟩,⟨Z777,(R (R Z1548 u96 96) u126 126),Z2458,Z3763⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3951,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1051,(R u34 Z1922 34),(R Z2883 u55 55)⟩,⟨⟨(R u1 Z414 1),Z4155,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1224,Z2067,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z603,(R u32 Z1395 32),Z2247,Z3614⟩,⟨(R u32 Z797 32),Z1746,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3817⟩⟩,⟨⟨⟨Z277,Z4041,Z277,Z277⟩,(R u18 Z1087 18),(R Z1979 u55 55),(R u125 Z2943 125)⟩,⟨Z455,(R Z1256 u17 17),(R Z2111 u97 97),Z3382⟩,⟨(R u15 Z631 15),Z1436,Z2330,Z3665⟩,⟨Z917,Z1790,Z2653,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3902,(R u1 Z89 1),(R u1 Z89 1)⟩,Z970,(R u98 Z1841 98),Z2700⟩,⟨⟨Z323,Z4109,Z323,Z323⟩,(R (R Z1155 u31 31) u55 55),Z2021,Z3071⟩,⟨Z522,(R u82 Z1316 82),(R Z2166 u108 108),Z3493⟩,⟨Z721,(R u125 Z1492 125),(R u63 Z2390 63),Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1011 82),Z1893,Z2782⟩,⟨⟨Z394,Z4129,Z394,Z394⟩,Z1192,Z2051,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R Z560 u79 79),(R (R Z1367 u31 31) u59 59),Z2227,Z3561⟩,⟨(R u15 Z781 15),(R u32 Z1617 32),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3774⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3957,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1063,(R u98 Z1938 98),Z2901⟩,⟨⟨(R u1 Z423 1),Z4160,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1232 u96 96),Z2077,Z3319⟩,⟨(R Z613 u108 108),Z1404,(R Z2297 u61 61),Z3619⟩,⟨Z821,Z1763,(R (R Z2616 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨Z289,Z4048,Z289,Z289⟩,(R u82 Z1107 82),Z1985,Z2948⟩,⟨Z489,Z1264,(R Z2116 u97 97),Z3417⟩,⟨Z643,(R Z1443 u96 96),Z2344,Z3682⟩,⟨Z936,(R Z1795 u97 97),(R Z2670 u50 50),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3909,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z981 18),Z1855,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z333,(R (R Z4113 u62 62) u126 126),Z333,Z333⟩,Z1167,Z2031,(R Z3092 u59 59)⟩,⟨(R u15 Z530 15),(R u82 Z1328 82),(R Z2191 u59 59),Z3500⟩,⟨(R u15 Z726 15),(R u32 Z1501 32),(R u63 (R u15 Z2398 15) 63),Z3739⟩⟩,⟨⟨⟨Z185,Z3936,Z185,Z185⟩,Z1027,(R Z1903 u97 97),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z399,Z4135,Z399,Z399⟩,(R u32 Z1200 32),Z2055,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z565,Z1381,Z2231,Z3579⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 (R Z1629 u31 31) 32),(R (R Z2487 u108 108) u128 128),Z3793⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4017,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1071 u81 81),(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z4164 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1236,(R Z2088 u33 33),Z3325⟩,⟨(R Z617 u108 108),(R u32 Z1412 32),Z2307,Z3635⟩,⟨(R (R Z828 u79 79) u96 96),(R Z1768 u33 33),Z2630,Z3837⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4055,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1115 82),(R Z2006 u111 111),(R Z2962 u123 123)⟩,⟨Z498,Z1274,(R u34 Z2125 34),Z3439⟩,⟨Z653,Z1452,Z2357,Z3688⟩,⟨Z948,(R u34 Z1801 34),Z2679,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3915,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z997 82),Z1868,(R u125 Z2735 125)⟩,⟨⟨(R Z347 u79 79),Z4119,(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1179 u95 95) u119 119),Z2040,Z3112⟩,⟨Z541,(R u82 Z1334 82),Z2211,Z3524⟩,⟨(R (R u15 Z747 15) u31 31),(R u32 Z1514 32),Z2435,Z3756⟩⟩,⟨⟨⟨Z194,Z3944,Z194,Z194⟩,Z1043,(R u34 Z1910 34),Z2872⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,Z1212,Z2060,(R u63 Z3269 63)⟩,⟨Z575,(R Z1391 u123 123),Z2236,Z3595⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3803⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4034,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,Z1958,(R (R Z2933 u59 59) u61 61)⟩,⟨(R u65 Z447 65),Z1247,Z2100,Z3335⟩,⟨(R u15 Z621 15),Z1424,(R u125 Z2319 125),Z3642⟩,⟨(R u82 Z906 82),Z1778,(R (R Z2645 u119 119) u123 123),Z3845⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4061,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1129,Z2011,(R (R Z2990 u50 50) u62 62)⟩,⟨(R Z510 u66 66),Z1288,(R u34 Z2135 34),Z3462⟩,⟨(R Z667 u79 79),(R Z1468 u31 31),Z2368,Z3706⟩,⟨Z960,(R u34 Z1812 34),Z2690,Z3883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
