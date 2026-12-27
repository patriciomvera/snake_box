import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12953559217) (lf 66528306077785) (lf 141838208024582)) (node (lf 3691192343) (lf 1504246261309063182) (lf 3359035) (lf 3691192343)) (node (lf 10846928735012546469894) (lf 53332287348809) (lf 3473791) (lf 10846928735012546469894)) (node (lf 864788446912544936) (lf 1612345298024710182) (lf 864788446912544936) (lf 864788446912544936))) (node (node (lf 11208417415) (lf 12027736546106405347334) (lf 3129472) (lf 11208417415)) (node (lf 1253401) (lf 123709085573325) (lf 3408207) (lf 1253401)) (node (lf 1384615) (lf 123709622509721) (lf 105563317338136) (lf 1384615)) (node (lf 1548469) (lf 136904835915977) (lf 1548469) (lf 1548469))) (node (node (lf 13624500363) (lf 14027399367) (lf 3514795) (lf 13624500363)) (node (lf 19193397270) (lf 14228807826) (lf 3375457) (lf 19193397270)) (node (lf 12684992683) (lf 23220420682) (lf 105565330604086) (lf 12684992683)) (node (lf 16711606425) (lf 16175177933) (lf 16711606425) (lf 16711606425))) (node (node (lf 1204243) (lf 13691871370) (lf 3326245) (lf 1204243)) (node (lf 123705863938201) (lf 1540279456911474758) (lf 3391859) (lf 123705863938201)) (node (lf 96768768655502) (lf 12987084341976316444704) (lf 131955220676686) (lf 96768768655502)) (node (lf 1548349) (lf 132506990739664) (lf 1548349) (lf 1548349)))) (node (node (node (lf 9799024774) (lf 178126521466952) (lf 136905641238745) (lf 9799024774)) (node (lf 5838659603) (lf 113813078204559) (lf 3522875) (lf 5838659603)) (node (lf 127005338443943) (lf 66526426882073) (lf 1277980) (lf 127005338443943)) (node (lf 3691421747) (lf 127558852591782) (lf 3691421747) (lf 3691421747))) (node (node (lf 92369178402950) (lf 127008023060679) (lf 8657969249) (lf 92369178402950)) (node (lf 14563877015) (lf 132506252353743) (lf 3539279) (lf 14563877015)) (node (lf 1908905) (lf 136904298930389) (lf 126454038577176) (lf 1908905)) (node (lf 170427993702438) (lf 1117024664621465768) (lf 170427993702438) (lf 170427993702438))) (node (node (lf 112161729912970) (lf 14564335817) (lf 3244303) (lf 112161729912970)) (node (lf 1318945) (lf 6241853525) (lf 3457383) (lf 1318945)) (node (lf 15906349229) (lf 6510321741) (lf 126456051843126) (lf 15906349229)) (node (lf 12953395353) (lf 131957301805228) (lf 12953395353) (lf 12953395353))) (node (node (lf 14161207443) (lf 7315628109) (lf 3440943) (lf 14161207443)) (node (lf 123156108116120) (lf 119311441748119) (lf 3342709) (lf 123156108116120)) (node (lf 35737416622121) (lf 123709890896033) (lf 131955757547606) (lf 35737416622121)) (node (lf 11658630518499183001628) (lf 1085497268139327664) (lf 11658630518499183001628) (lf 11658630518499183001628)))) (node (node (node (lf 4764852231) (lf 14228750536) (lf 136905574121688) (lf 4764852231)) (node (lf 84023517546404981246148614) (lf 114363102445710) (lf 3473729) (lf 84023517546404981246148614)) (node (lf 819750800968704134) (lf 53332287234073) (lf 1687630) (lf 819750800968704134)) (node (lf 450611) (lf 66528037642343) (lf 450611) (lf 450611))) (node (node (lf 5033287691) (lf 1035941177416278150) (lf 3187075) (lf 5033287691)) (node (lf 7969714099905612644488) (lf 1080987069898653896) (lf 3490135) (lf 7969714099905612644488)) (node (lf 352267) (lf 123709622395033) (lf 113260167282716) (lf 352267)) (node (lf 12282290327) (lf 7315677259) (lf 12282290327) (lf 12282290327))) (node (node (lf 3154239495) (lf 8560262142083443769480) (lf 3408159) (lf 3154239495)) (node (lf 4362346521) (lf 14295916693) (lf 3457387) (lf 4362346521)) (node (lf 1360113478899417126) (lf 15101305037) (lf 117660629778496) (lf 1360113478899417126)) (node (lf 864791196094234776) (lf 70926083956785) (lf 864791196094234776) (lf 864791196094234776))) (node (node (lf 46732801122323) (lf 14832771277) (lf 3211569) (lf 46732801122323)) (node (lf 1417385) (lf 972895731106496662) (lf 3449251) (lf 1417385)) (node (lf 11216124826914795126824) (lf 123709823778976) (lf 136354475212896) (lf 11216124826914795126824)) (node (lf 12953559213) (lf 2007157) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 9597689991) (lf 56630687899719) (lf 1941725) (lf 9597689991)) (node (lf 118209782145171) (lf 53331750412361) (lf 3195205) (lf 118209782145171)) (node (lf 1035927981531652230) (lf 136903762043093) (lf 1966192) (lf 1035927981531652230)) (node (lf 7852171315) (lf 66528037642281) (lf 7852171315) (lf 7852171315))) (node (node (lf 10403045515) (lf 5973286983) (lf 3326211) (lf 10403045515)) (node (lf 8117414157133615939724) (lf 712787) (lf 3473755) (lf 8117414157133615939724)) (node (lf 11678343306) (lf 9150562459341049888920) (lf 136349911810076) (lf 11678343306)) (node (lf 12953510057) (lf 199018181902378) (lf 12953510057) (lf 12953510057))) (node (node (lf 113811198697611) (lf 5302214667) (lf 3522847) (lf 113811198697611)) (node (lf 53328528777241) (lf 9003002018649834406036) (lf 3375473) (lf 53328528777241)) (node (lf 97318524477583) (lf 14832738461) (lf 136352327729216) (lf 97318524477583)) (node (lf 172627352502314) (lf 132507057856721) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 954862087250813074) (lf 1695823) (lf 3424567) (lf 954862087250813074)) (node (lf 1368103) (lf 118211594469526) (lf 3359103) (lf 1368103)) (node (lf 132503030849705) (lf 1892455) (lf 132503030849705) (lf 132503030849705)) (node (lf 1581121) (lf 16712114389) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 1138823) (lf 12953559201) (lf 1693423836756607080) (lf 1138823)) (node (lf 5838675991) (lf 1504246261309030414) (lf 3391803) (lf 5838675991)) (node (lf 10847144907794660253702) (lf 66526963769431) (lf 3506559) (lf 10847144907794660253702)) (node (lf 1080961229026328744) (lf 128108608413863) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 13355901063) (lf 118211393167559) (lf 8658034801) (lf 13355901063)) (node (lf 10330573015638421454868) (lf 132505178595533) (lf 3440975) (lf 10330573015638421454868)) (node (lf 15637749927) (lf 136903762043081) (lf 113259898847256) (lf 15637749927)) (node (lf 1482901) (lf 136904835915945) (lf 1482901) (lf 1482901))) (node (node (lf 95118293049483) (lf 14564270279) (lf 3547567) (lf 95118293049483)) (node (lf 19193397262) (lf 1744981) (lf 3490145) (lf 19193397262)) (node (lf 15906218155) (lf 23220338762) (lf 113261912113206) (lf 15906218155)) (node (lf 12953493657) (lf 16175177901) (lf 12953493657) (lf 12953493657))) (node (node (lf 3422740499) (lf 5436448843) (lf 3162407) (lf 3422740499)) (node (lf 123708011454621) (lf 1540279456911474710) (lf 3424627) (lf 123708011454621)) (node (lf 96218677297294) (lf 12987084341976316379168) (lf 136353267253326) (lf 96218677297294)) (node (lf 4362575925) (lf 132506990739632) (lf 4362575925) (lf 4362575925)))) (node (node (node (lf 1105927) (lf 1679561) (lf 16712114409) (lf 1105927)) (node (lf 3691175943) (lf 114363102478534) (lf 3178813) (lf 3691175943)) (node (lf 127005875314855) (lf 66526963769429) (lf 1425454) (lf 127005875314855)) (node (lf 3557187603) (lf 127558852591782) (lf 3557187603) (lf 3557187603))) (node (node (lf 109962438189190) (lf 127008023109831) (lf 8657969217) (lf 109962438189190)) (node (lf 14563877013) (lf 132506252353741) (lf 3408215) (lf 14563877013)) (node (lf 1400875) (lf 123709622493337) (lf 131951596797976) (lf 1400875)) (node (lf 170427993702422) (lf 1080992019110232232) (lf 170427993702422) (lf 170427993702422))) (node (node (lf 1171471) (lf 15638077641) (lf 3211543) (lf 1171471)) (node (lf 2214830105) (lf 14564368595) (lf 3309929) (lf 2214830105)) (node (lf 8707709976289488486540) (lf 6510321693) (lf 131953610063926) (lf 8707709976289488486540)) (node (lf 16711688361) (lf 1974385) (lf 16711688361) (lf 16711688361))) (node (node (lf 14161240211) (lf 14027432139) (lf 3457327) (lf 14161240211)) (node (lf 123158188531864) (lf 119311441649815) (lf 3252619) (lf 123158188531864)) (node (lf 62126769446959) (lf 123709622460577) (lf 136353804124246) (lf 62126769446959)) (node (lf 106115557138589) (lf 203417436569682) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 2617434119) (lf 1630279) (lf 2007277) (lf 2617434119)) (node (lf 118207768879251) (lf 113813011087502) (lf 3522881) (lf 118207768879251)) (node (lf 1035927981531660455) (lf 66526963769369) (lf 1753174) (lf 1035927981531660455)) (node (lf 417811) (lf 62129454243881) (lf 417811) (lf 417811))) (node (node (lf 9597722763) (lf 1035945575462789254) (lf 3195139) (lf 9597722763)) (node (lf 10403070090) (lf 1728595) (lf 3539287) (lf 10403070090)) (node (lf 96218878664843) (lf 136904298930329) (lf 123155772080156) (lf 96218878664843)) (node (lf 100617260679318) (lf 199018853187658) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 5301723143) (lf 1663051) (lf 3440927) (lf 5301723143)) (node (lf 6509830169) (lf 14832836821) (lf 3506539) (lf 6509830169)) (node (lf 1360113478899417102) (lf 123709890863261) (lf 123158187999296) (lf 1360113478899417102)) (node (lf 1116998272919437480) (lf 13577380161132188991568) (lf 1116998272919437480) (lf 1116998272919437480))) (node (node (lf 86321931657363) (lf 15906513101) (lf 3391797) (lf 86321931657363)) (node (lf 1482921) (lf 118761685926038) (lf 3187075) (lf 1482921)) (node (lf 106114751783085) (lf 123709555343520) (lf 131956831289446) (lf 106114751783085)) (node (lf 12953559197) (lf 8121131061) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 10134610055) (lf 56630687948871) (lf 1941693) (lf 10134610055)) (node (lf 118209782145159) (lf 62128917192783) (lf 3293509) (lf 118209782145159)) (node (lf 3288670247) (lf 119311441764505) (lf 2031736) (lf 3288670247)) (node (lf 7852236853) (lf 13282196226605859799080) (lf 7852236853) (lf 7852236853))) (node (node (lf 11476787339) (lf 7047028807) (lf 3350935) (lf 11476787339)) (node (lf 8117414155484147122316) (lf 5839151123) (lf 3490139) (lf 8117414155484147122316)) (node (lf 1417261) (lf 6241804363) (lf 105564793733166) (lf 1417261)) (node (lf 12953510041) (lf 1941613) (lf 12953510041) (lf 12953510041))) (node (node (lf 113811198697607) (lf 5302214667) (lf 3178789) (lf 113811198697607)) (node (lf 53330676293661) (lf 1761367) (lf 3457393) (lf 53330676293661)) (node (lf 792729753094504590) (lf 1843297) (lf 117661569302606) (lf 792729753094504590)) (node (lf 21072674866) (lf 132507057856689) (lf 21072674866) (lf 21072674866))) (node (node (lf 1237015) (lf 44535523139599) (lf 3473719) (lf 1237015)) (node (lf 56628003282983) (lf 1777753) (lf 3383707) (lf 56628003282983)) (node (lf 132504104607919) (lf 1612345848116297798) (lf 132504104607919) (lf 132504104607919)) (node (lf 1441222253865304096) (lf 16712114357) (lf 1441222253865304096) (lf 1441222253865304096))))) (node (node (node (node (lf 1204359) (lf 12953460897) (lf 1693423836756607064) (lf 1204359)) (node (lf 47832447000599) (lf 1504245711217672206) (lf 3473723) (lf 47832447000599)) (node (lf 10847144912192706764806) (lf 53332287348761) (lf 3539327) (lf 10847144912192706764806)) (node (lf 1080969475564863656) (lf 15571148998) (lf 1080969475564863656) (lf 1080969475564863656))) (node (node (lf 13356032135) (lf 127007486189767) (lf 8658034785) (lf 13356032135)) (node (lf 10268893333) (lf 123709085573321) (lf 3457359) (lf 10268893333)) (node (lf 1450153) (lf 119311441666201) (lf 117657945423896) (lf 1450153)) (node (lf 2007221) (lf 136905372803273) (lf 2007221) (lf 2007221))) (node (node (lf 112711552966797) (lf 15638012103) (lf 3383707) (lf 112711552966797)) (node (lf 157232310435854) (lf 5973385299) (lf 3514795) (lf 157232310435854)) (node (lf 12685025453) (lf 1810525) (lf 117659958689846) (lf 12685025453)) (node (lf 16711688373) (lf 132507057627309) (lf 16711688373) (lf 16711688373))) (node (node (lf 5570224147) (lf 6241755211) (lf 3211559) (lf 5570224147)) (node (lf 123708011454617) (lf 1540279456911376406) (lf 3178869) (lf 123708011454617)) (node (lf 1450033) (lf 12987084341976047943712) (lf 123159664394326) (lf 1450033)) (node (lf 4362575917) (lf 132506990543024) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 1543626759) (lf 1745097) (lf 16712114393) (lf 1543626759)) (node (lf 5838659591) (lf 936862535504150670) (lf 3350935) (lf 5838659591)) (node (lf 100617059360903) (lf 53332287332377) (lf 1490998) (lf 100617059360903)) (node (lf 434227) (lf 15503769766) (lf 434227) (lf 434227))) (node (node (lf 1138699) (lf 118211393151111) (lf 8657838145) (lf 1138699)) (node (lf 10805780617) (lf 132506252353737) (lf 3424599) (lf 10805780617)) (node (lf 368683) (lf 136903762026649) (lf 136349643374616) (lf 368683)) (node (lf 170427993604118) (lf 1117020816129196200) (lf 170427993604118) (lf 170427993604118))) (node (node (lf 3154239499) (lf 14027399305) (lf 3375385) (lf 3154239499)) (node (lf 4362346525) (lf 14832804051) (lf 3391851) (lf 4362346525)) (node (lf 1433647) (lf 15101305045) (lf 136351656640566) (lf 1433647)) (node (lf 16711688345) (lf 70926084186217) (lf 16711688345) (lf 16711688345))) (node (node (lf 14161436819) (lf 14832738507) (lf 3506479) (lf 14161436819)) (node (lf 434217) (lf 118211661586583) (lf 3375481) (lf 434217)) (node (lf 62126769446957) (lf 123709823844560) (lf 126458870415456) (lf 62126769446957)) (node (lf 12953559221) (lf 203417436569650) (lf 12953559221) (lf 12953559221)))) (node (node (node (lf 4764917767) (lf 47834058006599) (lf 2007261) (lf 4764917767)) (node (lf 118207768879239) (lf 1712209) (lf 3547567) (lf 118207768879239)) (node (lf 1035923583082487942) (lf 103972048106303450790821912) (lf 1835104) (lf 1035923583082487942)) (node (lf 12081062034) (lf 66527500755017) (lf 12081062034) (lf 12081062034))) (node (node (lf 10403029131) (lf 1646665) (lf 3227907) (lf 10403029131)) (node (lf 6936696433977169445004) (lf 5839167571) (lf 3211609) (lf 6936696433977169445004)) (node (lf 11678351531) (lf 136903761928345) (lf 126454307012636) (lf 11678351531)) (node (lf 12953510069) (lf 199018853187626) (lf 12953510069) (lf 12953510069))) (node (node (lf 5301985295) (lf 5302231115) (lf 3473695) (lf 5301985295)) (node (lf 6510092321) (lf 16443449557) (lf 3178861) (lf 6510092321)) (node (lf 1360113478899384334) (lf 15101304989) (lf 126456722931776) (lf 1360113478899384334)) (node (lf 1116992775226982552) (lf 13577380161132188991536) (lf 1116992775226982552) (lf 1116992775226982552))) (node (node (lf 117108525703317) (lf 14027432077) (lf 3359031) (lf 117108525703317)) (node (lf 1482925) (lf 972895731106496662) (lf 3219847) (lf 1482925)) (node (lf 132503030849709) (lf 1013430876934635680) (lf 136354877866086) (lf 132503030849709)) (node (lf 12685058205) (lf 66528305913909) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 11208351879) (lf 47834057990151) (lf 16443613405) (lf 11208351879)) (node (lf 819738705199775878) (lf 62128917192781) (lf 3342661) (lf 819738705199775878)) (node (lf 7046832169) (lf 123709622509769) (lf 85772107743256) (lf 7046832169)) (node (lf 11363716799950764785684) (lf 136905372803303) (lf 11363716799950764785684) (lf 11363716799950764785684))) (node (node (lf 13624270987) (lf 5973352521) (lf 3449251) (lf 13624270987)) (node (lf 8117414157133615890572) (lf 118211795902611) (lf 3539291) (lf 8117414157133615890572)) (node (lf 4094009387) (lf 190221686292554) (lf 123156980039726) (lf 4094009387)) (node (lf 16711688375) (lf 7584194605) (lf 16711688375) (lf 16711688375))) (node (node (lf 95667109314694) (lf 614411) (lf 3195173) (lf 95667109314694)) (node (lf 53330676293657) (lf 48934106587159) (lf 3482023) (lf 53330676293657)) (node (lf 96768768688294) (lf 53332555800657) (lf 123159127523406) (lf 96768768688294)) (node (lf 21072674858) (lf 132507057660081) (lf 21072674858) (lf 21072674858))) (node (node (lf 1677910035) (lf 43435743043599) (lf 3506487) (lf 1677910035)) (node (lf 56628540203047) (lf 53332287348821) (lf 3408255) (lf 56628540203047)) (node (lf 132504104607917) (lf 1612345848116297766) (lf 132504104607917) (lf 132504104607917)) (node (lf 11806492703664571285536) (lf 136355885252788) (lf 11806492703664571285536) (lf 11806492703664571285536))))) (node (node (node (node (lf 1204363) (lf 106115489988768) (lf 1693423836756508760) (lf 1204363)) (node (lf 3691175955) (lf 114912858267791) (lf 3506491) (lf 3691175955)) (node (lf 100617059377319) (lf 66526426882121) (lf 1245208) (lf 100617059377319)) (node (lf 1466419) (lf 15571148966) (lf 1466419) (lf 1466419))) (node (node (lf 110511187370119) (lf 113812943986823) (lf 8658034753) (lf 110511187370119)) (node (lf 10805780631) (lf 132505178595529) (lf 3490127) (lf 10805780631)) (node (lf 15637815465) (lf 136903762043033) (lf 123155503644696) (lf 15637815465)) (node (lf 1499191) (lf 136905372803241) (lf 1499191) (lf 1499191))) (node (node (lf 112160656171146) (lf 13490512009) (lf 3162383) (lf 112160656171146)) (node (lf 19193315342) (lf 7852433491) (lf 3424615) (lf 19193315342)) (node (lf 15906250925) (lf 6510321749) (lf 123157516910646) (lf 15906250925)) (node (lf 16711590041) (lf 15906480301) (lf 16711590041) (lf 16711590041))) (node (node (lf 10403094675) (lf 7315497035) (lf 3408175) (lf 10403094675)) (node (lf 105563922071704) (lf 1540278906820018198) (lf 3309941) (lf 105563922071704)) (node (lf 35737416622125) (lf 123709890961617) (lf 126458199326806) (lf 35737416622125)) (node (lf 4362575901) (lf 132506722107568) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 2617368583) (lf 1745101) (lf 16712016089) (lf 2617368583)) (node (lf 5838921751) (lf 114363102478478) (lf 3375425) (lf 5838921751)) (node (lf 127005875364007) (lf 66526963769417) (lf 1572928) (lf 127005875364007)) (node (lf 3691405331) (lf 1908841) (lf 3691405331) (lf 3691405331))) (node (node (lf 2885804043) (lf 963883583378350214) (lf 3162371) (lf 2885804043)) (node (lf 14563942553) (lf 1080978823360118984) (lf 3473751) (lf 14563942553)) (node (lf 385067) (lf 136904298930377) (lf 105563585773596) (lf 385067)) (node (lf 1396146124410372118) (lf 1117024664621220008) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 5301723147) (lf 15638143177) (lf 3359007) (lf 5301723147)) (node (lf 6509830173) (lf 16443416787) (lf 3441003) (lf 6509830173)) (node (lf 25841409253391) (lf 123709890928797) (lf 113262583201856) (lf 25841409253391)) (node (lf 16711491737) (lf 62129454063665) (lf 16711491737) (lf 16711491737))) (node (node (lf 1220629) (lf 15906480331) (lf 3522863) (lf 1220629)) (node (lf 160532187676712) (lf 118761685926086) (lf 3424633) (lf 160532187676712)) (node (lf 62126769446953) (lf 123709823844512) (lf 131956428636256) (lf 62126769446953)) (node (lf 106115557073053) (lf 203416228479026) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 4765048839) (lf 56630151028807) (lf 2007229) (lf 4765048839)) (node (lf 118209782161559) (lf 53331750412365) (lf 3178821) (lf 118209782161559)) (node (lf 1035927981128999046) (lf 123709622509781) (lf 1884262) (lf 1035927981128999046)) (node (lf 1482805) (lf 66527500754985) (lf 1482805) (lf 1482805))) (node (node (lf 11476770955) (lf 5436416071) (lf 3293443) (lf 11476770955)) (node (lf 8117414157133615939732) (lf 696403) (lf 3391835) (lf 8117414157133615939732)) (node (lf 11544125578) (lf 9150593986187843240136) (lf 131951865233436) (lf 11544125578)) (node (lf 16711606453) (lf 199018852991018) (lf 16711606453) (lf 16711606453))) (node (node (lf 9961593105863866925062) (lf 647243) (lf 3490079) (lf 9961593105863866925062)) (node (lf 35736342732825) (lf 14564368533) (lf 3342701) (lf 35736342732825)) (node (lf 1360112928808026126) (lf 14832803997) (lf 131954281152576) (lf 1360112928808026126)) (node (lf 4094058539) (lf 13577380161131920359472) (lf 4094058539) (lf 4094058539))) (node (node (lf 117110136348821) (lf 15906611405) (lf 3408183) (lf 117110136348821)) (node (lf 12081004712) (lf 118761685827734) (lf 3416479) (lf 12081004712)) (node (lf 106114751783081) (lf 843875) (lf 136355548954736) (lf 106114751783081)) (node (lf 12684992669) (lf 1675405039931916340) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 13355835527) (lf 56630151012359) (lf 134156258083004) (lf 13355835527)) (node (lf 963870385950048390) (lf 62128917192777) (lf 3162439) (lf 963870385950048390)) (node (lf 11879653543) (lf 136904298930391) (lf 100065759117336) (lf 11879653543)) (node (lf 1482931) (lf 132506789404841) (lf 1482931) (lf 1482931))) (node (node (lf 11476885643) (lf 7047159881) (lf 3482023) (lf 11476885643)) (node (lf 2214780943) (lf 117661972979858) (lf 3318163) (lf 2214780943)) (node (lf 11879686315) (lf 23220420690) (lf 136351119769646) (lf 11879686315)) (node (lf 16711606441) (lf 1639371844329504812) (lf 16711606441) (lf 16711606441))) (node (node (lf 113259295359110) (lf 113813212455051) (lf 3309861) (lf 113259295359110)) (node (lf 106113677893785) (lf 48934106488855) (lf 3506545) (lf 106113677893785)) (node (lf 96768768688270) (lf 12987084341976316444752) (lf 126457662455886) (lf 96768768688270)) (node (lf 21072592938) (lf 132506789224625) (lf 21072592938) (lf 21072592938))) (node (node (lf 47830433718291) (lf 1504246261309063238) (lf 3522871) (lf 47830433718291)) (node (lf 56628003266567) (lf 66526426882133) (lf 3441023) (lf 56628003266567)) (node (lf 132504104607913) (lf 1612345848116068390) (lf 132504104607913) (lf 132504104607913)) (node (lf 1441222253865205792) (lf 2039929) (lf 1441222253865205792) (lf 1441222253865205792))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15e6285816b0a1d 0xa3a2bdc2490421 0x222bec2930482 0x13ec227457f812a) (w 0x11a62788468889f 0xc4c2944581898e 0x161627d848e8b07 0x15dc2b783130a55)) (q (w 0x162606a80c08b0f 0x15b2249c4430925 0x13ba2c1c5750b06 0xc9410844ef89e2) (w 0x163600d80088b17 0x1082227c44f0981 0x13b4222c44509f2 0x130427d84f88b1f))) (q (q (w 0x164e1b285918842 0x1322240c4fb0901 0x16561c084c9887e 0xa422cbc123075d) (w 0xf400445998036 0x1676135857a8b37 0x13ec26c459f8522 0x110c22c45a189f2)) (q (w 0x168e07e815088b3 0x10122d2c16b03fd 0x140c21044058b1e 0x169e22b84410b1f) (w 0xa422d4c1e70a6d 0x35406145ab8426 0x167e2cf82928b5b 0x14522d7c12f02a5)))) (q (q (q (w 0x123c0ff45b181aa 0x144c11585168b67 0x9141c183ac8b6b 0x90412482f68b6f) (w 0x8c415182108b73 0x120424745bb8482 0x16f6165859c8903 0xe742dfc10f070d)) (q (w 0x155c29d85410aaa 0x70c07b453b8ab2 0x170e15483728b83 0x130a2e2c3a50821) (w 0x137425245c7898a 0x17261568372894b 0x172e290842d0a4d 0x11b4253c4c5094d))) (q (q (w 0x7b60f680f68b9b 0x120a21ec43d08f1 0x8422e7c45109ee 0xdcc1a8834d054a) (w 0x8ac14545d186de 0x13fe27f84208ba7 0x8441a882a106e1 0x17562e883310656)) (q (w 0x175e1a8834d0421 0x162a2ecc1c90b81 0x10fc235458b8636 0x176e150821088d7) (w 0x11f223ac4fb08e9 0x13ee22b81ad0882 0x114c256c4f10959 0x114a2efc2e50bbb))))) (q (q (q (q (w 0x110c23745e1887a 0x178e0b9820688df 0x43c0d945e583e2 0x115e22084568bcf) (w 0x110622084c306c5 0x8222f4c17301ed 0x72407b45eb892e 0x3bc21d84608bdb)) (q (w 0x11860bb85e88877 0x12da2f4c2ad0bad 0x17c625585ef89ee 0x15aa2f9c22b0521) (w 0x10ac2ac45f5884e 0x129422a45f78846 0x154c21285588bf3 0x10b421385708bf7))) (q (q (w 0x10942a645fb8bf6 0x11a423c45fd8a8e 0x7c40be820688d3 0xa2c01e805c88f3) (w 0x177c062405d8522 0x128e27884a28bbf 0x58a2ffc10f0715 0x161427c4601821e)) (q (w 0x14d20fec42103fa 0xe441bf44f983ce 0x15b4212857486ff 0x16ee2dd83e68b0b) (w 0xf941f1824b0759 0x41c0bb81608c07 0x140e26285028c0b 0xf9a303c5a70189)))) (q (q (q (w 0xac2304c249049e 0x138a158c20d041e 0x9ac13044e389e2 0x602305c2910526) (w 0x484089460d824a 0x183e27684068227 0x10ba308c13f01ed 0x422d861389e6)) (q (w 0x13dc270461581de 0x185e0b283e489c3 0x2230cc12f02ad 0x230dc05b00b2) (w 0x8ca217c431085e 0x10c6149828f0482 0x119a09fc13f026d 0x582241c48309ee))) (q (q (w 0x14fa09fc163027e 0xa9c108453f825e 0x110e22184888c3b 0x10fe26d843f0921) (w 0xff2200c40107d5 0x24c178448985aa 0x137426842f18b16 0x5040a2815e8923)) (q (w 0x187e08f815e89b7 0xeda310c19103b5 0x13dc2664623825e 0xa42312c477099b) (w 0xf741e44627854e 0x18ae0b283e68c53 0xdb2316c1f101ed 0x5ac28c462f8552)))))) (q (q (q (q (q (w 0x18ce2bc85188c63 0xbe417982430461 0x13c627884c68c6b 0xbe231bc22b0525) (w 0x84231cc021004a 0x16f417b463b85a6 0xf9409383ac8b7b 0xc74108463d87c2)) (q (w 0x8b417c463f862e 0x190e19782108c83 0x6ca30bc3bb0c2d 0xb341084645830e) (w 0x19261bb85548c8f 0x192e20881290755 0x176a1dbc491076d 0xaa4145464d854a))) (q (q (w 0x45609081148c9f 0x68410346518366 0x430984968ca7 0x63c30a44978412) (w 0x7bc05a41898312 0xab410840438086 0xdcc138836e816b 0x82c1078339031f)) (q (w 0xdc4124836e8c27 0x137e26284de8cab 0x30232bc1290821 0x13dc22846598106) (w 0x16462c8836088a3 0x125a32dc5ef09f9 0x77212ac25504b2 0xbca12cc6590b9e)))) (q (q (q (w 0x178406245cf863e 0xabc1b6465d8356 0x19860bf83e28cbf 0x12da331c39d07cd) (w 0xad424b445188a2 0xcac10844b78576 0xca432143318662 0x2d615580b48c87)) (q (w 0xcf426884dd0971 0xbe2268c2570772 0x187c0b144dd8456 0xa4400e805c8c3f) (w 0x130e26f84c28ccb 0x3da26fc5e10355 0x177406246678396 0xa641b245dd85c6))) (q (q (w 0x108428184b08cd3 0x1082335c2e50a07 0x127410444fd89fa 0x19b60dc80f6893b) (w 0x1042337c0e50ba9 0x1314258467187b2 0x19ae047866a8963 0x77c339c4430a09)) (q (w 0x125423f46758842 0x10840d5850508ff 0xbbc01182f2892b 0xa3c00f828a8cef) (w 0x19ee00d82928cf3 0xbba0d7c47f035d 0x8ca33ec6770462 0x30a33fc28b0cf2))))) (q (q (q (q (w 0xc7c325444f889e 0x1a0e18f836c8d03 0xdb2342c08f0181 0x168421046878ce2) (w 0x1a260df80f68b43 0xe1a345c39106f5 0xe1a346c3a30242 0x94117468f8216)) (q (w 0xe32348c385070e 0x10422cbc3850b2e 0x126c1044693873a 0x1a561d380f68937) (w 0x12ea15ac2b504a9 0x19cc21044bb898a 0x128c26344c583b6 0x131e0be80f68947))) (q (q (w 0x196e210865b067d 0xf82339c22b05dd 0xb3432f4697873a 0x1a6610982828cbf) (w 0x16ca319c1f90c65 0x10dc00045b3884e 0x10e621c8000886f 0x2219c4330001)) (q (w 0x116c0774001886a 0x116e22e80ee886b 0x672077c45f01dd 0x1264104419d88e6) (w 0x117628284208413 0x672210c5010841 0x13cc24f419d89ee 0x111e279844688bf)))) (q (q (q (w 0x10ca231c4f308c5 0x13d422d443389ea 0x82627a820888b7 0x10da000c4eb0001) (w 0x12fc24d4437897e 0x10e6246843888e7 0x18a2246c1230b6d 0x32c12c449984e6)) (q (w 0x126e136836c84b3 0x3da24fc5ef0685 0x79c0fd44bf8282 0x13ce13b83e489d7) (w 0x13d600280690ca1 0x3da27bc445091d 0x18f2280c17d02fe 0xf0c07b45058782))) (q (q (w 0xa2c01e82608b6f 0x124421046298522 0x23404484388d37 0x1a7e2f784fc8d3b) (w 0x602350c4f703fd 0x115c06046a3828a 0x71433346a58b1e 0x1a9e27b81fa8ccf)) (q (w 0xa42354c4a50509 0x1aae01e80030466 0x1abe33f86ad84c2 0x85610e821504a9) (w 0x12ba10ec4730995 0xddc17083b30922 0x132e15c82570436 0x16ae172804b0b55))))))) (q (q (q (q (q (q (w 0x5c622d847102e1 0x3da0f5c1eb01ed 0xacc17944718342 0x7fc21f83d68d63) (w 0x13d603684f4887f 0x2f405c806700f1 0x1e600f82f880cf 0x842359c38f07c1)) (q (w 0xb021abc35706b2 0xd6617b82ef00d2 0xf8235ac2290709 0xf8a35bc2450482) (w 0x2235cc3e50496 0x7d407b46bb80d2 0x1afe10982f68d7b 0x99613482650765))) (q (q (w 0x9a61c68245070d 0xdc2359c6b306f5 0x86c17046c1816a 0x1b0418b836e8d87) (w 0x83412083588d8b 0x83411483588d8f 0x1b262fc82808453 0x442220c4410b1d)) (q (w 0x1b2e1c38385004a 0x6560d9819f0329 0x842366c3a50421 0x1ad2367c3230632) (w 0x90c34846b58742 0xcb410846d1870a 0x9c42bd4335866a 0xfec07b457b85a6)))) (q (q (q (w 0x9ac13686828da7 0x1b560fb80f684d7 0x1b0a36bc1b701ed 0x140e28186d98572) (w 0x7aa36dc0810181 0x8ac1c241eb83de 0xa2c121867e8dbb 0x1b861bb837a8dbf)) (q (w 0x1666116859905ed 0x192e10683f90c95 0xfac1f7819907ed 0xb8400a82208333) (w 0x88c1ac422185c6 0xec14743eb841a 0x7b60f881ec8dc7 0x1b960b6816f0875))) (q (q (w 0x442373c08f0189 0x9b431d46e9803a 0x1bb613783e08dd7 0xf9a30ec2a30c39) (w 0x83c19b46ef824a 0x88c31443378416 0xa442cd828a8de3 0x9b432345998b32)) (q (w 0x422480568b37 0xf4c26183648c8f 0x1bce09883b88987 0x165a37ac2cb0581) (w 0x3da37bc385049e 0x47c08846f9834a 0x1bf613982108df7 0xd9420383cf03fd))))) (q (q (q (q (w 0x11142e384ef091e 0xb8a37fc58f09fe 0xae417047018572 0x20c15c85dc8e07) (w 0x1c1612186288bbb 0xcbc2eb47078416 0x772384c37306e2 0x9dc1f0470b8886)) (q (w 0xf0c333470d8422 0x1024351841e8e1f 0x190a351c3e1024e 0x10dc27347118542) (w 0x1aee01086ba8e27 0xbda38ac22d05ed 0xb2c2cf46998d32 0x1904116871785ee))) (q (q (w 0xd4c1a782108e33 0x3ba38ec36d0e37 0x1bea0b3c16702d2 0x57a37dc01d02b2) (w 0x164149471f82ea 0x1c8e16582be8e43 0x187e30f811702c5 0xb822efc0830bbd)) (q (w 0x163a170c3430be2 0x48c08b45f1885a 0x1c9e0a283e48e4b 0xbda359c4c90d65) (w 0x180a35dc2ef0d76 0xbda394c0f102ea 0x50c07b472b8dea 0x16f62de82908e5b)))) (q (q (q (w 0xe141c681230221 0x1c5e38b82f88223 0x8b432082cb05ed 0x120e24181d88e5f) (w 0x442398c22b0719 0x4540ca41118456 0x3fc07d8614822b 0x3fe237815081f7)) (q (w 0x1372399c1910351 0x16f611586370b7a 0x1cd6127824505ed 0x195c0d0820303a1) (w 0x45400e81948e6f 0x120e24181568e73 0xe3235fc2fb0d7d 0x189a39dc01d003e))) (q (q (w 0xe741c34227844e 0xdcc1a7864c8c4f 0x8942eb473d86de 0x191607c86448e7f) (w 0x8ca3a0c26d04c1 0xe941f047438486 0x1d1e02a85108e8b 0x130a3a4c21b0505)) (q (w 0x181a261c4290536 0x16c4287474b80aa 0x1d36047865c8b63 0xaa117c269045d) (w 0x4840ae474f848e 0xb3415f4751824a 0x9e01380b08ea7 0x3da394c3c30e51)))))) (q (q (q (q (q (w 0x1cd41d64755836a 0x1d5e12b827e8e6b 0x2f23acc2570501 0x9d61a9837104ea) (w 0xcf410986a90971 0x1aa60dc8754867b 0x1522308c1250c21 0x19dc04e475b86ee)) (q (w 0xa6c1b1467785e6 0x58401d81368ebb 0x49409080f10ea2 0x5ac1c883d48ea3) (w 0x1d7e1ce83e287ab 0x107a3b0c0b506d9 0x107a343c5d70d0e 0xd023b1c3fb0342))) (q (q (w 0x14118476584ae 0xed23b3c2c106b2 0xe8c1c34769825e 0x17362e681548ed7) (w 0x18a23b6c3a10421 0x1dbe33f823304da 0x1dc61ab81f7083d 0x16561bb85950841)) (q (w 0x149a3b9c0250d75 0x15c23bac3030612 0x1dd63ba852d060a 0x15ac2b283130a49) (w 0x91433e47758eea 0xec0ae477785de 0xd341e4841e8ef3 0x1de40b0477b841e)))) (q (q (q (w 0x82c19885c88ef3 0x1dfe15487468efb 0x48e093812302c1 0x1e0610582610af9) (w 0x19323c1c0cb0db5 0xdca3c2c371062e 0xd402447878c7e 0x1262024c0b7017a)) (q (w 0xa9c3a24147828e 0x126612486c6854f 0x1c1a363c0cb0cb1 0x10a43ae42498492) (w 0xf5621183d48e0f 0xf22191c32307d5 0x6c03c43c98286 0xfae086819480f3))) (q (q (w 0x1c923aec37706f9 0x4da1c1c0250706 0x1e2e02087898286 0x1e260ae87790f11) (w 0x1e3602580f902c1 0xbda3c7c2b30c69 0x41c30142318462 0x6dc3444791821e)) (q (w 0x1e4e02084308d13 0xeba3cac4ad0e05 0x1aa2134c38704d2 0x18ec1b943af83e2) (w 0x145a31dc61306e2 0x83c32f47978722 0xc421b465f841a 0xebe1d782068f33))))) (q (q (q (q (w 0x12da3cdc4650201 0x8bc1c644b78432 0x1e7612b8342845f 0xbca3cfc2570771) (w 0x95c36447a1859e 0x1e8e1a9863e8d93 0x100a023c0470295 0x94148414b8722)) (q (w 0x1e960c881aa8807 0x1e9e28680fd0a2d 0x15723d4c39d0d95 0x175c1b747ab84ae) (w 0xf8c1d2840f0f5b 0x1a1a3d7c2010406 0x1ec620583a5081e 0x104420f836707c1))) (q (q (w 0xf8c102836e8f67 0x1ec43d9840d082a 0x10743b047af8f5e 0xf04321841107f2) (w 0x80c1ba47b18f5e 0xe941ec86870bae 0xf0432187b10816 0x18940d446878f5e)) (q (w 0x6441bb80fd0ed2 0x99c163821c8c4b 0xfb411d811d0736 0xdf41c083b907de) (w 0xddc097862502a2 0x11ec24884c908d6 0x6440d4847709c2 0x1dc4074421d81fa)))) (q (q (q (w 0x4e402340e9840e 0x23c0408524808f 0x105435c80e88273 0x7c40be8687039a) (w 0xf8a074c70f0cce 0x3a411dc41f0816 0x1c3c333817d03e2 0x107c0be86f881d3)) (q (w 0x11021cdc66107c6 0x8742ba4477884a 0x6d436585258a9a 0x1a6a343c3cb01ee) (w 0xddc31287690bfa 0x160c2c285908bfb 0x1b2c2e085fd0ada 0x14d22c2c7550a16))) (q (q (w 0x1d561a5870f8bfa 0x1d542a386250ad9 0x142c07b81b50d96 0x1c3c06c85068eab) (w 0x3dc0e181b50d96 0x142c3aa85850a2a 0x1240d180f681b3 0x5ec0a3837101b2)) (q (w 0x3661dd8125040a 0x15b2387c4250b25 0x189428f45fd8bfa 0x1c3c2c183130c4b) (w 0x3dc0da86cb0bfa 0x1614343875501be 0x15322c2c50b0192 0x160c3128313043a)))))))) (q (q (q (q (q (q (q (w 0x189438785248c4b 0x6e409083870bfa 0xf2c28585850392 0x115c36d45258192) (w 0x15340c881a908fa 0x164a2c2c0c90a5a 0x16162c284250192 0x147c399847f08b9)) (q (w 0x158a2fec4250626 0xe1436e82130eae 0x1d5600187728c4b 0x11ec2528625022e) (w 0x1dd42fe854d0e66 0x161607c858505f6 0x84c2ae87ab04fd 0x45c2fec3850dba))) (q (q (w 0x189617d87750eaa 0xc00e813702bd 0x84c38185648eab 0x1d5408b83850bfa) (w 0x11f425284b10c4a 0x16142a3873308f6 0x1e2407b80f90386 0xeec29286a90ea2)) (q (w 0x1ccc2f0878288f7 0x1d5c29185430a62 0x150c3c1853088fb 0x17bc1a182570a46) (w 0x11f425484a108b2 0x8440d182d90566 0x3e4090821303aa 0x45a16cc387070a)))) (q (q (q (w 0x44e09081130eaa 0x30c22a846b0c31 0x147c041854488fb 0x20429441398272) (w 0x150a292c50d01fa 0x64432e45458eb2 0x31422a84a50a8a 0x142c3bf847d0a4a)) (q (w 0xa5416c81130f12 0xdac35482ad0552 0x32423d80e501c6 0x3641f38207052a) (w 0xe6c1e183c10826 0x106c1f140d981d2 0x145216cc2010227 0x10941af439b81a6))) (q (q (w 0x5f4354447b8626 0xb6406c841907c6 0x14a407e87328a4b 0x11fc2e3847b0a3e) (w 0x1a1c212845d0b1e 0x11a4399447b8a16 0x15b409780fd02a2 0x11ec2f4853d0a8e)) (q (w 0x149436580f70386 0x5940bd817d052a 0x106433083e307c2 0x3a416c80d9068a) (w 0xb6622b80c281b3 0x6b207fc0ff08b9 0xfec2fd4469811e 0x18c42bc855688f7))))) (q (q (q (q (w 0x10ac21385768a3f 0x14f61a983308a4b 0x4122a2c30f0cd1 0x4160a88153001e) (w 0x9a2009c0130205 0x412091c3870246 0x40a082c43508c6 0xed2081c43508c6)) (q (w 0x1640af45798922 0x426084876a8b0b 0x1a9a2fec70b08b9 0x7bc2f6461981aa) (w 0x18c60e184608c4b 0xcc232ec08b085d 0x7439246618542 0x1a1e07c815c8cd3))) (q (q (w 0x191a385c34b067d 0xb1c1fb4725805e 0xfde2318434858f 0x118e360832906dd) (w 0x1042202c7750809 0x51c20f4759883a 0x108c0a5476b86e2 0x1dce1a584408297)) (q (w 0xf9430482770421 0x21c045861484ef 0x1976043865c8c2b 0xd4c326864306e5) (w 0xd4c321434f869e 0x18723d7c37106e6 0xb1c1f747b187f2 0x13421b42c787da)))) (q (q (q (w 0xb4c13b443780a2 0x1ece15483e684ef 0xc52082c12f0209 0x1b3218ac209096a) (w 0xf161f283e7078a 0x57225ac37707dd 0x1a3a366c779026e 0x99c1df47b58252)) (q (w 0x99c26b83be8f6f 0x1eee02a80c28f73 0x142a311c2570c45 0x23c28647bd82c2) (w 0x1f060ae850a8f7f 0x137e04784df0d09 0x1d7a3e1c0370175 0x14420a4c149028a))) (q (q (w 0xe742a547c58e96 0xa6c28c47c78a92 0x180428547c98a22 0x7f60b581fc8c03) (w 0xb7625d82dd067d 0x143a1ebc5a107ad 0x1b2a2d0c515085a 0x10cc22546cb823e)) (q (w 0xb7435240918122 0x164a16ec5910b1e 0x10bc26a444b8f92 0x1594216855089ab) (w 0x1f2e21685148acb 0x173607e85cd0e91 0x17bc3a4c2630681 0x1f361a484fd0882)))))) (q (q (q (q (q (w 0x1f3e00180050165 0x109c3e8c16b0d41 0x7f621581fc8fa7 0x142a3eac1910989) (w 0xa642c947d78e8e 0x12dc17247d98602 0xe5420342e385c6 0x164421c8347093a)) (q (w 0x13417180bf0112 0x1114276830300a2 0xd7a028c4ff095a 0x17bc02883490e92) (w 0xc0c22284fd0982 0xb8e067852e80a3 0x14ba172c12f03bd 0xf0434b435f8696))) (q (q (w 0x12de12e8342872b 0x81a3a4c0fd0eb9 0x1422263c62d098e 0x4bc241462d819e) (w 0x1f6e2d380c28907 0x1a92312c1c30c49 0x34c29047dd80f6 0x34c28347df81aa)) (q (w 0x34c067851c8fc3 0x1f8e10d85728a3b 0x1f9629183130ac5 0xd2c28447e78f76) (w 0x1fae32c85068fd3 0x16aa3e2c0830f89 0x20c27f8607095a 0x34c2c987c5052a)))) (q (q (q (w 0x13bc2034083860a 0x164a277c4ff0722 0xbb41c645ab8536 0x1bdc17b47c58362) (w 0x4bc22181de8fdb 0x3fe09780fe8fdf 0x199417b82cb0c39 0x1fb226ec4dd0456)) (q (w 0x8a42cb47ed8456 0x4522cbc22b0dee 0x100e0ca87390806 0x13d40ca80250229) (w 0x137626e8730804b 0x183a27ac22b05ed 0x3a428d460f888a 0x3641c7860f0def))) (q (q (w 0x1fc61ed80d88e73 0x1bde39c83130ded 0x1f243a3844f06c9 0x1ce6115859e889f) (w 0x6f40dc81b104d1 0x34c22741b18dee 0xf3c307444f8dee 0x15a42b580ff0b26)) (q (w 0x6e413487ed01f2 0x34c0d8844f037a 0x1f9a07fc6f70106 0xa6c3f280550d92) (w 0xd6c0de85870fca 0x1dd20d8c0d30142 0x3fc0d881bd0b2e 0x3fe37b80a106b6))))) (q (q (q (q (w 0x163c03d84a70d31 0x1f9402a874b0536 0xbec1ad85870eea 0x34c050844b037a) (w 0x1f7417941b18dee 0x11cc27381990566 0x13843b483b904ce 0x14fc27e8377099a)) (q (w 0xff2133c7750b06 0x1a921e7c4890f42 0x12c061444b81a6 0xf1c130828f089f) (w 0x107c20180f7000e 0x1ec1e781ed068a 0x164422b82950896 0x34c289858f0b26))) (q (q (w 0x6f40dc81b5029a 0xc441898266878f 0x6f41e382fb061a 0xd6c0a680ff0362) (w 0x20e04180d30142 0x174c1f2826f0c51 0x199439840a18456 0x6c61c883d681ff)) (q (w 0x20e04181bb0a0d 0x42e0858127070d 0x49e28383050a25 0x1692133c14d0a3d) (w 0xb2c32f43058856 0xf1e21686188627 0x1a821ebc4250a89 0x7c3954403884e)))) (q (q (q (w 0xf0c1f2407980f2 0x11ce0da84c68897 0x11e433644c78372 0x147e041851489cf) (w 0x3242c784570fd5 0x18ea29fc5130376 0xdca2a2c613055e 0x32c28445878662)) (q (w 0xcac36045a58a0e 0x1d1c2d7461986de 0xe641c881048b5f 0x108430783f308d6) (w 0x3dc3ba813b080a 0x1daa082c5710ade 0x1c1209dc36f0912 0xd342eb85d10c9a))) (q (q (w 0x11ac30985af0733 0x594082813b0842 0x81c0d380830376 0x7b429f81b50372) (w 0x14fc0da84e70372 0x1c1431d4105837a 0x1e5c30743f386e6 0xfce30983f2880b)) (q (w 0x1a2a134c10f04d1 0x139e060837705be 0x145229fc6590a55 0x196429445af8c5a) (w 0x14fc2b4462d8ace 0x15ac32c852c8ad3 0x7be0f785e28ad7 0x30a2f1c0cb0a65))))))) (q (q (q (q (q (q (w 0x18ee22e84590e8e 0x9a228fc51f0a15 0xbec35846598372 0x1dfc2f987468cbf) (w 0xaa407f45f38096 0xd441cc40ff8456 0x1d1c2d280c28733 0x145409d83550732)) (q (w 0x6ec100858f08ae 0x142c0418205036a 0x12c38c86508733 0x1ec3f787db030e) (w 0x115c22e850b0182 0x142c082863b0b1e 0xe661cc83af0192 0x144a1cdc39b0a4d))) (q (q (w 0x13bc31643af89ce 0x18b41d785690ad6 0x13c40dd85690ad6 0x3242c784ff08ae) (w 0xe642f2866c875f 0x1aa21d7c3af036a 0x3e41bf44e78bca 0x1ec06045698426)) (q (w 0xfbc32283808ad7 0xbcc17b82b30426 0x18b607c813e8703 0xe02202c4050a35) (w 0x1a9427084f100f6 0x145c1bb84fd09fe 0x101417d80c9075e 0xe0628c839909ce)))) (q (q (q (w 0xe641d7c7290d51 0x18ec28543818702 0x3241c085970733 0xe62202c50b020a) (w 0x4ec10343998b4a 0xe6209dc35503e6 0x147c2cb813b0376 0x10142858105036a)) (q (w 0x4ee1c086590702 0x15ac26e87bb0ab9 0x414041845d08b2 0x3241c0813b0a16) (w 0x20c2f987da8107 0x4ec28581050192 0x4ec0dc84730702 0x7c143805e8107))) (q (q (w 0xe343bc81610896 0x5ec08781b501ee 0xe0409d81b90106 0x20e109868a803f) (w 0x16ca082c35b0b61 0x65209dc16b088a 0x143a036c1b300da 0x4ec285416b803e)) (q (w 0x4ee00f810502d6 0xcfc1ae83b107a5 0x144a0b5c3910686 0x6ce17d830305e6) (w 0x17aa09dc13b0a31 0xa7c1a381bb888e 0x16ac387859100ae 0xbdc0b5808283e7))))) (q (q (q (q (w 0xc0c0d985130566 0x343e681f305f6 0x136435280c300f6 0x163c25d8457088a) (w 0xb42aa84ff09e2 0x7cc00686a48107 0x115c387829d0186 0x78c0ed416b8b1e)) (q (w 0x10bc2d980630dca 0x343e685eb093a 0xc2c18786a50186 0x115c222802d02d6) (w 0x20c22e84430b1e 0x6ec02b4063803e 0x4ec0a680628107 0xbdc2b4806c80c7))) (q (q (w 0x144c00480990366 0x13c427782fb0606 0x18e031851709fe 0x153a06ac0d505c5) (w 0x7c082413b8f3a 0x18e28c8063020b 0x127422487d900ad 0x3404484390002)) (q (w 0x15e031851a8003 0x12ec2c8865f067d 0x18e352807b0b1e 0xb0410682cb0461) (w 0x6ee02086e282d7 0x15520f9c2b90969 0x5942dd42318b2a 0xa7611884f703fe)))) (q (q (q (w 0x452028c0510185 0x18d208ac0070fba 0x4061416b82d6 0x12c41a383490e02) (w 0xb42c7859108ae 0x62898303029a 0x84c0b281ff0461 0x6ec07c829102be)) (q (w 0x1f740b5819500b2 0x4003870f052a 0x20a118c445091e 0x1a9406187cd001a) (w 0xc3c2b5816b04f2 0x163c22b82310616 0x40a6802d000e 0xb92000c115003e))) (q (q (w 0x842041c651030e 0x115c02841158a0a 0x146285858f0a26 0x10bc110825b0685) (w 0x5411b85eb08be 0xae403087010e06 0x12c428980510012 0xd94000858f0976)) (q (w 0x13041b08349068e 0x2640414051888a 0x117422180510012 0x6ca028c50b0002) (w 0x144c2b582f7004a 0x115c02882fb0606 0x9bc31e40518b1e 0x20e314828b0416)))))) (q (q (q (q (q (w 0x17ac0c3c4b7085d 0x1c043818015046e 0xd2400480610572 0x164c25884bb068e) (w 0x144c181858f0b22 0x12c31642318002 0x20c10980c30b2a 0x18d4159813a853f)) (q (w 0x115c04c801f053e 0x98209dc58f0976 0x4fc147848d0dda 0x20e04180c30096) (w 0x41c39a862b03fd 0x264041863500da 0x20c09d85548107 0x164c2478457052a))) (q (q (w 0x7c00484450b1e 0x4028823100ae 0x83c151811480a3 0x3e4246829c8107) (w 0xbdc15e806d0426 0x26402882fb0366 0x400f82310012 0x5940ff400180ae)) (q (w 0x26606e850680a3 0x146c000c1050001 0x416092818481bb 0x16e086805b027d) (w 0x1439782c10c81 0x1e60028078821b 0x45209dc5d706d9 0xaa418f8317063a)))) (q (q (q (w 0x6ce3e28672830b 0x148a111c2230bad 0x35c28442318612 0xa76001826081af) (w 0x107a14fc39d0da1 0x98414942bd8ce2 0x35e06b85068597 0xcfa171c0cd0a11)) (q (w 0xe6a184c0c108a2 0x32c290435b8fc2 0x124c0ff40cb8a5e 0xe060ba850a86cb) (w 0x13ca04cc0990a29 0x594103439984e2 0x70c0f785ec8737 0x158a202c0df0763))) (q (q (w 0x155a223c54f084e 0x14ca224c5f70a4a 0x33606a8553019a 0x2c206ac4fb0181) (w 0x143a039c0730126 0x10b42ab40998132 0x4bc26844738852 0x1464211851a891b)) (q (w 0x134618e85d6896b 0x142a26ec5a90aad 0x35c06544e18bfe 0xbdc159833c8197) (w 0x20428340d785e6 0xb34169867c867b 0x143c213851a89cf 0xb8e171850e89e7))))) (q (q (q (q (w 0x139e33e84e70ecd 0x13ee38d87a30451 0x1dbc33f80030e81 0x159c3a685488a0b) (w 0x149600e81168a3f 0x147e2a481910a3d 0x155e0ae866902bd 0x1e22b4c4590185)) (q (w 0xc4424e40798036 0xaac1ca430d861a 0x165e1e186968623 0x6fc1fc80f7016a) (w 0x6dc18886430d26 0x16ce13b83728b53 0xa0a2ddc09b0e29 0xd241b145ed80aa))) (q (q (w 0x1f421c4297852e 0x17ce1e1872680fb 0x31a2fbc3f90d25 0x4bc33a45a78b4e) (w 0x18ae087838c8bff 0x196a316c2a90b2d 0x64426f46358572 0x18f625887028c77)) (q (w 0xd0a320c2b90685 0x12c2ef445188a2 0xefa2efc28f0426 0x15a425443bf89aa) (w 0xd4437885d689ab 0x3da2b4c2a90c5e 0x11ee1e1841108f6 0x1662322c5690b41)))) (q (q (q (w 0xbbe17782f700d2 0x11cc2b7842b0aa5 0x11cc32682ee88e7 0x11cc326836d0446) (w 0x3d43bd42238c8a 0x195c0d981d10e6e 0x11cc2e883f9014e 0x6ce224864b09ea)) (q (w 0x1f2c2aa821d0a81 0x88c32281b283a3 0x15b410e85468367 0x6cc18f85a08447) (w 0x16660ac838c85df 0x3d42f98489083d 0xe7c2cc86458302 0x1ce41e083e507c2))) (q (q (w 0x4542eb82110456 0x11241548317063a 0x6ce0d982ef0bf6 0x1e4a177c1bb026d) (w 0x4d409b800300b2 0x15b421685548ca3 0xf0c0a0841e8cb3 0x199639f86288cbf)) (q (w 0x13c4285868706f9 0x1b1c12c8453025e 0x966299852706ee 0xdf409780f90f81) (w 0x12e422184c903ba 0xae41bb870b097a 0x1f2a0eec5530a5e 0x1bba334c50f0552))))))))) (q (q (q (q (q (q (q (q (w 0xe94357466d874e 0xf9433183e70782 0x19c62f9847087cf 0xf6c2058505083d) (w 0x14161f383a5073a 0x19c4282847b07c1 0x13cc334866d0366 0xa9c1d2875888f7)) (q (w 0x13cc23d862f0bae 0x151c2168540854f 0x19a6215851888f7 0x924153c50f054e) (w 0x30c3ca84528ce3 0x12c1b880c90a26 0x193c14782130bae 0xbec0d985fb0552))) (q (q (w 0x842327c671054e 0xaa4194867f0622 0x18340ac83868623 0xa3c1f3839d0b2e) (w 0x6cc338864f0cfe 0x19f61ce838482b3 0x5342a3842d0a75 0xf2c0db87a90e66)) (q (w 0x107a29dc37907fe 0x14ec07b83c30292 0x1c0c07c84b308fe 0x19f4109868d070e) (w 0x6cc2b282fb073a 0xa9c30e82d50af6 0x77421682588a77 0x7840a283e3071e)))) (q (q (q (w 0xf0c32f841f0ee2 0xb540d985650ce2 0x1c4a0eec659054e 0x4940894015802a) (w 0x45a089c1a101ee 0x57c07b801d036e 0x74200ec7510f12 0x194400e850b0d12)) (q (w 0x103c089841f07ba 0x15ec1ff83cb03ba 0x187416a82a3066a 0x19c418881590a76) (w 0x7632781b3054e 0xa2a08bc5db08e5 0x10ac2a885210bbe 0x32419982fb0366))) (q (q (w 0xa9c19481170e12 0x7423986710892 0xf9a00ec01d0a32 0x6cc15183c10d46) (w 0x20c3564117854e 0x6cc2fd84490552 0x39a0acc01d0ce2 0x7d407341d18d7a)) (q (w 0x10240e8841e83eb 0x45c1f0817502f2 0x1bac0d9833307ce 0x190c13787090ce2) (w 0x146400e8159054e 0xca42ed850f0856 0x45e0ac8671054e 0x1c0c0cc807f0029))))) (q (q (q (q (w 0xae425684e30e02 0x107c2078112802b 0x5426783b30776 0x149c01681dd06ee) (w 0xb0c16a832d04c2 0x94c17d859d0546 0x15942398159084e 0x7437586590366)) (q (w 0x143c2168671054e 0x103c1f04015822e 0x984089c26f00ff 0x45c23980150d56) (w 0x19c415381b302b2 0xae41704015803a 0x18a40acc213022f 0x159429d86970782))) (q (q (w 0xbec0d985fb08e6 0x5400e8253054e 0x84c08b851283a3 0x112401e82a90522) (w 0x6cc107832904c2 0x7412982a705f6 0x19141f2403d83a2 0x45e22483e1073e)) (q (w 0xb8410985990c15 0xf9408b85130572 0xcc4375826f04be 0x6cc22483390552) (w 0x94c33882a705f6 0xf40e88015003a 0x3dc0fb80e6822f 0x10241d1841f03ea)))) (q (q (q (w 0x9bc1998289070a 0x74400e82a70c86 0x167a00ac117002a 0xa9c17d801502b2) (w 0x144c01e801d04a6 0x560e883710366 0xf40e886710bb5 0xf43758014807b)) (q (w 0x561538671003a 0x1b7a00ec5f50aa1 0x18a43678743053a 0xeec35984ae807b) (w 0xddc10d84cb0db2 0x4c409683be822f 0xa04251837c825b 0x57c0ae804b01f2))) (q (q (w 0xdf43c6828082b3 0x133c26984f1094e 0x6ce12b83770f3e 0x168400a8643088d) (w 0x6cc095815883a3 0x15d20acc25706ee 0x16842aa84270c86 0x168419484f28367)) (q (w 0xd9c1b586c083bb 0x15020eec1dd0b42 0x15320fac521010a 0x7d4213852d010a) (w 0x95c24f84aa810b 0xc5c00e82b903a2 0x7d62d08329041e 0x12440a886170c45)))))) (q (q (q (q (q (w 0xd0c25e84b908de 0x3e4087850b025e 0x6cc0428213071a 0x7d436c87010e06) (w 0x74400e82570572 0x83c18b83290656 0x2160ee85a105f6 0x146a0a8c1a5083d)) (q (w 0xf940b2850f0806 0x16840ee83710192 0x18fc12786d083a3 0xf040e841f58422) (w 0x168400a81f506a2 0x45c00e41d1810a 0x454105831d0366 0x2140ee82fb03a2))) (q (q (w 0x7600a84470b42 0x1fa042c5a10c86 0x74042807f8782 0x19a4287401d83ba) (w 0x142a00ec01d010b 0x1ddc20841158b7e 0x6ce2e487ac822f 0xa020e8c0b507c1)) (q (w 0x10740e841dd89aa 0xd342eb83a50822 0xe3c1ef815883a3 0xfe42fb84110a2e) (w 0xa543bf850b016a 0x742d081d106da 0xfa20acc4f3010a 0xa5436441d18eb2)))) (q (q (q (w 0x159c2a4836d0dce 0x740df81590cb2 0x56406141f589e6 0x129412b828484b3) (w 0x56410d825908aa 0x13cc346851303ea 0x3142fc828483eb 0x84c23d808104ae)) (q (w 0x73c1ac87610b96 0x5640fa865707f2 0x13cc00e8085037e 0x126409281d083eb) (w 0x96634683a709ce 0x4e414a86c90189 0x107409281cf07d2 0x6fc1d381590cae))) (q (q (w 0x21427981f504b2 0x16c4092c015003a 0x7409280c90366 0x740d94125810a) (w 0x73e2d880c9010a 0x144c1bb82b90919 0x29c0e080d70a3e 0xd540ba80e70a16)) (q (w 0x1d840e88597068a 0x8341d282ad0b92 0x16840e78159003a 0x35e12b808509e6) (w 0x142a0e8c3f90ec1 0x39c0e085570f76 0x5240a281410822 0x13cc0e7841703ee))))) (q (q (q (q (w 0x12a422c808506de 0x16841b682950502 0x5660ac8257003a 0x740ac81d1083d) (w 0x2141e185a109e6 0x35e2d080d70bae 0xd342eb80b50e89 0xfe4238841e82b3)) (q (w 0xfec20841cf8ec2 0xdb40e783d901ee 0x8420acc159039f 0xd440ac841d0b8a) (w 0x168406b81cf069a 0x7404284f3024a 0x7400a8510803b 0x18742cb80f6802b))) (q (q (w 0x17dc34683fb0a22 0x19b4369401d8d26 0x2161f084110786 0x35e04283a70b6d) (w 0x1a82092c6950109 0x102c20f85d70b62 0xf940b283a5002a 0x21406b81250be6)) (q (w 0x1b8428b40d78a1e 0x18a410984ff09e2 0x2141e0838f002a 0x1a840318552824b) (w 0xd141ab80cb002a 0x4941f2841f02ca 0x6840e385050ad2 0x2141d280d707f6)))) (q (q (q (w 0x21615c82e680c7 0x14ca031c01d00c5 0x35e00a855309d6 0xaa414a84410a29) (w 0x18c15485b1002a 0x88c1e3835e824b 0x51420885570a16 0xf2c1ff80f70282)) (q (w 0x68432b86d503c2 0xd143d882bd0552 0x35c0fd835e8283 0x3dc0fb84f7002a) (w 0x16c400a8141037e 0xaf40d081e10552 0x7409283450f62 0xc165401d80c6))) (q (q (w 0x1a44120838480c7 0x49625882e681af 0xd0c063827d05cd 0x5661db84208283) (w 0x6863be871b0c31 0x5760af852502b9 0x163a0d0c0e10341 0x1bec14841cf894e)) (q (w 0x56612b815883a3 0xa2a0fac2b90f39 0xc424b41f784da 0xcfc1a08065058a) (w 0x30c00684bb0f9a 0x8f4352858f08ae 0x1272111c4410b22 0x1baa11ec2fd0602))))))) (q (q (q (q (q (q (w 0x90e14782910486 0x48400c80ad0051 0xdcc128838b0522 0x6619783a1044a) (w 0xee2014c01509f9 0x1f7c2a940ad8d36 0x6be0d7845c844b 0x94607883c30c05)) (q (w 0x10d212cc1910ce9 0x125432e81db03c6 0x5422e84430312 0x13c029818983f2) (w 0x7e400a86a083b7 0x6a40eb81fa84bf 0x9b60fc80150236 0x9be1aa80e106e1))) (q (q (w 0x145213bc57b04ed 0x7cc2ad427d8f92 0xddc2b642858abe 0xa7610d80848517) (w 0xa9e2e887110e11 0xab632687110c95 0x4fa15ec0150b1d 0x43c11780030e76)) (q (w 0xb2e087850a858b 0x41e07b81070d99 0xfca16ac1bd003d 0x12243b5836709a2) (w 0x81c2e885d5036a 0x6f425a82d485c3 0x146c212851485ab 0x3a417ec01f05cf)))) (q (q (q (w 0x16dc1f2431185aa 0x6e60dc81b50552 0x6e4102820105c1 0x9242eb41b981d2) (w 0x80615485d106e2 0x144416a81b90621 0x84430487608373 0x9e4367801c85ab)) (q (w 0x66152801885c3 0x172000c4250001 0x10ac21f43118006 0x6c621181b0862f) (w 0x1a3a194c42d0dfd 0xffc000432b8746 0xcb621184ee8003 0xa3a197c4290b55))) (q (q (w 0xdba199c57d0dfa 0xf4428c433581c6 0x116403d80c4867f 0xa0c254822f05e6) (w 0xe3405a8213059e 0x11f205ac29504f2 0x11c00180b501f2 0xdac1b482ab083e)) (q (w 0x1aa41e182510896 0x3240dc850b040a 0x17a023c2fd01c6 0x1de40b082c500f2) (w 0x11c0bd83af021e 0x146410181b904f2 0x11e00f851b0846 0x3dc0b0810f04a1))))) (q (q (q (q (w 0x12d40bd8605036a 0x12c02a850b003e 0x12d426381b9008e 0x108c29b401f803e) (w 0x10a428a40478a72 0x7e0de801e80f3 0x149a05ac5930a29 0x7ba062c51d0bc6)) (q (w 0xe405941b581be 0x6e62f7879c8167 0x33606480b90199 0x1ca0dec34b0445) (w 0x2cc05d42238b16 0xaa40dd40338066 0x9463f185608167 0xaae169857b0e19))) (q (q (w 0x1692162c41907c1 0x17942ec42cf8baa 0xd542d282e305fb 0xb8c2e085a486bf) (w 0xd4424c878686cf 0x1734288436b8bae 0xb8c00f850d0a2e 0xa541b9437d8e8e)) (q (w 0xe141cd837c870b 0x7c4198836b0a26 0xb8c28581c906ce 0xd441aa85a5059e) (w 0xf7c1d542cf86be 0x1a8428743318496 0xdbc064801502ca 0x1db2102c36f040a)))) (q (q (q (w 0xd7e1028351069a 0x7c07281390611 0xae416d8635002a 0x8141a283730192) (w 0xc26078835f0662 0x91418483590a25 0x916102834d0bae 0x81412284150821)) (q (w 0x91634f8764840b 0xc2629881e70a9d 0x1e92198c7bf0d49 0x17b21a6c453087a) (w 0x7c286435f8426 0xdae31f822886cf 0x17f21bec0d10a0d 0x1fa42c8438583ce))) (q (q (w 0x1d7c13986628717 0xe8618185928737 0x143c06881a10a0d 0xe9600f850e81a3) (w 0x190204cc01f0131 0x93c2e143a784a6 0x16c21d4c3a9075a 0x1c441b743ab803e)) (q (w 0x1a821a7c7af069e 0xc02d43af8c66 0x7c00a83ae80b7 0x103413b841e875f) (w 0x14fc07b801d0786 0x1a8418281e102ca 0xe940db81bf0d4e 0xaf422b81c10a26)))))) (q (q (q (q (q (w 0x1174249805b0a16 0x9de13c801f002a 0xf9a1dbc00507d5 0x7c00a82a900a2) (w 0x117424983af074a 0x16c1d2801f002a 0x3241a780ca80a3 0x1460e0801f00a2)) (q (w 0x146028831f0b75 0x1440e0809904ed 0x19e408986ce8197 0x16ea065c0cb0b76) (w 0x44e06582a30d9e 0x26405a81270a29 0x32c14a81130382 0x2d6028801f002a))) (q (q (w 0x142c05a814d075d 0x26205ac3a500b6 0x14602880b50382 0x2661b8866106dd) (w 0x1b7439883df03a1 0x8438c40b58456 0x32e39881110dd2 0x1272089c2450ab9)) (q (w 0x16442c983470532 0x163c2e38297061a 0x7460b486a0824f 0xd0a122c5b306e1) (w 0x163c25d86a500ca 0x90e121837280cb 0x50615d80890281 0x9de2cb839d01ad)))) (q (q (q (w 0x1dca0cfc19f0bcd 0x10430540db81b6 0x1f418642bb8526 0xc36072858680fb) (w 0x1d5a09fc13f0a15 0xd242f541cf839e 0x1e428c4349868e 0xd3e2f6851080f3)) (q (w 0xe960d984d10d89 0x15321d7c4750899 0x5400f854b0846 0xefe1b380148773) (w 0xf1e2d185810e91 0x7c1d2830d0271 0x3a417343d1802a 0xf86154828e87bb))) (q (q (w 0x175c31484190d6d 0xf9e2f4851106a2 0x32a1f4c0d90029 0x5400f8185073e) (w 0x116406040cb8c5e 0x18a410980850966 0x144c09c8339041e 0x18bc064824f0196)) (q (w 0x1444100866f0552 0x53400f83e707d2 0x52042c01501d2 0x21604280cb87ba) (w 0x75209cc34d0181 0x5400f820701ca 0x18fc2ee8512830b 0xdb43a382fb0a0e))))) (q (q (q (q (w 0x70c10383d90192 0x542db80d90832 0xf04065808504f2 0x542100c0150fe2) (w 0xf7c103818506d2 0x80400a80e901b2 0xb6423641518196 0xce63a3815305b3)) (q (w 0x30c06483d1018d 0x1d1c0a9846d08ae 0xd440428279025e 0x5441f281650196) (w 0x32419c439f8402 0xf940b2839f06e2 0x9e4097820102a2 0x540f680cb010a))) (q (q (w 0x21409480d8810b 0x32e25a8085802a 0x5400f87a702ad 0xf3410e4129825e) (w 0xf1c23384cd076a 0x5461ff85a306ee 0x1e20abc6cb070d 0x103c1024201810a)) (q (w 0x7c0ab83a30306 0x54428b4157802a 0x8040ab8165025e 0x1e0a0a8c14d010a) (w 0x77c243850708ae 0x73409781910a12 0x540a8820701c6 0x2041a686da82a3)))) (q (q (q (w 0x2140a8807882af 0xd7c2884079877e 0x11ac2528129071a 0x764241848501f2) (w 0x54a094c12f0322 0x2143a38129067e 0x6440ec848508d6 0x80c1534085825e)) (q (w 0x1e41df81e1010a 0x1e60658201002a 0x21629684230a55 0x1e428587510309) (w 0xcf406a40cb85ce 0x3e400a801f0a1a 0x32c0d2841f0f12 0x142c10380e50192))) (q (q (w 0x32e173801500f2 0x81c1b4841907c9 0x32e17380cb002a 0x38c023834d0f05) (w 0x81c07280850102 0xb9c06583b9002a 0x11c0bd84b4808f 0x11e00a80790a16)) (q (w 0x142c02381730ccd 0x4e2042c01500f2 0x3240e680cb867a 0x540428207008e) (w 0x1d4400a81ed077e 0x199200ac0790a16 0x1543ed404786a2 0x7bc0624055802a)))))))) (q (q (q (q (q (q (q (w 0x181a03cc0c9044a 0x3160258085802a 0x6ba06ac2150501 0x5412c8191029e) (w 0x53e00a81fe8253 0x101a0a8c01506c1 0x541e94153802a 0x60e00a836282e7)) (q (w 0x16420c2c01503f5 0x5424a41a5802a 0x76600a866a835f 0x11720efc0150889) (w 0x5427f41ed802a 0x7fe00a84fc83f7 0x1082100c0150b1d 0x5433a4203802a))) (q (q (w 0x87600a86a4842b 0x164a112c0150a05 0x542ca4281802a 0xb9e00a8440854f) (w 0xb7219cc0150989 0x543e642dd802a 0xd3600a87d4867f 0x15a1afc0150c1d)) (q (w 0x5406e4057802a 0xd8600a865a81bb 0xd9214bc015052d 0x5431a4363802a) (w 0x96600a825886cb 0x562056c0150159 0x540de4159802a 0xda600a85a6837b)))) (q (q (q (w 0xcc21c5c0150715 0x541c24331802a 0xe7e00a86a6870b 0x1f6a1d1c0150bfd) (w 0x540e843b9802a 0x44e00a811283a3 0x49a1dfc0150fa1 0x540324127802a)) (q (w 0x36e00a80da80cb 0x73a1d0c0150741 0x10f40fd4015802a 0xc4e18982c0839f) (w 0x1f0a0e7c1cf0e65 0xddc2bc43c7807e 0x5621e6c55f0406 0x4ac1e6812b0776))) (q (q (w 0x6dc13443cd8776 0x1ed40b0872d07b6 0x4d401d810f0b7e 0x73c28642698286) (w 0xe1a1e8c0f9039f 0x2ea1e9c78907b6 0x43c1e843db80ee 0x50c09a83d307a3)) (q (w 0x14521eec3cd07a7 0xbec1e382e30716 0x106c20886670346 0xf34084872d0826) (w 0x10643418143026a 0xe2e1ee83c904e6 0x150c3e384c30a8d 0xbe4193809c878f))))) (q (q (q (q (w 0xc1c5838306b2 0xf741e4820f0582 0x4d41e6810f000e 0x5642a142f98286) (w 0x144c0f6847f08d2 0xeec07c810f05f2 0x50c09a83cd0256 0x4240e2872c82b3)) (q (w 0xbe60a18135079a 0x19da193c259078d 0x33419382fb038e 0x8bc134868305f2) (w 0x4243968159070e 0xf341bc812b0776 0x4d401b803f0006 0x9cc20c841b0286))) (q (q (w 0xf741e4820f0582 0xf4409140cd800e 0xec1e683dd019a 0x73a066c143026a) (w 0xf341c380f90b7e 0x3341c78143026a 0x14ca066c143026e 0xa9c29a4109870a)) (q (w 0x36e287810901b6 0x160c0d683af0145 0x1ec15385490a52 0xb4403a80c905e6) (w 0x2e4083806f05ae 0xb8406d83db0176 0x1de407c83d30862 0xf640a3821301b2)))) (q (q (q (w 0x2cc1498333052a 0xfc01b803b0376 0x4dc09a878b0006 0x4ac20d84190782) (w 0xbba01bc0cd0286 0x33401b83c904e6 0x39419e40378286 0x1be1c8875c8077)) (q (w 0xa0203ac4b10401 0x6ba051c5150f92 0x6441d140b38322 0x2ee02980c68173) (w 0x1c02066c351066d 0xc4320407580ea 0xd2421780c301b3 0x23438781a5046e))) (q (q (w 0x12ec22b80750112 0x3241d840db8402 0x38c3c2833481cb 0xd4c15287868213) (w 0x42607181090e36 0x16c2091c00d0f31 0x4de064813588f2 0xb120a1c0c90366)) (q (w 0xb4c0668211049e 0xe3c1af40cd8af6 0x33420f814507c6 0x50c17d84890a36) (w 0xe92066c3c301ea 0x32409a80cd0192 0x118c2f48708819b 0x33606681370192)))))) (q (q (q (q (q (w 0x3c43af81750f51 0x8441cc841e826b 0xf0c35c80f507fa 0x50e31d8512826f) (w 0xbcc20f82cd026d 0x2bc0538143079e 0x7c40be847903aa 0x3c407a81a701d2)) (q (w 0x74a057c0cd0786 0x2bc07881a701ea 0x3360998584815f 0x3c40ae812b04b1) (w 0xf0c0d380af026a 0x3c605c850a815f 0x5d407840af815e 0x4c0d440af815e))) (q (q (w 0xc0c19640138356 0x16941aa835a81e3 0x11a407c838881eb 0xdac28981ed08fe) (w 0xc34167824b0482 0xd4407a80c90bae 0xb8c00f850d0b5e 0x4d615c822081eb)) (q (w 0x5e40ba86f90d25 0x4960928200826f 0xca20a2c29502e5 0x26c1db41478606) (w 0x26e04d810c82b3 0x1ec287837d0189 0x3161498097003e 0xacc12984510181)))) (q (q (q (w 0x5ce1be850e821b 0x25c062801f021a 0xdbc1d540c580f6 0x87439187530192) (w 0x31603d8069018a 0x144c10982b30249 0x31606282ed00f6 0x27c00d802300c5)) (q (w 0x1a415f820f018a 0x8e2c485588037 0x6b2031c0690c35 0x7b423f810d81fa) (w 0x142c092c5170a1a 0x16415d858482f3 0x187a088c111016a 0x44408c80590576))) (q (q (w 0x8431482b10d76 0xbb41ac820f018a 0x58a010c01b05d2 0x31a088c0590576) (w 0x80422b850d0252 0xbb403d81110a16 0x86062801b0042 0x84130867b0011)) (q (w 0xbb41ac820f00d2 0x6b2010c01b05d2 0x18c30540c78f4e 0x982031c01b05da) (w 0x5e2088c28d0936 0x44415082610c6e 0x1a403d80630b1a 0x6c17682e9018a))))) (q (q (q (q (w 0xbb418840638042 0xdba088c01b00c6 0x193416680a7814e 0x8400d82e90222) (w 0x3140318003013a 0x166c053411180d2 0x1643908291054a 0x18c001809d0222)) (q (w 0x6c17482ed0042 0x176200dc069018a 0x7c339861f0266 0x8602c801b0006) (w 0x84175831b0b3d 0x7c092402180b2 0x84285807b0ce6 0xc04f801b013a))) (q (q (w 0xc04e80a9003e 0x1d1c1b44021803e 0x37c02185d880b3 0x29400f8003013a) (w 0x10e00f8003013a 0xda202cc0590a15 0x18c40af406380f6 0x142c3a3806280d3)) (q (w 0xe401f802100d2 0x7c001809d0086 0xa0a01cc57f0043 0x6c27a403f81aa) (w 0x11c1b6401b8ce6 0x11e02780c28087 0x142a031c1570a4d 0x76428940698d9a)))) (q (q (q (w 0x158204ec2130456 0x54a04fc055077e 0x9541a140a58722 0x29e15c830705fe) (w 0xa64023865d0691 0x80414081a508ae 0xd2411c80148153 0x178406040c586ba)) (q (w 0xc842d840d58356 0x9fc19d86c281bf 0x94410084a70962 0xfa088c5610ae6) (w 0xfe14a8201094e 0x38439e853d0131 0x8600380208133 0x1b32074c0e905c1))) (q (q (w 0xaa415641198eaa 0x4a606781bc824b 0xb8a003c0070065 0x412019c5b101a2) (w 0x2e428640d1803e 0x1afc1bf41058a16 0x13241014153865a 0x96c37941798eba)) (q (w 0x1c40c5819c82fb 0x82422d81e307ea 0x1c608084650866 0x11fc098826d0311) (w 0x77c0f68259091e 0x7941cf410184be 0x4e609c808b0202 0x6120c5c34506c9))))))) (q (q (q (q (q (q (w 0x125a0cec6210902 0x98c01882b7061e 0xd0438581510306 0x115c25d85c70186) (w 0x10e409341518696 0x60e2178348824f 0x30c06080530121 0x46c0b84091808e)) (q (w 0x100c0d481e303ca 0x34c29641b3830a 0x5fc2e983a88377 0xc7418f82ab0dd6) (w 0xaa42e186c5048a 0x4840f786cc82ff 0x145a0dec1eb02ee 0x12414a84fb0362))) (q (q (w 0x68c28d82750f0e 0x5ec07b8519038a 0x6f4103816502ee 0xd6c2d280c903de) (w 0x1d1c04083688093 0x142c2d2835b0212 0x7c28685070092 0x8601080088093)) (q (w 0x1cc189803905e9 0x68438d8241049a 0xc841b783730212 0xc8407a836e8073) (w 0x1ce06480490072 0x3f40a9807b0359 0x15bc067853681eb 0x86049802081fb)))) (q (q (q (w 0x122049c1c30091 0x8603985af0042 0xbc20a9c6250b5d 0x3dc02282230e9e) (w 0x1f3c004806b0392 0x32405b80bd006a 0x24c03985af0092 0x12403985af0c4a)) (q (w 0xc9404a80268013 0xc9412382f6804f 0xd40e4802a806b 0x81a015c0210092) (w 0x324024807302a6 0x2c41928356806b 0x12406480210056 0xae00480730b5e))) (q (q (w 0x24064802706ad 0x12401580730b5e 0x24c28080348013 0xae0e68048804f) (w 0x8602480950041 0x3d42da827d069d 0x7ec253847f09e2 0x146c16d820103da)) (q (w 0x143417b82130a32 0x2ac010802b003e 0x3dc0da850b004e 0x24c02480090392) (w 0x16c4004c0730b5e 0x3241b985b08043 0x2406f40278012 0x9e0048173004e))))) (q (q (q (q (w 0xae0b0861102c5 0x6a01ac32106dd 0x63c157404985f6 0x1ae2dc83210192) (w 0x684035807b0165 0x1ae004817305c6 0xacc3ab81b90941 0x1ce17b82f30426)) (q (w 0xc84035850d012e 0xa5400481730a22 0xb8a035c0090b62 0x24049c1730132) (w 0x26013802100d6 0x3e0078011054d 0x18f2008c1bb0ae1 0xd22010c5f101b6))) (q (q (w 0x1c0c11b813508be 0x8040d282810962 0x1ae38f850a804f 0x8f2010c3030041) (w 0x9c10e833f0d3a 0x157c1978572804f 0x2240468186812b 0x8c15c82dd0692)) (q (w 0x8e28983010606 0x142c13383630a1d 0x62c1ba409783da 0x12c4064870305f6) (w 0x3641dc40ab8402 0x80425d8547004e 0x144c10084570d0a 0x2de1fb80128163)))) (q (q (q (w 0x2f6087819f0055 0x366173827b0681 0x2f206dc0550a15 0x874061807b0096) (w 0x31206fc20108ae 0x11c2a680a90cba 0x6ca054c20108ae 0x19421740c58322)) (q (w 0x115c02385eb04ae 0x2a41a383d70402 0x8742e3829701b2 0x80422b80c300a6) (w 0xf2c062850c8153 0x142c03d804b017a 0x123c23f851b0a1e 0x8741dc81ed00aa))) (q (q (w 0x2da05ec03303be 0x59c12f40b78236 0xb940c9818d086e 0x7b41dc850b0886) (w 0x31605e854f01be 0x16f428980270a29 0xee403d804b009a 0x142c05e8379043a)) (q (w 0xf82013c0c501be 0x17bc025864104a6 0x3fc28980290772 0x9e06280df004e) (w 0x79408d81310311 0x100c12c87330116 0x158c2a1821d033a 0x3160f6847f0a9e)))))) (q (q (q (q (q (w 0xa8c140858b00c5 0xbec28680a1052a 0xde4058801b016a 0xf9437d838c80c7) (w 0x27431482910782 0xaa402182fb0a1a 0x2f401380c500c6 0x10e0248512804f)) (q (w 0x144a024c1f70c51 0xcc01340638662 0x27606f80da804f 0xefc050c0df0a15) (w 0x9c04e85610163 0xbc0b78614813b 0xee410e81e503c6 0x64419c821504be))) (q (q (w 0x146205ac54d0aee 0x1cc28940bd804e 0x8741d082fb00f6 0x2d405e829b065e) (w 0x1ce04e8511004e 0x13c06dc16f0311 0x79404583b90806 0x15bc0c8819d01aa)) (q (w 0x1cc2ae85470ae2 0x1f5a039c09d004e 0x152a04ec3b901be 0x9c04e80d58272) (w 0x100c0f280da81bf 0x13c029850d073e 0x27405a80df0772 0x38401a40db804e)))) (q (q (q (w 0xc24291851306aa 0x6440ce815709be 0x1cc04e80db0a86 0x9c0588518806b) (w 0x51c0218328804f 0xd405e851b0a2a 0x143419080ca8087 0x9c01a80630036)) (q (w 0x1e74288401b8086 0x144c15c82010976 0x6a013c01b0012 0x24c00d40358b62) (w 0x6e2878035004e 0x2140b6816f03b5 0x18ac285402784be 0x10e04780b2806b))) (q (q (w 0x15da031c3bf0a15 0x10c2894073877e 0x1eac32040438012 0x2760ac8000810b) (w 0xbcc06e83b70049 0x1e742ae402585ee 0x12ec17982b3004a 0x18e40ca40258402)) (q (w 0x1606e80050dea 0x1941d980530259 0x44c13283b90f3e 0x1414587ab0aba) (w 0xf2c060807b004a 0x60a002c20108ae 0xee4381804d046e 0xa040d282010962))))) (q (q (q (q (w 0x3741db850b004b 0x80425d84570046 0x874044808d00f6 0x12ec042801b0a26) (w 0x133400285130402 0x150a002c01b0052 0x12ec00285470152 0x12ec05440058402)) (q (w 0x6ca042c1a70402 0x31404285710f76 0x77c24781a70322 0x7ec21e820108ae) (w 0x161e58005010b 0x2b41d980650259 0x2a610e83b9001a 0x1f411f82db0629))) (q (q (w 0xa04161837b0046 0xa4c14a861d0426 0x2a4129825d051e 0x115c25d84f1099a) (w 0xa419f804b001a 0x874100837703f6 0xf2c00d85750772 0x8b41d0851280fb)) (q (w 0x9841478293052a 0x113c00182270106 0x1f400082bd08ae 0x1002000c0050036) (w 0x11dc387837b0676 0xa3c14982950426 0x138c26680a904a6 0x7ec014833f09e2)))) (q (q (q (w 0x15243ad83b90096 0x6c28a807d0002 0x56a000c0050796 0x964025850b0256) (w 0x110c0c883b905ca 0x5940d480f903da 0x6440fd8403087a 0x1f6000800500fa)) (q (w 0x2e400780870e49 0x15b41dc821d04b2 0x9e400d800100fa 0xedc02b4001800a) (w 0x16242a6850b00f6 0x16100845700e6 0x40a010c0210a25 0x5b40b7808b03c6))) (q (q (w 0x100c01381850352 0x123c2af85490322 0x1ce0fd843d03be 0x8404e809f0a15) (w 0x400d81a7000a 0x4042854a800b 0x1c432e821c8043 0xdec132821f0bd6)) (q (w 0xddc0b6816f02fa 0x1bc12f830b0722 0x84197870700e6 0x27c06280b507ae) (w 0x13c40ef84c1000a 0x401484cd03f6 0x58036 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150670551228321636384),(2,74961665885299113575587872),(3,8117414155483744428171),(4,1761313),(7,6912335879),(8,1117015863091724321),(9,93702598165046504173453352),(10,5369356358),(12,1121523315909451977),(13,16644890816),(14,9187564034978701901902),(15,1581239),(17,856740954532134532656006897696),(18,29319698144450738619826182),(19,4169319980766740086806),(20,3408064),(21,98967791911054),(25,16174809121),(26,127006882062382),(27,1941675),(28,8302003213202793668761),(29,1013416029835419671),(30,9187514495932623872204),(31,7711130882162963922958),(33,450593),(35,157235464634379),(36,121509995208902),(40,136903090692231),(42,5301985312),(43,9150666050926625734753),(44,13825851414),(45,113811735830663),(46,936862535235518598),(49,95665095450656),(50,4966318099),(51,544757697290793403921059741836),(52,96768567328814),(53,1085462629361762350),(54,116010759012502),(55,1612355194636263462),(58,5906292758),(60,8264929570074625835041),(63,1121528812930728141),(72,86441369298240723558268946),(73,123708951232545),(74,72544035606949261717733408),(75,131954281660448),(76,123708950945945),(77,118211393020039),(80,127005874307104),(81,1080987069696376864),(82,1693419987928932440),(83,104576547909599462217105414),(85,1013424271206694945),(86,6577274922),(87,16174653495),(89,450582),(91,6287799533524680755291466756358183),(92,450607),(93,157235464552455),(99,11438017253673466716182),(102,932341891634405515),(104,131953677705388),(106,1080963973643771936),(107,1044962121505972430),(108,12765583798753701396495),(114,869290945887281185),(116,1121528812796502220),(119,222104838832168),(120,544997684231807063),(125,31131758528153741401669642),(126,1080987066341130273),(128,292764215301898246),(130,1491118),(131,824257699667894444),(132,1013428127551463581),(133,127005875380393),(134,1396172513025056790),(136,594280739692173385788922978384),(137,123159127523420),(138,127558852468782),(139,75264635318065312367788238),(140,96768768704647),(145,1823999082314743823),(146,1121522766153654479),(147,29319365855347336775024646),(148,794653),(155,9187564043225642967215),(157,123709555343560),(159,91268995694638),(160,12766687287315572318227),(161,14361747488),(162,1657439569421631592),(164,1121528813870096557),(165,1693419988130340967),(167,175926222913568),(168,129661758702601574686015494),(172,118209782341767),(174,8486322025807343861928),(181,8486470661086043586694),(184,4132304886632685076520),(185,12886147105),(188,6980165670),(190,199018181943307),(191,8892344071655555342496),(196,2398324451753687334918),(204,13726043988679308509266),(208,132506251927705),(215,3691397142),(232,35737282355232),(236,48384350666807),(238,360331405865254926),(239,413),(246,432),(247,869290946961080477),(249,203416564064306),(250,23220379727),(253,420),(254,508942496047685664),(255,416),(256,428),(258,1121520016770343085),(270,262166),(274,56630755123279),(276,127008090284233),(280,7600743172038122463310),(285,9187564045974690562224),(286,1837521980254511180),(289,8302030243050049241230),(292,14564319433),(300,450602),(303,4362469408),(306,199018182058061),(309,1121520016703463627),(311,123709018054809),(315,9187564043225508987053),(318,131956429406289),(320,53332220182560),(322,13651626560120932646962),(325,126458870390880),(334,1540287703248658454),(335,9187564043225710379214),(339,6912786470),(341,1085495068377948360),(346,26297199091960027415724038),(349,113812742430862),(355,13726043988679308247090),(357,127005875298350),(362,8892344074404670046384),(364,20334247950),(366,53332488675360),(370,21072592943),(371,53332488618016),(382,106114617442457),(386,1441214007527989280),(395,4169432579004432777248),(401,136903627759817),(405,136904701305001),(406,66528037625944),(414,10200997911),(415,6510190624),(422,491575),(427,14832697501),(428,118761685942470),(432,753746),(434,753751),(435,1581110),(436,180238),(448,132503030833198),(458,1121528813870252237),(461,1121528813870227632),(463,4362567712),(467,23221330007),(472,869290946088640665),(475,100617059221639),(476,262158),(479,62126769430560),(482,9187564032779745624237),(490,111225640025577860217970735),(514,106114617417881),(535,213856219643910),(536,8486466158039661658246),(537,216055242899462),(540,224851335921670),(541,224853617901608),(542,3449143),(545,3547451),(555,3514655),(556,3547423),(557,216057524879400),(560,106114953126063),(575,3547447),(590,224306009833544),(600,3514711),(603,23220338699),(605,3514715),(607,103915929821352),(614,3416427),(621,103915594293390),(622,1080969474155085885),(624,1044962120432017454),(625,3449203),(632,3449191),(636,1035913683047817277),(674,614090803336724210853124243608),(693,19194372128),(708,157236672864278),(715,1121528813870252205),(722,10470228001),(724,1121528813870391479),(726,157236672864270),(728,15033958433),(734,1040449725315334286),(737,1085491219751624864),(743,1121520016703504534),(747,15101305032),(757,213310893555784),(763,1121528813870317781),(768,1040432130646196270),(773,113812742193290),(774,105564995961004),(777,9150598488137598763160),(783,8486322025257252274310),(784,21072674871),(787,136905372786854),(790,9187564043226247192749),(793,131953072807985),(800,23220379722),(801,136904298930380),(803,2877899250978160459782),(804,126456722907200),(805,1121528264047395029),(809,106115020226720),(810,123709823721632),(814,213858702778378),(817,1121528813870252208),(819,16711688364),(823,123708951240857),(832,75264635363109005894017224),(836,16711606444),(837,13208413754460270772294),(858,136904701567177),(870,96768768704678),(871,136903762043084),(875,136901479989416),(879,8486479672687237652682),(897,188022394642502),(905,205060126621702),(907,968387732626915470),(910,1013428677374443677),(914,2877899264722257174534),(916,1117025214175502509),(921,20804198438),(926,1013428677307007133),(929,1035947225669755014),(931,13824811023),(936,1433769),(941,126456051818550),(945,136905037152437),(948,199018853187631),(960,113812943519882),(967,8486470661086043488339),(968,74962293209700666021634215),(973,14462490573459618586630),(974,23220338767),(978,20804198422),(979,126456051392551),(980,9187564043223361241256),(981,123159127523403),(984,1121531013564604623),(985,1085495068646301872),(987,1639371844329496620),(988,1837530227933798444),(989,157235464757280),(990,96768164479022),(1001,544997681681260576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x8c03a80890049 0x16c04d850b0a26 0x12ec22b80570016 0x1400d80010402) (w 0x2e439282588017 0x15341dc808b010e 0x8610084570b12 0xb412980650c8d)) (q (w 0x9e40a6860b0526 0x84c03180238096 0x1d6c1dc868b001e 0x3540fd84f10a92) (w 0x1413c800b0042 0x30a007c0010036 0x22c04382590e4a 0x3c0c887d30356))) (q (q (w 0x9e4005802101aa 0x10f41008457000a 0x17aa002c00103f6 0x994032842f056e) (w 0x1eac0be879d042e 0x80425d855d0226 0x78c0c980fa8017 0x7f4172804d077a)) (q (w 0x8c285400f87aa 0x84c00b800b001e 0x15bc34583b900de 0x1414585710ada) (w 0x7ec27881df09b2 0xa426681ed0886 0x2b2000c01b0002 0xb1c0eb83b50f6e)))) (q (q (q (w 0x79421d84d709d2 0x160fd84e303c6 0x474005c11b02f1 0xddc1cf825f000a) (w 0x30c09180ac800b 0xb1c0c981d7043a 0x79421d80ef09d2 0x138c100845703c6)) (q (w 0xcf43d2400f83f6 0x8e0d085088043 0x14d40b883970015 0x57c003805e8017) (w 0x1dc1d680370f66 0x3cc1aa82d5041a 0x46436687910782 0x84005850d020e))) (q (q (w 0x5940fd843d0796 0x8c394814d04be 0x1da43dc80ac800f 0x145c1bb812f0876) (w 0x97c003850b02d2 0x7840f381e303ca 0x13341e5851b0002 0x1e1cf801b0052)) (q (w 0xd92005c3bb0289 0x1e6a011c0990222 0xddc22d837b002e 0xe44182816f00de) (w 0x107a00bc4dd09f2 0xbec1f8836d0016 0x145c1c8832d0296 0x8400b83550a32))))) (q (q (q (q (w 0x77c27684d9091e 0x7840fd84f1087a 0x2e12f81e503c6 0xc8419680230a25) (w 0xdbc14a851705f6 0x14241aa80e104de 0x41cf81e70016 0x143c00d80070a36)) (q (w 0x12ec1a580d88003 0x16c28540078402 0xa7404680a68017 0x12c422b82250282) (w 0x200bc2010976 0x2fc01f40238b62 0x50411280ab0592 0x158c10d8365053a))) (q (q (w 0x12c422b85130aea 0x9600482010976 0x144c00b801b0a2d 0x401180250012) (w 0x404985110036 0x17dc10840018046 0xb640aa40178d9e 0x3dc0ba850b0e8e)) (q (w 0x9c40b2811f0ec6 0x5c1cd83950782 0x431380f90d6a 0x198c09b860c802f) (w 0xe7406b8277053e 0x144200bc001002e 0xd641098015802a 0x5416f821c8037)))) (q (q (q (w 0x43c01540158502 0x6242864023836e 0x12c02780530046 0x5b4288825703ba) (w 0xe3c18b863302de 0x144a011c5190002 0x10441fc801b002a 0x5c13e85150046)) (q (w 0x5c05140158002 0x53a00ac01505f6 0x23c013401782de 0xedc3c785128037) (w 0x9ec28586410686 0xee402a84bb00f6 0x12011c201043a 0xffc2af8029099a))) (q (q (w 0xf0c11d40258002 0xe7c07b81e102ea 0x142c1a281b7037e 0x94011805505ce) (w 0x8e00a80010796 0x5ac03081270121 0x115c03d800d009e 0xb6c100821d0772)) (q (w 0x5bc12f4025834e 0x15841cf8377001e 0xffc0ac80250abe 0xddc00740258002) (w 0x157c2b081d103fa 0xffc012850b00aa 0x960118001002a 0x8f404a82190e05)))))) (q (q (q (q (q (w 0x340448439093a 0xee419f83470062 0x12ec16e8641043a 0x9428982010962) (w 0x5628a8023002a 0x143431081e50201 0x87400681ed0886 0x146200ac0150772)) (q (w 0xe4c0074023877e 0xc84010402586f6 0x302010c1fb087a 0x8a42eb836f0076) (w 0x50c10084570042 0x7a2010c01f0a1a 0x1c2458461032e 0x4f428a865d02be))) (q (q (w 0xd34025850b0256 0xee402387bb04b2 0x1e100845703f2 0x7a407680b90025) (w 0x1194003855d0252 0xbc32e84330916 0xee412c834d027a 0x7ec21e837903f2)) (q (w 0x2cc04580870322 0xee2003c3670042 0x1ec2de80138096 0x1e94003808f0a26) (w 0x1e1b381fb087a 0x1432010c2310ac5 0x1e003801f0086 0x72c0e2807901ed)))) (q (q (q (w 0x19541574027839a 0x23c0d7402d86e2 0xd9a017c0090a26 0x14d2018c50b0172) (w 0xde2948129080a 0x1394163815103d1 0xfb432e819b0916 0x9641bb813d0262)) (q (w 0x7ec271834d0322 0x87404580870402 0x8740408037007f 0x145400381f906ce) (w 0x7e401340378062 0x440728538804f 0x2428980f1004e 0xec42954011819e))) (q (q (w 0x34c00880c901fa 0xc401b85150a2e 0x3e40d64011800e 0x9e0fd843d02c2) (w 0x194c3a884bf02b9 0x1c00f817b040e 0x43428b40318192 0xc428581fb087a)) (q (w 0x144c04780070022 0xdc00f850d0012 0x44337833c8023 0x158c01080a48063) (w 0xd02010c5610abe 0xd1405d8361056a 0x15140168141046a 0x23c06486130042))))) (q (q (q (q (w 0x12c422b80090a26 0x77c27682010976 0xaec001861e8043 0x142a001c01f0c16) (w 0xda40258003018e 0x7b40ec847f0426 0x42419e82fb0a26 0x143407180990e7a)) (q (w 0xe0038011003e 0x7c28680310439 0xb433785a4805b 0x144a001c0110006) (w 0x143419e808f0072 0x87400880e3003e 0x10143338020805b 0x144c047805903de))) (q (q (w 0x1434071802d0012 0xc0038011003e 0xcf417e81048043 0x7c286801f043a) (w 0x4401d821c805b 0x7c01680318a1a 0x169417e8058806f 0x24289850d011e)) (q (w 0xc01080370192 0x5ec0134003803e 0xda402587470a16 0x90c14486de8043) (w 0x5fc2e183710092 0x23c01040278552 0xb400485130a1a 0x4400f8007004e)))) (q (q (q (w 0x7c01840038006 0x602001c0030192 0x4cc2854007829a 0x460a6805c8013) (w 0x1ea200fc4db0a15 0x41c2854021829a 0xb6066850a804f 0x142a018c14d012d)) (q (w 0xc000402b8056 0xe6001850e806f 0xc8c367864b0421 0x11e00185b08077) (w 0x2da024c0030125 0x97c39981e503c6 0x6440f6847f073e 0x155401f8552809b))) (q (q (w 0x3c1cf403f8006 0x123c00b83ff06ee 0x22c392400f83be 0x3042d68259010e) (w 0x15ca00bc1ed08b2 0x13e0ff84cd000a 0x9e400b800f0ad9 0xdc1ff803f009e)) (q (w 0xc00a803e802f 0x13200bc043002e 0xc8c340403f86ee 0xfb40f983f10a26) (w 0xc2aa86490002 0x13a000c1fb09c6 0x13401b83ff001e 0x60c880170002))))))) (q (q (q (q (q (w 0xa12007c31f022d 0x138c0c885130036 0xffc007804f03f6 0xfb415983f1006e) (w 0x138c0c8803f07de 0x5c000850f03f6 0x605c80430006 0x41bc804d0071)) (q (w 0x1a2000c0b90086 0x1cca007c0f902ca 0x7b423f81a70f4e 0xe1c0908020802f) (w 0x3c12f401b873a 0x7b423f80af0e66 0x5c007c0390002 0x40d3800f0036))) (q (q (w 0x60c8802f006e 0xf12007c0030065 0x428640178702 0x12dc38981988037) (w 0xb7415c8089068e 0x8610e81fb09c6 0x83c02280eb00cd 0xec0e0802f86ae)) (q (w 0x8400f85130646 0x4a4006804b0a5e 0x192407b821d0772 0x6fc1ff80030aa6) (w 0x80425d801b036e 0x9426e400d806e 0x84c01784f906ee 0xc8c01d81c10e2e)))) (q (q (q (w 0x7ec27883ff0006 0x3dc00f821d00f6 0x6fc0db83b90096 0x3401b801b073e) (w 0x144c1d38430801b 0x1441dc804b001a 0xdc10084bb0036 0x7e0168026801b)) (q (w 0x34010c0a10035 0x1ef400480d0801b 0x261658601027e 0x7a006c0470019) (w 0x7e3218261040a 0x7c105826b0465 0x49407b8291051e 0x6fc005800d036e))) (q (q (w 0xc8c092813a803f 0x4c00f4025863e 0x8ca00fc01b006e 0x7a013c60b0f02) (w 0x7e00680030126 0x103c38e80e706e5 0xd408a82870382 0x6400d80030012)) (q (w 0x2600f800d006e 0x9c020806b0dad 0x2e004800b0862 0xc6415180170dad) (w 0x4c004800b01d2 0x9e40048003003a 0x2e00d8037037e 0x165a006c07f0079))))) (q (q (q (q (w 0x1a24270802b050e 0xb2c01b839d036e 0x26004801b0016 0x2e00180930b61) (w 0xe401180098012 0x4c02480470027 0xa0414a800c8027 0x4c001801d05f6)) (q (w 0x15b2006c279006e 0x133401c800d000a 0xc1e583ff0052 0x107a002c0370026) (w 0xf0c2cb81490f62 0x924155832b01ee 0xe7413c801d036e 0xdc00d8013000a))) (q (q (w 0x42c00340058006 0x42003c62d0cc6 0x9e400e80250e86 0x14400980050552) (w 0x2400180370036 0x2400d8003000e 0x4c00282a9006e 0x5401c40058016)) (q (w 0xa9a003c0050006 0xbdc036821301f2 0xdc00d831f0b9e 0x7b422c856b000e) (w 0x7d428840098a2e 0x144c10084bb000a 0x2601080058012 0x2600480030061)))) (q (w 0xdc00181c102e5 0x600080090a1a 0x1400385a90035 0x2001c001006e) (w 0x3001e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h8 h31 h55 h59 h61 h72 h79 h92 h95 h117 h123 h125 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u53 := (R (R (R Z3913 u8 8) u72 72) u117 117)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u29 := (R (R (R Z3902 u8 8) u72 72) u93 93)
  have u45 := (R (R (R Z3908 u8 8) u72 72) u109 109)
  have u57 := (R (R (R Z3915 u8 8) u72 72) u121 121)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u92 Z1643 92),Z3085,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z518 15),(R (R Z1982 u47 47) u55 55),Z3589,(R u15 Z518 15)⟩,⟨(R Z938 u17 17),Z2228,Z3884,(R Z938 u17 17)⟩,⟨(R Z1229 u72 72),(R (R Z2620 u55 55) u59 59),(R Z1229 u72 72),(R Z1229 u72 72)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1769 u33 33),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u65 Z128 65)⟩,⟨Z565,Z2039,Z3682,Z565⟩,⟨(R u92 (R u82 Z998 82) 92),Z2256,Z3925,(R u92 (R u82 Z998 82) 92)⟩,⟨(R u92 (R u82 Z1325 82) 92),Z2681,(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1826 98),Z3337,(R u65 Z239 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3758,(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47)⟩,⟨(R u82 Z1107 82),(R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61),Z4035,(R u82 Z1107 82)⟩,⟨(R u92 Z1430 92),(R u126 Z2793 126),(R u92 Z1430 92),(R u92 Z1430 92)⟩⟩,⟨⟨Z406,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3496,Z406⟩,⟨Z816,(R (R Z2191 u47 47) u59 59),Z3835,Z816⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2458 u47 47),Z4110,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1500,(R (R Z2906 u119 119) u128 128),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3111,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z525 15),Z1997,Z3596,(R u15 Z525 15)⟩,⟨Z950,Z2233,(R (R Z3896 u8 8) u72 72),Z950⟩,⟨(R u29 Z1236 29),(R (R Z2644 u113 113) u123 123),(R u29 Z1236 29),(R u29 Z1236 29)⟩⟩,⟨⟨(R (R Z188 u66 66) u72 72),Z1780,(R u63 Z3272 63),(R (R Z188 u66 66) u72 72)⟩,⟨(R u92 Z601 92),Z2045,Z3688,(R u92 Z601 92)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2261,Z3934,(R u92 (R u82 Z1011 82) 92)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2695 u114 114),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u98 Z1836 98),Z3385,(R (R Z296 u66 66) u72 72)⟩,⟨Z777,(R u34 Z2128 34),Z3789,Z777⟩,⟨(R u82 Z1120 82),(R u45 Z2331 45),Z4044,(R u82 Z1120 82)⟩,⟨(R u92 Z1437 92),(R (R Z2802 u114 114) u117 117),(R u92 Z1437 92),(R u92 Z1437 92)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1922 34),Z3539,(R u65 Z447 65)⟩,⟨(R (R Z825 u72 72) u79 79),Z2200,Z3849,(R (R Z825 u72 72) u79 79)⟩,⟨Z1187,Z2476,Z4120,Z1187⟩,⟨(R Z1526 u62 62),(R Z2911 u128 128),(R Z1526 u62 62),(R Z1526 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3118 u123 123) u128 128),(R u1 Z101 1)⟩,⟨Z536,(R (R Z2009 u111 111) u119 119),Z3617,Z536⟩,⟨(R Z964 u81 81),Z2241,(R (R Z3906 u8 8) u72 72),(R Z964 u81 81)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2652,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1795 u97 97),Z3318,(R u1 Z207 1)⟩,⟨Z613,(R Z2063 u72 72),Z3722,Z613⟩,⟨(R u53 (R u29 Z1043 29) 53),Z2267,Z3949,(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u92 Z1375 92),(R u53 Z2706 53),(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩,⟨⟨(R u15 Z317 15),Z1850,Z3462,(R u15 Z317 15)⟩,⟨(R u15 Z783 15),(R u98 Z2152 98),Z3806,(R u15 Z783 15)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u126 Z2369 126),Z4068,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u92 Z1441 92),Z2879,(R u92 Z1441 92),(R u92 Z1441 92)⟩⟩,⟨⟨Z469,(R u98 Z1942 98),Z3546,Z469⟩,⟨(R u82 Z906 82),(R Z2218 u111 111),Z3861,(R u82 Z906 82)⟩,⟨(R Z1205 u8 8),(R (R Z2485 u111 111) u128 128),Z4139,(R Z1205 u8 8)⟩,⟨(R u126 Z1541 126),Z2965,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1754,(R u126 (R u125 Z3211 125) 126),(R u65 Z115 65)⟩,⟨Z554,Z2016,Z3633,Z554⟩,⟨(R Z969 u81 81),Z2252,(R (R Z3914 u8 8) u72 72),(R Z969 u81 81)⟩,⟨(R u18 Z1297 18),Z2665,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1801 34),Z3327,(R u65 Z231 65)⟩,⟨Z721,(R u57 (R u45 Z2076 45) 57),Z3738,Z721⟩,⟨(R (R (R Z1075 u81 81) u93 93) u117 117),Z2273,Z3959,(R (R (R Z1075 u81 81) u93 93) u117 117)⟩,⟨(R u92 Z1425 92),(R (R (R u53 Z2726 53) u55 55) u61 61),(R u92 Z1425 92),(R u92 Z1425 92)⟩⟩,⟨⟨Z342,(R u45 Z1867 45),Z3467,Z342⟩,⟨Z790,Z2166,Z3826,Z790⟩,⟨Z1161,(R u126 Z2375 126),Z4077,Z1161⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2897,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R Z509 u66 66),Z1958,Z3575,(R Z509 u66 66)⟩,⟨Z917,(R (R Z2222 u111 111) u123 123),Z3880,Z917⟩,⟨Z1215,Z2594,Z1215,Z1215⟩,⟨Z1606,(R u126 Z3003 126),Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 Z1644 92),(R (R Z3093 u28 28) u59 59),(R u65 Z24 65)⟩,⟨(R u15 Z519 15),(R (R Z1983 u47 47) u55 55),Z3591,(R u15 Z519 15)⟩,⟨(R Z940 u17 17),Z2229,Z3885,(R Z940 u17 17)⟩,⟨(R Z1231 u72 72),Z2630,(R Z1231 u72 72),(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z129 65),Z1777,(R u63 Z3269 63),(R u65 Z129 65)⟩,⟨(R Z588 u28 28),Z2040,Z3683,(R Z588 u28 28)⟩,⟨(R u82 Z1000 82),Z2257,Z3928,(R u82 Z1000 82)⟩,⟨(R u92 (R u82 Z1328 82) 92),Z2682,(R u92 (R u82 Z1328 82) 92),(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨Z281,(R u98 Z1827 98),Z3339,Z281⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),Z2117,Z3762,(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47)⟩,⟨(R u82 Z1109 82),(R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61),Z4038,(R u82 Z1109 82)⟩,⟨(R u92 Z1432 92),(R u126 Z2794 126),(R u92 Z1432 92),(R u92 Z1432 92)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1906 34),Z3498,(R u1 Z420 1)⟩,⟨Z819,(R (R Z2193 u47 47) u59 59),Z3837,Z819⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2459 u47 47),Z4112,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u29 Z1501 29),(R (R Z2907 u119 119) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1735 98),(R u92 Z3112 92),Z88⟩,⟨(R u15 Z529 15),(R (R Z2005 u111 111) u119 119),Z3598,(R u15 Z529 15)⟩,⟨Z952,Z2235,(R (R Z3900 u8 8) u72 72),Z952⟩,⟨(R u29 Z1241 29),(R (R Z2645 u119 119) u123 123),(R u29 Z1241 29),(R u29 Z1241 29)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1789,(R u63 Z3273 63),(R (R Z190 u66 66) u72 72)⟩,⟨(R u92 Z607 92),Z2051,Z3718,(R u92 Z607 92)⟩,⟨Z1023,Z2262,Z3936,Z1023⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2696 u114 114),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z300,(R u98 Z1837 98),Z3424,Z300⟩,⟨(R u15 Z778 15),(R u98 Z2145 98),Z3799,(R u15 Z778 15)⟩,⟨Z1126,(R u45 Z2333 45),Z4046,Z1126⟩,⟨(R u92 Z1438 92),Z2859,(R u92 Z1438 92),(R u92 Z1438 92)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1932 98),Z3540,(R u65 Z450 65)⟩,⟨(R (R Z828 u72 72) u79 79),Z2205,Z3854,(R (R Z828 u72 72) u79 79)⟩,⟨Z1191,Z2479,Z4122,Z1191⟩,⟨Z1538,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1746,(R u126 (R u125 Z3208 125) 126),(R u1 Z102 1)⟩,⟨Z542,(R (R Z2010 u111 111) u119 119),Z3619,Z542⟩,⟨(R Z965 u81 81),Z2242,(R (R Z3907 u8 8) u72 72),(R Z965 u81 81)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z2654,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1796 u97 97),Z3319,(R u65 Z221 65)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z2064,Z3724,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨Z1052,Z2268,Z3952,Z1052⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z318 15),Z1852,Z3463,(R u15 Z318 15)⟩,⟨(R u15 Z784 15),(R u98 Z2154 98),Z3808,(R u15 Z784 15)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2370,Z4070,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u92 Z1442 92),(R Z2880 u55 55),(R u92 Z1442 92),(R u92 Z1442 92)⟩⟩,⟨⟨Z486,(R u98 Z1943 98),Z3564,Z486⟩,⟨(R u82 Z907 82),(R (R Z2219 u111 111) u123 123),Z3866,(R u82 Z907 82)⟩,⟨Z1210,(R (R Z2486 u111 111) u128 128),Z4154,Z1210⟩,⟨(R u126 Z1542 126),(R u57 Z2969 57),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1763,(R u126 (R u125 Z3212 125) 126),(R u65 Z125 65)⟩,⟨Z558,Z2019,Z3639,Z558⟩,⟨(R u18 Z971 18),Z2253,(R (R Z3916 u8 8) u72 72),(R u18 Z971 18)⟩,⟨(R u18 Z1306 18),(R Z2673 u50 50),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1802 34),Z3328,(R u65 Z232 65)⟩,⟨Z722,(R u45 Z2077 45),Z3739,Z722⟩,⟨Z1076,(R u45 Z2281 45),Z4019,Z1076⟩,⟨(R u92 Z1426 92),Z2753,(R u92 Z1426 92),(R u92 Z1426 92)⟩⟩,⟨⟨Z345,(R u53 Z1868 53),Z3488,Z345⟩,⟨Z793,Z2170,Z3829,Z793⟩,⟨(R Z1176 u95 95),Z2435,Z4103,(R Z1176 u95 95)⟩,⟨(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),Z2898,(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61)⟩⟩,⟨⟨Z512,Z1962,Z3577,Z512⟩,⟨Z924,Z2223,Z3881,Z924⟩,⟨Z1217,(R (R Z2615 u55 55) u59 59),Z1217,Z1217⟩,⟨(R (R Z1629 u28 28) u31 31),(R u126 Z3004 126),(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 Z1649 92),(R (R Z3094 u28 28) u59 59),(R u65 Z25 65)⟩,⟨Z522,(R (R Z1984 u47 47) u55 55),Z3594,Z522⟩,⟨(R Z941 u17 17),Z2230,Z3886,(R Z941 u17 17)⟩,⟨(R Z1234 u72 72),(R (R (R Z2641 u113 113) u119 119) u123 123),(R Z1234 u72 72),(R Z1234 u72 72)⟩⟩,⟨⟨(R u65 Z130 65),Z1778,(R u63 Z3270 63),(R u65 Z130 65)⟩,⟨(R u92 Z594 92),Z2042,Z3684,(R u92 Z594 92)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2258,Z3929,(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2690,(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨Z293,(R u98 Z1828 98),Z3341,Z293⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z2119 34),Z3763,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1113 82),Z2329,Z4039,(R u82 Z1113 82)⟩,⟨(R u92 Z1433 92),Z2795,(R u92 Z1433 92),(R u92 Z1433 92)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1910 34),Z3500,(R u1 Z421 1)⟩,⟨Z822,(R (R Z2195 u47 47) u59 59),Z3842,Z822⟩,⟨Z1182,(R Z2460 u47 47),Z4115,Z1182⟩,⟨(R u29 Z1502 29),(R (R Z2909 u119 119) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1736 98),(R u92 Z3113 92),(R u1 Z99 1)⟩,⟨(R u15 Z530 15),(R Z2006 u111 111),Z3613,(R u15 Z530 15)⟩,⟨Z960,Z2236,(R (R Z3901 u8 8) u72 72),Z960⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R (R Z2646 u113 113) u119 119) u123 123),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨Z194,Z1790,(R u63 Z3274 63),Z194⟩,⟨(R u92 Z608 92),Z2054,Z3719,(R u92 Z608 92)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2265,Z3938,(R u53 (R u29 Z1032 29) 53)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2697 u114 114),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1838 98),Z3432,(R u15 Z314 15)⟩,⟨(R u15 Z780 15),(R u98 Z2148 98),Z3803,(R u15 Z780 15)⟩,⟨Z1129,(R u126 Z2367 126),Z4048,Z1129⟩,⟨(R u92 Z1439 92),Z2870,(R u92 Z1439 92),(R u92 Z1439 92)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1936 98),Z3542,(R u65 Z452 65)⟩,⟨(R u18 Z891 18),Z2211,Z3858,(R u18 Z891 18)⟩,⟨Z1197,(R (R Z2482 u111 111) u128 128),Z4135,Z1197⟩,⟨(R u126 Z1539 126),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1751,(R u126 (R u125 Z3209 125) 126),(R u1 Z103 1)⟩,⟨Z547,Z2011,Z3620,Z547⟩,⟨(R Z966 u81 81),Z2247,(R (R Z3909 u8 8) u72 72),(R Z966 u81 81)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),Z2655,(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨(R u65 Z225 65),Z1799,Z3321,(R u65 Z225 65)⟩,⟨Z718,(R u45 Z2065 45),Z3726,Z718⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),Z2269,Z3955,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩,⟨(R u92 Z1421 92),(R (R (R u53 Z2722 53) u55 55) u61 61),(R u92 Z1421 92),(R u92 Z1421 92)⟩⟩,⟨⟨(R u15 Z320 15),(R u45 Z1854 45),Z3464,(R u15 Z320 15)⟩,⟨(R u15 Z787 15),(R u98 Z2157 98),Z3810,(R u15 Z787 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u126 Z2371 126),Z4073,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u92 Z1444 92),(R Z2881 u55 55),(R u92 Z1444 92),(R u92 Z1444 92)⟩⟩,⟨⟨Z498,(R u98 Z1944 98),Z3572,Z498⟩,⟨(R u82 Z910 82),(R Z2220 u123 123),Z3868,(R u82 Z910 82)⟩,⟨Z1212,(R Z2487 u128 128),Z4156,Z1212⟩,⟨(R u126 Z1545 126),Z2981,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1764,(R u126 Z3220 126),(R u65 Z126 65)⟩,⟨(R Z559 u79 79),Z2025,Z3641,(R Z559 u79 79)⟩,⟨(R u18 Z983 18),Z2254,Z3918,(R u18 Z983 18)⟩,⟨(R Z1311 u28 28),Z2678,(R Z1311 u28 28),(R Z1311 u28 28)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1810 34),Z3333,(R u65 Z233 65)⟩,⟨Z723,Z2094,Z3741,Z723⟩,⟨(R u18 Z1081 18),(R (R (R u45 Z2297 45) u47 47) u61 61),Z4025,(R u18 Z1081 18)⟩,⟨(R u92 Z1427 92),(R u53 Z2757 53),(R u92 Z1427 92),(R u92 Z1427 92)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R u53 (R u45 Z1872 45) 53),Z3489,(R (R Z347 u72 72) u79 79)⟩,⟨Z796,Z2174,Z3830,Z796⟩,⟨(R (R Z1177 u95 95) u119 119),Z2446,Z4105,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),Z2901,(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z513 15),Z1971,Z3578,(R u15 Z513 15)⟩,⟨Z935,Z2224,Z3882,Z935⟩,⟨Z1223,(R (R Z2616 u55 55) u59 59),Z1223,Z1223⟩,⟨(R Z1630 u31 31),(R (R Z3015 u114 114) u121 121),(R Z1630 u31 31),(R Z1630 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1656 u95 95) u128 128),(R (R Z3096 u28 28) u59 59),(R u65 Z28 65)⟩,⟨(R u15 Z524 15),Z1991,Z3595,(R u15 Z524 15)⟩,⟨Z948,Z2231,(R (R Z3895 u8 8) u72 72),Z948⟩,⟨Z1235,(R (R (R Z2642 u113 113) u119 119) u123 123),Z1235,Z1235⟩⟩,⟨⟨Z176,Z1779,(R u63 Z3271 63),Z176⟩,⟨(R u92 Z597 92),Z2043,Z3686,(R u92 Z597 92)⟩,⟨(R u82 Z1009 82),Z2259,Z3931,(R u82 Z1009 82)⟩,⟨Z1341,Z2691,Z1341,Z1341⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R u98 Z1829 98),Z3382,(R (R Z295 u66 66) u72 72)⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R u34 Z2125 34),Z3787,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u82 Z1115 82),(R u45 Z2330 45),Z4041,(R u82 Z1115 82)⟩,⟨(R u92 Z1436 92),(R u126 Z2799 126),(R u92 Z1436 92),(R u92 Z1436 92)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1911 34),Z3538,(R u65 Z437 65)⟩,⟨(R (R Z824 u72 72) u79 79),(R (R Z2196 u47 47) u59 59),Z3848,(R (R Z824 u72 72) u79 79)⟩,⟨Z1184,Z2472,Z4118,Z1184⟩,⟨(R u29 Z1503 29),(R (R Z2910 u119 119) u128 128),(R u29 Z1503 29),(R u29 Z1503 29)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1739 98),(R u92 Z3117 92),(R u1 Z100 1)⟩,⟨(R u15 Z531 15),(R (R Z2008 u111 111) u119 119),Z3614,(R u15 Z531 15)⟩,⟨Z961,Z2240,(R (R Z3903 u8 8) u72 72),Z961⟩,⟨(R u29 Z1247 29),Z2647,(R u29 Z1247 29),(R u29 Z1247 29)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1794 u97 97),Z3317,(R u1 Z206 1)⟩,⟨(R u92 Z610 92),(R Z2060 u72 72),Z3721,(R u92 Z610 92)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2266,Z3946,(R u53 (R u29 Z1038 29) 53)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2699 u114 114),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z315 15),(R u98 Z1839 98),Z3460,(R u15 Z315 15)⟩,⟨(R u15 Z781 15),(R u98 Z2151 98),Z3805,(R u15 Z781 15)⟩,⟨Z1141,Z2368,Z4067,Z1141⟩,⟨(R u92 Z1440 92),Z2878,(R u92 Z1440 92),(R u92 Z1440 92)⟩⟩,⟨⟨Z459,(R u98 Z1937 98),Z3543,Z459⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2217 u111 111) u123 123),Z3860,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1200,(R (R Z2484 u111 111) u128 128),Z4137,Z1200⟩,⟨Z1540,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1752,(R u126 (R u125 Z3210 125) 126),(R u1 Z104 1)⟩,⟨Z548,Z2013,Z3632,Z548⟩,⟨(R Z967 u81 81),Z2250,(R (R Z3912 u8 8) u72 72),(R Z967 u81 81)⟩,⟨Z1288,Z2656,Z1288,Z1288⟩⟩,⟨⟨(R u65 Z226 65),(R u34 Z1800 34),Z3325,(R u65 Z226 65)⟩,⟨Z720,(R u57 (R u45 Z2070 45) 57),Z3735,Z720⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2270,Z3957,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R u92 Z1424 92),(R (R (R u53 Z2724 53) u55 55) u61 61),(R u92 Z1424 92),(R u92 Z1424 92)⟩⟩,⟨⟨(R Z323 u8 8),(R u53 (R u45 Z1866 45) 53),Z3465,(R Z323 u8 8)⟩,⟨Z789,(R u98 Z2158 98),Z3817,Z789⟩,⟨(R (R Z1155 u31 31) u55 55),(R u126 Z2374 126),Z4075,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u29 Z1452 29),(R Z2884 u55 55),(R u29 Z1452 29),(R u29 Z1452 29)⟩⟩,⟨⟨Z504,(R u98 Z1948 98),Z3574,Z504⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2221 u111 111) u123 123),Z3875,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1213,(R u57 (R u53 Z2499 53) 57),Z4163,Z1213⟩,⟨(R u126 Z1546 126),(R (R Z2991 u50 50) u62 62),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1765,(R (R u126 Z3229 126) u128 128),(R u65 Z127 65)⟩,⟨(R Z564 u79 79),Z2028,Z3642,(R Z564 u79 79)⟩,⟨(R u82 Z997 82),Z2255,Z3923,(R u82 Z997 82)⟩,⟨(R u92 (R u82 Z1316 82) 92),Z2680,(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1813 34),Z3335,(R u65 Z237 65)⟩,⟨(R u15 Z729 15),(R (R Z2112 u97 97) u109 109),Z3756,(R u15 Z729 15)⟩,⟨(R u82 Z1103 82),(R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61),Z4032,(R u82 Z1103 82)⟩,⟨(R u92 Z1429 92),(R (R Z2779 u50 50) u62 62),(R u92 Z1429 92),(R u92 Z1429 92)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1882,Z3495,(R (R Z348 u72 72) u79 79)⟩,⟨Z815,Z2179,Z3831,Z815⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2456 u47 47),Z4108,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),Z2904,(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61)⟩⟩,⟨⟨Z516,(R (R Z1979 u47 47) u55 55),Z3579,Z516⟩,⟨Z936,Z2226,Z3883,Z936⟩,⟨Z1226,(R (R Z2619 u55 55) u59 59),Z1226,Z1226⟩,⟨(R (R Z1631 u28 28) u31 31),Z3071,(R (R Z1631 u28 28) u31 31),(R (R Z1631 u28 28) u31 31)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
