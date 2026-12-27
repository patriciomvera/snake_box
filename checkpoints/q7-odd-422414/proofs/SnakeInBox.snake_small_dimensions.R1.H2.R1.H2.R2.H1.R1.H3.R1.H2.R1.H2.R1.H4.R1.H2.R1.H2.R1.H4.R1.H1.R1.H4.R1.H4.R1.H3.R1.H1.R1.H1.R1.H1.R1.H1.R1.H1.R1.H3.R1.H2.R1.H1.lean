import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 1138823) (lf 33539064422427) (lf 132506990739632) (lf 1138823)) (node (lf 6493974569610265067656) (lf 14564270279) (lf 909375) (lf 6493974569610265067656)) (node (lf 6936696433977169445004) (lf 133055135768722) (lf 105565599039546) (lf 6936696433977169445004)) (node (lf 97318524510351) (lf 128108608643271) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 110511187435657) (lf 35738222026781) (lf 138005018599603) (lf 110511187435657)) (node (lf 14161436819) (lf 113263389532298) (lf 102264245534736) (lf 14161436819)) (node (lf 88521223381137) (lf 14967054487) (lf 133054732320846) (lf 88521223381137)) (node (lf 11879702673) (lf 136905372803273) (lf 11879702673) (lf 11879702673))) (node (node (lf 9731940491) (lf 4228309039) (lf 8121147507) (lf 9731940491)) (node (lf 84122774184073) (lf 495439944778039310) (lf 1277980) (lf 84122774184073)) (node (lf 126456052433063) (lf 5973286937) (lf 126456052433063) (lf 126456052433063)) (node (lf 133603213598867) (lf 1126029664987136170) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 113811198697611) (lf 178126521466952) (lf 136905641107641) (lf 113811198697611)) (node (lf 7969822186296669536392) (lf 132505178595533) (lf 1982578) (lf 7969822186296669536392)) (node (lf 1548459) (lf 1827023) (lf 1548459) (lf 1548459)) (node (lf 35737953558553) (lf 7449960527) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 9597689991) (lf 103916399648939) (lf 1085497268139327664) (lf 9597689991)) (node (lf 7674638256168252850312) (lf 15638077641) (lf 3350935) (lf 7674638256168252850312)) (node (lf 8117414155484147122316) (lf 14295916693) (lf 131953878499386) (lf 8117414155484147122316)) (node (lf 96768768688270) (lf 127558852821190) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 9597722763) (lf 4362575925) (lf 1126034063570518194) (lf 9597722763)) (node (lf 85772108734610) (lf 14832738507) (lf 128652524994576) (lf 85772108734610)) (node (lf 88521156264080) (lf 14161600663) (lf 133056342933606) (lf 88521156264080)) (node (lf 132503030849681) (lf 136355549880520) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 10537279629) (lf 292768064666533920) (lf 7986896951) (lf 10537279629)) (node (lf 101715631349911) (lf 999913480378728646) (lf 126454307012636) (lf 101715631349911)) (node (lf 58827831894059) (lf 16711885001) (lf 58827831894059) (lf 58827831894059)) (node (lf 1499191) (lf 1941613) (lf 1499191) (lf 1499191))) (node (node (lf 927837190414786698) (lf 14228750536) (lf 136905573990584) (lf 927837190414786698)) (node (lf 3959660571) (lf 132505178595473) (lf 105564793733166) (lf 3959660571)) (node (lf 1450125) (lf 5906235424) (lf 1450125) (lf 1450125)) (node (lf 35737953443865) (lf 7449731119) (lf 35737953443865) (lf 35737953443865)))) (node (node (node (lf 10134610055) (lf 138001260109979) (lf 531488535422320690) (lf 10134610055)) (node (lf 10403094675) (lf 15638012041) (lf 3178821) (lf 10403094675)) (node (lf 2214830105) (lf 16443482325) (lf 126456722931776) (lf 2214830105)) (node (lf 35737416622121) (lf 127008761233574) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 10403045515) (lf 12685107357) (lf 2007157) (lf 10403045515)) (node (lf 10268893331) (lf 15906513101) (lf 85772107743256) (lf 10268893331)) (node (lf 19596214312) (lf 122060287918230) (lf 136355146301546) (lf 19596214312)) (node (lf 132504104607889) (lf 495455339819909162) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 918820095555379338) (lf 106115557171377) (lf 66528440393785) (lf 918820095555379338)) (node (lf 119307280490633) (lf 999912930287337614) (lf 1425454) (lf 119307280490633)) (node (lf 12550758539) (lf 136903761928345) (lf 12550758539) (lf 12550758539)) (node (lf 101717107859607) (lf 15906726093) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 114908697059469) (lf 15503794375) (lf 16846250171) (lf 114908697059469)) (node (lf 85772310036618) (lf 941365585509941392) (lf 102266795671606) (lf 85772310036618)) (node (lf 1941645) (lf 194621209362531) (lf 1941645) (lf 1941645)) (node (lf 136902151184567) (lf 508967238281003088) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 13355901063) (lf 1126003273486450842) (lf 134706483716307) (lf 13355901063)) (node (lf 12013723795) (lf 7181295691) (lf 3187075) (lf 12013723795)) (node (lf 35736342700049) (lf 14967054547) (lf 136352327729216) (lf 35736342700049)) (node (lf 62125695688721) (lf 66528037642281) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13624369291) (lf 4362592311) (lf 136905641320661) (lf 13624369291)) (node (lf 12282159251) (lf 8707854109071898132620) (lf 113259898847256) (lf 12282159251)) (node (lf 127005875364007) (lf 1777753) (lf 127005875364007) (lf 127005875364007)) (node (lf 11289920813158069854226) (lf 138004481728715) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 113809185431691) (lf 106115490054320) (lf 545000433883217976) (lf 113809185431691)) (node (lf 119309428007049) (lf 5436465169) (lf 1687630) (lf 119309428007049)) (node (lf 129205167055019) (lf 606234) (lf 129205167055019) (lf 129205167055019)) (node (lf 828762948696850582) (lf 7584211047) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 97316510998665) (lf 127007486173319) (lf 950332) (lf 97316510998665)) (node (lf 1286173) (lf 1728595) (lf 128655075131446) (lf 1286173)) (node (lf 4058562945784431853582) (lf 16242262243) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 136352328261814) (lf 132507057856721) (lf 136352328261814) (lf 136352328261814))))) (node (node (node (node (lf 1204359) (lf 279256166205636650) (lf 1085497268139327664) (lf 1204359)) (node (lf 7674566190327676371080) (lf 15638012103) (lf 7919747134) (lf 7674566190327676371080)) (node (lf 8117288054694580748428) (lf 14564368595) (lf 113262180548666) (lf 8117288054694580748428)) (node (lf 97318524477583) (lf 128108608643239) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 109960827576454) (lf 4362575931) (lf 138005018468531) (lf 109960827576454)) (node (lf 7748434236364146507923) (lf 128656552321162) (lf 105562780467216) (lf 7748434236364146507923)) (node (lf 106113677893785) (lf 14564253847) (lf 136353267253326) (lf 106113677893785)) (node (lf 16174686383) (lf 136355549880550) (lf 16174686383) (lf 16174686383))) (node (node (lf 112709673787531) (lf 1581121) (lf 8121147495) (lf 112709673787531)) (node (lf 101715094462613) (lf 114912858267791) (lf 95667980976156) (lf 101715094462613)) (node (lf 126455515504774) (lf 8120901657) (lf 126455515504774) (lf 126455515504774)) (node (lf 102266796662930) (lf 1062978719843958954) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 113811198697607) (lf 1679561) (lf 136904835801273) (lf 113811198697607)) (node (lf 7969822190145161576584) (lf 114912858316945) (lf 2031736) (lf 7969822190145161576584)) (node (lf 1400973) (lf 720976) (lf 1400973) (lf 1400973)) (node (lf 66524816023607) (lf 7449960495) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 10134560903) (lf 103916399648923) (lf 1990771) (lf 10134560903)) (node (lf 7674638256168252833928) (lf 14027399305) (lf 3178789) (lf 7674638256168252833928)) (node (lf 8117414157133615890572) (lf 14832836821) (lf 133053390143546) (lf 8117414157133615890572)) (node (lf 96768768655502) (lf 127558852821158) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 10403029131) (lf 4362575901) (lf 1126034063570387122) (lf 10403029131)) (node (lf 116558434312338) (lf 15906480331) (lf 131951059927056) (lf 116558434312338)) (node (lf 105563922071704) (lf 14966907031) (lf 136354877866086) (lf 105563922071704)) (node (lf 12953460881) (lf 61030211084363) (lf 12953460881) (lf 12953460881))) (node (node (lf 112710479126669) (lf 292768064666468384) (lf 7986798647) (lf 112710479126669)) (node (lf 119307817394327) (lf 936862535504150670) (lf 128653330300956) (lf 119307817394327)) (node (lf 12550791339) (lf 14564270233) (lf 12550791339) (lf 12550791339)) (node (lf 65424633258023) (lf 7584194667) (lf 65424633258023) (lf 65424633258023))) (node (node (lf 927837190414786694) (lf 1630279) (lf 136904768684216) (lf 927837190414786694)) (node (lf 3959644179) (lf 132505178579089) (lf 126455514972206) (lf 3959644179)) (node (lf 1941681) (lf 1859683) (lf 1941681) (lf 1941681)) (node (lf 66524816023577) (lf 1974385) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 11208351879) (lf 138001260044443) (lf 138005152948451) (lf 11208351879)) (node (lf 12013707411) (lf 8560262142083443769480) (lf 3342661) (lf 12013707411)) (node (lf 35736342732817) (lf 14832803989) (lf 128655746220096) (lf 35736342732817)) (node (lf 62125695688745) (lf 1908841) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 11476787339) (lf 12953559197) (lf 8121131123) (lf 11476787339)) (node (lf 100615582834823) (lf 14027432077) (lf 1245208) (lf 100615582834823)) (node (lf 1368103) (lf 118761350283414) (lf 133057014022256) (lf 1368103)) (node (lf 1466419) (lf 495454789460115498) (lf 1466419) (lf 1466419))) (node (node (lf 1171471) (lf 106115557171361) (lf 66528440164409) (lf 1171471)) (node (lf 119309428007061) (lf 1712209) (lf 1490998) (lf 119309428007061)) (node (lf 15772115115) (lf 1117012018828214424) (lf 15772115115) (lf 15772115115)) (node (lf 100617327796375) (lf 16175177933) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 88520417992841) (lf 13490512007) (lf 138004951548090) (lf 88520417992841)) (node (lf 102265051635858) (lf 1080978823360118928) (lf 105565330604086) (lf 102265051635858)) (node (lf 1062952877965000844) (lf 133606435250403) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 136901614297241) (lf 508967238281003056) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 13356032135) (lf 1126003273486385306) (lf 134706483716275) (lf 13356032135)) (node (lf 14161207443) (lf 129206509478091) (lf 83572547584016) (lf 14161207443)) (node (lf 2214797329) (lf 14564352199) (lf 126457662455886) (lf 2214797329)) (node (lf 62126769446953) (lf 136905372803303) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 13624500363) (lf 4362592303) (lf 16645005554) (lf 13624500363)) (node (lf 12282159239) (lf 1695823) (lf 126454038577176) (lf 12282159239)) (node (lf 127005338427527) (lf 8120901717) (lf 127005338427527) (lf 127005338427527)) (node (lf 102816619585683) (lf 138004481728683) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 96216999387271) (lf 106115490054304) (lf 545000433077911608) (lf 96216999387271)) (node (lf 6789122479188201341064) (lf 62127843434513) (lf 1884262) (lf 6789122479188201341064)) (node (lf 129204361715851) (lf 14832795852) (lf 129204361715851) (lf 129204361715851)) (node (lf 101167352037526) (lf 7584211023) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 97317584773257) (lf 15503777927) (lf 884796) (lf 97317584773257)) (node (lf 88521223397525) (lf 16309199059) (lf 131953610063926) (lf 88521223397525)) (node (lf 4058562945784431820814) (lf 1892455) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 136351858475160) (lf 132507057660081) (lf 136351858475160) (lf 136351858475160))))) (node (node (node (node (lf 1204363) (lf 279256166205636634) (lf 132506990543024) (lf 1204363)) (node (lf 7674638247921714299016) (lf 13490512009) (lf 2056415) (lf 7674638247921714299016)) (node (lf 8117414157133615939732) (lf 14832804051) (lf 126456320278586) (lf 8117414157133615939732)) (node (lf 96218744414351) (lf 128108608413863) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 109961364447366) (lf 4094124085) (lf 133605898215603) (lf 109961364447366)) (node (lf 86321931657363) (lf 128656686538890) (lf 113259361976336) (lf 86321931657363)) (node (lf 106113677893777) (lf 14967005383) (lf 128658296356966) (lf 106113677893777)) (node (lf 106114751783057) (lf 131957033582792) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 10537246859) (lf 35738356260897) (lf 8121147447) (lf 10537246859)) (node (lf 119307280507029) (lf 122609573945487) (lf 100066027552796) (lf 119307280507029)) (node (lf 126456052375686) (lf 16711885013) (lf 126456052375686) (lf 126456052375686)) (node (lf 133053122240658) (lf 1126029664986939562) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 783705509597364358) (lf 1745097) (lf 136905574121688) (lf 783705509597364358)) (node (lf 7969822190145161560200) (lf 132505178595529) (lf 100067235512366) (lf 7969822190145161560200)) (node (lf 1941675) (lf 720928) (lf 1941675) (lf 1941675)) (node (lf 66524279136281) (lf 7449927759) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 11208302727) (lf 138001394393267) (lf 531488535422451794) (lf 11208302727)) (node (lf 5570453523) (lf 15638143177) (lf 3326245) (lf 5570453523)) (node (lf 1318945) (lf 16443449557) (lf 136351925076026) (lf 1318945)) (node (lf 96218677297294) (lf 1044962122311188646) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11476770955) (lf 12953559227) (lf 1099011914909499570) (lf 11476770955)) (node (lf 116558702747794) (lf 13758980237) (lf 133050571571216) (lf 116558702747794)) (node (lf 105563922071696) (lf 122060287918278) (lf 131957099724906) (lf 105563922071696)) (node (lf 16174817457) (lf 495455339820105802) (lf 16174817457) (lf 16174817457))) (node (node (lf 13758505101) (lf 292768064398032928) (lf 2039929) (lf 13758505101)) (node (lf 119307280507017) (lf 999913480378728590) (lf 131951865233436) (lf 119307280507017)) (node (lf 11745452171) (lf 16711884953) (lf 11745452171) (lf 11745452171)) (node (lf 101717107957927) (lf 132507057873101) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 927837190347636870) (lf 13893181639) (lf 16846315755) (lf 927837190347636870)) (node (lf 102814874558611) (lf 132505178546321) (lf 128654538260526) (lf 102814874558611)) (node (lf 1548429) (lf 63229100089443) (lf 1548429) (lf 1548429)) (node (lf 66524279021593) (lf 62129856946257) (lf 66524279021593) (lf 66524279021593)))) (node (node (node (lf 13355835527) (lf 846779546229620890) (lf 138005152948435) (lf 13355835527)) (node (lf 14161191059) (lf 1663051) (lf 3162467) (lf 14161191059)) (node (lf 2214830097) (lf 16443416725) (lf 131954281152576) (lf 2214830097)) (node (lf 35737416622097) (lf 66528037642343) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13624270987) (lf 105565801365660) (lf 8121131093) (lf 13624270987)) (node (lf 10268893319) (lf 15906611405) (lf 102264782405656) (lf 10268893319)) (node (lf 56628540203047) (lf 122060287819926) (lf 136355548954736) (lf 56628540203047)) (node (lf 63225878470707) (lf 130307900334283) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 43433863553039) (lf 106115288670369) (lf 545000433883349080) (lf 43433863553039)) (node (lf 101715631349897) (lf 5436465229) (lf 1523770) (lf 101715631349897)) (node (lf 15771984011) (lf 671818) (lf 15771984011) (lf 15771984011)) (node (lf 101167352135846) (lf 131957302051020) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 114908697059465) (lf 15503843527) (lf 950380) (lf 114908697059465)) (node (lf 102265051635850) (lf 1080978823360086160) (lf 113261912113206) (lf 102265051635850)) (node (lf 1433647) (lf 15705358563) (lf 1433647) (lf 1433647)) (node (lf 136902151184537) (lf 508967238280806448) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 7305658333200028598407) (lf 1126002723126591642) (lf 134706483585203) (lf 7305658333200028598407)) (node (lf 12013756563) (lf 113813212455051) (lf 1179664) (lf 12013756563)) (node (lf 4362346521) (lf 14564352151) (lf 128656685744206) (lf 4362346521)) (node (lf 62126769446929) (lf 132506789404873) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 7453250302387237781643) (lf 4228341815) (lf 16443654356) (lf 7453250302387237781643)) (node (lf 819738705199775878) (lf 495439944778072134) (lf 131951596797976) (lf 819738705199775878)) (node (lf 127005875298439) (lf 5973385241) (lf 127005875298439) (lf 127005875298439)) (node (lf 133603213631667) (lf 138004481532075) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 113809185431687) (lf 106115489988768) (lf 136905641238745) (lf 113809185431687)) (node (lf 7969714099905612644488) (lf 5436448785) (lf 1917034) (lf 7969714099905612644488)) (node (lf 129205167022219) (lf 14832795804) (lf 129205167022219) (lf 129205167022219)) (node (lf 100617260679318) (lf 7584210991) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 114909770817673) (lf 1035941177416278150) (lf 974959) (lf 114909770817673)) (node (lf 121506840682651) (lf 14295916691) (lf 133053121708086) (lf 121506840682651)) (node (lf 4058562945234340462606) (lf 4353927054535982596134) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 136352328261784) (lf 132506789224625) (lf 136352328261784) (lf 136352328261784))))) (node (node (node (node (lf 9799024774) (lf 279256166205571098) (lf 132506722107568) (lf 9799024774)) (node (lf 7674638256168252850316) (lf 14564335817) (lf 2048222) (lf 7674638256168252850316)) (node (lf 8117414157133615939724) (lf 16443416787) (lf 128655343566906) (lf 8117414157133615939724)) (node (lf 96768768688294) (lf 127008828350631) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 109961364504713) (lf 4094124061) (lf 1126034063570518226) (lf 109961364504713)) (node (lf 117108525703317) (lf 14027432139) (lf 126453501706256) (lf 117108525703317)) (node (lf 106113677861009) (lf 14967005335) (lf 131956831289446) (lf 106113677861009)) (node (lf 132504104607919) (lf 136355080093896) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 112710479093899) (lf 292768064666533936) (lf 7986896999) (lf 112710479093899)) (node (lf 88520954929289) (lf 122609439694991) (lf 113260167282716) (lf 88520954929289)) (node (lf 1400875) (lf 14564368537) (lf 1400875) (lf 1400875)) (node (lf 133053390676114) (lf 1126029114627145898) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 927820697673220230) (lf 1745101) (lf 136905574121656) (lf 927820697673220230)) (node (lf 1269787) (lf 114912858284177) (lf 102266258800686) (lf 1269787)) (node (lf 1548465) (lf 655392) (lf 1548465) (lf 1548465)) (node (lf 35737953542169) (lf 7449927727) (lf 35737953542169) (lf 35737953542169)))) (node (node (node (lf 13355786375) (lf 102816351084699) (lf 531488535422451762) (lf 13355786375)) (node (lf 10134659219) (lf 14564270217) (lf 3162419) (lf 10134659219)) (node (lf 35736342732825) (lf 14564368533) (lf 113262583201856) (lf 35736342732825)) (node (lf 1450033) (lf 127558852591782) (lf 1450033) (lf 1450033))) (node (node (lf 13624254603) (lf 106115557187741) (lf 1126033512673722546) (lf 13624254603)) (node (lf 100615582834835) (lf 14832771277) (lf 136349106503696) (lf 100615582834835)) (node (lf 105563922038928) (lf 999917878626533526) (lf 133056611369066) (lf 105563922038928)) (node (lf 16174686353) (lf 495455339820105770) (lf 16174686353) (lf 16174686353))) (node (node (lf 13758603405) (lf 292766964886405152) (lf 66528440393833) (lf 13758603405)) (node (lf 119309428007063) (lf 999913480378695822) (lf 136349911810076) (lf 119309428007063)) (node (lf 15772016811) (lf 136903762026649) (lf 15772016811) (lf 15772016811)) (node (lf 101717107957911) (lf 16175177963) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 88520417992845) (lf 127007486189767) (lf 16846315707) (lf 88520417992845)) (node (lf 102814874558603) (lf 1080978823360118984) (lf 131953073193006) (lf 102814874558603)) (node (lf 1941693) (lf 194620672491619) (lf 1941693) (lf 1941693)) (node (lf 106115288719513) (lf 62129856716849) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 11208417415) (lf 1126003273486450858) (lf 138005152948403) (lf 11208417415)) (node (lf 10403111059) (lf 7181279307) (lf 3342691) (lf 10403111059)) (node (lf 4362346525) (lf 9003002018649834406036) (lf 133053792796736) (lf 4362346525)) (node (lf 62126769446959) (lf 66528037642313) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11476885643) (lf 4362592315) (lf 8121131061) (lf 11476885643)) (node (lf 12282175639) (lf 14832738445) (lf 105563317338136) (lf 12282175639)) (node (lf 100617059360903) (lf 122059885166742) (lf 136355683172466) (lf 100617059360903)) (node (lf 11289668611578937106450) (lf 130307900334251) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 96216999387275) (lf 869298094524989600) (lf 545000433883349048) (lf 96216999387275)) (node (lf 119309428072601) (lf 7583965263) (lf 1572928) (lf 119309428072601)) (node (lf 102816082649227) (lf 671770) (lf 102816082649227) (lf 102816082649227)) (node (lf 101167352135830) (lf 7584211051) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 114909770817679) (lf 13893165191) (lf 7785513020) (lf 114909770817679)) (node (lf 102264984453258) (lf 1080978823225868432) (lf 126456051843126) (lf 102264984453258)) (node (lf 4058562945784431853606) (lf 16242229475) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 105565532897432) (lf 508967238012370992) (lf 105565532897432) (lf 105565532897432)))) (node (node (node (lf 84122371432583) (lf 1548349) (lf 138005018599635) (lf 84122371432583)) (node (lf 14161240211) (lf 129206509461643) (lf 95667175669776) (lf 14161240211)) (node (lf 4362346513) (lf 14967054535) (lf 131955220676686) (lf 4362346513)) (node (lf 12953460911) (lf 136904835915977) (lf 12953460911) (lf 12953460911))) (node (node (lf 86321394720907) (lf 4228341807) (lf 16645005524) (lf 86321394720907)) (node (lf 1253401) (lf 495439944778072078) (lf 133051108442136) (lf 1253401)) (node (lf 100067236438150) (lf 8120901705) (lf 100067236438150) (lf 100067236438150)) (node (lf 133602945163411) (lf 1126029664987136202) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 113811198713999) (lf 106115221553312) (lf 136905641238713) (lf 113811198713999)) (node (lf 7969822190145161576596) (lf 7583965201) (lf 1966192) (lf 7969822190145161576596)) (node (lf 1450155) (lf 14832730268) (lf 1450155) (lf 1450155)) (node (lf 1515577) (lf 7449960551) (lf 1515577) (lf 1515577))) (node (node (lf 114910844559497) (lf 14027399367) (lf 974911) (lf 114910844559497)) (node (lf 121508719763613) (lf 16309182611) (lf 136351656640566) (lf 121508719763613)) (node (lf 97318524510375) (lf 4353927053985891008550) (lf 97318524510375) (lf 97318524510375)) (node (lf 1531963) (lf 132506990739664) (lf 1531963) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e60cc819d09d1 0x14e424f81970945 0xb5c1ed82bc893f 0xf641ed851a8a73) (w 0x14f614382688a77 0x14fe168827f0599 0x13ae29383dd09d5 0x13ac1ec83e709dd)) (q (w 0x15060ca824c89d7 0x12f22a1c3430975 0xb3225ec5350686 0x151e02f854585c6) (w 0xe222a1c5430a55 0xd2c134454986e6 0x8ec11c84e48a97 0x149c16f84a689cb))) (q (q (w 0x153e1ec84828a9b 0x4cc1be45518886 0x155600882ce8aa7 0xb3c2abc2a70a79) (w 0xb8c17382688ab3 0x156e15c826885cf 0x1576059813703b5 0x157e16f811b06d1)) (q (w 0xcd22b0c23f09d1 0xf7c2934563816a 0x1564168456587ae 0x110c22284f68ab3) (w 0x13fc225852a8acf 0x5240bc45678ace 0x8ec11b84e68ad3 0x15ae0e0800689cf)))) (q (q (q (w 0x122c247c499091d 0xe9a0dcc1310372 0xb22245c283070a 0x89423b456d853a) (w 0xac42004225886e 0xe641f9456f880e 0xa1c19a41938326 0x12142b6457184fe)) (q (w 0x15ce1ca845a8adb 0x9fc13e82e104d1 0x15de11182488aeb 0x92a2bcc34d08d5) (w 0x8f426a457b846e 0x3b40778006847b 0x15fe0b3825e8afb 0x9d4164458184b6))) (q (q (w 0x152e1a3854a8b07 0x3ca2c2c139030d 0x812079c0f5000a 0x111427a40f58366) (w 0x8dc26b45878a46 0x162e0a681888b13 0x7722c6c19f04b9 0xd34234458f8272)) (q (w 0x124624882608b23 0x134c2c9c44509c5 0x137c1ed84d88b2b 0x4c4244848c8b2f) (w 0x55c030818c8263 0x1236018818c8913 0x85c04e81cd000e 0x134a2ccc14b0436))))) (q (q (q (q (w 0x57c10b459b8472 0x85a2cec22d04b2 0x13a22cfc219006e 0x5641e244e98482) (w 0x111428c45a188e2 0x69c12c451989e6 0x16960d6825c8b47 0x169e268823f09a9)) (q (w 0x16a626f83d709b9 0x13622d5c1390319 0x13722d6c4db07ca 0x1a2d7c4d907c2) (w 0x132a244c4d50912 0x8ec26845b18456 0x123410d45b389ae 0x1372246c48502ae))) (q (q (w 0x6222dac4e106da 0x16e603085b782ae 0xf0a2b7c1a30add 0x16ee14d814f07a2) (w 0xd1c2dec2fd0661 0x100414483a68b7f 0xf6429645c1880a 0x105c0e345c387be)) (q (w 0x2bc0dd81d68b8b 0xa1c14684068b8f 0xa1c15382f68b93 0x13ba2e5c2cf05a2) (w 0x13b22e6c52d07c6 0x13b62e683dd07ae 0x173601c83c506f1 0x173e172839d0525)))) (q (q (q (w 0x17460b0816f0789 0x174e132826705ed 0x9222eac279059d 0x52410345d78456) (w 0x6d410245d9844e 0x17761e583ae8bb7 0x115a2efc22708f5 0x10cc27145e18726)) (q (w 0x179611384788bc7 0x11ea2f3c15f04b1 0x6416745e98796 0x104621984108bd7) (w 0x9222f6c18f0495 0x87c23c45ef843e 0x17ce17282688be3 0x17d601b8039078d))) (q (q (w 0x17de0198035078d 0xfda2fcc1e30499 0x78c26b45fb85be 0x4d609a817a8bfb) (w 0xcbe2a580b1065d 0x17fe0b081670311 0x12aa300c39308b5 0x65c277c4ef032a)) (q (w 0x127c277460382ea 0x18161e583f489df 0x115a303c27505a1 0xc2c1344457872a) (w 0x182e1d383fe8c13 0x1192306c277066d 0xe541f9460f887a 0x184e1d284648c23)))))) (q (q (q (q (q (w 0x77230ac3cb07e1 0x8cc08046178286 0x7ec12d4619808a 0x18760de81dc8c37) (w 0x87230fc19902f5 0x8b410d4621837a 0x189621884788c47 0xd761ae826706bd)) (q (w 0x158a1afc2df06d1 0xc4421345638a96 0x11bc0de842e8c4f 0x18ae22084828c53) (w 0x18b6144827f071d 0x18be1eb83cb0759 0x96a318c39b080d 0x5ac1ff46338246))) (q (q (w 0xa641d94635880e 0x10041e982688c6f 0xd0c22d46398b92 0x11bc243463b872a) (w 0x21c00480248c7b 0x9d419b463f8116 0xc4166464186c2 0x110c24146438072)) (q (w 0x191e0de84288c8b 0x11d2324c43f084d 0x574310464b8862 0xd0c1b2464d88da) (w 0x19462d384828c9f 0x18ca329c165078d 0x124c1304655845e 0x124e236848684c3)))) (q (q (q (w 0x195e111811d0491 0x15aa32cc2d306cd 0x3a4102465b82ba 0x64198465d844e) (w 0x4741b24019865a 0x19860ef825e8cbf 0x198e00c827d0659 0x50a332c2d707e9)) (q (w 0x199e0ea81d7002e 0xd8a334c29506a9 0xea41c4466b85ae 0x19be1cd84648cdb) (w 0x120a338c0e706ad 0xe94235467389d6 0x19de21f842a8ceb 0xbac2024679837a))) (q (q (w 0x19f60af84048cf7 0xce41b2467f878a 0xefc01d82a08d03 0x9d419646838782) (w 0xffa343c3610d0b 0x9ac16046898736 0x75c00b81d48583 0x1a3601c82a08d17)) (q (w 0x11a2347c3c5043a 0x24c056469183e2 0x160e1b085828d27 0x10fa277c24309dd) (w 0x2c42df46958622 0x9be13785ce8b7f 0x195a2e7c3610c19 0x126424a460d846e))))) (q (q (q (q (w 0x64e1ee8192892b 0x173211fc23f0bb1 0x110c31d4499806e 0x176609e81c28b9b) (w 0x18ee050827b000d 0x101a32bc3df0905 0xa641aa4697874e 0x1a6e15a84048d33)) (q (w 0x26c30b469d84aa 0x58410c469f8006 0x1a8e04f86a1843a 0x15ea100c2010761) (w 0xc14313457b8446 0x10a4183842e8c4f 0x1a9e14c862e8d4b 0x922354c3e10905))) (q (q (w 0x10e433746ab83d6 0x1abe119825c8d5b 0x76a358c36b085d 0x8ac23d46b3827a) (w 0x1ade22284828d6b 0x1ac235cc2f90855 0x18d2358c1b305f2 0x17b420346bb8736)) (q (w 0x2ec00345ed8736 0x9ec19b46bd8172 0x1b0622484828d7f 0x1b0e23d83c90809) (w 0x10cc362c22b08f1 0x1b261ed84828d8f 0x1a365c013000d 0x77c12646cd806a)))) (q (q (q (w 0xf8414c82bc8d9f 0x1b46116825c857b 0x111c24146d3835a 0x1a7e050869e8dab) (w 0xefa36bc015066d 0x19a61b982f90cd2 0xcb236cc3250cd9 0x1b6e1aa826b05f2)) (q (w 0xcd4196809b0601 0x9c41ce83888dbb 0x1b7e0868366873b 0xd5a370c36b081d) (w 0x6c412e46e385f2 0x1b9e13883888dcb 0x1ba620282890801 0xefc34182a70cf9))) (q (q (w 0x1bae0d884068cfb 0xcd2376c373077d 0x2ec35f46ef816e 0x1bc634980e08d7f) (w 0x1bce1c882830715 0xdcc37682a90d05 0x1bde13d83348deb 0x57437cc0ef0435)) (q (w 0x2d405880068df7 0x1bfe23884868dfb 0x86a351c0a10d45 0x1b72380c22d02a6) (w 0x752381c26504e2 0xa6415f4705837a 0x1c260d8825e8e0f 0xd9a2f6c6590bd9))))))) (q (q (q (q (q (q (w 0x7c412c470b85ae 0x1c3e0d884048e1b 0xe2c1c4801b027d 0x1c4e0e381dc8e23) (w 0x9a238ac3030aad 0xd1413447178742 0xe7c37347198692 0xd441a782688dcf)) (q (w 0x1c6e0fa825e86a3 0x19bc38ec3110c1d 0xabc29e471f8736 0xe84307453d8616) (w 0x7d4235472184ca 0xcd41c281da8e47 0x1c9e05b846b0e4b 0x2740e2472983e6))) (q (q (w 0x1cb610b872b8436 0x1cbe13282890c1d 0xcca398c1bb03b9 0x11a40ed8307070a) (w 0x1cce0f980b708d6 0x75a39ac2d70c29 0x88c2f64737863a 0x1ace05986b28e73)) (q (w 0x20239dc1bd0431 0x8b412c473d8092 0x1d060de86668e7f 0xcd23a1c2750711) (w 0xb422aac2770aaa 0x164003474580b2 0x50a3a4c05d0e8f 0x6bc202474b8736)))) (q (q (q (w 0x4541b3474d879e 0x1b34167474f85be 0x1d4613a85830aaa 0xcd23a9c0990431) (w 0x1a1413a87510136 0x99413686dc8ea3 0x1d5e01982cc8eab 0x11e23acc0b90c81)) (q (w 0x66c098475b8866 0xd8c1f684748337 0x4c09f43ed8866 0x1d7e0f8825a8ebb) (w 0x18223b0c1f50b01 0xa7c16647638552 0x1d9e05c83308ecb 0x10e4213476985fe))) (q (q (w 0xa6c2a2476b85f6 0x160c15583fe8a8b 0xb223b6c2e10736 0xb842f9476f8536) (w 0xb941d086348be7 0x9e41c742e584d2 0xc0c1804771827a 0xcd404d86848ee7)) (q (w 0x1902342c27506c2 0x11a23bac09f012e 0xa34336477783a2 0x15ac10c47798712) (w 0x9a415a83fe8ef7 0x1dfe00b80bc8efb 0xd9a3c0c39b0711 0xc3421e478385be))))) (q (q (q (q (w 0xea23c3c4670f0b 0x7b422d4789851a 0xd9a0f6c47f0732 0x19b21ccc2df0236) (w 0x26c003478b86e6 0x9dc19a478d802e 0x13e41f084f48f1f 0x1e4e0a381788f23)) (q (w 0xf1a3cac037000d 0xb8c151479786e6 0xc0c2ac479985a2 0x1e6e2e78277066a) (w 0x18123cec34306bd 0x65c125460587ae 0x1e8602f81888f3f 0x4fa2a3c29b0a8d))) (q (q (w 0x10120c1c0130306 0x1e9612e87a382de 0x1e9e1868303084d 0x6223d4c05b0315) (w 0x56410d47ab8352 0x1ebe0ca857a8f5b 0x6221fdc3fb0311 0x18416847b18346)) (q (w 0x1ed60a2818c8f67 0x6323dbc361090d 0x57c0c647b98036 0x6a40c547bb8316) (w 0x1efe15382a28f7b 0xf1c1e082ab0541 0x1abe0d586ae8f83 0x42a3e1c1c10431)))) (q (q (q (w 0x18fa3e2c1070122 0x85a31fc08b0522 0x10123e3c21b013a 0xad430547c982ce) (w 0x40c0b681048f97 0x1f3e14c83588f9b 0xeba08ac1150981 0x17416747d18292)) (q (w 0x4cc0bd47d384ee 0x1c7638e84648fab 0xcd23ebc3a50c1d 0x17023ecc32d0f1a) (w 0xa9c17847db8346 0x1f7e0f082488fbb 0x1a3f0c7730669 0x70c21747e38132))) (q (q (w 0x1efe3df82ce8fcb 0x1c5616787150669 0xcc43f3c28104f9 0x6742bd47e9866e) (w 0x1fb61cd81448fd7 0x10023f7c13903b5 0x4fc1c847f182ca 0x173c18183348fe7)) (q (w 0x9d41c847f584ee 0x1fe613882688fef 0xcda3fdc2750fe5 0xe4c1f947fd8fc2) (w 0xabc17b47ff88d6 0x181c38a86409003 0x6b439f471584ea 0xa3414183349007)))))) (q (q (q (q (q (w 0x201e0a48202900b 0xcdc19880150fcd 0x4c00a83908fcf 0x5f6099817c9013) (w 0xcc2405c0a10661 0xe6c1c5480d86a6 0xa8e1dc82a2901f 0x103a1dcc3850285)) (q (w 0xaac1e3436d86da 0x15424e48118782 0xb6c1fb481389b2 0x139427484f2902b) (w 0x13a612084d289cb 0x1a3240bc3cf0781 0x5bc243821b06c2 0x54c40883c70782))) (q (q (w 0x10a421380a10386 0xf040b7821a8d1b 0x206e0b081869033 0x179211ec23d09a5) (w 0x202c0e2481d8866 0x86c10a848508de 0x1c34280669017 0x61c00981450062)) (q (w 0x202e0a5880b0312 0x6240c380310d95 0x49c06b880a8d97 0x7bc116825d0192) (w 0x13a627484d09017 0x7bc11e880b03de 0x11bc0e2480b833e 0x13a240fc21b042a)))) (q (q (q (w 0x1b2a405c1ef1016 0x52c410c21b0f8e 0x166e2cd84d69047 0x86a127c113049d) (w 0x115c26d48258296 0x1812413c47f1012 0x122426c82db85b6 0x137c0e6818d104e)) (q (w 0x6840d18215093a 0x13740c781df02be 0x1384219847106f2 0x20a626a882508de) (w 0x20a40dd815f0429 0x8ac2f4482989aa 0x4dc413818c9057 0x20ac26080ef000e))) (q (q (w 0x13741bc84e10866 0x209a416c47108de 0x138423f84330dc2 0x4dc0d981bd031a) (w 0x138c0ef8599042e 0x3b441584c0904f 0x20b6238882d09ba 0x68c41484df104e)) (q (w 0x13540ef815f02ce 0x20b410a482789c6 0x1302414c14b1046 0x20a410f8231049e) (w 0x1f9a127c19d09c6 0x208c10a8485013e 0xdf23f3c14b0312 0x11c41bec46f0b6a))))) (q (q (q (q (w 0x19e2414c48108fe 0xf04347837704ce 0x87404f85e909ba 0x1f9c10f816f1052) (w 0x127402f8057000e 0x6242718395049e 0x4e426d81370266 0x11da127c14b030e)) (q (w 0x138426085e30456 0x85423786cb01da 0x17041e4816f1046 0x7440e6824f09be) (w 0x77c41381870272 0x162426b84d50296 0x202c2cd81f30b66 0x19e623f8456849f))) (q (q (w 0x10fa347c1a30d95 0x1f3a3f3c4290d4a 0x39c1ac480b81d2 0x20a60e681f8904f) (w 0x1c1a416c2d906cd 0x1402383c48105b2 0x10cc33c45618ac2 0x52c2ff821a8cf3)) (q (w 0xb6416f851e905f 0x20ce1e785c09063 0x12c626783430961 0xe9a273c4e70ac1) (w 0x173428443a7900a 0x158625a850d0a0a 0x157a2e6c2f50ab5 0x125c1b8455f8686)))) (q (q (q (w 0xbfc3f448058262 0x20de09b81dc906b 0x203241cc4710f81 0x203613182670602) (w 0x11623e1c46f0f85 0x11bc3fe483b88fe 0x85404c881e8ffb 0x20e60ac8838907b)) (q (w 0x20ea35cc4310d71 0x138c27083430bc6 0x8b412e859a907f 0xf2c23b48418b36) (w 0x210e1e584dc88ef 0x166c274819f1081 0x211602b80069083 0x52c0c4884780b6))) (q (q (w 0x11bc1bc838a9093 0xfe4177484b88e2 0x62a1fcc2b10512 0x1f8c426c011002e) (w 0x21460ed81d5109f 0xf141e1846d06ed 0x2156238882290a7 0x10aa42bc16f02d6)) (q (w 0x59c365809f0c4a 0x6f410b821d043e 0x11a414683a490b3 0x99433a485b88ce) (w 0x19d642d843d061a 0xbce179826305e9 0x123217ac26705e1 0x5ac0c3485d8272)))))))) (q (q (q (q (q (q (q (w 0x106c1bb485f82ca 0x218e01080dc90c3 0x61a432c39b0801 0x16d420748678706) (w 0x21ae32b84dc90d3 0x9a2436c81302f1 0x1654241486f85da 0x21ce1cd84da90e3)) (q (w 0xc0436e800304f9 0x1e26231878890eb 0x165c1ec864109b5 0x194c376487789be) (w 0x5bc08484c08ca7 0x21e61e485df02e2 0xa84133863b0c91 0xdcc13a803b08da))) (q (q (w 0x9ec17f80068c77 0xec31d842f10f7 0x1c4231dc37308da 0x21e426a8857037a) (w 0x189c1e088170752 0x11b440882690d4a 0xbec213831506e6 0x9c413482a10072)) (q (w 0xdcc236863b1022 0x594376463b84ea 0x11b431d86528ddb 0x11b4376463b86e6) (w 0x136413585388ca7 0xa9c155868909be 0x9a44088653052a 0x11b431d843904ea)))) (q (q (q (w 0x109a14ac27106e6 0xdcc236829510f6 0x109c1928486852b 0x11aa29cc37308da) (w 0xa041cf86f3039a 0x204429c843904d2 0x11b431d829502aa 0x215c388453986e6)) (q (w 0xf044088269073e 0x11b421c81c30cb6 0xa54002800106e6 0x14e434685390c76) (w 0x1fe229cc37308da 0x11b429c86a51022 0xa5614a815506e6 0x19a229cc5d9000d))) (q (q (w 0x1fca2ecc46d02ca 0xe4429c8003037e 0x14e42ec842e8a73 0x11b40aa814f02a6) (w 0x70a2ecc29506e6 0x187a31dc13910ae 0xa7c042849d1026 0x4cc29c85a70bee)) (q (w 0x17641e382950722 0x13441ee846d06e6 0x12740cc83f28c3f 0x6f43f98809010a) (w 0x18ec26883dd0c3e 0xa24148843f0852 0xe441c983a904ca 0x137c1e482950a92))))) (q (q (q (q (w 0x17641e0817102d6 0x1a3230fc46d06e6 0x15241cf82690872 0x11b42ec8811052a) (w 0xe443c465386e6 0x194c0de84d50a72 0x1a94213863b0612 0xe7c13484390c4e)) (q (w 0xa541c885490c3e 0x17641e388110782 0x176440b837308da 0x205a29cc46d06e6) (w 0x187e23683730bb2 0x18ee13284390f15 0x18ec324839f04d1 0xa542a480a1084e))) (q (q (w 0xdcc23685d91022 0x10fa29cc61f0a72 0x10a43528269073e 0x15242ec88110a72) (w 0xa562368373052a 0x4dc00385f70311 0x152601c80f68a73 0x1cfa2ecc4310be1)) (q (w 0x7c40ea461f83e2 0x194e0ff823c8c77 0x11aa32dc16f0b81 0xd0c259466983e2) (w 0x107405081c68d13 0x212376c1d70d1b 0x2e4003478b8522 0xcb414186628fe7)))) (q (q (q (w 0x6942fd849c8ff3 0x168c12c84df031e 0x17ee1c984310be2 0x17ea40bc033030d) (w 0x138c348866903e2 0x17ee25983390686 0x76c0ea8099038d 0x194c2fd858890f3)) (q (w 0x17ee0ff85a70902 0x93c43dc19f04bd 0x67c0a7853890fb 0xc04405842509ba) (w 0x12141b080a109b2 0xcd419981d703b6 0xce41278265050a 0x21f406381230982))) (q (q (w 0x8f411b84d70b4e 0x8a29cc5fb03fe 0x31c29c81db026e 0x169c43e8127049e) (w 0x8f42fd823709ae 0xd8413e453983fe 0x99418483330662 0x38409c81370d26)) (q (w 0x2dc19c81db03ae 0x93c43e81230a72 0x8dc26b823d0bf6 0x127229cc1ff0b4e) (w 0x17ee08681270f06 0x96a405c0b703b5 0x62a43ec1ef0466 0x112c4394817902e)))))) (q (q (q (q (q (w 0x1382439c4d30b2a 0x220626d887f852a 0xfd2441c4430882 0xa0c23543f5833a) (w 0x8bc12d4885865a 0x8a444c1f5110f 0x47c24e488b850a 0x223e15883c4911b)) (q (w 0x1c022b4c3e30ad1 0xd84303470188e2 0x223644684d68c0f 0x1bea444c1231111) (w 0xd843e946fb88e2 0x1fd61b087f48fa7 0x20da448c14f0f61 0xd842aa48378176))) (q (q (w 0x1d561b087548aab 0x20523fec4850ff9 0xd24442481587b6 0x1c561b08714910b) (w 0x1bd2399c3450e65 0x8ec0bc46f588da 0x225611b84829127 0x1ce230ac3d70c29)) (q (w 0x40354237846e 0xd243aa406980d2 0x1ce61f187d080d7 0x18da39ac3e10e69) (w 0x474355463787c2 0x1e6e1b0879a8d57 0x1b5a32bc4470cad 0xe140a246d78022)))) (q (q (q (w 0xb4c3d247d18036 0x225e29c83648f4b 0x225a44cc165030d 0x16243d28897821a) (w 0x226e15382a08f4b 0x5942ff870d0b81 0x22760c581390312 0x71e0e380030285)) (q (w 0x19c12e80770809 0x61c40b816102ca 0xb0c1c8489f8272 0x5940df840506f2) (w 0x4e40c381dd029e 0xcdc18187d89143 0x101c44c82c30be6 0x1c45085c1074e))) (q (q (w 0xcd2450c06106c2 0x225c12e48a384fa 0x227c2c485c102de 0x7fc2d3889d1142) (w 0x100244ec6530b12 0x18060c381650c02 0x14e423f889d026e 0x194c2d381df09c6)) (q (w 0x744300489d83fe 0x14e423f81df113a 0x138c0ff85a70ca6 0x5842c287da8c03) (w 0x4e42e0458582de 0x227e00881da913b 0x962428c81710a1 0x162432986010b0a))))) (q (q (q (q (w 0xda22c2c1ff0b4e 0x97c08687a50a72 0x1624329858503e2 0x4e4312885a8b0b) (w 0x7fc2d388510c03 0x7c412c821f0b0a 0x216a3d2c5890ca6 0x27c21748a18272)) (q (w 0x229e0ff85a6914b 0x1b2a454c8a103b5 0xeec1bc48ab806e 0xe2c37983a8915b) (w 0xdac2ee84dc8de7 0x51c26f86f3029e 0x1e942c28481030e 0x138c2b984da915f))) (q (q (w 0x161429c847f09be 0x21440ef85398f4a 0x14e22b9c653115e 0x198432985730272) (w 0x7fc2d388970b12 0x15ce1cd84668a73 0x1a2c2c137000d 0x1986031865380c2)) (q (w 0x162429c819f114d 0x1626237883e8a73 0x94c0f884b31046 0x13540d381df049e) (w 0x52c3e347a58a72 0x214629c84d5107f 0x214400381571041 0x214629c84d5034e)))) (q (q (q (w 0x1c1e26c87070939 0x13542dc889780ae 0x61a453c0530a72 0x1fb60a581fb0fda) (w 0x162629c858909a9 0xe2445382c300cd 0x101c0a2818900ee 0xde40a587ed030e)) (q (w 0x1374127885108de 0x14e426a825310aa 0x1a3c40f47ed834e 0x94c3f680030296) (w 0x3c23f6c53909aa 0x1e943f64851812e 0x1cfc29c84d50da6 0x1e960d3853909aa))) (q (q (w 0x168a3f6c14f030d 0x8b42d148af843e 0x22ce14880249163 0x207a45ac2e90251) (w 0x6b430f48b78062 0x187e3d285a709d2 0x20ea45cc321090d 0x9642f1834303be)) (q (w 0x6b427084b309c6 0x2dc0eb48bb8c3e 0x22fe3ad84e0917b 0x23063d286d30b4d) (w 0x19c2461c46f042d 0x6f4215821905f2 0x169c41d84311176 0x138c1a187a509d2))))))) (q (q (q (q (q (q (w 0x12cc2c484b30c3e 0x187c0ef824f04a6 0x1e942d3873f1182 0xf2c1f94253835a) (w 0x1e9600180f08c3f 0x1cfa41dc1390de5 0xc1c21e48bb833e 0x231621985329183)) (q (w 0x103a1b6c47f06d9 0x1b7a463c43308fe 0x1304092849d05be 0x94c26f823d1082) (w 0xe407848c98b36 0x1f5a465c7c70436 0x43438547d78622 0x94c26f823d1082))) (q (q (w 0x52c3d048cd8b36 0x166c12c824f0252 0x1364274823d1082 0x87c46480f9119a) (w 0x6942fd81288f43 0x8f442084e90f42 0x3e42cd825309be 0x8b42cd47a19192)) (q (w 0x67c4104841847a 0x11c40ac88411193 0x8f427483cb09ba 0x8f62cd825309be) (w 0x8f611e87a108f5 0x95a3d0c5e909bd 0x96a12bc1ab045a 0x43408b84d7045a)))) (q (q (q (w 0x13542fd82569083 0x135a12bc24f0a72 0x1d3c24e82571056 0x4e41bb83c084af) (w 0xefa3a7c5b310ae 0x1c040b580390932 0x11c43a784710e7e 0x13540ae823d037a)) (q (w 0x12cc26e824f0a72 0x16cc2fd80e28933 0x12640038137001a 0x93c2e3833903a6) (w 0x14e426a823d0966 0x95c127823d1016 0x93c11e88bd0966 0x21041b242578966))) (q (q (w 0x93c29c84d504ae 0x45c1b242578966 0x22f224cc25309ae 0x1a4a2fdc23d049e) (w 0x38c06f802304ca 0x61c42481d3025a 0x126419c85fb0346 0x8f4000800502ae)) (q (w 0x3e4127853909aa 0x1a07cc2530b66 0x3e424cc5c70aba 0x95c26f82530b66) (w 0x93c29c84d5047a 0x1c2c26f40f98966 0x157638584d884af 0x1400085390912))))) (q (q (q (q (w 0x1bec23b84dc8913 0x138433a82310bc6 0x4e405b81d7037a 0x135412784df0912) (w 0x1372244c23d0a72 0x62411886fb114e 0x13540ab84890346 0x229c0c444898a72)) (q (w 0x17ee29c84d502ae 0x1d3e0298061112d 0x19d42da88c709c5 0x68c3a785ab09b6) (w 0x6cc26e84e10bf6 0x86c10a86fb08de 0x3bc1278489043e 0x14e426a8157047a))) (q (q (w 0x19341bb88188913 0x137c2f484dd08e2 0x91402b85ab0f56 0x43443e84d7111a) (w 0x12cc11e81570912 0x130429c84d501de 0x48c43e424581f2 0x12cc11e82450b66)) (q (w 0x86a122c0f90982 0x126411e44898462 0x12cc127853909aa 0x19542d94245848a) (w 0x93c07c84c1048a 0x3e629c84d50966 0x16cc129839909bd 0xe6605d81da848b)))) (q (q (q (w 0x97412281250939 0x6ac24e4499845e 0x91607c85b3048a 0x16cc29c822d09a9) (w 0x19360de88c28bf7 0x1c34327c64f09c5 0x8f426081110bf6 0x126412285b301f2)) (q (w 0x3e429c84d5048a 0x3b410a40f98b66 0x2e40eb4245845e 0x1d3e0af825c8933) (w 0x6f4382801703ad 0x16ac00886cc9017 0xf0442c83770fde 0x56423888570b42))) (q (q (w 0x1662366c53909aa 0x16ac1c7884b002a 0x20522ccc1390296 0x20560d0849d031e) (w 0x13540a58139030e 0x25c10a48198a72 0x210633081bb0e62 0x16641c9881909b2)) (q (w 0x61c0d1816709be 0x13540a581390b56 0x59c42045998a72 0x20660a58187031a) (w 0x11c4420c2db09b9 0x210243ec2171097 0x136424e82110782 0x844425821a8423)))))) (q (q (q (q (q (w 0x206426c849d10fa 0x68c2d942118296 0xc8c1c8484184a6 0x22e423883791097) (w 0x21041d2853909aa 0x76c29c84d50e0a 0x7c412c8469051a 0x14e426a85b3045a)) (q (w 0x206440a84d88e0b 0x1a40ac53909aa 0x206600880970062 0x1c140a58815030d) (w 0x137c29c84d50726 0x205623883c08e0b 0x11fc2f1868908b1 0x7c4271824f03be))) (q (q (w 0x1354116864d09c2 0x77c2c4487d8a72 0xeca2c4c24f0966 0x191c130836b052e) (w 0x10d421b84e10262 0x51c27184810bc6 0x14e426a815309ba 0x116c0f683970862)) (q (w 0x12cc0ef847f08b2 0x1624344825309be 0x21f412781f109c6 0xcdc140860883db) (w 0x87c2f442818662 0xf0442c8376852f 0x61c09c816f08e2 0x14e426a814b02ce)))) (q (q (q (w 0x9f404f8332872f 0x121c01882c5000e 0xdf429c84d5043a 0x1ba43d1839308c6) (w 0x137414b84df0802 0x7340e884db072e 0x61c00981330272 0x52c0b3816f0bfe)) (q (w 0x1354240847f03fa 0x7b42d9824f0a72 0x1c0768050849f 0xa403882b3042a) (w 0x6240b98137039a 0x52c0d18187080a 0x1302028c53909aa 0x73410a882b0afa))) (q (q (w 0x52c12784d7026e 0x11c426e81ed0b66 0x842038c53909aa 0x1c40c3818f0342) (w 0x11c41bc805109be 0x7b42d9814b0c9a 0x14629c84d5049e 0x1c07686b50981)) (q (w 0x4dc0e682150062 0xf240b581870312 0x16cc0a584d700a2 0x14e426a824f03da) (w 0x73410884de80a3 0x63c420816b0342 0xddc0288823042e 0x13540a5864d0b32))))) (q (q (q (q (w 0x93c0f685b30a72 0x1c641b87f280a3 0x7b61ba827b071d 0x227a028c0510479) (w 0xa1c23542118026 0x6f421e424f8512 0x87401885fe86fb 0x1e14237864d072f)) (q (w 0x135411e830d06fa 0x3e400384670a72 0x4dc0c6443580a2 0x10d4405878688b7) (w 0x8f4028853909aa 0x216c12985b2886b 0x11741cc8137027a 0x162621a823d00a2))) (q (q (w 0x1c142ccc1a3030d 0x3e411e843508ba 0x137402987068d6b 0x1b340c485b91092) (w 0x14429c84d50346 0x1444508705847a 0x162400380f908ba 0x10d635a823d086a)) (q (w 0x116a2c4c705000d 0x1442c4845b8422 0x14422d4589847a 0xe5c10b445b847a) (w 0x1ad60b38816872f 0x9941d2813910ba 0x1c16243839706fa 0x136424e818f05b5)))) (q (q (q (w 0x4e43308057102e 0x10f413283a50b56 0x14e426a870508de 0x162422d800709be) (w 0x8f402886cd09ba 0x11a4028843508d6 0xb6e07c8051086a 0xb6c21ac1bb0931)) (q (w 0x8f4028853909aa 0x6ec028849885b7 0x116e29c84d5047a 0x162610e809703ad) (w 0x75c00b8397000d 0x17ec29c84d508b6 0x17ee028823d03aa 0x1372382c0b70965))) (q (q (w 0x1d6c271436d86da 0x6f427082db0e0f 0x8f429c84d50bf6 0x10cc23b45fb843e) (w 0x135423788be88ef 0x138c10f85fb0a72 0x9ac3fe45fb85b6 0x4cc10a837f03a6)) (q (w 0x68c2cc86cb1042 0x14e426a848108fe 0x94c2d985fb047a 0x68c42a85b508b6) (w 0xe5426f82530b66 0x17ec32682db09c6 0xdfe29c84d5047a 0x11c40ea85b50aa5))))))))) (q (q (q (q (q (q (q (q (w 0x144240847f042e 0x135411e85fb0c9a 0x11c41b644818a72 0x8f42fd864d09c2) (w 0x12040d9853909aa 0x11fc434436d86fe 0x8f42fd864d09c2 0x12040d9853909aa)) (q (w 0x5ac1e0455386fe 0x6660cc849c8b6b 0x16d42fd805104b1 0xdec1bb84d70aa6) (w 0x135411e85fb0c9a 0x1b321b6c36d0a72 0x16cc22d823d00a2 0x6cc1b6824310d2))) (q (q (w 0x138423f837f0902 0x135411e85fb0c9a 0x4f41cc436d8a72 0x8f41b684db00a2) (w 0xfac41d80f886ff 0xde41b684db05b6 0x135411e85fb0c9a 0x4e42cc40f98a72)) (q (w 0xe6611e82530b66 0xf1c1bf8039000d 0x3e4238821b08b6 0x14e426a839909be) (w 0x1b841b684db0bf6 0x3e423882170366 0xdb426d839909be 0x17ec32684e108fe)))) (q (q (q (w 0x178c29c84d5047a 0xb6c2fd864d09c2 0x3e611e853909aa 0x14e426a814b0b65) (w 0x4e40ea42db81f2 0x3e402885e686db 0x14607c816105b6 0x11e207cc3610599)) (q (w 0x136a16dc3570d72 0xa5426e435787b2 0x13721ccc4e106ff 0x1e1423543eb8bd2) (w 0x1d6a240c46708b7 0x7dc2344553843e 0x11bc351842a8bcf 0x81e29c82068bf7))) (q (q (w 0x1ae61f383e30a49 0x1c422b4c5390ad1 0xf8c1d846cd8736 0x90427843b18292) (w 0x3a426046e18a72 0x1c4629c848281d3 0x5da102c5390409 0xc3421f4785828e)) (q (w 0x1e8e05a80068f0f 0x8a3fec3e70905 0x5ca03ac28b00ea 0x1452420c0330052) (w 0x147224fc603093e 0x1ce2301c3e907c6 0x69412e48498796 0x85c0e6818690ab))))) (q (q (q (q (w 0x21760de842a90b3 0x217a434c1ab04b9 0x102c43c487d8272 0xe5e0ab8396912f) (w 0x6222eac05d0ba9 0xf5c388489f82b6 0x16de02b85b69143 0x1eea453c0610311)) (q (w 0x4dc0c548b980c6 0x114412448bf80c6 0x63c2bd48c388f2 0x233629c8248918f) (w 0x59443248cf8446 0x177623e85dc91a3 0xbb41a886ad04d1 0x512469c63105d6))) (q (q (w 0x14e42ed48d58026 0x14fc40082cc8bb7 0x20060cb857a8a7f 0x14e40bb81cb0405) (w 0xf2c14c83b082ef 0x5de11181768397 0x10142e482b504d1 0x1e5e236879691af)) (q (w 0x235a46cc0a10385 0x230c24148d78616 0x2376111875a91b7 0x237e0af816b0789) (w 0x101420383d30e2d 0x21be175886e8e2f 0x12404348e18e2e 0x75440b884e91c7)))) (q (q (q (w 0x1b52427c1390fde 0x4cc3c248e58a72 0x15602a88928f0b 0x15962b285c30a49) (w 0x3822e1c1e30491 0x6542fc48e7801a 0x1be60ab86f891d3 0x3bc24448eb890a)) (q (w 0x23be24286a091db 0x23c60b781650435 0xfd2479c1951125 0xfd616f83d70796) (w 0x16a426f829506ad 0x38421c869286af 0xf441e248f588d2 0x23de11584c687a3))) (q (q (w 0x23e62d782950b59 0x23ee28f839b0a35 0x5bc47ec16710c9 0x24060d788e091ff) (w 0x632481c15307a1 0xf5c28f490580c6 0x1594241490787c2 0x242e14880229213)) (q (w 0x20c425282d70955 0x1cfc0af86228957 0xf9c28d4831890a 0x12142cf490d87d2) (w 0x3fc07e82188b3f 0x175c260490f890a 0x244e0d081889223 0x93c3c549158296)))))) (q (q (q (q (q (w 0x1e2e02b8188849f 0x21248bc6030905 0x1ae424149198cb2 0x4d61f381349237) (w 0x134c27188e90939 0x12140b2872a91d3 0x19960cb86648e57 0x15248ec4ab06cd)) (q (w 0xf7428f4055832a 0x1aa426e491f87d2 0xe9432c87169243 0x106410b839102be) (w 0xccc183843d083a 0xa44011800d001e 0x11a42bc848501c2 0x3b407d87a3069a))) (q (q (w 0x434096823101de 0x1ec47083a481f7 0x71447a84390042 0x48424282170f8e) (w 0x93c13e492388d2 0xc351806d0666 0xdc0af816301e2 0xd3409084851246)) (q (w 0x65c3ff424f8af2 0x1ffe301850f0a3e 0x1ec0b983c904ae 0x71407888f50082) (w 0x43424282170f8e 0x148247ac34d0242 0x10bc12b84f50d82 0x3c435183330702)))) (q (q (q (w 0xe6c47a820f006e 0x4840868485049e 0x13443018579069a 0x244056420f89ca) (w 0x93e132802101c2 0x24604883150159 0x147428f83cb0ffd 0x1f420286a384ae)) (q (w 0x83c0b3816f01c2 0x11a404884d1021a 0x1a8a107c121069a 0x13440e284391202) (w 0x59c48c46a388d2 0x10401886a30b3e 0x83c05880c701e2 0x31e1a68121021a))) (q (q (w 0x83e28786c5098d 0x232c0e2841b078d 0x1a8e24282170f8e 0x10141d283810665) (w 0x93c070807d00f6 0x3c404f80b10242 0x17440b780390782 0x24424281530d46)) (q (w 0x15e423480c70242 0x2461b080fb069a 0x6543c1813511f5 0x204c27a850f094a) (w 0x134424f8178818f 0x1bf4160833281f7 0xbc4133843d083a 0x3ec1d0840505a6))))) (q (q (q (q (w 0x180c0a38813018e 0x11a41a684e509a2 0x5940a9834d0af2 0x86c10c815f02a2) (w 0xd8408684850462 0x1a4a063c12d0122 0x43432c40fb862a 0xb0624288f0849f)) (q (w 0x95c0d7824f0809 0x11a4218810d041e 0x31c1608121069a 0x1272048c3610122) (w 0x139426884d70a82 0x31e04881df021a 0x3c2107c91109ad 0x1a8e042824f8062))) (q (q (w 0x48408684e5041d 0x24604881df018e 0x137a063c8730905 0x17b414a820f87d6) (w 0x112c22484db09c2 0x134c260822b0906 0x9f419943eb87d2 0x43447484d68fff)) (q (w 0x131c0f185d691d3 0x78e27a850f0a46 0x138c260822b11b5 0x146424145d787d2) (w 0x78c1f485d711e3 0x43404888e90242 0x24627284d106c2 0x78e26985c309c5)))) (q (q (q (w 0x1ccc05388e70285 0x7cc05b81db069a 0xd34096846906fa 0x170e04881f3117a) (w 0x239e1c283010665 0x38400f81430e66 0x6f423481db01f6 0x22f41a680b70af2)) (q (w 0x7cc2e385c30242 0xdcc3f345c38122 0x6da399c485037a 0x103c2068229011a) (w 0x1ccc29084330496 0xf9c1f1851b06de 0x7240ff847d0c06 0x114c126408d8a46))) (q (q (w 0x1254247808d0906 0xcec19f82dd0922 0x12940ca836506ce 0x20b4257408d8a46) (w 0xd942298482836f 0x51c0be42dd849a 0x12b20bec64d0c3a 0x236c10f817d0c56)) (q (w 0x204c05b82dd032a 0x2340db84d107d2 0x3b4003408d89a2 0x244086808c82fb) (w 0x2362d983610b86 0x143c25182d90dbd 0x1482046c361011a 0xf9c28d87330d8e))))))) (q (q (q (q (q (q (w 0x131c11588db0c06 0xd8408685d70a46 0x2442e185b309a2 0x23626b808d0242) (w 0x11aa048c39909b5 0x75434580cb0e96 0x76a065c1f303ae 0x7c07041b78faa)) (q (w 0x133a16ec0fb0e96 0x134219dc4c5088a 0x43424e84d50f5e 0xb7426f433f811a) (w 0x15e423488bd03b6 0xfac05b81f30f3e 0x8841b084d9069a 0x3d445e42dd8982))) (q (q (w 0xb740f1824903be 0x48426080e90442 0x134408684d5067e 0x23626b808d09ce) (w 0x1e9207ac1af11c5 0x54424442dd8002 0x58c080433f890a 0xdbe24282310436)) (q (w 0x121410c86fb0ad5 0x1ba43ee8404881b 0x400180f6881f 0x123e17480f488a7) (w 0x1522248c04b0205 0xcfa24ac2b90f8a 0x239c0a1433f81de 0x37c00681bd062a)))) (q (q (q (w 0x171c2bc846901c6 0x12960f981db03ae 0x12b632687850c39 0x1a3400683b90665) (w 0x22f423481db01c6 0x2dc1a681f30af2 0x131601f80828773 0x1d2a1bec37d08d1)) (q (w 0x125408344e7801a 0xfa411d8482892b 0x170e24287c08a43 0xd8426c8299104d) (w 0x137c1e586648b8f 0x86c160815f10ca 0x13642e383e9090a 0x134c22584db06c2))) (q (q (w 0x136426a85210b2a 0x13622e3c4dd06c2 0x2202290c3610a42 0x14842ebc44b0892) (w 0x12922e3c4d30b8e 0x1382252c0b7069a 0x12942718441095a 0xfa426a823b0a42)) (q (w 0x12b61b084d9016e 0x171a345c62b09c5 0x12b604684d1095a 0x85a2e3c3cd0cf5) (w 0x121420081650e56 0x136c35688e08cf7 0x21cc225834d0cf6 0x134c0c784830b2a))))) (q (q (q (q (w 0x12740cb84df0476 0xd8426c83e9032a 0x1f9c1c184008cf7 0x19340de861d02ca) (w 0x110422184e109b6 0x129424184e3090a 0x13641f4867b016e 0x65c1b084d509be)) (q (w 0x134411d84ad031e 0xf2c28f44ad811a 0x1484268467b8a3a 0x130408b83ea8a43) (w 0x136429085950462 0x134411d836109aa 0x8c426043eb895a 0x129427188db022e))) (q (q (w 0x135426c83e9043e 0x234268823b06c2 0x136a1f5c3eb095a 0x12b627184a58886) (w 0x1002363c86110b5 0x2364214472b82de 0x1272399c485084e 0x65c0ca84df11a6)) (q (w 0x13840a48177031e 0x112c22484dd09b6 0x11f426985950bae 0x6e421b847882ef) (w 0x72411d81910406 0x11e20c8c2230292 0x3ac0c8824708a2 0x137414c822306b2)))) (q (q (q (w 0xee427188830882 0x14841b084d902ee 0x134411d83eb03fe 0x1912046c4d7011a) (w 0x6fc00340eb87ce 0x64622484d282ef 0x6e6224844709ed 0x1432101c5670905)) (q (w 0x91e282850908ae 0xee605882ff0665 0x137a1f5c595122d 0x49c12e41998332) (w 0x11460d6871a886f 0x115e193831901bd 0x1344046845107d5 0x5bc32c840488a3))) (q (q (w 0x4340fa81ad04b2 0x13441f5808d08a2 0x1fc03c82b888a3 0xfac3b0808c80f3) (w 0x49c48e44f789a2 0x114427b8521821a 0xce41994451811a 0x2dc37888bc89ef)) (q (w 0x6de05b81b68acf 0x382378c1270e11 0x2dc1a681db09ce 0x1ba417882670d26) (w 0x32c0b784050802 0x1bc412f812304b2 0x32e046845103de 0xda413383390acd)))))) (q (q (q (q (q (w 0x1acc16982f10046 0x5bc2e084050dd2 0x964091810d0196 0x11440f786f104be) (w 0x45424e40cb811a 0x204c30181b6822b 0x1bc4065818f09a2 0x32e046845103de)) (q (w 0x16020dbc2d70c09 0x23422881ef024e 0x139e30284de88a3 0x139a359c1230b01) (w 0x114426e84ab0332 0x1cfa065c4d10196 0x1492228c1ad03de 0x14406544e7888e))) (q (q (w 0xf3c20785d08197 0x175c269440f890a 0x13a4384c4830baf 0xfa426c474b8196) (w 0x1d2e268874b0ec3 0x9640a988cb11bd 0x19562428655045a 0x103a3c2c25709b1)) (q (w 0x1d2c0f786f102ce 0x97a207c08d0196 0x7bc20781670a42 0x5ea207c08d0e96) (w 0x76c09988130ec2 0x49c2d384d1016e 0x103c12c818f04b6 0x1954046874b03de)))) (q (q (q (w 0x2343a581ef0196 0x32e32284e2811b 0x135426080e9047d 0x8b4434423f89ba) (w 0x2361b0808c881f 0x14d2290c11d0965 0x4a232ac4fb088a 0x96412d86f18356)) (q (w 0x12cc08884c08e97 0x12e41a185228ec3 0x1f0609288688f4b 0x126a3eec3430a19) (w 0x1e9416c84af0686 0x1272257c36506ce 0xd8426c48278f82 0xd843e084ae90c3))) (q (q (w 0x22060f88175011a 0x12d2469c5df0961 0x1c3c25e47dd8fba 0xd9c38583c905a6) (w 0xd843d288d3095e 0xd940ba808d0fba 0x1302387c1f11102 0x12cc088811b104e)) (q (w 0x5d4046870f0223 0x209e0d6891c8e1f 0x96c086812506c2 0x964378870f04b2) (w 0x5d4046870f04b6 0x209c092874a8de3 0x96412d8175011a 0x22cc351470f86c2))))) (q (q (q (q (w 0x5940b882dd0f8e 0xb4c37584050582 0x1c2c1b384bd0356 0x12bc1b287c10f4a) (w 0x1bc40ba808d090a 0x4441b0870f03e2 0x1e12088c175011a 0xb061b382d3080a)) (q (w 0x1a8e088816702de 0x1a8a378c8b50809 0x8cc3b046a386c2 0x4440ba808d0d46) (w 0x1e9416b84bc8223 0x12ca351c36506ce 0x1d2e24e870f8236 0x2aa088c11109ad))) (q (q (w 0x1e9608081070626 0x1b923e0c0510905 0x4430e46e5824a 0xc3618683308f8f) (w 0x76c19b801b0fd1 0x220616f8604904f 0x8cc12c81690211 0x22d6154803c9167)) (q (w 0x105421187370d21 0x119c1c1842c91a7 0xcb422e838891b3 0xc8c1c2866891c3) (w 0x18ec46c841311c2 0x212a46cc8d303ae 0xe1419b484b83a6 0x1a44233884b03b6)))) (q (q (q (w 0x234c46c8421082e 0x234e34684669097 0x236624384230c81 0x1aba470c2af06b5) (w 0x110c28646af824a 0x1c6433448e38a0a 0x14a2473c39b0eda 0x121a474c4410886)) (q (w 0x111c29b48f588e6 0x228622388a091f7 0x19b23a2c29f0e89 0x19b613a87790e06) (w 0x14ac29888a10a69 0x14aa450c50d0a6e 0x19d247dc8e911f6 0x23ec241491183e2))) (q (q (w 0x14cc22385269233 0x1a1c18386dc8a67 0x9d419a492384ea 0x14be273852e924b) (w 0x1d7a48dc8fb1235 0x1abc24e49278466 0xd94494c7610e1e 0x1a34331492b817e)) (q (w 0x95c1d0839b0cce 0x138c0f8866908d2 0x44449583390686 0x95e26c81750486) (w 0x1c3c24e8125124d 0x138c12b870f8ec2 0x95e05f892b0686 0x199c34687670b89)))))))) (q (q (q (q (q (q (q (w 0x7c4234848711ce 0x121c42589228ecf 0x2212425c1f108d2 0x212c33383a50d1a) (w 0xce433484690ece 0x5d40f8870f06ca 0x95c05f82430222 0x95c494864e84af)) (q (w 0x25c3ca4257817e 0x8b410c821703ae 0x1c3e23781bd1016 0x192e26f83cb0c95) (w 0x138c33484690736 0x13741b283390686 0x95c12181110dfe 0x43444387608cd3))) (q (q (w 0x19a612b80bf0cd2 0x136c3b3c3e70da9 0x14438784e10cd2 0x18f4270466984ae) (w 0x13741f1862b0f2b 0x7c427180510dfe 0x19a412b82430222 0x15fe2bf875e84af)) (q (w 0x108c1984669821a 0x50a3afc0b7117a 0x209c19b81db04ee 0x6c0a14827816e) (w 0x199c0e388789097 0x209c3468468838f 0x1272413c667069a 0x1acc25948819102)))) (q (q (q (w 0x236445e488584ae 0xd6414c84d9016e 0x221414a84dd01d2 0x95c25982430222) (w 0xd34393488789aa 0x130411387070e4f 0x44444384e1110a 0x135412b84b30486)) (q (w 0x5d441380ca844f 0x12cc02882430222 0x89c26d83e704ae 0x32c0f784b28197) (w 0x23ec3e040cb84ae 0x95c22884b2844f 0x1c9c26d44518196 0x120c220844709c6))) (q (q (w 0x44422884df07ba 0x1c3c27080510486 0x32c12b84b303de 0x121c21088088197) (w 0x6b4395825c84af 0x21c145802488a3 0x8cc2d2428b8102 0x1d600480748b4b)) (q (w 0x127a387c46f10b9 0x14e432e449f82ea 0x191e23786468cbb 0x1502393c4711205) (w 0x7042fd45418476 0x19961f486648bf7 0x15209ac2410269 0xfa40bc405587d2))))) (q (q (q (q (w 0x8e611c85f882f3 0x19b20f1c05103c5 0xf64308424186c2 0x184629c88068bf3) (w 0x230a336c2870e5d 0x99417a447f88fe 0x1b5c00a87e085eb 0x17e61e585f88e57)) (q (w 0x912397c7110a11 0x1bfc27642458376 0x64c11288048fc3 0x1a0c9c3cb1092) (w 0x239428642258376 0x149c1f2851e900b 0x201e241853b8a76 0x141c28485f90a09))) (q (q (w 0x16322fcc5650e22 0x206c12e458d8466 0x168a40dc19f0272 0x141232dc1a70cb6) (w 0x772413c50707be 0x4e40c5884d04ae 0x196c2684257834e 0x1f863f082268cb7)) (q (w 0x1f823f3c3750fcd 0x212645d87e18c7a 0x16e62dc8063000d 0x203403383d51081) (w 0x16e40c3813703a2 0x62412e8129048a 0xd4c36e42458296 0xf54131826704fa)))) (q (q (q (w 0x17c037805b02e6 0x9740a58189048a 0x1f84424822d033e 0x89a122c6ff0c7a) (w 0x7bc45e81bd0aca 0x17e2122c6ff048a 0xf56122818f11f6 0x16e629b88050a55)) (q (w 0xf56122856507aa 0x142c28484770a0d 0x23ec2b284830a72 0x159412c85b9043e) (w 0x14121eac3d5048a 0x14e428585090cf2 0x23ec12285650906 0x91445083d503be))) (q (q (w 0x96410f847a87ab 0x14e428383cb033e 0x159424182450b4e 0x16e6227847488ef) (w 0x49425d855f094d 0x16e41f944bb8246 0x110c292818f0796 0xfcc14b825887e7)) (q (w 0x159423b84430a4a 0x149c221872e852f 0x9142b2829707e7 0x15940cf8650852f) (w 0x102c0c94477848a 0x14940cf84d10886 0x91423b84430a0a 0x77c2b0419387aa)))))) (q (q (q (q (q (w 0x1c44122829703de 0x12ec26442978aca 0x13221eac4430bbe 0xf5428244778bbe) (w 0x11da1eac3cb0886 0xf2c1ea825d0466 0xa5c22185050a4a 0x15941f982450326)) (q (w 0x12820c9c4e3048a 0x96214bc1a50f06 0x32c26882970aa6 0x60416642978a16) (w 0x43414b418190a6 0xa5e2c082450a12 0xf5614b85391231 0x14a41f9c81d0991))) (q (q (w 0xf5614b83d507b2 0x231423bc5e50999 0x64c249829707aa 0x142c2198246852f) (w 0xa5c12288fb03be 0x1412123c8fb0e22 0x142214bc52907e6 0xa5c1ec88c508ee)) (q (w 0x64c2498245048e 0x12d43ce84a0848f 0xf560cf8258852f 0x150c1f643f38466) (w 0x14e424183d90a52 0x4340928123052e 0x169c2a8429791f6 0x23ec38885050b1a)))) (q (q (q (w 0x11de1228247052e 0xa5c23b858d09d5 0xd9214bc247048a 0x11de0868123097a) (w 0x91423b887b038d 0x77c25e845888ef 0xa5c462847703de 0x64c24988fb048e)) (q (w 0x14ac1ec8918848f 0x91428685390a6a 0x64e0c98493048e 0x20ec122c0cb09a1) (w 0x91e0c986ff06f2 0xeec0c3825510f1 0x4e4243883b06f2 0x91e0c98247048a))) (q (q (w 0x4e40ea84210de5 0x108435e81dc852f 0xa5c12a883b102e 0x91c12284870272) (w 0x206c12242478326 0x19220c9c193048e 0x63c2b442478c4e 0x23ec43584da852f)) (q (w 0x10861f0851a8777 0x64c12986ff0775 0x69c41988f484a7 0x94e1298193048a) (w 0x9a417d830d0859 0x7341d384070ae2 0x1f6c1e9889903a2 0x94c249865b06ea))))) (q (q (q (q (w 0x64c12281a702ea 0x1fdc404806684a7 0x1d62186c487115a 0x95c003806705fe) (w 0x101412e8077061a 0x62c40b816502c2 0x69c1298139030e 0x14120c9c193048a)) (q (w 0x812129c50907b2 0x6fc24c425781d2 0xe9e02b889e861b 0xeee0c481630515) (w 0x128a23bc52109ad 0x2e430b411b8236 0x12d611186aa8943 0x12ee0ee80a10e25))) (q (q (w 0x136a25ec22311b5 0x133626f80510aa2 0x1d92294c2250431 0x46c25b453580b2) (w 0x29409080da8237 0x157e19c83308a87 0x9322b0c1210201 0xfbe241836907de)) (q (w 0x45e26b81170981 0x45a2b4c64509b5 0x84041457182fa 0x9a43b487548b4f) (w 0x138a2dcc5bf0a96 0x11bc31044cd899a 0x28c06981fc8bcb 0x6fc17f830d0ed2)))) (q (q (q (w 0x1e1c21645f98172 0x99418188a28c2f 0x14443546218602 0x136c25686ff0ca3) (w 0x19e609680dc8cb7 0x1eaa397c03b0ead 0x195c289475580ae 0x246a3abc5110a2e)) (q (w 0x1fa23acc4d100a2 0xf9c26d46218c42 0x14426889190ecb 0x1840a687b08f3b) (w 0xf7c1f2851d0f57 0xf843d5851a8fc3 0x1e7411387e10a4a 0xfec1e14227899a))) (q (q (w 0x56c14f8061059a 0x12dc46e84be859b 0x2dc1b287dd0686 0x1e7411382cd0c42) (w 0x196c266819306ee 0x88c23f4227800a 0xfee41387c0859b 0x12fe26e83df09b5)) (q (w 0x14421fdc3fb0e22 0xfec4718443059a 0x89c249865b0326 0xb3630b8768844f) (w 0x1d6400381bf0d3e 0x12821fdc22706ea 0x89c3ce8007037e 0x68c1e784028943))))))) (q (q (q (q (q (q (w 0x1442ba86570a0e 0x1d5a201c5050a16 0x16e2285c53911ba 0x237425b850f0b76) (w 0x237428845bb8686 0x1c4428585bb07ca 0x142e47d83770326 0x64c28585770a2d)) (q (w 0x122c201853903be 0xbf405084bb0932 0xd9419c855f066a 0x89c32d80070172) (w 0x1a201c4cd0942 0x64c11384030bf2 0x12661e787da844f 0x128628283e50a05))) (q (q (w 0xb22210c4210a49 0xdc34744bb8be6 0xf9428e450b800e 0x89a210c42107be) (w 0xfee26683fb0a16 0xfec04e809f0599 0x89e1ba8403044e 0x89a166c09d1149)) (q (w 0x126a113c4030926 0x13621fdc11f023a 0x15c2201c4dd0f9e 0x14d224dc11701de) (w 0x3ac26d450b85d2 0x3ae0c985b309a2 0x1d5228bc62706b5 0x14960c9888d029a)))) (q (q (q (w 0x16e22afc0510c89 0x136a2a2c05f0a8a 0x15142d6455f8abe 0x223423b855f097e) (w 0x13340758525000e 0x1f02075c193044e 0x7ac2a0422787ce 0x150609b88b88a4b)) (q (w 0x173a2a2c14b0319 0x157e00187f50602 0x7622b8c0030e55 0x1fdc212838f0f12) (w 0x15de029889283b3 0x162a2dcc035059d 0xbfc217458b833e 0x159a2fcc1bf0b77))) (q (q (w 0xa0c13e456783e6 0x195e34280068c8b 0x184a208c1b50821 0x8ac3ef465b8fae) (w 0x1a7e0fb846a8d0b 0x14b2395c44509f1 0x5e2296c90707b6 0x226420241798292)) (q (w 0x5400883348eab 0x108c24581dc8eaf 0x122e2428331066a 0x13723acc0e90f9d) (w 0x11b426c8789857a 0x1eae3f584d68f3b 0x146a3ebc92109b1 0x10123edc5230886))))) (q (q (q (q (w 0xabc3eec2b5118e 0x15ec28947df86b6 0xbd447047e18d32 0x121436d82bc8fd7) (w 0x7cc24546db8532 0x122e24280b70ebe 0x23c43afc22303c5 0x201626e853907c2)) (q (w 0xad4202818f0fc1 0x1fe417c830506b6 0x1f8626c88050d76 0x11b424286350916) (w 0xd6a402c12f021a 0x1a74234480985ea 0x1fe4182841506b6 0x12bc31a84850d76))) (q (q (w 0xd7408688050246 0x12143f0469d8fd6 0x1f8644687eb0c6a 0x135c27184b50965) (w 0x201624584b58a72 0x63c406c57b09ad 0x1aec3fc83050e2e 0x121444687e1100a)) (q (w 0x169423687eb0c6a 0x240234ec35d0d3a 0x1f8635d87f9060a 0x1e723afc75f09ad) (w 0xd6c182832d04d6 0x31a3cec2d3055e 0x1e7431a853911f2 0x1f8425a479d890a)))) (q (q (q (w 0x1a7431a848b090a 0x19bc25a448b8f3a 0xc441988663016e 0xabc176835b060a) (w 0x1a74242879d0916 0xbb61ae869d0d5e 0x1b6c245c2d709bd 0xbb423684d909ba)) (q (w 0x2232176c46f09aa 0x235c19c8365035e 0xbb4185835b055e 0x135c11187a0896b) (w 0x11b425a869d89ba 0x1b6e3958530896b 0xd6c15781ad11ad 0x12d625a82ed0616))) (q (q (w 0x80614c82010f9d 0xce4395c66b09bd 0x135417684b509b2 0x52402a42ed88de) (w 0x52402a849c896b 0x1ebc254405589ae 0x121a02ac0550a26 0x9941ad44a985da)) (q (w 0x1ac41aa479d84c6 0xa640a486110766 0x223402a84d886ab 0x143c1f0851280ab) (w 0x1ac6446875e8767 0x10140c7888d1019 0xdd4313835b056a 0x1ac63f586b10d76)))))) (q (q (q (q (q (w 0x223409c88c70ea9 0x189c3ee835a8f43 0x1fac44687a106ea 0xbb4358805509a2) (w 0x63c361405589ae 0x189c3ef457b8af6 0x12f427146b186ea 0x1b0e35d84bd8a72)) (q (w 0x12f23d0c015000d 0x1b0c157835b0d5a 0x1f5a358c2ed0d62 0x1b0e26d84d30896) (w 0x18d2358c6b109ad 0x1ab443847af818e 0x14e43d782af06b6 0x77402d81768f5f))) (q (q (w 0x2dc09c818b102e 0x13423d7c1a90f5e 0x137423b87af06aa 0x1ac426c805505da) (w 0x23424343558446 0xad420281a90f5f 0xdd4313835b055e 0x154176835508ee)) (q (w 0x15647c84d70d62 0x1bd41b982b50a2d 0x88c3f5857a86ab 0x1c02d88908a2f) (w 0xc14188842b037e 0x6a42e383a706b6 0x171e1e784048af7 0x15428b81af0cb2)))) (q (q (q (w 0x1ebc2bd87088a2f 0xbb402a853908ee 0x145e26b8517111a 0x145a2bdc2af0d35) (w 0xbb402a83550b5a 0x145e29c87d680ab 0x15ec3aa81251011 0xd74119813904ba)) (q (w 0x165406584d1034e 0x145e28b84ad0a2e 0x2382123c36b048d 0x15ea34dc6bb0d5a) (w 0xdd4313835b035a 0xbb428b869b0d63 0x4342d2451780aa 0x1ebe15787ca8deb))) (q (q (w 0xd6c2e386af05e9 0x1541ae81ad0af6 0x2643ff40558a2e 0x1ebc1ad45178006) (w 0x102438d863e8f97 0xad415781b1024a 0x145c0e1463f856e 0xc14188842b0d22)) (q (w 0x241c296851c8e37 0x1a723ebc7110a5b 0x48c25747dd80aa 0x134440d810d024a) (w 0x1f7e3ed85870196 0x1cd2100c3cb0401 0x137c1e58475089e 0x1f5c26e84e30fbe))))) (q (q (q (q (w 0x113e3ee805506ba 0x138c252853b0e21 0x113c02a82ed06aa 0xd5402a87d6889f) (w 0x15429c880705da 0x14541008512894b 0xd5410782230a1e 0x129423e805505da)) (q (w 0x146c22584f48403 0x12960f988bc841f 0x80422786250c25 0x135a100c0550f3a) (w 0x109a100c2010446 0x137227ac4650702 0x24720e5c4df0396 0x7d435785138e96))) (q (q (w 0x19ec23a451b88d2 0x189642184de88eb 0x1f5e08681251239 0x1f5c2c681cb09a1) (w 0x146c0e5c43108ea 0x154176835d06aa 0x13ea23ac44f0402 0x134a28dc5270896)) (q (w 0x136c0cc81350196 0x72e0e586128a4f 0x175c0f883f30ccd 0x72c1df841b0906) (w 0x1c6c13482b50552 0x14ec1ae879d0c26 0x7fc29c82ed08ea 0x156227820100aa)))) (q (q (q (w 0x245a0e5c60b0a75 0x14e42b442018b0e 0x197c25c444f89c6 0x11dc1b244758a1e) (w 0x15a6335851a8973 0x120a32fc20f0905 0x1b2426f466b8896 0x1a740d188d68e37)) (q (w 0x1e741a9808d0a7a 0x1a7602a830b0952 0x113a3eec1230b19 0x1f7434e83550396) (w 0x14f41ae8353011a 0xd6c15a879d05da 0x72e02a830b0952 0xffc1ba845d084d))) (w 0x1cac26c43ff8d76 0xc2c1ad82b507fe 0x72c19c83190a7a 0xffe17680550952))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(12,122060287918215),(40,63),(42,1094496219983102011),(52,113261375783055),(53,136905439699145),(56,824256600088961162),(58,14026924169),(60,71334740848004539675189385),(70,14966702233),(72,7651278950),(99,1085495615515639870),(101,12953509935),(116,10469466139),(117,9150621010532305518713),(121,12483526811),(122,8892267480221964443790),(124,114363102478478),(125,134702188167317),(136,122607827943471),(138,10470162465),(139,12886179873),(141,864774701003046945),(152,27447951400),(154,463901001410535438),(187,1094475326778589318),(188,32341680539510592244146190),(190,842259452384067718),(192,4787230567801684267853193982386351),(193,100067437764751),(200,12214788211),(201,136354341593271),(204,131951059410991),(205,1842034374364004401),(219,62129588265008),(220,126456051982451),(227,8929260061856649109678),(229,1117026313083404347),(236,40380168722265586201373020524677218454),(241,1116992767508578336),(246,1053969871388590215),(256,74962034820175088933388335),(257,1117019163639791678),(258,32989308665882),(259,32989308600346),(263,1035941176207663182),(264,101167351849095),(274,842273747645841542),(275,7919689775),(283,9187564043215508561952),(284,544971292731113504),(286,1491007),(287,128655343976495),(288,9150675063626660593871),(290,12953510062),(291,9224489063167859245155),(295,85772310036623),(297,1080990366889271354),(299,85765933981746),(304,224306009833544),(311,8892371093803075444872),(320,999920627405652118),(325,53198639705774138227523718),(330,16309379303),(331,797195961876471822),(337,1130528314731618442),(350,58829241442374),(352,129756197945376),(358,1126033512673271955),(365,1126033509451268122),(366,10470252679),(370,1121528812595175628),(371,116562259992721),(374,138005018550478),(377,131955422773392),(378,117112015798416),(390,133603012305043),(407,8191300236812263563411),(413,1116992773615968284),(415,122608097140875),(424,136903761952921),(426,9224466540772347060430),(427,16309420143),(430,1810588),(431,62128312811537),(438,1040432681274720431),(439,8228090117976245878932),(446,75263602219316446341030067),(447,16309346410),(459,1126002723126632587),(460,15503081578),(462,132506655146185),(467,1058442681200550027),(472,486447588594638895),(473,1053955575388168256),(476,1094493469995638931),(477,53199193144128995025076358),(488,1126029113217859754),(490,106115490054319),(501,9150639016134654279727),(502,544998784414638168),(503,35667481039144724510212128),(505,106115221545117),(506,62129588150289),(508,130307765969102),(509,83572547919905),(511,1094503367144226875),(513,15705161754),(518,601709891712691809484268585094),(519,106115422748817),(520,4464643553821163216951),(528,128658297176175),(538,102816686727315),(539,869298093987930257),(552,132506721984672),(553,12483518599),(555,8228198217561643622548),(557,1121531013631901880),(570,927847086555856974),(571,12886147105),(575,545000980216250400),(576,136905439903928),(580,1126002722589614234),(581,16106790991),(582,8228094636420488282251),(583,8892262976622337073294),(584,66498483964537087903039633),(585,16309379294),(586,4787193422950786419182440184782988),(588,1117025214511497391),(589,864793943195303969),(591,1080969473349263407),(592,1035941176476033082),(594,136901480038553),(596,133605562753230),(597,131955220938833),(598,16644882551),(599,1117005967487270944),(600,1116978479696125980),(602,3947959051882494025745),(604,12886147160),(605,8892330559207405863110),(606,1116953185089970208),(607,15705358447),(610,62870046285209169762017416),(614,16644964582),(626,105565331505215),(627,1053968764628787306),(628,12215238719),(629,131956831797359),(630,131957100232815),(631,1080959577744744497),(634,619045284278066757803490033863),(635,115462009700441),(645,8892389111500119351435),(649,131955221004432),(651,69521204567150204940607635),(652,1116998272918937664),(653,1080990366620901488),(656,10201079841),(658,4464404825654161514513),(659,8855473089407416131598),(660,75564800543959784178663558),(662,131957100494959),(663,1089999768120123498),(665,1090003066655006832),(666,8670969628123867521163),(668,516155),(669,131956832059503),(670,14832836817),(671,72543740526655808182812814),(672,113811735830663),(673,55616380669045303061651592),(674,102816082608270),(675,8670969627573977735313),(676,111612913737874),(677,14564294809),(678,1080990364070625361),(679,64878770184254),(680,66528037625918),(681,12684566643),(682,118761216139399),(683,119311240405195),(684,8191331766408306016398),(685,71334740879533037279838348),(686,13825351712),(687,133054799724679),(688,56825306493165181198278796),(689,999911280751091847),(690,131957100691567),(691,75263602219314245438480520),(692,8855473083358424793167),(693,1094477525801844870),(694,9261202387537900388491),(695,132506722082991),(696,1089993165681844359),(697,1121530463808970936),(698,8892366588004559020166),(699,5276264236777292029994),(700,136904768422041),(701,132505983885488),(702,102814874558598),(703,1121502422436864160),(704,12953518240),(705,127007553347786),(706,824254950284607626),(707,1117005969500332110),(708,75564763636960839488323731),(709,106114617294987),(710,106114617442461),(711,1040432131183337622),(712,136905573728409),(713,16643973175),(714,16644489335),(715,16107815023),(716,132502896591014),(717,12886392895),(718,1126006022265569458),(719,1004406083547447435),(720,1062978718233223343),(721,1085473625686343855),(722,132504104468637),(723,62871558931738411075223692),(724,16108044399),(725,1040432130981970062),(726,15436726383),(727,15705161839),(728,1053928081825734717),(729,12886327359),(730,1126029114626941098),(731,842269899086766219),(732,8191291231262612177035),(733,1126033512673460371),(734,999917878827466899),(735,122060086124691),(736,1117025214578606256),(737,8670987650768647307402),(738,1130538209128112274),(739,132506923434160),(740,132505715417264),(741,72543740508641409404895374),(742,4868362679073686027381537489682572),(743,115462613680263),(744,137454725710013),(745,131955691233424),(746,8523395675534191108231),(747,15772074103),(748,2007229),(749,517946946456313882),(750,535990485245509674),(751,7248240669),(752,1049405241550602296),(753,16643956851),(754,1094477526070542490),(755,9187577545776577298584),(756,7584178236),(757,8191291231259122057351),(758,75264524642021446341066784),(759,851216067862134816),(760,1548404),(761,132505379938511),(762,1126029114626760843),(763,1126029114626662539),(764,1126033512673501331),(765,134156727574675),(766,105561236906039),(767,12685009038),(768,75264487536928995205767228),(769,128656685785135),(770,62129588273200),(771,127007486197902),(772,121510599164104),(773,9150670557827942711496),(774,35738087784473),(775,1121529363693240532),(776,481918149437308975),(777,9187577558973267247304),(778,62129588469840),(779,9150679559528766914738),(780,7121163874714264961163),(781,9150454358654328242328),(782,1094477526070509718),(783,508967238213894192),(784,73148498588871348504903814),(785,1126006022265454746),(786,16108044397),(787,1126033512673812693),(788,1094498968359362743),(789,66528171900990),(790,127007620407462),(791,62129588420682),(792,1121528813870252208),(793,869298094524833945),(794,16175136976),(795,58830449401898),(796,1085495068109471920),(797,1121502422369714342),(798,16309272763),(799,75264524597062424673362065),(800,127007687565462),(801,999913480378343563),(802,1049465170840576134),(803,1099011914909311159),(804,9224489063168194805970),(805,16443637867),(806,1094478076094898346),(807,16643260441),(808,15704440935),(809,932341339932188806),(810,1117024661198004336),(811,1040450275071049862),(812,1712160),(813,75264561576132710787383496),(814,3959832605),(815,8486430115492572807230),(816,113811198722191),(817,8486502191785020342472),(818,508966136822898735),(819,1035929081647349934),(820,1121502422436864033),(821,60480052248631),(822,136905439715529),(823,1121530463808970968),(824,1269842),(825,1080990366084022334),(826,1121529364230226104),(827,9224489063167255265458),(828,534848131166699065170480726152),(829,1080992567254687822),(830,75566756119536571267006635),(831,9224457534123116462282),(832,1777696),(833,9224435015574619799756),(834,2398355982997856165913),(835,127008090243279),(836,10201538649),(837,136347160264766),(838,134704335896755),(839,1085463728873496722),(840,1121530462130938039),(841,116560246309013),(842,16645005533),(843,9150670554527931367600),(844,7181320271),(845,9187573055923462840536),(847,9187523502581048852632),(848,137451504287898),(849,1117024662808887328),(850,1126033512673747122),(851,62129588420687),(852,64878367334462),(853,544971293200973849),(854,9187573055923462799573),(855,12953297041),(856,75566829929030314754810049),(857,106115221397657),(858,103915594236043),(859,66527835963447),(860,128658296397871),(861,136905372786896),(862,12282159242),(863,1040453573807628423),(864,63229301080119),(865,1053968770467807294),(866,7785160733),(867,9187559539076998037683),(868,64878769987646),(869,792729753094414482),(870,9187564043226314096814),(871,833201669352587296),(872,106115422879904),(873,132504104689824),(874,63229301415998),(875,122059884716167),(876,74962256293718163120087240),(877,1117021362663121002),(878,1089993170111594694),(879,1318992),(880,102266795712559),(881,1728538),(882,1085473625686122641),(883,136904701657289),(884,132506990485680),(885,1085495067505336465),(886,9039854957905986379926),(887,999917877821104281),(888,72846488427326089379152024),(889,1117024664487215270),(890,132504104443937),(891,1040453574210011271),(892,9224218816400803995787),(893,1058449279075721355),(894,10268893322),(895,15772401851),(896,129205569806490),(897,1089998118316605641),(898,12282159128),(899,16643940412),(900,129204830978110),(901,7583948832),(902,1121502422705299632),(903,1099011913835569335),(904,7919747131),(905,8929061901822569136274),(906,127007485771918),(907,1121528812595183792),(908,16711885004),(909,131949314826302),(910,1121529363693281496),(911,9187568552323835470040),(912,1121529364297220297),(913,1121523865061171353),(914,70428452388232080121061526),(915,129206375235771),(916,9187519002281566986393),(918,9224462011331243327658),(919,999913480378474635),(920,842273746773524627),(921,9003105606939492958390),(922,62129588469839),(923,977397129965658290),(924,486447590205251631),(925,9224466514930870706330),(926,6493974576207536177288),(927,106115422945456),(928,8966153550553824026798),(929,127558852821199),(930,8670969627573507727499),(931,932325396946477190),(932,113809252556943),(933,10201727009),(934,132506923434129),(935,106115489947808),(936,1040453574210486479),(937,9224218816399394660499),(938,1085481871218172070),(939,122060287369351),(940,85769088262203),(941,8121114684),(942,100067236438159),(943,1116998272918446112),(944,10470228001),(945,121510599155912),(946,15435948079),(947,63228831318063),(948,1094496769738727571),(949,1126036812349587669),(950,1121528813870244045),(951,8670969628123868012742),(952,1044962121035997319),(953,133055471313042),(954,127007485812883),(955,9187577545775973195927),(956,9150666051479267909830),(957,75566829690313690879967366),(958,8892375600151817486536),(959,819746951604134034),(960,1121528813870399686),(961,7583563793),(962,16107814944),(963,16645005529),(964,128648229806150),(965,792729753094332555),(966,116009685147786),(967,999917878424813703),(968,1053955574717079606),(969,6309281903255759478798),(970,14899699826),(971,1094503917571096746),(972,579423041480217957366827696266),(973,113809520967815),(974,1810633),(975,4169256928723025125408),(976,109411206029450),(977,84122774159498),(978,56825417187140972361957516),(979,1126033512673779925),(980,792729752825897095),(981,864753254821789713),(982,9224430486133851676826),(983,9150670554528803823816),(984,132502896590990),(985,8191286724913870004363),(986,8486322025257252274310),(987,2048207),(988,896312544523829383),(989,11745411214),(990,1085463728604979342),(991,70730351734181270345859210),(992,966766),(993,1094478076094660755),(994,8117414157133615882380),(995,8965959893569615552647),(996,132506990543037),(997,9150670554528803881160),(998,990879889489084564),(999,7181295642),(1000,128106460790951),(1001,114363102011527),(1002,6161707950666083065870),(1003,1080977173219909789),(1004,999917877820973194),(1005,1117019165250478158),(1006,106114617417881),(1009,98416425255046),(1010,75566829861463123251609746),(1011,9224489063168731824306),(1012,8486502188486216564870),(1013,121510062309520),(1014,129204428857510),(1015,1040432681274695830),(1016,132506721845419),(1017,100615448510598),(1018,117111881121927),(1019,127008761307302),(1021,8523413689381267292294),(1022,64878098759727),(1023,69521204567150204940370054),(1024,508942495980576800),(1025,132504104689848),(1029,1094477526137757831),(1030,105557076082720),(1031,1121528813870399654),(1032,1126029114627170474),(1033,113259361722383),(1034,1062978719843836074),(1035,96768768655499),(1036,10403111055),(1038,66528171483165),(1039,6936818044912077586578),(1040,9224218816400871252138),(1041,1126003273486434479),(1042,1126003273486426266),(1043,1053968769125048378),(1044,1116998273120755879),(1045,62129588150301),(1046,5301862417),(1047,1126002722925133966),(1048,1004408832326566042),(1050,73450730043775005798588550),(1051,100617260753031),(1052,8670987641421523443850),(1053,9150666051479267631279),(1054,6936818044912077586583),(1055,1126003273486426259),(1058,788210208870621318),(1059,96217066512527),(1061,126457193283751),(1062,96768768532615),(1063,1040432681274704047),(1064,85772310077578),(1065,1062978720112394410),(1066,869298093920878737),(1067,130307900006575),(1068,619026846056127575136335683754),(1069,1121530463741853880),(1071,15906234534),(1072,1826894),(1073,65289410570967669760229521),(1074,1121528814205984944),(1075,8597223194668955984042),(1076,106115489857681),(1078,62264992867876677941059626),(1079,132505379938449),(1081,132506789003383),(1082,599232500440079157037668876488),(1083,131955489423471),(1086,130307631538351),(1087,15772475506),(1088,79172421378096),(1089,15771574391),(1092,1121502422637977753),(1093,109411071762566),(1094,12886081569),(1095,9224430497679931949226),(1096,132506923163790),(1098,64878568546363),(1099,837770698042949747),(1100,130303940485286),(1101,114912791191690),(1102,74962293209700666021634215),(1107,932341891634380939),(1108,75264635363083714307678358),(1109,792729752087707787),(1111,1085473625417834557),(1112,1085473625619234991),(1113,8117436688325892325524),(1114,66800715464475091397607563),(1115,56826413423919739052351627),(1117,106115422945455),(1119,932345739992227975),(1120,16443654355),(1123,97311141617696),(1124,9224241334949502116010),(1125,9224286370945775779996),(1126,292766965087797280),(1127,35738087784480),(1128,1121528813869990059),(1129,9187523499831867146419),(1130,126456052375695),(1131,1085489020795486384),(1134,66528171532347),(1135,137454725710001),(1137,1117019163908300858),(1140,133056342990967),(1141,8228094636420488208523),(1142,1126002722589614219),(1143,122608097312922),(1145,4058576456033222402062),(1147,927827290380312637),(1148,16309141615),(1149,136355684073591),(1150,1121528814205984957),(1151,136905372786877),(1152,136905372631185),(1154,932341341542989959),(1156,1080992568865374270),(1157,128102769434758),(1158,126457662529583),(1159,8228243255208392794269),(1160,9187568551774012317879),(1161,96218677125262),(1162,102816082436238),(1166,131955220938784),(1167,131955220668463),(1170,1040453574210478230),(1172,12953255969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd34227c3390971 0x1a7602a81cb0973 0x69c268890d10d9 0x14e431f88d7031e) (w 0x7c436381d68c7f 0x13642b4871a8d8f 0x51c34e863f0d8e 0xffc1aa83bf078a)) (q (w 0x14f43b182b50396 0xc841ae879d06b6 0xce429c82ed0952 0x158a02ac0550616) (w 0x1c2c32a41cb84e6 0x1f9404c842e84e7 0x6bc24e43ff8662 0x29405880dc8ad3))) (q (q (w 0x1a7611088cc8c7f 0x46a245c48b09b1 0x13d4199411b87f6 0x13d628d871087f7) (w 0x130228dc12510a9 0x43e26b84b3021e 0x140c28386a70a11 0x1c6e29d82028d8f)) (q (w 0x2092395c23b0f3d 0x135407fc0fd01fe 0x1dee37c877a8fbf 0xfae2d983eb09a1) (w 0x12723f0c05509a9 0x1b8c19947f9905a 0x3b4003827b016a 0x2092402c0e701de)))) (q (q (q (w 0xbb425788050462 0x1aec3f0868106ba 0x4ec3d448058fd6 0x15f4118877a8f53) (w 0x20260d487a9100f 0xbb41ae87e1100a 0x2014404888c900b 0x2016176835d0fc2)) (q (w 0x1a6e35d853d0d35 0x1342404c56b0d41 0xfaa100c5b30402 0x2ec30e43eb900a) (w 0xdc0be4805827a 0x8c440dc64d0e76 0x13541f58825900a 0x1a6c02a835d05da))) (q (q (w 0x189c3ce87ca87d7 0x1f2e1f5837505da 0x189c1ad81a30af5 0x20b617683eb06ea) (w 0x1e92419c4210905 0x21cc4194841825e 0x189c1ad82af0c6a 0x16cc17683eb06ea)) (q (w 0x117c31a4833905a 0xabc41986470e82 0x1f2c41687e106b6 0xbb41f583750c4e) (w 0xbb43ef858c87d7 0x1b8435b47cb80aa 0x1f2c26880cb09e2 0x141c1f0835d07d6))))) (q (q (q (q (w 0x15428680550a06 0x3f439d81fa8a1b 0x2340d685a50e7e 0xbb4286822f090e) (w 0x14361ae83eb0f96 0xbb4286869b0d61 0x91c35343eb87d6 0x141c284869905f2)) (q (w 0x19c410c42478a06 0x127c40987928a1b 0x4ec1d481ec893f 0x1be40be877a83db) (w 0x91c11881ed02fb 0x189c36c864883db 0x120a0f6c48703da 0x80423b870b0caa))) (q (q (w 0x8062d9808d0a5a 0x80230ec3270c39 0x1e740f684a9104a 0x1541ae83eb048e) (w 0x66c30241ed85da 0x8a43178371092e 0x142414c85e905ae 0xdec28185070a02)) (q (w 0xccc00885448337 0x806403827b0276 0x14b428e867b075d 0x1094118850c8453) (w 0x1fe2100c20105f2 0x52c0b981a1111a 0xad415b823108ea 0x80419c834d0e32)))) (q (q (q (w 0xe42100c40b0336 0x201c123c27b0276 0x154205819b0402 0xbb41ae81ed07d6) (w 0x1e9408683648337 0x80619c800701de 0xfea1b8c6250cc9 0x109420d802d0402)) (q (w 0x86410d8007017a 0xb640d857d0f86 0xabc15b8083093d 0x106c1ad890f042e) (w 0x440fb84690622 0x14b417683330016 0xdac363880504f6 0x2342d984d100aa))) (q (q (w 0x2c20c85e68017 0xdac3638805011a 0x234016844f00aa 0x66c1b586c70952) (w 0xfac176835d03da 0xdac363823100aa 0x2e1ae83eb00aa 0x14242688197036d)) (q (w 0xb628185070a02 0x179a0dbc8051035 0x5442b54201883a 0xb42be82190436) (w 0x19c4100821886f7 0x6437b82f9016a 0xb40db802d06f6 0x20220dbc02d0462)))))) (q (q (q (q (q (w 0x19c435042018afa 0xccc17c841d0433 0x20141c885e7002e 0xcfc100802d04f6) (w 0x12e401681b7011a 0xbb40f6819b0016 0x2e1f5835d00aa 0x100c073815f0435)) (q (w 0xb611787d704ba 0x154176800b09aa 0x120a005c3eb06ba 0x55c003419b847a) (w 0x2c2cd86c2836f 0x18a417c821883db 0x15426a81ed037a 0xb4176800b06ea))) (q (q (w 0xfac1ae805509aa 0x238c3e0400b85da 0x2c17683550942 0xaa42d0402d80aa) (w 0x166c38d41ed856a 0x67c11788208403 0xc4438784990402 0xd540f6835b060a)) (q (w 0x2c1ae82ed02b2 0x24341014201805a 0xc1418586628407 0x139410184d08433) (w 0xbb400583550402 0x1fac1db860a8407 0x186c07e81250436 0x1ebc046835b0c4e)))) (q (q (q (w 0xd74101822f0926 0xd543ce8201005a 0x1c6a101c2ed0016 0x2c1aa820309d2) (w 0x1c9a100c20105da 0xdee1ad82038552 0xdec18283110e1d 0xb4100800b06f7)) (q (w 0x135c290870a805b 0x1a3c1b7420189be 0xc4421581c101fe 0x7b41ad83050626) (w 0x8f432f40ff82b2 0x8f43844313921a 0x3fc268890d075f 0xd5425484d506ba))) (q (q (w 0x3fe02a800b05da 0xd6c38c83110c25 0x80418943b78f3a 0xedc0f6808d09a2) (w 0xb402a84d501fe 0x12a4176800b06aa 0x141433584f081ff 0x2c1aa80550942)) (q (w 0x169202ac23d05da 0xeda07ec70101fa 0x3fc02a80fd0406 0x2c1aa802d06ba) (w 0xdec3f0402d85da 0x1272005c02d0016 0x1932016c4c10226 0x21d202ac73b006e))))) (q (q (q (q (w 0x3f600586630432 0x3fe22284490a6d 0x3fc27e844109fd 0x148c1f0853081ff) (w 0x1c603881dc8227 0x7b62b9839b08b5 0x10b2100c6b50919 0x6b438b42038e6e)) (q (w 0xbb61e7867e8433 0xc5c21680930151 0x13743ac84d48153 0x3a4103431389b2) (w 0x61c46a8188840f 0xdee008857086ab 0xede1b087570cad 0x40a1f5c8c10cdd))) (q (q (w 0xd0413043fb807e 0x213c2684261867a 0x1cac12481df031e 0xc1c18042498496) (w 0xcf61bc83908497 0xb3a1a0c1fd0fdd 0x2e42de440380b2 0xd8405d878e889f)) (q (w 0x145c1b0833088b7 0x125e0b7810688eb 0x249224cc3cf10c9 0x14f4072449f86c2) (w 0x14f404544a18206 0xf5c24144a981ba 0x131602c84c48973 0x22a272c0051155)))) (q (q (q (w 0x13a6025810301a2 0x2452278c0670bfd 0xe5c00344fd80ae 0x1406482865289ff) (w 0x143624281bb0b11 0x103228bc7bf05a1 0x1fc43d8440d8afa 0xb4c15e45238346)) (q (w 0xafe16982be8a6f 0xefe1df82a70d05 0x1fba2b8c1a31045 0x53c4894589816e) (w 0x16ce0cf818a8b37 0x1cea2dec2e90809 0xff443345e788de 0x16c00f80888c17))) (q (q (w 0x18be05281028c4f 0x232232fc22f0435 0x15c2332c14b045a 0x2840e2467b91fe) (w 0x1a3e09d89048cff 0xd620c1c183059d 0x64a1acc47b0756 0x15943e043ab83e2)) (q (w 0x1a6e224871088f7 0x21622bfc1f10afd 0x22ec0cf814b045a 0x111c27046a1890a) (w 0xa7c0ad83c68d63 0x1b0e04b87528d6b 0x93a363c12110c5 0xa3c304424f813a))))))) (q (q (q (q (q (q (w 0x37a147c0db01be 0x402039c0e100e6 0x23419a460981da 0x1b8629e88d68db3) (w 0x1a446086871221 0x1cfc45d88030356 0x1be60e781bd0d22 0x1c04191833d1221)) (q (w 0x200c0d580650062 0x74c0de873f1176 0xcf637c81cf0022 0x135c260882b09b9) (w 0x16242d0812f0f4a 0x7b40b3816b09be 0xa40188035109e 0xa341be458980ae))) (q (q (w 0x6f424083a504ca 0x16242cc81cf051b 0x74c0e781bb037a 0x8922c4c33d02ae) (w 0x6ac12f45a18176 0x4343a584770df3 0x136439a84de8e03 0x65c302470989ba)) (q (w 0x137c31283f08e1f 0x1c6e153888e8c4b 0x5442cc87fd09a1 0x74c0f684db0d62) (w 0x6f402881cf0b42 0x8ee11d84d683db 0x16840ab81d30319 0x13442c4c5a10b12)))) (q (q (q (w 0x29c062837c8e6b 0x2234077803f0202 0x43412d8701022e 0xe4212dc1cf0b42) (w 0x122c312437d8656 0x6f42408393123e 0x189639a81cf03da 0x247c26f848b07e1)) (q (w 0xe41e283c90726 0x1894238815d0436 0x73c2d081bd0902 0x11a20aec1ed0e6a) (w 0x1e12125c7730496 0x8b40f683f1822e 0x82c106848902ba 0x135a0aec15d0412))) (q (q (w 0x143a105c4df0e56 0x45a244c51f0f3e 0xdc426b451f91da 0x22321b8c4df09b2) (w 0x1682312c10d0102 0x96c10682090a3e 0xde212dc10d0afe 0x147e3fb8607053e)) (q (w 0x5740f681bd051a 0x73c0e985a1067a 0x1ac42a68366851b 0x74c02c84830fee) (w 0xde4028825b0b42 0x57437f84ed037a 0x187a12dc1ed0b12 0x14cc2978511032e))))) (q (q (q (q (w 0x12041c984830d62 0xa3402884d1039e 0x162437f84ed037a 0x74c12d851f03da) (w 0xd840de815d0b42 0x104145415d82ba 0x1a8412240418002 0x5660ac8814832f)) (q (w 0x7b624287b70015 0x7bc12f81a50229 0x4342c68761021a 0x65e0cb84d483df) (w 0x4e40e6814f0fcd 0x67c24285b30312 0x23a444e890884b7 0x4e40b2814f04b6))) (q (q (w 0x17fc2d9818904b2 0xdda12dc19f09c6 0x159416383c706ae 0x121409c81850a76) (w 0x61c0a785a88517 0xa2e0cf87110516 0x1014176887d097d 0xa3624282c5058e)) (q (w 0x16b42d781390fd9 0x67c1458483051a 0xafa145c53904b6 0x137420284d90532) (w 0x12b4441887d06c2 0x1772146c47d033e 0x13740c3836b028e 0x137c44181391076)))) (q (q (q (w 0x138c145828d095a 0x14e412d8053033e 0x10142554197832e 0x12ac1b4425b85a6) (w 0x5bc0cf82c08517 0xb142028600851b 0x17fc0f78187051a 0x1c3410f816102de)) (q (w 0x65e0cb819f03e2 0xe5c42841ef848a 0xd3c0fb428d8b1e 0x240421c86ad0ae6) (w 0x80e22e8202857f 0x64a160c197090d 0x105c16042c783de 0x75c45487ef0cea))) (q (q (w 0x1fca160c19303e2 0x96442685ff00c2 0x13640cf819303e2 0xa9c16742c18582) (w 0xb0412242ed85a2 0xd442ec86908583 0x5bc20286f105c2 0x97c2d1819307e6)) (q (w 0x91426c81a70756 0xe920c9c1ef0582 0x5740ed41ef870a 0x17cc2dc84ba8583) (w 0x9d434382fb067b 0xbfc05c8336869f 0x4c3e340b984ea 0xeae0b085e486af)))))) (q (q (q (q (q (w 0x14be23786c3000d 0x82e26b85210415 0x7521d5c3ab0bcd 0xb426b41d58582) (w 0x1562378054805b 0x14ba160c4710f59 0x11bc0be405580aa 0x72e13181ca82fb)) (q (w 0x159a297c85702b1 0x14e40bc4533869a 0x11d6050847482f3 0xbba274c12109d1) (w 0x764320453984ca 0x80e231820283b3 0xf0a1a7c361069d 0xd442984010706))) (q (q (w 0x53c0c383cf0f62 0x1134075453b8346 0x113604c847481d7 0xeea23ac2670a71) (w 0x9d40ec43bb8342 0x8ee11d848883b3 0x134a072c12d01c9 0xb9c3e944898bfa)) (q (w 0x159e091874e8a73 0x10122bfc4190659 0x1f5426843d387a6 0x7be14181ee8b13) (w 0x1fbc3f182110f75 0xb1c0f8813906da 0x9140cf884c8423 0x1c16381f103b6)))) (q (q (q (w 0x7c431d81db0132 0x1fcc0eb45a1858e 0x4dc2438675082e 0x8440f885a110b6) (w 0x65e1638245032e 0x8460c982bb1239 0x65c20bc0570b15 0x7c433482450422)) (q (w 0x14cc0944197858e 0x101403b807505ea 0xaec1f985ff02de 0x69c12f85a30326) (w 0xb1c0f880cb09a2 0x81426a40cb832e 0x6cc097810301ce 0x15ec065808d0cce))) (q (q (w 0x234055886f04d2 0x87c2e28439090e 0x5bc0b3840502da 0x199c0e381bf046a) (w 0x109a0c9c0cb11fe 0xc402041978632 0xbc4187810301ee 0x5b40b3826906a2)) (q (w 0x59c2de82eb0a7a 0x32c086888d02de 0x5bc0b3840506ca 0x199c0e381bf046a) (w 0x11a419c80cb11fe 0xd8a020c3a10326 0x6ec0ae824b09ee 0x23fc0ea884b0e82))))) (q (q (q (q (w 0x59c20282d30082 0x100447f866702de 0x65a020c16f02ce 0x23fc2ab885306ea) (w 0x121c200845d02c2 0x64e0b78167080a 0xbd4215805702ed 0x121c16281930606)) (q (w 0x59c200845d080a 0x23fc3f4417782de 0x59c0b08187026e 0x74c0df84230ca6) (w 0x121423683750406 0x4dc20088ff02ee 0x1040b087b1030e 0x10120bbc16702de))) (q (q (w 0x21bc03341938be6 0x6ee0e9842e832f 0x4dc2348439032d 0x6ee0dd8332832f) (w 0x12140dd83270dd9 0x121c20a86628377 0x14ec1ba84690376 0x10e42ba8193032e)) (q (w 0x1ba447f817708d2 0x5843d88187026e 0x59c0b78041080a 0x11bc28684fe82ef) (w 0x4dc0bb863d037a 0x1040b38161030e 0x5de09787cc8083 0x2a20c9c3610625)))) (q (q (q (w 0x2a61ba82fb0872 0x17b424e874d1202 0xd9c26f82d305b2 0x8ac1b283390e16) (w 0x14426c80cb09ae 0xd843b081ed0c9e 0x1a120cbc4b30982 0x8620ddc4d300a2)) (q (w 0x6b431885c70152 0x1c2c1b384df05a6 0x13640cb81bb09ae 0xd843b081ed0c9e) (w 0xd9419c84b30982 0x16d40c440a98ec2 0x226c1e241978bee 0x53c29d81a3080a))) (q (q (w 0xf3433e41bb879e 0xd8447c41c79022 0x80e1e7868283e3 0x1832108c08d0151) (w 0x12cc27184d503d6 0x434082810e848b 0x97e32784b28497 0xccc00a801b0a89)) (q (w 0x51424642bb816a 0x1442568482858b 0x12143b581f1058f 0x205c0d186f285d7) (w 0x1dac2fc8139000e 0xbac0468247090a 0x19c0fc8072861f 0x18d43c243518f76)))))))) (q (q (q (q (q (q (q (w 0x37c011810d00fa 0xd441c2882901c2 0x1f9400280990666 0xd840468247061e) (w 0x1dac35287a704ca 0x121417d8427062a 0x124084407d85d6 0x1b1410f833b061f)) (q (w 0x12bc0cd851908f2 0x7b41b087e5059a 0xc54218876b03e2 0x11dc24282fb084e) (w 0xac085431580fa 0xd02079c0f701e6 0x138a1a0c13906fa 0x44426a822308fe))) (q (q (w 0xd04241847709a2 0x144175876b03e2 0x1f6242831500fa 0x1a8c20387d10b65) (w 0x32c3a582f500ce 0x1abc0544315833e 0xc561b083150683 0x1bcc0d685f104b1)) (q (w 0x1dac18a81fb027e 0xc17584270862 0x1f9404c8333000a 0xbec352807d0196) (w 0x215218ac4850f4e 0x161a1a8c1270be2 0x594200848304e6 0x19c2d98189070a)))) (q (q (q (w 0x32c11e8351022a 0x2343ee808d033e 0x1404c8333062a 0x1f406587e50006) (w 0x1dac3d381f106c2 0xbec21384310d4a 0x66a03ec2eb090a 0x8ac28c419b837a)) (q (w 0x20840be819f0676 0x12140cd8479043e 0x15ac0ab81bd03e2 0x109c218876b048e) (w 0x1a9403e82eb05f6 0x8bc30d4157890a 0x5f608684770ec2 0x9ec1c880170665))) (q (q (w 0x15ac19f80a88337 0x55c046819b04e7 0x1e9c35282eb00fa 0xcca03ec48505f6) (w 0x19e20abc42708ba 0x3ec27e819b8046 0x1c8c2b5832b067e 0xd34373808d0712)) (q (w 0x3ec01180e485d7 0x23445d833f09fa 0x109c175845f000e 0x9cc1a686e70382) (w 0x1a4c0cd40e5890a 0x15ac332833f09fa 0x1b9c1a680e5064e 0x9cc046807d090a))))) (q (q (q (q (w 0x20a422b864881cb 0x13f43328693025a 0x1f4242833f0402 0x394139856b011a) (w 0x124118810881cb 0xe4c439870881f7 0x1441c482950906 0xd840de80e504f6)) (q (w 0x19c447740e583e2 0x394242842f05f2 0x66e40684d481cb 0x63c139c1a1111a) (w 0x136434c837e85d7 0xd84242842f05f2 0x4440468244862b 0x73418c846909a2))) (q (q (w 0x70c1c881390d1a 0x39418a832505fe 0x117c19581da848b 0x11aa195c38b0722) (w 0xe2219dc31f070a 0x73419d815782ae 0x1214213832b03a6 0x109c18a807d087e)) (q (w 0x55a195c485048a 0x8cc0544157890a 0x614037817286a3 0x424054406f80ce) (w 0x1bc0c4816306c7 0xd8a037c36103da 0xd4412e806f02e2 0x4fc0f681f7033e)))) (q (q (q (w 0x42409084f080df 0x1c8c1f8804f0f9a 0x4fc0f6836100de 0x4fc1c2833b0ade) (w 0x40c054406f863e 0x13403982b900ee 0x7b442f87bb00ce 0xdc2026c361054a)) (q (w 0x134268823f1166 0x117c14a81ed06c2 0xc7c037838b0736 0x1924373826902ae) (w 0x1416680930132 0x109c19587e50006 0x12140728315048a 0x13d4284404d80fa))) (q (q (w 0x1ce0a7835480df 0x1cc242815f0b69 0x39619c828a8133 0x4fe17f844d085d) (w 0xd8a04cc04d0131 0xc22981578156 0x8fe046807d03da 0x21409f874b01c9)) (q (w 0x8fc0368025000e 0x5941df868304c6 0x57c0b0815502c6 0x234026848502a6) (w 0x5bc0ab402586c2 0xf0400285f5005e 0x23401285c3078e 0xd8403e81ed0132)))))) (q (q (q (q (q (w 0x5bc1b14099890a 0xf1c1e085f5005e 0x23405580250b86 0x17e403e81ed06c2) (w 0x170a012c099090a 0x1214012814f032e 0x71c101402586c2 0x961b08485004a)) (q (w 0x26608680f30495 0xdc2072c61d0c51 0x32c012813f86c2 0x205c3d0818a82ab) (w 0x1184199815509a2 0x17e403e84270c92 0x64a0aac1db090a 0x3dc02d815782ee))) (q (q (w 0x7b440b818b000e 0x32c1b841778196 0x7cc055817709a2 0x17e4012807d06c2) (w 0x5de07281db090a 0xbcc0cbc2930ab5 0x16c0b18009038f 0x61c44c82a5000e)) (q (w 0xe8c04688170316 0xc64192817703fa 0x1f40f6836102aa 0x17e40658025009a) (w 0x2320aac1db090a 0x5de0fe85c11132 0x5840b181090625 0x80e40b818701ee)))) (q (q (q (w 0x55e06581ed02ad 0x64c3e685ef01e5 0x444480888d025e 0x7cc055820309a2) (w 0x7b41b0815502ee 0x17e4012804d00fa 0x3940658051090a 0x64a0aac1db03be)) (q (w 0x93408841778216 0x5da088c05109a2 0x26408881a1025e 0x63c06581ed0156) (w 0x3da04cc16702d2 0x9cc04641118062 0x77c0aa818f0132 0x32c012807d03b6))) (q (q (w 0x26607284850bf2 0x634480837109a1 0x3dc01b8111025e 0x55606581090216) (w 0x11409780f70f99 0x82c26840458092 0x1040b38161030e 0xd840228155043e)) (q (w 0x394065802503da 0x10bc0e785f90156 0x121403e83270c92 0x2dc0548099016e) (w 0xc9c21740418132 0x1ffa04cc48503a6 0xd342bc8291083a 0x10fc0f98533094a))))) (q (q (q (q (w 0x264026807d06c2 0x396020808d026e 0x4b403d814d0f15 0x73418c80df01c2) (w 0x3942148427000e 0x2b4054808d026e 0x12142fc80cb00fa 0x247203dc0410132)) (q (w 0x1aa2056c1a1111a 0x1f6c24140e1895a 0x164426e805101c2 0x7c41b08429039a) (w 0x1042428025009a 0x1074322833281c3 0x7cc252834d0af2 0x23409b80e1087e))) (q (q (w 0x264026807d06c2 0x4442ff40e18082 0x3da072c10b0f9a 0x17fc0c48109029a) (w 0x4bc42280450342 0x32c022813701ca 0x55c480837081cb 0x394268814308a6)) (q (w 0x9402681ed06c2 0x2ac03d80410196 0x12142fc807d01c2 0x5bc2e08370825b) (w 0x50c229810902ce 0x32c02280e509a2 0x1ec07080ab025a 0x13403e81ed06c2)))) (q (q (q (w 0x10424285f9004a 0x13442008370808b 0x193409b816502be 0x32c19f8231000e) (w 0xb741cb814280f7 0x75c22f807b01e2 0x191c0de83ab087e 0x17e40208099008a)) (q (w 0x13403e8361090a 0x1c2c2874041804a 0x11a40ef824d0a2a 0x8f438c8333083a) (w 0xa4a022c361111a 0x11432483a30632 0x85c17982b904d2 0x15c40c7816902d6))) (q (q (w 0x1994411814b122a 0x17fc0f68361090a 0x5ac0d081c680f7 0x1b7c040409982d2) (w 0x58c0cb82d305e6 0x148c04c835502ca 0x247204cc1ed06c2 0x17fc22f83d50c4a)) (q (w 0xa241aa8163010a 0x1f9418c8099074a 0x1ccc21f8003090a 0x4152801700f6) (w 0x940a0801b06c2 0x514006801300fa 0xf54056804d0082 0x1f9418c809908be))))))) (q (q (q (q (q (q (w 0x1ccc21f8003090a 0xd8400082a500f6 0x9400b800d0036 0x51400985ff00fa) (w 0x38602680410282 0x264070823d018d 0xa9403d87e50632 0x5c00680130036)) (q (w 0x5040a280010006 0x1f40f88361090a 0x360208025009a 0x44200dc7bb09a1) (w 0xd4152407b859a 0x31e01281928133 0x67c0c3816104b1 0x2182070c08d03ea))) (q (q (w 0x3963a5806f0e16 0x31c357874b06cd 0x104399843f01c2 0x864169800d00fa) (w 0x1abc02681f101ca 0x1ccc21f80e1018e 0x396006807d0082 0x4b6001800500cd)) (q (w 0xbfc0848093085d 0x16c0c3884502c2 0x1ec0f681a10092 0x68c48e407b890a) (w 0x343dd807b111a 0x50e1b080c701ca 0xd9c16987550955 0x1eec03d888d0286)))) (q (q (q (w 0x394063800d06c2 0x2ac04985ba80f7 0x5bc12d83668287 0x1f3416680f302ce) (w 0x7b41b0888d025e 0x2340a180e5018e 0x556242807d00f6 0x39c16686e30fc9)) (q (w 0x8ea0abc4850082 0x43410f806f0e16 0x1240ab87cd0212 0x13440a181551202) (w 0x31c072807b011a 0xd842428733087e 0x13403e81f103da 0x3ec095406f8082))) (q (q (w 0x12e428e407b825e 0x137c1b382d7041e 0x7ec08481291202 0x188c116883102c6) (w 0x7b41b0810d00f6 0x10411e8025009a 0x121403e814300de 0x1ec1b780a880f7)) (q (w 0x121403e814300de 0x21843e784dc80f7 0x136c33584d2818f 0x31a07dc23d01cb) (w 0x1ee03d80e7004a 0x152c0cb80450745 0x5410b82f30572 0x68c03380110012))))) (q (q (q (q (w 0x67c0b481670342 0xa941aa818d031e 0x23442f82010296 0x1214006806f00f6) (w 0x13403e81ed06c2 0x1d2a004c041004a 0x41c08b400d811a 0x9fc1784025821a)) (q (w 0x3c416e82c48083 0x2ac097810a808b 0x1be1b0828a809b 0x13403783390575) (w 0x103444682a104ce 0x6840b488df067e 0x6ec4118665008a 0x7b40e0842506c2))) (q (q (w 0x6f40048375090a 0x2340be825e808b 0x86c0de804500df 0x6f40374045890a) (w 0x161c35386da80df 0xdac03dc4830caa 0x114037857106e6 0x1440de81f106c2)) (q (w 0x2b2022c4850012 0xd8441186650ae2 0x1d34026406f890a 0xa9c1d282ad1196) (w 0x1c641a2834907a2 0x12140fb846908ce 0x214c015889a809b 0x6b41e78173080a)))) (q (q (q (w 0x214c15682a080fb 0x72055c1710056 0x1a40138321063e 0x1c13186af0c26) (w 0xd8401c82a11196 0x9e04684850436 0x4404288130a4d 0xfe41418333017a)) (q (w 0x1c6423286130522 0x9c39388df078a 0x504026807d0156 0x704212836106e6) (w 0x114242821b037a 0x106c03784d1011a 0xdc2013c1ed0012 0x1361b085130682))) (q (q (w 0xd140fb81ad0c71 0x13433785730736 0x234268802706ea 0x106c0de804500de) (w 0x18dc1bf40278012 0x54c1ba836109b2 0x241b58027028e 0x152c232807a804f)) (q (w 0x1c27e82f30572 0x61c04c80130706 0xd84054808d0bfe 0x6f40e0836b03e2) (w 0x5b40b3820900a2 0x8c40f6841b02de 0x1160048375004e 0x1014200860b0421)))))) (q (q (q (q (q (w 0x59c1048375008a 0x24013823102de 0xdcc0398210808b 0x9c1188167008a) (w 0x2a2013c009037a 0x10fc022c333069a 0x98c133842b04fa 0x1c150885105fe)) (q (w 0x8c42e882dd0072 0x12140a98373042e 0x2401388ef06c2 0x61c1c38044809b) (w 0x1c428816705fe 0x8440a58397042e 0xb740268375090a 0x116004802711de))) (q (q (w 0x2340af86390d3d 0xafc33d821705ea 0x121447f839b0d76 0x52c09f84d080d3) (w 0x1a40228231042e 0xdd40138361090a 0x10aa022c009009a 0x1a624284610632)) (q (w 0xbec1cf86af0b99 0x17ec215846501e2 0xa941ba88ef03da 0x58c0b283610b3e) (w 0x1674034822d042e 0x1b0c3bf406f890a 0x1f62428333071e 0x9c413486590571)))) (q (q (q (w 0x106421c845f00fa 0x57c432806900de 0x85c152816502c6 0x1674116808d0b3e) (w 0xd8424280450cca 0x1341ba81ed004e 0x1d3c10b40458012 0x2452034c485045a)) (q (w 0x11dc446808d00b6 0x23bc08680690936 0x10ac3c3833280d3 0x21440c382ff070e) (w 0x85c118816701e2 0x24242814b072e 0x23412f406f91de 0x9c034804500de))) (q (q (w 0x116004804d06ea 0x20142be828d0421 0x9c4778485008a 0x9e004804d06ea) (w 0x3840fa838308d5 0xd1c33b4045869a 0x1c42026c4850632 0x2a402284d50b2a)) (q (w 0xdd4065802703e2 0x1fe426c40458012 0x114119851b00d3 0xdcc039404586c2) (w 0x32c004819f008a 0x6b44328586808b 0x18dc1e482290e22 0x13740a480cb0e72))))) (q (q (q (q (w 0x1be1b5837509aa 0xdcc06581f101f5 0xd8402284d100de 0x116013800903e2) (w 0x434357858d0019 0xe1c1dc8006801b 0xd540c3801300ae 0x7d4046804d0bfe)) (q (w 0x9740b085810196 0x43400681150356 0x340548009008a 0x19742604045808a) (w 0x6cc01384d500fb 0xf140374085808a 0x13c0c482a109a2 0x4b412a816302e2))) (q (q (w 0x1abc08281091166 0x27404980850466 0x121402281c3000a 0x240f881ed06c2) (w 0x1a022c0cb004e 0x1243e2810709ca 0x8ac0f1406f8242 0x1e1426084d7057e)) (q (w 0xdd403487a900de 0x1ea4037408585d6 0x7b4042888d022e 0x11404682eb06ea) (w 0x1be1b08009004e 0x1f3203dc05100f5 0x2c406480c30d96 0x15e423284190666)))) (q (q (q (w 0x23400481ed069a 0xe0c1c3840100f6 0x5840b78235030e 0xd841ba82eb00de) (w 0x9c004836b03e2 0x3ea037c08d008a 0x240f8806f06e6 0x12cc0f0860c80df)) (q (w 0x134c26a807b89ae 0x1be0378045004e 0x122c16c874d0939 0xdd426c836705a6) (w 0x138a042c47706c2 0x17a435584df046e 0x135c259837f0446 0x26623b805109aa))) (q (q (w 0x940344085810a 0x1c0b1816100b6 0x4441758817030e 0x4e42c787bb037e) (w 0x2dc04681ed06c2 0x13413287fe80d3 0x6fc21584a5087e 0x2dc1b0848505fe)) (q (w 0x114037808500d2 0xe9a026c009004e 0x67424e40a98342 0x66c055c4d709be) (w 0xdd40dd888d015b 0x1bc042808d00d2 0xd840048027008a 0x16140c340c7890a))))))))) (q (q (q (q (q (q (q (q (w 0x6fc06381a10152 0x2340348375029e 0x240378045010a 0x2a406340e1804e) (w 0x38441b804d000e 0x2140348375011a 0x24013804500de 0x9e05885428013)) (q (w 0x28a022c54b0c7d 0x3cc082404d8162 0x1be23787b680d3 0x1f8c0ad85010319) (w 0x1fbc1b68139015e 0xc2c29e877c810b 0x12cc0f584e28147 0x31e05286088153))) (q (q (w 0x38602d801f0e79 0x6fc18684610859 0x23ca079c4850ed2 0x1d24268849d0292) (w 0x4ae26b80530cc2 0xdd421780f30c2d 0x1da40df82ff0172 0xf8c09540f38012)) (q (w 0x1354121866109a2 0x32c31e80f309ae 0x1c7a095c4dd0012 0x1c92051c39b0146) (w 0x101a097c0b703e6 0x154c12e413f8bc2 0x93c10b414189c6 0xd415c41438436)))) (q (q (q (w 0xb3c01a8656828f 0x20d20a9c5550b06 0x1c820aac0030012 0x2424341578816) (w 0x2194158863082c7 0x6fc04b858e82cb 0xdcc23682cc82db 0xbec1a3833082e3)) (q (w 0x2424941778012 0x63614f87b282fb 0x11da0c9c65704ea 0xe6c3b841978196) (w 0x1bdc0ec855e8337 0x4f400083610d7a 0x442f5413d8336 0x1dbc09587728337))) (q (q (w 0x9dc2e7879b0e32 0xc1b0845b0176 0xb8438c845a8257 0xce422d412b8256) (w 0x4f4095854d06d2 0x75c1d288d2833b 0x13bc02886ce8383 0x173c1a481c10256)) (q (w 0x1ac4037845b0176 0x6740ba812b027a 0x4ac0ba80510ce6 0x2ec3cd406f827a) (w 0xb3a037c06f00ba 0x9dc2e5801d00fe 0x62c1b0845b0176 0x18e0958063026e))))) (q (q (q (q (w 0x18e031806f09a1 0xce429c835f0945 0x145422d80bb0fea 0x18e09580cb00c6) (w 0x18c0cb834d08b5 0x1be42586d880c7 0xa74021872f0079 0x1f02021c0590c86)) (q (w 0xf64335407f87d2 0x13240c984c68177 0xf5c1ec83db0996 0x132424f8361016a) (w 0xf6c1ec84c3098e 0xce4258848307ba 0x120a095c4cf0882 0x133c220812b07da))) (q (q (w 0x4f630a84de8257 0x10aa0c9c7ab09bd 0xe720cbc1c30d2a 0x18d4134827f0afe) (w 0x1c64356866f0012 0x121a0cec39b02ca 0x19bc0d186cd0826 0x112404c84e08383)) (q (w 0x7041a681ad03fe 0x11242708009033a 0xff40c140998392 0x60e13a87430fee) (w 0x266222809909c5 0x1fec3ae80170f35 0xbb4134419d8fee 0x112c04c84da8383)))) (q (q (q (w 0xd1417d86628133 0x136a0e3c00904ca 0xa7c00341cd8896 0x58e0b184e083a7) (w 0xbc20e0c2750381 0xde433687810586 0xd543d8867b08de 0xb0c02041d98296)) (q (w 0x50c23783790712 0x1dc0ec81fb0246 0x22ec11687b106aa 0x101c158814b0da6) (w 0x22da020c0cb0802 0x1ec40098067025a 0x32c0a5822d030e 0x32406b849e8287))) (q (q (w 0x32c0a588bb06aa 0x168a064c1430da2 0x32c094822f03f6 0x52c1aa40c98192) (w 0x32c064839b0253 0xe6c1aa40c98082 0x49c065814b03f6 0x22c402086d30192)) (q (w 0x3261e785bc8083 0xfba08ec11d0a49 0x69c02041278686 0xb4401d85168083) (w 0x76609c87308287 0x78609b813901d5 0x7f20f5c0cb09ad 0x2be0658007015e)))))) (q (q (q (q (q (w 0x13820f6c1a3109d 0x112444a41f18926 0x7fe23784e083fb 0x1382100c1b10b79) (w 0x6d412b417d82fa 0x5560aa84e08407 0x1d82104c521096d 0x4640c9400d801a)) (q (w 0x12cc26b849d09aa 0x64e1ed83f68233 0x138a105c0510d91 0x10ac270420f8d12) (w 0x86621684e08423 0x138210dc46d09c1 0x102c21e422986e6 0x8ee2b584e0846b))) (q (q (w 0x138211ec40b06f1 0x107c270423f884a 0x71620581c48487 0x1382122c40b0601) (w 0xbfc270424b85f6 0x9562058472849f 0x10ea0dec1bd09c1 0x10e427042578816)) (q (w 0x6fe0df84e084b7 0x183a12fc40b06ed 0x102c36e42738816 0xa2e205871e8507) (w 0x19b2146c40b0e05 0x102c03542918816 0xa4e205871280d7 0x138214ac40b0e39)))) (q (q (q (w 0x193427042a19016 0xab63f284e0854f 0x138215dc2db09c1 0x23e427042bf8f2e) (w 0xb1620588fa8587 0xdea120c40b0481 0x102c2af42cd8816 0xb6e205862085af)) (q (w 0x138207fc40b01fd 0xffc270400b8016 0xbae205865a85bb 0x1382176c40b07d5) (w 0x102c39642f18bca 0xbee205887485e7 0x120217fc40b1181 0xd3c27043018816))) (q (q (w 0x15602a84e08617 0x147a186c40b0ee5 0xd5c27043138816 0x2e605c84e0862b) (w 0x1382004c00909c1 0x102c05140f381e6 0x5c60b884e08147 0x13820cbc19709c1)) (q (w 0x5b4270417782ee 0xc66205867e82db 0x1f020e3c1c709c1 0x6e4241431f87c2) (w 0xcc417e82728643 0x140c1f0850685fb 0xc9e07f8482864b 0x2342195c1df115d))))) (q (q (q (q (w 0x13420bfc80f02fe 0x3dc083433b87c6 0xf5c27d433f8f8a 0x344041434189f2) (w 0xd3e086858c81a3 0x229a1a8c0ff0015 0x1443604355829a 0x58e0ff816286af)) (q (w 0x22321afc22f04b9 0x12ec05643638e8e 0xca43b387950496 0x1442688007006a) (w 0x32c26b849d023e 0x26c330836109b6 0x174c14143698022 0x474271827505da))) (q (q (w 0xd42c1849d0e0a 0xc7426884d7000e 0x19841b4801106c2 0x2b208ec0cb0136) (w 0xc7408e87950616 0x32c26b811f06d2 0x441b08007093a 0x1ddc189411d8136)) (q (w 0x19bc17b8059023f 0x110426d84e30ea2 0x184a17bc361088e 0xc2e02c811f823e) (w 0x49e27180a9024d 0x49c185811d023d 0x1c1426b805109be 0xbdc05b80cb08ee)))) (q (q (q (w 0x994133824b060e 0xc7404d845b000e 0x47432c82ce823f 0x32c23b832906c2) (w 0xba4201411d816e 0x1c1948361023a 0x47c04d831d08b6 0x49e1b0833c823f)) (q (w 0x4641b082e70805 0xec01c824505e2 0x47c09380b70196 0x26c18e845b000e) (w 0xb9c16541198652 0x46408e826580b2 0x116c1948007023e 0x1ae208cc09b063a))) (q (q (w 0x4841fd411d83a6 0x137c16f813c823f 0x66a0e9c4dd093a 0x46405e874b0cb2) (w 0x40a0cdc3610136 0x196416442cb8246 0xb261b08007053e 0xb4401880290595)) (q (w 0x223408a8007053e 0x26c0cd80b50592 0x5f414183050612 0xa61b0831d0652) (w 0xef448287f70ce5 0x121c22480510546 0x1f4c174801105a2 0x26c01486fd017a))))))) (q (q (q (q (q (q (w 0x99c3c6811909a6 0xd8418e83290506 0xd84014874502fa 0x46407240118652) (w 0xa60288011097e 0x1e341db862d0381 0xd84194831d02a6 0x223410e80ac81cb)) (q (w 0x8fc24185930e46 0xe414487430486 0x14430381c10076 0x92c17385f306c2) (w 0xe3c1c983f68337 0x198426881990b12 0x405e819b00a6 0xb9c2d484df01ca))) (q (q (w 0x26c028824b0be6 0xb4c008811909a6 0xa4194831d02a6 0x4f426e40e586c2) (w 0x60c453413d85a6 0x1fec3308143027a 0xe243ec80170726 0x54c072823d0fee)) (q (w 0xd8408c809b0052 0x460088329063a 0xa7401785a704d1 0x5e173805904ca) (w 0x207a014c1e309ad 0x1ed204dc22f0ace 0x40658687029a 0x1562072c0610022)))) (q (q (q (w 0x4661b08323068e 0xc82072c06101ca 0xc429f413d8196 0x6ac080810b035a) (w 0x18cc12e80c302d2 0xdd410c414d8246 0x70c09e81538436 0x8cc0a6413d8196)) (q (w 0x32c00080bd06c2 0xc4405382ca829b 0xcb4136813d04d2 0x1441b080cb0136) (w 0xc8416e409b8d0e 0xe41b0809b0cbe 0x47401d802f053a 0x14405e80e509a2))) (q (q (w 0x1a1c0a6829f06ea 0xbe06580010022 0x15b42758321032d 0xb2c250822f0b06) (w 0x14409180cb0202 0x46201cc047053a 0xd1c09380390062 0x33c1a680cd0a96)) (q (w 0x3940178323018a 0x32c00080bd0022 0xe6122800a805f 0x405e81230c31) (w 0x22d4083403b8196 0x30c3594047808e 0x32c00080bd0076 0x13440cf81888077))))) (q (q (q (q (w 0xc401b87c1123e 0x1a201bc02f0076 0x48c06181f506a2 0xbc01d823301de) (w 0xdc0658001017a 0x405e82330c66 0x2f409185a50196 0xe2017c0cb0002)) (q (w 0x6b41e9403784ce 0xee04c87108073 0x134419d83e70121 0x26e0a982108123) (w 0x160c20282ab0a95 0x4424f40c38ea2 0x112400440118d0e 0x33e38c8010818b))) (q (q (w 0x69c24c40e58eda 0x49e1b08180823b 0x4f6008853d0b05 0x13ca0a6c6fb0a51) (w 0x8f2062c0c503d6 0xa9a0a9c1ff08e2 0x9b40aa41818462 0xa020aac24f066e)) (q (w 0x5320cbc35b060a 0xecc3e0414d88e2 0x66e0d187168333 0x181a0e1c4210f81) (w 0x9d43bc41e38f7e 0x159c17981628423 0x1f0210cc0cb045e 0x864238819f09da)))) (q (q (q (w 0x2224117865504ba 0x121a10cc0cb0246 0x93c026421d84aa 0x5ee028817a809b) (w 0x18aa117c0510499 0x144355424380a2 0x9560288550849b 0x922132c05107dd)) (q (w 0x1442a7424980a2 0xa2602886b68503 0x4aa05dc0510175 0x144193412b80a2) (w 0xa9e02886d48547 0x1f02028c0510d15 0x1401742ab8a5a 0xb26238882e805f))) (q (q (w 0x60a05cc3610171 0xf841d6418386c2 0x4418686408597 0xb762d487c0859f) (w 0x1afa16fc35709a5 0x8fe0048375047e 0x6f4150805503ad 0x6f60c7822e80ab)) (q (w 0x1f020ebc5970f81 0x16b43e042a187ca 0x47410f870685e3 0x165c2d685af0dca) (w 0x6940c5805f0586 0x165c11986e485ef 0x2fc09d83ba860b 0x137a183c30500be)))))) (q (q (q (q (q (w 0x136c25f83d90192 0x69417b8305060e 0x43423b874b0ec2 0x79409f40c9817e) (w 0x134c31885e309c6 0x136c06582e90362 0x2443a584d909be 0xfa405f847d08ee)) (q (w 0x32426883e707ba 0xf741a784d08123 0x134205fc6f509be 0x2fc08a40c98fba) (w 0xab209fc88d017f 0x175400341a58452 0x720d8c50b05d2 0x1c00f813b016a))) (q (q (w 0x2441048275031a 0x6c426f83dd09a2 0x7609f8749027e 0x137c0d483a7000d) (w 0xfa4268813f07b6 0x6a43d4801d09b2 0xfa41ed84d109be 0x7609f801d09b2)) (q (w 0xd3405b81f301bd 0x1d6c2ed84e309a6 0x6cc15d4091821a 0x1374048821b040a) (w 0x45c23b80a70bd2 0x314388409189aa 0x135404882230b7e 0x134a048c3db08ee)))) (q (q (q (w 0xfc00340c58d36 0x11dc08680870c4e 0x4ee4468847022e 0x134a09fc3e5054d) (w 0x15a4245418d80e2 0x13420d8c4d905b2 0x6ec26842058fde 0x13642d7859707d2)) (q (w 0xd840d883668413 0x59438c866e8363 0xb4c318848a8453 0x138c22384db06ce) (w 0xd8400481b10486 0xd8424282090f82 0x8260d184d08363 0xab60d0819f1119))) (q (q (w 0xaee0468485107d 0x223400381a101c1 0x386046810d022e 0x384065874f05e5) (w 0x6c4004810d090a 0x103c08a42bb8576 0x43415d88eb022e 0x97215dc08d0362)) (q (w 0x223216cc10d055a 0x6c404682d90342 0xbde10584de85e7 0xb644468049022d) (w 0x7e2182c1b1011a 0x9f426f858f0516 0xd6c14783330122 0xd8426c80090a96))))) (q (q (q (q (w 0x27404f80e70006 0x2c425480210ac2 0xcfc44680a505e6 0x38408682bb060a) (w 0x6c404682d9022e 0xf6c34d818c8123 0x5cc04384df030a 0x24415a82af0af6)) (q (w 0xc142b0833f013a 0x43400480e1014a 0x223408b836109b2 0xaec04682d909aa) (w 0x9a2048c2f30362 0x941578021014e 0x139409d86250202 0x244002803f00ae))) (q (q (w 0xb6408b888d05e6 0x24604681b1021a 0x15c04881610311 0x68404681b1111a) (w 0x4ee04681b1111a 0x4520b9c5db09a5 0x6c409d8233082e 0x135209dc091011a)) (q (w 0x87c36882330406 0xab406584d3021a 0x1f2417b4185811a 0x17fc0b7844100ea) (w 0x9c06f834d09c6 0x43407080b1014a 0x45c26c813b011a 0x240488185111a)))) (q (q (q (w 0x1372013c1b106c2 0xf6c1f084df0376 0x24121807589b2 0x2462428361011a) (w 0x24427181f305bd 0x1214046802700ea 0x11da004c3610012 0x2600481b1001a)) (q (w 0x4aa006c5930f81 0xe540c94027903a 0x236004848680eb 0x6ac11984371251) (w 0x38608688688123 0x1f0426f85bd0585 0x23410d84dd0bd2 0x103c0b784d5103a))) (q (q (w 0x7d4128859309c6 0x24a406584d3021a 0x24426080e1043e 0x24408686f88123) (w 0xee01d84d48123 0x38638a81190021 0x24a4058802f000d 0x45208cc091022a)) (q (w 0x5a41af412b8466 0x222c197413b88a6 0x1c04f804f008a 0x414085802b0276) (w 0x454494810d0012 0x24408a82330122 0xd2c14283348057 0x24449480230012)))))))) (q (q (q (q (q (q (w 0x190c03240238232 0x4ac12e404f8a7e 0x13a082c10d0122 0x90c005404f8012) (w 0x6b405f82d9009e 0x138c15b8101020a 0xd2c2a5853d0ec6 0x36c06e81f50256)) (q (w 0x24a408681190046 0x8e0158091022a 0x86427183dd0511 0x40426884531112) (w 0x134c0b4819f035a 0x45408682330196 0x97449480230122 0x24408681150466))) (q (q (w 0xae14484d28047 0x38c19a800f1215 0xbc3d1400f8012 0xd340fa8723001e) (w 0x24a401180a5021a 0x134a007c091022a 0x2fc00780cb001a 0x24166400f8122)) (q (w 0x13e0e687c08047 0x20604482b30101 0x22c044c167020d 0x7c3ab80828123) (w 0x3c446810d0012 0x223205fc00f08ee 0x45c00780bf0092 0x3dc04840bf801e)))) (q (q (q (w 0x20c0018001062a 0x223408b804b021a 0x1b5c16680370056 0xd3427180030012) (w 0x136402d84d107d2 0x43400f808300ba 0x223408b854b0096 0x3c23b80bf001e)) (q (w 0x176007888c80b7 0x3c02e801f08ed 0x9140ff833e803f 0x181438d84dc8123) (w 0xb4c00180010122 0x57c0c782b30032 0x72c134808102ce 0x29c43784df0eae))) (q (q (w 0x11dc00f80b501ba 0x2234004805b022e 0x9a401b810d001e 0xc00481cb0032) (w 0x2d406e80a705ce 0x45c23b801f021a 0x6602d800f111a 0x20426d818f00e9)) (q (w 0xb4c086801504f6 0x152c1a684e3003e 0x21bc26f82e709b2 0x223423b8019068e) (w 0xcda00ac00f00b6 0x240078477016a 0xd3412a84e2806f 0x641a3886f09be))))) (q (q (q (q (w 0x3c02d888d08ee 0xdac14c82ca80eb 0x20400983a9071a 0x5f426e83cb02ce) (w 0xa1c00f810d048a 0x137c17384d9069a 0x136c446834710de 0xdc001805b00ea)) (q (w 0x11dc00c854b002a 0x1540154013801e 0x136c13d8337048a 0x138c05a800304aa) (w 0x21bc26f83db069a 0xd1c17384d90012 0x4c08580d3111a 0x152c159810d0a7a))) (q (q (w 0x11dc00c811700b6 0xacc009833f001e 0x45c00c853d0a96 0x434000805b08ee) (w 0xfc0444003801e 0x5619c80108027 0xabc159862f0489 0x47c003401984ce)) (q (w 0x9a40cb844f014e 0xc08680090032 0x11dc05b888d022e 0xbb4383401f801e) (w 0x27c122826705de 0xaf426e817d003e 0x136426a82d30446 0x9fc001827d04d6)))) (q (q (q (w 0x14dc26c401f8636 0xf6c121403784d6 0x13740be84df00ab 0xd3443784e3006e) (w 0x2dc00f8331068e 0x136444684770012 0x1d6c0be401f801e 0xd3427182bd09ba)) (q (w 0x9ac26c847705a6 0xbe42084037801e 0x1114004833102fa 0x1d610d81a480b7) (w 0x16c058832911ba 0x3c26984d508ee 0xac41e782ee80b7 0x11d447e80688103))) (q (q (w 0x4341398295014e 0x226007811708ee 0x1124044839b05ed 0x1364058832900ea) (w 0xdc02d84e30102 0x135400f84d30446 0x11dc13f800304fa 0x27c1224075801e)) (q (w 0xbbc13380198032 0x1d4198817d05da 0x434004805b09c6 0xc13e811708ee) (w 0x7c111803704fe 0xb4c3c4800f09aa 0x137a00fc26b09b2 0x2419b403787b6)))))) (q (q (q (q (q (w 0x11dc1a6800c80b7 0x68440b400d801e 0xf2c1d884d10272 0x93c26e80070532) (w 0x3c446800302fa 0x95426d800d09a6 0x11dc1a684e309be 0x43402d8019001e)) (q (w 0xd1c446886f022e 0x6600784770a96 0x135400c80b70055 0xd34271801f09b2) (w 0x21bc01b800f08ee 0x11dc1a384d9111a 0x7426e4019801e 0x241f283e109b6))) (q (q (w 0xcb201bc00f09b2 0x1bba03ac0090496 0xd5c03a40818012 0x22601b87c080eb) (w 0x2240e686990731 0x20426984d90506 0x6419682f908ee 0x1d400f8009001e)) (q (w 0x6404084d3006e 0xde0078477003e 0x6401b80b10669 0x3c23b8009003e) (w 0xeca00cc00f09ae 0x2dc0bb401f803a 0xde225844709a6 0xdc03ac28109bd)))) (q (q (q (w 0x3c23b801109b6 0x92c12d809a806f 0xb9c2a580368113 0x11dc44682e305d2) (w 0x134200cc019001e 0x6a434b403780be 0xf641f384df09a2 0x26e12783308123)) (q (w 0x6402e80910f81 0x24626d84e30886 0x842628045000d 0x43408b809104c6) (w 0x6402e8003001e 0x136a02ec00f08ee 0xa82048c4d9027e 0x136427184db0886))) (q (q (w 0x134202ec05d016b 0x63c0d08053026a 0xfc060808b0106 0x123c3258612817f) (w 0x14d426284dd0042 0x45c23b810d00b2 0x2c404d4059911a 0x240058059000e)) (q (w 0x3c23b834d0006 0x242df89008137 0x36c02c800681b7 0xc004806b05d6) (w 0x3c23b834d111a 0x2dc16f40598136 0x8402280db85b6 0x136407e83e504c6))))) (q (q (w 0xc004809b00b2 0xd3426d888d022e 0x116007810d08ee 0x166001800901b5) (w 0x16fc3f486c705f5 0xf9402c80b1014a 0x45c001800909b2 0x11dc1a684db111a)) (q (w 0x27c2484059801e 0x2942df833104d2 0x194204dc0090162 0x1ac04d80070a6a) (w 0xc004844700b2 0xd3426d888d022e 0x3c086804508ee 0x2cc01900ba)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1105953),(4,223),(5,14832746610),(6,119304394039329),(7,1581089),(8,15503917263),(9,66497450946868960168124555),(10,15503843417),(11,64080706283422559432220811),(12,14027276321),(13,11141234734),(14,71032915298026198018154529),(15,571995401133757628691180421153),(17,9597673587),(18,8117432186925086769185),(19,9150287688629979324475),(20,1116998272918454304),(21,12214804590),(22,105563586428961),(23,106113409409163),(27,113809185431598),(28,132505111470273),(29,132503634296887),(32,1085496166010282159),(33,8191291231262745960587),(34,1121522765885210657),(35,507612241893141447603477659787),(38,6567734528705788272754),(39,15435939895),(40,16643940462),(42,66528171925583),(44,126456320385057),(45,14094483606),(46,136354878406689),(49,136903090692231),(52,66497856892333821558685842),(55,8486475147094625820822),(56,824256600089084042),(57,1058472368484516015),(58,16107094119),(60,71334740848004539675189385),(61,105563317297207),(62,10469466162),(63,7919493167),(64,118760544854169),(66,581901641567992283501677453446),(68,1121522765348094066),(70,250),(72,15436726387),(76,132499137585207),(77,544758906659244802677180358801),(81,9187564043225978699891),(84,136349642924089),(85,131954281414705),(86,1080969476168613920),(87,9150418327106449653894),(90,16644882638),(92,1040445325658185842),(93,7584145463),(95,34563173464703816282564307340437020727),(97,72846304027456941967409305),(98,100063276548155),(99,56826413324833400894414988),(100,106113409425454),(101,1581239),(103,136904701501644),(104,537328847096122236276697055372),(112,127007485796494),(114,136905372786895),(116,10469466139),(117,1035949972367917177),(121,1053956124540297330),(122,8892267480221964443790),(124,114363102478478),(125,15436529774),(127,136351656632435),(135,105563586494497),(136,102264984453263),(137,1117021364273741935),(139,12886179873),(141,105563317993505),(142,9187564045425672986799),(143,66496713050082214595928203),(147,584378731421040985658298343599),(148,1035930730847666351),(150,113259563843727),(151,75264229494202588986794137),(152,27447951400),(158,127008425763018),(160,1116998822272434291),(161,8634076139426088837262),(163,71334740861516985543000203),(166,71031328720404924974973062),(169,16846184635),(170,8486502183534656118898),(171,1121528812863561843),(172,1062978719843836079),(174,1121499123834839191),(177,1532018),(178,1121528813870227632),(182,8523220017003292156018),(184,1058472916428152946),(185,819718358127042586),(188,3947959048583220944910),(189,495422350444249102),(190,1925234),(191,9187564043226314039467),(192,842273747042017394),(193,8892371099300633428145),(200,12214788211),(204,1053955575388225600),(205,1121528812595183791),(206,1040455772629549230),(219,842269349062525062),(220,126456051982451),(222,97311141593120),(223,100617327632498),(224,8523395677733214814350),(225,128658297176182),(226,100067571810419),(227,1121522765348323442),(230,15436013623),(233,131957099987048),(234,1121499123901980838),(235,16107815030),(236,8523238035801190350995),(240,999899734335611001),(241,70730683843130790551601290),(245,1499200),(246,1085494516138827951),(247,131957033328807),(248,15772401778),(254,517974434649694263),(256,1085497266461483153),(258,1040432681274490926),(259,85765933981738),(260,16174686254),(261,7919771727),(263,16644243545),(264,9150666051479267909839),(270,128657760141427),(274,842273747645841542),(275,7919689775),(276,1121530463808970928),(279,35737886392352),(282,16443408499),(283,9187564043215508561952),(284,544971292731113504),(285,842271545871089778),(286,15705333875),(287,8634098644228810793074),(288,9150666051479267827827),(289,8121114734),(290,116562393710707),(291,127008761045127),(292,8523219982912391184416),(293,14295916658),(294,66524816048153),(297,1080990366889271354),(299,16645005427),(301,136905641074802),(303,15436898419),(304,224306345377817),(306,4353940556536221204512),(311,8892371093803075444872),(313,1121523865061326963),(326,1040453574210429043),(328,136903225057395),(329,6863013045421294633075),(330,1121523865396904051),(331,797195961876471822),(337,136351656599662),(339,7718420583),(341,131957100494966),(351,1058472919582457970),(352,1058449279075868826),(353,13825359983),(354,136354877857907),(355,16644882542),(356,1058448728514576526),(359,1040445323443585139),(363,113809520910451),(366,16108044406),(370,1121528812595175628),(376,15436726390),(378,117112015798416),(382,75264192560178741956993139),(383,16443400307),(384,136904768422003),(391,8117414155484147122321),(396,116010692010099),(399,7919722575),(402,1053955574985515066),(405,1085473624812920889),(413,11677851755),(416,1080992565644091446),(426,113811266068619),(427,7718420535),(428,61030076481562),(430,1810588),(433,7637816817918155997217),(460,15503081578),(471,15772074094),(472,486447588594638895),(473,1053955575388168256),(502,544998784414638168),(506,62129588150289),(538,102816686727315),(539,869298093987930257),(551,999917878827737235),(552,132506721984672),(571,12886147105),(573,131957100691574),(580,105565331071033),(581,16107814993),(586,4787193422950786419182440184782988),(587,8744747570827816550540),(588,1121528814138876080),(598,16644882551),(602,3947959051882494025745),(605,8892330559207405863110),(606,1116953185089970208),(607,15705358447),(610,62871780292669494613074056),(614,16644964582),(627,1053968764628787306),(628,4462667441652123926058495919726737),(638,102816082436235),(663,129207784399023),(672,113811735830663),(675,8670969627573977735313),(676,111612913737874),(681,12684566643),(686,13825351712),(689,999911280751091847),(690,131957100691567),(697,1121530463808970936),(699,5276264236777292029994),(702,102814874558598),(711,1040432131183337622),(715,16107815023),(716,132502896591014),(717,129204361502862),(724,16108044399),(725,1040432130981970062),(726,15436726383),(727,15705161839),(728,1053928081825734717),(731,842269899086766219),(735,122060086124691),(740,132505715417264),(741,72543740508641409404895374),(746,8523395675534191108231),(747,15772074103),(751,7248240669),(753,16643956851),(756,7584178236),(761,132505379938511),(762,1126029114626760843),(763,1126029114626662539),(769,128656685785135),(776,481918149437308975),(787,62870636662092568835793031),(800,127007687565462),(816,113811198722191),(832,1777696),(839,1040445325121503367),(846,292766415130460189),(858,9224430507025914781835),(861,136905372786896),(867,65289410557456870878118033),(869,792729753094414482),(873,132504104689824),(880,132505983983792),(885,1085495067505336465),(894,10268893322),(895,15772401851),(898,12282159128),(899,16643940412),(903,508965587134193711),(904,7919747131),(906,127007485771918),(907,1121528812595183792),(908,16711885004),(916,9187519002281566986393),(929,127558852821199),(932,113809252556943),(941,8121114684),(943,1116998272918446112),(945,121510599155912),(946,15435948079),(951,8670969628123868012742),(954,127007485812883),(961,7583563793),(962,16107814944),(968,1053955574717079606),(972,579423041480217957366827696266),(980,1040428282691068039),(984,132502896590990),(986,8486322025257252274310),(988,896312544523829383),(989,11745411214),(990,1085463728604979342),(992,966766),(1006,106114617417881),(1009,98416425255046),(1015,1040432681274695830),(1021,8523413689381267292294),(1024,508942495980576800),(1031,1121528813870399654),(1033,113259361722383),(1035,96768768655499),(1036,10403111055),(1038,66528171483165),(1039,6936818044912077586578),(1043,1053968769125048378),(1052,8670987641421523443850),(1053,9150666051479267631279),(1054,6936818044912077586583),(1056,475425800392079190192571941004),(1059,96217066512527),(1083,131955489423471),(1087,15772475506),(1088,79172421378096),(1089,15771574391),(1094,12886081569),(1096,132506923163790),(1099,837770698042949747),(1119,932345739992227975),(1123,97311141617696),(1127,35738087784480),(1134,66528171532347),(1147,927827290380312637),(1151,136905372786877),(1162,102816082436238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5ac053807904d1 0x59c009810b0a92 0xfc26280870042 0x11dc086800706c6) (w 0x26a035c88d022e 0x1e600480b102aa 0x36e0b38111010d 0x37601f8069023e)) (q (w 0x43405b80bf09a5 0x20c0888012817f 0xcd413e82850116 0x1ac01f80dd017e) (w 0x11402c8079000e 0x223408b80030012 0x6423b834d09b6 0x4e02e800f021a))) (q (q (w 0x13741e1838105f9 0x134c0fc8449063e 0x584043806d0b1e 0x27c050810102ce) (w 0x24198833501be 0x4c00c8003021a 0x136405280b1000a 0x6a426f4045801e)) (q (w 0x22c04183db00da 0x136408680d90f82 0x10241c9845480b3 0x3202ec4410672) (w 0x6a402e400d87b6 0x1fbc269800d09be 0x138c219813d09b2 0x1761f48242801b)))) (q (q (q (w 0x36006806b89a2 0xd34271844100b2 0x4f426c800b008a 0x9a402582b50552) (w 0x2c400280190006 0x11600480130b7e 0xaa02cc34b0d8d 0xf241d884d102da)) (q (w 0xa941f082990572 0x1364002817109ba 0x13442c781728057 0x138c26c802b00ba) (w 0x2743ba821f09aa 0x40c085834d01ce 0x9a4022804b0136 0x2c400c810d00b2))) (q (q (w 0x29400480130b7e 0x3c08b800f111a 0x11ac0f782928057 0x134c05b808103e6) (w 0x7600e85ae808b 0x138c05181fd0089 0x1354111801d0eb6 0x44005828d0056)) (q (w 0x7600780130012 0x14414a812f0189 0xac005801d003e 0x4400784d50012) (w 0x24394401d8026 0x4410584d8803f 0x7c26984490026 0x136200fc01309be))))) (q (q (q (q (w 0x138c009801100aa 0x125a00fc4df003e 0x6bc07a84050222 0xfc00c810d003e) (w 0x45c001802b000e 0x7e00e800f111a 0x21a022c1a909a1 0x36c034404b82ce)) (q (w 0xfc00c810d0206 0x45c001802b000e 0x15600e800f111a 0x134415f817909b9) (w 0x68402980350066 0x3040458083031e 0x136426a8019021a 0x1c01f80130022))) (q (q (w 0x7c44680030056 0x7e007811700aa 0x59c0b78147010d 0x7c19a827104d2) (w 0x4c0048019021a 0xc0158007007e 0x154053801d111a 0x125200fc00f022e)) (q (w 0x21c010826902d6 0x7c01281110106 0xfc00e8055014e 0x43408b888d000e) (w 0xac00c8003001e 0x42c08880d0803b 0x223408b810d004a 0x33406c800c803f)))) (q (q (q (w 0xd1c13482b5111a 0xd2c3b1813d09b2 0x36007834d09c6 0x34041805700d5) (w 0x1d8c09e84d90016 0x4c00c810d003e 0xfc1a684e30696 0x45c001802b000e)) (q (w 0x36007801d111a 0xafc274829709b9 0x444268875b0016 0xd8c01a803300ae) (w 0x1354009801900a6 0x138c1a3834b04d2 0xc0158007069a 0x3c00e888d022e))) (q (q (w 0x34025800d043e 0x45c4468007007e 0xc007810d0056 0x3600784770032) (w 0x8ec07680a50099 0x11dc0068003000e 0x92009c00f022e 0xf41b1800b0462)) (q (w 0x3407780050006 0x223408b8013007e 0x5440094019801e 0x9b4134401d801a) (w 0x11c00580a7002e 0xd411881070202 0x3bc01f801d0032 0x11dc006810d0026)))))) (q (q (q (q (q (w 0x2e007888d022e 0xcc419d834d00a1 0x53412284dd09fa 0x404053881f016e) (w 0x31c00380ef02a2 0x43400480490462 0x45c23b800d0006 0xe005800f111a)) (q (w 0x42ea82790f31 0x2e02084d08003 0x1342006c14b09a1 0x16bc3e0400f8592) (w 0x5e3c887c08027 0x134200cc1a300e5 0x67c039401d8f62 0x1d426d401f8196))) (q (q (w 0x14ac1ef85308043 0xae0d18128804b 0x661298019104d 0xce05781bf0b1d) (w 0x1eea01ac18909a1 0x4b4149403d8272 0xcc003403f807a 0x4e40f688170f52)) (q (w 0x50c2d540338352 0x242a0800700c2 0x992020c2750172 0xf42684015802a) (w 0x11e1088010807b 0x3840f180050179 0x2402f80010e2a 0xfe09c803e8003)))) (q (q (q (w 0xd92025c2d506cd 0x12c0f3813104c2 0x13641d84d08097 0x1342029c139112d) (w 0x150426840338066 0x15e45f84d080ab 0x66a02cc81302f5 0xbfc198405d85a6)) (q (w 0x240b282290e32 0x1ae1a4815680d3 0x2400883450381 0x12ec1da820080db) (w 0xc0c00287fb00ca 0x1c5432082cf05ae 0x2413a80110196 0x17cc061835280cb))) (q (q (w 0x442e486410606 0x2410e40738012 0xb443dc87b480eb 0x79422c40798012) (w 0x1162040c3430866 0x13a041c75b0656 0x17c2cd40878aca 0x12743c184de80bf)) (q (w 0x26e34080108117 0x17c04540a5839a 0x17e26f83dd09a2 0x136c1f3801f09a1) (w 0x4740d38140803f 0x20437e84b2814f 0x20742608065005e 0x394271402f89aa))))) (q (q (q (q (w 0x17c00f80a7005e 0x2405287c103e2 0x8cc0748358805f 0xcec0d3825d043e) (w 0x1f0401784dd0b52 0x32c26984d5014a 0x32c2d680fa805f 0x11240eb405f805e)) (q (w 0x83a052c02f00cb 0x134426080830fba 0x138c2f183e9103a 0xd5c22484d509b2) (w 0x1142041c0a5005e 0x17c05280830736 0x20e017878480bf 0xbc04182c30075))) (q (q (w 0x32c1d7402f80be 0x32c01784d280bf 0xfb4091820e805f 0x21da013c4e3004e) (w 0x1dd4084808f012a 0x1dbc1598661027a 0x9d406785cb0536 0x134409282330022)) (q (w 0x137c1ec84db07ba 0xd5c013807d0012 0xbc26a84df036a 0x9c22482dc804f) (w 0x20e1e585de804f 0x240f8802700c9 0x20e04184de804f 0x20c26081250115)))) (q (q (q (w 0x9c26e802f09aa 0x7e00f805e804f 0x21fc2eb808109c5 0x39426c40818966) (w 0x20408e84d107d2 0x9c01780cb0246 0x6d403e801f00be 0x7e26a801f10fe)) (q (w 0x73400f84bf0f81 0x17e0048330805f 0x158a03ec0090b7d 0x242a340818012) (w 0x22e00486fe8107 0x113a047c00901d5 0x2402140958012 0x2600481e08087))) (q (q (w 0x264009809b005d 0x7e013801f09aa 0x137c26d83d9009d 0xbe0ad84d0804f) (w 0x134204cc14f09a1 0x61c26840a5826e 0x2be0c584d0814f 0x1342058c1a709a1)) (q (w 0x18426840b98272 0x2f60d084d080c3 0x1342041c08309a1 0x20e426840bf8d96) (w 0x30e40b84d08183 0x1342062c91509a1 0x91c26840c7824e 0x1c603884d0819b))))))) (q (q (q (q (q (q (w 0x1342068c89109a1 0x189c26840d98582 0x3762c784d081b7 0x134206fc15909a1) (w 0x1a3c26840e18d6a 0x39e2cc84d081c7 0x1342074c5b709a1 0x211c2684085810a)) (q (w 0x3be0ba819c81d7 0x1ba07ac7bd09a1 0x14bc268406f82ea 0x3ee0ec84d081ef) (w 0x134207ec1ed09a1 0x6dc26840098012 0xae01584d08207 0x1342082c35509a1))) (q (q (w 0x64268410782fe 0x17602e84d08033 0x134201fc03f09a1 0x14c26840018002) (w 0x1e603c84d080a7 0x7a020c04109a1 0x7e06584d30006 0x11407a80db0289)) (q (w 0xba43e083e7006e 0x12cc3af810d111a 0x88c26d84e3049a 0x7c26f84d709aa) (w 0x72426d80bb05e2 0x7c26b40bb839a 0x3d640084de81b7 0x1e2040c2770101)))) (q (q (q (w 0xbe14f8061005e 0xb8414d80c70809 0x72400c4079879a 0x66027850507ce) (w 0x1ec03e8081000d 0x6400f806b04d2 0xbc05d802700f2 0x5f402787650392)) (q (w 0x640e682f08033 0x135446e84e28033 0x233a013c01f09ae 0x135c0e484e30912) (w 0x64013887e805f 0x19400c80cf004f 0x1f600f80ac80f7 0x2234040c07b0106))) (q (q (w 0x19403d801f0106 0xd5c1ee84de80f7 0x39403dc07b0107 0x202056c019004e) (w 0x6401380e50106 0x7da032c0650103 0x9cc11a8573069a 0x1aec24c81af05ea)) (q (w 0x7c04080650736 0x19600c80270392 0x8d413980d30ae5 0x46c01682f50216) (w 0xa440d781690146 0xe6c35d849911fe 0x19408680ad00f6 0x5f400c8027003e))))) (q (q (q (q (w 0x1f2013c0870033 0x9c00c82750002 0x626f855d0392 0x406d880109a9) (w 0x1c5a000c00309be 0x12fc02740278412 0xec000402d8032 0x135400f802e8077)) (q (w 0x4072802f8006 0x8dc192404f805a 0x6400f804f0766 0xbc01d802d0002) (w 0x2cc04240018006 0x540ef80a9040a 0x137c27184d71106 0x133400f800109a6))) (q (q (w 0x6600084d2802b 0x8f402683410545 0x562668001002a 0x540be804109a5) (w 0x136a00ac001099a 0x17a2010c021088e 0x840be402d8446 0x41405e807c805f)) (q (w 0xbc03180f3000e 0x5600c80150042 0x2e404c81bd014d 0x6402981df03d6) (w 0x1b2010c075002a 0x102017c0cf04c6 0x8400a801902fa 0x231c02b40158006)))) (q (q (q (w 0x135c2718019011e 0x52010c01f09aa 0x254134403b81a2 0x1c020c06b0e32) (w 0x1e4031803b00c2 0x1d400c80150042 0x5410481048077 0x13c0798006809f)) (q (w 0xec010806302fa 0x233c26a40218032 0x3f40ef81eb0077 0xc0108019002a) (w 0x8611384da802b 0xc04d8015095a 0x14e15384da809f 0x7c26a80f509ad))) (q (q (w 0x17a02bc003002a 0x11a4044824b039e 0x196172871904b6 0x5426d83e7054d) (w 0x15da036c17d00d7 0xa7424e80f9032a 0x1942f980070086 0x18440d9808901e6)) (q (w 0x13740a4806b0446 0x18c26d83e700da 0x13c02b80150032 0x8dc00f84d709aa) (w 0x13c00f84d509ae 0x136a00ac00300ae 0x88c38884470492 0x36c00c84d509be)))))) (q (q (q (q (q (w 0x660be80150b2e 0x7c26b802d09a9 0xc26f801909ba 0xb600a80b48033) (w 0x12404e80930201 0x30c0b0807101d6 0x2402280a7015e 0x6400084d309c6)) (q (w 0x1364271844100fe 0x12f426a4009802a 0x5400f82c309ae 0x2a401d40098012) (w 0x48400f84d70077 0x8fc06640098012 0x4b443f80c3000e 0xf406e803f0412))) (q (q (w 0x2e400c8015016e 0x2401ec00109a6 0x7c26b803b005a 0x110425a83988077) (w 0xb426a84e30f82 0xec00a84d907d2 0x7c004849d09ae 0x6412180328013)) (q (w 0x426984e3007a 0x2074161402d805a 0x13542718015005a 0x1a72016c0090982) (w 0x135c26a802d0152 0xb600f80090982 0xce00a807f09b1 0x136401683e9058d)))) (q (q (q (w 0x524103403b802a 0x138c01984410732 0x135426b84c10442 0x24016803b003e) (w 0x1bc0ed40098006 0xbc2016c1f3069a 0x1741b34033802a 0x540198447038e)) (q (w 0xce004801909b6 0xb625987050059 0x135446781e90095 0x5426c801f09ae) (w 0x42698033005a 0x8dc00c40018012 0x135c26a80090002 0x11c4000c003003e))) (q (q (w 0x5610980008013 0x200cc0ed0001 0x854000401f842e 0x360068000805b) (w 0x2019c22d0001 0x8c4000403b841a 0xfe0b18000807b 0x2021c08b0001)) (q (w 0x3040004045907a 0x12e06280008093 0x2027c4350001 0x36400040578afa) (w 0x19606f800080bb 0x2035c1d50001 0x3a4000406d82ba 0x2e005800080df))))) (q (q (q (q (w 0x2038c0f70001 0x40c000407581f6 0xae015800080f3 0x203dc6d30001) (w 0x54c000407d844a 0x2060c0800080ff 0x92000c00f0001 0x1c423d400f811e)) (q (w 0x242fa8048804b 0x97c0dc802480e3 0x7a012c02b007e 0x154070807d02de) (w 0x19404c8009004a 0x17dc000401f84be 0x97c00f804900e2 0x1f02000c03f0012))) (q (q (w 0x940008055001e 0x416281c3058a 0xdc0254001807e 0x241fa84a68013) (w 0x32c22384e70a22 0x159426f87c10086 0xb84013400f8086 0x7200fc04104ce)) (q (w 0x7c003807900c2 0x94000800f00c6 0x232000c03f0122 0x29403e400f802a) (w 0x5605e806f014e 0x10c11e82410001 0x7e07f80430556 0x44c3e04025807e)))) (q (q (q (w 0x16c418f88f6804f 0x154c02e402b8eb6 0x87c014403789c6 0xa6006802d0066) (w 0x9bc2f9803904d1 0x35c1ae812d062e 0x7ec06a80c9086e 0x964050809304ae)) (q (w 0x2c40e28033006a 0x34000802500f6 0x4143f180728067 0xe600080cd0306) (w 0x17c03386e1061d 0x1140028093003a 0xec0e283190412 0x340468039019a))) (q (q (w 0xdc11e80290002 0xac0134005804a 0x3fc01c80050332 0xdc0148033047a) (w 0x8ac3834005804a 0x1200ec4d70982 0x3c002c03f0006 0x25c04f805a801f)) (q (w 0x15c005801c804b 0x7c00080e30086 0x1baa005c005001e 0x66200ec07b00ee) (w 0x941c2801d0056 0x2fc00c8035014e 0x2fc271812d0002 0x3fc0078005006a)))))))) (q (q (q (q (w 0x160058043003e 0x5c0cc8239004d 0x140c780b101fe 0xc00f80430016) (w 0x1fc0464003807e 0x160008003009a 0x1405c800d01cd 0xaaa001c0010006)) (q (w 0x220426e40058322 0x74a005c4df0156 0x8f400087430726 0x12004c0430012) (w 0x1601f80090086 0x1a40228097017d 0x8f408388ff0412 0x140008043007e))) (q (q (w 0x5a442040058006 0x1d40ee80150076 0x29c04681f30196 0xc05c806b001a) (w 0xb2004c0050002 0x34004806d007a 0x8ba004c0050006 0x7ac0658009021e)) (q (w 0x29c0c781f303be 0x2e4001806b001a 0x1a001c0050002 0x3404080190046) (w 0x2e400d80030062 0x3c2003c001000a 0xc4003881900ea 0x1405c801b0006)))) (q (q (q (w 0x6e401080018002 0x1601782408007 0x1e02184490025 0x4021823d01dd) (w 0xe2698003000e 0x10c26e848b0e1d 0x137c00180cb09ae 0x6bc02c40078002)) (q (w 0xc040e88069031e 0x8f41cd880f0266 0x1c00180430c06 0x13641f480510002) (w 0x1d22003c0910002 0x140058463009e 0x32c00880470e86 0x1c0018043047a))) (q (w 0x1c07280508007 0x402184dd07c6 0x13741f180530006 0x1f80010086) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h136
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u46 := (R u62 (R u48 (R u45 Z2332 45) 48) 62)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1455,(R (R Z2907 u119 119) u128 128),(R u65 Z24 65)⟩,⟨Z400,(R u98 Z1827 98),(R u63 Z3245 63),Z400⟩,⟨Z718,(R (R Z2115 u97 97) u109 109),Z4050,Z718⟩,⟨Z1158,Z2623,Z1158,Z1158⟩⟩,⟨⟨Z185,Z1503,Z2956,Z185⟩,⟨(R u65 Z452 65),(R (R Z1900 u97 97) u109 109),Z3902,(R u65 Z452 65)⟩,⟨Z814,(R u107 Z2203 107),Z4111,Z814⟩,⟨(R u86 Z1211 86),Z2690,(R u86 Z1211 86),(R u86 Z1211 86)⟩⟩,⟨⟨(R u86 Z276 86),(R u63 Z1571 63),(R u63 Z3019 63),(R u86 Z276 86)⟩,⟨Z593,(R (R Z1983 u47 47) u167 167),(R (R Z3940 u15 15) u79 79),Z593⟩,⟨(R (R Z965 u81 81) u84 84),(R u48 Z2241 48),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1280,(R Z2748 u119 119),Z1280,Z1280⟩⟩,⟨⟨Z342,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3113,Z342⟩,⟨Z615,Z2040,(R (R Z3978 u15 15) u79 79),Z615⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u127 (R u107 Z2425 107) 127),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1400,(R u63 Z2820 63),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1478,(R Z2911 u128 128),(R u65 Z115 65)⟩,⟨Z404,(R u98 Z1837 98),Z3328,Z404⟩,⟨Z722,(R u98 Z2152 98),Z4061,Z722⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),(R u62 Z1513 62),(R Z2960 u123 123),(R u65 Z221 65)⟩,⟨(R (R Z506 u66 66) u90 90),(R u98 Z1936 98),Z3913,(R (R Z506 u66 66) u90 90)⟩,⟨(R (R Z825 u79 79) u112 112),(R u107 Z2211 107),Z4155,(R (R Z825 u79 79) u112 112)⟩,⟨Z1218,(R (R Z2699 u84 84) u114 114),Z1218,Z1218⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1629 u64 64) u160 160),(R u63 Z3031 63),(R u86 Z287 86)⟩,⟨Z597,(R Z2005 u119 119),Z3955,Z597⟩,⟨Z1038,(R u107 Z2257 107),Z1038,Z1038⟩,⟨Z1341,Z2753,Z1341,Z1341⟩⟩,⟨⟨(R Z350 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3120 u123 123) u128 128),(R Z350 u79 79)⟩,⟨(R u45 Z628 45),Z2047,Z4019,(R u45 Z628 45)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1411,(R u63 Z2826 63),Z1411,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1492,(R (R Z2935 u61 61) u185 185),(R u65 Z125 65)⟩,⟨(R u65 Z437 65),(R u98 Z1841 98),Z3632,(R u65 Z437 65)⟩,⟨(R u48 Z790 48),(R u98 Z2160 98),Z4073,(R u48 Z790 48)⟩,⟨Z1187,(R (R Z2646 u119 119) u123 123),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z231 65),(R u86 Z1534 86),Z2965,(R u65 Z231 65)⟩,⟨(R u107 Z542 107),(R u98 Z1943 98),Z3918,(R u107 Z542 107)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R u107 Z2219 107) u123 123),Z4160,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1228,(R (R Z2724 u61 61) u181 181),Z1228,Z1228⟩⟩,⟨⟨(R Z295 u66 66),Z1643,Z3075,(R Z295 u66 66)⟩,⟨Z606,(R Z2010 u119 119),(R (R Z3963 u15 15) u79 79),Z606⟩,⟨(R u86 Z1057 86),Z2269,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1375,(R u86 Z2789 86),Z1375,Z1375⟩⟩,⟨⟨Z383,(R u107 Z1780 107),(R u127 Z3165 127),Z383⟩,⟨(R (R Z666 u79 79) u109 109),(R Z2059 u112 112),Z4034,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1427,(R (R Z2880 u64 64) u184 184),Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1496 u95 95),Z2946,(R u65 Z129 65)⟩,⟨(R u65 Z446 65),(R u45 Z1866 45),Z3866,(R u65 Z446 65)⟩,⟨Z794,(R u107 Z2197 107),Z4077,Z794⟩,⟨Z1192,Z2665,Z1192,Z1192⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1560 63),Z2994,(R u65 Z238 65)⟩,⟨(R u107 Z554 107),Z1955,Z3928,(R u107 Z554 107)⟩,⟨Z961,Z2223,Z961,Z961⟩,⟨(R Z1259 u17 17),Z2743,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z330,(R (R Z1654 u95 95) u128 128),(R (R Z3094 u64 64) u188 188),Z330⟩,⟨Z611,(R u48 Z2020 48),(R (R Z3969 u15 15) u79 79),Z611⟩,⟨Z1064,(R (R (R (R (R u45 Z2300 45) u46 46) u47 47) u61 61) u173 173),Z1064,Z1064⟩,⟨(R Z1391 u123 123),(R u63 Z2811 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z391,Z1791,(R (R (R u62 (R (R Z3200 u46 46) u61 61) 62) u64 64) u190 190),Z391⟩,⟨Z671,Z2064,Z4045,Z671⟩,⟨(R Z1153 u151 151),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R (R Z1442 u84 84) u90 90),Z2897,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1469 u61 61) u157 157),(R Z2908 u119 119),(R u65 Z25 65)⟩,⟨Z401,(R u98 Z1828 98),(R (R (R u63 (R (R Z3247 u47 47) u61 61) 63) u64 64) u191 191),Z401⟩,⟨Z719,(R u98 Z2145 98),Z4053,Z719⟩,⟨Z1161,Z2624,Z1161,Z1161⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u62 Z1504 62),Z2957,(R (R Z190 u66 66) u84 84)⟩,⟨Z455,(R (R Z1903 u97 97) u109 109),Z3903,Z455⟩,⟨Z815,(R u107 Z2205 107),Z4112,Z815⟩,⟨(R u86 Z1212 86),(R (R Z2695 u84 84) u114 114),(R u86 Z1212 86),(R u86 Z1212 86)⟩⟩,⟨⟨Z277,Z1606,(R u63 Z3023 63),Z277⟩,⟨Z594,Z1991,Z3943,Z594⟩,⟨(R (R Z966 u81 81) u84 84),(R u48 Z2242 48),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2749 u119 119),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z345,(R u98 Z1735 98),Z3117,Z345⟩,⟨Z616,Z2041,(R (R Z3979 u15 15) u79 79),Z616⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64) u176 176),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1401,(R u63 Z2821 63),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1479,Z2912,(R u65 Z116 65)⟩,⟨Z405,(R u98 Z1838 98),Z3488,Z405⟩,⟨Z723,(R u98 Z2154 98),Z4062,Z723⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u62 Z1516 62),(R Z2961 u123 123),(R u65 Z225 65)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1937 98),Z3914,(R (R Z509 u66 66) u90 90)⟩,⟨(R (R Z826 u79 79) u112 112),(R u107 Z2214 107),Z4156,(R (R Z826 u79 79) u112 112)⟩,⟨(R u86 Z1222 86),Z2703,(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩,⟨⟨Z288,(R (R Z1630 u64 64) u160 160),(R u63 Z3036 63),Z288⟩,⟨Z598,(R Z2007 u119 119),Z3956,Z598⟩,⟨(R u86 Z1051 86),(R u107 Z2258 107),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1356,(R u62 Z2755 62),Z1356,Z1356⟩⟩,⟨⟨(R Z351 u79 79),Z1746,(R (R Z3122 u123 123) u128 128),(R Z351 u79 79)⟩,⟨(R u45 Z637 45),Z2053,Z4028,(R u45 Z637 45)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2488,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1413,Z2859,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1493,Z2943,(R u65 Z126 65)⟩,⟨(R u65 Z440 65),Z1850,Z3641,(R u65 Z440 65)⟩,⟨Z791,(R u98 Z2161 98),Z4074,Z791⟩,⟨Z1189,Z2647,Z1189,Z1189⟩⟩,⟨⟨(R u65 Z232 65),(R u86 Z1540 86),(R u62 Z2966 62),(R u65 Z232 65)⟩,⟨Z546,(R u98 Z1944 98),(R (R Z3919 u15 15) u79 79),Z546⟩,⟨Z917,(R (R u107 Z2220 107) u123 123),Z4162,Z917⟩,⟨Z1235,(R (R Z2726 u61 61) u181 181),Z1235,Z1235⟩⟩,⟨⟨Z300,Z1644,Z3081,Z300⟩,⟨Z607,Z2011,(R (R Z3964 u15 15) u79 79),Z607⟩,⟨(R u86 Z1058 86),(R Z2275 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1381,(R u86 Z2795 86),Z1381,Z1381⟩⟩,⟨⟨Z384,(R u107 Z1781 107),(R (R Z3175 u109 109) u126 126),Z384⟩,⟨(R (R Z667 u79 79) u109 109),(R Z2061 u112 112),Z4035,(R (R Z667 u79 79) u109 109)⟩,⟨(R u86 Z1126 86),Z2525,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1430,(R (R Z2881 u64 64) u184 184),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1497 u95 95),Z2947,(R u65 Z130 65)⟩,⟨(R u65 Z447 65),Z1881,Z3895,(R u65 Z447 65)⟩,⟨(R u48 Z795 48),(R u107 Z2198 107),Z4108,(R u48 Z795 48)⟩,⟨Z1200,Z2678,Z1200,Z1200⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1562 63),(R (R (R Z3013 u90 90) u114 114) u126 126),(R u65 Z239 65)⟩,⟨(R u107 Z558 107),Z1958,Z3934,(R u107 Z558 107)⟩,⟨Z962,(R u48 Z2235 48),Z962,Z962⟩,⟨Z1273,Z2744,Z1273,Z1273⟩⟩,⟨⟨Z332,(R (R Z1655 u95 95) u128 128),(R (R Z3096 u64 64) u188 188),Z332⟩,⟨Z612,Z2021,(R (R Z3975 u15 15) u79 79),Z612⟩,⟨Z1065,(R (R (R Z2376 u109 109) u112 112) u126 126),Z1065,Z1065⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2814 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z396,(R u107 Z1792 107),(R (R (R u62 (R (R Z3201 u46 46) u61 61) 62) u64 64) u190 190),Z396⟩,⟨Z698,(R u107 Z2093 107),Z4046,Z698⟩,⟨(R Z1154 u151 151),Z2594,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R (R Z1444 u84 84) u90 90),Z2901,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1470 u61 61) u157 157),(R (R Z2909 u119 119) u128 128),(R u65 Z28 65)⟩,⟨Z402,(R u98 Z1829 98),(R u127 Z3255 127),Z402⟩,⟨Z720,(R u98 Z2148 98),Z4059,Z720⟩,⟨Z1167,Z2630,Z1167,Z1167⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u62 Z1507 62),Z2958,(R (R Z191 u66 66) u84 84)⟩,⟨Z486,(R (R Z1904 u97 97) u109 109),Z3906,Z486⟩,⟨Z817,(R u107 Z2207 107),Z4153,Z817⟩,⟨Z1216,(R (R Z2696 u84 84) u114 114),Z1216,Z1216⟩⟩,⟨⟨(R u86 Z281 86),Z1609,(R u63 Z3025 63),(R u86 Z281 86)⟩,⟨Z595,Z1993,Z3944,Z595⟩,⟨(R (R Z967 u81 81) u84 84),(R u107 Z2252 107),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2750 u119 119),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),(R Z347 u79 79)⟩,⟨Z617,Z2043,Z4017,Z617⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R u48 (R (R Z2458 u46 46) u47 47) 48) u64 64) u176 176),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1404,(R u63 Z2823 63),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1480,(R (R Z2933 u61 61) u185 185),(R u65 Z117 65)⟩,⟨(R u1 Z426 1),(R u98 Z1839 98),Z3496,(R u1 Z426 1)⟩,⟨Z777,(R u98 Z2157 98),Z4063,Z777⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2644 u123 123),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R u86 Z1528 86),(R Z2962 u123 123),(R u65 Z226 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1938 98),Z3915,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R u107 Z2217 107) u123 123),Z4158,(R (R Z827 u79 79) u112 112)⟩,⟨(R u86 Z1223 86),(R (R Z2721 u61 61) u181 181),(R u86 Z1223 86),(R u86 Z1223 86)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z1631 u64 64) u160 160),Z3071,(R u86 Z289 86)⟩,⟨Z600,(R Z2008 u119 119),Z3957,Z600⟩,⟨(R u86 Z1052 86),(R u107 Z2259 107),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1369,Z2782,Z1369,Z1369⟩⟩,⟨⟨(R Z352 u79 79),(R u107 Z1777 107),(R u127 Z3161 127),(R Z352 u79 79)⟩,⟨Z650,Z2056,Z4029,Z650⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2499,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1414,Z2862,Z1414,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1494 u95 95),Z2944,(R u65 Z127 65)⟩,⟨(R u65 Z441 65),Z1852,Z3765,(R u65 Z441 65)⟩,⟨(R u48 Z792 48),(R u98 Z2163 98),Z4075,(R u48 Z792 48)⟩,⟨Z1190,Z2652,Z1190,Z1190⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1549 u90 90) u126 126),(R u62 Z2977 62),(R u65 Z233 65)⟩,⟨(R u107 Z547 107),(R u98 Z1948 98),Z3924,(R u107 Z547 107)⟩,⟨Z935,(R (R u107 Z2221 107) u123 123),Z4163,Z935⟩,⟨Z1248,Z2732,Z1248,Z1248⟩⟩,⟨⟨Z310,Z1649,(R (R Z3092 u64 64) u188 188),Z310⟩,⟨Z608,(R u48 Z2013 48),(R (R Z3965 u15 15) u79 79),Z608⟩,⟨(R u86 Z1059 86),(R (R (R (R (R u45 Z2297 45) u46 46) u47 47) u61 61) u173 173),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2800 u114 114) u126 126),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z386,(R u107 Z1789 107),(R (R (R u62 (R (R Z3198 u46 46) u61 61) 62) u64 64) u190 190),Z386⟩,⟨(R (R Z668 u79 79) u109 109),(R Z2062 u112 112),Z4038,(R (R Z668 u79 79) u109 109)⟩,⟨Z1129,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1129,Z1129⟩,⟨Z1439,(R (R Z2883 u64 64) u184 184),Z1439,Z1439⟩⟩⟩,⟨⟨⟨Z139,(R Z1499 u95 95),Z2948,Z139⟩,⟨(R u65 Z449 65),Z1882,(R (R Z3897 u15 15) u79 79),(R u65 Z449 65)⟩,⟨(R u48 Z796 48),(R u107 Z2200 107),Z4109,(R u48 Z796 48)⟩,⟨Z1202,Z2679,Z1202,Z1202⟩⟩,⟨⟨Z244,(R u63 Z1566 63),(R (R (R Z3016 u90 90) u114 114) u126 126),Z244⟩,⟨(R Z559 u79 79),(R (R Z1979 u47 47) u167 167),Z3936,(R Z559 u79 79)⟩,⟨Z963,(R u48 Z2236 48),Z963,Z963⟩,⟨Z1274,Z2746,Z1274,Z1274⟩⟩,⟨⟨Z333,(R (R Z1656 u95 95) u128 128),Z3111,Z333⟩,⟨Z613,(R u48 Z2026 48),(R (R Z3976 u15 15) u79 79),Z613⟩,⟨Z1069,(R (R (R Z2378 u109 109) u112 112) u126 126),Z1069,Z1069⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2815 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z397,(R Z1795 u97 97),(R u63 Z3241 63),Z397⟩,⟨Z701,(R u107 Z2094 107),Z4047,Z701⟩,⟨(R Z1155 u151 151),(R Z2616 u179 179),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨(R (R Z1446 u84 84) u90 90),Z2904,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1471 u61 61) u157 157),(R (R Z2910 u119 119) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z403,(R u98 Z1836 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z403⟩,⟨Z721,(R u98 Z2151 98),Z4060,Z721⟩,⟨(R (R Z1177 u95 95) u119 119),Z2636,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R u62 Z1510 62),(R Z2959 u123 123),(R (R Z193 u66 66) u84 84)⟩,⟨Z498,(R u98 Z1932 98),Z3912,Z498⟩,⟨Z820,(R u107 Z2209 107),Z4154,Z820⟩,⟨Z1217,(R (R Z2697 u84 84) u114 114),Z1217,Z1217⟩⟩,⟨⟨Z282,(R (R Z1628 u64 64) u160 160),(R u63 Z3029 63),Z282⟩,⟨Z596,Z1999,Z3949,Z596⟩,⟨Z1023,(R u107 Z2253 107),Z1023,Z1023⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2752 u119 119),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1739 98),(R (R Z3119 u123 123) u128 128),(R Z348 u79 79)⟩,⟨Z618,Z2044,Z4018,Z618⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64) u176 176),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1406,(R u63 Z2824 63),Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1490,(R (R Z2934 u61 61) u185 185),(R u65 Z118 65)⟩,⟨(R u65 Z434 65),(R u98 Z1840 98),Z3553,(R u65 Z434 65)⟩,⟨Z789,(R u98 Z2158 98),Z4067,Z789⟩,⟨Z1182,(R (R Z2645 u119 119) u123 123),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z227 65),Z1529,(R Z2964 u123 123),(R u65 Z227 65)⟩,⟨Z541,(R u98 Z1942 98),Z3916,Z541⟩,⟨(R (R Z828 u79 79) u112 112),(R u107 Z2218 107),Z4159,(R (R Z828 u79 79) u112 112)⟩,⟨(R u86 Z1224 86),(R (R Z2722 u61 61) u181 181),(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1632 u64 64) u160 160),Z3073,(R u86 Z293 86)⟩,⟨Z601,(R Z2009 u119 119),Z3959,Z601⟩,⟨(R u86 Z1053 86),Z2265,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1370,(R u86 Z2783 86),Z1370,Z1370⟩⟩,⟨⟨Z381,Z1778,(R u127 Z3163 127),Z381⟩,⟨Z652,(R Z2058 u112 112),Z4030,Z652⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1426,Z2869,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1495 u95 95),Z2945,(R u65 Z128 65)⟩,⟨(R u65 Z443 65),(R u45 Z1860 45),Z3774,(R u65 Z443 65)⟩,⟨(R u48 Z793 48),Z2166,Z4076,(R u48 Z793 48)⟩,⟨Z1191,Z2664,Z1191,Z1191⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z1557 63),(R u62 Z2978 62),(R u65 Z237 65)⟩,⟨(R u107 Z548 107),(R u98 Z1949 98),Z3925,(R u107 Z548 107)⟩,⟨Z960,(R (R u107 Z2222 107) u123 123),Z4165,Z960⟩,⟨(R Z1256 u17 17),Z2733,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨Z329,(R Z1653 u95 95),(R (R Z3093 u64 64) u188 188),Z329⟩,⟨Z610,(R u48 Z2019 48),(R (R Z3966 u15 15) u79 79),Z610⟩,⟨Z1063,(R (R (R (R (R u45 Z2299 45) u46 46) u47 47) u61 61) u173 173),Z1063,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2808 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z388,(R u107 Z1790 107),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z388⟩,⟨(R (R Z670 u79 79) u109 109),(R Z2063 u112 112),Z4044,(R (R Z670 u79 79) u109 109)⟩,⟨(R Z1151 u151 151),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z2884 u64 64) u184 184),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z172,Z1500,Z2955,Z172⟩,⟨(R u65 Z450 65),Z1894,Z3900,(R u65 Z450 65)⟩,⟨(R u48 Z797 48),(R u107 Z2201 107),Z4110,(R u48 Z797 48)⟩,⟨(R u86 Z1210 86),Z2681,(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩,⟨⟨Z275,(R u63 Z1568 63),(R (R (R Z3017 u90 90) u114 114) u126 126),Z275⟩,⟨Z565,(R (R Z1982 u47 47) u167 167),Z3937,Z565⟩,⟨(R (R Z964 u81 81) u84 84),(R u48 Z2240 48),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1277,(R Z2747 u119 119),Z1277,Z1277⟩⟩,⟨⟨Z336,(R (R Z1657 u95 95) u128 128),Z3112,Z336⟩,⟨Z614,(R u48 Z2031 48),(R (R Z3977 u15 15) u79 79),Z614⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R (R Z2379 u109 109) u112 112) u126 126),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1394,(R u63 Z2817 63),Z1394,Z1394⟩⟩,⟨⟨Z398,(R u98 Z1826 98),(R u63 Z3243 63),Z398⟩,⟨Z713,(R u107 Z2106 107),Z4048,Z713⟩,⟨Z1156,(R Z2620 u179 179),Z1156,Z1156⟩,⟨Z1447,(R (R Z2906 u119 119) u128 128),Z1447,Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
