import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573144 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11611234445) (lf 1728595) (lf 1056879)) (node (lf 113809185431687) (lf 16308920467) (lf 14094516378) (lf 9664225296)) (node (lf 963870386017198214) (lf 11946770586) (lf 132506789404841) (lf 868387)) (node (lf 53330676293657) (lf 14564335817) (lf 135806129692883) (lf 133055269191766))) (node (node (lf 11208351879) (lf 96218744414351) (lf 16443416787) (lf 8658067577)) (node (lf 114909770817679) (lf 65424767508519) (lf 6510338135) (lf 113259898847256)) (node (lf 7969714099905612644488) (lf 4362592287) (lf 132507057627309) (lf 131953073193006)) (node (lf 1384611) (lf 14832738507) (lf 139104664576181) (lf 15436021862))) (node (node (lf 1812062219) (lf 62126769446953) (lf 119311441649815) (lf 3178789)) (node (lf 10403111059) (lf 1107986675685277862) (lf 15436898466) (lf 10469769244)) (node (lf 121506840682651) (lf 680003) (lf 7449731119) (lf 12885450816)) (node (lf 127004935774343) (lf 114912858300559) (lf 7986667575) (lf 127004935774343))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 66526963769369) (lf 3318163)) (node (lf 47830836387863) (lf 35737953443865) (lf 131407143526599) (lf 15435874334)) (node (lf 18144022470673) (lf 127008023109831) (lf 132507057856689) (lf 16241279043)) (node (lf 12416589993) (lf 53331750412305) (lf 8255332459) (lf 12416589993)))) (node (node (node (lf 1204363) (lf 15906218125) (lf 16309199059) (lf 1007727)) (node (lf 783705509597364358) (lf 7852171315) (lf 68725987057741) (lf 126453501706256)) (node (lf 101715094462613) (lf 11946770586) (lf 131957033337000) (lf 16241680498)) (node (lf 106113677893777) (lf 14564270217) (lf 134706483585203) (lf 15435874400))) (node (node (lf 13356032135) (lf 1071953480082866342) (lf 16443482325) (lf 8658034801)) (node (lf 6493974569610265067656) (lf 4353710854812276670486) (lf 6376054815) (lf 10201415704)) (node (lf 7969822190145161560200) (lf 1581121) (lf 131957301805228) (lf 105565330604086)) (node (lf 1482921) (lf 15906513101) (lf 134706416484532) (lf 983146))) (node (node (lf 13624254603) (lf 132503030849709) (lf 135804116066455) (lf 3277107)) (node (lf 14161240211) (lf 1107986125593821334) (lf 860261) (lf 133051376877596)) (node (lf 990879889489084564) (lf 1745097) (lf 16040911055) (lf 126456722931776)) (node (lf 127005875298439) (lf 131405532717255) (lf 16577781975) (lf 127005875298439))) (node (node (lf 918828891648401546) (lf 8855301943827363070096) (lf 119311374647448) (lf 3285391)) (node (lf 47830836371463) (lf 101717107974297) (lf 135805189808295) (lf 983070)) (node (lf 35736342749209) (lf 1035945575865450695) (lf 1085498367919587504) (lf 13825212494)) (node (lf 15637881001) (lf 132505178595533) (lf 4722929499901061333052) (lf 15637881001)))) (node (node (node (lf 1105927) (lf 4058562945784431853606) (lf 133605092909203) (lf 974943)) (node (lf 927837190347636870) (lf 12148170901) (lf 16980353237) (lf 9664659472)) (node (lf 101715094462601) (lf 35738221912093) (lf 4501501008774590709802) (lf 105564793733166)) (node (lf 105563922071696) (lf 13893214411) (lf 1108019665061036210) (lf 983136))) (node (node (lf 92919001325703) (lf 1450033) (lf 4353854988144777773126) (lf 8657969217)) (node (lf 7674638256168252850312) (lf 101717107859607) (lf 3579091739248066953248) (lf 138548666662936)) (node (lf 10537361555) (lf 106115288670369) (lf 7584211047) (lf 12214599734)) (node (lf 56628003282983) (lf 15906480269) (lf 8121147495) (lf 138554572243056))) (node (node (lf 11476885643) (lf 106114751783057) (lf 1108004270018969750) (lf 3350935)) (node (lf 117108257235091) (lf 66524279136309) (lf 4353927054535982596166) (lf 11677319198)) (node (lf 2287540397372235497486) (lf 56630687948871) (lf 1974385) (lf 12885884992)) (node (lf 8486322021408760414342) (lf 936862535504150670) (lf 66528440295513) (lf 8486322021408760414342))) (node (node (lf 43432789811215) (lf 63225610002451) (lf 14832787611) (lf 3219847)) (node (lf 100615582834823) (lf 106115288703129) (lf 9076843046387410583718) (lf 12215148598)) (node (lf 53330676293663) (lf 1646665) (lf 1990771) (lf 133054732320846)) (node (lf 58827026554891) (lf 132505178595473) (lf 139104597410012) (lf 58827026554891)))) (node (node (node (lf 10134560903) (lf 97318524510375) (lf 6241853525) (lf 778303)) (node (lf 44533509529617) (lf 16443154581) (lf 16980353181) (lf 10939990040)) (node (lf 101715631349897) (lf 11658630518499183001628) (lf 62129722712109) (lf 11677728814)) (node (lf 1400995) (lf 113263389532298) (lf 2007157) (lf 983141))) (node (node (lf 110512261243017) (lf 35737416622097) (lf 119311441748167) (lf 3285391)) (node (lf 3422773267) (lf 135801968418983) (lf 4722803382616941264928) (lf 100066027552796)) (node (lf 1286299) (lf 12953452704) (lf 7449960527) (lf 131953610063926)) (node (lf 96218610196615) (lf 4058707078566841466894) (lf 7986896983) (lf 96218610196615))) (node (node (lf 86321394720907) (lf 132504104607917) (lf 53332287348761) (lf 3342661)) (node (lf 954862087250813074) (lf 66524279136297) (lf 131407277777123) (lf 13825064990)) (node (lf 3468267126628559273998) (lf 113812943986823) (lf 4722875450107657584688) (lf 786499)) (node (lf 11879653543) (lf 1712209) (lf 4722911483303528431672) (lf 11879653543))) (node (node (lf 43433863667727) (lf 16308936883) (lf 120960373571738) (lf 10939924496)) (node (lf 118209782145159) (lf 833265998702641304) (lf 66528037642343) (lf 14362632278)) (node (lf 53328528777233) (lf 14027399367) (lf 4501537042520553046066) (lf 14362124374)) (node (lf 783720904639398026) (lf 941365585509941392) (lf 139104597410012) (lf 783720904639398026))))) (node (node (node (node (lf 1138823) (lf 15906218155) (lf 14430150867) (lf 1056863)) (node (lf 113811198713999) (lf 8929043885775664726162) (lf 1810525) (lf 113259361976336)) (node (lf 963870385950048390) (lf 1458346) (lf 132506789159081) (lf 1335402)) (node (lf 53330676293649) (lf 15638077641) (lf 135806129692851) (lf 14362280022))) (node (node (lf 13355835527) (lf 131403384971431) (lf 14295916693) (lf 8658067569)) (node (lf 97316510998665) (lf 4353710855362368127014) (lf 6510338127) (lf 117657945423896)) (node (lf 7969822190145161576596) (lf 4228309039) (lf 139104127393965) (lf 133052584837166)) (node (lf 1417379) (lf 15906480331) (lf 134706483601589) (lf 138553901154406))) (node (node (lf 2885902347) (lf 62126769446929) (lf 135804116164807) (lf 3260709)) (node (lf 12013723795) (lf 1107986675685277846) (lf 133056343859362) (lf 126454307012636)) (node (lf 121506572230805) (lf 811075) (lf 16175194343) (lf 113262583201856)) (node (lf 100617059360903) (lf 131405666967751) (lf 16577880295) (lf 100617059360903))) (node (node (lf 112710479126669) (lf 132504104607889) (lf 119311441764505) (lf 3342691)) (node (lf 47832447000599) (lf 66524816023593) (lf 131407143526567) (lf 868382)) (node (lf 35736342749213) (lf 118211393151111) (lf 132507057660081) (lf 983107)) (node (lf 11879653513) (lf 62127843434513) (lf 2072701) (lf 11879653513)))) (node (node (node (lf 1335435) (lf 1062946280693907596) (lf 14295916691) (lf 1007711)) (node (lf 927820697673220230) (lf 4094107701) (lf 53332555702301) (lf 9664544784)) (node (lf 119307280507029) (lf 11946770586) (lf 67627280851043) (lf 1335416)) (node (lf 106113677861009) (lf 15638012041) (lf 135805995212979) (lf 868448))) (node (node (lf 7305658333200028598407) (lf 1071953480082866318) (lf 14832803989) (lf 8658034785)) (node (lf 7674566190327676371080) (lf 101717107957927) (lf 6375989279) (lf 131951596797976)) (node (lf 1269787) (lf 4722659250934311747616) (lf 138554371571884) (lf 12214362166)) (node (lf 1482925) (lf 14027432077) (lf 138554908508340) (lf 16912449642))) (node (node (lf 10403045515) (lf 106114751783081) (lf 1108004270019068102) (lf 3309875)) (node (lf 14161436819) (lf 1515577) (lf 958565) (lf 10469965852)) (node (lf 990879889489084556) (lf 1745101) (lf 16040911023) (lf 12885770304)) (node (lf 6715398561535624495238) (lf 113813078204559) (lf 16577781943) (lf 6715398561535624495238))) (node (node (lf 918828892453707914) (lf 1466419) (lf 119311374549144) (lf 3309941)) (node (lf 47832447049751) (lf 106115288719529) (lf 9076870068535266394310) (lf 16912449566)) (node (lf 53328528793625) (lf 963883583378350214) (lf 1085498367919390896) (lf 126457662455886)) (node (lf 8560118009301034123400) (lf 114912858316945) (lf 4722929499901061201980) (lf 8560118009301034123400)))) (node (node (node (lf 4764852231) (lf 4058562945784431853582) (lf 16309182611) (lf 974911)) (node (lf 1187857) (lf 16443154611) (lf 14832803997) (lf 138548129792016)) (node (lf 101715094446217) (lf 68723839311917) (lf 1941613) (lf 11677491246)) (node (lf 417827) (lf 113813212455051) (lf 1108019665060905138) (lf 16912449632))) (node (node (lf 110511187370119) (lf 35737416622125) (lf 4353854988144777773078) (lf 8657838145)) (node (lf 7674638256168252833928) (lf 135802102669479) (lf 4722803383716721393696) (lf 10469228572)) (node (lf 10537361555) (lf 106115221553312) (lf 7584211023) (lf 12214640694)) (node (lf 56628540203047) (lf 1695823) (lf 8121147479) (lf 16241328242))) (node (node (lf 13624369291) (lf 132504104607919) (lf 1108003719927611542) (lf 3195205)) (node (lf 117110136283283) (lf 35737953558569) (lf 4353927054535982596134) (lf 12214255646)) (node (lf 3468132018089646800910) (lf 98530627489893313900199942) (lf 4722875450107926216784) (lf 138551351017536)) (node (lf 8486322024707295297670) (lf 1071971074416656526) (lf 66528440164409) (lf 8486322024707295297670))) (node (node (lf 43433863553039) (lf 11289920812058490978322) (lf 14832722075) (lf 83572547584016)) (node (lf 118207768879239) (lf 106115288604825) (lf 9076870068535266164902) (lf 12886237248)) (node (lf 35736342732825) (lf 7047028807) (lf 67627817787443) (lf 13825409102)) (node (lf 11745468587) (lf 132505178579089) (lf 16980541676) (lf 11745468587)))) (node (node (node (lf 11208302727) (lf 97318524510351) (lf 7852499029) (lf 4722915986902753198142)) (node (lf 79724190736521) (lf 1098979476296319124) (lf 139103053717661) (lf 95667712540696)) (node (lf 119309428072601) (lf 11658900734476825231388) (lf 68727060930605) (lf 11677769774)) (node (lf 1466531) (lf 7315497035) (lf 68727597867123) (lf 15435907174))) (node (node (lf 900812294115631238) (lf 62126769446959) (lf 135804250415315) (lf 3293443)) (node (lf 10134659219) (lf 135801968418967) (lf 1859683) (lf 105563585773596)) (node (lf 1269907) (lf 106115221553312) (lf 7449960495) (lf 133053121708086)) (node (lf 127005338443943) (lf 4058707078016750108686) (lf 7986896951) (lf 127005338443943))) (node (node (lf 112709673787531) (lf 132503030833297) (lf 66526426882073) (lf 3211591)) (node (lf 954862087519248530) (lf 66524279136281) (lf 128108608643271) (lf 14362001438)) (node (lf 3468267126078467915790) (lf 127008023060679) (lf 132507192107185) (lf 15435874371)) (node (lf 12416524455) (lf 53331750412365) (lf 4722911483302723125304) (lf 12416524455))) (node (node (lf 96216999387275) (lf 12282388627) (lf 14765670554) (lf 95667175669776)) (node (lf 819738705199775878) (lf 864792845495894168) (lf 108807456308923179341512744) (lf 786467)) (node (lf 53330676293661) (lf 14564270279) (lf 4501537042520552914994) (lf 126458199326806)) (node (lf 4094009387) (lf 1080978823360118928) (lf 139104597410012) (lf 4094009387))))) (node (node (node (node (lf 1204359) (lf 11879686285) (lf 133605092925651) (lf 1056831)) (node (lf 113811198697611) (lf 1482805) (lf 68725987057749) (lf 117657408552976)) (node (lf 1253401) (lf 1458330) (lf 131957033582792) (lf 16107462768)) (node (lf 88521223381137) (lf 14027399305) (lf 134706483716307) (lf 138552827412566))) (node (node (lf 11208417415) (lf 131403384971407) (lf 14832836821) (lf 8658067553)) (node (lf 114910844559501) (lf 4353710855362368126998) (lf 6510338079) (lf 10201333784)) (node (lf 7969822186296669536392) (lf 4228309023) (lf 138554573168844) (lf 11677925422)) (node (lf 1482915) (lf 13758980237) (lf 139104664330421) (lf 16107044970))) (node (node (lf 9597722763) (lf 106114751783085) (lf 118211661586583) (lf 3309861)) (node (lf 14161207443) (lf 9076626847213796245654) (lf 16242204834) (lf 10469851164)) (node (lf 720662262378037388) (lf 11953940565911115726914) (lf 16175194319) (lf 117660629778496)) (node (lf 127005875364007) (lf 114912858267791) (lf 16577880279) (lf 127005875364007))) (node (node (lf 112711552966797) (lf 8855301943827497320616) (lf 119311441666201) (lf 3211625)) (node (lf 30238650327059) (lf 66524816023577) (lf 127008828350631) (lf 16107044894)) (node (lf 53328528793629) (lf 127007486173319) (lf 132506789224625) (lf 16912449603)) (node (lf 15637815465) (lf 62128917192777) (lf 68726792364093) (lf 15637815465)))) (node (node (node (lf 1335443) (lf 1433647) (lf 16309215443) (lf 1007679)) (node (lf 927837190414786698) (lf 7852204085) (lf 68725987057693) (lf 131951059927056)) (node (lf 101715631349911) (lf 35738221977629) (lf 4501501009324950700106) (lf 16912769148)) (node (lf 88521156264080) (lf 8560262142083443769480) (lf 133605898215603) (lf 16107044960))) (node (node (lf 84122371432583) (lf 1071953480082833550) (lf 16443416725) (lf 8658034753)) (node (lf 7674638247921714299016) (lf 101717107957911) (lf 53332690018385) (lf 133051108442136)) (node (lf 17044376608787) (lf 4722659250934311682080) (lf 1957999) (lf 113261912113206)) (node (lf 98967590600866) (lf 15906611405) (lf 2023543) (lf 133057014022256))) (node (node (lf 11476787339) (lf 97318524493969) (lf 972895731106496662) (lf 3277117)) (node (lf 7748434236364146507923) (lf 35737953558581) (lf 1892455) (lf 138548935098396)) (node (lf 990878240020267148) (lf 14228750536) (lf 16040714415) (lf 131954281152576)) (node (lf 8486322024707362447522) (lf 131405532717199) (lf 16577650871) (lf 8486322024707362447522))) (node (node (lf 1171471) (lf 63225610018867) (lf 119311240331416) (lf 3252619)) (node (lf 100615582834835) (lf 106115288719513) (lf 9076870068535266394278) (lf 11678277678)) (node (lf 35736342749201) (lf 1035941177416278150) (lf 1085498367650955440) (lf 13825294414)) (node (lf 1400875) (lf 132505178595529) (lf 4722929499900524331068) (lf 1400875)))) (node (node (node (lf 2617434119) (lf 4058562945784431820814) (lf 1089988771796639890) (lf 909407)) (node (lf 44532435656719) (lf 12416622741) (lf 16980353229) (lf 85772107743256)) (node (lf 119307280490633) (lf 68723839311901) (lf 68727060930667) (lf 113261375242286)) (node (lf 811043) (lf 13758980235) (lf 1099011914909499570) (lf 868453))) (node (node (lf 92919001391241) (lf 35737416622121) (lf 4353854988144777674774) (lf 3162371)) (node (lf 1812127763) (lf 135802102669463) (lf 4722803383716721328160) (lf 10940022812)) (node (lf 10537361547) (lf 12953518256) (lf 7584210991) (lf 126456051843126)) (node (lf 56628003266567) (lf 4058707078566841499718) (lf 8121147447) (lf 138554706460786))) (node (node (lf 13624500363) (lf 132503030849681) (lf 1777753) (lf 3227973)) (node (lf 99516339658901) (lf 35737953558553) (lf 4353927054535982366758) (lf 12885426206)) (node (lf 3468267126628559306774) (lf 118211393167559) (lf 4722875450107926216752) (lf 13825065027)) (node (lf 1384489) (lf 1071971074416623758) (lf 4722911483303528562776) (lf 1384489))) (node (node (lf 25840603750411) (lf 12282405043) (lf 14161633435) (lf 85771570872336)) (node (lf 118209782161559) (lf 864792845495992488) (lf 9076870067985174806694) (lf 1335363)) (node (lf 53328528777241) (lf 7047094345) (lf 64329148424243) (lf 138552290541646)) (node (lf 11611234443) (lf 132505178546321) (lf 16980541660) (lf 11611234443)))) (node (node (node (lf 13355786375) (lf 131403519221931) (lf 14564368595) (lf 2023663)) (node (lf 97316511015053) (lf 1499191) (lf 139103053652125) (lf 100065759117336)) (node (lf 119309428007049) (lf 4362592311) (lf 139104396091597) (lf 126455514972206)) (node (lf 1859747) (lf 6241787981) (lf 112434676543674628493180980) (lf 131956831289446))) (node (node (lf 900812294652502150) (lf 62125695688721) (lf 119311441748119) (lf 3326211)) (node (lf 10403094675) (lf 135801968320663) (lf 63229100089443) (lf 10469531676)) (node (lf 1269899) (lf 581699) (lf 7449927759) (lf 12214796342)) (node (lf 100616656707719) (lf 114912858300615) (lf 7986798679) (lf 100616656707719))) (node (node (lf 95118293049483) (lf 106114751733905) (lf 53332287332377) (lf 3342663)) (node (lf 1237015) (lf 35737953542169) (lf 135805324288167) (lf 786462)) (node (lf 1318945) (lf 118210990497927) (lf 132507191877809) (lf 868419)) (node (lf 11342766217) (lf 53331750412361) (lf 8389615731) (lf 11342766217))) (node (node (lf 113809185431691) (lf 16308953267) (lf 14765605018) (lf 100065222246416)) (node (lf 963853893275631750) (lf 864792845361676440) (lf 108807751456828358694338600) (lf 1335392)) (node (lf 35736342700049) (lf 15638012103) (lf 4501537041969656250418) (lf 14362165334)) (node (lf 4094042157) (lf 1080978823360086160) (lf 1056891) (lf 4094042157))))) (node (node (node (node (lf 1335431) (lf 15906250925) (lf 118211795902611) (lf 1007735)) (node (lf 113811198697607) (lf 4094074931) (lf 53332555767837) (lf 9664462864)) (node (lf 84122774184073) (lf 1392794) (lf 128108541313192) (lf 16241279011)) (node (lf 106113677893785) (lf 15638143177) (lf 134706483716275) (lf 827488))) (node (node (lf 13355901063) (lf 792729753094504590) (lf 16443449557) (lf 8658067521)) (node (lf 114910844690577) (lf 4353710855362368028694) (lf 6376054863) (lf 126454038577176)) (node (lf 7969822190145161576584) (lf 4228243487) (lf 138554573168812) (lf 138550143057966)) (node (lf 1417385) (lf 14832771277) (lf 138554908754100) (lf 16241279082))) (node (node (lf 11476770955) (lf 97318524526737) (lf 135804116164759) (lf 3326245)) (node (lf 12013756563) (lf 1107986675685179542) (lf 827491) (lf 131951865233436)) (node (lf 8117288054694580748428) (lf 1679561) (lf 16175194287) (lf 12885688384)) (node (lf 127005338427527) (lf 131405666967695) (lf 16577880247) (lf 127005338427527))) (node (node (lf 918820095555379338) (lf 8855234388183685070992) (lf 119311374647496) (lf 3309929)) (node (lf 47830836371475) (lf 106115288719541) (lf 131407143297191) (lf 16241279006)) (node (lf 18144022437905) (lf 127008023044231) (lf 1085498367919587536) (lf 117661569302606)) (node (lf 12416524425) (lf 62128917192721) (lf 4722929499901061333084) (lf 12416524425)))) (node (node (node (lf 89070240874630) (lf 61026184060943) (lf 14430134419) (lf 974959)) (node (lf 927837190414786694) (lf 12416622771) (lf 12839492372788570325020) (lf 133050571571216)) (node (lf 119307817394327) (lf 68723839311925) (lf 4501501009324950700074) (lf 100067235512366)) (node (lf 105563922071704) (lf 1663051) (lf 1108019665061036242) (lf 16241279072))) (node (node (lf 110510650499207) (lf 1071952929991475342) (lf 1761367) (lf 8657969249)) (node (lf 7674638256168252850316) (lf 135802102669491) (lf 4722803383716721393744) (lf 10201530392)) (node (lf 17044376608779) (lf 4722659250934043246624) (lf 7584211051) (lf 117659958689846)) (node (lf 1368103) (lf 14832738445) (lf 8121147507) (lf 16107110512))) (node (node (lf 13624270987) (lf 132503030849705) (lf 1108004270019068054) (lf 3309885)) (node (lf 86321931657363) (lf 31339772813337) (lf 65427989127267) (lf 1335326)) (node (lf 990879889489035404) (lf 1630279) (lf 1080995317645164718) (lf 133053792796736)) (node (lf 8486285992611741450374) (lf 1071971074416656582) (lf 1112522164304265398) (lf 8486285992611741450374))) (node (node (lf 25840603766799) (lf 63225475784723) (lf 14832787659) (lf 3187075)) (node (lf 118207768879251) (lf 101717107875993) (lf 8781695141208057757862) (lf 12214255651)) (node (lf 53328528793617) (lf 1035945575462789254) (lf 1085497268139327664) (lf 131955220676686)) (node (lf 58827026571307) (lf 114912858284177) (lf 139104664527069) (lf 58827026571307)))) (node (node (node (lf 9597689991) (lf 4058562945234340462606) (lf 1744981) (lf 909375)) (node (lf 44533509398543) (lf 16443187381) (lf 14832738461) (lf 10200793112)) (node (lf 119309428007061) (lf 68723570745373) (lf 62129722712141) (lf 117659421818926)) (node (lf 1368227) (lf 13893197963) (lf 1108019114164240562) (lf 16241279077))) (node (node (lf 110511187435657) (lf 26941189333009) (lf 4353854987594686316566) (lf 3195139)) (node (lf 3422740499) (lf 100617327796375) (lf 4722803383716452892704) (lf 95667980976156)) (node (lf 10537361547) (lf 12953518240) (lf 7449960551) (lf 12214681654)) (node (lf 100617059377319) (lf 4058707078566841499662) (lf 7986896999) (lf 16912449656))) (node (node (lf 7453250302387237781643) (lf 106114751766673) (lf 66526963769431) (lf 3293509)) (node (lf 117108525703317) (lf 66524816023607) (lf 4353927053985891008550) (lf 548894)) (node (lf 3468267126628559306766) (lf 127007486189767) (lf 4722875450107926020144) (lf 14362001475)) (node (lf 7046897705) (lf 1071970524325265550) (lf 4722911483303528562744) (lf 7046897705))) (node (node (lf 25840603750407) (lf 12148170899) (lf 14765670602) (lf 9663922192)) (node (lf 118209782145171) (lf 864792845495992472) (lf 1908841) (lf 14362001443)) (node (lf 35736342732817) (lf 7047159881) (lf 4501537042520553046098) (lf 14362083414)) (node (lf 11745452171) (lf 1080978823360118984) (lf 16980476124) (lf 11745452171)))) (node (node (node (lf 10134610055) (lf 97318524477583) (lf 14832804051) (lf 2015470)) (node (lf 114908697059469) (lf 31339772796951) (lf 1135028616360984732) (lf 105563317338136)) (node (lf 6789122479188201341064) (lf 4362592303) (lf 139104396091565) (lf 11677810734)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 139104664576213) (lf 133056342933606))) (node (node (lf 900812294652559497) (lf 62126769446957) (lf 135804250415303) (lf 3350935)) (node (lf 12013707411) (lf 828762948696850582) (lf 106993846205060452603936802) (lf 117658213859356)) (node (lf 1286173) (lf 614467) (lf 7449927727) (lf 138550679928886)) (node (lf 127005875314855) (lf 131405666967755) (lf 7986798647) (lf 127005875314855))) (node (node (lf 112710479093899) (lf 132504104607913) (lf 53332287234073) (lf 3244381)) (node (lf 30238650343447) (lf 66524816023605) (lf 128108608413863) (lf 827422)) (node (lf 18144022470681) (lf 127007083520135) (lf 132507057856721) (lf 16107044931)) (node (lf 15637749927) (lf 62128917192783) (lf 8389615723) (lf 15637749927))) (node (node (lf 96216999387271) (lf 133602945163411) (lf 120960373571738) (lf 105562780467216)) (node (lf 963870386017198226) (lf 12013887643) (lf 132506789404873) (lf 15436374118)) (node (lf 53328528744465) (lf 13490512009) (lf 135806129692899) (lf 131955757547606)) (node (lf 11879686315) (lf 1080978823225868432) (lf 1056887) (lf 11879686315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c623dcc40d0895 0x1c423ddc687047a 0x19fa3dec23d0486 0x1ef63de867b0476) (w 0xf7c29984a30769 0x14c4299876a876b 0x1f061c0834c8f7f 0x1f0e1eb837907a5)) (q (w 0x1c723e2c5b109a1 0x1c823e3c79d0a6a 0x1f1e3e385310a7e 0xcba3e4c06f0425) (w 0x6cc26b47cb8472 0x1e2427c87908f9b 0x1e3423086aa8f9f 0x90c19747d18f5e))) (q (q (w 0x1f561c0846c8fa7 0x17523ebc4650699 0x1c3a3ecc4f90b62 0xcba3edc31f063a) (w 0x129425b47dd85ca 0xc840ac47df82e2 0x1b941f386768fc3 0x1f96298861a8fc7)) (q (w 0xb5c15147e78b62 0x6bc26947e9863a 0x1fb60ef85088fd7 0x1f023f7c01f07a9) (w 0x1fce1ea87f1873e 0x1fd61f583ef0699 0x8421c9c3930699 0x70c16347f78366)))) (q (q (q (w 0xf6425b47f981e2 0x1ff611d832e8ff7 0x12da3ffc4570bb1 0x1b52400c3e702fe) (w 0x1142401c729064a 0x16cc3bd480581e6 0x14dc3ce48078b62 0x16f43c148098a5e)) (q (w 0x1c5a403c8070f42 0x1cf2405c7250b66 0x1cba406c5b30b82 0x203640687830b6a) (w 0x1cd23f9c7f307ad 0x1e82407c5b10b6a 0x203e407873d0b7e 0x1a1a408c04b08f9))) (q (q (w 0x12da409c17102da 0xa04007481588ae 0xa5c2d548178336 0x206e11d82109033) (w 0x20761bc838108a1 0x188440fc4f90bb5 0xfa41a648218b62 0x139e27384509047)) (q (w 0x37c0ac48258c3e 0x20a6192816b104f 0x1fc2415c2030be5 0x714276482d883a) (w 0x20c62e6861e905f 0x187a419c2f10359 0x1be400748358b92 0x20e612f833a906f))))) (q (q (q (q (w 0x20ee0998137001d 0x3a41ec70d001d 0x1bf400746f38de6 0x21061b083ce907f) (w 0x210e2fb82070671 0x11f2419c2f31065 0x1f5a422c4950722 0x171422547d788c6)) (q (w 0x15343884847881a 0x12a43b348498e86 0x129c36d484b8db2 0x1e42425c84b0956) (w 0x1734161484d8bb2 0x1dcc2da872c909f 0x214e060810290a3 0x215636985c10db5))) (q (q (w 0xce2378c6f1001d 0xb5c3c14857848a 0xb2242cc7450e5e 0x12541a6485b838a) (w 0x1cbc22b873c90bb 0xb5c3c8485f8e62 0x1e42430c7310e8e 0x6b2431c7770b66)) (q (w 0x21963868727048a 0x190c13986390c91 0x219412587268c73 0x1be637c81ac8c93) (w 0x20cc0cc819b0605 0x1c3638681ac90cb 0x219e36d85b30dd1 0x1b4c434c5b50dd1)))) (q (q (q (w 0x67c31f864690d7 0x191e2e3861e8c7f 0xaac007804b045d 0x7cc1838303018e) (w 0x21be18e86d290db 0x21c625484a10db9 0xc0a439c13d060d 0x21de19a887583fe)) (q (w 0x20fa43cc0510605 0xb2243dc71903ee 0x1c4243ec1970336 0x16d43a8487f8646) (w 0x16d43c848818e52 0x16e43a748838e62 0x153430f48858e8a 0x22261298334910f))) (q (q (w 0xf52445c52d0c3d 0x18843c8488d86c2 0x18ac374488f8c4a 0x18bc3c848918dba) (w 0x18ac3a848938c52 0x18b43c848958e8e 0x13ca44ac8950c66 0x1cf244bc1bb0a02)) (q (w 0xce244cc7310c56 0xee436c489b84b2 0x227e1cb8476913b 0x2286372852f0dc5) (w 0x228e0e2854b09e5 0x186a452c1c5045d 0x15043a148a78bba 0x1b5418f86d09153)))))) (q (q (q (q (q (w 0xc8419387109157 0x56444e48ab9156 0x1bb6376800e913b 0x21f62e6887d001d) (w 0x2f4215814301b5 0x22b621a87448287 0x21c43bb84a50db5 0x1e2425286e0915f)) (q (w 0x1b9c25e86e29163 0x1e3c25e878a9167 0x36a45ac8b3094a 0x129436748b78522) (w 0x125c0a348b98dfa 0x1e2431587a09177 0x22fe0fb822a917b 0xc9c10a48c1810a))) (q (q (w 0x73e0cb81ce9187 0x15ac2b483830a0d 0x14dc29887a4918b 0x16f42db8780918f) (w 0x1e3431587ae9193 0x9d418148939126 0x3b413d82c29197 0xe041c3856c919b)) (q (w 0x1e9429d8720919f 0x14d4297871e91a3 0x115c39248d191a2 0x14ec3c548d38e2e) (w 0xffa46bc71911ab 0x176246cc3490696 0xd941ea48db8b36 0x1b0418a832a91bb)))) (q (q (q (w 0xbec0d482f691bf 0x69c0d582f885ef 0x186430187ca85f7 0xe3c200848091c3) (w 0x239622d85d891c7 0x237a473c15d11c1 0x180c4738687030a 0x237e0ae87930c32)) (q (w 0x1b0411680231075 0xcbc18a8231060a 0xd3c26b81af0656 0x15e4200826b089a) (w 0x180c30e85ad0aee 0x1bf430c86150c16 0x166c2e48789097a 0x1c643bb85c50f1e))) (q (q (w 0xbdc086811b11be 0x17343c582cb0e8e 0x1e443c988710eee 0x31c14142f782ba) (w 0x85a46fc303060e 0x7cc38c81b300de 0x186430a88df03da 0x1b743c487310dfa)) (q (w 0x239e37e82f11066 0x12f430585ad0af1 0x1e4c2cd878b0f12 0x4e40c648e98f22) (w 0x1132473c09311ce 0x9423a884d08aa 0x20c1b1822d07ae 0x4ec0fc8769107e))))) (q (q (q (q (w 0x62c36e82fb0956 0xc0c02888e70d0e 0xcc4474826b060a 0x180c30e85ad05ee) (w 0x17342e486fd0596 0x1ddc2e2878f0b36 0xbde3c8879310e2 0x239e023804d0151)) (q (w 0x1e34475c5150a1d 0x7b402881f904a6 0x185430583050606 0x1e32476c78b0dfa) (w 0x187428985150ad2 0xbec476833891df 0x1e4c3c58789097a 0x1724474826b05ee))) (q (q (w 0x1ddc2e685c50f1e 0x21d419c48ed90e2 0x23a413588ed1066 0x17143c785c90dfa) (w 0xbde17b88710eee 0x20ce30a860b11d5 0x180c197816d0db9 0x1e3412a86870c32)) (q (w 0x7b402881f91066 0x12f437e83050606 0x1e3c3c585c90f12 0xa3c11887770b8a) (w 0xb2c0f082f50356 0x21d63bb85cd0e8e 0x144c47781e91189 0x1874419850f0f1a)))) (q (q (q (w 0xc0c0f686150c16 0xbdc43a88e904d6 0x17143c4878f097a 0x1ddc3c9878b0b92) (w 0xea429542f790e2 0x7a4419c56d0ad2 0x23a6283856c90eb 0x231429583470752)) (q (w 0x145427c855291db 0x100c22648ef8dca 0x69c0d582f491e3 0x120422183d691e7) (w 0x1294251861d0db2 0x23de13d830491eb 0xf2c47cc7d70899 0x103c07784810722))) (q (q (w 0x23f6200857691f7 0x16b41b180f3089a 0x1714373859b0c16 0x11842ec48ff8fae) (w 0x23fc481c6971203 0x16b41b183d70722 0x128c36c86030c3a 0x12942e286e70b36)) (q (w 0x241e28a85e6920b 0xd541ea83ed0dca 0x11ec2418493069a 0xe5c1c8800f081e) (w 0x1874482883b11ea 0x1b6445c860b0c06 0x1714373859b0946 0x240a482c4a5115e))))))) (q (q (q (q (q (q (w 0x16b41cb800f11f6 0x129425186d90c06 0xd341f688ee9207 0x185430183a707b2) (w 0x240c47e848091df 0x166c30585ad1076 0x20ee25285c50dce 0x11f41e7840311dd)) (q (w 0x1b92477c61d0902 0x8c411e85130ad6 0x182c30e82150a1a 0xd32484c6190c2a) (w 0xf04484490b8806 0x23ba1e0c06d071e 0x19dc0d983c10272 0xd8c04380810da2))) (q (q (w 0x1b6445c89051076 0x22c42e686d30946 0x20ee25288af0b92 0x11dc21283a7093d) (w 0xf3c2bb8401089a 0x12c0448363003e 0x22bc305861d0b5a 0x23bc2218480920b)) (q (w 0x21c040890491df 0x4ec45c804b001e 0x241645785c50dce 0x4f4007836307ad) (w 0x1874477813b120a 0x166c2e488b11172 0x1bac45785c50dce 0x11840ba84b891df)))) (q (q (q (w 0x23fc1ea869707b2 0x1b64301861d06c6 0x12e624684a50946 0x109422680c30609) (w 0x4ec207847b093e 0xe5c1c884b9001e 0x22e425186d911de 0xb2c371883b0d66)) (q (w 0x22c42e288b30dd2 0x129437588af0b92 0x9ac2bc48ff85ee 0x10ac47f8449019a) (w 0x103c09d847b093e 0x22e430584b9001e 0xe5c2d686e70b36 0x20ec35988ef0722))) (q (q (w 0x22c42e288b30dd6 0x1ba437188af0b92 0x129425186d90596 0x4ec481444985ee) (w 0x6cc1e044b9800a 0x21c04086d10cee 0xe5c22484b9001e 0x1b9c2cd883b11de)) (q (w 0x171436988b11166 0x1b8c36c85cd0b92 0x1ba445788b90dd6 0xbdc25284a30596) (w 0xf060f4838c85ef 0x155a224c2310425 0xf5247fc3e7047a 0x17143cf490387b2))))) (q (q (q (q (w 0x170c3c049058b92 0xc12482c9050ef6 0x78437c4909851e 0x243e0f68216921b) (w 0x4320866f0c69 0x18d60f781f1033e 0x85a320c4f70bad 0x7e4181466f8c6a)) (q (w 0x584470874710ee 0x1b0441f80810d0e 0x12ac09c813b0ed2 0x1bf4182804b0dba) (w 0x2386135820d05ee 0x19dc09d8081001d 0xc2c02588b90db2 0x18d2488c4a50946))) (q (q (w 0x83436b80890022 0x9ac0c9830b0096 0x24c11b86df03da 0x85c10a81ed1222) (w 0x186430a827104da 0x1b9c252826b00da 0x1b8a11bc8e1094a 0x8dc136c78b094a)) (q (w 0x8dc2e288ae846f 0x18d62cd86e8846f 0x18642d682370545 0x3c25c88ee846f) (w 0x21c042883b0b36 0x1b8c36886e90dce 0x128c25286d90dd6 0x12e645785c51172)))) (q (q (q (w 0x23ec35280df054d 0x1da430c85ad0276 0x21c042883f0956 0x1c6436e84ab0ed2) (w 0x22bc2e288b50972 0x182c2bc4237846e 0x20ec13583049077 0x1e442cd883b8b5a)) (q (w 0x22d425c878f0f26 0x8dc0d988af0b8a 0x21c042883f0276 0x1c6436e84ab0ed2) (w 0x22bc2e288b50972 0x22c211bc2370366 0x8dc25cc8af0b92 0x23862e686d2846f))) (q (q (w 0x23be45784a5046e 0x23bc39885cd115d 0x8c410a4237846e 0x3c008866e91df) (w 0x186430a82710276 0x1e1c3ac86fb00da 0x182c2bc804b0dfa 0x9c609d883e8023)) (q (w 0x21c38c81b30021 0x1da425e804b04e2 0x12f441d40118956 0xb4436e80110f16) (w 0x1e243c7859b05b2 0x17242e287310f22 0x1e4c3c588af0b9a 0x3a008c2370b5a)))))) (q (q (q (q (q (w 0x21445c869711f6 0xb4609d800e84e3 0x21c04288b904e2 0x9c625284a30db2) (w 0xcd216cc187066d 0x1b4436a81b311de 0x1b417b86190c2a 0x173c13882d7094a)) (q (w 0xb6c2b8829d099a 0x8de25c8011046e 0x8dc00884a50dd1 0x1ea416b874a846f) (w 0xbde31a86ea84e3 0x12e63d985c50f05 0x8dc45785c50dcd 0x1e0211bc011094a))) (q (q (w 0x1cea31ac72f0b8e 0x18d631a85cd0b8a 0x129411b88e1115d 0xde41b740118022) (w 0x7e40ff8334846f 0x1bf613582a88cdf 0x2402470c3e70aad 0x14542f648ef85b6)) (q (w 0x240601383d48bdb 0xf4a488c2db054d 0x127a11bc3d7046e 0x9ac1524913883e) (w 0x245e118832e922b 0x246616a82d70d5d 0x73248dc4bd0a21 0xb5c38841cd832e)))) (q (q (q (w 0x16b447e491d8e1e 0x1e3c3c8859b0c16 0x1bc38c48fd8b8a 0x3740128151045e) (w 0xb6c426491f8c3a 0x113422a87d70d4a 0x186430185ad123e 0xd8c3c885cd0e62)) (q (w 0x1a1c0b084ab0ed2 0x7b428a878d07e2 0x185430585110a1a 0x17143c787910b36) (w 0xd8c1eb838f07aa 0xe4430e84ab0ed2 0x1b0441f836307ae 0x4ac09d8139027a))) (q (q (w 0x1e442cd861d1076 0x1da447e85c50f1e 0x1e4c3c586dd0956 0x22c42e288b50022) (w 0x176241dc8af0b92 0x9ac181484d85b6 0x166c30585ad0af2 0x171425286e70dd2)) (q (w 0xd8c02882d091fb 0x14441c783d711ea 0x182c30e88fd03da 0x128c36c88b90c2a) (w 0x129437586e3094a 0x171445888b51076 0x4600888af0b92 0x85a168c3ed0699))))) (q (q (q (q (w 0xb5c197483b8366 0xf9c11e855891eb 0xa8a47ec6150c06 0x129436c491f8366) (w 0x12ac36e49218946 0x17c2490c9210ed2 0xa411649238b32 0x249e11d8556924b)) (q (w 0x1a92494c7d7024d 0x1b52495c697094a 0x1294369492d85ae 0x172c261492f8e62) (w 0x1eec10944c38b8e 0x24ce11e82129263 0x11dc42ec49110b9 0x18544988718926b))) (q (q (w 0x22e400749318c32 0x6ac2d4882a926f 0x24ee09d84809273 0x1b8a49ec4270b51) (w 0x185430584a50a22 0x17142e488b1116a 0x14443c5493f915e 0x22d430a860b127e)) (q (w 0x22bc2e285c91162 0x7b449d838f127f 0x85249dc8af081e 0x4ec18349418366) (w 0x24ee49b893b1287 0x11324a2c0df0549 0x1f024a3c7d701de 0x11dc1e78491092a)))) (q (q (q (w 0x7e418349498c3a 0x11cc18282830356 0x22bc2e285cd1172 0x253614985f49297) (w 0x7e246fc30311be 0x253e2fb88df0406 0x252c2e285cd1172 0x21c00883631292)) (q (w 0x10ec49d80051242 0x144c4914949915e 0x24e40fc49238aee 0x237c23883069297) (w 0x252422684031296 0x24ec1b18087003e 0x173449088b90022 0xc1a49dc8af0b8a))) (q (q (w 0x24ec0258949809a 0x11bc4a588de9277 0x110c20183d7072e 0x237e2e285cd0c3a) (w 0x254638c84a50da1 0x11ea4a9c5990be9 0x24dc24889558276 0xe441aa8363069a)) (q (w 0x4430e83d307aa 0x255e49d8921115e 0xf5c09d8363126d 0x2484457861d0902) (w 0x12444a549599276 0x253a4adc47b060e 0x17344ac895b08e6 0x248449d88df0b8a)))))))) (q (q (q (q (q (q (q (w 0x253e00888af1172 0x253c09e83970901 0x22e4457801111be 0x227a46fc93b1242) (w 0xf5c221835510ba 0x21724a7c61d072e 0xf5c23b895986aa 0x14a42fb495b8c3a)) (q (w 0x17c24aec34d07da 0x24e42d4822b040e 0x24e61ea895d0356 0x1874221840308de) (w 0x24e24aec3910b8a 0x171430e834d06aa 0x80c103822a9273 0x424afc5f70c3a))) (q (q (w 0x109c22649618bee 0x4ec49b80250bea 0x25842948563045a 0x11ec4a7861d077a) (w 0x24841c8893912ba 0x24ec46f895f115e 0x76411549398022 0x253c49c895692c3)) (q (w 0x248449d88df12ba 0x74249cc011115e 0x8ac11781d9004a 0x7b449f494f8c3a) (w 0xf543f8844d129e 0x24e4248834d06aa 0x18741c7839112ba 0x24ec2e485cd1172)))) (q (q (q (w 0x237c00888af1242 0xf5c221895a9173 0x22bc490893b1172 0x8ba008c0110c3a) (w 0x144c286444380a2 0x237e48886a49173 0xcd249cc4210829 0xfb41ea493b85d6)) (q (w 0x158e2b18528927f 0xa8a4a7c4ff0acd 0x10a42fb495784d6 0x257645c856692b7) (w 0x155a4b1c4f70bb5 0x8e434649658462 0x116c2ed49678e42 0x83411d896692d3))) (q (q (w 0x1844301881e92cf 0x25b62cc85d692d7 0xb6c3a8496f8bea 0x1d1c25286d492e3) (w 0x25d6206848092e7 0xf5a4bbc5150aad 0x21024bcc54906c2 0x13e42eb48418a92)) (q (w 0x94014845292f7 0x25fe212834c92fb 0x26061d3881d089e 0x260e010802907a1) (w 0x11424c2c355079d 0x794283482d905a 0xd324c3c5670ad6 0x114a4c4c4270712))))) (q (q (q (q (w 0xdec1a6498b86c6 0x263e2cd8576931b 0xbf24c8c91b0e91 0xe8423d4993834e) (w 0x265e0d984d2932b 0xf424ccc26b0615 0x248c286499b8722 0x267627c85549247)) (q (w 0x73a4cfc02707a1 0x268e16189a183b6 0x1a6400749a58592 0x269e2cc85d88d33) (w 0x152c26049a98b26 0x26b627c89969357 0x26b202ec05d0289 0x3a4d6c6150c22))) (q (q (w 0x78417c41a18342 0xd324d7c339066e 0x9f416449b18706 0x26d627c85589367) (w 0x1a144dbc23d0429 0x26ee13e830a9373 0x113a4dec3e7096d 0x20124dfc40d0b8a)) (q (w 0x10a42c748058fae 0x270e204847b1383 0x113a4e2c5e10e3d 0x19f24e3c45306f6) (w 0x67a4e4c70f00de 0xa2614485730c72 0x5522b9c60b02a9 0x265424046398256)))) (q (q (q (w 0x23be2da88ee932b 0x272e25480e102a9 0x186a4e6c27d0b2d 0x189430d49cf8b5e) (w 0xe0c1bc84f293a3 0x11dc029839893a7 0x16242d449d588f6 0x18b419549d78526)) (q (w 0x276e318861a93b3 0x177c29785150a19 0x277614983028a1b 0x176a4efc07102ad) (w 0x278e27c89e188c2 0x8ba4f2c36108a5 0xf4a4b0c54d12c2 0x186a4f3c0530096))) (q (q (w 0xf7c2a949e98b62 0x27b6071843493d7 0x27be03883e1076d 0x10d24f8c07102b1) (w 0x3ac0aa49f381d6 0x97419d49f5864a 0x27e627b84d093ef 0x12ca4fdc3e1096d)) (q (w 0xd4421a49fd8906 0x280624684b293ff 0xb1a501c12b1395 0xd12502c1bd05de) (w 0xb408f46598cb2 0x2826192870e940f 0x1f12505c7d90e41 0x1c843e387c589f2)))))) (q (q (q (q (q (w 0xc944a24a0d8e3a 0x283e0b784b6928b 0x1c72508c4f909a1 0x5742594a0b9416) (w 0x112c013844e9427 0x285e0c084b2942b 0x28661e98023079d 0xcea50dc2cb0bad)) (q (w 0x187412f856d03d2 0x287e1ec8552943b 0x288650a836d0895 0x288e1e78a1906dd) (w 0x186a512c455095d 0x940e74a278b7a 0x11da0e7c2c10586 0x27aa514c3ad0746))) (q (q (w 0x5bc36849eb8c5e 0xb02516c67b1457 0x234c2594a2f85d6 0x28ce1ef84ae9463) (w 0xd1251ac1bf09d9 0xd9427a46558caa 0x13ac3f684f4946f 0x28e601083d48fdb)) (q (w 0x55251dc1550da1 0x195c1a24a3d81be 0x165c14985aa8caf 0x18a42ea4a3f8b1e) (w 0x1c5a520c4f90b62 0x5c43684a27944e 0x291622a84b29487 0x5bc38882630cf5)))) (q (q (q (w 0x4f42404a4782e2 0x292e1a884d09493 0x17c2526c45b0ba9 0x28243684a4f8922) (w 0x2946075870e9413 0x187a529c1e90669 0xd842254a558b86 0x282e505872494af)) (q (w 0xcba52cc34f0771 0x14b430d4a5b85aa 0x22de05f88b694bb 0x72a260c19d0981) (w 0x65c0e941cb832e 0x13160ce84c483a7 0x7e2141c19b0505 0x65c0e841f98332))) (q (q (w 0x228e2e588a283a3 0x26aa261c19d0985 0x171c4e649ab833a 0x27962e489e4939b) (w 0x13ea4d9c5c71365 0x132c2ce44fb8992 0x1f7e31987de8b3b 0x9ca27ec4c909f9)) (q (w 0xcf41a942738326 0x6560ca84be86a7 0x230225fc4a51051 0x18ac47748298a9a) (w 0x23be0788a049183 0x19ba400c62f1001 0x18bc4de466f8332 0x1f6631687d8940b))))) (q (q (q (q (w 0x2092144c4cb0511 0xc9415248258b92 0x2986250843494bf 0x12da531c6330965) (w 0x12ac4ef4a658946 0x299e252815493bf 0x27ca534c5310aa5 0x68c43649f38b82)) (q (w 0x252e0cc894a90db 0x27b24f1c62b13c5 0x25cc45649ed88b2 0x212e425889c915b) (w 0x231dc63b0001 0x18dc000463d8c7a 0x18de321819e8003 0xd120cfc645033d))) (q (q (w 0x19c400043458ca6 0xd1633883448003 0x18da321c66d0ca9 0x198431d46378cd2) (w 0x191633086568c77 0x3a31ec6510c79 0x6940074197832e 0x6760ce800e834b)) (q (w 0x3a0ccc199001d 0x68c007419b8336 0x194637a800e8347 0x3a329c6cf001d) (w 0x1c2400746558dfe 0x1986382800e8caf 0x3a334c6b5001d 0x1c0c007466d8e16)))) (q (q (q (w 0x3e33c800e8ce3 0x6b2003c0070359 0x340d6400b8016 0x131c1a18194801b) (w 0x6b621089d6832b 0x1fa2263c3a90ac5 0x12a44fa45638b6a 0xa260c982888cf3)) (q (w 0x27ca35ac16f13bd 0x16c44f146cf8952 0x1bfe2e089ec8deb 0x23a2381c5370c35) (w 0x1c162958207034e 0x1c2600580070335 0x15aa385c54507a5 0x1440fc47e9875a))) (q (q (w 0x23a64d082c8913b 0x192a4b9c0c90609 0x3ac21949d78c76 0xe4451149e38da2) (w 0x27ce2cf85f493db 0x2702535c51d130d 0x10842cb49c1883e 0x3ac52f4a6d8b22)) (q (w 0x29c6468861a94df 0x186a539c5430c3d 0x55c3684a758a72 0x29e6405861a94ef) (w 0x159c2b682070a55 0x29ee2a4861e8a57 0x39c31e4a7d8e2a 0x18fa074c15901d2))))))) (q (q (q (q (q (q (w 0x29d438f43138626 0x29fe02681f894eb 0x186a48bc9170ad5 0x150c52a4a818b6a) (w 0x3400386ec9507 0xbc412c8a858016 0x2a1e19b833905e6 0x562544c1691395)) (q (w 0x177c30d4a8b81d6 0x2a3e28e85f6951b 0xc12548c5df14e1 0xd9c2294a9384fa) (w 0x2a5e176869a952b 0x292a54cc5450c3d 0x14cc2a94a9b8a6e 0x116c0708432953b))) (q (q (w 0x25962898964953f 0x1142550c4210be9 0x840cb4aa381ba 0x297652e861e954b) (w 0x150c553c5cb0c3d 0x2aae02786ec9553 0x10c2556c59b1481 0x1c40a94aaf8802)) (q (w 0x285406086ec9563 0x178430d4ab3889e 0x2ade2008432956b 0x11ec06080530dd9) (w 0x2ae62278a1508ee 0x56255dc4f914d1 0x16dc30d4abd81c2 0x2b06095847a957f)))) (q (q (q (w 0xb62561c12b0cf1 0xc94455870f05da 0x2b1e0118452958b 0x1c82564c17b14c5) (w 0x75c27d4a339466 0x126c24e834c89f7 0x172427f84ea9597 0x15e2566c35b0a86)) (q (w 0x3d40e54acf8976 0x2b4e131833895a3 0x6040bf87110cf6 0x6542bc4ad582ba) (w 0xbcc1788a84832b 0x15ac1c1856895af 0x2b6e14c812495b3 0xa362ed828d0b39))) (q (q (w 0x17142cf84050b1d 0xa3614685d495bb 0x164256fc0f508a1 0x57425b4ae18b42) (w 0x2b961d1839895c7 0x19942ea84fb0bb1 0x14e438f4345868a 0x4cc37644fb94f2)) (q (w 0x190c32f848e8ccb 0x1c3c2e582c2891f 0x3742bd826b053e 0x3cc229429f8596) (w 0xe94055457b86ce 0x197e07c8a948c87 0xe9408d811d0155 0x1fc44ea846d058a))))) (q (q (q (q (w 0x109c1bd84e50cf6 0x164c2cb84530d6a 0x31c07b86d10122 0x14c559865f0dda) (w 0x103423b847b0256 0x16bc38e870f0e46 0x29d42d685b10b6a 0x13ec24187250766)) (q (w 0x10342e28ab88123 0xa7e14f8432823b 0x1c3c2d88aa90e39 0x29d40488a330b6a) (w 0x11c42fb40918e4a 0x13ee2cd8906858b 0x3d4483c40d089d 0x16d42d7870f0e46))) (q (q (w 0x118434d8a750b5a 0x1c94048845511a6 0x29d60e482c88123 0x16a253cc03503d5) (w 0x22dc0924a958526 0x2444e287229567 0x13d41be84ec9573 0x2ba61ef84b695cf)) (q (w 0x2754575c3a30bed 0x177c39383b308ee 0xe62576c0910e3e 0x9f453a4aef95d6) (w 0x15cc06e80eb0e1e 0x4e435b86d102ca 0x1bb4577847d0256 0x1c7c2ef87270b86)))) (q (q (q (w 0x278c3874a758826 0x11f402a89bb13c7 0x1c5c3038a75027a 0x13ca53ac40111a6) (w 0xecc53a4aef92c6 0x29d655c8aed0122 0x2bb62fa85890609 0x29d42418a731465)) (q (w 0x28ce55c88d30b86 0x1c3a53ac4c11399 0x1b440b28a7513ea 0x11ec09581390d6e) (w 0x27d638b8ab91466 0x1c7a578c1390609 0x244579c7270bbe 0x12cc0b286d095eb))) (q (q (w 0x120c57a84990d6e 0xd4455788d313ea 0x2443038a330e3a 0x11424fac8d30e2e) (w 0x1b42519c5c906ce 0x17dc3934aaf94ce 0x1c7c4ea85df0746 0xecc55c840d08ee)) (q (w 0x12ca57ac9f50122 0x112c232869b15aa 0xc1a56ac5c50906 0x4f44ba8af780aa) (w 0xd6c2608597102e 0x2be620685c506ba 0x2be4225845515a9 0x17142068af310ba)))))) (q (q (q (q (q (w 0x120c512844a95ab 0x1c7a512c3df0b8a 0x13e45068a9d0a16 0x28941a7835b0e3a) (w 0x1c841ef8af310ba 0x2bd455c840d15aa 0x2464fa80910e4a 0xc12285c135060d)) (q (w 0x3bc37649f58c72 0x32420a4a0d81e6 0x32c4b94a2588fa 0x14aa54ec41512e7) (w 0x14ae1a3854309fe 0x32455cc39908f9 0x2b564ea84150012 0x2bce2e3827d0581))) (q (q (w 0x49c09480bb01b5 0x24604887188177 0xd3257ac48d0969 0xcea57cc4970926) (w 0xf7c25a4afb84c6 0x2bfe1ae845095fb 0x248a580c0290395 0x11ec23e8401071e)) (q (w 0x13b458084ea9247 0x2c0e09581569603 0x19e2582c0f91465 0x2c1e2008ac19582) (w 0x1f0621283a70f81 0x11ea512ca2508ed 0x1ac0564b098266 0xc1c06382829617)))) (q (q (q (w 0x9ec1644b0d8606 0x2c4601a8126961f 0x165a51dc0dd1475 0x6045314b138826) (w 0x2c5e2a7861e962b 0xd3258cc0dd14cd 0x2a3438f4b1b874e 0x2c7603080a8951b)) (q (w 0x73a58fc51f0be5 0xc07d4b2184fa 0x2c960b586d09647 0x2c9e2a4836109d5) (w 0x289253bc06d14ed 0x1fbc2284b298722 0x1f437647ef86c6 0x290c3884b2b8102))) (q (q (w 0x29f60488a7c965b 0x1c0a594c34b1651 0x2cc638f8b2f8bc2 0x2cd653e8b338e3a) (w 0x21043f78aab07a9 0x4bc0744aab86c2 0x7409240e982ae 0x29da097c36f004e)) (q (w 0x78c01d4b378256 0x2be423e4b398676 0x2aac06284509677 0xf4a555ca5706c2) (w 0x6b42fc4b3d809a 0x1144506869a967f 0x2b42506c45508c2 0x2834228869b0006))))) (q (q (q (q (w 0x2792506c45508c2 0x1bb40e5840301ee 0xe441cb8021069a 0x2aac42083d5070e) (w 0x2aae0ef83610a92 0x332568c5af14e1 0xef423b40d181a2 0x2d0e381871c9683)) (q (w 0x1c8c39285af1669 0x2d160c58336966b 0x1c942d785c91665 0xa92599cb350e46) (w 0x2d1448e45758aea 0x2b5c5a24b358596 0x5745438b2c95af 0x12cc543cb250d36))) (q (q (w 0x234c392872315a2 0x1c8c4e287191666 0x2b4601081ca938b 0x1c7a596c189066d) (w 0x31c23d4a919522 0x95c4324b338b26 0x290c38883370672 0x2c941f3869b0cf6)) (q (w 0x1c6425984af02ba 0x3dc2274a438e42 0xd8456f4b478822 0x16c42da871d0e1e) (w 0x234c1b087b895bf 0x2d26048871508aa 0x1a6c56f8a8d0e4d 0x1c5422a88d308c2)))) (q (q (q (w 0x290c5a487c70122 0x2a363928719138a 0x2a343dc89590239 0x1c54521845511a6) (w 0x1ee64e287190122 0x2612168c3e905a1 0x177c381495987da 0xd2c23347038e3e)) (q (w 0x2a6438a4985868e 0x1c123dcc7b90122 0xc2a382c9870746 0x126c2fa49878502) (w 0x28c62e28a309487 0x1c3c16d8b350d35 0x16b41f3867b0bb6 0x13e42e288d30b8e))) (q (q (w 0x1c942e1871d0e42 0x2a362e288d3095e 0x1ee45468a871461 0x2aaa3dcc719138a) (w 0x2c9c27a84f7143e 0x177455f49c586c2 0x16bc3924a1f91a2 0x114c1e584789463)) (q (w 0x13d42808a0c88f3 0x2982506c361164e 0x1c6c1a285d506e6 0x27121a2c5510e26) (w 0x145438e85490b92 0x1c7c26288d1143e 0x1c8439180910e2a 0xd941eb471b8e4e))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c2dc8a70938b 0x1c9c39185dd0e36 0x1c942cd85d48e37 0x28c42e48b2709ee) (w 0x1c7c39385dd1686 0x24438a87171462 0x17245068724943f 0x28c450f8b430a8a)) (q (w 0x24438a87190e2e 0x283638f87270bba 0x100444f866508f5 0x13dc275829f06ca) (w 0x120c2dc85d50bb2 0x15142ee848d0d6e 0x1ee42cd80910e2a 0x29441a2429f8e32))) (q (q (w 0x1c942cd829f0b96 0x1ee42448485099a 0x131450685b90e32 0x2d0c391871b0e4e) (w 0x28342dc871f0bba 0x1c8c38d8727098a 0x1314506842f11a6 0x1b4439187190e36)) (q (w 0x1bb458c898a853f 0x11ec09581330da2 0x120c2e2840d113e 0x24438a848d0d6e) (w 0x1c643dc8727053e 0x19960e48a36868b 0x202a38dc4131611 0x28e4279480b868a)))) (q (q (q (w 0xd341b283ed09fe 0xe5c1c884090dda 0x170c2a4847d08f6 0x152453b83d4941b) (w 0x4dc37683650256 0x1c6c4058a91141a 0x1c9c24686b7053e 0x1c543dc84830e32)) (q (w 0x1fee38c87fb0122 0x1fec38e85bd0e05 0x234c39383450e2e 0x295a1a2c719068a) (w 0xd842e48451018a 0x32406089e48e07 0x13ac1c387ec8ff7 0x27940958a3a8fdb))) (q (q (w 0x2cdc1eb480b88f6 0x100c1a68391108a 0xe0c1b085491016 0x131459384f51556) (w 0x1ee424185c906c2 0x24438a8549068a 0x1c3c33c86d09017 0x202c38b8a7d0b96)) (q (w 0x120c200847b0256 0x7640e54a0d8f72 0x29f42e589e2943f 0x1c8c40587170b72) (w 0x1c6440588d3141a 0x1c742db8b309017 0xa32405c7231016 0x282a146c6450cd6))))) (q (q (q (q (w 0xd2c29449e38b32 0x279406e8aae9417 0x28ec2294a0d8256 0x130456e846d06aa) (w 0xe4409587d7141a 0x474206847708f6 0x1ee424187190b8a 0x24438a83451016)) (q (w 0x28362e18a7a823b 0x28c640585c314f9 0x17d251cca050cf5 0x28ee1a287b90906) (w 0xb2c48e866f0605 0x16042c1889f0bb2 0x1ee4241861f0b8e 0x1c5c2de80910e2a))) (q (q (w 0x1664518871d023a 0x202e4058a3b0e4a 0x202c2a289e30be9 0xd1408e8a3111a6) (w 0x120c38c80910e2a 0x295414f411d8f72 0x202e5958a2c868b 0x177c3768363144d)) (q (w 0xf4c1ea871f072e 0x1adc14f871b1016 0x1ee42418727091a 0x24438a8719023a) (w 0x24761a287c70e3a 0x16b42de88050e2d 0x227c1de86ed0c36 0xd342ef840908ee)))) (q (q (q (w 0x19ec1f583ef0e3e 0x1c6c08e8b250d36 0x1c5424686b7053e 0x120c38c87270122) (w 0x1c7c29b891d0f72 0x1c7438c811d1456 0x291c3684345868a 0xe5c376801d0162)) (q (w 0xd141f883d307aa 0x202c515867b02ba 0x1c54241829f0e36 0x1c9c24686b70122) (w 0xa7e38c811d0f72 0x186c38e85b10e49 0x177c14f852d0a92 0x24438a87270e3e))) (q (q (w 0xa7e4218ad68123 0x1c421a2c5ad0c3d 0x5743688171053e 0x4740488b250d36) (w 0x28b438c87b90906 0x1c8a048c11d0e32 0x205c182411d91b6 0xd341d68566853f)) (q (w 0x24431587248ddb 0x1c6e06584148123 0x17ca048c0910e31 0xf9c57a471f840e) (w 0x202e50086b68f73 0x24760ae81891471 0x57404886051016 0x278e0ec82669017)))))) (q (q (q (q (q (w 0x200454282570cf5 0x2b14387869b05ce 0x289e0f08091064a 0x236e309860511b5) (w 0x1a2513ca270da1 0x2a5c3874a2b874a 0x12d2516c32502d6 0x12ca33dc67b07ce)) (q (w 0x28c60ae80910c0a 0x19ea51cc719066e 0x1c94230869b0316 0x1c8404886051472) (w 0x19ee38c833702ba 0x1a6c39284611015 0x19ec24686b7030e 0x1c643938721066e))) (q (q (w 0x181451684b28cf7 0xce2405c6d10122 0x202c24686b7144e 0xbb4504480b8e42) (w 0x1c94230869b144f 0x28c4405c0911016 0x28b639387190cf6 0x28b4246891d0d6d)) (q (w 0x1c6433d880b0e42 0x118439246b78e4e 0x19ec513869b0d6e 0x65a33dc7190122) (w 0x130235bc025018a 0x1142405c22d038e 0x27f423e491d86c6 0x1cdc29c872c945b)))) (q (q (q (w 0x20341b0880e9463 0x28ee0fb83069473 0x298a523c1ed0425 0xb9439e4a51891a) (w 0x296652c845094e3 0x12da53bc0510331 0x11d41eb4a7d88c2 0x114420e87f2950f)) (q (w 0x1cf2546c98b06c6 0x11845024a9188c2 0x25de2978976952f 0xcb22f6c5df0bd9) (w 0xc3c1954aab8476 0x8d40cf4aaf85be 0x2c37842338466 0x4e41834235801a))) (q (q (w 0x2b1629c8736957f 0x2b5e2758a830989 0x1fcc262821f09dd 0x1c3c39a8ad70b86) (w 0x1cdc467853b0a6e 0xdec1c383490a5a 0x287a562cac50e5a 0x1ce250fc021043e)) (q (w 0x2b1639b852f158a 0x1094213841d1665 0x3bc20889e495af 0x2b7e56b846d08ce) (w 0x109420e8b0308f5 0x5bc44585c908ce 0x1b430a86170e62 0x14dc39a867d0da6))))) (q (q (q (q (w 0x14b41ea8083158a 0x14e4396853b0e1e 0x10744aa4af58e6e 0x2c2600382349607) (w 0x2c96213841d0b1d 0x8aa595c07f0459 0x64408f4b3184aa 0x2cd62b2822c9667)) (q (w 0xfc433e8a0f0da5 0x180439884550c2a 0x1ce429c872d07b2 0x283e57a87370a5e) (w 0xf5a57ac4dd1669 0x107444f4b35810a 0x1f0456283e9069a 0x2cde296808507a6))) (q (q (w 0x2d0e39c852f0e6d 0x7441174b37966e 0xe5c59b4b4992c2 0x1c3c29d8736966f) (w 0x136c2b34b37966e 0x2d2e014822e89b7 0x2b141c88b030699 0x14dc39a83650de2)) (q (w 0x2c0e59b8a0f0e6e 0x2d3623e80c908ed 0x1cd41b286f11606 0x2cdc50787370a6e) (w 0x2c0c21284669607 0x14dc39a8361158a 0x8b2507ca0f0e6e 0x283c5184ac584aa)))) (q (q (q (w 0x26541cc8480941f 0x173a581c0c51463 0x299259bc4c10b2a 0x9e41814b4f87c2) (w 0x11a41a4846a96a3 0x4e4576847a88d3 0x5c4369446b8932 0x974179833a96a7)) (q (w 0xbc412b823496ab 0x8d65aa83370672 0x1b4c11a816b0d39 0x8d65a9872902ba) (w 0xcda5abc1650da5 0x95c19c4b5985e2 0x2d545ac800716b7 0x8d45a9872902ba))) (q (q (w 0x2d760b586d2846b 0xc1211ac2350d3a 0xe844c64b5f8502 0x263630e83d307aa) (w 0x52211ac2350e61 0x20c1164b618262 0x17da5b2c61d16c7 0x77c0e84b67840e)) (q (w 0x20403e86f096d3 0x1bc440b8b1296d7 0x8ac010822896db 0xbc41798b0896df) (w 0x21141ab834c96e3 0x160421085a896e7 0x2dde025893696eb 0x2de637482f71181))))))) (q (q (q (q (q (q (w 0x12f45bc88b90bed 0x11cc1c7860b0c2a 0xe443eb892b04da 0x22e625288af1242) (w 0x1b9c2c785991181 0x4426684c11172 0x1f5c49586e908ea 0x129445789210722)) (q (w 0x24dc4be8aee9173 0x1b842a487fb06c2 0x1ba449582db1172 0xe441cb84750fae) (w 0x22bc00886110c06 0x22e622a84a51242 0x1aca577c0110c3d 0x26045a04b7982f2))) (q (q (w 0x4f449b4b4188a6 0x10940608a1516f7 0x100c5a084770902 0x444578921069a) (w 0x24dc07c892e96fb 0x1f0423d80c11172 0x2df41cb83bd0896 0x1b7449080111682)) (q (w 0xfbc457834d0806 0x29a25a0c92107d6 0x180c17b8a41095a 0xf42256c6e909f2) (w 0x2df61b1898b003e 0x2dfe240813b16f5 0x22bc4908b4116fa 0x23ac3754b818022)))) (q (q (q (w 0x4f402b884503da 0xd3413688b500b6 0x185403e83d106aa 0x248442088b10c16) (w 0x103420186e51682 0xf4202dc8af1702 0x2e02475c3630102 0x16a5c0c8af081e)) (q (w 0x2e0449b807d0e16 0x2d0449088af11d6 0xd8c04083d480b7 0x4454c89208e17) (w 0x2e0e42e847a9703 0x72c2c981a90b55 0x13ce27584f3098a 0x22c25c2c1af0429))) (q (q (w 0x25ae490854912d6 0x2e0437282db15de 0x4422586e908aa 0x3e449b4b87915e) (w 0x24ba5c4c8af01ee 0x11944958b89170e 0xe5c008844b08a6 0x22bc490835500b6)) (q (w 0x184430a8922970f 0x2e2449749238c16 0x22c445a89229717 0x24dc373870b0a92) (w 0x103c23a840d08de 0xe5c5a088af170e 0x248e02d826d1242 0x112c22988b91715))))) (q (q (q (q (w 0x24841cb88af0022 0x2b7445a8a109173 0x184430a84cd0982 0xd843704a11915e) (w 0x22e41a786e91422 0xd3442e840308f6 0xe4436e88af1246 0x2e04372892100b6)) (q (w 0x165c25686e69247 0x103c3758515018e 0x284618a86b2895b 0x12b44e188b50a19) (w 0x22c42608937069a 0x441b0836306aa 0xe441c786dd115e 0x248c3758921072e))) (q (q (w 0x16c1368b810dca 0x2ab42cb86e6895b 0x114c22a80c30dd2 0x28fa286c40f0896) (w 0x2ab4373840d1386 0x24ac37586e908c2 0x13042868937100a 0x1b744578011099a)) (q (w 0x16c49083970722 0x248c3758b810dca 0xe1c279450d895a 0x1fb42628ad715be) (w 0x1c0c2298b890186 0xf5449b8083081e 0x22bc00885490e16 0x11d445c44f39242)))) (q (q (q (w 0x12b427988b10a1a 0x16c1cb8b811246 0x16e36e89211682 0x12b60428087126d) (w 0x1ba2279c2930505 0x15f2286c8fd09f2 0x14344a8470b9332 0x2bbc2a2854d0dca)) (q (w 0x16c33b86dd1242 0x14360f6851080b7 0x16c370854915dd 0x1adc228405b9242) (w 0x109423d48b98896 0x69c12488c491fb 0x262c1e48b7e9247 0x2bbc457801108a6))) (q (q (w 0x1f0450a49999242 0x30409e893716fa 0x2484457801108e6 0xb6c4b549c39332) (w 0x1f5c495c7911256 0x2e24225892f08aa 0x265424083970792 0x15143c688af0022)) (q (w 0x16c252892115de 0x1f449b43c99332 0x270e4e183c892d7 0x285407984551255) (w 0x227c5c48937125e 0x26641e480c11386 0x4457785450f1a 0x16c2528921115e)))))) (q (q (q (q (q (w 0x166c2fa87928793 0x1e3c3c88a410b32 0x103422a805b094a 0x152445888af0792) (w 0x1e4a495caef1242 0x18544ae499992ee 0xe1c45888b50c16 0x9b4262834d159a)) (q (w 0x10341c783910fe2 0x100c495878d0a8a 0x22bc02d84a51242 0x2564411495d8792) (w 0x1e342a2895d079e 0x129449084391256 0x22bc1e4840300b6 0x1eec4cc826c9047))) (q (q (w 0x24dc0258085108a 0x180c22883d7003e 0x22bc1e4840f0022 0x1e341f583d91046) (w 0x16c252892107d2 0x257609e847c9257 0x24844958363126e 0xf24201834d081e)) (q (w 0x204449b492b915e 0x24ac3f783d31023 0xf2420789210022 0x2042495c823115e) (w 0xd5422883d7003e 0x103c49080111256 0x204641188af0792 0x2e2449789ad0f21)))) (q (q (q (w 0x254402d84a5027a 0x22bc490835508a2 0x7c5bb492b8022 0x103c490844507a2) (w 0x2dea4ccc8af0792 0x444cc845106c6 0x208c490847d081e 0x5424ccc8af0792)) (q (w 0x1bc09c86c102c2 0xfac228868701ba 0x24ac1a689990786 0x22c44a8812b116a) (w 0x15242a6847d0f1a 0x4430c88110a8a 0x103402d84a51242 0x208c45783c90806))) (q (q (w 0x182c308857c82a3 0x22c445a878f0802 0xd5445c83bf13a6 0xe5c2018391069a) (w 0x16c25288231242 0x22bc1e4840d0022 0x143418543c382a2 0x22c445a83c304d6)) (q (w 0x182c30a83bf13a6 0x9b423a838f081a 0xe441a683551172 0x208c45783c90806) (w 0x24840a883970022 0x254445a8996877f 0x15242a684f71162 0x24bc1df87ef071a))))) (q (q (q (q (w 0xd542288b890032 0xe441cb834d126e 0x184430a882302a2 0x100c20789210022) (w 0x54645783c9081a 0x16c25287cf0f19 0x184430a84d2877f 0x22bc1e4840d116a)) (q (w 0x9bc2be43c39162 0x7bc0f8863f0002 0x1e1c3ac860b0c22 0x9b43c784010df6) (w 0x22bc1e4840d116a 0x6d40d8805b094a 0x2044b540019162 0x22bc1e4840f1242))) (q (q (w 0x197400089310363 0x6d426883530cb6 0x1e344a883bf0786 0xf442a2854d00da) (w 0x21741b88355079e 0xecc43886110c2a 0x103402d84a5116a 0x11bc49088411162)) (q (w 0x645783c902a2 0x184449881ed0e15 0x11c43c784010c16 0x16c25288b502a2) (w 0x22c445783c9081a 0x248442081b100da 0xf24457815108de 0x6c42a2878c8363)))) (q (q (q (w 0x129449080110c3e 0x13ec3c841b180b6 0x6c41e985450f1a 0x120c3c7860b0c06) (w 0x11bc490840d04da 0x1e4c45783c902a2 0x221c02d84a50002 0x274a000c9210022)) (q (w 0x1f3c2ac41b1970a 0x180c1e381b1036b 0x441ec86150c32 0x1bc1f6878d0f76) (w 0xd341f7868712a2 0xf242018151074e 0x12944908001115e 0x180c0da401180b6))) (q (q (w 0x1e343dd83d90c2a 0xf5c2a483ef07da 0xd341aa846f0022 0x100c0a88001074e) (w 0x22bc02d84a50792 0x12b41eb40119242 0xd341aa80110a9a 0x5442378001074e)) (q (w 0x24841e4840f0806 0x23f41a64001915e 0x16e061819a8023 0x120423e841f1635) (w 0x20b41ea415186f2 0x6d61bd836c8363 0x103c0f8c453089e 0x9be206859684db)))))))) (q (q (q (q (q (q (q (w 0x10342c782930b2d 0x464ca801086a7 0x8ba1b6c1c5058d 0x72a1dfc199032e) (w 0xf0e27584f503be 0x11421e3c8e9109d 0xf261b1898b083a 0x8e43c683f10d0d)) (q (w 0xe3c28843eb8476 0x12b62a488dc894b 0xcba269c36109e9 0x5441e9457d90b2) (w 0xd6c1a6415187ae 0xf0e1b083c28c07 0x17ca305c23b14b5 0x2792308c2830526))) (q (q (w 0x6c61b089790362 0xcd226ac1b309a9 0x1384260461584b2 0x113c01181b48cb7) (w 0x8c27a41b588a6 0xd6c008465d8042 0x84a008c453089e 0x107c23e46fb8476)) (q (w 0x1642385ca49082a 0x6cc3c447878982 0x15141ac893e8fdf 0xd342048b829023) (w 0x12445508b829047 0x38c488482d8692 0x22be1bd836e90e3 0x19ca458c4bd0af1)))) (q (q (q (w 0x22d633b86851396 0x237603980790ced 0x237436c806f0d05 0x1f6c43f872891bb) (w 0xc9c19186d28fb7 0x23a603c815890ff 0x2ba23f7c7ef0e61 0x170421948fd8c5e)) (q (w 0x5bc33f492181d6 0x27aa495c7470daa 0x188c2a9492f8a66 0x24c6206858e8aa7) (w 0x24de3a180790da9 0xc8445588490451 0x1c32b493f864e 0x91400349518016))) (q (q (w 0x914384496b8496 0xc9439849978496 0x194a4d6c2ed1333 0x270e006800b000e) (w 0x8a24f5cb09064a 0x2c0038199032e 0x2b5e09d86529543 0x8ac11480210096)) (q (w 0x186430284b495bf 0x1b7458dc3df15df 0x2dde29189d49683 0x1bac2fa85f7035a) (w 0x1b945a08483091a 0x15342a383030db2 0x1b74359830715be 0x15344ea4adf83e6))))) (q (q (q (q (w 0x6b42918b6f1683 0x4f42fa85f70de2 0xc0c241848d0e7e 0x12c5524b6f83e6) (w 0x2c6a552c22b0452 0x151c396873916de 0xc940f98aa50a9a 0x26b435c83070276)) (q (w 0x5740c38adf064a 0xbb44f581f30672 0x289a4d6c2f305e2 0x26b64d682ed10fe) (w 0x25ac005800d0ca5 0xbb41228b09064a 0x26b64d682f305e2 0x26b443fc87f1411))) (q (q (w 0x250c55249ad85da 0x289e0068aa09413 0x7cc550ca09060d 0x21ba58dca2715bf) (w 0x1b82401c8030642 0x181432e886f92f6 0x18342cd8acf0c26 0x10a42d44b6f8c26)) (q (w 0x1bac5bdc5f70be6 0x8bc3738b6f16fb 0x70c135827d055e 0x1ba4165886d0606) (w 0x7fc10382490dca 0x4ec1854b6f9386 0x2dbe5b78b1a96ff 0x9f437382f70bad)))) (q (q (q (w 0x2e0637486130c0a 0x2e1630986050bad 0x166417b85910dcd 0x1ba427c8b81170a) (w 0x29a41f18676970f 0x89c025865300fe 0x18142f98513040e 0xaac4b686e10db2)) (q (w 0x2e1c1818943060e 0x26ac37086e509f2 0x18742a6854b0a8e 0x1ba44e181f316de) (w 0x22ac16586130c0a 0x26b440182ef05d2 0x2e2600686f296df 0x2e2e0f981f7000e))) (q (q (w 0x2e36309860512f5 0x8bc4368acf0cb9 0x21b65c687490a96 0x1d4416586130c1a) (w 0x1c2415582af04d6 0xc0c13e874f1286 0x22ac17482ef1716 0x26b45b783211006)) (q (w 0x152c38f8aa4959f 0x2e3e18389431156 0x1fc33f83e314d1 0x12c2f986f30a26) (w 0x13e438f8227127e 0x2b3c2cc8b8f0e92 0x250c18382ab0e12 0x2e2c3a886050606)))))) (q (q (q (q (q (w 0x22ac40182e905de 0x24fe4d68b6f0642 0x29a6003800b1711 0x2b3e2a382491549) (w 0x24fc4a183070e9a 0xc8453488ab1716 0x200c17482ef16de 0x21b43a6493f935a)) (q (w 0xaac3a7859b159e 0xc1c135827d055e 0xb2c309860d0606 0x29a44558b8b0ea2) (w 0x1d4c40182e905de 0x2dbc19089ad127e 0xbbc4558b8b1286 0xc844d6880305d2))) (q (q (w 0x151c491486d96de 0x164453688189247 0x24fe2a382289033 0x1d124d6c5471065) (w 0x32c2404a6988ae 0x2e261f084b496df 0x1d125c7cae706d5 0x8a25c8c74906a2)) (q (w 0x16a25c9c1e103b6 0x20ac101895b92b6 0x2e5e0198120972b 0x7e41d685470a51) (w 0x2e6641585f50be6 0x80c294854703f1 0x2e641a584290bee 0x6b423885f49737)))) (q (q (q (w 0x248e28f8922973b 0x89a5cfc28f0605 0x169a5d0c1e103b6 0xf9c3b745a792b6) (w 0x207c3a6495b87c2 0x2e964d585909747 0x27ee30c860513f5 0x27ea5d3c54b0c3d)) (q (w 0x88c30f49fb88c2 0x2eae23088009753 0x7c25d6c5c50c3d 0x32c5184baf8822) (w 0x17340e182c89763 0x2ed60278a489767 0x2ede48482830609 0x2ee638c83230e61))) (q (q (w 0x2eee30986050bb1 0x130246dc46111b5 0xc8c3904bbd8a86 0xc8c38b4bbf8e72) (w 0xd443964bc18e5e 0x2f1625e87349787 0x2a405883ab00d5 0x17cc1d68528978f)) (q (w 0x2f2e14b8bc98bea 0x1a745e6c86d066d 0x200c5e68696979f 0x2f341928bce979b) (w 0x9dc1804bcd9006 0x86c122824b001a 0x1bc41928652979f 0x2cde2e18b3697a3))))) (q (q (q (q (w 0x1b924ccc9990db9 0x2eea5e9c739064a 0x1ba4373846105ee 0x2f5e2e184c097ab) (w 0x3242ca8bd98b26 0x4ec1824bdb96be 0x186454b873097bb 0x94433e873d179a)) (q (w 0x21fc401825317a6 0x21fc128867d02ce 0xce44018325179a 0x2f2c19b4a979006) (w 0x2f86238859497bf 0x2f343748bab0db9 0x19dc1298bd30c32 0x2a5c43f880304a2))) (q (q (w 0x113c50a80fa952f 0x2f360e3822c9757 0x6e45954be38cba 0x7dc0cc89c317cb) (w 0x1ec0cb4be783e6 0x2f9c115822900fe 0x200c54b833897cf 0x6e403f8226952f)) (q (w 0x941164be9849a 0x9244e14beb803e 0x21742fb4bed849e 0x2fc629a855897df) (w 0xfee1fd834707f9 0xff629f823b1339 0x20525f9c0370241 0x150c4a748158c56)))) (q (q (q (w 0x444884b4929f 0x1b7433b86b302f2 0x147c2fb84830932 0x6325fac3f507b2) (w 0x2fd45f74bf78932 0x22744844bf58a3e 0x15e25fdcb9f17f3 0x151c30f4bfd9166)) (q (w 0x300612f833497ff 0x19da601c3f10319 0x12cc0ae817f15a6 0x21fa602c4830d2e) (w 0x301e13a828f1112 0x17d250bca170da9 0x1b742308891180a 0xd32602c6e90d2e))) (q (q (w 0x301450b4c0987ea 0x1ba436e889108c2 0x285e2fa84830d2e 0x1342602c13908f5) (w 0xe1c28444d18b6e 0xd1c2844c0b83d2 0x2fd65fa856a981b 0x15b2607c4570dd1)) (q (w 0x11c0354c118a8a 0xdfc05880ad0312 0x18ac3db4c13868e 0x1c62447c88f0f26) (w 0x173435148d391a6 0x116c34e4c158d3a 0xe0c2844c178e7a 0x115c22d86a49833))))))) (q (q (q (q (q (q (w 0x1abc22c87909837 0x11843514c1d9836 0x30743c18c1f8eee 0x21f643e88369843) (w 0x165a452c54b1149 0x91419a4c238982 0x309e0268228984b 0x1fae30b86130fd5)) (q (w 0x29a62e68a690ea1 0x61c33b87b90d65 0x8b23dcc15d0316 0x9644e14c27984e) (w 0x77c1164c2984be 0x17141374c2b83ca 0x30b619286e284df 0x298251ec15f1479))) (q (q (w 0x7dc02d4a6186a2 0x1d12617c305060e 0x2952618c72f063a 0x120c23d4c338a96) (w 0x19dc0c186dc986b 0xf7c3964c379026 0x1240354c398e72 0x30f63178bf09877)) (q (w 0x30fe12b825d1611 0x1cb2620c0d50251 0x16941a64c4380f2 0x131e10384c6988b) (w 0x2c9a515c0491455 0xbb45b84b278b92 0x24ae61b892a96e3 0x2d52623c18716b1)))) (q (q (q (w 0x306c60f4c498316 0x197e2e5865e9837 0x2d1a527c59f149d 0x150c44b4b478b9a) (w 0x25de3118976912f 0x1c221a9c5c506a5 0x188c2f64709801a 0x248625489208bdb)) (q (w 0x134a5d2c61d1749 0x3e45d944d38a92 0x2c862e38b209767 0x2aba33dc0010cf5) (w 0x151c57a4aaf8c42 0x2a2e2548a8a95eb 0xff257ec62f15f9 0x18342b943fd8c52))) (q (q (w 0x1bfe25086fe8ae7 0x2d2227dc5e109f5 0x17341e34b498a9a 0x2636212898c878f) (w 0xf0a305c31d0c15 0xc7c37d43c38a92 0x2f7e0d58bde8df7 0x273a528c17b14a1)) (q (w 0xd1c4f64c1f8c42 0x2a7e2548a9e93db 0x202a2f5c6270bd5 0x12444f946279356) (w 0x27ce18f82129017 0x2af252dc31d14b5 0x18ac25b4abd8952 0x2ac62538ab09897))))) (q (q (q (q (w 0x1ee2626c31f0ff9 0x18b448b47b98c5e 0x234001808e989f 0x3fc0028100811b) (w 0x3fe2e48a56811f 0x134a080c54512b1 0xc9454544d38b92 0x295e2518afc92b3)) (q (w 0x13ea57ec28117b5 0x128c47e44fb8c52 0x6c62a481b08947 0x182a47ec7c11319) (w 0x17241e1460b8c62 0x26362ee8c1e8787 0x3132597c5b7165d 0x16e455a4bdb8c62))) (q (q (w 0x31361018528983f 0x2a52628c2fb0669 0x5943664a958b06 0x16ac2c84c538f26) (w 0x7c5634a6d94da 0xc5618a85ea958f 0x2da22f5c5310f89 0xcd226fc02909be)) (q (w 0x315651387c585ce 0x315e17582e7144d 0x2a1262cc4f71065 0x1e8a62dc2eb05ce) (w 0x299262ec77506a2 0x1445524c5f87be 0x13b4573850898c3 0x7c061865298c7)))) (q (q (q (w 0x319611682c70582 0x27fe30c861313fd 0x3f2633c3df0db9 0x212430f4c69803e) (w 0x1a1c1f1876898d7 0x21c042865298db 0xdb62e5836c98df 0x31c63cf84f90f65)) (q (w 0x2c639c00d077d 0x31d6122824b12d6 0x25ac005800d0ca9 0x1d24173824b048a) (w 0x2c006866c98ef 0x9141738c79800e 0x2e3c27a4c7b83c2 0x31f61cb8150971f))) (q (q (w 0x31fe3c0859b0f09 0x94c17382eb1635 0x2f52640c8890a8e 0x7a458d829715fa) (w 0xb2c4a181f31066 0x94c2a3886d0d2e 0x194c0fb8aa097ab 0x2f562a3825317aa)) (q (w 0x2662641c4611775 0x2b3c1834bd597aa 0x2782567c00503e6 0x20cc3748c8589ee) (w 0x184c3028bd5159e 0x151c43686970596 0x285a5eac99904a6 0x321e4368619052e)))))) (q (q (q (q (q (w 0x504644c9a70be9 0x18146438be7031a 0x118416585470c26 0x21b434b89990dd2) (w 0x166424c85f49917 0x24245f3818d0bb2 0x1437484611916 0x1a5c16586130c0a)) (q (w 0x2664129854710da 0x2b2c0a64c8d97aa 0x22c034818d07da 0x15b4116851d0142) (w 0x7a40ed80bf0ad2 0xc140fb82f917a2 0x21b42a383071212 0x284098818c80d3))) (q (q (w 0x76c2b6822d1916 0x286436854703d2 0x1a40508c871635 0x32345ea854704a6) (w 0x28428f8bf48143 0x2862a3825317aa 0x22225eac421089d 0x315a050cc810142)) (q (w 0x94c54b833b1136 0xc12050c0a10a8e 0x321e0618bf58182 0x322e129886d0669) (w 0xf2646c2530671 0x29f4398403d8716 0x7a439e856d07b2 0x94c30c86051112)))) (q (q (q (w 0x1a74646815d0a8e 0x29f605083251916 0x2424647c1410319 0x324614b89ad0bea) (w 0x324e309860513c1 0x1fc64884f71332 0xb2c34e8c8d045a 0x94c56782f90e7a)) (q (w 0x29f44448c8b0a8e 0x17d2648c0a1064a 0x15b441983f510ba 0x157c1a38b0a992b) (w 0x23140c68c950a0e 0x6244fd867c8abf 0x8400d87310abe 0x32340ae8c91038e))) (q (q (w 0xa5c39e80030d3a 0x151c1298acf05f2 0xc9453e88891916 0x290c168455f8142) (w 0x141a4fdc56d1066 0x27ec60145079022 0x8b40e385070ada 0xa5c2af872d010e)) (q (w 0x29f44448acf05f2 0x3234192854704a6 0x1aa283cc8b0142 0x20c05643b18762) (w 0x15ac01e83b1031a 0x322c6468c030ada 0x141c0fb854704a6 0x3214398403d83e6))))) (q (q (q (w 0xb2c39e803d13f6 0x18140068889052e 0x1a742a382530c26 0x7cc05083251916) (w 0xf628381f717a2 0x22240f480691065 0x32342a382530262 0x141c0fb8bd103e6)) (q (w 0x15b40f488888abf 0x94c01e855f1806 0xf66458c8d0a8e 0x181416589e10e79) (w 0x222427b83250c26 0xc94645869d0e62 0x102c23f455f8142 0xfd42f7834d0276))) (q (w 0x15b41d4818d192a 0xea41cc88330ad2 0x94c2af85690ada 0x7cc6458c8d0a8e) (w 0xf428381f717a2 0x7b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,9076838533990616088726),(30,72844901894745210588725311),(45,98416425255046),(46,6383294111765882896523),(52,344405802070059185664658434936084104265791),(70,113261375783055),(71,117659959230615),(72,95663820357678),(80,1085473624812937246),(93,534854176828936409132123234440),(104,64383048328715367900954771),(116,67958688046428083658456201333865422862),(127,1040450275608510671),(128,1085485721589465289),(142,4908773965907614013617892688855086),(151,569517707961641409315949715604),(161,121508115734677),(168,1071970524324905102),(202,876498424405501562999670620210),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(214,16443400371),(216,9076838533990414729358),(218,74357424376962983069401231),(229,819750800968704134),(230,1035927981531660455),(231,74357424237336549335089320),(232,1035927981128999046),(233,1035927981531652230),(248,74357424376962983069401222),(252,95669055742090),(281,122105197422654854925770786),(282,100065289355297),(283,71939572733228475556675718),(310,74357424376960780288024710),(311,133605831139506),(312,105560230273079),(313,1378164161628233746),(321,1089971177462849682),(324,4538425991329451671570),(326,1427416492866919709398011996156749585058431042),(335,133600998670470),(354,139104060334235),(360,132505379938511),(364,106115221397657),(379,138546317778974),(381,101717040799896),(393,1012672734756945604285477224482),(394,4612235521359776063517),(418,1949815),(425,133605831139509),(438,1040432681274695830),(457,954876934080757899),(472,1067447680156934282),(474,508960089509019718),(479,8781438389294415822982),(480,65289669010057027776749704),(481,69823804979453883109982342),(483,69521167552049472674644102),(484,9076766475296865173639),(501,7711671320714378879023),(509,131955422773392),(510,4464621031976145002543),(545,8781438400290404548747),(548,6530642832140206948366),(564,14564376728),(565,16980533405),(572,609132998181531721281622425743),(583,307039356319737415769300418588),(593,508960090113040416),(594,7489927593560938135594),(598,1040445877024571527),(604,135797740027990),(607,436879402505281550),(608,1884387),(609,16577749175),(610,1982691),(611,15906513073),(616,4243246590093725286470),(617,1040455773166624934),(618,35667370430758767548620847),(621,72846562344937014410477767),(623,128106460790951),(627,74357756490417203018260630),(633,1103514961828012178),(637,4612231017211802509404),(638,13282196222757367775272),(643,8892199938323389669439),(645,11409793163),(646,6309335972843526832202),(661,1135039612752363721),(681,4612194985665668907088),(689,544971292731129894),(697,553960348433203222),(698,292189214594698442590441103382),(701,9076838533990616080519),(702,4340911079167390603044076376162336),(718,13724936101522781667380),(723,134706416681140),(757,544997684231815238),(758,563012083009683516),(769,1040449725651321031),(773,4169256924873861890073),(776,9335142502161444135058),(778,132504104665261),(787,1022413884181561479),(794,135797337145398),(795,14794739135668052885538),(796,5718914035301942026262),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(800,8596759265629327753272),(801,62871706699349633019265160),(802,14942313105852063088706),(803,16309403831),(804,9298028306845622304814),(808,80273610948675),(809,80273610948638),(810,1035908187906162790),(811,1089951383434608754),(812,15052993570294320398402),(813,16040878279),(814,9076870067985174356103),(815,1040449725516931207),(816,1080944184179867760),(818,74357719596934552620556423),(820,702641815480746012),(822,80273610948728),(823,869295894830604426),(824,80273610948714),(828,391843406298734618),(829,1135039060446134318),(844,684627416971264024),(858,3579024168757156331537),(859,116009685147786),(871,396364600662482975),(886,72846562326917117336223944),(888,819735405792378934),(889,864771402066083904),(890,4464621029226963206169),(892,963869287847886934),(893,4169459592354651783182),(894,6604465837232600956950),(895,436896997308817433),(897,1040450275608486035),(898,76171219038348335122047176),(900,98968060395688),(901,8929188013056690634891),(902,1135006073687965820),(909,1089988771796639923),(911,139104596926637),(963,1108019665061068978),(988,477893520073662973572805279774),(989,783705507583754289),(990,864786795631353905),(991,126457662546031),(992,14832836817),(993,1071970524325290126),(994,106115154485424),(995,131956831797359),(996,33247747651866065744683025),(997,38688024583651682209234961),(998,35667370426252419142180911),(999,126451421356128),(1000,131951596798041),(1001,38689795484596856347164689),(1002,119311240405144),(1003,119311441690777),(1004,4464634545523806371905),(1005,105565331505215),(1006,38690090632502035163119641),(1007,436897547735801887),(1008,3468280637427441385486),(1009,1080943081916342302),(1010,38690127764709004070862910),(1011,38690127778219802952974398),(1012,8892402621749313249456),(1013,752158319288533055),(1014,74357793415438794904772806),(1015,1035927976296177703),(1016,119311240405195),(1017,8781627576767011668110),(1018,116562259992721),(1019,33249260347934903160397866),(1020,9076626847213594812551),(1021,1040449725315375251),(1022,38689795484596856347287584),(1023,38690090871222505516490808),(1024,4169401061505165893649),(1025,12886392895),(1026,9076766470348458893447),(1027,15436791927),(1028,131956831281259),(1029,16980533461),(1030,14362787959),(1031,15436529783),(1032,1085481323139809415),(1033,79169199546399),(1034,4464548966684452061216),(1035,133602676392070),(1036,9298267032263778050226),(1037,34156212980577554080808998),(1038,1108003719860527254),(1039,38690090871220856651710520),(1040,4612231016111619637304),(1041,1139544310079357082),(1042,1040450275608158358),(1043,28412044404924499361996814),(1044,113811266068619),(1045,139104596893867),(1046,16980287642),(1047,74357719601440902302064815),(1048,15973671095),(1049,9298244511517264707756),(1050,15973802199),(1051,963850593868234838),(1052,1085473625417785504),(1053,33249260347934903093248014),(1054,1134987379708313724),(1055,80273610948704),(1056,1040449725382910154),(1057,1139531664957218976),(1058,139102114128026),(1059,133605160050886),(1060,1076465869292830766),(1061,4340945719726054881138126971125774),(1062,38690090871222504912248857),(1063,968375087236792470),(1064,113261912449102),(1065,963870386218524806),(1066,117659958960158),(1067,106114617548960),(1068,963875885588070457),(1069,9076838516396282732694),(1070,16980353224),(1071,117659958714422),(1072,105565330866233),(1073,14362271840),(1074,106115288629401),(1075,14362271774),(1076,7986405406),(1077,12214788126),(1078,12416393279),(1079,569491108162146148960187121694),(1080,36574359866791184122036249),(1081,1392779),(1082,76171219038323593962684585),(1083,106115221569709),(1084,11946647691),(1085,770195809622556718),(1086,6752183951195412414550),(1087,12215238719),(1088,105565331054656),(1089,12214788192),(1090,1089988770453708864),(1091,16510476463),(1092,132504104665263),(1093,2015343),(1094,8781690628811129479310),(1095,2064513),(1096,1056798),(1097,1966209),(1098,1572993),(1099,9076883578782177681577),(1100,12214870070),(1101,132504104575136),(1102,95669055742107),(1103,120960373612683),(1104,16107036702),(1105,1044962120432017583),(1106,1040432130981970062),(1107,38690238445174546309562430),(1108,927847083804196911),(1109,12886327359),(1110,64684615430580104554086422),(1111,1035947225669755014),(1112,36876591452328371157786674),(1113,133047819984926),(1114,64683139808133501899980816),(1115,116560246309013),(1116,9076770979995400331402),(1117,7563885732483294199948),(1118,15436095590),(1119,1071953480082636939),(1120,544999333096251417),(1121,4058499894839288782862),(1122,8892402629997126615208),(1123,16107036775),(1124,133055269232743),(1125,12282405034),(1126,1107986675685073043),(1127,1085498366644265136),(1128,16107552879),(1129,117659421843502),(1130,7449870383),(1131,11677851744),(1132,131955691233424),(1133,37783396492990287110930457),(1134,113259361722383),(1135,376370346302662927150102134806),(1136,38689795687284131097870353),(1137,10335445067),(1138,38690090871222504845148185),(1139,6494024117452704669832),(1140,28412671625756449282711574),(1141,7933036814230610911367),(1142,76171219038348332974309544),(1143,1107986124989735047),(1144,972895731307823254),(1145,105565532897453),(1146,38690090632502035633012768),(1147,12282183827),(1148,7933045819780329840790),(1149,7933032281490637086863),(1150,1112510618559701134),(1151,38689795687284131097862161),(1152,8781587041617827709063),(1153,1071970524056371281),(1154,135797337276502),(1155,1108019113493192854),(1156,12416622746),(1157,118211661627592),(1158,7896039728446677811286),(1159,6309281903255692296206),(1160,36574359754197344006119446),(1161,1135028616293875868),(1162,6604465837232668205078),(1163,4888650045273050192476414616731680),(1164,83567246254135),(1165,36876480744837932821069866),(1166,9076770979996004171911),(1167,35667111987164711735410735),(1168,396364601467789343),(1169,1139543212312354989),(1170,8781546492180361756807),(1171,38689795687284129957158959),(1172,64987289904618694272794760),(1173,12886081569),(1174,864757652734271518),(1175,508966138500882511),(1176,1108019665061036247),(1177,34156212967058508525740046),(1178,139102315430088),(1179,927847080649941007),(1180,1103514963975757970),(1181,106115154444457),(1182,134706416525492),(1183,1085464278964977830),(1184,33249260347934903160397838),(1185,1392787),(1186,4353683833214512390169),(1187,7933045819780329840787),(1188,10335936651),(1189,9335142488966767665290),(1190,139102986346675),(1191,1085497268072218825),(1192,8929034874177625145458),(1193,16980344949),(1194,14765670547),(1195,6604465837232668205094),(1196,391843406298734606),(1197,1080977166776803345),(1198,14765605003),(1199,9335165011363018154126),(1200,932341341543014542),(1201,8596759265629327523896),(1202,8744553898448700424272),(1203,1080943079768596527),(1204,38690090871215907775381529),(1205,869293696008708231),(1206,9039481123398356893752),(1207,76472675234545008179478584),(1208,864726316652879897),(1209,1728659),(1210,133605092835482),(1211,563012083009585200),(1212,1040449725315760270),(1213,38690090871222506590363704),(1214,1108003719927357575),(1215,121510599164104),(1216,9076793497994342834326),(1217,936862535503896711),(1218,14564376781),(1219,133602072543379),(1220,134704738697353),(1221,9076766473647597731975),(1222,4612231017211601076286),(1223,37783433413511580656353362),(1224,4665429614691450528371359934316586),(1225,864792845361717400),(1226,14094540954),(1227,7121253958802984001682),(1228,12214599743),(1229,936862535705477262),(1230,38690090848701209583083568),(1231,7674777890846848172167),(1232,1035929630799093894),(1233,609136019315345003808002588806),(1234,74357424232830200660017286),(1235,9039481123398356762680),(1236,4990074464832576766290177739653176),(1237,16040878255),(1238,9298244508214971719852),(1239,869294795721539736),(1240,128107333427404),(1241,133602945056918),(1242,38690090848701209247350832),(1243,34156212967058508257304590),(1244,4340792216068984735397028978540558),(1245,133602945089690),(1246,38689795628729638756548625),(1247,133605160050838),(1248,1108019114164330709),(1249,98967590600734),(1250,8781690624412679782535),(1251,1108003719927636118),(1252,6715398548333900587023),(1253,3210012709596625584153),(1254,133605831098551),(1255,38690127778220902934364222),(1256,37783433399996382519738430),(1257,9076870067984033980582),(1258,120960373604556),(1259,11326598117525976858630),(1260,4464404833902378024992),(1261,36876591438814822623879230),(1262,16443154602),(1263,2914864804417272758289),(1265,8855234388183685062800),(1266,1040449725517127830),(1267,1071971074416271499),(1268,38690127778218153685532734),(1269,819754099772031039),(1270,8781686124661746294989),(1271,33249039131134402605867025),(1272,28412671625748202878320657),(1273,4058576456583313965070),(1274,6567464262692581400598),(1275,869295894494970001),(1276,8596714223584733315142),(1278,8154037394664548139040),(1279,3800425643785434161174),(1280,38690238350587407785787421),(1281,5718882510104550432793),(1282,4169401061505165950993),(1283,55616491349509745386070151),(1284,1071953480082866331),(1285,131957301878956),(1286,16309346511),(1287,119309226336310),(1288,702630265709109278),(1289,5940428105819401977944),(1290,1108004270019068039),(1291,9335151512107463983134),(1292,1071971074416656519),(1293,6825871834553210798184),(1294,9113777054284877471904),(1295,100067437764751),(1296,74357424381469331744735432),(1297,71939572733229025648525512),(1298,1089992070465749194),(1299,8781460923787441963176),(1300,15906521293),(1301,111611974123661),(1302,61056436064227560790884384),(1303,9076667379610442604710),(1304,115462546604170),(1305,1040450275608019079),(1306,74357719601440902302064809),(1307,74357719596934552620417159),(1308,113812809629815),(1309,11745312907),(1310,28412044404923949471973401),(1311,9298267032263778271442),(1312,544999334170386520),(1314,8006463442074871758880),(1315,6309281903255759478798),(1316,14094516363),(1317,35667370430758769427931215),(1318,38690090871222505986252825),(1319,139104530301141),(1320,4612122919274195460125),(1321,128106058088617),(1322,16309403879),(1323,508960090381475872),(1324,4990007617580579531525852670582798),(1325,4722659247085215547417),(1326,9076374612095531728958),(1327,4353683833214512390166),(1328,35667112144808293027143702),(1329,3579091739248066830368),(1330,4722803380417381130272),(1331,3578947591070816616470),(1332,9113556364152797864000),(1333,76473450493251992415740104),(1334,9298267032263778009266),(1335,4353823445353052389407),(1336,819690870134980633),(1337,16510755047),(1338,133606099534007),(1339,94018647244934),(1340,70124486732194071539032209),(1341,16510673103),(1343,95669055742095),(1344,38690127778218153081290807),(1345,16309428455),(1346,810743601982406702),(1347,8781600552419864043662),(1348,3210026236888182112281),(1349,3210012722241076453390),(1350,74357719524866509396623495),(1351,139104395952333),(1352,819708464468508697),(1353,16308953242),(1354,135806129438899),(1355,12215124031),(1356,16510755023),(1357,35667259750294327170621519),(1358,133055269994707),(1359,4464643538428000198681),(1360,130853696299178),(1361,1108004270018969623),(1362,8781442908838840983698),(1363,15973802167),(1364,16175128759),(1365,38689795484596856615723040),(1366,4612231017211802476632),(1367,4612230989720588820512),(1368,26297051306314062910111761),(1369,534854176828931903333271257224),(1370,38689980177243966513332286),(1371,7785057475544413298710),(1372,990905181410640010),(1373,4722911480554212614224),(1374,3210012709596625575950),(1375,1392797),(1376,8117513196186397573151),(1377,698105774689484831),(1378,8892402596457726746766),(1379,1108003719927160967),(1380,3579091739248066830365),(1381,139103053611165),(1382,1085494518957662409),(1384,819750800968704143),(1385,132504104468625),(1386,8929215041255417430220),(1387,85221413273630),(1388,1085498367919333552),(1389,74054676273597726984421512),(1390,1139544311555875029),(1391,130853696299181),(1392,9335160520411197120690),(1393,5940428105819401945168),(1394,130305953980554),(1395,9076870067985174831270),(1396,38689795628729638756933664),(1397,139102986543307),(1398,1139544311153189018),(1399,436899746759041056),(1400,1458333),(1401,133603012305062),(1402,74660061741312600339505294),(1403,13624361099),(1404,14832697501),(1405,1085473625417711761),(1406,16376553619),(1407,9076770979995601518727),(1408,609138438975003871658447847592),(1409,927826195768303754),(1410,1040450275608289415),(1411,8116959251233207746591),(1412,819754099772031030),(1414,133053122248874),(1415,1107986124788383891),(1416,65288783422205408773849233),(1417,1108019114163978387),(1418,3579091739248066830361),(1419,1108017465165201582),(1420,5571353593511147724826),(1421,1071955679173271720),(1422,53199119357155448965939336),(1423,139104597450925),(1424,8966153548904489402536),(1425,819738705199775883),(1426,1108019114164297941),(1427,1044962122311327951),(1428,1089992070465708237),(1429,8781442908838572466311),(1430,106115221397649),(1431,4722884455657577889854),(1432,8892402596457995182222),(1433,475424591429361582716973351048),(1434,8781582535272575656075),(1435,74660172466803693088850098),(1436,60453412252694212653424774),(1437,111064097464474),(1438,8781587041621250498699),(1439,1139540462862491827),(1440,1076481271315136687),(1441,131953610055734),(1442,106115221364881),(1443,1094493471136735379),(1444,69520872399639044158505094),(1445,8781546491630270398599),(1446,14765605011),(1447,4722803380417313636369),(1448,16308936874),(1449,819708462857895969),(1450,869287647553724561),(1451,819708462119526429),(1452,106115020095641),(1453,106114483224721),(1454,819708462119526425),(1455,16308715667),(1456,990879889489035411),(1457,8781582520977380917393),(1458,9113623914304152846481),(1459,139102986313901),(1460,1049465169229701254),(1461,7637771781922016583734),(1462,74357904041833097692495926),(1463,111062688153747),(1464,869296444452053046),(1465,9335092949373081411738),(1466,135806129430708),(1467,9335119975369093529773),(1468,702614870398582801),(1469,139104463192244),(1470,1090000864276348958),(1471,11946770579),(1472,76169078950254127834660894),(1473,139102315413658),(1474,544999333566079032),(1475,5111776354930610179450870729998366),(1476,38689205319407381053177873),(1477,7084360468456138932288),(1478,4464634545523806167096),(1479,609138438938087858917432672390),(1480,8486466149785069477952),(1481,1071958427885191337),(1482,1139543758712709291),(1483,65289410570967669760229511),(1484,1139544862183743626),(1485,1139542111659843722),(1486,139102382350491),(1487,12416622762),(1488,833262149740863630),(1489,4868253712541577358988259659087928),(1490,1099011915781652655),(1491,16510673071),(1492,135251675668647),(1493,74356907868128917591359634),(1494,16309403863),(1495,609139950058419345058776113286),(1496,927839939864977546),(1497,968374537145409671),(1498,14094033035),(1499,1089972826864304274),(1500,100067235856447),(1501,544999332492337208),(1502,16175194339),(1503,1080963977804906559),(1504,963870387493060671),(1505,7600878270131204579382),(1506,8486321992267675230262),(1507,435806883542358030672054009992),(1508,139104597442732),(1509,1139542659536691372),(1510,8781690607368437612679),(1511,7121240445803534901391),(1512,819735405792378943),(1513,131953610063935),(1514,9076901584935491117206),(1515,16577880291),(1516,1099011914976608434),(1517,508942495779250208),(1518,1458323),(1519,1139542660073562272),(1520,9003105606939358675099),(1521,74357719596934550540116103),(1522,8781442908838773792903),(1523,71937727887666722817318942),(1524,788223404620783751),(1525,1071953480082710663),(1526,1085466478122491934),(1527,16980476104),(1528,4722875446807511826479),(1529,65289410570967669760229521),(1530,11946614931),(1531,1139532212565377168),(1532,833265448544207019),(1533,101716973699244),(1534,599199855605576381422065041438),(1535,16510754991),(1536,132504104665257),(1538,14765670557),(1539,1085473625216540735),(1540,1085484072456257681),(1541,131957033476281),(1542,131957033377960),(1543,53332287348766),(1544,1085495067505451184),(1545,4219238909606520932819894937985166),(1546,1112472676616028184),(1547,819738701038542902),(1548,131957033410728),(1549,117657945710681),(1550,10201276503),(1551,38689869474259875979255870),(1552,14362542169),(1553,1108019114432676018),(1554,106115221545133),(1555,1071953480082833547),(1556,1085473625149415454),(1557,1071984816164249742),(1558,7114055735),(1559,96217603432582),(1560,963875885588070463),(1561,16309346479),(1562,14094123101),(1563,9664208929),(1564,8855364996965891448886),(1565,918845935957803149),(1566,4169432588351288246319),(1567,7121262966551994310710),(1568,65288783476248604570755208),(1569,7600878243190485016591),(1570,1139545409590984885),(1571,106115020071065),(1572,106114214731921),(1573,4464548966684519170080),(1574,131957301805227),(1575,4888650045273050160951217225138208),(1576,869294795453210776),(1577,1134992876326101023),(1578,71938207534538388359446696),(1579,71938207543549435972018348),(1580,9298244511513506578537),(1581,7121276478999942758446),(1582,9298194954321929101383),(1583,4722875442959758254112),(1584,8781442908837834277003),(1585,74357793415438794904371366),(1586,4990062077574350768635548357705758),(1587,62127843434526),(1588,963853893275631759),(1589,1107991066684424238),(1590,927820695659610193),(1591,932341339932188702),(1592,1089997561312190569),(1593,589313866818858806467603021958),(1594,8781519472781755277454),(1595,69520060747404500412448832),(1596,98967590600824),(1597,7121276479000144109688),(1598,1071970521103581323),(1599,9298249001915302977622),(1600,132504104657071),(1601,4464634536725028732953),(1603,1237139),(1604,76472675234545008179347512),(1605,1085473624813674559),(1606,132504104591520),(1607,995384038738034832),(1609,4464580493529500287001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573144,get4 s2573144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf40348c591925 0x4c444487310596 0x7dc0f98bd1007a 0x1a74646854704a6) (w 0x141c05083251916 0x1a60258306807b 0x141c034894317a1 0xf412985470456)) (q (w 0x1a61558302807b 0xf4129893f1112 0x7cc62b88888143 0xf42a382530142) (w 0x30a41938a848143 0x157e44e83048a0f 0x21fc44ec1ab1196 0x24ea4f0c0a1180e))) (q (q (w 0x3d442749fb84be 0x96412f85069487 0x270a283c9e10142 0x28443f8c5b064e) (w 0x9f440c4a7d93c2 0x2b3e28f85f6950b 0x2c2e53681bf0981 0x1c9a283c5070669)) (q (w 0x2732393c6eb064e 0x191c5de8a85058a 0x171c18283030406 0xbdc2ec4c0384fa) (w 0x147c2d38b1e980f 0x300c3738c071853 0x2784309860508c2 0x21fc1758a7d0596)))) (q (q (q (w 0x21b434b86e90142 0x19042b749e18a0e 0xc9c4f086dc9807 0x206455484c093c3) (w 0x1c9c08e827d0b8e 0x21fc16586130c0a 0x1a6c392871908c2 0x141c43680a113c2)) (q (w 0x2c7c2cc8bba823b 0xb2c38c8461023a 0x1c9443f82eb14fa 0x21b405089e10d36) (w 0x116c4ff40a18a0e 0x141e1658334823b 0x1c9e59081d915e5 0x31d24f0cc5b066d))) (q (q (w 0x166c4a84a7d8436 0x2c006866d107a 0x19c1054c07800e 0x1a6034822680cf) (w 0x340ce4c578096 0x1c2262cc0070016 0x340cb4c5b84ea 0x1ec42cd87ac990b)) (q (w 0x324610c83349917 0x30b439b4c939196 0x1acc19286b8985b 0x18144708676992b) (w 0x6240508bd30c2e 0x325e54b88031332 0x325c19288e10cf9 0xc5c64a81891332))))) (q (q (q (q (w 0x185c30281fd0a36 0x200c0508bd3152e 0xc64142828283fb 0x193c18280cb081a) (w 0x1cbc3228139180a 0x117c22e84830912 0x181440084b508b2 0x1cac54b815d0c32)) (q (w 0x193218bc3e70e66 0xc5c34e43198c6e 0x2845e983290cfa 0x26640c3818903fa) (w 0x7f654b8803192a 0x19dc1f3815d15dd 0x26640c481fd064a 0x2845e98a97192a))) (q (q (w 0x31bc11643179006 0x108c0dc83991682 0x3644e181990696 0x28ac0a68291017e) (w 0x7cc64b823108fa 0x4e4183830503ee 0xc9418b84830bca 0x32540c4818703fa)) (q (w 0x36654b887f1006 0x536043892507ad 0x7f606c848d1331 0xc5e39d859b0e79) (w 0x11662f182f70dcd 0xc5e22c8325062d 0x1b6222cc0cb0609 0x30b222ec72d064a)))) (q (q (q (w 0x22cc525445f8a2a 0x185c30986db0dc2 0x53630e814c8a37 0x179637083250e69) (w 0x18de09d8b6f0609 0x193630e80871389 0x1ba436d80e30239 0x295a327c6970da6)) (q (w 0x2845e98a9702ba 0x20064cc81fd1006 0x16442ca84750299 0x6e44f58279060a) (w 0x8ac116862703e6 0x20a457e8c6f17a2 0x166418b887f0a9a 0x18142f3880108ba))) (q (q (w 0x6320a6c1fd0c1a 0x18640a682510f72 0x2845e98a9710fe 0x266406c813f1006) (w 0x62c548869c81b3 0x12cc25a83e70cfa 0x186430280d9064a 0x2845e98a9702ba)) (q (w 0x117c4cc81fd1006 0x36640180a117a6 0x200c050845f17a5 0x30b406c85ec829b) (w 0x7f640180a117a6 0x285222fc5c51261 0x2e122f6c5c5081a 0xc5c37484f905b6)))))) (q (q (q (q (q (w 0x1b4c40180a117a6 0x23862a588349003 0x12da492c48d14ad 0x19f434e83e71522) (w 0x123464a8189030e 0x57430c860503fa 0x200c0508bd3152e 0x4e423e41fd9332)) (q (w 0x18643dc89989263 0x200c0508bd3152e 0x117a3dcc1fd064a 0x13045c688010b32) (w 0xb6c36d88e10bca 0x2845e986e908b6 0x200c0fe832510fe 0x30cc27c85e49003))) (q (q (w 0x1ba418b82db0bb6 0x183430285e91002 0x200c0508bd30c26 0xc9443f814d01b2) (w 0x1ee434b40d983fa 0x3660fe832501b2 0x194a0a6c13d0615 0x2cc20fec8cd0ff2)) (q (w 0x13ec37343178a8e 0x95c12e8c5a89f7 0x1ee613e83028bd3 0x9f457980250585) (w 0x2845f688aa8ff3 0x271603f86529003 0x304515c04b0ca5 0x22cc2874a4b803e)))) (q (q (q (w 0x1b8c28a86170c1a 0x2bbe5f586529523 0x1b92598ca910dd5 0x176c17b84f9142e) (w 0x186430986050bb2 0xa5c374886d0596 0x2dbe14b8590942f 0x172c3708a170dcd)) (q (w 0x1a5c374845b0b8e 0x270c2e686db10da 0x2e3640188ab03e6 0x144c2b4881f0dc9) (w 0x184c30686050a1e 0x22cc371861d0c2e 0xb2c0f481e10dc2 0x1b6c22d85c70b96))) (q (q (w 0x1ba443686970b9a 0x169c2f98b30903f 0xb9c37289c30406 0x1b8440f8b8d0142) (w 0x207e0f685cb0b8e 0x11725c6c1ab1795 0x17142f28a230c9e 0xeb42fa85a90b86)) (q (w 0xd1c1a583a90746 0x21fc01e861d0a52 0x117606c86eb1006 0x179436d84f912d1) (w 0x17cc2d385c30b8a 0x2c6c0d386e908ba 0x2f4c19886eb171a 0x21fc54b80d9007a))))) (q (q (q (q (w 0xb2c30986051006 0x117630e886d0d2e 0x1174157881f0605 0x1b722d3c61f08bb) (w 0x207e2cc864f9906 0x1a5c16581f51732 0x25fa511c6e910da 0x2c6e227845306f6)) (q (w 0x1b6c22d84b30db9 0x186430285f51636 0x1ba422e886d0d2e 0xce40ae8523055a) (w 0xc0c5ce8b7b040e 0x169c51187b9060e 0xb2c40f82e71386 0x207e374886d0d2e))) (q (q (w 0x2e7422788e50db5 0xc1c181893d055a 0x17d410185990f72 0x181440f84830bee) (w 0x21b434b82cb0c26 0xb9c4e186e908ba 0x1a5c165864e903f 0x1b9c17b86e910da)) (q (w 0x2a1427d464f8f72 0x1b8c37586e90976 0x117430b860d0a1e 0x1b9437586e30a2a) (w 0x123436e44fb8142 0x143a511c1890d66 0x1b9428a86170c1a 0x319c4bb4bd18142)))) (q (q (q (w 0x30b637085490db2 0x2f4425d8a851166 0x13ec5118677047a 0x7fc36883390dc6) (w 0x1bac32781ed03e6 0x1b944e185a7103e 0x12ee22e80a105ce 0x1b8227dc4bd0a1d)) (q (w 0x26ac2a586e5170e 0x22ac22e82cb0a8e 0x193e2d385e30976 0x11741818ba90591) (w 0xbf240fc4bb1156 0x288e25d886d04ea 0x1b825e8c5610be5 0x1b9c26284f5142e))) (q (q (w 0x270c374845b08ba 0x164a50bc86d0d2e 0x1b6c22d8a17156e 0x2ecc01386e91732) (w 0xac44e18653052e 0x7cc0fb80c101ba 0x288c1818305103e 0x12ec455864f0dd6)) (q (w 0x21b434b86190c26 0x47436d44bb88ba 0x30406e86531766 0x21b434b83050592) (w 0x1b8437481db08ba 0x169c2a686d90a96 0x47625d82eb1156 0x2e045cc85991709))))))) (q (q (q (q (q (q (w 0x13e416581f7023a 0x1b94374854b0dc2 0xbac45585a70a8e 0xeb44a9411d8976) (w 0x1ee45bd8529170a 0x1174165811d170e 0x13e44d581a70352 0x1b94374854b0dc2)) (q (w 0xbac45585a70a8e 0x320c4cc411d8976 0x166443686970596 0xf406c86eb1792) (w 0x117608e880310fe 0x2f245bd8a0b0b51 0xbec22e86e88977 0xbe208ec11d10da))) (q (q (w 0x11760ed82fb1796 0x1b6a2d3ca290a51 0x186463185c9102a 0x87410c86e902ba) (w 0x27ac5e485a1098a 0x26641f3824b184a 0xcd41288677152e 0x2f4c08e80d90dd6)) (q (w 0x193e401887f007a 0xf9c32789b50bc9 0x2f4c30b86051332 0x94433b8231007a) (w 0x21fc401811d066a 0x27745e445e58dd2 0x30944f5803d0bca 0x36437583350496)))) (q (q (q (w 0xf643f8803023a 0x1b9c309860d17f9 0x7c16345e58f72 0x70c117464f8042) (w 0x207e09e8652902b 0x2dfa4dac0c10615 0x285e01e8a0b84f6 0x1a5a511c01f1455)) (q (w 0x193c3294a2b81ea 0x12ec1038b7a956f 0x9ac2f2803c970f 0x288c1b645e58606) (w 0x285c01e811d114a 0x4740258ab69797 0x13dc5264ab7807a 0x3c436d84f10d2e))) (q (q (w 0x72416380f9004e 0x1ba408e86130c0a 0xf42f286e10b96 0x144c28a8b7c8bcb) (w 0xc1c2f2881e949b 0xf43dc84c5142e 0x4745c383348bcb 0x179417b830304ea)) (q (w 0x154401e87b90dce 0x7c454d86da903f 0x1b6411381c3056e 0x153455b8b87173a) (w 0x9d450b86130c3a 0x1b8c37484f90aa2 0x2f2c37083031166 0xbdc183881f1156))))) (q (q (q (q (w 0xf43dc86e70bca 0x7c45c38aa483e3 0x285c2a8881f1156 0xbdc1818275060e) (w 0xf43dc86e70bca 0x22ac2a38aa483e3 0x7c437280a11002 0x285c181830704ea)) (q (w 0x30432941f1807a 0xbfc16082c3004a 0x7c401e811d00a2 0x179630e830505ef) (w 0xcd40ff85e913c5 0x207e11188ab0142 0x7b43758a911859 0xcd405082310dca))) (q (q (w 0x9f437181f1023a 0x9f425d803d0bca 0x7fc050803d04ea 0x7c42f2811d066a) (w 0x7ac1a889f893c7 0x3e400c88b30db6 0x30bc62d86e10db2 0x7cc10e854b0a9a)) (q (w 0x207c16389e31156 0x187417b85e504fa 0xf408e86170c26 0x30ac62d45e583e2) (w 0x207e0e1864f0582 0x47440f88f70ca5 0x7dc0f985e5007a 0x207e17b81f11156)))) (q (q (q (w 0xbde17b88f70079 0x13e41728b871701 0x9d440086e50dd2 0x70c32782c1045a) (w 0x20bc37082f70ca6 0x4740fe8697103e 0x7dc36a85e5007a 0x7f60f888ab098a)) (q (w 0x7b437284bb1661 0x172c37081f103e6 0x5c0f542f7807a 0x194c17b8801045a) (w 0x9d413d8c5b0572 0x7cc2f2803d023a 0xafa400c1f103ee 0xf408e82211496))) (q (q (w 0xf5c36c481f83e2 0x10d42888351071e 0x186430b86130c1a 0x18662f281f103da) (w 0x9c078869708b6 0x4740e182bf01ba 0x20be45586e3007a 0x207c0f881f715ae)) (q (w 0x1ba440088ab060a 0x1b8445985cd0db6 0x22ac01e81fd0b96 0x3043f582be9003) (w 0xc1440f882f0ca6 0x22ac0fb803d023a 0x13dc37486e103e2 0x21c28d86d88fd7)))))) (q (q (q (q (q (w 0x9ec62d86531856 0x22cc40084f70fd6 0x172c2e686e10db6 0x7cc2f2803d03fa) (w 0x7f60f888ab03ee 0x308a28dc0f7109d 0x2bcc16181c50d6e 0x7dc0fe827d0b8e)) (q (w 0x7c401e811d1156 0x1fae2f2861e83fb 0x20062f286470079 0xcd40ff821903f1) (w 0x207e0fe81f1023a 0x116c37188b30c31 0x194c01380f10d2e 0x1b6c18280c11446))) (q (q (w 0x173406e86e10dd2 0x207c16082bf0b96 0x186601e811d1002 0x47462d81f30cdd) (w 0xf430c81f103fa 0x265c17b8c649003 0x7f405085e5023a 0x20040de827504fa)) (q (w 0xf430c827b0ca6 0x7c440081a703f2 0x1542f283d285ef 0xf640f882f7009a) (w 0xb1c0df8c5a8c33 0x1b92400c5cb0586 0x207e0fe80a118ce 0x20be19b818b01f9)))) (q (q (q (w 0x186640f86190db1 0xf408e8801046d 0x1540fa80030bca 0x20bc0f882f7009a) (w 0x2400181fd023a 0x25dc371411d85ee 0x47433b823d0c32 0x1b940fb86d1085e)) (q (w 0x7c417b81fd0142 0x9f413a84ba823b 0xf408e86eb060a 0x7c417b805103ea) (w 0xc1208ec1fd0142 0x1b460f882f700a2 0x172c25d8b310dc1 0x7f405086e503da))) (q (q (w 0x9d413e82f703ea 0x2e3a40fc1f1007a 0x2aec370482f837e 0x18642f28605105e) (w 0x9d452684c518b6 0x207c371827d0dca 0xc0fa842f0da2 0x7c40fe80a105ee)) (q (w 0x1faa08ec11d007a 0xf408e86db0b9a 0x14dc371411d8dd2 0xd4436c41f18dc2) (w 0xbde45386e683fb 0x1796101854b03f1 0x1866028805512e9 0x1a62368c59b0629))))) (q (q (q (q (w 0x1fae003800b001a 0x3400580070ce1 0x20be0f98942903f 0x213e00680070331) (w 0x22ce1758c5914d9 0x278e3b581b30e59 0x27e629f853b0f35 0x17f42f084b30f1d)) (q (w 0x1bc4614a178002 0x292e1f9834c9447 0x1e7a526c5431601 0x37c3514a918b7e) (w 0x1c41f4a9b81d6 0x1cba55bc00b001a 0x2a6e54d869d01c2 0x2aee0b3816b0d0d))) (q (q (w 0x254256bc00b001d 0x6cc4614951801a 0x1cf40d987a09663 0x2e06000861a96fb) (w 0x11ea5c7c3f11821 0x2f2e20689951636 0x2ff61be8387108d 0x30b61bc8381108d)) (q (w 0x28ba632c4ab0775 0x9e45704a2f8b8e 0x32560f6821098cf 0x66264bc1b310e1) (w 0x230a64cc0ef01e6 0x186a64dc54100f2 0x1bc3f04c9d8a7e 0x3286190811c993f)))) (q (q (q (w 0x1d32651c3270239 0x1db23dec9670f7a 0x9924b3c5410a76 0x94419c426583c2) (w 0x329e0fa87b8994b 0xee2654c9ab03f1 0x264a655c3510a7a 0x81c05749938356)) (q (w 0x6e41164cad8412 0x32c63108782995f 0x1912659c06f0db5 0xc3c1894cb5890a) (w 0xc4e2678554861f 0x121624484850cb1 0x28da244c4891969 0x9dc18244cf838e))) (q (q (w 0x13b46158c628aab 0x32d60988836946f 0x26ca65bc1310609 0x104c4aa4cb981ba) (w 0x32f604084ac9977 0x8aa45fc07b117d 0xb4450c4cbf810a 0x330e1cb86b69983)) (q (w 0x331603e839707a5 0x331e12782490df1 0x1df2664c1710eed 0xbcc37c4ccb8a6e) (w 0x12fe25f86a2999b 0x1be2667c1870671 0x333c623824b048a 0x334661085d8999f)))))))) (q (q (q (q (q (q (q (w 0x2222669c6231701 0x8140a24cd5851e 0x3366168856c99af 0x1dea5b4c02116d1) (w 0x18c41974ccb9996 0x3376314897a99b7 0xd3266fc53b0ef9 0x33862b588cf075a)) (q (w 0x253a671c263171d 0x2c24a7c54313a6 0x1d431d4ce58316 0x2a6c36d407580ee) (w 0x18ee2128ce080ef 0x20662e388190585 0x3022670c4890465 0x96c37c43f387e6))) (q (q (w 0x2fac41b4c0984c2 0x33a614b85f299cf 0x1e02675cad917dd 0x3b441b4ced8b5e) (w 0x172c0f48a3499df 0x13fc1fa856c946b 0x33ce2d086f899e3 0x2c4a67ac4f917e1)) (q (w 0xba46204b1384fe 0x1d1466486da99ef 0x2024463879a9993 0x33e616b832a9013) (w 0x33ee3d385390ee1 0x1eca67ec2d70d71 0x9ca67fc5b30b72 0x1c44ac49d793ae)))) (q (q (q (w 0x340e13585629a03 0x23d2682c1f31065 0x1bc4ac4d078472 0x342e0fb850a9a13) (w 0x343639e86790dd1 0xc1a687c4571401 0x14ec60f4d118406 0x3456043822c9a27)) (q (w 0x345e19e8341086d 0x2e60c980b913ad 0xc6a0c9c0871799 0x2144b043198632) (w 0x275e01b80ac8637 0x2f362ef85dd0f4d 0x29ba68cc0350249 0x34761358d1b8b82))) (q (q (w 0x56268fc07912b1 0x24dc0ac4d2180de 0x8ba691c6d50122 0x1b44ac4d25810e) (w 0x14e4297876e9a4f 0x1a0c1ef868c9a53 0xc9439f468392b6 0x1daa01ec0d9007a)) (q (w 0x1eba06cc5410a7e 0x12d425983e708ae 0x34ae2ef878a92b7 0x1cfa509c4831425) (w 0x16f439a4d2d8bbe 0x91c1154d2f8b82 0x18c1a64d3183e6 0x34d625187389a67))))) (q (q (q (q (w 0x1a72621cc430da5 0x1a7a538c91914e2 0x1a5a48cc91912e2 0x38e2178a9b01c6) (w 0x23a2170c2e1033d 0x2c427497181c2 0x34de6848686909f 0x1cc269cc9f90c35)) (q (w 0x14fc4a04d379a6e 0x29be16b8a6e9a77 0xb8c16f8311033d 0xb7e11d87fd065a) (w 0x34f612d82610e11 0x1ff269fc4571409 0x7e44a147fd85ae 0x1dc26a0c2830012))) (q (q (w 0xc0a6a1c76d0bc2 0x347c398455f8abe 0x351e34184b69a8b 0x1dba522c4831489) (w 0x7e26a4c5410a6a 0x6b4688847f00aa 0x4e42fa83050bee 0x1f7a688cabf0932)) (q (w 0x1545724d4b87b2 0x353662d855e95cb 0x19c26a7cab50dcd 0x65c1604d51956a) (w 0x1ecc2f087a89aa7 0x1d1c18f87189aab 0x2f421680da9aaf 0x10b621688b6817b)))) (q (q (q (w 0x4926acc5dd0f01 0xc341954d5b8072 0x122c2438658861b 0x1b4c67c86e88917) (w 0x174e2e9832e99f3 0x175226ac35109a9 0x19e2264c4cb0992 0x7b44f944cb82e2)) (q (w 0x18cc190832e8bab 0x7d4183463382e2 0x357662d81ce93e7 0x52a65ac1351969) (w 0x316c1824d5f80c2 0x358e6a580b29ac3 0x2b5e003800d15ad 0x1a3a6b2c2930e11))) (q (q (w 0x51a6b3c6930bba 0x354a249c49301ae 0x7741634d538336 0xa861508c9a9ad3) (w 0x1dc264dc2d70c65 0xbbc5884d6b8b5e 0x1ff631687fc9623 0x32da537c5b314dd)) (q (w 0x140c5c74cb784f6 0xa141194b8f84c2 0x4d4098883e8467 0x35b602c80aa850b) (w 0x47a540ca810f21 0x6cc2b14d6f806a 0x1b9a6b8c6e10ac7 0xebc0554d738bc2)))))) (q (q (q (q (q (w 0x5ec0c18674875f 0x33fc67687829aeb 0x35de076865299db 0x35e626081c90339) (w 0x35ee3d885df0f49 0x51a6bec2790609 0x33f43654d7f8f82 0x1cb416b877299fb)) (q (w 0x1dec2df872e9b03 0x343344d839a5e 0x1e7a334c00b000e 0x2326464877b0b72) (w 0x19826c2c4990bed 0x361e0058007001a 0x49a6c4cad90699 0x178464e4d699ad2))) (q (q (w 0x59435d4d8b8b62 0x363e09a86f29b1b 0x1b4a6c8c1ff109d 0x1cd26c9c6e70b76) (w 0x1cea6cac5bb0b6e 0x1c22548cd951522 0x1df26cbc4bb04be 0x1eaa6ccc7810bc2)) (q (w 0x2ad43c74d9b8bc2 0x219419a4d9d8f16 0x5940b786749b3f 0x368e0d58bc89b43) (w 0x1baa6d2c7090abd 0x177c3754c5398a6 0x2acc5214da78dc6 0x6ac1334ab381ea)))) (q (q (q (w 0x62c57d4da98352 0x36845bc867695f7 0x1afc492876696f3 0x249607a877f0f0a) (w 0x8526d5c1610d81 0x16cc3b94dad80f2 0x36c62d08bc89b5f 0x1a7a6d9c6790db9)) (q (w 0x1a5a6dac17102d6 0x1eba6dbc1710302 0x1a9a6dcc7390b6a 0x1faa6ddc69d0b7e) (w 0x5bc0b5867304ae 0x5ac0b286949b7b 0x1a5c0ba86b29b7f 0x98c0c641759b7e))) (q (q (w 0x1dba6e0c337066a 0x2ba43bf4dc391d2 0x11843b94dc58ece 0x35cc3714dc78d42) (w 0x1abc4b887829ae7 0x372e42783029b93 0x11843db4dcd98b6 0x12343654dcf8d62)) (q (w 0x16cc37c4dd18f6e 0x37560c4833a9ba7 0x375e0b7817f0d2d 0x375c33b816b0ce5) (w 0x36be6d787669bb3 0x1ba26edc98d12a1 0x10bc2d98ca31b92 0x37762d68a989b93))))) (q (q (q (q (w 0x6246efc2570665 0x378e0378abc9bc3 0x36ba6f2cca30c35 0x5ac082842f1b92) (w 0x36bc2a488069b5f 0x36be2d6842f0c3e 0x372607e80c11525 0x379e13e87f90586)) (q (w 0x95c1038d850319 0x30a26c2c337066a 0x2ef45424c298356 0x171c55486471642) (w 0x37ae00f89b29bd3 0xc146f6c12b14cd 0x9f4070816b1946 0x2f346cd87b49bdf))) (q (q (w 0x27e46cdc61b179b 0x328c6d78def1552 0x37ce4688d9a9be3 0x36bc651820d1be2) (w 0x280c1824def9bde 0x37026f8c16b04fa 0xc14427813905ce 0x37066148c5b0606)) (q (w 0x352430d89711a85 0x36bc6f88dc102d6 0x25c60828def1946 0x35726fac5cb14f5) (w 0x280c1834d5d9b0a 0x2dec25d8523189a 0x37040b58d5d05ce 0x12ea6aecdf5020a)))) (q (q (q (w 0xc0a6fbcc5b113a 0x2dec1578523189a 0x35746fb81ab1b0a 0x4141068dc112e2) (w 0x25c66518def1be2 0x379a6aecc291a99 0xbac21781050b8e 0x27ec6f94d8592e2)) (q (w 0x36bc651820d1b0a 0x20b438d4d8592e2 0x4e424c8c05060a 0x9746d7c18d0e37) (w 0x36146f88335066e 0x328c217897105d6 0x138c2cb4971820a 0x28fa6c2c5c70582))) (q (q (w 0xcc466b4a3f964a 0x171c38488b299af 0x139422948b385ce 0x37063f6845089cb) (w 0x11b26f3c18916b5 0x2c2c5174def8696 0x27d2585c1a90b8e 0x13024fac27d01ba)) (q (w 0x26cc5428df189c6 0x37ce13e85c70586 0x6724fac64713ea 0x27d26fbc0f701f2) (w 0x31e26fcc16b1946 0x1e7a6edc70d1bb6 0x1eca6fdc5af0b62 0xf843474dfd8b6e))))))) (q (q (q (q (q (q (w 0x26343d64dff8ee2 0x26343ba4e018f62 0xd846e04e038ee2 0x38166fd861a9b83) (w 0x1dec703c5dd1939 0x17342e586350f0a 0x330c4204e098b5a 0x2c9c3f68c1901fe)) (q (w 0xee23f6cc6306c2 0x330e6e3807907be 0x316a705c5cd0f05 0x1a42706c1cf0c2a) (w 0x12cc1f08dd11bce 0x328c7028773096e 0x328c70682e71bb6 0x2f341068aa902d6))) (q (q (w 0x37f43d04e0d9bf2 0x222c7064dfb9bf6 0x9d444e4dfd9532 0x17a62f48334913b) (w 0x1dca605cc0b09e1 0x38043d74e039c06 0x35247018ae91c03 0x5ac6fc8dfd1946)) (q (w 0x37ec30d4ae99bea 0x8343e38bcd1c07 0x328c6fe8ae91c1b 0x37ec52e4ae99bf2) (w 0x29766518bcd1552 0x1eb46fec5af0f5d 0x35ae6b587729c1f 0x37d46a3825d0669)))) (q (q (q (w 0x16dc3ce4d4785d6 0x3832709c7ad1c23 0x2ba452e8ca31a8e 0xa74704816b1bf2) (w 0x1e8252ec9711946 0x2f345548dfb193a 0x29742308df91946 0x23a406e8a5895d3)) (q (w 0x1ebc6e3807907be 0x4146518d491842 0x1184705845502d6 0x2966574897114ba) (w 0x296264ec36108a1 0x37ec4534a599bea 0x29643e38dcf0f66 0x414651820d15d2))) (q (q (w 0x229e52e84611bf2 0x29663848007078d 0x1440fc851f0589 0x9f44e68303060a) (w 0x29761068647177a 0x2ba600580071909 0x2974642c9fb1ab9 0x2f2252ec8a7041a)) (q (w 0x8342a7471f8e3e 0x35761ef8c4a9a8f 0x113c229837b08d9 0xd842a487f29b9f) (w 0x24f45ea85a89bf3 0x17944fe85f697ab 0x9f418280510c8e 0x2c143364e098f72))))) (q (q (q (q (w 0x11542308c21168e 0x414106854f1c12 0xc14028864702d6 0xb12704c7b904fa) (w 0x7e44e68e0d8406 0x14470485490982 0x191c13e87b9060a 0x38264538a5d041a)) (q (w 0x2f5470acb1b0be9 0xab45ce8dc51c2f 0x148c1018303060e 0x2e1c25d8b7b066a) (w 0x3866106889d0b96 0xc1c1568b9d089d 0x308419a82030606 0x11545c384bb16f6))) (q (q (w 0x8342e5889d1c32 0x386e1068b169c33 0x386470d85cd1b89 0x11847058b169b8b) (w 0x4141068e191b8a 0x229c52e897102d6 0x366430d4b179c12 0x2e7470b8dc59bf6)) (q (w 0x80c1818307055a 0x12ec5bd83350a46 0x37d43e3889d170e 0x382c2e68dc49c17) (w 0x8346fa87c71946 0x229c52e8e09162e 0x281433b48a792e2 0x2976280883292e3)))) (q (q (q (w 0x5d46eb8de70ced 0x35766ae86d8962f 0xc0c16180c114ed 0x171c13e87f9060a) (w 0x37164e786e894ef 0x1bac37385dd1946 0x229c371853b14ee 0x16dc53b82f69baf)) (q (w 0x1b9217bc6e10a7e 0x1b9c6f48df51aba 0x834371853b131a 0x1bac37482eb1946) (w 0x229c6eb86e908c2 0xb9c4e18105162e 0x2c5e4538dd705d6 0x1b9c2e384c11509))) (q (q (w 0x2c5c370853f131a 0x328c3758dd70dd2 0x22745c34b17914e 0x2c5c53b8c85066a) (w 0x284c19c4d5d841a 0x1ee42f281ff0bee 0x284e2e5861f194e 0x284c5c38ae30671)) (q (w 0x2aa436c86e507be 0x38341824a139bea 0x2b8e13e87b9139a 0x1b8426085b11a9e) (w 0x1184371853b1426 0xb9c17586e91386 0x328c4538b171aba 0x284e6908672914f)))))) (q (q (q (q (q (w 0x5bc6d08c4715ad 0x353e1038266962f 0x35763d78a050d21 0x16bc7078a050d1d) (w 0x36b46b54da19aba 0x172c67680f51b82 0x375e14881249b5b 0x13e41f3823d17e1)) (q (w 0x38266518e029bd3 0x1ada705c8a70d5d 0x21dc44e8d850016 0x172c13e82c30c8e) (w 0x34826c2caf3037e 0x2bec400869101ba 0x3792690c2ed0c2a 0x11542734de5979a))) (q (q (w 0x17a41188d5d1b5a 0x290c1638335035e 0x172c6518ced01ea 0x83446884c505da) (w 0x2f3469088d10c36 0x382c1768d851946 0x2c2c59044e7841a 0x139c590c20d04fa)) (q (w 0x1e82690ce0b05da 0x1edc6fd87b31c0e 0x139e2738ca31a42 0x1abc17682d90d95) (w 0x139e45384e702ca 0x328c4fa898d0d59 0x1ac4354853b09ce 0x379c3f549f5914e)))) (q (q (q (w 0x19cc19b82e705d6 0x27d40ae816f1b7e 0x138c53649f5914e 0x9f45798647113a) (w 0x11546d04d218b96 0x290c16388250bd2 0x172c2d98ced124a 0x8341768d2105b2)) (q (w 0x234430d8df51552 0x34845e68ca31552 0x83427389f505da 0x6fc0f284ec8bd3) (w 0x17a459044ed8b96 0x3824412c9f505da 0x187c2968de4924b 0x2c862f488251bf6))) (q (q (w 0x35764a885dd0e19 0x8c4109806f1acd 0x357446587c503da 0x20946fd8ca30c36) (w 0xbb457d86150bd2 0x343c3bd4afb93ea 0x2bec29f87a30d86 0x27d417682d909ce)) (q (w 0x2bee59085cd0bd2 0x17a457d87c71249 0x30044128bcd041a 0x1202492c9f505da) (w 0x3812489c47d1226 0x209449287c7179a 0x17a42738ca3041a 0x17a60c3833289cf))))) (q (q (q (q (w 0xbb4273815d066d 0x21dc42744e793ea 0x1ee439384e315c2 0x171c323827d15e6) (w 0x18546a64727866a 0x36a46a78b7a904b 0xcd41068727104a 0x6a45c3472789ce)) (q (w 0x1c9c12f81d915e6 0x1faa393c4e7066a 0x62c12b825d113a 0x83419a83370e4e) (w 0x24cc3554727914e 0x1ee45718bbd03da 0x24960378ca30c8e 0x2dec355851311fd))) (q (q (w 0x14ec1068925190a 0xbac17387eb0d52 0x229c39382ed09ce 0x120c52b86a091ff) (w 0x130435585f71bea 0x1ee45718bbd0406 0x17844e749258c8e 0x379c0ba89250d5a)) (q (w 0x1aa429d88ff0ce6 0xbb417587eb0d5e 0x328c273872705ce 0x2aa417b44e7914e) (w 0xbb453b86e71946 0x1bac45384e70d2e 0x14d46e242f789ce 0x177465182f70dca)))) (q (q (q (w 0xbb453b86e70dd6 0xbde27388a70d2e 0x2092393c2ed1689 0x1b6a412c33504be) (w 0x36a45c348ff8b72 0x1c9c17b8825066a 0x229c34b82ed14ee 0x1b1a17bc4e7041a)) (q (w 0x1dfa273c67507ce 0x139a393c79d0b7a 0x1ec2273c4b71402 0x139e2738693137a) (w 0x149c29283a91959 0xbac0d188b28a4b 0x1a4403987728a4f 0x31e46038c82904b))) (q (q (w 0x236c41e48a78fd6 0x22ce32b86990cda 0x2f2104c2090761 0x8343de40bd8532) (w 0x38e14e80e28763 0x32aa0d8c5c90361 0x150c67844a7894e 0x236e2a68d248f7b)) (q (w 0x2392492c3251479 0x9d418248e58b66 0x26f62e28bca9267 0x1f2a4cec6291339) (w 0x36f46da47cb863e 0x28f63148de893eb 0x21c253bc3791825 0xc7c68348718b6a))))))))) (q (q (q (q (q (q (q (q (w 0x2c861918d3a95f7 0x13525e5c16d193d 0xc8c3fe44d58a7a 0x462e480108ffb) (w 0x23d2600c62b0bb1 0x12ac4744c13863a 0x1286250895a8957 0x176a4adc3230551)) (q (w 0x11cc1834c9f8b62 0x3a625480e89957 0x33e2254c5371235 0x18c416f491b823a) (w 0xa36264828c85bf 0x2e9a264c5c70ff1 0x14c44ce47f98b96 0x2a162e38a84933b))) (q (q (w 0x135257dc62d15f5 0xb9c64944d58b7a 0x304e3168c129927 0x3702656c3270955) (w 0x17842544cf18b92 0xb7e18f82de8953 0x129a3f6c5c90fd9 0x13c3854cf987c2)) (q (w 0x107c1a58ab89a0f 0x213a55cca31082a 0x1c246e54d0f8406 0x17d45478c449a4b) (w 0x374c63c4c4590ba 0x35360ff81f89a77 0x2c6a6aec2e7066d 0x34ac3c94d6788e2)))) (q (q (q (w 0x218c651861b1a57 0x1b826c2c2f711aa 0x177c35441fd83fa 0x177c3454da18d62) (w 0x1df26dec6931b5b 0xbdc6ce4dc18bbe 0x80c6cb893a9b3b 0x2dec18383051a1e)) (q (w 0x365e15783029277 0xbdc46a8ca31b39 0xb2c1768cd091ab 0x2e640fc859910ee) (w 0x9f43dc830500a2 0x2354323820d0f22 0xbdc43182f71b0a 0x23562f0878a90c7))) (q (q (w 0x3346037823d1185 0x1b36375815f0d99 0xcda6c2c2e71bb5 0x2e1c19c4d9d85da) (w 0xf8c2534dc59aba 0x372e68b875687c7 0x1ee419c81ff1b99 0x92c33d4dd39aba)) (q (w 0x37961758863066a 0x36126f4c8a7156d 0x229e1658ab7114e 0x1e443c184a10d21) (w 0x301c64187ea9b0b 0x63409c8d60980f 0x139a641c251048a 0x139e16c833504a2))))) (q (q (q (q (w 0x145427c83e70aa5 0x1dfc3be877b0d0a 0x202427384570f0a 0xafa273c33504a2) (w 0x4ec43d855381e2 0x316c18283031926 0xcd412284e7156e 0x37940ae8c830cf6)) (q (w 0x139e431867b066a 0x374450281871839 0x1e0c3d786911b0a 0xcd412884e70f22) (w 0x139e431867b02ba 0x4e418381f3180d 0x2f34676818d0c36 0x22ca641c2cb1012))) (q (q (w 0x20bc034807b00fe 0xb9c16588a703e6 0x33b4641861b05da 0xcc41738809179a) (w 0x1f3c5c248a785da 0x1e3c3c6859b131a 0xb2c40488a70f26 0x22ce03f818c914f)) (q (w 0xc1c09e81390346 0x26360f9882f00d2 0xcc417688a718f2 0x19ec6f284e705ce) (w 0x152c63144e790c6 0x131427385cb038a 0x139e431867b1bca 0x1efc3ce853d0edd)))) (q (q (q (w 0x1e9c29b879e8f7f 0x1eac29b87a2914f 0x28464080909907 0x2ada273c86309ce) (w 0x31ec4048ddb180e 0x92c19b82cb05ce 0x19ec6ce8339048a 0x218c33d84e70ff2)) (q (w 0x1a1c6d586dc980f 0x32344f04d8596f2 0x218c2738c071136 0x29b46498af289cf) (w 0x9f433d89ab150a 0x139c43185c70c8e 0x151c58581ce93c3 0x1304323827d150a))) (q (q (w 0x14dc36241cf8b8e 0x151c32346c38d86 0x139c0e789e0980f 0x3822273c9e11552) (w 0x278633d88d1179a 0x29b26cec15f0d81 0x278413e84c1113a 0xc0a4f0c4e70b9a)) (q (w 0x92c10e8dab98b6 0x309427385cd0c3e 0x20826e8c33513c2 0x361c3f58ab708c2) (w 0x91463b8c7b0c92 0xb9c165820d0652 0x26346f4464985d6 0xbac17382cb0672)))))) (q (q (q (q (q (w 0x19264f08dd10c92 0x186a3f5c34f1545 0x37ec5e688090c92 0x88c4658a6c8c93) (w 0x2a14323827d15e6 0x17344f084c10c92 0x6dc62d464989ce 0x3d416389e1184a)) (q (w 0x19241768a430b9a 0x273c3c7464989ce 0x1fb2410c2f7179a 0x2c9c2698cf103be) (w 0x328c41047ed8a92 0x19243fc867b11a2 0x15e62cd85788cf7 0x29b462c8ca70a4d))) (q (q (w 0x227469080f901ee 0x9f42a58df31616 0x11da293c5cd0c8e 0x8f43e44821881a) (w 0x1924293867a8f93 0xbdc3c8452789ce 0x192447085270e4a 0x34e4048452789ce)) (q (w 0x37ec0508d9a8c93 0x139c2e6888b0a4e 0x149c0e785271552 0x1daa0e7c5271552) (w 0x25a434d44e78a72 0x2e1c19a82cb05da 0x1c9439084f9113a 0x73c43187170e3a)))) (q (q (q (w 0x2e7470b45279bf6 0x148c6878303055a 0x2dec5c381a7066a 0x173444e893b0976) (w 0x149e0e785270cf7 0x1442608ae303f1 0x1a6e13e87b9060a 0x3212293c1cf0a4e)) (q (w 0x149e0e785270d36 0x1a6e5c3821d1195 0x3a38ec2511b5d 0x21ec330866d1a7e) (w 0x83438e80f1106e 0x232c0fb825102ba 0xcc464982bf0182 0x91462d8b87060a))) (q (q (w 0x1c760e785270496 0x3732445ca290bed 0x1f1417682eb131a 0x1c76293871d066a) (w 0x1a41568b9d0369 0x2dec49d8d0f0606 0x1a6c19a87c505d6 0x1a62e6861f0a9a)) (q (w 0x149c034871d1b89 0x248c62a4069839e 0x6d64fd82530a8e 0x88c0f98a2f1b99) (w 0x9f43dc84c115c2 0x6d403485c70c8e 0x1ba2034c1cf0a4e 0x25c436e41b590de))))) (q (q (q (q (w 0x1dfc22b878c8a4f 0x92c19d469b8f5e 0x1f1616586f48e3b 0x234c38c8c5f0e29) (w 0x37d433d88630e42 0x24233dc069039e 0x218c61087251776 0x37dc2c284528e2b)) (q (w 0xbb438a8ae309c2 0x2e6443b85990596 0x1ee4182805103f2 0x172c30f867b04fa) (w 0xbb60ae81cf00d2 0xcdc5c382eb1ba5 0x73c1768d5d0672 0x29cc03485cb174e))) (q (q (w 0x146a034c0690b96 0x30461741cf84f6 0x213a28dc0fd05db 0x109c6e7467b83e6) (w 0x2d1c13f80f70b26 0x201c6cd47158822 0x218e1728bda8e43 0x21be37986610d32)) (q (w 0x234e6da8db70da9 0x1d343a98aad0e9d 0x1a408e83210e92 0x1c824b4cc211277) (w 0x20246cd47219012 0x1c864b4872092e3 0x27724b4c0691155 0x2a145368af30446)))) (q (q (q (w 0x171c13e89ab174a 0x13044998a6c931b 0x26ca499c27d0b8e 0x268e13e85c71346) (w 0x1c84323898d1b92 0x1d3c2308aac8e43 0x1a7c3a4874d0ea6 0x273e034811d0642)) (q (w 0x278613d80f7078d 0x25c64e78dfb12e1 0x21bc499c13d1265 0x263438a88ab0122) (w 0x1a44b8864711a6 0x195238ac7210b9a 0x1d32390c6610a62 0xd3c26849719942))) (q (q (w 0x3d422884f9097a 0x1d143a4874f0e96 0x134630b811d0642 0x25c42688ca114d1) (w 0x1a449d845508ae 0x268458744d18e2a 0x1b92466c0ed119a 0x1344701493b82e2)) (q (w 0x354a268c809179a 0x24cc2e3819d150a 0x171c323898d119a 0x298a268c71509a2) (w 0x4dc59d47158906 0x1bcc02d8bf49267 0x26360fb887292e3 0x1bcc4d0c27b17b9))))))) (q (q (q (q (q (q (w 0x32dc379498d931a 0x1a44c649cf9a16 0x5360fb814c931b 0x25a64b48ca11319) (w 0xf424c6c0551459 0x11f4222885d07de 0x28be03e83970902 0x281433f80dd1a46)) (q (w 0x118437980fd027a 0x9ec5fa4a638d3e 0x1f9c3a44a6394c6 0x1f9c2f0874a8fcf) (w 0x234c53189a30e9e 0x28f651e867e8fcf 0x23dc379898d060d 0x4f409d86f2931b))) (q (q (w 0x28f4048498d931a 0x298e1778d18947b 0x2a8e18381f51ac1 0xd458881851565) (w 0x28f42018aa305de 0x3d422786f3027a 0x115c5348745119a 0x23363a4898d08aa)) (q (w 0x9f40cd81f50975 0xc1c182827b04ea 0x1aec0988d8e931b 0x23344c686d502ca) (w 0x25a426880690fce 0x281417286728fcf 0x28bc35048cd97b6 0x2f6c172869711d2)))) (q (q (q (w 0x2407e88cd01ba 0x276c2f086a8919b 0x37ec5ed82e50d5a 0x2443e388cd1346) (w 0x23363f384d112d2 0x1a446688f710dd 0x21ba466c9690122 0x1a4466813d0276)) (q (w 0x284a437c9690122 0x28bc6e348cd88c2 0x308434b88cd11d2 0x1a5c31c80dd08c2) (w 0xd3231cc46101ba 0x330c466c355108a 0x113c23086970806 0x11546108451069e))) (q (q (w 0x278434c8639027a 0x115c2308c21182a 0x1f1c268829d10de 0x1a446989690122) (w 0x17562ea830a8c73 0xe5c4ed8c5f1a85 0x25a43e3886f8e16 0x2a4c40380090fce)) (q (w 0x21ba4f0c63901ea 0x3254183486f8012 0x21bc2e682c7035e 0x8ec3e38bdb0596) (w 0x27844d18dfb0122 0x662437c9690fce 0x2786183830504f6 0x284e09e886f90de))))) (q (q (q (q (w 0x3744d18d510cad 0x195432985b102aa 0x21bc0958a130276 0x1d9a437c9690f8e) (w 0x1b6c38588e9072e 0x2406e80f51526 0xbbc01c8ab291d3 0x1264551885d0073)) (q (w 0x1c2c524847d0806 0x642509c00900aa 0x2a8c1778d6914c6 0x17342278403116e) (w 0xc2c55f89db1b32 0x23a44d18dfb1426 0x25a404887c700d2 0x115431c87e709a2))) (q (q (w 0x33ba474c86f08ae 0x23a44f049db81ea 0x276c09d887c91d3 0x21bc22b88e9027a) (w 0x263426846398c72 0x21be09a86b289a3 0x21bc35981310ca5 0x18e40bd817109a2)) (q (w 0x120c58a46398fce 0x1aac183805508fa 0x18e4034874d0fa2 0x1c2c1cb8dc28fcf) (w 0x37407a8a930dca 0x1e92437c0090122 0x21bc4d187ad1b16 0x1e744b480910fce)))) (q (q (q (w 0x23dc33047e78c72 0x19823f3c6390fce 0x21f609e886f8276 0x1d3449d86390fce) (w 0x2fc231cc0690c72 0x174611d861b0ba2 0x1f9e0678185023d 0xb1a474cd8d0da9)) (q (w 0x28ec31c48f78c3a 0x26362a683d69277 0x24ea509c4050b25 0x3dc587493b827a) (w 0x298e0c28144947b 0x29a63a585e10e9d 0x27a2556c5c71625 0x24ec09d86550e42))) (q (q (w 0x15ca390c4d112d2 0x19c22b9c1971972 0x194c2b986570bc2 0x1344390813b0256) (w 0x5c435944d19276 0x194a390c8e902f6 0x273c68588e982e2 0x5c436c493b8e42)) (q (w 0x126423d49698e86 0x1d240b886e0939f 0x23a647486f29567 0x24ee4f080091275) (w 0x2b8e09b813311d1 0x1a426887211276 0xc7c3f244d18c72 0x18e45498dfa8c73)))))) (q (q (q (q (q (w 0x1d443d787250f42 0x1ba231cc4d100d2 0x1d4430d83218642 0x1ebc3d0853100d2) (w 0x26ec6fd493b89a2 0x24ee31c81f71276 0x24240f981b70019 0x3dc0e789871366)) (q (w 0xc8430d88071bf6 0x1a43a8893b0cda 0x13443d787a10a62 0x2a4c6aa43218c72) (w 0x19b2190c4d10642 0xc84268813b027a 0x13460b886e88643 0x18e63a485370e95))) (q (q (w 0xc5a49dc0551679 0x14dc3384b0b80f6 0x15141eb4b0f8caa 0x29ae535834c9627) (w 0x8a258ac34b07d2 0x2cf62a3824f036e 0x2e1e02a80090e15 0x22ac5d2ca3b13c1)) (q (w 0x1a46fd86390c36 0x2e943244bbb9942 0xc1a324cdfb1776 0x33825c3c9e1170e) (w 0xdfc0924aaf955e 0x2e443a1437b86f6 0x139e273879a9777 0x1e12324ca930c91)))) (q (q (q (w 0x2f343244bf59ab2 0x1aa42f086ac982b 0x173422780f518ab 0x115422b84611b32) (w 0x1a423d8a690e2a 0x17843cd47158c92 0x2bdc4f04c598f3e 0xe462a4c5f88fa)) (q (w 0x2a8c4fe845508c2 0x27844b9885d0e16 0x305424884990c92 0x2a4c38a8c5f08de) (w 0x192616883ce8073 0x19c45878ca11569 0x4ec09e86570de6 0x1c566fd803900d2))) (q (q (w 0x139c29b853d0ed9 0x18742a389a489cf 0x14c0258236934b 0x2ad61bd836e93fb) (w 0x2c3c32985730c35 0x4ac034813d1156 0x15ce40387150072 0x32606380c90b2d)) (q (w 0x3242b9840d1399 0xe438a85c70982 0xe61908715180e 0x33613d89730199) (w 0x11943eb83951675 0x2c444f98a588ae7 0x3d41e382750ae6 0x234c49588e9170e))))) (q (q (q (q (w 0x1a401c872102ba 0x33c07680cc878f 0xe41e3872111a6 0x1c845718a9300d2) (w 0x292a066c03900d2 0x239c24980af006e 0x954585805900f6 0x24ac39089e1078f)) (q (w 0x574066806911a6 0x1c8457183210072 0x331201cc0690072 0x3192066c54507e2) (w 0x3dc4de4493871e 0x186e17287ca8ae7 0x132238ac4a502a1 0x78433d4a4b950a))) (q (q (w 0x284a33dc22d045e 0x13c1ea4a138b3e 0x2a1649c85f494b3 0x1c2e004813d0e15) (w 0x66c1814ae3872e 0xe544ae4b0b8332 0x301e1ca847692bb 0x289260ac4bd0bd5)) (q (w 0x9b2512c34b0746 0x11f2136c5cd01ee 0x134a62fc39713ce 0xd8438188b9033a) (w 0x31de20789548e07 0x1da603cc0713a9 0x38e153807781c6 0x318a63dc259109d)))) (q (q (q (w 0x1aa631c1970342 0x29c41974c85840a 0x180e30188469927 0x112a64ac1f71691) (w 0x2cdc2c9444b86f2 0x49c14a80da966f 0x16d439b4ca78242 0x32e648c8728996f)) (q (w 0x330e69485330f49 0x3316011801f08a1 0x19d60b681630ce9 0x1cc2670c0710d25) (w 0x2aec36e4a819502 0x1da255dcdd90d4a 0x5c43a5496992d2 0x33c63718cef8f16))) (q (q (w 0x1aec34f815f0da9 0x1a560b486949a33 0x1ea2259c0010965 0x45224cb7996e) (w 0x34860b88a56948b 0x1fa25c4c0011711 0x9ac4a247e9874e 0x274600089d09a47)) (q (w 0x34a66948cc30ed9 0x1cb269cc23d1641 0x1ce23b5c76b0b7e 0x1c3269fc79d0b7e) (w 0x1c366f38c49188e 0x1e7234ac1630d29 0x1cc5904d518b62 0x35662df8b8080e7)))))))) (q (q (q (q (q (q (q (w 0x201238ec2f30e39 0x58c36e4d5d86ba 0x1b0639087470d82 0x1ef20aac00102a9) (w 0x35443d74d6184aa 0x33c07781209aa3 0x2bfe07c8afe9ad3 0x1dca6c5c5bf0e61)) (q (w 0x31e26c6c7690c56 0x1b926c7cab70c56 0x15ba6cdc6e90c52 0x37c0aa4daf84b2) (w 0x370e6528aba9b6b 0x147c6d74dc582ba 0x1a5c0b986b29b5f 0x284650886ea82e7))) (q (q (w 0x5ce68c869502e5 0x36d234ac31f1555 0x188c2f34aab82be 0x6cc33e45158a2a) (w 0x7cc38445e78d12 0x69c52e4d1984f2 0x342c14f4a5d8a86 0x27be00089ee853f)) (q (w 0x34661838d190609 0x2caa540c0011501 0x40ab4b2b838e 0x16403081f882af) (w 0x371e1278cae9b6b 0x24dc3a48b210e51 0x362e6c58788926f 0x152c1b381c709e9)))) (q (q (q (w 0x4c40cc83029b93 0xa7e685829f102e 0x55a25ac0010969 0xbcc2f44dcd8256) (w 0x37460fb81988bd3 0x374e3ce81b30e71 0x512492c0011249 0x1e40ab4dd98212)) (q (w 0x209e00088269bb7 0x5de35981770ced 0x37963c887fd0f19 0x1cc2268c4d10f21) (w 0x1c7c6284b5396a6 0x2b7c4324de99792 0x31ea6f9c88904a6 0x1443dc4c7b84be))) (q (q (w 0x19d40bb4df79526 0x16d42dd87b282ef 0x1cec2d7873c8ceb 0x14e43d44e038cea) (w 0x3dc0cc4e058ee6 0x381e2e682c91766 0x10c20acc00102b1 0x425b44318002)) (q (w 0x54e0008152896f 0x12c20adc00102b5 0x425744b18002 0x10d60008434895f) (w 0x10ca21bc001086d 0x41db44338002 0xee600083b8876f 0x1f821ddc0010775))))) (q (q (q (q (w 0x450247e18002 0x2460008090940b 0x2cba528c00114a1 0x46254b2f8002) (w 0x307e0008c1e9897 0x344a564c0011591 0x468b4d138002 0x2f2e0008bca9a2f)) (q (w 0x27a24f8c00113e1 0x417b49e98002 0x1f9600087e485ef 0x2802700c0011c01) (w 0x46e54a018002 0x1a600080689b97 0xe2293c0010a4d 0x419040398002))) (q (q (w 0x174600085d08643 0x8ba000c0011459 0x9ec15b819b003e 0x205600f8814945b) (w 0x1b4a704c5371701 0x256a03bca9b00ee 0x1dc0ac495b8366 0x382e1a884369537)) (q (w 0xe32706c0dd02b1 0x1b6270bc023002e 0x38663b3872d1a36 0x1dec3708d1b0e69) (w 0x1a5c68d869c9c37 0x387e1c783b69c3b 0x840e84e2188ee 0x38961a884349c47)))) (q (q (q (w 0x2da649f8b690455 0x1a12713c06f02b1 0x37c3f04cb39966 0x38ae0d788c29c53) (w 0xa8611d82a117b5 0x12d23f5c7eb0771 0x1e43f04e2d8906 0x38c62ff84b69c5f)) (q (w 0x562719c12b02a9 0x1b43f04e3580da 0x28d62628a349c6f 0x184c2d687eb02b1) (w 0x22343b847eb8c1e 0x1d3a446c06d00f2 0x1cec2ff82f70476 0x195a71cc78f0cea))) (q (q (w 0x15241e984ad072e 0x247607c891c9c77 0x1ed271ec18f0151 0x174c3d94a2f945e) (w 0xbdc3a781710c26 0x1b9c33a873b0bfe 0x1e41dc45d38f1e 0x17fc034874e9c7f)) (q (w 0x12d2720c6750e76 0x3dc32b4e4387b2 0x234c3f04e4581f2 0x391e06e80f50dce) (w 0x3904194878f06da 0x37ec452806d19da 0x1cea724c6750e76 0xca43c786751c8e)))))) (q (q (q (q (q (w 0x60c1974e479c82 0xa3c4a882470d1e 0xb2c72382c903c2 0x8a403682311c92) (w 0x184c2ff85ad114a 0x152c6768e410f1e 0x19d439d8dfb038a 0xb1c2a58a349c8f)) (q (w 0x1cec6fd81c50b5a 0x7cc4a84a358cea 0xb241478e47146a 0x37ec0e285ad058e) (w 0x1b9a51ac6750e76 0x7dc7224e4982e2 0x1cec6768e47146a 0x174c25b4a358cea))) (q (q (w 0x12da723c7ad1c72 0x2407e4e4b87b2 0x39243c74e4d8006 0x33fc3c04e4f9c82) (w 0xf641f88e469ca3 0x1dc4727878f0bfe 0x1b9c51a872300f2 0x28d42e987229c8f)) (q (w 0x1464189850e8ba7 0x181c30785ff03de 0x1e5c2448a2e83df 0xb82189c12b0ec2) (w 0x1e5c1898bdb05ba 0x1dc47228e410e0e 0x174c2ff84b300f2 0x1ab451a87231c72)))) (q (q (q (w 0x19d439d8e5101ea 0x554727878f0dce 0x174c71883e503de 0x3743c786131c72) (w 0x28d439187a71c9e 0x3343d641ef8dce 0x1cec722879f03de 0x1c8c03c87710cea)) (q (w 0x7be72886e7146a 0x391c0f785491119 0x28d439180790ee2 0x184c0ac8e510dce) (w 0x7be3738e4f01ba 0x1b9c0f78e270d1d 0x1c8c30980dd1c9e 0x38c43c741ef946a))) (q (q (w 0x2544322823285bb 0x14741a68501082e 0x15ac3de856d0a3e 0x1ecc2a18aaf0f6a) (w 0x1d843cb84b31bf6 0x390430985ff0e0e 0x37fc1ec8a350e46 0xb743b883db07ba)) (q (w 0xc62119c2310f1e 0x178c3c7863f0916 0x17fc197832d0516 0x1d8438386131c82) (w 0xb8c3d9428b8f2e 0x7ec10942e19c82 0xcbc19682e10516 0x390430786130bfe))))) (q (q (q (q (w 0x7ee51a872300f2 0x2d400a80430c79 0x12ac0ab82150426 0x1ed4242801580f2) (w 0x1c1c3b0879703f6 0x28d4391860f0c26 0x1e3c16e877107ba 0x1e3c2ff84b30466)) (q (w 0x37ea021c6e71bba 0x7bc2d6845106c2 0x10c67f878108aa 0x113c290890a816b) (w 0x20020fdc5ad03de 0x19d439d895105d2 0x7ec2b5423383de 0x8c4228835b0a86))) (q (q (w 0x16b422a81ef0ba6 0x10c67f87811bf6 0x14041778a7883f7 0x11843568233037e) (w 0x8e4347878f0f66 0x8c47208a350e46 0x1cec6fd80430ba6 0x1faa0dfc1fb0cea)) (q (w 0x1e467f878108aa 0x7ee3738a350e46 0x10c05a877107b2 0x123418a4043837e) (w 0x33fc64e8780816b 0x17fc2e884b6837f 0x8ce303860f0c26 0x9ec10a806d1c75)))) (q (q (q (w 0xb2c16382c3035e 0x7bc30786130b5a 0xf6451a87231c72 0x1e3c16e83df0ee2) (w 0x19d439d80430f5a 0x28d43918e4117b6 0x7ea145c0430f5a 0x10c3d6878f07be)) (q (w 0x6fc3b840438516 0x16b414584550086 0x39047248dfb03de 0xfcc05540438f1e) (w 0x7be29a8b80837f 0x10c5c041fb8f5a 0x41c06b81be8517 0xb762a08b80837f))) (q (q (w 0x2542170c4f709a9 0x3540548de104ba 0x2542083c1070212 0x4e436442e385e2) (w 0xb8e17982e28627 0xb8c5a243158676 0x51218cc6c900c2 0x41e3648319020e)) (q (w 0x51c18cc7c10251 0xf6e06a8144865b 0xc5404e825d12a2 0x1846ec8de0862b) (w 0x1b241898107062a 0x5bc0b286ad0d1e 0x1d3c0ae86e702d6 0x27dc4a841079c92))))))) (q (q (q (q (q (q (w 0x311c4a8431381aa 0xc4c171811f006a 0x1f04059431385c6 0x379c18943158242) (w 0xf766b789508627 0x59434783130d91 0x39243a7815d02de 0x1b9a083c6e7020e)) (q (w 0x41e08386ad02d6 0x53a189c6291701 0x41c3c74485814a 0x122631487b2820f) (w 0x35b226ac52f1701 0x24630450f80fa 0x51c08a80b28a33 0xba44a8411580c6))) (q (q (w 0x1746638892e8a43 0x301409c84590829 0x174e0758e2e88b3 0x3192249c49308ed) (w 0xf7c3c7460f80f2 0xe6c00a86588c7b 0xedc2ac855706e6 0x1e420b863d1c7e)) (q (w 0x1834304823b020e 0x1e5c3b087070bfa 0x109421385f4802b 0xe6e4538b8086e7) (w 0xede65185350f91 0x1f8220bc62b0f65 0xf8c3a6442781c2 0x152c2a3874907c7)))) (q (q (q (w 0x184c3028ba28aaf 0xad430f463d8596 0x10d41a7802b0c7f 0x1bcc3a18811007e) (w 0x2424095813b1562 0x7dc12a867f02ce 0x18f42a3822f045a 0x200c30981a90ea2)) (q (w 0x1a7c07088ab0e92 0x212201fc6d510da 0x328c01f867b13fe 0x1a7c07087491156) (w 0x1d4201fc6d510da 0x1a7c01f863d88b6 0x173451e403f90da 0x236c042819a8cb3))) (q (q (w 0x1ed613d89b48ceb 0x10d23e4cbbb0869 0x1fe45c847eb88b6 0x9ec3da82be9003) (w 0x6dc46d831b0de6 0x1c52446c8031156 0x1c5617f819b010e 0x185c30682bf04f6)) (q (w 0x7dc0f68803036e 0x1d1a497c8ab0a9a 0x172c3a889b58072 0x1814013805b0582) (w 0x27de40188ab036e 0xdb449784bd0e91 0x6dc579874f13ee 0x24be45581f71006))))) (q (q (q (q (w 0x1c524fbc5cb09e9 0x183416082c70186 0x15340fb81ed0c2e 0x6dc579874f097a) (w 0x263238ac8031156 0x185c3068087094a 0x2f7437944a59156 0x7dc0f682bb094a)) (q (w 0xaa252c8031156 0x66c0438caf03c6 0x1c5425282bf04f6 0x24bc4fb8749097a) (w 0x13143a5874f0a9a 0x7dc40181b715e6 0xbfc55c44a59156 0x116c456471584f6))) (q (q (w 0x200c30980f10d3e 0x2c0a497c0dd0e8a 0x24bc3794a2f8276 0x1c5415f8751145e) (w 0x7dc25287431002 0x200c45581b715e6 0x1a7c31e88ac894b 0x20043a2861301e2)) (q (w 0x22ac401888d0e86 0x1c42ab463d81ba 0x89c12688ad8cfe 0x1bcc09e8d07045e) (w 0x2bcc36a87b50c7a 0x22343a18745036e 0x18f64558803094a 0xdb43a48c150ea1)))) (q (q (q (w 0x1d343a188010c7a 0x1d2c2528b3d111a 0x22ac0db8af30e9e 0x4f45d244a59006) (w 0x1bcc455863d9006 0x173416380f9039e 0x200c25288ab036e 0x18f6001863c894b)) (q (w 0x1294401813d1545 0x71435b8a749003 0x3e4379488d95e6 0xf8c33f41cf839e) (w 0x8a4036807f0492 0x66c3a28b8b045e 0x173413a827b18b6 0x129416388f7057e))) (q (q (w 0x22ac1b687491002 0x4ec5d243e39006 0x20041f181c30de6 0x22b21f1c8031156) (w 0x1c5440a8227048e 0x7c3a286d518b6 0xecc51786f30386 0x1d4238ac8ab1006)) (q (w 0xb042e58bbb0fd6 0x70c078869f0e2a 0x73c3a28a2f0de6 0x20041f180dd111a) (w 0x200c45586130766 0xe3c4c841cf894a 0x9c0f6898d13ee 0x18340e188db010e)))))) (w 0x73c42487430c2e 0x13143a5874f1946 0x25c44558803111a 0x7c7)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7453178230496528367648),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1040449725516693654),(10,4908870523719115134341187702743071),(28,8486326506314072531041),(30,16912924735),(31,569510453336659411535825207359),(33,16241320050),(45,98416425255046),(46,6383294111765882896523),(51,584369360253532965990552436874),(52,12953510016),(57,3800385093794521276433),(58,122406174417886809864421391),(59,117659959230487),(70,113261375783055),(71,117659959230615),(72,11677450286),(80,16174817343),(90,4612235521360111607837),(92,34456821063449881121734662),(93,534854176828936409132123234440),(94,134700644655253),(100,1108019114163789971),(102,132505043869835),(104,64383048328715367900954771),(108,126457662529583),(113,529893348547276880536626716710),(116,8295720949409932432608761187901454),(127,1040450275608510671),(128,1085485721589465289),(131,16241279009),(138,36558171682014199202284711022618157201),(142,516126),(151,569517707961641409315949715604),(161,121508115734677),(166,11946811531),(168,1071970524324905102),(169,144132232251097102),(170,279240771163602966),(171,279240771163602958),(172,279240771163570190),(173,279240221072211982),(185,105563586494497),(186,85772108308513),(187,85771571175457),(201,8781690624410935222407),(202,876498424405501562999670620210),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(214,16443400371),(216,1040449725315334286),(218,69517957525812582478708766),(223,4888456902748607697545472590856332),(229,819750800968704134),(230,1035927981531660455),(231,864792288827015231),(232,1035927981128999046),(233,1035927981531652230),(247,4722915986902954262575),(248,15435948062),(252,95669055742090),(253,599235519286216917704679866415),(254,1035941169831927838),(260,130302598029450),(281,299617459219596615550576746528),(282,100065289355297),(283,71939572733228475556675718),(306,8855301948225745174700),(310,8486470661088258187398),(311,133605831139506),(312,105560230273079),(313,1378164161628233746),(321,1089971177462849682),(322,86322065752160),(324,4538425991329451671570),(325,8928800659505587011646),(326,174245177351918909838624457204208132227138),(335,133602408112262),(336,294663884419202946561789394975),(354,139104060334235),(360,132505379938511),(364,106115221397657),(366,4722915986900672561199),(367,8194393095520625958989047787683869),(368,8596646656944328073263),(369,8929093428119875035250),(374,96217402073222),(379,869295341987176495),(381,101717040799896),(390,38688024583651682611888157),(391,123617277192009961460531234),(393,4501550554418812665918),(394,4482848325663525781442146834940040),(395,1085463728873414798),(396,66800863101481375130353800),(397,932341341543014539),(400,8855473083909187567713),(406,4239479217460481894408915371786376),(418,1949815),(425,133605831139509),(438,1040432681274695830),(441,16980320469),(445,7416487435122425118868),(457,954876934080757899),(461,73148498165486801895964734),(471,66800826302568819349110920),(472,1080969473349263407),(474,508960089509019718),(475,508932599234945041),(476,495439944778039310),(477,495439394686681102),(479,8781438389294415822982),(480,65289669010057027776749704),(481,69823804979453883109982342),(483,596739995343826685928989139083),(484,9076766475296865173639),(493,6678442016945235763340),(494,40212879281571180919325734689263722610),(497,7084378469658293436479),(501,7711671320714378879023),(505,132505379938449),(509,131955422773392),(510,4464621031976145002543),(523,133049564938337),(531,3210026220395507687438),(534,134702188167317),(536,531473140380483654),(537,531473140380483606),(538,531473140380385302),(539,531472590289027094),(545,8781438400290404548747),(548,6530642832140206948366),(549,9076770979996205981897),(556,1089992070465749149),(558,9335133466924642787480),(559,134156727894231),(564,14564376728),(565,16980533405),(572,609132998181531721281622425743),(578,66498631615052520713519249),(580,133049564938353),(581,123314123386407213708361757),(583,307039356319737415769300418588),(585,66498668206754957038444558),(592,72540271980260367356133393),(593,508960090113040416),(594,864792294866812991),(595,463918595744325646),(596,517972787932512298),(597,2914864812663677116438),(598,1040445877024571527),(599,576514084792107088),(600,436899747296051232),(601,576514084792107040),(602,576514084792041504),(603,576514084523606048),(604,135797740027990),(605,1139543762739298476),(607,64683139596477515096645646),(608,1884387),(609,16577749175),(610,1982691),(611,15906513073),(612,133603012305031),(613,3579060199205053390874),(615,74357719596934552620490887),(616,8053596193),(617,1040455773166624934),(618,4722915986902954631230),(621,72846562344937014410477767),(623,128106460790951),(626,74357461324497075064594582),(627,15436726383),(630,8781690634856765464745),(633,1103514961828012178),(637,36876480744838482845556778),(638,13282196222757367775272),(643,12953452601),(645,11409793163),(646,6309335972843526832202),(647,62871780292669494613074056),(650,4612235521361185693788),(652,1071953480082743435),(653,963866537726500998),(656,73146838206245638688153714),(658,9298240007363049431182),(659,648580474654162974),(661,1135039612752363721),(681,6789226075724599992455),(682,12147966099),(683,591793373674505556003095977998),(687,11946803372),(689,4464575972337149952047),(697,1094492919233200275),(698,292189214594698442590441103382),(700,37783433413511580656353330),(701,9076838533990616080519),(702,4340911079167390603044076376162336),(718,13724936101522781667380),(723,131957301854380),(744,73148498102431458639224911),(745,26297051454946046162239519),(746,53802881065457397176590350),(754,1076490618572988554),(755,8486322008206566809616),(756,869291496448434329),(757,544997684231815238),(758,133605160050823),(769,8966158070098450612428),(773,4169256924873861890073),(775,4058639521273291857951),(776,9335142502161444135058),(778,132504104665261),(780,133605092581515),(781,38690090632493787752112145),(787,1022413884181561479),(793,436884901741330463),(794,135797337145398),(795,1654931),(796,126456723005504),(797,8892402621749917253808),(798,105564861456447),(799,130854300344471),(800,8596759265629327753272),(801,62871706699349633019265160),(802,14942313105852063088706),(803,16309403831),(804,8892402616801443791046),(806,9113732017739451981959),(807,1107986675684991111),(808,80273610948675),(809,80273610948638),(810,1035908187906162790),(811,1089951383434608754),(812,118209782268051),(813,16040878279),(814,9076870067985174356103),(815,1040449725516931207),(816,1080944184179867760),(818,74357719596934552620556423),(820,810742502202245148),(822,80273610948728),(823,869295894830604426),(824,80273610948714),(826,62568515887658852229988495),(828,391843406298734618),(829,8781483443984602022030),(833,1080977169931051089),(842,4722875425365692899360),(844,684627416971264024),(845,131955757547609),(858,3579024168757156331537),(859,116009685147786),(864,12886179873),(865,126454307086364),(870,1134992876326101017),(871,396364600662482975),(872,37783433413509929845137437),(886,72846562326917117336223944),(888,819735405792378934),(889,864771402066083904),(890,4464621029226963206169),(892,963869287847886934),(893,4169459592354651783182),(894,6604465837232600956950),(895,436896997308817433),(897,74357461274957478961954950),(898,76171219038348335122047176),(900,98968060395688),(901,133055269912715),(902,9298028294199628144764),(909,139104463011997),(910,869290946692645017),(911,139104597442737),(912,105563586043937),(915,1080990368768385136),(949,1035941176207663182),(963,1108019665061068978),(986,100616723685523),(988,16308953258),(989,783705507583754289),(990,1085494517279621265),(991,131956832059503),(992,14832836817),(993,1071970524325290126),(994,6825840304956765904921),(995,131956831797359),(996,4665484109443462131616371966476310),(997,4722659247634904252433),(998,35667370426252419142180911),(999,126451421356128),(1000,131951596798041),(1001,38689795484596856347164689),(1002,119311240405144),(1003,119311441690777),(1004,4464634545523806371905),(1005,105565331505215),(1006,38690090632502035163119641),(1007,436897547735801887),(1008,292751570045681678),(1009,1080943081916342302),(1010,4722915986902954598462),(1011,55616380669045303061651592),(1012,1085498366912733360),(1013,4464643538427194843158),(1014,1080990919330291919),(1015,1035927976296177703),(1016,119311240405195),(1017,8781627576767011668110),(1018,116562259992721),(1019,33249260347934903160397866),(1020,15503646895),(1021,1040449725315375251),(1022,4464621008333423632416),(1023,38690090871222505516490808),(1024,864792292853547071),(1025,12886392895),(1026,9076766470348458893447),(1027,15436791927),(1028,16108011631),(1029,16980533461),(1030,14362787959),(1031,15436529783),(1032,1085481323139809415),(1033,79169199546399),(1035,133602676392070),(1036,9298253512116161364118),(1037,34156212980577554080808998),(1038,1108003719860527254),(1039,98967590600810),(1040,133605428486346),(1041,1139544310079357082),(1042,927820696128970767),(1043,2287643980713756401678),(1044,113811266068619),(1045,139104596893867),(1046,16980287642),(1047,11745468563),(1048,15973671095),(1049,9298244511517264707756),(1050,15973802199),(1051,963850593868234838),(1052,1085473625417785504),(1053,33249260347934903093248014),(1054,1134987379708313724),(1055,80273610948704),(1056,1040449725382910154),(1057,1139531664957218976),(1058,139102114128026),(1059,133605160050886),(1060,1076465869292830766),(1061,4340945719726054881138126971125774),(1062,38690090871222504912248857),(1063,98967590625448),(1064,113261912449102),(1065,963870386218524806),(1066,117659958960158),(1067,106114617548960),(1068,963875885588070457),(1069,9076838516396282732694),(1070,16980353224),(1071,117659958714422),(1072,105565330866233),(1073,4464621008332886638617),(1074,106115288629401),(1075,14362271774),(1076,7986405406),(1077,12214788126),(1078,12416393279),(1079,1080949131982192752),(1080,4464503913093844484121),(1081,1392779),(1082,76171219038323593962684585),(1083,106115221569709),(1084,11946647691),(1085,770195809622556718),(1086,131951798304880),(1087,12215238719),(1088,105565331054656),(1089,12214788192),(1090,1089988770453708864),(1091,16510476463),(1092,132504104665263),(1093,139102986584269),(1094,8965946382771337486474),(1095,2064513),(1096,1056798),(1097,1966209),(1098,1572993),(1099,9076883578782177681577),(1100,12214870070),(1101,132504104575136),(1102,12282405038),(1103,120960373612683),(1104,16107036702),(1105,1044962120432017583),(1106,1040432130981970062),(1107,133056342933615),(1108,927847083804196911),(1109,12886327359),(1111,1035947225669755014),(1112,36876591452328371157786674),(1113,6457085591110458400903),(1114,64683139808133501899980816),(1115,116560246309013),(1116,9076770979995400331402),(1117,7563885732483294199948),(1118,15436095590),(1119,1071953480082661515),(1120,544999333096251417),(1121,4058499894839288782862),(1122,8892402629997126615208),(1123,16107036775),(1124,133056343752823),(1125,12282405034),(1126,9335020891779043483802),(1127,1085498366644265136),(1128,16107552879),(1129,105563317608481),(1130,8255332448),(1131,11677851744),(1132,131955691233424),(1133,932341341542989959),(1134,113259361722383),(1135,376370346302662927150102134806),(1136,15503909039),(1137,10335445067),(1138,4722911482202070384665),(1139,6494024117452704669832),(1140,7084207325725359611937),(1141,7933036814230610911367),(1142,76171219038348332974309544),(1143,1107986124989735047),(1144,972895731307823254),(1145,105565532897453),(1146,38690090632502035633012768),(1147,1076461478293586070),(1148,7933045819780329840790),(1149,7933032281490637086863),(1150,1112510618559701134),(1151,117655731068958),(1152,8781587041617827709063),(1153,1071970524056371281),(1154,135797337276502),(1155,1108019113493192854),(1156,12416622746),(1157,118211661627592),(1158,7896039728446677811286),(1159,6309281903255692296206),(1160,36574359754197344006119446),(1161,1135019269840666778),(1162,6604465837232668205078),(1163,4888650045273050192476414616731680),(1164,105563317280823),(1165,6715191339320734908446),(1166,9076770979996004442247),(1167,35667111987164711735410735),(1168,396364601467789343),(1169,1139543212312354989),(1170,247715023881977881),(1171,38689795687284129957158959),(1172,64987289904618694272794760),(1173,12886081569),(1174,864757652734271518),(1176,14765605021),(1177,111064097464459),(1178,139102315430088),(1179,69520835551190734189494319),(1180,1103514963975757970),(1181,1071971074416402571),(1182,134706416525492),(1183,1085464278964977830),(1184,33249260347934903160397838),(1185,1392787),(1186,4353683833214512390169),(1187,7933045819780329840787),(1188,10335936651),(1189,9335142488966767665290),(1190,139102986346675),(1191,9076883581533171556518),(1192,1089970077414260850),(1193,16980344949),(1194,14765670547),(1195,6604465837232668205094),(1196,391843406298734606),(1197,4353895502396998934550),(1198,14765629579),(1199,9335165011363018154126),(1200,932341341543014542),(1201,8596759265629327523896),(1202,8744553898448700424272),(1203,13825335343),(1204,113262583201825),(1205,869293696008708231),(1206,9039481123398356893752),(1207,76472675234545008179478584),(1209,1728659),(1210,133605092835482),(1211,563012083009585200),(1212,1040449725315760270),(1213,38690090871222506590363704),(1214,1108003719927357575),(1215,121510599164104),(1216,9076793497994342834326),(1217,936862535503896711),(1218,14564376781),(1219,133602072543379),(1220,134704738697353),(1221,9076766473647597731975),(1222,932356186829086862),(1223,37783433413511580656353362),(1225,105565532823704),(1226,14094540954),(1227,7121253958802984001682),(1228,12214599743),(1229,936862535705477262),(1230,544997684567400496),(1231,7674777890846848172167),(1232,1499283),(1233,8966153548354129412230),(1234,72846599211377172497481862),(1235,9039481123398356762680),(1236,4990074464832576766290177739653176),(1237,16040878255),(1238,9298244508214971719852),(1239,869294795721539736),(1240,128107333427404),(1241,133602945056918),(1242,69520319001797889692213312),(1243,34156212967058508257304590),(1244,4340792216068984735397028978540558),(1245,133602945089690),(1246,133605092442262),(1247,133605160050838),(1248,1108019114164330709),(1249,98967590600734),(1250,6457018031068129869854),(1251,1108003719927636118),(1252,6715398548333900587023),(1253,3210012709596625584153),(1254,133605831098551),(1255,139102315061402),(1256,4612235522460495913022),(1257,9076870067984033980582),(1258,120960373604556),(1259,62871559003796005113151628),(1260,4464404833902378024992),(1261,6752197464743073595478),(1262,16443154602),(1263,2914864804417272758289),(1264,100615649837190),(1265,8486430115490425069607),(1266,1040449725517127830),(1267,1071971074416271499),(1268,4722915988552020713534),(1269,819754099772031039),(1270,8781686124661746294989),(1271,4058720588815631900689),(1272,2914864804417272725521),(1273,11611095179),(1274,54408192786748712834834463),(1275,8781690634857772146854),(1276,15435948079),(1277,132504104657065),(1278,71939572733228472402534534),(1279,3800425643785434161174),(1280,4722929486155286315037),(1281,5718882510104550432793),(1282,508960090112655377),(1283,55616491349509745386070151),(1284,1071953480082866331),(1285,12282314899),(1286,16309346511),(1287,119309226336310),(1288,1134992872366907422),(1289,9335160520410459185330),(1290,1108004270019068039),(1291,8928778133259636375584),(1292,1071971074416656519),(1293,6825871834553210798184),(1294,9113777054284877471904),(1295,100067437764751),(1296,74357424381469331744735432),(1297,4058499894839288782865),(1298,1090001416717254861),(1299,8781460923787441963176),(1300,15906521293),(1301,968374535332282392),(1302,71937838581641965567402122),(1303,113259832303754),(1304,115462546604170),(1305,1040450275608019079),(1307,609139043659274607857079992462),(1308,113812809629815),(1309,11745312907),(1311,9298267032263778312402),(1312,544999334170386520),(1313,968375087236792473),(1314,995414823251222560),(1315,6309281903255759478798),(1316,14094516363),(1317,1135040711928242311),(1318,609139345669368582630328877224),(1319,139104530301141),(1320,563003285641371677),(1321,128106058088617),(1322,16309403879),(1323,508960090381475872),(1324,8781587041621317828747),(1325,4722659247085215547417),(1326,1135039612752101545),(1327,4353683833214512390166),(1328,35667112144808293027143702),(1329,5792971277609987088524),(1330,4722803380417381130272),(1331,3578947591070816616470),(1332,133053792870464),(1333,76473450493251992684200136),(1334,9298267032263778009266),(1335,4464503914743112024095),(1336,100065759207481),(1337,16510755047),(1339,497712046973484638866670493838),(1341,16510673103),(1342,8781519472781755277483),(1343,95669055742095),(1344,6715191370660172267582),(1345,16309428455),(1346,9335142493367498858642),(1347,8781600552419864043662),(1348,3210026236888182112281),(1349,3210012722241076453390),(1350,74357719524866509396623495),(1351,139104395952333),(1352,133056343490679),(1353,16308953242),(1354,135806129438899),(1355,12215124031),(1356,16510755023),(1357,64684246648806721492082702),(1358,133055269994707),(1359,4464643538428000198681),(1360,130853696299178),(1362,8781442908838840983698),(1363,15973802167),(1364,16175128759),(1365,2287643980163866378265),(1366,133605830877331),(1368,26297051306314062910111761),(1369,1035933474257379361),(1370,569517102945257196904988704902),(1371,98967590600800),(1372,8929188015255713890442),(1373,10201727009),(1374,3210012709596625575950),(1375,1392797),(1376,8117513196186397573151),(1377,698105774689484831),(1378,8892402596457726746766),(1379,1108003719927160967),(1380,436899747295928349),(1381,139103053611165),(1382,1085494518957662409),(1383,139104395952301),(1384,819750800968704143),(1385,132504104468625),(1386,8929215041255417430220),(1387,810742502202146832),(1388,1085498367919333552),(1389,74054676273597726984421512),(1390,1139544311555875029),(1391,130853696299181),(1392,9335160520411197120690),(1393,133055269953675),(1394,130305953980587),(1395,9076870067985174831270),(1396,98967590600871),(1397,139102986543307),(1398,1139544311153189018),(1399,71937580309197339373944862),(1400,1458333),(1402,74660061741312600339505294),(1403,13624361099),(1404,14832697501),(1405,4464404830053214715921),(1406,16376553619),(1407,9076770979995601789063),(1408,609138438975003871658447847592),(1410,1040450275608289415),(1411,8116959251233207746591),(1412,819754099772031030),(1413,9799024774),(1414,133053122248874),(1415,1035908187906162799),(1416,65288746528717261354746001),(1417,1085481323207377038),(1418,76473450493251992348631240),(1419,477896845173195353846318374943),(1420,5571353593511147724826),(1421,9076793497994342793366),(1422,53199119357155448965939336),(1423,139104597450925),(1424,463901001410535438),(1425,819738705199775883),(1426,1108019114164297941),(1427,1044962122311327951),(1428,1089992070465708237),(1429,8781690607368437637255),(1430,106115221397649),(1431,576523981403512894),(1432,33249260316405857410867214),(1433,475424591429361582716973351048),(1434,8781582535272575656075),(1435,9003105600341550743730),(1436,60453412252694212653424774),(1437,111064097464474),(1438,1085468127255675049),(1439,1139540462862491827),(1440,1076481271315136687),(1441,131953610055734),(1443,1094493471136735379),(1444,69520872399639044158505094),(1445,8781546491630270398599),(1446,14765605011),(1447,4722803380417313636369),(1448,16308936874),(1449,100059920646177),(1450,869287647553724561),(1451,819708462119526429),(1452,106115020095641),(1453,106114483224721),(1454,819708462119526425),(1455,16308715667),(1456,990879889489035411),(1457,8781582520977380917393),(1458,9113623914304152846481),(1459,139102986313901),(1460,596759038619039029267589882026),(1461,7637771781922016583734),(1462,74357904041833097692495926),(1463,9076892583231780987058),(1464,869296444452053046),(1465,9335092949373081411738),(1466,135806129430708),(1467,9335119975369093529773),(1468,85771571437601),(1469,139104463192244),(1470,1035927977906790439),(1471,11946770579),(1472,576527830432464958),(1473,139102315413658),(1474,544999333566079032),(1475,1089988769850015878),(1476,4722803382616336891921),(1478,139104328556725),(1479,1085481323140030609),(1481,1071958427885191337),(1482,1139543758712709291),(1483,65289410570967669760229511),(1484,1139544862183743626),(1485,1139542111659843722),(1486,139102382350491),(1487,12416622762),(1488,833262149740863630),(1490,100617059254406),(1491,16510673071),(1492,135251675668647),(1493,74356907868128917591359634),(1494,16309403863),(1495,609139950058419345058776113286),(1496,927839939864977546),(1497,968374537145409671),(1498,14094033035),(1499,1089972826864304274),(1500,100067235856447),(1502,16175194339),(1503,1080963977804906559),(1504,963870387493060671),(1505,7600878270131204579382),(1506,8486321992267675230262),(1507,435806883542358030672054009992),(1508,139104597442732),(1509,292759816382890001),(1510,16913416315),(1511,7121240445803534901391),(1512,1139544862318469297),(1513,131953610063935),(1514,9076901599229142007958),(1515,16577880291),(1516,1099011914976608434),(1517,508942495779250208),(1518,1458323),(1519,1139542660073562272),(1520,9003105606939358675099),(1521,74357719596934550540116103),(1522,8781442908838773792903),(1523,71937727887666722817318942),(1524,788223404620783751),(1525,1071953480082710663),(1526,1085466478122491934),(1527,16980476104),(1528,4722875446807511826479),(1529,65289410570967669760229521),(1530,1135040161366630486),(1531,1139532212565377168),(1532,833265448544207019),(1533,101716973699244),(1534,133606300901577),(1535,16510754991),(1536,4464643554371925901368),(1537,4888645085049231722062983470153784),(1538,14765670557),(1539,120960373604491),(1540,8892294512816187121750),(1541,609139043400997667880750751910),(1542,131957033377960),(1543,53332287348766),(1544,1085495067505451184),(1545,544971292731113504),(1547,819738701038542902),(1548,131957033410728),(1549,117657945710681),(1550,10201276503),(1551,4722884457307113709630),(1552,14362542169),(1553,1108019114432676018),(1554,106115221545133),(1555,1071953480082833547),(1556,139104463233197),(1557,1071984816164249742),(1558,133605092892873),(1559,96217603432582),(1560,963875885588070463),(1561,16309346479),(1562,14094123101),(1563,9664208929),(1564,8855364996965891448886),(1565,918845935957803149),(1566,4169432588351288246319),(1567,7121262966551994310710),(1568,65288783476248604570755208),(1569,927841582420713487),(1570,139104395788469),(1571,106115020071065),(1572,106114214731921),(1573,544988887132012576),(1574,131957301805227),(1575,4888650045273050160951217225138208),(1576,869294795453210776),(1577,138548935098401),(1578,133051108515864),(1579,55919571458237330120466571),(1580,133056343007334),(1581,100617327837352),(1582,9298194954321929101383),(1583,1071977671553573003),(1585,609139043659274607855133606022),(1586,4058639521273291726862),(1587,1139545961964257461),(1588,963853893275631759),(1589,1107991066684424238),(1590,927820695659610193),(1591,932341339932188702),(1592,1089997561312190569),(1593,589313866818858806467603021958),(1594,8781519472781755277454),(1595,14765711507),(1596,98967590600824),(1597,1085473625149415595),(1598,1071970521103581323),(1599,9298249001915302977622),(1600,132504104657071),(1601,138553901154415),(1602,918831641232777354),(1603,1237139),(1604,76472675234545008179347512),(1605,9298249016208954138736),(1606,132504104591520),(1607,995384038738034832),(1608,869295894897713319),(1609,55011733179160525745291296),(1610,69520872399639042279432326),(1611,299617156619161784526542594073),(1612,968367938397724810),(1613,4464548950739385712671),(1614,9076838534540707881110),(1615,4722911475606074622008),(1616,532543),(1617,516143),(1618,106114617442449),(1619,534854175943384603354314457224),(1620,1076485117055426698),(1621,14832722090),(1622,355810211233259542),(1623,8781442908838773768327),(1624,117656402239574),(1625,963849490866233359),(1626,963856642323038294),(1627,12214788202),(1628,864791194214334521),(1629,16309256339),(1630,1040445877024596103),(1631,8781582520977380950155),(1632,8892402616801443790983),(1633,131955220668495),(1634,1108004270018519175),(1635,8892294512816187367510),(1636,117660629778465),(1637,126458199400534),(1638,64684652625860011387723862),(1639,7896075754493575372886),(1640,4169459582458443063313),(1641,4612235522460697346110),(1642,1085473625216540847),(1643,58337496888945382551404692),(1644,8892402627796895654064),(1645,4169256928722756698144),(1646,4464643554372999766072),(1647,117655193960495),(1648,9297807599670978142223),(1649,1085495067438227601),(1650,62871263855890825760325768),(1651,589324142725232520416308838486),(1652,139104060121269),(1653,1139543212849725616),(1654,16242098295),(1655,105560230076447),(1656,12885770273),(1657,76473598089713781719760982),(1658,38690090848697359412887599),(1659,65288746582760457151651976),(1660,3800466176182080118798),(1661,133054732320879),(1662,819740898450939932),(1663,16241320023),(1664,3210089283434741751825),(1665,806210858115325990),(1666,76171219038349432485961899),(1667,8929187986667874672779),(1668,3209981192645638348817),(1669,11745337483),(1670,819721108717830170),(1671,130304208887976),(1672,16979968157),(1673,4722884455656503885871),(1674,8781582520977380917383),(1675,64877025058838),(1676,133602408202394),(1677,391843957598208031),(1678,806192165813674015),(1679,3210089283435748392991),(1680,4169401060405050613791),(1681,6604465833934066016281),(1682,12081004712),(1683,644062579161038879),(1684,16107815023),(1685,16912441440),(1686,1135007169910759478),(1687,126456051982423),(1688,1071952930192629902),(1689,954873082702602381),(1690,72542264228618128427761696),(1691,55011437887152251937751071),(1692,4169428061659701846030),(1693,963869287847886967),(1694,1085466478256726161),(1695,1080990366620901488),(1696,8929043885775664824492),(1697,133054732394574),(1698,55009666959184381127950367),(1699,1080995317645164591),(1700,131955220668463),(1701,941305654340493343),(1702,97318457401482),(1703,8855504605810728960144),(1704,131956831346800),(1705,9076626847211648532614),(1706,16241352824),(1707,105564793995327),(1708,4722915982504236662839),(1709,65289410679062857111486612),(1710,9076766470348660220039),(1711,8117346603139205382289),(1712,1085494517279613073),(1713,3570100274883991978216511746088991),(1714,134702188298408),(1715,9076793497993939738774),(1716,65289927079803932852248712),(1717,133054732361806),(1718,62870046285209169762017416),(1720,69517699032671230961770526),(1721,16241352734),(1722,702640713217089569),(1723,6752197464743073595422),(1724,1022417731935420554),(1725,138554572234864),(1726,16308936858),(1727,65591937173778705698422924),(1728,927841584031473721),(1729,126458199982199),(1730,10470162465),(1731,1080962878159519856),(1732,8892402629995918885040),(1733,126456051982432),(1734,13825482830),(1735,98967590600833),(1736,98967926169768),(1737,133053121749022),(1738,126456051982451),(1739,135802102669482),(1740,133055269265494),(1741,16107184158),(1742,702614320642777113),(1743,106114684649625),(1744,138548666654744),(1745,139104597442741),(1746,98967724851368),(1747,16912441374),(1748,1080963428250927248),(1749,100616858058920),(1750,79173226815504),(1751,9335137996364538454189),(1752,1139544312495120556),(1753,432393396674625562),(1754,783720353943920781),(1755,83569393803297),(1756,131953610121328),(1757,1035927980054863896),(1758,138548129783824),(1759,702645111263338527),(1760,117656133787734),(1761,869290946088599585),(1762,106114617376801),(1763,8892402596457928048775),(1764,9076838540038265757831),(1765,117655663566870),(1766,698092029250625550),(1767,9076766474747310702742),(1768,96218744242310),(1769,8855473083357954695207),(1770,869295894964707473),(1771,65288783476259049662759048),(1773,2914864812663677116442),(1775,869295894763405457),(1777,26296424184570101287297041),(1778,8854869536682631618592),(1779,106114483200145),(1780,9335151511560460353688),(1781,1094475325906215047),(1782,5718927546100824137750),(1783,119310770569368),(1784,16040878247),(1785,1085498365033439385),(1786,15503843511),(1787,16308953227),(1788,8523373161384681005198),(1789,16242229367),(1790,131949382230128),(1792,9298249016208350101566),(1793,16241836151),(1794,13825409135),(1795,64986515114354248252702858),(1796,4722915986902551945278),(1797,4353895519991332724758),(1798,680077630741143566),(1799,133057014063216),(1800,1080990362393010288),(1801,1090003066655006832),(1802,76473634987706081072480406),(1803,8560262142083443318919),(1804,7896134305131719491634),(1805,8486466144289054720050),(1806,6715299437806151417880),(1807,914291202865094670),(1808,8117513208832459399182),(1809,1035927981128999055),(1810,4353895520541424082966),(1811,2287607951916737413137),(1812,2398324445156013711374),(1813,6161707942969434431502),(1814,995365892903272480),(1815,2914878323462559227926),(1817,698092029250625558),(1818,644048833722179606),(1819,644050482989621270),(1821,73148535419309650628165746),(1822,475422173577717847109814812808),(1823,4058644027621698297887),(1825,941322697374924832),(1829,941322697374892064),(1830,117657945956491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc15e8ca318d5 0x22ac1f181f7010a 0x73c42487431006 0x9ec0cb42bd9946) (w 0xf8e16382c30386 0x9ec0cd82b911b5 0x70c09d81968e2b 0x1d0c38a82bf0616)) (q (w 0xaf440083e3039e 0x26d20e7c8031156 0x7cc62d82bf0386 0xaf41b68751039e) (w 0x200c4558605094a 0x181400289b4839f 0xaf640187510b96 0xaf437980870f91))) (q (q (w 0x1d44070803f08b6 0x172c2e682b30e8a 0x200c45586d50c26 0xace0e7886d0d3e) (w 0x65c5bf8ba91155 0x22ac15982c90386 0x155c30f42b39006 0x1fc3a1867f1156)) (q (w 0x22ac01f806d010e 0x66c0e782ab055e 0xabc5d3880304f6 0x22ac40181cf0566) (w 0x13e45ff874c857b 0x22ac30986050bb6 0xf8e3a881cf0596 0x2e6422dc59b0ea5)))) (q (q (q (w 0xbf427c8ba1170a 0x1d14165875117aa 0x19ec2a3874d057a 0xabc1558ba70e92) (w 0x22ac0e7886d04ea 0x200c159827d0e9e 0x331422a83e28557 0x1d2415e87450556)) (q (w 0x9ec157819b174e 0x73c40188ab0566 0x18fc155c8ab0c7a 0xfa157c803039e) (w 0xac4436842f18d2 0x152c0e788030556 0x1bca01fc8ab055e 0xac432c80f9029a))) (q (q (w 0x73c40182ab055a 0x28bc01f42b39156 0x153415987451c9a 0x73c43682ab055e) (w 0x5740aa403f9156 0x2c0038c72839f 0xabe5cf8b0c8557 0x2042159c4bd0f1d)) (q (w 0x15438542bd9c2e 0x130c59b43e383f2 0x32e2252c5950b26 0x36c09044c394e2) (w 0x18f61cf89d48aaf 0x1d1a31fc51d13a9 0x55a38ac8d302d2 0x27e45c047c980de))))) (q (q (q (q (w 0x200e44a8b809003 0x2e0240ac8010121 0x328401f48ab8bc2 0x235646a878e915b) (w 0x242497c5370f15 0xc7c5c047db8fb6 0x151c1248ade92e3 0x26d60b48a5a9323)) (q (w 0x2e0251acd810e85 0x15aa51ec895115a 0x2e022b5c3f10a8a 0x20345c04a718b5a) (w 0x1b6c659815694eb 0x1fc01680b094f3 0x20dc65a85549547 0x1afc09c8908955f))) (q (q (w 0xbc435186db02be 0xce20afc15d066e 0x2d6c0af86f904ba 0x1b6a0afccc902ba) (w 0x57c342877702de 0x2bce17982d882bf 0x2c0e3bf8c090165 0x2cde0af806d02ad)) (q (w 0x35fa5a2c7fd0efd 0x3834090409f813e 0x1b436d8a9702be 0x2d161f98b4496ff) (w 0x78405987170f06 0x684093805900f6 0x1d14397815f0206 0x2dfc06780d715e6)))) (q (q (q (w 0x34ca5c2c185006a 0x1e0c5a280b3071a 0x1c5c09381e103d2 0x2e1403f801f0046) (w 0x1cbc0af8b7f01ae 0x2bcc3a28035030a 0x2a5c0af857c968b 0x2bcc3a28895030a)) (q (w 0x14042a1856c96ff 0x47c06b8466970b 0xc1a5c5c1e9070e 0x45c04f80b31b6a) (w 0xd40c28b8b03d6 0x7c0108b7f0462 0x2d825c5c13900fe 0x33c0af84b30906))) (q (q (w 0x1ddc0c280450342 0x2e2c22a8af3112a 0x1ddc0c28d63168a 0x11545798745006a) (w 0x2dfa5a2c6db168a 0x2f6a5a2cb450462 0x1c5c3a2815f10b2 0x2e2e5798b7f849a)) (q (w 0x2e2c5c8cd4b0161 0x1d1401a8777030a 0x2e2e5a286db15e6 0x2e2c3bf8c091721) (w 0xd40d48777030a 0x2d1436d8af30e8a 0xf6471681489717 0x57c09481e10162)))))) (q (q (q (q (q (w 0x225401a8777030a 0x11545a2813915e6 0xde40154b919716 0x16403181a1069a) (w 0x4240f081db0152 0x33c06b8035030a 0x7ac03189b09747 0x945bf89b18152)) (q (w 0x1dfc5d181270206 0xd4579818507e6 0x35c5c58455168a 0xe325bfcb91019e) (w 0x49c0d0834d004e 0x7840f2805900c6 0x33c5bf80b10156 0x2e2c22a8b9101ae))) (q (q (w 0x2d1601a8185168a 0x1d9a5bfca451881 0x2e2e3fa877f14ae 0xdc0558b9187e6) (w 0x7d402b83a1069a 0x35c0678483106e 0x57c03081450296 0x15e0c281390eee)) (q (w 0x3540a28059155d 0x2d140c281390df2 0x242437c405780ae 0x61409c814500c2) (w 0x1e0c3158b7f168a 0x5240a280610df2 0x4e45a2877702be 0xe8602b802d030a)))) (q (q (q (w 0x2ac0df84831715 0x35437c80610296 0x1ddc0af83a101ae 0xb40c28139168a) (w 0x120c5c841bf80ae 0x1be4030814b0156 0x6140af80d701aa 0x1e0c3158a448743)) (q (w 0x6fc1d081490242 0x1ddc0af8057005a 0x15e0c28139168a 0x61454b815f1c19) (w 0x6fe02b806d0db6 0xbc422a88950965 0x26c37c8121023e 0x5240a2848300c2))) (q (q (w 0x2d143bb818502be 0x2c0a04dc1bf00ae 0x1d9c25a83d907be 0x6fe0af802d0102) (w 0x22540df8949106d 0x1840a584831bce 0x26c06780d50df2 0x1ddc5a280570272)) (q (w 0x10ac06d4057830a 0xd241c085568137 0xe866198090837f 0x10ae0f982451541) (w 0x334a011c02306d5 0x155e3c2836b8bbe 0x14bc3c1862914e9 0x1e1401e877d0bbe))))) (q (q (q (q (w 0x2abe6198bc0948b 0x2a6e36d815f1535 0x55c0958a47060d 0x62c342823d1607) (w 0x15243b380791536 0x14bc0af86db0c3e 0x170c61987170efa 0x4ac53c4b45955e)) (q (w 0x2d6c42b83070e2e 0x78414b86f91b22 0x2d1419c83370e3e 0x15445228aaf02be) (w 0x57c5ed83a0948b 0x291442c8745155e 0x20346188b808743 0x8ac711822894f3))) (q (q (w 0x74e01081d2955f 0xc125a2c23b1369 0x57c5ed4b7f9c66 0x2e466cc8b809717) (w 0x1d40cf83110d29 0x3940aa419f8c5e 0xb4c166819f025a 0x1a8c02b86bf1716)) (q (w 0x1bdc3bc8745168a 0x1cbc5e0815f0eae 0x1c5c36d8cb30c5e 0x396096892480af) (w 0x2e42096c2730551 0x1d4325812d0ae2 0x1d5c37b82cf01ca 0x62435f81b30a6a)))) (q (q (q (w 0xa9c19b818b0d46 0x15c19b818b00ee 0x203431786db1966 0x1c5c39781b31782) (w 0x8ec59040578eee 0x39638b872f0e8a 0x1ddc0c584bf0db5 0x15c39780e5066e)) (q (w 0x4b629a89b681cb 0x6cc02b80e51371 0x1c5c29a8bc10e5e 0x3965fa8b8080af) (w 0xcd46d48a471619 0x15443428cb3047a 0xe8438b85351782 0x368a0cfc0570ef6))) (q (q (w 0x38cc18282738526 0xcd412e82570df2 0x18bc072855102be 0xcdc0c5877700ee) (w 0x2f0440683a1033e 0x15c3bd87170a6a 0x14d446140e58db6 0x120c52b8776833f)) (q (w 0x32c14142cd82be 0x2f044068b90859f 0x1c5c07288950a6a 0x15e02b877b0742) (w 0x15c1658b8b0e2d 0x21940c58b5a81cb 0xc465ca82ae85a7 0xb4c3428cb3136d))))))) (q (q (q (q (q (q (w 0x1dec0d980e30a6a 0x2f04406872f0742 0x1d1402b82cb0e2e 0xbec1f144bf81ca) (w 0x192e02b84bf055e 0x192c178831110c9 0x3943a28057097e 0x3965e08a7480af)) (q (w 0x1e1431187170a6a 0xbc466644bf80ae 0x1e146e084be8c47 0xa242eb405780ae) (w 0x13e41978241047e 0x1dec0af80b70f06 0x14c45c082a3054e 0x1e041d088590ef6))) (q (q (w 0x30c444a880d0e5e 0x366426a40b78e8a 0x30c42b8823f8efa 0x2de05b880d112a) (w 0x29d2120c1c711b5 0xa263be85e10a5e 0x1b6a151c6290f05 0x135639784bf864a)) (q (w 0x1cbc15184bf0511 0x215c5ef890c8513 0x1c7a25fc3370672 0xc0a325c24519e6) (w 0xb2c43281f312ae 0x192e3c2864b066a 0x1a5612582f30669 0x1e1425f818d0c96)))) (q (q (q (w 0x14bc2a8836b0126 0x38a25fc13f0efa 0x329419a818b0596 0x15c406872f04a2) (w 0x1e0a071c0b709aa 0x192e12583350f8a 0x1a8c32581391a31 0x1a1425f86bf199e)) (q (w 0x1dec406872f01c6 0x135402b87810742 0xdaa05bc0b70512 0x2dc3bb40e38a5e) (w 0xa260ab86da816f 0x1b6c192812b166d 0x286c19a436b8e5e 0x18a427c884f0496))) (q (q (w 0x2f243c185990b42 0xe843bd8551101a 0x155c02b830303e6 0xc943be852f101a) (w 0x89a25fc72f0db6 0xbfc0638279132e 0x2dc0d78057097e 0xa8c11f436b86d6)) (q (w 0x1b6c192836b0547 0x1a8a1b5c80d0e5e 0xcd41658623128a 0x20343978d190496) (w 0xc1c0f9830504d6 0xdae36d805706d6 0x12fe5e482930975 0xdac151455183e6))))) (q (q (q (q (w 0x2d8a151c4d5101a 0xb344b7436b8a9a 0x90c342836b0ece 0x6bc0af832f0462) (w 0x177c3c28745016e 0x1dec27c852f1702 0x2254618823f0742 0x1e0c02b880d0546)) (q (w 0xa2202bc2a310b2 0x1df205bc15f0256 0xf14277405780ae 0x6ec11fc22d1822) (w 0x151c37c8cc70a02 0xa264ee85f28487 0xa8e397815f1825 0x13ea166cce916f5))) (q (q (w 0x1df43c0877b1996 0x2845c043a19b32 0x306c25943c59b32 0xa5c2fa84830eee) (w 0xf1429c87670486 0x7b416685130742 0xe866f983351542 0xa8c3a28c2904a6)) (q (w 0x1df42a3880d02be 0x1dda151c0570efe 0x30a41d043c58c56 0x1df42a3880d02be) (w 0xa8c11880570efe 0x4ec41b43a1878a 0x11cc30f88290c9a 0x90c48482970bea)))) (q (q (q (w 0x15c3bf854711e6 0x1694069829a89ab 0xb4428f824304ee 0x137441b8c110ad2) (w 0x34e4148547038e 0x9dc05bc0b70609 0x1b40438243106e 0x34c49f822d03e6)) (q (w 0x20a4618854709aa 0x8c402b877f14f6 0x34e1d083c50546 0x8b427783790045) (w 0x151c28081bb170a 0x1d9c29c8b808047 0x36643be880d01a6 0x34e1d08c31078a))) (q (q (w 0x30c40698ccb1701 0x366440683c50742 0x15f43a240d38f06 0xa6e2a38aa08487) (w 0x8c41298c130e89 0x15c3bf872f02be 0x1dfc2a38aa10547 0x286c44443a180ae)) (q (w 0x1b401e80b689ab 0x8b426e8a7a816f 0x64c41b8277016e 0x7dc02b877f0a8e) (w 0x297437c85471066 0x2de0f980570efe 0x1d9c29c84d514f1 0xa8c41984f7016e)))))) (q (q (q (q (q (w 0x31fc3be83a103e6 0x151c40687830c42 0x2fd43c280570efe 0x190441940b781a6) (w 0x1e14310854703e6 0x69c41942a384a6 0x94c2a38aaf16d2 0xe8428382a28743)) (q (w 0x15c3bf880d04a6 0x18846658a788547 0x2fd415183a18f0a 0x2de3c180b701a6) (w 0x2dc3c2859b0f05 0x2de262878101a6 0x392069cafb0d09 0x2dc38b8cdf016e))) (q (q (w 0x2fe417c40b79b32 0xcd443282af03d2 0xf52072cc290ada 0x2e02151c4ef143e) (w 0xf143c144d58a76 0x338c3b340b7816e 0x1b6c54d80791966 0x7a41798bc10e2e)) (q (w 0x15c3bf825f066a 0x1ddc6108c4a878b 0xf6426ec78302be 0x7a417985470ada) (w 0x1be41e2825f066a 0x1d9a1e2c0570efe 0x18ac46285451712 0x120c34287771506)))) (q (q (q (w 0x185417d85f70316 0x69c28f889b04b2 0x1dfc3c180b702be 0x11c4252455780ae) (w 0x168418285f50afb 0x2dc2ab83c504f2 0x9e42be8d18878b 0x48426e45578352)) (q (w 0x26c0c888cf07c2 0x1d9c24c885d0eee 0x1fc00b80870d0a 0x7dc41b8beb195e) (w 0x155c37c8cc71542 0x26e2a385f515fa 0x6fe1c28191037d 0x6fa23fcaed08fd))) (q (q (w 0x11fc09c813b19ce 0xfcc60083991842 0x140c2b6877705a2 0x1e0c28e85ef069a) (w 0x2a840fb859f0b32 0x33ac2a385a1198e 0x26c2d086f9198e 0xf1405b880d10b2)) (q (w 0x26e02b877f0a8e 0x57c48b83f301a5 0x8c41f9856c81a7 0x6fe57d832f0d0a) (w 0x34c28e834d0a06 0x57c2cf878310b2 0x2dc02b877f0e5e 0xf143a28c31112a))))) (q (q (q (q (w 0x6fa23fc09b0e2e 0xeb41a6850302be 0x124438b85f30bea 0x12e430f41bf8bea) (w 0xeb416b81be875b 0x225461887450ae2 0x15c3bf80b7078a 0x26c37c847f0e5e)) (q (w 0x6fc13c855e837f 0x21620dfc09b016e 0x255c2af43ad878a 0xeb4618880d0e5e) (w 0x6fc2a1877b0366 0x1dfc397809b0e2e 0x165a04dc3c500ae 0x255c0dfc30508e2))) (q (q (w 0x150c5de877b0366 0x1e0c42c80d30c3a 0x26442fb859f0e2e 0x1cbc04d851f163e) (w 0x2dc02b877f101a 0xf143a28c31112a 0x34e2ef84d48137 0x1df21d6cbc10e2e)) (q (w 0x1e14658880d01a6 0x30cc47643c58136 0x151c4c881e908ff 0x30c45e082531112) (w 0x26c05b80570efe 0x11fa2bec3c509bb 0x15f404885471322 0x15c3bf809b016e)))) (q (q (q (w 0x22241d040b789ba 0x1dfc28087830136 0xe8605b81e900ae 0x32c423fc53f1701) (w 0x203426e809b0f0a 0x14043bd83a10e2e 0x370405b80570efe 0x1fda05bc09b0f0a)) (q (w 0x94c12143a18a7e 0x2dc118857d0122 0x1e14658815f09ba 0x2de02b877f0136) (w 0x94c3a28c130f05 0x15c3bf872f02be 0x1e1465883ad0462 0x90e3be880d0136))) (q (q (w 0xeb639783230789 0xf1613c81ab0abd 0xa6e2a38d050535 0x15c3bf809b016e) (w 0x15e1d687170486 0x56204dc2f11111 0x311c58440b79392 0x1a7435c8a1d1136)) (q (w 0x5fc0bc87290e72 0x8d433e818307ce 0x12bc25983d902ba 0xa0a0bcc7390c5e) (w 0x36420c1c40f081a 0x8d619c833703c2 0x55a121c6251401 0x131427743ad82ba)))))))) (q (q (q (q (q (q (q (w 0x371a26ec61d0b86 0xca4401457d8c3a 0x188e29e8b808c43 0x216a320cabd0efd) (w 0x4f4330464b8b96 0x1a164048b808c9b 0x2e9215cc2b90615 0x31c32646a38386)) (q (w 0x7cc18181c30d46 0x316c43c886e8c9b 0x70c35181b70c9a 0x1a8e6488a0a8c9b) (w 0x1734117804b1a0d 0x19344d982c711ee 0x1e9235fc1f70012 0x152c70986f79156))) (q (q (w 0x19344d987ad0a5a 0x1d340b6832e8df3 0x1ec11889970d1a 0x2437c822f0452) (w 0xb2413a86e50596 0x19340fb86bf1b2e 0x265c62b83068df3 0xb2413a86f9112a)) (q (w 0x7dc004864d1b2e 0x1a445646bf8d7e 0x1afe35f86f98c0a 0x1c5e15f8d970591) (w 0x22aa397c89300d1 0x384c3d687a51012 0x19344d9836d0ef3 0x1dee39788950df2)))) (q (q (q (w 0x21c3d28d291155 0x9d437c87ad0cf6 0x225435f827b0cc2 0x26cc707877b0e5e) (w 0x14b437b46bf8c9a 0x26cc3d68e0f0d7e 0x1cbc44a86f90c9a 0x1bde32687170d7f)) (q (w 0x1c5e17482ef1b0d 0x38043bdcb8d0975 0xafc37b81f31012 0x26cc37c86bf0c96) (w 0xbac51e464d8c9a 0x2e84025830a8d7f 0x2a7c3bf46f783ee 0x1eb42cb826f0802))) (q (q (w 0x26ac6a886bf0bc2 0x1e943d782b50a96 0xad632682ad0dca 0x37415a8e350cf5) (w 0x1aac3728169115a 0x193415882eb0e9a 0x1b47038640856b 0xad4296867b1726)) (q (w 0x1b9445681690dee 0xac46c382eb0e9a 0x1c5c355864d055a 0x19060b48158856b) (w 0x242235fc1f7173d 0x1b9445681691406 0x1afc5cf8e070efe 0xac415a82e70e9a))))) (q (q (q (q (w 0x1c5c355864d055a 0xad40f98302856b 0x28b2156c64d055a 0xad615b822f0096) (w 0x12c11389971479 0x1de235fc3070606 0x89c4b58895115a 0x178435f805b003e)) (q (w 0xad4296854b0f4a 0x9d415b87ad1c1e 0x1ed418187b9060e 0x7dc44642b58c9a) (w 0x381c076851a856f 0x88400f805b0cc2 0x28f2076c64d03ee 0x383c2e588090e5e))) (q (q (w 0xab415b87ad0bc2 0x146e15a87a50c9a 0x265c27688091479 0xb0413d827518b6) (w 0x383c0f9822d0a36 0xadc3d685e1098a 0x3b43d2864d055a 0x1a8c51e40ed856a)) (q (w 0x7140e188090cc2 0x178470781f701da 0x193415682b70f5a 0x2ae2076c2b50f4a) (w 0x9ec02d82ff01f2 0x18742a682230582 0xad40fb82b701da 0x1982076c2ad0c9a)))) (q (q (q (w 0x2562111c0f701f2 0xab639d86e7020e 0x1cec3a787fd0f65 0xb062068a90856b) (w 0xc12276c46b0e35 0x964462451b8b06 0x225444788930a3e 0x19362e1861d034e)) (q (w 0x1a8e4478c291125 0x235c29782490f19 0x15e43c946bf8f16 0xc0c135879116f6) (w 0x15e62b885ad0356 0x18145dc80691aad 0x171c15987888def 0x1afc53842b38b96))) (q (q (w 0x193435146bf8dee 0x160c2f946bf8d7e 0x177c3c787930606 0x24ac60946f98bc2) (w 0x8c42e387910e62 0x1afc12382450e8e 0x1e2c10381ff0df2 0x2c3415985788d7f)) (q (w 0x81c0ff86f90356 0xace35f878f0f16 0x16b42bcc6f71701 0x14dc2b886a30d7f) (w 0xae237bc78b0f12 0x1bdc1148aaf1412 0xae6159861d034e 0x6ac15c85cb1619)))))) (q (q (q (q (q (w 0x235c35f42b98ae2 0x15c435182b903e6 0x7cc29b86be8573 0x170c3c587890c9a) (w 0x15e2351c2b90f1e 0x16b40d386a3155e 0x171c32682b30c3a 0x170c3c587890a6e)) (q (w 0x231215cc2b90f1e 0xce22bcc1a70a3e 0xff40758747039e 0x80c183812b0dba) (w 0xcd443041cf8a26 0x2abc04843fd8596 0x69c2f9882b039e 0xff44b687890e62))) (q (q (w 0x1ddc2bc878d0f9e 0x191c2e185c50f22 0x17842ef878f0f26 0xacc15c85fd0c1a) (w 0x73e3c585ad0c3a 0x1ca159cc030f21 0xacc1f986870472 0x1ce28f88950e8e)) (q (w 0x12ac07589070eed 0x46c0ae810d0dba 0x1cc19a889b05f2 0x30a43c487691382) (w 0x15145de851f0bee 0xff439881ab0a86 0x26f45224073834e 0x1da44ef89590256)))) (q (q (q (w 0x1bc4a087890a92 0x43434387bb0dba 0xc4417c82d302ba 0x1cc40d583350672) (w 0x1cc3c6852d034e 0x8e60e7861f0e32 0x357a159c8130ff9 0x57436084990272)) (q (w 0x1d1c39882b30ffa 0x8e43c886dd0e32 0x187c38c80730f1a 0x224c4bd4073839e) (w 0x152c2a387890f1a 0x73c1fe861f00e6 0xd7c27740738f22 0xace0378d388473))) (q (q (w 0x12ca15cc47f0f3d 0x6c43c0435f88ae 0x47223fc0dd01d6 0xdc0c7464d864a) (w 0x217403580af015a 0xe7c32146a38932 0x1934034873a8c87 0x25cc51846bf8c0a)) (q (w 0x254237bc0090276 0x114237cc25904be 0x10bc06e80df0c6a 0x1c6622b84a28e2f) (w 0x4923bbc4991261 0x6145f947798066 0x1f162e48c9c8f6b 0xbde2f982f709e5))))) (q (q (q (q (w 0x276a3cfc47f0f3d 0x31c42ac47f781e2 0xcdc14782348ab3 0x20ce16a89449027) (w 0x47c091838912fd 0x216e098814490b3 0x18243068dcd0ba9 0x29c24245d58476)) (q (w 0x12162fe87ca814f 0x5623e5c5fd065d 0x1f0431d486f8c1a 0x21e619381588c77) (w 0x24fc446c2490e11 0x2e02455c275167a 0x1c5436e48c38f8e 0x1ab238ac8d30d4a))) (q (q (w 0x30ea462c6b10bba 0x8040fc48cf874a 0xc7c01f48d3815a 0x241e44a8b81063f) (w 0x1a0e3418c6d0f19 0x2e02486cd110319 0x16c43f249178b5e 0x76c484884e8fcb)) (q (w 0x140426e88969263 0x19340ad48978376 0x25b61cb83be9283 0x27f24b7c57115c5) (w 0x22944fe497b8006 0x1bc24bfc54d00a2 0x21b422e49b7810a 0x2f2222ec219066a)))) (q (q (q (w 0x250c55089970526 0x10ac050845d0606 0x26da22ec8ad007a 0x153446d822f1286) (w 0xf4c2638bee936f 0xe8c62644c78f86 0xc1426384730bee 0x2f241168c750526)) (q (w 0x18d2263c54d0856 0x1cf425d857111ca 0xb2c4368b8d0d3a 0x1664263821b066a) (w 0x187c22e89b71792 0xf421580a10c0a 0xc9c387854d115a 0x474192872d064a))) (q (q (w 0x117630288ad00d2 0xe7c1ea486d9702 0x67c36e48e587ae 0x1a20cfc78d0f76) (w 0x18ac34849b7911e 0x222433749b98d0e 0xc14427805105ce 0x30a44fd8c5b0606)) (q (w 0x3632337c72f136e 0x19bc2e380691532 0x6fc2fb466f8e5e 0x276e13e85c70a3e) (w 0xd8420880f708a5 0x9c4d949fd8b8e 0x846f54a018052 0x1ee464381989407))))))) (q (q (q (q (q (q (w 0x26ac27189a29417 0x321c1648a930192 0x138e13e85c7000a 0x9f41648df10c8d) (w 0x17dc52549a38b8e 0x1ee468789cd08e2 0xa5c16481db1526 0x9f42e382c30b22)) (q (w 0x164409e81968b23 0xb24549864709c6 0xb2613e85c71346 0x1b5434f89cb0e89) (w 0x1a84544876689c7 0x8342a688490db2 0x4ac323866f08ba 0x282c07c80f11526))) (q (q (w 0x157a2c8c2c91bee 0x2dba3b3c27d034e 0xbf64c982fd1952 0x132407885910ece) (w 0xb246fb87b91416 0x19bc2e3827d0c8e 0x1d3c53488b08593 0x11f22c8c74b0e92)) (q (w 0x23523b3c49515d6 0xc2a18d550072 0x16a45bd8b99189a 0xc1413a83070bfa) (w 0x2a4c5e68767105a 0x9744ee8da48ecf 0x98c38f82571a9a 0x212624a8b288e3f)))) (q (q (q (w 0x16643c784570fb1 0x29a45e687ad0bea 0x31643d983b30cde 0x34540d047d99bea) (w 0x25444aa81b7049e 0x22c62a385a50842 0x195c46ac0871021 0x2a541a683050276)) (q (w 0x268c24888b09347 0x22c65ff8ae31092 0x2a3c4ea842115a9 0x28764ef8d729437) (w 0xc1412a812b0d1e 0x21742f78a9515b2 0x350c50d8a2d8852 0x2aa42e689231162))) (q (q (w 0x2f345ff81070c1a 0x183451648b18a8e 0x3152491c547179a 0x1b243bc8a2d924a) (w 0x4ac09c86571ae6 0xa64182834d00a2 0x10ec207829713ba 0x2dd40d68421088e)) (q (w 0x248c54789d51436 0x2f345ff81071a86 0x277221dc8b10e76 0x16a416889a31276) (w 0x15f415548b18a8e 0x227c32b808712be 0x22c42d2842112aa 0x248e2a38bff151e))))) (q (q (q (q (w 0x248c21484951161 0x10ee5e68bff0876 0x2ae2458c455142d 0x10ec2fa4923810e) (w 0xd7c6cc443b979a 0x10ec3c784830f66 0x287249dc5fd020e 0x18dc14183050256)) (q (w 0xb443478d430732 0x140c0fb856d07e6 0x18344a88b0d049e 0x124442e84950a8e) (w 0x2f3421d8c29020e 0x246438b82a492bf 0xa4466a877918aa 0x11c41828bb704d6))) (q (q (w 0x35cc49d835d089a 0x10ec42e86070c1a 0x2fac4af873b179a 0x7dc31d86370cae) (w 0x1c5e2a3843b1542 0xc1413b88d50335 0x7dc38b84730732 0x217424a85471542)) (q (w 0x1c5e4af8bcd0876 0x8c412988f514d1 0x18342fe873b0e2e 0x18d238bc1070f66) (w 0x2ffc38b829d06be 0x10ec241878f020e 0x35ca21dc5fd0f66 0x350c55c812b1bb6)))) (q (q (q (w 0x1c5e00280030c1a 0xdcc092842d0be9 0x7ac281834d10ba 0xbbc01880f1057e) (w 0x181c2fe896291ab 0x15b4725878e91eb 0x235462a82e511ea 0xf8c6d587171092)) (q (w 0x17342bc8a6909da 0x17f430f8aa900d2 0x183421d8091179a 0x6f41f18daa9093) (w 0x2aa442485cd0af2 0x15e621d8bcd0c3e 0x18d4424c4570f1d 0x1ecc14e85790c3e))) (q (q (w 0x2aa401c878e8af3 0x17f43d981070af2 0xc144a682828af3 0x7e246ac47b12e6) (w 0x23d646a813d1852 0x2c3248cc1ab1619 0x24642fa855f0526 0x2f3421d857911ea)) (q (w 0x41c2fe8e4291eb 0x157c5fd8dd69277 0x12ac06e80df0d5a 0x15b4281838b12a2) (w 0x183421d80911276 0x1e3c08385790e76 0x30a442e863b0906 0x66a1c5cbcd11ea)))))) (q (q (q (q (q (w 0xc2434782770102 0x11cc1cb8a7f090a 0xb5c4a8864907aa 0x15b4534850306fa) (w 0xe2c6a183ed01ca 0x1cec306843b0122 0x21743d981070af2 0x2f3447a8c290922)) (q (w 0x209c39d40e58dce 0x18d2184c1070c1a 0x187c184829d157a 0x41c306809100f2) (w 0x109c534437d8876 0xc2414e80690c6a 0xc2608385fd0c3e 0x254446589b50e75))) (q (q (w 0x96c1308d4d14d2 0x1bc34780cd04c6 0x17f41be8d430612 0x394118860d0122) (w 0x326c3d943098876 0x29a44a888cb0e76 0x96c130878f1a9a 0x350c34780cd04c6)) (q (w 0x1834048807900de 0xdf621d80e50462 0x187c1568b311209 0x8c430680910c12) (w 0x1cec1be843b01ca 0x120c4248a1686fb 0x47c1b980da8717 0x140788191024e)))) (q (q (q (w 0xe413081e303c2 0xf8c3c78dab1196 0x1c6c3d9838b16ce 0x187c2e680690c6a) (w 0x1ab41be829d1552 0x2f343d385fd0612 0x39621d80e5020e 0xa8a130caf70731)) (q (w 0x120413083ed16e6 0x13142e78a9d09fe 0x39437342a38c3e 0xc2609e865681cb) (w 0x1cec3c787170071 0x41c2fe8d9912b2 0x350c6b980790a86 0x10ec04880e50a8a))) (q (q (w 0x27521b9c7b30c1a 0xdf642e8a8f1216 0xac046818f0165 0x23dc55f81e700d6) (w 0x69c47781bd03f2 0x36aa046c0030c3a 0x2342b7851f03f2 0x22c2046c0030a8a)) (q (w 0x2342ad85f70906 0xd7457f881d070e 0x41c30e87a701f2 0xdcc1be83470876) (w 0x3940348bcd0a8a 0x150c2fe80390bfa 0x236072878f0f66 0x183409e890f060d))))) (q (q (q (q (w 0x21ba1f6c0790c12 0xd744028c5501be 0x1cec0d983ed0cae 0xdcc1be8347011a) (w 0x350c37b8d7300f2 0x150c2a2810718b2 0x10ec04880e50c3a 0xb12046cbcd0c1a)) (q (w 0x252c48c83070a52 0x15c1ae87d7089a 0x37406f80eb0d5a 0xa741a483470006) (w 0x394083886e81cb 0x3965e6808d041a 0x1e9c23d838b0f65 0x2a7433c812b020e))) (q (q (w 0xb161a48107085e 0xabc0c4820100d5 0x1c7c19a8339015a 0x357462a8b450e9e) (w 0xf5430e82c500ae 0x1a3c1ac87f5005e 0x1b403c806f1a86 0x2f342fe820d01ca)) (q (w 0xd1c001808d0f5a 0xa22072c29d0692 0x2fa448c89510a52 0xdce1668334858b) (w 0x7cc1a3806b1c79 0x31341b98777043a 0x1a3c01782c5043a 0x15346a1839900e2)))) (q (q (q (w 0xc0468bcd0c3e 0x394048829d068e 0x37c0ac806d0c1a 0xd1c0838d5d18aa) (w 0x1bd43d6402f8c1a 0x246429442c5811a 0xb6c1624373989a 0x2dec56d85f2858b)) (q (w 0xcc3eb80f3059a 0x12e43c782c50d5a 0x2341a38373005e 0xbe14e8057179a) (w 0xbc62c89051b91 0x24414e84c500ae 0x1e3a017c60d01ca 0x153455c812b14ce))) (q (q (w 0x3940488003020e 0xbc21780eb0c1a 0xb3630f82c5800a 0x18341d98ded1571) (w 0x350a1bec0050006 0xe0c036837d1c76 0x71c11c82ad0f1e 0x3ac16282cd0b9e)) (q (w 0x394048802f085e 0x41c262860d053a 0xf642ac402f800a 0x8b41ea89f70462) (w 0x17f40e180870a9a 0xe2c3d340e58c12 0xab63d98d99020e 0x5540ab80e700e9))))))))) (q (q (q (q (q (q (q (q (w 0x1d84383860d05be 0x1ecc04687ad0f2e 0x1d4072809080eb 0x11ec1ac86c90256) (w 0x29a41568ad508b2 0x17f46cc841500d2 0x2343d684c50c1a 0xd241a38005020e)) (q (w 0x316203ac02f0e76 0x1eb42628dc90dea 0x242072c5cd011a 0x29a417280e510c6) (w 0x31543d980690f1e 0x1cec03a85cd1aba 0x1eb430685fd005e 0xbe1a38107011a))) (q (q (w 0xc140fc81ab0505 0x1b9a03ac0050006 0x24e42fc402f805e 0xbc42e80051706) (w 0x19e46b940e5979a 0xdcc07280e78256 0x366439d8107011a 0x2ca40738ab881cb)) (q (w 0x14001810701ca 0x1cec5e6802f10ba 0xdcc2fb40e59b32 0x2f34017885d011a) (w 0x1fd41b1899a81cf 0x1e40378d430d1e 0x2f32156c34b00da 0xab40ab42c58bee)))) (q (q (q (w 0x244072810701ce 0x39e0958d730c1a 0x100c1a683a30589 0x21740738b8308fa) (w 0x39e0728bcd005e 0x21c1b183911319 0x144c2e8878e858b 0xb146a188e10bee)) (q (w 0xbc42e808d0f5a 0x39c07282cd979a 0x3941b98bee81cb 0x3965e6802f011a) (w 0x39e2e680f90791 0x39e07387d91b31 0x2f3442e808d069a 0xb7c1628b2885bf))) (q (q (w 0x3945e6802f10ba 0xd2e51285f685bf 0x2f34017885d059a 0x27542018a84859b) (w 0xbc42e8005069a 0xb3616682df179a 0xb7e072808d0e5d 0x7241b38c0b058d)) (q (w 0x3e430f854f160a 0x1e42ea42c78b9a 0x1314163834a86fb 0x2f34017885d011a) (w 0x1752163c2cd01ca 0x24d46b982ad173a 0xb1c59488450722 0x2174083808d0f5a))))) (q (q (q (q (w 0xb340488bcd005e 0xab616f8a690c1a 0x1eb46a180151ae5 0xd3430682cd0122) (w 0xbc156806914d2 0x39c2fe80e5011a 0x217407282ad069a 0x560468bcd005e)) (q (w 0xc82017c9a10cad 0x23400a85fd154e 0xbc09e87670f1e 0x4ec18440e5802a) (w 0xca407282b481cf 0x396083808d0f5a 0x353413b83110669 0x83432b802f03f2))) (q (q (w 0x3943a78305060e 0xbe00a80e7179a 0x2f242f782f70f1d 0x2402a81f508fa) (w 0x1d3c1838305005e 0x2345e685fd01ca 0xc12017c01501ce 0xbc04883070aa2)) (q (w 0x2f34306801501ce 0x120c1af4015811a 0x2f342fe85f50f16 0x1132017c0150bc2) (w 0x272c62a408d88de 0x36646b9812b0c1a 0x394174855281cb 0x6ac2af81c31766)))) (q (q (q (w 0xc1409e813b0ce2 0xafa073c0150bc2 0x7d607881bd05de 0x7d4156cd0f16f5) (w 0x4f409d86710606 0xab418141f5860a 0x381c07242ad979a 0xab40d381bd0abe)) (q (w 0x4f409d86710606 0x178407381f5060a 0x1d9a073cbcd002a 0x3e415d861f01ca) (w 0x248c2be41bd81ce 0x187c0fc84bb0b9a 0xc1c3b38d0f0406 0x9d45bd800304f6))) (q (q (w 0x28a470a41f5979a 0x3945ce85cd17aa 0x9d45e68b7b03ea 0x359a072c1bd01ce) (w 0xb40c841bd892a 0x10b449e81250246 0x178416587a9005e 0x39c13a8329002a)) (q (w 0x1c6c6cc80e501e2 0xb4056402f979a 0x25c03683d90d16 0xcbc0ab84b70462) (w 0x2dec104860d0bfa 0xc00a85e1179a 0x542f0878b005e 0x7d409580e504ea)))))) (q (q (q (q (q (w 0xbe5e6871b01ce 0x1e2c04bc4570f51 0x366400a85e1005e 0x6f45ea85f4805f) (w 0x7d46b9802f0b9a 0x9d45e680e501e2 0x20c45c3402f81ce 0xbc338813d0ece)) (q (w 0x542f080e704f6 0x3962fe8068805f 0x35ca073c1390d89 0x394534802f19de) (w 0x3662017c0150bc2 0x4ac01787370cf2 0x35cc09c86c502c6 0x1132072c0150bc2))) (q (q (w 0x55c06e806d150e 0x58c306812b02aa 0xd8c6b981390d8a 0x39409d813d0ce2) (w 0x6f600a85e10a8a 0x6f40fac7d71459 0x1b14095802f0e6e 0x35cc00a85e10272)) (q (w 0x7d439b41bd81ca 0x4e4362812b005e 0x3946b980150bc2 0x1aa4079877883eb) (w 0x1ea42d488c1052e 0x100c1a681f50b32 0xbc39b81bd0c7e 0x17dc09d813d0ce2)))) (q (q (q (w 0x4e45e685f5017a 0x39400a85e10f16 0x2f342fb802f06e6 0x2b4016818e817b) (w 0x18344ef40af815e 0x7d616b87a8837b 0x1fc0578231065e 0xb146a181bd0d16)) (q (w 0x2f429183a90abe 0x17d410484f301ca 0x2f3430685fd0bee 0x4ac194802f0e6e) (w 0x58c09d813d0ce2 0x542f081390d8a 0x20440840bd9ae6 0x6f62a2864881cb))) (q (q (w 0x1aa402b835d11f1 0x1cdc06e80df01d6 0x125442e847102aa 0x19c40b180bd055b) (w 0x4e409e8d730d8a 0x2f34306812b0276 0x2f601780150bc2 0x30a403f82550d45)) (q (w 0xc24a830700ea 0xf7c1f087a50d16 0x1e2c194802f07b2 0x350c00a85e1179a) (w 0x120c2fe84b5017a 0x1264362878b02f6 0x1d65e680150bc2 0xad618283730c21))))) (q (q (q (q (w 0x1424a82bb9022 0x24a435442c790ba 0x6442428e290596 0x7c04080910d16) (w 0xb1c0368017010e 0xbc39b860d1ae6 0x5ec24a80bd0652 0x2f3424c86c50f16)) (q (w 0x5e03a80150bc2 0x18340368a8b1ae5 0x1264362878b02f6 0xaec00a85e1179a) (w 0x1403a80171b32 0x125405e802f0e6e 0x542f08bcd10ba 0xbc0fa8736802f))) (q (q (w 0x1f2a03ac0150bc2 0x1264362878b02f6 0x183400a85e1179a 0x1e9428f856a82f7) (w 0x5ec118823b0d46 0x3ac5e5868b0fea 0xca401787371ae6 0x2f3424a80bd105a)) (q (w 0x542f08ae31b32 0x1d603a860d0122 0xb2c16a8d5b0d51 0x9dc47e881f1a36) (w 0xc1430f826b017e 0x1d42a68c2f105e 0x366457186711ae6 0x217405e802f0e6e)))) (q (q (q (w 0x5c00a85e1179a 0x1f0c3f9808c80eb 0x25cc15a408d86aa 0x23430e85451636) (w 0x23642e8495105a 0x5ee2a28c870569 0x1f0c1cb8c870ce1 0xbc03a808d02f6)) (q (w 0x2f3442e8495017a 0x1d600b80150bc2 0x6f4345812d0f49 0x20b4306839700fa) (w 0x1d40368bcd017a 0x178401787370366 0x252c183408d802a 0x2441e18c59011a))) (q (q (w 0x20b401784c50c1a 0x21741aa8017017a 0x20cc62a408d979a 0x19c46b9826b11f6) (w 0x181c0468a3b060a 0x542f0802f0e6e 0x23603a8017017a 0x20cc16588590d51)) (q (w 0x64413580bf1a36 0x20c61783051ae6 0x126424a83290c0e 0x4b600a85e1179a) (w 0xf3456c86fb0f49 0x7b46a681f90406 0x217430483070c6e 0x4b4048806d179a))))))) (q (q (q (q (q (q (w 0x2346cc8ae30ce2 0x1cdc05e801700ea 0x183400a85e1005e 0xc145d8867080eb) (w 0x1d437b408d9476 0x5ee05e8304825b 0x2b3462c81b31a05 0x19c424a82610e16)) (q (w 0x2f342798bc910ba 0x4b40bd82830356 0x1d40468091098a 0x1cdc30680bd002e) (w 0x1ea400a85e1005e 0x2f446a80150bc2 0x11ea00bc02f179a 0x15f203ac305059e))) (q (q (w 0x12ec1798bff1166 0x19c40fc896b066a 0x1d409d8139027a 0x2c3411a82031a1e) (w 0x277c6a140758bee 0x19c451282c50d16 0xdcc128815d1ae6 0xcdc095813b027a)) (q (w 0xc142af8889066a 0x1d40d58293052e 0x2f3430685f70bea 0x178400b874b005e) (w 0xab43384075802a 0x1834017813b027a 0x1b146b981650256 0x2f3403a878b0932)))) (q (q (q (w 0x3162046c0150bc2 0xa8c0488acd0742 0x17cc118855b19aa 0x9dc1498335056a) (w 0xc1c182890903da 0x1cdc262860d011a 0x125400b874b005e 0x2f3403a849110ba)) (q (w 0x336205ec0150bc2 0x343c5cc8c7b0a06 0xe645bd85ef06e6 0xc1414180090c6e) (w 0x1d4248885d092a 0x2f40178b0d179a 0x542f080170e96 0xbf43234015811a))) (q (q (w 0x6a42e382e705d2 0x5e00a87b91bee 0xbe2e382b70585 0xba03aca890dc5) (w 0x543dc855f002e 0x1d43be40178356 0xbbc3a58e070d52 0xbc40f82eb036e)) (q (w 0x37dc00b860d03e6 0x54549812b0f72 0x1834544874a805f 0x1df403486a90256) (w 0x282c37180f901e2 0x546fb8a930bfa 0x8d403c83ac80eb 0x1db2046c60d0cde))))) (q (q (q (q (w 0x85c3d280790ad6 0x1a2c304860d1036 0x58c07340bd890a 0x2343a582cb017a) (w 0x35340f68a930256 0x1d44d981af1bee 0x2442af87b90406 0x5400b860d005e)) (q (w 0x282c16140178dc6 0x171c6fb80170992 0x37dc5054017802a 0x13242e382c3005f) (w 0x1ee400a4075802a 0x4e436689ca811b 0x18346d387850d62 0x3c407c80170bbe))) (q (q (w 0x303429440178256 0x189c45185f90ac2 0x2b840fc84c10aae 0x171c0d481ab0b42) (w 0x545018a010006 0x39e10e867a817b 0x22d2096c60d09c5 0x2bc09687d30c1a)) (q (w 0x5cc10485290752 0x11c409c80ed0bee 0x8b44e6854700d2 0x17f40fc80e70c4e) (w 0x1d415882cb0c1a 0x3c400a8a030006 0x3e400b80bd0256 0x1a44c94017811a)))) (q (q (q (w 0x3c403a85fd002e 0x5401780151526 0x7242608818802f 0x26cc09e813b032e) (w 0xbe00a80171526 0x3002046cbdb0dc9 0x343c2fb40bd88ae 0x273463384710f72)) (q (w 0x171c09e813b1af2 0x5c4d981db1526 0x5e0178075002a 0x9bc20684e50981) (w 0x1d622a8432805f 0x10c2073c6070865 0x2d6c2af40ed8c0e 0x2bc46c286c1194a))) (q (q (w 0x58433f412d82ba 0x58e0bb86bb0daa 0x20f20b9c1710f25 0x1d4a0bdc6710bbe) (w 0x5ce67785df02e6 0x2f4c050c0a11159 0x7d61d98cc28393 0x3722104c0f11aed)) (q (w 0x173448e421d8b92 0xa8e2a383c484c3 0x2cd2156c5431349 0x125454742b18a9a) (w 0x9b6002826c856b 0x38fa15bc54b1655 0xc8c1d042bb8a82 0x64e2a481928587)))))) (q (q (q (q (q (w 0xe2163c5410c1d 0x227c60340398c56 0xb3e1a38d5c859b 0x117216fc009145d) (w 0xc940aa42e793fe 0xbde1938e2685d7 0x2fea17ec5bd0c45 0x18c45a243098356)) (q (w 0xd2e025897e864b 0x33d21c5c6290bb5 0x151458a43a18c52 0x4560c281148747) (w 0xf1a011c24f0045 0x18b45c043ad830a 0xf1e42e8e20878b 0x1f921e4c5c51425))) (q (q (w 0x172438143cd8c52 0xd2e001834a87db 0xc421d6c1370759 0xd9c26043118356) (w 0x1714206826f08a6 0x19e40aa805701ba 0x4b400b80150c1a 0x4ac00b8737084f)) (q (w 0x10b609e813b02f6 0x10b42ef84270e7d 0x4ec0bd812b002e 0xbc4003442d827a) (w 0x34b439b443b85e6 0x10b6216830488b3 0x11ce2cb851b0b29 0x12162a68087195d)))) (q (q (q (w 0x124630385fd1099 0x12e63d485df0f6d 0x21c2216c42d1b4d 0x94c6d144c98366) (w 0x7fc11a855f0b42 0x10b400a83030672 0x2f842388bd889c7 0x3622272c3050bea)) (q (w 0x13ce63d8bbd0fd2 0x4641fd838d10b9 0x138417d818b0236 0x187c2af854909b2) (w 0x138c00b83351866 0x167c2f784f30982 0xc0c00a84e50b42 0x32a453e4119885a))) (q (q (w 0x187a08dc1ff1a9a 0x46c08c85f70bca 0xc0c18280510982 0x10b400a84e50b42) (w 0xda4047802a8233 0xcd41a3843b03ce 0x25ac11281b90a52 0x17942af85470a9a)) (q (w 0x66430f82031a1e 0x4640df80c90bee 0xc0c1828051002e 0x10b421784e50b42) (w 0x2b9423b4119802a 0x2d9414f818c8237 0x21940ed811b090a 0x343c2af824b066a))))) (q (q (q (q (w 0xc0c27185f70406 0x139408c85810b42 0x21ea08dc015085a 0x307409d866d1802) (w 0x76c1168c8f00fe 0x92c19a82cb10ca 0x181c2af884f041a 0x16842cc830300a2)) (q (w 0x46430e801509ca 0x10b4182811b09c6 0x46e33c873c8233 0x1cc101c0bd1a19) (w 0x46443b81ff0596 0xc1409584e50b32 0x54303860d0606 0x1ce216812d002e))) (q (q (w 0x39e58380eb01cd 0xc1208cc12d1581 0x10b42fa83fb88e2 0x152c70587a089b3) (w 0x138e07584010c3e 0x160427188870ee5 0x49423a899e89c7 0xf42279c02d060a)) (q (w 0x40c3368ab5072e 0x1e4431982cb09e6 0x1bc35786910fea 0x8ec2ea832500da) (w 0x29ec30f85450f5e 0x138c0488581085e 0x5c39e80730ea2 0x1834303812d0dd2)))) (q (q (q (w 0x10242098af101b6 0x5426c85a108aa 0x347c39e4325885a 0x1dca279c60d0122) (w 0x136427184f3064a 0x5430386e90e7a 0x1cf2192c12d002e 0x100400b86e91242)) (q (w 0xdf43964325864a 0x1ca226cc9210e72 0x136626c84e39242 0x5c39e81190dd1) (w 0x466216832510ba 0x27542418d210f21 0x1cc3a886e90f5e 0xecc08c8347064a))) (q (q (w 0x1e41188e2a89e7 0x17bc0488ad9129e 0xecc1a389d517fe 0x182430684f3177a) (w 0x10b421784a50dd2 0x5419285970982 0x283426041198232 0x4643b980150b2e)) (q (w 0x9546a64119864a 0x2b0c28d44f395b2 0x1ba439e84a50232 0x4b400b8015064a) (w 0x12544454119885e 0x13cc33e4325869a 0x217c39886b502f2 0x17bc18186790c3a)))))))) (q (q (q (q (q (w 0xc941a389d50906 0xecc09680170c1a 0x4f4095842d0b3e 0x5421784a50a36) (w 0xc9605e86dc82f3 0x5e436986d505ae 0x166403980170c0e 0x5408c842f094a)) (q (w 0x167c445834c82f3 0x5421784a5085a 0x146e49686d289e7 0xecc279834713a9) (w 0x17f41af886089e7 0xc9405e8d448a47 0x120c61980910a46 0x5e42cb84c109e6))) (q (q (w 0x181c30684a50b32 0x10bc0968017002a 0x1cc20bcc11900e6 0x5e2192c5fd06be) (w 0x4ac18243fb87f6 0x4b4291c67909e7 0x10c4217885e8a9f 0x30cc26c80908aa3)) (q (w 0x217c1d9860d1506 0x15441a88735085e 0x4b400b86070a9e 0x540bc840100e6) (w 0x13ac2c285f489b3 0x128c36e455189fe 0x15441a645538dca 0x170c1f98c4f0a3a)))) (q (q (q (w 0x2d3c33b45518a86 0x7f42a986dd0aa2 0x18342fe8431069e 0x102420083b30c0e) (w 0x115c36e45518daa 0x10b409684d90aa2 0x540bc811900e6 0xd4407643fb87f6)) (q (w 0x34d42008a830e6a 0x5e400a812d0e62 0x5c08c83fb05ae 0xfec21782d710be) (w 0x2482076c0170232 0x3b4394874708ae 0x5e420083fb0a36 0x3b608c8073002e))) (q (q (w 0x5c394812d160d 0xd7c3a3417980e6 0x46409685fd0906 0x138a0bcc17900e6) (w 0x5e60bc8073002e 0x1cc0bc84570e8d 0x148c42f41798232 0xfee217812d002e)) (q (w 0x10405c828713b1 0x10d44ac8d1b0026 0x15c4303860d0996 0x3ac08c812d002a) (w 0x5c073872c8027 0x1061fd80ed025a 0x248420089a70949 0x10bc00a86070bfa))))) (q (q (q (q (w 0x1bc205cc3fb0232 0xf9c62f867d197a 0xa32073c7df07b2 0x12dc1ce848707ca) (w 0x17f439a84f906be 0x4b400a85710c0e 0x10b45788cfd0bc6 0xb5c00b87390e56)) (q (w 0x152407340ed8232 0x32ec1fd873901da 0x5e416b80150082 0x1292073c0170232) (w 0x10b400a859f0812 0x15243c340ed885e 0x17c41d48a190c3a 0x1762143c42d002a))) (q (q (w 0xfec30385fd01ce 0x132c37882870b32 0x4640bc88450256 0x5465d895d085a) (w 0xa1e0208391002e 0x1bc414385451981 0x2574422812b0996 0x5e407680170722)) (q (w 0x10b400a80411976 0xd7c074848a850f 0x317c378881100da 0x18342fe854505a2) (w 0x1ccc377872b06e2 0x3a40738c8881d3 0x5c30385fd0d72 0x32ec1fd8119025a)))) (q (q (w 0xa1c1a68af1002a 0x106020842d01da 0xb5c21983410025 0x464303804101d6) (w 0x2e2009c3fb02f2 0x1cc40bc811905ae 0xc92009c0170026 0x120c08c812d002e)) (w 0x9c54f0026 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7453178230496528367648),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1040449725516693654),(9,97864789975071),(10,1982587),(11,12282380411),(17,72846304045474638944657577),(23,9076892577183997157526),(28,1035928528602734689),(30,16912924735),(31,12885426239),(33,16241320050),(43,14362787926),(45,98416425255046),(46,6383294111765882896523),(51,584369360253532965990552436874),(52,12953510016),(57,106114818465879),(58,977345996164579350),(59,117659959230487),(70,8854729920145843814430),(71,117659959230615),(72,11677450286),(75,58280626561111),(77,1085473625216508057),(79,537329149327595157081480634511),(80,1974335),(83,8117508742071639507089),(87,515041091276016251770177159303),(90,4612235521360111607837),(91,450662767885973202526590459926),(93,534854176828936409132123234440),(94,4464643554371925893176),(100,1108019114163789971),(102,132505043869835),(104,64383048328715367900954771),(105,4722929497701433720879),(108,126457662529583),(113,563014832191529022),(114,1085481323139833991),(127,1040450275608510671),(128,1085485721589465289),(131,16241279009),(138,4462667441652123926058495919726737),(140,97864790245463),(141,6715155322616464793626),(142,516126),(150,1458209),(151,569517707961641409315949715604),(161,121508115734677),(166,11946811531),(168,1071970524324905102),(169,144132232251097102),(170,279240771163602966),(171,279240771163602958),(172,279240771163570190),(173,279240221072211982),(175,14362001441),(177,105563586428961),(185,1135012667468292127),(186,85772108308513),(187,85771571175457),(189,1134987379708313723),(193,968389930576674995),(201,1040445325188653191),(202,876498424405501562999670620210),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,72541969292386527460245518),(208,92918531571846),(209,95117554827398),(210,99515601338502),(214,16443400371),(216,1040449725315334286),(218,69517957525812582478708766),(222,1085484072322023622),(223,1108019114164330674),(228,12214730815),(229,819750800968704134),(230,1035927981531660455),(231,16577306720),(232,1035927981128999046),(233,1035927981531652239),(247,4722915986902954262575),(248,15435948062),(250,16107036751),(252,95669055742090),(253,599235519286216917704679866415),(254,1035941169831927838),(257,450645841891638573720920129562),(260,824242854582894622),(270,1040455773166362759),(273,8855405529915917942896),(281,299617459219596615550576746528),(282,106114953076896),(283,71939572733228475556675718),(284,71939646596776409353732231),(287,4888650044064973364520012540666022),(288,1040445325121503367),(289,563003285641101341),(304,972895730905047175),(306,8855301948225745174700),(310,1035946125621125267),(311,133605831139506),(312,105560230273079),(313,139104328523955),(321,1089971177462849682),(322,86322065752160),(324,139104060088490),(325,8928800659505587011646),(333,1135039612819210415),(335,133602408112262),(336,294663884419202946561789394975),(337,133606837969077),(341,8781460923237484789902),(342,8892407104456205975686),(343,133053323591850),(344,932356186829086859),(345,4169428061659701960721),(346,16980517069),(347,1040428282691068039),(348,599232496971667881131743100975),(349,360331405596942367),(350,72846340893923491622494343),(352,1035946125956661367),(353,463901001410535466),(354,968387733096882311),(355,355825057190502431),(356,16308953166),(358,14765670539),(359,1108003719323263111),(360,132505379938511),(361,106115288473745),(364,106115221397657),(366,4722915986900672561199),(367,13825663123),(368,8596646656944328073263),(369,8929093428119875035250),(371,463919145969770518),(373,247715573772009494),(374,96217402073222),(379,211686776753012753),(381,101717040799896),(382,4722915978654872363070),(388,12416622766),(390,38688024583651682611888157),(391,123617277192009961460531234),(392,1139543759048327341),(393,4501550554418812665918),(394,4482848325663525781442146834940040),(395,1085463728873414798),(396,66800863101481375130353800),(397,932341341543014539),(399,12885418031),(400,8855473083909187567713),(406,4239479217460481894408915371786376),(418,1949815),(421,7896138809287613046923),(425,133605831139509),(431,4722911471757045719072),(437,932341891634348177),(438,1040432681274695830),(441,1090003067125465270),(445,7416487435122425118868),(446,440743832623868508477413654559),(453,4464643552723128221752),(457,954876934080757899),(461,73148498165486801895964734),(464,4464621029225822289967),(465,9335137995264959815880),(470,8892118859784725340299),(471,66800826302568819349110920),(472,1080969473349263407),(474,508960089509019718),(475,508932599234945041),(476,495439944778039310),(477,495439394686681102),(479,8781438389294415822982),(480,65289669010057027776749704),(481,69823804979453883109982342),(482,4501550554418610970686),(483,76472306623916657294827534),(484,1139544310817661106),(486,549505682576826430),(493,6678442016945235763340),(494,40212879281571180919325734689263722610),(497,1089988769246183595),(501,7711671320714378879023),(502,8523368657784717525126),(505,132505379938449),(510,100067370074169),(523,133049564938337),(531,6567648943813951741978),(533,130854837149869),(534,16912892027),(536,531473140380483654),(537,531473140380483606),(539,531472590289027094),(541,869296444452053127),(545,8781438400290404548747),(548,6530642832140206948366),(549,9076770979996205981897),(556,138550679920694),(557,9298023770806375309376),(558,639039),(559,134156727894231),(564,14564376728),(565,16980533405),(569,1094498968359288986),(572,609132998181531721281622425743),(575,599232802117798418224710410263),(578,932341891634372743),(580,133049564938353),(583,307039356319737415769300418588),(584,4538444041465041969177),(585,66498668206754957038444558),(592,72540271980260367356133393),(593,508960090113040416),(595,463918595744325646),(596,517972787932512298),(597,2914864812663677116438),(598,1040445877024571527),(599,576514084792107088),(600,436899747296051232),(601,576514084792107040),(602,576514084792041504),(603,576514084523606048),(604,16912441464),(605,1139543762739298476),(607,1139543762739290284),(608,1884387),(609,105565331324985),(610,1982691),(611,626470203065400634312020508814),(612,36573806464468972835561497),(615,74357719596934552620490887),(616,8053596193),(617,1040455773166624934),(618,4722915986902551609391),(621,72846562344937014410477767),(622,1112516666813104294),(623,128106460790951),(626,139104597467314),(627,15436726383),(630,16980295837),(633,1458203),(637,36876480744838482845556778),(638,13282196222757367775272),(643,12953452601),(645,11409793163),(646,6309335972843526832202),(647,62871780292669494613074056),(650,4612235521361185693788),(652,1071953480082743435),(653,864791192133902366),(656,73146838206245638688153714),(658,9298240007363049431182),(659,648580474654162974),(661,1135039612752363721),(682,12147966099),(687,11946803372),(689,4464575972337149952047),(697,1094492919233200275),(698,292189214594698442590441103382),(701,9076838533990616080519),(712,73148498453714978889793586),(718,13724936101522781667380),(723,131957301854380),(745,26297051454946046162239519),(755,8486322008206566809616),(756,869291496448434329),(757,544997684231815238),(758,133605160050823),(769,8966158070098450612428),(773,4169256924873861890073),(778,132504104665261),(780,133605092581515),(781,38690090632493787752112145),(784,549504033107746878),(793,436884901741330463),(795,1654931),(796,126456723005504),(797,1085498366912831664),(798,990907380769865931),(800,2398355969803246813198),(801,7564079388915934544008),(802,14942313105852063088706),(803,16309403831),(805,1040432131183337622),(806,516151),(807,1107986675684991111),(808,80273610948675),(809,80273610948638),(810,1035908187906162790),(811,1089951383434608754),(812,118209782268051),(813,16040878279),(814,9076870067985174356103),(815,1040449725516931207),(816,1080944184179867760),(818,74357719596934552620556423),(820,810742502202245148),(822,80273610948728),(824,80273610948714),(826,62568515887658852229988495),(828,391843406298734618),(829,8781483443984602022030),(833,131955220938833),(834,8855473053671812415550),(842,106114617516185),(844,684627416971264024),(845,131955757547609),(858,3579024168757156331537),(859,116009685147786),(863,133053859905599),(864,12886179873),(865,126454307086364),(871,396364600662482975),(872,37783433413509929845137437),(886,72846562326917117336223944),(888,819735405792378934),(889,864771402066083904),(890,4464621029226963206169),(891,1687699),(892,8929309605300572397682),(894,6604465837232600956950),(895,436896997308817433),(898,76171219038348335122047176),(900,98968060395688),(902,9298028294199628144764),(906,12886147105),(908,4464621025927757422624),(910,869290946692645017),(912,105563586043937),(915,1080990368768385136),(919,16107708599),(949,1035941176207663182),(955,16980197533),(957,1139543762739339436),(975,599225546164677893480784322583),(986,65289410557456870878118033),(989,783705507583754289),(990,1085494517279621265),(991,131956832059503),(992,14832836817),(994,1040450275608486038),(995,131956831797359),(996,2287607951916737445905),(998,35667370426252419142180911),(999,126451421356128),(1000,131951596798041),(1002,119311240405144),(1003,119311441690777),(1005,105565331505198),(1006,38690090632502035163119641),(1008,292751570045681678),(1009,1080943081916342302),(1011,55616380669045303061651592),(1013,4464643538427194843158),(1014,1080990919330291919),(1015,1035927976296177703),(1016,119311240405195),(1017,8781627576767011668110),(1018,116562259992721),(1019,824242854582894678),(1020,15503646895),(1021,1040449725315375251),(1022,4464621008333423632416),(1023,38690090871222505516490808),(1024,8486078801736825815087),(1025,864758206584176702),(1027,15436791927),(1028,16108011631),(1029,16980533461),(1030,14362787959),(1031,15436529783),(1032,1085481323139809415),(1033,106114885968032),(1034,8486285970618488635454),(1035,133602676392070),(1038,1108003719860527254),(1039,98967590600810),(1040,133605428486346),(1041,1139544310079357082),(1042,927820696128970767),(1043,2287643980713756401678),(1044,113811266068619),(1045,139104596893867),(1047,11745468563),(1048,15973671095),(1050,15973802199),(1051,963850593868234838),(1052,1085473625417785504),(1053,33249260347934903093248014),(1055,80273610948704),(1056,1040449725382910154),(1057,1139531664957218976),(1058,139102114128026),(1059,133605160050886),(1061,4340945719726054881138126971125774),(1063,98967590625448),(1064,113261912449102),(1065,963870386218524806),(1066,117659958960158),(1067,106114617548960),(1068,66800678634040638034854036),(1069,720662261975376012),(1070,16980353224),(1071,117659958714422),(1072,105565330866233),(1073,4464621008332886638617),(1074,106115288629401),(1075,14362271774),(1076,7986405406),(1077,12214788126),(1078,576527830432464974),(1080,4464503913093844484121),(1081,1392779),(1082,76171219038323593962684585),(1083,106115221569709),(1084,211686776753012750),(1086,131951798304880),(1087,12215238719),(1088,105565331054656),(1089,12214788192),(1090,1089988770453708864),(1091,16510476463),(1092,132504104665263),(1094,8892141389879100956840),(1095,2064513),(1096,1056798),(1097,1966209),(1098,1572993),(1099,1085494517078286505),(1100,12214870070),(1101,132504104575136),(1102,12282405038),(1103,120960373612683),(1104,16107036702),(1106,1040432130981970062),(1107,133056342933615),(1108,927847083804196911),(1109,8892154900677848809638),(1110,1572927),(1111,1035947225669755014),(1115,116560246309013),(1116,9076770979995400331402),(1117,7563885732483294199948),(1118,15436095590),(1119,1071953480082661515),(1121,72544035462848368971006014),(1122,1135040157205880856),(1123,16107036775),(1124,133056343752823),(1126,9335020891779043483802),(1127,111611974221965),(1128,16107552879),(1129,515036255499018370953050669192),(1131,11677851744),(1132,131955691233424),(1133,932341341542989959),(1134,113259361722383),(1135,376370346302662927150102134806),(1136,15503909039),(1137,10335445067),(1138,1071970524526592142),(1139,6494024117452704669832),(1140,7084207325725359611937),(1141,7933036814230610911367),(1142,76171219038348332974309544),(1143,1107986124989735047),(1144,972895731307823254),(1145,105565532897453),(1151,117655731068958),(1152,8781587041617827709063),(1153,1071970524056371281),(1154,135797337276502),(1155,864758206584176687),(1156,12416622746),(1158,1139506374042124432),(1160,36574359754197344006119446),(1161,1135019269840666778),(1162,6604465837232668205078),(1163,4722915988552356315198),(1164,133053122191530),(1165,6715191339320734908446),(1167,35667111987164711735410735),(1168,396364601467789343),(1170,247715023881977881),(1171,38689795687284129957158959),(1173,12886081569),(1175,7449927776),(1176,833260500540514458),(1177,111064097464459),(1178,139102315430088),(1179,69520835551190734189494319),(1182,134706416525492),(1183,1085464278964977830),(1184,247715023680618510),(1185,1392787),(1186,4353683833214512390169),(1187,7933045819780329840787),(1188,10335936651),(1190,139102986346675),(1191,9076883581533171556518),(1192,1089970077414260850),(1193,16980344949),(1194,14765670547),(1195,6604465837232668205094),(1196,391843406298734606),(1197,4353895502396998934550),(1198,14765629579),(1200,932341341543014542),(1202,8744553898448700424272),(1203,13825335343),(1204,113262583201825),(1205,869293696008708231),(1206,71938724133443893072085126),(1207,117661636845683),(1208,4722915986902752960559),(1210,133605092835482),(1211,563012083009585200),(1212,1040449725315760270),(1213,8781686124661678760075),(1214,1108003719927357575),(1216,9076793497994342834326),(1217,936862535503896711),(1218,14564376781),(1219,133602072543379),(1220,134704738697353),(1221,9076766473647597731975),(1222,932356186829086862),(1223,37783433413511580656353362),(1224,16174669997),(1226,14094540954),(1227,7121253958802984001682),(1228,12214599743),(1230,544997684567400496),(1236,4990074464832576766290177739653176),(1237,16040878255),(1238,9298244508214971719852),(1239,869294795721539736),(1240,288594176962744870993098009337463972151432),(1241,133602945056918),(1243,16913014967),(1244,9664733200),(1245,133602945089690),(1246,133605092442262),(1247,133605160050838),(1248,1108019114164330709),(1249,98967590600734),(1250,6457018031068129869854),(1251,1108003719927636118),(1252,6715398548333900587023),(1255,139102315061402),(1256,4612235522460495913022),(1257,9076870067984033980582),(1259,62871559003796005113151628),(1261,9335147008512803397805),(1262,16443154602),(1264,100615649837190),(1265,8486430115490425069607),(1266,1040449725517127830),(1267,1071971074416271499),(1268,4722915988552020713534),(1269,819754099772031039),(1270,8781686124661746294989),(1271,4058720588815631900689),(1272,2914864804417272725521),(1273,11611095179),(1274,54408192786748712834834463),(1276,15435948079),(1277,132504104657065),(1278,8966158069548157690003),(1281,133602944868487),(1282,508960090112655377),(1283,55616491349509745386070151),(1284,1071953480082866331),(1286,16309346511),(1287,119309226336310),(1288,1134992872366907422),(1290,1108004270019068039),(1295,100067437764751),(1296,74357424381469331744735432),(1297,4058499894839288782865),(1299,8781460923787441963176),(1300,15906521293),(1301,968374535332282392),(1304,115462546604170),(1305,1040450275608019079),(1306,927847088569040953),(1307,609139043659274607857079992462),(1308,113812809629815),(1309,11745312907),(1311,9298267032263778312402),(1312,544999334170386520),(1313,968375087236792473),(1316,14094516363),(1318,609139345669368582630328877224),(1319,139104530301141),(1320,563003285641371677),(1321,128106058088617),(1322,16309403879),(1323,508960090381475872),(1324,8781587041621317828747),(1325,4722659247085215547417),(1326,1135039612752101545),(1327,4353683833214512390166),(1328,35667112144808293027143702),(1329,5792971277609987088524),(1330,4722803380417381130272),(1331,3578947591070816616470),(1333,76473450493251992684200136),(1334,9298267032263778009266),(1335,4464503914743112024095),(1337,16510755047),(1338,7896026189056801882174),(1339,497712046973484638866670493838),(1341,16510673103),(1344,6715191370660172267582),(1345,16309428455),(1349,3210012722241076453390),(1350,74357719524866509396623495),(1353,16308953242),(1354,135806129438899),(1355,12215124031),(1356,16510755023),(1360,130853696299178),(1361,62870636662092568835793031),(1362,8781442908838840983698),(1364,16175128759),(1365,2287643980163866378265),(1366,133605830877331),(1367,71939572589096243238879400),(1368,26297051306314062910111761),(1369,1035933474257379361),(1370,569517102945257196904988704902),(1371,98967590600800),(1372,8929188015255713890442),(1373,10201727009),(1374,3210012709596625575950),(1375,1392797),(1377,698105774689484831),(1378,8892402596457726746766),(1379,1108003719927160967),(1380,436899747295928349),(1381,139103053611165),(1382,1085494518957662409),(1383,139104395952301),(1384,819750800968704143),(1385,132504104468625),(1387,810742502202146832),(1388,1085498367919333552),(1390,1139544311555875029),(1391,130853696299181),(1394,130305953980587),(1395,9076870067985174831270),(1396,98967590600871),(1397,139102986543307),(1399,71937580309197339373944862),(1400,1458333),(1401,106114214764697),(1402,74660061741312600339505294),(1404,14832697501),(1408,609138438975003871658447847592),(1409,33247747651866065073594382),(1412,819754099772031030),(1413,9799024774),(1414,133053122248874),(1415,1035908187906162799),(1416,65288746528717261354746001),(1417,1085481323207377038),(1419,477896845173195353846318374943),(1420,5571353593511147724826),(1421,9076793497994342793366),(1422,53199119357155448965939336),(1423,139104597450925),(1424,463901001410535438),(1425,819738705199775883),(1426,1108019114164297941),(1427,1044962122311327951),(1430,106115221397649),(1431,576523981403512894),(1432,33249260316405857410867214),(1433,475424591429361582716973351048),(1436,60453412252694212653424774),(1437,111064097464474),(1439,1139540462862491827),(1440,1076481271315136687),(1441,131953610055734),(1443,1094493471136735379),(1444,69520872399639044158505094),(1445,8781546491630270398599),(1446,14765605011),(1448,16308936874),(1449,100059920646177),(1450,869287647553724561),(1451,819708462119526429),(1452,106115020095641),(1453,106114483224721),(1454,819708462119526425),(1455,16308715667),(1456,990879889489035411),(1461,7637771781922016583734),(1462,74357904041833097692495926),(1464,869296444452053046),(1467,9335119975369093529773),(1468,85771571437601),(1470,1035927977906790439),(1471,801674820680146966),(1472,576527830432464958),(1473,139102315413658),(1474,1085494517749383337),(1479,1085481323140030609),(1481,1071958427885191337),(1482,1139543758712709291),(1483,65289410570967669760229511),(1485,1139542111659843722),(1486,139102382350491),(1487,12416622762),(1491,16510673071),(1493,74356907868128917591359634),(1494,16309403863),(1495,609139950058419345058776113286),(1497,968374537145409671),(1498,14094033035),(1500,100067235856447),(1502,16175194339),(1503,1080963977804906559),(1505,7600878270131204579382),(1506,8486321992267675230262),(1507,435806883542358030672054009992),(1508,139104597442732),(1509,292759816382890001),(1511,7121240445803534901391),(1512,1139544862318469297),(1515,16577880291),(1517,508942495779250208),(1518,1458323),(1519,1139542660073562272),(1521,74357719596934550540116103),(1522,8781442908838773792903),(1523,71937727887666722817318942),(1524,788223404620783751),(1525,1071953480082710663),(1526,1085466478122491934),(1527,16980476104),(1528,4722875446807511826479),(1531,1139532212565377168),(1534,133606300901577),(1535,16510754991),(1536,4464643554371925901368),(1538,14765670557),(1543,53332287348766),(1544,1085495067505451184),(1545,544971292731113504),(1547,819738701038542902),(1548,131957033410728),(1550,10201276503),(1551,4722884457307113709630),(1552,14362542169),(1553,1108019114432676018),(1554,106115221545133),(1555,1071953480082833547),(1556,139104463233197),(1557,1071984816164249742),(1558,133605092892873),(1561,16309346479),(1562,14094123101),(1563,9664208929),(1564,8855364996965891448886),(1566,4169432588351288246319),(1567,7121262966551994310710),(1569,927841582420713487),(1570,139104395788469),(1571,106115020071065),(1572,106114214731921),(1573,544988887132012576),(1574,131957301805227),(1575,4888650045273050160951217225138208),(1576,869294795453210776),(1577,138548935098401),(1582,9298194954321929101383),(1585,609139043659274607855133606022),(1586,4058639521273291726862),(1587,1139545961964257461),(1591,932341339932188702),(1595,14765711507),(1596,98967590600824),(1597,1085473625149415595),(1598,1071970521103581323),(1600,132504104657071),(1601,138553901154415),(1602,918831641232777354),(1605,9298249016208954138736),(1606,132504104591520),(1607,995384038738034832),(1609,55011733179160525745291296),(1610,69520872399639042279432326),(1611,299617156619161784526542594073),(1612,968367938397724810),(1615,4722911475606074622008),(1617,516143),(1618,106114617442449),(1619,534854175943384603354314457224),(1621,14832722090),(1622,355810211233259542),(1623,8781442908838773768327),(1627,12214788202),(1629,16309256339),(1630,1040445877024596103),(1631,8781582520977380950155),(1634,1108004270018519175),(1640,4169459582458443063313),(1642,1085473625216540847),(1643,58337496888945382551404692),(1645,4169256928722756698144),(1646,4464643554372999766072),(1648,9297807599670978142223),(1649,1085495067438227601),(1650,62871263855890825760325768),(1653,1139543212849725616),(1654,16242098295),(1656,12885770273),(1659,65288746582760457151651976),(1660,3800466176182080118798),(1661,133054732320879),(1663,16241320023),(1664,3210089283434741751825),(1668,3209981192645638348817),(1669,11745337483),(1672,16979968157),(1673,4722884455656503885871),(1675,64877025058838),(1676,133602408202394),(1677,391843957598208031),(1678,806192165813674015),(1681,6604465833934066016281),(1682,12081004712),(1683,644062579161038879),(1684,16107815023),(1685,16912441440),(1687,126456051982423),(1688,1071952930192629902),(1691,55011437887152251937751071),(1693,963869287847886967),(1694,1085466478256726161),(1695,1080990366620901488),(1696,8929043885775664824492),(1699,1080995317645164591),(1700,131955220668463),(1702,97318457401482),(1703,8855504605810728960144),(1705,9076626847211648532614),(1708,4722915982504236662839),(1712,1085494517279613073),(1714,134702188298408),(1716,65289927079803932852248712),(1717,133054732361806),(1718,62870046285209169762017416),(1720,69517699032671230961770526),(1722,702640713217089569),(1725,138554572234864),(1726,16308936858),(1729,126458199982199),(1730,10470162465),(1731,1080962878159519856),(1733,126456051982432),(1734,13825482830),(1735,98967590600833),(1736,98967926169768),(1737,133053121749022),(1738,126456051982451),(1741,16107184158),(1742,702614320642777113),(1743,106114684649625),(1744,138548666654744),(1747,16912441374),(1750,79173226815504),(1751,9335137996364538454189),(1752,1139544312495120556),(1753,432393396674625562),(1754,783720353943920781),(1755,83569393803297),(1756,131953610121328),(1757,1035927980054863896),(1758,138548129783824),(1759,702645111263338527),(1761,869290946088599585),(1762,106114617376801),(1765,117655663566870),(1766,698092029250625550),(1767,9076766474747310702742),(1768,96218744242310),(1769,8855473083357954695207),(1770,869295894964707473),(1775,869295894763405457),(1777,26296424184570101287297041),(1778,8854869536682631618592),(1779,106114483200145),(1780,9335151511560460353688),(1783,119310770569368),(1786,15503843511),(1788,8523373161384681005198),(1789,16242229367),(1790,131949382230128),(1793,16241836151),(1794,13825409135),(1796,4722915986902551945278),(1797,4353895519991332724758),(1800,1080990362393010288),(1804,7896134305131719491634),(1805,8486466144289054720050),(1806,6715299437806151417880),(1807,914291202865094670),(1810,4353895520541424082966),(1811,2287607951916737413137),(1815,2914878323462559227926),(1817,698092029250625558),(1818,644048833722179606),(1819,644050482989621270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123c335830d0b39 0xe7420d83750c8a 0xd7c25b85db0bb2 0x15c4303860d0bfa) (w 0x10b42f1812d002a 0x146c36f86d70daa 0x115c00b80730026 0x4e00986dd0232)) (q (w 0x181c2fe840d1351 0x5c00980570b8a 0x3040ce4041802a 0x180c5c18935072a) (w 0x211c22784c106b6 0xf24206826f0bda 0x4c02b85c5085a 0x1154039c015002e))) (q (q (w 0x6e40cb40418082 0x31dc2bd819c8173 0x11943eb885d12ba 0x103413780730982) (w 0x15c2e2842d0986 0xca400a80170026 0x15345d640418082 0x311c0c3823481cf)) (q (w 0x3b617d887681d3 0x157c11a8453021e 0x187c5d3830309c2 0x168413784c100e6) (w 0x15c2e2840d0b26 0x10b400a80170026 0x4ec21386f280e7 0x1ca418286d5027a)))) (q (q (q (w 0x106020801700e6 0x1ba43b9837d0f5d 0x30cc53d8a830122 0x9bc26080730ea2) (w 0x15c2e2812d0c1a 0x10400a80170026 0xc6fc88b8802f 0xf0c269865d06c2)) (q (w 0x5e27980168083 0x276a039c9fb156d 0x31e208ccc290982 0x32044fd8119113a) (w 0x4b639789b71552 0x5e63978c811139 0x2aa44db811900e5 0x4b439780690c56))) (q (q (w 0x201c5c0406982f2 0x46667086ea80e7 0x4b637085bd0db5 0x5e607c80f70345) (w 0x1a92143c54d197d 0xf2146c1751b3a 0xc3645680690bea 0xea192c94d0e11)) (q (w 0xd6e09281230316 0x165a1b8c18710ad 0xdd62e284110502 0xdf63c48d590e61) (w 0x1b021cac0df1959 0x1d421cec15d0296 0x146c37443c989a2 0x17dc4b2833487cb))))) (q (q (q (q (w 0x106e3e88c0087f7 0x14741f9837907f1 0x1e321fcc5690ada 0x1a401e442797b6) (w 0x3bc3f3442d915a 0x121e3eb8d68886b 0x122e396860b0d41 0x123e37280790edd)) (q (w 0x3fa252c24f1119 0x8ba265c4c10b1a 0x311c6c2422f8cea 0x13861cb893289b3) (w 0x1b82271c6391701 0x32b228dc73501d6 0x1f04376452380ee 0x1c744954425884a))) (q (q (w 0x2f0c28d454f82ba 0x7f421984311242 0x13e41c5451b8862 0x1a5c17286e88717) (w 0x4022a8c2cb1486 0x15141aa82d114b2 0x153e2a78aba8203 0x154e123824d1385)) (q (w 0x5438e846b0d81 0x1c52235cda702ba 0x5742358557994a 0x155e0ae855688d7) (w 0x1566067849916c1 0x166416585bf0369 0x1b845cd89b10da6 0x2a8c47786e51792)))) (q (q (q (w 0x152c03f8be90372 0x2f9c329861d0a8e 0x22543608d0b0ab2 0x69c2ab80350aa6) (w 0x154c2ab8d9f02ba 0x38c37141b5834e 0x26b42b4c6e5023a 0x69c17781e910d6)) (q (w 0x2e142b4456b8dd6 0x215404f82fd0dc2 0x10d409482090db6 0x1bac08e856b0fce) (w 0x4c40048895006a 0x57438e86c1019e 0xc1a04fc0830db2 0x27c3294569844a))) (q (q (w 0x52204fc07f00f6 0x4c406781db0632 0xd40588be7045a 0x33c05c43198aa6) (w 0xe042b581291362 0x151c2a683f70692 0x2a41d580590632 0x11ac360809f0162)) (q (w 0x154c38e8035036a 0x1a44d7409f82ba 0x6d608e8b808173 0x1b0218cc0151701) (w 0x27a1fbc15d194a 0x2e0204fc5570352 0x47413a82791b26 0x32944508af1112a)))))) (q (q (q (q (q (w 0x11ae1fb8da702ba 0x18c13b8aef10b1 0x51418289090292 0x11ac2a382550272) (w 0x342c2ab815d01aa 0x2714292446b87ee 0x184105882f1322 0x11ac2a989c303e6)) (q (w 0xfdc04f815d1a16 0x1496067885a88d7 0x1b9c2b5c015122d 0x228437481391a32) (w 0x329412a8895023a 0x2f241498af08af3 0x3264081457d8356 0x1ed467b8aa30ab2))) (q (q (w 0x2b2c31d83f3006e 0x126e2a380d50936 0x169432983f31545 0x2a8424d85f516c2) (w 0x3542bc857d0a8e 0xb458e449b9a16 0x270c417865300fe 0x11ac685849b0aa6)) (q (w 0x5742ab809f07ee 0x10444fe8c22813f 0x1b821fbc5c504fe 0xa54090446b8956) (w 0x1fac36d449b824e 0x201a2a9c0770d2e 0x155e2d68dfb175e 0xc1418382790469)))) (q (q (q (w 0x15d62ba84328ab3 0x15e600a8279002d 0x15f613f80c10c95 0x1cc22c0cbc50e6d) (w 0x3cc37945859b66 0x115c219459781de 0x10342e28ac68867 0x6cc29f84d68b3b)) (q (w 0xfc44a831889af 0x1d2429f85c50b5a 0x2f9440b45d18b92 0x5c00a857915d2) (w 0x175645f8d31045a 0x1d1403485b30ea1 0x14bc3a545db80d2 0x179622b8c4a8bc3))) (q (q (w 0x17c62a485cb0cc9 0xb24262801509c6 0xecc22e86f30bb6 0xcba271c069112a) (w 0x19ec484813902ee 0x8c403488950596 0x1f743d04177845a 0x1f7435445db8d4e)) (q (w 0x30dc2ed84a90f52 0x3c401383d7071e 0x225422e8275057e 0x8c446d81ed00d2) (w 0x17c42a68087045a 0x70c1d982c9098a 0xaac127868484eb 0x1a444a845d04ea))))) (q (q (q (q (w 0x21c11688db03e6 0x13142f880150a9a 0xe6c0e183b30592 0x1a444a845d02ee) (w 0x542a680870386 0xecc16484c50be2 0x542f8880082ef 0xb240348895098a)) (q (w 0x117427181770122 0x107409041778766 0x11741f886848387 0x17c400a8069112a) (w 0x9d61d982c9098a 0x20521cdcd4d11a5 0x15141ea8029158a 0x204034889508ba))) (q (q (w 0xb2400a84c50be2 0x225422e86850766 0x232413a801500d2 0xecc16484c50be2) (w 0x5dc6fa88c884eb 0xc1d982c904ea 0x115c2184177800a 0x1a3403786e484eb)) (q (w 0x10c60aa86e687af 0x12a635781690dd1 0x2fc41d08ab30f9d 0xe8626888950476) (w 0x134637281710f19 0x7c48043a18742 0x17c61d982c88bb7 0x82e19782310415)))) (q (q (q (w 0x70a2fcc0f91519 0xcc1c641c38846 0x9f400b438d86b2 0x8ec61e4603802a) (w 0x184607c898a8c1f 0x1ea22f8c5f10029 0x21464a46238c56 0x8cc4b846278006)) (q (w 0x18b651f8a148c53 0x15c2dd8bad0085 0x18c62a1829d0b82 0xf0c56880251519) (w 0xa74407463589a6 0x112c51046318c62 0x1062a480408897 0x18fe2a3809b144d))) (q (q (w 0x1cc435288710f21 0x19960b68cda8c93 0x22b2335c2db1a45 0xa2e145866f8d7e) (w 0x19d6391853b0f4d 0x19d4145c0150515 0x564590879e8ceb 0x1bc034873b0cde)) (q (w 0xe3c4f7467b847a 0x1dc43c785350902 0x31c37387230cf6 0x24044868f0196) (w 0xc62342c15d000a 0x1a8e3378043082e 0x1aee3c787710a82 0x56235fc2db0f65))))))) (q (q (q (q (q (q (w 0x1be428346cd8cde 0x11fc15c450784ee 0x1e3c20b850714be 0x1a143d686bb002a) (w 0x1a439d866f0086 0x14004808904d6 0x1ab215cc7230dce 0xcec16582e3128a)) (q (w 0x19ec3d686f91136 0x41c034873b0086 0x141e07483068677 0x5840b386c90d5a) (w 0x1a41ca873a8cf7 0x48c1c48b388d0b 0x541894123823e 0xb8c44d87b30f5a))) (q (q (w 0x19ec34286ad0246 0xae419d87710a82 0x19bc021868f0112 0x14373826b0e46) (w 0x9dc06180c70012 0x2d6c1714089817e 0x377c1ee41238316 0xa92091c18b0246)) (q (w 0x1afc06f866f0086 0x2fc04481230d5a 0x1a439d80c304ee 0x7ea044c6e704d6) (w 0x564037868f04c6 0x57406f866f0086 0x1c8c3738337066a 0x224141828f0e76)))) (q (q (q (w 0x105c3c7412380d2 0x90a091c0150246 0x41c36641fb88ae 0x241454c87708487) (w 0x14d429f85410f5a 0x10c12180eb1702 0x105c034873b0cde 0x54373868f00de)) (q (w 0x1ab43c783370316 0xa0c14787230246 0xcda044c0690112 0x48e0c58b5b05c6) (w 0x1a3a0b0c1610f91 0x1c8c33781610246 0x311c0748b0c8247 0x48e03481230d92))) (q (q (w 0x48a074c0e90601 0x48e373808909e6 0x1b9a0b0c0890609 0x1b240b0812b1556) (w 0x1a439d866f15e2 0x22609186ad0112 0x186a091cc290abd 0x387c24041618302)) (q (w 0x19d2121cdcd0303 0x187a044c089112a 0x2b1215cc56509ba 0x93c11f42e38a8e) (w 0x1eb211fc5010376 0x14bc2ed84ef0aca 0x1e9c2628cfb114e 0x2245f58025004e))))) (q (q (q (q (w 0x19bc09584308603 0x7dc18380dd020e 0xbb432b43138112 0xc02176c0890626) (w 0xa2c180c2ed0a5a 0xc4e24487ac8517 0xcee0448beb04a6 0xa2c19d85470625)) (q (w 0xc0440182ed0112 0x10e3378043002a 0x2544297823f0f59 0x7cc26287a719f6) (w 0x2542145c0890a96 0x14bc3d6823f0492 0x152c26287a719f6 0x55c37342ed8112))) (q (q (w 0x552180c66f00da 0xc06180866f08fe 0x195a189c2ef0a41 0x229c145819304ee) (w 0x2244148307060a 0x1cec189836c8517 0x37407080eb0d5a 0x61c38e43138112)) (q (w 0x8b426f83d48677 0x1540a843898ada 0x1a8c1458cfa80ab 0xf7645386a28517) (w 0x31c32583010e75 0x41c0c986570182 0xa2c28c812b0dce 0xf7404486a30a5a)))) (q (q (q (w 0x12b20c9c6a319f6 0x9dc32b83650572 0xc1c10d8219060a 0x33ec29680891476) (w 0x1eb40c988a705da 0xa2e35187a70a5e 0x87e0d8821f09a5 0xc4c0aa812b0515)) (q (w 0x19bc021821f0f02 0x131437381070112 0x229c17681ab19f6 0x10e3c786a30326) (w 0x1c42044c5470711 0x389a083c0690ff2 0x64e01f867f02ce 0x10a10fc0691bd1))) (q (q (w 0xd24080428b8ad6 0xae64ba80428203 0x1aa2176c52f0d51 0x10c462859b0a2a) (w 0xc4e19489068603 0x10a1c4cdb70d49 0x18ac35743dd84de 0xa5c12e89f4882f)) (q (w 0x2cb419c85f50863 0xce223fc15d0932 0x1a5c0ae83370862 0x10c635283890d3e) (w 0xc0420682790b25 0x1abc56986ab0d62 0x231446143018906 0x2a5c2e285c91b8a)))))) (q (q (q (q (q (w 0x1a94358862502ba 0x1a7c034869d0b6a 0x2a5c4e844898712 0x1a742da815d0d62) (w 0x1a7c23f88c500d2 0x301226fc6a50712 0x122418084df081a 0x1a9434b847f0d5e)) (q (w 0x2b4c35582ed0862 0x26bc1c4869f02ba 0xe2434f815d00d2 0xbb635281751576) (w 0x12ec11f88e10045 0x152c262831105f2 0x212c0ab81fc8603 0xb441fc889709ce))) (q (q (w 0xbe40f4856d07b2 0x1dc27282970b3e 0x1a45d680a100ae 0x1b419a833902ba) (w 0x7f655082ff0256 0x1b419c815d02a5 0x54e03480770256 0x54c4508d9b0369)) (q (w 0xbfc00b8069101a 0x54e5d681fd1542 0x6d65e485830c3d 0x38740da80a11579) (w 0x5745d6805704d6 0x1a419a82cb0672 0x1b4c08e82a4836b 0x54c182826b036a)))) (q (q (q (w 0x10ac40682cb00da 0x2eb40348077066a 0x34942d084e4823b 0x54e49881db05fe) (w 0x2a840a9811d0459 0x1ba208ec3350856 0x15c1a881538aa6 0x2514558867c836b)) (q (w 0x386c70c807f036a 0x9ac40b80771c3a 0x15a4181812b0096 0x15340ae8057044a) (w 0xda20dac54b1b06 0x17dc0158529068e 0xbfc06481bf0342 0x2af2064cc671a4a))) (q (q (w 0x386c4a28c1705ce 0x1dc6c180571c3a 0x19f4038872c837f 0x15c0df8d1b03fb) (w 0x29dc0a9806902ba 0x205c015834f06d2 0x23c064830504d6 0x1a46c183390596)) (q (w 0x34940f381db10ca 0x7dc19a861d18ce 0x34940ed81b5044e 0xce419a82cb10ca) (w 0x187463385470a9a 0x326034854b1356 0x54e23885890be9 0x19a0dacb770bed))))) (q (q (q (q (w 0x4f40da85ef092a 0xb4c0c381530b1e 0x7cc183830305f6 0x18742a689ab0192) (w 0x19e19c833500d2 0x19c21588650239 0x36c46924067866a 0x19c129824b048a)) (q (w 0x326502867c80cf 0x26620a9c2531791 0x2e0422e81c914ae 0x33fc241815d00d2) (w 0x6d6034805700ce 0x72432680c91331 0xfec34d40c99702 0x1a0c44981b50192))) (q (q (w 0x1a402b806719fe 0x2f7c198815d04a2 0x94c6948293002e 0x131c1258d2502a6) (w 0x54c4ee821b0432 0x326129824b1a4a 0x5040c687bd1889 0xc0448482970bea)) (q (w 0x1a43bd88650672 0x54e03380c9066a 0x1dec0a985cf17fd 0x19c03480c9066a) (w 0x3240f989188193 0x1a92033c06900ce 0x6ac5ca40c9882e 0x31420a9c0691232)))) (q (q (q (w 0x2e20dac06903fe 0x353c62841bf8356 0x76e0d380690bee 0x1e420f3c2030b09) (w 0x80e374869102de 0xb4e3ff8d1b0e61 0x1b743f18457095d 0x16640f3820305a6)) (q (w 0x203444985f304d6 0x81c09584830606 0x2d6c42182350596 0xcdc19c889b0ab2) (w 0x1a40a981ab00ae 0x8d64e4815682a7 0x54c0ae81e700ad 0x79e034880d0596))) (q (q (w 0x2f43988d1b0db9 0x79c095830504d6 0x1a440682cb00ae 0x4ac1af8584817b) (w 0x20ac2418893060e 0x2f42cc85f5163e 0x54c0ae806900ae 0x1a440758e26817b)) (q (w 0x15c05e873d0dd2 0x19c034887f0122 0x2f60a9818b02ba 0x224c34884a10f21) (w 0x8d633c823483cf 0x1f8c25a42d380d2 0x120c44982d30dba 0x81c18385f70256)))))))) (q (q (q (q (q (q (q (w 0x2f419a861503fe 0x21fc0a9815d0316 0x2f6033806900ae 0x185412b8c8f03b5) (w 0xc1c0df8067066a 0x2f417d80bd036a 0x132437040bd80d2 0x54e34b86d30dd2)) (q (w 0x1a419b8309135d 0x9e427241b580ce 0x1fbc32441bf8b42 0x120c2d385f683b7) (w 0x30845e481ad0966 0x2f444981b502ba 0x15c033809103b6 0x160c2e741ad80d2))) (q (q (w 0x54c0d68b7e83ff 0x2440da815d00ee 0x6b6034805700ce 0x11745dc84a3177d) (w 0x30840338069035a 0x1da0d6c1b502ba 0x237c39842d380d2 0x24440687910fde)) (q (w 0x19c03481ad0142 0x132404842e785a6 0x1a402b81ad0142 0xc2469242f980ce) (w 0x98c671833503d2 0x1a4417c868885f7 0x6b405e806705f6 0x278c438877285f3)))) (q (q (q (w 0x6b4050809105f2 0xbe6033806900ae 0x5641b4c9110dd1 0x1bc1b443898366) (w 0x1b821b4c1b30712 0x203417c83691bc6 0x6b4050809102ba 0x19c0348057036a)) (q (w 0x11ac04842f985a6 0x57440682f91c4a 0x30840da81ad0142 0xb4c033806900ae) (w 0x17d424184b085f3 0x157c608858307b2 0x349412f833503d2 0x1a454c85cf037e))) (q (q (w 0x1a840f4c0bd00ce 0xb4c0ae880d1c4a 0x6b417c86a705ce 0x1a402b8c21036a) (w 0x29840f4872c85f3 0xb4c17382f90e6a 0x30840da815d035a 0x6b6034880d00ae)) (q (w 0x19f40bf80b70da5 0x1a422e869d00ce 0x5fe25f855e816f 0xbec0d68a7b0b86) (w 0x19c05e872d016e 0x1dc034873100d2 0x36fc65640b780d2 0x13b403b86d30e62))))) (q (q (q (q (w 0x19c034870f016e 0xb2c48a855e816f 0x1a443f825d066a 0x34940df817e835b) (w 0x203405b8077035a 0x6d605e806900ce 0x6d413183090669 0x19c03b81ad1a4a)) (q (w 0x2dc034880d017a 0x6d62ba8c00835b 0x6b603381ad1219 0x1b720f4c28d0cf1) (w 0x1dc0f486e9036a 0x2dc40680571a22 0x6fc02182cb152e 0x26bc61089090256))) (q (q (w 0x19c0d6833700d2 0x23744b38214816f 0x99c0e58c451022 0x6bc50f81d91a4a) (w 0x8c4034887f0122 0x219419b818b066a 0x6b605b8067017a 0xd6a0dac2391889)) (q (w 0x6d4429837b084a 0xa44144856109de 0x173c2af82ff129a 0x1a412f8d25037e) (w 0x219430f81ad066a 0x6b605b8067017a 0x170c2af81ff1791 0x2f4034861f02fe)))) (q (q (q (w 0x13120d6c1ad00ce 0x6b630f81ad17ae 0x1b9436e8c0f0a4d 0x1a1c037819e836b) (w 0x8d40da419f8fde 0x15c19b815d00d2 0x62c095806910fe 0x2dc4328067066e)) (q (w 0xbfc14441b5817a 0x97c2ad8d250abe 0x219419a81ad036a 0x6b605b8067017a) (w 0x15240dac5e70551 0x1704075887911ba 0xedc39c41cb8cfa 0x1a40e582f701d6))) (q (q (w 0x23742a486e08397 0x72c36982130586 0x520e5c0690a5a 0xb0c37081e994aa) (w 0x1b7429a862f1702 0x7b403486d30dca 0x7fe30f85ad060e 0x3ac0da8a5502fd)) (q (w 0x24403483b70cfa 0xc14135830703da 0x2a2a0bfc61f0b5a 0x1a40bf873907ae) (w 0x2440e581ff0122 0x9ac18381ed0462 0x6fc1f1417f860a 0x6b4183817f18f6)))))) (q (q (q (q (q (w 0xcd419b815d0316 0x2f405b887f10ca 0x2de034805700ce 0xce45cf81e11a49) (w 0x224c44a889b066e 0x8f459840bd83da 0x5fe03787b10f46 0xc1a0d6ca830085)) (q (w 0x2f40ae86051c66 0x1a444c41b583da 0x7401d41bf912a 0xee226812506f6) (w 0x50428e818d0fae 0xc945ce82890522 0xcd412f82631a4a 0x225418383030c2a))) (q (q (w 0x72e48f88bc8283 0x50416582af1506 0x17fc447830304d6 0x3ac02b80dd0c0a) (w 0x2f444981bf036a 0x224444a806903da 0x506311878a817b 0x8c430286010421)) (q (w 0x13145e88b00836b 0x150c2e481bf975a 0x8340da81b3117a 0x2f4447889904be) (w 0x6d6149889500d2 0x1a444c80eb1121 0x1a40da8057112a 0x225412f82591b1e)))) (q (q (q (w 0x18142ff82a8836b 0x225405b888e83ff 0xa4c03481be8423 0x225412f82591b1e) (w 0x22f410885430b92 0x22640da81ff0366 0x9ac1068069111e 0x35020dac893112a)) (q (w 0xa3c44a80690622 0x17fc2a181ca837f 0x225403488990c0a 0x15c68d88908397) (w 0x22640df81cb175a 0xb2c135820d00d2 0x224c0da8895066a 0x180410b41b5911e))) (q (q (w 0x180441d41bf8c0a 0x16942fa41cb8c0a 0x147c28e8d8f069a 0x84625e804283ff) (w 0x1814300883b1179 0x84e0348899017a 0x6d410685710245 0x2eb405b4123911e)) (q (w 0x36342a281b5912a 0x48e0918043111e 0x224210ac4fb1179 0xe54448421780f2) (w 0xcd40ae82f30192 0x226412f81230672 0x7fa064c89500d2 0x6fa0ffcbef10ba))))) (q (q (q (q (w 0x22f452684dd035e 0x8342b881cb098a 0x7fc1bc80691132 0x223c0648895017a) (w 0x295425388bc837f 0x6fc0218c2d00ae 0x48c1ec81ff00d2 0x72e44780c9112a)) (q (w 0x30b44488d0100ad 0xce40df815d0086 0x26e41c181cb0aba 0x226409181ff07ea) (w 0x223c44a80c900d2 0x72e1098894837f 0x180427f84490ad9 0x150c0df80bd0c0a))) (q (q (w 0x7fc44740bd8396 0x48c10b80bd0192 0x32652a8042817b 0x33aa05ec0bd1125) (w 0x24444982530a8e 0x48e44a8605017a 0xce442e8d6117ed 0x147c6c7809b04a6)) (q (w 0x2f404888950246 0xa5c2fa88930c0a 0x48c28f8d8f1112 0x181405e8091112a) (w 0x13ec02141bf9126 0x22f455781ed036a 0x1a430085fd037e 0x151c44a82530282)))) (q (q (q (w 0x144c30280bd0122 0x8520dfc8930246 0x6d40f680430602 0x6fc0d486951726) (w 0x22240a081230a26 0x18042fe88930a8e 0x181405e809100d2 0x15fc02140bd912a)) (q (w 0x2f605e888e8247 0x29d20a0cc330085 0x14c15841b5817a 0x6fe3fd83610cda) (w 0x14dc13782110a21 0xbfc3d484c1002e 0x26341c787a103da 0x38220e5c363010e))) (q (q (w 0xecc22e87a9002a 0x15340438a8d0b8a 0x72c46d8025017a 0x2e020e5c80f0f42) (w 0x17342fc41ed817a 0x153404381cb03ff 0x1b2c0b287908397 0x84e07587e08423)) (q (w 0xd2c3c182110235 0x19b40df86e9026a 0x46a0dfc12b0482 0x10bc4bd866d02ee) (w 0x46e0df854d0256 0xb240218b2f0f51 0x1e841d9845d0c4e 0x46c3c14215817a))))))) (q (q (q (q (q (q (w 0x6fc10a866d0396 0x1b40ac86e88237 0x1ea20dfc3b308ba 0x6fa10ac7a10a6e) (w 0x8a45e7875102da 0x21c336813b0a9a 0x20c34886e90636 0x14c418c41bf92c2)) (q (w 0x261c1d9845d0f42 0x1534114824f0f5e 0xc6c043866d0276 0x1e0a10bc0bd12c2) (w 0xc2c07580cb13ca 0x37410b836d0e7a 0x1ba42a68b93037e 0x2584043866d0276))) (q (q (w 0x26543eb41bf8636 0x37c3c186af024a 0xaa405f80cb01d6 0x1174185826b00b6) (w 0x1ba42a68b930766 0x19b409d81dd035e 0x1cf418d8961010e 0x46a092c1bf036e)) (q (w 0x250c08d41b78422 0x1d441288690837f 0x47c35784a902ce 0x342c33680250036) (w 0xa440df815d0422 0x2a940928c79051e 0x15341838303045e 0x5b408d401b9286)))) (q (q (q (w 0x10ac12387510d22 0x250c1838aa50036 0x306200dc6e90a9a 0x46e27583d50aca) (w 0x4964dd88a51bf5 0x239408d87d70995 0x28e40d8830b01f6 0x4943138e03101a)) (q (w 0x2418d8085050e 0x6c2d6854d0006 0x9044c3866c8237 0x46c00d880f1c06) (w 0x71432c866c82cf 0x4946768dfb010e 0x6c08d81671376 0x9040e588068237))) (q (q (w 0x4d40db86e8824b 0x46c09d81250cda 0x3dc2ab401b8036 0x201c13e8bb30cda) (w 0x19b208dc80f1bf6 0x1eba092c57d1406 0xb2c45586910cca 0x193c5d9807f0dd2)) (q (w 0x49467686590cda 0x71408382290462 0x184c2d6820d114a 0x6c09e811b0a96) (w 0x41c6198e02820f 0xc1c00d813d0236 0x22b4034873c820f 0x205c00a411b8c9a))))) (q (q (q (q (w 0x4960048005002e 0x1e0c0b3cc1f0085 0x4ec518840f0826 0x381408d87a90012) (w 0x1ec33641b7817a 0x2ed4045407b80fe 0x2f8a0dfc59d081a 0x7dc11281990436)) (q (w 0x13142d681071bf6 0x46c0df80151702 0x2f40db807b1c0a 0x46c0b387a8820f) (w 0x2f408387831c0a 0x3ac549873c82cf 0x1e0c0b38dcd13e2 0x1ec3488203020e))) (q (q (w 0x1ba408d806d036e 0x1964701407b8ee6 0x1fe4403410799da 0x88408380e7101a) (w 0x214043866d0036 0x13cc4a0410780f6 0x1ba4164873d01d6 0x39c3c182810766)) (q (w 0x214043866d00da 0xba4427416780f6 0x1abc13d82bf05de 0x37407580e10e7a) (w 0x134c70487a081c3 0x46c3d480e10f06 0x6c11081f30dd2 0x214043866d024a)))) (q (q (q (w 0x59c262810700f6 0xce43a840e1817a 0x3840ac815d02da 0x6c041821b0d22) (w 0x1b408d86e900f6 0x1ee05e82dc8037 0x3863ba85df0ed9 0x3174083c5df0f35)) (q (w 0x270a08dc0e106a2 0x5a43394167962e 0x5b434b41b78cee 0x1ca0b6c1b702fa) (w 0x25dc3494073817a 0x6de05e886c82fb 0x10a0dfc40d0085 0x171402141c58b8e))) (q (q (w 0x77613c80428397 0x10a108c5a30085 0x15c42d442178b2a 0x89640b80428443) (w 0x10a11ac5710989 0x1634021423d8b0e 0x9be05e832e84cf 0x12da13cc5710505)) (q (w 0x2f42594283817a 0xa262cf8042850f 0x175a149c0bd0bb1 0x101402142bf817a) (w 0xb4e20480428587 0x10a16ec5710829 0x104402142e78826 0xbbe2c5804285d3)))))) (q (q (q (q (q (w 0x12d217bc5890085 0x170c02142f9817a 0xc062b885ce85f7 0x10a13ec27d0085) (w 0x9fc02142818502 0xc2605e832a84ff 0x24f2188c5711109 0x191c02143198ae2)) (q (w 0xc9605e8a648637 0x10a195c9b30085 0x2704021432f95ba 0xd6e527804286a3) (w 0x10a1b4c8470085 0x2c94021436d968e 0xdee405804286f3 0x296a1a9c3530085))) (q (q (w 0x208c0214389817a 0xf8e5b68042876f 0x2cba1fcc0bd17e1 0x2d7c02143fb817a) (w 0x10265368042880b 0x10a206c5ed0085 0x15c4614441188be 0x10562b88c8a8827)) (q (w 0x10a20bc5710975 0x28340214425975a 0x10c630c8042885f 0x10a224cc2d0085) (w 0x319c021445f937a 0x11c65fe804288d7 0x344a23fccbb0085 0x2f448d4489817a)))) (q (q (q (w 0x12a62b88cec8943 0x27a2257c0bd193d 0x15c46fd44b1817a 0x12d62b88d6a8967) (w 0x10a190c0bd0641 0x2f400044b7955a 0x12ee2b980428003 0x10a25fc5711c05)) (q (w 0x2f4649429f853e 0x131e4108042898b 0x2ae2264cd190085 0x15c415744cb8ae2) (w 0xbf605e82fc855f 0x10a26fca930085 0x2f406942a38546 0xd7e05e835e81a7))) (q (q (w 0x10a1b9c57106e5 0x39c02142c98592 0x13962b8859081cf 0x52017c02f0085) (w 0x11cc02140158ae2 0x13b62ac804288e7 0xdf2279c0bd1501 0xfdc021437d817a)) (q (w 0xdd61ba804287ef 0x10a27dcd7d0085 0x2f40b0450196a2 0x7be05e81ee82c3) (w 0x1352288c0bd1185 0x2f431444d5817a 0x14664df80428a2b 0x82a28ec0bd124d))))) (q (q (q (q (w 0x18b4021420b817a 0x149e2ce80428a43 0x2f62b880bd0515 0x10a145c5710ef5) (w 0x24bc3c44043823a 0x14a62db81ec823b 0x7b401fc31d007d 0x14c60d38874863b)) (q (w 0x154e2028dd1060d 0x7b22abc01503d9 0x6fc51845598b76 0xafe2cd82be8ab7) (w 0x7b22aec54b146d 0x14ec0484561897e 0x1b448145658c2e 0x15ae40481ec8ad3))) (q (q (w 0x1b8a2b6c483050d 0x7b22b8c6c502ca 0x23440f64573941e 0x15f622a856c8aeb) (w 0x1ae43988b570e62 0x160e14387308aff 0x161e01e80b71159 0x267439a85c90ab9)) (q (w 0xcd4118821b0432 0x144c4ee8297046a 0x22b418685f70632 0x21fc01e80a10392) (w 0xf639e85870afe 0x12fc01e8a0f0aad 0x7265078560807b 0x72210cc3471bdd)))) (q (q (q (w 0xbe210dc015152e 0xc361ec82978906 0xc6626381bf0c79 0x1cc2289cde716e1) (w 0x30fa2aec6b916ae 0x15745a98729188e 0x15fe5a987288ac3 0x2c22c4c0d5187e)) (q (w 0x15fa2b0c15d0ac2 0x2942bfc15d0666 0x4a43e080a6814b 0x2a42c4855d02ba) (w 0x15740ae8561014a 0x29e531855c814b 0x1ca4053809d0665 0x7c37880c116a6))) (q (q (w 0x276052815d023e 0x12c081821b0571 0x7c04e8009009e 0x2940ae8129023e) (w 0x15fc2c4855c813b 0x2d4c3948513013a 0x2be42ae409d8aba 0xcca052c09d006e)) (q (w 0x57406a8113187e 0x2dc419940a78aba 0x2940a780610146 0x2745a98729014e) (w 0x1b4a04ec55d02ba 0x27433e873102de 0x1a745ae8730813b 0xecc0db409d813a))))))))) (q (q (q (q (q (q (q (q (w 0x29629e81ec8147 0x13b2053c5370e6d 0x11242b340c18312 0x2184105411388e2) (w 0x48c30f420b8e8e 0x48e28f8bbd0be6 0xd7c01f829d0415 0x2df454a894e8417)) (q (w 0x7b45118013035e 0x1a443d485650dd2 0x58c3ed85f30416 0x9246c88205007e) (w 0xa74118825b04b2 0x18c428f81a70356 0x33e20d7c4990906 0x82e3b98691104a))) (q (q (w 0x82c1fa82e10add 0x1e4439287a10ee6 0x151c2a2829d00ae 0x82e28f8ad90a86) (w 0x1fbc0f689570025 0xb8601f829d10c2 0x1264241872106bd 0x82c05b87db05c2)) (q (w 0x2b6429685470a86 0x18c414e8057035e 0x6be42e851f06b6 0x24dc0cd82cf0989) (w 0x36441838163027a 0xfc3ed823104b6 0x36bc2b785450a8e 0x44c1ee8acd0186)))) (q (q (q (w 0x6fc58d84710892 0x217409181af0396 0x147c0d381ab053a 0x104c56784950932) (w 0x44e4ac80568187 0x7b2091c53f03d9 0x7cc55741af8aca 0x96e0d385470417)) (q (w 0x1e22170c32303d9 0xb409443339566 0xbcc005435b8876 0x5bc00743f585e2) (w 0x15944834413907e 0x131638e89c288e3 0xcdc0f082950015 0x5d436e42958672))) (q (q (w 0x14f604e856c8a27 0x19f42aecd3d0159 0x15861ef83e10e72 0x187c5a0887f02a9) (w 0xda406e809d0432 0xf8c07986d30256 0x6fc229847b027a 0x11542c145678396)) (q (w 0x27409e83e3081a 0x14f22b7c4830396 0x14f6398840d08aa 0x1bc42bfc431060d) (w 0x15bc1ee82810a7a 0xe942b083248a7b 0x1fc41a6872d0e62 0xd8c00e845506f2))))) (q (q (q (q (w 0xf8c293840d06ba 0x131c23d8567027a 0x2741ee83530a7a 0x552192c1bf0396) (w 0x50443f4379813a 0xd9c22980dd06f2 0x4ac19281cb0982 0xde60df86d308f6)) (q (w 0x14c1bc847f0de1 0x14e0df84c708f6 0x120c22a809d0b05 0x196c212405380a6) (w 0x14e192805306d2 0xc962708b4d0de1 0x17da1b4c5dd0391 0x284216849906e6))) (q (q (w 0x72600a81c9007a 0x15c2dc8ca30ae5 0xc921bcc70f002a 0x1cb433e839111d6) (w 0xa0c25183e707b2 0x27422a82b50e72 0x1cfc24e83470e62 0xc961bc81c9007a)) (q (w 0xc92020c0411b29 0x1bc2192c87f06d2 0x2a8c1b4c133026e 0x19f412a8185022a) (w 0x120c25183e10e72 0x27414183d9050e 0x10fc23c411588aa 0xf3c1e983690872)))) (q (q (q (w 0x43c2a68391058a 0xf408a821b0e5a 0x72410c8985064a 0xa0c1ec82870906) (w 0xf63988455013a 0x52414880bf04f1 0x166c14940bf860a 0xc408f410f88ae)) (q (w 0x4562a584ce8063 0x7b208fc53703d9 0x122404841c98bbe 0xa462d781ec8437) (w 0xa4e45680690b0d 0xb22162c8e9107d 0x1b8a0dbc1b711fe 0x6de0db83258aca))) (q (q (w 0x6dc51581610dd1 0x19dc03486d50be2 0x11740628c6f0122 0x25bc16441618766) (w 0x7c40f641b78766 0xecc22e85f103e3 0xd2c02a412d825a 0x31463788a50412)) (q (w 0x3f202ac12d0a92 0x31402a80fd82ee 0x4b62f880a280ab 0x11740f680550649) (w 0x15643385f10766 0xe4c0de42098806 0xe5c329434b8202 0x154062843d04c2)))))) (q (q (q (q (q (w 0x5844bc832086d3 0xda4104834b0dba 0x31421e82610ca6 0xf420b0c055088a) (w 0x5841a5c07d0fea 0x1114329820906d2 0x31402a843d04c2 0x1d1c1f5897680ab)) (q (w 0xc843c9878b0f1a 0x244210841f0bea 0x25e44c683d90fea 0xecc22e8b1307a2) (w 0x1a620b0c26100d2 0x1b403e86f30c82 0x3741d9845d02c2 0x10f41308069018a))) (q (q (w 0x9a4114407d81ea 0x1adc0cc81a102f2 0x1a4062854d010a 0x21e20b0c43d04c2) (w 0x6f40b080911256 0x1a406e83b308ba 0x586036805500fa 0x5640ae814702c5)) (q (w 0xecc22e804b008a 0x15403e806901ba 0x58420f842300da 0x1bcc0b687e0808b) (w 0x31406e806d008a 0x3d421e826100d2 0x3a022c05500fa 0x3e03486f31796)))) (q (q (q (w 0x2f2c33982e50d21 0xecc22e816d04de 0xec407a805501ba 0x64c34f416180d2) (w 0x2c4c4c6809102c2 0xecc22e807d008a 0x3d402a806901ba 0x3e1cb800e808b)) (q (w 0xecc22e854d0122 0x984007804480fb 0x3740628055087a 0x3c4b68090801f) (w 0x11403e83b308ba 0x31402a843d04c2 0x1f84379400f81ba 0x24ac007806d009e))) (q (q (w 0x15403480c501ba 0x3e022843d04c2 0xb0c11185b703dd 0xefc3fa83f10122) (w 0x17c41d9845d07aa 0x10f413083ed0caa 0x2f6c111407d818a 0x1f42a685450122)) (q (w 0x1bcc34c81691c6e 0x31406e83b308ba 0x10f4130805500d2 0xe5c165800f01ea) (w 0xe5c022400f808a 0x984223800f1aa6 0x3f2007c0c5087a 0x48a022c00f018a))))) (q (q (q (q (w 0x16f42f883b308ba 0x38d41df407d8caa 0x24207ec3b308ba 0x3c43fb80fd00fa) (w 0x3741d9845d008a 0x1ca022c055018a 0xecc22e80450a5a 0xd32022c00f0be2)) (q (w 0x239411a89d305a6 0x7c2a484f50bb6 0x172c27a819d00e7 0x1adc06280450a92) (w 0x1c54078883e808b 0x314271804502e2 0x6dc007805500d2 0x11140db400f801e))) (q (q (w 0xf5c0ac4045801e 0x68469d843680ab 0x10040d281a3106e 0x11140138045069e) (w 0x3e06e80c5001e 0x15d2022c55705a5 0x360c051407d9856 0x5f41eb40a3802a)) (q (w 0x7b2078c15900de 0x5fc34940fd9b4e 0x1e6c15987a48247 0x3f407887370d16) (w 0x24ac40480910762 0x58600b81ec81e3 0x360c22e861f05de 0xecc16982d11012)))) (q (q (q (w 0x3c06281030bb6 0x23645ff821a82c7 0x11740b182dd0602 0x40c2ed80570766) (w 0x1e2a0b1c00f018a 0x58c0b6c7a90866 0x360c02b840101ba 0x20240224163801e)) (q (w 0x360c0b183f10fea 0x40c2ed83b308ba 0x30620b1c00f018a 0xecc22e83f100fa) (w 0x6ba03ec0150b5a 0x5b403e83ff15ea 0x16b402b83b308ba 0x137417d80150706))) (q (q (w 0x176c472816300e6 0x9c012840101ba 0x3c0628103003e 0x1ce20f8148804b) (w 0x1ce03982dd09d9 0x1ca03ec10905b1 0x24ac6c2807d0272 0x57400780c5011e)) (q (w 0x117402287f480e7 0xd6c13240458766 0x107421181098252 0x37403a810882c7) (w 0x640ae80570802 0x1d60628103011e 0x42c00381e50719 0x58c1a6807501aa))))))) (q (q (q (q (q (q (w 0x2c41c88c85040a 0x1cc02283d10156 0x64001808f02ba 0x314081801f004e) (w 0x360c2a685450a5a 0x1ce00780250a92 0xf441cd8475060d 0x64022854d0006)) (q (w 0x314081801f004e 0x942a48d830a5a 0x6cc6684019801e 0x11639b868b0f36) (w 0xf9c02285df0d25 0xbdc2fa80f100aa 0x2440cf81ed002e 0x14b423783b308ba))) (q (q (w 0x1d62a2854d0a92 0x5c17b82970be9 0xf441ec80f103da 0x67c6c1852d00ea) (w 0x11742a680910a92 0x14b405185450766 0x48c22c40758a92 0x1e92051c5df016e)) (q (w 0x28c0f64045808a 0x15142968075008a 0xecc22e854d0122 0x5a03ac5491b06) (w 0x1b840d981ed0dfa 0x1cc00c80750da6 0x15342a480911b06 0xecc22e80250a5a)))) (q (q (q (w 0x40c00f802701ba 0x194a00cc00f018a 0x36542b540258826 0xecc22e86b709a6) (w 0x6fc11a8015001e 0x642228403037a 0x234402081ec804f 0x11740de80270562)) (q (w 0x1114223800f0766 0x6fc11a80150806 0x11742b540278032 0x134c6ca80150766) (w 0x8d401383970d6e 0x10600c81bf001e 0x176c1ea84131c69 0x1174020854505a2))) (q (q (w 0x111406280dd0766 0x6401383970806 0x39458781ec8083 0x365400a83b308ba) (w 0xecc22e80410ad6 0xe441a68015018a 0x1adc2698d950806 0x3c11a8027072e)) (q (w 0x36540f88019037e 0x9c1cb86b709a6 0x11740df8015046a 0x3e00c800f0766) (w 0x662a282d10bb5 0x1cfc3a983890d61 0x3684305874a804f 0x1066bd84590bbe))))) (q (q (q (q (w 0x1b52039c2c11b05 0x118c3f940758942 0x61c45d40a38882 0x42c09b87d700be) (w 0x1a400180fb0206 0x3ec08882d880bf 0xfd2062c0690006 0x61c062812900ba)) (q (w 0x17c034800301f6 0x1a400180fb00fa 0xbcc41c405d826e 0x1934147816080bf) (w 0x1e2c3c6852f0e62 0x7b203ec0691106 0x215c55b40c59a56 0x1934279407d80fa))) (q (q (w 0x78419c41038e62 0x1f6646833700fa 0x3742084c8e100cd 0x2bc409d818d056e) (w 0x2adc31f828f1212 0x14c403e8adf1542 0x151c44482530212 0x42e29888ec8213)) (q (w 0x219402180150a51 0x1e2429b825b0216 0x151c12988890212 0x1a4398864d0f16) (w 0x219414580428213 0x14bc398864d018a 0x362c3c581090f1a 0x10e03e833100d2)))) (q (q (q (w 0xcc402181a70415 0xcd4021c07d00d2 0x2adc2bc81ec818b 0x10c61280c50496) (w 0x1e3429787310c9a 0x1a46c5878b0212 0x1cc432680e28087 0x1e4c3c5878d00d2)) (q (w 0x238402b40c58212 0x1092071c0690b82 0x38c06280670aae 0x1a4398864d0086) (w 0x1e2c084878d0a5e 0x57441386a48087 0x1a4398864d00fa 0x1da436e868700e2))) (q (q (w 0x113a062c0430a9a 0xf1c19a8465021a 0x5c09281bf132e 0x187400a8d2b0af2) (w 0x1a0c3c5878d0a5e 0x31436e868700e2 0x10c2a6876900fa 0x1cc432681ed0212)) (q (w 0x1e2c084878d0a5e 0x1a4021854b1b16 0x10c2a5837c80fb 0x14bc03487310c9a) (w 0x3163c581090f1a 0x16641fe8cdd0f21 0x94406280150822 0x362c3c489ab00fa)))))) (q (q (q (q (q (w 0x4243c680430a96 0x34ac17e407d80d2 0x1e2403e8057016e 0x10c2a6854b0ed2) (w 0x10e03487310c9a 0x61c1b88c470989 0x15941938b0280fb 0x3ac6e540c5841a)) (q (w 0xd041a1898e81c7 0x43641a80b68213 0x5408681090ec9 0x1d8c2a185b5035a) (w 0x1b5c0758d168213 0x3fc00787c48223 0x14e4084831c81ff 0x48e3aa8543068a))) (q (q (w 0x48e09180150359 0x48e0918015085d 0x1d8a094c4710fb5 0x4443ab41618b6a) (w 0xa74094816111c2 0x4260b081230212 0x1d72088c20f04dd 0x14dc0e441098212)) (q (w 0xd0419e82748247 0x1d5c2df80e28253 0x2602071c1090eb6 0xcf426b41639632) (w 0x1d6c2df816d8686 0x5f63e6871282f3 0x543b2842500cd 0x16fc32680a50bbe)))) (q (q (q (w 0x151c3ae81090eb6 0x109407186d680cf 0x19c01f811f002a 0x1d74084875b0b7e) (w 0x32bc003403f8a8e 0x89425280c3010e 0x5c00a85790eca 0x189c2a3875d0bbe)) (q (w 0x42401f8755053a 0x1d7429b85bf03da 0xfc22e81090eb6 0x16fc3ae853702fa) (w 0xd0c19e81090eb6 0x19e177861e807f 0x1d6c052c5eb0ec5 0x1d6c2b1876281c7))) (q (q (w 0x54135861f05f6 0x1d62084c741002e 0x4240f6411f82e2 0xfc3af83230a6a) (w 0x16fc064875a82fb 0xc8c084855902fa 0x42601f875f0a6a 0xfc3af853505c1)) (q (w 0x426084871282fb 0x1b5c03c811f0189 0x1d7401f875f0476 0x5b43ad85490eaa) (w 0x31608487130e82 0xcfc19e82c70dad 0x1d6c2a48755023f 0x1c4c08480c50b7e))))) (q (q (q (q (w 0x1d542a48178818b 0x4340714109823e 0xfc3af8343067a 0x177c3ae40e38212) (w 0x584071876502fa 0xed2062c0c50e26 0x1fca071c33f067a 0x292084c08706c6)) (q (w 0x1d7c3ad8343067a 0x152c0f440a5807e 0x1d72052c0c5014a 0xfc3af81ed0a5e) (w 0x1d5a01fc0a50c9a 0x16fc2e0875b11c2 0xb2201fc0c5007e 0x1d6401f872b01c6))) (q (q (w 0x58c36b40a58ebe 0xae46ba812b13ce 0xe5c44f845d09c2 0xecc2a28101019a) (w 0x1cac0e280690e82 0x6fc0528759007e 0x38e29c875c818b 0x1e4080c3170e25)) (q (w 0x1ad434080e318ca 0xcfc19e812b0096 0x1d6436b80a50142 0x1a0425581008097) (w 0xae406e804f13e2 0x2840b8804b08be 0x1cac03487410dae 0x10c40528759007e)))) (q (q (q (w 0x1a02025c0c50eaa 0x741cf83a50aba 0xe641ee83530d6a 0x184426084530eaa) (w 0x714293865f01f2 0x12c3ac803f0e56 0x131c05280a10dae 0x3160df847b0256)) (q (w 0x114c514839f09b5 0x12dc13682ad0732 0x194413f83f701ee 0x1cac0e284c7018a) (w 0x12c0df80a5007e 0x115456486bc818b 0x1d041b684bb0266 0x1d6401f872b00d2))) (q (q (w 0x3e419540e38906 0x714328897d01ef 0x12c0df803f0e56 0x1d6a025c0c501c6) (w 0xfc39585bd1552 0x3140948762818b 0x12c3ab80a50eb2 0xcfc19e83ba8097)) (q (w 0x1d6c29b875c814b 0x3fc3e08840818b 0x29403c86d681c7 0x17c41488762814b) (w 0xc7c02580a50eaa 0x1c4c01f872b00d2 0x29429d875c814b 0xa4402540a58e26)))))))) (q (q (q (q (q (q (w 0x1cac03480c5115a 0x292062c763007e 0x31401f872b0ff2 0x34201fc04b002a) (w 0x1b3c02b404b880e 0x66a052c34f06c2 0x114c0638367027a 0x72c00b81bf08be)) (q (w 0x31e1068574818b 0xea068c06910fd 0x63407985770802 0x2bc414c813b0332) (w 0x27ac1828303029a 0x94412585991aca 0x183461283351792 0x160401e8a970c26))) (q (q (w 0x2384034864d0142 0xa2a01dc0d1085a 0x28403482af03e6 0xa4c068803b085a) (w 0x193402985868077 0xee456803b00d2 0xec0f640a185fa 0x143207cc4e701a3)) (q (w 0x4062028943097a 0x34208fc03b0549 0x5943c641298a7e 0x420b0c6c70dca) (w 0x463bf840f0446 0x1c9c69f8e110975 0x4439c41638276 0x4ec00485bb0b72)))) (q (q (q (w 0x29ec518401182c6 0x16b409d800905ce 0x1e32008c01102c6 0x1e320b1c7af0836) (w 0x7b20b6c6e502d6 0x120c1af41798022 0x894182417d88f6 0x5fe004813b000a)) (q (w 0x64e008803b0ae9 0x8b41e58a5309dd 0x6be125854d0376 0x6bc3ce88090201) (w 0x10ac6c387a5071e 0x5424081930a9a 0x32c09d823504ee 0xd544a3410182fe))) (q (q (w 0x1e340b18c010d36 0x4436886c715f2 0x120c09d899502fe 0x5fc20a82d712aa) (w 0x1ce42f987af0f62 0x265413d8373002a 0x4043a6813b02fe 0x1a6c49040118196)) (q (w 0x1e72080c77f0802 0x5fc3d28df507f6 0x40439c41638076 0x406372840f02c6) (w 0x2c6a0b1c80901a1 0x10a4110419381de 0x5fc5ee801104ee 0x5e2008c10112aa))))) (q (q (q (q (w 0xec008876f03ea 0xec64b4011824a 0x5e601d85108203 0x9ba0aac03b02a9) (w 0xec0ac417f8076 0x55e01d815682b3 0xa9a0adc03b02b5 0xec18441af8076)) (q (w 0x72601d82a8836f 0x299a0f2c03b0d69 0xec62741e98076 0xfe01f864483db) (w 0x21c2048c03b0121 0xec24441f18076 0x81601d89f083eb 0xf32104c03b0961))) (q (q (w 0xec1e2420b8076 0x88601d86208437 0x7ba069c03b01a5 0xec26a41ef8076) (w 0x8a601d82428447 0x76a03dc03b00f5 0xec0a941db8076 0x2f601d80bc82a7)) (q (w 0x155a02ac03b00a9 0xec2ac42438076 0x3f601d80fc84a3 0x3c20dac03b0369) (w 0xec09140f18076 0x44601d81108247 0x34201dc03b018d 0x4433040c79a52)))) (q (q (q (w 0x99629680d084c3 0x986130887d0afd 0xeba134c87d08bd 0x62c32184c7074e) (w 0x1f5c3c681e50d1a 0x262c3b7840d0a4e 0x6fc0e58453003a 0x9b449286aa84db)) (q (w 0x9b613080690e72 0x58413680dd02a9 0x1b9409c812b0d8e 0x9b6135811e82c3) (w 0x1aac3c6816d050d 0x11ec22a80f30906 0x5840df840d08be 0x15b423d416184c2))) (q (q (w 0x5c42068455037e 0x9341a98d8682db 0x2bc2608091048e 0x1a3424983a5091e) (w 0x1efc24a8319126a 0xd3c1b387b103ca 0x262c2298a510ede 0x1aac16780f30fae)) (q (w 0x4ac09c86c7124a 0x1e340b0874d02da 0x1ce420684550a4e 0x72c0df897d01ee) (w 0x154c04840af8dca 0x1b942688cad01ef 0x120406e83970ede 0x2bc43e82690cc2)))))) (q (q (q (q (q (w 0x440df81610e9a 0x5560958154815f 0x422073c0e70121 0x2402e41098a9a) (w 0x586146851280bb 0x4020b6c545047d 0x1a407641018b62 0x796697851a81db)) (q (w 0xee2117c54d045d 0x72c290423f8a66 0x9a61d982c884c3 0x542137c9f901a1) (w 0x15141cb813d1292 0x2142a6815084eb 0x17c4259817884f7 0xe5c23e827501c6))) (q (q (w 0x9ec134896f027a 0x342071c397027a 0x1445a442698966 0x2141cb89790006) (w 0xe5c2a6815101c6 0x110c0a84051810a 0x14411b82b109d2 0x15341cb8003010a)) (q (w 0x14bc0684051910e 0x8de2ef80d0810b 0x67c02283e70d26 0x152407e80f100aa) (w 0x14404888d101c6 0x11407580fc808b 0x11602888d10b82 0x114039845902f1)))) (q (q (q (w 0xe5c63e85490902 0x90a022c05101c6 0x25e415c80559b2a 0x38c1cb804500ae) (w 0x11602888d11256 0x3c466881d07a1 0x3c623e8481083e 0x60ed8c1d0001)) (q (w 0x22bc1bf8179994e 0x11f424c8481083e 0xe140bc41db80ae 0x15c0ed83d10702) (w 0x126442e819101e2 0x18742a4800f083e 0x1140a8848108fa 0x38c1cb80090006))) (q (q (w 0x11649580510122 0xe5c022854502a1 0x1cc2968242808b 0x120407181510a92) (w 0x1f041e84073872e 0x67c36e40f1915e 0xd7c0f341798122 0x1cc0df805702f2)) (q (w 0x11f4241854500a2 0x120407181510a92 0x141c6c24179872e 0x11602281791576) (w 0x244a0bcc2510139 0xdfc1a387f50a1e 0x152415c800306de 0x1204169834b02a2))))) (q (q (q (w 0x67e1cb804500e6 0x8c40688041004d 0x1640c48185015a 0x127c0ae80571a5e) (w 0x3344688091033e 0x1fd423e80e300a2 0xc1b7837f068e 0xd2c0a885490572)) (q (w 0x114039848105a6 0x23cc5e44027872e 0x10617b88b7156a 0x63c020801301a1) (w 0x2020c0571a5e 0xb4c0ed80410316 0xae41b780570902 0x582000c47d0932))) (q (q (w 0x1264000815d194e 0xd2c1b7837f004e 0x152400782d301e2 0xae40a8848108fa) (w 0x11406688d100e6 0x38c1cb80090006 0x64a480510122 0x2004c0d30dc5)) (w 0x1827a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695883),(3,98967590600839),(4,68727395967006),(5,98967590600843),(6,98967590600851),(7,14161666199),(8,16107331696),(9,11946385495),(10,1007731),(11,1458299),(12,1085484072321605767),(13,11745222776),(17,72846304045474638944657577),(18,657604719695413281),(23,9076766456052727332978),(24,55616823422429918951276679),(28,1035928528602734689),(29,131949583581231),(30,119309226369078),(31,1824012830304206920),(33,12953444448),(37,64987621918987124745617555),(41,118209714733110),(42,126456051949678),(43,14362787926),(45,98416425255046),(46,106113409409163),(47,1085473624411078809),(51,130856045142130),(52,1581239),(58,864791188040056862),(59,117659959230487),(61,67078128787503),(62,869290945887281182),(66,67078129066091),(68,72845455409661261185933454),(70,8854729920145843814430),(71,117659959230615),(72,1425454),(75,58280626561111),(77,1085473625216508057),(78,12214255649),(79,96216998486046),(80,67077122220111),(81,71939093122386155447443598),(82,69823103931107737904537631),(83,100063008055350),(87,131955824672880),(90,4612235521360111607837),(91,16980295873),(92,106114952986776),(93,534854176828936409132123234440),(94,8121114734),(95,8117387135535851716723),(96,869281050081239154),(97,139104395567159),(98,1040449721489907826),(99,131955220758646),(100,15973802098),(104,8188248174),(105,68727396458543),(108,126457662529583),(112,138552290533454),(114,1085481323139833991),(115,118211392454702),(116,869292595154731161),(118,106114818875544),(123,84671388860462),(124,126457662619766),(126,138546384846878),(127,127008090284239),(128,4464575984431777832985),(129,100063746310240),(131,126452226809958),(132,8006855318471955570823),(133,76171219038348333578322092),(134,139104194715841),(135,37783396506510983879647288),(136,4095469949128779497487),(137,7896026148918587023374),(138,9076838540037728886919),(140,1134986279256711183),(141,9298194954321861992519),(142,15435948128),(143,531455546046693398),(145,68727396458599),(146,1204347),(148,67078128984111),(150,113811735363694),(151,569517707961641409315949715604),(160,15503581298),(161,121508115734677),(166,11946811531),(168,1071970524324905102),(169,8486322012607297740830),(170,85214298890262),(171,17594266632206),(172,17594266599438),(173,17044175241230),(175,14362001441),(176,10470228001),(177,131956831371382),(179,477899263172476094639711723553),(182,8892371099300633370793),(185,1135012667468292127),(186,85772108308513),(187,117661637206151),(188,819722210109145121),(189,1134987379708313723),(190,7748326131827590488096),(191,35737886392352),(192,7748326125779135619086),(193,968389930576674995),(201,74357092335569656163278995),(202,876498424405501562999670620210),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(208,92918531571846),(209,95117554827398),(210,99515601338502),(214,16175128690),(215,531455546046595094),(216,1040449725315334286),(218,117659958984814),(219,35738154893344),(222,1085484072322023622),(223,14430134386),(225,7859263322892843270280),(226,16577388658),(228,531454995955236886),(229,16577650802),(230,1035927981531660455),(231,16577306720),(232,1035927981128999046),(233,1035927981531652239),(238,12148170866),(242,8486430115491096485970),(244,436866758121570326),(246,596759038729620380975490334752),(247,67078129066031),(248,544983387358937113),(250,63229099958319),(252,95669055742090),(253,4612231007314452414493),(254,7600878292668978028559),(255,8781618566817366786183),(257,9664659489),(258,355801964828868625),(260,67078330368103),(261,67078330392679),(264,134704470073458),(265,3210026233039958564878),(266,15436021871),(267,1099002567986659442),(268,14564303000),(269,549505682912428097),(270,1040455773166362759),(271,1139544862251032728),(272,67078129041473),(273,67078129016879),(274,98415552807026),(276,63472664173795650820104206),(279,7637758287067730985106),(281,299617459219596615550576746528),(282,1859699),(283,68727396483179),(284,71939646596776409353732231),(286,134705409581170),(287,508950743660150798),(288,1040445325121503367),(289,7919788142),(301,8892366571509669814445),(304,9298176944876993699954),(306,16040018038),(307,124808731189362),(308,126452025417838),(310,806209208243904534),(311,126452025442351),(312,105560230273079),(313,139104328523955),(316,819754100241612915),(318,12282388594),(320,12013690994),(321,53332220182560),(322,86322065752160),(323,53332488683552),(324,139104664330354),(330,869289296821133451),(333,1135039612819210415),(335,96217804619890),(336,294663884419202946561789394975),(337,132507191648370),(341,8781460923237484789902),(346,16980517069),(347,1040428282691068039),(348,118211057238130),(349,360331405596942367),(350,72846340893923491622494343),(351,4612231018861204144184),(354,864771402066083873),(356,12281856078),(358,14765670539),(359,1108003719323263111),(360,132505379938511),(361,14295916658),(364,106115221397657),(366,963886882650996851),(367,13825663123),(369,1085463728604979342),(371,14161174642),(372,118211661160562),(373,247715573772009494),(374,118207700803608),(375,135803847467122),(379,134704335839346),(380,53332488618016),(381,16577781874),(384,1112515566160494707),(390,121510061416480),(391,123617277192009961460531234),(392,963875881360449600),(393,549504033107746863),(394,4482848325663525781442146834940040),(397,15973408882),(402,11677851678),(405,100616455241842),(406,4239479217460481894408915371786376),(407,1139534964968824946),(409,126456722931745),(413,869290946692620441),(424,1108009767979884658),(425,124259243827314),(431,544988887400505376),(437,932341891634348177),(440,869290946961055897),(442,124259243548786),(445,16980287602),(453,4464643552723061112888),(458,2914833287466285522969),(461,62870562857093628412641416),(462,990897481473687585),(464,72544035543886770158821409),(465,9335137995264959815880),(470,8892118859784725340299),(474,508960089509019718),(475,1139522869333803122),(479,8781438389294415822982),(480,65289669010057027776749704),(481,69823804979453883109982342),(484,12885884961),(493,6678442016945235763340),(494,124259243802738),(498,105565330546718),(505,132505379938449),(506,869296444452053131),(508,508963937866612783),(516,9298267022914842148978),(518,118761685311602),(520,134155586953330),(523,1139542659201073267),(530,15973671026),(531,8854869536682698727456),(533,130854837149869),(535,15503843442),(536,118208976740466),(538,64986551913254707258335368),(539,531472590289027094),(541,869296444452053127),(548,118211527385202),(549,74357424381469331744760014),(556,138550679920694),(557,9298023770806375309376),(559,118207835979890),(564,14564376728),(565,1139545960823038066),(569,1017928976453288050),(578,932341891634372743),(579,64987289796530653948436616),(581,510086307918688286936800813088),(584,4538444041465041969177),(589,7969808679346279465096),(593,508960090113040416),(594,1085466478256726191),(595,463918595744325646),(596,14362271859),(598,1040445877024571527),(599,544992736429408312),(601,15436013683),(602,113257684557902),(604,16912441464),(607,12214788211),(608,1884387),(609,105565331324985),(611,120960709116018),(612,96218542981234),(613,7896134289743120777331),(616,131948912058401),(617,1040455773166624934),(620,869294244153655329),(622,1112516666813104294),(623,12282183794),(626,69520318709054017435598898),(627,15436726383),(637,12147966066),(638,13282196222757367775272),(640,12148097138),(643,106113409433753),(645,11409793163),(650,2474753587291223978450729214271520),(652,118761685434482),(654,4169459615996366561327),(657,64684246648816068347559967),(658,720662262310920332),(659,118207097659506),(661,1135039612752363721),(679,96218610008097),(680,7932924208287813410846),(682,12147966099),(685,968387179918213234),(687,11946803372),(690,11677851755),(692,1071970524055871503),(696,85769021300769),(700,1482875),(701,9076838533990616080519),(702,121510598287392),(706,819707914578296858),(715,7932964726946336424000),(744,1112507318345924655),(745,26297051454946046162239519),(746,8781442908837163155579),(752,105560700477504),(754,544988887064903712),(756,869291496448434329),(760,13893034107),(769,1499259),(773,4169256924873861890073),(775,4169432588351288385583),(793,436884901741330463),(794,4990062091780815744755758909472936),(795,1654931),(796,126456723005504),(797,1085498366912831664),(801,7564079388915934544008),(814,9076870067985174356103),(816,1080944184179867760),(820,810742502202245148),(821,6604479378817808588825),(824,80273610948714),(828,391843406298734618),(833,131955220938833),(864,12886179873),(865,126454307086364),(889,864771402066083904),(890,4464621029226963206169),(891,1687699),(895,436896997308817433),(898,76171219038348335122047176),(900,98968060395688),(902,9298028294199628144764),(906,12886147105),(908,4464621025927757422624),(910,869290946692645017),(949,1035941176207663182),(955,16980197533),(986,65289410557456870878118033),(989,783705507583754289),(992,14832836817),(995,131956831797359),(1002,119311240405144),(1003,119311441690777),(1014,1080990919330291919),(1016,119311240405195),(1017,8781627576767011668110),(1018,116562259992721),(1020,15503646895),(1022,4464621008333423632416),(1027,15436791927),(1028,16108011631),(1030,14362787959),(1031,15436529783),(1032,1085481323139809415),(1033,106114885968032),(1039,98967590600810),(1048,15973671095),(1055,80273610948704),(1056,1040449725382910154),(1057,1139531664957218976),(1058,139102114128026),(1063,98967590625448),(1064,113261912449102),(1066,117659958960158),(1067,106114617548960),(1068,66800678634040638034854036),(1070,16980353224),(1071,117659958714422),(1072,105565330866233),(1073,4464621008332886638617),(1075,14362271774),(1076,7986405406),(1077,12214788126),(1081,1392779),(1088,105565331054656),(1089,12214788192),(1092,132504104665263),(1101,132504104575136),(1108,927847083804196911),(1115,116560246309013),(1123,16107036775),(1127,111611974221965),(1128,16107552879),(1131,11677851744),(1134,113259361722383),(1136,15503909039),(1137,10335445067),(1138,1071970524526592142),(1139,6494024117452704669832),(1142,76171219038348332974309544),(1144,972895731307823254),(1173,12886081569),(1178,139102315430088),(1183,1085464278964977830),(1193,16980344949),(1194,14765670547),(1196,391843406298734606),(1197,4353895502396998934550),(1200,932341341543014542),(1203,13825335343),(1204,113262583201825),(1205,869293696008708231),(1211,563012083009585200),(1214,1108003719927357575),(1217,936862535503896711),(1220,134704738697353),(1221,9076766473647597731975),(1222,932356186829086862),(1226,14094540954),(1227,7121253958802984001682),(1249,98967590600734),(1251,1108003719927636118),(1255,139102315061402),(1259,62871559003796005113151628),(1264,100615649837190),(1265,8486430115490425069607),(1266,1040449725517127830),(1270,8781686124661746294989),(1273,11611095179),(1276,15435948079),(1282,508960090112655377),(1283,55616491349509745386070151),(1284,1071953480082866331),(1288,1134992872366907422),(1296,74357424381469331744735432),(1304,115462546604170),(1305,1040450275608019079),(1306,927847088569040953),(1312,544999334170386520),(1316,14094516363),(1326,1135039612752101545),(1327,4353683833214512390166),(1333,76473450493251992684200136),(1335,4464503914743112024095),(1337,16510755047),(1356,16510755023),(1362,8781442908838840983698),(1364,16175128759),(1371,98967590600800),(1373,10201727009),(1375,1392797),(1377,698105774689484831),(1383,139104395952301),(1385,132504104468625),(1387,810742502202146832),(1394,130305953980587),(1395,9076870067985174831270),(1397,139102986543307),(1400,1458333),(1401,106114214764697),(1402,74660061741312600339505294),(1404,14832697501),(1412,819754099772031030),(1413,9799024774),(1415,1035908187906162799),(1416,65288746528717261354746001),(1424,463901001410535438),(1425,819738705199775883),(1427,1044962122311327951),(1433,475424591429361582716973351048),(1437,111064097464474),(1439,1139540462862491827),(1441,131953610055734),(1444,69520872399639044158505094),(1445,8781546491630270398599),(1450,869287647553724561),(1452,106115020095641),(1453,106114483224721),(1461,7637771781922016583734),(1468,85771571437601),(1470,1035927977906790439),(1473,139102315413658),(1479,1085481323140030609),(1483,65289410570967669760229511),(1493,74356907868128917591359634),(1502,16175194339),(1507,435806883542358030672054009992),(1508,139104597442732),(1509,292759816382890001),(1517,508942495779250208),(1522,8781442908838773792903),(1526,1085466478122491934),(1535,16510754991),(1536,4464643554371925901368),(1538,14765670557),(1544,1085495067505451184),(1545,544971292731113504),(1548,131957033410728),(1550,10201276503),(1552,14362542169),(1555,1071953480082833547),(1557,1071984816164249742),(1562,14094123101),(1564,8855364996965891448886),(1569,927841582420713487),(1570,139104395788469),(1571,106115020071065),(1572,106114214731921),(1573,544988887132012576),(1574,131957301805227),(1577,138548935098401),(1585,609139043659274607855133606022),(1601,138553901154415),(1606,132504104591520),(1618,106114617442449),(1621,14832722090),(1622,355810211233259542),(1627,12214788202),(1630,1040445877024596103),(1634,1108004270018519175),(1642,1085473625216540847),(1643,58337496888945382551404692),(1650,62871263855890825760325768),(1656,12885770273),(1664,3210089283434741751825),(1668,3209981192645638348817),(1678,806192165813674015),(1682,12081004712),(1683,644062579161038879),(1684,16107815023),(1685,16912441440),(1688,1071952930192629902),(1691,55011437887152251937751071),(1694,1085466478256726161),(1699,1080995317645164591),(1700,131955220668463),(1718,62870046285209169762017416),(1720,69517699032671230961770526),(1725,138554572234864),(1729,126458199982199),(1730,10470162465),(1738,126456051982451),(1743,106114684649625),(1744,138548666654744),(1747,16912441374),(1750,79173226815504),(1754,783720353943920781),(1756,131953610121328),(1757,1035927980054863896),(1758,138548129783824),(1761,869290946088599585),(1767,9076766474747310702742),(1768,96218744242310),(1769,8855473083357954695207),(1770,869295894964707473),(1775,869295894763405457),(1778,8854869536682631618592),(1779,106114483200145),(1790,131949382230128),(1797,4353895519991332724758),(1815,2914878323462559227926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573144 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190a013c1bf08f5 0x1c343a94041805a 0x5ac3588c5302e2 0x1bac3c9816f0d26) (w 0x1460958156808b 0xf840498119094d 0xfc33340738f0a 0x4ac0f4403f89fa)) (q (w 0x33603681568127 0x342071c80701a1 0x259c06840f190ce 0x63e03f82e28313) (w 0x3420cfc4d10e99 0x370c38a41db918e 0x5ac192810502ba 0x311c02f8166820b))) (q (q (w 0x59e55d815d1136 0x79e346816f0dc9 0x311c42b871d15ad 0x24455d815d02de) (w 0x1f40b381e70a6a 0x59c0f385350122 0x1d4a03ecb791576 0x8a20b8c6eb02e2)) (q (w 0x7a603c81e787be 0x242128c5af01a1 0x91449542758ff2 0x9342a74245848e) (w 0x3cc016849a848f 0x5408280d084f7 0x30609c80c0820b 0x21a408281751576)))) (q (q (q (w 0x416034809d02d6 0xbb20bac5bb0485 0x35240684105820a 0xa2e082804284ff) (w 0x512146c15d0671 0x20fa0a2c059052a 0x2adc14281450aaa 0x40a142c25704ba)) (q (w 0x1e3429a8069002a 0x40c0fc85008207 0x98c55b82850006 0xa3412b825d0122) (w 0x584145810502ba 0x5745aa81039576 0xa160798a06820b 0xa140d281350289))) (q (q (w 0x2bc206ac2f101aa 0x4140ae80d50e12 0x356081828d04ae 0x4c4006827701d1) (w 0x95c082810301aa 0x59455b40d5851a 0x2d6a074c6691386 0x40c62480e902ba)) (q (w 0x15c43c540d581aa 0x5745ac80d481d3 0x40c26c80d58206 0x6c405180fe820b) (w 0x10ec01880068147 0x174012403181e6 0x3546c2810301de 0x4dc099802480bb))))) (q (q (q (q (w 0x23c41a641339b0a 0x1f5c0908033003a 0x4cc079803100ca 0x40c0ae8149029e) (w 0x7608280d51b0a 0xc623280f3172d 0xce40128cd707e9 0x4841bf844d081e)) (q (w 0xc402e813310b2 0x57457c849708ca 0x7406a8d850206 0x9640b38ab6803b) (w 0x92018c25f1b0a 0xa32032c0070016 0xc606a81050062 0x1e4c349816f0dd5))) (q (q (w 0x40c079805c8267 0x35416c8d8480bb 0x5bc34541378206 0x5162f185df1b4e) (w 0x309c1168cc50049 0x16d40a280d0804b 0x1f4034809d0406 0x25dc3c5407d81aa)) (q (w 0x1f43c683710f76 0x41406782f300ca 0x4dc06a8d850062 0x920a2c103003a) (w 0x2c8404882450a9a 0x3fc1b1878903a2 0x27434180950132 0x73c228868700d2)))) (q (q (q (w 0x33c179806500fa 0x3546c28031020a 0x40c00e8137022e 0x210a012c14500ba) (w 0x2bcc69285070286 0x41400e80250266 0x3540ae81031b0a 0x6740cd8408803b)) (q (w 0x2c41d580a8804b 0x17600a80c48063 0x1c5449580410fad 0x103400e815d098e) (w 0x119438a40418a4e 0x1b04206804115f2 0x2f41e44041803a 0x2442a0804100cb))) (q (q (w 0x2ac040896900fe 0x57436087d700c6 0x744958715005a 0x1c1ae83c08083) (w 0x1f60318061069a 0x33140f085cd05e9 0x35c03e80ab0166 0x10413d8121024e)) (q (w 0x1b0449580f3005a 0x10600e815d0e2a 0x1c5203ec01d1255 0x1f600e807d005a) (w 0x2f9404883a10ba1 0x18742e682f503c2 0x28cc093827b07b2 0x3cc09080d707e6)))))) (q (q (q (q (q (w 0x1b0438a807d02ba 0x206020801d1256 0x17dc022897719e1 0xc411883a907b2) (w 0x20466282cf069a 0x48406b83f3033e 0x1b0438a807d01e6 0x57400e892b0082)) (q (w 0x204167834d092e 0x574079812101ae 0x74360871500fa 0x1fc43e084768063) (w 0x10438a803108c6 0x540df4045803a 0xfcc0cf83c90416 0x24ac38a803108c6))) (q (q (w 0x131a03ec01d0082 0x1f4199805d04a2 0xf243e080f3008a 0xfcc0cf85330fe2) (w 0xc423187f512d2 0x74020892b0e2a 0x1060b887928063 0xd32022c1290121)) (q (w 0x89c048405d938e 0x20612a809080fb 0xdc224804f1ad9 0x26540c98af9058a) (w 0x4e40df80270572 0x1b0438a803102ba 0x2560e5801d1256 0x1494162813513e5)))) (q (q (q (w 0x1c54018815d00c2 0x18600e892b0d82 0x1b0204cc0f51621 0x5e2054c01d0a16) (w 0x1c540ae83810132 0x14ec04a801d1256 0xd341d3839c8133 0x78419680d70132)) (q (w 0x24467880150156 0x2a40fb804d11ce 0x4d41ed800b006a 0x24ac360871502ba) (w 0x1360308095003a 0xd421a81e10629 0x33c1ed8147001a 0x134162813101de))) (q (q (w 0x1b0438a803102ba 0x136030801d1256 0xd3400682770095 0x3bc06787b5006a) (w 0xb143eb84870262 0x184026805900c6 0x57438a86c11256 0x92006c031003a)) (q (w 0xb540d7401d834a 0x311c624881e8063 0x5ac34586a91bce 0x33c437180e902de) (w 0x12e0348cb6806b 0xcd2026c01501a2 0x94c2e4842b0216 0x1640618d9e80b3))))) (q (q (q (q (w 0x27e4404809104a6 0x14b403487370b92 0x2ffc0484059809a 0x1344fc880900c3) (w 0x184694406380b2 0x16403180ff12ce 0x128c3b64059809a 0xd43d287ed00c7)) (q (w 0x16422a8a73046a 0x1a2c0c58ad2812b 0xd43b6828307c2 0x16422a8a990133) (w 0x2a410587a48153 0x543d480950f36 0x1e6c463804c812b 0xfa438281bc809b))) (q (q (w 0x10fc02680990746 0x118c04a861d0b92 0x16422a87d708ca 0x12c5ff8044809b) (w 0x1163cd804d0396 0x62c5ad805f103d 0x1e411483e10d16 0xd4c0488a990eda)) (q (w 0x1143048bff037e 0x1340e586e3006a 0x3cc4c540458982 0x72c02cc001044a) (w 0x7a43b64095837e 0xd400b81bf012a 0x13402586e301a2 0x1143cd88c70f4a)))) (q (q (q (w 0x2a60ed879a8133 0x112c345803719c9 0x115403680711442 0x1db41ef8c4b0452) (w 0x15e44cb81bf012a 0x26404880a9002e 0x12c371803506ea 0x130402681cb0f52)) (q (w 0x1143cd88c70f4a 0x1162188872806f 0x13407980ef0ce2 0x279422a80628097) (w 0xd40df804b0a32 0xdc02681ad0f4a 0x1df401a8678806f 0x1a439b86e3006e))) (q (q (w 0xdc04b877c8097 0xa1a026c035050e 0x61c05f4063806a 0x134241848d0d8a) (w 0x2dc3d5804b0256 0x7e2025c03700d2 0x804023881f0676 0x4e40ee83070296)) (q (w 0x1234362818715e2 0x1eaa023c04b0906 0x18c01b8047016e 0xde01b877d012e) (w 0x90a023c26d002d 0xbfc2ad404b89ce 0x1b8c3358af0809b 0x1ea40348737196e))))))) (q (q (q (q (q (q (w 0x18e36280370d52 0x254a023c2db008d 0x18c24687ab0906 0x32dc23082db1802) (w 0x1cdc01b86a90f52 0x1ea4230828700d2 0xde01a80370d52 0x342031c1f30121)) (q (w 0x347400b40958952 0x266261811e812f 0x2a616a811102b1 0x96a055c11d01a1) (w 0x7ec37440b38492 0x1ec429787aa817f 0x35e115809081ab 0x1d2a074c19709a5))) (q (q (w 0x81434941038446 0xfbc1e741058eea 0xb40e1410b86ae 0x45e2a580908223) (w 0x1eba04ac7ed0129 0x9a08fc7a90a5e 0x279406e857d0126 0xf52013c0ff037e)) (q (w 0x50404840939a4e 0x20342da80528243 0x4d625f82428253 0x3e209bc015018d) (w 0x29c39a41418966 0x50e4048242814f 0x242039c0730d25 0x7145ff41458a8e)))) (q (q (q (w 0x3ac7058772828f 0x53e61c85e48297 0x2420b3c80f01a1 0x444162407f80fe) (w 0x5ae47080908223 0x2420b7c51f1611 0x67407440438086 0x5642b4828281d3)) (q (w 0x2962a480a502e3 0x3a607780f301d1 0x3be2b2803511ad 0x1e2a01ac0350f15) (w 0x2d2c5a44037806e 0x2220bcc54d131a 0x203a041c3f10106 0x2420c9c0d100d2))) (q (q (w 0x67463141979112 0x6be10681cc833f 0x242043c0870121 0x6e404841b1838e) (w 0x6f611680908373 0x2420e1c24f0121 0x8340fc41c784a6 0x73e0fb8090839b)) (q (w 0x2420e8c20d0f8d 0x6ec04841db8496 0x7ce12680908377 0x23420fbc54d0121) (w 0x258404841f9841a 0x80657a809083f7 0xf0a101c3bf0121 0x265c0484205841a))))) (q (q (q (q (w 0x89e4b580908417 0x242115cbed0121 0x24fc048422d954a 0x91661580908487) (w 0x242124ca090121 0x34c4048424b99aa 0x93e1d68090849b 0x242128c29f0121)) (q (w 0x329404842538992 0x87610e809084ab 0x36d212bc2b70121 0xaac0484259841a) (w 0x26e04d809084b7 0x24212fc20d0abd 0x8340e940238046 0x9ee14d809083a7))) (q (q (w 0x242142c36b0121 0x53404842418482 0xa1e2428090829b 0x24204fc09f0121) (w 0x1294048422f845e 0xa365f280908517 0x242147c20d0c69 0x8341cd416d82da)) (q (w 0xa4e2ea80908523 0x24200dc01b0121 0x374404840898112 0x45608a8090852b) (w 0x242059c0b30121 0x8341924297991a 0x42608480908533 0x242123c2470121)))) (q (q (q (w 0x51c048418f831e 0x3be10680ee828f 0x242041c0830121 0x340af409182f2) (w 0x20e040808282bf 0x5e622a834f08a1 0xb72106c5e10e99 0x273c0a48423019e)) (q (w 0x116c27240cf8932 0x12cc0b141498ea2 0xa7611186e28537 0x128a0f3c1bf03cd) (w 0x1e8a14fc72d10be 0x109405b407380e6 0x50e6ca8142854b 0x12644e78ae5167d))) (q (q (w 0xa9e09c877715e2 0x27e5bc8165013d 0x5960fb81fb04b5 0x19e40fdc12b060d) (w 0x313417b85fa84b7 0x2bc424c8845139e 0x203c0b142a98272 0x1fcc05d808e8557)) (q (w 0x6441a483590056 0x7cc0f081e3076e 0xa1c0dc884501ce 0x66442782ff010e) (w 0xaac0928579002e 0x18c0a182a50552 0xa1a047c1f7039e 0x94427d8253044e)))))) (q (q (q (q (q (w 0xb5c3a940bb8272 0xbbc0be40e78bbe 0xbfc212861f00ae 0xaac69580170972) (w 0x23e0fb8143011e 0xa32026c04d07b9 0xbdc5e4419183e6 0x59c00b82ff1462)) (q (w 0x73c04780631012 0x1c6425c41e38286 0xaac6bd8d2b01c2 0x23c026805703c6) (w 0x23e2608143039e 0x10320b1cd8302c5 0xf7419782250212 0x32ac2fb41098002))) (q (q (w 0x2440b280d7040e 0x15e400b8225010e 0x20240848d8301a2 0x7dc04781430982) (w 0x98401240918002 0x72c0df837506a6 0x112412d8056804b 0x23941ea824d07fe)) (q (w 0x8bc043802902ca 0x11646d3801702f6 0x24415581250af2 0x23c0a181f70002) (w 0x149c4be807c8053 0xc1c105813d044a 0x24d203ec1bf0396 0x271c02e885d15d6)))) (q (q (q (w 0x374079809880bb 0x14c135822500ba 0x13040e5832f037e 0x4f407b407d80fa) (w 0x23c0a1807d0006 0x5c2bc81250c0e 0xa7c39c407d8556 0xf9422b838a8123)) (q (w 0x96c37286e10dd2 0x24602b86070122 0x15c04881fb0b09 0x23c155807d016e) (w 0xd44166407d8052 0x6fc0e580250b56 0x1304047c3530822 0x58c048c07d0286))) (q (q (w 0xed447184368133 0x369c08d8ac301d6 0x11646bd8d2b01c2 0x24402b8d830132) (w 0x2afa014c02900fa 0x3405b86c10552 0x24612a8b7880fb 0x58a04cc15d0176)) (q (w 0x5ca05dc029001a 0x2ec6958da70132 0x1f60a1802900fa 0x3405b82a70d81) (w 0x115c2f486ca8133 0x213c0f281db183a 0x18c51884fb0802 0x24205dc043039e))))) (q (q (q (q (w 0x57c0ae80bb0272 0x4fc04f40918086 0xa403e80430122 0x8dc02040438286) (w 0xd440480990086 0x1f4014800d1b06 0x2afc11b8c528087 0xd40068809016e)) (q (w 0x1f455f86c080fb 0xa40068d830086 0x5dc04381fe8053 0x180c14d404383ee) (w 0x9f41ee80e280fb 0x180c260880900fa 0xc3423d40298052 0x1f61b1840307aa))) (q (q (w 0x2aa048c1c3050d 0x52c3d04099901e 0x79442f84570dd2 0x23b204fc80f00ae) (w 0x2d205dc145038e 0x320c36186390b36 0x24405d8167042a 0x311404c80290166)) (q (w 0x21c0488811000e 0x2d607c80290166 0xc1409c813b0332 0x2ee00b81cf101e) (w 0xb4440889ed0699 0x27c071c145010e 0xb9c16980990332 0x73c01484730802)))) (q (q (q (w 0x130405d83dd002e 0xb4c10882168133 0xf7404880e3000e 0x4ec0cc80f901c7) (w 0x2cc00b80bb0132 0x13040e7880f0052 0xf2c1de80888133 0x2260a2863b089a)) (q (w 0xa2c04483011531 0x9dc31b89551462 0xa414a805b0196 0x16e04c82ff039e) (w 0x5441c8807d0699 0x320c16b810e80fb 0x15c02a80a7042a 0x203c135814900fa))) (q (q (w 0x9e44088c450496 0x51402d8087000a 0x16014809905fe 0x3e202dc0150155) (w 0x203c00a805b000a 0x1da46808686800b 0x15c04f87310dba 0x244518804d0802)) (q (w 0x1411282530322 0x73c260809905fe 0x8aa002c029028a 0x66a026c165019a) (w 0x4f409d8303016a 0x203c00a83070272 0x38c587405b800a 0x5c09d80d109ce)))))))) (q (q (q (q (q (q (q (w 0x1304059830b029a 0x2924177806080fb 0x35c0dc81a1009e 0xa0414587090486) (w 0x1402d807d03ba 0x203c01480b3028a 0xccc29b8054800b 0x15601a815d052e)) (q (w 0x344162807f0525 0x1540418a3105ce 0x4e412780810a6e 0x1c54360892b0666) (w 0x140ae8035052e 0x160148145101e 0xd63c980730ee9 0xe610a80390239))) (q (q (w 0xb24259860301a1 0x1402180390766 0xe6431b84ca8073 0x502021c2b5039e) (w 0xa401c81470c06 0x304c36a4005800a 0x36b408c40298da6 0x38422c895900e2)) (q (w 0xa437440399b4e 0x15609d82948053 0x16e0ab867903f9 0x1b02030c0e704e1) (w 0x91428440718272 0x21c1ea84ef0706 0x1372039c1b106ca 0x21c25681a91832)))) (q (q (q (w 0xa5413c81b106ca 0x1414a8115000a 0x14bc008407d846a 0xc1409a807d006e) (w 0x48425f8015018e 0x9dc20b407f800a 0x20e031830500fa 0x6dc18786630329)) (q (w 0xb5c2cd87010f2a 0x47c10680d50a5e 0x20c00881351686 0x1f413b884f03aa) (w 0x18c1358005099a 0x5425f807f060a 0x4600a84bf018e 0x6ec49582470509))) (q (q (w 0x1403e8277109e 0x5400880c700c6 0x48403f8305097e 0xf52008c307000a) (w 0x21c08a84ef0402 0x1f608b81b106ca 0x213c03e85550529 0x18c008800502da)) (q (w 0x70c52e407f846a 0xa5410e84ca8107 0x21e11a81cf000a 0x8e2044c1050dd5) (w 0x5ac021409189fe 0x10e03f8011000a 0x20c4278277010d 0x1403f83050086))))) (q (q (q (q (w 0x297a008c0630022 0x44183404381ba 0x1ca008c0050242 0x8d40028055022e) (w 0xbfc00b80c70022 0x22202ac4bf0022 0x1dc27b801b057e 0x26c13d81bd0596)) (q (w 0x63c25f81c7032e 0x874011884f188a 0x6c4048806300fa 0x8d4008813b052a) (w 0x6e002811700aa 0x16c36a8a1100e9 0x8c4278c450036 0x1f4048818f00ae))) (q (q (w 0x4ec14a81b1043a 0x4ac00281170272 0x15411a801100c6 0x20412b82948037) (w 0xa5c360892b0262 0x1402a801b02ba 0x6e00281210022 0x90433880850cc1)) (q (w 0x4f40638015097e 0x6c00880050276 0x80a011c015097e 0x15600281170116) (w 0x9240d281a30099 0x4ac08b813b027a 0x8c00880050482 0x16c014404d8036)))) (q (q (q (w 0x20402a821d00ae 0x4f41248231038e 0x4409581170276 0x8d4002801b0046) (w 0x4c41164029809a 0xa5c49586c10102 0x45c014815d0046 0x48400d8011000a)) (q (w 0x160028275000a 0x12008c3df047d 0x8e6ca801b84de 0x8a014c5dd0081) (w 0x9cc12f4023802a 0x226c47640418356 0x62c2a2826300be 0x9c4319878a809b))) (q (q (w 0x5d429d820f0e96 0x43202dc00500ab 0x54011805b04ca 0xec002405b8b76) (w 0x16ec031c0150077 0x134c010820480e7 0x3ac35480570146 0x14ec4b3815901be)) (q (w 0x16c039854302ea 0xa7411a8023000a 0x8600a80050b76 0x1cdc25f82230009) (w 0x12010c021002a 0x624002405b995a 0xa3a039c0150b76 0x17242698b2703be)))))) (q (q (q (q (q (w 0x1540ac40758a92 0x8d403a805701d6 0x1560118073000a 0x542dd8223006d) (w 0x1baa02ac055000a 0x16ec02a80098012 0x1ea02ac021000a 0x1774002872d097e)) (q (w 0x8601080550e7e 0x3fc02b81f50e6d 0x8c02a803d0042 0xa9c55f4021800a) (w 0x15625a81ee807b 0x5e2039cdfd01a1 0x32b425182bb01ba 0xc4413f407587be))) (q (q (w 0x1ec2e6807480f7 0x5403487430e8e 0x75c1bb803e80eb 0x14741fc84190a2e) (w 0xf7c5ed828305f2 0x16bc3d487990f22 0x133411d801501a2 0xa6c00a8d4900aa)) (q (w 0x54002802100ea 0x540028d4900e6 0x352405e86e8802b 0x8200ac005002a) (w 0x5600a803f9552 0x5600a84b30095 0x252025c00113c1 0x8400a85f1046a)))) (q (q (q (w 0x8400a85f104d2 0x542f88269007e 0x20c4010403f8042 0x19c202ac03f0a5a) (w 0x5dc000804b0276 0x1401f853b00aa 0x33a00ac021002a 0x57436087150272)) (q (w 0x4da010c015001a 0xfe00a815f0b72 0x22a4010802901a1 0x540af85b9000a) (w 0x5745698d848053 0x2bc44098abe8097 0xa4025c04b00ab 0x12a014c01502ba))) (q (q (w 0xa401f404b82ba 0x25a42a080648053 0x1400a80290652 0x4e40858b3a8053) (w 0x3c088403f8a92 0x2be41a68c050816 0x1b04495800102ba 0x3064256400f8e2a)) (q (w 0x57c2dc806280cb 0x14ac0074063802a 0xfc4010803f0722 0x1b0403180291256) (w 0x4b4011800f802a 0x1400783330a7e 0x54014815f0b72 0x3e00a80630096))))) (q (q (q (q (w 0x564f180310d41 0x1b5439483950e85 0x4ac26f40218d3e 0x1403c800f02ae) (w 0x12011c00f0592 0x2f6c05740218042 0x8638a80208053 0x314135804300a5)) (q (w 0x259c26180d1002e 0x86a01fc00f000a 0x6b43b74043808e 0x16c350872d0c16) (w 0x14007803f00ee 0x8ca01fc0210e2a 0xa84441873d1872 0x122c00780af000a))) (q (q (w 0x6b40078005015e 0x310c0ac4047801e 0x11c02b80770b82 0x8438a8005007e) (w 0x11e07080d0807f 0x117c2ad82df1645 0x3740df8dce8097 0xfc260832f00b6)) (q (w 0x18e38a800f0396 0x37c175812b0095 0x3c03186a10e5a 0x368406840638e2a) (w 0x1ce0028e2f01be 0x1cc03ac45901a1 0x14c06f8e2e80e7 0x3c00280731b76)))) (q (q (q (w 0x1cc3b5804680e7 0x1c54002896700c6 0x16a031c03f0042 0x54396407380ee) (w 0x18c03b8d8300e6 0x8438a8005007e 0xfe00781ac802b 0x1c5400780050052)) (q (w 0x1a5c01086d305aa 0xc434b4029802a 0x5c0c18dce8063 0x72c260846b065e) (w 0xc406e80d1001e 0x2401486e10366 0x84369800512ce 0xa600a886b002a))) (q (q (w 0x1dc42a80430dd1 0x5434b86d30052 0x5600289670042 0x863a582370ea5) (w 0x8a014cbbd07b9 0xc6a018c015001a 0xa6007827d0052 0x2f6a018c0310da9)) (q (w 0x2bc011827d0aa2 0x14006800f0052 0x137a014c0150062 0x1c40114031801e) (w 0xa407880150062 0x144b380150c06 0xa637a8750802b 0x1aac3d78dd303e1))))))) (q (q (q (q (q (q (w 0x4043a840318e72 0x2f6c34f87290e92 0x1092021c0570986 0x37c0b84063801e) (w 0x1b5434f87290e8e 0xd842a483b30592 0x2bc5ed80ff08aa 0xecc16484c3000a)) (q (w 0x1d22038c00f002a 0x130c34f87470052 0x3c00a83b30592 0xb24261800517b6) (w 0x1c400780150766 0x18a014c00f015e 0xa600a80290a8a 0x1b5439480a50e8d))) (q (q (w 0x4a031c3b30592 0x140fc831304da 0x1ce4431873c80e3 0x18c03880050d3a) (w 0x130c03b80571842 0xecc1648029101a 0xc2031c00f002a 0x15c00280630086)) (q (w 0x541d982c90052 0x3c0644031801e 0x10e01880150a8a 0x1d1c37f834f0125) (w 0x18e36a869f0e52 0x1c2411285030579 0x30c18980130af2 0x5ba009c00f000a)))) (q (q (q (w 0x3440f68b8f0af2 0x2f2c009873d0cfa 0x3c1d982c9000a 0x18c0a980010a8a) (w 0x15c1bd82d114d6 0x27e4018854500ee 0x130c0218d83000a 0x3c00a83b30592)) (q (w 0x4e38a802908d2 0xc61ec8cbd0cf9 0x1408185df0e95 0x4c3a9888100c7) (w 0x3c00a83b30592 0x4a4013879080e7 0x3c1d982c9101a 0x1404b831280ef))) (q (q (w 0x3c1d982c9101e 0x4c014805700ea 0x10c40780730986 0x3c00a83b30592) (w 0x1a9c06f80a88053 0x14014853f0e6a 0xecc164804300e6 0x12014c00f002a)) (q (w 0x203c0148da7053a 0x541d982c90086 0x6d2014c013001e 0x146d086a90a76) (w 0xecc164800d0026 0x1cc0b4800f002a 0x3440680090052 0xb2400280130052))))) (q (q (q (q (w 0x2600780150766 0x1d4a009c00f085d 0x8f4181401580c6 0x149c4be829109e2) (w 0x11044c4838701f6 0x373c10c846d0faa 0x6fc09e8bab031a 0x1a402586f7007a)) (q (w 0x1402080b90c3a 0x150c05b821f0512 0xa60078009054a 0x262403585270159) (w 0x34f411283f30432 0x4f40c68bab0186 0x6fc029841107ba 0x1874034804b007a))) (q (q (w 0x2e405b832f06ea 0x3c00482a50546 0x140148d470982 0xa6004800f054a) (w 0x1403c800f03cd 0x10608387a2807b 0x2bc1ca803d0d49 0x1400781ad12ce)) (q (w 0x1a400280790226 0x2144023403d8012 0xa40048069007a 0x148a01ec00512ce) (w 0x1a401e872d00a6 0xf60078009000a 0x1a401e886b01f9 0x144b380290012)))) (q (q (q (w 0x5c3358da0807b 0x1a440780f90972 0x259c01480750012 0x1a401e880f000a) (w 0xf440780fd0012 0x1a4002802912ce 0xf600980298012 0x203c0028b7d0391)) (q (w 0x1a9a023c0690087 0x9ac02384911482 0xcbc0df805d01ba 0xa9430e80b70982) (w 0x115400b800f0012 0x2bc30e81bf1756 0x1a405b84c106ea 0x151401e821f0b32))) (q (q (w 0x24014800f054a 0x24152852d0326 0x97a023c00f007a 0x12e004800501da) (w 0x11c39a8a410e79 0x12c17b8bab08aa 0x13041ba821f0b32 0x2dc30e8545015e)) (q (w 0x24034800f054a 0x102014c03d0052 0x368406f826b12b6 0x143038da7002e) (w 0x1a023c029007a 0x203c00d404b8a02 0x24034803d0037 0xa422c8047808e)))))) (q (q (q (q (q (w 0x14fc068800900d2 0xf440780470e6a 0xa60048069000a 0x30201ec26b0391) (w 0xa40b08abb001e 0x218421340098012 0x310c61c84a68053 0x11e398872d0e6a)) (q (w 0x374075845f00ad 0x1ae0f4800480c7 0x165c03580010e85 0x2400780c5037e) (w 0x1d6095817c80e7 0x197427581c100c9 0x1d41db826715ce 0xd9433c812b108a))) (q (q (w 0x1d0c2a480010de6 0x1cc02b80eb195a 0x3c17d8017024a 0x1d343a8800503f2) (w 0x7e43a3888101a2 0x451a4065800a 0x3cc035817f044a 0x2bc06281bf0476)) (q (w 0x1ce004800f000a 0x8ec0bf85d31469 0x1d402d876e80eb 0xeda02dc0eb000a) (w 0x239434883ef1586 0x84c036806f095a 0x1c40cf82d706ca 0x3ac02d85490002)))) (q (q (q (w 0x3c17d807300ae 0x494303800503f2 0x1940028029002e 0x1dc15088508053) (w 0x19401482211b72 0xc2014c00503f2 0x4940cf85e5140a 0x42a4873905f6)) (q (w 0x3c0298057029e 0x4a442f80d10e7a 0x140fc800f00a6 0xa6014873d0e62) (w 0x2dac07482e913c9 0x3c42080a3009e 0x19f40da85490012 0x14541ec8c3907ce))) (q (q (w 0x7e444080208063 0x1ac3b94021800a 0x6fc6f287fd004e 0x140fc800f015e) (w 0x1ff46bd40278042 0x9c40682210972 0x8600281f90042 0x1cf439c84590061)) (q (w 0xa401087290e62 0x8601f800503f2 0x12013c0610971 0x37402e40298206) (w 0x32b451a8a5e8063 0xf74135880f000a 0x72c01884c1001e 0x1304007832f037e))))) (q (q (q (q (w 0x6fc1ee80590042 0x1304004800f0396 0xf400b40318042 0x143a480290366) (w 0x3ac021402981d6 0x9ac537801704d6 0x144fc80d1002e 0xc402b8029101e)) (q (w 0x275a014c021101e 0x2e0c240804f0092 0x19f40288d3d1462 0x100411483d907c2) (w 0x310c4fc8009013e 0x84398872d008e 0xa40298057000a 0x28400b8579001e))) (q (q (w 0x15c01087350e5a 0xc6014800f00a6 0x233a01ec155060d 0x69c05680b1030a) (w 0x140d7898303b2 0x36a021c009005a 0xb4c233812f157e 0xd32023c009001e)) (q (w 0x11c49a839106f6 0xf406e802b06b2 0x2dac01682910086 0x281416583d90cfa) (w 0x1427c8bdb0c1e 0x1cd439e87310012 0x4942bc805310be 0x40078017044a)))) (q (q (q (w 0x301445b8b328057 0x140c60881e100ce 0xd7c2418acf1612 0x6453580e50066) (w 0x1ce42a2837b05a2 0x5c2bc82250056 0x1cc439480210012 0xa402980570e7a)) (q (w 0x8240188001001e 0x27e4014873d0e6a 0x9b200cc021000a 0xc4c0758017004e) (w 0x5600289f9002a 0x1cdc39f81230e69 0x640478057002a 0x8440784c1001e))) (q (q (w 0x1401f808c802b 0x1400b826b1ae2 0x1414c80d10da6 0xf9436988690daa) (w 0xcaa00ac0150dd2 0x9f400480f5005e 0x5200cc00f038a 0x6407840218046)) (q (w 0x3c16485410c06 0x5600a8021000a 0x12641ce8259157d 0x140b981390033) (w 0x8600a892b0d82 0x4e449580190009 0x34200cc0150d82 0x170400280ef0042))))))))) (q (q (q (q (q (w 0x8600a815f013a 0x1704010801901f9 0x54077815f013a 0x16cc1e44019800a) (w 0x180c068801502be 0x1400a80ef0032 0x2dc0078044802b 0x15ec5854019802a)) (q (w 0x2437b81bf0032 0x2dc00782a50c3a 0x3cc1124021802a 0x6fc00c83dd00ba) (w 0xcbc152861d0012 0x130400a80b7001e 0x62010c0210033 0x660078021085e))) (q (q (w 0x3c09e84fb0015 0x740e6804a8017 0x146248b5b0016 0x2400a818b001e) (w 0x3c17d80190017 0x18c656401d8dee 0x146d380e108b2 0x8600a8069001e)) (q (w 0x84068818110a1 0x23c2bd819d027a 0x1a4004800d037e 0x1bdc6a482fb0032) (w 0x74341800511ba 0x360078015035a 0x352400c803901a1 0x1a44068057000a)))) (q (q (q (w 0x34c0994021802a 0x74006880d0042 0x3c00281ad006e 0x3600c801500d2) (w 0x7ac09383870a09 0x2400281d3003e 0x2f1a00ec01500d2 0x1c12e801d1baa)) (q (w 0x62c001802d0876 0x42001c009002a 0x34ac6bd811b00f2 0x3640688da701c2) (w 0x23c02b880f000a 0x64007800d0982 0x23b2003c01500d2 0x226c131800b0c3a))) (q (q (w 0x62c37b800700be 0x3400c80150012 0x240c38054800f 0x34c01a400b802a) (w 0x203c01b8005000e 0x3c00684c1011e 0x1e00a80690032 0x9426080e913c9)) (q (w 0x64004800f037e 0x46003800d8002 0x377a009c013000d 0x115c00184af0596) (w 0x12e42bc817b09f2 0x62c0208d7b024a 0xea001c009002a 0x4400a8069101a))))) (q (q (q (q (w 0x6400180d0803b 0x203402b80070002 0x744008801500d2 0x72000c0050026) (w 0x600c80011a56 0x36f46d38d0908b1 0x400c8069000a 0x4c0e880d1002a)) (q (w 0x140068057101a 0xe003801500d2 0x36140ae80550029 0x22000c0010006) (w 0x1c0d68019009a 0x56a001c00f002a 0xbbc0378c350256 0x116400b8dbd01d6))) (q (q (w 0x72c02b8019000a 0x1a400780071532 0x12e2004c003002a 0x15c00c800906be) (w 0x3c0038a990396 0x2c0018d8500d2 0x1aca004c0150002 0x6400486eb017e)) (q (w 0x3c54c81cb00ae 0xc6c2800700d2 0x2600a80010016 0x140048d370db9) (w 0x1c54c81cb00ae 0xc6c28069001e 0xe00a80010016 0x1a400781ad0035)))) (w 0x18001002a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h79 h93 h94 h95 h97 h109 h111 h112 h114 h117 h124 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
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
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2573144 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1108 82),Z2064,(R u63 Z3234 63)⟩,⟨Z333,(R u93 Z1280 93),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3904⟩,⟨(R Z563 u79 79),(R (R (R u93 Z1494 93) u94 94) u95 95),Z2680,(R Z4007 u117 117)⟩,⟨Z796,(R u98 Z1836 98),Z2941,Z4121⟩⟩,⟨⟨(R u65 Z126 65),Z1167,(R u98 Z2151 98),(R u63 Z3265 63)⟩,⟨Z388,Z1350,(R u63 Z2388 63),Z3928⟩,⟨Z613,(R u63 Z1563 63),Z2795,Z4030⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z2998,(R Z4156 u124 124)⟩⟩,⟨⟨(R u1 Z205 1),Z1200,Z2205,Z3488⟩,⟨(R u65 Z443 65),(R Z1389 u95 95),(R (R (R Z2537 u97 97) u114 114) u117 117),(R Z3952 u112 112)⟩,⟨Z701,(R u34 (R u1 Z1668 1) 34),(R u63 Z2826 63),Z4065⟩,⟨Z953,Z1988,(R u63 Z3037 63),Z953⟩⟩,⟨⟨Z287,Z1227,Z2242,Z3756⟩,⟨Z519,Z1411,Z2632,(R Z3975 u79 79)⟩,⟨Z779,Z1789,Z2898,Z4097⟩,⟨(R u82 Z1007 82),Z2020,(R u63 Z3135 63),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1121 82),(R u109 Z2096 109),(R u63 Z3238 63)⟩,⟨(R Z347 u79 79),(R u18 Z1297 18),Z2343,Z3912⟩,⟨Z594,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z2699 u114 114) u124 124),Z4012⟩,⟨Z817,(R u98 Z1840 98),Z2948,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1177 u95 95),(R u98 Z2160 98),(R u63 Z3269 63)⟩,⟨Z400,(R Z1367 u155 155),(R u63 Z2401 63),(R Z3935 u117 117)⟩,⟨Z617,Z1606,(R (R Z2802 u114 114) u117 117),Z4035⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),(R (R Z3015 u114 114) u124 124),(R (R Z4160 u117 117) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z1212,Z2216,Z3559⟩,⟨(R u65 Z450 65),(R Z1393 u95 95),(R u34 (R u18 Z2557 18) 34),Z3958⟩,⟨(R Z720 u94 94),(R u98 Z1736 98),(R u127 Z2849 127),Z4073⟩,⟨Z963,Z1996,(R u127 Z3061 127),Z963⟩⟩,⟨⟨(R Z296 u66 66),Z1234,(R (R Z2272 u112 112) u124 124),Z3823⟩,⟨Z530,Z1423,Z2640,(R (R Z3979 u79 79) u124 124)⟩,⟨Z783,(R Z1793 u97 97),(R Z2907 u128 128),(R Z4105 u112 112)⟩,⟨(R u82 Z1011 82),Z2040,(R Z3199 u190 190),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1151 u151 151),Z2106,(R u63 Z3242 63)⟩,⟨(R Z352 u79 79),(R u82 Z1322 82),(R u109 Z2361 109),(R Z3916 u124 124)⟩,⟨Z599,Z1514,(R Z2726 u181 181),Z4019⟩,⟨(R (R Z827 u79 79) u112 112),(R u109 Z1880 109),(R Z2960 u125 125),(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨Z175,Z1182,(R Z2191 u171 171),(R u63 Z3273 63)⟩,⟨Z404,Z1375,(R Z2457 u176 176),Z3939⟩,⟨(R u93 Z650 93),Z1649,(R u63 Z2811 63),(R Z4041 u112 112)⟩,⟨Z924,(R u98 Z1950 98),(R u63 Z3023 63),Z4164⟩⟩,⟨⟨(R u65 Z237 65),Z1216,(R Z2221 u111 111),Z3613⟩,⟨Z489,Z1398,(R Z2615 u179 179),(R Z3963 u79 79)⟩,⟨(R Z745 u143 143),Z1763,Z2859,(R Z4077 u124 124)⟩,⟨Z967,(R Z2006 u111 111),Z3079,Z967⟩⟩,⟨⟨Z309,Z1251,(R u109 Z2309 109),Z3868⟩,⟨Z546,Z1432,Z2644,Z3984⟩,⟨Z787,Z1799,Z2912,Z4111⟩,⟨Z1039,Z2047,(R (R Z3224 u125 125) u128 128),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1156,(R u34 Z2128 34),(R u63 Z3246 63)⟩,⟨Z373,(R u82 Z1334 82),(R u109 Z2365 109),Z3921⟩,⟨Z608,(R Z1521 u29 29),Z2757,(R Z4025 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1901 u97 97) u117 117),Z2965,(R Z4149 u124 124)⟩⟩,⟨⟨Z187,Z1190,Z2198,Z3324⟩,⟨(R u1 Z423 1),Z1382,(R Z2461 u176 176),Z3944⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u63 Z2820 63),Z4046⟩,⟨Z949,(R Z1983 u167 167),(R u63 Z3030 63),Z949⟩⟩,⟨⟨Z275,Z1223,Z2230,Z3641⟩,⟨(R Z509 u66 66),Z1403,Z2621,(R Z3969 u79 79)⟩,⟨(R Z749 u143 143),Z1779,(R Z2884 u184 184),(R Z4085 u112 112)⟩,⟨(R u82 Z997 82),Z2011,(R Z3094 u188 188),(R u82 Z997 82)⟩⟩,⟨⟨Z320,(R u93 Z1268 93),(R (R u109 Z2324 109) u111 111),Z3899⟩,⟨Z558,(R Z1444 u124 124),Z2652,Z3996⟩,⟨Z792,(R u98 Z1826 98),(R Z2934 u185 185),Z4116⟩,⟨(R Z1072 u117 117),(R Z2059 u112 112),(R (R Z3228 u94 94) u125 125),(R Z1072 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1109 82),(R u109 Z2091 109),(R u63 Z3235 63)⟩,⟨Z336,Z1285,Z2329,Z3906⟩,⟨(R Z564 u79 79),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2692,(R Z4008 u117 117)⟩,⟨Z797,(R u98 Z1837 98),Z2942,(R Z4122 u124 124)⟩⟩,⟨⟨(R u65 Z127 65),Z1168,(R u98 Z2152 98),(R u63 Z3266 63)⟩,⟨Z391,(R Z1363 u155 155),(R u63 Z2390 63),Z3929⟩,⟨Z614,(R u63 Z1571 63),Z2799,Z4031⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z3001,Z4157⟩⟩,⟨⟨(R u1 Z211 1),Z1202,Z2210,Z3493⟩,⟨(R u65 Z446 65),(R Z1390 u95 95),(R (R Z2538 u97 97) u114 114),Z3955⟩,⟨Z704,(R u34 (R u1 Z1669 1) 34),(R u127 Z2837 127),Z4067⟩,⟨Z960,Z1990,(R u127 Z3055 127),Z960⟩⟩,⟨⟨Z288,Z1228,Z2253,Z3774⟩,⟨Z522,Z1412,Z2633,(R (R Z3976 u79 79) u117 117)⟩,⟨Z780,Z1790,Z2901,(R Z4099 u124 124)⟩,⟨(R u82 Z1008 82),Z2021,Z3177,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1126 u94 94),(R u109 Z2097 109),(R u63 Z3239 63)⟩,⟨(R Z348 u79 79),(R u18 Z1299 18),Z2344,(R Z3913 u117 117)⟩,⟨Z595,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2705,(R Z4014 u124 124)⟩,⟨Z820,(R u98 Z1841 98),Z2954,(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨Z139,(R Z1179 u95 95),(R u98 Z2161 98),(R u63 Z3270 63)⟩,⟨Z401,Z1369,(R u63 Z2402 63),Z3936⟩,⟨Z618,(R Z1629 u160 160),(R (R Z2804 u114 114) u117 117),Z4036⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),(R (R Z3017 u114 114) u124 124),(R Z4161 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),Z1213,(R Z2217 u111 111),Z3560⟩,⟨(R u65 Z452 65),Z1394,(R u34 (R u18 Z2561 18) 34),(R Z3959 u124 124)⟩,⟨(R Z721 u94 94),(R u98 Z1739 98),(R u127 Z2850 127),(R Z4074 u117 117)⟩,⟨Z964,Z1997,(R u127 Z3062 127),Z964⟩⟩,⟨⟨(R Z298 u66 66),Z1235,(R (R Z2274 u112 112) u124 124),Z3848⟩,⟨Z531,Z1425,Z2641,(R Z3980 u79 79)⟩,⟨Z784,(R Z1794 u97 97),(R Z2909 u128 128),Z4108⟩,⟨Z1021,Z2041,(R Z3200 u190 190),Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1153 u151 151),(R u109 Z2109 109),(R u63 Z3243 63)⟩,⟨Z353,(R u82 Z1323 82),(R u109 Z2362 109),Z3917⟩,⟨Z605,Z1515,Z2753,Z4020⟩,⟨(R u18 (R u1 Z838 1) 18),Z1882,(R Z2961 u125 125),(R Z4140 u112 112)⟩⟩,⟨⟨Z176,Z1184,(R Z2193 u171 171),(R u63 Z3274 63)⟩,⟨Z405,Z1376,(R Z2458 u176 176),(R Z3940 u79 79)⟩,⟨(R u109 Z651 109),(R (R Z1653 u94 94) u95 95),(R u63 Z2814 63),Z4042⟩,⟨Z935,Z1958,(R u63 Z3024 63),(R Z4165 u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z1217,(R Z2222 u111 111),Z3633⟩,⟨Z495,Z1399,(R Z2616 u179 179),(R Z3964 u79 79)⟩,⟨(R Z746 u143 143),Z1768,(R Z2880 u184 184),Z4078⟩,⟨Z969,(R Z2008 u111 111),Z3081,Z969⟩⟩,⟨⟨Z310,(R Z1260 u29 29),(R u109 Z2311 109),Z3895⟩,⟨Z547,Z1437,Z2645,Z3988⟩,⟨Z789,(R u34 Z1802 34),Z2919,(R Z4112 u124 124)⟩,⟨(R u93 Z1051 93),Z2053,(R (R (R Z3225 u94 94) u125 125) u128 128),(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1158,(R u34 Z2134 34),(R (R u63 Z3247 63) u191 191)⟩,⟨Z380,(R Z1337 u94 94),Z2374,Z3922⟩,⟨Z610,(R Z1525 u29 29),Z2768,Z4026⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),Z2966,(R Z4153 u117 117)⟩⟩,⟨⟨(R Z190 u66 66),Z1191,Z2199,Z3325⟩,⟨(R u65 Z434 65),Z1383,Z2488,Z3946⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z1657 u95 95) u128 128),(R u63 Z2821 63),Z4047⟩,⟨Z950,(R Z1984 u167 167),(R u63 Z3031 63),Z950⟩⟩,⟨⟨Z277,Z1224,Z2233,Z3644⟩,⟨(R Z510 u66 66),Z1404,Z2623,(R Z3970 u79 79)⟩,⟨(R Z750 u143 143),Z1780,Z2889,Z4091⟩,⟨(R u82 Z998 82),Z2013,(R Z3096 u188 188),(R u82 Z998 82)⟩⟩,⟨⟨Z329,(R u93 Z1273 93),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3900⟩,⟨(R Z559 u79 79),(R Z1445 u124 124),Z2670,(R Z3999 u112 112)⟩,⟨Z793,(R u98 Z1827 98),(R Z2935 u185 185),Z4118⟩,⟨(R u18 Z1081 18),(R Z2061 u112 112),(R (R Z3229 u94 94) u128 128),(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1114 82),Z2093,(R u63 Z3236 63)⟩,⟨Z342,Z1288,Z2341,Z3907⟩,⟨Z565,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R Z2694 u114 114) u124 124),Z4010⟩,⟨Z814,(R u98 Z1838 98),Z2946,Z4123⟩⟩,⟨⟨(R u65 Z128 65),Z1171,(R u98 Z2154 98),(R u63 Z3267 63)⟩,⟨Z395,(R Z1364 u155 155),(R u63 Z2392 63),(R Z3931 u112 112)⟩,⟨Z615,(R u63 Z1572 63),(R (R Z2800 u114 114) u117 117),(R Z4032 u124 124)⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),Z3010,(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1210,Z2211,Z3495⟩,⟨(R u65 Z447 65),Z1391,(R (R (R Z2539 u97 97) u114 114) u117 117),(R Z3956 u117 117)⟩,⟨(R Z718 u94 94),(R u34 (R Z1729 u2 2) 34),(R u127 Z2840 127),Z4068⟩,⟨Z961,Z1991,(R u127 Z3056 127),Z961⟩⟩,⟨⟨Z293,Z1230,Z2258,Z3794⟩,⟨Z524,Z1413,Z2636,(R Z3977 u79 79)⟩,⟨Z781,Z1791,Z2904,Z4101⟩,⟨(R u82 Z1009 82),Z2028,Z3197,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1129,(R u109 Z2102 109),(R u63 Z3240 63)⟩,⟨(R Z350 u79 79),(R u18 Z1303 18),Z2345,Z3914⟩,⟨Z597,Z1512,(R Z2721 u181 181),Z4016⟩,⟨(R (R Z825 u79 79) u112 112),Z1850,Z2958,(R Z4137 u112 112)⟩⟩,⟨⟨Z172,(R Z1180 u95 95),(R u98 Z2163 98),(R u63 Z3271 63)⟩,⟨Z402,Z1370,Z2440,Z3937⟩,⟨Z619,(R Z1630 u160 160),Z2806,Z4038⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1948 98),Z3018,Z4162⟩⟩,⟨⟨(R u65 Z232 65),Z1214,(R Z2218 u111 111),Z3602⟩,⟨Z455,Z1395,Z2594,Z3960⟩,⟨(R Z722 u94 94),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2852 127),Z4075⟩,⟨Z965,Z2000,(R u127 Z3063 127),Z965⟩⟩,⟨⟨Z300,Z1239,(R (R Z2275 u112 112) u124 124),Z3854⟩,⟨Z541,Z1426,Z2642,Z3982⟩,⟨Z785,(R Z1795 u97 97),(R Z2910 u128 128),(R Z4109 u117 117)⟩,⟨Z1023,Z2043,(R Z3201 u190 190),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1154 u151 151),(R Z2114 u97 97),(R u63 Z3244 63)⟩,⟨Z362,(R u82 Z1328 82),(R u109 Z2363 109),Z3918⟩,⟨Z606,Z1516,Z2755,Z4022⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1887 109),(R Z2963 u125 125),(R Z4143 u117 117)⟩⟩,⟨⟨Z184,Z1187,(R Z2195 u171 171),Z3317⟩,⟨(R u1 Z417 1),Z1377,(R Z2459 u176 176),Z3942⟩,⟨(R u93 Z652 93),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u63 Z2815 63),Z4044⟩,⟨Z936,(R Z1979 u167 167),(R u63 Z3025 63),Z4166⟩⟩,⟨⟨(R u65 Z239 65),Z1218,Z2223,Z3635⟩,⟨Z497,Z1400,(R Z2619 u179 179),(R Z3966 u79 79)⟩,⟨(R Z747 u143 143),Z1777,(R Z2881 u184 184),Z4079⟩,⟨Z970,(R Z2009 u111 111),(R Z3092 u188 188),Z970⟩⟩,⟨⟨Z314,(R u93 Z1262 93),(R u109 Z2320 109),Z3896⟩,⟨Z548,(R Z1442 u124 124),Z2646,Z3991⟩,⟨Z790,(R u34 Z1811 34),Z2922,Z4113⟩,⟨(R u93 Z1057 93),Z2056,(R (R (R Z3226 u94 94) u125 125) u128 128),(R u93 Z1057 93)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1159,(R u98 Z2145 98),(R u127 Z3257 127)⟩,⟨Z382,Z1341,Z2375,Z3923⟩,⟨Z611,(R u63 Z1560 63),Z2793,Z4028⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z2990,Z4154⟩⟩,⟨⟨(R Z191 u66 66),Z1192,Z2200,Z3327⟩,⟨(R u65 Z437 65),Z1387,Z2499,Z3947⟩,⟨(R u109 (R u93 Z664 93) 109),(R u34 (R u1 Z1663 1) 34),(R u63 Z2823 63),(R Z4048 u124 124)⟩,⟨Z951,Z1985,(R u63 Z3035 63),Z951⟩⟩,⟨⟨Z281,Z1225,Z2236,Z3651⟩,⟨Z512,Z1406,Z2629,(R (R Z3972 u79 79) u112 112)⟩,⟨Z777,Z1781,Z2895,(R Z4093 u117 117)⟩,⟨(R u82 Z999 82),Z2016,(R u63 Z3125 63),(R u82 Z999 82)⟩⟩,⟨⟨Z330,(R u93 Z1274 93),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3901⟩,⟨(R Z560 u79 79),(R Z1446 u124 124),Z2671,(R Z4000 u112 112)⟩,⟨Z794,(R u98 Z1828 98),(R Z2938 u185 185),(R Z4119 u117 117)⟩,⟨(R u18 Z1087 18),(R Z2062 u112 112),(R u63 Z3232 63),(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1115 82),Z2094,(R u63 Z3237 63)⟩,⟨Z345,(R u18 Z1293 18),Z2342,(R Z3909 u112 112)⟩,⟨Z593,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z2697 u114 114) u124 124),Z4011⟩,⟨Z815,(R u98 Z1839 98),Z2947,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1176 u95 95),(R u98 Z2157 98),(R u63 Z3268 63)⟩,⟨Z399,(R Z1366 u155 155),(R u63 Z2399 63),Z3934⟩,⟨Z616,(R u63 Z1573 63),(R (R Z2801 u114 114) u117 117),Z4033⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),(R (R Z3013 u114 114) u124 124),(R Z4159 u117 117)⟩⟩,⟨⟨(R u65 Z226 65),Z1211,Z2212,Z3496⟩,⟨(R u65 Z449 65),(R Z1392 u95 95),(R u34 (R u18 Z2551 18) 34),Z3957⟩,⟨Z719,(R u98 Z1735 98),(R u127 Z2841 127),(R Z4070 u112 112)⟩,⟨Z962,Z1994,(R u127 Z3057 127),Z962⟩⟩,⟨⟨(R Z295 u66 66),Z1231,(R (R Z2270 u112 112) u124 124),Z3799⟩,⟨Z525,Z1421,Z2639,(R Z3978 u79 79)⟩,⟨Z782,Z1792,(R Z2906 u128 128),Z4103⟩,⟨(R u82 Z1010 82),Z2031,(R Z3198 u190 190),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1139,(R u109 Z2103 109),(R u63 Z3241 63)⟩,⟨(R Z351 u79 79),(R u82 Z1316 82),(R Z2354 u45 45),Z3915⟩,⟨Z598,Z1513,(R Z2722 u181 181),Z4017⟩,⟨(R (R Z826 u79 79) u112 112),Z1852,(R Z2959 u125 125),(R Z4138 u112 112)⟩⟩,⟨⟨Z174,(R Z1181 u95 95),Z2170,(R u63 Z3272 63)⟩,⟨Z403,Z1371,(R Z2456 u176 176),(R Z3938 u124 124)⟩,⟨Z620,(R Z1631 u160 160),(R u63 Z2808 63),Z4039⟩,⟨Z917,(R u98 Z1949 98),(R u63 Z3019 63),(R Z4163 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z1215,(R Z2219 u111 111),Z3603⟩,⟨Z486,Z1397,Z2596,(R Z3962 u79 79)⟩,⟨(R Z723 u94 94),Z1746,(R Z2855 u117 117),Z4076⟩,⟨Z966,(R Z2005 u111 111),(R Z3068 u124 124),Z966⟩⟩,⟨⟨Z308,Z1245,(R u109 Z2307 109),Z3866⟩,⟨Z542,Z1428,Z2643,Z3983⟩,⟨Z786,(R Z1796 u97 97),(R Z2911 u128 128),Z4110⟩,⟨Z1027,Z2044,Z3220,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1155 u151 151),Z2117,(R u63 Z3245 63)⟩,⟨Z363,(R u82 Z1329 82),(R u109 Z2364 109),(R Z3919 u79 79)⟩,⟨Z607,Z1520,Z2756,Z4023⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z1893 109),(R Z2964 u125 125),Z4147⟩⟩,⟨⟨Z185,Z1188,(R Z2196 u171 171),Z3319⟩,⟨(R u1 Z420 1),Z1381,(R Z2460 u176 176),Z3943⟩,⟨(R u109 Z653 109),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u63 Z2817 63),(R Z4045 u117 117)⟩,⟨Z948,(R Z1982 u167 167),(R u63 Z3029 63),(R Z4167 u124 124)⟩⟩,⟨⟨Z244,Z1222,Z2229,Z3639⟩,⟨Z498,Z1401,(R Z2620 u179 179),(R Z3967 u79 79)⟩,⟨(R Z748 u143 143),Z1778,(R Z2883 u184 184),Z4081⟩,⟨(R u18 Z985 18),(R Z2010 u111 111),(R Z3093 u188 188),(R u18 Z985 18)⟩⟩,⟨⟨Z317,(R u93 Z1267 93),(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3897 u79 79)⟩,⟨Z554,(R Z1443 u124 124),Z2647,Z3995⟩,⟨Z791,(R u34 Z1813 34),(R Z2933 u185 185),(R Z4115 u112 112)⟩,⟨(R u93 Z1063 93),(R Z2058 u112 112),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u93 Z1063 93)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1161,(R u98 Z2148 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128)⟩,⟨Z383,Z1344,(R Z2381 u112 112),Z3925⟩,⟨Z612,(R u63 Z1562 63),Z2794,(R Z4029 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2997,Z4155⟩⟩,⟨⟨(R Z193 u66 66),Z1197,Z2204,Z3328⟩,⟨(R u65 Z440 65),(R Z1388 u95 95),Z2511,Z3950⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R u63 Z2824 63),Z4049⟩,⟨Z952,Z1987,(R u63 Z3036 63),Z952⟩⟩,⟨⟨Z282,Z1226,Z2241,Z3745⟩,⟨Z518,Z1407,Z2630,(R Z3973 u79 79)⟩,⟨Z778,Z1782,Z2897,Z4095⟩,⟨(R u82 Z1000 82),Z2019,(R u63 Z3126 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z332,Z1277,(R (R u109 Z2327 109) u125 125),Z3903⟩,⟨(R Z561 u79 79),(R u93 Z1490 93),Z2679,Z4006⟩,⟨Z795,(R u98 Z1829 98),Z2940,Z4120⟩,⟨(R u82 Z1103 82),(R Z2063 u112 112),(R u63 Z3233 63),(R u82 Z1103 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
