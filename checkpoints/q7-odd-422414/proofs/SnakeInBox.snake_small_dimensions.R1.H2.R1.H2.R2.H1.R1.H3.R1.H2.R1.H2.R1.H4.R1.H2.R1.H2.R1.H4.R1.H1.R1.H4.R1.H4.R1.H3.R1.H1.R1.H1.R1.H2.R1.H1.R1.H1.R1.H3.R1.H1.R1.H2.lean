import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2577926 : Store4 := (node (node (node (node (node (lf 548871) (lf 127005875298439) (lf 423382350740144198) (lf 16376463576)) (node (lf 918828892453707914) (lf 106114751783057) (lf 1761367) (lf 9663922192)) (node (lf 100615582834835) (lf 35737953542169) (lf 123709890863261) (lf 12886237248)) (node (lf 1318945) (lf 680003) (lf 549497984988561450) (lf 15033983072))) (node (node (lf 9597689991) (lf 58827831894059) (lf 53331750412305) (lf 1007735)) (node (lf 113811198697611) (lf 63225475784723) (lf 118211594469526) (lf 10939990040)) (node (lf 119307280507029) (lf 103366643761306) (lf 4722803382616941264928) (lf 102266258800686)) (node (lf 53330676293661) (lf 1630279) (lf 131956832059566) (lf 14362124374))) (node (node (lf 110511187370119) (lf 15906250925) (lf 132505178579089) (lf 3293449)) (node (lf 7674638256168252833928) (lf 8929061901273753084066) (lf 14564384921) (lf 95667980976156)) (node (lf 32437673615371) (lf 12953559221) (lf 893029) (lf 113261912113206)) (node (lf 1008894837687255184) (lf 14564270279) (lf 1990771) (lf 16241279082))) (node (node (lf 11476787339) (lf 11745419407) (lf 16309215443) (lf 3211591)) (node (lf 86321931657363) (lf 4353710855362368127014) (lf 14765605018) (lf 12482723870)) (node (lf 121506572230797) (lf 4228243487) (lf 1044962122311188646) (lf 133053390143546)) (node (lf 1482921) (lf 927853687049044106) (lf 16443662517) (lf 1482921)))) (node (node (node (lf 1335431) (lf 7046766631) (lf 114912858300615) (lf 16443613405)) (node (lf 43432789811215) (lf 132504104607917) (lf 4353854988144777773078) (lf 102264245534736)) (node (lf 118209782161559) (lf 67624059232299) (lf 6510338135) (lf 14362001443)) (node (lf 53328528793629) (lf 1728707) (lf 13429734148748914294828) (lf 1597546))) (node (node (lf 10134610055) (lf 102816082649227) (lf 62128917192721) (lf 974911)) (node (lf 927837190414786694) (lf 63225878437907) (lf 53332287348761) (lf 105563317338136)) (node (lf 119307817394325) (lf 35738221912093) (lf 123709622460577) (lf 113261375242286)) (node (lf 53330676293649) (lf 113812943986823) (lf 576522881959002160) (lf 133055269191766))) (node (node (lf 900803498022609030) (lf 8707709976289488486540) (lf 8855446076609906966728) (lf 3260709)) (node (lf 10134659219) (lf 4094107701) (lf 15101272265) (lf 10469531676)) (node (lf 10537361547) (lf 12685058205) (lf 531481937547378726) (lf 12214681654)) (node (lf 319523) (lf 15638077641) (lf 4501528034770401509426) (lf 319523))) (node (node (lf 13624500363) (lf 35737416622121) (lf 8929188018558074372242) (lf 3277145)) (node (lf 954848893111279762) (lf 100617327796375) (lf 53332555702301) (lf 13825064990)) (node (lf 6936696433977169445004) (lf 4722659250934311747616) (lf 15638257865) (lf 117660629778496)) (node (lf 30239724216359) (lf 14027432139) (lf 7986896983) (lf 30239724216359)))) (node (node (node (lf 1597579) (lf 11879653513) (lf 14027448463) (lf 16376496316)) (node (lf 25840603750407) (lf 132503030800529) (lf 119311441748167) (lf 117657408552976)) (node (lf 963853893275631750) (lf 4501284810151336165402) (lf 6376054815) (lf 15435874339)) (node (lf 35736342749201) (lf 696387) (lf 15906480301) (lf 16241942642))) (node (node (lf 13355901063) (lf 1417261) (lf 123709085573321) (lf 8657969217)) (node (lf 97316511015053) (lf 133602945179827) (lf 123709622509781) (lf 117657945423896)) (node (lf 972865490711134356) (lf 106115557187741) (lf 123709555343520) (lf 126455514972206)) (node (lf 106113677893777) (lf 118211393151111) (lf 16175177937) (lf 131956428636256))) (node (node (lf 2885804043) (lf 279249568330465294) (lf 8855446076609906933904) (lf 3326247)) (node (lf 10403111059) (lf 12685058197) (lf 8265118743802991411352) (lf 123155772080156)) (node (lf 837755303000948874) (lf 4362592311) (lf 128108608643271) (lf 12482797626)) (node (lf 1400995) (lf 15638012041) (lf 134156727894226) (lf 1400995))) (node (node (lf 112709673787531) (lf 62126769446953) (lf 16443416787) (lf 3342701)) (node (lf 17044108140563) (lf 100617260679318) (lf 15101304989) (lf 15435874334)) (node (lf 8117414155484147122316) (lf 106115489988768) (lf 16175145129) (lf 12885770304)) (node (lf 56628003266567) (lf 14832771277) (lf 7986667575) (lf 56628003266567)))) (node (node (node (lf 1105927) (lf 1400875) (lf 936862535504150670) (lf 1056891)) (node (lf 96216999387275) (lf 1466419) (lf 118761685926086) (lf 131951059927056)) (node (lf 1253401) (lf 103916399583387) (lf 3579091739248066953248) (lf 16107462768)) (node (lf 35736342732825) (lf 1679561) (lf 1974447) (lf 13825294414))) (node (node (lf 84122371432583) (lf 11611234445) (lf 123709085573265) (lf 3195139)) (node (lf 7674566190327676371080) (lf 133603213631667) (lf 15101272279) (lf 131951596797976)) (node (lf 1269787) (lf 103916399599773) (lf 126459072495778) (lf 102266795671606)) (node (lf 123705863905425) (lf 8486466154191170060422) (lf 16174948529) (lf 15435907174))) (node (node (lf 10403029131) (lf 11879702695) (lf 133605092925651) (lf 3350935)) (node (lf 14161240211) (lf 1499191) (lf 14161633435) (lf 133051376877596)) (node (lf 121506840682651) (lf 4228341807) (lf 128108608413863) (lf 123157785346106)) (node (lf 1384611) (lf 13893214411) (lf 2007157) (lf 1384611))) (node (node (lf 112711552868493) (lf 132503030849709) (lf 14564368533) (lf 3187075)) (node (lf 47832447000599) (lf 31339772813337) (lf 1810589) (lf 11677319203)) (node (lf 3468267126628559306774) (lf 12953452704) (lf 67627280850987) (lf 13826023502)) (node (lf 100616656707719) (lf 14832738445) (lf 1999080) (lf 100616656707719))))) (node (node (node (node (lf 9518817198302440800262) (lf 8486285992611741450374) (lf 423382350740144142) (lf 8255332459)) (node (lf 918828892453732493) (lf 132504104607919) (lf 65426915254295) (lf 10939924496)) (node (lf 118207768879251) (lf 35737953443865) (lf 15101304989) (lf 1335363)) (node (lf 18144022470681) (lf 811075) (lf 1941613) (lf 15435874371))) (node (node (lf 10134560903) (lf 58827026554891) (lf 62127843434513) (lf 1007711)) (node (lf 783705509597364358) (lf 32439284424723) (lf 1777753) (lf 95667712540696)) (node (lf 88520954929289) (lf 102816283967642) (lf 123709890961617) (lf 105564793733166)) (node (lf 35736342700049) (lf 56630687948871) (lf 1974385) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 12684992653) (lf 132506252353737) (lf 3162391)) (node (lf 1204243) (lf 8929043885775664726162) (lf 15101272277) (lf 100066027552796)) (node (lf 102814874558611) (lf 106115557073053) (lf 1892455) (lf 117659958689846)) (node (lf 1008911880453062808) (lf 15638012103) (lf 4501537042520553046098) (lf 133057014022256))) (node (node (lf 13624270987) (lf 792729753094504590) (lf 14430134419) (lf 3342663)) (node (lf 117108257235091) (lf 4353710855362368126998) (lf 14094516378) (lf 12885426206)) (node (lf 103914386137229) (lf 1581121) (lf 1908841) (lf 12885450816)) (node (lf 1482925) (lf 1679437) (lf 2007253) (lf 1482925)))) (node (node (node (lf 1597575) (lf 11879653543) (lf 14027448523) (lf 16443613373)) (node (lf 43433863553039) (lf 132503030833297) (lf 4353827965996922093590) (lf 105562780467216)) (node (lf 118209782145171) (lf 2287666513556575436826) (lf 6510338127) (lf 14362632278)) (node (lf 18144022437905) (lf 1859779) (lf 16175177933) (lf 16107044931))) (node (node (lf 11208351879) (lf 837765199746654370) (lf 123709085573325) (lf 778303)) (node (lf 927837190347636870) (lf 92487031319405306755432466) (lf 53332287332377) (lf 10201096216)) (node (lf 119307280490633) (lf 11658617006051033448476) (lf 123709823844560) (lf 117659421818926)) (node (lf 88521223381137) (lf 127008023060679) (lf 576522881958805552) (lf 15033213024))) (node (node (lf 900812294115631238) (lf 1433647) (lf 8265082710607389065360) (lf 3309861)) (node (lf 10403094675) (lf 12685058227) (lf 123709622395033) (lf 13087506460)) (node (lf 12550643867) (lf 12684992669) (lf 531481937547149350) (lf 131953610063926)) (node (lf 352291) (lf 14027399305) (lf 4501537041969656250418) (lf 352291))) (node (node (lf 7453250302387237781643) (lf 35737416622097) (lf 6241853525) (lf 3318163)) (node (lf 954862087250813074) (lf 100617260679318) (lf 15101305045) (lf 14362001438)) (node (lf 8117288054694580748428) (lf 4722659250934311682080) (lf 15638257833) (lf 123158187999296)) (node (lf 56628003282983) (lf 14832738507) (lf 7986896951) (lf 56628003282983)))) (node (node (node (lf 1335443) (lf 15637815465) (lf 13893198023) (lf 16376365244)) (node (lf 43432789794823) (lf 132504104607889) (lf 119311441748119) (lf 123154966773776)) (node (lf 963870386017198226) (lf 4501284809600976371738) (lf 6375989279) (lf 15436374118)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 131957301805228) (lf 117661569302606))) (node (node (lf 13356032135) (lf 4094009387) (lf 132505178595529) (lf 8657838145)) (node (lf 114910844559503) (lf 102816485367955) (lf 14564384981) (lf 123155503644696)) (node (lf 972861642219094152) (lf 12953559227) (lf 1013430876934635680) (lf 11677810734)) (node (lf 123705863938193) (lf 127008023044231) (lf 16175177905) (lf 133055940280416))) (node (node (lf 2885902347) (lf 279249018239107086) (lf 8855446076609772716176) (lf 3309875)) (node (lf 12013723795) (lf 16443220149) (lf 14832787659) (lf 126454307012636)) (node (lf 1286173) (lf 4362592303) (lf 128108608643239) (lf 13087752250)) (node (lf 1466531) (lf 8560262142083443769480) (lf 134156727894194) (lf 1466531))) (node (node (lf 112710479093899) (lf 62126769446929) (lf 14295916693) (lf 3285391)) (node (lf 17044108140551) (lf 12282282134) (lf 1810645) (lf 868382)) (node (lf 8117414157133615890572) (lf 12953551024) (lf 15638012073) (lf 131954281152576)) (node (lf 88859811120682653817520134) (lf 15906513101) (lf 13798700558169410289718) (lf 88859811120682653817520134)))) (node (node (node (lf 2617368583) (lf 32438747504683) (lf 1712209) (lf 1056887)) (node (lf 113809185431691) (lf 32439284441139) (lf 972895731106496662) (lf 133050571571216)) (node (lf 48932092846103) (lf 102816351084699) (lf 4722803383716721393696) (lf 16241279011)) (node (lf 53328528777241) (lf 1745097) (lf 1892559) (lf 131955220676686))) (node (node (lf 92918464454791) (lf 15906218155) (lf 132505178595473) (lf 3293443)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 123709622509721) (lf 133051108442136)) (node (lf 17044376608787) (lf 12685107373) (lf 1089997568896155810) (lf 105565330604086)) (node (lf 123708011454617) (lf 1646665) (lf 132507057856721) (lf 131956831289446))) (node (node (lf 11476770955) (lf 11879702671) (lf 118211795902611) (lf 3195205)) (node (lf 14161436819) (lf 65424767508519) (lf 14765670602) (lf 1335326)) (node (lf 103914386186389) (lf 4228341791) (lf 15504007367) (lf 126456320278586)) (node (lf 1417379) (lf 113813212455051) (lf 2007283) (lf 1417379))) (node (node (lf 112711552966797) (lf 106114751783081) (lf 16443482325) (lf 3219847)) (node (lf 30238650327059) (lf 35737953558569) (lf 15101305045) (lf 11678277678)) (node (lf 3468267126628559306766) (lf 1597507) (lf 549498535348551754) (lf 14362001475)) (node (lf 127005875314855) (lf 15906480269) (lf 1999064) (lf 127005875314855))))) (node (node (node (node (lf 1138823) (lf 8486322024707295297670) (lf 423382350740111374) (lf 8255332411)) (node (lf 1171471) (lf 132503030849681) (lf 65426780905495) (lf 95667175669776)) (node (lf 100615582834823) (lf 11511025036863824265240) (lf 14832803997) (lf 1597603)) (node (lf 18144022470673) (lf 1630403) (lf 62129722712141) (lf 15436636262))) (node (node (lf 11208302727) (lf 102816082665643) (lf 62128917192781) (lf 1007679)) (node (lf 927820697673220230) (lf 63225878470707) (lf 53332287348821) (lf 100065759117336)) (node (lf 119307817394327) (lf 1548349) (lf 123709890961569) (lf 11677491246)) (node (lf 53328528744465) (lf 98530627489893313900199942) (lf 70926084186161) (lf 14362165334))) (node (node (lf 110511187435657) (lf 15906349229) (lf 123709085524113) (lf 3178789)) (node (lf 1812127763) (lf 8929061900174174208146) (lf 123709622493337) (lf 102265050841116)) (node (lf 10537361555) (lf 12953559213) (lf 65427989127207) (lf 123157516910646)) (node (lf 1008911880453062800) (lf 13490512009) (lf 4501537042520553046066) (lf 1008911880453062800))) (node (node (lf 11476885643) (lf 1450033) (lf 133605092909203) (lf 3342667)) (node (lf 99516339658901) (lf 4353710855362368028694) (lf 1810525) (lf 548894)) (node (lf 121508719730837) (lf 70922862567481) (lf 13282128667113555558440) (lf 13087801408)) (node (lf 98967590600866) (lf 6241755211) (lf 2007221) (lf 98967590600866)))) (node (node (node (lf 1204363) (lf 11342766217) (lf 114912858300559) (lf 16443482301)) (node (lf 25840603750411) (lf 106114751733905) (lf 4353854988144777674774) (lf 13087408144)) (node (lf 118209782145159) (lf 4501284810151336230954) (lf 6510338079) (lf 15033172003)) (node (lf 35736342749209) (lf 598083) (lf 16175177901) (lf 16107724912))) (node (node (lf 13355835527) (lf 783720904639398026) (lf 132505178595533) (lf 576527830432333886)) (node (lf 1187857) (lf 102816619602099) (lf 53332287234073) (lf 13087473688)) (node (lf 720660063086346376) (lf 106115557187765) (lf 123709823844512) (lf 123156980039726)) (node (lf 106113677893785) (lf 118210990497927) (lf 576522881690370096) (lf 126458870415456))) (node (node (lf 900812294652502150) (lf 279249568330498086) (lf 8855378520966094717072) (lf 3326245)) (node (lf 12013707411) (lf 12148170901) (lf 15101272217) (lf 113260167282716)) (node (lf 12550627475) (lf 7084401006900703232156) (lf 531481387455791142) (lf 133053121708086)) (node (lf 417827) (lf 15638143177) (lf 134706483716275) (lf 417827))) (node (node (lf 86321394720907) (lf 62126769446959) (lf 14564368595) (lf 3178857)) (node (lf 954862087519248530) (lf 12282380454) (lf 15101305037) (lf 15033171998)) (node (lf 8117414157133615939732) (lf 4722659250934043246624) (lf 128108608430249) (lf 12885729344)) (node (lf 30239724199943) (lf 15906480331) (lf 7986798679) (lf 30239724199943)))) (node (node (node (lf 1597587) (lf 15637749897) (lf 113813078204559) (lf 15839494332)) (node (lf 43433863536647) (lf 8855301943827497320616) (lf 119311441649815) (lf 126453501706256)) (node (lf 963870386017198214) (lf 103916399648939) (lf 1843297) (lf 868387)) (node (lf 53330676293663) (lf 1646787) (lf 1974503) (lf 123159127523406))) (node (node (lf 7305658333200028598407) (lf 11879686315) (lf 114912858284177) (lf 3162371)) (node (lf 97316510998665) (lf 133603213615283) (lf 119311441764505) (lf 126454038577176)) (node (lf 972865490711134344) (lf 103916399665309) (lf 1859683) (lf 131953073193006)) (node (lf 123708011454621) (lf 7896134315035445444742) (lf 16175145169) (lf 868453))) (node (node (lf 5033517067) (lf 97318524510375) (lf 1728595) (lf 3211577)) (node (lf 14161207443) (lf 16443154581) (lf 14832787611) (lf 10469851164)) (node (lf 51131384569883) (lf 4362592287) (lf 15638257863) (lf 113262180548666)) (node (lf 1859747) (lf 1663051) (lf 134156727763122) (lf 1859747))) (node (node (lf 95118293082253) (lf 106114751783085) (lf 14832836821) (lf 3162487)) (node (lf 30238650343447) (lf 100617260679318) (lf 1810637) (lf 16107044894)) (node (lf 2287540397372235497486) (lf 12953551008) (lf 1080992019110232232) (lf 133053792796736)) (node (lf 100617059377319) (lf 14027432077) (lf 16443580633) (lf 100617059377319)))) (node (node (node (lf 2617434119) (lf 58827026571307) (lf 53331750412361) (lf 1056863)) (node (lf 96216999387271) (lf 63225610018867) (lf 118761685926038) (lf 85772107743256)) (node (lf 3246771085906328846344) (lf 103366643826858) (lf 4722803383716721328160) (lf 16241680498)) (node (lf 35736342732817) (lf 1745101) (lf 1892527) (lf 133054732320846))) (node (node (lf 110510650499207) (lf 12685025453) (lf 132506252353741) (lf 3326211)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 14564384969) (lf 10469228572)) (node (lf 32437673631771) (lf 12685107357) (lf 133056142262434) (lf 12214362166)) (node (lf 123708011454609) (lf 7047159881) (lf 132507057660081) (lf 133056342933606))) (node (node (lf 13624254603) (lf 11745452199) (lf 16309199059) (lf 3260741)) (node (lf 7748434236364146507923) (lf 65424633258023) (lf 120960373571738) (lf 11677319198)) (node (lf 121506572230805) (lf 4228309039) (lf 15504007335) (lf 12483117114)) (node (lf 1482915) (lf 13758980235) (lf 16443662549) (lf 1482915))) (node (node (lf 774704907479523466) (lf 97318524493969) (lf 14832803989) (lf 83572547584016)) (node (lf 47832447049751) (lf 35737953558553) (lf 123709890928797) (lf 12215148598)) (node (lf 3468267126628559273998) (lf 581699) (lf 549498535348551722) (lf 14362894422)) (node (lf 100617059360903) (lf 8707854109071898132620) (lf 16376463576) (lf 100617059360903))))) (node (node (node (node (lf 1204359) (lf 1384489) (lf 423381800648753166) (lf 8255266875)) (node (lf 25840603766799) (lf 106114751766673) (lf 4353854988144777773126) (lf 100065222246416)) (node (lf 118207768879239) (lf 1531963) (lf 14832738461) (lf 13825761358)) (node (lf 35736342749213) (lf 1663171) (lf 62129722712109) (lf 868419))) (node (node (lf 13355786375) (lf 102815948431499) (lf 62128917192777) (lf 974943)) (node (lf 927837190414786698) (lf 63225610002451) (lf 53332287348809) (lf 102264782405656)) (node (lf 119307280507017) (lf 35738222026781) (lf 123709890896033) (lf 13087653934)) (node (lf 53330676293657) (lf 118211393167559) (lf 576522881959002192) (lf 131955757547606))) (node (node (lf 110512261243017) (lf 15906218125) (lf 132506252353681) (lf 3195173)) (node (lf 5570453523) (lf 1482805) (lf 14564368537) (lf 105563585773596)) (node (lf 102814874558603) (lf 12953559197) (lf 531481937547378758) (lf 126456051843126)) (node (lf 1008911880453030032) (lf 14564335817) (lf 4501537042520552914994) (lf 1008911880453030032))) (node (node (lf 13624369291) (lf 35737416622125) (lf 16309182611) (lf 3178841)) (node (lf 117108525703317) (lf 4353710854812276670486) (lf 53332555767837) (lf 1597470)) (node (lf 121508719730829) (lf 4722659250934311747632) (lf 16175145191) (lf 113262583201856)) (node (lf 1368103) (lf 7315529805) (lf 7986896999) (lf 1368103)))) (node (node (node (lf 1335435) (lf 15637749927) (lf 14027448519) (lf 16376496348)) (node (lf 43432789794827) (lf 132504104607913) (lf 4353854987594686316566) (lf 113259361976336)) (node (lf 819738705199775878) (lf 4501284810151336230938) (lf 6376054863) (lf 15033720928)) (node (lf 53328528793625) (lf 630851) (lf 132507057627309) (lf 16241279043))) (node (node (lf 11208417415) (lf 837764100167843978) (lf 114912858316945) (lf 8657969249)) (node (lf 79724190736521) (lf 100617462112403) (lf 12691760790363645214744) (lf 113259898847256)) (node (lf 7969714099905612644488) (lf 106115557187757) (lf 123709823778976) (lf 11677769774)) (node (lf 123705863938201) (lf 127008023109831) (lf 16175177961) (lf 15033253984))) (node (node (lf 1138699) (lf 279249568330498062) (lf 8855446076609906966672) (lf 3162407)) (node (lf 14161191059) (lf 16443154611) (lf 14564270233) (lf 117658213859356)) (node (lf 12550627467) (lf 4362592315) (lf 15638257891) (lf 105565599039546)) (node (lf 1368227) (lf 14564270217) (lf 134706483585203) (lf 1368227))) (node (node (lf 95117487743115) (lf 62125695688721) (lf 14832804051) (lf 3211625)) (node (lf 1237015) (lf 12282380438) (lf 1843421) (lf 827422)) (node (lf 8117414157133615939724) (lf 106115557105825) (lf 16175145161) (lf 126456722931776)) (node (lf 56628540203047) (lf 13758980237) (lf 7986798647) (lf 56628540203047)))) (node (node (node (lf 873787397950750854) (lf 1044931881915957384) (lf 13893197967) (lf 134156258083004)) (node (lf 43433863667727) (lf 8855234388183685070992) (lf 118211661586583) (lf 9664544784)) (node (lf 963870385950048390) (lf 103916399648923) (lf 4722803383716721393744) (lf 1335402)) (node (lf 18143888220177) (lf 1679555) (lf 1974479) (lf 126457662455886))) (node (node (lf 9740205152083120300038) (lf 12684992683) (lf 132506252353743) (lf 3187075)) (node (lf 6493974569610265067656) (lf 102816619585683) (lf 123709622509769) (lf 10201415704)) (node (lf 972865490711117960) (lf 12685107381) (lf 63229100089443) (lf 133052584837166)) (node (lf 106113677861009) (lf 8486430125394151096454) (lf 16175145137) (lf 16241279077))) (node (node (lf 9597722763) (lf 11879702699) (lf 14430150867) (lf 3277117)) (node (lf 12013756563) (lf 1098981675319574676) (lf 14832722075) (lf 131951865233436)) (node (lf 103914654638235) (lf 4228341815) (lf 15638257831) (lf 117660227125306)) (node (lf 10773348927599370633250) (lf 12175328511995280900106) (lf 133605831098546) (lf 10773348927599370633250))) (node (node (lf 112710479126669) (lf 97318524526737) (lf 16443449557) (lf 3342711)) (node (lf 47830836387863) (lf 35737953558581) (lf 14832738461) (lf 16241279006)) (node (lf 3468132018089646800910) (lf 106115489988768) (lf 59930565173323) (lf 13825065027)) (node (lf 96218610196615) (lf 15906611405) (lf 16376463576) (lf 96218610196615)))) (node (node (node (lf 4764917767) (lf 32438747488267) (lf 62128917192783) (lf 1056831)) (node (lf 113809185431687) (lf 63225878454323) (lf 118761685827734) (lf 10200793112)) (node (lf 84122774184073) (lf 103366643826842) (lf 4722803383716452892704) (lf 100067235512366)) (node (lf 53328528777233) (lf 116561924391106) (lf 1695919) (lf 123159664394326))) (node (node (lf 92919001325703) (lf 11879686285) (lf 123709085556881) (lf 3350935)) (node (lf 7674638256168252850312) (lf 6863008549520194945170) (lf 119311441666201) (lf 10940022812)) (node (lf 32437673615379) (lf 106115557138589) (lf 860261) (lf 13087719478)) (node (lf 864779649611399312) (lf 14027399367) (lf 1085497268139327664) (lf 16107044970))) (node (node (lf 10403045515) (lf 11745452175) (lf 14295916691) (lf 3342661)) (node (lf 46730922074131) (lf 65424633159703) (lf 14765670554) (lf 12214255646)) (node (lf 103914386186381) (lf 4228309023) (lf 15503777959) (lf 131953878499386)) (node (lf 1417385) (lf 13893197963) (lf 16443662517) (lf 1417385))) (node (node (lf 918828891648401546) (lf 132503030849705) (lf 16443416725) (lf 85771570872336)) (node (lf 84023517546404981246148614) (lf 31339772715033) (lf 15101305037) (lf 12483584058)) (node (lf 3468267126078467915790) (lf 614467) (lf 549498535348355114) (lf 15033172035)) (node (lf 127005875364007) (lf 1695823) (lf 1900760) (lf 127005875364007))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cb23e2c4610931 0x1c8a3e3c69304de 0x1a2a3e4c26f04e6 0x1f263e4868504da) (w 0x1f2e20f850b0801 0x93a3e6c3c7073d 0x7bc2a647cf810e 0x1f4603080a28a9b)) (q (w 0x147a3e9c4bf073d 0x16b23eac1950a1a 0xd540be47d784e6 0x1f6e0ca850d0fb3) (w 0x5a3eec3e90f99 0xe9c1d8839f07b6 0x10bc21a839e8fbf 0x1f8e1d084868fc3))) (q (q (w 0x147a3f2c1ef0499 0x9b41b647e78836 0x1fae19386d68fd3 0x1fb621481a50a3d) (w 0x1fbe39d835f0dc5 0x93a3f8c107093d 0x1b7437087f38442 0x6540c886928feb)) (q (w 0x74c15e80168fef 0x1fee136824c8ff3 0x1ff61df83c7093d 0x5f23ffc55f093d) (w 0xd7c0c7880181ea 0x8dc11d86109007 0x201e277876a900b 0x1f72404c34702dd)))) (q (q (q (w 0x137c296852f08da 0x13042ff480b89c2 0x203e2ed85d4901b 0x17da408c35506d5) (w 0x1c2c00b48138ade 0xd3c1b548158efa 0x20661a386e2902f 0x14c240dc28f06f1)) (q (w 0x18cc371481d8886 0xd5c370481f8dda 0x5140a480169043 0x1d3c31987589047) (w 0x1d943808016904b 0x1c3c3c08016904f 0x1d4c37f80169053 0x13ec218839e8dff))) (q (q (w 0x20ae296853109fe 0xe7c27f842b0a5d 0x20b641584cb098a 0x13fc417c4fb073d) (w 0x13d41ec84e09063 0x1f4e25a87d29067 0x20d63b3859f0e45 0x1d9c41bc42b073d)) (q (w 0x1ba428887929073 0x4400a81509077 0x1b8c2888768907b 0x144c28786ea907f) (w 0xe2426d483b9076 0xd6c3714841870e 0x1bf400b4843869e 0x7fc17a46fd8e7e))))) (q (q (q (q (w 0x211e27a839e908b 0x792424c4c10bf5 0x18fc326470b8e16 0xf7c270463f83ae) (w 0x212e1a886de8c9b 0x17ea426c0d509bd 0x2146266884f8bb6 0x214e28885090dd9)) (q (w 0xc7242ac14f0641 0x215e1978373046a 0x127242cc333063d 0xe24250485b88c6) (w 0x17a43ba485d870a 0xa0c1b9485f8ed2 0x218e2ed85d290c3 0x20c41cf843d0a55))) (q (q (w 0x17ec2ff85e30ade 0x219e2ed85f690cb 0x21a63d385670f45 0x17fc169821303c9) (w 0xbb2435c23d0bf6 0x133443581cf03a6 0x21ae0dd837506f2 0xb4423e816501d9)) (q (w 0x21be0be86dc90db 0x21c636e85110e55 0xbb21dcc3850771 0x32443648738596) (w 0x1b741ad872090db 0xd841ac86e090eb 0x1014374435990ea 0x1ca428986dc90ef)))) (q (q (q (w 0x21ee1ef84da90f3 0x21f637385110ef9 0x21fe3ad83270da5 0x220636c83270ec1) (w 0x220e37183530db9 0x220c1aa83610e45 0x21de0be88769107 0x1bee37d8727002d)) (q (w 0x32c23e815d01d9 0x2216246876882bb 0x1c1e3bc8707002d 0x214c3cf850d0dd5) (w 0x1eb428686f0910f 0x1bdc29b86f29113 0x223629b87ae9117 0x223e445850d0f66))) (q (q (w 0x1b6a448c2cd01d9 0x5aa387c70f0a1a 0xd84128489389ee 0x12d422d849c912b) (w 0x80e0e78202896b 0x225e2f685e70f51 0x1d6c378813d0da5 0xcb4156831c9133)) (q (w 0x227615b82ee9137 0xc3a44fc31f0eb1 0x52c0e048a1854a 0x229622b849a9147) (w 0x126a01ac3b10069 0xa942e248a78fa6 0x22ae14c85c49153 0x8b2456c22104a5)))))) (q (q (q (q (q (w 0x22be18f8323046e 0xc32286790c69 0x87411188b183ae 0x1ebc28686f29167) (w 0x22de1328250916b 0x18d631b86350005 0x5a31bc29905cd 0x14ea45cc02901a2)) (q (w 0x9bc2d6453b83aa 0x171245dc61d0852 0x1ba245ec6110bb2 0x1bb245fc50b0a1a) (w 0x22fe45f87950a26 0xb82460c5d90c1d 0x10a42d648c3854a 0x1d1428686de918b))) (q (q (w 0x23262c185aa918f 0x211a465c7c7049d 0x233e26d88cd89e6 0x232e31588cb0e59) (w 0x5c414850d0dcd 0x7bc128470f8e1e 0x234e15282e291a3 0x184a46ac2830de9)) (q (w 0x160c46048d7859e 0x143436e48d98b86 0x53426f48db8e5a 0x1854169860e91bb) (w 0x238622a85ca91bf 0x2da471c47108d1 0x16f42c948e5851a 0x239e2c186148b7b)))) (q (q (q (w 0x138a474c32506d5 0x14aa475c3870712 0x74445748ed886e 0xccc30948af8646) (w 0x1cd4135869891df 0x932478c24b04da 0x166c10248f38442 0xf641cf48f58b3e)) (q (w 0x12c41cf48f7896e 0x23e6250849d074e 0xf7c1ec801708c6 0x209a47dc7010eca) (w 0x20fc47d810b07be 0x23f628986e291f7 0x23ee47d88ff8ece 0x127a480c50d0dc5))) (q (q (w 0x1daa481c4b7074e 0x23da47dc90111f6 0xcc24f84a108da 0x1d9447d802f107e) (w 0x23ee480876a91ef 0x23de47e876711ee 0x10643fe883911f5 0xac47b876507fe)) (q (w 0xcc24f84a108da 0x1ff647f802f107e 0x20e2482c46109c5 0x241e3b387650862) (w 0x12441cf84ed0a55 0xf4a484c457074e 0x83c106839f096e 0x166c270820309da))))) (q (q (q (q (w 0x115c48484190142 0x1064248852a9213 0x241c48484d500be 0x1d942318457104e) (w 0xe9c1cf49098ece 0x17c27684191217 0xe7a486c4e310f6 0x13ac295490f89da)) (q (w 0x13b426d49118962 0x243400b810b11f2 0x6fc296490d9222 0x13ac08484dd1046) (w 0x10e448388f90962 0x1dac484890d0856 0x23f43b386e30a1a 0x1c043b288f70ffa))) (q (q (w 0x13ac26d47fd907e 0x1282411c3ff120e 0xe7a47bc02f0066 0x208c47d490d88ea) (w 0x1c042cf82049047 0x1062489c59b0ffa 0x244c48ac02b0066 0x1d9a411c8ff1046)) (q (w 0x115c41f49139206 0x245448449179046 0x208c41f8767120e 0x208e47d88fd122e) (w 0x1dac1ec8911073d 0x10241d386e30a1a 0x23fc411883f0eca 0x144c47a87669047)))) (q (q (q (w 0x1ff638087fd0dc6 0x127c48084b90ed5 0xbc41188f5907e 0x11dc1cf47fd8ffa) (w 0x11dc1e7839e9047 0x12c425b839e9203 0x245e1d884a09213 0x209c24f83cf0069)) (q (w 0x115c23187df073e 0xf641ef87010eca 0xd447c88fa806b 0x1d9c1ec87fd0eca) (w 0x13241cf403591fa 0xd601a883e8fbf 0x134c41f89090935 0xf6401a84150eca))) (q (q (w 0x1ff606d84de882b 0x10542958909107d 0xd4206876507b2 0xfac26f403591f6) (w 0xd601a88fe881b 0x105629588fd120d 0x244a47ec2210e9d 0xe7c371883f0a26)) (q (w 0x244e3b284eb09da 0x20fa48cc2cb0699 0x244c29584db0922 0x23e201ac8f5006a) (w 0x1d9c483842b08ae 0x1d94371883f0a26 0x152201ac8fb006a 0x1cec2b188f583de))))))) (q (q (q (q (q (q (w 0x6fc091810907a6 0x1dc429b80170136 0x20d43b780290a62 0x11842cd84190eea) (w 0xe9c24c80d509a6 0x1c0431383ff0862 0x13ac1cf84f1006a 0x1d9447d84ed1212)) (q (w 0xf6420c412391fe 0x12c4484883911ff 0x209c0188499096e 0x1c043b288b901a2) (w 0x102424c44b18ece 0xf64484852b0e03 0x144c3b384b109ba 0x23ec01a87650dc6))) (q (q (w 0x48c26f44b18246 0x20e403384da9073 0x15ea258c1230962 0x115c20a483991b2) (w 0x23ec09184b10926 0x84c2ff4035806a 0x52c08381be8247 0xd601a883e882b)) (q (w 0x1fca258c431106d 0x1a8400b48378c56 0x103c24c46a18d5a 0xafc1658374907f) (w 0x23662ce85389173 0xa6e14d82a31161 0xe7a0ecc1d9002d 0xf241cf42a38886)))) (q (q (q (w 0x241e15c82f491f7 0x244e29883f10a59 0x1a4448dc26f04a1 0x247e15c8322923b) (w 0xdd2490c32f0641 0x1e62491c379047a 0x14b2492c24f0442 0x13bc493c52f078e)) (q (w 0x24ae19286149253 0xe7c496c4770c1d 0x1caa497c43d0b62 0x183a498c7290a1e) (w 0x15cc2fb49338bb6 0x24de1e083b4926b 0x127249cc4290a3d 0x1f4c3f8493b88c2))) (q (q (w 0x24f623d85d08fe3 0x205a49fc45d09be 0x180c3994941864e 0x189430c83689287) (w 0x251e2778612928b 0x252638f80870d0d 0x542206c40d09c5 0x5e24a5c0d7062e)) (q (w 0x175a4a6c51101ee 0x10fc297494f8572 0x4f44a64951837a 0x136c03383e092a7) (w 0x6cc226495589be 0xe741cd852b0a5a 0x2566318862c92af 0xdd24adc41f0805))))) (q (q (q (q (w 0x13141cf495d835a 0x130c3ef495f8996 0xa8e21e82a28fbf 0x258616782d30639) (w 0x5e24b1c08902f5 0x1a724b2c35b027a 0x1324b3c67d030a 0x8606080bd0042)) (q (w 0x174a4b4c3af0941 0x107c2d3496b8572 0x224210840292db 0x25c6044817c92df) (w 0x5e24b9c18f1299 0xde24bac35f01fa 0x158c2a34977851a 0x25ee272851a92f3))) (q (q (w 0x12324bec20b0405 0x4e44a6497f8746 0x260e0fc82f29303 0xe4a4c2c33112b9) (w 0xe4096465f8cbe 0x26261af871e930f 0x5f24c5c18102f1 0x6ec416498d810a)) (q (w 0x26462dd85f6931f 0x264e24c80310939 0x2ea4cac1bb06e9 0xa3c1b9403b8076) (w 0x264c1db8498932f 0x266e20f85aa9333 0x17ea4cec4a30a2d 0x12e4295499f8972)))) (q (q (q (w 0xbbc01782029343 0xae438f49a385da 0x136a4d2c35906be 0x17ea4d3c3f707da) (w 0x18bc4b649a988e2 0xfdc1f9852a92db 0xe7c3ef89a89357 0x220c1998358935b)) (q (w 0x26c606a82ee935f 0x26ce2ef82b10ba5 0x17da4dac5670bed 0x107c4ce49b788e2) (w 0x26e607a8178933b 0x15d24ddc8cd1265 0x26fe2ff89bd841e 0x26624e0c19906d1))) (q (q (w 0x22420149c38972 0x271e251851a938b 0x138a4e4c4c70bf5 0x269436e49cb829e) (w 0x26264c486dc934b 0xc7a4e6c4e50a39 0xebc24c49cf8662 0x274e0de888293a3)) (q (w 0x14ea4eac2fd06d9 0x334448453b8716 0x14e60ea85389123 0x812162c1d30589) (w 0x75429e4205839e 0xed61c283b48a7b 0x8aa161c1d30585 0x744117422b83a2)))))) (q (q (q (q (q (w 0x8b60e8822c845f 0xeda234c38908d1 0x74c16043b7870a 0xafe0e982be8583) (w 0x1f721f0c38707c1 0xe2447147dd870e 0x23660ea88d891c7 0x220a49bc385126d)) (q (w 0x18cc3ea49d786c6 0xf5e1bf83d68fab 0xaaa2b2c53f0ac9 0x15042c441cd839a) (w 0x7260e481f28557 0x200a0f9c37d0749 0x40c25a43a58a1a 0x16260828982896b))) (q (q (w 0x22e23f6c62f0fd9 0x18bc49c480383a6 0x24e627e89569173 0xb9a3fac3590fe9) (w 0x217447c435786ae 0x22ce0e588b291f3 0x24ba4abc35f05c5 0xd6c4a9492f8a46)) (q (w 0x260e319851a92a7 0x258a4ecc50b0a3d 0x14340bc49638a26 0x277631785a693b7) (w 0x22124efc5f10c59 0x21c44374885806a 0x21de41d887690df 0xa31dc63b0005)))) (q (q (q (w 0x18e4001463d8c7a 0x18e632281d68007 0x75a322c64703ad 0x192c0eb46478c92) (w 0x192632d839283af 0x17ca1c9c65d0725 0x19d42f9464b8cee 0x190e33c86428be7)) (q (w 0x17ca327c6790c9d 0x19ec00145f38cf2 0x191633d86448007 0x191a324c67b0c91) (w 0x19cc1c946478ce6 0x190633586408727 0x194231dc66b0c75 0x196431e46518cb2))) (q (q (w 0x73e0e780168c7b 0x5a0eec1dd002d 0x74400b41d583aa 0x74e0e9801683a3) (w 0x5a0edc1db002d 0x1b6c00b46598e06 0x197638980168cb7 0x5a335c71d002d)) (q (w 0x1afc00b46738e32 0x19de38b80168ceb 0x79200bc683002d 0x3c0f240098012) (w 0x4e00981e4801f 0x14e20f2c70503c9 0xe2c0ea46798716 0x19661bd865883ab))))) (q (q (q (q (w 0x196a2dec3f30b79 0x1e1432e465b8dce 0x19ae3c8866a8cbb 0x19d2339c78d0ce5) (w 0x1e2433b46758d96 0x5e34680168cef 0x256a33dc51112e9 0x110c49746838a16)) (q (w 0x1b6e0c189528d7f 0x14aa381c19312c5 0x136c4aa84770816 0xe7c22e84eb0ba2) (w 0x80a382c7270a72 0x240e94713804a 0x10ac2d04717801e 0x1941164719887a))) (q (q (w 0x3406c88ae8e3b 0x1c6638c852a925f 0x14e44a9c5db0ba1 0x258c36e495b8e4e) (w 0x1c66276871892eb 0x1b724f0c0f90911 0x21c42f6848901ee 0x1c6425184cd0d46)) (q (w 0x256c22a84610e56 0x24f2382c7050e62 0x11c42eb471988de 0x3f44ab493d8ba6) (w 0x13ac1ff895492b7 0x1ca24f1c727073e 0x1c144f189e58b36 0x279e07b896493c7)))) (q (q (q (w 0x27a630982450b25 0x1c9c1cf845d13c5 0x27ae2ee89b493c7 0x1cd24f6c34306ed) (w 0x108c4e249ef8b2a 0x27c610082f2938b 0x140421f81b30a5d 0x4c00486fa93e7)) (q (w 0x6344a649f5801e 0x27e62a982ec93ef 0x80448380ef02ed 0x1bec36081850112) (w 0x4e40a7814b0dba 0x2544342898906b2 0x119c270859b0e52 0x100a0bbc4ed09b6))) (q (q (w 0x224211817707aa 0x1a142cd87290dba 0x1c8c2ca873512a2 0x5de38284ed13ae) (w 0x5f2382c3330c29 0x17c05149d781fa 0x27f610582ec93f7 0x11844ffc3e909b5)) (q (w 0x1b72500c4ed1342 0x1a8c0c08139129a 0x1384297852b099a 0x1cac49983ed07e6) (w 0x278c27681771402 0x280e1d984a082ef 0x118426d83d910f1 0x278c0bb84ed10e2)))))))) (q (q (q (q (q (q (q (w 0x278e26189ea82ef 0x20ba4f5c5370b85 0x160c2d3482f8e4e 0x281e2388612940b) (w 0x183a504c0ef093d 0x17642e14a05940a 0x283622a84869417 0x1ccc507c6030c59)) (q (w 0x264c06886fa9423 0x11542444a13893a 0x34403386fa942b 0x12744c984db09be) (w 0x18143164a1788ae 0xdd411e82969433 0x20bc2964a1b86f2 0x2876393839f0986))) (q (q (w 0x11344aa85b5136d 0x136a50fc4c30a56 0x287c4d6c40b135a 0x130c41789d30a56) (w 0x287650e8727073e 0x18b250fc0f702f9 0x288e3958a218bd2 0x289639885e70c59)) (q (w 0x178c513c9e90c1d 0x28ae09c84e09453 0x1cac2f48a1d1421 0xe7c41784c3142e) (w 0x28760bb87370e4e 0xe7c26189ad0a55 0x28b62f1860e935b 0x24c2517c0ef02f1)))) (q (q (q (w 0x1c9c1cf84c3142e 0x20bc50e8727135a 0x24c606d89b0905f 0x14624d6c02d0941) (w 0x141c1cf45198842 0x85409a45058a0a 0x19c631f8670943b 0x127a496c4751259)) (q (w 0x17842e94a318212 0x28d61f683e09467 0x138423181490df5 0xcfc0074a3789b6) (w 0x28ee1f780b89473 0x147a501c10d1405 0xccc1904a3d883e 0x29060a5831e947f))) (q (q (w 0xb0a521c3b3093d 0xc8c1908a458596 0x138406c8468948f 0x292e151852e9493) (w 0x11a4497c0db125d 0x4d44368136949b 0x11542e3486d86ea 0x293e1ea84e08b8f)) (q (w 0x364528c3e109c1 0x294e4aa8469001a 0x3b252ac2b905d9 0x295e09a81370192) (w 0x127a52cc41f0a39 0x162c3074a5b875a 0x11541ea883894bb 0x27ba41cc4df09c2))))) (q (q (q (q (w 0x12f424f4a5f883e 0x128c2fd4a618756 0x12f4259839e94c7 0x299e0868a4294cb) (w 0x29a626784c7073d 0x1f3623a83f10f99 0x17fa535c56f0bfd 0x1b042828a6d8ad2)) (q (w 0x139428e87270312 0x29c609e831094df 0xbca524ca4909b5 0x4242ff849f0ab2) (w 0x118c0a284de94e7 0x28de51b83dd0df6 0x63c35184c11445 0x165439a841f0a3e))) (q (q (w 0xf745094a238946 0x22c2509c4db09be 0x24c2e4829f0552 0x107c3e584050aee) (w 0x13405b429f8b0e 0xe8424f81090386 0x1f243908271053e 0xd14121833b0e46)) (q (w 0x18542ec85e513ea 0x16b42c182650c1e 0x1be4392872f0b4e 0x138402f872d083e) (w 0x118c37d804f07ba 0xe7c51b8a1308aa 0x1c9c2b185690ad6 0x1cd42ff8a67142e)))) (q (q (q (w 0x1cac398871f0b2a 0x18b42f485e70bd6 0x13e39986dd0e6e 0x9c62b185f51409) (w 0x289214fc5e50bf1 0x1cb439b804f1446 0x297c537404f8dba 0x145a154c737144a)) (q (w 0x128c272857794be 0x13c39b82a9144a 0x184a027c6dd0e5a 0x2ea154c5e5066e) (w 0x35c16145878102 0x13a2d3c31d0642 0x17fa027c7371286 0x4e44ba45c98792))) (q (q (w 0x10fc1f4868509c2 0x13bc295852d0302 0x172441746f9809e 0x13c277852b0df2) (w 0x1cac2f48a108df3 0x1cdc02786f90972 0x1be62b585fe809f 0x2682397c0430269)) (q (w 0x17ea417c3e907d6 0x119c2eb49438bbe 0x163c14585be92eb 0x281612286128b1f) (w 0x29944d384f51265 0x13c3938a1388c2 0x1cc44ce89ee942f 0x1cb450b872b0bda)))))) (q (q (q (q (q (w 0x107c2c189dc933b 0x27be08289f093bb 0x285e23089a714c9 0x159c39a841f04e1) (w 0x17b439882718bf2 0x176c4998a170e56 0x1cb4393899d09ca 0xfc41cf499d809e)) (q (w 0x288e15c831e942f 0x2676027899d109d 0x15de25185770e59 0x1cb42bb84e504e1) (w 0x1742138c04f0bb6 0x1cc429c83a3141a 0x176c509872b04e2 0x267402787270946))) (q (q (w 0xe7c2c5893284e3 0x213a2bbc45d119a 0xdca138c04f04e2 0xae44d1499d865e) (w 0x28962f7862c941b 0x43a2e4c5c90a55 0x13bc2954a37800a 0x176c2fb83c914bf)) (q (w 0x9c402781770992 0x9c61098574809f 0x2922537c18f0db9 0x14dc2a34a7587b2) (w 0x29e62f185fa94ef 0x1bea53dc471073d 0xe7a53ec09f0136 0x166c3984a7f8bc6)))) (q (q (q (w 0x2a0602787290bce 0x27924f0c4a913c1 0x28a41cf4a83809e 0x2a161ce8a749453) (w 0x28b64668a2d073d 0x284639b8a811421 0x2a061bc82110095 0xde2543c50509c1)) (q (w 0x38c06e4a898382 0xd141a089f481bb 0x2a2e199831c81c7 0x1a8a546c1b106e9) (w 0x176c28d8a6f1092 0x2432537c72d1422 0x27a44994a8f87d6 0x27a62ed83d909a6))) (q (q (w 0x29f44f487e30831 0x17442e9845501b6 0x2a0c39885390bda 0x145c20d84290d0a) (w 0x1c9c2ed8a6f0e56 0x2844396804f0e52 0xccc1ba45178e6a 0x128c4278a108fc7)) (q (w 0x165c39445178a2e 0xafa28bc517009e 0x3444b449e98596 0x15ac2fc496981b2) (w 0x29f61ce859294df 0xc5c3908607061d 0xa642c988330272 0x184c2e98325048a))))) (q (q (q (q (w 0x1ccc02787290c1e 0x2a0c29c85970bb6 0x1ca439385399422 0x145e28b84e5009e) (w 0x5a2390c0f710dd 0x13b453a486f867e 0x145c27785389423 0x13e393804f0e52)) (q (w 0x184a28bc5e50bf5 0xfdc30845398bca 0x15c42fa839f01c6 0x2a0e23a8727079a) (w 0x1854309858b14fd 0x1c9c2b7857101c6 0x184423d839e94ff 0x15c453f80e307e2))) (q (q (w 0x16ee39383c90b76 0xdca548c60b06e5 0x2a4e2b885b701c6 0xa24147829f13e9) (w 0x2a5454885f8952b 0x183c3e685f69523 0x14bc2648830952f 0x16ec3004a998a62)) (q (w 0x2a5454885be9537 0x2a4253fca7f1523 0x18cc3918a7f1506 0x2552541c62f0e6a) (w 0x2a562c5839f08da 0x1cc4399845513d5 0x165439b85d909b6 0x28b4499860f07d2)))) (q (q (q (w 0x2a0c1e387cd152a 0x1864393862f0e6a 0x1c82398c04f0c36 0x1cd2390c6dd0112) (w 0x29fc36e8685138a 0x1c843954733837a 0x29fe06d84688e43 0x27d414887210d09)) (q (w 0x18c439a85bf047a 0x17942fa87330e46 0xf541f686150c1e 0x130c0bb8a490d46) (w 0x13243ef84b9099a 0x13bc29781810e4e 0x1cc4396804f0e52 0x130c1f48a488d0b))) (q (q (w 0xf1c0bb87df0972 0x1cc439684ef0d0a 0x165c39a46858e4e 0x5dc53a47218c5e) (w 0x1f7c25c84c309de 0x1c9c390872d0992 0x1f7a0bbc685009e 0x54426f46858856)) (q (w 0x1cd45498a908e43 0x1cc6319862f0e46 0x1cc4399ca5f0e59 0x17fa53ac177009e) (w 0x5dc31987230b76 0x13c317873514ea 0x15ac2d045bb8e5a 0x11344d5861501c6))))))) (q (q (q (q (q (q (w 0x13bc29681bd0792 0x18c43918a750bfe 0x16ec02781770e6a 0x178c4c88a2c81c7) (w 0x38c151843d0886 0x29d40bb87270b76 0x16ee22b895481c7 0x10cc1cf85e31535)) (q (w 0x1cc43918735085a 0x10b639386330c5e 0x13ac51444338e66 0x10ac2588431086e) (w 0x10b439684330e63 0x13bc476442d8e4e 0x5dc21680e28867 0x904308404f809e))) (q (q (w 0x5de4d2873681c7 0x73a216c20b052d 0x127a393c02f01aa 0x8a419047338762) (w 0x269610c824e9323 0x74253ac4a30a3d 0x9b41b54a8380ca 0x99c13486389523)) (q (w 0x140427e839e9527 0x2a6e2f38a18952b 0x2a76009800f0df9 0x2a7254fc14b0641) (w 0x11b42e84a9d8012 0xb2c3094aa188ee 0x243e23a890e9547 0x2a9627080d909b5)))) (q (q (q (w 0x2a9e20683e109c5 0x10e42974aa981aa 0x2ab60ca86de9557 0x27b2557c33f06e9) (w 0x18cc31649ed850e 0x8f412086149563 0x1bf43fc89749567 0xad451949758e7e)) (q (w 0xc8406b831c9467 0x5b4121807e956b 0x17c387407f82d6 0x2ae61ec8a64956f) (w 0x143437388bf110e 0x189c46085c29577 0x67c35e48c18c46 0xe7c22b88ce957b))) (q (q (w 0x126255fc8870dce 0x2afc2048abb9576 0xe7c22b86ed117e 0x10bc21a88870dce) (w 0x3443874abf917e 0x245c01484189583 0x1b9c4674ac38762 0x26c56084e2958b)) (q (w 0x2b141d384a10832 0x2afc45f88871586 0x2b16110857c9583 0x53c1fe86e10b06) (w 0x1c4419862309aa 0xe7c46d88b5111e 0x26c20c83a70b3e 0x22fc2cd88890dce))))) (q (q (q (q (w 0x2b042308457157e 0x27c20c4ac7910e 0x118c5604ac98762 0x2b1c3874ac1910e) (w 0x22fc4438ac91582 0x165c45f4abf957e 0x2b1e46684de9583 0x1262565c1e704a1)) (q (w 0xf644438acd94ca 0x2b3e37388bf157e 0x221c085810d0e1d 0x22fc1d38ace95a3) (w 0x189c41c4acf910e 0x166c444888f0c46 0x136423084d30dee 0x22d445f8887159e))) (q (q (w 0x2aec4434839957e 0x344259849c9577 0x137c55d83b10e1e 0x20e41cf88cd08ae) (w 0xf6437686e7110e 0x20e645f8abf07be 0x1f3420c8ac313f5 0x12642cf84db09c6)) (q (w 0x1486251852093f7 0x17fa55fc2cf0585 0x1b9c567c56314ca 0x230245dc4f51176) (w 0x115430e88bb1192 0x9bc21484610dee 0x230650585f69177 0x167c37a88bb11b5)))) (q (q (q (w 0x1a0437688bf0b2e 0x221c230888f1072 0x2aec1d38a289177 0x22fc44384db07b2) (w 0x232645d86e70dda 0x1af424c819f0a41 0x139446684f9074e 0x2b0437a84291192)) (q (w 0x1b9c45f88870c3a 0x22ec41c86810dda 0x20e62cd86f08a43 0x127a290c8bf0a42) (w 0x137a45dc4990e4e 0x8842c048c988ea 0xe9c20988ce9577 0x14343c088870942))) (q (q (w 0x2b32560c8bf0a42 0x221c20684e30826 0x148428688bf0f02 0x2b3604d870e8827) (w 0x1f344fd84191586 0x1e0445f8887092a 0x2b0406885210a1a 0x23324fdc41309ae)) (q (w 0x221c4fd8499074e 0x22fc290850d0f02 0xf64532899293f7 0x27ec43d84db0e1e) (w 0x221c560841301a2 0x14842868781117e 0x27ee2b185f88827 0xfcc56487c70b52)))))) (q (q (q (q (q (w 0x136430e860f0b06 0x299445f84130b3e 0x221c290850d0f02 0x115431186271416) (w 0x104c230888f0f66 0x143445f859b1112 0x1f3a505c8870a42 0xe7c21786930f8e)) (q (w 0x10643ac83c70442 0x282c387805f029e 0x18ac2cf88db116a 0x14842868781117e) (w 0x221c248845708c6 0x1382248c41309b2 0x1e0445f84911572 0x124644385210a1a))) (q (q (w 0x22fc24885970f61 0x1d62248c5210a1a 0x2302505c583158a 0x115431186270792) (w 0x143420984610f66 0x2ada55cc8870a42 0x2ae455bc4190052 0x118c45f83a7093e)) (q (w 0x2ada55cc8870826 0x104c23188bf092e 0x282c1fe4ab7910e 0xec43878059029e) (w 0x118c3118ab7093e 0x223c55c839f11b6 0x166c44488b508c2 0x124445f859f09c2)))) (q (q (q (w 0x1e04443841308ae 0x5d2505c5210a1a 0x1d640a586d1030a 0x1f1c0778087106e) (w 0x103c217849f0d26 0x223c55c839f1416 0x222446d88b50272 0x166c2cf84e10f62)) (q (w 0x1e0445f862b0b2e 0x115c23085210a1a 0x103e24888870826 0x23d2217c8bf0816) (w 0x158c44488db111e 0x10bc1e9859b0b3e 0x127c5688023118e 0xf7c1cf870f074e))) (q (q (w 0x189c248840f07b2 0x115c2318781117e 0x1434443841308c2 0x20cc567440f8a42) (w 0x103c3c0841309aa 0x14842868887117e 0x223c3138548885f 0x2224443841308c2)) (q (w 0xc15085ca8923 0x189c10e82230c7e 0x1c343d5877f0c46 0x223c45a87b308aa) (w 0x1434443841308c2 0x22240f881eb0a42 0x22fc04f8acc8007 0x232c443841308c6))))) (q (q (q (q (w 0x7cc33086630006 0x10bc24881f10a8e 0x167c04287b111b6 0xeec1d384190b2e) (w 0xffc4298627119a 0x14842868781111e 0x22fc2cd888908c2 0x221c209840f09a6)) (q (w 0x188c31388c08007 0xf243e687b308aa 0x166c4448461111e 0x103c00183f1073e) (w 0x14343c0841308ae 0xe45f88870a42 0xe7a0f5c3e90895 0xba419141f19192))) (q (q (w 0x88e06981d283e7 0x138c270846f142d 0x174416782be8543 0xf041db43bb8bae) (w 0x118c207c4a1093a 0x10be23085d68827 0x11842e882cf0bad 0x148611988b08923)) (q (w 0x118424882bf0bad 0x19861148a468a8f 0xbca0f8c40d03e1 0x23cc3d7466383fe) (w 0x1c3e11087ae8e1b 0x160241bc19d1281 0x1c3c3ac458187aa 0x214e21486908e1f)))) (q (q (q (w 0xe7a443c4f90d9d 0xb1417748898756 0x223e179820303c2 0x1a22458c26d102d) (w 0x9b44ea48b584de 0xb0c1678610917f 0x231e144899c9183 0x23261e683c3093d)) (q (w 0xc32465c55b0cf1 0x91c03548db8442 0xac17948f38476 0xeac0f848f5911e) (w 0x250642e84a1093a 0x1382505c5f50c1d 0x285e4e5846908de 0x164a55bc1e70499))) (q (q (w 0x7bc3d64ab98482 0x13cc5038ac69583 0xc32503c8eb0736 0x13f42584ac38532) (w 0x14c2564c52d0a62 0x2141284acd8962 0x2b462c88614959f 0xd9a569c6851531)) (q (w 0x1a14297436784d6 0x27aa56ac0030a5a 0xee256bc6230c4e 0xf041dc4ad98786) (w 0x2b7629b85c495b7 0x1f5a4b5c5db12d5 0x2b7e31887d78846 0x2b8604580970d01))))))))) (q (q (q (q (q (q (q (q (w 0x2b8437480870d1d 0x2b9643c804e95c7 0x2b9e00184b91075 0x1b7a574c4230b59) (w 0x5f2575c36106ba 0x2b043a24aed812e 0x2bbe3178a3c9583 0x2bc607e85f10911)) (q (w 0x1dac37181930d15 0x2bd627684e095e7 0x1b324f0c5f113c1 0x2bde3aa86e9027a) (w 0x1d7c37a813d0dad 0x2bee23085d095f3 0x2bf63b380970dc5 0x1dd20bbc36102ed))) (q (q (w 0x19aa57fc69b0502 0x1c12580c00f0012 0x9d45804b0389ca 0x9d438b4b0584f6) (w 0x2437f4b0784f6 0x2432d46ff801e 0xd7c584c013001e 0x208436f4b0b953a)) (q (w 0x2c362cf89549043 0x20841af835b0e71 0x1bfe00986fe961f 0x212a4c4caeb1311) (w 0xc8a3f7c7ef06aa 0x4c413484b829a 0xbd2575c009001e 0x36c2714b11820a)))) (q (q (q (w 0x1dbc1d187689627 0x2c5e19d85a6962b 0x164a58cc041025d 0x184411683f70b32) (w 0x183a58dc8050c26 0x10a43cd4a05940a 0x18ac45c4b1d8842 0x2c8646c85d2963f)) (q (w 0x2a9a591c59d081d 0x7f417a4b2581b6 0x2ca60308320964f 0x1caa595c5950cf1) (w 0x1842596c74306ba 0xe8c3a04b2f8bb6 0x2cce29b87469663 0x164a59ac32d06e9))) (q (q (w 0x2cde309861107ee 0x2c2259cc3370639 0x9ec0f24b3b966a 0x9ec59a8b0a967b) (w 0xde44c487ef04ea 0x2741314b3f8fde 0xe7a0fbc27d03ee 0x18525a0c43f088a)) (q (w 0xf344de4b43919a 0x13825a2c5f90bf6 0xe642284b478292 0xe74225444f889e) (w 0x2d26373883088a3 0x2d2e14582911611 0x2a7a5a6c045025d 0xccc1b94a9f867a))))) (q (q (q (q (w 0x176c56185d2969f 0x2d4e27c81c096a3 0x18425aac06702a1 0x23325abc5e5066e) (w 0x179437385f90ade 0x13242ff4b598552 0x2d6e2b886e71062 0x147a5aec5710bfd)) (q (w 0x1b8c0d484210c66 0x2d2c14786e90d02 0x17e430485bf0b2e 0x1b9c5ae84a30f9a) (w 0x2d6c37680030ae2 0x2d7e19e81be96b7 0x1bca5b0c2a30a55 0x2d9637b8b63941e))) (q (q (w 0x16fa5b3c5710bf1 0x6841b582650fce 0x1854192833d0d7a 0x1f9e31985150006) (w 0x2da6373859714a5 0x2da25b5c88b0b89 0x1b9c5b4c58b14ca 0x178c25187e716b6)) (q (w 0x15c45ad8b670bb6 0x1f9c2cc88828fcf 0xa3c5a747e786c6 0x1f9e3f386e316db) (w 0x2d2c19e81bf1531 0x162c2df86150e0a 0x1bb43ef84cd087a 0x2d6c2b886e70fce)))) (q (q (q (w 0x2d6458485710bfe 0x2d6653c8b608fcf 0x2dbe5ae85171611 0x1b9c3ef883114b9) (w 0xd0455886e296e3 0x299437585ed0c26 0x1bb4001860f0b16 0x181c373856f16e2)) (q (w 0x159c37885f50de6 0x210c1a088609563 0x23345584b7186b2 0x15c42b78b0916e2) (w 0x2dbc3f386e10dce 0xa7c5ad8b089563 0x2da42df4b5b9562 0x2b8c1274b698dce))) (q (q (w 0x8845b482651696 0x16642cb86dd06b2 0x176c2f186e10de6 0x20645444b4b8bf2) (w 0x69428f86330dc6 0x1a0452484c10d3e 0x24cc3ee839f0882 0x2d0c4968ae70dda)) (q (w 0x165c35f85b10b72 0x1b9c5a5841b078e 0x2ac45b784a30fce 0x2066558829f16b6) (w 0x2a2615688611311 0x184a558c14b09bd 0x128c2ff4b4b8692 0x165c2cd857496b7)))))) (q (q (q (q (q (w 0x2dbe1838b0e96d3 0xde4169823d1611 0xd6c25185fb06ea 0x2dce13d837896e3) (w 0xb125b8c84316e2 0x2dd616785cf01b6 0x14ac5b083c91379 0xf242cc857496ef)) (q (w 0xe6c1ce844c96f3 0x2df616782ec96f7 0x2dfe24e8b7505dd 0x26f45bc83d10175) (w 0x98c2cc859d03ea 0x16402f81c10502 0x42c32d814900ca 0x17fc2fd8b7f021a))) (q (q (w 0x1bb425184a90dd6 0x176c1624b818d3e 0xbbc06b8b83859e 0x4440028150970b) (w 0x128c2fd8b8501a2 0x12641e1839e970b 0x14ac48884d509da 0x7d413d82629223)) (q (w 0x17c488859d16f2 0x434085865b00ca 0x1b9c2fd85ff16fe 0x128c5c081b5170a) (w 0x2dc45b7835b060e 0x42c32d49119086 0xbca5b8c49d1326 0x2dfe0fe8b79821a)))) (q (q (q (w 0x2dc65b884630cb6 0x13725c0c88b0b85 0x270a5c2c4ed07ba 0x14ac26e84090b3a) (w 0x2e141e1839f09d6 0xdca5c2c5ff0932 0x2ddc3068b8784b2 0x115c5ba82ed03fe)) (q (w 0x17ec3738b71170a 0x7f40884b718bfe 0x2dd417782ed01aa 0x2e162cf86e896ef) (w 0x7fc378854b0746 0x152e1ad862903ce 0x1034002859f07c1 0xbb4069811109c6))) (q (q (w 0x1bac5bb854b05e6 0x17ec1ad830716e2 0x26622a5c5ff0ac6 0x1bda5b8c4990786) (w 0x2dc422a84611702 0x1b9c2cf859d0de2 0x1bb425486eb0bb2 0x1a7c2fd85ff0a96)) (q (w 0xd6c31486250946 0x152e488884316de 0x24463d784a90d6d 0x2dde35d84a90f65) (w 0x2e0613a834506e5 0xb3c2ed82c50026 0xa0446286809713 0x21841b986f504ca))))) (q (q (q (q (w 0xbb406982c490c3 0x7d458448c585e6 0x152c1ac4b8b918a 0xf2c298454b860e) (w 0x4c409b81050096 0x9d41408b0905a2 0x6ec1ba837904f6 0x2e361e885fe85a3)) (q (w 0xb4c5c7cb811611 0x176c5c5486190c2 0x17ec43081e103be 0xb443768b5b0ac6) (w 0x20842a5861f0946 0xd641a7835b0dc6 0xcfc58442d1860e 0x257c40e434f8686))) (q (q (w 0x9cc2d5454b8732 0x20860c189b8903b 0x218624c83c30bfd 0xc7c19082290445) (w 0x1d0c1a887689373 0x2e4627284de9717 0x193c32480010391 0x8242b2866d0cde)) (q (w 0x6a437640018a7e 0x202a0d4c7f70d02 0x2424298453f89e2 0x19b609e830e8c9f) (w 0x1d023fbc0e5026d 0x29a43fb4b93812e 0x2e5625b890e8fef 0xfec03b834d0c29)))) (q (q (q (w 0xe641ce84d0972f 0x14f61c5853c9733 0x16f246cc38b11b1 0xe2439345bd8482) (w 0x6a60d48af28e4f 0x25da579c1ad155d 0xe1c5474b9b836e 0x163e220858e951f)) (q (w 0x2bc238bc0130e2d 0x4345934af18a22 0x275e28889d6964f 0x2b1252cc62f14b1) (w 0x12f44304ac58c0e 0x1fc600587f090c3 0x15da5cec84112a9 0x23ac15045778712))) (q (q (w 0x22fe1a888be8543 0x27125cfc62f0c59 0xd4c12749c58a26 0x27561a889d49743) (w 0x294a50fc511143d 0x23ac0f84a539082 0x1fa61a987e883e3 0x2a25cbc079172d)) (q (w 0x452053c0a7000a 0x1c5a054c113000e 0x14244f0411383ca 0x14261af89d6822b) (w 0x296238bc59f1645 0x142c57749d78a16 0x198600686608a17 0x2a2245fc631117d))))))) (q (q (q (q (q (q (w 0x179c50749e18596 0x1fa631887e894b3 0x283a544c3f9172d 0x8ec2c94a0f8bd2) (w 0x26b601489ac95df 0x2c8e002800702a1 0x17ea5cbc34106e5 0x1c1014ba38fbe)) (q (w 0xa41794ba5858a 0xc1c2cc8358974f 0x2eae0ff8b449753 0x4945d6c4930221) (w 0xb142ed85fb0ba2 0xbb45d380d30596 0xc1c46c826105e6 0x986183835916de))) (q (q (w 0x2ebe00781e5039d 0xb140028bad0ba1 0x34c1658237045e 0x2eac09282ed04c6) (w 0x2eb61bc83730bf6 0x2e0e0858b8305d9 0xd6c5c181f5171d 0xd6446c8bad05a6)) (q (w 0xc1c5d4837904c2 0x1baa130cb6f06e6 0x18a4077826112fe 0x167437882d10c56) (w 0xc1c1ac859f0dd2 0x7d45c4426186b6 0x98417982ef1756 0x2dbc5d4830706b2)))) (q (q (q (w 0xb465d582f284c3 0x210a4bfc41f13b1 0x6f4340426184c2 0x107c21189d98dda) (w 0x2e2618383589707 0x1e525c7c55d0ba5 0x2e125d4c6930846 0x210c14086810846)) (q (w 0x2e165c4826106b6 0x2eb62fc82cf05dd 0x27ec167825905d9 0x2e2413d82751612) (w 0x210c1ad8b6f04c2 0x2e14132861f0b5a 0xfe404149fb84c2 0x27ec46a88428107))) (q (q (w 0x9861ad82611712 0x184a1adc4f90c25 0xfec0404843919a 0x27ee02f832091ab) (w 0x231c4f08b6d0225 0xc7a4f0c59906b2 0x16541014b6d81a2 0xbb40178b4f051e)) (q (w 0x26241ac89e105de 0xd8432d49e18b32 0x1c7638e831e96df 0x2e1619681e31136) (w 0x1c125b7cb6f0df5 0x4241774b8989de 0x2ece29485be9763 0x18525dac58d0c29))))) (q (q (q (q (w 0x82c52a4bb789de 0x4c0ea4a0d941a 0x44a5dcc009001e 0x4c0e74bbb855a) (w 0x2efe0f2800f177b 0x1e725e0c2751339 0x172a5e1c69b0846 0x9541b945cb8a6e)) (q (w 0x226e196889b178b 0x14aa323c6470cad 0xdca32bc3d90fbe 0x8942d34bc784f6) (w 0x2f264c48b0f1616 0x2c4e0a68b13063d 0x1f7a5e5c4611325 0x52c2704bcd87b2))) (q (q (w 0xa341438b3a979f 0x53c1914b3b86f2 0x67c59d868097a3 0x146c0d086e30302) (w 0xc820cfc62b0c3e 0x2cee1918bbb0672 0x2f4e143828d1775 0xbba5eac2b90639)) (q (w 0x2f5e15c8a55005e 0xbc0fc8bbb05dd 0x2f6e42b8b0897b3 0x2f762ba83cd0bf5) (w 0x22f23ebc7d70d01 0x1bcc29b86290c4a 0x167418e86f10532 0x1fbc5ea86f70482)))) (q (q (q (w 0x1b8411e822504ea 0x13bc37648bd84c2 0x21741e0890c97bf 0x17425f0c49d0942) (w 0x164a5f1c61309aa 0x179459b4be5934e 0x2e0413d8b0b17cf 0x26242cc8333169e)) (q (w 0x2fa613086e10fde 0x2fae00580110cb5 0x23325f6cb6b0de1 0x9843708ab517d6) (w 0x9840cf86e097df 0x13e435e419f89ca 0x220a5f8c4a3033e 0x5841ba8249117a))) (q (q (w 0x414099416182b2 0x126437584a90d3e 0x1af40cf814f0cb6 0xf443048bbb02c2) (w 0x17fc2fd85730786 0x57426a8ab517e2 0x1b84190831d055a 0x2f7c5f78be904c2)) (q (w 0x18a43128b6a82bb 0x2fa45ea81618dee 0x184c2ec831d0532 0x1bc413086e102ba) (w 0x9260158ba6833f 0x22f61e483c70bfd 0x6045e98b1f0d01 0x27841ba83730dea)))))) (q (q (q (q (q (w 0x1f7c376859d1106 0xe7c2b485ff0946 0x2c7e5f482610dc2 0x158401884950769) (w 0x15ac37c81fb05e6 0xe642c88bbb0a7a 0x178c0cf859b163e 0x2fac0ae86130c2a)) (q (w 0x2fa45ea831d156a 0x26ba0aec2610dc2 0x1f5a0cfc15d0b3a 0xa4374865b0132) (w 0x158c10982630b3e 0x1bd419986e30c3e 0xbb417980d30fce 0xcec58489af03ea))) (q (q (w 0x984370815d066e 0x133408847d797d2 0x29540b047e78972 0x26bc0fa82ed0532) (w 0x1b8419b833b1612 0x17640cf86f104c2 0x5745f487d70bf2 0x586068832282bb)) (q (w 0x2ba20cfc2b70639 0x9bc34047d784de 0xbc068865a963f 0x19418d82ed05de) (w 0x5745f482610dc2 0xc7c12e89ae96d7 0x5745b582610dc2 0x8b24d7cbe905da)))) (q (q (q (w 0x2f4c2164ba7801a 0x220c4f08373046a 0x5c212ec31504ba 0x12e453281c10a0e) (w 0x494002805b0222 0x11dc09280eb045a 0xa5c10985ff0bf2 0xdd411a8b0717a6)) (q (w 0xab45b589e106e6 0xbcc15b8beb062a 0x1b840ae89af04ba 0x25e2216cbe904c2) (w 0x222c37582170746 0x1bc4374810d0046 0x16742cf89b91776 0x10b4441822504ae))) (q (q (w 0xc545f5825d05e6 0x2dac4d782b9056e 0x2fa413086e10c52 0x42c177415d82ba) (w 0x10b60ff82ec84bb 0xbbc17981fb1775 0x25e618a83729117 0x21b24d7c3a30dd1)) (q (w 0x6ec1bc852d0422 0x2dae0dd837890db 0x24125efc337063d 0x1a7a5f4c06500d2) (w 0x2b5a5f5c6b10a22 0x4c3504ad78bb2 0x5f25f7c009001e 0x19da242c629090a))))) (q (q (q (q (w 0x2fc6009800f0012 0x2fce009800903a1 0x4c00780090e0d 0x1e5c0f7874097eb) (w 0x2fe6130831097ef 0x13a5fdc2af05d9 0x9843f9487590ea 0x2ffe29b8ac497fb)) (q (w 0x2fd400b85191051 0xc009800f0012 0x14940c085e50946 0xdd42fc85ff09ca) (w 0x16dc2cb85b30c2a 0x265c1b982930512 0x27d446d8bf08a33 0xa9430282610b32))) (q (q (w 0x2c0419986ff064a 0x4c5dc811310c6 0x265e28c8341068a 0x73c4cb82ed1539) (w 0x3c08980130012 0x14641a0834503ca 0x27d60438894932f 0x178c2df87dd1549)) (q (w 0x17e42ff860d0c16 0x265c14785190ae2 0x300e2ed85f89803 0x13041cb88e3119d) (w 0x22f40f585ff0896 0x30042fc860b0b7e 0x15c41bc81c11806 0x14641a38997051e)))) (q (q (q (w 0x30163ee8a489803 0x15fa600c5971801 0xc422bfc6070442 0x18144504c078c0e) (w 0x22f4220839e9143 0x182c2f185bf1813 0x265c2b8828f0a32 0x30362368b9c9817)) (q (w 0x2e725b3cb67132d 0xe241cb8c0f8b2e 0x30045b3860d1816 0x182c5d94b678a32) (w 0xde45b385f90bfe 0x14644cb828f0ae2 0x17dc291860e8a33 0x265c2f182a2932f))) (q (q (w 0x7bc46149978b7e 0x1842461c35d0bde 0x22c3ce4b678666 0x1814301875c9767) (w 0x302e2f787bc9803 0x304607e80f50d61 0x304e39c82210e91 0x3c00980091051)) (q (w 0x1a9407b8742982b 0x63c3494c179822 0x9841274c198316 0x307600780169837) (w 0x3c00980090cb9 0x30861a08374983f 0x1bca580c0131601 0x308e1108697010e)))))))) (q (q (q (q (q (q (q (w 0x306e11080871835 0x11842068be109bd 0xf0c1e687c4984b 0xefc1e387c4984f) (w 0x74c1ef8b709853 0x1f142ea855101a6 0x2a3c23d87191796 0x30944828c27073e)) (q (w 0x118426f840d11d6 0x101e28984068e33 0x94412680510a41 0x148609e882080a3) (w 0x2042547c261061d 0x6341b44c2784ca 0x2f641794c2b85fa 0x15141048564985b))) (q (q (w 0x159604b87948413 0x1f62617c0971129 0xd540ae4c31810e 0x30ce1b0815c86ab) (w 0x1ea261ac35b0d9d 0x2a3a61bc5eb0be2 0x1f243b94c39827a 0x63437847c991e2)) (q (w 0x236411648f18d6a 0x30f614383769877 0x5e261fc3a30809 0x1baa620c261182e) (w 0x6c0e44c43810e 0xc7a00dc24d049e 0x7d438541c98566 0x311e0a18814988b)))) (q (q (q (w 0x26c615d89b10bad 0x18d2624c0db0ba1 0x13342fd4c4b8282 0x30ae61586b0989b) (w 0x18b2627c74304c2 0x10e42984c5184c2 0x31562cf883a98a7 0x14c429684fd1681)) (q (w 0x31664f9895f18af 0x61c3cf86910d9e 0x1df40c081950322 0x1c2a62dc18d0d62) (w 0x6d44054c5d8686 0x4e409e86cf09e2 0x16643d34c5f8efa 0x318e1d286b098c3))) (q (q (w 0xde2632c1ad06f1 0x9d43854c67836a 0x31966328af304f6 0x98a508c39d1421) (w 0xcfc62e4c6983ce 0x1b3c63286b098bb 0x14c2632c189031e 0x10ac4af4c6b9682)) (q (w 0xd241a5870a98db 0x23a613088e898df 0x1e92638c5db0c25 0x31d66288c738c0e) (w 0xd6a63bc8d910c5 0x12c4295435b8bb6 0x31ee2c587de98f3 0x1ea43028c3718a1))))) (q (q (q (q (w 0x20ec0d7882c98fb 0x180263fc77d0006 0x31f43a14c818ae2 0x320e3188c6098fb) (w 0x1d5c3b48c7f18fa 0xc3a63fcc7718fb 0x19b43754c858c0a 0x1ea4152860504c2)) (q (w 0x321e3b483270e86 0x31fc36783270cd9 0x1814375876904c2 0x1d0c63b87a9054a) (w 0x15ac33c466d8eae 0x36c60185d118ff 0x184c1a48c6f057e 0x31f63368c7d0bb6))) (q (q (w 0x184c48cc2451231 0x1b3c64385db1266 0x19b63ab866d18fa 0xa641528c770f51) (w 0xb8a63bc7430eae 0xbf41308c4f0c36 0x1ac43a186eb182e 0x31f629086ce989f)) (q (w 0x234e3d48c3711a5 0x1da4627832518e1 0x234c3ab8c770cda 0x19b43588c1705fa) (w 0x1da43a1875704c2 0x146c3cf466d8dd6 0x17ec62684a30006 0xa469c4e50bb6)))) (q (q (q (w 0x32143d44c4f89de 0x320c09e826111a6 0x1bac3b484f90d9e 0x234c193888691a7) (w 0x13e463e48878ed2 0x19b462788870d62 0x1d0c3ab826118ee 0x1da43758c5b0dd6)) (q (w 0x221e2ed8b208cdb 0x234e52584c30a59 0x2d02450c2611141 0x31de296852f098a) (w 0x246644389191265 0x17da63ec2a5151d 0x214c28e4c838c12 0x4f4130882090a7))) (q (q (w 0x148629086b0990b 0x9d438583410a71 0x15ac601453984f6 0x31d42f78c370f46) (w 0x18bc1a083450e16 0x314263ac5190f4e 0x14643d38c370c5e 0x31d463887a90c0a)) (q (w 0x19b43a180030f3e 0x23646244c758eae 0x1ea42ed8887057e 0x1d0c3ab877d1142) (w 0x4f43368341064a 0x1bac63a8c670d9e 0x221e33687570a72 0x26540c08c551881)))))) (q (q (q (q (q (w 0x1bac09e888706ee 0x14e463a8c670d9e 0x1c2a29cc66d0eae 0xa044294887868a) (w 0x1e9c3178c4f09ca 0x1bac3cf8c650a32 0x300c1e688cc90a7 0x4f445087a9109e)) (q (w 0x1df419283470d9e 0x19b429c86eb0e86 0x19b442983730eae 0x24d438548538a72) (w 0x13241a083450c1a 0x1482620c77d1062 0x140c3678c41132a 0x9843758c4f10a6))) (q (q (w 0x14e433687430eae 0x14e61308a248a43 0xb7612682dd0619 0xb72336c5950f4d) (w 0x98453842dd84c2 0x255e60b895690a7 0xa94186c2610619 0x4fe09f8c4a944b)) (q (w 0x18b2538c2210f49 0x27cc3ef4c41986e 0x7a414d4c4998a6 0x7a610d821f03da) (w 0x14bc29885010fbd 0x86e3198c5083db 0x1e7c0018c730bde 0x87e3ab87430ed2)))) (q (q (q (w 0x88416e826d0cd9 0x1e8c3a18c510f4a 0xc3cf86330537 0x31cc3ab85210e56) (w 0x87e3b48757043e 0xc130835b1881 0x1b3c192879f0c66 0x176c3d442dd864e)) (q (w 0xc9c16e8605186a 0x1d5c3b4821f064a 0xd04443421f8e86 0x1406628875685bb) (w 0x1e9c31785390e85 0x29bc16e45398a32 0x2cbc2c18ac48cdb 0x218c336c5350cda))) (q (q (w 0x221e3d285db0f46 0x2b0a336c5db0cd9 0x1d5c3d2822104c2 0x14e444385210e56) (w 0x1cac001879f043e 0x98462087570a42 0x18bc00187430eae 0x1e7c10f85190f4e)) (q (w 0x244046863a8a73 0x1d5c63985388c77 0x221e06d82be8a73 0x164c43185d103c6) (w 0x14645cf87a69587 0x1e7c001875704c2 0x1d0c2f78ac5843e 0xfdc3368ac2973f))))) (q (q (q (q (w 0x176c5978c710f4a 0xc94290872b0eae 0x1e8c10f85190a72 0x1d0c5628c37173e) (w 0x1baa10fc75718e6 0x6f45554539982e 0x98453883128cdb 0x29c641d8c508627)) (q (w 0x28ac2fd83ed0fbd 0x4f436785031266 0xa6a515c5db0efa 0x6e4629883b0a92) (w 0x176c26685f70ac6 0x9841b386911856 0x1b3a1b3c6eb0e86 0xc941938c710a06))) (q (q (w 0xd9c0f483108a93 0x98438487a10ef6 0x15243758a2b0e86 0x7a614c88630a6a) (w 0x7a431385ef0535 0x5e20f4c5490e86 0x21443588c17031a 0x28ac13081e90c3a)) (q (w 0x214435841e98dd6 0xa6e3b4874305fa 0x152414d81e9061d 0x1bac3b482611456) (w 0x140c0d7880a83d3 0x1df409c813d0d9e 0x1d0c15289568537 0xc3c14d8312861f)))) (q (q (q (w 0xc3e3a182a50dd6 0x20b40d78c870d9d 0x1d0c61b877d14e2 0xc441b288a08623) (w 0xc3c17e86b10536 0x1bac0f487a9186e 0x148439587430eae 0x14b20f4c769043e)) (q (w 0x13bc296429b9062 0x174423382be861f 0x15ac33c88630623 0x13fc638834105ba) (w 0x176c4278c030fbe 0xc4e0f4821f0efa 0x1bac62f8c7d0e85 0x21c0c5817486cb))) (q (q (w 0x10e454c417584c2 0x5d43488367837a 0x26543588c1714e2 0x317c3be8365064a) (w 0x22843a141758dd6 0x262a1b2c6eb18be 0x265460b837504c2 0x5d430e8365064a)) (q (w 0x15820bac6eb18be 0xc9445043658a7a 0x1ea461b81748a6b 0x1d0c3ab81e90626) (w 0x31cc10f85210e56 0x22c43d341758eae 0xa44145870a83d3 0xc4e1308a9a843f))))))) (q (q (q (q (q (q (w 0x1baa290c89718a1 0x205c3ab482d832a 0x228662288c490a3 0x9c2458c1011029) (w 0x9c64278c03079a 0x300c63883cd0a09 0x15a44214957909e 0x28ae54d87a89317)) (q (w 0x29c614f85e517b9 0x78c2f282cb166d 0xaae33882aa9557 0xd6c338c2611455) (w 0x1e8c40b83270d9e 0x23121adc7a704da 0x17843854a2b956e 0x15a426785fe9587))) (q (q (w 0x7a62ca81e8958b 0x2e7e3f980970dd5 0xf344b685831375 0x23144278c030ac6) (w 0x1df4637834903ea 0x86a5eec7a702ea 0xc3ab87a50c0e 0x275a10dc79f0ed2)) (q (w 0x225c48c8c2b89ca 0x1e8c3be8bdd0436 0x1e7c2ce859f0f26 0x19c210dc5990f4e) (w 0x19c63d187570c66 0x86c3388c2b18e1 0x16742cf87a70f26 0x1da4001879f0b32)))) (q (q (q (w 0xc941308b508437 0x18cc3d186790a42 0x86c39582210c0e 0xc3cf87a50eae) (w 0x18cc19281e90ed2 0x1e7c3ab821b0e56 0x16bc60141e98ed2 0x1e8c1ad8521165e)) (q (w 0x14863d287570c0e 0x9b430985e51455 0xc9c36789571856 0x1e9c3c9826d06d6) (w 0x7a429085950b36 0x1e9410d872b0442 0x5d43ab82610efa 0x1da43cf86330006))) (q (q (w 0x7a63b4879f105a 0x183a10dc95f0a55 0x1f7c432452191c6 0x2312338c77d0b16) (w 0x22840ba482d83ea 0x28ae2f288c49143 0x2d4612881e71189 0x28442f187df18f1)) (q (w 0x30d653c8c7897bb 0x14b2620c5971075 0x13ac2964c458fbe 0x2a6421f8b410fbe) (w 0x9b462a872a9897 0x3156222883098a7 0x1e9c31888e906b5 0x23a60dc8c7686b7))))) (q (q (q (q (w 0x178c29b85811491 0x183c30382210f52 0x1cac3d187a51266 0x1d5c2cc85950ce2) (w 0x18c4428458189de 0x294c2c888a090a3 0x251c30a85e30bca 0x167c42883250a92)) (q (w 0x1e9c27787690eae 0x1e4a428c1e90b02 0x1e941ad859b173e 0x9842c088510e56) (w 0xd6e0f487690eae 0x183c2da85f50a55 0x16063be8671132e 0x140444b891918e1))) (q (q (w 0x6cc3d187a50c0e 0x1a443958c4b0b3a 0x1e9c318827304da 0x13bc1ad82650b02) (w 0x7a43b487570efa 0x14060458ba086b7 0x15242c0cbdd128d 0x13bc3be8817064a)) (q (w 0x7a43b487571076 0x1e9a0f4c35b0c3a 0xd6c0f48c4118a6 0xa8c0f641e98ed2) (w 0x316c375435b89fa 0x7a60f484fd8ed2 0xdd41bc828d18b9 0x9ac408454983d2)))) (q (q (q (w 0x147c241817c8ce3 0xcae323832a90a3 0xe7a323c9d70f7d 0x17c44ad48a187c6) (w 0x256e2b985fe9233 0x12a4cbc0850a11 0x107c34c4b9f87a2 0x248258ecb1d0d1e)) (q (w 0x17ea5eec99d046a 0x17b43a34c418c1a 0xf342684c4b8be2 0x314e2fd85f908ea) (w 0x1b7a62dc0110459 0x3e434f4b939726 0x2bb262ec481182e 0x3c5f94c5f81ee))) (q (q (w 0x10c0994bf383ca 0x319e076813298cb 0x31be19d83371829 0x31ce3cc86030f39) (w 0x266a38ec71d0639 0x2c7428f4c7584da 0x1406135850098ef 0x1f525dac33b1769)) (q (w 0x1a451a4c7d8836 0x321e0e782ec946b 0x3b2644c26d15f9 0xc82065c0cb08fe) (w 0x139c32f4c8b845a 0x18cc3b444e789d2 0x4f40bd44e98f3e 0x288437b4c8d812e)))))) (q (q (q (q (q (w 0x32460fd88c4991f 0x17fa505c58b1415 0x8645d045678ace 0x32560fd8a549927) (w 0x268a64bc2270641 0x51c6234c999776 0x326e03a816e988f 0x2f7a64ec043016d)) (q (w 0x30264fc00f1776 0x4c60e4ca198fa 0xb3c0894c1d8012 0x326e1a58c9a9947) (w 0x2e2652c1d3190d 0x10c0964ca780da 0x32ae30186f69953 0x76a656c3f90171))) (q (q (w 0x5432e4caf8402 0xcd43854cb18022 0x1e8c2f787429967 0x4c33a4cb59896) (w 0x1ef265bc00f0012 0x225e44b87a30bd2 0x1bda65cc35306d5 0x13e430a4a199432)) (q (w 0x2400986729977 0x8343894cbd801e 0x29a403880b6841b 0x2adc1794071824e) (w 0x2ade2b88c028e27 0x1b1a2e6c5cd0bf1 0x9946174cbf8312 0x330e0a388269983)))) (q (q (q (w 0x19aa662c23517e5 0x2400780130bd6 0x17ac36f4cc7953a 0x179c3a34cc98dee) (w 0x302c3a64ccb8bd6 0x6243624c0b9996 0x1d8430387c0999b 0x180c3d24ccf9802)) (q (w 0x2b8c1284cd18f52 0x3356667862c99a7 0x1e6266bc5190f7d 0x2ee266cc7550c0e) (w 0x1b8266dc3450682 0x19fa66ec6f30c0e 0x2cda66fc1890326 0x1c72670c1e30682))) (q (q (w 0x2c7c37a4ce38226 0x27364e68704963f 0x1d22672c13d12c5 0x1efa673c7390c0e) (w 0xa5a674c75f0442 0x1a02675c1e103c6 0x1d7a55eccdf157a 0x179c3dc48b5916a)) (q (w 0x1e6c137868e99db 0x33c60c4896499df 0x1a6437a8af912c5 0x33d60c286d099e7) (w 0x9bc344813d0cfd 0xcbc61e4cf795f2 0x33ee33d86ec99f3 0x1aa267ec12505e5))))) (q (q (q (q (w 0x1a7a67fc195031e 0x1a72680c195034e 0x1af2681c18f0312 0x3416681869f0336) (w 0x317c3aa8cf10d99 0x1a9a683c0f71866 0x323634e86af191a 0x1e9a684c097143d)) (q (w 0x1bca685c793147a 0x2fcc5454cab9956 0xa1c1498cbc9a1b 0xa340d883789a1f) (w 0x64c0d2869e9a23 0x1a040c7867c834b 0x21cc4624d13834a 0x5bc23e80ea9a2b))) (q (q (w 0x6c461e447d82d2 0x346619f8b009a2f 0x2a3268dcc330c59 0x44c4314a8d868e) (w 0x28141a08cdb1a3b 0x1e7268fc5db18e2 0x347a690c18f18be 0x3484691c5db18a6)) (q (w 0x120408c8c330a2a 0x348c44b4d258bd2 0x46428a8d250b36 0xf345b44d258902) (w 0x1e5a5b4cc03109e 0x3484601856b18be 0x34942f685e9031e 0x15cc2684d279866)))) (q (q (q (w 0x34a6601884f1542 0x349c2cd88970cf2 0x120408c85151a4a 0x349e2cd88969a4b) (w 0x346c3028c5f0ea9 0x30cc28a8d231a42 0x3494240818f0232 0x34946198cd516d2)) (q (w 0x1efc303875e9a43 0x31dc5468d069a57 0x34b60c78d089a0f 0xa1c1208cbb0381) (w 0xc7a65dc37506e6 0xccc0c782b91302 0x18b462f8c729303 0x30cc6928981031e))) (q (q (w 0x32ec64c4c5f9a42 0x145408c8c998666 0x34841258c5f0b36 0x7e4233811098bf) (w 0x348617682ef0bae 0x12a40c785191a0d 0x13e45f286149a0f 0x2cdc1468b750382)) (q (w 0x2f960ef837506e6 0x1744306887b0e41 0xaec5f28347142a 0x166c2cb86791a42) (w 0x120408c85151a0e 0x317c69280f70952 0x1c866928c3319aa 0x2ac418f8a0714fd)))))))))) (q (q (q (q (w 0x70450ac14b09f2 0x26045a78375051a 0x120462f87210666 0x1c8608c8c330a2a) (w 0xbcc2508033081d 0xbb42ae85d69303 0x17362a785cc8abb 0x29fe2ff85550f89)) (q (w 0x2f96179855f0941 0xba462fc4950ac1 0x173457d8a7f0bea 0x2bda2aec4610aba) (w 0x17360be8179012e 0x15d22a4c1b10a91 0x29fe2fd85f9097a 0x17e257bc3431a2d))) (q (q (w 0xae41774d0796ea 0x28e61a18a389a2f 0x1a6a2e6cc330b99 0x223a210c79d0842) (w 0x127c49882f30066 0x7846484d21893a 0x34961f684e09923 0x26725c2c2ad1709)) (q (w 0x2eba697cbbb17a6 0x2ebe69782ed10ae 0xbb2698c9d70f85 0x179c3dd4d2f9a5e) (w 0x1e7269ac7c31a67 0x127a69bc7970bce 0x33b43e043af875e 0x34ee08982ee9a73)))) (q (q (q (w 0x3c0f280091779 0x235e1a088d6977b 0x155c691855d05e5 0x17322aecc030ad6) (w 0x17360778c77151a 0x348e16e8cbb0e15 0x342a69ec5150ab9 0x46469e4d3f831e)) (q (w 0x26cc6948d229a7b 0x2bea691c5150cf2 0x38c59b4d418bb6 0x19e46a08d2281c7) (w 0x350612585a09a47 0x34f439081191a45 0x350e2ed8b449a7b 0x17fc2fd85571455))) (q (w 0x14640c785cc9457 0x155c6834d458b36 0x14643908d3f17ca 0x166c6a282f305de) (w 0x28ae2518a2a97cb 0xb125f2cd3d17ca 0x2604498897b11ae 0x173668585cd05de)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,1835103),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(13,727939572995843260595935985704),(16,515043509127709532471063355532),(26,12885680192),(29,62870636635062723996123271),(39,95663820357678),(40,1115127104774152607910333941118177508008804358),(56,4401763257926294919824250980384907),(63,544755278406032920444406988938),(65,995390086119030925),(83,113261375783055),(84,117659959230615),(101,1103480875222524053),(110,64383048328715367900954771),(113,134156526256305),(137,98968060395688),(138,436896998114123801),(145,14496964777),(159,117570471193471488694116358),(174,516126),(176,842270998262898835),(186,117660227911766),(187,806239998461861919),(207,846779546565165203),(210,83569393541137),(212,123158188392481),(228,846779546430816403),(230,11289920815357093109778),(231,873790146729820294),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(235,14905419600110310195234),(236,873791246241448070),(237,873793445264703622),(238,873797843311214726),(242,107214464712872),(244,117660630597718),(245,8265082710607321956496),(246,1013424278388080797),(248,119311106113690),(249,6899906535768877908119),(251,788223404620783751),(257,1035923583082487942),(258,1035927981531652230),(260,1621361293842251815),(262,126455515504777),(269,8302025739450220822681),(271,8892294512816187121750),(273,873796744135131270),(277,102266259734699),(278,95669055742090),(279,102266125508746),(292,12282093703),(302,118209782366355),(304,516155),(312,133606770786481),(333,1013428676837523616),(335,1900725),(336,114912522731674),(337,1085491219483205826),(340,14765482165),(341,277331515718200797126260490274),(351,837769598330101906),(352,1089973376620331187),(353,1089971177462849682),(354,1089973376486105234),(360,1099010262756090006),(366,963876435814318166),(390,549472143847866410),(391,15101264032),(392,73753441132027985081565363),(393,576523981135003707),(405,247606446115881701997610811420),(423,869298643206905886),(426,532543),(427,4353697344013394558998),(428,12483674175),(429,8892344074953217540253),(434,1089998668676251814),(435,1013423728632537233),(457,14794739153262386675778),(466,436879402505281550),(471,1040450275608486038),(474,963883583378350214),(475,1035941177416278150),(476,1035945575462789254),(477,8966135548799832473746),(491,1486246156249423882),(496,113263389532298),(515,355825057190371342),(518,14094540954),(519,8486470663288824971398),(521,8486470661086043594886),(522,532372252231862468736674037895),(528,8929151952371149709393),(534,127005875388591),(535,133605831139506),(537,132506252411087),(551,1080987069898670224),(552,8265100726655300206736),(564,1089988771796639890),(574,465519862336850895076083253388),(578,35969011513273277734969358),(584,133605831139509),(600,1013426478418354370),(602,118211795427475),(627,123314123386407213708361757),(628,1008923977161121878),(638,117660629778465),(640,355820107844632593),(642,121509458231453),(644,391843406298734606),(645,508960090113040416),(651,1769653),(652,1974465),(656,8929287102148124500114),(666,851243555451494426),(668,963870386016665623),(669,16242229475),(670,1982691),(671,1013416579524960410),(675,8966135551548611543186),(676,7896075760540889260118),(677,8892344063958101262489),(678,4353895526037841174575),(686,8966158074495020490904),(690,8265069139324829949967),(691,16175128792),(699,133606837739720),(703,486447588594638895),(704,73148314112427814026756284),(707,4219246330294658328979492876402824),(708,100616656593031),(711,1085495067303846033),(723,8929070911221921120426),(733,8117535783463901823170),(734,15906513073),(739,7785075503138941591602),(740,123709823844553),(741,36876591447820373215297586),(742,1483635293890758912357542420299683641881511268915737788447),(761,14352102880380696838198),(794,14351864145614343323654),(795,6604465837232600956950),(796,14315123789751604543522),(797,122406174417886809864421391),(798,15089733908562725388294),(799,15089887040847405711394),(800,3318025),(801,3186967),(802,14499591230488700059682),(803,8854914590273574658080),(804,14499591248083033849922),(805,15053079155181659799606),(806,120960171851915),(807,8302003221452083970208),(808,3350823),(811,8302025739450422223042),(812,80273610948675),(813,80273610948638),(814,1035908187906162790),(815,15052993570294320398402),(816,8929066404873044705419),(817,127005875363990),(821,1089951383434608754),(822,1013430876330533009),(824,38688024574639534145527825),(825,1080944184179867760),(826,702641815480746012),(827,80273610948714),(828,1884387),(829,391843406298734618),(833,508960089509019662),(834,1013429227197423810),(848,684627416971264024),(863,1085491219818750146),(877,391845605254864921),(892,15503917225),(893,783706608773414958),(894,819735405792378934),(895,837768498281513018),(896,7969961829225159319755),(897,3579024168757156331537),(898,129757137608891),(899,927821796849270862),(901,963869287847886934),(902,67703387952537001729056806),(903,1008908577555210283),(905,6752183905009883537450),(907,968389380350853254),(908,133606300901530),(910,846779546229653676),(912,3914958178248356160407062704283673),(915,116009685147786),(919,7969754636150751019153),(920,123709085573314),(921,972895730904776839),(994,133605160050886),(995,8264925050529462878257),(996,8855301942176215605295),(997,508960089509019718),(998,121510599205058),(999,2287612463763440263185),(1000,783720353071489158),(1001,977399330331181209),(1002,436897547735801887),(1003,4722875446807444709393),(1004,3468280637427441385486),(1005,436884900063395854),(1006,119311240405195),(1007,123709622419650),(1008,954878033860771985),(1009,12953542816),(1010,3800308532600855978026),(1011,1013429223304609926),(1012,508942495779250208),(1013,8855139778499468304443),(1014,4169401061505165893649),(1015,12886392895),(1016,968386083359498375),(1017,3947882487389555646478),(1018,6862972480582209224718),(1019,61662374952286191237669000),(1020,8965991420966902775942),(1021,4169256928722152669222),(1022,120958292803731),(1023,1040450275608158358),(1024,28412044404924499361996814),(1025,7121280982050149761170),(1026,16375980203),(1027,121508920557632),(1028,8117436675131752792204),(1029,1013430875457847450),(1030,15571017881),(1031,16309174450),(1032,4722659249833994616863),(1033,134156593594569),(1034,963850593868234838),(1035,4722659249834732945440),(1036,16174645278),(1037,132504104542368),(1038,4722875449006535221265),(1039,123158188269598),(1040,28412044404923949471973401),(1041,1103501219409232066),(1042,1008911882130563130),(1043,864771402066083904),(1044,1008886590141939808),(1045,1013428677307285664),(1046,8929061901823508865193),(1047,123709488210123),(1048,123709890822338),(1049,13893214362),(1050,105558351282222),(1051,4722659249284238778385),(1052,13892370462),(1053,14362984543),(1054,107214867234971),(1055,972895731106586831),(1056,1802435),(1057,134153841950908),(1058,1040432131183337622),(1059,121510263587010),(1060,16376324249),(1061,102816283967635),(1062,120956615057555),(1063,1990872),(1064,21270061779490269103459870686084063246),(1065,4501275802401184669725),(1066,103366643761291),(1067,106115422896301),(1068,106115422896282),(1069,118761685434515),(1070,14430003350),(1071,1089988770453708864),(1072,14430126281),(1073,16309305522),(1074,132506252411074),(1075,16309354712),(1076,1049456368438526038),(1077,123708011634841),(1078,1013428676367556761),(1079,58337349238422802915295372),(1080,117659421892654),(1081,103916131229862),(1082,102266259095598),(1083,529900599445647248913774854158),(1084,113261375381550),(1085,120960373612683),(1086,14362894431),(1087,8486340029205837258813),(1088,8929061886975671803965),(1089,12886327359),(1090,64684615430580104554086422),(1091,950361788171845811),(1092,8523364152535621886146),(1093,1040434330542112918),(1094,1008869545362612320),(1095,599232499111764944048062873734),(1096,116560246309013),(1097,7563885732483294199948),(1098,216198623187427342),(1099,133056343752823),(1100,1035930179346415643),(1101,7121285486199667286183),(1102,102816619348115),(1103,8264988119618695200826),(1104,116561655906381),(1105,8264983606673286561936),(1106,972895731307823254),(1107,64987511355640464807239830),(1108,36876591452328370553446455),(1109,6604483882421530288226),(1110,3947882487389488463886),(1111,842270998531358858),(1112,64684283546847403920375894),(1113,2170465435547780508135207559380998),(1114,8855274904080005603375),(1115,797171222059466766),(1116,4169401061505165950993),(1117,7969961822627082592394),(1118,1712329),(1119,4169256924873861890073),(1120,8929287084553790709906),(1121,4243215040154167599151),(1122,1089973376687440038),(1123,132504104689837),(1124,128107534688406),(1125,1859783),(1126,14832697538),(1127,115462278545602),(1128,3800308532600855977998),(1129,1085491220019953824),(1130,1067447680156934282),(1132,1859759),(1133,36876185380734129878220847),(1134,120960373448851),(1135,15839494325),(1136,7785075503138874343474),(1137,1103514963975757970),(1138,58336906516558436010918024),(1139,14765490285),(1140,1013430875457790097),(1141,1597594),(1142,1085491220020134095),(1143,134155184119995),(1144,1035911484024561697),(1145,8744666513181148037259),(1146,599232499111764944048062873743),(1147,118211594215559),(1148,8302003222551797006486),(1149,1049455275437293762),(1150,7084387452663326171179),(1151,936862535705477262),(1152,1103501219409182857),(1153,1013428127551529110),(1154,133605092835482),(1155,1094477526070509718),(1156,1013429227600052418),(1157,7933054828629255053506),(1158,995414828352340162),(1159,1013431426757492930),(1160,1008889886528970839),(1161,123709555318944),(1162,936862535503896711),(1163,968389382498336903),(1164,391843957598208031),(1165,4169243409676329164814),(1166,529881862313000388621442007054),(1167,1094477526070542490),(1168,869297544030929050),(1169,12953428128),(1170,62262557681484516899020814),(1171,123709823721632),(1172,15101141152),(1173,15839494205),(1174,15839469781),(1175,116011027513491),(1176,14161469587),(1177,16309387484),(1178,134154915750057),(1179,977398780709625990),(1180,8855450584058294812829),(1181,133605160050838),(1182,133605831123122),(1183,133605831123098),(1184,1040449725516693654),(1185,16309223605),(1186,553978492321464352),(1187,16376406204),(1188,6715398548333900587023),(1189,851278746333962378),(1190,3210012709596625584153),(1191,1094498968359362743),(1192,1013430876196315281),(1193,16309305554),(1194,990907380568522946),(1195,133603683434653),(1196,4501537040869876047934),(1197,14497161385),(1198,106115489833113),(1199,1013429226861772953),(1200,134702725243050),(1201,2914864804417272758289),(1202,3468253615829677219862),(1203,5756068777307792465944),(1204,1040449725315375251),(1205,133605830910135),(1206,508966138500882511),(1207,3579091732100301447185),(1208,28412671625748202878320657),(1209,3579060197554175295513),(1210,73450582312183234219262006),(1211,106114214789265),(1212,869297544433631403),(1214,1035925232752582790),(1215,4722875442959758254112),(1216,8486470663288825241750),(1217,3579091739248066830368),(1218,106115422724249),(1219,5903647236803349586055),(1220,12215238719),(1221,1099006417686773948),(1222,5276192177532912787478),(1223,1013423728632537241),(1224,846779546028163211),(1225,118761685926023),(1226,123708011675801),(1227,644062579161038879),(1228,69521204589670402503540930),(1229,4722875449007676186672),(1230,106115422879917),(1231,16376406231),(1232,123709823836368),(1233,1035928531555958952),(1234,770149624362426382),(1235,15906521293),(1236,14497259731),(1237,130307229155533),(1238,118211594018951),(1239,927798153926205470),(1240,133605830877331),(1241,133605830877365),(1242,134156593717464),(1243,127557846081747),(1244,58639839069350577686372486),(1245,133606502105282),(1246,1080992019110232231),(1247,1080990368903266471),(1248,38688024583653881836445721),(1249,69521536631063729275470018),(1250,508950193568473105),(1251,8006463442074871758880),(1252,16376307865),(1253,115462278439051),(1254,584366036113154693262364770336),(1255,869297544366366874),(1256,1040450275608510671),(1257,1013405584475693119),(1258,4722659247085215547417),(1259,508960090381475872),(1260,869283245211238416),(1261,3578947591070816616470),(1262,1067415241073893455),(1263,4722915973707069898807),(1264,16174817343),(1265,1094507216106168533),(1266,127005270589486),(1267,28412966760142583349092377),(1268,851282596369686674),(1269,36876591452328371157786706),(1270,869289846577012881),(1271,127005875183751),(1272,127005875159175),(1273,123708816728209),(1274,216198623187427345),(1275,3210026236888182112281),(1276,1049465722005545138),(1277,846779545692528779),(1278,100617260769449),(1279,120960373629133),(1280,133605764030669),(1281,1040449725516931207),(1282,16376365229),(1283,14295728282),(1284,118761685827607),(1285,1085495618066653389),(1286,8966153550553756868782),(1287,4722884455656973852734),(1288,1089994819244777677),(1289,133605227159746),(1290,1089988770185830557),(1291,73147908202978552159813771),(1292,73144734984644371952394270),(1293,8855306445777454497936),(1294,8597155608787634299030),(1295,3210012709596625575950),(1296,4722915985252411957310),(1297,1094478076094898330),(1298,4501523500931586908202),(1299,134156526518476),(1300,1080984870539821250),(1301,1089998115900416089),(1302,129756063924418),(1303,5571340082712265613338),(1304,972895730301067417),(1305,133605830910133),(1306,130305953980587),(1307,819738705199775883),(1308,869298643206905995),(1309,62871706699349633019265160),(1310,38689795628729638756933664),(1311,106115422830746),(1312,103366643826845),(1313,1040450275608019079),(1314,1089975025887764626),(1315,8929066404872709161106),(1316,1089992070465749194),(1317,8892344074404669964448),(1318,8929188018558074314926),(1319,14765211723),(1320,990905181410640010),(1321,8929215041255417430220),(1322,133603213631654),(1323,65289816489413132611166344),(1324,4722884455657577889854),(1325,972895730502123655),(1326,134156593627341),(1327,15101264080),(1328,127008023060630),(1329,1998937),(1330,119311441690818),(1331,1040450275608289415),(1332,119310703411353),(1333,16175005897),(1334,15503917257),(1335,16376455337),(1336,131956831854760),(1337,1040450275608289433),(1338,8006463442074871660576),(1339,4353949574183454040134),(1340,1769685),(1341,1103497920874348738),(1342,131957301878956),(1343,1099010265910534312),(1344,7379566912182498173062),(1345,873792346357121158),(1346,1089992070465708237),(1347,909837088912023706),(1348,7564029863616033464461),(1349,106115422896298),(1350,12953297041),(1351,549472143847866394),(1352,38689795484596856615723040),(1353,117269494144196338226946082),(1354,1013431425616593053),(1355,1099008067021447362),(1356,123709018357920),(1357,4722884453457950392379),(1358,819754099772031030),(1359,12550750365),(1360,133605831155925),(1361,134155184021683),(1362,14765605011),(1363,115462546604170),(1364,927826195768303754),(1365,16107610291),(1366,819708462857895969),(1367,106115020095645),(1368,120960373448861),(1369,14765400237),(1370,103366643761299),(1371,16309428393),(1372,131957301805233),(1373,4501487493026295537711),(1374,85771571437601),(1375,1103514961828012178),(1376,8486511180284925698087),(1377,9039999088486419595350),(1378,15503794329),(1379,115462144278682),(1380,8302007724501284159645),(1381,752135225852944398),(1382,8302007727250935922848),(1383,644048834796052518),(1384,120960037912749),(1385,1013429227063099552),(1386,990905730495414367),(1387,9039422568905612976210),(1388,1049465171377447046),(1389,1035947225669755014),(1390,36876591452328371157786674),(1391,508963937799643153),(1392,79170139185167),(1393,113259361722383),(1394,113261375111214),(1395,14564311135),(1396,4722875446807444717585),(1397,864790096045736000),(1398,28412671625756449282711574),(1399,131957301805227),(1400,396364601467789343),(1401,106115020071065),(1402,123708817096858),(1403,106114483200145),(1404,1080966175620202523),(1405,134156727894231),(1406,927847080649941007),(1407,8929021365024385925136),(1408,1089970077414260850),(1409,129755325620317),(1410,73147133340642768407642226),(1411,58640023505268317957251218),(1412,98967590600734),(1413,819754099772031039),(1414,990907380434223279),(1415,12483739711),(1416,824256599484997767),(1417,111063292403859),(1418,8486466149785069477952),(1419,8929066404873380405418),(1420,65289410570967669760229511),(1421,134153036456074),(1422,1080977169931051089),(1423,1080943078694838302),(1424,1099011912761753775),(1425,102265051635847),(1426,927839939864977546),(1427,968374537145409671),(1428,846779544618786955),(1429,1974499),(1430,963870387493060671),(1431,16309387452),(1432,7600878270131204579382),(1433,8486321992267675230262),(1434,106115422920864),(1435,134156526256300),(1436,102816485359786),(1437,6899906535768945041562),(1438,7195099482442733838508),(1439,102816552321087),(1440,1013426478418247825),(1441,129755795439804),(1442,134156526600359),(1443,120959836332171),(1444,123709890822174),(1445,134155184021661),(1446,65289410570967669760229521),(1447,12953542832),(1448,599219200817055146306504613902),(1449,1008927823371632784),(1450,914332989407846546),(1451,15839223989),(1452,1085491220020134082),(1453,1900633),(1454,16175005865),(1455,7084401007449183813776),(1456,8892344074404938547394),(1457,4722897970853902270494),(1458,8928800657305221185566),(1459,134156257861819),(1460,16309149864),(1461,123708011577497),(1462,846779546229465235),(1463,783706608773414975),(1464,70428415467721786926940354),(1465,106114617516192),(1466,134704335896755),(1467,8929233021562488823895),(1468,118209782268039),(1469,1080981022584717456),(1470,134702456807590),(1471,118209782341767),(1472,12953444525),(1473,7121168354119737008158),(1474,869297544702107822),(1475,106115489980583),(1476,129757473153211),(1477,963875885588070463),(1478,14497161353),(1479,1099011915244781735),(1480,14094123101),(1481,927841582420713487),(1482,1013431426757615810),(1483,12953493680),(1484,1008925627905581208),(1485,106114214731921),(1486,120960373604556),(1487,1049431081818857606),(1488,292760367212609550),(1489,134155519754434),(1490,599232499111751435999570624679),(1491,95669055742099),(1492,8265069165717538734161),(1493,1099010262756090023),(1494,127555631227030),(1495,477901379198542841304377860230),(1496,118209782366361),(1497,8929151935873978343439),(1498,132505916629165),(1499,15839535292),(1500,124806650757288),(1501,842273747646120104),(1502,98967590600871),(1503,810742502202335366),(1504,106115422871725),(1505,8929151952371149840465),(1506,869298093920968871),(1507,106115489980585),(1508,8929070908473007734847),(1509,133605160050823),(1510,1013429227063173314),(1511,120959836577949),(1512,102816283967627),(1513,7121285486199533084817),(1514,1094478076094898346),(1515,133603213631623),(1516,842273747176317063),(1517,7121285484550198460446),(1518,106115422855322),(1519,102816485359770),(1520,995413729243398294),(1521,1099011914909319323),(1522,38385373343911958295701465946011197465),(1523,131954013282476),(1524,133605092581515),(1525,117657945497624),(1526,599232496750288936749274382366),(1527,810742502202212376),(1528,98967590600810),(1529,98967590625448),(1530,927840490828922958),(1531,8486430115490425069607),(1532,549472143847800858),(1533,100617462005907),(1534,481917598943272974),(1535,4243237584543737667631),(1536,12483256435),(1537,1990888),(1538,8929215042904819138769),(1539,3947882487940049616922),(1540,1085484072456175761),(1541,133056343490679),(1542,990911229328998604),(1543,132505916817612),(1544,963853886832238615),(1545,837769589873303595),(1546,1008905284121591904),(1547,963870386016215063),(1548,1008885483583037465),(1549,3947868970543292342289),(1550,810742502202146832),(1551,1035926881885814886),(1552,12953493664),(1553,648550785088839695),(1554,133605092442262),(1555,6530723898583639392287),(1556,133605092892873),(1557,995357646566055968),(1558,842273747176177799),(1559,355810761995763743),(1560,28412155049360144600317969),(1561,516143),(1562,1013430876934627522),(1563,133055269232695),(1564,4501275802401721540637),(1565,124806113878154),(1566,869298093786661009),(1567,3800452665383265624078),(1568,14832828605),(1569,963817602411536399),(1570,1013430876129214624),(1571,7896048723000072126550),(1572,8301967184955530518673),(1573,126456051982423),(1574,16376406169),(1575,1810527),(1576,576527830432333883),(1577,1099001469213524120),(1578,1013431426220572817),(1579,8302007717352176853137),(1580,8301908619468475670673),(1581,107214062059691),(1582,819738700904062999),(1583,70126220951343373172916375),(1584,117659489140822),(1585,64683139596477515096645646),(1586,7969754632302258978961),(1587,534854176681254366302696521864),(1588,792729753094307879),(1589,8302007727250063229073),(1590,8302012229201295851673),(1591,1008910232930549856),(1592,16309256380),(1593,133054732394574),(1594,38689795678270883321356335),(1595,594273483849931492667354185760),(1596,8302025743848804311234),(1597,1085497817425453250),(1598,941305654340493343),(1599,15638225065),(1600,134156593594537),(1601,130307698958552),(1602,3468253628474060939289),(1603,7158160957197448724614),(1604,7600923311622486089743),(1605,6936818040514165293194),(1606,34231393805931097844423022543087329304),(1607,73144735002658772139622430),(1608,1089998115900416169),(1609,770151273629868046),(1610,1094501715594895529),(1611,846779545893945483),(1612,569520125038458831886578155672),(1613,8117346603139205382289),(1614,53198971783200660266270860),(1615,6899906536868456644747),(1616,3570100274883991978216511746088991),(1617,134702188298408),(1618,873798942822842502),(1619,62870046285209169762017416),(1620,6235720156976914792593),(1621,16241352734),(1622,66800826302568819349110920),(1623,69822624243699284918288522),(1624,126456924520550),(1625,64684505060910222651138134),(1626,126458199982199),(1627,810742502202245148),(1628,4722659249833994739744),(1629,1008912432020955288),(1630,1080962878159519856),(1631,7084252339176946802719),(1632,797180567908302879),(1633,58035339130936131205513280),(1634,98967926169768),(1635,8929043885775195013239),(1636,133053121749022),(1637,126456051982451),(1638,6862891410292029530143),(1639,16241868923),(1640,133055269265494),(1641,7600707110802758688806),(1642,8929061871582777688126),(1643,12952928362),(1644,113262180917326),(1645,124807523311784),(1646,12483256350),(1647,702640713216827423),(1648,134156526297269),(1649,6936818043812834541736),(1650,23878572599384038466363409),(1651,102266796204086),(1652,1080966172666880043),(1653,1080963428250927248),(1654,126451824091242),(1655,8855364976073895190575),(1656,3579091721102299471894),(1657,594267439663627343129878183968),(1658,8264843959342521901073),(1659,594267439663627308493114171419),(1660,869297544030847121),(1661,8264573738418553749530),(1662,977381735594729625),(1663,864774697848676383),(1664,83569393803297),(1665,702645111263338527),(1666,85772108308513),(1668,26297051441430848226975769),(1669,4868308205477617558042116084121632),(1670,7121285484550198493352),(1671,7121253957702868148336),(1672,106114214764689),(1673,83572548182049),(1674,1089975026156232870),(1675,133603213631638),(1676,73147133381172415805235314),(1677,576527830432333871),(1678,1094498966345973928),(1679,133605428306088),(1680,599232500218713710257996415126),(1681,73450729913157972354932822),(1682,130306893521050),(1683,133055269953655),(1684,8966135556498292809880),(1685,131953878589552),(1686,29319661214942041525706777),(1687,7121285486198794797201),(1688,73148867037304135663345696),(1689,1080990362393010288),(1690,1090003066655006832),(1691,1089997567486255182),(1692,133056342974570),(1693,824257699399401622),(1694,4929103433855599120558291568287769),(1696,131956832059439),(1697,133606770786471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577926,get4 s2577926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c4d180070589 0x17ec2f288c5041e 0x173425188d78bfe 0x1464390818f0496) (w 0x18b22e6cbe51a7a 0xb124bdcccf112e 0x29fe4d18a7f0bca 0x183443d8841039d)) (q (w 0x23145a2820b06e6 0x42c2498a7f03c2 0x1d8253fc8d7021a 0x236c3ad4d0791b6) (w 0x333c69c8d070bce 0x82c1b983250c5a 0x2d145ba89170406 0x29fc17782f30532))) (q (q (w 0x17341258ccf12f6 0x14646198d3d17ca 0x31dc1468bae8b9b 0x92c5c2810d0216) (w 0x25ec65d888a92f7 0xccc28a83731a16 0x2cec0ac870492f7 0x2eec0e082350482)) (q (w 0x155c1768d2f14ff 0xdcc1ba86f90bfe 0x25ec2518be58666 0x2f4c63b497b8a2a) (w 0x82c5dd4c7785de 0x341e5a782ef05e6 0x464125897b0b41 0x173428c8721031e)))) (q (q (q (w 0xa6414689a292f7 0x14dc21485c50d22 0x1e9c66887a50a3e 0x342e3d488970f46) (w 0xdcc4d18baf14fd 0x28fa53fc33306ea 0x2ebe0ac850518b6 0x16f41f6898d0831)) (q (w 0x12545d787050b26 0x84c0e085ff097a 0x42c53f81df051a 0x166c28a80ef021a) (w 0xccc1b98375170a 0x263465d8d06931b 0xdcc07185d91a16 0x30cc2cd83330a2a))) (q (q (w 0x84c64c498d8496 0xccc28a83730bfe 0x2634251824b0b36 0x4640c785191a7a) (w 0x17364bd85cd0e42 0xd3e1ba8d11069d 0x34140d286810362 0x1c8645c8680834b)) (q (w 0x1bd40d28a3d0dd1 0x166c2e681190a32 0x46428a855d1456 0x19e45098d28834b) (w 0x300c42783cd0aea 0x25ee28c86e70a2a 0x1bc44bd8a9b0ded 0x1b8408c8c33034a))))) (q (q (q (q (w 0x34454141a58b9a 0xccc18f831d05de 0x25ee37382b917ae 0x158417481fb17b5) (w 0x17d43758c77092a 0x18b45f285e90946 0x2e14071853d0c06 0x2d3c619859b0de6)) (q (w 0xccc1ba81810dee 0x4640d2897b0a32 0x26362e6824b0a2a 0x263437885e716c5) (w 0x1734619897b0dee 0x4c64341a5834a 0x3c0f281130012 0x263657983430b9b))) (q (q (w 0x28ae0188495126d 0x257251ec241052d 0xb4c1b9498d931a 0xcc1014a7f99d6) (w 0x2a6e24f82f31507 0x2d8e4d18ba51189 0x26361bc828d1319 0x29ca5d2c2b10225)) (q (w 0x28843754baf8982 0x1fcc35b4a21975e 0xdcc13286a71866 0x2a3433e869f010e) (w 0x1fce1a3895d034a 0x348c33c84811a51 0x213c2ae83cd0aea 0x157628c85151806)))) (q (q (q (w 0x340c619859b1919 0x179c35a87f30d3e 0x18b42ae81a50d76 0x157435d86051866) (w 0xde22aec1a50d4e 0x213c1388d4319fa 0xe244668d1e97b7 0x15ac2b4854f0ba2)) (q (w 0x146460185db17b6 0x32da5f2c55d17b7 0xde44918341051a 0x6040c48cdf06ea) (w 0x25c20f885098b7 0x21462f487c30f3a 0xdcc30a81b71479 0xb7456288cd06ea))) (q (q (w 0x2ebc1258c910efa 0xb7628c859b10a2 0xb746198be519a9 0xb76619855d17ca) (w 0x214644b84c111ad 0x30cc12582dd19aa 0x1fcc62d8be50aba 0x1bac5ed8c8e85bb)) (q (w 0x33742ae8c33175e 0x286437047f385ba 0x15743f98be510a2 0xb7616e824b1866) (w 0x28fa2aec1250bfd 0x28f411a870502b2 0x7045a78519052e 0x17fa0acc33306ea)))))) (q (q (q (q (q (w 0xccc1ba818114ea 0xa3c35c842905ba 0x92c33e81590426 0xb745a781a50a2a) (w 0x28f458e89cc82b3 0x2d3c12585950b36 0xb7419983750302 0x2a2c5c28bf28fe7)) (q (w 0x2d0a428c8c71776 0x245400588c7917a 0x168451782f30406 0x1c1451f813909ae) (w 0x214414b8a3d046a 0x2d3c619824b0fe6 0xb7419983750302 0xdd42ae8d068fe7))) (q (q (w 0x84c0ef855d8666 0xb745a787f302b2 0xa345c28bee82b3 0xdd40ac81b7050e) (w 0xccc0d2824b169e 0x17a4375415985ba 0x1bcc3018a208fe7 0x1a7c4bd86f71866)) (q (w 0x6960ac82dd034a 0x69437885e716c9 0xb740ac897b0dee 0x17b43d241599866) (w 0xf7c65241a58f72 0x24443d242dd870e 0x1eec2f687a690a3 0x1b4c2f686ce91af)))) (q (q (q (w 0x2f41e5804c9223 0x2ecc34d404d816e 0x91e12388d492f7 0x1f22065c2d50195) (w 0xb6462e47c98496 0x27361468d0e91ab 0xc2a2a4c54903d1 0x984603430b84c2)) (q (w 0x143e2878c3e9433 0x2db2286c50d19e1 0xd7c4104a2181a6 0x152e1ca854a9043) (w 0x236a242c6270909 0x181c62848db8c0e 0x29d60d58c58945f 0x19c2468c35d11a1))) (q (q (w 0x64461846718322 0x2db667b8b1e96cb 0x2a1a155c5410555 0x144c5764a8791d6) (w 0x285619e8a1495db 0x236a038c01100e1 0x18c463a48db84c2 0x2f6e1b08d089767)) (q (w 0x1c25f2c36115d9 0x18c50b4071824a 0x11461cd8450980f 0x11a4237839d14a1) (w 0x8ec5f94a51954e 0x30fe0898d0c9863 0xd0462ccceb06e5 0x317616e84e098b7))))) (q (q (q (q (w 0x8b263ac26f17f9 0x13545f04c77846a 0x273e0a589ce990f 0x1aca4d7c9af0de1) (w 0x1eba646c79f143e 0xe242e84c8f8c06 0x32ee13788949933 0x884674826f0d2d)) (q (w 0x337e0c5867e99ab 0x1b5a4b3c9670d3d 0x2c02678c6f50306 0x14ba67bc32f065a) (w 0x60c4b24c05980a 0x340e19f837099fb 0x337e4b3818319bd 0x292e29684c51495))) (q (q (w 0x143a685c83d11d5 0x13bc2974d0d8846 0x1bd44f386d69a1f 0x33d43764d1f8d72) (w 0x1bc255ecabd0d26 0x1d6c35a86d313ce 0x347c3af49e78f46 0x167c3aa4cf58f4e)) (q (w 0x33c667886b89a3f 0x1a52691c1830da1 0x272a697c7bb04de 0x26413148e191c2) (w 0x28261d08a089a73 0x34f6462820b16c5 0x33ce0c081bd19e5 0x136a416c1e11059)))) (q (q (q (w 0x9bc3e74d3f88c2 0x1aec0c186d88f9f 0x351e04b8bfc9a8b 0x18526a4c0ef17c9) (w 0x1fd43794d4b934e 0x27f64fe89a28feb 0x259c35e81970d01 0x18143d9419799be)) (q (w 0x1c8437649678eb2 0x337e302875e8e43 0x35363ac86070f5d 0x1d7c13081b519e5) (w 0x1bc44b286d299e7 0x30f61a28c3c9a9f 0x14bc1bb85bd0c29 0x9726a8c503068e))) (q (q (w 0xa341b84d53856e 0x5406889b89aab 0x95418e49b98222 0x42c42d4d5785da) (w 0x33fc68086e290b7 0x2ec03681c299ff 0x32241294d59817e 0x5245434c89849a)) (q (w 0x357630684e09ab7 0x357e190833b193d 0x10625e8c22917a1 0x138424b88cd086a) (w 0x10d604d83df09c6 0x358615b814d115d 0x89c64f4d63801a 0x50c6614c9f9abe))))))) (q (q (q (q (q (q (w 0x330e37181890d8e 0xe7a21ac0110869 0xc8a6afc3a71066 0x25fc6394c939926) (w 0xc7c15b81d09acb 0x4244584d678642 0x35a60a686729163 0x181c3b84d6b829e)) (q (w 0x3840d5812c9adb 0x32fe65f86e29adf 0x1dd26b6cd6d0e9d 0x333a6b8c7710c06) (w 0x19da6b9c6791362 0x35de3358d758c06 0x32fc0d081950d79 0x35e60ca865a997f))) (q (q (w 0x1bc26bdc4f909bd 0x35e26bec76f032a 0x330e65f8cc30286 0x2ea6bccd79104d) (w 0x3450b4d7f8086 0x26446b34d8180d2 0x359c6c083209323 0x24c44474d6791d6)) (q (w 0x2a8e1678aa29b03 0xf161e083c50265 0x360e35b86030d75 0x36163de86030f71) (w 0x1dbc3a78bff0ee9 0x3642eb4d878ee2 0x51c6614d8981ae 0xf542034cc3997e)))) (q (q (q (w 0x36360858c249b17 0x363e00184b914cd 0x363e6c7859b1075 0x31c400184f10b01) (w 0x1606001800b09e2 0x13c42c0815715a9 0x1606001800b1646 0x24526c8c4310a55)) (q (w 0xbd449e84d90962 0xc33c800b0bae 0x160441d49159b1e 0xc425884188b03) (w 0x245449e84d90052 0x19e400582b9129e 0x363c2c0883b0006 0xc6278c348b03))) (q (q (w 0x20ac00149159076 0x28443ef8914927b 0x2c41d8581122b 0x26ac5a145818006) (w 0xbca61ac003073e 0x43425c849f0066 0x1382019c0030b02 0x12c427780030cae)) (q (w 0x20ec001800b127e 0xcc0058679122a 0x20ec2cd80031076 0xe7c4178af48b03) (w 0x127424f8457075a 0x2c2c0810d0972 0x12c2019c0330006 0xc49e852f1542))))) (q (q (q (q (w 0x195e0da8d508b03 0x245637885130f2d 0x24fe37a85130f35 0x132c48781250b01) (w 0x20dc35e45818006 0x1f2428886810dc2 0x6ec0dc803503d2 0x243e001861d035e)) (q (w 0x295448785811279 0x243e019811110fa 0x80c10785810bfd 0xcc4d88111121e) (w 0x19e42cf887110fa 0x106456d852a8b03 0x138422e805f0962 0xf7c43e800310f6))) (q (q (w 0x26c417781d309de 0x19e443e80330006 0xe7a2c0c83b0b02 0x13c441e886190c2) (w 0x241426d84ed09d6 0x26c4019800305ba 0x1c1a16ec461129e 0x17fa43ec65b0a26)) (q (w 0xc38c840d1212 0x13ac430490f88c2 0x243c03384db09da 0x26c416e887d0022) (w 0xb7623080330006 0x267a2c0c5810cf2 0x11942eb48618bba 0xd3459b42bb8576)))) (q (q (q (w 0x2054288865a921f 0x1e8c28886f0927b 0x1e9c28886f495eb 0x363e27784de9aa3) (w 0xcc49e80d101aa 0x35c6c74d938006 0x364c00182ef1262 0x289a49ec033127a)) (q (w 0x313c43d8d9391c6 0x34001883b1422 0x340a78a169b2b 0x365e2cf888e942f) (w 0x24f649e85811b29 0x365653c84b11341 0x24f4019887d0972 0x366600184ef1082))) (q (q (w 0x2a9420783d911f1 0x13bc6cc810b08c6 0x103e001893d0066 0x136c22b849318f1) (w 0x136a47cc0031082 0x21046ca47018e02 0x365a6cac0030972 0xf7c47c84e1029e)) (q (w 0xc277800d0066 0x53c16282ec91f3 0x26f41ee85e509c2 0x17fc1e48a29133e) (w 0x340088ae71342 0x103c47c800309de 0x136a207c581127a 0x124c484858187ba)))))) (q (q (q (q (q (w 0x1e7247cc0110006 0x144c3cc493d8a26 0x24f437b4ae78de6 0x365e22b8998927b) (w 0x36661c483850931 0x366e1ce83ed1491 0x11326cec2211741 0x165c2074d9f917a)) (q (w 0x104a6d1c83b1b43 0x53c27044138216 0x24244478da587ba 0x44001852b11f2) (w 0x1664019841310fa 0x36842078b2b05ba 0x29ac1cf42dd9b46 0x13b4275890911f3))) (q (q (w 0x44001840f05ba 0x36846d1841310fa 0x224417842dd8066 0xa8c4848d969b4f) (w 0xcc209887d0022 0x10f42218da31b42 0xb76001840f05ba 0x365e41d840f8b36)) (q (w 0x23725e6c3871799 0x369443e8da188c6 0x4400a887c9b47 0x1d5428986e09b53) (w 0x16062c08b9c9b57 0x13b42758a6d073d 0xc25c89a11b32 0x32e2536cd9705ba)))) (q (q (q (w 0x165416e4d9784d6 0x1a3c28986809b5b 0x36c622b8b9c9b5f 0x36ce2d685630bfd) (w 0x36bc137841b0c3a 0x21f42c084571682 0x36a4536852910b6 0x21e46d6893f0066)) (q (w 0xb7441d80030b3a 0x187625c852c85bb 0xb7641d800305ba 0x13ac43cc8bd073d) (w 0xc6d482dd09da 0x1a42019ca6d0066 0x35441378b1f0a22 0xce207803285bb))) (q (q (w 0xcc36f85130e81 0x13ae0058da8881f 0x20ec289c9a10005 0x27fe4ff895490fb) (w 0x29b66d78ae318e9 0x2b942ce85cb1229 0x189c31582a514da 0x2b9c207893d0c46)) (q (w 0xa8c49f8b4108aa 0xc41d89ff08ae 0x290a207c87d09d6 0x368c2708705082a) (w 0x14b441d83e91356 0x13ac5a088790006 0xfc09944158006 0x32c0df8009020e))))) (q (q (q (q (w 0x1384382833d0676 0x26ac6d18c35133e 0x14b45a0839907d2 0x20ec275887d0972) (w 0x17da2e5c2a90006 0x172c1cf83c915ae 0x36ac25c8415122a 0x1154573893d081e)) (q (w 0x21f441d89ff08ae 0x1d0a207c00309d6 0x105601986df0a22 0x144c50888410fbd) (w 0xc2958003081e 0x144e6ca840e89d7 0x1a022e5c3df142d 0x136a288c6910a22))) (q (q (w 0x188e20784eb0816 0x188c22f88e30bf5 0x210427586850962 0x103e0018513081e) (w 0x14e2275c0871611 0x1c044ff451391aa 0xc23084b91342 0x235424545399082)) (q (w 0x18ac12880870dd6 0x7bc22a84150c4e 0x1062245c41510e2 0xb7424583a1159e) (w 0xbf401a81bd0a22 0x7bc41d80030c56 0xb945f5841510e2 0x21c40f786270c56)))) (q (q (q (w 0x2bd401984150a26 0x136c2cb859b0b3e 0x14ac2518bcd099a 0x14e4420883b15aa) (w 0x17ea019c003081e 0x12c434280358bba 0xc29c883b0066 0xe627840f1082)) (q (w 0x2fca019c4b91b31 0x134c20c42dd8512 0xe7422e8b9c881f 0x122e11f8080882b) (w 0x222226bc4d70831 0x1262288c7c51b32 0x12ec296440f881e 0x11ee23d899e8a73))) (q (q (w 0xe7a311c3bf0931 0x20c420a46278f1a 0xe2400a83ba8c57 0x10c451447018716) (w 0x21c606780ea9077 0x127a316c0030c59 0x19fa016c02d0052 0x1bb243cc191030e)) (q (w 0x21f668986b31832 0x22263d781950ee1 0x60c37148d58de6 0x1a7248ac6c70d52) (w 0xc4e3493d831a 0x146e001851a927f 0x31424e3c18d0ec9 0x111429849ff8006)))))))) (q (q (q (q (q (q (q (w 0x1ee42f7874894db 0x17dc2a885d0959f 0x17460da81ec8aa3 0x2b563dd85ef0e95) (w 0x24f256bc12306f1 0x6e4298493d830e 0x90c3084ae5888a 0x2b9e1d687f08487)) (q (w 0x1dac36881870dd9 0x34c2eb4af5997e 0x5e258fc49d0776 0x40c09741798006) (w 0x3bc0bc4beb81c2 0x296e0868a5a9833 0x30d631786330ee5 0x1dca536c1bd14d9))) (q (q (w 0x29bc33c47eb8fd6 0x1a7c0cc86bc989f 0x93a0ccc915127a 0x2a4248acae30f92) (w 0x7bc343493d86a6 0x8940894a918d2a 0xc4b74c51856a 0xc84628831e92df)) (q (w 0x31d609c896298a3 0x241a0bdc00302f5 0x1472483c201021a 0x4e40bd451d8006) (w 0x344e11481d0997f 0x35463dd81ef0e95 0x2002410c0031041 0x3d457648018006)))) (q (q (q (w 0x1af40ce86809b2b 0x127c0778aec9b47 0x2ab655687449b53 0x36563798d950d6d) (w 0x44a16ec28f05b9 0x2ee468e4dab84f6 0x288c0328bd49a3b 0x21e643c8da29b5b)) (q (w 0xbd4593810b03a1 0x5f6001817c9b47 0x147a243c003090d 0xc0bf451f8006) (w 0x1fb600187ec82ff 0x123a246c0030919 0xc244448f8006 0x100e00184028913))) (q (q (w 0x1002202c0030809 0xc3ec44018006 0x260e00189828fb3 0x259245cc0031171) (w 0xc4ef49658006 0xc4e001831293bf 0x2962027c003009d 0xc5074a598006)) (q (w 0x21d60018874941f 0x28ba642c0031909 0xc5b24a2f8006 0x25c6001897096cb) (w 0x5624acc00312b1 0xc67a41598006 0x279e00189e699eb 0x346a67ec00319f9))))) (q (q (q (q (w 0xc3904d1b8006 0xe0018d4e8e43 0x353e31785190f85 0xe7a6d7ca1f0ded) (w 0x36d63c8858b14f2 0x12e44d08a6b1061 0x183a6dbc7910f52 0x5ea6dcc5e31b6a)) (q (w 0x18342fc4dbb827a 0x1afc221829a9b7b 0x25ec6d74dbf9532 0x8f435d8b010522) (w 0x237c30a84cd0f52 0x16e42d9852b1342 0x166439b85970c3e 0x13bc3c88dbf0302))) (q (q (w 0x2d8463d85be8b73 0x130c6dc4c7b8546 0x282c3ef4daf8736 0x16e46d78b6118f6) (w 0x32622dcc79109de 0x162c1cf8a0b8716 0x1b7a64cc9330bb6 0x3262289cc170a26)) (q (w 0x11542444c178992 0x1236289848c9b5f 0x2d826dcc51302f9 0x326260bcc171082) (w 0x14aa409c5db1026 0x17da6dfcc170986 0x130c2ee8dbf0b6a 0x10022dac5b9182e)))) (q (q (q (w 0x3bc0be440187aa 0x36fe30f817c982f 0x1e8c37889190e8d 0x16d627785b49233) (w 0x100a6e0c84116b1 0x371626d8dc387aa 0x1b4c37886db0eb5 0x31042954dc78d6a)) (q (w 0x372e043817c9b93 0x93a621cc430d21 0x2242874dcd8c3e 0x1f0c3ce87bd1786) (w 0x2f0e37b869b0f52 0x373e13d8275187d 0x37465a7836f0639 0x13246e9c59d0ae9))) (q (q (w 0x2d3c13d85fb0bf2 0x95c6e84dd58a32 0x2d3c6e78dd5059e 0xb642cd8c0a9b9f) (w 0x375607a87d89ba3 0x331a6ebc1e71129 0xdd42fd892305a6 0x130416c8c0b0df2)) (q (w 0x1f6c3d94cc7986e 0x33241cf80971226 0x127c24c80ef08e2 0x17ec2ff85690aaa) (w 0x13046e8879d0f22 0x302c2ce8737186e 0x1f6e663877505b2 0x30da663ca750db1)))))) (q (q (q (q (q (w 0x15546d44dd9901a 0x1f6c0c08cc91bb2 0x302c314859d0e6e 0x13046e8879d05b2) (w 0x28242024555986e 0x282613988108fb7 0x36a625584ad0cbd 0x5f26ecc61b0a3d)) (q (w 0x302a6edc0890316 0x13a6eec2d90b2a 0x378604b8ddf8b3a 0x6042ce8aed0e6d) (w 0x37443ce8c0b0c52 0x33242aa86bb01ea 0xe943d94de385b2 0x18a46f1830f1bc2))) (q (q (w 0x1aec6e8879d1816 0xe9616c8cc90aaa 0x12e43d9818f12fd 0x30dc30d83a50946) (w 0x155435d8dd10f3a 0xb646648ddd0f86 0x99402c804c874b 0x25fe278852c8aab)) (q (w 0x28b2664c4ef1341 0x270a221c443087a 0x1e4421b82a308ae 0x165444b84b914d6) (w 0x270e41889a0886f 0x1ef42f684371b6d 0x85463344378b2a 0x20342ba847103c2)))) (q (q (q (w 0x34481849d189a 0xb40df80a30212 0x216c33549038972 0xe943a6809b18cf) (w 0x37226dbc4b9005a 0x15d410983730822 0x10c466444118bfe 0x104625c89030822)) (q (w 0x36dc20880a118cd 0xb421b83a50e9a 0x20fa016c59b0972 0x1e44258899f08e2) (w 0x1e4441844118972 0x10c41d3840e8863 0xb420884b91342 0x103e09c8178805b))) (q (q (w 0xb420884f11341 0x14c423d84b0805b 0x1e4425c802d0a5a 0x10461378dde805b) (w 0x33dc68a8acb0e6d 0x1d3431483730b3a 0x2140be447b874a 0x240e49e8dde907f)) (q (w 0x2b7a016c02d1a4d 0x133456fc5ff0ac6 0x1f0c34d8bdb0d76 0x1bdc016879d086e) (w 0x6e45ed86ba98cf 0xb43ce818118ce 0x14ca6dbc7a90dee 0x11fc5a0839f09fe))))) (q (q (q (q (w 0x313457680ef0262 0x2f6c35d8ac5099a 0xb43ce86290f22 0x11fe6db87a90dee) (w 0x6340c38cc70d75 0x11fe37b879108fe 0x11fc34d819118cd 0x1b6223fc6f70f52)) (q (w 0x61c296853389e2 0x12e41874c678302 0x154127430f88fe 0x127c31e83a1080e) (w 0x1f6407780f301e2 0x20c202ac0970c52 0x1e4402a86bb158a 0xb43ce871b0f1e))) (q (q (w 0x192c21b87c304da 0x319c2a183a50902 0x3ce37b847f0972 0x2dec2ac8da70265) (w 0x6e4406849f0096 0x15435d8ac50212 0xb43ce871b0f1e 0x192c21b87c304da)) (q (w 0x1be453385430902 0x12e463383a50e9a 0x3cc4d0830f0dee 0x2b7c34d405588fe) (w 0x12e418780550366 0x1e7421b87c308fe 0x2df42fd4055805a 0x18a402a8dde81e7)))) (q (q (q (w 0x1044675847a80ab 0x7843e18629015a 0x9940f38c2e861f 0x6f41ba837910e6) (w 0x1cdc04b830f0d36 0xe943a687750b3a 0xb43ce843700aa 0x8f4580430f8dee)) (q (w 0x6f44bb837506f2 0x11fe6cd861488f7 0x12e43ef83750a4a 0x104457485630bfe) (w 0xc3c23d869b0f22 0x10dc3e1802d0f3a 0x1543ba861b0c52 0x192c1998d148c97))) (q (q (w 0x1a6c2088c2f03ce 0x167439b830f08f6 0x1d3431480550eea 0x1bdc21b87c3074a) (w 0x1a6a02ac02d0f3a 0x2dc423887d71682 0x17ec2ff8dc90ac6 0x10dc3e1861b0f22)) (q (w 0x1e7402a88970972 0x36944a5430f805a 0xbb441782a1067a 0x15d44de839f105a) (w 0x18345b883c908e2 0x13c2fd85ff1b92 0x1d343148791061e 0x12e40168437074a))))))) (q (q (q (q (q (q (w 0x2d0a150c055112e 0x22f41cf830f87e6 0x2dc42388cc90f22 0xb43c885fb0bfe) (w 0xa8402a88970972 0x1be449b8560805b 0x1f6c0be40558ad6 0xabc12e42a18c52)) (q (w 0x564136877484bb 0x1ecc1d2874d0c36 0x35741b942af805a 0x2ec6ac805d00b2) (w 0x15d446483d10212 0xe943a685ff0bf6 0x8a413143d1805a 0x1d341e881f5105a))) (q (q (w 0x64c0be43d1874a 0x10440438dde8823 0xb43d986290d36 0x37843ce4411912e) (w 0x349a21bc8970c52 0x263436c447b8902 0x6040ca81890eea 0xe943a6802d0f66)) (q (w 0x10da325c62902fa 0x1bdc208864b08f6 0xb45bb84810906 0x7406280fe8823) (w 0x10de0be825102f6 0x11cc2fe8c650ae9 0x1e741d3839f08e2 0x10dc04380970d36)))) (q (q (q (w 0x17cc1c9854307c6 0x127c33386690c86 0x46408484af093a 0x18a43c787b70f22) (w 0x65420887a90946 0x1d3430d81590eea 0xb43d986f7074a 0x43439944378b46)) (q (w 0x17ce4df82f288f7 0x1d322fec1c3016d 0xe9c2cd83a50be6 0x1bdc04b879d093e) (w 0x21c21a869a8c97 0x4e43d480970f3a 0x65431480ef02f2 0x1d3430d81590eea))) (q (q (w 0x19ac01687b3074a 0x11ec2d1864b0216 0x1ea437b80970f3a 0xdb2325c3a50e9a) (w 0x192c0be811b8236 0x128c31484370d76 0x5643ba81950822 0x1bdc1d2874d0c36)) (q (w 0xe4a21bc02d0f66 0x15bc33484711142 0x203425785fb093a 0x192e25181190212) (w 0x17fc2fd856f14f5 0x12743c883e30e67 0x228604b84048faf 0x18fc2f282311601))))) (q (q (q (q (w 0xdb418083030bf6 0x18a430d871b0f6e 0x1dd40ca87d70cbe 0x1ecc37b861b02b2) (w 0x192c35d84a316ba 0x10443d484370f86 0x1e3c1d2874d005a 0x1e72325c7910f6e)) (q (w 0x6543ec80970b2e 0x1bdc30d81590eea 0xe943a6802d0f66 0x10dc3e1864b01de) (w 0x192e2cc804e886f 0x1f623ebc629086e 0x6540be493781de 0x1ecc0ca861b0236))) (q (q (w 0x46e37b8629005a 0xe9c2ba89b7073d 0x10143ce849d093e 0x5ec06280ff003e) (w 0xe4c1f1842502fa 0x199c33486630c86 0x46c35d84af0212 0x1e3c3db8791032a)) (q (w 0xb43d983a50e9a 0x10443d486f70946 0x10dc02787d70f86 0x2e04580401f8c52) (w 0x13c17782cf01ff 0xb43d9861b02b2 0x46e1d2874d0c52 0x377a1c9c59d112d)))) (q (q (q (w 0xb43d9861b02b2 0xe943a687750c52 0xdcc3f68afe884b 0x1dd40ac804f05a6) (w 0x18a41d2874d0c36 0x130435d802d0f66 0x3fc2518425112e 0x225c25e85750bf2)) (q (w 0x186c0ac804f084a 0x168c314802d0f66 0x3fe1d2874d0eea 0x2e045a7882d1601) (w 0x1d3430d8159009e 0x18a401687b3074a 0x564027810b160a 0x18a401687b30c36))) (q (q (w 0x46a21bc3a50e9a 0x56402782f303ea 0x18a401687b30c36 0x17ec21b83a50e9a) (w 0x3cc1698b868237 0x186c0ac804f0236 0x17ec314802d0f66 0xe4c1d2874d0eea)) (q (w 0x1ecc30d8159009e 0x1d343ba8629005a 0x34e40e0411b874a 0xcc40868223062a) (w 0x225c17982ed024a 0x9ec1bc882d178e 0x46c07f842503ea 0x1dd40ac804f0f22)))))) (q (q (q (q (q (w 0x1ecc1d2874d0c36 0x1f0a07fc629005a 0x56402780ff0b32 0x1d34314861b0eea) (w 0x3fe01687b3074a 0x46e37b8629182d 0x20fa1c9c10b0cd5 0x22400f44258c52)) (q (w 0x7e37b80ff04e6 0x1f0c21bc41f0fa9 0x1bdc2cf879d0b32 0x12be01687b301fe) (w 0x8a40a781f304c5 0x1a6c45e83d083e7 0x7cc416801f0aea 0x128c25684ab0bfe))) (q (q (w 0x10942cf879d095e 0x1bdc35d8cff0cd6 0x3bc084810d0216 0x3fc1b1802d0f66) (w 0xe943a6859d112e 0x2d1200fc5990f86 0x166416283d1859e 0x167400f82ef05e6)) (q (w 0x109600683a50e9a 0x1094255c14f193d 0x1d3400f82f303ea 0x24c438b4425874a) (w 0x225c0fe8425039e 0x7c17987910b3a 0xe4a00fc3a50e9a 0x128c6d94393821a)))) (q (q (q (w 0x99430d841f086e 0x1ecc07f86f7003e 0x10962cf879d005a 0xa1434d80890235) (w 0x167c3ce84250f86 0x3fc37b8195003e 0x5ca08dc02d0f66 0xdac44080730a0a)) (q (w 0x3fc314861b0f22 0x17ec2608a65038e 0xb2c166866b0ade 0x2eec12e8bad059e) (w 0x1e4414282791602 0x1bdc0ca826506c6 0xbbc01687b301fe 0x7c17981fd03ea))) (q (q (w 0x1d3408d8663112e 0xf44179425d874a 0x1d3408d82ef0cc6 0xb1212ec25d074a) (w 0x974177800d0956 0x1d3408d82f303ea 0x2e342824279874a 0x5c40e384c10266)) (q (w 0x35c066888102d2 0xdac13c81cf1aa6 0x2c0413b823d047e 0x7d40fe889704ba) (w 0x46c179866305de 0x7c13286f7032a 0x1ecc314861b0f22 0x1d3407f8363005a))))) (q (q (q (q (w 0x23242ba401f874a 0x71e139869a8237 0x44212ec1950ded 0x1eca13cc005001a) (w 0xa1607f802d04ba 0x2bb41e8c59b0f39 0x18a400f873701de 0x109644b82850dee)) (q (w 0x1e741c981390869 0x109400f8737012e 0x5e437b83a50e9a 0x1bdc14280ef0c52) (w 0xa14077862902fa 0x372c34d43938dee 0x3bc14286f70726 0xa1600f87370c52))) (q (q (w 0x18d432a80f10609 0x1e3c3db86390c8a 0x1c4a078c3a50e36 0xe943a686290466) (w 0xc16142801f0e6e 0xe4e0168dd90f65 0x2c0435d80790fe1 0x1e607f82c70602)) (q (w 0xa141d282f30e99 0x1b6403a8bd8858f 0x18fc09f84e70ec2 0xac05d80791526) (w 0x2a0c10180250032 0x1c6c3c787b7058e 0xb43d983a50e9a 0x7c39b826704d2)))) (q (q (q (w 0x9942ca889701fe 0x299424f40798ae2 0xac05d8077027f 0x1e445418203004a) (w 0xb1c44b8285003e 0x1e41b481550db2 0x3fc314861b0ae2 0x3482015c2650b2a)) (q (w 0x163c1228a650642 0x7c3c88c311a76 0xe943a68bad112e 0x162c5324079850a) (w 0xac2df807916ba 0x9943c88595112e 0x106c30d851b0272 0xe4c3ce841d0842))) (q (q (w 0x18a40bd802d0f66 0x1e7400f8737012e 0x139c5fe832a8057 0xb2401687b30c7e) (w 0x3fc30d836d06d6 0x1c6c314801f0e6e 0x145a03cc7b70f1e 0xc0c58086bb14d2)) (q (w 0x55607f8791040e 0x55403c8233049d 0x18a430d836d06d6 0x7c39b809701fe) (w 0x1e62c6858b0f82 0x31400e80530c79 0x2bb40bd8251049e 0x107403c401d812e))))))))) (q (q (q (q (q (q (q (q (w 0xb43d983930f3a 0x24ac1b540538056 0x139407f86290c36 0x186c28d802b00a6) (w 0x1bdc2cb802d0f66 0x2d741428a9a8057 0x1ea400f83a50e9a 0x165401584a30822)) (q (w 0x1ea425182a08057 0x7c39b80970822 0xebc3d440538dee 0x107c1e840798822) (w 0x1f0c01687b30726 0x107c02940c58056 0xac3e1802d0f66 0x1e43ce4053818a))) (q (q (w 0xa1406284a300a6 0x127c1d385f280a7 0xe943a684a300f3 0x14c44b802b050a) (w 0xe9403c874c818b 0x14c44b802b050a 0xdc06f811c82ab 0x19046ec84270cbe)) (q (w 0x14431f81d701e2 0xc0c17981e7060a 0x1edc1b6836b0602 0x18a430d871b0f1e) (w 0xa1407f83a50e9a 0x1fb4046809107c6 0x1f0c15780c50d76 0x1ecc00f87370056)))) (q (q (q (w 0x1e440aa8a65005a 0xde37b8053112e 0xabc37b8dd705e5 0x1cdc142802b0f86) (w 0xdc1d2874d003e 0x7c2608078803f 0xac14283a50e9a 0xbca00fc053112e)) (q (w 0x127c2ff83c3137a 0x225a028c4c1006f 0xa140158053006e 0x147a01bc3a50e9a) (w 0x1e7420f80370946 0x186c01587c3003e 0x3fc12e802d0f66 0x2e200fc02d0f66))) (q (q (w 0x7c316402b9812 0x47c073802a805b 0x57c4728b008057 0x2c0201bc343067e) (w 0x2dc57b8053851a 0x4da03cc11f01ca 0x1e405c81730f9a 0x1fdc580408d8f22)) (q (w 0x1d43c8828d0123 0x2341b886d900ee 0x19ac0148023006e 0x1aec3ba80d10292) (w 0x24201bc6d90d36 0x1dc1bc828d016a 0x23636c879100ea 0xcfc580828d1939))))) (q (q (q (q (w 0x23403c81690686 0x39443740798db2 0xde4058828d1602 0x1b6401b807915ee) (w 0x64c0c486bb0d36 0x1dd40c086f7031e 0xd1c1b8403784ba 0x27b40728b01051a)) (q (w 0x5a40218d1880f3 0x1e64f68079025a 0x58c046cd551601 0x340c580409181ca) (w 0x2440968043016a 0x1a6c36c89ed00f2 0x60437b81930312 0x1e601b825d0eea))) (q (q (w 0x4b40218af31601 0x56c072808c8123 0x2c02046caf70122 0x23436c40919952) (w 0x6040c981890d36 0x1e401b825d0eea 0x63c37b40378dee 0xde201bc0370d76)) (q (w 0x29b454a405380a6 0x1e444f987df0a5a 0x1e601b87b30302 0x1e434d818b0ded) (w 0x351437b40798d76 0x20c4297407980f2 0x2d6266886c811b 0x1e601b87b300f2)))) (q (q (q (w 0x8f403c83411601 0x1e60c0837906ea 0xdc3d9819d0a65 0x31634d80790eea) (w 0x331a06fc09b194d 0x1e43ba86f7030e 0xdc3d980c50f22 0x5ac09580c0818b)) (q (w 0x1e4447440f180ee 0xde06280370f66 0xdc34d81910ded 0x1bda01bc0790eea) (w 0x1dd401b86bb031a 0xd4c4ac403780f2 0xb3409480ea80f3 0x16c0b8816f08f2))) (q (q (w 0x51c0068321063e 0x3ae6c584da818b 0x147a07fc097080d 0x28a208ec41f0c62) (w 0x168c1ce839b0f22 0x11b4607412988ea 0xe7423a81290f86 0x4ae61987ce8253)) (q (w 0x16643b78d0d0ee5 0xadc0b041558b3a 0x5862ce8b1482bf 0x2942119c59f1105) (w 0x2aa212ec2b70636 0x9741764267829a 0x7d452a82290466 0x9843a787ef1106)))))) (q (q (q (q (q (w 0x84c5ad888484d3 0x7d4314802904c6 0x1fbc119876702c2 0x5520b0c0ef1106) (w 0x9f40aac68b0112 0x209c0a78c0704c6 0x2954371815f02c2 0x9843a7876903ea)) (q (w 0x1fbc13482330ece 0x220c0fa82f31106 0x108c20241618fde 0x1ac0b380828467) (w 0xf540a784e11322 0x1a2c04484230806 0x1b8c3b2825b04fa 0x1dcc2cf876703be))) (q (q (w 0x9843a782290b32 0x2382041c8830fde 0x1dbc29b86290c4a 0x20c13180630b3a) (w 0x354c41387710452 0x29543ba82ed0532 0xbcc08682610e9e 0x1fbc0b0888303ea)) (q (w 0x20c25587ee8107 0x253a0b0c2610e9e 0x29540ff87270cf2 0x354c086882682cf) (w 0x1fba134c2610e9e 0x2274413428585e6 0x1d3c0b0828503fa 0xa163f7888304c2)))) (q (q (q (w 0x974131827702a9 0xa43b486e31776 0xffc133882703fa 0x9843a788830fde) (w 0x99c41381fd05da 0x584142816704d2 0x220c130874f07fe 0x30cc41a80830fde)) (q (w 0x7f415b81ce8107 0x1520aac2f305de 0x149c26b416183f6 0x9a6509884e839f) (w 0x136a142c251009d 0x187c4b842a18802 0x2bac3198c14855f 0x1ec4318876a858f))) (q (q (w 0x12c452f42c9986a 0x29e42cb82c91b32 0xc062cb82c8859b 0x1d92166c2cd0972) (w 0xb1a182c7810c66 0x15c45ab86110676 0x1eb4319876e8657 0x1ebc319877086d3)) (q (w 0x14dc31987b286e3 0xda430c857d1b0e 0xe4e41283710442 0xe963a286330e75) (w 0x12c21e8c33b0641 0xb24277852b1082 0x1dd2200ca790b2e 0xb22208c7b30c66))))) (q (q (q (q (w 0x55c0df441d8992 0x165c3ef82c88843 0x1096200838707b2 0x2924297842118e1) (w 0x130c27088410962 0xb3416484cd09de 0xb362cb84250802 0x189c3188765073d)) (q (w 0x1bd431886e28803 0x1ae431886a88843 0x109e09c8832884b 0x10d63b486310f4d) (w 0x109421a84271299 0x130c2cb84010842 0x6040dc84b90992 0xb3430f852b0a5e))) (q (q (w 0x10e416444278602 0xc02166c2cd0876 0xb36166842709de 0xb343b386330f29) (w 0x1eac319876c8603 0xe4e1838392884f 0x285a21bc61b0919 0x1236116843b80d2)) (q (w 0x12b62ed860914a5 0x17e221dc43b1635 0xbca256c2cd095a 0x207c0cc81391832) (w 0x82c24683210b4e 0xb242cc861f03be 0x2b8c65f44af942a 0x8d4190881f0332)))) (q (q (q (w 0x183425782c70516 0x17e42ed8a53142a 0x166402782cd16ae 0xa2e256861f0592) (w 0xa2c4128c030725 0xf3425e84ad0b7e 0x16541cc839b099e 0x187c1648599009e)) (q (w 0x183c2d785f88517 0xe4e18282c9119a 0xe4c2ed8bff0821 0xdc42ca8369104a) (w 0x187c1648599009e 0x6445943938516 0x209c1038019849e 0x8f40a682c715fa))) (q (q (w 0x23346d28615115e 0x109c18282cd0ec6 0x187c2cc804f06e2 0x12b613282c90b16) (w 0xa440ec8ae30031 0x22bc637814d040e 0x1dfc4668da50c2a 0xa9c14e84ad0c66)) (q (w 0xdc42138305059a 0x166402782650b16 0xe942e2861f0592 0x166430d861913fa) (w 0xdc42ca83690a6e 0x14dc2df88ab0592 0x17d41cf84110b16 0x17642f285e30bb6))))))) (q (q (q (q (q (q (w 0xda4182861b0c32 0xa2c16483710b2a 0x16dc2fc40198726 0xcac2df42a78592) (w 0x11d4606432b8592 0xcac2c5839f08eb 0xa2c1c98019054e 0x661648305059a)) (q (w 0x17d41e688470c1d 0x24b416483050b7e 0x22a2145c0190b06 0xe92195c61b0c32) (w 0x14dc412832b1a7a 0x22aa195c3690822 0xe921c9c61b0c32 0x13c1c989fd0fca))) (q (q (w 0x1764132861f0b32 0xa9c2ed84110a6e 0xdc42ca83690516 0x143c27443938592) (w 0xf8c1f3809514ca 0x31c14e82ab1166 0x18642e185c50702 0xc042d183050c36)) (q (w 0xda42088537084e 0x187c027821d0396 0x2c5c1638207074a 0x176c19583930432) (w 0x16542cc83710bb2 0xa2c15385e50592 0x22ac4fe40198032 0x176c20885370032)))) (q (q (q (w 0xdc414582a70bb2 0x18642ca859906d2 0x303200cc2c90c36 0xb241668c090882) (w 0x25618280190f9a 0xdc422a85d913d5 0x186c30c84db0c1e 0x104422583f303d6)) (q (w 0xb2416684511932 0x2542ca8369018f 0xf1c18287cd0592 0x1de43ef40198032) (w 0x1f7a04ac019059a 0x2e720e5c0190f0a 0x6421e8523059a 0x165428781ca83d7))) (q (q (w 0x543be80170116 0x254151800b0022 0x166402784470836 0x6421e84b90c3e) (w 0x25423681ea812b 0xb341ce8474812b 0x7ae2778a528397 0x6425c81cb059a)) (q (w 0x87618b840c840f 0x44c1058d15149a 0x10dc145c23d13fa 0xe5c2fa8c7b099a) (w 0x237c30a859914ba 0x81c2ca858b09fe 0x128c0e580190972 0x230c3aa429d8746))))) (q (q (q (q (w 0x1d0414882fd16be 0xb343b38bf50d5e 0xa9e11e861f009e 0xaae0f4821f16bd) (w 0xaac145829d054d 0x17d463d85b90b2a 0x237c30a859914ba 0x2541cb8a990b16)) (q (w 0x12e4266820709fe 0x2462145c1cb0032 0x1d6c3a382a505fa 0xa441058b5f118a) (w 0xa2c60f876f0d6a 0x18542fa8c7b047a 0x162c52e8a9911be 0x81c1cb859509fe))) (q (q (w 0x12e42dc81cb012a 0xd3204ac019099a 0x17042da41cb82ae 0x2f6a04ac019012a) (w 0x36bc4d34207831a 0x109407b8dae8517 0x12e421a8421099a 0xa7600c861b0946)) (q (w 0x103409c894d0841 0x133421284350c3e 0x100427f8c050302 0x25425c84c3083a) (w 0xa7604a829d0032 0xa2a153c54f0cf1 0xa74499842101ee 0x12e421a84a30c36)))) (q (q (q (w 0x100427f84cd084a 0x6404a841d0986 0x1d9c318879a8033 0x6cc2964095859a) (w 0x224201428b8a06 0x106c3b28b410d16 0x30d4403852b07aa 0x29e414ec0190592)) (q (w 0x30d440384e10032 0x60430f81788557 0x6461a88070a5a 0xcae15581390592) (w 0x2dec427829d1491 0xcac07b86a911d2 0x14ac3b282cd086a 0x641648c35100e))) (q (q (w 0x2d044b1868a853b 0x1d9430f84db08ae 0x201c29681810a56 0x4e41648019186a) (w 0x209a195c29d0556 0x136424e899301a2 0xaac14e832b00ce 0x138214ec4210032)) (q (w 0x2246e142ab98ea 0x106c30f84210556 0x2d0434c852d0302 0x18c43c682c90a56) (w 0x6453c8019053a 0xe6c1ce8a28853b 0xb24277829c8557 0xb266cc877c853b)))))) (q (q (q (q (q (w 0xcae4da8b710bed 0x2e721c9c3e91739 0x27ac1b843978b16 0xda406385be874b) (w 0x163c30a8595047a 0x5a063c39909ea 0x37021f3c011002a 0x25c325440189de)) (q (w 0x6430f8401103e 0x320c2df4401853a 0x1076246822a8807 0xc1427a84f311f1) (w 0xc1600c829d09de 0xe641cd881314a5 0xa7400c8305059a 0x1634063839e8843))) (q (q (w 0xa7c2fb82c70bc6 0x645ae83051082 0x29dc1b840c7853a 0x158c07585770822) (w 0xda41d18421018e 0xa7430d84810b2a 0x31e40f83050802 0xe92163c0190bf5)) (q (w 0x159c5b8836908aa 0xb3430d86190bfe 0x176400c8841053a 0x13a416385db0822) (w 0x1daa063c305018e 0x31a163ccff031a 0x64182884116b2 0x110c29540c7853a)))) (q (q (q (w 0xb3418080190ef2 0x14ac2d880c7012a 0x6406380950602 0x6427783008033) (w 0x21c0bd4019818e 0x31e00c862c812b 0x19dc14ec6030c59 0xb363f780190cd6)) (q (w 0x20a180c5ed0c59 0x323c3d9430586aa 0x1ca41a9862c86ab 0x984302862c86d3) (w 0x34dc2cc836886e3 0x176c63985fb0bb6 0x642ca87670bf6 0x6344ea43698b2e))) (q (q (w 0x100619d8ad0874b 0x64208c3050c59 0x109644b862c8843 0x72640a8c470391) (w 0x60c3cf886b0d61 0x1bac36781750312 0x60459a84278a92 0x10d44bb870a886b)) (q (w 0x13f40c0842719f2 0x1e7c0c986ea884f 0x133421ac4270d22 0x10d621a818112fe) (w 0x10d436781850dd5 0x1baa21ac4270d22 0x1a4421a86b10316 0x2a545254427884e))))) (q (q (q (q (w 0x13944c144358a96 0x7a41a3895c886f 0xfc082812c887b 0x10f60a5843c8887) (w 0x3063d3821f0181 0x112e213808502f5 0x32ca228c4e50a35 0x1df453a44758672)) (q (w 0x12b60a58174891b 0x2cfc2138c17025d 0x12be04286eb02ea 0x12bc07081170269) (w 0x4d2257c1ab0086 0x10c0d584af0052 0x87c0788a68895f 0x106c20f84e50f4e))) (q (q (w 0x109c3be851f0a36 0x784246879f0356 0x12b40ba89850032 0x27c3c980f18946) (w 0x136603b8a68843f 0x6ac65084af0efa 0x1da4021848d0f3e 0x12bc2518175130a)) (q (w 0x3840b544e78dd6 0x146c06f84e503b2 0x2c405980f10f26 0x12bc251821f09ce) (w 0x1e7c0d584270efa 0x261400c8043091a 0x2e2058c4ad02ea 0x1df428f841b09b2)))) (q (q (q (w 0x12343cf81ab084e 0x5d44c280190086 0x2ce10985ff0162 0x6ac0598c7d017d) (w 0x1da4021848d0f3e 0x2c43758175130a 0x10c0d581368167 0x23ea06fc0b30946)) (q (w 0x48c05b821700ee 0x1df409a8117005e 0x128c05880430356 0x37c07080e70166) (w 0x48e01883d281e3 0x1dc09a81d9073e 0x2fc05c821300da 0x37c07380e101e2))) (q (q (w 0x1df405880b30946 0x1e4a058c0430356 0x2ce3f087a713ae 0x11405c80df9812) (w 0x89c03583eb073e 0x39c07084e5102a 0x1df403a816902de 0x2c423a879f084e)) (q (w 0x6ac246843d02ea 0x5a403681c881e3 0x6ac21e870b01ca 0x3c40ba80b108ea) (w 0x1d43fb870a81e3 0x1df40b6816907f2 0x10f40ba80b108ea 0x72607880390356)))))))) (q (q (q (q (q (q (w 0x2e401584e50165 0x394385807502de 0x109c3be81c901ce 0x5d405884750f3e) (w 0xe40d5848d087a 0x139406f402b81e2 0x1c2c03a816f0172 0x109c3be80e701ca)) (q (w 0xfe453440b38356 0x2cc0b68169025e 0x1df407880390056 0x5d405884750f3e) (w 0xae0d5848d087a 0x6ac59f8427182d 0xac04281750dd6 0x5a4057812c8167))) (q (q (w 0x5d405884750356 0x302057c0b30056 0x1e4c28e841b083e 0x27e2138039013e) (w 0x6404f8b291029 0x1d40b784e515ee 0x2bc07080e50e16 0x2c423a802b095a)) (q (w 0x5d40d5848d0f3e 0x1e942f887488057 0x160c19d8b2e813f 0x176c27f8ba2815f) (w 0x1472058c77d18e2 0x2d5c38540b38852 0x16a4057c583015e 0x3062b1856b10d2)))) (q (q (q (w 0x1e7c266851315d9 0x128c213850b01bf 0x1e4c2ca87a70df2 0x32d42ce804f0b36) (w 0x2bc4cd40f18c52 0x109c2ca87a701be 0x166c3c986290c36 0x32d40ba8743186e)) (q (w 0x16740788629009e 0x2be37585ff196a 0x37e196832f0e15 0x32d430d80c1015d) (w 0x5d43a18c370bde 0x9b45a78768815f 0x18a402785950f4e 0x32d4057826502ea))) (q (q (w 0xd2057ccb50b3a 0x24f43b440359542 0x167439583330032 0x3060ba8427064a) (w 0x314a078c5db166d 0x176c3be884f14d2 0x31c459780b107ee 0x2bc31640b18182)) (q (w 0x72613683a48183 0x37e14680df06e9 0x1fa210fca69109d 0x3344316432d884e) (w 0x75c194893c874b 0x5e2194c62f0c76 0xbdc194813b01f6 0xac367832d05f6))))) (q (q (q (q (w 0x1e843b481c90d62 0x2cb4213877b0e12 0x1bac621862f0e86 0x37c1bc402b8e56) (w 0x3ee09d882081bf 0xe9209dc1cd05cd 0x194c09d81cd8b82 0x1c2417c80fb0c76)) (q (w 0x1b3c0f783070ef6 0x37c0db86b10362 0x37c0db851305ca 0x18bc3758c430056) (w 0x7bc59680af02ea 0x37a015c72b0e86 0x1cac62180fb837a 0x6e426685308277))) (q (q (w 0x7243c986b10872 0x1da462186eb012e 0xac3cf813b0032 0xae395874302ea) (w 0x1d0c3b4826d11a1 0x318c375413b8e56 0x3ec06f879f036e 0xac3a181750276)) (q (w 0x1d0c0f7802b123a 0x169a015c72b165a 0x2d3c1998ceb134a 0x168c3488c4304de) (w 0x5d4058872b165a 0x338207dc02b0f46 0x103c199831f059e 0x2d3c14682870e16)))) (q (q (q (w 0x6dc28985a3084e 0x2cb40ba80fb01be 0x87c35840df8dd6 0x1da43a1877d05fa) (w 0x4ee27982aa81f7 0x139427789d70f3d 0x36c16142ab884e 0x2cb405783a48653)) (q (w 0x1e8c05880df0032 0x132c572402b8056 0xcb6474883101bf 0x218a1fccb2d0181) (w 0x19e417087a90532 0x24cc4ee879e85c3 0x300c27a84cd0ac6 0x167c3c980fb109e))) (q (q (w 0x2c417082fd0d62 0xac05787430f52 0x73207dc7691716 0x73605780191716) (w 0x14ac30985e30961 0x3ee0e680fa85c3 0x3063d286030181 0x1e7c1998dcf06e9)) (q (w 0x7360ba802b0c5e 0x1d0c207c35f0dd5 0x73420780c0887b 0x38a060c0fb0e86) (w 0x2f1c1b982751586 0x30401587a90b46 0x3ec0ba833301f6 0xd7c09c844a8183)))))) (q (q (q (q (q (w 0x218a07dc7430dd6 0x98a207c0b10cf2 0xc6c06b82b5160e 0x5d4015877d081e) (w 0x30607d80c103ce 0x30407dc1cd0749 0x2bc3a186eb06be 0x3045e38c508183)) (q (w 0x2fca060c1750056 0x89459b82cf178e 0x2bc06080fa839b 0x3060ba8333087a) (w 0x349207dc1e317cd 0x31c44998a27062e 0x1e4c155840f8bb6 0x19e42d188630b3e))) (q (q (w 0x645c583a50162 0x5d401580af0182 0xcdc4b086108057 0x2c60158c60815f) (w 0xfe2060c1af0869 0x1e9a058ccd10162 0x2c400c802b0a32 0xac55b87a68163)) (q (w 0x2cac519870b0162 0x5d4058802b0f4e 0xcec2c68b2e8557 0x2c401587a70556) (w 0x2cfc39c402b82ea 0x335445a40b184c2 0x197a0bac25104a6 0xb0a155c4a5094e)))) (q (q (q (w 0x31a1d2c46308c2 0x167c3cd43f986c6 0x1a6404380890e6a 0x6221ac1bd0dea) (w 0x2d5426f443d9246 0x23242ff444b89b6 0x2ad40a7867288eb 0x12360fe878d1322)) (q (w 0x264424682291ad1 0x32f2246c1fd0f1a 0x1234252c3370676 0x2f140cf448d83ea) (w 0x123624682f2833f 0x1082253c18d02f9 0x1e3402f8263160e 0x59a256c321063a))) (q (q (w 0x57c33941678452 0x59e2468bd702ce 0x1efc0b3829d0f85 0x42c0868672895f) (w 0x6418284ae89b3 0x123426c87a70bd2 0x32f20b3c1670f86 0x7d45d5819f05a6)) (q (w 0x1e34111867305da 0x98a0cfcbc1091a 0x2eec5838bc7062a 0xbc01482ed055a) (w 0x1e345e0819f000e 0x2b720b3c167091a 0x34d43df819f8c06 0xbb414c87c30f76))))) (q (q (q (q (w 0x5f2111ca550bb2 0x1bd43b983050322 0x9e44cf81c0895f 0x12bc1988379024a) (w 0x98c04280990d32 0x88c2fd85f90426 0x8a424680ef0b3a 0x61c41f409982ce)) (q (w 0x1b5c3b9830504c6 0x2eec59d8bc1047a 0x123407783170132 0xbb437a81670452) (w 0x3469a84ac8133 0x1f0c3df86030452 0x29540b380990b3a 0x5e204cc2ed055a))) (q (q (w 0x4e40a386d7030e 0x59c11480ef0646 0x26424682e90dea 0x32f2111c3050ee6) (w 0x88c5e08bab12c2 0x59c114809903ea 0x59e2308c0a8133 0xdfc1c1857b0f0d)) (q (w 0x12362f3801e8447 0x205a256c0fd091d 0x186404b824f0612 0x12be1af815c8613) (w 0xc22273c6190b55 0xdaa184c26104da 0xfa451d44e9806e 0x24242e4839e89fb)))) (q (w 0x148e22b84ef0f22 0x1be42d0820f04c5 0x2c0402f80650bfe 0x2a940a8836f068a) (w 0x1c1430a88df09c2 0x14b44d583e9036a 0xe743c88b610a56 0x32c4b909de)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,8486204891527316242454),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,1572993),(13,727939572995843260595935985704),(14,8295701142369303929583004123660319),(15,16241320050),(16,515043509127709532471063355532),(21,14362787926),(22,1089941486756053054),(25,15101255875),(26,16309305557),(27,16241279009),(29,62870636635062723996123271),(38,435805674616520401644369838214),(39,11677450286),(40,8855473101504662151318),(41,73147133340640018621931634),(42,69823804974949732854317190),(50,73148314089905417709166706),(56,65590719657141344337510539),(60,549504033309073455),(63,544755278406032920444406988938),(65,12885426239),(70,1013424278791012512),(72,4908788834487560870160056357888114),(74,2287607951916737445905),(76,1080966727188471920),(79,117659958960234),(83,113261375783055),(84,117659959230615),(87,129754922918058),(88,100066296062006),(89,4722875442960026304529),(90,123708011520153),(96,1085491218274820249),(98,8117544776917985763467),(99,105561304514622),(101,134700644655253),(110,64383048328715367900954771),(111,123708548259985),(113,134156526256305),(117,8117513191789357686798),(120,133606770442412),(121,118759538204838),(125,16107667637),(127,355825057190502431),(137,98968060395688),(138,436896998114123801),(141,8855486620552029077654),(142,4169401058206027358240),(145,70125667467947568205463687),(148,133055471329394),(149,508932599234945041),(157,16107872450),(159,968386083359834262),(170,7158178974346683531402),(172,869295341987176495),(174,516126),(175,842273747041968275),(176,69823804974949733793865862),(179,1035946125956661367),(186,72542412014225604791812110),(187,806239998461861919),(188,279240771163602966),(189,279240771163602958),(190,279240771163570190),(191,279240221072211982),(203,85772108693537),(204,105563586494497),(207,4353954082181329248306),(210,126458199466090),(212,123158188392481),(227,8928872712701510950961),(228,38689795484593007452479513),(229,58035413048530560877863067),(230,72542670466869748666065067),(231,68010231746557456021676174),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(235,14905419600110310195234),(236,873791246241448070),(237,873793445264703622),(238,873797843311214726),(242,107214464712872),(244,117660630597718),(245,8929237559253554282700),(246,1013424278388080797),(248,119311106113690),(249,56524034368044643432644747),(251,788223404620783751),(257,1035923583082487942),(258,1035927981531652230),(259,3210089288933306523673),(260,1621361293842251815),(262,126455515504777),(269,8302025739450220822681),(270,945868634374758579),(271,133604354572441),(273,8188166211),(277,102266259734699),(278,95669055742090),(279,102266125508746),(281,508950193299922958),(289,134156257697933),(291,130302598029450),(292,12282093703),(302,599227664146374267828004282506),(304,516155),(307,927844337710162058),(308,16309215426),(312,133606770786481),(316,117657945956491),(322,783660423244464142),(325,123709554925713),(333,1013428676837523616),(334,576525631207858238),(335,1900725),(336,990907372111781958),(337,1085491219483205826),(339,1908963),(340,14765482165),(341,123314123386405015691821122),(343,4759615772981893185553),(349,1094498968694874259),(351,837769598330101906),(352,1089973376620331187),(353,1089971177462849682),(354,1089973376486105234),(355,8265006119715432816665),(356,14497112150),(358,73147096456144775329923190),(360,1099010262756090006),(366,1085473625149415595),(368,8302025743848468660412),(384,576527829425643582),(386,1572927),(388,304567404733485990960005644319),(389,270248416591036442),(390,549472143847866410),(391,941365035485642940),(392,73753441132027985081565363),(393,70376462540859),(404,1089987120515678387),(405,73753367300031638767517890),(406,123708078497937),(423,869282699550007326),(426,133055940354144),(427,4353697344013394558998),(428,12483674175),(429,8892344074953217540253),(434,1089998668676251814),(435,1013423728632537233),(436,132505648234574),(440,70376663965755),(457,990907380769865931),(459,1085497817089851598),(466,968389930576674995),(471,1040450275608486038),(474,963883583378350214),(475,1035941177416278150),(476,1035945575462789254),(477,8966135548799832473746),(482,905332936777318548),(488,102815948423322),(491,1486246156249423882),(496,113263389532298),(499,107212048482320),(508,67078128672830),(512,120960037904557),(513,8892375600152085921968),(514,43985767284750),(515,355825057190371342),(518,14094540954),(519,1094506665611845811),(520,105561707200630),(521,8486470661088258187398),(522,133605428469966),(526,1089988769246183595),(528,12885901430),(530,8929260077246053302334),(531,14362001441),(534,127005875388591),(535,133605831139506),(536,1089994819714482290),(537,132506252411087),(538,8855450571410420662287),(539,995348849868939296),(541,9003101096740447019179),(542,11611144321),(545,6752269527285920596103),(549,990907379225952402),(551,1080987069898670224),(552,995365892903338016),(564,1089988771796639890),(570,118761685852310),(573,972895730905047175),(574,465519862336850895076083253388),(575,1089992070465691836),(578,4390716941745265041422),(579,531473140380483654),(580,531473140380483606),(581,918831641232777354),(582,16241320039),(583,531472590289027094),(584,133605831139509),(594,1080967826968477808),(595,2398355969803246813198),(597,102816619495563),(598,4353823459647710224415),(599,516151),(600,1013426478418354370),(602,118211795427475),(619,8154397743114857177230),(620,8855405529915917942896),(627,554004883821953072),(628,73144734966614030524317744),(629,6641602578033477296143),(638,7564079388915934544008),(640,355820107844632593),(642,121509458231453),(644,391843406298734606),(645,508960090113040416),(646,436881601528569878),(647,463918595744325646),(648,8966158070098450612428),(649,117659959230487),(651,1769653),(652,1974465),(653,576514084792107040),(654,576514084792041504),(655,576514084523606048),(656,8929287102148124500114),(657,8929237559803242971250),(666,851243555451494426),(668,1013430876867133593),(669,16242229475),(670,1982691),(671,1013416579524960410),(675,8966135551548611543186),(678,4353895526037841174575),(680,9003105609687802462407),(682,3407841001077535926276414782881841),(686,8560158547745933983897),(690,8265069139324829949967),(691,16175128792),(699,133606837739720),(703,486447588594638895),(704,120960373604491),(707,4219246330294658328979492876402824),(708,100616656593031),(723,8929070911221921120426),(730,132506251698290),(733,8117535783463901823170),(734,15906513073),(739,7785075503138941591602),(741,1089988771460898955),(742,100617394946216),(744,1013424278388351133),(766,4543735173391551892811294102880392),(782,123709823836320),(785,972895731106586825),(789,8966131046850814869698),(790,70376932425790),(795,6604465837232600956950),(797,122406174417886809864421391),(798,15089733908562725388294),(803,8854914590273574658080),(804,14499591248083033849922),(806,120960171851915),(807,8302003221452083970208),(808,3350823),(811,15101075613),(812,80273610948675),(813,80273610948638),(814,1035908187906162790),(816,8929066404873044705419),(821,1089951383434608754),(822,1013430876330533009),(824,4722659249833927499793),(825,1080944184179867760),(826,702641815480746012),(827,80273610948714),(828,1884387),(829,391843406298734618),(833,508960089509019662),(834,1013429227197423810),(848,684627416971264024),(863,1085491219818750146),(877,391845605254864921),(892,15503917225),(893,783706608773414958),(894,819735405792378934),(895,837768498281513018),(896,133603750527158),(897,3579024168757156331537),(898,129757137608891),(899,927821796849270862),(902,67703387952537001729056806),(903,1008908577555210283),(908,133606300901530),(910,846779546229653676),(912,8264789925496533286942),(915,116009685147786),(919,7969754636150751019153),(920,123709085573314),(921,1085486271613731010),(994,133605160050886),(995,8264925050529462878257),(996,1080969473349263407),(997,508960089509019718),(998,121510599205058),(1000,783720353071489158),(1001,977399330331181209),(1004,292751570045681678),(1005,7969961757748177854478),(1006,119311240405195),(1007,123709622419650),(1008,954878033860771985),(1009,12953542816),(1010,3800308532600855978026),(1011,1013429223304609926),(1012,508942495779250208),(1013,8855301932278463569979),(1017,117655731068958),(1018,837765191424000014),(1020,8965991420966902775942),(1021,4169256928722152669222),(1022,120958292803731),(1023,1040450275608158358),(1024,2287643980713756401678),(1025,7121280982050149761170),(1026,16375980203),(1028,8117436675131752792204),(1029,1013430875457847450),(1030,15571017881),(1031,16309174450),(1032,4722659249833994616863),(1034,963850593868234838),(1035,4722659249834732945440),(1036,16174645278),(1037,132504104542368),(1038,4722875449006535221265),(1040,247715023881977881),(1041,1103501219409232066),(1043,864771402066083904),(1044,1008886590141939808),(1045,1013428677307285664),(1046,1089973376687399081),(1047,123709488210123),(1048,123709890822338),(1049,13893214362),(1050,105558351282222),(1051,4722659249284238778385),(1052,13892370462),(1053,72543851202617750660415682),(1054,107214867234971),(1055,644048833722179606),(1056,1802435),(1057,134153841950908),(1058,1040432131183337622),(1060,16376324249),(1061,102816283967635),(1062,120956615057555),(1063,1990872),(1064,1008923974476578905),(1065,4501275802401184669725),(1066,103366643761291),(1067,106115422896301),(1068,106115422896282),(1069,118761685704851),(1070,14430003350),(1071,1089988770453708864),(1072,133605764030677),(1073,16309305522),(1074,132506252411074),(1075,16309354712),(1077,123708011634841),(1078,1013428676367556761),(1080,954879131560116373),(1081,103916131229862),(1082,12483674158),(1083,529900599445647248913774854158),(1084,85771571175457),(1085,120960373612683),(1086,123155504037921),(1087,8486340029205837258813),(1089,12886327359),(1091,950361788171845811),(1092,1008911876761067551),(1093,1040434330542112918),(1094,1008869545362612320),(1095,599232499111764944048062873734),(1096,116560246309013),(1097,7563885732483294199948),(1098,216198623187427342),(1099,133056343752823),(1100,1035930179346415643),(1101,7121285486199667286183),(1103,8264988119618695200826),(1104,360331405596942367),(1105,8264983606673286561936),(1106,972895731307823254),(1107,64987511355640464807239830),(1110,3947882487389488463886),(1111,842270998531358858),(1112,6752197464743073595478),(1114,8855274904080005603375),(1115,797171222059466766),(1116,508960090112655377),(1117,7969961822627082592394),(1118,1712329),(1119,4169256924873861890073),(1120,8929287084553790709906),(1122,1089973376687440038),(1123,129756399419580),(1125,1859783),(1126,14832697538),(1127,115462278545602),(1128,463901001410535438),(1129,1085491220019953824),(1130,123158188081185),(1131,1080990368768385136),(1132,1859759),(1133,481918149437308975),(1134,120960373448851),(1135,15839494325),(1137,1103514963975757970),(1139,14765490285),(1140,1013430875457790097),(1141,1597594),(1142,1085491220020134095),(1143,134155184119995),(1144,1035911484024561697),(1145,8744666513181148037259),(1146,599232499111764944048062873743),(1147,118211594215559),(1150,7084387452663326171179),(1151,936862535705477262),(1152,1103501219409182857),(1153,69820188958170200666505248),(1154,133605092835482),(1155,8966158069546815512711),(1156,1013429227600052418),(1157,7933054828629255053506),(1158,995414828352340162),(1159,73753330298441155359375516),(1160,1035945572509343772),(1161,123709555318944),(1162,72543150100206416271106090),(1163,968389382498336903),(1165,4169243409676329164814),(1167,1094477526070542490),(1168,869297544030929050),(1169,12953428128),(1170,62262557681484516899020814),(1171,123709823721632),(1172,15101141152),(1173,15839494205),(1175,116011027513491),(1177,16309387484),(1178,134154915750057),(1179,680079280008585230),(1180,8855450584058294812829),(1181,133605160050838),(1182,4722875425365692899360),(1183,977351494393888800),(1184,1040449725516693654),(1185,16309223605),(1186,553978492321464352),(1187,16376406204),(1188,6715398548333900587023),(1189,851278746333962378),(1190,3210012709596625584153),(1191,1094498968359362743),(1192,1013430876196315281),(1193,16309305554),(1194,990907380568522946),(1195,133603683434653),(1197,14497161385),(1198,106115489833113),(1199,1013429226861772953),(1200,134702725243050),(1201,2914864804417272758289),(1202,265729972281516054),(1203,1089994267609227360),(1204,1040449725315375251),(1205,133605830910135),(1206,508966138500882511),(1207,436892599530545169),(1208,2914864804417272725521),(1209,3579060197554175295513),(1210,73450582312183234219262006),(1211,106114214789265),(1212,869297544433631403),(1213,8929151952371149299727),(1214,1035925232752582790),(1215,123709554950301),(1216,8486470663288825241750),(1217,436899747295928352),(1218,106115422724249),(1219,5903647236803349586055),(1220,12215238719),(1221,1099006417686773948),(1223,1013423728632537241),(1224,58639839069354977142194310),(1226,123708011675801),(1227,644062579161038879),(1228,69521204589670402503540930),(1230,106115422879917),(1232,123709823836368),(1233,1035928531555958952),(1235,15906521293),(1236,14497259731),(1237,130307229155533),(1238,118211594018951),(1239,1035941169831927838),(1240,133605830877331),(1241,133605830877365),(1244,64684468167423723425685638),(1245,133606502105282),(1246,1080992019110232231),(1248,38688024583653881836445721),(1249,1013428127618629826),(1250,508950193568473105),(1251,878307482668359705),(1252,16376307865),(1253,115462278439051),(1254,869293696008462448),(1255,106115422896285),(1256,1040450275608510671),(1257,1013405584475693119),(1259,508960090381475872),(1260,869283245211238416),(1261,3578947591070816616470),(1263,576527828351696951),(1264,16174817343),(1265,1094507216106168533),(1266,127005270589486),(1267,69521130672060028032958496),(1268,851282596369686674),(1271,127005875183751),(1272,127005875159175),(1273,123708816728209),(1274,216198623187427345),(1275,3210026236888182112281),(1276,1049465722005545138),(1277,846779545692528779),(1278,1035928531555983534),(1279,70376932425787),(1280,133605764030669),(1281,1040449725516931207),(1282,16376365229),(1283,14295728282),(1284,38689795484595755224915985),(1285,16376553667),(1286,8966153550553756868782),(1287,576523981403381822),(1288,1089994819244777677),(1289,133605227159746),(1290,133055269789853),(1291,1089988771125354635),(1292,481918149437243418),(1293,8855306445777454497936),(1294,8597155608787634299030),(1295,3210012709596625575950),(1296,103366643605651),(1297,1094478076094898330),(1298,4501523500931586908202),(1299,134156526518476),(1300,1080984870539821250),(1301,119310837670039),(1302,129756063924418),(1303,70376663900219),(1304,972895730301067417),(1306,130305953980587),(1307,819738705199775883),(1308,869298643206905995),(1310,8855504605810728960144),(1311,106115422830746),(1312,103366643826845),(1313,1040450275608019079),(1314,1089975025887764626),(1315,8929066404872709161106),(1316,1089992070465749194),(1318,8929188018558074314926),(1319,14765211723),(1320,8929188015255713890442),(1321,8929215041255417430220),(1323,65289816489413132611166344),(1324,576523981403512894),(1325,972895730502393991),(1326,134156593627341),(1328,127008023060630),(1329,1998937),(1330,119311441690818),(1332,119310703411353),(1333,16175005897),(1334,1013428676904624273),(1335,16376455337),(1336,131956831854760),(1337,1040450275608289433),(1338,1013416579323601041),(1340,1769685),(1342,131957301878956),(1343,9039985566143269421200),(1344,7379566912182498173062),(1345,1035937327380496551),(1346,1089992070465708237),(1347,111064097464474),(1348,7564029863616033464461),(1349,106115422896298),(1350,12953297041),(1351,549472143847866394),(1352,8486322008206566809616),(1354,1013431425616593053),(1355,1099008067021447362),(1356,123709018357920),(1358,819754099772031030),(1359,12550750365),(1360,133605831155925),(1361,14765433011),(1362,14765605011),(1363,115462546604170),(1365,16107610291),(1366,1008906376451637281),(1367,106115020095645),(1368,120960373448861),(1369,14765400237),(1370,103366643761299),(1372,131957301805233),(1373,4501487493026295537711),(1374,123155772473377),(1375,1103514961828012178),(1376,8486511180284925698087),(1378,15503794329),(1379,115462144278682),(1380,8302007724501284159645),(1381,752135225852944398),(1382,8302007727250935922848),(1383,126456051982442),(1384,120960037912749),(1385,1013429227063099552),(1386,1080990366620901488),(1387,118760209195168),(1388,1049465171377447046),(1389,1035947225669755014),(1390,36876591452328371157786674),(1392,79170139185167),(1393,113259361722383),(1395,968386083560824967),(1397,864790096045736000),(1398,2914864812663677116438),(1399,131957301805227),(1400,396364601467789343),(1401,106115020071065),(1402,123158188490785),(1403,106114483200145),(1404,1080966175620202523),(1405,134156727894231),(1406,927847080649941007),(1408,1089970077414260850),(1409,129755325620317),(1411,58640023505268317957251218),(1412,98967590600734),(1413,819754099772031039),(1414,990907380434223279),(1415,12483739711),(1416,824256599484997767),(1417,111063292403859),(1419,8929066404873380405418),(1420,65289410570967669760229511),(1422,1080977169931051089),(1423,73450582442805770187129014),(1424,1099011912761753775),(1425,102265051635847),(1426,927839939864977546),(1427,968374537145409671),(1429,1974499),(1431,16309387452),(1432,7600878270131204579382),(1433,8486321992267675230262),(1434,106115422920864),(1435,134156526256300),(1436,102816485359786),(1438,7195099482442733838508),(1439,102816552321087),(1440,1013426478418247825),(1441,129755795439804),(1442,134156526600359),(1443,120959836332171),(1444,123709890822174),(1445,134155184021661),(1446,65289410570967669760229521),(1447,12953542832),(1448,599219200817055146306504613902),(1449,1008927823371632784),(1451,15839223989),(1453,1900633),(1454,16175005865),(1456,8892344074404938547394),(1457,73148498426729119549341864),(1458,292759816382890001),(1459,134156257861819),(1460,16309149864),(1461,123708011577497),(1462,72542412068313880431288347),(1463,783706608773414975),(1464,70428415467721786926940354),(1465,106114617516192),(1466,134704335896755),(1467,8929233021562488823895),(1468,118209782268039),(1469,1080981022584717456),(1471,118209782341767),(1472,12953444525),(1473,7121168354119737008158),(1474,869297544702107822),(1476,129757473153211),(1478,14497161353),(1479,1099011915244781735),(1480,14094123101),(1481,927841582420713487),(1482,1013431426757615810),(1483,12953493680),(1484,1008925627905581208),(1485,106114214731921),(1486,120960373604556),(1487,1049431081818857606),(1488,292760367212609550),(1489,134155519754434),(1490,1094475326778867880),(1491,95669055742099),(1492,8265069165717538734161),(1493,1099010262756090023),(1495,127008022913177),(1496,118209782366361),(1497,4169450602749730758703),(1498,132505916629165),(1499,15839535292),(1500,124806650757288),(1501,842273747646120104),(1502,98967590600871),(1503,810742502202335366),(1504,106115422871725),(1505,73148867559786021519491186),(1507,106115489980585),(1508,8929070908473007734847),(1509,133605160050823),(1510,123709622444235),(1511,120959836577949),(1512,102816284008587),(1513,7121285486199533084817),(1514,1094478076094898346),(1515,133603213631623),(1516,842273747176317063),(1517,3210089279036695240729),(1518,106115422855322),(1519,102816485359770),(1520,995413729243398294),(1521,1099011914909319323),(1522,355810211233259542),(1524,133605092581515),(1525,65289927079803932852248712),(1526,599232496750288936749274382366),(1527,810742502202212376),(1528,98967590600810),(1529,98967590625448),(1530,927840490828922958),(1531,8486430115490425069607),(1532,549472143847800858),(1533,100617462005907),(1534,481917598943272974),(1536,12483256435),(1537,1990888),(1538,73148314112429463764107424),(1540,1085484072456175761),(1544,963853886832238615),(1545,837769589873303595),(1546,1008905284121591904),(1548,680077630741143578),(1549,3947868970543292342289),(1550,810742502202146832),(1551,1035926881885814886),(1552,12953493664),(1553,648550785088839695),(1554,133605092442262),(1555,6530723898583639392287),(1556,133605092892873),(1557,995357646566055968),(1558,842273747176177799),(1560,130304208887976),(1561,516143),(1564,4501275802401721540637),(1565,124806113878154),(1566,106114483224721),(1567,869297544500707496),(1568,14832828605),(1570,1013430876129214624),(1572,8301967184955530518673),(1573,126456051982423),(1574,16376406169),(1575,16376422569),(1577,1099001469213524120),(1578,1013431426220572817),(1579,8302007717352176853137),(1580,8855306453474908422288),(1581,1080970025589129360),(1582,8117499738170718306438),(1583,70126220951343373172916375),(1586,7969754632302258978961),(1588,792729753094307879),(1589,8302007727250063229073),(1590,8302012229201295851673),(1591,1008910232930549856),(1592,16309256380),(1593,133054732394574),(1595,97318457401482),(1596,8302025743848804311234),(1599,15638225065),(1600,134156593594537),(1602,265742616665235481),(1603,995413728840343702),(1604,62266763768818552872976422),(1605,6936818040514165293194),(1606,554661820739442323874593890318),(1608,1089998115900416169),(1609,56523849801464234482458638),(1610,1094501715594895529),(1611,846779545893945483),(1612,1094507215367864520),(1613,8117346603139205382289),(1615,842273746907775115),(1617,134702188298408),(1618,873798942822842502),(1619,62870046285209169762017416),(1621,16241352734),(1622,66800826302568819349110920),(1623,69822624243699284918288522),(1624,126456924520550),(1626,126458199982199),(1627,810742502202245148),(1628,4722659249833994739744),(1629,4169175850733646520334),(1630,1080962878159519856),(1631,698092029250625550),(1632,797180567908302879),(1633,7084391982655930638369),(1634,98967926169768),(1636,15101255888),(1637,126456051982451),(1638,6862891410292029530143),(1639,16241868923),(1640,133055269265494),(1641,7600707110802758688806),(1642,72542412014223955658661931),(1643,12952928362),(1644,113262180917326),(1645,124807523311784),(1646,12483256350),(1647,1080966173405634672),(1648,134156526297269),(1649,6936818043812834541736),(1650,23878572599384038466363409),(1651,102266796204086),(1652,1080966172666880043),(1653,1080963428250927248),(1654,126451824091242),(1655,8855364976073895190575),(1656,1080949682677350433),(1657,72543851081007913249931343),(1658,72543445221096600969805856),(1659,8929093430319905046642),(1660,869297544030847121),(1661,8264573738418553749530),(1662,265729422391451670),(1663,105563317608481),(1664,83569393803297),(1666,85772108308513),(1667,869297544702034070),(1668,26297051441430848226975769),(1669,13087752348),(1671,15101198496),(1672,106114214764689),(1673,7158178969948368552070),(1674,1089975026156232870),(1675,133603213631638),(1677,70376932425775),(1678,133602743779496),(1679,102266326073402),(1681,8264843959342521901081),(1684,8966135556498292809880),(1685,131953878589552),(1686,29319661214942041525706777),(1687,8855473062466562695215),(1688,73148867037304135663345696),(1689,1080990362393010288),(1691,1089997567486255182),(1695,133605428486346),(1696,131956832059439),(1697,133606770786471),(1699,3947959048583220944927),(1700,680086977596620831),(1701,120960373596348),(1702,123157785567328),(1703,1089977221353717857),(1704,8855473083357954695207),(1705,118210050842771),(1707,6936818045462370459823),(1709,111064097464459),(1711,7933054828628919468186),(1712,842273747310370954),(1713,102816619544723),(1714,599225243416754694206402527264),(1715,73147908139928159322849414),(1717,1080966725309087856),(1718,105565599522880),(1719,5792966772361025167496),(1720,133053792870464),(1721,1035930181158723707),(1722,657601420892004467),(1723,1089951383434608763),(1724,7084207325725359611937),(1725,14094147738),(1726,1035933474257379361),(1727,62870636635067122243977356),(1728,599232500034115663481835536518),(1729,133051108515864),(1730,133056343007334),(1732,133605830647955),(1734,1094492919233200275),(1735,15101214874),(1736,1013430876934627529),(1737,73148867514750025581822098),(1738,45943092210917994177880096),(1739,4722659249833927507985),(1740,14497276099),(1741,1090001416717254861),(1742,3947895998188437757966),(1743,1080978823360118928),(1744,120960708993171),(1745,532372856547274895651708911754),(1746,120960037904523),(1748,123314123386405014953541657),(1749,7121253958802984001708),(1750,1094478076094898315),(1752,990910129817370828),(1754,8929309629492244316274),(1756,64684246648806721492082702),(1757,2287661995112265916430),(1758,15571067069),(1759,580981946197393422),(1761,111605799575566),(1762,990907372111781902),(1763,8486340029209193005143),(1765,2287607951916737413137),(1766,580990743364321294),(1769,1080992017096761512),(1770,2398324445156013711374),(1773,2914864803867114258449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194277852309b5 0x19403383e08a4f 0x148c26f45278a4e 0x19627780650a4e) (w 0x340a6892f154d 0x31dc4ce822c8a47 0x582299c3210a4f 0x1be410981fb18be)) (q (w 0x8d466280051116 0xa3c580416198ee 0x13e45e742898512 0x152602081328a6f) (w 0x11220d5c1ab1699 0x33c09944499272 0x29a4406846901aa 0x15cc1cd8399008e))) (q (q (w 0x152e0838132819f 0x15d65b38159157d 0x1ef22bdc1bd0d35 0x414458457d8b36) (w 0x16a6061863c8b1f 0x24322b6c56d07a5 0x16be0968131079e 0x324a2d8c14302d1)) (q (w 0x16de1368625197e 0x5f21b6c61906d9 0x128c28545b98c4a 0x18c40c88a088b93) (w 0x12e462681108be7 0x18ce1b0817c8c4f 0x8d45e989fb0145 0x44c4ce8bc1065e)))) (q (q (q (w 0x28fa197c029055a 0x2f4c3e880a300be 0x2d3a31ac029169e 0xcbe197863504f6) (w 0x18b231ac17d0cb5 0xc1414e4639891a 0x96c5a7829d8032 0xa43358677091a)) (q (w 0x1e0462686a084b7 0x209c32d8d79031a 0x3bc19783050c6a 0x18d604282b703a6) (w 0x96e2ce825b0cb9 0x166c32e848d15b9 0x176433b825b0156 0x19ac14c8d750c6a))) (q (q (w 0x1e3212dc2b70572 0xcc08846358a32 0x18bc31a403390d6 0xce019882902b2) (w 0xcc00c8b6f0c59 0xce15b81d30df6 0x18d60e9831b11d5 0x98c14e8bc11b55)) (q (w 0xab401986770c6a 0xadc15c866b05d2 0x63c576403384b6 0x1c1c2ce88290df6) (w 0xb242cd86a10972 0x17a465888151162 0x35dc0198629091a 0xae433580ef0cb6))))) (q (q (q (q (w 0x1bb2019c2b703a6 0x18bc376425b991a 0x32ac316429d8dea 0xc1400c88970c6b) (w 0x18fe18289148c7b 0x1ea439b81771a59 0x5de37b87b30d76 0x14cc1ba8bd31145)) (q (w 0xde2299c333169e 0xb1c376464197a6 0x1904163ccff0d66 0x1eb2320c18110fa) (w 0x2f6c3d44643911a 0x19163ce86f70d76 0x18b466889731b05 0x294400c81390c7a))) (q (q (w 0x165c2ca8519112e 0x4e422884de8c97 0x33446c184a902f2 0x11a431680191866) (w 0x6444b8c330276 0xc5c23f8a2888a3 0x166c2b48a51119a 0x18d223fc53d0ac2)) (q (w 0x6423f889708a2 0xae4320864b0a66 0x2c17480ef056e 0x92c018810d020a) (w 0x7a228c0331866 0x283c3d7447f8bd2 0xae43d98c330032 0xcc08684510f3e)))) (q (q (q (w 0xcc082824b0a66 0x167c12e826288a3 0xab415b82b9160e 0x92400582e90a66) (w 0x12a6019810d020a 0x33446c1897306a9 0x225c31e81390c5a 0xae42cf859d14a2)) (q (w 0x640868105056e 0x11442548305009e 0x11fc31643558066 0x2c1c4bc826288a3) (w 0x136c1f68ab888ff 0x251c27788e30c2a 0xae41aa8519056e 0x2d3c1998033021a))) (q (q (w 0x27cc0d98c448953 0x2b4c4154533952a 0x14ac50887de8c6b 0x19062d0873109de) (w 0x2441884011451 0x2c1b2856b0ad2 0x100627f84008c97 0x2a9a329c4ff1a95)) (q (w 0xe742348653062e 0x1f7c53c81ea8ca7 0x192c320859f0ca6 0xba415682b70572) (w 0xd54018810d0016 0xa440df46418066 0x17d4089833d0b7e 0x29742008a990c2a)))))) (q (q (q (q (q (w 0x1f7c35f88310b16 0x12a432088650992 0xcc005810506aa 0x77c2554033855a) (w 0x12a6019881906ab 0x23c42cb8aed1a6d 0x123444b876f0212 0x190628c830501de)) (q (w 0x6040d482a31531 0x67c34a464b8a32 0x5f404386970d36 0xc1400882910c96) (w 0x11042df419f8a32 0x49c48080490b16 0x67a024c217079e 0x12413f804f0c82))) (q (q (w 0x2d742fc84770bb2 0xa641aa81130ae2 0xba407782ad0572 0x12a40198011000a) (w 0x1262ca8519060a 0x49e5328a690221 0x18b40cfc3530105 0x124c49a427f8032)) (q (w 0x272c64f88cd0c1a 0x444c8806309c2 0xa46019814f000a 0x17e4093860d1b49) (w 0x8f408982130bfe 0x53c4c8829103e6 0x4400282ad056e 0xcc00281110066)))) (q (q (q (w 0x53c51f41f3856e 0xae429e81610523 0x220c0198b4f055a 0x7cc2d081f3009e) (w 0x28f458141618092 0x4942ff821313ae 0x2d3c0c4837517a6 0x1cd439486dd0666)) (q (w 0x261423f872d0d82 0xab415b832f10d6 0x124019801105d2 0x53c4c841f382c2) (w 0x13c0198011000a 0x872197c1f3060a 0x17fc2fc812711c6 0x1415b82b90426))) (q (q (w 0x327c0b081090022 0x8761978033062e 0x18f410e883f04c5 0xcbc19e8af50b3a) (w 0x42417480ef0572 0x13c019822902c2 0x2b1a0f9c1f3060a 0x4418b8c9f0ae6)) (q (w 0x42462688e30066 0x13342ff82b9056e 0x586197816103e6 0x178c2ff821514ad) (w 0x6040cc8c4d099a 0x4844ad850483e7 0x5be0b4816f08fa 0x1682062c5070189))))) (q (q (q (q (w 0x13d430985f506ca 0x4400281271456 0x44c37c85a0843b 0x58412582ad0b22) (w 0x2bbc42a432f8092 0x584125821d065e 0xadc17480330092 0xca197c6150572)) (q (w 0x15cc466435390aa 0xcbc1a9831b193e 0xadc15c821d0bfe 0x92c019801105d2) (w 0x272a10ec04902c2 0x49c1f58a170926 0x44002860d0bf6 0x49c37c8c9e865f))) (q (q (w 0x440028da50b42 0x92c10e8317065e 0xadc019804902c2 0x130c53c40498572) (w 0x87631385fa82c3 0xcbe58e8ba90f61 0x5bc0f9c1f315e9 0xc6c113805b0226)) (q (w 0xcc00882ad056e 0x2bd202dc18106ea 0x4419081470c6a 0xcc1ba805b0302) (w 0x327a02dc1810092 0xcc156833d03e6 0xc5c51f805b062e 0x70202dc05b062a)))) (q (q (q (w 0x17fc2ae8127018a 0x1425581df0426 0xccc1ba8b4f0022 0x1f9c27782e0818b) (w 0xccc5a78bd3018a 0xcc0088005056e 0x135c64f40c58092 0x5be45e85730786)) (q (w 0x23320f9c6390f59 0x5be2ff801102de 0xd4e37b8cab17d9 0xd56002814f18b9) (w 0xadc019804902de 0xfae24a83b882df 0xf6c1f5830f0831 0x166c0b781270732))) (q (q (w 0xcc0248011000a 0xfd420c416f856e 0xe641ed83eb00d6 0x49e0088005024e) (w 0x1dbc37886710d29 0x18341aa430f8032 0x166c09385fb07b7 0x1240b78315062e)) (q (w 0x32aa093c2b70066 0xc3c246841102fa 0xc8402783250b36 0x17c030809b0142) (w 0x3bc15c8127010a 0x6402d80490066 0x132019c0c5060a 0x1b42026c00500de))))))) (q (q (q (q (q (q (w 0x28bc3d7405b92ca 0x82c13888c480c3 0x28632185c480df 0x31634987c713e9) (w 0x1860ac80610eb1 0x3122093cae31129 0x17042e5416f8366 0xfae3ef85fe862b)) (q (w 0xfd61748a8b0609 0x25f2208c3330609 0x10441b9825513ca 0xc141b0802f07ea) (w 0x95601982ed02ba 0x9541ac82611a3d 0x1c7c2cf874084ab 0x5741b0835f04aa))) (q (q (w 0xd842cf871e84ab 0x5741af874106be 0x2f040fa8bba87eb 0x954208c2f305de) (w 0x114a220c30507ea 0x92426b83f1117a 0x9044be8a830e0a 0x166c5ee820b17a6)) (q (w 0xbbc1798b4f1a0e 0x1c1412481ce88a7 0x166c490897d1506 0x73e4ce81df0fc6) (w 0x77c4ce8a3d198a 0xab422989d31a0e 0x1ca43f182f305de 0x9544f083610882)))) (q (q (q (w 0x5760ae830507ea 0x9840ae8d1f06b1 0xb3c5c0811282bb 0xbcc17782d103ea) (w 0xfd60ae862c84ab 0x7d45d585e517e9 0xf346e944419702 0x2c1c07982cf0bf2)) (q (w 0xbb4069877904f6 0x3364180879281e7 0xdcc3cb8d1504d2 0x1de422080f30b3a) (w 0x3ce2cf825502ba 0x1ebc6a1860703e5 0x7ce1bc81bd0eb2 0x13c3d880c50dd9))) (q (q (w 0x350c6b9842484ab 0x7cc12a84b90fce 0x25f44d1820f0bfe 0x79c02781590b36) (w 0x1bb20f9c2e9005e 0x9563d887c7112a 0x25dc1bc823d177d 0x345411e8ba4884b)) (q (w 0xbb44bb837506f2 0xc9446d87ae8883 0x16c3ac44538eb2 0x6040de81b113b2) (w 0x3bc0ac80ad0882 0x11f62ed80e280b7 0x16c1b98ceb118a 0x138223fc04f03e6))))) (q (q (q (q (w 0x8742928bcd1646 0x34c0da85db109e 0x56423f8d1508a6 0x13c0f982ed0532) (w 0x34541098c0288a7 0xdd41bc8a1b08ff 0x13c0f9805b08a6 0x934611817480b7)) (q (w 0x1a244fa86e082eb 0x33545b6830a83e7 0xd1c1ba424d82ea 0xdcc13281748617) (w 0x79c027824d064a 0x16c17982ef0532 0x308408944538cae 0x6f4254c977187a))) (q (q (w 0xde41058a1a8987 0x7ce45a81f28a0f 0xbbc02784c308a6 0x114e02d82f303ce) (w 0x44a2aec1590e19 0x44a2c5c20b050e 0x1822e2c2ef068a 0x83c3d68c03091a)) (q (w 0x162c1b985c503f6 0x114c02d82ef05e6 0x1572030c04f02b2 0x184165837304ca) (w 0x16c17782f303ce 0x13c0ac84530eb2 0x114c3d886ed018a 0x56402d82f303ce)))) (q (q (q (w 0x2b8c6dd405b809e 0x6040da86cd0dd2 0x5643ca875500c3 0x574079804f00b6) (w 0x286c283847e818b 0x31607980c506ea 0x1d540ae806106f1 0x16c0ac8795018a)) (q (w 0x1860ae80f3009e 0x2542062c1270dd1 0x2fd41698ba309da 0xdd41bc8977047a) (w 0x1de43ca8061037a 0x3cc027815900b6 0x10941ba405b82ba 0x32407440619842))) (q (q (w 0xd0428b82d708f2 0xa1c5df40c98bca 0x124c22540e9851a 0x34442640f38222) (w 0x2d142ff860d01e6 0xd145df81fb041e 0x6dc06480e906e6 0xbbc0178a8d00c2)) (q (w 0x326555802f85da 0x3a61a2828706e5 0xbc07480c90225 0x1d7c57c8a8e8193) (w 0x12a40d882990c32 0xa341b98325005e 0x2762079c05b0192 0x18bc3ac86d11872)))))) (q (q (q (q (q (w 0xa341b9832501e6 0x12a40de81b10192 0x1864056802f0532 0x9340f9402f80b6) (w 0xbbc14c81e7009e 0xdcc192834705e6 0x57417981f50416 0x33bc06240c9805e)) (q (w 0x16942bf8696818b 0xff41ea817504de 0x7cc00a807d0fbe 0x12e429487e704f2) (w 0x4940e0812503be 0x17fc1a3860d0c16 0x13c2838373168a 0x7e410581fb041e))) (q (q (w 0xbc0ae81e703ea 0x20ca02dc0c900b6 0x13441cf87e71646 0x282c33c8269006a) (w 0x4941e6856b0bb6 0xdcc1a3884f06f2 0x1ba201acc030426 0xd43aa86cd12ca)) (q (w 0xde41b98181068e 0x23140698c030426 0x324077805b05da 0x34c01a405b83c2) (w 0x78417982ed118a 0x4943f381c0806b 0x1e9c36d86f480fb 0x49435c807d0216)))) (q (q (q (w 0x236a03ec6d70ebe 0xd1c03e82ef0532 0x141c1b985ff064a 0x7e4105820f009e) (w 0x1d7c3df803503ea 0xbc0ae805b0f36 0x166c5b48b62806b 0x249203ecc5b00b7)) (q (w 0x1f43aa8cef15c6 0xd4017815d009e 0x1f62f28ce0805f 0x2312064cb8117ea) (w 0x322079c009177e 0x146401a802f0b3e 0x2abc0d88c58805f 0x2f1c0644035867e))) (q (q (w 0x32601783330b3e 0xa642ec86030141 0x1ebc071848d0f66 0x166c50689fd0f5a) (w 0xccc0ac83730f2a 0x574064804f005e 0x1c1446384d68143 0x80c1208bdd0492)) (q (w 0xbcc683820b1506 0x42e2cd89fd0066 0xccc1b987810f2a 0x1e340854127805e) (w 0xdcc093862f0f36 0xbc19980c90142 0x7f444d8bbe8143 0x104401982ed03ea))))) (q (q (q (q (w 0x42e01780c99782 0x26f2093c23b176d 0xcc17941758ab2 0x73c06241f385da) (w 0x341c5a78241046a 0x574085804f0066 0x79c05087e3037a 0x1c72050c02f03e6)) (q (w 0x42c05088570666 0x28628c802f805e 0xfd2062c1df1345 0x2cac4b5410b8032) (w 0x57c11b8a20839f 0x7541c4894e846f 0x2f5451081d583a2 0x8dc61d894e849b))) (q (q (w 0x345c006815f01aa 0x8de2cd89a282bf 0x282c5908b8f0405 0x80e0f082d310e6) (w 0x19d413681871021 0x1c1c2cf814b009e 0x57441386730cb6 0x53c0af80a10032)) (q (w 0x174a16bc1cf064a 0x8a433c85a107b6 0x57c16b891f03aa 0x2fd20e7c2b9039e) (w 0x80c0e7859b192a 0x73e5eb833b0572 0x1ba435789f70f25 0x574125859f106a)))) (q (q (q (w 0x41451181390142 0x73c6d6824d021a 0x8ec59741d59a2e 0x73c5ea81d50e3a) (w 0x11443c941cf8572 0x31cc0ae80a10032 0x7560ef81cf046e 0x1dbc3ba8d7115b9)) (q (w 0x21c48d42038ee2 0x9405d83530d2e 0x22f4179824903ce 0x359c20e8c770472) (w 0x166c31082990b96 0x1efc5038789073e 0x1764312859f009e 0x20cc57780330c22))) (q (q (w 0xae43cc85970642 0x4fe6af813e804b 0x1e644198033004a 0x11d2012ca070f12) (w 0x185211bc39f14ca 0x8e627a84e107da 0x1f0a11bc033046d 0xbcc30181e70ff6)) (q (w 0x2840278203004a 0xffc2cb859f0b36 0x10ec00285d904ba 0x8e401982371ace) (w 0x86414c88eb140e 0x18941908a23063e 0x92426b40258c42 0x74c63983a9117a)))))))) (q (q (q (q (q (q (q (w 0x1682101c14f029a 0x2ea11bc3ff02aa 0x254120869b007a 0x105c20582470b26) (w 0x13c10184db0c2a 0x189411b8c730b3e 0x11a4655814b0272 0x5340e98033073e)) (q (w 0x80e01b8025029e 0x13bc3ef82e103d5 0x2b14322804e846f 0x1894101859d0b36) (w 0x1522101c037073e 0x2e444c1423994d2 0x35c42cb8203062e 0x5dc0c7815918e6))) (q (q (w 0x334430c87b316ee 0x13c66782b708d2 0x5de6c18cab0c4a 0x13bc3ef8d9103d5) (w 0x834099424d873e 0x29a450a82f31122 0x9340bb825d8066 0x18341684177999e)) (q (w 0xcc2cc8203161a 0x80e66782b708d2 0x2ddc2cd843714a5 0x2b146c181a719a2) (w 0x5646b8839f02ee 0x18643128203009e 0x1f0a0bbc24d0f66 0x69c2ca8a531856)))) (q (q (q (w 0x360c02781591ae2 0x166c562859d18e6 0x1ecc1cf86250c32 0xdc69841a7849a) (w 0x36f438e420398e6 0x333c1018599018a 0x15bc10140c589ca 0xe7c52984e5018a)) (q (w 0x69c0bb824d0f66 0x80e2b989a2818b 0x29a40e189fd017d 0x1f8401e820307a6) (w 0x16dc04380850d36 0x5343358cab0752 0x13c45787c31ae2 0x167c2e585970142))) (q (q (w 0x285401b80c507fe 0x333c126839f0c4a 0x3422062c1a702ee 0x258467141778c4a) (w 0x38c1438c77051a 0x2a120d3c3330526 0x20846c1429389ea 0xb5e55182c285a3)) (q (w 0x13844978069115e 0x78c58b42e189be 0x29a4260829286a7 0xf6e28c8c7306d2) (w 0x148c1f08069148d 0xbcc5ec866a87fb 0x2d7453284931b4a 0x1e44012833b1602))))) (q (q (q (q (w 0xaa42cc85970a46 0x291a205c4df199e 0x165c291840b05c2 0xdc65f8ccf0b32) (w 0x165c6398cab012e 0x102e3128599009e 0x29aa208c14f0cd5 0x102c27a88cd14ca)) (q (w 0x1484075440b8f22 0x105e3c888cd1b6a 0x3143a680fd15d9 0x1e4420b83990736) (w 0x25c6678523006e 0x18942cc804f1956 0x31cc2058cd10746 0x105e2ca8d850b2e))) (q (q (w 0x1aec53484f501d5 0x105c0948177149a 0x333c2058cd10746 0x16546c280370f22) (w 0x165c6398cab012e 0x4a63128599009e 0x3f435d8ae70055 0x102e16c839901ea)) (q (w 0x102e20580370b71 0x22bc5778b570585 0x140948ccf148e 0xdc33d8139000e) (w 0x105e12582d90732 0x1dd419981a706e5 0xac5738d830392 0x102c043869b082e)))) (q (q (q (w 0x1f0c66786190496 0xb641cc80050252 0x89412b8586834f 0x2c042c980ae8393) (w 0x17f2205c1f706a6 0xe640e48081088a 0x2d3c29b8257044a 0x1a6c01e840b04ae)) (q (w 0x167c63983e10112 0xb641cc80050252 0x333c31281a7009e 0x360c07a817d010a) (w 0x18941cc803715ce 0x2bbc1a98592807b 0xb6401e802a8103 0x4e44ed87b2807b))) (q (q (w 0xdc2cf8a5103d6 0x69c0278399000a 0xf424080fd0c4a 0x31201ec39b000e) (w 0x1d341cd83990f22 0x299452d40c5807a 0xf43a680c5034f 0xf637b83990f22)) (q (w 0x31609c867b1955 0xf446681291451 0x7dc58041c98f22 0x29420f5c33b0632) (w 0xdc0e48a85018a 0xf44668007000a 0x7de668874d0f22 0x1a6c3f083b111fd)))))) (q (q (q (q (q (w 0x21404b808718e6 0x185218cc39d0f22 0x1c146b885b7148a 0xc640bd440b999e) (w 0x13c0fb80370392 0x72609c8cab0c4a 0xe7c18c83ed0815 0x72456384e108ae)) (q (w 0x1f0c312804f1956 0x233400380370252 0x7260fb8791007a 0x22401dc03b0d35) (w 0x1ecc12f82570d06 0x2afc5ef8b01105e 0x8941f783e907aa 0x32ac3078007148e))) (q (q (w 0x138441983ed18e6 0xf446681290f86 0x333c0e481f70f22 0x105e0f586148817) (w 0x1e4401e88cd0551 0x71c2744425999e 0xea0e3c32503d6 0x1ecc20f84e704e6)) (q (w 0x91c1f98c311342 0x185412f82570b06 0x10940e380050b4e 0x1f0c312861918e6) (w 0x1e4401e88cd0252 0x102c0a581c903ee 0x2d3a01dcd71199e 0x2afc54581c784ae)))) (q (q (q (w 0x333c2cf803b11de 0x1e4401e88cd000e 0x23340948a290392 0x55201dc791007a) (w 0xec3c88005021a 0x237c20b41c9999e 0xf5465589c50d36 0x7245288d9b1492)) (q (w 0x1409487c3073a 0x1e4401e88cd000e 0x7262cf8c73199e 0xe7c5ce84571b25) (w 0xf446680070252 0x7260e4859f0f22 0xffc3d980651b35 0x186401781590e0a))) (q (q (w 0x1e4401e88cd0252 0x7240278ccf0076 0x27c42d0402f8c4a 0x25c2db4065821a) (w 0x366c30a8cab062e 0x1f0c639806514a2 0x1c00280370252 0xec3c8803d119a)) (q (w 0x18940e4804f199e 0x30b2032c02f1ae2 0x16dc18b86150b22 0x20cc0868cab0632) (w 0x4a43e18065150a 0x1e4401e88cd006e 0x7240278ccf0076 0x28a40178d710c4a))))) (q (q (q (q (w 0x4a43c8803d119a 0xee6b0866a805f 0x154445849506c9 0x1be42cd856b03f6) (w 0x2994620403d83be 0x16842e5883306aa 0x53c64f8025007a 0x333c29e803b001a)) (q (w 0x92c01781290f22 0x1c7430689348077 0x29945ab82c31602 0xb8427a88cd0102) (w 0x345238227083a 0x2e34099403d8f22 0x2b1c45f86bb099e 0x22bc06680d3125e))) (q (q (w 0x1e44667803d0cd6 0x1f0c125802f006e 0xee01d874d0252 0xec01ec14d0821) (w 0x28a201dc02f199e 0x149a02ac8cd1b4a 0xec3ba8a3f0496 0x196667802f007a)) (q (w 0x13bc30485750f65 0x1a411384e1166e 0x28fc18f8065001a 0x186401d87750666) (w 0x333c017803d0252 0x167c02482f28077 0x8a464f832303ea 0x13c017803d0cc2)))) (q (q (q (w 0x12666786250076 0x36141d184ad1955 0x334422a86210b3a 0x354177874d1b42) (w 0x36c312803b009e 0x124639866b09be 0x196667802f007a 0x33c3d981151b05)) (q (w 0x194419839f049a 0x11543c882ef0e9a 0x368466880d508be 0xc7c19d8bdf1602) (w 0x12433584df01b6 0xbe667802f007a 0x1f0c2cf89d718e5 0xec02780370252))) (q (q (w 0x13bc3d984e50c4a 0x73418f402f805e 0x210a01dc333147e 0x238a01ec39b0bc6) (w 0xd542c08da514ca 0x17e43068d63194a 0x7d45ec820f0bfe 0xcec5f8878903e6)) (q (w 0x333c19b802f0c06 0xe6c22b8ac68093 0xda4542883a80cb 0x13bc29587890f32) (w 0x186417e89c0822b 0xccc6b883250c4a 0x1d24667833d0daa 0x4a601786030092))))))) (q (q (q (q (q (q (w 0x368433b80ed0a95 0x15cc10a860d00aa 0x2034424859914f2 0x2fc419e87890982) (w 0x35920e4c3370676 0x18642cc87bf0b3e 0x35c419e86d50342 0x333c01786030666)) (q (w 0x32ac61385be839b 0x18343058a4907d2 0x17fc2fc8a69098e 0xccc6b883250c32) (w 0x2fc42b8880d0f12 0x1adc66783370676 0x7ae01786030252 0x107429180c5148d))) (q (q (w 0xf6c40683ff19a2 0x1243a487890ae2 0x68419b833b17e2 0xccc6b8833d0daa) (w 0x4a435b81cd199e 0x1efa062c02f0c06 0x73402780c5127a 0xc9431286190342)) (q (w 0xcf436a83331ae2 0x3160178603199e 0x21da0e6c6191b2d 0x3f41ff83a30112) (w 0x13c0e48cd1022a 0x60420d8cab039a 0x14b429586971b0a 0x13bc266832d0df2)))) (q (q (q (w 0x1e2431280c50f5e 0x2fc41998d71064a 0x1d2466783370676 0x180c09486b70092) (w 0x142466840c5805e 0x1243a48ccf0392 0xbc30181290d6e 0x180c2cf8798822b)) (q (w 0x16a415541cd805e 0xa841ce83e308d2 0x1efc4668a29083e 0xe8c2ff85710ae6) (w 0x1c543da81c919a2 0xcec5f887890f0e 0x128c09486b7066e 0x23c0498ccf018a))) (q (q (w 0xbc3018115039a 0x20ea047c59d1b0a 0x2243cc84330856 0x13bc295832d0d2e) (w 0x1e2408a808f0f5e 0xbc30181290d6e 0x23e65580c50946 0x6743d7832d0d2d)) (q (w 0x24e36a87890342 0xcb434b86711955 0x13c19287890c32 0x4a435b8093011e) (w 0x333c19e83331ae2 0x456312802f0c06 0x714076810718c9 0x295c02a8da10cee))))) (q (q (q (q (w 0x29e42b982150c1a 0x1e24406884903d6 0xccc6b88093022a 0xcdc19d8bf1067a) (w 0x180c09486b7199e 0x15606284a3005e 0x3b607688911095 0x13cc2f18c811451)) (q (w 0x4c20cec39b073a 0x31ca0e4cc65038a 0xe7c1498cab15da 0x7240778625009e) (w 0x15420e819d01da 0x35c4049808f022a 0x4a435b80c50946 0xcf419b833b17e2))) (q (q (w 0xbc30187890666 0x48c16641cd999e 0x23740e283df0fc2 0x295c3068a4914a6) (w 0x15cc06780470c02 0x3b40e481cd0732 0x45402a841d033a 0x23c02487890c42)) (q (w 0x1adc06284a30126 0xcdc19d8bf10252 0x333c19e83331ae2 0x360a024c02f0c06) (w 0x32ac09c8625129a 0x2c9c588805599a2 0x19dc0f1871d03fa 0x12418f814f029a)))) (q (q (q (w 0x23e0178603199e 0x24e08281f905d5 0x32c27a82391199 0x2fc461888050c2a) (w 0xc743c481050126 0x53c0a686770296 0x5dc0ea4093863e 0x13d426a8be119a2)) (q (w 0x30c41128615009e 0x32ac18e862517e2 0x1240498d83063e 0x316667802f0c06) (w 0x7e438e8da300a9 0xc743c480c503be 0xc7c0a7814d0cee 0x180c024808f0126))) (q (q (w 0x32ac60c8ccf005e 0x124312831f0272 0x154012408f999e 0x1560248ccf021a) (w 0xe7a049c4f5190d 0x7e40f940c5834e 0x33e56880c48197 0x3342049c03d0126)) (q (w 0x32c5f88093129a 0x15401281391956 0x180c3c486251b06 0x23c1568049005e) (w 0x946674055999e 0x13d456840ed8092 0x5545f8820104ba 0x1e2401e80cb03e6)))))) (q (q (q (q (q (w 0x180c0828005055a 0x23c02a8049005e 0x24c5f8403d999e 0x414076803d0b12) (w 0xbc301878900aa 0x333c04782ad0092 0x19dc0a78024807b 0x333c04782b7007a)) (q (w 0xf6024802f0c06 0x16845f8814f195d 0x96410580251ac6 0xffc28c837301f6) (w 0x1e2466780a103e6 0x96024802f0c06 0x13bc405814b0da9 0x6046558889030e))) (q (q (w 0x333c0128d71007a 0x9601786030f12 0x14b423b84b91809 0x1d2425d82d0807b) (w 0x52c36a8139004a 0x333c655802f0c06 0x2d0421c85ba80ab 0x126c1d88954811f)) (q (w 0x115c5b080808127 0x23c0df81070126 0x9402a89ab0a56 0x53c33b814b06c6) (w 0xf46678615029a 0x180c3c480490c26 0x19ec6684055805e 0x943a48055011f)))) (q (q (q (w 0x52c36a81870272 0x333c655802f0c06 0x94047874880ab 0x52c36a81870272) (w 0xbc3018ccf1956 0x16646ca804e811f 0x1d243128ae70127 0x1e2422b839f004a)) (q (w 0x31cc1cb802f0c06 0x5340a786770b2e 0x185465586d5030e 0x180c667814b0092) (w 0x94040808f005e 0x23e66780490c2a 0x2f405d80390385 0x3b63128962817b))) (q (q (w 0x1a5c04e82570179 0x1c742cf8c7301da 0x23c2c883f3063a 0x184c1238abf00aa) (w 0xd8c01280490c2a 0x5340a786770272 0x180c0a586d5030e 0x1566678cab005e)) (q (w 0x1adc01583ad114d 0x1e2407780f501fa 0x233426a81790e92 0x61c02a84f5011f) (w 0x53c65586d50cee 0x189409c814d0296 0xbc3018789199e 0xea45284055804a))))) (q (q (q (q (w 0x127c0038005075a 0x1f4c049409d919a 0x189420f87bf013a 0x1e2427a80250e92) (w 0x1b5427787af0342 0x31cc017860309f2 0x1402a800714a2 0x68427286190a3a)) (q (w 0x13e436a84ef0f5e 0x24a04ec02f0c06 0x180c01287490c4a 0x2740838647005e) (w 0x139402a8c7314a2 0x1b5427787af0342 0x14017860309f2 0x2044604093800e))) (q (q (w 0x13d42cb809d863e 0x1540128ccf000e 0x322a049c0930092 0x225431d81d70462) (w 0x1efc6c2826d03de 0xbdc2cb859b1956 0x1e1c38a87b505f6 0x12402a80250e92)) (q (w 0x333c2e586770186 0x13c01786030126 0x6841b640ed8c4a 0x13e436a84ef0f5e) (w 0x456312802f0c06 0x45413685970f7d 0x1894027802f0c06 0x272076c59f01da)))) (q (q (q (w 0x13d42cb8be1125e 0x165c510809c822b 0x333c076859f022a 0x13d40248055004a) (w 0xc7c592867681db 0x3b429181158cc2 0x12401280550126 0x48e667802f0c06)) (q (w 0x333c0248055063d 0x272c53287328253 0x78c59b83fd142e 0x19dc09482c3157e) (w 0x24c07681150246 0x180c3c48ccf09ea 0x1540128049005e 0xc7c06d82d68127))) (q (q (w 0x333c02a809309be 0x137a02ac0250092 0x8b2049c31f0652 0x30c4049814f178e) (w 0x24e38285a70476 0x167c34b896318e5 0x4e414081811956 0xc7c38e8b4f06ea)) (q (w 0x23bc04981e3059e 0x1dc401280490c4a 0x333c017860300aa 0x13d43c4808e8127) (w 0x940a6814f0cee 0x32ac0c481390c4a 0x1ebc27c86d5199e 0xbc301809309de))))))))) (q (q (q (q (q (q (q (q (w 0xacc28c809c811f 0x94024808f063e 0x13d466780550ee2 0x27601786030126) (w 0xf842cb803b0a4d 0xc7c161800d1626 0x942d3809309ea 0x1543b88049013a)) (q (w 0x23c667802f0c06 0xbe0a78676804b 0x122201dc4a30911 0x118440740498c42) (w 0x218c4fc867880ab 0x2bd2047c0251806 0xcf452040939af6 0x1b8c0c2868a813b))) (q (q (w 0xdd2076c8790d8e 0x278418241158302 0x4a66a780188247 0x104a0bbc5190031) (w 0x18c449e419d800e 0x69e1ae87e48343 0x36ea059c62f0165 0x366445d41c584c2)) (q (w 0x73613088ac8393 0x16020eac3f71b35 0xe6457341eb90f6 0x7f6006826683ef) (w 0x132114c18d1ba9 0x1f8c220404d83be 0x91e6cc89988473 0x93a126cd9916e1)))) (q (q (q (w 0x33c467a425786c2 0x97e1af817884bb 0x80a133c3611b95 0x67c64442038ad2) (w 0xa863188902833f 0x20c2155c39b0891 0x23346e242ad9b32 0xd8c00c836a856f)) (q (w 0x158451585fe8587 0x15ac0fd859b05e6 0x1860308238859b 0x14211cc39d0555) (w 0xd8400e40518212 0xaae25d8bca803b 0x22ba168c4c11795 0x181c3a842d78b3a))) (q (q (w 0x13542ea42e18f0e 0xbae199831f11de 0x213a024c0fd0091 0x175422a80490946) (w 0x946738cdd0bb6 0xcdc5dc4049811e 0x213c01242f78676 0x184c1fb8b2e85f7)) (q (w 0x15ac2b482f7073e 0x11b460183198bb6 0xe2443182fb0cf2 0x944078049004a) (w 0xbde17b86128093 0xaa17dc08704ad 0x94047804900aa 0x23e0da852c80ab))))) (q (q (q (q (w 0x18ca18fc0890389 0x3dc133432981de 0x30740448b0886ab 0x2d8c0f381f286bb) (w 0x13c132827104a2 0x187c1a28b8106e6 0xd7e2a181df03c6 0x108c5c18a1f0cf9)) (q (w 0x21ac0c0861f0142 0x26e414b4369837a 0xccc6838bd90416 0x1ba1b5c1f3169e) (w 0xda4287406f83c2 0x96414b43698142 0xdb60f98b4f0416 0x2841ff8ba90a1d))) (q (q (w 0x6dc12d43978c5e 0x187c0c08369072e 0x3ca12dc4810c5e 0xde4610827100de) (w 0x3ce2a1825b0fc6 0x7d4027425b86be 0xda60c08dbe86bf 0xe5e2b58c031921)) (q (w 0xe761b58b090de2 0xe5c35a80f706d1 0x3de240839d06d6 0x21ac3d6836d072d) (w 0x3de2e6862f01ee 0xa343d68b4f072d 0x18bc2e680f7037a 0x134453e861681ef)))) (q (q (q (w 0xda60de81b718a6 0x15a41b4859d18b5 0xa7c28b834114e2 0x120407b81e10bca) (w 0x1be1cb806e81ef 0xde41b4cc210b9a 0x96c07b87e306db 0x187c56581f281ef)) (q (w 0x28f41328b2f16a2 0xd145c08373009e 0x77c0f1861f01d2 0x9045db40f781ee) (w 0xe761a28b4f04b7 0xf0c0ba436b86d6 0xba41138a8a82eb 0x5d424f81c9001e))) (q (q (w 0x17ec2ff8a7f041e 0x3261b584b90192 0x7260f980ad0382 0x3260f981bd0191) (w 0xa341408b851829 0x3243498b4f01d2 0x46a064c62f0392 0x2034260820b0ffe)) (q (w 0x21ac3cf8b4f0212 0x32631780c903e6 0x18bc3ac81c50dd9 0x54c07b80c90302) (w 0x2e042ab8b628393 0x213c10988c50b9a 0x89e25c85ff0a2e 0x9040278b2f16a1)))))) (q (q (q (q (q (w 0x99430f81e31702 0x1d5c0e286ea8483 0x3dc0648181044e 0x1682174c1c902a6) (w 0x14124822f04c6 0x231406985db043a 0x2841ff82ed05e6 0xd145cb85cd072e)) (q (w 0x32ec375421d86e6 0x13c2ff84b90d22 0x8740f381f5041e 0xdcc5cb83450b9a) (w 0x3dc064861f05d2 0x3260e481bd02a6 0x3de1bc843d06d1 0x32606481538fc6))) (q (q (w 0x2e040748ae1009d 0x2b8c1af41c98142 0x2841ff81bd043a 0x9a4416424980de) (w 0x1e7c37680970e5a 0x187c05082490f02 0x17943c0884285d3 0x145c14f83cd0682)) (q (w 0x187c0e482e90b9a 0x1bac044869086bf 0x2e5c1af81bd044e 0x2840e482e90b9a) (w 0x89e31780f70c3e 0x29c421685251545 0x2b8c1ae804f0a2e 0x2841ff81bd0492)))) (q (q (q (w 0x19e4694882c8493 0x2e5c2ce85cd05d3 0x1cb434981b70502 0xd7605080970112) (w 0x1bb2174c39705d1 0x187c0e4824906ba 0x18bc113848101ee 0x30fc6ab8b8481ef)) (q (w 0xccc0e4820b1776 0x32407b81f3169e 0x10d43d840c98c3e 0x2734045869881ef) (w 0x2645a7804f170a 0x22437a408b8142 0x9a417442278142 0xa045cb85cd105a))) (q (q (w 0x6dc37a8097009e 0x22c113869901d2 0x187c05080f70a2a 0x9a4268408b8f1a) (w 0x2a841798125079a 0x7d433c884f1806 0x2e042e68397105a 0x2841ff85a081ef)) (q (w 0x1e3407b8227872e 0xdca124c0c90b9a 0x22c12483450482 0xf3442142418192) (w 0x179414f85170682 0x33cc064878d0482 0x13a120c0c90142 0x2645a781e7116e))))) (q (q (q (q (w 0x187c045824103e6 0x9d4142408b8192 0x54a04cc61f04ca 0x2eac62d408b8116) (w 0x12e436740c98bca 0x83c36985ff01e6 0x19fc04485cd03f6 0x6d406486bd0142)) (q (w 0x3ce0a981bd0116 0x2e041b98cc1009d 0x6d435e80f3068a 0x79c045861f0142) (w 0x2642e640f382a6 0xdcc04480998416 0x3241a386930dda 0x18bc07986d1151a))) (q (q (w 0x3ce0f3808b0142 0x3241a3809906e5 0x6c437a86990112 0x79c0a980f30dae) (w 0x2cba04cc08b0142 0x3a44628373147a 0x78c0ef83451702 0x89c2e640c983e6)) (q (w 0x3ce0f980c901d3 0x128c368850b0dad 0x2840798517006a 0x3241b681810116) (w 0x29c201ac09903e6 0x282a0a9c1e10b3a 0x231407bc0f70bb6 0x3241b6803502a6)))) (q (q (q (w 0x1af201ac09903e6 0x19fc1b68181055e 0x28432b80c90986 0x3bc0f982ed0116) (w 0xd601a809905e6 0xd62045c5ed13cd 0x3440f840998b3a 0x7e413c87e70e4e)) (q (w 0x17fc25c886b0992 0xdcc1a285cd041e 0x77e5a7821d172e 0x223c6c080d703e1) (w 0x7e426481df05de 0x350c10781f50bfe 0x2d3c1a2821d0b9a 0x2d8a0efc373172e))) (q (q (w 0x1bc53885cd1702 0x96c2e641f184e2 0xccc5a2820b0bca 0x77e0ef81f103e6) (w 0x1494107c5570bfd 0x7fc0de8a3d0c2a 0x7cc3f183330416 0x26466941ff83be)) (q (w 0x9940ef83ff037a 0x26605081ff10ea 0x80404c80611435 0x7fc03781df03ce) (w 0x324261829680c3 0x7fc037806105da 0x2e040a985cc80c3 0x7fc03780610133))))))) (q (q (q (q (q (q (w 0xd141cb85cc80c3 0x1841b98b97169e 0xd14074406183be 0x3265a78b9706e6) (w 0x173406480f71059 0xde45cb8b4f068a 0x262064c06106e6 0x262a04cc0c900de)) (q (w 0x7c42f2829f0682 0x21d40ac87810192 0x3a603080350132 0x3cc0f381c904a1) (w 0x1d6413080e90b9a 0x1bc04c887502b2 0x3241328061006a 0x2e14662829080df))) (q (q (w 0x3240f9820b04b2 0x56437d409980de 0xd410080991052 0x9645c28cc5156a) (w 0x3240f9820b00c2 0x9642d0806f0666 0xffc064806f03e6 0x9d459e40358142)) (q (w 0x1be5ba8b4480c3 0x1baa01ac5190069 0xc3a04cc6f10bda 0x81c35a40a18bda) (w 0x17742a840c98f2e 0x341469186b281d3 0x3de551811281e7 0x54e3e48ae304ad)))) (q (q (q (w 0x56623282bd0bad 0x726003800d0149 0x44a0efc0f517c9 0x218c6388933048a) (w 0x7fe01a8b0e83e3 0x17bc3ad4207860a 0x914499421d8e72 0x8a4359422798e2)) (q (w 0x9160818d6e8483 0x1d12124c7d317d5 0x159437642418482 0x96e20f840484b3) (w 0x9a637a80970f35 0x2eca142c5e11695 0x2bcc55e42918b06 0xaf61ef8d5a855f))) (q (q (w 0xba63a380fd0de1 0xd6639c86050e99 0x295a1aeca5b03b5 0x29a42ff4047808e) (w 0x7a401a802a86bf 0x176c50588cc83d3 0x19e41884369804a 0x213a188c02500aa)) (q (w 0x941b48c03079a 0x1dcc20f876686d3 0x56c2218ca486d7 0x33641a682bd02ae) (w 0x158c15f896d006a 0x300c69584e1154a 0x29a464c8d4d07da 0x31c426784c7099a))))) (q (q (q (q (w 0x44c2fd89330b06 0xda411380551546 0x55e01285db1416 0xd427081cb1a1d) (w 0xc441f683f31a52 0x15c42b58a290cf2 0x31c44998c03079a 0x2a8c08985fb1426)) (q (w 0x282c1b4822700aa 0x55e0ab80250bb6 0x121c5788b3105d1 0x56e24389af0912) (w 0x14ca0e5c14b0a7d 0x18b2174c1ed088a 0x37c0464311804a 0xd3607085b0811b))) (q (q (w 0x8e65a084470471 0x140c14589271045 0x242421c823886d3 0x265211cc9f30c9e) (w 0x11c418436d8682 0x13ec28181e112be 0x26ac2c9404789fe 0xe8e2778ab2872f)) (q (w 0x1d921d6cb9b03c9 0x1a1a1d8c6cb030e 0x1b5a1e1c73b0322 0xd721e6c6f5030e) (w 0x53c11b8a290fbe 0x281420085e31082 0x8ec1908ab50b1a 0x8de277833b0c2a)))) (q (q (q (w 0xcec11b812717a9 0x9415a8054824f 0x8ee1de85ac846f 0x1d121aecb330e91) (w 0x11844d643bd99f6 0x213c3ef8c5287b7 0x2e7a10fc5db043e 0x64437a4215842a)) (q (w 0x1b7a1f0c7730d32 0x166c3b743c38786 0xd43b480350bda 0xffc0ae831087d3) (w 0xff601a83e90032 0x5740e78d6d0c59 0xff401a801907fe 0xffc08543e987d2))) (q (q (w 0xd408543fd806a 0x73c2cd8897004a 0x21c37a410b87fe 0x41417944018d32) (w 0x2d14167805a880b 0x8040fc859705de 0x167c0858105080a 0x42c0ab83fc80b7)) (q (w 0xb3e25c847a83f3 0x1a54474816f1b8d 0x88413684ef05f6 0x6943ad859f009e) (w 0x5742f6809911ae 0xfa431681e907fe 0xd400c859b0016 0x42c0ab83ff02ba)))))) (q (q (q (q (q (w 0x73a0b7c597059e 0x1bc17741a587fe 0x166c086891705e6 0x13d430a406f8b2e) (w 0x2f6453285910676 0x2c08581f308f6 0x26cc62981f08217 0x7e444b85db1a52)) (q (w 0x19e4085806f00b6 0xf4a02dc16f0b36 0x92037c3a90082 0x62085c157034a) (w 0x2a0c24f416f99ae 0x209c0c38674834b 0x37e06f829a83f3 0xa6e2978c6d0a59))) (q (q (w 0x20bc24c84091739 0xb3e26d84b91342 0xbee20d89a1065d 0x14c21d4c679163d) (w 0x11841d443e98972 0xff631182468753 0x1e141838a130751 0x7c16c85f10056)) (q (w 0x12621d4c5ef0bd6 0x3a6532839f01d2 0x8e2202c4a31171 0x12bc3a642398366) (w 0xb4204c305006a 0x15f2205c025005b 0x3d4133441191a2 0xd4208874c8827)))) (q (q (q (w 0x1aea208c26f010e 0x1d3420bc1bb03be 0x25ba212c181006a 0x10943d984e307aa) (w 0x1bdc39b84110f3a 0xf5634d80db01ae 0x102400f81290621 0xc4420b87b28623)) (q (w 0x1bdc01a874d0f3a 0xf543e185970302 0xa241bc43d58e6e 0x1aea144c4110f86) (w 0x6140c586d9130a 0xd40ef874c8823 0x8461088378882f 0x4b409883cf1501))) (q (q (w 0x104420b86bb079f 0x1a6c1ea82890f3a 0x34c00386f70e6e 0x242144c0cd0566) (w 0x14a048c1b719f2 0x7c171405399f2 0x298a171c0f50812 0x1394190851b0c1a)) (q (w 0x75c11884df045a 0x1e3c38d817d0c76 0x4a439b84090f6e 0x1d3435d80f50f66) (w 0xb8c17c82ff006a 0x1aec0298181037a 0x36c06682890122 0x30c06b80d30566))))) (q (q (q (q (w 0xa6401a874d001a 0x15ec3d940538dee 0xb40be8129010e 0x3d41ba8181004a) (w 0x1bdc3a687370812 0xb601a8053148a 0x1aec4ca83110f65 0xd40298a45005a)) (q (w 0xdd45cd8cf6805b 0x23443a64053836e 0x16543de4091806a 0x99437b80870122) (w 0x14c34d833306e6 0x86418e40918e6e 0xccc04887c30256 0x1cdc029869b0dee))) (q (q (w 0x25443ef402d805a 0x104c34d40538a5a 0xccc1ba81bd0dee 0x1d3420581290f66) (w 0x1cdc01686bb006a 0x18d43d9402d806e 0x1eca048c7910252 0x21c40040c3837a)) (q (w 0xd144368b00819b 0x75e4ca84cd06da 0x1f7a116c1c50db1 0x14b430784b903aa) (w 0x1ecc3c884ef007a 0x8b437b42318622 0x8c40de81b512f6 0xffc18887b3006e)))) (q (q (q (w 0xb601687610e6e 0x1d3439b84090199 0xde37b8037006a 0x18b409480c30121) (w 0x1a6c0128409003e 0xde016879d006e 0x102c094898f0f65 0x1e743c880370d76)) (q (w 0x293c341402d805a 0x32fc6e184e2806f 0x30e00c840a8123 0x28d430a402d805a) (w 0x71c07d85a68253 0xd40e3c3330b32 0x7c01280c7005a 0x16743de422d8812))) (q (q (w 0xfe2118c543005a 0x2d0a144c409003e 0x9ec13a8b010682 0x1e442de82890eea) (w 0x1d82016c025005a 0x1b6437b86bb19fa 0x1aec07a8b4f04eb 0x1ecc0da81bb0dee)) (q (w 0xb41bc802d0622 0x94204801f018e 0x1ecc2da840a805b 0x20c429542898622) (w 0xb418887b30f22 0xc4421887b285c7 0x1f7c1498bc285f3 0x8c43c881bd0972)))))))) (q (q (q (q (q (w 0xbe429782e30512 0x31c18887b3005a 0x7e0128409003e 0x1bdc07a822d04e9) (w 0x640eb86bb036a 0x24a418887b30816 0x7e18887b3003e 0x7c3a680350185)) (q (w 0xd42ce8722803f 0x30e1368d46805b 0x12bc35280350609 0x7360f781cc818f) (w 0x14ac5b0845907f9 0x115c1fe41d791da 0x12e435689a116c2 0x8b453582ac845b))) (q (q (w 0x8b62ca85970972 0x7a118c457056d 0x25fc0cc4275920a 0xdc2144c4b90302) (w 0x1a8a15bc01f0032 0x9cc34f859d1836 0x1adc354822d0d72 0xb8e35682390cfa)) (q (w 0xb8c34e83270541 0xadc2f386b50512 0x1aa4063822d0d72 0x213a15bc6a7003e) (w 0x8c215bc2b70972 0x11c451342318d5a 0x25c027859d07fa 0x111421f86af0462)))) (q (q (q (w 0x8b435684391682 0x14ac20d869f018e 0x239a118c4b909de 0x6fc20d881d067a) (w 0x8c4295852d0cfa 0xadc27786a90032 0x8c625c822d0d72 0x1c1442789ab0101)) (q (w 0x8b425c84ef006a 0x1f6c4b840818462 0x339434f42b78112 0x6040de869d0cfa) (w 0x31c25c852d011e 0x20435382310d5e 0x31e1f88d9e811f 0x31c171ca6d1061))) (q (q (w 0x8c425c86ad011e 0xc7c34f408f845a 0x6040de869d0cfa 0x1abc04785310ba2) (w 0x1a9c11884b90d5a 0x1cc466440818102 0x18b2040c6ad0102 0xd8c13f408f996a)) (q (w 0xbe668086b2845b 0x7a17fc4f91011 0x146435c4311885e 0x454354431f8c5e) (w 0x34445f7411585f2 0x1aa408a8343067e 0x1acc682887d05f2 0x1a1c0448740822b))))) (q (q (q (q (w 0x3c619980f085f3 0x13544a943218b32 0x173c477436398e2 0xd8c490436d89aa) (w 0xccc46c8321044a 0x1d120e3c035038e 0x1aca190c74b0c5e 0x19ec14e431f863e)) (q (w 0x8d41b943638642 0x8d6199803506a6 0x5ea1a9c5db1009 0x17da1eac67b1292) (w 0x13942798319127e 0x176c33c83631416 0x1464638836d12a6 0x6041ce89210272))) (q (q (w 0x8d41a9831d0fc6 0xef401a802b0666 0x1f8c49081810272 0xac11a839d06a6) (w 0x14640788235806a 0xa342778b5281e3 0xdd411a8c3f169e 0x8d459b85e50666)) (q (w 0x2afa18cc5190666 0x71c38e4353974e 0x169c1a982350666 0x3c418c88ef0552) (w 0x8d40e38333006a 0x178415a82ea81e3 0x1bd45ad8720856b 0x1a4c043825485d7)))) (q (q (q (w 0xf5417542559582 0xccc1ba8181006a 0x6ec01a89890056 0x6dc14b82130272) (w 0x2d3c0e3833306ea 0x2ba14bc23501e2 0x16cc61f871d0636 0x2d3c14b8333051e)) (q (w 0xb9a057c1c7046a 0x18cc571859b1522 0xa3e34385f101fa 0x99c07e812b0e95) (w 0x2b8a133c035051e 0x1b7c12781a71072 0x994027803504ce 0x216414c8a3f0432))) (q (q (w 0xb7415a841c84cf 0x6dc0578a3f04ce 0x26245a783750302 0xccc0e3823501e2) (w 0x1c3a057c0350056 0x21d428c8ce90c5e 0xafc06b87fc81e3 0x71e02a84ef1546)) (w 0x4f40c0853f0da9 0x1e240bf817d0272 0x1e641b3869682ff 0x8d63c48097010e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,8486204891527316242454),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,1572993),(13,727939572995843260595935985704),(14,1012658830855564870146263875615),(15,1982578),(16,515043509127709532471063355532),(18,1982587),(21,14362787926),(22,127005874454574),(23,842258352268427370),(25,102816619585687),(26,1581239),(27,8117261008903734943758),(29,977345996164579350),(30,1103514964714029216),(35,8302030235350917709977),(36,11946385495),(38,53199119357152700186869899),(39,11677450286),(40,1080990368836018329),(41,8302025731752900952209),(42,1458299),(45,13893034119),(48,878308042290372783),(50,118211795763354),(55,70125667467950870095929479),(56,65590719657141344337510539),(60,549504033309073455),(62,16107708597),(63,544755278406032920444406988938),(64,123709487775768),(65,12885426239),(69,569517102465515749647137300512),(70,8301971688555157856401),(71,8486466144290800091198),(72,63471557364638282770800654),(73,1008921778138071073),(74,2287607951916737445905),(76,126458199466014),(78,12550815901),(79,117659958960234),(80,69520318826149255135592495),(83,113261375783055),(84,117659959230615),(87,14362878139),(88,100066296062006),(89,508960090381090833),(90,123708011520153),(94,4543774792309250191215954465226887),(96,1085491218274820249),(97,34156102363165156679475231),(98,7933054826979316392071),(99,1080985420631228560),(100,569514683359254693258908262431),(101,102816619503751),(102,18740379557561637011660817),(103,544758604870664896220690227335),(110,64383048328715367900954771),(111,8302007717352176820369),(113,134156526256305),(116,73450766905740158473666754),(117,8117513191789357686798),(118,105563586428961),(120,8265010642016221012011),(121,1008892088638775327),(123,120958292951208),(125,16107667637),(127,355825057190502431),(133,13893034107),(137,98968060395688),(138,123155503128600),(141,8855486620552029077654),(142,4169401058206027358240),(145,1974335),(147,123707608981677),(148,990905181343809707),(149,508932599234945041),(157,16107872450),(159,64987585156130857062449302),(169,72543150100206415264432159),(170,7158178974346683531402),(171,1523835),(172,1094498968694907027),(173,69520835506119555154632786),(174,639039),(175,133603213631635),(176,1843413),(179,1035946125956661367),(183,8657961066),(186,131957033328807),(187,1974401),(188,279240771163602966),(189,279240771163602958),(190,279240771163570190),(191,68005988342322132072710158),(203,85772108693537),(204,105563586494497),(206,1035946125621125267),(207,7600923311622351831078),(208,508942496047685664),(210,69521204589650608743833750),(211,463901001410535466),(212,123158188392481),(213,65289410557456870878118033),(226,265729972281516046),(227,123707541864571),(228,113259563843727),(229,1013416581336924317),(230,3948067134974747598862),(231,133603213631566),(232,873792345753075846),(233,873796743799586950),(234,133056813514957),(235,601711705359842299792078856386),(236,873791246241448070),(237,873793445264703622),(238,873797843311214726),(239,2914833287466285522969),(242,107214464712872),(244,14362820694),(245,14765670539),(246,1013424278388080797),(248,1094498969030394024),(249,12550856870),(251,118210990121095),(252,58034195383254618657267743),(254,113262248255635),(255,12953534527),(257,1049449226378297518),(258,1035927981531652230),(259,1523775),(260,1621361293842251815),(262,126455515504777),(263,15503917223),(264,106114214789257),(266,128102769434758),(269,8302025739450220822681),(270,1035930181091385402),(271,1094496219848868034),(273,8188166211),(275,16309256365),(276,292764214429425678),(277,102266259734699),(278,67078128672815),(279,102266125508746),(280,1013428126544494616),(281,508950193299922958),(282,8301904086174651375631),(283,12550840443),(284,1013428126678753425),(285,4722875438561174822960),(288,67706561197861988341112846),(289,134156257697933),(290,7932807100959110078600),(291,8486475169637500305608),(292,532375879267571227156150378632),(294,8597218685024632193230),(298,4868347825001033473641364408623135),(299,216198623455862798),(300,1008919572671488015),(301,508960089508986894),(302,8855401027965893673072),(303,247715573772009494),(304,516155),(308,1080977167783157775),(312,133606770786481),(314,118211057238130),(316,117657945956491),(319,105561304514607),(322,133605428207773),(324,1013428126544494625),(325,123709554925713),(328,8744265651027836411951),(329,133055269953741),(333,8302025738899793641625),(334,131956428775454),(335,1900725),(336,8522904704549994856480),(337,1085491219483205826),(339,1908963),(340,14765482165),(341,1094498418938814599),(342,1013431426690506952),(343,8265010639266032779297),(347,534855079685923435325660848145),(349,1094498968694874259),(350,113812876533899),(351,837769598330101906),(352,1089973376620331187),(353,292768064666468384),(354,1089973376486105234),(355,123158188458017),(356,14497112150),(358,127008761110697),(359,123709823836370),(360,133605092434055),(363,1040434330206421130),(368,12483256387),(369,8302030247447223607441),(372,1013416579524960401),(379,1099003118413635752),(380,7600878292668978028559),(381,8855428065509931876433),(383,869282699550081164),(384,576527829425643582),(386,1572927),(388,304567404733485990960005644319),(389,12953321629),(390,549472143847866410),(391,8486367044206531674159),(392,124259243802738),(393,70376462540859),(394,963884132261257331),(399,1008912429604675608),(400,1080987068086100022),(404,680069384403935246),(405,73753367300031638767517890),(406,123708078497937),(407,1080987069696835665),(422,56826413324833400894414988),(423,869282699550007326),(426,3209945155602215018513),(427,4353697344013394558998),(428,1089973376619864118),(429,8892344074953217540253),(430,1035927977571672118),(431,127557040619673),(434,1089998668676251814),(436,74055008405070193599160465),(437,8855365002463449587776),(440,70376663965755),(457,990907380769865931),(459,1080994217798074540),(465,15100944557),(466,968389930576674995),(468,126451823632439),(470,7195099482442398113937),(471,1040450275608486038),(472,878307490922766367),(474,963883583378350214),(475,1035941177416278150),(476,1035945575462789254),(477,8966135548799832473746),(481,864791193677381665),(482,905332936777318548),(486,1080949679992610849),(487,58336574443642661029150854),(488,102815948423322),(491,1486246156249423882),(493,133605092352135),(496,1080969473349779489),(499,107212048482320),(500,123709488234656),(501,127558449987778),(506,70376932425806),(510,8486475169637500330190),(512,1080943082922696719),(513,8892375600152085921968),(514,977343248056188945),(515,355825057190371342),(518,14094540954),(519,1094506665611845811),(522,133605428469966),(528,12885901430),(531,14362001441),(538,8855450571410420662287),(539,995348849868939296),(551,1080987069898670224),(552,1089941486755831870),(573,972895730905047175),(574,133606770442417),(578,4390716941745265041422),(579,531473140380483654),(581,918831641232777354),(583,531472590289027094),(584,133605831139509),(594,1080967826968477808),(595,2398355969803246813198),(597,102816619495563),(599,516151),(600,1013426478418354370),(602,118211795427475),(619,8154397743114857177230),(620,8855405529915917942896),(629,6641602578033477296143),(638,7564079388915934544008),(640,355820107844632593),(642,121509458231453),(644,391843406298734606),(645,508960090113040416),(646,436881601528569878),(648,8966158070098450612428),(649,117659959230487),(651,1769653),(652,1974465),(653,576514084792107040),(654,576514084792041504),(655,576514084523606048),(666,851243555451494426),(667,13557522589),(668,1013430876867133593),(669,16242229475),(670,1982691),(675,8966135551548611543186),(678,4353895526037841174575),(682,3407841001077535926276414782881841),(691,16175128792),(694,69823436013043914066174088),(699,133606837739720),(711,824242854582894678),(723,8929070911221921120426),(727,66800678679076634308558996),(734,15906513073),(739,7785075503138941591602),(740,977343248056573984),(744,1013424278388351133),(761,508942496047554577),(766,4543735173391551892811294102880392),(782,123709823836320),(789,8966131046850814869698),(790,70376932425790),(793,211686776753012750),(794,123708951249056),(795,6604465837232600956950),(799,8855365002466603425834),(804,14499591248083033849922),(806,120960171851915),(808,3350823),(811,15101075613),(812,80273610948675),(813,80273610948638),(814,1035908187906162790),(822,1013430876330533009),(825,1080944184179867760),(826,702641815480746012),(828,1884387),(829,391843406298734618),(833,508960089509019662),(834,1013429227197423810),(848,684627416971264024),(877,391845605254864921),(892,15503917225),(894,819735405792378934),(895,837768498281513018),(896,133603750527158),(897,3579024168757156331537),(899,927821796849270862),(908,133606300901530),(910,846779546229653676),(919,7969754636150751019153),(920,123709085573314),(994,133605160050886),(996,1080969473349263407),(997,508960089509019718),(998,121510599205058),(1000,783720353071489158),(1001,977399330331181209),(1004,292751570045681678),(1006,119311240405195),(1007,123709622419650),(1008,954878033860771985),(1009,12953542816),(1012,508942495779250208),(1013,8855301932278463569979),(1017,117655731068958),(1018,837765191424000014),(1020,8965991420966902775942),(1025,7121280982050149761170),(1026,16375980203),(1030,15571017881),(1034,963850593868234838),(1035,4722659249834732945440),(1036,16174645278),(1037,132504104542368),(1040,247715023881977881),(1043,864771402066083904),(1044,1008886590141939808),(1046,1089973376687399081),(1048,123709890822338),(1049,13893214362),(1051,4722659249284238778385),(1054,107214867234971),(1056,1802435),(1058,1040432131183337622),(1060,16376324249),(1063,1990872),(1064,1008923974476578905),(1065,4501275802401184669725),(1068,106115422896282),(1069,118761685704851),(1070,14430003350),(1071,1089988770453708864),(1072,133605764030677),(1073,16309305522),(1075,16309354712),(1080,954879131560116373),(1082,12483674158),(1086,123155504037921),(1087,8486340029205837258813),(1091,950361788171845811),(1095,599232499111764944048062873734),(1097,7563885732483294199948),(1099,133056343752823),(1100,1035930179346415643),(1103,8264988119618695200826),(1104,360331405596942367),(1106,972895731307823254),(1111,842270998531358858),(1116,508960090112655377),(1118,1712329),(1119,4169256924873861890073),(1125,1859783),(1126,14832697538),(1127,115462278545602),(1128,463901001410535438),(1129,1085491220019953824),(1130,123158188081185),(1131,1080990368768385136),(1132,1859759),(1141,1597594),(1142,1085491220020134095),(1145,8744666513181148037259),(1146,599232499111764944048062873743),(1147,118211594215559),(1150,7084387452663326171179),(1155,8966158069546815512711),(1156,1013429227600052418),(1157,7933054828629255053506),(1159,73753330298441155359375516),(1160,1035945572509343772),(1161,123709555318944),(1163,968389382498336903),(1167,1094477526070542490),(1169,12953428128),(1171,123709823721632),(1173,15839494205),(1177,16309387484),(1179,680079280008585230),(1181,133605160050838),(1184,1040449725516693654),(1185,16309223605),(1186,553978492321464352),(1187,16376406204),(1188,6715398548333900587023),(1189,851278746333962378),(1190,3210012709596625584153),(1191,1094498968359362743),(1192,1013430876196315281),(1193,16309305554),(1195,133603683434653),(1198,106115489833113),(1201,2914864804417272758289),(1203,1089994267609227360),(1204,1040449725315375251),(1205,133605830910135),(1208,2914864804417272725521),(1210,73450582312183234219262006),(1211,106114214789265),(1216,8486470663288825241750),(1219,5903647236803349586055),(1220,12215238719),(1223,1013423728632537241),(1224,58639839069354977142194310),(1226,123708011675801),(1227,644062579161038879),(1232,123709823836368),(1235,15906521293),(1236,14497259731),(1240,133605830877331),(1245,133606502105282),(1246,1080992019110232231),(1249,1013428127618629826),(1251,878307482668359705),(1252,16376307865),(1253,115462278439051),(1255,106115422896285),(1256,1040450275608510671),(1259,508960090381475872),(1261,3578947591070816616470),(1263,576527828351696951),(1265,1094507216106168533),(1267,69521130672060028032958496),(1268,851282596369686674),(1271,127005875183751),(1273,123708816728209),(1279,70376932425787),(1280,133605764030669),(1281,1040449725516931207),(1285,16376553667),(1287,576523981403381822),(1289,133605227159746),(1291,1089988771125354635),(1292,481918149437243418),(1293,8855306445777454497936),(1294,8597155608787634299030),(1295,3210012709596625575950),(1298,4501523500931586908202),(1299,134156526518476),(1300,1080984870539821250),(1302,129756063924418),(1304,972895730301067417),(1307,819738705199775883),(1308,869298643206905995),(1311,106115422830746),(1313,1040450275608019079),(1316,1089992070465749194),(1319,14765211723),(1320,8929188015255713890442),(1321,8929215041255417430220),(1324,576523981403512894),(1328,127008023060630),(1330,119311441690818),(1332,119310703411353),(1333,16175005897),(1334,1013428676904624273),(1335,16376455337),(1336,131956831854760),(1337,1040450275608289433),(1338,1013416579323601041),(1347,111064097464474),(1348,7564029863616033464461),(1349,106115422896298),(1352,8486322008206566809616),(1354,1013431425616593053),(1355,1099008067021447362),(1356,123709018357920),(1358,819754099772031030),(1359,12550750365),(1361,14765433011),(1362,14765605011),(1363,115462546604170),(1365,16107610291),(1366,1008906376451637281),(1367,106115020095645),(1368,120960373448861),(1373,4501487493026295537711),(1374,123155772473377),(1375,1103514961828012178),(1376,8486511180284925698087),(1378,15503794329),(1380,8302007724501284159645),(1382,8302007727250935922848),(1383,126456051982442),(1386,1080990366620901488),(1387,118760209195168),(1388,1049465171377447046),(1389,1035947225669755014),(1393,113259361722383),(1397,864790096045736000),(1401,106115020071065),(1402,123158188490785),(1403,106114483200145),(1404,1080966175620202523),(1405,134156727894231),(1406,927847080649941007),(1412,98967590600734),(1413,819754099772031039),(1420,65289410570967669760229511),(1429,1974499),(1431,16309387452),(1434,106115422920864),(1435,134156526256300),(1436,102816485359786),(1439,102816552321087),(1440,1013426478418247825),(1442,134156526600359),(1443,120959836332171),(1444,123709890822174),(1447,12953542832),(1454,16175005865),(1456,8892344074404938547394),(1458,292759816382890001),(1461,123708011577497),(1465,106114617516192),(1466,134704335896755),(1468,118209782268039),(1469,1080981022584717456),(1471,118209782341767),(1472,12953444525),(1476,129757473153211),(1481,927841582420713487),(1482,1013431426757615810),(1484,1008925627905581208),(1485,106114214731921),(1486,120960373604556),(1488,292760367212609550),(1495,127008022913177),(1496,118209782366361),(1497,4169450602749730758703),(1498,132505916629165),(1500,124806650757288),(1501,842273747646120104),(1502,98967590600871),(1507,106115489980585),(1508,8929070908473007734847),(1509,133605160050823),(1512,102816284008587),(1516,842273747176317063),(1517,3210089279036695240729),(1520,995413729243398294),(1521,1099011914909319323),(1522,355810211233259542),(1524,133605092581515),(1527,810742502202212376),(1528,98967590600810),(1529,98967590625448),(1530,927840490828922958),(1531,8486430115490425069607),(1532,549472143847800858),(1533,100617462005907),(1534,481917598943272974),(1536,12483256435),(1537,1990888),(1540,1085484072456175761),(1544,963853886832238615),(1545,837769589873303595),(1546,1008905284121591904),(1550,810742502202146832),(1551,1035926881885814886),(1554,133605092442262),(1556,133605092892873),(1557,995357646566055968),(1566,106114483224721),(1567,869297544500707496),(1568,14832828605),(1573,126456051982423),(1575,16376422569),(1578,1013431426220572817),(1579,8302007717352176853137),(1588,792729753094307879),(1589,8302007727250063229073),(1591,1008910232930549856),(1592,16309256380),(1595,97318457401482),(1596,8302025743848804311234),(1599,15638225065),(1602,265742616665235481),(1611,846779545893945483),(1612,1094507215367864520),(1613,8117346603139205382289),(1617,134702188298408),(1618,873798942822842502),(1619,62870046285209169762017416),(1622,66800826302568819349110920),(1626,126458199982199),(1627,810742502202245148),(1628,4722659249833994739744),(1630,1080962878159519856),(1631,698092029250625550),(1633,7084391982655930638369),(1637,126456051982451),(1638,6862891410292029530143),(1645,124807523311784),(1646,12483256350),(1647,1080966173405634672),(1652,1080966172666880043),(1654,126451824091242),(1656,1080949682677350433),(1666,85772108308513),(1669,13087752348),(1673,7158178969948368552070),(1675,133603213631638),(1677,70376932425775),(1678,133602743779496),(1679,102266326073402),(1687,8855473062466562695215),(1689,1080990362393010288),(1691,1089997567486255182),(1695,133605428486346),(1696,131956832059439),(1700,680086977596620831),(1702,123157785567328),(1704,8855473083357954695207),(1705,118210050842771),(1717,1080966725309087856),(1724,7084207325725359611937),(1726,1035933474257379361),(1727,62870636635067122243977356),(1732,133605830647955),(1734,1094492919233200275),(1735,15101214874),(1740,14497276099),(1742,3947895998188437757966),(1746,120960037904523),(1748,123314123386405014953541657),(1750,1094478076094898315),(1752,990910129817370828),(1756,64684246648806721492082702),(1766,580990743364321294),(1773,2914864803867114258449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169a133c62f02dd 0x2bc07d84b9109e 0x712147c0350666 0x6d436a86f3046a) (w 0x168c147875d0302 0x86413387af02de 0x3d40bf42978032 0xd43a4861f046a)) (q (w 0x5bc2d1828f0eba 0x6410c82670f5e 0x286a0bfc6b70de6 0x1334196852d008e) (w 0x5bc2d1829702fe 0x643c482670f5e 0x3c400c40478496 0x24cc52440f18496))) (q (q (w 0x113425c87dd07e6 0x14c493852d16f6 0x146431a8a9909de 0x11c11080190ea6) (w 0x169a0b7c0190fc6 0xccc07d837708fa 0xd40b780f102ee 0x219a0b7c2190032)) (q (w 0xfdc5328be3054e 0x176c5978c711416 0x2bc51f80fb0b4e 0x86400c80350666) (w 0x1a2406686e082ff 0x3c40dd81bd0d4e 0xd430f817f1826 0x60402382210032)))) (q (q (q (w 0x9c025404782de 0x12e24d8133078a 0x62023c177008d 0x9946e640cd863e) (w 0x4ce07a808081e3 0x169c55f800d18ed 0x6401a80e301f6 0x3ec16040e388fa)) (q (w 0x6401a847d01c6 0x62071c1770496 0x38e071816f86e6 0x5fe07a80810a25) (w 0x8d610b80270769 0x21c4a483570d11 0x6401a861b0c66 0x31fc4a942678496))) (q (q (w 0xb2c160828f9806 0x38c19989e901b6 0xd140898019006a 0x38e07182cb0032) (w 0xb0406d828f0225 0xd4199834513d2 0x7a14bc2cb0032 0x175c00f42b5944a)) (q (w 0x3c602380f08583 0x7a165c4ef1081 0x18bc3ac42dd8c56 0x18bc36842eb8ebe) (w 0x3c40b743198dae 0x218c1538c0281e3 0xc34152801f054f 0x32f43178c14861b))))) (q (q (q (q (w 0xc8418682ea8637 0x38c02380350c32 0x3c4199832502ee 0x8d41b2430d8032) (w 0x94c12781e704ca 0xa9c25c84c90c3e 0x166c07180470df2 0x218c15a4235861a)) (q (w 0x8d437f8cdb153a 0x38c02380350c32 0xd041a28333064a 0x307a11ac01901e2) (w 0x1bfc54e8bf1039a 0x2a441378d50839b 0xd430f8253049e 0xad60bb80470032))) (q (q (w 0x16842fc860d0cda 0x3c40bb824b046a 0xad211ac30d0032 0x7341098379037a) (w 0xd041a28333006a 0x8d4186801901e2 0x3c429865a839b 0x1bfc65b80130012)) (q (w 0x186411a81cd0ad6 0xd1c1998325008e 0x640788341068a 0x1854149859281e3) (w 0xa9c2ff84b90a4a 0xdcc0de821315c6 0x3c40bb80e306ea 0x1b9c31a41cd8032)))) (q (q (q (w 0x21c3468634846b 0xdbc1468ae3046a 0x1b7a11ac01901e2 0x9bc04386f1034e) (w 0x99a0d3c019006a 0x1a1c34480f5054a 0x69c3408a910cfa 0x166c1538333003e)) (q (w 0x60421a81bd15c6 0x73411a837916d6 0x38c0238019006a 0x3072023c0f102ee) (w 0x640de807d09d6 0x69e02380f102ee 0x2c2404b863517e9 0x5dc00c807d03ca))) (q (q (w 0x11e0d3804701e2 0x11c00c834502dd 0x1002023c0470746 0xa7404386930c5e) (w 0xa1c146831a82df 0x4f444f41a78032 0xc6407a825f0272 0x6040db81b1019a)) (q (w 0x6401a832106ee 0x33407a83568363 0x3361758b9b054a 0x6c41a283330636) (w 0x19e45608863003e 0x38c30d82590b36 0x69c14e80350642 0x6403e80f102de)))))) (q (q (q (q (q (w 0x32f20d8c177008e 0x186c1a28333019a 0xa7400c80350642 0x3544431801f06e6) (w 0x18bc3cd859b0cf2 0x25c0b781a70362 0xd407880e3053a 0x640bb804700fa)) (q (w 0x2a6462a8052808f 0x313c68e4053837a 0x91a066c8630bb6 0xe241ca80e38972) (w 0x5be2928c4081e3 0x1bfa099c1331821 0x2fbc54e8cb7190a 0x1f432b8b81187e))) (q (q (w 0x265428c8bc7006a 0x6430f8047009e 0x1f45c0831a82ef 0x11c0278bc702ee) (w 0x1f600c85190c3e 0x187c0238b81009d 0x3ec58441778032 0x13c03e8519178e)) (q (w 0x5dc00c861f008e 0x20c401e860e80fb 0x9c454c88bd0b7a 0xdbc030831b0b3a) (w 0x11c027828304f6 0x1f41a083450c3e 0x294131403d8032 0x2ef4007800900a6)))) (q (q (q (w 0x11c027859f17e6 0xd140f2803d0c3e 0x18600c807d0682 0xb9a052c53500f9) (w 0x4e452881c918d2 0x294c1ee822f014a 0xd430d85131492 0x167c0de8333068a)) (q (w 0xde403e80b502de 0x187c023804f007a 0xa9400c806102c2 0x171c16740a5803e) (w 0x5bc30d8619014a 0x6401e837900fa 0x176c00f82a50bb2 0x14640ea8a26814b))) (q (q (w 0x12e403e816f0c1e 0xf41bc80a50bf6 0x36c4f4403d8032 0x18401e828f019a) (w 0xccc1a08345006a 0x7a01ec01900fa 0xa5c1a280cd0a6a 0x18600c807d0682)) (q (w 0xc64030813d0539 0x1f41a3803d0a32 0x1464190403d8032 0x5ea030c019006a) (w 0x5bc0b08c7905f2 0x1cfc029802b0972 0xde436f813d0302 0x187c023804f04f6))))) (q (q (q (q (w 0x1841a08345153a 0xd1c01a803d0d86 0x1a92029c01900fa 0x2dac36f80530db6) (w 0x2a74361827b00c2 0x11c0278035007a 0xd041a383450c3e 0x347a01ec01900fa)) (q (w 0x6f4344818112e2 0xde40dd86e10266 0x187c023804f04f6 0xbac1a083450dfe) (w 0xd401e87390a32 0x6600c807d0666 0x133406f403d8c5a 0x6640768181008f))) (q (q (w 0x37a030caf500a7 0xec406f407d8976 0x604076819915ea 0x29437380de814b) (w 0x2bd40cc80ed0302 0x2365a0808c814b 0x131407681810dce 0x2d60cc8af5014a)) (q (w 0x131405a83b10119 0x6640768181014a 0x64047408d95ea 0x29600c89de811f) (w 0x2d6340818d0cf9 0x2d40d181910d3d 0x165c3c2813a816b 0x181c4338450819b)))) (q (q (q (w 0x285a06dc0190f46 0xf7c06d875b10ce 0x2b6c56c87b90f2e 0x3343f08419000a) (w 0x1e5c04d83df0f0a 0x36e00c8370819b 0x37e37380970ef1 0x7a099c01907e9)) (q (w 0x1704162416188c2 0x5de158801e82df 0x7a0d1c5df003d 0x1fe400f41a78baa) (w 0x6ee2e0853c8363 0x146a0e4c0190a3d 0x176c00f41cd8032 0x79622e801e83ab))) (q (q (w 0x7a117c467003d 0x642d542358b9e 0xa0e00c851c84cf 0x7a147c2b9003d) (w 0x642d642938bba 0xa7600c8816852f 0x14ea152c5c110bd 0x253c00f42a78b82)) (q (w 0xad6499801e8563 0x7a15cca01003d 0x644ff42c593c6 0xbae3e2801e859f) (w 0x7a186ca13003d 0x6418943198aee 0xc6e2a3801e8627 0x7a18fc5c1111d))))))) (q (q (q (q (q (q (w 0x25ac00f43218922 0xd1600c88368683 0x7a1a9c5c111e9 0x6452c435792ea) (w 0xd9e431801e86c7 0x7a1b6c019141d 0x2bec00f436f9796 0xdce2e08bc886e3)) (q (w 0x7a1bbcb2f003d 0xeec00f439d9806 0xed65f4801e8747 0x7a1ddc9bb003d) (w 0x30a400f43bd8e32 0xf56612801e878b 0x7a1facc71003d 0x255c00f43f7909e))) (q (q (w 0x100600c8cb887f3 0x34da204c5c1112d 0x6468d440b8b82 0x104e2e0882c8823) (w 0x7a20bc5c112cd 0xaec00f441d90c2 0x10964d8801e8577 0x7a215cd8d003d)) (q (w 0x241c00f442d9b12 0x105620a801e885f 0x7a218cd3f003d 0x144400f44339b5a) (w 0x10ee380801e886b 0xd92138c271003d 0x247c00f43658b82 0x11064a9801e887b)))) (q (q (q (w 0x7a221ca0b003d 0x103c00f44459932 0xc0600c8300881f 0x111e2e0801908a1) (w 0x7a0e7c1cf003d 0x170401244499a2e 0xb46168801e804b 0x7a0afc15f003d)) (q (w 0x347400f4227844e 0xa16142801e8897 0xd620f8c1f1003d 0x56400f43598b82) (w 0x6600c823a82b3 0x7a10fc21f003d 0xaac00f40e981d2 0xaae49d801e8477))) (q (q (w 0x7a1edc3db003d 0x250c00f41d783ae 0x11363f5875e803f 0xf2028cbaf00a1) (w 0xd4404144518bce 0x9401e4083807a 0x114e2f5803c86a3 0x2a9a22ccccb0079)) (q (w 0x9dc007445d82c2 0xd8c3ad445f84fa 0x78453843638eba 0x118627281cc83c3) (w 0x119636a81890de5 0x1494233c1cd0e89 0x2c40c084a309ca 0x11c6057830488d3))))) (q (q (q (q (w 0xc141998bc706e5 0x1ce423482a91312 0xcb4343426184c2 0x12e4223802a8553) (w 0x81e238820686e7 0x12e4103802506e5 0x6541ba873a86e7 0x11a6272828286eb)) (q (w 0xe4e21881610725 0x66c238c4f90d85 0x66c27787448337 0xaa43a2419b8d4a) (w 0x1b7c39f8189030a 0x66e238819b0553 0x2ab439d834706e9 0xcb43a281810dbe))) (q (q (w 0xaa436143758e7e 0x60c36f42a986ea 0xdd615486a50d86 0x27cc1a383690c25) (w 0x63c0c687450e76 0xaa435283750dbe 0x66e0cd81810e7e 0x66c0c0830b0785)) (q (w 0x1b0c0c286de8553 0x66e0cd86870552 0x315a154c1810a5d 0x6cc174430b8366) (w 0x4ca1bac73f06d3 0x6d4182413387fe 0x9422c80b18162 0x94058803c8787)))) (q (q (q (w 0x27444d48c7888e3 0xadc3a044758e7e 0x2684343841b08ea 0x17a4015837509e2) (w 0x2c436f819b08e2 0x25c21e1c3c306e6 0x1a1456444718a26 0x23a23ac1b50ba2)) (q (w 0x166c28187311342 0x23e0ab80b10e7e 0x140c1fa83250be5 0xdd434383c30dbe) (w 0x133425c847088f3 0x1a1c058819b0a5a 0xdd423c873b036a 0x23c27887410dbe))) (q (q (w 0x3046dc408f8e96 0x23c058819b0e7e 0xbe636f837505f2 0x13c45b082c503ad) (w 0x1cfc17c81d78972 0x23c2cb808f0786 0x2b242658a94811f 0x1cfc0e5429b8536)) (q (w 0x75c23842c5811e 0x1b7c0cd873f0e82 0x6bc1ba86870162 0x75e2cb83c3058a) (w 0x1cfc25c841d18f1 0xbe42898b6485f3 0x1b7c2cf871f09e2 0x1cec1ba86870786)))))) (q (q (q (q (q (w 0x6d616281af036a 0x1b7c0cd84b9056d 0x6d43a084230162 0xdd434381d70e96) (w 0x6bc0da874108e2 0x66c1ba8687058a 0xdc2058c0b10dbe 0xac2f581b583aa)) (q (w 0x75e59582d90be2 0x28b42b78a970b7d 0xddc27a8443047a 0xb162c6822703aa) (w 0x940eb85190105 0x128c0e44083858a 0xb16277822683af 0x1e0217ccd7d0f59))) (q (q (w 0xdd600580111af2 0x19d2124c0150491 0x5a20ec8290312 0x1bb2221c8290326) (w 0x105c01e44719a0a 0xd40cd85eb0312 0x114a20bc1810fc6 0x105c36284798c0a)) (q (w 0x6043f180350336 0x24e6c78092882f 0xc4421680d307a9 0x66c0bc40d38636) (w 0xc6c2ce89888637 0x19e41d984a101de 0x1b7c26f8139036a 0x156c1db431b82c2)))) (q (q (q (w 0xf0423b839f07b2 0x35c25082ab034e 0x19c18d86fd01a2 0x58439f843109be) (w 0x2e5423341a7836a 0x1394251819b0e7e 0x232c17541a7834e 0x1d2a0d3c1b5034e)) (q (w 0x6d63a0841f0b2a 0x128c0cd81c90b36 0xf466583730e8a 0x4b2130c261004a) (w 0x13c4558403f807e 0x20f42788840825b 0xede6bc88288637 0x73a1e0c1a90136))) (q (q (w 0xf2216c3ff062a 0x119e1ff815d0216 0x16c08844778132 0x11de2cd84768223) (w 0x1bc41fb85e70841 0x124c01a810b0b36 0x1f8420c442188ee 0x26a43f044778136)) (q (w 0x1a8223ec3890832 0x21404d8827094e 0x3bc1ff815d08fa 0x124c23d803501aa) (w 0x2b340d4447d8212 0x167c02786330302 0xe2407783ff02ba 0x108423e8493006a))))) (q (q (q (q (w 0x5ac076447f810a 0x17c02b817d0302 0xd407783ff02ba 0x11cc042842108fa) (w 0x1f62237c47f08de 0x2142378827016a 0x11ec01a80d501de 0x108423e81090926)) (q (w 0xbb40f98b748843 0x17ec45e85ff137a 0x165c20c84930b36 0x8d410144218842) (w 0x1082101c5fb0bfe 0x124c23d8ca507be 0x1972210c0d50712 0x354082858f0602))) (q (q (w 0x42c1ff815d0222 0x4162cd842101aa 0x17602e806702d5 0x166c3b7887f061d) (w 0xffc0ae859f009e 0xffc0ae803d0bda 0x80a033c3df08ee 0x19c15e84cf0b3e)) (q (w 0x42c01a838903ca 0x108421681e904f2 0x17a40994067820a 0x10b40f4810b00ce) (w 0x80a033c421020a 0x167c2cd83b915b6 0x4142f4848e820b 0x1154077842d03d2)))) (q (q (q (w 0x19c24b80310742 0x4141c48ca4820b 0x19e06a80670062 0x86a082c35103c9) (w 0xe2420c84d307b2 0x4444d484b08223 0xc40548389099a 0x19c06a81170052)) (q (w 0x9465a81328223 0x80e02a803c82d7 0x1fe27083d900fd 0x13dc20c83c906bd) (w 0xe2403f84d30a0a 0x48456b8a1a80ff 0x52c40182028437 0x6a455e821b00fe))) (q (q (w 0x1405483ff02ba 0xc42cb859f0222 0x32d406a81170052 0x1fe0c080670b36) (w 0xffc0ae81050fc1 0x11cc09b41058712 0xec09b421b88da 0xac22a80ef0077)) (q (w 0x45c05480230302 0x84c03742bd81aa 0x394090806f8012 0x8fc10d839f057a) (w 0x2e405f83d90916 0x60403f81050832 0x8c00280a90712 0x35408b80290062)))))))) (q (q (q (q (q (q (q (w 0x1fe033859b196a 0x8fc1cf80e500dd 0x2e405f83d90916 0x11cc09087e10832) (w 0x8c01880050712 0x1154077803b0052 0x45c01180a90056 0x19c2cd8cb501aa)) (q (w 0xee11a85fa8047 0x57401e802500aa 0x4942cd8cb507fe 0x8e03380a90046) (w 0x1be11a80550265 0xf402a8235144d 0x165c26983ff02ba 0x8d42348a268153))) (q (q (w 0x106420d803d00aa 0x166c12a8cb50152 0xffc0ae859f009e 0x1bc30740a98b2e) (w 0xf6420c83f307e2 0x166c65a816b0152 0xf431b805480df 0x1bc36f86f103de)) (q (w 0x13c65a807f0046 0x574088859f0b36 0xa401880ef07fe 0x8e03380d5022e) (w 0x1a9a018c4430cb5 0x1162037c6e1031e 0x19c1ff815d0b36 0x8e0118161004a)))) (q (q (q (w 0x1760c0805d15e9 0x32d203fc3a90439 0x2a8c15f40a982ce 0x52427140d580aa) (w 0x224a082c02307be 0x443e98073035a 0x43c08b81210292 0x842039c035000a)) (q (w 0xd4002810f035a 0x48651c895c8223 0xd4002810f0222 0x1408781ad026e) (w 0x43a088c073006a 0x49601a800512ba 0x84c1e9849709bd 0x4cc2b982168267))) (q (q (w 0x28e40028035040a 0x4ce0d6852d089e 0x28e409983ab0ad9 0x4ce0d6852d089e) (w 0xe7c1ee822b00d5 0xd0c00880a70266 0x39c0b18b730662 0x45c0828073023e)) (q (w 0x1408781ad1472 0x49401a811102ca 0x43c0928a391736 0x1ce0a48035000a) (w 0x206a082c5711019 0x43c0398121035a 0x76a039c035000a 0xc42088c1071b32))))) (q (q (q (q (w 0x2f640f941178cf2 0xf2090c1e3023f 0x94409582090af2 0x15042c286490cde) (w 0x642358267052e 0x6645c828304de 0x1e0c3bd8405075d 0x49613788d10a12)) (q (w 0x214092805b0e79 0xa412580ad014e 0x1fa416d80008053 0x28fc01e87630a8a) (w 0xe3c13382970af2 0x4ac3a88391071a 0x1f4402f8bfd04a2 0xd8400c80290146))) (q (q (w 0x21413780ad0496 0x6616f803c8003 0x3bc00c82f30e79 0x28fc3b187d903ce) (w 0xd8465f401986c2 0x10343e984348053 0x1e0c35583a500ca 0x14240f782290ef6)) (q (w 0x9411b828f0e7a 0x28fc00c876300aa 0x1d44128837b0052 0xd84127821917fa) (w 0xdfc55d88748033 0xa63a882e10706 0x28e4e88023075d 0x29e282814502d9)))) (q (q (q (w 0x1ddc1bf837d01fd 0xe0c1be854c815b 0x1c92092c7830bde 0x1e0c2f785990a9a) (w 0x4ae1c1837d0b2a 0xdfc1be80ff0dc9 0x49209bc7770267 0x1c9409987770b36)) (q (w 0xdfc1be87ca824b 0x5763e5877e8267 0xb3a0b1c59f0249 0x5720b2c75102ae) (w 0x5761bf837d09de 0x1e2c0ae840f00a9 0xf40b187770256 0xf40128165095e))) (q (q (w 0x16743c1412b895e 0x496092812b0bde 0x2e5421883d9026d 0x4ae392837b1212) (w 0xeac32c883103d5 0x167409582eb10b6 0x1cf41bd81611406 0xc9c14e412b824a)) (q (w 0x52404687510d92 0x1cf401a8763029e 0x10f40144137824a 0x9b409b84e100d2) (w 0x7ac0f28b610f16 0xd43b1837b09de 0x1e1c39281250e7a 0x5761838028826f)))))) (q (q (q (q (q (w 0x1b9404680970031 0xa3c00cc8af0296 0x9b40ae8751039e 0x49439e80350ec6) (w 0x4de09b87870e4a 0x2d84476839b05b9 0x4de1bd81370f16 0x5761c0837d090d)) (q (w 0x73c1478da50031 0xd43b1826d0f0e 0x6639281250e7a 0xdfc00c8abb0ea1) (w 0x18843c387250706 0x642ca878a8033 0x4dc251815d0fbe 0x4ac3bd837b09de))) (q (q (w 0xb8411140198b3a 0x13bc15a83410b06 0x6433c81250e7a 0x1cf409981ce8033) (w 0x4ae00c877f024a 0x1ddc3c3859f0051 0x643bf812b0266 0xa62798a288033)) (q (w 0x165c00cc0190f15 0x25c2cc87248257 0x641bf837d080e 0x6609587770dca) (w 0x1e0c2f3803d004a 0x1cf401a83050032 0x2b42cd8019824a 0x167439240ad8dca)))) (q (q (q (w 0xde200cc019015a 0x32c5f940ad836e 0x8f414a40cb8242 0x115c1cf40218042) (w 0x138455281508243 0x37622d80dc824b 0x1aa4345818b0dc5 0x271c35640b5816a)) (q (w 0x541ba412b8dce 0x4de4a889088267 0x26220a8c4c10d71 0x1154025415d806a) (w 0x7440e081070b86 0x2f4404e82d5029a 0x328c58588591516 0x2cdc140827b0bb2))) (q (q (w 0x18a43128b81169e 0xd74130873f167e 0xd425781230666 0x12e28a815d0b3a) (w 0x12c3a283971711 0xd425782611702 0x81c0ff815d0246 0x12bc0d382068097)) (q (w 0x12e182804b006a 0x12c01e409d8602 0x12c44c817a8247 0x2be4381869882bb) (w 0x109440a41638096 0x5960d883570622 0x69c18882bb03a5 0x179c2f7816503d2))))) (q (q (q (q (w 0x2eec59c41658bda 0x6bc09841678012 0x13a098c0e10976 0x25a4134874b108a) (w 0x1b5c12e81c51042 0x12c37a81190ebe 0x51409c814d01ae 0x5ae33d87a68233)) (q (w 0x4e43df8ce91431 0x5140a6844d0ebe 0xbba0c5c04b009e 0xf20d6c0d701a2) (w 0x2b540a681af99be 0x45a0e0c04b035a 0x1bd409c816b01ae 0x45e0e081ad0e96))) (q (q (w 0x6143d8832d0d31 0x1b5c37a8cf10312 0x540a2811702d7 0x6162f581ae822f) (w 0x35e02580d70405 0x1e9c08c81510555 0x45c06880d70be2 0x1d2c00a814502d6)) (q (w 0xd43a58185006a 0xaaa068c04b029a 0x16740c540d78982 0x2502068c11701a2) (w 0x45e3d3846309b2 0x235c56a8d330855 0x45c3a5411981a2 0x34400685eb0bd2)))) (q (q (q (w 0x166c55341178232 0x464068800d045e 0x13c43d84117822e 0x46637a816b031e) (w 0x12c0ab81170079 0xb0416b8678807b 0xf400a80070362 0x1e00680d1045e)) (q (w 0x48a01ec04b088d 0x1c08b80d1804a 0x45e0818be0800f 0xe72052c04b0149) (w 0x5e20a8c3670aa6 0x12c12841798096 0x62e0258252830b 0x5f20d6c04b0585))) (q (q (w 0x12c0bd417d8096 0x6be02582e482f7 0x25320e0c04b05cd 0x12c38141d18096) (w 0x78e02589da83b7 0x13a0f2c04b12c5 0x12c50f404f8096 0x80e025836c83ff)) (q (w 0xa8200dc04b0035 0x646d442058096 0x6600c801c840f 0x24200ec04b0129) (w 0x12c06640918096 0x33602582b6812b 0x1142104c04b1bb5 0x12c22942118096))))))) (q (q (q (q (q (q (w 0x85e02583628427 0x11e210dc04b082d 0x2f94027404b8096 0x8a600386728447) (w 0x8a46b583b5147d 0x8be6b583d48457 0x13f421883f11959 0x1ec40ed8699036e)) (q (w 0xf6c3c6823b0fa6 0x9c48b879b06de 0x1ae211dc1610942 0xd43a5823b1042) (w 0x3bc0bc423b8456 0x1e3436b816b0476 0x5ae37a814b0272 0x1ae43d881190399))) (q (q (w 0x128c08384e5172a 0x5841b783d509be 0x4663c6822b02d6 0x128c0b0846109bd) (w 0xbd20b5c19506de 0x32f2115c28f021a 0x13c13b827d0642 0xfbc13480bd0cf2)) (q (w 0xe4c467869901d6 0xe841d981db09ea 0x1f4c48b84a10f36 0x208435c81f7020e) (w 0x5ac09c814b0dae 0x1ec408c87730f1a 0x8ac3a5836f07b6 0x2f637a816111ee)))) (q (q (q (w 0xed421e880d021d 0x35ac1178673077a 0x363c003c007017a 0x4e40bc40bd82c2) (w 0x1dcc0c380bd01d7 0x1c09686d70232 0x2f637a80ef02c2 0x1c05e84b90555)) (q (w 0x1fe16c807e800f 0x11c2039c00d00e5 0x3c44e140bd81e6 0x4661ad88d281e7) (w 0x1e9a096cc4b02b5 0x235c091415b807a 0x34bc1a2869482d7 0x1d6c3b786d3012a))) (q (q (w 0x13c0a4803507fe 0x7a42f6859b0b3e 0x48c0b083ff039e 0x48a04ac5970216) (w 0x2743ad41799222 0x5e60f48179038a 0x5e40c3c0990245 0x13e42704179811a)) (q (w 0x166c0bc41db87be 0x73c0858035010a 0x90c035422b87fe 0x5dc487880511e6) (w 0x73c01a82ef16ea 0xf7c271806707fe 0x9d40ed822b0b2e 0x19e4220406787be))))) (q (q (q (q (w 0x19c04a859b00d7 0x25601e81e880cf 0x138c0bbc023063d 0x19c1ef800d000a) (w 0x102409141db8b36 0x194011813e8457 0xc540a789cb1066 0x8e03383df0022)) (q (w 0xf1c24c406583b6 0x135446683a709ae 0x4fc0bb84da827f 0x3400880050b36) (w 0x17c011806707be 0x19c085809500ca 0x342011c59f0046 0x166c13a80659996))) (q (q (w 0x4fe665812280cf 0x8c2cd80a901a1 0x10620bbc3df09c6 0x1bb20edcadb0f9a) (w 0x122117c04f04aa 0xac0ed81230076 0x1384002817702c2 0x8c008859b0152)) (q (w 0x66a054c3df09c6 0xbfc1e041778426 0x26c55e800d000a 0x160c080a900ae) (w 0x4414d84750169 0x140c080a90136 0x3b44c7819680af 0x26c008800500ae)))) (q (q (q (w 0x17ac06840058152 0x76e277864c80af 0x19e01183df00cd 0x1d2c3a484290001) (w 0x2cc34040018d0e 0x265c00040b38dea 0x165c2cd822f0166 0x2a404d859f009e)) (q (w 0x8c01581db000a 0xf7c27084e500ce 0x1660081228003 0xe8c26a80d50245) (w 0x53c011800d000a 0x32d2006c6790002 0x34033cccb01a6 0x8c000814f0cf2))) (q (q (w 0x55c09140018b36 0x8e077817c801b 0x34a04dc16109bd 0x4e40bd40a982b2) (w 0x30e061804e8167 0x6343d88a750d71 0x1e341e683e1032a 0x1dc206ac7730dea)) (q (w 0x654370415991fa 0x107c04841958e9e 0x366425d810e83b7 0x179c068422f90ba) (w 0x17b407188148477 0x38e32e8389072a 0x23aa11eccb50245 0x13e4685423f8636)))))) (q (q (q (q (q (w 0x167402742439082 0x94666686e0849f 0x63c43e834f1a09 0x66a129c5150302) (w 0x45212ac0350096 0x1aca08ac51504a6 0x17ac00240818102 0x97645e82ac84a7)) (q (w 0x8ba133c18106f1 0xd411c800b002a 0xcfc3c083f8845f 0xa1c1178c1500ae) (w 0xd40cd8267051a 0x2d244a8422f822a 0x99e37384b71212 0x99c2968a6d1691))) (q (q (w 0x60c365883084cf 0x2040c080bd04ce 0x29b2134c22f022a 0x4dc296426f896e) (w 0x99c0c186cb04d2 0x8bc05e826f0302 0x65a040c1150102 0x1874040887d09e2)) (q (w 0x2060c0808110fa 0x12ec296825d0a61 0xeb205ec1810102 0x76208acaf315ee) (w 0x25da09bc10700e6 0x2b404041838302 0x65e0838986815b 0x6045578113139d)))) (q (q (q (w 0x44e05682870306 0x3941228045014d 0x1b40a48168814f 0x3940cb80a703ba) (w 0x66c02580d2814f 0x65e5dc86ff006a 0x20408a8113014e 0x2b414381830302)) (q (w 0xcc419f8196814f 0x60c0568287014e 0x2c240c48c14814f 0x60461e40ad996e) (w 0x45623287ae8227 0x2040898b9b0159 0x202056c0a7017a 0x9540d141139092))) (q (q (w 0x68c42441138226 0x29c05680810436 0x44c37040a7817a 0x2b459a80ad014e) (w 0x2f415780a78302 0x110c37340ad8102 0x44e0058011002a 0xfe083803f0011)) (q (w 0x20408180730061 0x60e05e80a7157a 0x2af40a481450061 0xfc0c183ce8313) (w 0x2af404081810686 0x65e05680bd014e 0x10401388a5073d 0xfc03d87d3025e))))) (q (q (q (q (w 0x5b40b98189020e 0x2af40408181032e 0x2b405e80a70226 0x12fc0838b18807f) (w 0x1040c185ae8083 0x2040c0850509ee 0x2f40538113157a 0x3c018403f807e)) (q (w 0x4dc50e40098012 0x852018c4c10bfe 0x9e09a849f004e 0x2401380730221) (w 0x60426085ff0062 0xfc07080ad0226 0x2f40538abd0102 0x9e1ee8a868013))) (q (q (w 0x1412018c07f0245 0x241638af503ee 0x2e54298403f8016 0xaa40058181007e) (w 0x2426082c6807f 0xe409a803f0083 0xfc16381a9020e 0x1d6201fc0090302)) (q (w 0x8e405a4073832a 0x14b203fc19900f7 0x6a407684bb152a 0x2c0048181016a) (w 0x66201fc03f0796 0xfc01c82c70472 0x1fa01cc00b0012 0x4d201fc00b0012)))) (q (q (q (w 0x60401f81070976 0x41c09a403f8072 0x60400482c70072 0x2416384c1007e) (w 0x51426e4039807e 0x2d1c1db403f88c6 0x2457a8039007e 0x2406d8072807f)) (q (w 0xe41db814904ea 0x298203fc00915ea 0x17ac17c819b0212 0x52413a807f0bce) (w 0xe41ba83b70a0a 0xfc0048af5058e 0x14143e981aa80ff 0x1fc00a810301c2))) (q (q (w 0x2bd4163803f09ee 0x24a01fc0090352 0x2457a8463028a 0x82c1b285a080ff) (w 0x30241e483bf08be 0x3c02280b9016e 0x3940738c9b073e 0x52403183dd0136)) (q (w 0x13e4036805d0002 0xe40c0807f076e 0x240d48af5058e 0xa2a01fc03f070e) (w 0x63400b82310976 0x24413865b0322 0x60429c405d8072 0x4403d803f09e2))))))))) (q (q (q (q (q (q (q (q (w 0x17601f800900ba 0x66407680110659 0x7e432d407b8012 0xe4004805d00f6) (w 0x24029405d807e 0x12ec05a4053802a 0x14c27882390a5a 0x60401f805d002a)) (q (w 0x4411c403f8012 0x176081813080a7 0x196c00b8191104d 0xd2c1a4800e802f) (w 0x17fc0ba82f280f7 0x329a03fc1091462 0xedc02283c500c6 0x9d420681170a0a))) (q (q (w 0x6040a581610136 0x6a457a82c70072 0x11601f80090266 0x206072833502d1) (w 0xd341db8147192d 0xe40c080750672 0x6a457a82c7007e 0x42439740758012)) (q (w 0x6a4012804102ee 0x51c040800f008a 0xfc00482c715ea 0x912020c0750302) (w 0x50c04080130086 0xe40c08041076e 0x6a457a82c7007e 0x372020c0750012)))) (q (q (q (w 0x10c1cf80130566 0x50c08180e10356 0x1dc1db87d30492 0x4cc03a804100da) (w 0x6041638af50352 0x4e01f80390012 0x31aa020c3b10dcd 0x12041648181096a)) (q (w 0xc2c0fc40438976 0x120416480430cb6 0x4c25d80390012 0x3b402e80168087) (w 0x4c01c80090086 0xe600980090512 0x24046801300a6 0x10c0e580ec8087))) (q (q (w 0xfc01c80110026 0x6ba004c0090302 0x2e6c5f8401385fa 0x1a5c35b8af715e6) (w 0x1bcc08a8193031e 0xe628a88d50a2a 0x248c0db80cd0d2d 0x2fc43cc87bf083e)) (q (w 0x1be400f80a30ace 0x17ac567809f0982 0x1bcc01a87490072 0x1a5c0448090807f) (w 0x107c49181b702c2 0x159c5f887990f7e 0x1bcc01c86f90146 0xba00fc4c1003e))))) (q (q (q (q (w 0xb441de80d30152 0x17fc01a801f0cf2 0x7e01f80d10982 0x13a017c03f0245) (w 0x143436a403f8b32 0xbe012802e8087 0xfd2022c0390399 0x10c272802f068e)) (q (w 0x1e9407e80af0eba 0x1bcc01a8749003e 0xbc1fb401f808a 0x43a00fc01f0946) (w 0x344155836f0152 0xd42ce88d9159e 0x7c28a88510946 0x142c2cc87be805f))) (q (q (w 0x167c3cc802f0072 0x166c5678122805f 0xe9448b4043806a 0x1d2407780f90f4a) (w 0x9400081b10382 0x1adc0ab82370f12 0x13c3dc81ef003e 0x166c5678749005e)) (q (w 0x10c02a8299006a 0xe40ef86f28087 0x13c35b80350e92 0x7c0218799005e) (w 0x3a41cd8434803f 0x894027402f94ca 0x10e19282048073 0x6b2022c0a503d1)))) (q (q (q (w 0x27417c4053864a 0x1d624181c880bb 0x482040c0a5084d 0x24e0a484df004e) (w 0x184a04dc49705e5 0x7a204fc325046a 0x84c39c409d813a 0xc940d040a782ae)) (q (w 0x2b620581228153 0xfda05bc21d0245 0xca417940b98b92 0x167402780970aae) (w 0x34e57c817a817b 0x70c01040db89f2 0x2a242c886150696 0x12f42ff40219452))) (q (q (w 0x107c0108cbc81bb 0x34a010c41b065e 0x32f42c886150696 0x2334514829f059a) (w 0x26a069c24301ba 0x1644495409b8abe 0x26c2b08bbd0802 0x8404880d304da)) (q (w 0xa7c06e88cd1452 0x25c0dd82cd017a 0x90c2ce804f00a2 0x860ab80950b2a) (w 0x3ec30a859117e9 0x233451480430123 0x6ec16687790f36 0x26e2b480dc8087)))))) (q (q (q (q (q (w 0x165401080950086 0xc341fb402182ae 0x10d205ec2430087 0x34e1cc839b097a) (w 0x58c178805f00e1 0xa140a884e1024a 0x112c14a80f707da 0x89c514811d09a2)) (q (w 0x29bc1dd88cd082a 0x16741fb84a303aa 0x13944eb80da80e3 0x25c0388399144e) (w 0x1c60ea859d009e 0x1c2013c149004d 0x1c601080bd0b2a 0x13c21b80a907e9))) (q (q (w 0x1e6c1fb859d0946 0x8412180710b2a 0x12f42b784028043 0x12cc1234071919a) (w 0x12f453540a988ae 0xbcc10680ba81b7 0x24c32e810d06a6 0xe7c03b8c090a0a)) (q (w 0x14045d0869504ca 0x179c676822102ba 0x25c06d80a9033a 0x55c2cc8123009e) (w 0x55c1158021042e 0x13e40ae40778042 0x5ec09c80368153 0xde2f38d330152)))) (q (q (q (w 0x1a403d81f504c5 0x52403684e102e2 0x13422b88710386 0x117c00781eb1762) (w 0x34cc0f08c2b02de 0x104c2f38b7f0cba 0xdc04280890d2a 0x1dc01085e7033a)) (q (w 0x5041f283d6806f 0x2ff4341866513ae 0x25c136801902f6 0x34cc3888037009e) (w 0x8403b82170bce 0x55c11581570246 0xc4c3aa40198042 0x6601080190f2e))) (q (q (w 0x1e1401bc5e70019 0x1aa00cc0210032 0x8400c804d82c2 0x1ae03a817c80d3) (w 0xfcc5cc82711afd 0xfdc51381f107f6 0x784615860f0cf2 0x22434a859903aa)) (q (w 0x17b420f806b010a 0x8403481e911ae 0x55c09180190b32 0x754186832a80d3) (w 0x35241ea406d82c2 0x1de04b80758166 0x1054222856f0739 0x1ac20f88d70152))))) (q (q (q (q (w 0x1dc0f480970bda 0x1a402781570246 0x17da034c0190042 0x5840ea830d049a) (w 0x1e5c04e877900ef 0x55c010801900d2 0x9b46ce87ae8033 0x1ec42ce804f04b2)) (q (w 0x64010c7590b2a 0x1a418987ac80d3 0x1da034c0190eb2 0x1eb404e80210f02) (w 0x55c00c80690042 0x8603381228033 0x55c2ca8069854e 0x64053407b8032))) (q (q (w 0x1d242ce80c28113 0x48c2f587410e96 0x1ec00c81570112 0x1a600c815700d2) (w 0x2e43a5407b817a 0x7a42ca80a50e82 0x1a400c815700f6 0x55c0d3823c80f7)) (q (w 0x6f4171852c8113 0x58415c802e814f 0x1b0c5c981c4805f 0x29404787390153) (w 0x8fc027802f03d2 0x23e0ab80350b3a 0x79434340a584a6 0x1ce436180a7027a)))) (q (q (q (w 0xf0c1b9873f0e82 0x23e01a808f014a 0x293a052c0350369 0xe841d580ff119a) (w 0x7e00f8d4c814f 0x1654359825b0d71 0xaac25084c10742 0x3f407a81e902c2)) (q (w 0x13c04b808f01de 0x25c0be82530b3a 0x1aba059c59d009e 0x3f407a81e901ae) (w 0x3ac20640b981de 0x10ec0b080d301d2 0x2cc05c8045006a 0x13a059c15704a6))) (q (q (w 0x127c1d0859d1142 0x25405280350e82 0x1d14130835901de 0x2560598035011e) (w 0xd43a0859d0445 0x48a04ac0950166 0x16740278b9300d6 0x69c0f48157014a)) (q (w 0x23c0598745012a 0xa4c4e4408f806a 0x23e2cd808e812b 0x23c0cd80090101) (w 0x7a052c0350103 0x296052801f8c0e 0x2bdc5798b9b0dfd 0x64c344806f04a2))))))) (q (q (q (q (q (q (w 0x1be052808f0eb2 0x1bc01a81c70101 0x2060e3812280df 0x1bc33c80350041) (w 0xd405b401f803e 0x2040ab806f003e 0x1bc01a867900ce 0x1b2c27884dc803f)) (q (w 0xe1c1c48139027a 0x19e00f86de8043 0x12e00f804b0dc1 0x7c66e80bd0089) (w 0x7e01a80670096 0x1102022c59f009d 0xc2025c367110e 0x7d4027403182ae))) (q (q (w 0x1be12580aa80cf 0x1fd2040c8d9009d 0x2644027408f8496 0x2ae125820c814b) (w 0x13a059c24b115d 0x92c38e40b782aa 0x2ee5e8804e8173 0x13a05ec24b0349)) (q (w 0x104c02740c39a26 0x34e0048426809f 0x35e3a383130e71 0x7c3a780690dc1) (w 0xa61cd802881b7 0x2994014890b0931 0xe641ec88ce8053 0x20cc51440298052)))) (q (q (q (w 0x2aac02540dd919a 0x94c16c804b86ce 0xc94148837681c3 0x153c1ce40e58342) (w 0x386070867904a6 0x1bb437a80e50dd1 0x165401840e78dc6 0x35e06b803181c2)) (q (w 0x12a070c01f02b1 0x166c0ab8679027e 0x8443b7404b8b2e 0x3ae0ab801f01d3) (w 0x1dba07bc05307e9 0x118c32e40f98626 0x16c20485e70052 0x1140ab80790002))) (q (q (w 0x4025805b0452 0x592014c24301d6 0x4212865d0486 0xa433c804b00b6) (w 0x34a014c59b001a 0x165c014403d807a 0x1cec03486de8053 0x12e0148031003e)) (q (w 0x1b7c3a2807b0111 0xa4018801f0e76 0x7a40b081da80f3 0x3e2035c12300d6) (w 0x155203dc01f005a 0x138412b815300be 0x209c04983dd0386 0x1dcc0ed846301c2))))) (q (q (q (q (w 0xa43b3876b15fa 0x1b8c09d839f119a 0x2de2049c01f0eca 0x14416680930402) (w 0xa942f3876f0136 0x36c03d8c010246 0x6ec00f804b0052 0x179c12786f080f7)) (q (w 0xa403d8019000a 0x6a002c04b003e 0x81c32887e90606 0xf8c08e826d0062) (w 0x26c34f88cd1452 0x179c3f986f100a2 0x1bcc00282210246 0x1b9c37486f50dda))) (q (q (w 0x36c03d80190dde 0xa400f8c010096 0x17b403b81e8800b 0x1d940ab80290246) (w 0x6400f802d0ede 0x1403c8029003e 0x2041b880988037 0x337409181d5049e)) (q (w 0x1aa00dc0050036 0x1d9c3b5836b15fa 0x7c00c81570ee6 0x6c00280790052) (w 0x7c002801b01ce 0x46c2ff40058052 0x8e4001401b8972 0x14014875b01e2)))) (q (q (q (w 0xc10486948007 0x3bc01b86f10f2e 0x7c03f82310036 0xa406b84b9009e) (w 0x7443564003800a 0xba426686e70042 0x279a00dc1b30516 0x1e140f4801b065a)) (q (w 0xc115401b8eb6 0x9341f5400382ae 0x8625c81610572 0xa4001823f013a) (w 0x3da016c157000a 0x9cc1a286d309e2 0x1d6c010801b0d2a 0xa400f802d0ede))) (q (q (w 0x6e0028003047e 0x6c0ab802102d5 0xc0148005047e 0x2d0406686948007) (w 0x26841fe841b08ae 0x102c37884ef0972 0x1400685e70812 0xc94050401b8052)) (q (w 0x7c03b83f503d2 0x861b484f10052 0x32016c3fd1341 0x14001801b0042) (w 0xde01480768043 0x12e01b808b03d1 0x12c1968ae302f1 0x34310801f006e)))))) (q (q (q (q (q (w 0x1401480030036 0xc24091401b8042 0x1e34373877901c6 0x4400a87650ea6) (w 0xa400f801b0016 0x93c001c003000a 0x2c405486de8037 0x8601480310e72)) (q (w 0x26845a0843f1b61 0x26c00280291062 0x342f481e90006 0x1a2421180cc806f) (w 0x17a40f486e10eaa 0x31c296404b8052 0x1e62027c4b907d2 0x2ff43798697019a))) (q (q (w 0x13c0df84f105f6 0xdc3e48ae30096 0x17a40f484b914e6 0x340018029003e) (w 0x86002801b0042 0x84002802f0005 0x1aa436d86c68007 0x68400f874f0dc6)) (q (w 0xde01083f6805f 0x20c4017832507e9 0xda419680370992 0x1400d800303d2) (w 0xd5434740218042 0x19f2017c0290d5e 0xbc2428bdb0466 0x1334047802915c6)))) (q (q (q (w 0x843e48ae3006e 0x7a40068029003e 0xe002801b0006 0xda457c844d17f1) (w 0x1d7c3108005003e 0x6c0018ce9001a 0x6c00f8ce90c7e 0x1411f80290006)) (q (w 0x34c00f805c8007 0x662002c1570006 0x1400dc2e9008e 0x160018181003e) (w 0x2dec45e8913073d 0x3b405a81ed099a 0x604014801f0352 0x93c00240218006))) (q (q (w 0x55c01e402f8042 0x9c1cf40378006 0x4040e98ac5012a 0xdc4f782f305da) (w 0xb1c010800515ea 0xc00f80310336 0x140f3819e800b 0xa403988d50442)) (q (w 0xc00f80d5005e 0x60400f80210036 0x133414540058006 0x4cc020812b002e) (w 0x540088003003e 0x612001c0050016 0x1a4044400583ce 0xa4018801f0032))))) (q (q (q (q (w 0x6601f8002802f 0x41400dc0bd05e5 0x7a408480218982 0x1cec3b7800d0bda) (w 0xc018801f002e 0x6e084801a804f 0x1a1c65a81b900f9 0x1b0c09e801d0246)) (q (w 0x3040ab80310e72 0x55c208401d8006 0x13bc04a8b60805f 0x2d74006801b0812) (w 0x6401384cd003a 0x7c13f401b8006 0x2bf403a8766803b 0x1dbc0ab801d0bce))) (q (q (w 0xa400c8017003e 0x740ff81e8803b 0x7c00b8afd0d52 0x5e01480190036) (w 0x115c1518a6b01e5 0x7625c80030052 0xa400e84ef0059 0x1dba00bc0170972)) (q (w 0xa401785ed0192 0x5c0f4801b0032 0x179c0364017803e 0x5c3788029001a) (w 0xb1440c400d8006 0x5c00681868033 0x1654001400d82ae 0x165402e400d801a)))) (q (q (q (w 0x604069808d0232 0xc00f8157001a 0x3619b80038486 0xa00bc14f0005) (w 0x52c001401b829a 0x7e18b8002803b 0xa013c1470005 0xcf40014029863a)) (q (w 0xbe1918002805b 0xa018c28f0005 0xcec00140378072 0xf615880028073) (w 0xa020ca9f0005 0x31bc00140479776 0x13e6a980028097 0xa028c0a50005))) (q (q (w 0x10bc001405d9b4a 0x1ae219800280d3 0xa039c0b30005 0x7f40014075816e) (w 0x1ee05c800280f3 0xa03ec1cf0005 0x7cc001407f8176 0xce01980028103)) (q (w 0xa044c4490005 0xbdc001408b824e 0x23e5da8002811b 0xa049c0af0005) (w 0x30c00140959986 0x2860658002813b 0xa052c11f0005 0xf4400140a98a6e)))))))) (q (q (q (q (q (q (w 0x2c60b38002815f 0xa059c4a50005 0x1c00140b782be 0xe2558002800f) (w 0xb405484f90251 0x1140328076805b 0xfdc251812c80ef 0x2e633c844108aa)) (q (w 0x7e00f84d507e9 0x19403b80b90055 0xc402a4045808a 0xe40584055804a) (w 0x19e033808080ef 0x2fcc5fd82d31689 0x28404e801b00a2 0xde0228067006e))) (q (q (w 0x6c03380771949 0xdc014802f00fe 0x1540914029808a 0x2bc00b807480a3) (w 0x19c0148033008e 0xa601f8045006e 0x2e72016c02d0081 0x251c30a8235134e)) (q (w 0x13bc00b801d1296 0xd9c00f8440806f 0x6641b480b4803f 0x6c00b865c807f) (w 0x6e1278028802f 0xa600d80a7093d 0x28a2020c59500c9 0x36426a86fd00ba)))) (q (q (q (w 0x984521849d0052 0xac011809b0e82 0x166c01281230bd2 0x15c36f80650082) (w 0x28c101802a8047 0x9843a480231726 0x8e032801b00ae 0x202014cbe50035)) (q (w 0x7ec0404005800a 0x128c10780808083 0x33c41440458a16 0x3054001813b119a) (w 0xb34022804b01f6 0x13c6a081bb0136 0xe4048404b8036 0x233438380c5014a))) (q (q (w 0xb3402780030276 0x6c6a081bb0136 0x1e7a025c0230096 0x11609185e9008a) (w 0x1143c982030f31 0x8c0128d410096 0x33c11440458036 0x32f4001813b119a)) (q (w 0xb3404d80b301f6 0x56c0dd801b1a82 0xe02280250046 0xbd2002c0970009) (w 0x2fd45de8097126e 0x11c03d800d15d6 0x6c02080350116 0x6c6a080230006))))) (q (q (q (q (w 0x185401c8b088007 0x128c27285830a2e 0x1b8c28589d71766 0x10437a801b006a) (w 0xc37486ed0046 0x3600680fa8073 0x106020808b1612 0xe601c80230006)) (q (w 0xe4022c23b0de1 0xe62ca80038006 0x11e012803501d1 0x8640c581e70101) (w 0x1ba017c033005e 0x2fc27080a500c6 0x8640e18071015e 0x115c0c5802d1812))) (q (q (w 0x2044c081e70156 0xbc00d8021006a 0x1a5420480970036 0x3442f3826504d6) (w 0xe40118003008e 0x1642fe40218036 0x42432e802700be 0x292013c035021a)) (q (w 0x260426a8017011e 0x2040558021004e 0x179c132826b0d2a 0x11c0688409009e) (w 0x6c01180390006 0x2b400d8023000a 0x3a002c039004a 0x12e432e8b5d0a2e)))) (q (q (q (w 0x29420485e7009e 0x9400281230116 0xe01c80030046 0xe00180390089) (w 0xa002c02308ce 0x432e400f8b36 0x179c0078409009e 0x8c001805b000a)) (q (w 0x34c2f480d08003 0x7403040018002 0x2fdc00986ae8007 0x1cec0ef8766800b) (w 0x222007c6a90dc6 0x1f400d8be501de 0xbf43a040138002 0x3c00d40178d5e))) (q (q (w 0x394120400f858e 0x25c000806d000e 0x1b43cd40218036 0x843578741117e) (w 0x7c2011c01b0002 0x16543cd4027811a 0xa43578741117e 0xb1c00d80230a26)) (q (w 0x40214023801e 0x17c45c9817c805b 0x117403c8a36805f 0x84007403387aa) (w 0x4e40194021858e 0x1d0407a803384be 0xb1c00080210d5e 0xd628980288043)))))) (q (q (q (q (q (w 0x32d401a80050e81 0x6c01180210a26 0x39a002c00f058e 0x86000801b00da) (w 0x22fc37a80831031 0x3c002869f0dbe 0xa2002c01b058e 0x1cec3b3800f82fe)) (q (w 0x3c0d34023800a 0x5fc019400f8002 0x14000800f0e82 0x251404f84de801f) (w 0x8b402484ef006e 0x40118029002e 0x144c01580050036 0xac289802f001e))) (q (q (w 0x1401f801b001e 0x22fc00c86f4801f 0x1b7c34f801b0002 0x1400786e3007e) (w 0x12007c051000b 0x8200bc2c70026 0x39a00cc017058e 0x5c00c80990b2a)) (q (w 0x3c16380010036 0xc45958310801f 0x140048012802f 0x5e00080168033) (w 0x1aa00cc0190dc5 0x3504034865b00a6 0x1c009826d016e 0x6c0048001002e)))) (q (q (q (w 0x1ca003c0050032 0xc400d808904f2 0xc00940098002 0xe00280070012) (w 0x2600d80411a81 0x1540048595030d 0x1c0018005001e 0x134002c59b0007)) (q (w 0x87c51340078002 0x19e40ea801f1066 0x1c0008003000a 0x142cb8002800b) (w 0xc01680928007 0x29bc27a80268007 0x341fb81d514d2 0x162ca80030002))) (q (q (w 0xc62003c4cf0075 0xc22083f7099e 0x350400d40098002 0xc00380dc801b) (w 0x110400f800d0002 0x1433c800106ce 0x600286790012 0x2c00040038716)) (q (w 0x1e1c48000800b 0x2004c3850001 0x54000400b8022 0x3e1c38000801b) (w 0x743c0841d03b5 0x34002800709c6 0xb2c00780010016 0x1b9c339877901be))))) (q (q (q (q (w 0x40058005001a 0xf439f4011849e 0xc00385e70bde 0x12843be40138002) (w 0x10740f180ef01fa 0x138c054873f0272 0x24003878100aa 0x2c00680050002)) (q (w 0x1e140098123001e 0x4600086e70022 0x4400ac2cb0001 0x1c01284408023) (w 0x4c09140038006 0x442ca80178f0a 0x5ea008c0010006 0x138c09c801d083a))) (q (q (w 0x3c005800d000a 0x2e00086e7000e 0x24c09c80950cf5 0x1204085873f09c6) (w 0x3c00380050002 0x2a003c1230022 0x75c164400b802a 0x4c003800101a6)) (q (w 0x106c21c87850f02 0x21c20c83e70b36 0x4373800b010a 0x3c00480050022) (w 0x41278016800b 0x50006 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h79 h92 h95 h109 h111 h114 h117 h123 h124 h125 h126 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u60 := (R u124 Z3071 124)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577926 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z963,(R (R Z1979 u55 55) u167 167),(R (R u124 (R Z3123 u92 92) 124) u128 128)⟩,⟨(R Z298 u66 66),Z1216,Z2170,(R Z3897 u79 79)⟩,⟨Z541,Z1406,Z2370,Z3988⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u181 181),Z4086⟩⟩,⟨⟨(R u65 Z115 65),Z1038,Z2020,(R u63 Z3237 63)⟩,⟨Z342,Z1245,(R (R Z2222 u111 111) u123 123),Z3921⟩,⟨Z595,(R (R Z1497 u95 95) u125 125),(R Z2461 u176 176),Z4018⟩,⟨Z793,Z1746,(R u119 (R Z2855 u117 117) 119),Z4116⟩⟩,⟨⟨Z176,(R u82 Z1115 82),Z2053,Z3357⟩,⟨Z405,Z1283,(R u124 Z2259 124),Z3943⟩,⟨Z632,(R u126 Z1539 126),(R u34 (R u18 Z2560 18) 34),Z4038⟩,⟨(R Z825 u79 79),(R u98 Z1827 98),Z2912,(R Z4159 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),(R u119 Z1174 119),(R u109 Z2102 109),Z3644⟩,⟨Z486,(R Z1363 u155 155),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z3965 u79 79)⟩,⟨Z706,(R u63 Z1573 63),(R Z2644 u123 123),Z4062⟩,⟨(R u82 Z907 82),(R Z1901 u117 117),(R u126 Z2998 126),(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z974 18),Z1985,(R u126 Z3220 126)⟩,⟨Z309,Z1223,(R Z2193 u171 171),Z3902⟩,⟨Z548,Z1456,(R u63 Z2388 63),Z3995⟩,⟨Z781,(R u98 (R u65 Z1694 65) 98),(R Z2779 u62 62),(R Z4094 u117 117)⟩⟩,⟨⟨(R u65 Z125 65),Z1063,Z2031,(R u63 Z3243 63)⟩,⟨(R Z351 u79 79),Z1254,Z2230,Z3925⟩,⟨Z604,Z1514,Z2479,Z4022⟩,⟨Z797,Z1779,(R (R Z2881 u55 55) u184 184),Z4121⟩⟩,⟨⟨(R Z189 u66 66),Z1126,Z2058,Z3493⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),(R u124 Z2266 124),Z3947⟩,⟨(R u109 Z653 109),(R u126 Z1545 126),(R (R Z2616 u55 55) u179 179),(R Z4045 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R Z2937 u185 185),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1187,Z2114,Z3729⟩,⟨(R Z507 u66 66),Z1381,Z2344,(R Z3969 u79 79)⟩,⟨Z718,(R Z1629 u160 160),(R u124 Z2681 124),Z4068⟩,⟨Z922,(R u98 Z1932 98),(R u63 Z3030 63),Z922⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1008 82),(R u119 Z1994 119),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z317,Z1227,Z2198,Z3907⟩,⟨(R Z560 u79 79),(R Z1471 u157 157),(R u63 Z2401 63),Z4005⟩,⟨Z785,(R u34 Z1716 34),(R u126 Z2799 126),Z4098⟩⟩,⟨⟨(R u65 Z129 65),Z1076,Z2042,(R u63 Z3273 63)⟩,⟨Z382,Z1265,Z2250,Z3929⟩,⟨(R Z614 u92 92),Z1529,(R (R Z2486 u111 111) u128 128),Z4028⟩,⟨Z817,Z1790,(R u119 Z2888 119),Z4137⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1154 u55 55) u151 151),Z2062,Z3506⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),Z2271,Z3952⟩,⟨(R Z665 u79 79),(R u63 Z1560 63),Z2623,Z4051⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z277,Z1200,(R u98 Z2151 98),Z3817⟩,⟨Z513,(R (R Z1391 u92 92) u123 123),(R u109 Z2359 109),(R Z3975 u79 79)⟩,⟨Z722,(R (R Z1653 u92 92) u95 95),(R u124 Z2691 124),(R Z4074 u117 117)⟩,⟨Z936,(R u98 Z1942 98),(R u63 Z3037 63),Z936⟩⟩⟩,⟨⟨⟨Z88,Z1023,(R Z2006 u111 111),(R u63 Z3232 63)⟩,⟨Z329,Z1235,(R (R Z2217 u111 111) u123 123),Z3914⟩,⟨Z565,Z1481,(R Z2457 u176 176),Z4010⟩,⟨Z789,(R u98 Z1735 98),(R u127 (R u119 Z2841 119) 127),(R Z4109 u117 117)⟩⟩,⟨⟨Z172,(R u82 Z1108 82),Z2046,Z3319⟩,⟨Z401,Z1274,(R u124 Z2255 124),Z3936⟩,⟨Z618,Z1534,(R (R Z2537 u114 114) u117 117),Z4034⟩,⟨Z821,Z1796,(R u119 Z2895 119),(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),(R u119 Z1162 119),Z2093,Z3613⟩,⟨(R u65 Z450 65),Z1341,(R u109 Z2320 109),Z3958⟩,⟨Z701,(R u63 Z1568 63),Z2630,Z4056⟩,⟨(R u82 Z901 82),(R u109 Z1880 109),Z2965,(R u82 Z901 82)⟩⟩,⟨⟨Z289,Z1212,(R u98 Z2158 98),Z3866⟩,⟨Z522,Z1397,(R u126 (R u109 Z2365 109) 126),Z3981⟩,⟨(R Z747 u143 143),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2709,Z4080⟩,⟨Z951,(R u98 Z1949 98),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z951⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z966,(R (R Z1982 u55 55) u167 167),(R u63 Z3135 63)⟩,⟨(R Z299 u66 66),Z1217,Z2180,Z3899⟩,⟨Z542,Z1411,(R u126 Z2371 126),Z3991⟩,⟨Z778,(R u34 (R u1 Z1669 1) 34),Z2753,Z4091⟩⟩,⟨⟨(R u65 Z116 65),Z1039,Z2021,(R u63 Z3239 63)⟩,⟨(R Z347 u79 79),Z1247,Z2223,Z3922⟩,⟨Z596,(R (R Z1499 u95 95) u125 125),Z2472,Z4019⟩,⟨Z794,Z1763,Z2859,Z4118⟩⟩,⟨⟨Z184,(R u82 Z1119 82),Z2054,Z3422⟩,⟨Z406,Z1285,(R u124 Z2261 124),Z3944⟩,⟨Z650,Z1540,Z2594,Z4039⟩,⟨(R Z826 u79 79),(R u98 Z1828 98),(R Z2933 u185 185),Z4162⟩⟩,⟨⟨(R u65 Z233 65),(R Z1176 u95 95),(R u109 Z2103 109),Z3651⟩,⟨Z489,(R Z1364 u155 155),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z3966 u79 79)⟩,⟨Z714,Z1606,Z2647,Z4065⟩,⟨(R u82 Z910 82),Z1905,(R u126 (R u124 Z3003 124) 126),(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z997 82),(R u119 Z1987 119),(R u126 Z3221 126)⟩,⟨Z310,Z1224,(R Z2194 u171 171),Z3903⟩,⟨Z554,(R Z1468 u157 157),(R u63 Z2390 63),Z3996⟩,⟨Z782,(R u98 (R u65 Z1695 65) 98),(R u126 Z2793 126),Z4095⟩⟩,⟨⟨(R u65 Z126 65),(R Z1071 u117 117),Z2039,(R u63 Z3246 63)⟩,⟨(R Z352 u79 79),Z1260,Z2236,Z3926⟩,⟨Z606,(R Z1525 u62 62),(R (R Z2482 u111 111) u128 128),Z4023⟩,⟨Z814,Z1780,(R (R Z2883 u55 55) u184 184),Z4133⟩⟩,⟨⟨(R Z190 u66 66),Z1129,Z2059,Z3495⟩,⟨(R u65 Z437 65),(R u82 Z1319 82),Z2267,Z3948⟩,⟨(R u109 Z654 109),(R u126 Z1546 126),(R (R Z2619 u55 55) u179 179),Z4046⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R Z2938 u185 185),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z244,Z1190,(R u34 Z2128 34),Z3756⟩,⟨(R Z509 u66 66),(R (R Z1388 u92 92) u95 95),(R u109 Z2356 109),(R Z3970 u79 79)⟩,⟨Z719,(R Z1630 u160 160),(R u124 Z2682 124),Z4070⟩,⟨Z924,(R u98 Z1936 98),(R u63 Z3031 63),Z924⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1009 82),(R u119 Z1996 119),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z318,Z1228,Z2200,Z3909⟩,⟨(R Z561 u79 79),(R Z1473 u157 157),(R u63 Z2402 63),Z4006⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),(R (R Z2802 u114 114) u117 117),Z4103⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1081 18),Z2043,(R u63 Z3274 63)⟩,⟨Z389,Z1267,(R u124 Z2252 124),Z3931⟩,⟨(R Z615 u92 92),(R u126 Z1530 126),(R Z2487 u128 128),(R Z4029 u117 117)⟩,⟨Z818,Z1792,(R u119 Z2889 119),Z4138⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1155 u55 55) u151 151),Z2063,Z3560⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),(R u109 Z2307 109),Z3955⟩,⟨Z671,(R u63 Z1562 63),Z2624,Z4052⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,(R (R Z2960 u123 123) u125 125),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z282,Z1202,(R u98 Z2152 98),Z3823⟩,⟨Z517,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u126 (R u109 Z2361 109) 126),(R (R Z3976 u79 79) u117 117)⟩,⟨Z723,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u124 Z2693 124),Z4075⟩,⟨Z941,(R u98 Z1943 98),(R Z3042 u60 60),Z941⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1025,Z2011,(R u63 Z3233 63)⟩,⟨Z330,Z1236,(R Z2218 u111 111),Z3915⟩,⟨Z575,Z1490,(R Z2458 u176 176),Z4011⟩,⟨Z790,(R u98 Z1736 98),(R u127 (R u119 Z2849 119) 127),Z4110⟩⟩,⟨⟨Z173,(R u82 Z1109 82),Z2047,Z3325⟩,⟨Z402,Z1277,Z2256,Z3937⟩,⟨Z619,(R u126 Z1535 126),(R Z2538 u114 114),Z4035⟩,⟨Z822,Z1799,Z2897,Z4154⟩⟩,⟨⟨(R u65 Z226 65),(R u119 Z1165 119),Z2094,Z3633⟩,⟨(R u65 Z452 65),Z1350,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3962 u79 79)⟩,⟨Z703,(R u63 Z1569 63),(R u119 Z2632 119),Z4059⟩,⟨(R u82 Z902 82),Z1882,(R u126 (R u124 Z2992 124) 126),(R u82 Z902 82)⟩⟩,⟨⟨Z293,Z1213,(R u98 Z2160 98),Z3868⟩,⟨Z524,Z1399,(R u126 Z2367 126),Z3982⟩,⟨(R Z748 u143 143),Z1659,(R (R Z2721 u55 55) u181 181),Z4081⟩,⟨Z952,(R u98 Z1950 98),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z952⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z969,(R (R Z1983 u55 55) u167 167),(R u63 Z3137 63)⟩,⟨Z300,Z1218,Z2190,Z3900⟩,⟨Z546,(R Z1418 u60 60),(R u126 Z2374 126),Z3992⟩,⟨Z779,(R u98 (R u65 Z1689 65) 98),Z2756,Z4092⟩⟩,⟨⟨(R u65 Z117 65),Z1051,Z2025,(R u63 Z3240 63)⟩,⟨(R Z348 u79 79),Z1248,Z2224,Z3923⟩,⟨Z598,Z1500,Z2474,Z4020⟩,⟨Z795,Z1768,Z2874,(R Z4119 u117 117)⟩⟩,⟨⟨Z185,(R u82 Z1120 82),Z2055,Z3488⟩,⟨(R u1 Z417 1),Z1286,Z2262,Z3945⟩,⟨(R u109 Z651 109),(R u126 Z1541 126),Z2603,Z4041⟩,⟨(R Z827 u79 79),(R u98 Z1829 98),(R Z2934 u185 185),(R Z827 u79 79)⟩⟩,⟨⟨(R u65 Z237 65),Z1182,Z2106,Z3670⟩,⟨Z497,(R Z1366 u155 155),Z2329,(R Z3967 u79 79)⟩,⟨Z716,Z1619,(R Z2671 u60 60),Z4066⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1910 34),(R u126 (R u124 Z3004 124) 126),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z999 82),Z1988,(R u126 Z3222 126)⟩,⟨Z314,Z1225,(R Z2195 u171 171),Z3905⟩,⟨Z558,(R Z1469 u157 157),(R u63 Z2392 63),Z3999⟩,⟨Z783,(R u34 Z1714 34),(R u126 Z2794 126),Z4096⟩⟩,⟨⟨(R u65 Z127 65),(R Z1072 u117 117),Z2040,(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨Z353,Z1262,Z2241,Z3927⟩,⟨(R Z612 u92 92),Z1527,(R (R Z2484 u111 111) u128 128),Z4025⟩,⟨Z815,Z1781,(R (R Z2884 u55 55) u184 184),Z4135⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1151 u55 55) u151 151),Z2060,Z3496⟩,⟨(R u65 Z440 65),(R u82 Z1322 82),(R u124 Z2268 124),Z3949⟩,⟨(R u109 Z663 109),Z1547,(R (R Z2620 u55 55) u179 179),Z4047⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),Z2947,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z275,Z1191,(R u98 Z2145 98),Z3793⟩,⟨(R Z510 u66 66),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u109 Z2357 109),(R Z3972 u79 79)⟩,⟨Z720,(R Z1631 u160 160),Z2683,Z4071⟩,⟨Z934,(R u98 Z1937 98),(R u63 Z3035 63),Z934⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1012 82),Z1997,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z319,Z1230,Z2205,Z3912⟩,⟨(R Z563 u79 79),Z1478,Z2435,(R Z4007 u117 117)⟩,⟨Z787,(R u98 Z1730 98),(R u127 (R u119 Z2837 119) 127),Z4105⟩⟩,⟨⟨Z139,(R u82 Z1103 82),Z2044,Z3317⟩,⟨Z391,Z1268,Z2253,Z3934⟩,⟨(R Z616 u92 92),Z1532,Z2488,Z4030⟩,⟨Z819,Z1794,(R u119 Z2891 119),(R Z4143 u117 117)⟩⟩,⟨⟨(R u1 Z213 1),Z1156,Z2064,Z3582⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),(R u109 Z2309 109),(R Z3956 u117 117)⟩,⟨Z681,(R u63 Z1563 63),(R u119 Z2626 119),Z4053⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,(R (R Z2961 u123 123) u125 125),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z287,Z1210,(R u98 Z2154 98),Z3850⟩,⟨Z518,(R (R Z1393 u95 95) u123 123),(R u126 (R u109 Z2363 109) 126),(R Z3977 u79 79)⟩,⟨(R Z745 u143 143),(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2696 u114 114),Z4076⟩,⟨Z948,(R u98 Z1944 98),(R u124 Z3111 124),Z948⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1027,Z2016,(R u63 Z3235 63)⟩,⟨Z332,Z1239,(R (R Z2219 u111 111) u123 123),Z3918⟩,⟨(R Z587 u140 140),(R (R Z1495 u95 95) u125 125),(R Z2459 u176 176),Z4012⟩,⟨Z791,(R u98 Z1739 98),(R u127 (R u119 Z2850 119) 127),Z4111⟩⟩,⟨⟨Z174,(R u82 Z1113 82),Z2051,Z3327⟩,⟨Z403,Z1280,(R u124 Z2257 124),(R Z3940 u79 79)⟩,⟨Z621,(R u126 Z1536 126),(R (R Z2539 u114 114) u117 117),Z4036⟩,⟨Z823,(R u34 Z1813 34),Z2901,Z4155⟩⟩,⟨⟨(R u65 Z227 65),(R u119 Z1168 119),(R u109 Z2096 109),Z3637⟩,⟨Z455,Z1356,(R (R u109 Z2324 109) u111 111),(R Z3963 u79 79)⟩,⟨Z704,(R u63 Z1571 63),(R u119 Z2633 119),(R Z4060 u117 117)⟩,⟨(R u82 Z903 82),(R u109 Z1887 109),(R u124 Z2994 124),(R u82 Z903 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1214,(R u98 Z2161 98),Z3895⟩,⟨Z531,Z1400,Z2368,Z3984⟩,⟨(R Z749 u143 143),(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u181 181),Z4082⟩,⟨Z960,Z1955,(R u124 (R (R Z3121 u92 92) u123 123) 124),Z960⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z970,(R (R Z1984 u55 55) u167 167),(R u63 Z3139 63)⟩,⟨Z308,Z1222,(R Z2191 u171 171),Z3901⟩,⟨Z547,Z1447,(R u126 Z2375 126),Z3994⟩,⟨Z780,(R u98 (R u65 Z1692 65) 98),Z2757,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z118 65),Z1057,Z2028,(R u63 Z3242 63)⟩,⟨(R Z350 u79 79),Z1251,Z2228,Z3924⟩,⟨Z600,Z1503,Z2476,Z4021⟩,⟨Z796,Z1777,(R (R Z2880 u55 55) u184 184),Z4120⟩⟩,⟨⟨Z187,(R u82 Z1121 82),Z2057,Z3489⟩,⟨(R u1 Z426 1),Z1288,(R u124 Z2265 124),Z3946⟩,⟨Z652,(R u126 Z1542 126),(R (R Z2615 u55 55) u179 179),Z4044⟩,⟨(R Z828 u79 79),(R u98 Z1836 98),(R Z2935 u185 185),(R Z828 u79 79)⟩⟩,⟨⟨(R u65 Z238 65),Z1184,(R u109 Z2109 109),Z3725⟩,⟨Z498,(R Z1367 u155 155),Z2342,(R Z3968 u79 79)⟩,⟨Z717,(R Z1628 u160 160),(R u124 Z2678 124),Z4067⟩,⟨Z917,(R u34 Z1917 34),(R u63 Z3029 63),Z917⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1000 82),(R u119 Z1990 119),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z315,Z1226,(R Z2196 u171 171),Z3906⟩,⟨(R Z559 u79 79),(R Z1470 u157 157),(R u63 Z2399 63),Z4000⟩,⟨Z784,(R u34 Z1715 34),Z2795,Z4097⟩⟩,⟨⟨(R u65 Z128 65),(R Z1074 u117 117),Z2041,(R u63 Z3272 63)⟩,⟨Z380,Z1264,(R Z2247 u60 60),Z3928⟩,⟨Z613,Z1528,(R (R Z2485 u111 111) u128 128),Z4026⟩,⟨Z816,Z1789,(R u119 Z2886 119),(R Z4136 u117 117)⟩⟩,⟨⟨Z194,(R (R Z1153 u55 55) u151 151),Z2061,Z3498⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),(R u124 Z2269 124),Z3950⟩,⟨(R u109 Z664 109),(R u63 Z1557 63),(R u119 Z2621 119),Z4050⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z2948,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z276,Z1192,(R u98 Z2148 98),Z3794⟩,⟨Z512,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u126 (R u109 Z2358 109) 126),(R Z3973 u79 79)⟩,⟨Z721,Z1646,(R u124 Z2690 124),Z4073⟩,⟨Z935,(R u98 Z1938 98),(R u63 Z3036 63),Z935⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1021 u92 92),(R u119 Z2000 119),(R (R u126 Z3229 126) u128 128)⟩,⟨Z320,Z1231,Z2211,(R Z3913 u117 117)⟩,⟨(R Z564 u79 79),Z1479,(R Z2456 u176 176),(R Z4008 u117 117)⟩,⟨Z788,(R u98 Z1731 98),(R u127 (R u119 Z2840 119) 127),Z4108⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1107 82),Z2045,Z3318⟩,⟨Z400,Z1273,Z2254,(R Z3935 u117 117)⟩,⟨(R Z617 u92 92),(R u126 Z1533 126),Z2499,Z4031⟩,⟨Z820,Z1795,(R u119 Z2892 119),Z4147⟩⟩,⟨⟨(R u65 Z221 65),(R u119 Z1159 119),(R u109 Z2091 109),Z3602⟩,⟨(R u65 Z449 65),(R Z1337 u92 92),(R u109 Z2311 109),Z3957⟩,⟨Z700,(R u63 Z1566 63),(R u119 Z2627 119),Z4054⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1877 u45 45),(R (R Z2964 u123 123) u125 125),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z288,Z1211,(R u98 Z2157 98),Z3857⟩,⟨Z519,Z1395,(R u109 Z2364 109),(R Z3978 u79 79)⟩,⟨(R Z746 u143 143),(R (R Z1656 u95 95) u128 128),Z2706,Z4079⟩,⟨Z949,(R u98 Z1948 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z949⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1037,Z2019,(R u63 Z3236 63)⟩,⟨Z333,Z1242,(R (R Z2221 u111 111) u123 123),(R Z3919 u79 79)⟩,⟨Z593,(R (R Z1496 u95 95) u125 125),(R Z2460 u176 176),Z4017⟩,⟨Z792,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u127 (R u119 Z2852 119) 127),Z4115⟩⟩,⟨⟨Z175,(R u82 Z1114 82),Z2052,Z3328⟩,⟨Z404,Z1282,Z2258,Z3942⟩,⟨Z630,Z1538,(R u34 (R u18 Z2557 18) 34),Z4037⟩,⟨(R Z824 u79 79),(R u98 Z1826 98),(R Z2911 u128 128),(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),(R u119 Z1171 119),(R u109 Z2097 109),Z3641⟩,⟨Z463,Z1361,(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z3964 u79 79)⟩,⟨Z705,(R u63 Z1572 63),(R u119 Z2639 119),Z4061⟩,⟨(R u82 Z906 82),(R u109 Z1893 109),(R u124 Z2995 124),(R u82 Z906 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1215,(R u98 Z2163 98),Z3896⟩,⟨Z536,Z1402,(R u126 Z2369 126),Z3986⟩,⟨(R Z750 u143 143),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u181 181),Z4085⟩,⟨Z961,Z1958,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
