import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1968144 : Store4 := (node (node (node (node (node (lf 155655) (lf 11289920813158069854226) (lf 1612345848116297798) (lf 3219847)) (node (lf 5570453523) (lf 136902151184537) (lf 1135039063399170220) (lf 136352327729216)) (node (lf 990878240020267148) (lf 7047159881) (lf 139104664527069) (lf 990878240020267148)) (node (lf 10994520702001000833034) (lf 16443449557) (lf 3350935) (lf 10994520702001000833034))) (node (node (lf 10134610055) (lf 4094107701) (lf 66528037642281) (lf 1523770)) (node (lf 3691175943) (lf 102816351084699) (lf 1666395090623021106) (lf 138555109113976)) (node (lf 4362346521) (lf 7181262859) (lf 3162371) (lf 4362346521)) (node (lf 4094009387) (lf 8120901705) (lf 3457359) (lf 4094009387))) (node (node (lf 10403029131) (lf 1396146124410372118) (lf 1117024664621220008) (lf 136349643374616)) (node (lf 119309428072601) (lf 68723839311901) (lf 136905641320629) (lf 119309428072601)) (node (lf 127005338443943) (lf 14832738445) (lf 3408159) (lf 127005338443943)) (node (lf 1360112928808026126) (lf 190221686226970) (lf 3539297) (lf 1360112928808026126))) (node (node (lf 3154239499) (lf 35737953542169) (lf 68727060930605) (lf 126456051843126)) (node (lf 102814874558611) (lf 1745097) (lf 13872528070710125199416) (lf 102814874558611)) (node (lf 7046832169) (lf 7718215763) (lf 3408175) (lf 7046832169)) (node (lf 106114751783081) (lf 6241853473) (lf 3375473) (lf 106114751783081)))) (node (node (node (lf 1204363) (lf 133603213615283) (lf 128108608643271) (lf 3473789)) (node (lf 12013723795) (lf 9150449853405433594008) (lf 13577380161132188794928) (lf 133056342933606)) (node (lf 157232310468630) (lf 13490512009) (lf 16980476124) (lf 157232310468630)) (node (lf 129204361732267) (lf 16443416725) (lf 3506497) (lf 129204361732267))) (node (node (lf 13356032135) (lf 12416622771) (lf 132506789404841) (lf 1966192)) (node (lf 10268893319) (lf 102816283967642) (lf 133605898215603) (lf 10268893319)) (node (lf 12886220952) (lf 1679437) (lf 3293443) (lf 12886220952)) (node (lf 11879686315) (lf 16711885013) (lf 3359067) (lf 11879686315))) (node (node (lf 11476787339) (lf 101167352135846) (lf 1630361895557480490) (lf 105563585773596)) (node (lf 7969822186296669536392) (lf 35738221944865) (lf 139104933028021) (lf 7969822186296669536392)) (node (lf 127005875364007) (lf 183623811153990) (lf 3522847) (lf 127005875364007)) (node (lf 96768768688294) (lf 761933) (lf 3506535) (lf 96768768688294))) (node (node (lf 385039) (lf 136901614297269) (lf 132507057873101) (lf 136351656640566)) (node (lf 102265051635850) (lf 6912811079) (lf 136905641238713) (lf 102265051635850)) (node (lf 12416589993) (lf 16309182611) (lf 3162419) (lf 12416589993)) (node (lf 132504104607913) (lf 1585337443753328672) (lf 3482023) (lf 132504104607913)))) (node (node (node (lf 1543626759) (lf 133602945163411) (lf 127558852821190) (lf 3441023)) (node (lf 14161436819) (lf 1531963) (lf 132506990739664) (lf 133056611369066)) (node (lf 1318945) (lf 15638143177) (lf 1056893) (lf 1318945)) (node (lf 102816082649227) (lf 1777815) (lf 3195205) (lf 102816082649227))) (node (node (lf 92369178402950) (lf 16443187381) (lf 136905372803273) (lf 85772107743256)) (node (lf 819738705199775878) (lf 68723839311931) (lf 133605831098546) (lf 819738705199775878)) (node (lf 1482921) (lf 7315628109) (lf 3482023) (lf 1482921)) (node (lf 15906250925) (lf 16711884953) (lf 3539291) (lf 15906250925))) (node (node (lf 13624500363) (lf 1515577) (lf 129758144512202) (lf 133051376877596)) (node (lf 3959660571) (lf 106115288670369) (lf 1117027414004367540) (lf 3959660571)) (node (lf 1035927981531660455) (lf 1712209) (lf 3260709) (lf 1035927981531660455)) (node (lf 1450033) (lf 8389369885) (lf 3359083) (lf 1450033))) (node (node (lf 11678113926) (lf 101717107875993) (lf 130307900154029) (lf 128655343566906)) (node (lf 88521223397525) (lf 13490512007) (lf 136905574121656) (lf 88521223397525)) (node (lf 15637881001) (lf 6241853525) (lf 3424567) (lf 15637881001)) (node (lf 1080969475564880040) (lf 63229100089443) (lf 3424627) (lf 1080969475564880040)))) (node (node (node (lf 9597689991) (lf 1089973376486105234) (lf 1908841) (lf 1245208)) (node (lf 1677910035) (lf 1414163272303001642) (lf 1990771) (lf 136355548954736)) (node (lf 270361) (lf 1663051) (lf 8658034753) (lf 270361)) (node (lf 837765199746654346) (lf 118761350283414) (lf 3211591) (lf 837765199746654346))) (node (node (lf 1006739467) (lf 11437233557518980268054) (lf 1117024664621465800) (lf 126454038577176)) (node (lf 101715631349911) (lf 35738221977629) (lf 13724918087124272185396) (lf 101715631349911)) (node (lf 56628540203047) (lf 13758980237) (lf 3211543) (lf 56628540203047)) (node (lf 26941189349415) (lf 6241804363) (lf 3440993) (lf 26941189349415))) (node (node (lf 112711552966797) (lf 35737953558553) (lf 1941613) (lf 136351119769646)) (node (lf 221203) (lf 12953452704) (lf 66528306077785) (lf 221203)) (node (lf 3288670247) (lf 14027423944) (lf 3244331) (lf 3288670247)) (node (lf 62126769446957) (lf 121510263619740) (lf 3539307) (lf 62126769446957))) (node (node (lf 1812127763) (lf 136902151184565) (lf 139104127393965) (lf 138550948364346)) (node (lf 720662262378037388) (lf 5973286983) (lf 68727329366077) (lf 720662262378037388)) (node (lf 58827026571307) (lf 14832804051) (lf 3391803) (lf 58827026571307)) (node (lf 63225610018867) (lf 15705358563) (lf 3375481) (lf 63225610018867))))) (node (node (node (node (lf 141838208024582) (lf 11289920815357093109778) (lf 1612345848116297766) (lf 3375485)) (node (lf 10403094675) (lf 136901614182553) (lf 1974385) (lf 138551351017536)) (node (lf 990879889489035404) (lf 14027399367) (lf 139104597410012) (lf 990879889489035404)) (node (lf 10994736874783114616842) (lf 14564368533) (lf 3375425) (lf 10994736874783114616842))) (node (node (lf 11208351879) (lf 7852204085) (lf 13282160193960348811304) (lf 1572928)) (node (lf 10256632912558071889926) (lf 12550815914) (lf 134706483716307) (lf 10256632912558071889926)) (node (lf 106113677893785) (lf 129206375243915) (lf 3187075) (lf 106113677893785)) (node (lf 4094042157) (lf 5973286937) (lf 3490127) (lf 4094042157))) (node (node (lf 11476770955) (lf 101717107957927) (lf 1925227) (lf 138548666662936)) (node (lf 6789122479188201341064) (lf 95509714816837451367415836) (lf 139104664576213) (lf 6789122479188201341064)) (node (lf 100616656707719) (lf 15906480269) (lf 3440927) (lf 100616656707719)) (node (lf 97318524510375) (lf 190221015138330) (lf 3342691) (lf 97318524510375))) (node (node (lf 122891) (lf 66524816023577) (lf 13429734148749316948012) (lf 128655075131446)) (node (lf 102814874558603) (lf 1745101) (lf 13872528070710125068344) (lf 102814874558603)) (node (lf 11879653543) (lf 7718199315) (lf 3457327) (lf 11879653543)) (node (lf 132503030849705) (lf 8657805393) (lf 3408241) (lf 132503030849705)))) (node (node (node (lf 9799024774) (lf 133602810945683) (lf 128108608643239) (lf 3359103)) (node (lf 14161207443) (lf 9150418326558640242840) (lf 13577380161131920359472) (lf 136354877866086)) (node (lf 157232310468622) (lf 14564335817) (lf 3129472) (lf 157232310468622)) (node (lf 102815948431499) (lf 1777875) (lf 3522881) (lf 102815948431499))) (node (node (lf 7305658333200028598407) (lf 12148170901) (lf 136904835915977) (lf 1982578)) (node (lf 12282175639) (lf 35738222026805) (lf 134156727894226) (lf 12282175639)) (node (lf 434221) (lf 5436448843) (lf 3326211) (lf 434221)) (node (lf 11611234445) (lf 14564368537) (lf 3391835) (lf 11611234445))) (node (node (lf 13624270987) (lf 101167352135830) (lf 130307900334283) (lf 126454307012636)) (node (lf 7969822190145161576584) (lf 11806492703664571351072) (lf 136905641074869) (lf 7969822190145161576584)) (node (lf 127005338427527) (lf 183623811153934) (lf 3178789) (lf 127005338427527)) (node (lf 96768768688270) (lf 1024093) (lf 3539303) (lf 96768768688270))) (node (node (lf 95667109314694) (lf 106115288719529) (lf 132507057873069) (lf 138550679928886)) (node (lf 102264984453258) (lf 6912794631) (lf 136905641107641) (lf 102264984453258)) (node (lf 11879653513) (lf 133055135768722) (lf 3277107) (lf 11879653513)) (node (lf 864788446912544936) (lf 1585337443753263136) (lf 3506545) (lf 864788446912544936)))) (node (node (node (lf 4764852231) (lf 133603213598867) (lf 127558852821158) (lf 3473791)) (node (lf 954862087250813074) (lf 33539064487979) (lf 132506990739632) (lf 136355146301546)) (node (lf 2214830105) (lf 14564270217) (lf 8658067521) (lf 2214830105)) (node (lf 129205167055019) (lf 1728711) (lf 3227973) (lf 129205167055019))) (node (node (lf 109962438189190) (lf 16443154581) (lf 136905372803241) (lf 100065759117336)) (node (lf 1253401) (lf 68723570860085) (lf 2007157) (lf 1253401)) (node (lf 1482925) (lf 14027432139) (lf 3514795) (lf 1482925)) (node (lf 15906218125) (lf 136903762026649) (lf 3318163) (lf 15906218125))) (node (node (lf 7453250302387237781643) (lf 35737953558581) (lf 129758144512170) (lf 136349911810076)) (node (lf 237595) (lf 106115221553312) (lf 1135041812513849524) (lf 237595)) (node (lf 1035923583082487942) (lf 663629) (lf 3309861) (lf 1035923583082487942)) (node (lf 35737416622125) (lf 139103053717661) (lf 3391851) (lf 35737416622125))) (node (node (lf 1204243) (lf 136901614297257) (lf 139104396091597) (lf 131953878499386)) (node (lf 121506840682651) (lf 15503777927) (lf 136905573990584) (lf 121506840682651)) (node (lf 15637749897) (lf 7852466261) (lf 3506487) (lf 15637749897)) (node (lf 1080969475564863656) (lf 194620672491619) (lf 3309941) (lf 1080969475564863656)))) (node (node (node (lf 10134560903) (lf 1482805) (lf 66528037642343) (lf 1277980)) (node (lf 1677910023) (lf 1414163272303001626) (lf 1666395641519816786) (lf 138554572243056)) (node (lf 532513) (lf 630859) (lf 1056881) (lf 532513)) (node (lf 1053937981860438154) (lf 1777753) (lf 3342663) (lf 1053937981860438154))) (node (node (lf 1812062219) (lf 1396146674501828646) (lf 1117024664621465768) (lf 128653061865496)) (node (lf 101715631349909) (lf 68723839311925) (lf 13724936103172250435636) (lf 101715631349909)) (node (lf 10847144912192706764806) (lf 14832771277) (lf 3490073) (lf 10847144912192706764806)) (node (lf 26941189316623) (lf 6241738779) (lf 3473761) (lf 26941189316623))) (node (node (lf 94568470126730) (lf 66524816023607) (lf 68727060930667) (lf 138550143057966)) (node (lf 3959644171) (lf 106115221553312) (lf 66528305946681) (lf 3959644171)) (node (lf 3825541159) (lf 16107839692) (lf 3309867) (lf 3825541159)) (node (lf 62126769446953) (lf 138553297895580) (lf 3244397) (lf 62126769446953))) (node (node (lf 3422740499) (lf 136901614280857) (lf 1135039063399415980) (lf 126456722931776)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 14020102025498824900700) (lf 8117288054694580748428)) (node (lf 58827831877675) (lf 16443416787) (lf 3506491) (lf 58827831877675)) (node (lf 32439284424723) (lf 16242229475) (lf 3424633) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 102816619602099) (lf 1612345848116068390) (lf 3391869)) (node (lf 12013707411) (lf 7084382990303170461848) (lf 13577380161132188991568) (lf 128658296356966)) (node (lf 2214813711) (lf 14564270279) (lf 16980541676) (lf 2214813711)) (node (lf 102816082665643) (lf 16443482325) (lf 3408193) (lf 102816082665643))) (node (node (lf 13355835527) (lf 4094074901) (lf 136905372803303) (lf 1884262)) (node (lf 10268893331) (lf 12550815898) (lf 134706483716275) (lf 10268893331)) (node (lf 10805805208) (lf 13691871370) (lf 3195139) (lf 10805805208)) (node (lf 7315267629) (lf 8120901657) (lf 3162451) (lf 7315267629))) (node (node (lf 13624254603) (lf 101717107957911) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 7969714099905612644488) (lf 1581121) (lf 139104664576181) (lf 7969714099905612644488)) (node (lf 127005875314855) (lf 8707854109071898132620) (lf 3473695) (lf 127005875314855)) (node (lf 97318524510351) (lf 1810525) (lf 3424615) (lf 97318524510351))) (node (node (lf 3154239495) (lf 106115288719541) (lf 13429788191944845393964) (lf 131953610063926)) (node (lf 85772310036618) (lf 14228750536) (lf 13872528070709319761976) (lf 85772310036618)) (node (lf 12416524455) (lf 1522279351851835410) (lf 3506479) (lf 12416524455)) (node (lf 132504104607919) (lf 5973352481) (lf 3441009) (lf 132504104607919)))) (node (node (node (lf 1105927) (lf 102816619585683) (lf 128108608413863) (lf 3383707)) (node (lf 12013756563) (lf 9150449853405433495704) (lf 132507057856689) (lf 138553901154406)) (node (lf 157232310435854) (lf 15638077641) (lf 8658067577) (lf 157232310435854)) (node (lf 129205167038635) (lf 14564352151) (lf 3547567) (lf 129205167038635))) (node (node (lf 92919001325703) (lf 16443154611) (lf 136904835915945) (lf 2031736)) (node (lf 12282159251) (lf 35738222026797) (lf 134156727894194) (lf 12282159251)) (node (lf 160532187676712) (lf 6241755211) (lf 3350935) (lf 160532187676712)) (node (lf 15906218155) (lf 16711885001) (lf 3473755) (lf 15906218155))) (node (node (lf 11476885643) (lf 101167352037526) (lf 130307900334251) (lf 128653330300956)) (node (lf 7969822190145161560200) (lf 11806492703664571285536) (lf 139104664330421) (lf 7969822190145161560200)) (node (lf 127005875298439) (lf 183623811121166) (lf 3195173) (lf 127005875298439)) (node (lf 96768768655502) (lf 761885) (lf 3178857) (lf 96768768655502))) (node (node (lf 9597698182) (lf 106115288719513) (lf 139104127639757) (lf 105565599039546)) (node (lf 85837127663781805736280084) (lf 1468229558448218118) (lf 136904835801273) (lf 85837127663781805736280084)) (node (lf 15637815465) (lf 5973385299) (lf 3309875) (lf 15637815465)) (node (lf 1080961229026328744) (lf 1585337443484827680) (lf 3539313) (lf 1080961229026328744)))) (node (node (node (lf 2617434119) (lf 837769598330101906) (lf 127558852591782) (lf 3506559)) (node (lf 954862087519248530) (lf 33539064487963) (lf 132506990543024) (lf 138554169589866)) (node (lf 270365) (lf 15638012041) (lf 8658034801) (lf 270365)) (node (lf 129204361715851) (lf 1728663) (lf 3293509) (lf 129204361715851))) (node (node (lf 109962438312073) (lf 1499191) (lf 132506789159081) (lf 102264782405656)) (node (lf 84628054252200188107210772) (lf 68723570860077) (lf 68727597867123) (lf 84628054252200188107210772)) (node (lf 12081004712) (lf 14832738507) (lf 3547567) (lf 12081004712)) (node (lf 1062946280693907596) (lf 136903761928345) (lf 3375457) (lf 1062946280693907596))) (node (node (lf 95118293049483) (lf 66524279136309) (lf 129758144315562) (lf 138548935098396)) (node (lf 3959660571) (lf 12953518256) (lf 1135043461982617780) (lf 3959660571)) (node (lf 1035927981128999046) (lf 663625) (lf 3326245) (lf 1035927981128999046)) (node (lf 35737416622121) (lf 139103053652125) (lf 3457387) (lf 35737416622121))) (node (node (lf 1543675923) (lf 136901614297241) (lf 139104396091565) (lf 133053390143546)) (node (lf 121506572230805) (lf 126457260597382) (lf 136904768684216) (lf 121506572230805)) (node (lf 8560118009301034123400) (lf 7852433429) (lf 3522871) (lf 8560118009301034123400)) (node (lf 1466419) (lf 194621209362531) (lf 3342709) (lf 1466419)))) (node (node (node (lf 11208302727) (lf 4094074931) (lf 66527500755017) (lf 1425454)) (node (lf 3691192343) (lf 1414163272302936090) (lf 1666395641519816754) (lf 136355683172466)) (node (lf 35736342732825) (lf 876619) (lf 8657969217) (lf 35736342732825)) (node (lf 1053944578930204810) (lf 8120901717) (lf 3359055) (lf 1053944578930204810))) (node (node (lf 2885804043) (lf 1396146674501828630) (lf 1080992019110232232) (lf 131951596797976)) (node (lf 119307817394325) (lf 35738221912093) (lf 139104933028083) (lf 119307817394325)) (node (lf 100617059377319) (lf 15906513101) (lf 3490077) (lf 100617059377319)) (node (lf 1360113478899417102) (lf 190221686292554) (lf 3490145) (lf 1360113478899417102))) (node (node (lf 112161729912970) (lf 66524279136297) (lf 68726792478797) (lf 102266795671606)) (node (lf 221195) (lf 178126521466952) (lf 66527500640313) (lf 221195)) (node (lf 3825606697) (lf 16107839688) (lf 3326251) (lf 3825606697)) (node (lf 106114751783085) (lf 138553297830044) (lf 3309933) (lf 106114751783085))) (node (node (lf 5570224147) (lf 106115288604825) (lf 1080994218401956012) (lf 128655746220096)) (node (lf 990879889489084564) (lf 5973352521) (lf 14020102025498824769596) (lf 990879889489084564)) (node (lf 58827831894059) (lf 14295916693) (lf 3522875) (lf 58827831894059)) (node (lf 63225878470707) (lf 16242262243) (lf 3449251) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 133602945179827) (lf 1612345298024710182) (lf 3416479)) (node (lf 10403111059) (lf 9150449853405433594024) (lf 13577380161132188991536) (lf 131956831289446)) (node (lf 1812127759) (lf 15638012103) (lf 16980541660) (lf 1812127759)) (node (lf 96218878664843) (lf 14832803989) (lf 3473729) (lf 96218878664843))) (node (node (lf 11208417415) (lf 7852236853) (lf 132506789404873) (lf 1917034)) (node (lf 100615582834823) (lf 12550750362) (lf 134706483585203) (lf 100615582834823)) (node (lf 12886220956) (lf 15705137290) (lf 3285391) (lf 12886220956)) (node (lf 7315365933) (lf 12691900403601361141784) (lf 3211609) (lf 7315365933))) (node (node (lf 10403045515) (lf 100617327796375) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 7969822190145161576596) (lf 35738222010417) (lf 139104933028053) (lf 7969822190145161576596)) (node (lf 100617059360903) (lf 5436432399) (lf 3490079) (lf 100617059360903)) (node (lf 97318524477583) (lf 761941) (lf 3457383) (lf 97318524477583))) (node (node (lf 122887) (lf 101717107974297) (lf 139104396091627) (lf 133053121708086)) (node (lf 102265051635858) (lf 1630279) (lf 136905641238745) (lf 102265051635858)) (node (lf 15637749927) (lf 16309199059) (lf 3522863) (lf 15637749927)) (node (lf 132504104607917) (lf 1585337443753328720) (lf 3457393) (lf 132504104607917)))) (node (node (node (lf 1006706695) (lf 133603213631667) (lf 127008828350631) (lf 3408255)) (node (lf 14161240211) (lf 9150449853405299277976) (lf 132507057660081) (lf 131957099724906)) (node (lf 157231907782670) (lf 14027399305) (lf 8658067569) (lf 157231907782670)) (node (lf 129204227498123) (lf 1777863) (lf 3178821) (lf 129204227498123))) (node (node (lf 110512261111943) (lf 12416622741) (lf 128108608430249) (lf 2064508)) (node (lf 12282159239) (lf 35738222026781) (lf 134156727763122) (lf 12282159239)) (node (lf 1417385) (lf 5436448781) (lf 3449251) (lf 1417385)) (node (lf 11879686285) (lf 14564270233) (lf 3490139) (lf 11879686285))) (node (node (lf 13624369291) (lf 100617260679318) (lf 129207851638955) (lf 131951865233436)) (node (lf 1269787) (lf 11806492703664302850080) (lf 1135043461982863540) (lf 1269787)) (node (lf 819750800968704134) (lf 183623408467982) (lf 3227941) (lf 819750800968704134)) (node (lf 96218677297294) (lf 8389369885) (lf 3211625) (lf 96218677297294))) (node (node (lf 11678113930) (lf 136902151184567) (lf 139104127639725) (lf 126456320278586)) (node (lf 85837127663781805736280076) (lf 15503794375) (lf 136905574121688) (lf 85837127663781805736280076)) (node (lf 12416524425) (lf 6241820755) (lf 3359031) (lf 12416524425)) (node (lf 1080969475564880044) (lf 1859683) (lf 3391859) (lf 1080969475564880044)))) (node (node (node (lf 4764917767) (lf 1089971177462849682) (lf 127008761233574) (lf 3539327)) (node (lf 1237015) (lf 33539064422427) (lf 132506722107568) (lf 133057014022256)) (node (lf 4362346521) (lf 8560262142083443769480) (lf 1056889) (lf 4362346521)) (node (lf 129205167022219) (lf 1630359) (lf 3342661) (lf 129205167022219))) (node (node (lf 1138699) (lf 30239992635415) (lf 136904835670185) (lf 105563317338136)) (node (lf 84628054252200188107210760) (lf 68723570860061) (lf 66528306159701) (lf 84628054252200188107210760)) (node (lf 1368103) (lf 15906480331) (lf 3383707) (lf 1368103)) (node (lf 1433647) (lf 1117012018828214424) (lf 3408225) (lf 1433647))) (node (node (lf 112711552835723) (lf 35737953558569) (lf 129207784521898) (lf 100067235512366)) (node (lf 3959644179) (lf 12953518240) (lf 2039929) (lf 3959644179)) (node (lf 1384489) (lf 925777) (lf 3211559) (lf 1384489)) (node (lf 62126769446959) (lf 138553297895628) (lf 3506539) (lf 62126769446959))) (node (node (lf 1812111379) (lf 106115288703129) (lf 132507057627309) (lf 136351925076026)) (node (lf 88521223348365) (lf 1646665) (lf 2072701) (lf 88521223348365)) (node (lf 1400875) (lf 14564368595) (lf 3359035) (lf 1400875)) (node (lf 32439284441139) (lf 133606435250403) (lf 3252619) (lf 32439284441139)))) (node (node (node (lf 13355786375) (lf 7852171315) (lf 66527500754985) (lf 1490998)) (node (lf 3691175955) (lf 1414162721943142426) (lf 1666395641519685682) (lf 138554706460786)) (node (lf 4362346525) (lf 614411) (lf 1056833) (lf 4362346525)) (node (lf 1417261) (lf 5973385241) (lf 3408207) (lf 1417261))) (node (node (lf 2885902347) (lf 1396146674501730326) (lf 1117020816129196200) (lf 133051108442136)) (node (lf 119309428007061) (lf 68723839311917) (lf 136905641320661) (lf 119309428007061)) (node (lf 96218610196615) (lf 15906611405) (lf 3359007) (lf 96218610196615)) (node (lf 1360113478899384334) (lf 190221686292506) (lf 3514795) (lf 1360113478899384334))) (node (node (lf 1171471) (lf 66524279136281) (lf 68727060930637) (lf 105565330604086)) (node (lf 483355) (lf 1679561) (lf 13872528070710125199448) (lf 483355)) (node (lf 3288670217) (lf 1728595) (lf 3359023) (lf 3288670217)) (node (lf 132503030849709) (lf 6241853521) (lf 3285391) (lf 132503030849709))) (node (node (lf 5570256915) (lf 136902151184553) (lf 1135037413930401964) (lf 131954281152576)) (node (lf 990879889489084556) (lf 7047094345) (lf 14020102025498287898684) (lf 990879889489084556)) (node (lf 58827026554891) (lf 14832836821) (lf 3277117) (lf 58827026554891)) (node (lf 63225610002451) (lf 1892455) (lf 3187075) (lf 63225610002451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a8e30e81d70c45 0xb92352c3570691 0x183429f46a78616 0x1aae1d286388d53) (w 0x18342c146ad8836 0x1a641d2863c8d5f 0x1ace06f81088d63 0x1aa35ac6770236)) (q (w 0x65c00546b78092 0x162e29a858a8d73 0x1a2a35dc3a50c31 0x14cc2c446ab8d56) (w 0xa9235ec547059e 0x17f42fd46bf819e 0x1b0e35d862c8d83 0x17962fd85fd0bc9))) (q (q (w 0xb92362c3f70821 0x18342af46c7875e 0x17ec2fe85b88d93 0x138c2fdc3ed0b73) (w 0x137e20d84de8d97 0x434366c6a90b69 0x14dc305850a8d9f 0x16d2369c5f90da3)) (q (w 0x183430546d58c1a 0x1b6628586d78b6a 0x18342bb46db87da 0x101c29885c68aef) (w 0x171e0b2824a880f 0x1b4c26f46dd849e 0x1b7e128824a89bf 0x1a9a370c1670881)))) (q (q (q (w 0x18342f046e38666 0xb92373c60b0dcb 0x14d42a446e9868a 0x164c2fb85da8a93) (w 0x73a232c2dd08ca 0x5dc15346eb8326 0x42c376c1bd019e 0x14dc29f855f0ddf)) (q (w 0x29c0a3824c8abf 0x1bce25184508de3 0xb3a37ac6c90bc1 0xf3432746f783ae) (w 0x1bee36984e28df3 0x14cc37ec6150a15 0x17a42a246ff8a8e 0x58c0aa47018ac6))) (q (q (w 0x1c1606f810a8e07 0x5f40de47078236 0xfb426e848a8e13 0x160c2da85e1059e) (w 0x1c36109800a8e17 0x8042a585ff0ad1 0x96c11d4201825a 0x1c3e11884d48ad3)) (q (w 0x124a388c30305e9 0x12c22a471383be 0x6240ef846b0396 0x1c5e380810a8e2b) (w 0x151438cc6bf0215 0x43238dc5630a62 0x85238ec119013a 0x6b4282471f8452))))) (q (q (q (q (w 0x1c8e2bb85828e43 0x13d2392c4670921 0x12f425747278762 0x1cae13b81348e53) (w 0x180a396c43109dd 0x16fc2de45378a6e 0xfac398c5890e5f 0x16862f485a08e67)) (q (w 0x168a39ac1e905b5 0x14bc2b845a38b7e 0x14de29b853e8a5f 0x16122b8c6cd07d5) (w 0x2a39bc6050c0e 0x16a239cc0e101c6 0x1cee2da85a98c1a 0x15042bcc6070af1))) (q (q (w 0x1cfe2d486028e7b 0x155416e852d0b2d 0x1846308850a8e83 0x1d0e28481b105b1) (w 0x1b1a3a2c27d0e55 0x5240e446c78756 0x1d2629885628e8f 0x39a3a5c587037e)) (q (w 0x15ba073c0e90012 0x7d414d40e98c1a 0x8fc29985728adf 0x1b9429f474d8a8e) (w 0x1b9629785428a7f 0x142c2b185e90c25 0x159a3a8c1bf0e9f 0x77416c45678a6a)))) (q (q (q (w 0x1d560a4824e8ea7 0x151a3abc6070c09 0xec427947598a66 0x1d760b381348eb7) (w 0x14ce29985bd07d5 0x4d23afc1e10269 0x149c2b5476183ba 0xb72293c5510406)) (q (w 0x9f409a456b8b1e 0x4b429685548ec7 0x155602381ce8a5b 0xa8c04682430016) (w 0x13ca3b2c185054e 0x7843b04767897a 0xb540d482a28ec3 0x13d4260875c8ed3))) (q (q (w 0x134151475d89e6 0x1b242da476b854a 0x11523b7c1bf0edb 0x79416a47718326) (w 0x1dd625e84ac8ee7 0xb323bbc3f708a5 0x5240e6474b8e96 0x1676306859c8ef3)) (q (w 0xfac1a6877b8b6a 0x1dfe30385aa8efb 0x1e06289850d0d01 0x1e0e34684250d35) (w 0x196e32d81e50d35 0x1a023c2c5a10a89 0x10523c3c51f0a2e 0x19a23c4c1410852)))))) (q (q (q (q (q (w 0x5b409a478b8a2e 0x1e3e0f382d88f1b 0x158c29885450219 0xac415786548ac7) (w 0xb34357860a8f23 0xb0434a46af8a16 0x1af408647938c9a 0x6442aa82a68d7b)) (q (w 0xe1c07a80948aab 0x8ac04a40838106 0x1e5628b868a81eb 0x125a2b1c563037d) (w 0xc3421f47118e22 0x18523cbc4950926 0x4322a3c5470b7e 0x145c34c46158dfe))) (q (q (w 0x81415147998a36 0xc2c18884968f37 0x1e7e29885e68f3b 0xa222e8c60d0ba1) (w 0xa2a144c28d0262 0x85a146c12f0266 0xa8c306c2a7011a 0x17c62fe85f08f43)) (q (w 0x125c249833d08fd 0x1e9621f84968f47 0xb2a3d3c16502a1 0x139239bc4fd0e6e) (w 0x6a409a47a98bf2 0x1eb62c182ca8f57 0xb2c391c7230535 0x6140b481348f5f)))) (q (q (q (w 0x14823d8c1cd039e 0xc2a587b38bfe 0x5e40bf87b5825a 0x1ede1d284e282f3) (w 0x7022f7c6070bdd 0xe0c04a47b982fa 0x148c29080028f77 0x148e3ab85e28a43)) (q (w 0x4d22f1c1a90339 0x178c0e647bd83c6 0x96c32045e3839e 0x7a416a47bf84b2) (w 0x19dc0be86588f83 0x14d629a857c8cb3 0x115a2bec25f0f6d 0xd623dbc04d009e))) (q (q (w 0x1f0e2498495061a 0x1f16024804b08ad 0x161a3e3c46708a5 0x64c0e545318a62) (w 0x14c629885e68b0f 0x140a2f3c4b30a0d 0x17c0de47c988ce 0x1f361c084d08f97)) (q (w 0x1a3a3e7c22d0a0d 0x17a42ea47d18836 0x1f560be84468fa7 0xb522e9c6070ba5) (w 0x123c23e47d784d6 0x1f6622c8508891f 0x6f214cc5350531 0x4e411d46f58dea))))) (q (q (q (q (w 0x1f7622c84908fb7 0x16923efc3850a11 0x12222d2c58f0bfe 0x75c31445ff83a2) (w 0x1f8e35186288fc3 0x12b23f2c45b09fd 0x97c34047e789aa 0x1fae22d84888fd3)) (q (w 0xb922e2c5fd0b89 0x5b421f45fd86fe 0xa3a21fc491092a 0x4bc0f747ed825e) (w 0xfc433e41ef83e2 0x106427a41f18cf6 0xa123f8c2510fdf 0x5c421e47f38452))) (q (q (w 0x13d23fac4ef09e6 0x1f4c22347f782da 0x1fee37a84888ff3 0x1ff6125816502a5) (w 0xb7400187b30b1d 0x7dc0fd87b48b1f 0xb5c0b4828a83ef 0x83c12741fb85b2)) (q (w 0x1ffe10782a88f67 0x140a3a0c7410259 0x147c34148018702 0xb8c1ee48038a22) (w 0x16fc2f543db87b6 0x17ae1c284aa87bb 0x201602380230015 0x13ba391c7230599)))) (q (q (q (w 0x13ca403c437075a 0x4b2404c4ef02e2 0x2bc00545278a4e 0x1b341f4480b815a) (w 0x83c258480d8212 0x20463038540901f 0xfa2409c4b50df5 0x1dfc30748158db2)) (q (w 0xf2c40bc50b077a 0xc7c2c748198a22 0x1cf414e481b8636 0x1b96372810c8e7b) (w 0xb04165481d847a 0x129c268481f8a26 0xcfc23f4821845a 0x20960f484929047))) (q (q (w 0x125a413c45b0889 0x48c16b4829884a 0x16ae40885aa9057 0x204606f83c10d66) (w 0x20b618e80d30781 0x125c24881b11045 0x17542f485ac9047 0xc7422483bd0b5b)) (q (w 0x17a60c381348bab 0x52c0a0882f8016 0x124c23b82e49063 0x8b415148338f3a) (w 0x20de36683ec906b 0x106c1d285fb09c9 0x17ee1e583c089cb 0x151e28585470215))))))) (q (q (q (q (q (q (w 0x12b21eec3dd0b79 0x1dec1a445bd841e 0x8a4257483987da 0x9fc09a483b8462) (w 0x20fe1ab8484907b 0xfb23ffc1970ffd 0xe941f4484186aa 0x2116307850a9087)) (q (w 0xe62423c1ad0331 0xf2c40a484985ea 0x1814303860e9097 0x181e27d86058a16) (w 0x4d22cbc59705b9 0x6b422b460f84d6 0x1b541f3484d8902 0x65c386460b8c16))) (q (q (w 0x85400481988dab 0x214629a8616909f 0x1212429c50b053e 0x16342ba45e58bca) (w 0x142c11e86170aeb 0x215609088148b1b 0x125a42bc22909e5 0x7a416a817106b2)) (q (w 0x216e1ab848890b3 0x92c42ec02702a5 0x4c442e485f8492 0x1c3c26a82490496) (w 0x1b9e373850a90bb 0x932430c2730269 0x22c125486382d2 0x104c0b284f48117)))) (q (q (q (w 0x164c16e4865885a 0x121429184fa8b27 0x1044370841690cf 0x21a621284ee8dc3) (w 0x92a435c4bd0a05 0x37c14f486d89d6 0x21c6173839890df 0x13f2439c1670879)) (q (w 0x81c25748758966 0x37c1e048778982 0x16562ca82dc90f3 0x12ba43dc3ef0955) (w 0x8b426a487d89aa 0x119243fc4ab0962 0x17cc25c4881834a 0x17ce305850a8973))) (q (q (w 0x12ba305c4330269 0x169416e485790ae 0x16be2df85ae8b4b 0xc92428c8510a15) (w 0x220e229845100a2 0x4d2428c8510535 0x1b5c1f5488583ce 0x221e1e586d78a16)) (q (w 0x2a444c17105a9 0x1094248488b8112 0x223e12c82ce911b 0x224612580270491) (w 0x13ca449c04f0649 0x21407a489584de 0x1f8e16287e281eb 0x13922bec5170af9))))) (q (q (q (q (w 0x146438544e58a2e 0x14a629480028e17 0xa295c52b0005 0x152c09640038a4a) (w 0x152e2a6812c8a4b 0x4b22a6c54f0259 0x154c096454f8aa2 0xb762c882dc825b)) (q (w 0x142a2a8c6170a15 0x16fc29d450b8c26 0x14f62df853c8a77 0x152a001c6010005) (w 0x180416e454b8c02 0x15362fb854c85bb 0x153a2a9c5f70b25 0x16cc294454f8bbe))) (q (q (w 0x16462d985948a53 0x14aa2aec5810ab9 0xdec410452b8b02 0xcf619e848e8b03) (w 0x221a247c5111095 0x1dfc2cf45938a22 0x6c409787a48b2b 0x1c7a23fc43f08fe)) (q (w 0x9417a459f848a 0x16fe19f84948b67 0x107620e841f0e81 0x3922efc04d0335) (w 0x1b442c145f7809a 0x184e37384888c03 0x42a30bc1e90269 0x14a42b647a58b56)))) (q (q (q (w 0x20860f386168adb 0x17aa425c473087d 0xdec25845eb86f2 0x1e140854887895a) (w 0x13fc39f83c0912f 0x226615b83cf01aa 0x20b244dc77f1089 0xd7c43d489d879e)) (q (w 0x227e30082ce90f7 0xa3a450c35f095d 0x228e3d9824b028a 0x1b7a452c4251045) (w 0x116c30946df83ea 0x22a60b18248914f 0x22ae37e87590211 0x13ea40dc3631035))) (q (q (w 0x180c27e45378a6e 0x20f613c883c915b 0x17fa300c6010595 0x116422845ff88b2) (w 0x22c62338882915f 0x69c23185910bb9 0x152c2e78422834f 0x177601980c88b9f)) (q (w 0x117e230845f0e81 0x1212230c6e70909 0xf3c1df474188b6 0x9b441543cf81a6) (w 0x16662cc82ec9167 0x205a1b2c5a506c9 0x4c17645a5863a 0x17ce1ab85f285db)))))) (q (q (q (q (q (w 0xb9240bc33b06b1 0x20e21e9c3d307aa 0xdfc4004839863a 0x22d609082ca9003) (w 0x1084245815d09c1 0x22e622d84fa916f 0x1042231c5db08c5 0x14aa2edc2ef084e)) (q (w 0x8b415248bb80ce 0x22fe1af83be917b 0x1242460c2ef0821 0x124a461c3070606) (w 0xd22186c495061a 0xb3a176c34b05da 0xfdc22848c583a2 0x130c1b384aa918f))) (q (q (w 0x232e26284ac9193 0x2202466c1450499 0x106c242848b0662 0x220625a88b8890b) (w 0x32245cc22d0269 0xc1c20948cf81ea 0x1bcc3e448d1882e 0xcd444146f388ce)) (q (w 0xb92469c3f7118e 0x15c408448d585e2 0xc2c188872491af 0x236e07182a691b3) (w 0x29400548dd832e 0x136c27e48df8152 0xa940d485de89b7 0x238e0c682a691c3)))) (q (q (q (w 0x1bea472c20f0491 0xd5c36b48e78bce 0x23ae13782d491d3 0x104c2088029029d) (w 0x934114821891db 0xe6c27948ef849e 0x23c6165881504a2 0xb92479c43105c9)) (q (w 0x230247ac3ad0752 0xecc17248c18856 0xcec35343b5876a 0x11bc28446a786fe) (w 0x23e623682e491ef 0xb2a47dc28109e9 0xac416648fd8562 0x2406236850891ff))) (q (q (w 0x22ba481c4190821 0x83412748af8632 0x241e13484f2920b 0x13d2484c35f0731) (w 0x2436216890b84e6 0x4d2487c4c90269 0xd8440d4911886e 0x244e106800a9037)) (q (w 0x51448ac2050269 0x1cee39d83c0922f 0x12b248cc38f0821 0x1304483486d90da) (w 0x246e4048134920f 0x42248ec86511d9 0x83c152491f813a 0x1d061ab87409243))))) (q (q (q (q (w 0x248e2608209095d 0x1412492c4bd0a09 0x11cc435492788ea 0x83c42f492985ca) (w 0x24b608383be9257 0x1fd2497c46905c9 0x12ea498c2e1098e 0x87e24d84a1043e)) (q (w 0x247225dc46f0a09 0xfa248ec4f504ea 0xb841ec45b98b72 0x7640ed852c9267) (w 0x24de067810a926b 0x12e249cc2e70801 0xcd42fe44b98b22 0x89c1b984b88b23))) (q (q (w 0xd9c25f84aa8bfb 0x13fc2fe84fa9277 0x24f61b683648bfb 0x119c46c880105c9) (w 0x23660f384949003 0x43a412c4291049 0x82c257493f8b56 0x2476212891c9283)) (q (w 0x10024a1c1f50959 0xddc1b542ff85fe 0x104418886e0928b 0x25262398508928f) (w 0x11f24a5c163029d 0xf74245494d85c6 0x254638682a4929f 0x13ca4a9c83d05ad)))) (q (q (q (w 0x27440e49558992 0x1e963d2889c92af 0x2c24acc4751079 0x9fc27a495b804e) (w 0x257e0d8850492bb 0x13c44b0c38109a5 0x35606a83be92c7 0xaa24b2c2630cd1)) (q (w 0x1ccc47f49678326 0xfdc22b47338796 0x161e2c3865692d3 0x13f232bc3a50cd1) (w 0x88e15d82cb0446 0x25ae06c80dd0a51 0x98615582610595 0x25b60e981d50259))) (q (q (w 0x252e01181c71295 0x12aa481c3ef1205 0x72a1bbc38106ee 0x50409a496f83be) (w 0x25ce08882d892e3 0xc924bac1410825 0x115c4bbc453066e 0x25ee3bd834a92f3)) (q (w 0xa924bec27705ad 0x147c37e497f8426 0x260e0d885089303 0x21324c2c16702a9) (w 0x12b2426c8c707ee 0x13ea4c3c2090982 0x21ec413498989b2 0x262e0a081c890f7)))))))) (q (q (q (q (q (q (q (w 0x2636153808d0545 0x42a4c7c33f087d 0x4dc0df499181a6 0x26562e284029327) (w 0x12224c9c5671325 0x77c3cb499788b2 0x159c0de4999825e 0x1fac0be86f49337)) (q (w 0x267619983588deb 0x12c4255822d0429 0x26860d68134933f 0x9324d1c1a10f69) (w 0x6b424949a58292 0x105c0b3814e934f 0x26ae17789a98822 0x211e22b884708a1))) (q (q (w 0xf624d6c01f0195 0x141c28289af867e 0x127e2f7849e9363 0x223a4d9c1fd0475) (w 0x79c16a488f83ae 0x26de2178134936b 0x104a4dcc7910c41 0x11e428449bb884a)) (q (w 0x26fe3ce892e937b 0x16f24e0c3f10939 0x11b428249c3897a 0x4d24e2c4bd11ea) (w 0x202411489c78976 0x12f425689c509e6 0x114c19b8456938b 0x27261c584aa866f)))) (q (q (q (w 0x7024e5c09d0c29 0x1a430a474f8e9e 0xd5c4bd83ec939b 0x1474447497b8a36) (w 0x273e08d8622911f 0x1a6a4e8c46b08a5 0x224c15349d38a3a 0x634449c33708ae)) (q (w 0x13cc11481350e3e 0x12ac04889c91012 0xd5c1a549c9895a 0x275e2a4810a93ab) (w 0x154241fc51b107d 0x14a42ad42998532 0x16541a5455b8302 0x72c40281c88b2b))) (q (q (w 0x27660c28134900b 0x276e153898d1009 0x277e09a89dd830a 0x1424282838509a1) (w 0x278e0ef880493c3 0x1c3e25688870e1d 0xa1a2dcc5b909c5 0x27960b282290486)) (q (w 0x7224f3c3f70825 0x13424f4c16902ca 0x6242f147df8fbe 0x11d44cc49eb839e) (w 0x27be237845293db 0xd0c02e49f18312 0x27d611482a293e7 0x1952267c7df099d))))) (q (q (q (q (w 0x1e5a3efc3cb079a 0x99c09a49f788d6 0x99409a49f984e2 0x194c1d2863093f7) (w 0x27fe1ae86e893fb 0xd2a500c3cd0c8d 0x119c2494a038b3a 0x281e18e8348940b)) (q (w 0x93a504c31d0695 0x9ac4fd4a0b828e 0x28360b487aa93f7 0x1eee06587bb0185) (w 0x25e2507c33f08f9 0x1d840e64a118326 0x228625988a09427 0x12ba50ac27f05b5))) (q (q (w 0x141a50bc97f011e 0x732507c505141e 0x222c50cc021004e 0x286e12682491117) (w 0x78c50ec1df0269 0xf4c19d83d8943f 0x14243908a21870a 0x6c44ee4a23835a)) (q (w 0x289e0c489d0944b 0x13c4279831110e5 0xb8443984f49453 0x134e51484d30702) (w 0xd6e1ad82df06b9 0xa921aec2e306b1 0x21ce1168835009a 0x28ae0d681b10391)))) (q (q (q (w 0x672516c35707d5 0x27a4517c1cd0092 0x28c60b48165025e 0xfea519c41b090d) (w 0x119c2844a35894a 0x14145108508946f 0x28e621284929443 0x28ee37e85a30695)) (q (w 0x147c42a4a3d863a 0x28fe1c8824c90ab 0xf02520c12505b1 0x116c2304a43863a) (w 0xc4422044618a1e 0xb92276c4ed02e2 0x3aa522c469084e 0x145c3504a47809e))) (q (q (w 0x101c2854a498a22 0x9bc27a440787e2 0x78413582da9497 0x129c0488218949b) (w 0xd7c2584a4f845a 0x294e18e869494a3 0x2a52ac22d0491 0x1d8416a4a57815a)) (q (w 0x296e0ee82d494b3 0x1240e44a5d826a 0x92404482188093 0x4f409a4a5f849a) (w 0xb405480ca94c3 0x12602481cc94c7 0x40c284804113e5 0xe044df49f381fa)))))) (q (q (q (q (q (w 0xe0627a87a309e2 0x26fe0b681670399 0x247a532c4330f45 0x25c41fc491f8226) (w 0x299e14082d692e3 0x14aa534c7d90911 0x172030c59700c2 0x29ae07e81030082)) (q (w 0xcf2536c4cd05c9 0x48c4be433d8362 0x29be0918a6692fb 0x1faa47fc51311fd) (w 0x143c3f247eb8a1e 0x282e0578a0a8fcb 0x22d2538c51b1459 0x146c3a048b58a3e))) (q (q (w 0x29960978a648e83 0x204a26fc51509bd 0x143c43348138a1a 0x17ce28d85f290cf) (w 0x1cda45bc515116d 0x144c11147378a26 0x1bc00280708447 0x1c61098a1680df)) (q (w 0x1cca440c5151101 0x143c37a47338a3e 0x121628a84848deb 0x11f250bc2af0d5d) (w 0x221c3f34a73835a 0x23be0a388ee8fcf 0x100a53ac9bf0269 0x10344c24a7787e2)))) (q (q (q (w 0x99416a4a798052 0x1240d6819c94f7 0xc7444c4a7d8392 0x29fe19983249133) (w 0x1b2540ca7d0925 0x4f43cb4a838092 0x9a44304a858292 0x2a1e0a48a2890c3)) (q (w 0x20ba544c1870015 0x1872417c2070422 0x2a1c1264a8b8396 0x20e61ab8838950f) (w 0x2a3620988d10881 0x2a3e346841b0d41 0x114c22880510331 0x2a460a3800a80a3))) (q (q (w 0x2a4e22983370901 0x2a56344841b0d39 0x112254bc31d0785 0xd4423f4a99863a) (w 0x2a6e04380e488ff 0x23aa070c0e10015 0x21c1524a9d83ce 0x177e2ef82a4810f)) (q (w 0x1f5a54fc1330f36 0x2ac12547d783d2 0x2a8e22684929543 0x1122552c20f0e1d) (w 0xc7450145ad8b5a 0x2a9e23a85089407 0x2aa623a84cf124d 0x2392555c1ad0545))))) (q (q (q (q (w 0xb52556c92b02c6 0x15fa557c79b0386 0x78416a454f8a9e 0x392558c27f0aff) (w 0x2ace4c682a7009e 0x276a55ac41b09c1 0x2ae61048ab78ec2 0x13ca55dc09b0a55)) (q (w 0x148c3f5487590ea 0x83c15145238fca 0x2394013824a957b 0x24d42cb4abf841e) (w 0x295e5058a569583 0xb7c1188a730a09 0x2b0e0b884410516 0x283c4f0894d09a1))) (q (q (w 0xfe41798414929b 0x2b1e09282d6958b 0x2534564c1b113c1 0x2a4c0d884529597) (w 0x2b3e056824a959b 0x932568c1490491 0x13f248bc24b122e 0x180c450c3bf1142)) (q (w 0x2b4e37e86d10b5e 0x10cc4b1c9631495 0x22b636888ac95ab 0x2b5e278896109e9) (w 0x93256cc28509e5 0x13c256dc271027a 0x243c16a8505091a 0x1f0616a81e70f82)))) (q (q (q (w 0x189a487c4bd09e1 0x25643e04add82fa 0x204618e881092b3 0x124a41ec83d0f81) (w 0x79c3e0850509d2 0x1b5a3e0c959107a 0xe9440a483d8a2e 0x1b6a4acc6350a2e)) (q (w 0x34c3234adf8a2e 0x4e404e863895c3 0x2b96504866295c7 0x1c12573c77f1059) (w 0x6f2574c1bd0e02 0x4e44d9476d8eda 0x2bb63ac870495d7 0x2bbe33481390d15))) (q (q (w 0x29c4367c0690d9d 0x2bce287850a95e3 0x232a57ac163039d 0x6344f748cb8412) (w 0x2bde0c68abc93df 0x120257cc1d70599 0x9bc1244afb8686 0x2576216895c95fb)) (q (w 0x9c43980870015 0x8b411882490496 0x2c062d583ce95ff 0x1a8e3f086a30cfd) (w 0x1c2433181390d09 0x2410a47e1837e 0x2c1612d889e9607 0x4d448a8aaf0491))))))) (q (q (q (q (q (q (w 0x2abe16a8a5b03c2 0x2c1e15182430391 0x1fb2584c20f095d 0x52451547ed8266) (w 0x2c3609f81cc9617 0x250a45ac2631169 0xe8442049438966 0x2c3e24c8a5e9083)) (q (w 0x14b24c4c98907cd 0xa8a12ac25d04aa 0x2344172425d8322 0x2c4609c84028a5b) (w 0x72a232c33108c9 0x4d2589c7c5032a 0x22bc4ea4b158412 0x136c40a48af907e))) (q (q (w 0x1b443d686d10c06 0x1eb62ba823a89b7 0x13c206dc0db0a41 0x15342314b17884a) (w 0x153604b861488c7 0x2282300c11b0c01 0x732450c7570efe 0x28bc4c54b1980be)) (q (w 0x2c762da8a709637 0x2c7e260827909e5 0x163a590c0a10a41 0xdd403a801105fa) (w 0xfac27e832f0072 0x3b4085810907d2 0x1d64397860301de 0xa6c2bd85770a7a)))) (q (q (q (w 0x144415b80d107a2 0x1d611487728073 0xf4a076c365077d 0x3be23a8509061a) (w 0x125a197c8bf095d 0x20b2187c315061e 0x8c4c243758b56 0x3561e680d48a7b)) (q (w 0x28c22bbc4bd0a0d 0x1b5a2c7c171140a 0x162c47848bf879a 0xcfc17248f18aa2) (w 0x36a591c4950f3a 0x36e29280d781ae 0xf9a590c09f1641 0x9e416b43e78742))) (q (q (w 0x5f414c4b25826a 0x2c9e04882148533 0x14b2594c4670929 0x2c8a296c3f70986) (w 0x37c4504b2386fe 0x15be06f856f0796 0xe9a450c31d10f1 0x115216ec2dd0b4e)) (q (w 0x23ca1d3c1a90362 0x169e24a849708ee 0x222a2f4c5e90395 0x5244d282490092) (w 0x28a411684d29117 0x163e0f1858e89a7 0x4d4479c2310a09 0x286e0248a1a9657))))) (q (q (q (q (w 0x243c2bb831107a5 0xf1436b490f8ece 0x2cbe1ab848a965b 0x1122296c46d0a59) (w 0x122a598c8450ba6 0xba420047ef8fde 0x2cce0b884928803 0x1f5259ac0690e09)) (q (w 0x25c12647d5863a 0x124a59bc10d026e 0x79442f43818702 0x80a59cc26f084a) (w 0xf2c35042038ada 0x236e0c888da8adb 0x1c0608687010381 0xa9a59dc52912d9))) (q (q (w 0x12cc4784b3d835a 0x2602302c60509fa 0x73430e48f18eb2 0x74402f81370376) (w 0xb0e2a782c2967f 0x11522a7c3f7066d 0x10cc1c0447188e2 0x2d0e12985249683)) (q (w 0x2d1625384a91391 0x11c25a3c7df0dad 0x14443174b49831a 0x2d361cd88149697) (w 0x18a25a0c1e91681 0x6a41534b4f86ae 0x59c1264b5185aa 0x2036069880c96a7)))) (q (q (q (w 0xa925aac42d0829 0xf2c4564b5781e6 0x1efc4b28632915b 0x1efc3f4863692cb) (w 0x1fa6034810c8f7f 0x2d6609e88630399 0x13ca5adc1d70d5d 0x2492264c4c904f6)) (q (w 0x246a4d7c577135e 0x1b9c2454b5d897a 0x22443b5800a96bf 0x2d8e28f862296c3) (w 0x1d424a4c94905c9 0x2c842b547518272 0xcac032806096cb 0xf044c8836306da))) (q (q (w 0x1dfc17e8549077e 0x211436b8551102a 0x14e2030c0d3079a 0x1a4a032c0a30006) (w 0x189a051c69908ce 0x25b229cc62908ce 0x1843264b6792d6 0x2bfc2824b698d22)) (q (w 0x27e64fc824a95ff 0x1832406c3cd1019 0xa8a306c133035a 0x2d3c36d45df8bbe) (w 0x2db65a786d696d7 0xf140bb876d07d5 0x187a3b6c509054e 0x2dc63168b6f84b6)))))) (q (q (q (q (q (w 0x216a488c91105c9 0x2cf44f0485b83ae 0x2dce1528135041e 0x29c25bac5930d05) (w 0x29c21eec85b07ba 0x115a4a7c357129e 0x26345598217094a 0xf2c31742178546)) (q (w 0x3d25bcc3eb16ef 0x1aa40854b7b8712 0xc3440b849496fb 0x193c160869a902f) (w 0x2e06069864e96ff 0x1cc653887310ded 0x212245ec0cf1179 0x39400380a5011e))) (q (q (w 0x157e2af85829707 0x11bc0c682170a09 0x42c1e68374842f 0x193c5c0868f00d2) (w 0xdd61ba8990970b 0x157c1674b87879a 0x2e261ce856a8abf 0x7024c9c9930499)) (q (w 0x15244c84b8b826e 0x2e3e48a89f8971b 0x4d25c8c0df1155 0x25c4c94b938992) (w 0xfa24c9c6150aa2 0x7d44284b9596ee 0x264e034899290a3 0x124a0f5c16d03d5)))) (q (q (q (w 0xc344ce4b9782c6 0x267623384551652 0x23c630e88f11669 0xb3c09b82510499) (w 0x109427a4b99837e 0x2e7655581349737 0x2e7e5ce860d0269 0x17b41cd83df0fdd)) (q (w 0x2e8610485de8fdf 0xece3b383b3135d 0x1b5c3bf832b0781 0x42a195c3c9108a) (w 0xaec2a4896d12d6 0xf2c26d8551160a 0xa9a4b5c11b0a3e 0x245442f496d8316))) (q (q (w 0x1400380e4935f 0xb2c37b8b7e9747 0x2e9e48a82a4974b 0x2ea615381ab01f1) (w 0x5d421684330d0d 0x1c325d5c1370272 0x27325d6c2a511ba 0x1c0754baf812e)) (q (w 0x37c3104bb1800a 0x2ed621984f49767 0x7ae24a81eb0921 0x297a5dbc3d51379) (w 0x297e27a876702ce 0x2ee608d851f1399 0x1a4a5ddc8b90a0d 0x159c3774bbd8cb2))))) (q (q (q (q (w 0x147c4c085510eb2 0x2efe30e80690236 0x5dc0e080151675 0x33c06e80d9054e) (w 0x1d642b382bb0216 0x26042a886150c0a 0x1a41e5811b0a3e 0x10cc5c987828c0b)) (q (w 0x2cee24a8497167a 0x2e4e36b83bb0695 0x33c0e88b3b0d45 0x2cec09c80649677) (w 0xa9c0bb81c1002a 0xd4406783b10166 0x42c06e80d91726 0x18543ac85a30ace))) (q (q (w 0x46c28f89810aa2 0x181430e81d700d2 0x1816316861d177e 0x157a59dc01500c9) (w 0x46c30e806916de 0x25ac161455f8a3e 0x1a428f84e1044e 0x108c59085cc844f)) (q (w 0x5dc0e08139044e 0x210406780dd054e 0x159c2fc89910216 0x1b4405087590e5e) (w 0x147c5dc89810aa2 0xb1c03482910236 0x157c0eb81d303aa 0x74e30f86050c3a)))) (q (q (q (w 0x187c28f825b0c01 0x7020e9c60503a6 0x36415381771676 0x159c08580cf01ba) (w 0x26042a889cd0eb2 0x1a408d851f0166 0x83c4fc41d5846a 0x74c0ea861c844f)) (q (w 0x75659a862083a7 0x74c08d88f10c41 0xb0e237892483a7 0x108e13382071541) (w 0x2d6a2afc2711199 0xc9422a45cd8a3a 0x18165db818d08de 0x104a466c44d0545))) (q (q (w 0x229a478c17102ca 0x1a430e48a786ae 0x27e608f861a92d7 0x89a59dc0690379) (w 0xd541f3422795ee 0xf0440d83be87cf 0x2d6e1418bb49037 0xa8a5b7c4c109e5)) (q (w 0x124c3d181ad0c1a 0x2e4e0be8a988c1b 0x47e28f811f142d 0x1a5250bca351451) (w 0x24438f4bb58796 0x12b25dcc4ab095a 0x1412593c4ab164e 0x188a5dfc2a3094a))))))))) (q (q (q (q (q (q (q (q (w 0x7d412041d383a6 0x2f0e26084f09783 0x24725e2c6d5066d 0x1294278491d8762) (w 0x2f2608a8648978f 0x1922437c17d10dd 0xf344164bcb879a 0x5f42d68878979b)) (q (w 0x37419083c28b5b 0x17ee2d785fa8643 0x142239fc73f09f5 0xb7c0d8882b07b2) (w 0xb540b6843d026a 0x1f041d889310992 0x5b43d549318e4e 0x1f840308646979f))) (q (q (w 0xb5408881d100d2 0x21ba030c97d05ae 0x18409a4bd183fa 0x1a409c87b897a7) (w 0x19d433386890d22 0x1f843a8866e8ceb 0x7a45a7806915ca 0x2f3432347b983a2)) (q (w 0x4440918b350ce2 0x2b245e94ae585b6 0x19d40308ae50f72 0x15242b388450efe) (w 0x18628585a10aa2 0x74408880690ddd 0x159c03082d505ae 0x74c49885510a92)))) (q (q (q (w 0x14d443740618c3a 0x176618e84490bb2 0x1ee616b81111709 0x18b428d87c114de) (w 0x18430e81d30a2e 0x198c575868480c3 0x5e422449318ce2 0x19dc00b841f063a)) (q (w 0x8fc20181ff03f2 0x4e4203823b1366 0x174c30885c50a5e 0x197200bc3f1108a) (w 0x174c1f880171726 0x2f443304017908a 0x19d449880170cde 0x21142bc86110a5e))) (q (q (w 0x278200bc5510ace 0x2aa409a4179973e 0x9dc0bc80170f32 0x184128828104fa) (w 0x1d42030c61d03a6 0x2b940e8817980d2 0x15442a488450efe 0x5f41f88a9883f3)) (q (w 0x174c0fc865d0cc6 0x15442b38675108a 0xadc415864a83f3 0x1a2434681fd0532) (w 0x7e433786610d0a 0x193408a8b6883f3 0x4cc11685de83ff 0xa6647d84f112c2))))) (q (q (q (q (w 0x171409c8a7703fd 0x227432246758c22 0x1dfc33a86630cd6 0x22743254675908a) (w 0x19d434289318d1a 0x227233ac8450efe 0x1a7c32888450efe 0xa6420c86750d22)) (q (w 0x19524d9c61d14de 0x14ac2cb845d179a 0x111403f836102fe 0xc742d283c10892) (w 0x21142e9877f05d6 0x20ac0bfc7df07e2 0x101c17d8139080e 0x1da42ef43618272))) (q (q (w 0x19ac25a849d03ea 0x26cc1f883610cd2 0x7fc30885f10cea 0x74c03081f91056) (w 0x1dfc0ff89310c3a 0x1874030882b108a 0x227432841f983a6 0x1a7c422877f1056)) (q (w 0x1840e981f90d22 0x1e3c3e884e083f3 0x7fc09a84b50246 0x17e434986850d2a) (w 0x23843d041ff8da2 0x5fa1b0c12305b2 0x4e4201840705f6 0xd841f886110b8a)))) (q (q (q (w 0x14bc09c823b03ea 0x9dc00b81ff0c22 0x7e4128828104fa 0x5fe0e9861d00c2) (w 0x106420d860d0cc9 0x12d43d084e10352 0x5fc33487450cd6 0xa0400b827700c2)) (q (w 0x17e40e981f904a2 0x1a1a0bfc61d0da2 0x275430383510fba 0x1a418e83cb147a) (w 0x1a3425a84e10832 0x16840ff817f0d16 0x184368850b0bf2 0x944140827704fa))) (q (q (w 0x5fe0e9861d03f2 0xf4415280cf1485 0x8ec0fa83610ca2 0x1844422852f0efe) (w 0x1a24348869f0272 0x9dc00b817f0cce 0x74c0fc82510502 0x176200bc0610c3a)) (q (w 0x19e40fe817d07e2 0x16bc5e6417f8cd6 0x195420c84030b92 0xfc40bf8a6f0532) (w 0x1a3434f86950272 0x292414085110cd6 0x18740e98061002e 0x9f45648134802f)))))) (q (q (q (q (q (w 0x48c41582d90502 0x2f44323406192fa 0x18740e98061179a 0x189c422877f0af2) (w 0x1845e6864482ff 0x189c422877f02fe 0x344085417f83a6 0x2f4430e40d1822a)) (q (w 0x7e642285790c42 0x19ac18e83cb10f1 0x1dfc31381f90cba 0x2b2a0bfc17f108a) (w 0xa0413b87451552 0x186a0fcc2d905ae 0x21143bf8b69179a 0x9dc3d587a083ff))) (q (q (w 0xa6616c82d704fa 0x48c0ff42fb83a6 0x18740bf82fb0222 0x48c14c417f83a6) (w 0x5fe0bf862a83ff 0x1a5434787c10d25 0xa043e087b88533 0x16c429a829e85f7)) (q (w 0x196406f8bcd03fa 0xbec33486770ca6 0x144414c861d00c2 0x5fc0e9851b0a2e) (w 0x1e0c140872680c3 0x5c1ff80611492 0x74c0bf851b0a22 0x292448e869a80c3)))) (q (q (q (w 0x1a720fec5110a36 0x7f403086970f82 0xff40e9851b0a2e 0x2e12030c17f002e) (w 0x44417dc62d0f82 0x146c28b81fd03f2 0x1840ff817f0c3a 0x5e0e983fd002e)) (q (w 0x9f413b888505b1 0x186a0bfc2d700c3 0x3420fcc069170e 0x346338864d00d2) (w 0x1a143478ab50d25 0x19cc55a867683fb 0x7e406841ff8cde 0x2082068c5510a92))) (q (q (w 0xd8628281f9898a 0x342201c3690731 0x2642068c1110246 0x1882203c3cd0ae2) (w 0x1a40de844995ba 0x15442b382d903a2 0x11760e9861d01a2 0x1e622e4c1150c35)) (q (w 0x18b22ecc17f14ce 0x48c17d460d8a2e 0x146c28b85d90222 0xbee30e81d308ba) (w 0x17e43bf8a4303f9 0x31222ec6d1108a 0x11040a78315004e 0x11744768a8d09da))))) (q (q (q (q (w 0x33c04184b3094a 0xa9c1e282a30a0a 0x1e3c3a181a90362 0xa0413e82770e8a) (w 0x20e16b82d904a2 0x11760f38ba11041 0x1d1423a8817154d 0x322276c45d05aa)) (q (w 0x5ac36d839b175e 0x177c50781ed16f6 0x2d3c30e81230222 0xbec04184ed05aa) (w 0x14222ecc1d3002e 0x4442ec81b1165a 0x5c04184ed169e 0x176617d81d305aa))) (q (q (w 0x142432cc9371679 0x154436b8549078a 0x17643a28b4f00d2 0x1874041811109da) (w 0x20e0e982fb002e 0x1e641408a6f0765 0x74c17d808309da 0xe2c0634083802e)) (q (w 0xb5c0e943b3872a 0x3440e9806109db 0x1865a5861d03a6 0x144434d45d98106) (w 0x1bd431446678a36 0x19d631086270c5e 0xb640e88b4f00d2 0x20c2ec861d03a6)))) (q (q (q (w 0x1a4638286788d13 0x176433380d10d11 0x346041861d03a6 0x17660e9845d05b1) (w 0x117613b845d05a9 0xb52344c28105a9 0x1a7e09a869d84fa 0x15241a886590929)) (q (w 0x1a7c3ef85510dae 0x48c08886891492 0x1764034845d1042 0x20c00b861d03a6) (w 0x229c314401781a2 0x74433386270c5e 0x20c00b81d305b2 0x11765a78b4681a3))) (q (q (w 0x199c06881110246 0x5e0e98083002e 0x20e05588cf1541 0x19d2030c2fb00c1) (w 0x2d3c03482d503a2 0x9b430e82fb00c2 0x24da030c1d3002e 0x24542b28b510eb2)) (q (w 0x93409b8163037e 0x44403480ab0496 0x187416a82d703a2 0x1840e9801704da) (w 0x1865c6861a802f 0x1a1a068c0690aa2 0x116424486650ea2 0xb9c0bb841508aa))))))) (q (q (q (q (q (q (w 0xd2c1a681bd0632 0x142c2d185670f3e 0x186a17dc6fd0aa2 0x196603485d99322) (w 0x6f433ac5650eb2 0xf6419a845502ee 0x14242828135099a 0xb540e881e903ce)) (q (w 0x1874034811108ce 0x187408880d08d13 0x2d2c0e984ed0246 0x13b409180170d12) (w 0x1c14500468983a6 0x1a7e37e86d70eb2 0x1be23dcc2d503a5 0x16d41f583c514d2))) (q (q (w 0x1f462a286a90f3e 0x1a409181110bb2 0x74c0e88b4f0c3a 0x205e28d86288fbb) (w 0x13b434487b90fba 0xfac03085c08f73 0x199c5a780690fbe 0x48c08886890f72)) (q (w 0x1860e9861d09da 0x2674594830d1445 0x119c0bf82d1026a 0x1c120bfc27704fa) (w 0x13b652487df0ae2 0x19e433b83d11079 0x12541a884ed0c8e 0x444034874508d6)))) (q (q (q (w 0x187414082d90246 0x74c00b806102fe 0x74c03082771042 0x2d3c034869e82ff) (w 0xb6408881230f32 0x184140817f0c3a 0x1a417d43d183a6 0xbee3d3843b169e)) (q (w 0x18740348b4f1475 0x7b41d383190f32 0x18413e817f0502 0x18600b83d103a6) (w 0x1e5a0bfc12305b1 0x11ac3d08ab312d2 0x9f413b8135031a 0xf460bf82d50502))) (q (q (w 0x10942188b830549 0x1c9c1d8822d10e6 0x79c41581350eb6 0xfa2276c3d103d2) (w 0xe6c4cd85c10c1a 0xb7c04380330192 0xa945d183d901ca 0x8cc116811102ee)) (q (w 0xf1441a8873099a 0x142428282d7026a 0x79c03481d108ce 0x13b441583d103d2) (w 0x74c00b861d00c2 0x15c638b81bc899b 0xb5c0888a4901a1 0x18441584ed099a))))) (q (q (q (q (w 0x1d140e9861d002e 0x74c00b83d103ce 0x2acc1d340d180c2 0x20ac16a81ed031a) (w 0x34403081d3002e 0x1e843bb82fa87a3 0x7443a2818d0362 0xa0413b879902fe)) (q (w 0x187403080d107a2 0x1df20bfc1d3002e 0x1a41cc82e7169e 0xb6425481110172) (w 0x2d241d384570d8e 0x1e6410b8ab30fbe 0xa8c13b87a10502 0xf440bf872b031a))) (q (q (w 0x1840e9861d002e 0x11643fd401781a2 0x2e04153876d02ee 0x5fe3e8810b019e) (w 0x17042b385490ddd 0x2d3c0bf87df07d6 0x20ac393879900d2 0xb540e882d70222)) (q (w 0x5c13e82d502da 0x74c30e806101a2 0x1a433a81be802f 0x1874055824d026e) (w 0x74416b81111056 0x74c00b826d05aa 0x1860b182d4802f 0x34609984c5141d)))) (q (q (q (w 0x3920bfc97d0269 0x18da0e9c2a50ed6 0x2eea10bc11b0232 0x2cd431a4277954e) (w 0xf4648c886485f7 0x18c2266c1190c31 0x1be2276c119022a 0x16d41f483ed06ae)) (q (w 0x18c603485d90d52 0xfa41e28aa70269 0x1a42ec86a90b6a 0x28c46c46318c62) (w 0xd4435886bb026a 0xf345e6840714e2 0x1504354877f0b6a 0x18c44fe80690bb2))) (q (q (w 0x9ac13281b7002e 0x6dc00b8ac68bb3 0x9bc56345d98bb2 0x13b40db80170bb2) (w 0x2d3a2ecc1b7002e 0xf142848b9d04ee 0x1aa42da83e907da 0x2dcc06780690216)) (q (w 0x9142c0839884ef 0xb9c2848507173a 0xd5c538834d078a 0x18c6079878e8b03) (w 0x16043588135154e 0x151435485a10b6a 0x9dc1cd80690216 0x6dc00b8b73019e)))))) (q (q (q (q (q (w 0x9de135826f04ca 0x19da2c0cb4f07d9 0x15240ea467581be 0x16062c081d58b82) (w 0x2edc23a81e70f85 0x16062c081350d13 0x2cd434fc3a50ced 0xe9434942fb85f6)) (q (w 0xc741e288f70c76 0x2d3c358834b14e2 0x16842da81350d12 0x1a417d85450d52) (w 0x9bc13582770b02 0x17640db801704ca 0x152459b81be84ef 0x1b0c1f442fb8ace))) (q (q (w 0xb540e889928b03 0x6dc00b84cd04ee 0x9a44aa42778c46 0x25a40d688c68bb3) (w 0x1b0e0ea8b948d13 0x1bbe32183a50d41 0x1bbc1e581d50b01 0x9bc0db80170d86)) (q (w 0x1a7e34f863483ab 0x6dc00b84cd03a9 0x1b0e03482fa83ab 0x1db65ca872b8b82) (w 0x1bbc39583cb0b01 0x1cae0db80170eda 0x1b0e2e081d10d85 0x292c0f388b91671)))) (q (q (q (w 0xbec3f7476d912a 0x2d3c1f583cb0d36 0x1a45ca839b0eda 0x1cac36182fb83a2) (w 0xb5416b811103a2 0x292c39541d583aa 0x7a40b68b6b0736 0xb5c16a811103a2)) (q (w 0x1bba0eac1d504d6 0xbec361c5810796 0xb540db8017172a 0x1b0e3618b9485f7) (w 0xbec13781b7002e 0x258c39542fb8db2 0x7440b1816d11ca 0xbec098826b05aa))) (q (q (w 0x6dc00b84cd03aa 0xfac1ab86b083ab 0x1cae36c82fb87d2 0x188a39ac26b0e69) (w 0x24a0eac27703aa 0x3e607c80ff070e 0x2aa213bc1e7169d 0xd5c36d476d8266)) (q (w 0xb540d781008f73 0x1f4606f86788f87 0xf5a387c3f90e1d 0xe432947dd8676) (w 0x1a5a01cc6770d42 0x25ea34bc69b1026 0x2a744d747ef80d2 0x81454f47fb84de))))) (q (q (q (q (w 0x1a5e34b8698906b 0x2196135813115a9 0x1ea2442c2c503a9 0xc743f747a98da2) (w 0x229e4af8a0e8fdf 0x217a45cc41b0f51 0x1422463c24900c2 0x58c48a48cf81e6)) (q (w 0x236616a824b049a 0x7a4470c4290f45 0x5fc2e44919825e 0x7b60d881ec82ff) (w 0x28ca169c12305a5 0x18bc313862908b6 0x116c303491d8c4a 0x25563ea864c9263))) (q (q (w 0x2bea4acc9590ced 0x6dc351495f8366 0x258e071896c8d47 0x1db21e8c42d07a1) (w 0x224043476d8f82 0x1bde28e86f6810f 0x18121f3c51707cd 0x1f04432460592c6)) (q (w 0x25a61398a5e90cb 0x1802365c5170d95 0x144445646018a3e 0x1cc628f8730915b) (w 0x26224b6c7c11681 0xfdc255497b8a2e 0x210628b88409313 0x216a4a7c51b129d)))) (q (q (q (w 0x4c44b4485b8a3a 0x264628c8b0492d3 0x20321eec51d07b9 0x454203480d822a) (w 0x15be288856e880f 0x189a1aec2e106b9 0x6a40cd49939486 0x267613282d69337)) (q (w 0x2a3a4d7c60f11b1 0xb62409c7a91026 0x26ce4ce8abd0f56 0x2a52511c1491519) (w 0x18723d4c7a91026 0xc3c01948139116 0x1a5e3d48696861f 0x72a3d4c8850c39))) (q (q (w 0x7844454a338312 0x409d4a3b84d6 0x5642a582010aae 0xa740e081a3043a) (w 0x1d240be870910de 0x37c2a085450af2 0x4ee454885e8003 0x722100c1f510dd)) (q (w 0x78416d454b945e 0x267452681348aaf 0x459a47098ea6 0x9ac4d9400180d2) (w 0x267416c82d71596 0x21be1068ace90bf 0x122454c79f1239 0x844567491d827a)))))))) (q (q (q (q (q (q (q (w 0x19b40908634945f 0x83c3fe87b2949b 0xa9c0c58ba68ffb 0x299e1b384ae94bf) (w 0x19ea534c11b1791 0x2a5c33e4a778236 0xdb403e8364951f 0x2a7609380c4952b)) (q (w 0x1bf43ac87e90c39 0x2aa65c8866c953f 0xb92564c12901f9 0x78c48e484b9096) (w 0x78c09e81c8923b 0x266623589989597 0x322045c0910115 0x29aa182c3050612))) (q (q (w 0x13455e43098252 0x23404784b0959f 0x2b560908618811f 0x294256ec5eb07ad) (w 0xac42b74a5183ea 0x1b7c14d4ae58af2 0x16262c4857b0596 0x299a0f9c16903e5)) (q (w 0x1d842f446df8986 0x299e1b484b08bd3 0x1fb41264aeb8422 0x20e13a808295f7) (w 0x702582c30705e9 0x47430d4b378ace 0xc5c0b58030823b 0x1fcc2564031892e)))) (q (q (q (w 0x18623f9c4f31012 0x1efc32f411d823a 0x1454286869a9673 0x2da652186949683) (w 0x12525b9c77f077d 0x1b42f14b8394fa 0x116c2878898970b 0x19fc324867d0d06)) (q (w 0x143428786989133 0x2e4e06f83be970f 0xd743ee4b959136 0x2e7636c85808fbb) (w 0x1a125cfc09d1021 0x19f20bcc66302f2 0x2d3c41e4ba78236 0x21e25e4c693176f))) (q (q (w 0x290a44dc31d1136 0x44c31b4bd18b52 0xa5c3f241138c92 0x16bc30184471486) (w 0x2bcc37e86d10fa6 0x18ea14bc45b0a1e 0xfa2090c67d0242 0x21445694af38a22)) (q (w 0xb7c17083d690a3 0x2f4e2d2862695a7 0x21425eac35f0b49 0x200c31180df0562) (w 0x16ac5214bd7878a 0x1d3e09c874e97b3 0x234c1fb833f15b9 0xd5411184b895bb))))) (q (q (q (q (w 0x162c3ab837306a6 0x2114456848f0dae 0xd1c43c42238aa2 0x15243bf870506e7) (w 0x12e62a888450b26 0x21d2456c2e906c9 0xcec2df487584a2 0x214606f88508b7f)) (q (w 0xf14422877f1325 0xd7c5ca4bdb81be 0x263e19d898e972b 0xb5c266827d02fd) (w 0xf1425c81110f1e 0xe9c2df417f97ae 0x2dbc09a44b9866a 0x16fc0f481e705a2))) (q (q (w 0x5fe288817e85a3 0x2dbe00380891091 0x18ba5eec4331215 0x2dbc38f417f82fe) (w 0xe14257889509e6 0xc7414b471f86f2 0x13f214bc6290c4e 0x2f4a4a1c29b1286)) (q (w 0x1a40c14bd386be 0x1f42ae8853021e 0xad41b285970102 0x15bc1ce831f0636) (w 0xf9c06f88791726 0x228434786930be6 0x152429a877f0e5e 0x12642a888450dfa)))) (q (q (q (w 0x43e0bf83c5170e 0x17cc49884d908c1 0x13e445b418386ae 0xf9c41f839d08be) (w 0x19ec20d83570be6 0x214415882b30cfe 0x1b4439785e10bf2 0x2112159cb870dfa)) (q (w 0x2b74159868115ca 0x43c0bf8b87078a 0xad61b482148567 0x1cbc08881230d85) (w 0x20ec09a431b8dfa 0xb6416b83a702d2 0xf041af83190636 0x1dfc1ed83c5077e))) (q (q (w 0xacc06f8b87108a 0xa5a087c17f021e 0x2b7414bc17f078a 0xd9418084008567) (w 0x17cc429836d0102 0xfbc0bb80df1726 0x114422a867f0cf6 0x11641588329066a)) (q (w 0xe1430384fd07ae 0xa5c56987f50966 0x18443bf87570b8a 0x12641e282b3108a) (w 0x240a159c10f02fe 0x281c222874105ce 0x18242ce85d10f3e 0x1f9422d83570c06)))))) (q (q (q (q (q (w 0x2242cf431b863a 0x116c39f8a4286db 0x100613a8aa087cf 0x117e28785130cfd) (w 0x15ba159c17f0566 0x13662a084618af2 0x13e627784090955 0xfbc29a82010959)) (q (w 0xc7452185ad0b62 0x274578420181be 0x37c4c9456f8232 0x2d3c1f585b50b52) (w 0x2b745ed459f8222 0x12b413c82b48b5b 0xad644a84f30956 0x182613f87f71429))) (q (q (w 0x18740e8889b02f1 0x292c09a875305b2 0x167e2cf8609087a 0xb6239fc11116d9) (w 0x1cfc3048135074e 0xb9426083350b3e 0x16b456987f50e3e 0xacc0bf8291078a)) (q (w 0x5fc31442b3821e 0x5fe31782b30a1e 0x2a159cb410d41 0x1524382459f945e) (w 0x17cc08c863c8b5b 0x9f42ab471f902a 0x48c4be8753026a 0x1cfe450868e8aaf)))) (q (q (q (w 0x2bca3f2c31d104d 0x1a40de85650e5e 0x13340e881e50c3a 0x1fde1cd83c51646) (w 0x9bc1268a170495 0x1fdc288871e9077 0xa5c22a817717ae 0x164419f810f0762)) (q (w 0xf1456983d70d4e 0x18bc0bf837f0736 0x5fe5ea887e821f 0x1cbc34988430c75) (w 0x1c1214bc6fd0b4a 0x1cbc1e083eb068e 0x211437e877f0eb2 0x210e1e287f781be))) (q (q (w 0x2c2c28248518f0e 0x288c09a824f094a 0x108c0558adb0292 0x1d340844853802e) (w 0x21464e78850912b 0xf6244dc4670619 0x234c1fb833f1192 0x22de16f89329143)) (q (w 0x16bc04b89091725 0x26c2469c6fd1722 0x23244d8490386f2 0x147c33f490987f2) (w 0xdb439449338a36 0x13e41cc436d872a 0xdb425e890309f3 0x12f448482910ece))))) (q (q (q (q (w 0x240e100868e8e53 0x14c637b8531107d 0x24cc0ea8903042e 0x229c0e484590c3a) (w 0x4d413a87210a0a 0x12b45dc82430452 0xf4c218842b07f2 0x202414883c50e52)) (q (w 0x13bc20c876704a2 0x1ca60878851097a 0x22843fa84671249 0x2c72481c4bd116e) (w 0x24cc46949098b52 0xb0c5ae84c9042e 0x240c1e98431060e 0x214425e84ef0e52))) (q (q (w 0xa62161c10f078a 0x1a3a100c5170402 0x16fa14cc6930a2a 0x27438045159042) (w 0xa4428b8bbc8e03 0x2e4c06f893e8e53 0x10242078a8090a3 0x1d410a80890732)) (q (w 0x16fc1ec85eb0dbe 0x13b43fb48d383ca 0x131428a83d88fef 0x8043fb45158986) (w 0x234c30e80170a2a 0xa4424184f7078a 0x234e5b784b08fef 0xa443fb83f9133e)))) (q (q (q (w 0x145410047f7916e 0x172430e8017173a 0xde41ec85bf03ca 0xb0c27b83c50fee) (w 0x10fa3fbc483021e 0x2284481c4671442 0x22dc08787f71267 0x24fe27688428fef)) (q (w 0x1fdc3cc85c91085 0xd7c2d48b928fef 0x1d42c084af0b6a 0x4d40888123098a) (w 0x1dcc07782d90b1e 0xb0c3fb83c503ca 0x12ba2c7c291021e 0x53c04488250a02))) (q (q (w 0xe6420a80270162 0x210e00b842705de 0x140404488c30731 0xfe4255899f0962) (w 0x2e54461c3d31086 0xb0c08783c50b1e 0x22522c7c2910fee 0x145c09b8641013a)) (q (w 0x444091830d14fa 0x1dcc16c825107a6 0x37c3c5829103ca 0x16c45718b36912b) (w 0x2e4c42883d30bb6 0x804034835f0946 0x187400b88c30e52 0xf142c7878b112a))))))) (q (q (q (q (q (q (w 0x1fdc161810f09ee 0xbea2c7c4830522 0x1d8a428c799099a 0x2144091882b0ea6) (w 0x1d8e3cc86d10b6a 0x2d3c0348a030b69 0x7ec08882fb1792 0x1e643b1861d002e)) (q (w 0x1fdc1e2858f01a2 0x226a2c7c10f0586 0x21421b0c46706c2 0x1e641e287638db2) (w 0x43c1e983610aae 0x7444cb88f290a3 0x1ac416c82d703f6 0xbec38f811107ca))) (q (q (w 0x1e6436885b50bc2 0xd841e28851002e 0x1fdc2c7810f07a6 0x28845c143e58586) (w 0x28ec0a481351456 0x16fc1ec85eb07f2 0x163e45b81e514f6 0x187428a82011109)) (q (w 0x13dc14883c50b1e 0xf6228ac483021e 0x14522c7c43f06ba 0x145645b810f1266) (w 0x9b42118adb14b9 0x14543cc893f0156 0x18723fbc2c307ca 0x1e6416287f703aa)))) (q (q (q (w 0x145616183e50a2a 0x79453d80ef0269 0xf943d487f78fae 0x214608782c30a2a) (w 0xc340e884cd15d1 0x804034850107a6 0x13dc1e288510e52 0x1fdc30e84831166)) (q (w 0x43c161851507ca 0xd861b083d2861b 0x1454161810f061a 0xf142668b6c861b) (w 0xf9428a87991166 0xe62186c30d0586 0x1024172837906da 0x24941fc833f0856))) (q (q (w 0xad413c81350976 0x12f43b384ef1012 0x43c14882c3061a 0xe6c5348814856b) (w 0xb0e1e282b50f0e 0xc3645b88a1131d 0x1b1c1cd82171029 0x43c1ea83c50f0e)) (q (w 0xb3a161c2c3056a 0x274554436d92ca 0x7e424a43e58c6e 0xcec08782c31362) (w 0xad41bf83d9067e 0x4542f9864e83f3 0xf140fc8799102a 0x205208ac2b50736))))) (q (q (q (q (w 0x1404266861d0402 0x120c3ce849103ca 0x1a9c1cd84f7078a 0xf4c18883d50d8e) (w 0xad408a810f0586 0x8063cc871e83f3 0x4541ea86c703f2 0x43c15a839b078a)) (q (w 0x2004363820083f3 0xf140fc811507aa 0x45615a839b021e 0x43c25e837f1361) (w 0x43c1e982b5022a 0x43e15a8115075a 0x1e0435085190d05 0x16f4107885c822b))) (q (q (w 0x806573884483f3 0x44a15ac67d0c92 0x12cc43d4113823a 0x211449885a50ba6) (w 0x43c310411d863a 0xace5c382b28587 0xc4632a882d0d29 0x19a41d6c0d3123d)) (q (w 0x1932204c6410ca6 0xf3e1de831d079e 0x12ee3478b810f49 0x197a28ac0690e9d) (w 0x1ca6034867b0e9e 0x18f43328bab0e01 0x1e0610489d88e03 0x1e960798b57054e)))) (q (q (q (w 0x1f7441184290c42 0x214609788e08fef 0x290a43dc8db12a1 0x16bc1a9836501b2) (w 0x1b5c2d2839d0742 0x189c316848f1302 0x1e0415248958c46 0xf1444a4781854e)) (q (w 0x229431788030932 0x136c11148a58fba 0x22964e788a49167 0x225640188950c5d) (w 0x230e0858bd90c4d 0x21c2470cbd90215 0xc742d2834f06be 0x247e1ce836490e3))) (q (q (w 0x24c60a680af0f65 0x2af4490804d01c1 0x2b4c4c783d6809b 0x24ce45283f90bd6) (w 0x16fa49fc5a50ce1 0xb0c4c383d7143e 0x24cc45283f90bd6 0x88c1cf81a69327)) (q (w 0xbf434a863b0bfa 0x205436b85a50eae 0x4a407c41a7908a 0x290c25880cf16de) (w 0x69c3bf839b06be 0x120c24c8845102a 0x7440bc880307f2 0x1d4432f41799006)))))) (q (q (q (q (q (w 0x7440bc80690cf6 0x135c1e28017092a 0xca44018ad3130e 0xf5c1a0833f0676) (w 0x17ac1ed89330586 0x264c30e88a507f2 0xe344364179939e 0x24ac2748822834f)) (q (w 0x203c2de81a717ba 0xf5c19d8179041e 0x17ac49989930586 0x1d4a0bcc8a507f2) (w 0x1d448c81350fee 0xe142f584af07f2 0x7942df83d706f2 0x2c542ef41a7821e))) (q (q (w 0x3cc490828c8447 0x88c0f3878f05aa 0xefa111c919002e 0x142c3bf87490dda) (w 0x74430e8069108a 0xf5c19d833f092a 0x17ac43f835f1492 0xf14161822307f2)) (q (w 0x88e1ed8179034e 0xe6c04b88710c4d 0x142c2d08815139a 0x2d2c194c069099a) (w 0x69c53783c50c3a 0x5e60bc83db0446 0x1784301897b0e81 0x116c2eb85d10e5e)))) (q (q (q (w 0x38443d41a786ae 0x273c44a40e191b6 0x1eca111c3c50932 0xd5c34746ed872a) (w 0x29c416487ea8e93 0x175c2e8872f0bc2 0x2f442f042c986ae 0x24d40c087eb007e)) (q (w 0x111c1fa85c30aba 0xafc15d82c9104e 0xc7418d845b06ae 0x19c433c866d0ce6) (w 0x73a2ebc1b707fe 0x1054010842d13b2 0x384179814b0732 0x48453847eb9246))) (q (q (w 0x9ec2da85d50d1e 0x6141df81350b52 0xa9415180cf02ee 0x128c40484f307de) (w 0xf143f5835f0952 0x273c02f88c28243 0x1e040c280cf039e 0x52c562842d026a)) (q (w 0x5045aa45d581c2 0xe2c49185d48fd7 0xf1424c85d70242 0xbcc0a584168243) (w 0x175c09080e10bab 0x5e40878499078a 0x148a090c3db0446 0x1f940eb83570592))))) (q (q (q (q (w 0x19e433686730c3a 0x223c31d42c98ce2 0x2a6433e86630d1e 0x16d42c585d10a47) (w 0x5dc08883e90b82 0x2c07182a701f2 0x175e1cd83ef1006 0xd3c1a6831d0e91)) (q (w 0x1a3c2b7863a8e93 0x1a44eb47f78cc6 0x33c1df85b1139e 0x4cc14245b1878a) (w 0xa92411c80909e6 0x175c27c45b18b62 0x82425484a50086 0xa94153800b0162))) (q (q (w 0x175e026873912fe 0x1a8c4e780690ae1 0xa8c067817710db 0xa1427984a5054a) (w 0xe640138415085a 0xb2449882f31246 0x5c30e810f07de 0x208c2ef488f878a)) (q (w 0x5c44784a90946 0x43c1f782c91262 0x290c3fb4823878a 0xa9c0bb85228fef) (w 0x16a42e887f7019e 0xfa42e085b50b16 0x24c4411839b042e 0x200c00b861d0bae)))) (q (q (q (w 0x88c09083ef0592 0xf14087817907b6 0xf7400b8a4c8593 0x19b4339861d08b6) (w 0x4d2291c6710cf2 0x1ce44a845d792c6 0xd7c25385b08fef 0x105c3f980270732)) (q (w 0xf1429182f31262 0xf442eb87f70c3a 0xf142918987002e 0x16c604e87e88a47) (w 0x1c7a3fbc6650c7a 0xf1440183b10736 0x88c09082c90a46 0x4860bc83db021e))) (q (q (w 0x157400580370301 0x21fc2ea85c306d2 0xfbc1fa81a10bd6 0xc6c0d38827088e) (w 0x19cc33b831d08b6 0x12641e286710cf2 0x222201bc1b707fe 0x52c20a844103c2)) (q (w 0xde01b80e105e6 0x68600b83290c39 0x5e456980370566 0xf6c09083c5021e) (w 0x3cc3a98952806f 0xca20d3cab10f02 0xf1430e8a6f0cce 0xdc31081a70593)))))))))) (q (q (q (q (q (w 0x5e41ed810f0242 0xacc1e2893e806f 0x69e13e82d28243 0x69c07c8111052d) (w 0xa943c082090ec2 0x21143bf83bf019e 0x1d3c33141a78566 0x5dc2d280690d0a)) (q (w 0x1dfc1df80cf054e 0x69c0fc861d108a 0x4841eb83410446 0xacc1ed810f078a) (w 0x21fc1b4835f02f2 0x48601b83f90bd6 0x143c33883c50239 0x1a0a0d3c6790ce6))) (q (q (w 0x164a0fcc45f13a6 0x88e3478ba706ae 0x476111811d0c51 0x1a0c34d811b11d1) (w 0x7e408e822383f2 0xb6208ec3c502f2 0x1d843c081f981e6 0x261c08e82c91562)) (q (w 0x5e41ed810f034e 0xde090803707f2 0x276a08ec71d0c69 0x5e64c8812183a2) (w 0x69e19f83350ee1 0x4fc4c287dd092d 0x266409a81e30392 0x199408d8178852f)))) (q (q (q (w 0x29c20bcc6990cfe 0x45437e872f139e 0x82414b8ab702f2 0xde41c28b09095e) (w 0x64c56e81a707ae 0x4561618037078a 0x16340bccae30475 0x215214bc6110a5e)) (q (w 0x259414b86330cae 0x197c59c87da852f 0x184429782970cf6 0xe1425781f5052f) (w 0x5c4c783d706f2 0x2b4c08a83c50c3a 0xace01b8add1492 0xa9c3ee844d087d))) (q (q (w 0x12bc10481fb01e6 0xf5c1bc83850bd6 0xf6c159898f002e 0x2b7456981150586) (w 0xc7c10142b3806e 0xefc1e0800d0102 0xaec15280cf0e72 0xb2a006c1f50932)) (q (w 0x364b2800d042e 0x19fc32f856f0c6d 0x1dfc2c18223001a 0x292442286d1052e) (w 0x43c1e2861d002e 0x2b7408a82c307b6 0xbea006c2b3006e 0x1cbc040c1fb0222))))) (q (q (q (w 0x8c419742038dfa 0xa940fd82d7019e 0x202111c3c516ae 0x1dfc39782230412) (w 0x5c1e288450dfa 0xb0c1ed82b3001a 0x2c22006ca49022a 0x21b2040c379070a)) (q (w 0x11540bb8921019e 0xcfc569861d131e 0x2b7404083d7066a 0x27ec5b04223806e) (w 0x2c241b4822315ee 0x34107808110ba 0xdc161811515ba 0x1a1c28a8664801b))) (q (q (w 0x125412b88c4822b 0x19cc2fe845908c6 0xd4c1aa82bb057e 0x162c3ab8a7106a2) (w 0x1cbc40a86d71166 0x260408d8551108a 0x200c33c865d0cda 0x4d44f18ba88447)) (w 0x12bc40482130f4a 0xde41c383851246 0x64c0d383d711ea 0x567)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34458333921648306532245536),(1,216055242899462),(6,138555110088925),(11,1425561),(24,596757224603021240072737587334),(27,138554774470877),(28,76171477058537498595442720),(36,96768768655499),(38,1094477526070435974),(40,8707921672960638042284),(48,106115221495975),(50,1992356458997280227334),(55,1425551),(56,134156727574675),(58,1085473625216540847),(64,1094496219781619895),(65,75263602219314245438480520),(67,12550594707),(69,116010826260627),(71,133605830647955),(81,9335169524304802873450),(104,1139544312495554741),(106,190221015015453),(107,213858971246598),(109,2176950012070290743302),(112,1094477525533565062),(115,12483526811),(116,3383607),(118,856688964965921420879203614738),(119,1139543208688459933),(122,116560246309013),(124,54407565547911714012545164),(135,16309264443),(137,105563586494497),(138,72544035498877165318299690),(142,10552375363259330912270),(143,35738087718941),(144,102816082640945),(150,222104838832168),(157,8486331036855090684078),(188,767592343199626041841764655127),(191,623996742166783315453441564764),(193,4722929499351104184412),(208,128654538440796),(211,1058467422225785007),(233,102816283852946),(234,100613904400431),(245,8892393607402158932140),(246,1080994214576505000),(247,131954281685166),(248,8634112159971199967296),(249,1080969476101775532),(251,17833685210871661313736710),(252,995401632333406363),(253,9150454355355659141272),(254,7626800101776696917023053826572344),(255,7626800101776549144912080545464376),(256,70375925579805),(257,614090802155988460650764435548),(267,12886147105),(271,921139219441970303187357958226),(273,5111642645317072300277990049939514),(275,8966176068551893524630),(298,1842038771873669164),(302,102816284008587),(304,96718788228419618550841369),(315,106114751766609),(324,1116998273120780440),(326,1116994424628682904),(331,5030607092158840181027920857677871),(332,1117024664687747178),(345,5111783787710920996911278472945821),(346,8633941003395022946368),(353,16309264570),(360,616567590699987023428794720417),(366,4427619444241717592088),(374,12323893270796965593160),(381,106394622792095409355063328),(383,13208332681419164295238),(386,7416487435122425118868),(388,66498447215172375098359956),(390,626472622245421642648276017308),(391,1085464278494945414),(392,12766281934766437531740),(400,190222692925451),(405,70373911822362),(411,129207784546474),(414,130307833077937),(429,1966289),(430,1745105),(432,76473524293741835787444381),(434,4206235996809310306322),(438,792356585258758943291015036960),(441,1558296054041370639),(442,481935739811241998),(443,133605831155925),(448,76171514199765411257778348),(467,129206173704365),(470,157233853997081),(473,950360687183601812),(474,136903761952921),(487,12766200827090110742610),(488,136904701657257),(489,139103053611165),(493,16913244316),(494,4169450600000012017696),(498,58035302214915136739008544),(499,38690238436166247341850650),(512,136901480038553),(513,1094493469995614355),(515,70374113124366),(516,10552654602935479763064),(526,36573880323514957748928556),(529,133602945179801),(543,9150670557827942711496),(548,128655343083563),(558,1135039057962729504),(560,1878134643665371195),(562,37480722275694266527842348),(568,1058458625931321514),(575,623996742093032377856328007761),(578,61147003124512628533347499552801423432),(583,8389328928),(591,1878064824006098994),(604,1085496717645291693),(605,594281946773377150283900231694),(612,1139547609419391129),(614,1245217),(615,1117027414004564148),(617,623997044361407791257462661287),(620,1292666692107206715),(621,38690238458672697787777056),(623,544999334170386520),(626,36574175471417936736157721),(630,10470228001),(636,75264635376620353927921814),(645,3473536),(656,213856219643910),(658,213308745809960),(659,34456525915544702910005266),(660,222652312666118),(661,224851335921670),(662,76473598089726430331855014),(663,3449143),(664,34156139369243294581514272),(665,1932114615060791328),(666,3547451),(667,10589007627788848300124),(668,139104126632042),(669,3514649),(670,1049465169229701263),(671,3023135),(675,70370891874318),(676,3547423),(677,8633913992795529773222),(678,83021718093838),(679,1094503917571121322),(680,3539072),(681,218258695880776),(682,102816082608267),(683,106114617417881),(685,17531121683048928624328710),(687,1040432130579177622),(689,1771099121151471960078),(691,3547439),(692,11437526296992653131814),(693,213310893555784),(694,138555109081181),(696,1771099123350495248398),(698,3547447),(699,139104933011676),(700,3416379),(702,1693419988129865753),(703,106115221545129),(704,12987624804170586619936),(707,71031291804394930120867886),(708,8681324441756734285428465414176794),(709,3547457),(710,576491542320398358),(711,614091105974079549972671955100),(712,121510599155912),(713,8389263392),(714,190770636734478),(715,224306009833544),(716,1765467133854670854),(718,3383631),(719,1094475876802838662),(720,3481935),(721,3514703),(722,70375925579858),(723,9187564032779745624237),(724,3383643),(725,2842911),(726,238048227098638),(727,3514715),(728,1288059733152104473),(729,126457260597391),(732,38690090862202111517982752),(734,1099011914909311159),(735,132505983885488),(738,3449191),(739,824256599686439062),(740,1277985),(742,508942496047685664),(743,33853797224871843798024232),(744,3383659),(745,3416427),(746,127008761045127),(747,842272097640358027),(748,1139547609419407541),(749,132506655146185),(750,534850550051423518200377278598),(751,1053945129088696492),(753,8633913992245169733770),(754,13909421554458960920656),(755,16980344949),(756,7121253956603356496011),(757,133605831188693),(759,3416435),(760,3449203),(761,7584055384),(763,94018714427538),(765,235853633372186),(767,13577871088677286715472),(768,4362567736),(770,1139539910891774109),(771,576529479565672540),(772,1121515067424448672),(773,1121528814004240556),(774,2031745),(775,869296445190471852),(776,3440768),(777,576522881958805552),(778,70370891841550),(779,1085473625149415596),(792,8892326045160135958683),(812,157240632139808),(813,9298028305192797995054),(819,16913399937),(826,136351925075995),(836,1094503917571096749),(840,10552672619530864033806),(843,5111781311528574055189794104475704),(846,106114684625049),(847,1116994972370542650),(849,131954280636463),(850,183626025746502),(851,14832836817),(852,3383583),(853,1117019161626460249),(854,8486186887577791701081),(855,576496490458251296),(856,1117024659184681049),(857,157234122457110),(858,10552654605132086386710),(859,95668988403846),(860,1058448728246075526),(861,10201538649),(862,38688024556625685391785998),(863,12550815771),(864,3449209),(865,12987642871347265142816),(866,1094503917638443206),(867,14564294809),(868,3383599),(869,4464634531778367258656),(870,2892063),(871,194066956681238),(872,3383424),(873,3088512),(874,8966176068551625236614),(875,70374918848544),(876,2891904),(877,70374650413088),(878,100617260703894),(879,139104530112690),(880,9150666051479267770566),(881,119311240405195),(882,170976205783054),(883,3022976),(884,71334740879533037279838348),(885,1058448728514674830),(886,1094490720478617766),(887,1135043455740772441),(888,828762948495417479),(889,76473524293741835720483018),(890,309519165923712734181814820878),(891,11806425149669892284448),(892,131951865233501),(893,576527280542253112),(894,3506304),(895,2351232),(896,22747295570864065900159205360663762297768324104206),(897,1035927981732978822),(898,157234122457102),(899,157234525331470),(900,106115154436256),(901,124523824041323385426673696),(902,1094477525801844870),(903,76171477315285565692125362),(904,8892375605098747134086),(905,1085497268139057325),(906,1085496714558021771),(907,166578159304718),(908,1288132309710798862),(909,1364693503376097294),(910,157233853964302),(911,1080947482043318360),(912,139104596893867),(913,316932297315501116812438011930),(914,1139543212648366288),(915,136904768422041),(916,69520318997290987234385962),(917,9150666008041980919840),(918,1121530463808848073),(919,3514721),(920,4169378527561963135008),(921,4612046342135665262624),(922,1085473625350676640),(923,37783211921949166198521888),(924,102814874558598),(925,194069976924186),(926,1292566082363932698),(927,12766227891567956033595),(928,1657393389933256808),(929,1139531664957218976),(930,106115288629401),(931,1040432131049119914),(932,1504334232641126414),(933,316932297315451575566598406158),(934,1292563883072208918),(936,4722830383871055749134),(937,106114617548960),(938,1040432131183337622),(939,3416445),(940,3514655),(941,136905573728409),(942,9187573042176412975271),(943,869293696008708268),(944,106114953126063),(945,1117024659184812124),(946,6899915550115495256198),(947,1139547611231617208),(948,869297544769192109),(949,12550815883),(950,1139543762806513837),(951,1589797059895279630),(952,1062978718233223343),(953,132504104665263),(954,1139547611231699122),(955,1094504467595583658),(956,1040432131049119886),(957,2892111),(958,4722780858020526293006),(959,3416411),(961,9298280537558256320614),(962,2744607),(963,16644571265),(964,1085494517078286505),(965,136351656714294),(966,128105185681580),(967,132504104575136),(968,1134992872366907451),(969,9298212941231439749181),(970,136354877939814),(971,9150670557827942449320),(972,16644964481),(973,102816619602090),(974,132505715417264),(975,3481969),(976,1089973926376145066),(977,9298244509318241452204),(979,1035929631336022183),(980,106115154428032),(981,98967926169768),(982,1950089428668399654),(983,316932297315501120111107112986),(984,6899915548466227757198),(985,1094477526070509718),(986,1918659564040838266886),(987,129207784136843),(988,70376328200224),(989,455616342022563348727372857480),(990,1085466478122492076),(991,1116998270905163831),(992,139104932995265),(993,66498041350774506225090708),(994,129207784038539),(995,1139543212648317098),(996,1139544862318485724),(997,1360165705768886314),(998,1117027414004408500),(999,139102986346675),(1000,138550948364315),(1001,3481963),(1002,1630362445917151279),(1003,132504104657065),(1004,16980344941),(1007,16912711773),(1008,747786514375139103323181146126),(1009,131953072807985),(1010,1630371792169033826),(1011,9298276039463032750258),(1012,157233317150742),(1013,1121523314097250473),(1014,1116998273120706712),(1015,508965587670917152),(1016,136903694032953),(1017,616567893005251421378190950552),(1018,9187577558973267247304),(1019,86447051359340069157986336),(1020,1914089222441615402),(1021,616566985831122729758635704488),(1022,73450729886136376067539078),(1023,8966176068551893532811),(1024,1139543212648243404),(1025,16913006721),(1026,792729753094414482),(1027,136905573867689),(1028,136905573990569),(1029,12282159242),(1030,70374649995286),(1031,1094498968359362743),(1032,481935741623205910),(1033,1040432681274703918),(1034,70374918914080),(1035,1966209),(1036,8389279818),(1037,12765664863546524254214),(1038,2066283061724913516558),(1039,11806479192865420607517),(1040,132504104632497),(1042,1085497268072095913),(1044,1121528813870252208),(1045,106115221397657),(1046,190222693007389),(1047,73448995856160252103032966),(1048,8523206506205483950226),(1049,8892375597952793968813),(1050,1053945129424298158),(1051,1292603467705745440),(1052,4722875448457316319264),(1053,75264487744118768528711830),(1054,66526628151328),(1055,202317723697256),(1056,193522167259168),(1057,344406135512994401423898446733236449493166),(1058,3408000),(1059,8670987639222433071242),(1060,8486475166888049688710),(1061,76473708761179823500034248),(1062,76171292834334579537576138),(1063,56221766037669437796352171),(1064,9298244509318174343337),(1065,76473708770192521587777689),(1067,9187577560621595115701),(1068,1085479673805676713),(1069,1657386792527601711),(1070,623996742240588306150480822446),(1071,626472622134709629916601049248),(1072,136901614297260),(1073,824256049930616982),(1074,9187568552321285021865),(1075,37783212016548400826384464),(1076,1121530463808970968),(1077,1139547611231781084),(1079,102816686727315),(1080,100953275606871698645417998),(1081,134702725243019),(1082,940909693458729988909940834361),(1083,1121529911972389045),(1084,190221686227003),(1085,8965959889170965151878),(1086,76171477315273469722001586),(1087,9298276039463033012434),(1088,114852565094406983399596124),(1089,129758144512204),(1090,106115154051119),(1091,133605831123122),(1093,1040432681274704047),(1094,1121528814205984976),(1096,101167352135815),(1097,129207784399018),(1099,184170345349134),(1100,76171182126824894981734459),(1101,1139543212648112304),(1102,190223901089821),(1103,576496490189815840),(1104,9335147005214604370076),(1105,41210997066852412905024768521708699798),(1107,1139544862251368625),(1108,1052325204574700079448079671344),(1109,70370891874326),(1110,34458186266644119179288594),(1111,111233498888057286883606542),(1112,1139543212648317132),(1114,1441218405574606873),(1115,14832705692),(1116,4722911480553876947000),(1117,224851335962634),(1118,134702725242907),(1119,70374113148957),(1120,136904701657289),(1123,8486371569801828384942),(1124,139104530219221),(1125,1139544311555645621),(1126,1067482319538315442),(1127,1139540458902626459),(1128,127008761258150),(1129,73450730061794905893175443),(1130,116561924382855),(1131,4722780858017976107030),(1132,7121285486749557293206),(1133,102816082534539),(1134,129205166907531),(1135,10268893322),(1136,481935739811217422),(1137,129205167038618),(1138,1094477526137757862),(1139,9335043363591919697976),(1141,136902151168176),(1142,8560329705972183711912),(1143,73146875099735434166681735),(1144,127008761127081),(1145,139104060121269),(1146,16711885004),(1147,139103993299117),(1148,1139541013624946888),(1149,1121523865061171353),(1150,96718788498638895130804256),(1151,11806479192865622065184),(1152,139103993299149),(1153,9335169526511544615112),(1154,842273746773524627),(1155,1121529912375042229),(1156,190772851474464),(1157,1121523865061089449),(1158,1121523315305275561),(1159,1139547611231355037),(1160,9187528003982458257580),(1161,842273747645841542),(1162,842273747646120104),(1163,8523238036351483216022),(1164,9298244509318174482601),(1165,1121530462130831532),(1166,1085468127255666827),(1167,36574212301857339982020626),(1168,133603213631642),(1169,1121529911972421813),(1170,139104933011692),(1171,139104597450925),(1172,76473745663681218024734920),(1174,1558296054108184591),(1175,1085497818096500936),(1176,1094501715594895495),(1179,157240564908046),(1180,1612398074985767010),(1181,136905506963669),(1182,4206258514807447158802),(1184,1099011913835520147),(1185,63144699078106218711876478354193866778),(1186,133055471313042),(1187,9150666051479267909830),(1188,1139543211641569480),(1189,100067437764751),(1190,76473708765688922161709228),(1191,508963938671919136),(1192,1094477524124123270),(1194,109416420453971355838570524),(1195,2066283061724913541134),(1196,9150422813659686715424),(1197,819746951604134034),(1198,1121523315305357481),(1199,138554573168781),(1200,1135041812513890484),(1201,102815948316811),(1202,1116992773347090489),(1203,1058448728716075162),(1204,9335174016363987919017),(1205,1425423),(1206,9187564022332774514857),(1207,1085463729074946190),(1208,8634098642579275219111),(1209,12953452577),(1210,1044962122311000233),(1211,1058470170870497418),(1212,129207784259722),(1214,106115020071065),(1217,139102986313901),(1220,1099011915513651410),(1221,1040428282691272873),(1222,12550750355),(1224,544971292731113504),(1226,1896072624640639014),(1229,1053939631262097546),(1230,106115154485408),(1231,8966135548799832473746),(1232,130304208887976),(1233,18438037404183536125165574),(1234,1040432681274695830),(1235,1085495065357689003),(1236,8523413684433464967302),(1237,8523413686082732408966),(1238,65289336892081614470955143),(1239,7121285486199600152726),(1240,139104597213340),(1241,8965986917367544086688),(1242,132504104665261),(1243,1049465720260690092),(1244,1135009371148263485),(1245,1121528813870399654),(1246,139102986543277),(1247,128104850071694),(1248,13651113095330943262770),(1249,9335174031210079281335),(1250,1139547611231772898),(1251,1139544861915381928),(1252,9187577560622870315190),(1253,576490991020875790),(1254,70371898556438),(1255,1572897),(1256,1085496717980573866),(1258,183626025746446),(1261,102816149790890),(1262,102816149790893),(1263,842272098177376424),(1264,1139547061408858292),(1266,1116998273120755879),(1267,1094503917638443174),(1268,101716571013289),(1269,6862977020473640075402),(1270,9335169526511208620205),(1271,1139539913509134509),(1272,1139539913509036205),(1273,9335043387783793320084),(1274,102816753819818),(1275,74962293205222904917500072),(1276,10469515297),(1277,106115288719532),(1278,1116978479696125980),(1279,72544257030989021202415756),(1280,102265051127866),(1282,1139543212648366256),(1283,183625623142470),(1284,183625623142414),(1285,100617260753031),(1286,101716906614955),(1287,1139544862251368620),(1288,1058470169796796554),(1289,869293695874416782),(1290,1121502421899878560),(1292,96768768532615),(1293,828762948562706598),(1294,1085466478122492072),(1296,139104060317896),(1297,74962256293718160435437736),(1298,130304678682797),(1299,1085496717980590253),(1300,9187577558973266985127),(1301,130303873360038),(1302,1585337445162647584),(1303,133603012305043),(1304,1053944579802652841),(1305,1058442681200779406),(1306,134705611301043),(1307,139104396075228),(1308,1121528814205984944),(1310,70375925481486),(1311,119309361143974),(1312,106114684518552),(1313,190222693007386),(1314,8892398125847945208020),(1315,111612913737874),(1316,16913465473),(1319,134704335896755),(1320,133605830058035),(1321,138554169589835),(1322,1103483076057931942),(1323,824256600088961162),(1324,106115221586095),(1325,106115221545133),(1327,842273746907775115),(1328,824257699600760999),(1329,7969822195093433688199),(1330,9298280541963685331113),(1331,133605830836371),(1332,12886179873),(1333,8117486221324924985492),(1334,1139545409590984885),(1335,136902150955161),(1336,193521630543904),(1337,1080994218401956011),(1338,1049437680969285774),(1339,126456722931745),(1340,128106460790951),(1341,106115154485424),(1342,8744810635517526139046),(1343,14027415690),(1345,792729752825880710),(1346,74962293209700666021634215),(1347,75264635363083714307678358),(1348,788225054022451334),(1349,96768432914478),(1350,9150666051479267508390),(1351,12766200846878434131994),(1352,824254950284607626),(1353,9298240006267967209642),(1354,4206258514807447158807),(1355,190222692925466),(1356,199018786078762),(1357,85772310077578),(1358,65289078511559944478818440),(1359,95666101813270),(1360,101167352135833),(1361,8892389116999019921579),(1362,76171477315281164759933111),(1363,139104395952301),(1365,130304678707373),(1366,73450729886136926427553966),(1367,869297544769233071),(1368,136902151102633),(1369,111612980969628),(1370,113643749955257346237980728),(1372,8965986917367275708586),(1373,1841985993033531402),(1374,133603213631658),(1375,1094477526137757831),(1376,34155253799430815851380785),(1377,5132063720527541468419681311613080),(1378,1053969871388590215),(1379,106115221389464),(1380,8117432169882656637076),(1381,1085468127255675049),(1382,9298240006267967250602),(1383,1094477526070419595),(1384,1040432681274720431),(1385,16913244361),(1386,10201079841),(1387,9298280542513306992820),(1388,616567892008974100318041473176),(1389,824254950418882710),(1390,1135040712532615389),(1391,66526359715872),(1392,102265050841115),(1394,1878134643665412155),(1396,2176931999321182961678),(1397,133605830877331),(1398,235849203843086),(1399,9150620988537844391975),(1402,797233352721899662),(1403,1094503914618151085),(1404,96718788444595699669393440),(1405,74960485190085164005523606),(1406,1121502422369714342),(1407,1139540460647669941),(1408,157788307865629),(1409,837769598330101899),(1410,128108541304966),(1411,6899915550115562381482),(1412,1099011913835569335),(1413,1067480117562171565),(1414,792729753027199111),(1415,6863017558368784269427),(1416,13208337187768711438383),(1417,1058470169058599051),(1419,1121530463808970936),(1420,96768768655375),(1421,579425760714622238660811366566),(1423,1121529912375124149),(1424,213858702778378),(1425,1085489020795486384),(1426,1121502421631434912),(1427,9003105606937009897652),(1428,1139543212648169648),(1429,1139540460513362088),(1430,121504625459232),(1431,1657395039200673840),(1432,576519582752784426),(1433,1085497264984948905),(1434,157234122580000),(1436,9150449851754151936057),(1437,166029477404714),(1438,130304678666394),(1439,3288653839),(1441,14314966166514163875880),(1442,9187573052623585460403),(1443,1134992876594921504),(1444,1058458625931436205),(1445,2064513),(1446,119305602301984),(1447,1966161),(1448,869297544769151130),(1449,1049439880529387670),(1451,995398333932773533),(1452,824254950418858126),(1453,1121528812863299737),(1455,576522881690370096),(1456,842274297670418578),(1457,1572993),(1458,3099395317540994605066),(1459,2398310943704054194182),(1460,12766281934764289785882),(1461,131949985988640),(1462,131949986021408),(1463,8486475166888049926291),(1464,136351656190009),(1465,229254349078554),(1466,1135012664582864928),(1467,2064477),(1468,1585405615890104352),(1469,134702188167317),(1470,227051298832398),(1471,9298239962829606625341),(1473,72846414644858892733243558),(1474,8633913992245169700998),(1476,1747463181846544456),(1477,1360178899841269774),(1478,238046415134734),(1479,6899906536868456636566),(1480,70372703862806),(1481,190221686292539),(1483,1085497268139008167),(1484,53175245572228331539964286925090848782),(1485,1121528813870317752),(1486,1116976279062282272),(1487,3948017595378846400537),(1488,8966171564952132108460),(1489,10470252679),(1490,6490995067489639504846907622416416),(1491,128655746220065),(1492,6899861494274374975636),(1494,8966176068550148702342),(1495,83021718216736),(1496,12483518599),(1497,1523739),(1498,138554169442397),(1499,131949516259360),(1501,1139531664017686696),(1503,9335147005764091469994),(1504,1396214294466838550),(1505,1121529913448792245),(1506,73450914529229594131062918),(1507,9187573050975391776947),(1509,105563586011200),(1510,23220543517),(1511,128105185681579),(1513,128657021468764),(1518,1121528812863414441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968144,get4 s1968144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe14491880915b1 0x82435f42bf86f2 0x10cc03481350ae2 0x7440bb833b0922) (w 0xcd42df84551692 0x85c15f83d7067e 0x2d2419f81ea8593 0xb242c888f50d4e)) (q (w 0xf6c15980170c3a 0x3426b822315a6 0x126408780370886 0xe143fa41eb878a) (w 0xace56983d711ea 0x75c39887f1129d 0x200c39481150236 0xe6c2f981148593))) (q (q (w 0x115430e81770592 0xacc19f8335034e 0xf14401822303d6 0x135c221810f0932) (w 0x7ae01b8add001a 0x2d2416881e91649 0x238a111c3350b7e 0x248c48d42c98c62)) (q (w 0x88c1eb8379070a 0x2c8c49186168447 0xb2411186a70716 0x4d45ab86088447) (w 0xe6c3fa84c1146a 0xcd42288b490e3e 0x88c33382b3067e 0xf140f582c314de)))) (q (q (q (w 0x2b74569800d07b6 0xd443be41eb806e 0x18741d38069092a 0x9400289eb064a) (w 0x9141cc82e705ea 0xe1427984af0486 0x11ac25c83d706f2 0xf144838bdd026a)) (q (w 0x21dc305422395a6 0xe2c19f84b90922 0x46c11188f50d4e 0x7ac01b8add001a) (w 0xb260eb8b3a8447 0x202c5178a910499 0x18740c4819510c2 0x29c42e085670592))) (q (q (w 0xcd422a81770236 0x88c33982b3067e 0x3408783c50cda 0x200c0f5803715ba) (w 0x2afc43786b88447 0xcd422a8b4910c2 0x88c04083d7067e 0x88e0f58037001a)) (q (w 0x115441d81951015 0xacc19f833508a2 0x1444442861d0ee6 0x2d82159c26f0cf2) (w 0x9bc51782b3041e 0x3456e81eb0446 0x1fa2006c037021e 0xdd433e40378e9a))))) (q (q (q (q (w 0x80434941eb8c92 0x27c07642018ca6 0xcac17e839d0efe 0x20f440a88451156) (w 0x88e04e880c81db 0x18c033809f0a55 0x7444c842b38b2e 0xec2ad42c98b7e)) (q (w 0x290c15e81bb002a 0xb2c2b488711532 0x1f4c3bf809700fa 0x16342c585750b42) (w 0x154428588451322 0x7d4313825b0b4a 0x17ac36f837f07de 0x1f61e282c907b2))) (q (q (w 0x3641a98355123d 0x1694076883d102a 0x12641e2807d0c9a 0x43c15a83c50402) (w 0x3453483c50f0e 0x3b6024870c80fb 0x1dfc1ab882d0c9d 0x1492087c8450dae)) (q (w 0xb2c0ec81db0572 0x18c2c58b21059e 0x29c446b84070b82 0x193434780d306ae) (w 0xad4100825b021e 0xf1403e878714d2 0x2284006407d8c3e 0xde04e8036821f)))) (q (q (q (w 0x163a0ddc25b0e61 0x3445b8467061a 0x48609082ce8403 0x25c37585b30731) (w 0x3a42b4823d026e 0x64c12d81210b06 0x1b7c1bf81f50c5a 0x340d383d906f2)) (q (w 0x88c31e40e9916e 0x1efc398864f0d62 0xf14074861d002e 0x7442c340e98f0e) (w 0x101c4a7805f00d2 0x198433283570836 0x80407486690c8a 0x1f408782c3078a))) (q (q (w 0x1f631189f90f0e 0x75c53880690edd 0x2efa074c69915de 0x34409a81851456) (w 0x17545628427085e 0x1fda100c0e10296 0x682111c5c10a92 0x1b5a0d0c7870402)) (q (w 0x10d40f1849706a2 0x232c1e289ed026a 0x2f4c1cc423d87f2 0xbc439583af0152) (w 0x6840708787047a 0xb0c03e800d07a6 0x4e401b423d878a 0xa5a01bc6850c76)))))) (q (q (q (q (q (w 0xa5e3c385a514a2 0x198a01bc3f9006e 0x5c4b28037052e 0x6841fc823d0c3a) (w 0x1f416183d3078a 0x160a01bc9cf001a 0x17c1d7836d16fa 0xd6c4e781cf062e)) (q (w 0x4d40b1816d02d6 0x119c0e880cf0412 0x276c15382a305e2 0x1e1c0c980e10ee2) (w 0x1b1446589b68343 0x2cea11ec2ef07ee 0xdb414bc5830d92 0x226c22a81d102ee))) (q (q (w 0x88c17d42b588ce 0x1992074c0e90376 0x259415a80e90e62 0x187400b823d15aa) (w 0x237430283250342 0x1e1c1ea83c5006e 0x3403e82c307a6 0x1e6439540378c46)) (q (w 0x3a60bc881c80fb 0x5e61b484a703a5 0x17042ba80e90c3d 0x1902074c0690b02) (w 0x6863c589570a2e 0x3a616a825101d2 0x6ee35485b50b01 0xb640fd81e51741)))) (q (q (q (w 0x88e563828d024a 0x34411ec12503f5 0x3416180370446 0xa364ee87448447) (w 0xb5215ac77303ca 0xad40688761051a 0xb0c01b8223002e 0x6845964223801a)) (q (w 0x7d424b805f06a2 0x4d45ab8435161a 0x27b412882d91196 0x13343b981e507f2) (w 0x88c1e980e10402 0x68600682c3006e 0x210c4d081e90f39 0x82425284a90a0a))) (q (q (w 0x176c0798b57054e 0x7ec3c78ba08403 0x82441080e8851b 0x2d5c100806903ea) (w 0x68430e828d0222 0xdc11183d3078a 0x80a074c00d0586 0xf1407480d10f32)) (q (w 0x1d12068c00d006e 0x48c41580170ea6 0x34601b822301a2 0x3a60c98ab90545) (w 0x2e8c1b480871091 0x1b7c15281d3076e 0x129422685048343 0x684104823c8403))))) (q (q (q (q (w 0x43c0748017116e 0x34400682c3006e 0x276c104875e81d3 0x23ca087c1930546) (w 0x7ec0d0c8cb089a 0x80e1518b5705ae 0xe5418b81670055 0x220c28084ab0716)) (q (w 0xa9c1ad806f0402 0x7ec178802f01e6 0x80c104870d026a 0x23741b083d307aa) (w 0x3440748605021e 0x5c00682c3006e 0x3440748605021e 0xde01b82c3001a))) (q (q (w 0x12f44d8837f057d 0x24940d889da81a3 0x5c4048135030a 0xb0c06883b10992) (w 0x3460068037097a 0x1922074c4330921 0x2e8c05840f3971a 0x26c43fa837909f2)) (q (w 0x2684153898d116e 0x1d9c40482790502 0x1f04282833f11ea 0xdc25e82c301a2) (w 0x276c00b40d1801a 0x229c53983f90fe6 0x23d4277842b0862 0x27d409a410f897a)))) (q (q (q (w 0x43c4e2846f089a 0x12f41ea890f100e 0x7e4153410f87a6 0x9e44e389a1114e) (w 0x201c2778431021e 0x24941e988f5121e 0xdc25e80d107aa 0xef201bc00d0586)) (q (w 0x2af2068c31d0b2a 0x43e57589210bee 0x2c0fccacf1241 0x2cac56842019262) (w 0xa3c2cf420383be 0x80c00b8aff0ed6 0x212c24889310852 0xcec040820f0b7e))) (q (q (w 0x83c4514203867e 0x88c05680e48447 0x214c57f81f912a2 0x2041ec833f1262) (w 0x88c1fc810e8447 0x3445b83d90406 0x43e01b82c30102 0x2afc0cd80170fd9)) (q (w 0x13455e81f91416 0xdc161820f021e 0x1ecc0a187fc821f 0x2bfc0cb81351016) (w 0xcfc19a81a708aa 0x2bdc04088a107b2 0xa3a0d3c00d006e 0x1ecc11381430342))))))) (q (q (q (q (q (q (w 0x13455e80af157e 0x3408782c3034e 0xedc1cc410f806e 0x241413683f9081e) (w 0x5e443780ad15d6 0x83c4d888b703a6 0x1cd44d940818102 0x43c0408b5710be)) (q (w 0xdc161820f001a 0x267405789ae8103 0x2bdc0d38b57009a 0x43c161820f0102) (w 0xda41004081806e 0x92a056c4bd1612 0x2bdc4308767071a 0x83c58480ad07f2))) (q (q (w 0x20416184bd1386 0x93a006c00d006e 0x27d4125403794ae 0x1872040c135122a) (w 0x79c2d340ad8f62 0x12f43968928821f 0x68625f880882f3 0x69e33883750c8d)) (q (w 0x7320fcc02302a9 0x8060aa804900da 0x80e0e4853d0395 0x88e08486b315c1) (w 0x158a113c1770ae1 0xe8c2cb423d826e 0x8c4142428d873e 0xae61e38464856b)))) (q (q (q (w 0xb2c12881d11025 0x13ca15ec2cd15f2 0xd32134c26914aa 0xf241f542bf80d2) (w 0x1e144ea42c386a6 0xe0423988f48593 0x10cc1398bdd0926 0xd5c41b42d1825e)) (q (w 0x56c4d142d38fd2 0x6f403c803f002a 0x159c086810b037e 0x20a200ac2210a92) (w 0xb3201fc88d0362 0x562c582cf002a 0x26405a80770211 0x162c2b38b9880ef))) (q (q (w 0x8ac05e809282b7 0x10c08080ff0706 0x38c00482a7054a 0x6f65598454817b) (w 0x92a110c2730495 0x1ce45d6430d84ce 0x17c03480ac8637 0xca61da8b5a815b)) (q (w 0x25ba197c5ab0785 0x31a19ac1df134e 0x2644316433b824e 0x2ce21a0c623067f) (w 0x225c1a5436192ca 0x37c197870486db 0x19bc3a8865c865f 0x2ecc45543758fc2))))) (q (q (q (q (w 0xdfe2338a2086f3 0xcce22883331105 0x18421c1c1df13b9 0x286a1c2c49d0be2) (w 0x10ea1c3c273027a 0x75c44f438d82da 0xed624f88448747 0x142a1dec26b0afd)) (q (w 0xf2c1f443d78ff2 0xf6e13e882a87b3 0x125a1fac0150aa1 0x28040d344078852) (w 0x6140ee89da885f 0x116e13c8bc2888f 0xad627782b509e9 0xa5e0eb82970ded))) (q (q (w 0x7e60e581f90391 0x8fc10e807b0a4d 0x162c2ba82cb0476 0x227c2a881db03b2) (w 0x8761ab83ec83b7 0x1bf20b0c1610b9d 0x25845cd423f8b46 0xc741eb43ed962e)) (q (w 0x117e3d6855087af 0x1ed2224c4490381 0xa7401e801102f6 0x1bf43ac88ab0216) (w 0xb5a008c8450af2 0x1ed201ec2d9141a 0x57c00781a3044a 0x2dc1678077016a)))) (q (q (q (w 0x12d4303400f821a 0x2d61fb897880ef 0x1d642c1800f0595 0x1b44455803b0a76) (w 0x2d8c08b86150dfa 0x3e33f82630cfe 0x19b201dcb631089 0x3ca05bc67704b6)) (q (w 0x3ce5b1855107ea 0x1e620afc0df0ce5 0x5ee5b18a490eda 0x2aba112cb010759) (w 0x61458343ad84ca 0x4b2231ca5b03ba 0x7dc294829b0556 0x42c04f80a100c6))) (q (q (w 0x154429a85491156 0x42a096c2c516c6 0x94c12b82ad01b6 0x227c35785490142) (w 0xb145b185510c2a 0xa6c155852481b7 0x2d0a129c1071642 0x94c455858d01ae)) (q (w 0x2d8c2a8853503ee 0x18c03380d7858a 0xb3c06d82ad04ae 0x2d8c3688583059a) (w 0x68c00840db858a 0x27c06d812d0256 0x2d8c2a885490212 0xa4c1654011858a)))))) (q (q (q (q (q (w 0x2d8c0ac815d0476 0x2745c84109858a 0x2ca40b687248257 0x56634f821c825b) (w 0x57612c809d0d79 0x64c0e581630dd5 0x7de1ab84e48347 0xb5211dc069069d)) (q (w 0x11c153425382da 0x296c0d4806b80d6 0x84102813505aa 0x1adc0354257848a) (w 0x1ae12b8ab10042 0x8145658a1d0391 0xa4e43287fa84af 0xb5c0f688cf0249))) (q (q (w 0x7b63e08b5105aa 0x159c155c6a31675 0x127625d864e855b 0x18e224fcb631399) (w 0x2bc48944b58232 0x187440b8884815f 0x2d8c53488aa8973 0x297c06780e30f82)) (q (w 0xfc41c244f9825e 0x2d8c313862b0c4a 0x13c425987c1070b 0x7d427c81350866) (w 0x2bc04b8205041e 0x64412b44f9848a 0xff44dd84f884af 0x2e6a27cc247041e)))) (q (q (q (w 0x11541fd83231002 0x13e40cb87c708ce 0xc8e12280af041e 0xfec4e882930709) (w 0x7d41c884f30966 0x2b5c21981350316 0x83c102832307da 0x91c057824504ae)) (q (w 0x19444e0864c84af 0x34c325429381a6 0xec45585ef0526 0x2d8c37e429396c6) (w 0x64412381ce8647 0x2d8c30a4385815e 0x25c1c2805f00d6 0xdec1b5406b899a))) (q (q (w 0x2ac035861c86f7 0x44416b89ce80d7 0x5c0494385848a 0x13d421b83d30202) (w 0x23d41ea80bc87db 0x10c50784c707da 0x38c52f82a7025e 0xb5414940bd91ba)) (q (w 0x4d4071c90d02da 0x81410781f508f2 0x13d427984b3012e 0x23ac14943d5848a) (w 0x11f417281b10856 0xe1404b81f507aa 0x13d427984c70966 0x6dc10280bd0722))))) (q (q (q (q (w 0x834057825700d6 0x2442149c245041e 0x142414988f708da 0xe4427984c709ea) (w 0x6f2149c245040a 0x38c27a41bd832e 0x1a3a071c4f30966 0x744034894f11c2)) (q (w 0x1040718135036a 0x25c0fa82a7019e 0xf1427a8419070a 0xe442798501037a) (w 0x1ac0db80bd0526 0x834102824504ae 0x127a05ec20f015e 0xa8452f816d05aa))) (q (q (w 0x25c1c884f5017a 0xe140358245015e 0x2f65a684f2815f 0x1aa071c18b0369) (w 0x95c3338385175e 0xe5c20b406b815e 0x13ec243869a815f 0x15042a287570f3e)) (q (w 0x19fc5bf82cc837b 0x1aa43cf8583090e 0x75c341420d8a8a 0xdec27942578d36) (w 0x1e1411d4293928a 0x199c3d4423b8fd2 0x65c3db82a686f7 0x9cc2198ad6870b)))) (q (q (q (w 0xfb6067854687ab 0x75221bc91709a5 0x10dc126448796c6 0x83c09a827307aa) (w 0x1ea21eac06b040a 0x83c231826f02f6 0x6c40f689e082f7 0x814107817b05aa)) (q (w 0x5ee2318017025e 0x7b623189b506f5 0x9bc52484630f51 0x202a0bdc17b03da) (w 0x1ac092894d11ba 0x1f5c00b82d711b2 0x83c09a83bd04d6 0x22120f6c17b040a))) (q (q (w 0x18721bdc1ed1492 0x114a1bdc37b155e 0x183c1bd44378326 0x7b41ea817b040a) (w 0xeb4530417b82f6 0x816043800a83db 0x4d43cd8835032e 0x514463437b83da)) (q (w 0x7b4125889106f6 0x9bc0bd8afd0ed2 0x92c3b5820483db 0x4d2102c17b1122) (w 0x9ae135826508c6 0x6b42848b570249 0xa8c132803d04da 0x2924102817b13f6)))))))) (q (q (q (q (q (q (q (w 0x9ac30e81ed110a 0x1dcc5db417b840a 0xf144ce88f30222 0x145c2dc41ed8a12) (w 0x7b400684ce840b 0x4d20f6c5050a12 0x2d3c309426b877a 0x1dcc53d81d10a2e)) (q (w 0x11641de813504ca 0x9943b9862903da 0x1a7a137c3bd026a 0x145c56f85510b5a) (w 0x44423a8b4f06f7 0x7740d681cb00be 0x9bc52d826d0ea6 0x7b6316817b03da))) (q (q (w 0x9be30e81110e11 0x9945508075176d 0x1aec40a43ad8c5a 0xeb40f6862d1492) (w 0x2ddc30e826f04d6 0x18821d6c61d03da 0x62438743bd82f6 0x284c0e581490486)) (q (w 0x18ea1eac1dd0266 0x180c1e5863f1102 0x1b4437783a50d62 0x9b41ea8a850d2e) (w 0x5240d6818904a2 0x292450981cb05aa 0x77409981ed0c5a 0x118e57686fc87ab)))) (q (q (q (w 0xf540f68a4900be 0x187413783ad077a 0xeb6088875284df 0xd441dec495169d) (w 0x7b452486fc87ab 0xfac1ab869a898f 0x77447544d389fa 0x9b452486c289f3)) (q (w 0xeb4263872f14b6 0x142a136c4f903da 0x7440e18a931152 0xfec0f6862d0f32) (w 0x8b41038a8714f6 0x93412589a500ea 0x9ba03ac26504da 0x199c5c841c3836e))) (q (q (w 0x25c0f2817b0c42 0x17620bdc11100ea 0x1d40e1817b0722 0x99416b826505aa) (w 0x1d4136826a80eb 0x22120bdc4b900eb 0x70e3e0861d0c1a 0x18740e18b4b1109)) (q (w 0x12ea03ac17b00ea 0x5ee34d864f00d2 0x2a6a0e1c06903d5 0x152a0f5c75504ba) (w 0xf020f6c135027a 0x37c38285410efe 0x9ae1e5860684cb 0xaa035c06b0499))))) (q (q (q (q (w 0x1ac124426d80de 0x9be219849680d7 0xeb61ab848514e1 0x1aa242c6a90e15) (w 0x70225cc14304e6 0x2d8a0e0c0690e36 0x12f425544bb80ea 0x13e628988fc898f)) (q (w 0x7521ecc51107b1 0x146c10e41d58976 0x45e08b815c843b 0x25b20aeca25086d) (w 0xec4041443784fe 0x2460488b6e8107 0xaf2169c51b05a5 0x147c26d42bd8a3a))) (q (q (w 0x60e28b818289b7 0xb3227ec51911cd 0x1aa42c182c516c6 0x4bc21b42c5821a) (w 0x1de2868076886f 0x1ee20fec29903f9 0x143c1f342998a36 0x14065b1872887cf)) (q (w 0x332286c2df0871 0xb24086450f824e 0x194c44e8692821b 0x28cc30e42c98d42) (w 0x8f2289c05f00d2 0x8f61258249012e 0x14563368069065d 0x26f43ef8a7102f5)))) (q (q (q (w 0x10bc38286a90b6a 0x1c143ac83228a33 0x29a43ef81a70a3b 0x98c31d451f80ea) (w 0x5f412887670d26 0x162414e82cb0722 0x5f603a84870976 0xabc284845912a9)) (q (w 0x15e42e9858302fa 0x1c142a086a90eb2 0x29a4006842f01be 0x187428f8075090e) (w 0x193c4fe821c82fb 0xfe214ec2af0aee 0x74412884b11116 0xb3416581f5072a))) (q (q (w 0x3414e829b0b12 0xa6e03a8a690976 0x250c24e82bd07f1 0xa6c3ef879116d2) (w 0x1d5c2c185b50c46 0x1aa43ac85790efe 0x10bc06f87050a82 0x5f403a8a690976)) (q (w 0xadc470864c8537 0x15043bf8b6908c2 0x69c06f87df0e0a 0xa763ef81a789da) (w 0x68a157c4ed1029 0x2eec56641a38f8a 0x1ddc0e58a450362 0x2c0a081950f8a)))))) (q (q (q (q (q (w 0x12b42ea86c5082e 0xfdc1b4839306ce 0x284215bc00d1312 0x10a44ba41a38346) (w 0x1f9a15eca27026a 0x5744f880b51606 0xaf409a8a230312 0x11344f442bd87ee)) (q (w 0x29fc22a42cd8926 0x62438a81df092a 0x1b7c172449d88d6 0x29f402484730e1a) (w 0x124c42882ef05e6 0x10a40f187890282 0x23fc23085848a3f 0x136438344618562))) (q (q (w 0xe1450844d98562 0x149624088828a47 0x1f14293cacd0395 0x12545e784908a53) (w 0xcce19b84690666 0x279c0b18359080d 0xb8423581350852 0x56229ac2e31106)) (q (w 0x9940ad8b7f0b82 0x75435180690e96 0x18743ef84ed00ea 0x40410a8137002e) (w 0x1edc1c28a8d057a 0xc64192812f0012 0x2134240895f072e 0xb8400685350dc2)))) (q (q (q (w 0x232449d8a49110e 0x220c1b384ab0712 0x273c4e6415985c6 0xe6430e8075012e) (w 0xe1417a81cb042a 0x6b44bc80050f8a 0x24ec52484810362 0xb8c44183671192)) (q (w 0xb8444381590122 0x2ebc1cc42bd86ee 0x14d600282f50903 0x66229dca4912f2) (w 0x6dc524853b0a6a 0x1d40db8017042e 0x91401283988a6b 0x24740e68a1b0016))) (q (q (w 0x14d430e81e3027a 0xd9c49d88c9041e 0xb8444381590122 0xaf4235813506ee) (w 0x44a29ac2e31106 0x19aa089c11101fa 0x9ac29dc643013a 0x29241508113139a)) (q (w 0x5c22c889310b2 0x11ac09a81a30c3a 0xaf429a899f1106 0xb8400681590122) (w 0x221c464837705c6 0x12ac1c484b31276 0x15f4335415986ce 0x1632135c6a10c86))))) (q (q (q (q (w 0x1ec406442bd813a 0xe6400f80250052 0x1c0c4ed401f8152 0x2c29ac1910aaa) (w 0x14f60488017003e 0x1b442fc83cb04d5 0x11fc17d426b9492 0x7ec10b447f87d6)) (q (w 0x9ac23f854b8222 0x267c36885b50a7a 0x12cc49d8a4905c6 0x5641b384ab0712) (w 0xb8444380911192 0x98c37d409186ee 0xf2c32186ef0d06 0x1b442da847f0ada))) (q (q (w 0x178a23fca49042e 0xbd40128029000a 0x11fc00b80ab0732 0xb840488075041e) (w 0x221c49d837705c6 0x5641b384ab0966 0x287454640919192 0x524005855f0092)) (q (w 0x175449d8aeb0156 0x177223fc091002e 0x2245c2814113ca 0x175423f899f0012) (w 0x221c1bb82e1002e 0xd9c25583891276 0x1b0a1c4c09102b2 0x24ec524847f8db2)))) (q (q (q (w 0xe261c482171192 0x40a29ec7d116d1 0x39e07580e70082 0x18742aec06902f9) (w 0x1a5400086788abf 0x18d413186768003 0x125c53c8a128ac7 0x13341ae806d0e56)) (q (w 0x15b6524876100ea 0x15be52489190ec5 0xa2c0a789b51519 0x9ac2b6856f026a) (w 0x56425584b31276 0x2400388c90122 0x1d44cf80890732 0xddc1b388870712))) (q (q (w 0x26842498b6c8adb 0x1b450981cb081a 0x5c3b08a490b92 0x48c3a94575825e) (w 0x16043ef85748b03 0x6744c54575802e 0x5c3b08575026a 0x2404483990ada)) (q (w 0xe2403a899f000e 0x221c49d88c906ee 0xe26048815906ce 0x4d44b78b4f0b25) (w 0x5044a5876114d2 0x83c2aa89db01c2 0x19522b6c70d0322 0x15b434a8bcd01c2))))))) (q (q (q (q (q (q (w 0x175452486fd0b5e 0xe2404881591276 0x18da2b6c8c9110e 0x15d6321864109b6) (w 0x1a02102c3a50409 0x15d410286a10e6e 0x26d4220420586c2 0x15bc09a828b11da)) (q (w 0x23843c94441802e 0x70c15380cf00d2 0xe620e1c5d70316 0x15be1798417004e) (w 0x15d60a7816310a1 0x152c13581c30409 0x104c2148135041e 0x15bc386872b0aea))) (q (q (w 0x1874135854b0882 0xe24107856d002e 0x292425981590122 0x2324443893b0956) (w 0x246170836706ee 0x16d42d483cf0621 0x175c3ef838305f6 0x26a40a082b7026a)) (q (w 0x1c341af8393082e 0x24443f84d51492 0x277a0acc20f0a96 0x70e09a85090362) (w 0x5044ba816d01d9 0x104a0e1c1c3040b 0x11cc09a8429172e 0xb9403e826b954e)))) (q (q (q (w 0x340e189a905de 0x564107854b0122 0xb940d189aa8387 0x2444f78bc5026a) (w 0x251c1cc4311841e 0x141c17284a705de 0x97c37d4377801a 0x198c3f786648713)) (q (w 0x8ea1e7c3a50712 0x19a4349809d063a 0x8fc352423b879e 0xf3e31d863d063a) (w 0xe2433188390cc9 0x3843294389874a 0x8ec30e8389079a 0xe4c25584b3079e))) (q (q (w 0xddc16f86e105ce 0x84c10780b10f32 0x176c13582e48713 0x24400683110712) (w 0x70c0ac820f0a96 0x12ac273839882b3 0xe2c25384f28387 0x26a422382850386)) (q (w 0x2c41e881350822 0x42a135c213041e 0x1a43518459037a 0xa9c0f780cf01c6) (w 0x187433387df0316 0x13a42aa8ac709da 0x12cc20c8425081a 0x23b422382b481c7))))) (q (q (q (q (w 0xe4c25584c701c6 0x175c02b826b071e 0x230409a870d05ca 0x83c048815907a2) (w 0x5660198a9c81c7 0x1c341cb85d716f6 0xec4460841111f6 0xcc287418b87a2)) (q (w 0x5c52d85d716f6 0x62c274800b026a 0xec446082130956 0x5620c5c0e307a2) (w 0x1c3422385d701ea 0xec409a818b072a 0x5c04883d11182 0x2894284415981c6))) (q (q (w 0x49c4f283b310fe 0x175c2aa844701ea 0x4d400b8091001a 0x8140ac80e30e1a) (w 0x262a071c0e3002e 0x1c720acc97502da 0x2f042b9875900d2 0x187c20b8137013a)) (q (w 0x18741798619041e 0x38e07185d5002e 0x1a0c1ab811b16f1 0x1d04314418b8f06) (w 0xf0c2d485b50316 0xa940678419063a 0x1a3c48483be8317 0x33c0c58bb5174e)))) (q (q (q (w 0x2aac284418b854a 0x1b442f0818a837b 0x12b4274876907fe 0x1044212866706be) (w 0x340de84b10726 0x1edc0c680b48317 0xa940de84d50316 0x104420b8167026a)) (q (w 0x38c25884ad0726 0xd12071c091001a 0x10440281b106b6 0x291c07589a9030e) (w 0x1ccc317418b9762 0x8165a786210c46 0x72c0e8826b939e 0x219a025c04b0bd2))) (q (q (w 0x2d3c3e8815f16ee 0x1e7c41f86288623 0x273c188810b0a8a 0xd6c1a2845905aa) (w 0x12c029805f038e 0x106400280571352 0x105c2088167026a 0x133438b84488097)) (q (w 0x44407d84ec80a7 0x14e034805280af 0x37c1e580d10ce1 0x1f440af806906ae) (w 0x14e3ba842500a6 0x1754418804b0015 0x92c0c587750966 0xb941ca84ad09d2)))))) (q (q (q (q (q (w 0x4d421280911182 0xe4c20b841102ce 0x3407184b106d2 0x5c029861c8097) (w 0x104409b835f0096 0x38c2588393082e 0x1a457486208097 0xb5410b85150fc6)) (q (w 0x6240d480170c3a 0x1a242a7831902ee 0x12b4274835f0096 0x109404888c105ca) (w 0x105c2088167026a 0x12e07184b10726 0x1d541258017051d 0x37c54b405380ea))) (q (q (w 0x2e4c15c883e81a3 0x21143bf80d10d1e 0x166a0c5c6d10bc2 0x13841ab82ed04aa) (w 0x19dc32e8673063a 0x168c360818b0ce2 0x109c3cc86fd0c22 0x62e20c83ff05ee)) (q (w 0x67c0c589bd05c9 0x10440b3813509ee 0x14c1af8393082e 0xe4c208841702ce) (w 0x12c3f388f7072a 0x104420b8167026a 0x12c425683930966 0x12e0718091001a)))) (q (q (q (w 0x1f7c310806904c9 0x62e089810100a7 0xc64022877708de 0x71e34487b7031e) (w 0x157a12ac1290205 0x3412a42b9802e 0xae402a8075002e 0x2c0488093038e)) (q (w 0x18740a28135029a 0x1d420b8149002e 0x12c1c98369042a 0xdda0a6c00d01c6) (w 0x11d423c8a8d048e 0x3425e8509025e 0x13a41cb824c838f 0x13d215cc413082e))) (q (q (w 0x1042176c38f081a 0x90c17681c38386 0xae625582b9048e 0x23c40a280af0499) (w 0xae426a81c7026a 0x534255804b0122 0x44416d8216815f 0x56430e83cf0476)) (q (w 0x1c120acc799033a 0x26fa0e3c0df0e7a 0x564296805100da 0x10a40b681730192) (w 0x104c25e84b3026a 0xb944de841705ce 0x26f409a423b91a2 0xb941c7823b02e2))))) (q (q (q (q (w 0x344688413082e 0x21400480070122 0x38c057899f0112 0x8ee0a684ab0096) (w 0x56215cc5db1291 0x5c0cc82e7016a 0x59c0b181410822 0xdda0acc12f11e2)) (q (w 0xae40ac8135137a 0x24400684bd0476 0x22400484ab0966 0x38c0a680af133e) (w 0x17c14e41598096 0xae6299857a8477 0x19cc32380d307cd 0xa7a069c6790ce2))) (q (q (w 0x1f7c06980df0572 0x6ac1a2810106a2 0x3403681cb02ee 0x8ea15cc3270cce) (w 0x26840d981cb0202 0xa140ee84cd0572 0x1eba11dc14f001a 0x34c06f88990f22)) (q (w 0xae633387df14d2 0x23ec15c80590201 0x8ee128800d0476 0x1c4a188c1890169) (w 0xbb4188823b08ee 0x53e1c7814f081a 0x3427680690a31 0x3ec3e181288477)))) (q (q (q (w 0x5c30e823b00b2 0x2b8207dc00d170a 0x1a8c034857104ca 0x404534823b8fbe) (w 0x5dc0d4861d05aa 0x2d418883190672 0x109427480fb0d12 0xb940e1814f0826)) (q (w 0x21fc1e888c1026a 0x23c042808902b2 0x2bc4cf80070012 0x7d40a684ab0966) (w 0x24400680e30096 0x188410687048097 0x4044e786a300d2 0x241c287b70126))) (q (q (w 0x26840d982d512f2 0xb7c44184590362 0x1064333812f087a 0x85a057c61d002e) (w 0x22ba05ac111142a 0x16d42dd859d0f3e 0x2d438080e394e2 0x5cc0b6806916ee)) (q (w 0x2bc549813502ee 0x24400680170c3a 0x272427484190096 0x15241dd810a815f) (w 0x114422c883f0bda 0xf2c3e840fb8632 0x3ee1ab80fb06da 0x1994339812b0c79))))))))) (q (q (q (q (q (q (q (q (w 0x3ee33380fb029b 0x199c07d80e30299 0x4d40c481f881f7 0x3ea0acc0b5029f) (w 0x2b3207dc523099a 0x299c04a41c3979e 0x2ddc071420d96f6 0x19cc26c867e81c7)) (q (w 0x48c07182ed8d36 0x3240658111041a 0x272404880fb11be 0x26fc024805f0a46) (w 0x70c0a7816702e6 0x106427384e9015e 0x1142057c9c90096 0x2daa071c3430672))) (q (q (w 0x2b3207dc39b099a 0xe6c5b54173941a 0x1d840b989cf09ea 0xd5c0a641c38cce) (w 0xe6c0ac86db0623 0x148c33384f50e4e 0xe261b488d286ef 0x24c0758101168d)) (q (w 0x149416f80e30712 0x13ac14181590622 0x4bc549819506ee 0x3429181c3029e) (w 0x2724333804b0122 0x140414b81148387 0x5cc13f80b50cce 0x4bc549817704a2)))) (q (q (q (w 0x5ce15685c0822b 0xa0e05a82d507d2 0x170401585670f95 0xfa40e8816302d6) (w 0x4043ef828300ae 0x84c36a82a10126 0xe441c784b1109e 0x45427a839b0716)) (q (w 0x2a4c292817701c6 0x12c048800d025e 0x70c30e80170cce 0x27543bd8a70822b) (w 0x5343ef828380d2 0x2ec404980570202 0x199c048800d000e 0xe2202bc61d002e))) (q (q (w 0xb7c02b800b01f6 0x6b442388830632 0x12c0c6818f0356 0x15e09a80170cce) (w 0x1f7c08882830299 0x24c15a810105b2 0x1edc18c804511ea 0xcdc5668009070a)) (q (w 0x45402b897908ae 0x2bc0e180170c3a 0x2be3338091001a 0x38c08087df0e55) (w 0xa8404985250a96 0x148c4bc8017031a 0x21fc5938369070a 0x3405787e709aa))))) (q (q (q (q (w 0x4d2057c6670122 0x2c42e818d0972 0xe1410785bd12f2 0x1d5c27d87d081f7) (w 0xaac35185610ae2 0x44c08087df00d2 0x66407184590f6e 0x199c006852500a2)) (q (w 0x5c04980750c3a 0x12c0578aeb01f6 0x8ea028c1770122 0x3ac08083190226) (w 0x1440c781ab108e 0x1d430e800d02ee 0x2bac07d80170126 0x146048804b015e))) (q (q (w 0x18ba08ac3dd02bd 0x1a408a810b0a6e 0x116408981010fbe 0x115c22987b7008a) (w 0x75407d805112f2 0x3400b861d0126 0x2bac333804b0122 0x42a028c0af00ea)) (q (w 0x1bfa07dc70515c2 0x62429341158cce 0x25c02f8b59026a 0x2bc08a822301f6) (w 0x3aa08ac0510a46 0x44c08a418f8f6e 0x24400680931592 0x1442918aeb031e)))) (q (q (q (w 0x25e208ac0af00ea 0x4d40c481c38a52 0x454055823b95b6 0x2c9a028c0af00a2) (w 0x2be00b85230476 0x202402f81bb01f5 0x70c0c4813516b2 0x1d456481130fbe)) (q (w 0x199c2918b27031e 0x2bc049838b001a 0x12ac1b48091072a 0x1caa08ac0510966) (w 0xa8408087df09da 0x63e333800d0332 0x44c3ef817305f5 0x1edc59380751592))) (q (q (w 0x2024071818f070a 0x2a4c09a852502ee 0x24c1c584ad0cce 0xda40488395015e) (w 0x12cc08a861d0956 0x1962071c00d00a2 0x44c5d285830d52 0x1d40ea82511592)) (q (w 0x1edc0a98b27049a 0x199c0258005070a 0x2441ca80af0126 0x45430e84ab06d2) (w 0x4bc00680510966 0x44c029417381c6 0x211c03a81010632 0x63402b81ab1762)))))) (q (q (q (q (q (w 0x4bc0b989790016 0x24c08a861d01c6 0x12ac1ca8369015e 0x24400680510966) (w 0x2c25c84d480a3 0xfaa029caeb0b7a 0x25c53587df0d9e 0x1bc09483510056)) (q (w 0x13d418b87a7042e 0x23d45b1802f05e2 0x1c049843705ca 0x187400b804b001a) (w 0x2444bc819900a6 0x220c23581350866 0x12c202bc0510666 0x2e2a057c3690426))) (q (q (w 0x1a42e0802b0ace 0xe542a586c300de 0x21fc524802f05e2 0x2bc005805705ca) (w 0x25e40cc817700a6 0x220c23581350122 0x14430e80170666 0x14e3c881c6805f)) (q (w 0x140402bc0690c42 0x135421b81130612 0x4d4025800d164e 0x1edc30e888308d6) (w 0x2404980510666 0x65c0bb80170122 0x23d448540e3805e 0x44c0808056822b)))) (q (q (q (w 0x10c071807503aa 0x18740068177032e 0x5c00480930f6e 0x62a021c091005e) (w 0x187400680750ffe 0x5c00480930f6e 0x115c02283190122 0x1b0a022c02f0086)) (q (w 0x29241a5859d0b6a 0xdb202bc4cd00d2 0x2d14154862101be 0x1334018835100ae) (w 0x18741c5839300d2 0xb9421a80170f6e 0x220c23581350122 0x115c18c80510666))) (q (q (w 0xbc00280450086 0xe640b487108063 0xc443f88f509ea 0xb9421a80450162) (w 0x5c01780050012 0x11ac09a804b0122 0xbe02883331106 0xfac018c6cd01f5)) (q (w 0x1c5d880f90fbe 0x1b402e812900be 0x5941a88195039a 0x9bc0ac8b6313d2) (w 0x1e74194843709ea 0x2c9c17284d5086a 0x68c0f1804b0122 0x220c2358135005e))))) (q (q (q (q (w 0x1b0a021c0510666 0x24c26683090062 0x341688a1b04e2 0x1d457584bb0122) (w 0x4f40e6805f0346 0x4d401781e30086 0x144199888308d6 0x2f740b18a3e805f)) (q (w 0x218a018ca6504e6 0x5c45a9404382c6 0x21fc1ca80430f46 0x2cba018c12f0062) (w 0x1e7c03482ed03ae 0x2d420c87e90a8a 0x187443f81d509ea 0x25c0558391072a))) (q (q (w 0x12ec472824d03da 0xbc018812f00ea 0xe8c17640458122 0x18740ea821700d2) (w 0x9c41398aa503da 0x4bc03a84bb04a2 0x42c0678ac880a3 0x15e0df85650eb2)) (q (w 0x17608880e70225 0x5f417681d700ad 0x5c006805d00d2 0x15e03a861d03aa) (w 0x15c40783950ff9 0x50c09e80170126 0xc4575804b026e 0x203a02bc091005e)))) (q (q (q (w 0x5b402240b58dda 0x12c443f824509ea 0x15c0488391072a 0x10c028824c808b) (w 0x2440188057008a 0x15412a4031805e 0x2b22028c00b008b 0x34028c0511762)) (q (w 0x244049805580ea 0x12cc13a82b915d6 0x244255887f026a 0x2d40188075005e) (w 0x934128824f03ea 0x17c564829a80af 0x3402481cd01d6 0x1d402240e380ea))) (q (q (w 0x114034829a808b 0x38c30e826d0016 0x9d418a8093026a 0x24400684ef0fea) (w 0xc4575802f0096 0x293c1c9838b049a 0x11612780b500ae 0xd6c071c3170dd1)) (q (w 0x6740d580190287 0x72453e83270016 0x10ec00b8049039a 0xe2c1c98045051e) (w 0x12c048800d00ae 0xc45758075005e 0x5a022c24d016a 0x15e147879714fa))))))) (q (q (q (q (q (q (w 0x17c0d581010539 0x1240e681c901d6 0x5ce07380fc82b3 0x1874094806902fa) (w 0x15c13a809302b2 0x2440068045026a 0x1d4575802f0096 0x11612680b50062)) (q (w 0x4a4034810302f9 0x340ef81af0c3a 0x77c00b809300ea 0x1aa449b810080af) (w 0xb3c034858302fa 0x12ec006861d03aa 0x4a4081829a82b3 0x1740ac81cf00be))) (q (q (w 0x74403a800d0126 0x56602b81a9035e 0x188a075c04701d5 0xe601c80fb090a) (w 0xe407f80bb0201 0x273c5a782ed01d6 0x5c13a81cf00be 0x6bc0d4805702b2)) (q (w 0x94402281d1026a 0x34127824d03ea 0x2bac03a802f0122 0x15201cc0b50062) (w 0x4d45758093016a 0xe405580910062 0x178c0c381ce808b 0x157c14e805f00ab)))) (q (q (q (w 0xe40558135008a 0xe6018802f016a 0x11612383950961 0x37c1678b730b09) (w 0x72c06981d11132 0x51c005818712de 0x12cc128855f00ea 0x12b4125813506be)) (q (w 0xc457584bb0962 0x29a43ef8039008a 0xbc14e805f00ea 0x293c2798b9c816b) (w 0x29a43ef84bb0716 0x1c8a0acc24300ea 0x74444c80df0f22 0x2a244b781cb01a6))) (q (q (w 0x12cc4b58075028e 0x7d40ac84ab026a 0xbc14e805f016a 0xe40188aeb0976) (w 0x2d603a8a690fbe 0x1c9c18a84a71091 0x9d404184010762 0x114025809109aa)) (q (w 0x20e01c8017028e 0x12ac121838b0675 0x25405a8083095a 0x11457580750122) (w 0x25bc13540838072 0x2560e581d1026a 0x19e434a831d065d 0x5661e585a4816b))))) (q (q (q (q (w 0x62e33884d90cf9 0x17c4e780b502b2 0x12ac1af882f012a 0x1d425d802f095a) (w 0xe400b81470062 0x129c5828398812b 0x9d420083b10e4e 0x5c0a3809509aa)) (q (w 0xe4022804b0122 0x4d403a8050812b 0x24c0418031001a 0x1465758091012a) (w 0x5dc30e89cf0381 0x175c0058abd028e 0x20e107813700ea 0x3945d1825d02a5))) (q (q (w 0x14410789210106 0x12c57580310072 0x1a0c1e5894e8063 0x13cc128889f0cfe) (w 0xe6418b84a70832 0xd6c4e78b6311ea 0xe341c583168073 0xd14172803910fe)) (q (w 0x6bc0d882a306b6 0x27740c2838303a2 0x50a028c00d088e 0x50a041c1af0362) (w 0x20c0fc81ad0356 0x20e097800d066a 0x2d3c04acb770dad 0x13a452d89cf016b)))) (q (q (q (w 0x267c1c580830cce 0x14459384d5000e 0xa40028327004e 0x5440aa801d0046) (w 0x12c0178031025e 0xbe416e41438122 0xd4404a4159880a 0x77c2d389cf031f)) (q (w 0x13a452d814316c6 0x267c26a838b0106 0xa41938051164e 0x1c013801d0046) (w 0x2440a88155000a 0x4bc018802f0096 0x1a402a861c8047 0x23c075405180be))) (q (q (w 0x1d5c2da84d28107 0x3ea0a1c5410d52 0x22643c8814300a2 0x29a45b187df01a6) (w 0x77c0c78b8281a7 0x34c028829d002e 0x8c0178b6314d2 0x34e0188b270966)) (q (w 0x50e00b828114b5 0x69c02f8a1312d5 0xbc3ef80d30286 0xc459384d50046) (w 0xc4436b40d38122 0x2520aac4cd0cce 0x2c9c26a8143099a 0x23820c7c0910062)))))) (q (q (q (q (q (w 0x63c28886950fa2 0x1440aa810f06a2 0x13540a184cd005e 0x8c0488031164e) (w 0x24036405196ee 0x77c05a4155800e 0x63e02889cf16c6 0x2541a88b83169d)) (q (w 0x8c01789cf031e 0x299a0c7c05116c6 0x39a0cac093010a 0x3409480fd011e) (w 0x5c0ca805101a6 0x492028c091031e 0x3415381ab0202 0x23e048819500a2))) (q (q (w 0x1b5a069c03d054d 0x1f7c15381a907aa 0x2ea40698b6309da 0x6540288b3d011e) (w 0x136c316408f8122 0x18bc31185a70582 0x85c1a88b4f0c36 0x1a407940d38fbe)) (q (w 0x85c04880d303a2 0x6cc0d783bc81a7 0xb62073c3510206 0x34c30e40f384ee) (w 0x39c07280f30aaa 0x1440578023001a 0x34e0478091032a 0x13340d78103168d)))) (q (q (q (w 0x6140e740e785b2 0x3ce02f80690c3a 0x39c10b81258a8e 0x144011800d01a6) (w 0x23c0678091032a 0x2d8c3c7866681a7 0x144452940d381a6 0x2b6056836c81cf)) (q (w 0x39c0568351021d 0x2d8c3338a49136a 0x39e13b82d4815b 0x1994087c09d1155) (w 0x2b4092418f8c7a 0x23c06780d30222 0x144011802f0122 0x38c01c838c811f))) (q (q (w 0xd6c1a286c705ca 0x8400c80250546 0x7740d781df00da 0xc9c0fc81cf03a2) (w 0x5c5158555030a 0x4bc0118051011e 0xbc0258091001a 0x3dc02d40238062)) (q (w 0x27a40718a630192 0x7140154039800a 0x5ac00283270072 0x146078887a8073) (w 0x32401c80cb01ea 0xe4c09a816902d6 0x21fc1c6838b072a 0x12c048800d0fce))))) (q (q (q (q (w 0x8c017847b002e 0x23ec0f9403986b6 0xe43c683b10e4e 0x294c4ea40398046) (w 0x2824313405b8d36 0x17c37e85a3169e 0xbc3338039039a 0x4141a54039802e)) (q (w 0x2ddc36b8a43063a 0x1bf42d188450efe 0x5fa047c6270a22 0x4d45bb81e304de) (w 0x18bc288808f06a2 0x24401c808f8c4e 0xe600b8023005e 0xd7c31e8a6510fd))) (q (q (w 0x18ec18e881913aa 0x1c7428886fd0b46 0x1bf43ac875103a2 0x2922056c0690a22) (w 0x34e5b18667086e 0x190c08c809d139a 0x12d43ac85b081c7 0x144405686fd0c72)) (q (w 0x199c05a40ad81c6 0x187c056861d011e 0x12c0488135099a 0xe40118031005e) (w 0x58c0b282d48073 0x96c12c82dc811f 0x281c1e381db05d2 0x1a0c14c83570586)))) (q (q (q (w 0x2ed41e5868d0cd6 0x29c437e872f0b46 0x24f2056c6fd0e5e 0x20641e082fd00fe) (w 0xb0c1e583d90b26 0x2b4347869b063a 0x211437e877f0e5e 0x58c3d18667011e)) (q (w 0x4dc148849902ce 0x58c3d1407f826a 0x1a02047c13502ce 0x1a0c39383cb0306) (w 0x59416d8217174e 0x46c088816702c6 0x1fc0478629026a 0xc4017804b0072))) (q (q (w 0x28544e740398046 0x1c9c266407f8222 0x1fe03f816d02d2 0x17ea047c3570129) (w 0x1a6c06f86fd063a 0x1fc04786730d1e 0x133203fc667026a 0x1a41ba408f802e)) (q (w 0x7440f185670c3a 0x4d40698a650aa2 0xe459384d500fe 0x24401780310046) (w 0x19c1a540238096 0x13f42b583df0a42 0x19b408d825b1082 0x18d400b8a311056)))))))) (q (q (q (q (q (w 0x280419080d90afa 0xf0c06f865d0cee 0x1cbc36083c70792 0x18442d2877f0b46) (w 0x183418e88450dfa 0x16844568a06805f 0x15141f183c70792 0x46404e86b31022)) (q (w 0xe60aa81ca8063 0x19dc0188641002e 0x1e5428b878b03d2 0xe2018c07316c6) (w 0x1f643ea403983c6 0x19742be867680ff 0x5c30e807f0c6a 0x18442e986c10072))) (q (q (w 0x240ce8031108a 0x1264017835f133e 0x2e444208b64805f 0xc7c326882b174e) (w 0xf0c06a83c70792 0xc628b80df1726 0x267c004819d0071 0x5c518803106be)) (q (w 0x1cbc360857d0c76 0x211437e86110efe 0x198c33886930a2e 0x12f409a800d005e) (w 0x2a9c0258023164e 0x1e5a017c023001a 0x4bc23a805710d6 0x8c0258091001a)))) (q (q (q (w 0xdec35a403195d6 0xc8c3ac84cd00d2 0x1d430e81d5002e 0x5c4126809706a2) (w 0x1254249879702ce 0xd441bd862c80af 0x10d424b84cd00d2 0x187400b82e5026a)) (q (w 0xc40f6805708e6 0x15e01180910096 0x27cc0be407f805e 0x18740948069032a) (w 0x3402181e30156 0xc403a80230122 0xbc018807f026a 0x24a4403813480ff))) (q (q (w 0xbc018807f097a 0xbe0118091001a 0x5e409a804300ad 0x2c9c1c583950062) (w 0x3401784b30956 0x141a017c0230122 0x15e0118031801a 0x18f203fc2170b99)) (q (w 0x162c03f8699116a 0x1d425d81d50aa2 0x1d64359866c80ff 0x133404b86fd0d5e) (w 0x18740f681d10086 0x4bc03a84bb00fe 0x5c0558ada80ff 0x1544034815a815b))))) (q (q (q (w 0xb1c59a81fe816b 0x18443ac86c1016a 0x7b430e81d50646 0x4bc03a84bb0086) (w 0x35603a849e816b 0x17405a809706f1 0x3402b84b300fe 0x2bac25d802f0096)) (q (w 0x244056819500ea 0x131c1c5896880ff 0x28f203fc02300fe 0x2d6338867306ae) (w 0x38e08880ff14d1 0x6545d881010ab9 0x72c00b861d02a6 0x6cc4d0804b0122))) (q (q (w 0x3409a85090362 0x118a07bc02300fe 0x3403a80e30976 0x41637f80fa81ff) (w 0x17c04180ff0169 0x4d428481b30976 0x34011802f00fe 0x3dc00b8afa8107)) (w 0x268403a80830396 0x15dc09a85090362 0x20e011807f001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5111746632278232422880332944367648),(1,216055242899462),(6,1990877),(7,72542633271599188418961430),(8,32341164017163529934340122),(10,130870942632526845019684878),(11,1425561),(15,534853572476707074505929031815),(17,138554774405300),(23,8966203115991066951860),(24,16980541683),(27,824256600089084042),(28,1085463728873611411),(29,3408064),(30,106114953076896),(31,1121528813870252205),(33,100617193595030),(34,1094498966547259543),(36,96768768655499),(37,133606166773940),(38,1094477526070435974),(40,73449143412090745748889734),(41,76168082312639049577529358),(42,8633913992245639692430),(43,134156727894196),(45,12323560080301177667598),(46,66498004466282012584591393),(48,106115221495975),(50,1992356458997280227334),(53,1121499123901980838),(55,1425551),(56,134156727574675),(58,1581239),(59,563016481593196636),(62,1117024659184517152),(63,73450877635731001083068585),(64,6899906536868590977174),(65,73450877635731001083068566),(67,12550594707),(69,116010826260627),(71,1425441),(72,133605831123124),(74,138547055689760),(81,9335169524304802873450),(86,12282306713),(87,133605830910099),(90,8855491099956561264654),(91,9150449853946866901047),(94,9187577528180095549472),(104,190222692925499),(105,16912818305),(106,100608468320278),(107,1318502717786347765770225310580742),(109,292766415063482400),(112,1094477525533565062),(113,990897481473687585),(115,106115221528657),(116,1121528814205796521),(117,102264984453263),(118,73449143430113391803678854),(119,1139543208688459933),(121,102815948390415),(122,116560246309013),(124,54407565547911714012545164),(125,1288131758478589966),(130,837755301188075534),(132,6491138615640113003696900110884896),(134,508947441970757646),(135,576490991020883993),(137,8117432168233254944801),(138,1121523864255783081),(139,4722659247085215490062),(142,10552375363259330912270),(143,35738087718941),(144,792338148881836467957459779616),(149,576493191587692569),(150,1139543212648169641),(157,8486331036855090684078),(161,136902151086233),(166,72542412185411874091565088),(167,71032878224387470448255144),(170,1204367),(172,7261399775152598243165185885126680),(174,1058470169796796589),(175,131953878499355),(176,33853797224871843798065196),(185,8117405149934361149586),(189,76171182126805100819505184),(197,73450877482608609859551246),(199,72542264476338100380106778),(202,8966135549898941202581),(208,1121529912375287977),(209,1058470169796796585),(222,1139531664554606765),(224,6899883950142386389024),(233,102816283852946),(234,12281446447),(245,69822365989285002300588187),(246,70729023460508926341406892),(247,131954281685166),(248,8634112159971199967296),(251,4464621029224211546137),(252,8486322025807343861928),(253,9150454355355659141272),(254,931005871798913197877985361976),(255,7626800101776549144912080545464376),(256,8486322025807343845510),(257,8597218666330316988586),(258,9298239982625781841952),(262,74055672586945935891988629),(267,12886147105),(270,193521630511136),(271,921139219441970303187357958226),(272,1121496924475957398),(273,1288131758478589974),(274,562995037089275929),(275,6309002671831451385870),(286,55617340012271044837769230),(287,2744448),(297,128106058154153),(298,8117432169882522386572),(299,9298239982621621100591),(304,96718788228419618550841369),(306,414371851607998478),(308,1121515066753458342),(309,1135039060379123760),(310,7305694370793677455495),(324,1116998273120780440),(326,224306345377817),(329,1121529362283692178),(331,4169256925423617785888),(332,7584022560),(343,702645113344196696),(345,3099395317540994605071),(346,75264192533143952200892568),(347,1099011915513651375),(350,576491542320398361),(351,183623811121199),(353,193522637053984),(354,2398346971950310670350),(356,12766281942468253679736),(358,596758131887767320998675079337),(361,508955139558866966),(366,4427619444241717592088),(374,76171292834310937016926222),(383,13208332681419164295238),(386,7416487435122425118868),(388,66498447215172375098359956),(390,824258249557745814),(391,1085464278494945414),(392,72542412185411874091311136),(397,1094503914617938054),(405,70373911822362),(409,1085496717980836020),(410,1085495065290580110),(414,130307833077937),(415,1116928445407166496),(416,1116998264395530272),(430,1745105),(432,1116998272919207993),(434,4206235996809310306322),(438,360328654267564046),(441,1558296054041370639),(447,1139543212648177864),(448,76171514199765411257778348),(449,132503701938349),(450,129207784398987),(451,1121496924341788841),(465,4722875425365424463904),(467,129206173704365),(470,61151627521332319459823603762212700192),(474,576524531696025650),(489,139103053611165),(490,15839133777),(491,70375992811562),(492,193522435817504),(493,106114214764697),(498,58035302214915136739008544),(502,85220741349390),(506,4722659243236857741326),(513,1094493469995614355),(515,1085494517749383337),(516,10552654602935479763064),(526,36573880323514957748928556),(529,133602945179801),(535,8633913981792560611342),(539,136905372475561),(543,9150670557827942711496),(547,106115422871725),(557,1121529913448865973),(558,1135039057962729504),(559,576491542320398374),(560,8965680605514351116320),(561,70372703862798),(562,37480722275694266527842348),(568,1058458625931321514),(575,1135043455740805152),(576,7969939304624515571744),(579,105565397712943),(583,8389328928),(590,132506923163821),(591,105556270645270),(605,1499265),(612,1139547609419391129),(614,1245217),(615,1117027414004564148),(620,1094443433290326030),(621,4612231004564197179424),(623,544999334170386520),(626,36574175471417936736157721),(630,10470228001),(636,11806479192865622130720),(638,9335043359741414219832),(645,3473536),(646,1117024664621465805),(649,129204428840975),(654,105557075951630),(655,8966203115991402406057),(656,213856219643910),(661,224851335921670),(663,3449143),(664,34156139369243294581514272),(666,8486344547104015343750),(668,139104126632042),(669,1135007171857055767),(670,12766281934768450797660),(671,3023135),(676,3547423),(677,1116992775226851361),(678,83021718093838),(681,218258695880776),(682,102816082608267),(683,106114617417881),(685,17531121683048928624328710),(689,9150422813657874776121),(692,11437526296992653131814),(693,213310893555784),(696,1771099123350495248398),(699,139104933011676),(700,3416379),(702,1693419988129865753),(703,106115221545129),(704,869290946961055897),(708,8681324441756734285428465414176794),(710,576491542320398358),(713,8389263392),(715,224306009833544),(716,1765467133854670854),(718,3383631),(720,3481935),(721,3514703),(724,3383643),(727,3514715),(738,3449191),(739,824256599686439062),(740,1277985),(744,3383659),(745,3416427),(747,842272097640358027),(749,132506655146185),(750,534850550051423518200377278598),(751,1053945129088696492),(754,13909421554458960920656),(755,16980344949),(756,7121253956603356496011),(760,3449203),(767,13577871088677286715472),(768,4362567736),(774,2031745),(776,3440768),(778,70370891841550),(813,9298028305192797995054),(819,16913399937),(826,136351925075995),(840,10552672619530864033806),(846,106114684625049),(847,1116994972370542650),(849,131954280636463),(852,3383583),(853,1117019161626460249),(854,8486186887577791701081),(856,1117024659184681049),(857,157234122457110),(858,10552654605132086386710),(862,38688024556625685391785998),(864,3449209),(865,12987642871347265142816),(867,14564294809),(869,4464634531778367258656),(872,3383424),(873,3088512),(874,8966176068551625236614),(875,70374918848544),(876,2891904),(877,70374650413088),(878,100617260703894),(881,119311240405195),(882,170976205783054),(883,3022976),(887,1135043455740772441),(888,828762948495417479),(889,76473524293741835720483018),(890,309519165923712734181814820878),(892,131951865233501),(893,576527280542253112),(894,3506304),(895,2351232),(898,157234122457102),(902,1094477525801844870),(904,8892375605098747134086),(908,1288132309710798862),(912,139104596893867),(915,136904768422041),(919,3514721),(924,102814874558598),(925,194069976924186),(927,12766227891567956033595),(929,1139531664957218976),(930,106115288629401),(931,1040432131049119914),(932,1504334232641126414),(937,106114617548960),(938,1040432131183337622),(939,3416445),(940,3514655),(941,136905573728409),(942,9187573042176412975271),(946,6899915550115495256198),(948,869297544769192109),(949,12550815883),(953,132504104665263),(956,1040432131049119886),(959,3416411),(961,9298280537558256320614),(968,1134992872366907451),(972,16644964481),(974,132505715417264),(975,3481969),(976,1089973926376145066),(981,98967926169768),(984,6899915548466227757198),(985,1094477526070509718),(988,70376328200224),(989,455616342022563348727372857480),(990,1085466478122492076),(992,139104932995265),(996,1139544862318485724),(998,1117027414004408500),(999,139102986346675),(1000,138550948364315),(1001,3481963),(1007,16912711773),(1010,1630371792169033826),(1012,157233317150742),(1013,1121523314097250473),(1014,1116998273120706712),(1018,9187577558973267247304),(1019,86447051359340069157986336),(1026,792729753094414482),(1027,136905573867689),(1028,136905573990569),(1029,12282159242),(1030,70374649995286),(1031,1094498968359362743),(1034,70374918914080),(1035,1966209),(1037,12765664863546524254214),(1039,11806479192865420607517),(1042,1085497268072095913),(1044,1121528813870252208),(1045,106115221397657),(1049,8892375597952793968813),(1055,202317723697256),(1056,193522167259168),(1058,3408000),(1061,76473708761179823500034248),(1064,9298244509318174343337),(1067,9187577560621595115701),(1069,1657386792527601711),(1072,136901614297260),(1076,1121530463808970968),(1077,1139547611231781084),(1081,134702725243019),(1082,940909693458729988909940834361),(1083,1121529911972389045),(1084,190221686227003),(1086,76171477315273469722001586),(1089,129758144512204),(1093,1040432681274704047),(1097,129207784399018),(1101,1139543212648112304),(1103,576496490189815840),(1109,70370891874326),(1112,1139543212648317132),(1116,4722911480553876947000),(1117,224851335962634),(1118,134702725242907),(1119,70374113148957),(1126,1067482319538315442),(1130,116561924382855),(1133,102816082534539),(1135,10268893322),(1136,481935739811217422),(1138,1094477526137757862),(1143,73146875099735434166681735),(1146,16711885004),(1147,139103993299117),(1148,1139541013624946888),(1152,139103993299149),(1153,9335169526511544615112),(1155,1121529912375042229),(1162,842273747646120104),(1169,1121529911972421813),(1171,139104597450925),(1174,1558296054108184591),(1175,1085497818096500936),(1176,1094501715594895495),(1180,1612398074985767010),(1184,1099011913835520147),(1195,2066283061724913541134),(1196,9150422813659686715424),(1197,819746951604134034),(1198,1121523315305357481),(1201,102815948316811),(1203,1058448728716075162),(1205,1425423),(1208,8634098642579275219111),(1209,12953452577),(1210,1044962122311000233),(1211,1058470170870497418),(1214,106115020071065),(1217,139102986313901),(1221,1040428282691272873),(1224,544971292731113504),(1226,1896072624640639014),(1229,1053939631262097546),(1231,8966135548799832473746),(1232,130304208887976),(1234,1040432681274695830),(1238,65289336892081614470955143),(1244,1135009371148263485),(1250,1139547611231772898),(1253,576490991020875790),(1254,70371898556438),(1255,1572897),(1261,102816149790890),(1262,102816149790893),(1268,101716571013289),(1272,1139539913509036205),(1275,74962293205222904917500072),(1278,1116978479696125980),(1279,72544257030989021202415756),(1282,1139543212648366256),(1283,183625623142470),(1285,100617260753031),(1289,869293695874416782),(1292,96768768532615),(1293,828762948562706598),(1300,9187577558973266985127),(1301,130303873360038),(1302,1585337445162647584),(1303,133603012305043),(1304,1053944579802652841),(1307,139104396075228),(1308,1121528814205984944),(1311,119309361143974),(1312,106114684518552),(1313,190222693007386),(1316,16913465473),(1321,138554169589835),(1324,106115221586095),(1325,106115221545133),(1329,7969822195093433688199),(1332,12886179873),(1334,1139545409590984885),(1336,193521630543904),(1338,1049437680969285774),(1339,126456722931745),(1342,8744810635517526139046),(1343,14027415690),(1345,792729752825880710),(1349,96768432914478),(1351,12766200846878434131994),(1354,4206258514807447158807),(1355,190222692925466),(1356,199018786078762),(1357,85772310077578),(1358,65289078511559944478818440),(1359,95666101813270),(1360,101167352135833),(1361,8892389116999019921579),(1366,73450729886136926427553966),(1368,136902151102633),(1369,111612980969628),(1370,113643749955257346237980728),(1373,1841985993033531402),(1376,34155253799430815851380785),(1377,5132063720527541468419681311613080),(1378,1053969871388590215),(1379,106115221389464),(1381,1085468127255675049),(1391,66526359715872),(1394,1878134643665412155),(1397,133605830877331),(1402,797233352721899662),(1410,128108541304966),(1413,1067480117562171565),(1414,792729753027199111),(1415,6863017558368784269427),(1416,13208337187768711438383),(1417,1058470169058599051),(1419,1121530463808970936),(1420,96768768655375),(1421,579425760714622238660811366566),(1423,1121529912375124149),(1424,213858702778378),(1427,9003105606937009897652),(1432,576519582752784426),(1433,1085497264984948905),(1434,157234122580000),(1439,3288653839),(1444,1058458625931436205),(1445,2064513),(1447,1966161),(1452,824254950418858126),(1453,1121528812863299737),(1455,576522881690370096),(1456,842274297670418578),(1457,1572993),(1459,2398310943704054194182),(1460,12766281934764289785882),(1461,131949985988640),(1462,131949986021408),(1464,136351656190009),(1466,1135012664582864928),(1467,2064477),(1476,1747463181846544456),(1479,6899906536868456636566),(1480,70372703862806),(1481,190221686292539),(1485,1121528813870317752),(1487,3948017595378846400537),(1489,10470252679),(1491,128655746220065),(1495,83021718216736),(1497,1523739),(1507,9187573050975391776947),(1509,105563586011200),(1510,23220543517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29f402e80d50c39 0x25c0558045032a 0x4d428481b10106 0x3403a8aeb00fe) (w 0x1382022c0230122 0x184436086fb0d5a 0x19a4095864080bb 0x1b040ff814d00ba)) (q (w 0x85c03fc7990c22 0x12f402584b306c2 0x1140178023164e 0x35608d86808107) (w 0xc7426f83e110f1 0x46c5d3867f0cda 0x21143bf8a7701aa 0x1cc4cf40d58f32))) (q (q (w 0x3441af80f786ca 0x122c0d2833108ca 0x12645388357107e 0x1a2c59f815881ff) (w 0x3fc17c8841069a 0x1dfc41f848b0662 0x18442e285a3108a 0xdc41ab86d10bc2)) (q (w 0x1bf43978a710532 0x54e16182dc824b 0x19720acc4dd0602 0xdc40ac40b7816e) (w 0x1cbc5388299024a 0x96c34c41598dfa 0x5640adc6650cfe 0x107c0084159816e)))) (q (q (q (w 0x19fc34c815f09c2 0x1b040ff86870cca 0x37c00841798c22 0x1084330867b02fb) (w 0x54c30886c1156a 0x7fc0fe81250602 0xa641b886110d82 0x5e437e872f14e2)) (q (w 0x2cc06a815903fa 0x1b0425984f70106 0x12f43cc804b0c22 0xbc0118045164e) (w 0x1c1415986b28107 0x290a059c6610586 0xe7405980df07c2 0x1dfc37d8ab50742))) (q (q (w 0x1bf43978759108a 0x3da06ac6110d82 0xd7c1b782e90792 0x37c0688a071486) (w 0x12641ab80d50d16 0x1bf42d188450efe 0x1b040fe81ff0c52 0x18f2068c7990c22)) (q (w 0x1cfc2be86f91056 0x35633986650d32 0x3de28485ff05a9 0x1b442f0800d06ae) (w 0x20c068825101aa 0x21143bf86110d82 0x12cc25e87990096 0x8c0178045164e))))) (q (q (q (q (w 0x27c42bf8134805f 0x27f436d4045802e 0x1142768311117e 0x116011802f0f32) (w 0x2d3c0a686e701ed 0x20e3cc882b099a 0x116011800d008a 0x5c13e89f10269)) (q (w 0x7ec088807e81a3 0x12cc022825101a2 0x12c011802f164e 0x2ad442080b2808b) (w 0x3460ec80d68167 0x2cc3348681113e 0x55c231806700c6 0x5c1b889f1026a))) (q (q (w 0xa6436b87590e5e 0x1b4c0ff86fd00fe 0xaca03fc79906ae 0x1bec1d0839d0656) (w 0x1a640af84631722 0x1e6403f86730cca 0xe841ce80fe80ff 0x106c3bf872f0bc2)) (q (w 0x211437e86d10532 0xe741d640b38cf6 0xa6439785e10742 0x96c33086fd0da2) (w 0x2ce0ad80b70166 0x19c03180d101b5 0x2cc334868108c6 0x27c409a815702b6)))) (q (q (q (w 0x1fc1b080b7002e 0x12cc3cc844309ee 0x8c02289cf164e 0x22c2022c04b005e) (w 0x25c5ac407f8666 0x2d644b540b380be 0x118c5c8805f012e 0x158c34f88b881a3)) (q (w 0x1e6406886730cda 0x1aac14c40d180ea 0x98c27240d58d0e 0x85c06880d481af) (w 0x14fc42d40d180ea 0xb0c56040d5966a 0x160c2da848904c2 0xd5c2a286a90f3e))) (q (q (w 0x1ad4059870481ef 0xe7c06a861d01ee 0x190417282f70f72 0x34433b86810d32) (w 0x11bc09a80ad042e 0x1fc3cc888308b2 0x34022890100ea 0xbc03f804b0122)) (q (w 0x8c01789c50046 0x1160068576805f 0x1a44ab40b38046 0x3de32f863701a3) (w 0x3940238af51009 0xb454e40478552 0x83402381910016 0xe5401780af0122)))))) (q (q (q (q (q (w 0x11e00b8057094e 0x2a3c02f811b0215 0x4fc01680cf0056 0x1d6402380e1054a) (w 0x2d8c01d86fd0efe 0x68c1c9839506be 0x15c253802f002e 0x11c1ed81d2808f)) (q (w 0x15c253802f015e 0x3fe1ab836c808f 0x46e01780af03a5 0x1a0431b81f70cfd) (w 0xa5c0c741258cf6 0x54e1b08b63024a 0x1743bf8a970d25 0x18740d1803b031e))) (q (q (w 0x1761b08b6302a6 0x54e09784730611 0x14240a9854b00b9 0xa8c0bb82a5019e) (w 0x1ab42f28ab480bb 0x18b40acc6cb0d56 0x1ac4365415b8f32 0x56e5a7815b0d32)) (q (w 0x7840b1816b04d9 0x5e622c815a82bf 0x145c1b6831d0145 0x120c08587590dfa) (w 0x5e424b83510147 0x5c40b7802b00be 0x57c16a825102ca 0x2c02e81fb0222)))) (q (q (q (w 0x1424152876b019e 0x3402381950236 0x2bc011804b0122 0xe541af80b3005e) (w 0x15c25384b30726 0x11c2e387b2808f 0xbc1ca8057094e 0x11cc1818358808f)) (q (w 0x3b202bc493092e 0xbc00b80bb003e 0xe1423e405d8962 0x2ee00282f505be) (w 0x12c088805d02b5 0x94425584b30166 0x5c16c828880bb 0x1c3401287b100ba))) (q (q (w 0x2cc02580570176 0x1164017880f0962 0x4440ad405d8046 0x7ec22c82510096) (w 0x28a076c0b30512 0xd441538069019e 0x3b403f84970336 0xa2430e81fb0222)) (q (w 0x203c25980a91432 0x12ac01180b3005e 0x2bc005805d0732 0x5c05840ed805e) (w 0xe6407680050aaa 0x5940b8850900ba 0x2bc011800d02d2 0xbc023880f025e))))) (q (q (q (q (w 0x12c4386802e80bb 0x5c054853501db 0xbc023880f0096 0x54c286847c8237) (w 0x4bc0cd82a71536 0x1994068863c82a7 0xa8408981250a62 0x11640a9807f1126)) (q (w 0xd8430e84190a12 0x3416a81cd02ea 0x2cc25881f50046 0x2440ca805d0096) (w 0x6c0108027000a 0x11c407811b0162 0x7ba002c02f015e 0x7ba03fc02300fe))) (q (q (w 0x1fc19e83171096 0x142402580b30122 0x273203fc00d0046 0x7ec0f481110f32) (w 0xe5c04b80b300fe 0x203c08d80b10036 0x140b6802f015e 0x49200dc0470c3a)) (q (w 0x54e266807f913e 0x284c0f18b6306c2 0x8400281d10036 0x2bc08d80b1004e) (w 0x2cc0178047101e 0x7440a940058096 0x2ec3868025161a 0xd845b18509025e)))) (q (q (q (w 0xb9421a80568037 0x6a010c47303c6 0x34284802114b2 0xbc40784b10046) (w 0xe6402e804b0166 0x6e0488047000a 0x18e4319813908bd 0x19a41d286fa804f)) (q (w 0x2d8c1b08027057a 0x11b446a86d4804f 0x142401780911126 0xa9a058c00d0046) (w 0x1a44cd811b87da 0x7a408887990176 0x2c401381fb05aa 0x3400d861d0a12))) (q (q (w 0x12c40fa812f0046 0xbc40784ab0966 0xe6402e804b0166 0x1a6200dc047000a) (w 0x1224332867f1322 0x74436885e1169e 0x9453181cd0222 0x8405d870d0052)) (q (w 0x4bc006850908b2 0x29645b1804b101e 0x141cc801b002e 0x2cc02384b100ba) (w 0x160488023005e 0x6e0728ba30a69 0x1a62010c38b01d9 0x30c12886fb0532))))))) (q (q (q (q (q (q (w 0xb43638473024e 0xe6c5b18a690042 0x142405984b30722 0x12ac106800d0046) (w 0x6c15381910122 0x2bc002838b101e 0x15fa014c02f0096 0x46a023c12f0e8a)) (q (w 0x273c02f8b63038a 0xa8405f810080bb 0x10e402e89db02ea 0xac36384730686) (w 0x236c010802d027e 0x12c1d780470052 0x12c41c783910166 0x8c28480050716))) (q (q (w 0x1e72010c02f001a 0xedc16f847d03c6 0xbc04881a30042 0x1424002812f0166) (w 0x56a010c00d0046 0x142422c811306c2 0x5941364029802e 0x1b54150802905aa)) (q (w 0x4bc3ce847d1126 0x12ac259838f0722 0x1424025802f101e 0xe2c258800d0046) (w 0xedc18982df032a 0x2cc0488021002e 0x9b436a4029800a 0x58c097847d1126)))) (q (q (q (w 0x1740f4802680bb 0xedc16f83130052 0x142401080170c3a 0x12ac40781f50966) (w 0xe2c1c8838f0962 0x12c048800d000a 0x16059802f0046 0x4d2010c1bd0269)) (q (w 0x12cc01340299306 0xa2c30e82d50a0e 0xa401081f5041e 0x6c40fc4021802e) (w 0x6f40c2820f0a12 0x2cc0028021026a 0x340258023005e 0x860498254800b))) (q (q (w 0x26b2011ca4916d5 0xe6c00f839901e2 0xb8c01080a90046 0x258c18d89cf064a) (w 0x6c0d783a7050e 0x4d424e89dd088e 0x129428382130952 0x83c00283f9001a)) (q (w 0x29241b0807e8037 0x39c034836c803f 0x24c0818111003e 0x2acc16f82e3087e) (w 0xc640278a7f064a 0x7440d881af074e 0x63a011c2a7019e 0x292400f80f703ae))))) (q (q (q (q (w 0xb542a589f706c2 0x5c30e828b0046 0x7d409a83f90036 0x1294283820f0426) (w 0xa9c067800d000a 0x5c2a5847e8037 0x3ca00fca49041e 0x1f7c08580e10296)) (q (w 0x2d3c37e86d70eb2 0x111c1c189cf1492 0x141c09a801b003e 0x33c0068005094a) (w 0x1cec1f5401b854e 0x25200fc31d16ee 0x2d3c011cb63139e 0x141c09a84470706))) (q (q (w 0x9e0068005094a 0x11c419c80211565 0xa1427988f50752 0x11540208a7e8043) (w 0x79c23581b5092a 0xe441c7802a8053 0xb7c3fa806f006a 0xa9c02783250016)) (q (w 0xc1c240402b802e 0xb6427787f50222 0xac5a483a711ea 0x54401080290cce) (w 0x84c254813507ee 0x6c1538507041e 0x1294013861d002e 0xfaa010c00d000a)))) (q (q (q (w 0x1aa452985b50796 0x2d3c333810b06da 0x20ca014c069099a 0x10941d4828503ce) (w 0xfe40148869162e 0x9c00b861d0042 0x4d415380cf0036 0x142528507041e)) (q (w 0xaf4321401b801a 0x152c1b085930cd6 0x2924145835105aa 0x16a010ca39092a) (w 0x1fdc0348a710796 0x1bf42da85a10eb2 0x133433386d10a16 0xfe400b861d0042))) (q (q (w 0x6340c281ad0f56 0x83c0fa81350036 0x3400284a50a0e 0x865b18b6c8037) (w 0x4d400d818d0545 0x1a43518570804f 0x33c30e82a302ee 0xa8a014c01b054a)) (q (w 0x6c014802b830a 0x20cc15a4029826a 0xa8c1ae80170f56 0xa4212803f0706) (w 0x9c1fc81350036 0xe2c2574029800a 0x10ac4ff402f89d6 0x3425784ef06ce)))))) (q (q (q (q (q (w 0x6b43b5832707f2 0x1da401782a30356 0x1054043895a806b 0x167415f40418732) (w 0x1f7c1a883eb0b6a 0xbcc1728739068a 0x13a402082e705de 0xbc01a84a3097e)) (q (w 0x6ac3d58a390cce 0x1dac1518327035a 0x111c3b4861d002e 0x6c0de82a50052) (w 0x9c1fc800d026a 0xf41514029800a 0x11fa017c111139e 0xa4524802b002e))) (q (q (w 0x4d400d81bd005e 0xb0426d4029801a 0x5ec01f82c913fa 0xfac53883e906a2) (w 0x1aa43bf85b516d2 0x1f7c034810b0a82 0x7ac00b861d03aa 0x12ec498873914d2)) (q (w 0xa94067802900ea 0x3409a801b037a 0x6e002802707f2 0x9e09a81dd1481) (w 0x17a400580b90805 0x412014c1350ea6 0x296c014802b80be 0x292400d840f0296)))) (q (q (q (w 0x1409a83f90286 0x292401581cc8053 0xe2c1d5887c8057 0x6c014802a805f) (w 0xbc09a814303ba 0x9e09a80270286 0x18643138b9f0c41 0x1604014cb770c3e)) (q (w 0x4d403a801b004e 0xae1fb814e804f 0x1409a81dd004e 0x1d4014402780ea) (w 0x1d6408e865c8053 0x1d4017c6fd08c6 0x4e44ca8542806b 0x1444346866b0d22))) (q (q (w 0x11ac0f384930832 0x1d403480350cce 0x5c30e802907ee 0x1409a83ef004e) (w 0x1d4c04740278036 0x4d401380358222 0xd601a8134804f 0x199c1cd80c1055d)) (q (w 0x102c20783350732 0x5543a98a1314b6 0x4d40ee802b07f2 0x85404480050952) (w 0x1f7c01380750036 0x199c516814c807b 0xa7c0bb845508d6 0x1aa418c85790b6a))))) (q (q (q (q (w 0x1f7c07d82650a82 0x18d201fc06901be 0xfe01f865d01a2 0xa401f8251158d) (w 0x4d401e80170c3a 0x1d400d802703ea 0x1154014403d806a 0x6ac0d98059064a)) (q (w 0xf407e81010246 0x240468085006a 0x4d40068027042a 0xe62013c0750036) (w 0xa2c06082ef0172 0x130c1fc82d505ca 0x11bc23c81b10946 0x1d0c28485070aee))) (q (q (w 0x4d40068075004e 0x38c30a4027800a 0x17c04b80a5100a 0x1b1c0e5840f0732) (w 0x26840d98a2b0946 0x2d8c284850708f2 0x4d41fc8017004e 0x344c1800d000a)) (q (w 0x37c00f4029826a 0x273c5b1866d0cfa 0x1f4400f8694806b 0x7440ef826a807b) (w 0x7e5d9801e807f 0xd400f8ae50ce1 0x2d8c1e583eb0b6e 0xf5400fcb63007a)))) (q (q (q (w 0x14f201ec03f006b 0x15043bf875709fe 0x188c07d842f0f22 0x1882020cb630fbe) (w 0x13e5b1804b88c6 0x13a02cc4d90c41 0xf44d081cb00be 0x5c014803f139e)) (q (w 0xa609a801b004e 0x6c44e785090409 0xa4015849d03a2 0x1409a800d002e) (w 0x4d2014c0270036 0x201407c403d807e 0x72c02f81550082 0xd422c89a10366))) (q (q (w 0x133409a803d0056 0x1334025402b8252 0xac30e8069006b 0xa45b1801b000a) (w 0x294c07f402b804e 0x17443f2403d8fa2 0x19c41e58a710b6a 0xbe034802e8083)) (q (w 0x12e00688f707f1 0x19fa017c02f0c39 0x13f410e84b3124e 0x184436083a509c6) (w 0x13e5b186d10b6a 0x13c33b812b0cd1 0x160c084404f96c6 0x18443688b310a5e)))))))) (q (q (q (q (q (q (q (w 0xc744c880df0022 0x18dc31986350c82 0x12c1fb804f0c76 0x2d8c10b836107de) (w 0xac00281350aee 0x3400d80270052 0xfe44458a9e8023 0x14245b1846f0362)) (q (w 0x12941258097042e 0x342bb87ed0a0e 0x744230862e8053 0x187424e82048057) (w 0xae0e8802b090e 0x26c0858b670029 0x562a487e900d2 0x2d8c231802b0a25))) (q (q (w 0xa410b802b8c42 0x1de430e404b87f2 0x13640e8805f00d2 0x2c64470404f88c2) (w 0x187406f8149007e 0xf2c02784870cfa 0x1a6a027c3f70c42 0x73451c805f007a)) (q (w 0x18745858149007e 0x126402780010d42 0xf61fb83ff046a 0x102027c03f1115) (w 0xbb40eb83570dea 0x52020c0690316 0xf6426d85c10576 0x135c31a869f0796)))) (q (q (q (w 0xac41e584da802b 0x18740ea8001002a 0xf426b87ed009e 0x85c11a8b630932) (w 0xa402583f707fe 0x188c029842e802b 0x38c1cc80bf0202 0x2c0bb81ab05e6)) (q (w 0x140c01f80490392 0x12a4108805f01d6 0x1d544d28055094a 0x341fb8b0b0292) (w 0xaa014c0ab002e 0x5401483f9139e 0x4d400d80270022 0xa41fc88f7000a))) (q (q (w 0x6c0138011002a 0x46002800d026a 0x125424b844d0405 0x6e1d481a0802b) (w 0x21ac00d880711f1 0x9e008800d097a 0x18a45b886d31569 0x2d8c311862d0c4a)) (q (w 0x9c28384b307ee 0x8e0118005001a 0xe1c124816d178d 0xa609e812f10c2) (w 0x18b431280d70c31 0xae4e7800507ee 0xac34c86b115bd 0xa43118b4f139e))))) (q (q (q (q (w 0x445a78023015a 0x11345994023800a 0x78c09e8acb1436 0x1bcc2c986908053) (w 0x1b6c3ac839b0732 0x273c5b1800d0dfa 0x286401281930057 0x734227806d00be)) (q (w 0x90201ec1c90092 0x12a41cc80970dca 0xe54015403f83ea 0x187c01f8967095e) (w 0xd64402805f0616 0x112c23480390396 0x124c38884d5089a 0x4dc0b3813f140a))) (q (q (w 0x541ae89cf007a 0x4401181e30052 0xe02015c00507ee 0x142198027059a) (w 0xe600881e3025e 0x5401c83510055 0x4401181e30052 0x1bba00ac00507ee)) (q (w 0x2d8c011c6db0b26 0x2814014c017042e 0xe62c9853a8057 0xac21a89030051) (w 0x5400283f70022 0x12943e480228053 0x85c1fb8b630276 0x1af2015c169002e)))) (q (q (q (w 0x85c5b18b750072 0x1a40158361146e 0x44006802903a2 0x5430e8017000a) (w 0x33c11384548053 0xd424882a50dc6 0x1a425288f508d2 0x7440b484f109ea)) (q (w 0x4400d8433000a 0x128c2a683988057 0x23d417288090606 0x125c249846900d2) (w 0x18740028b630056 0x10cc00a8017042e 0x6e01480110036 0x10cc07484690229))) (q (q (w 0x18bc15885628053 0x1a404b86bd058a 0x7440b48043155a 0x2ebc126402b802e) (w 0xac24b816702e2 0x5c10b83f716c6 0x5430e81d5025a 0x4400d83510052)) (q (w 0x5b42484029800a 0x85c24f402b892a 0x171449c8398806b 0x123c308839b0d56) (w 0xd9c01a80970a76 0x1064219843505ca 0x18741fb8b6307de 0x4b400a8017042e)))))) (q (q (q (q (q (w 0xac0148469000a 0xa6008801b06a2 0xe610b8b6308fd 0x5a401c88f509e9) (w 0xac2348029092e 0x4400d8351025a 0x95a00dc015002e 0x45c32140298b26)) (q (w 0x2dd401485930cd6 0x1992014c21716c6 0x2d8c1ab863d1396 0xa603482170052) (w 0x1a64358809d001d 0x4941d1863d0cca 0x2d8c014802706c2 0x85c30e800507ee))) (q (q (w 0x3e00d8015002e 0x1a64358826309f9 0x116406a40298c7a 0x129410785030ac6) (w 0x75c1d18251047a 0x2d8c00680690052 0x5c00281d5042e 0x5430e800f0036)) (q (w 0x28a451f4029804e 0xe443ae402b9012 0xac25282210492 0x44097800510c2) (w 0x5c04b80348057 0x4436e80150c3a 0xd5c0114035801e 0xd4107806905da)))) (q (q (q (w 0x6c00780290056 0x5400b861d042e 0x3e5b1800507ee 0x141c24c80410001) (w 0x214200ac3ff0003 0x75420a801500ae 0x12940f6861d02e2 0x10c12787b3049a)) (q (w 0x8d409783ef001a 0x1400783f9028a 0x5600880ad042e 0x1874252800103a9) (w 0x5c4024824911ca 0x202c20a842902da 0x51410b8015072e 0xfbc0068235015a))) (q (q (w 0x3c1fc83ff0022 0x2d8c0174001800a 0x85c0db8001002b 0x27418e810c8037) (w 0x197a014c67f0c6e 0xae10b8b6307ca 0x10b43f5838f09e9 0x163414a869e806b)) (q (w 0x27436d86011156 0x18ea01ccb6304b2 0xe201ec63502fa 0x19ca01cc03d06ae) (w 0x2d8c01e80390256 0x85c0ab802b0c3e 0x6c30e8a31006a 0x1400783f90022))))) (q (q (q (q (w 0xcfc30f401b8002 0xae02f81cd03a2 0x2d8c015851d0169 0x50401a89cf0c46) (w 0x4400d80171462 0x4002800f07f2 0xae09387ba8037 0xe65a78b630db5)) (q (w 0x32407884a90549 0xe41cd8a630732 0x554179802d0056 0x1240e688df00da) (w 0xfe44e781410036 0xae0028011001e 0x32c0648051024d 0x10545628397071e))) (q (q (w 0x6c015816d02d6 0x3c1fc80110282 0x227c5e5402b800a 0x3841b08b6300fa) (w 0x40e8816d158a 0xfe44e781410036 0xac0028011001e 0x128c2838022805b)) (q (w 0x1b41798a190732 0x2d3c0168049039a 0x273c0a08b63001a 0x14008800f07f2) (w 0x1d6438c402b8056 0xe6c01c402d8dfa 0x1b2015c9cf0056 0x5c43d88049158a)))) (q (q (q (w 0x50400d802b02d2 0x1400783f90022 0x1ec40b48a828057 0x10b4562801b006a) (w 0xfe400881410056 0x19f2015c005001e 0xfd2014c65f0052 0x85c0148b6303ae)) (q (w 0x8e40fa85de8073 0x174c2978a990372 0x45c12c85410a86 0x18f433287f7013a) (w 0xfbc01480390d1e 0x3c5b18011025e 0x187410b801b000a 0x1a4000802b002e))) (q (q (w 0x25aa00dc02b0c3a 0x141fc801b0a3e 0x177a014c011001e 0xe6283802b894a) (w 0x2e6c3618b630db1 0x5a40b18415071e 0x85c2148b6310a2 0xb42528506807b)) (q (w 0x5c01e821716c6 0xfe400d851f001a 0xa4008800f000a 0xa410b80148053) (w 0x4400d851f002e 0x3c00283f90002 0x145c33a80a28003 0x25cc30e8069005e))))))) (q (q (q (q (q (q (w 0x5c1a8803900ea 0x2144412851f080e 0x7a4097800d07f2 0x40028011086e) (w 0x4b444d837e801f 0x133423f401583d2 0x34c00084370037 0x400880150022)) (q (w 0x440f4869d001e 0x25c458d400f8002 0x5a00ac12f07f2 0xa60008011008e) (w 0xb6008857f0001 0xb44f4844d0a11 0xb60028011001a 0xa427680690209))) (q (q (w 0x19d201ec00f0f32 0x1bfc128810b02b2 0x5345a780690106 0x142408884b308b2) (w 0x3401e81fb0a0e 0x9c00787990052 0x1d430e800507ee 0x2332013c02d0002)) (q (w 0x9c2838509094a 0xd32013c005001a 0x151437c85a106ae 0x384173810b00fa) (w 0x33c02f8ac5082a 0xa9416a81cd1586 0x13340f089711316 0x141c01c84a5097a)))) (q (q (q (w 0x1d4008812f001a 0xfe4014800f0002 0x52016c005004e 0x444017401583c2) (w 0x1d42bb81fb0f32 0xbe3cc802e8073 0x9c01680150071 0x40088005001a)) (q (w 0x1052013c029001e 0x257413f838f00c2 0x3c03a802f085a 0x4400a83f90052) (w 0xa42668001000a 0x13c401a802a802b 0xfe4097842d04fe 0x140088001002a))) (q (q (w 0x152c5a78022802b 0x1d4014800f002a 0x9c00880d30002 0x8e01484cc802b) (w 0x3c01183cb16d9 0x8e008802701a6 0xae13f825309e9 0x1872016c25f03ed)) (q (w 0xac1cd82d31562 0x27408c802d0d42 0x19ac34d86430d1a 0x1d4014800f0046) (w 0xfdc00880270002 0x196a000c005002a 0x12ac16a83ef1622 0x19ac1c584190f06))))) (q (q (q (q (w 0x40228b1f08b6 0x1a82002c51b0a22 0x172c002400f8a0e 0x274359854904f2) (w 0x19ac3218679099a 0x4006800f008a 0x1a82002c5170a22 0x12008c4c1098a)) (q (w 0x2c7c1c583b11246 0x144428b8011001e 0x18ba002c001001a 0x18ba007c00d0a0e) (w 0x3e000800f098a 0x44426084f708fd 0x1172008c23105ae 0x4400b897d0ee6))) (q (q (w 0x44400784f7000a 0x46000823105ae 0x123a00ac4f70035 0x9e41cd82d70222) (w 0x140008015163e 0x1c40e94015801e 0xefa011c2090037 0x3ec083832b152a)) (q (w 0x1bf42d787590446 0x126424786d705fa 0x25f401184f70fbe 0x5400780050002) (w 0x544be85c90022 0xe4406640058002 0xe54065400f8186 0x8cc11584af0716)))) (q (q (q (w 0x1882007c001001e 0x4630d8623023e 0xda40e94015800a 0x40118014804f) (w 0xebc019402383a2 0x74c46f8007018e 0x8cc116813110e6 0x3c01180110053)) (q (w 0x1409381d10002 0x12bc01380148023 0x74400882310452 0x8c400d40118002) (w 0x82401340158412 0xa4257401b8002 0x82400a800f0036 0x2d8c40a40158002))) (q (q (w 0x8618780208037 0x6c1cd80c71432 0x29a400081310466 0x3c3ef8011002e) (w 0x8200dc005024e 0x8600280010262 0x6600e80190399 0xc3c15b8b4f003d)) (q (w 0x3c00d80190402 0x5c53480010262 0x1409380150022 0x31400c8020801f) (w 0x8bc257838b072a 0x1f7c00782310452 0x4400b8a690002 0xc2007c005024e)))))) (q (q (q (q (q (w 0x3e000800f098a 0x4600083691281 0x207c20483a50c6d 0x160c3ac86ef13fa) (w 0x2d8c36886fd102a 0x3c0028a6906c2 0x131428340158fbe 0x400680150033)) (q (w 0x88c49680fa802b 0x74c2c186a90b52 0xe2c27982510596 0x29a45b184af06be) (w 0x42608011000a 0x6e00a80450fbe 0x2d8c00d82290179 0x4260800514d2))) (q (q (w 0x6e00a80450fbe 0x6c4dc820903a5 0x542608011008a 0xe6c42b40118002) (w 0x274112880d06be 0x197c31b86490d06 0x11400884c116c6 0x14000800f002a)) (q (w 0x19ac572865c801f 0x118a00ac5690023 0x2dd41e5801b86e6 0x765b186830cda) (w 0x543508ae50ced 0x18443bf852f003a 0x190a00acb630076 0x123c33587d1021e)))) (q (q (q (w 0x543ad84f30736 0x3400c800516c6 0x8a4104822d03ea 0x1dfc00e40158002) (w 0x118433b401d8076 0x2cfc02c401f9322 0x123c1cd84f3003e 0x7400a822d0452)) (q (w 0x3400080190412 0x2cfc06d4021800a 0x5401086790d22 0x400c8209003a) (w 0x2d8c37e8759001a 0x7401d8011000a 0x3400080190412 0x82c0b98111000a))) (q (q (w 0x3c00082090456 0xd1c1e0400f801a 0x1bf43ac810b0dae 0x33c01d877f16ee) (w 0x145b1800f054a 0x4600680010032 0x34000801916ed 0xd7c5c98620802b)) (q (w 0x10740b0401d895e 0x7c1ce84e1034a 0x19dc1618a7109f6 0x19b432e8679016e) (w 0x12cc260801b16c6 0x1b442fc85b50436 0x2d8c40a86d705fa 0x1dfc3ab8015003a))))) (q (q (q (q (w 0x3400c800f0076 0x273c0088001000a 0x70430e4005800a 0x2040268177028e) (w 0x108c10b81330262 0xe54127813700ea 0x3e0008005040e 0x1d4007812902e5)) (q (w 0x92c11783690846 0x40028207072a 0x1cbc2c4400f801a 0x1b0c311879101be) (w 0x3c0e987df12b2 0x241c12582310a0e 0x341c5839506d2 0x108c10b82070976))) (q (q (w 0x3e00280750002 0x5cc2e085490445 0x25c10b81290d86 0x1314517824b16c2) (w 0x12bc43b82310466 0x12ec1038423001e 0x34000800500ea 0x11444d084568003)) (q (w 0x17c0348a8a800b 0x3e1eb8626801b 0x4633883f10cdd 0x188a00ac1f9002d) (w 0x74444f401980ea 0x1e00388ee8037 0xd542cb401d814e 0xa3440a86db078e)))) (q (q (q (w 0x7e37e872f0586 0x281a010c48d0405 0x21d427c4023847e 0xf242b540278562) (w 0x1f045a54029878e 0xae3068b63102e 0xbac2a982ff0045 0x2cc40c0855b0ab2)) (q (w 0xac30885c5063a 0x6000862a805b 0x1852017c02b16bd 0x126410c40318056) (w 0xd624c84d08067 0xdaa01cc49907f9 0xac1f5403b8932 0xfe24c83fa807b))) (q (q (w 0x2052020c4990f99 0xac36840438056 0x11e0158610808b 0x142a025c02b0df9) (w 0xac455404d8056 0x14601586da809f 0x1b5a029c499099d 0x12643d040558056)) (q (w 0x166015812080af 0x227a02dc02b0585 0x1264149405d8056 0x1a601583b480c3) (w 0x118a007c02b001d 0xac00d406f8056 0x7e015801e8037 0x72003c499000d))))))))) (q (q (q (q (q (q (w 0xac011401d8932 0x9e01580268047 0x1424283847314d9 0x6e00d86228057) (w 0x25d201ecb770079 0x1c6214898b1546 0x1f603180dd0215 0x22ea03fc0991575)) (q (w 0x11d424a408181b2 0x2d6c264813503be 0x1f459080288107 0x144021875906aa) (w 0xbe401140878096 0x1662011c3df0052 0xd2c1a7800306aa 0x12c01885a30142))) (q (q (w 0x1482001c0dd01b2 0x68a044c02900c6 0xda038c071007e 0x5240c28191122a) (w 0xf4c01540378e8e 0xc4040804e8057 0x1d6403e801f00fe 0xe44134401f8096)) (q (w 0xcb402a407f961e 0x12c2d183530696 0x42c033881a8103 0x2694035807e811b) (w 0x5c13a80010292 0x1ac00f861880d7 0xe64045806080d7 0x1bc439383b1160a)))) (q (q (q (w 0x186400b80ab04ea 0x18600f800100d6 0xec170837d0bb9 0xca01dc6f10116) (w 0x3d4115800b0bae 0xbd41708305010a 0x2a84378803b0732 0x2b405580170002)) (q (w 0x3458987488067 0x2c0c3801b092e 0x12c2d18075026a 0xee133825105ce) (w 0x6c24b800d0e91 0xb9c02585a300ea 0x125c5a7803c80d7 0x1403581a90e42))) (q (q (w 0xec0048135064a 0xb7c1708303006a 0xfc00b8b0505ea 0x99c12880450b6a) (w 0x51c01287b08013 0x99c00b8009000e 0x1640f884a08013 0x4d40fa815d030a)) (q (w 0x5c03a8a0b000e 0x401f80ad0156 0x11c2f880450b06 0x963b28b8e800f) (w 0x19dc24d84b70059 0x37c33780110ce2 0x17c4025875900fa 0x42c03c8011808e))))) (q (q (q (q (w 0x12c3ac80310102 0x445bb83be805b 0x1414005807300b6 0x344d0818700a6) (w 0x1142da81b7005a 0x67c1af804b0b5e 0x5c00081350036 0x2c4c4bb400b80ea)) (q (w 0x6c00580050312 0xd7c0038025026a 0x94413380090732 0x1d4000803f0066) (w 0x2b4055801700c2 0x12400e806c800b 0x1740e88037039a 0x9440a480190002))) (q (q (w 0x5c05580ad134a 0x141c5bb4005800a 0x2dda003c041078a 0xf14003830d0f9e) (w 0x2ac002839b0086 0x7c30c80610002 0xbe42908028800b 0xeec1a4834b0026)) (q (w 0x168c003c07d01b2 0x154028804b0eb2 0x2ddc29c85048013 0x8dc01780690966) (w 0x87c1f98405167e 0xbe418083490772 0x164c01480231082 0x14ac29085c30bea)))) (q (q (q (w 0x42c050809f00c6 0x16d40008009009e 0x12c2d18759008a 0xdc402385f10b8a) (w 0x1a2004c05100aa 0x19403d83630bce 0x19ac027810b00ce 0x242c9807d000e)) (q (w 0x144000801f000a 0xf1402585a30eb2 0xf2c03b400780aa 0x2e002861e8013) (w 0x3bc004849d14a5 0x3ec33b86730006 0x341ff806f0216 0x6b40d88057002a))) (q (q (w 0x1d6400b8133025e 0x4d2001c4590096 0x5c5a787bd080e 0x1c4310400d86a2) (w 0x17c0bb806f001e 0x78c24b8a750406 0x345a7813506a2 0xd5c0018459002e)) (q (w 0x361ce80428007 0xfc401585db0c49 0xc745e684450c36 0x18bc23385390072) (w 0x16bc1ab862d0012 0x116402687d30096 0x1864003800b0006 0xe0008005003e)))))) (q (q (q (w 0xe0018b4f000d 0x1f45908b89010d 0x165a004c04b0eb2 0x3642958089001a) (w 0x24018804f00ce 0xd4c1aa83570d32 0x26025875900fa 0x12540e881e50681)) (q (w 0x186400b80030012 0x2c0038351003e 0x1d6c45e86208007 0x18bc13d8027011a) (w 0x20c09a862316ee 0xd4400b81df03ca 0x180c2c1800706aa 0x12c2d78759008a))) (q (q (w 0x186400183b116b6 0x3a000c001003e 0x1d6c2658459125e 0xec45ad89a104f6) (w 0x5c414802102ee 0x10c400f80050c32 0x424a8003092e 0x1c5a7800706a2)) (q (w 0x273c2ab85c88003 0x2001c0170002 0x3099a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h8 h31 h55 h59 h61 h72 h79 h94 h95 h107 h112 h119 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u39 := (R (R (R Z3906 u8 8) u72 72) u103 103)
  have u45 := (R (R (R Z3908 u8 8) u72 72) u109 109)
  have good : Claims4 f s1968144 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1259 u17 17),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨(R u1 Z426 1),Z1439,(R Z2805 u114 114),Z4077⟩,⟨(R Z722 u94 94),(R u34 Z1813 34),Z3220,(R Z722 u94 94)⟩,⟨(R Z1044 u17 17),(R u98 Z2157 98),Z3613,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1299 18),Z2665,(R (R Z3902 u8 8) u72 72)⟩,⟨(R u15 Z529 15),Z1490,(R (R Z2938 u59 59) u61 61),Z4167⟩,⟨(R u48 Z796 48),(R u45 Z1872 45),Z3317,(R u48 Z796 48)⟩,⟨(R u18 Z1081 18),(R u48 Z2240 48),Z3684,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1367 u31 31) u59 59),(R Z2699 u114 114),Z3938⟩,⟨Z610,Z1516,Z2995,Z610⟩,⟨Z950,(R u98 Z1949 98),Z3462,Z950⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3764,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z314 15),Z1406,Z2768,Z4044⟩,⟨Z650,(R u98 Z1736 98),(R Z3093 u59 59),Z650⟩,⟨(R u18 Z983 18),(R u45 Z2070 45),Z3538,(R u18 Z983 18)⟩,⟨Z1213,(R u48 Z2448 48),Z3826,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1268,Z2623,Z3877⟩,⟨(R u65 Z446 65),Z1443,(R Z2883 u55 55),Z4155⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1829 98),(R (R (R Z3227 u94 94) u125 125) u128 128),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1053,(R u98 Z2163 98),Z3618,Z1053⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1316 82),Z2680,(R (R Z3914 u8 8) u72 72)⟩,⟨(R u107 Z547 107),(R (R Z1499 u95 95) u125 125),Z2958,(R u107 Z547 107)⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),Z1905,Z3325,(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨(R u82 Z1103 82),(R u107 Z2252 107),Z3733,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1389 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),Z3946⟩,⟨Z615,Z1620,Z3004,Z615⟩,⟨Z961,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3467,Z961⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 (R u45 Z2331 45) 48),Z3791,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1424,Z2782,Z4048⟩,⟨(R (R Z668 u79 79) u109 109),(R u39 Z1752 39),Z3112,(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1007 82),(R u107 Z2106 107),Z3553,(R u82 Z1007 82)⟩,⟨Z1226,(R u48 (R Z2458 u47 47) 48),Z3830,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1277,(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨(R u65 Z452 65),Z1447,(R (R Z2906 u119 119) u128 128),Z4159⟩,⟨Z777,(R u98 Z1839 98),(R u63 (R u48 Z3267 48) 63),Z777⟩,⟨Z1063,(R u111 (R u107 Z2203 107) 111),Z3633,Z1063⟩⟩,⟨⟨(R (R Z188 u66 66) u72 72),(R u82 Z1329 82),Z2690,Z3918⟩,⟨(R Z559 u79 79),Z1504,(R (R Z2964 u123 123) u125 125),(R Z559 u79 79)⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),Z3335,(R u82 Z907 82)⟩,⟨(R u82 Z1115 82),(R u107 Z2259 107),Z3741,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R (R Z2747 u119 119) u125 125),Z3958⟩,⟨(R u15 Z621 15),Z1649,(R Z3015 u114 114),(R u15 Z621 15)⟩,⟨(R Z965 u81 81),Z2011,Z3493,(R Z965 u81 81)⟩,⟨Z1182,(R u48 Z2345 48),Z3801,Z1182⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1428,Z2789,Z4060⟩,⟨Z698,(R u107 Z1781 107),(R (R Z3119 u123 123) u128 128),Z698⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3575,(R u82 Z1011 82)⟩,⟨(R Z1233 u72 72),Z2499,Z3837,(R Z1233 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1286 u81 81),Z2647,(R (R Z3895 u8 8) u72 72)⟩,⟨(R u15 Z513 15),(R (R Z1469 u31 31) u61 61),Z2912,Z4163⟩,⟨(R u48 (R u15 Z784 15) 48),Z1852,(R u63 Z3271 63),(R u48 (R u15 Z784 15) 48)⟩,⟨(R Z1070 u81 81),(R (R u107 Z2220 107) u123 123),Z3644,(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1362 u31 31),(R Z2694 u114 114),Z3934⟩,⟨Z597,Z1512,(R Z2989 u50 50),Z597⟩,⟨Z935,(R u98 Z1938 98),Z3424,Z935⟩,⟨Z1130,(R u45 Z2281 45),Z3760,Z1130⟩⟩,⟨⟨Z293,Z1400,Z2753,Z4032⟩,⟨(R u45 (R u15 Z631 15) 45),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3085,(R u45 (R u15 Z631 15) 45)⟩,⟨(R u18 Z971 18),(R (R (R Z2059 u72 72) u103 103) u112 112),Z3521,(R u18 Z971 18)⟩,⟨Z1197,(R (R Z2377 u109 109) u112 112),Z3809,Z1197⟩⟩,⟨⟨(R u1 Z417 1),Z1433,Z2799,Z4064⟩,⟨(R Z718 u94 94),(R u34 Z1801 34),Z3195,(R Z718 u94 94)⟩,⟨Z1027,(R u98 Z2148 98),Z3591,Z1027⟩,⟨Z1239,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3858,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1260 u17 17),(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨(R u65 Z437 65),Z1440,Z2859,Z4078⟩,⟨(R Z723 u94 94),(R u98 Z1826 98),(R (R Z3224 u125 125) u128 128),(R Z723 u94 94)⟩,⟨(R Z1046 u17 17),(R u98 Z2158 98),Z3614,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1303 18),(R Z2670 u50 50),(R (R Z3903 u8 8) u72 72)⟩,⟨(R Z536 u43 43),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2946,(R Z536 u43 43)⟩,⟨Z815,Z1888,Z3318,Z815⟩,⟨(R u18 Z1087 18),(R u48 Z2241 48),Z3686,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1369,Z2700,Z3939⟩,⟨Z612,Z1525,Z2997,Z612⟩,⟨Z951,(R u98 Z1950 98),Z3463,Z951⟩,⟨Z1156,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3774,Z1156⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1413,(R Z2776 u50 50),Z4045⟩,⟨Z652,(R u98 Z1739 98),(R Z3094 u59 59),Z652⟩,⟨(R u82 Z997 82),(R u45 Z2083 45),Z3540,(R u82 Z997 82)⟩,⟨Z1215,(R u48 Z2449 48),Z3827,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1271,Z2624,Z3880⟩,⟨(R u65 Z447 65),Z1444,(R Z2884 u55 55),Z4156⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1836 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1057,(R u111 (R u107 Z2197 107) 111),Z3619,Z1057⟩⟩,⟨⟨Z139,(R u82 Z1322 82),Z2681,(R (R Z3915 u8 8) u72 72)⟩,⟨(R u107 Z548 107),Z1501,(R (R Z2959 u123 123) u125 125),(R u107 Z548 107)⟩,⟨(R u18 Z894 18),(R u34 Z1906 34),Z3327,(R u18 Z894 18)⟩,⟨(R u82 Z1108 82),(R u107 Z2253 107),Z3735,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1390 u95 95) u123 123),Z2732,Z3955⟩,⟨Z616,(R Z1629 u31 31),Z3007,Z616⟩,⟨Z962,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3488,Z962⟩,⟨(R (R Z1179 u95 95) u119 119),(R u48 (R u45 Z2332 45) 48),Z3792,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1425,Z2783,Z4049⟩,⟨(R (R Z670 u79 79) u109 109),(R u39 Z1765 39),Z3113,(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1008 82),(R (R Z2115 u97 97) u109 109),Z3559,(R u82 Z1008 82)⟩,⟨(R Z1229 u72 72),(R u48 (R Z2459 u47 47) 48),Z3831,(R Z1229 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1280,(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨(R Z509 u66 66),Z1452,(R (R Z2907 u119 119) u128 128),Z4160⟩,⟨(R u15 Z778 15),(R u98 Z1840 98),(R u63 Z3268 63),(R u15 Z778 15)⟩,⟨Z1064,(R u111 (R u107 Z2207 107) 111),Z3635,Z1064⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u82 Z1334 82),Z2691,Z3923⟩,⟨Z565,Z1507,Z2965,Z565⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3337,(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),Z2265,Z3756,(R u82 Z1121 82)⟩⟩,⟨⟨Z244,Z1395,(R (R Z2748 u119 119) u125 125),Z3959⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z1653 u94 94) u95 95),(R Z3016 u114 114),(R u45 (R u15 Z622 15) 45)⟩,⟨(R Z966 u81 81),(R u48 (R u39 Z2013 39) 48),Z3495,(R Z966 u81 81)⟩,⟨Z1184,Z2374,Z3803,Z1184⟩⟩,⟨⟨Z406,Z1429,Z2793,Z4061⟩,⟨Z701,(R u107 Z1792 107),(R (R Z3120 u123 123) u128 128),Z701⟩,⟨(R u82 Z1012 82),(R u34 Z2131 34),Z3578,(R u82 Z1012 82)⟩,⟨(R Z1234 u72 72),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3848,(R Z1234 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1288,Z2652,(R (R Z3896 u8 8) u72 72)⟩,⟨(R u15 Z517 15),(R (R Z1470 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),Z4164⟩,⟨(R u48 (R u15 Z787 15) 48),(R u45 (R u39 Z1854 39) 45),(R u63 (R u48 Z3272 48) 63),(R u48 (R u15 Z787 15) 48)⟩,⟨(R Z1072 u81 81),Z2223,Z3651,(R Z1072 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1363 u31 31) u59 59),(R Z2695 u114 114),Z3935⟩,⟨Z603,Z1513,(R Z2991 u50 50),Z603⟩,⟨(R Z941 u17 17),(R u98 Z1942 98),Z3437,(R Z941 u17 17)⟩,⟨Z1135,(R u45 Z2285 45),Z3761,Z1135⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1401,Z2755,Z4033⟩,⟨(R u15 Z632 15),(R (R Z1657 u95 95) u128 128),Z3087,(R u15 Z632 15)⟩,⟨(R u18 Z972 18),(R (R (R Z2061 u72 72) u103 103) u112 112),Z3524,(R u18 Z972 18)⟩,⟨Z1200,(R (R Z2378 u109 109) u112 112),Z3813,Z1200⟩⟩,⟨⟨(R u1 Z420 1),Z1436,(R Z2801 u114 114),Z4073⟩,⟨Z719,(R u34 Z1802 34),(R Z3198 u61 61),Z719⟩,⟨Z1032,(R u98 Z2151 98),Z3595,Z1032⟩,⟨Z1247,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3860,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1262,(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨(R u65 Z440 65),Z1441,(R Z2880 u55 55),Z4153⟩,⟨(R u15 Z726 15),(R u98 Z1827 98),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u15 Z726 15)⟩,⟨Z1051,(R u98 Z2160 98),Z3615,Z1051⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1305 18),Z2678,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u107 Z542 107),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2947,(R u107 Z542 107)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3319,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨(R u18 Z1089 18),(R u48 Z2242 48),Z3697,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1370,(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨Z613,Z1606,Z2998,Z613⟩,⟨Z952,Z1955,Z3464,Z952⟩,⟨Z1158,Z2329,Z3787,Z1158⟩⟩,⟨⟨(R u15 Z317 15),Z1421,(R Z2778 u50 50),Z4046⟩,⟨(R (R Z666 u79 79) u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3096 u59 59),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z998 82),(R (R Z2088 u33 33) u43 43),Z3542,(R u82 Z998 82)⟩,⟨Z1217,(R u48 Z2453 48),Z3828,Z1217⟩⟩⟩,⟨⟨⟨Z88,Z1273,Z2630,Z3881⟩,⟨(R u65 Z449 65),Z1445,Z2898,Z4157⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1837 98),(R u63 Z3265 63),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1058,(R u107 Z2200 107),Z3620,Z1058⟩⟩,⟨⟨Z175,(R u82 Z1323 82),Z2682,(R (R Z3916 u8 8) u72 72)⟩,⟨(R u107 Z554 107),Z1502,(R (R Z2960 u123 123) u125 125),(R u107 Z554 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1910 34),Z3328,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1109 82),(R u107 Z2257 107),Z3738,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1392 u95 95) u123 123),Z2733,Z3956⟩,⟨Z617,(R Z1630 u31 31),Z3010,Z617⟩,⟨Z963,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3489,Z963⟩,⟨(R (R Z1180 u95 95) u119 119),(R u48 (R u45 Z2333 45) 48),Z3793,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1426,Z2787,Z4050⟩,⟨Z694,(R (R Z1770 u33 33) u43 43),Z3117,Z694⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3560,(R u82 Z1009 82)⟩,⟨(R Z1231 u72 72),(R u48 (R Z2460 u47 47) 48),Z3832,(R Z1231 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1282 u81 81),(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨(R Z510 u66 66),Z1453,(R (R Z2909 u119 119) u128 128),Z4161⟩,⟨(R u48 (R u15 Z781 15) 48),(R u98 Z1841 98),(R u63 Z3269 63),(R u48 (R u15 Z781 15) 48)⟩,⟨Z1065,(R u111 (R u107 Z2209 107) 111),Z3639,Z1065⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),Z1341,Z2692,Z3924⟩,⟨Z588,Z1509,Z2966,Z588⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1936 98),Z3339,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1126 u94 94),Z2269,Z3758,(R Z1126 u94 94)⟩⟩,⟨⟨Z281,Z1398,(R (R Z2750 u119 119) u125 125),Z3960⟩,⟨(R u45 Z628 45),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z3017 u114 114),(R u45 Z628 45)⟩,⟨(R Z967 u81 81),(R u48 (R u39 Z2016 39) 48),Z3496,(R Z967 u81 81)⟩,⟨Z1187,Z2375,Z3806,Z1187⟩⟩,⟨⟨(R u1 Z408 1),Z1430,Z2794,Z4062⟩,⟨Z704,(R (R Z1795 u97 97) u103 103),(R (R Z3122 u123 123) u128 128),Z704⟩,⟨Z1021,(R u34 Z2137 34),Z3579,Z1021⟩,⟨Z1235,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3849,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1293 18),Z2655,(R (R Z3900 u8 8) u72 72)⟩,⟨(R u15 Z518 15),(R (R Z1471 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),Z4165⟩,⟨Z789,(R u45 (R u39 Z1866 39) 45),(R u63 Z3273 63),Z789⟩,⟨(R Z1074 u81 81),(R u48 Z2235 48),Z3680,(R Z1074 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1364 u31 31) u59 59),(R Z2696 u114 114),Z3936⟩,⟨Z604,Z1514,Z2992,Z604⟩,⟨Z948,(R u98 Z1943 98),Z3456,Z948⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3762,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1403,Z2761,Z4034⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3091,(R u45 (R u15 Z633 15) 45)⟩,⟨(R u18 Z981 18),(R (R (R Z2062 u72 72) u103 103) u112 112),Z3525,(R u18 Z981 18)⟩,⟨Z1210,(R (R Z2379 u109 109) u112 112),Z3816,Z1210⟩⟩,⟨⟨(R u1 Z421 1),Z1437,(R Z2802 u114 114),Z4074⟩,⟨(R Z720 u94 94),(R u34 Z1810 34),(R Z3200 u61 61),(R Z720 u94 94)⟩,⟨Z1038,(R u98 Z2152 98),Z3596,Z1038⟩,⟨Z1248,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3861,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1265,(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨(R u65 Z443 65),Z1442,(R Z2881 u55 55),Z4154⟩,⟨(R u15 Z735 15),(R u98 Z1828 98),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u15 Z735 15)⟩,⟨Z1052,(R u98 Z2161 98),Z3617,Z1052⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1306 18),Z2679,(R (R Z3913 u8 8) u72 72)⟩,⟨Z546,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2948,Z546⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),(R (R (R Z1904 u97 97) u103 103) u109 109),Z3324,(R (R (R Z827 u72 72) u79 79) u112 112)⟩,⟨(R u18 Z1094 18),(R Z2247 u43 43),Z3726,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1381,(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨Z614,Z1617,Z3003,Z614⟩,⟨Z960,(R u39 Z1962 39),Z3465,Z960⟩,⟨Z1161,(R u48 (R u45 Z2330 45) 48),Z3789,Z1161⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1423,Z2781,Z4047⟩,⟨(R (R Z667 u79 79) u109 109),Z1746,Z3111,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1000 82),(R u107 Z2093 107),Z3543,(R u82 Z1000 82)⟩,⟨Z1223,(R u48 (R Z2456 u47 47) 48),Z3829,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1274,Z2636,Z3882⟩,⟨(R u65 Z450 65),Z1446,Z2901,Z4158⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1838 98),(R u63 Z3266 63),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1059,(R u111 (R u107 Z2201 107) 111),Z3632,Z1059⟩⟩,⟨⟨Z177,(R u82 Z1328 82),Z2683,(R (R Z3917 u8 8) u72 72)⟩,⟨(R u107 Z558 107),Z1503,(R (R Z2961 u123 123) u125 125),(R u107 Z558 107)⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),Z3333,(R u82 Z906 82)⟩,⟨(R u82 Z1114 82),(R u107 Z2258 107),Z3739,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1393 u95 95) u123 123),Z2745,Z3957⟩,⟨Z618,(R Z1631 u31 31),(R Z3013 u114 114),Z618⟩,⟨(R Z964 u81 81),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3491,(R Z964 u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u45 Z2339 45),Z3794,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1427,Z2788,Z4059⟩,⟨Z695,(R u107 Z1780 107),(R (R Z3118 u123 123) u128 128),Z695⟩,⟨(R u82 Z1010 82),(R u34 Z2122 34),Z3572,(R u82 Z1010 82)⟩,⟨(R Z1232 u72 72),Z2488,Z3835,(R Z1232 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1285 u81 81),(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨Z512,Z1455,(R (R Z2910 u119 119) u128 128),Z4162⟩,⟨(R u15 Z783 15),Z1850,(R u63 (R u48 Z3270 48) 63),(R u15 Z783 15)⟩,⟨Z1069,(R u111 (R u107 Z2214 107) 111),Z3641,Z1069⟩⟩,⟨⟨Z194,Z1355,Z2693,Z3925⟩,⟨Z590,Z1510,Z2968,Z590⟩,⟨Z917,(R u98 Z1937 98),Z3341,Z917⟩,⟨Z1129,(R Z2275 u112 112),Z3759,Z1129⟩⟩,⟨⟨Z283,Z1399,(R (R Z2752 u119 119) u125 125),Z4017⟩,⟨(R u15 Z630 15),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3071,(R u15 Z630 15)⟩,⟨Z970,(R u48 (R u39 Z2019 39) 48),Z3500,Z970⟩,⟨Z1191,(R (R Z2376 u109 109) u112 112),Z3808,Z1191⟩⟩,⟨⟨(R u1 Z411 1),Z1432,Z2795,Z4063⟩,⟨Z708,Z1799,Z3177,Z708⟩,⟨Z1023,(R u98 Z2145 98),Z3589,Z1023⟩,⟨Z1236,Z2525,Z3854,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1297 18),Z2656,(R (R Z3901 u8 8) u72 72)⟩,⟨(R u15 Z524 15),(R (R Z1473 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),Z4166⟩,⟨(R u48 Z793 48),(R u45 (R u39 Z1867 39) 45),(R u63 (R u48 Z3274 48) 63),(R u48 Z793 48)⟩,⟨Z1076,(R u48 Z2236 48),Z3682,Z1076⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1366 u31 31) u59 59),(R Z2697 u114 114),Z3937⟩,⟨Z607,Z1515,Z2994,Z607⟩,⟨Z949,(R u98 Z1948 98),Z3460,Z949⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3763,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1404,Z2767,Z4035⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1735 98),(R Z3092 u59 59),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u18 Z982 18),Z2064,Z3536,(R u18 Z982 18)⟩,⟨Z1212,(R u48 Z2446 48),Z3823,Z1212⟩⟩,⟨⟨(R u1 Z424 1),Z1438,(R Z2804 u114 114),Z4075⟩,⟨(R Z721 u94 94),(R u34 Z1811 34),(R Z3201 u61 61),(R Z721 u94 94)⟩,⟨Z1039,(R u98 Z2154 98),Z3602,Z1039⟩,⟨Z1251,Z2594,Z3866,Z1251⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
